import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x9d491e21c822121f919706041c6071489f0c443210a9453b0ab02a80bac22908a822b08b026f18a426d189826b189026907b421415e01b706d457315c919901a81db0a281e3077417a0dc82650da8369069c26000b802f0b942e40b8c250093824d093020e00080060844210065c195 else 0x17e05f72f1c5fd2f145fc3354bc41224488122c48a311c485121cbf72fd920546b435c0d80b902f80b8a0df8b8d2f791c50a042802f7c27c2f60bd72e501ce07341ca0724b822e05204477520347706141848acf47d91e9476488b0d0034c0d191cc0b002c10b202c508c092209e091f) else (if page < 3 then 0x3374ad7337cd9c2a3523348b120747f51e047051af3230a3b2900a3d286ca172860c652864c67303098d302898c3024dab23fc8fe2f349012f28d9548ad21e48191fc477d1d247011ae320c7c31f247c51f1078d1e24c511e28c543158cfb314d1c619b86cb1b00c0530106c733e4c03 else (if page < 4 then 0x3eac43710e043d10ececa3d1ce9f3a78ef33bc8f1b3c7cf1c3ba0ee63b30ec93b20e963a54e9448f123b48e523648b92224829200478d1d646c8d152d90b6348e123546c4b4a2d24b472d20d0e3440dbd4724afa2becb3933fcb3833f8b3a3404db048dd2344708adf2b74adc2a74ad6 else 0x43c0cd13dd11273d08c6f31fcc7631e8bef3c451003c390fb43e8bb72e84eb84388b9e436d0da2ca8b272c98fb42b14a7f426c9e327ac9e63c2d05823bc8e923b4ed63b4ced540e8eb140d90321d307531d40fc11a6c69a3c846213c10f023c04fe03f7cfcd17885df3f00ea83ee8fb9))) else (if page < 8 then (if page < 6 then 0x457115f4620e433908e2c42b114d42ad14c453d17f3804df637e0df736dd06e445511441d5113460cda73688da041450f9412d0f7413d0f645e4d903574d563564d5840890234090d19449100e44811593428ffb3fe9110443cffe455d10e33d0cea33a0fd83f510f33f5d0f13f59148 else (if page < 7 then 0x57013704480fa03b80e403440ca4364b803a18e8139c0e543938e3038a0e0f36f8db13698d9e3598d263444d0233c8ce332f8c0e2f38b762d60b3b2bc4a5728a4928240c8ab1f7879c1b30633180058315544910e0c2f60a102270754e7e39e8e77399ce663994e5042f915d42f50c1 else 0x24ec93223688e522c08ac217886820f881d206c8101cd46ff1bf86fc1bd06ee1bb06eb1a0c68f19f86671970658194464a18e463818dc636173c5d717445ca16e85ad16985a21670592164458b161c584385852914cc5302abc4f113bc4e4132c4c512dc3c00ef43bc0e7017105b8167)) else (if page < 9 then 0x2f6c23408982252f2015432b813c2ffc13b2f0cbbc2048808201c4ba12ac4aa09c026e0984252093c24b06a81a8067819c06640ff03140aa029c272099c0a849c927049bd26b49a8de13774dda35e8d363954e3838d0cb23610b1a2c1caf82ab0ab8272095c256496a258c9602530958 else (if page < 10 then 0x43fd0fe2f54bd143d10de4370e8f2df113f44350ef43a8f033bd0eee3bb0ee93b94eac3a8ce9c3a68e973a74be92f9cdac22a88a8365cd94221cd762164daf2160d9b3660d7318c862f2f9863118c0cfa2f9058215fcb993364cd62e5851a34005183378cd732ccca40bd42f4301c2f2 else 0x56101c3548579277017203049ed1f187ca0098b98077028b0104b5d318cc522fe5155451909c464118f441905d441118443a10e740fd0e645e918745f917b45c4feb3fa11033fa515844050e53f15149438cfb1450513e44f0f893e9d15e453914a3e8d14044f513b3cb4f2c444510a)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x1264f810b3000708b434744650284460f723f310183550204080c2df43a42a301e8f8b31c4f7c0d284781200ac93ed4b662ca03080d2cf3b01000541edd14331690d2223cf86016c3f53df8f8711a433c0c2474b28a8bc220b4bbe3668e711de512b08e91223edce7802ad0ce4258380 else 0x39b92753324cd2327ccca33d8bac2fc526c2eb4bbb49b4a942cb12682b20b2b499c9ff4998a0149948b323c497a49908b423cc979498d260497ce834971258495925349252424904e4a3580c9d303cc3e2ee4b2d2b1ca0025ec8f235c8ca249a402700d5117310cd530140bb1002848c) else (if page < 14 then 0x5c0140044010003c914224c895224461d187061a15a056415ac5630b6020008082410908190063818a3250c932de0bd42dfcb3d2dc0b6c2d38ae52b84909291cd1c21e4da3188cdc93728548079c58e163c6a41a8c5e517905e60e1c4a93844e103848e0635acda835a876a38ece7f else (if page < 15 then 0x46347ae260897c11f0981262497f17c447b23f08f623e4d63392cb2e3590e0811f845b11e445811ac48140550b4407d0b0425c77100a8a2139d0e6932002a91a586931a546991a50ca337b4c460df4df01b782b6336809e0c6114535a0d4e287404e3130bb0353400e00340900088021 else 0x1f607dd41ecacc1df87d92934ae72d40ff6427d0983fe0fca3d9101e4080e0a3584e07401d02142650c72cc0ad01e04d65409909a43250d8459d168462d1694630be22a30aca1df45e817b8a06282c77a280cff73d84ff141f4d5b3f38ff34014f6543010a641f919546590b945a900a))) else (if page < 19 then (if page < 17 then 0x284ca3f018cbf53004a333c5031936d069739787bb10d0db5279c6bc0a78e6b0b3845f35b0083013ca2f0970d162dd42f83ddcf763a142fc1234f992d4c6b539f47a40d480ae1e5d0190c786b21ae06ba2b98fcf412104a428cfd24650f663da0a4c292ca553da9047419c6af1f587d7 else (if page < 18 then 0x11cc472011c7eb2ccc7ec0c2c3143178359115c7b810f047711d430d0c306a91b08c9c446ca3235b4c8a344c92d0a340571854a1139890f21b3c4622d14b611b191611ab4c602fec9ef421113133102cf37f8dfb0ae912f37f0e0e37f4e2e447108c43b0d281d1d08f28e1017230d0cc else 0x2f0033407c926e0d450bb413820b0d7c31b44e91443360d55415086f0b40f412d652740c8c5fa328032b178435b11b879432141bc06a41d300c47b5073cf9e0964edd3f68fa9155c3c62f18d50312c7ac0744ad12f3c4941e08eb91fb459428ac7ee3b882a01ec8d713ff0e5d11d8ffd)) else (if page < 20 then 0x1a70c7d1da4463282449a39ecb921a88a0e40f8a220968c810d14a1610d44392ea848419b436c0d582380af0e8706ac5190db4cc045091733cbc7481af87093278b313624b5e2855064380d0d437410901a7821c18407be33205381824be144e46052eb86bd1ed83391ee41a53fc024a else (if page < 21 then 0x1f003760c2869d1ec4c594214b3c33b8e4638850d32f3027131207bf3d009a41f687c231850cd433c0771d48f5727c908e3d0cdb3402d06b0e61004331843f3e08f491db10ba1d0d04527d50ca1d640561900df13dd4def264c4923d1480520106dc1b748063d2d12944a916b21f4e8b else 0x12781ec07e538f4e8444786803644d8c03a8b9a3b7911d1f3ce470dc07d5325c04239f0d5c2d94b680000f54143804b0134f530a501d73100e6841c4d873ce817d0bdc2ff0d786b42d80a121ea0a080ae5010288c0eb)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xbc90412aa521e1db4fda2ca4f9406b47624878903114c3af35d521e487921e487921e4878ef811fc04538907a128683172e3470532c02fa303921e1068b42304121e2ced21e1c0cc1b1148c3d487921e487848e308c77d326d21e0b5827548790ee090921e2cb10cb1240000118c44c else 0x271c2a648786d91dd027d487921e4878ca4435521e4878318122098430542fb487921e487921e273121e180407c41c121e3b20e3c4878a07487921e487907f05b4b4f487921e48781c52a0cfb241d4313397521e0ae04292b1921e10c4fd4026409d3c004801c941b330a47860094473) else (if page < 3 then 0x487921e487921e487921e487921e487921e487921e487921e4348a2348787bc487921e333cc394878deb32b121e487921e30ad21e4878ed5487921e3c18d324878a02487921e487921e1ef434e0bfd21e0d345a4487921e4878c8a1e8c6f9487921e4878748487921e1c0921e1ead21e else (if page < 4 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e))) else (if page < 8 then (if page < 6 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else (if page < 7 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e)) else (if page < 9 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else (if page < 10 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e) else (if page < 14 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else (if page < 15 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e))) else (if page < 19 then (if page < 17 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else (if page < 18 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e)) else (if page < 20 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else (if page < 21 then 0x487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e else 0x121e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e487921e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x1780b405600bec05e02d015ca015006801c00c00520260126901c80a4013c80a404e0259384264c0a601b00b8050027011001b380bc04e007dc05e027003e701780a404f1e04f017804001f00d005801d1e04f017807c02000f806801d1c04e00f004001d00d00500191c04e017007802000e80680291c04e017007802000e80680191c04e017007802000e80500197403a01b006c6813403a00f007003601200546813405a00f007003601200546813405a01d007003601200546813405a01d00780360120055b01d806c0176c07601f00ddb00f806c0176c07601d00ddb00e806c017d807c03a01bf807403600b8c02600b0038010006402c008e4032015004d701b807c02f5c03e017003d700c805c00f5c03e01900bee01f00c805e2a10d8a02500a803400c00540240048802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a0030010004401800887023805c01e008003c0140069e02f00f803e780bc01e00b9e02f008803e7807c02200f9e011007801e7804401e00b86023009802c008003401400486023009802c00e00340140049a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005f402200d005c2019008802610088014006002000900300121008802400a00300090030012480a402200992019008802648044012007c8044012007,0x10190fec0fbf0f5b0f2d0f000eea0e860e580e2b0dfd0d990d350cd10c6d0c090ba50b770b130aaf0a4b09e709b9098b095d092f090108d408a80844081707e907bb078d075f0732071c06b8065405f0058c052804c404960468043a040c03de03b0034c02e802ba028c025f0232020401d701ab017e011a00b60088005a002c0000) else (0x3c8164092019c20590248067c81840b2049f205902b8067c81640ae049c205902b8067c81840b2057c205902b81278814409a011c205102680478814409e011c20510278047881840a204fa204f02480468813c09a011e205102781370814409e04da784be9e111a701b80bc050027812808c00ea703380dc05e028013c09400ecf02f813c08f9e05f027812f3c09e04b023e7814409e00fcf028813c08f9e051027812e9611bd604f025802ed813c09600bd605b027812e7813409600bd604f026812ed813c09a04bcf063813c08f8e04f023801f3813c08e007c7024811c00f3c092047003e7027812408f5c09e049023d0425f4108fcec25f3b08fce817407a01f00f007603200d4e817407a01f00f007602a00d7f03b80fc06f2f096cbc2532f08fcb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b423b2c05600f006002d01500900192c05601b006002d01500900192c05601b007803001680a80192c05601b007803001680900192a05501a807402e0158088015ac07602f015f602f015802f580bc05a02b,0xd3e0d100ce20cb40c860c580c2a0bfc0bce0ba00b720b440b160ae80aba0a8c0a5e0a300a1a0a0409a0093c090d08de08af088008510822080c07de07b007820754072606f806c9069a066c063d060f05e105b3059d05870571055b04f704930465044f0439042303bf035b02f70293027d021901b5015100ed0089005b002e0000)) else (if page < 3 then (0xfe077033815ff81e40ee037fe07903b815ff81e40ee067fa07903a80d6e2161b8853ee212fb884b6e211fb88466e2111b803c010007103701b00d0050b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030fe06f02780bf7819c09e02fde06b02780bff81bc0d604fe206f02780bff81c40de04ffa0710368137e81b40d602dfa06d0358137881b40d602de206d0358137e81c40da06bf206902480a7881a4092029f20710348127c81a40ce029e20690338127c81c40d2067b0853ec2141b084bec212db0847ec211db08466c2111b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ef815c09e01ffe05f02b813ef816c09e01ffe05f02d813ff81840be04ffe06102f816f0817c0b604fae846eb80dc03001740b40540260073e81840ba01dc205d0268077e81840ba04dfa05d02d8137081740b601dfa06102e816f081740b604d,0xc1c0bee0bc00b920b640b360b200b0a0af40ade0ac80ab20a9c0a3809d40970090c08de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05d005ba05a4058e05780562054c0536052004bc045803f40390032c02fe02d002a202740246021801ea01bc01a60142011400e600b8008a005c002e0000) else (if page < 4 then (0xb504e826412b600a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c01400910470220021a20a104882273c13e091047e7824411e0879f048823c10f5e091047822e7c12208f045d0827412208dcd056824411b5a09d04882373412208d045ce824411a08bc90548244113920990488226a4132091044e48244112087a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf8506fe12fbf84b6fe11fbf8476fe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85c6fa161be8446f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3e81d40da05dfa07b03a8177e81ec0ea06dbd846ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebf81ec0d603bfe07b035816fe81ec0d603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc8466f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2ec0f603c01dc0e406602b00dbf81dc0ce037,0xd400d110cbb0c650c0f0bb90b8a0b5b0b2c0afd0ace0a9f0a700a410a1209e309b409850956092708f808c9089a0884086e08580842082c0816080007ea07d407be07a8074406e0067c06660650063a05d60572050e04aa047c044e0420040a03a60342031402e602b8028a025c022e020001ea01d401be015a00f60092002e0000) else (0xe106c835c193ec0de06c035c18c09602b78834419e091ff077837c19fdc0de068033c1940c604767832c11e04fdf068833c09fa20cf063813f4419e0cb027f603701a00cd0650230099b60cf065822fac1b60cf065e7833419608beb0678334197b60cf066832fa01b00d00648318110048e7063821c08fce0cf063821f9c1ae0cf063e4831c10e047e7067832418fae0cf064831fe817c0bc05d82c815403afa05f02f01760b204d00ebe817c0bc05d82a813403af605f02e016e0b2053025bd817c0b805b82c814c036f405e02e016a0a404a00d2ec16e0b5059f702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805dd60bb055822fac1760ad055f402e01600a90530290051d00b005482981480880147402e01600a90530220051d20b90548227a41520a5044f482a414e089e705b82bc14f6e0af053821f9c16e0a9053db82bc1520a7be050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7c17e09f04bee02f014009d04d0230039b80bc050027412808c00e5e827413608dda05d027813809b049006b6c17609b045ed827c13608bbb04f826c117b609f04e826eec13e09d04df08364142099d805c028013209604a0063601700a004c8258110018d705b827c12f6e09f04b821f5c13e09904bdb827c132097,0xf680f390ee30eb40e850e2f0e000dd10da20d730d1d0cee0cbf0c900c610c320bdc0bad0b7e0b4f0b200af10ac20a6c0a1609c0096a091408be088f083907e3078d075e072f06d90683062d05fe05cf05a005710542051304e4048e043803e203b3035d030702d802820253022401f501c601970168011200bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x7e83ec1d60dbff07e83ec1b7fe0fd07d83ae000f907b03d01b00b803c4001f20f60740360170078fe07b83c81cc0d605b01dbfc1ee0e705bff83dc1ce0d7f907b839c16ff20f7073835ffc1f20f706bff83e41ee0e78003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1f80ed07503901980ac0367e83b419a0adfd07883b419bfa0ed0758337c41da0eb056f883b41d60cdfd07883b41d7f40ee07603ac1940aa0357c03c01d20e607203200d1f00e907303901900a80347c83c41d20a9f907883a4193d20e706482a7e41d20e7064f883a41ce0a9f1074839c193f20f1074839fd81dc0e8073831814c0668003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03401400608003841bc0d806802800c1c20d90688287841ba0d9050f0837c1b20a1fe070037c1b40d604f017bfc1be0db067f0837c19e09fe106f835c19ffe0e106f836ff01c00dd06d035019805cfd06e833413bc20dd0668277f41c20dd066fe83741b60cde106e836c13bfa0e106e836f841ba0db066fd03781b80db06502680b5f00e006c83581a80c802c7c03641ac0d406402600b1f20e106c8267841b20c904cfc83841b20c9f906c835c133f20d906b8327841b20d704cfc83841b20d7,0xefb0ecc0e9d0e6e0e170dc00d6a0d3b0d0c0cdd0cae0c7f0c500bf90ba30b4c0af50a9f0a700a410a1209e309b40985092f08d908830854082507f607c707980769073a06e4068d063705e00589055a052b04fc04a604770448041903ea039403650336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x3c01aa070002ea82e8074005d505600b000baa09e00f0016b813c02e00f00175413801c002ea8260030005ae04c00b8030005e3831b8e046808207fc0fffa07dfb03dfc81e7dc0efea075f1038f681b7ac0d7d2069e7033f081877c0bfba05ddb02dec81675c0afaa055cd026e48126fc07f7a03dbb01ddc80e6c40635e02fab015d480a69c04f420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f01f60f2075036817407aff07d836c177fe0fb075836ff41f60db05dfe83ec1d60bb,0x8620833080407d507a6076a073b070c06d006ba06a4068e06790664064f063a0625061005fb05e605d105bc05a70592057d05680553053e0529051404ff04ea04d504c004ab04960481046c04570442042d0418040303ee03d903c403af039a03850370035b03460331031c02c5026e021701c00169011200bc008d005e002f0000) else (0x3541740ac01d00b3541680ac01a00b3cc1e00a803800a3f81aa0a803f00a3541580a801600a2b81580a801700b0051e60f0038008ff81aa07e011ea82e8074023f305600b0047aa0ac016008f54150028011f983c013c07000f5d02b813c03a017007ad815c09e01b00b803d680ae04f00d005c01eae056027805c02c00f5d02a013c03a014007ab815009e01700a003d580a804f00b005001ef307802700e001cfe06a82700fc01cd504e0194039aa0b604e00d8039740ae04e00e805c01cd5056027005801cd5054027005001cd504e008c0397409e04e00e803c01cb604f027006c01e00e57027813802e00f0072b013c09c0160078039e60f004c01c0031fc0d504c01f8031aa09803980635413006500c6a82e813003a00c6a82b013002c00c5b02a013003601400635413002300c57026005c02300c5b027813003600f0062b813c0980170078031aa09c04c00700315809c04c00b00380189e04e026003c01c00c7c024c0f0073f307801c0027fc0d503f004ff01aa07c009db024c0e6036f305600b0027aa0ac016004f54150028009d7027805c01e009ea8270038013d504c00600277409e04800e803c010ae04f024005c01e00856027812002c00f00427813009000f0060021fc0d503f0017f01aa07c002fc03540f0005,0xee60eaa0e6e0e320df60dba0d710d420d130ce40cb50c860c570c1b0bd20b890b400af70aae0a650a1c09e009a40975093908f008b408780849080007b7076e072506e906ad067e064f061305d7058e055f052304da04910455040c03c3039403650336030702d802a9027a024b020f01e001b10168011f00d6008d005e002f0000))) else (if page < 9 then (0x2e81340974a06501a80b404c025802b4812401364092009d2059024e5002e502acd002d5026c9002d5024cd024d60239c0472808f6013b804ea0139601b005d601b005ec01e00bac01a00bd8034017e00d005ce00f003dc01e0078e009003ce009003dc0120079400b5002e8016400b1802e600bb002f02377ec4358eb034ee7232fe5e325ff03cc1e007e0387e03cc1e007c0387c03cc1e00780387983c00e0065f307803800e0060fe07e03540fc07cfe07c03540fc078fc07c03540f8078f307801c00abfc0d503f0197f81aa0ba03f00eb5417406501d7282e80aa03af307802d80e0036fe06a82d80fc036f307802b80e002ef307802b00e002cf30560194059fc0d505601f8059f00d505601e0059aa0ac03980b3cc1580550166a82b00ca02c,0x91608f5089e087d085c083b0827081307ff07eb07d707c307af079c07890776076407520740071f06ff06e006c006a10683066306440623060305e405d105bf05ae059d058a05780567054f0537051f050704ef04b30477043b040c03d003940358031c02ed02be02820253022401e801ac01700134010500c9008d005e002f0000) else (if page < 10 then (0x1da0cd065ee8334197d40da067033019604aea06d033019608a025748364193d20c9063e8832418fcc0d6067032018e086e606b032018e0860237283575419baa0c9cd064d5826c1173608f045e582341175608d045cd82341171e08d045e3825c10f8e08f043e3822410f4e089043cb822410f16087f606b025ed035812fd81b40d7dc0ce027d2067013f7034819f781a40cf9404bb40cbac047cc0d79c047cc0cfac0cf9c0cbec0b601bb604b00dfb02d812ef816c037740b601bf605d02ddd02d812fb815c02f5c08e017ee057023f702f815fb81640af640ae047b6013e605bae013e6057b6057e6055ae055da04d006dd02680376817409b3409600d,0x7f107cf07ad0764071b06f906d706b5066c0623060e05f905e405cf05ad058b056905470525050304e104bf049d047b045904440423040203e103c0039f037e035d034903350321030d02f902e502d102bd029c027b025a0239021801f701d601b50194017301520131011000fc00e800d400c000ac009800840063004200210000) else (0x7803681ac0920380016000e106f03601a00a08003841bc0db0680334140060fe04001fc0dc06102f015c0a003e010005fac19e0be05802bc11c08b0177f03681ac07e002f002000c205e02e014006002000880179c18e0be05802bc11c02eb002000c205e02c01400416004001840bc05c0280082aa002800c004ce057023c4012004f018008002200c0044400a0030010004401c00c9702b80e406e03200f807603701800bc0440120070012fc0fe04001fc0f407602780fb8e067027f1c0ae04fb803c010007d03881b80d004f026ff03f01f60f2075036bf81f00f707903981ade60b3fb079fb83cfec1d60cbed07582afb41d60cbfb07683afdc1ce0c7ef073831fa41ce0a7e9073831fdc1d20e7f3075f9839fac1cfe60e5fb06d826f6c19609bfb06d832f741b609bfb06e836f741b60cbf706b831f641ae097f706c835f641ae0c7d504afa8357741abb20d5f206d03581a8092f3049f9836fcc1afb60d7d5049f983576c1abae0d5ed06682377419a08ded06e8337741a20cd,0xbe70b9e0b540af00a660a0309c7094a08f4089d0846081407f3078f07380686062205ff05dc056b052204d904c404af049a047804560434041203f003ce03ac038a03680353033e0329031402f202d002ae028c026a02480226020401e201c001ab01960181016c0130011b010600f100dc00c700b2009d00880066004400220000))))) else (if page < 16 then (if page < 13 then (if page < 12 then (0x7f03e81ec0cc06402b01500440128003e41e40e407083781ba0cf050024a5807b03580f006002d0064b00fe07703501680a803c01800b402400c00500180091a02d00e803c01b009002a5c06e01f00c005e0260077883901a80d1067d602a014bc80e106a034419fc80d4068833c1230007203841ae0d406782801330007203841bc0dc06a033c1410007203841bc0dc06a033c140060c8054026011208600464026012008904300233015809c0468228019c80d406603223803c010007402600cbf03f810007f03201840b205702a013c09803e0110013e41e40e407083741b20d40494001e40e106f833c140092027c001e40e407083741a80cf06402801320929701fc09e03e01800bc05400eb0038010006102f017009e020008dc010007f03881a009e030008de01f008003f81e40d005801c00dfd817c0b805b829812d7e04001fc0e605e01f7982f81780bb04d00eb8010006102f0140092047018008002200ef005702000e206e036014007c03001780a801dbc0be050027c12c08eaa8110048014006002d014808002200e002554027804401e004fe07002000fe07a03701840bc05c02c00f8041a681abbc0be04f8003fc1f40ee06f02fb9810007f03701a00ce05e02b80f804de40e106f835019e092aa804f017803c0096809001a0043c81be0d4067827c125fe0f206f835019e09288014009e04d01800b404001f008cb815c03e01800bc04600e880240092047018008002200ebe050024c11c01ef804001e40ec07103701600920380187102881265c0ae03700f806002f011f1c09e049fe06f033ff024c0fdc609701b80d602f016807f8e0e7067d702280dc04a01f00c005e02a00d003801800be3835c19fe60be05c02dc12d0007f83cc1bc0be03f78016000ff07e83ac1bc0cf05f4001e20ee0740340161bc09e00f,0x14f71488140a13b3130112aa1253121711f511b9117d111910b510440ffb0fb20f690f3a0ef00e3e0ddb0d770cec0c880c170bb30b420af90aaf0a6609dc094508fc086f0830079907810760071606990650061105e20599055004df0488042403e8036b034a02f302d002af028d02360213017c0159011d00d300c2006b00210000) else (0x76b07e01f39f1c5f6283681ac05a02b6ee36283580adac41b40d402d01537703681ac05a02b6ee36283680b59cc1980c802601232f8330099a70cbfa701980c802601234d0320091a68ce78841740b601d00db1182e8075928c4792016c036c9462105d00eb2418871117e415c02ec445fbc400ae0176202fcdd105602a0058028bf45d105400a2e982b00597e8ba77e81580a801600a2fc02a00517e8ba20ac0165f82e8da82c0da62bfcd7080020257121e43112e41111e25103f9c1bae94323c985ffdac1f0078dde0e00306b106b03500ac054d880d4067015009da7419c04ecbe0c802464805d00eb1182d806d7ec15c02ebf00ac0165d305400a38b1bb41c8064d8869b06a0153391926aa021800c004aa808a00500138c0cee3013a000fd07083781a00cd05001832015009e04c024008802401100780134d0130091900a804c024008802400a00300134d014409e011,0xa9b0a760a5e0a1f09ed09ae096f093d08fe08d908c10882085d0845080607e107c907a40772075a0728071006eb06d306940662063d062505e605c1058f0577055f05470522050a04f204da04c204ab0494047d0458043303f403b50390036b0346032102fc02d702b20280024e0236020401d201bc01a6014200c600a100320000)) else (if page < 14 then (0x95808802400a003001236022009002800c00487808802400a00300121a022009002800c00484808802400a0030012e20ea03d01b80d806b02500aae20e603b01b80d0067023009afe0e603b01b80d0067023009a5e0e603b01b80d0067023009afe0da03d01780b805b025006afa0da03d01780b805b025006ac20da03d01780b805b025006ac20d603b01780b0057023005a320d603b01780b0057023005afe0d603b01780b0057023005a220d603b01780b0057023005ac20cc03601700a004d0250032e20c803401600a00490230022fe0c803401600a004902300225a08a02500a803400e006002e5e08a02500a803400e006002ec2086023009802c00e004001e5e086023009802c00e004001e22086023009802c00e004001e2310241a00508884070680142040f741940c6025011a070f9419404a80c3dd063011bdc1ce82f817803e01e7c83a705f00fbdc1cf82f807dee0e7c17803ce986fa0b801c73c37505c00e37c1a882c01540300156e834b05800c24111141bc05ed4064e0a40124ac24183a00d191026803535895a0ee0374af07701bafe16a82500296a023811000e0045aa2bf827013001c00c5a804e0260038018b5458104e0072d415fc13801cb5458104c0062d415fc130018b4c09800c57e0490240024010afc555049004bb51d041e4072ed073f07901cba183c80e5d0c1e0070e8470307503900d4064e8071707501aba11c0c1cc0e40330192e8169c13c01eed20fe07c01f80f1dac1fc07e,0x112410da109010460ffc0fb20f4e0eea0e860e220dbe0d5a0cf60c920c2e0bca0b660b020a9e0a3a09d60972090e08aa0846081407e207960764073206e706b606850654062305f205a705760544051304e104bd048b0466043503f703ab036c033a030802d602a4027f0240020e01dc01aa01850160011400e20096006400250000) else (if page < 15 then (0x10107f83c68008001f00f00700300107d01e80b7101780b710168047d01d80b6e00f004001f40e206e02800b7880c405bc80a4033880a4023e4072029c405e029e2031014c081e40c30207d03cfd01e80ee040fa0618103e81c710178046100e804708084023080640230807c023c40620118002f81780b80580282020b9b9050de82e6e41638404201faa80f107703401600a8050027c13408e04301b808c03e01c00c005e02d014807801c00800276b0bf03f80ec06e030817805ffe0fa078837819e0be03f74107e03540f9c7067813f6017005e02d015008003a01a0066a82c413a08b00e6a827411e08b00e6a82ac13a08b00e6e02741340940460073541780a004e822c039ac41e60548003c41d60e406a033c19a0b00385f028813e7812c01f0007883b81d80e406a033c160070ba009e011007a3805b02580f004001d00676b3a11c0c1e20e907201fc0ee06402be9a2aa071c09e0048f017807c02000f805801dbb8d8a0da06b74238183900d40660324001fa0f207203841bc0d005002480c1d00e2e06f02780beaa04b80dc06701f00c005e02d00700137814409fa70ce604c0244001fa0f207203841bc0d00660280124060e406a03301900440120050018009c80b405602a008802400a00300123606402a0130090004bd808802400a0030012ee022009002800c004,0xf790f560eff0ede0ebe0e9e0e7e0e1a0df90dd90db90d980d780d570d350d130cf20cd00cae0c8e0c6e0c4d0c2d0c0d0bec0ba20b8c0b770b620b4d0b2c0a03099d0947091508f208830847080b07cf0786073d071806a70686066505f405c2056b04eb04ac0455042303d70359031a029a0279024701bc014d00de0094004a0000) else (0xf404302021f105882bff01d80dff01d807ff010fe031fc073f80f6f416a09dbd05d82d6f4163fa0bd04ed082741334209f048d88286f41430207f038c081c40c302079038df82bc13f7e0a1bf058df82f7f80fc077fc07e037fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c73c19604f025df01f808003e81e80f206c01af901c80dff01b807e100e806708084033f80ec05ffc07e02ffc05e01fe2031017de82ec13b4209d048d0827c13b7e0bb057f083781b00d0058818384142099e105082778414209fe10508246000ff07e8394177fe0bf05bff82fc15f0107f83e6020ff07eff82fc1770107f8387fc17e09f,0x830081d080807e607c607a607930780076d075a07380716070106df06bd069b06860671064f062d060b05e905d405bf05aa0589056805470525050f04f904e304cd04aa048704640441041e03ef038b036a034a032a030902e902c802a8028702650243022101ff01b6019401720150012e00f100cf00ad008a0067004500220000)))) else (if page < 19 then (if page < 17 then (0x3b585f81fc076037018409e02fe8217007903c010007203701a00a0030afc090008001362035009c04dd502b0137a11c0c2e00f007202000e206c032014009e030f1067828012208e0466480b0827413606e02f00bc05a022010005801de20e707203401980c705802b00d9aa0bf04e822c039d041e20ec06a82740f96003881840b805b028013c0418e0b005002441180870087883b81d40e807203401980b005601b3c41d60d005802bc14c08e01776b3a099201d60d501e80762005002780bc0400110067e83e81e80ec06e01f3c010007103701b00b8050026812806000c8003f81e40d403f81c809e0300168074023bb42000fc07903501a00cf05802040fe0720380192aa04b80dc04f01d80c005e02d00255409701fc0ce03001780b401c004b803c00fe07103381400920309701fc09e03001780b401c00bbf03f80fe07a03b01b80bd9201740b601fc400a0029010006402200e8003841bc0dc0678246000e106f036019e091ed60fe07c02063c09e03f813c03e01a008803ae00f004001fc0e206c0278046c41277e07f01fc0ec06e02f00f7c010007d03d01c40dc06b02e014006001dff07d03d81dc0de03f5702000dc03e01e00dc06002f01500a40412e05701b80d603e01780b401dc7050813c03c010002df80fe07603701840bc01fff07203841b80d40678282000bc03e01e00e006002000f806801de80b403be80ec03bf407a01df4073720a904cdc82d4153f20b9054fc82e416ff20b904cc041fa0f9b10548246c415a091f4063c80c604063e20b1048f882c4153e20b1056e101080771010f2021,0x125a11f411741142111010ee1054100b0f710f010ec50e790e150dbf0d420cdf0c860c2f0be60b5c0ad10a2a09b7094408e0087c082507f3079c0752070806d60672060e05f905a2051804cf044503e10397034002ea026d024d022d020c01f901d701b501930171014f012c010a00e800d500c200ad008b00690047002600130000) else (if page < 18 then (0x2000e205d027813405e020008e781c40c205c027813405a020008d7e08f02480bc03e01d80dc04001f0070012700ac04d0115f81fc08003f81b80bc05b01df2033c138056026808ba11c0caa811007202000e205e0278134094020008803ba11c0c1c807103601900bc050027812808c030010007c02c00ee8470307201c40de064027f4238185c029c0e404001c40bc0500278134094030007554088013c09a03001000640236003881840b604f02680834019e0b004f8244110010dde16007002000b604f02680800235500fe07103701b00bc05c0278134094020008d840fe071027813404001100774238183900e206102d813c09a020008803b8816c09e02f015007c03b6004001840bc05c02800775883500b405602a77834419fc0c2e00fe078039010007103601900a004f01870307903c01c80700324741fc08003f81e40e206e03381780a1c0c2fc0fe07c03c81c807f03d01c80d406402f6222e883b817608e01700b22009003881400400110070032c0024812004f00f804801e004fe04001fc0f406e02f01700b604a01f006afc0fe04001fc0f405e02780be000fd07d03b01b80bb03e71c1ae0c9b4e0ba04f00e804401e8003f81e40d403f81c80c804f01680740237c07e01f40f407103601700797e07f02000fe079033817807ddac2f80fc03f81b00b805b00efe83cc1d80dcb001fc0c204f026808003bd08e061c707203240c804fe8217e0b803f81f80f207802000fe07203381780a004d8003fc1e40eb06f03581a80cf057823805d0007883b81d00d0057c001fe0f107583a01bc0db0686c507303901ac07203301900b40568003881b80d605c027813406000c8003f01e20ea07383901a80cf06601c2000ff07883b81ce0de06b8340192070fa07103701ac0a004d01800740190007f83f41dc0e407083781b60d08003fc1e40f1075039c1c80d606a033c198070ed610007f83b81ce0de06d82040e30007f83c41d40e8072036c1a80cf06601c2000ff07583841b60d606a033c0ed0007f83f41d60e106e035019f0007c83c41dc0e406a033c1920b0e3833c193bbc2020eb03901c00c8060f206a033c17c0a004f826812408e00f4001e20eb074035019e0b0b803c00f2071037019c0a00308003901c20d706a033c1920a0c900b901b00a2000ff075836c19e0be,0x1a721a0f199f191218e3187f1836178216b4165b15a7154114ea14941421138713231296124111ea11ab118910ef10a310250f8b0f320ece0e680dde0d7a0d230d000cb40c290bc50b610afb0acc0a750a1c096808dd0893082f07bc074c06ce065005e1057004d8046503da03690305029402710218019b014400e0007c004a0000) else (0x3081440935c08003700ec07003001780b404000ef006783200e206e03401840b004f02480c0040008d886739702b80dc03b01780b401dfe0f106f036c19e0bb8003e41e20ee072035019e0a9a701b80bc04f025012401c009a701b80d205e027812809200e8f015c07c02000f806401dbb8d620d4dd80d5c205f02bc001c20db06c0340140060f305f02f01760aae060f2011ff01fc0fa07103701780b605002681280190007883ac1a00be057823afc0fe03f81e80e205e02780fba01c0e3c09e02f00ec03e01d00758010006102b814009e019d6209302a53823c06e02f016c0a004f02300f804001f0074c024c031d08e0614e07201c40c805e027813409404600744009e049014807c0237c0ae01fbc05c010007903b01c40dc06802c01423c05e01b808003e007f803c00fd08e061c7072033c0c8007b0832810007203881b80bc05a02a014009e046018008801c00a0025c410007f03701840bc05702800f80415c08e007ff07c82dc12788025c0ae03700c005a026007002f30158090046822b541760a004e826b701780a004e82681291802c012405202000c805ad303901a80cf058028012208e0308084021c702b8126000e407083781b60d4068031c140060d34061028813f8010006102f01600a003e01e00e0060020e3815c00fdac2fc0fe03581840ae04f01be7306b833809374013c01e00964807702f816008e04580fc03fc7067821f901ac0cf02b01340450007983c01c20d0067832414007000f0063f010007f03e81c40dc05c02d814009a03c0187903901ac0cf02b0134045b40ba04f026c12408ab081b00b804f02680c004001100670307e03c81e00e404001840bc0500278134060020ed470307903900c90007903901c20db06a033c13b0007f83f41d80db05e02740f99e07d038813c09a04b0100047fc1c80e106d835019e09d,0x15361515149813f413dc1385133c12d81274121011b91194117c115b110410c810a310190fc20f5e0f460eef0e980e730ddb0db90d1f0cd50cb40c360bec0bcd0b740a9b0a1d09fc09cd095a091e08e20899084207b50792071406e20658063505cf059d056b050504e20499040e0377032102d8026701c00181011d00b900560000))) else (if page < 20 then (0xd505e02b014009d048007339835419c04fba00d504f007bf81e40b102780b403a011bf03f80fe07903b017809e03e017dd009701fc0dc0300178098025c0c1fc0d503f6ee06a833c0ce04f023f1c1cc0d504e0073f81aa09e01f80bf5419c0a7e006a818005fd08e0612e07201b80c803e01780a401c00bddc1c706a813e5c06701f00c005e02600774238183900de06402780bf901a80cf066024411808700868024411c08c0440043901ac0cc06401680ac04c02462005d80c4023e609c026012003955009e011007d841fc08003f81b80ce05e01800bc01d940bb055027412208e045802ab80dc03e01e00c005e02d011803320150090044821af007801f5883500b4013b00092048013c05e012007e5f02ae5f06ae5f072f2035019e0b005002741240910477903781a80cf05f027c13a092047007ac008003081780a004d00ee22057027805c01ed620e406a01fc0ee07203501900b4054bf02000fe06e02d813c07797c0cbac42fc0d404001fc0f407903701840a803ebf03f810007f03d018409e02f8003c81e20e406a033c1600add8a0f307803900e1c80e106d833c19a0bfe820f2076035019e0bf03901c3f41e20e406b833c16174013809200e7801c40dc06102f01400920300100027e81840bc05b02500f807803b015006ac007d030816c0a004f0106ee06a81680adbb8d360138003f81780b604f01e00ec05e02a00d6f027812f761a6c1a91e02f013c05e02000f806b770354098048fc04001fc0fa07302f017007c01d8f83f810007f03701840ae05001f0082e208003701840ae050027813404000eb001f40c205e02801340416104801b80bc0500278128060020008803800faa0bb050027c13b1406c02500f005e02d00d003801800b,0x140413ae137c134a12f41283121d11eb119f11621126110410d5104810160fbf0f660f030eba0e570e250de90db70d390cd60c660c2a0c0a0bd80b7f0b670b4f0b370ac70a4a09f309b4093408dd08c5083807d40770073106e8068206390607058a050e04b70485046003e303c2039d0346031402a4022601a8015100b9007d0000) else (if page < 21 then (0x16003881840bc05c0278083540ca04f011003f881b80c205e02801240400110075d0080835415809000e4440e206e03081780a004901800837703540c205f027ea82bfa11c0c2c20e404001fc0fa07a03301780b804f01f00f33983540f206102cf6b08003d81d00d503c6c506a81ce000ff07d03d81dc0beed60f107703b016006903381263807d03080f007602d01000740179cc1aa061028813f3985801aa07d03081780a004f0107582f81600af053023b2401f407a02efc06a81f00c2021b002000f206102b8140041c707303540c804f8003fc1ec0f2072037819e0be8003fc1f40f2072038419e0bed34554072035019e0cc0580248122089030813c0440200026f02f814009f04e826411c01ef1072035019e0c904e8248123e40e406782f815e0ad04900ba000f207883a01c80d406782c3c81e20e406f035019e0ca063023a000f207883901bc0db06a033c1980b004701b2000ff072035c1a00cf063027e000f207883901a80cf06482b75c19e0be050027012001e00e00600210007f83901ae0cf050027fa103a81cc0e406b01900b4056e406a033c1600a004902441180108003c81ce0e4070836c1a80cf06302bc1259e09f049023f5c19e0bb050027c03d0007f83901ae0cf05dc001c20d6068033c19209f04d024810c01e8003c81e20e406a033c1920b0054f9039c1c80de068033c18c0be05802bc12402e8003fc1d40e406f035c19e0be8083c81a80cf04f826812401ee406b833c12004f01d00b004401f009003c0097401aa09d048818404402100e4001fa0f207883901a80cf05801c2000f1076035419e0918003f41e40f107203501a00cf05801c2fd83c81c80cf05f02c011c03a01b00bae9155413c02200f004b3c124091047dd22d4808ae8169c045748b4e09e011007ad4827804401eb56022cf057824811fe40f1077839019ffe0f2077839019fe40ea0730393901680ac052809248114086,0x160515ae1572150314b71446140713f2133e12ff12b3128e124411de116d112e10bb1072104010040fad0f700f0c0ea80de70d840d210cbe0c5a0bea0b520aee0a8a0a0d09b6095008e00855082607dd0793070806970600059c053804a1043b03ca0380030202820236020701e201bd017e014c0134010500c9008d005e00220000) else (0x70308003f41aa0cf03f81840bc04f01800b40456108003f41aa0cf03f80e0060020ddc10007e835419e07f018008be01aa0cf05401e35419e081ff06a833f5413806a0330073a003ac1aa066fc06a81f00d4066fc06a81b00c2030016808003a005ce60e606a819c0c8047d504e0234115e00d5067eee0b003540f206101074107c03540f1aa0bb05000bc04401c007dd006a833c044021ddc0d503081465c0d505401b80ce03e01800bc05a0120070013a083f81aa07ed50678182fc0fe07c035410007f03e81ec0ee07202f00fba119cc2fc0fe07e03e01aa08003f81ec0bc03ed506780bb5419e090d5024004ee804b823c0d504f01b80c2030017808804000e00255409702b80dc03701800bc05a00e0026a82ec14009d0484b41aa0ba04801b806002f01680380192006b01800b404801d0088038018008d502774107d03b01aa07cd5056e7306a81978419e0be050027c12c08ec9017e09703c41aa0bc058028013a06e0308178092030017807801c006aa8110048014006002000e806402200eaa8110048013c092030010007402200ea701ec0dc05b028013c08c00ef004001f40e206e035816c0a003000ef030bf03f81f00d504001fc0ee07203501780b403ee8417e07f03981aa08003f81f40f2064030813c05f7d07f035410007f03e81e40c205c02780bc041fc0fc06a82000fe07d03c81940c205c02780f005ffc0fc06a82000fe07d03c81840b804f01800bc03a00c8003fc1ec0ee067827f8185f81fc0f806a82000fa06b03080be3805c01e008003a005,0x11cb113110c0105a101e0ffc0fda0f9e0f6c0f300ec00e740e450e230dd70da50d4f0d100cde0c460c140bf20b5a0ac00a9e0a7c0a5a09b3093308f7087907fc07e707a80793076e0718063005b0053004cc044f03a80301026901c5011400ca004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1393 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4728 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012000000000208000000000000000000080000002400080000001200400000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4729 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4729 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4729 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4729 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4729 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4729 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4729 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4729 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4729 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4729 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4729 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4729 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4729 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4729 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4729 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4729 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4729 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4729 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4729 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4729 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4729 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 49, refAt (1344+i.val)<4729 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1393) : refAt i<4729 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := seedPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := seedPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4729, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1393) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4729, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1393
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e900d5c142c0357050900d5c08d4035701d700d5c08cc03570a0100d5c06ac049308730124c1f8c049302ad0124c09dc049300bb0277406ae00f601ab8558806ae159201ab850f806ae153e01ab8276806ae06b601ab8275806ae05be01ab81ac806ae15a201ab8118806ae15b201ab856b806ae157201ab8559806ae154601ab8290806ae0a3e01ab818e806ae03c201ab856a806ae104a01ab8086806ae151601ab8543806ae035e01ab80d5809260ef2024980ca8092602ee024981ff8092607fa024983f580922076f0ab101dbc2b24076f027b01dbc202c076f0ab901dbc143c076f0a1701dbc0c84076f032f01dbc2014076f087301dbc07dc076f0ad501dbc075c076f01e1050040336159200cd85588033604f600cd82868033609da00cd85048033606ba00cd84058033605c200cd816580336154600cd855980336046200cd80af803360f4e00cd855c803360a1e00cd850b80336064200cd854f8033614e600cd84e180336085e00cd8330803360cae00cd825b80336019a03b7819780ede100603b7840280ede0f5603b7856080ede03ee03b782fa80ede013203b7832280ede03b603b7856180ede00fa03b68066c0fa4019b01cd0066c2acc019b02310066c1e9c019b0ad90066c2a8c019b015f0066c2ae4019b01170066c2ac4019b0ac90066c287c019b0a9f0066c13b4019b035b0066c13ac019b007b0066c0b7c019b05390066c09ec019b050d0066c2824019b035d0066c202c019b02e10066c0d5c019b05b30066c21dc019b04e90066c1424019b03f10066c2b1c019b01790066c10dc019b06f10066c2564019b00cd0203c02c4080f073d0203c267413b503f181f480fc6039a03f1855980fc6046203f183d380fc615b203f1855180fc602be03f1855c80fc6022e03f1855880fc6159203f1850f80fc6153e03f1827680fc606b603f1827580fc600f603f1816f80fc60a7203f1813d80fc60a1a03f1850480fc606ba03f1840580fc605c203f181ab80fc60b6603f1825880fc6083e03f1820380fc60c5a03f183bc80fc6121203f182fa80fc6086e03f1806780fc6133a099a81f4c12d407d30ab901f4c2a8c07d3023101f4c045c07d30ab301f4c057c07d307a701f4c01ec07d30ad901f4c2b5c07d301bb01f4c06e407d308b901f4c2adc083d02318558808c615920231850f808c6153e02318276808c606b602318275808c600f60231816f808c60a720231813d808c60a1a02318504808c606ba02318405808c605c20231856b808c6157202318559808c6064202318551808c614e602318287808c60a1602318284808c6157602318204808c613e6023182ba808c607e2023181cf808c615a6023183bc808c6086e023180ae808c613e20231838c808c612f202318309808c60cb602318329808c60c8602318560808c614260231831f808c60d2a023182d7808c607d202318199808c60596023182ab808c6084202318563808c602660231809b808c6155a02318388808c6155602318473808c6068202318208808c611060231818c808c60462046380eb8118e0b96046383088118e064a0463803881b5207d30ad701f4c0fc407d3050901f4c142c07d309f301f4c10dc07d3071901f4c25e407d3061301f4c196c07d3065301f4c190c07d30ac101f4c2ae407d30abf01f4c2a8c07d30a7501f4c2ac407d30ac901f4c287c07d30a9f01f4c13b407d3035b01f4c13ac07d3007b01f4c0b7c07d30abb01f4c2b4c07d309f101f4c2acc07d3015d01f4c108c07d3053901f4c09ec07d3050d01f4c282407d3035d01f4c202c07d302e101f4c0d5c07d30ad901f4c0fe407d3006d01f4c084c07d3013701f4c1bbc07d3099d01f4c15bc07d3049904cd4084e15660213856b8084e07f2021380368084e1546021382858084e0a12021382ba8084e0a1e021381cf8084e07e2021384f98084e086e0213838c8084e12f2021383098084e0cb6021383298084e0c86021385098084e0c7e0213834a8084e0b5e021380ae8084e153e021382048084e0ef2021385588084e15920213813d8084e10160213850b8084e0642021385398084e09d2021384f18084e10aa021385558084e126e021381a08084e0f4a021384f68084e0c42021382088084e0ad6021383078084e0fc6021384738084e062e0213810980fa6063203e982f280fa604020226803dc2ac400f70ac9003dc287c00f7035b003dc09ec00f7050d003dc13b400f70a09003dc0d7400f7080b003dc0b8400f70ad7003dc2ae400f70ab3003dc143c00f70a17003dc2a8c00f7073b003dc2a7c00f70a73003dc25a400f7050b003dc142400f702d3003dc281400f702bf003dc0b0c00f70adb003dc027400f7007b01f4c2aec07d3040901f4c27cc07d3041b01f4c15d407d303f101f4c0e7c07d3043701f4c185c07d3071901f4c1c4c07d3068901f4c25e407d3008101f4c184c07d3065b01f4c194c07d3064301f4c2b0407d30a1301f4c2b1c07d3063f01f4c04dc07d3013501f4c1a5407d3059301f4c16bc07d309fb01f4c20cc07d307e301f4c1fbc07d3087301f4c0c740115009d854f802761386009d8217802760cc2009d832b802760ef2009d83b48192200f70aa3003dc2acc00f7015f003dc1e9c00f70ac9003dc2ac400f7027b003dc143400f704ed003dc282400f7035d003dc202c00f702e1003dc287c00f702d3003dc281400f702bf003dc0b0c00f70adb003dc0d5c00f70a73003dc29bc00f70463003dc119400f7059b003dc0fa400f7009d003dc1dac00f50a6f855c829be15460a6f808b829be15920a6f8558829be04f60a6f8286829be09da0a6f8504829be06ba0a6f8405829be05c20a6f850f829be05a60a6f8502829be057e0a6f8161829be15b60a6f856c829be153e0a6f84e1829be085e0a6f8330829be0cae0a6f856e829be0c360a6f8322829be0c920a6f8329829be15820a6f83b5829be0cb60a6f856f829be0c260a6f8531829be14de056e856ec2b7415c304370570c2ae415c30aa30570c045c15c1) (ReplayFast.packedGroup 3 0x1fb808b807ee156201fb8564807ee143e01fb854f807ee09da01fb81ad807ee09d601fb803d807ee05be01fb82a5807ee0a7201fb856b807ee04f601fb8286807ee141201fb8405807ee06a601fb8287807ee142e01fb8190807ee09d201fb8285807ee0a1201fb8473807ee03ee01fb80fd808ce055a023383cf808ce04ee02338565808ce017602338267813ba03570ab100d5c2b2403570a1f00d5c2a7c035704ed00d5c0d6c035704eb00d5c01ec035702df00d5c0d64035703b700d5c09ec0357050d00d5c28240357035d00d5c202c035702e100d5c0b2c03570ad300d5c2b1403570ab900d5c2a8c0357023100d5c045c0357054b00d5c14e403570ad700d5c0d4c0357050f00d5c285c0357))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5990119c2abc0467050d0119c2794046704370119c2584046709fd0119c184c0467065b0119c194c046706430119c284c0467063f0119c1a540467036f0119c0db4046700b90119c27ac04670a9f0119c13a4046705090119c13b4046704f10119c1844046705410119c1114046702370119c08e40467081f0501407ee157201fb8551807ee0462) (ReplayFast.packedGroup 0 0x46703330119c143c04670aa30119c18340467))))
def a0 : List (Nat × Nat) := [(61,0x8003f41aa0cf), (78,0x6a82a006202f), (102,0x4b82000d506782a40ce026), (213,0x2000d506782a4112066), (253,0x80035419e088), (265,0x25c0d506782a00fc067), (280,0x80035419e07e), (281,0x1aa0ce05802a4110086), (500,0x2fc10007c035419e067)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1300fac18fc03eb069500fac0dbc03eb036d00fac02e403eb061100fac11d403eb049300fac1a3c03eb04f100fac14e403eb068b00fac030c03eb050b00fac13ec03eb054500fac29cc03eb065500fac278403eb06ab00fac18ec03eb063900fac18d403eb06c900fac2a7c03eb061b00fac020403eb058700fac111403eb044300fac10fc03eb044100fac150403eb054700fac280403eb01f50119c191c046705f10119c1de4046709590119c1a4c046705210119c0cac0467086d0119c1ccc046707350119c1cdc04670233011bc2734046f0a79011bc1a9c046f0a6d011bc1aa4046f076b011bc18bc046f06b3011bc1ae4046f0237011cc1d2c0473079d011cc1af404730379011cc1e940d8502378195808de14e60237832a808de153e02378329808de0c36023783bc808de13fe02378554808de067e023785538023a0467032b0119c1cd4046707330119c0c6c04670a730119c196c046706550119c2a7c046706530119c186c046707790119c1e7c046709d10119c1cbc046706210119c0cfc046709770119c027c011d01f58287807d6154601f58306807d60b3201f58557807d60a1a01f584f2807d6086e01f584b0807d613fa01f58309807d60cb601f58329807d60c8601f58509807d60c7e01f5834a807d6153e01f5830d807d60aba01f5843b807d60a1201f58276807d609d201f58275807d613b601f58249807d60d1e01f58539807d60caa01f581b7807d606da01f5805c807d60a4201f5828e807d6047201f5840a807d603ea0233811a808ce0466023783e1808de0f8e02378500808de09e202378308808de03b60237829c808de08ea0237834c808de0d1602378040808de046e023b8195808ee03c2021c811cc143c04730aa3011cc183404730599011cc2abc0473050d011cc279404730437011cc2584047309fd011cc184c0473065b011cc194c04730643011cc284c0473063f011cc1a5404730a73011cc195404730a9f011cc186c04730779011cc270c0473042f011cc198404730657011cc192c04730a15011cc19040473055d011cc21dc04730509011cc13b4047304e9011cc13ac047309db011cc0dbc0473036d011cc02e404730521011cc147404730697011cc271c04730239011dc133c0477025f011dc24d404770a57011dc11d4047704bd011dc12fc0477056b011dc03140477007f011dc00440477008d011dc1b6404770329011dc01340477073101e9408e60a1e023984e1808e6085e02398330808e60cae02398325808e60a1a02398551808e60c1a023984f2808e6086e023984b0808e6142a02398320808e614e6023984fe808e60c260239832d808e60caa023982cc808e6155e023984e3808e60ca602398321808e614260239831f808e60d2e02398199808e60d2a0239854f808e60c36023983bc808e60aba0239843b808e60a1202398276808e609d202398275808e613b602398249808e60d1e023981b7808e606da0239805c808e613d602398500808e609e202398308808e60a72023982a0808e608820239821f808e6088a0239823a808e60d1602398552808e606ea0239839b808e60466023982f1808e61042023983f2808e6047602398397808e60fda0a0280fac0ccc03eb050f00fac2a8c03eb060d00fac166403eb0aaf00fac143403eb09e500fac10dc03eb096100fac27f403eb061300fac196c03eb065300fac190c03eb0a1300fac18fc03eb069500fac2a7c03eb061b00fac157403eb087700fac142403eb04ed00fac13a403eb04eb00fac276c03eb049300fac1a3c03eb0a7300fac195403eb036f00fac0db403eb00b900fac27ac03eb081500fac08d403eb0a0100fac13c403eb061100fac08cc03eb053900fac150403eb044500fac11d403eb01db00fac1a2c03eb069900fac020403eb01f5011cc08dc0473032b011cc1cbc04730749011cc1fb404730a03011d408de088a02378221808de088202378539808de1546023784fe808de0c260237832d808de0caa0237854f808de0ca60237830d808de0ef202378321808de0c1a023782ae808de10ee02378284808de09da02378274808de09d6023782cc808de13b602378287808de134602378414808de0f5a02378047808de012202378540808de094e006680fac29cc03eb0aa300fac27f403eb061300fac196c03eb065500fac2a7c03eb065300fac186c03eb04ed00fac143c03eb060d00fac166403eb0aaf00fac143403eb09e500fac10dc03eb096100fac190c03eb0a1300fac18fc03eb069500fac0dbc03eb036d00fac02e403eb023500fac184403eb047500fac157403eb087700fac142403eb04e900fac13ac03eb09db00fac124c03eb068f00fac13c403eb053900fac1a2c03eb008100fac151403eb054100fac0c8403eb01f5011bc1e7c046f0831011bc160c046f09a3011bc237406fd02358287808d6154602358306808d60b3202358557808d60a1a023584f2808d6086e023584b0808d613fa02358309808d60cb602358329808d60c8602358509808d60c7e0235834a808d6153e0235830d808d614e60235832a808d60aba0235843b808d60a1202358276808d609d202358275808d613b6023581b7808d606da0235805c808d604be0235852b808d608ea0235825e808d60ad60235803f808d6046a02378197808de0f22023783cf808de13d2023784f7808de020a02378026808de002a0738811ac0c84046b060d011ac0dbc046b0867002ac29cc00ab0aa3002ac27f400ab0613002ac196c00ab0655002ac2a7c00ab0653002ac186c00ab060d002ac0dbc00ab036d002ac02e400ab050f002ac166400ab0aaf002ac143400ab09e5002ac10dc00ab0961002ac190c00ab0a13002ac18fc00ab0695002ac097c00ab0a57002ac11d400ab056b002ac01fc00ab055d002ac21dc00ab0509002ac13b400ab04e9002ac13ac00ab09db002ac031400ab0a7d002ac12fc00ab04bd002ac133c00ab0779002ac0c7400ab05e1002ac023400ab06d9002ac0ca400ab0055011ac24cc082d) (ReplayFast.packedGroup 4 0x1230aa30048c18340123055d0048c21dc012305090048c13b4012304e90048c13ac012305990048c276c0123036f0048c0db4012300b90048c143c01230aaf0048c1434012309e50048c10dc012309610048c27f4012306130048c196c012306530048c190c01230a130048c18fc012306950048c023c0123025f0048c295c012304750048c15ac012300c50048c29f4012304bd0048c2814012304cf0048c2a7c0123061b0048c124c012309590048c1a4c01230a730048c1954012308610048c01340123001504c04023e0a1e008f85518023e0c1a008f82cc8023e155e008f82868023e13ca008f821b8023e12c2008f84fe8023e0c26008f832d8023e0ca6008f83218023e1426008f831f8023e0d2a008f85398023e0caa008f854f8023e0c36008f83bc8023e0aba008f843b8023e0a12008f82768023e09d2008f82758023e13b6008f82498023e0d1e008f81b78023e06da008f805c8023e09e2008f83088023e0a72008f82208023e0886008f82228023e08ea008f82c38023e0d16008f84f08023e0102008f80fa8023e1346008f84148023e011e0091804f80246012202338419808ce0fea02338030808ce094e006680fac2a8c03eb060d00fac157403eb087700fac142403eb04ed00fac13a403eb04eb00fac166403eb09db00fac143c03eb0aaf00fac143403eb09e500fac10dc03eb096100fac27f403eb061300fac196c03eb065300fac190c03eb))
def a1 : List (Nat × Nat) := [(42,0xd5067028011a087), (71,0x35419c086), (72,0x35419c01d), (282,0xd506702c0122087)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d850b801b61592006d813d801b61016006d83cf801b603ee006d80fc801b603c2006d8500801b603ae006d804e801b603aa006d8048801b61572006d81a9801b615b2006d856b801b60a16006d8284801b613e6006d8118801b6077a006d81fc801b6086e006d83db801b60f56006d83b7801b60cea006d855f801b60846006d807a801b60ef60924802ac023400ab0329002ac024400ab005500364024600220091856b8024615720091855180246022e0091853a8024613e604368046c0044011b0ad70046c2acc011b07a70046c1ea4011b09ed0046c083c0831006d8286801b609da006d8502801b6011e006d8008801b61566006d8558801b60642006d8287801b6142e006d8564801b604f6006d8405801b60f3e006d80fb801b603f2006d80f0801b61402006d80eb801b6013a006d80ea801b6063a006d8195801b615b2006d855c801b614e6006d8046801b60c26006d832d801b600da0091832980246013600918056802460c8600918323802460122009384e78024e1446009385098024e0efa009383b781a620123065b0048c194c012306430048c004401230ab10048c1e7c01230ab30048c2a8c012307ff0048c1dd4012309910048c18840123098304fd4023e0022008f856b8023e1566008f85518023e02be008f80ae8023e15760ad28036c004400db0ab10036c0c8400db050f0036c285c00db0ac90036c09ec00db080b0036c1e7c00db01f70036c07e400db01e10036c280400db01d70036c196c00db06530036c191c00db01d50036c190c00db0ab30036c027400db0a730036c169400db0a130036c1a6400db076f0036c0cac00db0ab90036c288c00db04d50036c143400db04ed0036c282400db03530036c2b6400db0ad70036c142c00db05090036c024c00db09770036c01b4011f06210047c2b4c011f09830047c1c8c011f02ad0047c20ac011f02770047c1dec011f054b0435402360022008d8559802361562008d8190802360a1e008d850b802361592008d813d802361016008d83cf8023603ee008d80fc8023603c2008d85008023603ae008d804e8023603aa008d856c8023615ae008d855c802361546008d8286802360a16008d82848023609da008d84bc8023614c6008d854e802360cf6008d83398023614d6008d824880236086e008d83478023613e6008d8343802361212008d84f08023602fe008d84e9802360e82008d84aa80236038e008d81b982af200ab050d002ac13b400ab0a05002ac004400ab0ab3002ac2ac400ab0321002ac143c00ab0a17002ac2b2400ab027b002ac202c00ab079f002ac07dc00ab01f9002ac078400ab0a01002ac075c00ab009d002ac2b6400ab0ad7002ac2ae400ab0aa3002ac13a400ab04eb002ac142400ab048d002ac124c00ab0495002ac044c00ab0877002ac1a3c00ab00550046c184c011b09790046c19c4011b0a630046c2a74011b06790046c11b4011b04370046c27cc011b06870046c2784011b07a70046c2af4011b0acd0046c0374011b01c70046c2a4c0375005585518015600220055855c80156022600558194801561566005585588015606420055828780156142e005585648015604f600558405801560f3e005580fb8015603f2005580f0801561402005580eb80156013a0055826a801560a1a00558276801561412005581a98015615ae00558539801560a1600558284801560cb600558329801560c8e0055802a80236011a008f84ca8023e0f6a008f82558023e04ee008f81568023e041e008f83108023e0eea008f83d48023e12ee008f80548028a00ab0011002ac2ac400ab0321002ac143c00ab0a17002ac2b2400ab027b002ac202c00ab079f002ac07dc00ab01f9002ac078400ab0a01002ac075c00ab065b002ac194c00ab0647002ac190c00ab00550047c2a8c011f0ab90047c044c011f04950047c2acc011f009d0047c0754011f04d50047c0c5c011f032b0047c1434011f04ed0047c2824011f03530047c2b64011f0ad70047c147c011f050b0047c1474011f05090047c119c011f007d0047c288c011f0a130047c1884011f063f0047c1a64011f09830047c1a54011f076f0047c1c8c011f09ed0047c0ab4011f056b0047c20ac011f02770047c1dec011f054f0047c152c011f085d01c1402361546008d8008802361572008d8089802360926008d856c8023615ae008d8564802361566008d828680236011a008f83498023e1576008f83d38023e02be008f82e98023e038e008f80dd8023e06ca008f80c98023e1542008f8169819fa011b00110046c2ae4011b0ab30046c2a8c011b0a730046c2564011b0ad30046c10dc011b006d0046c0574011b09f10046c2afc011b00970046c037401b100558008801561566005585588015606420055828780156142e005585648015604f600558405801560f3e005580fb8015603f2005580f0801561402005580eb80156013a0055818e8015615ae0055855180156018a0055803f801560dae005584278015615760055810982b4a00230aa30008c2a7c00230a730008c14840023050f0008c1434002304e90008c13ac0023051d0008c1424002304ed0008c1834002309fd0008c0dbc0023036d0008c1574002305990008c2794002306130008c02e4002308770008c276c00230aaf0008c10dc0023065b0008c2584002306530008c1954002306430008c186c00230a130008c1de40023063f0008c1a540023008f0008c133c0023025f0008c295c002304750008c12f4002304bf0008c29f40023056b0008c03140023007f0008c0244002303d30008c0154002307310008c0ca40023009f0008c1a5c002300110046c1b640119009f802a8027e1546009f83068027e06da009f81b78027e011e009f812f8027e14ae009f80488027e07a6009f82908027e0a3a009f83cf8027e046a009f83f48087200ab0aa3002ac183400ab036d002ac0dbc00ab008f002ac097c00ab0a57002ac024400ab03d3002ac133c00ab0a9f002ac13ac00ab0935002ac07a400a9) (ReplayFast.packedGroup 3 0x9782878025e142e009785648025e04f6009784058025e0f3e009780fb8025e03f2009780f08025e1402009780eb8025e013a009780ea8025e15b20097855c8025e14e6009782858025e0a120097833a8025e0ce60097855f8025e12f2009783098025e0126009781d88025e0b360097809b825520127065b0049c194c012706430049c2a8c012700110049c2acc0127015f0049c023401270ab10049c0c840127050f0049c285c01270ac90049c09ec0127080b0049c1e7c012701f70049c07e4012701e10049c2804012701d50049c0cac012700910049c2b6401270ad70049c2ae401270a230049c284c012705790049c1a640127087104aa401b60022006d8559801b61562006d8190801b60a1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x50d0049c025c012704370049c258401270aa30049c004401270ab30049c02340127006d0049c057c012700550049c0d5401270ad90049c2ae401270a730049c13b40127048f0049c024c013f0955004fc1a3c013f0613004fc04dc013f0a9d004fc20cc0e2d009785518025e0022009785598025e011a009780368025e02be009785588025e0642) (ReplayFast.packedGroup 0 0x127))))
def a2 : List (Nat × Nat) := [(8,0x1aa0ce), (42,0x1cc0d504e826c05a00e), (54,0x1aa09d03f016807c02d), (70,0x6a827413603f), (71,0x3ac1aa06f), (72,0x1aa05f), (73,0xd504e826c0b405702800b403200e), (75,0x1bb81aa09d04d816805a00e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5af0014c01b4005300290015c033c0057008d0015c0ca400570ab10015c0c840057050f0015c285c00570ac90015c09ec0057080b0015c1e7c005701f70015c07e4005701e10015c2804005701d70015c0274005701d50015c0c5c0057032b0015c024400570ab90015c0d4c00570ad90015c2b5c005709c30015c10bc005706610015c195c0057064b0015c0d1c0057050d0015c142c005705090015c1a540057002b003fc190c00ff064f003fc194c00ff065b003fc184c00ff0979003fc1c6400ff0a6b003fc10dc00ff0961003fc27cc00ff0a15003fc2b0c00ff069b003fc197400ff07ab003fc1dbc00ff0775003fc027c00ff0925003fc03d40e0d002b8287800ae1546002b802a800ae0022002b8559800ae0b0e002b82d7800ae0d2a002b831f800ae00da002b8014800ae0b02002b8015801fe011a007f8558801fe0642007f850b801fe1592007f813d801fe1016007f83cf801fe03ee007f80fc801fe03c2007f8500801fe03ae007f804e801fe062e007f818e801fe14e6007f8509801fe0d0a007f84e7801fe041e007f83ba8028a00db09c30036c10bc00db06610036c195c00db0a9f0036c143c00db03970036c0fac00db06450036c1a5400db0a13031f40156011a0055800880156156200558190801560a1e0055850b8015615920055813d801561016005583cf8015603ee005580fc8015603c2005585008015603aa005580eb80156062e005580488015615b20055856b8015615720055855980156138600558217801560cc20055832b8015615460055854f801560a1a00558285801560a12005582768015600aa006d8202801b60812006d81bd801b60802006d81cb801b60c36006d81fb801b6076a006d81f5801b60c8a006d8347801b602be006d8329801b60f56006d8509801b60cb6006d831f801b60c26006d834a801b612f2006d8531801b60ad6006d838c801b6086e006d84f3801b6026e006d80e3801b60ada006d84aa801b60376006d8252819ea00ab0329002ac004400ab0ab1002ac0c8400ab050f002ac285c00ab0ac9002ac09ec00ab080b002ac1e7c00ab01f7002ac07e400ab01e1002ac280400ab01d7002ac2b5c00ab0ab3002ac2a8c00ab0969002ac13b400ab006d002ac024c00ab0055003fc027c00ff00a9003fc2aec00ff041b003fc1c4c0c2d00558048801560a1200558008801561572005581a9801560a160055856b801560a1e0055855880156142e005585648015604f600558190801561016005583cf8015603ee005580fc8015603c2005585008015609aa005582868015609da005585048015600aa007f829c801fe018e007f813b801fe055a007f8107801fe0126007f8036801fe092a007f8559801fe1546007f820c801fe02be007f803f8025a018f00110063c2a8c018f04eb0063c142c018f07b5027c4025e0022009785588025e0642009782878025e142e009785648025e04f6009784058025e0f3e009780fb8025e03f2009780f08025e1402009780eb8025e062e0097804b8028a00ff006d003fc023400ff0329003fc004400ff0ab3003fc2ac400ff0321003fc143c00ff0a17003fc2b2400ff027b003fc202c00ff079f003fc07dc00ff01f9003fc078400ff0a01003fc075c00ff009d003fc0c7400ff0aa3003fc29cc00ff00c5003fc01fc0b1d00a98008802a6157200a983d5802a6156600a9804e802a615b200a9856b802a614e600a984be802a6013e00a983b780fe20147050f0051c0fbc0147037d0051c284c0147056b0051c18fc0d29009f80488027e0022009f856c8027e1566009f85518027e0eea009f803e8265a012f0011004bc2ae4012f07ab004bc2acc012f009d004bc2b64012f09c3004bc10bc012f0661004bc195c012f0a73004bc190c012f064f004bc194c012f076f004bc25f40cb9009380368024e092a009380468024e0652009380088024e1566009385588024e0642009382878024e142e009385648024e04f6009384058024e0f3e009380fb8024e03f2009380f08024e1402009380eb8024e013a009380ea8024e062e0093818e8024e15ae009384e18024e085e009383308024e0cae009383258024e1546009385398024e06e6009381d88024e077a0093850a8024e02be0093834d8024e0d2a009382b58024e018a0093803f8163a00db00550036c0d5400db008d0036c0ca400db00110036c2acc00db0ab10036c0c8400db050f0036c285c00db0ac90036c09ec00db080b0036c1e7c00db01f70036c07e400db01e10036c280400db01d70036c027400db01d50036c0c5c00db031d0036c270c00db042f0036c198400db06570036c192c00db0aa30036c29cc00db050d0036c13b400db006d0049c057c012700970049c10dc012709610049c285401270093004fc0ee4013f03bb004fc0e3c013f0373004fc1a6c013f068f004fc1a54013f0717004fc15ac013f0081004fc031c0b1d009385518024e0022009385598024e011a009380368024e02be0093802a8024e0a72009385588024e0642009382878024e142e009385648024e04f6009384058024e0f3e009380fb8024e03f2009380f08024e1402009380eb8024e013a0093826a8024e0122009382868024e09da009385048024e1572009381a98024e15b20093856b8024e14e6009382758024e0a16009382848024e0f56009380498027e0196009f85318027e09f2009f83098027e04ee009f832d8027e055a009f83298027e041e009f83238027e0c42009f83b7825f2012700110049c2ae4012707ab0049c2a8c01270ab30049c02340127006d0049c057c01270ab10049c2b240127080b0049c09ec0127050f0049c285c012703210049c1e7c012701f90049c086c012703290049c07dc012701e10049c2804012701d70049c0274012703170049c024401270ad90049c13a4012704eb0049c142c012705090049c13b401270093004fc21dc013f09db004fc19ec013f00fd004fc25e4013f056f004fc184c013f0133004fc04dc013f01cd004fc26441531) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa170014c0c8400530ad70014c2a7c005305210014c13ac0053050b0014c1474005305090014c1e7c005301f70014c07e4005301e10014c2804005304d50014c1344005300290015c24c4005707c30015c1f44005707e70015c287c0057035b0015c0b7c0057054b0015c09dc005702ad0015c0cb4044d00298008800a6156200298190800a60a1e0029850b800a615920029813d800a61016002983cf800a603ee002980fc800a603c200298500800a603aa002980eb800a601220029856c800a6157200298551800a600aa00298067800a60052002b822f800ae072a002b81c7800ae155e002b83d5800ae01fa002b8497800ae025e056e8014c2a8c005300550014c004400530ab30014c161c0053) (ReplayFast.packedGroup 2 0xae0022002b83e1800ae00f6002b819f800ae0052002b8048800ae15b2002b855c800ae08ba002b8230800ae0722002b8557800ae073a002b8402800ae12fe002b8086800ae00ce002b80988236a005300910014c00440053050d0014c13b400530ac90014c282400530ab10014c202c00530ab90014c0d4c0053027b0014c143c0053))))
def a3 : List (Nat × Nat) := [(20,0x1aa09d), (21,0x6a82f402600c), (54,0x15541aa02c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b004bc184c012f0979004bc1c64012f0437004bc2564012f09f3004bc2424012f07a7004bc025c013f07b7004fc1eec013f0055004fc2b14013f01cd045c4025e0022009785598025e0f4e0097818e8025e00fe009780498025e1052009783bc8025e09d6009780148025e153e009782f08025e0636009780488025e15b20097856b8025e15920097855c8025e1562009781a38025e00f60097850f8025e00ce0097839e8025e06b6009780e68025e026a009780da8025e021a009780dc8025e116e05f88044c004401130ab10044c2b240113080b0044c09ec0113050f0044c285c011303210044c07e40113031d0044c01dc011303590044c023c0113007f0044c024c01130ab30044c1de4011304b70044c023401130089004bc184c012f0695004bc196c012f063f004bc194c012f064305094024e0022009385598024e0ef2009385648024e1572009385588024e01260097803d8025e143e009781ad82b3a012704710049c11b40127098f0049c10dc012709590049c004401270ad70049c0e1401270ad90049c2b2401270ab90049c2acc01270aa30049c1edc012707bb0049c1cf4012703810049c0434150d008d8048802360022008d856c8023615ae008d8564802361572008d8559802361546008d8285802360a12008d84bc8023614c6008d838c80236086e008d84f98023613a6008d8033802360f6e00548044c0d640113008f0044c01dc0113007f0044c20a4011300110044c2acc011307790044c14e401130ab10044c2b240113080b0044c09ec0113050f0044c285c011303210044c07e40113031d0044c13ac011300290044c2a7c011305e10044c0c6c011300910044c1434011304ed0044c282401130ad90044c2b5c01130aa30044c147c0113051b0044c15ac011300b70044c01c4011300890046c08c4011b05830046c1e9c011b08530046c0d5c011b00ad0046c071c011b06ef0046c1df4011b08b90046c0fa4011b03610046c0cec05f10089800880226156600898558802261592008984058022604f60089828780226142e008981908022603f20089818e8022609d60089801480226153e008982f0802260636008982b58022600e20089855180226016e008983bc80226096a008982868022612d2008982768022609620089830b802260cfa0089834880226065a008982678022603ee0089818c8022615ae0089855c802260f82008983dd80226044e00898192802260da60089836a8022610a6008984f9802260d060089821b82b1a00ff0029003fc024400ff0011003fc2b6400ff0ad7003fc2b2400ff0ab9003fc2acc00ff09c3003fc10bc00ff0661003fc195c00ff064b003fc2a8c00ff0a9f003fc143c00ff03cd003fc0e4400ff03c9003fc0dd400ff09a3003fc2b5400ff03d5003fc1de400ff0a15003fc190c00ff069f003fc194c00ff0695003fc196c00ff05af003fc184c00ff09d3003fc298c00ff0055003fc1edc00cd00778047801de06b200778196801de002200778558801de159200778405801de04f600778287801de142e00778190801de03f20077818e801de09d600778014801de153e007782f0801de099e0077818d801de03ee0077818c801de0a1a00778276801de14120077855c801de1566007784e1801de085e00778330801de0cae00778325801de1546007783fa801de100200778401801de0f5600778402801de079a007781c8801de0792007781ba801de15aa007781d4801de142a007780ed801de0d3e007781e5801de0d2a007782b5801de0b5e0077805b81d0a0057008f0015c0d64005705390015c0cb4005700110015c2ac4005703210015c143c00570a170015c2b240057027b0015c202c005701f70015c00a40057050d0015c13b400570a090015c2b5c00570ab90015c147c005704e90015c146c005705090015c1d24005707c30015c1f44005702310015c160c005702270015c0d5c005700770015c00ac00ff07ab003fc201400ff0ad5003fc0ea400ff01db003fc080400ff02cd003fc0f4400ff0363003fc0be400ff0181017a400ae0f86002b80158019a00ef0011003bc2ac400ef0ac9003bc202c00ef027b003bc143400ef04ed003bc282400ef0583003bc08c400ef007b003bc143c00ef0a17003bc0c8400ef01f9003bc0c7400ef04eb003bc00a400ef0a9f003bc178400ef04cf003bc07dc00ef0319003bc2b6400ef0ad7003bc2ae400ef0ab3003bc2a8c00ef051f003bc13a400ef051b003bc142400ef097f003bc037c00ef0a63003bc2afc00ef066b003bc184c00ef0437003bc10cc00ef065b003bc256400ef0435003bc194c00ef073d003bc29ac00ef0643003bc186c00ef0693003bc268c00ef0779003bc043400ef0a87003bc18b400ef02cb003bc0be400ef05e5003bc0d8400ef0201017a4019e0022006781188019e00f6006780148019e01220067855c8019e06a60067856c8019e1546006782878019e0a16006782848019e0ada006780928019e00aa006783098019e0cb6006783298019e0c86006784d18019e1166006780828019e021a0067839e8019e12b20067821b8019e131e00678078819d200ab0091002ac004400ab0ab9002ac2a8c00ab050b002ac142400ab0979002ac298400ab0719002ac1cf400ab0959021b400ae0022002b8559800ae0f86002b8118800ae0f4e002b803d800ae0e92002b8048800ae15b2002b856b800ae0a3e002b8286800ae0a36002b80e6800ae0b92002b80dd800ae0372002b8347800ae06c2002b8015801560ca60055832d801560c260055855a8015606c602f88015c0244005700110015c2b5c00570ad90015c2acc005707c30015c08c4005707a70015c0734005701b90015c04d4005701370015c04e400570ab10015c2b240057080b0015c09ec0057050f0015c285c005703210015c07e40057031d0015c00ac00ab0a1f002ac0d6c00ab033f002ac07dc00ab0a9f002ac190c00ab061b002ac1de400ab0089002ac1df400ab09f5002ac01dc00ab04c7002ac06ac0c8d) (ReplayFast.packedGroup 3 0x8984058022604f60089828780226142e008981908022603f20089818e8022601220089856c8022615ae0089855c802261566008982dc802261052008980448024e092a009381cf8024e1332009385578024e0bba009383d38024e086e009384bf8024e0382009380988024e0372009380338024e0f760a8e8044c004401130ab10044c2b240113080b0044c09ec0113050f0044c285c011303210044c07e40113031d0044c01dc011303590044c023c0113007f0044c024c011304b10044c12dc011300910044c2b6401130ad70044c2acc01130aa30044c14340113050b0044c1424011304ed0044c0224012f09cb004bc033c012f05af004bc1a54012f063f004bc284c012f0643004bc194c012f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xab90049c298c0127032d0049c2ac401270ac90049c202c0127027b0049c143c01270a170049c0c84012701f90049c0c74012704eb0049c00a401270a9f0049c1784012704cf0049c07dc012703190049c1f04012707b70049c089c012700550049c0c940da90089825a8022606b2008980478022600ee0089803f80226002200898558802261592) (ReplayFast.packedGroup 0 0x1270aa30049c00440127))))
def a4 : List (Nat × Nat) := [(21,0x1d60d505e828013e09a), (42,0xce616007e03540a0020), (51,0x16008003540a0020), (59,0x1d60d5050027c134021), (63,0xd503701a804001c), (68,0x3ac1aa0a004f82680ce02d), (70,0x19cc1aa06e03380c004000e), (73,0x19cc2020d5050027c134046013008001c007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71d003fc183400ff0121003fc0cb400ff07cd003fc109c00ff068d003fc1f0c00ff07c1003fc0dac00ff0369003fc14f400ff053b003fc01fc010306010040c02ac010301330040c070c010300810044c10940113056f0044c0214011304290044c205c0113042b0044c2674011309870044c176c147500858289802160a6e0085852c8021601f60085848b81812010307cd0040c14dc010309ab0040c25e4010306130040c196c0103036b0040c0da4010307b90040c1ef40103042b0040c10a4010307b10040c05f4010309f70040c158401030a5d0040c06540103077d0040c27640c41007f8090801fe0f96007f82aa801fe0a2e007f82a9801fe1082007f847d801fe0652007f81288188200f707b102e6401de0a7a0077829d801de0a260077829b801de023e0077808d828ea00db065b0036c1f1400db07c10036c1e9400db07af0036c246c00db06550036c197c00db0a010036c08b40481006783a88019e004a006784208019e02da05ce802ac1e5400ab0353002ac0cb400ab02a9002ac293c00ab07c1015b4005e0882001781b78005e06da001782cc8005e0172001784eb8005e002e0055800780156080600558205801560732005581f68180a005700250015c1f2c005708410015c070c03750029805d813ba002304eb0008c143c00230a9f0008c004400530ab10014c2b24005303210014c285c0053027b0014c202c005300290015c0154005701f90015c00ac00cf031d0033c13740bc100558048801560022005582868015609da005585648015614120055855c8015606a6005585588015604f60055828780156142e0055856b80156154600558274801560a1600558284801560f8e005583f18015603f60055850f8015600ce00558156801560a72005582a58015604ee0055805d8015609aa04ee8015c00a4005700910015c00440057050d0015c13b400570ac90015c282400570ab10015c202c0057035d0015c2ae4005703530015c09ec0057050f0015c285c005703210015c2b5c00570aa30015c2a7c005704e90015c13ac0057050b0015c1424005701f90015c0c74005705e10015c133c005704e10015c00ac00ab02ad002ac09dc00ab00bb002ac13bc00ab086f002ac150400ab035b0172400ae0022002b8558800ae1592002b8405800ae04f6002b8287800ae142e002b8190800ae03f2002b818e800ae09d6002b8014800ae153e002b82f0800ae09be002b8267800ae03ee002b818c800ae0a1a002b8276800ae1412002b81ae800ae15ae002b855c800ae1386002b8217800ae0cc2002b832b800ae09d2002b8285800ae065a002b801580156140a00558033801560f82005583e1801560f6e00558113801560ab2005580388015600ee005581ad8015605ca00558161801560bca005580368015604020055825d8015600aa007b8560801ee14b6007b80a88191200ef0011003bc2b2400ef0067003bc1edc00ef050d003bc13b400ef0a05003bc2ac400ef080b003bc09ec00ef050f003bc285c00ef0321003bc07e400ef031d003bc13ac00ef0029003bc2a7c00ef05e1003bc133c00ef01f7003bc0c6400ef0091003bc282400ef0ad9003bc2b5c00ef0ab9003bc2acc00ef09c3003bc10bc00ef0661003bc195c00ef0aa3003bc13a400ef0865003bc0b0c00ef009d003bc179400ef0201003bc01b400ef04bb003bc056c00ef0055003bc2b0400ef07f5003bc1ffc00ef0805003bc296c00ef0645003bc0f5400ef0191003bc020400ef008b003bc0714037500558551801560022005585598015602b600558014801560a1e0055802a801de0c260077832d801de0ca600778321801de00ee09a2802ac004400ab0ac9002ac1eec00ab07b7002ac2b6400ab0ad7002ac2ae400ab0ab3002ac2a8c00ab050b002ac142400ab0979002ac298c00ab0719002ac015400f70437003dc073400f70959003dc2a0c0e7900778008801de15660077804e801de15b200778539801de0cb60077832f801de0c4200778425801de0ca600778413801de010a0077841a8191a00e3033d0127401b60022006d8564801b600ce006d83dd801b615b6006d8559801b6013a006d83db801b60a1a006d8276801b6140a006d81aa801b60052006d856c801b615ae006d855c801b61546006d84b4801b615aa006d8568801b6021a006d8543801b61576006d820d801b60d1206168033c004400cf0ac90033c2ac400cf0a9f0033c13ac00cf04ed0033c01ec00cf0a1f0033c0d6c05bd002b8008800ae1562002b8564800ae1016002b813d800ae0a1e002b850b800ae0642002b80fc800ae063a002b8275800ae0052002b854f800ae0bc2002b8270800ae099e002b8286800ae09da002b8504800ae1546002b8274800ae0a12002b829c800ae06b2002b8047800ae00560067803b8019e00fe00678033801b615a6006d8038801b600da0089813b80226017604ee8038c004400e30ab30038c2b5c00e30abb0038c1e9c00e300910038c2b6400e30ac90038c2ae400e30aa30038c143400e304ed0038c1edc00e307bb0038c1cf400e30ac50038c209400e3010d0038c263400e30a890038c1a3c00e306870038c2a3400e304370038c0734158d006d8008801b61562006d8564801b61016006d813d801b60a1e006d850b801b60642006d80fc801b6063a006d8275801b60052006d854f801b60bc2006d8267801b603ee006d818c801b60a1a006d8276801b61412006d8290801b609d2006d828d801b60b06006d80d5801b606ae006d82f2801b6059a006d8193801b61032006d83a7801b60442020a8033c01dc00cf008f0033c004400cf0ab10033c2b2400cf080b0033c09ec00cf050f0033c285c00cf03210033c07e400cf031d0033c13ac00cf00290033c2a7c00cf05e10033c0c6c00cf0ab90033c2acc00cf0aa30033c022400cf037b0033c186c00cf006d0033c194c00cf05af0033c15ac00cf065b0033c02dc00cf00710033c184c00cf0a630033c023400cf009d0033c024c00cf0067004bc04dc0199) (ReplayFast.packedGroup 4 0x2360022008d829b802360a26008d828b802360a2a008d82bf8023607e6008d84d58023612f2008d8309802360cb6008d8329802360c86008d8509802360c7e008d843d802360bda008d850b802360f8e008d83e28023603ee008d818c80236137e008d851c802360742008d834a80236083a008d830a802360112008d8334802360c0a008d80ef8023603ba008d80ec8023611ea008d81fd80236077e008d830880236007e008d83b78011a011300110044c10a4011307c10044c0dac0113074d0044c1554011305170044c1544011305370044c0d0c011305df0044c078c01130a010044c134c011304d10044c075c0113024d0044c0fec011304130044c051c00f500818008802060a2e008181d08020607e60081829b802061356008184bc802060c260081832d802060ca6008183218020614260081831f802060d2a0081820e802060c2a00818289802060a2a008182bf802060e3a00818306802060f8a008183e38020610f60081850b80206137e008181eb802060bda008180fb802061472008181b580206084a008184938020614a2008182738020603c600818282802060a0e008183348020614020081845a8020603aa0081821580206077e008180868020601fa0122803fc004400ff0517003fc0e8400ff03f3003fc14dc00ff09ab003fc25e400ff0613003fc196c00ff0653003fc190c00ff0a13003fc18fc00ff0695003fc107400ff0615003fc144c00ff0515003fc15fc00ff))
def a5 : List (Nat × Nat) := [(8,0xd5), (11,0xe383cc15809c027813002200d), (20,0x3981ac0cf064031c10c04f), (21,0x3f813c08003f81e80dc05e027807c034011), (42,0x7083701a00cf04f827413208e), (51,0x9e04001fc0e2068027807c034011), (54,0x19202020ee049023807e01f), (56,0x1f40be05e02ec15409a), (59,0xe840f3032017c09e01f), (61,0xbc03e010007f03c81a00b0037), (63,0x4041e60f003f81c009e037010007c02200e), (64,0x16008083cc1e00e0038013c040010), (66,0x1a682c00f306782000f206102c8140044020), (68,0xbc04041f00f3078024411a08903f81c00b0049), (70,0xbc04602020f807983c019e07f0380160040010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1298019804a606ca012980cc804a60fea012983ac804a606220129804a804a60f0a03ce8091c0044024709b30091c27040247066d0091c10cc0247096b0091c10dc024708ef0091c23b40247096f0091c19bc024704e70311404360022010d841e804360fc2010d83e980436146a010d82d58089201fb08290045403d6064200f58465803d6025a0a7e806ec045c01bb0155053d400560eb2001581908005606560015809480056025a00158098800560066001584088018a001f00110007c10f4001f06430007c284c001f063f0007c0cb4001f04390007c0c74001f00150007c003c01bb061b006ec21ec01bb01f3006ec204c01bb07e3006ec1684147100cf8375806b2019b036d0066c0dbc019b05170066c1814019b06690066c0964019b0a010066c031c019b07a10066c23e4019b092303084032e0a2e00cb82a98032e0aa200cb83c28032e06d200cb848c8032e140200cb80638032e0f8600cb82c48032e04f203128063c0cf4018f05c70063c139412c500b982a2802e60a8e0a688053c1e1c0f1d009b80088026e0c16009b83108026e0c26009b84bc8026e0e1a009b82198026e0c4a009b846c8026e0b1a009b82c88026e0916009b82398026e082a08a68037c01bc013707a5004dc250c01370729004dc1c3c01370945004dc026c0be900a584ab80296009600a5805380292016b0529005ac151c09dd00ad81b7802b6016a036c8055c1654015703a30055c24e4073500a98150822d2014701f10051c135c0147036f03064020e0f52008380ab8020e0f460083819b8020e06ba008382b58020e0b5e008380418170a013f007d0045402760022009d80ec8027609ce009d84ef8027613ba009d83068027609e6036e804bc204c012f01e500fe4023e03de008f80f582802011b00110046c0204011b041d0046c14dc011b09ab0046c1854011b05130046c145c011b05150046c15fc011b03a10046c0fcc011b09790046c184c011b065b0046c194c011b06430046c284c011b063f0046c1a54011b00910046c024c011b06010046c16f4011b03210046c1554011b05510046c197c011b058b0046c092c011b03250046c0804011b02050046c0cc4011b03bf0046c1844011b00010046c0224011b06d10046c2124011b00310046c0fec011b075b0046c08a4081d00898289802260a6e0089849d8022601660089848b8181200a3032d0028c14f400a3053b0028c144c00a305370028c251400a307af0028c15ac00a3071b0028c01a400a300430028c0144147500818008802060a260081828b802060a2a008182bf80206083a0081829b802061356008181d08020607e6008184bc802060c260081832d802060ca6008183218020614260081831f802060d2a0081804880206065e008183a9802060eaa008183ab802060eb2008181f380206077e008182128020607ae0081851a802060552008182f780206149e0081802a802060f820081814f80206122a05de801dc004400770513001dc145c00770515001dc15fc0077041d001dc14dc007709ab001dc0e84007703f3001dc25e400770613001dc196c00770653001dc190c00770a13001dc18fc00770695001dc0244007707c7001dc1f140077087b001dc285c00770a39001dc17b4007709bf001dc07dc007703d7001dc00ec010307ad0040c0efc010301dd0040c0754010305df0040c078c1401003b8008800ee0a26003b828b800ee0a2a003b82bf800ee07e6003b829b800ee1356003b84bc800ee0c26003b832d800ee0ca6003b8321800ee1426003b831f800ee10f6003b820e800ee0742003b834a800ee0122003b850b800ee0f8e003b83e2800ee0bda003b80fb800ee1472003b84df800ee0102003b83de800ee0852003b8047800ee0f82003b83a6800ee0aaa003b82a8800ee0112003b80c5800ee011a003b81a1800ee0bbe003b80f1800ee1402003b8269800ee09a2003b80ea800ee03ae003b8126800ee1536003b81df800ee07f6003b8209800ee07ce003b801d824ba011b00110046c0c64011b05130046c145c011b05150046c15fc011b041d0046c14dc011b09ab0046c0e84011b03f30046c25e4011b06130046c196c011b06530046c190c011b0a130046c18fc011b06950046c0244011b06150046c19a4011b06050046c077c011b01dd0046c0764011b08f50046c0fec011b03bf0046c1844011b003f0046c1dbc008d00898008802260a260089828b802260a2a008982bf8022607e60089829b802261356008984bc802260c260089832d802260ca6008983218022614260089831f8022610f60089820e8022607420089834a8022601220089850b802260f8e008983e2802260bda008980fb802261472008984df802260102008983de80226085200898047802260f0600898216802260c2a00898049802260112008d80468025e0cd2009783028025e03ba009780ec8025e11ea009781df8025e0c220097808e8025e02f60097801f8025e127606e48040c0044010305130040c145c010305150040c15fc0103041d0040c14dc010309ab0040c0e84010303f30040c25e4010306130040c196c010306530040c190c01030a130040c18fc010306950040c0244010307c50040c1f1c0103087b0040c285c010309bf0040c0f5c010305ed0040c07dc01030a390040c0c74010306150040c024c010307c30040c1f04010305550040c154c010304250040c24b401030081004bc2944012f0131004bc078c012f0505004bc079c012f0507004bc183c012f040d004bc22d4012f0829004bc10ac012f0a65004bc0434012f0621004bc018c012f032901284024e0022009383058024e10f2009381b78024e06da0093848c8024e0c0a0093805a81842012300110048c18540123060d0048c1c740c4d008f80088023e0a2e008f829b8023e011e009181a18024601fe009182ef80246077e009180f18024603aa0a008047c0044011f041d0047c14dc011f09ab0047c1854011f03f30047c19a4011f06050047c0774011f08f50047c03e4077d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x66d0097c10cc025f096b0097c18ac025f09b30097c2714025f072d0097c10dc025f09c10097c234c025f09090097c254c025f00d70097c25c4025f05d70097c17bc025f05e70097c188c025f07150097c0d3c025f04e70097c19fc025f066f0097c054c10b501298008804a60e5a012984b5804a6086e01298469804a601d601298484804a612a601298190804a606a2012982db804a609520129846c804a60cee012981a4804a6091e012982ae804a6023a012984b3804a6093601298347804a60c1a01298340804a60c5601298503804a60bde0129844a804a6120e0129844e804a6140a01298345804a60cfe0129812e804a61132012980a4804a6146e0129843a804a602d2012980b8804a60dea) (ReplayFast.packedGroup 2 0x2a3001100a8c19b402a3043300a8c271402a3049300a8c123c11b1014780088051e0cda014782198051e12d6014783158051e1382014784d98051e138a014783968051e086e014784848051e12a6014782738051e1162014783378051e0c1a014780a98051e0bae014782f78051e0e2a067e8097c0044025f))))
def a6 : List (Nat × Nat) := [(7,0x2fc039019e0be04f807401a00b), (10,0x3800c205e02e01600a001d00d004401c00c), (29,0x10107983c00e0010), (40,0x1d08aa811e07981900bc037010007c01c004), (55,0x28813c06e030017808003e007), (64,0xf307801c0042011), (65,0xaa808003881b00a004f01d80bc00c004), (68,0x1a681e60cf027811c044007), (70,0x7983c017c0b804f81c006c011), (71,0x4f824812208f), (72,0x6c42aa03380a8004), (73,0xd8869a2aa033c09c004), (75,0x2b414009d0488238110010), (77,0x5d01980b4056027013009003a), (78,0x390192091047023010e010), (79,0x12c05601b007803b01800bc05a00c), (81,0x24411e087), (82,0x2e813c07a02f00f807803b019007c03a00e), (83,0x7f83f41ca0bb), (84,0xfd07983b019a09d), (85,0x9303f01e00e6036), (86,0x71c092007), (90,0xf7064031c10c046), (92,0x2000ff07d039c18e0be), (99,0xf305f02f017608b), (101,0x1c707f83cc19e0bb), (102,0x69a2aa071c1e60be05d8120044004), (103,0x7e03680fa07a03a01b00bc05c02d812807801a), (110,0x7f03881840a004f024808002200e), (122,0xe206102f01700a004f010004401c00c), (126,0x9602b00d803001680a803a00c), (134,0x1e40cf058827c13401e), (145,0x74232f85c029c08003881a40bc050027812806000e), (148,0x35884001e00e404381900be054027812806002a00d804401c00c), (151,0x32f85382000f005002000dc06002f014009e04a0180038018009), (163,0x74232f84001920a003881b40c004f), (168,0xcbe073)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b00afc06ec02bf00fb00afc11dc02bf01cf00afc18b402bf07bb043e405760022015d8273805760c46015d8401805761002015d83fa805760f8a015d81b5805761382015d84d980576138a015d8336805760866015d83968057612d6015d821b805761212015d83408057602fe015d8078805760372015d80e78057603a2015d809a805761412015d83dd8057605aa015d853380576030a062c809ac0044026b066d009ac10cc026b096b009ac10dc026b09c5009ac1cb4026b09c1009ac26cc026b085104694045e00220117806f8045e06a6011783368045e0866011784e28045e133a011780928045e130e0117846c8045e01e2011783378045e09ce0622806fc037c022f097f008bc19bc022f04e703114039e002200e781a98039e0cda00e782198039e12d600e7821b8039e138a00e783968039e138200e784d98039e11a600e780738045e024a011784858045e01e2011783378045e09ce06228043c0044010f03670043c0dac010f066d0043c10cc010f096b0043c10dc010f01510043c2714010f072d0043c1a3c010f09b30043c2704010f07170043c2424010f06810043c0554010f09590043c0734010f01750043c021c022f08d3008bc039c022f08af008bc19bc022f04e7008bc188c022f0851008bc1fcc022f01b9008bc06ec022f019304db4021e00220087809a8021e031a0087809d8021e039a008783e28021e0f86008783e08021e06d6008783368021e0866008784b58021e086e008780a88021e138a008783968021e0d1e008784d98021e13820087838b8021e0abe008783068021e0d16008784848021e0d02008780aa8021e12a6008781ae8021e1412008782f98021e0f76008783168021e119e008780bc8021e1172008781b28021e0326008780ca8021e0e82008784178021e1076008783f88021e0fe6008783fa8021e0f9a0087846c8021e0cee008784e48021e0692008782b48021e01e6008783738021e030a008780c38021e06ae008780d28021e034e008781728021e05ae0087816a8021e0a9a008783378021e08e20087806f8021e022e0087836f8021e121a008780608021e010e015d818b805761402015d80458057602b6015d810b801c202b707c500adc1f0402b703e500adc0e3402b701ed02bb4022e0022008b84e28022e0cda008b82198022e0e5a008b84a98022e042a0a268043c0044010f07c50043c1f04010f09c50043c19b4010f04330043c1cb4010f096b0043c10dc010f09610043c254c010f09c10043c15ac010f06ff0043c1a54010f00870045c18fc0117008b00adc284c02b7064d00adc191402b70a1900adc28d41435011780088045e08e2011783e28045e0f82011784e28045e0cda011782198045e0e5a011784b58045e086e011784b08045e12a6011784e08045e09020117806c8045e063e011782288045e089a0117850d8045e0df6011782b58045e0c96011780168045e0d2a0117850a8045e14320117800c8045e0d3e011781088289a01d300110074c0c8401d300e9008bc04b4022f0757008bc00cc022f0441008bc00c4022f09c1008bc26cc022f09c5008bc19b4022f0433008bc1cb4022f096b008bc10dc022f0909008bc1a04022f0155008bc06d4022f013b008bc0734022f011700adc19fc02b7096100adc054402b7098500adc036402b7097100adc188c02b704e700adc19bc02b7001300adc042402b7048700adc055c02b7019300adc064402b708d900adc272402b7056903844055e0376015783f7806ba02ab001100aac054402ab09c500aac19b402ab043300aac1cb402ab068f00aac25ac02ab043700aac270402ab09b300aac056402ab0597038b403ae002200eb8336803ae086600eb84e2803ae133a00eb852c8236201af0011006bc270401af09b3006bc271401af066d006bc10cc01af072d006bc25ac01af0437006bc242401af031b006bc254c01af0a01006bc114c01af045b006bc116401af0457006bc035c01d700eb00aac12a402ab08d900aac047402ab096700aac1a0402ab07830315403ae002200eb822b803ae08b200eb822d803ae08a600eb818d803ae138a00eb8336803ae086600eb84a9803ae140200eb806b803ae06d600eb84d9803ae0e5a00eb84b5803ae086e00eb84e0803ae11a600eb80a8803ae0d1e00eb8477803ae01d6015584848055606420155821e805560876015580948055600660155801a805560fea015583ab805560c56015583c1805560f72015583de805560d020155833f805560c5a015580aa8055e0396015784ad8055e03720157845c8055e02f605fe80aac004402ab09c100aac26cc02ab09c500aac19b402ab043300aac1cb402ab096b00aac10dc02ab090900aac1a0402ab015100aac1a3c02ab08ef00aac036402ab097100aac188c02ab04e700aac19bc02ab08ed00aac257c02ab01cf00aac236402ab049d00dc404a60022012984d9804a6138a01298336804a6086601298396804a612d60129821b804a6138201298469804a602a201298347804a611de0129806d804a602d2012980918058201af0011006bc26cc01af09c5006bc19b401af0433006bc1cb401af096b006bc10dc01af09c1006bc234c01af0151006bc1a3c01af08ef006bc03ac01af0909006bc254c01af0129006bc04bc01af07fd006bc1d7401af07db006bc1f7401af0565006bc19fc01af062b006bc1a0401af00db006bc035c02ab05b100aac17bc02ab0a0700aac1c5402ab089d00aac1f5402ab051900aac16141451012f8008804be1366012f84e2804be0cda012f8219804be0e5a012f84b5804be086e012f84e0804be11a6012f80a8804be0d1e012f8477804be01d6012f80978055601b6015580b480556024601608097c0044025f09b30097c2714025f066d0097c10cc025f072d0097c25ac025f04370097c2704025f08d30097c0544025f068f0097c23bc025f00eb0097c0c84025f00330097c00d4025f032f0097c1d5c025f012f00aac05cc02ab016300aac058402ab014700aac11ec0c45) (ReplayFast.packedGroup 3 0x16182ef8058606ce016181a9805860f8e016183e18058606d6016182af805860c1a016184d980586138a01618336805860866016183968058612d60161821b805861212016183408058602aa016184b08058612a6016183dd805860c5a0161845c8058601e6016180e98058611b20161847c80586069a016180c980586017a01618526805860546016180d880586118e016180bb805860652016182d680586144e016184988058603fe038680afc004402bf080300afc1fd402bf035300afc0dac02bf09c100afc26cc02bf09c500afc19b402bf043300afc1cb402bf096b00afc10dc02bf090900afc1a0402bf095900afc054402bf04e700afc188c02bf015d00afc236402bf010300afc064c02bf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9c10043c1c5c010f055f0043c1834010f068b0043c2424010f06810043c0554010f03670043c021c025701170095c1fd4025707ff0095c200c025707570095c1eac025707450095c057c0257066f0095c04240257012b00b0c058402c708d300b1c244c02c7015300b1c26dc02c7087500b1c073c037101618008805860cde01618084805861382) (ReplayFast.packedGroup 1 0x43c0044010f00df0043c0d4c010f036b0043c19b4010f04330043c25ac010f04370043c0544010f09c50043c1cb4010f068f0043c26cc010f))))
def a7 : List (Nat × Nat) := [(67,0x32f84041fc07d03501840bc04f), (69,0x197c2020db067827c11601e), (107,0x197c1e004f018006c02200b), (111,0x32f81840a204f), (115,0x197c2c00fc07802000c205e02b813c060020), (116,0x197c2c20fe07e02000c204f02500c002200e), (117,0x65f0b002000fa079030814009e020), (139,0x32f858010007d030817809e020), (148,0xcbe11107802000bc050027812806000e), (151,0x197c2000f0040017809e04a018004401c00c), (154,0x32f85c01e007f0338140092030), (170,0x32f81fc0de04f), (171,0xbf05f01fc0fc04001fc0fa07a03701b00bc05c), (173,0x2020eb06782e813c08b01d00b803c010), (174,0x65f08083f81d60cf06681b80ce06102f015c0a0021)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8315801360bde004d84a9801360b62004d8484801360d02004d83ee8013606ba004d800f8013602aa004d84b080136141a004d84ac8013602f2004d809e80136006e004d82ef801360c46004d8236801360162004d801c801361172004d80e1801360396004d80e78013603a2004d843e80136128e004d83a8801360696004d807b8013601fe004d82be80136108a004d846c801360f26004d83cb80136092a004d81c3801360d3a004d84648254200730011001cc2704007309b3001cc27140073066d001cc10cc0073072d001cc25ac00730437001cc242400730681001cc05e400730363001cc18ac007307dd001cc0d74007307f1001cc1fcc00730887001cc167c007301cf001cc0d2c007300f7001cc06f4007302bb001cc23640073029d001cc064c0cfd00378008800de0cda00378219800de12d60037821b800de02a2003784e2800de0e5a00378347800de1366003784e0800de0e2e0037809e800de121200378340800de02f2003781b1800de0abe00378306800de0c56003782f7800de12a6003782d8800de0fba003781ae800de003e00378345800de0a72003780aa800de12c200378273800de0cde0037801b800e60372003981a0800e60fe2003983f9800e60f4e003983e5800e6110e003980c7800e6030a003981a5800e60f32003982be800e60f26003983ca800e60f2e0039847c800e60ad20039807c800e60de6003981d5800e60662003985058297a006f0011001bc139c006f066f001bc19b4006f0433001bc25ac006f062b001bc0d74006f09c1001bc26cc006f09c5001bc1cb4006f0437001bc2424006f0961001bc0544006f068f001bc073c006f01d1001bc156c006f0167001bc251c006f067f001bc051c006f034b001bc1e54006f02bb001bc23e4006f0297001bc12340ced001f80088007e0cda001f82198007e12d6001f821b8007e02a2001f84e28007e0e5a001f83478007e1366001f84e08007e0e2e001f83458007e1212001f83408007e02aa001f81b58007e010e001f83158007e111a001f83df8007e0f7a001f83168007e005a001f80958007a005b00e10016c1674005b066f0016c139c0c45001f80088007e1382001f80a88007e138a001f83368007e0866001f83968007e0d1e001f84b58007e086e001f84d98007e0d16001f80438007e111a001f838b8007e1212001f83158007e0f7a001f83168007e027a001f83408007e02f2001f83dc8007e0cfe001f82af8007e0c1a001f82f78007e12a6001f82d88007e0f7e001f83e38007e0f8a001f81b58007e0a72001f80aa8007e12c2001f85068007e12b2001f84688007e0182001f80e18007e0396001f80e78007e03a2001f843e8007e0ee6001f82ad8007e02ce001f84a38007e0fe6001f84078007e1022001f83d18007e0ea2001f83378007e0696001f80c48007e09ce001f815c8007e034a001f80d48007e02ee001f83118007e052a001f814f8007e0a0a001f82368007e0162001f807f8007e0cee001f828c8007e1472001f83788007e092a001f800f800b612a2002d8393800b61192002d8512800b6118e002d802581a82003f0011000fc1254003f07c5000fc2714003f066d000fc10cc003f0953000fc2704003f07c7000fc28e4003f066f000fc139c003f0623000fc11b4003f07c1000fc0dac003f09b3000fc1cb4003f096b000fc10dc003f0909000fc1a04003f0155000fc2584003f0a3f000fc00b4003f0721000fc0314003f04ad000fc007c006f0065001bc00e4006f0323001b400b6092a002d8463800b601b2002d8026800b6063e002d8227800b60df6002c8060c00440183036b0060c19b4018304330060c25ac018304370060c0544018309c50060c1cb40183068f0060c26cc018309c10060c1c5c0183068b0060c021c0183088d0060c2424018306810060c05540183062b0060c1ef40183062d0060c23440183013d0060c05e4018307b90060c19fc0183055f0060c1834018305ef0060c254c018305b10060c1efc018307c70060c14e4018309610060c06e4018301bd0060c20ec018307f10060c1fcc018307cf0060c1e9c018307cb0060c0d94018301930060c221c018308d90060c19dc018309c90060c05cc0183018f0060c15a4018301850060c0624018306f30060c0d2c018301a50060c069c018302b90060c14bc018302950060c0a6401830a270060c19bc01830a0f0060c030402b7090300adc238c02b7085b00adc1a5402b70019034f40306002200c1823880306138a00c1833680306086600c183968030612d600c1821b8030612c200c180a8803060d1e00c184d980306138200c1838b803060abe00c183068030612a600c1851380306141e00c1846c803060ad200c184e4803060f8600c183e08030606d600c183458030602be00c18240803060182015b80b08056e062e015b85008056e02b60163811f801c202c3001100b0c19b402c3043300b0c272402c309c500b0c1cb402c3096b00b0c10dc02c3096100b0c254c02c3056b00b0c1bf402c3069500b0c17dc02c30063034f4057e0022015f82388057e138a015f83368057e0866015f83968057e12d6015f821b8057e12c2015f80a88057e0d1e015f84e08057e1366015f84a68057e10b6015f818f8057e089e015f82288057e0df6002c8043c0044010f036b0043c19b4010f04330043c25ac010f04370043c0544010f09c50043c1cb4010f068f0043c26cc010f09c10043c1c5c010f09090043c1a04010f01550043c0d4c010f00df0043c021c02bf067f00afc1edc02bf081700afc234c02bf062d00afc05e402bf013d00afc04ac02bf015f00b0c06e402c301bd00b0c1fcc02c3088700b0c05d402c3012700b0c296402c304a5046c4057e0022015f84d98057e138a015f83368057e0866015f83968057e12d6015f821b8057e1382015f84698057e06a6015f80e68057e039e015f80938057e024a015f80b38057e01f6015f82418057e0c46015f8273819ba025707f50095c200c025708b90095c073c110d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb83068002e138a000b83368002e0866000b83968002e12a6000b82d88002e06a6000b82598002e06aa000b84d98002e12d6000b821b8002e1212000b83408002e0fba000b81ae8002e02aa000b84b08002e12b2000b80a88002e0372000b80e78002e0de2000b843e8002e0662000b84018002e0f46000b83b88002e0ea2000b83b38002e009a000b80258002e0c5a000b81a58002e0502000b82ec8002e0db6000b828c8002e0c52000b83718002e108e000b82f38002e0632000b82238002e1352000b83c98002e00ca000b80218002e007a000b80398002e00ea000a8032c271400cb066d0032c10cc00cb072d0032c254c00cb09c10032c0e2400cb0a4b01c54012e0022004b84e08012e0cda004b82198012e12d6004b83158012e0bde004b84e28012e0e5a004b84a98012e0b62004b80aa8012e1366004b821b8012e1212004b82be8012e0576004b84228012e0faa004b83c98012e0f2a004b81a78012e053a004b814a8012e0cfe004b833b8012e0326004b80258019607120065852580e2a009700110025c19b4009704330025c2714009706770025c12540097072d0025c254c009705190025c072c009701c30025c25ac009704370025c258400970a0d0025c2704009709510025c1c9c009708c90025c2894009706ed0025c012c0d41004d8008801360cda004d82198013612d6004d821b8013602a2004d84e2801360e5a004d8347801361366004d84e0801360e2e004d82af801360c1a) (ReplayFast.packedGroup 0 0xb80088002e1382000b81a18002e0bbe000b809f8002e0162000b82368002e0abe))))
def a8 : List (Nat × Nat) := [(5,0x32f84001fc0e103b01c40ce05e028013c09203e), (15,0xcbe10107f01a80bc04f), (22,0x32f81c40a204f), (27,0xcbe0fe06481e40e206a03001780a004f), (28,0x197c2000fe06f034019a07903881b80ce06002f014009203f), (38,0xcbe0fe03c81c40d406002f014009e020), (50,0x65f06782f813c09001700b003c010), (149,0x3f81e008003f81e40e206e03381780a0021)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4984a7801260092013d834a815aa024306990090c0ebc1425011982378046608d6070c807fc004401ff09c5007fc19b401ff0433007fc1cb401ff09c1007fc1f5401ff07c7007fc19dc01ff08d9007fc0a9401ff055d007fc183401ff0a55007fc294c01ff0881007fc0c1c01ff0a05007fc0bcc0cc900f98008803e6097200f984b0803e606d200f9830e803e60c9600f983cb803e60f2a00f983c9803e60f2200f983f0803e6065e00f983e3803e606ee00f981e1803e6075600f981c5803e6137200f981c9803e6143200f9845e803e60cc200f982de803e607be00f98217803e6135a00f98043803e611a600f98016803e60ea200f9854b803e602d200f98094803e60996083e807bc0da401ef07cb007bc0484037500e1800880386138200e184d980386138a00e1833680386086600e183968038612d600e1821b80386121200e1834080386010e00e180ac803860c3a00e18325803860f2e00e183ca803860f2600e183c880386065e00e184b08038602d200e180e78038601c200f780dd803de0fe600f783e5803de06ee00f781e1803de075600f781c5803de072600f7850c803de0b7a00f78475803de152a00f78337803de09ce06228070c004401c3018f0070c05cc01c301cf0070c270401c309b30070c271401c3066d0070c10cc01c3072d0070c25ac01c304370070c242401c306810070c021c01c301590070c0ac401c3034b0070c1e5401c307930070c1e4401c307df0070c1f1c01c303650070c133401c3019b0070c064401c308d90070c272401c3067f0070c0c2c01c3030d0070c0d7c01c300e1007bc0a2401ef062d007bc05ec01ef01b9007bc1fc4030d00e1800880386138200e184d980386138a00e1833680386086600e183968038612d600e1821b80386121200e1834080386010e00e184b0803860c3a00e1832580386142a00e183208038612a600e180a8803860bbe00e183118038605ba00e1816d8038608da00e180578038611a600e180168038601b200e1846480386078600e181c580386117a03de8023c0044008f016b0023c073c008f05990023c1834008f02af0023c0acc008f034b0023c1e5c008f07930023c1e44008f07e10023c0cbc008f07d50023c2704008f09b30023c2714008f066d0023c10cc008f072d0023c25ac008f04370023c2424008f06810023c021c008f01550023c254c008f01bb0023c2134008f08c50023c1fc4008f07cb0023c1284008f00470069c28ac01a70a0b02b84011e0756004781c58011e000a00468060c00440183002d0060c2704018309b30060c27140183066d0060c10cc0183072d0060c25ac018304370060c2424018306810060c1f740183035d0060c021c018301550060c05440183068f0060c19fc018301910060c0524018308750060c073c018301b700ab4021e0022008783368021e0866008784e28021e02320087808e8236200eb0011003ac0d2c00eb09c5003ac19b400eb0433003ac1cb400eb0953003ac16c400eb0797003ac270400eb07d5003ac1f1c00eb0a55003ac149400eb0519003ac0a3c00eb0881003ac0ba41409004b80088012e0f2a004b83c98012e0fc2004b83ef8012e0faa004b83a58012e09ce004b83118012e0b3a004b81ae8012e1382004b84d98012e138a004b83368012e0866004b83968012e12d6004b821b8012e1212004b80a88012e0d1e004b84a98012e0862004b81a78012e0a02004b814e8012e0562004b814a8012e09fa004b833f8012e0cee004b828c8012e0eba004b848f8012e0c7a004b82c68012e0c16004b84778012e009600758069801d609520075808c801d601aa00758340801d614aa00758518801d6140e00758294801d605e200758175801d6043200758356801d60d0e00758357801d6027e00758318801d6059e00758358801d60d6e0075831b801d60c6600758367801d60d9600758039801d60d7e00758362801d60fe206ba8025c0044009701510025c27140097066d0025c10cc0097072d0025c1a3c009709b30025c27040097096b0025c10dc009709530025c1464009706230025c10c40097091f0025c16340097060b0025c23bc009709090025c19fc0097075d0025c18f4009706770025c1e54009707930025c1f84009707df0025c1f540097074b0025c16740097035d0025c012c00eb0a55003ac28c400eb0a07003ac14a400eb02f1003ac0bac00eb06ad003ac09dc00eb0687003ac18b400eb031f003ac02c400eb013f003ac221c00eb02cf003ac1ac400eb0173003ac1ad400eb00d9003ac1b3400eb04ad003ac1b1c00eb0219003ac1abc00eb0631003ac1adc00eb0633003ac01cc00eb06bf003ac1b1400eb07f1035d401ce0faa007383a5801ce0fde00738411801ce0d8206ba8025c0044009701510025c27140097066d0025c10cc0097072d0025c1a3c009709b30025c27040097096b0025c10dc009708ef0025c24240097067f0025c1d740097059d0025c0d74009706810025c064c0097004b0039c1c5c00e701490039c21d400e701cf0039c06dc02ad004b80088012e1382004b84d98012e138a004b83368012e0866004b83968012e12d6004b821b8012e1212004b83408012e02a2004b83478012e11de004b833f8012e0eba004b81978012e0e96004b82ce8012e06a6004b81ae8012e0966004b80058012e026a004b80268012e0fde004b80e78012e036e004b83168012e109a004b80d88012e06c2004b81af80be2001700110005c2704001703430005c177c0017013f0005c157c0017060d0005c17bc001709c50005c19b4001704330005c1cb4001709530005c16c4001703530005c12cc001709b30005c25ac001704370005c2424001706810005c1f740017035d0005c0554001709590005c05440017000b0025c0d840097017f0025c26dc009701790025c18a40097062d0025c0a040097057d0025c0aec0097074b0025c0d3c0097029d0025c0be40097067f0025c0d7c009701930025c06ec009701cf0025c074c0097087d0025c20440361) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x13d00afc157402bf060d00afc26cc02bf048900afc19b402bf043300afc1cb402bf096b00afc10dc02bf08d300afc17cc02bf0a0900afc242402bf048f00afc1a3c02bf048d00afc19dc02bf095300afc292402bf0a1d00afc26b402bf072500afc28b402bf035700afc0b0402bf04f500afc0d6c02bf02df00afc0fd402bf068700afc09a402bf0a0b00afc218c02bf095d00afc09dc02bf033100afc1e2c02bf035100afc1a0402bf015502d94056e0022015b82ef8056e0be6015b85048056e0f8e015b83ea8056e143a015b84d68056e0e4a015b85168056e06b6015b816f8056e07ea015b82a68056e1416024280acc275402b300e300acc00cc02b30a9500acc006402b3062300acc139c0cdd00ff8008803fe141600ff83f0803fe0faa00ff83e3803fe0be600ff84ae803fe01a60a048072c004401cb07970072c1e5401cb066d0072c10cc01cb096b0072c10dc01cb04890072c1cb401cb09610072c187401cb064b0072c285401cb06550072c270401cb09b30072c242401cb013d0072c123401cb00490072c1f2c01cb07af0072c1fdc01cb00ff03404038e01c600e58072805660cde015982738188a027b0011009ec123c027b0489009ec19b4027b0433009ec1cb4027b068f009ec25ac027b0437009ec2704027b09b3009ec182c027b0625009ec0db4027b0591009ec15a40d0d004984a480126065a00498248801260e36004980348012612da00498020801260d36004983518012606e2) (ReplayFast.packedGroup 0 0xafc004402bf09c100afc177c02bf))))
def a9 : List (Nat × Nat) := [(5,0x197c2000fe07081c40ce05e028013c09203e), (35,0x32f85c41fc0e7070836414208003d015c09e049), (36,0x16a023c0ae04e02600ae03e017008003e00e), (37,0x65f08003841bc0dd06682840e2030), (57,0x1ee0dd414203d), (58,0x197c1fe0e106c833c1900a1), (67,0x32f81fc0be04f), (96,0x32f83f81f8071035817009e030), (105,0x3c81ce0e406f034019e0be05802bc12402e), (112,0x197c2e20fe070836415c0a104001ac09e02e), (113,0x32f814409e011), (114,0xcbe11e07082b8142057017008003e00e), (123,0x5f810007f03d01b809e01f), (124,0xe060f2072038419e0ae05082000fe06b032013c05c01e), (127,0xf207883901bc0cf057828412402e), (140,0x1a70ce6055), (144,0x5d0057026005c018), (158,0x197c0ae04e), (172,0x65f2aa044012004f018008003a011), (173,0x7903c41c80cf06602c014209203800b8058028), (175,0x197c2000cc05802000e005701f00b8058028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15500a0c1f240283096700a0c1d5c0283055d00a0c183402830a0900a0c254c0283034900a0c1464028300eb00a0c0d740283067f00a0c045c0283012d00a0c0734028300ed00a0c25cc0283014100a7c0d64029f019100a7c2814029f09af00a7c03dc029f01bb00a7c0afc029f08a300a7c0d04029f0a4900a7c098c022901418008805061382014184e2805060cda01418219805060e5a0141809e805060aba0141830680506141201418075805061366014184b580506086e01418484805060d02014183e48050612ce014183ab80506022e014180768050612e6014180e680506025a014180aa8050612a6014181a4805060a32014182468050606ba014180a8805060d1e0141834580506136e0141813480506105e014180dc805060e82014181a080506022a01418448805060e5605de808ac0044022b013d008ac1574022b060d008ac038c022b0491008ac014c022b066d008ac10cc022b096b008ac10dc022b09c5008ac1cb4022b0961008ac254c022b07e1008ac201c022b07fb008ac0424022b0a350083404260c3a010983258042606420109850c8042606ee010981ed8042607be010984ea816fa020f00110083c04f4020f055d0083c1834020f09c50083c19b4020f04330083c254c020f072d0083c0d24020f05190083c2704020f05ab0083c222c020f02230083c291c020f02150083c1364140100ed8008803b6031a00ed80e6803b6027a00ed84e0803b6136600ed84e2803b60cda00ed8219803b60e5a00ed84b5803b6086e00ed8484803b60d0200ed80aa803b60f9200ed84b3803b60aba00ed8306803b60be600ed8504803b6069200ed80a8803b60d1e00ed84a9803b60c5a00ed8079803b602f600ed80de803b6105e00ed80dc803b60e8200ed80c8803b6068200ed83f8803b60d1600ed838b803b6030a00ed82b4803b606ae00ed80a0803b60dce00ed8444803b6115600ed8192803b60fc200ed8404803b607b600ed851a803b60b5605c08075c004401d709c10075c26cc01d709c50075c19b401d704330075c1cb401d7096b0075c10dc01d709090075c0dac01d7077f0075c1efc01d707b70075c1eec01d706810075c18ac01d7067f0075c18b401d707570075c03b401d7013d0075c047401d7017b0075c038c01d701550075c03ac020f001f0083c0734020f019100de403b6002200ed8336803b6086600ed84e2803b60c5200ed80768041e0c16010782c68189201db00110076c270401db09b30076c271401db066d0076c10cc01db072d0076c25ac01db04370076c242401db067f0076c18ac01db08d90076c040c01db06810076c045401db01930076c0d3401db04950076c18a401db07570076c1f1401db07c10076c0dac01db00530076c258401db09530076c10c401db00e30076c055401db00eb0076c007c01db05730076c073401db01b50076c030c01db09af0076c23dc01db09b10076c03dc01db01570076c03a401db06e90076c1f3401db014f0076c0c7c01db05bd0076c0ca401db06070076c1a5401db091f0076c18fc01db0a1b0076c289c01db064b05084014e0022005384e08014e1366005384e28014e0cda005382198014e0e5a005384b58014e086e005384848014e02a2005383478014e0fe6005384018014e101a005384088014e0ea2005384698014e00a600ed82ef803b60cde00ed8083803b60efe00ed83df803b60f6e00ed83dd803b60d0200ed8315803b60cfe00ed8316803b601da010980848056e02c2015b846c8056e0c52015b80c98056e022a015b84608056e130e015b83058056e039a015b845c829c2020f00110083c014c020f066f0083c2704020f05df0083c26cc020f09c50083c19b4020f04330083c1cb4020f096b0083c10dc020f07510083c234c020f075b0083c1db4020f07770083c2044020f080d0083c0ce4020f08030083c1fcc020f09090083c254c020f015f0083c2364020f06290083c2304020f060b0083c1834020f0a090083c17cc020f09ad0083c2884020f07250083c056c020f0a2d0083c19fc020f035b0083c0b7c020f08850083c0fd4020f010700b1c239402c70a0b00b1c06d402c7095d00b1c06bc02c7078b00b1c064c0d01005380088014e1366005384e28014e0cda005382198014e0e5a005384b58014e086e005384e08014e0ea2005384698014e0eb6005383b68014e0eee005384088014e0672005383f98014e1212005384a98014e09ce005383118014e02c6005380298059e06920167809e8059e12560167828c8059e01c6016783068059e1412016785248059e135a016783958059e140a016781618059e0a860167815f8059e0a82016781fa8059e0c5a016785058059e146e016781208059e0c56016783c58058200a700110029c139c00a706230029c26cc00a709c50029c19b400a704330029c1cb400a7096b0029c10dc00a709c10029c234c00a709090029c054400a7068f0029c254c00a704310029c236400a706290029c247c00a709a50029c163400a70a090029c17cc00a70a490029c26b400a707250029c1cac00a7067f0029c182c00a704ff0029c281400a7068b0029c096c00a702c30029c150c00a700c30029c0fd400a706490029c282c00a702410029c195c00a702770029c091400a707d70029c1e6c00a703510029c0a9c00a703350029c0f6400a706630029c18ac00a7005304cf4058e0022016384068058e1006016383f98058e1382016384d98058e138a016383368058e0866016383968058e12d60163821b8058e1212016382188058e0efe016383df8058e0f6e016383dd8058e0d02016383158058e0cfe016383168058e12fe0163807d8058e02c20163846c8058e0c520163808a8058e0326016380818058e123e016382dd8058e0b1a016380aa8182a02c3001100b0c270402c309b300b0c271402c3066d00b0c10cc02c3072d00b0c25ac02c3043700b0c242402c3068100b0c203402c3080300b0c1fcc02c3013d00b0c047402c3017b00b0c296402c3015500b0c07340371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cd00adc049402b7013b006c4053e0022014f81ae8053e138a014f83368053e0866014f83968053e1382014f80758053e027a014f82ae8053e0c1a014f84b58053e0c56014f80a08053e1442014f84048053e0ff6014f83f08053e0fa6014f84d98053e086e014f84848053e0d02014f80aa8053e0f92014f84b38053e0eae014f80718053e0922014f84b08053e022a014f830e8053e01b6014f80968053e0c96014f82b78053e024e014f80788053e092e014f83118053e09ce014f83378053e08e2014f823f8053e01b2014f818f8053e0b7a014f8083828620283001100a0c04f4028309c100a0c26cc028309c500a0c19b40283043300a0c1cb40283096b00a0c10dc0283090900a0c1a040283) (ReplayFast.packedGroup 2 0x2b7001100adc04f402b709c100adc26cc02b709c500adc19b402b7043300adc1cb402b7096b00adc10dc02b7090900adc1a0402b7015500adc18ac02b707c900adc259c02b7075700adc038c02b7048d00adc054402b7002700adc26bc02b7087f00adc26dc02b7049900adc127402b7))))
def a10 : List (Nat × Nat) := [(41,0x197c062011), (117,0x32f84041e2011), (118,0x65f0b084001fc0f807881f40c2057), (131,0x65f078832817c0a004f82380ae01e), (132,0x2200ae05602a013c05002780c005c0220100078024011), (138,0x32f84401e20ca05f02c4150057017008003c011), (160,0x197c1fc0fc07881840ae011), (167,0x65f07f03c41c00ca02b80b803c011), (173,0x197c2fc0fe070015c05e011), (176,0x197c1fc079030815c0a0031)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8430006c0c7c001b0a350006c13dc001b028b0006c05ec001b02e70006c0d6c001b02df0006c1534001b00710006c01a4001b0a0f0006c006c001b007d0006c00d4001b00330006c0034012b07590351401f60366007d80df801f602ae007d80dc801f6032a007d83d380f920037001b003ec006407810069808e801a60642006983a9801a60f96006980dc801a60386006980df801a612da00698019801a60b4e0069800c80e9a008700110021c04f40087055d0021c1834008709c50021c19b4008704330021c1cb4008709530021c16c4008703530021c2704008705f30021c0d24008705190021c0d74008700430034c292400d308a90034c1f8400d3057b044b4010e0022004381a98010e027a004382ae8010e0c1a004384e28010e0cda004382198010e12a6004383968010e06920043828c8010e1382004380a78010e0faa004384d48010e12ca0043827b8177a008300110020c04f40083055d0020c1834008300e30020c27140083066d0020c10cc008309530020c1cb4008303490020c1464008304910020c03ac008300530020c0c84008309c10020c26cc0083096b0020c10dc008309090020c2584008301510020c1a3c0083062b0020c1d5c008309670020c049c008302ab0020c25d4008301410020c19fc0083075f0020c045c008301330020c04b4008301370020c04540083032d0020c0094008300310020c00cc0083043f0020c03cc00830a490020c26b40083014f0020c0d040083078b0020c1e34008300690020c1c6c008304530020c010400870043003ec15ac00fb061f003ec1a5400fb0657003ec18fc00fb0a13003ec190c00fb0645003ec194c00fb0659003ec199400fb09e1003ec01f4012900f38008803ce064200f3809e803ce01c600f38029803ce138200f384d9803ce138a00f38336803ce086600f38396803ce12d600f3821b803ce121200f38075803ce024e00f380a0803ce0cfe00f38315803ce12ce00f383ab803ce0ebe00f3808b803ce025a00f3808a803ce004a00f38018803ce063200f382ae803ce0c1a00f384a9803ce069200f3828c803ce055600f381ae803ce0e8e00f383e9803ce0fc200f38404803ce110200f3852a803ce140a00f3844d803ce06c200f38174803ce05e600f38273803ce0c5a00f38311803ce01e6013982e2804e6129601398002804e60dce01398148804e6064a01398021804e6041203b2808ac0044022b013d008ac2704022b09b3008ac2714022b066d008ac10cc022b072d008ac25ac022b0437008ac2424022b00eb008ac049c022b0141008ac19fc022b062b008ac259c022b0757008ac1d7c022b0117008ac04dc022b012d008ac1574022b060d008ac254c022b0349008ac1464022b02ab008ac25d4022b0369008ac038c022b0491008ac0d74022b0053008ac0c84022b0151008ac1a3c022b0115009cc0cdc02730027009cc27840273085f009cc00c40273013900afc1f4c02bf080700afc202402bf088100afc1cfc02bf0a0500afc226c02bf053500afc139c02bf010d00afc188c02bf091d00afc001c02bf065100afc25dc07b901398008804e60882013984e0804e6027a013980a8804e6138a01398336804e6086601398396804e60d1e013984d9804e612d60139821b804e613c20139819b804e60aba01398306804e612a6013981a4804e60a3201398155804e612ea01398248804e612c201398524804e6135a013980a7804e60682013983c0804e60bea0139804a804e608920139822a804e60ad60139834a804e614320139831f804e60c9a013984bb822fa022b0011008ac04f4022b09c1008ac26cc022b09c5008ac19b4022b0433008ac1cb4022b096b008ac10dc022b0909008ac03ac022b0127008ac0504022b067f008ac18ac022b0967008ac1d5c022b075f008ac045c022b012d008ac04e4022b055d008ac1834022b00e3008ac1244022b0053008ac2584022b011500afc292402bf09ad00afc053c02bf034100afc1e2c02bf078100afc1e3402bf03df00afc042402bf03e300afc1dec02bf02cb00afc1df402bf07b103164053e0022014f809e8053e0aba014f83068053e138a014f83368053e0866014f84a98053e0e5a014f81a48053e0a32014f81558053e1382014f84408053e14aa014f829f82812022b0011008ac04f4022b09c1008ac26cc022b09c5008ac19b4022b0433008ac1cb4022b096b008ac10dc022b0909008ac03ac022b0127008ac0504022b067f008ac18ac022b0967008ac1d5c022b075f008ac045c022b012d008ac1574022b060d008ac254c022b0349008ac1464022b02ab008ac0da4022b07d3008ac2024022b011500a7c14c40e7d0141800880506027a014182ae805060c1a014184e2805060cda014182198050612a6014183968050606920141828c805060556014184e0805061412014181ae8050614420141817e805060fa605b48093c0044024f066d0093c10cc024f096b0093c18ac024f09670093c1d5c024f013d0093c038c024f09c10093c26cc024f09c50093c1cb4024f04370093c2424024f06810093c1f24024f01550093c053c024f01bf0093c072c024f01cd0093c15bc024f012700a0c03c40283049700a0c188c028304e700a0c19bc0283047f00a0c1214028300d900a0c217c0283002500a04053e0022014f809e8053e1382014f84d98053e138a014f83368053e0866014f83968053e12d6014f821b8053e1212014f83408053e02aa014f83158053e0f92014f84b38053e0eae014f80718053e02b6014f80a08053e004a014f84178053e0f96014f82508053e1316071a80a0c00440283035d00a0c27140283066d00a0c10cc0283072d00a0c2704028300eb00a0c04f40283055d00a0c18340283096b00a0c18ac0283014100a7c2884029f07fb00a7c201c029f07e900a7c1f84029f07d300a7c254c029f034900a7c1464029f032100a7c053c02bf053300afc14ac02bf026300afc09ac02bf027500afc222c02bf093500afc0f7c02bf09f900afc087c0785) (ReplayFast.packedGroup 4 0x370011000dc0104003709c1000dc03ac003709c5000dc19b400370433000dc254c0037072d000dc0d2400370519000dc04f40037055d000dc1834003705f3000dc16c40037000d000dc292400370095000dc1e4c003707df000dc0cbc003707d5000dc0d7400370a09000dc1c940037035b000dc26cc0037096b000dc10dc00370909000dc28840037067f000dc010c00370681000dc05440037068f000dc1c7c00370431000dc199c00370993000dc215c003709ad000dc05540037011d000dc241c00370353000dc038c00370053000dc177c0037066f000dc2914003702df000dc13dc0037001b003ec0c7c00fb0a0b003ec152400fb054d003ec0aec00fb0565003ec0d3c00fb052f003ec01c400f9009580088025606a6009584b2802560af60095827b8177a001b00110006c04f4001b09c10006c26cc001b09c50006c19b4001b04330006c1cb4001b096b0006c10dc001b09090006c03ac001b00410006c010c001b06810006c0554001b011d0006c1574001b060d0006c254c001b03490006c1464001b09070006c16c4001b03530006c17cc001b0a090006c038c001b035d0006c014c001b03210006c2584001b07d30006c1f84001b07e90006c201c001b07fb0006c1e64001b05e90006c1c54001b09290006c15ec001b034f0006c17f4001b052d0006c14ac001b052f0006c19fc001b02770006c177c001b066f0006c18b4001b))
def a11 : List (Nat × Nat) := [(6,0x65f07882c40ae011), (13,0xcbe0f1066015c03c011), (32,0x65f07883800ae011), (33,0xcbe10007f83c41c2057), (52,0x7f02b013809804001fc0ec06e02b814009e04d018007c02200e), (74,0x8003a41c80e106f036c1a00a0), (167,0xcbe10007f83a417c057)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa048081c00440207066d0081c10cc020709c50081c0034020706290081c03cc0207058d0081c182c020700e30081c01a4020700eb0081c23640207034d0081c25ac0207062b0081c2704020703430081c177c020701390081c1d5c020701130081c26cc0207072d0081c10dc020709090081c04ec0207062d0081c03ec020701250081c06d4020701cd0081c04cc02070a090081c0d74020706810081c0504020709a50081c1c940207067f0081c0d6c0207010300afc064c02ad013b8008804ee1382013b81a1804ee0bbe013b8336804ee0866013b84e2804ee001a013b8314804ee01e6013b846c804ee069a013b8075804ee06ba013b8396804ee0276015f80a08057e1492015f83958057e057e0a0480a0c00440283066d00a0c10cc0283096b00a0c10dc028309c500a0c1cb40283096100a0c0034028308d900a0c12540283095300a0c11b40283062900a0c03cc0283058d00a0c182c028300eb00a0c0d340283006900a0c18ac028309c100a0c0d0c028305df00a0c04e40283000700a0c16f40283069500a0c18fc02830a1300a0c009c0283002500a0c0c7c028307d300a0c201c028307fb00a0c18740283064b00a0c191402830a1500a0c2864028309f900a0c16ac028309bd034f404ee06d2013b81758031202730011009cc2704027309b3009cc27140273066d009cc10cc0273072d009cc25ac02730437009cc242402730765009cc1f240273062d009cc1a04027302eb00624001e0022000780758001e0cda000782198001e138a000780068001e0c520007846c8001e069a000781a18001e0266000780798001e0b1a000783058001e12d6000780348001e0c56000780898001e0eae000780718001e00a6000782e28001e024e0007800380362026700110099c2704026705df0099c03cc0267058d0099c182c026705f30099c27140267066d0099c10cc0267072d0099c28240267035d0099c26cc0267096b0099c10dc026709090099c05440267068f0099c0554026706810099c0314026702f10099c0bac02670a050099c1a1c0267072b0099c0b54026708090099c0b9c026704c1016640316002200c5807980316138200c584d980316138a00c5833680316086600c583968031612d600c5821b80316121200c5834080316146200c584a9803160b5200c585048031606ba00c5852a80316062a00c583e98031606ca00c584d2803160e5603088003c0044000f09c10003c0d0c000f05df0003c11b4000f09c50003c19b4000f04330003c0034000f08d90003c18a4000f00f30003c1634000f060b0003c25ac000f00690003c18ac000f01130003c1d5c000f00e30003c17cc000f072d0003c2824000f04950003c03ac000f035d0003c014c000f03210003c10dc000f09610003c0544000f068f0003c254c000f09b30003c030c000f00c50003c12b4000f04a30003c1a2c000f05d10003c14e4000f072b0003c0b54000f01330003c04b4000f07470003c1f84000f08090003c0b9c000f00310003c0d5c000f03190003c000c000f00050003c001c027302cd009cc15ac02730619009cc1a5402730a15009cc1a6c02730287009cc082402730325009cc080c0273006b050c4049e0eae012781908049e01b60127809d8049e00620127823c815ba00d300110034c19b400d304330034c271400d3000d0034c18a400d300f30034c163400d3060b0034c038c00d309c10034c17cc00d3072d0034c282400d308d90034c03ac00d3035d0034c014c00d309b30034c25ac00d304370034c242400d301510034c1a3c00d309530034c0d4c00d305b10034c006c00d300690093c139c024f07470093c1f4c024f07e10093c1fec024f08090093c1e64024f06230093c17a4024f07150093c17ac024f034b0093c0a04024f05230093c149c024f05250093c140c024f04fd0093c19fc024f062d0093c09dc024f0a550093c0b9c024f07630093c0c7c024f0a350093c1a04024f03570093c0554024f00870093c064c024f02cd0093c14e4024f05430093c1a2c024f05cb0093c030c024f0127009cc1d4c02730041007b4049e022a012780e88049e00820127803d8049e0eaa03ac808ac06f4022b01bb008ac2314022b00a101f1403ce086200f38306803ce123e00f384608188a00d300110034c0d4c00d3066d0034c10cc00d309c50034c003400d306290034c236400d300eb0034c0d7400d300530034c270400d309b30034c1cb400d3096b0034c10dc00d309090034c054400d3068f0034c254c00d3058d0034c282400d305f30034c269400d305b10034c292400d307250034c182c00d3067f0034c038c00d3001b0034c139c00d3072b0034c140c00d304ff0034c188c00d30a050034c1a2c00d305e70034c0aec00d3025b0034c0afc00d300c30034c065c00d3032f0034c01d400d302770034c1a0400d308430034c0c7c00d30a0b0034c055400d300870034c010400d300f70034c231401f10041819080106037e004180e5801060b4600d8800dc00440037066d000dc10cc003709c5000dc18a40037096b000dc10dc0037072d000dc2584003709c1000dc177c0037066f000dc221400370795047c400360022000d80758003606ba000d8029800361382000d84d980036138a000d8336800360866000d83968003612d6000d821b800361212000d80a8800360d1e000d84a9800360862000d8333800361326000d81a480036027a000d828c800360aba000d8071800360c1a000d8504800360be6000d8020800360b62000d8483800360086000d83408003602aa000d80068006e1492001b84d68006e1442001b83928006e10ae001b838f8006e06b6001b804a8006e0f2e001b803e8006e0cde001b85228006e00360069818f801a200fb0011003ec270400fb09c5003ec19b400fb0433003ec254c00fb072d003ec146400fb05f3003ec16c400fb0a49003ec025400fb0797003ec0d7400fb0a09003ec1c9400fb0353003ec139c00fb072b003ec140c00fb0a05003ec0aec00fb02bf003ec0d2c051d) (ReplayFast.packedGroup 3 0x1338337804ce0202013384e0804ce0be601338504804ce069a013381ae804ce086e013384ac804ce02a2013384d3804ce05c60133839f804ce0b0a013383f0804ce0fd2013381b2804ce054601338374804ce0652021e8081c0044020709c50081c19b4020704330081c254c0207072d0081c16a40207096b0081c10dc020709590081c05440207054b0081c153c020709a702da4001e0022000783368001e0866000784b58001e00d2000783158001e138a000780068001e0c52000780798001e11b2000781a68001e01d6000783968001e12a6000784e08001e0686000782ef8001e0272000780038040e063e01038081804ce06d2013382d4804ce018a01338294804ce05e201338523804ce04ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73f00afc15240e490141826d824d2027704e30487404ce0022013384e2804ce0cda01338219804ce12a601338396804ce0b52013381b4804ce0656013384b5804ce0c56) (ReplayFast.packedGroup 0 0x16384d28058e0fa6058480afc004402bf036900afc0d7402bf07d100afc1fa402bf))))
def a12 : List (Nat × Nat) := [(3,0x32f83c4092011), (6,0x32f83c40ae011), (13,0xcbe100070833c198056), (32,0x5fc0dc05e028013c094049018008002200e), (52,0x32f83c41c2011), (62,0x32f84001e20e106b033c19a0b0), (98,0x32f84001ec0f106d035c19a07e), (121,0x197c1ae0ce), (129,0x32f84001fe0ee075833c196070), (138,0xbf03f816c0ae04f02000fe07a037017809e01e), (147,0x14f04001840bc05002480c002200e), (153,0x197c2c210007f83c41d80eb070033c19809d04601780b604a), (156,0x32f84001e20da06b8334102061), (157,0x1b40ba04f026c12408f), (160,0xcc056024011e08d), (175,0x10007f83c41dc0eb072037819e0bd), (177,0x10007f83f41e20eb07203781ae0cf)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10980718042600a60109819080426095a010982578042602520109806c804260062010980e5804260fea01ba8075c004401d701510075c271401d7066d0075c10cc01d7072d0075c1a3c01d7096b0075c10dc01d709c10075c26cc01d7060b0075c25040c4900d1800880346138200d181a2803460bbe00d182308034600ba00d1803480346136600d184e2803460cda00d18219803460e5a00d184b580346086e00d180038034611a600d18484803460d0200d183ee8034612c200d1805b803460dfa00d181948034602a200d1834780346001a00d18458803460c1a00d18068803ae091a00eb8074803ae0c5600eb83dc8006a01d300110074c26cc01d309c50074c19b401d304330074c1cb401d3096b0074c10dc01d309c10074c001c01d308d30074c054401d3068f0074c1d5c11bd00d18008803460cda00d182198034612d600d1821b80346138200d181a2803460bbe00d180a880346138a00d18396803460d1e00d184d980346116200d1830680346000e00d184698034611de00d180778034612a600d1818b80346140200d1802980346016e00d184b08034611b200d1833b80346127600d1813580346127e00d1805f803460c5600d183ab8034614fe00d184c48034609060874805fc0044017f09c5005fc19b4017f0433005fc254c017f0a01005fc19dc017f026b005fc2364017f0349005fc1cb4017f09c1005fc1ee4017f05ef005fc16c4017f0297005fc241c017f0a2f005fc0a4c017f030301e3401a60022006984d9801a6138a00698336801a6086600698396801a612d60069821b801a6138200698003801a611a600698484801a60d02006983ee801a608c200698029801a6016e006984b0801a602a200698347801a60cfe00698034802fe11b200bf809e802fe023a00bf82ae802fe01c600bf8477802fe001a00bf8306802fe006a00bf83da802fe01a200bf849f802fe01d200bf8075802fe02a600bf8481802fe017e0109843a804260fea010984db80426039e01b88075c004401d7066d0075c10cc01d7096b0075c18ac01d709c50075c236401d7013d0075c157401d7060d0075c1ed401d706770075c044401d700c90075c26cc01d7072d0075c10dc01d709c10075c001c01d708d30075c014c01d7066f0075c11f401d702950075c043c018100e983ab8045a016f046d005bc11c4016f0623005bc139c0cdd00358008800d60cda00358219800d612d60035821b800d6138a00358396800d612c20035809e800d6001a00358071800d6023a003584d9800d6138200358003800d611a6003583ee800d600a600358190800d602520035805b800d608820035821f800d2016f0011005bc19b4016f0433005bc25ac016f0437005bc2714016f072d005bc2584016f013d005bc0034016f09b3005bc2704016f0007005bc234c016f0151005bc1a3c016f08ef005bc038c016f011d005bc1f74016f0053005bc1bf4016f093b005bc0364016f0173005bc21d4016f0153005bc0524016f0705005bc21440e2d00698008801a61366006984e2801a60cda00698219801a60e5a006984b5801a6086e006984e0801a6000e00698469801a6121200698340801a60fba00698230801a600a6006984b0801a602a200698347801a6091a00698254801a6095a00698253801a6095e00698314801a601e6006982c6801a60c1600698071801a611de00698060801a6003e0069838b801a6001a00698097801a608820069837e801a6016e0069806c801a60396006980b9801a6109a006982618173a001b05870006c008c0df9000780088001e00a6000781908001e1382000784d98001e138a000783368001e0866000783968001e12d60007821b8001e1212000784b08001e01d6000780068001e11b2000783148001e092a000781a68001e01e6000782c68001e0c16000780718001e00d2000783158001e0eae000780898001e000e00e98311803a609ce00e98337803a608e200e9847c803a6017a00e98080803a6065600e98081803a60d0200e983e4803a602aa00e98472803a6039a00e9847b803a6021200e9833f803a601d2013380c9804ce004601338010804ce004a01338374804ce0dfa005d819480172021300110084c19b4021304330084c25ac021300690084c18ac021307570084c27140213000d0084c18a4021300f30084c16340213060b0084c001c021306230084c139c0213066f0084c2364021309c10084c26cc0213072d0084c10dc021309090084c0c84021300eb0084c038c021309610084c23e4021301030084c1a04021307c90084c23940213018d0084c0734021301130084c17cc02130a090084c0d74021301510084c1a3c021303670084c2694021307e70084c0424026703650099c066c0267068b0099c1c5c026702d30099c0b9c0267030f0099c0d5c026702c90099c0d7c0267062d0099c05e4026708b90099c1fc4031101098008804261012010983fd804260cda010982198042612d601098034804260c56010983ab80426138a01098006804260c5201098079804260b1a0109830580426000e010983118042609ce010983378042611b2010984e08042613660109839680426086e01098484804260642010980758042601c6010984b08042611f201098081804260d02010983e48042611ca010980e680426025a010980aa8042602020109805e8042614820109808980426069a0109824a8042600a6010983748042601ee010984628042606520109808680422020700110081c0cac0207066d0081c10cc0207096b0081c18ac020704e70081c19bc020701010081c03cc0207058d0081c182c020700bd0081c27140207072d0081c270402070a410081c0954020701130081c17cc02070a090081c0d340207035d0081c26cc020704370081c2424020709530081c0da4020705a90081c228402070a310081c290c02070a050081c040c026702770099c04ec026701410099c057c026701630099c19fc026702a30099c261c0267021f0099c04cc02cf07d500b3c15240e7d) (ReplayFast.packedGroup 3 0xd1818b80346140200d1806480346136600d184e080346000e00d184698034600a600d1819080346121200d180a8803460d1e00d18340803460fba00d1803480346010e00d18068804260cde01098382804260b3201098001804260166010983068042604ce0109808480446021e011180188044602d2011180948044610ea01118265811f2021f00110087c2714021f066d0087c10cc021f072d0087c254c021f096b0087c2704021f032f0087c1d5c021f062b0087c1ee4021f05ef0087c16c40c1101098008804261382010984d980426138a01098336804260866010983968042612d60109821b8042612120109834080426010e010980038042611a6010983ee8042602a2010983478042611de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa070084c26cc0213096b0084c10dc021300070084c234c021301510084c1a3c021308ef0084c038c02130a7b0084c03640213062b0084c12b4021305ef0084c22740ced00d18008803460cda00d182198034612d600d1821b80346138a00d183968034612c200d182308034600ba00d1805b803460dfa00d1807580346001a00d180718034612a6) (ReplayFast.packedGroup 1 0x84c0044021307870084c27140213066d0084c10cc021309530084c1cb4021305990084c1834021305a90084c27040213))))
def a13 : List (Nat × Nat) := [(3,0x197c1e2011), (6,0x46c09e022009004401e00a), (26,0x65f08d81fc0fa057025004802200a), (46,0x46807401e00e006c02400a), (52,0x32f846c1fc0fc00e006c02200a), (91,0xcbe005), (95,0x197c1fa0e1067832413408602d00e803c01c), (104,0x32f83f807401e00e006c02200a), (116,0x197c0c205b027813402200e), (117,0x197c09c007), (129,0x32f84001fe0f1070035c19209d048016c0a0020), (132,0x32f85381fe0fd02f013c092046010006c02200e), (135,0xcbe0fd0678334042011)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x695005dc016c0177048d005dc12a4017704ad005dc129c01770629005dc16340177060b005dc23bc017700bb0088c1f6c022309a10088c29fc02230a770088c00bc022301750088c0c74022308750088c21f40223001d0088c04fc0223014d038b402ee002200bb84e2802ee0cda00bb8219802ee12a600bb8396802ee0b5200bb84e0802ee140e00bb8337802ee09ce00bb84b5802ee0c5600bb83c1802ee0bde00bb805d80446063e011180848044600ea0111829180446105a0111827e809da021300110084c19b4021304330084c25ac0213062b0084c26cc021309c50084c1cb4021304370084c2704021300070084c234c021300530084c15f40213004b015d403ae002200eb84e0803ae0bde00eb83c1803ae138a00eb8336803ae086600eb84a9803ae0e5a00eb82d4803ae05d600eb8140803ae14aa00eb83ea815f201b70011006dc270401b705ef006dc1e0c01b709c5006dc19b401b70433006dc254c01b7072d006dc16a401b709b3006dc25ac01b70437006dc242401b70151006dc1a3c01b7013f006dc050c01b70687006dc18b401b70539006dc0a0401b70a29006dc1f540af900d183ae803460fb200d1833f803460c5a00d1814e80346050202ba805dc0044017709c1005dc19b401770433005dc25ac0177062b005dc17bc01770783005dc26cc017709c5005dc1cb401770437005dc001c017708d3005dc05440177068f005dc16340177060b005dc23bc0177066f005dc02fc01770953005dc16a4017704e7005dc188c0177059d005dc014c01770321005dc242401770961005dc0344017700d9005dc02ec01b705a3006dc290c01b70129006dc283c01b7075d006dc1a7c01b7067f006dc1e540e2900d18008803460f0600d184d980346138a00d1833680346086600d183968034612d600d1821b80346138200d180038034611a600d183378034609ce00d18311803460b3a00d1802980346064200d1805b80346121200d184ac8034602a200d183478034601b600d180b980346006200d184658034608f600d1818e80346003a00d1843e8034602ca00d183ae80346029a00d1833f803460d1600d1814e8224a017f0757005f402ce002200b38075802ce004600b384d9802ce138a00b38336802ce086600b38396802ce12d600b3821b802ce138200b38003802ce11a600b380a8802ce0d1e00b38477802ce0cde00b38273802ce0c4600b3805980346000600d182ce8034608c200d181948034600a600d1819080346021200d180188034600b600d1806d80346095200d1825680362017f0011005fc2704017f066d005fc10cc017f096b005fc18ac017f05ef005fc1e0c017f09c5005fc254c017f072d005fc16a4017f04e7005fc0cbc017f0755005fc20b4017f057b005fc0a7c017f05d5005fc1464017f0a3d01d2401760022005d823080176016e005d8336801760866005d84b580176086e005d84e2801760e5a005d84b08017612a6005d84e0801761366005d802e802fe034600bf837e802fe01d600bf8006802fe01a200bf805f80446065e011183fe804460ffe011183ab804460eaa01118315804460f0601118088804760cde011d83828047609ce011d82cc804760c1a011d82d4804760bde011d8416804760af6011d814f804760baa011d828c80476147a03a48088c00440223066d0088c10cc0223096b0088c18ac022307830088c0da4022300eb0088c038c022303170088c26cc022309c50088c1cb4022304370088c2704022300070088c234c022300530088c2424022301510088c1a3c022309530088c0d14022305df0088c22c4022301470088c1834022308750088c16a402230111008ec17bc023b082d008ec006c023b0885008ec05cc023b01b7008ec1c2c023b034f008ec1234023b093b008ec1464023b067f008ec22ec023b094d008ec14b4023b04cd00cf402fe002200bf84d9802fe138a00bf8336802fe086600bf8396802fe12d600bf821b802fe138200bf8003802fe11a600bf80a8802fe0d1e00bf8075802fe11de00bf8071802fe062e00bf8194802fe00a600bf8190802fe021200bf81a2802fe0bbe00bf8458802fe0c1a00bf8088802fe023a00bf84c2802fe017e0133806c804ce08960133849d804ce00620133846c804ce025201338074804ce06d60133800d818aa017f0011005fc19b4017f0433005fc25ac017f0437005fc0544017f09c5005fc1cb4017f068f005fc2704017f09b3005fc0d14017f05df005fc22c4017f060d005fc038c017f0007005fc234c017f0053005fc0c84017f0909005fc036c017f0173005fc232c017f0485005fc121c017f0a7f005fc21d4017f062b005fc0dac017f075d005fc006c017f067f005fc1234017d011d8008804760cda011d82198047612d6011d821b8047602a2011d84e2804760e5a011d8347804761382011d84d980476068a011d82ef804761162011d83068047601c6011d819480476000e011d8469804761212011d8256804761206011d82408047608fe011d833f8047601ea011d805f818aa022300110088c27140223066d0088c10cc022309530088c1cb4022305a90088c270402230a070088c0da4022303290088c25ac022304a90088c2364022306770088c0d24022309670088c18ac022307830088c17bc022309070088c28bc022303c70088c1e14022303070188404260022010984d980426138a01098336804260866010983968042612d60109821b804261382010980038042611a6010980a8804260d1e010980758042611de010980718042612a60109818b804261402010980298042606420109805b804261212010984ac804260cde01098382804260b320109800180426016601098306804260062010981338042601b6010980b48042602120111833f804460eba0111843a8044610fa011180a480446027e07168084c0044021309c50084c19b4021304330084c254c0213072d0084c16640213060d0084c16a4021303290084c0424022304a90088c19dc022302fd0088c0a6c0525) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11184b38044600b60111837e80446001a0111818b804461276011184c48044614020111843a8044604d60111824180446127e0a7e805dc004401770151005dc27140177066d005dc10cc0177072d005dc1a3c0177096b005dc10dc017709c1005dc26cc0177060d005dc22c40c4900b38336802ce0cde00b38273802ce0c4600b38059802ee0c1a00bb82cc81892016700110059c26cc016709c50059c19b4016704330059c1cb40167096b0059c10dc016709c10059c001c016708d30059c19bc016704e70059c188c0167059d0059c1184016703290059c014c016703210059c02dc016709590059c2584016701510059c1a3c016709530059c02fc016700b3005dc15ac017706fd005dc1be40177) (ReplayFast.packedGroup 2 0x4460022011184d980446138a01118336804460866011183968044612d60111821b804461382011180038044611a6011183ed804460eae011180a8804460d1e011181a2804460bbe0111805d80446111e011183058044611de011180778044608c2011181948044600a60111805b8044612c2011184a98044612220111828c80446091a))))
def a14 : List (Nat × Nat) := [(46,0x197c07401e00e006c02200a), (89,0x32f83fc09801e00e006c02200a), (93,0x197c19c0c9), (95,0x32f83fc19e0cd0108078038011), (104,0xed610007083781ae0d006682040e2060), (109,0x32f83fc1c20d706781c40d2049), (117,0xcbe0ff07c83841ae0cf), (132,0x32f84001bc0d806803340c0011), (136,0x65f06b018409a01e00e006c02200a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3210004c02dc001309610004c1f74001300870004c0024006b05f7001ac0324006b06fd001ac0034006b0317001ac24ec006b0a01001ac09ac006b0035002ec011400bb01bf002ec072c00bb01cf002ec232c00bb00d9002ec20fc00bb0019002ec132c08f900458008801160cda0045821980116138a0045831480116091a004583968011612a6004584b5801160c56004582d8801160a32004581498011606ca0045801f80116010e004581b4801161382004582f78011613660045821b801161212004580a8801160d1e00458019801160682004583d380116109a004580bf80116136e004580bd801160d0e00458316801160f7a004582f3801160fc200458069803e2006b0011001ac2714006b066d001ac10cc006b0953001ac1cb4006b0519001ac18a4006b09b3001ac25ac006b0437001ac2704006b0007001ac234c006b003f001ac2424006b0297001ac0a54006b067f001ac19bc006b0903001a400ce00220033801f800ce010e003381b4800ce0cda00338219800ce138a00338314800ce091a003384a9800ce0e5a0033828c800ce1382003384d9800ce12d60033821b800ce1212003380a8800ce0376003380dc800ce06ca003384db800ce0526003380c8800ce052e067e8004c00440013003f0004c021c001309b30004c27140013066d0004c10cc0013072d0004c25ac001304370004c2704001300070004c234c001307dd0004c0da4001306290004c1234001309530004c1464001301510004c1a3c001308ef0004c1f3c001300090019c06ec006701b90019c0674136d00098008800260f9e00098413800261366000984e2800260cda00098219800260e5a000984b580026086e000984e080026000e00098469800260fba000983ac8002606560009801f8002601c6000980298002606420009805b8002612c2000980e480026037e000980e080026039e000983be80026107e000982e78002606b60009802d800260c4600098273800260cde0009800c80026090600098019800260ace000980308002600460009818c8002600f200098022800260dee0008802dc004400b705ef002dc0c8400b70343002dc11a400b7047b002dc177c00b7002f002dc098c00b70295002dc0c7404d9003f8008800fe0cda003f8219800fe138a003f8305800fe0c4a003f809e800fe0b1a06288001c00440007005d0001c2704000709b30001c27140007066d0001c10cc0007072d0001c25ac000704370001c2424000700b30001c1a04000707cf0001c1184000703290001c001c000708d30001c014c000703210001c02dc000709610001c05440007068f0001c254c000700e30001c23bc000700870001c00fc0007066f0001c139c000706230001c16640007060d0001c02ec0007062b0001c16c4000700ef0001c19dc0007005b0001c098c000702950001c1bf40007000d0001c01a4000702930001c000c021f010f0088c0d94022300310088c06fc12b500ef8008803be09ce00ef8311803be0b3200ef8306803be138a00ef8336803be086600ef8396803be12a600ef84b5803be0c5600ef82d8803be138200ef82f7803be136600ef821b803be000e00ef8469803be02a200ef8347803be11de00ef83ee803be00a600ef8484803be091a00ef84da803be0c5200ef80e7803be0b9e00ef80a1803be0c5a00ef83de803be05020108805dc1f7401770461005dc0ca401770757005dc03740177000d005dc016c017704a7005dc21a4017701cd04da400fe0022003f84d9800fe138a003f8336800fe0866003f8396800fe12d6003f821b800fe1382003f8003800fe11a6003f80a8800fe0d1e003f8477800fe01c6003f8484800fe0166003f8340800fe0fba003f802e800fe007e00bb83ab802ee022200bb8288802ee0cee00bb8253802ee10d200bb80e6826d2007f0011001fc2704007f0345001fc177c007f00bb001fc26cc007f09c5001fc19b4007f0433001fc1cb4007f096b001fc10dc007f0909001fc02cc007f0681001fc021c007f0007001fc234c007f0053001fc18ac007f003f0077c144401df03490077c19dc01df001b0077c129c01df001f0077c1ee40181003f8008800fe1382003f81a2800fe0bbe003f805d800fe138a003f8336800fe0866003f8396800fe12a6003f84b5800fe0c56003f82d8800fe0bde003f84d9800fe086e003f8484800fe0166003f8340800fe010e003f8230800fe0652003f8029800fe016e003f84b0800fe1222003f828c800fe091a003f802d800fe0dfa003f8034800fe062e003f849d800fe052e003f83dc800fe145e003f815d800fe0bce003f8483800fe141e003f8099800fe0696003f8106800fe0512003f834f800fe074a003f8316800fe0d2a003f801f803be02f600ef8370823aa016700110059c1184016703290059c26cc016709c50059c19b4016704330059c1cb40167096b0059c10dc016709c10059c001c016708d30059c014c016700b70059c2424016709610059c05440167068f0059c254c016700b30077c0d1401df00ef008ec177c023b00bb008ec223c023b0a07008ec16a4023b060b008ec047402bf062b00afc1e0c02bf05ef00afc006c02bf034900afc123402bf051900afc016c02bf090700afc227402bf06fd00afc19fc02bf031700afc1d7402bf015300afc28bc02bf087500afc283c02bf016900afc1a7c02bf069500afc04cc02bf08eb00afc0e9402bf079700afc0a2c056901338197804ce0eaa0133815a804ce051603a4808ec0044023b09b3008ec2714023b066d008ec10cc023b072d008ec25ac023b0437008ec2704023b0007008ec234c023b0151008ec1a3c023b00b3008ec0d14023b05df008ec02ec023b088f008ec182c023b08ef008ec254c023b05a9008ec281c023b00ef008ec0da4023b0053008ec2424023b0757008ec1f6c023b0111008ec1444023b0677008ec12a4023b04a7008ec21a4023b090b008ec05d4023b0875008ec052c023b068b008ec1c5c023b02fb008ec221c023b0837008ec0bac0c59) (ReplayFast.packedGroup 3 0x903042d400d60022003584e0800d61366003584e2800d60cda00358219800d60e5a003584b5800d6086e00358484800d60c56003582f7800d6140e003584a9800d60b62003583c1800d6113a0035833f800d6000e00358469800d602a200358347800d6007e00358477800d601c600358029800d6105a0035815d800d60faa0035803a800d6110200358273800d60d1600358337800d60032089e8004c00440013066d0004c10cc0013096b0004c18ac001309c50004c18a40013048d0004c254c0013072d0004c14640013003f0004c014c001300070004c035c001300030004c1d64001304610004c0ca4001309b30004c10dc001309c10004c234c001301510004c1a3c001308ef0004c038c0013))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f0004c014c001300070004c035c001300030004c1d64001309b30004c25ac001304370004c2704001308d30004c05440013068f0004c23bc001300e30004c24240013062b0004c17bc001305b10004c002400bb0681002ec281c00bb0783002ec227400bb067f002ec1d7400bb0035002ec0d3c00bb0295002ec19bc00bb0019002ec054c00bb) (ReplayFast.packedGroup 0 0x4c0044001309c50004c19b4001304330004c254c0013072d0004c14640013))))
def a15 : List (Nat × Nat) := [(1,0x197c09e01e00e006c02200a), (4,0x197c1ac0cf0300078036011), (25,0x197c2fc0e106f035819409a04001fc0dc03e), (26,0x32f83fc1b80db067818003a011), (31,0xcbe04e), (34,0x32f85f81b80d6067832813408003f81b80c001e), (45,0x8803b01c80e106d833c0d205002480c0040011)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8219800360e5a000d84b580036086e000d84e080036000e000d84698003602a2000d834780036007e000d84778003601c6000d8029800360012000d84ac80036037e000d80e78003610ea000d843e8003606b6005a8004c00440013003f0004c19b4001304330004c27140013060d0004c03cc0013055d03144000e00220003801f8000e00a6000380038000e01ae00038001800260656000984d980026138a00098336800260866000983968002612d60009821b800261382000984698002602a2000983478002611de00098071800261212000984ac8002612c2000984a9800260012000d8288800360692000d833b8003611f2000d825480036094e000d8257800360cde000d8273800360c46000d80068013e0c56004f82f78013e0b62004f80278017e0d02005f83ee8017e00ba005f80848017e00ae005f81408017e039e005f83168017e0286087c802ec004400bb09b3002ec271400bb066d002ec10cc00bb072d002ec25ac00bb0437002ec270400bb0007002ec234c00bb0053002ec00fc00bb001f002ec1ee40181005780088015e1366005784e28015e0cda005782198015e0e5a005784b58015e086e005784e08015e000e005784698015e007e005784848015e0d02005784ad8015e0682005783ee8015e118a005784a98015e0c56005782d88015e0bde005782738015e0c46005780a88015e0d1e005784778015e01c6005780298015e0212005781408015e0c5a005784678015e0072005780608015e0d0e0057838a8015e0fc200578069803e2009f00110027c2714009f066d0027c10cc009f072d0027c254c009f096b0027c0034009f062b0027c16c4009f09c10027c17bc009f003f0027c014c009f00070027c035c009f00030027c0cac009f04370027c2584009f00090027c0d24009f08f90027c19bc009f04e70027c188c009f05110027c19dc009f004f002bc1d6400af0461002bc26cc00af08d3002bc054400af068f002bc23bc00af00e3002bc0c8400af0909002bc256400af0783002bc036c00af0a31002bc034400af0109002bc21f400af0663002bc148c00af0169002bc195c00af0a43002bc056400af064b050c400360022000d801f8003600a6000d80038003601ae000d8001800360656000d8336800360866000d84b580036086e000d84e2800360e5a000d84b0800360012000d81a48003611f2000d83378003609ce000d8311800360a22000d833b80036009e000d825780036094e000d8254800360eb2000d8230800361366000d84e08003611a6000d80a8800360d1e000d84778003601c6000d805b800361212000d84ac8003612a6000d83ed8003610d2000d853d80036039a000d80ba800360b7a000d80118003610fa000d834a800360e02000d809f800360286000d823b800360c7e000d8343800360e2e000d8316800361522000d8176800360cfe000d840b80036001a005783408015e140e005785428015e146208be8006c0d4c001b03690006c16ec001b084d0006c1f3403050009800880026007e0009802980026000e0009806b800260006000983ac8002608c200098194800261366000984e2800260cda00098219800260e5a000984b580026086e000984e08002611a6000980a8800260d1e000984778002601c6000984848002612c20009831480026091a000980048003606a6000d83ed8003612ce000d802e800360d02000d802f800360cde000d8273800360c46000d806e800361342000d807880036001a005780928015e12f60057802b80186039a0061809f801860f9e0061838b80186033a01ba802fc004400bf09c1002fc26cc00bf09c5002fc19b400bf0433002fc1cb400bf096b002fc10dc00bf0909002fc1a0400bf0007002fc234c00bf07db002fc00fc00bf0053002fc035c00bf0003002fc1d6400bf0461002fc0ca400bf0151002fc1a3c00bf08ef002fc038c00bf0961002fc26ec00bf0019002fc042c00bf01cd002fc238400bf08a5002fc003400bf09b7002fc015c00bf07cf00dc401760022005d8336801760866005d84e2801760c52005d80048017612ce005d84d9801760e5a005d84b580176086e005d84e080176000e005d8469801760fb6005d82468017612a6005d828c80176007e005d80298017601ae005d8001801760eb2005d81948017602a2005d83478017611de005d8071801760b52005d802e8017e00be0061833780186003200618085801861216006184528018605fa006183458018604d20292802fc004400bf09c5002fc19b400bf0433002fc254c00bf072d002fc16a400bf09b3002fc25ac00bf0437002fc270400bf0007002fc234c00bf07db002fc1d6400bf0329002fc054400bf068f002fc00fc00bf08ef002fc038c00bf0053002fc0c8400bf0909002fc139c00bf0263002fc188c00bf0293002fc268400bf0a77002fc0d9400bf0305002fc0bf400bf002f002fc1a2c00bf067f002fc017c1071005d8008801760cda005d821980176138a005d8314801760012005d84b3801761366005d83968017612d6005d821b801761382005d80038017611a6005d83ed8017612a6005d828c80176007e005d80298017601ae005d8001801760eb2005d80a8801760d1e005d84778017601c6005d84848017612b2005d81a78017614fe005d80ba8017610ea005d843e8017600ba006183378018609ce0061814d801860c460061833f80186027e006180a481c5a00bb0011002ec054400bb09c5002ec19b400bb0433002ec1cb400bb068f002ec270400bb09b3002ec25ac00bb0437002ec001c00bb08d3002ec002400bb07db002ec00fc00bb00e3002ec014c00bb00d7002ec000c00bb0759002ec18a400bb0967002ec0d3c00bb0a7f002ec05d400bb0875002ec0c8400bb012d002ec056400bb0953002ec146400bb052d002ec16a400bb0a07002ec118400bb0961002ec006400bb090b002ec052c00bb00f5002ec217c00bb0787002ec1a2c00bb031f002ec16d400bb08ad002ec1e0400bb061d002ec192c1431) (ReplayFast.packedGroup 3 0x7e10027c1e4c009f07970027c0d2c009f00af0027c0034009f00450027c14d4009f004f002fc05a400bf005b002fc001400bf0031002fc1b7400bf0027002fc04fc00bf0687002fc1c5c00bf00d3007c4016e0022005b83368016e0866005b84b58016e086e005b84e28016e0e5a005b84b08016e141e005b80298016e0642005b801f8016e12a6005b834d8016e074a005b834a80562009f00110027c26cc009f09c50027c19b4009f04330027c1cb4009f096b0027c10dc009f09c10027c001c009f08d30027c1f74009f003f0027c038c009f00530027c2424009f01510027c1a3c009f08750027c2144009f035b0027c1c5c009f01490027c0c2c0cfd000d8008800361366000d84e2800360cda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x72d0027c1464009f00090027c25ac009f062b0027c2704009f09070027c26cc009f04370027c001c009f08d30027c1f74009f05b10027c17bc009f06290027c1244009f01510027c1a3c009f003f0027c23bc009f00e30027c014c009f03210027c139c009f02630027c0a54009f09a90027c15ec009f01090027c188c009f032f0027c1f7c009f) (ReplayFast.packedGroup 0 0x27c0044009f09c50027c19b4009f04330027c254c009f))))
def a16 : List (Nat × Nat) := [(1,0x65f0678078036011), (4,0xcbe0ce), (6,0x32f85fc1c20db0400124040011), (39,0x32f84001ac0cd03f818003c011), (43,0x65f0bf04001fc0d706783340f406002f017003c011), (45,0xcbe11004f027013002000f0060024011), (46,0x197c2020fe07081780b8011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f84698013e0fb6004f83ab8013e12a6004f828c8013e007e004f80718013e00a6004f80048013e1212004f80a88013e0d1e004f81b48013e140e004f82d48013e009e006981ac801a6140a00698031801a610ea006980ba801a601ce0069852c801a605fa00698316801a605d208368031c004400c709c50031c19b400c704330031c254c00c700090031c1cb400c705a90031c270400c70a070031c26cc00c7096b0031c10dc00c709090031c0d6c00c7014b0031c052400c7066f0031c19fc00c7029b0031c0bf400c7030b0031c1f440b69004f80088013e1382004f84e28013e0cda004f82198013e0e5a004f80048013e140e004f83148013e006a004f84b38013e1366004f84b58013e086e004f80038013e11a6004f83ed8013e0eae004f84a98013e0a32004f801f8013e01c6004f80298013e02a2004f83478013e0d16004f838b8013e060a004f84408013e0682004f83e88013e0f16004f83c08013e0f0a004f802f8013e09ce004f83378013e1216004f81b38013e00c6004f853f8013e009e006980ba801a6120a006981ad821d200c700110031c19b400c704330031c271400c706290031c00d400c709670031c26cc00c7072d0031c25ac00c704370031c270400c700070031c234c00c707db0031c1d5c00c704910031c014c00c7003f0031c02dc00c709610031c121400c7047f0031c23fc00c7012f0031c187400c705bd0031c192c1431005f80088017e12ce005f83ab8017e1366005f84e28017e0cda005f82198017e0e5a005f84b58017e086e005f84e08017e000e005f84698017e02a2005f83478017e007e005f84778017e01c6005f80298017e0012005f83118017e027e005f84d08017e01e2097a8027c0044009f00090027c2714009f066d0027c10cc009f09530027c1cb4009f05190027c2704009f01510027c1a3c009f096b0027c10dc009f09b30027c1a2c009f02690027c1c5c009f06290027c00d4009f09670027c001c009f08d30027c1f6c009f07570027c000c009f003f0027c23bc009f00e30027c014c009f09590027c29fc009f01370027c04c4009f01750027c21d4009f087d0027c0d6c009f013f0027c1314009f02d10027c188c009f03350027c139c009f00990027c19bc009f03c30027c0f94009f04870027c209c00c500358008800d6138a00358336800d60866003584a9800d60e5a0035828c800d60012003580a8800d60d1e003584b5800d6086e003584e0800d6136600358315800d60b6200358027800d606d200358503800d60f060035801a8017e0d16005f81828017e112a005f81b0820da006b0011001ac26cc006b09c5001ac19b4006b0433001ac1cb4006b096b001ac10dc006b09c1001ac001c006b08d3001ac2424006b0953001ac1464006b0009001ac013c006b0a07001ac18ac006b05ef001ac16c4006b0783001ac2274006b067f001ac1d74006b0901001ac0544006b068f001ac00fc006b08ef001ac014c006b0035002fc20b400bf057b002fc24a400bf005f0034c0d3c00d3052d0034c14ac00d3066f0034c09dc00d301990034c229400d30a530034c28d400d300190034c1e14078d00358008800d602a2003584e2800d60cda00358219800d60e5a00358347800d61382003584d9800d612d60035821b800d6000e00358469800d61212003584a9800d60a3200358004800d6009e00358503800d60c56003582f7800d60b62003583c1800d6113a0035833f800d60eba0035801f800d601c600358029800d602920035843a800d602e2003581ac800d6140a00358480800d606d200358314800d6092200358477800d6016e003584b0800d60faa003583c9800d606220035852a800d60a5a00358183800d60a62003582a3800d605e60035801a801a6078e0069851b801a604ee006981e2801a607860069818f801a60ff20562802fc004400bf0151002fc271400bf066d002fc10cc00bf072d002fc1a3c00bf09c1002fc26cc00bf096b002fc10dc00bf0007002fc234c00bf0909002fc002400bf0a07002fc18ac00bf05ef002fc254c00bf05b1002fc1e0c00bf089d002fc19fc00bf075d002fc00fc00bf00e3002fc014c00bf0149002fc21d400bf01b7002fc240400bf08ef002fc20b400bf0929002fc0d3c00bf052d002fc14ac00bf0277002fc20e400bf01af002fc294c00bf0a35002fc1d8400bf078501e34013e0022004f83368013e0866004f84b58013e0c56004f84e28013e0c52004f84d98013e0e5a004f821b8013e1382004f80038013e11a6004f80a88013e0d1e004f801f8013e11de004f80718013e00a6004f84848013e0d02004f83ee8013e010e004f80278017e003e005f83de8017e0f72005f83168017e0cfe005f80bd8017e0292005f80c88017e11aa005f80e7806f2009f00110027c26cc009f09c50027c19b4009f04330027c1cb4009f096b0027c10dc009f09c10027c001c009f08d30027c2424009f06810027c1f74009f062b0027c18a4009f04910027c254c009f05190027c00fc009f00e30027c014c009f00090027c0544009f068f0027c241c009f004f002fc19bc00bf0061002fc1f7c00bf005f0034c05a400d308750034c0d6c00d301530034c052c00d3067f0034c1a2c00d302970034c0bfc061500618008801861382006182ef80186007e006184d980186138a00618336801860866006183968018612d60061821b8018612120061834080186010e006180048018612a600618315801860b62006182f78018601c6006180038018611a600618029801860bd200618385801860bfa006181a7801860c5a00618060800da00bf0011002fc270400bf09b3002fc271400bf066d002fc10cc00bf072d002fc25ac00bf0437002fc242400bf0681002fc00fc00bf00e3002fc014c00bf0009002fc258400bf0953002fc054400bf07d5002fc0cbc00bf0793002fc1e5c00bf0a0f002fc016c00bf08eb002fc1a5400bf0a19002fc1a7c00bf064b002fc216400bf0019002fc193400bf085f002fc292c0c39) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x798029801e6064200798004801e6016e007984b0801e612a6007980b4801e6039e007980b9801e602ea007980b7801e6127a007980ad801e612420079853f801e60ade0079852c801e60fde007983e7801e6069600798078801e6092e0079824c801e60c5a00798311801e6109a00798273801e604ae00798162801e6099a00798337801e6129a00798242801e6063e007982de801e60bf6007982b3801e60d2a0079818c801e60c7e00798130801e614260079846b801e600d20079840d801e605de02f68034c190c00d306530034c187c00d308cd03324013e0022004f83368013e0866004f84e28013e0c52004f801a8013e12ce004f84d98013e0e5a004f84b58013e086e004f84e08013e000e) (ReplayFast.packedGroup 2 0x1e60022007984e0801e6138a00798336801e6086600798396801e606b200798502801e61366007984b5801e6086e00798484801e60d02007984b3801e6000e00798469801e60fb6007983ab801e606a600798248801e602a200798347801e6007e00798477801e601c6))))
def a17 : List (Nat × Nat) := [(26,0x65f06b018003c011), (39,0xcbe10007f835803c011), (47,0xcbe0c803381840ae011), (48,0x197c2000fe06602800c0011), (49,0x197c2000ff06d81c40da06b), (52,0x2e883b816c08e01d00d805c02c), (60,0x32f85c42000fe03581840ae011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d84b08007612a6001d833780076003a002182738008602d2002180e78008602ea002183118008611ee0021843480086022e002182b78008613420021853d80086069e00218252800860cfe002181a58008601f6002182b3800860b7a00218011800860042005f84268017e0376005f83168017e063a005f834a8017e0e02005f81b08017e0142005f840b8017e0c7e005f80c18017e1426005f81aa8017e0c86005f85028017e0ca6005f81328017e05b2005f81368017e04e6005f81388017e04fa005f80278017e0cca005f8103822fa009f030104614009e0022002783368009e0866002784e28009e006a002782888009e0cee0027801f8009e0226002784d98009e0e5a002784b58009e086e002784e08009e000e002784698009e0fb6002783ab8009e092a002780a88009e0d1e002784778009e01c6002780048009e016e002784848009e12c2002784a98009e140e002782d48009e009e002783378009e09ce002783118009e14f6002782de8009e004e005f800e8017e02ea005f808b8017e0ade005f833f8017e01f6005f83c38017e0c5a005f81758017e14aa005f85428017e0f16005f850c8017e0c3a064a800ec0044003b066d000ec10cc003b096b000ec10dc003b09c5000ec1cb4003b0961000ec00d4003b0511000ec19dc003b0495000ec00fc003b00e3000ec044c003b09b3000ec2704003b0007000ec234c003b0757000ec0544003b068f000ec23bc003b066f000ec139c003b0623000ec29ec003b0023000ec02dc003b0021000ec1be4003b0053000ec0c84003b0a77000ec2684003b0567000ec0c74003b0727000ec1f6c003b0353000ec0024003b0003000ec2564003b0875000ec21f4003b013f000ec11dc003b0717000ec0494003b04c9000ec0534003b06e9000ec04140039004f80088013e138a004f83368013e0866004f84a98013e0012004f83968013e0b52004f84e08013e140e004f81b48013e006a004f82888013e0cee004f801f8013e0226004f84d98013e12d6004f821b8013e000e004f84698013e0fb6004f83ab8013e0006004f80a88013e0d1e004f84778013e01c6004f80298013e1212004f805e8013e11d2004f80808013e02ea004f83748013e10ea004f81b28013e0296004f841b8013e0e2e004f81758013e110e062c801ac0044006b09b3001ac2714006b066d001ac10cc006b072d001ac25ac006b0437001ac2704006b0007001ac234c006b0151001ac1a3c006b003f001ac23bc006b00e3001ac014c006b0629001ac00d4009f07570027c1f6c009f09670027c013c00bf0079002fc29ec00bf0623002fc139c00bf066f002fc242c00bf0787002f401e60022007984b3801e61366007984e2801e60cda00798219801e60e5a007984b5801e6086e007984e0801e6000e00798469801e60fb6007983ab801e60922007980a8801e60d1e0079801f801e611de00798071801e600a60079805b801e61212007984ac801e612c20079803c802be0f1200af83c3802be0c5a00af8485802be01ce00af8303802be02ea00af80a1821f200f30011003cc259c00f309b3003cc271400f3066d003cc10cc00f3072d003cc25ac00f30437003cc270400f30007003cc234c00f307db003cc1d5c00f30353003cc124400f30151003cc1a3c00f3003f003cc23bc00f300e3003cc014c00f30009003cc02dc00f30909003cc258400f3001f003cc017c00f3066f003cc181c00f304e7003cc268400f300f1003cc049400f3097b003cc05d400f30143003cc21d400f3062d003cc052400f30817033f4017e0022005f801f8017e12ce005f800f8017e1366005f84e28017e0cda005f82198017e0e5a005f84b58017e086e005f84e08017e000e005f84698017e0fb6005f83ab8017e01c6005f80298017e1212005f84858017e0296005f840b8017e11aa005f83168017e02ea0a588027c0044009f066d0027c10cc009f09c50027c18a4009f00350027c259c009f09b30027c1cb4009f096b0027c10dc009f09c10027c001c009f08d30027c1f6c009f07570027c1244009f048d0027c254c009f05190027c0544009f068f0027c00fc009f08ef0027c038c009f00530027c2424009f004f002fc1a0400bf0079002fc1a2c00bf0717002fc26dc00bf005f0057c139c015f066f0057c242c015f03670057c0bfc015f00990057c06f4015f00b30057c06e4015f00af005dc1f3c034100b38008802ce12ce00b384d9802ce138a00b38336802ce086600b38396802ce12d600b3821b802ce138200b38003802ce11a600b383ed802ce0eae00b380a8802ce0d1e00b3801f802ce11de00b38071802ce00a600b38470802ce131200b3853f802ce090608748057c0044015f003f0057c02dc015f066d0057c10cc015f096b0057c10dc015f09c50057c1cb4015f09610057c008c015f00210381402660022009984d980266138a00998336802660866009983968026612d60099821b802661382009980038026611a6009983ed802660eae0099801f8026601c6009980298026602a20099834780266039a009980e78026614fe00998241821d200f30011003cc270400f309b3003cc271400f3066d003cc10cc00f3072d003cc25ac00f30437003cc242400f30681003cc259c00f30007003cc234c00f307db003cc1d5c00f30353003cc124400f30151003cc1a3c00f3003f003cc23bc00f300e3003cc014c00f30321003cc002400f300b7003cc256400f30961003cc254c00f30359003cc12cc00f30a05003cc01e401330875004cc21f40133035b004cc052c013304c9004cc05240133014d004cc0d5c0133066f004cc19fc013304e7004cc098c0133029b004cc188c013309a1004cc29ec01330a77004cc03c401330145004cc00bc0133031f004cc16f401330027004cc04940133031d004cc1a54013301cd004cc09b40133063f004cc2484013301bd004cc06ec013308d7004cc09c401330a13004cc0d84013307cf004cc01a4013302bd004cc08ac0133022f004cc18740c9d) (ReplayFast.packedGroup 3 0x12d0010c05d4004308fd0010c1ba4004302550010c1a54004308750010c21f4004303650010c066c0043063f0010c0d6c004304870010c0d5c0043068b0010c1c5c0043002f0010c221c004304c30010c0c640043062d0010c06e4004302850010c0d04004302610010c09cc004308d70010c09bc004309bd0010c0b4400430a190010c22fc0043023d0326400760022001d84e0800761366001d84e2800760cda001d8219800760e5a001d84b580076086e001d848480076004e001d834080076006a001d8288800760cee001d801f800760226001d80038007611a6001d83ed800760eae001d824a800760692001d80a8800760d1e001d84778007601c6001d8029800760642001d800480076016e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7000ec234c003b0151000ec1a3c003b003f000ec23bc003b00e3000ec014c003b0321000ec02dc003b0909000ec2564003b0961000ec254c003b0757000ec1f6c003b0113000ec009c003b0681000ec0074004303450010c11a4004308f90010c03a4004300990010c02f4004308e90010c0404004305df0010c0c7c004305bd0010c23dc0043) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x110001c19b4000704330001c2714000700350001c1444000706770001c1254000703490001c002400070003000ec26cc003b072d000ec25ac003b0437000ec2704003b) (ReplayFast.packedGroup 0 0x7))))))
def a18 : List (Nat × Nat) := [(1,0x32f818403c011), (26,0x32f835803c011), (39,0x4001fa0ec075837017607c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd83968003612a6000d82d8800360642000d801f8003601c6000d8029800360006000d83a980036004a000d801880036065a000d84d98003612d6000d821b800361382000d80038003611a6000d80a8800360d1e000d8477800361212000d846c800360cee000d81a4800360046000d8340800360fba000d83e580036004e000d83378003609ce000d8131800360c46000d8006800d608f600358019800d6065200668013c0044004f09b30013c2714004f066d0013c10cc004f072d0013c25ac004f04370013c2704004f00070013c234c004f003f0013c000c004f00250013c1d4c004f00e30013c0c84004f08cb0013c0074004f09610013c2834004f01510013c1a3c004f09530013c0064004f04810013c1a94004f069504794008e0022002380048008e138a002383368008e0866002383968008e12a6002382d88008e1382002382f78008e1366002384b58008e086e002380038008e11a60023801f8008e0006002380128008e0ea6002380718008e0642002384658008e003a002384b08008e141a002384848008e02a2002383478008e140e0023844e8008e0cfe002383ae8008e0046002783378009e0032002782408009e0d4a0027834a823ca004700110011c0024004709c50011c19b4004704330011c1cb4004709530011c16c4004709c10011c17bc004703530011c139c004701090011c01d40af5001d800880076007e001d8336800760866001d84e280076023e001d808d82362000700110001c00fc000700e30001c26cc000709c50001c19b4000704330001c1cb40007096b0001c10dc000709c10001c001c000708d30001c0024000709090001c254c000700350001c1444000703490001c19dc000704950001c000c003b062b000ec17bc003b05b1000ec00740047062d0011c1f64004700230013c0084004f00d50013c021c004f01690013c1a04004f07830013c006c004f01090013c139c004f034b0013c0a0c004f05230013c01d4004f06230013c290c004f082d0013c050c004f029f0013c1b74004f00050013c016c004f075901d24008e0022002384d98008e138a002383368008e0866002383968008e12d60023821b8008e1382002380038008e11a6002384848008e003a002383168008e0fb2002380018008e0c560023801f8008e01c6002380048008e02a2002383478008e0046002782738009e0c46002780138015e00ae005f838b8017e0fea005f83ac8017e017e005f800f8002a00af0011002bc270400af09b3002bc271400af066d002bc10cc00af072d002bc25ac00af0437002bc242400af001d002bc18b400af0007002bc234c00af0023002bc139c00af0623002bc050c00af0009002bc254c00af0003002bc18ac00af05b1002bc17bc00af0035002bc144400af0677002bc125400af003f002bc038c00af0151002bc1a3c00af0021002bc05a400af0027002bc1c5c00af004d002bc02c400af0783002bc042400af034b002bc0a0c00af0523002bc01d400af06dd002bc290c00af082d002bc001400af029f002d4009e0022002784e08009e1366002784e28009e0cda002782198009e0e5a002784b58009e086e002784848009e003a002783168009e0042002780118009e09ce002780048009e12a6002780018009e0c56002782d88009e0bde0027801a8009e0a22002780038009e11a6002781ac8009e004e005782938015e0a4a005780178015e00ae005f81b48017e140e005f803a8017e106e005f85188017e0c12005f81b280c2200af0011002bc26cc00af09c5002bc19b400af0433002bc1cb400af096b002bc10dc00af09c1002bc001c00af08d3002bc00d400af0003002bc18ac00af0909002bc007400af062d002bc008400af0023002bc009c00af0527002bc00bc00af0359002bc281400af01cf002bc002400af0953002bc16c400af05ef002bc144400af0677002bc054400af068f002bc00fc00af08ef002bc1a0400af019b002bc015c00bf01bb002fc231400bf034f002fc0d0400bf05e7002fc1f8400bf00d3007c400be0022002f84e0800be138a002f8336800be0866002f8396800be06b2002f8502800be0a22002f833b800be007e002f8061800be036e002f80e7800be0012002f84a9800be0b62002f82f7800be02a2002f8347800be1366002f84b5800be086e002f8477800be1212002f83e0800be0f86002f83e2800be0f8e002f83dc800be0f06002f833f800be0ab2002f8340800be0326002f80a4800be11ee002f83d9800be118a002f837a800be01a6002f819a800be005e005f81f28017e146a02228017c0044005f09c10017c26cc005f09c50017c19b4005f04330017c1cb4005f096b0017c10dc005f09090017c1a04005f003f0017c2314005f05110017c19dc005f08f70017c0024005f02530017c28cc005f01150017c091c07c1002780088009e0012002784e28009e0cda002782198009e0e5a002784a98009e12d6002783158009e0b62002784e08009e0bde002784d98009e086e002780038009e11a6002780298009e007e002780848009e0f8e002783dc8009e0f060027815c8009e069e00c08011c0044004700090011c27140047066d0011c10cc0047072d0011c254c0047096b0011c000c0047062b0011c16c4004709c10011c17bc004700350011c0d24004709b30011c10dc004700070011c234c004700530011c00fc004705df0011c006c0047027f0011c1f1c004707b90011c1e0c0047001f0011c0ae40047034f0060400860022002184d980086138a00218336800860866002183968008612d60021821b800861382002180038008611a6002180a8800860d1e0021801f8008611de002180718008600a6002184ac8008610ea0021843e80086110e002180a1800860e2e0021831180086029600218273819ba003b0011000ec0024003b09c5000ec19b4003b0433000ec1cb4003b0953000ec25ac003b0003000ec18ac003b05b1000ec2704003b05ef000ec00d4003b0349000ec1ef4003b0281000ec04240035) (ReplayFast.packedGroup 3 0x2384698008e02a2002383478008e11de002380718008e0fb60023853d8008e004e002383118008e09ce066e8006c0044001b03210006c00fc001b00e30006c014c001b00030006c1d4c001b00250006c00c4001b001d0006c26cc001b09c50006c19b4001b04330006c1cb4001b096b0006c10dc001b09c10006c001c001b08d30006c0544001b068f0006c23bc001b00090006c2424001b09590006c254c001b03530006c17bc001b05b10006c00340047048d0011c18a40047001b0011c0344004704e70011c0424004706230011c1494004705a30011c11ec0047087d0011c05b4004701730011c2544004703410011c1f2c00470a550340400360022000d800480036138a000d8336800360866))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ef0006c2424001b00230006c18ac001b000d0013c0dac004f07bd0013c1ee4004f07830013c18b4004f067f0013c1a04004f001f0013c0084004f07cb0013c0644004f01cf00dd4008e0022002380018008e003a0023801f8008e004a002383a98008e1366002384e28008e0cda002382198008e0e5a002384b58008e086e002384e08008e000e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x110006c000c001b001d0006c26cc001b09c50006c19b4001b04330006c1cb4001b096b0006c10dc001b09c10006c001c001b08d30006c0544001b068f0006c00fc001b) (ReplayFast.packedGroup 0 0x1b))))))
def a19 : List (Nat × Nat) := [(1,0x197c03c011), (6,0x197c22009c04c0060024011), (14,0x197c0be01f), (16,0x65f0b802000f2011), (23,0x32f85c42020e106b825810007903881ac0bc01e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2781748009e103a02f68011c0044004709b30011c27140047066d0011c10cc0047072d0011c25ac004704370011c2704004700070011c234c004700090011c2424004709530011c008c004f036b0013c1f64004f07db0013c1f74004f062d0013c18ac004f06810013c03ac004f028d0013c17bc004f07970013c25940a31002380088008e00060023800e8008e007e002380128008e0ea6002384d98008e138a002383368008e0866002383968008e12d60023821b8008e1382002380038008e11a6002380a88008e0d1e002384778008e01c6002380298008e12c2002380118009e0c560027853d8009e0c46002782738009e0cde0027847c8009e090e002784c4821d2004700110011c0024004709c10011c26cc004709c50011c19b4004704330011c1cb40047096b0011c10dc004709090011c254c004705ef0011c16c4004707970011c008c004f06810013c1e0c004f082d0013c15f4004f028b02ea4008e0022002383cb8008e0012002384e28008e0cda002382198008e0e5a002384a98008e0b62002381a98008e1382002381b48008e0042002382f58008e0bd2002380308008e052a05188010c0044004303690010c000c0043001d0010c26cc004309c50010c19b4004304330010c1cb40043096b0010c10dc004309c10010c001c004308d30010c05440043068f0010c00fc004308ef0010c2424004307bd0010c1ee40043001f0010c18b40043067f0010c0644004300210011c073c01ed) (ReplayFast.packedGroup 3 0x72d0000c25ac000304370000c2704000300070000c234c000308cb0000c00740003032d0000c02dc000309610000c05440003068f0000c254c000300230000c0034000300050000c212400030001000cc188c003304e7000cc19bc003308f9000cc0064004f04810013c004c004f04870013c23ac004f048d0013c00f4004f06fd0013c1a54004f08f10013c1a7c004f05690013c2854004f06870013c1864004f0027001ac21d4006b016d001ac25b4006b006b001ac1fdc006b0329002c4009e0022002781638009e1382002784d98009e138a002783368009e0866002783968009e12d60027821b8009e1212002781b58009e0fb2002783ed8009e0fba002783168009e0c56002783408009e0512))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16d0002c05cc000b01750002c2534000b0a7f0002c112c000b062b0002c1bf4000b00050006c006c001b0783002e40016065a0005824680016093e0005838d8001600d6000583fb80016065200588000c0044000303210000c00fc000300e30000c014c000300030000c1d4c000300250000c00c4000309b30000c27140003066d0000c10cc0003) (ReplayFast.packedGroup 0 0xb00130002c1214000b04870002c21d4000b))))
def a20 : List (Nat × Nat) := [(0,0x65f0880270024011), (2,0x1d08e066ef32f83c01c80cf06602000e206402f014009e04d02500c004402000f80700240110070034012004), (16,0xcbe10107082000fe011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1393 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1393 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1393 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1393 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1393 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1393 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1393 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1393 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1393 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1393 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1393 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1393 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1393 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1393 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1393 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1393 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1393 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1393 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1393 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1393 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1393 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1393 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1393 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1393 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1393 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1393 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1393 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1393 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1393 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1393 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1393 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1393 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1393 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1393 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1393 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1393 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1393 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1393 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1393 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1393 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1393 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1393 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1393 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1393 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1393 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1393 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1393 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1393 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1393 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1393 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1393 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1393 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1393 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1393 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1393 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1393 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1393 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1393 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1393 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1393 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1393 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1393 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1393 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1393 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1393 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1393 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1393 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1393 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1393 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1393 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1393 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1393 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 30, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1393 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4638) : outRef i%2≠0 → outRef i/2<1393 ∧ newAt (outRef i/2)=i := by
  by_cases he0_36 : i<2304
  · by_cases he0_18 : i<1152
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
      · by_cases he9_13 : i<832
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
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
        · by_cases he13_15 : i<960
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
    · by_cases he18_27 : i<1728
      · by_cases he18_22 : i<1408
        · by_cases he18_20 : i<1280
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := routePg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
      · by_cases he27_31 : i<1984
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
        · by_cases he31_33 : i<2112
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
  · by_cases he36_54 : i<3456
    · by_cases he36_45 : i<2880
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
            · by_cases he43_44 : i<2816
              · have h := routePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_49 : i<3136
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
            · have h := routePg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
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
    · by_cases he54_63 : i<4032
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
            · by_cases he61_62 : i<3968
              · have h := routePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := routePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
      · by_cases he63_68 : i<4352
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
            · have h := routePg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := routePg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases he70_71 : i<4544
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4638 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4638 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4638 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4638 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4638 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4638 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4638 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4638 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4638 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4638 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4638 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4638 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4638 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4638 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4638 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4638 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4638 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4638 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4638 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4638 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4638 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 49, newAt (1344+i.val)<4638 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1393) : newAt i<4638 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_11 : i<704
  · by_cases he0_5 : i<320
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
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
        · have h := newPg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_16 : i<1024
    · by_cases he11_13 : i<832
      · by_cases he11_12 : i<768
        · have h := newPg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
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
    · by_cases he16_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
