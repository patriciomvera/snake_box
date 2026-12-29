import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3b54ec63af0ea20b602e40b78ebb095420c082c7990828ea0061871606201a8047c7323ae4eae3a7c2a012b02b60aa0ead3a782321244235080054e07f454d07ec54c152ce9d05fc180124018112784bd127c16e05bc21805e81730c3c3070c18305008026d075c1a4067419c04c412e else (if page < 2 then 0x3aa06981a5069219746681964a1a19a865a28706672a94a1916dc9e016d09df16ccaa3277852414a852326ac3ec0fb83f10fc0a100fb4ecb0bf03000c6021126f89ba26e49b82600165058cef73bb8ed93ad0ef63bb4ec93af853314f053a3b5cec812c073a131cec7125071912588a5 else 0x3c14ef33b08eab250893e24f493c24b49302aa092c24bcaa724c4aaa2cf4f1d3c68ef23b38eaa2a4c8f023a8a8b23acb2b22fcf193c4cf083c0cef93bc4ee73b34ea9223088927e886b219c87428a086921d4a291ecc7fb27949e42ce078026c09ae2c94f123c1cf023bc0ecc3b00eb5)) else (if page < 4 then 0x31acc6a3628c693620c681d907691d9cc323594c143590627162c58a3210546151cc65347cc623180d1b143850d30c04b9303cc0d33e0cf733ac3990e683a10e7839c0c08c523218c823134c4a3120c470700c2b3c84f203c7cf1c3c50f0b3c18ef43b40eac256c9572558f1e3c6cf0a else (if page < 5 then 0x3690da338d8b342cbcd843608e7e2bd4af22bc4aef357cd603968abf2b00e423538d4f3904e6334ecd3538ccd3438c8d3938c4a9f3450e53292ca4a3348cd138bccd338f4ca728f09cd31e0c7531d0e26264c98b307098a2480cf323688dd22d0d6921008491f787d91f60d68359cc6c else 0x24088ec227087720007a11e0473f1c986aa19b05b9155852b13344a70fe431b0a0021306c016a2f98be32f84be0380cbd42f44bc32f08deb399ce6639a4bb52eccddd2e90dd43760e593a0cb842df4b7a2df0b522d44b502d3cdae36d0e4b3a04db23a20b452d08d9c366cda538e0d9a))) else (if page < 9 then (if page < 7 then 0x10a842910a0424108841d1068419105c4150e403930dd836e0d8835e0d743570d103430cd432e0cac32a0ca03250c8c3220c8432003ec0fc036c0d802fce0525b4bf22fb0bdc2f14bbf2e9cba12e6cb8f2d60b492cf8b332cb4b1a2bfcac92ae8aac2a74a9129549e726c49642534932 else (if page < 8 then 0x1ee87b91edc7b61ed47b21ec47ad1ea47a81d807511d2074318505f917e05f417845e0160857715b856a15a455b141c4f913b84e9136848b1228488120048111f447911ec47811dc47111c046f11c846d11ac45f117845b11704581154452113844d1110443110843a10d842f10b842c else 0x9fc1af06b097425c8970048810703f8a67278c9da03c89ad269c45d1084414104c1fe077c15e053c14d04d013210f40a73d34f4c3d24f482c58ad029b0a0227fca0128009fd27f09f827d89f927d09ed27ac9ee27a490623588c6231082f209081720388071f407d11f3c7c71f087bd)) else (if page < 10 then 0x3230e34322ce3038b8e283894c343828e093820bfa38d4e1f385cc643154c533124c453064c123028c053018b982e58b951e80b391cf8988261c73c2618b262c4cb0e2c30b2a2c48b0d2c2c55515489c52a904c9261498326084a629aca62298048511d8aa911d0a8c11cca6a2984a5f else (if page < 11 then 0x45cd4d1a54699006498436f0b873764ce300c8c5a32a8a2628607d51f50e7b24dc9d523b8e5131f8dc63a48e913a40d90363ce893638e8735c8e14384ce1239fcd6a39e4e7739d4e8a3a08e8039e0e7639d0d263494e643988d043404e113958e103408e54383ce5239a0e583954c8d else 0x24948b81f84b0a3d0c01b009ce3b28349980014a760fc861b2958ae324e01a0065019309a82300b88a1e0f74d18253ccf424840330a5025a0b8ce943548d541a1804728501002c70a7229ecdff010404b04dc2950bc0b7122349a13928e4332c4cf62f88dbf33d4df3355caea36f84ba)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x265cb83100006a00246c41b0c05c0020410102400601ec012002c78e06401d207284d5163859014405120c7831f10483af2d6cb5c2e4cb942c00b1e2c10b032c88be92f68f513d3ca792a04a7a2a08996267899f273cf44237cf42215cf411db0f403cf8f3d2eecaf72be0a0728209d0 else (if page < 14 then 0x3510af43430d2f3504cc53740daa3a5cde439bcd453a3c67d1fb07e30f847eb1fa451d1ddc7761de076e1dd4bbc2f6c9262becb8b0f8c3c20f783bc0f443e63540dde3570ddb3770dc018f4871164421f1a3021700a02a31a5cb072c20a5d29f0a0f2c7c76628b85ca0900b780aa486c else 0x166c6a23648ccc369c64d25846a522588f92514dc13658d9734ccd993788d093428cb83300d5b3574b8c2be4b8a350cd423578dc237d09271944afc3584dc337d4e0439b0e6d3a34e6e3a3892e16948bb14788b9147c8e019305201454518146c85a216c85e192885934c0cbe34b0dcf)) else (if page < 16 then 0x3938e4d37f4a752e08e6531f4da6391cb7705d8177308cc220144c791a2839608b0bd6210cd94220404400e0b4a0b802e50a2067c19dc9630a0c17d015028d3354bf1367c3f41c5423b2f946723250cc819a42b4167c5a716a47df35d8d0d35f0dc83a54cc733248953338d7a3654593 else (if page < 17 then 0x3080c0912a49aa059c99b26c86522f606b7288022734f02b519b82c030fcb09013c6b300e46b62da8a2b01486880b142c40f6029921f003718f033e16bcdbd0e24bf608f42390224a0a01242250a188613870da000b095401d8b6f16ece6a2bd8bd536b022f16d485138b4e210220daf else 0x32e4bf310f830b10f0a3f24a08642e14a3b307c58c1e2478714e068d14b848d14c87d714bc3cc3278a0e2c6c9a4060cc933d1448f0bac4923798b9c0afce462bb4bf438e406c2150d861c4cc3e3d382b812b406e144c2c119981ab2a481531a1016435acc251a3c7da017cb6728bc11a))) else (if page < 21 then (if page < 19 then 0x598ca9022c8e90f002720efcd190bbc5a321ec42d0a60a0c3804644329081037e8c9629dc5c832b4637018005d32ac6c832b8e483384bf82fe4e701c78bf537843c910082dd27c43a201dc0790e6ca0608409bd15d02263a4c3091230db01950c7a2e387d61dcc6ad1ac08760eb0640 else (if page < 20 then 0x1dac7e01d08a5e23789243d285c92968a581840ce4339411838f806b3350d06126449a3374a9534a8e153398ab22ac4ab30b2c52c2f7c13c0fcc59607ac2030bd459825cc20d28881ec07d8d752810de01dc87680be8521196065716e0bb42f30958123884d29c466131c8df637b82b7 else 0x294453932687aa3108a0b18d00251a4cb7e29c0c9c18702a43084a053170b7f3800a3e2fbccc437f0ce82dd867f397497c3d1ca7817a008e2d689ca32d8a742668b1d295cdbb013804c2ba43a30164d931e9cd782748d272304aca33643c50010b752dc03fa16f89e821588b71b24754)) else (if page < 22 then 0x36dcb6932881160d0460818c8a212af4a240b9830a0eb85c306e479b2fa0bd9247c23a2eb8d0835447703100ca538e86732f3863a1ff0cd632440561f885a416e87db1f7006400d87dd00a463e29506b21e90063223c3110a94648316480d37547a21df4a802ee8d071f20da12e04b57 else (if page < 23 then 0x2f9c83a1f9c7ff2588d29310cbb92e401462ef88e11a804d71ab863f32f46331aa06c713acae11fe86652ee0b912db03f6316082a11206ac33346430eb411331fc3a60450c7034fcca03678955192490831bce4c2dd0beb3660db62468ccb332877918983b3036885f301cbfb3090398 else 0x3d48bca177061d1dd000018e063939e87340a4005e36887ed1fd84ab191c7fd296c7fe316c06506c864f1c6803a1f90dce)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x2de0eb706e842a2df06450064eb734a0b73009850737d0c6626843c232e43e032f86863374eb711b40382ffc06d01c040d2e78d3011640871e74d4f338c50435e46851a08eb72bfc46b1030bae2ff468030d06841020cd1015467f2e286873adc4671a04000367c40e11984651a0c001 else (if page < 2 then 0x3adceb726a4eb73adceb71e08eb73adceb73adceb73adceb73adceb73adceb7348c66b1974eb73adceb73adceb70fb8eb73adceb73adceb73adceb72e7ceb73adca1c26a8d1d18a8eb73adc9733adc2173adceb71a2c6903adc5173100b003adc345019042c01a0eb71c74c143adc053 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adc2ea3adceb73adceb73adca8e3adc06f3adceb73adcb713adceb73adceb73adceb73adceb7)) else (if page < 4 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 5 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7))) else (if page < 9 then (if page < 7 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 8 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7)) else (if page < 10 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 11 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 14 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7)) else (if page < 16 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 17 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7))) else (if page < 21 then (if page < 19 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 20 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7)) else (if page < 22 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else (if page < 23 then 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7 else 0x3adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb73adceb7)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x25e12997847e5e11d9784465c0ae01f00c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11d9602b00d803c01800b405400cd603b015802f580bc05600bd603b01780afb01780ac01729088ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520240047202901380264c0a603300d8050027011001b701780a404f1f08ec7c2331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160074742331d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a0140065b01d806c0176c07601f00ddb00f806c0176c07601d00ddb00e806c0176c03e01d00df601f00e806e321118c026007002000c80580280088c02600b002000c80580280088c02600b0038010006402c0148c02600b00380100064028008e403201700aee01f00c805f500e806402b1004800c0040011007003001110048014004001100700300111004801400600200088038019100480140060020008803801110048014006002000880300113c05e01f007cf017804401f3c03e011007de01f008803e1808c02600b002000d0050012d00e804401bd008803401724052019004c900c80440134806402200992019004801e48044012007,0xf9a0f840f6e0f580f420ede0e7a0e160e000d9c0d6e0d400d120ce50ccf0c6b0c070ba30b760b120ae50acf0ab90aa30a3f09db0977091308fd08e70883081f07bb078d075f0731070306d506a7067a06640600059c053804d404a7047a044d03e90385032102bd0259022b01fd01cf01a2013e011100e500b70089005c002e0000) else (if page < 2 then (0x2c2111b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020fe05f027807ff817c0b601fbe05b027807ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0b601ffe06102f816f0817c0b604ffa06102e8077e81840ba04dfa05d02d8077e81740b604dc205d02d8077e81840ba05bc205d02d8137c8164092019f206102c806708164092019f206102c812708144092011c205102680478814409e011c20510278047881840a204fa204f02680469e11fa701b80bc050027812808c00ea703380dc05e028013c09400ecf028813c01f6c09e04b005eb02d813c097ac0b604d025eb02781340976c09e04d025e7831c09e047c7033811c00f8e04f023801e82135a084be82129a08466761359d84be7611f9d8476740ba01f00f0076032015006a740ba03d00f807803b019006a740ba03d00f807803b015006a6e1299b847e6c0b603b00f8070037013005bb80e406e027e406e03300bcd423f3405a00f007003501900900293405a01d007803801a80c80493405a01d00780350190090029d80dc06a033,0xcd20cbc0c580bf40b900b620b340b060ad80aaa0a7c0a4e0a2009f209c409960968093a090c08de08b008820854082607f807ca079c076e0740071206e406b606a0063c05d805a9057b054d051f04f104c30494046504360420040a03f403de03c803b2039c0386032202be025a0244022e01ca019c016f015900f50091002d0000) else (0xbe84eefa12fbe8476fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580efe81ec0d605bfe07d03d80eff81f40f605bfe07d03d81aef2171bc8586f212fbc847ef2111bc03e010007903b01d00d0058bc03e010007903b01a00b0038fe07703380dff81dc0ce057fe07903b80dff81e40ee067fa07903a80d6e2161b8853ee2141b884eee2135b884bee212db8847ee2111b803c010007103701b00a0030b803c010007103701a00a0030b703b80fc07003781a80cc04efe06f02780bf7819c09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813ed80ec03801b40d406402600b3e81c40da02dfa06d0358137881b40d604dfa07103681afc81c40d2029f20710348127881a40ce049f2071034819ec214fb08506c213bb084bec211fb08476c2119,0xb440b2e0b180b020aec0a880a2409c0095c092e090008d208a408760848081a07ec07be07a80792077c0766075006ec0688065a062c05fe05d005a2058c05760560054a0534051e050804f204dc0478041403b003820354032602f802ca029c026e020a01dc01ae01800152012400f600c8009a0084006e00580042002c00160000))) else (if page < 4 then (0xbb05782ac117d60ad055822fac1760ad055dd82b415608beb05782b41575e0ad055822ee01600a90530290110028e805c02c01520a605200a3a01700b00548298110028e90548294113d20b90548296bc1520a7043da82b41520a5de05f028013e096047007b701780a004e826811801cdc05e028013a09404600737413a095046dd027813809b0490228035b409e04e026c12408a00d6d82ec13608bdb05d827c1377609f04d822eec13a09b045ed827c13a09bd805c028013209604a0063601700a004c8258110018d904c825c113ac0b604f025c12408600b6b827c12e087d704c825c10fae09f04c825edc13e09904bda8274132095b0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c04400433815c09e048023c10c00eaf048823c1179a0ad04e82373415a091046e682b411a08bad04e82341179a091046822eb412208d045e502a813408e046022c015520990488226fe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84befe11fbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa171be8586fa141,0xdd80da90d7a0d4b0d1c0ced0cbe0c680c120bbc0b8d0b5e0b2f0b000aaa0a5409fe09cf0979092308f408c508960867083807e2078c075d070706d806a9067a064b061c05c60570051a04c4046e041803e903ba038b035c032d02fe02cf0279024a0234021e020801f201dc01c601b0019a0184016e010a00a60042002c00160000) else (if page < 5 then (0x1fa0ed07582b7c41da0eb056f883b41d60cdfa07703b01d60ca05501abe01d20e60720320150068f907883a4153e20e907382a7e41e20e9073c001c20de06e03601a00608003841bc0dc06c02800c10007083781b80d00500182000e106e03601a00a003070837c1b20a1e106f8374143c20df06e8367801be0da06b033813c05efe070037c1ac0ce04f017bfc1be0d7067ff837c1b609fff070837c13fc20df06b833ffc1c20df06dfe83841ba09de106e833413bfa0e106e8337741b60cd04efe83741b60cde106e836c13bc20dd06d8337e81bc0dc06d832813405ae106c835c133f20e106c835fc01c00d10670320120050f007003441980c80480143c41a20cd048f0834419a091f1070834419bc20d10678247c41c20d1067f703781a00cf065031811dbe0d1067813fb01b80d0066832811804ceb06d832c117d60cd065822f6c19a0cb045f5836c19a0cbe706b831c08f9e0c7043811f5c19e0c7043e4831c10e047fa05f02f01760b204d00ebd817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f405e02e016a0b204a00d3d416a0b3052f702c015e0aa053023805ddc0be05802bc15408e0177602f01600ad0550290059d80bc05802b415408c0167602f01600ad0520230059da0bd0568297b415a0ab052f582bc15608b,0xf450f160ee70eb80e620e0c0ddd0dae0d7f0d280cd10c7a0c230bf40bc50b960b400aea0abb0a8c0a5d0a2e09ff09d009a109720943091408e508b608600831080207ac0756072706f806c9069a066b061505e6059005610532050304d404a504760447041803c2036c031602c0026a023b01e5018f013900e3008d005e002f0000) else (0x2e40736e037b1018d780beb405b5602ba9014d3809e9404b420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130e0078003fc1f40f607703780fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f4001fe0f6077037817c07eff077837c17f0007e83e81e80ec05e01f2000fd07a03b01b80bc03e7f03f01f60f207502e80f5fc0fc07d83c81b40ba03d7f83ec1b60bbff07d83ac1b7fa0fb075836ffc1fa0fb06dc001f20f607a03601700788003e41ec0e806c02e00f1f20e906c82e7e01ee0f2073035816c076ff07b835c16ffe0f907b82dffc1f20f706bff83e41ee0e78003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e1fc0f007783a81cc0ce0377f03c01de0ea07302b80ddfc0f0077839819c0ae0377f03bc1d40e606702b80ddfe0ef06782bffc1e20ef057ff83c41de0cfff07883bc1cfe20ef07582bffc1e20ef075fe03c01da0ea07203300d9f80ed07503901980ac0367e83b419a0adf1076833415bfa0f107682b7f41e20ed066f683ac19a0ad,0xcc20cad0c980c830c6e0c590c440c2f0c1a0c050bf00bdb0bc60bb10b9c0b870b720b5d0b480b330b1e0b090af40a9d0a4609ef09980969091208bb0865080f07e007b10782075306fc06a50676062005f105c205930564050d04b60460040903b3035d030702b102820253022401f501c60197014100eb00bc008d005e002f0000)))) else (if page < 9 then (if page < 7 then (0x1e009c03800700273806500e004f3813804e00e004eb813802e00e004e7813801e00e004fc013007000c004f3813004e00c004eb013002c00c004e7813001e00c004e7013001c00c004fe01e609003c0043f81ca09003f0043cc19c09002700439417409001d00439415c0900170043cc1580900160043941580900160043941500900140043cc13c09000f00439413c09000f00439413009000c0043cc1200130087802400e0013008480194026010ce0480138026010ae04800b8026010a804800a00260109e04800780260109c0480070026010980480060026010fe06701f809c005f3067013800be60ac0160016b00e602c002f98270038005e3831b8e046808207fc0fffa07dfb03dfc81e7dc0efea075f3039f881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f440a39a04dc9024df80fef407b7603b,0xa3d0a0109d20996095a091e08e208a6086a082e07f207b6077a073e070206c6068a064e061205d6059a055e052f04f304c40488044c041003d40398035c032002f102c202930264024e02380222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0x3cc19c0ac02700b33815807302700b33815806502700b38019c0ac03001380599c0ac02a8138059e60ba05600e8059ca0ba05600e8059ca0b605600d8059e60ae05600b8059ca0ae05600b8059f00e505401e0051ca0ba05400e8051ca0ae05400b8051ca0ac05400b0051f00f304f01e003de60ce04f013803d9c09e039813803dca0ba04f00e803de60ac04f00b003dca0ac04f00b003df00f304e01e0039e60ce04e0138039ca0ae04e00b8039e60ac04e00b0039ca0ac04e00b0039ca09e04e0078039f00f304c01e0031e60ce04c0138031ca0ae04c00b8031ca0ac04c00b0031ca09e04c0078031fc0f303f004ff01e607c009fc03cc0f0013fe03f0194027e6065009f801c00ca013fc07001f00c0013f30700180027e00e00380180027c0065030004ff819c07e027004ff019c07c027004fe019c078027004fcc19c04e009e7019409c013f305d00e8027e60b401a004ed00ca034009ff02b80fc02e009f982b805c013ae03280b8027740ae01d00b8027e60ac016004f80158060016004f3815804e016004fe0150078014004fc0150070014004f80150060014004fcc13c01e009f802780e001e009d6027805801e009d4027805001e009f98270038013,0xe160dda0d9e0d620d190cdd0ca10c650c290bed0bb10b750b390afd0ac10a850a490a0d09d109950959091d08e108a50869082d07f107b50779073d070106c5069606670638060905e705b8057c054d051104e204a6046a042e03ff03d003a103720343030702d802a9026d023e020201c6018a014e011200e300a7006b002f0000) else (0x6d0268037481240132408e009d2049023d9024811e8812408f4606301980ac048023801b28016a80172815728136a81364801728126a81273009ec0277009d40275806c0172c01a00b8e027003c700b801e700b801e3802400f3802400f1804e6005e2c703e046efd886b1d6069df807981e00cbe60e00328183e01e607802aff03cc19c07e0277f03380fc0730277e03cc19c07c0277c03cc19c0780277c03380f00730277983c019c0700277f03380fc0650277c03380f00650277983380ca04ef307003380c004efe06701f80aa04ef806701e00aa04ef3067015409dc00ce030015409de60ce05d0138075f00f305b01e006de60ce05b013806dca0ba05b00e806df00f305701e005de60ae03280bbcc19c0ae02700bb941740ae01d00bb9416c0ae01b00bbf01e60ac03e00b3f81ca0ac03f00b3f01ca0ac03e00b3cc1580650167283801580600167982b00aa02c,0xa870a660a450a240a0309e209c1096a09560942092e091a090608f208de08ca08b708a50893088108610840081f07fe07de07bd079d078a0778076007480730071806e906ba068b064f061305d7059b055f052304e704ab047c0440040403c80399035d032102e502a9026d0231020201c6018a014e011200d6009a006b002f0000))) else (if page < 10 then (0x1ba0cd046f6837419ba20cd046f6834419bba0d1066f68334197a20cd065e4831c113d20c9063ec832418fa20c9063f3035819c0c8063821b9419bca0c9cd064d5826c1175608f045cd823c1173608d045c782341178e0a7043e3825c10f8e08f043e3822410f16087f6073ee073ea073f606b015fb03681afb819c04fdc0ce047de067023e9033809f4819c08fdc0d2067ea065da065d2065e6067e6065d6065ce065f605b00ddb025806fd816c097ec0ba05bae04700bf702b811ef815c08f640ae047aa015ea055ba055b2055e6013b6013e605bae013e6057aa013e6055b6055ae055,0x72106ff06dd06bb0699067706550633061105ef05cd05ab0562054d05380523050104df04bd049b047904570435041303f103dc03c803b403a0037f035e033d031c02fb02da02b9029802840270025c024802340220020c01eb01ca01a90188016701460125010400f000dc00c800b400a0008c007800640050003c002800140000) else (if page < 11 then (0x69c33980177c1ae09fb002000c205e02c01400416004001840bc05c0280082aa002800c004ce057023f883b81ca0d00587803940e10007c83941c20d705c7283841be0cf0494b815c072037019007c03b01b80c005e0220090038009ca0b005782b412208be5057824812208fe3819c09fc702b813efc03941780b004580b3941780b0056822c059a70ce60e5be03f010007d03d01c40b604d01e5c01e008003e81c40dc0680278136f00f804001e40ec05501c7f03e01ee0f2073035bb01600ad0550290119e60b3fb079fb83cfd41e7f60eb055f783ac157f60ef075f683ac157f60ed075f3831c14fee0e7063f7839c18fd20e7063fb83a41cfca0a5f5072f68397a41cbe60ebf3073f5839fcc1cbd60e5e7072fd836c137be0db04dfd837c1b7f60dd06dfb835c12fae0c704bfb835c18fee0df06bef835c18fb20d704bfb83641afb20d7063ef83641afe60dbf306bed835fb419a08d,0xac30a9e0a7c0a2509ce099c097b093f091d08d3089707e5079c0760073d071a06ce0685066005ef057e052704de04950480046b04560441041f03fd03db03b90397037503530331030f02ed02d802c302ae02990284026f025a02450230021b01f901d701b501930171014f012d010b00e900c700a500830061004c003700220000) else (0x64805d00eb1002d00697e015802ce2c6ed0720193391926aa021800c004aa808a00500138c0cee3013b4d0130091900a804c024008802400a00300136283f81e407e03201680ada680a204f008e382f814009f04d021c03dc006503001680ac0548003c81c20dc068028013e0920305f01f808003e81e80aa03cee07202d0150072017009002720150098044821801190098048022410c008cc056027011a08a00647007802000e804c0192e03f813c07c03001780a801db141b40d603f817c09f6007002000c205e02e013c040011eb06d82f81780bb055026afc08003f81cc09e03ef605f02e016e0a604b7982f81780bb04d00eaaa05380dc05e02b814009e01f00d805c01c004e004001840bc050024811c060020008803a5806501e00c005a00cf005702000e206e036014007c03001780a801dbb8d8a0f38003841b80d70638282000f107083601ae0cf0507f038010007f03d01b80c205e02e016007c020aa802f008803c0099cc1980c8038814409fb40d602d015800ba680cba680abbb8d8a05a02b4001fe0fa077037817d55025c0ae03700f806002f01680a401c004aa804f017803c009100480140060029010004401c007880240092047018008002200e9702b80ce04701f00c005e00e8003c41dc0e806682c00e17004001c40dc06501871c09e049e3839c19fc706b833f7c19e08ff305f02e016e0968003fc1e60de05f01fa000f107703a01a00b0f605f02e016e0b204b4001fa0fa07a03b01790007083781b00d00504001c20de06d834019a0a00304001e20ec0740340161ac09e04c025c10c016,0x1253122e120911e411b2119a116811361120110a10e51076101d0feb0f950f4c0edb0e840e220dd90d900d470cfd0c990c4d0bdc0b860b3c0af30aaa0a100986093c08a50880083607df0748070906bd068106690651061f05d5054805090498043403d00379032f030c02e902c602a40268021e01d4018b014100f7009300490000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x34e19cc0980488003b81ca0d00387203501980c805a02b0150044012e406a03301900a804c0240088009c80d4066032008802400a0030012de07203501980c8022b681c80d4066032008b901900b405602a01300900120027202d01580a8022009002800c004bd81c80b405602a004a4e07202d01580a8012c8054026012004401200500180090d032015009804800251c04401200500180090d01100480140060025f41d407a03701b00d604a0155c419006802c01400920460045c411404a015006801c00c005c7c11404a015006801c00c005da804e0260038018b5057f04e0072d302700396a0afe09800c5a604c0062c015541240900090042bf024812001200857e2aa82480255f8aaa09000876a39f83c81e007203874107903c00e4070ed474107901cba183c80e5c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8470307303900cc064e80717073019bb583f80fddac1f807ced4743e7c717d8a0da06b01680adbb8d8a0d602b6ee06d03580b4056dd80d602b6730660320098048d3867306401234d0320091a70ce60cc02669a339e4805b00db2418871002b805d880bf37e0150028bf05d1b50581b4c57fed60f803c70237683800c1bbc1c0060d6069b067013b4e833809da6819804c,0xeda0ea80e6b0dfc0d8d0d1e0cd40c8a0c1b0bac0b620b180aa90a5f0a1509cb09670903089f083b07fc07ca07a50773074e070206c30691065f061305d405a2057d052404d8048c0440040e03e903c403ac03940355032302e402bf0280024e022901f701df01ba01a2017d016501400128011000f800d300a1007c004a00250000) else (if page < 14 then (0x17e0bb04ff083781b00d0058818384142099e105082778414209fe10508247fc17e0b7ff05f82be020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05bc406202de4052019e406e029e406a029f2039014e202d014f101880a6040fa0798103f81f7e80f40770207d030c081f40e3880bc0230807402384042011840320118403e011e2031008c0017c0bc05c02c01410105cdc8286f41737e0b9b9058e1010807fb585f81fc07603701840bc02f8f02780bc05b02780bc04001f00edc02d813c07802f010007c03a00e00658010006102e016c0a004f0104400a002f010004401c00caa806e02f014005e02000f804401c00c0025d008f02780bc022010006802c00eb001c40c205e02e0140041c0c1e40ea07303900c9d08e060ea07303900c9ac41e6054dd805a02b5f028813fa01c5c0d4066e705c02c01520a404400a2000e506782c00e004fba009e011007a3805b02580f004001d0064001ca0d005801c23c05e01f008003e01600774038b81bc09e02f,0xc750c530c0a0be80bc60ba40b820b600b3e0b1b0af90ad60ab40a910a3a0a1909f909d909b90998097809580938091708f708d608b408920871084f082d080d07ed07cc07ac078c076b0721070b06f606e106cc06b70696063005bf054304df048803fb0388033102e502990274024f022e01fc01a6015c012a00d30096003f0000) else (0x18404201dc4043620af056d882bc123e20b1057fe03b00fc080fff010fe031fc073f80f6f41637a0b5056de82ec15bfa0bd04efe82f415bfa0bd05dd082741334209f04cd082641234209f048d88286f41430207f038c081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f807e040fe061808286020b18082f6020bf8083c41c30107c8386020f9078c041fa0e18083f41e37c07e02000fe07d03a0170077e80d403be80ec06bc80d4033c80dc06bc80dc033e4072037fc06e01ff203900cc201d00cc201f00ce10108067f01b80bff01d80bff80fc05ff80bc03fc406202fbd05682768413a091a104f8276fc1760b7,0x7d107b0079d077b075907370717070206ef06dc06c906b606a1067f065d063b061905f705d505b30591056f055a05450523050104df04bd049b04860471045c043b041a03f803e203cc03b603a0037d035a0337031402f1028d026d024d022d020d01ed01cc01ac018b016b014b012a010a00ea00c900a900880066004400220000))) else (if page < 16 then (0x10007f83c41d60e806f036c1a10007f83cc1c20de06c0342000ff07883ac1bc0db05f6c507303901ac07203301900b40568003fc1ca0e106781c3fc1fa0f407603841b7780b005682a814808c8003f41f40f407882b6000ff07d03d81e20e1067c001ca0cf05801c26007802900e806402600c0044c00f007001d00c804c018008d005e8244116088d0058028012208b04457e0480040009e20cf050024411c08cb001c40c205c02d814009e020c7058028012208c04380422005002780bc0400110067e83e81e80ec06e01f3ac17c0af056829811c02efd07883b81d00b0056dc00fe071032813c06155025c07f03380c005e02d0070012aa04b823c06e02f00c005e02000f80380090007f03941a00ce03801ba5c07f03700c005e0260074b80fe06e01800bc05400e8f01fc09e01f00d004401dfc08003f81e80dc05e01f00f00700300107f02000fe079037017807c03c01b80c00419201740b601fc400a0029010006402200e88014009e02900f804401155022005002780c005a01d008801220050016807402200e8003841bc0d80678247b583f81f0081fd07d03ac1c20db056dc01e008003f81c40d804f008ca015006801b80c005202601247013805c01d808003e01d0067f83e81ec0ee06f01fab810006e01f00f006e03001780a8052020ee05f02bc14c09104777033c17c0af0550246fc07f03b01b80c205e00fc0017807c03c01c00c004001f00d003bd0168077d01d8077e80f403bd80b905682a814802cb105682a6e4152099b905b82a7e41720b58083f41f3620a9048d882b4123e80c7c4162091f105882a7c41620ad8403e01d,0x12b1124d11f6119f112c10e21099105010060faf0f720f0f0eac0e700e270df50dac0d480cf20c9b0c520bfc0bb30b690af60a690a1209bb0964090d088307f907c70770071906a6065c061205e00597053304cf046b04220398034f030602af0232021201f201d10188016601440122010000dd00bb009900860064004200200000) else (if page < 17 then (0x71c1ce087af047821e3005802480a404001900b71c0ae049e3815c00f9cc1cc0da06b027012405602467306b83380939201dc0be058023811603f00ff4107e03940f9c80d6067815809a022e060f307201fc0de064027ff01fc0e205b028013c04001f0088032000fd079838413be80bc05c02d812807c02000f806801de40e406b033c0ac04d01100823c05e02d80ec04001f0076d02e813c09b049022bb51c0c1e40e40325800970478124090038817809e02f010007c020004c900f2078839019e0be05801fc07e022afc11e049017807c03b01b808003e00e0024e015809a02280039419e09103874238b83a81cc071037813eaa04780fe05b027807c0320110025800e206102d813c09a020b883f810007f03701780b602000f803ac20fe04001fc0dc05e02d808003e00eb883f810007f037016c09e01f008d840fe07102781340400110076c50b083f81e40f007202000e206402f01680ac05002780f80615f82c209e04901b80bc030017808003e00e0025800e206102e014009e02000fdf80680244118088016008803c010b002000c205e02e014003b0007883ac1d00d00585802aa83c012409003800435816c09804b824810dc80e004e015809a02201000740193807f03e81700b604f025008003a01a0065540e3835c09e004d6069b06b813ac0024812004f00f804801e004fe071028013c04001f00d0044019700a002d00e806802200ebf03f810007f03d017809e02fe3835c1930007f83f41d80eb06e02b6aa04400a004f018008002200c0025f81fc08003f81e40ce05e01f5540bf053825c0fe03f819c0bc050027812805e0048003c41d80d006782bc0e19201e609a01d00b004401efd07983b01b90007e83cc1c20dc06c03400c10007f03f41ca0dc06b81f2000f1072833c15f780b803e010007c03a0130065f01f808003e81cc0b801dc400eb06782f815a0920174001fa0f307803901b80cce3839c19355038e0c90278012000f107703a01a00af,0x169f167c165a160315e015bd1557152514bf148d144413eb136e133112b5125211fb11b2117310cc104c0fbf0f900f530efa0e870e300db20d340cc30c5f0b910af70a930a2009c9097f092608dd086d07e307a40772070c069d064805e405c1056a04f7049303ec0395033c030d02a90252021501b3015c010300ac0089004a0000) else (0x7282c0152099048e402a01200890434d816c03e01c00dc04c013b00092048013c05e012007c780bc03e010007c0276004001840bc0550285f810007f037016c09e03bbf03f810007f03d018409e02fe060f207803900e1bb8ce60ce027f1c1ae087ba009c04900727407301f00f007602a9d016c07c03c01d80c8055f40c205e02d812807c03c01d80a80356003e81840b60500278082000c205c02a814007801d00d6ee34d804ff810007f03d017809e03c01d80bc05401aec05682a814808c0164780bc04f017808003e01ab001f40c205e0278074023fe0ee06d827c12c08edd804ed38673032e102881266010006102f014009203700c8058011a00c9054828012208ed88673ddc6c5009cb815c06e01d80bc05a00efc04e02000fa07a036018407801d00d0053fc1e20de06d833c177bb8d8a073fe04001fc0dc05e02d80ec04001f00777837c19f00070836c1b00d00500183201720b5044821b4e19cc1ae0ced4066032016c0980480110012ec15e0ad0177982f81780bb055703079008f6813c09c04d8248115d00e071e04f017807601f00e803bf810007f03b01b80bc02000f806802dc703901a80cc06402b81300440049c040017007c03c01a80c004001d00d00669c11e03701780b6050027811807c02000f803af815c03f7004001c40a004901800bc0137804001e40ec06502c4780bc037010007c00f7104001fc0dc06102f015c0a003e01057023801fb817c0b005782a814da00b00500244118088b001840bc0550280083b01d60bb05802b411802cb4c09c043807c036004e383c01d608703871c1e00eb06b03200e004fca05a02b0048014006,0x12e312a7126b121411bb1171112710d0106c102d0ffb0fd80fa60f5c0f050e890e320dcf0daa0d200cd70c800c290be00bc80ba30b820b050abc0aa40a7f0a28099e0955093008b30891083a07fe07cc076a073b06ff06da06910679062205a5053404aa041203f1038d034302f9027b025a021101c8017e012800dc009f00480000)))) else (if page < 21 then (if page < 19 then (0xe3812400f3e092048823f62155019c0540025e01f008003f81e40d005801bcf02000fe071034013c03e01a008f1c1e60ac04e013c098011006ff027810007f03d01b80bc04f00f8068023f40be05e02ec15409aea05701e80dc06c0358128076030017803bc010007f03e81c40dc06b02e014006001df004001f40e206502e01400780308e017007802000e804f881b80c205e02801240400110076b034d839c09d0007f83e81ec0ee05f4e817407d03d016c07c03b015007fac17c0b0057829811d9200fa03d0174001fe0f607903901bc0cf05f79039019e0be05782a412408ee840ea07303901ac06402d015ae803c81e20e106782f812402200f67827c12408fd706782ec14009f00f5f808003f81e40ac050024009e030011007400974038e092043019c024004cf049024411f740b4e022cf057824811fe40f1077839019fe40ba05a02cc1253e09d04d821b9815c0a8053821bc81d40e60727202d01500a501249022810dfc0fb07903a81b40bafe07902c409e02d00e8046e804b80fe06e01800bc04c01297019c07c030017809801dd60e407003380cc0600277603ac1c80af056824411c08c0086202bf071c1d60d6066829811c08802780c4009880afc0f1075833414c08e04400c4009a00910470230110010d620f3067013bcc10e04e025802e8813c097e609c02601200391c02a80f003a0110066ee34d83ceaa013c02200fd8a0f3009ff83c41ca0afb002000c2057028011c03fc20cf058024411c08ced60f60728360102071e505802b413a08c0165c00f20710360140060029aaa0e50560248058022aaa0e5057024805c022e8471707281c40de02fb005550728248120010e5070024004201f,0x137c1359132a12eb1287121711b3112910e010560fcc0f5c0f120ea30e710e270db60d6d0d3b0cd70c740c0e0b9b0b6c0b230a890a300a0109dc09ad09710935090608ca089b085f083d07f4079e073806e1068b061b0581050104b80486044a042903ed03a3037e034c032702f802a10258020c01c3016c012000d40088003c0000) else (if page < 20 then (0x1744150028ba20ac0165602a0058028d8869b02a62105b00db1082e8075bb8d6369c13c02200f6b106d01680a9ac41ac05602a70834419e0a0038007bc81c20df067824bfc1e40df067824b620017c41c80d1067eb103501980c80540260120044004e4068833c123c20de06e03581a00c80500262701300950490052d01300950490053c81c20df04f824be01b20d606402600b1f80dd06d0330139c80cc0647903681ac092fc07003741b409c02e7e03801ba0cc04e0173f01c00dd06d03300b95c08001f00f006e03001780a80520200077e027010007d03d015407802000e806a000ff07b03ac1bc0be03f6e02f00dc06002f010007c01c007b803c010007103701b009e011fc04001f40f4071036017007c038018007c03b2e05701b807c03b01800bc01c00bfc06d02000fa07a03601780b604f01e0074017d041fc0f205701fc0e407103701ac0bc05b028013c09203e017803ac0080030816c09e04901000773812408f7e01d80cd058027407602b005f42381871c1e40e405081c00c804fc9012e05d02b80fe04f01f00c001c00bc9011105681fc09e03e018007c02200be383e01d20e406782a3581a6c1f00e9072033c15004efc07d83c81d40da05d7c02000f207603881b80b005001c00c00537e01d00b80580298110028bf212e05d02b80e206e03580f801d6004001840bc0500248066000fe07a03701840bc05c028013c03f7104001fc0e206e03081780b6050027807fb585f01f807a036018403bdac2000f607403601700788003f41f40dc06682b40f9dac2fc0fe04001e80dc05e01f6b1009f903c41c80de06782bc14209201769c3398156fc08003f81e80dc04f00ff982f81780bb045c001fe0fa073831c17dfe0fd07282eee813c07a02f00f807803b019007c03a00e,0x1471144c142713f813d313ae13891371133f130d12db12921256121a120211d31160113110ce10921056101a0fd10f950f730f440efb0eb20e690ddf0d620d0b0c9c0c380ba10b300a9909be095a093908d3086007e00760071606b0066705dd0584051104ba043d03b20359030002a90243022b01bb0196013f010300b9008a0000) else (0x33983940c2051fe05d02000fe07a037017807c03c01d80a8035b60be050027c12c08eafc0e505802b010e07101880b3a81740ae055822b9409d7401ca09e00f4780e405e02d015008e03e01d808804001f00e80280096003881840bc05802800839419e0bd0386730728157c81c20be050027c12c08ede06382f814009f043807a3c05e017808003e0160076802b413a0910458223621ac01c80cc0276f02bc13e09d04d022fc01b60ce06601c2000ff07d03d81bc0bed621c707303901ac04fdde0e50678274122081f2072033c17c0af0500246000ff07d03c81c80cf05f49fe83c81e20e406782c00e1c007103701840bc04902380c0041ee0e907003677719cc19005a027811f761a6f5883ac1ac06602d015ab813c02e00f6c40e3833c12406700274107903b019e0bf03901c358039019804e0264001e40e106e033c124091da06b02480d406603201680ad9cc1e40e606402700cc06402b0150091b100cbac40b405602a4001e40f1074039019e0b0e1050808803c01000258006d033819209000900400090007203841bc0db068031c140060e406782c01400920488230021ca0d706702b00580220090012000f1075833c1600adba20ee05d823805c02c8003c81e20e406783241600a9d8804e026c041c20de06d03601a00cc04e4001fe0e406b833c17c07e01d00db7683c81c80d106781c80e00640305a027012a0928003f81e407f039013c06002d00e8047c81c80c703901980c8054024011c04401200500180090007883b81d80e406782c00e10007883ac1c80cf06682c00e155413c02200f004b8102840c005a02b015004401ed880ce02a013afc82b805d7e4168034b52022d3810007883b81c80d006601c0098028,0x13be138c12f512ac1246120a11f511c3111110ba108b106610100fba0f630f1a0edb0e920e560e0c0dc00d740d1e0cc70cbf0c690bf90bca0b7e0b660b1a0aeb0a9f0a460a0709b0094d08cd08b50883082c07e3077d070c06a9064605fc05b0054c052704c3045203df03b003320281021d01b9017a011400e200bd009800800000))) else (if page < 22 then (0x10007883b81920c70584001e20ee0758334122070ff079031c14009f0476730728017c81c20cf050027c1320910300078021e40e1068033c1620a004f818003de40de06782f813e09d00f74238183900fe06f032013efc08003f81e80ec06e02f742381871c1c80d7032013e5c0ae03881b807c02f015003ab809e02200f804801f5f81e60900085d006d02e81600af055022804401ed8a5d02bf04781e60b005782b411408003f81b80bc03b00f802b8185f81e608003f81e80c805e01f00af8183f81e607ee060fc07981f32403cc15409a01d4700aa02000e80680190007c03cc1c20df06e834019a09803c7c03641ac0c804c4001c20d7068031c141d08e2e12e072836c0dc03001780a7a815c0ac055822bb817c0b0057829811dca0db0677802000f207103701b007c03c01800a4041d041ca0db05881f3941b601ee846730b80394100071016fe83841b60cf048e802c013a099048823b3995502200e5048014006002d0100044009ca0db01667307803941c008003e81c80dc05e02800c003b9ccaa80f007282c013c09c04801b80a0030016008003dca0bc05802b41380900167282b413a0910165a607282b405802100f8012bf05fc0dc05e01f00c005e02000f80380097e02000e507082c015a0a101657e04801b80a003e01780a804000e00600133985c01ca0cf05781f40e406e010807f398394160051aaa0e505d00e8045fc0f007282bc15a0aa04501b805c02caa817104f01b80ae05002780f804001f0026730b803c01ca07d03901b806155009e01f007cf02000bc03e01e00e006002000f805801d5501ca0b105702b40fa06e017007f8419e0b0056828012208b8003fc1ec0e506d833c17c07e01d00bbfc1f20e507082df2400e805c02cb803c010007903881b80a0029ce60e506b015ba083e01ca078e006c8358190098e8471707f83940de02c8003c41dc0e5056fe83941b60cf03874238b83940fe06f,0x161115c71570152715021485141513bf1366130f12b61252120911d71164109610160fe40fb20f730f290eab0e6f0e250db20d760d2d0d0b0c810c420c200bc70b8b0b420ab50a9309f9094508ef08b3085a07cd076706da065a062805e9056c04df0479044703bd034a02f40276023a020801a401720140010400b8007b003f0000) else (if page < 23 then (0x74107f03940fddc0be05d82dc15e09104700bb3995f8aa811007282400a0030016f2827c05b8841740b601ff003741b40cc04e72836819e0cb0457c83d81e80e806c01e3a083d81ca0d803c01ca3009803c812407002000c805800fdacdde0e506782040f3d041ec0e506c00e406fca02d010f903841bc0d7067828013e09d04c82380c001e00c72833805a022e504e024004201fe106f03681b00cf06602701235541ca09e00f7410bf04001fc0e505e01b80bc05b010da707283380d4022b4c0e507082741220600168063941c20cf04e8264122060e503580b73985801ca0e004001f40bc05000fc001fe0f907283841ae078e820e505d81f80f8072e506782840e19ccafc1000728144023a00cf058027412208bed60e506d82b81020710174e817403e01e00ec054013aaa0e505400a0045e20e506782bc1233a05d01ac0b603c01d80a803f6001ca0ce0480042b800bca0ad0550233c41ca0cf0488230021c80ae002f5833417e0ad045f9033c16e0a004ff9037816e0a004f823a000f2078839019e0adbf03f80fe07603881b80bc03eae04001fc0dc069033813c07c030017807ef407c03d81c80d405a01d7583341780b0056822e000ff07c83b81c20de06b8342000f907883b81d60e406782c00e1dacdde10007883ac1b60bc04081ff8e0f107383901760ad8003c41d60c906382c38e0ff07903901760ad048822c075c707903901ae0bb0568247ac19a0bb05682472403d817c0a604b00e4053bc09f04d025811c01ee383c81c80ad04e8244021ac0ce05600b000bc0c1d40e607201fc0de06402380bf401520a0048823810fe60ce064021b4013e09104602234018e0b0050024410e010,0x1357132512c2124f122d11fb11bf1183113a10ee107d10310fe50fc30f1f0ef00eb40e510e1f0d9f0d600cfa0ca40c820c0f0bb80b6c0b3d0af10aa80a4f09f809b9097d091908da08c50896084d082b07ef07b3076a072006bc063205db0592052e04bd044a040003b6034502ee02b20259021001b9017d010a00c1009200560000) else (0x19cc1ca0de056827811407102800a803dca0e105e02740f9ca0ad04f022805601ee505882b413c08a00f5c01e00e504001b8060029e5056827811808a00f72837815a09f00f72833803d9201cb9201ec0be05c025805e029013da608803601700a004b02400a0030014808002200eaa80130024001fa0fa07282b77785f82c00fe07282e010007103701780a003e016dc01e007d03881b80a002d8f027809e03e010007c034016ce611107282bc05a01fce617007282bc0e202dd6207302a555088039415e090016f7038419e0be05782441176981ca0e0010807c0092e08f03941c20da06782600fe06e02d80bc04001f00d8038015bbc1c007f03d01b80bc05c02c00f803f3405a015407803801a80936296982220e005c028013c08804001780a003e01b808003e00e0027410a003f01f00e504000f806e030016ff83b81ca0de06d02f81740b7,0xa4109c10985093c08f3089c0853081707f507dd077706d006ab066e05c70570050c04c00474044f040303ad03610295021501be00e300630000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1500 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3922 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002040000000000020004000040000020000000100000000040040000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3923 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3923 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3923 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3923 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3923 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3923 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3923 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3923 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3923 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3923 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3923 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3923 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3923 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3923 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3923 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3923 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3923 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3923 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3923 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3923 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3923 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3923 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<3923 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 28, refAt (1472+i.val)<3923 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1500) : refAt i<3923 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3923, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1500) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3923, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1500
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230800ec2944003b0527000ec2e9c003b05f7000ec1574003b0441000ec27cc003b0445000ec22ac003b0001000ec2d9c003b09fd000ec2524003b060d000ec2ea4003b03d9000ec254c003b0ac5000ec273c003b057d000ec2be4003b077f000ec1afc003b0713000ec23a4003b07e3000ec1944003b0af3000ec1d14157d000185288000617520001829380006158a000184e780006174e000182fb800060aba000182208000613e6000182228000611560001857c8000614ea0001817b800060002001d82be8007604ae001d845c80076045e001d84f8800760c0e001d830680076006e001d800e803660efe00d9835f803660caa00d9855981f8a006f078302b94007614a2001d829380076158a001d84e7800760002001d82be8007614e6001d8308800760c2a001d85d3800760bee001d82ae800760882001d84f9800761752001d812b800760c0e001d853f80076088a001d82238007614d6001d85c9800760c82001d84538007604ba001d85bf800761502001d839e800761156001d84f8800760c1a001d8284800760a26001d85b78007616ba001d845c800760b26001d818a8007605ee001d81868007613de001d857c8007614ea001d82738007609ca001d82b880076003a003783f1800de15660037842a800de079a00378312800de136a00378089800de0332003780a2800de11e600378098800de13ea003783848288a003b0ba7000ec17dc003b0a7f000ec1574003b0441000ec27cc003b0445000ec111c003b0527000ec29ac003b0b93000ec1904003b0a81000ec29d4003b04e7000ec1394003b0919000ec259c003b0625000ec21141099000185d480006174e000182fb800060aba000182208000613e60001853a8000609ce00018272800060002001d830380076089a001d82b880076006e001d82d980072006f0ba9001bc2e9c006f05f7001bc1574006f0441001bc27cc006f0001001bc181c006f044d001bc0f74006f0bab001bc0364006f0359001bc15c4006f06b9001bc29ac006f0b93001bc29d4006f0523001bc1494006f0445001bc111c006f0527001bc1904006f0851001bc2a7c006f013b001bc2d74006f0919001bc00dc0b4708ab02d1c27c40b4702f702d1c1dc40b4706c102d1c19540b4701a902d1c24340b470b3702d1c1dec0b4702f502d1c2bac1485044d8192811360f06044d83998113604660684800ec0f74003b0bab000ec2d74003b0a75000ec0364003b0359000ec2464003b0ba7000ec17dc003b0af9000ec00dc003b02d9000ec15dc003b0a73000ec0bdc003b055d000ec1104003b09f3000ec1114003b0447000ec149c003b0a6b000ec2e4c003b0641000ec1494003b0523000ec15c4003b0851000ec1ae4003b0a9f000ec04d4003b001d0226c168c089b02db0226c27fc089b07970226c2434156d03dd852880f76174e03dd82fb80f760aba03dd822080f7613e603dd800080f760c0e03dd85d580f7616ba03dd853a80f7601b203dd81ac80f76123203dd857c80f76006e03dd816c80f760aee03dd829380f76088a03dd845580f7613e203dd830680f7614e603dd817b80f76175203dd856280f76139e03dd853580f76172603dd845380f760c8603dd822380f760c8203dd829280f760a4603dd843780f760ec203dd839680f760abe03dd85da80f76169203dd835680f7605f603dd83c180f760f2e03dd81e680f760ade03dd82b880f7613fe03dd836080f76151603dd842880f760b4603dd85b580f76026a0a8e8000c2eac000300d90000c0d64000300370000c0bdc00030ba70000c17dc00030a6b0000c1574000304410000c2b14000309ef0000c27cc000304450000c229c00030a750000c14cc000305310000c031c000300e50000c1afc0003000101eec238407bb086f01eec1d8407bb055f01eec1ce407bb078301eec0b1c07bb057101eec0c4c0d35000185288000617560001806c8000606b20001835f8000614ea000180638000616ba0001848c80006174e000182fb8000615f20001801b8000605b2000182bb8000605ee0001829380006158a000184e780006061a000182ae800060882000184f980006088a00018455800060a6a000182988000609ce000182728000601fe000181ee8000611b20001816d8000603520001800f8000610aa000180008189207bb010701eec03fc07bb0bab01eec036407bb035901eec1afc07bb0a7501eec031c07bb0b5d01eec246407bb0ba701eec17dc07bb0af901eec00dc07bb02d901eec15dc07bb02f501eec07d407bb01f901eec290c07bb03dd0226c1b0c089b070f0226c006c089b044d003b4036614a200d9801b80366175600d9817b80366175200d985d3803660bee00d98535803660aba00d9822080366158a00d984f78036613e600d9822280366114e00d98223803660a4e00d985c9803660c8200d9853a803660a6a00d982988036605be00d983c580366129600d98559803660ad200d980d280366122200d9859a80366154e00d9810380366079a00d98521803660c0e00d982b8803660ec200d98482803660e1200d983a78036601ca00d9855c821ba006f0527001bc2e9c006f05f7001bc1574006f0441001bc27cc006f0445001bc22ac006f0bab001bc27c4006f060d001bc2d74006f02f7001bc2ea4006f0a6b001bc2b14006f09ef001bc229c006f0af9001bc29d4006f05f3001bc02e4006f0bad001bc0b6c006f0bb1001bc2a9c006f0bb3001bc15c4006f07ed001bc0cd4006f0733001bc1cac006f06e7001bc181c006f086f001bc2dfc006f00e5001bc0364006f0161001bc2edc006f07e3001bc2acc006f03cd001bc00dc1063077f041842ede174e0bb782fb82ede0aba0bb7822082ede13e60bb7822282ede088e0bb7829382ede14d60bb785c982ede0c820bb7845382ede16fe0bb7854082ede0c0e0bb7832182ede15f20bb7853a82ede0d7e0bb782e782ede01fe0bb780cc82ede103e0bb783b78264217670bab05d9c2ecc176f0ba705dbc17dc176f0bb105dbc2a9c176d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3785b281942003b0a51000ec149c003b0ba7000ec17dc003b055d000ec1104003b09f3000ec1114003b08ab000ec0004003b0b67000ec27f4003b0949000ec2ea4003b03d9000ec254c003b0ac5000ec273c003b057d000ec0bb4003b001d001bc100c006f0037006cc1b0401b306bd006cc23a401b30b650328400de14a200378176800de0002003785b3800de07b20037800e800de175200378293800de08060037857a800de174e003782fb800de0aba00378220800de13e600378222800de1156003784fe800de129200378306800de12a600378562800de139e003782be800de15f2003783f1800de15ee003781e2800de0e2e00378474800de15e6003785a3800de0e6a003785b9800de15a6) (ReplayFast.packedGroup 2 0x378528800de0a4e003785d3800de0bee003782ae800de0882003784f9800de088a00378455800de0002003785b3800de13fa003784a4800de0c1a003785d4800de07b2003784a9800de158a003784e7800de0afa00378176800de15f200378201800de046a003783f1800de0d820037835e800de11d2))))
def a0 : List (Nat × Nat) := [(0,0x39415a01e), (14,0xee072834004201e), (27,0xe5068818004201e), (550,0xf1072838419e0ad)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c380e18071e11c201c782bc8071e10de01c7819a80b1a03870a5100e1c29d403870ba700e1c17dc03870a6b00e1c15740387044100e1c2b14038709ef00e1c27cc0387011100e1c181c038700e500e1c29fc03870ba900e1c2d2c0387057100e1c0004038703d900e1c1e7c0387044500e1c111c0387052500e1c148c0387052700e1c2e4c0387064100e1c2d4c0387063d00e1c2d740387001d00e1c229c03870af900e1c03fc0387010700e1c06640387010300e1c0434038701b700e1c252c038707e100e1c2cfc0387085300e1c0b6c03870a4300e1c1b9c0387068700e1c206c16fd01b78293806de174e01b782fb806de0aba01b78220806de13e601b78222806de115601b784f8806de0c1a01b78000806de07b201b785ae806de06b201b7836f82dea022305710088c0004022303d90088c2ea402230a750088c149c022307330088c1fdc0223068b0088c214c0223093501ac4036614a200d985d3803660bee00d982ae80366088200d984f980366088a00d98223803660a4a00d98291803660a4e00d9853580366172600d9832080366000200d980018036607b200d985a9803660c7a00d982738036609ca00d9856280366139e00d9818680366115600d9842a803660c4a00d984d980366079a00d984f8803660c1a00d985ae8036614e600d9800e80366175200d984f78036615f200d9853a803660db600d982d980366022200d9801b80366158600d9809a80366028a00d983dd8036616f600d984da80366129600d9830380366145e00d9811a8036616be00d9818780366048600d9832f80366078600d9816b80366001200d980db803660f1a09fe801bc2e9c006f05f7001bc1574006f0441001bc27cc006f0445001bc229c006f0335001bc1d44006f074d001bc1d3c006f0b7f001bc2a2c006f0b4f03034000e1752000382938000e006e000385798000a006f0a51001bc149c006f0ba7001bc17dc006f055d001bc1104006f09f3001bc1114006f08ab001bc0004006f0b79001bc2424006f05fb001bc2ea4006f0a6b001bc2b14006f09ef001bc229c006f0447001bc2e4c006f0641001bc263c006f0af9001bc29d4006f0319001bc14c4006f0525001bc148c006f0305001bc1d24006f06e9001bc1d2c006f06ff001bc28fc006f0a07001bc1024006f03f1001bc0fcc006f0851001bc1694006f0709001bc1d44006f08f3001bc06440ad5000385288000e09ce000382728000e174e000382fb8000e0a4e000385628000e139e000381868000e0aba000382208000e13e6000382228000e11560003842a8000e0c4a000380008000e16f2000381e78000e13fa000384a48000e0c1a000382fd8000e0c2a000385d48000e12a60003800e8000e14d6000385c98000e114e000383218000e15f200038001800de0ae20037806c800de08060037837b800de14d200378597800de12a20037801b8070e0a1e01c3828c8070e07e201c385bb8070e07e601c380518070e16be01c384878070e16d201c383ce8070e0fc601c3835c81b9201b30a51006cc29d401b30523006cc149401b30ba7006cc17dc01b3055d006cc110401b309f3006cc111401b30447006cc149c01b30a6b006cc2e4c01b30641006cc139c01b304e5006cc2b1401b309cf006cc0c3401b308ab006cc215401b30625006cc000c01b30571006cc214401b305b3006cc000401b30b79006cc0f3c01b309fd006cc252401b3060d006cc242401b3001d006cc27bc01b30af9006cc039401b300db006cc1a6c01b30101006cc00dc01b30757006cc1f8c01b3091904b3400de14a200378293800de174e003782fb800de0aba00378220800de13e600378222800de115600378000800de16f200378484800de1752003784a9800de003a00378562800de139e00378453800de14d6003785c9800de15f200378597800de03ca003781f8800de05c600378287800de0a32003780e3800de0386003785b4800de16de003782fa800de16da03c48001c2944000705270001c2e9c000705f70001c1574000704410001c27cc000704450001c22ac000700010001c2de4000709090001c27f400070ba90001c254c00070a6b0001c2b14000709ef0001c273c00070b930001c229c000706430001c2be400070a750001c0c94000709550001c2d2c000706070001c2cbc000701e50001c29fc000700e50001c0fc4000702e30001c143c000705190001c071c000701c30001c2dbc000705f50001c0f1400070b6b0001c000c1195001d8528800760002001d85d4800760a4e001d856280076139e001d85d3800760bee001d82ae800760882001d84f980076088a001d845580076114e001d8535800761726001d82988007616ce001d81ec8007613fa001d82be80076003a00378192800de147e00378579800de12aa003781e7800de0efe0606800ec2944003b0ba9000ec0004003b0b67000ec0f64003b0953000ec149c003b0ac5000ec273c003b057d000ec0bb4003b0ba7000ec17dc003b055d000ec1104003b09f3000ec1114003b0447000ec29ac003b0b93000ec1904003b0a75000ec1494003b0523000ec139c003b0571000ec2144003b00d9000ec100c003b0037000ec0074053f029f01eec2bcc07bb01e501eec143c07bb0a1d02c340a7e14ea029f829180a7e0a4a029f85d380a7e0bee029f82ae80a7e0882029f84f980a7e088a029f822380a7e0a4e029f853580a7e1726029f832080a7e0ae2029f842880a7e0e92029f837480a7a01b30a51006cc2d9c01b30001006cc0bb401b30527006cc2b1401b309cf006cc2ea401b303d9006cc254401b303f3006cc2cbc01b303f1006cc15f401b30ba7006cc17dc01b3055d006cc110401b309f3006cc111401b308ab006cc242401b309fd006cc17ec01b3077d006cc1dc401b30a6b006cc27bc01b308a7006cc2e4c01b3098f006cc2be401b30a75006cc0c6401b300e5006cc1dfc01b308e9006cc2bcc01b30735006cc1d0c01b30749006cc1ba401b30b5b006cc281c01b30191006cc16940ad5) (ReplayFast.packedGroup 3 0x8e1006dc21bc01b700e5006dc0c5c01b70447006dc149401b70523006dc149c01b70b93006dc190401b70001006dc0f6401b70b53006dc18f401b70b5d006dc29cc01b70ba9006dc2be401b70533006dc14c401b70571006dc1cac01b7068b006dc214c01b7080f006dc0b1c01b702fb006dc1e1401b70359006dc06dc01b70a43006dc0c4c01b709ff006dc246401b705cf006dc01e401b7012b006dc1dcc0b4d00d9800180366003a00d985d480366174e00d982fb8036614d600d982ae80366088200d985628036613de00d984f980366088a00d984538036614ea00d98299803660a6200d9827380366079a00d9806c8036e14da00db80888036e0c0e00db85ba8036e14fe00db80728036e01b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb82228036e114e00db82998036e0a6200db82738036e09ca00db84708036e10de00db83b18036e01b6011183ef8044614de011184268044606260111831280446058e01118067804460f1e0a8a806dc2e9c01b705f7006dc157401b70441006dc27cc01b70445006dc229c01b70a6b006dc2b1401b709ef006dc007401b70a75006dc29fc01b7) (ReplayFast.packedGroup 1 0xdb853a8036e174e00db82fb8036e14d600db82ae8036e088200db85628036e13de00db80728036e14fe00db806c8036e000600db800e8036e13e6))))
def a1 : List (Nat × Nat) := [(1,0x72837813e01e), (14,0x39404201e), (27,0x72835c102071), (108,0x72837813801e), (109,0x16007283780c201e), (219,0x2200e504f02400a001e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd7853a8035e0a4e00d785d38035e0bee00d782ae8035e088200d784f98035e088a00d784558035e131e00d785748035e0a0600d785468035e113600d7855d8035e15f200d782e28035e120e00d7846182a92003b0ba7000ec17dc003b0a7f000ec0c5c003b055d000ec1104003b09f3000ec1114003b0447000ec1494003b0523000ec149c003b0a6b000ec2e4c003b0641000ec2aec003b0b53000ec18f4003b0001000ec140c003b0a8d000ec226c003b0b67000ec2b2c003b08a7000ec2a04003b073f000ec224c003b014d000ec2b0c003b07a3000ec2a0c003b0199000ec2d4410dd000385288000e0002000385d38000e0bee000382ae8000e0882000384f98000e088a000384538000e088e000382938000e14d6000385c98000e0c820003853a8000e0a4a000382918000e09ce000382728000e062a0003800e8000e0ada000384f38000e000600d783038035e16fe00d782d98035e10a200d783a78035e0d5600d7839f8035e01ae00db82818036e157600db85468036e11260ac2806bc294401af0001006bc2e9c01af05f7006bc157401af0441006bc27cc01af0445006bc229c01af0527006bc007401af09e7006bc2dfc01af073f006bc15b401af0607006bc1aac01af0003006bc1d3c01af0a75006bc139c01af04e5006bc16cc01af0315006bc111c01af0a6b006bc2e4c01af0641006bc149401af0523006bc273c01af09ef006bc142401af0513006bc2dbc01af00d7006dc05ac01b704a3006dc18f401b7069b006dc0664103900d785288035e0a4e00d784e78035e0a1200d785d38035e0bee00d785358035e0aba00d782208035e172600d784f98035e088a00d784538035e0a2600d785b78035e13de00d780008035e003a00d782b68035e0c0e00d783558035e000600d783a78035e14ea00d782918035e0a4a00d782238035e0c8200d784288035e09ce00d782728035e0b6600d784f38035e16fe00d7818a8035e131200d784cd8035e033200d7806b8036e01f600db806781892003b0a51000ec149c003b05f1000ec2b2c003b0339000ec1444139d000382b88000e14ea000382988000e0a5e0003845c8000e045e0003833e8000e0e7202a48000c294400030ba70000c17dc0003055d0000c1104000309f30000c1114000308a70000c111c000305270000c29ac00030b930000c190400030a750000c14c40003052f0000c1494000305230000c2b14000309cf0000c27bc00030ba90000c00040007001d0001c000c01b70315006dc15f401b7025d006dc095c01b70509006dc144c01b708b9006dc08bc01b703d9006dc044401b70b7f006dc181c01b70b6f006dc2d4c01b70a81006dc1cf401b7063d006dc052401b700d9006dc2b0c01b70571006dc19f401b707390152403660e7a00d980cd80366028a00d9857780366094605788001c29440007001d0001c000400070ba90001c149c00070ac50001c273c00070ba70001c17dc0007055d0001c1104000709f30001c1114000708ab0001c229c00070003006cc27c401b303d9006cc036401b700db0072c181c01cb01b70072c295c01cb0b570072c03940387014100e1c071c038706db00e1c070c03cb06af00f2c1cd403cb030500f2c1d0c03cb056f00f2c2ed403cb0a8b00f2c1b8c03cb071903724071e0ae201c783998214a03870ba900e1c00040387000300e1c0f64038700d900e1c2e9c038705f700e1c15740387044100e1c27cc038700db00e1c181c038701b700e1c03940387019b00e1c295c0387044500e1c111c0387052500e1c148c0387052700e1c29ac03870b9300e1c190403870b5300e1c18f403870ac500e1c27bc038708a700e1c29d40387085100e1c070c038f073700e3c1bac038f073100e3c2ed4038f0b7f00e3c2a2c038f00f100e3c0524038f016105774070e14a201c385d48070e000201c380018070e07b201c3806c8070e174e01c382fb8070e0aba01c382208070e13e601c3806d8070e0c0e01c380db8070e01ca01c380c28070e02ba01c382938070e088a01c384558070e13e201c385ab8070e14ae01c382238070e0a4a01c382918070e14d601c385c98070e0c8201c385a98070e0c7a01c385628070e139e01c384538070e0f6e01c3851d8070e061e01c382868070e048201c381898070e04a601c385458070e10de01c380878070e0e3201c383718070e023a01c380a88070e02e601c380a48070e065e01c3852d82dfa036f0a5100dbc000c036f011100dbc0004036f03d900dbc149c036f0ac500dbc273c036f0ba700dbc17dc036f0a6b00dbc1574036f044100dbc2e4c036f064100dbc06dc0387013500e1c070c038f003705614070e000601c380888070e036e01c3803c8070e16ba01c3853a8070e06b201c3848c8070e000201c381ec8070e0dbe01c3806c8070e174e01c382fb8070e0aba01c382208070e13e601c3806d8070e0c0e01c3837c8070e088a01c382238070e0a4a01c382918070e0a4e01c385358070e172601c383208070e16a601c3831e8070e175201c384538070e15f201c382988070e0ae201c384f58070e0e6601c3840c8070e0fee01c385218070e0fa20b7e8088c149c02230ba70088c17dc0223055d0088c1104022309f30088c1114022308ab0088c27c40223060d0088c2ea402230a750088c139c022304e50088c2a9c022305b30088c1ce4022308530088c2d2406b100e5829380396174e00e582fb8039614d600e582ae80396088200e585c9803960c8200e584f98039614ae00e58561803960ae200e583998214a01b700d9006dc2e9c01b705f7006dc157401b70441006dc27cc01b70445006dc111c01b70525006dc148c01b70527006dc29ac01b70b93006dc190401b70001006dc000c01b703d9006dc2d4c01b7063d006dc2d7401b70ba9006dc229c01b70af9006dc29d401b70a7f006dc036c01cb00ff0072c041c01cb01450072c06dc01cb0a570072c2b0c01cb05710072c214c01cb0b3f0072c1b9c01cb0a430072c2dfc01cb06e10072c16940fa1) (ReplayFast.packedGroup 3 0xd782ae8035e088200d784f98035e088a00d784538035e003a00d785bf8035e14fe00d7818b8035e088e00d782928035e0a4600d782938035e14d600d785c98035e0c8200d7855d8035e16a600d7831e8035e000200d782818035e151a00d7844d8035e16ce00d785658035e000600d784558035e131e00d7853a8035e0ae200d785418035e122a00d783738035e117e00d784378035e15d200d783458035e10a600d785a88035e05f600d780828035e01fe00d780838035e021a00d7806d8035e11ae00d780958035e01ae0a64806dc294401b70b67006dc149c01b70ba7006dc17dc01b7055d006dc110401b709f3006dc111401b708ab006dc2be401b70907006dc2af406c500d785288035e0002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa7f000ec0c5c003b0001000ec140c003b0a8d000ec226c003b0abb000ec2d9c003b055d000ec1104003b09f3000ec1114003b08a7000ec149c003b0a6b000ec2e4c003b0641000ec29d4003b0533000ec14c4003b001d006bc2dfc01af00d70072c2b0c01cb01450072c20fc01cb0b510072c0c4c01cb086f0072c0aec0fb100d785d38035e0bee) (ReplayFast.packedGroup 0 0x3b0ba7000ec17dc003b))))
def a2 : List (Nat × Nat) := [(0,0x1ca01e), (1,0x1ca0df), (14,0x72836c100061), (108,0x17103f81d80dc06102f016c0a0020), (109,0x88039415c09002800c005c02d), (227,0xe5070833c122070)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb80c3803ee031200fb8254803ee02d600fb8252803ee009a00fb831e803ee018200fb8260802fa01cb0a750072c148c01cb05250072c2e9c01cb05f70072c157401cb04410072c27cc01cb04450072c111c01cb05270072c29ac01cb0b930072c190401cb08510072c139c01cb04e50072c16cc01cb00010072c007401cb09ef0072c03cc01cb02eb0072c2be401cb018f0072c065c01cb004d0072c012c01cb089d0072c00ec01cb045302bb4035e14a200d780008035e174e00d782fb8035e0aba00d782208035e13e600d782228035e114e00d785bf8035e0e7e00d7853a8035e0a4e00d784558035e131e00d785748035e003a00d784e78035e006e00d782918035e0a4a00d782238035e14d600d785c98035e0c8200d784288035e09ce00d782728035e0b6600d781928035e13de00d780798035e0e1200d7806b80396026200e5809980396164e00e5831e80396136e00e5808c8189201af0a51006bc1c2401af0001006bc2e9c01af05f7006bc157401af0441006bc27cc01af0445006bc229c01af0b7f006bc1cfc01af0a75006bc149c01af08ab006bc263c01af0ae9006bc007401af09cf006bc00dc01af0523006bc149401af0447006bc29ac01af0b93006bc190401af0851006bc27bc01af00f3006bc04ec01af019b006bc01d401af0073006bc209401af0187006bc131c01af04c3031e401be14a2006f85d3801be0bee006f82ae801be0882006f84f9801be088a006f8453801be16fe006f8293801be003a006f84e7801be006e006f853a801be0a46006f8292801be088e006f8535801be1726006f8320801be10a2006f8000801be13de006f8079801be16ce006f842582b0a003b0001000ec2e9c003b05f7000ec1574003b0441000ec27cc003b0445000ec229c003b0447000ec149c003b0a6b000ec2e4c003b0641000ec29d4003b0525000ec148c003b0503000ec2aec003b0a8d000ec2d4c003b089b000ec18f4003b00d7000ec2144003b006f000ec0394003b070b000ec007401f70b7f007dc053401f70751007dc061c01f7019b0561400760002001d80378007601ca001d83858007614ea001d829380076174e001d82fb800760aba001d82208007613e6001d8222800761156001d84c78007615d2001d855d8007601ae001d836d800760a46001d829280076088e001d8535800761726001d83208007610a2001d82738007609ca001d82d980076064a001d800e803ee0c0e00fb85a9803ee0c7a00fb8281803ee151a00fb844d803ee16ce00fb8175803ee114e00fb857c803ee0a6a00fb8299803ee0a6200fb8297803ee0fea00fb8437803ee0dc600fb85cd803ee023a00fb8362803ee026e00fb80a0803ee027600fb8550803ee0b7e00fb846b803ee0dca00fb8461803ee15a200fb8498803ee154a00fb817a803ee05ce00fb817f803ee168200fb8178803ee058200fb8376803ee12e200fb83b4807c200df0abb0037c035c00df06db0037c29d400df05230037c149400df0ba70037c17dc00df055d0037c110400df09f30037c111400df04470037c149c00df0a6b0037c2e4c00df06410037c214400df04e70037c139400df05b30037c007400df06070037c2d9c00df05030037c2a3400df0acb0037c000c00df00010037c0bac00df0af90037c2e5c00df0b950037c01bc01f70b91007dc2a8401f70abd007dc0c1401f7073f007dc1dd401f70365007dc0da401f702c1007dc1bac01f7029902d4401be14a2006f855d801be01ae006f85d3801be0bee006f85ca801be0272006f80cd801be1596006f84a3801be0db6006f82ae801be0882006f84f9801be003a006f8303801be05ee006f8222801be114e006f8560801be0ef2006f8437801be1222006f8371801be023a006f8362801be05b6006f8037803ee05ea00fb807d8043e0de2010f814c81e9201f70a75007dc148c01f70525007dc2e9c01f705f7007dc157401f70441007dc27cc01f70445007dc111c01f70527007dc29ac01f70b93007dc190401f700d7007dc214401f70abb007dc2d4c01f7063d007dc000401f70503007dc2a3401f7089b007dc229c01f70b7f007dc1cfc01f7014d00c34039614a200e5855d8039601ae00e5836d8039614ea00e58291803960a4a00e585d3803960bee00e582ae80396088200e584f980396088a00e58223803960a4e00e5853580396172600e583208039610a200e582738039609ca00e582d980396003a00e583038039616a600e5831e8039616ce00e5828180396151a00e5856580396000600e580008039605d600e58453803960c8600e584558039615f200e585a280396120e00e5856180396026a00e580ae80396154200e5806d80396060a00e583b6803960e7e00e583ba803960e3600e585bf80396081a00e5837580396152600e583db80396152a00e5854580396061e00e5819580396021e0150806bc2e9c01af05f7006bc157401af0441006bc27cc01af001d006bc181c01af0abb006bc0bdc01af0acb006bc000c01af0527006bc111401af08ab006bc2be401af0a75006bc15c401af0b4b006bc071c01af0733006bc08cc01af068b006bc09ac01af07f7006bc203c01af02fb006bc092401af00d70072c281c01cb094f01e94035e14a200d780008035e174e00d782fb8035e0a0600d785468035e113600d782ae8035e088200d784f98035e088a00d784538035e159600d7800e8035e0c0e00d782b88035e0e6600d783fb8035e16fe00d785418035e10de00d783658035e088e00d782928035e0a4600d782938035e14d600d785c98035e0c8200d7855d8035e16a600d7831e8035e029a00d781198035e0cfa00d781918035e0e7e00d780c38035e032200d7853a8035e0d1600d783c28035e05f600d7857c8035e115600d785018035e0c1e00d784c78035e038e00d784158035e0fa200d7856882d02003b0acb000ec2e9c003b05f7000ec1574003b0441000ec27cc003b0445000ec229c003b0a75000ec007401af0335006bc1b1c01af074f006bc2b1c0d15) (ReplayFast.packedGroup 3 0x325007dc03cc01f702eb007dc229c01f70af9007dc0fb401f70ab1007dc013401f700c1007dc041401f70137007dc02fc01f7069b007dc181c01f706eb007dc2e7c01f7086f007dc059401f7063d007dc12ec01f709b3007dc15640c4900d785288035e000200d7853a8035e0a4e00d785d38035e0bee00d782ae8035e088200d784f98035e088a00d784558035e131e00d785748035e003a00d784e78035e006e00d782918035e0a4a00d782238035e14d600d785c98035e0c8200d784288035e09ce00d782728035e0b6600d784f78035e01e600d781758035e114e00d7857c8035e16fe00d7839f8035e00de00d7806b803ee07da00fb8483803ee140e00fb8308803ee129200fb8558803ee01ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa6b007dc157401f70441007dc007401f709ef007dc129401f704a3007dc12a401f7032f007dc149c01f709f3007dc111401f708ab007dc281c01f70611007dc252401f700d7007dc000401f70a75007dc263c01f70ae9007dc273c01f70037007dc148c01f70525007dc111c01f70b93007dc190401f70851007dc139c01f704e5007dc16cc01f7) (ReplayFast.packedGroup 0 0x7dc294401f70ba7007dc17dc01f7))))
def a3 : List (Nat × Nat) := [(14,0x1ca0db), (55,0xfe07281c405a00e), (107,0x7f039415c071), (114,0x15502fe0e503880f804000e), (125,0x39415c07b03880f805c02c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ce8087c2944021f05270087c0074021f09cf0087c000c021f0ba70087c17dc021f055d0087c1104021f09f30087c1114021f08ab0087c280c021f07b70087c090c021f03c50087c2acc0cb100fb8528803ee000200fb83c0803ee0d7600fb8293803ee174e00fb82fb803ee0aba00fb8220803ee13e600fb8222803ee115600fb8501803ee0c1e00fb84c7803ee121200fb8325803ee120600fb85598195a015f0a510057c0004015f0a750057c149c015f0ba70057c17dc015f055d0057c1104015f09f30057c1114015f08ab0057c263c015f0ae90057c00d4015f070b0057c1c24015f05230057c1494015f04470057c29ac015f0b930057c1904015f08510057c04ec015f00730057c050c015f01350057c04dc015f004b0057c139c015f04e50057c16cc015f001d0057c27bc015f00f30057c273c015f030d0057c0bac015f0a030057c183c015f0af90057c235c015f0a650057c1f3c015f06a70057c2274015f003b0057c129c015f04510057c2424015f064b0057c167c015f00bd0057c1994015f06570057c02bc01f70473007dc2acc01f705a1042d4012e14a2004b80008012e006a004b83858012e0e12004b853a8012e0a4e004b85d38012e0bee004b82ae8012e0882004b84f98012e088a004b84558012e131e004b85748012e003a004b84e78012e006e004b82918012e0a4a004b82238012e14d6004b85c98012e0c82004b84288012e09ce004b82728012e0b66004b84f78012e01e6004b85a98012e16ce004b85618012e0c7a004b809b8012e0276004b80a18012e0b3e089c801ac2944006b00d7001ac0ccc006b0527001ac0074006b09cf001ac00dc006b0a75001ac148c006b0525001ac2e9c006b05f7001ac1574006b0441001ac27cc006b0445001ac111c006b0a6b001ac2e4c006b0641001ac2144006b04e7001ac1394006b05b3001ac0c94006b0001001ac27bc006b00f3001ac000c006b08ab001ac229c006b0af9001ac241c006b082f001ac17c4006b004b001ac0c14006b076b001ac1dbc006b0775001ac1c6c006b040f001ac1034006b0b4d001ac260c006b02b1001ac2a7c006b0135001ac0514006b0185001ac2d44006b06eb001ac0b44006b032f001ac00d401f7011d007dc036c01f70173007dc0c4c147500358528800d6174e003582fb800d60aba00358220800d613e600358222800d6114e00358535800d61726003585a6800d60a4e00358455800d6120e00358000800d614ea003584c7800d615d20035800e800d613de0035857c800d60a6a00358298800d607da0035801a803ee021e00fb83b2803ee153200fb82f9803ee041600fb8103803ee017200fb817a803ee05b6065c8025c2944009705270025c2e9c009705f70025c1574009704410025c27cc009704450025c22ac00970a070025c1844009709490025c241c009700010025c29d40097098f0025c2ba400970a6b0025c0074009709ef0025c03cc009702eb0025c2be4009705350025c14c4009700fb0025c012c022303ed0088c2ac4022300350088c0134022301190088c0444027305f3009cc02e402730865009cc04e40293020b00a4c081c029302f500a4c0b6c0cb5013985d3804e60bee01398535804e60aba01398220804e6003a013984f7804e613e601398222804e6114e01398383804e60ec2013981e9804e601be086e8088c2944022301190088c000402230a750088c149c02230ba70088c17dc0223055d0088c1104022309f30088c1114022308ab0088c263c02230ae90088c241c0223004b0088c0fb4022308a70088c04440273055f009cc1d8410dd0119852880466174e011982fb8046615f201198000804660a4e011982ae804660882011984f980466088a0119845580466140e011983088046612920119853a80466131e0119857480466120e011980258046607da011985588046614d60119800e8046613de011980798046605d60119801a80466009a0119809b80466139e0119801b804660a460119829280466088e011985c9804660c820119842880466064a0119817d804660f2e011985d780f9a02230a510088c2e9c022305f70088c2be4022300010088c149c0223055d0088c1104022309f30088c1114022308ab0088c281c022306110088c252402230a750088c263c02230ae90088c241c0223004b0088c0fb402230ab10088c29ac0223001d0088c27bc022300f30088c0bac022300350088c0134022301370088c0414022309cf0088c20bc022305f10088c035c022300370088c148c022305250088c111c02230b930088c1904022308510088c139c022304e50088c16cc022303250088c2a7c02230b510088c2a64022306b90088c1bac02230aad0088c2a5c06c5010f85288043e07da010f85038043e0a4e010f85d38043e0bee010f82ae8043e0882010f84f98043e088a010f84558043e120e010f80008043e114e010f85358043e1726010f83b28043e169a010f854c81582006b0a51001ac0fb4006b0527001ac2e9c006b05f7001ac1574006b0441001ac27cc006b0445001ac22ac006b0907001ac29ac006b001d001ac27bc006b0001001ac2be4006b0535001ac14c4006b003b001ac00d4021f003d0087c17cc021f03d30087c103c021f01f90087c06a411b1004b85288012e0a4e004b800e8012e139e004b801b8012e14ea004b82918012e0a4a004b85d38012e0bee004b82ae8012e0882004b84f98012e088a004b82238012e14d6004b85c98012e0c82004b84288012e09ce004b82728012e0b66004b80008012e13de004b80798012e05d6004b857c8012e16ce004b85618012e026e004b80a18012e009a004b80258043e113a010f801d8043e08a60576807dc294401f70001007dc29d401f70527007dc2e9c01f705f7007dc157401f70441007dc27cc01f70445007dc22ac01f7098f007dc2ba401f7001d007dc273c01f70037007dc29ac01f709ef007dc03cc01f702eb007dc2e4c01f70641007dc12a401f700fb0087c2d9c021f0ac30087c04dc0099) (ReplayFast.packedGroup 3 0x6070088c20bc022305f10088c043c0223035f0088c2d840223076105da402be14a200af8025802be000200af801a802be0e1600af8384802be01ae00af853a802be0a4e00af85d3802be0bee00af82ae802be088200af84f9802be088a00af8455802be131e00af8574802be0a4600af8292802be088e00af8535802be172600af8320802be10a200af800e802be139e00af8001802be15f200af829a802be0a6200af809d802be00ea00af817a802be015e01118176804460d7601118355804460e2a011183c0804460c0e011183758044601f601118417804460be2011180878044606be011185b08044606ae011183cc8044611b2011180d48044604860111849c8044604da011180e28044603be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11184f78044601e6011182938044613e6011182228044611560111857c80446020a01118083804460f9e0111843082a9201f70a51007dc2e9c01f705f7007dc157401f70441007dc27cc01f70445007dc229c01f7086f007dc149c01f7001d007dc273c01f70001007dc2be401f70a75007dc1aec01f706ab007dc1c5401f70781007dc03ec0223) (ReplayFast.packedGroup 0 0x11180008044614ea011185d3804460bee01118535804460aba0111822080446003a))))
def a4 : List (Nat × Nat) := [(26,0x7282b80e202e), (37,0x7282b80e202d), (87,0xb8839415c071), (125,0x10007281f0058021), (135,0x8003941c20cf04880b0038018), (136,0xb0839417406e01800bc04000e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfb8501803ee0c1e00fb84c7803ee15f200fb8299803ee0a6200fb85bf803ee126e00fb82c4803ee0fb200fb8396803ee062600fb8303803ee16ea00fb834d803ee156600fb84158212200970a510025c00d40097077b0025c0be4009708af0025c149c0097001d0025c273c009700370025c29d4009705230025c149400970ba70025c17dc0097055d0025c1104009709f30025c1114009704470025c29ac00970b930025c1904009708510025c139c009704e50025c16cc009703250025c0004009709ef0025c03cc009700030025c22ac00970a030025c183c009708a70025c263c00970af90025c14d4009705310025c012c01f7082b007dc03ec0223086f0088c1d840223055f0088c081c02230ab50088c24e4022302db0088c2ed4022308eb0088c21f4022309010088c08f4022305f10088c2dcc0223021f0088c08c4022302990088c2dfc022308bb0088c21a406c900fb8528803ee006a00fb8293803ee003a00fb84e7803ee006e00fb853a803ee0a4600fb8292803ee174e00fb82fb803ee0aba00fb8220803ee13e600fb8222803ee088e00fb8535803ee172600fb8320803ee10a200fb8273803ee09ca00fb82d9803ee064a00fb8000803ee13de00fb8079803ee000600fb8453803ee066200fb854f803ee134a00fb80cd803ee028a00fb85a8803ee01ae00fb85bf803ee0de200fb8375803ee14b600fb82d4803ee0a2a00fb814c803ee067205f0806bc294401af0527006bc007401af09cf006bc00dc01af0a75006bc148c01af0525006bc2e9c01af05f7006bc157401af0441006bc27cc01af0445006bc111c01af0a6b006bc2e4c01af0641006bc214401af09ef006bc000401af016104c44012e14a2004b82938012e003a004b84e78012e006e004b853a8012e0a46004b82928012e174e004b82fb8012e0aba004b82208012e13e6004b82228012e088e004b85358012e1726004b83208012e10a2004b82738012e09ca004b82d98012e0002004b84f78012e01e6004b81868012e1156004b84538012e1566004b842a8012e0c4a004b84398012e009600d780cd8035e028a00d7806b803ee066200fb85a8803ee13a600fb851d803ee0dd600fb85bf803ee02c20988806bc294401af0527006bc007401af09cf006bc00d401af077b006bc15a401af0939006bc2e9c01af05f7006bc139c01af04e5006bc0c3401af055d006bc110401af09f3006bc111401af08ab006bc215401af0625006bc21cc01af021f006bc2dcc01af02f9006bc22bc01af0037006bc29d401af0523006bc149401af0447006bc29ac01af0b93006bc190401af0851006bc16cc01af0001006bc27bc01af00f3006bc229c01af0533006bc14c401af086f006bc1d8401af00af006bc2dfc01af0937006bc266401af0589006bc1cb40c0d00af8528802be174e00af82fb802be0aba00af8220802be13e600af8222802be114e00af8437802be0a4e00af800e802be139e00af8273802be09ca00af8186802be115600af842a802be0c4a00af8439802be0ace00af8001802be0a6600af8298802be053200af8377802be046200af8163802be046a0b748025c2944009704e70025c139400970ba70025c17dc009705270025c0074009709cf0025c0c340097055d0025c1104009709f30025c1114009708ab0025c2154009706250025c00d4009702f90025c22bc009700370025c29d4009705230025c1494009704470025c29ac00970b930025c1904009708510025c16cc009703250025c229c009705330025c14c400970a9f0025c04c40097086f0025c044c009707610025c2a2c0097078f0025c2e7c009702c70025c24dc00970b4f05ba400d614ea00358291800d60a4a003585d3800d60bee003582ae800d60882003584f9800d6088a00358223800d60a4e00358535800d6172600358320800d610a200358192800d6114e0035829a800d60a620035806b800d606660035801a8012e0e12004b8025802be015e00fb854f803ee10de00fb85a6803ee022200fb807d804660f16011983b0804660416011982af829da01f70a51007dc012c01f70a75007dc148c01f70525007dc2e9c01f705f7007dc157401f70441007dc27cc01f70445007dc111c01f70527007dc29ac01f70b93007dc190401f70851007dc00d401f70709007dc0c9401f700af007dc2a7c01f700d7007dc229c01f7086f007dc1bbc01f700fb008cc0ccc02330b4d008cc0074023309cf008cc00dc023304e7008cc1394023305b3008cc04c402330001008cc1c2c023308ab008cc263c02330ae9008cc27bc023300f3008cc17ec023303f3008cc21840233007d008cc01cc0233099f008cc12f40c79011185288044600960111853a804460a460111829280446174e011182fb804460aba011182208044613e60111822280446088e011182938044614d6011185c9804460c820111842880446006a0111838480446064a0111805780446153e0111806b80446114e01118437804460dde0111807d804460666011185a680446003a011184e780446006e011182738044609ca011182d980446026601118000804461156011184c78044615d2011184f78044601e60111857c804460222011984848046606be011981f9804660d3e011984308046608fe01198029804660c4a0119844c8006a02230a510088c29d4022305230088c149402230ba70088c17dc0223055d0088c1104022309f30088c1114022304470088c149c02230a6b0088c2e4c022306410088c2144022300010088c22ac0223098f0088c2ba4022300350088c1c24022300d70088c0ccc022308a70088c0c94022300af0088c2a7c02230b4d0088c012c0223086f0088c1bbc022300fb0088c04440233001d008cc273c02330037008cc2ebc023304e7008cc1394023305b3008cc04c4023309ef008cc03cc0233030d008cc14cc02330531008cc1d84023302c7008cc0c4c0233069b008cc181c02330bb5008cc215402330ab5008cc1894023306ad008cc1e5c02330113008cc15bc07d5) (ReplayFast.packedGroup 3 0x6b90057c1b3c015f00350057c1dec015f05270057c0074015f09cf0057c2e9c015f05f70057c1574015f04410057c27cc015f04450057c229c015f086f0057c1d84015f055f0057c24e4015f08eb0057c21f4015f05f10057c2dcc015f021f0057c03ec015f06f10057c0a64015f0acd0057c07a4015f035d0057c2acc015d00fb8528803ee174e00fb82fb803ee0aba00fb8220803ee13e600fb8222803ee114e00fb8437803ee0ec200fb8025803ee0efa00fb801a803ee05f200fb8457803ee0a4e00fb800e803ee139e00fb801b803ee14ea00fb8291803ee0a4a00fb8223803ee14d600fb85c9803ee0c8200fb8428803ee09ce00fb8272803ee0b6600fb8000803ee13de00fb8079803ee1156))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfb8000803ee14d600fb82ae803ee088200fb84f7803ee01e600fb8186803ee000600fb84f9803ee088a00fb8455803ee0ace00fb8559803ee0ad200fb842a803ee127200fb8312803ee10e600fb814c803ee059e00fb8566803ee041a00fb8375803ee03d200fb817a803ee16a200fb81f4803ee021200fb80b482582015f0a510057c012c015f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfb8292803ee015e00fb8198803ee134a00fb8025803ee0d9e00fb83b7803ee0ef600fb84e7803ee006e00fb853a803ee09ce00fb8272803ee174e00fb82fb803ee0b66) (ReplayFast.packedGroup 0 0xfb8528803ee006a00fb8378803ee066600fb800e803ee0a4e00fb817c803ee115e))))))
def a5 : List (Nat × Nat) := [(26,0x39415c071), (37,0xe505681c406002c), (87,0xe505681f00e202c), (107,0x17e07281fc0fa071), (125,0x1fe0e505682440e202c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7d05c04023e14a2008f80828023e013a008f80488023e006a008f80578023e0de2008f82938023e174e008f82fb8023e0aba008f82208023e13e6008f82228023e1156008f800e8023e139e008f857c8023e131e008f80258023e144e008f814c8023e01ae008f83d28023e05ea008f807d8023e0ef2008f84fe8023e1292008f83068023e14ea008f82738023e09ca008f82d98023e0002008f85358023e13de008f80798023e0e36008f80478043e0f12010f853c8043e1272010f80ff8043e171e010f81f98043e0c0e010f801e8043e012a010f825181a6a011f0a510047c0004011f071b0047c0bf4011f00350047c02bc011f06f10047c149c011f0ba70047c17dc011f055d0047c1104011f09f30047c1114011f08ab0047c0074011f09cf0047c2be4011f098f0047c012c011f0a270047c251c011f02990047c035c011f07a70047c0bc4011f07790047c0ccc011f00370047c29d4011f05230047c1494011f04470047c29ac011f0b930047c1904011f08510047c0c94011f00030047c229c011f0a9f0047c2ebc011f086f0047c0f94011f06ef0047c23fc011f02cd0047c0f14011f032b0047c0094011f071f00474035e14a200d782938035e174e00d782fb8035e0aba00d782208035e13e600d782228035e115600d7800e8035e139e00d7857c8035e131e00d780258035e144e00d7801a8035e015e00d7814c8035e0de200d781998035e13fa00d784a48035e0c1a00d7853a8035e000200d784848035e153a00d7801b8035e0a4600d782928035e088e00d785358035e172600d783208035e10a200d782738035e09ca00d782d98035e064a00d780018035e0fc600d7835d8035e0d7200d7806b8043e059a010f81588043e07e2010f80728043e00a6010f809b8043e103e010f800d8043e137e010f80988043e08fe010f823e8189201cb00010072c1c6c01cb0a750072c2a7401cb0ba70072c17dc01cb0a6b0072c157401cb04410072c007401cb09ef0072c03cc01cb02eb0072c2be401cb004d0072c225401cb003b02bb4035e0d7200d780008035e0d7600d780578035e009600d7853a8035e0a4600d782928035e174e00d782fb8035e0aba00d782208035e13e600d782228035e088e00d782938035e14d600d785c98035e0c8200d784288035e09ce00d782728035e0b6600d781928035e003a00d784f78035e0dd600d783778035e0c0e00d782038035e11c200d780a282a7a015f0a510057c149c015f0ba70057c17dc015f055d0057c1104015f09f30057c1114015f08ab0057c012c015f09fd0057c2524015f060d0057c29d4015f00010057c2424015f0a9d0057c0074015f09cf0057c00dc015f05230057c1494015f04470057c29ac015f0b930057c1904015f08510057c139c015f04e50057c16cc015f03250057c27bc015f00f30057c229c015f0af90057c2dfc015f073f0057c02bc01af07e3006bc1aec01af06b9006bc211c01af00e5006bc04c401af0989006bc061c01af04b9006bc05ac0c7900af8528802be000200af85d3802be0bee00af82ae802be088200af84f9802be088a00af8453802be16fe00af839f802be14ea00af8293802be115600af8025802be121200af854e802be003a00af84e7802be006e00af8291802be0a4a00af8223802be14d600af85c9802be0c8200af8428802be09ce00af8272802be0b6600af84f7802be01e600af8299802be0a6200af80578035e07e600d7807d8035e01ca00d784248035e01ae010f84c48043e10de010f81978043e0946010f83af8043e0d46010f81648043e0e5a0606807dc294401f70527007dc2e9c01f705f7007dc157401f70441007dc27cc01f70445007dc22ac01f709fd007dc252401f7001d007dc273c01f70af9007dc263c01f70a27007dc000401f706ab007dc1c5401f70781007dc2e3401f703c5007dc2d540ca900af8528802be174e00af82fb802be0aba00af8220802be13e600af8222802be114e00af85bf802be14ea00af8000802be0a4e00af8455802be009600af8484802be153a00af84fe802be129200af800e802be139e00af857c802be131e00af8513802be006a00af801b802be0a4600af8292802be088e00af8535802be172600af8320802be10a200af84f7802be01e600af8479802be117600af80cd802be0e2a00af83c0802be155200af85c6802be021e00af8396821ba00970a510025c00d4009702f90025c149c0097001d0025c273c009700370025c29d4009705230025c149400970ba70025c17dc0097055d0025c1104009709f30025c1114009704470025c29ac00970b930025c1904009708510025c139c009704e50025c16cc009703250025c0004009709ef0025c03cc009708a70025c22bc0097077b0025c012c015f076f0057c1df4015f07890057c1b3c015f06b90057c02bc01f70331007dc03ec02230b7f0088c0584022300d70088c064c022301990088c067c02230b510088c156c022306250088c21cc022309470088c0444022705690089c08d4022706f50089c24e402270aa30089c2c1c022702f50089c258407d10111852880446174e011182fb804460aba011182208044613e60111822280446114e011185bf804460a4e0111800e80446139e0111801b8044614ea01118291804460a4a011182238044614d6011185c9804460c8201118428804460002011184f78044601e6011184558044614060111830780446131e0111857c8044610560111845d80d9201f70a51007dc007401f70527007dc00d401f702f9007dc22bc01f70525007dc02bc01f70331007dc269401f7004b007dc1ae401f7077d007dc273c01f70037007dc29d401f704e7007dc139401f70ba7007dc17dc01f705b3007dc000401f70a6b007dc157401f70441007dc27bc01f700f3007dc000c01f709f3007dc111401f708ab007dc280c01f7060f007dc263c01f70af9007dc0ccc01f706f1007dc03ec0223082b0088c2cec022303650088c2184022302990088c0414022302cf0088c1bac16a1) (ReplayFast.packedGroup 4 0xf614a2003d8293800f6174e003d82fb800f60aba003d8220800f613e6003d8222800f61156003d84c7800f614d6003d85c9800f60c82003d800e800f6139e003d801b800f60096003d8561800f6026e003d85b3800f601ca003d8325800f60c1a003d84a4800f60c22003d830a800f6006a003d8000800f6172e003d85c8800f60e36003d809f800f60282003d836d800f616c6003d853a800f613de003d8079800f605d6003d8378800f60f4a003d817a800f6011e003d84fa800f60dba003d801e8022e11ca008b83728022e0116004e8047c2944011f03330047c00d4011f00010047c2e9c011f05f70047c012c011f0b970047c149c011f0a6b0047c1574011f04410047c2e4c011f06410047c0074011f09cf0047c00dc011f0ac30047c04dc011f0b670047c0394011f0b910047c1c6c011f01450047c0504011f06db0047c27cc011f04450047c22ac011f0b630047c29d4011f04e70047c1394011f05b30047c27bc011f00f30047c000c011f08a70047c2d34011f09830047c2d44011f0b830047c1bac011f023505904012e14a2004b801a8012e0a4e004b800e8012e139e004b85d38012e0bee004b82ae8012e0882004b84f98012e088a004b84558012e131e004b857c8012e0096008f85138023e1212008f84a38023e015e008f814c8023e01ae008f807d8023e0122008f81f88023e01ca008f809b8023a012306f10048c0be40123001d0048c000c0123))
def a6 : List (Nat × Nat) := [(30,0xff07703940e2037), (37,0x3940e202c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6b001ec0074007b09ef001ec03cc007b0527001ec273c007b0b93001ec190c007b08ab001ec111c007b0641001ec1494007b0523001ec2d4c007b0b67001ec2d8c007b063d001ec2d2c007b068b001ec214c007b05b9001ec203c007b02fb001ec0904007b0a8b001ec1ed4007b081d001ec063c007b018d001ec0644007b0197001e4000e14a20003801a8000e0ae2000380258000e0e660003818b8000e0002000385d38000e0bee000382ae8000e0882000384f98000e088a000384538000e16fe0003839f8000e006e000381918000e14ea000385358000e003a000384f78000e01e6000382938000e139e00038001801be05d6006f85c9801be0c86006f8455801be088e006f8320801be15f2006f8292801be0a46006f8185801be154e006f83e6801be0d5a006f83c3801be0eee006f837e801be0176006f82b7801be0486006f8545801be0f6a006f80378022e16a6008b85b38022e0c7a008b840e8022e031e008b80c88022e009a008b801d8022e1716008b84838022e06c6008b842780f1a00df00350037c15c400df0ba70037c17dc00df0aa70037c1e1c00df07830037c149c00df055d0037c110400df09f30037c111400df08ab0037c27f400df035f0037c252400df060d05a44012e174e004b82fb8012e0aba004b82208012e13e6004b83038012e14fe004a801bc2e9c006f05f7001bc1574006f0441001bc27cc006f00370037c01bc011706070045c29fc0095006f8528801be006a006f82b8801be0a4e006f800e801be139e006f85d3801be0bee006f82ae801be0882006f84f9801be088a006f8455801be131e006f857c801be0e66006f8542801be0cfa006f8119801be16c60a268025c294400970ba70025c17dc0097055d0025c1104009709f30025c1114009708a70025c2dfc009700350025c15c4009700010025c29d400970a6b0025c0074009709ef0025c03cc009705270025c273c009706070025c1aac0097073d0025c012c00df0b510037c15e400df086f0037c0c4c00df072b04084012e14a2004b85d38012e0bee004b82ae8012e0882004b84f98012e088a004b84538012e16fe004b839e8012e0002004b83558012e088e004b82938012e14d6004b85c98012e0c82004b85408012e006a004b82b88012e14ea004b800e8012e13de004b80798012e1156004b85018012e0c1e004b84c78012e15f2004b80cc8012e1092004b84c48012e153a004b84158012e15d2004b80b58012e0c96004b859f8012e16b2060c801bc2944006f0035001bc15c4006f0001001bc29d4006f0ba7001bc17dc006f0a6b001bc1574006f0441001bc0074006f09ef001bc03cc006f0527001bc273c006f0003001bc2e4c006f09f3001bc1114006f08a7001bc190c006f08ab001bc111c006f0641001bc263c006f0af9001bc14c4006f052f001bc0ccc006f0915001bc1b9c006f0ae9001bc2a14006f02a7001bc19f4006f0745001bc1da4006f02fb001bc1e1c006f030b001bc0b34006f0515001bc0ab4006f0339001bc2a2c006f05f1001bc2dac006f07f7001bc2404006f00370025c0414009700ff0025c041c0097010d0025c00f4009703ed0025c2a1c0097090903e7400f60002003d853a800f60a4e003d85d3800f60bee003d82ae800f60882003d84f9800f6088a003d8455800f6131e003d8574800f614d6003d800e800f613de003d8079800f6088e003d85c9800f60c82003d8292800f60a46003d85a9800f60c7a003d806d800f60256003d8385800f60b3e089c801bc2e9c006f05f7001bc1574006f0441001bc27cc006f0607001bc0004006f0a75001bc29ac006f001d001bc27bc006f00f3001bc1114006f08a7001bc14cc006f0531001bc2d44006f0579001bc21bc006f03130163400d60a4e003585d3800d60bee003582ae800d60882003584f9800d6088a00358455800d6006a00378025800de16c60037801b800f60532003c801bc2944006f0527001bc2e9c006f05f7001bc29ac006f055d001bc1104006f0b93001bc1904006f001d001bc273c006f00370037c012c00df0ac30037c051400df019b0037c27cc00df04450037c111c00df05250037c148c00df0b530037c18f400df08ab0037c2d8c00df0a750037c214400df04e70037c139400df05b30037c000400df09ef0037c03cc00df00030037c280c00df060f0037c229c00df098f0037c2be400df0b7f0037c01bc0117073f0045c26640117081d0045c20ac01170b9d0045c181c01170a8b0045c1ad40117024103db400f614a2003d801e8022e0a4e008b85d38022e0bee008b85358022e0aba008b82208022e1726008b83208022e003a008b84e78022e006e008b80258022e1586008b80a28022e026e008b801a8022e0002008b85cb8022e0db6008b84f98022e088a008b84558022e16c6008b85b38022e14ea008b82738022e09ca008b82d98022e13de008b80798022e0006008b84538022e131e008b81998022e0de2008b80458023e059a008f82868023e0562008f84fb8023e0c2a008f83088023e1292008f83068023e0c96008f85bd8023e153a008f83db8023e10c2008f85a88023e169a04168045c2944011705270045c2e9c011705f70045c29ac0117055d0045c110401170b930045c19040117001d0045c273c011700370045c012c01170ac30045c051401170a750045c139c011704e50045c16cc011700010045c27bc011700f30045c27cc011704450045c229c011706eb0045c1bbc01170b510437400f60a4e003d85d3800f60bee003d82ae800f60882003d84f9800f6088a003d8455800f60096003d85b1800f6006a003d8045800f60532003c8045c2944011700010045c1c6c011705270045c2e9c011705f70045c29ac0117055d0045c110401170b930045c19040117001d0045c273c011700370045c012c01170ac30045c066c011709f30045c1114011704470045c1494011705230045c2d4c0117063d0045c29d4011708510045c27bc011700f30045c229c01170b7f0045c053c1651) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8eb0001c1e0c00070a370001c24e40007070702af4000614a2000185d3800060bee0001857c800060002000382938000e0aba000382208000e13e6000382228000e1156000385018000e0c1e000384c78000e14ea000384158000e007a00038001801be006a006f82b8801be0096006f8399801be114e006f85bf801be14d6006f800e801be13de006f84e7801be1696006f8345801be0b72006f8226801be0f0a006f8121801be1212006f81af801be13f6006f81e2801be0d76006f8427801be00a607be801ec2944007b0003001ec00d4007b0571001ec012c007b0733001ec0004007b0ba7001ec17dc007b055d001ec1104007b09f3001ec1114007b08a7001ec2dfc007b073f001ec29d4007b) (ReplayFast.packedGroup 2 0x1c2944000700350001c15c4000705270001c0074000709cf0001c0c3400070ba70001c17dc0007055d0001c1104000709f30001c1114000708ab0001c263c00070af90001c29ac00070a750001c0c64000705230001c1394000705f10001c289c000708730001c15940007))))
def a7 : List (Nat × Nat) := [(0,0x7f039419e090), (1,0x39419c02c), (26,0x1ca071), (27,0x1dc0e5), (30,0x3f81ca02d), (37,0x3f81ca0e0)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f0047c1d0c011f03030047c163c011f02190047c0c54011f02590047c098c011f08150047c1d94011f07670047c1c1c011f085f0047c29dc011f008f0048c0f84012304110048c10a4012303a70048c0d9c012303d50048c10640123041d0048c1c2c012300110048c1b0c012308a50048c01f40ad5008f85288023e0002008f82968023e0a56008f82838023e13a2008f81848023e0b32008f82b18023e0aca008f83108023e123e008f843a8023e1236008f82fb8023e088a008f830c8023e0c36008f856d8023e0f82008f856e8023e0c2a008f830b8023e0bfa008f83088023e0102008f83448023e002e008f84c08023e02ce008f80b48023e0c7e008f8316828d2011700010045c14ac011705f10045c17ec011703ff0045c1854011705990045c2964011706190045c11040117067f02fb401be1672006f8193801be0a5a006f82a5801be0a9e006f8184801be062e006f82f8801be0d6e006f82c4801be0dd2006f8165801be0dda006f8135801be14ee006f8189801be09fe006f8128801be0412006f81e8801be07fe006f81b0801be080a006f81ca801be0802006f81ed801be07de006f8205801be0f36006f82cc801be0ac6006f800a801be0d76006f84ba801be0d4a06708025c0004009700250025c17c4009703390025c000c009700370025c2c14009702d50025c133c0097052b0025c153c0097054d0025c2744009702370025c00d4009706e70025c1abc009706b10025c258c009703230025c0a5c0097004b0037c160c00df031d0037c0ad400df0ad50037c1e5404ed004b859c8012e064e004b82968012e0612004b82f88012e0642004b81418012e050e004b81ff8012e06c2004b82028012e072a004b82008012e07de004b85678012e0816004b82cc8012e0ac6004b82b28012e0d86004b800a8012e0cd2004b83388012e0cf2004b84568012e0172004b80b28012e12de03f48012c0004004b000b0012c17c4004b03390012c000c004b00370012c0c9c004b09d10012c08dc004b03090012c00d4004b03170012c1b9c004b03250012c161c004b02690012c0964004b03130012c093c004b04ff0012c0944004b04fd0012c0a8c004b05830012c0b2c004b02970012c2ce4004b00250025c00f4009702750025c1ac4009707910025c00ec009702070025c0ffc009703610025c1014009703950025c1004009703db0025c0f44009703ef0025c102c009709750025c1664009705630025c0054009706bb0025c19c40097079b0352400ee0002003b8177824ea004b00010012c0c74004b09d10012c0c5c004b02690012c13f4004b02510012c13fc004b024f0012c161c004b03150012c17c4004b03390012c2c14004b04d50012c1344004b052b0012c09dc004b0025001dc2b5c007702e5001dc1e54039900258582800960be200258012800ee0d62003b80f5800ee0f26003b8103800ee007603fe8012c17c4004b03390012c2c14004b04d50012c1344004b04d70012c1544004b054d0012c1adc004b02190012c0c0c004b003b0012c0094009702e500e6400ee0002003b84e8800ee0612003b82cc800ee0076004b848f8012e0f02004b836080d6a004b03e10012c1044004b03670012c10d4004b03c90012c1064004b070b0012c1aec004b00110012c1b0c004b06cd0012c1c7c004b0025054d4002e0002000b82f88002e0672000b80018002e006e000b85828002e09aa000b826b8002e05aa000b82678002e0aa2000b82a78002e0a9a000b84e88002e046e000b81848002e062e000b83738002e0666000b83598002e0e8e000b81768002e0dee000b837c8002e0df6000b810c8002e0b1e000b84b18002e062a000b81328002e04ce000b814b8002e1026000b801e8002e0016004b801d8012e07c2004b82088012e06ce004b821a8012e0792004b81ea8012e0832004b83858012e0022004b83618012e0d9a004b83cd8012e0e3e004b801282a6a00770001001dc294400770b39001dc14ac00770507001dc274400770309001dc166400770563001dc18840077091f001dc21d40077091b001dc17dc00770445001dc18640077061b001dc2b7400770615001dc185c00770711001dc1c74007706cd001dc1e6c00770611001dc252400770689001dc183400770887001dc005c007707e3001dc1b0c0f41000b85288002e1672000b81938002e1406000b83078002e0be2000b81b58002e0836000b81e58002e087e000b820a8002e07c6000b82198002e07ae000b821d8002e077a000b838d8002e004a000b84158002e0b32000b82b18002e0aca000b83418002e0cd2000b83388002e1162000b801d8002e0172000b80358002e0016065a801ec152c007b054d001ec0cb4057100378528800de0002003784e8800de046e0037818b800de0dce00378199800de139e00378123800de04aa0037800e800de04de003783a3800de0df6003783fd800de15aa0037849e800de05560037829d80b32006b0001001ac2944006b05f1001ac000c006b06e7001ac1d54006b0783001ac27f4006b0949001ac1834006b0037001ac2744006b0035001ec08dc007b052b001ec0074139d00378528800de16160037818b800de0be20037819c800de09d600378276800de116e003784e7800de07fe003781ca800de0c960802801ac2944006b0001001ac1e0c006b05fb001ac1854006b0619001ac17dc006b0755001ac17c4006b0003001ac1b9c006b09d1001ac08dc006b001d001ac273c006b03ff001ac1664006b0a59001ac11040c45001d818b8007604aa05848001c0004000703170001c1b9c000703250001c0cdc000703390001c1414000708230001c14440007050b0001c088c000709d10001c24f4000702370001c09ec0007028f0001c1bf405450001829380006174e000182fb800060aba000182208000613e6000182228000611560001801a800060ae20001801b8000600020003814a8000e16c600028000c00d4000305710000c012c000307330000c00f4000300030000c214c0001) (ReplayFast.packedGroup 3 0x6f80b3825ba009700010025c2944009705f10025c2014009704e30025c1804009700250025c2964009708030025c11040097061f0025c17dc009706190025c1854009706110025c25240097060d0025c192c009704870025c245c13f10025800080096124a0a3c8005c0004001705f10005c000c001703390005c2744001703090005c00dc0017008b0005c0a1c001700010005c2944001705f10005c000c001709d10005c0c24001703390005c00dc0017008b0005c012c001700250005c002c00df0b050037c135400df04d70037c133c00df03270037c154400df052d0037c141c00df054d0037c08dc00df00350037c1b9c00df03330037c0c9400df02a30037c0c8c00df02970037c2ce400df))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8550047c1c1c011f09870047c01bc011f0a2d0047c19bc011f064b0047c2834011f06bb0047c030c011f00b10047c1834011f00130047c02f4011f09490047c0304011f06110047c2184011f09f5030a401be14a2006f8235801be0a0e006f8247801be077e006f81c4801be06aa006f81cd801be0746006f851c801be002e006f8361801be0166) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb390047c012c011f04690047c0ce4011f03370047c0874011f09390047c0b64011f03270047c141c011f0a030047c183c011f05630047c1594011f00ab0047c200c011f) (ReplayFast.packedGroup 0 0x47c0004011f0a510047c17c4011f08050047c24f4011f))))))
def a8 : List (Nat × Nat) := [(0,0xe5), (1,0x1c707f83c41c20d7), (5,0x7f83c41c20ce0640240058022), (14,0x4001fe0e106d834019a0a0), (18,0xf3067033009c04c), (26,0x3fc1e20e106702c4058022), (27,0x3fc1e40f107083581900c7), (29,0x2d01500a5), (30,0x10007c83cc1b00b8), (37,0x3cc1ac0ce0648130044004), (55,0x3f01e60ea06b02e815c09e04801b80d806602b013c09a013), (69,0x1e60d606702b009802c), (71,0x3f01d40d6067032417c0ae056827812006e036017809e022)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91704fc4035e11c200d784458035e0c5a09f8805dc2944017706bf005dc0054017706c3005dc25240177060d005dc2ce401770309005dc1d0c017706e9005dc1bb401770689005dc29dc017700ed005dc082401770841005dc2354017701af048f402ce000200b382f8802ce006a00b3859c802ce00e600b383c1802ce13a200b38143802ce0aca00b382cc802ce000600b38373802ce066600b38192802ce067200b38153802ce0a7200b38048802ce14b200b38274802ce088200b3826b802ce09a200b3826a802ce09a600b38311802ce0bee00b3830c802ce0c2a00b3830b802ce0c2200b384a4802ce0c1a00b383f1802ce002a00b3804e802ce127a00b382a6802ce0a9e00b38283802ce12c600b38169802ce0dd200b3818a80982013b0001004ec2944013b0619004ec185c013b0b39004ec1854013b0611004ec2524013b060d004ec1f8c013b06c3004ec1b9c013b0325004ec2744013b0287004ec1e0c013b02a7004ec0c74013b02a3004ec13ec013b04f3004ec0c2c013b0309004ec14b4013b031f004ec2224013b09cf004ec17fc013b08d3004ec0afc013b070f004ec1a24013b0279004ec1aec013b02f5004ec02bc013b0315004ec0274016709630059c02cc017702f3005dc09dc017702af005dc186c01770857005dc01640177007d003b402ce14a200b38195802ce0f0600b38309802ce04ea00b38159802ce05fa00b383c9802ce042e00b380f9802ce03ce0942804ec2944013b0619004ec185c013b070f004ec1854013b0611004ec2524013b060d004ec2ce4013b0743004ec1bcc013b0207004ec186c013b02ef004ec215c013b007d004ec0224013b009d0059c01dc016700590059c184c016701e70059c17f4016707210059c0204016707250059c2e1c016700850059c239c016704b7033c402be14a200af8296802be139e00af815f802be0c3200af830b802be167200af8306802be0fc600af8361802be0c2a00af8373802be066600af83fd802be0f5600af8357802be0e8e00af8379802be065600af8525802be0c3600af8159802be04ea00af8309802be00b200af85d1802be00f200768048c000401230a510048c0ccc012303390048c1414012305110048c23ac012305150048c24f4012309390048c2cc41385008f80008023e0c82008f833c8023e0c72008f84458182200e70a510039c000400e703390039c0cdc00e700ab0039c166400e705fb0039c27f400e706150039c252400e706190039c183400e705f70039c188c00e704410039c263c00e7064b0039c20bc00e705f50039c21fc14b100358528800d6000200358001800d60dce00358199800d6064a003582f8800d6066e0035819c800d6060e00358411800d6100a00358275800d609de0035810e800d612720035816c800d600de0035859c800d6006a007384e7801ce127a00738188801ce04560073818f801ce051e007383ff801ce107200738154801ce062a0073812d801ce0a3e007383c1801ce0a86007382fd801ce13fa0073830a801ce140e007384a4801ce0d120073830c801ce0c1a007382fb801ce0fc600738463801ce0022007380d9801ce03460073816d801ce00e6008f852c8023e0ac6008f82b28023e1006008f82208023e0c96008f84678023e092207f88039c294400e706bb0039c004400e705fb0039c185400e706190039c17dc00e709fd0039c252400e7060d0039c17c400e706030039c0ff400e703910039c0fec00e703f90039c19fc00e7094d0039c192c00e706750039c032c00e7012f034f400d6000200358528800d60be20035819c800d609d600358277800d600de0035859c800d6066e0035810e800d6100a00358411800d6000600358373800d60a9e00358283800d60a9600358296800d6006a00738025801ce082200738214801ce143e007381d3801ce124a007381b3801ce07fe00738302801ce084e00738361801ce0b7a007383c1801ce0fe20073830e801ce01960073835f801ce088a0073857f801ce0b060073821a801ce0bee00738191801ce064200738363801ce01c20073830c801ce0c2a00738308801ce1292007384a6801ce0c1a0073831f801ce0c96007382fa801ce0b6a00738448801ce08aa00738227801ce0c5a0073800d801ce02ca0073803c801ce02f2007380398023e0ed601728037c1b9c00df02970400400d614a200358001800d60be20035859c800d610060035801a801be13fa006f81ca801be1292006f83068192a006b0a51001ac17c4006b0563001ac208c006b0b39001ac012c006b0855001ac0ba4006b0469001ac200c006b0339001ac0cdc006b00ab001ac1594006b0327001ac14b4006b054b001ac141c006b054f001ac0874006b0939001ac0b64006b04ef001ac13ac006b04e3001ac1b9c006b0a03001ac183c006b0783001ac1fc4006b0707001ac06a4006b0aff001ac160c006b0323001ac0c84006b000b001ac00d400df01e30037c0b9c00df09410037c074c00df006f0047c28b4011f0a0d0047c19bc011f06bb0047c030c011f00130047c03cc011f00b10047c023c012300bd0048c0c14012300c10026400d60be2003582b1800d610460035859c800d600960035842a800d60a5a00358199800d60e8e00358381800d60b1e0035818a8023a0017031304e44000e0002000383738000e0be20003819b8000e0672000380018002e006a000b80058024609c6009184028024609d60091858c8024615fe009182768024609de0091810e80246127a0091819180246052e009183fe802460b060091859c80246062a0091812c8024605960091819080246009600918234802460d2a00918048802be0ac600af842a802be10ce00af804780a2a01230a510048c2ce4012305f10048c0cdc012303e10048c1044012303a70048c0d9c012306050048c0044012306c30048c1c2c012306bb0048c1874012305f70048c1864012306150048c1844012309490048c18340123064b0048c17d4012304550048c114c012300730048c01f414c9) (ReplayFast.packedGroup 3 0x93d006dc144401b7051504e1402ee09ae00bb826982b32016700010059c2944016700350059c17c4016705990059c1884016705630059c2744016700030059c1b9c016703330059c0ce401670b390059c01cc016702870059c1e0c016700b3005dc0c8c01770293005dc0a3c01770091005dc24f401770a59005dc13a40177054f005dc141c0177054b005dc246c01770441005dc133c017707f1005dc111401770607005dc188c01770add005dc17dc01770619005dc185401770617005dc184401770949005dc1834017707e3005dc0054017706bf005dc031c017700bb006dc163c01b70315006dc035c01b700ff006dc043401b706a1006dc02f401b70457006dc17cc01b7064b006dc121c01b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f10079c17ec01e703f70079c185401e706190079c17dc01e7061d0079c188c01e706050079c21e413d900e582f880396012200e58459803960bf600e582fb803960c320614806dc000401b709d1006dc1b9c01b70333006dc0c9401b705f1006dc0ce401b70777006dc0a5c01b706f1006dc167401b70539006dc02ec01b70b05006dc13a401b7) (ReplayFast.packedGroup 0 0x79c180c01e7))))
def a9 : List (Nat × Nat) := [(1,0x3fc1e20e10670240058022), (5,0xfc07003741b40cc), (26,0x3fc1e20ce0648240058022), (55,0xff07883a01a00af), (57,0x71c1900ac02780b0044004), (71,0x37685801e40e607001c80d406603201780a004c0240088040004), (72,0x71c2000ff073035c19a0ad), (78,0x64807f83c41dc0eb07303801ac0c805702b414c096048023811006602400b004400e), (87,0x1920b4c0ff07883b81d60e907303801bc0d6057025812005001f00a804000e), (89,0x7f83c419c0ae048013c058022), (93,0x1dc0c705f02c015e087), (107,0x1a6c2c00da06b01f40c205e02b014009e020), (109,0xff07883381900af), (114,0x34e04001fe0e606b833819a02c), (121,0x1ac0ce06402b009c02c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe9819a803a60e6a00e9839c803a60e7600e98399803a60e5600e98397803a601ca00e98475803a609ae00e9826a803a609a600e9804e803a601e600e9807d803a612be00e9817c803a6017600e982fb803a6127a00e98457803a6152200e98191803a6124a00e9821c803a60b2200e9821a803a6086600e983e0803a602c600e98302803a60c3600e982f6803a6029600e9823c803a608ee00e980c5803a6033a09788072c17c401cb03390072c13a401cb00770072c22cc01cb05fb0072c17dc01cb0619030a402760002009d8528802761672009d84e8802760612009d82f880276066e009d819c8027611d6009d826b8027609a2009d826a8027609a6009d807d802760bee009d830c802760c2a009d830b802760c22009d84a4802760c1a009d83f1802760d86009d804e80396074e00e5849280396084e00e5821c803960b2200e58219803960c9600e58302803960d7e00e5830d803960b6a00e582f68039608f200e5823b803960b4200e580aa825e2013b0a51004ec0004013b00fb004ec17dc013b0619004ec1854013b0611004ec2524013b060d004ec1f8c013b06c3004ec2744013b0309004ec17c4013b0337004ec273c013b093d004ec1554013b0311004ec29ec013b031f004ec1724013b0689004ec186c013b070b004ec0044013b06bb004ec027401cb04750072c188401cb06050072c27cc01cb04450072c181c01cb08a70072c02cc01cb0a450072c27b401cb04bf0072c130401cb04250072c02bc01cb0aaf03d1402ce066e00b38244802ce113600b382ba802ce094200b3824d802ce093e00b38321802ce114200b38532802ce0c1600b380ab8225a013b0001004ec1834013b07e3004ec1aec013b0011004ec1c2c013b06c3004ec17c4013b0337004ec02740167089b0059c15d4016704a10059c126c0167092f0059c29940167010502bd4027614a2009d84e7802760622009d804e802ce015e00b38504802ce13da00b38315802ce0c0a00b38303802ce0b5e00b38077817a2015f041f0057c03bc0849009d8306802760fc6009d835d80276013a00af820f802be084a00af8211802be111600af80a5802be0e3a00af80ad8155a013b060d004ec1f8c013b06bb004ec17c4013b0337004ec2824013b09ed004ec2e14013b0605004ec16840bd900778528801de00020077839c801de0e6e007784e8801de127200778582801de1646093c801ac2944006b0001001ac2744006b0309001ac000c006b0325001ac17c4006b0337001ac0ce4006b0529001ac14ac006b087f001ac14ec006b0539001ac088c006b09cf001ac24e4006b00f3001ac03ec006b0311001ac089c006b0287001ac1e0c006b01ab001ac2c6c006b05f7001ac1674006b02a5001ac1f54006b0619001ac17fc006b0335001ac1cdc006b0733001ac0c2c006b04f7001ac1854006b0209001ac1844006b02f5001ac07d4006b04e1001ac2524006b0b39001ac185c006b060d001ac1c3c006b0035003bc259400ef05ad003bc16bc00ef05ed003bc282400ef0879003bc25fc00ef062b003bc17a400ef05f5003bc111400ef064b003bc117c00ef0491003bc0eac00ef0641003bc1b2400ef0163003bc18ec00ef02c5003bc04a400ef0245003bc0c5414f900358528800d61672003583f1800d60d86003584f9800d6131e00358303800d60c960035835f800d60bea003582da800d608aa00358227800d600ee0035803c8006a000700010001c0c94000705f10001c0cdc000703390001c1b9c000700350001c2744000700db0001c02cc00070003004ec14ec013b0539004ec088c013b059d004ec1e0c01e5000385288000e00020003801a8000e01b6000380598000e0c060003859c8000e13a200038001802760dce009d8192802760be2009d819b802760672009d80728027609d2009d816a8027609ae009d82688027609aa009d82698027601e6009d8143802760f06009d807d802760bee009d830c802760c2a009d830b802760c22009d84a4802760c1a009d83f1802760d86009d8074802760c42009d83028027613e6009d84c780276124a009d8222802760c0e009d832580276139e009d849e80276114e009d835f802760b6a009d818f80276051e009d811280276057e009d82ce802760546009d804e802be11a600af813c802be061600af827b802be096200af82ba802be097e00af8344802be05ea00af8410802be0c8600af84f6802be0e1600af80578043e00ea010f83198043e092a010f818a8043e020e010f8363815e201d300010074c294401d306190074c185c01d30b390074c185401d306110074c252401d3060d0074c1f8c01d306c30074c1e0c01d306e70074c0ccc01d305f10074c0cdc01d304630074c21e401d304750074c282401d3062b0074c181c01d306bf0074c03a4021f010f0088c0a3c0223093d0088c153c0223054b0088c163c022303a70088c1fc4022303150088c192c022304350088c16d4022306c702e14043e0f06010f81438043e0dce010f81928043e0546010f827b8043e021e011182a6804460a9e09628087c2944021f00010087c17c4021f03370087c26cc021f04650087c118c021f0a090087c21e4021f062b0087c1114021f06390087c18c4021f06070087c1afc021f04750087c1b0c021f06e70087c273c021f093d0087c1904021f07fb0087c234c021f08210087c0f7c021f03150087c18cc021f00110087c1b1c0b8500e98000803a614a200e9859c803a60c3200e9830a803a60c2200e984a4803a60c1a00e983f1803a60c5600e98303803a60d7e00e9823a803a6136600e98232803a60c2e00e98361803a60dce00e98192803a6060a00e98374803a60dda00e98379803a60d1200e982ff803a60c3600e98008803a60b4200e98029803a610ae00e9818a803a601d2010f83168043e0ff2010f82838043e0922010f849e8043e0c96010f81478043e0aee010f82ce8043e00ce00ae807dc180c01f705f1007dc187401f70623007dc262c01f70605007dc21e413d9) (ReplayFast.packedGroup 3 0x1118184804460be20111819b804460672011182748044601e60111807d8044605aa0111826b8044609a601118457804460bee011182ff804460c320111830a804460c22011184a4804460c1a0111808780446127a011182a7804460a0e011182a5804460852011181d380446124a0111821080446084e0111821c804460682011183f8804460c9601118302804461412011183a080446086a011182bb804460bda011182de8044612ba011184918044610f2011184d980446088a01118316804460c7e0111807380446007e011180368238a021f07770087c0be4021f01f70087c0a44041d00e98000803a6006a00e984e8803a6061200e98301803a6000600e982f8803a6066e00e9819c803a60d6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa510089c1ddc022702f90089c0c94022705f10089c140c022705050089c23ac022708b30089c24f4022709390089c17dc0227031f0089c08a40227027b0089c0804022702910089c186402270a910089c09e4022702a30089c1854022703010089c0cbc022704fb0089c17ec022702c30089c1d840411011185288044600020111817c8044613a2) (ReplayFast.packedGroup 0 0x89c00040227))))
def a10 : List (Nat × Nat) := [(1,0x1fe0f10670240058022), (26,0x78839c19c0c80480138058022), (59,0x2020e6067032015a086), (78,0x3f81f00e607003381900be05c02b8140090043820009c022), (87,0x3f81c00ce02f815409c01f), (89,0xe821c707c03c810006a02b813005e022010007c01c004), (114,0x1a702020e6067032010c02c), (116,0x8083c419c0c80480138058022), (125,0x67306b033819004e), (135,0x1e20eb05782b414c08e), (136,0x8003f81e20e6070035819c0c80578138058022), (137,0xd3810007f03c41cc0d7067033415e02c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5832a802960e0e00a581038029605de00a5801d802960f2200a580308029603c200a580f180296037e00a580e880296151200a58328802960d1200a5836c80296000a00a580088029600be00a5803282e8a00c306c30030c252400c307030030c1d7400c306890030c194400c300110030c1b6400c300050030c1efc00c30065002f401660c320059830a801660c26005982ff801660e1e00598361801660c22005984a4801660be20059819c8016609a60059826a8016605d2005983ce8016601f20059802c8018614f6006183a9801860eb600618103801860ca200618177801860db200618002801860dca006180528017a00b30619002cc185400b30613002cc1d0c00b3074b002cc081c00b3061b002cc0bbc00b300590030c1b5c00c30061008cc02940dc900f98528803e6062200f984a4803e6099e00f98344803e6110e00f980ee803e6048a00f9818a8097a015300010054c1e0c015305530054c0824015302ef0054c1ac4015307670054c24ec015302f30054c09d403dd008780008021e14a20087859c8021e0be20087819c8021e0a0a008784758021e0a2a0087828b8021e0a16008784598021e127a0087849c8021e0bee0087813d8021e0c320087830a8021e0c2e008783088021e0bf6008784a48021e0f06008785918021e0356008780fe8021e1662008783068021e0d62008783a98021e0606008783b28021e0ece008783838021e0aa6008783f18021e0bfe008784a18021e0bfa0087850b8021e11d2008781778021e0d86008783878021e0b16008783608021e0c36008783908021e0102008783728021e015200878043803e6004600f980e781942016700010059c2944016700030059c00d4016700e90059c044401670b390059c2744016703090059c0c94016705f10059c0ce4016704e90059c03cc016700fb0059c0b54016702870059c1e0c016705f70059c1864016706150059c185c016706110059c25240167060d0059c1f8c016706c30059c01ac016709cf0059c24f4016703110059c0c7c016702250059c03e4016703170059c08dc016702470059c0a8c0167022d0059c0c8c016702db0059c06bc016708e90059c1b04016700190059c1814016704430059c27cc0167098f0059c11140167064b0059c229c016705b50059c04a4016709ed0059c02cc02330689008cc1bdc0bc100198528800660002001984e780066062200198361800660be20019819b800660b5a001982d7800660bda001985048006610f2001984d98006608f60019823a800660bd2001983fc8006600320119838680466099a0119826580466031a018a807cc000401f30a51007cc000c01f309d1007cc00d401f300e9007cc044401f305f1007cc0ce401f304e9007cc0b5401f300f3007cc0a1c01f30783007cc03ec01f305f7007cc186401f30617007cc185401f30611007cc252401f3060d007cc01ac01f309cf007cc0c4401f3093d007cc2ce401f307e3007cc0c2401f30337007cc03e402330323008cc04ac02330605008cc17b402330479008c404ae0002012b8528804ae127a012b818f804ae139e012b8188804ae0d86012b859c804ae0be2012b819b804ae0886012b84f9804ae131e012b8222804ae0c0e012b8325804ae114e012b82da804ae0252012b84f6804ae1726012b824e804ae0aea012b824d804ae093e012b8321804ae0d52012b8450804ae0c16012b80ce8225a025300010094c17c4025303370094c12140253046d0094c124c025304810094c125c025304250094c108c025307f90094c1c34025304c10094c12ec0253059f0094c056402a500f98528803e6000200f9801a803e6000600f984e8803e601d200f98088803e60be200f9819c803e609d200f9816a803e601e600f98143803e60f0600f9807d803e60bee00f9830c803e60c2e00f9830a803e60c2200f984a4803e60c1a00f98035803e6127a00f9818f803e6139e00f98188803e6167200f983f1803e60d8600f98184803e6064a00f9819b803e60b3a00f98151803e6063a00f98185803e609f600f98444803e60bfe00f98387803e6023200f98302803e6088600f984f9803e6131e00f98303803e60c9600f9835f803e60b6a00f98094803e6092a00f98242803e608da00f98249803e6090200f9807c804ae0ff2012b80838167a025309f30094c1114025308a70094c0cdc025309ed0094c2e4c0253049d0094c15d40253049b0094c127c025306430094c15ec025308a10094c182c0253015b044b4047608c6011d843c827b202330001008cc2944023307e3008cc1b0c023305f1008cc0cdc023305ad008cc16bc023305ed008cc282402330879008cc26cc02330477008cc24bc023307f9008cc1afc02330491008cc1324023304cb008cc10c40233064b008cc054c023305b5008cc05540b41006b8528801ae0002006b859c801ae0fc6006b8361801ae0612006b8192801ae0be2006b819b801ae0a5a006b8214801ae074e006b8492801ae0842006b821c801ae0c96006b8302801ae1412006b8386801ae0aee006b82da801ae0bda006b82de801ae1366006b8222801ae0c7e006b8584801ae00d60119814d8046600ea011981518046600f20119811b804660b420119835f8109a02230a510088c0004022309d10088c0c24022306030088c0c94022305f10088c0cdc022303390088c0be4022307770088c044c022304e90088c03cc022300fb0088c0444023302d5008cc135c023304d3008cc0a1c023308af008cc17dc02330237008cc043c023305ff008cc1864023302a3008cc24f402330615008cc0c8c0233054f008cc141c0233054b008cc10a4023303a7008cc249402330421008cc10e402330341008cc1844023307f1008cc181402330a09008cc1d0402330949008cc10d4023305ed008cc16f40233060d008cc257402330163008cc21e4023309b3008cc11140233064b008cc18b40233063f008cc15dc0233003f008cc01b402330a7d008cc0c54023300f5008cc1a24023306f7008cc1d2414cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x19807480066022200198043800660be20019819c8006609d20019816a8006601e600198143800660f060019807d800660bee0019830c800660c2e0019830a800660c22001984a4800660c1a0019803580066139e0019818880066127a0019859c800660fc6001983618006609a60019826a8006601660019818480066064a0019802c8006605b60019827d80066035e00198151800660b0600198474800660646001982a380066063a0019813a800660032005f83098017e0c0a005f84c78017e0c96005f82bb8017e0b6a005f80528017e0d12005f80338017e14f6005f83a98017e0eb6005f81058017e0ca2005f81778017e0db2005f80028017e00be006580328008200cf06190033c185c00cf03050033c1d2c00cf06ff0033c186c00cf05ff0033c1e7400cf006704e3402960be200a5808e80296131e00a5859c80296066e00a5838580296110e00a58052802a6096200a98255802a60aea00a982cf802a60ce200a9803d82b62014b031f0052c17c4014b03370052c2914014b04890052c1274014b04a10052c127c014b08a10052c228c0859005980008016613a200598112801660c320059830a801660c22005984a4801660c1a005983f1801660d86005983c180166050e005982f88016606720059826a8016609a20059826b8016600060059819280166111200598054801660a8e005982a4801660b3a0059815180166063a0059813a8016606160059827b80166046e005983098016600b2) (ReplayFast.packedGroup 0 0x1980008006614a2001983018006613a20019801a800660006))))
def a11 : List (Nat × Nat) := [(12,0xf1067032012008002700b0044020), (44,0x19202000f907883ac1b60d6067032015a090046021c10002f0160088040004), (48,0x2e802a014209d034014005e0290120088040011), (53,0x15f82000fe07983c41d80e606703341600ae048013805e006), (67,0x1a701e20e606b833819a0ae0480200058022), (82,0xd625a607f03ac1ac0ce057027010e080037016809c04c01800bc04402000f807401c00c), (124,0x17401fc0fa07003701b60d6067032817409e04e021c044004), (136,0x4001fc0f107303381900af0400138058022), (148,0xd8a0fe07c03981ac0ce05702000b405502700c005e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f849c8017e0c96005f813d8017e0f06005f80d58017e1662005f83068017e00d6005f84448017e1292005f83588017e0606005f83b38017e0e0e005f83b08017e0c22005f85028017e1286005f832b8017e0222005f83198017e0c2a005f82c58017e01be005f80b08017e13ea005f85bb8017e13ee005f80ba8017e0072005f80408017e02fe0096801ac2944006b0563001ac1664006b0337001ac0ce4006b0485001ac1244006b0b93001ac1104006b057f001ac188c006b067f001ac200c006b021d001ac2154006b064b001ac24e4006b060d001ac2524006b09fd001ac1e0c006b027d001ac1c1c006b01a9001ac07f4041100258000800960be20025819b800960c060025801a8009610460025840280096004a005f82fb8017e0c3a005f84678017e1316005f83028017e1726005f84f98017e124a005f84f68017e0c82005f82228017e0aea06388012c0004004b0a510012c17c4004b03390012c0cdc004b00350012c0874004b08050012c2344004b00030012c1864004b06150012c1844004b0025002fc10e400bf0343002fc18d400bf0437002fc10b400bf03ad002fc24f400bf0643002fc17e400bf094d002fc0c7c0d1d002585288009600020025800180096006a0025802f800960e560025839980096066a0025830c800960c2a0025830880096129200258306800960be20025819c80096066e0025810e8009609de0025827580096100a002584118009609c60025805a8009616720025830b800960fc600258386800960d860025807080096127a002580128032e085200cb81d38032e084e00cb850f8032e019600e783258039e0d7e00e782de8039e0bea00e782da8039e088a00e7822a8039e089e00e7800d8039e161200e7803c824ca01c30a510070c017c01c3072f0070c1cac01c307330070c1cec01c307370070c1cd401c303350070c186401c306150070c184401c309490070c183401c305fb0070c1e0c01c305f10070c0ce401c303370070c087401c309390070c13bc01c304eb0070c208c01c304e30070c0c9401c3052d0070c07f401c3027d0070c273c01c302a50070c082401c3022b0070c0c8c01c305450070c0b6c01c304db0070c06a401c304d90070c173401c308e90070c17fc01c306c10070c1e7401c300e70070c111401c300670070c18cc01c3016300704039e000200e785288039e0be200e784f98039e015200e785308039e106600e784628039e10ee00e78325817d201c30a510070c186401c306150070c184401c308e90070c17c401c308230070c273c01c303110070c138c01c304450070c181c01c300670070c038c01c3060b0070c272c01c302450070c0c5401c3025f0070c1f1401c307c30070c29ec01c307190070c186c01c301c10328402d60c3200b5830a802d60bf600b583c1802d6064a00b5817c802d6152200b5805a80386052200e1813e80a92016b0a51005ac0004016b0619005ac1854016b0611005ac17c4016b0337005ac24f4016b0507005ac0094016b0429005ac0e9c016b0367005ac0d04016b0427005ac10d4016b0a1f005ac2534016b064b005ac032c016b06bf005ac0384016b095d005ac058c016b05bd005ac17d4016b0445005ac2244016b063f005ac18b4016b011b005ac039c016b0173005ac060c01f9005f85288017e0002005f830c8017e0c2a005f83088017e1292005f83068017e0bf6005f83c18017e0be2005f819c8017e066e005f810e8017e1272005f82778017e09d6005f84028017e1046005f82718017e0b1a005f82c18017e1632005f81918017e0642005f81428017e127a005f814d8017e086a005f82838017e004a005f82148017e074e005f821c8017e0682005f817c8017e12ba005f850f8017e129a005f83258017e0d96005f85488017e0b7a005f82fa8017e02c6005f83a08017e088a005f84488017e0c7e005f842a8017e0c5a005f805a8017e01ba005f80b98017e033e005f83308017e15c2005f818a8017e01ea005f83448017e12820a5e801ac0004006b0603001ac000c006b05f1001ac0ce4006b09d1001ac00d400bf00e9002fc006400bf00b3002fc17dc00bf0619002fc185400bf0611002fc17ec00bf0949002fc183400bf005f0095c044c025704e90095c135c025704d30095c043c0257093d0095c153c0257054b0095c10e4025707f10095c1b2c086900b38301802ce116600fa802fc000400bf0b39002fc006400bf00e9002fc00d400bf09d1002fc0c2400bf0003002fc17c400bf0339002fc017c0167093d0059c0c7c016701190059c1114016700670059c18d4016701110059c1cf4016706070059c08dc0167024f0059c0474016700f30059c1d840165011d8288804760a16026e808cc2944023305f1008cc0cdc023309f3008cc02a40233082d008cc23ac023305ad008cc16bc023305ed008cc24e402330a09008cc25fc023309b3008cc0b64023308c5008cc22f40ced005f82828017e0a0e005e8088c18d4022306cb0319402ce000200b383c1802ce13a200b38184802ce0be200b38035802ce00be00b38283802ce127a00b38054802ce088a00b38033802ce163a06348054c17c4015309f30054c1814015305ad0054c17b401530a090054c21e40c55006b8000801ae14a2006b8282801ae11d6006b849e801ae164609388033c000400cf08a70033c217400cf04af03214019614a2006581708276200c3006103094017e0002005f85288017e13a2005f82f88017e0672005f82748017e01e6005f84e78017e05aa005f81438017e0f06005f80358104200330001000cc2944003300e9000cc00d4003309d1000cc180c00330003000cc17c400330339000cc044400330b39000cc021c003304e9000cc03cc003300fb000cc0b5400330287000cc1e0c003305f7000cc186400330615000cc185c00330611000cc25240033060d000cc1f8c0033006b000cc273c00330019002fc0bb400bf06bb002fc1b0400bf0689002fc195400bf01d1002fc093400bf01af002fc1c1c03c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9cf005ac1104016b02d9005ac0c44016b098f005ac27b4016b0881005ac1254016b046f005ac1214016b0493005ac19dc016b0073005ac17d4016b0127005ac0a1c016b0783005ac06ac016b064b005ac193c016b02a7005ac1f54016b060d005ac0cd4016b0737005ac1ccc016b0633005ac2524016b0209005ac181c016b015f005ac1844016b01f5005ac1afc016b00eb005ac281c016b070d02db4017e0002005f85288017e00ce005f831a8017e0aca005f82b18017e1406005f819c8017e127a005f801a8017e0c82005f831c8017e08e2005f82368017e096e005f84678017e0882005f84c78017e14b2005f85198017e1046005f84758017e0a2a005f828b8017e105e005f84e88017e00e6) (ReplayFast.packedGroup 2 0x2d60f0600b58192802d6054a00b58104802d603ea029a802fc000400bf0a51002fc111400bf0339002fc0cdc00bf00ab002fc159400bf0563002fc166400bf0325002fc280c00bf060f002fc019c00bf0635002fc017c016b0805005ac21fc016b053b005ac14e4016b0223005ac2744016b0623005ac24e4016b))))
def a12 : List (Nat × Nat) := [(12,0x7883381900900400138058022), (18,0x1e20ce0480138058022), (26,0x339871c1e20eb039813c058022), (47,0xdde6730e383f81e40f1048013c058022), (48,0x2fc17401500a104e81a00a002f0120088040011), (50,0x2d0130095), (51,0x1da8e060f2), (53,0x71c1cc0d706682f01600ad), (84,0x6ee06b033809c04c), (89,0x339833819004e), (90,0x1fc0f107603a81d00e606803381780ad046022c0dc02c), (136,0x3b583f81f8081), (140,0x1bb819c06a0270130044004), (142,0x4001c20dc06b834018e060)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93d0010c24a400430021002ec0cd400bb0111002ec1d84163900218528800860c6a0021830c800860c2a002182fd80086021e0021830b80086025a0021838680086050e002182578008608da00218336800860c22002184a4800860c1a002183258008608e2002182fa80086110200218256800860c9a0021848c800860f060021805b800860bfe002183b28008603f6002184448008605b6002180d78008611d2002183608008600b6002183448008601ee0021844380086155e002184b9800860042005d83cd82c9200430a510010c03dc0043012d0010c1c34004304af0010c11b40043066b0010c2204004306190010c1854004306110010c25240043060d0010c19340043064b0010c2464004300790010c174c004307cb0010c11640043002100c34016e0dfe005b80eb8173200430a510010c1864004306150010c1844004309490010c18340043064d0010c192c004309190010c26ac004307a10010c008400b7008d002dc017400b500798528801e6025a00798386801e608da00798257801e6129200798306801e60c9a00798325801e612320079803e801e6014e0079803c802e60dca00b98350802e6004200b98348802e6018e00b980c3802e60bc600b982ee802e60d0600b98344802e613ae00b980eb82c3a016f0635005bc04b4016f070d005bc26ec016f0191005bc02dc0173032f005cc058c01730633005cc1cac0173024b04c9402de0c6a00b78096802de0e1a00b78236802de132200b784c4802de11e200b7818a802de0d1200b782f1802de0e6600b7837b802de046e05848036c294400db00010036c123400db048f0036c0c4400db06410036c192c00db09cf0036c20bc00db04710576400fe14a2003f8000800fe00be003f82fb800fe0c32003f830a800fe0c22003f84a4800fe0c1a003f82fd800fe0f06003f82f8800fe0672003f819b800fe004a003f8055800fe0ac6003f82cc800fe0006003f8501800fe0c1e003f8282800fe0a0e003f8573800fe0162003f805a800fe088a003f856f800fe00da003f856e800fe08e2003f8235800fe096a003f825b800fe146a003f81dc800fe0d96003f8025800fe0ba2003f8316800fe0c96003f84e8800fe02c2003f82bb800fe050e003f805c800fe016e003f8209800fe115e003f8548800fe12ba003f83a0800fe007e00c384dc8030e02ee00c3848f8030e02fe00c384d880252016f0505005bc141c016f0a35005bc1744016f03b9005bc14b4016f052b005bc0c94016f02f9005bc04b4016f029b005bc032c016f030b005bc031c016f02a3005bc1ccc087900b58528802d60a0e00b58282802d6123600b582de802d60c5200b582d6802d613ca00b58247802d60c96097a8036c000400db005f0036c17dc00db06190036c185400db05fb0036c02c400db06110036c252400db060d0036c2b9c00db052d0036c14ac00db05f10036c009400db05650036c158c00db00030036c0ce400db0adf0036c1a5c00db086b0036c18fc00db06310036c044400db06330036c057c00db006d005ac2a44016b05ff005ac1c34016b06c3005ac0054016b0765005ac02d4016f018f005bc0644016f05d3005bc0bd4016f0adb005bc22b4016f02e7005bc1bfc016f07c70344402d614a200b582ff802d6152200b58283802d60a0a00b5830c802d60c2a00b58308802d6131200b58412802d611e200b58344802d6102e00b5818a802d601e200b5837f802d603aa00b58314802d6127200b58303802d60dee0a668036c294400db00b10036c18cc00db015f0036c044400db05070036c141400db06190036c185400db06110036c252400db060d0036c0c0400db07410036c01b4016b06c9005ac2ce4016b0617005ac1b0c016b0015005ac01a4016b05d3005ac027c016b017d005ac0644016b0b43005ac177c016b0825005ac192c016b05d104bd402c60a9600b182a7802c60e5607f08036c05b400db07410036c0be400db08af0036c141c00db05050036c186400db06150036c184400db09490036c183400db05f10036c158c00db03390036c18cc00db095d0036c01b4016306290058c18b4016305b10058c02c4016b0989005ac2644016b0689005ac0c54016b00eb005ac1d24016b0607005ac1ccc016b06f7005ac299c016b0b05005ac13ac016b04ed02c3402c614a200b180c9802c6033e00b182ef802c612f600b18325802c608be00b182308025a00db0a510036c05b400db07410036c0be400db08af0036c252400db060d0036c1e0c00db05f10036c0ce400db03370036c02ac00db05990036c120c00db048f0036c03c400db00b70036c23cc00db064b0036c063c00db01930036c065c00db019f0036c246400db00bd0036c0c2c00db05e70036c031c00db00c30036c246c00db09f90036c181c00db00b10036c133c00db006d005ac29f4016b0b3d005ac0b9c016b0039005ac1a24016b091f005ac1d24016b070302f2401b605f2006d8457801b60a0e006d84a4801b60c1a006d817a801b600da00b5857182b92016307330058c17c4016303390058c2c14016305f50058c13b4016304ef0058c160c016303210058c05cc016303130058c037c016302690058c1be40675005f80008017e14a2005f82f88017e004a005f82b28017e0ac6005f82cc8017e0006005f85018017e0c1e005f819b8017e0672005f84638017e11da005f82228017e00be00b18282802c60a0e00b18295802c60a5a00b1848b802c615be00b1852c802c60ba200b1843a802c60c5a00b18220802c60afe00b18311802c60cfe00b18467802c609d600b18277802c6043a00b18401802c6145a00b18058802d60d2e00b58435802d60c7e00b5849c802d60c9600b58061802d60c6200b580b5802d60c1a00b584a4802d60c2200b584fe802d60c2a00b580d4802d60e0e00b5805a80376064200dd814280376022200dd83198037601ba00e1806580386140e00e184578038613ea00e183648038611e600e180cf805ca01970a510065c2094019708f90065c065c0179) (ReplayFast.packedGroup 3 0x919003cc186400f30615003cc184400f30949003cc183400f30339003cc0cdc00f300ab003cc135c00f304d1003cc087400f3010f003cc274400f30b39003cc185c00f30929003cc15dc00f3070d003cc172c00f3018f003cc064400f305d3003cc26b400f302f5003cc116400f30765003cc016c00f307c70344401760c6a005d819a801760222005d83b082c7200430a510010c0004004306190010c1854004306110010c25240043060d0010c192c0043006d0010c019c004306350010c17ec004303390010c0cdc004300ab0010c1594004305630010c11c400430a350010c20bc004308030010c17d40043062b0010c18b4004309d10010c135c0043087f0010c1344004304d50010c134c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f10053c0ce4014f03370053c02ac014f05650053c14a4014f027d0053c18e4014f06410053c0234014f04d30053c0874014f00790053c2744014f03350053c0444014f06cb0053c0af4014f024b04c9402360002008d829480236064a008d82f8802360672008d8274802360bea008d82758023609de008d859980236052202a4803cc000400f3) (ReplayFast.packedGroup 0 0x53c0004014f05030053c019c014f06350053c1e0c014f))))
def a13 : List (Nat × Nat) := [(16,0x381992038e0fe07903c412006502780b0044012), (31,0x1e60f10670240058022), (45,0x1d60db05e02ec15409f), (46,0x3b59bbc1fc0f1075836c15a081), (47,0xce60f10670240058022), (54,0xe0657e0e383c80b604f), (60,0x1920aa81c707883ac1b60ad047021c10007f039813c044011), (70,0x55407883b01d60d606702c010c006), (83,0xe066482aa03f81e40f1075836c19c0ad032013c044011), (88,0x7e83cc1e20ad), (90,0x6ee2bf03cc19c056), (101,0xb000fe067024010007f03d01b80bc050027812805e012)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15822f80056002a0045849e80116100a0045843f801160a760045829c801161636004584e8801160c420045849c801160b3a004583ea801160bfe004581438011603560045846e80116066a0045839b801160e66004583198011602c600458104801160c0e004583648011605ea004580fa8011601d60045846d8185a002b0a51000ac0004002b003f000ac0084002b0491000ac1904002b005f000ac17dc002b0619000ac1854002b0611000ac2524002b060d000ac1124002b07e3000ac000c002b0067000ac18d4002b05fb000ac17c4002b0025000ac1594002b0337000ac0ce4002b0529000ac18e4002b05af000ac2374002b006d000ac23ac002b04d7000ac1344002b04d5000ac134c002b021d000ac273c002b010f000ac2744002b0617000ac24ac002b00a7000ac0114002b00150023c0c54008f00f70023c03ac008f06890023c0ebc008f06f70023c08dc1455004584a48011605da0045835d801160d8200458344801160caa0045838380116035e004581268011603a201e2800ac0004002b0a51000ac000c002b0025000ac017c002b05f7000ac00fc002b0067000ac0084002b0449000ac1864002b0615000ac1844002b0949000ac1834002b07e3000ac14a4002b0491000ac1904002b05f1000ac1594002b0639000ac16bc002b08dd000ac01b4002b08eb000ac0ce4002b04d7000ac1354002b04d3000ac17ec002b010f000ac185c002b04d1000ac0cdc002b021d000ac2744002b092b000ac029c002b00150022c273c008b02250022c11ac008b027d0022c1174008b045f0022c116c008b07830022c0c94008b00470022c0c5c008b02470022c08dc008b02a30022c08b4008b05450022c0b6c008b01af0022c1ecc008b08e90022c18cc008b079b0022c011400b30057002cc1a7400b306f702f04011e0002004785288011e0be20047819c8011e00da0047826b8011e00be004782fb8011e0c320047830a8011e0c22004784a48011e0c1a004780108011e0892004782698011e09a2004784758011e004a0047819b8011e043a004784e88011e1256004782fd8011e021e0047830b8011e00060047801f8011e00ce004782488011e0c82004782b28011e0a520047831c8011e0b5e0047846e8011e139e0047802e8011e09aa0047813e8011e0fc6004782308011e08be0047822d8011e0c6a004783c18011e0c0e004780638011e0172004783448011e01320047853d8011e0e860047837f8011e0bfe0047802c8011e05ea004781048011e05b6004780d78011e0fb6004784748011e008e00c383ce8175200b30001002cc294400b3005f002cc17dc00b30619002cc185400b30611002cc000c00b30025002cc17ec00b30783002cc00fc00b30067002cc18d400b30021002cc117c00b30449002cc252400b3060d002cc1f8c00b3027d002cc01b400b305f1002cc23ac00b309cf002cc124400b30641002cc159400b30529002cc18e400b305af002cc237400b3005d002cc0ce400b304d7002cc134c00b3010f002cc185c00b304d1002cc0cdc00b3021d002cc274400b3092b002cc181c00b300b9002cc1a2400b304d5002cc116c00b30461002cc031c00b30099002cc29ec00b3074b002cc186c00b300a7002cc005400b3012d002cc1c3400b307c9002cc2aac00b30191002cc0b6c00b30187002cc01640187014b03054026614a20099800a80266025a00998386802660c320099830a802660bf600998308802660e06009984748026601860099817a8026603f6009983e4802660bfe0099804f802660f3a00988061c2944018706190061c1854018706110061c1c0c018708e90061c1d4c018705fb0061c08240187005b0061c0b6c018705ff0061c1f6c0187079d0061c011c008900b98000802e614a200b98063802e6002a00b98096802e60e1a00b982f8802e6067200b9819b802e6043a00b984e8802e6044a00b98475802e6129200b98306802e605d600b984b9802e60f8e00b98420802e6065e00b98029802e600fa00b982e7802e60d4200b982e9802e6062600b9816d802e605ea00b98444802e6041200b98383803e2014f0a510053c0054014f06350053c04b4014f070d0053c273c014f06190053c1854014f06110053c2524014f060d0053c1ad4014f07350053c1cec014f07330053c1cbc014f0a7b0053c181c014f05550053c182c014f06890053c1afc014f00eb0053c1724014f0aaf0053c1e8c014f014b030d401b60002006d8528801b60042006d801f801b60922006d8320801b60be2006d8012801b60aca006d8294801b60c72006d82d7801b611ba006d802f801b60bee006d830c801b60c2a006d82fd801b604fa006d8308801b61292006d8306801b60892006d83f1801b60006006d8033801b60c6a006d83c1801b6064a006d819c801b61272006d80fe801b600da00a782758029e09de00a7858c8029e054a00a7839b8029e0e6600a783958029e052200a781048029e0c0e00a783198029e0c2e00a7816d8029e035200a7835f8029e01d600a780638029e11d200a7846a8029e01fe07da8036c000400db00210036c263c00db04410036c00fc00db00670036c017c00db05f70036c186400db06150036c17ec00db07830036c000c00db05f10036c0ce400db09d10036c13a400db00770036c01ac00db01130036c1d8400db011100434008614a200218000800860be2002180128008600be002182fb800860c320021830a800860c22002184a4800860c1a0021801f8008600da002182fd8008606720021819b800860156002182b2800860ac600218001800860c9a0021832580086004200a7805b8029e127a00a7831c8029e063e00a78053802e60c8200b9851c802e6090a00b985c9802e6104600b98475802e6105e00b98220802e613a200b9803b802e602260b32805bc2944016f0001005bc1e0c016f0325005bc0ce4016f0805005bc21fc016f053b005bc14e4016f053f005bc2744016f0939005bc17d4016f059d005bc2ccc016f0735005bc07d4111d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f70023c1864008f06150023c1844008f09490023c1834008f04450023c2374008f064d0023c031c008f06bf0023c192c008f09190023c2744008f03090023c00fc008f03390023c0cdc008f00ab0023c17ec008f00210023c24f4008f031f0023c27cc008f04410023c1594008f05630023c0be4008f012d0023c2ce4008f00870023c17d4008f05770023c273c008f062b0023c134c008f0a350023c01e4008f008f0023c03fc008f010d0023c1a84008f0457005e401160002004585288011600060045831a8011600be004582fb801160c320045830a801160c22004584a4801160c1a0045800a80116088a004582f880116004a004582cc801160c420045846e801160c9a0045835f801160c960045848c8011613a20045801f8011606720045819b801160156004582fd8011600420045849e8011613e600458220801160f06004582b1801160d6a0045839a801160e6e0045839d801160e5e004580728011600d6004582aa801160c160045826b8011609a20045826a8011609a6004584e7801160c56004584af801160b920045853d8011613ca0045830b801160c36004583448011612560045838680116025a004580a580116155e07a28010c2944004308050010c02dc004306210010c23740c95001580008005614a20015801f8005600be001582fb800560c320015830a800560bf6001583c1800560be200158012800560b320015800180056064a0015819c8005600ce0015831a800560042) (ReplayFast.packedGroup 1 0x23c0004008f0a510023c0054008f05f10023c0094008f05990023c1884008f0a470023c1824008f073d0023c017c008f))))
def a14 : List (Nat × Nat) := [(10,0xe060f10670240058022), (16,0x37715f838e0f107382b4090006), (34,0xed610107883381900900308178058022), (35,0x1e20e0067032012007f02f00bc058022)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5630046c1594011b0a590046c200c011b04410046c192c011b08cf0046c12440ff1008b85288022e0002008b84fe8022e1272008b816c8022e0be2008b819b8022e0672008b81fb8022e07fa008b81c88022e07f6008b84a68022e0cf6008b843b8284a00db00010036c294400db04e30036c005400db05f10036c208c00db00210036c273c00db0a5d0036c0c4400db08050036c24f400db031f0036c0ce400db04f10036c13ac00db03370036c087400db09390036c1f9c00db02d90036c0b7c00db0a630036c069400db078b0036c07f400db01bb0036c1f9400db02090036c06c400db04dd0036c1d1c00db02ed0036c1bd400db05410036c2ce400db09710036c01b4011706030045c01e4011700870045c17d40117064b0045c1834011709490045c1844011706150045c1864011705f70045c18740117061f0045c233c0117098b0045c1814011708550045c2e4c01170575033b4021e00020087819b8021e0672008784488021e015a0087842a8021e148a0a3c803cc000400f3048b003cc263c00f30855051e401b60002006d8528801b61672006d819c801b609d6006d8278801b61606006d8402801b61046006d8183801b609c6006d816f801b60ac6006d82b2801b614b2006d8401801b610aa006d8220801b60c3e006d8300801b60bee006d830c801b60bfe006d830a801b60c2e006d8387801b60c22006d841e801b60e12006d8092801b61292006d8474801b60066006d8306801b60c96006d8248801b608ba006d8243801b611ba006d85cc801b60cf2006d8303801b6026e006d8259801b60e9e006d8062804c200430a510010c17c4004303390010c0cdc0043021d0010c24e4004304f10010c13ac004300590010c1e2c004307e50010c1cec004100598528801660be2005984118016613fa005985858016607fe005981ca80166129200598401801660c1a064a8010c2944004300010010c14b4004305070010c17c4004303390010c13c4004304eb0010c0cdc0043021d0010c24e4004307e70010c208c004304e30010c0b7c004300150010c1d54004306f50010c1c1400430b750010c201c00430021002cc069400b301bb002cc137c00b30209002cc0c840519002182f8800860116002181ff800860ac60854800ac0004002b0a51000ac17c4002b0337000ac0ce4002b00150010c0b7c004307870010c008400b300590036c208c00db08050036c13ac00db04f10036c087400db093d0036c24e400db054d0036c153c00db05070036c1f9400db073b0036c1d1c00db07570036c1bd400db07050036c2bfc00db03230036c017c00db0a5b0036c0a6c00db01b10036c249c00db01a50036c022c00db03ff0036c158c10a9005f818a8098200b30001002cc008400b30015002cc1e1c00b302df002cc17c400b30339002cc274400b3023b002cc00d400b301ad002cc0a1c00b30045002cc24f400b30b05002cc134400b304d300dd40116064a0045829d801160a7202a4801ac0004006b05f1001ac0cdc006b0339001ac17ec006b0615001ac1864006b05f7001ac02cc006b0073001ac23b4006b0471001ac2c2c006b033f001ac1114006b0223034c4008600020021800a800860be200218294800860a5a00218010800d6007e003582fd800d60c2a0035830c800d60bee00358059800d6006a004582b28011600e600458476801160c8200458238801160c720444801fc0004007f05f1001fc0084007f09d1001fc08ec007f0529001fc1e1c007f02df001fc0c94007f027d001fc06b4007f003f0022c2bf4008b05830022c151c008b02090022c154c008b07530022c1d9c008b01b50022c07b40075003f816f800fe0be2003f819c800fe0e76003f8580801da00430a510010c1e1c004303370010c0ce4004304eb0010c13c40043021d0010c2c64004309390010c1cec0fc9001580008005614a200158192800560be20015819b80056067200158012800560b32001582b1800560aca001580558005600be001582fb800560c320015830a800560c22001582fd800561292001583c1800560c1a0015801f80056002a002182228008600420045849e80116063e0045813e80116008a005984118016609d60059827780166043a0059858c801660c4e0059831580166054a0059849c80166011a0059839b801660e66005984f280166146a005982a3801660c960059832480166041200598304801660922005982438016605b6005980d4801660d7e0059833c80166106608e88022c2944008b00010022c017c008b05f70022c1864008b06150022c17ec008b003f0022c17c4008b00250022c1664008b03390022c0cdc008b00ab0022c1844008b09490022c1834008b00150022c1114008b00210022c24f4008b027d0022c0c7c008b09f30022c1104008b05650022c158c008b00030022c0c94008b09d10022c1884008b03090022c291c008b08dd0022c1934008b064b0022c0164008b0b390022c20bc008b09cf0022c18ac008b0a350022c27e4008b05f90022c1214008b06370022c190c008b06730022c18d4008b011f0022c0174008b06090022c03ac0089005d852880176092e005d824a80176044a005d81848017604fa005d83c180176064a005d839980176048e005d811b801760546005d8116801760a8a005d816d80176035e005d83d98017611d2005d8088801760c66005d83cd80176123a005d80bd805c200b30001002cc274400b3027d002cc1e0c00b305f1002cc0ce400b30047002cc023400b3007700894011e09ae004782698043a008b00010022c2944008b00150022c17c4008b00250022c1664008b06210022c291c008b06090022c017c008b05f70022c1864008b06150022c1844008b09490022c1834008b04450022c2374008b064b0022c2744008b05fb0022c00fc008b03390022c0cdc008b00ab0022c0084008b093d0022c09f4008b09f30022c1104008b07830022c000c008b06350022c0114008f0047002cc185c00b30113002cc023400b304d7002cc134c021d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f1001cc0ce400730337001cc02ac00730565001cc158c00730599001cc1e2c007309d1001cc06b400730309001cc0b7c00730a03001cc1414007308eb001cc145400730517001cc088c0073006b001cc2c540073093d001cc2c3400730939001cc01dc007306b1001cc1d0c00730303001cc1d9c0073031f001cc0a04007301fd001cc0b6400730091001cc250c00730553001cc162c007302ef001cc01b400730b39001cc15dc00730073001cc12dc0073008d001cc22040073064b001cc183400730657001cc252400730611001cc185400730a05001cc1864007309f5001cc27dc00730b77001cc020400730721001cc17dc007300390042c0214012f08ed004bc0284012f0445004bc025c01330067004cc05bc0c69008d825b8023608b6008d823080236076e008d81cf802360732008d81dd802360106008d838480236027a07d28039c01cc011b04850046c12440bd50073833b801ce090e06788036c000400db02df0036c06c4125900358000800d60be2003582fd800d6006a006d830a801b60a5a006d830c801b60bee006d8059801b600e6006d8476801b608e2006d8585801b6067a006d8222801b60c820aec8010c2944004300010010c17c4004303370010c0ce4004303070010c208c004308050010c0874004300210036c24f400db09cf0036c0c7c00db03110036c01b4011b05fb0046c27f4011b0b0b0046c1854011b09490046c1864011b060d0046c17dc011b08c70046c022c011b) (ReplayFast.packedGroup 0 0x730001001cc29440073))))
def a15 : List (Nat × Nat) := [(10,0x788338058022), (16,0xce0648244058022), (26,0xce06402b0058022), (28,0x78035c19c0c8056824409e022), (31,0x1e20eb06702b412202c), (34,0x1e20ec073834018e0b0), (35,0x1e20eb06382bc15a087), (44,0x1e60ce06482b0058022), (46,0x3b597401fc0f107583841b60cd05681b00aa011), (47,0x1c00df06d035819c09e), (54,0x3b01d60af056824411808b), (57,0x6a0330190098048011002800c004), (60,0xcc04e0138044013), (67,0x1c7075835819809c02d0138044007), (69,0x3c819c0ac04301a80b404e02400b0044004), (70,0xfe07802d015c06502780f0048013)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81448003e09ea000f827c8003e0642000f800a8003e0072000f82f88003e0b32000f83108003e0672000f819b8003e0156000f82b18003e0f16000f80d68003e05be000f85018003e1272000f85828003e09d2000f82fa8003e05b2000f84e78003e0a76000f829c8003e0a7e000f81888003e013e000f82228003e00ce000f84778003e0c66000f8007801060372004180dd801060d660041839d801060e8e0041837a801060eb20041816b801060c0e004182ed80106018a004181798010603e200418177801060406004180f3801060346004180ec801060a3e00418290801060b520041803d8010600d200418308801060f3608e88007c0004001f0a510007c1b14001f09d10007c0c24001f02df0007c280c001f02dd0007c25f4001f00510007c1864001f05f70007c188c001f04410007c263c001f09ed0007c198c001f064b0007c2834001f04990007c1254001f04970007c003c008306570020c1e040083079b0020c01040143017b00b84014614a200518362801460c2a0051830b801460c220051838480146024a005184a48014611d200518344801460c1a005183c0801460f3600518385801460c960051822f8014608ba005182438014600a200a1802b80286026e00a182ea802860b3600a183338003a013f0a51004fc2924013f08dd004fc17dc013f064b004fc1864013f060d004fc1854013f061104a4402660f0209c4804bc0004012f078b004bc2744012f01ad004bc0b7c012f05f1004bc0ce4012f0705004bc2c34012f07dd05824005e0002001785288005e0102001780108005e006a001783c58005e13a2001780d68005e05be001782f88005e06720017800b8025e0602009783b28025e0412009780fc8025e1272009783ee8025e10fe009783a38025e0eae0097849e8025e0b8e009782838025e05ce01da800bc0004002f0a51000bc0054002f0021000bc00d4002f0039000bc17c4002f0339000bc0cdc002f00ab000bc1e2c002f09d1000bc06b4002f02df000bc005c012f0209004bc154c012f06b1004bc1cdc012f0743004bc1d4c012f0303004bc1d9c012f0761004bc0bbc012f07dd004bc00ec012f0939004bc2c14012f04e9004bc17d4012f02f3004bc0b64012f09cf004bc14ec012f0539004bc14f4012f053f004bc07bc012f02d7004bc0684012f0069004bc0ccc012f0985004bc1474059900698000801a614a20069800a801a600420069801a801a60072006984e7801a6062200698040801a60be20069819c801a6066e00698055801a60aca006982b1801a60b32006984e8801a6035a00698184801a605be00698501801a6012e00698308801a60c2a00698503801a60c32006984fa801a60bee00698476801a60c4600698222801a6088200698033801a611de006984c7801a613da0069831a801a60c6600698088801a60e1200698092801a6110200698325801a6092a0069824b801a602c600698039801a60cae006984b6801a60e520069803480266022e0099849081982012f0001004bc2944012f09d1004bc0c24012f0949004bc23a4012f060d004bc1944012f064b004bc121c012f098f004bc0234012f0441004bc199c012f0623004bc003c012f05f7004bc1fa4012f0619004bc1c8c0bf9001785288005e0002001780408005e002a001780108005e006a0017801c8005e0be2001782cc8005e0c420017819c8005e066e001780558005e0aca001783c58005e13a2001780d68005e06120017816f8005e14060017817a8005e14ee0017816c8005e099e0017826f8005e0aee001785828005e002e009783ab8025e010a009780dc8025e06160097811c8025e00f6009783088025e1292009784748025e0c1a009783258025e08be009784c78025e11ba009782208025e088a009783038025e0c46009780338025e11de009783a78025e0bee0097831a8025e0c32009782ff8025e02420097830b8025e0e1e009783ce8025e0e12009785a18025e027e009780758025e14fa009783e98025e02da0072803dc294400f70001003dc273c00f70311003dc17c400f70339003dc0cdc00f700ab003dc158c00f70599003dc185400f70a07003dc186400f709f5003dc17dc00f7070f003dc231c00f708ed003dc188c00f70445003dc181c00f70441003dc019c00f708ef003dc1d3c00f7098f003dc27b400f70635003dc1c2400f70881003dc192c00f70495003dc03ac00f70843003dc20ec0cad001780008005e14a2001780108005e01020017853b8005e099e001785828005e0be20017819c8005e066e001780558005e05b2001782bb8005e05ea0017800a8005e006a0017801c8005e0ac6001782cc8005e13a2001780d68005e06120017816f8005e14060017800b801ee0c22007b830a801ee140e007b830c801ee13ea007b82fb801ee0e1e007b8476801ee0c46007b8222801ee0882007b8477801ee131e007b84f6801ee024a007b8331801ee0c96007b8506801ee15d2007b824a801ee001e007b832b801ee0f02007b8575801ee00f607ac800bc2944002f0001000bc1884002f0949000bc23a4002f0689000bc1834002f064b000bc263c002f08dd000bc1104002f0445000bc188c002f08ef000bc17dc002f0619000bc17fc002f0617000bc1c3c002f079d000bc0494002f0017004bc2d0c012f009f0575402160eae0afa8040c000401030a510040c0054010300210040c00d4010300390040c17c4010305990040c1e2c010309d10040c06b4010302df0040c0ce4010305290040c14b4010302810040c2c4c010308830040c13a401030a590040c2c34010309cf0040c1f74010304d10040c134c010304410040c08940103073b0040c1d1c010307530040c1d5c010306f50040c24b4010309270040c188c010302090040c13dc010305f70040c0bd4010305470040c1524010306190040c17fc010306150040c185c0103070f0040c1844010301250040c23a4010306890040c03e4010300170040c0ccc010302cf0040c2bac010303150040c01f41149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x20e8007c0004001f0a510007c0054001f00210007c00d4001f00390007c1e2c001f09d10007c06b4001f05f10007c0ce4001f00810007c003c008302f90020c005c008309390020c13a4008301f50020c06c40083053b0020c14fc041d001780008005e05be001782f88005e0672001783ee8005e09ae0017843f8005e09a60017839d8005e0e8e001783ab8005e0dea0017849e8005e0f4e001782a68005e0a9e001782838005e06460017802f8005e14b602a08007c0004001f00210007c00d4001f00970007c2744001f01ad0007c0b7c001f05f10007c0ce4001f00170007c13e4001f000f0020c1344008304d304934003e0002000f85288003e0042000f84e88003e006a000f804b8003e002e) (ReplayFast.packedGroup 2 0x7c0004001f00210007c00d4001f078b0007c2744001f01ad0007c0b7c001f00150007c17c4001f03390007c00e4001f000f0028c2ccc00a302f90028c010400a307dd0028c135c00a304d30028c005c00a3074703eb4010614a20041817c801060f16004182f88010606720041849c8010609d2004180fa8010603620041829d801060a7e))))
def a16 : List (Nat × Nat) := [(7,0xce048813c058022), (11,0xf0075035819c0b00578244118087), (32,0x35819c0c805782b4122086), (61,0x2fc96a0aaa0fe07903c01c00d606703201740ae04e014009e00a), (66,0x1fe0f2063827c12208e), (75,0xce06402b413a091), (76,0x1f809c04001f40f405501e007c03a01a), (79,0x3771a6caaa0c802d013c08e022)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f0019c2abc006702450019c0cbc132100298528800a60002002984e8800a6051200298319800a609f20029827e800a6064200298384800a6127200298113800a60c320029830a800a60c2200298474800a61292002983c5800a6035a0029816f800a60e1e00298019800a60052005184468014603760051841e801460d66005183ac8014605ba0051826e8014600a2006984d0801a60db206508014c000400530a510014c2744005301ad0014c1864005306150014c1844005308e90014c24e4005302270014c00cc0053070f0014c0a24005306330014c038c0053077f0014c1e6c005306c50014c13e4005304fd0014c0c84005307090014c25240053078b0014c0b7c005300290034c194400d307590034c068400d301b90034c184c00d302dd0034c25f400d304dd0034c1a2400d300510034c01a4010306d502fe401a60dae0069830d801a60da600698305801a60e1e0069818b801a60ece0069845a801a60fe600698034802060e6a0081837980206132a0081831a80206061e00818077802060246008180b182e2200d30a510034c1b4c00d306d70034c2c4400d302e30034c072400d301cb0034c085400d3021105b84014601c6005183bf801460f3600518362801460622005183d080146137a0051818a80146065e02448014c2944005302d70014c1854005306110014c23a4005302e50014c227c005305db0014c17f4005300290028c079c0fe500338528800ce05b200338173800ce0066005180d18014612fa0688801cc1c6400730147001cc1b940073018100b8400a605e600298358800a6040a01f08011c2944004700010011c00840047000f0011c02cc004705f70011c1864004700350011c009c004700410011c185c004700150011c2c14004709d10011c0c24004700a90011c1114004708ef0011c1c24004700670011c24e4004709cf0011c089c004705f10011c0ce4004704e90011c14fc0047053d0011c14e4004700970011c1854004706110011c23a4004709490011c1e2c004701ad0011c013c004706070011c1dfc0047074f0011c00e4004702090011c154c004706b10011c1cdc004703030011c1d94004707670011c17fc0047003b0011c17f40047070f0011c0bcc004701ef0011c0684004702d70011c194400470a890011c1c8c004700230014c2654005306e50014c034c005300a30014400e614a200398000800e6160a003984e8800e6061200398054800e6088a00398477800e6035a003984e7800e6127200398113800e6009e00398303800e60e9e0039804b800e60166003982fb800e60c320039830a800e60c2200398474800e60efe00398020800e60c2e00398384800e600ce00398188800e60be20039819c800e609d20039818d800e60f160039819b800e605ea003980fc800e609c20039826f800e60bfe00398387800e60f3a0039801c80146065e0051828e801460a360051811680146061600518028801a60d1200698019801a6012a0069804d801a60212006980bf801a612260069803480206057600818319802060bbe008184cb8020601c6008184b580206022e008184b4802061016067a8034c1c3c00d3074f0034c18d400d300ef0034c048c14f900518528801460c320051830b801460e120051830a8014605be00518175801460eae0051804280146161e0051859680146037a0051831a80146106a0051830d801460246005180d0801460f5206128027c0c24009f02470027c08e4045900398000800e614a200398059800e60bee0039849c800e603f2003982ff800e609be00398270800e605ea0039830c800e600820039830b800e60e1200398582800e613a200398184800e6015200398222800e600ce003984e7800e6044e00398188800e61672003982f8800e6067200398274800e605b20039830a800e60c22003984a4800e60c1a0039804b800e611d2003983c5800e6035a0039816f800e6066e00398303800e60efe003983a7800e60072004f83ab8013e010a004f80dc8013e0c6a004f81858013e09ee004f80918013e048a004f818a8013e149a004f83108013e0c0a004f84c78013e0c96004f82fa8013e1122004f822a8013e13da004f84998013e020e08f4801cc1d3c0073079d001cc1c3c0073078b001cc06b400730309001cc0b7c007305f1001cc0ce400730689001cc00cc0073004f001cc08b4007301b9001cc092c007300390028c18cc00a306350028c058c00a300ef0028c048c14f9004f81888013e0be2004f819b8013e0616004f827b8013e048a004f818a8013e04be004f80278014601c600518319801460dde09928027c00cc009f077f0027c1e74009f083b0027c237c009f01050027c0424009f08e70538400e60e76003983a382612004f00010013c2944004f00210013c003c004f00b30013c17dc004f00350013c025c004f078b0013c2744004f01ad0013c0c24004f02df0013c0054004f05f10013c0ce4004f04cf0013c23ac004f07dd0013c21fc004f04d10013c134c004f00a90013c1d1c004f07530013c1d5c004f06f50013c06ec004f04450013c181c004f04f90013c0824004f00390013c009c009f093d0027c29dc009f054f0027c141c009f05510027c0c04009f08a9010d4009e14a20027830c8009e0c2a002783088009e0f16002780d68009e0be20027819c8009e05be002783ee8009e0eae002783448009e09a2002782698009e03760027827c8009e00720027830b8009e0e16002784a48009e1672002784438009e09ee002782798009e0616002783ac8009e0ca20027837a8009e05da0027839d8009e11d6002782678009e11d2002782968009e1626002784428009e0a92002784e78009e00ce002782ff8009e03ba002783a78009e0e120027807c8009e0622002783ce8009e048a002784108009e062a002783198009e01c60027841d8009e020a002780858009e0206002780278009e0dca002780138010a00730001001cc17c400730339001cc134c007308eb001cc1e2c007302df001cc24b4002d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x33830c800ce00820033830b800ce0e160033804b800ce0c2a00338308800ce11d2003383c0800ce12720033816f800ce0f16003384e8800ce035a00338184800ce015200338303800ce0dea003380dc800ce09ba0033816e800ce036a003383cd800ce160a00338222800ce11de00338362800ce0e1200338033800ce139e00338113800ce1672003382f8800ce067200338274800ce0a52003382ff800ce0eca0033858b800ce0c6a00338091800ce006600698028801a6062a00698135801a613ba00698398801a6034200698305801a6159206128028c1c2c00a30aaf00c4400ce000200338528800ce062200338197800ce099a003380af800ce12e200338122800ce0c8200338380800ce062a0033831d800ce0c36003381d2800ce138200338325817d2005300010014c2944005300150014c0084005300270014c2c14005309d10014c0c240053000f0014c02a4005304450014c23bc005300670014c00d4005300230014c0a24005306330014c1b14005304fd0014c02cc005305f70014c1864005300410014c185c005307090014c24e4005309cf0014c089c005303110014c2ce4005305f10014c0ce4005304e90014c14fc0053053d0014c14e4005302d90014c1854005306110014c25240053060d0014c025c005308e90014c06b4005303170014c1dfc005300290019c17fc006701d90019c2c5c006701a30019c18d4006702dd0019c25f4006701230019c1c34006706890019c03bc0067) (ReplayFast.packedGroup 0 0x338528800ce000200338059800ce0bee))))
def a17 : List (Nat × Nat) := [(17,0x1d80d60670244058022), (19,0xce048821c058022), (20,0x35819c0aa0488184058022), (25,0x57e07803701ac0d0067032015a0aa04882180fa06c030013807401f), (28,0x7e02000fa079036017007c03c01a80c0040019), (39,0x3b01c20db066832812208c), (40,0x57e07f02000fe07a037017806002f010007c01c004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6930003c1194000f0a190003c17e4000f045d0003c116c000f03070003c2744000f04670003c0b94000f02ed0003c1cec000f05030003c27a4000f06f50003c091c000f06f70003c09bc000f030f0003c2754000f00070018c00b4006300550018c00c4012700950049c23bc012706450049c0e34012703870049c111401270093004dc18ac013705ef004dc290401370597031b4024e0f7a0092804ac0004012b0755004ac1cec012b0a31004ac283c012b0271049e4024e14a2009380008024e08be009381768024e0692009381a98024e11ae009384c680d32000f00070049c00240695009180008024614a2009184a58024613be0091852a80246140e00918309802461192009183c680246160e009184e8802461452009180d3824e2010f00010043c2944010f06110043c27fc010f09590503401360002004d84638013613a2004d8184801360c46004d8458801360882004d84f080136090a004d824081fe2003700c9000dc1ae4003702df000dc0b5400370121000dc1d4400370325000dc0ccc0037073f000dc03dc003706bb000dc004c00370977000dc20a400370973000dc0134003704b3000dc014c003700c1000dc04dc0037018f000dc006c010f07b10043c061c010f047d0043c1314010f04b90043c01cc010f04570043c02f4010f0221005f40206124e07e28035c000400d705070035c24f400d7031f0035c140c00d705f10035c0ce400d704e90035c0c1c00d704e30035c0cdc00d703110035c180c00d700870035c01ac010300790040c1834010309490040c1844010306150040c1864010305f70040c18740103067f0040c233c0103098b0040c1814010308550040c2e4c01030575033b401fe05c605808036c0b5c0bb1006b8528801ae00f2006b8043801ae0c9605f48034c294400d300010034c1d3c00d3093d0034c0c7c00d3032b0034c273c00d306d90034c0cb400d301150034c034c00d305550034c268c00d301510034c0afc00d303230034c057400d302790034c0c841215006385288018e085e0063852e8273a00830a510020c0004008308d10020c17c4008309950020c0adc008304310020c0ea40083042b0020c190c0083094d0020c1a3c0bf100338528800ce00020033849c800ce05b200338010800ce002a003382f8800ce066e0033819c800ce0a0a00338411800ce0a220033828a800ce0a2e00338285800ce0446003384e8800ce00ee0033849e800ce0612003380d5800ce01220033818f800ce050200338114800ce16620033846c800ce05de00338013800ce00d600338356800ce0eaa0033817d800ce0f2e003383bd800ce00460033849f800ce11fa0033859c800ce045a003382c3800ce0b9200338189800ce005200338019801060082006380598018e0232006382fb8018e088a0063830c8018e0c36006380338018e11de0063830a8018e0c2e006383888018e0e3e0063831a8018e0c22006383098018e0246006384a48018e174a006383068018e0fc6006380028018e00c60069803f801a601260069847d824ca008300010020c294400830b390020c1414008305f10020c0cdc008303390020c088c0083093d0020c0c7c008308230020c2744008303090020c145c008305150020c1664008305650020c02ac0083082f0020c01cc008304b30020c010400d305f70034c186400d3061b0034c185400d306170034c1c4400d3071f0034c184400d306130034c252400d30ba50034c183400d307af0034c192c00d30093047d40106000200418236801060a0a004182818010611660041847680106088200418222801060c0e004184f78010600ce0041847780106018a00418389801060fbe0041831a80106028a07d28019c2944006705f10019c208c00670a030019c194c006706510019c2524006706110019c1854006706190019c17dc006700b30019c22cc0067082f0019c11040067098f0325400a605ca01cc8013c0004004f05f10013c208c004f09d10013c1414004f03370013c0ce4004f02230013c24f4004f02810013c0c24004f050b0013c1444004f05030013c1d4c004f07070013c1d84004f00230013c08b4004f05870013c0c4c1399002380008008e0be2002384118008e13a20023819c8008e06160023827b8008e0b76023e8010c2944004300010010c0054004305f10010c0cdc004303390010c0084004709d10011c0c24004700350011c06b40047078b0011c003c004706030011c02cc004705f70011c1864004700270011c24e400470b050011c008c005305030014c088c0053006b0014c2c54005300e50014c24f4005307610014c17fc005300910014c0c7c005302810014c08a4005301fd0014c01b400530b390014c185c005301190014c1114005300670014c23bc005306330014c18d4005301230014c058c0053029d0014c0b0c04f1002380008008e14a2002380138008e1272002380108008e006a002383c58008e13a2002380d68008e05be002382f88008e0672002382748008e0a720023829f8008e00460029827c800a600520033826f800ce0406003380dc800ce124e00338359800ce0eb20033816b800ce0bb600338179807c2005300010014c2944005300210014c009c00530b050014c2744005303090014c003c005300a90014c1114005300670014c00d4005300230014c0a24005306330014c13e4005304fd0014c0c84005300150014c23bc005309390014c273c005302270014c0c44005300b30014c17dc005306190014c0104005306170014c2ce4005305f10014c0ce4005304e90014c14a4005306150014c1844005309490014c1834005300970014c23a40053078b0014c06b4005302df0014c00a4006706070019c1bd4006701b90019c0b740067097d0019c1374006706890019c1e04006700330034c0c0400d300690040c0cbc010301630040c091401030255031a401a60c6600698362801a60e120069803480206062a0081812a802060c6a008180918014200d303110034c091400d3026b0034c1bac0589) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d10003c0b94000f02ed0003c141c000f00070018c2674006300d10018c04040063087b0018c00ac0063038d0018c1c640063009501c74001e14a2000780008001e0622000782458001e0d260007822e8001e08960007822d8001e060e000784e88001e05ca000783aa8001e05da000783a38001e0e76000782838001e0a0600078003800c6076200318303800c60c12003181c5800c6165600318527800c6146200318507800c60c5600318033800c60db200318004800c60726003181da800c6127a00318463800c6005e00318368800c60dc60031829b800c60bee00318051800c60dca0031842c800c60c6a003184f38256a000f00010003c2944000f04910003c141c000f03110003c122c000f) (ReplayFast.packedGroup 2 0x1300010004c0b940013045d0004c116c001307550004c1cec00130a310004c0bb4001303070004c274400130a0f0004c02540013093d0004c09cc0013002b0004c0e3c001306d90004c0024005d002b8172800ae08ba002b822d800ae0e32002b806a800aa000f00010003c1174000f045b0003c0c1c000f))))
def a18 : List (Nat × Nat) := [(3,0x36c19e0a805082000e005e0280124032013), (4,0x11807903c419e0a10380124032013), (13,0x63827810e07f038813c09802200f8068022004), (16,0x670244058022), (17,0x4001e00d70688338140090), (19,0x100078035c19c0ca05e82b412008c), (20,0x1b00b8050026412c088), (21,0x2300790248080032013), (25,0x35c19c0ad0550218058022), (32,0x5d008003d81e40e806c033817008603c01a809c004), (38,0xce60e606b03200d40660320120044004), (49,0x1e00d606703300e004e), (52,0xf707903981ac0ca05501e40e206102800c0052019), (53,0xe606d83381380860270088014004), (54,0xc804c0240112086), (63,0xd604f026012e086), (64,0x15f81a008e0460220020004), (67,0x17441e40cf05f023805c028), (72,0x79033c17c0a004880b8050010), (74,0x3e41e40f10678334142070)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d0024c00340093004902ea40156000200558248801560c82005582f88015609160055824380156091e0055846e801560b56005582d780156135e0a088029c17c400a7048f0029c122c00a706930029c121c00a7044b0029c111400a706090029c237400a705ab0029c1be400a70a090029c215400a7059902f64001614a20005800080016064a0005824580016090e0005822580016091e000583aa800160e76000584f18001600a6000584a2800161462000581518001600ae0005803e8001613d20005837d8001600aa000580028020e00ce008385058020e0e7e008383858020e131a039c803ec000400fb0053003ec1d5400fb073b003ec28c400fb09e3003ec0c9400fb0945003ec0a8c00fb0057003ec00bc00fb0491003ec190400fb0331003ec123c00fb048b003ec1a4c00fb0487003ec112c00fb02ed003ec1d1c00fb0607003ec182400fb038b003ec0e4c00fb05e3003ec237400fb0067003ec1b4400fb06e3003ec187400fb05f7003ec18d400fb0111003ec216400fb0075003ec24f400fb0639003ec2c7c00fb060b003ec1b4c00fb081d003ec06540dc900758000801d6066200758088801d60c6a00758294801d60b2e00758138801d60c76007582f7801d60c16007580af801d615e20075836981f1200af0a51002bc000400af0747002bc1cec00af09e7002bc294c00af095b002bc150400af0537049e4001614a20005819280016005e000580088001613d20005837a800160dee0005837d800160df20005802a800160ed60005802b8001600ea000581a480016070a000581c18001606de0005800680016000a07ea803ac000400eb0a51003ac1d1c00eb073b003ac1cfc00eb0775003ac1c2c00eb071b003ac18d400eb0a1b003ac263400eb0a53003ac273c00eb02c101cb4015e14a2005780008015e06ee005783858015e131a0378802ac122c00ab044b002ac1be400ab0855002ac1bdc00ab0325002ac280c00ab02ed002ac015c00ab0377002ac196400ab08f7002ac015400110057837b8015e0dea005781928015e005e005781768015e0f360057802b801d611ee007581a4801d6070a007581c1801d606de00758006801d6000a07ea802bc122c00af044b002bc1be400af0855002bc1bd400af0325002bc0bb400af0055002bc015c00eb0009003ac175400eb0371003ac00340689005382458014e091e005381768014e0e76005382828014e0a9a005382a78014e0a0e005381ca8014e0766005383148014e0dc60053837a8014e0dee0053837c8014e0fde005382228014e06aa005381c48014e07020053856f8014e001a0053839f8014e0baa0053802b823da002300010008c29440023048b0008c121c0023045d0008c112c0023045b0008c123c002307550008c1d4c002302ed0008c1cec002306b30008c0bdc002300150008c278c00230b2b0008c1414002305070008c152c002305510008c245c002300b10008c21b4002306290008c231c002309f90008c18cc002304450008c17dc002305ed0008c1804002306190008c0a1c002306150008c2844002308190008c1844002302950008c185c002309490008c2b7c002301110008c1c34002300310008c1944002300430008c181c002306f50008c1bdc002306f90008c0d54002303890008c276c002303810008c1b0c002300110029c1e6c00a70a9b0029c1c8c00a7021301d04010e08960043848b8010e118e004382fb8010e0c320043830a8010e0c22004384a48010e0ca2004381838010e0a0a004381768010e0e76004383598010e062e004384668010e1512004384ce8010e007a004380808010e005603bc8018c122c0063048f0018c1414006305070018c18a4006302ed0018c1d740063075b0018c1bec006303810018c0e24006306070018c1e6c006308f70018c038c0063005704b44007e0002001f85288007e05e6001f82258007e1406001f83078007e091e001f82458007e0d26001f82248007e1742001f822e8007e0922001f822f8007e0eaa001f83a98007e05da001f83598007e005e001f81db8007e11de001f83228007e06ea001f82fc8007e088a001f83ac8007e0eba001f83ad8007e0df6001f83178007e11ba001f82d58007e106e001f842a8007e06fe001f81c38007e0762001f83238007e0c3a001f82f68007e0c02001f80668007e0bee001f830c8007e0c2a001f83088007e0062001f82cb8007e0bde001f80098007e01da001f834e8007e00a6001f802b8007e0112001f80828007e0f72001f846a8007e0bf6001f83198007e0512001f80218007e040e001f83468007e05b6001f816b8007a008704610021c117c0087045b0021c1d4c008702ed0021c1cec008702ef0021c079c008705fd0021c1c9c00870043003ac020c00eb0313003ac0ca4058d00318000800c614a20031830a800c60c220031822e800c6089200318225800c608be003183aa800c60ea600318176800c60e8e0031849e800c60c6e00318520800c60bde00318009800c601da0031834e800c600a60031803e800c6020a003183dc800c611aa003182fd800c60c660031813f800c610120031817c800c60e16003183ed800c60d8600318340800c605b60031803a800c605ea02088017c0004005f07550017c1cec005f0a310017c2884005f02730017c2744005f0a0f049e400260002000984c78002608820009839d80026128a000983aa8002614220009851880026149e000985958002613c600098004800be0bda002f833f800be11ba002f82fb800be088a002f830c800be00ce002f830a800be0c66002f8017800c6140200318309800c6141e00318139824f2005f0a510017c112c005f06190017c1854005f06110017c2524005f060d0017c0b94005f045d0017c1124005f045b0017c1d54005f02ed0017c1d1c005f06d90017c00bc006302d70018c0014006307e30018c252c006307570018c1bd4006307050018c249c006306890018c181c006308e90018c0b6c006305010018c038c006305d70018c21c41019) (ReplayFast.packedGroup 3 0x498512801260c6200498282801260a56004981dc8255a005b03250016c122c005b04870016c112c005b05f10016c0054005b06e30016c00b4009303a70024c245c009303b30024c1664009309f90024c1be40093085502f6400b600a6002d802a800b60c0e002d8000800b60922002d8320800b60be2002d84c7800b605da002d837a800b60df2002d8016801260c0a004984d78012606fa004981a880126001a0049836f801260baa0049803881702005b00010016c122c005b044b0016c1be4005b08550016c1bec005b06f50016c1244005b06410016c17c4005b03370016c1174005b045b0016c0bb4005b05af0016c17b4005b09af0016c11ec005b04770016c0d3c005b037b0016c0dcc005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10008c0014002306c70008c122c002304870008c112c002307470008c1cec002305050008c15340023054f0008c245c0023086d0008c27e4002305ed0008c010c0023075b0008c00c4002303890008c1cfc002303c10008c0a5412c50005800080016064a0005824580016091e000583aa800160e760005801680016000a00118008801261656) (ReplayFast.packedGroup 0 0x23))))
def a19 : List (Nat × Nat) := [(2,0x1e20a103e81800bc013), (4,0x2300f2078833c14207002f0130032013), (8,0x3cc1e20cf05081f40bc013), (15,0x3c819e0a905081c0030013), (22,0x1e20ce05081f40c0013), (23,0x1e40f106782a4142070), (33,0x7982841300800308178092013), (41,0x70206702840c0013), (43,0x1fe0f207683a419e0a1), (58,0x3b59d08e060fe07883a41ce0cf03e81900bc03e01e00c0052020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7470003c218c000f00130003c2374000f04450003c019c000f06350003c001c001b067f0006c17dc001b06190006c2164001b06150006c1844001b05fb0006c184c001b09490006c1b8c001b06d10006c1834001b00490006c1944001b07590006c1d74001b075b0006c1f8c001b08e90006c1a24001b00e30006c00341019004981928012605da00498004801260db20049805181b92000f0a510003c0004000f00110003c1d54000f073b0003c28c4000f09e30003c0c94000f09450003c0a8c000f00570003c004c000f08dd0003c1114000f00670003c18d4000f09cf0003c0c84000f002f0003c1244000f06410003c0014000f06c70003c0cc4000f098f0003c0bb4000f04650003c0c1c000f08cd0003c001c009309d10024c283c009300950024c18ec009309a70024c182c009301270024c057c009300cf0024c15ec009301990024c060c009309890024c265c009300310024c0db40093070301b7400c60eba003183ad80dda002700010009c2944002702ed0009c112c002700110009c122c002708630009c273c002707550009c1cec00270a310009c2cac002703250009c00bc002700050009c1b1c002704490009c117c0027061d0009c17b4002706010009c17dc002708cd0009c001c002700950009c1864002709a90009c1854002705ef0009c1844002705fb0009c25240027060d0009c1944002707590009c1d740027075b0009c1f8c002708e90009c1a24002700130018c038c104d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9450006c0a8c001b00570006c0c84001b002f0006c1244001b06410006c0014001b06c70006c0cc4001b098f0006c1104001b045f0006c116c001b06e30006c0034002706150009c1864002705f70009c18740027061f0009c233c002708dd0009c283c002704450009c18ec00270af10009c057c002708c10009c00c40027097301a34003614a2000d8248800360892000d8225800360c22000d8309800361292000d8474800360da2000d830680036142a07e28003c0004000f0a510003c0044000f07550003c1cec000f0a310003c278c000f03250003c2514000f02a30003c015c000f0b2b0003c00bc000f00050003c1b1c000f098f0003c1104000f048b0003c1124000f044b0003c0bb4000f) (ReplayFast.packedGroup 1 0x6c122c001b044b0006c1d74001b08550006c1d6c001b07590006c001c001b05950006c17bc001b00110006c1d54001b073b0006c28c4001b09e30006c0c94001b))))
def a20 : List (Nat × Nat) := [(3,0x3c41ac0cf05081f40bc013), (6,0x1e20e4067828413207f03e817805a013), (36,0xf2078833c14208002f013007c03c01800a4032013)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1500 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1500 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1500 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1500 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1500 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1500 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1500 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1500 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1500 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1500 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1500 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1500 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1500 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1500 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1500 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1500 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1500 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1500 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1500 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1500 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1500 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1500 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1500 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1500 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1500 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1500 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1500 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1500 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1500 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1500 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1500 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1500 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1500 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1500 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1500 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1500 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1500 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1500 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1500 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1500 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1500 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1500 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1500 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1500 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1500 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1500 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1500 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1500 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1500 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1500 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1500 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1500 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1500 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1500 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1500 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1500 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1500 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1500 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 55, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1500 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3767) : outRef i%2≠0 → outRef i/2<1500 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3767 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3767 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3767 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3767 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3767 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3767 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3767 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3767 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3767 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3767 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3767 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3767 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3767 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3767 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3767 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3767 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3767 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3767 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3767 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3767 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3767 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3767 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<3767 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 28, newAt (1472+i.val)<3767 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1500) : newAt i<3767 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
