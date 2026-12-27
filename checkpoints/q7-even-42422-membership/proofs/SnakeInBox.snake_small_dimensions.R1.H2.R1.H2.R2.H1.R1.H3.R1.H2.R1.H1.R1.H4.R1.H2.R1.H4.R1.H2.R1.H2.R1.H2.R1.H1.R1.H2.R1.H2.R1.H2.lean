import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s700286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15503777959) (lf 57349) (lf 57349)) (node (lf 10330573028832560971784) (lf 70926621089857) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 132504104607889) (lf 3228021) (lf 132504104607889) (lf 132504104607889)) (lf 120960038027404)) (node (node (lf 40133852274697) (lf 62129856700463) (lf 40133852274697) (lf 40133852274697)) (node (lf 15100797073) (lf 3326223) (lf 15100797073) (lf 15100797073)) (lf 106115288719529) (lf 102762974726248130400518164)) (node (node (lf 81000833945388945089052676) (lf 1135041811574325428) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1035927981531660455) (lf 3440941) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 34638307647519) (lf 136904298930329)) (node (node (lf 1140957193) (lf 68727732084829) (lf 1140957193) (lf 1140957193)) (node (lf 11611185293) (lf 3227987) (lf 11611185293) (lf 11611185293)) (lf 12027736550504854511622) (lf 123710025162911))) (node (node (node (lf 2483200005) (lf 62129453998121) (lf 2483200005) (lf 2483200005)) (node (lf 10404368998033204142090) (lf 141304224686273) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 3825639445) (lf 3506553) (lf 3825639445) (lf 3825639445)) (lf 131406606491847)) (node (node (lf 110511187370117) (lf 140203907735727) (lf 110511187370117) (lf 110511187370117)) (node (lf 1351717) (lf 3293463) (lf 1351717) (lf 1351717)) (lf 4228341787) (lf 7986733143)) (node (node (lf 112711552835717) (lf 136905775440087) (lf 112711552835717) (lf 112711552835717)) (node (lf 101716168335525) (lf 3391797) (lf 101716168335525) (lf 101716168335525)) (lf 9371810785588751548590) (lf 68725987057755)) (node (node (lf 46731190542357) (lf 2089087) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015105872015) (lf 3391835) (lf 105015105872015) (lf 105015105872015)) (lf 4899528713) (lf 141302345490653))) (node (node (node (lf 4764803079) (lf 16040943787) (lf 4764803079) (lf 4764803079)) (node (lf 1286293) (lf 3285391) (lf 1286293) (lf 1286293)) (node (lf 7986421815) (lf 3539325) (lf 7986421815) (lf 7986421815)) (lf 7584096335)) (node (node (lf 5033287691) (lf 7584194665) (lf 5033287691) (lf 5033287691)) (node (lf 125905692598437) (lf 3440925) (lf 125905692598437) (lf 125905692598437)) (lf 16980123835) (lf 1777753)) (node (node (lf 43432789794827) (lf 66527500640313) (lf 43432789794827) (lf 43432789794827)) (node (lf 32438747488267) (lf 3440961) (lf 32438747488267) (lf 32438747488267)) (lf 2105537) (lf 105181121517887267174711324)) (node (node (lf 1237015) (lf 141304358985951) (lf 1237015) (lf 1237015)) (node (lf 35737416622097) (lf 3162467) (lf 35737416622097) (lf 35737416622097)) (lf 118760746287240) (lf 1925351))) (node (node (node (lf 13356032135) (lf 68726792429645) (lf 13356032135) (lf 13356032135)) (node (lf 10551960982613777399822) (lf 3424519) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35737953558569) (lf 1638472) (lf 35737953558569) (lf 35737953558569)) (lf 12396716473472743178256)) (node (node (lf 24740152582155) (lf 68727329300565) (lf 24740152582155) (lf 24740152582155)) (node (lf 56628540153895) (lf 3211559) (lf 56628540153895) (lf 56628540153895)) (lf 1135012671697354908) (lf 66526426767385)) (node (node (lf 113811198713999) (lf 69827377979451) (lf 113811198713999) (lf 113811198713999)) (node (lf 59926403964965) (lf 3342663) (lf 59926403964965) (lf 59926403964965)) (lf 125908377215173) (lf 53332690001951)) (node (node (lf 963870386419859607) (lf 70927023841393) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 97318524526737) (lf 3457387) (lf 97318524526737) (lf 97318524526737)) (lf 51132458688525) (lf 15369543845)))) (node (node (node (node (lf 1106053) (lf 62129454243881) (lf 1106053) (lf 1106053)) (node (lf 14564139161) (lf 141304359002353) (lf 14564139161) (lf 14564139161)) (node (lf 8855301943827497287824) (lf 3162487) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7449731143)) (node (node (lf 79791760605864921497911300) (lf 69826438291503) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12953297041) (lf 3457297) (lf 12953297041) (lf 12953297041)) (lf 136901614297241) (lf 14564368533)) (node (node (lf 95117487743115) (lf 69827109511223) (lf 95117487743115) (lf 95117487743115)) (node (lf 22542605918217) (lf 3408175) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405487) (lf 6376104027)) (node (node (lf 97316511015053) (lf 14020102025499227619436) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026049810471) (lf 3391829) (lf 61026049810471) (lf 61026049810471)) (lf 127008023060679) (lf 140202699579599))) (node (node (node (lf 10000343173) (lf 108807751456828358694338600) (lf 10000343173) (lf 10000343173)) (node (lf 102265185861787) (lf 141303956119745) (lf 102265185861787) (lf 102265185861787)) (node (lf 11363716797751741415444) (lf 3195259) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1071978770998051014)) (node (node (lf 110512261177481) (lf 131407411798191) (lf 110512261177481) (lf 110512261177481)) (node (lf 29139809902597) (lf 3424537) (lf 29139809902597) (lf 29139809902597)) (lf 11585104751532957843482) (lf 103367511432038939215052822)) (node (node (lf 7527046286980976582788) (lf 140204310192311) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 101716705222821) (lf 3359031) (lf 101716705222821) (lf 101716705222821)) (lf 11806492703664705568816) (lf 68725718605853)) (node (node (lf 46731190509573) (lf 69827243728991) (lf 46731190509573) (lf 46731190509573)) (node (lf 8781442908838841073806) (lf 3277149) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 7047159881) (lf 17248821471))) (node (node (node (lf 2617434119) (lf 68727060930667) (lf 2617434119) (lf 2617434119)) (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (node (lf 93696104730989123407757334) (lf 3441023) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7583932489)) (node (node (lf 80396297311661228071944203) (lf 17181843694) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 99517413499013) (lf 3359007) (lf 99517413499013) (lf 99517413499013)) (lf 12953493677) (lf 66526426882121)) (node (node (lf 43433863536647) (lf 113643749955258445145505848) (lf 43433863536647) (lf 43433863536647)) (node (lf 10994736881380184383498) (lf 3547567) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 55530505183301) (lf 139103322218701)) (node (node (lf 30238247673863) (lf 140204578889967) (lf 30238247673863) (lf 30238247673863)) (node (lf 26941055115281) (lf 3309923) (lf 26941055115281) (lf 26941055115281)) (lf 12175256455500821782538) (lf 7852597349))) (node (node (node (lf 22541129293831) (lf 110016824881924623630630988) (lf 22541129293831) (lf 22541129293831)) (node (lf 14966579351) (lf 3211529) (lf 14966579351) (lf 14966579351)) (node (lf 66524279136297) (lf 1966192) (lf 66524279136297) (lf 66524279136297)) (lf 185823505596500)) (node (node (lf 42334217674763) (lf 13724918087123332661300) (lf 42334217674763) (lf 42334217674763)) (node (lf 56628003266567) (lf 3375401) (lf 56628003266567) (lf 56628003266567)) (lf 35738356244527) (lf 136904298930391)) (node (node (lf 113810124955783) (lf 69827243630683) (lf 113810124955783) (lf 113810124955783)) (node (lf 11068262641749675245580) (lf 3195211) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 117111747289221) (lf 69825364451407)) (node (node (lf 13745439023113) (lf 70927023808609) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849705) (lf 3260783) (lf 132503030849705) (lf 132503030849705)) (lf 7315628109) (lf 7047274567)))) (node (node (node (node (lf 1089541) (lf 66528037642341) (lf 1089541) (lf 1089541)) (node (lf 32437673631771) (lf 141304358969537) (lf 32437673631771) (lf 32437673631771)) (node (lf 483383) (lf 3277175) (lf 483383) (lf 483383)) (lf 7449731087)) (node (node (lf 110510650499207) (lf 110620845065368920025317422) (lf 110510650499207) (lf 110510650499207)) (node (lf 15100747921) (lf 3195157) (lf 15100747921) (lf 15100747921)) (lf 136901614280873) (lf 14295802005)) (node (node (lf 112711552835723) (lf 69826975162423) (lf 112711552835723) (lf 112711552835723)) (node (lf 57727112241161) (lf 3522863) (lf 57727112241161) (lf 57727112241161)) (lf 140200686117039) (lf 8255168603)) (node (node (lf 9731940489) (lf 14020102025498824900700) (lf 9731940489) (lf 9731940489)) (node (lf 91277957943850287122169894) (lf 3359063) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 118211393151111) (lf 1144037465621446814))) (node (node (node (lf 11074117765) (lf 7315742763) (lf 11074117765) (lf 11074117765)) (node (lf 51129237069837) (lf 9482770506746634698944) (lf 51129237069837) (lf 51129237069837)) (node (lf 16443187381) (lf 3309947) (lf 16443187381) (lf 16443187381)) (lf 1071978770998018190)) (node (node (lf 7379454317793767399558) (lf 140203773255855) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 55528894341157) (lf 3162395) (lf 55528894341157) (lf 55528894341157)) (lf 2056379) (lf 14564384919)) (node (node (lf 43431850270731) (lf 1144050110474928310) (lf 43431850270731) (lf 43431850270731)) (node (lf 828755251310133384) (lf 3359035) (lf 828755251310133384) (lf 828755251310133384)) (lf 1441222253865271344) (lf 68725987057741)) (node (node (lf 10182981059645284720644) (lf 69827243532351) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1450033) (lf 3318163) (lf 1450033) (lf 1450033)) (lf 119310502125765) (lf 17248821465))) (node (node (node (lf 9597689991) (lf 68726792478765) (lf 9597689991) (lf 9597689991)) (node (lf 34636696870927) (lf 3449251) (lf 34636696870927) (lf 34636696870927)) (node (lf 16577405111) (lf 1179664) (lf 16577405111) (lf 16577405111)) (lf 7583932433)) (node (node (lf 13624254603) (lf 17181843632) (lf 13624254603) (lf 13624254603)) (node (lf 810742502202318980) (lf 3490079) (lf 810742502202318980) (lf 810742502202318980)) (lf 16980123821) (lf 66526963769429)) (node (node (lf 87420906365067) (lf 1153058410315284696) (lf 87420906365067) (lf 87420906365067)) (node (lf 129204361732267) (lf 3260741) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021381) (lf 121510330736797)) (node (node (lf 47830836371463) (lf 9445881521099734106334) (lf 47830836371463) (lf 47830836371463)) (node (lf 62125695672337) (lf 3457381) (lf 62125695672337) (lf 62125695672337)) (lf 129206509478091) (lf 7315693637))) (node (node (node (lf 40134925950983) (lf 69826572574827) (lf 40134925950983) (lf 40134925950983)) (node (lf 10671595673) (lf 3178765) (lf 10671595673) (lf 10671595673)) (lf 66524816023605) (lf 6241853525)) (node (node (lf 24740957921293) (lf 139104933028021) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218610196615) (lf 3506473) (lf 96218610196615) (lf 96218610196615)) (lf 35738356211743) (lf 136903762043033)) (node (node (lf 7600770206283894702214) (lf 140204713140459) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11068532857727317475340) (lf 3391821) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1630279) (lf 52232641437727)) (node (node (lf 48929945346057) (lf 70927023611969) (lf 48929945346057) (lf 48929945346057)) (node (lf 97318390276241) (lf 3408241) (lf 97318390276241) (lf 97318390276241)) (lf 100344827939107644646129676) (lf 7986798631)))) (node (node (node (node (lf 4630585349) (lf 66527500738601) (lf 4630585349) (lf 4630585349)) (node (lf 50031738724379) (lf 141304224751857) (lf 50031738724379) (lf 50031738724379)) (node (lf 1532087) (lf 3408249) (lf 1532087) (lf 1532087)) (lf 113813078204559)) (node (node (lf 84122371432581) (lf 140203907735783) (lf 84122371432581) (lf 84122371432581)) (node (lf 1008911880251736216) (lf 3326229) (lf 1008911880251736216) (lf 1008911880251736216)) (lf 136901614182553) (lf 6376071255)) (node (node (lf 95118293082253) (lf 13798732086115580952630) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347826477860678582308) (lf 3227955) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833775) (lf 8255135771)) (node (node (lf 792713258540826760) (lf 17249050869) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015240155307) (lf 3539287) (lf 105015240155307) (lf 105015240155307)) (lf 1035945575865442438) (lf 6510338137))) (node (node (node (lf 7231862348606289805445) (lf 7181262891) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1279072873654468628) (lf 3219847) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 16443154581) (lf 3416479) (lf 16443154581) (lf 16443154581)) (lf 5302231057)) (node (node (lf 1812045835) (lf 1974385) (lf 1812045835) (lf 1812045835)) (node (lf 10773348927599102173188) (lf 3293467) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 12550758555) (lf 16577650887)) (node (node (lf 25840603766799) (lf 66528440393785) (lf 25840603766799) (lf 25840603766799)) (node (lf 32438747504683) (lf 3522875) (lf 32438747504683) (lf 32438747504683)) (lf 1581241) (lf 68725718556701)) (node (node (lf 810733705035423876) (lf 115457138711704186634747966) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 62125695688749) (lf 3473761) (lf 62125695688749) (lf 62125695688749)) (lf 972888033719779464) (lf 876647))) (node (node (node (lf 11208351879) (lf 62129722662957) (lf 11208351879) (lf 11208351879)) (node (lf 52231030431767) (lf 3522821) (lf 52231030431767) (lf 52231030431767)) (node (lf 16577388711) (lf 1376296) (lf 16577388711) (lf 16577388711)) (lf 7584096273)) (node (node (lf 13624500363) (lf 68727597867061) (lf 13624500363) (lf 13624500363)) (node (lf 30239724216359) (lf 3227941) (lf 30239724216359) (lf 30239724216359)) (lf 16980025501) (lf 66526426865689)) (node (node (lf 96216999387271) (lf 1153058410180837560) (lf 96216999387271) (lf 96216999387271)) (node (lf 129204361715851) (lf 3211591) (lf 129204361715851) (lf 129204361715851)) (lf 11953940565911115702276) (lf 1826911)) (node (node (lf 118208171532423) (lf 9445881518900173848766) (lf 118208171532423) (lf 118208171532423)) (node (lf 62126769446929) (lf 3178857) (lf 62126769446929) (lf 62126769446929)) (lf 128656686547147) (lf 6778560549))) (node (node (node (lf 22541666164741) (lf 62129856897103) (lf 22541666164741) (lf 22541666164741)) (node (lf 10671562897) (lf 3293453) (lf 10671562897) (lf 10671562897)) (lf 35737953443865) (lf 7852499029)) (node (node (lf 42333143932933) (lf 134705544077493) (lf 42333143932933) (lf 42333143932933)) (node (lf 127004935774343) (lf 3260715) (lf 127004935774343) (lf 127004935774343)) (lf 69823350956063) (lf 136903762026697)) (node (node (lf 1187857) (lf 138555311341754) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 3244369) (lf 95119232770189) (lf 95119232770189)) (lf 12027736550504854519879) (lf 105784551419033653416149022)) (node (node (lf 10330428896601853558792) (lf 70926889525345) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030833297) (lf 3506545) (lf 132503030833297) (lf 132503030833297)) (lf 121509793800333) (lf 16040911047))))) (node (node (node (node (node (lf 90117) (lf 1108016365720617126) (lf 90117) (lf 90117)) (node (lf 12416393367) (lf 70926620958785) (lf 12416393367) (lf 12416393367)) (node (lf 7084346957107568115856) (lf 3277173) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120960037978252)) (node (node (lf 40134926016521) (lf 69826438324271) (lf 40134926016521) (lf 40134926016521)) (node (lf 15101075615) (lf 3375377) (lf 15101075615) (lf 15101075615)) (lf 136902151184567) (lf 14832836821)) (node (node (lf 81000834017446539126980612) (lf 2023543) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035927981128999046) (lf 3457325) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 69823216672815) (lf 136903761928345)) (node (node (lf 3288473613) (lf 68727732019293) (lf 3288473613) (lf 3288473613)) (node (lf 792728653582860428) (lf 3277139) (lf 792728653582860428) (lf 792728653582860428)) (lf 118211393167559) (lf 140202833862863))) (node (node (node (lf 4630814725) (lf 66527500509225) (lf 4630814725) (lf 4630814725)) (node (lf 10404369013426366930954) (lf 141304224555201) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 3557072917) (lf 3539321) (lf 3557072917) (lf 3557072917)) (lf 122609439662223)) (node (node (lf 110512261111941) (lf 132507191861423) (lf 110512261111941) (lf 110512261111941)) (node (lf 29140078370853) (lf 3326231) (lf 29140078370853) (lf 29140078370853)) (lf 3959775259) (lf 6376054807)) (node (node (lf 112711552966797) (lf 136905775308983) (lf 112711552966797) (lf 112711552966797)) (node (lf 92919941079177) (lf 3424565) (lf 92919941079177) (lf 92919941079177)) (lf 9371810785588751548574) (lf 53332555816989)) (node (node (lf 46730922074117) (lf 70927023726687) (lf 46730922074117) (lf 46730922074117)) (node (lf 131403384938639) (lf 3539291) (lf 131403384938639) (lf 131403384938639)) (lf 57729259986953) (lf 15101321437))) (node (node (node (lf 1543626759) (lf 16846250187) (lf 1543626759) (lf 1543626759)) (node (lf 1286285) (lf 3293443) (lf 1286285) (lf 1286285)) (node (lf 3691307031) (lf 3359103) (lf 3691307031) (lf 3691307031)) (lf 6510206993)) (node (node (lf 2885902347) (lf 7584194609) (lf 2885902347) (lf 2885902347)) (node (lf 99517145063557) (lf 3473693) (lf 99517145063557) (lf 99517145063557)) (lf 12550774941) (lf 53332287348809)) (node (node (lf 43433863536651) (lf 113643749955258445950943320) (lf 43433863536651) (lf 43433863536651)) (node (lf 58827831894059) (lf 3473729) (lf 58827831894059) (lf 58827831894059)) (lf 12953526449) (lf 123709890928845)) (node (node (lf 17044108140551) (lf 141304358887647) (lf 17044108140551) (lf 17044108140551)) (node (lf 62126769446959) (lf 3195235) (lf 62126769446959) (lf 62126769446959)) (lf 1663051) (lf 15705358564))) (node (node (node (lf 7305658333200028598407) (lf 68726792429613) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10551960982613777367054) (lf 3457287) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35737953558553) (lf 1671244) (lf 35737953558553) (lf 35737953558553)) (lf 712789)) (node (node (lf 42332338626571) (lf 68727329300533) (lf 42332338626571) (lf 42332338626571)) (node (lf 56627600613383) (lf 3260711) (lf 56627600613383) (lf 56627600613383)) (lf 1135012671697289372) (lf 103972048137830297584173128)) (node (node (lf 96217938911371) (lf 68727732002907) (lf 96217938911371) (lf 96217938911371)) (node (lf 59926403964941) (lf 3424585) (lf 59926403964941) (lf 59926403964941)) (lf 117111478853765) (lf 69825498701903)) (node (node (lf 963870386017198214) (lf 70927023841377) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 132503030849709) (lf 3178861) (lf 132503030849709) (lf 132503030849709)) (lf 59928551710733) (lf 134155788124324)))) (node (node (node (node (lf 1138821) (lf 66527500755017) (lf 1138821) (lf 1138821)) (node (lf 7969822186296669536392) (lf 141304359002337) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8855301943827363070096) (lf 3211639) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5302181903)) (node (node (lf 79791760605869319544422404) (lf 61029808201775) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15100780689) (lf 3490065) (lf 15100780689) (lf 15100780689)) (lf 106115288703145) (lf 14832804037)) (node (node (lf 112709673787531) (lf 66528440279095) (lf 112709673787531) (lf 112709673787531)) (node (lf 57727112241189) (lf 3440943) (lf 57727112241189) (lf 57727112241189)) (lf 140200686117051) (lf 8255152219)) (node (node (lf 9731956873) (lf 14020102025499227619420) (lf 9731956873) (lf 9731956873)) (node (lf 61026049810447) (lf 3424597) (lf 61026049810447) (lf 61026049810447)) (lf 118210990497927) (lf 122609976598687))) (node (node (node (lf 11074084997) (lf 1925227) (lf 11074084997) (lf 11074084997)) (node (lf 1286173) (lf 141303419248833) (lf 1286173) (lf 1286173)) (node (lf 1515701) (lf 3219847) (lf 1515701) (lf 1515701)) (lf 999912930287337614)) (node (node (lf 110512261243017) (lf 140203773452495) (lf 110512261243017) (lf 110512261243017)) (node (lf 55528894308389) (lf 3473689) (lf 55528894308389) (lf 55528894308389)) (lf 1564859) (lf 14967054551)) (node (node (lf 1171471) (lf 135805189939383) (lf 1171471) (lf 1171471)) (node (lf 101716705222793) (lf 3424567) (lf 101716705222793) (lf 101716705222793)) (lf 1441222253865320504) (lf 53332555767885)) (node (node (lf 46732801187861) (lf 69827243728959) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651726) (lf 3211615) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5973286921) (lf 141302345474265))) (node (node (node (lf 4764917767) (lf 62129722712141) (lf 4764917767) (lf 4764917767)) (node (lf 17044242358287) (lf 3391749) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819308727) (lf 3473791) (lf 12819308727) (lf 12819308727)) (lf 5167980561)) (node (node (lf 9597722763) (lf 16175186096) (lf 9597722763) (lf 9597722763)) (node (lf 125906229502117) (lf 3408159) (lf 125906229502117) (lf 125906229502117)) (lf 12953493661) (lf 48934106505241)) (node (node (lf 43433863667727) (lf 113643749955257345633878072) (lf 43433863667727) (lf 43433863667727)) (node (lf 10994736881380318601226) (lf 3178821) (lf 10994736881380318601226) (lf 10994736881380318601226)) (lf 42336097181701) (lf 123709890863261)) (node (node (lf 47830433718279) (lf 140204578824415) (lf 47830433718279) (lf 47830433718279)) (node (lf 62125695672361) (lf 3342691) (lf 62125695672361) (lf 62125695672361)) (lf 12175328513094859710474) (lf 7047258181))) (node (node (node (lf 40133315338247) (lf 110016382146554406048989228) (lf 40133315338247) (lf 40133315338247)) (node (lf 12819095695) (lf 3260681) (lf 12819095695) (lf 12819095695)) (node (lf 66524279136281) (lf 2031736) (lf 66524279136281) (lf 66524279136281)) (lf 1761493)) (node (node (lf 15944059559941) (lf 13724936101521842143284) (lf 15944059559941) (lf 15944059559941)) (node (lf 10847144912192706764806) (lf 3408169) (lf 10847144912192706764806) (lf 10847144912192706764806)) (lf 35738356244511) (lf 123709622509721)) (node (node (lf 113811198697607) (lf 69827243499579) (lf 113811198697607) (lf 113811198697607)) (node (lf 11068532859376786292772) (lf 3244363) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 125907840311429) (lf 52232909873183)) (node (node (lf 31337759301653) (lf 70927023808577) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607919) (lf 3285391) (lf 132504104607919) (lf 132504104607919)) (lf 6241755149) (lf 7047274535)))) (node (node (node (node (lf 872488965) (lf 62129454227529) (lf 872488965) (lf 872488965)) (node (lf 50029859676187) (lf 141304358904033) (lf 50029859676187) (lf 50029859676187)) (node (lf 168229171806260) (lf 3309943) (lf 168229171806260) (lf 168229171806260)) (lf 100949364644899552838074382)) (node (node (lf 92919001325703) (lf 140203907735787) (lf 92919001325703) (lf 92919001325703)) (node (lf 15101075609) (lf 3227925) (lf 15101075609) (lf 15101075609)) (lf 106115288604825) (lf 16443416725)) (node (node (lf 86321394720901) (lf 69826975031351) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112224777) (lf 3211569) (lf 57727112224777) (lf 57727112224777)) (lf 105015911243935) (lf 6376087579)) (node (node (lf 97316510998665) (lf 16980599029) (lf 97316510998665) (lf 97316510998665)) (node (lf 91277957880799342247591950) (lf 3424599) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (lf 127007486173319) (lf 1144036915261587614))) (node (node (node (lf 13221601413) (lf 8255299691) (lf 13221601413) (lf 13221601413)) (node (lf 51129237020685) (lf 3162371) (lf 51129237020685) (lf 51129237020685)) (node (lf 1482917) (lf 3342715) (lf 1482917) (lf 1482917)) (lf 5302231113)) (node (node (lf 7379454317793767399556) (lf 9372026984762366017710) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 55528357404677) (lf 3195163) (lf 55528357404677) (lf 55528357404677)) (lf 12819325099) (lf 14967038151)) (node (node (lf 17043571204103) (lf 2039929) (lf 17043571204103) (lf 17043571204103)) (node (lf 828759099802173576) (lf 3391803) (lf 828759099802173576) (lf 828759099802173576)) (lf 1581247) (lf 53332555702301)) (node (node (lf 10182981059645553156100) (lf 69826975227999) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 26941189365801) (lf 3375457) (lf 26941189365801) (lf 26941189365801)) (lf 110514274869385) (lf 1153045214564942040))) (node (node (node (lf 10134560903) (lf 59930564993069) (lf 10134560903) (lf 10134560903)) (node (lf 52228882915343) (lf 3482023) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819292327) (lf 1245208) (lf 12819292327) (lf 12819292327)) (lf 7584096329)) (node (node (lf 11476787339) (lf 2007157) (lf 11476787339) (lf 11476787339)) (node (lf 1026919682362613892) (lf 3522847) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 16980123805) (lf 53332287332377)) (node (node (lf 96216999387275) (lf 1153058410315284664) (lf 96216999387275) (lf 96216999387275)) (node (lf 102815948431499) (lf 3293509) (lf 102815948431499) (lf 102815948431499)) (lf 11953868503918762827780) (lf 139103053652125)) (node (node (lf 47832447049751) (lf 9445881521099734106302) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737416572945) (lf 3539301) (lf 35737416572945) (lf 35737416572945)) (lf 113813212455051) (lf 7315693605))) (node (node (node (lf 13745036271621) (lf 62129856929871) (lf 13745036271621) (lf 13745036271621)) (node (lf 10671595665) (lf 3195149) (lf 10671595665) (lf 10671595665)) (lf 31339638497305) (lf 5973385285)) (node (node (lf 42333143965709) (lf 136905641205973) (lf 42333143965709) (lf 42333143965709)) (node (lf 127005338443943) (lf 3522857) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956087) (lf 123709622493385)) (node (node (lf 7600842271574581174410) (lf 140204713140411) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11068532859376786243596) (lf 3359055) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 48932092846103) (lf 70926889590897) (lf 48932092846103) (lf 48932092846103)) (node (lf 132503030833321) (lf 3441009) (lf 132503030833321) (lf 132503030833321)) (lf 121509793849541) (lf 6912794663)))) (node (node (node (node (lf 1409392645) (lf 57731139051561) (lf 1409392645) (lf 1409392645)) (node (lf 50029859659787) (lf 141304224751841) (lf 50029859659787) (lf 50029859659787)) (node (lf 12483739828) (lf 3424633) (lf 12483739828) (lf 12483739828)) (lf 131406606491851)) (node (node (lf 92918464454789) (lf 132507192058063) (lf 92918464454789) (lf 92918464454789)) (node (lf 1008911880251736208) (lf 3211543) (lf 1008911880251736208) (lf 1008911880251736208)) (lf 7084382990303170461848) (lf 7986683991)) (node (node (lf 112710479126669) (lf 140204444672231) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347790445215167578120) (lf 3277107) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200551833759) (lf 104576584825608357357895706)) (node (node (lf 1220629) (lf 17249050845) (lf 1220629) (lf 1220629)) (node (lf 97318524477583) (lf 3178841) (lf 97318524477583) (lf 97318524477583)) (lf 1646665) (lf 6510321753))) (node (node (node (lf 1105927) (lf 109412288176133265261412394) (lf 1105927) (lf 1105927)) (node (lf 1279072873654468620) (lf 3227907) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1499191) (lf 3441021) (lf 1499191) (lf 1499191)) (lf 6510207049)) (node (node (lf 2885787659) (lf 7584211053) (lf 2885787659) (lf 2885787659)) (node (lf 10773348927599370608644) (lf 3326235) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 16845856939) (lf 14430036119)) (node (node (lf 43432789811215) (lf 66528440295513) (lf 43432789811215) (lf 43432789811215)) (node (lf 25841543503883) (lf 3350935) (lf 25841543503883) (lf 25841543503883)) (lf 17248559289) (lf 68725718491165)) (node (node (lf 954848893111279748) (lf 115457138711704186634616894) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 35737416622121) (lf 3490145) (lf 35737416622121) (lf 35737416622121)) (lf 110514207752328) (lf 194620672491620))) (node (node (node (lf 13355835527) (lf 68727060930637) (lf 13355835527) (lf 13355835527)) (node (lf 10551816850382935736334) (lf 3547567) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16577388695) (lf 1409068) (lf 16577388695) (lf 16577388695)) (lf 12396716473472877428808)) (node (node (lf 7453250302387237781643) (lf 66528306045013) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841275035655) (lf 3260709) (lf 25841275035655) (lf 25841275035655)) (lf 16979959965) (lf 66526963769417)) (node (node (lf 113809185431687) (lf 2056315) (lf 113809185431687) (lf 113809185431687)) (node (lf 1053944578930204810) (lf 3227975) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 117111747322053) (lf 69825498701915)) (node (node (lf 118209782145159) (lf 9408965512754617893054) (lf 118209782145159) (lf 118209782145159)) (node (lf 91882494582086001678942224) (lf 3211625) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128656552321162) (lf 107598678076773038304034852))) (node (node (node (lf 40133852209157) (lf 62129856897071) (lf 40133852209157) (lf 40133852209157)) (node (lf 12953313433) (lf 3326221) (lf 12953313433) (lf 12953313433)) (lf 66524816023593) (lf 6241820693)) (node (node (lf 42334217674757) (lf 1135043461982748852) (lf 42334217674757) (lf 42334217674757)) (node (lf 127005338427527) (lf 3309867) (lf 127005338427527) (lf 127005338427527)) (lf 34638576082975) (lf 119311307448473)) (node (node (lf 9346855575561) (lf 139654822969530) (lf 9346855575561) (lf 9346855575561)) (node (lf 11611234445) (lf 3293521) (lf 11611234445) (lf 11611234445)) (lf 12027664488512367419398) (lf 105785658223678075989245982)) (node (node (lf 10330573011789929414664) (lf 70926889525313) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106114751733905) (lf 3539313) (lf 106114751733905) (lf 106114751733905)) (lf 120960038027460) (lf 16040911015))))) (node (node (node (node (node (lf 90119) (lf 66528037642343) (lf 90119) (lf 90119)) (node (lf 10268876937) (lf 70926084087873) (lf 10268876937) (lf 10268876937)) (node (lf 8855301943827497320616) (lf 3309941) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1695823)) (node (node (lf 40134926082057) (lf 61030076637231) (lf 40134926082057) (lf 40134926082057)) (node (lf 10537345169) (lf 3408145) (lf 10537345169) (lf 10537345169)) (lf 101717107875993) (lf 14564368581)) (node (node (lf 81000834017453136196747268) (lf 69827109511271) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1035927981531652230) (lf 3522861) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 69823216672799) (lf 9150593986187843240088)) (node (node (lf 10035244958226898321416) (lf 68727329366109) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1433647) (lf 3293523) (lf 1433647) (lf 1433647)) (lf 127007486189767) (lf 123710025097375))) (node (node (node (lf 78582687194285503361908741) (lf 108807751488355205487820872) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10404369013426501148682) (lf 141303956250849) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 7852171301) (lf 3162491) (lf 7852171301) (lf 7852171301)) (lf 131405532684431)) (node (node (lf 92919001391241) (lf 140203773485263) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741763391493) (lf 3375385) (lf 24741763391493) (lf 24741763391493)) (lf 8254873643) (lf 7986667591)) (node (node (lf 6346382602072256233604) (lf 140204310323415) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101716705222823) (lf 3473717) (lf 101716705222823) (lf 101716705222823)) (lf 1581121) (lf 68725718605901)) (node (node (lf 46732801155093) (lf 70927023726655) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010555477762724118670) (lf 3178845) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 4899512329) (lf 141302345490649))) (node (node (node (lf 2617368583) (lf 16846250155) (lf 2617368583) (lf 2617368583)) (node (lf 1810589) (lf 3318163) (lf 1810589) (lf 1810589)) (node (lf 7986405415) (lf 3383707) (lf 7986405415) (lf 7986405415)) (lf 7583948817)) (node (node (lf 5033385995) (lf 111225898279995991999184944) (lf 5033385995) (lf 5033385995)) (node (lf 125906229469349) (lf 3490077) (lf 125906229469349) (lf 125906229469349)) (lf 16980074669) (lf 66526963769431)) (node (node (lf 25840603750407) (lf 113643749955258445950943288) (lf 25840603750407) (lf 25840603750407)) (node (lf 58827026554891) (lf 3506497) (lf 58827026554891) (lf 58827026554891)) (lf 17248559281) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 141304358887615) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695688721) (lf 3228003) (lf 62125695688721) (lf 62125695688721)) (lf 50033081294923) (lf 1876069))) (node (node (node (lf 1122313) (lf 59930162339885) (lf 1122313) (lf 1122313)) (node (lf 10671546511) (lf 3490055) (lf 10671546511) (lf 10671546511)) (node (lf 66524816023607) (lf 1687630) (lf 66524816023607) (lf 66524816023607)) (lf 745557)) (node (node (lf 24740957888523) (lf 68727329169461) (lf 24740957888523) (lf 24740957888523)) (node (lf 30239724199943) (lf 3309863) (lf 30239724199943) (lf 30239724199943)) (lf 1135012671294636188) (lf 103972048106303450790821912)) (node (node (lf 113810124955787) (lf 68727732002875) (lf 113810124955787) (lf 113810124955787)) (node (lf 59926672416781) (lf 3539273) (lf 59926672416781) (lf 59926672416781)) (lf 125907571875973) (lf 53332689936415)) (node (node (lf 963870386419851398) (lf 70927023841345) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106114751783081) (lf 3244397) (lf 106114751783081) (lf 106114751783081)) (lf 7315497029) (lf 1892455)))) (node (node (node (node (lf 1138823) (lf 66527500754985) (lf 1138823) (lf 1138823)) (node (lf 1269787) (lf 141304358969585) (lf 1269787) (lf 1269787)) (node (lf 450613) (lf 3228023) (lf 450613) (lf 450613)) (lf 7449862223)) (node (node (lf 84122371432583) (lf 69826438094895) (lf 84122371432583) (lf 84122371432583)) (node (lf 15101075613) (lf 3522833) (lf 15101075613) (lf 15101075613)) (lf 136902151184565) (lf 16443482325)) (node (node (lf 95118293049483) (lf 66528440148023) (lf 95118293049483) (lf 95118293049483)) (node (lf 31338833174537) (lf 3457327) (lf 31338833174537) (lf 31338833174537)) (lf 106115691372719) (lf 6241869851)) (node (node (lf 97316511015049) (lf 14020102025499227553884) (lf 97316511015049) (lf 97316511015049)) (node (lf 61027123585063) (lf 3490133) (lf 61027123585063) (lf 61027123585063)) (lf 127007083520135) (lf 140202699579551))) (node (node (node (lf 13221568645) (lf 7449976939) (lf 13221568645) (lf 13221568645)) (node (lf 15944730714125) (lf 9482770506747171700928) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416622757) (lf 3244411) (lf 12416622757) (lf 12416622757)) (lf 1071970524325265550)) (node (node (lf 6198790635083801870468) (lf 140203773452463) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 55528088969221) (lf 3490073) (lf 55528088969221) (lf 55528088969221)) (lf 1532075) (lf 14564384967)) (node (node (lf 17043571204107) (lf 1144050661371592886) (lf 17043571204107) (lf 17043571204107)) (node (lf 828759099802173604) (lf 3506487) (lf 828759099802173604) (lf 828759099802173604)) (lf 1441222253865320496) (lf 68725987057749)) (node (node (lf 10182836931263069331460) (lf 69827243663455) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8781505959783715618958) (lf 3244383) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 7047028745) (lf 15101305049))) (node (node (node (lf 4765048839) (lf 62129722712109) (lf 4765048839) (lf 4765048839)) (node (lf 34636696870935) (lf 3416479) (lf 34636696870935) (lf 34636696870935)) (node (lf 12416639143) (lf 3506559) (lf 12416639143) (lf 12416639143)) (lf 7584096333)) (node (node (lf 10403029131) (lf 140753663541424) (lf 10403029131) (lf 10403029131)) (node (lf 125905692565637) (lf 3440927) (lf 125905692565637) (lf 125905692565637)) (lf 16980123829) (lf 66526426882073)) (node (node (lf 81605370651179753903570950) (lf 141303956283609) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 102816082665643) (lf 3195205) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715013) (lf 139103322218653)) (node (node (lf 47832447000599) (lf 140204578693311) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605713) (lf 3391845) (lf 35737416605713) (lf 35737416605713)) (lf 12175328519691929477130) (lf 7047258149))) (node (node (node (lf 22541666164743) (lf 110016824868412175078228012) (lf 22541666164743) (lf 22541666164743)) (node (lf 14966841503) (lf 3326217) (lf 14966841503) (lf 14966841503)) (node (lf 35737953542185) (lf 2064508) (lf 35737953542185) (lf 35737953542185)) (lf 1753300)) (node (node (lf 24740152582149) (lf 139104933028069) (lf 24740152582149) (lf 24740152582149)) (node (lf 10847144912193109417990) (lf 3424553) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 69823350956091) (lf 136903762043081)) (node (node (lf 113811198828687) (lf 13946297033705294348346) (lf 113811198828687) (lf 113811198828687)) (node (lf 90673421184014633310388236) (lf 3293515) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1026937276696404100) (lf 69825364451359)) (node (node (lf 48929945346069) (lf 70927023743073) (lf 48929945346069) (lf 48929945346069)) (node (lf 132503030849681) (lf 3309935) (lf 132503030849681) (lf 132503030849681)) (lf 7315496973) (lf 7986864231)))) (node (node (node (node (lf 1409359877) (lf 62129454227497) (lf 1409359877) (lf 1409359877)) (node (lf 32437539397643) (lf 141304358904001) (lf 32437539397643) (lf 32437539397643)) (node (lf 1499317) (lf 3342711) (lf 1499317) (lf 1499317)) (lf 122609439695047)) (node (node (lf 110511187370119) (lf 132507192090831) (lf 110511187370119) (lf 110511187370119)) (node (lf 15101075601) (lf 3277077) (lf 15101075601) (lf 15101075601)) (lf 136902151184553) (lf 9003002018649834291348)) (node (node (lf 95117487743109) (lf 65427854778423) (lf 95117487743109) (lf 95117487743109)) (node (lf 57728185999369) (lf 3162419) (lf 57728185999369) (lf 57728185999369)) (lf 140200551866543) (lf 8255135819)) (node (node (lf 11879456909) (lf 16980599005) (lf 11879456909) (lf 11879456909)) (node (lf 91277957943850287122169870) (lf 3473751) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 127008023044231) (lf 1843297))) (node (node (node (lf 13221666949) (lf 7449960491) (lf 13221666949) (lf 13221666949)) (node (lf 1279038238836817932) (lf 3187075) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 2007221) (lf 3375485) (lf 2007221) (lf 2007221)) (lf 6510207053)) (node (node (lf 1138699) (lf 8855513644349823500462) (lf 1138699) (lf 1138699)) (node (lf 55528894275589) (lf 3244315) (lf 55528894275589) (lf 55528894275589)) (lf 12819325083) (lf 16577716439)) (node (node (lf 25839664226311) (lf 66528440393833) (lf 25839664226311) (lf 25839664226311)) (node (lf 828759099802157192) (lf 3440955) (lf 828759099802157192) (lf 828759099802157192)) (lf 12953575601) (lf 68725987057693)) (node (node (lf 117108525703317) (lf 69826975227967) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622125) (lf 3408225) (lf 35737416622125) (lf 35737416622125)) (lf 119310502109321) (lf 843877))) (node (node (node (lf 11208302727) (lf 68727060930661) (lf 11208302727) (lf 11208302727)) (node (lf 52231030431771) (lf 3490053) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292311) (lf 1277980) (lf 12819292311) (lf 12819292311)) (lf 6510157841)) (node (node (lf 13624270987) (lf 68727597867109) (lf 13624270987) (lf 13624270987)) (node (lf 1026919682631049348) (lf 3178789) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 12148121757) (lf 66526426865737)) (node (node (lf 113809185431691) (lf 1121531563521802424) (lf 113809185431691) (lf 113809185431691)) (node (lf 129205167038635) (lf 3342661) (lf 129205167038635) (lf 129205167038635)) (lf 11953940561512800755716) (lf 1135030266232471708)) (node (node (lf 10256777044238889312262) (lf 9445881521099733975230) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 62126769446953) (lf 3359079) (lf 62126769446953) (lf 62126769446953)) (lf 129206375243915) (lf 7852564549))) (node (node (node (lf 22541129293829) (lf 62129856929839) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953313437) (lf 3244301) (lf 12953313437) (lf 12953313437)) (lf 66524279119913) (lf 7852466261)) (node (node (lf 42334217707533) (lf 139104664461525) (lf 42334217707533) (lf 42334217707533)) (node (lf 100616656707719) (lf 3195179) (lf 100616656707719) (lf 100616656707719)) (lf 35738356146207) (lf 136904298930389)) (node (node (lf 7600842271574581174406) (lf 140204578791611) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318390292645) (lf 3178833) (lf 97318390292645) (lf 97318390292645)) (lf 47833655336967) (lf 69825364353055)) (node (node (lf 48929945329673) (lf 70926889590881) (lf 48929945329673) (lf 48929945329673)) (node (lf 106114751766673) (lf 3457393) (lf 106114751766673) (lf 106114751766673)) (lf 112713566560397) (lf 108203214782563847118569510)))) (node (node (node (node (lf 2483134469) (lf 66528037642313) (lf 2483134469) (lf 2483134469)) (node (lf 50031738740763) (lf 141304224751809) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 3449251) (lf 1482805) (lf 1482805)) (lf 122609439694991)) (node (node (lf 110510650499205) (lf 132507192058031) (lf 110510650499205) (lf 110510650499205)) (node (lf 1008911880251703440) (lf 3227927) (lf 1008911880251703440) (lf 1008911880251703440)) (lf 9150449853405433594008) (lf 5973401623)) (node (node (lf 112711552868493) (lf 140204444672215) (lf 112711552868493) (lf 112711552868493)) (node (lf 89464347826477860678582280) (lf 3309875) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551768223) (lf 1810525)) (node (node (lf 15944596496389) (lf 16980549853) (lf 15944596496389) (lf 15944596496389)) (node (lf 96218744414351) (lf 3211609) (lf 96218744414351) (lf 96218744414351)) (lf 5973286983) (lf 8657838173))) (node (node (node (lf 1543577607) (lf 16846282987) (lf 1543577607) (lf 1543577607)) (node (lf 1279072873654419468) (lf 3252619) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 4228325431) (lf 3473789) (lf 4228325431) (lf 4228325431)) (lf 7583948873)) (node (node (lf 1812062219) (lf 7584211049) (lf 1812062219) (lf 1812062219)) (node (lf 99517413531813) (lf 3375389) (lf 99517413531813) (lf 99517413531813)) (lf 12953542829) (lf 16577650839)) (node (node (lf 43433863553039) (lf 66528440295481) (lf 43433863553039) (lf 43433863553039)) (node (lf 58827026571307) (lf 3375425) (lf 58827026571307) (lf 58827026571307)) (lf 1581233) (lf 105181121531399715726983244)) (node (node (lf 954862087519273109) (lf 115457138711704186097745982) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 26941189333009) (lf 3514795) (lf 26941189333009) (lf 26941189333009)) (lf 972888033719779464) (lf 1892581))) (node (node (node (lf 11208417415) (lf 68727060930605) (lf 11208417415) (lf 11208417415)) (node (lf 10551960965571011592206) (lf 3358983) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9076653869361651826838) (lf 1425454) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12396716473472877428752)) (node (node (lf 1155085) (lf 66528306044981) (lf 1155085) (lf 1155085)) (node (lf 56628003282983) (lf 3309861) (lf 56628003282983) (lf 56628003282983)) (lf 864793395117523100) (lf 53332287234073)) (node (node (lf 96217938927759) (lf 69827377979499) (lf 96217938927759) (lf 96217938927759)) (node (lf 1053944579064422538) (lf 3260743) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 125907840344261) (lf 53332690034719)) (node (node (lf 819742003801809030) (lf 2105473) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 97318524526761) (lf 3309929) (lf 97318524526761) (lf 97318524526761)) (lf 128656686538890) (lf 16443547845))) (node (node (node (lf 40134925950981) (lf 69826572574799) (lf 40134925950981) (lf 40134925950981)) (node (lf 15100797081) (lf 3244303) (lf 15100797081) (lf 15100797081)) (lf 66524816023577) (lf 7852433477)) (node (node (lf 42334217805837) (lf 1135043461982617780) (lf 42334217805837) (lf 42334217805837)) (node (lf 127005875298439) (lf 3326251) (lf 127005875298439) (lf 127005875298439)) (lf 69823216705583) (lf 136904298930377)) (node (node (lf 26939175854093) (lf 2072701) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390243469) (lf 3162451) (lf 97318390243469) (lf 97318390243469)) (lf 12027736546106405347334) (lf 123710025162959)) (node (node (lf 10330573028832560988180) (lf 70926889394241) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 132504104607913) (lf 3178869) (lf 132504104607913) (lf 132504104607913)) (lf 990904631520952460) (lf 16577781959))))) (node (node (node (node (node (lf 141837671120900) (lf 62129454243913) (lf 141837671120900) (lf 141837671120900)) (node (lf 12416393353) (lf 141304359002361) (lf 12416393353) (lf 12416393353)) (node (lf 8855301943827497320592) (lf 3342709) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 6375989319)) (node (node (lf 79791760533807327459983364) (lf 69826438291535) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15100780697) (lf 3440913) (lf 15100780697) (lf 15100780697)) (lf 136901614297257) (lf 16443449557)) (node (node (lf 86321394720907) (lf 69827109511255) (lf 86321394720907) (lf 86321394720907)) (node (lf 1384489) (lf 3359023) (lf 1384489) (lf 1384489)) (lf 69823216607263) (lf 9150562459341049888920)) (node (node (lf 9731956877) (lf 114852675792889672658419804) (lf 9731956877) (lf 9731956877)) (node (lf 25841409253391) (lf 3342675) (lf 25841409253391) (lf 25841409253391)) (lf 113812943986823) (lf 140202833862815))) (node (node (node (lf 9463472261) (lf 108807456308923179341512744) (lf 9463472261) (lf 9463472261)) (node (lf 87421711769739) (lf 141303956250817) (lf 87421711769739) (lf 87421711769739)) (node (lf 7852171285) (lf 3187075) (lf 7852171285) (lf 7852171285)) (lf 131406606491791)) (node (node (lf 110511187435657) (lf 140203773485231) (lf 110511187435657) (lf 110511187435657)) (node (lf 55528357437477) (lf 3408153) (lf 55528357437477) (lf 55528357437477)) (lf 8254873627) (lf 7986667543)) (node (node (lf 7527046286980775231620) (lf 140204310323383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318121824393) (lf 3522869) (lf 97318121824393) (lf 97318121824393)) (lf 1441187619047669808) (lf 51133398229021)) (node (node (lf 29139004465157) (lf 69827243729007) (lf 29139004465157) (lf 29139004465157)) (node (lf 8781505959783715651750) (lf 3244381) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259970569) (lf 15101321433))) (node (node (node (lf 4764852231) (lf 1126030764498567338) (lf 4764852231) (lf 4764852231)) (node (lf 10537312397) (lf 3326211) (lf 10537312397) (lf 10537312397)) (node (lf 7986405399) (lf 3408255) (lf 7986405399) (lf 7986405399)) (lf 6510190665)) (node (node (lf 5033517067) (lf 141303419363505) (lf 5033517067) (lf 5033517067)) (node (lf 125905424130181) (lf 3522845) (lf 125905424130181) (lf 125905424130181)) (lf 16980074653) (lf 53332287348761)) (node (node (lf 43432789794823) (lf 113643749955258445950812216) (lf 43432789794823) (lf 43432789794823)) (node (lf 10994736881380318609451) (lf 3522881) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1613893) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 141304358756543) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605737) (lf 3260771) (lf 35737416605737) (lf 35737416605737)) (lf 58829979623499) (lf 7315726437))) (node (node (node (lf 13745036271623) (lf 68726792233005) (lf 13745036271623) (lf 13745036271623)) (node (lf 12819095703) (lf 3178761) (lf 12819095703) (lf 12819095703)) (node (lf 31339772715033) (lf 1835104) (lf 31339772715033) (lf 31339772715033)) (lf 745559)) (node (node (lf 42333143932939) (lf 64328208916533) (lf 42333143932939) (lf 42333143932939)) (node (lf 56628540203047) (lf 3326247) (lf 56628540203047) (lf 56628540203047)) (lf 1564735) (lf 123709622509769)) (node (node (lf 113811198697611) (lf 68727731871803) (lf 113811198697611) (lf 113811198697611)) (node (lf 59926403915789) (lf 3162443) (lf 59926403915789) (lf 59926403915789)) (lf 125908377247941) (lf 69825498701855)) (node (node (lf 1253401) (lf 70927023808625) (lf 1253401) (lf 1253401)) (node (lf 97318524493969) (lf 3309933) (lf 97318524493969) (lf 97318524493969)) (lf 5167947789) (lf 7986815079)))) (node (node (node (node (lf 9262121092) (lf 57731273269289) (lf 9262121092) (lf 9262121092)) (node (lf 17044376608779) (lf 141304358969569) (lf 17044376608779) (lf 17044376608779)) (node (lf 483381) (lf 3252619) (lf 483381) (lf 483381)) (lf 6375989263)) (node (node (lf 92918464454791) (lf 110621361578709332567834702) (lf 92918464454791) (lf 92918464454791)) (node (lf 12953264273) (lf 3178773) (lf 12953264273) (lf 12953264273)) (lf 101716973658265) (lf 16443416773)) (node (node (lf 112710479093899) (lf 69826975162455) (lf 112710479093899) (lf 112710479093899)) (node (lf 57728185999399) (lf 3506479) (lf 57728185999399) (lf 57728185999399)) (lf 140200686117047) (lf 6376087627)) (node (node (lf 11879456911) (lf 14020088513050675347548) (lf 11879456911) (lf 11879456911)) (node (lf 91276186993368266130636814) (lf 3539285) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 127008023109831) (lf 140202699514015))) (node (node (node (lf 10000375941) (lf 8255283307) (lf 10000375941) (lf 10000375941)) (node (lf 51129237069845) (lf 9482770506747171569856) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622741) (lf 3277179) (lf 12416622741) (lf 12416622741)) (lf 1071978770998050958)) (node (node (lf 7379382255801213173892) (lf 131407143362735) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29140078338053) (lf 3522841) (lf 29140078338053) (lf 29140078338053)) (lf 1532059) (lf 16577667287)) (node (node (lf 25839664226315) (lf 1117028512710705334) (lf 25839664226315) (lf 25839664226315)) (node (lf 792726454291169416) (lf 3522871) (lf 792726454291169416) (lf 792726454291169416)) (lf 11806492703664705568816) (lf 53332555767837)) (node (node (lf 10182981046451145187332) (lf 69827243663423) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8781505959233624260750) (lf 3293535) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 99135754527523827993837576) (lf 17248821469))) (node (node (node (lf 79187223900077411688054791) (lf 68726792478797) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 52228882915351) (lf 3424517) (lf 52228882915351) (lf 52228882915351)) (node (lf 12416639127) (lf 3539327) (lf 12416639127) (lf 12416639127)) (lf 6510190609)) (node (node (lf 11476770955) (lf 140753663541424) (lf 11476770955) (lf 11476770955)) (node (lf 125906229436549) (lf 3473695) (lf 125906229436549) (lf 125906229436549)) (lf 12953428125) (lf 53332287332425)) (node (node (lf 81605370723237347941498886) (lf 141303956054201) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 96218878664843) (lf 3227973) (lf 96218878664843) (lf 96218878664843)) (lf 55530505150469) (lf 139103053717709)) (node (node (lf 30238650327047) (lf 140204310388959) (lf 30238650327047) (lf 30238650327047)) (node (lf 62126769446957) (lf 3424613) (lf 62126769446957) (lf 62126769446957)) (lf 12175328519692063694858) (lf 7852630117))) (node (node (node (lf 40133852209159) (lf 1957999) (lf 40133852209159) (lf 40133852209159)) (node (lf 8191210140077751713934) (lf 3358987) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35737953542169) (lf 2080894) (lf 35737953542169) (lf 35737953542169)) (lf 1744981)) (node (node (lf 42332338626565) (lf 139104933028053) (lf 42332338626565) (lf 42332338626565)) (node (lf 100617059377319) (lf 3457321) (lf 100617059377319) (lf 100617059377319)) (lf 35738356211759) (lf 119311441666201)) (node (node (lf 6420178585566483398790) (lf 13946306040904549089338) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 11068532859376786292748) (lf 3342667) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1026937276964839556) (lf 69825364418639)) (node (node (lf 31337759301641) (lf 70927023743041) (lf 31337759301641) (lf 31337759301641)) (node (lf 106114751766697) (lf 3375473) (lf 106114751766697) (lf 106114751766697)) (lf 59928551661581) (lf 7986798663)))) (node (node (node (node (lf 2483101701) (lf 66527500738633) (lf 2483101701) (lf 2483101701)) (node (lf 50029725442059) (lf 141304358772929) (lf 50029725442059) (lf 50029725442059)) (node (lf 1532085) (lf 3375481) (lf 1532085) (lf 1532085)) (lf 131405532717255)) (node (node (lf 110512261111943) (lf 132507192090799) (lf 110512261111943) (lf 110512261111943)) (node (lf 864778000343957648) (lf 3293461) (lf 864778000343957648) (lf 864778000343957648)) (lf 136902151184537) (lf 1761367)) (node (node (lf 112709673787525) (lf 13798705064517816729654) (lf 112709673787525) (lf 112709673787525)) (node (lf 89462576903014139050622984) (lf 3195187) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 105015642808479) (lf 6107521051)) (node (node (lf 11879456905) (lf 141304224719069) (lf 11879456905) (lf 11879456905)) (node (lf 91277957943850287122137102) (lf 3490135) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1035945575462789254) (lf 6510338141))) (node (node (node (lf 13221798021) (lf 8255266859) (lf 13221798021) (lf 13221798021)) (node (lf 10478164980977407000588) (lf 3195139) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 16443154597) (lf 3391869) (lf 16443154597) (lf 16443154597)) (lf 7583948877)) (node (node (lf 1006739467) (lf 9372022478413690945710) (lf 1006739467) (lf 1006739467)) (node (lf 10773348923201055662084) (lf 3277083) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 16845889723) (lf 14967038103)) (node (node (lf 43431850270727) (lf 66528440393817) (lf 43431850270727) (lf 43431850270727)) (node (lf 1400875) (lf 3506491) (lf 1400875) (lf 1400875)) (lf 17248559295) (lf 51132995575837)) (node (node (lf 117108525670533) (lf 115457138711704186634747998) (lf 117108525670533) (lf 117108525670533)) (node (lf 26941189365777) (lf 3440993) (lf 26941189365777) (lf 26941189365777)) (lf 118760746303684) (lf 876645))) (node (node (node (lf 13355786375) (lf 62129722662989) (lf 13355786375) (lf 13355786375)) (node (lf 52228882882575) (lf 3514795) (lf 52228882882575) (lf 52228882882575)) (node (lf 16577454263) (lf 1294366) (lf 16577454263) (lf 16577454263)) (lf 7583899665)) (node (node (lf 13624369291) (lf 68727597867093) (lf 13624369291) (lf 13624369291)) (node (lf 1368103) (lf 3195173) (lf 1368103) (lf 1368103)) (lf 16980025517) (lf 48933972287513)) (node (node (lf 87420906365063) (lf 1153058410315055288) (lf 87420906365063) (lf 87420906365063)) (node (lf 129204227498123) (lf 3162439) (lf 129204227498123) (lf 129204227498123)) (lf 11953940565910847266820) (lf 1135028616360984732)) (node (node (lf 10256777044239291965446) (lf 9445881521099197104318) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 62125695639569) (lf 3424615) (lf 62125695639569) (lf 62125695639569)) (lf 129206509461643) (lf 7852564517))) (node (node (node (lf 40133315338245) (lf 69826572574823) (lf 40133315338245) (lf 40133315338245)) (node (lf 15100797085) (lf 3260685) (lf 15100797085) (lf 15100797085)) (lf 66524279119897) (lf 5973385237)) (node (node (lf 24740957888517) (lf 139104664461493) (lf 24740957888517) (lf 24740957888517)) (node (lf 127005875314855) (lf 3244331) (lf 127005875314855) (lf 127005875314855)) (lf 69823350956079) (lf 123709622493337)) (node (node (lf 7600842271574514024582) (lf 139654890217658) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11611234469) (lf 3211601) (lf 11611234469) (lf 11611234469)) (lf 56630151012359) (lf 105785658228184424664186958)) (node (node (lf 48932092846101) (lf 70926889590849) (lf 48932092846101) (lf 48932092846101)) (node (lf 132504104607917) (lf 3482023) (lf 132504104607917) (lf 132504104607917)) (lf 121509793849485) (lf 16577847527)))) (node (node (node (node (lf 4630618117) (lf 66528037642281) (lf 4630618117) (lf 4630618117)) (node (lf 10404224882845128286218) (lf 141304224686305) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 3825639461) (lf 3473785) (lf 3825639461) (lf 3825639461)) (lf 131405532717199)) (node (node (lf 92919001325701) (lf 140203907735759) (lf 92919001325701) (lf 92919001325701)) (node (lf 1008911880117485712) (lf 3277079) (lf 1008911880117485712) (lf 1008911880117485712)) (lf 1531963) (lf 6376054855)) (node (node (lf 112710479093893) (lf 140204444672183) (lf 112710479093893) (lf 112710479093893)) (node (lf 89464347826477860678565896) (lf 3326259) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 53332555817037)) (node (node (lf 29139004497941) (lf 1153060609606975708) (lf 29139004497941) (lf 29139004497941)) (node (lf 131403384971431) (lf 3359067) (lf 131403384971431) (lf 131403384971431)) (lf 7047028807) (lf 12987084341976450695256))) (node (node (node (lf 2617319431) (lf 16040943819) (lf 2617319431) (lf 2617319431)) (node (lf 1286299) (lf 3260675) (lf 1286299) (lf 1286299)) (node (lf 3825655847) (lf 3506557) (lf 3825655847) (lf 3825655847)) (lf 5302198289)) (node (node (lf 2885804043) (lf 7584210993) (lf 2885804043) (lf 2885804043)) (node (lf 95119098552453) (lf 3391773) (lf 95119098552453) (lf 95119098552453)) (lf 12953542813) (lf 9076798002144061472918)) (node (node (lf 25840603750411) (lf 66528306077785) (lf 25840603750411) (lf 25840603750411)) (node (lf 58827831877675) (lf 3408193) (lf 58827831877675) (lf 58827831877675)) (lf 17248559281) (lf 105180088500219139439820828)) (node (node (lf 954862087519248516) (lf 115457138711701987074490430) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 62125695688745) (lf 3539297) (lf 62125695688745) (lf 62125695688745)) (lf 118760746303624) (lf 1925349))) (node (node (node (lf 13355901063) (lf 62129722466349) (lf 13355901063) (lf 13355901063)) (node (lf 10551960982613777399830) (lf 3383707) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1515577) (lf 1572928) (lf 1515577) (lf 1515577)) (lf 12396716473472877395984)) (node (node (lf 15944059559947) (lf 66528305913909) (lf 15944059559947) (lf 15944059559947)) (node (lf 30239321546759) (lf 3326245) (lf 30239321546759) (lf 30239321546759)) (lf 1135012671697354924) (lf 66526963769369)) (node (node (lf 113810124972175) (lf 69827377979483) (lf 113810124972175) (lf 113810124972175)) (node (lf 1417261) (lf 3293511) (lf 1417261) (lf 1417261)) (lf 112713432342661) (lf 69825498701911)) (node (node (lf 963857191877664902) (lf 70927023841401) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 106114751783085) (lf 3391851) (lf 106114751783085) (lf 106114751783085)) (lf 1679437) (lf 16443547813))) (node (node (node (lf 22541666230281) (lf 69826572574767) (lf 22541666230281) (lf 22541666230281)) (node (lf 12953313425) (lf 3293455) (lf 12953313425) (lf 12953313425)) (lf 66524279021593) (lf 7852433429)) (node (node (lf 80999653353768227677749252) (lf 1117027413064843444) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 819750800968704134) (lf 3391789) (lf 819750800968704134) (lf 819750800968704134)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 1140973581) (lf 68727732084845) (lf 1140973581) (lf 1140973581)) (node (lf 11879686285) (lf 3195219) (lf 11879686285) (lf 11879686285)) (lf 12027736550504451858438) (lf 140202833862871)) (node (node (lf 10330573028832560988168) (lf 70926621089889) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 132503030800529) (lf 3195253) (lf 132503030800529) (lf 132503030800529)) (lf 112713499443340) (lf 16577781927))))))
set_option maxRecDepth 524288 in
private def p700286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x294462e8aa902c207fc03281989b8302e43cf8bbb14ae2d1429584a109f213c42098c6f162a37246e04dc787621d9c3b28c6f18ca374c6e38c689ba70ec41e1865318ba31840b080a9033137466cc82231b9f2e046e6cc0f1569372e2c185be9b93193431a8c6918ca371e5068dc5913e233a6dfc1f70da636fc0d98c37151e293451a8b3f162a14ac25084f10825370e23e847918d6316450c8cd29b7708b405c801b1b7614c459f8a4d186e370c3638dbf081a103c2138991131617b441787191a6204044b78a71184b309c6124dc38a622d1452b8bbb045a02e400d879f0eba09546dc82231a1e2ac42f68dc1946a29c40804db9882236e26dfc6d30dbe06cc5478a97146a29145be8c051b3236f638c8d189b77118c23781f71a5236e625384a10a5a2cfc5a28a4d14ae30dc5dd898b0f3e1d846da4db7962a104a694c413162a2c6451a8a3d151e2ad469481b29b6b109c33f81b3151e28d458a8b7d082608743344db3952a36c665380069b5f1bb42db4d558ece13e42968d551b5b2d141318ad194ae2b426d5c789113e18a26d4c9fd0cee1e640d78a8f146a28cc58a8b7d000e19a438c821d131623642098da789e2073c1314da58cd22a3c6138b7c9af735ec298852d0cca0874210843d035e368e2098a8f184e2c526d0c677035e2a4451c8b9d0caa1b926cfc89d112e1f0a6bdc5310a5a10842508d7a9b3b309c5584d6b8156316210fc5310a5a118c23784a11ad6087a6cdc9fd0da607dc2988b3f149a30dc6cd840f084e087c4c58ab50e3228f45c08d989b3706cc5478a97146a29145588c05043e129c68c4d998d8e1b4c3344d979a8e14b26cac1c103fd364e6c1852a9b2319a40d98d8f8e32109c4c54d8d92a61abc4ac4d8b8366129c33f898a9b132fdc5444d878a62351e6a38a889b0b14b46c1ca5b168d360625084129aff01b416d81ff063a35f65558aef97ee2bba6bdc2231a1a06b26bcc95718d535de51a8b7d0cd135d644987c29ae725446354d7192b231aa6b7cc45160d35b66b6852a8137026c0074d6d968e34dc4c54d6b882635a655a8c0f1631359e5068cca9a1f14ac6ae8b3f149a30dc4c68d0f132135965fb8bf49a7f1e7c0ff8d41176d34464fe8d110ece34fa6b1cc65113e31a26b0c4d50986106a6afc4271321357621084270a56356e68f89909ab328346354d0f8e32343a6abc24f1aab07ac0f68d538a5635463cf8b451a9f2ef45dd4d4d894e1c641114d4b8a5a35265fa8d4797ee2d0a6a2c1ff1a872d046a0cc1d155134fe61b8a4d167e2ed429581f70f3d34f63bf89d513b220f44bc4d3b8dea34d269ccbfb063a2bce52d8af29a6f296c6204d359246255a699cc45188534c64b0871904462ad451e8b191702104c0d286689a5f029c6304d2d987230da695ca7114ea28d451e8ab1152606b40d7840f1a5319941114d27813a3182692c9d518dd026604c800e9a47252c4a387e7123134864dd89bd0fda245a68fcc3718722cfa68ec44b0835346e0528c589a33262c4c687cf11d1345e48e89569a2b290453b4d1389f226f44dd8877122d34464c6899112c2257c2138d0f8cfe088c0d98d0d9562342e6138a8e9a13157c2e04d0793f614b2682c6f512ad340e228844b13a9340620b8419093533fe3c188b102c218c2671c86f10fa338c1d54cf5923e33d420d451991de23c4476866d0836333c3bf891d0a3227624e6c515139933f63bf8ce699f71d143364cf391da33cc667891d13a533e637e85be99ef1e0c45889d699eb10ac4ac4cf391de19b2678c4d9098e106a676ccf111da33b44a88c9d0f4e12c44ea4cf1999e27644e987a719df264c4a84ced91da254a37ac6e90de933ae4e889d912e6273628c841a939727344e583ac99d306740d08ca9800e32a43344ce7923a1afa672c6510c6e3144671c16118c91bd637a866c997b192431b8c6118ca1e0c4588cbc99c305640a9800e99bf04ac0b082610eea319266ec413162e2c6451c8a3d15c22bdc66e8391072a0bac12b87f1137d33761a487b9106e0bac4de8257072d336e03f8cd998b2335e1f988d099ab149c27a8c5d07da332a669c3ff11a13346153831306121fd43dd4ccf914e22b43e14ccd8f061bf43d94ccb9142233a664c8d51295331e5618b0397ee2c0a2c6c5c10b7e15742af87c30b1a003a662cc930b8216fc3d9855b19871acc33645118a223172660cc3916e132fe0b08198997b161c3184cbb9296251c402891899732b145de8c3e996f23346344cb597921eea659c3390729324639a8c91190e2df46138bfc99631e0c3d94caf8ece31ba656c7cf0fae0dca655c007148a290a654cb83194f2fac51f4ca593a231ba245c4810916106a651c4eb0a55328644b8c5c993f30e455f4c9d8922121c20d4c99903a326264dca01103e252a64cca011295325e2ad8602992b16fc2e0855b0aba19b42c4855f0b161f0c00785d501b5324e37386f30cd93246391872f0cd1323e50283cf0a6132361408c50917f22ec45f836e991705540ad8187001e157c2fe4c898dfa1c046308c53010a0802643c67911d53216084834f0705320e2e8860099030f541e182f398b20bcc62e4c7f8abe18a463ec5d3001d0cc61988c5898f7160c2b0866c98f315743014c7781aa177263ac6290c6203542ed4c738c8231940af863098e3252c4a184411231) (q (ReplayFast.packedGroup 6 0x293461b898c853b13e45898b3d1682297c5288ac91552098c14e81eb1b6a35b2589c1f703da36b429542fd967a072e6228ac8820308b462a81cb09a604020d6cc0b122d04060e581ad13ba04046338c6d13f2278c63482fd18dd2aee1118a779b9e19a2539cc5905de317217ec64318ca227c17e41cb835a0404633822d18aa037462f89fd0395283616d838e939728ec003450f87b6001a285c50b0a1e106a3bdca2111a109c6417896e835f10440d7421f853a087c51a8a8f044209c4210842703fe262c0e18719000e088c26ccdcd147506b60d68c5f020213646334741912a226c3e144d98a7a150432c84cb91a231a221ec4bf0996106a1b2ca4915750a760e2829d04c50bf629e88ce853b10f40ff4271882606cc58c8665147a2ad41114221881e362a10fca3304e2001c25081c30266098a0d6c10118ce08b462a80dd035a072e636864f0cb219543218c6318d231846328753190618043018cf10ba6157c2ad855d001e19b43e1858705fa24ac44d8802835b04040c18525020205e40d681e7053a0924633822d0172006c1b2872d0e1a34441ed86690442366400381cb1562019c10f8a3516822a3c52881b3155213621b2c525020205e40d681e7053a0924633822d0172006c10f8b3f16822d145268a5114ae30dc5548bbb06ca1e7c0c086430e2608845588ab3156a28d451c8a3d151e2eac51d8b81000e1d046c8877b0cfe262c6988463039207fa3a0c6630d4606cc26cc42103fd0d9636f8d9a835b04040c181ac84e32ac458a82231b1e104a0d7c4a71b6a262a0d6c22d18aa314c1388c57003602e4695810118ce35ec59e8a5f15920d94327817f020a06bc3b381ac835f35ec5a28a5717762cf452f8ac906ca195459f8a4d186e1e7c0d7869d1b5236820d6cd7b167e293461b875d04aa1e646dc822315622ae451a8a45151e30c40d684271aba262c428896e835f1e7c1318677094206bc5478a91146a28e45588b9d0446199c6d486e486cb1cb43868d1107b606bc3348007151e1d8409981d1146a098c55884a104450406633822d18aa02e400d8c51050a0a241398c5318be315c1b289dd140a27f44f88c6918da31bc6788d571baa37640808a71146a28cc00381c319a6316423c806d03fe2aa45288b4119a90f6e386867b14662c4c51d4365845a3154628827318ae0a2462f828518a6319c05c801b06ca0f6c2f5867b0e1a04043a08a7717d62ea21edc22d18aa03746338c51050a314c1448c5f04e6315c1b28c6d09b613641d88dd318d229cc5068c6f0ece1e7c5dd8a57168a0f6a26cc22d18aa319c628828518a60a2462f827318ae0d946368cf10876136405c801b1aaa31a432686410ca604046328c6114e229d451a8a3d14662ac458a8b7d18122a4c00381c3139633bc59e8b41168a297c5288a57160e2aa460d8bbb0f3e1d643ae825304aa1d8433482231b6a19bc2518caf0876268468981ff197600fc635838f123e281c62e88b119d5344e22f847d18d6247c50389570dda19b2677c5310a5a11bc6c049cb838619046328c5519e210ec26c86c10d8e1b4c36f81f703ea1e646cc8d23036631ac38c8b3d1682108c52f8a511592310c57689cb1a2631ba4e5c91f140e272c13184e709ea31744588cef13a5272e0958145008a317418b89cd116231644e98ceb07ce0bbc4e54d55845a31546e48c6718a20a14629828918be09cc62b836518da359c637876709f235542968b3d168a297c52b8c4317761e7c36086dd0dbe31846358a191192234443783ed032e26f462e85bf12b6052c3fc899f18ca23b444a87c29acf08b462a836518da33c421d84db18b6136462880b9003628246698c5908f214c459e8b3f16822d1452f8a4d14a2295c5838aff1552306c5dd8d570f3e1d643b2824f0eba094c12a876118ca07fc6da889f00da001c5198a3b146a28f45388ab50202088c2f684a306d60c4c184894b071e31ac62e891f19d5355e50486c10dbe31ac48f895712a2112c47689931aea274a691c5310a5a11bc2508da303653446386867b16fa2e04589ca35147a2a3c55a8dda87b7316c1e78c69076229cc63784f90a5611f41ed4a7394123752506c6df07b731ac50c88d086cb314411680b9003603746ee8dbb1ba631a46df8a0d18de1d9c27c8d110f3e355c2f6836517662eec0808a5f14ae29c45398ac9168a28d451c82630a5628cc5898479000e05141ed4a0d803602e41168c511bba36ec06e8dd318d236fc1d88c55134228346b38c6b1b821d9412782550ec231942958b4114a22aa460d81ff00ca06640b08c5d076a316c07f8d6114e210ec51a8db51812348a6e0cddd1b76006c05c822d18a203746e98c691b7e28341d8879f1776295c5a2852b09ea3702506cdd318d20ec423e8a0d18d536fe36381f71b7e377c20684271ada31ba6e9c3d50c8231646e98c649adb13e46988d6c9bbf1b7c63583b1141b28344684ddd845a02e400d872d0e621c340808a7114ea28d451e8ab11526376e111840f0365372e3768dca9bb318d46ebcc65113e23226eac3b119a631641dd8ccb18b935d644c8d749b9308b46e3c24518a9370662e88a11195359e1d88c51045a006c06e8dc70f3e37045da8bbb084e293452b8c37168a264429588c309f213d46348c6f1ace31726e3c3b10eca093c12a8dc718ca14ac62c8b410776) (ReplayFast.packedGroup 6 0x232418383e910de227c62e8c65072e184c3f982ea898f08b462a80dd0202317c210824504ee33bc65d8c9718da136c2638c5b01ea318c58a8c6913de366c6374b1583ce2c5430081790dea23243d9883f0c36177463287930016003431f86b50d6631844ab85bf193a02b264bc10118be32ec1168c5501ba108412289e5192e31ba689c4f518ba22844644c97992e318c58acb150c05343e46888c91142100a666cc8318c9325e31c864b199905f60bd825102fa149c5a28aad1acd137e00d80b9045a33bc62f846308de34a424f847d18d6108422f8c550202037413b8cbb048a137c63684db19e2316c07a8c631a1e325c6344d0f88fa31ac4f78d8f18dd325e30088c90dea255c3d98923123e186c3c944df98be11f4635845f12fa27ec6348d1309be10d437a8958962735bc5414a3d87620f642654a3580ce07fa287ccbb18be08b405c801b0266092c0bd817d000e14bc5198a3f167e2d0451a8a41149a29445478b83186e2aa40ff86771b2110866878c5719de32ec62f8101045a315405c801b048a108463784f91a3a31ac23e852b167a2cfc5a08a5f149a29445648c371552325c2878c6d19e210ec51e808103d23184131875919261eca51ec4f908fa14ac5a08a5118362aa459e8a5f188635746da8b13129607fc0e1824f000e28ec51e8ab51ada35344de4d6d90de22f469bc8c918d1143e65d8cef1a1e315c1168c55048a34746358c5f08fa108463784f90a562cfc5268c3716822944554850f192f04041168c550172006c06e8133049604ec0bd800703fe31945198a3f07b61b0436686d90dc228d45208c61151e2e0c6c887b318da1df426d866d18b603d464b8c629a3b317c6878c57084231bc27c822d18aa09146778cbb020202e400d89331a3a14ac59e8b4114be29445648c431552348c69b8c6d19e210ec6bd808103d2318413186fd1ad935ee27c852b168229445548b3d14be310c6ae8b1303fe070c1278007146e28ec51c8a3d18162ad46a68d209a6f32ec6778d0f18ae10846378c5f09f224cc68e852b167a297c6218b4114a22aa4691822d18aa0914287c1010172006c69b8221967e293461b8b3d14be2b2411680b90036019c28782209a6f35746bd8ced8cf61c346764d23845a02e400d8133049605ec129800703fe28cc51b8a3b0cee28d451c8a3d151e302c55a81b3081a103c11186670e32348268ec93318be343c62b842118de13e41168c55048a33bc65d81010172006c231846f03d6347426d8c5b079a14b459e8a5f1592310c69b82630eb2348a69bcd29094e04cc1298007137626f45198a370fda28d451c8a8f181606cc33189169a3b317c67789331a1e315c2108c6f09f232ec11680b9003631b45498d110a5a0f641e68c691a26316a688c46308de34a410e81eb09f22cf459f8a5f149a2b2461b82631a3a1dcc33d8ced9a2219a2549ccbb18be08b405c801b026605f4003852d07b62d1c69b8d1c884308b462a82451a1e315c6778cbb18be040405c801b01ba2a4c63684db19e2131c62d843b079a03d46318d8109ce128412684f51a5231742108531168229445548ced18d6362c6d0c1ff0d821b843d98c610efe325c3364ced923e33b462c807f03fe1b0428c89509b03037400d80b9045a040462f8cbb19de343c62b8c55048a2a4c6368cf109b6316c1e680f51b02318a6cdc6570c8a33366308ccd18c9363e62a8cf1123e117c6824d818a5a2d045288c1b155210ec3018b1518d636046c5c065010233166628c609b0311f44d08d671aba36d4589894703fe252c0e187e7000e246451b8c2b18152c5658a8d238dea1eca58ac77f1a452a4e0808795045a02e458a867b0e1a2a4c2508223156228d45d28d80974f3084556cbbd15592a4e6878c57197602e400d822d162a0f6c003813319de019c33d870d1a2219a462f81010f2a357423781b3152628f45d38d818bd61cfa6aec1c70a562cf45a08a5f14a22b2455482631a2f1a640ff4b1599de317c0808d5d08be11f46358b150dd2345a6aec9a11a1e315c65d8c5f045a02e400d8d81094213c427a8d291aba31726c0c22d18aa09146878c5719de32ec62f81010172006c2958b3d167e297c5268ac9186e08842958b4114a22aa46bd8d67849604ec6b381fe9af714ac5a08a5115522cfc5268c37167a297c564821f16271b045898d6d8eb21eca10fc1ff049e087a110c22d0172006c033817b03d2001c1318a3314761c4c51a8a3d151e2ad411082229acf31943608cb0962b26846878c571976317c11680b900362c5425084f109ea34a462e84211abb109c6ab8c37149a2cfc29883b119960f646344d579316264438c882f12de088c6aacc311a7b2ec455c4d2b87c6233258ac22d18aa091465d810101ba2c5463186031a4719b437a855b0f6631843c1863f18c93476231846f1a52129c0d782210cc62a6468c8a49180d2c5665d8c5f045a315405c801b01ea316c6b0843b1a3a31a442d83d91aba14b458a8d289a3b08b462a8cbb01ea316c6b0891f19de317c689852b167e293461b81010c72319444f878313a2256c2f6898c9a2711e466c4d0f820208b413b8c5499df04041168c5519ab0a1c6294cbb820208b4657cc5505163142604c52b1a1e2d1c69b81ae97571bd448e895713aa2df621584ab1a3927563bf89d5096234f258acb3f094e))) (q (ReplayFast.packedGroup 6 0x434016800f00ae02c43a086310f522322467c28b050e02ca120cc930dee02ca11fc64b18c502c626d810d00a2003c01680290d2a1bdc649828b0f62335c058410d85160434143800d0016136c05780ad047e324c1f980d50c02318c12086950ac216cc6fc8741119e1ea431444d989b2001a6fccdf918a137fe0e281c3194d37f646a8990847f003400584db015e02b411f83571bfa1f0c16085610fc537f6086800b001a02bc056823f01b218046318c510bb2226c6fcc63918c917661f988ca847f0fcc649823f021a036c6fc855b0ac216cc6fd85d90f86226c46787a918e937ee41f88ca9bf30fcc2db838311960b043fc883f0f8537de2b085b30e8218b26fac8030f85136e14384da9b4b29046d24ab1956214a26f3c3f915cf192c62844db8d0e1a3c33584db144a1ecc1458cd7016616dc02b88c90c421fe42cc44db98a631ac57383b107ee0fe41f18c5f18a2317423e868f0486180c6318c6b00ca37d42988b3f168629345298c371512234c26d8c6d1bce04e40c285ed0bd626426fac9f71ab902ce0598009016137ce0eb8df18cd22a6c6f7cc2b16fd30263dd8c09000d2b9e1458c6b0486136c63684cf18be27dc629847d15ce1f7c1c183370d1e3144465860311a221bc6318a1318de379463288a318ba0f0427b8531167a09dc52f8c57160e04e41ca4ded801e37ae02b85b695632ac46eb4de98eea379e13b8c569bcb18e46284de38e4a257c4c54de18fbe10dc5128a1f11f5377e21b82d295cf10d426d88fa949329245734ddd93d6375c6218a5f167a14aa6eccb1718562a6a6ebc9bd137e25744af8dd5920e24146774dd389ea09826e7c95f0e4a1c6a6e6cc0f15ed372e1f18c689b93009c007409f8126027c0074cef8cd21eec6778b8292a328944a84dc593ae31ba6e0c9e50a6136fe43383729b770b6428183969b730ce427e83949b6b12f4264841a9b67192c6304dad98ae0a0c62f4da999f625c449287c29b4b2f1c3dd4da3978a1eea6d0c78518c9364616b88029b1f1d3c3364d8b8ece13e41304d81812a02840074a97948a2a5a6bdc581000e2d646158a369a5704e409d8c6518ba228c6954b1f963e19a45248b86919b228c4664d6d9636104a1cfc3f3073d359e1f48cca991731f4632489787e60d3c44b889d191531f63018601005a31f26b0c9d918dd329e65384129abb136c6364cbf87ce32fa6abc15f033135363008cd599aa174c2e886ed0b1908860a882209a6b22a462e4d2994b62b4a691c3db072d291e0038a49148d22ae4558c6e9a3b28e45ac4d138ff61f0a688c5170835343e20987bb163633be5f58bc699ab174c2e8858d0df219b2669c52d07b70f6c5834be994822fa2666c34f0755093647487bb049a2ff265dc0a918c1329e0038ca71635325e1d58c5c99171f0c160838293a7274c6374c0994862ec45e44957999a318a22dc15502b6322c00786190abe16ea0f2c70312ae16fc105845b0d7a161c0f24b9b99a6316258acc1d16c50bbe1ee83ad07560bbc1a6841a8eab08ac3aa491d923a31ba1cfc89d112e1f0c160839f06592ac66998b3c952736cc0d84a718ba217fa51ac6410ca6319463080a91b951ade2098a49163d0e7e1cf83828b2b1aac35b820a8a1f19dc36284e59b4a06c2271cc4516e5137e1fc8dc48943040c210c00714e2309c51943db988a2cf21a8c4e5082e138a14ec35118b909366138bc0845b18ac6324099811a0262110c157001d026e047809a843f0cdc06d417b8d061a344ac4101845a3154080828d02f5076e40f88c4835f1bd42418d3482fb142c49489d482f704041168c5501ba32ec0be87b10f521ebc0bd8c6d09b633c450f8c5b18d203d463186030c02191432b8c651906174c630855f0aba156c00787c30cda076c2ca892b0d7d05ee1168c5502fa040413b8c5719de317c65d842118d6137c4ee80b90036093463784f90a56088459e8b3f1682297c5268a51159230dc554817b1aba33b414e81af043e1c4c36c8aba849b08b462a817d020209dc62b8cef18be32ec2108c6b09be277405c801b1342284c63483d90a622cfc5a08a4d14a230dc554850f094209342788d29084e355c1ed8ced000e1b3451a450f82fa277462f822d18aa040465d842118d6137c5098c6907b214c45a08a51155205ec59f8a4d186e268413b8c5719de02e400d82211aba33b40d78c091aae21746da8c5b087635820bdc22d18aa040413b8c5719de317c65d817d084231ac26f89dd0172006c099824b02f6094400381ff07b61b3428744df88fa3352263cd6118b510860be89dd1976317c0808795045a315405c801b1266286c5128a0f18da31a463783d9050e09dc6298c5709f214b459e8b3f1682088452f8a4d14a22b246218c37155210846918d5d0cae33b414e81af043e1c4c11186770dc62ac46138b9a884305f44ee8c5f045a31540808cbb144a31a41ec8a0f18de09dc62b84f90a5a0a1c6298a1b18da24cc05c801b15263442122c6391bad05f626f822d18aa040406e8c5f084209dc62b8cef197602e400d8245098e31ac4fb89eb140231b46378c6909b633c40be8c5b087603d46318d1318be316c1e68c6f18d605e42938b3d1682297c5288ac915522c541318da10eb202043d98c9318c12c5659e8a5f16e62c1c30085c318de070c1278007146e28e457088d11a1e) (q (ReplayFast.packedGroup 6 0x11ec50f8c6d142631bc27b8205015619bc013800f00ae06dc3ac8e148753234c34a40b389b628ac62f8a2518d6029462c847b13ba0eec5098c6f09ee14a45a08a5115da0e1410280ab00ca2e7c02b83a901ba04745158c5f144a31ac62c847b13ba0eec5098c6f09ee14a45a18a53151201946288241030a04e462b827d01660eae2ad85b68753180c641855b18c2208c18f82a1047f0e0c256835c840b02ac26d8a2b18be289463580a518b211ec0588c55143e284c63789dd07620fe41f188c718a2090462e84f70a562cfc5a18a4d14a62afc544820518c62e7c02b83a8840b31b403285df0e7603cc11e81850c96066c09c8c6118ae1e140db862f0b66176c34a87bf086a23ea055c4db1456317c5128c6b014a316423d80b118aa284c63789dd00ca002c0068d1118c602ac62e83bb09ee14a45a18a53151208fc10283f918a202b4079827d030a04e462b423f8256055411f8c50840b136c5158a13014a34440558c5d18b201941d588cb09b628ac62f8a2518d6029462c847b13ba284c6378d110156317427b80b118aa287c63683bb0a522d045288c1b167e293461b8b3d14be310c631873b001a002c337866b10de1d0444d86170f8a165c6fb8dd7192608143f188d3131626a44a28947101a1a64705420589b602c46f082cb0d2a08140dc43ab9456317c5128c6b08f627745098c6f09ee287c63683bb0a522d045288aed167a297c621866f075221bc3a087c51bae1d6431580d101b20e0c15087e1063e208c6308c930b6d0ea63d48630847f03cc0c240ab801a0f8c4518167069e0eac1d4845306061f044008c750f0a12ac29140a58162315426d866f16e631940528c51075a314c055809f18c2344411f4a398b2e226c46543ad8cde02c462a84db1456317c5b98c65014a31441f98a1318de2894635806515ce318c6888ded18c21b845cf803b00aa014402b8c7d1472139c27b8c5d11460eb251cc8cf1456317c4ee852b16822944554820103fe067451c4c7d8c0617642b387409473233c5158c5f143e31b44ee852b1686294c5448b3f149a30dc59e8a5f1592079c5098c6f144a31ac33780dd1c32001c70d8c5718fa1e1454d862b0c6228e42fa87411b9e2dfc16087e30d4619a4469895f0e12262a70dc20f025a061413083c10eb2317445186309c3303744678a2b18be287c63689dd0a562cfc5268abf03ce19bc51b8a3f1472290454d8b8318fa071c3348e178e523336109823a98fb0fcc5098c6f143e31b45128c6b1456317c3378c570f0a18ac31885f50e82373c16087e30d460cb447c81d7087612725cfcdc918f92b9e26d866f016231545158c5f16e6319405283f3142631bc0328ae718c237b405a8b9f18aa287c6368a2b18be3144079873b119e27742958b3f149a2afc11e819d04762d0c5298a89186e2cf452f8c4303ce333414bc249052d38564658dcf90de1d043e28ddc999b0fcc5098c6f143e31b45128c6b1456317c4ee866f119621bc3a088a30f8a158416087e318ba375c46983c10e26262c0c28961026a32ee26c8224973f139c27c84f718ae31740b288a319992b9e0588c5509b62dcc632866f15ce02965158c5f143e31b45098c6f144a31ac4ee8065014a026c0548c53016a344463088cf18c61b8439d828118ae13e42958b3d167e2d0452f8a4d14a22e7c55f8c37155208040ff819f033a071c0e281c3000e28fc5208b1b1706104c334821112c21db46e7823b0bc626325b9cb7318c618e43198cbb18a1382e4ae895f19dd35a62098d6904492dce5b98c53014a382c6284b7387e6232c26d88cf03ce181450f8c6d1456317c5098c6f144a31ac4ee866f10de38543018601005a156c2b385c3107e31846cf85dd0dc2317400684f7015e14ac59e8b410502297c5288c5716e6310c60d814b0eea184c6eb859f19913856088811d1bda3144709c63f18c136b64fb8dac9c2313dc4de4e078cd237bc57048f391e631aa6e6c4951c0d335e33483491b9a2e0226dccd709b538363348b8317d6070c51f80069bf3047430144db89b62322313c9f708f614c2289c60318c5136e26d851318bd136e313824118a2136c6328e0d18ae09f405987b30f0e38442ad8df89c2331947078e11116e0f8c4684e11907e17ec6fc4e0f8ff216da706cc510a4a31940588249052e382e31c863f18c631842ad80950142180c2fd8e0981a2003a703c8f312b1380e1d68c5c9b6728cc00343db87b60e5226dc4db0c4f065c46844db84821ecc26d86271191144e1fb88d089b709043d9851309b636ca700cd47030936ce6fb88c90c4216da688c1110ba61802289c2410f6631446d9851306fe2342289c60109b7186c464428b93ca14b2123cc5d0a263442058c0b109b60dfc123828b19261a542b088cb1c021d04632428b8516314405881231b6736cc6314a8d94b62a32700c28b18a2048c6fc45178a2e31726f6c0a3012e003a086c3a918b902c66f68c6501620a2c628810d1c0617747004e05878213dc0da4e0387e637ec700c6011bf318e46314ded81620fcc08688cb112a228c3a082c10706130c1ae48cf9456289462f847d18d506de3158631107e176a0dac6e113d608046a1852e81630a2c0868241016206d40db86911bda02ca058c28b0482136c34a88cf0ab6318c0588df8875f0ebc62e4df998ca0a2c6f240b18ac2) (ReplayFast.packedGroup 6 0x8ac1af8179024905c63028179049205c20b7c385049205e40b74173870a09240bc860502e509be1378c568c5f18bc632456f8bbe15ba0dfc22b037d06ee11581e7037515b62cd856c8ddb31843768c6a8dd3319c3748c6a83b3076462b437f86fe316a267cc5f18b6133c62a44d598aa135462d4d5d98aa357462d44d198da317c2688c5a8233046462a411d98c6314408e8c5a86f70dec62d43f198b631641f88c5087bb317462d83dd18b10fde62d8c5f07ee31a21facc5f18a20fd462d43df98b6317c1ef8c5c8243316c0908c62822b314408a8c5a87c3316c62883e118b91e4e30289a104921e4a0bbc3850c0a09240bb4175870a0924302817902e9101e1c288b90a4a05e41af840688070e14292830702f20d7c2014409870a0c1c0bc88b90a4a10220ccc19918a1047e631811f18a90446631811118b5042e631810b18a1045e631811718a11bd663586f518cd1bde37b8c548bef17dc63145f98bf2318a3a2cc670e8a31b23a6cc5518da1d346334cfb98da33ec633475198c61d4462a474f98c61d3c636474398c61d0c63347a18f42319a3a4cc6318ce1d2463647558f2a25f43aa474b98c631543a58c669337266c63647af8f5e319a3c4cc6f0f1231923becc650efa319a3bfcc6f0efe319a3c6cc6f0f1a315a3d1c7a318cd1e9e3d38c668f231e544d082490f211e2e62b878b18c91e3e6328c6f0f1e315a4e3c9c718dd09b61368c568f531ea4633478798ce31bc3c38c569b43319c6d08c568f03315c3c08c668f671ecc6334c8598ba31446428c5a9197232c634475792fa08ac2ef8756946325f43ca8525117226845184a2d92fa24cc29289a1117228b2517c97d134214943ca8933145d0fae62e8c5f07d631a21f2c3e518bd0a0e62f8c570506319a508cc6b18de284462f4a2998be31ac5148c6687fb317c63483fd18b110066348c510802317a14acc5118ce0a5462f48a9915222bc3e1411998a2046462d49d79322263446c89d192c2104a3a9cc1d1835115e4eb845713a11bde636875318c50f9662c83e518b91bae37b86eb0cd9379e041807f18c21bfe37f8c5293b327643c4866c93b318c44ec86b90cd9379621181b096231bf43808c610102314a246c13d1b71120e246848308352a2e48389050afe19a46f78b5894af235c46a8dd4819304b40644a4180fe03c40c28a4115160c7452b8af0949b235c0d086d9149929be55f8c39154d29361008ba7129529163348e0b17060b8c6d84a4180fe06145428a4d157e08ec11e8213042206840cf866917062e145208a45147e2c7400382df0825032606f820f030a03245418c4514dd14fe29f838294b70b7416d8c088c57174c3154a5394b62c422dcc5f9022e042c00780910b1616e2528c531167e2d045a18a4d14a2294c55f8c1b17ea252c4a488c5120e241442687bb178e29045c186690cf237860d0823c9b9f13e46e6c13b0eea098a6e4c5d10c5535ae2c1862a9a5f2fe4688cbbd1515342e11d823901d6037c0cf8ca699072c7c4a2894308ee1b6451c4c7d918a2fc45268c3716e726344c88b6392c2257c58fc8d711b228e2573c0cb1b91297e3a1866c94732c7c2094509869a14241d3495980a2034c00748fb80ca0cca47cc333065a00ac16a48d186de0dcc19c833d05460a9c68748c98ab6157433687c30d6a200a44fc5fb0b6618b23c2c47b0a5d182632786471a5e31420bdc17b18d5180e52d8aae89b7120c6da43e3944a25621d6c211041e329a052c1c71c19027604e80a511a10eae5c18668813b1ebc04e437d9c162632148c29118a10dd66e68c6a8503277c6eb42059a162d9a052c0a518c202743a18de718c5062e27c828a814b027434586831bd60292059c2a1063d029604e874318c61d1c62a80a518a203cc3358cfb18da1a2c341868d0e3a02cc63287af11a223241fb8c5f07c631741d8889f0e8231bc2db87e309ee189430b837506fa00ac145800f167e036c526820d157e08ea059c09d0e86318c0528de4816335ac62940a5813a0fe43d788d0813b19bc03280b118aa136c4ee8a2b144a287c5098c5f18d631b463780a518b211ec04e8c6501660fe43d882810522315c629877509f214ac59f8a4d186e062c63082050756318c39d823e8757156c6fc420598b211ec1024241838e1b340ff423f90c237f2102cddd10de232a0c5c47b0a562d045288c1b16c62aa433788230dc208044a5819b11a6235434a8ddd0a8e18242d740b3813a31940528c51048218e463180b3004e0444007863f00ae0eac63040b398a23194301855b1c2502ae0c58c50813b136c5158c5f144a31ac0528c5908f602c462a8a1318de277403280ab013a04ac028800f005a009c3018c63040a02cc3a088ca816701940588c5509b627745158c5f142631bc50f8a2518d6029462c847b013a04ac0558051001e00b4013860318c60814014802b0f7e02cc1c184ad08360d7447c816104821a52102c3b107f20f8c6288c5d01e6061427b8d470a5502ce20a841909c1027604e8c5d11460814465409d840a02ac26d8a2b18be289463580a518b211ec0588c55142631bc4ee83bb09ee14a45a18a53151202cc63183ad013a3144079838500ca061409c8c570f0a06dc02b800f119600ac44a823e813b19ac3d481b700ae003c04e8a38875b02cc26d8a2b18be289463580a518b2)))) (q (q (ReplayFast.packedGroup 6 0x9a61348c568e8f319c3a38c5491df31ac4778c6c8df7318437d8c5289bb24cc4d0892c845708ac292835f09b91e0e6338c6f0f0631922c1cc650b0631822e8cc650ba2318a30bc61718c9185630a8c648c37186c632461d8c3a319230fc61f18c931ee6328c7b18c1161e630858718c916462c88c6482c3319462e816118a1226e632889b18d133166b18c6e9147319463488a318b905b66328c5d02da315a0afcc6518a2057c62b48a198de31744508c6886570cac62c418f831e31420c6c18d18a10f9e62e8c5907ce31421fccc5b18a20fe463443ef98b6317c1f78c589963316c6e58c5c87d3317463483e918b10ffe6348c5907fe3142463c8c718d10fb662e8c6907da31421fdcc5f18a20fec62c43f398b631a41f98c588a87150c62f453d8a7a317a300c60118c517ee2fd8c628bfb17f46314c7998c231e46314caf98c633146334c9398ce31bc6588c64991b31ac6738c6e8dff318437f8c668413082462946ef98a61bbc63046f198a61bc463546e798ce1b9c630479598c2324c63345b58b6a3182380cc6b18ce1c0462946f998d61be463045b18b623182379cc670de6318237ecc6118ce1bf4635470583ce1e544998704929b2534635494f929e31aa091cc5518c6048c62d411b98aa318c08d8c5086f30de462d43818702316a084cc5b02123142089cc55022631420c4c18918a106560ca8c50820f31540838c50821f318c0878c5484eb317c62b827518a909fe62b8c5104fe317a13dcc5f18ae09ec629427d98ae314c13e8c6684f3315c628827918a509de62b8c5504ee319a139cc5518ae09cc62847ad8f5a319a146cc5518be0a34633428998aa31441448c5e851f3144629828f18bd0a4e6298c5f0526319a515cc67191a315a0c8c19118a1061e0c38c50840f081c629424384863152143cc5518a60a1c633428598aa314c1428c508523319c1488c52944f32bc63349c1938231ba3d2c7a518cd26664cc8c6c932f265c63647ab8f56319a29dc53b18bd270e4e18c6e944b31a46ac8c6e941f31ac6338a0f18dd286e6358c6d1436319a505cc6f18ce282c6364a2398d631a45138c5e944331a46358a2518cd28666348c6b143231b2503cc6f18d6281c6364a1d98d631b450e8c5e941331a46378a0918d9287e6348c6d1442317a50acc6918de285462f4a1398d231bc5098c66942f31a46338a1f18d91ec63d88c669263317c6368a2318cd15062a08c5e8e0f317c6338a2b18d1166e62f8c67142e31ba2a2c54518bd0b56499859b03ce1c1a168c30706be0b420bcc35f05a904a61af822b02f2177c09448b998ba3384628440b86be0c1c0bc88b90a4a102a14dc22b0f2a09240bc852505350a7e115879502f2079c292829e916b339462e4605934224c22cbc59b0b2d16663028598870b0e1445c8605116922ce1c288b9134222ca667cc6f199e3172480c97d120123fe49988fe8c5b18b463243a7874e31722c6cc610b1a318a63ac5df18ea319267acc6b19ea31ba4bcc97d12f131de3028c76916f0e1430289a1116d25ee4d0897a93b7276c6374cf798de31746328cf718cd13864be822b0a4a1382114c22b049208a20dcc22b03ce06e214cc7950456079c2928249053133ae6368c6f19d631721adc35f06b50d561aa8c5a853b0a7462d4399873231721abc35718b50d3e62d834f18b90d661ac8c5c86a70d4c62d435d870a0d724cfc99f18d90e8e1d18c5c873b0e7462e432186423162191c32318b10bc662e82f118b10c0e183830287370e6c62e42fb85f6317217cc2f918b10c161c2830485ef0bdc62c42f585ea3162193c32718b10c961928c5886030c1c1c2830085ff0e1418382fe925f24cc49741e183ce09240f041e383ce078a0eec1e7049207720dec1e7045606f24e6cc6f139a31721a8c97d0a4a08ac1af83508937079c2928307093523f64be893311f9127649981e70a4a1272262cc6d098a316a25ecc5b097a317a1a6cc5d069a316a260cc6d0982317a28acc6f0a2a3172291c5251342092429143a187423172286cc5f0a1a3172133c26718ad09ae1358c56938b271463745378a6e317a29ac53518bd14ce2998c5e8a430e1429289a10a41147e1c285250492147a28ecc6f18ae147462e45178a2e315a288cc5f0a2231ba14bc22b0a4a079c0bc829699fb31ac6378cfd18cd18a63148c648c6318c46324cff98ce31bc6288c5d19fe3192639cc5118e6315a2b5c56b18c51576631855d18c131fe6318c6518fe31822b3c56718c5156e631855b18c115a62b48c628ac7158c630455f98c6157c63045618ac231822b2c56518c1337e6288cdf18b9338e6288ce318b90cd619a8c588417082c629495592aa31aa4a9c95318d516f62de8c608b7716ec63045c18b8231822dfc5bf18c133e66358c6119f2319a2dbc5b718c10e0e1c18c5a8b6716cc630409798c2025c62c40a998c231440548c58814331840508c52814f318462880a718a5349e6938c50814731840518c588327064c62840b181623182047cc51011e31620cbc19718a102b618381e702f202b2057c17903ce166c0574405860e14941c2835f11721012169c30705a532266338c8918d517ce2f98c628beb17d463145d78bae31922eac5d518c5176e2ef85da8bbb18142ee45d398c6174c63241df83ce09240ef412786be08ac2ef8126824b) (q (ReplayFast.packedGroup 6 0x37ec7084db59b86132c50b88cb1b6a3852708c4cb1196370c50b8e150caa38426dac2c51b69385632187409c270b5c1cb4e1191ee0b14707c55d0fc537f608f800e9bf7132c50b864f1b8537e627b852c9bef294c6274def85e631826f6c0550609370e6e1893298c310ac6304de9886210dc1964dc39bda02a450b8a091196370c27b8de89b8737b45cd8a1701522864370847d13ba026c0478c650a5e2d145de8bbb1b861e7c38e86470c76042c6454dc3942e28244658dc30ec61d04162842b065937b66e18d9e9bd71d643b1876702be18ba6e1c933082a285c6e180a9011e232c3fd83051bd318ec4514de796922d1c2984ddf8ec61d9c0af8dc89bb31aac63a4dcb8d821b6c2df4dc98eb21d8c3184dc3886636d621583348227041c089800e9b5f17443174dad911a38426d5c4f50a5936a63238a169b3f0cbc216833298cb319426b4d9b8762132a6c7cd67066936362c38630978b1eec5f28c0f178936064f58905137d35d641d8bf118722f7a6b5cc1b183a3122637c115013631ae00782f1065d31962158c6498d3202c4a44c65878e0f3c1e683b50762132c50b8c6518b2228c16283350c7602a258bcc2b162e104a633c1d51bb2104a632c3b1079e232a631c845133d3186219832c98bf1fdc3024c5d8dda1be43364c5b8c9a18d4629c7411a6d22a663288a918b9115e22b8c6e8dd7314c3758c6698a3379c63349d998de27646324b1198d62c44633448398d6120c62f453f98b614fc62f462b98c618ac63245b998a2318c2dc8c60860f0c1c6ef44db98be316c26d8c6a813b31a462d809d18cd233e63488cf18cd31666348d9f18b90dd662c837518bd0f8e6348c6b07c6319a6b3cc611bda316262acc551bd2319a6b1cc651ad631825cfcc63173e319244fcc6118c6227c632474198ca1d0463448c998c6232463045df9b5a319a0dbcc650bbe06da62bcc6f1aea31a24a8cc6718d225446354247848e315a284cc5d18be142462d4d5998be36d462d48fb91f6316266ccc6919b2316a2eccc6918b2176462d48f998c23604629435f86be23e462c409f98a6027c62c46098c12314a6abcc631b9231926a6ce0f18c1297e6318a5f18cd31b66368c671b5231ba69dcdfb18d125f66358d3b18cd06be6358c67035e317a0becc6f12fa317c0be8c66912f316c62e8c69112e31621cfcc5b18ba31a41cf8c5885df316c62e82ef18b134ae62d8d2b18d1322e6458c628137314404d8c588133314404c8c528b2b16546294d3598c631846358d4d18c929c66328a7118c5346e6328c571aae3142466cc6918ba2334632445b98ca318c628845b18c133566358c6318c233546324a3598d6316451a8c50997f319462c8c51197e3172684cc6918ba31bc6b38c588493318c6c78c6c844331441108c5683cb31ac6328c610492079462944df98de31946348c5109be316a682cc6918de36ac6324d0398d636bc6304d0198d231446e18c6c99e7318c6848c608a17317c2858c6e975731ac4be8c6f1756319a21ecc55087a317a4eac97d18ce27546374ccb98de31746658c6899e331ac6828c66898f131c62a4ce79b1a31aa3bdcc6918da1dec62f424598d209146374ce598d631bc6cd8c668a4b340c63741e7860e079c2928d0099b731a466d8c5a915722ac63248af98ca22bc62e48ad98de22b462e489998d22264637489d98d2227462e4ca19a6a3192452cc65114a31ba453cc5d114e31ba4e7cca118d12256632889518d1224e637889318d125d64ba8c6e92e331b44b88c6e939327246374921924231aa492c92518dd26864e78c6e924f249c637491b98de246c63548f591ea31b247bc8f718d923b663588ed18d9264e4c98c6c874b0e9462e4929925231ba491c92318d5247e635891f18dd23c663588f118d925de4be89a112ed080e1018c52890b31642428c528c4b189463246218c4231922c4c58918c11616630858518c9163e2c78c64923b24746354ce198de31b46358cf318b922c66328c5d116231ba28ccc6b18de3174633851918d925ce637897318d9146e637851b18ad124e6298c5f09263162243cc6b090e3162244cc6b0912314a248cc6b09223162247cc53091e316224ccc6b18b21264629449798d6314c24b8c5e89af31b426b8c5a8993316c2648c5e899b31b42668c5e997b31546788c6c89a731b462a84d318bd26564ca8c6c933b267463644c398aa130c62d44bf98aa12fc62f45398a72317a64acc61192a318a381cc6118d61c0c62942cd859a316a160cc5b05823162163c2c718b10b2e1658c5a858b0b1462c437786ee316a164c2c918b50ca61948c58865b0cb462c432f865e316215ecc59057a316a15fcc5b057e3162199c33318b10b0e1618c588903317c2408c58891731642458c5e993b31ac64e8c589737314c68d8c50892b31ac62c849518bd24ce6348b9b18a117fe2ff8c628b17162c63045938b263192496cc6718de32f462e409198c20244628409598c20254629409398a6024c62c408d98a60234628422798aa089c62b46198c323192311c62318c9054e62e815318a1056662e815918a1056e632815b18a10556632815518a105ae632816b18b9059e62e816718c90546628815118ad058e62e816318ad055e628815718ad05a6632816918ad059662b816518c909961328c5682bb315c62e815d18a1) (ReplayFast.packedGroup 6 0x9a63fb833300a61172133c065010601fc0664215830a2a145448c3917ee2afc567823d0476098c0cf819d041e37fa066c7030b7d017651580cd0c9a01720ddc66905762e145d88adc80bb107413f8a2b04f2017423c80cd07aa0b2c21981950442064406e811d0216323c0078b3f167a2d045a18c39188a30745fb8aff160e2aa45768bf5042a1c74391879b17061904329858717aa09b403c8267063209a447b81bb0d121a442de426d9456190413f8a0506de231419b886f18e609b43c78a5190fe338a47bc2a70ca6190450283d508f2105445d83611976294463988f7115129463c7878b14a219b44788c5d0ab61a5265dc64107aa0c041c887fb09ee1e3c63942699456194c32085870322018c1348e3484cf0b5c184806306e60da4133884d10b20cdc16783a497ab07fc18e81c117930b5c0314b83903e20843208a438b0e28ee62e85be917f31742c6421588f2323c5a28bbd17762d0460e8aed167e30e457f8abf007628141ea80dd047a08ec0ce8cbb109a216445f8215042e28ec0fa8d99170a2ec45e48b1d0f76104c4048d9c947711e46478a05168a2ef45dd879f0c82194c3ac8e2c917f2cfc61c8abf047a06840ce823b168a2ef45dd8b41183a2aa459e8c4517aa2bfc0038a3b147e290c6078beb17622ad458d8b8317921eec4048db5044a366433484a30f3e1a8434f86a3117e0da466881fe9b6b2d145de8bbb16823074576871304321e7c20981f51b3b0b8418e4cbb807603741b784a30186001c51d8c0f156a0894389879f0d821b74320837b8b0e16fa165ca0501ba1cd42988b3f18722afc57f8c37047a08ec0ce864d023a042c42e800f06de263401d84a301861c6465d40cd84fe09e402e81951456064420e80cd1b6a0dec1658a45945e132a165c73513fa11e411080dd148a0b2c00780b502120f1c71e88670a6237ec59f87c518722afc57f8c37047a08ec1b78991131a068425188e912be08945b8cd9d17f90b2e39a89fd08f200ec71483bb09ee14c459f8b3d168a30e46228bbd157e2dc45838bbb047a08ec3cf819d0342191c31a87590ebe1d6c16585870cd221bc6fd822d0b762e145c187c50b86151c5d88beb0be22f2451f884f0f76001c16e80bd072d1f5643087d5132138a631a8b479146232a522c73513fa1b0436386dd0da617042df8547148a042400786350b0d291623c80dd078e049c4338531016a2cfc59e8b411872311460e8abf15fe2dc461b8b2915da08f411d837306de17c44c6819d03da07d415384a30e2e291418e8e0b1ad21f9c279844886f736d460d873513fa11e411086df1c5204240078e37177e2d245a386270a560eec27388a106f6325a71bc79f0c8e18d43ac85871c7138a609380d10c6a1e3c662862e9b6b0d4408e4c1b944a132a3e3c9a91315033613f827900ba11e421981951456037420e8c651b6a38a471b8a190dbe033408e810b001e14c401d8b41168a30745de8aa915da306c5dd8c91119631942988b45177a2eec5a08c1d18362cf46228c43167e30e457f8a1910de23dc3a08c590ec636b427b879f137e3604391872f121223444178dd5195a1f1c4a548f791ee383a648c6df010a208c0ff8201063e25244a584470d4e06841538c911be639063ad879e819b28ac71b8a1904fe06440ca8e29019a232a71fc5870c5938f639981270a6203445a28deb1c772ef45dd879e9c6f06542654e299412132a6dac9dd099501760ca8a2b04fe01744ee8a050995017602e8bbf16922d1c71445218b7616fc342856e80bb105c0c88a2b04f206542198521044236d43cf875900ba193432086530216003c716c5871c6901760ca819104fe28ac20b8279086614846da879f1b3e1d641108e29167e2cf45a08c39188a307455f8aff160e2aa460d805d05e2003c08580d10c6a228c3174db5832228ac13c8195086609fc399810b001e38a459f8b3d168230e46228c1d157e2bfc5838aa9183601741788d9e8a431b7c718405d8442037420a84171b3e0b5c7168db50e6a08ec1068e310dbe1e7c3ac8e3700c2017413784e70a4238e430686350c1e0e5c1da811c9c7333143184e37801e0c1408580d10c6a20041164e2d883a105c7168e31993a0cd2716ce31001e0184716881d1c6e16ec2df86ab0d0a1c12716c6df08fa2524716894a9c6f193440e85bb0bea19041164e2d80760f0c716879f0ca6193432087591c6b08b4719c5f50b7538c6326810a9c5b037439a87330e5e047465688eb19222ffc3538c2b03fa07fc534819d0ca60222714c433032a28ac0c8827f044238a46cf833508be14c429584e71c5a0ed4178800f0216033c64b8635114538be4af898c9c5b08840848c6f023a003c27b80610c6a3314715c78f0c6138a619a845f0a62323c1e1810918dd389e62c88ca9c4b315c4654e238f1e18ba6fcc3b51bf13886068862e9c3f174470ec5930f85386e61c8afe859f0cec52d42cb8ec6161c6ef41e3943232da094c80d129103366e189f1082a105c70d8dfb11ee38743f182cb059e04a409382790442191c31a800d019a16ec2e088a30d5a188429081e304dd3876399847b18ca00cc327822109ae14c409386470c6a2d140688bbd17761e7c3ac8c7b04591a4634881ba9c371b7c70c8279006604a426b4e198d821b6c2e04e158dc20a42708c7011ae137ee31a87409b87))) (q (ReplayFast.packedGroup 6 0x2cac2244a6596521122214cb270851298e590842894c32c942144a5d964610a2209cb190825013e532804e94b3298c0274a5594c2013a527ca5d009d009652c80249497292c0124a3794aa00920baca4f0049001e51b800682e705d4006817299bb141c66e4ab193ca2ac20dac47d03690b0e3de82c29603218c580495987d22562702c0811c0923461d988d082fb10540be4519940e1462134c2f704d11236446848c99c3281c6704c6f87ce31ba66fccdf02b932263608c889b6f1abc6db4ce58cb23392496c8b512593ac636d8e148d2337a43484dd38272374a62ac76318a9143e36f850e946b196451a4c9b88f6326a284c3df0a11366e1ea8d9a99fb1ba467e4eaf9962132a6f7c3e91bdd3ab61f484ca926728244994ced943224ca117c22f19d93aae1fb877a990b0f846424de580423792754ce0b136d3a9e47c858c9d4b1bbc2db4dfd821e37f2751c7510cd93a860b2800e9d3f1a0c3aa4e9d8ba618b274dc2d91be53a6646c89469d2f0e2418c4e9585b20c72749c77f124a12da748c6fb19a53a3e2ad866c9d1b01440b74e0d848238340ff4e8b86722c72744c2a3063d3a1e0e3876104c53a1648389be9d0705e41974e818d5a16ea57acc2b15e935ae6ea894895a7277c6fb8d6a957f083411d4aaf9cf61e7c108820f176a2efc61c8b49157e2b4c5578e7f847a098c0f48bc69baf1e542de4d6b93be37546eb8d6b129139f603c82a51b6539ee11d826103962af21afc50713be1e7c1af8bb3120a222458dcc4516352b265538aa51872311455f8ac91887067411e4c378efe19b25e3c1ff040207140e1819f033a329a5b9c9df16e52eee46b8a92965f24244a44b1b988626fa520ca5f0bf9275e0488d270b6a003c08585fc86bf277c36f87670e6a1e7c5da8bbf17662eec61c8b49188a2ef461b8aaf165e2e446108991131a235446b895f12ba382c6ea87bb038e2f045e386a9184e2fac5ec8b1b13ae11ac28282411292112418885a3104d0b2e23f824114810b0e179832d06660d7c16182ca953b303c54e4205840a173a5b3cc2716cd39e60b3800e9cef024c73ac2f106652c0646a82a710320dcc3ed8b01183a2f3a739c903137d37de19e895d110626f46fb83949ce3174c47c4e6f8abe16ea736c905129134763dd857f1a3a2f0a735cb5f17622b92734c7eb0f76209c5e08c2717b1399e16e82d91a1d2d4628883a6960f2fac5a84aff876e39245428a831872311457f8b071ccb36ec4684e638b760cbc6cf855f02f137ee6fd85ce9b23240c6c84e618d561c1272fc8d71c1539764ad898c9cb704540074b85970a19a272cc7830c61395e0e281fe9cab1bbc336449389260cca729cda11ca305a43184e4f90323322519c1ff048208040e281c3000e28cc51b8c2718562a3c6058919128e236446b81b29c9b01fc47d47cb8fb21f2a718c2bd1c6128fe54781b293a307140e181c7000e28dc51f8c2b17d6302c58d89d11a41392e64f8a84957308941a58ab917622bea724c3c900fe0612723c3c903092c165a48b049c8b1dcc1314e43854e206c6d94e3d85ba0c726d9cdb306e538de6228b07059f0b3c1ca4ac987662b245838261072a0e5c107833d14b538d63c0866c9c5b1df43364e298dfa1702707c33906dd36fe1518dbe963b2c742094dff8b6e170402b85989bf7291c5b74df18b0616da6dbc6ab096f32946b084b712f136d60cf81a111d136ce18f8aff18722baa6cec467063936666138db69a13309c6d94ce398ba19b4669c55b0b6d0b3e1cb833d059d33460b2862e9977071c13144cd8982133420d4b0d8b6e2c342df47cb8f960c7a586c02d0add2bb6151837295530c7c544cb4111ef3074576479d99a60e5225cc5bf0b821fe43f087c287b712b41ae426d91ee2aa4136871d0caa193c321879d07b62a24259c5130aba31ca1edc4cb141213dc50c8337119621bc42087410aba144c2fd8121019e187c30b861b001e0d742dd84b30972025c029826f0f0a04e41ed499997ee2c3247bc71d11ee35743998998991f0b0470748f791ee2a241c182c10c8631ce3a088ca91ef1c7463987310e6a2a2426a8383191e23dc1694c8f806e144a639cd5d0e661c744ccc6550c86132c46587411332157428983810fc52fd61508382970717444234ae7830a019432a85c09553134439a84ce95131cc439a8122908b10dc3ef81788bb3176c31644bb9ace0cba245c10d1c0612cc1ad426d84da1ccc398848b079a134a245c26d0e661cc46ae443d908a12ec1ae426d87621c741368735087a122c26884c509ae0f641e0841b14e617642258959069e0ddc19786551acd25661d383a518b20b041c1832f0d13014457345d994e60cb41c0839f0bb1122e1d883d1079a0edc50f84c1099a122c20d8a730a1a1a244cf869186be1f7c1964689883629cc344897b1a111a264e78845074d12fe14e87c2887b0f4c1e484d0860f1f7c183426d84da0f4c1e484ce84db09b41d8843d119512066f881d4887b10f41e0826d0c86228a21ec71d090210f425f84cf04da0ec41db8c59139e1a243488c59065a23de3f085128d13043c08f800f06b60bc41968333058a014420d850d0749120624083b7099d1206344843d890210f2344c6890d2329cc21e468987621a24199832d00560b2a344c50d08790b2e1d389591c0509b61ec83d1099d) (q (ReplayFast.packedGroup 6 0x3c1411d822101220834137805f0b75365613c85ff0bba31dc06b819904de01946ca4f3b9426132a79cc47d04f13cde36f80a71c313c9e7918f271e623cdc05481991196315c449855d18ee17fa79bcf230996284c79887651e3a28244ee871d18363c845a28d4f0f3e1b7c05388cb1c32157462b4f358b323cce33587549e473c8c798ccc511952fa61da847b1c9e25244a582cf11ae223c5f483aa911f1fb444788511e5f20cc4c64f2d810a07fc18e844305ba2462793c71d1e3a306c08b8f050bee17e479380910996284c79587590eca331477b862e9e57132c50989dd119638644508f259e4a1e7a794cf21168a353c70c879e9e4f3c8c6628ef7196e18bc31689dd14261d644e380610db61e7c7018f25977e360c6d54f23899618ec5094dab876a36aa790c3c70c4d3c7e152831e959339ec564820f04222f1a78eca1509953c6e5b68afa9e33291c5b785cc8aef2e642bb89ca9e2f156c3ca8f158cda1dfc3d94f138b7e003c2c5866c9dd301447744f118e9217447774f0f90f621d465a4f0d8aba17ea44fc8f901a2227a785c16b012a3c262c38bf69e0f002400681249e0b045c085800e9e0723445828bfa9e0322ac45287c29dff2e146098916804b067415280249dfb16dc2df85f50d12227a77dc79f177e34a45e6c26104c6083c10881c5194d116e289845b0abe3bdc5e64ef9872e0c7447b8b0a9da321641538ed09def056c0aa800e9deb32ac5238cb512d219a2779cc1d1de31e543d94eef8dea1ecc3be87830cda23bc4bdc99f096225ea33ec67d0ab13af630085d31d9630746b38ebd18512f5e31486310ba6359c5eb4eed8cda1d3e3a78c0e9d8724743c48ca48d23204c4038da48b6b1a446b8445b8c02255c22d86170ba616d47614eeb82b605542ff8ee9805a003a773cd270122003c772c5d31dc717fc34587549dc3349c0074edf8c0216d469a4edd8ba6187c04d81989db7344c2894ed98a26322c3f0805506592e0630b85831d252b1e5638b809daf1bf451487b29dab1df430d8e929da72c7c6418b8518462c7423b819f08513b464628b8b17e53b3e30b8e329d9b17cc75f4e4b81d606740c28e4b04793b2e30085b51d8d3b260d086d911ae2ccc61089429d8f18044ab85d30f2a1632762c1a10db2235c3408aa703f5344e19a83330fc2344a761c5130b7e157c2ae855b17c21c14760c00f0f861ac43fd80629d7f31742db45b58c36185c41f8513191615742ad85b500a61f0c3368ebb8fee1afa759ceb31d763af4314858314be18042fd80cb0066003a75ecebb0c321e5463f85bc9d77016c75b4eb38efa18747594eb98ab617ea75bc7950b7d3ad627f8b229baf375c2c385831d660344007879519e53ace52f8e939d1e17ea6ebc62d0bea375a72ac8f901a218bc3d0889e964708444b08b229c0b1b346d1c90712910ab65c283ab196a0ab46d84c6f849607e2622c6010c5e1df452f4c3994be19b42b48512985717442c8859314be19b43e185670a2530a660e86310c5e161c2c185d3001e297c613c55f0a2530763be8a5f0cda303e2ad8512981b157c2ff85130c3230063aa86830b792ffe5f085c097ef18b42fa8be10b7904860888121001d2fae719862c97af186430e8bd718fe16ea5f0c6fb1ca92f5e02c858717ae2f7e2ae85ba97af17443e185bf0b76200c2ad8bd38d5e19b25e8c5ff0c02156c3aa4bcf82b602442c38cd50c592f360cc8d270122003c2e985ff0b6618b25e5c09b001e20846934bc3923e35625e0c16b1c0601843184bbd8df2334a5d8c6010c5e18b43598ea288b702ac22d4baf88fa38120bec59b02f92eae3e08e92848b28941224ba3941e2eaa246c3b709192cee0848c6e925b19344964a8196762a0253dcb3b14f529b659d8a6c95332cec54c4adf96762b7a57ecb3b15f92a8e59d8aa2970b2ec45c24ba197622eba5bdcbb116f52db65d88b6c96bf2ec45af4b5397622d4a53fcbb114fd29e65d88a7895432ec45504b5d97d62d7256dcbeb15b529ae5f58a6a95f32fac57c4ae397d62b8a5cccc0f1b452cae6078b2a8827303c20949cb981e272a5cbcc0f18192e566078c0096b7303c5ad4b4f981e2d3a56ccc0f15b12e266158b88965330ac59440079856001a5c9cc2b18512e1e6158bfe96d330ac5b44b4d98562d3256bcc2b15ad2ace6158ab2952330ac5484b57984e2e1a5a4cc2716ad12a65a484a888532d24214402596920092563cb49158d1aa65de86a896672ef4599404f977a013a51bcbbd146d2b165de8ac497232fdc5c84b8f97ee2e3a52ccbf714b11fd660e87f4971730745c54b37983a2cda596cc1d16592c6660e8b1894bb307452e4a55983a29520bacc1d02e920ee61c883a8fb730e43ed471b98721c6a340cc390d012c9661c8b2494c730e45314a4b9872292a59acc4516692c866228b2094cb31145324a4f988a293a41dcbdf10752e465f0883a8feb2f5c3fa47db979a1f6a5c7cbd10fb52e365e987da97172f3c3ed47bb97961eea5c4cbc30f752e1e5e087ba8e372e8438d4b8197461c6a354cb970d512dfe5ca86a896732e643544b3797261aa259acb910d511a065c4868096672e343404b31971e1a02596cb8b0d0119a65c3866896572e043344b2996fe19a2254cb3909512c9e59a84a8964b2ccc2544b23966e12a2590cb310951112659684489633) (ReplayFast.packedGroup 6 0x1ec3a98b3f1a5a386c6c18f751eee3e347bd8e0d038e241c70285a38b462ce27c6c7291c5d3e065578f811f113e2e3b6877313d6141c2958b3d16821d4c4a58949121226a452b8b1f04220d0c5904f89823a132c46588950e821ebc28986010fc2174c1ed4f819ee6270c3b68773155e3e0406e82911f063e1e4f58dab16821d4c59f8c9f08fa3dec7c2c85110c631a40d08739047931a65c28dd518d232d27c0caaf1f023e0e50b84ca9f033dcc4e189eb1b562d046a08aaf052211f403d88f7167a35bc1da876d0ee63dec7bec85110c63df27bfc94b14ae25227becaaf0522270c28388cb099621bc3d786011dba208c042831d059e04fc52d4f7b9b562d046a08b3f1a5a386c1da8f751eee19a47bcc47d00f6291c0378e0c80f7067403d82009eef0cec072836e9eeb235c39c89909ee72abc5134b538ab22d4c6024f718e6a08ec11e82131edf083c6744f69838e15cc4838b36955f18ec7b48aaf1e0a00ec08d811d01ba3d6414786db168e0d7e4e18f590ef6141c4f487670e6a0d7c3cf885110c62ed45d98c9f1a6608f411d819d0342083c7b6ca47050222243dd4f698c762d1c7b48f55155e046c08e89c313e236ac5a28d4f167a34cc59f8e1b076a13e406e87670db61e7c39787230c76232c4378741137e26f43e28dd5067a3dae417836e9ed32abc08d811d13863c1401d80dd1eca3d9e31d8b468337066c1054f658e6a27c427c8767076a36ac59f8b3d168a327c70d8d2d1a66353c11e823b0f3e084c108820f0db61b7436186cf1aee0eac3348a8f17fa36c46f281a706e61adc68c88631c1622247b1c911137d3d7e4de8f4f12ba36927adc4771ea3067c1004f4f937e26f4140890912c206847a78d6c955f18ec5574f2389961cd450c4aaf968e3c8c3bd89c30a0e3c8c7ac86db13d22abc144828f033201943b387350f3e2efc5d986031a66232c4378741137e26f43e28909120a25744b082810f76068435b8f4f88ee0802791cb47138627c455781991e463d5436d8f4f177e360c79f8b9b011e0a6437b8c8a9e9f3c8c4e189f1155e06643b3879f0e3a3d4464583bb011d3c8e7918aaf0332270c3b38f5f168a353c7a78f5a9ebf270c27c81991ebe2e6c1dd828a9ebf270c4f884f903320a647af808f1b8e322a7adc9c313e21e7c38e8f538a2618044ab85d311961d043f083da9e473c8c7a986db1ea93d4e55789c313e23c8c6d58b451a9e0ed40cc87670f3e3d464e184f900ca1c7428984cb1916151c50c803b011a023c23e81b510463cfc5a08d4111ee2c543a98241063a0c7c2d7894b05ba1f5c2118581190e2e1e5c38b589e472abc0cc8f231e9f1b7404c808d050a174c7718c8a9e47270c4f88df9168a353c5a088f71a822cf469983b509f201943b38f230f3e1c743968c8b011e232c23c886f0e8207fc4df89bd0f8a071c79ece0b0fce38f2791c9f117360a141e387351aa20a2a77dc8d312a92abe31d8f230256270c77b81610022141c79e828f05121b7426889c31eb227a414787671ea61e7c5df8d2904c2098c10781c31df6272c23b8a7502062aba79ecf2302aa3bdc0b08f3d02563d6c7a88f550e3a270c4f880110ece3d8c59e8b45039635bc6a7879f0dba0a147a783bb057e126419a4f6393e2141c0c5852b0776117c7b0c2bf06693d7e1dd8f5d88f214ba7adc9c313e23c8c0b087670db63cac7a8871d0f3e2efc6c18f3f133633627abcd831e7d3c8e31d8f230ef63c8c7ac828f1dee00440b0812b13863d4c7ab4f599446132a7abc6db0512141c3b389e30f3e2efc6948263038a070c743826106be08441098efb163e11dc0cf842906ce2aba7a9c73505113c8e7918f531eab28642654f5382c2270c4f887670db636ac5a28d4f0f3e1c747a8c6010c3e232a791c161076a270c4f88ef7002204ac6d58b3f167a2d1470d81cb1ade353c6c58f23050a3d3e4e185070ece098c6c589f10e6a084c107879f0d861b3c1d58db100920e5c7a4c86f11953c8e28387671bee1b747438f230f3e086c19d8e250e5a0eac1ca886311123692795ca4513853c8e13186dd1d0e070c3cf8db10e5a1c841d54e25867602e41b749c393863c8c2658a131c4a3d2408b810b1e0a088478488cb18ae224c2ae85dd0bf53c26662878f1b1938967918f1d18363d2408d811d1e0a02442658a090e6a061c14c8f090eca38947954f09998a3c22712c55d1c493d3621982d29e970a941b94f499e46270c63c8e24910b13d474383ab1b4a0cf444283949d07367c7414f43838a06cc0fe4f2d90463cb44a44d91863a36444a44f2780ae322a6cacb5f1825270e793811d1e863d242658f3104e628ac50489c3033208840ab8151138b157c2ff85dd0eaa1f0433586830b3216f24e1cc1b1e4e3d0c13c8f4914561b7c2658f1d13ba3cc479c811d0152232c4508c57112627144e183bb0aba14c46a18d949e933d0c515863b1e613d1e15f83829e8b15640eb8aa316a93d0e793811d1e3a3cc479184cb1426232c62b88930aba17fc63b81991b8e0a640534f4189ea0eec13082630426083c10883ab15f20d24506838f05b2120279fc4f507761e1279ecee9005629c41edc3db07053cde0af8e229e4f306c78e8f271e721c7479184cb13ba284c79888cb1142315c44989c3138a0ed42ae85311e6e2cfc5a08c9f1a82365406e811b022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c4f4886f0e821f141af879f137e1c743918909120e322c01d8df286bf1b6c4f4875f0eb62e146348ae5180a1ee419e88eb072a0e444a3894b0086111441182ea8283270c0a0835f1eb213e422d80dd02360474782803b0122132c46589dd144228644378f711b560a2c29583c708be39d27b8c7350ece2cfc59e8b45193e34cc6a78e17047a26fc3cf86770d362ca47b88d31973a1b9222dc35f1eb23dcc0a0845b1a62029c14c8dc71dcd38be3908e2e9a630d7c0a0845b18ba3de222dc14106be116c0538703019a06642e08cf300b60a142ad800f01aa132c30087551431116e14c89c313e213e43b3814106be132c4658a1910de34c403280910152349c00783bb08f202d42978b3d1682072c6b78d331a8226f44af89611f26052c6c58e871b76116a7c9c5d30e823e262ae85fe9a6306646988f8902ee016c51d4f8981aa371c3004d319dee1894737445b9a623744100435f86be39fc1af814108b6132c7c4810b1e0a02443d88f849f2332d47c7c8871b013e261af814108b6132c3d78ee69ef306645e4ccf31171116e4e189eb09f20d7c0a0845b0236047478283b51b5600ec59e8b41039635bc2718d3317921dd40a5888d04c609844df8d81072e0e546dc86a70426083c19e8b690afe2a2c68e8b5916c2236c0038aa305663de422181d49ef311f40e281a114ba2c5a5b4c6130cc217345b48b7697933c1404884cb138b161c3d885be88b70d7c148814106be289c7c189c313d613e423e845b0a56019404880a91a4e2cf45a0800f0776072c6998d4111ee02d412088cb10de27143ba814b04c609846d689bf1b02070c108821312ba2f1c36c893b055a0c7a4e2c4cb01221ebc645445b82820d7c0cc84cb0f5e1ec4289860119e6156c06a8f1286bf05044e1876713d20d7c2658f79143e116c06e811b022e3c1439a88b90076024414786df0f3e2ed45db8c9f047a08ec7b8819d033e08441078697038e241c6558b1d166e10ec2358505163215c40f08bc888b73de40a0835f0996287c4e189e90ece3b9c22d871d051e0a2436f879f177e2ecc3018d33138a019404880a91a4e003c23f88cb016a2f1c43784ff1efb25844de49c5833222e40ac815313893de60a0835f1ef2046c0858f0505323df27c3c2d702193e1646589cf0b193df604888cb139e2f842c64f6b9baa20dc7b54f79938605041af8f69899628bc4cd8ee798f2389a1afcee706be0a3a2d0c3b3059d0d7e77385a11e0a00ec08d811d01ba1b7c1af4f2b886a23fa773c1410b42046c08e89c313d20a647738a45155d3b9e7828091022e3bdc76dc58717ee30365ef87408b4316842a084ca88b7116c2658289143e3b9c0cc8a75981a3bda2d0c9c30a0e27a43b381410b42052c4468a750532029c0cc8a45155e3b6c1dd8f3f167a3cac0e58d6f1a661b1436883951b5a20dc7a04edb9db6132a795c88d0a0e27a43b38b3d1e5634cc7424edb9336232c30080d51a7616341048eda9e5722340a5850713d21d9c59e8b450396138c6998d4f1b16098c6d689bf0f3e1c64484871d0e5e180424085c316bb012c3094aaf911a052c2838767076a36ac59e81cb1ade34cc6c58263072a0e5c6dc8dad137e1c643538049067a110c4b681d5154630ca53ac2850b423cac37b86010b8605044e18d5d08fa22340a5850713d21d9c1da852f167a072c6b784e31a66362c1318e87072a0e5c6dc86131b5a360438c80490676169e111857f16ba2ada2d0c1411386116c2658a2f1dda1bdc2c18299014e1bbc0cc85bd0abe3bda0a0caaf1ee62abc73f8aaf1386050406e811b023a0a447be8f830eea27ac27c847d0a562d043708f690ea62cfc64f8f791c2e3e120a0c9c313d613e45578a270b421dd4148847d0dc23e247c1852b167e2cf45a08b45193e072c6a087531ed201ec0a0826104c6169c7c341418256051c0a081991b62272c0328a750402040c0d08e1707553e1e13082630426083c10881c3038a291c5e38b1f0cd207a47c34f89955e0a44370847d138616843ba8a2713d613e42958b3d16822d140e58d331a821d4c7b4807b1f063de442888631f1e09841318f890b4f084c1078211038a2f1c58f85a712953e3e3ba89eb09f204ac0a38141033236c465580651e9e221c65a4f898dc211f44f584f904c2098c1098211038a31a458f81a11f0f1ce45994f798eea27ac27c847d0dc214ac59f8b3d168234b40e58d411ed23dd47c686691ef23e060a08c2b841e09822d0c5a1155e05844518199196e31143d787a9191630ac3184f7d8b422d1a7bdcaa31829168655785a11ee7288426545a1955e168473fc7070995385673d8211041e2cfc59e8b41193e072c6a08e7e8b432abc70a85a0971f218c5c745a19ee62abc4e18a271f060a444f5847d111a052c3ba85070a562cf45a081cb09c634cc6a0826104c636b403d82110e32083c0e1895d1e322f1c2d086129ee72abc14886e1155e3dcc7c44b7b88fa27ac2958b410ea6252c4a488d711aa24146ee888316f53dce7c089c313d62abc7b980dd023636ac5a08d83052235043a9847d1ef63e0c4f58dab167e327c70b8f869ef7071c4838e050b47168c1204f73955e3e0c4e189eb0a0e0ed4557829108fa14bc5a08d411ee601ec47b8b3d1ade3e047be8f7a96f732d432ecb7b0cb93dee4f58507076a11f42978b411a82) (q (ReplayFast.packedGroup 6 0xe52261c95f1f1a1f3c4c5435d912a1d0428986010fc2174c1c184c306b93ef62768b1c9f7714b429884f309da11b435b4fb98ba6122a7a8c30b06d13a2e5958d7717ca2a3c6f28def86d20dcc19e8868941b2a6c0ea495989022e147458a0c848f11cc7a84163848e058c64b44cd86760da2190c91f0999027e1a684b10706256416082bf06420bc41798c590f86003c04f80d5108d02be15e842b1bde10d41c18335053a02bc3e1802d0fc53ede15f8fb5870612b41ce8d9f09c1027e1cf82ef192e0af41a7809f06693ece55081d49f63083c11d442187020cd2082c42102093ebe4b0898a9f5b285465b4f35948e36c43348a9f03423cd27d5c5310a5a11c423284eb1ad93ea648189489f4f0cdc1b44fa591b23e927a2c4431e892e2e6558cb511ea2e2a7d2c47512953e8e19e8da49f43195400d4f9f939e232a7cec56b001d3e6e3c5866c9f330e1c1b44f9785820cb27cac8d91a1f25844ae8d0e971732ac5498cb511b2108c4318b8a9ed7386c1b94f698f7e1ef445b4f678e5a1c843344f35840211ac0eb81fa9e4700ec0074ee788e235b25ddc8511b49270e0038ae0929b262c46c8bba91eb218c7ba43538baa003a10ec8cb066a0576160874082af2a7c4a4894b1212241c46c8a571ada075410e825e8283174c31740c596062d0a00dc141145605041a9827f04e609e44e188f50036037408b810b023a3c140c8805d0076290c26588cb143221bc0628f8518b225344a7855d0fc616ec16880610665031639a876313e213dc6fc8b3f167a2d1464f84e31a66353c1af8a45047636b44df879f12be1a6c36083ab0b7e36c42b88143018a184a00dc35311ea0504139801b02ba132c0cc8a190122232c77388a318b222742ae85ff1e6a3b3200dc35311ea270c0a0827f13e209cc13c84f709963c8c4658a1910de055c0cc80910152349c00783bb08f202d47c9852f0ec62cfc59e8b45193e35bc6998d4f1b5a26fc3cf895f12c21b4c34d8b8516560eac55a8225047608e400d819f1b622c740a48dba82af08840af81570156157c67985bb0dda3b763fc85989aa305246d84b5d8ba6226c2c2862c91eb05041a9827f04e609e44e18b5d099628bc6a88117021604747828edd0322017416888cb139e31642c6855d0b761f8c2c588f50e093ce64de8f6b137d35464e1814106a609fc5ae8f689a3735442984b5d938627a40a08f3909ee346c08e8b5d0a55346e4e184f702823ce413c86df13d20ed42978b3f167a2d045a28c9f1c3634cc6a08d4f16ba037408d8f051c82291468d8f670ec622343cf8dad1b0226fc39a8909120e23445c2882f186225b46ea8339054e0da27b3c35301223a1660688ca9a370d4c048803b138627a40a082790dbe3904465886f181a1d8c4df8909120e2ca46f98a6903fe07f400a8088981b161c6064b5d828209cc5a28d4f1682350459e8d3309c6270c27b81411e7209e436f89e906a6390468d80650122349c0ff8201001e0684465886f1f261d8c3cf89bf0e3a242448386011be6170c0a48b5c9a37050413c86df138627a41a981991a3608843b1855f0f3e1c74289435382820d4c5154ced9a660a0222dc74b0a250d4e1a98f6686bf03dc6214353828209fc1af814104f2270c4f884f704e60d4c1dd84790a5e3d5459f8b3d16822d146968d6f1a82353c79943538282270c742811d13e209cc27b835f04f233b422d8735176a2efc5d98c9f1b0634cc295845f08c611bc1a987631b5a257c4b08b1d14f23e5404d80b51ad208ec11c801b02053e560cc8335057e08821a9c8cb19da04740a08d1b11361d0404d808f05820e0c1968353060a10542704e8586be3d641af814104f2270c4f884f7076a3a1423c852f09962cfc59e8b41168a28646968d6f1a82353c1398f33810a1b7410081ff0e6a390403d819f03421e7c3af8b850756301468c89ad12c22c740e48dbb05b236c405f83909d0b0ed44e184f713e20d7c0a082790dba33b46fc8b3f167a2d1464f8d6f1a9e116c06e811b1e0a291439a8e4100761e7c11e823b0ebe06741d58db111960cec05e886f0729116e1af8ced138627c40a082790dba09cc39a879f0eb21d8c0af8d1b0136023c2e98cd10c56226c2cb8f3319150d7e0a0827f138627a40a082790dba3ce41af845b02360474782803b1dba0f1c042853116822d146a088f70ea6353c7424edd82820574782811d0216045c08d827901360bc402e82471c060e944e7835b08321274199445b93860d7c08d811d13d237e45a28d4f16821d4c47b8d41076a3c1401d81411e721b6c22d80851d0b3d6c648445b86be037408d811d138627a46fc8b3f193e291436d81411e722d046a0807b168a353c7208753167a34cc6b78e1b076a18ec27b8f050076232c43787410f8a3b74405845b0ebe3a1222dcb8518d2116c56e833d081a0ae41b44edd92923814484890508b539063918e40948b0684397823c88b731a45c2833d15ca0bac1c8435f8c762d1c26589c302820d7c31d86db04e627a451788cb0282346c03289c309ee09e479c87410f8a116c1dd8a4516821e12522c8231a8223dc3a98f5b00f608040d0894b11d6301c18f8adf0575116e76e899b0c010d7e0a089c30db63ce413984f704f227a41da852f0c762cf45a08b451a3635bc6998d410ea6353c03281ff1eb606d40d088cb148a) (ReplayFast.packedGroup 6 0x170c41f88b70fca31544df8613121201344e1c9c305d52e3e7fa82670996285c5098a21119621bc32d801b171e31644e7855d1f31116e06e80f108b53e663d785131d6717ec06885dc971f0f343138b431b122d0447b8b3d1ade11ec27b813d091a0e5c1ca8dbb05b60cec7b88eb300ca314403a83110b820b3c2a388d5171d3ace0c2831f01da20641674dd79d66375c6144b778f2a16da32dc4cb04ce232c3a0855d0cb63f1452f87ab1be1196e00d826711962ddc3a0855d168e196c0328c510b812dde06e80f10e963b2a32dc267099628847fa847b13ba284c6fc8b431b122d0447b8b3f1c36006c1e68185026a04bc32d8b77000e0a947cc4ff7870e0c5a7fac2671cfd319e03f8292876f141c3ba813d076e391c5418a87039635bc69988f71b9a12341cb8dbb072a26fc353804906763dc418f847508fe319a715c16d1c553f7e0b68e229fa704ac09c8e2284cf099c4654fcf96562eb2133c01b04ce190c662445388a60c0a7e6cc9700b20e9a7d0c00b001a02b279ac55f1cf305ac73c42679e6a099a755c13b026e04c46d88ab71ada0894484895f136d150605885c10b761bbc2cc435d9baa2512133cb470036190c1338fa10a823aac00d88cb0e82157443485b717c20a7c09186f706b9099e1338f358c86006a600c45f129129c627e8a6f92c22c92249c0b1092509b62e88a710bf6048c09085870c5a1a24600426794de15047d0801b11961d042ae826d1eb20f0427b82670bfe185c75f426781ba048414585871f9e2d0c1338abf9b120612136cfa10a82232c3a0855d003629bc26589e304da28bc59885d30c2e16ec2db80651ace1b041de8abf0f3e2efc5468f3503092afe7d0854111962cc42e987410aba185c2dd8d6711f211fc2db86c100ca187c30d84cb145e006c537826d0ece2afc79ac0dd0a261a0c3aa84ce957f0ef40c28a85150e327c6a081ff0382133c55f8fcc96631d042ae8f0d0bfe04842c38c0d1fa616dc34486831cc23fd2537c01b025e04d409c812b1f42150426589e304da232c43787410f8a15747ef8ff50ba6185c2dd85b71d7e019447c8d670d8228bc23f8a6f195636c4598879f177e2ecc3018d330402133c7a7819f09fa140c58e4b318eb61d7c5984a6f80ca04e40958011001e014c7e6820d099e03ac0ce823714de0802598c6c11a12291c5a586690aaa235c2678a470cd2068479a860316613fd62ff822d0b0e04827f9c507137d3fc66d28ff103a635b27f8cda51c1635b448489ba9fab35bc7ea4fef863e0c741538a5a9fdb294c1b48309071d3fae5688c4c9fcf27a45418d891a662ee43cf86c50da2382c7f389ba8437369465a83ab043632aa0d8cd99151e06c27f4c9b71fcf24dc4c54fe193d22a0c7f08d3312be26f27eacd33072a26f419b895b108d26c63af875b0ece1cd44f48a851506327c6968d6f047a08ec71289b1111226b46d2898b11ae0eaa7b8c2a50546329a7a8c2a51955389646a8863132113661db8e25030a383c1b9803d0446005c26c424d876e03c439a836f06e608f44c8833d084a1f5c33f824c9d3704ac09c8f9b0c6115062a0801b076e3e8426588cb13ba288c50c84f70a5a190c745cb451a9e2d0c6c48b3d1a6635bc59f8d2d1c36327c43787410aba3f547458fc71d363d4406e8e489d170edc59e8d6f072a0cec1cb8b451a9e2d0c6c48d33167e34b470d8c9f01e21cd40c28ae7007e1b047b88e8b0f3d3f563a0855d10de29dc7a88fcb9bfa161c75f4f518e82157476f85ff1d46185c6814e9b9f923f3c6fe4a77825e04d409c83b701e21cd411e823b1d1626fc4de879f12c2257c33b869b14ee0892745c735047608f43ad875f1f961c0c2e080b10f2e2ad411289610672383c4dc898b07220da442887f10cfe0ab23cbcb2b0352272a2a0c01b1f42132c4658541143e190c27b886f13d20edc3a0855d10d216ec2db80650d821e5c37b8fc71f8a144c23e878501ba37f459e8b4116862d1401d8d331a8223dc3a98d891a9e07fc1008185027204bc74589bf137a1e7c48489070cf61c2c6f94e8b93d21d6c3af8e9b148e36c43348a9f0cfe3f523cbc7410aba21a42dd806513d20edc07887971c0237e2434c5830c2e0924786479793d237e459e8d33167e386c07887410f8a13dc437812b02723a2c3cb8d81137e26f448488d1105e2e645f288689d171d047e48fc51d9e1e2c1244797825e04d44f48df916821d4c59e8d6f167e386c64f80f109ee0edc23d875f0eb627a43cb8799047a3f2c745867f035606a44a589471b6224246b683391ea20e427f2c3971fc726645674541899628bc2a04fe193d22a145418d891c3634cc5dc8f390da21e7a7efc55d0c423e6c30d85b70d063c326b4c43508661f8a4d8cdbb1b721cd44f4875b0ebe2c7c4c589b1059e000c0d38d689fbb36c42728ab711ae3ebc1124fdb9ade34cc16781a305013f661db8b0b150e0b3c07681849f8f1d042ae8fd31bfa3e4c2ff88f91f8d3f5e396879e9f333e6418b4fd583ae24244a34e9b854a068c74d83169fa702546064fd18b0619b27e7c09718191e2e3c58d629f9b14dc1374fcb948a0d7c6544fc98e8215747c985ff1ace3f1e30b85ba9f8b157478685131d9f3b3c7e1c5d31acd02be63082f1015d027e255809e9f8313cc2974d0b92c2257c1128d0a9c27384c1994fbf866e))) (q (ReplayFast.packedGroup 6 0x284c3ba84f913ba285c510809f08fa14ac59e81cb04c2083c6e781c31a663e3c1c38a9d08b621bc62c886b137a1f1444b895d0f76003c0088a46813f006c1c389dd04ce1c1c5108a13142e017c2598a9d08b6232c435839f013e123c270486b80360e1c4ee82670e0e28845098a1700be12cc54e8c590f8a21bc3ba84f907a611ec3c28ab1167e2cf446b87391a5a34cc4c589911f1e25745e2886a953b04ec3ba84f9078222341458b3d039635bc6998dcf04c20e541cb8dad137e012422182110426083c4ae890706922bdc54e89cb1656075403987391c9512ce2598b468f4b366416f8d088967006c133870700be0f0409c8a1309f2285c14583871442116c25988cb168223dc59e8d6f078221bc3a08395066e0e0c15082c108f6020c68944b388b63ea4259445b80361e9431f845b168d39363be8e15813a19b23d0ca5f0f421644318445b8f4a099c383838701ba006c02f8a1309f227741e081390a5a2cf45a18d6f1b12061403280830c7e232c4378741072e0b0422d47a58036017c742813b04ce284c3ba8e4d0e0e285c1c3812301ba13e451089dd119621bc62c87c50aba1e9436086ff08fa14ac6ee87391c293a165a38e4d84ce1c1c50b83870246048406e801b00be284c27c89dd078204e42968b3f167a2d0c64f81cb1ade138c6998d891c2e06140328e85111a1dd40b98dcf072e0e541308dad03820b5c108820f12ba018c1a4857115f6184c5b685cc80bf017c802801b1c9a144c713863f168d02be46580af073e3e1624e841909c1393600d8e4d0c7e017c5a34f5388961272726c05f04ce1ec43d28e278aba389a3d2c387024204447c280570b6d017e13382770036401402f87a50c7e0e1c7a94d1390460c7a3d2c387200a099c02f86010a261c1c50b801b07822884689847d13ba284c27b852f168636245a08d41167a35bc59f8d2d0aba157c259813d111a0e5c1ca82d7066e0e0c21984e105a6106424f84af095612747268333030a359c06f80eb01aa1ea413781c103f208cc801405f84ce1c1c00d83c11442344c23e89dd142613dc2978b431b122d043a98b3d1ade2cfc64f838701ba048401d87a50f62402c09e888d072e06141ca82d700ca020403f80731b3e0ccc2df849d00be016c21d844b04de083411a819f03ea4022805c26701ba1ec41c3812100761c1c50b801b07822884689847d13ba284c27b852f168636245a08d41167a34cc59f8c9f201602043708baf00f606140ff81a1025e36c480688cb10de1d043e28f4ea01b1a8c1d587290e2608ea805c5871e76394a3d2c2670e0e006c1e08a211a2611f44ee8a1309ee14bc5a18d89070e36843d28781027a19b40c2809d0102156c2e05009a00e2b8417589050fd62522803c00706822c5a802c2670f5d400e0cf900106922bdc4e582e5082540064ae8ff5906226327d4c2670f56297c2c188cb1e771d04752c55d0b6d344e133827c999304842fb81690b2208b240bc5830aba3a921c3c2671e760e1c26541c9948e072435b465b902e33221c3c65b003618fc1c34c01858e0cd21c3c38711952dbe09581391b4218ba22dc2d7065d0e1e32d801b08b601dc035808100ca3fd44ee8267114637e45a08753167a35bc27b87410f8a21bc5108387079a2dbc1ca83970b5a16ac19d833d05ae291c3dd8333120a300222dcff513ba099c50b88a31bf22cfc3a087c510de288432d801b1a26202c7d480dd01e20384076845b0e9615ac30085c30ba6003c01d8a470f7620ee19e885112ba20ea7d4cff513ba099c4518df91686362400d83cd030a04e413b82670cb63fd450b89dd114637e400d83cd168636240c28139025e04d468984f70b52288443787410f8a2cf4699880b1f522d046a0827d036a01ec0d081ff1ebe36c43518a9f03ae382c48489b89f5311c4232893d1a1e26e2689cff513ba099c4518df9168636245a08753167a35bc27b87410f8a21bc510838700360f3432d8d131f52037407880e101da116c3a587e10ad618042e9800f0076291c0bf8395072e0cf416b87bb065e241404986e112913ea61c38ff513ba099c4518df916822c545a18d891a261d4c00d83cd030a04ac09c87af04ee099c6d088a30e82226c51089dd0cb640042a3856b0ace400c2e986170cda003c0ec827d0f621b847d486bea007368411685710b5e1b8413e5001803617ec28985d31e0e2e7c0078fb9858e3b661978335089a0c12689c8a3112a1d047fa826700360f3422f88cf1f720374078845b0e963b646894fb9830a2dbe09c827c870f099c7c18387099529c62fe86290ad238b21c3c65b003618fc32d82671442208c00d8ff5079a11ec3138b4111ee2cf46b78387167d17267dc862e870f006c1e6865b01060c7c15382a5063a34b44f28b47119613dc16d82d910de0b3c0978387148e3fbc7b88b6f10a2257441d8a710e1a17227ffc2eb14922dba7fec95d13193e6609c8507030a3f645418d411ade01ec1674e638e3a2dca5c7c06503091c364af870d1319196e32d801b1fea099c46584cb13ba28845098b8f1cc631642ae8f989ff71e542e04f998f2a17046b387af0a2603442fd4e6390de0f3427b8df9027a3da459e8b431ade138c6998d89072e0e5416b833b1f3206140328e631b3e0cbc3fc8179001233cc7fcc6e70b313e6609e886f01ba03c4076874b0c02) (q (ReplayFast.packedGroup 6 0xfb432a8093144a006c01783ed07d632c44ee83b1031205ac0b3816d0d1237f4092876703161cd46798b450d8238ea0c4c0930036231c0c48dfd0b0e225e31685f51d7d06260498a25003600bc1f68cb107d2231c7838189004e02b447c889f0e06174c0678b5d0c5a18bc2c187550d1a1e4444b820712a9225e302851708b20eba0c4ccd50c5a160c62e8e8f0b81024e00d802f07d632c41f683e9118e03741d88f211686362432a81891c92061478580651bfa024c0b3812517c233ca049c0dd13ba006c01783eb07d20fb46588655118e3c845a18d89031239247858dfd0e6a0ec40c2806517ee225c2c1862f0eb2024a0c4c1891bfa04ac00d802f19620fac1f683e91e422d146a78b411a822cfc70d847b145e231c4ee80dd07623c2c2c38f090dbe01fc318862d025a1d644e385f50f3e16ec396872100aa38341d782a51f4d062600d802f07da195400d802f19620fb4783812b07d60fa47908b4111ee11ec51788c7076206240328027024a02b42e980cf16ba227c31785f90eaa1a344e389c1075e2e0c16b87c3062e2f1615087e2831304ac00d88c717d6006c0178cb107d60fa47908b3f193e037439a823b145e231c4ee88970b063f7c12980939d1e3ca2017c02f06fe006a017c01b118e06243838a211426285c0178195111a277406e83b1027a100c47a8dfd021e00ec5e28cc9012618fc62a4cc9827a223427b852d167a2d0c6b78d331b120e5c1ca8f8f137e061419d890900e6270a62ac4f70dfe17042c685f504fa3f5459e8daa978b23d462a4387870e2c725bdc4f708fa14b459e8b41168635bc3a98d89072e0e540c2833b00e632ac6d88ae50756235c4a3890512120baa47ac13d111a13dc4ee852d167e2cf45a18c9f1c3634b46b78d331b1226c42468397072a061401f833b16f63e3c6d689bf12be242448382eb15c22ca447a8b8896f71dd43b4876f16f601cc6d88ab70756089439c823a96f71dd413e402f803600bc0ca420b80360ffc41184f70dc22dea0abc65b1ad500be0c48707142e284c27b8a210036231c4ee80dd07622f147138d3b13ba13dc6fb80dd1e0e0a2c59e8b411686072c3a98d89030a01946eb808100d601dc2d685ab19921bac13e87a904c6374c31781c1041e174c6d8812502ae00bc22f820a9c4f2f140c48707142e284c27b8a210036231c4ee83b1025604e409a812f16de36842e1863104fa225c23e8baf0dc214b459f8b3d168220ec69987530cb609dc0d0819d1ed9388e1408d13911232d25e2c1890e0e285c50984f71442006c46389dd01ba0ec45e28d131e0e34ee143852d168636240c280650102375a689c75909ee03746fe828b167a2d0c0e58d89030a01946eb808100d601dc2d685ab199218bc37585d304fa003c7c5845f08e211941d6802f0416070412d4cc9819605bc13e4bc58eb206243838a17142613dc510801b118e277406e83b1025604e409a812f16de18c444b827d08fa02045d786e10a5a2cfc5a08c9f1a8207fc13b81a1033a36c48064189803606240ca4b8f986225b20c4c64303112c1640c8a3b854e1f6a0c4c01b171e0622126ce410f3e1cbc6ea88831e710626126845b0036231c0c4840314ee2f5c51d86890b7e16ec35586850cd929de2c1889704923a4a51dcbeb1f8618b2126c01b171e116c5828a250036231c4ee80dd076206246fc8b431b1209340c2806514ee3f4451d4a778df2156c573424d8036231c0c48b05049a2ef474d424d8036231c0c4812f026a04e40958b05144a116c4ee8df9168a353c59e8d331ade2cfc6968e1b193e100c27b80dd0762161c44b8dfd0c5e1cd411e8f9b0df2156c2e08a77016222241c5835f033e09341b48d0910c62b5415c4b0580362c145c7c65503292c1622d8a2f0036231c4ee80dd076206242018bc5160a2f5c3c787891b5619b45a1855b1b122e3c2dd4b0588b628bc00d88c70312161c44b8dfd053637f43c78e2319a22c125e2c01b118e062409c8fd30f1e225c5eb4b058d1204942af8cf31d3e17ea266c08b14d22a440038de5099926c619e885106dd225e2c38dfd0b06161400d88c7031217dc2fa85d10ba61f0c3368125173e33cc01886870fc506260c481931e0a161c5f5483b910620ea18ac8d70d01099e3b385070f3e2efc6948263176634cc5298bb51a5a37dc712831504ce0b3c19c88d911ae22247f844bb91123022259c2a706e5116e2a2801a870f0cec6554315960a3fb204fc735150a26c46968e25013d099e18a879f176a2efc5db8d2d14a61d4c4c582cf134e099a18ac315059e222444189b3135a32d44c58cab18760cec3a9838f12860c3c4a3431596122c2c6968753131626a4133c943062a251a057c80d1b49027e5428d2d1fc222247f3401b8036132a02fcda11992297a00dc2670036116c259809f0e96144c02f863f1c4d017e1338a130966223400d870707820e1c22d809f0e9618042e1851300be04ec3ba84f9144227744658d3b1ed222dc3f280af097611f42978b3d039635bc2718dcf072e184c0e281c3038e0bac31f886b9cd615fa25dc267013e0a1a1cfc6ff016216fa057c3c102761e1459e8d6f072a0cdc31f83830abe1354169409f8036017c25982671426116c3838a17144227741c38a9d013e232c62c886b073e225c17882c1015e12ea1cfc05f0036099c38384b30276) (ReplayFast.packedGroup 6 0xeda187c01b032a21bc1878d9513be024c01780dd00360ec45bb8cc91962048c09e84f7153a0a2c13e8b4319b62afa664cb770076277c06e83b11e0e09dc1438b7b027613e42968b431b12392466483e89b2b0c3c43789df012600bc06e801b0762228c3a087c515922ddc27b8e3b07e6048c23d808310461e1459f8b411686327c6a087531b12047c0c28ddd1a56365413e4e3b81ba3c1c6fc8277050e2d0c09c8081157d2dde1fb8f0705192b263a080930b0e15745bb430f959218fc187489d854611d418f430f959237f4090886f0126037400d83b1061e2dec1db83e9113a31642ae8e0700ca1a1c28b813b04f92dee4ef83b10eea1da43b7827d08fa14c459e8b431ade36245bd83e90c1e39225bdc9df076204f427b8403072a0e5c0c2833b007e01cc5bd8a470db219a2187c09305061dd41874e278d0e381e2e08ff90b750ede4ef83b1027a13dc2018df91bee2cfc59e8b43193e34b46b78d331b120e5c4de89bf1b0238640c2895f1212241c431803f05d63dd4703430f93be024c06e801b07620ff41f5828318ce04f428383b71c8e37dc4068819150a2a0c3dd8c9f1c36072c6b78d331c2e37342468dbb072a0e5c73282cf050226fc3538b1f0d6e0d8418781a914c52b266fe8121003621bc4ef809301ba0ec445187410f8a04945648da389ee37e459f8b3d193e386c69989b11b4638664ef8281137a26fc6c0873912c224243dd823d03561ada6d1c9df1bf22d0c6c48b411a822cf46b78b3f193e13dc6ca827d027206146dc8395072e01dc2d6803f0b560cec7c58db108e211946b64d9589ee020437081b508fa01ec0ff818503424034569c135025e36c2564c09300361d0409287c5114637f4090886f13be03741d8829307fa0204370847f104629346ca828308fe04e42838ad30e522b226cacdfd052611fc04089df104629343e2812101ba0a0c23f86e10102277c09c85070ee61db47248fd9150a1d4c70d89b118d104966fe81210aba3fec3448027024a174c7868a5f1ad71df46b14d3b882a08aa654c19f1952244c20988d1185a20bc4b64ca999d23bfc0a18dba98ab34dc606c63b19892fde23c8f328127024c5f5c1950035270669b89cf13823162049c64301252e7e4508d368127024c451829a812b262c4a289051c15024e32a8093005e006c04a81231bfa100c04b8d370c86303204ac64301292e0e4f88df8812b024c3cb829f012921a613181c317991e5e662829b805e34da04ac093005e025466c80b110d21cd406e89f11bf22cfc64f823d04762d146a78b431b122cf46b78d2d1c3613dc00d83b11a6e21bc3a08e8b0aba3864720879f0ece1d7c14d8185072e0e5400a803f067613340d58fdc853704d40978797156a089420783391fba00841b440958126006c2018121053602523c6c78d1ac1227e2bf8d95122d134e69b8c57113215742dd85c10d5a1662049c6430caa227c049801b07fa0fdc5c18f0709a52e0e017868710d334dc3a0855d10d216ea5aec6f115cf24746bc4a7788d23a5244fc6430126195444f49c191da25ea44fc02f1a6e205e3a08869102e3a4433640938caa024a377ccc51a6d125e065816e812b05a404a40938c86024a04fc55d1d7d024e04f8139012600bc69b886f00360ff406e83b1198a1d044f187670a0e157424b807f1f961cd473d82110429125e24b87031af22b9c4818b1b1505027e321809e84f70b7418b409f812600bc69b801b07fa0fdc3a0855d1f961574783827b0d0e31742e040938c86027c09c89f500360ff41fb802f01ba0ec404986df00fe11fc7248a83150e35043a982011c9e34dc133c86f198a1d9c2838fda8127024c0178fc71a6d024e39a801b07ee027c09c89f507fa00bc06e83b11a6e33143a085070aba024c7238ae700d201d43608266813f027c13a4095812a3b6a04fc64300360fdc78383fd04f61a1c04f410f8ea6252204fc02f1a6e1d042ae85c10b761ab438286831701024e4fa8a85013e386c4d8402f803600bc1f58cb1021e285c1f48a2101260fb406e83b10c4e2d0c6c483510dde04ec3d0ce49050d1bbe00d802f07d632c40878a1706a209da343c0270159137604a86ef0b1616fa087c01b005e0fb43218093803600bc1f68cb107d20fac46380dd0762024c5108a17021e020c26e85179c023c8226ec02f01ba024c00d88c707d20fb408781891bfa00ec510882301060fac6588a1708f6284c4ee83b109ba13e40968f21168223dc3a9831f023e0a941518db1152a06cc0da828689bb037401780930036231c1f483ed021e09dc0c4c01b07d2288441183ed01060fac6588a1708f6284c46389dd0762370459f8b411686327c6a088f7162a1d4c6c4831f063a391c15282a7008a04ac08f82d106b63684318857103110d6e70b812d19510b463648da28313006c1f4882307da020c1f5847b04fa1b8470281ff1e8a16ba08fc8d70daa252a087cdd70d12009c72a80ad0b0e1e843ca8efc8127006c01783ed19620fa446380931412286432a8a7703121bdc08f8dfd021e3bf40b586310c5a1aac2fa85d10cda16ec3c8868700aa0b443f187c31006137420c851706b60eba168c43305a1062600d802f1962024c1f6865514ee231c78381890c5a059c3448e6f0249062600d802f1962024c1f6865514ee17dc2fa85d3173e16ea049c01b005e)))) (q (q (ReplayFast.packedGroup 6 0x11ec3218eed0b0608841268595132e144c4ab855f0aba1f0c00782fb02d6232431849978e3a346a2cac6df11f2372a126c76702da3722110c1671d3900d6110863b003600bc1d888c708b628bc11086db13360fe41ff847b1046265c28989570c02174c4ee84f71a560c043c28b410ea62524481824d001200d42b5802d0f862afc401808505fe11342ca8deb831e18c2126c01b118e266c01783b108b628bc11086db07f20ffc23d8823132e144c4ab86010ba6277427b8d2b0602377c3c28b451a9e1e7c5a08753129619e44a48905162a23dc59e8d33167e386c34b866b0a8e15b400787c5007609346ca831f0b5e0a8c2c08b87970e23aa6cac0850509093627b8e41049a0eac07280f71b6134ee7cd815f0c6134ae411847b0db619b42b48567001e3bdc3e185930c621e445bd8abf168214a25bdc08504f1265e4ee871d132e09246fc8b41168a23dc6a7879f1bd6377c3b385f30ba2163c3e187e304f20a84042831e9337195411042f785ee24ac40143018b1e16447ce87c28443116c27b8a2f0036231c4ee802f07621d3c4cd86010b862dec3b1888d0c860fe41ff866d0d2e088479f814b167a072c6b784e31a6609841318395072e36e43098dad1f1e1c6402488370afe25b45c98b5884431d3c30085130abe15745bd866d04e608841a9888d0ec613dc3c28b3d1a6626fc4818beb1a06177400787c10122076418080629a0700342ea82ff1be92fae20c8d3a86a716242c583530f852dee289855d0abe18043a784f712ae3bb42e98583001e137436f847d0a5e2cf45a08b43039635046c48beb199201fc5bd8201030a04046c58f9b1ca133262c18ef7012218c435585be97d715743e18bd705f223224cdc45b145e266a5c8c6df014e372a5bdc13d16f617442c287c296f704f474d4a6f950a2a1c41d87531efd13f627e833914dd2dde4b0895f14712c1646a8863160905be2c186310c5203540b785f300a216ea57fc93513152b2627e8f7c94c324ec7544a3f863e0c7416d8f7093a32bbc7f78883067a25744288b908df700bc3aa855b0df6334c30a85fe939f2f8475349c1842213ec13049a194be1e8c48e8d60913326c470b8cee824b241448482ec80bf27446848a3f03f100be0178d3700be2fac0924543861e1ecc4d08d78861f297c3d68ae68127218c6d28c1080bf0c3c049802f112a017c1bfc7491ddd017e00d802f01260c3c0ca88a3198a049406e83b106fe0fcc1fb808309ee0a2c5a18d89030a34ac02f8da10a831bd43d9437f8036024c0ca87410f8a228c662886f024a03741d8829b13ca38ec1a88dfc85370ec41fe828d05060a4c0418507027206145428a831b12327c70d8d6f136236e46dd8397059e0b74152819d06be2bfc3dd89850d6e11cc5304125861e024c017801b024a34dc14d85410a861d244e0837f032a100c44c8f070485226637e87490f6637f444c82971c6a1e0476e8bbc91331d240588cae8a8300bc0498d37024a0c3c37e8c57113215747148b7b0b6e1ecc02b85410241150e00d830f032a049404986fd005e03741d8886f0536150c1f98cb102460444090813d09ee00ec1458b3f167a2d0c64f81cb09c636240c2806519b601d42df858d04fa15c441587751c2e0984309820f1e31150e0928541139e024c017830f0dfa15043d987590036049414d89e510de065406e83b11ed204f427b84031bf22cf45a18d331b1226fc0c2890300ca25446bc8e290922156c480454180360c3c0ca80930dfa00bc3a58a5f0bf23c1c6818e290d72009c6bc800f06563e84103429b832a1bf41fe82930a862ddc6bc86870fee16fc35c8598824b024c14d874115920494782430f805e0c3c69b8541198a2fae00d863f03291506187802f0126150469b889318ae33143a48d948a8315045f54797810a2f1a2a0c541061e18fc3cb4541805e150469b4c51995630c465a896f11aa26222a0c01b032a024c18787971132315c2ae88931142037400d83b1027a33244fb854107e6044423d8531168636240c2806518a216322a0c01b01260c3c3cb889918ae15740178cc913ee228409e80dd0762100c2a08f07012e1d2c65745418a82381c23e80651c0214c2664c3fd05262ddc7134b7b8efe1e546ff430f80360c3c0ca471792b6234c4cf430f80362dec1bf863f005e024c1878b7b0e2e34dc3a4801b1992273e4e78c591b2b15747594cc993d60ec46fc813d0e9203745f3cb431b1206140328cae96f7024c017871713d60c3c69b886f01ba006c1d888a30e822dec27b87c519922f9c1bf4cc984ee0a1c09c847d010238042974be789ee024c4f580dd00360ec42968b3f167a2d045a18e1b1ade35043a98d8917ce09f409c8db9072a0e5c0c285ad0b560cec19e803f00ee32ac6d88cb5120a0b9c773894897cf006c20183b108fa1b84040807b030a3d6c09a812f19562b745f382b91bdd1c5e01780931a6e21bc06e801b07620fdc1fe83eb199218fc246c13d05260a0c633847f0eea141c0c28a83150e072c6b784e31a8223dc6e68261072a12346dd83970482070c061833d05ba3dc418f8819173234745b586130e2e1732664c01b07d60ff41fb802f012634dc43780dd07621d0414987c508fe01fc5bd86e1051a3e641414b7b805e024c69b874115920492187c02f061e34da55fc8f70ea636421dbc88d16f6) (q (ReplayFast.packedGroup 6 0x256c4ac8c791e56267a4acc9f10ec6006423d89970dbe1f6e5578278803311ec27b89f1111a1d8c2948b3f167a2d045a28d3311ee1d4c6a78dad137e257c4ae8a5712b226fc483894b0da20eac1408b0710c60a9c3ed831f0032154a4acc47b13e2206449d8fd71bb91b3e32180928b3b1ae46bc4489827e362a049c01b006a024c4c0848908020fe427b83ff13c600bc1d888170a2618042e189590b3a34dc43787410f8a1f742b3866d0d2e339c367845f0e5a1c842948b85167e2d0441d88f7196a203c16e8d9506392566049802f0c02170c01a89810912205c00d840107f213dc1ff89e3076211ec41186db0a522cfc5a0883b0ea63dfc08f8e4f12b12606017851312ae25ec3ee8c528de310d44bd4489812600d401785131a6e1d0432a855c812700d400d809308020fe41ff89f109ee260424486f7049237e459e8d3313e234dc437874111da339c4e881e70de209e46b987671ce52746215822a93530a9c18f4489806a34dc4c080350126205c00d840107f20ffc38e83b110de226c3a084890cd61d54367c6970f8a13dc4f88df9167a2d045a28d3311ee353c13987670f3e26f44df86c10d9e16a42d589031af2382c22f8e3c891327c47518bd10911260601a8093102e006c20083f909ee27c41ff83b108f614a45a08b451a8223dc3a98d4f0db6208c4c086f7132e1d9c5bd831f063a0a8c16d8c9104f1260600d83ff080211ec1fc89f1076214a45a08753006a205c41186db129224241688b3f1a5a1c74712811f16e621440ab89598eb62ac4464c86f1a6d205e69b802f0e823e4c2ae85ff0c2e16ec29ec0911dc1024e04986f70caa00d469b8817053e14f400d4093806a024c32a8594891319b40bd86830d1a12243028d728b2b00bc69b87410aba17fc30b8ecc8127195438e8035012634dc27b89e300360ec401a82670f0a2d146a78b410ea623dc59e8d33167e34b4201847b005e21bc3a08f9316621f142ae86170b2a16ec3cf80650ebe09d440688c913522bfa464c9471cbe26e2193c1d71be62a6c0d1800684eb252c18f88d31789099e0178fc91a6d024e01a80931a6d089e5b68cb48127006c1fe83f713c61c7401783b10e823e4c3e2855d0bfe185c2ca85bb0b6e019447c868308fe1d54049879f177e2ecc301820104ea04e413340938ece09d201ac02f0036231c01a8a1901260fa41f686430caa089a180c3010cda15a42b38e1d001d089e26381430be617442e98cd518ba16dc26a88f90b0a161c33680ad0f861a3401587e2828717fc79a88c881270c9c31d801b005e024c289855f0ab6277401a8a2314320c9c3218c790c020fe41ff888d0ec613dc4638df9167a2d146998d4f1b5a26fc4af82270e5a256462e814292b3240c2ea866d0f861a5c1a987e51a0610ec77f42278abe156c3b1879f0d82050c06a80d901ae065c64a4143801e02447894093864e18ec00d802f13ba00d45118a19064e190c1ff83f9118e1c741d88643111a1d8c27b8df9167e2cf45a28c9f1c36072c6b784e31a66353c6d689bf15921e7c4ad895f12ba1b0434d81431d46054404985f3032e1702049c5ff0abe1574049800e82a3162c04885be812722343b184f701260834113814b1b15050e38e87550cde2ef42ad83ab0ae217fc2e085c3014e184c1af81431aa1024e34d80b501260cdc42380db0f8604ac0a887e5072e36ec1318eff122e01243698fb31825024e1c88395008a0b6416e8f71122e024c1b54327806a288c27b8a190036231c4ee802f07620c9c5d883f907fe2f3c289860112ae151c2e185d30b3a256433586970602377c69d8dab167e2cf45a08b45107634cc6a088f71a9e34ac3cf872d0e420eac5c28c13050a11e404281ff038a34844c0898316ee1b0c1518da5101e0c7a4acc01b076200bc4ee8035144628641938bb107f20ffc5e786010b86174c2ce851312ae231c33685690ace3bdc00787c30b2618c43c882728d87206c51d459d89ee1cd41458bd1167e2cf45a18b45039635bc6a782790ece1c6c3cf86c30d9e16a42ce85ab0cd2338c0008005028a0b6c6d3804f13a211b44ac4bcf80362ec41fc89dd006a288c50c8df9168a353c193871d179e19ac3aa8d1b0f3e34ae36e82849a371d9c1394bcf8e3a00d45118a1900362ec41fc83ff064e13dc46389dd005e0ec4751828b167e2d0c5a28e1b1a9e3b94336866f0d061a3434585ff0b8620ec5e882790ece1e7c36185ab0e3619a45c28ce30f2200ec5e78dea99c73d940728bf781ee291a38dc95f04261c6a5e8c4f705162d146a78b411a822cf46b78b3f1a5a2fda5e7c00f0b2e00443f287fd196a2554431881b08be3ddc4e84bb18caa0c9a55fcd8317050c9e01a8a190036231c01784c7064e2f3c4cd800f0abe349c66a85fe933705542e988c997a22ec2263cd350a26255c64580570ab615743e180550cda24844014327806a2864511801b118e00bc19384d51d46131c2018d6719aa3b8a26ac6ed0b0616dc2df85f31dd218b2263cea319c609b62c28587001e157c13687c3059a1d5422dc68d0fc50c9e005800d0ba617fc345855d049a1bb42c187550b7e31fc31686b501a6116c193832b119225544238901082e25da22dc403015a116c4aa8489098d116e26a8900849b174c2ff868b0cd900d600d88c713ba00bc1d8845b145e00d41f483ed0caa) (ReplayFast.packedGroup 6 0x234c00c8a5f0f021d3c5a08b15167a34cc69b886f0e8226e43f1856b126e151c2f985af0ae208b43a8c1691d411d3e00c87950b063cec69b472d80321eba390c9f708062a7238dcee90b6d1ace1f483f301e223d229ac185063e037c07587d314b5062600c801b196203c40c4448d8576075c5508adc815f02bc24685350c7e006401787070c773c5c289453580321c1c017801b198a1e0c3d985350a2635843428bd2891b0064146801900360fac31d83fd07ee0ec431f80f1111a123231dc0af00360fac1fe80190e0e0fdc0178293130218ec41186e1050618042e1828d0272277c23f80f11c922a1453786558e52190e3b6871a8c77006438382cb805e3bca057c01b07d60ff400c83f707621c743a4874b14be1a5c31d813d01e20a0c63382931c8e392c5428a87193e386c6a0823b047a385c4d8820f03420b2c1d58819015d18ee00c863b0e0e1bba31dc0190e92297c34b801b07ee1d2c38e83eb07fa0ec4149828300fe277c07885070272392c7248a851506327c70d8d2d1ade08f471281a1059e222444c451b8a3a1e32277cc9f04710a7e18e831f05ba0a9c65a40598cfe109c272401980b2006414f8a0918a9112e20e822a873713bc16c8396853f016400c829f073634dc512863b089510a62148c228897006c20083ff08f6016441186db07f227f41f680190762189c59f8b411c36350447b87531296047c727894911b2112c042820103fe0c7418f84470d4e0b6c16e82a51232302c5488b89000e06cc07289b08897006c20089fd00b20ffc23d882307620fe43138b410ea6047c36d83ed003209e4142847b13fa189c5a0875312922d146a787350f3e1a847278b3d1ade2cfc6968e1b193e13d43ae8b8507562fb4447844b17d20e5c07b82dd1131112e09f814504a636c407b823a8737195402c429f80b20064606414391ae31c202cc01900b222840a18a091a6d050e00d8059003222841f6802f0c86050c2e885d3053e144c2ad855f0aba0c04336800f0f860bec4928802853f006400d805907d60ec41f68cb107d2228469b8a250c4e27f4321802f028617442e989cf00fe1b7c5a18d8908f62d046a081ff053e1d4c47b85f3132e3a8c3ac85831c5638e42db825707361abc724880301da03843e18a33101a09d20c6c6b30d72329202cc01900b2282400d818d005e34dc62b8c790aba09240cb86ce84db029c38185c080b3112c4fe801b031a0ffc1fc805900320ec4136851b1a6e289423d8273029613d43b28f3f167a2d045a281cb1ade1d4c6a782850dbe1e7c727872d0e42221444582dd072d1bee36f82848d9f3a042e0451b8036063402c8019005e231c62b88930aba17fc2ee800d032e134a136c44b003606341a883f8831b190c02cc44b0032331402c8d3714120064662802f13360634289855b0abe19b4664800e831b006c1ff8019102e289423d89fd076206343ac87891d46265c36f86fa831b006400d826d1d46160c6828e390be606342dd426d805e0064662899b003609b471c85870eaa003c3418d2719e509b60c68a7480b300646628d3714120064662802f04da180428989570ba6156c2af855d060219b400787c30f12249440180591c7109b600c802f04da1e24336855b0d060bfe2ff86150b6d09b600c8cc5005e1b3c1368d6717ae160c2c38ea3001e3a7c679426d805e006466286cf1a6e2894225801b080609b4751875102de160c6828e390be617440b485bb0b6e003c01586af0e9e1f0c40182ff0832146c4bc89da8e9f1f8c6b488fc84db0064662826d0c5217cc3aa86830b6d1b3e2e9824d02de3342346cdc50d6a274a225c44b0036190c200444b8032285437740938aba316469b4035914634da00cc01b00320fb43218019114600d469b4019812618ec346802f0d9e112c30085c30032006c20084f713e20ffc049888d0ec600d41d88d37107e22dc3f287f90e9e28ec680852f167a072c6b784e31a6605244df8cbd087609cc0a58e87113e184a51dc0a701991d3e01a80190d1a34dc049802f0d9e112c300883f116e1fdc3f2801b080213dc4f883ff07f222343b183b11bf22cfc59e8b41168a386c6b78d331a82353c0a48dad137e256c4cf88f10456127c3a78d0103ce35e4360879f1c821cbc51d81fd088e1a9c77f4a3b911a08cc654444b8d1a006400d86cf080213dc4f883ff07f2024c4468763006a0ec438e86f7049237e431d8b3f167a2d045a28c5d193e072c6b78d331a9e36b44df879f120635cc6bc88d311e2117c3a7835f093610ec225844f029228ec0a582611382098c5e6820f1ee207b452e4a3b82a21a5c0c781970b7e33cc359800f04de02d410687db047105260a4895985b60e5a3edc19f19d236c44b58d6c8e9f024c00d86cf080227c41fc87db0d1b024c31d868d0032024c446876300361b3c20089f109ee0fe46fc8b3d1a6626fc4818dad12be2d146a784e31ade0ffc01a802f076234dc63c86010a2620fc45b85c30ab61f943a786c11af235cc21889008e9f27c444687630f3e1cd4396874f0c2636ec3528efe8e9f052c139468d8032024c446876300361b3c20089f109ee0fe46fc8b3d1a6626fc4818b451a9e00d438e879f0d8235e46b984310d1a24047b48d368033024c31d801b0d9e0ffc1fc8401012600d401783b100321d3c27b89f10ec61e1459e8d331b5a))) (q (q (ReplayFast.packedGroup 6 0xfcc00c83e9076206241658dab168636245a08753167a072c59f8e1b193e13d409c80f1030a26c4040806b0f061bac3d943b790020cc2165cda10f6609f413b86c105950b464c086ee859703c4040847d13ee14c459f8b411686386c6a08b150ea636244d8820100f6196c0c281a1025e04d46558d09196a2d2c40585590b5e1fbc4a440778432055c0c4801b07e60fa40578019005e0ec44ee8a13142e180427b85c3059604e46fc8b3f167a2d045a18c9f1076072c6a087531b1201ac14388cf01022ebc37081ff0cb606140e180ed01c204046558261196a1db44058f7e80d703c470b81850b56020403b806b0b5a3dfc2388465075a098411d823504b61a8c39c84e4859700640178219003618044ab85130ba60c04057815707d2284c27b88c713ba06241f983b11b4209f431888cf010204ac2978b431b1206140788276831300640178ebc82af055c45181891a6d09c600c82ca831302bc1db81571146006c658847b0432006401783b113ba284c50b86010a26255c27c8f210ba6151c5a082711a8223dc58a87530312208c041831f023e0b4415282a3050e06d437081b303fe25242d78a8f038624145a48580876f055c4518219003200bc6d0816d0c620b5631785d10ba609ae180851282af02bc23d8219003200bc00d83b1080609ac27a82d502ae3bcc4118527005e006477980830272006c1d88b3d16822d0c6b788f71b120c7418f818505b6007408280bb076d055e16a80af04d613d409c8019005e086400d84030c02174c4ab851308f60ec44ee88c71426285c79f8271167a2d045a188230106072c6b788f70ea6362418e8a77063e047c168818505b6007408280bb01720e54130825b11061db40ab86e109010b561358019043202bc24682d513021e0c3d982970dd50b5610c801b015e00bc00c848d1de6020c411826b027218042e1847b076227dc2988b3f16822d0c47b87531b120c740c282db01be03ac6d886ef023e0b4416a448d84d604e40578019005e086400d86010ba6170c4ab851308f60ec44ee88c71426285c79f8b3f16822d0c47b87531b1209c4411808305a20c7408f818505b6037c0758db105ab19541d54271860230743ca8c290b1a014463f426b803209ac13b426784ce2d02135c019043200bc00d80af0806180413e807f1b42144c4ab85d306020ec41388ef30f661a1416a86970d5e12344c08cc51c7209ac6b0448d8dc2208c23d89f70c4e2d046a088f70ea6091c0ff807b063a29dc18f8e4f00921232138c0191b4211ec00d83b113ba231c5098a171ca6370463f800f1682208c370856b04cf23dc3a98d910f8508660578019005e006c1d8871d0e921d2c4fb872d0432099c09d827107d20fcc0b984f51b5603c459f8b3d168618fc64f8d6f1b121e5411d8185041a019464a8337076f23241ca42718432099c09d801914be1a5c057874b0e9227dc38e801b0762189c59f8b3d1686327c6968d331b120edc65880f11c4a392428b8e17047608f40348075041e01641388cab132213e43ba88511f210ede00c8a5f003602bc3a4874b0432099c39084f50762189c59e8d6f167e34b409d872d0d2e27dc38e82970a3601a403a827101be0eda138cd2d193e385c11d823d0422083c02c8cab1322262c61882708a37006c057821909ea00643a4874b04ce1c841d886271686362459e8d6f167e34b409d872d13ee1c740c280df01d60ede69b886f18ae0e5c1ca87c514b620dc7fa426784321cb400c8a5f0d2e02bc3a5874913ee1c7400d83b104de099c1f483f3027236ac0788b3f16822d0c64f8e1b1a5a1d4c6c48e17047608f44d881850422083c040807700d616b42d285ab00b22e2c6558943131630c4482896e84cf1cb413782190032297c34b80af0e961d244fb801b076211ec3138b3f1682327c47b875304ce32c4078882301060c7c08f8517054a04cc1ad426f80321d3c52f4267815e006c1d880190e961d243138b431b122d043a988f71a822cf40e5847b14be0864396869713ee04e427a874f1046020c18e8a77023e061416d80df01d632ac6d88c13153e0eac109826104b61db40ea86e11e59086639680af00321d2c3a489f714be006c1d8826704fa11f42988b431b1208641f483f3027a03c40c2806501021e541db85bf0b16134a10cc01b076202bc00c874913ee1d2c52f872d04fa11f42988b431b122cf46998b3f193e099c3c0871d102e32c4078823b041a08f434b835f1c92067c0958131026e18443078ce904323aac450851d0a361af4137481784ce18fc00d80af0806099c09e83b100321d2c3a48a5f0e5a1a5c38e827d19b6392c3c6880380321e540178d3718ae224c2ae85ff0b823e842ee478d827a189c5a18d89030a037c5a088f7167a35bc59f8d2d08f627dc27b888d073605241cb839516e632ac16e90010a6a206465a42678e5a1bbc396878d04ce00643a5801b07e60fa4057874913ee1c741d88df9167e34b471288c901e227dc6d1478d803202bc3a5874900361e341a88cb08f1b02bc00d83b100321d243138b410ea623dc6a0847b14be1cb434b89f70e9e208c041831d14ee0b6c3c6827d0dc207fc7968f7b03ad1e3600d83b1015e00643a48627168223dc52f872d0e9e020c23d8823063e0a8418e82dd13ee1d4c08f8a77167e34b434b871d09ee2dcc3e980951c16) (ReplayFast.packedGroup 6 0x1ac00c8a21012601dc377409380d60064041ca21006901de00c806b144209bc041808114be1a5c3a587490e3a006c1d88093050601dc4f284f707e614b40788b3f1686327c6968d8906be08ec11e8185017a06840cf8135023f36c46748c031b79024e041806b00322884137874b0e92006c14b83f71a6e03c443787410f8a0a6a03bc01901061d2400d83b10506279427b84790a5e2cfc59e8b431a5a35bc6c480770e3a00643a5806b14be288404187490506006c1d884f708f227942978b3f193e082c5a088f7167a34cc6b78d2d04de020434b812f026a024c2f98d3710de1d043e2811f101e066a105c0eb1885066e6d88a4718221eec4ae900113720e442228916823f1f1418e831f05b20b7415087e311a6262c4ae8d0b06ca1eea049c12b00321df403586e9005e17fc5b7822d0e821ae43ee8950810701ac00c8a210dde00640358a21006a006c1d880190e961d240358a5f0dd2288413e829303162d0c6c48b3d1ade2cfc6968c9f09f21c7409c807707e612640788d79030a08f435e8065033501de00c874913ca1d2c0358a2104de1c7400d83b10106061406f80eb1a6e21bc3a08397072a1f148008a5a80d70064017801b076201ac20083ed07fe11ec10c882300ee3ac40498291010a144c2a38a2b144e13d40a58527167a2d040e58d41162a091c03d81ff0b5e070c3038bcc812701dc0358019005e006c0498cc50f06063c16a8e58812701ac00c8a2700ee024c4c0801900d60a4410c8eb100360ffc411840108f60fb41058f8b145501de00d806b07fe0864411840108f60fb41fc801907621c743a4874b14be27dc34b8077023e189c1488b3f167a2d0404286e1193e350447b8753149a091c18e8a771e5a0d7c16d8c0b182a291c58b8b29200e085c27489671641047e4fb882308f613dc4468529167e2d0469687531c4a047c165407781261bbc00c874b003601ac2008a5f0522086437083ff010a1a5c3a489f707f21c74411847b07da0ec427b8529167e2cf45a08d2d1a66350447b87531c4a082c18e8a7712923e2c4d982db05ba398c5dd80768127006c03583ff0432208c200847b07da0fe400c802f076227745098a1709ee14a459f8b410ea6047c39685130a8e2c14049888d05972ac4138c7751455024e00d806b07da006450b8a1308020fe44ee83b107fe11ec27b8529167e00bc39686010b8620ec5a088f70432208c04980850cba0a7a10cc01b00d6100400c821905960ffc23d83ed005e0ec430085130b8628ac27a8527167a35bc2718d331e2e08641658271003601ac1f6814b080213d41ff8019076227ac4468775029226fc7c78613120e19842bf8b5b16f10b2e10c801b00d610041ff83ed07f200641d8871d0e921d2c13789f7145613d46d5814b167e2cf464f8d2d1ade3894165829081cb03947d842cb86be23241674219803601ac20083ed0032284c27b89dd07620ffc23d8529167a138c463802f0e5a180428985c30abe0864446819714561ec42df8775029615c430942199dee30a2049c019052101ae035863f0125055e6d58531026311f413e40af93d637e2049c01b076202bc03580190262024c1f483f30596086413b828705a2055a232c9b11c1e0dbc19d8c5085a311f427a813d13d622343ba852f167a072c6b78d331b9e09846dc8397072a36b47c781c3038a0cec38c82eb044634f457242cb8262086401782d10036024c1f980f1015e01ac1f4813d003204c410c83b113d62f9c6fc41579e2e0b2a049c1570262024c165c219031300bc2894157803202bc098806b043200bc00d83b10806144c300855b0aba170c1a989eb09ee055c3c2827703122cf43ba82cb1a66256c6d64353805e0b4600c863a82af15742ad840313d6055c165884312f61bc447f42cb933e135c47f4131826218fc0354131803200bc10c801b0c02170c50989dd00d602bc1d8813105960fa41f9813d09ee223413b8dab0eea2cf40e58d6f09c634cc6e783970c263e3c4df804908860bac352886a859704c400c802f0432006c30085c3142e284c4ee806b015e0ec423d8189196209dc09d84f90eea3c8459f8b3d16822d0c69681cb1a66350447b8d891b9e09847c7828700fe090472481c3038a03b40708101195636c41008ae50db20bb41d5831706ce1c320c4c3b1027a13dc44682771e7e1dd459e81cb1ade138c6998dd302920e5430989bf1b5a2b247c780c30d4a257c2d341318032285c509806b015e006c1d886b30032285c057802f0432006c289855d0abe156c2a386011426277403583b102ae32c40788b01026209f437f813b0a2e01942df83530cd904c60788627168636245a088f7167a34cc23d807f1c9204c409b86110c1e062436c86cd156213cc2768f71063e203453041898c4e2d046a0847b048e08040d0819d156232ac2798fbc82af0ec43138b431b122d043a98d41167a34cc6b7847b027a13dc44687210736052413e807f030a037c0758db100ee1b6436683ab0e521e3203bca9f1c9e07fc7a786a303ad01ae03580af0432055c03b82d113ee006c1f9801907d20ec40c482cb1b562d0c6c48b411a822cf46b781cb167e34b427a8139050e1bbc69b847d01021b84100824103fe21bc0c281c3038a0e5407680e102020d8c6d8826116e62ea43b6867b0e7d01ae057821902ae01dc16889f70036)) (q (ReplayFast.packedGroup 6 0x97a442c0191a5a11ac40b486b80321ccc4f48c4d1a9e190c3cf45c78d861e0439087ef051210042e386438dbe0a3a2e3c0190e6627a43a78bb5176e34b43a9823f1a5a327c00c85c710d6190c4a38909119621bc4de828112c21adc0d58817047a17bc18a464391ae3d2414045c79a5a006437c87bb12ba261c46b85c70cd2241c7a489b68b8f171c321486b8a0a13fc35b88d9131626ac4a3486391060a02428c867102f08fc4c68f951321200e4378cb68fdf100478e478d8cfe252a3c0c4010ece134c7d647218e420a3a3a7c7330f3d1cfe4448ff28e5b18d400c47218d86100400c86df0e02277450f8a150e621d9c3cf8bb30c6a34cc48288cb10de3fcc45147018802132a37cc861109e1eea378cc9f14891b2648b81c5088207fa361c4011eb11af60a585a08d6713fc58e46af87ee132a33dc0dd1ed51986780861f0cbb15ac2ff465b9fca098a323c1c108b918fe1c3836a8ae71b242b9890716690bf612d82fd1a0d181e0848e5a8b9314b44408d22898b131420d45a7859a0f6a2d2c6470b2b194c00c438786720e1a2c5c8ed133d15fe25180c3194d153627a814b04c114764c68b031879146e11c852d09bb2b145a244d38ece1d9466244c39072173c78d834a891b280c3c2447194063cfa1a9c12d1b610b4616880190cae196437f42d58cb20062168c64f0c961bfa165c4590ffe1ad4302429b8cda317c10c426f8df223bc6b842198df223bc6b9419b8b0e003a0b9ca3d02e6086427a819a8433102c500807f08fa14bc59e8b411686194432c86451a66350447b87531b12090418f831d1c920a8c15282a705ae04ac09c812d0266291c0038c0715c2085c0928949128a1b6433488eb12be1db44dd421791621e0c10acdaf0b91066e03f8a3d08fa05cc0cd831d05ae102c50084e709f2361c7248645025622c4701419b940211f451e88f7168214c20b9ca3d02e62bc447b8d111682392409c8b9f031327ac27c878482e701fc23e8a3d063e05cc15382a5147a04e427a8403030a32dc541886f1c6d05ce00c8639006904f636c81b281271d6c3af8b8480ef1e1429783f30162117c10e406b8b0e025c2df402f8d061c1200dc46905b2242458c4019803201ac5108d37003201dc0c481730522006c1ff813d010a28ac1f68093029600bc289854707f2100451383b109ea11e42938b3d1ade2d144378c5702920e541cd87c506760ce41678f7101ee067451b413d82e6062409e41738336006403581728337006403580771456006c1f6819b029622340c48271080213d41ff83f9005e0ec43008291107e065c5138479116e149c3fc8b3d168233e40e58d6f1a8223dc0428261138236ec1078bc70b5228fa0cdc0930313006403b806b144206241488a5f0efe2474374874900360ffc200830f12a234dc21881e70936224c4bc8524831300643a5801b00ee10040358a2b14be1a5c3a483ed09ea0ffc1fc83b113ca06240cd818b111a052c3ba8b3f167a37dc0e58d6f1a6609840a48dbb072e26fc109820f05ba245c77f8c0b1712001c431854d11c21b0a0cdc06b0032288469b801b00ee0fe4200801900d6297c148871d0e960ffc23c87490762370459f8c9f06be2d0447b8b3d1a6635bc6968189010a28ac4f283ed09ee1a5c43787410f8a0b3c0a2813f033632ac3dc880f053d062600c8749003601dc20089e507da13dc3a583f900d628841d88595145622340a587751b5637dc59e81970396138c67c82610ae2084c1078b6882e7288469b411f88f20c7a03bc11f0c7e01da09bcc571a6d01de09b8077027b00640358a2106a504de08f863f003201ac51080770dfa1ecc09e8137023e00bc00d86011a6e20fc65787930bba1ad47d0832b1af104f608f8137003201ac51080770e021ecc3c9863f003201ac5108701005e18042898d370aba20fc65787c3040e24846bc4137803201ac5108077023e04dc31f86fd0ab638d43d9413780ee062208fc0770125017e15282a300bd024e00c806b1442150400c806b144200bc300861b1a6d01de00c806b1442024c5cf80190e96006c0498cb101e21d241f5806b07d201dc52f86970e3a0ec44f2813d08f2370459f8b43193e34b46c4835f047608f472480bd0342067c09b811e827b006c04983eb00321d244f2874b196203c4035807714be1a5c38e83b104fa04ec3ba84f9031639ec59f8b3d168618fc109820f193e34b40e584e31b1208f46e68185002a016401e80651316264452380cd12ba218c3dd85711e32221c309409380ee18fc09e801900d628840498077003634dc187880318ae0cac2ae8e28827b0064049807714be18fc00c806b144213745ae820709a5024e03b813d00321d2c3a4871d00360ec40498173052e1dd41fb83fd00fe03c42838e47042a344419c8b2282e700643a5809300ee223409e8a5f0d2e1d2438e801b07620a0c4f284f705162cfc59e8b43193e35bc6998d89072a05cc1f980f10676061411d823d00ce33a43b487191b5905ce4f284f705162cfc696813d111a2cf46b7839520020e5c64f820b168636245a08d4100fe11e46dd8149030a037c52d8db109862a7c67481d703f1024e03b863f00ee006452f806b144209f43ba850702e6223409e86e90e9200bc00d83b1052627940c58b3d039635bc6998dd3072a26fc1068337120632541038d7880ef) (ReplayFast.packedGroup 6 0x19a452382a500f23fdc1b640bd8ece13e42468b451a9e1e7c5a08d41167a34cc0e58b3f1c3611ec269824b017a07fc0fe801b00f208bc483873f11a1134e74386da8903161c2694259803218d42e38023010e282427c848d168a353c59e8d3303962cfc70d8c9f0ece224c4ee801904b21a74240812b1b160a1436f8e870f3e17a42f5872b0e3e1b6e44f836e8d3b1d9c2e384f900321ccc3a780fd110a1b7c36886c5047a08ec109820f170a19a41d58afb153237941b9836910ca214c79c8da511120d2a240c893050a09642e38023010e282427c848d168a353c5a08d41167e386c3b3847b1126277400c86df0f3e16942f485eb0e561c7c34e8d2709011a76121819889a716ec2df86850e0a1aac0db448180ca024400780b51e96383212cc8930b8e008c0438a0909f212345a28d4f04b235743b389dd00321d3c36f86db0c1206640848115001e161c5c84259810e224c2e38023141213e42468b451a9e2cf46b781cb0ece277400c812b02c23bdc6c58263002235743a78213041e1b7c36886c51e8219a44418a4700920e5a07fc4f504b205840ff80650331021e00c87310b8e008c23d889313ba14c459f8b41168a327c69688f71a9e08fc043898b131a235c42780ff0f3e17b436f86c5050a385c11d823d170a084402c8cb5163e008400a82e1062d03fe449801913ba171c011847b0a622cfc6968731010e263443383f909a6232a043c0190e62171c01189dd08f614c459f8d2d047e2d043a988f71a82386c5178893010e1d743b084d30d3a03fc4c884810182235c5c28c310cd21b9465a896f101a12944a4836f0fe203ec074831d00da291a372c8d70cd22a6446c883712ca0dbc58f80fd01f63d0a240c9dd1126171c01180190e62021c269869d01fe1d943b0875d145e182424040ff81fe0062240c01908f614c459f8d2d047e2d043a988f7167a35bc70d8c9f1322235c46c8b8518622b7438a8b1f12de13c441988370dca24d424082d90f330fb4465448196320e4412783ed02c21202372c949088a1b9238acadd08f625942528cb5101a25243f886e5863a0c6400b82bb11160dba34ec799010f006439885c70046277423d8531168a353c59f8d2d047e2cf40e58c9f145e224c3cf85a50c6a1b7c36886c50c121a744c8893f126e021c3728719094e19a458f8a8109e2299413182df05b202f40a746e584ba097c09584f507da12060cc828501ba08ea043c8d9168223dc59e81cb167e330423d848112ce1c5438c8087163a2a840ea803d00920c72043c4f10886073c130831d0632005c0438a69169a001c2ab80b70be112065a088f7167a072c23d866914da120458f8443039e0c7418c8017010d120620884eb094e120402182608d3b00642f6884f050a08ec70b8461842209ee5c28c3112dd008e44989dd0b8e006450c8a250e6213e43b388f5167e2cf45a08b451c3634b40e58d6f1a6623dc6a7879f0b4a18d40118d8b04c61a74102895d12c2257c13d83f908c22644465886f11460e541cb80c305ba0d2457e86f888c3257c4ae869d0cea2e145948b9d0dca11e40e281f116ee238c2128cb5062e1fac18f427b80321cc443389910cea261c4474205803226f44c6886f01ff219c060c3f91195008e4ee8a250ece006450c873111ea2d146a7879f167a072c59f8d2d1c36224c10286d30d8e261c1fc89dd0b8e28943b3801914321cc447a8b451a9e1e7c10286c70da611842d286c10c6a2d0447b8b3d1a662cfc6968cc109f2224c07f802310c2232c43788a3137a26fc0a2813f12be382c3f387f10cd20c6418e8017148d008e3988e2f1aee2d2c0118003018217c43ea8556804735dc5a58b2b16d619a4540898d12ba173c2f885470faa17042ab8e0b00ca0004011827b029d03fe4ee8a19144a23d459f8e1b1a5a2cf40e582050b8e1d9c00c8731168a353c3cf86d30d8e261c230812b0c6a16945a088f709f2224c06e80b70bda06644c68e2f13220a640328961170a19a46e88bdd14f62a0412f80ff038a070c00e8b1d029e0c5c18f88e305ba20924c3c7670b8e13e400c873110ce2634717899112c22e143348c0506ca260407e80fb01d2088c52381c304bd26066df8cad11d10816095801914321cc4512876713ba23d45a28d4f0b4a18d43cf8b3f1a5a330470d8c9f112618241368a3b0a8e161c4c08199050a0374019823b047a385c007820f0cee0424433898d06e617c44ae82051bc92606449801914321cc451289dd11ea169413685470c6a2cfc6968cc11c360fb41fc8145027e219c4c68e2f12ba222c1b985f1054a37ea445c0fd05091186095801914321cc42e38a250ece277447a8b451a9e169431a879f167e34b470d8c9f1126118423684790c1209b451d858711160fb41fc8145027e219c4c6896111ff2c747b88cab01f60dca445c199050a0374019823b047a003c108867702122c744338a97111523d651285c709f2277429648b788ce395a44fc0c309462aea2e3c5c71127193c00c46b38a0a1aca1a9c13306a5223e5948d30911737941b944c3818e130a443cbc31af12216108823a90d708dc3f7c24f03f51e0614e8c968e4301bc5e34643876628fa2e3c5c7143e1c022e3c6c30f021fbc144886b00321ccc4f487210b8e190c3a78bb5177e327c694828f08d611dc44286f90d6e084427f823903d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc401185850b06002c00480190dde27740438a251412359c36f873110ce193c08983ff197e066476c83b509ea36ac09582a1058e00dc59f8b3d168a1f0c2e08e1b1a5a072c6a7882b0e0a0dac4c68e870f3e19bc19c871104f500ce0e1806d05b60514027403180be00c401982990b8d00ce44f8cc5006634da44fc5171a4e008c2c187150b82017c018889f18ba09fc4f886c1003203f4008870508fa19bc26583b107da0ffc2988803167e2d044338e1b1a5a35043a981c99c5e072244fc5171a4e09fc01185830e2a1704360803100be19b462e866f13ba006451788030f33228c3cc480388fa03f439983b51bf22cfc5a08b45193e386c3a98d4f047608f43cf8e41033e1d7c0498669180a0d94117886510a623ac6ea8946845f3ddc7078224835b2cfc5a28c9f1a5a353c522823d13221e7c0498c051b6900ce4ee805f0062145c0118583002228546628a25141211f479b86df0cda170c00c886701fa1ccc33788cb07620fb42988b3f168a327c70d8cc11a5a353c11d8e0f1eee17c411f879f0e26200a018c51704f2145c01883ff07da017c0d6822e8063017c28b8d270046002c13c8891033200cc01885c10412363c0438cb7198a06b445148918c4a232a3eac64f00bd145e449805e82e7024c602898080bf017c45181730faa04e400587410aca0f4c66285070f8a008c43785830022006428b8d67077a385407a82cf1626392228bc05f0e8215947fd44c3933e12c411541739456002c02f87410aca0f4c0b9827687a723e437f85c082e7008c2c181730cd90f26228860482e70064079805f0e8215943e280230c42228c662886f0b060044005866f0de617041418d67013a0f4c23c84f70a4e2cfc59e8e1b198234b46b782cf026a04bc68489cb16962dac2ab8173142e0ea667d87b282e71cec4f28867136217c47c685ce80bf008c2c18011001600643a787950faa19b42b185c10142359c014809d0792219c02f8da1050611e413b81730f5e34da0b9c0190e761ecc34a89dd0c12234c6ad405f8032170404e80f507920194337888f08f2017c4ee8a13144214c428b8b3f16820d4c0998c9f1a5a3504120835b07561d1c1d48de280bf223c23c801901ea219c1e4866f196e100c44f87590f0613e44f28527167e2cf45a08b43193e386c6608d331a8236241b783731c9202fc1538133195634245f68b4b0aae130c02f81730502203441a88908987219c70b873b0985227e3d982970e8d223e3838d3690c3347c4c648259962232a401c2250aae2d3c55a44c38be2221426147d58f2a008c2c18d270e2a17023b2c01901ea0ec40fe8201007a01fc1f489b106763dfc65587cd0ec9072672788671b7e26c41b78e0f06e63dfc19d880d06261eec0e481fe8ecb2b7465a82b9120a3a62011c36d00461e523a7ca171a6d1bee07a85168047006401187410aca16ec3278d268b1728642c541ad8b8e13d40d6402386da224c69380230b761d3c31840238df6349c0af85bb0aca1f0c4658d3700460ffa3a7c6ab0e2b158c33646fb86da00643e0889b0df616ec2b18dd90cd91bee1b68d2711261e52304c9dd0a61134e4ee8d3686db16fc01685b68437282437741378b8e04dc5df8d830a5a021c1d881ad0b8e0eec6654137810e171c6cd80190c9e0db404385c7035a086c23c84d30dba1b0469385c10aca04da269c0190e2a2d046a08b3d03960044004874f0f3e193c2d281130e3e17a42f58d270dca134c095819907da051409f8db1152a2adc1d581c704be376c0fe44d3967a072c59f8e1b09a609821b6c0190c9e18243a78284845f021c37741ad8b8e021c4f881ad03962cf410dcd9b0a5906b63b385c713e2021c00c836d04c6193c6cd86e5043603f4399852d167e2d1464f8d4f047a1d3c36081ed0359086e00c864f050a00642e3801113e21d9c1b68d8b04c6193c37d83ed010e1b946cd84791d0e070c2978b3f167a2d1470d8d6f1a9e1c541178669113e291c1c7839501720b7444184d310ca086a117c0190b8e27c43b380870b4a08ba37dc0190b8e27c43b3836d0c9e002408980870b4a18d46938d9b03320a140b084790a5e2cf45a28d6f1a9e1c5437d822f8e3e08bc3cf47158e561b4c3cf46fb8b8e3a1c6c5889f10060e52372c3f909951a760348db086db0db43b385c713e2021c00c864f0b4a366c14286090e9e2efc6c1848d0e0606b2304c6c1010e06b600c86090b4a06b21b6c7670b8e27c4043801908f216946cd852f168a353c1b687310f3e193c31a86c11a4e17042df85631fa10db62e389f108f2021c2d28d9b0a5e2d146a78b3f1c3604ac1b68043038e1a7236dc3ed09951a763b385c713e2004400480190c9e08bc693874f0f3e044c6ae872b0e3e17a42f581990cd20dbc1f6833b148d0db604385c708f216944f88d9b0a5e2d046a08b451a9e2cfc70d812b0ece004400480190c9e08bc693874f0f3e07fc6ae8cbd022617a42f5806d087606641b7837307da0a8c1c34259827e291a117c0190c9e349c36081ad8b82159462d40bd838a071c58b81ac8047171c01183bb07623e7a043c72d0b8e008c1dd88a30762232a011c89313ba171c00c802308f6021c50484f90ece123459f8b3d16822d1464f8e1b039634cc47b8d4f04b20fb41fc869d0df61e7c395871f0bd217ac14280bd1b16097c021813f038e) (q (ReplayFast.packedGroup 6 0x27f2506c9f309fe26d44fec6b708ea261a4d7c01910ee32d44f989fd159a30ec7c68b850ee60744131825d135e08c44c649fd803221dc3dd8adf103e23dc18d804d009227f43b682130caa2b2c12e49fd803221dc65a8b851baa1dcc59b86cd0525221e32b80188f2703cc00c82d501e20374443865714521e4c76b8a5f035e35624e9c5831d99273e766822c8f271e4c31c877c938b1bf451489c50f271e4c60e49c58d6a35e2443c2d501e2136c37a8a29110d26ae5ab8a5b15aa0c6a4cdca290dfa1ecc5738a5e932f2e8c52f4987903e2c7c4a249779fca096a4a6c74914be1d0c2c188fd17ae323c780450596ee26e2234c85510920c6c1718da4839f073c16f84690a0a24242248ad104b520d61c78397106a0d223f4c7e90082302247ac8491ff9231e5398d589123084c11c482d905a3cba18dc31d0636107c15d486b8e0620962c185be900723b46b942d581e60b523f9c7f3009a35ea3ccc6310b7a05ac63f445b8b0e160c2c28301001e19b43e18513059a116a126c6290b0e160c2ff86010abe0934007457f8ba617444e741ab872e0e5416c82db0afe401c506825a835308f411d8213041e08441d581ab035235b452d8501072d1c560d086d910d51c164508cb1196d18e63228639003112ce42c84b28de3045c61346c7832a144a071c0e3003114764b0851d1c1d05ce31786310bae066a077c893010e1b1c03b83b313ba0064382827908f209cc07780fd1432282429886df167e1bc440140ef8e0a006443387310766021c4ee84790a622cfc64f8e1b1a5a263413980fd047603bc70789b10e3225bc6aa822e81df27741d984790a622cfc64f801901fa291439888671a5a264470d8a2f01de03f452281728e0b021c13f46c78032193c3cc45d9801a161c2ec448186de031429841c98cea26420b4c5bf0d0a16ea077c0190e62021c4ee83b301fa03bc51184791b822cfc64f8e1b1a5a08ec7178991045e2dc44c040ef81fa1cc41d986df08fe1e7c5da8bbf176e327c70d8d2d0c061d4c1af81c880ef0274798809d0996006403b8707010e038e327827e80ef0274265801901c603bc04e88cb01c601dc03287410dfe1b1a03bc0e3004605a437f81b700ee0a420dbc00f019723e41bd4077813a132c0b480cd119613dc07189dd077601dc5a18d890e8206dc06e80d10196061409c8da1112208b20dbc6ff0e8222442db87e10ac20e0c33680d901a635aa0b4c09d0996038c38240ef810e03ba071c09d019a232c27b83bb09962774011801902d21e1459e80e3168105a6032807f1dee0664084800f090205a2071cd6f10de033423d84f70776027426589dd004600646a088f701c63bdc0db80870dbe1e141398b450e66353c41280b5001e14f424041b780461d043e2809d099621bc066847b09ee0eec00c8a17144e0a2c39d8b3f193e34b40b480b5021228ac47a824105b22dcc4278a5b01f2310a0b4c00f0a7a2712071c7410f8a21bc1dd809d09962774011801901c6224c6d08715001e161c0b481b68e2b224c3a08fa10f2a1b1e44885be819b027426589dd004600645118a2114320eec27b80870e621c5423c852f167a2d045a28d6f1a66350447b8d4f019a161c0078165119621bc3a087c50c9e02d408482730332019441286d30d8e231c3ad88f505b60b646748df303f123d61c88317066e2fd2463c9bf1e7a26f2412c79f1c8208040ff875f19d20b6c0218396819b317404e84cb1442021c2df85b718e600642b087e11f36193c29e815f0322033238ac09d09962884382c087003203be3278278819b08b406c8382813b027407787150e82231c38288910e0603342db87dd040e384238ac0ef07f234dc4498a208c13331438a40ef81de1c146628a131a6d0fde0b48f0881df0fe400c864f07ee27ac04e86ff01de23d41fb88250e9e027414383f9003203cc39d847b1a6e0ec43048b3f193e08f45a18d891a5a1bfc01187c30faa161c00780b506ae175c5b78847030a256c03a806912991f563ea801891eb00643df88910b7e393463a48918b06385444840ef813a0a1c1fc809d0dfe09f409c874107ee27ac27b83b1003203cc03b8b431b12061403288910b7d02761fb83f90762008c00c807f08f21c1404e886f198a1d0444a88c709ee1f1447a80ef01e625dc29780e3168636846c48185025608b43ca85bf1f42176a4bbc9e513d623b437e89511ae2259622885e78856126a077c7c504ee038c4f28d5c81c704e427b847900fe14bc59e8b41168635bc6998d891b760e541cb818505b60b742f580ef01c6179c6d88a5b18220d0c41b8d6d137a26e43b68773122e0eac36c88df034a2cb247ac587015a224244fc9070d4626fa448c79518f6170204ec70507f2008c69b8a171426209404e85870b06003c05687950cda17042b087c306ae175c42384b112ed02761fc87050f2a16fc2db8fa1013a3ba4336877d0c61209600c87bd0b0a1e543eac5bf013a2c3238aca251a6d1c1644983f88a2f0afc76c40238046017c28b88930229169e45188248a2f006401185170faa0fe22b2c565059a00e228bc00b1196228c3a088950b4d04de23c85308047008c018851704e5013e23e852e804700c402f8023001600242e3804f13e21d9c27c81371ace145c08983ff11220662027c0230b06002c02788f90e2a2ffa027c05f0b8e) (ReplayFast.packedGroup 6 0x3c407584d10066221c09c83c50a7e0a841608d5908760e4c6118c41189e140431c88c50c8a060475e8c1d10aa1c7452f87ab0d2e160c1498bd7039e151c284cd4d0bfe17443e141cf803221fc28381cf120a1cfc4dc8ec90eda258476941cf97321eec65a8b6b148e172c0e181cf1d8a2b2c32a8b848a0310ec00c888709a218e44608ebd0e3a297c34b8b72872714ec079801905aa166c43f850702720f1407884d100660fbc529839705ae23ec06e80f301e20b5426880191ab210ec1c9884910aa00cc06f80eb110e166c2838d29027221fc1e28a53072e0b5c0bf83950c0614ec29b8a2913ba18e44608ebd0e3a297c34b850104b6040410881f9069211dc57c8d6c8a0307040e1845d1a12272c523890316962bdc2aa83491d9227043b686688727037407980f105aa134401980df01d6221c2cd85071a5204e400c887f078a294c1cb82d702fe180c1198a2913ba231431c8181100a204475e871d14be1eac34b85830b6e2dcc2a38c351a660e4c0e189c28727096c76281011c1607e449e89b8846703cc00c82d50b3621fc2838139078a03c406e84d100662fec5298395066e14fc160853b01ba03cc07882d509a200cc06f80eb110e166c2838bfb1a5204e400c887f078a294c1cb82d702fe2fcc3a98bf1145227741f7833300ca025c31c825d118208cc6ac425d97f634a43018bf11a5a3dd47c680a504b60974080846b03f109765fd8d2917e234b412d826304621dcc5b94233887634b42cd85071452277409c84d11916307429b871d14be08cc34b816f0f86073c3fb8646846710ec4158d2d12ae174438e8a5f0bfe1a5c2a381cf0382070c22e89fd12063b220e7c25b04c6084c1088c83163e1f1a0bfc3ef092500ce079801907ae0b5407580f101be1e4c40f89f302fe166c0e7829300fe11fc119825d027218e432b8033118a215452d831d1df22ba457884fb0a0235bc556839306922bdc4e584130386067c0fc40338f0627cc40f847f149a22ec43d8033063e0c7453b89ab05560b6c1c4838d11aa0eb40038cab1b62302c58e8509154e2a946968b2503962644385825b038e0eaa284c47f0482283448c8967128a1d4c593403388fe2bac5788aef1a5a2ab460f82410066235472789910d821c743d940338f7632d45238b5f0af200ca12ec51107be166c31c8783116235845e0825d08b21ffc181425d87be1444458859b04b90c6e2af85fc846711fc03f859b17f62bcc31c831d05ae08cc1ef85111162097667b8b510a120a744bc423388fe01fc5fd860304822a3431c8af3063a1fcc18f8bf11a5a2fe4526813900660b7452d8535055a23543948990839f0b543c981cf08fe0a4a0e7c0f30032212441582d502fe166c3c989f3103e0f5c07881cf188230f45798d65118a18e40c0886f10ea0c742888cf705ae14244bc41cf81e60064424879313e6073c39489631319073e3c980f3003227cc4248f750f7205fc40f83d7039e103446c8989106623145f987531f4a251434d8b85182624620e7c0f3003221243db82d502fe1e4c4f9881f07ae03ac078823304ba23145fd860315e6073c149425d8b36006440f886f10e621d43c182930a2201fc3668d610482240c5568c21129108ce3c980f3003227cc4248f750f6e0b5440f83d701d603c406f8b8507562b746d882bb00d20c7c57888f7155a2fcc4628293105a070c4d9417f81e600643c989f3103e0f5c07580f101be09745f88bfb17de34b46948af31a6605fc3db884912ba21c47ba8f8d1312236416f890712720eac34e823285bf26dc4dc8773136908ce18e831f05762b543d28d091aee13fc09980491c89073e03f847f141a0c7c56d82ba82ff09745fd8a5315e6180c5f88d2d01e600643c989f3103e0f5c16a80eb01e2037c06e81810c72195c0bf8a33134e11fc5268241063a27f418d81c305be073c0fc8855046631f24fec9cb148e2dac4fe8668946727cc283887f072a0e5c16d8a5b1396215446a8af7131225841a449a7934e23e42e989af1f1222a2506c47f149a28ca4d3ceb70d67160c52f8ec684bb03cc00c879313e6207c1eb864504ba01fc5064645909221c4462425d81e600643c9864513e6207c1eb80eb01be269c4e58a47195636c45b585cb141a11fc526825d0f7621dc48288c5146e38144a283ab12fe23643b686550d66311c4de4a379832308c32a8603146709041d5425d81e600644f9881f08fe293407580df000e2b846d883d710aa2354462817f10fe04945668c3b1f1a26444c483ab046226b40e3825c824b23dc3a9831d024a2512506c2d50525269e07980df01e203ac00c8793103e27cc44382d50c8a0f5c099831b118a21540e782928143157c05085bc839f00644f9881f08fe070c52689a7184631046278e05039e2a9c5558aef063a0b8c65a8b6d170a27f62e58654839f11fc7028a4d038607fc0fc82330202067c04a81cf16ee24dc7f489b90eda26d65c286b2934f180c57981f9063a0c7c0cf82e307a70aec56f87ba863700ec00c89f3103e0374437887f11760c6c46a89af001e157c1e9847f0386269c4a28c19184634b43018991136708cc0fc49a7936a269c4d9898904c634a462049af82ce30a218dc01910ee27cc40f87bb196a2b7c5b685cb135e198c3328f75188230ec6948af30ea60c6c16f8049141a098c12d89b30422))) (q (ReplayFast.packedGroup 6 0x14ee109876d04c114e64f3819d0a6621fc1a187eb0fe226fc4dc875912b6129464187490f66267c36088d3128514d640888c50fa21f4c0ba4493920e124a1a1c19d0a66000c0008343103e11fc4628201063e20c436c82ac8a6710fc22181f886870bac5708b8916520d0c36c8f5b162d143632c887f0a0e04e428587590efa098c13089bf072619b40e382130cde3bfa285ced70e3a08f2284c83108861a9c3f8891718162bd45c48859069113562518003000221fc1e28da517122e6455b8ae115ee088c175834901d639921c9c44508860e4a263c9bf1a662fba1d3c1f904021b64052430f8066357216acedf098d00ce07982d502e20064019830f13f627bc4ee874919c90c3e07980190cae0c3a1bbc383069a1382187c17105aa03cc1bb801900660f6407580f101be037431c84c902720c3c1d3845d803221fc27a86fd0e3a1d2452f84d50b062cfc59e8b430b7e327c6968d6f1a66359447a8397118a21542808a5b04222b24058823905fa1db40d080a4861f1bf450782970f061ecc52f830f0b06081c2df437782e203cc16a80dd06ee117431c84c889ab1d240c58531141e117c18744c989923b2c4548a5f13a63e22264c4c7135e135452f445d86ee05c4079801900660f6416a80eb01e2037c06e813909ea18e445e88c1070b00641be8d07167e2cf46968d6f070a1c741d3cecb098d0e161ca8991131a1f2441b84a50a010df63a48a1b1e2218021bbc0f3110d089e11385cc83073424533808a82e303cc00c803307b2037406f80f101d60b541bb81710c72221c1c28c41167a35bc59f86ff03060df4004800d036d0df64e58af7183a1bfc00c8a0106fa1c743a48a5f0d2e160c050800f0ba618ac2ff86290256059c2ae886f09ea3c041ca88f513fa0d2446b8fae830703cc00c803307b2037406f80f101d60b541bb81710c72221c60e838518822cf46b781cb0dfe280401d813306fa1c743a48a5f0d2e160c050800f0ba618ac2ff862902ce157443784f5072e0b94780804911ea060c12d82110a010df67658c8b1bad05c6443801914020f647d58db1007614c437f801907b2117c23d80b106fa0e9c683818b09ce13d41ee86ff01620e9c06b8a5f08ba229c14e8c97070605c415e85d509c225d4423445d81620e7c19a858905821f0a1d3c74901af1704300855f001e035c06c80d519290e1637f801914020f646c186390a6211ec058837d8d6616fa1bbc29700650cb627584f11ad90bde6a3862684d31ca439c8b8483bf11ac23b8b1c81a707ec7ad81c3075900ce07884d10066034c46383ef03be0a7429983a70c7232820efc53901e2077c6ac425d8386098a0efc0f105aa134401980d304ba077a0c1c855102227cc0c18c7c83bf231c149850d0f86077c495845d0d760bdc31c88a884bb03c4268803301a6231c1f78f9683bf35641f7825d06ee0e9c3fb826903be117212ec3ef065905f60be866c835f28a40d78a5e8467125451486fd04ba35c2069c0dd01e603c416a84d10066221c069837d0c7208cc24a86fd1af235c412e84590ffe0b2c6f685350b7d097624a83ef09a20cb46f482c1120227143a18ed68467037407880f305aa134401984c90032037c07580d304660df443f850713c2221c09c83c505263af460e871d14be1d0c34b86e70b0623f45eb8c8f04ba2154424838511ae068436c85090a8e1a045998b09187e3ebc280c395072e0d2457b8b9905d2272a1c2c0191092215443f850713c214045298385072e012405289fd0eda311c14045019846313c140876d170a375456e89b9056e25fc4b08ed308d625121c2c5071a52294c131825b072a1db41088cd684bb0b5407980dd01e2134401980df01d6221c75e8a5f0d2e1c740698293003208cc1be887f0a0e278409c83c5118a2fc412e8d2d00ce3dd447a89fc86fb221c1c284c90a160df2119c0d301e60b5407884d10066221c1198501070b12544cd86fd061e1e0c3bf8d791e2e246c6ff437d89920df41c287a30c750e1626883850a76249c6ac453b93aa297c31d4385803214fc1c2883d107e349429d86008a7f358431d853b94be24a46ac45358d72297c3d985b10a25140607980dd01e20b5426880330466221c264863906fb3af460e894c846703cc00c88c101e6006443f850701e20b5426889e101a6037c0758033110e04e411984950dfa0a4c6bc8d711206234c1be89bf0eb23b5c52f897d1ab10df66238c4f1a5a34a41be899089271dcc0e38393937e3fac131423381e6006443f850701e20b5426889e1027203ac06f82330cc6199c4838773137e313c6948263014a0a4a119c0f300322044402887f0a0e03c416a84d113c2037c0758033110e04e41e283ef07262ab456885350a023dd46208a53072e0b5c0c08233092514d607980190a0e03c416a84d113c2037c0758139188e34b40e7837d0525140600c8811100a382c4f0828113721db449d893d05260eac70680671b610e4e6268c3f1eea382c4c48935137108ce568837d04661dcc65d437d8e5208c439c80a504b508ce5568ac5039e30d4699823303421b6411c87ef1ebd08ce705828113721db449d893d014a07fa0e7cf7506f9034e07982d501ba03c42688033110e073c31c8ebd183a297c3d585830b6e16fc2f98d6701a6358a0e7c23301e6006416a859b10fe28a44ee80dd01be) (q (ReplayFast.packedGroup 6 0x2c3c173839681d7344407542e7824604e41e282e7150603ae075818485cf048c17381390a0e21fc00589e70926001400183c5039603ac0c28a85150e327c6a0830f0946133c283853b06820b94069c53f074e034c0ef83458db22e121a0ccab19d2077c1d3430f93ce124c12d826103861db45238669099e1ce438a41238272141c43f800b13ce001432880030cb20f1423e804f167a2d045a181cb1ade35046c483970c72048c0c28033020a0124080c25b020207e2091c07f01020a5c3a581231d790b9e09c85070016279c3288659078a1d24187865709a2013c5a18d89030a18e403f8ebd052e048a002c6510cb221fc1e2850702720cec05d8005072e2c3c68882e6800b02ec19d86510cb20f1409c800515060b9e0c28657056f18e40f7c0650303022c75b417f83be32d417387f1163a23644a2408b8b0e0484359400581760d04061834506760014328800b13ce000c32c887f078a141c09c81cb1a66096c130889f08861db40c090071652237c0458b89102205fc0ea8a9f15c60bac23a80bb01860a4c2968b3f1682327c3a9894b0cee19c411b828682ff204446f84770db2252c6118c1f1b06359402788c510aa1342045c003000a04e428380c30396096c221800b0ca20cec1a28341017634cc130876d0302401c43f89e7113e2ca45c98ad7078a1ed43f582dd0fe20adc4dc896d03de075454f8a6b011636245a1852d02fd022e0c28657011507be46f8477034a10a46414181888621fc4f3889f078a2a6c57081d50302061403f81f103d207bc17587eb0fe2252460c8c23193e360c0278235099d06064f3887f078a2a1c6c48d1111ee1d4c5a18bf9009e0604175807f08fe207c18f88c50fa62e6465a87bb17ca2e1435b886d0db23e920c0c7eb0fe2320c26840eb8066133a005c65101d6060443f8139078a141c0058bfb14a60e5c16b8d83151a19641f7803308ba2784296828c87df061432b845d00ca2c4403f81ef13c214bc6798a29092a0ccc1988d71108a0fba0c0c87f02720f14283800b17f6294c1cb83951b0634a43018a8d17e2327c07580030cb2096c13184a301861d643b9876d0cae194422e8181030a019c4e58ab50446062c674850a830300cc0c0810104461d2c29981f9156a3b5c23784128b131fac0e181c51956270c2aac8151969117632b86390ca21172005c651001514fe0d0819f1471002e32b8659001618e422ec74914361bf41c2c7b30efa38b42ad8ebf04de08642c283c8804f17442fd400b8cb221fc1e289e10cae18e4328800b118a217401382338a720b52013c6590e8638b452f89d30b0618a43a586fd13c203ac00183c5027214e42aa85bf001a02d47d0845d0465002e32c86570dfa194431c80eb10fe0f1428381391182002c013871d0e96297c01986970b0616fc0328185150a2a0c64f8e1b1ade08f41b9839703421f343f58898804f1bf416a80270b7e066e5c08dd6804f1a24013816f0ab617d42d9853e82df17ec2db80d1033502b65c48bdb1051002e32c853905aa19642aa80b5001a002c29c86fd13c203ac001887f078a141c09c874314be38b42c1816f0b7e02b41c28233846606bc3fd83048aab14e437e8c1d05aa297c2c189d31ac61c6c2df453f9c5a08b229cc6fd0242161c5de85bf0b6e38b434485f5045914d6134823a8a1323bc71643438066000c43f83c50a0e04e44f78dab167e2cf45a18e1b1ade36241ca8397030a0cf419d803f030612cc52d40eb81d600cc32c83c50a0e04e414989ef0a5a2d0c32b86390ca236240c2806519aa0d0c435866c8687156c3a185fa81d7196414340038cb2000c0758073050d03ae1a189ef078a141c09c84d50a0e19441a189ef000603ac32c874b0c72195c06e85088a1b141c2088961159226e44c689890ee61db433c8efe8a133bcc51682d481db1db411140eb878a04e46cb818501da0c3a001c34313de0f14283813901d6000c26acd9703090b4657c83488007196432880030c72195c3a4806500ea01cc6eb8b81073d000e075834313de194431c86570006004432c887f078a141c09c818b167e2cf45a18c9f1c3635bc6998d891aca385c1ca818500ca01d40398017002a0b4411a823d09461ce426a88c1036e0e7c1b981110d651356462864510ba260c1a489bd15ee1dcc59543438cb20d0c149417f85ae195c16e817e8687142428680eb0cb21354514893113ba21fc1e28507027201cc249819d030a2a0c5438d11039635bc6998d4111ee1d4c5fc853b072a0e5c29a83430a661fc44dc84a51905142628680eb0cb2135451489dd000221fc1e2850702722014408829300e6124c0ce818515062a1c0e58d6f1a66350429d83950a120e5a286c65905191426299881f05d62b845c48b29106e1b644dc893d0401135632c828d0c721964328829300e6195c008887f078a141c09c80eb033a06145428a83150e344464f81cb1ade34cc6a08bf9072a0e5c299853b0a7214244f084d50f6a1432284c6fd0e923b5c3ac877d04c62704336866f11de156c34a81b9083a071c51c44d580e6067409c83c501d606145438d4110fe141c5418d6f072e14cc69981cb150a386c64f86570cb213543ac850a89ab04e4283853b10fe0f141cb83950006098c13089c1137a26fc41b87f10a12135229cc75311ee35040ce887f0a0e279c24985350a71) (ReplayFast.packedGroup 6 0x2920efc88910de000c002819b0032141c0ef80ed13d614b459f874f1a5a1cec42841ef800a04e42838261041e098c4378003033600cc00c81ef01da27ac6d58b3f1686327c6c48185007a0a6c0c180150e9e0ade39d823c853701cc43441ef800a04e42838261041e2704131853b1112220c01980030032077c03f8e49038e070c0e28ce910d22a1c7b886b702ea153c3dd41df8272141c001819b110607bc43781de83df006450b815d0e0d077e1498403196d066e0018892800b000c00c864f0c7200120bfce731af103b638380eb87fa132a002c0030a0e0a341e0800513ba2884075878516863624076415d878203d443386fb06de0dcc034807506760a9c25d82ce81db006409c807701ea1e82075c003000a28844ee828d0782141c09c8287009e2cf45a18d6f1b1203ac3ca83c1003216fc032818503de03741f987d511960b044378fbf070503ae2838003051a0f0400289dd14420a1c467805f142e006409c85870b06003c05a80eb00ca07bc70a40eb8b0e161428383c1009e2d043a98d41167a072c59f8d2d1c36000c00c8139019a03d443381ef1c1e0dbc1b9807300ce0a844e58ed9156a03b40e281c703d207c45b987250ec903362c3858507e6232c0ae8ed8800b03341438003051a0f0400c850702721d340bf89eb08fa03ac59e8b41168635bc69987531b12001403f818501ea066a002c01919b203d402f818500ca01cc03381df0d821bcc14d85bb0ade1f143ee88c9133e0e541cb895b06760cf47348005056e270a14dc05f19b2161c3a7800f11921d0405a8395072e1f1419e8e69000a39b44e141df8f6616fc310874e82ff1d34001828d0dfa1ecc3be8e2d04de08646ae84510c0a0a6c2c28cb702d2100c19540cd850e000c14683c10032141c09c89e502fe077c0f780cd19b107be07a84d483bf1bf4032807f0b7e38a42c285830cda1a3c1f18951090e18120bfc28d13ca0a1c1e0850701d62cfc59e8b431c3634b40e58d8902fe1e546e387b2835733640cdc09d099505fe4f283c10006006428381390eb20984131817f030a336c433870d09b105fe0e381c50bda17ac5b94101920e1dcc4df4005921210fc4a440038cae19641e28507027221fc00183951ade2cf45878d110016279c002810082e31ce418a412380ce33a2002c6590ca218e40f78639078a21fc00589e70a0e04e400183951ade2cf45878d110cb200140328101830a00cc0754005878a21fc00589e70a0e04e400183951ade196459e800501d70a340278286800b0f14283813910fe000c1ca8b091c361944005865902e200143a4885d06dd001600583c50a0e04e443f8003072a05c407586590ca22c3c68880051c92375c75e8ed51d9e3c1c24b822c81d71964328858314be066a069c81110b22312001c651001619640698003103a207c37f80b1073e17042ad86391fa1001632c83430525000e32b80eb0946103c06980050016279c001865910fe0f1428381390202048c59e817e8247141c0e58d6f04c21dcc0d54101878a04e408081231b122d0c0bfc52d0525048e1e2813902fd04060c1803f007a25da075c0d3000a002c4f3865910fe0f14283813901d60e5c6b78bef167a2314418812281d7034c328800b13ce196443f83c50a0e03ac19e8831118a2fec6c186390cae04043c28292820302c4045839e81d7034c00286510016279c001865910fe0f14075803f19562bec1a48657007e291c5aa8cab03060b6452d830d163a216446e88c51da22fcc2a987530ce6252a075c3c501d604020bfc18500660a1a080c3c5027218e432b8101030a36245a18123852636ac1688faa82030374019874b1d7903ae16d82d914b632ac6d88d6d15f611d40bf834881a7001400589e7000621fc1e280eb06720cf4091810101a601fc23f8a5b02ff3fbc42c88f717e62312080c1390a0e21fc00589e70926000c1e288051022162465a87bb1a7a32ac03382e50d6e11dc0808c4f02fe2aac5528d8903960b9a0bfc47703f207fc0d2893b170a1db44df40ed84b603b413140d3824603ac19e8339000a002c4f3887f078a141c09c817f00ce012417481df1a7a034c5fd8a8d1a520b9e0c2825b04c600cc07640d3824605fc1728049078a002c4f3887f0cae019c01d80eb067204e42838493000a194400186590c72231442e83630e92061475e8a83150e37f40e58d410a76034c12d41df83be32d442c88c517f6040654686031a5204040c2417f824603ac19e83390272141c43f800b000a000c1e28cab03be0b9c31c865702fd0b9e5238cab13ce124c4e18cb512120e4c42c876d118a19a45f986d9021d05fe618812301d60cf419c86510016279c32c887f078a04e43da87f102fe0b9c032830f189e312c5468d65030a0d8c462430f8a0e0c3a0bfc85d02fe23146b28c1e85cf077c61889e710fe141c1738d33061f1cfc4dc876d12d90b9e3a48b3d182e013c4a489310d82375c76a87b2824703ac19e8339000a002c4f380030cb221fc1e2850702720e5c5878d6f133234445688bef167a312c0278123118a21741b18859030a019c1468cab0a7630c465a896d056f24144dc412390fe04e41e28507072e2c3c5688b0b0016279c2498003103a20144088b89196a2d646558067038637342bc8a5481d703ac32c865101020ada075c12310fe0f14283813901d6)))) (q (q (ReplayFast.packedGroup 6 0x257c4b586f7033e2c5a17fc507003227b44de8ff31a522bcc17f8eff12be1c644b586f704be067c05e42ff877e2e4440f847f05fe131418f87d300423bd226ac71d0a0e00641df89ed0da61e7c5df8bb3176e180c10f8d330ea6135440f847f129619fc10044d59fe61c743648c1509aa0804596845f1df513560d081a50dee2b2435b44b5849a08b435581510969087e5298d29038a0b6412f8391041a087a267cce91ba1119e40a81828873117c23c847308ce35e45bb8a1c85ff141c1df89ed1722207c23f88c5098a2fec5f78bf30c062bcc699875304020c7c4de894b004219fc3eb8ef4849b00bc2e8861f0ba6185c29e85bb0b1a05a42af855d1d8219b2017c45d09aa093401784cf0ba2174c17f84390a7a18c42c681691cc1133e017824d0c5a161c25acf050c0110e62c38f050b0a174463c87c285ff174c29e8cd4805f093426a845d099e137421c802f05fd106616b831c8453036c11484b508320c0c1d7402f8d5600bc62e44dd849a18c431785830ba2174c336853d0d061632126cef71a4e045c2af85bb0c46186412644d991ca029226acdd71a4e024429e8ef71e0a174c31685830b662902267c1171e0a17dc77b8e3e899b242453244c5838635fa1dcc3b9167e2d045a18e1b11ee35941b58e971189130607b8e7c85d30a9407b82e906bd118610984608977160c314449784261c8c11d44898a0e27b424b825f04c204fc244879f03e607c418e84ef15d5125e2778aca89132ed45df8bb3193e34a4699825f137a07140e18239090f06743ed44779656243c5cc445d814e2f8422e855b104a19b222ec0a70b8110e62ad85f30cda160c31641bf8ab617cc0df405980b2146c108896f185a2cac4708b98828732d46d28b851822050a214c57f0c5909b64038cb4834f069c32081610b4a1934053847719aa3284316862f0b061e420d3c1a70b4a1934136855b146a19b220fc3f10331069e142841f051e28147dd8b3d03960a3c21c85a50c82193423b882b034e10a420f8aa3014e21fc3b384f9140a34cc4df89bd090e117420884a71382097c0a281d4890f1c6429d825f028a111c0ea4477947609b42c2855d0f85117643f876709f2281469989bd137e35bc57e896d185a2e5c595847507220d246d584dd08b911d616e82d9122d1176397887f0ece13e450284051b562d146a7879f0cee08f406e80f70332291c0958958834f10a420f85a50e0621fc3b3828f09f228145188fbb167e2cf469681cb1ade34cc4df89bd1592240c4ae895f050a1cd421c81a710ba110e4c8843f91a635ca21cc20f0911069e57e8349072a0e440a282dd05b2291c77f86b7034e0aa4472846d14c510a620f836510fe1d9c14784f9140a199c2148fbb167a2d140e58d331a9e26fc56486a70d36098c12f879f027e1cd411144298c9a19042d284391475107e14784f9140a352c2d286410c9a107c053870310fe0a3c50288c5085216fc21cc5870b063c1477644298b4a029c326864119aa217408e82d50bfe1a2c3aa8284883f202440a8a3b04da1eec2c2855d10561f0a1f7c839067617321f5c85d099d0f8e4758b8518090e9e23e89548727135c26243639c1e0cf43488d6c8687118c6b64249940e0d0c1248d7286bb0d3c08883828493281c48e8249133e25cc67a43438dea169462e43218642281c260848312a50c6e151831a8683256c4cf431b88e6091c6be831e862b10cc11540cd883e03320aec65702b90c3e64b8325075d0c360b386190636003a174ccc706e50b9e3dd89090d6d0b461a582ab95fa1eea14dc5c70e0d06ae2e381aa83cb02c419a413b825604ec11641ab8e0e06aa0efc7470cd906fe6b1866c83570fac2654175854a152c0ba419b88220b6441a418388e60aac18f415d8c960062002c0030009048e4418d12819b0ac4212835c80eb27ac02740058032192c00240738692017e6558afa800b000c0cd800507820ef40764005800600140cd80330032141c09c863900be01cc03a89dd142e1c1c39d818b167e2d0c64f8d891c2e08f411d8185041e019403b83f3019a232c1cf886f0926048a03ac0030c72017c0d54073944206aa02fc639000600140cd807314421bf402f807502ba02c424c81e51ae21a4c21c81be82bb000c002819b00ea0a5c0764075800a066c0398003144200cc09c815d052623247248b1300e9057620184ca80e700140cd80330006141c09c8073161e35bc6888b3d015e03b4724829280e701cc03a89eb02b901d62838139072a0cec19e8db9072e18e40018005033600cc00c888f01da1d046dd82db05ba3dc43e287bb059e1adc03a81a7030a2a1470d8a4b0bca23420aec507027201cc1ca833b067a0e5c0018005033600cc00c852d167e2cf45a18c9f1c36072c6998d890a7604040c2803f02ba285c2658403030608f42f4873706e60eac00b8db0830733a400a818282bb14b45a18d89030a2cfc6968e1b193e1cec0ae88671eea08f46748015099901ce001800503360064283886f03be01cc4d189ad111e14b459f8d2d0e9e07be39d88671319077e43780030336141c0e58b3d03bd01ce437819b0006141c0398e1b167e077e44780af93d614b2039c0050272141c130820f04c614ec4378003033600640f7840d03be01cc057888e80e7070c0e38ce900662cfc5a18c9f1b1208f40c2873700e6) (q (ReplayFast.packedGroup 6 0xf6a167c4f51042289c03d82cf109a04fc7f7445d90de22c427c852f167a2d045a18d331a8223dc6b289bf137a22dc18e88c50fe220bc176c2ed084729243dd42478642091a1b3c31b003213e429781f3167e2cf45a08b43033a327c70d81cb1a66350447b8d6510d212cc4df89bd03fe0c74462824b0fe220bc42e823b16ae1c2c5d2873c80a70c8402982478c3638b43a181910c01014e016808d004a1b2c36b86e10d8203fc04780510642110412680191042015c029806510de355c1b387c30f8a064414a84f90a5e2cf45a08d3311ee26fc4de831d0fe2382c1be40ff805a023c02883210882023412680250032208402b805300ca1d646ab81bb01fe1b0437086d70d96065c14a8a2706ce06441234367991a283c52f8c92848f1f0c3e2886f00321db445984f9075614bc59e8b41168634cc47b8d65063a0c7c46282a106fa191442e8da506ee1fc4170841d0a0906ee1908a2a81ff00b402b80510eb2355c3e187c5011e0c84220808d049a009400c8821001a01944378449032e064451381bb026e07cc59f8b3d16822d0c0d0819d193e35bc6a088f70ea6359407f81ff063e2314351824f04ae21744268367059e0df411d88b10e1231a20ddc7c30f8a0064410842311621db43b984f90a5e2d046a088f70402091c03d831f034206ea211c3db09ea0a84554852e87a70c7418f82dd084600841e9440580322084437840511621db43b984f90a5e2d045a18d410ea6359410088c510ba21341be878d18d111261908294888300641ea8294849b11e414a40999f9e1dda016c0250032194c14a8f05191609342e98099013611e400c83d5001e00ac01685d10f862f2c782886f0e921d2c4fd853116863594462885d032e0f6c6b48376849b09341f5c29106431654012424d804a0064329824c85ff00644ff89f913da281419088ed1e01093617f8f050c0200943a18a5f0e9238b411685710d5a1ae41f5824c884b3524462424d9e0a18043a587490e86006414a8a2b0f5e093440e8d731af210c448087dd0bfd09367828065049a003c05a85ff0a8e15b43ee8d730dc211f42d78b650c06360c6518bc687d700644fd829485ff3c14775424d805a17fa10fc05100ae08b2106c01913f628040fbc8ed049100be1f3832e804b00bc12680250b0e18943108f050c0206fc2ff41f388f204dc6a1820083d7207c23f8d39118905a65c28c0507562be41e5896112ba382c404834b118a2fc470d8d2d06d6264421288e882a320dc4b74025849a054477b802502d2334c34189d682a3349c73740258cda09341168e2d08ba3e6c3ac802f10de006434b87890d561ad44f685b70b7e05442ae8065015214f478288a9077e02d428381f31082255c06d820d03d62e4436981f7004a097c10f8acf159a2b4416c844915de3504626865b12220c7418b81f9137a051426740259c5a117436987891f3600bc35585b70aba22a428380190b7e02a41df806513da1a5c3ac886f03da009440482dd063a23dc5f98b41118a14bc17f875507d50bfe106871d00320efc24486f6843f141c00c83bf04be2b3c5668ad115de350462681f908720bfa0fbce2d088211720f5c71d0a0e00642df80a9077e14f42db854713da1e7c5da8bbf176634a410f8d3304be26f40fb845f08f211cc23f81eb12aa35e44698a1d0d022dda0fbc71d003227b43cf8bbf15e6180c2df80a9077e019410081f70873202471e41f7976634cc2df80a90a7a00641df8507177e087c05a80650b6e151c26a82fe83e7093411687891f3600bc35585b70aba22a428381511e0a16fc29e80a900ca151c00c8e2d13da1ad434b845d0eb221bc45987e5096a1c7426a81f70872009412f820d01b60cdc0f98b9108fe34fa0f9c02f1152006445987e5077e38b44f6845d1f361d6443781f303f2110622f84791af228743aa828883e7141c5558aa5133234cc1c88ff3137a0b6438c8efe804b1c743c48f9b005e1aac2db855d1152141c2df853d016a006405483bf1c5a27b435a869708ba1d6443781c5038600945618c4b16862ee47f989bd0f3e2e440f989171dfe14bc605895f0e32001c37b8a1d046e35e407b84da804b1c7401786ab0b6e157445485bf0152019400c8e2d0f1227b434b845d1f361d644378aef004a1e7c5df8bb30c0634cc100847f08810096577845d1f361e2401786ab0b6e15744548507003216fc05483bf0a7a01942a38e2d13da1ad434b875910de2e440f98441188e313c64f8d830a5e0a2438e80b5004a224405240258eaa28746bc8483097a03dc0124441838a141c1df8ff3088226f221cc8b30fca141c2df80a9077e01944f6886f159e2b340e58ad115de35045d98c4d0f3e3fcc4de8b91087207e40e28441922e3bfc605896912d62e2423380bc83ef1174017886f049a08b43ac8e2d1f361a5c3c486ab0d6a16dc2a385bf00ca02a429e81511e0a1574454801911661f9425a84d50e3a141c05a83bf13da07dc7f989bd05fe11040e282d9043e2efc3cf865b028a131412f8acf15de0c5c18e84cf8042205477a41f78e3a1e247cd802f0d5616dc2ae88a90a0e16fc29e80b5003202a41df8e2d13da1a5c22e8759189e31346948d831a9e1e7c0fb81ed0a5e097c13181450512084c67444c58e32129c26742ff8e3a141c00c89ed1fe626f417f8bbf0f3e2e4448b8eff1816) (ReplayFast.packedGroup 6 0x55652f86c68283007c0aa814083a7007c0558141013506d61f8811d06421e0c1488a2b003e009465f828b09ea3bdc0aa82bf066a06d464e838306aa0f6a0dac45f00320f0c40e8a010dc2013c5a087531292240c15f8383087a2df44ed41a78ba6026a028c8ef0491007e01280190ca6007a016c1a704f1007e0e980250032014400f8821103a00b43fb87bd036a1d0c3d787ad1af235cc2488900836b289c14a81d3004a0064028801f1042207401687f9036a1bd412687a90c56026c1a8828a859f10dc480428b823a107a126c0250032014400f881d005a1fdc3d98d730c3638b434785fa83a7009400c8051003e207401687f70e92286c37a87b30a1235ca0dac0250032014400f8821005a1fec77b861f030e02ac0c785fd035300dc197401f803e0faa07fc3c3051d007e01688af004a006400f83c30ca60a5200fc01f004a00643298a2680df21746a588c4803f00b445588af0f821f94437802500320c8400f844909ee14b459e8b431ade34cc6b288c510b221744268b8916b2011c0d4804d803213dc2968b431aca231442688590f7629245ab8b4b16821d4c58a8d41167a35bc370847d00f625244a589090cfa16bc042806f05d6291c19d83908097084427e401f823a0c8401688ab115e1f9443780250032007c37086d70d960df414a84f703762cfc59e8b431a5a34cc6b288c50c8a21545ab8cb51712382c5fe8269181626e468c840d122d007e07f811d064200b445588af0fca21bc0128019052a13dc02581bb167e2cf45a08b43193e34b46b78d331a822c546b288c50c8a21545ab8b99196a2e245a58bad16be302c02385af0a8e144c38e8a5f0d2e013400f85590cfa19940d0898b0ef2146c0fd896104ae083c280401f803e310a026c9bf1ebe1b245154047808e160434f86a5137d011e0268047072d012e00c874906fa144c23e804f036a151c5a08b430342067c6a08b150ea635940ff85af1c0a3264462804b0b021f3c5c341bb89ee0a2a07fc11d005a1fec0128065010a0fc41978199057e3bda016c0250032194c51580250032194c016408d872e0e5416e8fa2805b0a541908051005a009400c808d01fe1d240dd86010ba2187c2e987c3116606643e28cbf041a0a4436383b106fa2084042824d0dc215ac2028f2308b906ee07f8749144e0234028886f004a006406e811d0376074c37a8a1b03521ecc41e80271c5a1a3c4cf41d3879e13e42968b431aca2084462884d167e386c2598b410ea623dc59e8d33193e040423d81d30eda0b3c6ea8c69128a16ac44e83e2859f1b5464d86790cfe08f20e9c3cf09f214b45a18d65104223144268b3f1c3612cc5a08753167a34cc64f89bd1b02091c6d28f39185e1b544b68c9b0cf222120ddca27011a006408b80ff0e9200b401281bb11661efc41e80270ada1a3c4cf819503a5091e109870b0475074e3df81171dee04747828e830f5201846ab41bb80a2047427c8019079e14b45a18d6516821d4c6a08b3f193e3c1401d80dd10de00944548ca10f8a0a440d4881d0dc211f4462807b1296252442689051b4a32d46018cab041e039411a819f190d06a650d837e81ff289c0468051005a21bc012801901fe0374782811d00760f3c42e818b167e2d0c5a28c9f1c3635941b988c5054220842d4859f03520bc401741a9900e204c42e837306de3ddc4d88cb519560084157823d06c609a43b981d312261aa207fc08d09f20144016886f004a006407f81bb10420f540c58b3d16822d0c6b78b151aca23143228855041a06a459f420d82c20f840cc41a9993e009400c882110de22cc3df85d112ae17fc38e874314be151c2b68e2d0d2e00440d4812b028a04fc11689fd052215c436b80850b5d06a61cb839505ba296c6d280bb035106ee0168019197e0fc4459819910823d1c77b40ff811a13e4028802d10de009400c83cf10ba062c59f8b3d1686386c6968d6f1a663594462881d102620844038cbf0a1a22cc7bb882b0f7e17443488cb50c0217fc38e874314be15b44c689910d2e00447058cab11ca05146b682e5072d0236028802d10de009400c8f0111621f141e18291144e02340298b3f16822d0c64f8e1b1a5a350447b8d6501fe06ec0cc86611ded06ee3c18025003206ec462885d10920fc4042824d07a60c7410082dd0dae1b2c6d28cb5075609a444841bb8032207441086f5141e0fc43d9885d0e3a297c4c8891d087d03fe513829110de006406e811d10ba3ddc4628e0f103a16b42d486f5141e150c22f8bc6811b289c14888b109ea00641e18783114a3c04028802d10de00943a48a0b0f663bbc360881d009e11f459e8b41168635bc6a087531aca01ec4a58949118a234c4cf8973011a03fc085811d062a06ec11683010bf506ee2fa87e281ff00641e187c510de180428985d30c2e1a142b5866d001e1ac401d806305ae0e441cb8831017e34246558be3196a21b4485844b070d023677b81870cc1014e27a83c31a0d014600c82ff052a27bc0468f00805b0064016805100ae0c840dd805301fe1e0c4f7829481ff355c3e18295011b00644f7820c80a703fc016808f00a20c84220808d049a009400c882100ae00ec006806510de014c1238d570f861f14224845d09ea14bc59e8b41168635bc6a088f71aca23140c88065004a00644108441063e0a8443782cf032e))) (q (q (ReplayFast.packedGroup 6 0xe5c42a82dd14b630e465a820f01761a5c29a415b90ea212446241558882009a08bc2950e92042c0128019004e208400f83d5052211e4042811702aa0df44ab86010a261b842e983010c6239647168da109f2159c133804e82ab00644ee89ef14021e0c2a041178522042c0138025010a1d241be89570c02144c3708619004e11ec00c802514020f54410801f02be3bdc0b0856b04ce3cfa085c0250032009c410801f01ba045c782811d1dee0f2c14a81910522065423c808500c6042c50086e1026e0c6c0f98b3f168206840ce8e1b1a8223dc58a875309662f5464d857111d62d4c2d7410b8032007c01380251042037408e81171dee0a541488195010a018c3a4847914560f2c782803b02161bd450d8c930f6627bc27c87591c5a04dc33788ef167e2cf45a08e1b039634cc47b84b3063e0c7415182a505ae21a40aa887f1fe60b7409f8367137a1a6c77a41558916318c086406388f20f2c4fd885d026e2cfc5a08b431c3623dc6b2836f063a231419b82d707120432026c6a304c1009e01384488073057c27a8160804f007c0128019064228ac1488a27036a27bc27c802708be00e40958ef702c2056c0c380ab031e0d8c43f83c303ba14bc59f8b3d168234b40e58d6f0ea614ec1cb839505ae013430c81a90bfd013602687c30ba229c43d18628809b0b5c22f804d0352144a026c01913de1c7452f87490f5a1e8c35f900112422074025c6e11efd00e60138321144e0a4400f804b007218b431885d10ba638b43d1809b05161b1c0cc81171e0a01343e182f91d05013618a832f0fc60bd44798431093900e602580270642289c148804d032a065c1948063049a00942cb866b0efa05040078039085e06f2031c04d00960c842c78154809b012c190804d0b26163c7828a5f0332069c2fe404d8096007c1908027144e0a4402687c300c6074c317828b0332045c78285f700c2164419783150cd9018e3d186150bf5013600f80250f7e1744317877d0f46165c2fe800900ae0184741811c8097009c190804d0096018a026c547004e117c1908a2b036a13e400c89ef144e0a4400f8025001a174c08581410c5a38b43be87a90f4e15c434785970fca1ff46b9881d0dc201340cc806504d9013600c881d13de0ec41f883e710fe0132031c01f052228ac04d83010c5a18c42fa8e2d0efa06642b48325001e018c22781e080970c8400f80250f7e1f042e8862f0c5a38b43be85690b2e015c030828b1d0606546224027803206d44f78321145613e4163834105160f3c513852d1682350459e8d33167e386c01387bf0522007c01281b9197e06641bf887f103a05fc0a0862f0c62170c180835510ba012c41d8f770d2216b42d483428373289c148801f022e3c140ca8333066a01843ef87e1058a18b431881b90bee38b43d3869486ff00640da89ef064228ac27c82c706820a2c1e780270f7e007c65f819910fe01bc1aa8c450ace174c71683010c610d061638321145606d427c801913de0a4400f802500ca064404d808f03a6174c716877d0f461ea43d3862d0bfa15c42cb85470d1e1ff46b883a7103a1b84136c5af1b262d92013c2c7064228ac0da84f9003227bc012828b079e14b459e8d3304da0dfc1a08cbf10fe009c40e817e86ff007c0a0862f0c62387c007417f8eb21ea43d3817e86830a2c1488a2b003e3c140ca83eb06661f0c03085d10c59009e1368019036a27bc1908a2b09f20b1c14583cf0a5a2cf46998291003e0094037874906fe3c140ca83eb0f861744013862f0ada1d643d4868f068226f21f5c593066a0be4318806302f21df420a81e086ff1d24622851312ae174c2b683010d1e18c43d4897a84db00640da89ef064228ac27c82c705160f3c2968b431aca2cf46b780250022045c65f819910fe0dfc13682d7066109b600c83cf072e0e440a2813f067a32ac136806f118a1d2442c8957196a1f943e1426d902609b21bfc1b5003221fc4f78321145613e41e78a270a5a2d046a08b3f1c360a4401282a1006e0d5442e806f00963ddc1b58813100e16b42d4833d1b4a0d0e5e3846f06850d563a486c6858f0c8451581b509f200644f7812b1dee0584055818f10fe0f0c19a82bf1b562cf46b78e12836b0c8400f878303a60b1c77b8187031e0d540da86290ba230043c181d3003e1f0c19a80370a26297c3a487af175506d616381871dee186432e8355058e063c0c381611dee0c843c181d3036a28ac00f801907d61d241bf8d1f00a50fae2fe803706690d561908a2b058e058427a818f030e056c77b878303a606d400c83cf0522007c22f8527167e34b41b1837f03ba0d521dbc801065d0d563c1860112ae18643e18c39124a1afc3d88db706a9077622781dc86ff1e0c00c871d14be1d243d789fb10ba2eac4c687c312b617440c6862886c71ef47dc42c786421e0c0a08a2703a606d4148801f1cb218bc2e88301058e045c78281950bee164c03085910f8619b41998315065d0d565058b7d1ac10c5621687df03721a5437a82ff97d61272163c3210f06050400f862f0ba239641808a2703a60a44012819905fe003c18a8355058e1f0c2c78c3886ab0edc2cb86b90d8e1d243d784b6862b1e0c0a0800f0332007c31785d11cb20c041948039085e06f43358c3885ff0c843c181d30332050400f862f0ba23964180824d8b22) (ReplayFast.packedGroup 6 0x8b42f984898bea0b52241c1d90d7d11ce29e88be88db17d42db402980521a52234c8090aa911860a0846088cf1a24679875088c31b7c51183670e010a4e225831f05260c7222cc25f05290fee07d80e9195509fe1fd827e87eb11643ff830485370fd413fc29504fe050414d445d901220543dd445583a202a2227c4fb1965112e2398e8885370a6c2654293854e399a147c293051d11260a0859a888311041a540c7818e0d22186c81f12da30b44e58b991656236c2a8830c84bf05042e3414f84be098c107814e888b0d24220cafd186510fe34485bc887b0cf443a83948867084411a442f826604b4655429386ce0a4a214ce710c010446110800f02d610a2065c11101960482216c8d71321109e4318e2281c7038c14144219a12299a20fce6706391036437887f1b891016433885d0031017e02f834a87d7207c78f41d7910a08ec11e82130a7d00f60fe8201007a075a1e5c33909d20e521d9c8ed1ae10e9e16e880d0639031623683c70a620314576439b87da32dc450876311450e261b38276813b132c04e83f283cb12640f2416993c205a21bfcb750cbd0df65bc865e83a3007c0e843678cb2224a0d6c735035902564ef8094845300341144001800211a21adc03306b50d8e4f98986839f277c0e7435793be205a0abc3b502ad0d561d98fee811b0ecc046406f93f601ba14fc3b3053d0d0e4ef8f7e861b0f2c768417580b60c3203ec07d02e90d0608889ae865300246644325941e2682190cda9003101c60a28070863721fc464431581ea222a17ec3cb0965027604e8cb085f3278447a42c793c21912162c76f0ae5006e281801a84eb0eec1cd4271903e132a136c76304e109ae4f18e2e84cf22c47154245848a006202ec05d04e509364fa85de8463050426540ed8b8e03b2071c14101c5007e0ae801e828319640a0421d869e325a0f0c4330705077616b818f90fe063a0e9c3070705007e2d286490c7a007a0e8c633003106e60438a20835325bc0d3cda5185d00b6148802d028319040a0402d852209e41fc802d032b021c26540db89ea052c13140b9847a08e405c8224805b0fc40168f731736126401680da81ff0fc410e40db87e2006431a821c805b2e6c1f8802d09321082016c28f01fe00b406d849917360fc419982d7052209e40cc84f5140a04ac2e48ef681ff12645cd83f11ec100b624c8b9b07e23d841f88b9b0932036c148802d1cea22e40078109069e03fc4e68c97199e0b041c140ff857a069a06dc49907e203fc0ca849917360fc419980ff051e0fc46408a7305e2069c15f82c1057a22e400787c308360d5c25784ab01b620fc64b41a789322e6c1f88334832b042408a8e77001d063e437887d1cf204320aace0f198e221202ccf011ac23294675897112e6147c3e1866d08aa01620a0c64d0049045e036814503860b6c527410b833e08f2012c019004a194c00f40598b1e1afa013c8f10491007e5138291031e007c02c8117052a00644fd810b02aa0094013882108f2021409b8b411a8223dc3a981b5032a1d0c52f8e2d028218bc31885c30ba217cc2c886b90b1e003c3e180110f8a28ac0d384b7141e1b8413a41a788f227ec09b8b4111ee0c7c150831d1686359459f8d2d0c8a13e432a8669170a2b7c0d48cb500de0b7415d83e1083a0dda0cac025052a009c23c80850032045c4fd8155026e2d046a081b5104223dc18e831f1686359459e81cb167e327c0c78a2b034e13e432281951c2e14ec00e80b7008a27f20cac155022e006414a89fb004e04dc5a18d65004a20840d38645145611e40428b411a8206d43a988f7167a34cc59f8d2d031e0164085804b032906d636b81a10401065600c89fb004a009c410864509f2021423c831d003e2e140ca8759035226fc22287f11dfd06a623c831d05ae0c7c4fd887f10ee32d442a8183054e1f5c1f089891c0604345bb834d0876148a0cac01f028218bc0ca8630834f007c02c810b0f0639640a0862f032b1744135418f94560a5408b801913f605540138025052205fe23c8085026e1b2c0e38d4480b3045c14a801913f6042c0aa8025004e2084095815f1dee058401c805300222cfc59e8b43193e386c69681cb1ade35940ad817f10fe21ec02c866700e20134108820f031e291c61987bb12de21544c6404d809a0bf20c7c211041e08c45238cab0f762154259818e80e301c416d81d10aea29620c7cc3115f625bc0cd898911c62c7202cc01902c2009c012882102aa042c08b829513f604ac0af8ef70072014c59f8c9f167a35bc5a18d6502fe21fc0e5801100b21ca439c809904c6098410780a50521016600c8161004e009441081550216045c14a89fb0256057c77b803900a62cfc64f8b3d1ade2d0c6b2817f10f621fc0ad8b4111ee35046968011031e083c02c885d10aa3c3c4d58071195501661078213042226444c6846100b21b5c23c8796831f058400c8027004a20840aa810b022e0a544fd812b02be3bdc01c8053167e327c59e8d6f168635940bf887f039634b4130851b031e26444c6867f0e2202620c7c29502be006408b816100a62cfc64f823b13f6055401c851b167a072c0958261004e0094410810b1dee35bc5a18d6502fe21fc0ad8d2d0022217442a8f0f14f22e84081877701761c441c78b211316109c733417f8032056c00888c5072a)) (q (ReplayFast.packedGroup 6 0x18e413087950b0604b4716818b00ca2d0c6c48185025604cc315804511f1098652f877f00320f643a4801f0c721e542c1812d116201945eb86310c5204ac4e982f7030904b62c18dd70b7a02562ae88a880cf00cc11d820f1c2e08f4442828f008a06840cf813300ce0eac5c28af91862301458e843b1ab20f442028185150a386c696836f012a0d2c41b89f30f6e36d44c74095880a0dbc4c6834b20020542022c23b047a385c7b74001806600144f0847f149a10144248261063e00045428aa7167e3064623819b1b8204b402283df07060cdc6ac843b05522b1461f8eb5012a2f1c4bf8b1f126e1db44db42a984160d6a000c849080a00cc1eb8c9f0caa22141d58b8515f22b6c6d2834700020b840648db105522c72130caeb15de327c32a8c1f110a0eac6ea836305c2369212dc47f07ae279c1b688c5058e098418e88f71682096a130c47f080a09846278c41184629341418dc1167e2d0404a8c9f11ee25fc46c820b063e0aec56a8b57120a0b844dc84ed1b310db65fd82619b06096e6e082828443297c3738df083db21c443b8da483d307a44e984891d7d07a662e8025003219ac31686290f123e6c001816b04420db400741d3923624742cb418387c2026c1a78c850646043200ac4f50ea62c541df8421148e2d846558add002a199c29d821304c2096c3ac875d0ed61c4438481c10a4e2cfc5a18c9f1b1208e411d819b033e07a40f6802508720c7c07e85350b020aec50587cb0fae16bc64d80590752160c67e401589ea1d4c6a083bf08420054130825b0eb2071c0528ce90a4e2cfc5a18c9f1b1208e40cd871d0e721cbc39b86790ce2009464d8775140e32243d9401589ea0efc2108cab0a4e2cf45a18d6f1b1235940cd80151e1e0e5c2d0839514b60cdc41888c5003e277450289fb140227bc02c803f0c6e1d2408e8caf04921bc40cb81d2802b0efc27a8527168636240cd8b3d1ade2cfc70d8211084232ac57d818308620b6418483ad033e005452e885906e60ee446988e311ba03f44f7824888630c64153883488430b6c036831c833701fc019818483070c740c182d91ad9005623c84f5077e149c5a08211041e01b46558a4715f6066c41a83ad061229744738669014a0054131438f84c2096c0e38776871b282c4b883a9194a115c49786fc82f7050414a817b0ca221fc440878310de007c167ced714be274c25d417b82f60a3c440887f04aa050414a807f077e00cc09c8185150e23dc6a08a8303962a1464f887b10ea27cc23f881f149a090418e831f071a0b6c70b809918560ab20bdc88110fe05ec0a08783059e1d243d982e5803e1e52167c1410ca20a5212ac141050505ee43f844880b3050400f86fc807f0a543c18a070f6628ac67d8745123a35cc6bc843111da016200ac01f0d321a8c12a846f0422083c3b8876104a61dcc35087590d2e0e3c16b853f16823504172801508be11e423e80a90dfa283c26a87b31ae205ec19887dd059e33ea00ac1ff03fa005401f83ac85cb0b6423182e503fe07f400a8421011114fe6838cfb1416324c37e8a01009d0e3e23780250cc61a5c2a185411ada1adc1c78af9180e35bc59e8d070a7d150e2318a65167a149a237c19f08de07f46a185268a83009433386630d2e35b435b8af91866301c0a885350a7f33ec29f8a0b0dfa324a29fca0108fa013c59f8b3d1682386c6b78753106a251c07e8cad11d514d639d89fb1a0e216c4304533880a03f439d8c9f1c3634b411e823b06e607bc4c887190cfe08bc6868de48a2f21fc1f38a5087fb0ff47ac407d81f601f2286c0f701890ede4de87ed137506de01181b68013002415f83b71db1142e05483e709aa33cc0cc855d1e0a0bc4741450994321b92282ca190db50246048850382821cb2280c2f1012e0cca27ec88107290bbe4e682ee89f7181c59d82f106f20e92279c0a917920a2a277cde7188113a643c88731b4902461b380908823104427984dd92da26e224dc4d70935136e1c9880308a20eca262cf01140e3b0a25ac5bf032717042c284dd119505e61ee816b05e20ccc1978c9d05820d34454810c81231b0436e809102f21b743608193028212ce077809c895f325c08686311002114a0c9c607032511861ea83c30989064e1f880a9197e16fc0cc85850a2e3bda0bcc14102f10246048837a82f31b0436f86dd08c212bc25a819309661b0436f86dd08c212bc25a80230326161c00780cf0b0a03bc26d85c106ce0ffc089829900ba13740b18c7b02f23b6226ec74111461f8476c44db8dba136a0c9c5bf0326136e07783670151064e26583670325135605485c0899f118c7e044c5815232fa259c4910d821b7c36e83c90e6211842628d71096635ca262c40511a626443048d3718822afc45144b38dbe1b742c28583096512d624884610dba1b7c3608367028212d450c84c50793160c2c2860918a60ecc1e48802898b008c2df85b70152131447788ed0add131650c84c4896b0d9c36e86df02821e6c23086c1080a12d405483c701de04dc59f8d2d1322234c262cd7112ca35ca25ec0fb1e9512d6230840506ce1b7436f814100463bdc3cd86c10b7e06642c1858507620ffc0778137167e34b44c888d31ae235cc259c4510c0a1822257c9f1140a1822248c1410031002e01280191e02002c454448b8b6e0db45de87511f36) (ReplayFast.packedGroup 6 0x25744df8b431aca2d0447b8d41167e34b423c83e104b60c1c032853d016a2f1c34d80b3118a1f9c40a84691c1609a40e440b380322304059835c860f0f8408e825b1ef10c0e12d84910dfa13ca180c63904b6124437e83010e92286c1c24301844200641ec802913de13e4202852d167e2d0c70d8d2d1b120c0418180dd06e60bf415182a5060e37f40268809062606142178c05196a257417c89890e7223a2026c40507b213e44f7852d167e386c1b982a505fa2d0c6b28d89167a072c64f806f058e21dc3dd8cb5085e06140348a47041e03940268268860f096c2c3816b112e027e04f88a8860700641ec802913de096c248802b05a90c06014825b09220c0404a82970161025612d84911c52025412d8dd68603096c37e806b0e9637f417bc25b1d79088631c825b092214e426441119792142a050c25b01420442014c491145618e4014416d8f0e283c3d9402984b605b424886fd1b4200a4454855d0442122c30b8f0c8053096c37e862f0c62174466a85d30b0616142c3830114be19b43e1800f11e600a2172cf0d115109264b0821109fe3ad42548ac5189e385c11a810119d107860a38caa8157047451383f10492047451383f1013602ac1a78c8503c20c8c27084ab074909261458fb7117107de1d58d6d034210ca013c05103ee09240138a07139a333c33689930d190b3641b844085933d9c21686688577030c55c42ab890a123c20d429d90ea21ec3dd427185560d2212dc01f003105f600c83d505223d7427c8249004e27340be40bf99563dc407b8372816f02fc05b836e84531a6c4df418d93823f8c22741838a2209240becce112e6146206fc0df047905a63c188b1064a1eca09dc2d91b3904b60968a5f092a28a437485f902ba16742db412d892a28a452f86e90e861d24000813b1ae102062028372806f00043a580330032020440f8036810300040b4874b0066000401bc0810c7200da040c28f14be019404087950c7204b201bc2a10e861d24716803702d604ac0b3800f030a0afc54284051ed505a63a5828f05421d0c03f847f063e2bc46888639033638b4095803782ba297c6b185f3044100ae3a48743000204ec52f86970e961c7400c8169004a0a4401584f90eea062c0d7887d167e2cf45a08d2d1a660b943d789bd12c20be448182a1006e21544bf8d7308fa0a046c089090342369452e8d6c827710dc3ef8900806f054c221402b8e92297c000816905220a8400c877f0f5e1eb40be8037005604ec3f0801f0d9d04ee3d687af14be1d2438e8019199e04ec5d584e70f86341c59f8e1b1a5a0dac4c6833712b6211c0c685f3003e16f2015c7ad0f5e297c0cb802b0032007c054417d880a00de1f08037033200ac1608ccf030500ae09b8a89005500de01288b9059a0b2401b8ccf139a17fc6e2884318ed00ae15080650056047c1838271123a35ca0b4c74b14be1d0c14b86eb0032007c31c812d0b0638b447c81670c55054e4fd847d1b822cfc5a18d2d1aca26447c68f7511aa0eac0e781ed02a5019e212813680030004033828282a7201446240678e961d241a8800104fa019c52f863902a60f741ae815d0f2a359c096415380ce00040ae807f02da1d0c71a8a5f0d2e1d243a5871d0032358c2c189d30c62099c40f886f11521f1412d40679456000600082950002019c012874b0e92297c38e801913f605f40b4829d080a054c3d78291026e2cfc696898d13220744114895b11a61e5417b8197031a16f2114c0250e9210140e887af0aba333c2f98a5f00321d244fd871d05222eac09b813b0f862cfc1cc8d2d1cba211a0a9c749000205f438e8a5f0e96019c0b4829d080a00644fd8025052204dc59f8d2d131a26444ad88d303a20aec0a987af060617cc2ae8ccf175608a41ac87c2860700343bf85ff01b20bdc0868bab08ae0c0a17bc7e3199d0aee3ca802514be14f415485bd0bfe1ebc0c688a70bb90a7601283e1190a0e0c14e85dd0bfe0744154c53d0abe22e40cc4169803227ec0128697031613e43ba887d035e2cfc59e8b411686240c6968d330ea6359417c89bd12be05a41f08c8506ee0a441c1843508560a74154885512fe0aec6ea86d919350aee3748954855300644fd8991118a007c49a847282d321f44fd84f90eea062c59e8d33137a257c4b08b3f1a5a0be40e58c9f035e101403780e51322207c22e8809102a05a46d2867f11ca35b411e844701ee098c0a38a4682fb0004012845502f906be4fd818b09f21dd443e8b1b167905f600083e7052200643a489fb00ce00943a5871d033204ac45c80111f6a101401783a3074204ec0c584f90eea2cfc59e8c9f1a5a072c07289911f1a098c26c886882771ebc00c874913f6297c38e868d064a256c23e84ef1319019e3a4874b00320ec414a83d5079e0ddc1ae83830136367c1ce819880031d2452f86970e861c7400c8067193e2b1459f8c3f055200041e88d59087606bc0be88c316e500063a5874900ce2b0c6c48c9f167e0aa41478d65158223dc0198a5f0d2e1d0c38e801902ba1e5431c8583025a019415d8e2d030a2784095813b0c6218ac4e785c310de22a46b3847f103e23143e2800106390aee147815d0b0614442cd877f116227645eb812b03350aa63a580330e9200641ec818b04c1019e3a580330e92297c34b87430e3a006403383d9003e))))) (q (q (q (ReplayFast.packedGroup 6 0x941eb881f09221d2c12d8097081602cc45887950f660a1c505807f1e422d0447b831d05ae085c0b5817518fe144a059c01900a2009404b840b028e002c23d8a0107ae207c248874b04b613e430087850ba22d043ca88f7050e01fc0be831d11521f0c16b82150b0a05ac64587988117124412d808b0b7d025e248874b04b618042e980b30f2a16fc0be851311523ba4318405184b601440b7811b1bfa025c31c825b092238b42c387950ab616f204fc491004a00143c14051828e096c0b7811b1bfa025c31c858700a22f5c002809e80a3096c04b858702d601441164183892218e4513417d84b631e20b7c491144e1d2c31c816d89220bda0b4c25b09221e520a3c49104ed028e12d80a28223012431740f785e20bcc2cc40d7897201ac76c40c784b63f1445440bf9c06325c17d84be8167174c2e8825b08b5027e5ef8f0080a3096c719404984b6009430085ff0ab6157c2ae88a9000a02ca013c25b0ba2174c6b3858c8017009c24882950c72009c248828304b61bf40248a110f061ecc1678a5f0016160c75240278092096c24886fd141e009c02880d6804f027c2488a27018e009c51584f5004a052c00c8881078627ec029840500de1e7459f8b3d067a0cec19c8e1b1ade03dc13a8149017e11a2063c0490922283c12d809f023a031c3a4863a818f009c04f84910092283c51584f5004a052c12d8291144e1bf400c8881078627ec0298b3f167a2d043ce8c9f039635bc6a088f7072e03dc23c814902223e044e080c7178e01e41888db10029044600c89fb004a1d643b587710f661c7402280bb094233a4009851b049e07e2063c0190092027c2488a271456009c0298b3d0396096c14880250a9a036c10981c703e2031c3bf866d0cde2ca45ce86e2818f124404f804904b60a445078a2b004e00645138053167a072c01280db038e07040a589c109ea3e044408d6f078603dc0a48b4111ee138c59f8c9f13f61e7437e87b30e3a297c0228c8d094215c400e8613023e20e40638afd08b903de04f84910092283c12d80a9132e32ba06bc7491e29027e31c80190282027c12d80490dfa283c3c187b314be1d2c2c18c8d052e080c5ae409f84b601243c784910dfa05b452f891d13a6160c35f82650f150126248809f00920a5202dc0a919f1012602d871d004e006443f83c309ee027c01280d702961dd42488a5f0e961d2434b81af03162cfc59e8c9f1a5a072c6b782f901b63e044e084fd072e111c02487f1122e302c6098af5000e2a841a4835f03a9035e04f80bd892228aa04fc639004e001402d8491013e297a059cf9b0ea206fa04fc25b0dda160c245405b813e124414a809f004a02cc3ba80270296141c00c887f078627bc07b805b01ae3d7459e81cb1ade34cc2a680db089e052427e8397087a3fcc6d680c30e32071c16e8475017a302c5c98ab3000e2e244b6822310aa143206bc05b01ee02cc248809f004a009c12d80a919f215c4513801913de0f0c3ba814b0a0e21fc6d58b3d039635bc2718d3301b614ec27e83970c263fcc0e281c307de1fc47ff405b816603dc00c89ef004e0f0c04f80250eea052c283887f00b63d7459e81cb1ade34cc2a680db09fa0e5c7f98dad0946030c0e38475106e302c57a834880b7027c08e825b09221bf4054828b19f2016c06b40f78922027c14840b3892228ac04fc0270032001404f8254814718bc5c0822c813f18e412d84910dfa009c27b800500320f1443f827d1b421ecc13b8a1b1a0e2cfc5a18e1b1b12027c03f80b301e226c403784051c8e11a41b98f77026a3d4204fc027000a124412d86fd04ee00641e284f71b421ecc50d8d07167e386c04f848b0b0a02cc20382f701e210141b982a11db2028c2d9816e8167096c119409f84b6025c521402980d60482013c491004e00a40c189970922009c12d802914521bf42888169013e0a341478ed70efe3c5c33680b301ee0444096cf070d0e32ba088c491004e096c0148a290c7503de288849507ca0dd46ff8ccf058502ce2488027145200a412d8f170a260484014849104b6009c76b877f0cda28a437e8caf00ae334a014c029013f009c04ac491052900a6248825b0c7200a452f8583013e07a2014c2210052009c14780b309220a347838687012902ce12d863905a900a624880271452096c37e849507ca04b46bc85b505963b5a013c25b09221bf407b8027005216e452f40298166124407b825b004e06445078cae804f00640a383cf0166009c4fd8491141e096c0888028828f02cc013849101ee00644fd825b141e00a408e830307aa0446015863a81ef006424880b3005203dc0198261141e339207bc019092202cc507874b19c902ce00c89ef005213e418080250eea21f424880b301ee04440be8b3d1a6626fc481825b144e286c14886fd1af235cc0f388f1045503de248874904b604741f0830318f21bc428984d705520b4c1ae40b383920c040598111080a00641e7802510fa00a43ba89ef09f2096c0c5806f167e2cf470d8d2d0396138c6998f8d137a25744b0846908ba2db457e8f810696051c1b7836b0ae2182c07b82a310d228ea0a3cafd0b9a0d2c309836f028e2fda0e4c3010922289a088c25b09221bf4054811081670c0412d84910dfa00a40168303144e00644f784f9004a21f43ba83d51eba2cf469989bd12c2) (q (ReplayFast.packedGroup 6 0x2b0462480a0817f0004147800b004e11fc00c881f0ea61fd417083628177006400589f300020a3c012802700fe11fc1eb881f0006066c7258a87130a0492059c241174e3812051c2130eda385c394895f158d025e00c8025004e0f5c0008491001600dc289406380c600a6014825b02421a246c640638052096c2488341009200041ef8019004a009c1eb800b006e3bcc2898c8b0a6e157477480be8093000424882828053124412d8180804f096c248879504b61244013802914be1df42c18d6317ae018c0248ea51e01018e12d85f9087d00a6013825b092200a475c8e2c809b21dc4624029804a000c01480f100320f44013800104b6124400587b3050614dc4ee85450b3624c400284050c02015c02680651ace1a2405a80cf0c5e18ac1d2886f115215c416b87c5014623144028063016602ec55e8ac3158a34cc5818c3f06de0dcc7ba82af012e3754168896105bd02ee000828f0006067401280f100160d7c11a873904a2094c1258281189e180c0fc894103f502ce000828f000606740058019100a0094078840500ae00141e881851c962a145418739193e386c6968d33046a0dbc1b98211055e0b4404bc95d131224d416f40638016006401283d1080a028c4628805000603c4031842f15ba32d44ae809715862b145818c3f06e6262446c82b8812f00942178add000603c4202805700320f4400580b305720dcc5818c3d1eea025a059c00300020a3c00588d9033e262411a823d186a0944129873919d9018e001802500020a3c078840500ae00641e8800b030a2a145438d891a5a3dd40528a551b62018c1d540a380060094000828f01e2101402b801907a2002c5f88bfb17de359464f8d2d151a34cc7ba8185012e0674050c23504a2094c1404097804a04cc0018001051e002c1ad80a500c71b343b9890716fd0136012800109220a0c3d9859b004e0014026405f8422083c02f40579c2e32e47c6404d8922096c78688a91bad00a6014816c800300940018057009a018c78380970d0e1244000809704b638b42ad877d14be23e42e985fa812f1244000825b1c5a156c7fd4063809a0004248825b1c5a1e54090858719a5013612d8491183a0006248825b0f2a015c0018025000200cc00c83d90016096c248804d14be1d242c18627052e16fc5a1806511f236240c2812b0c550136026800b0032015c40f8001004a0f640018a0104b612443d982971416189c5a18d6500c6025c20288c510de028c2e988f91bad025e12d80ca80c700040018025009a12443d98a0b006600641ec800b00ae189c59f8c9f1c2e2d0c6b28d891a5a386c14b881f1402018c205840506de0dcc4628337054a21bc04b813910f6391c0348464812f096c050858702ea12ba031c25b0852022a026c00b0032015c40f8003004a000401983d91402096c248800500c6297c3a4802b0b06013409085f7043e16fa031c001004a0014001825b09220a5c03180b30ba617d447c80970b7902ce12d82e50147096c248862f0d12375a031c25b0c0205f42e888a90f86161405040578922096c3ca825b0922009c02b877d1c5a297c75c405780ae009c12d849100c6297c2fc8583087e358a031c057004a000c014800104b612443d982970162018c1a88a0a80c70004012849104b600140638dd68053096c014405780020094001825b092205b452f8583052e0e7a000c49104b61e5412d84910002015c52f85f70b061e2c34485be80af018c012849104fa01fc12d8da1001611ec00c800101ba0f640018a0100ae3c1c2988687168616fc6c48e470256028c04bc6171bad015e2488da104b6022c090805708da087a031c00104b61244013806314be17e42c1843f0f15018e12d84911b42009c0008467014500062488da1003200941ec80030016096c04b881f08f6018c52f87490b0616fc3138065167e2d0470d88f7063e0a840008409087229dc05980bb1f42037c07080f1080a2342070c49107b6000206fc5d1114a18a205dc49104f902ce0058019012e207c001802507b2124403187490c4e2d0c6b28a0108f6096c52f85830b7e01945a088f7063e0a84000815b14ee10e459f8d2d193e1a5c38e8b7304fa1f4c202820b07a6037c4d540638016006404b881f0922368401283d90006280413e87b300fe02cc5058137168636246b280bb01e2102c2028e47118a04ac43780628177002c00c8097103e00941ec847b092209f403f8a01016604dc5a088f7063e0a840458f271f42099c204895707b502ce04b8025092209f403f825b1b421ecc00c83d90006002c5008a2d02fa02cc078813716863624723812b022217443e185850b7e18c43fb8eed0906322a059c17d0922368412d808b1e4e3bb44ab8c8b1ca61f0c0ec8eba812f124412d802702da297c3c581650ea2359c6794003848612445138639000612443a5825b181e38b2001c1830005014600c83d50016280440f84f910fa10943c2400389220a34028802509221d2c0b4828700fe09dc3d9801907ae002c40f8a0108f6025c0018f3f0272282c5a08b4311ee36246b2831f030a056c00e80b301c20d52059c4910e9605a4012809704ee04e400c805107ae0a1c03f800b14023cfc5a18d89030a207c23d8b4111ee0c7c00e8421167a35bc27a808b020a3e8405d839510de3c9c7468630812f002c028847b0032) (ReplayFast.packedGroup 6 0x2804000888109ee11ec001852916863594462885502b62d043a98b3d1a66072c013849114560a44136814b0a760a0436c83428027004427b80190786002c50080011102000c009801d00a214a459e8b43039635bc6998d6501a600a43ba814b0a76113c6d68d81087a069c4b640518922004c3a4801d04b6009c054801109ee00641e1800b140200044408003023a0a2c05e860102560a443ba85c301aa14bc2498177167e2cf401d81cb1ade138c69980db13823e0429d84fd072e184c7f98dad1b02071466e8ce9106e270c68e8a8b11be0142009c01100320f0c0058a0109ee000c013801d0a522d046a08b3d1a6635bc0e58b3f193e0004440849114560a44136814b00aa06bc06d853b02022b247c08dad1b020e5c1f8890903862c7c674895d1386004c66e8e1900a30ad4531401d804e1244005847d052100462488027052a096c0088491003a282c013805103221d246574051892200743a4825b0022282c31d40338922282c3a4825b0f2a3c5c2e0402b823a18ea00ec00b003228040138001000600a400e881f07aa189c59f8b3d1686327c70d8d2d0396359403084051eea2314308860d10e600ac06e8f0505fa0dcc1b7803b09d20a94044805f152a379411a402b803200741ea802900162804013825b092200ac0288019003a0f5400180290016189c5a18d651402207c0308405118a21bc000860d0c222d0447b8b3d03962cfc70d847b004e004401984c100c602241b58319066e0b5c1d740898002000c00c82a3054e21a4274832c80c300a400c801d07aa002c3138b4111ee11ec50080270022096c248811d00561bc463c88b9199e0182031c4e7139a10744344061804e0f8408e800b0032207c12d819900ca14f418e834f1f0d007600580191402009c008800104b6124405483e7003a0f3c2028063115a333c2ae85c10d9e16ec37f859900c211f40ac832f0a620664150867b167d018e00e840500320f3c01383e700162804248806301ba3c140ac82f10522043423e83370901018e00c801d079e009c1f3825b015200a40058a010922066401580518de222e200ec027092202aa008c491004e0a5400e8003005201240008775003221f400589e709f211f41e780af167a2d045a181cb1a6623dc6b28f811b02034c0088051109a32d4031806d00f232aa031c00b0032207c00180011f0222741f581e110d10046005800300920074013825b01520f9c00881991e0a0bc41998d9f05fd0046001800100521dd402484f9003a002c00c83cf015e2cf40e58f811682350423e802704b604ac45c8cdf0a76098c0088211014a070c00386d914d202245e3401d804e124400e874904b604741f086f102fa144c45c82a9033232147a680a8803b124400e80270052012414a8055800600043ba8405003221f400584f908fa0f3c0d7806f120e20440a987391bb90126013803389220a42014c02701790076000801910fa002c4f3800304b6124401383e1052202f43ba809509f211f42958b3f167a2d0464f81cb1a6635043a98101137e26f4484895f12ba004c70c881110aa0d0c02886c109e5004e0058b6312be25840018001017a1dd47c08013178e1b641d58b771a2a067c531801d0205004e0018001017a3e0408e806500260664250812b04b9009e31c8000804b241417340018922000401480250506027c02440258032009c0008003004a0a3c014817b00fe002c23f83d7103e12444f98a4d00aa0a0c019813903362a145438d11193e350447b8bf904820c7c21c88c502b61f4c65a83d3170a09a4109823680ab006400589f3004e00040018025051e00a40bd807f07ae207c078840503d6231416c82dd1e0500de0028282805300dc24880290e9200044988027051e0094001825b00aa22a4096817c80ab00dc2488001004e0a3c012800304b6018c01484910e92096c00089311de501262488749000224c402a403780520004268402980020a3c01380250006096c24880490f0622c401b802900c73c1c3438dd6806f1244000859b05061e0c00c8025004e0f5c005803700ab05a43d9404980020a3c012802700fe002c23f80030032207c4f98a4d07ae015407884051cfa36cc15380490166015c1d5835303da392469788c480ab124412d80630efa297c76a802704b61244031879501161d64024800107be006400589f3051e009403f83d7103e000c04b80a1017e0484344803b0b0e0154316810d1c06170c19b84e7019202ec0518877120a131c46240bf84b6124460e8062817721c4163895d1ae9028e0018001051e002c0128019004e207c23f807f13e602cc6748a4d170a2b9401983d7196a0ab446a831f024a2bc45608a87155a08d4637819a8143025c0018025009200cc00c800b13e6015a04bc25b0922018c3ca808b1c5a156c3be8a5f0002006402483df10aa17ec28985c30c3a048401d8055021a0cdc45d80a280c7002c000828f004a000c00c8027103e11fc03f89f3009202cc01983df149a0f5c12d849100c621bc45487c50aba1e54045809702421a2401d821f00aa170c2fb87b30a6e0e9419b80c9014623145f88bfb17de327c32a8a8d1a6633a4050819a81470064012802707ae0004147807f00060324005881f08fe27cc0598033149a096c4248249014637545c28b29075633a45728cb516b236c42bd80bb017e))) (q (ReplayFast.packedGroup 6 0x1a40c9803300fe0ba409b8b3f1686327c70d8d2d1b1208ec1b7818503c24004099805e80d3006403486088163006405183670c721bf4510802300d6027475681bb093202c47088d79108a0fd419841bb8146006431c836714423ab41fe8193013a18240d5c405006600140dd8b3f193e386c696816d047626447c6822f195a2dc46da419386ce28841d88a3d1eb100de51083e91199006601b801913ee27d412689df13e60a3c0d580ed08fe01fc1de813903d603c47248a85150e327c70d8d4111ee0e9c0df828d048203ac44c416782ce087206ccc971086036408840438086070207dc68b01f500660518018827b25744af85ce803307a400c806980d204d600281aa80d30d9c14140198c7201a400c813187d22d1a097cd6718d50066034813506ce07a4002813109ee001401b8405079a03c42948b3f193e386c6968373025e00cc000835f047a08ec7c68e25003104be002827680d3064c23d8037026a10141e680f106ce07a47908b3f1682327c70d8d2d11ee0dcc0b2836f054e0784097803304760394442900105a2017c406806905c60c72097c1e9006e0d9c09a80f1080a11ec0c98f21167e327c6968b411a820f3470d836f03c213e41b982a702ca04745a18d89167a34cc0f780f100fe39241a9842f152a04f412b81c51ada258419f812e83df0d9c14341e184ee00cc11d8f8d2002128c15d4193806e04d41e6836703d200140f08276826b18e42d3863903de0d9c0c9847d19b200dc0f8803303d20f0427b81bb167e2cf45a08b43193e34b46998d411b1203e43d880f3006e00cc11e81a1041608ec011806b001e02d40fa8065030a04d45698cab084e1c4c8068d1719d107d603583f30969064e1f986ff01620e7c035819283e318e40f481f1071107be31c81ee83e300142d341ef80ee169a09ec1f9027a07fa0f5ca150d5d05462028033193e386c6968e1701ca22141b78159059a05420f4c367142618e437741e1880a00cc0798f21167e2d0c64f8e1b1a5a00046c4823b02ca05647248ad30e322adc11741d994261c120d3ca1319b100a60048028806f18e4051821b034e00dc0eac005071107261b9836901120ce46ea84dc838302440ff417d980e19a4483894902fa251a0dfc8191351060e19d836e806f0d9c01b80a3030503ae0d086d9040100de1b380eb034e00dc31c80a300ee100c7c14037806e069e1b381a6835f18e40cd41a78c72028c0cdc8a30e9d04be1db8cb481d70d9c07580a3025e27ac0c1412f814604bc0c1c639142e1bba097c0a3142e060c07583c101e6001427b827d009e11f459f8b3d168218e470d8d330ea633646d0874f10de1d043e2812f0e3a014406a80e70f660dbc360833d1baa251c38b89b8825f0f0427b804f167a34cc59f8e1b193e0014079823d0476082c0cf819b025e04d45698cab156e2b7415c837306d2022419c8cb5004a08946c087111371066e1e084f7009e2d0c6c48b410ea62cf46b7847d0f3a36e40c28397067a00940fa8e69129103ae0518a1f01d5060e05183670303285c756417d8f9223aa0bdc7831de105de4028811196905d62c18795075105be2c183a8800314cc000416d856e00020b5c535000105a61fd800080fb01f40004165897a00020adc521000105660f78000828f1764000414393020002096c8ff0001049e18a8000824b0d5c00041218df2000208ecdbf0001046e58680008223176c0004105824e0002081c92d000103f662d800081f71d5c00040f9847e000207ac5ef000103ce079800081e303d400040e98bd60002073c73700010386395800081bf171400040d58e4e0002065c71f000103260748000818f039c00040bf8a92000205ec0fb000102ee07c8000816703f400040ab916a0002051c651000102863988000813f1ccc000409790ca000204ac8570001022e42780008113214c000406390960002030c85f000101562f6800080a317a400040498be20002019c73b000100ae63a8000805315bc000402790b6000200ec7690e3226f200cc19f045e0ae456c8ab4802718dc0004011942e0ecc629400b800217842f18b728007288475740018002124401382948003000400c8011110212440058a010786009c00e881f08f628ac148814b09ea3cfc59e8b41168635bc47b8d6504ea13f400183cb01a60cec32180790b41000e12d84910026000c50580270e9200aa001c0030016006400e881f004e00441e18a010002220420288c5017a3d5c5fd40038016006400e881f002600441e18a0100022204014814b09ea3cfc3ce8b3d16822d0c0e58d6f0ea635940288397118a056c16e88550f76369457e804900061dc40a186d90755000e00080110296000c4e08f8106910076009801d04b6009c0548032803b00a400c80030022014c59e81cb00a22d0c6b284e31ade2cfc696800111020f0c0a5800b140213d43ce825b004e02a400e840500de10f419d80d31eea20146d281690b7e15c411383ab0ee2184a028c00300220004109876b0a990076008801907860004014814b110213d40018053167a35bc1cb82d70016096c01380a909220fc414883331b3e3e12009c01100320f0c0058a010002220400184f700260074014877502963cfc59e81cb1ade34cc29d8f811382052427e81011b5a360441b830d088a25b200ec01900220f0c0058013103e) (q (ReplayFast.packedGroup 6 0x8c0f781050f523882001c0030a06003402380030b4a12ca006c0030a06011c0068003008a169405480f5129e03fa023c1410007000c0068a210089000e0018152805b19d40604003800621fc0c983c3004e13dc006802d0066341c0b58b3f167a2d0c4ae895f12c2007c0098059193e34b46b78d331aca264446287c9024220242348da51a7a2d7c60180471b6a08e411e80bb0172045e08b820f195504860fd80a9000a01ac02dc0090446081c0b84003801a000c0908202800b001402d4237800a116201fc005007d08ce00284d48463001413f422d800a1422115c0050a0908a600284fa844f001428b414f800a053a111c0050c0d00b6002802c844300141bf421f800a0df210ec0050735085e002870081ff001407f420d800a083201cc005007100be002802e842b001429e4211800a0ca2105c0050d85081e0028ef6840b00141484187800a061a0afc00502bd080e0028a2a8233001408c41fb800a0fc20fac00507c1023e002808e814f001405340a9800a02a20cbc005032d044e002811283e3001467f41ef800a32fa0f5c0051735026e002809a83d300141f341e1800a0ffa0efc0050529075600288b880bb001402e41cf800a0a120dfc00504e506ee0028288837300141f641af800a137a0ccc00507f106460028400831f00144994161800a05820a6c0050299041e002810682f300146934115800a04520b8c005033104960028c848243054c00f8120821300143038109013605e2090c0050066064c006802d09f2009c1f0801301161184106818b02d601940548d270a7a2cfc59e8b411686258423c80b5069e34b46998d4111ee35944c88bc70cea030445e8419031d030601388c51012205470587730451022e00286fd0c0e06441bd404b800a09e2006c00503260034517804b07f208c2025c141001b00140068a2a808b0014372400d800a064c0068a2f02821b92020c47d0122354a006c005144e00141488005032601041fc84f908fa14ac59f8b3d1682327c6968d331a821d4c0b8800b1016208c02580c1119621bc44d8741112a0404160804507060f6c25684e1001a10541828c6080f7202c370803301f2264409281cf126a07143b985a280970014370807b006603e469981cb03721dd47c08121040a291c4b0872080171b846968c9f006638140d7894b12922dcc46c89050116048435b804b110a002c32a40c1800a010445180c082e300140c9804107f2037c37285a70f6201dc07ac005015207d206fc03309f211f42958b3f1a5a03e45a08753167a34cc3ba8f8f01ea38140e7808b196a037c1a2834281bf037c32a40f5800a13e423e852b167a34cc3ba8f8f03963e040198b3f1a5a03e45a08d41193e360c102895d12be2d5c5ec88270376232c4378e19050203d436c81a102e106ee01980f9132204940e78a57127e071445b8b3900f21fa2020c04102a700145134041803e001414881930066009c27c847d0a562cfc59e8b411b0634b40e58d331a8203e40a988050082073c43f810082a700140138193006613e423e852b167e2d043a98c9f1c0a004c0a9804508c10106002803305f2009c7c680f91eea37544c8880502ee24fc0e78a7f0ee604040e38b39048221f4020814e8373073c09281cd058906de3f38ff2808b001401980dd0c0e00ec02241af88d62cba0d5c0c71955066e00280a9065e0b040ad4193800a0a6a0c2c4171c6105b64f2813682bb203c6d2410f80660112078ccb50f762e1435b86cb116d02c62028db31c8614a41518b3f1682386c47b89b11c1e107a051c9eb099e24240878b4080ff2cfc298403581aa2e1200cc90900fe1042002c15d000900460118cc50ea218ba002c0050032028c122400586ce028c008803513ca02c413b8005035d02c6008803513ca006437e89dd016203c40b68993096227446b840f1816200d45f5801113ca028c00c86fd13ba33ec078899d09961ae467381850b7d05b6058803517d600444f280a300321bf44ee87b30b1605b435a86050fee1ff465b811b0b7e09bc0c2c2070bce0caa0b6c011006a2794051801913ba086471a8d37000a3162079c8030432330c08d40f1802200d44f28cfb0e8a006437e89dd1006046c31c85828163028c00889dd01e500d605180b0802300440788019006a028c51280f38c72027201ac01101e60754051801101e200641b380028023006401a801101460d9c09cca070dfa1d3c62b8803123a272467d858a826b1bf450387830752160c48e88031e021314015c9710055004601a80190146286400883670c7202c47aa809d0806066a099ca19079216fa058c1350505004601a80a300320d9c31c86fd01623d5419580108163006450c86fd0b7e18e41e4407f93721c444df406982de16fa01ac06907120d9c01a813901620ef4034828700fe06146c48b43051a13d47ae4035806a01a41c440358c7202c400c80a3037200d2058c63900d2028c1b3801907fa1bf4510809d1d5a09dc20280051b561e0c6628b3f0f6634b438e81df131a256c76140698032028c31c86090c72028c00c8367144202740348193016206ac002827c816318e4051801906ce288404e8405016201a437e8193006604cc0db827d016a062c59f8c9f1c3634b40b6888506de2644800834b0cfe050c5ca8af6826718e4051801906ce288404e84050162) (ReplayFast.packedGroup 6 0x30aa014c0a903f6286c67c8e290dfa136c10c8028803308c4001801f01820f0c43f850700ea2d0c6b28095167a34cc0808b3f1c36327c0008061016623141b78805067a32d46d28c2f0032075c06a80e717090306060876d0eea000c11883c310fe141c03a8b3d1a6604045a08d411ade11f406940df87c62e142078b8e81bb37846ea40d3815207ec06682d7072e04ac09f814504ae05c467481fd04461b0403540cd815207ec19782bf040e066c062c1710187161c11140c183f6000c11883c310fe141c03a8b431aca025459e8d33020235bc0e58b3f193e360405c8ff3137a2424060801f025604fc0548171090e030c06e893b118a014411e4095812a204446240c3800608c41e1850700ea2cf4699887f1fe624244de81cb017236040fd8101168235046b78b3f193e11f4060812b027e05c424380dd03fa092c11a40c1872e0e541758837084502e60a2825c8007000c28181310282000a058c1c303f901c6059810a808707a4197807102e100be0008d5c800700040c080430002077c0018061079e004c00f8153015202cc2968b3f1c360dcc15080b100b2286c0028583005e0ea416580f28163010c0ef83cf02a602cc03080030a5a2cfc70d836f066e0dcc5a08753193e2cf40f480ab040a080c23e80b110de21c445e8227021a381416b8a730a46127c05c80b303ae035407380cd147102c60f4801f040a077c23e804300c20f3c0a980b3000614b459f8e1b06e60a841b78b431aca2cf46998c9f040602a446280d302022014017833505ae29cc24e841d01621db403d80b9838a133203dc0b303ae07dc073807b1b4902c64df89bd106e1294012407b970a0cfc58e4043800206040f48013003e02a4021820c80e30afc0ea405f889a1272023c0a903d205c411182291ea61402021c223022a0bc42c3819a8007077c27c820280030004281807b00061014038805f167e2cf470d8d2d1ade34cc4c6899112ba258402180b302a5010e0008043111a011c27b8003076a0524202804d02ca32ac08e8cad025a168465a860f1ec501c60008013008e010c27b888d000610140f084cb1442017c59f8b3d1a5a34cc4c88e2511ae0a043ba820280bf000c0218df9008d010e00081d10002140c0218153040a00cc00180b3008e0f1c000840502da0ba40628b3f1b06327c70d8d2d047608f4040836f1f1a264425180c30cfe0a9c800834b15ee2e542bb8413165611dc0a1876f039a1b3459c4043808e00040f480430406054c10280df1ee5011e00085030086011a026c0c90305010e009800180be00040df402d82ca02dc005806d0085002e4e58a7d0299000602f800300ae002c1e3802d0142101405980711bf22cfc5a28c9f1a5a00046a78a4504d60244026879f156a1d7c595407180be000c02b800b078e00b40a085a50142012c0488137168a353c3cf80ef0439017e001805700160f1c0168141014210143b384f90a5a2cfc59e8b45193e386c69681cb1a9e05944c689910f3e25744b080910cea049c1b7811d195a073c01dc0e5047a08ec0d88a93007605146d34057846e038a016c20300f6054c0ef84f9005a007c001800b078e1014059818b167e2d045a18057018a327c70d8d2d1a82039411e823b110a05941b78373132219fc80082a70076017c27280711525017e1e38479010a03c440780b080770cdc0dc81611146017c1688c97021a00ec3f28452805b00b4101404d89ee00cc00180b3078e101423c8529167e327c70d8d2d04763e34117402d80f6077c016821f169e08845b381530006002c1e384050166062c59f8c9f1c36330469680e5047a05941b98159132204f433f82a70aae0122016c2030016000c0ef83c709f2013443f806f00f6002c0ef804d10fe00b4102404d809a01ee0198152809b077c005804d02a501760e28a64805b205440484f900060f1c2028f5d167e2cf45a18e1b1a5a34cc6b2898d13220be4234805d005a000c20284f9078e3d7459f8d2d131a2d046a088b703e6357c687405d878e01b418981690101013627c8003078e1014059818b167e2d0c0b58c9f1c3635944ae896101ca0bf41b782d110120132023c1911cfd00de2c381470f7e056a005c003001606ec0a980a10b4a0504054802303c2081c0b881cf020e044c048858702b616ec3f0812f037e00363b38f248017000c20280b30066002c0af800d0b4a05040548023046207840b88105009602d4067805d012200dc1da851d17062cfc5a28c9f1c3634b46a7823b01023e344c8879f044a1f5c3af8365059206b201bc8a302c50036101800b8066000c0598405001616940a0876701da02a401181e100ae081c0b88299020a0344067800d17060ed459f8b45193e386c6968d4f047a02043cf8d5f00420a8428781e4801b008c10381e11d5a228c517810d0c5e126438181e5059621144aa400b8066000c05984050016141c11883b51b56015c59f8b3d193e386c6968d33047a26c404089911abe19fc01087d705722b5456e8adb16ae35dc54b8c03111204046da8de48017000c1188047001a00dc0058204808f08c427c8033000602cc20283cf02d6062c4ae8961167e327c70d8d2d040a08f4072835f01020dbc4c88d5f0fae0d2c15c8ad915ed002e27c8003080a11f42958b3f1682360c6968d410ea601ec005400d914605840f480a9119a)))) (q (q (ReplayFast.packedGroup 6 0x24423c83c700da0b6416d8311061607041008df303460c9c0d2838701920da2036c391072e0cec0168361062e01e4036800a80f7000c006803d078e006c03b84f708f214bc5a28d4f167a34cc048879f0e3a01ea044c003001a00f41e3801b00ee13dc23c852f168a353c59e8d330122009400c800114321d9c3cf871d063601ee012801900022864006807709ee006c4de895b0b1603f203bc01b003200040a0822a807b0064000822d004b050400dc00d0032000c0008a1b040613e400d8025078e081423c8f5d010a2cfc59e8b41193e386c0e58d331a8223dc00f8153045606d4059817f00ba00f409d829f006a075a01ec0b300ba000c40d880f007a32d43b68b8480bb0cf4044836e807b000c06080b9007a23244de403d901e206c05982471dea33a403e40258036000400c8a1b003e011200dc025000200640a9803d016600341018a1b0006366c27c82051eba2cf46998d6f167e327c37e801b120601744df87590ee61ecc38e823b03ae094c13a405d90de21fc3a74025800200640a9803d016600341018a1b0006366c27c82051eba2d0c6b28b411a822cf469981cb167e386c64f84790dfa08ac03082fd06de0174462887110ee07b40128cb50e3a03540738a7f0f660eac3ac81c7011a1a6c03b405d801a000400c82031436000c6cd84f9040a3d7459f8e1b02a600f4059822b00c20dcc1b78aed05fa2cf469981cb193e11e4404830b0036240c04687730eda017403d408d816601841b7800315da059417e89bf10d226ec43880b7094a0b4201ec0010032286c102800d0006006c01e8e2d04de114424d403d94361bf41d4803d003501de0ff806d029d00f6491839280371bf450d8803043238b40b7811a8033006c00c81be800f00f41008a9b00f201b45c4800701120132017c75b0ebe024c1d58cb50112220c016808c80330064281801b0096006c0068019013e000c01783bb09ee12345a28d4f0b4a2d043a98b3f1c36327c051847b000202443cf8e410ebe01dc0598071047629140be83ab06ca08bc04480971b4a0374094402f805e169400c402f8032028c01b80030a0603ba00dc09d039e00bc00684f900321d9c057800308e22cf469980bf168a353c5a08b3f1c36006c048879f01d20144468402f813a00ba05fc8891b01027600c80030146021c3b3800d09f2000404f80af077611c459f8b3d168a140c2d28c9f1c3634cc6a7809d0f3e02cc04886c50da2221424b823d170a19a46188a991bca0dcc044809712da37544dd40af8032000c0518087006d028e0a080198032054a03ac097054e32b405f8b8c8033080c00680190002285c0018d9b03122cf46b78d33008a02cc5a0875311ee2cfc70d8c9f006e11ec102801b00ea381421081d701aa039c3348b850756028c3da809711a1028e6188123001a13e4001800103920234152825880eb000c0068d9b03122d0400d80b3167a34cc59f8e1b193e13e440688190636040446881d7011203540738cee8037071400d40378372132a00cc01f00320812012c0b3110a0394168401984060034001881f07aa11ec0008189167e2d045a18c9f1c361d4c6b28e0500260064059806115da0bf446281ed10e2300c01b86d911d60eac4a280d5110a009201bc003001a0f540c48b431aca207c03088c501662cfc70d82fd03da300c576847b16821d4c7028c9f0002028c64d8c8703ad0066001800d07aa06245a088f7103e11ec01b86d9003221bc43f81f50052019410a8179063a0d3c0ee40198006207c006847b07aa06245a087531c0a2d0c6b28b3d1a6613e400088c5012a006403189bf128a26e43b680de806f000c00683d503122d043a988f71a82207c23d80a319362524482801910de21c443f881f07aa11ec0148065023e07fc18e87d703860bb2014c161041a088c08a80368033000c00683d503122d0c6b28b3f193e207c462809500a2018c02a8ccd01b90036006819100021dea006c14103bd000e000801900be00340df800d0096006403a809f0002078400680e3000613dc01483b5015e2d146a78b3d1a662cfc70d8c9f01660244522804100e20d7c72085030126232c6398c3115ba21bc3e282b9039100a6006804b001a038c03a809f000613dc0148763008100a6000801903c200340718dc301e60c84054802880eb00341014019801a0504101400d80020064006805f943203ca006c0f100ea08c4001805f001a00045578204801b00640f5805f03c208c400180010996232c50b88951136035c0e786c1013e003203ac2310006017c1da850700ea2d146a78b3d1a662cfc70d801903c20004076876701221e7c07080cb01d2140c4658c7310de1f1479c40f383c2132a02fc05f01e31694000801901db07847c1405f800200640f084cb142e017c28180ad815203fc10480f480bf000400c81e10996285c054822d0462370c281802981fe017c06640198282054c00c814104090066001887f04620f0c0008019005201840598dab02822cfc59e8b431436004c00f80591c3634cc6b2800506e60dbc46285830f9a0cf41d480ad0eb206da014c019000600a43b38775003e034e37e81208053050400080191436000c118802908be034c4818cf081a721fc1e18507137e36146274029803208c4001887f0786141c000852f167a34cc7f989030282007c01440c1827e) (q (ReplayFast.packedGroup 6 0xbe00083d513f6009c019813700b22cfc696899111a635cc0178d70807f13d435e402f923e179a016c001114e1e02010c001000600840f08c1a8043054c0008003141e007c37e8233002604d407d8c928033000437a803e801f002c0f4812501360cd2005c001057e0b0415e81d5199e0bba002c00103d2283c37e8005015208cc00581851399002e000800d02a602a40f4800b0efe30dc07b85630ac20cbc199804303aa333c1bc830e801703ec3d940038406002c00c882303be11ec00783b1004206640dc82050dc2054c04284f50005008600f800a8033003c005801f03c1002e1018001001e0064505815303be081423e83b1004200b401b819909ea149c59f8b3d193e386c6b7802f0296052413a844f072a0e5c19d800b1ee210740cf807114c61c7446984c2805f000410d402d8042077c102800f1402207c028806703e9008600081df0032282c102847d001e0ec40f081e903f602a450084f500c202cc6d58b3f16822d0c0098e1b1a8235943c1804d00ba0dcc7078095118a20140bb87bb15be005c3608068802f2f1c00b8cab0572070c237401982a6077c00c89f7001e0ec43138b431aca00bc1a88198803300640a9401b802e00841004019801e07ec0f481df00da080a007c20302a6000400c8a13141627740ef800f078600b40298b431aca00bc00f801a801f000400c8a13003e003a023c3cf0079003e00081df0032282c50989dd008e003c10283cf007a11f403f4047800200645098a0b03be0f5402f40198032080a001c0b30006149c59f8b3d1682360c70d8d6f1a82009403a81ff04ae168200cc4cb008e00640a9805183be13d440f83d5140211ec79f8b3f167a2d045a18c9f1ade23dc6b2820508420254462806700c6015402888850216399c1cb8391063a04fc03c8072803308140ef8047103e2804033801f0031019e1ea806100cd006600080470032004c08180ab0f0607c445885850b0612bc317838d069e0442023c0010032063c00f81df140202a402384f5078601ec0308153040a055c059847d167e2cf45a08b431c3635bc6a08d651eee383c1b9805d012a23141508177100a0cd41978da505ae11341cb849d028a10746558d6d002e06740e281f880f700040ef8047078613d45008205009e2cf46b7807b00261e0a03dc1df078602a400c807b02e204ac1cb82d70f2a1ecc10280a9132a00041998d9f0a4a127203dc0a904460e4c1c082f5065d011e00080a903be280400c8153040a11f4023800f016601842988b3f1c360dcc150801301560cbc3c181f1116207bc1798583071a18bc03bc0d10221011e0008205015231941e78047030e075403b8c370f4e158c2e04077800227343ca87b30e8a06f42b28ccf19d631b46e2401984060064265406f9322263446b827a80db000420283b513ee00cc6d580b3167e055464f8e1b1a5a08f470b89b1010205647128d5f00420ae44b78c2515a9006600f8018807b000401e401983be00646cd805f0996077c6cd89f7005e2fec6c1805280bf00040ef89f702a6189c59f8b431aca00bc0ec803d81660542017c02703b5006600c801b0996077c0a9802d800210141da84f513ee00cc6d580b302d601bc59f81551022201464f8e1b048e26c40d4401b8002077c27a89f7034e054c1e1802700a600cc59f8b3d168605ac6968d6f1aca03e400988c5100a033416b8397072204fc41b84a504e1006600081df13ee054c003820508fa003c05983cf0a62054459f400f8026003600080a903e2030c0f740079996000600089dd000e003443789a3134a003c4f589ef13ca080c0f1803703320784446815300360814001c479077602cc2938b3f167a2d0470d81cb11ee009402e8002801b08140168001001e27bc101800d13ba00dc0a580190776054c3ba818d016613e423c8527167e2cf464f8e1b039635bc06080b904c636ec7b881c706e601440eb402d8002003c4f789dd0089006600089dd03be27bc079400d8002001c0068019001e27bc4f28153040a08ac1168203016611e41dd84f70a4e2cfc59e8b411c36072c6a088f700ba006c04281b5004a000c3b9876d170a0eac14f881b02b9000e04280c10172000c1aa4025833a01f200ec085077622dc2d4813a80373d5437e81970265006600089dd13ce27ac10b400d8002003400789ef13ca017a007c00703bd003600089dd13ce03ca003c00113e200044f489ed0415000600385030001002e19c833d0676399c04b812c8007206c4078c088003080c0038503040a000400c8a1b000e1dd400684f90006002c01b814b07763d7459e81cb1ade34cc2a6888d01b60e541cb89bf137a007425381c7106e11d44b68b931815002e00980078036169400c8001004a001c38180a70265001e01280190002286403b831b0112000c006803d078e006c03b84f708f214bc5a088f71a822cf46b78b3f1c36009400c800100f61d7c3ad808d000e112c0328c5d0265001e0018077003600f400683c709ee11e42978b3f1c362cf46b78b411a8223dc044807b0ebe1d6c046842100da0b640038097054e059431f400780ee000c00d803d001a0f1c27b84790a5e2cfc70d8b3d1ade2d046a088f7011201ec3af875b011a108403682dd05b202440128023040e00bc00381a3070e1684016800b00aa02d41b48215001e0c242c38bd4811b) (ReplayFast.packedGroup 5 0x2cfc64f80030026007c27a887510f63c3c5af8ba1001a15f400c80791956045c09f823b01aa0e3a00cc47f084200341e980eb048200d411e40178002000c002800900261e0c1ea8a0108fe21bc00b84e7003a0064298401d82c218bc0fa8167005a044200bc0050012004c1ea8a011eba2d0447b80170033000459f878303e22804023801f141605d200bc00310de05841ea847f103e07d400b831d05ae04341a7801f042a00a200bc065010a0072006c0bb035500260ef8001002600140018a0108fa00341e184f5009e2cfc59e8b411c3633040e5875300120184059836f06e60e2c45e8017195a1f6415882b3129621a436686d901321c3c06a8048802f0004002800d001201b45058a0109ea0f0c0278b3f1c36018405983731c1e01345a08d41193e11f40098003053a3c3c56f80170d821b3436c8c93170a1c7466640098026003400f80050042000405481fb003a081c3c1800310de0064004802a8043004c006801f000a13d41e1816b12b6006200ec001000621bc0628e58803300040fd80a90f06000c43780cd00321ec4035805b0b7d00660008ca508ae1ffc1fa8211125d0036000800508fa28040098783000621bc0b081f10c5e00341e78531003e2cfc05485830b0a011c0f7838d00ed003600f800c800b054c0028013003100160008a0f000621bc013803300261e0c0ef89fb000a0f5409b8b3f003e34b437e8991131a234c4ad8dc508ae007428f81e71ae10076000800310de1e0c0ef89fb003e05840f880470116161c0fa820d095e0d3c10a40058002283c001886f0026077c4fd87830066009c002887b10ea0f0c27a805302d62cfc4ad8c9f1c3634b420684571322147c24f801f01a602cc1238cad035100160008a0f000621bc0ef89fb0f0605840f4862f000a0f3c01e8b3f0a5a139c06c8cf6800b00043c1800310de058431781f1141e0014084820d011e026c0e985d7096d000e10182050002077c001802f004a020c27a87830086054c0598021078e283c23c8527167e2d0464f8d4111ee00dc09a801d0dea1ecc38e8cfb0d2e075a01bc3c7016611e427a8527167e386c02e8b3d1ade327c5a084050066385c040811d1c1e05947bb823d054e296c0d085a1014a05140878cab025a32d448a8b18804b08140008003005e010c0ef8153016600841e38a0f08f2014409c8037010a13d40a58527167e2cf45a08e1b1ade23dc012805d007e113c40d829280a3010c2028479078e00cc05982e900a213d40a58527167e2cf464f8d6f00e208ec0a482750759014600081b91835010e0008199183500be10281530002004c01081df0006283c017801f0269))) (q (q (ReplayFast.packedGroup 4 0xc00285c703c2005c66280090eb200540548023040e05cc0b881470532044a004c0010006004c00285c7002e063c20280a1198a078400c8a0308fa02443cf8041176a2efc27384eb09e213d401c8e1b1a5a180c64b80f913220cdc46c88d7065a2c7456d8009001a0dc2004c003000a171c00c847d002602440598008803300040028a25002e1bba009c003002600140cc81948027004c08c81fb000a00540548171002e008c10340178a06000a00ac5a50005004e001825f0532000a002c14100070004002800314262322002c205040600140a9400d80360ae2004ca97017a05a40d980b0800b077c002800908fe207c0018a0107aa004c00b887b003e3cfc59f8b3d1682327c47b8421003a00340598018801b0014004881f08fe28040018013002e007c79f8b41003a0f5447b8421167e327c59e887b001a005400cc01900410076000801c804313d423f810b047a08ec4428b1d0426083c0e282d919d2243458c401980022d7c2be8019003b1c740198a0b02f5006611e823b033a045a00ac0010f8a00241ea8005103e11fc00b8a011e7e2d0447b8421167a072c59f8d2d0006004c3c1801f10de03a405d80c701f236c400a812b1cb2160c2c2838d0f850036000800907aa001440f847f002e280479f8b4111ee10846a08b3d0396) (ReplayFast.packedGroup 3 0x260048017015900de0048057002e00ea000c001002e086a018c0170061000e24b8002806b021c00140339b56015a017c01700023312016c001002e22c2015c009014d00a6004804a804f00044e340258012073a011c001031d008600b8160803f1d84001401d876a015a00dc0a10005004e0018a0500ad004600b862e801f015c0018001140601ba005c0090002015c45081990016003c155848f0a2a0d341bb8fcd044500360008a09035d00260008003002e00240028cc50b4a03bc69b40098012005c001800102be1e3c2d2814107ee02a401181e102e238240084009800600140048087002e000437740098002)) (q (ReplayFast.packedGroup 2 0xb40188007020a03440678011004e325a004c003001a009400580350089000e00a8003000a066400480350995000e00c8005004a000c01c802280070094059801d00662cfc70d805d193e2cf40e58d2d000a00040598003110a006420280f91eea04740b2836f001e007c01b400d802e003201cc06d00ad) (ReplayFast.packedGroup 1 0x50002006c0018013005e134a001c029000a000c0048015004206e40158171004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok700286 : (runProg 6 (evenMask 217) (s700286,get4 s700286 0) p700286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.pinC 24 0 (by decide))
  have Z1255 := (m.pinC 24 1 (by decide))
  have Z1256 := (m.upC 24 0 [25, 26] (by decide))
  have Z1257 := (m.upC 24 0 [25, 28] (by decide))
  have Z1261 := (m.upC 24 0 [26, 28] (by decide))
  have Z1271 := (m.lowC 24 0 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1272 := (m.upC 24 1 [25, 26] (by decide))
  have Z1273 := (m.upC 24 1 [25, 28] (by decide))
  have Z1277 := (m.upC 24 1 [26, 28] (by decide))
  have Z1287 := (m.lowC 24 1 [25, 26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1380 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1486 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.pinC 40 0 (by decide))
  have Z2084 := (m.pinC 40 1 (by decide))
  have Z2085 := (m.upC 40 0 [41, 42] (by decide))
  have Z2086 := (m.upC 40 0 [41, 44] (by decide))
  have Z2090 := (m.upC 40 0 [42, 44] (by decide))
  have Z2100 := (m.lowC 40 0 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2101 := (m.upC 40 1 [41, 42] (by decide))
  have Z2116 := (m.lowC 40 1 [41, 42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2120 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2123 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2127 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2146 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2153 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2182 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2208 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2288 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.filledC 7 (by decide))
  have Z3894 := (m.forcedC 8 0 (by decide))
  have Z3895 := (m.forcedC 8 1 (by decide))
  have Z3896 := (m.filledC 11 (by decide))
  have Z3897 := (m.filledC 13 (by decide))
  have Z3898 := (m.filledC 14 (by decide))
  have Z3899 := (m.forcedC 16 0 (by decide))
  have Z3900 := (m.forcedC 16 1 (by decide))
  have Z3901 := (m.filledC 19 (by decide))
  have Z3902 := (m.filledC 21 (by decide))
  have Z3903 := (m.filledC 22 (by decide))
  have Z3904 := (m.filledC 31 (by decide))
  have Z3905 := (m.forcedC 32 0 (by decide))
  have Z3906 := (m.forcedC 32 1 (by decide))
  have Z3907 := (m.filledC 35 (by decide))
  have Z3908 := (m.filledC 37 (by decide))
  have Z3909 := (m.filledC 38 (by decide))
  have Z3910 := (m.filledC 47 (by decide))
  have Z3911 := (m.filledC 55 (by decide))
  have Z3912 := (m.forcedC 56 0 (by decide))
  have Z3913 := (m.forcedC 56 1 (by decide))
  have Z3914 := (m.filledC 59 (by decide))
  have Z3915 := (m.filledC 61 (by decide))
  have Z3916 := (m.filledC 62 (by decide))
  intro h40 h80 h94 h109 h116 h118
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u25 := Z1254
  have u89 := Z1255
  have u30 := (R u94 Z1500 94)
  have u104 := (R u40 Z2030 40)
  have u41 := Z2083
  have u105 := Z2084
  have u49 := Z2488
  have u113 := Z2489
  have u9 := Z3894
  have u73 := Z3895
  have u17 := Z3899
  have u81 := Z3900
  have u33 := Z3905
  have u97 := Z3906
  have u57 := Z3912
  have u121 := Z3913
  have good : Claims4 f s700286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 Z2617 113),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z591 u16 16),Z3282,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1247,Z3845,Z1247,Z1247⟩,(R (R Z1974 u104 104) u118 118)⟩,⟨⟨Z159,Z2797,Z159,Z159⟩,⟨(R u80 Z812 80),Z3390,(R u80 Z812 80),(R u80 Z812 80)⟩,Z1425,Z2143⟩,⟨⟨Z269,(R Z2997 u121 121),Z269,Z269⟩,⟨(R Z984 u81 81),Z3530,(R Z984 u81 81),(R Z984 u81 81)⟩,Z1570,Z2268⟩,⟨⟨(R u40 Z366 40),Z3164,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u94 Z1138 94),Z3701,(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z1791 u33 33),Z2415⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2647,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z640 u9 9),Z3305,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u25 Z1291 25),Z3863,(R u25 Z1291 25),(R u25 Z1291 25)⟩,Z2020⟩,⟨⟨Z182,Z2822,Z182,Z182⟩,⟨Z883,Z3428,Z883,Z883⟩,(R u25 Z1459 25),(R u41 Z2182 41)⟩,⟨⟨Z292,Z3033,Z292,Z292⟩,⟨Z1017,Z3564,Z1017,Z1017⟩,Z1601,Z2332⟩,⟨⟨Z472,Z3211,Z472,Z472⟩,⟨Z1191,Z3735,Z1191,Z1191⟩,(R u40 Z1825 40),Z2464⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u113 Z2720 113),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R u80 Z709 80) 94),Z3324,(R u94 (R u80 Z709 80) 94),(R u94 (R u80 Z709 80) 94)⟩,⟨(R u25 Z1345 25),Z3879,(R u25 Z1345 25),(R u25 Z1345 25)⟩,(R u40 Z2038 40)⟩,⟨⟨(R u1 Z207 1),(R u40 Z2852 40),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z922,Z3454,Z922,Z922⟩,(R u94 Z1530 94),Z2223⟩,⟨⟨Z315,Z3072,Z315,Z315⟩,⟨Z1056,Z3616,Z1056,Z1056⟩,(R u94 (R u80 Z1648 80) 94),Z2354⟩,⟨⟨Z512,Z3240,Z512,Z512⟩,⟨Z1209,Z3765,Z1209,Z1209⟩,(R (R Z1870 u104 104) u116 116),(R u113 Z2511 113)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z2751,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z748 u16 16),Z3343,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1399,Z3907,Z1399,Z1399⟩,(R u40 Z2056 40)⟩,⟨⟨Z250,Z2963,Z250,Z250⟩,⟨Z945,Z3500,Z945,Z945⟩,(R u94 Z1549 94),Z2243⟩,⟨⟨Z336,Z3109,Z336,Z336⟩,⟨Z1102,Z3651,Z1102,Z1102⟩,Z1752,Z2389⟩,⟨⟨(R Z561 u73 73),Z3266,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1230,Z3806,Z1230,Z1230⟩,Z1933,(R u113 Z2558 113)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2635,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z610 80),Z3292,(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1252,Z3850,Z1252,Z1252⟩,(R u40 Z1983 40)⟩,⟨⟨Z164,Z2805,Z164,Z164⟩,⟨(R u80 Z817 80),Z3395,(R u80 Z817 80),(R u80 Z817 80)⟩,Z1430,(R u105 Z2147 105)⟩,⟨⟨Z276,Z3006,Z276,Z276⟩,⟨Z992,Z3538,Z992,Z992⟩,Z1581,(R u41 Z2277 41)⟩,⟨⟨Z382,(R Z3180 u30 30),Z382,Z382⟩,⟨Z1161,Z3708,Z1161,Z1161⟩,Z1799,Z2425⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z667 u73 73) u109 109),Z3309,(R (R Z667 u73 73) u109 109),(R (R Z667 u73 73) u109 109)⟩,⟨(R Z1314 u30 30),Z3867,(R Z1314 u30 30),(R Z1314 u30 30)⟩,(R Z2024 u104 104)⟩,⟨⟨Z186,Z2829,Z186,Z186⟩,⟨Z897,Z3434,Z897,Z897⟩,(R Z1471 u30 30),Z2195⟩,⟨⟨Z299,Z3044,Z299,Z299⟩,⟨Z1026,Z3572,Z1026,Z1026⟩,(R Z1628 u30 30),Z2339⟩,⟨⟨Z477,Z3223,Z477,Z477⟩,⟨Z1197,Z3746,Z1197,Z1197⟩,(R u40 Z1835 40),(R u80 Z2471 80)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z2736,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z724,Z3328,Z724,Z724⟩,⟨Z1366,Z3883,Z1366,Z1366⟩,(R u40 Z2042 40)⟩,⟨⟨Z218,(R (R (R Z2887 u104 104) u116 116) u118 118),Z218,Z218⟩,⟨Z926,Z3460,Z926,Z926⟩,(R u94 Z1537 94),Z2231⟩,⟨⟨Z319,Z3077,Z319,Z319⟩,⟨(R Z1067 u17 17),Z3620,(R Z1067 u17 17),(R Z1067 u17 17)⟩,Z1724,Z2369⟩,⟨⟨Z520,Z3248,Z520,Z520⟩,⟨Z1213,Z3773,Z1213,Z1213⟩,(R Z1893 u33 33),(R u49 Z2524 49)⟩⟩,⟨⟨⟨Z147,Z2755,Z147,Z147⟩,⟨(R u80 Z757 80),Z3352,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1403,Z3911,Z1403,Z1403⟩,(R (R u41 (R (R Z2100 u9 9) u33 33) 41) u57 57)⟩,⟨⟨Z257,(R Z2970 u57 57),Z257,Z257⟩,⟨Z955,Z3508,Z955,Z955⟩,Z1555,Z2255⟩,⟨⟨Z344,Z3119,Z344,Z344⟩,⟨(R Z1116 u30 30),Z3663,(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z1756,Z2396⟩,⟨⟨Z567,Z3270,Z567,Z567⟩,⟨Z1234,Z3822,Z1234,Z1234⟩,(R u40 Z1938 40),(R u49 Z2578 49)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2639,Z35,Z35⟩,⟨Z621,Z3297,Z621,Z621⟩,⟨(R u25 Z1261 25),Z3855,(R u25 Z1261 25),(R u25 Z1261 25)⟩,(R u40 Z1987 40)⟩,⟨⟨Z174,Z2810,Z174,Z174⟩,⟨(R u80 Z821 80),Z3413,(R u80 Z821 80),(R u80 Z821 80)⟩,Z1435,(R u105 Z2152 105)⟩,⟨⟨Z283,Z3017,Z283,Z283⟩,⟨Z999,Z3543,Z999,Z999⟩,Z1588,(R u41 Z2288 41)⟩,⟨⟨(R u80 Z390 80),(R Z3184 u30 30),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1170,Z3716,Z1170,Z1170⟩,Z1809,(R Z2431 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2688 49),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z680,Z3314,Z680,Z680⟩,⟨(R u89 Z1318 89),Z3871,(R u89 Z1318 89),(R u89 Z1318 89)⟩,(R Z2028 u104 104)⟩,⟨⟨Z192,Z2833,Z192,Z192⟩,⟨Z901,Z3441,Z901,Z901⟩,(R u94 (R u89 Z1480 89) 94),(R u105 Z2200 105)⟩,⟨⟨Z304,(R Z3051 u121 121),Z304,Z304⟩,⟨(R Z1039 u116 116),Z3589,(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (R Z1632 u16 16) u30 30),Z2343⟩,⟨⟨(R Z483 u9 9),Z3227,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨Z1201,Z3756,Z1201,Z1201⟩,Z1846,(R u80 Z2480 80)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z2743,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z738,Z3333,Z738,Z738⟩,⟨(R u89 Z1371 89),Z3893,(R u89 Z1371 89),(R u89 Z1371 89)⟩,(R u40 Z2046 40)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z2892 u104 104) u116 116) u118 118),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z930 u81 81),Z3465,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u94 Z1541 94),Z2235⟩,⟨⟨Z328,(R Z3099 u116 116),Z328,Z328⟩,⟨Z1072,Z3637,Z1072,Z1072⟩,Z1732,Z2373⟩,⟨⟨Z530,Z3258,Z530,Z530⟩,⟨Z1217,Z3780,Z1217,Z1217⟩,Z1900,(R u49 Z2528 49)⟩⟩,⟨⟨⟨Z151,Z2789,Z151,Z151⟩,⟨(R u80 Z804 80),Z3372,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1407,(R u41 Z2118 41)⟩,⟨⟨Z261,Z2985,Z261,Z261⟩,⟨Z968,Z3514,Z968,Z968⟩,Z1559,Z2259⟩,⟨⟨Z348,Z3133,Z348,Z348⟩,⟨(R Z1120 u30 30),Z3672,(R Z1120 u30 30),(R Z1120 u30 30)⟩,Z1765,Z2400⟩,⟨⟨Z574,Z3274,Z574,Z574⟩,⟨Z1239,Z3827,Z1239,Z1239⟩,Z1949,(R u49 Z2590 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2643,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z628,Z3301,Z628,Z628⟩,⟨(R u89 Z1277 89),Z3859,(R u89 Z1277 89),(R u89 Z1277 89)⟩,Z2016⟩,⟨⟨Z178,Z2818,Z178,Z178⟩,⟨(R u80 Z826 80),Z3420,(R u80 Z826 80),(R u80 Z826 80)⟩,Z1440,(R u41 Z2171 41)⟩,⟨⟨Z287,(R Z3025 u57 57),Z287,Z287⟩,⟨Z1011,Z3557,Z1011,Z1011⟩,Z1597,(R u41 Z2295 41)⟩,⟨⟨(R Z402 u104 104),(R u94 Z3197 94),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1176,Z3724,Z1176,Z1176⟩,(R Z1817 u97 97),(R u40 Z2440 40)⟩⟩,⟨⟨⟨Z87,(R u49 Z2700 49),Z87,Z87⟩,⟨(R (R Z694 u16 16) u30 30),Z3320,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u89 Z1324 89),Z3875,(R u89 Z1324 89),(R u89 Z1324 89)⟩,(R u40 Z2034 40)⟩,⟨⟨(R u1 Z199 1),Z2840,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z907 u17 17),Z3447,(R Z907 u17 17),(R Z907 u17 17)⟩,(R u89 Z1490 89),(R u105 Z2210 105)⟩,⟨⟨Z308,Z3056,Z308,Z308⟩,⟨Z1044,Z3596,Z1044,Z1044⟩,(R u94 (R u80 Z1644 80) 94),Z2348⟩,⟨⟨(R Z506 u73 73),Z3233,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1205,Z3761,Z1205,Z1205⟩,(R Z1866 u104 104),(R u49 Z2495 49)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2747,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z743,Z3338,Z743,Z743⟩,⟨(R u89 Z1382 89),Z3901,(R u89 Z1382 89),(R u89 Z1382 89)⟩,(R u40 Z2050 40)⟩,⟨⟨(R u65 Z239 65),Z2959,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z941,Z3491,Z941,Z941⟩,(R u94 Z1545 94),Z2239⟩,⟨⟨Z332,(R Z3104 u116 116),Z332,Z332⟩,⟨Z1084,Z3644,Z1084,Z1084⟩,(R Z1737 u33 33),Z2382⟩,⟨⟨Z556,Z3262,Z556,Z556⟩,⟨Z1221,Z3793,Z1221,Z1221⟩,(R (R Z1918 u97 97) u109 109),(R u49 Z2532 49)⟩⟩,⟨⟨⟨Z155,Z2793,Z155,Z155⟩,⟨(R u80 Z808 80),Z3378,(R u80 Z808 80),(R u80 Z808 80)⟩,Z1411,(R u41 Z2123 41)⟩,⟨⟨Z265,Z2992,Z265,Z265⟩,⟨Z972,Z3522,Z972,Z972⟩,Z1563,Z2263⟩,⟨⟨Z353,(R (R Z3156 u109 109) u121 121),Z353,Z353⟩,⟨Z1127,Z3691,Z1127,Z1127⟩,(R Z1786 u33 33),Z2404⟩,⟨⟨(R Z586 u16 16),Z3278,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1243,Z3831,Z1243,Z1243⟩,Z1968,(R u113 Z2613 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z2626 u116 116),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z597 80),Z3283,(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1248,Z3847,Z1248,Z1248⟩,(R (R Z1976 u104 104) u118 118)⟩,⟨⟨Z160,Z2802,Z160,Z160⟩,⟨(R u80 Z813 80),Z3392,(R u80 Z813 80),(R u80 Z813 80)⟩,Z1427,(R u105 Z2144 105)⟩,⟨⟨Z270,Z2999,Z270,Z270⟩,⟨(R Z986 u81 81),Z3531,(R Z986 u81 81),(R Z986 u81 81)⟩,Z1571,Z2269⟩,⟨⟨(R u40 Z369 40),Z3166,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1144 u118 118),Z3703,(R Z1144 u118 118),(R Z1144 u118 118)⟩,Z1796,Z2416⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2648,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z643 u9 9),Z3306,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u25 Z1296 25),Z3864,(R u25 Z1296 25),(R u25 Z1296 25)⟩,Z2021⟩,⟨⟨Z183,Z2823,Z183,Z183⟩,⟨Z894,Z3430,Z894,Z894⟩,(R u25 Z1464 25),(R u41 Z2183 41)⟩,⟨⟨Z293,Z3035,Z293,Z293⟩,⟨Z1018,Z3566,Z1018,Z1018⟩,Z1602,Z2333⟩,⟨⟨Z474,Z3219,Z474,Z474⟩,⟨Z1193,Z3741,Z1193,Z1193⟩,Z1828,(R u80 Z2465 80)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u113 Z2724 113),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 (R u80 Z711 80) 94),Z3325,(R u94 (R u80 Z711 80) 94),(R u94 (R u80 Z711 80) 94)⟩,⟨(R u25 Z1355 25),Z3880,(R u25 Z1355 25),(R u25 Z1355 25)⟩,(R u40 Z2039 40)⟩,⟨⟨(R u1 Z211 1),(R u40 Z2856 40),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z923,Z3455,Z923,Z923⟩,(R u94 Z1534 94),Z2228⟩,⟨⟨Z316,Z3073,Z316,Z316⟩,⟨Z1057,Z3617,Z1057,Z1057⟩,(R u80 Z1649 80),Z2366⟩,⟨⟨Z517,Z3245,Z517,Z517⟩,⟨Z1210,Z3767,Z1210,Z1210⟩,Z1871,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩⟩,⟨⟨⟨Z139,Z2752,Z139,Z139⟩,⟨(R Z749 u16 16),Z3345,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1400,Z3908,Z1400,Z1400⟩,(R u41 Z2085 41)⟩,⟨⟨Z251,Z2964,Z251,Z251⟩,⟨Z946,Z3503,Z946,Z946⟩,(R u94 Z1550 94),Z2244⟩,⟨⟨Z340,Z3113,Z340,Z340⟩,⟨Z1105,Z3654,Z1105,Z1105⟩,Z1753,Z2390⟩,⟨⟨(R Z562 u73 73),Z3267,(R Z562 u73 73),(R Z562 u73 73)⟩,⟨Z1231,Z3810,Z1231,Z1231⟩,Z1934,(R (R Z2574 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2636,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z615,Z3293,Z615,Z615⟩,⟨Z1253,Z3852,Z1253,Z1253⟩,(R u40 Z1984 40)⟩,⟨⟨Z165,Z2806,Z165,Z165⟩,⟨(R u80 Z818 80),Z3397,(R u80 Z818 80),(R u80 Z818 80)⟩,Z1431,(R u105 Z2148 105)⟩,⟨⟨Z277,Z3008,Z277,Z277⟩,⟨Z993,Z3539,Z993,Z993⟩,Z1583,(R u41 Z2282 41)⟩,⟨⟨(R u80 Z384 80),(R Z3181 u30 30),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1164,Z3710,Z1164,Z1164⟩,Z1800,Z2426⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2681,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z671,Z3310,Z671,Z671⟩,⟨(R u94 (R u89 Z1315 89) 94),Z3868,(R u94 (R u89 Z1315 89) 94),(R u94 (R u89 Z1315 89) 94)⟩,(R Z2025 u104 104)⟩,⟨⟨Z187,Z2830,Z187,Z187⟩,⟨Z898,Z3436,Z898,Z898⟩,(R u94 (R u89 Z1474 89) 94),(R u105 Z2197 105)⟩,⟨⟨Z300,Z3045,Z300,Z300⟩,⟨Z1032,Z3575,Z1032,Z1032⟩,(R (R Z1629 u16 16) u30 30),Z2340⟩,⟨⟨Z478,Z3224,Z478,Z478⟩,⟨Z1198,Z3752,Z1198,Z1198⟩,(R u40 Z1836 40),Z2473⟩⟩,⟨⟨⟨(R u1 Z103 1),Z2737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z735,Z3330,Z735,Z735⟩,⟨(R u89 Z1368 89),Z3884,(R u89 Z1368 89),(R u89 Z1368 89)⟩,(R u40 Z2043 40)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z2889 u104 104) u116 116) u118 118),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z927,Z3462,Z927,Z927⟩,(R u94 Z1538 94),Z2232⟩,⟨⟨Z320,Z3078,Z320,Z320⟩,⟨(R Z1068 u17 17),Z3632,(R Z1068 u17 17),(R Z1068 u17 17)⟩,Z1725,Z2370⟩,⟨⟨Z521,Z3251,Z521,Z521⟩,⟨Z1214,Z3774,Z1214,Z1214⟩,(R Z1894 u33 33),(R u49 Z2525 49)⟩⟩,⟨⟨⟨Z148,Z2757,Z148,Z148⟩,⟨(R u80 Z758 80),Z3355,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1404,Z3914,Z1404,Z1404⟩,(R u105 Z2101 105)⟩,⟨⟨Z258,(R Z2971 u57 57),Z258,Z258⟩,⟨(R Z960 u17 17),Z3509,(R Z960 u17 17),(R Z960 u17 17)⟩,Z1556,Z2256⟩,⟨⟨Z345,Z3121,Z345,Z345⟩,⟨(R Z1117 u30 30),Z3665,(R Z1117 u30 30),(R Z1117 u30 30)⟩,Z1757,Z2397⟩,⟨⟨Z568,Z3271,Z568,Z568⟩,⟨Z1236,Z3823,Z1236,Z1236⟩,(R u40 Z1939 40),(R u49 Z2579 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z2640,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z622,Z3298,Z622,Z622⟩,⟨(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),Z3856,(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57),(R (R u25 (R (R Z1271 u9 9) u17 17) 25) u57 57)⟩,Z2003⟩,⟨⟨Z175,Z2815,Z175,Z175⟩,⟨(R u80 Z822 80),Z3415,(R u80 Z822 80),(R u80 Z822 80)⟩,Z1437,(R u105 Z2153 105)⟩,⟨⟨Z284,Z3018,Z284,Z284⟩,⟨Z1005,Z3546,Z1005,Z1005⟩,Z1593,(R u41 Z2289 41)⟩,⟨⟨Z391,(R u94 Z3191 94),Z391,Z391⟩,⟨Z1171,Z3719,Z1171,Z1171⟩,Z1810,(R Z2434 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2692 49),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z689,Z3317,Z689,Z689⟩,⟨(R u94 (R u89 Z1319 89) 94),Z3872,(R u94 (R u89 Z1319 89) 94),(R u94 (R u89 Z1319 89) 94)⟩,(R u40 Z2031 40)⟩,⟨⟨Z193,Z2835,Z193,Z193⟩,⟨Z902,Z3443,Z902,Z902⟩,(R u89 Z1484 89),(R u105 Z2207 105)⟩,⟨⟨Z305,Z3052,Z305,Z305⟩,⟨(R Z1040 u116 116),Z3591,(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R u94 (R u80 Z1635 80) 94),Z2344⟩,⟨⟨(R Z484 u9 9),Z3228,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1202,Z3758,Z1202,Z1202⟩,Z1848,(R Z2482 u104 104)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z2744,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z739,Z3335,Z739,Z739⟩,⟨(R u89 Z1378 89),Z3896,(R u89 Z1378 89),(R u89 Z1378 89)⟩,(R u40 Z2047 40)⟩,⟨⟨(R u65 Z232 65),Z2946,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z933 u81 81),Z3467,(R Z933 u81 81),(R Z933 u81 81)⟩,(R u94 Z1542 94),Z2236⟩,⟨⟨Z329,(R Z3100 u116 116),Z329,Z329⟩,⟨Z1076,Z3639,Z1076,Z1076⟩,(R Z1734 u33 33),Z2375⟩,⟨⟨Z531,Z3259,Z531,Z531⟩,⟨Z1218,Z3783,Z1218,Z1218⟩,Z1901,(R u49 Z2529 49)⟩⟩,⟨⟨⟨Z152,Z2790,Z152,Z152⟩,⟨(R u80 Z805 80),Z3373,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1408,(R u41 Z2119 41)⟩,⟨⟨Z262,Z2986,Z262,Z262⟩,⟨Z969,Z3515,Z969,Z969⟩,Z1560,Z2260⟩,⟨⟨Z350,Z3135,Z350,Z350⟩,⟨(R Z1121 u30 30),Z3680,(R Z1121 u30 30),(R Z1121 u30 30)⟩,Z1770,Z2401⟩,⟨⟨Z575,Z3275,Z575,Z575⟩,⟨Z1240,Z3828,Z1240,Z1240⟩,Z1955,(R u49 Z2591 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z2644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z633,Z3302,Z633,Z633⟩,⟨(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),Z3860,(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1287 u73 73) u81 81) 89) u121 121)⟩,Z2017⟩,⟨⟨Z179,Z2819,Z179,Z179⟩,⟨(R u80 Z827 80),Z3424,(R u80 Z827 80),(R u80 Z827 80)⟩,Z1441,(R u41 Z2173 41)⟩,⟨⟨Z288,Z3030,Z288,Z288⟩,⟨Z1012,Z3559,Z1012,Z1012⟩,Z1598,Z2300⟩,⟨⟨Z459,(R u94 Z3200 94),Z459,Z459⟩,⟨Z1180,Z3725,Z1180,Z1180⟩,Z1818,(R u40 Z2446 40)⟩⟩,⟨⟨⟨Z88,Z2705,Z88,Z88⟩,⟨(R (R Z695 u16 16) u30 30),Z3321,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1341,Z3876,Z1341,Z1341⟩,(R u40 Z2035 40)⟩,⟨⟨(R u1 Z200 1),(R u40 Z2843 40),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z908 u17 17),Z3449,(R Z908 u17 17),(R Z908 u17 17)⟩,(R u89 Z1491 89),(R u105 Z2211 105)⟩,⟨⟨Z309,Z3060,Z309,Z309⟩,⟨Z1045,Z3613,Z1045,Z1045⟩,(R u94 Z1645 94),Z2349⟩,⟨⟨(R Z507 u73 73),Z3234,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1206,Z3762,Z1206,Z1206⟩,(R (R Z1867 u104 104) u116 116),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2748,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z745 u16 16),Z3339,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u89 Z1383 89),Z3902,(R u89 Z1383 89),(R u89 Z1383 89)⟩,(R u40 Z2051 40)⟩,⟨⟨Z244,Z2960,Z244,Z244⟩,⟨Z942,Z3493,Z942,Z942⟩,(R u94 Z1546 94),Z2240⟩,⟨⟨Z333,Z3105,Z333,Z333⟩,⟨(R Z1093 u81 81),Z3645,(R Z1093 u81 81),(R Z1093 u81 81)⟩,Z1749,Z2385⟩,⟨⟨Z558,Z3263,Z558,Z558⟩,⟨Z1224,Z3794,Z1224,Z1224⟩,(R (R Z1922 u97 97) u109 109),Z2548⟩⟩,⟨⟨⟨Z156,Z2794,Z156,Z156⟩,⟨(R u80 Z809 80),Z3380,(R u80 Z809 80),(R u80 Z809 80)⟩,Z1412,(R u41 Z2124 41)⟩,⟨⟨Z266,(R Z2994 u121 121),Z266,Z266⟩,⟨Z981,Z3524,Z981,Z981⟩,Z1567,Z2264⟩,⟨⟨Z354,(R (R Z3157 u109 109) u121 121),Z354,Z354⟩,⟨(R u94 Z1129 94),Z3694,(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z1787 u33 33),Z2408⟩,⟨⟨(R Z587 u16 16),Z3279,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1244,Z3832,Z1244,Z1244⟩,(R (R Z1971 u104 104) u118 118),(R u113 Z2614 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z2633,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z602 80),Z3284,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1249,Z3848,Z1249,Z1249⟩,Z1977⟩,⟨⟨Z161,Z2803,Z161,Z161⟩,⟨(R u80 Z814 80),Z3393,(R u80 Z814 80),(R u80 Z814 80)⟩,Z1428,(R u105 Z2145 105)⟩,⟨⟨Z272,Z3004,Z272,Z272⟩,⟨(R Z988 u81 81),Z3534,(R Z988 u81 81),(R Z988 u81 81)⟩,Z1572,Z2272⟩,⟨⟨(R Z374 u16 16),Z3175,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1148,Z3704,Z1148,Z1148⟩,Z1797,Z2417⟩⟩,⟨⟨⟨Z61,Z2649,Z61,Z61⟩,⟨(R Z644 u9 9),Z3307,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u25 Z1297 25),Z3865,(R u25 Z1297 25),(R u25 Z1297 25)⟩,Z2022⟩,⟨⟨Z184,Z2827,Z184,Z184⟩,⟨Z895,Z3432,Z895,Z895⟩,(R u25 Z1465 25),(R u41 Z2184 41)⟩,⟨⟨Z294,Z3042,Z294,Z294⟩,⟨Z1020,Z3568,Z1020,Z1020⟩,Z1606,Z2337⟩,⟨⟨Z475,Z3220,Z475,Z475⟩,⟨Z1195,Z3742,Z1195,Z1195⟩,(R u40 Z1831 40),Z2467⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u113 Z2725 113),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u94 (R u80 Z713 80) 94),Z3326,(R u94 (R u80 Z713 80) 94),(R u94 (R u80 Z713 80) 94)⟩,⟨(R u25 Z1356 25),Z3881,(R u25 Z1356 25),(R u25 Z1356 25)⟩,(R u40 Z2040 40)⟩,⟨⟨(R u1 Z212 1),Z2862,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z924,Z3456,Z924,Z924⟩,(R u94 Z1535 94),Z2229⟩,⟨⟨Z317,Z3074,Z317,Z317⟩,⟨Z1058,Z3618,Z1058,Z1058⟩,(R u80 Z1652 80),Z2367⟩,⟨⟨Z518,Z3246,Z518,Z518⟩,⟨Z1211,Z3769,Z1211,Z1211⟩,Z1873,Z2522⟩⟩,⟨⟨⟨Z141,Z2753,Z141,Z141⟩,⟨(R u80 Z755 80),Z3347,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1401,Z3909,Z1401,Z1401⟩,(R u41 Z2086 41)⟩,⟨⟨Z255,Z2965,Z255,Z255⟩,⟨Z953,Z3505,Z953,Z953⟩,(R u94 Z1552 94),Z2247⟩,⟨⟨Z341,Z3114,Z341,Z341⟩,⟨Z1111,Z3660,Z1111,Z1111⟩,Z1754,Z2391⟩,⟨⟨(R Z564 u73 73),Z3268,(R Z564 u73 73),(R Z564 u73 73)⟩,⟨Z1232,Z3813,Z1232,Z1232⟩,(R u40 Z1936 40),Z2575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2637,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z618,Z3295,Z618,Z618⟩,⟨(R u25 Z1256 25),Z3853,(R u25 Z1256 25),(R u25 Z1256 25)⟩,(R u40 Z1985 40)⟩,⟨⟨Z172,Z2807,Z172,Z172⟩,⟨(R u80 Z819 80),Z3399,(R u80 Z819 80),(R u80 Z819 80)⟩,Z1433,(R u105 Z2149 105)⟩,⟨⟨Z281,Z3009,Z281,Z281⟩,⟨Z997,Z3540,Z997,Z997⟩,Z1584,(R u41 Z2283 41)⟩,⟨⟨Z385,(R Z3182 u30 30),Z385,Z385⟩,⟨Z1166,Z3713,Z1166,Z1166⟩,Z1801,Z2427⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u49 Z2682 49),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z676,Z3312,Z676,Z676⟩,⟨(R u89 Z1316 89),Z3869,(R u89 Z1316 89),(R u89 Z1316 89)⟩,(R Z2026 u104 104)⟩,⟨⟨Z188,Z2831,Z188,Z188⟩,⟨Z899,Z3437,Z899,Z899⟩,(R u94 (R u89 Z1478 89) 94),(R u105 Z2198 105)⟩,⟨⟨Z302,(R Z3048 u121 121),Z302,Z302⟩,⟨(R Z1037 u116 116),Z3578,(R Z1037 u116 116),(R Z1037 u116 116)⟩,(R (R Z1630 u16 16) u30 30),Z2341⟩,⟨⟨(R Z480 u9 9),Z3225,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨Z1199,Z3753,Z1199,Z1199⟩,(R u40 Z1837 40),(R u80 Z2474 80)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z2738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z736,Z3331,Z736,Z736⟩,⟨(R u89 Z1369 89),Z3885,(R u89 Z1369 89),(R u89 Z1369 89)⟩,(R u40 Z2044 40)⟩,⟨⟨(R u65 Z225 65),(R (R Z2890 u104 104) u118 118),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z928,Z3463,Z928,Z928⟩,(R u94 Z1539 94),Z2233⟩,⟨⟨Z322,Z3090,Z322,Z322⟩,⟨Z1070,Z3633,Z1070,Z1070⟩,Z1728,Z2371⟩,⟨⟨Z522,Z3253,Z522,Z522⟩,⟨Z1215,Z3776,Z1215,Z1215⟩,(R Z1896 u33 33),(R u49 Z2526 49)⟩⟩,⟨⟨⟨Z149,Z2759,Z149,Z149⟩,⟨(R u80 Z760 80),Z3359,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1405,Z3915,Z1405,Z1405⟩,(R (R (R u105 (R (R Z2116 u73 73) u97 97) 105) u109 109) u121 121)⟩,⟨⟨Z259,Z2983,Z259,Z259⟩,⟨(R Z962 u17 17),Z3510,(R Z962 u17 17),(R Z962 u17 17)⟩,Z1557,Z2257⟩,⟨⟨Z346,(R Z3130 u57 57),Z346,Z346⟩,⟨Z1118,Z3668,Z1118,Z1118⟩,(R Z1762 u97 97),Z2398⟩,⟨⟨Z569,Z3272,Z569,Z569⟩,⟨Z1237,Z3824,Z1237,Z1237⟩,(R u40 Z1940 40),(R u49 Z2586 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z2641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z626,Z3299,Z626,Z626⟩,⟨(R u89 Z1272 89),Z3857,(R u89 Z1272 89),(R u89 Z1272 89)⟩,Z2014⟩,⟨⟨Z176,Z2816,Z176,Z176⟩,⟨(R u80 Z823 80),Z3417,(R u80 Z823 80),(R u80 Z823 80)⟩,Z1438,Z2169⟩,⟨⟨Z285,Z3019,Z285,Z285⟩,⟨Z1009,Z3553,Z1009,Z1009⟩,Z1594,(R u41 Z2293 41)⟩,⟨⟨(R u80 Z393 80),(R u94 Z3194 94),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1172,Z3721,Z1172,Z1172⟩,Z1811,Z2435⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u49 Z2694 49),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z692 u16 16) u30 30),Z3318,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 (R u89 Z1321 89) 94),Z3873,(R u94 (R u89 Z1321 89) 94),(R u94 (R u89 Z1321 89) 94)⟩,(R u40 Z2032 40)⟩,⟨⟨Z194,Z2836,Z194,Z194⟩,⟨Z903,Z3445,Z903,Z903⟩,(R u89 Z1485 89),(R u105 Z2208 105)⟩,⟨⟨Z306,Z3054,Z306,Z306⟩,⟨(R Z1041 u116 116),Z3593,(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R u80 Z1640 80),Z2345⟩,⟨⟨Z498,Z3229,Z498,Z498⟩,⟨Z1203,Z3759,Z1203,Z1203⟩,Z1859,(R u49 Z2490 49)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z2745,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z740,Z3336,Z740,Z740⟩,⟨(R u89 Z1379 89),Z3897,(R u89 Z1379 89),(R u89 Z1379 89)⟩,(R u40 Z2048 40)⟩,⟨⟨(R u65 Z233 65),Z2957,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z934 u81 81),Z3488,(R Z934 u81 81),(R Z934 u81 81)⟩,(R u94 Z1543 94),Z2237⟩,⟨⟨Z330,(R Z3102 u116 116),Z330,Z330⟩,⟨Z1077,Z3641,Z1077,Z1077⟩,(R Z1735 u33 33),(R Z2378 u109 109)⟩,⟨⟨(R Z536 u9 9),Z3260,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1219,Z3784,Z1219,Z1219⟩,Z1907,(R u49 Z2530 49)⟩⟩,⟨⟨⟨Z153,Z2791,Z153,Z153⟩,⟨(R u80 Z806 80),Z3375,(R u80 Z806 80),(R u80 Z806 80)⟩,Z1409,(R u41 Z2120 41)⟩,⟨⟨Z263,Z2989,Z263,Z263⟩,⟨Z970,Z3519,Z970,Z970⟩,Z1561,Z2261⟩,⟨⟨Z351,Z3146,Z351,Z351⟩,⟨Z1122,Z3689,Z1122,Z1122⟩,Z1774,Z2402⟩,⟨⟨Z580,Z3276,Z580,Z580⟩,⟨Z1241,Z3829,Z1241,Z1241⟩,Z1957,Z2600⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z2645,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z634,Z3303,Z634,Z634⟩,⟨Z1288,Z3861,Z1288,Z1288⟩,Z2018⟩,⟨⟨Z180,Z2820,Z180,Z180⟩,⟨(R u80 Z828 80),Z3425,(R u80 Z828 80),(R u80 Z828 80)⟩,Z1443,(R u41 Z2174 41)⟩,⟨⟨Z289,Z3031,Z289,Z289⟩,⟨Z1014,Z3560,Z1014,Z1014⟩,Z1599,Z2329⟩,⟨⟨Z470,(R u94 Z3203 94),Z470,Z470⟩,⟨Z1186,Z3726,Z1186,Z1186⟩,(R u40 Z1823 40),(R u40 Z2449 40)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u113 Z2718 113),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z3322,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u25 Z1342 25),Z3877,(R u25 Z1342 25),(R u25 Z1342 25)⟩,(R u40 Z2036 40)⟩,⟨⟨(R u1 Z205 1),(R u40 Z2846 40),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z920,Z3451,Z920,Z920⟩,(R u94 Z1528 94),(R u105 Z2212 105)⟩,⟨⟨Z310,Z3061,Z310,Z310⟩,⟨Z1046,Z3614,Z1046,Z1046⟩,(R u94 (R u80 Z1646 80) 94),Z2350⟩,⟨⟨(R Z508 u73 73),Z3235,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1207,Z3763,Z1207,Z1207⟩,(R Z1868 u116 116),(R u113 Z2506 113)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2749,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z746 u16 16),Z3340,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1392,Z3903,Z1392,Z1392⟩,(R u40 Z2054 40)⟩,⟨⟨Z247,Z2961,Z247,Z247⟩,⟨Z943,Z3495,Z943,Z943⟩,(R u94 Z1547 94),Z2241⟩,⟨⟨Z334,Z3107,Z334,Z334⟩,⟨(R Z1094 u81 81),Z3647,(R Z1094 u81 81),(R Z1094 u81 81)⟩,Z1750,Z2386⟩,⟨⟨(R Z559 u73 73),Z3264,(R Z559 u73 73),(R Z559 u73 73)⟩,⟨Z1228,Z3799,Z1228,Z1228⟩,(R (R Z1923 u97 97) u109 109),(R u113 Z2556 113)⟩⟩,⟨⟨⟨Z157,Z2795,Z157,Z157⟩,⟨(R u80 Z810 80),Z3385,(R u80 Z810 80),(R u80 Z810 80)⟩,Z1413,(R u41 Z2125 41)⟩,⟨⟨Z267,(R Z2995 u121 121),Z267,Z267⟩,⟨Z982,Z3525,Z982,Z982⟩,Z1568,Z2266⟩,⟨⟨Z356,Z3158,Z356,Z356⟩,⟨Z1133,Z3697,Z1133,Z1133⟩,(R Z1788 u33 33),Z2413⟩,⟨⟨(R Z588 u16 16),Z3280,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1245,Z3842,Z1245,Z1245⟩,(R Z1972 u104 104),(R u113 Z2615 113)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z2634,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u80 Z608 80),Z3291,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1251,Z3849,Z1251,Z1251⟩,(R u40 Z1982 40)⟩,⟨⟨Z163,Z2804,Z163,Z163⟩,⟨(R u80 Z816 80),Z3394,(R u80 Z816 80),(R u80 Z816 80)⟩,Z1429,(R u105 Z2146 105)⟩,⟨⟨Z275,Z3005,Z275,Z275⟩,⟨Z989,Z3536,Z989,Z989⟩,Z1573,Z2273⟩,⟨⟨(R u80 Z381 80),Z3179,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1160,Z3706,Z1160,Z1160⟩,Z1798,Z2418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z646,Z3308,Z646,Z646⟩,⟨(R u25 Z1298 25),Z3866,(R u25 Z1298 25),(R u25 Z1298 25)⟩,Z2023⟩,⟨⟨Z185,Z2828,Z185,Z185⟩,⟨Z896,Z3433,Z896,Z896⟩,(R u25 Z1466 25),(R u41 Z2186 41)⟩,⟨⟨Z298,Z3043,Z298,Z298⟩,⟨Z1021,Z3570,Z1021,Z1021⟩,(R (R Z1627 u16 16) u30 30),Z2338⟩,⟨⟨Z476,Z3222,Z476,Z476⟩,⟨Z1196,Z3745,Z1196,Z1196⟩,Z1834,(R u80 Z2468 80)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z2731 u118 118),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z714 94),Z3327,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u25 Z1357 25),Z3882,(R u25 Z1357 25),(R u25 Z1357 25)⟩,(R u40 Z2041 40)⟩,⟨⟨(R u1 Z213 1),Z2875,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z925,Z3458,Z925,Z925⟩,(R u94 Z1536 94),Z2230⟩,⟨⟨Z318,Z3075,Z318,Z318⟩,⟨(R Z1064 u17 17),Z3619,(R Z1064 u17 17),(R Z1064 u17 17)⟩,Z1712,Z2368⟩,⟨⟨Z519,Z3247,Z519,Z519⟩,⟨Z1212,Z3771,Z1212,Z1212⟩,Z1879,(R u49 Z2523 49)⟩⟩,⟨⟨⟨Z146,Z2754,Z146,Z146⟩,⟨(R u80 Z756 80),Z3351,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1402,Z3910,Z1402,Z1402⟩,(R u41 Z2090 41)⟩,⟨⟨Z256,Z2966,Z256,Z256⟩,⟨Z954,Z3506,Z954,Z954⟩,Z1553,Z2254⟩,⟨⟨Z342,Z3115,Z342,Z342⟩,⟨Z1114,Z3661,Z1114,Z1114⟩,Z1755,Z2392⟩,⟨⟨Z565,Z3269,Z565,Z565⟩,⟨Z1233,Z3816,Z1233,Z1233⟩,(R u40 Z1937 40),(R u49 Z2577 49)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),Z2638,(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨Z620,Z3296,Z620,Z620⟩,⟨(R u25 Z1257 25),Z3854,(R u25 Z1257 25),(R u25 Z1257 25)⟩,(R u40 Z1986 40)⟩,⟨⟨Z173,Z2808,Z173,Z173⟩,⟨(R u80 Z820 80),Z3412,(R u80 Z820 80),(R u80 Z820 80)⟩,Z1434,(R u105 Z2151 105)⟩,⟨⟨Z282,Z3016,Z282,Z282⟩,⟨Z998,Z3542,Z998,Z998⟩,Z1586,(R u41 Z2287 41)⟩,⟨⟨(R u80 Z387 80),(R Z3183 u30 30),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1169,Z3715,Z1169,Z1169⟩,Z1808,Z2428⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2686 49),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z678,Z3313,Z678,Z678⟩,⟨(R u89 Z1317 89),Z3870,(R u89 Z1317 89),(R u89 Z1317 89)⟩,(R Z2027 u104 104)⟩,⟨⟨Z189,Z2832,Z189,Z189⟩,⟨Z900,Z3439,Z900,Z900⟩,(R u94 (R u89 Z1479 89) 94),(R u105 Z2199 105)⟩,⟨⟨Z303,(R Z3049 u121 121),Z303,Z303⟩,⟨(R Z1038 u116 116),Z3579,(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R Z1631 u16 16),Z2342⟩,⟨⟨(R Z481 u9 9),Z3226,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1200,Z3755,Z1200,Z1200⟩,Z1842,(R u80 Z2477 80)⟩⟩,⟨⟨⟨Z113,Z2742,Z113,Z113⟩,⟨Z737,Z3332,Z737,Z737⟩,⟨(R u89 Z1370 89),Z3886,(R u89 Z1370 89),(R u89 Z1370 89)⟩,(R u40 Z2045 40)⟩,⟨⟨(R u65 Z226 65),(R (R Z2891 u104 104) u116 116),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z929,Z3464,Z929,Z929⟩,(R u94 Z1540 94),Z2234⟩,⟨⟨Z323,Z3097,Z323,Z323⟩,⟨Z1071,Z3635,Z1071,Z1071⟩,Z1731,Z2372⟩,⟨⟨Z529,Z3254,Z529,Z529⟩,⟨Z1216,Z3778,Z1216,Z1216⟩,(R Z1897 u33 33),(R u49 Z2527 49)⟩⟩,⟨⟨⟨Z150,Z2787,Z150,Z150⟩,⟨Z776,Z3361,Z776,Z776⟩,⟨Z1406,Z3916,Z1406,Z1406⟩,Z2117⟩,⟨⟨Z260,Z2984,Z260,Z260⟩,⟨Z967,Z3512,Z967,Z967⟩,Z1558,Z2258⟩,⟨⟨Z347,(R Z3131 u57 57),Z347,Z347⟩,⟨(R Z1119 u30 30),Z3670,(R Z1119 u30 30),(R Z1119 u30 30)⟩,(R Z1763 u97 97),Z2399⟩,⟨⟨Z573,Z3273,Z573,Z573⟩,⟨Z1238,Z3826,Z1238,Z1238⟩,Z1943,(R u49 Z2589 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z627,Z3300,Z627,Z627⟩,⟨(R u89 Z1273 89),Z3858,(R u89 Z1273 89),(R u89 Z1273 89)⟩,Z2015⟩,⟨⟨Z177,Z2817,Z177,Z177⟩,⟨(R u80 Z824 80),Z3418,(R u80 Z824 80),(R u80 Z824 80)⟩,Z1439,Z2170⟩,⟨⟨Z286,(R Z3023 u57 57),Z286,Z286⟩,⟨Z1010,Z3555,Z1010,Z1010⟩,Z1596,(R u41 Z2294 41)⟩,⟨⟨(R u80 Z396 80),Z3196,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1173,Z3722,Z1173,Z1173⟩,(R Z1815 u97 97),(R u40 Z2437 40)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u49 Z2699 49),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z693 u16 16),Z3319,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u89 Z1323 89),Z3874,(R u89 Z1323 89),(R u89 Z1323 89)⟩,(R u40 Z2033 40)⟩,⟨⟨(R u1 Z195 1),Z2839,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z906 u17 17),Z3446,(R Z906 u17 17),(R Z906 u17 17)⟩,(R u89 Z1486 89),(R u105 Z2209 105)⟩,⟨⟨Z307,Z3055,Z307,Z307⟩,⟨Z1042,Z3595,Z1042,Z1042⟩,(R u80 Z1642 80),Z2347⟩,⟨⟨Z503,Z3232,Z503,Z503⟩,⟨Z1204,Z3760,Z1204,Z1204⟩,(R (R Z1865 u104 104) u116 116),(R u49 Z2491 49)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2746,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z742,Z3337,Z742,Z742⟩,⟨(R u89 Z1380 89),Z3898,(R u89 Z1380 89),(R u89 Z1380 89)⟩,(R u40 Z2049 40)⟩,⟨⟨(R u65 Z238 65),Z2958,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z936,Z3489,Z936,Z936⟩,(R u94 Z1544 94),Z2238⟩,⟨⟨Z331,(R Z3103 u116 116),Z331,Z331⟩,⟨Z1078,Z3642,Z1078,Z1078⟩,(R Z1736 u33 33),(R Z2380 u109 109)⟩,⟨⟨(R Z538 u9 9),Z3261,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1220,Z3787,Z1220,Z1220⟩,Z1913,(R u49 Z2531 49)⟩⟩,⟨⟨⟨Z154,Z2792,Z154,Z154⟩,⟨(R u80 Z807 80),Z3376,(R u80 Z807 80),(R u80 Z807 80)⟩,Z1410,(R u41 Z2121 41)⟩,⟨⟨Z264,Z2990,Z264,Z264⟩,⟨Z971,Z3521,Z971,Z971⟩,Z1562,Z2262⟩,⟨⟨Z352,(R (R Z3154 u109 109) u121 121),Z352,Z352⟩,⟨(R u94 Z1126 94),Z3690,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1784,Z2403⟩,⟨⟨Z581,Z3277,Z581,Z581⟩,⟨Z1242,Z3830,Z1242,Z1242⟩,Z1959,(R u113 Z2612 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2646,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z639 u9 9),Z3304,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u25 Z1290 25),Z3862,(R u25 Z1290 25),(R u25 Z1290 25)⟩,Z2019⟩,⟨⟨Z181,Z2821,Z181,Z181⟩,⟨(R u80 Z829 80),Z3427,(R u80 Z829 80),(R u80 Z829 80)⟩,Z1447,(R u41 Z2181 41)⟩,⟨⟨Z291,Z3032,Z291,Z291⟩,⟨Z1015,Z3561,Z1015,Z1015⟩,Z1600,Z2331⟩,⟨⟨Z471,(R Z3205 u118 118),Z471,Z471⟩,⟨Z1187,Z3733,Z1187,Z1187⟩,(R u40 Z1824 40),(R Z2458 u16 16)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u113 Z2719 113),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u80 Z700 80) 94),Z3323,(R u94 (R u80 Z700 80) 94),(R u94 (R u80 Z700 80) 94)⟩,⟨(R u25 Z1343 25),Z3878,(R u25 Z1343 25),(R u25 Z1343 25)⟩,(R u40 Z2037 40)⟩,⟨⟨(R u1 Z206 1),(R u40 Z2850 40),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z921,Z3452,Z921,Z921⟩,(R u94 Z1529 94),Z2221⟩,⟨⟨Z314,Z3066,Z314,Z314⟩,⟨Z1051,Z3615,Z1051,Z1051⟩,(R u94 Z1647 94),Z2351⟩,⟨⟨(R Z510 u73 73),Z3236,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨Z1208,Z3764,Z1208,Z1208⟩,(R (R Z1869 u104 104) u116 116),(R u113 Z2507 113)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2750,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z747 u16 16),Z3341,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1394,Z3904,Z1394,Z1394⟩,(R u40 Z2055 40)⟩,⟨⟨Z249,Z2962,Z249,Z249⟩,⟨Z944,Z3496,Z944,Z944⟩,(R u94 Z1548 94),Z2242⟩,⟨⟨Z335,Z3108,Z335,Z335⟩,⟨Z1095,Z3649,Z1095,Z1095⟩,Z1751,Z2388⟩,⟨⟨(R Z560 u73 73),Z3265,(R Z560 u73 73),(R Z560 u73 73)⟩,⟨Z1229,Z3803,Z1229,Z1229⟩,Z1924,(R u113 Z2557 113)⟩⟩,⟨⟨⟨Z158,Z2796,Z158,Z158⟩,⟨(R u80 Z811 80),Z3388,(R u80 Z811 80),(R u80 Z811 80)⟩,Z1414,(R u41 Z2127 41)⟩,⟨⟨Z268,(R Z2996 u121 121),Z268,Z268⟩,⟨(R Z983 u81 81),Z3528,(R Z983 u81 81),(R Z983 u81 81)⟩,Z1569,Z2267⟩,⟨⟨(R u40 Z357 40),Z3163,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u94 Z1135 94),Z3699,(R u94 Z1135 94),(R u94 Z1135 94)⟩,(R Z1789 u33 33),Z2414⟩,⟨⟨(R Z590 u16 16),Z3281,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1246,Z3843,Z1246,Z1246⟩,(R (R Z1973 u104 104) u118 118),(R u113 Z2616 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p700286 ok700286)
