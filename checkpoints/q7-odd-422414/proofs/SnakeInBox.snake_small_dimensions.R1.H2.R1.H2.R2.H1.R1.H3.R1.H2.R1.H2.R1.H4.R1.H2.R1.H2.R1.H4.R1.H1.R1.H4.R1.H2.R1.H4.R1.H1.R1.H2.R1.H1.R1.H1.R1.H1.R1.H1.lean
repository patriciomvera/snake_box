import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2563740 : Store4 := (node (node (node (node (node (lf 90119) (lf 7852236853) (lf 12617996333166656897046) (lf 3244303)) (node (lf 1252030384833748998) (lf 1548349) (lf 6241869901) (lf 3293523)) (node (lf 1368103) (lf 15638012103) (lf 127558852821158) (lf 3473789)) (node (lf 15906250925) (lf 53331750412305) (lf 1666395090623021106) (lf 128655343566906))) (node (node (lf 95118293082253) (lf 11437260579116744491030) (lf 66526426882121) (lf 3326245)) (node (lf 7969822190145161560200) (lf 103916332482716) (lf 123709890863261) (lf 3490145)) (node (lf 3288670247) (lf 129206509478091) (lf 132506789404841) (lf 131951059927056)) (node (lf 97318524477583) (lf 132505178579089) (lf 13724918087124272185396) (lf 128657491050586))) (node (node (lf 97316511015053) (lf 66524279136281) (lf 119311441666201) (lf 3326259)) (node (lf 121508719730843) (lf 1441185969377509408) (lf 53332287299617) (lf 3457387)) (node (lf 8560118009301034123400) (lf 14832738507) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 97318524526737) (lf 16309199059) (lf 136905641238713) (lf 136355548954736))) (node (node (lf 1728663) (lf 33539064487979) (lf 12765570287955624935450) (lf 3473729)) (node (lf 2214797329) (lf 118211393167559) (lf 194621209362531) (lf 3539315)) (node (lf 128654538801323) (lf 12322848423588720590862) (lf 1974385) (lf 1966192)) (node (lf 102816619602099) (lf 14832836821) (lf 16644964576) (lf 102816619602099)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 119311441649815) (lf 3277083)) (node (lf 14429905047) (lf 499771) (lf 6510321741) (lf 3424599)) (node (lf 56628540203047) (lf 15638143177) (lf 1908841) (lf 3383707)) (node (lf 8707709976289488486540) (lf 62128917192721) (lf 134156727894194) (lf 123159127523406))) (node (node (lf 112161730035853) (lf 101167352135846) (lf 66526426865689) (lf 3162411)) (node (lf 50031738707979) (lf 516143) (lf 995415378645057692) (lf 3342691)) (node (lf 7046832169) (lf 128656686547147) (lf 1117024664621220008) (lf 100065759117336)) (node (lf 96768768655502) (lf 8855446076609906966728) (lf 134706416484532) (lf 126458870415456))) (node (node (lf 114909770817679) (lf 8120639529) (lf 136903762026649) (lf 3473719)) (node (lf 6936696433977169445004) (lf 178126521466952) (lf 12986944728738332016672) (lf 3309933)) (node (lf 58827831877675) (lf 15906513101) (lf 62129722712109) (lf 131951865233436)) (node (lf 132503030849681) (lf 16309248211) (lf 7852630077) (lf 132503030849681))) (node (node (lf 945853788618670228) (lf 11584834534455804051498) (lf 121510733373595) (lf 3178821)) (node (lf 10625756950164750401552) (lf 117661570236615) (lf 16242229475) (lf 3375481)) (node (lf 4094009387) (lf 113813078204559) (lf 1657386792527921200) (lf 102266258800686)) (node (lf 133603213615283) (lf 16443416725) (lf 3227907) (lf 133603213615283)))) (node (node (node (lf 109962438246537) (lf 16443154581) (lf 118761685827734) (lf 3244321)) (node (lf 119307280507017) (lf 499765) (lf 6241755165) (lf 3391835)) (node (lf 100617059377319) (lf 50033081294923) (lf 66527500755017) (lf 3506559)) (node (lf 26941189316623) (lf 123709085573321) (lf 2007157) (lf 123159664394326))) (node (node (lf 43433863536651) (lf 100617260679318) (lf 66526426767385) (lf 3359023)) (node (lf 14698127515) (lf 4228358201) (lf 6510338127) (lf 3457383)) (node (lf 11342766217) (lf 5436448843) (lf 1630362445917274154) (lf 123155503644696)) (node (lf 3288719401) (lf 63228026216531) (lf 66528305946681) (lf 128658296356966))) (node (node (lf 7674638256168252850312) (lf 101717107875993) (lf 136903761928345) (lf 3391803)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 15101305041) (lf 3457393)) (node (lf 10994520702001000833034) (lf 15906480269) (lf 7584194605) (lf 1490998)) (node (lf 1466419) (lf 7852433491) (lf 208914994790460) (lf 1466419))) (node (node (lf 12147990677) (lf 103916399648939) (lf 120960977617050) (lf 3162439)) (node (lf 123705863905425) (lf 5436416071) (lf 1612345848116297766) (lf 3473785)) (node (lf 7315267629) (lf 114363102445710) (lf 1085497268139327664) (lf 126456051843126)) (node (lf 16308953267) (lf 48934106587207) (lf 3326211) (lf 16308953267)))) (node (node (node (lf 5033287691) (lf 31339772796951) (lf 66526426882133) (lf 3195173)) (node (lf 7969714099905612644488) (lf 103916399665309) (lf 123709890977949) (lf 3318163)) (node (lf 100067236446375) (lf 58829979607051) (lf 13282160193960348811304) (lf 102264245534736)) (node (lf 11142112670088899641358) (lf 123709085573265) (lf 7852679253) (lf 133055269191766))) (node (node (lf 11678122127) (lf 3825655849) (lf 123709622509769) (lf 3211569)) (node (lf 1286173) (lf 3825606689) (lf 1843297) (lf 3342697)) (node (lf 15637815465) (lf 7315529805) (lf 129758144512202) (lf 136349643374616)) (node (lf 7583703085) (lf 133605092925651) (lf 1693419988130136120) (lf 131957099724906))) (node (node (lf 1466517) (lf 136901614182553) (lf 51133398278171) (lf 3350935)) (node (lf 2214830105) (lf 56630687948871) (lf 1013430876934635680) (lf 3359091)) (node (lf 129204361732267) (lf 44535523106831) (lf 130307900154029) (lf 1785946)) (node (lf 63225878470707) (lf 7852499029) (lf 25636356158) (lf 63225878470707))) (node (node (lf 1237015) (lf 103366643826842) (lf 53332555817045) (lf 3457359)) (node (lf 1417385) (lf 7047094345) (lf 128108608643239) (lf 3375485)) (node (lf 11611234445) (lf 62127843434573) (lf 63228563054643) (lf 113262180548666)) (node (lf 7852171315) (lf 52232641470535) (lf 3482023) (lf 7852171315))))) (node (node (node (node (lf 17314168838) (lf 12416622771) (lf 12617996333166656798742) (lf 3277079)) (node (lf 12282175639) (lf 4094124085) (lf 6241869853) (lf 3342675)) (node (lf 30239724216359) (lf 13490512009) (lf 1044962122311188646) (lf 3506557)) (node (lf 12684992653) (lf 62127843434513) (lf 134706483716307) (lf 131953878499386))) (node (node (lf 112710479126669) (lf 101717107957927) (lf 66526426882073) (lf 3162407)) (node (lf 1269787) (lf 103915929829532) (lf 1008927827197329612) (lf 3514795)) (node (lf 3825541159) (lf 129207314784459) (lf 136904835915977) (lf 133050571571216)) (node (lf 96218744414351) (lf 123709085524113) (lf 136905641320661) (lf 131956025983066))) (node (node (lf 114908697059469) (lf 3825639449) (lf 136903762043033) (lf 3359031)) (node (lf 121508719763613) (lf 1441184869865881632) (lf 12986944728738600517712) (lf 3506539)) (node (lf 1400875) (lf 15906480331) (lf 129207784521898) (lf 119857237147676)) (node (lf 132503030849709) (lf 133605361377491) (lf 16711884985) (lf 136355683172466))) (node (node (lf 1466523) (lf 33539064487963) (lf 12765570287405265141786) (lf 3506497)) (node (lf 53328528744465) (lf 127007486189767) (lf 194621209395299) (lf 3309941)) (node (lf 128655344107691) (lf 12322848423038629232654) (lf 62129722695729) (lf 1982578)) (node (lf 12282405043) (lf 16443449557) (lf 3162371) (lf 12282405043)))) (node (node (node (lf 4764917767) (lf 12416622741) (lf 118761685926086) (lf 3293467)) (node (lf 1253401) (lf 4094124085) (lf 53332555702301) (lf 3490135)) (node (lf 56628540137479) (lf 14564270217) (lf 66528037642343) (lf 3408255)) (node (lf 1433647) (lf 123709085573325) (lf 134156727763122) (lf 128656685744206))) (node (node (lf 1171471) (lf 101167352135830) (lf 66526963769417) (lf 3244331)) (node (lf 1270046982634954762) (lf 4228341815) (lf 1008927826794610844) (lf 3359079)) (node (lf 7046897705) (lf 128657491853515) (lf 1925227) (lf 102264782405656)) (node (lf 96218677297294) (lf 1728595) (lf 136355885252788) (lf 128657893703776))) (node (node (lf 6493974569610265067656) (lf 8120639513) (lf 136904298930377) (lf 3506487)) (node (lf 8117288054694580748428) (lf 1679561) (lf 12986944727638820388896) (lf 3285391)) (node (lf 32438747488267) (lf 14027432077) (lf 7315742797) (lf 133051376877596)) (node (lf 132503030833297) (lf 1089990970954121427) (lf 7852499005) (lf 132503030833297))) (node (node (lf 10537345173) (lf 11584834534455804051482) (lf 120410684874907) (lf 3227973)) (node (lf 88521223381137) (lf 126457663258823) (lf 16242262243) (lf 3408249)) (node (lf 7315234859) (lf 114363102478534) (lf 1657386792527724592) (lf 131953073193006)) (node (lf 16308936883) (lf 9003002018649834406036) (lf 3260675) (lf 16308936883)))) (node (node (node (lf 109962438312073) (lf 9002857885867424759956) (lf 118211594469526) (lf 3293473)) (node (lf 119307280490633) (lf 499757) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 127005338443943) (lf 58829979623499) (lf 66527500754985) (lf 3539327)) (node (lf 25841409253391) (lf 132505178595529) (lf 8121131123) (lf 126458199326806))) (node (node (lf 43433863536647) (lf 1515577) (lf 123709622509781) (lf 3457327)) (node (lf 120409073885339) (lf 4094107697) (lf 6376087639) (lf 3506535)) (node (lf 15637749927) (lf 6241755211) (lf 1630361895557480490) (lf 128653061865496)) (node (lf 62125695688745) (lf 1522279351986061395) (lf 66527500640313) (lf 131956831289446))) (node (node (lf 7674638256168252833928) (lf 136901614297257) (lf 9150593986187843240136) (lf 3473723)) (node (lf 8117414157133615890572) (lf 1630279) (lf 15101304993) (lf 3482023)) (node (lf 10994736874783114616842) (lf 8707854109071898132620) (lf 13429734148749316948012) (lf 1523770)) (node (lf 32439284441139) (lf 6241853525) (lf 208914994659388) (lf 32439284441139))) (node (node (lf 14295474325) (lf 103916399583387) (lf 120960977551514) (lf 3162443)) (node (lf 123156108116120) (lf 5973286983) (lf 1612345848116068390) (lf 3539321)) (node (lf 7315365933) (lf 113813011087502) (lf 1990771) (lf 128655075131446)) (node (lf 16308986035) (lf 48934106587159) (lf 3350935) (lf 16308986035)))) (node (node (node (lf 2885902347) (lf 11437260579666835947558) (lf 53332287348809) (lf 3227941)) (node (lf 7969822190145161576596) (lf 103916399599773) (lf 121510733455517) (lf 3375457)) (node (lf 126455515512999) (lf 12175328513094859710474) (lf 13282196222757367775272) (lf 119856431841296)) (node (lf 11142112669538808283150) (lf 132505178595473) (lf 7852679221) (lf 136353804124246))) (node (node (lf 13825605775) (lf 3825655833) (lf 136904298930391) (lf 3162419)) (node (lf 85837127663781805736280084) (lf 1441185969646010416) (lf 53332690018385) (lf 3359083)) (node (lf 12416524425) (lf 5436448781) (lf 129758144512170) (lf 1277980)) (node (lf 7583703081) (lf 14430150867) (lf 1693419987324829752) (lf 133056611369066))) (node (node (lf 1728661) (lf 1116994424628740264) (lf 50033349713947) (lf 3375425)) (node (lf 2214830097) (lf 56630151012359) (lf 1859683) (lf 3391859)) (node (lf 129205167038635) (lf 43435743043599) (lf 131957302050988) (lf 1835104)) (node (lf 1378133375436881971) (lf 14564368595) (lf 2040049) (lf 1378133375436881971))) (node (node (lf 30238247673863) (lf 103366643761306) (lf 53332555817037) (lf 3490127)) (node (lf 1482921) (lf 7047159881) (lf 128108608413863) (lf 3391869)) (node (lf 15906218155) (lf 53331750412361) (lf 1666395641519816786) (lf 119859250413626)) (node (lf 4094107701) (lf 52232641470487) (lf 3514795) (lf 4094107701))))) (node (node (node (node (lf 1543626759) (lf 12685058227) (lf 12617996332616565440534) (lf 3293463)) (node (lf 14429659287) (lf 4094124077) (lf 6510321749) (lf 3359063)) (node (lf 56628540153895) (lf 14564335817) (lf 127558852591782) (lf 3539325)) (node (lf 15906349229) (lf 62128917192781) (lf 134706483585203) (lf 133053390143546))) (node (node (lf 112711552868493) (lf 101717107859607) (lf 66526963769429) (lf 3211559)) (node (lf 50029725442059) (lf 516155) (lf 1008927827197329564) (lf 3539297)) (node (lf 7046766631) (lf 129207314800843) (lf 136904835915945) (lf 85772107743256)) (node (lf 96768768688294) (lf 132505178546321) (lf 136905641320629) (lf 133055537627226))) (node (node (lf 97316511015049) (lf 8120639541) (lf 136904298930389) (lf 3408183)) (node (lf 121508719730837) (lf 630857) (lf 12986944728738600517664) (lf 3539307)) (node (lf 32438747504683) (lf 13758980237) (lf 1941613) (lf 123155772080156)) (node (lf 97318524493969) (lf 14698602707) (lf 1121530463204868280) (lf 97318524493969))) (node (node (lf 1728667) (lf 33539064422427) (lf 121510733439179) (lf 3522881)) (node (lf 6509830169) (lf 127008023060679) (lf 133606435250403) (lf 3342709)) (node (lf 1417261) (lf 114912858300615) (lf 62129722499121) (lf 2031736)) (node (lf 133602945179827) (lf 16443482325) (lf 3187075) (lf 133602945179827)))) (node (node (node (lf 92919001391241) (lf 16443187381) (lf 972895731106496662) (lf 3490077)) (node (lf 48932092911641) (lf 4094124077) (lf 6510321693) (lf 3539287)) (node (lf 10847144907794660253702) (lf 15638012041) (lf 62129454243913) (lf 3441023)) (node (lf 26941189349415) (lf 132505178595533) (lf 1099011914909499570) (lf 131955220676686))) (node (node (lf 43431850270727) (lf 828762948696850582) (lf 53332287234073) (lf 3309867)) (node (lf 1270064574820999178) (lf 4228341807) (lf 6510338139) (lf 3408231)) (node (lf 11879653543) (lf 128657491869899) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 1450033) (lf 63227757764691) (lf 2039929) (lf 131956428636256))) (node (node (lf 7674566190327676371080) (lf 101717107974297) (lf 123709622395033) (lf 3522871)) (node (lf 8117414157133615939732) (lf 1745097) (lf 123709890961617) (lf 3375473)) (node (lf 58827831894059) (lf 15906611405) (lf 7315742765) (lf 136349911810076)) (node (lf 132503030800529) (lf 1744981) (lf 7315628093) (lf 132503030800529))) (node (node (lf 12147957909) (lf 11584834534455803985946) (lf 120960977617098) (lf 3293509)) (node (lf 123705863938201) (lf 126458200129735) (lf 1892455) (lf 3424633)) (node (lf 4094042157) (lf 936862535504150670) (lf 1657386792259289136) (lf 102266795671606)) (node (lf 12550856883) (lf 1761367) (lf 3285391) (lf 12550856883)))) (node (node (node (lf 1812062219) (lf 1499191) (lf 1777753) (lf 3326241)) (node (lf 119309428007061) (lf 499741) (lf 123709890978005) (lf 3490139)) (node (lf 127005875314855) (lf 58829979639883) (lf 66528037642313) (lf 83572547584016)) (node (lf 11142112670088899674150) (lf 114912858284177) (lf 66528306159701) (lf 128657222615126))) (node (node (lf 9961593089371192508422) (lf 3825655861) (lf 136903762043093) (lf 3506479)) (node (lf 14698373275) (lf 4094107681) (lf 6376087631) (lf 3539303)) (node (lf 12416589993) (lf 7315497035) (lf 130307900137643) (lf 131951596797976)) (node (lf 3288719377) (lf 1522279352254496851) (lf 1693419988130267224) (lf 133056342933606))) (node (node (lf 1237141) (lf 136901614297241) (lf 9150593986187708924056) (lf 3506491)) (node (lf 1318945) (lf 56630151028807) (lf 15101272273) (lf 3506545)) (node (lf 10994736881380184383498) (lf 1695823) (lf 132507057873101) (lf 1687630)) (node (lf 63225610018867) (lf 7852466261) (lf 208914457788476) (lf 63225610018867))) (node (node (lf 99516339658901) (lf 102816351084699) (lf 120410617757850) (lf 3342667)) (node (lf 434217) (lf 7047028807) (lf 1612345298024710182) (lf 3187075)) (node (lf 11879686315) (lf 1712209) (lf 64329148555315) (lf 131953610063926)) (node (lf 1482805) (lf 52232775721031) (lf 3416479) (lf 1482805)))) (node (node (node (lf 5033385995) (lf 11437260579666835947542) (lf 66526963769431) (lf 3260709)) (node (lf 7969822186296669536392) (lf 103916332548268) (lf 121510733389981) (lf 3408225)) (node (lf 126456052383911) (lf 12175328519691929477130) (lf 13282196226605859799080) (lf 123154966773776)) (node (lf 97318524510375) (lf 132506252353741) (lf 8121131093) (lf 123159932829786))) (node (node (lf 13825851535) (lf 8120639543) (lf 123709622509721) (lf 3277107)) (node (lf 85837127663781805736280076) (lf 1441185969646010400) (lf 53332555800609) (lf 3391851)) (node (lf 15637881001) (lf 7315628109) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 7583703057) (lf 133605361361107) (lf 16712114393) (lf 136355146301546))) (node (node (lf 1269911) (lf 1116994424494424216) (lf 12765570287955625001034) (lf 3408193)) (node (lf 53328528777233) (lf 56630687883271) (lf 63229100089443) (lf 3424627)) (node (lf 129205167055019) (lf 12322848423588720623686) (lf 130307833036972) (lf 1884262)) (node (lf 1378164161762459699) (lf 14832804051) (lf 2040033) (lf 1378164161762459699))) (node (node (lf 47832447000599) (lf 846779546229620890) (lf 6510321755) (lf 3539279)) (node (lf 1482925) (lf 14027399367) (lf 127008828350631) (lf 3416479)) (node (lf 12685025453) (lf 62127843434569) (lf 1666395641519816754) (lf 123157785346106)) (node (lf 3825639445) (lf 47834326425623) (lf 3547567) (lf 3825639445))))) (node (node (node (node (lf 2617368583) (lf 16443154611) (lf 119311441748167) (lf 3244315)) (node (lf 118209782161559) (lf 4094124061) (lf 53332555767837) (lf 3408215)) (node (lf 30239724199943) (lf 14027399305) (lf 127008761233574) (lf 3359103)) (node (lf 15906218125) (lf 62128917192777) (lf 134156727894226) (lf 136351925076026))) (node (node (lf 112161729937549) (lf 828762948696850582) (lf 53332287332377) (lf 3309863)) (node (lf 50031738724379) (lf 516151) (lf 1008927827197264028) (lf 3309923)) (node (lf 3825606697) (lf 119860593524939) (lf 1117020816129196200) (lf 1245208)) (node (lf 96768768688270) (lf 132506252353681) (lf 134706483601589) (lf 136354072559706))) (node (node (lf 114908697059465) (lf 3825541145) (lf 123709622493337) (lf 3424567)) (node (lf 121508719730829) (lf 696397) (lf 12986944728738600452128) (lf 3244397)) (node (lf 58827026571307) (lf 14832771277) (lf 7584194667) (lf 128653330300956)) (node (lf 132503030849705) (lf 16309215443) (lf 7852630109) (lf 132503030849705))) (node (node (lf 1728691) (lf 32439015923739) (lf 121510733439131) (lf 3547567)) (node (lf 6509830161) (lf 127008023109831) (lf 15705358563) (lf 3252619)) (node (lf 3288703019) (lf 114912858300559) (lf 1657386792527921232) (lf 100067235512366)) (node (lf 12550840499) (lf 14832803989) (lf 3195139) (lf 12550840499)))) (node (node (node (lf 110511187435657) (lf 16443220149) (lf 118761685926038) (lf 3178785)) (node (lf 101715094462601) (lf 4094124061) (lf 6241820701) (lf 3359067)) (node (lf 10847144912192706764806) (lf 1663051) (lf 62129454243881) (lf 3473791)) (node (lf 26941189349391) (lf 114912858316945) (lf 133605831098546) (lf 133054732320846))) (node (node (lf 43433863553039) (lf 101167352037526) (lf 66526963769369) (lf 3326251)) (node (lf 12550643867) (lf 4228309039) (lf 6510338135) (lf 3424615)) (node (lf 12416524455) (lf 1679437) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 3288719405) (lf 63228026200147) (lf 66528306077753) (lf 136354475212896))) (node (node (lf 7674638256168252850316) (lf 136901614297269) (lf 136904298930329) (lf 3359035)) (node (lf 8117414157133615939724) (lf 1745101) (lf 15101305049) (lf 3441009)) (node (lf 58827026554891) (lf 14832738445) (lf 7584194637) (lf 1425454)) (node (lf 1080961229026328744) (lf 6241820755) (lf 208914994790492) (lf 1080961229026328744))) (node (node (lf 14295441557) (lf 11584834533905444192282) (lf 990912328639266970) (lf 3342661)) (node (lf 123705863938193) (lf 1646665) (lf 1612345848116297798) (lf 3449251)) (node (lf 3288702989) (lf 114363102478478) (lf 16175177905) (lf 123157516910646)) (node (lf 133603213631667) (lf 52232775721043) (lf 3293443) (lf 133603213631667)))) (node (node (node (lf 2885804043) (lf 31339772796967) (lf 53332287348821) (lf 3178789)) (node (lf 6789122479188201341064) (lf 4094009373) (lf 123709890977997) (lf 3244381)) (node (lf 127005875364007) (lf 50033081278475) (lf 66528037642281) (lf 1179664)) (node (lf 11142112670088899674126) (lf 132506252353743) (lf 66528306159669) (lf 131955757547606))) (node (node (lf 113811198713999) (lf 66524279136309) (lf 119311441764505) (lf 3522863)) (node (lf 119859250954395) (lf 4094042145) (lf 6376054863) (lf 3211625)) (node (lf 11879653513) (lf 6241787981) (lf 129207851638955) (lf 133051108442136)) (node (lf 7583703087) (lf 120410953392339) (lf 1693419988130267192) (lf 136354877866086))) (node (node (lf 1269909) (lf 136901614280857) (lf 1794139) (lf 3522875)) (node (lf 18143888220177) (lf 56629748359175) (lf 15101272225) (lf 3539313)) (node (lf 102816082665643) (lf 44535523139655) (lf 132507057873069) (lf 1753174)) (node (lf 63225878454323) (lf 5973385237) (lf 778303) (lf 63225878454323))) (node (node (lf 117108525703317) (lf 103366643826858) (lf 1810525) (lf 3359055)) (node (lf 160532187676712) (lf 5973352521) (lf 128108608643271) (lf 3219847)) (node (lf 12684992683) (lf 53331750412365) (lf 64329148424243) (lf 136351656640566)) (node (lf 3825639475) (lf 52232775720983) (lf 3449251) (lf 3825639475)))) (node (node (node (lf 5033517067) (lf 11437260579666835849238) (lf 53332287348761) (lf 3309861)) (node (lf 7969822190145161576584) (lf 103916332548252) (lf 123709890928797) (lf 3440993)) (node (lf 1384489) (lf 120410416455883) (lf 132506789404873) (lf 128652524994576)) (node (lf 97318524510351) (lf 123709085556881) (lf 8121131061) (lf 126458467762266))) (node (node (lf 1187857) (lf 66524279136297) (lf 136903762043081) (lf 3309875)) (node (lf 121506572230797) (lf 1441185969645944864) (lf 53332555735073) (lf 3441003)) (node (lf 15637749897) (lf 14027432139) (lf 129758144315562) (lf 113260167282716)) (node (lf 91882494582086001678942224) (lf 14698586323) (lf 16712114361) (lf 133057014022256))) (node (node (lf 1466519) (lf 1531963) (lf 12765570287955625000986) (lf 3440961)) (node (lf 6509830173) (lf 12027736546106405347334) (lf 194620672491619) (lf 3506547)) (node (lf 102266259734699) (lf 12322848423588720623630) (lf 131957301805228) (lf 1917034)) (node (lf 1378164162030895155) (lf 16443416787) (lf 1974497) (lf 1378164162030895155))) (node (node (lf 47832446984199) (lf 102816283967642) (lf 6241869909) (lf 3162451)) (node (lf 12081004712) (lf 14564270279) (lf 127558852821190) (lf 3441021)) (node (lf 11879686285) (lf 62128917192783) (lf 1666395641519685682) (lf 126456320278586)) (node (lf 7852204085) (lf 12617996333166656897094) (lf 3383707) (lf 7852204085))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd723e2c3c30815 0xb423e3c37f0962 0xbf41b747c9860a 0x1c2435547cb86e6) (w 0x1f3e384865a8f9b 0xdba3e8c05d04f1 0x1f5601b87d3871e 0x1ac42db85f90de1)) (q (w 0x19962fe86648faf 0x1f663b2842f0e4d 0x197c3edc6ef0dd9 0x1b3a3efc5b70fbb) (w 0xb023f0c6ed0dde 0x139427f47e3837a 0x1f9e22082d08fcb 0x1d9a3f4c7090c61))) (q (q (w 0x1a7a3b3c2a9054e 0x16d23f5c6ed0dde 0x1c1c2ec47ed8a16 0x1fc637487ef8bfe) (w 0x1a6a3f9c7090dd1 0x1c2438347f58e12 0x13243fbc5d90d36 0x1fee3e686e88ff3)) (q (w 0x1ff628587ed09de 0x1c5a327c7090c9d 0x187a3ffc7610712 0x200607b866d0d32) (w 0x17e435848038592 0x1fb2403c4f5100b 0x1f3c31848098fe2 0x1fce3f986428c63)))) (q (q (q (w 0x13c2405c32508d9 0x8cc115480d8fae 0x20460998528901f 0x1c1c409c7090d99) (w 0xe3c1ca82d0902b 0x20c0f8822a902f 0x163c27e82309033 0x1f2c176481b83e2)) (q (w 0x5740d5481d86e6 0x20860848194903f 0x1b32411c1ef0455 0x7bc13b48258fd2) (w 0x20a60db82c0904f 0x16e2415c7110bb1 0x20b620e87f18fe2 0x20be3a7815d0ea5))) (q (q (w 0x454282813d0451 0x1d6c25687589063 0x20d60a681969067 0x1da241bc74f0ea6) (w 0x15b23b4c2a9054a 0xe641b848398b66 0x18ee37a863a9077 0x20f607b81dd0c2e)) (q (w 0x149a41fc23d0435 0xaea420c30109f6 0x8342d548438512 0x167c14585d0908b) (w 0x6cc28b8568908f 0xbf418284108367 0x1aae40986aa9093 0x142c2dd87e10ad1))))) (q (q (q (q (w 0xe34168484b8a8e 0x19aa426c2fd05d6 0x124c16486970dce 0x1a5e08b85008927) (w 0x213e37d86fd0d39 0x1be2428c0ed0eb5 0xa9415f48538bfe 0x215e35186a090ab)) (q (w 0x216e26388598cc6 0x19ea33cc6d30cf1 0x18d631a867b8d46 0x197242ec5f70c8d) (w 0x1d6242fc6fb0dfa 0xaac3a948618966 0x2196384868e90c7 0x194232ac5fb0ca9))) (q (q (w 0x195434a46518dfa 0x2bc058877a8cab 0x21a643286f890cf 0xdaa435c39105a1) (w 0x125c435486d85ce 0x1c3638685d890d7 0x18ca3f3c4370fcd 0xe2c168486f8bf2)) (q (w 0x1d5425b875690e3 0x190e384864290e7 0x196a3eec7dd0b71 0x21de10f88758c86) (w 0x192a43cc1d104d5 0x1bbc344464b8bf6 0x1a1638486848d13 0x16e4201887b8dd2)))) (q (q (q (w 0x18cc369870e90fb 0x21fe0cc86338bb2 0x8c231bc5fd0c6d 0x1bf437d4881822e) (w 0x1dbc11e87ae9107 0x17ec35084c68edf 0x77c2f6863c8bf7 0x19a416445ed8c3a)) (q (w 0x3dc2f986208c3b 0xb240fe88008be7 0x9ec031827683fb 0x1d4231ec1570c43) (w 0x12bc3ad4801854e 0x221e1e2840e910b 0x14fa444c15d0349 0x213c265488b82ba))) (q (q (w 0x223637485b88997 0x19da447c4e50a75 0x1bf434846778e12 0x163a343c6870d23) (w 0xe41b8489189ca 0x218643087569127 0x6aa44ac1170a09 0x1f3c3834897822e)) (q (w 0xa543e7c5d9057e 0x226e154874e9133 0x1d5a44ec50b09e5 0x13743af4885910a) (w 0x103a450c763113f 0x229621b88a38776 0x8aa388c6a30e21 0x1b42453c08303da)))))) (q (q (q (q (q (w 0x120c3ce48a98bf2 0x61429f47458e8a 0x1c2435d48ab82ee 0x9b2457c6e9115b) (w 0x15a2458c28f029a 0x1bbc36e4825904a 0x204e40986ba8dbb 0x196c384c7090db1)) (q (w 0x3e407e825a9167 0x22de42f82bc916b 0x22ee14a88b98ba6 0x22f62eb80df091a) (w 0x14b445fc8ad0df1 0x230e38486cc9183 0x231636d86fd0c89 0x15f42e988530db1))) (q (q (w 0x16ea429c1d9051e 0x193c37448c78dd2 0x174c2fb86fe9193 0x82413c46ed8dda) (w 0x220c37548cb8406 0x233e2db85cf119b 0x3fa468c17501fd 0x5dc0b048d3826a)) (q (w 0x178a46ac27904fe 0xc30b88d78dea 0x51c0a788d981ee 0x237621785b891b7) (w 0x9e246fc5930ec9 0x1bf436d48e18502 0x15f4462821c91c7 0xfdc10e48c58bae)))) (q (q (q (w 0x17d437486450b72 0x175c36c86db0bfe 0x8743f985b887ef 0xfdc2bf83fb07de) (w 0x5340cd43f78bae 0x1b6c37e86ac87f7 0xc2e18580108beb 0xafa36cc23d0f79)) (q (w 0xa36dc1970c62 0x14ba2f1c5e50bc6 0x15fa2f2c5ff0d76 0x5d40b146bb8b26) (w 0x1ce23f9c1ab0352 0x1d3a472c23b047a 0x90439348e78356 0x23ae2a3876091d3))) (q (q (w 0x195a476c39305a1 0xa3c2e945fd8bfa 0x90446e4657891a 0x23be08484f491bb) (w 0x1922478c64f0df1 0x164c1fb48f38bf2 0x23de28585ba91eb 0x1d522fcc5f90cc1)) (q (w 0xc9447cc75b0962 0x17e436848fb9066 0x1b4641281968bf3 0x209605a83c508e9) (w 0x21d615e88750439 0x10363f380850819 0x1b0247ec0b508e1 0x1b4e32986c18da6))))) (q (q (q (q (w 0x23fe0bb817d034d 0x1ac2480c12d034d 0x13d410d86b191e6 0x1b4c13648f38bae) (w 0x1bf435e49038a62 0x14ba322c6450d7b 0x9a2369c26d0da6 0x191c10d49058bfa)) (q (w 0x19fa2fbc1d10bee 0x19ca323c6690dea 0x125443546738dea 0x1f8e2eb87e28cff) (w 0x21ae18183010281 0x6dc3b581b50e41 0x151c2ea47218316 0x241e0a1827e8ed7))) (q (q (w 0x103c170843305a1 0xb8420849098826 0x83412e490b8872 0x243e2a3856a921b) (w 0xb42357c6ef0d5d 0xf8416846ef892e 0xd1c424840f1223 0x244e170836a9093)) (q (w 0xb4248ac05d08e1 0xb4248bc4330872 0x164c446444b8896 0x246607c825c911b) (w 0x1bba48dc3dd05a1 0x108c2dc46ef892a 0x1b4e2eb86d2923b 0x1ac627986b1043d)))) (q (q (q (w 0x14c2460c8c10ba9 0xe44438491f8d82 0x2486097811a90e3 0x249611889238456) (w 0x17fe2ff86f90ba9 0xb2400188d70cd1 0x235e0e988d88cd3 0x1b4a493c20f0b55)) (q (w 0x136c2c446d3829a 0x24ae0f782309253 0x129a496c1ef04fd 0x1b52252c4a5059e) (w 0x4bc07f44a78d46 0x24be1e1840e8dab 0x11c4498c3e50b0d 0xc941b54933877a))) (q (q (w 0x17b62f680f6926b 0x11c249bc3e30b55 0x163a49cc4750682 0x13f4274493b83de) (w 0x24fe0f1822a927b 0x13124a0c5930fe1 0x1a4438547f78fee 0x25162ec845d1287)) (q (w 0x19a24a3c4ad08fa 0x11b24a4c311062e 0xa5415e494b8652 0x1f763ee82bc929b) (w 0x17fe22e85ff0d1d 0x4a347c5470a59 0x111c168494f8606 0x11142254951889a))))))) (q (q (q (q (q (q (w 0x81c1078276888b 0x254e00980528897 0x11824aac2e70825 0x24040d5495788fa) (w 0x129e25386a09203 0x1622350c31f0fa5 0xe1c2b3495983de 0x7442c5495b8a1a)) (q (w 0x192e325868a92bb 0x14024aec59112b9 0x13224afc1150a42 0x4b408d496186f6) (w 0x1764388868a92c7 0x259638585d88e23 0x1fda4b3c17b02bd 0x11f43fb4969891a))) (q (q (w 0x1bec37e870a92d7 0x1bf62e786fb8bb2 0x1742337c66f0591 0x5ec2a1470b8df2) (w 0x1fd4261496d8abe 0x1aac27747078e0e 0x1a8c34546ab8ace 0x1fd62fe87128d17)) (q (w 0x2532137c5d904de 0x19324b7c6a50cca 0x874389864d8cce 0x1f412086678bb2) (w 0x25ce147826a92e3 0x102a4bac2eb0815 0xbb41b54977882a 0x25ee1bf856a92f3)))) (q (q (q (w 0x8a24bec1f302bd 0x20542ec497f8236 0x260612980fe902b 0x8aa4c1c50b09dd) (w 0x454280498580c2 0x19ac16449878a4a 0x262617484fe8cd7 0x204627f88110a0d)) (q (w 0x21c44c5c32112f1 0x125c236498d85a2 0x19b4164498f8646 0x264626d85868cdb) (w 0x161c2c782070b55 0x1c1e38385d89327 0x1a52164c6470591 0x1fd42ec46478d46))) (q (q (w 0x1fd603b83ea8d2b 0x14e24b7c96f0989 0x1a541354995864e 0x136c3eb84ee8d2b) (w 0x250c22f49978b22 0x125440549438bb2 0x266e16c87c69333 0x2676138817702bd)) (q (w 0x174a4cfc2e70815 0x248411849a191e2 0x2696193853e9347 0x22924d3c3e5124d) (w 0x12b44ab48a5810a 0x210e152884292af 0x20da41fc2a7107d 0x12b44b548378ed2))))) (q (q (q (q (w 0x17be2f7800292d7 0xa2f8c5f10005 0x17a400145e78bce 0xe2f580028bd3) (w 0x3da2f5c61701ed 0x186c07b46178c32 0x3de30f80f68c33 0x176230dc7130bb1)) (q (w 0x1a8c30645d98e1e 0x187e37a86708c1b 0x18a2311c6f50c45 0x1bdc2f346298dea) (w 0x185e37b86168bcf 0x18622f4c6e70bd1 0x1b9c33546198dce 0xe36580028cd7))) (q (q (w 0x182a302c6990c09 0x1a64309460b8d32 0x19c634c86808c27 0x19b22f7c6990bdd) (w 0x196430a466d8d32 0x18be32c862e8c2b 0x17c2320c6590c81 0x4cc42045f18cb2)) (q (w 0x1a0615688b08cb3 0x1a6621084190cd9 0x3fa351c2d306d5 0x29c4b946cb8b4a) (w 0x1bd617b88028dcf 0x1bde28885131005 0x2352387c0611249 0x1fbc32d471380ca)))) (q (q (q (w 0x22c640a856a9083 0x18fa4b9c5f90ad5 0x21ec20049a98bde 0x193410e487b8b72) (w 0x24c61ee89309357 0x26b62c483df0b1d 0x17ca4d7c32b06d5 0x21a423049b18526)) (q (w 0x120c05385d510d3 0xeac4c849b3851e 0x26d62f886a89323 0xb024b9c973057d) (w 0xeac2c549b79082 0x26ee0a488029373 0x22c2494c1d11251 0xeac23848b18a8e))) (q (q (w 0x26fe1e38412937b 0x174a4e0c6650579 0x1f443d49c38df2 0x151c18a85fe90f7) (w 0x271642082bc8bff 0x271e38286650585 0x174c373857708bd 0x27260bd855e8aef)) (q (w 0x21ea4e5c96d0a71 0x1bb42dc487b8482 0x164c24182950ddb 0x154c33686c8939b) (w 0x14624e7c1730d93 0x1a3a4e8c6170d6e 0x164c26e87ed115e 0x274e02e840e915f)))))) (q (q (q (q (q (w 0x27562a8854f1005 0x1f724ebc4eb1021 0x159a4ecc24b0512 0x151c2b349db902a) (w 0x277e2fe86e693bb 0x27861d5830f08d9 0x15da4e5c3251395 0x15b22bbc483014e)) (q (w 0x1c3a2fcc2c10bf2 0xb241d9470f80ce 0x251618a894493c7 0x1c1a4f2c8570985) (w 0x4ac28c470786fe 0x27a607282bc93cf 0x173a4f5c8830b9d 0xeac20549ed8a8e))) (q (q (w 0x27be3e3845d05a6 0x27c620880610815 0x13fa2a9c6c70aa5 0x13fa363c2e50a3e) (w 0x19c435349f385ca 0x14e21d9c4e10766 0xccc1ae49f589ca 0x142f849f7866e)) (q (w 0x27e61b0835d0032 0x1a0a4fdc3b507fd 0xffc20183b513f2 0x16d44f385b8876b) (w 0x279e10c81da8d07 0x27e62aa83230a71 0xd841ae80190639 0xc7616984108033)))) (q (q (q (w 0x27f619e83330a59 0x13124ffc5f30d71 0x28062e9884f909e 0x5024f6c59313d9) (w 0xc042804141801a 0xd044ca4a038a0e 0xb02502c4e513ea 0x1ac0344a078cb6)) (q (w 0x282e03284729413 0x283624b8323131e 0x11c42c580a310f1 0x6ec124884290f3) (w 0xa244208854941f 0x284e16c83fe9423 0x1c4a50ac5b10ba5 0x6ec15d471380ce))) (q (q (w 0x167c2ce89d50492 0x159a50bc5d50ba6 0x286e1bc8a198a9e 0x8a250ec2e513e1) (w 0x1540504a1f83de 0x126c1684a21813e 0xd344e44a23893a 0x54a4e4c5390a86)) (q (w 0x1872512c6190c56 0x20aa513c0190ce6 0x46428045fb8bf6 0x28ae2aa85389453) (w 0x10d621f843505a1 0x14e42a1855902bd 0x28b629184fe887f 0x130a4f9c52313e5))))) (q (q (q (q (w 0x2622517c485082e 0xb424c4c4ff05fe 0x1f22518c4510892 0x11b23e4c3e1068e) (w 0x96407f4a0b9416 0x28d614482bc9467 0x215251bc0b108e1 0x1b742bd4a398512)) (q (w 0x142427f4a3b8e1a 0x28fe0f68230947b 0x27a2d4c20f0b51 0x290e12c8a41801a) (w 0x1502522c4db0a75 0x78407f4541861e 0x1c441d88a12948f 0x284e1e4858e8e23))) (q (q (w 0x27be33b886513dd 0x29261a6834308d9 0x9e2525c34705a1 0xdfc4ee4a4d83de) (w 0x16940f4858a93bb 0x29460338588949f 0x7bc4bf4a538b0e 0x27ce27289f292ff)) (q (w 0x15da351c30f0d45 0x1a8c22e4577851e 0x2956342886507fe 0x13fa52bc9c91415) (w 0xbfc4bc4a5985ce 0xf6c4054a5b86d6 0x297e18f8a0a94bb 0x6fe0df86170c71)))) (q (q (q (w 0xc6e30e86730635 0xc9452b4639803a 0x295e10782788ce7 0x11ca519c2571465) (w 0x7542be4a619446 0x2c16f4a638b36 0x27c216fc40107fe 0xf8452e4a6585c2)) (q (w 0x299e171836a94bb 0x1a2515c3211455 0x164c2e9406f80de 0x29ae1b2846c94d3) (w 0x17ca3f5c7eb0989 0x13c2536c1b90376 0x16da537c513020a 0xec452a4a71842e))) (q (q (w 0x29ce0fb883c94ab 0x168253ac3c105a1 0x2442371c66d0dc6 0x14242824a778682) (w 0x162c031847094f3 0x20ac323846094f7 0x8041ea86e294fb 0xf1c044840e94ff)) (q (w 0x2a0e2d185869503 0x29fe2ea8a7f0b9d 0x2a161e480b508e9 0xdaa3e9c3210fa5) (w 0xe344764a878642 0x2a261e3840e91db 0x15c24c5c2cb1315 0x16442c54a8b8a8a)))))))) (q (q (q (q (q (q (q (w 0x2a3e0f9827e951b 0x7bc2c588450455 0x246e1a0891a9523 0x2a4e26d81430a65) (w 0x21d254ac2f909dd 0xf2451b487583b2 0x2a66030899e952f 0x255254dc2e70822)) (q (w 0x204254ec06500ba 0x28b254fc4ff0612 0x4b408c4a2d85c6 0x2a8e1d884009543) (w 0x1f72552c3b107fd 0xf1c2054aa78b26 0x7cc13c4aa985c2 0x117434384049557))) (q (q (w 0x2abe170840a955b 0x76c320c6410cdd 0x2ace2fe826c9563 0x1bb255ac64d043d) (w 0x50c2974ab78b26 0xc2409c85289573 0x167c2ce89d49577 0x2afe2728810957b)) (q (w 0x2b062f5862902a9 0x5bc19d83d703f9 0x2ee05e80bb024e 0x11d205ec43d0821) (w 0x12344b7416f8792 0xcee125877683fb 0x28e21ebc15d04fd 0x175242dc47d10b6)))) (q (q (q (w 0x145c4ea496f851e 0xa6407f4ac38a2a 0xaf2563c29b158b 0x174a564c2450522) (w 0x2b2e14882bd03fe 0x2b360d781b10bd5 0x127e250849f05a1 0x2b3e0d781b101ed)) (q (w 0x9fa568c3210fa9 0x2a82569c27b040a 0x18c2c541a18342 0xf8c1ed8a7a9543) (w 0x255253dc9af07c2 0x11542298085078e 0x11561678a7a88a7 0x136c51e445388a6))) (q (q (w 0xf8c1ed8586947b 0x2b561448a6894f7 0x29ea56bc15d04f5 0x4740d54ad989ca) (w 0x7ac2c64adb9202 0x2b7e089850095bb 0xffa570c33f0655 0xc9a343c4630d0e)) (q (w 0x2b8e2a1853b0686 0x253a572c0af0199 0x253e026804f026e 0x13ca572c07115c9) (w 0x34a3fdc5bb0ff6 0x472573c0cf00ae 0x13944b64ae98266 0x16942c4496d93ea))))) (q (q (q (q (w 0x26443474aeb83d2 0x2bb608981a49323 0x1d3a577c2e305a1 0x4040848af18fe6) (w 0x104c169836911e6 0x11ac47c888500ba 0x23ec3af84dd1066 0x1d9412081d904be)) (q (w 0xc7c3f38727086a 0x23ce442883311f2 0x11a447988fd0ea5 0x163a479c83308d6) (w 0x139c479876300c6 0x20cc23588fb09da 0x23cc54e875c91e7 0x2212479c8f9110a))) (q (q (w 0x29aa579c8f9153a 0x11d2535c4131092 0xedc5358af580ba 0x221447c883305a2) (w 0x102c3e4891495ef 0x23e45358af706ca 0x20cc44282d1076e 0x29ae47c838f072a)) (q (w 0x1aaa57bc05d08dd 0x137446f87fd0976 0x20ca25dc7650a16 0x1aae442840f15ea) (w 0xb4435583e108d9 0xa3c39d46ab9066 0x20ca57dc0b115f3 0xa3c3694afd88da)))) (q (q (q (w 0x18c3a9858f1142 0x14ac0518833016a 0x1a04478876a8da7 0x139c36948f1851e) (w 0x1b4e3ae852b0a8e 0xa3c13685911341 0x2d403187530b16 0x272429f84e90286)) (q (w 0x11d405186d30ebe 0x11dc511834d0e76 0x1aac3ea874f15fa 0x1d8443688330bae) (w 0x244c44288f914d6 0x1aae53588f9110a 0x15c2369c4751065 0x65c27781ad0a12))) (q (q (w 0x163c43788051142 0x53434084e70ca6 0x194e3ae85d70a56 0x164432786f90cad) (w 0x13a40a1858b04da 0x1d7c21f86578a7e 0xf84168834d0ca6 0x1d4c39d828f08da)) (q (w 0x2d403180b1081e 0x1d3c36980a300ba 0xb4c170802b006e 0xf14355836b06de) (w 0x21b43ad88330bae 0x10fe4428a6b11f2 0x237c11582331179 0x10d447987630ea2)))))) (q (q (q (q (q (w 0x103c2c7873b0ca7 0x1d6c02e80630162 0x23ec17384e7078a 0x2214535831f06e2) (w 0x1a0647c8833087e 0x1d9446f82411179 0x103c04487510bb6 0x11c451183e10e76)) (q (w 0x1d8c45287270eb6 0x139c18f82d11266 0xb8434082e711f6 0x10fc53583c506e2) (w 0x1a06419888511f2 0x1aae16883e108e1 0x3ec2d546d3863e 0x141427581190b16))) (q (q (w 0x1ba446e48bd89fe 0x1d8c32188df11bb 0x139c084858f043e 0xb3418488bd0eba) (w 0x23ec3ad85d70da6 0x17403c80370e9e 0x10d43b2824100be 0xc7c20687270816)) (q (w 0xda420980890ea2 0x10fc44283c50d02 0x1d8a206c8f91066 0x22444246818b1e) (w 0x104c47987510da7 0x1d8a479c8850816 0x103c2c784350976 0xf142a3805d00c6)))) (q (q (q (w 0x244e14a873a8977 0x11c423b8a231182 0xf1425d89331142 0xb843ae84e705a2) (w 0x1d6c44282d305ce 0x23e4419831f061e 0x1d7c20687610a8e 0x1a0225dc43f11f6)) (q (w 0x10d402f8765115e 0xf142058413082a 0xc3c44284ed09ce 0x1d7c47c8833063e) (w 0x10343b0843f11f6 0xc2445e49a18976 0x2a7c275845508a6 0x104c21a86d300be))) (q (q (w 0xdc401b83c51536 0x114e41988f9110a 0x12ec22989a10eb9 0x10fc47d831f081a) (w 0x103641988f914d6 0xa2421fc2790ea5 0x163c3b18aa70502 0x105427385d711e6)) (q (w 0x1c9c07184350eca 0x1c5c442840b0fce 0x17c1b5875b081a 0x104c36987510482) (w 0x10d43b287e70e4e 0x114e47c88850816 0x11c222acaf71065 0x114c3e4845511e6))))) (q (q (q (q (w 0x102c20984ed1066 0x1f2422a4453910a 0x104c229831f06d6 0x20cc47c88850816) (w 0xe24265876a88a7 0x2a9c407875088ab 0x176c3b288df10a6 0x1d8c45084550ec2)) (q (w 0x18c3a9858f051e 0x139c3af85d7016a 0x1cec06e847709da 0x23e422982e11446) (w 0x1c5c3ad8833110a 0x102457e8475081a 0x22142298833082a 0x37457a840e81bb))) (q (q (w 0x10fa06ec8851066 0x151c4608281051e 0x90445d44098ec2 0x10242ed876511be) (w 0x2284369805f0ea2 0x24c439d840f0ec6 0x11dc2348a2307c2 0x13b4273875f0bae)) (q (w 0x229439380e3061e 0x374170831f05a2 0x23e444284531066 0x10263ad840d0e2e) (w 0x1cec20789ad0ca5 0x11c4058805d00c6 0x13b4273875b0812 0x374170831f05a2)))) (q (q (q (w 0x23e444284531066 0x10260d4874e81bb 0xdaa206c8c30acd 0x17d42bd43938726) (w 0x22141e280dc887f 0xf1444240dd9066 0x1f2420544539066 0x14e222ac80b126a)) (q (w 0xa3c1688a490cae 0x18c207875307c2 0x288c39d805d016a 0x11d4051845505c2) (w 0x37447d84531016 0x20cc47c88850bae 0x2a7a06ec4ed0eb6 0x13ac21a82d10d8e))) (q (q (w 0x1d7417388fb063e 0xedc1e188f901ba 0x2ad2229c833110a 0x16d43a886f30482) (w 0x237c39380790da6 0x10d43f389550eca 0x4044f8841508a6 0x13ac27f85070a12)) (q (w 0x1d7417385d70ec6 0xc7c47d888501ba 0x2372229c8f91066 0x87c2c586430b22) (w 0xc24282810100be 0xf843a882d10482 0x1e436987650e4e 0x23cc21a87e708e2))))))) (q (q (q (q (q (q (w 0x114c1e187c512aa 0x1d6c41985d7063e 0x23e406e875d05ce 0xf142374453910a) (w 0x21b441989f10f92 0x2bcc47c888505ce 0x37606e875d08a6 0xa8a229c18d0a5d)) (q (w 0x21dc1604455840a 0x11cc1ee8a4a8977 0x2b841b844cb88ea 0x194e2a685d08beb) (w 0x104c20782ff05d5 0x16da363c3c50caf 0xf0c2c746d38fb6 0x1aae49c86aa9067))) (q (q (w 0x12ea429c117045d 0x4cc08c44bb8476 0x14ca08cc4ff0a0e 0x259c29c487789b6) (w 0xc2428248858a86 0x230e1738506917b 0x132a46ec2d309e9 0x132e1b9836f05fa)) (q (w 0x150a479c2e505a1 0x13742bd48f9864a 0xc3c2a2853e91f7 0x268631485ea92cf) (w 0x652525c8e30afd 0x76410d4a6b8c6e 0x18c63188194956b 0x13d429986bd0d59)))) (q (q (q (w 0x29a446685b695c3 0x2bd60c2855e95e7 0x16da18ec4150639 0xb943554af78b26) (w 0x1b6a355c413081e 0x76447a46db8502 0x233646685d095fb 0x9a257fc0610b15)) (q (w 0xa2e15581d30516 0x1742155c2e31179 0xbfc17648bd8a8e 0x2c0e2c887dc9603) (w 0x150a582c4dd0af9 0x1b42583c53b0686 0xbc38b46d1836e 0xe0c2b64b098eaa))) (q (q (w 0x2c3623e87589617 0x14ea587c48d0989 0xdfc1af4b118aae 0x2c5606f873a9627) (w 0x2c1c29d8af504f5 0x2416482861a95eb 0x17bc3164b178512 0x1d4258dc1511633)) (q (w 0x18f407f486390c6 0x26941b384d8963b 0xb3c1f183e51116 0x24ec548858b09ce) (w 0x1d8c46f8af2934b 0x1d842f0850b134a 0xa943a988011136 0x1d5a4d2c75d0eca))))) (q (q (q (q (w 0x2a4620a841d081e 0x27343768a8d0ec5 0xfc427946ed8906 0x196c43287cd08be) (w 0x3c438b81bd0586 0x1d844d2850b01aa 0x103c3ad87570bbe 0x120c37684151522)) (q (w 0x28c05a80650eb2 0x894111875d04fe 0x1cec0d28101022e 0x23fc14d8177030a) (w 0x175c58e80ff0502 0x944126889b0466 0x9543b282a50ea6 0x18f43a942c39002))) (q (q (w 0x3fc0be889b054a 0x2004128824d0586 0xfc60ab80fe8587 0x36c24189c70ed5) (w 0x21a43b546ed852a 0x16da4d2c5d7062a 0x16243b148cd919a 0x16244d68844938f)) (q (w 0x164443485d2939b 0x1fac2dc48698906 0x2a3650182e88fd7 0x692579c20904ed) (w 0x9ea58fc135025e 0x2bca590c15711fe 0x1aa42704af38406 0xd72592c5f31647)))) (q (q (q (w 0xf1c32b4b27862a 0x11d449c83289653 0x2cb61dd82d09657 0x1d0a597c7090afd) (w 0x1e3a598c47d091a 0x164c3914b338b26 0x2cde2eb87ea966b 0xa23b8c4dd0ee1)) (q (w 0x2ce602580510696 0x163c37c88a10bc9 0x1d7c27385470ed6 0x17c13f83d70286) (w 0x17963ae805d00c2 0x2b8a013c34f004d 0x5742a1434f82ba 0x26e62c889b895c7))) (q (q (w 0x12a259dcb1f01fd 0x1d1259ec2cb059a 0x19c13c47459662 0x2d0605a8475167f) (w 0x2d0e18783150eb2 0x2aac5a2c0650b15 0x2d261c4875a968f 0x2d2e1cf83a305a1)) (q (w 0x71c5a6c1c301fd 0x2d460c2863c969f 0x2d42c588690eb1 0xa6c05180650e76) (w 0x7bc13b827f0502 0x2d4e0ac8b1090d3 0x49c0fd83370de9 0x17442e7856702da)))))) (q (q (q (q (q (w 0x13c43ae46f58ad2 0x2d5e1bf84c696ab 0x2d6607c8163163d 0x6dc5adc50b0ad1) (w 0x2d7e007809896bb 0x21ca4f3c1f713cd 0x161c3b14b618826 0x1a3631b868c96c7)) (q (w 0x1d725b2c3150eb1 0xc542304b679142 0xe961d282d096d3 0x13ba5b5c0b308e1) (w 0x5643a7443f887e 0x2dbe17589f096db 0x7724edc54713b5 0x189c31f810f01ea))) (q (q (w 0x65c13480070bde 0x196c3f4864f032a 0x9b207ac14d0576 0x1fa43278197002a) (w 0x53415d80f50cb6 0x7760a6852e81eb 0x264a1c6c38d150d 0x221231fc4e515b2)) (q (w 0x7cc07f864f8226 0x13942c3858f0b4a 0x6dc06a86da95b3 0x1d3c02980651556) (w 0x4c40158039110a 0xdbc400812d0226 0x27d4280834906a2 0xc8429289870ec2)))) (q (q (q (w 0x169416880ff1456 0x139452884e50b46 0x29d236dc14305c6 0x1b6c0bd89f50642) (w 0x2c1c53a46db85c6 0x1b6e17184e50db6 0x3fc4c3c5250a01 0x27d42ac8a2b95b2)) (q (w 0x168c2d282d10642 0xb8c27286db0b0e 0x106421086388db7 0x21941ff845d08be) (w 0x120c2e786f90d0a 0x1d6443080d10e76 0xeac3ab83c900ca 0x294c2c885ab041e))) (q (q (w 0xd341a8899300b6 0xcbc19089f50a8a 0xd54272852b059e 0x193c28046398eca) (w 0x5ec0f980ff0a42 0x13944fa854312da 0x1b9c46485b48c9f 0x344514873b0a12)) (q (w 0x57c4ce80f902f2 0x5e6431875303a2 0x2d3c07f85210ae1 0x5e629a817916a6) (w 0x14043268101107d 0x3fc2e785210e0a 0x5e429d8b110a8a 0x177c3ad847d083a))))) (q (q (q (q (w 0x1cea0bcc75103a2 0x26cc0c3818501a2 0x28a2373c5450abe 0x232607c81590a52) (w 0x44c28081390351 0x223c46480ff02be 0x18c3a981790dce 0xda41b281f303e2)) (q (w 0x1d64430864f061e 0x202c2c885a707d2 0x24c44d683c10b0e 0x1b6c3b2863905a2) (w 0x139417382e30eae 0x23a42db417985a6 0x1fbc31f86e9013a 0x16440bc8755096a))) (q (q (w 0xfa63b284e50b0e 0xba41f486ab0eb1 0x280c284813d027e 0x3fc0af81130a02) (w 0x264a1f4c17909ca 0xba43558327059e 0x3e40ac8a290602 0x17c3a8886307d2)) (q (w 0x7ac0f8806300b2 0xc060bc84e500ce 0xc021f4c0d115f1 0xf244ca430183e6) (w 0x163c1e382e90596 0x5e427285350602 0x18e61e483268603 0x264a31ac6350331)))) (q (q (q (w 0x2c1c0bc82cd0c72 0xba231fc4e50602 0xef4031805f0d56 0x18fc16889ad02f2) (w 0xc9c2728301160e 0x5e42728301160e 0x161c2d3864e8603 0x139416789ad0772)) (q (w 0xc0427283c71326 0x1d6a180c17905d2 0xf244c9463f8bbe 0x1b6e211887a8c9f) (w 0x108c43d822b0ea1 0x18402d809d0e4e 0x264c42283ab00ce 0x1d5c4398a530b22))) (q (q (w 0xb3417f82e50606 0x5e427287650602 0x18e42ed896c8603 0xba418081790596) (w 0x28aa31cc179078e 0xc0427289f502f6 0x1404089897c8dcf 0xc0427280ff0a4a)) (q (w 0x223e0f88a2890f7 0x1f1c39d89df0cf9 0x18c02c875b01a2 0x7443aa82d30bba) (w 0x56c0ac87530ed2 0x176c3b0887b02ee 0xc8c1a083450eb2 0xb4458386e7061e))))))))) (q (q (q (q (q (q (q (q (w 0xc042d285a302f2 0xfa2068c4e50b1e 0x1be42e785d108ee 0x1fbc2a28187030a) (w 0x3e444781590a76 0x176c2af43e989ca 0x218c1f4887b0a76 0x7c403180590ea6)) (q (w 0x148c172887303e6 0x18e42c780d10596 0x5e427285910b4a 0x3462728a530602) (w 0x5e62aa851f05a1 0x5e429482cb12d9 0xfa62d28a528603 0xfa452985a70601))) (q (q (w 0x4cc0bd853501fe 0x3443f284e50a0e 0xc06115811882f7 0x8342d3899300c2) (w 0x3441f48a53040e 0x2144066451f89ca 0x29c23b847d0e76 0x16da29ac46308ba)) (q (w 0x14d434987db047a 0x1d5c43086db0e4e 0xf241e380650eb2 0x1d4428f818b105e) (w 0x264c1d580610456 0x81c107820d0422 0x294c3b285910b4e 0x1f9428484e507d2)))) (q (q (q (w 0x5ec4fa830f01a2 0x16ac2e0830082f7 0x3fc0ac83df0b0a 0x1843f2813302f6) (w 0x162427280d10a0e 0x462103c4e500ce 0x81c2c7421183e2 0x5ec07f81590422)) (q (w 0x1f9427285070266 0x7ac4d6417b81a2 0x4cc588817901fe 0x14ec06887e50a0e) (w 0x2afa0bcc4e502f6 0xb42103c2cd0b46 0x161c10389930a46 0x2c1c06887e500ce))) (q (q (w 0x81e0bc84e502f6 0x148c2d580fd0abd 0x81c2c489ad05a2 0x5ec29d8b0702f2) (w 0x34627280d10fca 0xdba0bcc32506dd 0xa820bdc399006e 0x26da103c29f01fa)) (q (w 0x1762108c0e50476 0x2ab214fc4dd100e 0x29c53e42a18762 0x108c39842ad855a) (w 0x107c3d74301883a 0x1cba180c3010e72 0xc043cd8791085e 0xf7e36685668603))))) (q (q (q (q (w 0x8a21f4c4e70b1d 0x148e117851f80be 0x4229ac11101fd 0x10743ab4555860e) (w 0x170606887628b0b 0x4ce09c81330351 0x18e6165832b0f95 0x19f6273811301fd)) (q (w 0x1a4e23b84710e89 0x1d6a36dc3030021 0x282373c71701ce 0xf942d4472f80ea) (w 0x1cc614c8ae48b53 0x28ba3c8c4b31545 0x12d438844af895e 0x1b4615486d08e23))) (q (q (w 0x1a1a3d7c4ad10b5 0xa9450846878966 0x12ee15384ba8fcb 0x842403c2a5162d) (w 0x12cc5524211854e 0x216e2588b1290a3 0x2d1a431c4b116ad 0x12c4383487b83e6)) (q (w 0x223e25a89448e0f 0xa82376c1bd0dd9 0x12cc52a42a18966 0x2326234832a8967) (w 0x23a64d685ab0b11 0x132a4a2c4dd09e1 0x13ec574497d864a 0x26ce16c84f2933b)))) (q (q (q (w 0x277e34e88830ed5 0x27d62808a030a51 0x14ea508c3150ebd 0x27fc28d4a2982be) (w 0x28ae0f182288a37 0x1d72517c8510eb1 0x294616982d9112a 0x295629d8b070abd)) (q (w 0x29d63da850b0f85 0x29f63d8850b0f79 0x1e62546ca8d0a0d 0xc542994aa38b26) (w 0x16362c8858c954b 0x692556c15d0c41 0xd0c2ae4abf82b2 0x2b66043822a8687))) (q (q (w 0x139a572c1ef1399 0x7bc50f88e9022a 0x2c46250891695f3 0x23f2589c5930eed) (w 0x16da58bc0b5167e 0xc3044b3f8a16 0x277e4ef88628c13 0x1daa5a3c0b308e5)) (q (w 0x162c3b14b57852a 0x2dce0e481a696e3 0x9fa5bac8270ec5 0x2de61158b7780ba) (w 0x8a25bdca6d0cdd 0x2df607f8a47049e 0x1d825bfc5dd0eb5 0xb4c43e4b818bb6)))))) (q (q (q (q (q (w 0x4f43b288950846 0x164427380ff04a6 0x1d5c2c5858f1196 0x1e4044806100ba) (w 0x20042eb81ef1256 0x1d4c44d815702ba 0xb0c3938233054a 0x8c402e88ca90fb)) (q (w 0x20040ab80ff148e 0x2e0e44d82a50ea6 0x1ba45c2c8df0b71 0x2ada5c3c7650d0a) (w 0x9e4140847108ee 0x108c5c387910eb2 0x18402e80790eae 0x8cc0f68a3f0112))) (q (q (w 0x20043b182c30e4e 0x1d9443e82a50ea6 0xa945a18752956f 0x1d941198b849687) (w 0x76c2ca8640970b 0x76e15285810af6 0x2d0c2cac3730ea9 0x13d429982d3061e)) (q (w 0x2e1437487cd115a 0x4440d180ff0412 0x55c0a18ab70202 0xa943a9815d0ebe) (w 0x1d72320c8011136 0x13ac40086410d2e 0xa943a9815d0ae6 0x1f345aa46419136)))) (q (q (q (w 0x2e0c3748101022e 0x2004284813d0b76 0x2d0e3b282331136 0x3fc273820d0b11) (w 0x7bc43e8111022e 0x226c0ab815d1002 0x190243ec2a50ea6 0x44407f824f1686)) (q (w 0x45c3ae88a102ae 0xa943a9815d1002 0x76a320c5731136 0x1d64356831311c6) (w 0xeac1e284f515c2 0x10c4208840f05a6 0x22843b28641082a 0x3fc3ae81f5049e))) (q (q (w 0x4040888117044a 0x1d7c0ab8143054e 0x226c152875302ba 0x20042b982c30e4e) (w 0x2df20facab703b7 0x76c0fa831384a6 0x1d4c44d81571002 0xc4c3a941db854a)) (q (w 0x55c4008ab7054a 0x7d644d82a50ea6 0xb4c528830f0b29 0x1f3445684f50a66) (w 0x108c5a18b850dd2 0x1d7412788a10eca 0x44408b81a301fe 0x50c40081f50202))))) (q (q (q (q (w 0x1d4c0ae875f02ae 0xb0c393889b054a 0x76e0ed87570ae6 0x24420fac4830e75) (w 0xc4e207841305fe 0x26922cac0b30e75 0x2d43ac46418906 0x1d4c05186411223)) (q (w 0x1cec140827f054a 0x190615287530536 0x1bb43ac80b504fd 0x19043aa80370e2e) (w 0xa6c39d889b02ae 0x13a2320c2a50ea6 0x22ac29d830f10d2 0x69408b81850bae))) (q (q (w 0xa943a9815702fa 0x1d7c3208b808ddb 0x23fc0d282230dda 0x3fc12e815702fa) (w 0x8cc15287530412 0x2c72320c89b0586 0x226c152875301fa 0x17411846ed8c82)) (q (w 0x76e0ed876290d3 0x1d4c0ae84e715ca 0x21a2455c89b054a 0x9e44558869822e) (w 0x226c152875304ee 0x269621187909157 0x291c07f824f1155 0xa943a986410dda)))) (q (q (q (w 0x69443e81da8c83 0x190444d8135025e 0x2d9c2be41db9002 0x1d4c0f68b788c83) (w 0x1bb640081db054a 0x1d7a43ec0870e4d 0x60429d48ab8a7e 0x1741154a5194aa)) (q (w 0x76c152875304ea 0x1d6255bc6ed1002 0x2d0e1878ae188ea 0x20045aac1ed04f1) (w 0x2ade55b82a50ea6 0x14ca5b3c5470a5d 0x1a1445689a51686 0x108c44686ed0286))) (q (q (w 0x226c0ae875f0496 0x1d4c55b82730ec6 0x1792342c6ed054a 0x176c2ee87610d26) (w 0x9cc14086850eca 0x1c9c0ae88a109da 0x8ac03c8061114e 0x8a408880ff0532)) (q (w 0x55c40081db04e2 0x1d4c55b86ed1136 0x22411545e5854a 0x223608b82288d0b) (w 0x1a143ab85e50eba 0x20040ed8ab704e2 0xa943a986ed1136 0x45c03083e88bcb))))))) (q (q (q (q (q (q (w 0x17940f78a1f0456 0xa943a9889b02ba 0x76e376880103b6 0x174a1f4c6fb14d1) (w 0x1be42f2c45f1372 0x1bb641587ef0c8e 0x1d524d2caed0e9d 0xb641da49b985b2)) (q (w 0x270e3f789c2876b 0x1d8c55bc0d10ebd 0x2b0c21085b49687 0x76410e4b7993aa) (w 0x2cee5798b3a96fb 0x25624c0c24f1301 0x177c06e4a5794ae 0x20ac33d83629707))) (q (q (w 0x2e1e389858a970b 0x240e152814d1205 0x2e2608081430349 0x2ad2358c1090d61) (w 0x29c39d4ab5854a 0x2e3625a87549717 0x14c25c7c6bd0a61 0x29ac30d4b91861e)) (q (w 0x2e4e15285d894d7 0x24a234ac2a50d29 0x16dc41f84f10b22 0x24a63ed885d0d5e) (w 0x24ea5cac15711a5 0x2a141e4827f0a6e 0x16fc4ac4b97816a 0x56c4134ae595ca)))) (q (q (q (w 0x2e660db82be904f 0x15be29d856f14a1 0x9a4135801b02a5 0x2bfc1154153854a) (w 0x17c57f4a5183e2 0x2e6e1a8855e95ff 0x33406480230945 0xc1c0238010973b)) (q (w 0x1dcc08487b0808f 0x73a5cfc199106a 0x4dc0e74ba1826a 0x26da5d1c04f009a) (w 0x7bc2c549b7847a 0x19c02f840e974b 0x2ea616c8360974f 0x22c248cc0fd1231))) (q (q (w 0x5c42e84bab8706 0x2ebe242866c975b 0x26c24f4c24b13d1 0x16744f149b18522) (w 0x28661c28a189763 0x69c1b781431721 0x29b43724bb3806e 0x2ede0f98a12976b)) (q (w 0x5525dcc4890ded 0x71407f4bbb802e 0x12143374bbd8382 0x2ed42d04bbf8912) (w 0x2eec0cc4bb583fe 0x10ac4b04bbb832a 0x2ebe2448bae92c3 0x2c962c9859f1649))))) (q (q (q (q (w 0x43a5e0c12b0a35 0x1e0ca8197000e 0x9e2087c52115bd 0x214a5e1c0af03ce) (w 0x27d409e851f8a3e 0x4325e2c697022e 0x4cc4fa4bc78012 0x8dc2f941338a02)) (q (w 0x50c1454bc9847e 0x2f3605782789797 0x2f3e2b485af0ba1 0x1a5e6c1f31799) (w 0x13c25e8c5eb0c46 0x23f25e9c50b0212 0x1b042974bd58792 0x2f6623e84c697af))) (q (q (w 0x1fbc37c8a150fed 0xaf44b085f3177e 0x196c3f7869b1592 0x44c4c34a158fde) (w 0x154e30c8552930f 0x174230ccab30c35 0xc944304ab3917e 0x3c1684bdb90e6)) (q (w 0x2c2e0de8b0a97bb 0x179644186910bc9 0x297a5efcbaf01ed 0xe245ec4a5f892e) (w 0x2dee1c28b7a97b3 0x6925f0c4250cdd 0x188c2f54be38202 0x13d417a851c8c47)))) (q (q (q (w 0x40c10d4be589e2 0x138c2784be7847e 0x2fae21584c297d3 0x2416152814d1209) (w 0x6525f6c65b0575 0x27341154bef828a 0x2fce5d78ace97e3 0x9a21d2c3a10749)) (q (w 0x54a539c2a514e6 0x84027415383ae 0x147e08b851e97eb 0xdb25fbc00f0139) (w 0x180401a4bf9861e 0x1af429940358bd2 0x8a2300c4dd12ca 0x13ba5fdc2050412))) (q (q (w 0x6dc3f242d585aa 0x2ffe0f88a1297fb 0x262600c1110a45 0x164c3a54c03860e) (w 0x301e4d481de980b 0x9e413f81770545 0x4040c884089813 0x174a0c8c1ad0056)) (q (w 0x156429f4c0b88fa 0x303614a873e8ab3 0x1562607c2d911dd 0x1494282455982b6) (w 0x270e23e89c28a4b 0x55c608c1c1034d 0x239419d87289827 0x1ca603e87268677)))))) (q (q (q (q (q (w 0x30560e281110351 0x15b260bc1b70f9d 0x42443f4815902a 0x3066169885090ff) (w 0x25ea60dc24d01fd 0x129c431497b836e 0xa543a44c1d92f6 0x122c243866e983f)) (q (w 0x122e14a83e8890f 0x18d608486351751 0x148a5d4c1d10d29 0xbc44fd4c21822a) (w 0x404119822e9847 0x2712612c1990582 0x309e3b28751047a 0x173c2e98339139d))) (q (q (w 0x2fd60e58bf4939f 0x32a614c9b1177d 0x1dc0654c2b8046 0x9445204c2d8936) (w 0x30be03a809a9483 0x26da618c2f90dc5 0x2b0c2b64c33836e 0x56c2ab8188986b)) (q (w 0x76434a41898042 0x30e603f8034986f 0x2ae2f486070155 0x1d722f4c1ef0ec5) (w 0xdec5f546078212 0x26ce08489b297d7 0x30ee11e841d0b75 0x1e2e3c585470f19)))) (q (q (q (w 0x26a61ec6650575 0x160203bc44900ee 0x13a61fc1d90762 0x46a620c1ad0056) (w 0x11f43d0411b8262 0xa740c180ca9887 0x31164d687628307 0x19a2623c02b06d9)) (q (w 0x4244a24c49875a 0x76446f857c928b 0x1ee459f87bc9897 0x2cfc3c34c4d8f62) (w 0x1ee2627c77f0f06 0x1d82628c783029a 0x39439a4c5386fe 0x315e072872698ab))) (q (q (w 0x1e1a62cc2d90f65 0xb4c2824c5b885e 0x316e62d872a98bb 0x1c9a62fc48d0e99) (w 0x1752071c71701c6 0x2a8c2e94c618f16 0x23ac3af479b8f36 0x318e1bf87f891d7)) (q (w 0x1042632c4fd0825 0xe043914c67953e 0x25043df478f8f1e 0x319e1738c668f7f) (w 0x2a661738a9f1531 0x231a3dfc7bf0f81 0x31a628588c78fde 0x1c1c3f785c707bd))))) (q (q (q (q (w 0xf7e1bf850b1012 0x15aa49fc083127d 0x16404d4c35986a 0x2052635c08715b2) (w 0xe2448748158a16 0x31be2a386fc98db 0x1d023d1c76b0f45 0x4a392c725083e)) (q (w 0x4e025804f060e 0x1d343e185770f4d 0xd0446443078f0e 0x61e0c38b9a8aef) (w 0x9aa3a0c2991785 0xa94136426b854a 0x9a6152826884db 0x2c9a3c3c2a51069))) (q (q (w 0xa943f747c3896a 0x1f4602f87d0906b 0x2582464c1e114ad 0x7cc5cb49618962) (w 0x2c9e2568bd894af 0xaea0c4c1cb0311 0x7cc5c34b97854a 0x21fe157887e970f)) (q (w 0x9ba5cdc2af1865 0xa945cf426f854a 0x1ac615786b0973f 0x18624dbc2a7136d) (w 0x3ec57c4619854a 0x2e1625a8b8495f3 0x309a43cc2a510f1 0xaa407a4bd983b6)))) (q (q (q (w 0x161e272858681eb 0x20a25bec2a516f9 0xabc5f348298552 0x12c62588bea97cf) (w 0x2da20c4c29b0311 0x12b44e144b5896a 0x7f606f81fc895b 0xed231ac2af0c69)) (q (w 0x40411343b5896e 0x12de0ba8160844f 0x1bda4e1c5470f55 0x152c2a683ad03ae) (w 0x13740ee8a3b0afa 0x1b742ec86c10b26 0x108c39341dd8e1a 0x26e64dc875c96d3))) (q (q (w 0x2952478c0a711e1 0x1f843f64beb830a 0x44444447e196b6 0x231c4a08a749113) (w 0x309e2c9876294eb 0x3012619c51f0e9d 0x30162ea85d1091a 0x1cf23dfca750f7d)) (q (w 0x1bd253ac77d12d2 0x2a6463346f593aa 0x1d6424188f09533 0x1d843a9875f0e76) (w 0x1cec06b871691e3 0x305407f40d78e4e 0x1e5c20e87ac98cf 0x2da43b247978f82)))))))) (q (q (q (q (q (q (q (w 0x31c65c5875896d3 0x1a12639c1ed0d09 0x2244434c7583e2 0x31de0db8194910f) (w 0x23a2395c0e50e55 0x24aa464c4e71192 0x2492491c1ef1246 0x28fa63cc1ed0112)) (q (w 0x248604188a71242 0x2ebc4d88acf0f9d 0x282a63dc7f7177e 0x213c6054c7d864a) (w 0xa243c24c7f88fa 0x32062d88593057a 0x1782641c0670461 0x18c415f4c858972))) (q (q (w 0x1ac07580968c63 0x32261928884990f 0x322e02e80651521 0x9fa646c0eb0191) (w 0x32460ae8c8f83da 0x24ec0308535147d 0x8cc26d880c8a6b 0x8ac2c785910202)) (q (w 0x25a406c58b0462 0x2c52185c09b0616 0x142c4064c93815e 0x3256007804c901b) (w 0x444105809504b9 0x31d4540823100d2 0x82e04481f1078e 0x2ac264bc3251039)))) (q (q (q (w 0xa4437e857d0672 0x1c3436e879b1546 0x1e6e3cc87ef0df2 0x122e3a187450915) (w 0x11f426e879b0bf5 0x10ac3c987990f2a 0x1d0e4b5841d084a 0x31e43cdc25f042a)) (q (w 0x273c2fd4ab19136 0x10942158aa308fa 0x1fbc37c896b083a 0x32142b08ab10a56) (w 0x1e6a558cc791136 0x1e6e5588c9103b6 0x210415e828116a9 0x76c3cd8c730466))) (q (q (w 0x9fc0ae88c88f37 0x107463f484183de 0x31e457f87570b22 0x9e414088411246) (w 0x31ea3cdc79b03de 0x2b242da82490a22 0x1c343ed85931282 0x1d62464c7ef0cb6)) (q (w 0x10744b5479b8f36 0x31ce0ed87571563 0x1d7a64cc76912d5 0x2a4264dc755111e) (w 0x2ac43ab887d0e1e 0x1e6c64c842f0ed2 0x31fc1588b369563 0xa943c2859308fa))))) (q (q (q (q (w 0x2cde3cd896b0563 0x3fc0e185570ae1 0x213414f824d0f02 0x1dfc3c28c5b03b6) (w 0x196c51a484d85a6 0x213411982a50fde 0x1a1408081110cb2 0x10441dd80671906)) (q (w 0x22459b84151522 0x3214558879b18e6 0x1e6e0ed896a8cb3 0x82c639484d883a) (w 0x692105cab10cb2 0x1d6232cc1c70222 0x19c4611420b8416 0x2b240d88acf18f6))) (q (q (w 0x1fe43fb87e5090a 0x1a2c3f7865b083a 0x13ca558c2a51056 0x28545994b3785e2) (w 0x17442848a8a942b 0x7b44834a8b8b6a 0x164c2e387bb0a62 0x1be435e81ad1516)) (q (w 0x25943e783750dd2 0xc3c3fb87f90fde 0x2d541408c8508e6 0x11dc3fb49078416) (w 0x2852483c1db120e 0x6c42398a8b064a 0x1ba437c81ad035e 0x1fbc3e7847706ea)))) (q (q (q (w 0xa043a787f70ff2 0x241c648889b16aa 0x3fa483c20b190a 0x164c5004a159642) (w 0x174c5f987ce9403 0x2d545518ac90502 0x1be432d842b083a 0x226c3a78c790fde)) (q (w 0x26f451d4b33920e 0x1e541f484dd08ee 0x221c3c987991546 0x82c5aa828103b6) (w 0x1e4e483841d082a 0x1e4e3c98c911665 0x1dfc51c8ac917e5 0x232455887848f2b))) (q (q (w 0x1d5c1ff82f10f2a 0x1a2c32d87f90fee 0xeac1e287ef1056 0x115c3fb847708e2) (w 0x82c3c987690e9e 0x196c64085ce8ed3 0x221c3ab47958df2 0x1da4464c415083a)) (q (w 0x2eb43e747698416 0xbe45df89b10be6 0x1be412282490b6a 0x1fdc3fc89410dd2) (w 0x2612483c5930fde 0x76c483498580ce 0x40459b8bae937b 0x50c0a481a501ee)))))) (q (q (q (q (q (w 0x171c2d7830f0a62 0xaf454584730492 0x1af423b83751592 0x196c37486f90d5e) (w 0x25943fb87f9035a 0xa243f287ef0e1a 0x26f43c287b50f76 0x2f7464347b583b6)) (q (w 0xc943c78061077e 0x11c423987370466 0x11dc3a589e9057a 0x1fdc3fc89690cb6) (w 0x241c3c282890fde 0x1ed40ed84e913f2 0x321410587930ed2 0x27239bc20b1192))) (q (q (w 0x11c204ec2ff0606 0x1d2e10587370792 0x1d5c1e1887d081d 0x1fdc20a841d085e) (w 0x1d2c23b820b0e6e 0x23b41b5420b83b6 0x1d2e59887f68e6f 0x1d0c3d288670915)) (q (w 0x122e12f84b903b6 0x2bc59881db0fed 0x274c24547438416 0x1d0c20a820b042a) (w 0x1dea245c20b00ca 0x1d62158c2a50562 0x122c158c2b112d6 0x2a2a245c20b1916)))) (q (q (q (w 0x49c0b3883d0b26 0x186415e81f7035a 0xdd414486950f9e 0x1fe432d86e90df2) (w 0x2c425c87ef14ea 0x2d4051821503b6 0x82c642848b1192 0x104c1b481a68917)) (q (w 0x174032856f0a86 0x15be63c815d069e 0x76c2c280af0e95 0x82c274848b0ade) (w 0xac42b7c20b016a 0x3012158c20b1916 0x59c0fb82490aa6 0x18643e78695057a))) (q (q (w 0x196c37c83370512 0x1fbc3fb87f914ea 0x28c058852b0972 0x15bc15888c903b6) (w 0x82c64285610916 0x27604e82ec8563 0x122e03180650b1d 0x2a442c8880f0fe1)) (q (w 0x17403281db0b16 0x82e158820b00c6 0xac63af84b50ea9 0xec42b7c8df1475) (w 0x1d643ae87631142 0x3fa2c2c89b0eae 0xa641e583db1482 0x6240f68b5500d2))))) (q (q (q (q (w 0x12b20c4c06b0106 0x1d8c3a988df0512 0x16140c483cb8eb2 0x1b9c62b80d5190a) (w 0x82c44d8b150972 0x62463c83ca8313 0x324c1e541899136 0x62610581891136)) (q (w 0x118a2c2c92118ad 0xdac001830f0152 0x2043aa86030736 0xb7416c87590ea6) (w 0x10741ff840105a6 0x1a41d583c70eae 0x1a440f8808300d6 0x161438689650d12))) (q (q (w 0x1b9c58a875d0116 0x12e410a889b18ae 0x6260c4820b190a 0x268c116811b012d) (w 0x315c031805d00ae 0x62610580d50312 0x151436481651451 0x17443af84850912)) (q (w 0xa2428881dd07d2 0x1ba42b088df0b6a 0x1d4c3a788350df2 0xc7c23741dd883a) (w 0x221c3f384770cae 0xa243ab83e9078a 0x16143b1875303ba 0x315c64284e90106)))) (q (q (q (w 0x82c0c4889b0eba 0x7c40418a0883bb 0x2c5462b81dd0792 0x2c54058820b0312) (w 0x128a0c4c20b0312 0xb0c45341dd9262 0x1d8c450856e845b 0x7b403483ab045a)) (q (w 0x1ac041875d1922 0xf2a116cb1518ae 0x82c0c4822d03b6 0xd1c29385708797) (w 0x61406584a30596 0x9345ce829d0042 0x8c411583c10222 0xf2c42081f100d2))) (q (q (w 0x2c540e4808300d6 0x35425c8c570dce 0xf2e64281890416 0x130c4ab83310ded) (w 0x1a6c348859f0b3a 0x1fbc4b287f1118e 0xdc5b9446f88fa 0x3fc0b2846e8a4f)) (q (w 0x444119824d0eb2 0x19454882310456 0x1d740ed806300ba 0x82c1e580a318ae) (w 0x210411643cb8312 0xdc2116c20b0312 0x2ee2237c0370736 0xeb41f485d102d6))))))) (q (q (q (q (q (q (w 0x15fc1448807048a 0x1ba446f882d0b6a 0x1c3436e88350df2 0x2a2c1cd86568adf) (w 0x237c2b782890eae 0x20c0e4806903a2 0x20d437c86e900d6 0x2c540ed87530ec6)) (q (w 0x62462b84b90dce 0x82c3ae822d190a 0xb642378754845b 0xf143ab83ff05a6) (w 0x1c34344822d0756 0x62425c86e70eba 0x82c1e581db190a 0x1a20c4c3cb1192))) (q (q (w 0x1ac0c483c903e2 0xf2c58a8c570106 0xf2c58a80b10416 0x8cc11341898416) (w 0x89e0c487648417 0x10fa116cb8d0eb1 0x20c21e5c3ef07ea 0x245c06e43ef83de)) (q (w 0x6a45ca81aa87eb 0x1cec14a8aa6887f 0x17c509446f8ec6 0x7c45f8456f89ce) (w 0x15bc27380dd0bba 0xc9402e816e8adf 0xf24406416f8ade 0x1d943b0875d03e2)))) (q (q (q (w 0x21cc0b780dd0bba 0x263c48b8a8082df 0xf0c06e8bff09ce 0x224430416f82de) (w 0x1ff43b2456f82de 0x10ec2c884db05a6 0x162c2c78413082a 0x3740f883c71502)) (q (w 0x21c41dc89088b0b 0x16143ae47438716 0x5bc430856f0ec2 0x7c41e3858e82df) (w 0x161645787608adf 0x23ea3a5c75d0ec6 0x1ff437483f90e12 0x228446f83cb0fda))) (q (q (w 0xf2e3b2850b0ec6 0x5bc06e85dd0eae 0x19cc3af87610eba 0x21cc430816f09d2) (w 0xf2e1e5875e87f3 0x1da64858b2d1211 0x16d416983ab12ed 0x1c243ed898311f6)) (q (w 0x137437c86ff0f9a 0xc7c3b4478f8a16 0x282c24b83f48f27 0xf1444386570f26) (w 0x1e4e1fc80dd0112 0x260c5d984dd0e45 0x6f43e688ad0e9e 0xb4c37481ad036e))))) (q (q (q (q (w 0x92c1b588f71096 0x10f43a58727061e 0x151c116875d082a 0x2cd2391c0dd0ec2) (w 0xb042db81ad1766 0x199435e86e90fc6 0x13cc35a86ad0f9a 0xb4c06a81010466)) (q (w 0x136411889250456 0x151c3918ba713e2 0x1da41c5816f0bae 0x37411683f90112) (w 0x1ab63ae87610a16 0x2643e680d70f29 0x44279827f0ff6 0x40408881a30466))) (q (q (w 0x8ac032805b0faa 0x103c16989250462 0x133c1b5836f174e 0x11dc250834109a6) (w 0x5bc2eb850b0d5a 0x1da41c5890b0eba 0x37411683f90112 0x1e4c3b0875f0a8e)) (q (w 0x134e2ee87648023 0x11ba008c0dd0022 0x10f426b80cb01ae 0x103c0318059082a) (w 0x8bc64182310466 0x1b443a78ad10346 0xd342ee87650a16 0x50c015854506a2)))) (q (q (q (w 0xc84583836f0a72 0x1d8404487690716 0x443c9875d045a 0x5bc27480dd0bae) (w 0x1e3c4f6401187f2 0x10e4532416f8b26 0xfe60d3874e86a3 0x1ab629688130acd)) (q (w 0x10362a3840d11f5 0x1b1a008cb830021 0x92c23746c78112 0x2acc298446f8bae) (w 0x1cec0a688df051e 0x1d4a368c7530ec6 0xb8c54f47238512 0xf6c1e482d109d6))) (q (q (w 0x1e5608b874e8f27 0x18c14482311206 0x11c43a980a300ba 0x1d7c187801111fa) (w 0x1ed64308a0b17b6 0x1c4c44980ef0da1 0x13645e282e30e9e 0xefc3c984eb05a2)) (q (w 0x1d7c2a387b50792 0x282c1878bdb063e 0x21cc43080dd0bba 0x662368c7610022) (w 0x18dc3a78101036e 0x136c3828bc51406 0x1cec14a88c10baa 0xc3c01585470bba)))))) (q (q (q (q (q (w 0x24d41b583710ebe 0x125424c82d105c6 0x1d843688477092e 0x21cc43080dd0bae) (w 0x1b4606e85df0022 0x13ac389c089137d 0x1e4c2ef88108f27 0x10ec21c8917150e)) (q (w 0x4406e82e71536 0xf1447e443b8da2 0xf0c20389d68f27 0x1b4426b88868f6b) (w 0x254c06b44d781ba 0x45408b846f039e 0x8ac118881b1232 0x22403180b116c2))) (q (q (w 0x1ed4238846d068a 0x10f421c89170e4e 0x4426b84d9082a 0x37421d87650da2) (w 0x11be1918a0a81af 0x35c26b84d9122e 0x15a206bc6d101ba 0x142445484d7836e)) (q (w 0x2f1427f87010e9e 0x1d7c275854713da 0x1d8c3b287610022 0x10a41488ac28f77) (w 0x16e42db85cf0ba6 0x15ec38486e90df2 0x92c3dd89c909b6 0xeac23287270b26)))) (q (q (q (w 0x1f1420580870ec6 0x245c16882e50822 0x35c23b8497092a 0x4406e87610eca) (w 0x8b406e85dd0da2 0x175c4ec40d78876 0x3742ef80d68877 0x8b448b888681af)) (q (w 0x3741cb839d10e6 0x1354443439d81ae 0x8b443980d701ba 0xe2c48b8a9a8da3) (w 0x4436880dd01ae 0x20441b28a0a8f77 0x21841c8801109d6 0x17741ce80d70da2))) (q (q (w 0x2f6c50547fb81ba 0x1eec43087fb101b 0x133454d80108ff7 0x2182266c0d701ba) (w 0x35c06e84cd0cfe 0x243a266c7fb0da2 0x2254366874f0e42 0x1ab42968509115a)) (q (w 0xd942a38bff09b6 0x2664236875f061e 0x1d84438867f077a 0xe6426687bb10c2) (w 0x4406e839d0da2 0x1d44008c0d706ea 0xe762eb887481af 0x24e43c98afb0ea5))))) (q (q (q (q (w 0x174448b84390f6a 0x9042dc86eb1106 0x21cc06e843d0e4e 0x1d7c2a3841501ae) (w 0x13363b285930ec2 0x140e28481010a05 0x1b462eb88b70ba1 0x1c863a9879310e5)) (q (w 0x35436887b58512 0x8f42c984cd09b2 0x35c06e85dd0eca 0x13363b0875f0a8e) (w 0x1d7428587b51199 0x1d843af8547099a 0x8f43b185930bbe 0x35c06e85dd0eca))) (q (q (w 0x1ba41d58b2e899b 0x105448b85b9131e 0xeac35d47b581ba 0x1e432d840f0e12) (w 0x136406a839d057a 0x175c0ec82890f6a 0xe7611e859301ba 0x1d3a3dac8b30af5)) (q (w 0xe7439047bb82ba 0x3742ee8765099a 0xe7606b876310e6 0x103a266c6651085) (w 0x1fee4398721922a 0x1fea407c23d01ad 0x21cc06e84d5078a 0xc7c48b439d873a)))) (q (q (q (w 0x1d4411e8afc9027 0x24543b4481b8022 0x282c18f80dd078a 0x206c3b1482d873a) (w 0x23f240dc7570ea6 0x1d4c17182d107b6 0x1d8c3ae8afd153e 0x1d5c3b088e50796)) (q (w 0x254406b84eb0bbe 0xe7452f84450eca 0x20b4406882d01ba 0xa542ca827887b7) (w 0x2b0c36944458502 0x1f7415e84190cbe 0x7440ea84450da2 0x8f43b188df11ea))) (q (q (w 0x3543b087651036 0x13642ef85dd0eae 0x175c41680d707b6 0x137435643db81ba) (w 0xd9440845958a8e 0xe5c275839108da 0xefc1ce80dd07b6 0xe7406e83db10e2)) (q (w 0x16544f0840c8723 0xdd41e5850b0f32 0x3741ed83970ec2 0x1d7c3b28c27073a) (w 0xe443ae43cb905a 0x111461e43918796 0x6f40e887530dc2 0x1c5c1fb8afd0af6)))))))))) (q (w 0x136c3ab823d0ec6 0xe4440586730756 0xe642eb8765184e 0xf6c1cb876101ae) (w 0x1774416839d01ba 0x39181ba 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,26910736390),(3,6126015639875800311292665824362536),(8,1499231),(9,53198934889711963091353740),(12,6775141880085588885621298107613254),(19,121507578773645),(26,351289568034635782),(35,114910240563337),(55,7859258829188887683222),(59,75263491412736369298186390),(78,69521130730622216419066004),(85,261224173362298886),(93,386576056749472643801173466243810168381466),(94,1013428126947156118),(104,16309379303),(107,778294),(110,1835103),(113,83572548182049),(122,2312459644814519774913872125100079),(123,222104838832168),(135,1085494518957334697),(140,1040455772025569454),(141,126455515504777),(153,74962256293718159898493070),(160,70124486732194071539032209),(169,6369414462570566893675908771987500),(183,64984227434328242588016732),(188,1058466322915647630),(189,1013423729169260689),(193,544750745893543643508466991252),(195,16108069005),(196,9150620989087667724382),(200,3288653839),(208,100067437764751),(217,13577348635934796931113),(223,33851841631294956146851856),(237,63),(238,8966135556498762973388),(250,10469744731),(254,3579091737047298670621),(259,12685099164),(261,824256598410469415),(264,436900844592824345),(275,1117019163706794078),(278,14631419999),(308,1414163272303001642),(309,1414163272303001626),(310,1414163272302936090),(311,423370803921633306),(325,1414162722278776874),(335,34760565381074805980643366),(336,34760011924705551143452694),(341,1040450824827379878),(342,28413151371721600143843357),(344,12766200854575686836250),(353,12416393279),(356,186372858675272),(362,13208337187768711635017),(367,6937391252185562137352696987500616),(384,1117015867252736089),(387,517286693199934869029998259543934761680958),(389,55616786528941771532173456),(393,995413729243398294),(397,32039633624114613744893962),(398,118207567044679),(413,136351656902713),(417,130307833028780),(423,8670987648019868377263),(424,123709488226505),(454,1085496716705767622),(456,133055672705119),(457,1085481323207401670),(466,132505379938449),(473,4206317070399367184467),(474,56831271426894235342291427456484769871),(491,1058448728716075162),(495,299615645461932319830748815422),(500,4464630031478080127036),(503,8966158060200966676649),(504,842272098110234792),(506,119311441690719),(508,96768432914478),(509,91277847263391892178780174),(516,96768164479022),(538,136903762043084),(541,36574286115857980222341145),(543,6899915548466227757198),(549,134702725243050),(553,109411771653782901061181479),(554,103915862720668),(567,129207382008013),(579,1837521980522823709),(581,16309305499),(585,29017651170518961222123548),(591,123709890822301),(594,123160135155868),(595,3023201),(598,522470889196339260),(599,1585320400987529296),(600,12987052816778924777545),(601,1022601344229814078840305811543),(602,12765628834750780792858),(603,128654740144299),(605,2029358041783033077782),(613,986402131404865678),(614,238048227295280),(617,1843320),(619,1657386792527921199),(641,1040455772024938535),(653,36271648864101102147436584),(655,127005942538415),(657,12349530278),(658,1121523314097201318),(659,1085481321395208337),(666,73450582312183786793984172),(672,1062978719843696715),(681,33853944816841031007174696),(682,114910240571529),(684,1058458625931436205),(695,133605831139511),(699,128657693171867),(706,72540013806916376126488650),(707,1099011915513651410),(710,1094498968359288949),(724,134706416558269),(736,15772475506),(748,28454928446),(753,26105430022),(754,1032515441575013017177448480794),(755,26373865478),(756,102816619585650),(757,213308745809960),(758,4206118886174890491944),(759,27179171846),(760,27447607302),(761,224853617901608),(762,8634058125027915120782),(763,15532964688485360787494),(764,34155991687202664580775968),(765,3579091739247529934880),(766,3547451),(767,279806791112572900514021892156),(768,34760565381074806249078826),(770,3318039),(771,126447528566823),(772,18991890438),(773,3318043),(774,3514653),(777,3318049),(778,3350817),(779,216057524879400),(780,423371354281426970),(781,28991799358),(782,213310893555784),(783,3187015),(784,12617998506),(785,162181455118376),(788,3186987),(791,3350827),(792,18740564029514220810059808),(793,20334755902),(794,2089320948200596116642836349575182),(795,3547439),(796,1053962173465305230),(797,3186995),(798,103366643802285),(799,1974368),(800,111834567592453638510764082),(801,3383607),(802,2974007),(803,3514715),(805,2810167),(806,3547447),(807,1117026313419055316),(808,3416379),(809,1711431637256339501),(810,2842939),(811,1035946125889749142),(812,1085468127255675049),(818,3547457),(819,3468267139824309649430),(820,378344154972897286),(821,218258695880776),(822,222656742391880),(823,224306009833544),(824,3318099),(825,1080993118353580239),(827,3383631),(828,3481935),(829,3514703),(830,8634098642579275219111),(831,1013431426891784399),(832,124258908258418),(833,931039717331005828323848421448),(834,118209849516210),(835,27506309415048039130251290),(836,3449175),(837,3514711),(838,2810159),(839,1630365194696540234),(840,3416411),(841,1008921775722152029),(842,423371354281492506),(843,1044962122311065775),(844,1824024375511933004),(848,986402131606118542),(849,114363101438023),(853,8523382168583801094294),(855,3449191),(856,31435871654542306642878486),(861,1666398390298755122),(862,3416427),(864,3481963),(867,1035948325248549047),(868,33853944816845430664527916),(869,1121531013698519208),(874,101716906573991),(876,1117021357562339383),(877,109412682432649),(878,3449203),(881,36272091640008665385730100),(883,15033565217),(886,601692659760069931654302892058),(887,123709890977992),(890,517290344560671890502310452308502714417192),(891,36573880323514957748928556),(893,25569247294),(894,522476936711864382),(899,4169401060405654708286),(900,3383667),(901,226507180834876),(902,28186492990),(903,126457998663854),(904,34760417753075723381891134),(905,133605092802743),(912,990912329042026706),(913,1523773),(914,7895909108658951888924),(916,83568722632727),(917,837753100084658209),(919,65288783476248604570755208),(920,990894734506721437),(923,1085484072322023622),(928,12550840477),(929,8966131047950527881366),(930,123159933321309),(933,73148867559734887584563274),(947,12215238719),(948,1013428127551553686),(949,1711429987989159996),(951,1117015865104793657),(952,8486321992267675230262),(963,11142315338119512449038),(965,1080992567254687822),(967,943375294162898602415262359655),(968,12618090910408166268950),(969,120960977658043),(970,127005875298350),(971,9150666047630171045977),(973,53332421574688),(977,114856808282388700995469372),(983,3579078221850168655904),(986,1445719259778662482),(989,129205167022126),(991,5030636817228663613330864235593784),(993,12322906976431257542726),(994,1094495120471548102),(995,12322934001327489499206),(996,14832836817),(997,113813011112078),(998,3383655),(999,423372453860212768),(1000,12617998487),(1001,1058459725644046478),(1002,932357836364963985),(1003,1616858794464968760),(1004,136349643186265),(1005,3449209),(1006,36574286084318489246892064),(1007,1445722008624889912),(1008,36574286196933771584536624),(1009,11806425166162566578193),(1010,51681006321696),(1011,119311441690777),(1012,3383599),(1013,299616551934922590019721297952),(1014,13872496542763753201752),(1015,27716730942),(1016,4464634535077439062072),(1017,1053944579131490446),(1018,73752592536779443454320793),(1019,3579091739248066805792),(1020,3579091737048506679328),(1021,8117553799511947198559),(1022,36574286196931022469922886),(1023,131951059804241),(1024,1491007),(1025,3099395317540793450536),(1026,3481959),(1027,51681006338090),(1028,36574286196931022201487422),(1029,1058466873409683663),(1030,1058466873409716319),(1031,8120950841),(1032,9150666051479267770566),(1033,8302021240799134081227),(1034,36574175471425634928410672),(1035,116562259992721),(1036,133603012305049),(1038,1035945575932575886),(1039,1058448728514674830),(1040,91277699689437103546294314),(1041,1094477526137757846),(1042,120410953302203),(1043,8966176069101918019757),(1044,1441214006924009504),(1045,28723363902),(1047,129204092354606),(1049,1094498968963571890),(1050,27716730939),(1051,11142671185715952746510),(1052,111225640025567413313937456),(1053,1013423728900579470),(1054,4206100871776381009960),(1055,1396182408629731366),(1057,175925820325936),(1058,136355885252793),(1059,1711434386102509621),(1060,995413729243439254),(1062,544988887333396512),(1063,14056855885013754511392),(1064,12618090910408166268998),(1065,1040432681274695830),(1066,1441184870067208224),(1067,3514721),(1068,2892097),(1069,12322934001327489499150),(1070,3449143),(1071,3121473),(1072,14631485535),(1073,12987016787981905813536),(1074,3383643),(1076,1040432131183337627),(1077,7416487435123968778406),(1078,1040449725382910154),(1079,3481903),(1080,123709286916303),(1081,14362984543),(1083,1630427866859126826),(1084,777500098112323837167787278395),(1085,134156727582907),(1086,118209782145048),(1087,3800452647788931833870),(1088,1040432131183337622),(1089,3416445),(1090,1058470170803519662),(1092,8670811988390934077609),(1093,1062978718233223343),(1094,1040432681274720431),(1095,3948017612972844769342),(1096,1094503917571162290),(1099,1040432130981970062),(1100,423372453054775325),(1101,1425471),(1102,13208413754460270542886),(1103,128650578813027),(1104,133056611278947),(1105,118761685950614),(1106,14430150809),(1107,102816686727321),(1108,3481969),(1109,129755929460842),(1110,3383659),(1112,4169446097500903030832),(1114,136351858475181),(1116,4280058990355221512224),(1117,4280058990354952880157),(1118,1711431637659377724),(1119,3121515),(1120,3984978658963636174908),(1121,1040455773166624934),(1122,287236849347511855567058911254),(1123,4464580491881910616120),(1125,102816753819802),(1127,4464634542775094444088),(1128,98967926169768),(1129,101716906614956),(1130,1053945129088696474),(1131,17833685210871661313736710),(1132,234211372563513350),(1133,3947837444795876573190),(1134,1612398074918617126),(1135,16643956851),(1136,102816283836477),(1137,3416435),(1139,93469629595694),(1140,1117026313418735794),(1141,16108044397),(1143,13208332681418425950255),(1144,8855491117552640426031),(1145,1040449725651321031),(1147,13872496541113814548536),(1148,1058470171944542378),(1150,120960977617083),(1151,103915594293390),(1152,96218677321870),(1154,3948026603128125538351),(1157,1013428127551529110),(1158,1117027410178801816),(1159,1657386792460615728),(1160,12550627418),(1161,1278013),(1163,123709622509772),(1164,136351858401432),(1165,121510196502728),(1166,13872496542762007986201),(1167,1914089222441615402),(1169,8966153550553756844182),(1170,1035928531555958934),(1171,136355885252797),(1172,1042418959786412277014991396902),(1173,1094477526070509718),(1174,1094477526070542490),(1175,1094495120471548054),(1176,133605831188693),(1177,1094498968963555482),(1178,1058466322915647686),(1179,136355885293748),(1180,120410617782426),(1181,1094498968359362743),(1182,133056142303399),(1183,101167352160409),(1184,4464630031477811691576),(1185,3468402267056396288026),(1186,108203104088588605979025455),(1187,436899197137535038),(1188,3357685767219580567558),(1189,8634067138824709456076),(1190,1441185969377378333),(1191,62871485144761566481203340),(1192,123709622419609),(1193,515043509127709532471063355532),(1194,1040449725517127830),(1196,1099011914909311159),(1197,13577312604388663763017),(1198,133604756594739),(1199,1085494518957400233),(1200,12987052816778052313120),(1201,126455716888743),(1202,27918057534),(1203,129204025663563),(1204,3579091737047298474013),(1206,8966198612941531087050),(1207,1711427238203187229),(1208,36573474423075646063656985),(1209,34156139261155254525624352),(1210,8486475169637500305608),(1212,8486466158589753508040),(1213,13577312604388260962351),(1214,1058466322848104590),(1215,73450729886136926427529384),(1216,136901614297260),(1217,13208413754460270772294),(1218,14161477815),(1219,1121523315976298665),(1220,8560329705974532849870),(1221,8671005660219488985293),(1222,71032878418060948539039944),(1223,1058469622188753101),(1224,109416789780668749611425866),(1225,1117026313418997970),(1226,8707921672962785788108),(1227,74055081818198237516447800),(1229,100949475365906288218857546),(1230,128106460790951),(1231,1040450275608510671),(1232,164380478373928),(1234,1040428282355720238),(1235,136355885326525),(1236,20602503174),(1237,15975159621799385645078),(1238,133605831123122),(1239,8634058125577939419334),(1240,27448025128),(1241,108202698242195238399959087),(1242,23823728646),(1243,544987235649716256),(1244,126457662332999),(1245,264944558653512676857186967592),(1248,1950092727538876448),(1249,1053965465691201632),(1250,423372453860278304),(1251,134155586650226),(1252,1080993118353596618),(1253,8855495625552529318092),(1254,1117026313418776754),(1255,940869492838205937824014409800),(1256,33853797224871843798024232),(1257,118761685926043),(1258,4169455099202062680104),(1261,4169446102999400841278),(1262,13577312603838975057999),(1263,34156102444244794721402912),(1265,4206245004558790656072),(1266,15827743316089871466576),(1267,1378133375638200343),(1269,229255959904348),(1270,14020070494803673833564),(1271,68625776815219043325679982822327705674),(1272,14497276102),(1273,9187573052624927908041),(1274,9150666051479267508390),(1275,12322848430735546228806),(1277,6937420966373282454330931436748870),(1278,1630361895557636173),(1279,198465338834984),(1280,299616249703467686362427654176),(1282,73450951463264434129682638),(1283,1855517135095595040),(1284,7748434238013682426006),(1285,14765744330),(1286,129207717552333),(1287,1441218408795824169),(1288,128648968003659),(1290,6899893027718841974926),(1291,940931148387079202435282485308),(1292,1657386792259428429),(1293,1657386792259280973),(1294,127008090284233),(1295,1094477526137757862),(1296,972878685320454280),(1297,121510733349021),(1298,32038452888361113923944458),(1299,55497418992198156086805039802011418694),(1300,8707921672960638042284),(1301,101167352160422),(1302,1121523315976560841),(1303,12618554794363924963398),(1304,136903761952921),(1305,136901614207129),(1306,1441185969578901536),(1307,120960977617053),(1308,175925820260384),(1309,4280162592940142247998),(1310,127006881423459),(1311,102816619479190),(1313,75263602025646816876478609),(1314,129758144053347),(1315,842273747646120104),(1316,130306826453197),(1317,1878064824006098994),(1318,1094478076094898330),(1319,1121529911972421813),(1320,134156727550135),(1321,16376553698),(1322,1080993118353195178),(1323,1094503916765667511),(1324,1044962122311327951),(1325,8486479672687237652682),(1326,1058466323519676623),(1328,986399382491603098),(1329,1666395090622799925),(1331,1040445877025063113),(1332,1711434386572542012),(1333,3468267135425726201894),(1334,224857711607857),(1335,13208413748962376736809),(1336,113643491678315715204898855),(1337,6368958884011645846577117779017768),(1339,121510599155912),(1340,127006881923177),(1341,133605831155925),(1342,9150639029324163661929),(1343,940870701837821535947617566792),(1344,133605160050871),(1345,1121529913046376658),(1346,133605361270971),(1347,1058460275534569670),(1348,133605160050838),(1350,1040455773099507878),(1351,133603213525146),(1353,1630427871154364490),(1354,13208332681419164295238),(1355,133605428519069),(1356,9150666051479267893455),(1357,127008090284239),(1358,127008023109787),(1359,9150666051479267909830),(1360,134156727763099),(1362,13355924648408021327914),(1363,36574249190830341827788832),(1364,1094493471136932041),(1365,133603280773274),(1366,129205234262191),(1367,972895731106570441),(1370,11437499272096421175334),(1371,16309346410),(1372,1630397080600928354),(1373,1117024664621359281),(1374,4464639049123836264488),(1375,1058442681200779430),(1376,32038674276311596202786826),(1377,4464621032526035189812),(1378,851283145454321821),(1379,103916399558813),(1380,1441218405373222944),(1381,14020966698481713848352),(1382,213308745850927),(1383,222104838873135),(1384,1058459725644292241),(1385,102816485294234),(1386,1711434386572542011),(1387,1058449279075868826),(1388,968375087236792473),(1389,1035927981598785678),(1390,1099011914909499573),(1391,1044962122311000233),(1392,115462278168666),(1393,1058470170803527855),(1394,1094498966815842487),(1395,990895282853224588),(1396,128108541165735),(1397,1121529913046163637),(1398,1040428282691272873),(1399,1040448076048335047),(1400,1053944578527313966),(1401,102816753819818),(1402,8855495625550381531290),(1403,1693419988063158328),(1404,74962366987671961165291689),(1407,16376553623),(1408,126458401571015),(1409,74051170959812730758299680),(1410,13651113095330943262770),(1411,129207784546474),(1412,113259361722383),(1413,1657386792259280913),(1414,14630527069),(1415,12986944728738331623453),(1416,1013431426757615773),(1417,1116992770998689846),(1418,10469777441),(1419,120960977436859),(1420,20065632262),(1421,2140029502325308604422),(1422,846779546363879592),(1423,101716571013289),(1424,842269349196808334),(1425,224308023312483),(1426,4464639043075850993704),(1427,12987016787981838319633),(1428,1094501167718318230),(1429,1053962723422486682),(1432,119857237205085),(1436,53199082463666751791022216),(1437,842274846889312426),(1438,121510666248348),(1439,13872496542763753201720),(1440,120410080772283),(1441,15503081578),(1442,134156727500955),(1443,990912328102273181),(1444,123152886276113),(1445,123709286916241),(1446,1085466478122492072),(1447,132503232192687),(1448,130304678682797),(1449,1085496717980590253),(1450,103366643867802),(1451,1711429987989159965),(1452,1053944579802652841),(1453,13577348635934797389872),(1454,13577348635934797389871),(1455,65289410570967669760229521),(1457,134155586912370),(1458,119853948723275),(1459,1630365194696540202),(1460,136349643120727),(1461,990912328639144093),(1462,129204227498030),(1463,1035946675981107400),(1464,134154512908402),(1466,846779546565165170),(1467,102816283967639),(1468,7626485627525553365355790273511464),(1469,34155733450810477590773809),(1470,11437499272096421175318),(1471,2039904),(1472,2039920),(1473,1974367),(1474,3357663246472329019406),(1475,1099011915446182062),(1476,96768767647783),(1477,85768014356507),(1479,1878060425422651434),(1480,1630414672786972714),(1481,28454928443),(1483,1441184870067273776),(1484,11806425148020893278240),(1485,4464621024276342235168),(1487,747786514375139103323181146126),(1488,1080965627274182828),(1489,594274089419844137426158207116),(1490,1099011913835569335),(1491,14497276083),(1492,806196014372839450),(1493,34156102430726847872761873),(1495,222657614946376),(1496,36574323094913422660829256),(1497,896331460222980056011221336171),(1498,36272091640024608841080881),(1499,133605831172283),(1501,6126025544605040431963892701560870),(1502,98967926202513),(1503,224306882388040),(1504,36271648864101102483046444),(1505,103366643851421),(1506,9150666051479267631279),(1507,10847144907794660253719),(1508,1842038771873669164),(1509,1414224295198384181),(1510,133603280773277),(1511,940945655496914586780666634288),(1512,50180425800181033961131493015947657256),(1513,108203325476538538166509615),(1514,133605428519099),(1515,1914089222441812010),(1516,1116992769454735392),(1519,3579087224650907090984),(1520,15053088153034193207368),(1521,96768768688167),(1522,891425031574052344718489354278),(1523,11437526291494759424041),(1524,108211921663782136115421222),(1525,8855504637700055998634),(1526,1855517135364096048),(1527,91276187042908412123127846),(1528,9150679559526484951190),(1529,3579087224650907131951),(1530,72845455256526777952116878),(1531,65289410679054060817121425),(1532,936862535235256395),(1533,103916131229862),(1534,508958438899179552),(1535,133605831172279),(1536,101167352111273),(1537,65289705903524282327285908),(1539,4206118886174890213382),(1540,842272098311438490),(1541,1711431636585504828),(1542,113260167282749),(1543,108202661326189092844003375),(1544,788225053955334286),(1545,842269349196734606),(1546,824254950418817166),(1547,4169387533112218869792),(1548,12618469225971206258775),(1549,833266547921584281),(1550,34156139337732942140399648),(1551,131951865233469),(1552,127005942538409),(1554,6491118844266153455190125421264910),(1555,16241336437),(1556,436900295977967656),(1557,66498483964537087903039633),(1558,66196547657538609962229900),(1559,65288783476248604570755222),(1560,297140974715045566830726447156),(1561,127005942538286),(1562,111225640025564664534827056),(1563,4243174508307478405146),(1564,26297014516404308202872842),(1565,13872496536165609562167),(1567,111829881506892948957519927),(1568,7674566190327541407759),(1569,1053962166686457949),(1570,124259109585010),(1571,936862535504150543),(1572,34759827421229969580310534),(1573,13651707570481151828023),(1574,931005871798913197877985361976),(1575,931005871798895159290219675704),(1576,8855491099955487432747),(1577,131947905556559),(1578,1080947480969617441),(1579,10201341985),(1580,8855473044873370263623),(1582,127558852329543),(1583,1116978477548707933),(1584,114856808354500720858873916),(1585,34155733495850322625019936),(1586,8523418197380820164758),(1587,6752319075129433923726),(1588,36574175471425635465281592),(1589,7969961814929762943129),(1590,13577312603838504894481),(1591,4280153590688689913918),(1592,119857236893723),(1594,133605092688055),(1595,11142342361366476963878),(1596,1035946124346056878),(1598,129207382008015),(1599,35062427860562944377454624),(1601,116010759012502),(1602,16644964449),(1603,6789108968389319205000),(1604,8670987648569691291822),(1606,56825306493165181198278796),(1607,102816619511962),(1609,102814739865633),(1610,62871558931738411075223692),(1611,8671005662968670707854),(1613,8634004018602950934590)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563740,get4 s2563740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8b43a586a30ff9 0x1d7426e87610b26 0xbcc401439d8ec6 0x22b42778a6f13fa) (w 0xa4c2db86e90f9a 0xf4c2e8823d0522 0x13741ce816f0f1e 0x2a642a3875d0a16)) (q (w 0x8b44308b830ec2 0x1d8c3b2859301ae 0xe7627583910ebe 0x1f6c2788a711609) (w 0x1b3436787cd0e12 0x1d7428584dd0ace 0xe5c3b08a990a8e 0x1d7c275839d06ea))) (q (q (w 0x35c116886101ba 0xe443b187650b26 0xf2e1908916873b 0xf6e06e886d1536) (w 0xadc21d87e30e31 0x15140ae87e10ba2 0x1d3c56885390a86 0x220c48b889d0212)) (q (w 0x90416986650f9a 0xdac37986e90dd6 0x10f41e587ed0e4e 0x35c43080dd082a) (w 0x2ab43a943f7845a 0xaf43a782810512 0x16dc37986651052 0xfdc26c80d5047a)))) (q (q (q (w 0xf6c3ae84e90a16 0x3742eb85df0ec2 0x164c06b822d10c2 0xe441ce87630eca) (w 0xfd61fa8860873b 0xfd44308a9b0459 0x2ad43a943f78722 0x10ee0de8716881b)) (q (w 0x16dc37888a90ada 0xfdc3ae850b047a 0xe5c1cc838b0ec2 0x1d942c9839d06ea) (w 0x35c3b1822d01ba 0xe4606e85dd0722 0x1f6c2dc85911541 0x1c9c12084150d7e))) (q (q (w 0xe7606b80dd087a 0x1a3c1fbc5df0ec1 0x11b418780dd073a 0xe761c883c308e2) (w 0x1c82222c085081d 0xb3c4c984db073a 0xf0c3af87651296 0x204c390439d8722)) (q (w 0xf0c23680dd073a 0x1914296439d8722 0x13fc08084db043e 0x175c18482ff0556) (w 0x7444d586c48557 0xf8c26d858b0a5a 0x11b62eb83bd14f6 0xaac2cac4e70c9d))))) (q (q (q (q (w 0x2544394846d05a2 0x8f4505830f063e 0x177c3ab87610a8e 0x35c439839101ba) (w 0xaae1ce87650ebe 0x1cea236c7290ead 0x1f8c4a6871701de 0x191606a80dd0bae)) (q (w 0x136c327848b1265 0x191432d88ad0d1e 0xe4426c8a0b061e 0x37411e85df0ec2) (w 0x1cea322c0d70eca 0x210c06d875316d6 0x243c36b86650fc6 0x21c438b83bd037a))) (q (q (w 0x8f432283750732 0x1d9415585df0ec2 0xe7443980d70ebe 0x3742ee839101ba) (w 0x263c48b87fa8557 0xe4406e83c31016 0xaae155880d0556 0x87c1e3807912a9)) (q (w 0x16ec28485050202 0x1b1435f864d0fb6 0x136c34782e70bae 0x21b41738a9f061e) (w 0xf1c4c9439d882a 0x1d841ce84e70b77 0x10cc39382410bbe 0xe4406b822d087a)))) (q (q (q (w 0x3742ee87650ebe 0x163a1cec2ab10c2 0x2a6c27383c7174e 0xe44430822d073a) (w 0x7442c6439d8556 0x8f42eb821d0b6e 0x1b5c367864d0fb6 0x151c3b2850b0ace)) (q (w 0x267c3ae84e70bba 0x1d8448b83b900f2 0xe5c1c588710e86 0x3743af839d06ea) (w 0xaac43080d7045a 0x136c4c9439d8722 0x23dc37487cd1306 0x9043ae82d3080e))) (q (q (w 0xf2c393886d06d6 0x35c20a843d0866 0x177c3b087650722 0x218411685dd073a) (w 0x163a1e5c2ab01ba 0x103c02f8aff132e 0x2a6c3ae850b101e 0x1d843b283910796)) (q (w 0x37443085dd0bbe 0xaac116836b05a6 0xaac4308391078e 0x191656d874e8b1b) (w 0xb4c1b485370d62 0x2e9c03c840b0b1e 0x16341908769078e 0x203c54d875d0a16)))))) (q (q (q (q (q (w 0x177c3b287610796 0x35c00880dd0bba 0x8b41ce839110c2 0x203c3b240118556) (w 0x1c5a1cec0dd0bba 0x8b406e80110732 0x3842fc43cb8556 0xf2c04281bd0e4e)) (q (w 0x17743b2850b073a 0xfd41dc899f0eba 0xe2c43887430ec2 0x8b40088375072e) (w 0x175c1c882ab10c2 0x140c2db401181ba 0x1bfc32687db043e 0x10444f680790e0a))) (q (q (w 0x175c2ef82e50ec2 0x35c008847701ba 0x1d72155c5930ebe 0x1d84155816f82de) (w 0xe742ee85df0eca 0x1d8c23b84eb0ebe 0x125424b82d1122e 0x29a2155c0dd0022)) (q (w 0x76437c875311c2 0x15ec462870903a2 0x119c03c89c909b6 0x102c20883ab08ca) (w 0x125c48b80d708ee 0xe4600880dd0b26 0x1d4c1e5c3d70e9d 0x193403c8b7d0d62)))) (q (q (q (w 0x11a4379831300be 0x142c4e485b708ca 0xb4c172875d09d2 0x1d943b085930722) (w 0xaac1ce85dd0bbe 0x125c3b180d705a2 0xaae06e8011092a 0x1ba410e895d0b6d)) (q (w 0x13bc35a87cd0c9a 0x1d8411e850b09b6 0x17742ef87651326 0x1f1416982e50eba) (w 0x175c06b891705a2 0x125c1898079092a 0xaac1e1801101ba 0x37424c873a8557))) (q (q (w 0x151c4f543918022 0x19cc2db875f0dd6 0x11dc3ae84e90a16 0x1d840088c2710e6) (w 0x1424467439d8556 0x13ac3af84ff0a8e 0x203c1ce82e3126a 0x11dc6138b830ec2)) (q (w 0x125c16888730cfe 0xaac06e8011092a 0x1d3a1cec0dd09a6 0x133c00843f5834a) (w 0xa54460446781ba 0xc3c232899309b6 0x19fc23b82e306d6 0x125424b82d110e6))))) (q (q (q (q (w 0x1d842a3839d0722 0x4406e82ab1706 0x4424a875f0b2a 0x11d21c8c39d01ba) (w 0x16dc2c883c91542 0x260c28587cd0dd2 0x25b426d82d30eba 0xe4419289cb126a)) (q (w 0x19fc24b8b830ec2 0xe7406e88730022 0x17741558765101e 0x2a640b742ab81ba) (w 0x1d7c2758b830ec2 0x8b43b1876508ee 0x5be155801110c2 0xe4600883411391))) (q (q (w 0x19341eb8b7d0ea5 0x16dc35886f30e9e 0xb4c02f823d00ba 0xf74189840b00f2) (w 0x142c1c882d1122e 0x35c1ed875d09d2 0x1d843b280110b26 0x8b41a8816f1706)) (q (w 0xaac3b180dd10c2 0x5be00880dd09a2 0xd4627389310b75 0x8b400884671536) (w 0xe46155886102de 0x24c44c9891b1391 0x16443eb8982873b 0x2e9c205858b05a6)))) (q (q (q (w 0x142c233823d078e 0xe7426d84e50eba 0x4406e85df0ec2 0x5bc430876501ae) (w 0x2aa2008c2ab0722 0x5bc06e80110872 0x1774155822d10c2 0x5fc014401181ba)) (q (w 0x1e045ab878281af 0xcac1b940dd8e7a 0x8b63d187a082df 0x1d62155c01117b1) (w 0xf6e1d583919936 0x1d6a070c0e10e4d 0xa9451a40e381c6 0x119e43284b48873))) (q (q (w 0x14c425a82650ed5 0x1fbc36086470df2 0x151c1528b931056 0xa2411642658022) (w 0x1dac4f28702845b 0x44144876106fe 0x2ea437644958ebe 0x12a224bc011054a)) (q (w 0x2814272834d1262 0xb2c16684a28a07 0x424319819a8b1b 0x152c4f145958022) (w 0xd340ee45bb8962 0x17520eeca0509ca 0x220c42b859d0b76 0x25944158391095a))))))) (q (q (q (q (q (q (w 0x443af82a50ae6 0xa241f6875b0eca 0x176c2ddc4770eaa 0x13bc2d788428baf) (w 0x252436482db02e2 0x1abc2ce85d50962 0x251c332888310ae 0x2594415870d095a)) (q (w 0x1d543b2875d0c36 0x4415282890eb6 0xd0429c84db0bf3 0xf74251832f069a) (w 0x14ac0ee89750756 0x16342b084770bae 0x175e3ac85db0bbe 0x992327c28918c1))) (q (q (w 0x1d843af8265862a 0x17fe00885fe8cbf 0x29e14780a7092d 0x175c23b865f0ea9) (w 0x1a8e2eb87608cbf 0x11dc1448b8b092d 0x127c17789d4892f 0x174c2cf859d141e)) (q (w 0x186c33284770baa 0x4415289651106 0x1d9435184970512 0x1d6c2588abc892f) (w 0x174c3b08a0f0eaa 0x220c30d86650baa 0xa94415885712ca 0x125c3b282890022)))) (q (q (q (w 0x125e3ac85d708ee 0x27cc281849f03b9 0xb52351c4970cbe 0x9a40fc86e305f6) (w 0x14e429f84db0286 0xa2438384ad07aa 0x1d6c1878311069a 0x1174251875d0ec2)) (q (w 0xa9423b83ab07ba 0x1d544ba80110b5a 0x1abc32f85dd0b1a 0x259438685fd0d22) (w 0xa942b986a30c36 0xb5600884970bae 0x14b44ee82d31479 0x19dc45688a90f86))) (q (q (w 0x151c1bf86f90e02 0x1d621eac3150ed6 0xa942fd42d585aa 0x444f744978022) (w 0x197e26782d48baf 0x1d6a351c6f91815 0x7742dd4495892a 0x213a2ddc7590cbe)) (q (w 0x1e24396864f01ca 0x270c3d6464f8022 0x176c24a864e8d5b 0x11dc0ee85bb0886) (w 0x16ee32f82d5082a 0x264c1d582a50721 0x278c2fc464f89ce 0x12b442b859d0962))))) (q (q (q (q (w 0xa942b9875b1056 0x136c1f682890022 0x1d9429585610a72 0x1d741ef87608bf3) (w 0x1d9415285f90eb6 0x105423b87550022 0x1d641a0834d065e 0xf8425184770c9e)) (q (w 0xf7e2dd865f05aa 0x11dc3aa85db0929 0xb541ef865f082a 0x154c1bf8496892b) (w 0x2b2c2ea812702e2 0xa941448a390872 0x1a94332852b065e 0x1054262869d1106))) (q (q (w 0x1d6c62b801108ee 0xf7c22184950eaa 0xb541f0865f0946 0xf7e383876085ab) (w 0x1a6a24ac3150d1d 0x1d6a24bc8630bae 0x21404c45bb962a 0x314c3aa45f980d6)) (q (w 0xaea32fc5fb0c9f 0x4432f46a5836e 0x1afe62b875a8cbf 0xb9627282e50231) (w 0x9aa362c9830eb9 0x177c25246cf9716 0x264c26d84948da3 0x17fc37c83ab115a)))) (q (q (q (w 0x1cf43c1829501ba 0x271206ec7790f02 0x1cea369c0110676 0x259236bc72701b2) (w 0x1d1c18a8547171e 0x18840a18c0d052a 0x20043698c1f0502 0x1b4406e8a810022)) (q (w 0x1294267847705aa 0x1bae1e389748da7 0x2d5a369c6d70da5 0x443af87610df6) (w 0x1af42c889908ddb 0xc544b28c6f111e 0x1cfc3a387490de3 0x1bb600888010dda))) (q (q (w 0x10445f884fd05d5 0x1bb40f780870462 0x11dc06e86d3087a 0x1b442528b3d05aa) (w 0x125445f8b5681bb 0x1de43c0873d0f06 0x1b4c5d286ec8da7 0xf741f2893109b6)) (q (w 0xb5423b86d101ba 0x1b4616a875281bb 0x37459e85030dd5 0x3763ac84a5099e) (w 0x1bc2281c2a91731 0x177406e46d38022 0x7a41f840dd894a 0x442fd875a87e3)))))) (q (q (q (q (q (w 0x18ce0088632894b 0x12d400a802d0155 0x1a6c33b886506be 0x4418a8381098e) (w 0x1d6c3aa875f0e2e 0x9ec1f88278805b 0x2e423b802c87e3 0xb616a80dd0bbe)) (q (w 0x278a33bc0890461 0x1bb63b28391084a 0x2bb413883c70b15 0xa6c14c89a701fe) (w 0x7242ed80af1556 0x374368802d0de3 0xb437886e6805b 0x1d6406e85df0da2))) (q (q (w 0x1bc60f988d4805b 0xddc1bd86ed0fed 0x582252c011094a 0x12943aa46ed8042) (w 0x226c3ad857307da 0x129623b802d0bbe 0x129237dc0af1499 0x111462b44a58bb6)) (q (w 0x1fc41978bb08dff 0x12c437f84150fce 0x1fbc447869b0756 0x1d7c3b28751047a) (w 0x18fc0088c5707da 0x1d542b984770ece 0x2352252c02d094a 0x12940f786fb0182)))) (q (q (q (w 0xb5406e802d0ea6 0x223a016c5db0eb2 0xb41a844a583b6 0xf6e1ed8974805b) (w 0x127a016c5db0059 0xb42f084cf143a 0xadc48744b181ba 0x22b442b86cd10c6)) (q (w 0x1b32361c37f0d86 0x544487801b08ce 0x1384354862f14da 0xa44361868f0a62) (w 0xf542a3837f0526 0x1e043c1877d062a 0xf560c584ed0ef2 0x1eb424a88bf0ed5))) (q (q (w 0x125c3b044678f56 0x3405044959422 0x12543738c5704b2 0xa6c06180ff08ce) (w 0x293c5e68281018a 0x1d5426d85dd08ee 0x15cc2ee83d5078e 0x7cc2c5446788ee)) (q (w 0xf541e384670b7a 0x119e23b85730bba 0x3fa24ac1130a49 0x2bac5e6829b130e) (w 0x15cc23b83d508ce 0x12c42ee802d05aa 0x110c2eb43d581ba 0x243c60e86cd0e56))))) (q (q (q (q (w 0xc540db837f0a8e 0x1e043c1877d0e9e 0x17745e684678ef2 0x304378449788ee) (w 0x11dc2ee8467092e 0x37416a84b107aa 0xd4416ac759005a 0x13121eac5dd06a3)) (q (w 0x1b4c42b87ad18aa 0x105440080111056 0x119c1ef87aa88cf 0xf6c40084150886) (w 0xf543aa858d1002 0x11dc01682d506a2 0xb4273856e805b 0x1882016c75905aa))) (q (q (w 0x2a3a16ac2bd0502 0x57406e8bcd0182 0xd0444540c1805a 0xf844ba4351869a) (w 0x30436843d587ba 0x1394172839c8183 0x136c5e9875c85cb 0x1abc01683271392)) (q (w 0x1d843a880110e1a 0x177c172874f0942 0x1d9406e802d0182 0x24a2172c0c10ece) (w 0x2c4454043db847a 0x29aa06ec0dd05ca 0x14242b881ad0c0e 0x1d94008823d118e)))) (q (q (q (w 0x50c37584150ea2 0xd1c1a683410a7e 0x1d3c2c683d50946 0x3740ee80c10ece) (w 0xb9606e85e1005a 0xf7e01681dd18f1 0x119e1ee83e51749 0x30406e83df05c9)) (q (w 0x3762ee80c18da2 0x110c3ad8c570cbd 0x176c3b384770dd6 0x128c06086d106a2) (w 0x163401681dd07aa 0x22441142e581ba 0xd0436885591302 0x163406083d50946))) (q (q (w 0xb9401680dd03ba 0x10ac2128802805b 0x1cec06d87168183 0x376008894281b7) (w 0x1faa0eecb650ebd 0x441ff42e58022 0xf7e00884c887ab 0x11821ffc0110989)) (q (w 0x4422f44618022 0x1176008845c88bf 0x130a24bc011098d 0x4420144a38022) (w 0x101600884048807 0x118a200c0110801 0x441af44638022 0xd86008836086bf)))))))) (q (q (q (q (q (q (q (w 0xd8a1aec01106b9 0x4444c43638022 0x130e00887f68963 0x199a262c0111281) (w 0x444b844c78022 0x149600887ee8993 0x186a2acc0110fe1 0x44386456f8022)) (q (w 0x175e00889648b1b 0x1762303c0111055 0x4400c45d98022 0x9be008826e8033) (w 0x27da30dc01113f5 0x44513465f8022 0x1b0e00888348ccf 0x1f9216fc01105bd))) (q (q (w 0x443fc46d18022 0x1bae00888068da7 0x276a156c0110559 0x4414f46f18022) (w 0x1bfe0088a3a853f 0x17ea108c0110421 0x4440445fb8022 0x1bf600886fc8e03)) (q (w 0x1a521f4c01107d1 0x444db46958022 0x1c360088baa8e07 0x2412394c0111725) (w 0x44458472b8022 0x1cf60088bfc8e5b 0x179239fc0110f9d 0x4430045e58022)))) (q (q (q (w 0x1d0e0088a6a8c03 0x18d23a4c01110fd 0x440fe46358022 0x1866008861883fb) (w 0x305a3a5c0111735 0x4461b47678022 0x1e3e00887be8ed3 0x31ba3ccc01118d1)) (q (w 0x4418347a38022 0x1efe0088b0e860f 0x25a23e2c011118d 0x4450047cd8022) (w 0x62600881888f9f 0x318a3ebc01118fd 0x4440a47e18022 0x4600882268fc7))) (q (q (w 0x100a113c6470c0d 0x11b43a847e58d16 0x1b2e3658a5288db 0x2f923f5cae90349) (w 0x10b433747ef8202 0x8cc6194427884e 0x1fc628182bd085b 0x694546815909d5)) (q (w 0x78c34247f78382 0x1a1604488a283c7 0x1fe61bb847b092d 0x234a3fdc4770ed5) (w 0x48c0ca47fd82ea 0x14841288140832b 0x8cc0fe4141822a 0x6560ca8bd083fb))))) (q (q (q (q (w 0x148633286371849 0x3dc11a82830575 0x41c0a2814b0bde 0x18dc0cc81970206) (w 0x128a153c2a70cca 0x200e20e860710ae 0x14a403c7c90141 0x14a404c0990f92)) (q (w 0x11c04c480b818e 0x184e30980f6808f 0x149433286f9142d 0x203615282890ade) (w 0x1cb2407c8830bad 0x14945f6481383b6 0x1d9e1548766902b 0x140a40dc14d04dd))) (q (q (w 0x24f41b84823852a 0x57401b81ab0a76 0xc1417f89349057 0x20b60f68b76860b) (w 0x2caa2fac5f506e5 0x1fea418c0b500c2 0x16fc2c547fb8502 0x2106129822a906b)) (q (w 0x2bd2425c5931239 0x3722abc53b0aae 0x93411540dd8762 0x21861a08326909f) (w 0x2fe2346c68d0809 0x5ac13648678056 0x542f1426d82e6 0x21ce35e8ab890e3)))) (q (q (q (w 0x281a43acb590e9d 0x1e1c3af487f8a4a 0x1dfc3a4876c8f0f 0xa843bd476d973e) (w 0xec420248878f0a 0x14e419f89949117 0x22560ae82d49127 0x15aa44cc8a90bb1)) (q (w 0x22a441c489b837a 0x29a41cc5d910fe 0x120c2f240a78906 0x228e0ac8c108bcb) (w 0x175a456c68b0809 0x27042b748af9496 0x22ce19284749163 0x30aa45bc91f0bb1))) (q (q (w 0x11f41ff48bf8942 0x8c1d080529183 0x231603580ca8743 0x231e07d80fd039d) (w 0x1c2a464c6c10bb1 0x692385c5470a4a 0xc7c577411d823a 0x233640b836f06e2)) (q (w 0xf7a467c389092d 0x6f463648d386fe 0x239609489d091c3 0x22da476c67b0c0d) (w 0x18dc3b648f5862a 0x23de40785d48edb 0x23ee20b841b0cdd 0xde61be83790cdd)))))) (q (q (q (q (q (w 0x181a481c48d0bf5 0x23da3f2c2d90fca 0x164c37e48f78512 0xdc417f8a76920b) (w 0x76c1f442ff86de 0x184273893a920f 0x24260ae8a1f022e 0x1e9a48ac1db0bad)) (q (w 0x1d8c44382a1101a 0x1e4465820d15fe 0xb8404c872f0eae 0x127c24c82ef001e) (w 0x22fc4a884d908ee 0xc3c2ee80ff00ea 0xdc1b882d302f6 0xa402642a18732))) (q (q (w 0x1a2170c341001e 0x84a397c09b0406 0x81c397808f00be 0x229417685871056) (w 0x13401b83710656 0xf941f380ff0052 0x157c377891b05a2 0x5ec1a082ff05c2)) (q (w 0x1d841508399006e 0xa863458606840f 0x7ac3b142e187aa 0xeac1d8806903d7) (w 0x134049809105c2 0x1a841a280ff0eb2 0x105421e89510eae 0x5ec0ed820709b2)))) (q (q (q (w 0xe6401b837105a6 0x81e24187468123 0x26a350c8c90a65 0x2b440ae895115e6) (w 0x163c549844a8e5f 0x11843b182070b16 0x1a1c32386c10762 0x10f43ab86070bb2)) (q (w 0x1cbc2bb84d9082a 0x3fc031805700ca 0x76c3ac80b700ba 0xdc4169817b061e) (w 0x81e1cc80a3006e 0x11a418f895109b1 0x1d8c1508a2e8897 0x83c032858b08d3))) (q (q (w 0x1d5c01180d3040a 0x1054267843d12a2 0x76c01b837105a6 0x1d41cc817b0896) (w 0x2fc64a849e8d0f 0x81c07f868709b2 0x5ec1cc80910896 0x1c0c3b24091806e)) (q (w 0x76c43f40bf8ea2 0x7040e48090840f 0x18844784091838a 0x5d40be809301a6) (w 0x1d3c1cc8ba3009a 0x14143b6856e8127 0xac0d680830342 0x17f43c7830681a7))))) (q (q (q (q (w 0x15bc40886470df2 0xc1e27586070a4a 0x8c408086330331 0x96c18381f10897) (w 0x34c04b8233026a 0x2aec2268415035a 0x96e015844f03b6 0x13ac2b785070ed9)) (q (w 0x16c115858b0342 0x34c12d8059012a 0x2aec0d68ae70c42 0x113c22385ab03b6) (w 0x2bc45f40958056 0x5f414e82a300d6 0x12dc0228951012a 0x231c3a7809306d2))) (q (q (w 0x29dc2ef8321068a 0x24e048844d12a2 0x2564438287172d 0x34e2c0845d0f49) (w 0x1d6442882ad0f09 0x74404a80d307e6 0x2dc119808f00d2 0x196c2c686dd0d16)) (q (w 0x181c323873b0a4a 0xab43ac408f83b6 0x23c04d8079110e 0x14ec31084db0e76) (w 0x1340c0817502fa 0xbb42c380d71746 0xf941f388a50eae 0x6b424f891b05a2)))) (q (q (q (w 0xd041958477061e 0x23e169874f09b2 0x134050817f1741 0x23c59e800f00d6) (w 0x13642ef809106d2 0x22d2047c3990126 0x28404c8ba10106 0xf9c03584a8812b)) (q (w 0x23c1b88045012a 0x177c26c85dd0682 0x23e04883990126 0x20c04a80590895) (w 0xb0c5d088b50e9e 0x3c0268a210056 0x177424c86ef01ae 0xc7c4a885df09b2))) (q (q (w 0x2440d68399011e 0x8c40318474811f 0x22d44b180830e1e 0x1bbc51082e31742) (w 0x282c2ef85dd099e 0xe641b7836b008a 0x22d2049c08f0122 0x16404f8ba10896)) (q (w 0x6b4267809500aa 0x2563a785df0bba 0x139420a81db08d1 0x73c2ad812d0a02) (w 0x1d5c58083530302 0x136421e89511576 0x10416981db012a 0xdbc1b5802b008a))))))) (q (q (q (q (q (q (w 0x2441cc85df0bba 0x1d3a020c093011e 0x164c2be40458386 0x2460ec826e811f) (w 0x1682049c1c715d9 0xa2447b85d107b2 0x2d7a04ac5250df2 0x4b440f40b781d6)) (q (w 0x322069c15d034e 0x142c35840d7815e 0x19645a681a4825b 0xdfc396417583c2) (w 0x2454471864082ff 0x217c60541818ec6 0x27743b041a1857e 0x1c520d3c75f0eaa))) (q (q (w 0x6dc48741e1883e 0x1d84475856884b7 0xa61a2802884df 0x1d6a156c2a90c0d) (w 0x6dc0d042c3961a 0x76c3b0875b0eb2 0x35402586e68343 0xd1616185fa860f)) (q (w 0x14ea1b4c80f0ed5 0x45450f43e782ba 0xbe45e0441f84a6 0x211442086ca888f) (w 0x24ec4d68061130a 0x3fa225c1ef12b2 0x100a226c12f1196 0x22f43af444f80fa)))) (q (q (q (w 0xdc2234c5250df2 0x1d3219fc373067e 0x324c2c88c5f1176 0x139446a8b87015e) (w 0x20c1198ae51102 0x44254c1ef1032 0x2a043ab8301083a 0x12a225bc5db082a)) (q (w 0x1644106825d05ca 0x2c545d281150466 0x194118822b1662 0x7bc02e80b5015e) (w 0x8cc62b8b02899f 0x220450f808315fe 0x293414081ef022e 0x2354272844a8a0b))) (q (q (w 0x29340bb81ef0a0a 0xb9c389444b925a 0x112c25487388a0b 0x4425b85db099e) (w 0x8c2225c75b0bb6 0x12a657f8a51089a 0x5dc14087dd0b22 0x92c267892d149a)) (q (w 0x10be07281ef085e 0x24b40bb81ef0951 0x2f543d344a9949a 0x12de2c889a70fae) (w 0x133c52682810952 0xc042ed80e5085e 0x112c04585db0a0a 0xa0425b442f8eb6))))) (q (q (q (q (w 0x2e9403284a8896f 0x1d340fe822a8953 0x7bc25b86fb0fa2 0x1054540830083fb) (w 0x62407284a903fa 0x112c045875b085e 0x76c2ef87550bb6 0x20b40bb87d081cb)) (q (w 0x24b40bb844c83fb 0x224427e816e8603 0x3fc2c188ff1246 0xc0405a812f041a) (w 0x16fc42282cf0462 0x5be0f7822b0952 0x224401c8399135d 0x179439d442f9102))) (q (q (w 0x112e15e865d0eb2 0x112c06a804709b1 0x178442283e302de 0xa6c05180b500ae) (w 0x8cc1408301134e 0x83407f85bf04ba 0x8c4115812f0952 0xb3c217404783de)) (q (w 0x17d42df85e1108a 0x209c05a892309fa 0x3fc0238a4d0c7a 0x4bc254820d0b06) (w 0x2b940f782310456 0x24ea023c1ef0456 0x119c065405780c2 0x12602488170086)))) (q (q (q (w 0x16ac2ee86bf0341 0xe40248979059a 0x58452b8537103a 0x287c48481150e9e) (w 0x15404180890502 0x7f407f882d0b22 0x83c02e81ef1812 0x11c3e880570952)) (q (w 0x25e41cc80388093 0x5842728537103a 0x1d840ae84688073 0x16ac2f082cd0072) (w 0x164410780490b7e 0x224254882d03fa 0x11c3e8828100ae 0xe607281db0eaa))) (q (q (w 0x8ac11883011499 0x10741ff404783de 0xf0c63284e68093 0x6dc62840579066) (w 0x456126893e81cb 0x20820a0c1cd0281 0x3bc45f4161855e 0x106078804081df)) (q (w 0xf9a078c2a918ed 0x55c29a416f96a2 0x73615288f68343 0xe420f7c2a90c61) (w 0xaa429041fd83b6 0x6262d68188841b 0x155a12ec2af0b29 0xc3c3e342af82ba)))))) (q (q (q (q (q (w 0xc0620e82e4859f 0x23921c8c23d0ea1 0x216402443e3835e 0x194a1f3c75b057a) (w 0x26e444e428d851a 0x1d5c3b287610eba 0x1d8a225c805085f 0x240c392446987d2)) (q (w 0x33436b44a98da6 0x60c06644b781aa 0x2b7c09c8aec8307 0x1d643d787528273) (w 0x5660ac811c899f 0x14861e381f30b1d 0x301a1a2c8010689 0x7de110821f03ee))) (q (q (w 0x16ea29ac1db0e7d 0x1d92067c0d5019e 0x2cfc3b245578722 0x2e2c30c45838eba) (w 0x163e11e84388b0f 0x133c21dc43b0ec1 0x16560428c86899f 0x342d0c7e70bf1)) (q (w 0x1d6a2d5c0d518ae 0x6f439f4345868a 0x18ce04280688c63 0x14e231ec2d907a9) (w 0x1012320c4d910c2 0x1e32329c2210c96 0xeac200465998b2 0x1a1e1bf87828cbb)))) (q (q (q (w 0x199a1e1c3c30e41 0x2efa365c35d0666 0xffe1ff83df06f6 0x9a400d81671449) (w 0x92c3b2416784d6 0x8cc56c87138e4e 0x2ee17b80ba8e2b 0x25a000c0010101)) (q (w 0x17c02c8271163e 0xd8c54689b885ef 0x181c350867b09b6 0x1d540ed802b0346) (w 0x11a2390c1430eae 0x23f447487650586 0xd2c3e4867d1462 0x76c028804b0352))) (q (q (w 0x12e5de800d01f2 0x1d544188b650e41 0x284030804b006e 0x1ac0068c870b2a) (w 0x2bc1eb875f04fe 0xe9461687588097 0x1c842b883150086 0xe843aa85ab0aba)) (q (w 0x4f421f85e1006e 0x1d7c0258259025e 0x2bc17b83d704fe 0x16ec3ad800d01f2) (w 0x10e14080d5177a 0x2d043ac83b103f9 0x8c2d583290eae 0x1ac06680c908ee))))) (q (q (q (q (w 0xdc6498bcd0ec6 0x2ab406a85bb0eb6 0x4bc40380cc8097 0x1440d480af00d6) (w 0x12c097cbbd001a 0x10e06a85bb0086 0x3407c812f1671 0x237c5b8404b977a)) (q (w 0x264030870b0b22 0xf5c077875f12a2 0xa8c17b80af00d6 0x3407c81db0502) (w 0x1af45c88b40825f 0x1d5447a89150eb2 0x1d7c47580370286 0x4bc556804b0c42))) (q (q (w 0x10c2ef85dd0ec2 0x12da021c1db01aa 0x1d8c02c890508ee 0x1d940578bcd04f2) (w 0x177c2ee88eb0dae 0x2f343b1404b83b6 0xf5c2fb858c825f 0x1d4405781010476)) (q (w 0x62c4178889034a 0x14ba0fec25f03b6 0x14445083a711d6 0x9fc0a181a30a42) (w 0x2ef433e875f015e 0x175c35e81310536 0xa6456381130eba 0x87c0e8846d03b6)))) (q (q (q (w 0x8ec2c6885d0436 0x76c08081110ea2 0x2b1c14c8bbd03fa 0x2c9429740518e4e) (w 0x23ac38581b90223 0x92c15d85df0ec2 0x47c27685dd0eca 0x1af40d281430ebe)) (q (w 0x76c292865b0bae 0x10a419e8492823f 0x29a42978aa50862 0x76c3b188a1098a) (w 0x108c3f242598ebe 0x14840d0875708da 0x1c9c0ed824b04b2 0x1d7427384d30286))) (q (q (w 0x175c35e8883023e 0x6940d480370eaa 0x2b1c5de81fd00a2 0x12e436b80d90532) (w 0x76c06a82810d7e 0x1afc02580518e4e 0x112a025c051155a 0x302403285d90cae)) (q (w 0x22d41118225022e 0x11a2028c10103b6 0x2d43ac84830bca 0x86c0e88c090146) (w 0x155c2eb858d10ba 0x40402888a70ea2 0x304c0d28765006e 0x1cec0ed85df0bba))))))))) (q (q (q (q (q (q (q (q (w 0x12c2dd80ff02ae 0xeac5b840518502 0x76c24185ff07d2 0x47e0ed836881b3) (w 0x11dc239830f116d 0x2d413f8143023e 0x1d7c47580d90eb2 0x1d943b0828103b6)) (q (w 0x6862ef87550bba 0x194241858b08d1 0x6841eb80b50eb2 0x17743b2828103b6) (w 0x7f6014804e8343 0x6841cc817b006e 0x14407e8205041e 0x14606a85bb0e76))) (q (q (w 0x5ec01b8c1303f9 0x9419441a18732 0x1bbc58b40258052 0x2ab4029800f065a) (w 0x7f41cf832883fb 0x9655681a1004a 0xa54241811f07ed 0x2d0455687590ebe)) (q (w 0x16ec39d8051004a 0x10a012c0d50096 0x175a021c04b01f6 0x162413b84db10e6) (w 0x164446f876303d2 0x76c2ee880f0ba2 0x14614a875f11d6 0x238c2be85dd11bd)))) (q (q (q (w 0x7440f487630bae 0x20bc52a827709b6 0x97c0ed818b00a2 0x1465de81c10392) (w 0x17745fd85571029 0xa040d681db033a 0x1d9406c89108343 0x68413f875f0bba)) (q (w 0xa0402087550ec2 0x7245de820f040a 0xfa45a287628083 0x244206cc3d703b6) (w 0x17743b280d90906 0x814107804107ae 0x945de80510502 0x10c025873b0b76))) (q (q (w 0x10c5638bc2804b 0x10c5638b1d004a 0x1ac06b4041804a 0x12e21d873e8087) (w 0xdc14a80db0bbe 0x127c39d81db0e9e 0x2d5c441891480a3 0x127c39d84770ec2)) (q (w 0x36655b85df01af 0x17743b2829507d1 0x127c39d847703b6 0x36606c81a18ec6) (w 0x174a0f4c0a70ea5 0x1cec23b8591052a 0x76c29286f9093e 0x424028837083fb))))) (q (q (q (q (w 0x1d444c184f105a6 0x1d4c01c850b09b6 0x29c1aa8765073a 0x1bbc3ac802d0bba) (w 0x3643ae849f0e76 0x76c3b085d9100a 0x2a3a028c1a10bbe 0x134a111c753105e)) (q (w 0xff40fb4225913a 0x88c084822505ba 0x2943a984670ea2 0x117423080a31716) (w 0x11dc4c68979061e 0x127c39d86ef0eb2 0x1d7430386470ae6 0x20142b7864d01b2))) (q (q (w 0x177c0ed87610bb2 0x29602887570342 0x2e920fbc1090449 0x7dc3a881e90e1e) (w 0x1cec37787590316 0x201406c875d093e 0x177c0ed87610bb2 0xb420f4c1a103fa)) (q (w 0x29c3a9835108ce 0xde418b85f083ef 0xac1e6836106c6 0x7f61a8881f05a2) (w 0x9b4230801f11ad 0x2e2c2c386cf12de 0x42c0fe8753051e 0x1d441128101020a)))) (q (q (q (w 0x26e40f4874f03ee 0x1443ab80a50eaa 0x1cec377875908ee 0x181c323867b093e) (w 0x149437c80d90eba 0x1764402856f0bfa 0x6842ef81db0ec2 0x7c06b875e803f)) (q (w 0x12d200fc4d10bbe 0x13744c14051844e 0x53430c40a585b2 0x18c02c80ca81af) (w 0x1d8c4dc888a81b3 0x76c02541058eb2 0x1d944dc86c48097 0x6dc2b541a18ec2))) (q (q (w 0x2b345f785ea83d3 0x9720fbc2350472 0x14b20fec14b0062 0x13c2111c3310672) (w 0x21a2091c12b0246 0x1394245422583e2 0xee421b840e844f 0x196c10b884284b3)) (q (w 0x534292872b0e86 0x13743bf428f8512 0x1dc43b942dd8f02 0xc5e20e86d285ef) (w 0xd8a194c14d02c1 0x7cc1eb43318cf6 0xd8e23e880286a3 0x160a1cec8990ad9)))))) (q (q (q (q (q (w 0x10a63b083a191be 0x1c5a218c5dd0dcd 0x4f452340e181c2 0x221221fc22f0462) (w 0x1d9c3b043218642 0x11a233c2890897 0x11a649d806500c2 0x22ca25ac0b5191d)) (q (w 0x1d9225bc06100ba 0x76c635825507d2 0x10f439d829501aa 0x1cec24185bb0dae) (w 0xedc12c87590ec6 0x36c1d1839f05a2 0x16ec21e8087081e 0x170c54043a38dae))) (q (q (w 0x15940e644f198ea 0x16ea2c3c6d10bf6 0x115456b45ab8bba 0x6dc1fc43d787ae) (w 0x6dc43f4455835a 0x175e57f8a888b87 0x6dc15488390da5 0x140409e89f48553)) (q (w 0xc3409f8528827b 0x15641e985ce827f 0xaec4d8866f0b3a 0x145429286f90cb6) (w 0xc3629286cd0ad2 0x26a294c1db1171 0x19402d8c091196 0x1a40368c088bef)))) (q (q (q (w 0x158c2e8406d8bee 0x16cc37a45f78576 0x14ea2d9c2450492 0x5bc52a45ff97d6) (w 0x1866378876082df 0x1d920dec1bd0e3d 0xf1c56e467d8bb6 0x1b3e323845c8d8b)) (q (w 0x1463d580510f11 0x15d404ac6e50129 0xa2c29786eb14da 0x17f439486c10a8e) (w 0xa94144870b0ade 0xa9453680948dcb 0x15d46188568812b 0xa2c29786eb0dca))) (q (q (w 0x17f439486c11152 0xa2438583d90ade 0x151c0e68337054a 0x15d417c89ba8aeb) (w 0x1cb42b48239066e 0x199439488a91086 0xa2438583d90ade 0xa962a381cd054a)) (q (w 0x5ba2bacbb30e9d 0x10743df416f82ba 0x6c4123887e8dcb 0x22c430680ba848f) (w 0x123430387cd1206 0x1836120821e8177 0x59a211c423089d 0x95c109444f907a))))) (q (q (q (q (w 0x954115421380ea 0x80e10188808deb 0x22c231cc63905d9 0x29b44d8870b03fe) (w 0x26c411e88b083ff 0x1c8608b81888e1f 0x1c960d4899d06e1 0x2a1a1c9c2e30725)) (q (w 0x2cea1c5c9170716 0x16bc458472d82fa 0x223439682768e5f 0x2462396c117034a) (w 0x24320b1c1630106 0x9ea2dfc58b0b7e 0xc3c0a184730ff6 0x11ce2a3868f0a5e))) (q (q (w 0x1c2a380c1db0e01 0x2be44bf47398b26 0xf941ee858a8e9b 0xf9647687c287bb) (w 0x162e2db82b90ad9 0x1744454872f0ad1 0x198615f880f0cc2 0xfa43b48459115d)) (q (w 0x9a21f4c59303b2 0x19342fe8ab51712 0xfcc22f445983b2 0x12fc230472f897a) (w 0x11ec30e435d86ba 0x8c4a7447988f2 0x9a21c7c38f067e 0x11ee0ec8ab5031a)))) (q (q (q (w 0x1b4a3b6c5450399 0x1b4c3ad477183b6 0xeac34646d383b6 0x1e1646b82688d1b) (w 0xeac26d85790d01 0x223c2e386fe8af3 0x76c2ec86c10a5a 0x2a541f24681862a)) (q (w 0x2c6c31582db0cd6 0x1abc18a86a102a2 0x34c50a41518b1a 0x1d8a069c15d15a6) (w 0x2ca43b1415d951e 0x26b44938aaa85b7 0x16260f9848b0b12 0x1c406480270e61))) (q (q (w 0x36c07e80af0532 0x10ec103402781aa 0xae43e240718aae 0x1b3428a837d0ada) (w 0x27545e740fd8a4a 0x18ae15d82450492 0x296c1d589b905c1 0x76c068898f0646)) (q (w 0x1d5c4a884d5082a 0xb8636b85bb087a 0x13563378a6d0c55 0x14543e282b904dd) (w 0x196c36686f909aa 0x1c2c292859d0b3e 0x254419782e10ebe 0x1d8436b81db082a))))))) (q (q (q (q (q (q (w 0x16ec14a85ab0eca 0x14542b342e18e76 0x124426c84d506ea 0x1b3437c876b08ee) (w 0x14942ce859f0cb6 0x1d843af88eb0e16 0x108407e432f852a 0xf0c1cc87570eaa)) (q (w 0x35417786ef09b2 0xdd42cf858a8e63 0x124424784d909aa 0x1be43988a1708ee) (w 0x14943ed865b0d9a 0x142c14a80d50b1a 0xb8419780d10eba 0x1d8406d80d503b6))) (q (q (w 0x1cec2dd85ab0eca 0xdf401c855681a3 0x14540db839d0576 0x1be40128a170e9e) (w 0x29c29287530cb6 0xa5406887590906 0x16ac39d87610eca 0x16ec2ef80db03b6)) (q (w 0x29e4218752804b 0x1bf2068ca7d0f71 0x59a170c4810a9e 0xcbe09381d9046a) (w 0x1d8a1bec1c3157d 0x16943b141e583ca 0x12462d387628903 0x1d8a272c4e50ec5)))) (q (q (q (w 0x15cc27541f383e6 0xee61dc876289d7 0x1d8a1dec3bd0ec5 0xf243b143c18782) (w 0xf1e1e387628793 0x1d8a2c5c5a30ec5 0x15cc27441f183e2 0x168e4c9876289d3)) (q (w 0x1d8a2d2c92b0ec5 0x25fc3b145a790f2 0x1cc654287628dfb 0x16a23c4ca970ec5) (w 0x2aac3b145a98ae6 0x1e3e43d87628f1b 0x1d8a3d2c9cd0ec5 0x2be43b147a7943e))) (q (q (w 0x1efe52787628f5f 0x1d8a3e1cae50ec5 0x295c3b147d7970e 0x1f965db87628fbb) (w 0x1d8a3fdcaff0ec5 0x2ffc3b148019032 0x122e2458762900f 0x1d8a016c02d0ec5)) (q (w 0xfc43b146fb8df6 0xf6e1ed876287e3 0x1d8a407c92d0ec5 0x15cc3fb4811906a) (w 0x206652687628fef 0x1d8a01cc0390ec5 0x17943b1441f883e 0x11e02387628bcb))))) (q (q (q (q (w 0x60202bc0570ec5 0x14143b141818ae6 0x207e54187628a0b 0x1d8a1f7c3ef0ec5) (w 0x14843b143c38786 0x4162b981048a43 0x1d8a2b9c6c50ec5 0x175c3b14227844e)) (q (w 0xd461a887628baf 0x1d8a362c92f0ec5 0x8943b1425984b2 0x13c62788762844b) (w 0x1d8a234c4690ec5 0x22443b145bf8b7e 0x1d363a687629043 0x1d8a1eec3dd0ec5))) (q (q (w 0x943b145898b12 0x11462288bf6804b 0x22c23b1c4dd1549 0x13745eb48278476) (w 0x76c47a482b8bb2 0x20be0ed8606905b 0x111e2b584470ad1 0x2dea418c1db0dfd)) (q (w 0x76440d4833870e 0x2dc42c885589037 0xa861508790906b 0xa723c8c06316e1) (w 0xc8c5a3483982fa 0x217e272816e9083 0x15c2430c47d0bf5 0xe6c1b787250686)))) (q (q (q (w 0x8f43b24343806e 0x3e40ab811c8e4b 0x8745e3821a823b 0x21a620e8798843b) (w 0x1bfe1d683d90dfd 0xb7e30f83b105bd 0x78438e447988f2 0x187e11e82bc83c3)) (q (w 0xf7a38ec3b1115d 0x151c41548738702 0x21ee0b5815490f3 0x133a43fc3891135) (w 0x11dc40644cf8ffe 0x221e2ee87128fff 0x1e0a444c3750ad5 0x22b4303488b8b86))) (q (q (w 0x1d845a486188c0f 0x1e8a447c75f0e2e 0xe442c14891961a 0x76c30c48998eca) (w 0x1d842ab85c28c33 0x243c2538b269137 0x22860e889c6894f 0x2aba253c389094d)) (q (w 0x7643a948ad80c2 0x1f603e860c916b 0x22c439f83d91769 0x100a1b4c70b06d2) (w 0x10ec42a460d80fe 0x22de02086e68e7f 0x1cda45cc4351535 0xc9454d82e714ba)))))) (q (q (q (q (q (w 0x22f60b48ac08e6f 0x1f2654d87c910d9 0x73a45fcac507e1 0x13620bec95302fa) (w 0x119418941cf8932 0x1be1dd806e8627 0x1d6a0acc0f902b1 0x7143a74465899e)) (q (w 0x2a6c1848a58838b 0x133e58382d08613 0x231e01980310bc5 0x144427782f30b69) (w 0x16360ed858c89df 0x118c00a865f0cd1 0x10644a48b8508ba 0x19a60ed83b10842))) (q (q (w 0x15c2464c88314fd 0x71e07c81c70aba 0x3b42fc813b0135 0x188209dc06b087a) (w 0x1d3a2aec29b02b6 0x49c53948d79102 0x19942fe8855057a 0x1ae428c485583b6)) (q (w 0xdd40d680528a33 0x209e0ed882691d3 0x11c423783bf05a1 0x42403e446f9446) (w 0x134440548ed83b6 0x6660ed81989017 0x66a0cbc1db032d 0x76c160419b83b6)))) (q (q (q (w 0xafe0ed82be8583 0x87a15dc1db0575 0x76c15e421f83b6 0x86e0ed821a857b) (w 0x12c2110c1db0441 0x76c26144b183b6 0x23c60ed89468987 0x131247ac1db1299)) (q (w 0x76c26344c583b6 0x13260ed84c8898f 0x1562292c1db0a49 0x76c383455983b6) (w 0x15be0ed856e8e0f 0x1c422ecc1db0bb1 0x76c565471183b6 0x23fe0ed8ac891ef))) (q (q (w 0x1bc2484c1db154d 0x76c14f46f183b6 0x17ee0ed85fa853f 0x1a486c1db1775) (w 0x76c386400783b6 0x18060ed86008e1b 0x12b23a1c1db0e85 0x76c3cc44ad83b6)) (q (w 0x243e0ed8bd08f33 0x1f123d1c1db0f45 0x76c3e647c583b6 0x1f860ed87e08f9b) (w 0xb523f1c1db0fc5 0x76c45d42d583b6 0x3760ed80dc9177 0x1fc20cac1db0329))))) (q (q (q (q (w 0x76c40147f183b6 0x24160ed89049007 0x1a82385c1db0e15 0x76c44a46a183b6) (w 0x240e0ed8902912b 0x12a21f3c1db07cd 0x76c45744a983b6 0x18c60ed8630915f)) (q (w 0x25ca458c1db1161 0x76c329491183b6 0x7de0ed81f68ca7 0x142123c1db048d) (w 0x76c2e1405183b6 0x161e0ed85868b87 0xe721b1c1db06c5 0x76c2fb439d83b6))) (q (q (w 0xc360ed830c8bef 0x2ea147c1db051d 0x76c0bf40bb83b6 0xfa60ed83e882ff) (w 0x542170c1db05c1 0x76c0ff415183b6 0x13560ed84d483ff 0xf92315c1db0c55)) (q (w 0x76c18b43e583b6 0x19860ed8660862f 0x1a9239cc1db0e71 0x76c07e46a583b6) (w 0x1c3e0ed870e81fb 0x223a44dc1db1135 0x76c30f488f83b6 0x21a60ed88688c3f)))) (q (q (q (w 0x224243cc1db10f1 0x76c303489183b6 0xa860ed82a08c0f 0x20aa430c1db10c1) (w 0x76c41a482b83b6 0xfee0ed83fa906b 0x87240ac1db1029 0x76c37f421d83b6)) (q (w 0x222e0ed888a8dff 0xda203ec1db00f9 0x76c38e436983b6 0x1c76057880e83b7) (w 0x112a48cc5fb0eb5 0x32143ad444b8e46 0x155c1f387649237 0x1cea48fc75707cf))) (q (q (w 0x240c39d48239046 0x74403449038eb6 0x1e6418e889c80d3 0x17a43e8822a863b) (w 0x22765b487988bd3 0x1d5a490c43b014d 0x6c1354105820a 0x13141da426b84d2)) (q (w 0x20bc33d868b0aae 0x14d2491c41d06c6 0xa7a05dc2950176 0xcc441749298202) (w 0x1964211433185b2 0xbec5e046598e6a 0xb0446981fb1257 0x24b632d869b057e)))))))) (q (q (q (q (q (q (q (w 0x17ea101c20310a5 0x19ec1bb835f0666 0x5cc4964333905e 0x6620b9c56d0ad6) (w 0x704373435f8202 0x24c642e858c925f 0x19ec2848c5d06c1 0x241a499c82f073a)) (q (w 0x5843ae41f583ea 0x1e461e387909277 0x1d8449ec7390ebd 0x6a43fe81aa927f) (w 0x288c00785a08353 0x8140c141ab893a 0xf1431981ab019a 0x16ec35f80d500d6))) (q (q (w 0x6ae2dd80b10dce 0xf1436b843d0889 0x18ce24c8a36840b 0x6ae0d583c5040a) (w 0x18dc1b088e90331 0x816417856f0cf6 0xa3a3fec4151535 0x24fc3b248e9836e)) (q (w 0x1d4c6388768927f 0x9439183a30ea2 0x2f8c3a743a38356 0x6b415c81b7156a) (w 0xaec11e84d29283 0x1c8c13481431282 0x15bc32d864d0bfa 0xaee3a981d90a4a)))) (q (q (q (w 0xe7c5a589170d09 0x174248818289a7 0x103c02f8b7100e6 0xb45a589170772) (w 0xe8c1cf81ab01aa 0x1d4415d876080e7 0x1ce03983a709a6 0x2142fc813b0aa9)) (q (w 0x15ba15dc43d01aa 0xaec06d439f8cca 0x2312039c07301c2 0xb4215dc3470696) (w 0x16ec06a82bb0d0a 0x1cc17e80650d7e 0xdd41f243a3880e 0xb4c3aa81ab0eb2))) (q (q (w 0x13f406c8230874f 0x11fc31540d99126 0x3643af42318572 0x1f9c1a58349074e) (w 0x21c1d1840f1092 0x6ac2dd86bf01aa 0x36617e82eb00e6 0xf943af83e90b81)) (q (w 0x1afc1ba84430eca 0xbf417582d30eaa 0x1be41618a688693 0x7642c9857f0e12) (w 0xa2420785c10756 0x6ac3a986bf010a 0x21435f434b8ea2 0x19415d43a380e6))))) (q (q (q (q (w 0x103c2ed83a90577 0x3541a587650746 0xbf417585bb0d7e 0x3643a882890692) (w 0x1cc3a981ab0eb2 0x3641f2875e81b3 0x1d540d5875906ea 0xaec20940d985a6)) (q (w 0x1afc3f385bb01aa 0x1cc35f80d9010a 0xaec04284108577 0x1ce03986bf01b2) (w 0x1b9c40b88a50d7d 0x1f8c3b240d980e6 0x1d841ba843b0eba 0x17741cb843d1536))) (q (q (w 0x364039839901c2 0x366456890a80e7 0x10f415dc4d9093e 0x35407086e701b6) (w 0x136406c801e85fb 0x1d3a1a4c07301aa 0x16442eb434b8a4e 0x1dba1d1c907095a)) (q (w 0x1d3a1d3c23315b2 0xa241d143a9806e 0x1d4c3ad8759161a 0xd261a487650356) (w 0x24921d1c1890eb5 0xf1c20743b9974e 0x1d441198109156a 0x21403583b90136)))) (q (q (q (w 0x1d921dcc74f01aa 0xd2421e83e58746 0x50c26d8b06880f 0xac169825d09ea) (w 0x163435787d3150e 0x31041fd44918212 0x424248875f0652 0x15bc31b84070ea2)) (q (w 0x1d743a980d50e9e 0x110421b82d10046 0x10f42dd807305fa 0x16142b943298692) (w 0x24bc57380ff041e 0x139c187800d0392 0x13402782ff0ebe 0xca401b8ad10faa))) (q (q (w 0x1d943ae841501aa 0x110421b82d10046 0x10f42dd807305fa 0x3e414e404d8692) (w 0x2b9c01b817d01f6 0xb2c2508023071e 0x5f448b82ba82fb 0x13435f86d70bbe)) (q (w 0x13603980d505fa 0x1d8214ec24b0989 0x313423b822d04ca 0x105404684d9189e) (w 0x149444186e9053a 0x177c06a8593122a 0x10cc1e385a2811b 0x139c046802d09b2)))))) (q (q (q (q (q (w 0x1cc39387550356 0x1d9402686bf01aa 0x8b649387fa811b 0x245c01182db15ce) (w 0x6ac01684d90866 0x1b5c06a8073009a 0x2412132c6bf01c2 0x136432084770a8a)) (q (w 0x994274829d082a 0x1afc3938765011a 0x13403981ab01aa 0x27c418185a0811b) (w 0x13645b782cb167a 0x1cc0d580d5087a 0x1742132c08d009a 0x2dba14ec5930512))) (q (q (w 0x151427489950596 0x13429286f9053a 0xaee3a981ab0eca 0x1bdc25683a70b6d) (w 0xebc0e881d704c2 0x15343b186810afa 0x1af43af84dd0a96 0x1d942c9891511c6)) (q (w 0x7240e58a2884c3 0x1c0428487610ae2 0x1cc15d84150b6a 0x15142c986e709d2) (w 0x1d9437c829d04c2 0x1d543ae85250dd2 0x1d4c0d58759009a 0xb6a0e5c08d04ca)))) (q (q (q (w 0xae45ad4261810a 0x2340e5826084cb 0x194615404d809a 0x1ac452840f05a2) (w 0x19341dc408d810a 0x2341a087d50ade 0x104405b82d105d6 0x110c042806b114a)) (q (w 0x16ec37387530eba 0x35402685dd0d7e 0x5dc25288aa809b 0x194064820901fe) (w 0x103c04d800d0756 0x1ac04280d50bf2 0x26e3aa81ab0eb2 0x110c3b28289120d))) (q (q (w 0xd043e4802d0136 0xb443a98023069a 0x11dc02688a50356 0x26e22080b6805b) (w 0x118c29683cf0765 0x245432386bd08c2 0xc541a98545105e 0x13b4113875f065a)) (q (w 0x72e3aa87590146 0x151448a88830539 0x191c1ae875a8413 0xd4c187882f0cf6) (w 0x1d5416981cb0412 0x1d4c3ac87650826 0x110c0518065153a 0x8c04680cb087a))))) (q (q (q (q (w 0xfb404d82d1005a 0x21403981ab01aa 0xb6035804d114a 0x4ec05e86db0bf1) (w 0xb4373843d011b 0x1362016c08501aa 0x10f400fca1d003e 0x1cc06a802d0b76)) (q (w 0x35400f402d809a 0x1d3a00fc04d00e6 0x6142ad409b8392 0x13142e0832d06a6) (w 0x177c0be8ae70496 0x1d9420a8b110046 0x1c9c2ee801f122e 0xb435f86d701c2))) (q (q (w 0x3540d58073009a 0x1d414c80c8803f 0x8414d8042805b 0x16ec35f801f01aa) (w 0x4d440440438dce 0x32c07f800d0b2a 0x2bc042806b005a 0x16ec35f801f01aa)) (q (w 0x1ba016c0430dce 0x3416880ff03ce 0x2bc042806b016e 0xb401187e70b42) (w 0x1afc2dd86e70086 0x127a006c01f01aa 0x136404c806d001e 0x2d2c032806700b6)))) (q (q (q (w 0x35404288a5081e 0xb6006843d003e 0xb406d80850119 0xb600680d5087a) (w 0x1364021c477120d 0x103c1e383bb1696 0x202c0cf803c809b 0x31c06c8303129e)) (q (w 0x102c13f84d9093e 0x9e4140804d00c2 0x1d9400f80af174e 0x38400680d50bba) (w 0x16da036c02d0dae 0x196c374806f8bee 0x164448a85251106 0x1b42688b4b07d6))) (q (q (w 0x15404480610676 0x2e9c13c8281009a 0x177c00f80af0ec2 0x38406a85dd0eca) (w 0x136006802d0dae 0x164c20a824b0ab1 0x1d0449b805b16e2 0x13448b80ef00b2)) (q (w 0x1d94393801f015e 0x38400686d70bba 0x11ac195400d805a 0x12fc0b685d4803f) (w 0x19b42b3856901ee 0xb62ce8a19157a 0xe1c40185c70acd 0x8fc11b85b5005a))))))) (q (q (q (q (w 0x1f1444186cd0dd2 0xb620e89150a4a 0x7dc0a2821704d1 0xad415388c70bd6) (w 0x18dc15c8239046a 0x100c17883de809b 0x1562448bbf11f6 0x18600d801d0d41)) (q (w 0x22c2036c1570e9d 0x2c843a740738466 0x23624a874e80eb 0x15e204cc289104d) (w 0x424607822103a2 0x2f61448908816f 0x22c206cc2850329 0x92c26185590b96))) (q (q (w 0x34e069874e81df 0x4d645f829b07e1 0x1d3a09dc8950ea5 0xbc423c414590be) (w 0x130c3b8868b10a2 0x1c443ac4157905e 0x5b63ab875d0eaa 0x12141bd82c90c35)) (q (w 0x1dc434486790cbe 0x5f62c685d90986 0x1d3a0c2c6890b19 0xacc197419595c6) (w 0x6ae12b8c2e833f 0x21a208ec1c30239 0x1a020e1c7650aae 0x227c3ac875f0762)))) (q (q (q (w 0x67c21c41cb8eae 0x1944292865b0da2 0x82639e819f922a 0x214a09dc58f0275) (w 0xa241b441a98352 0x5660e08158844f 0x47a0e0c50b0059 0x161a11bc2c30512)) (q (w 0x7c444042578586 0x193c481416382c6 0xa7614482aa84c3 0x7c404180b11411) (w 0x188c10e42b38792 0xaee0d78854843b 0x86a164c9b509c5 0x3940cc42cb83a2))) (q (w 0x80c0d440e58336 0x1fdc60d419b822e 0x6a608b81410a3e 0x147c0d285c102c5) (w 0x1d5a0b1c1c9022e 0xac1fd41a58ffa 0xbae28383710202 0xaee2b782bb0da1)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,26910736390),(3,747804643539490373091471999016),(6,1761313),(8,136354878382177),(9,53198934889711963091353740),(12,827043686533867342118183862342),(15,1053958324973297819),(18,10469916705),(19,102816485081121),(20,111611974221965),(22,36574175475930884292927521),(26,351289568034635782),(28,102816619053134),(32,102816082436129),(33,121504155983932),(34,132503030833198),(35,842273745968218226),(36,12987052816778924843040),(37,131951059501088),(38,1072150977612830373816752791585),(40,70730425516595134570651674),(42,1010265470147006238399377178646),(43,70730241089731879131857010),(48,58830448975883),(52,945840594210684979),(54,102815948431406),(55,940948080690393990574039859256),(56,1117024661198209056),(57,12415631392),(58,842268248410013742),(59,75263491412736369298186390),(62,11437526309087280939033),(70,1121523314097201198),(71,1666398390298886194),(72,517946396431958042),(73,1085494515534741673),(74,36271980955053816499568689),(76,32439284269081),(77,132503030603822),(78,69521130730622216419066004),(82,886401642377635721902182555727),(83,175934343151664),(85,261224173362298886),(91,7261870192064704909931283600498710),(93,53328461668378),(94,4464630028177330602016),(95,136351656050720),(96,36573585112554983955726376),(103,8265132240304329556001),(104,9150666053128802877545),(105,1058448727105191982),(107,481918149437284378),(108,50180425797706665224329715836525076522),(109,10470162465),(110,517964540790104090),(112,10201727009),(113,123155504037921),(114,91282754872004453815599118),(119,544988887131619353),(120,1360149213027319846),(122,2312459644814519774913872125100079),(123,222104838832168),(126,4464621020979418177569),(130,103371644061227081167429654),(135,1085494518957334697),(136,7342531893376476957884493351698472),(138,12282405017),(140,1040455772025569454),(141,126455515504777),(142,8892366574258851537069),(143,62129588371516),(145,1612345298024603689),(150,299615645461810701747874029590),(151,103366643654770),(153,74962256293718159898493070),(154,6899870505871676227698),(156,1040455770481967273),(157,96722736327081436467617824),(158,9150666051479267647654),(159,136355549880457),(160,8892371075658583056529),(162,8855495628299160141870),(168,145657968840508864789558749029879553294346),(169,6369414462570566893675908771987500),(171,284757040223115862520848039968),(172,8671005642625088069777),(174,102815746965618),(176,11142297321521979711530),(177,614091105789413929959304601714),(179,6368939076971017257972522568499240),(182,8486484176286730051672),(183,1080993118353318063),(185,560846487607681651636061303842872865718304),(186,72844680538322124993282214),(188,1058466322915647630),(189,1013423729169260689),(190,282279648729002655303472824352),(191,508965588275159088),(192,1053968764427460658),(193,66497783078335928956305556),(194,343),(195,16108069005),(196,126456119107681),(200,3288653839),(202,1058470170803527726),(203,1360113478899417102),(204,1360113478899384334),(205,1040432130981806222),(207,4243228550952982528032),(208,108208011521560239305146455),(210,127007485272150),(211,13577884630817484636257),(212,4888632707463334650054269482442867),(213,75263602079690012673384598),(217,13577348635934796931113),(222,1053921485226065969),(223,33851841631294956146851856),(224,36574175471427284665557025),(225,9150404777821439008855),(226,97318121644078),(227,72846414752957380297089193),(229,8634058128870299459663),(230,7248511035),(231,8302021240248908120221),(237,522480784801194034),(238,128657490829387),(240,8264825971336050040848),(241,118209849516213),(242,100617462112370),(244,1657386792527724591),(245,12148170866),(247,2213825487468602114080),(248,12282388594),(249,12550824050),(250,702628070041542716),(251,117276946601783268303298598),(254,3800385095994014294027),(255,15089945617879466836000),(257,1040432131384664214),(258,3245544581513081584834207688212494),(259,3758489632),(260,4243260101989165883424),(261,824256598410469415),(262,130872972157180921396854798),(264,53330005327897),(265,75264635128894884081279129),(269,1396146674501828646),(270,6287799533827022899667315317899304),(271,1396146674501730326),(272,1396146124410372118),(273,1630361895557537869),(274,1040432130981847154),(275,4427732050177400725536),(278,1117009268505239666),(280,517290348698303259408110484488843275214881),(283,1008926170882596923),(291,25841274978329),(299,8265123191869562904608),(300,968391028141899890),(301,1657386792460615727),(302,463901001343385614),(304,8855446074957283205152),(306,111225640025577860217905185),(308,1414163272303001642),(309,1414163272303001611),(310,1414190210337841178),(311,1657456619972001840),(325,1414162722278776874),(326,1711431637256331309),(327,481917599413043247),(334,136351656140832),(335,517972787932479526),(336,517963990832963606),(338,36271944034517133012926512),(339,15975146110450277933070),(340,4464621025927287398432),(341,136351656149024),(342,3506223),(343,8670987630975357657242),(344,12766200854575686836250),(345,986388934245425266),(349,34456599734047844608589856),(350,175925887434784),(351,175925887369248),(352,175925618933792),(353,15034171485),(356,513468638280368134),(357,1396214294534086694),(359,12323339334091253866566),(362,1441254696504721440),(365,1035946125620854898),(366,8634112156672665083962),(367,7890704121567751854611087714009160),(368,63779258458189),(370,36574286124867380446691360),(373,6125859696912937899834266526113839),(379,8634112154473641828406),(383,995414828620832910),(384,36574286124867380379582496),(386,1058466323519627465),(387,8264934056631018258465),(388,1040455773166624969),(389,55616786528941771532173456),(390,36574175493933735849885736),(393,8154447287109207810198),(395,544988887064903712),(397,32039633624114613744893962),(398,886430053425704782943010357286),(400,8670987641972487307438),(408,463918595677175822),(409,436892599731879950),(413,136351656902713),(415,113813212414094),(417,596757828733772546724802691217),(418,1008926175512887328),(421,1085481321059459118),(423,8670987648019868377263),(424,1058448728514576498),(431,1360178899908419598),(432,1504246261309030414),(433,544988887333396560),(436,4427732050177400733728),(444,1837530776011939919),(446,1085496714558021798),(453,8670983143871089336518),(454,1085496716705767622),(456,12214804537),(457,1085494517682487497),(462,62129386946608),(463,321),(464,13873068562588726337592),(465,126458871079033),(466,132505379938449),(468,113809185431598),(474,56831271426894235342291427456484769871),(478,120410819158130),(480,14295916658),(481,990912329042026610),(484,14698569842),(485,1058448728715903022),(490,1540279456911474758),(491,8670811983992618975386),(493,127243907139973097386860582),(494,121510330515570),(497,33853797224871843798065199),(498,136354878718135),(499,74961665777157746266177568),(500,4464630029826665177143),(503,8523287577596651708530),(506,96768433111086),(507,1843312),(508,96768432914478),(511,15054128484548048707616),(512,1540279456911474710),(514,1540278906820018198),(516,96768164479022),(518,11437819058456290058278),(527,9187518983037898793074),(529,12618117929805699014681),(531,1837521980254421017),(532,13873068568094002012216),(534,127005874397230),(535,108208011521560239842902054),(536,16711286817),(538,136903762043084),(540,175925820325920),(541,16107307057),(543,8597025012095827361942),(546,118761685926041),(547,7464223873909382567510261274902572),(549,131953877966880),(550,842274846687944858),(551,427413596501722633786627018646169103728680),(552,75263048690874751508447377),(553,109411771653782901061181479),(554,93468018745393),(556,1072109273214080734491128037431),(558,1558296054712647754),(559,1558296054712647706),(560,1558296054712582170),(561,1558295504352788506),(562,8855446081556366622752),(563,131945355141152),(564,124257364795506),(566,117659959230487),(567,1058466322378367130),(569,940943845724080294948726726754),(573,6369444173129812637842476311650351),(576,136905640812658),(579,1837521980522823709),(581,15167873138),(585,29017651170518961222123548),(587,1585320401323032608),(593,1585320401323098192),(594,481935743771099215),(595,34156102444244242884984849),(596,7895909108658951815200),(598,63778184716348),(599,1585320400987529296),(600,3221487645),(601,1022601344229814078840305811543),(602,120409074098346),(603,129207314800791),(605,2029358041783033077782),(609,53332488683552),(610,66528171720760),(611,30790016974870),(612,544983387359035417),(613,986402131404865678),(614,238048227295280),(615,1058470171474722986),(618,63145794518835847095676071233095958580),(619,1657386792527921199),(626,129208120270962),(628,15436898419),(629,15705333875),(631,113652235457531251960594505),(632,136903627563122),(641,1441214007192444960),(642,1040449725315604594),(652,15053047625036465766440),(653,36271648864101102147436584),(655,127005942538415),(656,124259243876466),(657,12349530278),(658,413),(660,522468138336845856),(666,4026925088),(672,1062978719843696715),(681,33853944816841031007174696),(683,16644489273),(684,66528238829624),(686,129205167038621),(695,432),(698,896331460222980039516063883310),(699,128657693171867),(705,13873068562588793446456),(707,508960090381312032),(708,136354609979506),(709,136905641074802),(710,420),(711,1441218405171912736),(722,842273746773524594),(723,777500097263769101223275757627),(724,134705007009907),(725,16711385121),(729,7708226809830834997905606192988217),(733,15033663521),(735,7748465774756885626994),(736,15772475506),(737,62126165450784),(748,424),(753,26105430022),(754,126037084249175721389563930),(755,26373865478),(756,846779546632380530),(757,213308745809960),(758,4206118886174890491944),(759,27179171846),(760,27447607302),(761,224853617901608),(762,1053962173465280654),(765,53332488618016),(766,3547451),(767,1080993118353334442),(768,517972787932512298),(770,3318039),(771,47834259308566),(772,18991890438),(773,3318043),(774,12617969311017995788295),(777,158882920235048),(778,3350817),(779,216057524879400),(780,131948576833616),(781,846853145309220565352855535686),(782,213310893555784),(783,1441218405239021600),(784,12617998506),(788,3186987),(789,7708226869975078991171395145662512),(791,3350827),(792,62126433763345),(793,123709756686493),(794,255041945181199821217651351566),(795,3547439),(796,70730646931632093518160014),(797,3186995),(798,12618036865563303231567),(799,1974368),(800,4787230566592869173743951543910560),(801,3383607),(802,1035927981263011886),(803,3514715),(805,2810167),(806,3547447),(807,131955220553809),(808,3416379),(809,26297162157928486757777430),(810,2842939),(811,1035946125889749142),(812,6937178365188563638535128731017271),(814,1540347076943732758),(816,4464621031973259182112),(818,3547457),(819,6774587278111916776881606179225670),(820,57495885442121480643095490469447647238),(821,218258695880776),(823,224306009833544),(824,3318099),(825,1080993118353580239),(827,118209782366374),(828,3481935),(829,3514703),(830,1974392),(831,1013431426891784399),(833,931039717331005828323848421448),(835,8855274878243026100282),(836,3449175),(837,3514711),(838,1364706691409035286),(839,1630365194696540234),(840,3416411),(841,1008921775722152029),(842,32989308665882),(843,1044962122311065775),(844,1824024375511933004),(848,58830449360938),(849,1855546824661360700),(850,1441214007192518703),(853,8523382168583801094294),(854,1080992568462647392),(855,3449191),(856,31435871654542306642878486),(861,1666398390298755122),(862,3416427),(863,15033630753),(864,3481963),(865,3383355),(866,986407080079573106),(867,1035948325248549047),(868,33853944816845430664527916),(869,6774587279018832520536411041497158),(871,1932094823784398922),(872,3959816224),(873,123151208546336),(874,101716906573991),(876,1117021357562339383),(878,3449203),(881,36272091640008665385730100),(882,12987052816778588848157),(883,15033565217),(885,3959832618),(886,8633859946850014077069),(887,123709890977992),(888,62129588469840),(890,1121496924475826326),(893,846779546565058674),(894,69520134538887693346340978),(895,517967839459205205),(896,544999334170386520),(897,66524144861216),(899,508960090381549647),(901,63779258589244),(902,508965587066945553),(903,1842038771739328544),(905,16644243513),(906,1117010917370249273),(910,842273747042017394),(912,824254950284402785),(913,1523773),(914,16643465271),(916,3473467),(917,481918149437308975),(918,8523238035801391882410),(919,856683826994317094600625569815),(920,120410080764018),(923,8892389116448727556303),(924,544998784414605372),(926,62126366777376),(927,11806997150253546168352),(928,12550840477),(929,26391433527334),(930,123159933321309),(932,463901001410535438),(933,544997681010171936),(934,614088990132340620360750055538),(945,109412029908202684592807978),(947,62126433886240),(948,517946946456313882),(949,1711429987989159996),(950,15905554491),(952,53332220182560),(962,6368825186185023938097789209231366),(963,11142887295272188502030),(964,120960977182834),(965,1080992567254687822),(966,103366643630194),(967,134153036587122),(968,134154848264306),(969,120960977658043),(970,127005875298350),(971,9150666047630171045977),(972,544997684231733304),(973,53332421574688),(977,63779258589276),(978,1117016964818419826),(979,842274297670320242),(983,74962034734607802572284018),(986,1445719259778662482),(989,129205167022126),(991,1121511768487010418),(993,1017916332539568242),(994,66527433523256),(995,12322934001327489499206),(997,113813011112078),(998,53332219789341),(999,36574249231379233027620896),(1000,12617998487),(1001,1058459725644046478),(1003,1099006964489633906),(1004,136349643186265),(1005,3449209),(1006,1058466321506164850),(1007,1445722008624889912),(1008,508960090113040416),(1009,544997684231667760),(1010,124259512311922),(1011,119311441690777),(1012,3383599),(1013,8597218666330316988586),(1014,13872496542763753201752),(1015,891425033308082321392344514600),(1016,11806956639300933353504),(1017,1053944579131490446),(1018,73752592536779443454320793),(1019,571992983282041853086264336499),(1020,12986944727088460570656),(1021,16375799922),(1023,995362045686251579),(1024,101167351930994),(1025,544988887400505424),(1026,3481959),(1027,124259512279154),(1030,544997683493404731),(1031,842273747041992818),(1032,1121511768352768114),(1033,62129588273200),(1034,4026990640),(1035,116562259992721),(1036,846779546565034098),(1037,4243233054552609906714),(1038,1035945575932575886),(1039,1121520566325100658),(1040,1058472920119394418),(1041,1441237650249211936),(1042,120410953302203),(1044,1441214006924009504),(1045,517973337956999210),(1046,486447589735653418),(1047,428),(1048,63779392733266),(1049,4169401056007138213937),(1050,7748434218219788238904),(1051,11142671185715952746510),(1052,103916332548273),(1053,1013423728900579470),(1054,4206100871776381009960),(1055,1396182408629731366),(1056,8670960626971792859293),(1057,175925820325936),(1058,136355885252793),(1059,1711434386102509621),(1061,13872496542212252172313),(1062,544988887333396512),(1063,824258249557745814),(1064,12618090910408166268998),(1067,3514721),(1068,2892097),(1069,12322934001327489499150),(1070,3449143),(1072,53332421509152),(1073,12987016787981905813536),(1074,3383643),(1075,936862535234707471),(1077,7416487435123968778406),(1078,1040449725382910154),(1079,3481903),(1080,213856823664646),(1081,12986944725439192760337),(1082,1053944579802603566),(1083,1630427866859126826),(1084,517976086736068650),(1085,10994750418568285085706),(1086,118209782145048),(1087,1657386792527863825),(1088,1040432131183337622),(1089,3416445),(1090,1058470170803519662),(1091,15100739641),(1092,1657439569421631536),(1093,8855274856800871374880),(1094,1040432681274720431),(1095,1080992568462934120),(1096,981848498025357409),(1099,1040432130981970062),(1100,13873068562593222656113),(1101,1117024661197414432),(1102,74959009171303100767199288),(1103,128650578813027),(1104,134155586125875),(1105,1058442131310518414),(1107,102816686727321),(1108,3481969),(1111,63779392602162),(1112,4026990624),(1113,1058466323049865370),(1114,102262299353139),(1115,123157853102113),(1116,1121523315238363340),(1117,522468138068213789),(1118,32038784983802034270830602),(1120,1585320401255989280),(1121,1040455773166624934),(1123,213860313587727),(1124,1032478264744939676290152759368),(1125,102816753819802),(1126,8523382166934332252302),(1127,12987016787981905428497),(1128,98967926169768),(1129,12987016787981637378080),(1130,1053945129088696474),(1131,1040432131183132718),(1132,234211372563513350),(1133,3947837444795876573190),(1134,1612398074918617126),(1135,16643956851),(1136,1657386792460754961),(1137,3416435),(1138,33853797224871843798065196),(1139,93469629595694),(1140,508965585724825647),(1141,16108044397),(1142,93696215596118192817561625),(1143,13208332681418425950255),(1144,53332421525578),(1145,1040449725651321031),(1146,175925618802717),(1147,1711543786435682336),(1148,1058470171944542378),(1150,120960977617083),(1151,175929981050912),(1152,96218677321870),(1153,123155771949088),(1154,66528171884636),(1155,66528171753532),(1158,747805852612901954708832616486),(1159,6125540256393235927987932551790632),(1160,4169450593402606714912),(1161,1278013),(1162,416),(1164,123151476981792),(1165,16644964576),(1166,13872496542762007986201),(1167,74961665921322412700827680),(1168,1441283834637320248),(1169,5030488228453720653077696551190607),(1171,136355885252797),(1172,752164366870962246),(1173,36271648864110448331882540),(1174,68457675951881792599830447052164530208),(1175,1008903635055517729),(1176,311),(1177,69821590910728050070388750),(1178,1058466322915647686),(1180,120410617782426),(1181,11142869278674655764522),(1182,1053908840976621628),(1183,1117024664687632444),(1186,108203104088588605979025455),(1192,123709622419609),(1197,13577312604388663763017),(1199,1085494518957400233),(1200,12987052816778052313120),(1201,126455716888743),(1203,129204025663563),(1213,13577312604388260962351),(1214,1058466322848104590),(1217,13208413754460270772294),(1218,14161477815),(1219,1121523315976298665),(1220,8560329705974532849870),(1221,8671005660219488985293),(1229,100949475365906288218857546),(1232,164380478373928),(1234,1040428282355720238),(1236,20602503174),(1240,27448025128),(1241,108202698242195238399959087),(1244,126457662332999),(1251,134155586650226),(1255,940869492838205937824014409800),(1257,118761685926043),(1258,4169455099202062680104),(1263,34156102444244794721402912),(1267,1378133375638200343),(1270,14020070494803673833564),(1278,1630361895557636173),(1279,198465338834984),(1284,7748434238013682426006),(1286,129207717552333),(1287,1441218408795824169),(1293,1657386792259280973),(1297,121510733349021),(1298,32038452888361113923944458),(1300,8707921672960638042284),(1301,101167352160422),(1302,1121523315976560841),(1303,12618554794363924963398),(1304,136903761952921),(1305,136901614207129),(1307,120960977617053),(1311,102816619479190),(1313,75263602025646816876478609),(1314,129758144053347),(1316,130306826453197),(1322,1080993118353195178),(1324,1044962122311327951),(1328,986399382491603098),(1329,1666395090622799925),(1331,1040445877025063113),(1332,1711434386572542012),(1334,224857711607857),(1335,13208413748962376736809),(1339,121510599155912),(1340,127006881923177),(1343,940870701837821535947617566792),(1347,1058460275534569670),(1350,1040455773099507878),(1356,9150666051479267893455),(1357,127008090284239),(1358,127008023109787),(1370,11437499272096421175334),(1374,4464639049123836264488),(1377,4464621032526035189812),(1379,103916399558813),(1382,213308745850927),(1383,222104838873135),(1384,1058459725644292241),(1385,102816485294234),(1386,1711434386572542011),(1387,1058449279075868826),(1388,968375087236792473),(1391,1044962122311000233),(1392,115462278168666),(1400,1053944578527313966),(1403,1693419988063158328),(1408,126458401571015),(1411,129207784546474),(1412,113259361722383),(1413,1657386792259280913),(1414,14630527069),(1417,1116992770998689846),(1418,10469777441),(1420,20065632262),(1423,101716571013289),(1425,224308023312483),(1426,4464639043075850993704),(1427,12987016787981838319633),(1429,1053962723422486682),(1432,119857237205085),(1437,842274846889312426),(1440,120410080772283),(1441,15503081578),(1447,132503232192687),(1449,1085496717980590253),(1450,103366643867802),(1452,1053944579802652841),(1454,13577348635934797389871),(1457,134155586912370),(1459,1630365194696540202),(1460,136349643120727),(1462,129204227498030),(1464,134154512908402),(1466,846779546565165170),(1468,7626485627525553365355790273511464),(1470,11437499272096421175318),(1471,2039904),(1472,2039920),(1495,222657614946376),(1503,224306882388040),(1506,9150666051479267631279),(1508,1842038771873669164),(1509,1414224295198384181),(1511,940945655496914586780666634288),(1519,3579087224650907090984),(1520,15053088153034193207368),(1522,891425031574052344718489354278),(1523,11437526291494759424041),(1524,108211921663782136115421222),(1529,3579087224650907131951),(1530,72845455256526777952116878),(1533,103916131229862),(1536,101167352111273),(1537,65289705903524282327285908),(1543,108202661326189092844003375),(1545,842269349196734606),(1546,824254950418817166),(1548,12618469225971206258775),(1550,34156139337732942140399648),(1552,127005942538409),(1556,436900295977967656),(1561,127005942538286),(1562,111225640025564664534827056),(1564,26297014516404308202872842),(1565,13872496536165609562167),(1567,111829881506892948957519927),(1569,1053962166686457949),(1570,124259109585010),(1571,936862535504150543),(1572,34759827421229969580310534),(1573,13651707570481151828023),(1582,127558852329543),(1587,6752319075129433923726),(1596,1035946124346056878),(1598,129207382008015),(1601,116010759012502),(1602,16644964449),(1603,6789108968389319205000),(1604,8670987648569691291822),(1606,56825306493165181198278796),(1609,102814739865633),(1611,8671005662968670707854)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdc0e48bf50685 0x14dc44b41c98736 0x5ec5e2803709d6 0x107454d875685e3) (w 0xb9c1c542fd882a 0x24b42b643039536 0x13945e2431586fe 0x45c3f943298e9e)) (q (w 0xcbe0418880865b 0x66a1a0c0370659 0x122424b419b8076 0x109c1ff434386ee) (w 0xd0c12185f30693 0xd365e2874e8487 0x220464180631165 0x1c8c3e74117822e))) (q (q (w 0x45a1a9cc7d08ee 0x19fc5334117896e 0xc9463e835d8dde 0xe2e23b8ad486f7) (w 0x11dc51182ef1019 0x288c63e438f8b76 0xece1928393074f 0xee6171839506d5)) (q (w 0x15f437f81d716f1 0x1b7436186e90b26 0x1be44e741d78b1a 0x12242c986c31006) (w 0xffa163c2c5058e 0xd0c4b0866f084a 0x1cac1df80688777 0xb8c140802305a2)))) (q (q (q (w 0xe2c17580cd0196 0x14942b786f90c6e 0x13ac1a080830e9e 0x1ac3af875301aa) (w 0x1b9c1cd80b10d7e 0xcbc2df40238b76 0x147c5ac83c903e2 0x32e0b1874e80d3)) (q (w 0xaf2066c2670441 0xdc46641638fbe 0x146028879c84cf 0xc72197c3170ead) (w 0x320c4c281010466 0x10ac4e7431d8cae 0x11f4430879b084a 0x14ba1c5c5250df2))) (q (q (w 0x2efa1e3c1490a9a 0x126463e43cf92b6 0x10e021847087bf 0x20c42be83ab04c6) (w 0x28c2c686dd0b26 0x7960f2884e84c7 0x218c20a84770785 0x11dc63e43c391a6)) (q (w 0xa4c29a43eb8092 0x108420c85b287db 0x11844b385d487e3 0xffe19b856687f7) (w 0x1fb43cc85c704c9 0x47c1fd875e84cb 0x1d5c21080fc87f7 0x167c03740fd801a))))) (q (q (q (q (w 0xf4c132406f848a 0x3f450d880d0926 0x142c29286e90d9a 0x100e0dd82c084cb) (w 0x1de2203c8610ef5 0x8e420144278d0e 0x78e12781e28807 0x319a044c08905b5)) (q (w 0x94c600442b9146 0x1b340b985348867 0x7fc1e741738a4a 0x10441db88f2879f) (w 0x29e43e243b7881e 0x16c60144118202 0xee4459893501c6 0x288c05882e3060a))) (q (q (w 0x16e25b832501aa 0x38e080850918b9 0x70600681c10ead 0xdc1e484e91109) (w 0xde19288b312fa 0x17ea01ac0050069 0x24d41ba8c7d08ee 0x130c02481a485c7)) (q (w 0x1d820d2c82f10ae 0xc163ac8717164e 0xdfc43182d90d95 0x101a20bc41b082e) (w 0xb0c2fd4407884e 0xf1422244278c9e 0xf0c20b8756886f 0x1fc05b8606887b)))) (q (q (q (w 0xb6460781fd0592 0x1abc2b7864d0a56 0x138435040b78b1a 0x2ebc1ab82d90d4e) (w 0xc5c20e804902fa 0x5f6417885712c2 0x7f6476850b0e69 0x1d4c3ae889f1895)) (q (w 0x11062c686dd062f 0x20da222c5450a81 0x62c0af446b8316 0x68e0d1874e82bf) (w 0x1d3a01ec18b0079 0x6743a741138226 0x11e6480874e833b 0x1d3a248c18b0df9))) (q (q (w 0x62c08c449395a2 0x12565a7874e8233 0x1d3a24ccb1f0e9d 0x2d4c3a7434f869e) (w 0x5ee0bd874e893f 0x1d3a250c8970e9d 0x2cec3a744d18d2e 0x147e0c587d689a7)) (q (w 0x28a2087c10f0e9d 0x30543a745278316 0x1506609874e8a5f 0x31e22aacc010e9d) (w 0x62c644455b8316 0x15a60c589628acf 0x1d3a08dc18b0235 0x62c46a456d930e)))))) (q (q (q (q (q (w 0x15e60c586ec8ae7 0x1d3a2bfc7eb0e9d 0xabc3a7458595ae 0x16563fb874e855f) (w 0x1d3a049c0930e9d 0x22343a745a195be 0x5d60ba874e8b47 0x1d3a020c0410e9d)) (q (w 0xd443a741398272 0x896112874e86a3 0xc820b7c16f0e9d 0xf5c3a743218316) (w 0x171e396874e87af 0x1d3a22cc4590e9d 0x62c3a6437d86fa 0x175e390874e8317))) (q (q (w 0x1d3a099c1330e9d 0x22dc3a7411d823a 0x4d609a874e8bef 0x1d3a0e3c1c70e9d) (w 0x24bc3a7413b8276 0x80e101874e8bf3 0x1d3a0cdc19b0e9d 0x10cc3a7442b8856)) (q (w 0x6a60d4874e8867 0x1d3a0acc1590e9d 0x45c3a742f185e2 0x1a6034874e822f) (w 0x1d3a0e4c1c90e9d 0xd043a7426784ce 0xcb6196874e8683 0x23a311c00d0ead)))) (q (q (q (w 0x13b45a184df03b2 0xa3446f84e0811f 0x151c42380f7078e 0x1b745d786a7011e) (w 0x1b0428a85170df2 0x1ca401685250b1a 0x1d8427687550e0e 0xb63118765083a)) (q (w 0x23e26d8c3f09c9 0x22c2146c2d30821 0x7063a982890382 0xfa614483e90eb1) (w 0xda208c29d0ea5 0x104458a86e70162 0xce436440378eb6 0x7340b8859d0a22))) (q (q (w 0x205425683630f8a 0xa74311841d0512 0x14ac01b87590586 0x155c3ae87650eb6) (w 0x1db42b840378ea6 0xf444918375097e 0x107431e85090ab2 0x1a2c31181ad1876)) (q (w 0x20bc45888150dd2 0x1d8401b87550a4a 0x1d742ab82890382 0x8543a9875b0eca) (w 0x7f43258658806f 0xa2445840b18f66 0xa4c0d7881482e3 0x7f61e48a088383))))) (q (q (q (q (w 0x135214ec2150821 0x160c0378abd07fe 0x196c37481bb101a 0x106421088a91106) (w 0x1ca448a8525102a 0xa243ae850b0f32 0x8542ab83f70673 0x1d4c01b829d0c46)) (q (w 0xf4608088e6806f 0x3fa01bc0370ec9 0x22f20d5c1ab1486 0x1dfc3a48161002e) (w 0x5a458c815487ff 0x2ad410f8017000a 0x1a94084874902c2 0x8d41ff4411836e))) (q (q (w 0x222c0db87670806 0x18dc292865b0f06 0x14ac0cf43ff8ade 0xffa26fc75309ab) (w 0xffe29584df08ce 0x23c40e681430889 0xec43ad82c30dd6 0x11160ec86230eb2)) (q (w 0x61c0e68477019d 0x28c29d85ff0a8a 0xa2437587690286 0xffc274875303b2) (w 0x178a067c0370bba 0x7dc110807f04d6 0x1d6c46e82e2830f 0x8d40b382170eba)))) (q (q (q (w 0xa243688439024e 0x196c295867309b6 0x1abc2b785fd0a4a 0x95c3ad41f78b1a) (w 0x1d4c0fb876104af 0xf0c02a875683ef 0x1d6c3aa8a6d0b0e 0x8d40b382190ec2)) (q (w 0xa243688439024e 0x149434d865b0a56 0x20bc345856f0bfa 0x59e213875a824f) (w 0x1d4c06781f7024e 0x49e01b85dd0896 0x3437383a9192d 0x5643fd81aa83ef))) (q (q (w 0xa243ad84ad0b22 0x1d641d487d31462 0x943a986e70d7e 0x49c0fb80d5006e) (w 0x199a0acc215019e 0x12f420d81cd0a9e 0x1d8432784af076a 0x115c3ad862305b2)) (q (w 0x19ec292869b0a56 0x1d543ae882f0d16 0x14fc5e586e283ef 0xc3c18885450836) (w 0x266c0e68707095e 0x1d84586864f095a 0x17f4292869b0c46 0xa24417867b0ade))))))) (q (q (q (q (q (q (w 0x1d540fb87590eb6 0x33c2d6875d0ea6 0x5660ac8037024e 0xb4c49a8395074d) (w 0x7de2b384db09ea 0x52c01a80cd07f5 0x6dc07887490286 0x1b9c01f8761161a)) (q (w 0x1d6c14487590212 0x42405b875503ee 0x943ae87530dce 0x1be40938623019e) (w 0x15bc32686370a4a 0x1634357882f0c8e 0xd601b85dd02b2 0xd205bc41b0635))) (q (q (w 0x2b201ac0370bb6 0x1a54135807f0c12 0xde2b785fd098e 0xef422483dd0fe9) (w 0x10740ab40cd8b16 0x1d841048752819f 0x48410e41278a56 0x81c55a82850506)) (q (w 0x7642b7864d1162 0x185c142826a8243 0x103408686250bce 0x193403f85170b2e) (w 0x131c3e285590ca2 0x4360ec89150ade 0x1d9202dc05b18f9 0xfcc35d415787d2)))) (q (q (q (w 0x2454263810d11c6 0x76410a83910c46 0x13b43b287610ea6 0x1f62086c127006a) (w 0x55c05e8415086e 0x1d6c10a87650722 0x2f620e80bc82af 0xe4405e81570ead)) (q (w 0x2f63ad82150eca 0x1bca0abc41d0989 0x237c14485b908b2 0x188c373841d0136) (w 0x1d941c8875b017a 0x4343a985df042a 0x17bc00a8090817b 0x2f9c15380f70326))) (q (q (w 0x1fc1428283156a 0x131c31188150c9a 0x170c0db81d90ade 0x1d941c887610ea6) (w 0x11ec421410d842a 0xa24332864d0bfa 0x2f608680bc82b3 0x1b0c32d858f0ec9)) (q (w 0x1fc0838220821b 0x8f40ab875a8327 0x7de14e87650c46 0x7da104c1590add) (w 0xd42e080bd0bbe 0x7de20a84c2817b 0x50c3a981d90dd5 0x86605e85db14aa))))) (q (q (q (q (w 0x11d210ec28904d1 0x2442c080a30756 0x2462c686dd03b2 0x50c29b82a78ea6) (w 0x13dc205431189b6 0x8cc2c883ab0b8a 0x7645be857d0b02 0x1b742b7864d09b6)) (q (w 0x1e410c87530b1a 0xd405e8435076e 0x14fc0a182a6876b 0x14dc04842a7864a) (w 0x882048c4db0286 0x216c1fe802b07a2 0xc3c3ad87610f8e 0x16043aa80910a7e))) (q (q (w 0x15bc326875303b2 0x163436e882f0cf6 0x14fa048c4db054e 0x5620afc32502be) (w 0x1d4c2338755009a 0x2440af856f0bfa 0x157c1da87570432 0x14fa026c0bd0bb6)) (q (w 0x13419182190622 0x1b7445a85808123 0x24452483ab0b1a 0x136026821909b6) (w 0x246222808f0eb1 0xa2422e865504d1 0x57e1d881d90586 0x23c36f82c30d9d)))) (q (q (q (w 0xec40af81430a76 0x13418787530eb2 0x8720afc757006a 0x1d6404786e10bfa) (w 0x14fc0a1875303b2 0x22e43ab815f0a72 0x157c0268035017a 0x1354203877c811f)) (q (w 0x23e047804d02bf 0x163436e80910c45 0x1d4c0268091806a 0x124c232408f811e) (w 0x124c373804d011e 0x2443a9408f811e 0x134047815f0123 0x23c048844a811f))) (q (q (w 0x176c05e404d809a 0xea4232404d809a 0x19bc1798018811f 0x176c09340198cea) (w 0x8e45124127817a 0x1a5401b801b046a 0x188c29582890dd6 0x23620afc0df08ae)) (q (w 0x8d411c819304d6 0x82432685fd056a 0x764311815f0ade 0x1340b287530eb6) (w 0x244093404d824e 0x40462e404d809a 0x66407183608123 0x2f42ee804c81c7)))))) (q (q (q (q (q (w 0x2f61e0881e809b 0xd601a804d0b81 0x13605e832105a1 0x166c1e3895b17bd) (w 0x227c0c088eb0b0e 0x67c201875d0eb6 0x1494366865b0ec2 0x1d4c0ec89150d7a)) (q (w 0xc3c1b740bd806a 0x1a3c1d48375024f 0xa9415c803682bf 0x164c2cd87610512) (w 0x1b7426e857d187e 0x2e431181d90b1a 0x1d7c3ae87530b76 0x24aa05ec035017a))) (q (q (w 0xa2439f419f8372 0xd42ee83168433 0x2f62c686dd017a 0xdd4015836d0ef1) (w 0x394169830f06b6 0x424477868f04b6 0x1dfc16e87810f06 0x15bc31b85250d9a)) (q (w 0x245435e858d0d5e 0x1ee2072c0bd006a 0x39405e80350e7a 0x7640a686ea843b) (w 0x4240c3862284d3 0x1ec410e81590512 0x2f407281d904d2 0x15bc31b864d0bfa)))) (q (q (q (w 0x1c9409040bd806a 0xbec5df40e589da 0x69c0cf88d282b3 0x1d6c3b087550da2) (w 0x1b3434d80bd09da 0x8d411e80350a4a 0xea40a18454830f 0x8643b086d10dd6)) (q (w 0x764292865b030e 0x2f43a984ed0242 0x2f43a980e50bba 0xa2401a893e817b) (w 0x115c11b40e58ea6 0x166c15282b9006e 0x16ec05c86230e16 0x16b43b081d90512))) (q (q (w 0x1d4c01a875f01ca 0x177407240bd817a 0x39622580bd817a 0x4862a38293088d) (w 0xa0c142810311b1 0x206c395801501e2 0x18dc3af8787029a 0x15bc32681d90326)) (q (w 0x1d840db8623006a 0x5607280bd0ea6 0x8d414986cd088d 0x6dc2e187670a4a) (w 0x29fc26140bd8e96 0xe1411c86f91852 0x170c3b38525070e 0x151c3a581b71026))))) (q (q (q (q (w 0x61e1c2830c81cb 0x188c3ad81c30eb9 0x1e240ee41938ec2 0x70e015885b033f) (w 0x64e14e82150325 0xe3c13383bd0b4d 0x17f411b86e70512 0x10742dc85910ade)) (q (w 0x1494374875f0c46 0xa740c987650e4a 0x1d8401a80150ea6 0xb43ad41d98eb6) (w 0xa743a9819303b2 0xd43af88e9005b 0xbd430641d98ea6 0x2c9447280610bde))) (q (q (w 0x6bc0d880d7159e 0xa241458c3b0b72 0x7643e08797051e 0x1a2c0a68623001a) (w 0x1c942fe86e9055a 0x1d7c292819309da 0xd42b78753053a 0x23a43d64193805a)) (q (w 0x1d4c3af802d0326 0xef43fa402d806a 0x99c2c5849b0892 0x42c16b84f28327) (w 0x1e144ea85630f62 0x2541138485144a 0x15bc2fe85870372 0xa24368858d0d5e)))) (q (q (q (w 0x196c21c8239046a 0x85c5f4410b8a4a 0x9ac2b186a90f62 0x42c04a8a6d044e) (w 0x1634357856f0bfa 0x10e411a82890da2 0x543b085250cb6 0xb42d680350ea6)) (q (w 0x64c00c878a8217 0x1d1c399871f0ee2 0x11f424485651886 0x29b4113848d090a) (w 0x16b42c38631012a 0xa24417867b0da2 0xa2445882350ec2 0x26400a802d0216))) (q (q (w 0x112c3ad80350ea6 0x2540e980368133 0x12fc23e88130572 0xa2406f8547023e) (w 0x1d6c3af87610c46 0x543a9802d0b5a 0x87a00ac099006a 0xa34211402d820e)) (q (w 0x542ee829c806f 0x19bc28a87c4812b 0xf6459289fd0d32 0x6e43858a6d01ee) (w 0xa24037876b09da 0x1d7c19c80a7141e 0x8542ab87650ec2 0x245444186bd0ea6)))))))) (q (q (q (q (q (q (q (w 0x188c29286e90cb6 0x542ee8035012a 0xb603f802c802b 0x58204ac9ff0a39) (w 0x110204cc147035e 0x176c00a40f7806a 0x5207bc0f7020f 0x6c42f6410b8bbe)) (q (w 0xaf4103821b0522 0x15bc32685250cb6 0x1d4c2ed810c82c3 0x12fc0e6410d802a) (w 0x16740df89230a9a 0x1d5409485590b3e 0xfc61d841d1086 0x1d6c3b285570392))) (q (q (w 0x85401286e70eba 0x1494374865b0ac2 0x543af862301aa 0x1d4c086803501ee) (w 0x87c002887081ef 0x42412e80d7159a 0x155c144828f0516 0x17f432682150eba)) (q (w 0x1d4c07b814d0ade 0x42c08380350ebe 0x1bac26d88a0800b 0x167c0df8149078e) (w 0x4a426285b90b22 0x15840738c3b083a 0x245435e85250dd2 0x1d7c053863f0c46)))) (q (q (q (w 0x8543a985570eca 0xd400a85250cb6 0x4a43a140e7853a 0x3de11f81030f8a) (w 0x1934120803700f9 0xde417868b0ade 0x239433882f50c35 0x146203ec1af159e)) (q (w 0xb43c241079362 0x17cc35484e100c2 0xa2c0d781b101ae 0x534104828f0512) (w 0x14276823d0ea6 0x188c2b785fd0c9a 0xa7401a875f01ce 0x1600a85db0eca))) (q (q (w 0x563b082570ea5 0x1d42016c4e90ce6 0x48c1e74035800a 0x1862a386d10b0e) (w 0xfe41b781ad1111 0x50c18787190752 0x151c43c868f11c2 0x1e0c3bf877d05ba)) (q (w 0x1af429286cd0f02 0x1840b840e7922a 0x1d743ad875f113e 0x1b3435780e70ec2) (w 0xb601685250b1a 0x52030c2551001 0xb4278881d064a 0x1c6a073c0350bc2))))) (q (q (q (q (w 0x52085c7a111c2 0xd407384e7100e 0x20441154015805a 0x39e0f884b70792) (w 0x119407384e7100d 0xb401a80150752 0x93c61940158bc2 0x10cc250840911a2)) (q (w 0x45c232402d8f2a 0x5401a802d0752 0xea4447402d8bc2 0x13ac2808509065a) (w 0x5401a8795005a 0x168c43a85be805b 0x1860f883c900c2 0xd43ca85c115e1))) (q (q (w 0x184047802d002a 0xd42f0802d0b82 0x4542154015802a 0x1d4437386bf0752) (w 0x3fa016c005002a 0x50c1fc81150bf2 0xea440e830f0c02 0x3437386bf0eba)) (q (w 0x23e31c85f480c3 0xea42978061100e 0xb43af84e70dce 0x1400a8751001a) (w 0x10ac1268c32805b 0x18637386bf0752 0x1d4403083410dcd 0x540168061800a)))) (q (q (q (w 0x10ac08a8712802b 0x19943b082190742 0x1d4c29286e90ade 0xea410c402d806a) (w 0x1d4c2b78665005a 0x39e2ee8014805b 0x6ec227402d805a 0x1ba437c806f0372)) (q (w 0xa2436886650bfa 0x1d4c3b0856f0a4a 0x1401685dd0eca 0x16ca016c0150a56) (w 0xe843f6847f0842 0x1d641d8845d11be 0x1d94311830f064a 0x1b0c37c86e90d9a))) (q (q (w 0x43641786470eba 0x1ac11985550615 0x10ec07080a70106 0x196c086817b01b6) (w 0x1d4c2ee87610d86 0x14016875101aa 0x2004389410d802a 0x1d943b083390466)) (q (w 0x1d443a985dd021a 0x54002802d0c46 0x6b41ba8574805b 0x23ac37886bd0096) (w 0x245428582890da2 0x1d4c3af875d0ec2 0x39e073802d0eca 0x1d84285843b04dd)))))) (q (q (q (q (q (w 0xbbc3ff84d8821b 0xea441d82ed1602 0x1494366810d0732 0x17743b2875d0ec2) (w 0x39c06a800d0ea6 0x1ed2016c015005a 0x136c3ac82190762 0x45c46f875305e2)) (q (w 0xc0c3ab8329069a 0x17740168035002a 0x13ac1a640e7802a 0x10ec1d484088293) (w 0x23ac1448661035a 0x1e543b287530ec2 0x1774073802d006a 0x133437040e7802a))) (q (q (w 0x136c619857b0466 0xd3446f83b10876 0xca41bd875905e2 0x188c00a87530bba) (w 0xb400280e70ea2 0xa2421d8bce81cf 0x1be41a0892111d6 0x14943b086650d9a)) (q (w 0x1d4c2ee87650ade 0xb40028751002a 0x62401a401581ce 0x54016c63f0eca) (w 0x62600a85db01cf 0xb0a08bc035022e 0xa2429481938bbe 0x1d4c46f8117085a)))) (q (q (q (w 0x45e01a8189002a 0x30cc144823302c5 0x13ac268850911be 0x1d940c48035022e) (w 0x45e00a85db0ea6 0x20c5b488c10c7d 0x215c3ac81f111ae 0x8cc3a984390cc6)) (q (w 0x1a428287571866 0xd400a81170b82 0x1a600a85db0312 0x1d9408bc5df0745) (w 0x39c2ef806082c7 0x542ed8069002a 0x8ba030c44b002b 0x2544041809f0236))) (q (q (w 0x262c05382330e26 0x6dc1d187e306ea 0x3543b087650eba 0x18400685250cb6) (w 0x3c2034c035002a 0x9ba04fc5c30416 0x1d943ae81b70a16 0x1a429286cd0ec2)) (q (w 0xfda016c02d002a 0x1a600a87530e7a 0xa243e783531619 0x1704034875b05fa) (w 0x1a63a98765005a 0x170c31b828301b1 0x1d840db856f0ece 0x3663af814d09da))))) (q (q (q (q (w 0x21b4175830f10ed 0x2b2073c14d05ce 0x181430580550002 0x6bc0d88acf0be6) (w 0x23043e688ff01ae 0x1d5c14486d101de 0x18dc35e837501ce 0x1dc434588570cb6)) (q (w 0x14942b78915034a 0x1d4c034875f105e 0xb417e8005002a 0x1a406c863f0eca) (w 0x1d4c002802d002a 0x1d6416f861c8003 0xe9c1e6833d0a2a 0x205c0f48803073a))) (q (q (w 0x6dc1aa8375072a 0x1494366882f0d16 0x65c0a5800280ab 0xdc4040802b0c06) (w 0xa8442882d30016 0xbf402a805b0eb2 0x16ec373875b0116 0x1d4c3b284ed0d7e)) (q (w 0x6dc01685c10c46 0x15bc31b882f0d16 0xe0028001002a 0x1744483847f16f1) (w 0x237c144806f141e 0x1be4001837b0eb2 0x1d94292865b0dd2 0x170400086230ea6)))) (q (q (q (w 0x12cc3514003805a 0x1d6458688df0512 0x1d6c1cd83b305fa 0x1d4c3b285bb0dce) (w 0xb42e080010c46 0x1d842ef80030ec2 0x16bc38540038006 0x6dc13780a70512)) (q (w 0x196c3a987650ec2 0xc3af85250d9a 0xb4c1754055802a 0x8c3ac84eb10a2) (w 0x20bc34586230ea6 0xc3af856f0c6e 0xe6c0028751002a 0xbf402a80010dce))) (q (q (w 0x8e3b2802d0eb6 0x29a016c08303f9 0x153441e82490362 0x2c3425681cd03f2) (w 0x28c011802d0eb2 0xa2437580d703a2 0x1d9435f85bb0eb6 0x149432d8753029a)) (q (w 0x400a80030ebe 0x1542ef80050ea2 0x205c54382d08003 0x1ac03b800f013a) (w 0x3406a8083190e 0x1afc12a86e70b76 0xc02d85ba8007 0x128a011c001006a))))))) (q (q (q (q (q (q (w 0x2a418d83870836 0x3742cc833510ae 0x12b447881cd105e 0xa243b0875b161a) (w 0x188c29583550762 0x18401187590ea6 0x1394516804c8047 0xd400a80030046)) (q (w 0x42ee80610002 0x8e0fd81208007 0x1d7c0a688790ec1 0xb600a80030ea6) (w 0x1d72026c2b30d7d 0x1424137402d805a 0x1b34080802d0a02 0x6dc27585250e86))) (q (q (w 0xc3af814d0ec2 0x1d8200ac753002a 0x16ec026875f046e 0xc0308035002a) (w 0x176c00085dd0ea6 0xa2415d40018002 0x5608087428007 0x642f9862f02a5)) (q (w 0xf4c24481bb0372 0x1b4443086790ca2 0x1ca448a87710bf6 0x1d843ad828906fe) (w 0x14ac00087530eaa 0x80c2ca80fe8033 0xb63ca80010336 0x1f8433c869b0879)))) (q (q (q (w 0x115c29587290a4a 0x1d8400087550ea6 0x1d6c21385c10eba 0xd8200cc0190002) (w 0x62026c1990122 0x7fc0ac40198896 0x6ec1bf87e10c32 0xa244ef89110ec2)) (q (w 0xdfc3af875311d6 0x643b0875b0eaa 0xaa40b940198002 0x14e202ac37f036e) (w 0xcc45b6830f0abe 0x4040d6819107ea 0x1d5c2178a0d0da2 0x1d5427480190d8e))) (q (q (w 0x176440287530eba 0x1d5a030c001006a 0x1843af80a50d8e 0x1d843ae87650eaa) (w 0x401a85d9100a 0x2416c866880c3 0x4143ab842f02da 0x1a440308759063a)) (q (w 0x17644028679122a 0x1d9401a882f0d16 0x1d84000875d0eaa 0x21f412584288013) (w 0x2403c8061020a 0x1b0c41786e90d16 0xd400087650ea6 0x242ee80188013))))) (q (q (q (q (w 0x18600080888013 0x1a63b287131139 0x1a419c82331001 0x1d4c3b080610eae) (w 0x177401a80090eca 0x26225875d0032 0x1b0c32d82890fe1 0x143a887610ea6)) (q (w 0x8cc29140098012 0x201421784290202 0x3436185d90dd2 0x243a887530002) (w 0x196c1184019800a 0xa2440688a91106 0x245429280fd0672 0x9405c82650bb2))) (q (q (w 0x1d543a987650c46 0x6425c875d0002 0xb200cc0091236 0x340418c3304a2) (w 0x1afc016c0050ea2 0x75a01ac5c10012 0xf5416984ff09b6 0x13401880331892)) (q (w 0xe7419e85090a2e 0x1a2c01a81b712f6 0x200c366886f0cf2 0x1b0c2ec882f01fa) (w 0x193c3aa87530b82 0x188c3ad841d0002 0x5240e140358012 0x143a88755065a)))) (q (q (q (w 0x200c23b85d90cf2 0x188c000864f0eca 0xa0c40a40618012 0x152428b890f048a) (w 0x6dc4bd814d073a 0x1764454886f00c2 0x16ec32780350ebe 0x243b280050eb6)) (q (w 0x13b400087550ea6 0x237c48e40358032 0x188c15c802d0e4e 0xeb4315402d8eca) (w 0xb446f857b0512 0x1d44311834d09b6 0x1d543b280fd000a 0x1be437486cd0cb6))) (q (q (w 0x163436e87530d86 0x2400080190b82 0x3a42a88612805b 0x18ac1258bcf091e) (w 0xa244068a0f00de 0x1be401681b7014e 0x3f432d86cd0dd2 0x1d4c00487650d86)) (q (w 0x12e401f80010eaa 0x11dc0cf4035806a 0xa243b584db0a5a 0x94619813d11d6) (w 0x1d543a987950292 0x1b043af80050ea2 0x2448a88830bb2 0xa245e740618002)))))) (q (q (q (q (q (w 0x1840db80a711d6 0x149445488830cb6 0x1d9401a85d9122a 0xd7a01ac0190ea6) (w 0x2c242ec893310de 0xe0c21d8019005a 0x43aa80350e2e 0x64386875e8033)) (q (w 0x1d5401a843b0e2e 0x133a00cc7610002 0x3fc03b845116da 0x354041806b022a) (w 0x10cc27482550b76 0x1afc00287510032 0x404291402d8012 0x954016875f053e))) (q (q (w 0x1d743aa82d90d7e 0x1d4400c80010c46 0x95440080050012 0x1400487510d7e) (w 0x15a4183402d8032 0xac10240358236 0x354080811b006a 0xd6311875d05b2)) (q (w 0x2b82030c99b0eb5 0xa2434a80a308b6 0x1e40e886070756 0x1afc12a822f0452) (w 0x1be187862305b2 0x1d7c29e854512f5 0x50c0a684db0eb6 0xb643a980f109ea)))) (q (q (q (w 0x20631180010eaa 0xc3c040810100dd 0x19e4402802d00c2 0x1d742ec88a910de) (w 0x1d4431187550ea6 0x400c80050012 0x62016c0190bba 0xb2030c0090862)) (q (w 0x95403087611866 0x1400487510d7e 0x20e4027406f8032 0x846468183068e) (w 0x114407f806305a2 0x45401e80770456 0x354000808300d6 0xb4610806f0b76))) (q (q (w 0x1afc12a80610ec2 0x6400280090ea2 0x29a2004c0190bba 0x1b4447f828917e6) (w 0x1d9408b80088033 0x322016c0050ea2 0x19dc010806300b2 0x6a412680ff02ee)) (q (w 0x175c04d8c3307ea 0x1d440a087650002 0x62010c009000a 0x215c32d86f912c2) (w 0x1d9401082ad0d86 0x1d6c00087550ea6 0x66004802d0bbe 0x5343a980050005))))) (q (q (q (q (w 0x1d4c00c8b430196 0x240028751005a 0x6638981708007 0x62001c7530006) (w 0xe3a9800301d6 0x91412482850181 0x4043819a8033 0xe0419780050ea2)) (q (w 0x1d543b285df0eb6 0x2400187170002 0x10e43a94021805a 0x18fc3ec8872807b) (w 0x1c4c01e866310ae 0x43aa80090042 0x14d2010c0030e2e 0x1b4c10383330032))) (q (q (w 0x1d6c1c0875b0eca 0x1d543a980090bbe 0x840da80011612 0x30ca001c0030e2e) (w 0xa1c002875100e6 0xc39d802d0ea6 0x130c1bb8be08033 0x1d6c4b084870bf6)) (q (w 0x9240d785f30bbe 0x22c429a8857048a 0xa1c3b28009055a 0x1cec00087550ea6) (w 0x1b9a001c0190006 0x177c35f40198bbe 0x6a406540218012 0xb400c80090002)))) (q (q (q (w 0x143a880090042 0x156200cc003001a 0x863b2841d11be 0x13ac0a680151519) (w 0x5600680010ebe 0x9b429384db04c5 0xb0c2a9854502ca 0x237c48382c70ba2)) (q (w 0x91412480150a56 0x1d942b080210572 0x149437c86230ea6 0x243ad856f0bfa) (w 0x5415a8156802b 0x563b286230eb6 0x7e40d781b11079 0x1d0a010c72b01ea))) (q (q (w 0xa0c15b890f024a 0x15643e28021050a 0x860a6856f0c6e 0xc401985ef0c4d) (w 0xae4124846b000e 0x545a1814d0042 0x1d94002875b083a 0x18dc27686230ea6)) (q (w 0x177c00087550ade 0xb400c80030012 0xe1a183488003 0x600485db0001) (w 0xc94398400584be 0x13a40b740078002 0x65427480068013 0x200ac001064a))))))))) (q (q (q (q (q (q (q (q (w 0xd4400040098012 0x400480b50033 0x180402487bc8013 0x19c47e830f08ee) (w 0x1eda010c0011682 0x1b6457b402d90f2 0x1ba43b987bd01a2 0xb43e0403d8a4a)) (q (w 0x1ea4356882a809f 0x9fc0338b2a80c3 0x173443f40638002 0x6f438f8535119e) (w 0x1ae29286cd0d36 0x1be3b088790eb9 0x1843d540778ebe 0x2060f3800080c3))) (q (q (w 0x2044c2990001 0x1eec000409182b6 0x2760f980008137 0x2052c0b50001) (w 0x9d400040a78166 0x2b605780008153 0x2057c2770001 0x9f400040b384f6)) (q (w 0x30613c8000816b 0x552064c27f0001 0x140ef40cb800a 0x1b6036800081a3) (w 0x206bc1ed0001 0xa6c00040d984e2 0x3ae139800081cf 0x2077c8a70001)))) (q (q (q (w 0x124400040f58b4a 0x45e47e8000820b 0x208dc15d0001 0x1e3c0004121869e) (w 0x52600289e6824b 0x203ac0750001 0x232c000414b947e 0x54e3e88000829b)) (q (w 0x20aacb750001 0x1ebc00041598f4e 0x5765a0800082b7 0x20b6c0051219) (w 0x1f0c00041718f7e 0x5de269800082e7 0x20c1c51f0001 0x1f7400041898e82))) (q (q (w 0x6563f280008323 0x2aa0cdc5410001 0x2b1c00040ab800a 0x6962ad8000833f) (w 0x20d4cb550001 0x4bc00041b99926 0x6ee37d8000825f 0x20dec2d50001)) (q (w 0x203c00041bf8ae6 0x72631080008387 0x20e6c5850001 0xabc00041d38796) (w 0x76640c800083af 0x20efc7930001 0x107c00040398072 0x5d60ba800083cf))))) (q (q (q (q (w 0x20f6c44d0001 0x142f64047808e 0x106020800083e7 0x20fcc3ef0001) (w 0x10fc00041fd8a42 0x80e25a800083ff 0x20b7c16f0001 0x11a4000420587ae)) (q (w 0x82e23980008413 0x210ac5890001 0x2b4c00042198b8e 0x5460028150843b) (w 0x2013c0270001 0x1443d418b8316 0x47608e8000844f 0x2114c78d0001))) (q (q (w 0x17dc000422f9082 0x5160a280008463 0x209ac1350001 0x209400042378e3a) (w 0x34e0698000847f 0x2120c55d0001 0x140b040018bd2 0x1bc004875e800b)) (q (w 0x11e407f406f8286 0x12e1d4804a82c3 0x191203ac07502c1 0x1d7c47087170752) (w 0x149436687610eb6 0x1d6a126c00900de 0x93403180a704c2 0x82a037c00900de)))) (q (q (q (w 0x16ec3ae80a709ba 0x1b0403787610ebe 0x2429285d90df2 0x82e273819480df) (w 0x1d7a037c06f0012 0x936140876106d2 0x130c1c4801303c1 0x1a4c25487570052)) (q (w 0x3cc0ce81a308ea 0x78c515898500c2 0x3fc1278189022a 0x50c03680a5100e) (w 0x10cc004876109ce 0x322004c06f1236 0x35c0048013814a 0x954077400980de))) (q (q (w 0x2435f85e10053 0xa04155400980de 0x15ea037c0c100c3 0x1cea079c2f71626) (w 0x28c053875b0176 0x1eda0cec06f022b 0x130c34d841d0042 0x19c08b84770a4a)) (q (w 0x24e4189875b0eae 0x17c033815d022e 0x67406c80a90286 0x860ce809d0136) (w 0xa8c06380c300a5 0xe9424d820480a7 0x45c1fa813100a6 0xec033849501fe)))))) (q (q (q (q (q (w 0x29406981cd043a 0x84004811d0026 0xd9c0e34013802a 0x58423a89390afe) (w 0x324033849501fe 0x45408e8063043a 0x8c400980210012 0x4c2ed80088027)) (q (w 0x242ed83e48027 0xa0405740098026 0x1ce430f87748027 0x14e0e880c08043) (w 0x8601082810165 0x49a061c7030ea1 0x227c1ba852d0752 0xd143af88eb060a))) (q (q (w 0x1b04292869b0eba 0x24274816f0bb2 0x2ec056873a818f 0x31c04d811b0146) (w 0xe141c388c88177 0xd1447589150986 0x31c05d87610586 0x2ee2f085ad0012)) (q (w 0xd12063c41711a5 0x8c400480bb0c9e 0x199409d40bb8eb6 0x15142e787050aae) (w 0x1d94274853b11be 0x1d5a08ac7510136 0x1241d5841513a6 0x219442b845f1182)))) (q (q (q (w 0x155c09d865b0cc6 0x2c3408a811b0146 0x26c3b287510eb2 0x1d6c05d85db0012) (w 0x4541a586e6822b 0x48208bc09b0176 0xe7c09d411d89d2 0x49e3a887650aae)) (q (w 0x4542dd80ad0031 0x4560048117023a 0x13bc212870f0cdd 0x23042e7854b14de) (w 0x1d6458688df113e 0x20143ae87650ebe 0x176434d86e90df2 0x1d4400481150a4a))) (q (q (w 0x7f40248756822f 0x187c140812f1662 0x149434d856f0cca 0x2408a84e70eca) (w 0x2ec2ed8751022e 0xf94024c2310eb6 0x45616989288177 0x239a08bc5db02dd)) (q (w 0xc3c0a18373022a 0x42c34788790752 0x42e3cf87a109ba 0x20cc28789b10a69) (w 0x4041d784f30cde 0xc3c169852311e2 0x3fc1b78371049e 0x66c1ba8385070e))))) (q (q (q (q (w 0x1ac2fd88f70752 0x199421987b11886 0x42c40286f90ade 0x149436685d90d82) (w 0x1ae27481170ec2 0x66a085c3a9011d 0x57c24b41158752 0x1d7444f8305161a)) (q (w 0x1764035869b0d82 0x13a408b87610a4a 0x3408586e680d7 0x42c2ed806a8217) (w 0x12405d84e9022e 0x542035c75b0012 0x12940b5801b075e 0x1d8c3fc852d0562))) (q (q (w 0x1d5444f81dd161a 0x1a6c3ae875f0eb2 0x1b0441786470a4a 0x2427481170bb2) (w 0x8c43ad806b0176 0x1a742f287588037 0x28c140874510c6 0x74c0aa82370e76)) (q (w 0x1d840f880390136 0x139c104406b8bb6 0x2ec00d800900d6 0x4d2004c75b0092) (w 0x6c00485bb015a 0x2602480bb0866 0x1ba400dc3910851 0x177c01e804f0a4a)))) (q (q (q (w 0x5600a80090286 0x32414080670085 0x5600a87650392 0x10e04d83c51655) (w 0x1d8401e861f0059 0x30414080f30bbe 0xeac033865b0dba 0x26c59585250b1a)) (q (w 0xb600480150286 0x75c15180670c65 0x18c10e81c90192 0x542748009005a) (w 0xb610e8074802b 0x5600a80190415 0x5ba024c927138d 0x1c2027c4e90bbe))) (q (q (w 0x50c03b406b8752 0x1de004804f00eb 0xf205dc0090bbe 0x13c292865b0042) (w 0x177c05d87650012 0x1ac04740218012 0x26c273802103fa 0x3640244021802a)) (q (w 0x1d64475882c807b 0x84047c75f0eaa 0x177c04d8143002a 0x18405940158012) (w 0x1ce43ba4015802a 0x1d92010c7770ee6 0x6e29286e90036 0x6a05dc04f0011))))))) (q (q (q (q (q (q (w 0xfd206cc0090bbe 0x1c2079c1370262 0x23ac298830f02f6 0x242ec86c10ebe) (w 0x242ef81270286 0x42e052801480e3 0x177c038806b0c89 0x17416d40718012)) (q (w 0xe4447a873a822f 0x124057411d8eca 0x2d8c2c888988093 0x1d640ee84630756) (w 0x242ef87610eaa 0x20bc32384e701b2 0x28c08585250dd2 0x560388127002a))) (q (q (w 0x9200cc0bb0031 0x6405d8015015a 0x2ee02080da80e3 0x1d743b280410219) (w 0x177c29286cd01b3 0x5603880150012 0x1c63ae81cb0ea9 0x52085c5dd0011)) (q (w 0xe200ac0090bba 0x540048355009e 0x4360528018809f 0x1d5c2ec88050341) (w 0x136c27485dd022e 0x13c004810d0242 0x6600485df0032 0x6406b80750191)))) (q (q (q (w 0x13e00a83550072 0x8cc1258ad90e4d 0x43605a82811162 0x13e00485df009d) (w 0x6427380750329 0x1d406b80c880eb 0x311401e4075802a 0x5403b81f103b2)) (q (w 0x43201ec01909ce 0x1c43b2800d01ae 0x13c03a803d0386 0x242ee80150032) (w 0x7d201ec0090bbe 0x122a027c73b052a 0xf400c84e700ee 0xf203ac0090bbe))) (q (q (w 0x12c1fc403d814a 0x1d40098535035a 0x6429286cd01b2 0xaf438a807080ef) (w 0x1d4009856f0cca 0x5400c803d00ee 0x6429286cd01b2 0x74446f81808027)) (q (w 0x122009c0190026 0x5400981f1188a 0x177c03a801909ce 0x24fa004c10b0012) (w 0x4e0e980c10502 0x17643608b671685 0x4c10a84db0ec2 0x4e06481430012))))) (q (q (q (q (w 0x560338b2b011d 0x26c275806b0265 0x1b404080ff0226 0x50c00a80090026) (w 0x38200cc09b0026 0x4fc1d4803d812e 0x44c2d08133027a 0x164040805f01fe)) (q (w 0x26c275806d0012 0x50c00c801501aa 0x4c04e80130136 0x6624188ba802b) (w 0x2692024c0610399 0x187c0104061838a 0x5405982810eca 0x86024856f0cca))) (q (q (w 0x3fc1d480e701b5 0x84059821d005a 0x10401d4049802a 0x8400a8049005a) (w 0x16402f803c8093 0x269424c80f3038a 0x2401080d50092 0x5408d80150026)) (q (w 0x8fc53b81de8027 0x17d200aca9b0612 0x26c17388c30346 0x102427d85f48043) (w 0x20407f403d8136 0x2400984eb021e 0x12604d806f00da 0x12402cc5df0461)))) (q (q (q (w 0x1a4c48f40498026 0x177c27e84130b76 0x3fc120837d093e 0x874033805f0502) (w 0x4c04981d3039a 0x14a2035c0490012 0x1d6446f873b0906 0x12406440718aae)) (q (w 0x11dc2ef83e680eb 0x19c00a84710eae 0x13ac03180b30502 0x3fc0738070802b) (w 0x24c059821d0502 0x1240358075002a 0x4c02c80090026 0x274118806e802b))) (q (q (w 0x4e00980150bbe 0x563ac848301b9 0x1d5c05680a50e76 0x26c27580091532) (w 0x4a024c0130146 0x50c0474059814a 0x16404d804900c7 0x1d1448983e68093)) (q (w 0x843ab80ad0bbe 0x26c27580130012 0x142010c0590092 0x1943a2840f03ee) (w 0x28c2ef805d015a 0x164024809b0026 0xc043ad40218042 0x1d942c985570586)))))) (q (q (q (q (q (w 0x16401087570bbe 0x2b42dd40218092 0x4c02480210bbe 0x155c00c87588043) (w 0x294092873b0b22 0x8400980eb025e 0x6409780248033 0x6600980eb0042)) (q (w 0x199400c85570379 0x2b405d40198ade 0x862009c0190026 0xd34275809b01ae) (w 0x8b200cc0090026 0x3fc0fc82e9059a 0x56407a81d9029a 0x19dc036803906aa))) (q (q (w 0x864112879503e2 0x4c00c802183e2 0x2fec0a940198012 0x257c28080ff03fe) (w 0x1e5404d806d09d6 0x12600480130032 0x5d402281770b45 0x643ca804907ea)) (q (w 0x4c01080090026 0x61451740138012 0x26c0314019882a 0xefc34989188043) (w 0xdc419f837505a2 0x13fc28381a3007a 0x15b407f81890bba 0x240098a2d00da)))) (q (q (q (w 0x11c2022c09b09d6 0x171416882ff077e 0x132c27d8365063e 0x53402580090812) (w 0x204060820f0502 0x28b4036856d01fe 0x1d5a024c0090026 0x12c01e40198032)) (q (w 0xb9c02480190b8a 0xa040a6804505a6 0x3fc04080c1041e 0x4c04d84eb0ada) (w 0x1d6a00cc06d0012 0x14943668509034e 0xf44c485c4807b 0x83c0a685dd0086))) (q (q (w 0x15b407f80810182 0x1b4004801309d6 0x64047809b0032 0x1cea00cc09b0286) (w 0x15b407f81890962 0x4c00c81ad00da 0x66004809b09d6 0x3fc00c8041004d)) (q (w 0x4c04d84eb0ada 0x29400cc06d0012 0x5600a8756804f 0x1cec00a8a9d0041) (w 0x640518027015a 0x1cc2e240198012 0x165425584f907c2 0x5bc03080ff033e))))) (q (q (q (q (w 0x16a40258b2b0076 0xa0423889390d56 0xb42ee805f00ce 0x4c10e80c90166) (w 0x1c5a010c0190012 0x1d6c3af8759094e 0x2ca013c7610876 0x2164182402d833e)) (q (w 0xa0421d875b057e 0x34c0e685dd0752 0x9a01dc0210026 0x13ac09c80ff022a) (w 0xec2ee80190012 0x6410e80210026 0x4a010c02102ce 0x2b4010c0210bba))) (q (q (w 0x2a7400a873a8077 0x28c00480a50076 0x17740b340158042 0x8400a803b814a) (w 0x18407f40158026 0x17742dd86e70482 0x4541d481608043 0x4e401685aa807b)) (q (w 0x6400a802109d6 0x16aa010c0090026 0x560098015015a 0x5410e40218042) (w 0x102200ac0210032 0x8a200cc3a9038a 0x540a285ad049a 0x9a010c0090026)))) (q (q (q (w 0x177400c802d814a 0x4c00a81450226 0x71443540198012 0x16f420782e9004e) (w 0x19409280a51022 0x3ac0a285dd00ba 0x44c009808d0152 0x3fc00a80190012)) (q (w 0xb200cc02100da 0x4c00a81450bba 0x64010803d0012 0x8401d80128013) (w 0x4c2ee82310012 0x5c403280208013 0x6600a80130012 0x9435f80890425))) (q (q (w 0x240f584810032 0x176c00980150bba 0x6dc49d40098026 0x560e880b48027) (w 0x660b489a102d9 0x860b589a1044d 0x17ac00b86290195 0x3c40cc82930522)) (q (w 0x4240db87670806 0x196c437875d0ea2 0x9e29585250bb2 0xc3c016cc470ea9) (w 0xb4c1ba83570332 0xa7c12d81b70d1e 0x1d443af8109113e 0x1af4366886f0eba)))))))) (q (q (q (q (q (q (w 0x9c48a85250bb2 0x75411a821a804f 0x2401387608077 0x175425f8b7e804f) (w 0x8e400b802103d2 0xec0788199056a 0x1d740848411036e 0x220c3b087510a56)) (q (w 0x1494366865b122a 0x163442e85d910de 0xdd4433403d8012 0x1a3c0cc82d31372) (w 0x42414f825b036e 0xf43ae875f113e 0x176435e86cd10de 0x188c00489150a4a))) (q (q (w 0x6c01387610ea2 0x560a180148037 0x16dc2dc82fb020d 0x8f432d86e90c3e) (w 0x2174029883e804f 0x424458858d0502 0x243ae87650722 0x51c04a403d8ea2)) (q (w 0x1063a4825d0252 0xf600d85db0079 0x1d941c881570c7d 0x6c01e85db0c46) (w 0x8e400c80f08037 0x660db87671052 0x65a01ec1090e85 0x9a021c5d910de)))) (q (q (q (w 0x64c23040458b26 0x23e4024c30f0eb2 0x13a400d80a30a86 0x5e4024836e8097) (w 0x6d401587170736 0x12c0a1803d04ba 0x1d7400d80a30012 0x29c2ed811c807b)) (q (w 0x50c5838543064e 0x196c274801b04ba 0xab4323803d0a4a 0x2b3a024c0090eba) (w 0xcc2ed80bf0bde 0xf43aa80490062 0x1634323885d0076 0x243ae8109055a))) (q (q (w 0xec00c403d8ea2 0x14ac3ae87610212 0x176443785250cb6 0x2401e858d10ba) (w 0x215c063403b8ea2 0x29bc46d403d8cf6 0x1b74531825d0082 0x42414f82f50b1a)) (q (w 0x1262ec8805128a 0x7c1958a371205 0x7e1ba83970aee 0x1241c8800b043d) (w 0x1b74531885d0082 0x42414f82f50b1a 0x2e2ec8805128a 0xdcc19f801f06e1))))) (q (q (q (q (w 0x63c2ed80be803f 0x7c3aa835b0a66 0x1b042b0800b0056 0xa7c16985d9113e) (w 0x2e3ae81090ebe 0xc3c1ad83750059 0x6dc347825b0e92 0xa7c169800b0ec2)) (q (w 0x1d743af889f0212 0x1b0429286cd0036 0x1d44004803b0bb2 0x50c522857c8017) (w 0x17240218199042e 0x6dc2e187670a8a 0x1b742b78637017a 0x6c4022401f8b1a))) (q (q (w 0xb63b28525017e 0x177414983150eb5 0x13b42d68503036e 0x226c36680090eaa) (w 0x14942b786650ec2 0x176c01dc00b0012 0x2401d8561005a 0x2f201dc00b09da)) (q (w 0x2c276876111d6 0x15842ed802c8083 0x1e6c1718758805b 0xb9c54d875b082a) (w 0xac3e540438606 0x13b4411801f074e 0x2c004856f0cca 0x7e3b0803b064a)))) (q (q (q (w 0x172400c821703b5 0x2f428185c30522 0x1d642b786370cca 0x1d840218757003e) (w 0x2c01d84ed0012 0xb14341401f8a56 0x4ac5e485530d72 0x173c2da81fb052e)) (q (w 0x220c3ed87cf05ca 0x1cec34e869f091a 0x1d941d3841d07d6 0xe4c3ab875b11be) (w 0xc9439b85df0bb6 0x14ac005803b09da 0xb92015c01f0ac2 0x105446f87650aae))) (q (q (w 0x2a6c2ed875b0586 0x7c01d800b0606 0x213433e403b8056 0xec3ab801f0eb6) (w 0x7c2ef802b0eb2 0x2401680090082 0x2e3a8800b09da 0x1d6a00fc2531841)) (q (w 0x1d843aa84ed00aa 0x8cc07787128057 0x1d8401585dd0b86 0xd22015c0090016) (w 0xbec614402d9362 0x1f841ce85fb0a1e 0x1d743aa864f0ece 0x243b081b70056)))))) (q (q (q (w 0x10540e786408077 0x1fb407683750a8a 0x237c38987e316ba 0x1b3437485dd0eca) (w 0x12c429285c30e76 0x1d840db803b0eb6 0x2401584e90eba 0x1d9c36680228077)) (q (w 0x2dfa011c5250b86 0x10600481b702fe 0x1d5c1ac80870419 0x1c4c0d089830fc6) (w 0x170c35780410eca 0x1d7426e856f0b1a 0x1d843af81b70056 0x2c004803b0eaa))) (w 0x57 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,103366442541170),(1,15054128484547444342809),(2,34456452142077007930638368),(3,129207314800754),(4,46),(5,12214755360),(6,1761313),(8,136354878382177),(9,11142869310560962732074),(10,103364428193835),(12,6491118823108328266932630055075872),(13,126456052269171),(15,136904701305001),(16,4021867618219371855882),(17,36271944034540772043120672),(18,10469916705),(19,1020099166657345773387079024672),(20,16711606425),(21,131955220701216),(22,871539107022961239042048655385),(26,569520124079038965223455580193),(27,8522940745993075220505),(28,12281856078),(30,8701433526455779793781003018428448),(35,100615649935474),(38,6775072593529606585026371066912782),(39,85770028081243),(43,70730241089731879131857010),(45,71032915307048244773888033),(52,1116976278055739479),(62,3813582616319374351706124861669393568429908015),(71,1080992568060788778),(72,15772000427),(76,11142315362309238022189),(78,1466482),(79,747771098652333547634081218592),(82,1794203),(83,14698127515),(85,15394974810118),(87,12617924778),(88,39881505337833555902650275569460502575),(90,103366039781530),(91,2150175605256508026951318419103754),(95,136351656050720),(96,12617924762),(97,100063678693408),(100,11946770586),(102,75263712904279538611200114),(103,299616249887948637348582506528),(104,168232929886259),(107,1499315),(110,517964540790104090),(113,6775072593222726550616138966229006),(114,34458555305116079971754016),(115,12684992669),(120,1360149213027319846),(122,100616455241842),(123,4464508412844644319273),(126,544997682620997665),(130,8486331036854419079215),(131,4132543606551738818600),(136,7342531893376476957884493351698472),(140,1040455772025569327),(143,62129588371516),(145,1612345298024603689),(150,299615645461810701747874029590),(160,8892371075658583056529),(164,168229104672791),(165,12282282134),(169,1540247),(172,101167352037490),(173,9150639004040094359666),(177,136355616964791),(179,1080987070502649888),(182,91284894117780385517895718),(185,124257230577778),(190,2454453844713153936413725003431968),(191,508965588275159088),(193,134156122996783),(195,299615645646399753418871013416),(197,74962034928262586548764719),(200,129207314604146),(204,1360113478899384334),(207,12684951709),(210,126458267099183),(212,12617965722),(213,616559427904779190493594697873),(217,13577348635934796931113),(220,10402668577),(221,103366375219314),(223,128654807089199),(224,3758481453),(236,103366375194738),(242,824258247879999602),(243,1121523313090568306),(246,101716369662106),(247,2213825487468602114080),(248,12282388594),(249,513438948245471272),(257,14698340522),(259,3758489632),(264,53330005327897),(271,1396146674501730326),(272,1396146124410372118),(273,1630361895557537869),(275,1342132619454013450),(279,1058466873409642653),(283,100616723734642),(289,871539107022875661303279779865),(291,25841274978329),(300,968391028141899890),(301,1657386792460615727),(311,1657456619972001840),(341,136351656149024),(350,175925887434784),(352,175925618933792),(353,15034171485),(356,513468638280368134),(357,1396214294534086694),(359,12323339334091253866566),(368,63779258458189),(370,36574286124867380446691360),(390,36574175493933735849885736),(413,136351656902713),(417,1585320400450592800),(430,8523409193480704614602),(433,544988887333396560),(444,1837530776011939919),(453,36574286192429072042909728),(454,1085496716705767622),(456,12214804537),(462,62129386946608),(465,126458871079033),(476,1040445326933696657),(477,15054128497742792220704),(484,14698569842),(493,127243907139973097386860582),(495,1058469622188728477),(497,33853797224871843798065199),(502,3221594144),(504,940945655496928100330274218041),(512,1540279456911474710),(514,1540278906820018198),(532,13873068568094002012216),(553,109411771653782901061181479),(558,1558296054712647754),(559,1558296054712647706),(566,117659959230487),(567,1058466322378367130),(593,1585320401323098192),(598,63778184716348),(599,1585320400987529296),(603,129207314800791),(605,2029358041783033077782),(609,53332488683552),(610,66528171720760),(612,544983387359035417),(619,1657386792527921199),(626,129208120270962),(629,15705333875),(653,36271648864101102147436584),(657,12349530278),(658,413),(666,4026925088),(683,16644489273),(684,66528238829624),(695,432),(700,8633846428353745231919),(710,420),(733,15033663521),(736,15772475506),(737,62126165450784),(748,424),(759,27179171846),(760,27447607302),(761,224853617901608),(778,3350817),(779,216057524879400),(782,213310893555784),(785,704545),(789,7708226869975078991171395145662512),(791,3350827),(794,255041945181199821217651351566),(795,3547439),(797,3186995),(799,1974368),(801,3383607),(803,3514715),(807,131955220553809),(809,26297162157928486757777430),(814,1540347076943732758),(818,3547457),(821,218258695880776),(823,224306009833544),(828,3481935),(829,3514703),(836,3449175),(837,3514711),(838,1364706691409035286),(850,1441214007192518703),(855,3449191),(856,31435871654542306642878486),(862,3416427),(863,15033630753),(866,986407080079573106),(874,101716906573991),(878,3449203),(882,12987052816778588848157),(883,15033565217),(890,1121496924475826326),(896,544999334170386520),(905,16644243513),(906,1117010917370249273),(919,856683826994317094600625569815),(923,8892389116448727556303),(932,463901001410535438),(933,544997681010171936),(947,62126433886240),(968,134154848264306),(973,53332421574688),(977,63779258589276),(978,1117016964818419826),(994,66527433523256),(1011,119311441690777),(1012,3383599),(1015,891425033308082321392344514600),(1025,544988887400505424),(1033,62129588273200),(1034,4026990640),(1040,1058472920119394418),(1045,517973337956999210),(1047,428),(1050,7748434218219788238904),(1055,1396182408629731366),(1058,136355885252793),(1061,13872496542212252172313),(1062,544988887333396512),(1067,3514721),(1070,3449143),(1079,3481903),(1089,3416445),(1091,15100739641),(1096,981848498025357409),(1103,128650578813027),(1111,63779392602162),(1112,4026990624),(1123,213860313587727),(1135,16643956851),(1141,16108044397),(1142,93696215596118192817561625),(1144,53332421525578),(1151,175929981050912),(1154,66528171884636),(1155,66528171753532),(1162,416),(1176,311),(1182,1053908840976621628),(1213,13577312604388260962351),(1218,14161477815),(1236,20602503174),(1240,27448025128),(1241,108202698242195238399959087),(1244,126457662332999),(1270,14020070494803673833564),(1297,121510733349021),(1302,1121523315976560841),(1303,12618554794363924963398),(1304,136903761952921),(1305,136901614207129),(1307,120960977617053),(1324,1044962122311327951),(1328,986399382491603098),(1357,127008090284239),(1377,4464621032526035189812),(1388,968375087236792473),(1413,1657386792259280913),(1414,14630527069),(1425,224308023312483),(1426,4464639043075850993704),(1441,15503081578),(1460,136349643120727),(1464,134154512908402),(1468,7626485627525553365355790273511464),(1472,2039920),(1495,222657614946376),(1511,940945655496914586780666634288),(1522,891425031574052344718489354278),(1523,11437526291494759424041),(1543,108202661326189092844003375),(1548,12618469225971206258775),(1550,34156139337732942140399648),(1562,111225640025564664534827056),(1564,26297014516404308202872842),(1598,129207382008015),(1602,16644964449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xd0c121802d1161 0xaf2016c82f10ae 0x6bc0d882431362 0xee32d869b0006) (w 0x185c29186b70fdd 0xa4c14882330246 0x1abc2d68535040e 0x176c01540418b1a)) (q (w 0x8cc2e488b08087 0x4040c685231056 0x166c30b86b717ca 0x6bc2c686af0b5a) (w 0x18fa020c0410362 0x6c4022c5f30776 0x9240224049835e 0x12429a82070526))) (q (q (w 0x15bc42b866511fe 0x243aa802b105e 0x6fa015c0430eca 0x10e00480d7014a) (w 0xc9463e835d0bc1 0x50c0a9809e808b 0x243b38281015e 0x164c2da404b81ae)) (q (w 0x2a6c20a85250dd2 0x52c0f6822a80a3 0x80c04880a5096e 0x18dc025405381ae) (w 0x2c3b080558ade 0x1f9c38982e480b3 0x1cdc1c684150586 0x1d6c3b282e71536)))) (q (q (q (w 0x2134029875880bb 0x237c3ad805d0eae 0x1642ed85df0eca 0x58a029c02b0016) (w 0x18dc02587610bb6 0x12e00580530ade 0x8e0db85ad0045 0xb8428a847f0cdd)) (q (w 0x237c13789ed1362 0x1d6401187650492 0x1d9c36686f90086 0x1d840db85250b86) (w 0x12c27680090ebe 0x142402840238016 0xac2ed8a590eca 0x146011804b09d6))) (q (q (w 0x18fa029c5db0045 0x1d940218759019e 0x8c028875700a6 0x2c015835509da) (w 0x10446f40238096 0x10c3ac83b10af6 0x1642b081a50eae 0x1d7444f858d0dba)) (q (w 0x2c025875f0046 0x67c0d4400b8012 0x16ec35f80a70282 0xee453040238bbe) (w 0xefc51b402b814e 0x1062dd8a2305a2 0x2d2021c05b0015 0x1872025c09101ce))))) (q (q (q (q (w 0x29c23788c705de 0x153c2848009009a 0x18dc36684af12f6 0xe743af867b10ae) (w 0x5fc417856f0a4a 0x2c2dd875b0c46 0x372028c009036e 0x188c3ac80ab0586)) (q (w 0x13401880330016 0x20bc33d856f0c6e 0x1440db839d0a12 0x243b087550c9e) (w 0x136005875b01be 0x7c0cf81b90351 0x10200fc5bb0eb6 0x10c18f84eb145a))) (q (q (w 0x2c2dd86e70056 0x128c2a780b68057 0xdaa020c56b095e 0x1041ba84c11832) (w 0x23c422f830f003a 0x6dc3ad852b0586 0x20bc42b86470d16 0xd5400485250d9a)) (q (w 0x188c01587590762 0xc6422e401d8016 0x1fc25e872f0156 0x4641698405145e) (w 0x1d4400e84eb0ebe 0x191c345875b01be 0x1d641d88009105e 0x7c00586230056)))) (q (q (q (w 0x155c262401d8016 0x13400e85e0803f 0x6e400d401d8ec2 0x6e00e800b0eb6) (w 0x6c64280290d7d 0x12b200dc75b0016 0xad4011875911be 0x1d9420e84c50722)) (q (w 0x1b9c3ad86230bb6 0x6a00ec01b0016 0xe8c00f401b8bb6 0x7400d8765083a) (w 0x6e00586230eb6 0x123c315401d8bba 0x1cec46f82950ba6 0x1b342b78665036e))) (q (q (w 0x1d9400485250df2 0x1c9c389884a803f 0x153c2b540238eca 0x1854308866b06f2) (w 0x22bc0a484008053 0xa420c83ad098a 0x20bc345860f0c76 0x2c2a014c5250d9a)) (q (w 0x3a4017838301c6 0x237c011808b0052 0x1d9407e801f0172 0x6c25c8755003a) (w 0x18dc417867b036e 0x149437486cd0ade 0x2c31180090ec2 0x1d64022893c803b)))))) (q (q (q (q (q (w 0x1d9439d804f052a 0x1d8400d801d0bba 0x30d419b8904803f 0x145c56185f30cde) (w 0xa4414984210832 0x6dc35284c50b6e 0x11fc1ef87588047 0x2f3c483893d16f2)) (q (w 0x8c1228249056a 0x177446f8765003e 0x19940db801b003a 0x1be437486cd0ade) (w 0x188c00487610a4a 0xfc4380401d8016 0x177446f84290eca 0x1ba437c801d0eba))) (q (q (w 0x188c3b085250d9a 0x6c2ef801b0016 0x1d4200dc5c10017 0xea00ec7270476) (w 0x7e25d821f0c86 0x240d781b10059 0xc01885f08047 0x198c3f488570332)) (q (w 0x1ec01182c10cb6 0x1d443ae8109003e 0x2439387550eb6 0xe00d86bf003a) (w 0x81c00fc1af0009 0x1d443ae81090047 0x7400d80090016 0x4b42ef80b0803b)))) (q (q (q (w 0x1d943ae82d90d62 0x1d5423685dd0676 0x7400686230ea2 0xe004801b0006) (w 0x139441081731309 0x8da00ec00b03e2 0x170c00440298286 0x1d842ed80108057)) (q (w 0x463ad801d0056 0x6dc11b814303dd 0x40414087610546 0x42ed80fb01f2) (w 0x8cc389810502b2 0x2400586bf0022 0x1d82008c003003a 0x221c015c5df0056))) (q (q (w 0x1a43b0402f8022 0xbc31185dd0eba 0xc00e80110bbe 0x149401d82108007) (w 0x1d6c3aa86bf0012 0xaa008c7270ea2 0x763a887270476 0x744345865d1069)) (q (w 0x1d945b484c9105e 0x34311846d0bba 0x1c9c3a8823b003a 0xb2008c00b0022) (w 0x1d6c123803b07da 0xe400485250e4e 0x7635f80110016 0x611982810001))))) (q (q (q (q (w 0x1d842ee87150b85 0x7c4004800d0bbe 0x3600e80110016 0x60a008c5dd0039) (w 0x1c4c5b485590b22 0x343ab80110eca 0xe00580090006 0x170a006c1071029)) (q (w 0x1c9c3a887610476 0xc1aa80390012 0x114a008c5db0016 0x1af400285c9164a) (w 0x1d2c48a81af004e 0x2fc15582470a4a 0x1c9c3a88b430eca 0x4419d800909da))) (q (q (w 0x2c00183550072 0x2400f80c2800b 0x42400ec7510016 0x1d4400fc75d0eca) (w 0x24008833b000a 0x2c00183550072 0x1d7449888ec800b 0x1d943938b69006e)) (q (w 0x188c35f87510bba 0xd5401c8009000a 0x1b12001c00b0006 0x2c0018443010a) (w 0x4601e86b2800b 0x62015c49d045d 0x66437865b046a 0x26c460e822703dd)))) (q (q (q (w 0x1aa40188baf0c5e 0x18d4286850f0d4e 0x303c0db89b309c6 0x1d5432781090022) (w 0x1d443ad875d0ec2 0x2c00287570036 0x178400484570a56 0x7a002c00b000e)) (q (w 0x2400d87510aae 0x2c0c880050bb6 0x170c0848018800b 0x1d743b085250bb2) (w 0x14ac004801b0ea2 0xe41aa81668023 0x46002800b0022 0x170400f40198bb6))) (q (q (w 0x2400c87510aae 0x12416040198016 0x196c34d859f0b62 0x1d64292838b0986) (w 0x176c3ad8b0d0eca 0x442b080190072 0x14ac0058009000a 0x8c2ee8556800b)) (q (w 0x1d442e0875d0212 0x46002800b0012 0x6dc29a8001040d 0x1400885df0ec2) (w 0x1a000c00b0012 0x1a3400940058016 0x3240628143146e 0xb4400780a10182))))))) (q (q (q (q (q (q (w 0x28c40538009019a 0x17044dc80030056 0xb3c23a40078016 0x194c32483ab0cf2) (w 0x28cc003400f8442 0xc00781d10096 0x29c004875d0212 0x1e00585c11372)) (q (w 0x18b435a863702d9 0xb242f78165181e 0xcc00380790356 0x193c0db86350062) (w 0x188c06a852b0ec2 0x1d442e0875d0212 0x940158a310012 0x176c001800b0002))) (q (q (w 0x437380050eaa 0xcc16440058eb6 0x1e0058009181e 0x8d415a80210ba9) (w 0x30e410f400f8472 0x1d2400b8007001e 0x42431181b701e2 0x1abc4378b810012)) (q (w 0x16342ec888310ba 0x14ac00282c3122a 0x43a886e7007e 0x1600585c10eba) (w 0x167c41f81c103e5 0x1f142ac885d0a26 0x1d942ab841d0b1a 0x1d6c3ae8109000a)))) (q (q (q (w 0x2c00487510b82 0xa002c0010c46 0x79436a40078106 0x24400380f50456) (w 0xc00581f1046e 0x1c2ee8004800f 0x3e0058001004a 0x42428583db0b19)) (q (w 0x17043ae87610eca 0x1d4400285df001e 0x240008025000e 0x3943b040018016) (w 0x1d6c3a8800b0012 0x162ed80010ebe 0x1af401385c90221 0x40c084818d035e))) (q (q (w 0xaac48a85250b86 0x1d44004801d0186 0x43af87650aae 0x15c07a4005800a) (w 0x2c0f88003010e 0x9644228790800f 0xc0438ad9008e 0x1bd2007c00b03e2)) (q (w 0x2c0f880030106 0x5f4014873a8023 0x1d5c292869b0dca 0x2c01c8457000e) (w 0x1d5a003c7650ebe 0x1d943cd841d001e 0x1d6c00880070eb2 0x2dc2002c001000a))))) (q (q (q (q (w 0x1e8c04e85910792 0x176c3b0825b097e 0x1494366875b0016 0x2400280010ebe) (w 0xad416580b4800f 0x12fc0a1811f0502 0x1494366825b01e2 0x40c007c1b90012)) (q (w 0x8041c382930a36 0x224412d811f09ae 0x13b42ed876111d6 0x1d7c29286cd0b5a) (w 0x1764437858d10ba 0x1c58680010012 0x1e3ad80050ea2 0x163442e800f0ebd))) (q (q (w 0x400285d910de 0x1d745c080090212 0x1e3a8875b000e 0xc344d88b230445) (w 0x96c28b8186801f 0x1f143b088eb036e 0x1b34311875b083a 0x3da008c75f0a4a)) (q (w 0xbe40838be7002a 0x205414085cb1006 0x2422b80a700fa 0x1a2442e87c50016) (w 0x15642cf859d0b1a 0x1fc4d44013883a 0x3dc10f80d1029e 0x2c004810317ce)))) (q (q (q (w 0x3200ac58d10ba 0x1d641b182f907c6 0x1f1400580250026 0x167c00a80110ac2) (w 0x155c3ad841d0ab2 0x243a880070eca 0x1431180010ebe 0x2640f9883e801b)) (q (w 0x167c00a800d0212 0x17642ac885d10de 0x1d6c2ab841d0b1a 0x2c3a880070eca) (w 0x24002875f0c46 0x9440ad40078002 0x36001800b03ce 0x562008c00b0375))) (q (q (w 0xc128800d006a 0x1c11b85790072 0x2c01280010012 0x42001c0050dce) (w 0x940038003033e 0x2052001c00b000a 0x155c28581b3001e 0x1b3413785dd0eca)) (q (w 0x245429288130d7a 0x1d7c3b088eb036e 0x400580090bbe 0x67c0ec40058006) (w 0x340a1808f014e 0x1d8402a8025046e 0x2c01c83550bbe 0x1e0008003000a)))))) (q (w 0x1c27387a50315 0xc00281f10bba 0x580090002 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h55 h59 h61 h67 h69 h79 h96 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s2563740 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1306 18),(R Z2193 u59 59),Z3385⟩,⟨(R (R Z533 u9 9) u15 15),Z1500,(R u62 Z2337 62),Z3704⟩,⟨Z917,(R u98 Z1828 98),(R (R Z2642 u119 119) u123 123),Z3877⟩,⟨(R u82 Z1115 82),Z2020,(R (R Z2938 u59 59) u61 61),Z4060⟩⟩,⟨⟨Z287,(R Z1367 u59 59),Z2231,Z3496⟩,⟨Z617,(R (R Z1550 u96 96) u126 126),Z2370,Z3762⟩,⟨(R u18 Z971 18),Z1881,Z2680,Z3914⟩,⟨Z1161,Z2053,(R Z2989 u50 50),Z4128⟩⟩,⟨⟨Z382,Z1404,Z2258,Z3561⟩,⟨Z707,(R (R u32 Z1631 32) u64 64),Z2453,Z3806⟩,⟨Z1021,(R u98 Z1936 98),(R Z2751 u125 125),Z3950⟩,⟨Z1211,(R u73 Z2100 73),Z3112,Z4163⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1452,(R Z2300 u61 61),Z3617⟩,⟨(R u32 Z794 32),Z1777,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3841⟩,⟨(R (R Z1072 u69 69) u81 81),(R Z1983 u55 55),Z2859,(R (R Z3977 u15 15) u79 79)⟩,⟨Z1262,(R u98 Z2154 98),(R u128 (R (R Z3316 u96 96) u126 126) 128),Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),Z2205,Z3446⟩,⟨(R u73 Z554 73),(R u62 (R u32 Z1504 32) 62),(R u62 Z2343 62),Z3719⟩,⟨Z935,(R u98 Z1839 98),Z2647,Z3881⟩,⟨Z1126,Z2031,(R (R Z2960 u123 123) u125 125),Z4105⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z1389 u95 95) u123 123),Z2239,Z3517⟩,⟨Z638,(R u63 (R u32 Z1562 32) 63),(R Z2380 u126 126),Z3774⟩,⟨(R u18 Z983 18),(R (R Z1901 u69 69) u97 97),(R Z2699 u114 114),Z3923⟩,⟨(R (R Z1180 u95 95) u119 119),Z2058,(R (R Z3016 u114 114) u126 126),Z4135⟩⟩,⟨⟨Z388,(R u32 Z1412 32),Z2265,Z3577⟩,⟨Z718,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2460 u64 64),Z3816⟩,⟨Z1032,(R u98 Z1943 98),Z2757,Z3957⟩,⟨Z1218,(R u73 Z2109 73),(R u62 Z3195 62),Z1218⟩⟩,⟨⟨(R u73 Z455 73),(R Z1469 u61 61),Z2311,Z3632⟩,⟨(R Z799 u15 15),(R (R Z1794 u67 67) u97 97),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨(R u18 Z1081 18),Z1997,(R (R Z2881 u55 55) u64 64),Z4018⟩,⟨Z1268,(R u98 Z2163 98),Z3321,Z1268⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u82 Z1334 82),(R (R Z2221 u111 111) u123 123),Z3471⟩,⟨Z600,(R u62 (R u32 Z1513 32) 62),(R u62 Z2349 62),Z3735⟩,⟨Z948,Z1854,Z2655,Z3885⟩,⟨Z1135,Z2042,Z2965,Z4115⟩⟩,⟨⟨Z316,(R (R Z1393 u95 95) u123 123),Z2243,Z3536⟩,⟨(R u73 Z651 73),(R u32 Z1607 32),(R u63 Z2390 63),Z3789⟩,⟨(R u82 Z999 82),(R u34 Z1906 34),(R (R Z2724 u55 55) u61 61),Z3931⟩,⟨(R u32 Z1187 32),Z2076,Z3087,Z4153⟩⟩,⟨⟨Z404,Z1428,Z2269,Z3591⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2475 128),Z3829⟩,⟨(R Z1044 u17 17),(R u98 Z1950 98),(R u62 Z2768 62),(R (R Z3964 u15 15) u79 79)⟩,⟨Z1235,(R u34 Z2125 34),(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1235⟩⟩,⟨⟨(R u73 Z491 73),Z1478,(R (R Z2325 u111 111) u125 125),Z3642⟩,⟨Z821,(R u34 Z1800 34),(R (R Z2616 u55 55) u59 59),Z3862⟩,⟨(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),(R Z2908 u119 119),Z4044⟩,⟨(R u73 Z1277 73),Z2172,Z3327,(R u73 Z1277 73)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1344,Z2226,Z3489⟩,⟨Z613,Z1532,Z2359,Z3756⟩,⟨(R (R Z964 u67 67) u81 81),Z1872,(R Z2670 u50 50),Z3902⟩,⟨(R Z1154 u55 55),Z2046,(R u62 Z2971 62),Z4121⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R u32 Z1399 32),Z2254,Z3546⟩,⟨Z671,(R u32 Z1623 32),Z2435,Z3800⟩,⟨(R u82 Z1009 82),(R u34 Z1917 34),(R (R Z2747 u119 119) u125 125),Z3938⟩,⟨(R u32 Z1197 32),Z2093,(R (R Z3094 u59 59) u64 64),Z4158⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1440,Z2283,Z3613⟩,⟨(R u32 Z789 32),Z1763,(R Z2483 u111 111),Z3833⟩,⟨Z1053,Z1965,Z2789,(R (R Z3971 u15 15) u79 79)⟩,⟨Z1248,(R u34 Z2134 34),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1248⟩⟩,⟨⟨Z512,(R (R Z1496 u95 95) u125 125),Z2330,Z3684⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2624,Z3873⟩,⟨(R u82 Z1108 82),Z2014,Z2932,Z4053⟩,⟨(R u18 Z1297 18),Z2181,Z3335,(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R u82 Z1316 82),(R Z2195 u59 59),Z3427⟩,⟨(R u73 Z541 73),(R u32 Z1501 32),(R u62 Z2339 62),Z3706⟩,⟨Z922,(R u98 Z1829 98),(R Z2644 u123 123),Z3878⟩,⟨(R u82 Z1119 82),Z2021,Z2946,Z4061⟩⟩,⟨⟨Z288,Z1369,Z2233,Z3498⟩,⟨Z618,(R (R Z1552 u96 96) u126 126),(R Z2376 u126 126),Z3763⟩,⟨(R u18 Z972 18),Z1886,Z2681,Z3915⟩,⟨Z1167,Z2055,Z2994,Z4129⟩⟩,⟨⟨Z383,(R u32 Z1406 32),Z2259,Z3572⟩,⟨Z713,(R (R u32 Z1632 32) u64 64),(R Z2456 u64 64),Z3808⟩,⟨Z1023,(R u98 Z1937 98),(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨Z1212,Z2102,(R u128 Z3116 128),Z4165⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1453,(R Z2302 u61 61),Z3618⟩,⟨Z795,Z1778,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3848⟩,⟨(R (R Z1074 u69 69) u81 81),(R Z1984 u55 55),Z2872,(R (R Z3978 u15 15) u79 79)⟩,⟨(R u73 Z1264 73),(R u98 Z2157 98),Z3317,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1328 82),(R (R Z2217 u111 111) u123 123),Z3447⟩,⟨Z565,(R u62 Z1507 62),Z2344,Z3722⟩,⟨Z937,(R u98 Z1840 98),Z2652,Z3882⟩,⟨Z1129,Z2039,(R (R Z2961 u123 123) u125 125),Z4109⟩⟩,⟨⟨Z300,(R (R Z1390 u95 95) u123 123),Z2240,Z3521⟩,⟨(R (R Z639 u9 9) u15 15),(R u63 Z1566 63),(R Z2381 u126 126),Z3784⟩,⟨(R u18 Z985 18),(R (R Z1903 u69 69) u97 97),Z2700,Z3924⟩,⟨(R (R Z1181 u95 95) u119 119),Z2064,(R (R Z3017 u114 114) u126 126),Z4136⟩⟩,⟨⟨Z400,(R u32 Z1413 32),Z2266,Z3578⟩,⟨Z719,(R u98 Z1735 98),(R Z2461 u64 64),Z3823⟩,⟨Z1037,(R u98 Z1944 98),(R u62 Z2761 62),Z3958⟩,⟨Z1224,(R Z2111 u97 97),(R u62 Z3196 62),Z1224⟩⟩,⟨⟨(R u73 Z486 73),(R Z1470 u61 61),Z2320,Z3635⟩,⟨Z814,(R (R Z1795 u67 67) u97 97),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3859⟩,⟨(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),(R (R Z2883 u55 55) u64 64),Z4030⟩,⟨(R u73 Z1271 73),Z2166,Z3323,(R u73 Z1271 73)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1337,(R (R Z2222 u111 111) u123 123),Z3473⟩,⟨Z606,(R u62 (R u32 Z1515 32) 62),Z2351,Z3737⟩,⟨Z950,Z1860,Z2656,Z3886⟩,⟨Z1141,Z2043,(R u62 Z2966 62),Z4118⟩⟩,⟨⟨Z319,Z1394,Z2250,Z3540⟩,⟨Z654,(R u32 Z1617 32),(R u63 Z2394 63),Z3791⟩,⟨(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z2726 u55 55) u61 61),Z3935⟩,⟨Z1189,(R (R Z2088 u9 9) u33 33),Z3091,Z4154⟩⟩,⟨⟨Z405,Z1429,Z2270,Z3594⟩,⟨Z723,Z1746,(R u128 Z2477 128),Z3830⟩,⟨(R Z1046 u17 17),Z1955,(R Z2776 u50 50),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1236,(R u34 Z2128 34),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1236⟩⟩,⟨⟨(R u73 Z492 73),Z1481,(R (R Z2326 u111 111) u125 125),Z3661⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1801 34),(R (R Z2619 u55 55) u59 59),Z3864⟩,⟨(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2912,Z4045⟩,⟨(R u73 Z1280 73),Z2174,Z3328,(R u73 Z1280 73)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z1363 u59 59),Z2228,Z3491⟩,⟨Z614,Z1534,Z2362,Z3758⟩,⟨(R (R Z966 u67 67) u81 81),(R Z1875 u33 33),(R Z2671 u50 50),Z3908⟩,⟨(R Z1155 u55 55),Z2047,(R u62 Z2972 62),Z4122⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R u32 Z1400 32),Z2255,Z3553⟩,⟨Z694,(R (R u32 Z1628 32) u64 64),Z2440,Z3801⟩,⟨(R u82 Z1010 82),(R u34 Z1918 34),(R (R Z2748 u119 119) u125 125),(R (R Z3940 u15 15) u79 79)⟩,⟨(R u32 Z1200 32),(R u73 Z2094 73),(R (R Z3096 u59 59) u64 64),Z4159⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R Z1442 u96 96),Z2294,Z3614⟩,⟨(R u32 Z791 32),Z1765,Z2488,Z3835⟩,⟨Z1058,Z1971,(R (R Z2801 u114 114) u126 126),(R (R Z3972 u15 15) u79 79)⟩,⟨(R (R Z1256 u9 9) u17 17),(R u98 Z2145 98),(R u128 (R u127 Z3295 127) 128),(R (R Z1256 u9 9) u17 17)⟩⟩,⟨⟨Z520,(R (R Z1497 u95 95) u125 125),Z2331,Z3686⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2630,Z3874⟩,⟨(R u82 Z1109 82),Z2016,(R (R Z2933 u59 59) u61 61),Z4055⟩,⟨(R u18 Z1299 18),Z2183,Z3337,(R u18 Z1299 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R Z2196 u59 59),Z3428⟩,⟨(R u73 Z542 73),(R u32 Z1502 32),(R u62 Z2341 62),Z3716⟩,⟨Z926,(R u98 Z1836 98),(R (R Z2645 u119 119) u123 123),Z3879⟩,⟨(R u82 Z1120 82),Z2025,Z2948,Z4062⟩⟩,⟨⟨Z289,Z1375,Z2235,Z3500⟩,⟨Z627,(R u63 (R u32 Z1557 32) 63),(R Z2378 u126 126),Z3764⟩,⟨(R u18 Z974 18),Z1892,Z2682,Z3918⟩,⟨(R (R Z1177 u95 95) u119 119),Z2056,Z2995,Z4130⟩⟩,⟨⟨Z385,(R u32 Z1407 32),Z2261,Z3574⟩,⟨Z716,(R u34 Z1719 34),(R Z2458 u64 64),Z3809⟩,⟨Z1025,(R u98 Z1938 98),Z2753,Z3952⟩,⟨Z1214,(R u73 Z2103 73),(R Z3121 u123 123),Z1214⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1455,Z2307,Z3619⟩,⟨(R u32 Z796 32),Z1780,Z2525,Z3849⟩,⟨Z1076,Z1985,Z2875,(R (R Z3979 u15 15) u79 79)⟩,⟨Z1265,(R u98 Z2160 98),Z3318,Z1265⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1329 82),(R Z2218 u111 111),Z3456⟩,⟨Z584,(R u62 Z1509 62),(R u62 Z2345 62),Z3724⟩,⟨(R Z940 u17 17),(R u98 Z1841 98),Z2653,Z3883⟩,⟨Z1130,Z2040,(R Z2962 u123 123),Z4110⟩⟩,⟨⟨Z307,(R Z1391 u123 123),Z2241,Z3524⟩,⟨(R (R Z640 u9 9) u15 15),(R u63 Z1568 63),(R u63 Z2385 63),Z3786⟩,⟨(R u82 Z997 82),(R (R Z1904 u69 69) u97 97),(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨Z1182,Z2067,Z3071,Z4137⟩⟩,⟨⟨Z401,Z1423,Z2267,Z3579⟩,⟨Z720,(R u98 Z1736 98),Z2472,Z3826⟩,⟨Z1038,(R u98 Z1948 98),(R u62 Z2762 62),Z3959⟩,⟨Z1227,Z2117,(R u62 Z3197 62),Z1227⟩⟩,⟨⟨(R u73 Z488 73),(R Z1471 u61 61),(R (R Z2323 u111 111) u125 125),Z3639⟩,⟨Z816,(R (R Z1796 u67 67) u97 97),Z2594,Z3860⟩,⟨(R u18 Z1087 18),(R Z2006 u111 111),(R (R Z2884 u55 55) u64 64),Z4034⟩,⟨(R u73 Z1273 73),Z2170,Z3324,(R u73 Z1273 73)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1341,Z2223,Z3475⟩,⟨Z607,(R u62 (R u32 Z1516 32) 62),Z2356,Z3739⟩,⟨Z952,Z1866,Z2664,Z3895⟩,⟨(R Z1151 u55 55),Z2044,Z2968,Z4119⟩⟩,⟨⟨(R Z322 u15 15),(R u32 Z1395 32),Z2252,Z3542⟩,⟨(R u73 Z663 73),(R u32 Z1618 32),(R u63 Z2396 63),Z3792⟩,⟨(R u82 Z1007 82),(R u34 Z1911 34),Z2736,Z3936⟩,⟨(R u32 Z1190 32),(R (R Z2089 u9 9) u33 33),(R (R Z3092 u59 59) u64 64),Z4155⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1430,Z2275,Z3595⟩,⟨Z777,Z1752,(R u128 Z2478 128),Z3831⟩,⟨(R Z1048 u17 17),Z1958,Z2782,(R (R Z3969 u15 15) u79 79)⟩,⟨Z1239,(R u34 Z2131 34),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1239⟩⟩,⟨⟨Z497,Z1490,(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),(R (R Z2620 u55 55) u59 59),Z3866⟩,⟨(R u82 Z1103 82),Z2011,Z2921,Z4046⟩,⟨Z1288,Z2175,Z3331,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1364 u59 59),Z2229,Z3493⟩,⟨Z615,(R (R Z1548 u96 96) u126 126),Z2364,Z3759⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1877 u33 33),(R Z2673 u50 50),Z3909⟩,⟨Z1156,Z2051,(R u62 Z2977 62),Z4124⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u32 Z1401 32),Z2256,Z3559⟩,⟨Z695,(R (R u32 Z1629 32) u64 64),Z2448,Z3803⟩,⟨(R u82 Z1011 82),(R u34 Z1922 34),(R Z2749 u119 119),Z3945⟩,⟨(R u32 Z1202 32),Z2096,(R u128 Z3109 128),Z4160⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1446 u96 96),(R Z2297 u61 61),Z3615⟩,⟨Z792,Z1766,Z2499,Z3837⟩,⟨Z1064,(R Z1979 u55 55),(R (R Z2804 u114 114) u126 126),(R (R Z3975 u15 15) u79 79)⟩,⟨(R (R Z1259 u9 9) u17 17),(R u98 Z2148 98),(R u128 (R u127 Z3296 127) 128),(R (R Z1259 u9 9) u17 17)⟩⟩,⟨⟨Z522,(R Z1498 u125 125),(R u62 Z2332 62),Z3688⟩,⟨(R u82 Z910 82),(R u98 Z1826 98),Z2636,Z3875⟩,⟨(R u82 Z1113 82),Z2017,(R (R Z2934 u59 59) u61 61),Z4056⟩,⟨(R u18 Z1302 18),Z2185,Z3339,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R u82 Z1323 82),Z2198,Z3445⟩,⟨Z548,(R u32 Z1503 32),Z2342,Z3718⟩,⟨Z934,(R u98 Z1838 98),(R (R Z2646 u119 119) u123 123),Z3880⟩,⟨(R u82 Z1121 82),Z2028,(R (R Z2959 u123 123) u125 125),Z4063⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1388 u95 95),Z2236,Z3505⟩,⟨Z628,(R u63 (R u32 Z1560 32) 63),(R Z2379 u126 126),Z3773⟩,⟨(R u18 Z981 18),(R (R Z1900 u69 69) u97 97),(R Z2697 u114 114),(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2057,Z3001,Z4131⟩⟩,⟨⟨Z386,(R u32 Z1411 32),Z2262,Z3575⟩,⟨Z717,(R u34 Z1723 34),(R Z2459 u64 64),Z3813⟩,⟨Z1027,(R u98 Z1942 98),(R u62 Z2755 62),Z3956⟩,⟨Z1215,(R u73 Z2106 73),(R u62 Z3194 62),Z1215⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1464,Z2309,Z3620⟩,⟨(R u32 Z797 32),Z1789,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3854⟩,⟨(R u18 Z1077 18),Z1988,(R (R Z2880 u55 55) u64 64),Z4017⟩,⟨(R u73 Z1267 73),(R u98 Z2161 98),Z3319,(R u73 Z1267 73)⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1332 82),(R (R Z2219 u111 111) u123 123),Z3469⟩,⟨Z599,(R u62 Z1510 62),(R u62 Z2348 62),Z3733⟩,⟨(R Z941 u17 17),Z1852,Z2654,Z3884⟩,⟨Z1132,Z2041,(R (R Z2964 u123 123) u125 125),Z4111⟩⟩,⟨⟨Z310,(R (R Z1392 u95 95) u123 123),Z2242,Z3525⟩,⟨(R u73 Z650 73),(R u63 Z1571 63),(R u63 Z2388 63),Z3787⟩,⟨(R u82 Z998 82),Z1905,(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R u32 Z1184 32),Z2070,Z3086,Z4139⟩⟩,⟨⟨Z403,Z1424,Z2268,Z3589⟩,⟨Z721,(R u98 Z1739 98),(R u128 Z2473 128),Z3828⟩,⟨Z1039,(R u98 Z1949 98),(R u62 Z2767 62),(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z1230 u96 96),(R u34 Z2122 34),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z1230 u96 96)⟩⟩,⟨⟨(R u73 Z489 73),(R Z1473 u61 61),(R Z2324 u111 111),Z3641⟩,⟨Z818,Z1799,(R (R Z2615 u55 55) u59 59),Z3861⟩,⟨(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),(R u128 Z2900 128),Z4041⟩,⟨Z1274,Z2171,Z3325,Z1274⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1343,Z2224,Z3488⟩,⟨Z612,(R u62 Z1520 62),Z2357,Z3745⟩,⟨Z961,Z1867,Z2665,(R (R Z3897 u15 15) u79 79)⟩,⟨(R Z1153 u55 55),Z2045,Z2969,Z4120⟩⟩,⟨⟨Z336,Z1398,Z2253,Z3543⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1620 32),(R u63 Z2399 63),Z3794⟩,⟨(R u82 Z1008 82),(R u34 Z1916 34),Z2745,Z3937⟩,⟨(R u32 Z1191 32),Z2091,(R (R Z3093 u59 59) u64 64),Z4156⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1436,Z2276,Z3596⟩,⟨Z788,Z1756,(R u128 Z2480 128),Z3832⟩,⟨Z1051,Z1959,Z2783,(R (R Z3970 u15 15) u79 79)⟩,⟨Z1242,(R u34 Z2132 34),(R u63 Z3246 63),Z1242⟩⟩,⟨⟨Z498,(R (R Z1495 u95 95) u125 125),Z2329,Z3680⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1810 34),Z2623,Z3868⟩,⟨(R u82 Z1107 82),Z2013,Z2922,Z4048⟩,⟨(R u18 Z1290 18),Z2177,Z3333,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z1366 u59 59),Z2230,Z3495⟩,⟨Z616,(R (R Z1549 u96 96) u126 126),Z2368,Z3760⟩,⟨Z970,Z1880,Z2679,Z3913⟩,⟨Z1158,Z2052,(R u62 Z2978 62),Z4127⟩⟩,⟨⟨Z353,Z1403,Z2257,Z3560⟩,⟨Z706,(R (R u32 Z1630 32) u64 64),Z2450,Z3805⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨Z1205,(R u73 Z2097 73),(R u128 Z3110 128),Z4162⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1447,(R Z2299 u61 61),Z3616⟩,⟨(R u32 Z793 32),(R Z1769 u33 33),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3840⟩,⟨(R (R Z1070 u69 69) u81 81),(R Z1982 u55 55),(R (R Z2805 u114 114) u126 126),(R (R Z3976 u15 15) u79 79)⟩,⟨(R (R Z1260 u9 9) u17 17),(R u98 Z2151 98),(R u128 (R u127 Z3298 127) 128),(R (R Z1260 u9 9) u17 17)⟩⟩,⟨⟨Z532,(R (R Z1499 u95 95) u125 125),(R u62 Z2335 62),Z3697⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1827 98),(R (R Z2641 u119 119) u123 123),Z3876⟩,⟨(R u82 Z1114 82),Z2019,(R (R Z2935 u59 59) u61 61),Z4059⟩,⟨(R u18 Z1303 18),(R Z2191 u59 59),Z3341,(R u18 Z1303 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
