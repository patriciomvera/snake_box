import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 12885917760) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1368103) (lf 15638012041) (lf 1693419988130267224)) (node (lf 936836693155217544) (lf 130853696299178) (lf 16309199059) (lf 3309875)) (node (lf 119307280507017) (lf 101717107957911) (lf 9150593986187708924056) (lf 3383707)) (node (lf 18144022470681) (lf 1441187618913452064) (lf 131407277777095) (lf 133051511095326))) (node (node (node (lf 10134560903) (lf 15369617486) (lf 10134560903) (lf 10134560903)) (lf 3288670247) (lf 14832771277) (lf 876603)) (node (lf 12013756563) (lf 106114751783057) (lf 16443449557) (lf 3178821)) (node (lf 102815008792731) (lf 94300641436780481642561560) (lf 15101305037) (lf 15369109520)) (node (lf 35736342700049) (lf 1663171) (lf 136904835915977) (lf 16107044899))) (node (node (node (lf 900812294115631238) (lf 136354475212896) (lf 900812294115631238) (lf 900812294115631238)) (lf 1400875) (lf 62128917192783) (lf 3449251)) (node (lf 87421443301523) (lf 133602945179827) (lf 999917878962077846) (lf 3490135)) (node (lf 33537051025429) (lf 136901614182553) (lf 14966972575) (lf 123155503644696)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 16040911023) (lf 105565330604086))) (node (node (node (lf 112710479126669) (lf 136355548954736) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 132506252353741) (lf 3522847)) (node (lf 6715326495144419672198) (lf 7852204085) (lf 136904298930391) (lf 3482023)) (node (lf 8117414157133615939724) (lf 1548349) (lf 1035953273856082082) (lf 15369207836)) (node (lf 811043) (lf 5973286983) (lf 7852679219) (lf 12483076154)))) (node (node (node (node (lf 1597575) (lf 15033983072) (lf 1597575) (lf 1597575)) (lf 100617059377319) (lf 113813212455051) (lf 136905641238745)) (node (lf 1812111379) (lf 35737416622097) (lf 16309182611) (lf 3473719)) (node (lf 6789122479188201341064) (lf 101167352135830) (lf 14967005339) (lf 9663963152)) (node (lf 18144022437905) (lf 106115557171361) (lf 1071984270166999238) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 13825441870) (lf 13355901063) (lf 13355901063)) (lf 7046897705) (lf 14832738445) (lf 8389369917)) (node (lf 86321931657363) (lf 132504104607917) (lf 9003002018649834406036) (lf 3342661)) (node (lf 102814874558603) (lf 106115288719529) (lf 123709890928797) (lf 133050571571216)) (node (lf 88521357631641) (lf 11953940565911115726914) (lf 136904835670185) (lf 1015843))) (node (node (node (lf 10403029131) (lf 16107044965) (lf 10403029131) (lf 10403029131)) (lf 102816082665643) (lf 62128917192777) (lf 3244303)) (node (lf 100615985504407) (lf 133603213631667) (lf 48934106603545) (lf 3440993)) (node (lf 86322065875085) (lf 9150449853405299277976) (lf 1585320401323032608) (lf 133051108442136)) (node (lf 106113677861009) (lf 113812943986823) (lf 1657386792527921232) (lf 123157516910646))) (node (node (lf 3154370577) (lf 15906250925) (lf 123709085524113) (lf 3309861)) (node (lf 7896026205551489900678) (lf 16443154611) (lf 136903762043033) (lf 3309941)) (node (lf 2080595991) (lf 95509714816837451367415836) (lf 893029) (lf 10940039198)) (node (lf 1859747) (lf 5436416009) (lf 134156727894194) (lf 131953878499386)))) (node (node (node (node (lf 1335443) (lf 1597546) (lf 1335443) (lf 1335443)) (lf 127005875314855) (lf 1679437) (lf 136905573990584)) (node (lf 5570256915) (lf 62126769446953) (lf 7852466261) (lf 3277117)) (node (lf 7969822190145161560200) (lf 35737953558581) (lf 122060556288154) (lf 102264245534736)) (node (lf 53328528793617) (lf 106115490054320) (lf 1071983720075411622) (lf 1597603))) (node (node (node (lf 92918464454791) (lf 131955757547606) (lf 92918464454791) (lf 92918464454791)) (lf 15637749927) (lf 8781650092566125297862) (lf 3187075)) (node (lf 954862087250813074) (lf 132503030800529) (lf 1540279456911376406) (lf 3440975)) (node (lf 10671579283) (lf 136901614297257) (lf 15101321431) (lf 86871619387416)) (node (lf 88521357598865) (lf 1679561) (lf 68727060930667) (lf 13087653934))) (node (node (node (lf 13624369291) (lf 1876092) (lf 13624369291) (lf 13624369291)) (lf 783720904639398026) (lf 132505178595533) (lf 3244315)) (node (lf 118209782161559) (lf 8929043885775664726162) (lf 66526426882121) (lf 3539297)) (node (lf 103914654638221) (lf 103916399648923) (lf 123709890961569) (lf 10940022812)) (node (lf 7084274890716363292816) (lf 118211393151111) (lf 132506789224625) (lf 136351656640566))) (node (node (lf 5301985311) (lf 3288719399) (lf 8265082710607389065360) (lf 3326247)) (node (lf 84628054252200188107210772) (lf 12685058197) (lf 136904298930377) (lf 3424633)) (node (lf 122606352326807) (lf 103916399665309) (lf 1941733) (lf 13087522846)) (node (lf 1482915) (lf 14564270279) (lf 68727597867123) (lf 113262583201856)))) (node (node (node (node (lf 73735) (lf 1015875) (lf 73735) (lf 73735)) (lf 127005875298439) (lf 14027432139) (lf 1024115)) (node (lf 14161191059) (lf 132503030849709) (lf 14832804051) (lf 3473729)) (node (lf 32437673631771) (lf 66524816023607) (lf 53332555767837) (lf 113259361976336)) (node (lf 53328528777241) (lf 581699) (lf 108807456308923179341512744) (lf 1876131))) (node (node (node (lf 92919001391241) (lf 126458870415456) (lf 92919001391241) (lf 92919001391241)) (lf 12416524425) (lf 1071978771065200838) (lf 3285391)) (node (lf 30238650343447) (lf 8855301943827363070096) (lf 118211661586583) (lf 3342675)) (node (lf 12550627475) (lf 136901614280857) (lf 1827023) (lf 105563317338136)) (node (lf 123705863954577) (lf 1026937276964864194) (lf 16175194343) (lf 11677810734))) (node (node (node (lf 95117487743115) (lf 16107044970) (lf 95117487743115) (lf 95117487743115)) (lf 4094009387) (lf 114912858284177) (lf 3408159)) (node (lf 100615985488007) (lf 3557187605) (lf 123709622509781) (lf 3211625)) (node (lf 121508719730837) (lf 103366643826858) (lf 1013431976714698912) (lf 13087506460)) (node (lf 8265006124671490523280) (lf 7896134315035445444742) (lf 1085498367919390896) (lf 13087752250))) (node (node (lf 97316510998665) (lf 131403519221927) (lf 12470512450370236071954) (lf 3457327)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 8265118743802991411352) (lf 3539321)) (node (lf 122056529404058) (lf 851282596235411612) (lf 1612345848116297766) (lf 15369224222)) (node (lf 1482925) (lf 15638077641) (lf 1117027414004498612) (lf 126456722931776))))) (node (node (node (node (node (lf 1138823) (lf 13826023502) (lf 1138823) (lf 1138823)) (lf 30239724216359) (lf 8560262142083443769480) (lf 1693419988130267192)) (node (lf 936845489248239752) (lf 130853696299174) (lf 16309215443) (lf 3326259)) (node (lf 119309428007063) (lf 101717107859607) (lf 14967087315) (lf 83572547584016)) (node (lf 18144022470673) (lf 1441187618913386528) (lf 131407143526599) (lf 10604216350))) (node (node (node (lf 11208302727) (lf 13825294414) (lf 11208302727) (lf 11208302727)) (lf 3825541159) (lf 15906513101) (lf 8389566557)) (node (lf 14161240211) (lf 132504104607919) (lf 14564368533) (lf 3195205)) (node (lf 10671595675) (lf 106115288719541) (lf 15101304989) (lf 126453501706256)) (node (lf 53328528744465) (lf 1728707) (lf 136904835915945) (lf 16107462768))) (node (node (node (lf 900812294652502150) (lf 15033401440) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827026571307) (lf 53331750412305) (lf 3482023)) (node (lf 100615582834835) (lf 102816485367955) (lf 999917328870719638) (lf 3539287)) (node (lf 51129237069845) (lf 7084382990303170461848) (lf 1843297) (lf 15369175064)) (node (lf 106113677893777) (lf 98531217821732469624815622) (lf 16040714415) (lf 13087719478))) (node (node (node (lf 112711552966797) (lf 16107143280) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 123709085556881) (lf 3178789)) (node (lf 7895918115861830975622) (lf 7852171285) (lf 123709622509721) (lf 3506545)) (node (lf 8117414155484147122316) (lf 35738221977629) (lf 1089996469384528034) (lf 10469851164)) (node (lf 1368227) (lf 7047028807) (lf 134706483716275) (lf 15369453626)))) (node (node (node (node (lf 1204363) (lf 1876163) (lf 1204363) (lf 1204363)) (lf 96218610196615) (lf 13758980235) (lf 136905641107641)) (node (lf 3422724115) (lf 62126769446959) (lf 8929188018558074372242) (lf 3506487)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 14161633435) (lf 10939924496)) (node (lf 35736342749209) (lf 106115557105825) (lf 1071984270166999206) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 11879653543) (lf 1695823) (lf 1958111)) (node (lf 99516339626131) (lf 132503030833297) (lf 1761367) (lf 3162439)) (node (lf 10537361547) (lf 106115288719513) (lf 123709890863261) (lf 136349106503696)) (node (lf 88521357631633) (lf 1646787) (lf 9150666052579048063144) (lf 1335420))) (node (node (node (lf 11476770955) (lf 16242221170) (lf 11476770955) (lf 11476770955)) (lf 96218878664843) (lf 53331750363153) (lf 3424537)) (node (lf 118208171548823) (lf 133602945163411) (lf 53332287348809) (lf 3473761)) (node (lf 103914386186389) (lf 1531963) (lf 1585320401054597152) (lf 136349643374616)) (node (lf 123705863905425) (lf 127008023060679) (lf 1657386792527921200) (lf 15369420854))) (node (node (lf 5301854225) (lf 12684992653) (lf 132505178546321) (lf 3326245)) (node (lf 7896026205551422750854) (lf 12685090997) (lf 136904298930389) (lf 3342709)) (node (lf 1288047087694594070) (lf 106115557187765) (lf 958565) (lf 100066161770526)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 134156727763122) (lf 136351925076026)))) (node (node (node (node (lf 1597587) (lf 16107724912) (lf 1597587) (lf 1597587)) (lf 100617059360903) (lf 6241787981) (lf 1121530463204868280)) (node (lf 5570453523) (lf 62126769446929) (lf 7852499029) (lf 3350935)) (node (lf 1269787) (lf 31339772813337) (lf 120960373571738) (lf 105562780467216)) (node (lf 53330676293663) (lf 106115490054304) (lf 1908841) (lf 13825761358))) (node (node (node (lf 110510650499207) (lf 136353804124246) (lf 110510650499207) (lf 110510650499207)) (lf 12416589993) (lf 999913480378728646) (lf 3195139)) (node (lf 954862087519248530) (lf 132504104607889) (lf 1540278906820018198) (lf 3457359)) (node (lf 102815008776331) (lf 136901614297241) (lf 15101321423) (lf 10939990040)) (node (lf 106113677910169) (lf 1745097) (lf 62129722712109) (lf 117659421818926))) (node (node (node (lf 13624500363) (lf 15435907174) (lf 13624500363) (lf 13624500363)) (lf 837764100167843978) (lf 114912858316945) (lf 3326235)) (node (lf 100615985488019) (lf 8929061900174174208146) (lf 48934106505241) (lf 3309923)) (node (lf 121508719763613) (lf 103916399583387) (lf 123709622460577) (lf 100066027552796)) (node (lf 8264866511433774596240) (lf 127007486173319) (lf 1085498367919587536) (lf 12214829110))) (node (node (lf 9961593105863934033926) (lf 1360113478899417126) (lf 8855378520966094717072) (lf 3162411)) (node (lf 84628054252200188107210760) (lf 16443220149) (lf 123709622395033) (lf 3449251)) (node (lf 87971601793174) (lf 103916399599773) (lf 2007269) (lf 113260301500446)) (node (lf 1417385) (lf 15638012103) (lf 112434676543674628493180980) (lf 117660629778496)))) (node (node (node (node (lf 4764803079) (lf 1597564) (lf 4764803079) (lf 4764803079)) (lf 8486285992611741450374) (lf 14832738507) (lf 1024107)) (node (lf 10403111059) (lf 106114751783081) (lf 16443416787) (lf 3506497)) (node (lf 10404224881745549475850) (lf 31339772715033) (lf 53332555702301) (lf 117657408552976)) (node (lf 35736342732817) (lf 680003) (lf 108807751456828358694338600) (lf 15436374118))) (node (node (node (lf 110511187435657) (lf 15033253984) (lf 110511187435657) (lf 110511187435657)) (lf 15637881001) (lf 1071978770998051014) (lf 3293443)) (node (lf 47830836387863) (lf 1466419) (lf 999917878962176198) (lf 3359063)) (node (lf 12550627467) (lf 106115288604825) (lf 1826975) (lf 13087473688)) (node (lf 123708011454623) (lf 1630279) (lf 16175194319) (lf 131953073193006))) (node (node (node (lf 95118293049483) (lf 16241279082) (lf 95118293049483) (lf 95118293049483)) (lf 4094042157) (lf 132506252353743) (lf 3440927)) (node (lf 118208171532423) (lf 7852171315) (lf 136903762043093) (lf 3285391)) (node (lf 6936696433977169445004) (lf 103366643826842) (lf 1013431976446263456) (lf 113260167282716)) (node (lf 319523) (lf 8486430125394151096454) (lf 1085498367650955440) (lf 113262180548666))) (node (node (lf 114910844559501) (lf 131403384971431) (lf 14430150867) (lf 3506479)) (node (lf 101715631349911) (lf 1396146674501730326) (lf 9150593986187843240088) (lf 3187075)) (node (lf 122056529404054) (lf 864795044384964764) (lf 131407277777123) (lf 126454441230366)) (node (lf 1876141) (lf 14027399305) (lf 1103514964915290292) (lf 12885770304))))) (node (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1663051) (lf 1693419988130136120)) (node (lf 936845490254913672) (lf 130853629149350) (lf 14430134419) (lf 3359031)) (node (lf 101715094446217) (lf 100617327796375) (lf 14832787659) (lf 85771570872336)) (node (lf 35736342749213) (lf 1441187618644951072) (lf 131407143526567) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 131955220676686) (lf 13355786375) (lf 13355786375)) (lf 2751782921) (lf 14027432077) (lf 8389566525)) (node (lf 29139004497941) (lf 132503030849681) (lf 16443482325) (lf 3260741)) (node (lf 102814874558611) (lf 101717107974297) (lf 14832803997) (lf 9664544784)) (node (lf 53330676293657) (lf 1859779) (lf 136905372803273) (lf 16241680498))) (node (node (node (lf 221195) (lf 868453) (lf 221195) (lf 221195)) (lf 58827026554891) (lf 62128917192781) (lf 3514795)) (node (lf 118207768879251) (lf 133603213615283) (lf 1777753) (lf 3318163)) (node (lf 85837127663781805736280084) (lf 9150449853405433594024) (lf 53332555800657) (lf 10201415704)) (node (lf 123705863938193) (lf 118211393167559) (lf 1080995317645164718) (lf 113261912113206))) (node (node (node (lf 918828891648401546) (lf 16241361010) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 132505178579089) (lf 3195173)) (node (lf 7896026205551489900690) (lf 12416622771) (lf 136903762043081) (lf 3539313)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 827491) (lf 131951865233436)) (node (lf 1400995) (lf 4899528713) (lf 134706483585203) (lf 126456320278586)))) (node (node (node (node (lf 1335435) (lf 15436636262) (lf 1335435) (lf 1335435)) (lf 127005338443943) (lf 13893197963) (lf 136905574121688)) (node (lf 5570224147) (lf 62125695688721) (lf 6241820755) (lf 3522871)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 122060556353738) (lf 95667175669776)) (node (lf 53328528793625) (lf 106115288670369) (lf 1044962122311188646) (lf 12885426211))) (node (node (node (lf 891803995751907463) (lf 15369683030) (lf 891803995751907463) (lf 891803995751907463)) (lf 12416524455) (lf 1504246261309063238) (lf 1949918)) (node (lf 99516339658901) (lf 106114751733905) (lf 1540279456911474758) (lf 3211591)) (node (lf 12550643867) (lf 136902151184567) (lf 1008927826794610844) (lf 9664692240)) (node (lf 106113677910173) (lf 1679555) (lf 8855486620552901755048) (lf 100067235512366))) (node (node (node (lf 13624254603) (lf 16644874360) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 62128917192721) (lf 3490073)) (node (lf 100615582834823) (lf 133603213598867) (lf 66526963769431) (lf 3490145)) (node (lf 121506572230797) (lf 4094124059) (lf 123710025179297) (lf 10201563160)) (node (lf 123708011454617) (lf 118210990497927) (lf 1657386792527724592) (lf 126456051843126))) (node (node (lf 5301985297) (lf 15906349229) (lf 132506252353681) (lf 3211559)) (node (lf 1253401) (lf 12416622741) (lf 123709622493337) (lf 3252619)) (node (lf 88521357615255) (lf 106115557187757) (lf 1876195) (lf 102265185058846)) (node (lf 1384611) (lf 7047028745) (lf 133605831098546) (lf 12483264570)))) (node (node (node (node (lf 873787397950750854) (lf 16241942642) (lf 873787397950750854) (lf 873787397950750854)) (lf 127005875364007) (lf 7315529805) (lf 136904768684216)) (node (lf 10134659219) (lf 106114751783085) (lf 7852433429) (lf 3375425)) (node (lf 17044376608787) (lf 35737953558569) (lf 122059885199514) (lf 9664225296)) (node (lf 18143888220177) (lf 106115489988768) (lf 66528037642343) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 14362312790) (lf 92919001325703) (lf 92919001325703)) (lf 11879653513) (lf 1071971074416656582) (lf 3227907)) (node (lf 1237015) (lf 8855301943827497320616) (lf 119311441748119) (lf 3539279)) (node (lf 10671579275) (lf 106115288703129) (lf 15101321375) (lf 100065759117336)) (node (lf 123705863954585) (lf 1876169) (lf 132507057627309) (lf 123156980039726))) (node (node (node (lf 909820593553113227) (lf 136354877866086) (lf 909820593553113227) (lf 909820593553113227)) (lf 837765199679471754) (lf 123709085573321) (lf 3391773)) (node (lf 118208171532435) (lf 1482805) (lf 66526426882073) (lf 3342691)) (node (lf 103914386137229) (lf 102816351084699) (lf 1013431976714764496) (lf 102265050841116)) (node (lf 8265006124671624773784) (lf 127008023044231) (lf 1085498367919587504) (lf 105565599039546))) (node (node (lf 1187857) (lf 97318524510375) (lf 8855446076609772716176) (lf 3359023)) (node (lf 84122774184073) (lf 1499191) (lf 136904298930329) (lf 3473785)) (node (lf 999887088878043286) (lf 106115557138589) (lf 1892455) (lf 117658348077086)) (node (lf 1482921) (lf 13490512009) (lf 136905641320661) (lf 123158187999296)))) (node (node (node (node (lf 319495) (lf 117661569302606) (lf 319495) (lf 319495)) (lf 8486322021408760414342) (lf 15906480331) (lf 1024059)) (node (lf 12013723795) (lf 97318524493969) (lf 14295916693) (lf 3522881)) (node (lf 87421711769747) (lf 66524279136281) (lf 68725987057693) (lf 123154966773776)) (node (lf 53328528777233) (lf 811075) (lf 136905372803303) (lf 868387))) (node (node (node (lf 110512261177481) (lf 131956428636256) (lf 110512261177481) (lf 110512261177481)) (lf 15637749897) (lf 1712209) (lf 3326211)) (node (lf 47832447000599) (lf 92487031319405306755432466) (lf 8191327264458147414166) (lf 3424599)) (node (lf 6862900449933387776138) (lf 136902151184553) (lf 14967038159) (lf 113259898847256)) (node (lf 88521223381137) (lf 47834058006599) (lf 16175194287) (lf 11677958190))) (node (node (node (lf 112710479093899) (lf 16643981418) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 123709085573265) (lf 3473695)) (node (lf 118209782210711) (lf 4094107701) (lf 119311441764505) (lf 3441009)) (node (lf 8117288054694580748428) (lf 103366643761306) (lf 1013430876934635680) (lf 117658213859356)) (node (lf 352291) (lf 8486466154191170060422) (lf 1085497268139327664) (lf 117660227125306))) (node (node (lf 114910844690577) (lf 96768768688294) (lf 133605092925651) (lf 3522863)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 9150562459341049888920) (lf 3219847)) (node (lf 122056462254230) (lf 1581121) (lf 128108608643271) (lf 10604068894)) (node (lf 1876149) (lf 15638143177) (lf 1117027413064843444) (lf 131954281152576))))) (node (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 13893214411) (lf 1693419987324829752)) (node (lf 7674638256168252833928) (lf 1450033) (lf 133605092909203) (lf 3424567)) (node (lf 119309428007061) (lf 101167352135846) (lf 14832787611) (lf 86871082516496)) (node (lf 53328528793629) (lf 106115557171377) (lf 131407143297191) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 136353267253326) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 15906611405) (lf 8389501021)) (node (lf 46731190542357) (lf 106114751766673) (lf 14832803989) (lf 3293509)) (node (lf 10537361555) (lf 136901614297269) (lf 14832738461) (lf 131951059927056)) (node (lf 53330676293649) (lf 696393) (lf 136905372803241) (lf 16644333688))) (node (node (node (lf 352267) (lf 1876074) (lf 352267) (lf 352267)) (lf 90068884532266470469812234) (lf 53331750395921) (lf 3547567)) (node (lf 87421443301511) (lf 102816619585683) (lf 53332287348821) (lf 3375457)) (node (lf 121506840682651) (lf 9150418326558640242840) (lf 1585320401323098144) (lf 131951596797976)) (node (lf 123708011454621) (lf 127007486189767) (lf 1974385) (lf 117659958689846))) (node (node (node (lf 918828892453707914) (lf 16644014200) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 132506252353737) (lf 3260709)) (node (lf 7896026202252887867526) (lf 12685058227) (lf 119311441666201) (lf 3277173)) (node (lf 1302559) (lf 68723839311901) (lf 860261) (lf 10469998620)) (node (lf 1466531) (lf 7047094345) (lf 134156727894226) (lf 12483117114)))) (node (node (node (node (lf 1597579) (lf 868419) (lf 1597579) (lf 1597579)) (lf 100616656707719) (lf 927853687049044106) (lf 136905574121656)) (node (lf 3422773267) (lf 62126769446957) (lf 6241853525) (lf 3326265)) (node (lf 7969822190145161576584) (lf 1515577) (lf 122060556353690) (lf 100065222246416)) (node (lf 35736342749201) (lf 869298094524989600) (lf 1071984270166769830) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 14362165334) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 131405532717255) (lf 3162371)) (node (lf 117108525703317) (lf 132504104607913) (lf 1540279456911474710) (lf 3359055)) (node (lf 102815008776339) (lf 101717107875993) (lf 1843423) (lf 85772107743256)) (node (lf 123705863954589) (lf 1745091) (lf 9150634525732254580904) (lf 105564793733166))) (node (node (node (lf 11476885643) (lf 1015909) (lf 11476885643) (lf 11476885643)) (lf 102816082649227) (lf 123709085573325) (lf 3522841)) (node (lf 118207768879239) (lf 6863008549520194945170) (lf 53332287348761) (lf 3514795)) (node (lf 121508719730843) (lf 103916399648939) (lf 123709890961617) (lf 86871887822876)) (node (lf 123708011454609) (lf 127008023109831) (lf 1657386792259289136) (lf 12214681654))) (node (node (lf 3154370567) (lf 1433647) (lf 8855446076609906966728) (lf 3309863)) (node (lf 84628054144109948558278664) (lf 16443187381) (lf 136903762026649) (lf 3375481)) (node (lf 122606352326811) (lf 106115557187741) (lf 1908965) (lf 105563719991326)) (node (lf 1417379) (lf 14027399367) (lf 2007157) (lf 13087801408)))) (node (node (node (node (lf 1105927) (lf 16644595832) (lf 1105927) (lf 1105927)) (lf 127005338427527) (lf 7315628109) (lf 1121530463204868280)) (node (lf 10403094675) (lf 97318524526737) (lf 14564368595) (lf 3440961)) (node (lf 17044376608779) (lf 35737953558553) (lf 1810525) (lf 13087408144)) (node (lf 35736342732825) (lf 106115221553312) (lf 66528037642313) (lf 15033720928))) (node (node (node (lf 110511187370119) (lf 15369764960) (lf 110511187370119) (lf 110511187370119)) (lf 15637815465) (lf 1071978771065200842) (lf 3260675)) (node (lf 17044108140563) (lf 8855234388183685070992) (lf 119311441649815) (lf 3277139)) (node (lf 12550660251) (lf 136902151184565) (lf 1827031) (lf 102264782405656)) (node (lf 106113677910161) (lf 1745101) (lf 130307430383788) (lf 15369355310))) (node (node (node (lf 86321394720907) (lf 15436054630) (lf 86321394720907) (lf 86321394720907)) (lf 1417261) (lf 132505178595529) (lf 3359007)) (node (lf 118209782145171) (lf 3825639475) (lf 66526963769369) (lf 3424615)) (node (lf 121506572181645) (lf 846779546229620890) (lf 1013431976714764448) (lf 105563585773596)) (node (lf 8265006124671624773776) (lf 8486466157489772093634) (lf 8892402629997261095088) (lf 12482797626))) (node (node (lf 5436219409) (lf 131403519221931) (lf 1728595) (lf 3440943)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 136903761928345) (lf 3506553)) (node (lf 999887088878043286) (lf 106115557073053) (lf 57731273252903) (lf 123155906297886)) (node (lf 1876137) (lf 14564335817) (lf 136905641320629) (lf 15369502784)))) (node (node (node (node (lf 581639) (lf 123159127523406) (lf 581639) (lf 581639)) (lf 1384489) (lf 13758980237) (lf 942187)) (node (lf 14161207443) (lf 132503030849705) (lf 14832836821) (lf 3547567)) (node (lf 87421711769739) (lf 66524816023577) (lf 15101305045) (lf 9664503824)) (node (lf 53330676293661) (lf 1630403) (lf 132506789404841) (lf 1335402))) (node (node (node (lf 110512261243017) (lf 133055940280416) (lf 110512261243017) (lf 110512261243017)) (lf 8560118009301034123400) (lf 53331750412361) (lf 3350935)) (node (lf 47832447049751) (lf 102816619602099) (lf 999917878962176150) (lf 3473751)) (node (lf 1286173) (lf 136902151184537) (lf 14967038111) (lf 117657945423896)) (node (lf 106113677893785) (lf 56630687948871) (lf 16040911055) (lf 102266795671606))) (node (node (node (lf 95118293082253) (lf 1015914) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 132505178595473) (lf 3490079)) (node (lf 118209782145159) (lf 3825639445) (lf 123709622509769) (lf 3457393)) (node (lf 8117414157133615939732) (lf 102816283967642) (lf 106994141370980030466244642) (lf 123155772080156)) (node (lf 417827) (lf 5436416071) (lf 1990771) (lf 123157785346106))) (node (node (lf 792721505079361672) (lf 1071953480082866342) (lf 118211795902611) (lf 3277107)) (node (lf 101715094462601) (lf 101717107957927) (lf 9150593986187843141784) (lf 3416479)) (node (lf 1318945) (lf 1441187618913452080) (lf 128108608643239) (lf 131951999451166)) (node (lf 1026919682631073954) (lf 14564270217) (lf 2039929) (lf 136352327729216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ed2434c4830975 0x1eba3dac71d051a 0x1c4a146c28d0526 0xa36146870d0516) (w 0xee2386c4410859 0x1c0432b486b87ee 0x5ac436c6950caf 0x20e42ca884090df)) (q (w 0x21ce380869490e3 0x218441e84d70e8d 0x1a76323869c8e8f 0x191434d4875870a) (w 0xd6a43bc65f070a 0x1bcc37848798226 0xee243ec69710f7 0x1c0433a487f89ce))) (q (q (w 0x1bc437986c89103 0x152a441c54b0de3 0x195c36348858326 0x222638086ee910f) (w 0x19a2445c7010d8d 0xea40f586a70d8a 0x19d64398674911b 0x21aa444c8890d09)) (q (w 0x224621c888f8832 0x114e22984590771 0x198237bc6450ded 0x81413946618c8e) (w 0x225621e84389127 0x5ea44bc28b0709 0x224421d4899818e 0x64c0c7871c9123)))) (q (q (q (w 0x79c16680149137 0x227e17785fc913b 0x21e2450c2990501 0xb94167487986c2) (w 0x14d40dd817a9147 0x229e0e68556914b 0x155c2ac8497111d 0x22a629785110a1e)) (q (w 0x22ae400836f0fd9 0x442456c33503fd 0x13cc2ad48af89ea 0x22ce065817a9163) (w 0x22d640387950029 0x1a6c45bc6cf0d99 0x1aca45dc5491173 0x13d430b46b38dc2))) (q (q (w 0x15bc2b9884d067e 0x1b86233855a8c2f 0x1a1a45ec4f70221 0x221c2a446418c82) (w 0x1eac40d80148d0f 0x1fbc3c78014917f 0x1e5c40480148f1f 0x1f643c580148f2f)) (q (w 0x148422a83b88f17 0x22b619d88ac8fb3 0x19e243fc4dd10fd 0x6cc0bc46798c86) (w 0x1fc42e187ae9183 0x231622783b89187 0x231e00780130279 0x14323ccc7990029))))) (q (q (q (q (w 0x1a12464c3a10746 0x1bdc30248cb8e02 0x233643e86048def 0xbec467c8cb0d29) (w 0x234e322868a91a3 0x196c35ec6f30d79 0x1aea46bc4b111ab 0x236e37788d98e02)) (q (w 0xbf246ec6410cb5 0x5246fc65f11a6 0x4223c3c7c30f0e 0x19f2470c32b0192) (w 0x1bdc36046478c8e 0x1bde12582808cfb 0x1f42471c2950729 0x23963e487c7099a))) (q (q (w 0x197a473c8d90d8d 0x8c40ff46458c8a 0x1aee43986ba8cbf 0x1f243fa83191081) (w 0x23a6099817890e7 0xdb442887ab1159 0x1ef414a81fe915b 0x19fa475c8510f56)) (q (w 0x18e633382bd0c72 0x23ae475829b0f79 0x1e56416879503fd 0x7fa350c6a10751) (w 0x19aa3d5c8510f56 0x5da31fc1eb0c7e 0x23b6097866b8182 0xd62477c5310c59)))) (q (q (q (w 0x23c61b6839104ba 0x18542b985f70cbd 0x17a232fc1e30c22 0x23d62b688f38ae6) (w 0x23de1ad804f06b1 0x5f247cc8b90705 0x79c18648fb826e 0x4cc0be48fd83c6)) (q (w 0xe7c1d184c291ff 0x240e2a0817c9203 0x5ea482c5c30c59 0xa8c1c8490781ba) (w 0x242e29f81789213 0x5da486c5330c59 0x854141490f8262 0x1abe38086ae9223))) (q (q (w 0x1c0642b859d10c5 0x7fa457c33f115d 0x184430a82f3046e 0xaa41ca491384ca) (w 0x78c0f38306922b 0x17fc27a86171226 0xcac0e68393072e 0x129c0ac80b28c2f)) (q (w 0xe7c1ee491385e2 0x25604a891287bb 0x245e088810f0aae 0xbc404b814b0165) (w 0x238448b81770946 0x7341c985350192 0x103428640978656 0x128e10a828485e3)))))) (q (q (q (q (q (w 0x23863b1836710bd 0x1e163c287b10029 0x1ec648088fd0029 0x1e4e40187930029) (w 0x23f62b685730bcd 0x12fa48bc24f0501 0x86a26ec4dd08fe 0xafc1ac421b83c6)) (q (w 0x15cc307491986d6 0xb1c184491b8ade 0xff42ed491d8186 0x190c36f491f87ee) (w 0xecc1db84749243 0x7cc0fc83469247 0x32c0d48176924b 0x24a623d84bc924f))) (q (q (w 0x24ae0f981f90689 0x24b61cf83a30979 0x16da497c23b0805 0xbac1ad49318ae2) (w 0x4dc0bc493385ca 0x24de1248280926b 0x433186fb0c5d 0x90c122893983d6)) (q (w 0x24ee1ff8040848b 0x24f642e83190ff5 0x18be318862f0001 0x181a318c0290871) (w 0x94a444c2fb1112 0x1264296493f84ba 0x250e1b083809283 0x251618b83190e95)))) (q (q (q (w 0xd7a4a3c1370a1d 0x101c21d494980a6 0x253622b83b89297 0xe124a7c31d0c09) (w 0x190c34c49518632 0x27c0be46438dbe 0x1fbc18c88168dbf 0x255646782f892a7)) (q (w 0x1a438e49578702 0x4e428749598eee 0x97c132828092b7 0x257e115828092bb) (w 0x1fa4b0c49b0915 0x4dc1af4963855a 0xe841d1851492cb 0x25a62f7860492cf))) (q (q (w 0x1f624b5c1bb02ed 0x250c1ad47d98a3e 0x1eec14487269287 0x25b6137828b0f77) (w 0x1ffa3ddc28d0f75 0xf14260496f863a 0x25ce241851492e3 0x1b5a4bac5b10b99)) (q (w 0xf3c21d46d78de6 0x14841dc49778b7e 0x9c01584c292f3 0x25f624f83b892f7) (w 0x5f24bfc4070771 0x7e415c49818262 0x176411b85ae8573 0x137c1dc49838ba6))))) (q (q (q (q (w 0x170c142498589b2 0x26262dd862c930f 0xee24c5c3d10985 0x7cc1a4498d89e2) (w 0x264628f8978931f 0xd7a4c9c4d50c09 0x8cc1a149958576 0x26660288436932f)) (q (w 0x23124cdc2370c29 0x170c21d48c588aa 0x267e116821a933b 0x1ccc00a49a18612) (w 0xbac1ca47338e76 0xb9c1c949a3872e 0x15824d2c8a3059e 0xbcc2fe49a78b82))) (q (q (w 0x16c1bb815a9353 0x12fc24c855680b7 0x7b60f680149357 0xe541c98233068d) (w 0x119e23383b8868f 0x5e24d6c3f90771 0xb2418649af826a 0x156c21085569363)) (q (w 0xec41db84fd1367 0x1564447855689fb 0x26de164835e936b 0xe4a4dcc36d06b9) (w 0x155a4ddc39704ca 0x5e24dec55907ee 0xbcc1bd49bf8372 0x15862b685609383)))) (q (q (q (w 0x270e0fb803d0771 0x151a4e2c3f107b1 0x11342a548f991f2 0x1b8e36786e2938f) (w 0x179a4e4c483097d 0x120428789cb894a 0x14d40da88ec939b 0x27462678546939f)) (q (w 0x8ee306823b0c21 0x274e26183f1097d 0x233e17c88cf0709 0x27563d680690e1d) (w 0xb6c2f0863903d5 0x5ac46a84ae8bc3 0x145420d850e8c73 0x2841a8813c93af))) (q (q (w 0x276e05d816a93b3 0x15624eec2c90bd9 0x163a4efc1cf08c6 0x103a4f0c3f907de) (w 0x278e287850d00a2 0xe024f2c3670701 0x71423948cd919a 0xedc1d985550aae)) (q (w 0x16de21385b693cf 0x176a4f4c13706b5 0x239c2a549eb8b3a 0xe4a4f6c4b111cf) (w 0x18ac4da49ef837e 0x13cc27683b8936b 0x2636275898c93e3 0x16da230c46108cd))))))) (q (q (q (q (q (q (w 0x119e2ed85d304d2 0x27ce17482f306b1 0x181a4fac8870a95 0x220e2ca84d71106) (w 0x276c05d84cf11ad 0x1c0c0c1872e93ef 0x14f41e784c293f3 0x257e4af828493f7)) (q (w 0x6c40bd49fd8b86 0x1b3637186cc93ff 0x1b02371c2c90bd1 0x280617c88d391a6) (w 0xaec17c4a038962 0x237646e82f8940b 0x27d40b54a0782d6 0x235e46b816a93eb))) (q (q (w 0xdbc4f74a09817e 0x1aa635483a89417 0x1a12506c02f0211 0x116c21b46859116) (w 0x2f40d289ec9117 0x1b0636786c0941f 0x5e2508c1cb0ab5 0x5e2509c17d01fa)) (q (w 0x1a7c3464a1582fe 0x12ec01484be8d1b 0x28660e68392942f 0x156250dc0310105) (w 0xf6c25d4a1d82fe 0xcc430a4a1f942e 0x288e22085cc9443 0x86a512c4e10aa9)))) (q (q (q (w 0xc1c1848a27804e 0xc240fa8a269453 0x2fc0b54a27860e 0x1a9c36286e89457) (w 0x12ba516c3a90be6 0xc1a364c6c90d7a 0x27c1844a2f8652 0x162c11686149463)) (q (w 0xb042f44a338b46 0xac1ec4a358bee 0xd6a1ecc5890b16 0x16743064a3785e6) (w 0x28ee01780809473 0x185451ec2310b59 0x1a9e35383a8947f 0x179c2f682e90bf9))) (q (q (w 0x290e37886009483 0x1452522c49f0a19 0x6344f64a478276 0x2fc17c4a498176) (w 0x12a605784a89497 0x484526c36f06b5 0x2946297862c949f 0x174a529c3cf0975)) (q (w 0xc5c1c24a558b3a 0xc24013830694af 0x15860f4856094b3 0x17ea169c1e705a5) (w 0x7a42b145fb8ae6 0xf5e1cf83d68ac7 0x94a168c1e705a1 0x794128425383ca))))) (q (q (q (q (w 0x122e1d1848a84a3 0xf6a10ec1e30439 0x15cc2fc43db873e 0xb3e0f382ce8bf3) (w 0x17f244fc573113d 0x79412a45fd8ae6 0x103e1d0840e84ab 0x16aa447c3a1111d)) (q (w 0x15bc2d645ab8ade 0x16be2b785ae8b5b 0x25ca451c1e71145 0xdf43dd49738a6e) (w 0x25861d189608f77 0x267249fc1e5127d 0x7a44d34a5b8a82 0x27161cf89c4934f))) (q (q (w 0x28924d4c4a51351 0x159c2cc4a258a62 0x17ce2b585f28b33 0x91a1e1c3990785) (w 0x159c2cd424783ba 0xaf60ef82bc8b37 0x81a23cc39b08f1 0xe641e0420783b6)) (q (w 0x7860f0855e8783 0xbc226ec0c509b9 0x73445742f18a72 0x22be29e898a8abf) (w 0x26fa52ec54102f5 0x14fc0be49bf8a6a 0x26960f389a494bf 0x279a4dac3a11369)))) (q (q (q (w 0x15ac2f049e78a52 0x9160ee82448ad7 0x22f0c4cf141d 0x18f4000463b8c76) (w 0x18ce31980008c7b 0x231ac6350001 0x198c0f540018c6e 0x198e33281ea8c6f)) (q (w 0x7aa332c66703d5 0x1a8c1d441eb8cd2 0xea635283a88ccf 0x192a32ac6ff0ca9) (w 0x1b3c326464b8de6 0x193e34f864e8c9b 0x19ca334c6fb0d55 0x1bf431946738df6))) (q (q (w 0x198e37e86628c67 0x18d2333c6fd0ccd 0x1b6c00046358dda 0x199636d86648003) (w 0x18ea1d4c6db0751 0x1b14353463b8d8a 0x194e34986528d3f 0x1a0a338c6930ce1)) (q (w 0x1a4c34746838d26 0x18f6349863c8d1f 0x520f1c1e30029 0x7a400a41f183e2) (w 0x7960f2801483d3 0x520f3c1e70029 0x1da400a41ef83de 0x1a8e3cd80148d27)))))) (q (q (q (q (q (w 0x52352c7a50029 0x1d4400a46a78f46 0x1b163d380148d57 0x52367c79f0029) (w 0x1c0ff40158e16 0x3600681fe800f 0x7fa008c01103fd 0xe740f041ff8f22)) (q (w 0x202c3cc41e18aca 0x15861d28560873b 0x269a2b1c56d0ac5 0x15cc4d445658ada) (w 0x7a61d281e88db7 0x1a4a0ffc80b03fd 0x203435146938ee2 0x1a9640a86a48d47))) (q (q (w 0x1aaa353c8130d4d 0x205c36246ab8eb2 0x1b3e40886ce8d8b 0x15aa00ac7170029) (w 0x6344fb456b83be 0x7cc2d785da8ddb 0x86a2d7c93104d2 0x1c0f340238046)) (q (w 0x13c12846f3801a 0xd6c12f82508df7 0x173237fc35f0dfb 0x10e2385c3830c86) (w 0x18ec34047518b76 0x1ee430d87bc8d03 0x181446d84ae8ed3 0x1e6620384368f23)))) (q (q (q (w 0x272a3cdc68d05f1 0x126c2f6479f8932 0x16fc31647a38bd2 0x1e9e2dc862c8f4b) (w 0x174c2ed82691261 0x202e2fa8a388f73 0xe52409c11f02f1 0x324452481586ee)) (q (w 0x118c0e28558914b 0x36c0bd48db8a56 0xe1443e8606934f 0x44003878490fb) (w 0x34c18449a9801a 0x8ac18349cb8596 0xb2437e89b693ef 0x120c20c850c8dfb))) (q (q (w 0x283e290852f144a 0x130a530c0bb0c71 0x13ac4054a6387aa 0x299e34e838094cb) (w 0x1e42534c0b50965 0xc3c1c84791817a 0x29b605e84ae94d7 0x16623c8c31d0f21)) (q (w 0x22ca2ccc6630db2 0x99415b4a6f836a 0x155a15bc3970726 0x190c2e74a718a5e) (w 0x1edc4d44643870a 0xf0e00f83c28f6f 0x26a629f80cb097d 0x10b2459c53f1165))))) (q (q (q (q (w 0x14fc49343c38786 0x181c17085f2924f 0x23423c42e18c02 0x18b2046c4ad0962) (w 0xdd40064a738a6e 0x29de159839694eb 0x107c0404a798386 0x298e06f8a6294f7)) (q (w 0x29f61c088b90a8d 0x103a53fc0bf12ad 0x1b242a34a8180a6 0x17f444f8a268d93) (w 0x2a0e17985fc944f 0x2812343c68702d5 0x11842ac4a058d1a 0x43c04a8110950b))) (q (q (w 0xb2418340958726 0x2a2629d862c950f 0xee2534c47714d1 0xe42545c5270a4a) (w 0x6ac0bc4a8d865a 0x2a4629d8178951f 0x16941dc4a938246 0x139426d83b8952b)) (q (w 0x16241f883d8952f 0x13dc27783b887b3 0x2a6e19f83969533 0x21ae24f842110d5) (w 0x184254ec1590221 0xcfc30a4a9f8bf6 0x2a8e093850e9543 0x202552c2c70619)))) (q (q (q (w 0x12242f64aa782fe 0x16d415585dc9553 0x2ab62e2862c9557 0xee2557c8b90a95) (w 0xb241ad4ab18842 0x17dc16285ea9567 0x2ade09b835c956b 0x28a255cc36d0721)) (q (w 0x126c1dc4abb8592 0x169c2ce821a957b 0x29b62678a6c957f 0x184a560c3f90c19) (w 0x16fc21c4ac3861e 0x1bc63788546958b 0xa3e14782910c7d 0x179a563c32d0725))) (q (q (w 0x106c4be4ac98906 0x121c06b84be9597 0x2b3e2fa85e6959b 0x10742e94ad188fa) (w 0x2536228894c95a7 0xee422b85a50f71 0x10742d74ad58b76 0x16be17382ce883b)) (q (w 0x260a569cad30f71 0x6b41ca441d883a 0x2b5e166835e9307 0x1ee621c83f30f71) (w 0x22523a8c45f0ea1 0x2256258854b0776 0x2b12551c4891545 0x27c5294ac587a6)))))))) (q (q (q (q (q (q (q (w 0x2b661e7853d0982 0x1852521ca430a95 0x1e9256dc5a30682 0x14e43164add8a72) (w 0x2b8629e862c95bf 0x11344e386cd0b9d 0x2b96069817695c7 0x17ea573c33d0c29)) (q (w 0x2bae3078ae98942 0x192576c10702c9 0x27c0f14aef883e 0x36c0be4af1804e) (w 0x2bd608e878695e7 0x2bde1b3851d11f1 0x1eb257cc31f0fa1 0x47c57a47ad80da))) (q (q (w 0x135c18f8a7c95eb 0x2bee30d87ce94fb 0x2bf629585290771 0xd7a57fc1370a29) (w 0x1e1a580c35d05ce 0x2c0e3e58011001a 0x2c0a582c12d06b9 0x125c2f34b03800e)) (q (w 0x1ac3e24b078942 0x4c4060817c9613 0x25e624f89789617 0x24fe141893f0509) (w 0x14d409081af02f1 0x2c3e1628358961b 0x13ee27d83b309fd 0x156227fc7cb1605)))) (q (q (q (w 0xcec1cb4b0388ba 0xe4a589c2ad1623 0x2c5e1ba8b15866a 0xd6a40ac2a71029) (w 0xdd427f4b19859a 0x165443e4b1b86ee 0x2274554487d8516 0x17a2554c7c30f0e)) (q (w 0xe5a58ec2c50bee 0x9ac0324b1f836e 0x13fa590c15d02be 0xee2591c3350676) (w 0xb2441f4b25878e 0x2c9e30e86190fbe 0x1302594c19d0e9d 0x2222595c4bb15e2))) (q (q (w 0x16242c885930402 0x260606a8980965b 0x994597c2e706f5 0x234646883849663) (w 0x2ac2599c09d03cd 0x2ac628a85110932 0x17b42f382e9059d 0x243e06a890e966b)) (q (w 0x130c25f83f107b5 0x2cde24185ec87b7 0x120c2f382e90bd9 0x24e612c89389673) (w 0x120c59c82cf0bd9 0x2cee2de8280859f 0x2cf60f281e30509 0x296e1cf83a114b5))))) (q (q (q (q (w 0x5da468c31711a1 0x3543994b3f81aa 0xf3c2c84b418e7e 0x10dc1f78ab09687) (w 0xf2c1dc4b458876 0xbf41208994968f 0x246c426499584e6 0x18de33986369693)) (q (w 0x295a339c28b11a1 0x19d41394a578516 0x1a5446582f68ceb 0x2d2e036871c85ef) (w 0xe241a14b4d836e 0x2d3e308823b05d6 0x39a36fc1310dbd 0x2cca5a8c0030016))) (q (q (w 0x2d4e185830701b2 0x122c4e085610bd1 0x12640d481b30b7e 0x291c5a88b450a22) (w 0x97c128800b081a 0x2d5609b817d06be 0x1ee25abc2051071 0x231222bc5bb08ae)) (q (w 0x2d662ad87b98a52 0x1c1a5adc3f107b9 0x1c625aec06d00e2 0x2d7e5ae877300d2) (w 0x1f225b0c0710eed 0x2fc2574b5796ae 0x1dbc0c8871296c7 0x4643ad4b658fea)))) (q (q (q (w 0x210a5b3c7db0ee6 0x151a5b4c7df0c3a 0x2d7c3b44b6b8a3a 0x1fc4038876e96db) (w 0x3400386a496df 0xa5400346a59096 0xa543794b718536 0x97c1294b738536)) (q (w 0x34003878a96eb 0x4c43354b778fc6 0x9f42e0821c8263 0x78c13f421d8502) (w 0x7fc006800703ca 0x2dde0088b768cd7 0x19aa5bcc13306b9 0x34349466b8022))) (q (q (w 0x1de40088779000e 0x34008878e96f7 0x22825bec7f7000e 0x33418648a18b7a) (w 0x1e8c44f4b7f8426 0x108c4984b818bd2 0x1812211c5d50bb6 0x4cc3c746f18de2)) (q (w 0x25741ae4b83825e 0x1fe41df87f2970b 0x2e1e1dd85908ff3 0x2e125c4c0370215) (w 0x8b41414b858492 0x8b413e4b8b8466 0x11344124b8d8466 0x4bc3cb4b8f8886)))))) (q (q (q (q (q (w 0x17a25c8c7df0266 0x17041ed4b938aca 0x2e5608e8b3e87b7 0x14ac2ac842502c9) (w 0x14fc0978b3e972f 0x14544eb840e967f 0x2bce29f8af29733 0x259c579898103c9)) (q (w 0x2606127853f026e 0x1a5cdc2130619 0x241a5cec337067a 0x37452f49078a7e) (w 0x2e7e036870e94bf 0x2bca5d0c53f134d 0x16e42b04af3826e 0x2e961df87c49747))) (q (q (w 0x19a47dc53b11f5 0x2e9e03f8085084a 0xa0a5d4c36b0725 0xa6c0ff4bab8416) (w 0x57c2148064975b 0xcf41cb4baf82b6 0x12fc50b80e09763 0x2ed610b82829767)) (q (w 0xee2105c20b04f9 0xa0a5dbc46308d2 0x186c3be4bb9804e 0x18441fe8a3c9777) (w 0xecc51f4bbd8c1e 0x28fe5de85fb0942 0x26425dfc4410a91 0x172a5e0c7790ee2)))) (q (q (q (w 0x16e42ea4bc38b2a 0x18843be4bc58b3a 0x11ac1dc476d8eda 0x21d6143887488d7) (w 0x162a5e3c12d0a1d 0x13543c8458b8b46 0x10cc31584348f23 0x10d62dd85da8867)) (q (w 0xc1a5e4c32d1571 0x16fc2d64bcb865a 0xa541404bcd8b76 0x2f461968614979f) (w 0x2f4e26684d50e81 0x2f4c3a584cf1081 0x20ac26b873e8e97 0x2f5629f817a97a7))) (q (q (w 0xfe42d685d11675 0x1d2c5e988328ba3 0x2f4e17483069677 0x287a251c5c10945) (w 0x1d125ebc4bb07e6 0x17b25ecc83b099e 0x2741694bdb8ac2 0x102169c30b060e)) (q (w 0xdd45bd404187f6 0x27c43704bdd86ee 0x8c41414bdf8762 0xec422b4be1846e) (w 0x2f8e2d3842288af 0x2e7400680110d9d 0x2f9619e8337108e 0x2f9e25d83f30c29))))) (q (q (q (q (w 0x27b25f4c2c306b5 0x8343354beb877e 0x2cca5f6c56d0ac2 0x2fbe1ad835d049e) (w 0x143a5f8c5c10c59 0xdbc1c94bf38a2e 0x69c3bb4bf5867e 0x19a44dc89b0e0e)) (q (w 0xab427f4bf7809a 0x148c4544bf9854e 0x2ff64ea876a97f7 0x13662ac84d91189) (w 0x1c3a5ffc9850ab5 0x11042a54b099612 0x25e626f89789803 0x300e06080c70f0d))) (q (q (w 0x30161d883b709f1 0x15922b1c3a50ac5 0xe8c5784565874a 0x2bbe0268aee95e3) (w 0x28f22dbc5710b6d 0x14dc4344a3d8ade 0x29562dc8a5490d3 0x2c8a4bbc53d12ed)) (q (w 0x226c5b24b238656 0x2c5e0df8b169137 0x2b2a589c1c91625 0x6fc5fa4acb8742) (w 0x2fd60648c0296cb 0x29ba529c53d14a5 0x11945554a6f8a7e 0x2c2e29d8b0a9557)))) (q (q (q (w 0x243a547c541151d 0x44379490f8a7e 0x1b7e29d86de8de7 0x4c2601c0c713fd) (w 0x16fc5a141318a76 0x2e6e06f8b9a9687 0x2f9a1edc62b07b5 0x23244f14be789ca)) (q (w 0x278e47e8a409193 0x2ac2520c4cf1491 0x246c5de4a4992ce 0x2bde0cf8af69563) (w 0x2d125dec1f317c5 0x14e45aa4b458a72 0x39400280e896ab 0x3a60ff86f281cb))) (q (q (w 0x1e621edc5c307b5 0x69453e46f38a72 0x29f61b585fc8f33 0x2f8e42181870ecd) (w 0x17a23f1c7e316ed 0x4f25bbc7a30bfa 0x9f2603c003000a 0x4745d74b7596ea)) (q (w 0x2ae00583750156 0x2ebe33583230721 0x1ede19483230f6d 0x17562b785710ba9) (w 0x302641483bf10ad 0x1d5a605c11d15c9 0x14d44b54c0d8332 0x1ddc0e7870692d7))))))) (q (q (q (q (q (q (w 0x25764ae8394981f 0x304642b859510cd 0x2a4a609c0c902ed 0x16142f44c15835a) (w 0x3066179860e982f 0x217260dc5c30c61 0x2cf260ec8530b2a 0x2dc460fc00d0022)) (q (w 0x308614a829b03fe 0x1c00680110d89 0x308e12488a08d8b 0x382612c52f17e1) (w 0x10040214c278136 0x30a629785108803 0x30ae1b6836b0cd5 0xd6a616c2a91791))) (q (q (w 0x1bec1ad4c2f8136 0xdac0fc89190df7 0x30ce1648b809863 0x30d65bb82110ac1) (w 0x2a1a61bc5330ab1 0x7a261ccabb0456 0x15b4003800d0022 0x30f612083589877)) (q (w 0x78a61fc2bf01d1 0x7fc0068c418022 0x2ae614a8ab89887 0xdac48c82750721) (w 0x1a463328690988b 0xcf4623c29b0721 0x312e5f885609893 0x1452626c5c31219)))) (q (q (q (w 0x120c50b4c4f8a72 0x45c08a863c98a3 0x3156096851098a7 0xc2262bc2c906b1) (w 0x31661648a87004e 0x9c1078c3f0611 0x317617785e898b7 0x130c48083f112f9)) (q (w 0xfdc30a4c5f897e 0x13d40714c6187f2 0xafc2fd4c6389c2 0x82414145fb8592) (w 0x319e10a830698cb 0x2f425ddcbbb0f05 0x31a62d38aeb95d6 0x1852635c3bf0ee5))) (q (q (w 0x252574c60f15d2 0x7341cb8557046a 0xcec0e6839698db 0x135405e888898df) (w 0x16fc4864889863a 0x28de51b86e2921b 0x31c6027805312e5 0x2d02639c5050865)) (q (w 0x1cca5a0c4ab01b6 0x1c3a1800d0022 0x18ac5da4c758e86 0x3400386ce98ef) (w 0x79263cc8470022 0x2dda63dc011000e 0x31f619683291876 0x4400680070f25))))) (q (q (q (q (w 0x18844114c7f9042 0x188463c47db8fb6 0x16f43b447e38fc6 0x2fc05c873e9903) (w 0x4400387969907 0x1240324c85801a 0x1f1a032c16502be 0x1f1e64187350176)) (q (w 0x320e0c4818d0e39 0x3212643c00d0029 0x443524837906e 0x1c94034877c8d4b) (w 0x1f441028854990b 0x1ca4034878090ab 0x10d622f84348e53 0x120c4eb8c5f0a1d))) (q (q (w 0xff443447818a6e 0xfdc43443f387e6 0x10345eb4c8987de 0x17ac2be809d03ce) (w 0x12943cf8c5110d2 0x25cc1f983b91596 0x143c4eb89670f02 0xbea1f9c4830a6e)) (q (w 0x11c49c4bd7817e 0x2d2c40f493984e6 0x322e14583829697 0xe02646c0c702f9) (w 0x2b9a647c3170316 0x14e440f4c918b46 0x186441f4c9380e2 0x1a0c3754c959086)))) (q (q (q (w 0x15cc2b7860c8d07 0x25b414687fc8dd7 0x25b611982b4851b 0x1d74295880713e1) (w 0xe5264bc4e3105a 0xbfc13f4c998542 0xebc4f1427f86b2 0x315a17fc3a50746)) (q (w 0x17aa126c36d049a 0x255452b4c9b8592 0x27425f4955862e 0x32762b2825094af) (w 0x22c264fc2a70729 0x7e44c74ca1836a 0x328e1408768931f 0x329629a81bb02f1))) (q (q (w 0x329e38d80690ee9 0x47c45a47b38f66 0x11c1234ca982f2 0x27341dc404784e6) (w 0x32ae09288b4848f 0x24842e686270a91 0x173634d88b70d32 0x10da313c48912b5)) (q (w 0x17b24a4c9991292 0x10da4adc2cb1462 0x16743074999881a 0x32b627a86109463) (w 0x20722c5c20d0b15 0x11742ad4caf80d6 0x14a45db4cb18a66 0x27c4659c55b0aae)))))) (q (q (q (q (q (w 0x1c6c3ae8cb591b6 0x64c0c781851056 0x1cfc403882d02fe 0x4740b94cb78316) (w 0x2994230411d8182 0x32e61bb879494cb 0xe5c1bb833b0f29 0x32ee0df8b17072a)) (q (w 0xa0a65ec5bd0c59 0x113c3794cbf841a 0xa6c14a87949983 0x9f265dccbb162e) (w 0xdd465c4cc38402 0x17dc19b86109973 0x113e22789f0998b 0x1f763ee8621105d))) (q (q (w 0x155a663c26702b5 0x170465f4cc993e2 0x2fb65f682829997 0x5e2666c52f0a1d) (w 0x13ac2ab4ccf8a82 0x22646544cd1950a 0x5fc5494cd3823a 0x334e0d48cd299ab)) (q (w 0x155c2ac84ed176d 0x286619a8a1899af 0x1dd266cc1b31621 0x32be29a8533195e) (w 0xee266dc0711039 0x109e2ec891f084e 0x1b82159c2b30869 0x26342ad4435931a)))) (q (q (q (w 0x14a429588c50dc3 0x156c295898c923f 0x14ec0be4cdd8ab2 0x338637385f299bf) (w 0x1dd2671c1c90109 0x73c5814ce58f8e 0x109e24f84269607 0x2a52673c33f1959)) (q (w 0x16d62ec85db0b6a 0x16d4232c46508d5 0x16d630d882e88d7 0x180c30384910be5) (w 0xb9c17583068923 0x2a564f885548c07 0xb4a605cc0b1951 0x26342ab4ce98412))) (q (q (w 0x335e0e58cd699d7 0x33b642e861b10cd 0x1fc2340c6810579 0x2bec3e94cef80d6) (w 0x33c631188cc95f7 0x1e0a679c61b0ff5 0x1a43b44cf580d2 0x24de14b893699ef)) (q (w 0xd6c1af825f06f5 0x33ee679880099f3 0x194631a86510235 0x1c44144cfd811e) (w 0xd7a680c53919ff 0x11dc64d4d038276 0x340668087689a0b 0x217a683c13b03c5))))) (q (q (q (q (w 0x186c41d4d098c3e 0x194c35c4d0b9086 0x46e04884790236 0xe661cc839b0965) (w 0x80413882830ed1 0x23c340439b850e 0x14e441141df83be 0x2fc46e8a2a8ca7)) (q (w 0x1ae60228cfc8d03 0x20a21b4c69106d1 0x1c4411469180d6 0x1da267ec76911bb) (w 0x2e143b44d0d80e2 0x344629d874e9a1f 0x1daa689c5a90c29 0x9945e24d158a76))) (q (q (w 0x10fc4f64bc584da 0x22fa1dec3bd0996 0x1a4396443f8276 0x3466348872c9a2f) (w 0x2e3c38c84410e4d 0x113426688608e4f 0x163a430c5490a8e 0x12942fd4b8f8b46)) (q (w 0xc5c05e89569a37 0x347e05e89549a3b 0x2be64a28af90e69 0x25164a2896f0e71) (w 0x12ac3e380bd0e61 0x3486038878292df 0x31ea632c29d18c9 0x1c4a63dc1ff001a)))) (q (q (q (w 0x1a02691c76f00d2 0xac40744d25861e 0x1a439242b18556 0x34a616d81de9a4f) (w 0x1a9237dc6fb06b1 0xc6438746a59096 0xa2c511484b8e56 0x34ae0f183069447)) (q (w 0x218a696c007001a 0x225a3b2c76506ce 0x1aa245ccbbf1172 0x1f7a697c51b0a32) (w 0x21b44f247df8c3a 0x15ae049856a9a63 0x1852699c06b0e39 0x8445434d358b3a))) (q (q (w 0xe941cf85889a6f 0x34e62fb87aa8b13 0x33c269dc0610101 0x186c41146298c52) (w 0x34f629c8cf19052 0x32aa69fcc3f1451 0x225c3b24cab8252 0x4e43c94d418702)) (q (w 0x343469e4d438276 0x1c0088c869a7b 0xeb42968512990f 0xeb61d183af0742) (w 0x34aa1d7c0e91a59 0x4943cb4d2b83ce 0x15c0404d2d8252 0x17ee2fd86109a8b))))))))) (q (q (q (q (q (q (q (q (w 0x34f669e853b1775 0x351e0cf81a70e09 0xce46a4c5f70c21 0x353630d88589a97) (w 0xb141ad4d4f90c6 0x208c2d888249aa3 0x3556036872c9aa7 0xc644134d579052)) (q (w 0x2bc0884d598f8a 0x1c00886aa9ab7 0x8bc0114d5d801a 0x357e15d82fc8047) (w 0x2e1a6b0c5f70c1d 0x178c3074b878402 0x35960c387569ac7 0x31ea6b3c1290f1d))) (q (q (w 0x1c43be4d6984ba 0x342630c8d089ad7 0x342442d861b10c9 0xd7c1b68c7a90b7) (w 0x188442e486586b6 0x64438247eb8fd6 0x7241ca4d6d830e 0x35c617985e89adf)) (q (w 0x18743f34d7385ce 0x188430d87ec9aeb 0x2f8e5f187828fdb 0x1efe3df86210f9d) (w 0x2c522dac5b51069 0x186c63c4d7786d6 0x7fc00883ae9af3 0x35ee0e48a76875f)))) (q (q (q (w 0x2ca66b68b290e0d 0x1cb46bec06b0f05 0x1d7a6c0c8291aff 0x33d43964d838306) (w 0x36161b68c9e99eb 0x361e0c9818d0e71 0x36260c981a50e61 0x31d26c5c1211265)) (q (w 0x6440c68703054e 0x6340c3872e9b1b 0x1cc40cc874e9b1f 0x135c4134d8f9b1e) (w 0x68c38d4d918e7a 0x1c846434d938e7e 0x365e1378d3c9b2b 0x36663a684cf1069))) (q (q (w 0x1a921d6c8c70759 0x70c5d846a58c32 0x70c1cb48c7855a 0x2baa6cec2ad1b37) (w 0x7d41158237150e 0x186c46e4d9f8652 0x364422087469b43 0x1d1e2a185470a92)) (q (w 0x36460c881a30e61 0x3644383818d0e05 0x354e6a988289b23 0x38a6d1c12106b9) (w 0x28a418383090432 0x369e5a480e89b4b 0x26ea6bac7ed1ae9 0x1fb442f4da98386))))) (q (q (q (q (w 0x29e45af47ed9aea 0x4253cc39106f2 0x23c46d28585146a 0x246c1648a871576) (w 0x1bf251ac62d065a 0x38c6bac00b0136 0x36961648c590612 0x1fa642c86210fd1)) (q (w 0x18b455d8ba31865 0x368467f4dab8f4e 0x7a421e8ac49b43 0xd6c089813913ea) (w 0x158461d836d049a 0x6346d08c3116ee 0x28d416480bb099e 0x365c07684ab0fda))) (q (q (w 0x214a6d6c85b04de 0x36923f2c7e50c42 0xca425580ed04de 0x36b642d87ed1b5a) (w 0x287c1dc86091555 0x2aae2b98be715a2 0x17f436d83b71191 0xddc1d681d31556)) (q (w 0x3a415489bb0722 0x1f7456484830ae6 0x15842a18a290582 0x221c3a342a98f4e) (w 0x1434089851702d6 0x2aae2c285ec910f 0x15ec6b14daf9796 0x2f442c088689ac7)))) (q (q (q (w 0xc2c2c384c28b03 0xc1425b858c8b0f 0x358c56485810c12 0xc1a182c4831b5e) (w 0x221c28a45819556 0x70c24f852c8b1b 0x91a24fc54316be 0x127c43483cb0b06)) (q (w 0x163420580511192 0xb040748b331376 0x2d418282ff0b02 0x120c53188fd0b0e) (w 0x9bc31685c519b6 0x2c1c4f142479b2e 0xedc25288c8893f 0xaa41234583913e))) (q (q (w 0x365c076818d1b5a 0x2914280424784de 0x12fc3d883cb00a2 0xc0453187810986) (w 0x179c2f585610596 0x1f7424188fd0b06 0x365c2a18247065a 0x29e2123cdad01da)) (q (w 0xca40f981f5055e 0xc066d68cda8553 0x1c45af8d9d16cd 0x1d1c368866102d6) (w 0x2ccc028850f0a2e 0x2d4182858d05fe 0x171453185870b02 0x120c194826f0c5a)))))) (q (q (q (q (q (w 0x91c15483011b2e 0x20a028c18d01da 0x21ac0248043054e 0xeb409e8c0703a6) (w 0x120c4b9850d028e 0x4f61d0897e8093 0x2b445e68bd10092 0x3a44dd82cb17ce)) (q (w 0x2ce424188fd166e 0x10bc28640498c5a 0x120c583879f10d2 0x278c1968048848f) (w 0x18b43d28561048e 0x74a024c5430906 0xde41c98391055a 0x2b1a0e9c1f303ea))) (q (q (w 0x25cc2868147029e 0x2f9c0e9813d0906 0x1e942b0824713c6 0xca424188fd0c5a) (w 0x150c02887dd0092 0x1266d680ed1b2e 0x1461bb838d198d 0x4f619180e918f9)) (q (w 0x28ba0a3c1c31029 0x31f20a7c1f5186a 0xc1451441d38646 0x18b4164832d146a) (w 0x20c459d8c00848f 0x195c06f86c7103a 0x44c04d816b03d2 0x30ec1b6824d06b6)))) (q (q (q (w 0x2d41238dab16ee 0xaa61648c310a86 0x30cc180c5850ac1 0xb2418489b1065a) (w 0x2ddc3d28560860b 0x18b418282470552 0x3692123c2c91862 0x8442b089dd0906)) (q (w 0xb241238329145e 0x3b46cb826f0092 0x22fa024cdad031a 0x1eaa123c78b0c3a) (w 0xddc53a42a98d4a 0x246c6168d3e871b 0xafc61843ad865a 0xecc1fe8a9e8797))) (q (q (w 0x28a415f8aeb0b5a 0x12442d442f865a 0xca40fa8c688093 0x13061e784c08b07) (w 0x340ff80071881 0x163613785c48b0f 0x12fc26183f10a01 0x28a41158390897f)) (q (w 0xe844484501860e 0x1d1e1e785bf12ee 0x7cc157859f0845 0x167e2c183ac855f) (w 0x1d32024c0491775 0x271230ec7370c3a 0x321a25bc029096e 0x6446b68721162e))))) (q (q (q (q (w 0x1cde6bd87248e43 0xb4e48d8a3f05a5 0x1d123d8c06b0e55 0x12440ac74d0c36) (w 0x16040068af08093 0x2d2431688f10796 0x2a1c10882c90612 0x124195885b0b03)) (q (w 0x20c61378d970fda 0xe5c07e8bd1029d 0x2aec61c83090462 0x20c413782c9150e) (w 0x221e3f680490656 0x18444b08d1b0a1d 0xc2c1a880fd01a2 0x28fc1c883971796))) (q (q (w 0x247421781f51b3e 0x365c137891b0b3e 0x1b12217c7ed0656 0x2c4c1c9836b06da) (w 0x2134034872b0392 0xcac3f68887085e 0x2dda217c8310092 0x2a1c31683cb0b0a)) (q (w 0xcac42d859f8592 0x9bc21785ff0092 0x2aea362cd970fda 0x17fc13782c9029e) (w 0x12419586c5085e 0x3572024c85b0fda 0x6fc1c7432b8ec2 0x1245dd442f86de)))) (q (q (q (w 0xe842068d2a8093 0x20c65ec882e8d8b 0x213645f861b0d9d 0xcb417f81ef0279) (w 0x245209ec39d0652 0x24c42ee488786ee 0x197c27c83b118c2 0x30b45e58c390b4e)) (q (w 0x374064832d075a 0x2e8c1828b770f46 0xb2431687a70796 0x1243f6885b01bb) (w 0xeb66cb826f0a86 0x3142200c23d0801 0x9bc14648918a6e 0x23f60658b40851b))) (q (q (w 0x25ba1f9c56f07e5 0x14d4650491585ea 0x25862998b029263 0x204a08ec1a90239) (w 0x14ec4d7496f8356 0x25fe04e8c2e92ef 0x2f7a055c1f90155 0xcec6364a358756)) (q (w 0x28de15f8a36948b 0x361a488c5c11221 0x14f43a34a639b1a 0x29d60de8cb48e8f) (w 0x11aa48fc533123d 0xcb4575446b83f6 0x28fe48d8a3e94f3 0x28d2055c1ad0155))))))) (q (q (q (q (q (q (w 0xc8c62243b5876a 0x109e2ea8426946b 0x1712155c2ab08d5 0x318469580530866) (w 0x17d427c83ab07e2 0x17fc32f85811562 0xdb41af8a8718b2 0xeae31682c906b6)) (q (w 0xeac2cf856116ed 0x272c0b6835b06d6 0xeae16481b30612 0x18b41ad816d0609) (w 0x5b616483ab0712 0x365c3f683ad10b6 0xeae024854304de 0xeb606c80d303c9))) (q (q (w 0x1243f683ab1269 0x4dc52f43ab9b2e 0xeae1d587ed0092 0x9421f8c6c50a21) (w 0x16c441d446b84ba 0x180437a89211786 0x160642088711072 0x1ed42c087a51695)) (q (w 0x210442185f104de 0x20ac3a5883f036e 0x20f40dd83ab0366 0x1f7a2c0c1bb0756) (w 0x210c137858102da 0x32522c0c3ab0376 0x1fb22eac3ab0376 0x9bc2c085d501ba)))) (q (q (q (w 0xeac64a45818376 0x1ca430c8cf48bab 0x17c62c085d5039e 0x1dea30cc3ab1a15) (w 0x186c39246c598d6 0x2d7a394c72d0deb 0xb245bb8561121a 0x73c13787ed0796)) (q (w 0x16062c085f10c32 0x3f46d280dd02d9 0x2a1c18488f10cbe 0x210c3ef832d0592) (w 0xeac2c085d504de 0x1fb41968da481bb 0x37430b81bb10b6 0x179a06ec26f0b02))) (q (q (w 0x25bc3cb416d8746 0x17560c487048b03 0x1d9a2f8c9f90e61 0x2c123a5c7830302) (w 0x27c42ad47a586de 0x17c40c085d48f6b 0x155c2768a848bab 0x440f18bca907f)) (q (w 0x7fc6d38007001a 0x246c2ff836b1b3e 0x29e2438c265065a 0x74a4e5c1f5046e) (w 0x1fb41648c5704ba 0x216c06e83950726 0x1fb42cf8c3893f3 0x9bc42d89f9070e))))) (q (q (q (q (w 0xe661cc8804950b 0xb240e9c36d03a5 0x37454283970fda 0x1d1206ec85b13f2) (w 0x1da2402c82f09aa 0x360c3bb49f99212 0x2a1a542cb290e3a 0x15946198b77146a)) (q (w 0x2a7e31682c90ed2 0x2aae42184cd1069 0x216c06e8a9f0fd9 0x238e1bb88e281bb) (w 0x2dda54fc1810ebd 0x216c16485610796 0x2bae035872495a3 0x2a1c13d891916ed))) (q (q (w 0x216c619862d0592 0x216a48ccad10ac2 0x24643f64ad18592 0x2c0e0fa8ce89233) (w 0x2ddc61d824d0279 0xf2c2cf80df01ae 0xb242e08305029e 0x120c286413d8c5a)) (q (w 0x2edc4c289aa849b 0x1fb2182c4631202 0x246406e885b027a 0x4f614d891081bb) (w 0x10ea2cfc3291605 0x28a221dc39f0742 0x654383491993ee 0x17562ea85f10e9e)))) (q (q (q (w 0x31d4195818116f5 0x27b22f8c5d5054e 0x27de1df89ab8882 0xd62581c29b072d) (w 0x31ea13ac30704ea 0x30fc13a4b058492 0x17ac25084be84eb 0x121c56682cb01ae)) (q (w 0x1ccc18f887c897f 0x21f6351878f0d4e 0x2b366c38d890edd 0x20a0d1c1a30e25) (w 0x2b920a8c08502a2 0x6943994ae5825e 0x5fc0bc81331706 0x5fc5668ae5159a))) (q (q (w 0x2a1c13d89f295cb 0x15945c98c3316ee 0x2dda4f9c2ff0592 0x2c1e1648561146e) (w 0x268616489a11361 0x21f40718133160d 0x27cc3b489a11aea 0x150c59d80dd0c5a)) (q (w 0x2f6a594c7ed10b6 0x1fb2165c2cb0912 0x2ca606e8b2915ca 0x21f4583c13b160d) (w 0x135c583873290fb 0x27cc25f876910fa 0x150c42d862d15ca 0x12fe3f68b2901ba)))))) (q (q (q (q (q (w 0x30c48e899f1549 0x24760d888ec90fb 0x23e6312862311f1 0xbfc0f48c331a55) (w 0x18b44f9887d160e 0x12fe3f684bf10b6 0x21f62e18a5b1679 0x359a4cfc24f1a05)) (q (w 0x1dbc0c38757024a 0x187c3a24a5b9706 0x4a43a7461f8e92 0x48435547498266) (w 0x19d41c1412f825e 0x1f5431087fa8ceb 0x11dc28b86c8954b 0x1ce2364c5150a22))) (q (q (w 0x6f408441a38346 0x35943b74ae58152 0x2ca63108724960f 0x2cf65df828f1a5d) (w 0x2c1c0cf81930e9d 0x43449d8108960f 0x2d060c986929277 0x2d2e5838a5b024a)) (q (w 0x33b25a0cb410f1d 0x1fe43f844bf897e 0x10c64a684308ff3 0x2d9e400851d0ead) (w 0x28e05080a30bd9 0x1c0a3c5c6210f15 0xf725c1c1a7034a 0x67c0974bbf87ea)))) (q (q (q (w 0x2d2a097ca5b0266 0x1c4a52dcb070252 0x2d2e6a38757033a 0x26662dd845f1331) (w 0x31625e1c4071319 0x8cc5824bcd9866 0x5f2582c283050a 0x1bdc0064bd9826a)) (q (w 0x102c28646f79842 0xe8c1cf84ba97b7 0x10742b78ad297bf 0x15bc2b885d2883b) (w 0x102c09d85108ae3 0x2b4e1d08bc28ba7 0x2b6459581e91685 0x2f6c4644ad9879e))) (q (q (w 0x2f0e14585ca9657 0xd7a48ac91519c9 0x12044644bdb9302 0x6843824c07876e) (w 0x1b6c1c94c2f832e 0x30d65a8817c9863 0x19a52ec0c714b9 0x31cc2aa4c4184ce)) (q (w 0x21a45ef8b46988b 0x31460da8556968f 0x103a1f7c3ef0975 0x2640584c698832) (w 0x2c609989be8133 0x1c12635c9450f81 0x1dda636c18f030a 0x31ce6c887411906))))) (q (q (q (q (w 0x2db2390c721106d 0x64c3fd4c7d8546 0x321e3be8c839076 0x1d5c39c81810edd) (w 0x32860c5872e992b 0x1fba65ac0db1665 0x2e44374cc78316 0x1ac389486f991e)) (q (w 0x1c72672c76f19b7 0x2e0e5c187410342 0x156a674c9a3106d 0x15f42f34cf588d2) (w 0x266c5d8457d8c1a 0x614650499b867a 0x2c0e19d8b029943 0x1c62508c4691421))) (q (q (w 0x1c663f88773031e 0x1fd43af81850eed 0x3140854b07960e 0xa2c1bf4d038152) (w 0x2e0c0d187f49a37 0x2e0e0c180148347 0xe1267ac1cf19e9 0xab45d84d3f95f2)) (q (w 0x1ccc05887029a8f 0x30ba6aec1970336 0x1cbc3558749137e 0x14c44d381671aba) (w 0x65c3a74749967e 0x30be64a8ca10e62 0x3256162824901d1 0xd6a52bca571765)))) (q (q (q (w 0x1bfa64ac35d192a 0x1c60f4ca1913a 0x249e0908926983f 0x2e3a65fc29d197d) (w 0x162a5c7c5c1041a 0xcec217458b8b82 0x357612781e4885f 0x358e23481b90ab5)) (q (w 0x1c1a6b2c64b0d2d 0x1d123a7c74f0336 0x1daa441c8531106 0x315a6b3c7c90326) (w 0x322a6b6cab3009e 0x2d7a436c16b10da 0x31b43a74d758376 0x2e6c06b81e48e9f))) (q (q (w 0x2c143b440d7861a 0x2b9e2d38ae69737 0x1daa0b6c3a502d9 0x2b4a3e3c7c7122a) (w 0x16ec22d84370ae2 0xb046d349158a5e 0x17764cb85dc98db 0x1dc246ac8d50965)) (q (w 0x15524cbc80300e2 0xcdc3354d839322 0x2f4c308466b867a 0x158c2c84bd3864e) (w 0x109e213855a8ac7 0x185430885a51579 0xc00580e2957b 0x364629c84389b1b)))))))) (q (q (q (q (q (q (q (w 0x359644b8d6501e1 0x295413485b913d5 0x130629e84c084d3 0x2dc078808902d5) (w 0x2de0bf88128113 0x27ae0ae886b0221 0x2956085886b010d 0x36762ab8cf515f9)) (q (w 0x5362a7814d0101 0x15642a7c07b02c9 0x2bf41ff814c9b3f 0x36962918558829b) (w 0x5726d5c17f12ed 0x2aba08fc057023e 0xffc021415d8882 0xb8c2228a2c8087))) (q (q (w 0x151c2cb88f90926 0x22dc30386050a96 0x359434b869b10f6 0xb8e145831f112e) (w 0x124e2f986830579 0xb8635483e705c1 0x14421f3c3671915 0xbbc5824597826e)) (q (w 0x17ce4ee8c9b0aca 0xd7a341c8d9095d 0x1642163c2c70136 0x257c00645918b82) (w 0x144247cc24f170a 0x257e559837b02a6 0x1e3a516c5ef1a09 0x87206ac0db01aa)))) (q (q (q (w 0x2abe5978b3103e6 0x1af417e8b870965 0x2e6a5c3c62b0c82 0x5f25cdc62b00e2) (w 0x97c63d4bb99772 0x341630882eb0476 0xce61a0833918f5 0x1622445c5bb1115)) (q (w 0x31aa6b2c59d0b72 0x2edc2ac4af995f2 0x2cc0854c6b8372 0x36be5ef88069b5b) (w 0x20a6d8c4cf0d91 0x62c437426b84d6 0x35666ac87f090df 0x36ce26a80bb095d))) (q (q (w 0x21e46dac18b13b5 0x62c34e86610702 0xe040c2875a90f3 0x311a6dbc36106e6) (w 0x9d41c84c478652 0x7f41b58ab9188e 0x117c2dd85d884eb 0x20ac50c873e88bf)) (q (w 0x66c0ce81950fe6 0x2c465888c2a8bb3 0x311e3ae8b0d0ee9 0x300c4b7891d1169) (w 0x2c445a491d9a7a 0x1dd429a89cf1806 0x14d449a40b19056 0x36e60bf87dd139f))))) (q (q (q (q (w 0x201c6cf814d1b39 0x1d74499852f105a 0xbb46dc87750302 0xe4c19a873f1346) (w 0x5360bf87dd06d6 0x6343ae8d8b0ee9 0x1cfc0a6882b0332 0x5fc1b58393066a)) (q (w 0x32943ba414d8fba 0x1d740cc882b0302 0xcec39f839506de 0x5343ca82ad072e) (w 0x362e0bf87dd1b0a 0x362c099806700fd 0x20ac3ba853509fa 0x1d7439f81990302))) (q (q (w 0xe5c1b7833b0472 0x1e541568bb1072a 0x5fc3ee8d85029a 0x614058873e829b) (w 0x1fcc3ee8197033e 0x2c343ee40b1829a 0x362e058875d0f2b 0x362c3ba852f196d)) (q (w 0x2a9a65bc14d0fe6 0xdc447c4aa7805e 0x47406388b517de 0x484669862b02e6) (w 0x64c39f8775123a 0x1d7465b882b034a 0x5343ee87f30162 0x2c60bf882d100e)))) (q (q (q (w 0x1dd40bf811d1951 0x1d7465d8d3d0322 0x1c6c0d387f3033a 0x2264058882b1b26) (w 0x1d743ba8cbb1a7a 0x6746c981910fe6 0x1c6c0bf882b034e 0x5fc44c411d8162)) (q (w 0xdbc5768a0a829b 0x325c2ac84250fba 0x5fc416880713e2 0x1eca0b9c13f023a) (w 0x1dd40c787f31976 0x32bc058871b029a 0x53608e80b10e36 0x60c3ba85351131))) (q (q (w 0x1c6c0bf814d0eba 0x1dd20a6c11d0162 0x6540c4875d0f2a 0x2c438d814d0e7e) (w 0x302c3ae414d823a 0x1c6c04b873f032a 0x8d40a6811d0162 0x25e0bf8329072e)) (q (w 0x1d7439f81731489 0x25c3ba81830312 0x25e08e80b10e36 0x6543ba88a50e7d) (w 0x25c65c875d0306 0x25e08e80b10e36 0x5fc04b8ac701b9 0x1d746d18774812f)))))) (q (q (q (q (q (w 0x1cfc6b481950312 0x1c6c416833f066e 0xe4c11987dd0162 0x22d20b9c17f072a) (w 0x5340bf88ed16f2 0x32ac1ae47958fba 0x1e543ba81830eba 0x1c6c41683471ad2)) (q (w 0x25c3ee814d0162 0x5fc1ca83930466 0x2ac073417382e6 0x624655877502ee) (w 0xcd42ec873f0eba 0x1c6c0bf839302e6 0x25c3ee814d0162 0x23b447488b4812f))) (q (q (w 0x60c0ca87750e7e 0x1f7404b836f0eba 0x534058871b02fe 0x474058871b195e) (w 0xed457e883e812f 0x66c0c78c468157 0x47404b87dd0fe6 0x1da204bc0b10e36)) (q (w 0x170c5d540b19756 0x18ac49b8d3c823b 0x5ce2978a74829b 0x1fc11f80611359) (w 0x129e25380b2876b 0x17661d983f71b59 0x94238dc2eb1831 0x9245e7473f986a)))) (q (q (q (w 0x1dd619b8d608ebb 0x35cc1ad85090bd9 0x1a344ca4795858a 0x4dc65246478c8e) (w 0x201e29d89348f67 0x10dc21c84071649 0x13cc508443788a6 0x301c4de83b8905b)) (q (w 0x20fe4b081cf13be 0x2aa113c2270b31 0x30f444940ab8382 0x2e8c6b886fa8b33) (w 0x155a452c2c503f2 0x132c35448b59322 0x120c16844c7898e 0x8cc6b442d1890a))) (q (q (w 0x152a47cc3950726 0x112c350491d899e 0x11dc530444b888e 0x2bc42b089dc926b) (w 0x25861278a87042a 0xad24cac45d186d 0x1fd215ac1ef03da 0x1b6c28749ad9b0e)) (q (w 0x9b613685b6937b 0xe5a139c28b04e5 0x21c61968ac710e2 0x28463158c2b175d) (w 0x9fa13ac32304e9 0x2ae414a824906da 0xff42d6427f8c56 0xeec46a816a948b))))) (q (q (q (q (w 0x14344ce811308ee 0x106453d499d8a22 0x11be4f3846e94f7 0xb961c982e511f1) (w 0x42408683ff12f9 0x279e46c8a6c92fb 0xbea2a7c07d0a9d 0x202563c0b9062e)) (q (w 0x7240434aed8066 0x14444a08514964b 0x10042e880829283 0x138465680e28803) (w 0xecc1fe85fa8ba3 0xafc1648ae90b5a 0x17ee14c80e8857f 0x26b2574c53b15fd))) (q (q (w 0x2b343a087770316 0x236c0e28cea935b 0x107c5fb4acd95fa 0x20c130825095ff) (w 0x2a5c54c80e296f3 0x251e29d89469747 0xe0a5d7c53502f1 0x1a542e587fd0eca)) (q (w 0x1d9632e86571242 0x2f3e431828b1001 0x210a2e8c5d10c21 0x4ec1f84bef964e) (w 0xeac5f743f18006 0x8241d74bef8ed2 0xeac3c2427584ea 0xc2447b897f0f2e)))) (q (q (q (w 0x324a3c2cad114b2 0x5c43b48bbb0756 0xdac1d7822b072e 0xc1c47882750f0a) (w 0x1a920b8cad10612 0x23c40fe856d0dc6 0x5c42b9885103ee 0x1b8c154417195a2)) (q (w 0xc8c2b6857303f6 0xd62115c1710652 0x9fc5088c7b070e 0x1eda13ac3290646) (w 0xca419188370756 0x5bc0248d0a84ff 0xca4191886511f2 0x9d413f836d06b2))) (q (q (w 0x1da40b88ad10456 0x2b440b8822b04ea 0xe5a0b7c7ed0093 0x16c43fd4171854e) (w 0x173c2e48bcf0516 0x9d61988d368457 0x198444b816b0efd 0x13bc1a1427f8d3a)) (q (w 0xaac2fa880b1462 0xaa60f981f90b72 0x9a60fd8a6504d1 0xaae116893318f5) (w 0xd0e0e782a1072d 0x133c1c3c0bd0961 0x14c4af8178875f 0x2ae41048c3e8adb))))))) (q (q (q (q (q (q (w 0x207a2d8c30b0612 0x6ec63146a59aea 0x2f2c1fe8a3c8eff 0xff61608cc50eea) (w 0xafa3bac52f02dd 0x2a342808c391396 0x18643b442bf865a 0x84c51a8c428a03)) (q (w 0x2ae456883070412 0xcb448d85010c33 0x14063f6804901ba 0x1866196891b0c31) (w 0x140429787ed01ba 0x140429780dc8f0b 0x202e52885008f6f 0x1fb2432cad11795))) (q (q (w 0xf2c51f48f795a2 0x150c40586a50b7e 0x73c19687850ed2 0x1edc432850110e2) (w 0x26c37f46a58fda 0x197c270877f1b1a 0xb2462c88f10612 0x185c0dd88650d4a)) (q (w 0x1e143db832d10e2 0x33c204dc7ed0a02 0x1a9604d86178b76 0x1a94316854d0091) (w 0x2194438832d0cbe 0x1a963f6809b185a 0x310c1b589090795 0x30b462d86a50b06)))) (q (q (q (w 0x1fb4196891b10ca 0x12204dc0dd0136 0x1dd404d43cb8a5e 0x160e30b862c8137) (w 0x185e01580291361 0x1a96163825f12fd 0x36323bac4d51199 0x30ec479478598e2)) (q (w 0x26dc12f82ab1017 0x23ce175822d0592 0x7940f483a313b9 0x25fe62b897f1213) (w 0x27c3528c9d13b9 0x2aca4e5c00b058e 0xb24184830d11e6 0x15942c289a091e7))) (q (q (w 0x272c18688f30146 0x18b24d0c2c9000a 0xc06164830d0602 0x1cb438284cf15ed) (w 0x272e38e87130e06 0x329c4e580691775 0x114c46289cb851a 0xccc4e54a118866)) (q (w 0x10cc5e68453118a 0x1e8c096850b026e 0x17a42b989dd0746 0x171424186170592) (w 0xc34479862d0432 0x1da4164830913ba 0x26842c1809b1a0e 0xe8c18688f30c5a))))) (q (q (q (q (w 0xc06164830113ba 0xc0410985c31a85 0x18b4164830d11e6 0x350c1878c588603) (w 0x5ac32b86951b6e 0x1fc43ad8773030a 0xb241b98cf90226 0x2842186c09b03f2)) (q (w 0x1e8c30b80df0a16 0x15844ee83a30592 0x1d6c09d81ee8eb7 0x277461983a30666) (w 0x16fc3b485611452 0x2d44d0830d0b86 0xdcc67c81fb03e6 0x4dc04d81f90592))) (q (q (w 0x26c0fc837319f2 0x305c10d41ef8592 0xbcc301816d1726 0x15b44db416d83ea) (w 0xdec09089b71212 0x160c0f789a10136 0x18b418080d902da 0x114c042421b8592)) (q (w 0x1a407d80ff002a 0xe8c3b482b51a56 0x1e4c4ee87a30b86 0x26c1ce869303d2) (w 0x4ec4d080e30592 0x18b410d85830602 0x26c094837a856b 0x18b40b6858303de)))) (q (q (q (w 0x1da2186c3010592 0x1ccc2e1818b10da 0x1e3c35386930f26 0x44c15a80d1061a) (w 0x18b44d085830136 0x86c1b08301016a 0xcc425f895881a3 0x348c33a8201150e)) (q (w 0x114c462828d18e6 0xad607184b90866 0x244c2938ba30221 0xfc401186db1382) (w 0xad4197895f150e 0x17a43d1857318f6 0x15843b485c513ba 0x2424029800f049e))) (q (q (w 0x26c06889b70482 0xc040f783611342 0x18b40b6821b0b06 0x1e144db40d18592) (w 0x62c32b816b0226 0xcbc1bf873d0d2a 0xa2c1088a87061e 0x1fc463f87730f26)) (q (w 0x17042df8769104a 0xb2404d816d01a2 0x7bc1b080b51342 0x86c2c1862d0602) (w 0x23345168db281a3 0x209c34a84d511b2 0xa2c198818b06fe 0x31fc3b9873d103a)))))) (q (q (q (q (q (w 0xc3c04d88250fe2 0x1b0c2578832856b 0x1fca13fc27f119a 0x9fc3b7873914c2) (w 0x10cc19888c51676 0x4b42858007185e 0x44c23b85ef0ae6 0x1bf44ee85e90f46)) (q (w 0x1da415a85bf0ac2 0x2400182c90136 0x9fe62c830f0c2e 0xcc40c58775104d) (w 0x1dcc39e881d0bde 0x170c5c988c318fe 0xc3c175827f04de 0x2462c80cd01be))) (q (q (w 0xd840f7821b01a2 0x18b42c182c90136 0x27ca068c301016a 0xbbc63d81ef8662) (w 0x9242e18b931042 0x2462b862d0592 0x3446b6897f18b2 0x327462e421b8602)) (q (w 0x1d6a13fc98f0692 0x36406685bf025a 0x62c43b8db4856b 0x1dcc39e881d0516) (w 0x7ec15a88250fe2 0xc3c10d87690df6 0x316406680df01b2 0x2acc6b6811312fe)))) (q (q (q (w 0x160c316830101a2 0x1d12068c09b0592 0x6140cb877d1826 0x4dc5ed421b82fe) (w 0xbde17b8896856b 0x164c26384170b91 0xc3c1888615051e 0x16f42ed428f898a)) (q (w 0xcce2668546861b 0xc321bfcad1060d 0x4b43b1430d8b4e 0xfc62dd8430873b) (w 0x9fc64d85090c59 0xc8c193832505de 0x315c6b68ab303ea 0x2584184432390b6))) (q (q (w 0x315c37d8323064b 0x175a191c1f910b6 0xa1c145885908ca 0x16dc03686750e4a) (w 0x204442385110436 0x14c5a288231a7a 0x4ec3b489b70482 0x7a40b682150afe)) (q (w 0x1d8c24085610912 0x1b8c64d8c590402 0xbac30183710ff6 0xc8c1b0836b05e6) (w 0x2044423885b03f2 0x165c0a98a9282db 0xdec24180e30a76 0x2014257421b90b6))))) (q (q (q (q (w 0xcbc10d4323905e 0x97c63c8211150e 0xc42d835311e6 0x1442218c0530016) (w 0xfc45e44659a7a 0x2a2c0a9821b0662 0x11944e086db02b2 0x211c21885610bd2)) (q (w 0x31e442d88f31022 0x2c001825f02da 0xfe1a986ff00a6 0x158413a86db0a25) (w 0x216c01f8c9b13ba 0x31e41a986ff00a6 0x21c201fc16d04be 0x20ec32f84650aa2))) (q (q (w 0xeac5178329029e 0x1bfc63c8053007e 0x5b442d835304be 0x194c180403f8ed2) (w 0x195c0b580b500e2 0x216c0c283810d2a 0x53c0e987fa829f 0x1b3c3be8c59061e)) (q (w 0x4ec09c81370ec6 0x44c3b48361025a 0xfe42d803f136e 0xb1c0a7c13b0d9d) (w 0xd4c42d8c590612 0x9f41328c7882b3 0x4e43678213171a 0x5b41a981590276)))) (q (q (q (w 0x11dc1914159807e 0x1a542f788d91936 0x62c4028381119a 0x35c3fd885d0e8a) (w 0xca4198832f0efa 0x31e41d6830f0556 0x2d4124824f12c2 0xfc0ac88f3136e)) (q (w 0x2044423885b06c2 0x24d42f9403f82da 0x20bc402877d0316 0x35c42e8745075a) (w 0xcc419787fb1362 0xc9463c83290412 0x5b440888470492 0x2acc0898c571ada))) (q (q (w 0x1d8a06bc85b007e 0x217c34a812d13ca 0x1fec6da818b0cae 0x5663a2830f0226) (w 0xcb406e852f1075 0x33441781590756 0xeb44bf877d01be 0x315c6b68ab31022)) (q (w 0x1c404d415990b6 0x1c422f882282db 0x216213ac27310b2 0x1c444b882308be) (w 0x1c9413a88810d2a 0x6141ce427580d2 0x5b43fd830f04ea 0x35b423582411566)))))))))) (q (q (q (q (q (q (w 0x98c0ac89b10402 0x35c3b486fb18ae 0x1df206bc85b007e 0xfc55980d7026e) (w 0x25fc18440d790b6 0xfc6b680d718b2 0x35b44bf403f90b6 0xb1c352825081af)) (q (w 0x27742b081e9042a 0x18b20acc85b15e2 0xbcc64d84650a06 0x97c1a98c3b0b0a) (w 0x93c029885b01ae 0x31ea0b6c21102b2 0x5b42f48a370ae6 0x97c1a98a870422))) (q (q (w 0x216c62c830901ae 0x18542a8846482db 0xeac1cb8a7d1086 0x1da442d8c5901ae) (w 0x2a2c27b8a9c8423 0x289c10d846502a6 0x97c005800f06f6 0x7dc51b89dd0046)) (q (w 0x1e8c55d82310422 0x5b448c85610bd2 0x2a1c0ac824f00a6 0xc2462c80d706a6) (w 0x8e01f861b10b6 0x564011813b136d 0x216c62c8a870612 0xe040e988008047)))) (q (q (q (w 0x6044ed86570d2a 0x2eec3b388350e9a 0xc3c01f861b10b6 0x36409683610046) (w 0x44c21f80df019a 0x216c62b89b7058e 0x2eaa0acc03f0c36 0xc12887ab03de)) (q (w 0x20c23681d482db 0x1a46a0872d00fe 0x5b413082490ed2 0xc3c4008385050e) (w 0x1d343a58bbb10b6 0xcb41e580dc83a7 0x9fc141825081bb 0x7d40fc8327050e))) (q (q (w 0x37440081d3070a 0x1d2c4ed86570d2a 0x2eec41a874d025a 0xc0c187803f0c36) (w 0x216c00181590046 0x36401080cd01be 0x202c58240cd8226 0x97c0b682770466)) (q (w 0x33455989330dfe 0xfc30d885b0006 0x3360ac80230606 0x31ea06cc9a10c59) (w 0x1a0c34a40dd9016 0x14c10d8a4681bf 0x97c06983ad0a76 0x38a0b6c85b01ae))))) (q (q (q (q (w 0x144a071c4890906 0x17cc36d86ff00a6 0xbfc0b680e31936 0x7dc198832f0652) (w 0xbac1a9825f01ba 0xc0c0ac80cd01ae 0xc02011c02310b6 0x15844ee85091a42)) (q (w 0x78c10982190ed2 0x206c09d8139026e 0x23cc4d8803f0c36 0x1942011c85b0046) (w 0x640a087890fae 0x3cc078834d008a 0x198432783810112 0x18e425786c30d3a))) (q (q (w 0x1c4201fc0bb0316 0x8c3f640cd9652 0x1d5431087628047 0xab419d838e81af) (w 0x1dbc0c1871281bb 0x1752071c74f0eae 0x4dc19a86fb1932 0xd6447c825d025a)) (q (w 0x5fc1c9839506b6 0x23ac14d8d788283 0x201c5dd416d84de 0x31e419d87450302) (w 0xdb41b5817f0ec6 0x201c3a541d386de 0x74c30d88ad0e9a 0xdac0bf816d072e)))) (q (q (q (w 0x1bfa0e9c36f06da 0x1d2c0eac13712ee 0xdbc0bf88ad0e9a 0x6040ea8bba83df) (w 0x1d8c63c833b0e8a 0xdac0bf81ef0c36 0x7563f6836f06da 0x60c41d87b31775)) (q (w 0x31e41568725033a 0x1e0a0f7c7ed0ec6 0x6740c188430f66 0x1d9c3d582ad0e5a) (w 0x7541cb81ef0c36 0xdac1b6836f03a6 0x1bea0e9c7ed02fe 0x50412e81fd02da))) (q (q (w 0x5fc0e9839506b2 0x273c3c141418fda 0x5fc0cf81851086 0x1d340b9872c83a7) (w 0x64c0c5818f1086 0x74c3b38a931776 0x5fc40d88511002 0x320a0b9c1410fda)) (q (w 0x4b45498bbb17f6 0x204442387ed02fe 0x74e0a081730c36 0x4c460189770d9d) (w 0x2eec3a287250a5e 0x6140cb819b1076 0x1fec0e98763033e 0x5040bf81730c36)))))) (q (q (q (q (w 0x20040c988428283 0x26620b9cc830c36 0x14dc12641d38a72 0x7be29d859683ab) (w 0x372108c5bd1149 0x16e415740dd8392 0x93629c8bd88437 0x2ed212ec5351ac5)) (q (w 0x6ac08f42638b82 0x9a66b28268823f 0x30ba13ac2f11655 0x15c4233427f8be2) (w 0xabe5ef8a1e8557 0x2b62163c58907b1 0x5fc3a442f18a7a 0xc0e0ff8c1e8603))) (q (q (w 0x2af2192c53518d5 0x14c45ff43278746 0x89e2b382268653 0xaa2197c3fb0bb1) (w 0x14c418242a99aca 0xcc61d9846e860b 0x2672171c4d705c5 0x2d544f4434d8a72)) (q (w 0xa3e2a2828e873b 0x2d1a1e5c6eb1a09 0xedc19843d98a6e 0x10c6297883e8663) (w 0x158221fc4e31121 0x120c59b84c307aa 0x5ac2da80b50a6e 0x117e0a0885b1456)))) (q (q (q (w 0x20ea232c4e91121 0x119e26284f516d6 0x353c14582630ed1 0x1da2237c2871a6a) (w 0xfc46a7828b069a 0x12cc1dd83bf1046 0x11dc284850b0a0e 0x158442985ed0f46)) (q (w 0x16d405f846708de 0xc3c18c885d08ca 0x1a5436383830702 0x117c32d86570d7a) (w 0x1f3c1b3886f0e8a 0x211c3fd885f0ec6 0x44c0a0802310b6 0x4e44268009025a))) (w 0x233c7ed0276 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(17,1499314),(31,460540294192295783837110362137),(32,941344690761965702),(33,977373488317800582),(35,747805852612901954708832616486),(36,1008928925031030967),(40,58337496888945382551404692),(45,58337054090517623562469515),(50,544755279439118145865691332752),(68,708186330525489717430808944659),(70,103375628089503363965288518),(74,66801121396443998319747208),(75,14362001441),(76,954879131560116373),(77,12953509966),(81,133605830647955),(85,72846193360510994301034649),(88,1071953479679926318),(91,999886538987888673),(102,12483428368),(104,1094496767792570446),(106,7932964730244871307328),(107,12483526684),(108,1094496767792570515),(110,869298093518168209),(111,1445703864736694294),(113,864778000343892001),(114,963870386419859607),(116,1026919683100868776),(141,34457485285851971472023562),(142,932341891634372743),(143,8117283551094550700171),(151,58035339139943329654644769),(152,87971601784979),(158,1040437629077020841),(160,1458209),(163,106114483200145),(166,122608097271953),(167,842258352268427370),(168,7674696811760307019912),(172,842273747578994839),(174,11843318655411645177888),(182,869293696008708268),(183,123160269168823),(184,869295894763405457),(185,123158187483167),(209,1008911879848984609),(233,132505043869835),(234,133605428486346),(239,282270278373146871828672757766),(240,194621209395299),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,14905419600110310195234),(246,873791246241448070),(247,120959836577951),(248,873797843311214726),(255,107214464712872),(259,10847144907794660253702),(261,792729753094529159),(264,1094507216642728117),(269,132506654875817),(270,6715407572583371309190),(275,277330306866150144393750085666),(277,111230030706454522499825711),(285,136905573990569),(290,2170465435547780508135207559380998),(291,102264380407942),(294,113810125013131),(296,95669055742090),(297,102266125508746),(298,102266259726474),(302,1013428676904345745),(305,127005405601927),(308,9187573055923462873261),(309,7674696811761380761736),(310,15906611389),(313,11142342363015744405542),(314,122060556353675),(319,54408192786752015330115617),(326,1080969473349263407),(327,275393038378698599195454542533301889778968575915466786),(340,616567590700032046229385224337),(341,1085498367651061968),(343,69521425955105635693084872),(344,8892357563211104788625),(345,1085495067438227601),(346,968376736168665247),(347,72542670448848202592682128),(348,8855301946026721869968),(350,11289920815357093109778),(351,616566683599667826651366351022),(355,71939646596776410427867342),(357,133606099312787),(359,8966135551548611543186),(360,968389930576674995),(361,616567288431679147526644490420),(368,4549863866991713334727723922855662039916445762),(369,164715609380834053906844411840907626881046),(370,8412584595705744941216),(376,69823436044572409723961478),(379,279794095989347741577211330592),(383,16644989123),(384,557138004341023851702978617377),(385,8781677098768579002536),(386,68917073721255861844885649),(390,9187564030578574876841),(401,103371053468128013053476886),(402,68917073743775511530954897),(403,75264524628593670587252920),(404,68917073721255315042222240),(405,810742502202245148),(407,517519691585273118271856623762),(408,72543740504141109051113629),(409,12987052816778924843040),(412,9187505471138766872729),(417,1013416031379906705),(419,74960522106096258303393944),(422,544756186650005161559757938710),(436,2515266397298923014271456770277404),(447,102816686727334),(451,12617969311017995788313),(454,8412584596254762442891),(460,188030850195478),(461,15972311079),(462,37887338828091099901530005820742574239),(468,14794739153262386675778),(469,106115153797167),(470,7158160953350030549130),(471,12618009843414642122777),(474,2542573546809656626911257857253387837702807688),(478,3579060206902842753046),(480,12027736546106405347334),(481,827042477460455760500823244872),(485,1121530462130905259),(491,1035945575865450695),(492,73450766964290252902662348),(493,8818512056613516525702),(494,1035945575462789254),(499,96718677764131256539545629),(503,8191327264458147504329),(504,596756015898580572025390678210),(505,133606300901530),(510,75264598469620856327168181),(512,38718430767252305288232558660607377542),(519,113263389532298),(526,74962293218733705947341000),(529,1085498367650693292),(531,4888650041949021116283637539930272),(535,7121285482350571135129),(536,73450656270317209377054865),(537,114363102478534),(538,5050916747325275241633680157327520),(539,589329282578638968977779867793),(541,130856783569091),(543,1094498418938814599),(549,117269494288329120636485649),(551,68917073730263064254103705),(553,8412670175645416308881),(555,132506051010761),(559,10552339325116261589018),(560,8892357587952331268290),(562,1121529912307687559),(563,864788995392749599),(565,97318457401482),(572,1522279351851835410),(581,1089988771796639890),(584,931043344219167655751412285492),(585,307044495029234019142147137554),(591,1117026313419038930),(593,127005875364010),(595,995394484165582994),(596,73752592536779443454320793),(603,119310837670039),(608,1040450275608486038),(611,123314123386405015691821122),(620,4624946529753759811187359830524064),(622,999917329071677587),(637,1117015867454570648),(638,74961702850856956909060248),(639,819754099772031030),(640,15033966775),(679,66498631664601462463430801),(687,9187491964736656015496),(688,1884387),(689,1090001967211135142),(690,16040878255),(693,4316911943906366947368),(696,132507124932816),(702,75264635376620353927921863),(704,554664238849610735929219137632),(707,1026919682631073959),(709,1121523315976298665),(710,1080995317645164591),(712,1040455772025512102),(716,747772610141775554539866685487),(717,13282196222757367775272),(719,8929093428670369226921),(725,1117024664621465768),(726,1080992019110232232),(727,851282596369686674),(728,68915893003520612515569814),(730,1753174),(742,97020909219052508233990176),(744,616567892340979451651708567686),(745,999920077314154635),(746,711654513233231905),(750,4888645092303967519637040748986520),(752,29319661219450040407744537),(764,136355885498548),(765,72846193157825370428661928),(766,136355885252788),(769,103916131229862),(780,1121502422638190767),(782,12483493912),(783,16241590296),(787,1094496770007195795),(788,37783396393906147640672288),(791,14351864145614343323654),(792,8781650092566124880007),(793,14499438098204019736582),(794,14647012050793696149510),(795,11031603344631304355874),(797,14942159955973048975366),(798,15089733908562725388294),(799,15089887040847405711394),(800,3449143),(801,34155991687204313848217632),(802,3514655),(803,1072112596985051201050039861270),(805,3449113),(806,3514649),(807,3547417),(808,163425615864559321056148537350),(810,3416349),(811,3383583),(815,9187573042176412975271),(816,3547423),(817,14499591230488700059682),(818,14794739135668052885538),(819,14499591248083033849922),(820,3187015),(821,616566079062971041391935086764),(824,3350823),(825,279794095952418218034696757270),(826,19647258394225192691089440),(828,3481903),(830,1544801200426909752),(832,26296202859679909463449626),(834,2892087),(835,29319845686869884500394006),(838,3547447),(839,3350841),(840,113258019414033),(841,711649014735487006),(846,3547457),(847,14942313105852063088706),(848,14315123807345938333762),(849,1035908187906162790),(851,1080944184179867760),(852,15052993570294320398402),(853,702641815480746012),(855,3383631),(857,3481935),(860,19949416075656206263476230),(861,2810177),(862,3449175),(864,3514711),(866,8486430102296889712670),(868,549706433878633453079281008662),(870,3023201),(871,80273610948714),(875,3449191),(877,136355885326525),(879,14161272979),(880,616563056637872157412197679264),(885,16711983320),(886,3579060201952221806617),(888,36574286124867380446691360),(889,130855844045005),(890,9664700432),(891,71939498851661743324987531),(893,846779546229653676),(895,842270998531358858),(896,1121524408642306150),(901,34156139261156903793066016),(902,12322934001327489499206),(908,7600923336367873310753),(909,136904768463029),(912,4543737650481146651058823999266847),(915,1080977169931051089),(916,1179664),(921,684627416971264024),(923,8892199939421424664592),(927,4503224825360030010990379807228056),(931,8523422702080295076047),(933,711654511353274393),(936,1085489569880129681),(942,1071962826737049773),(946,710650125183237500769524908064),(948,1425454),(950,12483543070),(959,616562149648228911029689663622),(960,1094500068206264470),(963,819735405792378934),(965,837749804301860971),(967,864771402066083904),(968,4464634531228745654297),(970,1094498969231777973),(971,1008886590141939808),(972,4464548965583463874585),(973,1950089428668399638),(975,133605831188693),(977,133605831123122),(978,106115422830749),(979,16175128798),(981,98967590600828),(982,819750794995089425),(984,1116971880478793759),(985,123708011667615),(986,564568668182777957857818312857),(987,16644579511),(988,68917073748277462763585693),(989,1080959577744744497),(991,12483739702),(995,963870386419859479),(1004,8412728729037776216258),(1005,13825949774),(1006,14362820694),(1007,123157785583712),(1009,102266662387880),(1010,15436562534),(1012,16107651184),(1013,16644522104),(1014,186),(1020,8486466157489234174016),(1027,12550668447),(1033,999887088878067851),(1034,1245208),(1046,1013431975439179921),(1048,1008923974476578905),(1051,1008905284121591904),(1061,9150404794861318774800),(1062,9799024774),(1066,9150620988537844391975),(1069,242),(1072,871584749912597875665628561425),(1074,1121502422638190758),(1076,133605160050886),(1077,1026942225639678146),(1079,2398346975798534291481),(1080,1121502422638190752),(1081,9150593972441799458873),(1082,1950155949793017888),(1084,1072112597870639041122626953241),(1085,3449209),(1086,7637740263871517638790),(1087,8412692696941886718105),(1089,4665330579186002438049520207462432),(1090,12986944725439260139551),(1091,1085473624679514269),(1092,4464580488031405129753),(1093,1085491220154278090),(1094,2028448957264014187371642338213922),(1095,1026940026280878283),(1096,133605160050823),(1097,11142297321521979711530),(1098,58492968987947308999271067447413964822),(1099,11806425149669892284448),(1100,999887088878035079),(1101,1008911880251637793),(1102,8965991420966902775942),(1103,136355885252793),(1104,132502896615594),(1105,837771247731761298),(1107,8302034753247350628505),(1108,8412728728487013384346),(1109,851266649557827642),(1110,7121294495598213537916),(1111,968389382498336903),(1112,8302034746649273958553),(1113,118208238706841),(1114,68917073752784910211891360),(1115,3514721),(1116,279803768724178326555694850080),(1117,1445708812874547232),(1119,80273610948732),(1120,999905230819901593),(1122,8412728724089973891266),(1123,1121502421430018193),(1124,999920077649854668),(1125,3383607),(1126,36574286084320138514333728),(1127,19647110851799450076315670),(1128,19647073926779507122053142),(1129,2810167),(1130,1292580927314640918),(1131,26599578080260235488083990),(1132,3383639),(1133,1013431975707648145),(1134,113256811585567),(1135,1292563332980850710),(1136,85769021038653),(1137,869290946961080477),(1138,9150593984536427307062),(1139,1544788004408262688),(1140,999901932352168075),(1142,8191196629828960985235),(1143,15973753047),(1144,869297544769192109),(1145,1094477526070411414),(1146,16309330098),(1147,1499315),(1148,8412584595705812050080),(1149,12550660246),(1150,968361341193633816),(1151,999901932284985483),(1152,122060220686486),(1153,113810125045910),(1154,14899863727),(1155,118209782218911),(1156,73449143448125039587704966),(1157,118208238706842),(1158,15503990991),(1159,118208238706835),(1160,127005875372207),(1161,121508719665298),(1162,1121528813467672783),(1163,1071959527463968907),(1165,16711983288),(1166,12986944724889504055321),(1167,616563056637867653262143127709),(1168,3481969),(1169,1080987070167130256),(1170,1116994424628682904),(1171,968376734893449369),(1172,8191327264458348740758),(1173,1116998273120780461),(1174,999917878962053270),(1175,65289669010057027776749704),(1176,1013424278857834649),(1179,1071959527396843665),(1180,3367548648892260790728930442054176270729756678),(1181,455612715245090992391564951686),(1182,1116998267818156087),(1183,1071958977640972426),(1184,8265141256302898675866),(1185,96720965453179301778620448),(1186,1116998270905163831),(1187,120960373448863),(1188,71939277558301697433288843),(1189,1071978770998075590),(1190,8892357580805304344770),(1191,13872496542762075086873),(1192,11806461178466844147744),(1193,1116999922856960055),(1194,279794095952431733781381193750),(1195,19647258430258388293386262),(1197,1094498966614499475),(1198,8781519470582597787808),(1201,7121204408759574691976),(1202,102816283967647),(1203,14899765402),(1204,1693488158186602552),(1205,1013416029702013078),(1206,8855301948225745174700),(1207,999886538987937931),(1208,8191327264457946112150),(1209,133605092835482),(1210,13577366650333239574576),(1211,10738720907),(1212,8412728729038313152706),(1213,999917328870465671),(1214,4624936620792319960538468557439124),(1216,968376735967305887),(1217,869298093987979421),(1218,8412728726839155589314),(1219,113811198918822),(1220,16175055055),(1221,8191322758109539254407),(1222,9187505493132019597506),(1224,1026944424931295426),(1225,13872496542762007986201),(1226,1013430876330262673),(1227,113262785183791),(1229,1121515067424448672),(1231,102816284008587),(1232,1094506113641406611),(1233,106115020226720),(1234,7121280982050149761170),(1235,999917325514956935),(1236,972895731106177177),(1237,279803768576640410460558196758),(1238,1008911880251703329),(1239,122056529404043),(1240,1094477526070509718),(1241,1013431976446238880),(1242,72241730450702581410390176),(1243,1094477526070542490),(1244,869297544030929050),(1245,106115221528736),(1246,9150688564528528466074),(1247,123705729695889),(1248,1103487474507022492),(1249,7822338328240803946633),(1250,977398780709625990),(1251,12987016787981636993041),(1252,1094496769738989718),(1254,1094498969164882074),(1256,12986944727638752886809),(1257,999917328870744214),(1258,819750799357165599),(1259,122059885224090),(1260,6973675491067398676618),(1262,1094498968359362743),(1263,8302034753246612430993),(1264,1071983718934585510),(1265,1117026313418997970),(1266,11806479192865420607517),(1267,15237447501882203758617),(1268,103366643826847),(1269,310372248648528833011484091986929035346056),(1270,29319698144468883111936022),(1271,869298094524833945),(1272,8412728726838417309849),(1274,29319698112917294823981078),(1275,279805582297415733729370046486),(1276,1085473625686343726),(1277,1040449725517127830),(1278,113811198918825),(1279,999886538719543441),(1280,1544765462205054998),(1281,26599578080273431238426646),(1282,1950157048700657686),(1283,16926990841650492131721238),(1284,26599578080272879938953242),(1285,869297544769020057),(1286,55616491349509745386070151),(1287,1121529912979284173),(1289,999918424959434905),(1290,122056462254113),(1291,999917878962176135),(1292,1013416031648391321),(1293,7674638261116055158919),(1294,1013431976714698785),(1296,1121523865061089449),(1297,111225344855148633803726895),(1298,1121520017039089872),(1300,8486331036855090659496),(1301,10551929453568162258970),(1302,1094477526070108243),(1305,9187550532427432263849),(1308,1121530463808970968),(1309,7674566194725924208775),(1311,75264561576132708304060583),(1312,3579060207452397232153),(1313,36574286156395326617550880),(1314,1080992019110371496),(1315,999914579554689163),(1316,8412715211641354518682),(1317,11437373169657520209951),(1318,869297544366366874),(1319,869297544366383261),(1321,1040450275608510671),(1322,310374242490502703344517289643383903584392),(1323,549710667370013839715072196760),(1325,58035339135439730027274273),(1326,932333094467477639),(1327,118209782210714),(1329,54408192786748712834834463),(1331,1950094376806318112),(1332,1540347081171591238),(1333,106115489988665),(1334,12618009843415447429145),(1335,123709487833241),(1336,123709823844512),(1337,1949911),(1338,68917073752772812697968785),(1339,1085473625417711761),(1340,9187568547373482696884),(1341,923349534779777160),(1342,9150688559029829476539),(1343,215421214094086426220741001247),(1344,113263389532331),(1345,136355885252797),(1346,1008893188419747873),(1348,1949855),(1349,1026942224498704541),(1350,1121502422705299632),(1351,932332544577454225),(1352,10738720922),(1353,10738720925),(1354,564568668182832003253041381529),(1355,9187505488733838868674),(1356,9187505488733100589209),(1357,1121502421899804825),(1359,8264843959342521901081),(1360,1121523865061171353),(1361,1094496770006950035),(1362,12886425664),(1363,7674534665130150518817),(1364,73450582312183234219262006),(1365,1008923972597653593),(1366,1080990369305968814),(1367,475426103545983900172021891206),(1368,9187577558973266985127),(1370,1121529911972421813),(1371,103366643761311),(1372,869297544769167533),(1375,9187564044322335940742),(1376,1121530462131069129),(1377,1121530463204868153),(1378,1040453573673607303),(1379,11437274089914821238809),(1380,134156727894231),(1381,1026942225639629000),(1382,616563056637872153013479776401),(1383,1121529913046376658),(1384,12550856883),(1385,9187505493132019622091),(1386,75264524628591471295561922),(1387,1094477525197996179),(1389,1121523315305160857),(1390,1892559),(1391,1949903),(1392,15973671119),(1393,34155991763778151360233489),(1394,55616380669045303061651592),(1395,1121528812863496361),(1396,115462278439071),(1397,79171951386655),(1398,7674750846158937096327),(1399,111611974123661),(1400,116009685147786),(1401,118210050646151),(1402,6715331001493094449206),(1404,1116998272919207993),(1405,1490998),(1406,8412728729037172129949),(1407,111611974221965),(1408,102816485294234),(1409,869290946692645017),(1411,1008911880251736097),(1412,927841588460568607),(1413,10671562899),(1414,123707608785053),(1415,1094478076094881962),(1416,4827778044664656202240418783690905),(1417,106114214731921),(1418,869298094323531929),(1419,106115020071065),(1420,1094478076094660755),(1421,7121294492848293650486),(1422,1121529913046163637),(1423,869295894964723857),(1424,544755278406032920444406988938),(1425,869296444452053046),(1426,62871263855890825760309384),(1427,1008906933858443360),(1430,4827785482278861670450123736801302),(1431,864795044317855900),(1432,864795044317896860),(1433,873796744135131270),(1434,8966135548799832473746),(1435,133605831139506),(1436,133605831139509),(1437,1117015867252736089),(1438,32154296149512646441001482581962825534671677554717),(1439,968376734960574611),(1440,58034269170230913495998497),(1441,1040455773166624934),(1442,8781677113613798097050),(1444,15369437304),(1445,864776900026572833),(1446,67706967066798643294625839),(1447,75264635255000071962632344),(1448,963870386017198219),(1449,7158165463547197513866),(1451,8486511180284925698087),(1452,4624946529753796700167508703051933),(1453,1035947225669755014),(1454,86871082917935),(1455,113260302041135),(1456,1008893184392683567),(1457,12617969311018801094687),(1458,1121502422637977753),(1459,864776896872423488),(1460,15033909344),(1461,12987070831177165439005),(1462,113261375897744),(1463,927847086958313519),(1464,8412584591307564245127),(1465,564559297937638673671957897362),(1466,6973707026161670078602),(1467,1117026313418735794),(1468,62870636657595015985447048),(1469,810742502202261534),(1470,864790096045736000),(1471,824256600088977543),(1472,1117026313418776754),(1473,44131105699797611298676765),(1474,1071959527396843674),(1475,8539466439748039542110470267093014),(1476,65289410570967669760229511),(1477,130854300278953),(1479,1121523314097250473),(1480,8264857502583775559738),(1481,9003105614084372316335),(1482,8191322730618527391891),(1483,68010268631032906560807060),(1484,999914579822854282),(1485,564568062428492469396113580063),(1486,9187505475537685807239),(1487,819734302320672815),(1488,118208238706823),(1490,7600878270131204579382),(1491,53199082463666751790989448),(1492,869297544769216672),(1493,1071953480082858119),(1494,7195099482442733838508),(1495,123705796845722),(1496,1121502421899878560),(1497,549710667370013839713662861458),(1499,8412728724089973784721),(1500,71939277414168915292143751),(1501,1294366),(1502,1121528814339752105),(1503,1035945575395172486),(1504,1013431425616298014),(1505,13577312604388730609711),(1506,1121528813870096557),(1507,999920077649698973),(1508,9187347846252058771629),(1509,1121502422369714342),(1511,1080969472007086127),(1512,1121523865061171383),(1513,1121515066753458342),(1514,118208238706838),(1515,11437373169657520111647),(1518,7121294485151041167390),(1519,122060287959235),(1520,130857521504425),(1521,1008893188419584033),(1522,1121502422503882858),(1523,9187478466036227449016),(1524,846779546430816403),(1525,255044967790932805512935505942),(1526,8781672595169018765484),(1527,1008912431685460142),(1528,15503966383),(1529,122059884806237),(1530,716156463526002742),(1532,7121262966551994310710),(1533,8412728714191080497306),(1534,819750800297426998),(1536,12987016787981637378080),(1537,999886538719502471),(1538,1008925627905581208),(1540,1035941172315086919),(1542,7084252339176946802713),(1543,7121168378859754864656),(1544,1117019159747502185),(1546,12953313437),(1549,8191291231260732743815),(1550,1117019159009247337),(1552,8781677105915740168367),(1553,132503701938349),(1554,15503990959),(1555,6715326496793754263686),(1556,123709823729818),(1557,589328374592853540312551121064),(1559,864778000343957537),(1560,9150688563977631760544),(1565,124806650757288),(1568,918831641232777354),(1570,68010268680585150067237062),(1572,1121502422705234089),(1573,15235530927),(1574,15101190319),(1575,115462614106266),(1576,8302034753247350349977),(1577,123615100178952994481725446),(1578,999920077112828061),(1581,68915671629080378624761991),(1583,68916963067816319242567830),(1584,136903225057464),(1586,1071957328373555345),(1587,1040432681274720431),(1588,114912791191690),(1590,73449032767664997121982584),(1591,1013416030842986649),(1592,133605092581515),(1593,1008893188151312417),(1594,810742502202212376),(1595,1040454121281675399),(1596,98967590600810),(1597,1026919682631098536),(1598,8892258491165993844880),(1600,16175194158),(1602,86871083139119),(1603,1008911880251326497),(1604,133605092892873),(1605,11806425149670160719904),(1606,999886538786676871),(1607,11806208974138932191257),(1608,1121523315305357481),(1610,73450656103665879947215002),(1612,869298093920878737),(1615,869298093786661009),(1616,73449401720558119835222150),(1617,130853696258094),(1618,123708011438234),(1622,1121530462734844057),(1624,1013428677307007121),(1625,564568668182813981154997411985),(1626,7932973748439779303562),(1630,16175055023),(1631,1071983716652621969),(1632,130856984895693),(1633,96768768688167),(1634,1121529912375124149),(1635,878307482668359705),(1636,564568668182832001053346758809),(1637,127005405601961),(1638,123709823795354),(1639,113810192195738),(1640,616566985757479887895810031776),(1642,10671595553),(1643,68917073752787108832157841),(1644,869291496448450713),(1645,864770298594459679),(1646,616563056637872157411526312093),(1647,10671571094),(1648,14757953769650516557876),(1649,7674714826158548066440),(1650,864777999538053184),(1651,1121530462734917785),(1652,67706967134359789363265632),(1654,2031736),(1655,927847080649809937),(1656,1687630),(1657,12885925952),(1658,8302034751047320739985),(1659,11677196305),(1660,7084391996402779259034),(1661,1572928),(1662,113261375471647),(1663,113258019545119),(1664,122607224455199),(1665,65289927079803932852248712),(1668,115),(1669,1835104),(1670,11677589535),(1671,1071959527262470190),(1672,122606015725596),(1673,1121515067961442473),(1674,122607760752670),(1675,79173159084063),(1676,113259362353183),(1677,11806425149670160793647),(1678,26296534923593984359268377),(1679,279800745413397015364444094489),(1680,86869740740655),(1682,55916029138370894235951130),(1683,79171951124511),(1684,289712426013869455805281026054),(1685,7158165463545855164550),(1686,8264983604474263158880),(1687,123314123386407213708361757),(1688,10588994084000590200861),(1689,1008885487811289119),(1690,1121528813870317752),(1692,9187582064218269352060),(1693,7674768860558251925640),(1694,1826990),(1695,96723215973969593341706272),(1698,7674566196924947456136),(1699,1121502421430042769),(1700,1121529912375050421),(1701,1121529912375025817),(1702,16107151472),(1703,1966192),(1704,1094478076094881946),(1705,131955220652110),(1706,79173159346223),(1707,113259362353199),(1708,9150512907648506642489),(1709,65289853400915678606860424),(1710,7158178969948368552070),(1711,1396214294466838550),(1715,8264961087019841667105),(1716,1026919682966642856),(1717,86868532781103),(1719,869298093987930257),(1723,869297544567718041),(1725,1085473625417654417),(1726,86869740740625),(1727,86871083286607),(1728,113260302041212),(1729,68917073752784910748811458),(1730,869297544030847121),(1732,711652310518341665),(1735,711654513232846881),(1736,130855844044998),(1738,810742502202146832),(1739,1826863),(1740,963853891463290969),(1741,869295894964707473),(1744,13824811039),(1746,1013431975908999325),(1747,6789212565475876470904),(1748,869295894763380881),(1749,10671448097),(1751,122060287795286),(1752,549706433878633452525834149910),(1753,12618117929806504124441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3c237c34d0f79 0x12cc1dd8c0907e2 0x11dc284850b0a0e 0x216c2b085ed0f46) (w 0x1af442880090282 0x4e4426845f0cb6 0x2fc08987ed0276 0x8c233861b0fa6)) (q (w 0x13de1438262897f 0x1cb415485b90845 0xa2c1448bcf0e02 0x12fc2ba84f70ed2) (w 0x4e44268023050e 0x186c40087ed0276 0x2b12144c85b08ce 0x1c441482a98a72))) (q (q (w 0x248430d85cf087a 0xfac04644bf8cba 0x2362cd83a707c6 0x2d8c2638c251085) (w 0x81c17e82bd0126 0x1d9425f84150f7a 0x34d46a7808d0b9e 0xd2c42d85df0aea)) (q (w 0x4ec09c884d002e 0x196c35e86411032 0x2fc2ff865d1242 0x1adc33f863f061e) (w 0x198c36c866d0cca 0x1d9c1c1836506c6 0x1ea442787ed025a 0x195c34a8385062a)))) (q (q (q (w 0x1da2046c61b1002 0x12cc604834d0b32 0x17b423b850b0a0e 0x50442d856110ae) (w 0x197433c865b0d7a 0x4ec09c884d08be 0x1f4c05f81130fda 0xf7c69744158046)) (q (w 0x235c421854713ea 0x105404684c509ea 0xd941b183150c7e 0xa241c1838506c2) (w 0x50423285b5017e 0x4b43b388191002 0x1b1c34a884f0f52 0x186c3e9845f0cae))) (q (q (w 0x4e4426802308ce 0x216c08987ed0276 0x131404580f0811b 0x16d433f8891057a) (w 0xd8c11082890cca 0x2e417c838504b6 0x1d3418b8c8f158e 0x50442d85df011a)) (q (w 0x4b43b388010696 0x1904325884f0f52 0x117c32b86950cb6 0x8c233861b0fa6) (w 0x1fb409d8139109a 0x13144b4408d8226 0xa2624188910bd6 0x15dc113828b040d))))) (q (q (q (q (w 0x24c5b184b309a2 0x1b9c33682bd0922 0x88433286630cfe 0x16d405f8bd70d02) (w 0xe0412d83630512 0x2344338319070a 0x21ec32086bd0d2a 0x213c22f865b0cae)) (q (w 0x20043b387d30f52 0x177c01184670c36 0x44c1a5814110b6 0x4e44268017025a) (w 0x252046c7ed0276 0x26441fd85eb113e 0x155c2ad85070a3e 0x1354297874d039a))) (q (q (w 0x2442d84c51556 0x1fb409d8139109a 0x88643388510956 0x14bc0e68c310aad) (w 0x81c03883c0844f 0x11e404982fd0aee 0x1a8433886b70cd2 0x146c2468d2f0752)) (q (w 0x29f2049c3e30a8e 0x73411383930942 0x1d34049884304b7 0x1814114830f063a) (w 0x11dc2f585ef0c02 0x219c11084af11ae 0x5c0a0885b0bbe 0x1b1c320887b011a)))) (q (q (q (w 0x196c35e83990cae 0x4ec09c884d08be 0x1d9c25580bf0226 0x24e42787ed025a) (w 0x263429089df1a31 0x15842bd890d0c2a 0x4e442680090bda 0x14bc31688510276)) (q (w 0x8863f6808d10b6 0x1eac46285a31811 0x131466286150aaa 0x12042838b630966) (w 0x24478822108ee 0x117c32d86bd017e 0x1fb409d8139109a 0x24c42d88510226))) (q (q (w 0x1da2110c52f011a 0x9240e782299a2e 0x2e741b6835911f2 0x4e44268221066e) (w 0x24c42887ed0276 0x2944464221811a 0x146c246822507ca 0x29b44e880f301e2)) (q (w 0x1d346cc8257075e 0x12ac1cc833f173a 0x89642787a910a2 0x20a46a784c51801) (w 0x30ec56e821b1922 0x5042f68ab50ac2 0x11ba144c85b0fda 0x168c42b8c09040a)))))) (q (q (q (q (q (w 0x131466286150f56 0x142c2838b630966 0x894478828908ee 0x192c05f814117ae) (w 0x1b1c32d86bd0c82 0x4e4426845f0cae 0x4b43b381130276 0x234049885b0fda)) (q (w 0x8a2112c2211086 0x266c60481c9069a 0x331430a87ab0b46 0x2d8c25984c51b32) (w 0xa2423b850b0a0e 0x210c112830f11e2 0x50442d80930442 0x1af405f84ab011a))) (q (q (w 0x117c32b86c70cb6 0x1fb409d8139109a 0x132419040938226 0x1b4c36a869f0d1e) (w 0xbf42bc82d703c2 0xd343b4820517ae 0xefc28585071046 0x158442984110bda)) (q (w 0x17d410f85a30772 0x184463c85930b52 0x13141f08cc50c2a 0x5042ef8b630966) (w 0x1b5c320837d0012 0x117c32d86bd0732 0x211c25580bf0226 0x78642d85ff108a)))) (q (q (q (w 0x263429089df15d5 0x1314600883b0a5e 0x86c64888231a9e 0x2ad42b08c3b15ba) (w 0x23c40f084770bda 0x195c36380090282 0x4ec09c884d08be 0x186c42381130fda)) (q (w 0x786046885b0126 0x86e41d883116d5 0x1da40348725039e 0xdb41ac88f90492) (w 0x78419b833f173a 0x1b1c255808d0282 0x4e4426845f0cae 0x1d8c42381130276))) (q (q (w 0x1fb409680930c36 0x12bc2b5860483c3 0x20ec0e688f8843f 0x1da4101821f099a) (w 0xdb449283590492 0xd2c01181f904ae 0x7e6187885d108e 0x80e19d8335000d)) (q (w 0x11dc4c985ef0bd5 0x80c10fc3230e8a 0xc3c5eb868103f2 0x2fc255814110b6) (w 0x216a0fcc85d108e 0x87e42e84ab043e 0x131426682271075 0x21742f786050443))))) (q (q (q (q (w 0x1334453883a844b 0x14242838b63098a 0x8942f5822788ee 0x217405f885b043e) (w 0x886110885c843f 0x8845b5825b1075 0xc743a282270bd6 0x78442e81f9043e)) (q (w 0x1b1c049861b0ec6 0x195c43d86410d7a 0x50442d845f0cb6 0x4e4426812d0226) (w 0x2363f6808d0276 0x144c1db85391501 0xd7c36d8a7d0a1e 0x3334555409386b6))) (q (q (w 0x219c1b086db119a 0x200418c835b0bde 0x50442d85eb0126 0x219c0118afb0fda) (w 0x4fc16a8cf88127 0x11400f865103be 0x1a5432b8a2b011e 0xd6c1b0838112ae)) (q (w 0x2fc1a588010632 0x2642047c7a91032 0x156c456809507f6 0x2560e6835b0aae) (w 0x14bc40d8851011e 0x23c6d9874c811f 0x2d8c25984c51556 0x252047c0bf0956)))) (q (q (q (w 0xc644a140958a5e 0x1d340f0c0951002 0x12ac2628aab09aa 0x7820fcc81b10a2) (w 0x28ea0f0c81b10a2 0x20a4035872d0396 0x213420c841f080e 0x27c44c885d30a22)) (q (w 0x206c42881e109e6 0x23c361869d0912 0x219c255809308ee 0x216c2ef87ed011a) (w 0x14bc0a0802315f6 0xb6c00c81de8397 0xc743c880f31496 0x34a200cc045017e))) (q (q (w 0x2f5c5258605003a 0x93c3de401d808a 0x1fb400b806f109a 0x18f437482e083c3) (w 0x45428c81e10c76 0x2004526835f0ece 0x152c209801d0632 0x1d340e588430a8e)) (q (w 0x28ac02281f90032 0x193c34686c70dde 0x1b0c46c869d0cc2 0x24c23b8489011e) (w 0x50442d85df10ce 0x23425587ed0696 0x1ea440c802315f6 0x35ec4314019909e))))))) (q (q (q (q (q (q (w 0x1aa422584490e5a 0x45428c8c530c5e 0x1ea440c8a4d0ece 0x1c3200ec413109e) (w 0x353c414808f880a 0x16f42e186c91812 0xe6c3de862b0b82 0xc440ef82fd04e2)) (q (w 0x152c00e88010706 0xd2c42d85df0a8e 0x28ac0228819017e 0x2341ad83610282) (w 0xc3c3f6802315f6 0x33e40e08bfa8127 0x13d465680950bee 0x2343f680931086))) (q (q (w 0x206c428802315f6 0x24e187885b0032 0x1cb42e480770b95 0x164c6a781cf0b66) (w 0x186c30a8ae71336 0x1cb4203869080ef 0x263429089df1852 0x206c428852f00ee)) (q (w 0xfa407740778c36 0x27442a581431a5e 0x18ec0f580771086 0x1d9c3d5811518a6) (w 0xc4c40088ab06d6 0x24c3a683170636 0x236449086b30d8e 0x2fc1a584af0d7e)))) (q (q (q (w 0x6442787a91032 0x50451580450c36 0x2341af835b04be 0xc3c3f6802315f6) (w 0x131a03bc68d0c9e 0x16a462983b90822 0xdac55087670f56 0x1ea44288819149a)) (q (w 0xd6c12f881b109e 0x12ac6cc84c506be 0x6f41da81508127 0x33e43d5872d047a) (w 0x185441485f700d6 0xe6c3de85c31726 0x77c17e820104e2 0x20041c18311050e))) (q (q (w 0xd2c2ef8d990126 0x214440c80bf0956 0xd8451580451036 0xc3c1af835b04be) (w 0x10642aa4095898a 0x16a41dc89911852 0x185430885f70f56 0x131404a88430a5e)) (q (w 0x21440a0868d00ee 0x11dc30d80191036 0xd6c12f885b0902 0x8c57d808d06be) (w 0x30a203bc30f0fda 0xee44c88c09080e 0x17dc3d585a90b46 0x206c42886150c22))))) (q (q (q (q (w 0x2f3c203846e812b 0x169c1dc8a8b1812 0x206c42885a90b46 0x97c3d58cf90c2a) (w 0xe0c6a4835f06b6 0x25442180931002 0x1b0c5b184b3098a 0x6405f830f00ee)) (q (w 0x11dc0a08a2b0c36 0x97c1b0885b0902 0x2bec046835f06b6 0x1aa203bc7ed0046) (w 0x1d3420884c909a6 0x210c2d481cd0772 0x131404986151336 0x314c40d884f10a2))) (q (q (w 0x20641a588ab0ece 0xdac3d5833d0f52 0x20041af835b04be 0x30044e380728127) (w 0x215c6a78843040a 0x8f42d185a70abe 0x151c00e854a80e7 0x1cc30a84f51086)) (q (w 0x77c16c80f10e9a 0x1a343638bd71496 0x12bc36188d90c9e 0xcf431a86490126) (w 0x1d9c05987ab022a 0xe0440088ab06d6 0x2fc1a585df00ee 0x186c00c87a91032)))) (q (q (q (w 0x11dc0a08a2b008a 0xd8442d84810912 0x2341af835b04be 0x763f6802315f6) (w 0x255a039c0450ca1 0x21bc09f80bf0d72 0xcf43a6880119f2 0x18543d5830f0672)) (q (w 0x20641a581410e36 0x131400c87a910a2 0xd7c1ad825f06c2 0x1fb40118afb011a) (w 0x1bfc131884c80ef 0x2fb42c540938fda 0xf4c34840958b82 0xa745c7884d0e5a))) (q (q (w 0x2522059c7ed049e 0x20a424c85bf08a6 0x1cb403885110a2a 0x1da437f806900a6) (w 0x2341af881b10a2 0x3be3f6802315f6 0x3ba0e5c3c7171d 0x1dc06f40ef97e2)) (q (w 0x213440080170706 0x50412782771842 0x11dc1b08851017e 0x8dc14385ed0912) (w 0x3bc2b08b1d0f56 0xd6c12f885b0032 0x8c57d808d06be 0xab440041e18fda)))))) (q (q (q (q (q (w 0x81403486750e5a 0x50414381e10ed2 0x1eac42b824106c2 0x640778561163a) (w 0xd7c1ad825f10b6 0x1fb40118afb011a 0x10cc5df808283c3 0x1a4414872d08a6)) (q (w 0xc025805300e2 0x214425587690dfe 0x27343f6835f1036 0x2bec04680ef0ac2) (w 0x7860f0885b0046 0x7634e86610039 0x302403b85c317c1 0x7436184b316c6))) (q (q (w 0x784127884d002e 0x2c7423b84890f56 0x2fc07785610bda 0x97c42d801910be) (w 0x2bec046835f06b6 0xf2a03bc7ed0046 0x30242628b8f1a72 0x2fc2598b630776)) (q (w 0x2cc04a40ef84be 0x17b455a85611876 0x3ba04ac7ed10b6 0x25423b801d0d86) (w 0xc00280170dfe 0x97c00c885f10b6 0x2bec046835f06b6 0x1dc29c87ed0046)))) (q (q (q (w 0x21341278d0c803b 0x20a43f6885b0912 0x340403b40958a72 0x27145cd86148167) (w 0x168c059820d171e 0x17b455a85611876 0x14e4414801d012a 0xd6c1af825f00ee)) (q (w 0x2bec04684ab0fda 0x216c00c88510046 0x8142df88528033 0x9040298675168a) (w 0xd6c1af86ff06c2 0x1fb40a080711046 0x211c0118afb011a 0x9bc00c861b1022))) (q (q (w 0x1de2ce8422803b 0x1fb437f81d311b9 0x186c0118afb011a 0xa2c6a7826f0032) (w 0x6430d87fb003a 0x10cc01e83dc803b 0x16fc24084530106 0x1c44118b45189e)) (q (w 0x12c029800d055a 0x1bfc1b6836b0006 0x216c00e835b06be 0x2bec04684ab0fda) (w 0x186c40888470046 0x186c693826f0032 0x195c515401d8032 0x27944ab869503be))))) (q (q (q (q (w 0xdc442e87630632 0x216c2ef82d5163a 0x186c40780bf0696 0x170c56f403d86c2) (w 0x2ce0358823012b 0x6430d801d0ed2 0x19bc18a820681df 0x77c31d895705fa)) (q (w 0x232c5158045022a 0xa1c1c186950cae 0x12244268093002e 0xbcc1b885eb0ec6) (w 0xd2c0a085df05aa 0xd84407879d017e 0x2341af824f06b6 0x1da43f6802315f6))) (q (q (w 0x6430d87fb003a 0x31ea049c85b0aea 0x211c2e08093197e 0x2341af835b04be) (w 0x1da43f6802315f6 0x186c0778725003a 0xa3c2a440938032 0x248436383810706)) (q (w 0x1b0c35f88d90d3a 0x20ec1df84b313da 0x2edc5bb88231a9e 0x5442e185bd087a) (w 0xa7467c80311756 0x8c57d814103ea 0x2044422879d108e 0x1fec1ad8361101e)))) (q (q (q (w 0x1224426848108ee 0xd7c127885b0bda 0xc6469840318fda 0x1d8c08b885d1456) (w 0x31e41b8803d163a 0x122442680170062 0x24c2b088530bda 0x216c3fd80ef0e4a)) (q (w 0x6430d80bf0282 0xd7c127835b04be 0x1fb40118afb011a 0x86a018c01d0ed2) (w 0x2f945d883430392 0x186c0a0885b16ee 0x1c9446c86c702da 0x208c1df806b0966))) (q (q (w 0x11dc244884d023a 0x216c2b088530bda 0x1d8c12780bf0956 0x186c4238c7b149a) (w 0x97c1b5816d0032 0x2bec046835f06b6 0x743b487ed0046 0x31ec0b68ccb0062)) (q (w 0xd7c12f803106d6 0x211c00e876906b6 0x1fb404680190c36 0x2fc200cc02315f6) (w 0x216c59b85610a6e 0x12843a388dc803b 0x4ec09c884d1122 0x158424185eb11ea)))))))) (q (q (q (q (q (q (q (w 0x1da43f6885b166e 0xc600c85b5003a 0x25cc1af80530dfd 0xf600e87ed10b6) (w 0xc600c85b50062 0x2244250874719fd 0x1da409d8139109a 0xc430d801d007a)) (q (w 0x2cdc47a85eb0ac2 0x216c00c85b50906 0x31c437f40198fda 0x4dc1af885b1302) (w 0x763f680191776 0x31ec4268021047d 0x182c2f6817d0dbe 0x9dc13d82f30c12))) (q (q (w 0x14ec4b38b930aca 0x216c47a89e904be 0x2eec09b835f049e 0xe02018c7ed0032) (w 0x2f4400831701be 0xc4544403d8e9a 0x97c29d80230e7e 0x2eec09b835f13d2)) (q (w 0xc600e87ed0032 0x14ec1278c8d1099 0xc2046c7ed026e 0x2eec09b853b1426) (w 0xf2a018c7ed0032 0x5e40d481b31382 0x27a412f80310a76 0x645dd813706be)))) (q (q (q (w 0x72c63d40318fda 0x2e6425285610772 0x17b42f589d7156a 0x216c47a8967128e) (w 0x8c018873f049e 0x744f4825f0a76 0x645dd813706be 0x366401e40938fda)) (q (w 0x17842bb8ae281bf 0x1c94429883111a2 0x37c30d87450ff6 0x2eec29d8c4a81df) (w 0x4765448bba822f 0x1fec392829301dd 0x37c0d5861b0e4e 0x342c05a817919f2))) (q (q (w 0x4742de8d4f0b86 0xa408b8591163a 0x1224426817d15e2 0x24c23b824f10b6) (w 0x50457d83610b6a 0x14ec01180310e7e 0x741af89e904be 0x1fb400c8bbb026e)) (q (w 0x214c4188bea81bf 0x30244f640ef9046 0x1c9c077861b1b32 0x16f406f8b9d163e) (w 0x342c08e85c304ee 0x2bc40148591016a 0x1224426811702fa 0x14ec39f8093049e))))) (q (q (q (q (w 0x8c00e85b50062 0xd7c4f4825f0282 0x1fb400c8bbb026e 0x33e2049c85b11ea) (w 0x2c7404981bb161a 0xc439f8179022e 0x27a412f853b10b6 0x645dd813706be)) (q (w 0xc6011801d0fda 0x1d3401e84d510cd 0xe0435d8322807b 0x1d143fd885d017a) (w 0xf64a2803d0c36 0x17aa049c7b30fd9 0x27a442d89470db6 0xc400c8bbb0fda))) (q (q (w 0x24c046803c81bf 0xd7c57d81410dfe 0x2eec4f48361026e 0x742da87ed0032) (w 0x122423b80310046 0x5e2077c85b01be 0x3bc127873f036a 0x27a412f853b0046)) (q (w 0x645dd813706be 0x1b22077c01d0fda 0x1bfc029817d016a 0x4dc1af853b0282) (w 0x13343f680191776 0x742da803119da 0x2ee2077c0ef1a16 0x213401e836b02da)))) (q (q (q (w 0x3bc127808d1726 0x11dc24484811506 0x742da803101be 0x259c1af836104be) (w 0x2eec29d813713d2 0x216c3f68afb0032 0x124a00cc1410046 0xbe416d84950116)) (q (w 0x2f418e894f01e2 0x1b0c346864f09aa 0x1f8200ec8d90dde 0x292a011c8450c42) (w 0x133437840318d1a 0xfe26a803e807b 0x2b82045cb5d0ed1 0x6fc47c408d8b86))) (q (q (w 0x71c2ab40df962e 0x1da41d58b6881df 0x4760388c0e822f 0x1db20a0c29512b9) (w 0x161c18341519b0a 0xcb42ff8b491b4e 0x21c43f641cb8f6e 0x8545b641e18f6e)) (q (w 0x1edc19687ed06fe 0x10ac0f081bb039e 0xdac0e541eb8136 0x7e63db8bc9151a) (w 0x1fb43db8619057d 0x3643bf420783d6 0x8c451083090a9a 0x7e462d8ad1147e)))))) (q (q (q (q (q (w 0x81c1c5836d06d6 0x7843f6837f03d6 0x1edc19685ff1692 0x28fc165879681b3) (w 0x1edc19681f5041e 0x2c9c51441eb81b2 0x210c3db832d03d6 0x7ae06c87690756)) (q (w 0x7ac103cb5316c1 0x20243db832d0136 0x7ae06c87690756 0x1edc19682070135) (w 0x3643b483ab1012 0x83606c8bee840f 0x83418480d316c1 0x7ac10382190f2e))) (q (q (w 0xcb404d87690756 0x183a069c0d90f6e 0x167c1748bd3148a 0x5bc5f8832d05a6) (w 0x21945e580d301b2 0x2dd454641eb8f6e 0x17fc5a48b71040f 0x7ac1fe8865065a)) (q (w 0x34c06c816f17e2 0x2194103420d8f6e 0xa545d642078f6e 0xff41068d2b040e) (w 0x2f2c185809d03d6 0x5bc5f887b7065a 0x256a0f5c0d301b2 0x2ae412387b7065a)))) (q (q (q (w 0x1edc19683fd0396 0x15840f582130412 0x34c06c816f17e2 0xe4413c862c840f) (w 0x81c51f8ab105e6 0x34c06c816f17e2 0x34e3db832d03d6 0x562045c08b0135)) (q (w 0x22c12785b115a2 0x1fb406985ff1692 0x7e2045c7b7065a 0x2b4410483570716) (w 0x21c4196837f049e 0x2ab406981330f6e 0x10ac3f680490116 0x472024c0d90136))) (q (q (w 0x1d404d87690756 0x1243db8871036e 0x82415081f880eb 0x1edc196837f00ea) (w 0x75427c40758092 0x20c1fb886b111e 0x1642008bd10086 0x1bdc0e585f504f6)) (q (w 0x2ac410482f305a6 0xc06c85ff1692 0x2a340698075001e 0xcb415083970392) (w 0xde2021c0490f6e 0x10c301827d0496 0xa8454683970386 0x12406987b7065a))))) (q (q (q (q (w 0x36403a811700ea 0x1edc43287de8087 0x3643b483ab1086 0x2f4c25b85628093) (w 0x4f414a8b7318da 0xc2c02489110b82 0x2d2404d842b1796 0x3c3db832d0bfe)) (q (w 0x12602180d30016 0xeac4388b4d0135 0x12406c82150ed2 0x2d843f687b70086) (w 0x12410a87690756 0x10e04d80d90086 0x1b43c181b70e59 0x2f1403b404980e2))) (q (q (w 0x1d60e78a7680b3 0x1d404d842b18f9 0x7840dd87b7065a 0x10a03bc0430a02) (w 0x1dc546825f1142 0x1d45b6408b8f6e 0x22c04d842b0376 0x71c5688379065a)) (q (w 0x78403b8a8d05ce 0x1d63db80430a02 0x176a02cc5b900b1 0x154c3bf83791342) (w 0x10c5e8871b14f2 0x2a3428081e1038e 0xc24183802700ee 0x26e3db832d00ea)))) (q (q (q (w 0xa042e8800b04a5 0x7e40e585bd05e6 0x10c04d85a7157e 0x2a3428081e10376) (w 0xc24183802700ee 0x26e3db832d00ea 0x26c0f9808b1451 0x1dc546807500b2)) (q (w 0x10e3db832d0086 0x1d0202cc5f50af9 0x238a03acd8f153e 0x24dc3b44077837e) (w 0x121c16685ec8117 0x34e14d8b6c8137 0x36614e862b1755 0x17ea08bc0c515c9))) (q (q (w 0xc644ab411d853e 0x5665d5889c827b 0x354a0b7c5c30ed1 0x72e2e785cb0882) (w 0x31cc0f0cb171509 0x7e6240885a83d7 0x81e17e88d30965 0x8263e680bf0ef5)) (q (w 0x1a543638b3d0705 0x83e54c8aa0841b 0x1c72109c27d0ed1 0x2d2c3af87f50336) (w 0x1ff422087f08433 0x87e14f830c8437 0x12b45b18ba50411 0x82625686c5095e))))))) (q (q (q (q (q (q (w 0x2b32110c12d17f5 0x216a112ccdd08d2 0x26442ac4227858a 0x8c6297882d0453) (w 0xcc211fcc9510b5 0x261422e8bb708da 0x360a120c8db0652 0x13d4658424b922a)) (q (w 0x1dc45c186aa84a7 0x95e004800f0026 0x1fec3e7895110b9 0x97e29a8c5084b7) (w 0x98e08782ed0215 0x2120ffcb1303fd 0x62138c2ad1386 0x6143f742798576))) (q (q (w 0x31943b442898eb2 0xa3e3e08b6f0e26 0xa4e3e0818f0e1d 0x18ac0388be10ed1) (w 0xaf62e68384853f 0x152444284cb1a5d 0xd7416288f8857f 0xb1400c42cb86b6)) (q (w 0x67c39c42d390b6 0x1d7a16ac72f0e82 0x20b44c842d9832e 0x864549889a85b7) (w 0xdac6a8421982fe 0xb9e1b58b0e85c3 0x161a149c2930ed5 0x6442d82d302b2)))) (q (q (q (w 0x56648b89370506 0x2a92174c0c702e9 0x34442d42f38086 0x10ac179853901a3) (w 0xc1e24b810a85e7 0x216a184c46b16f1 0x1274183430b8906 0xc362dd8ade860f)) (q (w 0x100a189c9fd0ed1 0x1fb218dc3c9006e 0xc8e42d80190592 0xfc2196c8750505) (w 0x12ec193849b0812 0xc9e29e800f1236 0x14c437583050ab5 0x1de40c28760860b))) (q (q (w 0x61435543318fee 0x20b445a43378f1e 0x25dc35543438a5e 0xae60fa82b8869b) (w 0x225a1bcc49f142d 0x113c2ab415d82ba 0x11f4157437f8ab2 0xe0629b83b309b6)) (q (w 0x252a1c5c3ef055d 0x16425d4399879e 0x16629b8a970772 0x2e521cdc1af175d) (w 0x2c441ca43ab8a7e 0x1d044448840876b 0x71412043c78f92 0xdbc06f83568483))))) (q (q (q (q (w 0x155c4ef898c81bf 0xf2e0968a4c86af 0x334429084351321 0x109c2ac43cf8a5e) (w 0xf860ab811087bf 0xf8e1df84cd0961 0x1fb21c3c4d5070d 0x1b1c44a43e58696)) (q (w 0xfa632d86570d7a 0x4721f7c1cd0f69 0xfc663389110582 0xeb43b782f319dd) (w 0x10c3f7893f1362 0xbcc1278aa485e7 0x8542e0885b0e26 0xbce02187af0946))) (q (q (w 0xa745be82c10031 0x216c02187af052e 0x10c3d7891105e6 0x1ce039816a85e7) (w 0x26421fecc7110b5 0xeac39944019912 0x3622201c96f134e 0xdf416a874119aa)) (q (w 0x102659b885a85ab 0xe5417782ad14c5 0x1cc4177c17f0726 0x1ce40bf85370806) (w 0x2eca20ac74105aa 0x17e423e84a11546 0xdd463a88c71506 0x100c021841506ee)))) (q (q (q (w 0xb5439c817f0a6e 0xdd44638c74882b 0x105417783770db6 0x5fc29b84030e62) (w 0xbbe3a082d50e72 0x17ac04e82c51349 0x10c3a1848318be 0xb16293861f0a6e)) (q (w 0x2a8c2f58bc71349 0x10c162861f0906 0x1ce40bf82ef0a6e 0x298c1ca42c585aa) (w 0xb141a3817f118e 0x14dc20187310086 0x1d0416a873902fe 0xb141b7861c858b))) (q (q (w 0x31ca162c2d50e72 0xb5439c82c5182a 0x269c4878732858b 0x14dc1628d8f12ee) (w 0x2102162c74102fe 0xf1a177c72b10c2 0x2d5c41c883d0b2a 0x110c4f643c79082)) (q (w 0x17b442d4403877e 0x14c427082ae882b 0x2b2416889bc883f 0x109e44e885a8847) (w 0x10d600580050032 0x216a224c1c70441 0x138c1a1444b95ae 0x113e25585311b5e)))))) (q (q (q (q (q (w 0x30bc58382890685 0x11760bf833101c6 0x5fc22e87710685 0x2c1c61780e30662) (w 0x117e5db823088bb 0x38c198817f0ee2 0x30bc583845d09da 0x119c144845e88cf)) (q (w 0xcc40bf845d09da 0xa265838c2f01c6 0x86c3b482b102b1 0x1f0405f868716de) (w 0x2a9416980190592 0x1fbc3b7806b0e26 0x2df210dc7f10fee 0x1c4c49b8159053a))) (q (q (w 0xb4c5b7806b0ed2 0x1fc43fb87ef0ede 0x1dbc10d81190faa 0x18ac144853916ce) (w 0x1fd429b87f30eae 0x2e1469e41198a5e 0xb1c2b785a301d2 0x92410e421b8c56)) (q (w 0x6407482c918ee 0x72c1438d3d05a6 0x18345198d4f0b26 0x1b7410d86eb1472) (w 0x179c23b8509170e 0x14bc68582bb0c56 0x16d429d8bbb017e 0xb4c29c8afb0a6e)))) (q (q (q (w 0x72e00c87ed0592 0x2e1410b813b1099 0x85e124862b050a 0x28cc074821b9a7a) (w 0x1fb416982cd0c56 0xac60e585730032 0x72c1588609058d 0x72e29b862b0a72)) (q (w 0x8b410dc21b1875 0x1b0425883bb0b1e 0x2bec05f8a4b0d16 0xaec169862b1776) (w 0xc3c29d85b50032 0xb2416685370c1e 0x640e585e30fda 0x36843b4422d898a))) (q (q (w 0x168c61d8bbb042e 0x1fb416682d3045a 0x14e429d80190396 0x46e0a1811a842f) (w 0xb4c10b823b0435 0x72c2f187ed059a 0x2ec40b941438032 0xa7c5dd41cb82fe)) (q (w 0x85e29c8cf10a76 0x302410dc61b10a5 0x1da2116ccf1077e 0x11046a78071043e) (w 0x34f210fc9ed087a 0x72e0b981cb0536 0x20541a082170c29 0x72c10f84c5099e))))) (q (q (q (q (w 0x2bec05f852f1a16 0x8b4678853b1776 0xb242da81430a72 0x72e29b80190fda) (w 0x1cb418883670419 0x195c384871f0e2a 0x28ac03581190e0a 0x353c089812d0d02)) (q (w 0x99414b8299192a 0x34f41248281052a 0x18ac26286eb01d2 0x342c1de81cb0576) (w 0x2fc29c8cf10a5e 0x14dc16485b515f6 0x643f682d31776 0x2e14074420d8a76))) (q (q (w 0x353c03885710ed2 0x282421e84410226 0x342c315820d13da 0x2eec57d80bf0a5e) (w 0xb4c1168cf10a76 0xb242da81430a72 0x72c29b80190fda 0x2a6c14a816c8287)) (q (w 0x5cc0c688151a7a 0x2eec685814302fe 0x1fb4169853b0a5e 0x72e315875c8287) (w 0x2a6a106c2d50e71 0xa5c18142178542 0x1daa10fc62b053a 0x62c38142659612)))) (q (q (q (w 0x63c39842998e0e 0x264a14cc2990342 0x1b0c37c8db3145a 0xa7e42d82c910f2) (w 0x1cb2158cc1d10b1 0xb0442d42c78c36 0xb262f3885a8583 0x216a16ac5eb10b5)) (q (w 0x177c245433188fa 0xef6244885a86cf 0x216a22ec5e510b5 0xb3442d445f8bea) (w 0x119e32f885a859b 0x216a234c97310b5 0x278c42d446b93ba 0x11f6507885a88df))) (q (q (w 0x216a240c79f10b5 0xb3c42d448390d2 0x121e59c885a859f 0x216a244cb1d10b5) (w 0x2c6442d448b9552 0x12465c0885a891b 0x216a249cb9310b5 0x224442d449996ee)) (q (w 0x127e564885a8937 0x216a17fc2ff10b5 0xfcc42d44a1966a 0x128e644885a87e7) (w 0x216a256c78110b5 0x28c42d44b78c4e 0x7560ea885a8147 0x216a1ecc3d910b5))))))))) (q (q (q (q (q (q (q (q (w 0x26dc42d44bf9942 0x132e3ca885a8993 0x216a218c43110b5 0x9a442d42118422) (w 0x1346484885a84d3 0x216a269c8f310b5 0x2b3c42d446588ca 0xb2e165885a89b7)) (q (w 0x216a04dc09b10b5 0xb9c42d42e185c2 0x16602c885a85cf 0x216a21fc43f10b5) (w 0xde442d44f79392 0xe061c0885a86f3 0x216a1f8c3f110b5 0x108c42d44018802))) (q (q (w 0x13e66a5885a8847 0x216a08cc11910b5 0x212c38941438286 0xb6e16d8cd68a03) (w 0x12362468d5d06b9 0x2fc42b084230931 0x14fc17082ff091a 0x156a17fc04315e6)) (q (w 0x1bac5ef85570802 0x108e29f81bb09c2 0x79c205852d128d 0xad44b384690616) (w 0xe0404d8af30a7e 0x242c0d68bf10ac2 0x23417f853f0846 0xc2c5cc41ad826e)))) (q (q (q (w 0xbfe0098434856b 0x14fc17f887d0569 0x2aba17fc13715e6 0x2bcc185894702a6) (w 0x297c29f8179035a 0xbfc127835d06be 0x5fc5ea41ad826e 0x108e537881485ff)) (q (w 0x1df2281c9a70b01 0x1e1a289c763030e 0x1466601813112ee 0x1dac68a87350e1e) (w 0x146e0c38199033a 0x2d44b581cd0f8d 0x6ec0da8af88a8b 0xe6e091839a8a9b))) (q (q (w 0x2fd22a8c15500fd 0x15c5fa455392de 0x2bd20bac1750102 0x2fd40bd455f9806) (w 0x15ae0f787be8ac7 0x5fc29a85590832 0x1c3c23182308adb 0x1dac0c081830e6a)) (q (w 0x5fc3e187cb0ada 0x504181456d8ea6 0x34f458982a11346 0x1dac28c856f8c56) (w 0x6740c387350e1e 0x1f2c2b687c90332 0x14622b6c75302fe 0x1f2c2b7851982fe))))) (q (q (q (q (w 0x1ecc3df456f82fe 0x1cd40cc87c90ae3 0x97a2b7c7530ade 0x67439a87c913e2) (w 0x1f2c2b7870f032a 0x6562b687530f86 0x1f24387852f19ad 0x6040c381830e6a)) (q (w 0x1f0c3e581950ed6 0x146c3e441958ea6 0xb6a0cec75302fe 0x67228dc7c30f96) (w 0x21ac1a1456d8ae2 0x1c3c0bf87c30f96 0x8c40c087350306 0x60c38787cb032a))) (q (q (w 0x6743e181810e6a 0x15b43b5875302fe 0x1f0c29a82da8307 0x6143b581970e6a) (w 0x67c3e4819b0e1e 0x1f2c3a981830f82 0x27c41f0855c8307 0x1f0458b8bf8830b)) (q (w 0x5fc0848bf51ace 0x359c3e041958306 0x2b40a48bf902ea 0x18402b8185032a) (w 0x1f0c3e58081010a 0x359a0bac18302fe 0xe3c3c387c105d2 0x5fc0aa81490152)))) (q (q (q (w 0x1f020c2c18300ae 0x4245fa8d67072e 0x60c02b817f030a 0x356c5db407b80f6) (w 0x1f2c212807b13e2 0x1ee0c1817f0f86 0x2fd20c2c37517f1 0x6143e08d67023e)) (q (w 0x444084886b0a9e 0x60c0bf87c30f96 0x359c2af8a14823f 0x47c0568bf90f82) (w 0x5d403d807f14ea 0x60c0bf87c30f96 0x2c6c52a816480f7 0x1f2c19a833b17f2))) (q (q (w 0x40c0c1817f0f86 0x27fc6b3411f820e 0x8cc17584fe82eb 0x14ac495808702ca) (w 0x1f0c3e58225176e 0x5d41db818302fe 0x1f0403d81070206 0x6160bd8d66820f)) (q (w 0x1f0c3e5810713e2 0x1f0403d810302fe 0x1844f88174820f 0x1f0c3e587c1020e) (w 0x41e03d81030306 0x41c591805f023d 0x1e1a083c07b0306 0x42c054814905d2)))))) (q (q (q (q (q (w 0x15c083817f17ea 0x29d46b3411f8306 0x17c59187c1023e 0x1ec0c187c30f96) (w 0x13fc119807e823f 0x14a4495816505d6 0x5fc3e187cb044a 0x154c6b341498306)) (q (w 0x47c0c1837d0292 0x1fa0a4c07b01ee 0x5fc19a807f97f2 0x6564098bf482eb) (w 0x5240408bb71ace 0x1f0c3e581750f82 0x47c03d818302fe 0x2045db818480f7))) (q (q (w 0x2bc08f87c30f96 0x41c0bf807b0216 0x1fc3e041498306 0x47c03d82630292) (w 0x5e203dc17f020e 0x1f046b3807f95ea 0xbc0c1817f1636 0x41e28d807b0072)) (q (w 0xec3e58a8b0305 0xe3a08fc7c300f6 0x5fc056810517f2 0x2c8c1c741058306) (w 0x47c0b2805f00f2 0x14646b387c1020a 0x5fc03d851b020e 0x2fd408440798306)))) (q (q (q (w 0x2ff466c8813046a 0x5fc1c98b1b1606 0x1f2203dc0790306 0x260c3b581911992) (w 0xddc0b2826700c6 0x1f0c3e5807b1646 0x1e4387818302fe 0x13b4447856a80f7)) (q (w 0x69c3e4825f0ab2 0x1f2c03d87c10526 0x1ee03c870f02fe 0x24c41fd81950215) (w 0x69c3e48afd09e6 0x1f0c3e587c10526 0x1e4387818302fe 0x1dc3d6410580f6))) (q (q (w 0x11cc1fd81111646 0x1c3c082818302fe 0x1f2c3e1886b00f2 0x41e3e2807b0842) (w 0xfec08888871645 0x5fc08380ab08e2 0x21ac08280790306 0x1ec21087cb0f86)) (q (w 0x47e60a876a820f 0x1c3c0c187c90322 0x1f0c3e581070f72 0x41403d80790306) (w 0x52629583ee820f 0x1daa03fca5d00fd 0x5243e48191016e 0x60c03d8105020e))))) (q (q (q (q (w 0x1e438787cb0f86 0x1f240c8876b0ac6 0x1ec08281070292 0x60c0bf87c30f96) (w 0x158a03dc0790e1e 0x60c0bf881302fe 0x287205bc07904ca 0x2bc3e587c3118a)) (q (w 0x41605b818300f6 0x231408288b115f9 0x2bc0bf87c30f96 0x1ee05b818300f6) (w 0x1f240c8807f0ed5 0x1e438780b700f6 0x13fa03cc18302fe 0x5fc58b88e31606))) (q (q (w 0x64c68a407b8306 0x34f403d87c10f92 0x1e603c852f00f2 0x1f040c5839b0ed5) (w 0x1ee0c180790e6a 0x1f2c03d84490f7d 0xb2203dc1830f86 0x47c3e0407f88ee)) (q (w 0x60c3e481a5031a 0x2fea03cc0790e6a 0x1ec03c40b78246 0x1ee0e28cb280f3) (w 0x2edc24b886b178d 0x1f2c3e1852f00f6 0x7142978da50f7e 0x71c26c80ee820b)))) (q (q (q (w 0x14ac22a832881df 0x3be0e380ef15fa 0x29c205bc1af016d 0x31344ea410796b2) (w 0x2c241cd876b020a 0x4161cd876b020a 0x70c08fc36f0595 0x5d60f5889a8293)) (q (w 0x240078b411011 0x80c01781108307 0xcd419d800c830b 0x1e5c0c88014832b) (w 0x8cc176800c8337 0x1e3a0cec3950726 0x14fc1d5896f134e 0x6be0d282d8834f))) (q (q (w 0x8340d78c0d0fe9 0x71e6c78776835f 0x269c4bb890f0f2d 0x27425641eb8a7e) (w 0x27616784090146 0x422118c4510de5 0x365c1794035806a 0x4cc4608b508467)) (q (w 0x186c423413391fe 0x996586830084bf 0x7ec0fb825f0f55 0xdbc1ca41f783fa) (w 0x7f65a0879683f7 0x26b212fc4530865 0x7e41dc42938ab6 0x14e4318894b13c2))))))) (q (q (q (q (q (q (w 0xb3e0fb85bf0746 0xe0a12fc1f704bd 0x7e446242d98f76 0x2a52174c1f70746) (w 0xba42198505080e 0xa429c80e50746 0x7dc191809f01d6 0xbce03482c685d7)) (q (w 0x1da4180cbbb1a4e 0xede0fc84528687 0x14e428884071641 0x47e0fb811e87c3) (w 0x47c10788a30921 0x10cc1fc83f70222 0xf842828a8b0a4e 0x1262107c1f70746))) (q (q (w 0x282c15b89a51336 0xade04f80f701f2 0x83c09689a50031 0x8645428175056e) (w 0xbac010800301ca 0xa42b085bb0b86 0x2b7c2df809f01d6 0xeda0bac17f0646)) (q (w 0x25b2107c1f70746 0x12740c2c111030a 0x61210cc1f7092e 0x5cc5dd418583ee) (w 0x642d78a0b056f 0x5fc0af81850206 0x27c07580e50042 0x1c11b831a87c3)))) (q (q (q (w 0xf8405680f9046f 0x310413382190772 0x2142858505080e 0x5d410784330102) (w 0xc07283a302fe 0x27c07580290042 0x2b7c2e185bb05d6 0x8da0bac1f70646)) (q (w 0x310413383b9015a 0x10cc0408085080e 0xe8c24e80f908a6 0x7dc01080290006) (w 0x21413381848433 0x186c12d41858102 0x642d78a0b1002 0xd84361869d0706))) (q (q (w 0x40c54c815f095e 0x101c6208287098a 0x2140c2850b0a0a 0x86410784330102) (w 0x16d423b83a3016a 0xa4010800301ca 0x16ec2e1809f01d6 0x7dc0ba832315be)) (q (w 0xd740f98b2e8103 0x184418d87ed0b56 0x640fc845d0772 0x142c20381f70746) (w 0x16ec00184330612 0x6f41db85bf0b86 0x2040e480fd01f6 0xa401080e50746))))) (q (q (q (q (w 0xc8c56f809f01d6 0x170c1a1402183ee 0x1c9422682c68103 0x20456f4085889a) (w 0x1a4a010c0210103 0xc2c01041758336 0x16ec4a686308043 0x2314622418583ee)) (q (w 0x7dc29e83a308f6 0x8a20f9c4b9096a 0xe8c07381b51262 0x1ffa107c1f7013e) (w 0x188439c87c1003a 0xa3412d8d3f0c36 0x1b0c652817f0d3a 0x142c1928367136a))) (q (q (w 0x125c56984af0a0a 0x1da42dd8c45098a 0x31c60d86310866 0x7cc2da820f0052) (w 0x27c23b83a3016a 0x7dc17480210a82 0x2a3c577401d8646 0x7468541f395fe)) (q (w 0x86621e88e6841f 0x2052114c631095e 0x8de23b85b514da 0x8dc25a84b90905) (w 0xaec17c868b0d82 0x8de10780b50032 0x27c06d840d0f0d 0x8a212dc3230042)))) (q (q (q (w 0x96c2da80e7099e 0x11dc05a82370e6a 0xc8c0108541013e 0x612114c5bb041e) (w 0x27c1d180e703f2 0x8de19180210a82 0xc9c3c383170e65 0x36c25a84b90c22)) (q (w 0x8a41878af9046e 0x8a61918021013e 0x8a4010840d01a9 0x29b410c8630846f) (w 0x8dc2da80e7099e 0x11dc11487390f82 0xc8c0108541013e 0x19ca10cc5bb041e))) (q (q (w 0x1e1c3518769040a 0x35417888fd10fa 0x27c1d180b50d4e 0x12d401080db0646) (w 0xb3a06ac219081a 0xc8c0738029004e 0x2342114c0d5013e 0x215c400874d040a)) (q (w 0xc5c15e42378fa6 0x186c3e787450ff6 0x114c14682371a9a 0x7dc21e83a303f2) (w 0x58c1a7801884b7 0x7cc49181d90132 0xa0c5c2807d0572 0x1da449f8285199e)))))) (q (q (q (q (q (w 0x150405a843904b6 0x9c282820f003a 0x27c07380290042 0x2d4428582190452) (w 0x1fea03ec32301aa 0x186c40a82bb12aa 0x26600c8d4f15f6 0x35604c8bcf046d)) (q (w 0x2d403e85c30ed2 0x1f619182190452 0x29b20b1c27905f1 0x205404284cf11ce) (w 0x16d46858d4f15f6 0x5e40db81f9030a 0x11dc1d180e70a16 0xc8c00e8541013e))) (q (q (w 0x1f6185802100fa 0x1b3c0f289650f15 0x31c20683a31666 0x1f6010807d013e) (w 0x8404f80c7048d 0x61604f8246810b 0x16d45b48db10c39 0x2d4042818501b6)) (q (w 0x1f40108541003a 0x2cec36483c6810b 0x292443583f90c1a 0x16d401480c70866) (w 0x1bfc18584bf08ba 0x144400e80b5010a 0x1da42dd80210a82 0x1f45a285bf0b86)))) (q (q (q (w 0xa60fb83230746 0x215417786470da1 0x145c36488e5099a 0x1fd2042c5b50a22) (w 0x2d5c439883d05ee 0xa3430880850f92 0x3f407d82bb08ba 0x39c1ce81b30362)) (q (w 0x5e400e809f016a 0x1da42dd80210a82 0x1f45a285bf0b86 0xa400183230746) (w 0x763f6830b03ee 0x84014c1370fd9 0x6a4409401d803a 0x2162a089ae80fb))) (q (q (w 0x740bf802902f1 0x3200ec0210a82 0x860fb8147162e 0x14f4206812b0a29) (w 0x10c00180eb003a 0x39e5818b6c813f 0x56c1ba8377001a 0x3c43f805d037e)) (q (w 0xab459240fd83ee 0xdd41bb800d01fa 0x174095815b13d6 0x3e4081810110fe) (w 0x3840df80eb001e 0x7dc04f80430006 0x3ae11a839680bb 0xc07080ff037e))))) (q (q (q (q (w 0x7dc1c640f98086 0x3fc07c89ef01fb 0x3e6021800301c2 0x3e4088805b0329) (w 0x10c00180e1037e 0x2db202dc1f700ba 0x6fc1c782951b52 0x3406e80d281f3)) (q (w 0x27c0df838f01f2 0x38402d80ad01ee 0x3de0fb80430006 0x38404f81bf01cd) (w 0x3dc07e80430006 0x3dc07e815512c6 0x3840df805b01ea 0x2db202dc0430006))) (q (q (w 0xe4117823504fa 0x3f40a581950222 0x7dc02781bf06ee 0x374069838e81cf) (w 0x27ba069c1bf0676 0x10c10e8295032a 0x34c5b681f70006 0x16c027809f01ce)) (q (w 0x10c00180e100ba 0x3d60fb8240809f 0x39c0698021009d 0x38404f805d00b6) (w 0x1fb2010c0430006 0x7dc1dc404f85a6 0x1760fb887e80b7 0x231204fc1f71151)))) (q (q (q (w 0x7dc4c240d383ee 0x3de0fb846081cf 0x4207cc1f71319 0x7dc006401183ee) (w 0x1e0fb8006801b 0x2a5a07ec1f715a9 0x7dc43540ff83ee 0x40e0fb8a8a8203)) (q (w 0x2d120a5c1f71531 0x7dc074415583ee 0x6160fb8b7281d3 0x2eda0dbc1f716e1) (w 0x7dc3ec41d983ee 0x83e0fb8aca83e7 0x317a10cc1f71855 0x7dc256421d83ee))) (q (q (w 0x8be0fb891e8453 0x8fa11ac1f718f5 0x7dc1ec423f83ee 0x96e0fb89908483) (w 0xce2133c1f715f9 0x7dc181428383ee 0xae60fb866a850b 0x2aa15ec1f70649)) (q (w 0x7dc19440ab83ee 0xb3e0fb8430858f 0x25f2174c1f71ad1 0x7dc22942eb83ee) (w 0xbc60fb8bfa85df 0x92a101c1f70405 0x7dc165424b83ee 0x8860fb82208597)))))))) (q (q (q (q (q (w 0x472112c1f70449 0x7dc21b411d83ee 0xc260fb83b48607 0x37a02cc1f700b1) (w 0x7dc1bf40df83ee 0xb960fb82e48637 0xd5a192c1f7079d 0x7dc0ac432783ee)) (q (w 0xb6e0fb82da82b3 0x87a194c1f7089d 0x7dc370421f83ee 0xd0e0fb84008673) (w 0x11221abc1f707e1 0x7dc03d436783ee 0x3be0fb80ee80f7 0x41a05bc1f7016d))) (q (q (w 0x7dc0a4410783ee 0x6560fb81948293 0x2720cec1f70339 0x7dc4bc409d83ee) (w 0x294c00e84c083ef 0xe3630d881886ff 0x57a1cec0ff06fd 0x203a1dac103024e)) (q (w 0x50c316438d871a 0xee65688018876f 0x2fa21e3c52d1191 0x14c407a437186e2) (w 0xa5e14b827c879f 0x20021eccd210ed1 0x206c0c5874b06ce 0x3d414c436782ce)))) (q (q (q (w 0x240a1f0c9ad185e 0x6243b743ef81b6 0xa6614c87390e26 0xfc63b88cc70e75) (w 0x39a0c1c0130305 0x48c17843f793be 0x62c3b388430f06 0x5fc40d8197034a)) (q (w 0x210c1b387ec8247 0x200460a8783031a 0x201c3f641238246 0x5fc091874b032f) (w 0x210c07a872c8247 0x1e0c3a5818d0312 0x19040b140f59036 0xd9e09d87ec82c7))) (q (q (w 0x130c05083d503ce 0x240400c830b0452 0x6cc44c43d58a6e 0x85e0e482168803) (w 0x4321ccc5bf0731 0x138c0e08d030472 0x28400c44218152 0xb6e29782da8143)) (q (w 0x872181c5bf0605 0x13cc133421d818a 0x10960e081070636 0x117c0ec80d308e5) (w 0x339c2ad89b318c2 0x10c60e684f5067e 0x2122c38d0489 0xe341d44001871a))))) (q (q (q (q (w 0x10de1c686668753 0x24e221cc38d0c65 0xe343284449871a 0x77e1c681de889b) (w 0x131a171c38d05c5 0xe3415f444f871a 0x1ce1c68072857f 0x17bc3688a0505a9)) (q (w 0x1d60b3807485ab 0x820b3c53709ed 0x1d40e340218016 0x71e02189a480eb) (w 0x3ba097c12f14b5 0x10c2a240ef8a62 0xd1e0218346871b 0x4ca18dc5330635))) (q (q (w 0x14dc15a41338086 0x8ae2e3822a856b 0x1452125c5390495 0x28aa228c24d003a) (w 0x202229c0bf11aa 0x206206853908a2 0x11465ad81010865 0x11446588d451281)) (q (w 0xfd41d882ef0a22 0x16fc234800307ba 0x14540fc825f02aa 0x3c20680810a72) (w 0xa1c04c823688ab 0x70c0de80830f8e 0x352041c17f00ae 0x14b44168cf50f8e)))) (q (q (q (w 0x1da422a817f0106 0x1144191809503a6 0xbbc00e824d0a22 0xc1ee83f50762) (w 0x97c0aa85bf08d2 0x20429c851503f2 0x2da2040c00f081a 0x20e066876d0322)) (q (w 0x87a040c3670101 0x360404ac159009e 0x1fb41ec862b1036 0x26629c88290a76) (w 0x143a06ac2150659 0x26c04e41558616 0x22fc0178a7a837b 0x40c093872d03aa))) (q (w 0x138c4218be30322 0x8a40b389d300ba 0x1e0c0bf881b0616 0x3d629b80f50e9a) (w 0x70e41a8d990805 0x74e41a874d017a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(12,178),(14,14161666199),(16,869281600038428811),(17,1523813),(20,1302683),(24,15975272211790069907487),(26,55616823422429918951276679),(30,36574286124867380379582496),(31,460550267830307604527801688089),(32,941344690761965702),(33,1581239),(35,747805852612901954708832616486),(36,869283247090688047),(39,181),(40,58337496888945382551404692),(44,75264155635162102235726018),(45,116561924391106),(46,977399330331181209),(50,544755279439118145865691332752),(57,5800912757965985043332850650333190),(58,1008893188419813409),(59,869290946961055897),(60,12214255649),(61,8302034751046850683025),(62,999886538988003467),(63,16376414291),(64,1695883),(65,1008908581716754465),(66,113810192195723),(68,708186330525489717430808944659),(69,1071959527262396462),(70,14430101679),(71,12323339334091253866566),(73,15101075615),(74,8781654588467828875409),(75,14362001441),(76,1826940),(77,124259243876499),(78,124259243868342),(79,1013430875457847450),(80,1269907),(81,15167873171),(85,8892344075502973329561),(88,1071953479679926318),(89,96214381223953),(91,123708078547101),(102,12483428368),(104,122058341539918),(105,1013426478418354370),(106,1072128013630626405495788208160),(107,12483526684),(108,1004398935513636999),(110,869298093518168209),(111,7121285483449277431961),(113,864778000343892001),(114,963870386419859607),(115,1013429227600052418),(116,98968060395688),(117,869295894494969993),(119,8302003220901657059485),(122,7932811602908865855521),(123,1085491219483205826),(124,1121520016837673154),(126,9187564032779678744770),(127,1121515618656944322),(128,121510599205058),(129,121509458231453),(130,123707273224246),(131,68010268680582950104072349),(139,64986551913254707258335368),(140,1004408280624365632),(141,282278439581799577845237981194),(142,1085466478256726191),(143,869297543158407322),(145,8321769497),(151,7084391982655930638369),(152,87971601784979),(153,8191318245162720944267),(158,36572404390318332344270870),(160,1071962825931727008),(161,2040031),(163,106114483200145),(164,869297542957056145),(165,1121515617918664857),(166,122608097271953),(167,842258352268427370),(168,7121222423158956630046),(170,122060556394650),(172,8781523980229606236305),(174,279803768576604373966018437152),(177,231450956193814),(179,14497276054),(182,869293696008708268),(183,16040714286),(184,869295894763405457),(185,123158187483167),(186,67705675727151245697269793),(193,1008913531800895521),(194,58640023505268317957251218),(202,869296444452053131),(203,1310879),(205,67705232996282978609143839),(206,7121289983750571204747),(209,1008911879848984609),(211,64986847074673984699244608),(214,118210050777247),(215,1008911880117485601),(219,869293696008708231),(222,124259243835539),(225,4340812026433901100553566404395025),(227,869296994677686418),(229,1004408832326492333),(233,4340812026433901100553567947980817),(234,14765711562),(236,1013426478418247825),(239,34456525915544701768908806),(240,67706967156870089911959585),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,1008924524769697888),(246,873791246241448070),(247,120959836577951),(248,873797843311214726),(249,1013431426220679362),(251,1013431426757615810),(252,1745107),(253,869297544232173725),(254,67706930159792552986853409),(255,7195099482442398113937),(257,869296444452053127),(259,26297162157928486757777430),(260,846820507706706249576388157522),(261,792729753094529159),(262,1008911879848075288),(263,121510599155912),(264,132507191697589),(265,96768433111086),(267,1121502421832638609),(268,71938207561566033504755880),(269,15436062822),(270,67103537417881881115041939),(271,1004401684829823121),(272,1013416581336924317),(274,75263934305749616066535569),(275,12550840499),(276,14429667478),(277,13577668391508072071215),(278,126457662332999),(279,75263934301253165546471581),(280,132507124752589),(281,127008559784000),(282,98967590625448),(285,136905573990569),(287,846779546028277914),(288,1040450275608527052),(290,264949393471234821048244518918),(291,102264380407942),(293,75264524615078473390162114),(296,95669055742090),(297,9187491972433707212945),(298,102266259726474),(299,878288799226003489),(301,123709890822338),(302,1013428676904345745),(305,7969808679346279465096),(306,68010010295535137878188065),(307,1013431425616593053),(308,1121528813870391469),(309,7674696811761380761736),(310,15906611389),(312,524949448326766583789735116945),(313,11142342363015744405542),(314,122060556353675),(316,51),(319,54408192786752015330115617),(321,1121498023584948377),(322,1071955679106138280),(324,105563720744993),(326,1080969473349263407),(327,589321725463862083761687937040),(329,549710667111678345793808564257),(331,788225053955506321),(332,864778000075456545),(335,463044887513483506840194244633),(340,127007553347719),(341,1085498367651061968),(343,69521425955105635693084872),(344,1117024664419123305),(345,1085495067438227601),(346,118211325673610),(347,123158188507169),(348,75264413790486196592697516),(350,8302025741648572702865),(351,67797767440828522424378891775988981789),(352,12282405043),(354,1008924524231794712),(355,8302003221452083970208),(356,16376414418),(357,869298094726185114),(358,12550824083),(359,1013430875458117777),(360,968389930576674995),(361,1532085),(362,13024347136285880016918),(364,96722920790031218923503648),(365,123708078497937),(368,106115422920858),(369,20106885910746344471045829746059583510),(370,869298094189404320),(371,106115422920874),(372,98967926169768),(373,547231159739103878495264227476),(376,1013416579524960410),(377,79172018233375),(379,279794095989347741577211330592),(383,118208171524129),(384,10604380207),(385,8523395677733214765201),(386,75263934278739563174346897),(387,7859263322892843270280),(388,71938207552552786868830361),(389,1761491),(390,1974479),(393,113810863366190),(397,8302025738899793641625),(401,183),(402,1121528813467484320),(403,616562149832817967101484728465),(404,8302007728897048912017),(405,810742502202245148),(406,130875001411683892525989920),(407,517519691585273118271856623762),(408,14430150867),(409,12987052816778924843040),(411,58034195383254618657267743),(412,75263934305757315601023136),(417,1013431426623348930),(419,9150454358654194024600),(422,5903674261699514384412),(427,1085494516138827951),(435,1269899),(436,2515266397298923014271456770277404),(440,842272646657949843),(444,9150602996135944142983),(447,127008090284239),(448,1121522765482598606),(451,12618117929805699014681),(453,69521425955105635693109454),(454,8301998709603233382423),(460,1040453574143369421),(461,15100797085),(462,9187518998432672481474),(468,1805998431794724936),(469,968361891486474387),(470,7158160953350030549130),(471,12618009843414642122777),(474,60453449164196759454515347),(475,2040046),(476,1532087),(478,1728659),(480,12027736546106405347334),(481,827042477460455760500823244872),(483,67708037207666544374022300),(485,106115422896285),(487,1013428126678753425),(490,15503909014),(491,1035945575865450695),(493,8818512056613516525702),(495,596759038323855109586077221024),(496,549710364363714606972732448801),(497,103367622153040725921095702),(498,59),(499,96718677764131256539545629),(500,5821640882809749630239696258072598),(503,968387730009702535),(504,878307491057958945),(505,15638126746),(507,557140121178954527385664888977),(510,14429806731),(512,999905230819893383),(516,15168364722),(519,113263389532298),(522,15168323762),(526,74962293218733705947341000),(527,75264118786712700272099528),(528,68010010214469245141696659),(529,123709487833112),(530,8302034746099048358041),(531,873801144060690566),(535,7121285482350571135129),(536,75264487721598021679980697),(537,114363102478534),(538,13020651667),(539,1769969634775760968),(540,1769933346462318598),(541,130856783569091),(543,123709487784071),(548,411077715827796721407849408258558233034758),(549,102815746965651),(550,17530678889124769464139782),(551,15052993577442018517068),(553,26297162157928485549760538),(555,132506051010761),(558,16443400371),(559,16712114389),(562,136903627317383),(563,1121515066820493479),(564,14430060698),(565,124258908332215),(567,136354610184402),(572,1522279351851835410),(574,136904298913997),(576,15168413909),(577,14497276102),(579,15168364725),(580,136904365793461),(581,8338770594511855861814),(582,7158183480145334190214),(585,1099009713738498223),(588,136354609922226),(589,14497276039),(591,16376414423),(592,1017928976990388370),(593,14430118089),(595,995394484165582994),(596,73752592536779443454320793),(603,122060556165267),(612,102816619511962),(613,124259780747445),(616,6899906536317224304774),(617,102816619380886),(621,136904366006482),(622,999917329071677587),(636,136903694655641),(637,1117015867454570648),(638,74961702850856956909060248),(639,819754099772031030),(640,9150449851753615007760),(641,4543809461581083362354806909968480),(649,711654510145839137),(678,9150598470542459920441),(680,57128238951367436309504136),(688,1884387),(690,16040878255),(710,1080995317645164591),(726,1080992019110232232),(730,1753174),(745,999920077314154635),(746,711654513233231905),(750,4888645092303967519637040748986520),(766,136355885252788),(788,37783396393906147640672288),(795,11031603344631304355874),(799,15089887040847405711394),(800,3449143),(801,34155991687204313848217632),(802,3514655),(806,3514649),(810,3416349),(811,3383583),(816,3547423),(828,3481903),(830,1544801200426909752),(832,26296202859679909463449626),(834,2892087),(835,29319845686869884500394006),(838,3547447),(839,3350841),(841,711649014735487006),(846,3547457),(855,3383631),(857,3481935),(862,3449175),(864,3514711),(868,549706433878633453079281008662),(870,3023201),(871,80273610948714),(877,136355885326525),(886,3579060201952221806617),(890,9664700432),(893,846779546229653676),(895,842270998531358858),(901,34156139261156903793066016),(902,12322934001327489499206),(908,7600923336367873310753),(912,4543737650481146651058823999266847),(916,1179664),(923,8892199939421424664592),(936,1085489569880129681),(942,1071962826737049773),(948,1425454),(950,12483543070),(967,864771402066083904),(971,1008886590141939808),(972,4464548965583463874585),(973,1950089428668399638),(978,106115422830749),(979,16175128798),(981,98967590600828),(984,1116971880478793759),(991,12483739702),(995,963870386419859479),(1005,13825949774),(1006,14362820694),(1009,102266662387880),(1010,15436562534),(1012,16107651184),(1013,16644522104),(1014,186),(1020,8486466157489234174016),(1034,1245208),(1048,1008923974476578905),(1051,1008905284121591904),(1061,9150404794861318774800),(1062,9799024774),(1089,4665330579186002438049520207462432),(1092,4464580488031405129753),(1093,1085491220154278090),(1097,11142297321521979711530),(1099,11806425149669892284448),(1100,999887088878035079),(1101,1008911880251637793),(1109,851266649557827642),(1111,968389382498336903),(1113,118208238706841),(1115,3514721),(1116,279803768724178326555694850080),(1117,1445708812874547232),(1119,80273610948732),(1125,3383607),(1127,19647110851799450076315670),(1131,26599578080260235488083990),(1132,3383639),(1134,113256811585567),(1135,1292563332980850710),(1136,85769021038653),(1137,869290946961080477),(1140,999901932352168075),(1142,8191196629828960985235),(1143,15973753047),(1147,1499315),(1149,12550660246),(1152,122060220686486),(1153,113810125045910),(1154,14899863727),(1155,118209782218911),(1159,118208238706835),(1161,121508719665298),(1162,1121528813467672783),(1163,1071959527463968907),(1166,12986944724889504055321),(1168,3481969),(1171,968376734893449369),(1172,8191327264458348740758),(1174,999917878962053270),(1175,65289669010057027776749704),(1181,455612715245090992391564951686),(1182,1116998267818156087),(1184,8265141256302898675866),(1186,1116998270905163831),(1187,120960373448863),(1189,1071978770998075590),(1191,13872496542762075086873),(1193,1116999922856960055),(1194,279794095952431733781381193750),(1195,19647258430258388293386262),(1202,102816283967647),(1203,14899765402),(1205,1013416029702013078),(1208,8191327264457946112150),(1210,13577366650333239574576),(1211,10738720907),(1213,999917328870465671),(1219,113811198918822),(1220,16175055055),(1221,8191322758109539254407),(1226,1013430876330262673),(1227,113262785183791),(1231,102816284008587),(1233,106115020226720),(1236,972895731106177177),(1237,279803768576640410460558196758),(1238,1008911880251703329),(1244,869297544030929050),(1245,106115221528736),(1247,123705729695889),(1251,12987016787981636993041),(1256,12986944727638752886809),(1259,122059885224090),(1260,6973675491067398676618),(1263,8302034753246612430993),(1267,15237447501882203758617),(1270,29319698144468883111936022),(1274,29319698112917294823981078),(1275,279805582297415733729370046486),(1276,1085473625686343726),(1277,1040449725517127830),(1280,1544765462205054998),(1281,26599578080273431238426646),(1283,16926990841650492131721238),(1284,26599578080272879938953242),(1285,869297544769020057),(1286,55616491349509745386070151),(1292,1013416031648391321),(1293,7674638261116055158919),(1297,111225344855148633803726895),(1298,1121520017039089872),(1301,10551929453568162258970),(1312,3579060207452397232153),(1313,36574286156395326617550880),(1315,999914579554689163),(1317,11437373169657520209951),(1319,869297544366383261),(1323,549710667370013839715072196760),(1331,1950094376806318112),(1332,1540347081171591238),(1333,106115489988665),(1334,12618009843415447429145),(1336,123709823844512),(1337,1949911),(1343,215421214094086426220741001247),(1345,136355885252797),(1346,1008893188419747873),(1352,10738720922),(1353,10738720925),(1360,1121523865061171353),(1362,12886425664),(1363,7674534665130150518817),(1367,475426103545983900172021891206),(1371,103366643761311),(1376,1121530462131069129),(1377,1121530463204868153),(1384,12550856883),(1389,1121523315305160857),(1390,1892559),(1396,115462278439071),(1397,79171951386655),(1398,7674750846158937096327),(1404,1116998272919207993),(1405,1490998),(1408,102816485294234),(1409,869290946692645017),(1411,1008911880251736097),(1412,927841588460568607),(1413,10671562899),(1417,106114214731921),(1418,869298094323531929),(1419,106115020071065),(1430,4827785482278861670450123736801302),(1432,864795044317896860),(1437,1117015867252736089),(1439,968376734960574611),(1441,1040455773166624934),(1447,75264635255000071962632344),(1448,963870386017198219),(1454,86871082917935),(1455,113260302041135),(1458,1121502422637977753),(1460,15033909344),(1461,12987070831177165439005),(1469,810742502202261534),(1471,824256600088977543),(1476,65289410570967669760229511),(1477,130854300278953),(1480,8264857502583775559738),(1483,68010268631032906560807060),(1484,999914579822854282),(1487,819734302320672815),(1488,118208238706823),(1491,53199082463666751790989448),(1492,869297544769216672),(1496,1121502421899878560),(1497,549710667370013839713662861458),(1501,1294366),(1502,1121528814339752105),(1504,1013431425616298014),(1505,13577312604388730609711),(1518,7121294485151041167390),(1519,122060287959235),(1521,1008893188419584033),(1522,1121502422503882858),(1523,9187478466036227449016),(1528,15503966383),(1529,122059884806237),(1536,12987016787981637378080),(1537,999886538719502471),(1538,1008925627905581208),(1544,1117019159747502185),(1546,12953313437),(1553,132503701938349),(1555,6715326496793754263686),(1556,123709823729818),(1559,864778000343957537),(1565,124806650757288),(1572,1121502422705234089),(1574,15101190319),(1578,999920077112828061),(1588,114912791191690),(1591,1013416030842986649),(1593,1008893188151312417),(1596,98967590600810),(1600,16175194158),(1602,86871083139119),(1603,1008911880251326497),(1605,11806425149670160719904),(1606,999886538786676871),(1608,1121523315305357481),(1612,869298093920878737),(1615,869298093786661009),(1617,130853696258094),(1622,1121530462734844057),(1626,7932973748439779303562),(1630,16175055023),(1632,130856984895693),(1633,96768768688167),(1638,123709823795354),(1645,864770298594459679),(1647,10671571094),(1648,14757953769650516557876),(1649,7674714826158548066440),(1650,864777999538053184),(1652,67706967134359789363265632),(1654,2031736),(1656,1687630),(1657,12885925952),(1658,8302034751047320739985),(1659,11677196305),(1660,7084391996402779259034),(1661,1572928),(1662,113261375471647),(1665,65289927079803932852248712),(1668,115),(1669,1835104),(1670,11677589535),(1671,1071959527262470190),(1672,122606015725596),(1673,1121515067961442473),(1677,11806425149670160793647),(1678,26296534923593984359268377),(1679,279800745413397015364444094489),(1682,55916029138370894235951130),(1686,8264983604474263158880),(1689,1008885487811289119),(1693,7674768860558251925640),(1694,1826990),(1698,7674566196924947456136),(1699,1121502421430042769),(1703,1966192),(1706,79173159346223),(1707,113259362353199),(1708,9150512907648506642489),(1710,7158178969948368552070),(1711,1396214294466838550),(1717,86868532781103),(1719,869298093987930257),(1723,869297544567718041),(1726,86869740740625),(1727,86871083286607),(1730,869297544030847121),(1735,711654513232846881),(1736,130855844044998),(1738,810742502202146832),(1739,1826863),(1740,963853891463290969),(1741,869295894964707473),(1744,13824811039),(1749,10671448097),(1751,122060287795286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e40608135117d 0x74c04c889902f6 0x22fc6ae80548183 0x7bc64689410852) (w 0x1fb4585881b026e 0x2642a1842d080a 0x1b43b481a9077e 0x20d422181d30182)) (q (w 0x23ec534894680ab 0x1af436385490a2e 0x15435886af0fda 0x35f441a83bf0886) (w 0x1fb447d8d7c80ab 0x3020bdc0b50183 0x35f40bd81c30192 0x156a02ac0550fa6))) (q (q (w 0x306299855703e6 0xd7203fc5ef00fd 0x484527836f05ca 0x12c400d80728193) (w 0x191436080f30112 0x2e4525868b0c9a 0x1e0c0c988008037 0xd040a5811080e7)) (q (w 0x2f7c27180e08223 0xd544b341219202 0x7941d181e9082a 0x265a0bdc2470c56) (w 0x9543b483a315d2 0x64e21581e50742 0x10ea090c5370241 0x7940c9880302f6)))) (q (q (q (w 0x7940c988030a72 0xc7405c8a0682f7 0x33c01782628327 0x52609681488353) (w 0x150c0e1cc730eda 0x1db20e9c18d1b1e 0x2e841a641f386de 0x6640bf890f182a)) (q (w 0x74e2a182c503a6 0x8561d585370a05 0x14dc1a58b9102f1 0x5fc0f542379742) (w 0x7a404e41eb83a6 0x2e84021817f121e 0x259c65a424782fe 0x14dc09b896512d6))) (q (q (w 0x2e8459f826f02f6 0x25dc0f5817f048e 0x14842ac417b82fe 0x23a20f5c537058e) (w 0x1fb2123c17f0a6e 0x9563b4824d835a 0xcc41c5417b82f6 0x7ac23181d901ce)) (q (w 0x5fc29b8bf1120a 0x3c009884c83d7 0x1c5a0f5c1eb0012 0x33212fc7710312) (w 0x148c03240cd86de 0x3654032c2ed172e 0x3341ca83930536 0x5fc47185370312))))) (q (q (q (q (w 0x5ec0f585d5102a 0xa6c0328b7a819b 0x238c29b83950726 0x7ac2ea80cd03e6) (w 0x74c685817b02fe 0x5fc0a38ce880cb 0xdbc5b440cd83a6 0xe5c0fa833d068e)) (q (w 0x33606681d302fe 0xf3c00480130241 0x5ec02180cd0243 0x4860218120819b) (w 0xdd402b819d02b5 0x6241b887968313 0xa9c15688371a5a 0xc12882e6833b))) (q (q (w 0xab40908837033a 0x3340908b69054e 0x1940bd81d302fe 0x39c5e089de819b) (w 0x39e3b8853709be 0x39c2ab8cf51781 0x1d6412d40e78a6e 0x5ec03a80e70302)) (q (w 0x486066881502fe 0x67629b84df19e9 0x48429b83f70aad 0x5fc07381810eb2) (w 0x20540668075033a 0x3bc5af40cd82f6 0x31cc2ea881504be 0x5ec0328769019a)))) (q (q (q (w 0x138c291855680cb 0xd0c2ab40cd8a6e 0x14dc073c4e30ab6 0x5fc03280cd04ae) (w 0x5fc03284e30652 0x2c5c0a381fe81df 0x33c01081ec8243 0x5ec2a8810882f7)) (q (w 0x37401c833b022e 0x5fc0328121055a 0xddc61d809c82f7 0x35bc0bd804306ea) (w 0x6060bf81fb00ca 0xa9c17480e906b1 0x74e0678a0c833b 0x74c0f881290311))) (q (q (w 0x4840ce8335015a 0x604153817b02fe 0xb0c06f412980ca 0x19409481250022) (w 0x460c082a702f6 0x2b408b803b0769 0x15c095815a81bf 0x2b40e980df03e2)) (q (w 0x10c04e4057866a 0x48400880571876 0xa9c0bd817f00ca 0xdd43f140118302) (w 0x604153801106de 0x61c41b401182f6 0x327c02bc32b16f6 0x3bc032817f01ba)))))) (q (q (q (q (q (w 0x54402b40ad8022 0x3bc032817f0676 0x5fc0b840dd8022 0x2c4c5bd40dd81ba) (w 0x20ea06ec06501ba 0x3bc5b440df8a26 0x4865898056822f 0x4408b818701ad)) (q (w 0xdb409040dd81ba 0x3bc008806501ba 0x61c3b640ad815a 0x3bc00880d716d2) (w 0x5fc05683351752 0x3bc0f0801180ca 0x66c3b840ad80ca 0x35e004800f0026))) (q (q (w 0x33c1018035000d 0x3140108174806b 0x3bc0088a8500ca 0xcec3908bdc8043) (w 0x5d206eca8506ee 0x45e542812b024e 0x37449d80eb0211 0x5fc1bb80350042)) (q (w 0x3bc0088a8500ca 0x24a402d40eb815a 0x1740858037004a 0x45c067803500c6) (w 0x14dc075815f02ca 0x35c542806502fe 0x9605680ef0022 0xd627380cf1711)))) (q (q (q (w 0xe540ba80510329 0x3741fa84bd090a 0x8408b82eb0216 0x40c29384e7006a) (w 0x2a14032817f0a6e 0x2b4077801101ae 0x340ba4021804a 0x6443c14025800e)) (q (w 0x20a01bc8430e5a 0x3bc0088a851416 0x644392405180ca 0x18e008861b1776) (w 0x1c743bb807719ed 0x2a419d802500c6 0x3bc0088a85015a 0xdc032802100a2))) (q (q (w 0x1262008c0ef0022 0x42010c1e903ce 0x460bf80651166 0x24ba012c0db05fd) (w 0x17c02d8007079a 0x226a01bc00900c2 0x5fc29b8aa70ab6 0x99a028c0250022)) (q (w 0x26b414c855d15da 0x24008817f00a2 0x14dc1494051804a 0x17e012801102fe) (w 0x157413381570069 0x2bc01b40358012 0xbc0d4810f0216 0x17c06780351136))))) (q (q (q (q (w 0x94008817f00a2 0xd42ad8b06806b 0x94008817f0a6e 0x226c0178d3a806b) (w 0x5fc271805d160e 0xd401280090022 0x30bc1e78298806b 0x4401a89ad006f)) (q (w 0x155a01ac0250012 0x226c07184e304ce 0x440bf85370532 0xd41fd80250012) (w 0x26b41e78c2e806b 0x240088035005e 0x4401b4035804a 0x334028c0250012))) (q (q (w 0x129c2ab405f82fe 0x138c131810b00be 0x5fc29b8051019e 0x321a002c035000a) (w 0x33c00180f50c36 0x940028011135a 0x960398842800b 0x1e3c00a81a10845)) (q (w 0x241c0f88344806b 0xc1c23f810d0072 0x440ec89a9093a 0x24b40bf8305000a) (w 0x156c065853709c6 0xe60bf853709c6 0x102028c00f079d 0x5fc0628d030842)))) (q (q (q (w 0x1e3a020c4e3000a 0x563498015031e 0xda00ec01d0975 0xa943b4405f87e2) (w 0xec2518d4480c3 0x275c10e810303fa 0x14dc096830b02aa 0x2c1c4d6800502fe)) (q (w 0x1fb400881831136 0x9630d802480c7 0x5fc26e81d90ab5 0x138c29b84ab1b5e) (w 0x1a4c03d833680cb 0x14dc2558daf00ca 0x18c27180050022 0x54020855a80cb))) (q (q (w 0x14dc271806501c6 0x18c002801102fe 0x56031801100be 0x3c03180ed006d) (w 0x5201bc011002a 0x44144806300a2 0x1dbc66d87188083 0x38c08380110082)) (q (w 0xdc40a84e30082 0x18c008817f0a6e 0xf8201bc015001e 0x14dc008803701ce) (w 0x18c00a800f02fe 0xde3f68247002b 0x1fb400a8b3f0069 0xd6002801102fe))))))) (q (q (q (q (q (q (w 0x1e3c13280390029 0x14008817f167e 0xdc01a80150fda 0x8dc0978176806b) (w 0x5fc29b81af0196 0x1fb400a80050022 0x6940d34005806a 0x249c10681a3042a)) (q (w 0x1fb400a8035000a 0x1d12002c17f0022 0x6643678177018e 0x1d8c29d8dab026e) (w 0x640bf82cd0192 0x2c4c63c40118fda 0x1c943a28147162e 0x1df406f8191031a))) (q (q (w 0x1d8a008c5430022 0x1fec643819f1526 0x460bf85430022 0x5647688e90d9d) (w 0x6cc00c8131038d 0x6dc18440358696 0x10043158d3d1aee 0xde01a87e70366)) (q (w 0x72c184829b18f1 0x6cc3158d3d1aee 0xd43f38037002a 0x72457540158366) (w 0xdfc63c88231376 0x13e400a877d1922 0x53a01ac4e9067e 0x11941f9809d037a)))) (q (q (q (w 0x2a8402180350ac2 0x268c63c403589d2 0x32f44c48cfc806f 0xe629b80150efa) (w 0x20421380cf115d 0x6446e80418616 0x543be80519022 0x1c9401d8ce280bf)) (q (w 0x131403582af0716 0x17bc41184411486 0x614185849f0082 0x17c3b4801905a6) (w 0x1df400888110136 0x158442e8537002a 0xd401c82b110b2 0xd60218561013a))) (q (q (w 0x35742e081850501 0x14421a80cf0ed2 0x204400c83d505a6 0xd43f680150efa) (w 0xe610b8768806b 0xc8416f82dd0289 0x2fc34082fd0446 0x196c32086590caa)) (q (w 0x1cdc42c403b9456 0x10ba020c445088e 0x12c63c82510536 0x89c1ae816104c2) (w 0x6fc1e5836f025a 0x145c28e87630fda 0x1a3c227404b90be 0x44c343803b0082))))) (q (q (q (q (w 0x6415d845d0a1e 0x34f43f68b650ec6 0x3b41be8011108a 0x1df402187cf017e) (w 0xcfc308804b002a 0xd441784cd10ba 0x2cc3924041898a 0x21740208051842e)) (q (w 0x1df401a882f099a 0x50401b4041802a 0x1c940e482a11626 0xde29c882300d6) (w 0x11dc287862b1a7a 0x236451584af0226 0x151c36886c70cc2 0x20bc05f80110082))) (q (q (w 0x1df402187cf006a 0xda020c04b002a 0xde00a877d0c56 0x17e1df89051045) (w 0xdc02f8bf110a5 0x151c36388d90962 0x1f3c05f804b0022 0x20bc00a877d0086)) (q (w 0x357c00c4037806a 0x1da403883c1040a 0x1adc23c83a7006e 0x24421c80010d5a) (w 0x12bc2588045003e 0x198434688d91456 0x1e742a386d10d8e 0xd441780bf0022)))) (q (q (q (w 0x543be80430f9e 0xea000c04b1a12 0x117434789d70226 0x104400c844f0576) (w 0x1fb45b287630a5a 0x442a188451a7a 0x3b402187cf06fa 0x129402580150efa)) (q (w 0x133442e833f0c22 0x42628035105e 0x133442e80510082 0x1df401a882f0002) (w 0x6b40704001802a 0x59c24d809d037a 0x1314021862d0aca 0x5600085431062))) (q (q (w 0x4d40be824d16a1 0x59a00fc0010086 0x10c001801f01c2 0x2902005c0010016) (w 0x2fc442c822d0882 0x43a28823197a 0x1df40058035905e 0x3002005c081003e)) (q (w 0xaec42c82f90d0a 0xc740088019197a 0x1f3c000874510ba 0x2d41ea401f8086) (w 0x1104441801f006f 0x13ec18e8cbd10b2 0x1f3c008854310ba 0x5400087450086)))))) (q (q (q (q (q (w 0x7e00580811046 0x11a41ed8135184d 0x102c001830b14e6 0x4021881101fe) (w 0x2eea005c01f0016 0x2c3f68133006a 0x27dc411400b8102 0x32f42e1885310b2)) (q (w 0x54008862d17e2 0x43a2882f017a 0x9f200ac0430f9e 0xad44bd81b706aa) (w 0x109c113830b011a 0x204400a80190fda 0xb5401e400b8016 0x188c4a740158a8e))) (q (q (w 0x232c45b86ef0666 0x2f442f82f90d16 0x1d1418e8011105e 0xaec02187cf0002) (w 0x42a188310032 0x217200fc00b0a6e 0x2e005801f0286 0x2f441782d11315)) (q (w 0x1d8a00fc7cf016a 0x1c9442f8b6b0292 0x16ec42c8011138e 0x7c17e868b116e) (w 0xb4c4088081084e 0x43a2862b0fda 0x2c3b48853040a 0x10c1db85bf0f9e)))) (q (q (q (w 0x20c200fc0190576 0x109c00f84c50936 0x204400c87ed0102 0x185200fc0010a86) (w 0x5e41f9835d0712 0x2ecc367813707fa 0x131441882d10936 0xb4c0a180190086)) (q (w 0xd63f68811086a 0x26e407f8be50c29 0x4ec1fe89d707e6 0x6416881431022) (w 0xee3f682d30086 0xad4020c1371ad5 0x208c00587690076 0x1da201dc7ed003e))) (q (q (w 0x1e6a020c00b0082 0x29b430886c3061e 0x103c23b845d180a 0x2f415d85431732) (w 0x2d4447d8d6a8097 0x2f402086c90096 0x1fb401a803b105e 0x442a180190286)) (q (w 0x43a280430f9e 0x7c411800b0ed2 0x1641d98240803f 0x224226403581fe) (w 0x114037864d0c8a 0xaec0c982f90d16 0x2e41f287e70796 0x1da4008879d0efa))))) (q (q (q (q (w 0x10c3e7831d0016 0x1d1400f885d09ae 0x1d8c60a87630002 0x28c09b84a08017) (w 0xf54114830b0ac2 0x2f405c882f0efa 0x1d1402187cf016a 0xea4670403b8002)) (q (w 0x29c05283ed0826 0x151c5b5894f0c0e 0x1bbc07880f30a96 0x1a2c465864d116e) (w 0x6468482bb05f2 0xec020c4d7063a 0x1d1400f885d0016 0x211402187cf0002))) (q (q (w 0x50c59d400b8022 0x1d743b4403b8a6e 0x14612487688097 0xa7a01dc52f0075) (w 0xee43f54059863e 0x14dc1dc87dc80bf 0x1e64312803c80c7 0xd22032c31f0c52)) (q (w 0x10c31583571716 0x1da2039cd0d0582 0x300417186d101aa 0xec31580730fd2) (w 0x645688023063e 0x17bc33e40738176 0x15843f282c907c6 0x2ec01f847700e6)))) (q (q (q (w 0x64568876d0fb6 0x14ec29c803b063e 0x2a94455823e807f 0x188414781130c36) (w 0x1fec3b486ed00d6 0x8cc3b787f90fe2 0x18c01f8d970232 0x342429b862b00be)) (q (w 0x14ec29c804305ea 0x1ddc02c8b68807f 0x210429b882b0a76 0xfe021803f0fea) (w 0x10c01f853b1359 0x1b1c23b89e6807f 0xeba00ac547002a 0x1efa02cc2bb1402))) (q (q (w 0x19404c405f807e 0xec29b85b50fd6 0x18843c4801a80c7 0x8c020800b0576) (w 0xc74552876d0032 0xec02f87eb00c6 0x14dc29d87c70b6a 0x87c0ac401b807e)) (q (w 0x17e01f8afa8047 0x29b44a784950235 0x193436086ef01e2 0xbe4022868b1196) (w 0x5400c82bb0326 0x342401d8ced063a 0x14dc29d87c70b6a 0x17c00d834b007e)))))))) (q (q (q (q (q (q (q (w 0x2da200ac53b1776 0x34cc0388769012a 0x14e440f88090c56 0x5600a853b0eee) (w 0x14ec68881c31359 0x6e00a8199031a 0x1d4639814916d1 0x5400d853b135a)) (q (w 0x560a188150a5e 0xbea00dc1f909b5 0x20ea01dc32d0402 0x1a3401d401f803e) (w 0x237c515403b8c56 0x1b0c1f1403f817e 0x1424264405f8076 0x18e0f484d108d6))) (q (q (w 0x18c061813909a5 0x34f4568899f16fe 0x18ac0114063802a 0x133440b87b10047) (w 0xb4c29b85b51a7a 0x1c9430d809880e7 0x1f0c011407780d6 0x20e40b802280f7)) (q (w 0xe941cf89531659 0x1dc03d80830046 0x18c69e862b00e6 0x14e467887ed05a6) (w 0x2fc03d8b0880e7 0x14e469e82d300e6 0x1fb429b80630b6a 0x34ca039c53b1776)))) (q (q (q (w 0x1ddc40f82d30046 0x34f403980779012 0x50c3f6853b0a72 0x36448b848a80e7) (w 0x158426584ff053a 0x34f43158b09029a 0x1cc3f680630a72 0x1c4c425805e80f7)) (q (w 0x2fc3d8806b0e46 0x17a044c5370b6a 0x8c3f7880d12a6 0x158426580890106) (w 0x16d469e807b017e 0x1fb4031853700e6 0x12bc03f86048047 0xec2b086c30df2))) (q (q (w 0x1f146ac84cd017e 0x34f401187f1104e 0x14dc03985b50a72 0x14ec5dd87ed00c6) (w 0x14ec29c8d3d00ee 0x14ec15b81430fda 0x342c30d80008047 0x14bc0118099002a)) (q (w 0x2d0a00ac7a70003 0x4316402383c6 0x1da40008bf08077 0x76c13987a080bf) (w 0x14840fb824080c7 0x418140738a3e 0x10944ca829880ef 0x1da203dc00102fe))))) (q (q (q (q (w 0x154396407f9986 0x20e0008cbc80ab 0x1334220816913d9 0x105413a81e68113) (w 0xb6c396408d8002 0x16ec20e888a8123 0x422d84570002 0x1744b8805a812b)) (q (w 0x27600087508133 0x29618a82910709 0xec41d984e50481 0x131424d808c814f) (w 0xc2c34389f50a2e 0x2b62d0805a8153 0x73c2ab8cf504b5 0x11f401a40af8002))) (q (q (w 0x7a401140358616 0x2ce0e680c08047 0xc6c05984f304b5 0x33c01140b3839a) (w 0x13c412d4023818a 0x2ee00080af064e 0x20ea060c203071d 0x2c41d40118022)) (q (w 0xbec16b81de8017 0x114102806f05fa 0x740008098808b 0x402d83c500ba) (w 0x1a34022816a803b 0x41cc405d8cc2 0x10f448e4099873a 0x31605e80408187)))) (q (q (q (w 0x1552064c0010ab5 0x428a40cb8002 0x356000850c819b 0x143a06bc00102ed) (w 0x427e40d98002 0x37600089d681b7 0x2eca06fc001148d 0x460140e78002)) (q (w 0x3be0008b9881d7 0x2fca078c00117cd 0x425b40f38002 0x40e000827481eb) (w 0x295a083c0010ba5 0x462a41098002 0x2ae00080aa8217 0x252a068c00101a1))) (q (q (w 0x4646410d8002 0x45e0008224821f 0xde208cc0010715 0x41ef411b8002) (w 0x49600083388243 0x1f2093c00107d1 0x4099407d8002 0x4ae00083c68253)) (q (w 0x552097c0010861 0x44c06c40018002 0x32c2d282aa81b3 0x16ec22d89150496) (w 0x4de15187688267 0x1da209cc26f04a1 0xa743b4413b849e 0x50e13d87688283)))))) (q (q (q (q (q (w 0x1da20a2c2770ed1 0x15943b44147852a 0x53e0c28768829b 0x1da20a8c1b70ed1) (w 0x31243b441558926 0x566626876882af 0x1da20adc2190ed1 0x20c3b4415f930e)) (q (w 0x59611f87688107 0x1bfa0b4cc990ed1 0xa143b4417584de 0x5e6557876882ef) (w 0x1da20bdc2b90ed1 0x9bc37d417d9606 0x60e4cf87688303 0x1da20c2c20b0ed1))) (q (q (w 0x4743b4416d82da 0x61e6ae8768823b 0x1da20c4c26f05b1 0x12343b4418d9846) (w 0x64614b8768831f 0x2a4204bc005012d 0x8bc03d419582fe 0x11dc066407b82fe)) (q (w 0x666274837e819b 0x149427781f90951 0x3f203bc07708be 0x48207ec5bb0462) (w 0x186640846d00c2 0x38a090c01b01f9 0x5bc01d419b8156 0x4862b08120833b)))) (q (q (q (w 0x337a0cfc58d0075 0x4645124135826a 0x29c208cc4e10616 0x6860dc825d04b6) (w 0x13ac278825b0579 0x15442b41a18342 0x68e3d287ec80ab 0x1fb20d2c2270fd9)) (q (w 0x109c3f641a786d6 0x4b609687ec8353 0x1fb20d6c3550fd9 0xdbc3f641b786a2) (w 0x6fe1ac87ec8373 0x1fb20e1c35d0fd9 0xd7c3f641c786b6 0x14602887ec8397))) (q (q (w 0x1fb209dc13b0fd9 0xd3c3f641d386da 0x77e1b987ec83b7 0x22aa0f0c3530fd9) (w 0x26e43f641e387ca 0x7ae22587ec83d3 0x1fb206fc0df0fd9 0x2adc3f641ed8912)) (q (w 0x7ce68787ec83e3 0x1fb20facb650fd9 0xf94023415b82b6 0x3d607a87ec808f) (w 0x1fb20fbc3e506d1 0x36143f6408b8116 0x41e08387ec83f7 0x1fb20b2c1650fd9))))) (q (q (q (q (w 0x5d43f641fd99f2 0x42e08587ec82eb 0x1fb20ffc9470fd9 0x6043f641ef83de) (w 0x82e10887ec8303 0x1fb2025c04b0fd9 0x60c3f640d181a2 0x83616587ec8307)) (q (w 0x1fb2108c2210fd9 0xb843f6409b8136 0x85e17387ec842b 0x1fb210cc3cb0fd9) (w 0x2c043f6421d886a 0x8864b287ec843f 0x1fb20c3c1870fd9 0x6343f6411f823e))) (q (q (w 0x63e0c787ec831b 0x1fb2094c1290fd9 0x5243f6422391f6 0x1161f280448293) (w 0x5da02ec3e500b9 0x7cc0bbc16f0626 0x28ac0898225843e 0xef420a422782de)) (q (w 0x2002117c1870352 0xad2118c61b0632 0x2c2119c409035a 0x22450441418282) (w 0x2eec676822d099a 0x2bec6a78d0b19e2 0x67411980898b6a 0x8ea11bc5610276)))) (q (q (q (w 0x27b407784c508ba 0x8b422080bf035a 0x342c6788bbb0032 0x7b411a8afb1a9e) (w 0x67411985b5046e 0x8ce2b080510276 0x6f4243811b0041 0x133c09340218616)) (q (w 0xcbc11380bf102a 0x4b425181d70b6a 0x7cc045804b08ea 0x9c0bb810d1b22) (w 0x2eec426815f0056 0x8740278afb1a16 0x9e119816f0102 0x842fe84810205))) (q (q (w 0xae243849f0616 0x120c07483f50221 0x3fc02d81df02a6 0xc07089130256) (w 0xad4114800101ba 0x2a2025c30b0386 0x33c45dd80b90882 0x6a423288151a16)) (q (w 0x6c025811306ce 0x6f420484870056 0x8cc2b08d4f15f6 0x1fc17e404b804e) (w 0x78a03fc68d017e 0xa1c598838319e6 0x186c02a408b86c2 0xe6685800b0072))))))) (q (q (q (q (q (q (w 0xaec34e808b00fd 0x12cc20280cc80ab 0x15435a86c30e1a 0x35202ac0bf0386) (w 0x11dc28b86b3011e 0x28ac22986870cba 0x205401c80550226 0x8b422080bf1482)) (q (w 0x342c6788bbb0032 0x16d40448afb1a9e 0x9e11980270096 0x5b40ed80c10e99) (w 0x6430d884d0246 0x440bf821d009e 0x94013813b00a2 0x2f8a01cc0270022))) (q (q (w 0x9400881a30c36 0xc8c01380110072 0x59408e80b08023 0x6b40ed81a9034a) (w 0x44640813b0032 0x69408e8ca2804b 0x4464080250032 0x960b782248023)) (q (w 0x9e0ed8a8302a9 0x6201cc1ad0031 0x56c4fc404b836e 0x320409b8bbd02f6) (w 0x22605a822280ab 0x4a45a8807d02f1 0x6a40c78187026a 0xa412a8019043a)))) (q (q (q (w 0x133c4d5407d8022 0x8b467888151a9e 0x43c1118083016a 0x9542da819d00fa) (w 0x1f668580110052 0x1f40bf81970021 0x4ec1d6822280fb 0x22c47b82208117)) (q (w 0x3642008c01100fa 0x1f6069805b0792 0x22e28f81f91999 0x15841178cc100f9) (w 0x22c0b78081004a 0x158423740258022 0x1f6008808b0616 0x2bea047c13b045d))) (q (q (w 0x8043e3822d040e 0x53c006821318de 0x1f42da802503d2 0x79c23b82bb043e) (w 0x158404781cb03d6 0x4f467240a98022 0x7040e287c719e2 0x2a40bc81050422)) (q (w 0x33b41b0802500fa 0x158404781cb0576 0x2a0c1648011031e 0x1584008808b031e) (w 0x2c60ed80188153 0x3066148c690195 0x33c403586f51afd 0x2bec01886c2819b))))) (q (q (q (q (w 0xb41dd84b31776 0x3943e3830f0472 0xc62da8c6f0722 0x2514069c2db0a01) (w 0x1ac361868d1496 0x8b457d80bf0966 0xaec0188bbb19e2 0x5140a18165038e)) (q (w 0x44045803b004e 0x3bc23b807d0b6a 0xc601280a90006 0x7a40a8818501d1) (w 0x33ea070c1cb043e 0x2eec57d80bf027a 0x70c15d836101c2 0x2a40188ced0396))) (q (q (w 0x2862018c07d0b6a 0xc203ec151034e 0xfc57d40398072 0xaec0af82011776) (w 0x23bc2da804b037e 0x5bc01881130022 0x349457d403f8072 0xaec4ec83911776)) (q (w 0xd9c09681130932 0xe401585b5042e 0x5b2054c5610062 0xe410b80a9028e) (w 0x1ac06988148153 0x33c457d81930d02 0x24f2069c5b519da 0xaec06940e18462)))) (q (q (q (w 0x2a4089804b037e 0xfc2b0802b0072 0xc65dd80110062 0x5fc030819b0531) (w 0x5f40a085d48073 0x8540478235004e 0x5fc10681d3023e 0x17540ec8270804f)) (q (w 0x9c0e580e902fa 0x854045809f0a42 0x5fc10681d3023e 0x42013c5610022) (w 0x9c144817f05e2 0x1f42ea40278062 0x7840c3839502d2 0xfe050812d02fe))) (q (q (w 0x640db814f0729 0x5fc050803f042e 0xfe00880270062 0x9c01f812d0511) (w 0x2c40ab40278062 0xc610a8051046a 0xfe05a82290719 0x12e18580f1083d)) (q (w 0x12c426284670425 0x2bec03f822d0d86 0x3a419e82bb1776 0x16d40e5821503d2) (w 0x2ec40ac803f0096 0x8540f480e9067a 0x7ac0e5814f0396 0x4401382150062)))))) (q (q (q (q (q (w 0x1f1c27081668063 0x138424d403f816a 0x53c5358a0680c3 0x6457d82bb036e) (w 0x28c0f681131776 0xfc018803b029a 0x440138083025e 0x1f611e85ac8063)) (q (w 0x131427082090b69 0x49407d810880ff 0x8a4204804b0686 0x464270847d0616) (w 0x11cc22e8ac0813f 0x30a406084190306 0x2860ac8083199a 0xc09d8179031d))) (q (q (w 0xfe4306845d01de 0x284291825b03fa 0x6c0f6815903b2 0x286a050c03b029a) (w 0x23c0a2823500ce 0x23e0a680510276 0xdec598803304d5 0x7f404781c302f2)) (q (w 0xa0c68982348067 0x11dc103405180a2 0x84c001820101de 0x70c59882bb02f2) (w 0x2eec57d822d017e 0x7f401981d100a2 0x324291852104b6 0x7b401880a10196)))) (q (q (q (w 0xec0a6809f0b6a 0xc6008802702b2 0x804307807d0059 0x117452582fd061e) (w 0x6457d884d0576 0x1fc361868d1776 0x37408380f508ee 0x96c1eb803f01ca)) (q (w 0xc427884f501f2 0x564041809f0b6a 0x44013803b029a 0x7640668bba805b) (w 0x64439440318196 0xbf42d4820101d2 0x196c18786410c2a 0x2fc5158a0700d6))) (q (q (w 0x96c0f68cf115f6 0x1842da81ad0576 0xc428384150352 0x5340ac801b0226) (w 0x9c01683670076 0x235a018cbbb0022 0xfc5dd85b5045a 0xc426284e109ea)) (q (w 0x440ac802d0226 0x15401c402d804e 0xb40138011031a 0x2ec09785d48063) (w 0xce0bf82110512 0x44013802d0062 0xe1c05e8a00804f 0x33b457d822d102a))))) (q (q (q (q (w 0x6d42a680190576 0x9542da8011032e 0x960138029004a 0x9c00881b5032d) (w 0x8ec5a78164805b 0x88c05a84af098a 0x16d4077847708ba 0x2d4409a403184aa)) (q (w 0xc5c67d403984aa 0x1b0c044868d05f2 0xaec0188afb102a 0xe40cb81bb0032) (w 0x440128027005a 0xc8c0138029033a 0x18dc023401180be 0x2941398c8b04b2))) (q (q (w 0x18c3c640258516 0x1c4008402783ba 0x15a45e18848805b 0x6e417240318ace) (w 0x1d3201cc2190346 0x7ec02b403f8122 0x38a023c17f150a 0x5fc03d8c2f04a6)) (q (w 0x15613c895480a3 0x2eec02bc02d19e1 0x5fc54981ae80bf 0x117c56188b880c3) (w 0x37402d8517041e 0x11a4053800107e6 0x1400880290616 0x17c67d8d0b1a9e)))) (q (q (q (w 0x54c548406399e2 0x374029812b03e2 0xc2c2348001056a 0x18c0cf40538052) (w 0x2f402a40638022 0x1ee3a087c900d7 0x24843e789750fa5 0x24740ae86cb062e)) (q (w 0x2054220828b099e 0x1846a78d0b19e2 0x33ec02f80630b6a 0x10140f740638022) (w 0xfac21b86ad0786 0x190c28b8417091e 0x110445c8a231802 0x1a54357828b0956))) (q (q (w 0x2484018869b116e 0x1f600288970d32 0x1f2401bc03700a9 0x1fe00880050e82) (w 0x1f439e80370f89 0x33ec02f857500fe 0x140318af90022 0xde008819f1a9e)) (q (w 0x57439e806b0f89 0x18459d8d4f00f6 0x18c57c80370b6a 0xde67d805f0022) (w 0x18e00a838100a5 0x2f400c822d00b1 0x16d457d8815062e 0xdc00a8cfb00c6))))))))) (q (q (q (q (q (q (q (w 0xad202ccd0b00be 0x18e01481f107fa 0x7fa01bc015006d 0xb4424f80630db6) (w 0x1584035c019009e 0xde02c805f006e 0x65c3b381ab1aad 0x19405e884f0082)) (q (w 0x2cec6858ced102a 0x1642da8cfb0022 0x1ee02f803700c2 0x1f243e880650fa5) (w 0x16d467d807b0e6a 0xdc03080591676 0x5fc0cb403780be 0x205415d8d1e80b3))) (q (q (w 0xd42da80191a9e 0x440ca8cfb0b1a 0xdc02f803b0052 0xfcc13685dc80c3) (w 0xa408c804b00c6 0x12e01d820b002a 0x3474470861b1aa9 0x16d4031ccf1102a)) (q (w 0x82c0fe82bb0096 0x22c67d806101ee 0xec0148011032a 0xdc02f80b70342) (w 0x1f140d08b9e8097 0x17c01b804b0022 0x603980008097 0x65467d827900c5)))) (q (q (q (w 0xa44df839b0b6a 0x2bec01b801100be 0x8a405a805480c3 0x18440a8afb1a9e) (w 0xa4008819519f6 0xaec031406180be 0x16d44df801915f6 0x5405b85610056)) (q (w 0xa40ca804b00c2 0x4401b8cfb00be 0x12e56e80378646 0x353a030c099006d) (w 0x15640a801100aa 0x184430a845f0159 0x19602a8afa80c7 0x1f1c67d842b01a2))) (q (q (w 0xdc21580d100c2 0x1ce21e82a880c3 0x752030c01500c1 0xf4420384330202) (w 0x102407381a901fe 0x10ac068830b0136 0x19467d407b8102 0x3442b0807b0f8e)) (q (w 0x48403080370856 0xaa030c061006e 0x18402580658ac2 0x1f601b842b01a2) (w 0x342c45b80c31b21 0x280c04a868b0776 0x16ec26a82bb1496 0x15467688150032))))) (q (q (q (q (w 0x1f42da87c715f6 0x1840258cfb15f2 0x2eec01b842b01a2 0x12c0c588148097) (w 0x353a025cbbb19f6 0x2d457d881512aa 0x2040ba89030576 0x4421580d10052)) (q (w 0xdc0258cfb061a 0x2041f781a8806f 0x12a02ac0190052 0xde01b817f032e) (w 0x215a025c1cf0175 0x2b7402f40618436 0x145c06c816a80fb 0x12bc4e8864508ee))) (q (q (w 0xbf436186d10d16 0x366442b820500ba 0x4400f8d0b0c36 0xaec40a8bbb0172) (w 0x158403d85b50032 0xdc02f807d1a12 0x12c1798c84803f 0xdc0088bbb003e)) (q (w 0x7e01b804315f6 0xdc025c04300c9 0x1cb2032c01f00fa 0x218c03485930566) (w 0x81430d88891822 0x33b440a80610016 0xdc00880650b6a 0x19600f807d00be)))) (q (q (q (w 0x22242ca80951a9d 0x33b440a8061040a 0x44032804b0b6a 0x7c03e805f006e) (w 0xdc0218afb1776 0x20a40248a90803f 0x16fc00580290c36 0xdc01d801f0022)) (q (w 0x6c02a80528077 0x11dc07940498ac2 0x1b0445b84af13a2 0x2f410282fd0d16) (w 0x20544218d9900c2 0xaec30d80490b6a 0xec00c800b0052 0xee01b801f0022))) (q (q (w 0x33b442780410ecd 0xf5405a88151a16 0x186c01d801f182a 0x1d9a020c0370016) (w 0x210c676884f018a 0x2c30d85b5102a 0x1ac02085608093 0x10c01d804900aa)) (q (w 0x24c01b801f182a 0x2bea00fc037003e 0x7e00f80370086 0x7c03a814918e5) (w 0x5fc192803b806e 0xec00f8033003e 0x9fc03380868067 0x16c13883ff001a)))))) (q (q (q (q (q (w 0x1401980db03b2 0xe42ea81fb015e 0xdc01d801f02fe 0x6940d38180800b) (w 0xb3c28f8005001b 0x4401c85d503f6 0xdc01d801f02fe 0x299a002c01f00b2)) (q (w 0x151c01e86d10c4a 0x28aa00fc4cd0c52 0x195c4658033808a 0xde05f8d090022) (w 0xee28e88bb07cd 0x19ec32086450065 0x2fc68480110cee 0x45c5ae87188067))) (q (q (w 0x8a42da403d80a2 0x15a020c0b5017e 0xea022c0050332 0xee42f876300e6) (w 0x16cc45b863f057d 0x1c2c34d83150622 0x12605f838312ae 0x164c15f86cd0455)) (q (w 0xc3c18a86130c7e 0x1241b18365119e 0x11640a5805b08be 0xaa4086872d087a) (w 0x213c3d4876700d2 0x6a41e9803b0c36 0xa2c6d085bf0102 0x1400c8d4f0576)))) (q (q (q (w 0x1142da80bf0022 0x1cb201dc0151a16 0x44002806900ee 0x1a403b8724808b) (w 0x1c467880450c36 0xee01d8011000a 0x23406f841b0a59 0x14232830b109a)) (q (w 0x7da022c21d0036 0x90c30d8a2b022a 0x943228c8b0892 0xc434a80271126) (w 0x1bc01b80330d16 0x2fc02e82fd0dca 0xc5418880450b6a 0xaec102828b05ee))) (q (q (w 0x342400c80611a9e 0x12601d80110ac2 0xc2c06e801d1b41 0x158400d8011000a) (w 0x90c30d81f68097 0x9c44980251916 0xdc01980310d2a 0xbdc37283150622)) (q (w 0xaec102805d0516 0x342400c80611a9e 0x12c2da80258022 0x12409f812d0082) (w 0x3f402b40278076 0xec2b0801b004e 0x9e5dd8afb19f6 0x233c0d480811ab1))))) (q (q (q (q (w 0xa2c05a80cf005a 0x140088d4f07aa 0xce67d80190576 0xc6415d828b119d) (w 0xde67680191a9e 0x33ec01985b5017e 0x540138afb0022 0xce0708cec802b)) (q (w 0x20a439683bb0139 0x1c400f80691406 0xcc01b84cd0576 0x2fc67680191a16) (w 0x16d457d801119f6 0x9c00a85610056 0x2eec0b983231776 0x35420c80ca802b))) (q (q (w 0x32b4031845d0a42 0x9a414688cf061e 0xb6c2da80e9017e 0x4427a803515b6) (w 0x213200fc2bb000a 0x14000843f06ce 0x186c4704001843a 0xdc03480ab007e)) (q (w 0x42da80bf14fe 0x3b4008801f0066 0xaec0278015000a 0x667d8afb0032) (w 0x744268367013d 0x874002847d08ca 0x91200dc5610036 0x2941b18115002e)))) (q (q (q (w 0x224c0b58c850312 0x353c012828d109a 0xc433c86450d2a 0x1a2c46581330102) (w 0xbf467886e50d12 0x16d405f802d00ba 0x1468482db0036 0x6415d821d002a)) (q (w 0x4030820519f6 0x33c200bc01115f6 0xbdc6a78071012a 0x18410280170066) (w 0x4457d8cfb0002 0x2eec00c82bb002a 0xa240bf803c8003 0x5e0008011002a))) (q (q (w 0x70c02682610271 0x1a5c68d836102c2 0xcc6a78cfb02c6 0x148c096810b0022) (w 0xa24055817f00f2 0x5c00a80050002 0x404b8079017e 0x240a000c3231776)) (q (w 0xa4040884d018e 0x5e0368728802b 0x6c407589771099 0x4400a8cf1002e) (w 0x610e8001000a 0x30ea00ac1b3032d 0x4458981fb001a 0x3600280010392))))))) (q (q (q (q (w 0x5e30d804f0f55 0x1c1568d9b174d 0x724001802f0406 0x2c52001c0050002) (w 0x7245898047034e 0x882003c0050002 0x31c09881e50352 0x40d9802901ae)) (q (w 0x540004019800a 0x11200ac05f000a 0x400281f5001a 0x158401189fa801b) (w 0x14185800d0042 0x5404080010086 0x7ec00b800a801b 0x1400081c91a8e))) (q (q (w 0x5e56e80148017 0x1be4303830f02e1 0x165402e84cd0006 0x33b4027884d017e) (w 0x1846a7821d15f6 0x10c68480111776 0x20400280010392 0x3400585b5002a)) (q (w 0xe2001cd0b002e 0x1c00280010392 0xc0400840038006 0xc3400a40038006) (w 0x21400c40038006 0x1400a80030366 0x1405980038002 0x4416d8b5f0002)))) (q (w 0x65a003c0050006 0xc0038001039a 0xe0048001800a 0x2002c00f0001) (w 0x14001884d0026 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h61 h95 h109 h117 h123 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4078 u126 126),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z917,(R u98 Z1841 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R Z401 u71 71),(R (R Z1179 u71 71) u95 95),(R u109 Z2096 109),Z3560⟩,⟨Z600,Z1370,Z2275,Z3881⟩,⟨Z778,(R (R Z1629 u31 31) u64 64),Z2626,Z3978⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4107,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z971 18),(R u98 Z1942 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u65 Z449 65),Z1216,(R u98 Z2157 98),Z3632⟩,⟨Z647,Z1420,(R u109 Z2357 109),Z3911⟩,⟨Z794,(R u98 (R u65 Z1692 65) 98),Z2681,Z4009⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4139,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1023,Z2019,Z3333⟩,⟨Z539,Z1265,(R Z2221 u123 123),Z3722⟩,⟨Z677,Z1440,(R u127 Z2428 127),Z3931⟩,⟨Z816,Z1769,(R u127 Z2850 127),Z4035⟩⟩,⟨⟨⟨Z288,Z4163,Z288,Z288⟩,(R u82 Z1108 82),Z2051,Z3467⟩,⟨Z559,(R u18 Z1303 18),Z2255,Z3830⟩,⟨Z721,Z1500,(R Z2537 u117 117),Z3954⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1801 34),(R u61 Z2919 61),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4086,(R u65 Z27 65),(R u65 Z27 65)⟩,Z948,Z1882,Z3111⟩,⟨(R u1 Z411 1),Z1190,(R u109 Z2109 109),Z3577⟩,⟨Z612,(R (R Z1390 u95 95) u123 123),(R u109 Z2315 109),Z3898⟩,⟨Z782,Z1644,(R Z2641 u123 123),Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4113 u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z985 18),(R u98 Z1949 98),(R u61 Z3187 61)⟩,⟨Z486,Z1223,Z2166,Z3641⟩,⟨Z652,Z1425,Z2368,Z3915⟩,⟨Z804,(R u34 (R Z1729 u2 2) 34),Z2693,(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4145,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1051,Z2028,Z3385⟩,⟨Z544,Z1274,Z2227,Z3760⟩,⟨Z702,Z1446,(R (R Z2459 u47 47) u64 64),Z3937⟩,⟨Z820,Z1779,(R (R Z2880 u55 55) u64 64),Z4041⟩⟩,⟨⟨(R u7 Z308 7),(R u82 Z1115 82),Z2055,Z3495⟩,⟨Z563,(R u82 Z1323 82),Z2259,Z3848⟩,⟨(R u7 Z735 7),Z1525,(R u34 (R u18 Z2560 18) 34),Z3962⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),(R (R Z2960 u123 123) u125 125),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4094 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,Z952,Z1905,(R (R Z3120 u123 123) u128 128)⟩,⟨(R u1 Z424 1),Z1200,(R u34 Z2131 34),Z3602⟩,⟨Z617,Z1395,(R (R u109 Z2326 109) u125 125),Z3902⟩,⟨Z786,(R (R Z1654 u95 95) u128 128),(R Z2646 u123 123),Z3992⟩⟩,⟨⟨⟨Z173,Z4120,Z173,Z173⟩,(R u82 Z1000 82),Z2005,Z3318⟩,⟨(R Z509 u66 66),Z1227,(R (R Z2195 u47 47) u59 59),Z3683⟩,⟨(R u109 Z657 109),Z1429,(R u127 Z2414 127),Z3919⟩,⟨Z808,(R u98 Z1735 98),Z2755,Z4021⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4152 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u117 117),Z2040,Z3445⟩,⟨Z548,Z1285,Z2231,Z3764⟩,⟨Z711,Z1479,Z2474,Z3942⟩,⟨Z824,Z1790,Z2904,Z4048⟩⟩,⟨⟨(R u7 Z320 7),(R u7 Z1135 7),Z2059,Z3506⟩,⟨Z588,(R u82 Z1331 82),Z2266,Z3860⟩,⟨Z757,Z1532,(R u98 (R u82 Z2586 82) 98),Z3968⟩,⟨(R u82 Z903 82),(R u98 Z1827 98),Z2966,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4101 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z963,(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨(R u65 Z441 65),Z1212,(R u98 Z2148 98),Z3617⟩,⟨Z621,Z1401,Z2342,Z3906⟩,⟨Z790,(R u34 (R u1 Z1663 1) 34),Z2670,Z4004⟩⟩,⟨⟨⟨Z184,Z4135,Z184,Z184⟩,(R u82 Z1010 82),(R Z2009 u71 71),Z3324⟩,⟨Z518,Z1234,Z2211,Z3706⟩,⟨(R u109 Z663 109),Z1436,(R u127 (R u109 Z2422 109) 127),Z3925⟩,⟨Z812,(R u98 (R Z1745 u66 66) 98),(R u127 Z2837 127),(R Z4029 u117 117)⟩⟩,⟨⟨⟨Z276,(R Z4158 u117 117),Z276,Z276⟩,(R u18 Z1081 18),Z2044,Z3462⟩,⟨Z555,(R u18 Z1296 18),Z2250,Z3794⟩,⟨Z716,(R (R Z1495 u95 95) u125 125),(R Z2485 u128 128),Z3948⟩,⟨Z829,Z1794,(R Z2909 u128 128),Z4052⟩⟩,⟨⟨Z391,Z1162,(R Z2089 u45 45),Z3540⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),Z2271,Z3864⟩,⟨(R (R Z774 u71 71) u95 95),(R Z1551 u126 126),(R (R Z2616 u55 55) u59 59),Z3974⟩,⟨(R u82 Z910 82),(R u98 Z1837 98),(R Z3013 u126 126),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4080,(R u65 Z24 65),(R u65 Z24 65)⟩,Z922,Z1850,(R (R Z3093 u59 59) u64 64)⟩,⟨(R Z402 u71 71),(R (R Z1180 u71 71) u95 95),(R u109 Z2102 109),Z3561⟩,⟨Z601,Z1375,(R u109 Z2303 109),Z3895⟩,⟨Z779,(R (R Z1630 u31 31) u64 64),Z2632,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4109 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z972 18),(R u98 Z1943 98),(R u61 Z3183 61)⟩,⟨(R u65 Z450 65),Z1217,(R u98 Z2158 98),Z3633⟩,⟨(R u109 Z648 109),Z1421,(R u109 Z2359 109),Z3912⟩,⟨Z795,(R u98 (R u65 Z1694 65) 98),Z2682,Z4010⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4140 u126 126),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1027,Z2020,Z3335⟩,⟨Z541,Z1267,(R Z2222 u123 123),Z3724⟩,⟨Z678,Z1441,Z2435,Z3933⟩,⟨Z817,Z1770,(R u127 Z2852 127),Z4037⟩⟩,⟨⟨⟨Z293,(R Z4164 u126 126),Z293,Z293⟩,(R u82 Z1109 82),Z2052,Z3488⟩,⟨Z560,(R u18 Z1308 18),Z2256,Z3831⟩,⟨Z722,Z1512,(R Z2539 u117 117),(R Z3956 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),Z2947,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4090,(R u65 Z28 65),(R u65 Z28 65)⟩,Z949,(R u109 Z1887 109),Z3113⟩,⟨(R u1 Z414 1),Z1191,Z2114,Z3578⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),(R u109 Z2320 109),Z3899⟩,⟨Z783,Z1646,(R Z2642 u123 123),Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z997 82),Z1958,(R u127 Z3260 127)⟩,⟨Z491,Z1224,Z2170,Z3642⟩,⟨(R u109 Z653 109),Z1426,Z2370,Z3916⟩,⟨Z805,(R u98 Z1730 98),Z2695,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4148,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1052,Z2029,Z3434⟩,⟨Z545,Z1277,Z2228,Z3761⟩,⟨Z703,Z1447,(R (R Z2460 u47 47) u64 64),Z3938⟩,⟨Z821,Z1780,(R (R Z2881 u55 55) u64 64),Z4043⟩⟩,⟨⟨(R u7 Z309 7),(R u82 Z1119 82),Z2056,Z3496⟩,⟨Z564,(R u82 Z1325 82),Z2261,Z3849⟩,⟨(R (R Z747 u31 31) u47 47),Z1527,(R u34 (R u18 Z2561 18) 34),Z3964⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R (R Z2961 u123 123) u125 125),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4096,(R u65 Z32 65),(R u65 Z32 65)⟩,Z960,(R u34 Z1916 34),(R Z3121 u123 123)⟩,⟨(R u1 Z426 1),Z1202,(R u34 Z2134 34),Z3613⟩,⟨Z618,Z1397,(R (R u109 Z2327 109) u125 125),Z3903⟩,⟨Z787,(R (R Z1655 u95 95) u128 128),Z2647,Z3994⟩⟩,⟨⟨⟨Z174,Z4122,Z174,Z174⟩,(R u82 Z1007 82),(R Z2006 u71 71),Z3319⟩,⟨(R Z510 u66 66),Z1228,(R (R Z2196 u47 47) u59 59),Z3684⟩,⟨Z658,Z1430,(R u127 Z2416 127),Z3921⟩,⟨Z809,(R u98 Z1736 98),Z2757,Z4023⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4153 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u117 117),Z2041,Z3449⟩,⟨Z550,Z1286,Z2232,Z3773⟩,⟨Z713,Z1481,Z2479,Z3944⟩,⟨Z825,Z1791,(R Z2906 u128 128),(R Z4049 u126 126)⟩⟩,⟨⟨(R u7 Z323 7),(R (R Z1151 u31 31) u55 55),Z2060,Z3517⟩,⟨Z590,(R u82 Z1332 82),Z2267,Z3861⟩,⟨(R (R Z771 u71 71) u95 95),Z1534,(R u98 (R u82 Z2587 82) 98),Z3969⟩,⟨(R u82 Z906 82),(R u98 Z1828 98),Z2990,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4102 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,Z966,(R u98 Z1936 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨(R u65 Z443 65),Z1213,(R u98 Z2151 98),Z3618⟩,⟨(R Z643 u45 45),Z1402,Z2344,Z3907⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2671,Z4006⟩⟩,⟨⟨⟨Z185,(R Z4136 u117 117),Z185,Z185⟩,(R u82 Z1011 82),(R Z2010 u71 71),Z3325⟩,⟨Z519,Z1235,(R Z2217 u123 123),Z3716⟩,⟨(R u109 Z664 109),Z1437,(R u127 (R u109 Z2424 109) 127),Z3927⟩,⟨Z813,Z1746,(R u127 Z2840 127),Z4030⟩⟩,⟨⟨⟨Z281,(R Z4159 u117 117),Z281,Z281⟩,(R u18 Z1087 18),Z2045,Z3463⟩,⟨Z556,(R u18 Z1297 18),Z2252,Z3823⟩,⟨Z718,(R (R Z1496 u95 95) u125 125),(R Z2486 u128 128),Z3949⟩,⟨(R u18 (R u1 Z833 1) 18),Z1795,(R Z2910 u128 128),Z4053⟩⟩,⟨⟨Z395,Z1168,(R u109 Z2091 109),Z3542⟩,⟨Z597,(R (R Z1366 u31 31) u59 59),Z2272,Z3866⟩,⟨(R (R Z775 u71 71) u95 95),(R Z1552 u126 126),Z2621,Z3975⟩,⟨(R u82 Z912 82),(R u98 Z1838 98),(R Z3016 u126 126),(R Z4074 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4081,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,Z1852,(R (R Z3094 u59 59) u64 64)⟩,⟨(R Z404 u71 71),(R (R Z1181 u71 71) u95 95),(R u109 Z2103 109),Z3572⟩,⟨Z605,Z1381,(R u109 Z2307 109),Z3896⟩,⟨Z780,(R (R Z1631 u31 31) u64 64),Z2633,Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4110,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z973 18),(R u98 Z1944 98),(R u61 Z3184 61)⟩,⟨Z471,Z1218,(R u98 Z2160 98),Z3637⟩,⟨Z650,Z1423,(R u109 Z2362 109),(R Z3913 u117 117)⟩,⟨Z796,(R u98 (R u65 Z1695 65) 98),Z2690,Z4012⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4143 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1039,Z2025,Z3337⟩,⟨Z542,Z1268,Z2223,Z3756⟩,⟨Z694,Z1442,Z2446,(R Z3935 u117 117)⟩,⟨Z818,Z1777,(R Z2855 u117 117),Z4038⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4166 u126 126),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z2053,Z3489⟩,⟨Z561,(R u82 Z1316 82),Z2257,Z3832⟩,⟨Z723,Z1514,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),Z2948,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4092,(R u65 Z29 65),(R u65 Z29 65)⟩,Z950,(R u109 Z1893 109),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z421 1),Z1192,(R u34 Z2122 34),Z3579⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),(R (R u109 Z2323 109) u125 125),Z3900⟩,⟨Z784,Z1649,(R Z2644 u123 123),Z3987⟩⟩,⟨⟨⟨(R Z139 u71 71),Z4117,(R Z139 u71 71),(R Z139 u71 71)⟩,(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z497,Z1225,(R (R Z2191 u47 47) u59 59),Z3644⟩,⟨(R u109 Z654 109),Z1427,(R Z2381 u126 126),(R Z3917 u126 126)⟩,⟨Z806,(R u98 Z1731 98),Z2696,Z4017⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4150,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,Z2031,Z3437⟩,⟨Z546,Z1280,Z2229,Z3762⟩,⟨Z706,(R u61 Z1457 61),Z2468,(R Z3939 u126 126)⟩,⟨Z822,Z1781,(R (R Z2883 u55 55) u64 64),Z4044⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1120 82),Z2057,Z3500⟩,⟨Z565,(R u82 Z1328 82),Z2262,Z3854⟩,⟨Z751,Z1528,(R u98 (R u82 Z2577 82) 98),Z3965⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),(R (R Z2964 u123 123) u125 125),(R Z4064 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4098,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z961,(R u34 Z1917 34),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u65 Z434 65),Z1210,(R u34 Z2137 34),Z3614⟩,⟨Z619,Z1399,(R (R u109 Z2328 109) u125 125),Z3904⟩,⟨Z788,(R (R Z1656 u95 95) u128 128),Z2652,Z3996⟩⟩,⟨⟨⟨Z175,(R Z4123 u126 126),Z175,Z175⟩,(R u82 Z1008 82),(R Z2007 u71 71),Z3321⟩,⟨Z512,Z1230,Z2200,Z3688⟩,⟨(R u109 Z659 109),Z1432,(R u127 Z2418 127),Z3923⟩,⟨Z810,(R u98 Z1737 98),Z2795,Z4025⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4156,(R Z244 u71 71),(R Z244 u71 71)⟩,(R Z1075 u117 117),Z2042,Z3452⟩,⟨Z551,Z1288,Z2233,Z3774⟩,⟨Z714,Z1490,(R Z2482 u128 128),Z3945⟩,⟨Z826,Z1792,(R Z2907 u128 128),Z4050⟩⟩,⟨⟨Z353,Z1156,Z2063,Z3536⟩,⟨Z593,Z1341,Z2268,Z3862⟩,⟨(R Z772 u71 71),Z1538,Z2594,Z3970⟩,⟨(R u82 Z907 82),(R u98 Z1829 98),Z2994,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4103,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z967,(R u98 Z1937 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨(R u65 Z446 65),Z1214,(R u98 Z2152 98),Z3619⟩,⟨Z645,Z1404,Z2345,Z3909⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2678,(R Z4007 u117 117)⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,(R u82 Z1012 82),Z2011,Z3327⟩,⟨Z522,Z1260,Z2218,Z3719⟩,⟨Z665,Z1438,(R u127 Z2425 127),Z3928⟩,⟨Z814,Z1751,(R u127 Z2841 127),(R Z4033 u126 126)⟩⟩,⟨⟨⟨Z282,(R Z4160 u117 117),Z282,Z282⟩,(R u82 Z1103 82),Z2046,Z3464⟩,⟨Z557,(R u18 Z1299 18),Z2253,Z3828⟩,⟨Z719,(R (R Z1497 u95 95) u125 125),(R Z2487 u128 128),Z3950⟩,⟨(R u18 (R u1 Z836 1) 18),Z1796,(R Z2911 u128 128),Z4054⟩⟩,⟨⟨Z399,(R (R Z1176 u71 71) u95 95),Z2093,Z3543⟩,⟨Z598,(R (R Z1367 u31 31) u59 59),Z2273,Z3868⟩,⟨(R (R Z776 u71 71) u95 95),Z1606,Z2623,(R Z3976 u117 117)⟩,⟨(R u82 Z914 82),(R u98 Z1839 98),(R Z3017 u126 126),Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,(R u109 Z1880 109),(R (R Z3096 u59 59) u64 64)⟩,⟨Z405,Z1182,Z2106,Z3575⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),(R u109 Z2309 109),Z3897⟩,⟨Z781,Z1643,Z2639,Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4112,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),(R u98 Z1948 98),(R u61 Z3185 61)⟩,⟨Z472,Z1222,(R u98 Z2161 98),Z3639⟩,⟨(R u109 Z651 109),Z1424,(R u109 Z2364 109),Z3914⟩,⟨Z797,(R u34 Z1720 34),Z2691,Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4144 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1048,Z2026,Z3339⟩,⟨Z543,Z1273,Z2224,Z3758⟩,⟨Z701,Z1444,(R (R Z2458 u47 47) u64 64),Z3936⟩,⟨Z819,Z1778,Z2859,Z4039⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4167 u126 126),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),Z2054,Z3493⟩,⟨Z562,(R u82 Z1319 82),Z2258,Z3847⟩,⟨Z724,Z1516,(R u34 (R u18 Z2557 18) 34),(R Z3960 u126 126)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),(R Z4060 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4093 u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,Z951,(R Z1901 u117 117),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u1 Z423 1),Z1197,(R u34 Z2128 34),Z3587⟩,⟨Z616,Z1394,(R (R u109 Z2325 109) u125 125),Z3901⟩,⟨Z785,(R Z1653 u95 95),(R Z2645 u123 123),Z3988⟩⟩,⟨⟨⟨Z172,(R Z4119 u117 117),Z172,Z172⟩,(R u82 Z999 82),Z1996,Z3317⟩,⟨Z498,Z1226,(R (R Z2193 u47 47) u59 59),Z3680⟩,⟨Z656,Z1428,(R u127 (R u109 Z2411 109) 127),Z3918⟩,⟨Z807,(R u98 Z1732 98),Z2697,Z4019⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4151 u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1063,Z2039,Z3439⟩,⟨Z547,Z1282,Z2230,Z3763⟩,⟨Z707,Z1478,Z2472,Z3940⟩,⟨Z823,Z1789,(R (R Z2884 u55 55) u64 64),(R Z4045 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z1129,Z2058,Z3505⟩,⟨Z587,(R u82 Z1329 82),Z2265,Z3858⟩,⟨Z754,Z1529,(R u98 (R u82 Z2583 82) 98),Z3966⟩,⟨(R u82 Z902 82),(R u98 Z1826 98),Z2965,Z4066⟩⟩⟩,⟨⟨⟨⟨Z88,Z4100,Z88,Z88⟩,Z962,(R u34 Z1922 34),(R Z3123 u128 128)⟩,⟨(R u65 Z437 65),Z1211,(R u98 Z2145 98),Z3616⟩,⟨Z620,Z1400,Z2329,Z3905⟩,⟨Z789,(R (R Z1657 u95 95) u128 128),Z2664,Z4000⟩⟩,⟨⟨⟨Z176,Z4134,Z176,Z176⟩,(R u82 Z1009 82),(R Z2008 u71 71),Z3323⟩,⟨Z513,Z1231,Z2205,Z3703⟩,⟨(R u109 Z660 109),Z1433,(R u127 (R u109 Z2420 109) 127),Z3924⟩,⟨Z811,(R u98 Z1739 98),(R (R Z2804 u117 117) u126 126),Z4027⟩⟩,⟨⟨⟨Z275,(R Z4157 u126 126),Z275,Z275⟩,Z1076,Z2043,Z3460⟩,⟨Z554,(R u18 Z1290 18),Z2242,Z3787⟩,⟨Z715,(R Z1494 u95 95),(R Z2484 u128 128),Z3946⟩,⟨Z827,Z1793,Z2908,Z4051⟩⟩,⟨⟨(R u7 Z363 7),Z1159,Z2064,Z3539⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),Z2269,Z3863⟩,⟨(R Z773 u95 95),Z1540,Z2604,Z3972⟩,⟨(R u82 Z909 82),(R u98 Z1836 98),Z2995,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4105,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z970,(R u98 Z1938 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u65 Z447 65),Z1215,(R u98 Z2154 98),Z3620⟩,⟨Z646,Z1413,(R u109 Z2356 109),Z3910⟩,⟨Z793,(R u98 (R u65 Z1689 65) 98),Z2680,(R Z4008 u117 117)⟩⟩,⟨⟨⟨Z187,Z4138,Z187,Z187⟩,Z1021,Z2016,Z3328⟩,⟨Z531,Z1262,(R Z2219 u123 123),Z3721⟩,⟨Z671,Z1439,(R u127 Z2427 127),Z3929⟩,⟨Z815,Z1763,(R u127 Z2849 127),Z4034⟩⟩,⟨⟨⟨Z287,(R (R Z4161 u117 117) u126 126),Z287,Z287⟩,(R u82 Z1107 82),Z2047,Z3465⟩,⟨Z558,(R u18 Z1302 18),Z2254,Z3829⟩,⟨Z720,(R (R Z1499 u95 95) u125 125),Z2513,Z3952⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),Z2912,Z4056⟩⟩,⟨⟨(R Z400 u71 71),(R Z1177 u95 95),Z2094,Z3559⟩,⟨Z599,Z1369,Z2274,Z3875⟩,⟨Z777,(R (R Z1628 u31 31) u64 64),Z2624,Z3977⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1840 98),Z3071,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
