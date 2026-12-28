import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1876032) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879702695) (lf 972895731106496662) (lf 3359007)) (node (node (lf 117108525670547) (lf 16644964472) (lf 117108525670547) (lf 117108525670547)) (lf 828762948696850582) (lf 6376087583) (lf 3440987)) (node (lf 102815008776331) (lf 851282596235411612) (lf 129758144512202) (lf 10939990040)) (node (lf 56628540203047) (lf 15906480331) (lf 9150688575524852891828) (lf 14362632278))) (node (node (node (lf 13355901063) (lf 14362984534) (lf 13355901063) (lf 13355901063)) (lf 63225878470707) (lf 136903762043081) (lf 3506479)) (node (lf 47832447049751) (lf 94298575369917379513745432) (lf 1876195) (lf 3457383)) (node (lf 6936696433977169445004) (lf 614467) (lf 139104396091565) (lf 86871887822876)) (node (lf 7046766631) (lf 63228026216531) (lf 136905574121688) (lf 16912769148))) (node (node (node (lf 112711552835723) (lf 133055269191766) (lf 112711552835723) (lf 112711552835723)) (lf 3825639475) (lf 12765570287405265141786) (lf 3440955)) (node (lf 6715326495144419672198) (lf 1414163272302936090) (lf 1044962122311188646) (lf 3285391)) (node (lf 10671579287) (lf 113812943986823) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 129204361732267) (lf 1089990970954121427) (lf 139104664395965) (lf 102266795671606))) (node (node (node (lf 3422740499) (lf 16241279077) (lf 3422740499) (lf 3422740499)) (lf 1499191) (lf 8389369885) (lf 3293509)) (node (lf 50029859659795) (lf 68723839311931) (lf 136904835670185) (lf 3539321)) (node (lf 1859747) (lf 1486237360089219082) (lf 66528306159669) (lf 16107421726)) (node (lf 11611234445) (lf 16443416725) (lf 3187075) (lf 13825949754)))) (node (node (node (node (lf 1204363) (lf 16241279040) (lf 1204363) (lf 1204363)) (lf 11745452175) (lf 118211594469526) (lf 3490079)) (node (node (lf 954862087519248530) (lf 138555109113976) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524279136309) (lf 1859683) (lf 3293533)) (node (lf 120409073868939) (lf 1532063) (lf 129207784521898) (lf 10201071640)) (node (lf 100616656707719) (lf 15906480269) (lf 66528306077785) (lf 1876131))) (node (node (node (lf 2885902347) (lf 15436726374) (lf 2885902347) (lf 2885902347)) (lf 133602945179827) (lf 136903761928345) (lf 3309875)) (node (lf 87421443301523) (lf 136901614297257) (lf 1892455) (lf 3260777)) (node (lf 8117414155484147122316) (lf 1679561) (lf 9298226494919463764140) (lf 100066027552796)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 136904768684216) (lf 11677491246))) (node (node (node (lf 113810124955787) (lf 15369715802) (lf 113810124955787) (lf 113810124955787)) (lf 7852204085) (lf 120410684874907) (lf 3277117)) (node (lf 1253401) (lf 12685107355) (lf 1908841) (lf 3424627)) (node (lf 88521357631641) (lf 118211393151111) (lf 134706483716307) (lf 95668115193886)) (node (lf 129204361715851) (lf 1744981) (lf 139104597278908) (lf 117659958689846))) (node (node (node (lf 10134659219) (lf 16912449637) (lf 10134659219) (lf 10134659219)) (lf 30239992635415) (lf 139103053766861) (lf 3162443)) (node (lf 50031738707987) (lf 68723839311925) (lf 1925227) (lf 3391869)) (node (lf 1482915) (lf 113813212455051) (lf 112434676543674628493180980) (lf 11677319203)) (node (lf 15906250925) (lf 48934106587159) (lf 3326211) (lf 15369453626)))) (node (node (node (node (lf 1105927) (lf 14362001475) (lf 1105927) (lf 1105927)) (lf 97318457409704) (lf 5973401625) (lf 3227941)) (node (lf 30238650343447) (lf 31339772715033) (lf 133606435250403) (lf 3440993)) (node (lf 1286173) (lf 102266796621982) (lf 1639378441399468076) (lf 119856968712216)) (node (lf 127005338427527) (lf 113813011087502) (lf 13872528070710125199448) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 16644685944) (lf 13624254603) (lf 13624254603)) (lf 133602945163411) (lf 1794139) (lf 3424567)) (node (lf 100615582834823) (lf 833265998702641304) (lf 1612345848116297798) (lf 3391851)) (node (lf 1288081172555055126) (lf 1876173) (lf 132506990739632) (lf 13825703964)) (node (lf 1400875) (lf 118211795902611) (lf 68727329366077) (lf 11677769774))) (node (node (node (lf 113811198697607) (lf 133055537627226) (lf 113811198697607) (lf 113811198697607)) (lf 12148170901) (lf 120960977551514) (lf 3440961)) (node (lf 972878684850667668) (lf 12550824091) (lf 136905372803303) (lf 3277173)) (node (lf 1335331) (lf 1035941177416278150) (lf 134156727894226) (lf 10603749406)) (node (lf 8633859947400709554314) (lf 7852466261) (lf 25636634718) (lf 126456051843126))) (node (node (node (lf 10403111059) (lf 133056342933606) (lf 10403111059) (lf 10403111059)) (lf 1396146124410372118) (lf 139103053652125) (lf 3342675)) (node (lf 120407194837147) (lf 68723570745373) (lf 1630362445917470794) (lf 3408255)) (node (lf 1482925) (lf 129207314800843) (lf 136905641320629) (lf 12482723875)) (node (lf 1433647) (lf 12617996333166656897046) (lf 3514795) (lf 133053390143546)))) (node (node (node (node (lf 10134610055) (lf 1966147) (lf 10134610055) (lf 10134610055)) (lf 32439284441139) (lf 8120901657) (lf 3359023)) (node (lf 47830836371475) (lf 66524816023605) (lf 827491) (lf 3162467)) (node (lf 103914386186389) (lf 175930450911292) (lf 139104127639757) (lf 16107372568)) (node (lf 8486285992611741450374) (lf 1728595) (lf 136905641238745) (lf 16241680498))) (node (node (node (lf 11476885643) (lf 15369683030) (lf 11476885643) (lf 11476885643)) (lf 8929043885775664726162) (lf 50033349713947) (lf 3211577)) (node (lf 118209782145171) (lf 33539064422427) (lf 128108608643271) (lf 3539307)) (node (lf 1288081172555055126) (lf 56630687883271) (lf 132506990739632) (lf 126454307012636)) (node (lf 32438747488267) (lf 133605361377491) (lf 14020102025498824769596) (lf 16107552814))) (node (node (node (lf 927837191354310794) (lf 15436914790) (lf 927837191354310794) (lf 927837191354310794)) (lf 16443187381) (lf 8389369947) (lf 3547567)) (node (lf 32437673631771) (lf 1548349) (lf 136904835915945) (lf 3375481)) (node (lf 811043) (lf 15638143177) (lf 133605831098546) (lf 10604027934)) (node (lf 7315234859) (lf 16443416787) (lf 1056889) (lf 136351656640566))) (node (node (node (lf 14161240211) (lf 133056611369066) (lf 14161240211) (lf 14161240211)) (lf 12416639127) (lf 778331) (lf 3539287)) (node (lf 120407060603019) (lf 139100906021037) (lf 130307900334283) (lf 3539327)) (node (lf 1368103) (lf 981897982156300426) (lf 139104933028053) (lf 1335363)) (node (lf 20267261990) (lf 119311441748119) (lf 3211543) (lf 1687616))))) (node (node (node (node (node (lf 1138823) (lf 15435874368) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 118761685926038) (lf 3408159)) (node (node (lf 99516339658901) (lf 16913399932) (lf 99516339658901) (lf 99516339658901)) (lf 1515577) (lf 6376054815) (lf 3490139)) (node (lf 120407194820747) (lf 1135011022429913260) (lf 129758144512170) (lf 95667712540696)) (node (lf 56628003266567) (lf 13758980237) (lf 9298262528114529304756) (lf 14630469667))) (node (node (node (lf 13356032135) (lf 14631419994) (lf 13356032135) (lf 13356032135)) (lf 63225610002451) (lf 119311441666201) (lf 3522863)) (node (lf 47832446984199) (lf 94300641405253634983526424) (lf 1908965) (lf 3539303)) (node (lf 8117288054694580748428) (lf 680003) (lf 132507057627309) (lf 10469269532)) (node (lf 7046897705) (lf 50033618214931) (lf 136905574121656) (lf 100067235512366))) (node (node (node (lf 112711552966797) (lf 136353804124246) (lf 112711552966797) (lf 112711552966797)) (lf 4094074931) (lf 121510733439179) (lf 3473723)) (node (lf 7895918115861830975622) (lf 1414162721943142426) (lf 1044962122311188646) (lf 3482023)) (node (lf 10671579279) (lf 127008023060679) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 129205167038635) (lf 981902380739747986) (lf 139104127525053) (lf 12214337590))) (node (node (node (lf 5570224147) (lf 16242221170) (lf 5570224147) (lf 5570224147)) (lf 31339772796967) (lf 12839492372788973043740) (lf 3342661)) (node (lf 32437673615371) (lf 68723570860077) (lf 8855486620552901755048) (lf 3187075)) (node (lf 10773348927599370633250) (lf 1486246156182241290) (lf 68727329415253) (lf 133051511095326)) (node (lf 15906218155) (lf 9003002018649834406036) (lf 3195139) (lf 117660227125306)))) (node (node (node (node (lf 1335435) (lf 16643981376) (lf 1335435) (lf 1335435)) (lf 11745419407) (lf 1777753) (lf 3522847)) (node (lf 1237015) (lf 35737953558569) (lf 63229100089443) (lf 3318163)) (node (lf 6862900449933387776138) (lf 1499311) (lf 1941613) (lf 10201096216)) (node (lf 127005875314855) (lf 1062970472097464460) (lf 66528306077753) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 15705161834) (lf 5033385995) (lf 5033385995)) (lf 133603213615283) (lf 1117012018962530504) (lf 3326259)) (node (lf 100615582834835) (lf 136901614297241) (lf 57731273482311) (lf 3309929)) (node (lf 8117414157133615890572) (lf 1745097) (lf 9298240007367613317292) (lf 102265050841116)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 1121530463204868280) (lf 13825851438))) (node (node (node (lf 113811198697611) (lf 126458467762266) (lf 113811198697611) (lf 113811198697611)) (lf 7852236853) (lf 120960977617098) (lf 3350935)) (node (lf 10330573028832560988180) (lf 103916399648939) (lf 66527500754985) (lf 3506547)) (node (lf 10805821596) (lf 127007486173319) (lf 134706483716275) (lf 100066161770526)) (node (lf 129205167022219) (lf 5973385299) (lf 139104060407996) (lf 119858981978166))) (node (node (node (lf 10403094675) (lf 16913309820) (lf 10403094675) (lf 10403094675)) (lf 1396146674501828646) (lf 121510733389981) (lf 3342667)) (node (lf 50031738707979) (lf 35738221912093) (lf 59930565173323) (lf 3416479)) (node (lf 1417385) (lf 129207314784459) (lf 112434676557187076642734132) (lf 11678277678)) (node (lf 12684992653) (lf 48934106488855) (lf 3350935) (lf 126456320278586)))) (node (node (node (node (lf 2617434119) (lf 14630469699) (lf 2617434119) (lf 2617434119)) (lf 131953275027628) (lf 66526426882073) (lf 3260709)) (node (lf 47830836387863) (lf 66524279136297) (lf 1053968771944571042) (lf 3490145)) (node (lf 51131384569877) (lf 175926223011896) (lf 139104396091627) (lf 10201374744)) (node (lf 127005875298439) (lf 13893189774) (lf 13872528070710125199416) (lf 1966115))) (node (node (node (lf 10403045515) (lf 16913121404) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 51133398278219) (lf 3473719)) (node (lf 118207768879239) (lf 1531963) (lf 1612345848116297766) (lf 3441003)) (node (lf 1288081172555055126) (lf 1876181) (lf 132506990739632) (lf 117658213859356)) (node (lf 32438747504683) (lf 133605361361107) (lf 68727329235005) (lf 15369355310))) (node (node (node (lf 113811198828687) (lf 136354072559706) (lf 113811198828687) (lf 113811198828687)) (lf 16443154611) (lf 120410617757850) (lf 3473729)) (node (lf 972878685320454294) (lf 12550758555) (lf 132506789404873) (lf 3309941)) (node (lf 319523) (lf 1035945575462789254) (lf 134156727894194) (lf 13825720350)) (node (lf 8633913990596238000266) (lf 7852499029) (lf 8658067577) (lf 128655075131446))) (node (node (node (lf 12013723795) (lf 136354877866086) (lf 12013723795) (lf 12013723795)) (lf 12416639155) (lf 1135028616763703500) (lf 3359063)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 1630362445917470762) (lf 3441023)) (node (lf 1876141) (lf 120410416439435) (lf 139104664576213) (lf 12483584058)) (node (lf 166029410254886) (lf 12617996333166656798742) (lf 3547567) (lf 136351925076026)))) (node (node (node (node (lf 11208351879) (lf 16241279043) (lf 11208351879) (lf 11208351879)) (lf 63225610018867) (lf 12691900403601495457816) (lf 3408175)) (node (lf 47832446984211) (lf 35737953443865) (lf 860261) (lf 3342691)) (node (lf 121506840682645) (lf 175930450911288) (lf 139104127639725) (lf 133051108442136)) (node (lf 8486322024707295297670) (lf 50033618231379) (lf 136905641238713) (lf 16643981347))) (node (node (node (lf 13624369291) (lf 126458199326806) (lf 13624369291) (lf 13624369291)) (lf 8929061900174174208146) (lf 12765570287955625001034) (lf 3326265)) (node (lf 118208171532423) (lf 32439015923739) (lf 128108608413863) (lf 3244397)) (node (lf 10805829787) (lf 1468229558381068294) (lf 1990771) (lf 128653330300956)) (node (lf 58827831894059) (lf 120410953375891) (lf 14020102025498287898684) (lf 133052584837166))) (node (node (node (lf 927837191354310790) (lf 15704342629) (lf 927837191354310790) (lf 927837191354310790)) (lf 16443220149) (lf 6241869853) (lf 3178821)) (node (lf 50029859676187) (lf 35738222026805) (lf 136905372803273) (lf 3424633)) (node (lf 1368227) (lf 127557845983430) (lf 2007157) (lf 15369224222)) (node (lf 7315365933) (lf 14832836821) (lf 8658034753) (lf 138550679928886))) (node (node (node (lf 14161436819) (lf 136355146301546) (lf 14161436819) (lf 14161436819)) (lf 12282388631) (lf 778327) (lf 3293529)) (node (lf 120409073885339) (lf 139100906021021) (lf 130307900334251) (lf 85772107743256)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 139104933028021) (lf 1687587)) (node (lf 166029410254886) (lf 119311441649815) (lf 3424537) (lf 14362001472))))) (node (node (node (node (node (lf 1204359) (lf 15704342592) (lf 1204359) (lf 1204359)) (lf 11879702671) (lf 972895731106496662) (lf 3440927)) (node (node (lf 117110136348821) (lf 136355683172466) (lf 117110136348821) (lf 117110136348821)) (lf 35737953558581) (lf 761945) (lf 3539291)) (node (lf 120409073901723) (lf 1532087) (lf 129758144315562) (lf 100065759117336)) (node (lf 56628540137479) (lf 15906611405) (lf 9298276040562678857908) (lf 14631067738))) (node (node (node (lf 891803995751956615) (lf 1687653) (lf 891803995751956615) (lf 891803995751956615)) (lf 63225878437907) (lf 136903762043033) (lf 3162419)) (node (lf 84022336846697872777953286) (lf 94300641436780481642561560) (lf 1941733) (lf 3178857)) (node (lf 8117414157133615939732) (lf 811075) (lf 139104127393965) (lf 10940022812)) (node (lf 11879653543) (lf 63227757748243) (lf 136905573990584) (lf 102266258800686))) (node (node (node (lf 112161729912970) (lf 138552827412566) (lf 112161729912970) (lf 112161729912970)) (lf 7852171315) (lf 121510733439131) (lf 3506491)) (node (lf 7896026202252887867526) (lf 12685107379) (lf 127558852591782) (lf 3359091)) (node (lf 10671546511) (lf 118210990497927) (lf 1666395641519685682) (lf 10603487262)) (node (lf 129204227498123) (lf 1089988771796639890) (lf 139104597410012) (lf 12214362166))) (node (node (node (lf 5570256915) (lf 16643981413) (lf 5570256915) (lf 5570256915)) (lf 31339772796951) (lf 139103053766869) (lf 3162439)) (node (lf 50029859659787) (lf 68723570860061) (lf 9150634525732254580904) (lf 3219847)) (node (lf 1384611) (lf 120410416455883) (lf 68727329415221) (lf 136350046027806)) (node (lf 12685025453) (lf 1761367) (lf 3260675) (lf 119859250413626)))) (node (node (node (node (lf 1335443) (lf 16912449600) (lf 1335443) (lf 1335443)) (lf 132503030849709) (lf 5973401685) (lf 3178789)) (node (lf 17044108140563) (lf 35737953558553) (lf 106993846205060452603936802) (lf 3375457)) (node (lf 8043492070650799079562) (lf 1499295) (lf 68726792478765) (lf 13825671192)) (node (lf 127004935774343) (lf 113813078204559) (lf 66528305946681) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 1966286) (lf 5033517067) (lf 5033517067)) (lf 133602810945683) (lf 977398781112287384) (lf 3359031)) (node (lf 118207768879251) (lf 136901614280857) (lf 57731273482279) (lf 3342697)) (node (lf 1302559) (lf 1876169) (lf 132507057856689) (lf 10469507100)) (node (lf 15637815465) (lf 120410953392339) (lf 2072701) (lf 117659421818926))) (node (node (node (lf 96217938911367) (lf 128657491050586) (lf 96217938911367) (lf 96217938911367)) (lf 12416622771) (lf 990912328639266970) (lf 3375425)) (node (lf 972865490711134356) (lf 103916399648923) (lf 1621353597059760168) (lf 3539315)) (node (lf 10805821592) (lf 127008023044231) (lf 134706483585203) (lf 102265185058846)) (node (lf 6862972516324592599178) (lf 6241820755) (lf 1139544861982818492) (lf 12214640694))) (node (node (node (lf 12013707411) (lf 128658296356966) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828630) (lf 139103053766813) (lf 3162451)) (node (lf 87421711769747) (lf 68723839311917) (lf 59930564976683) (lf 3359103)) (node (lf 1482921) (lf 120410282221707) (lf 139104933028083) (lf 12214255651)) (node (lf 15906349229) (lf 47834326425623) (lf 3449251) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 131953275027624) (lf 8120901717) (lf 3309861)) (node (lf 47832447000599) (lf 66524279136281) (lf 1089997568963535010) (lf 3514795)) (node (lf 1279072875734867994) (lf 1441222253865304120) (lf 132507057873101) (lf 126454038577176)) (node (lf 6715398561535624495238) (lf 13893157006) (lf 13872528070710125068344) (lf 1966243))) (node (node (node (lf 11476787339) (lf 119861129461846) (lf 11476787339) (lf 11476787339)) (lf 6863008549520194945170) (lf 51133398278171) (lf 3506487)) (node (lf 118209782161559) (lf 33539064487979) (lf 1612345848116068390) (lf 3457387)) (node (lf 157236471259162) (lf 125358554317000) (lf 16175169712) (lf 119857237147676)) (node (lf 58827026571307) (lf 120410819158163) (lf 14020102025498824900700) (lf 126455514972206))) (node (node (node (lf 783713206178758790) (lf 138553095848026) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685090997) (lf 1810525) (lf 3506497)) (node (lf 972878685320454292) (lf 102816351084699) (lf 132506789404841) (lf 3342709)) (node (lf 352291) (lf 14564270279) (lf 134156727763122) (lf 117658348077086)) (node (lf 1417261) (lf 14564368595) (lf 1056893) (lf 16107618358))) (node (node (node (lf 14161207443) (lf 138553901154406) (lf 14161207443) (lf 14161207443)) (lf 101717107957911) (lf 995415378645057692) (lf 3424599)) (node (lf 120407060603027) (lf 139100906021045) (lf 1630362445917274154) (lf 3473791)) (node (lf 1876149) (lf 129206509461643) (lf 139104664576181) (lf 524323)) (node (lf 166029410254886) (lf 12617996332616565440534) (lf 3383707) (lf 138550948364346)))) (node (node (node (node (lf 13355835527) (lf 16643981379) (lf 13355835527) (lf 13355835527)) (lf 63225878454323) (lf 136903762043093) (lf 3440943)) (node (lf 30238650327047) (lf 66524816023593) (lf 893029) (lf 3359079)) (node (lf 121508719763613) (lf 1441222253865304120) (lf 130307900154029) (lf 136349643374616)) (node (lf 1384489) (lf 63227757764691) (lf 136905641107641) (lf 16644333688))) (node (node (node (lf 13624500363) (lf 128657222615126) (lf 13624500363) (lf 13624500363)) (lf 8929061901273685835922) (lf 12765570287955625000986) (lf 3359035)) (node (lf 118209782210711) (lf 1414163272303001642) (lf 127558852821190) (lf 3309933)) (node (lf 10805829783) (lf 118211393167559) (lf 64329148424243) (lf 16107405340)) (node (lf 58827026554891) (lf 133605092909203) (lf 139104664527069) (lf 136351119769646))) (node (node (node (lf 1204243) (lf 1966181) (lf 1204243) (lf 1204243)) (lf 16443154581) (lf 68725718605853) (lf 3195205)) (node (lf 50031738724379) (lf 35738222026797) (lf 136905372803241) (lf 3449251)) (node (lf 1400995) (lf 1663051) (lf 68727597867123) (lf 126454441230366)) (node (lf 11879686315) (lf 16443449557) (lf 1056833) (lf 12482773050))) (node (node (node (lf 7748434236364146507923) (lf 138554169589866) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617327796375) (lf 778271) (lf 3359067)) (node (lf 102815008776339) (lf 139100905971869) (lf 130307900137643) (lf 86871619387416)) (node (lf 56628003282983) (lf 1053962173263995018) (lf 136905641074869) (lf 1687715)) (node (lf 11879702699) (lf 118211661586583) (lf 3391773) (lf 14630469696))))) (node (node (node (node (node (lf 1335431) (lf 1966144) (lf 1335431) (lf 1335431)) (lf 11745452199) (lf 118761685827734) (lf 3473695)) (node (node (lf 954862087250813074) (lf 138554706460786) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772813337) (lf 1585337443887579224) (lf 3244381)) (node (lf 120409073868947) (lf 1532079) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 127005338443943) (lf 14832738445) (lf 2039929) (lf 1335397))) (node (node (node (lf 1138699) (lf 1876174) (lf 1138699) (lf 1138699)) (lf 92484965266054652776169490) (lf 136903762026649) (lf 3277107)) (node (lf 84023517546404981246148614) (lf 136901614297269) (lf 2007269) (lf 3211625)) (node (lf 8117414157133615939724) (lf 178127595274306) (lf 8855504637150434525356) (lf 95667980976156)) (node (lf 12416524455) (lf 63228026183699) (lf 1121530463204868280) (lf 11677466670))) (node (node (node (lf 96217938911371) (lf 14630559834) (lf 96217938911371) (lf 96217938911371)) (lf 4094107701) (lf 121510733373595) (lf 3522875)) (node (lf 7896026205551422750854) (lf 12685107371) (lf 127008761233574) (lf 3391859)) (node (lf 720663361889681550) (lf 127008023109831) (lf 1666395090623021106) (lf 10940039198)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 139104597409980) (lf 13825916982))) (node (node (node (lf 5570453523) (lf 16644874360) (lf 5570453523) (lf 5570453523)) (lf 31339772698647) (lf 121510733455517) (lf 3342663)) (node (lf 50031738740763) (lf 35738221977629) (lf 9150666052578913616040) (lf 3375485)) (node (lf 1417379) (lf 129206509478091) (lf 112434528969722038816768052) (lf 138549069316126)) (node (lf 11879686285) (lf 48934106587207) (lf 3293443) (lf 12483076154)))) (node (node (node (node (lf 89070240874630) (lf 1687619) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849705) (lf 8120901719) (lf 3195173)) (node (lf 17044108140551) (lf 66524816023607) (lf 106994141352965631956762658) (lf 3408225)) (node (lf 8043618172539877081226) (lf 1433759) (lf 1639370194860933164) (lf 117657945423896)) (node (lf 127005875364007) (lf 13893189830) (lf 66527500640313) (lf 15704342563))) (node (node (node (lf 10403029131) (lf 16242032754) (lf 10403029131) (lf 10403029131)) (lf 133603213631667) (lf 1117012018828214424) (lf 3408183)) (node (lf 118208171548823) (lf 136901614182553) (lf 57731273252903) (lf 3359083)) (node (lf 157232243359766) (lf 1745101) (lf 16175169768) (lf 10469531676)) (node (lf 15637881001) (lf 133605092925651) (lf 68727329366109) (lf 119858445107246))) (node (node (node (lf 113810124955783) (lf 16107913306) (lf 113810124955783) (lf 113810124955783)) (lf 12685058227) (lf 120960977617050) (lf 3408193)) (node (lf 7969822190145161576596) (lf 12550824107) (lf 1621361843598295080) (lf 3178869)) (node (lf 10805805208) (lf 963883583378350214) (lf 133605898215603) (lf 10603724830)) (node (lf 8633913991695816810658) (lf 7852433491) (lf 1056863) (lf 15369420854))) (node (node (node (lf 14161191059) (lf 16108011622) (lf 14161191059) (lf 14161191059)) (lf 1396146674501730326) (lf 139103053717661) (lf 3293523)) (node (lf 87421711769739) (lf 68723839311901) (lf 58830516477995) (lf 3383707)) (node (lf 1876137) (lf 129206375243915) (lf 136905641320661) (lf 12215148598)) (node (lf 15906218125) (lf 12617996333166656897094) (lf 3482023) (lf 16107651130)))) (node (node (node (node (lf 4765048839) (lf 15704342595) (lf 4765048839) (lf 4765048839)) (lf 1466419) (lf 5973385241) (lf 3326245)) (node (lf 30238650327059) (lf 35737953542169) (lf 1089999767986790562) (lf 3539297)) (node (lf 88521223397525) (lf 1441222253865304120) (lf 132507057873069) (lf 128653061865496)) (node (lf 8486322024707362447522) (lf 113813011087502) (lf 13872528070709319761976) (lf 16241279011))) (node (node (node (lf 13624270987) (lf 14362124374) (lf 13624270987) (lf 13624270987)) (lf 8929061901273753084066) (lf 51133398212635) (lf 3522871)) (node (lf 118208171532435) (lf 33539064487963) (lf 1612345298024710182) (lf 3506539)) (node (lf 157236471259158) (lf 1630279) (lf 16175136944) (lf 10469810204)) (node (lf 58827831877675) (lf 133604958691475) (lf 14020102025498824900668) (lf 128654538260526))) (node (node (node (lf 927837190347636870) (lf 15435874405) (lf 927837190347636870) (lf 927837190347636870)) (lf 12416622741) (lf 6241869909) (lf 3522881)) (node (lf 1269787) (lf 846779546229620890) (lf 136904835915977) (lf 3252619)) (node (lf 417827) (lf 15638012103) (lf 1099011914909499570) (lf 119857371365406)) (node (lf 4094009387) (lf 14832804051) (lf 8658067521) (lf 133053121708086))) (node (node (node (lf 12013756563) (lf 16108044394) (lf 12013756563) (lf 12013756563)) (lf 12416639143) (lf 1135028616360984732) (lf 3490135)) (node (lf 102814874558603) (lf 103916399599773) (lf 1630361895557480490) (lf 3506559)) (node (lf 1026919682631073954) (lf 129207314768011) (lf 134706483601589) (lf 1335360)) (node (lf 20267261994) (lf 119311441748167) (lf 3162391) (lf 548928)))) (node (node (node (node (lf 11208417415) (lf 16912449603) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 119311441764505) (lf 3457327)) (node (lf 47830836371463) (lf 66524816023577) (lf 958565) (lf 3424615)) (node (lf 121508719730837) (lf 581699) (lf 139104396091597) (lf 138548666662936)) (node (lf 3825541159) (lf 63228026200147) (lf 136904835801273) (lf 16912449571))) (node (node (node (lf 7453250302387237781643) (lf 16107880534) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1482805) (lf 12765570287955624935450) (lf 3391803)) (node (lf 118209782145159) (lf 1414163272303001626) (lf 127558852821158) (lf 3342701)) (node (lf 10805829775) (lf 127007486189767) (lf 63228563054643) (lf 133051376877596)) (node (lf 58827831861259) (lf 133605361344659) (lf 139104664527037) (lf 138550143057966))) (node (node (node (lf 1812127763) (lf 1966309) (lf 1812127763) (lf 1812127763)) (lf 9002857885867424759956) (lf 8389369941) (lf 3227973)) (node (lf 32437673615379) (lf 35738222026781) (lf 132506789159081) (lf 3506553)) (node (lf 1466531) (lf 58829979607051) (lf 66528306159701) (lf 128653464518686)) (node (lf 12684992683) (lf 16443482325) (lf 3162371) (lf 12482797626))) (node (node (node (lf 86321931657363) (lf 16242311282) (lf 86321931657363) (lf 86321931657363)) (lf 12282290327) (lf 6376087639) (lf 3391835)) (node (lf 120407194820755) (lf 139100905906333) (lf 129207851638955) (lf 10200834072)) (node (lf 30239724199943) (lf 14832738507) (lf 9298276040563618513076) (lf 14362001443)) (node (lf 97318524510351) (lf 118761685926086) (lf 3490077) (lf 827456))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a72445c3b907fd 0x1bbc300469d8dde 0x4cc446c64d0c03 0x224636e861c911f) (w 0xd41c948938d3e 0x225e377864c912b 0x1c6244cc88d0631 0x4ca44dc8810832)) (q (w 0x227e23c889d81ce 0x228642987650fe6 0x195a451c03500a9 0x229618d86578be6) (w 0x182418d85f10ca9 0x22a636e86da914f 0x641ca48ab8ca2 0x22be24884bc915b))) (q (q (w 0x1862458c4230669 0x180436c48b38dde 0x22de36e8690916b 0x180434648b98db6) (w 0x17d437685d09177 0x22fe37786d8917b 0x1bb2460c6ef0d19 0x174434688c38dde)) (q (w 0x231e377863c918b 0x12dc464c5ef0d41 0x230e46186d89197 0x225c30c48cd8ba2) (w 0x23460fd831b119f 0x112a45fc8bf0c59 0xff41c748d386e2 0x235e19b838e91ab)))) (q (q (q (w 0x139a46cc347071d 0xdc1ca48db8352 0x237e1b4833491bb 0x1144470c0330725) (w 0x23962f9860a91c7 0xe52473c18103e9 0x116c39e48e98036 0x18640fb48eb909e)) (q (w 0x1bdc2e846198bea 0x17442f986f891db 0x1b0c303460b8c16 0xb7c39e48ef8c3e) (w 0x23ce19b839491e3 0x101a47ac18103f1 0x11ec41a48f78166 0x39c09a48f988f2))) (q (q (w 0x11e423e875691f7 0x23fe0dd81f691fb 0x3a480c7490e9a 0x1892481c15f0466) (w 0xa3c13546258dc6 0x241e1708314920b 0x8d2484c091026d 0x78c2e3490b849a)) (q (w 0x231c326490d83be 0x187630e81f8921f 0x12fa488c5130a5d 0x10942d44913831e) (w 0x245e2b68554922b 0x246618c888d026d 0x3a48dc4db0b41 0x17d4373491d8f02))))) (q (q (q (q (w 0x1a4e34a8692923f 0x17743a749218caa 0x24962ee87089247 0x193a2f6c5ed0c61) (w 0xc64493c6e90dd6 0x24ae23f87569253 0x24b607a80f9001d 0x1a34497c6ef0cf9)) (q (w 0x24ce2f886449263 0x180c49ac6eb0c7d 0x24ce4998682926f 0x1ff249cc5dd0fb9) (w 0x24b43f2493b8bba 0x1e14007493d8ee6 0x3ec07980f70f0b 0x24bc37340f3927a))) (q (q (w 0x24f63d0800e81ef 0x3a49fc777001d 0x17ac33147738ee6 0x17424a0c617064e) (w 0xdcc3fc46f38de6 0x11a41b284509287 0x22c620f88b0928b 0x251e3c280491045)) (q (w 0x7e44a4c5ef0c3d 0x3a329c6531297 0x11ec3c088210092 0x253e141826e929b) (w 0x1eb24a8c47b0ff5 0x254e23d882100a6 0x20824aac47b0f59 0x3a4abc7530906)))) (q (q (q (w 0x256619a87898f12 0x256e07f8103001d 0x21524aec4791091 0x1bbc316495f88f2) (w 0x258e455859492c3 0x9bc4b2c9610c99 0x25a610b82be92cf 0x25ae25284a70b89)) (q (w 0x18144b6c6dd0ce9 0x19ca4b8c3f312df 0x17b430246738dde 0x1dbe3b7800e92e7) (w 0x174430f86c30de9 0x17cc311461f83f2 0x1f2414788428c47 0x11a419a49758ff6))) (q (q (w 0x1f2420787d892ef 0x25ee339868c92f3 0x18224bec6eb0dd1 0x10942d2497f8be2) (w 0x18e4372860e9303 0x25c4098498382c6 0x7e42f886208263 0x1e040bb45f18c12)) (q (w 0x196c19347819072 0x129425385c6930b 0x21ac3d08176930f 0x58c2f586168f43) (w 0x185e03a844e8bd7 0xe5a435c56d0b49 0x248418c498987fa 0x263623d87e29317)))))) (q (q (q (q (q (w 0x24fa4c7c3bb0805 0x14124c8c7f90092 0x259c18e4993838e 0x265603b800e863b) (w 0x140a4cbc56d0aa5 0x194c18c49998922 0x2676375867e9337 0x16824cfc3470729)) (q (w 0x176440549a18ada 0x135426249a38bba 0x3424d3c187134b 0x12c1ca49a9815a) (w 0x18c644886309357 0x22463a484830f59 0xe541c7803700a9 0x1eb44b88136935b))) (q (q (w 0x24ac3aa49718e92 0x120c24088349257 0xdcc225492b9256 0xb8416f8742935f) (w 0xc6444b86ec9363 0xb7c3f848978ba2 0x229c09b49b38e7e 0xa8e4c182a2914f)) (q (w 0x3a4dac76b001d 0x11f43aa477d8efa 0x122c3af49b788f6 0x11f44ddc7631373) (w 0x26fe23e875a937b 0x15424e0c47d0e8d 0x4da4e1c4a1094e 0x4a24e2c1f911de)))) (q (q (q (w 0x100a4e3c47105fe 0x6624e4c41f0762 0x6a429b419982b6 0x36439c49cb834a) (w 0x1bda4e6c7eb0eba 0x273e30486f78d2a 0x168a4e8c60b026d 0x14da4e9c4a3094e)) (q (w 0x103c3de49d586b2 0x134c1ad49d78f5a 0x77c0f6850493b3 0x1abe37786ae93b7) (w 0xc6a4eec34b0729 0x114a329c5cf0ca6 0x60432949df8732 0x278e36e86c893c3))) (q (q (w 0x1b124f2c5cf0635 0xd241ca49e78dde 0xd24028839493d3 0x27b60d5821093d7) (w 0x920cbc1a7032d 0x249c18b49ef8692 0x173c23082ef0b72 0x1b1c375862e93e3)) (q (w 0x1b1648f86c493e7 0x3a48fc8c70db1 0x14a24fac0bb016e 0x841ca49f7894a) (w 0x27ee48782be93f3 0x18c413549fd862e 0x18c40fd49ff83f6 0x8840dd89fe8c63))))) (q (q (q (q (w 0x280637185de93ff 0x280e0b180010c1a 0x164a502c1b5037a 0x10642ca4a078992) (w 0x282e2ae87649413 0x7ea363c6eb0d8d 0x142c2974a0d8376 0x28463268318941f)) (q (w 0xc62505ca0b0ecd 0xb84467c1f7119e 0x177c0004a138b9e 0xdcc1c945df8bc2) (w 0x28562ae85448bc3 0x285e13788bf0b2d 0x18b42fa864d13c9 0x2866375861a93cb))) (q (q (w 0xb8418c463f8c7e 0xa34147871c9437 0x243e48782c0943b 0x287e3f981bb0f79) (w 0x28863d1828f0f4d 0x1fe4398828f13e1 0x41422749f18aba 0x289623c88229447)) (q (w 0x16e22f9c5f30c8d 0x191e2e7846105ca 0x289e4a8828d0e1d 0x12da504c2951411) (w 0x11542da4a298302 0x58425084949457 0x28b646386e6892b 0x14222f7c5ef0c65)))) (q (q (q (w 0xe5a319c0390076 0xdc2844a2f86e2 0x11ec4104a31806a 0x28d647c83711467) (w 0x194a51bc28f0635 0x144c2814a39851e 0x28f62ad85429477 0xdc451fc47d0ea5)) (q (w 0x156c2e24a4191fa 0x173c16f89fc9487 0x156c16c85c893fb 0x291e28985c4948b) (w 0x1bf2524c22113f9 0xa3c3a74a4b88fa 0x293e23e874a949b 0x25da528c2210a8d))) (q (q (w 0x294e225897788ca 0x295608383bb08a5 0xe3a4e0c9c1001d 0xf742c04a57867a) (w 0xc5c4b2826c94b3 0x22c4056840094b7 0x27fe0c089fe94bb 0x290e2a0850b1485)) (q (w 0x172252fc47d0e91 0x41c2274a618ab6 0x299623e875e94c7 0x190c35ac6c30d69) (w 0x172c12d85c48c87 0x17be2f786a08d87 0xb02350c221057d 0x1ac2533c4f50c86))))))) (q (q (q (q (q (q (w 0x13dc3178a698dd6 0xb0432184f294d7 0x29b61ec83c48c87 0x13da537c33f0729) (w 0x142c2e54a718916 0x1b2436e86b294e7 0x1b262f982bc8d67 0x1ac253ac4d30a5d)) (q (w 0x11e44a346b19432 0x13c24a3ca25009e 0x11e43f24a198a16 0x29e623c884a94ef) (w 0x172a53dc4791099 0xa3c3fc4a7d87be 0x1b8c3364a7f9062 0x19a2540c65b0cdb))) (q (q (w 0x14c4da46698dc6 0xdc42294a83809e 0x2a1e14a880a950b 0x1d3a544ca6f0669) (w 0x2a3623e8a8b861a 0x114a547c33d080d 0x1b7434f4a918772 0x7d444984b48d3f)) (q (w 0x2a4e23e874e9127 0x102254ac2e50e59 0xcd254bc01f0046 0x256c2294a9987b6) (w 0x11e423e87fd0e9e 0x2a6e4a88777152e 0x26463fc804f1321 0x1fe43a783bb0726)))) (q (q (q (w 0x2a6c23c847d0ffa 0xc3c5494a9b92a2 0x25443bb83470336 0x66e3fc8023151a) (w 0xd44546c3550805 0x102405b8a92953b 0x254423c87fd0776 0x2a4e3bb800f0336)) (q (w 0x250e23c89430ff9 0x2a4a0cdc19b0729 0x66a549ca9b1286 0x66e3fc8a930036) (w 0x14bc29a81ad09c9 0x2a6e23c87fc9527 0xdc454d4a9f86ca 0x2a7c3fc4aa18ff2))) (q (q (w 0x11f44ad874e953f 0x11244a884090692 0x1ddc54f837b06fa 0x102254fcaa10076) (w 0x27bc49f4aa18692 0x113a4f7c3730776 0xd54551c33507b6 0x20044f784090806)) (q (w 0x1fe41b28a9f0336 0x18c6318826e8337 0x25424f7c3550669 0x26420cdca9b0336) (w 0x11f43fe874f0776 0x25442048a9f88f2 0x113a0cdc19b071a 0x66c3fc4aa586fe))))) (q (q (q (q (w 0x2a9e3fc838f0337 0x160a554c3d70669 0x2aae2d085a904b2 0x1f0a556c24f0601) (w 0x4fc1c94aaf861a 0x8540b582129563 0xe4c54f84528427 0x11f43a7834912b6)) (q (w 0x11e43fe819b0eee 0x66e4a88aa70ff2 0x27d44a180491311 0x1fe423e874f0eee) (w 0x250c08184530336 0x1ddc23e874f13ea 0x1a7c30e419b8336 0x201230ec4b3042b))) (q (q (w 0x13c23bbc8030916 0x93415849439486 0x66e0cd8a9a92b7 0x16842d281af09c5) (w 0x290e0a2839493eb 0xe420cdc19b12a1 0x1c0400743918032 0x17d437385ba8e03)) (q (w 0x4500865a8beb 0x594007465b864e 0x16842538aaa82cb 0x25064a0816292a3) (w 0x1712500c2d90b95 0xf542254a9b87ba 0x1eb423f87ae953f 0x1e8c1468702954f)))) (q (q (q (w 0x124e25084929567 0x2ad62ea85dd1019 0x121a55bc355069d 0xee4201498b9316) (w 0x11a41b584509573 0x23de45888f69577 0x113c55ec3df0aa1 0x27ec18c4abf8766)) (q (w 0x2b061b8838e93f7 0x10442434ac38f56 0x16840d785a4958b 0x2a365468408958f) (w 0x121a564c5c90f7d 0x2b360998acb9176 0x2a4422580d708aa 0x2a942294acf8772))) (q (q (w 0x120c0498132954b 0x2b4e117855895a3 0x4d256ac6eb0c05 0x2b5e17082bf126e) (w 0x230e2e888c30b29 0x23142434ad98aba 0x2b6e4ce86f0918b 0x175422c85d10876)) (q (w 0x12442a84add88f2 0x2b8649b82c095bf 0x113c225803b06f5 0x9b44b9813695c7) (w 0x175c177831695cb 0x94c2a6858095cf 0x176c4b1831695d3 0x14a61c2852892c7)))))) (q (q (q (q (q (w 0x2bae27b82bb0a8d 0x2bb621d85f50cf9 0x2bbe1fe83fb07c5 0x2bc6264855b0b21) (w 0x19fa579c4d10a6d 0x10fc44e867f95aa 0xe6c32d4ad581ce 0xa7c18d439b8746)) (q (w 0x14bc0f4852895eb 0x36409945298a6e 0xcd41d6837895ef 0x2bee1a3840895f3) (w 0x26b257ec459087d 0x238257fc3950036 0x24c424348e18076 0x4d2580c43d1263))) (q (q (w 0x1b2a4e7c5d1139e 0x2c0e34185410d2a 0xd8c2f4864b0cd5 0x1464280466b8002) (w 0x139a583c367160b 0x15dc2b781770a2e 0x25ce4b9826c9613 0x934585c51702ed)) (q (w 0x2c362d28ac713ea 0x19d633a88b7090d 0x4c245bc69511d9 0x182409c4b0f8142) (w 0x135425f41398d2a 0xc9a588c18b0c13 0x6940cc46638cc6 0xb6409487269627)))) (q (q (q (w 0x2c562da85b708ba 0x1bde2e886f70ced 0x121a305c60b1139 0x227637486eb0d1e) (w 0x174258bc4590b6a 0x11844624b198de2 0x1d2430587a49637 0x2c7e17d8726963b)) (q (w 0x2c8622c845b0f7e 0x1efa564c4591592 0x2c5e2ad8573162e 0x2b22591c4591189) (w 0x1bac3784ac988aa 0x16d4378c5d10dd2 0x15cc3df8459164b 0x6343044b278ab6))) (q (q (w 0x12fa304c1770a56 0x5ac58484bd0046 0x15442bb85730c12 0x2c72304c32f0922) (w 0x142258ec7490902 0xc1458e4b298912 0xf74201808b017a 0x110445b86829657)) (q (w 0x192c33883ab0cd6 0x23c04680010bd2 0x100c20f8703163a 0xf2427487690f52) (w 0x1d24073847907ca 0x22c58e408d8f4a 0x1241c9408d811a 0x3c013808d011f))))) (q (q (q (q (w 0x2cac2aa8231045e 0x27d2046c53b0ed6 0x1692117cac71616 0x8ac117466b9216) (w 0x155420180730cd6 0x2c9a117c56f083a 0x18b245bc50b08f2 0x9b424388c19182)) (q (w 0x16ea58ec0911617 0x249e1708317124e 0x1d2418487a50f4e 0x144c3df8459163a) (w 0x11e410b850b0f72 0x1241cb4b1d852a 0x107c58e8702964f 0x22dc2aa87a30816))) (q (q (w 0x1e8c5108b0a963b 0x1ee428987bf08b2 0x100c045821708f2 0x1d2423c89d09617) (w 0x2c2c20c8703015e 0x155458e84030116 0x1ecc11787bd116e 0x2363d7808d0ed6)) (q (w 0x8be3d382e10f49 0x2360468353071d 0x17d233bc6950ced 0x1e9c3d286ed05c2) (w 0x17d63a483090ba2 0x1eaa376c1cb1205 0x17cc37c408d811a 0x2c2e2e882c3116f)))) (q (q (q (w 0xb9415f8a2d0b75 0x1dc00781090f4a 0x24b439380d7042e 0xf7c3df85550ed6) (w 0x114c225845508ca 0x3a046c50b011a 0x100c1a8807306ea 0x142c58b492d87fe)) (q (w 0x1d22516c4f90aa2 0x28b43d74b1d8612 0x15442b78aa713ae 0x26542274a2d89f2) (w 0xf7c4968a2d06ee 0x1dac2a8855907ba 0x2312046c08d09f2 0x196431b4a2d88aa))) (q (q (w 0x174413686f90c6f 0xffc01084028cb3 0x2cb623c8b229657 0x2cbe1c9801d071d) (w 0xe42598c08d0f56 0x8ba1c8caa10692 0x2c5a599c7490612 0x2cac58bcaa713ae)) (q (w 0x13e42a883dd0ade 0x23428587af1662 0x2cd617282be811b 0x2cc459bc3710f55) (w 0x2c4411a408d811a 0x78c376852b02ee 0x9c43d14b318922 0x12fc13e81949673)))))))) (q (q (q (q (q (q (q (w 0x2ce213ec4911612 0x135425f827b02f2 0x18bc13e816b0a56 0xec58a86e90dd6) (w 0x3c59885090062 0x142c201808b00e6 0x1dac3d98609065e 0xf841ee85770ab6)) (q (w 0x1efc2ac821707be 0x23424885510ae6 0x15bc28587af162e 0x9f604684910aa2) (w 0x2afc225803b1329 0x15442ac83df04fa 0x1dac04684910c12 0x17543df408d8f66))) (q (q (w 0x23604687b90a26 0x9f6595835107fd 0x18261c78b2f06a5 0xcd4374c5150f71) (w 0x2363d9808d132b 0x2c2601a86ed0399 0xcd41d786090f55 0x2343d987b90a2a)) (q (w 0x2c344eb8486962b 0x10ec33e86ef0d1a 0x144c3df85d508b2 0xf541ec85530f72) (w 0x13e41c08335075e 0x1dac23c8b1506ba 0x2c3604683990f66 0x265258ac0a10265)))) (q (q (q (w 0x23458687af0766 0x1a2c36949958f66 0x15a619385690cc2 0x2c36348896d07e1) (w 0x16a258bc2730b49 0x2cc626c84bf034e 0x154a59cc1cd0a11 0x62c25f4b3b84e6)) (q (w 0x8a42a94b3d89b2 0x197c1934b3f8ae2 0x2d0634684868cbf 0xd3a498c9310875) (w 0x12f45a1c4bf0046 0x2d1e1a584c6968b 0x131a5a4cb090725 0x168246dc4bd11b6))) (q (q (w 0x2d242844b4b89a2 0x2d26248800f06ea 0x2d361a588e9098d 0x2ce25a4c4911692) (w 0x6542634b3986f2 0x8ac59c8003069e 0x2d1426a81770452 0x1dac5a44b398922)) (q (w 0xf642a98b390a2e 0xcd41db83b3075e 0x1dac3dc85170a2a 0x2654248808d0f66) (w 0x26560738b32811b 0x141259cc56d0b89 0x39c1614b49912a 0x18225a8c7a5169f))))) (q (q (q (q (w 0x8a42aa4b5386ce 0xaac2164b558ae2 0x2d66073843e96af 0xffc20480b5085d) (w 0x1986330832696b7 0x16125aec36b0895 0x2d7e2a8855904a6 0x1742466c8cd0b2d)) (q (w 0xc643d346f58dea 0x2c242b8855496c3 0x14d426e81dd02ee 0x14141c98b2f0a5e) (w 0x6842674b0986ce 0x1eaa0d0c4b1096e 0x23419a87b91612 0x1c0a584c76b0f66))) (q (q (w 0x102c20c8403015a 0x1ecc0468a9296c7 0x2c265848b658f72 0x39c06d8b1f0f49) (w 0x2d9e0ee8534963f 0x3a540ca81064d 0x9f4039892d1692 0x1dac20e84031656)) (q (w 0x9b41f4843a925b 0x1934377862d0cfa 0x9cc3d187a70636 0x2c8c20585a50506) (w 0x85c2b7860906ba 0x11642188aa70f5a 0x19f621385a48c5b 0x1eaa591c4c90a5d)))) (q (q (q (w 0x1a54341462d8c5a 0xafc499843e96d3 0x1e944ed80dd06ba 0xb14563872702ee) (w 0xf6c23782d9049e 0x1dac59c85c708aa 0x2dae10b856f0f66 0x2dac3df85d50c59)) (q (w 0x24b42188aa7011a 0x2c242b78555011a 0x24b608484528c5b 0x1dc1ed8b170cd5) (w 0x1414229844b059e 0x2a9e58e87a48cd7 0x19ae3b58b370cd5 0x1eba45bc8b70ba1))) (q (q (w 0x1554046862d0cd6 0x1412316cb090ade 0x284136466b96ce 0x2c5e02281289613) (w 0x85c0d882cf16a1 0x1e9459982bc963b 0x85c0d882cf163a 0x18b63168b64963b)) (q (w 0x2a9e06d80dd154d 0x1eba45bc8b7057d 0xf41bc4b3788f2 0x2d225a8c5030a02) (w 0xdc43044b4986ea 0x2d9e2e287be96cb 0x10f25b5c45508b2 0x73256dc5d115b6)))))) (q (q (q (q (q (w 0x1e925b6c2cb03be 0x2afc06b82d50586 0x1642161c2170362 0x1ef45a289d70992) (w 0x1b7432082c285ab 0x3c59582d50db6 0x156c3b58abf00ee 0x15442b783dd0ab2)) (q (w 0xb0e197803d06f2 0x1a0c2dc899515f9 0x191437786950dce 0xb3c58e87a50c7a) (w 0xffa16ac45908f2 0xb543d7463d868e 0x15cc3df82c306e2 0x15442ac855b1332))) (q (q (w 0x234248850106ba 0xb543df42c38c5a 0xdac1bf87af0b96 0x156c3d982c3066a) (w 0xf45b6835d0aa2 0x266424885590a02 0xb0e3b5808d0c5a 0x1efa16ac4d10a5d)) (q (w 0x17642ea87bd0ada 0x18b424885510586 0x124e0b084928587 0x65211dc15f0475) (w 0x129c2c0419582b6 0x160e25385828b03 0x8e224bc161092d 0x5740e6423982be)))) (q (q (q (w 0x73e0ae81ce839b 0x7420e9c15d03a5 0x57c11e41d182ba 0x15fe253857e847b) (w 0x8d211bc15f046d 0x129c2c2423582be 0x149e25285268b0b 0x139a271c4a309c5)) (q (w 0x129429544e78946 0x139625184e48a57 0x23f2316c15f1215 0x1245414641928e) (w 0x65e0ad81968d07 0x2ba236dc4a714b1 0x57c5b646ef894e 0x133624d84cc8ed7))) (q (q (w 0xd821b1c32106c5 0x126c26743618642 0x15ae24f856a899f 0x89a2b3c49f0acd) (w 0x1274288422782ae 0x143e24e850e8a23 0xeaa1d4c3230751 0xc7c19d43ab8646)) (q (w 0x123e0ac848e8677 0x2422246c1590919 0x254c4db490988fa 0x251e4a689b69217) (w 0x271a4a6c0ad1391 0xcfc4ec49538086 0x271e2ec8a08932b 0x28124e4c47d11f5))))) (q (q (q (q (w 0x17744c549d982aa 0xe6e191839a9317 0x25c2502c4791601 0x179c00048919122) (w 0x17a62f480008bcf 0x22f1c5e30001 0x18340b140018bca 0x183630781628bcb)) (q (w 0x58a307c61102c5 0x18540b146118c26 0xc9e32e832682c7 0x17f22e8c6f90ba1) (w 0x1b742fd45fd8dd6 0x17fe34a85fe8bf7 0x1992309c6e30d31 0x1b8c2fb46158dc6))) (q (q (w 0x178e37285e28bef 0xc9a306c6e50c19 0x1b5c30743278dca 0x197636b865e8c1f) (w 0x232fc6c10d51 0x1b0430840018d82 0x1996345866e8c23 0x1a22337c68b0cf5)) (q (w 0x1a2c2f3467b8d16 0x198634586608bcf 0x18ea315c64b0c55 0x192c2f4463b8c96) (w 0x56e0ad800e8bd3 0x3a0b4c169001d 0x544007416182c2 0x5760ae800e82a3)))) (q (q (q (w 0x3a0afc15f001d 0x1de4007416782ce 0x1a263c3800e8c97 0x3a345c747001d) (w 0x1e6400746958f1a 0x1aa63ca800e8d33 0x3a360c725001d 0x1e4400746d78f3a)) (q (w 0x1e0038176801f 0x5da005c00b02ed 0xc94247400d801a 0x1236192848c82ef) (w 0x12320bbc49902ed 0x128424b448d8932 0x125e1ec86ee891f 0x2c5236ec5d7120d))) (q (q (w 0x120456a46e38906 0x1bae2ea8b2c8dcb 0x26d2377c6f707dd 0xf0a37bc393006a) (w 0x1be603d815f069a 0x14da392c935057d 0x27dc0f4816b09ca 0x2cd23a3ca9309cb)) (q (w 0x9d4316477981ba 0x2c003815e8f0f 0x1e4616f83168f1b 0x1e561e1807b0aa5) (w 0x2b923ccc3850a69 0x147c549479d8122 0x2826265894092e3 0x1e8a52cc8bd0c99))))))) (q (q (q (q (q (q (w 0x36415f4a83861a 0x1822574c2df15ab 0x4dc3a44afd86ca 0x1c9639286029603) (w 0x1b8a58ac63704d9 0xf5c55e4b1d81b6 0x154c1ec8558957b 0x2cd60508ae4965b)) (q (w 0xdf25b6c1350e91 0xe541c78b6f806e 0x14dc0f489f696e3 0x7b429349f78a5e) (w 0x2642f44b738b92 0x17aa5bac137013e 0xd741c94b7785da 0x16ec07b843e96f3))) (q (q (w 0x3de172845d01ba 0xc6a494c9290b75 0x1d41e14b7b94b2 0x2dfe2f4869a96fb) (w 0x2e0632686010269 0x165a09cc13911d9 0x14bc264831b1156 0x19c62f486709157)) (q (w 0x2c00680071369 0x2e161cc85549707 0x2bc42974b87842e 0x2e2e26885289713) (w 0x1344297850b1251 0x2e361c085ca9253 0x172c26a81e50421 0x2e3e28f852f0a6a)))) (q (q (q (w 0x2e4605c80bf1369 0x16d25c9c52f0f71 0x195c18b4b958a16 0x296652c8316972f) (w 0x10ec2a084eb0b69 0xd4c1ca4b9992fa 0xdf45cdc0370006 0x1e925cfc609173b)) (q (w 0x85c2a24ba1860a 0x2e961ec85c89747 0x14aa5d3c1330e91 0x2eae2848ba983c6) (w 0x2541f84bad8a02 0x143c33086bc975f 0x12325d9c1db1763 0xdc4da4b7f96fe))) (q (q (w 0x2cac03889b4976b 0xec4da4bb78806 0x2cac225844f00e2 0x2cbc4da4bb98806) (w 0x29625ddc44911c2 0x36409a4bbd85be 0x40c07f89b4977f 0x146c12a8b829783)) (q (w 0x2b1c2d285c50b92 0xcea5e1c7b30af2 0x17125e2c5e90cce 0x2f1e2bc8b7396e6) (w 0x2eb25e4c5790b89 0x35c3714bad86e2 0x2f361cc84029797 0x2f3e06d845d0879))))) (q (q (q (q (w 0x2d9e2ad855d16cd 0x16025e8c25b0b95 0x2c0c21d4bd384b6 0x49c03580869607) (w 0x742044bd58256 0x22a4591859097af 0x172a591c43b0d02 0x14025e9c5c517a6)) (q (w 0xd745914bd986fe 0x2e0e3d98b829647 0xbfc5c184d50a5d 0x147c5b585cb0aea) (w 0x2dae22d872708aa 0x171c16c898b0f4d 0x2a041d54bdb8a3e 0x115459085ca8757))) (q (q (w 0x2f760d184cc9643 0xc343d282210f45 0x2f86057840297bf 0x2f8e23784710669) (w 0x36c58f87270b96 0x17ac35f4b1f8f66 0x2a6e1ed8a9a97cb 0x1adc5f3c693090d)) (q (w 0x2fa654d8bd28d6f 0x2c925f5caeb0881 0x142c04687bb0aba 0xffc03a83c697db) (w 0x1aec2874bef880e 0x1aee26984bc8a1f 0x13245074bf18686 0x2fce2c885b5141f)))) (q (q (q (w 0x2fc25fac3430979 0xd5c2974bf78922 0x2fee057840697f3 0x2d7a5fec31b0f4d) (w 0x12442804bff8922 0x300e1d785509803 0x300a602c18b0989 0xb645b04c038ae6)) (q (w 0x144c27a87b696c3 0x2d42034c078a16 0x302e2ba85529813 0x1ecc19a83b30585) (w 0x303e078844e981b 0x2f762c88bdd0b29 0x304636c83270d4e 0x197632e868708c5))) (q (q (w 0x150c2a080670751 0x14541b585008d0f 0x30561dd89b49827 0x2e9e04580af174d) (w 0xfba5dcc3b91771 0xd0c1ff4c178cea 0x306e44e85b89833 0x134c546827f0989)) (q (w 0x2a04343427f8686 0x30760ef81cc9503 0x150c34380670ce1 0x9c2c481850a82) (w 0x26d43d184b1096e 0xffc59580b5066e 0x1da43d48b630806 0x1c0c20a840f0816)))))) (q (q (q (q (q (w 0x3e454846718832 0x307e1bb84508d0f 0x30862638357097d 0x4da611c2c90b95) (w 0x2c342434c258142 0x309e16f898a961b 0x1244600837f16a1 0x30ae1a684069853)) (q (w 0x2442616cbf907fd 0x144c6168c2f86b2 0x30c62a485c6985b 0x30ce05980ad1369) (w 0xf12618cc3116a1 0x27da61ac45100f2 0xb8444b4c3786b2 0x30ee4e581949873))) (q (q (w 0xd6e269834306b5 0x30f6195834317dd 0x30fe19484d313ed 0x1512620c08b1799) (w 0x2fca621c44f0732 0x11425f9c97d1152 0x147c5e94c4586ba 0x1e41bd8450988f)) (q (w 0x312657183c50012 0x34c06a80690111 0x35617c8b8280d3 0x312e4618a45062d) (w 0xc5a626cc410879 0x1e9c5998c4f8506 0x119c19a4c518b4a 0xe145d44c5388d6)))) (q (q (q (w 0x101a5d4c5010a12 0x144c16a4c558176 0x88416f82be98af 0xc343d387a50f46) (w 0x8c61d4c598612 0x134425e84bf061a 0x15042d784f09877 0x113c228839906ba)) (q (w 0x316e230872701e2 0x65262ec3f70899 0x147c2e24c5f8046 0x2f7e1848bde98c3) (w 0x11441cc835d1285 0x317c25e4943889e 0x102c6284c5f897e 0x156c2e88657118a))) (q (q (w 0x2c644be8b330b72 0xd0c210840698a3 0xa0c20585a498c7 0x319e141831a98cb) (w 0x317a634c0b71369 0x12fc59885a904ee 0x31b628a850098d7 0xcd2637c4db0669)) (q (w 0x732638c421083a 0x142428e8c738072 0xf9c2a04c758a02 0x31e626b84bc98ef) (w 0x2d125fac4d717e9 0x319a63dc4bd06aa 0x109c19a4c7d8cae 0xf7c5554c7f8852))))) (q (q (q (q (w 0x31ca640c4d11696 0x136c5554c7385a6 0x2844e84c838656 0x30d661a844a990b) (w 0x321e28d89db0b95 0x1422644c5190669 0xffa639cc8718e6 0x3d42274c15982a)) (q (w 0x32362688c6a9917 0x112c227836d176d 0x15ec15385a2976f 0x32461e68662991f) (w 0x1722582c36b1609 0x1142649c57b05ea 0x14646114c7398e6 0x278c2a04abb9576))) (q (q (w 0xe645f04c238de6 0x325e0d58536992b 0x326629785171706 0x12d2626cc4d0265) (w 0xa9c2d24c9b8992 0x327e17f85ca993b 0xaa42d44ca18a36 0x14c40d585a89947)) (q (w 0x329e2898ca589ba 0x842654c4c91221 0x12542804cab83ba 0xbf417f8b82995b) (w 0x6fc1d385e8995f 0x2c8433187a517d6 0x1da43d487b108ae 0x32c6278850b09ee)))) (q (q (q (w 0x262a58fcb1f0e91 0x32843934cb385c2 0x1bca65ac45508b6 0x15c464e4cb793c6) (w 0x32e65988c5e993b 0x2ce265dc3bf0ab1 0xb844944cbd92ee 0x33060f685c8997f)) (q (w 0x1a5a661c5231705 0xb4411a4cc5914a 0x1554126807704e6 0x2440994cc78b46) (w 0xe141c0844a9993 0x33362348b389997 0x31c2667ccc5090d 0x1552668c3b91996))) (q (q (w 0x3332669c5710456 0xc5a666cc7119a2 0x15c464c4cd185d2 0x171a64cc5a10b52) (w 0x95406a4cd58a42 0xcd428f8b3881ab 0x33661d9897719af 0x179a3cac7950aa1)) (q (w 0x12445fa4cdb80be 0x337e2488c6a99bb 0x235a670c367071d 0x24bc1f7843b06ba) (w 0x23125a0cb410ce6 0xcbc61a4ce38816 0x134425c8bad1752 0x33961b88609071e))))))))) (q (q (q (q (q (q (q (q (w 0x2db2673c55b0b45 0xe6422980d70286 0x1a34472867307de 0xe4c19b84870d2e) (w 0x12f2674c7ab071e 0xd543044ceb868e 0xf544694ced871e 0x33c61b288d899df)) (q (w 0x30d2679c68316d9 0xd9c19a4cf586ca 0xac02f8bc499ef 0xfbc21d843d002a) (w 0x2f045b64bc587e2 0xfbc1cc845301ae 0x2f061c78b2f066e 0x12c267cc1e30399))) (q (q (w 0x33ee19b87b50916 0xffa67ec38f11b2 0x33ee1cc863d19f6 0x33fe67e835d15ba) (w 0x1c0c0e5894d1369 0x125419a89090a12 0xe3c59788d9067a 0x31a43a44d018f66)) (q (w 0x1254374850098d3 0x1962374c8d91a02 0x30cc2588ab30a7e 0x100c3da83370116) (w 0x2b741cc863d07fe 0x1e9c374835d06ea 0x39c3d283050f46 0x33fc3db8c51189a)))) (q (q (q (w 0x2da44bf84c90f56 0x1eec379869f11da 0x2ace2be85a48dd3 0x31361a488ad080d) (w 0x2e4a374c6e90f7d 0x22f437385b50a16 0x1efc37485a10ab6 0x31462bc89f48dd3)) (q (w 0x140428c8513066a 0xe3c46c833d092a 0xcd42378bc299ff 0x2a9c1ff8727067a) (w 0xd9c21d843f0732 0x2a9e3d98cff06ba 0x33f41ae8cfb0875 0x16a41418bfc99f7))) (q (q (w 0x2a9c3db8cfb0992 0x22f432686e90f56 0x1bcc34f88ed16d2 0xcac62846e98f76) (w 0x2ff61ec8334954f 0xd8a374cce30dd1 0x2a0a1b1c9850cd2 0x17c3a485df0146)) (q (w 0xe3c19b83f516ea 0x2a0e3d587690f52 0x15042a382450ad5 0x2614541866298a3) (w 0x25fc20687a90f62 0xac1ae88c50cee 0x23b45b4843b087a 0x1ba43d687bb0742))))) (q (q (q (q (w 0x2a0e1b9838e8dd3 0x132434f836519f9 0x2fd467586f3066a 0xeb456187b7091e) (w 0x1ecc3d6863d068e 0x30d2561c7ab0f76 0x2f0e3d989771786 0x2aac1ef83d911a5)) (q (w 0xcfc5e18ce50b42 0x2f0e1b887b3071e 0x6525d7c411175d 0x2f0c3d5427784ee) (w 0x1ba43d78ac307ca 0x13443dc4bc399c6 0x16a41558cb899cb 0x2314208870319ca))) (q (q (w 0x2f1e5e383349973 0x2f1c672c32f19e9 0x31ac26b84d112ee 0x123c65c4cff891e) (w 0x1ebc6718ac31786 0xb4c2294ac38dd2 0xd44da81cd0776 0x78c5e1cc4d0726)) (q (w 0x32e61b885010a12 0x2aac19789f70f71 0xcdc60a4d018f66 0x122c67e84b106e6) (w 0x2edc19a4c15989a 0xe641ff833d12ee 0x34042ad85790a82 0x1ecc60a84c90b42)))) (q (q (q (w 0x278c3dd87b70916 0x1eb465c86f30d3e 0x2aaa5dbc7af0f56 0xd5c61a85a10b7a) (w 0x1404304838f0656 0x2aae3d9849506e2 0xc6446285b118ed 0xe3c1ae84f10f4e)) (q (w 0x340426484b1066e 0x193424587ab0f7e 0x1bcc4f1869f117a 0x1eec3db8b1914d2) (w 0x25dc5e4833498ef 0x2f2426d87b89793 0xd741b284f10a16 0x13242588337071e))) (q (q (w 0x1a7c24587ab0f66 0x32e658c8a690de6 0x1e8c5ef8c850e91 0x16a42ad82ab0a86) (w 0x2b143818cb90b42 0x22f4346848b18ee 0x1eec3db86f313c6 0xfae1f589d098ef)) (q (w 0x2edc1f28aab18ed 0x1eac3d787b5092a 0x1ba667186e91586 0x23646268bb50729) (w 0x314c2284aab868e 0x6409b8c689587 0x10ec1cc84090116 0x1a5c34688e5125e)))))) (q (q (q (q (q (w 0xe541ae8375090e 0x102c3d5834711b2 0xfbc00a833a976f 0xe845a04c6987e2) (w 0x102c5db87ad1683 0x101a5dbc7bb0f56 0x18f41a38aab00ea 0x1eb44eb8b409557)) (q (w 0x1eac3748bb71556 0x5145804b418f76 0xe845e24b018116 0x2d065a087ae976f) (w 0x100c3df83b11911 0xd45808bed136a 0xe4c2808509067a 0x1eac62687b3071e))) (q (q (w 0xe645b188c4978b 0xd741ba843b136a 0x25fc3d58c4d178a 0x23125b1c8ed16d2) (w 0x338c5b18bc593ae 0x1ba43de8b41092a 0x2fcc3484b418f5e 0x157420584870d1e)) (q (w 0xcf45f74b638f76 0x22542844bed8656 0x10aa63bc37517e7 0x32162898c2f1536) (w 0xe3a644c3db19dd 0x33a43d64cb9867e 0x33a63d5837113ae 0x1eac677c37111b1)))) (q (q (q (w 0xdc45b18bc299fb 0x142428b85130f7e 0x1ef467e84950a02 0x1eac5a083710dd2) (w 0x1ba45a08ce90f72 0x101c61987029683 0x31b25b1c40b0832 0x1e45dd4bc386ce)) (q (w 0xdc446984511777 0xe645b38b229867 0xcbc1c0837f16b6 0x6c46d837d032a) (w 0xe542058359006e 0x1ef43d98aab11b2 0x131c0d487bb0dd2 0x2d042478ceb068e))) (q (q (w 0x2bea591c7af0f56 0x26d40ca83ad0172 0xd941b9801b066a 0x2aac46c839506b2) (w 0x2d9e0d483470f66 0xd1c67584c71646 0x2c8e3d58b41091e 0x2f12636c55d0b71)) (q (w 0x121a591c6e91646 0x2e9c20148b99172 0x150427883990872 0x33ec54985890a16) (w 0x10645f687030f72 0x1ecc3d788c50816 0x2da44bf848b0f56 0x1bcc4f1869f11da))))) (q (q (q (q (w 0x1ef43da8b1914d2 0x162460a4ba78f76 0x102c33883990a82 0x1eac5d38431118a) (w 0x1bcc4f1869f0916 0x2f143dd87bd0f6a 0x1ba45a08b230f6e 0x1ba619584748ce3)) (q (w 0x9b2591c0d70269 0xcf41614b418a7a 0x30561db8334974f 0x652674c3370961) (w 0xc141174cfb8036 0x19843698566845f 0x33f61bf8a988acf 0x2f41b98acf0e91))) (q (q (w 0x2b3e04587ab1722 0x10fa5c8ca210635 0x159a680c8ed16d2 0xe4a1e8c24b07a2) (w 0x2e42014d0386ea 0x15bc2a84d05877a 0x16d2684c3af1a0f 0xffa1e8c5bb07a2)) (q (w 0x2b743d74ba7974e 0xefc08384529a17 0x343e1c0852e9a1b 0x33aa688c4d111b2) (w 0x13445a5863d0a92 0xcd426d89f69a27 0x141462686f69a2b 0x1bde5d383bd011a)))) (q (q (q (w 0x337a68bc3bd0805 0xca45a94cdf89a2 0x15c40d58cc296a7 0x16a4297853713ee) (w 0x1542661c4d11696 0x2e6c1be8d198766 0x3454195856f0c12 0x136c1ba86f69a37)) (q (w 0xef46268c99136a 0xee46854d1d974e 0x12c420184eb0732 0xe3c1c983371602) (w 0x1741e583aa9a17 0xda43d789b50876 0x1324685835d06ca 0x1ec41e8850b0a5e))) (q (q (w 0x31341f2853b0f52 0x2da44bf88bd0dce 0x1ed4379869f11da 0x102c68e87b71a26) (w 0x34521d5c7ab0f7a 0x1efc3d983ab1a12 0x102c6898d1d0926 0x1a121d5c7ab0f7a)) (q (w 0x10ec2d287a718fa 0xe643d7856f06ba 0xb0c60683350c12 0x337c5a98c9909b6) (w 0x17a2606c7ab0f66 0x2ccc3d180e5030a 0x1e542ad85b9045e 0xe8c1f384c9096a))))))) (q (q (q (q (q (q (w 0xe0421d843f0a5e 0x182433187af06ba 0x1ec4194832f15fa 0x1eb420687690f52) (w 0x2da434f8d1b0f6a 0x22f447686f30dce 0x1ecc6068cc30926 0x1ef420583ab0f7e)) (q (w 0x1ee433888c50f56 0x1ecc5ed8c708747 0x2a6c19a43ab8816 0x1e9a1f3c513185e) (w 0x1c0c1418ac5198a 0x2b1626d84290b46 0x1344599cc970b45 0x148412784931706))) (q (q (w 0x2a6c2e485550aa2 0xf9c19a83db07aa 0x15b420587b317b6 0x15b41d587ad158a) (w 0x14d40f285c68757 0x93428f8b83158b 0x124c6018553066a 0x2b1c2d287b31a3a)) (q (w 0x15b42d084db1696 0x31f62908ac4981b 0x104438182ad1706 0x2b1c4628c0d0f5a) (w 0xe8c2b683ab0b4a 0x1eac3dc86710f7a 0x23645b783948747 0xebc16143ab868e)))) (q (q (q (w 0x10aa5b7c7b3066a 0x227a606c329065e 0xc145c84c998142 0xd642154b918f4e) (w 0xca419e8b709987 0x1bdc1b38b6e998b 0xe545da838e8def 0xef437b833d189a)) (q (w 0x9c32d46f7974e 0x9b44da8013012e 0x1e8c10b807b04d6 0x163411785530aa2) (w 0x17d42da85bb0ab6 0x1ec43d98a930a16 0x17b42c387690f52 0x313458c897d0de6))) (q (q (w 0x1a342498487082a 0x1eac55586f7117a 0x13961c084e4845f 0x2dc2117c22f0f7d) (w 0x8bc194833d1116 0x27da117c7ab0dee 0x161c5e245f59a1e 0x13962728a928def)) (q (w 0x19c4671822f0ded 0x2c7a117c3a30f72 0x1ebc3418cf30a3e 0xebc1dc83bd066a) (w 0x1a5c4728b010812 0xe3c01b8b63090e 0x2c7e3d587b3072a 0x147c2498c030669))))) (q (q (q (q (w 0x2c7c1a38a93011a 0x2362c387ab0f66 0x275c28f8b8917b5 0x11bc2e44b1f8b0e) (w 0xc6461382d90e4e 0xcd42b98b910f4a 0x195c3d987a7163e 0x121c34888a90d2e)) (q (w 0x2362c3808d13ae 0x2a341f383b916e1 0x1a5c4728b01080e 0xe3c01b8b63090e) (w 0xca43d9833d072a 0x1552046c7ab011a 0x2e0c4da8575045a 0x131429089cb0036))) (q (q (w 0x1bda580c4d30a5e 0x1ee41d1822f011a 0xdfc554408d8ce2 0x19cc4978bb6845f) (w 0x89a1d1c4870d1a 0x198436946278c4e 0x33ac5b384c68ce3 0x33aa554c3470def)) (q (w 0x13244fb4b1f89a2 0xcdc1b284b116c7 0x196a5b3c3950726 0x2dbe04f809901c6) (w 0x30ca448c3e51121 0x11643d78b8988aa 0x2325c8c7ab011a 0x34525c4c7ab1712)))) (q (q (q (w 0x11442278365075a 0x2a025d3c13501ae 0x1b1c5d387bd0aba 0x122c4768b1912fe) (w 0x1ec43d98aa90f6a 0x1ebc22f84550f52 0x1edc3df808d08b2 0x33d2540c7ab0f5a)) (q (w 0x24c3818c7f084e 0x12f463583371122 0x123c09687b309a2 0xed4227442787ca) (w 0xcd409a89b501ae 0xe5426384d30036 0x322a448c7b3097a 0xd2c1f789b50732))) (q (q (w 0xdcc1b28891066e 0x118439384551782 0x18043d584590f5e 0x12a42ae8c110ce6) (w 0x1ec43d4808d08be 0x1ebc22a84270f7a 0x2a043d5808d08b2 0x1ee43df8b91091e)) (q (w 0x2c8c22744278f76 0x16bc2a083991553 0x1b1c5e0835d09e2 0x2c644bf867714d2) (w 0x109c3da848b11da 0x23422c87af08aa 0x123c54087b70f56 0x1eec3dc87bf1722)))))) (q (q (q (q (q (w 0x1a7c1f581a0884f 0x32343da848b0de6 0x103c4eb86610d56 0x2a041f284270816) (w 0x1ee45c887b7091e 0x23422f87a90f62 0x15120d0c7bf0f76 0x157460889e717be)) (q (w 0x1ec42548c3b0f7a 0xe643dc848f0f52 0x3c42288371089e 0x1d243d587af08aa) (w 0x118439387bb0342 0x1efc046845908be 0x29a43638c5a87d7 0xdc43db848b1632))) (q (q (w 0x118439380f108a2 0x23422c87af08aa 0x12141f544278f56 0x6843a484270f6a) (w 0x68604687bf0f76 0xfae1a488ad1541 0x26bc22780f5136a 0x118439384550772)) (q (w 0x11643d781a10f56 0x2d1a213c08d0f7e 0xefc6454a818326 0x2e461a584c49647) (w 0x23a42624ba78326 0x26d419a834b09a6 0x113c1b983650766 0x2e825dac7b308a2)))) (q (q (q (w 0x2845ba87a301c6 0x198c3418cf30e92 0xfc41f78337072a 0x2e863b487a90f62) (w 0x113c06b80f116d9 0x25fc33b8ba10732 0x109c3d6845f11da 0x1c9c3d581a11646)) (q (w 0x1efc22c87af08c2 0x234242808d08aa 0x109e1ea83c68343 0xdc4da801915f6) (w 0xd1c46c8aab072a 0x101c03a863c8f7f 0x6942624aab868e 0x32bc26a853116db))) (q (q (w 0x2d6a5d0c5130b96 0xcbc094819500de 0xeac3df83830036 0x131c0d488d9072a) (w 0x32bc1a3848f097a 0x12f458f8bf10352 0x1ee45d0848f098e 0x116c39381a108aa)) (q (w 0x1eac1a3808d0f5e 0x1c457d4b1f8f5a 0x2c7c3df8b5b80f2 0x7323dfc7ab0f5a) (w 0x2c84280850306ea 0x17a258fc513196a 0x12c435f83a7002e 0x14445f581bf0966))))) (q (q (q (q (w 0x14bc0ec87a50992 0x147c27884f71642 0x1ea41c78b7106ba 0x122c3d785ad0ed2) (w 0x3b403e43a78f6e 0x156c10b805515de 0x151c00483b10102 0x10cc1c98cf30a82)) (q (w 0x13c419a835d086e 0x1324297850b0a3e 0xcdc19e83490962 0x29a4363869f074e) (w 0x2c64379897f16d2 0x2c7c3db848b11da 0x1efc3da84950f72 0x1c9c3d687bb0f66))) (q (q (w 0x11540d087af08b6 0x232040c7ab011a 0xd6446d43a7890a 0x185463447bf897a) (w 0x156c2a24aef930a 0x1b3432b8b609643 0x12242e5855b0a82 0x1ee458f8513148e)) (q (w 0x2041d0808d08aa 0x6843d587af0f76 0x23b433b8aee9743 0x311a5dbc7a90f62) (w 0x12a45db4bc5865e 0x1ebc1d0808d08ae 0x17a25dbc0810f76 0x1843318cb106be)))) (q (q (q (w 0xfc41f78547002a 0x19dc5b48a690d8e 0x1ed424588ed1632 0x1ec45d087b7176e) (w 0x115c0d087690f52 0x1eec04083a1011a 0xabc2d440818f5e 0x12140404ba189b2)) (q (w 0x123c37b4081811a 0x1eac04083471712 0x2ede5c480808def 0x9da5edc33f18f1) (w 0x12fc2d1834b1396 0xcd42688579097a 0xb0213bcbdb178e 0x17a43d281bf05be))) (q (q (w 0x4cc3d1809f060a 0x1e9c62c87490dc6 0x25fc49a86630cba 0x1ea43d888ed1632) (w 0x1edc21885ad0ed2 0x1eb41d2839d176e 0x113c06b87bb0dee 0x20404684550732)) (q (w 0x272c25f4bdf8342 0x1d22608c4d517d7 0x35c679813501fe 0x149c0f68a609867) (w 0xcac36c8bd30b22 0x12f426488db117a 0x25b41e48aee9877 0x22442698605066a)))))))) (q (q (q (q (q (q (q (w 0x65418687491876 0x9dc0d4801b0f7a 0x1ec43d984c7097a 0x68404684550f52) (w 0x123c37b87ad0952 0xdcc1ca8bdf176e 0x2043d5838f06ca 0x22460d2819484ef)) (q (w 0x1eb413b83370ddd 0x275a13bcbdf0dee 0x2edc13b840b19fe 0x2040d087b30dee) (w 0x13245c942778f56 0xe5428583370962 0x29a434f8c3309e2 0x23b458c86f312fe))) (q (q (w 0x234c1ae87b70916 0x23422a844b089e 0x9dc3da80810f56 0xdc463946ef8f76) (w 0x1b1c5dd89428def 0x1edc2458b1914d2 0x68404684550dee 0x1ed424a87ab0102)) (q (w 0x20637787bb04ee 0x244213bc67118a1 0x152465782c309be 0x2c7c2898a470b96) (w 0x1ee422d872708aa 0x2340d080810f5e 0xaa42d142c38f56 0xeac3d5467189b2)))) (q (q (q (w 0x23416187b916d6 0x1bbe3d781a10102 0xe6421a89690aa9 0x1934463867307de) (w 0x2b2416c8b610f4a 0xcfc19a85730b92 0x1eac3d98b71066e 0xb0c3dc8b6b08aa)) (q (w 0x2340d087af0102 0x2a4a339c6ef0f5a 0x1bbe19a851f1672 0x1bde2498c03198a) (w 0x1bbc5cd832f06f9 0x17aa377c6f70c12 0x67418c824703ae 0x2e0c21984f51186))) (q (q (w 0xfbc28585210f7a 0x2fe42ad856d0aea 0x2dc43ca8663066e 0x1e9c37783290656) (w 0x29a43dc86f70f5a 0x22f458c86770c9a 0x1ecc339849311da 0x1eac3b487a90f62)) (q (w 0x115c0d0808108aa 0x1ebc16187b7011a 0x22b44da42c3874e 0xe9e1a38afb16b6) (w 0x1e8c09988b5138d 0x2ec0458acf0e92 0x1dc19e89b50812 0x15442ac842f0ab6))))) (q (q (q (q (w 0x1c0c1d384931806 0x1ef41b280d71162 0x112c4d7844f11a6 0x2ee41dc840b199a) (w 0x20404684550f66 0xe9e3d582c30342 0xd944a28bbb0895 0xd2c0c989a48ce7)) (q (w 0x93c4da82351706 0x113c2aa82c900ee 0x2eec5da46ef935e 0x172429086ef077e) (w 0x152458046ef8b8a 0xe3c1ca84bd06e6 0x19cc19a833f09a6 0x1ee437785730f66))) (q (q (w 0xb0c0d0808d08aa 0x2d82339c0810f56 0x11542e488bd0c9a 0xfba377c1a1011a) (w 0x6dc25585eb1922 0x14bc2858c0709e2 0x2f042c8835d0992 0x22a4534829d0532)) (q (w 0x2c64461897f0cee 0x1e943d388ed0de6 0x1da43d487b1060a 0x1eb45c487b70f56) (w 0x156c3da82c3074e 0x1ee4377856d0f7a 0x2340d080810ce6 0xb0c51088c28587)))) (q (q (q (w 0x1bbc2b687bd0ab6 0xe52161c1a10102 0x7b418046738682 0x172465782ad01aa) (w 0x2ce456385a50e06 0x102c4eb84110ada 0x2041d382c30f5a 0x20604684550342)) (q (w 0x2fea046c3a107e1 0xe841f740d59162 0xb0e2ae89628343 0xe9e19e83bd07fd) (w 0xffa377c9330581 0x2dc237bc3b9067a 0x1c0e1948355185e 0x914113862b0cc5))) (q (q (w 0x1c9e2bd85a48c57 0x171a3b4c57b0b91 0x17cc16047a5870a 0x1ece31b826e8f63) (w 0x1ed619a83850a5d 0x1e9a2f7c5ef0961 0x14ba040c0810bba 0x1ede28f85c50b32)) (q (w 0x10f23dcc3dd0b05 0x124446d47bd81ba 0x7c03a815a916b 0x275e1a48406934b) (w 0x309a510c4591965 0x325421e4ac988b6 0x2bbe076876e959f 0xeec204838d08a5)))))) (q (q (q (q (q (w 0x2c7e14f87d89603 0xc625b0c0af0e09 0x10645b04b6b85be 0x14225b0c7d912f2) (w 0xb942dd4b898922 0xd2422483969727 0x3bc5774bb59542 0x2ede1b887ca95df)) (q (w 0x17a25dcc04b0725 0x33425ddc0df01c6 0x9242dc4bc18532 0x286a5efc2e9062e) (w 0x179a487c2e1121e 0xc5a070c0e101ca 0x1dba5fdc2db052e 0x301e3e7800d0016))) (q (q (w 0x224600d82031121 0x301a619c2050a69 0xf542a84c07800e 0x311e2488c3b87ba) (w 0x12f42478cc7089d 0xf541e14c5189a2 0x316e25c852e98b3 0x31ae22880790895)) (q (w 0x12fa639c2fd0b91 0xf545be4c79830e 0x301e3e78c0696fb 0x4aa648c5dd11d9) (w 0x172a035c12700d6 0x2eaa64ac1e503d2 0xcd25d5cc010922 0x311c63d8caf86b2)))) (q (q (q (w 0x240c65d4cb18922 0x15c42a94cb38ede 0x188c0fb4cb58456 0x4940f58044998f) (w 0x23843b741eb8246 0x120409a4cd180e2 0xcfc19a4ce381b6 0x29240cd4cf3928a)) (q (w 0xfac4e04cf581ae 0x33d439080f507d7 0x1d9414a844906e6 0xd944588a4b18e2) (w 0x26fc4db88fd147e 0x298c1f54cf588fa 0x111c1b98cf50e9a 0x26dc47e8a3f0892))) (q (q (w 0x22c58a43eb88fa 0x27044e38aa10dc2 0x154410b80770ab6 0x124c1f587630ab2) (w 0x11241b98a410952 0x292c6388765052a 0x23f451f83651162 0xfae23e89bf136e)) (q (w 0x2d6c1a388ad1381 0x11241f5875d15f6 0x23f451f89b706e6 0x23644db43eb88fa) (w 0x1541c948ad947e 0x33d603889c094c7 0x191a67fc45311f9 0xb042ad88c70dce))))) (q (q (q (q (w 0x141424a81b10aaa 0x342e4bb844e8c8f 0xa0c32b8ae70335 0x13945b385a50d46) (w 0x343e36c89c695cf 0x26dc05c80bf1381 0x29a436389429a27 0xfac6898a4e9a37)) (q (w 0xdcc4db83ff0812 0x139268eca3f11fa 0xffc6388c37986e 0x28fc1c789bf136e) (w 0xe3a68fc4a90ec2 0x28fc68f8d2186ca 0x112c47e4d1f91fa 0xe1461987609a47))) (q (q (w 0xf6c1c9833500aa 0xd2419e89bf1a46 0x30ce51f89b71a3e 0x30cc201807108a5) (w 0x347c1a488fd1382 0x33fa619c9b7147e 0x30ce6198a3f11c2 0x1c844de8ae70ec1)) (q (w 0x314c1ed8abd07be 0xe3425484930ece 0x26fc19e8365066a 0x26dc68f88fd1866) (w 0x31c42724ae7947e 0x113c03884030ec2 0xcf41b284a915ce 0x30cc1b989c1137e)))) (q (q (q (w 0x26dc68f834911fa 0x8842a14ae7947e 0xc140c08a4e9867 0x1a8c311890103f2) (w 0x297c29484c90962 0x23841c984510096 0xcf44e0833506d2 0x29944df83370692)) (q (w 0xee44de83ad0776 0x28fc4db88fd15ce 0x270461b8c4c99ff 0xe3c1b283731a2a) (w 0x28fc47e89b7137e 0xeb41dd84a919fe 0x2b9e4db88fd15ce 0x1d822d3c55b0b4d))) (q (q (w 0x31dc4e04ae795ce 0x2b0451f89b70692 0x30de1dd83b9092a 0x33fe47e8a3f136e) (w 0xcd466586470a01 0x100c3a683db05ca 0x2704038810700ee 0xcf4629872111c2)) (q (w 0xe4422980d71582 0x2b9c5208cff11a6 0x28fc4db89bf0ece 0x294a323c4a911fa) (w 0x290461b8ac1067a 0x23f451f89b7137e 0x30de1c78a3e95cf 0xa0c2a089f304dd))))))) (q (q (q (q (q (q (w 0x27ce2d085a90ab6 0xcf44e0897711c5 0x28fc4df8c370692 0x23f44db83bb0c8e) (w 0x1d9457a819a91c7 0x346c3278c4d0842 0x270419e88f71496 0xdcc2248443066a)) (q (w 0x1d8c4de88e306ca 0x173c1dd83b9075a 0x23f451f89b7137e 0x12a43238ae714ca) (w 0xd2467a840291c7 0x112c2278d1d07d6 0x23f451f89b7135e 0xe5400c89ac87d7))) (q (q (w 0x190a61bc33d151a 0x6ec390850b05be 0x1d340cd80f51536 0xc144e089bd0806) (w 0x293c1a48c031a26 0xfac06b8d1d066a 0x25dc685836506e6 0x26dc4df8c3714a6)) (q (w 0x124c53288fd147e 0x238c254864715ce 0x27543b0464383e2 0xcf41ff8395040a) (w 0xc2c52783eb12ee 0x191c471864314be 0x23f451f89b7137e 0x13141058afe8c87)))) (q (q (q (w 0xfac4bb8359072a 0x18f45418d13149e 0x1d741a389bf15f6 0x23f44db8a3f0c86) (w 0xcd45f887be87d7 0x29041b2848f18e2 0x190c3ae8347137e 0x26dc1d683b9147e)) (q (w 0x26dc46c864791fa 0xfac321875d147e 0x190c46c875c91c7 0x30824dec9b7147e) (w 0xdcc2478335134a 0x101c4de8a4106ca 0xfac1dc83ad11c6 0x1d741a388fd137e))) (q (q (w 0xfae4db8a3f0c86 0x238e1ff89a5080d 0x293c37082950f65 0x292c0458d130b22) (w 0x22c457d87651416 0x238c205864718e2 0x12f426384c902f2 0x26fc2e78763091e)) (q (w 0x26dc321875d068e 0xdcc1b28a4107d6 0x343a1f5ca3f11fa 0x9bc2aa89610ab6) (w 0x13144e0817900e6 0xe5414a83590032 0x292c1ed8a4f066a 0x113c0458d130eca))))) (q (q (q (q (w 0x2bec68e8c711162 0xdcc1f583b91116 0xd1c47e89bf06ca 0x26dc51f86430eba) (w 0xfae321875d115a 0x131c2648179142d 0x83429a4643897a 0xfae23e83ea8c8f)) (q (w 0x2782456c9e10335 0x85425b48fd851a 0x7ea4dbc181042b 0xa3452d49bd8c46) (w 0x270616f89bf8b9e 0x279614689e504d9 0x101a4b3c9670635 0x1cc0af4a17884e))) (q (q (w 0x29061298234947f 0x16da525c5590aa2 0xa344b34a4f8a1a 0xb7c146831c92cf) (w 0xc3c1f5431d8b9e 0x297e1aa835094b7 0xeec532ca9d0811 0x2b9e1dc8558953b)) (q (w 0xee42a882530ab1 0x33d60eb8a02986f 0xee461b82350ab1 0x40c07f877c99ff) (w 0x2a8a687ca2507d6 0x2dc3c24aa3954a 0x6a40ca4d138176 0x280a68dc4bd098e)))) (q (q (q (w 0xa2c16e81b902fe 0xc640fb81f9048e 0x1b3432b86230636 0x88468d84890a8e) (w 0x13c02e83bd10a2 0x2bec1cc83950c82 0x296c3d783eb0b9e 0xd1c4098783108e)) (q (w 0x34763e588f9144a 0x6ec27b88a50d71 0xa341ae8375109a 0x346c38883970912) (w 0x2ec0578d13028a 0x1f2c0cd87e51a3a 0x173c1a3830d0612 0x1ebc47c8a2507d6))) (q (q (w 0x109438848a594b6 0x278451c828d10a6 0x66c1ca8145080e 0x344e18687cb0302) (w 0x2a4c68ec3810725 0x109451c88529a3f 0x23f43884d238302 0xc343e5819b1a46)) (q (w 0x224077814691fb 0x1bc12e86410f0a 0x2bc5f080cf07b2 0xa0c14685a50e22) (w 0xd240cd830d0f96 0x229453c88fd1a26 0x289447c8a5b0f5e 0x22b4147885307d6)))))) (q (q (q (q (q (w 0xfac18687cb0336 0x229453c8a5b0f5e 0x18fe31f82c08c83 0x101a320c4790c81) (w 0x1ebe1a48aa107aa 0x1a8a452c04f13b9 0x6042e784b7172e 0x142467c85008d47)) (q (w 0x23f635884f4915b 0x27760dd82df119d 0x13125cbc14307d5 0x125419a8cf986b2) (w 0x11442828509070a 0x13144f088289a27 0x2be46388359143a 0x20ac689836b01aa))) (q (q (w 0xee41f581b10376 0x11b45304af9875a 0xb7c36387310a8a 0x233c30d883305b2) (w 0x88457c81f71426 0x101c1cc83b9105e 0xc00d801d0812 0x208441386410b9e)) (q (w 0x1f1c52d87ab08f6 0xc243f0819b061a 0x1cc230dc3eb172e 0x233c41982df08da) (w 0x101a530c5cf1426 0x125419a83431a26 0x20ac2828509070a 0xd42288a610376)))) (q (q (q (w 0xeb41dd877d006e 0x11ec41088270c82 0x1f840cd8a5b0f56 0x186c1f58b970612) (w 0x100c5468aa294c3 0x20c448a870c9547 0x6a43298a39051a 0x20840bc8195034e)) (q (w 0x1f1c52d87ab08f6 0x28e41dc8a609473 0xc340cd861b1546 0x2084413864107d6) (w 0xfac0a28b9708f6 0x1c3c05b87008c37 0x29861a384c69473 0x5840ad89e10d2a))) (q (q (w 0x13c0248683128e 0x5141f5468387d6 0x2e5e21280d295f3 0x1a0c141828f0dae) (w 0xfac024804f128e 0x13c024876f0336 0xc3457c83eb0c36 0x186c02780490e02)) (q (w 0x2854422494787d6 0x20ec3268cf313ce 0x210c4ba89e10636 0x66c3e488390b9e) (w 0x20f459485469a27 0x19340d881bb13ce 0x2ca62e78a1b1426 0x21144a28c7f0199))))) (q (q (w 0x21041108d131652 0xf5c1cc83bf00de 0x66c1c68c6b08a6 0x1cca594c7c91072) (w 0xdc40f5883d13ba 0x1bc2e7838f0886 0xb7c236873283d7 0x6ec50988cf108a)) (w 0x114c2278371107a 0x9dd8b9e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(52,65289816507438526505386137),(53,8117414157133615882380),(64,11677712430),(70,103367400751576146292432918),(71,113813010768011),(106,8412683683694915084441),(112,122407096840658888262115334),(121,707150362641645626),(123,316950432973840415854866948125),(152,28413003779752411055472662),(156,576512431430516758),(168,80273610948643),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,194621209362531),(202,819750800968704134),(203,1035929631336022183),(204,1035923583082487942),(205,778304),(208,103367400751576146292432966),(230,837765199746654346),(231,1053944579064430763),(232,1053937981860438154),(233,1053944578930204810),(245,1342626246885778959425496936377993984285928495886088233007),(265,16107577518),(266,463924642386927654),(275,11289668611578937106450),(279,1026942225236975816),(282,837769598330101906),(283,1089973376620331187),(284,1089971177462849682),(285,1089973376486105234),(286,1089973376620322962),(315,7504798598752878621158330841317442),(318,8486475169637500305608),(319,8892371093253520957623),(337,2434136757675242939008448914014232),(353,37783396492985339442855992),(362,136905372827879),(398,235228254685754509524822335510),(403,216060746432578),(413,179227241013254),(429,1085494518286573769),(432,181425458995210),(433,3911160149773684064266),(456,968389382498762887),(461,30226503189645944101617670),(465,21269980662231255074148972276409188386),(467,8966090515553747280019),(468,12470404365078758055954),(469,8634116677871190270156),(488,63140926257734053179022700758793134146),(499,9335137998015148269772),(501,1294431),(531,1089990971155439762),(582,194620672491619),(583,16242262243),(585,15705358563),(586,16242229475),(587,136355885244595),(614,197919140266024),(615,197920146923560),(625,1080992019110232232),(626,623996742093032377857938645192),(627,1117024664621220008),(647,217710618034220),(648,200119438647340),(659,1080994218401956012),(660,9298244509318241878237),(661,1135039063399170220),(691,36272091640017462015574068),(692,37481017459632091190280244),(693,13724936103172250435636),(703,1135043461982863540),(704,1117027414004367540),(705,1135041812513849524),(706,1135043461982617780),(723,1121523865061097589),(744,28992077918),(751,14351864145614343323654),(752,120410415939723),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,15089733908562725388294),(757,15089887040847405711394),(758,3449143),(759,1400676665629884486),(760,19260629030),(761,3547451),(762,1135039612953886923),(763,3186967),(765,3449113),(766,3416349),(767,3514653),(768,3383583),(772,1035945575932575944),(773,4722789871266356781078),(774,14499591230488700059682),(775,14647165183078376472610),(776,14794739135668052885538),(777,3187043),(778,3187015),(779,990912324880752787),(780,27716345898),(781,113260436250719),(782,468430992672415782),(783,70375052795942),(785,3547439),(786,3186995),(787,14757656497436332810258),(789,289708195437619623903835349010),(790,837771247731761298),(792,2066283060076317294614),(793,129207784136843),(795,3547447),(797,3350841),(798,1040450275608510671),(799,1364623676401860634),(800,14631043167),(801,4685796227187843842207020426387478),(803,132506990272685),(805,80273610948675),(809,427877702486581286),(811,3547457),(812,4722789852024635015190),(813,30226244840626380884492294),(814,37480390175752495332605980),(815,3285353),(816,222657816199234),(817,224307083640898),(818,3318099),(820,3187019),(821,1085497268340605101),(822,3187027),(823,3318105),(824,1121530463137489065),(825,113812943519879),(826,1544805047241244760),(827,3514711),(829,3318109),(830,1121530461929537689),(831,2842911),(833,62567298258393560858951735),(835,8966104026352293486731),(836,80273610948709),(837,711649014735487006),(841,3514721),(842,1035908187906162790),(844,1089951383434608754),(846,3383655),(847,3449191),(848,11585073225236054728730),(849,2089330854138393040985174233767983),(852,131951194357894),(855,3383659),(856,2973999),(857,3039595),(858,3481963),(859,1634877039788654680),(861,1085494518957547718),(864,702641815480746012),(865,139104060407989),(866,3121523),(867,3416435),(868,1950091627960090666),(875,1116972981198831736),(877,1117027414004408500),(878,1441220604597854264),(881,1288077325875011610),(882,3394610777814538117142),(884,995415378108162204),(885,8389353560),(886,8966176068551625236614),(887,1562782060006162458),(888,25569525854),(889,28186771550),(890,28455207006),(891,8966104026902922125513),(892,69823509818040105039192202),(896,684627416971264024),(897,9335137988668561154249),(914,1292566082363998234),(915,1139547609419415733),(931,623996742093032377857938653384),(948,1139547609687883957),(949,851278747542053002),(951,819735405792378934),(953,837749804301860922),(955,1053968764360220736),(956,11585118278274758623261),(958,113259496685702),(960,963869287847886934),(962,981864992377716826),(963,837771247530205330),(964,125903880405126),(966,8412526043962317013138),(968,11806492703664504242205),(970,9003105606939157643476),(972,132505983885488),(974,3468240117676453912601),(976,1135006073687965820),(978,1139544860976062652),(983,968391031765778567),(984,1950091627960025114),(985,1950089428668301334),(986,8892375604000712196296),(987,9335174030110165246157),(988,1135041812513890484),(990,104575551798932480008347677),(991,74962256293719262833090758),(1077,1139547611231617208),(1093,1094495120471548102),(1094,2629919),(1095,1445707159513022486),(1096,100067437764751),(1097,3837386676579267330086),(1098,113813010866315),(1099,70375052943420),(1100,157788509052988),(1101,136355549216857),(1102,1715941833081323608),(1103,1288079525166702614),(1104,86447346669393529881427990),(1105,783720354011013254),(1106,127007485845639),(1107,4722789856972504293398),(1108,3449209),(1109,72846488071511477347426360),(1110,8670987639222433071242),(1111,1094503917638443206),(1112,1026940026482163865),(1113,3383599),(1114,614091710584585833374241325254),(1115,4722789854223926706202),(1116,1697927434571841624),(1117,2892063),(1118,27717009502),(1119,3088695),(1120,2892087),(1121,4722911482202540408888),(1122,70375053164632),(1123,3383611),(1124,3481959),(1125,1914086473058533414),(1126,4722911475605470642232),(1127,576496490458243114),(1128,4722659247634904334374),(1129,1058466873409683663),(1130,968389932254576791),(1131,13893189703),(1132,127008023109834),(1133,74962256293719262832951494),(1134,113813078196363),(1135,8412670174545636294795),(1136,13892804747),(1137,972895730300936330),(1138,3547423),(1139,1360143716006092842),(1140,113812742398087),(1141,131956026343517),(1142,28723642462),(1143,2482463),(1144,1080949676838461499),(1145,13892698183),(1146,166033168457775),(1147,8412683683694915035271),(1148,14631485535),(1149,1288081176581857311),(1150,1364650067902414890),(1151,166033436925999),(1152,11142671185719375781918),(1153,1094477525801844870),(1154,11437526296992653131814),(1155,11806492736650255753272),(1156,157233854013465),(1157,117657341517870),(1158,139104596893867),(1159,4722929468561154195482),(1160,139104396075240),(1161,1044962122311065775),(1162,1121523864993988761),(1163,1139547611231568050),(1164,4722789856972772728854),(1165,1121530463808848073),(1166,963850593868234838),(1167,3088699),(1168,2892097),(1169,10604257310),(1170,10201604120),(1171,38690238400125902631952440),(1172,616566985867723449839307464764),(1173,119861130018911),(1174,986403780672577675),(1175,3383643),(1176,38689094629935190389702730),(1177,2842939),(1178,3416379),(1179,2580767),(1180,12483305530),(1181,14630789210),(1182,1134987379708313724),(1183,80273610948672),(1184,30226244840636278234218530),(1185,7505387898412236316570225952514146),(1186,1139531116141191322),(1187,720656214325452824),(1188,3481903),(1189,28521652262),(1190,118211795427475),(1191,1396217593001721878),(1192,9298280542513307254996),(1193,9334975834338937225364),(1194,117659421892654),(1195,117661569892447),(1196,7822338331537795268742),(1197,833265998635532440),(1198,15369715807),(1199,138553095848031),(1200,3383607),(1201,4464634531777360658488),(1202,2629943),(1203,4722659247084544401430),(1204,1414228693312036890),(1205,16980418780),(1206,3449175),(1207,2810143),(1208,76473708761179824573751496),(1209,1292563883072307222),(1210,1117010367546572857),(1211,1139536064883155144),(1212,1117010367546597430),(1213,2892119),(1214,3416445),(1215,3514655),(1216,1121530462063755417),(1217,11548112178695171801122),(1218,213311967363138),(1219,16980418748),(1220,7933050325029493072014),(1221,423388948413816892),(1222,117660227199034),(1223,986407080079573139),(1224,87420973473856),(1225,1062978718233223343),(1226,1085494518286508233),(1227,1139547611231699122),(1228,1094504467595583658),(1229,576496490458243110),(1230,3416411),(1231,127008023109774),(1232,1139547611231748312),(1233,2031745),(1234,116009685147786),(1235,1085494517078286505),(1236,7969961814927749578899),(1237,113812742463627),(1238,932353986195079302),(1239,990912328639307915),(1240,1134992872366907451),(1241,8929061886975671803965),(1242,783706608773414958),(1243,463924642386993199),(1244,8633787858466026315806),(1245,8929278060856559296542),(1246,238047421874214),(1247,28714386562823242708623382),(1248,235228254685754516121892102166),(1249,16309330130),(1250,423364206046470166),(1251,1693419988129865753),(1252,157236270161951),(1253,16174620839),(1254,8486340030308973068315),(1255,70375052664858),(1256,70375052664854),(1257,16711983288),(1258,132505715417264),(1259,972895730904776839),(1260,2170465435547780508135207559380998),(1261,129206173802669),(1262,36391957340264637571262279454877507631),(1263,120410080493651),(1264,3800457156886654279727),(1265,3449203),(1266,3505174138220519301142),(1267,3383667),(1268,118211392684167),(1269,118211392954503),(1270,101716705263788),(1271,1026940026280837319),(1272,62265435657320881470562359),(1273,5050894460773731803735194545209366),(1274,75264635363109006095352008),(1275,1135039612953886924),(1276,113809588076679),(1277,4722659249834732961818),(1278,28714386558320192837099546),(1279,34760565381055563587575855),(1280,139104060407869),(1281,2028404384168011861222355525255174),(1282,4722780864069048614938),(1283,13873000952519625441336),(1284,2454431560583631633385445453561890),(1285,9298275992726473170974),(1286,1360145915297783846),(1287,16174129257),(1288,226507985788988),(1290,13651153631026661179442),(1291,73148055835491134084399250),(1292,1630433364417462346),(1293,1441222257891876923),(1294,1116976274834137143),(1295,9150422825756194070571),(1296,4612109406826045907003),(1297,990912328639144095),(1298,14631419999),(1299,7895891062923622555703),(1300,13208332681418425950255),(1301,14020520861914041843820),(1302,121504625573976),(1303,1058466322848465038),(1304,129207784038539),(1305,14362984543),(1306,129206979223647),(1307,1441222257623441463),(1308,48060409819999336426815512),(1309,1139543212648317098),(1310,1666466560019808306),(1311,98416425255046),(1312,1103484175502434450),(1313,113812742332567),(1314,139102985822269),(1315,1139544862318485724),(1316,284754923422195783419971215386),(1317,8966135548799832473746),(1318,711635265403674654),(1319,114852675792886373519163437),(1320,13651108582383788974135),(1321,9335079442422691348680),(1322,986406529451647123),(1323,118211393175753),(1324,576512433712496696),(1325,1433695),(1326,68916704763853643288092819),(1327,1035947225132884102),(1328,1040455773166624934),(1329,7637861869308599156870),(1330,8486470663288824971398),(1331,32644945066126123295129626),(1332,3416427),(1333,1400678314561585194),(1334,1103514963975757970),(1335,127007486189710),(1336,13355960682153647882282),(1337,139102986403949),(1338,132506990731465),(1339,119859250454586),(1340,126458467762271),(1341,128657491050591),(1342,1139545411738575036),(1343,136353266737207),(1344,1040455772629557383),(1345,120410416398475),(1346,1058466323049865370),(1347,1116927895785627673),(1348,8523422699330979070094),(1349,12281446430),(1350,118211594494102),(1351,972895730905194646),(1352,1094495120404332698),(1353,9150670557827942875336),(1354,702630265642000443),(1355,118211594215559),(1356,1026942225639637192),(1357,139104060383445),(1358,69521315270132641979064454),(1359,990912329109119178),(1360,968389382498336903),(1361,8412701704141543784598),(1362,120410617782426),(1363,76473745650164372365574357),(1364,10552528522490501906463),(1365,1040450275608486035),(1366,851282596168302748),(1367,10670833718),(1368,113813010784415),(1369,1121515068766748853),(1370,2064513),(1371,977398780709625990),(1372,1094495120471548054),(1373,9335110968170442760379),(1374,133605831188693),(1375,1094498968963555482),(1376,129207314800838),(1377,8412701696994047139994),(1378,1139544862318493869),(1379,136905573990569),(1380,3468397761806360600605),(1381,1292603468108496984),(1382,38689094629933537296597014),(1383,7018248577946078808968689353449498),(1384,1288077324264357913),(1385,1094498968359362743),(1386,11584825526706189361181),(1387,37782400143609433833070618),(1388,38690238458685344117882936),(1389,4722789871818260496410),(1390,68725584314442),(1391,1099011915513651410),(1392,1292566082363932698),(1393,8634067138824709456076),(1394,3468240117676453912598),(1395,1094498968963571890),(1396,11584848044704326213661),(1397,7505387856700126030729720984199195),(1398,2596457946921700691196017059119164),(1399,6715331001493094449206),(1400,13873055053439984148568),(1401,136905372786864),(1402,1441222257623441433),(1403,10551960980964509982742),(1404,10134610015),(1405,1040449725517127830),(1406,8486488679886425268424),(1407,932353986195153054),(1408,66196621656182437750923407),(1409,287236849347507371761057022026),(1410,1139539913509396685),(1411,1139539913509298381),(1412,11437373169657520209951),(1413,4722789853673566847002),(1414,38689094629933541055152150),(1415,28413003779752412666126362),(1416,1085494518957400233),(1417,1035925232752582790),(1418,1950089428668399638),(1419,544755279439118144216222564490),(1420,27918336094),(1421,576529478089113629),(1422,10551947485560401289245),(1423,9150404751430072582169),(1424,1666466560019677234),(1425,1094495670428213395),(1426,4722929496601989464156),(1427,932356186828955787),(1428,1342626246520314317160814840615010903098537587790819319855),(1429,118761685926023),(1430,133605831123122),(1431,13893189767),(1432,1121523315976634537),(1433,1121530463808979113),(1434,3468379729814993911839),(1435,119858445148206),(1436,1139547611231781084),(1437,1099011914909294775),(1438,1121523315976364201),(1439,1121529913046130869),(1440,93696068076206599713513494),(1441,70126220951341723301773511),(1442,8560329705974331457736),(1443,1040455772629418119),(1444,129758144356491),(1445,1121530463808970968),(1446,127008761307271),(1447,11584965138294637936671),(1448,8707921672962785788108),(1449,1058472370632253645),(1450,1121529911972389045),(1451,75263639121825537983979703),(1452,104575551798932479471476767),(1453,1040449725315375251),(1454,1058466873409683661),(1455,76171477315282266889027794),(1456,9150404803113427607606),(1457,1135039612953657449),(1458,8671005662968670707912),(1459,7261726632733512537841696343122018),(1460,3514715),(1461,1441222253865295901),(1462,1044962120431968425),(1463,2028456387321880146418571698987031),(1464,1053962173465329862),(1465,9335151511563212128460),(1466,1012721393799923246164617715722),(1467,1012672734756945604285477224482),(1468,13892698187),(1469,70375052943416),(1470,981904030141407383),(1471,262474119589653374185372729350),(1472,176477924745242),(1473,810743601982406702),(1474,134156727500883),(1475,134156726722611),(1476,1094503917571096746),(1477,76171514199766513923948765),(1478,1139531665762771132),(1479,9335137995815588044974),(1480,1044962121035858055),(1481,114852675792881974466011165),(1482,14020592919508079771740),(1483,9187446923793049788566),(1484,4650209049288385189583074884517069763633700946),(1485,8486466158039729242251),(1486,579425459663930110101102878920),(1487,70730646931632093518201032),(1488,1121523315305160857),(1489,1666430276203339858),(1490,1139531666299707580),(1491,1044962121035997319),(1492,9298240006267967611082),(1493,76171292834334579537576138),(1494,76171182131347190535807180),(1495,12617996332616565317657),(1496,4021867644610402598956),(1497,4021867644610402598973),(1498,66196621656182987506696327),(1499,8670902071378999722038),(1500,113813010899083),(1501,123615100291544634567647238),(1502,4722789856972705824797),(1503,1288081174434144285),(1504,11806492736654013898805),(1505,1085496717980852429),(1506,9335169527061703000269),(1507,626472924366164552817562976456),(1508,76473745632148873740386504),(1509,1288114711418036255),(1510,118761685434451),(1511,104576695506072249255059485),(1512,1139545411738632373),(1513,9335169527061367455956),(1514,544757697290793403921059741836),(1515,968389378673074311),(1516,1062978719844114637),(1517,1121523315976560841),(1518,113652309276035493841911896),(1519,114859759356126423664828469),(1520,972895731106177177),(1521,1139536064882999453),(1522,13466573562360965169186),(1523,1932114615195107416),(1524,9335169527061367455961),(1525,1085495069049110697),(1526,8929206035155875651785),(1527,8929206035155875692742),(1528,1085494518957662409),(1529,1058470171139195019),(1530,1121523315976626377),(1531,8966203116541158547657),(1532,132506990485703),(1533,11806492703664504217625),(1534,1103507267192979656),(1535,623996742166823858302160109778),(1536,1094504467595583690),(1537,1139544311555875029),(1538,1044962120432017577),(1539,819754099772031030),(1540,972895730301067417),(1541,1139544311555596466),(1542,136354006221005),(1543,990912328638914717),(1544,132506655146153),(1545,1085496717980950733),(1546,8966144556550051135635),(1547,38689094629933541055152198),(1548,1040450275608510665),(1549,38690238436155800974721084),(1550,851282595832750218),(1551,1058466873409224843),(1552,127008761258150),(1553,4722888963654916227154),(1554,1288081176313389087),(1555,3468402265405987971101),(1556,73450951463264434129682638),(1557,1040450275608019079),(1558,9335137998014275797193),(1559,1139543212648243401),(1560,5132051339918259620950751416254652),(1561,13651113095330338922551),(1562,8929215044004330766538),(1563,1094498968963571893),(1564,576529478088925243),(1565,133605831155925),(1566,8929264583050610270409),(1567,1135039612953878729),(1568,118761684885527),(1569,111833755868118619438080050),(1570,120960977158219),(1571,1094503917571219669),(1572,599233709292125307270466224332),(1573,6490997537324055928356931486883896),(1574,118761685901447),(1575,1441253594174595132),(1576,5050924178894851949597395089244358),(1577,1026942225773822109),(1578,972895730300870791),(1579,1139547611097555175),(1580,981904030141407378),(1581,1085497268072374471),(1582,66499000730108219589451930),(1583,8560329705972183711912),(1584,1139544862318362829),(1585,1121523315238314134),(1586,136905572950073),(1587,175934276632641),(1588,103375185313605698009620562),(1589,120960977551507),(1590,114852675792889122835365948),(1591,9187564044325960188108),(1592,1121521666105204940),(1593,1139544860908757149),(1594,71032730754029767500349595),(1595,129207784562827),(1596,1044962122311000233),(1597,8560329705974532849870),(1598,139104597450925),(1599,1121521666105114777),(1600,623997044361412295409798979800),(1601,76171514204273961640591561),(1602,9335169526511544508630),(1603,1139539913106604205),(1604,1058466323519676623),(1605,990912328638898323),(1606,9187564043226314375342),(1607,1139547610493149365),(1608,28723363905),(1609,1139547609687875765),(1610,139102986313901),(1611,132506721919145),(1612,10551947485560669921311),(1613,1612416766616059942),(1614,1121529912375042229),(1615,1139540462862180509),(1616,1139539913106366621),(1617,1121523865061089449),(1618,1121528814205862057),(1619,9335174030111171870889),(1620,139104396075113),(1621,97318457401512),(1622,1090000867968205002),(1623,1049464072067252428),(1624,601709892008019875145216278732),(1625,601707171482019217629267410998),(1626,1121529913046163637),(1627,24898437214),(1628,127007486197961),(1629,1094498968963268755),(1630,76473745663678469782593736),(1631,616566985867723449839307464763),(1632,1139544862049927341),(1633,1117020815256895700),(1634,1053962174002225353),(1635,29058523178),(1636,10551960978765486702617),(1637,130306826453197),(1638,76473745663674071132086487),(1639,4722789871818059030584),(1640,7637771786870221488182),(1641,1121529911972421813),(1642,1139544862318100653),(1643,626472924476876542457211945160),(1644,626472924476876542457144828104),(1645,122406174359336165880971270),(1646,9187573052624927908041),(1647,75264598474127207284015278),(1648,129206509478086),(1649,157236269932573),(1650,8929215044004330725581),(1651,136904768422005),(1652,1612398074985767010),(1653,1044962122311327951),(1654,1035947225669820618),(1655,1058472920723677391),(1656,1040451924875927757),(1657,626467483757186866425871523994),(1658,16616688737389691836617105506075492358),(1659,8670996651920655474888),(1660,1040450824424702118),(1661,819750800968704143),(1662,1026942225639629000),(1663,73450582456316567458594962),(1664,4722789871818260430874),(1665,129206508961931),(1666,1094493471136735379),(1667,1121529913046376658),(1668,1121529913046393045),(1669,9335079442422691332250),(1670,1094495119531794579),(1671,113260100632671),(1672,9187564043225576104141),(1674,76171514199766513722491084),(1675,1094493471136465043),(1676,1099011914909573333),(1677,8523413684433464967302),(1678,130306021105806),(1679,614091105752709606192388309134),(1680,120410416455878)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c3c5948d2103d5 0x2c04485898d13ba 0x3fc18683090336 0x12423d8641128e) (w 0x7ae57c83eb0c36 0x151c0dd81b916fd 0x22cc4f3822103ee 0xefc0bf864d1082)) (q (w 0x194c4f0831b0732 0x26340cd8a2713ba 0x242c3bf88110f92 0x3fc1868b010612) (w 0x11ec32085cf00ba 0x32457c83eb0c36 0xa34341465383d6 0x124186876f0336))) (q (q (w 0x7ac32983eb009e 0xeb404441eb8c36 0x1b5c2128be1019e 0xa0c146828f0e02) (w 0x5a467f86991492 0x1dbc3b986c102c2 0xd3435188288c37 0x33fc2048489066e)) (q (w 0x1f1c524882f0772 0x2e5c418465385be 0xa0c146828f0e1a 0x1f1c3f087310ca6) (w 0x296c30d8bb50f56 0x3c406b8309061a 0x66c32081470206 0x31fa30dc3eb03d6)))) (q (q (q (w 0xd2c1a080d315fa 0xa0c4ba8a27072a 0x40c48e88391466 0x11ec3e48641028e) (w 0x12da329c3eb061a 0x20ec0bd8683866e 0x12440b183970912 0x20f42f383710a12)) (q (w 0x6c40dd81b30372 0x1934463869d0582 0xc5c4208219043e 0xb7c3298a4913fa) (w 0x1f244c687330022 0x204441b891d0f5a 0x66c30d8a330efe 0xc2406b80f10206))) (q (q (w 0xfac2e78147061a 0x7ac23d864114b6 0x28cc0f589f88433 0x190451985e1123a) (w 0x186e10c81eb08f6 0x1a64137848b14d5 0x1dcc67f828d0376 0x6040b083090336)) (q (w 0xdc434a800f0ede 0x5841cb84c706ba 0x1b02329c5e102b6 0x1dcc227831d18a6) (w 0x60418481410336 0xd1c19e83fd0d2a 0x2bc51c808b0ca6 0x178405e876f08f6))))) (q (q (q (q (w 0x2ec2f089b50176 0x40c4c484528283 0x1e240a0431d86e6 0x20a20a0c0bb063a) (w 0x18c40bc8181098a 0x20ac19a81bb06b2 0x113c552837707b6 0x209c04583ff08a6)) (q (w 0x2ec687877d0f56 0x66c14683090fc2 0x5043e380af0e1a 0x2f452d864103d6) (w 0xc7610c83eb0c36 0xf7c318c3430669 0x2a9418e83770926 0x2a4467f8555089e))) (q (q (w 0x85c110882f0772 0xc240cd87e113ca 0x1df468787c70e1a 0x2bc05d8141104e) (w 0x864045861b017a 0x7ac3208a5b07d6 0x124c1ef8a888283 0x211210cc5590aaa)) (q (w 0x26fc39982e108da 0x86442082211382 0x114c2278aa506e2 0x28cc41c87c90e1e) (w 0x1cc03a819b131a 0xc2404580b70152 0x50407f830d028e 0x11ec32083eb03d6)))) (q (q (q (w 0x7ae1a38d1a8283 0x8660c1817d1405 0xafc32285ff0229 0x50409d83ea863b) (w 0x171c1c284748bff 0x122c2a0461b8b92 0x8ec12985a28c83 0x1a8e11085448ca7)) (q (w 0xfaa485c50b0a09 0x15124a3c141027a 0x11e438849898d8e 0x270609e8140936b) (w 0x21624eec22104d5 0x279625084a319d6 0x2cda501c4790f95 0xfdc1ca4a1394b6))) (q (q (w 0x28e623c884e944f 0x29ec14681bb11a1 0xe4c2128367136a 0x28e42e783351a3e) (w 0x6041848a770336 0xc34501899f14f2 0x25745138a8d1426 0x11e442848d187d6)) (q (w 0x8842448557136b 0x1a7413584b7042e 0x155e509818112c2 0xb6417085c912bd) (w 0x155c326831712bf 0x107c20e83dd143a 0x102419b88d107b6 0xc3450185cf144e)))))) (q (q (q (q (q (w 0x29e41848a770336 0x66a2abc3eb133e 0xfac1848a7712be 0x66c2e7831891a3) (w 0xa3c23c885292bf 0x9ac11089b49493 0x12d426485a11492 0x257c32689610d3a)) (q (w 0xebc1ec83d711a2 0xfac1848a770336 0x224a34eca130302 0x29ec29781bb0992) (w 0xcd41c983670702 0x101c19b833d0d3a 0x29e40c085570806 0x25741848a77133e))) (q (q (w 0x284c1f5830d1406 0xd1c26245579472 0x50409e85568d3b 0x2a3c4ac455787d6) (w 0x1e2455183ad144e 0x1294297885e8f13 0x234655188938946 0x17843c483650725)) (q (w 0x251c4f488d10776 0x32b22abc5ff0aae 0x20c40ee81cf1252 0xe1c4f88535007e) (w 0xcd441989b1070a 0x296c2e7897718a6 0x50409d8827144a 0x20bc0cd830d0f8e)))) (q (q (q (w 0xfac18487e108aa 0x2fe41ac8406807f 0xd5c20341cf8a5e 0x11b40a745ff86b2) (w 0x31c450e89271066 0x1f1c2e7840701aa 0x1f8422a819b061a 0x73c28583290612)) (q (w 0x114422983ad007e 0xfac0a0813b1522 0x3562ab8a25104e 0x278414185a914fd) (w 0x3541a183551052 0x296c3d5803f0bfe 0x2a440cd830d0f8e 0x4ec22983ad08a2))) (q (q (w 0x155c1f58a250282 0x19344b0826a807f 0xa34012831b02f2 0xca41a288f70e1a) (w 0x22cc506882a81ab 0x125432681811826 0x20c44948a1b1052 0xcd441989b113e2)) (q (w 0x1df406a897718a6 0x1f844168221007e 0xc2452d87ab0b9e 0x20bc0cd830d0f8e) (w 0xeb422884551522 0xfac0a0813b08a6 0xfe2ab8a25104e 0xd3419a836d0ef9))))) (q (q (q (q (w 0x60441484c717e2 0x296c3d58a2502f2 0x109438640d5904e 0xa0c53f828d0b4a) (w 0x12242ad80d504d6 0x25844f385470a8a 0x1c340a4873081ab 0xc6c18c828d05be)) (q (w 0x20b411080d50c9a 0xc242e7803f0fc2 0xe640cd830d0f8e 0x2a8c1dc882f075a) (w 0xfac0a0813b104e 0x2a8a01fc557144a 0xfac01f80ff0776 0xfe2ab8827144a))) (q (q (w 0xfa06ac2e50e79 0x297a01fc3eb1382 0x73e2048403003a 0x131a1a2c9ed01a1) (w 0x101a2abc01b003a 0x17fc19a47898686 0x23de1c688ac9167 0x5041f5813f007d)) (q (w 0xfc52d8954807f 0x3c42368450924f 0x28cc51a8392928f 0xf5c2284955807e) (w 0x13d24aec92d078a 0x6ec30c49b594e6 0xf5c1e246198c9a 0xfc23d883e9383)))) (q (q (q (w 0xaf44638a1093c3 0x2c5a4f8c22113cf 0x172c536852100de 0x1ccc23685c9089e) (w 0xb6417082df108a 0x2c5a4f8c84113e2 0xf642ba8521010e 0x172422785cb1646)) (q (w 0xb7c399814908da 0x19cc48e4a0385b2 0x156455f83bf066a 0xaf427b82170912) (w 0x257c32688c70d5e 0x20f449381bb13e2 0xd741b2837312aa 0x1f2409f88390726))) (q (q (w 0x66c184898d061a 0x23e44f08a330276 0x173c1f58141007e 0xb84501884492bf) (w 0x20f40dd89f112be 0xe4c4aa836506e6 0x278449385cf0f92 0x66c09f830d1466)) (q (w 0x50409d8309131a 0x11ec01f88f907d6 0x4ee26884be807f 0xdf209fc33f19f1) (w 0x122c426414186fe 0xfae1ab83528337 0x150a2e7c35506a5 0x136c29748f98916))))))) (q (q (q (q (q (q (w 0x140c28d878c924f 0x18b412684a3059e 0x25562d28ac70b42 0x12942218c710f29) (w 0xb1428185090b92 0x15b42a88553059e 0x5d465785a292bf 0x257c4c6c2350c5a)) (q (w 0x154c2a8807b12aa 0xb2c11a49558ada 0x171c1bf824f0a0e 0x171a165c5190b8a) (w 0x128c3c6851b05f2 0x2b1c2d0862d049a 0x30ec4aa45078b4a 0x154403d82cb0a0e))) (q (q (w 0x14aa165c56d0aa6 0xac40b581ab0a6e 0x31fc19a83590b46 0xb3c65a8503094a) (w 0x154403d82cb131a 0x1422283cc3b0aa6 0x220a4aac5030702 0x1fbc3b0880715ae)) (q (w 0x1be44ab845101ae 0x64418784c7069a 0x85c0ae81cd165e 0x1ec167823502e2) (w 0x346c1fb834e8df3 0x1be400181c918ee 0xe141c0851509c6 0xb3c11a816d0652)))) (q (q (q (w 0x138a37cc07b12aa 0x7f41038535098e 0xdbc3ca81cd07ee 0x168c37c850106d6) (w 0x8d4316816d02e2 0x141c1948955059e 0x154c2a8807b0596 0x36439e45079876)) (q (w 0x140a37cc7ef0ec2 0xd3c68d495f8a2e 0x57a4c6c3790006 0xc1c4c68375169a) (w 0x27d419a8d090766 0x70c284895512be 0x1694126878d0c5a 0x141c2d084a3158e))) (q (q (w 0x26362a9855100f6 0x9404585dd114d 0x65c4ab828300b2 0xc1c0af8761100e) (w 0x1e545d683770612 0x154c2a8807b0c5a 0x229c2eb8882804b 0x1d5a0cbc03f100e)) (q (w 0x22c0cb876715ba 0xee414183090bfe 0xcac26b8357004a 0x2554284835d131a) (w 0x70c4af83990596 0x1694126878d0c5a 0x141c2d084a3158e 0x962a9855100f6))))) (q (q (q (q (w 0x1a620cbc6c90ba1 0x141e431800b000e 0x1fa400580070ee5 0xf5c1e346c9801a) (w 0x2c3454957888a 0x1d6c006875b000e 0x2c006893e931b 0x3324f0c801000e)) (q (w 0x22e42ca49f18816 0xd3e610834e9173 0x12fa501c491098d 0x29f42c04a138922) (w 0x289e66085c4944b 0x191a519c497088a 0x146c2814a358a42 0x112524c1c11473))) (q (q (w 0x28942bf4a5b8712 0x116422d87428aff 0x1d0420c86fa944b 0x214c20c87108df7) (w 0x29ae22d872a94bf 0xdea53bc3bd14c9 0xcd253cc453154a 0x118442a4a7b8762)) (q (w 0x171a512ca250e6a 0x19d40464a7d8ada 0x29fe24587d08ceb 0x1422293c3850a4d) (w 0x156c5c241c7838e 0x171c29385c89513 0x100c59580c08a4f 0x83c106898c95af)))) (q (q (q (w 0x2c060e0895e95f3 0x2c5e1bb80f908a1 0x2faa594c1ab0a61 0x6944c64b3789be) (w 0x2d3629785370a42 0x291a5c2c6150bc9 0x14c25cbc51317a2 0xec0854bad89a2)) (q (w 0x15ec17a85c6976b 0x1d3c2ee8b7a97a3 0x2fae01f85a50506 0x2faa656c9e30a8d) (w 0x25dc5f1847507b6 0x15ec3ad853709b6 0x2fae5e88c93070a 0x32be01f85dd1189))) (q (q (w 0xa0c3a785dd199d 0xfc2d085a30816 0x14b4660c4550af6 0x2fae6498bd117d6) (w 0x14ba667c4dd192d 0x137466785a30b7a 0x344e1468b7a9a1f 0x1d6c28f8c7f0dfa)) (q (w 0x14bc3a585dd007e 0x32de65b85429a3f 0x347e26e83051a3d 0x1d3a690c20f0a6d) (w 0x325c2d44d1f9a3e 0x263426e8d1f192f 0x26ec65b4beb97d6 0x12fc3a5875d0442)))))) (q (q (q (q (q (w 0x16a424781a70552 0x1d8c2ad84dd194e 0x248c5f5874d0ada 0x168265bcac7007e) (w 0x17f408a4d1f8af6 0xb7c06e83170c9e 0x25dc5f187570e42 0x1d3c2ee85c908aa)) (q (w 0x15ec3ad828304aa 0x144c2e34d2389b6 0x347c69185a49a4b 0x1d3465b898d0af6) (w 0xa6c4a04cb797d6 0x19342798317036e 0x177458c88bd14d2 0x30ec16c89bb0e9e))) (q (q (w 0xcd437e83c90b92 0x1714285851f18fe 0x1d643a887450eb6 0x124c26d803f047e) (w 0x1d742cc8a470ebe 0x2b243a7494189a2 0x25dc5f187570e42 0x136c4c6803f1282)) (q (w 0x2fac3a6875b09ba 0x26324a0ccb70816 0x32de4a08cc11a1e 0x6ec58c8a6909e5) (w 0x1d243a789bb0bba 0x142c57c875d007e 0x14bc29b8b4d097e 0x1d7c599856d091e)))) (q (q (q (w 0x2fac4c6874d1222 0x9542d14b339282 0x32dc599857b0b92 0x3ec22749419282) (w 0x2fbc00283509667 0xfc5104b4d878e 0x124459d80249443 0x6bc1ac84e69677)) (q (w 0x6ec2794beb8b3e 0x32de22c875697df 0x1c843498b33090e 0xb8417786df0e9a) (w 0xa7c2e989630b2a 0xd641aa88ae8dbf 0x8d400488ac92c7 0x26340c5c18b030e))) (q (q (w 0x15442ac85710dda 0x2f0c3b04cc18922 0x1d6c62383351a1f 0x263268fc33f0922) (w 0x348e24885711662 0x1ec345849118ed 0x124468f8d230aa6 0xd9c60a4d1f8696)) (q (w 0x78c0e28c010d16 0xcfc1a5875b1a3e 0xcd41db868a982b 0x3054284895506ea) (w 0xcfc1a584910eb6 0x347e26c84be982b 0x300428e8cc1131a 0x15c419a895506ce))))) (q (q (q (q (w 0x1d6c60a85510ade 0x147619f834b0922 0x305a60ac4911a1d 0x1d9c2e98459081e) (w 0x33062898760982f 0x1a2c1ba8c01182e 0xecc1db87571256 0x12fa1dbc7550732)) (q (w 0x1bb44c684d50316 0x30042848bab03c6 0x247c2c8418b8922 0x317c39084c90ef2) (w 0x1dac0b581e10252 0x1d342e98217039a 0x263426a85328ddb 0x13f43768b0115f2))) (q (q (w 0x257c608898c8a67 0x14ce1ba840f0a66 0x7bc0f681290e41 0x1d9c285852b01ee) (w 0x7042738c5e8ddb 0x106436f476b82d6 0x6bc06886fd0e9e 0x26340e68187097e)) (q (w 0x14cc37689990ed6 0x28fc11880770e9a 0xd741ba868b1206 0x24ac3b385d30316) (w 0x15dc1f085730eae 0xedc2a888d30ab6 0xcd455e8c47165a 0x1d5428e8765182a)))) (q (q (q (w 0x1d6c1a3834b067e 0x1a2a0c5c3370922 0x1d4a0d7c3bf06ee 0x8a4012418b8316) (w 0x134c19a43b78aa6 0xca45d5451d8a2a 0x14ce2ba851d09ce 0x8a42a98b2d0ae2)) (q (w 0x7146008d1b131a 0x1d6c001803d0392 0x22bc24884c70352 0x64434541c58316) (w 0x15442a981cd00f6 0x73236fc571196a 0x1ec115868b0322 0x14ca376c5510aa6))) (q (q (w 0x263436f86ed0aee 0x6a43ad81e309fa 0x62c4578491098e 0xc140e644fd838a) (w 0x26f4370418f831e 0x1d243a7828f0b26 0x6c40bc88af0992 0x1d943b385d30ab6)) (q (w 0x1bb42ba818f0e96 0x131c0e281710dbe 0x10ea0c7c4910316 0x103c2c8453388b2) (w 0x24ac29986811152 0x6bc1de87570eaa 0x174c0c781910d16 0x15d45af87670732)))))))) (q (q (q (q (q (q (q (w 0x1bb43b2855b0aee 0x131c3ad81710dbe 0x62c45784c90922 0x13f4600835d038a) (w 0x6be22a85ca831f 0x26340ee85350ec1 0x131c0d484fd031e 0x63e0c588af0922)) (q (w 0x12440c78cc10a05 0xa5404a8642838b 0x7c06886fd081e 0x1d543a584c71a36) (w 0xc401d812889fb 0x1c8427e81910d16 0xecc3ab892b01ee 0x9442a8874d075e))) (q (q (w 0x8a4115824f049a 0x311c59685770ba6 0x14743b2898d157a 0x1d9c3b084d112be) (w 0x131c0d4875b038a 0x14241ae818b115e 0x12440c785030a16 0x26341168b2c8063)) (q (w 0x6a43ad895f0a3a 0x140c0c588af098e 0x3de0188491031e 0x716195856f1169) (w 0x7145af84d70669 0x8b42a8898d0a36 0x131c0d4875b00f6 0x2554281818b115e)))) (q (q (q (w 0x3dc0188491031e 0x263428d85848063 0x5c42ba852a838b 0x2cb419a84d7038a) (w 0x255407b80310aa6 0x131c0d4818f0a06 0x1d6c248818b115e 0x103c2d487648063)) (q (w 0x176444440f78816 0x1774689418b8baa 0x122c46586f4831f 0x94606e8d00838b) (w 0x13f620784110e39 0x8ea299c4190e1d 0x190e129854d00f6 0x14ce27e85331085))) (q (q (w 0x1a0638684111041 0x9f2362c6c50b6d 0x1d5236fc3ff06ae 0x9ec52046ed816a) (w 0xebc201855100e6 0x1d8a13dcb2d1876 0x137429b471d8062 0xc14186874c8e93)) (q (w 0x232e26887d48ef3 0x2b0248fc03f139d 0xfc5df49cf867e 0x4ac01780449483) (w 0xcbc216402f824a 0xfe45be4af98652 0x255e03c895696fb 0x2d6250dc5d71435))))) (q (q (q (q (w 0x343c64b598902 0x2eae2e98c6c8f1b 0x2f3a046c47f0119 0x108461e4bbf8902) (w 0xcb61968c82979f 0x30925e0c5d31781 0x11f46484c118906 0x1476252851c982b)) (q (w 0x2d7a60bc5dd062d 0xccc5534b5f9386 0x159e24f8566954f 0x2b621b1c32106c5) (w 0xca457e4ad98ba6 0x2f7e2eb8bde95fb 0x282210cc1530431 0x120c5ba4a098936))) (q (q (w 0x22ae2ed88aa96eb 0xe8a57ac5db15e9 0xc02d43a388f2 0x11ec5d7405980b2) (w 0x68623f81a080b7 0x2b2223fc42117d9 0x175c4874ac988f2 0x2ebe2eb8c38921f)) (q (w 0x32fa55dc4691575 0x17744944bed8bba 0x309616f88969253 0x154a364c7e90d91) (w 0x2f5a61ccb2d0b0a 0xa6c2f24bd78032 0x320e22a844e98db 0x2d0e45784911685)))) (q (q (q (w 0xe4a648c48b0965 0x12942984cbf86e2 0xd4420345318946 0x12fc61084e69983) (w 0x183431c82a089cf 0x140401e81cc8c73 0x7740e64d018a06 0x343e4cc8c01007a)) (q (w 0x168a689c04f0ce5 0x12c345425b84b6 0x25542954d2380a2 0xc042e44d278a06) (w 0x2c00686d69a53 0x131a695c867000e 0xe244fb434f869e 0xdc45974d2d8a5e))) (q (q (w 0x34c629085349a5f 0x432699c3d90805 0x1bb437e410d80e2 0x34d628985348ddb) (w 0x335269bc3a10a81 0x58269cc5210afe 0x1284003800b001a 0x34f6006815a9a77)) (q (w 0x19222c1c3d90b05 0x15743ec46498c22 0x7fe0ff83929a7f 0x2caa6a0c3b90aa1) (w 0x3ec2284d438772 0x351e1bb892c9a8b 0x17226a4c57f0b8d 0x2a624abc49712ae)))))) (q (q (q (q (q (w 0x2a66201840906aa 0x2eaa641c3991905 0x16e2378c5d30de2 0x9b2544c43d1512) (w 0x1b142a14bab8442 0xe401e8a908d8b 0x353615885a49a97 0x353e006800702b9)) (q (w 0x3400580070ef9 0x6043e3477d904e 0x188c47f4d519052 0x35564a488fe9aa7) (w 0x27246abc0d90e69 0x23f447f4d59826a 0x1ac40fc48fd8376 0x1fac245818109e2))) (q (q (w 0x356e47e87f10f82 0x122c5f786b30a85 0x134462f46b38442 0x128c252852e9abb) (w 0x6ec06c873a9abf 0x180c49a82bd057e 0x15b42d14d619ab2 0x299e0dd8a669ac7)) (q (w 0x171a6abc0e71aad 0x2443874d658b36 0x6ec3e94d678142 0x39c3904d698f82) (w 0x24c3f14d6b81ba 0x1f226b6c7070e9a 0x359e6b387050126 0x35be0c080910e29)))) (q (q (q (w 0x23be0fb88ef1391 0x2c00680070d29 0x342834d7190b2 0x142c1ae84f48a0f) (w 0x354e6a985d09ae7 0x6044dec9bd0ba1 0x1f640c088729aeb 0x35e64e4875e9aef)) (q (w 0x2a8a477c1bb11dd 0xd644454aa38772 0xdcc36f4d7b86ae 0x155425c807302be) (w 0xf7c55e8d431116 0x2a446bd833519fa 0xee42278aa51546 0x35fe050826e9afb))) (q (q (w 0x100a6c0c0d91991 0x8ac6054d83947e 0x28e60e18a389b0b 0x9c26c3c28d062d) (w 0x9240b1421f843e 0x5726c4c49f033e 0x3026c5c0ad0166 0x2400182ad054e)) (q (w 0x2ad42bd89a28183 0x4841c381249b1b 0x2efe33f8bbe870f 0x363e16a851518fd) (w 0x1722351c3a10d45 0x211441a873308da 0x129c25185a09b23 0x1f4c0c0886c9b27))))) (q (q (q (q (w 0x22026cac1f911fe 0x2411a4d978bb6 0x366e1478b7a9b33 0x367615682af0ef9) (w 0x2722377c6ef087d 0x1a163428d9f91ca 0x305a6d0c45f0cc1 0xba45bb4da3853e)) (q (w 0x36963268a1a96ef 0x14226d3c45f0cc5 0x6445a34da986ee 0x7dc0d985ea968f) (w 0xa4c14485ea9b57 0x36be0c084b29b5b 0x15026d8ccc70ba1 0x1ad42794db38732))) (q (q (w 0x36de1b88c6a9b6b 0x26926dcc1a518bd 0x38c2ef49a586e6 0x36f626885a29b77) (w 0x279e17085d713cd 0x124468fc1871a3d 0x143e307850e9b7f 0x2962307c7b10ba1)) (q (w 0x195c36e47b188fa 0x370e1b385049b83 0xfc5d74dc58a2a 0x14541b585049b8f) (w 0x372e6e387fa9b93 0xe4a6e6c50b05a9 0x372c3f14dcf840a 0x284430089c89b97)))) (q (q (q (w 0x2722508c2e10bae 0x39c15f864512fe 0x24ac07388b68c8b 0x2a4a6e8c755106a) (w 0x2cb41e14dd397f2 0x367c2e84dd58ab2 0x25f44ce8a889b3f 0x27ee06c89fa9513)) (q (w 0x177a6ebc0f51509 0x118418e4dd9813a 0x1e026edc2e501b2 0x1fea6eec2fd05fe) (w 0x83c41f4ddf8632 0x378e4228de19bba 0x97c1568d9b1085 0x83c3c085750106))) (q (q (w 0x1f246f1883f041a 0x1fec2ee8dcb108a 0x97e2ad8a068107 0x1724236892b0105) (w 0x83410787810aea 0x378441f8dcb108a 0x366a041cdcb108a 0x36408a4a078bb6)) (q (w 0x14d208ac64f0bfa 0x271c42145fd8b86 0x4ba6cdc55b0ada 0xc4e189864d0c02) (w 0x15b442185331185 0x20f26f0c03f0ab6 0x12241ae84f909e2 0x114441a4de38a16))))))) (q (q (q (q (q (q (w 0x4d46f2c0d701ce 0x193430086af1bc6 0xb6401f85dd062e 0x1ec26f3c5530b8a) (w 0x379c2b688430bb6 0x379e16c87550ff6 0x31fc6f4c5190925 0x358c2d28b3909b2)) (q (w 0xa0c4ba856d132e 0x379e6ee88391bce 0x177403a89f11409 0x155407383990786) (w 0x170408e811f106a 0x379c22a846d08de 0x281a08ec7550ff6 0x15b4421811f807e))) (q (q (w 0x27c63fd87c90b92 0x379e2aa839915b5 0x379c2de8535107d 0x20d449580e70bba) (w 0x4744f8845508da 0x1d543fd87e30106 0x4ba041cdcb108a 0x378c2e2411d81ae)) (q (w 0x4cc6f28d9b0aa6 0x194430086af1152 0x1722097c03f0c9a 0x4bc6c382d91bc2) (w 0x1c3c1468d670bba 0x372c3aa88450f92 0x245c299412f8fc6 0x1a3421e84870732)))) (q (q (q (w 0x17743018601133a 0x20d449580e7113e 0x359c097845508da 0x1d543fd87e30106) (w 0x225a041cdcb108a 0xb7c097c03f0bba 0x1f8c39987fb0a67 0x27c622d87bc9257)) (q (w 0xc4a495c0831255 0x15aa6cdc0d905be 0xe0463f43cf879e 0xa0c4ba8de50b4a) (w 0x1fec41c8a59116e 0x17743e488410442 0x310a6f0c7fb0b8a 0x2c6445b86c701ae))) (q (q (w 0x37842ad85dd1ba2 0x210411087550ff6 0x211401f87e30f92 0x2aa441a4c439b96) (w 0x25fc2a283991b3e 0x88458c88ed0d8e 0x17242ad85dd1082 0x1f8c01f8c4305b2)) (q (w 0x1fec6e588450f92 0x1d52554c92b0eaa 0x1f24420822113f6 0x17224fdc7fb05be) (w 0x29626e8c24f04a6 0x37a26f0c7fb12ea 0x358c63f855109b2 0x8d41578ac700f6))))) (q (q (q (q (w 0x2ce42e482fd1bba 0xfc6218de10ada 0x372c55488451072 0xc5c4fe8b809887) (w 0x27f606c87fb12ea 0x2ce42e481ed1559 0x1ccc4fd89fd0ada 0x85c3aa88451886)) (q (w 0x17743f18dcb1552 0x296c2e649fb8ff6 0x1b40b882530252 0x8f411b800900ee) (w 0x4a40f78a5a847b 0x292c004807700da 0x17242e5854b0c86 0x1ccc11ec23d03df))) (q (q (w 0x2aa44fd82d905be 0x1fec6e588450fc6 0x884495884093f7 0x24ae3e487e3042e) (w 0x359c4df828d15c9 0x26fe38787c90eaa 0xb6442281ef0105 0x1fec4df82df0e66)) (q (w 0x1f8c6e5892b13f6 0x20d408e844e8107 0x15141cc8755113e 0x25fc36385c90ab6) (w 0x21045d586350c5e 0xa344df82d90106 0x1f8c4fd870f1ace 0x1fec6e588450f92)))) (q (q (q (w 0x20d2041c92b0eaa 0x4763aa846d0c8a 0x377a0f7c4db0a6d 0x47439981150bba) (w 0x45622a87550ff6 0x106a08ec0e71701 0x1a3421e8487073e 0x23ec3018601133a)) (q (w 0x58c337886b1082 0x25d4147828b0852 0x1f243bf88370506 0x1fec2ee80e70192) (w 0x20d42ee811d0636 0xb6c399846d17c6 0x20e408a82dd05be 0xfc22a87550ff6))) (q (q (w 0x177408e831a822b 0x476146846d106a 0xb7c06c87251b01 0x454387811d0e66) (w 0x1f8c4958083007e 0x1fec6e588450f92 0x193457a40838eaa 0x4760758b0a822b)) (q (w 0x20a20dc56d0b91 0x16f42d04083861e 0x156c2058b4a8c8b 0xdc45f988ac8cdf) (w 0x24ae506883c8e4b 0x2112267c4cf0965 0x1fec3f1803f175e 0x27541c28334937f)))))) (q (q (q (q (q (w 0x5ec13549fb8a6a 0x23fc41e49fd8526 0x2aa606f8dba94b7 0x2ab601f81810c3d) (w 0x37625c0caa90bc9 0x6ec0cb4bf3812e 0x253e045894e832f 0x310e2f286130919)) (q (w 0x265c41e8217032d 0xfc30f4d818596 0x1f2430fc1810bba 0x36ee3fd80830f5a) (w 0x343e2898d0f0a69 0x17746e5c03f14b1 0x37763fd89751bb3 0x188c6c084911255))) (q (q (w 0x147c19a492b8ba2 0x24ae495883a9b03 0x31fc41e85191331 0x21ac38781970362) (w 0xa0c1468263057a 0x20e458c8dd9126a 0x177441d892b0f92 0x20c3d689bf007e)) (q (w 0xf3c2a3470f8fc6 0x1b5424683cf8a86 0x24ae2f285eb0c26 0x37861458ddf850a) (w 0x195c15e81b3062a 0x2c642e889350d8e 0x1c3c4208221032e 0x1f243f1877f106e)))) (q (q (q (w 0x26fc2d680830f5a 0xc562c385dd007e 0x3772387c4910595 0xc563fd8dbb062a) (w 0x241648282b503f5 0x6042e886230c6e 0x97c25f4dbb8bba 0x296c12fc4910aa6)) (q (w 0x2f8c11e4a5b842e 0x20e4248825f1842 0xb7c39982d90bba 0x210c3fd87e3062a) (w 0x336a11ec9bf12ea 0x6ec27b8b0b0056 0x296c32c823d107a 0x58c2f2861302ee))) (q (q (w 0x24140bc817f02f6 0x29a431186371152 0x14ec58c85d10de6 0x20ec16d82dd0bba) (w 0xc5442189751b76 0x20c3d6803f0ff6 0x20dc3bf87e30f92 0x6e408e41779022)) (q (w 0x157c03183a90bce 0x2c6436385430a8e 0x144427a411d8cca 0x2c2c02f85e70056) (w 0x1afc08e848d0376 0x58c2f285eb0c26 0x18dc4ee89fd02fe 0x2c642e8865914d2))))) (q (q (q (q (w 0x36ec0bb88410442 0x1f243bf88371022 0x26fc2d680830f5a 0xb6c16e85dd007e) (w 0x210c3fd87e3062a 0x1adc5f7411d92ea 0x1224248840b107a 0x11b426b87950b42)) (q (w 0x142c22a846f17c6 0x20e42b68a7d0836 0x5de41d85dd007e 0xb741358a0d1bc1) (w 0x11b4539423d8442 0x3ac015883509ea 0x1945908d9084bf 0x2c2c12f85e701d2))) (q (q (w 0x1b541e7848d0376 0x58c2f285eb0c26 0x18dc11e817f02f6 0x174453486c70c46) (w 0x5dc42082211632 0x1dfc41b88110c3e 0xb642ee803f0b5a 0xb7c39982db05ba)) (q (w 0x1fec18a811d0b0e 0x20c3d687c90fc6 0x11242844083937e 0x8f611a8552823b) (w 0x7d212fc9770b91 0x1ec11a43158366 0x157e2b985c88893 0x1d52309c1bb11cd)))) (q (q (q (w 0xf6c4fd461f9ace 0x1e5624784be8d6f 0x2a223e4cca90965 0x1ec2421c45901ce) (w 0x25a442147b18bba 0xaa43c0484381ce 0x15bc68c42a9854e 0x7740f48504920b)) (q (w 0x186630c831892d3 0x14d429b852318dd 0x20c18587ac92eb 0x96412a85c693f7) (w 0x29ce245854694b7 0x2f8a055c0ab1239 0x21ac6b1841b06b2 0x1e040f28d38923b))) (q (q (w 0xfc1418b7a9513 0x14d2637c5dd1643 0x7c40b681710422 0x32a64fd89bf0a26) (w 0x1e0466dc1ad1221 0x5e41404d19937e 0x2744311808b03f2 0x152c18687550ba2)) (q (w 0x7740f28a3b19aa 0x1fec2ee803f1a32 0x34d404189fb137e 0x32a44df87fb18de) (w 0x7340ef8d389a33 0x125451d8501007a 0x27ec0f88ca91a32 0x302a68cc9bf0a26))))))))) (q (q (q (q (q (q (q (q (w 0x13544884d918452 0x34d40f88d0f1512 0x26fc4fd8d191952 0x17746a94a89907e) (w 0x2f942884ca98fc6 0x20f401f8ca897cb 0x2a264fd87fb1512 0x21ac15481e51a69)) (q (w 0xb6422a898b0816 0x144c0418a7d1672 0x7340ee8d309953 0x125451d8501007a) (w 0x32a60f885131952 0x15b448e8cd50551 0x5f45f242a99072 0x29a44a48bef03ea))) (q (q (w 0x21042458b190dea 0xb7c16d87330552 0x20dc44b82d905ba 0x6ec2d680830efe) (w 0x20ec654883d0fc6 0x20e662b82a98bba 0x20ee41e86190fc5 0x1e0441ec52105a9)) (q (w 0x1ccc0bb848f167a 0x20e441d82d905be 0xaa425484d1191e 0x20c2ee803f0fc6) (w 0x1fec4df8a89107e 0x29a427b417793f6 0x133a154c48b1632 0x233a399c5eb0d5a)))) (q (q (q (w 0x36923c0c2e10bae 0x8c465d48398c02 0x6ec31f88fe9077 0x203437587fc8c7f) (w 0x233e14787289083 0x214a4dfc97f1821 0x1d3a4fdc88908b2 0x23946084a899822)) (q (w 0x32ee01583629953 0x1f52687c2d9112d 0xfd268ccc0709ba 0x198a6a9c31f0646) (w 0xa2c18d4da5881a 0x377620580d09b77 0x25ce05089730dc5 0x16e2179c64905e5))) (q (q (w 0xbbc398464988b2 0x15342a780249bc3 0xcd427085a89bc7 0x7b40f28bac9bcb) (w 0x37a64e8874e9bcf 0x338a654cca90d2d 0x11844194deb91ca 0x232c3e84ded8e62)) (q (w 0x37be60887da9197 0x2202566c0db1599 0x13126f8c487081e 0xd642164df389b2) (w 0x37d62d285a307b6 0x2c7e50e8b1f0e09 0x287650e8a870e11 0xf946b380950df9))))) (q (q (q (q (w 0x257e0e1895e950f 0x16926a7c00b1a9d 0x37e62bd8df7855a 0x2b2a6e1c5191b85) (w 0x10f2565cb1d08b6 0x14021f4cb6907d2 0xcdc0d04b1d99ee 0x23b41f4813899ef)) (q (w 0x116c56643e9918a 0x19dc21a83f0959b 0x37ee47688c50272 0x141a6fec96f1821) (w 0x1374297450790c6 0x38061bb85049bff 0x17aa65bccb70ecd 0x17743fd42e785ce))) (q (q (w 0x381614e8b769c07 0x1cc21f4c0e707d1 0x3052703c82301ba 0xae46d84e0992fe) (w 0x16426d8ce09026a 0x7da24dc49f0936 0xb7c44c4e098572 0x1d2c1478a589133)) (q (w 0x13442d44e0b8eca 0x20d405087ca9c1b 0x383e2f58da4906b 0x2ece2da8bb30b71) (w 0x1882708c4591279 0x2ddc6d3462197ce 0xc002810e97cf 0x243e48788829c27)))) (q (q (q (w 0x21ea70ac0e70f81 0x17746d84a1f943e 0x385e26a85369b63 0x22da053c5f9014d) (w 0x122425b45f98442 0xab42b885a49c33 0x233e46787409c37 0x38763e3828f1061)) (q (w 0x34ae603828f1a55 0x387e17f82fd0d91 0x2c003800d0d51 0x36ae6d586629c43) (w 0x388e11083a10a8d 0x1d7a612c5dd1849 0x116442649019202 0x7946984e2590fa))) (q (q (w 0x38a607585e69c4f 0x38a2715c51f05a9 0x146458e4e2981d2 0x2a9c6f24e2d866a) (w 0x38be17c878c9bcb 0x1d3a152c9830549 0x6ec5a749839392 0x33de2058cf6969f)) (q (w 0xaac2688d8f0b51 0x3941af84409b1f 0x38c60ee8d4e86bf 0x6046484e33835a) (w 0x1fb447d875e9c6b 0x38e6608874c9c6f 0x21da71dc8ff1055 0x1d9a71ec7ef0376)))))) (q (q (q (q (q (w 0x213271fc7f51392 0x122c5f74e379c6e 0x1c1c4e486fc9c83 0x24c6fd4e438e22) (w 0x1c3c24dfb8822 0x3882722c00d0016 0x21247224e2190be 0x391e20c87f29c8b)) (q (w 0x3002724c2a70e4d 0x2222725cb8903c6 0x1c1a726c71f0832 0x23ec3fa4e479c8e) (w 0x393e44d848691f7 0x265a728c3711159 0x13842164e538f1a 0x13866b1886b1876))) (q (q (w 0x227a72ac5131a01 0x2d7a4b7c08d12de 0x23840b34e579876 0x38fe71f88549cb3) (w 0x396e3fa80e710a9 0x39767238af70df5 0x101a72fc34715fd 0xcbc2174e618f7e)) (q (w 0x2e405f81609cc7 0xd1c4f28e609ccb 0x1fd40dd887c9cc3 0x30f44d288d89ccf) (w 0x27943df88db0c7a 0x1efe27384a9068e 0x7ee0fd80290269 0x7ea46dc4a91cc1)))) (q (q (q (w 0x23b42e8897f0c46 0x269672f8a6083f7 0x14224f2c347080d 0x1c69e4e5f8396) (w 0xcac5e94d3d8016 0x2df42a84e619526 0x10ba5bec56d10d6 0x39a6201840906aa)) (q (w 0x1602535ca6b0fc9 0x2dc22c0c6db1a66 0xd1c46c85350702 0x841fd8ab68db7) (w 0x2ade011819887f7 0x183a699c6f90269 0x250a735c2e50376 0x57428449438916))) (q (q (w 0xdac5d48c349cdb 0x37b44624e6f865e 0x1c64208883e9ce3 0x1c1c20887e29ce7) (w 0x348e0298d229ceb 0x36226bec4a31af9 0x9845434d8982a6 0x387e17d8e1e950f)) (q (w 0x2bda4f8c47913e1 0x12041af447d88fa 0x12060b88d3886bf 0x2cd257bc49d1761) (w 0x12742874b358906 0x120e2418b0e8a1f 0x2f92565c4791595 0x5cc4ba4b0f893a))))) (q (q (q (q (w 0x2b3623c8acc92eb 0x19d223dc47b1be1 0x1754462467588f2 0x2d9e65f8b669763) (w 0x192223cc4791085 0x176c51b46498baa 0x14c629886b69087 0x11e235bcc131cdd)) (q (w 0x68440844798baa 0x285a51bc31f1036 0x353a50bcbd7003a 0xf642e241e383c6) (w 0x34e62858e4097cb 0x2e626f8c1dd03a1 0x13da5ccc99d0d8e 0x8c45da4e6f8a7e))) (q (q (w 0x39de2ac844f0896 0x212a73cc8ff10f9 0x1f8a73dc73901ba 0x431347e3881e) (w 0x1fd458d872a8003 0x211620788448c4f 0x141273ec4ad1379 0x2e1c3de41ff83fe)) (q (w 0x1ef6463892f057e 0x298446d81a90f7d 0xee422547bf99d6 0x2b561728ad491b7) (w 0x2f3260ccc190669 0x338c3954bcd8816 0x2af45af4e7f8fca 0xe2a73bc3b91cee)))) (q (q (q (w 0x6c415e40418082 0x3a0e09a87609d03 0x3a16440840f107d 0x1d32743c7e30fe5) (w 0x23fc4364e7f9cfe 0x3a2e0ae8d269d13 0x2e42aa83dd1cd1 0x3a361de8d050462)) (q (w 0x1c02747c0b9131d 0x1fba748c93f053e 0x2ddc44b4e93975e 0x3a5614e88c51b4e) (w 0x192274bc2830501 0x1fc244ec459113a 0x16342ae831705c2 0x3a6e07c8ac29d33))) (q (q (w 0xc144038e931105 0xcf44a283349d27 0x2ae05a80aa9d3b 0x1fac3ae860b1095) (w 0xe6422a8b0c9d3f 0x263a586c45308a2 0x10640bb8709016a 0x5da4c7c40b081e)) (q (w 0x3a86205840f0806 0x3a8e03880ab0e01 0x5da752cc250e79 0x27244274ea787e2) (w 0x3aa6476897f0fde 0x34ca755c3731059 0x3aa4755845108da 0x23b44bf830d0ec2))))))) (q (q (q (q (q (q (w 0x3a92699c3051d26 0x1fbc4038e8301de 0x34cc476897f01ae 0x27243b04d33860a) (w 0x25fc3f7884f061a 0x38f41544e9391da 0xcdc4168ac110ee 0xefc0bb887f07de)) (q (w 0x113c1ae83990776 0x19dc462845508a2 0xeec7504ea591da 0x103c44d8e850156) (w 0x2ae3548e931d4a 0x226e07f80ed11d5 0x23b4462897f1d06 0x1c403c8ea101ae))) (q (q (w 0x20469986a90156 0x1bf2055c86f060a 0x34ce04580b51cba 0x1bf4723889f14bd) (w 0x2baa72ec08b016a 0xee438b871b0916 0x113c1ae83770732 0x391c236813908a2)) (q (w 0x22c05a8d330dfa 0x1b1c53488ed12fe 0x7246d44e839632 0x22c09c86ec9b53) (w 0x3a4e1d785548ddb 0x2822752c46d089d 0x368c5fd88cd05ba 0x2fee45e864d053e)))) (q (q (q (w 0x2aa627c2d9189d 0x1782055c8810616 0x2de43724ea98096 0x2de616e85ea8dcb) (w 0x10f2756c46d0e81 0x23b45b488c5179a 0x3ac609c808b1d5f 0xf1c19583d51981)) (q (w 0x55c0ac85469983 0x26433185e91d67 0x17a61d0808d013e 0x3ad604f80990cb5) (w 0x29ca44ac03d1129 0x2b644064a738742 0x2b6275bcb7b1012 0x2c9c3b34e959d2a))) (q (q (w 0x17a419b883306ba 0x389443a81a10552 0x278c0138e67110e 0x23b433b8a370de6) (w 0x27243b14b2788ae 0x17a62f487529d73 0x3aee0d0833716e2 0x2f1475d8eb90fe1)) (q (w 0x115422b8b27061a 0x1bac4628a370936 0x25fc0138177081e 0x278c45488ed0cee) (w 0x2ac18280810de6 0x76c21b860e964f 0x122c5f784f7161e 0x1e7c43a8299053a))))) (q (q (q (q (w 0x221c75b8e25101a 0x2c6453487f51cce 0x1d3a712c8c50dd6 0x1bf275bc7dd0c16) (w 0x2bd4376870701ce 0x22c05e80b51d6e 0x3aee1f288bd0c9a 0xf1a4c1c9830fb9)) (q (w 0x2fbc201850b17ca 0x1bf43a689bb1162 0x26ee4b580090ebe 0x12c416c858b14b1) (w 0xf6419b8c230b92 0x100c2038399078e 0x1fb4383848b1162 0x25ac379869f0012))) (q (q (w 0x260c57a89bb1392 0x25fc75d8bc5061a 0x29a445e864d11da 0x389446284551632) (w 0x3a7a4ddc0ab0102 0xf1a52cc08b017a 0xb0420182d9174a 0x1c545d2c0e71162)) (q (w 0x2f141868af50eba 0x1fac43681bb14b2 0x204004880310b2 0x1d8c5d2871a97cb) (w 0x2f141868bfb0376 0x218c40d879710f2 0x3aec4dd88090fe2 0x115422b8e2517ca)))) (q (q (q (w 0x193400480ab118a 0x2042e885f3117a 0x2e9605e8e5c9377 0x23b44bf88971305) (w 0xcbc3a385c905b2 0xf5c186832b0666 0x2e9475083c707b2 0x25fc59389bb0832)) (q (w 0xc14055800911da 0x1cfc6508e549377 0xc3463b85e9110e 0x115c22d8a370936) (w 0x19dc45489e308aa 0x23b437986eb118a 0x5dc2078495004e 0x2f966608a64964f))) (q (q (w 0x12540048c771d76 0x2ac18289bb164e 0x1d445fd86fc9377 0x1c1a593c74d0e8a) (w 0x3adc593860b15ea 0x193404580b514b2 0x29664628457117a 0x1bac593c97f1c7d)) (q (w 0xc2c4dd4bfb91da 0x55c58587709377 0x3a243f54cc182aa 0x10d4660839b0672) (w 0xe6e0bb83f307e2 0x1f7c3b88eb50ef1 0x2d3c3b344358936 0x10dc4da4b4f90fa)))))) (q (q (q (q (q (w 0x6ec0cb8b0b05b2 0x2d3c6bc843788aa 0x17cc476897f086a 0x1bac58c8a690ba2) (w 0x231422b86f31152 0x85c4dac30d081e 0x231424d839b1baa 0x103c33b88a90c46)) (q (w 0x5dc47686f30ba2 0x20424980270012 0x125c68785c8969f 0x225c702831a9af3) (w 0x381645e864d0cc6 0xcd221bc217086d 0x33143f04e5d92e2 0x1fa474fc7f51cba))) (q (q (w 0xa0421b8e369d6b 0x1484589800b0356 0x39742ff852f0a6e 0x3ad45fd8d9112d6) (w 0x1bac4628a5908aa 0x23b44bf84930156 0x3aee0408b1914d2 0x1f7c3b88e051d3d)) (q (w 0x3a7e3ee87e90fce 0x2a2c3ac87451c09 0x2b74757832101ce 0x2c9c4764e0588b2) (w 0x1d4c6628e5c964f 0x121475780e70eb6 0x3a7c7028b27090b 0x10545d28ea10732)))) (q (q (q (w 0xc3413d8ebb0832 0x2d3c24988ed12fe 0xc2c05583051376 0x2a4c26f800a9377) (w 0x144c5cb89111942 0x23143fa845514d6 0xc6a26fc7e90dd6 0x193422c8bb30b1a)) (q (w 0x2d3e20a88bd0dce 0x2d3c3fa85131ba5 0x10647438ba5080e 0x23b44bf84df0816) (w 0x1f743f487e70fbe 0x1d3a26fc0ab09d2 0xc841868759169e 0x3abc1cc80e715ba))) (q (q (w 0x23b44bf8ba51d42 0x5dc20c845909d2 0x26ec26f86eb081e 0xc3471f44df860a) (w 0x2d3e1868bfa8fd3 0x25fc18688fb0ecd 0x137e26f830511da 0x11545238af11221)) (q (w 0x23ee37988c51152 0x101c5fc8b4906a1 0x103c20c8177174a 0x23b447d897f0816) (w 0x26ec05584df0a26 0x2fe472e44df860a 0x151c3158c229377 0x18ae37989e30742))))) (q (q (q (q (w 0x5dc383894d1d69 0x1bac22b862b15ea 0x1a343268261090e 0x1f7c3f387dd117a) (w 0x1fac3f6848b00ba 0x391c4a68e9e8c57 0x1fc431584151d0e 0x1d4a315c0ab0ee6)) (q (w 0xe8441585e906be 0x68475c45e99d72 0x3972578cb71066e 0x33163ad86fd129a) (w 0x5dc51b8af10bd1 0xa0c18d89828bd3 0x17fc29b8b130502 0x299403d83b11cba))) (q (q (w 0x17a452c8a6317ca 0xc344b58bc506fa 0x121c24d845508ae 0x1a3432680ab1c4a) (w 0x19dc4bf88bd0db2 0x1bcc4f188ed16d2 0xc1426f862b0102 0x1d7c5058b988bd3)) (q (w 0x116475780e70ec6 0x1a2a4c1cb19164e 0x28de75780e7198a 0x3c34c8d390b89) (w 0x2f1419a83b107b2 0x29a451b845512d6 0x1bc1a24a659632 0xf1c72185210a6e)))) (q (q (q (w 0x101c1958bf90bfe 0x1a545e28a7a868b 0x28dc532845510b2 0xe641868983068a) (w 0x10640bb8ba51d42 0x18ac2f4840b081e 0x137c05588ed12fe 0x10d21a2c3050102)) (q (w 0x5dc3bc83f106be 0x8c42ac8399077a 0xd7e24987730fda 0x375221ac9c90d15) (w 0x2dd221bc00f086e 0x12bc3a9877b03f6 0x2f7418f88ed12fe 0xc9c3318b710d4e))) (q (q (w 0xca42c8831f066e 0xe6472e855b07de 0x8c42ac8b2d0aa6 0xc343f4896b086e) (w 0x25fc24980ab02ee 0x115424d8b1914d2 0x1a34243845706be 0x23b433b8b690dd6)) (q (w 0xd1404088bd0db2 0x2d7a0fdc30509be 0x10d2193c93d077a 0x25ac72e8a8d077a) (w 0xc3413d8a59064e 0x115422b835f03f6 0x137c05584870dd6 0x1b6434683450926)))))))) (q (q (q (q (q (q (w 0x2da433b897f117a 0x1dca0fdc30511da 0xc340bb8d05086a 0x25fc0fd840b081e) (w 0xd1418284df11da 0xa6414e8daa83f7 0x20343cf881f16f6 0x188c22b88690fea)) (q (w 0x103c2e888c50dd6 0x28ec0ef848084f7 0xb8444e43279caa 0x39c3b343458aba) (w 0xd7456e84410fea 0x3a841cc830d115a 0x23b44bf8b69174a 0x1254193827b02ee))) (q (q (w 0xc9c5a784190102 0x7ec18284df092a 0x103c5a7435f8156 0x30e221ac40f11f6) (w 0x5740b4815f1476 0x10d40bb443782c2 0x10d60fd83050156 0x108c2f4c5151525)) (q (w 0x341474689c31162 0xd7c21b8435077a 0x7ee26f80ab03f6 0xca419883811525) (w 0x24f21afcb71071e 0x24fc3b98699068a 0x7ee18581fa868b 0x14bc1f5838f1045)))) (q (q (q (w 0xaa4279835d0a16 0x213453481bb0916 0x3a5442a88fb1632 0x212c3c188471026) (w 0x10d620788510fca 0x10d426fc30b0101 0x7ec05587fd02ee 0x1154730462b860a)) (q (w 0x13cc2858849118a 0x122c58c8a690376 0x2ebc42a8327109a 0x12543fe87e50102) (w 0x1de6428884b0156 0x10544c2866906c1 0x13dc3c280270ef2 0x6ec2458b1914d2))) (q (q (w 0x2ebc42a8327109a 0x204c423884b10a2 0x20405584950ffa 0x16042e243618fca) (w 0x2e446284550d86 0x101c4a689ba8cd3 0x2e4334840b14be 0x122c279850b06c2)) (q (w 0x2154193884d0376 0x20458c8a69175e 0x212c42487fd0156 0xc2c42884950fca) (w 0xc140fd862b06c3 0x164473e8bee8c57 0x17242e5855b0a16 0x22f436c840f05b2))))) (q (q (q (q (w 0x19a60dd8b1914d2 0x215447d884d112e 0x1f944628455175e 0x1ff40bb84df081e) (w 0x193462547799096 0x36c444b47e9917a 0x2043fe830d0eae 0x7ec18588598fca)) (q (w 0x77c72a41fb860a 0x3a5434c489d9476 0x54634481510c96 0x2012344c55d1835) (w 0x11544f18a691286 0x23143798b1911f6 0x3a4247dc8031012 0x3241bb81770776))) (q (q (w 0x12ac150880507de 0x2854611821d0916 0x114433183990c76 0x115422f84cb089e) (w 0x1fdc56c88c50b22 0x22f436c855d0ffe 0x278c47686770fba 0x142c51542a18de6)) (q (w 0x20141bb850108a2 0x3a841cc8c230916 0x5dc384893f016a 0xa842078419131e) (w 0x20342ae849504c2 0x200c40488bd0dce 0xcac19984e48543 0x16cc3b344ab878a)))) (q (q (q (w 0xa7c6d188c313a2 0x139645e864d118a 0x13943838baf0e3d 0x22ca272c08b016a) (w 0xc3427289f70946 0x241b684ab075a 0xc1405581fb0542 0x28540ab8e948957)) (q (w 0x399c154887c82af 0x286c43a44e582ae 0x2ebc44345b38fd6 0xc7c2d984e50fe2) (w 0x19dc326817707de 0x126c37989e311da 0x24f2272c8bd0db2 0x13941dd815182a2))) (q (q (w 0x11441cc835d0956 0x2044628455089e 0x12ae0fd83050542 0x20cc18f8157105d) (w 0x11441cc837107de 0x278c22a849b089e 0x1bcc46286d90cee 0x55e0bb88bd11da)) (q (w 0x11441dd837702a1 0x12ac0ab8a2d089e 0x5460fd83050542 0x1fac3f886410fd9) (w 0x55e74c85b905c2 0x308c203858919d1 0x21f438f848b016a 0x11540ab8875110e)))))) (q (q (q (q (q (w 0x102c22984510732 0x1a7c45e86e70c9a 0x1fb20abc6f313c6 0x12ae2a0848b175e) (w 0x16ca272cbaf0fe1 0x193474c84e50956 0x12ae37989e3117a 0x221c7338a7110f9)) (q (w 0xb84723458990ea 0x3a8422a80b50de2 0x13942558399089e 0x29a40ab835d0b12) (w 0x103c0bb84191632 0x2d41bb870082af 0x3a3c20c8ea108a6 0x1396205840f02ee))) (q (q (w 0x1b9c3268e990b69 0x142c22a83931066 0x22b428084511462 0x2ebc49e4589917a) (w 0xddc2c445b38ee6 0x5dc74781570b66 0x12540a8840b081e 0x7ec18282a10102)) (q (w 0x250c38b41518616 0x3a9a0abc7150e36 0x662150c08b016a 0x374411d45899396) (w 0x1624140807b0c77 0xa0c14f81570542 0x115422787e90732 0x19dc0fd88fb118a)))) (q (q (q (w 0x29a437989e311da 0x54424a83271632 0x2fe2150c3050156 0xeb474e83510a16) (w 0x122c750840717de 0x2024402893f1d06 0x29a440088030fba 0x2ac24a83271632)) (q (w 0xc342058e8f0102 0xa8420c840f02ee 0xd460fd830502a2 0x113c750846d1a65) (w 0x190620781770832 0x1724068825d0b01 0xc6418d82d90506 0xa020abc157016a))) (q (q (w 0x26cc141858d1746 0x34cc2c483190636 0x19041cc815708da 0x10640bb830d06a2) (w 0x29a4150840b081e 0x2c64326897f13c6 0xc9c45e88ed0de6 0x54418284950156)) (q (w 0x1f820a8c30b03f6 0x55e41987f9175e 0xdcc150c5b3127d 0x11441df830502ae) (w 0x55e0fd8151089e 0x34cc249846716bd 0xee420184e5017a 0x103c20c897f02ee))))) (q (q (q (q (w 0xc1446288ed0816 0x55c22a81fb02a2 0x16246bc828082af 0xdcc3fc87e90506) (w 0x5dc1f8808b08a2 0xc141dc88ed0cee 0x1fa21a8c44f0732 0x24fc0ad815f1d2e)) (q (w 0x19dc1f8808b06a2 0xee40bb88ed081e 0xc142278399077e 0x2ac0fd815102ae) (w 0x100c05e864086a3 0x102c20781770772 0x115447688c512fe 0x5440ab830506a2))) (q (q (w 0x2fe41c740bd83f6 0x2f618580bc82a3 0x55e3c286eb1279 0x10647508ba502ed) (w 0x3a5442a4351881e 0x126c3fe881310a2 0x139645e86d91c4a 0xcac199832f0e8d)) (q (w 0x13941a88079078e 0x20466088ed12fe 0x2f406b80ab060a 0xd161a2878489cb) (w 0x1bc2272c30b09c9 0x24f449f82ef08c2 0x41c08486c10d32 0x1184396458181f6)))) (q (q (q (w 0x2c6c39d45b3901a 0x26c430781bb1cce 0x190631388c50b66 0x1a6607c88e11ce1) (w 0x23142d989b1112d 0x1a6415080f50c4e 0x39ac39646278b02 0x1b063ee880d100a)) (q (w 0x1fd473389b10c1d 0xe6426f86c10956 0x106406b86ed1d42 0x12ae08180f9081e) (w 0xa0417082830f61 0x1dcc49e893f0d16 0xc34751815f02b6 0x10640bb8e8f0956))) (q (q (w 0x1604313840b081e 0x18cc255c0bd09ca 0x1ff2272c0bd092a 0x137c0bb827b086a) (w 0x38fa13dc3050156 0x1bac4bf8a2501da 0x13941a288ed118a 0x9ec1b080bd060a)) (w 0xc34087427b860a 0x10647518ea100f2 0x2f4272827b081e 0x27b860a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(18,9187577560622870315190),(23,66498447197157976790245524),(24,1094503917570736158),(31,95),(32,8707854107422429126795),(44,113261375897743),(45,1540278906819895321),(52,65289816507438526505386137),(53,8117414157133615882380),(64,11677712430),(65,117660227911766),(70,12618090910408166268950),(71,113813010768011),(83,118477903405421912725274630),(85,74962256289190918019350622),(94,614087779472378416523692154974),(96,9187311814154826997899),(106,1080949680864993339),(112,122407096840658888262115334),(121,707150362641645626),(123,8560117999400060117022),(134,8043492070650799120522),(138,226507516026905),(142,8670987648569959596187),(143,8120705079),(151,532540),(152,28413003779752411055472662),(156,576512431430516758),(157,1121528813870399654),(159,1040450824827379878),(160,1053963823470960778),(168,1085497266461556937),(171,9298140878141991731288),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,95117554827398),(180,99515601338502),(187,14362820694),(197,16913465473),(199,51681409032217),(202,819750800968704134),(203,38689574254271261716135983),(204,1035923583082487942),(205,8634058074443668545626),(208,12618090910408166268998),(215,139104060145757),(226,38689869460746878073749542),(227,1058470170803527855),(230,837765199746654346),(231,8486470663288824971407),(232,1053937981860438154),(233,1053944578930204810),(241,1067478468093370536),(245,69823804979453883109982342),(247,136905372541104),(253,614087780763781106072554512478),(255,8707921662516351344815),(265,16107577518),(266,463924642386927654),(268,2089335797133173826439968242941962),(271,11437247068317056942099),(275,11289668611578937106450),(279,1026942225236975816),(282,837769598330101906),(283,1089973376620331187),(284,1089971177462849682),(285,1089973376486105234),(286,73753441132027985081565330),(296,38689094629935189449990173),(301,1121523863249158325),(303,9335151504965135564988),(315,7504798598752878621158330841317442),(317,41875712504039055903091604090914807902),(318,8486475169637500305608),(319,8892371093253520957623),(336,9297996762953915875422),(337,2434136757675242939008448914014232),(338,2434136759790973803798492227059736),(340,38689869460746878073782314),(353,37783396492985339442855992),(357,9335174031210683580598),(362,136905372827879),(371,1012665177679282903948303024157),(377,2515266397298923014271456770277404),(393,2398346976348290105366),(394,1360119526213394470),(398,3394471157979148427290),(403,626472622208528154501192302766),(406,9298280542513911234761),(413,179227241013254),(423,8523413693231168536710),(424,708176663915779898577106444377),(429,1085494518286573769),(431,74962293200719308108980422),(433,477436541720420362),(451,7564011834922329391252),(456,968389382498762887),(461,2096679904510732934741942491716733878965893135518329389066),(465,2596433186307452462687031917035554),(467,8966090515553747280019),(468,12470404365078758055954),(469,8634116677871190270156),(475,9187577560622870315189),(487,921139219441970303187357696050),(488,63140926257734053179022700758793134146),(499,9335137998015148269772),(500,38689094629935190322405407),(501,1049465171377447046),(509,119310837670039),(525,1139547611231649980),(531,1089990971155439762),(539,74962367019223544285446278),(548,950361788171845811),(572,1032536902406527517464153514015),(573,12987624852549098242135),(574,1288061931101593622),(575,9187568539678377894089),(576,9335169527061702738093),(577,3247018808627060531226),(578,1551071085004659165968545702303518812113665142440438997051),(582,194620672491619),(583,16242262243),(585,15705358563),(586,16242229475),(587,136355885244595),(589,1693423836756484184),(597,41875712504040265271633076489118752862),(614,197919140266024),(615,108816532174561988472799270),(623,12281692206),(624,626472924476808980763803721880),(625,1080992019110232232),(627,9150666051479267508390),(638,136349643120727),(643,1089970077414260850),(647,4021867618219438964770),(648,200119438647340),(654,8892398125847945208020),(659,9335151511563211866284),(660,9298244509318241878237),(661,1135039063399170220),(664,132505983983792),(665,4362559517),(683,127008760782983),(687,1139544311153205436),(691,4427745561524495204404),(692,37481017459632091190280244),(693,13724936103172250435636),(703,9150688575525389566132),(705,1135041812513841332),(706,1135043461982617780),(708,1085493965711794310),(723,1121523865061097589),(729,138548934844480),(743,1035947225669755014),(744,28992077918),(751,14351864145614343323654),(752,120410415939723),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,74962293205222908407423176),(757,15089887040847405711394),(758,3449143),(759,1400676665629884486),(760,19260629030),(761,3547451),(762,1135039612953886923),(763,3186967),(764,38689869402176441069002778),(765,3449113),(766,1139543211708489904),(767,128107534688406),(768,3383583),(772,1035945575932575944),(773,4722789871266356781078),(774,14499591230488700059682),(775,4722789854223926640666),(776,14794739135668052885538),(777,11142315362309506523183),(778,3187015),(779,990912324880752787),(780,4722848403767928774703),(781,9335151499467107565724),(782,468430992672415782),(783,7896026205551489368087),(784,1364661062146424920),(785,3547439),(786,3186995),(789,5030636814205906621681692083953758),(790,837771247731761298),(792,8523422700980582056135),(793,129207784136843),(795,3547447),(796,2028399433919380983149711151349784),(797,9335142493365619548306),(798,1040450275608510671),(799,481918149437284378),(800,5111746632279413077547049374048282),(801,134704335896755),(802,9335174027911947329752),(803,132506990272685),(804,1711436585662898236),(805,80273610948675),(809,75264561540079722029277330),(811,3547457),(812,4722789852024635015190),(813,30226244840626380884492294),(814,37480390175752495332605980),(815,3285353),(816,222657816199234),(817,224307083640898),(818,3318099),(820,344402311690321853310926961063593305923631),(821,1085497268340605101),(822,3187027),(823,1121528813869506649),(824,1121530463137489065),(825,113812943519879),(826,38689869393186286190911510),(827,3514711),(829,3318109),(830,1121530461929537689),(831,2842911),(832,117661569843289),(833,1612398074918617126),(834,190771374809119),(835,8966104026352293486731),(836,316950433453550339013965709372),(837,711649014735487006),(841,3514721),(842,1035908187906162790),(844,76170407007760289681358936),(846,1044962121573064870),(847,3449191),(848,11585073225236054728730),(849,111829918476942290041921591),(852,131951194357894),(855,3383659),(856,2973999),(857,287236849716500806075570118703),(858,3481963),(859,76171255918323485374070989),(861,1085494518957547718),(865,139104060407989),(866,316950433269082905973854011442),(867,3416435),(868,837768498281513018),(875,1116972981198831736),(877,72846414748459278966317232),(878,1441220604597854264),(879,8597218685024632193230),(881,1288077325875011610),(882,62567150454755190760529942),(884,995415378108162204),(885,8389353560),(886,453133812519817181160886452248),(887,232760536037143348928926007322),(888,4612231017210527318076),(889,28186771550),(890,28455207006),(891,8966104026902922125513),(892,1080966175754780699),(893,1116978479696125980),(896,684627416971264024),(897,9335137988668561154249),(903,9335174031210683621558),(910,1058472916629209118),(914,8670987648569691291822),(915,1139547609419415733),(921,59485386955573298366970991795922845730),(932,136905372336297),(948,1139547609687883957),(949,5030631863957386563715866889134251),(951,819735405792378934),(953,837749804301860922),(955,1053968764360220736),(956,40047658867035972078212902604233228378),(958,113261778665640),(960,562985691509022762),(962,981864992377716826),(963,837771247530205330),(964,1040450275608436886),(966,1026919683100868776),(968,11806492703664504242205),(970,1089999768255258790),(972,132505983885488),(974,3468240117676453912601),(976,1135006073687965820),(978,1139544860976062652),(983,968391031765778567),(985,1950089428668301334),(986,8892375604000712196296),(987,9335174030110165246157),(988,1135041812513890484),(990,68626344792006845190309010120823250970),(991,74962330121229603585056975),(996,108208195993507317894889510),(1009,963872582959571002),(1012,626464155521392693811075358776),(1050,8043744286519219970071),(1052,157788307726395),(1053,1094498968963309715),(1054,1139547611097522349),(1056,138553095553088),(1057,175929981149239),(1058,1135024762164027481),(1068,65893320182047107885809754),(1077,1139547611231617208),(1093,1094495120471548102),(1094,2629919),(1095,1445707159513022486),(1096,100067437764751),(1097,229),(1098,13892935819),(1099,70375052943420),(1100,1292603466162069533),(1101,1080951332146405469),(1102,76473450479738993235148974),(1103,1288079525166702614),(1104,86447346669393529881427990),(1105,783720354011013254),(1106,127007485845639),(1107,4722789856972504293398),(1108,3449209),(1109,8892393559566422908984),(1110,8670987639222433071242),(1111,1094503917638443206),(1112,1026940026482163865),(1114,614091710584585833374241325254),(1115,4722789854223926706202),(1116,38690090862203211298308152),(1117,2892063),(1118,27717009502),(1119,3088695),(1120,2892087),(1121,4722911482202540408888),(1122,70375053164632),(1123,3383611),(1124,3481959),(1125,1121524412534538294),(1126,4722911475605470642232),(1127,9150404801458388541468),(1128,986406529988247702),(1129,1058466873409683663),(1130,968389932254576791),(1131,13893189703),(1132,127008023109834),(1133,1094495670428688586),(1134,113813078196363),(1135,8412670174545636294795),(1136,13892804747),(1137,972895730300936330),(1138,3547423),(1139,1360143716006092842),(1140,113812742398087),(1141,131956026343517),(1142,28723642462),(1143,481935191867514911),(1144,1080949676838461499),(1145,13892698183),(1146,166033168457775),(1147,581900130410785320858819879050),(1148,13651113095330943262770),(1150,486447588594638895),(1151,166033436925999),(1152,11142887365099633491998),(1153,1094477525801844870),(1154,1121529913046425813),(1155,11806492736650255753272),(1156,157233854013465),(1157,129206173646957),(1158,139104596893867),(1159,9298239912798270603290),(1160,139104396075240),(1161,1044962122311065775),(1162,1121523864993988761),(1163,1139547611231568050),(1164,4722789856972772728854),(1165,1121530463808848073),(1166,76473745663674069051441309),(1167,8590188570),(1168,2892097),(1169,10604257310),(1170,10201604120),(1171,136905372827849),(1172,75264524642054433703206972),(1173,4125806661722910743014263376384913609589063714),(1174,986403780672577675),(1175,3383643),(1176,38689094629935190389702730),(1177,2842939),(1178,3416379),(1179,2580767),(1180,12483305530),(1181,14630789210),(1182,1134987379708313724),(1183,80273610948672),(1184,9335174030106943537182),(1186,1139531116141191322),(1187,1139531115805270173),(1188,3481903),(1189,28521652262),(1190,118211795427475),(1191,1396217599444312102),(1192,9298280542513307254996),(1193,9334975834338937225364),(1194,129207784546474),(1195,76473708765672976156090523),(1196,7822338331537795268742),(1197,833265998635532440),(1198,599229175598864247485581377675),(1199,1085496717980688557),(1200,3383607),(1201,1094503917571219657),(1202,2629943),(1203,4722659247084544401430),(1204,129206173704365),(1205,16980418780),(1206,3449175),(1207,34759975017706603835285526),(1208,76473708761179824573751496),(1209,3209985700644520189978),(1210,1121528812594921645),(1211,1139536064883155144),(1212,1117010367546597430),(1213,2892119),(1214,3416445),(1215,3514655),(1216,1121530462063755417),(1218,213311967363138),(1219,16980418748),(1220,1878064824006098994),(1221,423388948413816892),(1222,810742502202261534),(1224,87420973473856),(1225,1062978718233223343),(1226,1085494518286508233),(1227,1139547611231699122),(1228,1094504467595583658),(1229,576496490458243110),(1230,3416411),(1231,127008023109774),(1232,1139547611231748312),(1233,2031745),(1234,8523413693780991525022),(1235,1085494517078286505),(1236,7969961814927749578899),(1237,113812742463627),(1238,932353986195079302),(1239,990912328639307915),(1240,1134992872366907451),(1242,2609440388717758937395616416618871668684808202),(1243,463924642386993199),(1244,8633787858466026315806),(1246,576512432504389670),(1247,235851083079711),(1248,1089992620221554834),(1249,16309330130),(1250,423364206046470166),(1251,1693419988129865753),(1252,157236270161951),(1253,16174620839),(1254,8486340030308973068315),(1255,1058472920723611849),(1256,70375052664854),(1257,16711983288),(1258,132505715417264),(1259,972895730904776839),(1260,2170465435547780508135207559380998),(1261,129206173802669),(1262,11437499272096421175334),(1263,120410080493651),(1264,98967590600768),(1265,3449203),(1266,1040450275608486038),(1267,562985691509047338),(1268,118211392684167),(1269,118211392954503),(1270,101716705263788),(1271,1026940026280837319),(1272,1558295504352665629),(1273,5050894460773731803735194545209366),(1274,75264635363109006095352008),(1275,1135039612953886924),(1276,113809588076679),(1277,1135043460169924701),(1278,11437526291494759424041),(1279,34760565381055563587575855),(1280,139104060407869),(1281,1094503917571063974),(1282,4722780864069048614938),(1283,66526762246199),(1284,299613227610234528381664591906),(1285,9298275992726473170974),(1286,1360145915297783846),(1287,16174129257),(1288,562999985562935327),(1289,1094503917638443174),(1290,13651153631026661179442),(1291,73148055835457595490033799),(1292,1630433364417462346),(1293,175930249584699),(1294,136349642858551),(1295,9150639005139001606187),(1296,562999987106488379),(1297,990912328639144095),(1298,138553096110173),(1299,139104597278893),(1300,13208332681418425950255),(1302,121504625573976),(1303,1058466322848465038),(1304,129207784038539),(1305,76473708662090184122540187),(1306,139104395583661),(1308,1139539913509134509),(1309,1139543212648317098),(1310,1666466560019808306),(1311,98416425255046),(1312,157234122448925),(1313,113812742332567),(1314,139102985822269),(1315,1139544862318485724),(1316,1139539913509036205),(1317,8966135548799832473746),(1318,711635265403674654),(1319,114852675792886373519163437),(1320,13651108582383788974135),(1321,9335079442422691348680),(1322,986406529451647123),(1323,118211393175753),(1325,139104060121269),(1326,68916704763853643288092819),(1328,1040455773166624934),(1329,7637861869308599156870),(1331,32644945066126123295170586),(1332,3416427),(1333,981886983817895994),(1334,1103514963975757970),(1335,127007486189710),(1337,111829881547431942942285874),(1338,132506990731465),(1339,73450730012249808406995078),(1340,8634062630277010899082),(1342,1139547611231781052),(1343,8486321992267675230262),(1344,1040455772629557383),(1345,120410416398475),(1346,1058466323049865370),(1347,711652309847171095),(1348,1288116360685551671),(1349,12281446430),(1350,118211594494102),(1351,972895730905194646),(1352,1094495120404332698),(1353,9150670557827942875336),(1354,702630265642000443),(1355,118211594215559),(1356,8412710711340798935190),(1357,139104060383445),(1358,69521315270132641979064454),(1359,990912329109119178),(1360,968389382498336903),(1361,8966144560948835467414),(1362,120410617782426),(1363,9335174029561080512725),(1364,117570471193471488694116358),(1365,1040450275608486035),(1366,70375656841263),(1367,10670833718),(1368,113813010784415),(1369,1121515068766748853),(1370,2064513),(1371,1035937327380496551),(1372,1094495120471548054),(1373,1139539913039519931),(1374,133605831188693),(1375,1094498968963555482),(1376,129207314800838),(1377,8412701696994047139994),(1378,1139544862318493869),(1379,136905573990569),(1380,409875948964896797),(1381,38688983931454148384645149),(1382,4722776358816328163350),(1383,7018248577946078808968689353449498),(1384,1288077324264357913),(1385,1094498968359362743),(1386,11585118260681968443421),(1387,65289927304997658451706002),(1388,4612231017210527285304),(1389,4722789871818260496410),(1390,68725584314442),(1391,1099011915513651410),(1392,1292566082363932698),(1393,8634067138824709456076),(1394,3468240117676453912598),(1395,1094498968963571890),(1396,11584848044704326213661),(1397,7505387856700126030729720984199195),(1398,2596457946921700691196017059119164),(1399,6715331001493094449206),(1401,136905372786864),(1402,175929981149209),(1403,490950639137341484),(1404,119311374590104),(1405,1040449725517127830),(1406,1035948325181448397),(1407,932353986195153054),(1408,1085496717980590253),(1409,287236849347507371761057022026),(1410,1139539913509396685),(1411,1139539913509298381),(1412,11437373169657520209951),(1413,4722789853673566847002),(1414,542278793643060786316937191446),(1415,4575283451229607624738),(1416,1085494518957400233),(1418,1950089428668399638),(1419,1058466873409249419),(1420,27918336094),(1421,576529478089113629),(1422,71335294353922738880110792),(1423,1116992773347090489),(1424,12416188481),(1425,1094495670428213395),(1426,4722929496601989464156),(1427,76170370253894176071450718),(1428,1085497268139139241),(1429,118761685926023),(1430,133605831123122),(1431,13893189767),(1432,1121523315976634537),(1433,990912328639144093),(1434,391843957598208031),(1435,1085494518957547689),(1436,1139547611231781084),(1437,9187577560622870356153),(1438,1121523315976364201),(1439,1121529913046130869),(1440,93696068076206599713513494),(1441,73450914556265487358607560),(1442,8560329705974331457736),(1443,1040455772629491847),(1444,129758144356491),(1445,1121530463808970968),(1446,4908912642396202648349303235002568),(1448,8707921672962785788108),(1449,1058472370632253645),(1450,1121529911972389045),(1451,75263639121825537983979703),(1452,12765561280205473407007),(1453,1040449725315375251),(1454,1058466873409683661),(1455,9298276039463033012434),(1456,9150404803113427607606),(1457,1135039612953657449),(1458,8671005662968670707912),(1459,886441239347285044121161228386),(1460,3514715),(1461,1441222253865295901),(1462,1044962120431968425),(1463,2028456387321880146418571698987031),(1464,1053962173465329862),(1465,9335151511563212128460),(1467,123617277192009961460531234),(1468,1012665177679282912195445588002),(1469,70375052943416),(1470,76473745663672971553079447),(1471,262474119589653374185372729350),(1472,16616688732437931716369072554770653190),(1473,810743601982406702),(1474,12064621012759039246370),(1475,134156726722611),(1476,1094503917571096746),(1477,76171514199766513923948765),(1478,1139531665762771132),(1479,9335137995815588044974),(1480,1044962121035858055),(1481,114852675792881974466011165),(1482,14020592919508079771740),(1483,1139543212648267957),(1485,8486466158039729242251),(1486,579425459663930110101102878920),(1487,70730646931632093518201032),(1488,1121523315305160857),(1490,5801383230798253396584395101118488),(1491,1044962121035997319),(1492,9298240006267967611082),(1493,11437499272096421175318),(1494,1121528814205984944),(1496,68725785722968),(1497,7707632599820903803469134247395394),(1498,7490215850328657715346),(1499,8670902071378999722038),(1500,113813010899083),(1501,123615100291544634567647238),(1502,4722789856972705824797),(1503,10588994098295986184221),(1504,1441220608355999797),(1505,1085496717980852429),(1506,9335169527061703000269),(1507,626472924366164552817562976456),(1508,76473745632148873740386504),(1509,1288114711418036255),(1510,118207567044691),(1511,9187568546825404866761),(1512,1139547610761617589),(1513,9335169527061367455956),(1514,544757697290793403921059741836),(1515,118211594018951),(1516,1062978719844114637),(1517,1121523315976560841),(1518,113652309276035493841911896),(1519,14020966716625669070901),(1520,972895731106177177),(1521,1139536064882999453),(1523,309515236398227105477753634850),(1524,9335169527061367455961),(1525,131957033476281),(1526,75264524642054433703206971),(1527,13355929156955920621615),(1528,1085494518957662409),(1529,117570471175457090184601610),(1530,1121523315976626377),(1531,8966203116541158547657),(1532,132506990485703),(1533,623987673119901090375310991448),(1534,1103507267192979656),(1535,623996742166823858302160109778),(1536,1094504467595583690),(1537,1139544311555875029),(1538,1044962120432017577),(1539,819754099772031030),(1540,972895730301067417),(1541,1139544311555596466),(1542,136354006221005),(1543,990912328638914717),(1544,157236001693727),(1545,1085496717980950733),(1546,28723126303),(1547,175926223011896),(1548,69823878770938177635631308),(1549,38690238436155800974721084),(1550,851282595832750218),(1551,1058466873409224843),(1552,127008761258150),(1553,4722888963654916227154),(1554,51681409064989),(1555,3468402265405987971101),(1556,73450951463264434129682638),(1557,1040450275608019079),(1558,9335137998014275797193),(1559,1139543212648243401),(1560,5132051339918259620950751416254652),(1561,13651113095330338922551),(1562,8929215044004330766538),(1563,1094498968963571893),(1564,9298276039463032750258),(1565,133605831155925),(1566,8929264583050610270409),(1567,1135039612953878729),(1568,118761684885527),(1569,262474119626695491017844785186),(1570,120960977158219),(1571,1094503917571219669),(1572,599233709292125307270466224332),(1574,118761685901447),(1575,1441255797023572033),(1576,5050924178894851949597395089244358),(1577,1026942225773822109),(1578,972895730300870791),(1579,1139547611097555175),(1580,981904030141407378),(1581,1085497268072374471),(1582,66499000730108219589451930),(1583,8560329705972183711912),(1584,1139544862318362829),(1585,1121523315238314134),(1586,136905572950073),(1587,175934276632641),(1588,103375185313605698009620562),(1589,120960977551507),(1590,960671696029278922402345271321),(1591,1515585),(1592,1121521666105204940),(1593,1139544860908757149),(1594,71032730754029767500349595),(1595,129207784562827),(1596,1044962122311000233),(1597,8560329705974532849870),(1598,139104597450925),(1599,1121521666105114777),(1600,623997044361412295409798979800),(1601,120406858768467),(1602,9335169526511544508630),(1603,1139539913106604205),(1604,1058466323519676623),(1605,990912328638898323),(1606,9187564043226314375342),(1607,1139547610493149365),(1608,13208386729564038815782),(1609,1139547609687875765),(1610,139102986313901),(1611,1121528813937426601),(1612,10551947485560669921311),(1613,1612416766616059942),(1614,1121529912375042229),(1615,1139540462862180509),(1616,1139539913106366621),(1617,1121523865061089449),(1618,1121528814205862057),(1619,9335174030111171870889),(1620,194069641224223),(1621,97318457401512),(1622,1896078671618916402),(1623,6174736449),(1624,601709892008019875145216278732),(1625,601707171482019217629267410998),(1626,1121529913046163637),(1627,1135026963468754974),(1628,127007486197961),(1629,477436541720420379),(1630,76473745663678469782593736),(1631,129207314800782),(1633,1117020815256895700),(1635,29058523178),(1636,10551960978765486702617),(1637,130306826453197),(1638,76473745663674071132086487),(1639,136905372410025),(1640,7637771786870221488182),(1641,1121529911972421813),(1642,1139544862318100653),(1643,626472924476876542457211945160),(1644,626472924476876542457144828104),(1645,1139543212647915689),(1646,9187573052624927908041),(1647,75264598474127207284015278),(1648,129206509478086),(1649,157236269932573),(1650,8929215044004330725581),(1651,136904768422005),(1653,1044962122311327951),(1654,1035947225669820618),(1655,1058472920723677391),(1656,1040451924875927757),(1657,626467483757186866425871523994),(1658,16616688737389691836617105506075492358),(1659,12618550336945597931607),(1660,1040450824424702118),(1661,819750800968704143),(1662,1026942225639629000),(1663,73450582456316567458594962),(1664,8707921672960638042284),(1665,129206508961931),(1666,1094493471136735379),(1667,1121529913046376658),(1668,1121529913046393045),(1669,9335079442422691332250),(1670,1094495119531794579),(1671,103912439529537),(1672,9187564043225576104141),(1673,113812943659143),(1674,76171514199766513722491084),(1675,1094493471136465043),(1676,9187527987488173162550),(1677,8523413684433464967302),(1678,130306021105806),(1679,1121523315976298665),(1680,132506721837225),(1681,932341339932188702),(1682,1139544862318485692),(1683,9298240006267967209642),(1684,76473561092627450245251228),(1685,74960116241692341310070841),(1686,1135039612953886861),(1687,129207314800775),(1688,139104395591853),(1690,139104396075184),(1691,13651113095330339184727),(1693,124806650757288),(1694,1026919682631073959),(1695,9150404784419448447030),(1696,1099011914909573335),(1697,1094495120471548039),(1698,990912328102273181),(1699,1058466323049701515),(1700,9335169527061367193780),(1701,1094495120404078731),(1702,75264635254996223537774744),(1703,1026919682631098536),(1704,1035941176207073319),(1705,1540282755446235158),(1706,233653402034223),(1707,981870484633411611),(1708,10552519480648845975583),(1709,599232499111760404161665515567),(1710,75264524642109965081100456),(1711,1974501),(1712,4746623636263194528108324619411487),(1713,1139547611231748280),(1714,9335174027362258354361),(1715,963870386016215063),(1716,8633913996085943459883),(1717,711654509138894875),(1718,7896044219949998620695),(1719,69518842685763405895426071),(1720,1035926881885814886),(1721,1630433370859986986),(1722,4722830405312002252842),(1723,9150620988537844391975),(1725,1094502817254269129),(1726,1094502817254269082),(1727,11437373169657520111647),(1728,9335137999114659856584),(1729,7969961829223145488518),(1730,1139544311555645621),(1731,11806492703664571342873),(1732,1819518574713471015),(1733,968367938397724810),(1734,16443154561),(1735,75264524660127115456733337),(1736,1139544311555612853),(1737,16711983320),(1738,11142887389289425362991),(1739,136355549028417),(1740,837769598330101899),(1741,2398342472748662759446),(1742,1121509569329463449),(1743,576512435457318943),(1744,1824026575273435202),(1746,1837523629521952834),(1747,1837537374155546690),(1748,1058470171944280203),(1750,123617129618052973334986786),(1751,13208337187768711438383),(1753,1666447868389384290),(1754,1914089222441812010),(1755,1058466873409659027),(1756,70126220951324129169359015),(1757,1441222253865263145),(1758,1121530463808970936),(1759,9187573052624927580329),(1760,1950127362490720312),(1761,1139539912234213546),(1762,1085496716705767594),(1763,8389140539),(1764,1085496717511073962),(1765,70373106745400),(1766,136905372786797),(1767,113813010915503),(1768,139102986346675),(1770,8966135553199758000274),(1771,8670956118424497135763),(1772,4362567736),(1773,562982392370028573),(1774,828746454143238233),(1775,276878198151856822737083150989925246295371243552309282),(1776,927827293534429245),(1777,9187573052623585460403),(1778,5132066196407472442726687203328169),(1779,1121528813870096557),(1780,711639116177473558),(1781,238050374574109),(1782,138552290803805),(1783,10552672617331841228831),(1784,1053939631262097546),(1785,1121523314097201318),(1786,9187577548526832779416),(1787,1121530462130839705),(1788,1139547609419391129),(1789,4722789871268235829273),(1790,188572083085343),(1791,136905372827817),(1792,1062978719373934731),(1793,14362353750),(1795,981897978933895195),(1796,1360120626530344987),(1797,614073271440088721703345553438),(1798,1121528813870317752),(1799,247614909666593215470085931042),(1800,9297816614570505773147),(1801,981886983952621703),(1802,6863008500583537827867),(1803,132506654736553),(1804,1612413468081176614),(1805,1121529912375025817),(1806,1117005969499889721),(1807,1139514620849135674),(1808,131953476337832),(1809,111829881506892948957519927),(1811,139104395698349),(1812,122407096840672632358789126),(1813,1139547611097522381),(1814,76473229087284912872612040),(1815,76472970657206052846985384),(1816,1026919682966642856),(1817,1049464069583937707),(1818,108203104088588605979025455),(1819,86446830160559466013868126),(1820,10552375366559811977271),(1821,1360215744151248943),(1822,1080992565912002603),(1823,10552672637127211860092),(1824,109412029912708484048576559),(1826,981883686357368922),(1827,1116994972370542650),(1828,1139547609419407541),(1829,1094503917571096749),(1830,1135043455740772441),(1831,106394622792095409355079772),(1832,71032730817082911062605962),(1833,626472924476817994559859818664),(1834,76473450479738993033724076),(1835,9298276039463033053394),(1836,932340241024565382),(1837,9298140900131283918875),(1838,76473708761179824573808840),(1839,1058470170803527819),(1841,1117012018358452376),(1842,1022435325195247754),(1843,9298212957725321977899),(1844,9150553451042148909206),(1846,8670987639219748421766),(1847,109412029908191688335450154),(1848,9298086840443350007896),(1849,131955757875289),(1850,963872585039945786),(1851,41875712506513727092880381938026922140),(1852,11142968456277848973359),(1853,8486484144393913065499),(1855,10552519497145816154170),(1856,1414224295265525810),(1858,136355549724761),(1859,1117010367815032890),(1860,11142887389284056653871),(1861,623994324019996159026714984582),(1863,986407080079843475),(1865,1099011914171326642),(1867,824256599484973113),(1869,8412701696994047139979),(1870,626466576730762747728709083290),(1871,22655962936967933337220559987106928778099213107258),(1872,945858186396508249),(1873,55314075418151553732362264),(1874,1139531116342124698),(1876,120410416210059),(1877,131956093837451),(1878,9335169515515353694236),(1879,64985297404020866530631706),(1880,64984485594158136400535578),(1881,203417369329699),(1883,56220880359719984299507734),(1885,835858322835671604589809434435622050476672598751805846636331168129112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231422a88d31bd9 0x18cc150807901ea 0x57408e4345892a 0x5dc7518e8f1d42) (w 0xd14205840f0832 0x12ac182827b0c66 0xba08ec495017a 0x19a4307402f829a)) (q (w 0x3c3b986950376 0x172468787f884f7 0xec470844b14da 0x115406b817704f6) (w 0x18ac05e84df118a 0xa021a2c305023a 0x4d43a743618b12 0x1d3221ac8ed12fe))) (q (q (w 0x12ae476897f026a 0x12ac09a8c250e41 0x3d4476897f086a 0x2f406b834501fe) (w 0x3a5a1a2c3050c56 0x56c3f48af50dda 0x238449f830d02be 0x22f432683e501ae)) (q (w 0x37a414f87e8886b 0x2022255c08b0dda 0x137e40187dd1c82 0xa0c16c89570501) (w 0x16063f4889709cb 0x160426fc4df1009 0x35c04084ab0b12 0x142c58c8a6907ca)))) (q (q (q (w 0x10d457183ad17a6 0x10d65e2830b061a 0x1724255c2550601 0x1484734828107ba) (w 0x3a3c5f488b10b12 0x1dc038807901ea 0x11545e2896b086a 0xc2c18280bd118a)) (q (w 0x2ac08e862b068a 0x225c272831a868b 0x2f4c285858909be 0x19345348445075a) (w 0x1bb445e8b190806 0x5dc186830b0102 0xd14205840f0832 0xc1405580bd01ae))) (q (q (w 0xc021a2c11d0c56 0x5745cb85cb01ea 0x18cc2808647088e 0xd142898a3b064e) (w 0x125408e83050c56 0x38fa08ec0bd0156 0xd1649e8a2501de 0x9c10b89b50735)) (q (w 0x124c1a2827b1baa 0x188c4b680d70dd6 0x231422a85d111ca 0x1bcc454849b0ef2) (w 0xd160bb840f0102 0xe6e03b80790ab1 0x2ac1858493068a 0xd16182811d017a))))) (q (q (q (q (w 0x55c32080ef17f5 0x43a077c08101ae 0x3bc601830d1d76 0x47405e830510b2) (w 0x3a7a077c493068a 0x11641868b27090a 0xd445d283af1d5e 0x35c05585d111ca)) (q (w 0x47442c8345017a 0x3bc20a8419060a 0x124c08e80bd0736 0x1a6415040ef8616) (w 0x28cc694410f881e 0x1fa41418281092e 0xe641f8808b0ff2 0xec07c88e10896))) (q (q (w 0x25b422a858904f6 0x103c06b86f3118a 0x5dc08784931b22 0x47407783050102) (w 0x1c22087c0ab017a 0x106472386fb184a 0x11a454c80b5118a 0x3e42258e7708aa)) (q (w 0x2b4c4e1815f0076 0x43c1dc8ae7061a 0x47424980ef0736 0xd82077c30b017a) (w 0x39c2087c8c30506 0x55e6818177081e 0xcac1ed8cbf04f9 0x55c1dc844b08ee)))) (q (q (q (w 0x3e428285130a2a 0x10dc01d80330072 0x3bc05580bd060a 0x43a01cc1fb023a) (w 0x41c2aa8ea10ab6 0xe403b807100f2 0x7ec08e80bd0156 0x2af423940398616)) (q (w 0x2f61ea83348157 0x3be49a82e108f1 0x123a087c0b91545 0xd2c24a411d9582) (w 0xc1b88a2f115a 0x7ee1b28b2e82af 0x143d783c71541 0xa860028a1684f7))) (q (q (w 0xa021a2c367165d 0x29842a784c517d6 0x10d62b98e9286c3 0x11e619e88dd071d) (w 0x121611883bd0ab1 0x125e004810912b9 0x30d2272c36d0895 0x2a722c0c32f0702)) (q (w 0x42422845898172 0x124681436d86da 0x238c0b08a608c4f 0x2b8a315c3471556) (w 0x6d40b144e589ca 0x1906407882b0cc2 0x191e57183770895 0x14d224bc373092d)))))) (q (q (q (q (q (w 0x267c1d583811122 0x187a334c8d914c2 0x22c57d461f950e 0x23641bf83aa8d33) (w 0x1bee1bf8ba88d83 0x345a38bc1ff0a69 0x4f42014747816e 0x1de60b38e8a827b)) (q (w 0xdf23d8c3090105 0x59427348598006 0x381c16044e782b6 0x1de60b087789167) (w 0x222a081c103183d 0xd2462a48dd8c62 0x2b1c4ad855291f7 0xac44e949438b4a))) (q (q (w 0x31ea4abc17502de 0x357c68a495d89a2 0x12fc0d287489307 0x10023a4cd5d09a2) (w 0x404354498f8762 0x217c19a40fd81fa 0x34c12b80888203 0x144c5a840cd819a)) (q (w 0x26ce1928b7e90bf 0x382a4daca1d0f85 0x272442649bb807e 0x274601f89d0909b) (w 0x285e01f80e70879 0xe6450ec89f0cfe 0x39c7584a2b8116 0x37417286ee945f)))) (q (q (q (w 0x137465546ef807e 0x361c048888e9467 0xcac239488f807e 0x371c3fc4a378652) (w 0x297e2b88b4a94b3 0x286a52cca591065 0x285a077c0ef0c9e 0xfc6ba46858d0a)) (q (w 0x12441c280aa94cb 0xfc6cf40ab9852 0x39c01f8eb094db 0x29ee1c28a9294e3) (w 0x25a61bf89690f31 0x3062543c4dd1945 0x285c3a949c39386 0x2aae14786dc953b))) (q (q (w 0x156c2d28283120d 0x1cc3c34ad38b72 0x17fc51586de95e3 0x28760458a1c9457) (w 0x15424facd9313e9 0xffc57ac5a10972 0x2c9e01f88c49627 0x2ef2516c40b1459)) (q (w 0x20c4398870d053e 0x201a5a7c03f0ff2 0xfc45e4b759b2e 0x2dfe58f831a917b) (w 0x268c2e886231c75 0xfc1878081007e 0x268c75887529733 0x208c22a803f1ad6))))) (q (q (q (q (w 0x357c5f14ba39732 0x1cc2ac4ba586b6 0x22825d7c4031496 0x100c5d7808b06a2) (w 0x2e942498a9d0732 0x23b44ce897f118a 0x268c15984551632 0xfc52c8ba31732)) (q (w 0x124c5d743519046 0xe6420189c3016a 0x26743498e4f153a 0xfc1598b1911da) (w 0x2964237847108aa 0xd445d18b991346 0x2d3a05ac351109e 0xd4601f8e07159e))) (q (q (w 0xd0c1cc8a1d080d 0x1bb2018c0311386 0xb7c7058317053e 0x3adc30587210eca) (w 0x10f41cc84030116 0x2c642e8899d0cae 0xfc6b582b307ca 0x300c01883348ddb)) (q (w 0x30a424884a5070a 0x11d2018ca5908aa 0x30a424883851806 0x2c644ce83509143) (w 0xd4601f89a308aa 0x208a374c3290dd1 0x1bb4411435186a2 0xd464d1845506a2)))) (q (q (q (w 0x5d425084a70479 0x30c211ec30d17c6 0xfc2898c2d1a1e 0x11c44d1882d0943) (w 0xacc3a3823d0ff2 0x8f652c8351016a 0x1d6a018c0311045 0x1bb601f8849145e)) (q (w 0x12844888a2b0e9d 0x128453887608943 0x11543768be31046 0xc452c84711346) (w 0xc605a8351047a 0xac205ac5131525 0x186c2038255015e 0x18b44cb84350972))) (q (q (w 0x2b1c2d0886b061a 0x154a11ec7470ada 0x8f4249830d0c5a 0x8f6435856d0e8e) (w 0x15b42d084d11059 0x1d4a1a8ca590062 0xb6418580811ac2 0xef430d82170c5a)) (q (w 0x124c13e8c030aa6 0x8f42b6886b06a2 0xacc52c80310dd2 0xef43c3423d807e) (w 0x17fc24986df0aa6 0xacc11e8be309ae 0x15b42d08d9310d6 0x2cea11eca590062))))))) (q (q (q (q (q (q (w 0x276c18043518ada 0x1ba430d822f04aa 0x21ac6c9856d0566 0x1774403443587ae) (w 0x18b626d882c8943 0xd4436f843517c6 0x16846c9886b047a 0xc652c80310ada)) (q (w 0xafa11ec5d91061 0x1abc5f743519ad6 0x2014564873a886b 0x1bb647888068d5f) (w 0xc411e803f1459 0xc040f28530847b 0xb542498997049e 0x29642b6861b0566))) (q (q (w 0x8f41ed8475070a 0x17cc45945318062 0x121a3adc1bb0d2e 0x1aba3c3c03f0942) (w 0x2e1c21e46af8eb6 0x1a5c2f98d6b06a2 0xc3c01f868d125e 0x14c43c386af0102)) (q (w 0xf6c30d82d90816 0x2964018823d0ada 0x1ef2298c03f08aa 0xfc24346af81ba) (w 0x14c62988822890f 0x2964298882717c5 0x14c6018823d0842 0x14144ed81fd0421)))) (q (q (q (w 0x1d6e4888d3509ba 0x1cb2357c03f0d5d 0x1e1c34686af1316 0xb642b6840b0eb6) (w 0xe141bf8823007e 0xf6c22a84750c36 0xc411e8a590ada 0x262c40044758a62)) (q (w 0x11d45f1898705b2 0xc4205823d0842 0xc601f845514b2 0x20ca11ec03f112d) (w 0x2efc73f44759bc2 0x1f943fa872b0e9a 0xc418387e08a63 0x20c450387c68d5f))) (q (q (w 0x1ef63fc875b807e 0x1ef2424cd5f1715 0x1f844248897860a 0x225c3f048b38062) (w 0xc43f048978062 0x2b742768a648063 0x102c1e8827d0732 0x1f1c58c88c512fa)) (q (w 0x203c419882b1052 0x14ec01f8ab5104a 0x115401f80810b0e 0x1abc4598897146e) (w 0x13b64118031060a 0x131a357c1871be5 0xb5a44bc34d0322 0x69c26248b383a2))))) (q (q (q (q (w 0x188631081f6918b 0x9f2276c4ed1059 0x264a478c3d707b6 0x1f52497c38506fe) (w 0x264e4408807023e 0x28dc4788a7b08e5 0x2dea4e1c4ed0156 0x22041478a1d807e)) (q (w 0x270c403818b0f8e 0xcc419984728317 0xcc4182818a8663 0x28cc282418b8062) (w 0xdfc1c287990a5e 0x1f52198c473125e 0x27d24e1c86f0302 0x1882515c27d0a92))) (q (q (w 0x14140d88a2b0816 0x20455a84550a02 0xe140c58331007e 0x11cc018892f06fe) (w 0x13b451b80ab11e2 0x334c5638d4c8157 0x259a0c5c3d707be 0x194442143318122)) (q (w 0x13b601f88a688e7 0x2f8438446218122 0x228645080aa914f 0x24be01f8a071061) (w 0x2d24b3c03f15b5 0xf6c0c540b5930e 0x13745948d628317 0xb5424989970f1a)))) (q (q (q (w 0x170c17a82f9105a 0xc44ab818b0c36 0x62e05587bd0ada 0x23c44cb8e2f0c35) (w 0x1ef42b680310926 0x394a4abc6e90156 0x186c17c8a079a76 0xab44ab8b1307ae)) (q (w 0x10946c9886b158e 0x1ef42b680310316 0xc24018418b8156 0x1cb46f5874e92af) (w 0x1e1c4c586970ffa 0x2b1c20589571bfe 0x170c17a82f91a76 0x1ba4478861b05b2))) (q (q (w 0x22842b6803108aa 0x2ac3de818b0596 0x18b42d0418b807e 0x2f8c2b6847118e2) (w 0x1ef40c582fb130e 0xc418280ab0062 0x9f44788b4c8063 0xfc45c40ab8062)) (q (w 0x4ce01f81328317 0xfba09bc03f026d 0xfc09a43ef807e 0x10fe01f843e826b) (w 0x10ea21ec03f0879 0xfc1f9443b807e 0xfd601f83f487e7 0x11021f8c03f07e1)))))) (q (q (q (q (q (w 0xfc48c4441807e 0x18b601f89c48b87 0x2bb23c3c03f15c9 0xfc4c547bd807e) (w 0x22e601f8ad89143 0x230a32cc03f0cb1 0xfc2e848c3807e 0x1bce01f86f28ba3)) (q (w 0x23b248cc03f1631 0xfc37a48ed807e 0x255e01f8b028deb 0x4e24c5c03f1615) (w 0xfc0404139807e 0x271601f8c688103 0x712128c03f04a1 0xfc61141c5807e))) (q (q (w 0x63e01f818e9457 0x3322516c03f184d 0xfc5924a2f807e 0x29c601f8d589467) (w 0x22da378c03f0de1 0xfc0cb48b7807e 0xaa601f82a8832f 0x26f253dc03f1761)) (q (w 0xfc1f449bd807e 0x2a7601f8de887d3 0x354a307c03f0c1d 0xfc7274ac9807e) (w 0x2b6601f8dfa959f 0x17e23cec03f0f39 0xfc71b45f9807e 0x233601f88cc95b7)))) (q (q (q (w 0x1a22572c03f1635 0xfc01c4689807e 0x2bb601f8c1a8073 0x182a098c03f0261) (w 0xfc586460b807e 0x1fa601f87e89607 0x4c201fc03f1261 0x25ac66b41318126)) (q (w 0x359c30f874a9263 0x117622e86ee8c3f 0x1bbe2b6891b1261 0x4da335c5170cd5) (w 0x2c2e33c896b91ca 0xf5c2d2895b0aa9 0x2456b4b0d8ade 0xe541c9835306fa))) (q (q (w 0x2c661ae843a9627 0x18d631a897f026d 0x160a150c0190541 0x2c6e5a58e0d04b2) (w 0xac220bc4170cc5 0xc343eb4b2584b2 0x2dac44681349653 0x2fc4eb4b3b81b2)) (q (w 0x169426d8bfc969b 0x148c0204b4f8b52 0xa0418286428083 0x15f428345238b4a) (w 0xc2c0404643866a 0x138e2ff84e296f7 0x1961e680650cb5 0xa4009819f19e9))))) (q (q (q (q (w 0x4d40fc81f700be 0x91c4728623026e 0x17e1dd8afa8027 0x2bca32dc5791695) (w 0xc625c3c2d503d2 0x4e32b831b0026 0xfc25c5c0a10c59 0x23944844b999616)) (q (w 0x2e962ca86e11747 0x2ca25d8c1bb1315 0x109450e871b051a 0x2ef616c823c9653) (w 0x176c3f44bbf8b92 0xf741ed8bbe8fd3 0x17b46bf4bbf8bba 0x315c43f4be58c0a))) (q (q (w 0x2fee1aa8ac097d7 0x202a5fec08d0ff9 0x15744064c198072 0x2df4666886a9837) (w 0x307e1d0896696fb 0xa1e1438291161d 0x15ec2d282550b91 0x308e6fe83f48523)) (q (w 0x202612c9410ec9 0x19fc2204c27841e 0xde61bf83788cff 0x11c41bf8ab10295) (w 0x1bc0444ab1956a 0x53c5f080af01a2 0x254c0378402829f 0x254e076800d016e)))) (q (q (q (w 0x4f24a3c365128d 0x53c4a98947078e 0x17744f0413d956a 0x59c03f89a8829f) (w 0x534021838b06d2 0x3134558813d0296 0x3962021cd8d029e 0x1ae238812700d6)) (q (w 0x177440288ef1515 0xf1c56b83051272 0x59c47089451276 0x3252093cc4d156a) (w 0x2402a839306fe 0x8340408c4d024e 0xa1c3594127956a 0xc243e1893913fe))) (q (q (w 0x20144048709061a 0x7542d687751006 0x177424a8ab51476 0x28ec0358069024e) (w 0x2040218e2703ce 0xcd40a7820d03ba 0x12542ad8d8d189a 0x169426d84dd0a5a)) (q (w 0x364c43585a91c1a 0x36340a74043956a 0x136c034c5210b42 0x53a035cab5124e) (w 0x1ac19a851f14b6 0x10c6c98ab50356 0x14bc2cd8ac51346 0x6ac03583350a3e)))))))) (q (q (q (q (q (q (q (w 0x268c0218d93156a 0x14d426d8d808087 0x268c6c980430a6e 0x53a021c4a1156a) (w 0x296c2e381279c4e 0x15e42d28ac70a26 0x4f625089a3156a 0x2b1c143c255024d)) (q (w 0x12844d185790b4a 0x1722359cab50086 0x2ad44d1857907ae 0x122c2f78baa9277) (w 0x200c40288090f86 0x15458945ef8bba 0x25dc0a780c11bf2 0x172466a83070612))) (q (q (w 0x2b1c55a85ef1272 0x169414185a10992 0x2cac19b82790116 0x1acc49d840307fe) (w 0x169409e84931806 0x12844d185790cb6 0x10c1958333065e 0xdfc6e74043956a)) (q (w 0x128455a8c610622 0x389c108413d8566 0x137409e85c70616 0x31c429a852f0b32) (w 0x128455a85dd1002 0x5cc0a7413d8086 0x8420b7c17502de 0x166426e830f18fa)))) (q (q (q (w 0x147c29a852f027a 0x5bc2508ab518e2 0xbe40a7413d8086 0x5d655a8bd10b8e) (w 0x13740ba813d1271 0x31c428f852f0b32 0x10c55a84a102de 0x35dc5c540439346)) (q (w 0xc1c0e8413d8fb2 0x5d60ee889503a6 0x18220e8c5dd1005 0x225428f84db06fa) (w 0x74e57985350a6e 0x9e62d282551a9d 0x2ad40ba81d30941 0x9e20bac9a30086))) (q (q (w 0x74e48685c7158e 0x249c19a82d516a5 0x9e42bc81d284f3 0x128428980431346) (w 0x12846af8175156a 0x74e2ee880482eb 0x14dc28f84db173d 0x14de69a853515e6)) (q (w 0x3592143c2871569 0x14ba2f7c5370a5a 0x10c14385ef00d2 0x1a64d18ccf156a) (w 0x17be49384db0c89 0x49a322c52d0b51 0xdfc55a85cb0d86 0x13745cd8a3b06fa))))) (q (q (q (q (w 0xb542978609092a 0x1a44358645124e 0x268c0218ab50a6e 0x1fba034c4a102ea) (w 0x9540a741278442 0x172456385a5144e 0x53e55a857908ca 0x5d66c985ef12ed)) (q (w 0xcd426d8c9700d5 0x5d43778c3506ca 0x12840a78d93156a 0x248c30f813680d7) (w 0x17be2ee8808829f 0x10c4d1806b00d1 0xc14472814e80d3 0x13c449c86b90612))) (q (q (w 0x744040848b11fa 0x123c2f78bdb040a 0x142c4ea80430836 0xe5455a83590a5e) (w 0x2b040e9835d0942 0x1a44d1842906aa 0xc2c4f685a280d7 0xc246ad80808c8b)) (q (w 0x1ae4472814f00a6 0x2f6c0e8848b09e2 0xd74285848f0bde 0xd541ca8ac103a6) (w 0x16f432284290086 0x14bc29089a300d6 0xd6425089d5156a 0x333c4ad414f80d2)))) (q (q (q (w 0x19140a78d630aaa 0x275403584430b7a 0x12841ac852f0a42 0x1a44d18429156a) (w 0x268c667828680d7 0x1ac2df85a3029f 0x12841ac852f1346 0xe3c3818069156a)) (q (w 0x1a455a83550942 0x50c09a892280d7 0xf5468580d7072a 0x357c19a8069156a) (w 0x17ba0a1c06b06ca 0x29a4278848b1876 0x124c0e881430c06 0xdc41ae8c5103a6))) (q (q (w 0x142c1ea83dd12ee 0xd946af83351536 0x268c55a806900d6 0x74618780808287) (w 0x74c511893914ce 0x248c098892483a7 0x268c63f8e0303a6 0xb6406b8143066e)) (q (w 0xf542e4850b1a16 0x25dc19a83dd1536 0x1a420580431abe 0xd941ae8ab500d6) (w 0xf12098c4a106e2 0x294c63583d519b2 0x1ac034804312ee 0x12846af8131156a)))))) (q (q (q (q (q (w 0x80c3ca41319346 0x36f40a789ed0836 0x147c19a83dd07b6 0x134462b82d5170e) (w 0x4c430483930a6e 0x1a40358d5f1346 0x50e2508ab50086 0x2dd40e9c9711739)) (q (w 0xd9c1f384a08407 0xa1e0a18069156a 0xd665cd87b706f9 0x33f40988043156a) (w 0xa1c03580690286 0xa1c10184a11002 0x1ac0218ab51002 0x74a101c1430262))) (q (q (w 0x2ad45ba8867050e 0x50c098806b0086 0xd620e9c2030bb6 0x12840b78cfd050e) (w 0x1a40218ab503a6 0x10e0a1813100d6 0xf746de814f0b91 0xb5467e851f066a)) (q (w 0x2ad44d184a102de 0x10c0a1806b00d2 0x173c42c8cec8087 0x1fe2034cb7118e2) (w 0xfca021c0430bba 0x2543e1406b9616 0x76416041318e12 0x2c7c4da414383b6)))) (q (q (q (w 0x5be18587d4829f 0x16820e9c22104e1 0x144c57142038dbe 0x249c4bb42878a3e) (w 0x123c1878c8c86b3 0x2d121bec2d50a26 0x148449343c589a2 0x16fe06b81348943)) (q (w 0x123a2edc521193d 0x13744d08b31194e 0x17be49383348bbb 0x1826073867f1391) (w 0x15ec2ee8b870ef9 0x2f6c4ac46459696 0x3400580070a3e 0x19145c382d51a76))) (q (q (w 0x196c2ee84a70af6 0x28744f045dd9696 0x14841418ccf0af6 0x10c29785a90b42) (w 0x15e459085a48c8b 0x148428f89e1066a 0x137426d8d5f0086 0x23fc364465b8c8a)) (q (w 0x12cc0c08d19060a 0x174437986230d3e 0x122c26480431706 0x34ec3c689970a0e) (w 0x150c131831a8cff 0x193434f89e30966 0xc2c68c88bd0de6 0x132402185a50ab6))))) (q (q (q (q (w 0x265c283848b13c2 0x1c007867f0f1a 0x346a78d3b1476 0x2c846af84dd0016) (w 0x137402189e11ae2 0xf5c5f045078c8a 0x15e42d285cd0562 0x2e6c1b4830d066a)) (q (w 0x335233fc0490726 0x23fc56d459b8b36 0xb5c4bf89491cfe 0x1ace4a288ed0dea) (w 0xda41c58be311c2 0x166c2d28579066a 0x2040f380430472 0x29f424a8a3b041a))) (q (q (w 0x389c33f853503ba 0x136c26e865b0a0e 0x1aca35ccd5f0c8a 0x2f8c47083050476) (w 0x15e419a83690716 0x16921c5ca7d0086 0x79c35c838b0b36 0x125451d820d0102)) (q (w 0x19fc29a81dd14fa 0x196c2838e2702ce 0x357c32284db09ba 0x79e1bf8a6282cf) (w 0x172c2bc8335061a 0x2426d8d5f0b8e 0x1fac55687c08717 0x1bd44a4859b9b2a)))) (q (q (q (w 0xe2c040867f8086 0x28ec106864502ce 0x7747138a7d092a 0xe2e32d85350a0e) (w 0x15e418481e70669 0x241c585c70b96 0x191426d8d5f02ce 0x141c7138535041a)) (q (w 0x5d40a041678cb6 0x28ec0018b2f192a 0x7747138a7d092a 0x196c28381670a6a) (w 0x59e1d0843c8283 0xc24060810d1165 0xf5c18385371532 0x147c289852d0c36))) (q (q (w 0x324c5e8817517c6 0x5c432284db1abe 0x15ec2d28255049a 0x27444a0410d8282) (w 0xc6c26f41e78086 0x246445e8a690c9a 0x22c0f3830f0102 0x5d41eb85371532)) (q (w 0xa0c0b880430b92 0x142c2bd85a504aa 0x136c28f83350a5a 0x50408685131abe) (w 0x15ec2d28a5b0c8a 0x2f8c30d410d8282 0x97c086841b161a 0x37e42d28255054e))))))) (q (q (q (q (q (q (w 0x136c26e81410af6 0x4362ee8d5f0c8a 0x16842e284db12ed 0x5d663385a48283) (w 0x121c34081410155 0x115418b86550d26 0xaac66a85c505b2 0x16842d284db0506)) (q (w 0x39243be8521104e 0x5f44de40ab950e 0x29a40dd8bef161e 0x77c2e541419232) (w 0x79e2908a3b12d2 0x172c22a8417195d 0xa6c2f58521101e 0x75441282970ef6))) (q (q (w 0x28745438e490efa 0xa6e08680430ff2 0x5060a0830b0f55 0x122c14d82f90fc2) (w 0x136c19a81e71056 0x287414182970b52 0x20a4413877b0b5a 0x1254417857903aa)) (q (w 0x10c3fc80ab0ada 0x4345438e490efa 0x8740a042978bba 0x1f8437989e30a86) (w 0x506417848b0ef6 0xa6e2a189e30de5 0x79c41583050281 0xaac2d484db066a)))) (q (q (q (w 0x209c2d682970e1a 0x39243be81d51052 0x12542bc855b150e 0x17743fc80ab0ada) (w 0x2082055c10d0086 0xcdc04583ed080a 0x132414184b10cb2 0x1bcc34f85a10b4a)) (q (w 0x150c2a3855b0732 0x1bcc4f188290442 0x4342ee80ab0f8e 0x2c842d541418086) (w 0x209c021897709b6 0x1df214bc10d0ff2 0xc5e2e582f9194a 0xe641438bbd0b95))) (q (q (w 0x1fe4021855b1456 0x1eaa143c10d105e 0x1df40ce83070c82 0xc5c285852109e6) (w 0x20941438823073e 0x13a448c8a690ef6 0x28ac2bd81410fc2 0x278c2ad85430436)) (q (w 0x1f1c41780430de6 0x1012143c10d0156 0x132419b85a9129e 0x1eac6a884b3038a) (w 0x17b44148821060e 0x5043f086f30d3e 0x10c2ad8a2b0732 0x20bc05587c70bba))))) (q (q (q (q (w 0xd644114141821a 0x28ac41381410742 0x43441780430ab6 0x19340ba82870b7a) (w 0x10c08687f9117a 0x335417c82348283 0x154c6fc8d9d00f6 0x21ac2b689430aa2)) (q (w 0x502055c10d0156 0x124c055882f0916 0x1774086882909d2 0x291c14b83788157) (w 0x28ec2898501007a 0x50608680ab1056 0x5d6413837f0bdd 0x172c0ef8dff0ef9))) (q (q (w 0x5042bd857902ea 0x20ac2898a3b0a02 0x29f20a0c10d0156 0x50424a886b189e) (w 0x1934055882b0a26 0x177408687f9117a 0x38743fc40ab8086 0x5d633b83f48283)) (q (w 0x2462143c0130ba1 0x56427b42979312 0xc1c040415982aa 0xc6e021831a862f) (w 0x4da1acc459090d 0x95412d4379911a 0xe2e25c85a084b7 0xe7e2d08b250b51)))) (q (q (q (w 0x21aa1f6c6b50de9 0x32242d2440598fe 0xcbc1958579178e 0x1ec11c441788ca) (w 0x1d5441b8286887b 0x1fec3bf88110f62 0x110226fc0430f5a 0x15ec29345078a7e)) (q (w 0xc1c26f452782e2 0xf6c21640838106 0x14b613184ce89bf 0x130626088910729) (w 0x14de2a682d1089d 0xf0a29fc8bd0c99 0xf0e1eb844500f2 0xe3a222c36b1a89))) (q (q (w 0x4dc3a5454d86fe 0x17764a486f48b7b 0x8e22f7c0d9123d 0x28ca11cc3bb0772) (w 0xd5467e46418aba 0x113a322c393072a 0x246232dc44b176a 0xfb427b46818086)) (q (w 0x1fcc14787dc87db 0x10c50e874e8d67 0x1cd45ac872a8d73 0x39c3f746df8e42) (w 0xb8411e46ef909e 0x1e566aa86f48eff 0x2b523d5c2211315 0xf9c05547ad926e)))))) (q (q (q (q (q (w 0x2eac4b289068f63 0x9e628a82789043 0x2024186811f0fad 0x216620788aa904f) (w 0x1fc229fc53f120d 0xc2444388091b8e 0xb545ed8d8090cf 0x22364318beb091e)) (q (w 0x10c2478b2918f5 0x20245df888d09a2 0x2444413888510ce 0x209c442886709a2) (w 0xf9c0f38e54911b 0x26f2459c309061e 0x22cc47ec8790376 0x223424a88710302))) (q (q (w 0x1fc418687d710c6 0x20443380430612 0x23f43f8488d861e 0x77469a48b38302) (w 0x22cc0eeca3b1caa 0x1f5c184849510e2 0xc3c0408043061a 0x219c446837d10ce)) (q (w 0x140a1bec827110a 0x21fa413c5cb03be 0x10c143437d86fa 0x39c65f885090cf) (w 0x1e52438c37d0ec6 0x22ce040888d8086 0xa2c16e8b810269 0x8f4472809d050a)))) (q (q (q (w 0x10c2e889d1143a 0x1e5c430881b11fb 0x221248cc37d0ec6 0x1f5a491c28f15e6) (w 0x21e4459830b1232 0xb842dd48798fe2 0xe3c5fc88870a16 0x1144561845508da)) (q (w 0x35c06c83710e7e 0x218c4e4813510a2 0x1804021837d0ec6 0x2146327897d0c9a) (w 0x24661ba81c90a11 0xdf43b18871123d 0x21c63f888790086 0x249c53a8495064d))) (q (q (w 0xb6428985cb17c6 0x2cec18c88870e7e 0xdf43b188631436 0x190a39fc0430fe2) (w 0x1694580832d09ba 0x221424a8c7f0b52 0xa0c14789230e36 0x221c17089071b0e)) (q (w 0x8243eb8dc51a6a 0x21c439f830b040a 0x1fc4431887910a2 0x34d2321c87f0086) (w 0x190c417471b83fa 0x1c430b46439012 0x1cfe048860a8c2f 0x18823ebccdb1a69))))) (q (q (q (q (w 0xa343ce4621851a 0x15e44f785a88f3b 0xa3413747f18b46 0x21460508c22905f) (w 0x84a14dc48b0535 0xfc20f4c1e9124e 0x1bcc4b68b271906 0x218e5fe87fa8427)) (q (w 0x23b2438c8f90e75 0x170c3ae48798086 0xf641e345c39006 0x170a43fc4270b4a) (w 0x4dc3b045c38086 0x23e618287dc910b 0x2021f4c45907d1 0x4d43a5490791de))) (q (q (w 0xa9c2b88dbc9247 0x249618587c0854f 0x11f249cc09507e5 0x2adc47447ad8f5a) (w 0xb9442a48e98332 0x267415f843f0dbe 0x355c5388603126a 0x285c29e8648887f)) (q (w 0x24d44ce897d057e 0x11644e480e70c06 0xef405c84088a7b 0xa6c40446df868e) (w 0xa6e02188051006 0x3461558c7f01a1 0x348249dc46919c9 0x83c70b494389ba)))) (q (q (q (w 0x251e2348bc4928b 0x97e195857904bd 0x342a4a7c40f090d 0x4324a9c32b075a) (w 0x12940f1495b98e2 0x15cc1d9855483c7 0x25961cc8b98894b 0x15424b4cc950a69)) (q (w 0x142c449718ada 0xd662ea83588b13 0xe212fc33304bd 0xe142c040398bb2) (w 0x13964d784e48b03 0x254a323c9af0c8d 0x357c29443338666 0x254e6af8a928a53))) (q (q (w 0x2bb235bcb050d6d 0x17640c549898baa 0x176619588f08317 0x2082478c0431831) (w 0xc4d645d78bae 0x268e2ea8ae49043 0x192344c5d30d11 0xd8457d40658646)) (q (w 0xc66021831886c3 0x4dc30089a98c9a 0xe62c38038935b 0x3422e9c5d30c81) (w 0x10c54e40d18162 0xd861a383608c83 0x124a4d7c4251a85 0x103c0c549b589b2))))))))) (q (q (q (q (q (q (q (q (w 0xbe417a8d3a93df 0x22608b808893ff 0x45e2e4838514f9 0x1d2a50bcd770c59) (w 0x27fc2e44a23949a 0x298e597876e949b 0x113a533c3930061 0x62a164c2c90b82)) (q (w 0x155c4cf45c1852a 0xb8c5274a7183d6 0x290406c8ae0949f 0x1144079872a9517) (w 0x2a4e218845508c2 0x2bd254dcaf10aa9 0x14ac5a84ab18ade 0x14d4719852e956b))) (q (q (w 0x1f2a55bc9550a2a 0x230a562c7110122 0x25fc4844ad5852a 0x208c07387e09213) (w 0x3bc4034adb8ea6 0x2b86441884f0fde 0x1562572cd990399 0x1e32576c3bd0466)) (q (w 0x265c20d8b3903da 0x2bd6511876495e3 0x2202359c6b30f81 0x2c2e3ea8807051e) (w 0x2ce2586cab710bd 0x1d820f6c41b03da 0x20e409a4b1395c2 0x2c7e53687dc9073)))) (q (q (q (w 0x1d3c592c0430ffa 0x2d1622c88329653 0x26c439582ef0fe9 0x2dd62ba8c729363) (w 0x39725a2cb451045 0x27042294b818ada 0x31ac49f49c188a2 0xdc465f8b17003a)) (q (w 0x11642d987fd1582 0x1a925c1c5ad08aa 0x14125c5c9c50c2a 0x1a3c0e6897d172a) (w 0x20341ac816b08b2 0x245c18581990ab6 0x2e420582810aaa 0x341418286df0462))) (q (q (w 0xef400287f90086 0x1cfc3a741998ffa 0x12da347c7090086 0x60424486f30d3e) (w 0xc3c04088ad172b 0x1a3c05b8409066e 0x1a3e3ee80090086 0x142404081b114c9)) (q (w 0x14220e3c367038e 0x3a6a0f1c50103c6 0x291c4064b9b86e6 0x14125cec45508b2) (w 0xf6c3da4b9f983a 0x1a1e1bb86868f6b 0x100a4bdc97b07dd 0x14546ff4bb5884a))))) (q (q (q (q (w 0xede2b883b6977b 0x28fc03881610ab1 0x2cac1bb8403089e 0x34a1bbc8db0772) (w 0x34405882ab0112 0x2efe1db81e28113 0x2f4603c8077122d 0x15d46e880bd0aa9)) (q (w 0x345968958817b 0x2c3c680071a76 0x28423e400d817a 0x1c8416f8350817b) (w 0xcd428f85ca86a3 0x350c0bb495997c6 0x2025f0c40b081e 0x18663a78d230c32))) (q (q (w 0xef436f84930ab1 0x10c30c46df8462 0x1b7c3a7874d1362 0x320230cc75f060a) (w 0x1a825f5c4d10f6a 0x8140404bfd9266 0x36c6b5872a9833 0x29d206dcd570fca)) (q (w 0x15b45634c1d8a42 0x1cc416f87f89847 0x1a8452286a29853 0x1ff249ac6c7126a) (w 0x1f2a522c711051a 0x308c5034c319c2a 0x313e02180129897 0x31463c9885d1032)))) (q (q (q (w 0x104c37e4c55900e 0xdc3154c678eca 0x31a662688d9072a 0xcb253bc00514ed) (w 0xc542f2432d8a76 0x87a18ac2850516 0x67c259421f8136 0x146c41341a38346)) (q (w 0x9e61978278904f 0x281a0f7c1ef0669 0x21ac6118d9304aa 0x12441cd4c7d8836) (w 0xebc20f84029907 0x258c4718c209927 0x360a471c4910686 0x32561d78b2d1876))) (q (q (w 0x1932237c46f0abd 0x23640184435886a 0x147c2e5846906fe 0x327e1d580308abf) (w 0xee454b827f0329 0x34ec2ba85c9193e 0x307426289cb0402 0xd0c2698bf113aa)) (q (w 0x261c2af833507ce 0x157e2ea8a3284ff 0x17563f6848b0fd5 0xf9a4c3ca7f0fa5) (w 0x2fec19a4a33928e 0x15745d24a7f9912 0x10640218911101a 0x1b842cb84c9100e)))))) (q (q (q (q (q (w 0x202c20c80431746 0x1b86384814f0f86 0xd1c5d1cce11161 0x2e8c4eb4ba593ca) (w 0x17a24ebc8010692 0x2e944588423084a 0x2f0a2f4c7f91002 0x362c20183bd092a)) (q (w 0x2cbc282889502ba 0x2e8e28a836711b2 0x362c4eb894d02b9 0x20045d18335006a) (w 0x1ff434287dc974b 0xe641d68e5f0e9e 0x100c24a893f1322 0x20345c18c93129a))) (q (q (w 0x2e8c19a85050a26 0x1fe44eb8ba51002 0xe344c7893e8d0b 0xcd44eb8685006e) (w 0x1a163fc88011746 0x1a1404580af1539 0x1f5c10846858086 0x3fc542498f9a6a)) (q (w 0x275e3fc8991077e 0x200c54ec0431559 0x20400d8a031707 0x136557801d009a) (w 0x4cc3e180e711f1 0x10c2e888e5155a 0x1f0c1828b1e91f3 0x10c04088f90142)))) (q (q (q (w 0x1fec3fe804d0e9e 0x6c00e8a031006 0x23e402887f891f3 0x1d3c1838b2491f3) (w 0x202557c04d155b 0x13402c4b1f80a2 0xf9c403404d955e 0x134420880119c2)) (q (w 0x6447c84070816 0x74560404d803a 0xee45eb401d809a 0x7600e87f8809b) (w 0x16601980f5127d 0x16447cca850ff1 0x1b9c1e84aaf803a 0x1f0c01c88bd164e))) (q (q (w 0x142c560833710a2 0x11b440687f90a0a 0xd401b8b1708aa 0x2abc1cc83bf127e) (w 0x1fdc3ff80430a76 0x12a44eb874f003a 0x2c5e2f787dc955f 0xcdc42887c3060a)) (q (w 0x275c3a780431582 0x114c1cc8aaf0e5a 0x23e25d1c7f9006e 0x745d1893f077e) (w 0x24fc0838b1691f3 0x2abc39688f90066 0x275c3a7801d0086 0x9c431b85d091f3))))) (q (q (q (q (w 0xd3c10b80a102f2 0x20ec54285590f86 0x28c449f83bf1906 0xf9447c88030922) (w 0x275c3a7801d0086 0x1cc6418aa2869f 0x12445188ae7127e 0xd3c3fd801d1002)) (q (w 0x2a8c04589d091f3 0x275c3a788010086 0x26224ebc34f0ff6 0x25dc22a880d05ca) (w 0x156c2058bfb11a6 0x1f742aa8ab9039e 0x1cb4083807700e2 0x275c0198059127e))) (q (q (w 0x1fec1dc801d1002 0x15202cc8f9069e 0x7449f80b7060e 0xd3c30587dc869f) (w 0x10c04580b70e9e 0x7449f80590ffa 0x20341ee8b80869f 0x10c2438359173a)) (q (w 0x274247cc40b1002 0x16740cc49898086 0xef41188555085e 0x1f42aa83e10333) (w 0x262404887c30462 0xe3419e84030e12 0xef41a781cf0812 0xf8602c801d127e)))) (q (q (q (w 0x100c1f085e9100d 0x7449f83bd069e 0x1f0c4648a2887c3 0x200c02188f10dea) (w 0x1a3c0cc87c2885f 0x1ff42178425083a 0x122449f83bd1006 0x1d3c0298081115a)) (q (w 0xcdc201805907c2 0x73c204838d067a 0x7449f83bd069e 0x1f0c5ca80808333) (w 0x664182830715da 0xef41a78409066e 0x200c00e8043127e 0x1640238aac8333))) (q (q (w 0x1a3447c8806808f 0xd543a781350c02 0x29dc201840900a6 0x66403c807101ae) (w 0x1ff400e8047127e 0x9d456b404780b2 0x1a1420185a50aaa 0xcd41d78c710ade)) (q (w 0x2fcc4c240799002 0x1e447889d10f86 0x371452b83350792 0x240138037100e) (w 0x200402180551146 0x743ba87f70ffe 0x31f200ec74f008e 0x2f6442f402783da))))))) (q (q (q (q (q (q (w 0x6946ae40478a26 0x1f0a03cc13b175a 0x10146fa4199953a 0x258c19a41cf8ada) (w 0x39c2204275988e 0x10c3ca8804869f 0x20418283e18fba 0x29b43fe442f8616)) (q (w 0xc143ee804306e2 0x2cbc217830d0e9e 0x195c18d442f927e 0x218469b88368883) (w 0x167624f8499108e 0x1d7a220c4410d2d 0x17a63ae875714e6 0x31fa342c01913f1))) (q (q (w 0x94c1278dd10f4a 0x15b408b468f9bf2 0x1e561bf8b2e822f 0x1e542e28381165d) (w 0x1a3c11d84050ada 0x262a347c9d3000a 0x399c42a876701ce 0x1bac3fa47a59b8e)) (q (w 0xd9c400c7a50fca 0x10bc0218b2f06ca 0xc1868081000a 0xc14185868f042e) (w 0x102c05882ab0502 0x217e1b388ac906f 0x1d343ef8771050d 0x85c02187a50fce)))) (q (q (q (w 0x217c597808106ca 0x10bc41b85a50a96 0x1a3c001830d000a 0xaac18580b10502) (w 0x10c40047a5860a 0xc140018005085e 0x94c2d2840b068a 0x143d2823b19ca)) (q (w 0x1a3c10b830d0102 0xaac18580b10502 0x113c5894345860a 0x15bc19a84db0112) (w 0x169429182530476 0x141a28c7f0b52 0xa0434789d3061a 0x22618282ab0162))) (q (q (w 0x11dc068811b01a5 0xf7c63f82ab0162 0x2243ca8c7f0b4a 0xc1414089d30d1e) (w 0x23a2044c2ab0162 0x2240c481930616 0x2c60218a1c8113 0x1fba068c9e71105)) (q (w 0x2aa456840d3860a 0x1c2c00986fc8237 0x174420887130dfe 0x62631d82808027) (w 0x11541ca841b0046 0x27e40028043164e 0x6400d81888477 0x2c9c22a823b0836))))) (q (q (q (q (w 0x10bc02182d90026 0xc140bb8003000a 0xc34044830b0102 0x2b445548c6c8027) (w 0x1e7c3b3871f103e 0x91c170801310d2 0x2c4186823d05ba 0x14217801101a6)) (q (w 0x25fc04481770006 0x31bc182804310f2 0x4e0018005085e 0x10ba0c4c4d1174d) (w 0x10c00180051642 0x35b409b874c8477 0x243a129c089060a 0x113c06b87ef1c7a))) (q (q (w 0x9cc20b85a507b6 0xcd41d9856f0aaa 0x20421781fb060a 0x135c00280030616) (w 0x64c50184a30312 0xd2c08e8ba70696 0xd8413d411d9502 0x64c0018e651856)) (q (w 0x22943b041fb9502 0x22438c884f15b2 0x7ec18281770086 0x194a08ec189023a) (w 0x8444f6828109c2 0x19cc0f48aff0032 0xcd40f7834109b6 0xc146af80051306)))) (q (q (q (w 0x124c57e80890616 0x62608e8b2f06e2 0x168c17e84dd000d 0x389c1ea823b0cb6) (w 0x97c08689770af2 0xcac1828d5f000a 0xaa443e41e98312 0x7ee43a88871cce)) (q (w 0x25fc32b8a1b04a5 0x10c0fd88ed0ba2 0xc140018005085e 0x474597837106ba) (w 0x24140f4830b0102 0x2cbc1b881890926 0x182a0c4c30d023a 0x21543b3871f0126))) (q (q (w 0xcbc3d880688127 0x357c0868703085a 0x1d3456c87e483d3 0x24a0fdc0430e0e) (w 0xc340f481fb0efe 0x10bc0bb80890312 0x10c0028003060a 0x10fc30c4089823a)) (q (w 0x48c10b8a250a62 0x167c70980870502 0x14bc59c8305167e 0xe041c184270926) (w 0x5341ae836519c2 0xe64117804f0036 0x2cbc63884250842 0xd2455087af13d2)))))) (q (q (q (q (q (w 0x357c0448b4d017e 0x2b82043c11d000a 0x31c411783811672 0x1d841dc842113a6) (w 0x2fc5508305061a 0x21c0098b2f169a 0x9ec1b281008113 0x2fc3d78b2f0112)) (q (w 0x21c0098b4d0842 0x201a009c0431642 0x2a82009c013010e 0x1c45424087817e) (w 0xda41c7408980ea 0x24e4e983ff169e 0x2142080c5170a09 0x395c595411d866e))) (q (q (w 0x7a61cc8a148313 0x7ee68d83fd1495 0x8be69e8d3b0275 0x27a211dcdb9097d) (w 0x94e53081eb19f6 0x31a4360896319f9 0xaae0188347071e 0x15bc2018a9b0b49)) (q (w 0xd1619a8341875e 0x19ac29a81ff0399 0xd866e283670a2a 0x267a1c1c4dd192d) (w 0xe2c1ff43db80a6 0xcd455883fe8717 0x12e45d7441798e2 0x1cc204442787fe)))) (q (q (q (w 0x10fe2a885550972 0xffc21384b915d9 0x3752213c43f0b32 0xc1c32142298452) (w 0xdf61be8762887f 0x128e4c78e270901 0x218402182871011 0xdf43dd87971036)) (q (w 0x4e415b826c850f 0xdf62e886370122 0x9ba143c43f050d 0x104c49c443f852a) (w 0xd2402883968827 0x6b45b6434986e2 0x372c15b8658835b 0x1e9a1cbc0430272))) (q (q (w 0x23fc3ee45238616 0xc0e6f383028a63 0x2baa2cfc0dd0e59 0xb94378460b86ba) (w 0x18ee1a38c688c33 0x32c2321c2e115a5 0xa1a329c4911826 0x115c4c2468f9406)) (q (w 0x45e08b82868d83 0xa1a1a2cc710689 0x2b9c14342cb8596 0x1dfe13a83768ec7) (w 0x1f523cac96b0d2d 0x20a3cbc719012a 0xd7c01847a59822 0x156414347a79116))))) (q (q (q (q (w 0xc8c42887508ab3 0xd5426247af863e 0x200622a89348f77 0x1872404c917050d) (w 0x18760c084890992 0x379240dc0311671 0x1eea41bc9d318e2 0x31c439347bb89ae)) (q (w 0x218653b828690bf 0x8f2443caf50d71 0x10c3f788070dda 0x2e1c52f822e847b) (w 0x2296021891e9117 0x2b7a474c9430101 0xa1a2bbcbff0aee 0x12441db48ed9332))) (q (q (w 0x23c664d85a8876f 0xa1a1dcc3b9050d 0x8b4143422b8456 0x15c62b88286845b) (w 0xa1a2bac575050d 0x154414345538aa6 0x15562aa82868aa3 0xa1a248c491050d)) (q (w 0x14ec24748f99206 0x152e2a58286891f 0xa1a2a7c54f050d 0x14ec1e345498a92) (w 0x121e0218486878f 0xa1a2b6c56d050d 0x10c2ca45738ae6 0x165e02185968b2b)))) (q (q (q (w 0x164a2c8c0430b21 0xebc14345938086 0xece1d98286875f 0xa1a1e0c53b0781) (w 0xef414343bf877e 0x16d602185b4877b 0x16da2ddc0430b75 0x10c2dc45b78086)) (q (w 0x8de29d82368b73 0xa1a2b7c56f050d 0x8c414342338466 0x13b602184ec8463) (w 0x1252481ca91050d 0x14ec4a844958a76 0x1ef602187bc920b 0xa1a487c043164d))) (q (q (w 0x2d7c1434917957e 0x19660218658923f 0xa1a49acb39050d 0x10c502493996aa) (w 0x258e5ff828692a3 0xa1a4b5c53b17a5 0x2fdc143498f9806 0x22be45782869333)) (q (w 0x230a45ec0431179 0x10c5ee48c38086 0x174602185d093a3 0x1bd2379c0430de5) (w 0x10c4c546f58086 0x274e55e82869317 0x4e24ebcb2d050d 0x342414341398086)))))))) (q (q (q (q (q (q (q (w 0x27e629d8c8093db 0xa1a501ccdd050d 0x30041434a0599be 0x297e29d8c3c943b) (w 0x31221e8c04307a1 0x33341434a738a76 0x2a4629d8c3494ef 0xa1a54dcd05050d)) (q (w 0x34341434aad993a 0x2ac629d8bce955f 0x2f1255ec53b17d1 0x22d41434abf8a76) (w 0x2b4661d8286916b 0xa1a1d3c3a7050d 0x14ec23f46f78dee 0x2b4e623828688ff))) (q (q (w 0xe8a56bcb23050d 0x33fc14343a38086 0x2b9e61b828695c3 0xa1a012c025050d) (w 0x10c5b54aff996a 0x2c5e65982869627 0x9422bfc53b0afd 0x10c0e242518086)) (q (w 0x28ae0218a2a838b 0xa1a4cbc997050d 0x2d0c1434b219872 0x2c9e6a182869647) (w 0x1202596cd41050d 0x29f414344818a76 0x2ce6605828694fb 0x1b1259fc53b1a91)))) (q (q (q (w 0x358c14346c58086 0x2d3666982869687 0xa1a525ca4b050d 0x32f41434b4f9a96) (w 0x22de02188b696ab 0xa1a5afc0431b0d 0x2a8c1434b6b9afa 0x2db66c282869547)) (q (w 0xa1a3dcc53b0f71 0x10c0cb4b819af6 0x106e20d8286832f 0xa1a435c86b050d) (w 0x3754143491d923a 0x1c3e3878286972b 0xaa25c4cb89050d 0x36fc14342a98086))) (q (q (w 0x26f602189bc973b 0x2b2a4ddc0431375 0x10c24d4acb8086 0x2b360218acc8937) (w 0x183a5d1c0431765 0x10c6dd460f8086 0x11ee021847a974b 0x2b3a33ac0430ce9)) (q (w 0x10c4cd4acf8086 0x2b660218ad89337 0x17e25d7ce4b050d 0x14ec3df45f98086) (w 0x2b7e56f82868f7f 0x2332270c4e1050d 0x10c5c948cd8086 0x1ade29d86b69727))))) (q (q (q (q (w 0xa1a242c485050d 0x14ec193483b9076 0x2c0e0218b02864f 0x251a2c0c53b0b01) (w 0x14ec15049478a76 0x10de21b82868543 0x55a13dc53b04f5 0x10c01f41578a76)) (q (w 0x43e0878286807f 0xa1a24bc53b092d 0x10c447439b8736 0xc60188286911f) (w 0x2dfa532c04314c9 0x236c1434b7f8086 0x237646e828691b7 0xa1a4b3c04312cd))) (q (q (w 0x378c14347478e8e 0x2c6e29d8b1a9767 0xcc25e2c043183d 0x10c2cd43318086) (w 0x25c64b882868b37 0xa1a4d0c9a1050d 0x24c41434b7d96fa 0x160e29d85829263)) (q (w 0xa1a3c8c0430f21 0x10c2ee4405880a 0x2cee0218b3a8bbb 0x1cfa3d5c0430f55) (w 0x10c310473f8086 0x284e50982868c43 0xa1a1f6c04307d9 0x10c2f745378a6e)))) (q (q (q (w 0x2f3e29d8ce48bdf 0x84a4a7c043129d 0x10c1f442138086 0xa9e153828687d3) (w 0xa6a43fc53b10fd 0x14ec49d429b8a76 0x26be4d782869277 0xa1a14bc043052d)) (q (w 0x10c52744a5894a 0x299e5338286949f 0x27025e9cd07050d 0x7b414349c18a76) (w 0x2f465e8828683db 0xa1a503ca07050d 0xddc1434bd99896 0x2dd65ba828686ef))) (q (q (w 0x2ec2578caf1050d 0x10c56a4bb18086 0x29b60218a6c95ab 0xa1a5eecc23050d) (w 0x1a1c1434be197c2 0x1b7e36f82868d0f 0xa1a576caed050d 0x10c44c400d801a)) (q (w 0x3be07782869133 0xa1a0e3c043038d 0xaac1434bbf977e 0x9fe13f82868557) (w 0xa1a237c46f050d 0x73c14348e391c6 0x2fa629d8bea839f 0xa1a114c229050d)))))) (q (q (q (q (q (w 0x9d41434beb9906 0x16602c828684eb 0x128a20bc417050d 0x14ec2ce44a38a76) (w 0x7ee0fd82868b3b 0xa1a013c027050d 0x325414343418682 0x2ae655c828697ef)) (q (w 0x10f25ffcc93050d 0x624143443d8a76 0x14ee29d8a328313 0xa1a213c427050d) (w 0x10c1be401d803a 0x136026828686fb 0x190a29fc0430a7d 0x194c14340438086))) (q (q (w 0xd161a282868c87 0xa1a329c77f050d 0x206c143477f8f4e 0x206e44582868f4f) (w 0xa1a445ce1b050d 0xedc14345778aee 0xede37687ee850f 0x240028c710c55)) (q (w 0x1bb6326831a8c57 0xc62519c28d1bb1 0x122c6da4c018cae 0x103c4294c038dea) (w 0x3076205890e9817 0xc6a60fc97d0b75 0x88414d4c238506 0x38d43e14c358f86)))) (q (q (q (w 0x1f6a61bc803100a 0x102c3948c399346 0x30f622a890e9877 0x147c3ea4c478816) (w 0x31263e78c710b96 0x3124625c2d9025d 0x1ca461c8c470f86 0x4543e14c398816)) (q (w 0x1f544a388b10e0a 0x116c3ed87cb117a 0x1ca43e78c1d08c2 0x1f5261ccc390fb2) (w 0xca47314abf957e 0x29841058a70988f 0x118430c420b933e 0x2a7e54f8a908c33))) (q (q (w 0x312657183d514e5 0x1724634c2d90631 0x261a636c45507ba 0xd544ea84f10982) (w 0x2a4419a8cc306ba 0x195c35a8c4918da 0x1f4c24785d10dea 0x303455e8c850a16)) (q (w 0x1f2c22a8c390f9e 0x13063e1872908b6 0x2f6c49389871431 0x1f3c548833506ba) (w 0x275624787d3179e 0x1ad44ea8c6904bd 0x29fc45e86f50c9a 0x1f1c61c87cf179e))))) (q (q (q (q (w 0x1f2c3ea84c10f86 0x130622a872908b6 0x243a4eac2eb025d 0x130661d840b0982) (w 0x23450cc96d0de5 0x177c07281349873 0x26404f890f0d82 0x26643c897f1872)) (q (w 0x1f143b687cd0106 0x1b063e5874b0816 0x2de63318b790631 0xc622c5c58b0161) (w 0x85c2aa4c3b85ba 0x31b60a780b09893 0x1d2c63eca6d0f81 0x320e06b88a49903))) (q (q (w 0x3216327897d0b6d 0xe7a644c28309d9 0x219a649c38309b6 0x32563e2876d0f9a) (w 0x369418c8ba505cd 0x21943cd87411016 0x243c326840f103a 0x20c53a8be3117a)) (q (w 0x11540ea84a70556 0x7942fe42e78ada 0x129e29081ed14fa 0x13322fecb810a5d) (w 0x18342c886a711ea 0x188c45487ff0eea 0x1a4414782930512 0x103c4a789ef0d2e)))) (q (q (q (w 0x35da4f7c08103aa 0x1d94050862d14ea 0x202c29987f30612 0x171c2ad89ef0e82) (w 0x98410681e50102 0x14d423684550a42 0x25dc29082610106 0x5cc4bb85fd02e6)) (q (w 0x17f629089690a42 0x7945e484db0a71 0x17f40f68a7d08d2 0x20229cc52102e6) (w 0x25da2fec20d153a 0x25a24f7c1730942 0x27be4f789698a42 0x27bc5c0ce270901))) (q (q (w 0xbe459f45398a72 0x12845f149ef82e2 0x1aea250c5db02e6 0xbfc24046bb97f2) (w 0xcf43bf4c978942 0x253c20580830062 0x11bc0b98959121e 0x172c22a88bd0d1a)) (q (w 0x14e417f8521192e 0xbca3bfc2610942 0xc6c5d282850c26 0x174432b86230632) (w 0x1e6c405887b10e6 0x28d4040877f10ca 0x128408881d50b5a 0x1dfc53a89588eff))))))) (q (q (q (q (q (q (w 0xbfc64b846f02e6 0x36bc401477f8a42 0x1324379811f0d3e 0x28d624488ed0a5e) (w 0x12cc64dc8c90de9 0x21cc6bb852f0992 0x28ec4768489146a 0x34d41068e310102)) (q (w 0x5ac0b882610efe 0x148464b84a102e6 0x1f8c565874c8943 0x984041872b0fca) (w 0x14be66385d08967 0x1cc43f082df1bb1 0x14b41e7477f8ff2 0x18442f586d10d5a))) (q (q (w 0x2c4296c2850516 0x5cc0f387b08c23 0x166449387b48fc7 0x14842fe8534946b) (w 0xb646ec87dc8bfb 0x148424089ef0d66 0x171c51a80aa93df 0x17f43f582f90b96)) (q (w 0x14840b9826113de 0x200c16f85f882e7 0x14b22fece7b0e72 0x6c44238a3b0336) (w 0xaf414780dd02aa 0x16b416f87910d42 0x195c110849503aa 0x278c34f85d10be6)))) (q (q (q (w 0x12840b985fd0de6 0x156c61a419b8a72 0x6c416c8a3b0b8e 0x1ff406e87ab0bf2) (w 0x14e429082610336 0x1cea0cdc173092a 0x1f8c438473b8916 0x14842e384810ab6)) (q (w 0xa3c39d852c8fc7 0xb640ef8dd91476 0x1c8c39687370fc6 0x1a7c4f185fd0336) (w 0x12540b982210de6 0x14e425081d50b5a 0x66e2cf87fc82e7 0x5ce0b9883d1701))) (q (q (w 0x1ba453e82e712a5 0x172c29c85c702e6 0x12842908d3103ca 0x1acc058417384c2) (w 0x37416f831c85cf 0x272469140dd8442 0x1d2a18ec7850ee6 0x12863e087cb14da)) (q (w 0x14e600186311a35 0x1f522cfc35519f1 0x1f3c4bb83b9185a 0xe6c0398aa28bfb) (w 0x62a1cdcae10ec6 0x22c463887d9029e 0x1f3c596855b0816 0x113c22a8aa50926))))) (q (q (q (q (w 0x1bdc3e346318772 0x245c55283350c62 0x18c63e784930772 0xe6c3b185371659) (w 0x351c31845378f9e 0x31c459388dd0ede 0x1d8c11983b9154a 0x248a39dc7cf0736)) (q (w 0x121c34681050c02 0x42458b8b270816 0xee448f873b01ae 0x274c22a87cf0736) (w 0x239404581328fc7 0x121c23486971532 0x1d2c593840b0fc6 0xee40848105162e))) (q (q (w 0x41622a87cf0736 0x8426185fd0c61 0x1f3c5518b6b152e 0xee44e9873b123e) (w 0x351c29c86308043 0x2a94010876f060e 0xe6c3b182330772 0x412010c9d30f9e)) (q (w 0x8629b802101ae 0x4161dc8aa10f8d 0x22c05d81390e95 0xee422780d7020a) (w 0xcd41b287c6820b 0x2ae42aa835507ba 0x1dbc03880770812 0x236c227803b020a)))) (q (q (q (w 0x312201dc3b90f9e 0x2dc2de40718ab6 0xdcc55181610116 0x1a5c4728021088e) (w 0x115420587cf090e 0x41602687c70076 0x4d40b080ff0e95 0x41448180d711c2)) (q (w 0x23940108645009a 0x102c3e784870d2e 0xee3e3803b08aa 0x18f42498cd11509) (w 0x2ae459380210772 0x246a010c7c70076 0x144c5aa856d185e 0x1ed44888a368077))) (q (q (w 0x2e6c635876e809b 0x11ac1948b2f0f9e 0x1642082c3650982 0x31c43ec8d3f16c6) (w 0x22a42d6840b0f9e 0x36cc59943558de6 0xaa42788d690b5e 0x29a41aa8ced06ba)) (q (w 0x1bcc340845513c6 0x102c3e88987121e 0x41453f87d30982 0x1aac4e843dd8f9e) (w 0x117c4548661088f 0x1f6469f890f0de6 0x1f143e684a90e92 0xf7424787d50816)))))) (w 0x1f3c3ea810514fe 0x10583e2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,1026919682631073927),(5,1026919682631073931),(6,5132014196880713635240889820708978),(7,1053922586415644778),(9,136903090692231),(14,581901339631788854069122973760),(16,986406528108871734),(18,9187577556224219463794),(19,1139547609688113266),(23,544755279439118144766179737748),(24,995415378846400626),(28,126456119214201),(29,76473745654670720772038770),(31,414381199403401290),(32,8892321548159524642955),(33,940931153109909574209830920251),(35,76473450479738995382894798),(38,72846451646456523973673177),(44,1058466318552809536),(45,1540278906819895321),(47,8523382168583599734931),(50,30226576958580901925699590),(52,616564870211096047189250138316),(53,396364600662286358),(56,115456573587507),(60,75264524664630714949877934),(64,1425454),(65,14362787926),(67,968389382498607239),(68,1058466322848080019),(70,12618090910408166268950),(71,113813010768011),(73,616566985314712985882693402763),(76,284756435538831614971698495519),(83,118477903405421912725274630),(85,139104932995288),(88,532536),(90,76473708761182573486997692),(94,10551929455768729018397),(96,9187311814154826997899),(102,65289816399338940839149714),(104,9298239912798270668842),(105,16107626554),(106,1080949680864993339),(109,8043618172539943247899),(110,34760011924693455508791325),(112,122407096840658888262115334),(119,4612199478817049763871),(121,707150362641645626),(123,8560117999400060117022),(126,1080966725577695366),(128,1085496716369961130),(129,1058466873409265803),(130,542283329070482424413674717231),(134,1139547611097399503),(135,68916852360312683276427378),(138,226507516026905),(139,1139547608681250930),(141,7890565463819542844999709053100038),(142,896264160105914399),(143,8120705079),(147,1080966172868272179),(151,532540),(152,819738700904136727),(153,157232243359766),(154,19193389082),(155,19193389078),(156,2080587798),(157,1121528813870399654),(158,74961887138102023943479327),(159,1040450824827379878),(160,136353267761209),(161,1414190210337841178),(167,136351656902713),(168,1085497266461556937),(171,581898014790542441863391010931),(172,199018785882147),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,12765664863547799822362),(180,99515601338502),(183,16107561014),(185,139104395567159),(186,1932092074401251350),(187,14362820694),(196,76171477238713925323776114),(197,544999332760977464),(199,4362526745),(202,819750800968704134),(203,481918149437308975),(204,100062470864943),(205,981870484969185307),(208,12618090910408166268998),(209,1612345298024603689),(214,127006882013353),(215,139104060145757),(226,517972787932479526),(227,71032730763038616089059383),(230,837765199746654346),(231,626472923923384140555722621042),(232,1302574),(233,11437499272096353927190),(238,9335137998015013798062),(241,1058470170803470504),(243,9335137998015013953709),(244,13651540942794041221170),(245,69823804979453883109982342),(246,1139547609687761010),(247,9187564041576107311280),(253,38386042735230309766337391595998986354),(255,8707921662516351344815),(257,75264635318065312367788238),(261,1040455773166624950),(265,986372986695770134),(266,463924642386927654),(268,2089335797133173826439968242941962),(271,11437373171306787553299),(275,11289668611578937106450),(276,68312352552513623454531698),(277,102816485367922),(278,99517816004722),(279,75264524642111064458494120),(280,100617327632498),(281,102816350888050),(282,837769598330101906),(283,837769598330101875),(284,8080642294215360282803),(285,8560329705972183736494),(286,16107651228),(296,414381198463688733),(297,69823804979453883109982376),(301,136904768463029),(303,1139547609620979900),(314,8671010171516301705330),(315,7504798598752878621158330841317442),(316,75264524660125465249964237),(317,8043748803866770071667),(318,8486475169637500305608),(319,626470506182407361891413753970),(323,1121525515335147634),(328,1139547609688113333),(331,63779392602162),(333,8634112118189757825074),(336,981902925864427635),(337,2434136757675242939008448914014232),(338,2434136759790973803798492227059736),(339,9187564043223428407410),(340,517972787932512298),(341,8523422704279519682674),(353,37783396492985339442855992),(356,9335156003616356540603),(357,9335174026812032729202),(362,136905372827879),(371,1116994974383611962),(377,2515266397298923014271456770277404),(385,76171514199764861837590708),(393,2398346976348290105366),(394,64473683330876377718920003313610309666),(395,1531950),(396,21475369020),(397,21475369016),(398,5801308951070280309111458366570630),(403,626472622171607639805522198643),(406,9298280541962477576307),(408,292764214899236889),(409,1139531116678127770),(413,179227241013254),(416,9187451444438664429682),(418,75264044954694361174982770),(420,8670956121173276352647),(423,12765556771658043711519),(424,777474102996887604790609461278),(426,4888640136010596863019656116330550),(428,193522435842136),(429,1085494518286573769),(431,74962293200719308108980422),(432,8892389103253648261258),(433,477436541720420362),(438,990912328303599755),(443,8670960626972531286130),(444,21542199318),(446,2250768520160596975641),(449,136905372663977),(451,7564011834922329391252),(453,75264635322574959376261330),(456,968389382498762887),(459,2398342472750273388566),(461,68917110632761708053446770),(463,9187523502580377649304),(465,284757040038648421783752425506),(467,7969961827575354515570),(468,12470404365078758055954),(469,8634116677871190270156),(471,118211795902578),(473,120410819158130),(475,131953878859837),(476,120410953375858),(478,118211661160562),(479,120410684416114),(480,981902380739747955),(481,121510397894811),(482,75264524642109967228846280),(483,981901281160478835),(487,921139219441970303187357696050),(488,7707625170669437038700102800842818),(493,1040449725315539103),(496,128655343222831),(499,9335137998015148269772),(500,562999987039330335),(501,1049465171377447046),(502,58830449360938),(503,1540279456911474758),(504,1540279456911474710),(505,1540279456911376406),(506,1540278906820018198),(509,119310837670039),(514,76473745596106880232661106),(521,12618117929805699014681),(523,616563963442885808728456102002),(525,1139547609687883890),(531,616564568016476080483823935602),(535,932345737978658880),(538,11843296142911737389103),(539,74962293205176722878677106),(541,1558296054712647754),(542,950359589014364275),(543,11437526291493953937430),(544,23689961528),(546,8670960626971792859293),(547,14906662631545447956568),(548,950361788171845811),(558,4612095886679368613917),(567,1139527816330846322),(569,230905562538039),(570,1135020366264541245),(572,118211393167499),(573,1585403424383139927),(574,1288061931101593622),(575,9187460451637516640371),(576,9335169526508390031475),(577,3247018808627060531226),(578,1017931725567844466),(579,23623073880),(582,194620672491619),(583,15705333875),(584,129208120270962),(585,15705358563),(586,15436898419),(587,8080637788417044865139),(589,206716307021912),(592,981886985563258934),(593,9335169526511544156275),(594,1139531116543623282),(595,1139547611097047154),(597,851282596570955932),(601,539806541522675632447970295863),(608,977381185167450166),(614,197919140266024),(615,108816532174561988472799270),(623,995414829023428760),(624,626472923849565622568469332082),(625,8855486620552029077654),(626,1053963273782313099),(627,74962256293718157952106630),(630,35737886253078),(638,136349643120727),(643,104576326593708772664172570),(647,4021867618219438964770),(648,200119438647340),(654,8892398125847945208020),(657,12281446446),(659,9335174029561348718773),(660,1135039612953886941),(661,1135039063399170220),(662,33801217365467661710456948560858443338369357676578),(663,385066),(664,1360189349228445743),(665,4362559517),(669,626472622171607640907248771187),(670,4612203982416341590047),(671,68723839295544),(676,134705409843314),(677,134705409581170),(678,121509928083654),(679,124808731189362),(680,134155586912370),(681,134155586650226),(682,134154512908402),(683,127008760782983),(684,124258908258418),(687,68727262249052),(691,4427745561524495204404),(692,37481017459632091190280244),(693,13724936103172250435636),(694,139104933027954),(695,136905641074802),(696,136905640812658),(697,139104664330354),(698,139104664068210),(699,623996741871657937073822146674),(703,9150688572223633391731),(704,1067473522573025395),(705,1135041810433212531),(706,1135043461982617780),(708,8486488680436113793171),(709,66528306077761),(712,1693419988130267224),(713,1693419988130267192),(714,1693419988130136120),(715,1693419987324829752),(717,11142887389289694806063),(718,1666451723256750181),(719,127008157278374),(723,1121523865061097589),(729,138548934844480),(730,1711436585663037532),(731,1711436585663037500),(732,1711436585662906428),(733,1711436585126035516),(735,19194404895),(736,4464634533977927376921),(737,1035914782559404054),(743,1035947225669755014),(744,432),(745,563016481593196636),(746,8634112156672665083962),(747,37783174906860530037088278),(748,1035949424760234190),(749,1139543211641249949),(750,303),(751,14351864145614343323654),(752,120410415939723),(753,14499438098204019736582),(754,14315123789751604543522),(755,14942159955973048975366),(756,7505070978810781734718419558088734),(757,15089887040847405711394),(758,3449143),(759,3959676957),(760,19260629030),(761,3547451),(762,1135039612953886923),(763,3186967),(764,517946946456313882),(765,3449113),(767,128107534688406),(768,3383583),(772,409872651033993247),(773,7505387883296789250697935456788507),(774,14499591230488700059682),(775,32989308600346),(776,4126125166683064173639764228620415446443982882),(777,11142315362309506523183),(778,3187015),(779,120960977133715),(780,563016481592795165),(781,9335151499467107565724),(782,1049463514659741743),(783,963870386419859479),(784,35737819144217),(785,3547439),(786,3186995),(787,129206509101195),(789,75264155693711646371971219),(790,25841073643542),(793,129207784136843),(794,20871110678),(795,3547447),(796,2028399433919380983149711151349784),(797,127008090284239),(799,481918149437284378),(800,10603724822),(801,4888642616122395485350566311870578),(802,1026942225639661710),(803,990912328639283339),(804,1711436585662898236),(805,80273610948675),(809,581901642342917683977958031474),(811,3547457),(812,30790016974870),(813,66499000698567076326113426),(814,37480390175752495332605980),(815,3285353),(816,222657816199234),(817,224307083640898),(818,3318099),(820,596757829619414443738894295222),(821,132506923385005),(822,3187027),(823,1121528813869506649),(824,1121530463137489065),(825,113812943519879),(826,4243165518152600313878),(827,3514711),(829,3318109),(830,1121530461929537689),(831,1053968769125629999),(832,416),(833,1612398074918617126),(834,13892771975),(835,8670956121169920614514),(836,4612231017210393067580),(837,711649014735487006),(839,1058472919313989746),(841,3514721),(842,1035908187906162790),(844,1040449725517127703),(846,1044962121573064870),(847,3449191),(848,11585073225236054728730),(849,111829918476942290041921591),(852,131951194357894),(855,1121523314097250473),(856,2973999),(857,1116994974383554617),(858,3481963),(859,8670987648570161209459),(860,10603659294),(861,1085497268072366281),(864,65894464019795666386444342),(865,139104060407989),(866,37783212025555599678210098),(867,3416435),(868,837768498281513018),(875,1116972981198831736),(877,72846414748459278966317232),(878,1441220604597854264),(879,8634044614227690414194),(880,74962071605560355104227359),(881,1288077325875011610),(882,62567150454755190760529942),(884,121510666248348),(885,8389353560),(886,27649384504),(887,1080983769818849307),(888,563016481593065532),(889,420),(890,424),(891,8080646800015688802418),(892,1080966175754780699),(893,9298240006267967611085),(896,684627416971264024),(897,9335137988668561154249),(903,9335174026812368273522),(907,8892393622246572769455),(909,1139543212647899307),(910,1058472916629209118),(914,8670987648569691291822),(915,1139547609419415733),(921,59485386955573298366970991795922845730),(927,409860005374976025),(931,972895727683526770),(932,9187564043226314096814),(941,136353267761217),(945,1017933926738837618),(948,1139547609687883957),(949,5030631863957386563715866889134251),(951,819735405792378934),(953,837749804301860922),(955,1053968764360220736),(956,9298240006262598221958),(958,113261778665640),(959,113262181187640),(960,562985691509022762),(962,981864992377716826),(963,252231819058208790),(964,1040450275608436886),(966,1026919683100868776),(968,1441187618846343197),(970,23689682966),(971,1080963976328306711),(972,132505983885488),(974,292764215704543257),(976,1135006073687965820),(978,1288147153386397727),(979,76473745632143375913828466),(981,517946396431958042),(982,4611951758295274070038),(983,86867257614391),(984,9335174030111171969228),(985,1950089428668301334),(986,8892375604000712237256),(987,9335174030110165246157),(988,1135041810835865715),(989,1121523315372531878),(990,37782916774058281973399612),(991,74962256293718162583183475),(996,108208195993507317894889510),(1003,139104396075177),(1012,9335043359741414219832),(1016,76473745614134474224230584),(1024,8458391237142673787398800298926106),(1028,1139547609016713330),(1037,75264524642111066874380402),(1040,932353986195079307),(1043,1139539913509404845),(1047,11437274089914821189654),(1050,8043744286519219970071),(1051,626472924366146531271154008233),(1052,562985691508891674),(1053,1017933924591100018),(1056,138553095553088),(1057,175929981149239),(1058,1135024762164027481),(1060,9298280541963685781725),(1062,10552591572328549670943),(1064,391858252256043039),(1068,8892393559566355800120),(1071,76473745596112928889045173),(1072,8486470661086043594866),(1073,103371201321300479883870230),(1075,3689646088054599073823),(1077,1139547609419415666),(1084,428),(1087,9187460449436949430387),(1090,157246270193686),(1091,136351656951838),(1093,1121515066619011186),(1094,7181131823),(1095,2398346975798534291481),(1096,100067437764751),(1097,229),(1098,13892935819),(1099,1040455773166362759),(1100,157784281145373),(1101,1080951332146405469),(1102,76473450479738993235148974),(1103,1288079525166702614),(1104,50583440990268),(1105,783720354011013254),(1106,253978),(1107,7969961829221802704920),(1108,3449209),(1109,8892393559566422908984),(1110,8670987639222433071242),(1111,1058473471284658290),(1112,1026940026482163865),(1113,11677818939),(1114,614090803705735665615608791154),(1115,32989308665882),(1116,563016481593032760),(1117,2892063),(1118,413),(1119,3088695),(1120,2892087),(1121,66528238829624),(1122,1044962120432033961),(1123,3383611),(1124,3481959),(1125,1121524412534538294),(1126,66527433523256),(1127,9150404801458388541468),(1128,986406529988247702),(1129,1058466873409683663),(1130,968389932254576791),(1131,13893189703),(1132,127008023109834),(1133,990912328974811250),(1134,571997215002210520882378014834),(1135,8412670174545636294795),(1136,13892804747),(1137,8671010164368401842290),(1138,3547423),(1139,1360143716006092842),(1140,136905372278830),(1141,131956026343517),(1142,1062978720179241074),(1143,481935191867514911),(1144,108208048306936699987476518),(1145,13892698183),(1146,166033168457775),(1147,581900130410785320858819879050),(1148,842271545871089778),(1149,972895730904850567),(1150,30225580753349874091835423),(1151,166033436925999),(1152,11142887365099633491998),(1153,986406529451376754),(1154,9298280537014675341427),(1155,783685165141942303),(1156,235848935399449),(1157,129206173646957),(1158,139104596893867),(1159,753752),(1160,139104396075240),(1161,1044962122311065775),(1162,1121523864993988761),(1163,1017933926604423282),(1164,1058470171138973835),(1166,76473745596098084139671666),(1167,9298276030116244635762),(1168,2892097),(1170,102266325909558),(1171,136905372827849),(1172,75264524642054433703206972),(1173,4125806661722910743014263376384913609589063714),(1174,986403780672577675),(1175,136353266802743),(1176,76473745654662473360932978),(1177,2842939),(1178,1139547610761887858),(1179,2580767),(1180,1121511768218574962),(1181,9335038907277064642675),(1182,1134987379708313724),(1183,80273610948672),(1184,9335174030106943537182),(1185,136905372328105),(1186,132506654728361),(1187,9335169526510470668403),(1188,3481903),(1189,28521652262),(1190,118211795427475),(1191,193522167414871),(1192,414381199403401242),(1193,1117025214578606280),(1194,129207784546474),(1195,35063091961364546388115530),(1196,76473450448206100000374941),(1197,76473745654666871608828108),(1198,75264524642109967430238414),(1199,1085496717980688557),(1200,3383607),(1201,623996741871657937073956601970),(1202,950307905725521942),(1203,50583642456090),(1204,139104395952301),(1205,9335169523761758765171),(1206,3449175),(1207,34759975017706603835285526),(1208,1139547610090717298),(1209,3209985700644520189978),(1210,1121528812594921645),(1211,1139536064883155144),(1212,1117010367546597430),(1213,1589819052812550214),(1214,3416445),(1215,3514655),(1216,1121530462063755417),(1217,9298280541963685626060),(1218,213311967363138),(1219,8634112154473641828406),(1220,253974),(1221,32438948806682),(1222,810742502202261534),(1223,1139534964968824946),(1224,87420973473856),(1225,16644964534),(1226,1085494518286508233),(1227,1139547610090455154),(1228,8892389116448459006066),(1229,35738154819622),(1230,3416411),(1231,127008023109774),(1232,1139547610493419634),(1233,8389328925),(1234,8523413693780991525022),(1235,1085494517078286505),(1236,27649384508),(1237,113812742463627),(1238,35738154688534),(1239,9187464955233519591538),(1240,1135009371148263485),(1241,32040297801453765893636102),(1242,1121524965713928361),(1243,463924642386993199),(1244,8633787858466026315806),(1245,9150404802557900193822),(1246,3154460710),(1247,235851083079711),(1248,8080637785666051260531),(1249,1080990366620311591),(1250,12619041175976855396434),(1251,1693419988129865753),(1252,157236270161951),(1253,16174620839),(1254,8486340030308973068315),(1255,1058472920723611849),(1256,13873572905823675138136),(1257,124259646742642),(1258,4362444829),(1259,124259109585010),(1260,2170465435547780508135207559380998),(1261,129206173802669),(1262,11437499272096421175334),(1263,120410080493651),(1264,98967590600768),(1265,3449203),(1266,1040450275608486038),(1267,562985691509047338),(1268,118211392684167),(1269,118211392954503),(1270,1121520566459342962),(1272,1558295504352665629),(1273,5050894460773731803735194545209366),(1274,9187577558973267247304),(1275,1135039612953886924),(1276,623997044324473769616368926835),(1277,1135043460169924701),(1278,11437526291494759424041),(1279,1139535512979595432),(1280,139104060407869),(1281,9187537021627811831922),(1282,75264524660127114651353202),(1283,76473745596093685287944306),(1284,299613227610234528381664591906),(1285,9298275992726473170974),(1286,1360145915297783846),(1287,16174129257),(1288,562999985562935327),(1289,1058473471284396146),(1290,13651153631026661179442),(1291,74961887138102021258993686),(1292,343),(1293,175930249584699),(1294,1062978720179503218),(1295,9150639005139001606187),(1296,562999987106488379),(1297,819742001720664094),(1298,138553096110173),(1299,139104597278893),(1300,13208332681418425950255),(1301,63779392733266),(1302,414379548592267293),(1303,1288059732078313497),(1304,129207784038539),(1305,35738154885145),(1308,1139539913509134509),(1309,1139543212648317098),(1310,1666466560019808306),(1311,98416425255046),(1312,157234122448925),(1313,113812742332567),(1314,981868287690743863),(1315,1139544862318485724),(1316,1139539913509036205),(1317,8338874179505261527154),(1318,9335151504415446753448),(1319,14020088509751536082989),(1320,13651108582383788974135),(1321,9335079442422691348680),(1322,986406529451647123),(1323,118211393175753),(1324,16913121339),(1325,139104060121269),(1326,68916704763853643288092819),(1327,8523377665534265466995),(1328,1040455773166624934),(1329,7637861873705840361526),(1330,56628540203050),(1331,8154442783509445722226),(1332,3416427),(1333,981886983817895994),(1334,6107389983),(1335,127007486189710),(1336,8523413693780991590574),(1337,579422437386274564424498511987),(1338,132506990731465),(1339,76473745596115128784969842),(1340,8634062630277010899082),(1341,8389361752),(1342,1139547610761625714),(1343,8670996655769617293516),(1344,1040455772629557383),(1345,120410416398475),(1346,1058466323049865370),(1347,1121528812863414441),(1348,1288116360685551671),(1349,270248416054075421),(1350,118211594494102),(1351,972895730905194646),(1352,8117553798412569755763),(1353,66196141946249932333359162),(1354,702630265642000443),(1356,8412710711340798935190),(1357,972895729294139506),(1358,6912663599),(1359,8117553800061971415155),(1360,968389382498336903),(1361,8412701704137785655410),(1362,120410617782426),(1363,9335174029561080512725),(1364,117570471193471488694116358),(1365,11806479223652350386231),(1366,1121515066753458290),(1367,986399381619105906),(1368,9187519000082476769395),(1369,1121515068766748853),(1370,623994324019996184319509495980),(1371,8892389114799929794740),(1372,986407080079573106),(1373,1139539913039519931),(1374,9335169523761758806131),(1375,76473708666590485415878710),(1376,129207314800838),(1377,8412701696994047139994),(1378,8043600154838469697559),(1379,136905573990569),(1380,188022327369750),(1382,409875946682949654),(1383,1585403424383631452),(1384,124259378307186),(1385,1058472920589443186),(1386,544999332492271641),(1387,990912325082046578),(1388,50033617788953),(1389,981897980947972123),(1390,68725584314442),(1391,1099007517198532722),(1393,8634067138824709456076),(1394,56221766037669437796352171),(1395,1017933926738862194),(1396,11584848044704326213661),(1397,7505387856700126030729720984199195),(1398,1017931725836279922),(1399,6715331001493094449206),(1400,626472923923406661850783613042),(1401,136905372786864),(1402,1116992773749678110),(1403,490950639137341484),(1404,119311374590104),(1405,1040449725517127830),(1406,1035948325181448397),(1407,1121520564580032626),(1408,1085496717980590253),(1409,8080583716077814079510),(1410,1139539913509396685),(1411,1139539913509298381),(1412,11437373169657520209951),(1413,136355549462585),(1414,626470506330030860124707995828),(1415,4575283451229607624738),(1416,1085494518957400233),(1417,175926223003677),(1418,1950089428668399638),(1420,1558357077675171922),(1421,76171514199764863649734771),(1422,71335294353922738880110792),(1423,113809051148334),(1424,9298276030114096889970),(1425,71032952232058840738758770),(1426,119859250200607),(1427,986407080079450226),(1428,119859250970688),(1429,118761685926023),(1430,1099002568590942322),(1431,13893189767),(1432,1121523315976634537),(1433,990912328639144093),(1434,391843957598208031),(1435,1085494518957547689),(1436,1139534962686836850),(1437,35738087579677),(1438,1121523315976364201),(1439,9335169523759611019379),(1440,93696068076206599713513494),(1441,1139547610493157490),(1442,138553096519773),(1443,1040455772629491847),(1444,129758144356491),(1445,1121530463808970968),(1446,1121511768487010418),(1447,986406527370879090),(1448,8707921672962785788108),(1449,1058472370632253645),(1450,76473745632148873740353650),(1451,75263639121825537983979703),(1452,12765561280205473407007),(1453,1040449725315375251),(1454,1058466873409683661),(1455,1441187618913443865),(1456,9150404803113427607606),(1458,8671005662968670707912),(1459,886441239347285044121161228386),(1460,3514715),(1461,1049459124130234482),(1462,1139534963089514610),(1463,2028456387321880146418571698987031),(1464,1053962173465329862),(1465,9335151511563212128460),(1466,1139531664151781490),(1467,123617277192009961460531234),(1468,6490618686566269086609457428103202),(1469,1499182),(1470,626472923923406659102272839794),(1471,1441288232415461441),(1473,126448132612143),(1474,12064621012759039246370),(1475,136905372786861),(1476,1058472919582457970),(1477,13320089508371856285778),(1478,1139531665762771132),(1479,9335137995815588044974),(1480,1044962121035858055),(1481,14020088505352482938909),(1482,8338910223695174844530),(1483,1139543212648267957),(1484,396364601467592726),(1485,8412701699742826209419),(1486,9187537021625127215218),(1487,71335294236808805858263178),(1488,1121523315305160857),(1489,940872213068874027727917318210),(1490,175926222970921),(1491,1044962121035997319),(1492,9298240006267967611082),(1493,11437499272096421175318),(1494,1121528814205984944),(1495,1058472919582482546),(1496,481917599077490714),(1497,9187537010630480781426),(1498,1121514518809354390),(1499,8670902071378999722038),(1500,113813010899083),(1501,123615100291544634567647238),(1502,1121528814138663081),(1503,9187537018878160076914),(1504,1441220608355999797),(1505,1085496717980852429),(1506,517964540790104090),(1507,626472924366164552817562976456),(1508,76473745632148873740386504),(1509,1288114711418036255),(1510,118207567044691),(1511,8117553798412234236019),(1512,1139547605325471858),(1513,1121520566325100658),(1514,544757697290793403921059741836),(1515,118211594018951),(1516,76473745596113477034147954),(1517,1121523315976560841),(1518,1139547609419292786),(1519,14020966716625669070901),(1520,8080511648040630501465),(1521,1139536064882999453),(1522,10588822942266880737311),(1523,309515236398227105477753634850),(1524,623997044324473769616368795763),(1525,1058472916428152946),(1526,75264524642054433703206971),(1527,13355929156955920621615),(1528,1085494518957662409),(1529,117570471175457090184601610),(1530,1121523315976626377),(1531,8338896712343852466290),(1532,132506990485703),(1533,1058466323519627465),(1534,12802558334100885135386),(1535,968391028141899890),(1536,29058670652),(1537,517973337956999210),(1538,1044962120432017577),(1539,819754099772031030),(1540,972895730301067417),(1541,1117012560395837527),(1542,136354006221005),(1543,990912328638914717),(1544,157236001693727),(1545,1085496717980950733),(1546,28723126303),(1547,175926223011896),(1548,11879440430),(1549,1134973634403524672),(1550,1777756),(1551,1878069771338743868),(1552,127008761258150),(1553,21476352065),(1554,9335137963375833579550),(1555,132503030800430),(1556,113260167143483),(1557,1040450275608019079),(1558,9335137998014275797193),(1559,1139543212648243401),(1560,8043618185727237677083),(1561,13651113095330338922551),(1562,70730646769448624687939643),(1563,886435798775101724901966872623),(1564,517963990832963606),(1565,175926223003693),(1566,1810520),(1567,1135039612953878729),(1568,118761684885527),(1569,262474119626695491017844785186),(1570,120960977158219),(1571,136354006147224),(1573,1548353),(1574,118761685901447),(1575,130869909619371662761017375),(1576,1950190584409219103),(1577,1026942225773822109),(1578,238060373925919),(1579,1139547611097555175),(1580,981904030141407378),(1581,1085497268072374471),(1582,66499000730108219589451930),(1583,8560329705972183711912),(1584,1139544862318362829),(1585,1121523315238314134),(1586,136905572950073),(1587,9150296712869919252510),(1588,21476384833),(1589,120960977551507),(1590,136351656902721),(1591,1515585),(1592,1121521666105204940),(1593,1139544860908757149),(1594,71032730754029767500349595),(1595,129207784562827),(1596,1044962122311000233),(1597,8560329705974532849870),(1598,837769592356388895),(1599,1121521666105114777),(1600,837769596852985910),(1601,1269791),(1602,1445724207648178236),(1603,1139539913106604205),(1604,101709187899414),(1605,990912328638898323),(1606,9187564043226314375342),(1607,1139547610493149365),(1608,13208386729564038815782),(1609,9187564034978299166872),(1610,819690869933596703),(1612,10551947485560669921311),(1613,359),(1616,1139539913106366621),(1620,194069641224223),(1621,97318457401512),(1622,1896078671618916402),(1627,1135026963468754974),(1628,127007486197961),(1629,477436541720420379),(1631,129207314800782),(1637,130306826453197),(1639,136905372410025),(1648,129206509478086),(1649,157236269932573),(1651,136904768422005),(1653,1044962122311327951),(1654,1035947225669820618),(1655,1058472920723677391),(1656,1040451924875927757),(1657,626467483757186866425871523994),(1659,12618550336945597931607),(1662,1026942225639629000),(1664,8707921672960638042284),(1669,9335079442422691332250),(1672,9187564043225576104141),(1673,113812943659143),(1677,8523413684433464967302),(1678,130306021105806),(1679,1121523315976298665),(1681,932341339932188702),(1682,1139544862318485692),(1683,9298240006267967209642),(1685,74960116241692341310070841),(1686,1135039612953886861),(1687,129207314800775),(1690,139104396075184),(1693,124806650757288),(1694,1026919682631073959),(1695,9150404784419448447030),(1699,1058466323049701515),(1703,1026919682631098536),(1704,1035941176207073319),(1716,8633913996085943459883),(1718,7896044219949998620695),(1719,69518842685763405895426071),(1720,1035926881885814886),(1721,1630433370859986986),(1723,9150620988537844391975),(1732,1819518574713471015),(1735,75264524660127115456733337),(1741,2398342472748662759446),(1744,1824026575273435202),(1747,1837537374155546690),(1748,1058470171944280203),(1750,123617129618052973334986786),(1755,1058466873409659027),(1758,1121530463808970936),(1760,1950127362490720312),(1761,1139539912234213546),(1762,1085496716705767594),(1763,8389140539),(1764,1085496717511073962),(1766,136905372786797),(1768,139102986346675),(1771,8670956118424497135763),(1772,4362567736),(1773,562982392370028573),(1774,828746454143238233),(1775,276878198151856822737083150989925246295371243552309282),(1783,10552672617331841228831),(1784,1053939631262097546),(1786,9187577548526832779416),(1787,1121530462130839705),(1788,1139547609419391129),(1790,188572083085343),(1792,1062978719373934731),(1796,1360120626530344987),(1798,1121528813870317752),(1799,247614909666593215470085931042),(1800,9297816614570505773147),(1804,1612413468081176614),(1807,1139514620849135674),(1808,131953476337832),(1809,111829881506892948957519927),(1812,122407096840672632358789126),(1813,1139547611097522381),(1814,76473229087284912872612040),(1816,1026919682966642856),(1820,10552375366559811977271),(1822,1080992565912002603),(1823,10552672637127211860092),(1826,981883686357368922),(1830,1135043455740772441),(1832,71032730817082911062605962),(1837,9298140900131283918875),(1838,76473708761179824573808840),(1842,1022435325195247754),(1843,9298212957725321977899),(1846,8670987639219748421766),(1847,109412029908191688335450154),(1849,131955757875289),(1850,963872585039945786),(1852,11142968456277848973359),(1856,1414224295265525810),(1858,136355549724761),(1859,1117010367815032890),(1860,11142887389284056653871),(1870,626466576730762747728709083290),(1872,945858186396508249),(1874,1139531116342124698),(1876,120410416210059),(1877,131956093837451),(1878,9335169515515353694236),(1881,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16b419589830fa9 0x1d2c08d898487bb 0x2d9c25880530672 0x132426888cb130e) (w 0x2ccc3d187c113ee 0xcd41ea87d5020a 0x1f343e38a7f07ba 0x115426087c50eda)) (q (w 0x21e44bf86f30d3e 0x31fc3828c710106 0x243c22f85ad0f9e 0x14e20586eb0f96) (w 0x301c141857b1b79 0x123c11d8c790636 0x2bcc5c384d10f86 0x22f432687cf07ce))) (q (q (w 0x46e3ea80530fb6 0x8ee3e7843100d1 0xce61ce83d31455 0xf9c11d89870cba) (w 0x1f6c3e3811b0faa 0x1f34638808300a6 0x130408887cf0f8a 0x89a029c40b121e)) (q (w 0x9041d28a09149e 0x18a451585430b22 0x19743308d3f1172 0x1f343e889870672) (w 0x130408887c50eda 0x278c454840b121e 0x1f64340897d0de6 0xe844e2411b8fa6)))) (q (q (q (w 0x12a43e383ab0106 0x34fc223423b8862 0x1f643e287cd1b42 0xf345c589d08483) (w 0x185411d433987a6 0x20c19c865d130a 0x1bcc454896d0416 0x16b41f3848f121e)) (q (w 0x1f143e684a90816 0x1f1c26081110f9e 0x1bcc45482408477 0x102c11d87db121e) (w 0x14c3ea87d90952 0xa7414c8b788477 0x115c3e2876d0f9a 0x1f043ec88bd0c9a))) (q (q (w 0x102c48780530612 0x230a19cc7c30f96 0x1f0c19c88cd0b16 0xce620580530fb2) (w 0x26404188b116fd 0x193419c874b0f86 0x102c3e588bd00a6 0x1f3c3e2876d0f9a)) (q (w 0xf4c1e68a2a8133 0x29fc4c383550cba 0x1f343ea87c70476 0x130408887cf0f8a) (w 0x102c48780990862 0x8ec53f811a8673 0x1f3c19c80830f8e 0x14e02980990862))))) (q (q (q (q (w 0x172c2c083090d81 0x14c260847105f6 0x22dc125856a8133 0x3a611280e90a8a) (w 0x17dc07489c90149 0x5433089850da6 0x30e41d081a108ae 0x1bcc4f1896d121e)) (q (w 0x1f1a052c87912fe 0x1f0405287cb1276 0x10b42c380c90132 0x1f342058083181a) (w 0x1f6c19783290f8a 0x29c43e3409980a6 0x2c142448987014b 0xf4c1e685410912))) (q (q (w 0x4443e287cd0cba 0x26421880530982 0x278c205890f0fb6 0x11c455f40e98de6) (w 0x9da08dc0530982 0xfb422b89e30866 0x1f344c3890f0de6 0x35a405287d30f8a)) (q (w 0x1f52052c7a3091e 0x32843618c07177a 0x1f6c05284710a32 0x3a43e5811b0b0e) (w 0x14c26087db0816 0x25643ea40998132 0x1f3c3ed809905f6 0x14c19783290982)))) (q (q (q (w 0x1f2c08287c68133 0x2643d1840b0dd6 0x4d2052c3070133 0xcdc22f83f316de) (w 0xd9449d838f0fb6 0x1f143b687cd0f8e 0x14c05287c10e96 0x25fc379896d121e)) (q (w 0x3a6205808310f2 0x1d2c0748a6d0f95 0x3202074c0a50f82 0x16fc3a540a5814a) (w 0xe3a082c87912fe 0x4143e3836518ba 0x3a405287cb08d6 0x26418780530982))) (q (q (w 0x26607587aa80a7 0x1b22052c24f046d 0x278c37940e9855a 0x46e1eb83c0820b) (w 0x1f541db8bfd13e1 0x1a020d0c7ef0e7a 0x2bcc2154225933a 0x2d2c12c822e8477)) (q (w 0x83e107820d1c1a 0x305a125c3a100b5 0x29141374259851e 0x20bc38f42778f96) (w 0x257419643398fb6 0x2a544064355878a 0x25f4340439d9362 0x964490894e874b)))))) (q (q (q (q (q (w 0x102c22083588783 0xf766e387a0879b 0x1d4345803711a9 0x5f4151442b8032) (w 0x75c4a4824703f2 0x32437a80b1025e 0xe421580c30a5e 0x1d143ac82610eba)) (q (w 0x1d469180810032 0x67c5c240c38e9e 0x7e400b833b03ae 0x252412383f503ee) (w 0x1bd4058812f12da 0x1d143ac83990de6 0x22c3aa84a90e9e 0xdc06188d90102))) (q (q (w 0x1d400c8d230d16 0x25b447983f4802f 0xe6404580170de6 0x5c1ca40378eaa) (w 0xe3a00bc03707fa 0xde449847911be 0x5c061c08b1311 0x5d60ba8878802f)) (q (w 0x5c03a8685018d 0x5f64228888802f 0xa8e1ce89b10fb9 0x122c37982211959) (w 0x3e00786950ee6 0x348a1cec56d13e9 0xe5403a808b1312 0x1521fac01707fa)))) (q (q (q (w 0xff41fa83950032 0xff441043f5802e 0xfd44d5801707ea 0xc3400bc01707fa) (w 0x31634280c487eb 0x1c02215c3f500ea 0xff4049876f051a 0x53c21580bb07f2)) (q (w 0x5c03a80b10506 0xff41ca409387ea 0x24c00b80751322 0x24e1fa8075018a) (w 0x5c05d80750d51 0x1d443f8b7c8177 0xce440640c59126 0xa0c0a78add018a))) (q (q (w 0xe64045826f04ee 0x3143ed42779386 0x2c456e8283029e 0xe6413b87c30f96) (w 0x124c0e886f30bda 0xfe431d801707ea 0xd7405d837306ea 0x290a049c42b0126)) (q (w 0x2bc0418175066e 0xe641fa80170126 0x5141c940938116 0x1d3a00bc093002e) (w 0x5c1ff40939376 0x3161e380308177 0x2ada0a2c4dd1229 0xdac54841759126))))) (q (q (q (q (w 0x224c19a4277865e 0xce644988b0866b 0x29721e3c89312ed 0x224c4b143f59126) (w 0x2e449800a87f3 0x27e2003c893000d 0x224c5e4442b9126 0x10ce4498c70885b)) (q (w 0xf9a223c893178d 0x224c53b43e79126 0x11e64498c5288e3 0x22d2260c89318fd) (w 0x224c5f144c39126 0x14e6449878c8a6f 0x342a2c5c89314a5 0x224c67945af9126))) (q (q (w 0x17de4498cfc8b7b 0x2d522fec8931531 0x224c55146159126 0x18c6449891c8c53) (w 0x353a31ec8931639 0x224c6c746959126 0x1b4e4498ac28d83 0x43a380c8931cb9)) (q (w 0x224c74e410f9126 0x1e3644988dc8e77 0x1012034c89300d1 0x224c32244059126) (w 0x1e8e4498e308c8b 0x38b23d8c8930f61 0x224c69e47cf9126 0x1fc644987f08fc7)))) (q (q (q (w 0x281a410c89312b5 0x224c5ec482f9126 0x7be44981ee907b 0x2562422c89315e1) (w 0x224c3da48719126 0x21fe4498b9a8f6b 0x3213cc89304f1 0x224c586400d9126)) (q (w 0xaae44982aa9163 0x2fa20e7c893039d 0x224c13a48b59126 0x105e449841684eb) (w 0x29fa117c893045d 0x224c29d48cb9126 0x194e44986528a77 0x15da1a2c8930689))) (q (q (w 0x224c40d45779126 0x190e44986429037 0x18aa42fc89310bd 0x224c1cd462b9126) (w 0xee449803a8737 0x83a026c8930099 0x25421f420f9126 0x224e0508988887f)) (q (w 0x2846cd48d58106 0x1324262875c91bb 0x23340bc8337095e 0x1bf414a843f0826) (w 0x21e433b85d10c6e 0xa562c3875518ce 0x2c2209c3f70b9d 0x2144408443f84ce))))))) (q (q (q (q (q (q (w 0x237e18287c4895f 0x246e4c487f7087e 0x7e248ec97f10f1 0x177447f87df1236) (w 0x2040dd83ec8bbb 0x23fe3ef83250642 0x246e0508dfd1591 0xc1c3a885dd0101)) (q (w 0x10cc31d45dd8612 0x1d42491cd111243 0x19dc56480a1061e 0xc9411085470d96) (w 0xc3c47f493b8646 0xadc60b49598bba 0x256e3fb8b090dc6 0x13445a18a1b103d))) (q (q (w 0x256c141828f103a 0x19e432b88e50c6e 0x25643a880a11592 0x23fc3ef87f71276) (w 0x1824409493b8bba 0xc8c190833919e2 0x188438549598c76 0x1f7c49d881112b2)) (q (w 0x18863fb880f0bba 0x204431083db0ea1 0x203c2ee88ff1276 0x12445e1827487b7) (w 0xc8c1928a508bbb 0xc8c190834e8c43 0xdc446c84ae869f 0xf6c40b8323063e)))) (q (q (q (w 0xcd41ef8652895f 0x12444cc8c13165a 0x12be257880e8ca7 0xf9c40f8459007d) (w 0x338420583230642 0x246c40883470c76 0x12bc40983db102e 0xc243a844af901e)) (q (w 0x1174397491b895e 0x274c48b81291026 0xcd411a806d00ee 0x7840ba8b21103e) (w 0x6c40b8817303be 0x23b435d80791a02 0x1f7c24882610642 0xf6c40b830f1236))) (q (q (w 0x284a036c4af0ea2 0x2c8429c84d51396 0x1de28b85130922 0xecc40984590f79) (w 0x5b42bb8c5f0a3a 0x9d41708a0500ee 0x142c2898515103e 0xc8418787f700da)) (q (w 0x12bc3a882610646 0x1f7c1ed88170922 0x344455e406d9236 0x1de31d851307ce) (w 0x1b403cc1050c41 0x1b418487de80db 0x11e2036c4af0ea2 0xee41b888d314ae))))) (q (q (q (q (w 0x204418787ae820b 0x1cbc082880e8253 0x195c1a787911026 0x1d4443c85d116d2) (w 0xc1c3ef87f7061e 0x1f7a03cc0790252 0x12da03cc079060e 0x60418f83251936)) (q (w 0x205403c81058f52 0x41440a407980da 0x15bc19a410580da 0x41618381048253) (w 0x884281850b0d89 0x16942ad856f092a 0x704559869483bf 0x16a426d833503be))) (q (q (w 0xa0c036832505c2 0x130408287df00f2 0x250c3d8881f0fee 0x207414787f6820b) (w 0x1fda082c079020a 0x1e4082870b051a 0x14541b3871680f3 0x1ea203cc80f00f2)) (q (w 0xc9418f8079136e 0x13c203cc06d102a 0x1a7c35a84b1141e 0xc8418f86f30dea) (w 0x205c0368815064a 0x1304158406d80f2 0xfdc4628b4280f3 0x20bc41e880909b2)))) (q (q (q (w 0x41617c82f5058a 0x1c920efc18d0d1d 0x1b440c41e18922 0x162c5fd86f680db) (w 0xd3a11ac3b906e2 0xefc5424225844a 0x312c53e432597d6 0x1176304875087b7)) (q (w 0x12be036830b0f89 0xc8c18f8a1907dd 0x147603688de863f 0x1b43e2830511fd) (w 0x23fc0f088168c43 0x1aee03687c50616 0x240a232c465088d 0x1b16407837311c2))) (q (q (w 0x1c2c14f84f91155 0xce4325881d0312 0x1624205843307ce 0xdc4329837706d6) (w 0x1fdc40c86c50772 0xa7e46d806d0f8a 0x1b43e28087101d 0x332c62d43e78772)) (q (w 0x20ec2c4837b0812 0xf9c32586df0172 0x1b43e288db053e 0xa7e36283b91032) (w 0x102c3ef8a2d0e5d 0x2a6c087810701ea 0x115403687c50fee 0x17f4235810a86f7)))))) (q (q (q (q (q (w 0x192c05f8629060a 0x1b141dc806d0f8a 0xc3414f837b053e 0x1f1205fc06d0f8a) (w 0xe214fc06d061a 0x103c18f437b9a5e 0x34ea18fc0bf1022 0xf9e3358a87155a)) (q (w 0xdc435d8ced0e4a 0x2fc47f8817101e 0x1f14182830b1032 0x2fe18f881d00da) (w 0xc7e50285dd0c85 0x2e1c41781ab1685 0xa9e26882a715e6 0x15b40138c610865))) (q (q (w 0x10e20580428b13 0x14743ef830d08b9 0x1b43e283230642 0x1ea205fc0bf1026) (w 0x1c944094321895e 0x23fc1a78817101e 0x267418583050fbe 0x1d4405f84950d02)) (q (w 0x2fe03687c5053e 0x89614f82250ea1 0x1cbc06b8cb90da5 0x30544bf8a41026a) (w 0x2fc3fb829f0ea2 0x1f7c112881306e2 0x1b43e28305101e 0x1b4310881680db)))) (q (q (q (w 0x3192036c32103e2 0xa5c32c8c390ab6 0x13a43bb83ec817f 0xa7e2be8334844b) (w 0xcd2190c36b0669 0x31ac0854323875a 0xeb42c5410b88a2 0x13c4f4434f866a)) (q (w 0x12be1b8890288bb 0x138627089b51685 0x15a228ec11f0fb5 0x17a22bc06d08ae) (w 0x140f580b98172 0x2ae458282748ad3 0x9d43c446218922 0xa3c4664643866a))) (q (q (w 0x27ec3ed880d0c97 0x1f2a01fc03f08b2 0xfc42987fd0c96 0x130c28a8a1d06ba) (w 0x9201fc8af0992 0xb1c44e464b8b32 0x130c01f85130b96 0xe641dc80c50c96)) (q (w 0x1a3c20489550326 0x2b4c13a899f115e 0x155c44b88e30816 0xc0028c2b069a) (w 0x61c34a403f8922 0x12ec488876b1a02 0xca40f3876a818b 0x1a5426a882c830f))))) (q (q (q (q (w 0x8b40628a13030e 0x2bb424285590812 0xdbc3d3815d077a 0x255428c8a1d06ce) (w 0x263c31086430652 0xfe2062c03f0922 0x124400483bd17ee 0x220455587ee830f)) (q (w 0x64e44188070faa 0x9d432183af0805 0xfe628a882c83cf 0x57401e8a1d18ee) (w 0x79c4aa803f030e 0xfe4280403d8922 0x79c518836f133e 0x5ac57241878922))) (q (q (w 0x284c1168207032a 0x2bb424284270ab2 0xf40c3815d077a 0x12440f38955007e) (w 0x47c3e3403d818a 0x1bd44a481f91aee 0x1f5408f8880818b 0x6566708338830f)) (q (w 0x2e5a0f3c0a109d9 0x15d456f4047808e 0x11c45842078aee 0x8b61a6868e808f) (w 0xcc64e183310e31 0x201a1fcc9610dd9 0x7c11644099336 0x2474442401f807e)))) (q (q (q (w 0x8b61848760807f 0x1efa213ca9d10dd 0x1aa2242c63b084a 0x1d82083c1070212) (w 0x220207fc0ff1906 0x115420584210b82 0x4241d3882c8213 0x15542ad83df066a)) (q (w 0x18a405680730e32 0xefc07f844f154a 0x25c410b80d080e7 0x38f41f684890ab2) (w 0x2a1418788770102 0xd74403882d0fde 0x3461df80ff08a6 0x1d84084c0a1007d))) (q (q (w 0x1cc41f80d10977 0x32a44a740d18faa 0x253a261c76108aa 0x3a9444145579176) (w 0x170675283b68aef 0x1f5440381930782 0x22044a786970cae 0xefc07f844f08aa)) (q (w 0x3443ea8073107e 0x156c1d285b880e7 0x8c4403855505c2 0x3463f78883077e) (w 0x3444048e85121d 0x3fc087844f08aa 0x1ce1df80730462 0x270c16b82d90811)))))))) (q (q (q (q (q (q (q (w 0xc1c24884ff0102 0x1447c8559060a 0x3fc1df845300e6 0x42441f40d18012) (w 0x2a9418287d50c56 0x1564068849314f2 0x2403988f9077e 0x61c3b080ff000a)) (q (w 0x1cc1848073060a 0x1ab42664073900e 0x16446d6829301a3 0x43e3d6873c8213) (w 0x240c9ca3f11a1 0xa4e07f807b000a 0x9c46c481850bcd 0x5bc03680a11612))) (q (q (w 0x2042a1830f0ec2 0x6fc0db86c70bda 0x122c34086f31c7a 0x1e4c02e886f0552) (w 0x2a1443b87ef042e 0x114c1ae883f00e6 0xeda0dfc0ff00f6 0x38f40cb89e70aee)) (q (w 0x1fbc403830b0102 0x201a1d2ca8510ee 0x65c2e0888305c2 0x2202204c8770fde) (w 0x20fc23c8bdb0986 0x130c08787608987 0x1d84050844f0fde 0x43e41f83a50faa)))) (q (q (q (w 0x1be44038b0b0625 0x220c75285270b82 0xc3c3b080a1021e 0x29411b84090102) (w 0x85c0df83a50faa 0x3fc4168a85091e 0xa4c41f807300f6 0x1f544df876080f7)) (q (w 0x3a02087c309107e 0x1b3428282e50be6 0x151c39e85811106 0x12243698335078e) (w 0x1fbc0048e51139e 0x110c1da839900e6 0x223443b41bf81fe 0x1fbc11081bf046f))) (q (q (w 0x346a149c08100e6 0x1cc542848f000a 0xc4e07f8453071a 0x131c0bc8a0d01a5) (w 0x114c040838d0626 0x1bd44a4848f10ee 0x34e03980ff150a 0x16bc23c80d51105)) (q (w 0x3fc22780d314de 0x173444140d38fde 0xd7427a850b0b62 0xa4c14b84510ab6) (w 0xb6435a80d30732 0x38f40cb85690dea 0x88407f8877091e 0x34e04080730fde))))) (q (q (q (q (w 0xdc454288d9037d 0x88407f80d31b6e 0x2e62069c0730fde 0x1bc1cc80a11bba) (w 0xc3c3b083bb107e 0x39cc5cc406f80ea 0xa0c59a4075907e 0xe6403a806f01ab)) (q (w 0x20fc18787610142 0x2cec39e406f8776 0x1fbc110806e80eb 0xc1c18587d500e6) (w 0x1d8462a85d080df 0xc2403781bf8102 0x47608e8ac08527 0x270c7288e3d1379))) (q (q (w 0xc343ea80d3092a 0xa4c03780810012 0x8dc04040d380e6 0x32fc06980548627) (w 0x1bc00480050626 0x202037c2930fde 0x2a140408e3d0a5e 0xc3c069c0ff00de)) (q (w 0xa4c045803e8527 0xa3404885d6807f 0x1f403f8719071b 0x1fbc0398807007e) (w 0x220c03d82930ec2 0x8f407f806f1d4a 0x17f201fc0d302de 0xc1c01f407b815a)))) (q (q (q (w 0xfc182810e81a7 0x2d7c403410f90f2 0x22f432687d505b2 0x71419b83f50e32) (w 0x7ac43780811386 0x123c002830501a6 0x2a94542887700e6 0x43c03780ff007e)) (q (w 0x5bc0c982d682df 0x21bc24583ed0362 0xd74069810f03d6 0x123c01f830508a6) (w 0x140378a8510ee 0x20b403980ff0012 0x11f449b8ae8807f 0x1ce0c7880680df))) (q (q (w 0x33c05283870981 0x346a03ec07f00fa 0x2a74437849111ee 0x1f5400480050626) (w 0x1f2052c0810fde 0xa0c58581250236 0x1fc18c831b05b2 0x22f43268b130e7a)) (q (w 0xc240a387ef014a 0x1f60548807007e 0x121c14282eb1c1d 0x1a3418d8319174a) (w 0x1b442e87930c9a 0x52439e88eb117a 0x1f54403803f00fa 0xc241db407d907e)))))) (q (q (q (q (q (w 0x29640381490632 0x19340528057028d 0x1403e8057917a 0x1f618780a90012) (w 0x2a4004800500ad 0x27942134057861e 0x2963ea80810152 0x52409183890b89)) (q (w 0x220c22a88eb00fe 0x16541ac84870ab6 0x194432a88a90d26 0x10944408b0b0636) (w 0x15c052840b0672 0xfc427807d061e 0x226c02bc30d100e 0xd744858b9280fb))) (q (q (w 0x9440d88e3d0dce 0x35c427860f117a 0x2043f782e5007e 0x102c06e874680ff) (w 0x1cf401f87ef109e 0x2284403883f0faa 0x1407e8807076e 0xc3402b80ed00fa)) (q (w 0x2f441d081a0814b 0x1fc1e088831102 0x213c1878807076e 0x1407e80d7007e) (w 0x2943ea80ed0e7a 0x15e03e830d00ae 0x1c6203ec0b70079 0xc343ea805700e6)))) (q (q (q (w 0x1b4433808080af 0x4e203fc30b00e7 0x22943b040a58142 0x29441f40a980ae) (w 0xd641228456814b 0x22a43468595090e 0x1b8c4b986050c02 0x33e0568402816f)) (q (w 0x179a069c06d13b1 0x1b432e40dd80da 0x3f6036866081db 0x198a07fc06d1309) (w 0x1b42ef410f80da 0x48e03685e28237 0x159a092c06d07a1 0x1b4070416f80da))) (q (q (w 0x64e03683a281c3 0x8620d0c06d1775 0x1b450441eb80da 0x8f60368af68433) (w 0x2fca122c06d1b4d 0x1b4554425180da 0xb960368ba28527 0x313a175c06d1c51)) (q (w 0x1b447e430f80da 0xe1e03688668627 0x2f9a000c06d0001 0x2284403406d80da) (w 0xe2616c82fb11d6 0x220c1c48c3d0835 0x17421c4c6eb0862 0x1f5404089c30f66))))) (q (q (q (q (w 0x11543ca84868747 0xee4314844f0116 0x121a1d2cb270816 0x17ec34680cb0226) (w 0x223c51786050c02 0x20b2065c28d0122 0x32c38c80b31542 0xe9406b80fb0e7a)) (q (w 0x1f54593840b100e 0x32e11683b9060a 0x41c3548eab08a5 0x32e01f83b90196) (w 0x116456e84eb0249 0x161c1c4839d1106 0x12240e38877030e 0x25f434f89c3096e))) (q (q (w 0xc1c34086f30102 0xc1443783350faa 0x201c42e863b067a 0x20b419b80cb109e) (w 0x100c2038399075e 0xe241828992820f 0x32c42781070816 0x41e4f580808197)) (q (w 0xffc2ac83371c31 0x1c641388425042e 0xa3458585ed0d3e 0x2041d189c30de6) (w 0x22c403886f060e 0xc143ea80cb002e 0x201c21281868227 0x71e089863b060a)))) (q (q (q (w 0x1a7456a85991101 0x9bc2aa81790ab6 0x1bcc32c85ed042e 0x1c64146863b0816) (w 0x5c0458807038e 0x44c18287d50196 0x44e02586a88197 0x1c646180710cb1)) (q (w 0x5da065c0cb1059 0x4b406d41c78566 0x8b601985e081b7 0x1f7439681bb1515) (w 0xa8c09788050e9e 0x2e242de833f10fe 0xe3c44a830d060a 0x12c04084530766))) (q (q (w 0x1cb2183c3730726 0xe263a787dd0bde 0xe7639b8723070d 0xe8e3f38771070d) (w 0x1c821cec39d1676 0xe743a683a58a66 0x1d9a1c4c0810712 0xebe3a6839d9b8e)) (q (w 0x4d41dace090631 0x25fc32b8623076f 0xe8c1e8c8790ba2 0x20418283af07eb) (w 0xebc02c8528875f 0xc1c1f5838908da 0xc1c783930096 0x1144481830d060a))))))) (q (q (q (q (q (q (w 0x12c0df430786e6 0x8b418683070bc2 0xe1c047874c837f 0x1f9c3ee83730102) (w 0x23e1b98bb90ee2 0x8b61b98bb91165 0xd1c57d83ad006d 0x1d7c4d6808b1382)) (q (w 0xb841c980330092 0x24116887d100a 0xde0478373037e 0xda047c3471505) (w 0xde0df808f092e 0xf94116c8e11381 0xc1e0df83730012 0x1324258812f0eed))) (q (q (w 0x114415189cd0a52 0x1a7c480813510fe 0x1744379897f0c46 0xcc024804b10f2) (w 0xc1c0bb8a57037e 0xe3c19b8373006e 0x21fa019c3730bc2 0xca01bc37314ae)) (q (w 0x23c1164033860a 0x240198c77092a 0x1fba019c1bf06e6 0x1243b0880700ea) (w 0x2702019c5e10066 0x6fc1b98009006e 0xce182803301f2 0x2704199873b071d)))) (q (q (q (w 0xcc0df83730012 0x17e43e1403391c2 0xa8c09740378fba 0x1fb4555887a8097) (w 0x1d643e87d3100a 0x1d2c047ca9d0eb9 0x188c4e181f881f3 0x3aa404081bf8ba2)) (q (w 0x8e416b422d8066 0xe0c108817103ca 0x8b433f89530f32 0xcf42098335070a) (w 0x236424a8c771506 0x204019800308a2 0x240c2f080351d52 0x19fa0f2c3ad06e6))) (q (q (w 0x7944968a8511b2 0x3aa4040803306e6 0x187c27e8b0283cb 0xfac2e789a1019a) (w 0xc06380830b7a 0x27042f080490066 0x114c1eb81e50012 0x31e1b9845108da)) (q (w 0x1f5405089c30c59 0x52c063838e819b 0x11442f0804908da 0x25e448740c786e6) (w 0x2bf419b898310a2 0x79404180cd071e 0x11441eb84550732 0xcc1b98453018e))))) (q (q (q (q (w 0x1f52066cea90102 0xe1453d897905aa 0xcfc42883350fb6 0x20c066838f066e) (w 0x11541cc81e50066 0xdcc229845107ae 0x2fe41a940cd818e 0x1d941c7850b1092)) (q (w 0x1b9c2078761024a 0x1d643b388bd14f6 0x12400180c7019a 0x270401980830bc2) (w 0x114422a81e50012 0xcdc10a40c786e6 0x1d2c3ae8181071e 0x25ec4a740cd8102))) (q (q (w 0xfac2d087d912f2 0x20c1c7811d066e 0x15241c288cb019a 0x14145c48c770912) (w 0x114422a80c7006a 0x244e084530732 0x3aa42f0804903ca 0x238400183730066)) (q (w 0xc6db8e6c8007 0xce635800302c2 0xe6a01ac3b9089d 0x326c64840c795da) (w 0x14545a48360819b 0x79648488788297 0x8561478b410b29 0x1fd2116c20f15e5)))) (q (q (q (w 0x20211cc85514da 0xa742f24307861e 0x2f0409780b105da 0x1bd21a9c8bd0c9a) (w 0xa415f43619296 0x99409c4373857a 0x2f742714385916e 0xdc401943899342)) (q (w 0x292a1f5cd2f075f 0x34ec0f144098922 0x109e22c86748837 0x59e160893302cd) (w 0x1f520e4c1c91c01 0x172c65b42c1824e 0x12b42a1444388aa 0x50418d87f888a7))) (q (q (w 0x125e6e387e088af 0x11543f444ad9066 0x130e18786968963 0x138e3fe80e70fb9) (w 0x174a053c123014d 0xeec6eb412388b2 0xd0620e834089eb 0x37e227ec49118bd)) (q (w 0x310c2a14529884a 0xd0c19a456793fa 0x5840af8b208ad3 0xeec07a844c8aef) (w 0x1136205863a81eb 0xcd22c0ca8d0669 0x2b4430459987ae 0x16e619e83348b63)))))) (q (q (q (q (q (w 0x16f614189150e31 0xed22e0c5191269 0x174431188bd0c9a 0x4e46208966876b) (w 0x173e22a894e8b9b 0x23c22efc0d70425 0x9bc1ff8283066e 0x2b722f0c08b002e)) (q (w 0xac1f645e39976 0x83404040298052 0x268426b83c68057 0x1abc040420d804e) (w 0x17be04688528bcf 0x1d3a258c4b1121d 0x124402345fb8dc2 0x25b410a83f08bfb))) (q (q (w 0x4d210ac8a90bda 0xecc5e943f18052 0x1f9421387f48c43 0x4a61b38128884f) (w 0x218c4b682150bdd 0x11cc3fe45ef92da 0x2844b785ef10a6 0x22fc4ee41c7838e)) (q (w 0x74a239c4c90b2e 0x47c3b241d38142 0x17be05087c68b2f 0x7d2315cc110f8d) (w 0x31f2316c15502a6 0x1baa321c0831126 0xa3c46e464b881e 0x19463e5873510a6)))) (q (q (q (w 0x155e22c85571931 0x349205bc28f016d 0x2dd232ac57505fa 0xa3c0f3465d88da) (w 0x198617089ba83cf 0x1852331cc110fb1 0x185621484c10a32 0x304233fc5ef1311)) (q (w 0x19843b3469797ca 0x1abe1ce874e8cc3 0x21922cbc5970e9d 0x5b4108449b8936) (w 0x120469a8d250afe 0x1206634816d8a26 0x1f2a2bfcdc710a9 0xc2c18346b5823e))) (q (q (w 0x1aee4218924860f 0x1aea362c11f0f81 0x1cc3f985d10cae 0x1a82039c7710fce) (w 0x202c3ec888905c2 0x211c3c1807e8d77 0x1b8653687e08dbf 0x1dc4376c3870fb9)) (q (w 0xc2c53680810fce 0x30bc2fb88d88def 0x190c03bc63b00ee 0x1bdc2e8865708ae) (w 0x123c33486428df3 0x1b8637b86f90dc2 0x1bde0968adb1149 0x192420a81db0479))))) (q (q (q (q (w 0x1fd42ae86eb0246 0x1a044be8a6d0fe6 0x1bb2091c4e90dc2 0x1b1c2ce8eb314da) (w 0x26940bb83a10d02 0x48c247830b0102 0x20ca091c12d0dee 0x1f8441887c71556)) (q (w 0x22e43fa423d8ff2 0x29b4324c7f30d66 0x8f4321863b0816 0x1b8409185d10cae) (w 0x150460086cc8247 0x14da321c55b05b2 0x1b8628985cb14ea 0x1bb64028a1110f9))) (q (q (w 0x20ac3f0830b120d 0xd6a37cc1230bfa 0x21c40bb835b84fe 0xe5c16c80a108de) (w 0x1f1c0a0877f1bb2 0x1f843fc81230df2 0xe5e26a8c048283 0x11be2ed8b750d91)) (q (w 0x254456683990d31 0x11bc06d8a6b0e56 0x102c1558347072e 0x147c36143978c76) (w 0x5cc3348d3b001a 0xe5c18887c1134e 0xd1c15585dd0e06 0x504091812d0c76)))) (q (q (q (w 0xc2c1d18080872f 0x14dc38189948bb7 0x19a44a2846e8cd3 0x176c18887c10966) (w 0x4b43ee87f3072e 0x2dc20a0c1410246 0x29b40a043978a9a 0xe5410286da8283)) (q (w 0x81631d83470bba 0x1f843fc8a111065 0x2ebc20d446f8282 0x124400483750452) (w 0xcfc26988ae8453 0x10dc11889d7066a 0x2f0c13a863b0452 0x8a62488b111502))) (q (q (w 0x1f721bace8706b1 0x12ce3f3877100fe 0xc2c04088ef0dd9 0x50423782290966) (w 0x1acc1e642298246 0x2d621e6c7dd0fea 0x2bec4ce80ad1c22 0x18244e483990c06)) (q (w 0x311c1b4835d00a2 0x18ec1d588d9072a 0x18ec2ee83cd068e 0x8a423781410246) (w 0x1acc2208374815b 0x8a40a087dd0fea 0x5f405b87da86eb 0x39c1f4888910d2))))))))) (q (q (q (q (q (q (q (q (w 0x20342ab880a816f 0x5dc0a080b70f86 0x48c05683750452 0x2b6114812d0622) (w 0x2de26381791419 0x48e05686df0ff9 0x5da0a0c4550de1 0x208c03b81c71816)) (q (w 0x2b409187cb0fca 0x102c0bc847280ef 0x71e31d8a6119d6 0x71c0bb83f91611) (w 0xa3c4118077091e 0x1f2c11087fd10a6 0x1de05687e50246 0x175c161844d1069))) (q (q (w 0x208c03b885505c2 0x48c3e5828f0fca 0x1de05687fd10a6 0x19a45ba89451c89) (w 0xc4410281770ca2 0x1f94411812d02e6 0x2b409187cb0ffa 0x14fc42a407780ee)) (q (w 0x48c3e5828f00ee 0x2b43f287fd10a6 0x2b66e3883280ef 0x1f62091c2510bc9) (w 0x816432879b0626 0x8a6205863b1d0d 0x102c207863b02ed 0xdd653685da8587)))) (q (q (q (w 0x1de1ba8077109d 0x1ad442942e785ce 0xeae53687fc86eb 0x44a173ca6d05cd) (w 0xb9c1ba405180a2 0x20203bcb2500ee 0x1f84089c30b07a2 0xa8c23086f085cf)) (q (w 0x1d6a1bac7f50e56 0x371c28e43cd85ce 0x1106089807287f3 0x1a22226c67f02ed) (w 0xfac22a84790546 0x11ce23c83ea88df 0xfd618583f50101 0x28403784730e81))) (q (q (w 0x1f64677822102ee 0xdc465c83f50fe6 0x2f2a037c3cd00ee 0x28410a8b030c0a) (w 0x8a43e08cef02ee 0xf1c1f5422986e2 0xa3c06b89728967 0xa8c3ed86d30442)) (q (w 0xf043ed44c785c2 0xf06263840f0d12 0xf04263c45507d5 0x8a467784b302ee) (w 0x1dc1b88cb907ea 0x472037c06f079a 0x28410a411d8732 0x2d1c192815c842b))))) (q (q (q (q (w 0x1bc2488b890e4a 0x1dc1e683710006 0x8a6289896a80df 0x36da192c06f0ff1) (w 0x5dc217840f187a 0xc94001880b19de 0x120a1e0c06f00ee 0x28458180d711ae)) (q (w 0x1f0c6778177081e 0xdc4037880b0782 0x210a037c077064a 0x8143f9432586f2) (w 0xecc5f58408840b 0xca1bcc491122e 0x2fc474343b388f2 0x1fcc1ba890f078e))) (q (q (w 0x44c1bac455091e 0x4ba1e0c06f00ee 0xf061e087ef1852 0x253c4bc80bd0e81) (w 0x21e4346897f121e 0x1f6a05ec177117a 0x36435086bb0de2 0x17446ec85f3119e)) (q (w 0x2fc41e6c3c70546 0x1bc2478375017a 0xdd61e0807708aa 0xf32061c0c3080d) (w 0x121c20580c30686 0x1fbc45e80bd0d1a 0x115403b83c106ea 0x30e4a787f2817b)))) (q (q (q (w 0x30c4a78a0d10f5 0x22f42e8868d0c46 0x5dc48981790102 0x123c5f884d31842) (w 0xdd674386488187 0x253c1e0c8930fb1 0x5dc1e6c8bd0d1a 0x1bc2478bf10186)) (q (w 0x2b3c2118c088187 0x11ec0bb44098686 0x102645e868d0812 0x102445e864d0479) (w 0x2f423684790186 0x172205ec45500ee 0x2ba2061c3d91896 0x1fcc3ec87410442))) (q (q (w 0x251c1918ae2847b 0x812191c48f17e2 0xfe4362440985ce 0x2f403b83230812) (w 0x29ca191c06f05ce 0x30e4a38ae30186 0x30c20483f906e9 0x1bc03b82e70646)) (q (w 0xf443f740bd817a 0x1d6c05e830b0102 0x1cb430c880c817b 0x5dc5f88479078e) (w 0x30e3ee8455129e 0xc1a05ec0bd0ff1 0xc1e2e8879b10ca 0x1b5a191cdc71111)))))) (q (q (q (q (q (w 0x9c45a3808b00be 0x298426a817904a6 0x17e3ec800319d6 0x5da129c1b70579) (w 0x17b402f83759822 0x21e4379822112fe 0x1dc3f983070fb2 0x56a02fc06f091e)) (q (w 0x2a040018a610172 0x10266e3887c8173 0x71a211c6a713a1 0x11ee31d8053051e) (w 0x1724306855b0845 0x1db424d82d905ba 0x12a40978299053a 0x11543f488bd0db2))) (q (q (w 0x85445e868d129e 0x123c23d8177081e 0x9043ed44238de6 0x253c20782150846) (w 0x1b6434686f30952 0x123c23d8177117a 0x1bc02f83f50d8a 0x8543ea405f817a)) (q (w 0xfd41e086f3081e 0x123c02f87bf02ee 0x2ec202fc0bd00de 0x162c06b835d1cde) (w 0x8561cc81bb0b5e 0xe6410a8c8b0b65 0x2dc19b833f07de 0x19dc534890f0186)))) (q (q (q (w 0x1a0420786230d1a 0x5dc2e888bd10f2 0x148c54080b9127e 0x20143ee8003091e) (w 0x53c6788338816f 0x23941ba863b038e 0x1bc24780770ba2 0x1f0c40587dd017a)) (q (w 0x1dc05e80b700be 0x201c02f806f1016 0x399457d405f80be 0x2de00183b90172) (w 0x5e427b86b11419 0x134c65c84c506ba 0xe143c840b9867e 0x22f432680d905be))) (q (q (w 0x30e1838204817b 0x4e422a80d70069 0x102c57d808b121e 0x11f20e3c63b0772) (w 0x1d8a102c0a11132 0x8210ac15f02c2 0xa3c3e34241823e 0x103c48784550fd2)) (q (w 0x30c173824102ee 0x2292183c07700be 0x27c122876d0342 0x126c4c4851d0142) (w 0xb9c1e688bd0db2 0xc1c0618177081e 0x17c03b87e10482 0x5da120c2e70186))))) (q (q (q (q (w 0x12242a942458c52 0xdd63c78386860f 0x12c21c2c5df0271 0x18ec010840b051e) (w 0x14842ba8d2a8783 0x251463485cb0b92 0x103c4a784b108aa 0x193434683c102ee)) (q (w 0x30c0968311117a 0x1dc02f83f50482 0x2bec04580708783 0x841dc840b051e) (w 0xfe43e040718c76 0x5dc20783850142 0x1dc02f83c100e2 0x1c61fa82410186))) (q (q (w 0x1724394857310e1 0x5821e0c2d905be 0x9ba1e6cb5b0d0a 0x11540bc84871182) (w 0xf345b580350d3a 0x102c1478afb0116 0xe6c31d80210772 0x1c43ea43cd8006)) (q (w 0x103c1c2407187ea 0x1c423dc0a10847 0xfd412083cd02ee 0x1c603b805f0186) (w 0x173c63540c38ff2 0x21e41f6869306ba 0x10bc0bb883b0912 0x6ec0618003016e)))) (q (q (q (w 0x1f7403b805f0a46 0x1c403788051016 0x71c23d8176816f 0x2dc3e1880b00be) (w 0x17e03b80c300e2 0x220a038c30b143d 0x25fc42640779b8e 0xc2c19340b790f2)) (q (w 0x2a2a061c05f092a 0x35c30741c785be 0x172c1ec82d91d4a 0x1ca42368229148e) (w 0x6c43f080c3038e 0x17c24a85131476 0x14cc39440c38dee 0x300c15d88a4838f))) (q (q (w 0x15042ad85c50a16 0x11b457183990a8e 0x1f443e98987038e 0x1bcc4f187e105ce) (w 0x17c37b89470186 0x47c3f940c3925e 0xc9c38d8a3a838f 0xd3a114c05f092a)) (q (w 0x29b4429424194ae 0x4b422084a08577 0xb7c08f82ba85bf 0x1c41f642bb80e6) (w 0x3ab4228407190f6 0xd7409a80d701b2 0x376216fc87912fe 0x8f4296846d1402))))))) (q (q (q (q (q (q (w 0x1c40db850b0fb2 0x29a416f83ed09e2 0x1a0434f89e30be6 0x21ec24586f30ba2) (w 0x17c432879b10e6 0x1e3c03f40718b5a 0x29a11ec7d310b6 0xf9401c8011022a)) (q (w 0x10041cc8aea814f 0x22c0538053130e 0x37c199873b026e 0x25fc45e80d701c6) (w 0x56437989e310f2 0xb7e4f48038814f 0x21e44bf80a70269 0xfbc154833a814f))) (q (q (w 0x17943338399036e 0x35c14981a1089e 0xa7404f88a508aa 0x126c25883850532) (w 0x29c0bb840f129e 0x22f436c868d02b2 0x29e11e88790cee 0x2cbc63580390edd)) (q (w 0x9040bb894f08aa 0xc4a380a706ba 0x29a408f88bd0d1a 0xaec038805f0d02) (w 0x1c6061822900e6 0x61a053c3990c15 0xb92038c07107ea 0x30e22c86eb082a)))) (q (q (q (w 0x1fca0c3c0710959 0x1b9c061423d8646 0x132c03640c3917a 0x142c12c85930ba6) (w 0xdec28087c10d66 0x157406187e506e2 0x1f9c3b887f50fd6 0x1b6432684e9092a)) (q (w 0x371c11c406d917a 0x8e41bd83f88473 0x1c402f823d00da 0xd243b9406d830e) (w 0xd4a0c3c00309ea 0x105410c423d8c4a 0x964324859305da 0x8f41138261051e))) (q (q (w 0x278c5e0854300ce 0x22f437986570db2 0x17542e8855d1456 0x1dc43f987f50fd6) (w 0x21a403f42278fce 0x89c44483f90f3e 0x8f602f807100da 0x6de0db850d09e5)) (q (w 0x1b41138dc70479 0x13ca036c05f00e2 0x1b541e782b50a22 0xb6c16e85eb0d7e) (w 0x4d2038c6f313c6 0x17ac36a83cf056e 0x21e44bf82db05ba 0x305a113c6f313c6))))) (q (q (q (q (w 0x2dea11ec50b190a 0x76c587424197de 0x1dd40a782410553 0x68c3408a690fba) (w 0x1b440186f30d3e 0x18e2120c24700be 0xae40eb81390246 0x68c2788c03005a)) (q (w 0xaa412386f30d3e 0x1dd412382410192 0x1a0453487dd0ffe 0x200c379869f0346) (w 0x138a064c05f00da 0x75e11280d7188a 0x243c2c6830b1869 0x114427142258fba))) (q (q (w 0xc2c01b424181ae 0x894123c4550482 0x2fbc278808106ba 0x1ddc3408a690fba) (w 0x60c0d042a9900a 0x20408780cd0c7e 0x243c11284150b1e 0x200c3ee87ff0eea)) (q (w 0x75c0a140cd900a 0xa6a087c7dd03b2 0x43c5878561043a 0x32415480cd08aa) (w 0x8a43bb88050346 0x200c40587dd0eea 0x17cc379869f101a 0x32602f806d0ba2)))) (q (q (q (w 0x1f7460182b90269 0x201443c897f1006 0x105407e86bc819b 0x6bc0d0c90f0a22) (w 0xb64066850b03b6 0x2eaa066c80d0ffe 0x3fc18587c304a2 0x1ffc3ba890f082a)) (q (w 0x2fbc04086f30bda 0x29a4278802d0fba 0x91c4018c030d02 0x2fbc278808106ba) (w 0x1ddc3408a690fba 0x11b4396402d900a 0x50c08784e301b2 0xf244b5410f8fba))) (q (q (w 0x1f7407380d908c6 0x19ec09a8455101a 0x43c0d085110d7a 0x1ffc066802d0a16) (w 0x17cc43c897f1016 0x201402f80c90ba2 0xb6036880d0452 0x1ff427185071315)) (q (w 0x140c1ae83710362 0x21e45b487dd0a02 0x1b401688068193 0x3a940538240805b) (w 0x138c06c872d08da 0x1bcc4f187dd01ae 0x113a053c68114d2 0x150c1cc82b70282)))))) (q (q (q (q (q (w 0x1bcc4f1855d1456 0x7a422740cd81ae 0x174c2db8455056e 0x1fe2087c0d70aba) (w 0x334087850b0192 0xb440587dd092a 0x1bcc4f188bd0dce 0x1ff409a805f00da)) (q (w 0xb42ae87ff0186 0x1b443c897f1016 0x19437840c989d2 0x33607182b700cb) (w 0x121c2c8845f0431 0x33409c808b1d42 0x1ffc3ba80390022 0x293c36c868d1006))) (q (q (w 0x87445e86e70aba 0x201461a83990fba 0x32414d87771456 0x1f74405802d0aba) (w 0x30c2016c05f00da 0x39c429811f0dbe 0xc2c331406d80e6 0x3241da80808193)) (q (w 0xd40bb887912fe 0x35c444874108da 0x210c01040c981b2 0xa4c61d85e4819b) (w 0x27c14c829d0eda 0x84c258849b0142 0x44c0668177081e 0x22f436c864d01ae)))) (q (q (q (w 0x1a1c21b409f805a 0x39345f0849300f6 0x1154233890f123e 0xd61dc8035154a) (w 0x84c050807f0fb5 0x35c01a817702fa 0x27c3a1879f10d2 0x1b403980c901b2)) (q (w 0x1cf201ac05f005a 0x2c2a03dc3b91d4a 0x230c1db80810616 0x253c24d80ed07a6) (w 0x10c403d8177081e 0x1b64346864d01b2 0x188c43c897f117a 0x35c03980c90ba2))) (q (q (w 0x220c01a802d00da 0x2841224035806a 0xd4452406d8116 0x1ee6168952806b) (w 0x263c1af833d0e01 0xd5c4a9407f8926 0x1ea04fc5131222 0x57c3b1407b8a26)) (q (w 0x20ec00183b9010e 0x15cc3398700810f 0x3262ac855102be 0x3362ac84e502bd) (w 0x162a06cc3b900f5 0x131c4a740e386d6 0x43e176812e81db 0x1164375840b0b99))))) (q (q (q (q (w 0xd46e380728227 0x1ce0a884b2806b 0x1ca0a0c7d71a75 0x1f2a039c3710a26) (w 0x2a3c19a40ef81de 0x5465ff81438672 0x196c6e485d908ed 0xee40048b4f0d0e)) (q (w 0x4cc06b8b028013 0x5f601a8b248267 0x1fe20d0c4590dc9 0x16465f41af806a) (w 0xd401681af00b3 0x21c1cd41af82fa 0x1f0c41d842e83af 0x5dc20783850142))) (q (q (w 0x202c3fc800303ae 0x17c249802d02fa 0xba016c035035e 0x13426087b904ba) (w 0xb6415185a91b7a 0x1454058812f0506 0x4b44888b8705aa 0x842017c02d09a2)) (q (w 0x2e1c57989cb0402 0xbc247813b006b 0xa8c450402f805a 0x145c3f1404d944a) (w 0x5d413a8b511662 0x134414384911426 0x167c3da800c80bf 0x2bcc71580350356)))) (q (q (q (w 0x13445a189a1170e 0x5f61c1881a801b 0x193c51282a3183d 0xa0c12b831b0256) (w 0x4ae2b8825b0b46 0x4ac1818bd50099 0x142c6968849029a 0x17c4fb832f05aa)) (q (w 0x5f420584d1001a 0x15c415685a2809b 0x152c14083108257 0x36f41fd83c50357) (w 0xabc4a181ad034a 0x134212812b045e 0x30fc579817d1066 0x17c268812d170e))) (q (q (w 0xbe017802d001a 0xc3a026c5790669 0x20b2095c6230c5a 0xb842fc402f805e) (w 0x1bbc44187ef0faa 0x17042198026834b 0x22d4210842a835f 0x2c6c1b5843283af)) (q (w 0x7660eb844f08a2 0x11420edcb870fc5 0x14943be41e99752 0x832108c5270b96) (w 0x332c16a420d88e2 0xcac210878c8427 0x107413e42198652 0x1084196421d875a)))))))) (q (q (q (q (q (q (w 0x15b42388202844b 0x80457942038772 0xc44488848f0276 0x8f45d6422989a2) (w 0x83c17082830ab6 0x14c3ed8e0d1696 0x4b411480ac841f 0x1eda114c7e1005a)) (q (w 0x2ac2108433078e 0xb437b82e7089a 0x9064f38874847b 0x1c34141855b1301) (w 0x8841c686dd0a86 0x20a43e388330916 0x1f8419a8c131056 0x22f43268225043a))) (q (q (w 0x89624a86f313c6 0x894122c62b02ed 0x8a443c897f047a 0x89617386f7005a) (w 0x22c0bc839913e5 0xd0c63184c507fe 0x8943f7422989ae 0x169408c84aa847b)) (q (w 0xccc1d683e30a36 0xcd4216857904be 0x2c145fa8119878e 0x10840718432848f) (w 0x151c2ad83990716 0x38e244848f0a86 0x91e5828433048d 0x1df422382ff0421)))) (q (q (q (w 0x31ca108cd1f17ea 0xe1c04082110af6 0x20943bd873108da 0x2f411080e3048e) (w 0x8f437989e30f8e 0xb437b822505ce 0x1c32071c2e7089a 0xa0c1578dd906fa)) (q (w 0x10cc148877d106e 0x1cc42368ca1160a 0x332c2e24211817a 0x151c2ad839916e6) (w 0x20ac24582578a86 0x20a4398846d0422 0x1f1c11e80bd0442 0x1bdc37989e3044a))) (q (q (w 0xb4071849505ce 0xb9c43c897f048a 0x185c323816081c7 0xe2c2018b2b07be) (w 0x135c19a4211875a 0x8461088905047b 0x105a122c0e30959 0x86610c83b90426)) (q (w 0x12b212dc9af02c1 0xb412286f7041a 0x113212ec2e7089a 0x29b4427427d8042) (w 0x101c1d685688503 0x6343f142a98806 0x4ce45d8132831b 0x109456289c90e0d))))) (q (q (q (q (w 0x28404881770c76 0xade2b7867c856b 0x21e44c4897f0569 0x3b42078132856b) (w 0x2cdc27e413386e2 0x2c6c46942b989a6 0x32e413c88b51196 0x9da15dc37119de)) (q (w 0x9de26084290f6a 0xae2052c6ef0149 0x304c19a42b98922 0x2622181c49106f2) (w 0x1b645280d700da 0x2a12185c1810d05 0x2a743f5411d823a 0xce405d81428637))) (q (q (w 0x388a05dc335067a 0x30a0a1c0a31366 0x1d1c3b940c38aba 0x102c0be8978864f) (w 0xeec067433b921e 0xeec30b8402869f 0x156c4dc854286a7 0x11fc31d89f50eba)) (q (w 0x25c21abc6f313c6 0x28921afc9970892 0x1a4c243845507d6 0x92c42a437990f2) (w 0x114c2c9424b8e3e 0xdee110855d13ba 0xe161b081811d11 0x30ca1c6c8011789)))) (q (q (q (w 0x1d343ae89b91416 0xede0b084e6876b 0x2020e0c1c10101 0x7c402a41918322) (w 0xf160f888a280ab 0xc420e6c1f10399 0x824040431183e2 0x80610080808413)) (q (w 0x2e3a0fec1fd0101 0x7c450243c983e2 0xf660f88c5e879b 0x32321efc1f118e9) (w 0x7c445643e383e2 0xfae0f88d1a87cb 0x34021f7cb010101 0x2e7404043f583e2))) (q (q (w 0x7fe0ff808087f3 0x1c921fdc1f11201 0x7c40ab440183e2 0x7760f881dc82af) (w 0x1d2220bcda90101 0x347c040441d83e2 0x10be44b80808843 0x202220c1f11955)) (q (w 0x246404044499492 0x113e0f88df0889b 0x128a228c1f114e1 0x7c40fd445383e2) (w 0xd261a4808083f7 0xc7a18ec31d0101 0x8b4040431f83e2 0x7260e48080845b)))))) (q (q (q (q (q (w 0x2e7a22fc1f109f9 0x7c40d5446383e2 0x119e0f884808357 0x2020f0c1f103c1) (w 0x7c40b6405180a2 0x7c60f882b882db 0x202107c20f0101 0x136c19a4081830e)) (q (w 0x2fe1d080be830f 0x159c0d982e30579 0x18dc2f989e30512 0x8842e886f31172) (w 0x122471184908513 0x104431d80828573 0xb42cb42e38816 0xbae175816288f7))) (q (q (w 0x74223ec11f100d 0x11ec23e8873153a 0x120e0e8847a8903 0x126e379869f0f91) (w 0x200c0c081dd0912 0x128608f84810906 0x12846bb849b10e5 0x120c0ee848904c2)) (q (w 0x27c1ca449b8902 0xc8e191880a813f 0x21041bc80f1095d 0x22c0a887090832) (w 0x1b641bd826f0296 0x278c2e88637117a 0x6043ee880d0de6 0x30c20087fc81e3)))) (q (q (q (w 0x30e3ff84e9092a 0x53c057814b02a1 0x2102078c26101e2 0x3c4041840f01da) (w 0x22f434681d10186 0x200c240847b04c2 0x47c3fc849b101a 0x3c619187f28187)) (q (w 0x2ea061c49b0186 0x1fec3848433154e 0x2eac5838b090122 0xe22137c4950442) (w 0x22c3fd8709084a 0x1ff444f8c990e7e 0x23943ee826f00b2 0x1fe406185d10c6e))) (q (q (w 0x217c41b89e084df 0x1912191c449160e 0x125443581af003a 0x1d3c60887fb0646) (w 0x1fe406185d111ca 0x763a7826f0506 0xdc465f82090a11 0x10cc553833508fe)) (q (w 0x38e2137c495160e 0x1e92191c5d111ca 0x9bc3b0837984c2 0x9be06185d111ca) (w 0xe9c0608b1f0639 0x18c441e8a670712 0x146c27c8433068a 0x15b453e81170c36))))) (q (q (q (q (w 0x3061a081af046a 0xa0c435840b090d 0x115406082d91bb2 0x239445e868d035e) (w 0x1302060c2cb0ba2 0x21ac44986fd16a6 0x20c0588283051a 0x74130826f0182)) (q (w 0x38c3b040c18186 0xc200ec0c1003a 0x20a0d7c1af0406 0x30400e81af0976) (w 0x760e880c304c2 0x30600e82610621 0x11fc2198aa70669 0x46c367856a835f))) (q (q (w 0x10ec1e982490146 0x9ac138821f01d6 0x6041c683a10d46 0x1dd440187fd0442) (w 0x18dc34085ad0fba 0x278c43c8b690ba2 0x3ac08d42038de6 0x87c18a838d0022)) (q (w 0x270c42786a913ba 0x80c3c980570fde 0x189c2ce83e506ba 0x100458381af0106) (w 0x1a042c38261092a 0x278c2e886370c46 0x23ca008c0c30de6 0x21bc3548a29009e)))) (q (q (w 0xb2c244862700ae 0x1a7c13080c10022 0x46061801d0de6 0x7624f84990a85) (w 0x1d3a008c0111059 0x2c43ee405783a2 0xa5c26485a68183 0x100c19b8399096a)) (q (w 0x18dc138808b080e 0x3ae379869f0ba2 0x156c203833d13e9 0x10942018399052e) (w 0x2c2404180910e12 0x18dc5d5808b04c2 0x1fe411080c30ba2 0x35f))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,14698537099),(3,98967590600839),(4,343044673616614767234588307729401798287474),(5,98967590600843),(6,1139547611097522290),(7,4746653355892999837050313785360439),(8,9335133494415654862903),(9,136903090692231),(11,14161666199),(14,203417369485362),(15,1058472920454586482),(16,986406528108871734),(18,9187577556224219463794),(19,1139547609688113266),(20,58830448975883),(21,132503030833198),(22,16644522015),(23,8523377660034760056863),(24,995415378846400626),(25,8670960626971927199878),(26,136905372786855),(27,6863008513778348687386),(28,126456119214201),(29,9335174030111171895410),(30,1058472920454709362),(31,16107921555),(32,8892321548159524642955),(33,940931153109499728501597020219),(35,9335137998015014060238),(37,138550948626497),(38,1139547611365736648),(40,1080977719821459502),(41,119309226369078),(42,711647365468045359),(43,4295344158),(44,1058466322847776832),(45,1540278906819895321),(47,75264524660127114785833074),(50,20771641890457787609800862797389709318),(52,75264266383184937822576844),(53,396364600662286358),(54,986390580626382879),(55,1117021915707818015),(56,4036603680928788252923396045226849947414233122),(57,1139543212648259791),(58,96723363845204846522581098),(59,138554571759675),(60,75263639076774697095299240),(61,76473708761182573487120594),(62,8671010164365583343730),(63,5132063720829772909830683879923826),(64,581898015085784929232994385966),(65,14362787926),(67,8338914727846504489074),(68,1058466322848080019),(70,12618090910408166268950),(71,1035914779405180958),(73,1116992773749702686),(76,4243160996958571937803),(79,76473708761182573487054990),(82,8855419057759578415135),(83,626453879172247575349271191579),(84,16107331610),(85,139104932995288),(86,138552290058299),(88,532536),(90,76473708761182573486997692),(91,1053962166686146591),(92,4888632705347529655972022144327722),(93,968390482010407065),(94,292766415063343133),(95,75259875432023017860251670),(96,12482723896),(97,1117021915640709175),(98,9150621001736144822319),(99,8338914727844826472562),(100,344406966280489292627176340900462405435506),(101,131955825270898),(102,579424250811919991410277793906),(103,972895731106128019),(104,224307419332648),(105,264949393471234821048244518918),(106,833213763510747167),(108,626472622171607642006760382578),(109,981886983817388059),(110,1823976541990764550),(112,14942272545964605792262),(113,9334980345082570874911),(116,75262495293066586417733690),(117,5050854846392788943917650935169062),(118,12987566294214372171863),(119,539796867865417730006463201311),(120,138555109621880),(121,707150362641645626),(122,8117553798961654112403),(123,8560117999400060117022),(124,1035927980456927262),(126,27179909204),(127,26039058516),(128,1085496716369961130),(129,1058466873409265803),(130,76473745609623726764548210),(131,118211392626734),(132,62476170260686008290953789120025296930),(133,66499000662538279307149450),(134,1139547611097399503),(135,8389140525),(137,968342645468553242),(138,226507516026905),(139,1139547608681250930),(140,5132066194895909285795033840681146),(141,1751918947952836614),(142,71032472508593539897548831),(143,8120705079),(145,2028377149487147582856308617043978),(146,940872213216484013513196142681),(147,1080966172868272179),(148,75264672234066509316030578),(149,1950113618595274783),(151,532540),(152,819738700904136727),(153,71032472508575397955493910),(154,19193389082),(155,19193389078),(156,2080587798),(157,1121528813870399654),(158,74961887138102023943479327),(159,1040450824827379878),(160,9335137998015080857772),(161,4125794409231288888138392282597397246993645578),(162,9187564034427402395801),(165,1085496716705767610),(167,136351656902713),(168,7933032308978427805810),(171,581898014790542424270735040559),(172,199018785882147),(173,91819019944070),(174,94018043199622),(175,98416089710726),(176,124804368777350),(177,14905419600110310195234),(178,92918531571846),(179,284754017687187867269845041178),(180,99515601338502),(182,76473708761182570667728943),(183,540496284365783092),(185,139104395567159),(186,1085496717980836020),(187,14362820694),(190,1121528813870317682),(195,1121528814004502732),(196,76171477238713925323776114),(197,544999332760977464),(198,1040430481513177223),(199,4362526745),(200,127004801294382),(201,34760380864092824924774434),(202,8670947113974021800089),(203,481918149437308975),(204,100062470864943),(205,981870484969185307),(208,62567150603373978463756310),(209,1612345298024603689),(210,623994323392626722030972575775),(213,4969752433894334578095672135663663),(214,127006882013353),(215,39881606809312971694590245891383681055),(219,13356005718149585920045),(223,131956831862831),(224,129204227498030),(226,517972787932479526),(227,1116994966531817527),(228,1062978719373680686),(230,837764100167647279),(231,76473745564587181741637746),(232,1302574),(233,93695994163116321102151711),(235,76171514199764863985311859),(236,5111783787106236708159583228739699),(237,9187564043223226974375),(238,9335137998015013797935),(239,8671010155020405497970),(240,71032915284523648157630511),(241,1058470170803470504),(242,3691241497),(243,544983388030165023),(244,76171182131347190535766170),(245,255045873156951779398740230154),(246,1139547609687761010),(247,1121528812595151024),(248,72846451641938078321229871),(253,38386042735230309766233806054984925231),(254,11879669806),(255,8707921662516351344686),(256,11879637038),(258,3210026235240525324317),(259,9150643533480057020530),(260,11476787246),(261,1040455773166624950),(262,9335174024612539981938),(263,41875732783973080379174315126130393134),(264,5111783784083626957172986143670387),(265,9187564043225844564173),(266,8080642258478279213170),(268,9187564043225844605042),(270,75264118759691102709203144),(271,11437373171306787553299),(274,8892258487313541636127),(275,168799994745446973664807469240987530051615),(276,616563963000163946005651013687),(277,102816485367922),(278,1121528813870317614),(279,9187564043223227007144),(280,100617327632498),(281,102816350888050),(282,9335110967620418527346),(283,131957099290671),(284,9298140900127324725279),(285,72846304004942242701181104),(286,1121524415823773900),(288,76170812597398444479758378),(290,927843785537757215),(291,626472924181683600182006702266),(293,846827157241300861127171432503),(296,14351814606019314769930),(297,11585037196439035723821),(299,7505118023555179703296150748282930),(300,1441218405574606903),(301,616562754185024769432535253106),(302,1040444776103026719),(303,1139547609620979900),(314,1058472920589369458),(315,5050916749441153666872661962334323),(316,9187564045424532250829),(317,8043748803866770071667),(318,66196289520228909550321695),(319,626470506182407361891413753970),(320,131956025548831),(323,1121525515335147634),(324,1393961290849892359022118391200431148873670690),(328,1139547609688113333),(329,14351832620417824284678),(330,7895918115859816964126),(331,63779392602162),(333,8634112118189757825074),(335,1121531011081502901),(336,981902925864427635),(337,138550948626493),(338,2434136759790973803798492227059736),(339,9335174030110903165042),(340,8523382169133892862102),(341,1040453024588947570),(346,616563963073914885261628989471),(347,1121513417552896114),(348,916146661986501892092209881143),(349,623997044324491785664011559027),(352,1080966177365057587),(353,1040445325859299417),(356,9335156003616356540603),(357,9335174026812032729202),(362,136905372827879),(367,8486470661638013960313),(369,1040445325590601753),(370,114852565071884036587880532),(371,927843790101159967),(373,2028466283285891480484579008274438),(377,2515266397298923014271456770277404),(385,596758131850837812301245366386),(387,134152364900451),(389,13208765029733311635503),(391,15975330763532491046943),(392,102266796490799),(393,3689641581156973690911),(394,64473683330876377718920003313610309666),(395,1531950),(396,21475369020),(397,1035930172769361967),(399,616566986015761324875837227055),(400,1058466323184050376),(401,837756397948452919),(402,544971292730974230),(403,534855083596993508710563070010),(406,9298280541962477576307),(408,594280738806909798840581611551),(409,1139531116678127770),(410,14228750536),(412,119311441690777),(413,72846303991413845055471670),(416,1121514519010951282),(418,9187446934790850691186),(420,8670956121173276024878),(423,986407080079597715),(424,777474102996887604790609461278),(425,990912329042026643),(426,623997044324473768516387455091),(427,338961119039751911487254819691024911581214),(428,193522435842136),(429,626470506182398353042153373810),(431,76473745587089785239273586),(432,385062),(433,477436541720420362),(438,990912328303599755),(441,1414163272303001611),(442,8633553663036515278879),(443,8670960626972531286130),(444,157244524519455),(446,2250768520160596975641),(449,136905372663977),(450,11142887389281170939951),(451,450395700019347487),(453,75264635322574959376261330),(456,968389382498762887),(459,1053963823470993606),(461,8338914727845095194738),(462,1134993971878518814),(463,9187523502580377649304),(465,837705268711514143),(466,711654507394064414),(468,12470404365078758055954),(469,119851062878239),(471,1058466873409659014),(473,71032472508619935760752774),(474,61481906586361469475084013708197158942),(475,9150666051473898553478),(476,120410953375858),(478,118211661160562),(479,120410684416114),(480,42041723972166514824831410909294846006),(481,121510397894811),(482,770202407296614447),(483,139103053766856),(484,9335137995815588044847),(486,75264524660127114650861615),(487,921139219441970303187357696050),(488,35738087710751),(492,8560329705972183662639),(493,1139547610761019457),(494,9297969755651815514171),(495,71032730754029767500193839),(496,128655343222831),(497,9187564043226314375215),(498,8670987639222432776239),(499,616566986015743308827255562354),(500,562999987039330335),(501,8523413684433464639535),(502,58830449360938),(503,1085496717980573742),(504,1288088323876970507),(505,1540279456911376406),(506,8707921672960638025775),(508,9187537021624724111406),(509,11142887365098558840862),(512,8670987648569691291695),(514,9335174009766783688818),(516,1135035756071886907),(521,1035947225468428422),(523,1058470171943985198),(525,1058456975187476648),(526,9187564043226314096687),(528,1121523315976249390),(529,986354844686344214),(531,623987673119707413600631472150),(533,76171514199764863985320051),(534,9335174027361318961352),(535,1040455773166034990),(537,136903762043084),(538,11843296142911737389103),(539,74962293205176722878677106),(542,950359589014364275),(543,35737819209751),(544,97318256050223),(545,8707845090874372104222),(546,8670960626971792859293),(547,76473745650166570851860680),(550,1058470171138678830),(551,1053939631060500527),(552,8523413693780991590447),(553,9335169526511543672879),(555,175938505130166),(558,118211392823431),(559,71032952232041246001872943),(561,71335294236808805857968175),(562,626472924366164547869290889416),(563,792358098851404558501207875631),(567,41875448775762014636716535210599931992),(568,9335174018015335997554),(569,1058466322848481437),(570,1135020366264541245),(572,121510733349021),(573,136351925387319),(574,16107118647),(575,9187460451637516640371),(577,136351924543534),(578,72544072590571531473723507),(582,194620672491619),(583,15705333875),(584,129208120270962),(585,15705358563),(586,15436898419),(587,113262180933697),(594,1139531116543623282),(595,1139547611097047154),(598,138552291049537),(608,136903761952921),(609,13023851711738962788383),(614,197919140266024),(615,108816532174561988472799270),(623,995414829023428760),(624,626472924144713527747822157938),(625,981886977643372571),(626,1053963273782313099),(630,35737886253078),(634,8670956121173276205203),(647,4021867618219438964770),(659,9335174029561348718773),(660,1139547609352282265),(661,1135039063399170220),(662,33801217365467661710456948560858443338369357676578),(663,385066),(664,1360189349228445743),(667,139103053611165),(668,98968060395688),(669,76473708761182572748939379),(670,4612203982416341590047),(676,134705409843314),(677,134705409581170),(679,124808731189362),(681,134155586650226),(682,134154512908402),(684,124258908258418),(687,68727262249052),(694,139104933027954),(695,136905641074802),(696,136905640812658),(699,76171477031510404481728626),(703,1135026958905122875),(704,968390482211733654),(705,1135041810433212531),(706,1135043461982617780),(708,9335174030110165229682),(709,1139531116342493384),(713,1693419988130267192),(714,1693419988130136120),(715,136350045495326),(716,121510196510920),(717,11142887389289694806063),(718,1666451723256750181),(727,1139531116342476954),(728,8486470661086244921458),(730,1711436585663037532),(732,968390482010407111),(733,1711436585126035516),(734,9187559540175703318552),(735,19194404895),(737,1035914782559404054),(744,432),(746,8634112156672665083962),(747,37783174906860530037088278),(750,8892389116448593272946),(752,59489240974911546821687636308655530022),(753,37782843023110784288440347),(754,14315123789751604543522),(755,1121523314097201198),(756,7505070978810781734718419558088734),(757,15089887040847405711394),(758,3449143),(759,927841584635174935),(760,19260629030),(761,3547451),(762,1135039612953886923),(763,121510599155912),(765,74962071605563656122556480),(766,76473450479741743960539250),(767,128107534688406),(768,3383583),(776,4126125166683064173639764228620415446443982882),(777,11142315362309506523183),(778,76473745627640326176055410),(782,1049463514659741743),(783,963870386419859479),(784,1121520566727778418),(785,3547439),(787,129206509101195),(788,986406526230118514),(790,20267261987),(793,129207784136843),(794,20871110678),(795,3547447),(797,127008090284239),(798,8707921672962383143112),(800,10603724822),(801,9039755839675749253185),(805,68727597654103),(809,8892389116448727556210),(810,9335137998011993661554),(811,3547457),(812,30790016974870),(814,1139531114395967602),(815,3285353),(816,76171477040524195906674718),(818,3318099),(821,132506923385005),(822,3187027),(823,1121528813869506649),(824,1121530463137489065),(826,4243165518152600313878),(827,3514711),(832,416),(836,4612231017210393067580),(837,711649014735487006),(839,1058472919313989746),(841,3514721),(842,98967590625448),(843,391843957598109727),(847,3449191),(855,138549068783646),(859,8670987648570161209459),(860,10603659294),(864,9187564045425672904857),(865,139104060407989),(867,3416435),(868,837768498281513018),(875,1116972981198831736),(878,1441220604597854264),(880,9335137998015349358749),(881,1288077325875011610),(884,121510666248348),(885,8389353560),(887,1080983769818849307),(889,420),(890,424),(891,119860593377311),(893,9298240006267967611085),(897,9335137988668561154249),(903,9335174026812368273522),(910,1058472916629209118),(915,1139547609419415733),(921,59485386955573298366970991795922845730),(927,409860005374976025),(945,1017933926738837618),(948,1139547609687883957),(951,819735405792378934),(953,837749804301860922),(955,1053968764360220736),(956,9298240006262598221958),(960,562985691509022762),(962,981864992377716826),(963,252231819058208790),(966,69823546729544850863652978),(971,1080963976328306711),(974,292764215704543257),(976,1135006073687965820),(977,98967926169768),(978,1288147153386397727),(981,517946396431958042),(984,1139547611097555148),(986,1085495068377948360),(987,9335174030110165246157),(989,1121523315372531878),(990,37782916774058281973399612),(999,9335110971468507898056),(1003,139104396075177),(1016,9335174025161289031864),(1028,1139547609016713330),(1040,9335174030109829619916),(1043,1139539913509404845),(1052,562985691508891674),(1054,9335174016363585175666),(1056,138553095553088),(1057,175929981149239),(1058,76473745587108476802629746),(1064,391858252256043039),(1068,8892393559566355800120),(1071,9335174015815440072885),(1077,1139547609419415666),(1084,428),(1091,136351656951838),(1093,1121515066619011186),(1094,7181131823),(1096,100067437764751),(1097,5838921759),(1104,50583440990268),(1106,253978),(1107,7969961829221802704920),(1108,3449209),(1109,8892393559566422908984),(1111,1058473471284658290),(1114,76171514199764863985188979),(1116,563016481593032760),(1118,413),(1123,3383611),(1124,3481959),(1125,1058466323519627468),(1130,117659958435871),(1138,3547423),(1139,1360143716006092842),(1140,136905372278830),(1142,1062978720179241074),(1146,166033168457775),(1148,842271545871089778),(1149,972895730904850567),(1154,9298280537014675341427),(1158,139104596893867),(1159,753752),(1160,139104396075240),(1162,1121523864993988761),(1163,1017933926604423282),(1167,9298276030116244635762),(1168,1121523315238363340),(1169,1121528813870309583),(1171,136905372827849),(1172,75264524642054433703206972),(1173,4125806661722910743014263376384913609589063714),(1174,986403780672577675),(1175,136353266802743),(1176,76473745654662473360932978),(1178,1139547610761887858),(1180,1121511768218574962),(1182,1134987379708313724),(1183,80273610948672),(1184,9335174030106943537182),(1187,9335169526510470668403),(1188,3481903),(1190,118211795427475),(1191,193522167414871),(1193,1117025214578606280),(1194,129207784546474),(1195,35063091961364546388115530),(1199,1085496717980688557),(1200,3383607),(1202,950307905725521942),(1204,139104395952301),(1208,1139547610090717298),(1210,1121528812594921645),(1212,1117010367546597430),(1214,3416445),(1215,3514655),(1216,1121530462063755417),(1217,9298280541963685626060),(1219,8634112154473641828406),(1220,253974),(1222,810742502202261534),(1223,1139534964968824946),(1227,1139547610090455154),(1231,127008023109774),(1232,1139547610493419634),(1233,8389328925),(1236,27649384508),(1238,35738154688534),(1239,9187464955233519591538),(1244,8633787858466026315806),(1246,3154460710),(1249,1080990366620311591),(1251,1693419988129865753),(1252,157236270161951),(1257,124259646742642),(1258,4362444829),(1259,124259109585010),(1261,129206173802669),(1262,11437499272096421175334),(1263,120410080493651),(1264,98967590600768),(1265,3449203),(1270,1121520566459342962),(1274,9187577558973267247304),(1275,1135039612953886924),(1277,1135043460169924701),(1279,1139535512979595432),(1281,9187537021627811831922),(1285,9298275992726473170974),(1286,1360145915297783846),(1289,1058473471284396146),(1290,13651153631026661179442),(1291,74961887138102021258993686),(1293,175930249584699),(1296,562999987106488379),(1297,819742001720664094),(1299,139104597278893),(1301,63779392733266),(1305,35738154885145),(1308,1139539913509134509),(1309,1139543212648317098),(1310,1666466560019808306),(1314,981868287690743863),(1315,1139544862318485724),(1318,9335151504415446753448),(1322,986406529451647123),(1324,16913121339),(1325,139104060121269),(1327,8523377665534265466995),(1329,7637861873705840361526),(1330,56628540203050),(1332,3416427),(1334,6107389983),(1342,1139547610761625714),(1348,1288116360685551671),(1350,118211594494102),(1352,8117553798412569755763),(1353,66196141946249932333359162),(1358,6912663599),(1359,8117553800061971415155),(1362,120410617782426),(1367,986399381619105906),(1368,9187519000082476769395),(1370,623994324019996184319509495980),(1373,1139539913039519931),(1376,129207314800838),(1379,136905573990569),(1384,124259378307186),(1387,990912325082046578),(1388,50033617788953),(1390,68725584314442),(1391,1099007517198532722),(1395,1017933926738862194),(1398,1017931725836279922),(1399,6715331001493094449206),(1401,136905372786864),(1402,1116992773749678110),(1404,119311374590104),(1405,1040449725517127830),(1406,1035948325181448397),(1407,1121520564580032626),(1411,1139539913509298381),(1412,11437373169657520209951),(1413,136355549462585),(1415,4575283451229607624738),(1417,175926223003677),(1418,1950089428668399638),(1420,1558357077675171922),(1421,76171514199764863649734771),(1425,71032952232058840738758770),(1426,119859250200607),(1427,986407080079450226),(1428,119859250970688),(1430,1099002568590942322),(1431,13893189767),(1432,1121523315976634537),(1436,1139534962686836850),(1438,1121523315976364201),(1439,9335169523759611019379),(1441,1139547610493157490),(1442,138553096519773),(1445,1121530463808970968),(1446,1121511768487010418),(1448,8707921672962785788108),(1451,75263639121825537983979703),(1454,1058466873409683661),(1455,1441187618913443865),(1456,9150404803113427607606),(1458,8671005662968670707912),(1460,3514715),(1461,1049459124130234482),(1462,1139534963089514610),(1465,9335151511563212128460),(1467,123617277192009961460531234),(1469,1499182),(1473,126448132612143),(1475,136905372786861),(1478,1139531665762771132),(1480,1044962121035858055),(1482,8338910223695174844530),(1483,1139543212648267957),(1484,396364601467592726),(1488,1121523315305160857),(1490,175926222970921),(1491,1044962121035997319),(1492,9298240006267967611082),(1493,11437499272096421175318),(1497,9187537010630480781426),(1498,1121514518809354390),(1499,8670902071378999722038),(1503,9187537018878160076914),(1505,1085496717980852429),(1506,517964540790104090),(1510,118207567044691),(1511,8117553798412234236019),(1515,118211594018951),(1517,1121523315976560841),(1518,1139547609419292786),(1519,14020966716625669070901),(1526,75264524642054433703206971),(1527,13355929156955920621615),(1537,517973337956999210),(1543,990912328638914717),(1544,157236001693727),(1545,1085496717980950733),(1546,28723126303),(1547,175926223011896),(1548,11879440430),(1549,1134973634403524672),(1550,1777756),(1552,127008761258150),(1553,21476352065),(1554,9335137963375833579550),(1555,132503030800430),(1558,9335137998014275797193),(1560,8043618185727237677083),(1562,70730646769448624687939643),(1563,886435798775101724901966872623),(1566,1810520),(1567,1135039612953878729),(1573,1548353),(1574,118761685901447),(1576,1950190584409219103),(1579,1139547611097555175),(1580,981904030141407378),(1589,120960977551507),(1590,136351656902721),(1591,1515585),(1595,129207784562827),(1597,8560329705974532849870),(1601,1269791),(1603,1139539913106604205),(1604,101709187899414),(1607,1139547610493149365),(1609,9187564034978299166872),(1610,819690869933596703),(1616,1139539913106366621),(1627,1135026963468754974),(1628,127007486197961),(1631,129207314800782),(1637,130306826453197),(1639,136905372410025),(1649,157236269932573),(1651,136904768422005),(1654,1035947225669820618),(1655,1058472920723677391),(1659,12618550336945597931607),(1673,113812943659143),(1678,130306021105806),(1682,1139544862318485692),(1683,9298240006267967209642),(1685,74960116241692341310070841),(1687,129207314800775),(1690,139104396075184),(1693,124806650757288),(1695,9150404784419448447030),(1699,1058466323049701515),(1704,1035941176207073319),(1716,8633913996085943459883),(1718,7896044219949998620695),(1719,69518842685763405895426071),(1720,1035926881885814886),(1721,1630433370859986986),(1723,9150620988537844391975),(1758,1121530463808970936),(1760,1950127362490720312),(1761,1139539912234213546),(1762,1085496716705767594),(1763,8389140539),(1764,1085496717511073962),(1766,136905372786797),(1768,139102986346675),(1772,4362567736),(1773,562982392370028573),(1775,276878198151856822737083150989925246295371243552309282),(1783,10552672617331841228831),(1786,9187577548526832779416),(1787,1121530462130839705),(1788,1139547609419391129),(1798,1121528813870317752),(1807,1139514620849135674),(1808,131953476337832),(1823,10552672637127211860092),(1826,981883686357368922),(1837,9298140900131283918875),(1843,9298212957725321977899),(1850,963872585039945786),(1852,11142968456277848973359),(1881,203417369329699)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24407584250e11 0x2a24041898904ce 0x1744472822104c2 0xa0c3a788030186) (w 0x1fbc3a781af0407 0x6141498138835f 0xb7407585e504ce 0x1c7c1bc812f084a)) (q (w 0x2c4141828d050a 0x1d9c3cf8875174a 0x278c00e81af1b8e 0x1744379864d11ca) (w 0x88400880c3117a 0xdc41d941af8fde 0x34bc5d480328493 0x7440d7426f86e2))) (q (q (w 0x80c0c089dc835f 0x80e2e886371006 0x239418ecdc71c7d 0x1094075433d8ba2) (w 0x1de03b880686f7 0x6be0d7831b0022 0xe8456e835d07c9 0x125420086270ffa)) (q (w 0x1f74040804a8713 0x44c041404b8f4a 0x16454487fd09c6 0x1744472874f04c2) (w 0x4440687f900b3 0xd2449e438d835e 0x1d0c3d2800309ea 0x23941308767017a)))) (q (q (q (w 0xe9e6e380bd8ba2 0x174447280111c7d 0x441d383b39b8e 0x1d821d3c7ef071a) (w 0xe9c05643d38dee 0xc6c3f7838d0022 0xe7403683b2815b 0x6bc00880ad071a)) (q (w 0x63c38f406d83a2 0x6be54e8874815b 0x1b418d88071b8e 0x122418540118022) (w 0x1ff4271811280db 0x376c39682490617 0x1094086832d101a 0x262404881070e12))) (q (q (w 0x2a24101874f0106 0x1744472801104c2 0x80e3ee82210186 0xa0c07583890105) (w 0x203442089dd0816 0x7440ee84010302 0x1f7440182210406 0x174431b801104c2)) (q (w 0x472075c4950186 0x16ea08ec6e301ae 0x2041a482a31526 0x1404285811d0106) (w 0x98403983710fea 0x239445e86e70022 0x2c1c3d840818ba2 0x169412a81208407))))) (q (q (q (q (w 0x2144a6814d008a 0xcd436487730afa 0x31345e183ef089a 0x11fc08980d701b6) (w 0x1f943fa86eb0816 0x1d34040820311d2 0x11600880c3092a 0x103456e80e506c5)) (q (w 0x11404183a10dc6 0x1f9410187f50dd6 0x9843f3874d0102 0x1744472801109d2) (w 0x2f2022c4950186 0x112040cc130f62 0x1dc43f3874d061e 0x202022c0eb0ba2))) (q (q (w 0x1254101833d1b8e 0xc72040c0c30022 0x239402280810802 0x125410180eb0ba2) (w 0x2412022c0c30022 0xcdc1d884b50992 0x178420384030ee6 0x1a7c2e8863711f6)) (q (w 0x10342f140818de6 0x20404183a1178a 0x1164375840b0c4e 0x74420081810fca) (w 0x9843f387eb0fea 0x4424a820309d2 0x262040c0450186 0x87c051811b0372)))) (q (q (q (w 0xa3438f837b0106 0x277413883150506 0x1e7c43a88550302 0x174431b862304c2) (w 0x1bcc4f18221003a 0x116402186ea810b 0x10e45e86e70c9a 0x7442008dc70109)) (q (w 0x3ac10180450102 0x1160618011092a 0x1ec42e888e50095 0x30c00883110296) (w 0x143a025c74d04c2 0x1bac5ef8125021e 0x2e9402587e508b2 0x1b9c326858709d2))) (q (q (w 0x1f743f38771117a 0x30c0a587b10fea 0x1b4560404b8022 0x1b6379869f0802) (w 0xb92040c45d064d 0x204041840d02de 0x1bac5ef840b0c4e 0x74403687e508b2)) (q (w 0x1fac3ee87f50096 0x19342c384e90fce 0x9843d888bd0dce 0x4406180450296) (w 0x22c0a8871e8097 0x215409c80830e7e 0x1d9c05e8e5b1bde 0x1ec42e888e5101a)))))) (q (q (q (q (q (w 0x30c00883110296 0x371c02c408184c2 0x16602580450102 0x7440a587b1035d) (w 0x324a040c0c30022 0xd0421983450176 0x168430e8024810b 0x102c20682e50ab6)) (q (w 0x1b43fe884108b2 0x1b9c27487ff1006 0x2040e887b1117a 0x52c042808300b2) (w 0x9840618011008a 0x12c02c80811b8e 0xd9c0ff8534808b 0x224201404b8a2a))) (q (q (w 0xd241d6850902ba 0x1ef202cc00306e2 0x1424281835d0a16 0x39d404a842680db) (w 0x20613080830e0e 0x19e414680951629 0x19d2044c24b0e3e 0xcac0f740998822)) (q (w 0x52c65f8b651832 0xadc0c385a8817b 0x8943a640db8982 0x15ec69240eb8fba) (w 0xaf461387a305b2 0x43e51d81b11a6a 0x10cc196821d0669 0x486449874e8237)))) (q (q (q (w 0x5366e388930ecd 0x46c04181518242 0x9842e885f3021e 0x3ac11084951826) (w 0x43e00880450186 0x46e19e83ab0e9d 0x1254087804701d6 0x175a075c0450022)) (q (w 0x3aa04ac28d012a 0x1143fc40eb83a2 0x242d8825a821f 0x20a004c03b0736) (w 0x1143f08009029a 0x744130803b021e 0x2607580c30022 0x2d7a056cdc70159))) (q (q (w 0x1d9c38f828d06fa 0x2b20b7c8bd0c9a 0x43c02287e10012 0x3ac06180110076) (w 0x5cc37b89408013 0x3ae02187568077 0x1bdc3a681878ece 0x114004803b021e)) (q (w 0x26061801103a2 0x77401dc0450959 0x43c0048011092a 0xee01d810e8013) (w 0x43c01d851307b5 0x2600480c30022 0x165a008c1d10e99 0xee0e8800900de))))) (q (q (q (q (w 0xa22022c47d1101 0xda061c80d0aba 0x14dc1e382d90336 0x156c6168a471a4a) (w 0x12242a385430732 0x1bcc4f187dd03ba 0xe6420588a6806f 0x157450a8289138e)) (q (w 0x13a41308037101a 0x1ffc3ba80090952 0x1f7445e86d90442 0x278201bc6f313c6) (w 0x30c0b987d7172e 0x20c207894f08aa 0x98445e868d006e 0x11401d84a909d2))) (q (q (w 0x202c3ff87750fba 0xde004806f0e9e 0x30e45e864d08cd 0x47c0618a1b1111) (w 0xec0e388bd0c9a 0x55a01bc037008a 0xdcc0a1404f809e 0x193404d86cd118e)) (q (w 0x88436e85d71b82 0x5fc138409b85c2 0x1f40fd40c38146 0x1f6248801f007a) (w 0xec24881dd100d 0x220408f8009006e 0xdc01d849103ba 0x11f4078403b8012)))) (q (q (q (w 0x7c4181410f8076 0x1f4041840f1082 0x1bc38e81d1023e 0x9840048037021e) (w 0x6cc17540378076 0x231c06182bd057e 0xa2c14289a912c2 0xec01b80f080df)) (q (w 0x38c4bf811c806f 0x13046fc403b982a 0x20c01d880680fb 0x30e58389208077) (w 0x3c6004803701c6 0x3c460a897f06f1 0x462078c8070ec2 0x2401b84330452))) (q (q (w 0x34ec1a685e6821f 0x42c07a8c8702c2 0x11a41b581c90d86 0x24188810f0a32) (w 0x3d62448261006e 0x3c407a82610075 0xad4017403b8ec2 0x3d601b800904c2)) (q (w 0x297c14885990715 0xe2a085c57b0866 0xcd42bc8a2707ae 0x2b1a08cc43314be) (w 0x50e21983350af2 0x3d6403803b01e9 0x14a40abc18f0df9 0x2c414685bc82ff))))))) (q (q (q (q (q (q (w 0x32841d2419b89b2 0x70408c850506fe 0x5fc0cd8d3b0a36 0x1f428c85c682ff) (w 0x2e820cdc57b05fa 0x14120d7c5e719ee 0x70417f84431632 0x66c0d78d3b0a36)) (q (w 0x2da41a8805b0dfa 0x1b3436585f30cee 0x5fc04182b90742 0x3d43a687570442) (w 0xc4440380f10076 0x315c13080370012 0x118a01dc009006e 0x11a41b585cb0206))) (q (q (w 0x1224087405b8a32 0x3c60048037048e 0x1f416c8a330e31 0x135c19a8e2104be) (w 0x2cc207ac26107b2 0x3d2081c4d918f6 0xf6426b83c7104e 0xdc13084010206)) (q (w 0xa3438c40f58012 0x3d469d807d0162 0x744403805b01e2 0x168a087c0370076) (w 0x8842a1855b18de 0x1bcc4f187ef02ff 0x66e004803709b2 0x156c2d080790b45)))) (q (q (q (w 0x884216854309ae 0x43c3f781710a36 0x1224379819b13c6 0x201c02d80f101ea) (w 0x2401d81d104c2 0x31bc2d2405b806e 0x146421983350af2 0x2d441bf882680f3)) (q (w 0x30c03c83f50a02 0x2fa03cc1d11562 0x3884427807d0f2e 0x69c3f840bf84c2) (w 0x30e26c84bf097a 0x14640618127017d 0x20c004803707ea 0x13448640bf84c2))) (q (q (w 0xf64281837f09ae 0x5ac28d882703c6 0x201c03c80bf02e2 0x2401d81d104c2) (w 0x1c9a01dc05b006e 0x13652d8455183a 0x15ec08585190b8a 0x10cc52f814280f3)) (q (w 0x171c29b8300817f 0x8842a1855b0b8a 0x2fc19485190fde 0x1bcc4f180791a76) (w 0x1e62448009006e 0x17142e385f713b5 0x150c1cc855b0716 0x1fbc19482210a8e))))) (q (q (q (q (w 0x1e44f1851b0232 0x122401b80090de6 0x1f452280b080f3 0x1fbc0cd82b91a76) (w 0x201c03c80830912 0x98402d803b0012 0x1f601b86f313c6 0x28aa026c04d0d85)) (q (w 0x2c41d0828319ce 0x34ec26c817f0fca 0x278c03e8519009a 0x1e404184890de6) (w 0xec01b8009100e 0x377a03ec26100b6 0xae43c180b1174a 0x1fbc25484e90442))) (q (q (w 0x1bcc32689e30b3a 0xdc2c38009117a 0x75413080830b5a 0xec403807900fa) (w 0x2401b8c5700b6 0x1e7c145892a8077 0x4846e382dd0162 0xc8c110801d057a)) (q (w 0x161c00484a909d2 0x278c2e885f30076 0x1de202dc0370de6 0x16c041842f007e) (w 0x2420b803b04c2 0x7442108695047e 0x349c29581b107ea 0x16e004803b006e)))) (q (q (q (w 0x7641a9863302b5 0xd5401181d70866 0x134409d82bb097a 0x2401d803700b6) (w 0xf7c217815c8047 0x7a45d48c6b0c66 0x304c1b589550d6e 0x8e01d80090046)) (q (w 0x1eac2a380d713bd 0x16e37989e30442 0x1e63ee82450e99 0x1f6191803b02a1) (w 0x12240d884ff00b5 0xdc40e6850480b7 0x29643f740bf8006 0x10cc10840bf817e))) (q (q (w 0x20c0e8807c8187 0x2401d80230186 0x14ac05f803704c2 0x10ac225407d8076) (w 0xd43dd40bf9636 0x13e405f8a9f0f6a 0x1f406184d105aa 0x2401b803b0046)) (q (w 0x141402d87ee806b 0x16e01a836b0046 0x1bcc4f182c10a8d 0x98402d8ccb0732) (w 0x8e01a80230912 0x2d7454883f70359 0x22d405f81fd0882 0xdac0118dc915e6)))))) (q (q (q (q (q (w 0xdc01a8329065e 0x37da011c03b0012 0x1bc04d40358982 0x1fba02dc2e10442) (w 0x1de01d806f80ee 0x13047068ba101d1 0x9e4011803b0102 0x2401b80771246)) (q (w 0x1bac205822c80fb 0x8c01d87f50fca 0x206004803700ee 0x204011803b0235) (w 0x26e22c8bec8103 0x8ba040c1d10101 0x13047068ba1055a 0x226044880c817f))) (q (q (w 0x1c2409884590131 0x1bfc02d40998ffa 0x26404a87110e26 0x20c11080bf0112) (w 0x984491827900fa 0x8c01d84a909d2 0x204004803700ee 0x2bc58d840280b7)) (q (w 0xae41aa407d884a 0x1d9c056807d0106 0x2154379802f13c6 0x2413087f5101a) (w 0x1dc011803b006e 0xab41cf402f80b6 0x102c1c18e0d045e 0x125c26887fd0dd6)))) (q (q (q (w 0x24130805b005e 0x8e03b8023006e 0x2401b8b8700ed 0x4a45df40238046) (w 0x1c3c037402f804a 0x8c1308009006e 0x5d413a817c8077 0x8c248803b050e)) (q (w 0x1192004c009006e 0x11b41d240238656 0x1bcc4f189b904ae 0x1ddc05386e2806f) (w 0x1744472874f100a 0x16e41ff403b8012 0x162a011c4330046 0x8e011832906ca))) (q (q (w 0x241cc83bb001d 0x24fc6e3893c801f 0x1be212834e80b7 0x15a03bcdc702dd) (w 0x1bc03b870903ca 0x1fbc007802300b6 0xc23d8009020e 0x3c1918082801f)) (q (w 0xdc3ae402384c2 0x1744472803b06f2 0x98400780830012 0x179201bc0230442) (w 0x2c241498565033e 0x30d40db86e303a6 0x203402b88050eee 0x18dc47282610eea))))) (q (q (q (q (w 0x743408a690ba2 0x53437989e30442 0x6144c4875c8077 0xdc01d80a304e2) (w 0x3c04180230442 0x242e8863704c2 0x1ddc05388a4801f 0x1d82011c009100a)) (q (w 0x3c4038037848a 0x39c2128a44801f 0x156c4528dd913ea 0x161c2458543044e) (w 0x1bcc4f18221003a 0x22f43268ba50b5a 0xec4e4884a8077 0x2405b85d111ca))) (q (q (w 0x1e0c21c87aa8077 0xec0aa8eb302b2 0x29a437989e3016e 0x8c23f80090d02) (w 0x174447282610f4a 0xd5c21281568077 0xec3a785e90106 0x884007847b04c2)) (q (w 0x2437989e30fde 0x9840d288068077 0xec357803b001e 0x74400783d30fde) (w 0x2c41468714801f 0x16e18d800e8077 0x21ba03bc00910ed 0x188c02d80770c26)))) (q (q (q (w 0x902007c00f0ba2 0x16e11081bb0c26 0xa3401b84850e31 0x201c004848f0162) (w 0x30443b0400f801e 0x2394130800f0106 0x1d32007c1d10ba2 0x8dc00740378746)) (q (w 0x149a007c7ef0012 0x9844cb835f049e 0x18ea03bc00f0012 0x2a4028407d884a) (w 0x1d84106899f0dde 0x34745b9408183a2 0xfc2368051126a 0x204052403f8ada))) (q (q (w 0x7443b0880704ba 0x11400480770926 0x81439e4051801e 0x20c3f78051007e) (w 0x1d84403825d0102 0x2403b849303a2 0xfe130800f008a 0x21dc5f7850b07b5)) (q (w 0x1fbc3408a69100e 0x11403b8489001e 0x15a01fc009007e 0xe6c1854051805a) (w 0x9841cd8e3e80af 0x17444728493001e 0x1e94004803f025a 0x371c2e888e504c2)))))))) (q (q (q (q (q (q (q (w 0x1d9a007c8070fde 0xfc007807783a2 0x3e3f788071b8e 0x9740b7807d11a9) (w 0x1143f78261025a 0x1dc01f8807001e 0x1fbc4038dc7007e 0x11604884ec801f)) (q (w 0x17446e386231cf1 0x201c004803f0fde 0xcfc19a400f801e 0x17443118530807f) (w 0x47c004880500a2 0x21ec44687f280a3 0x14600480510906 0x65c5f78217060d))) (q (q (w 0x17242e282d90a16 0x1b2470f876880ef 0x102c487845511d2 0x3c0288173021a) (w 0x1bdc32e835e8103 0x9843a6808100f2 0x744004849300a2 0x97449188d480f3)) (q (w 0x14400782610e9a 0x1e4040c1d10fba 0x45c42f81ce80f3 0xd7c126824f1ba2) (w 0x27542964089932e 0x278c04485d50182 0x124c3f586f30d3e 0x161c2d6800904c2)))) (q (q (q (w 0x1f743f3877100a2 0x1e604080790e56 0x1842040c1b511cd 0x1dc42c385ad0baa) (w 0x1bcc4f1869f0fce 0x1442e886230102 0x243f687dd0fd6 0x2413084930112)) (q (w 0x31bc5a1409580a2 0x254268841d091e 0x2413087dd00f2 0x250203cc051001e) (w 0x1440b9802303a2 0x1e3c1894023801e 0x1bcc4f18221003a 0x161c03c8173184a))) (q (q (w 0x256004800f00a2 0x89c04cc2530a59 0x1a7c2e885f30916 0x1bcc4f18221003a) (w 0x109408640a38516 0x1c54608808301c6 0xa342e888e504c2 0x161c0b98c250162)) (q (w 0x296011800f00a2 0x54c368865f099d 0x29424580a3079e 0x2c4142828b012a) (w 0x161c0b985ad184a 0x3c37989e30d3e 0x8c03c822100a2 0x122c03880988047))))) (q (q (q (q (w 0x29a434f85d10be6 0x278c110801d0d02 0x8a038c28b0de6 0x984249808903a2) (w 0x36f2011c0510012 0x5e42bd89dd0506 0x123c21084bf045e 0x8c00684d102e6)) (q (w 0x1e42e886370012 0x2992011c051001e 0x25640288030376 0x174431180090709) (w 0x1da04cc02300f2 0x1a045348805187a 0x2d0c20582830162 0x1074247856d1342))) (q (q (w 0x1e4011809909a2 0x144007800904c2 0x202c60d829a8047 0xb40e883b480ef) (w 0x2401186f313c6 0x1f7442187f280f3 0x88402d80768133 0x98403a80790132)) (q (w 0x174431188bd0c9a 0xfc203ac0090046 0x196203bc5d111ca 0x61406e82510446) (w 0x58c2f286ad099e 0x305c17482ed16ee 0x1bcc34f88bd0c9a 0x156c4c087a480f3)))) (q (q (q (w 0x174447282610a86 0x4da04cc6f313c6 0xa34383809904ca 0x2e9403b80790506) (w 0x239445e864d0e9a 0x1dc403a85870ba2 0x17543ee87ed0fce 0x8c3fa87eb0012)) (q (w 0x2ed4384407783a2 0x2c2404580910106 0x1e611082611756 0x199409c80df0751) (w 0x30440b180910e7e 0xe6403c81a3054a 0x158c2b281b70a8e 0x200c3bb880d0e9e))) (q (q (w 0x23943ba88050536 0x29a434f85d10c6e 0x88400e85870d02 0x21d203cc6f313c6) (w 0x2c46e3879f00e2 0x7442c380790812 0x24011807500ee 0xa14145873280e3)) (q (w 0x1fac0c080810162 0x1f9c3f687dd0baa 0x1a7c2e886230ee2 0x21b203bc0090de6) (w 0x1dc04a805b153a 0x188c03a858700e2 0x16e00480230ba2 0x25d2038c63504e1)))))) (q (q (q (q (q (w 0x260446a40758056 0x1d436480778ae2 0x1c1c15b826111d2 0x30414187dd051a) (w 0x44016800f00b6 0x44130859a8023 0x4600485d10c46 0x1d3c02b81210105)) (q (w 0x16c2498261101a 0x198202bc0090046 0x1e60118261005a 0x23a403a80770f41) (w 0x3c15b802304c2 0x5bc058828300b6 0x4402b80790046 0x16c6e3801080b7))) (q (q (w 0x8c02b839d00ae 0x21d202bc1d10022 0x17443118e6711ce 0x371c02b80090046) (w 0x2e0c02b40118022 0x16e57e898280af 0x16a008c01100ad 0x2ddc06840578c42)) (q (w 0x17d41c987f880eb 0x123c09d8af31122 0x2ca203bc4d104c2 0x14403b81d10432) (w 0x2400780230022 0x20c0e8812080ef 0x2fba03bc26100ee 0x1dc20e84891b9a)))) (q (q (q (w 0x1f74402868114d2 0x44004800f04c2 0x1e6058807780a2 0x123c09d820115e5) (w 0x144008800f0012 0xac61386c8812b 0x15bc2b889150476 0x38346de8707187e)) (q (w 0x2403c8283051a 0x4402884d10046 0x26604a8077001e 0x2bcc0158c2707b9) (w 0x1e41418dbd0ae2 0x3c02880230132 0xae04a80770022 0x1cac3f28c0f0621))) (q (q (w 0x1ed42a489a30dd6 0x38346de840b187e 0x13443fa80790506 0x3c015841d091e) (w 0x14413080110046 0x2c3c5f740798012 0x4bc43e879f05ba 0x2c4142828b1b8e)) (q (w 0x1dc3408a6900f2 0x3c015841d0912 0x14413080110046 0x6445c840098012) (w 0x17d44488392801f 0x4ea008c4d115e6 0x2b5c011c16102b6 0x3c0018c3f08f2))))) (q (q (q (q (w 0x243ea400f89a2 0x1d2a028cb7b0057 0xfa40bb407783a2 0x20343fe84e30226) (w 0x286c3ed40798fba 0x100c1d8876e812b 0x1f2c0d0808b04f6 0x1b202cc05300b2)) (q (w 0xe8422c81670362 0x5dc65f87cb1862 0x1f043ed82e100b2 0xcd424a844d0f86) (w 0x243d88053065a 0x166028802d0096 0x82429e8bb70a11 0x1f6c170849500b2))) (q (q (w 0x1d2c016804b0f62 0x243e187c100a2 0x21405e80ee80b3 0x1f6c3e087c300b2) (w 0x1d2c016804b0f62 0x12e0e8800900a2 0x12441fc8bdb005d 0x248c13c87b1041e)) (q (w 0x243e087c300a2 0xb403b404b8096 0x12e004804b00b3 0x22f4055864d0129) (w 0x243e087c300a6 0x8402d406d805a 0x20e406b8c31122e 0xb403680890fb6)))) (q (q (q (w 0x124c3e087c300a2 0x2403b804b0012 0x14c055820e8043 0x1f043e1805100b2) (w 0x3402cc0210012 0x144004874b005a 0x3c394400d8042 0x26c5f687cb08c2)) (q (w 0x1f0c028800d0fb6 0x164010804b0f82 0x744004874b005a 0xb43b0400d96f6) (w 0x1f4a007c02b061a 0x3400487c1111a 0x12e446875e8043 0x253c076809f196d))) (q (q (w 0x1a4c3b282df02ee 0x3c004874b10f2 0x6ac2e34051805a 0x77428982d9092a) (w 0x2c43b38283025e 0x14400c801b1436 0x22f4326874f0e9a 0x1d94007800d0072)) (q (w 0xfec01680090e96 0xb400685d10c46 0x51c0a48c6c8033 0x6e00487c315de) (w 0x1f0c00d8b130e51 0x22f432680090f82 0xfcc05780828037 0xe5408a83370e0a))))))) (q (q (q (q (q (q (w 0x19dc45e87d916c2 0x6400d808b10f2 0x7aa00dc0090f86 0x1740fb81f90372) (w 0xc643b782db05ba 0x1934311801b0092 0x1f0c00c88bd0ba2 0x243e887cd0f82)) (q (w 0x2d43ed401b801a 0x193418c8a1b05b2 0x254a01ccd13117a 0x35a43e98b2f1ae6) (w 0x6c5348d130072 0x243e187c10d02 0xc3400c800f001a 0xb84344400f8032))) (q (q (w 0x1c7422987608033 0x6e016800f001a 0x1a243ab8455075d 0x6c3b382e10dd6) (w 0x1d343a7871d0586 0xe6016800f0eca 0x1a24269846f196d 0xb0c3b38ba705c2)) (q (w 0x1c743b0801b0072 0x1d3c3a68765001e 0x12c01680090e96 0x6e016800d0e9a) (w 0xe6015802d861a 0xcc3ed84550031 0x34027837100e6 0xb0c00d87c10f86)))) (q (q (q (w 0x6600487d9001e 0x291c0b684890c85 0xe843ed845503ba 0x643e586eb0326) (w 0x34029863b02ee 0xb0c3b687c30952 0x6600487d9001e 0x7743e58a210fb5)) (q (w 0x3400c849103c2 0x3c16187c10f86 0xb401c80090fb2 0x3e00d830d0042) (w 0x33b200cc3110019 0x1e43a7401b89f2 0xc02a8cbe8043 0x267c1e28dc2805b))) (q (q (w 0xdc00640339242 0xdc1408760806f 0x4c006802d1652 0x32016c00f0032) (w 0xde3f38771070e 0xe63cf8869070d 0xb41f040499b8e 0xf44006404f801a)) (q (w 0x2022027c04f006e 0x154a028c231077e 0xc028816102be 0xe5a028c56d0026) (w 0x14e45a181ed0972 0x25c4404893904e6 0x1562b6867100a2 0x12a01bc0370fb9))))) (q (q (q (q (w 0x13c3a6800d005a 0x12e3c08766805b 0x80c00680391019 0x13e0078495005a) (w 0xdc0278dc700f1 0xb400684010406 0x1a2027c495001e 0x102c48784550f6e)) (q (w 0x166007802d021a 0x34402885b06e9 0x340278037111a 0x17613c87b0809f) (w 0x123c09d8b3d03b5 0x248c2688c8f00ba 0x34506880480d3 0x3402485d10c46))) (q (q (w 0xdc247813b02f2 0x1a415d8049801e 0x3c00c802d009e 0x35b473a842680db) (w 0x15fc3fe407782ee 0x1b4360807714da 0x13c491801900d2 0x1a4024800f005a)) (q (w 0xb400c800f009e 0x13e0a587b08093 0x24c2036c00f005a 0x25c45688413072e) (w 0x144381806d0926 0x3c00c8013021a 0xdc41f34051805a 0x3c00688cb0802)))) (q (q (q (w 0x38fa036c02d0032 0x371c43c897f00a2 0x1b402880370042 0x86024802d0296) (w 0x15e249808700ad 0x15c03bc2391649 0xb402480510042 0x8601b800f0032)) (q (w 0x260a02bc5dd0799 0xefc2aa856f0426 0xc01182a70462 0xf545ab40238026) (w 0x43402a8b430e06 0x156011892309a2 0x8c02a8077006d 0xb401080570032))) (q (q (w 0x86024800d001e 0x12540ee8401030d 0x1d3c3a6800f005a 0x3aa01bc00d0042) (w 0x1443b3814b00da 0x1d34007802d006e 0x2f3a01bc0210e9e 0x162c1e3842d0776)) (q (w 0x4c001868b073a 0x10c3b34013924e 0xd74009875700b2 0x26e460183ed0a16) (w 0x1d3c007802d0032 0xdc3af81bb0eba 0x4e010874d001a 0x6ec00980510095)))))) (q (q (q (q (q (w 0x1d3400680370ebe 0xe72009c0210e9e 0x1d9a01bc74f00d2 0x8c02a87570136) (w 0x1d3c00980370e3a 0x6400780210e9a 0x661868013805a 0x4e009830d0055)) (q (w 0x1f6a010c04f001d 0x1f043e180211b8e 0x142c21a40218012 0xa0c49a83c1182e) (w 0x2e42688dbd0f6a 0x15b404484890926 0x1f0c00780ab00a6 0x243e98d690f82))) (q (q (w 0x1e043ed400f801a 0x1f040108d69001e 0x4c00680090f86 0x3e3a9800d8032) (w 0xb9c37b824504f9 0x343fc800d0012 0x2e1c4a0400f801e 0x3400487c68027)) (q (w 0x1f6a004c00f061a 0x3e4bc800d8dd6 0x21ca00cc2b30011 0x8ac0044021823e) (w 0xae17a80088047 0x22016c1c30011 0x23e400440378396 0x12607d80088087)))) (q (q (q (w 0x22025c2cd0011 0xbec004404f85ae 0x156182800880a3 0x2202cc3170011) (w 0xb3c00440698612 0x1de168800880db 0x2203cc2d30011 0xb1c0044085858a)) (q (w 0x2261198008810f 0x2204ac2f90011 0x64079409985ee 0x27e55d80088137) (w 0x22051caaf0011 0x2bfc00440a5925a 0x2a66a38008814f 0x22056cb4d0011))) (q (q (w 0x6417940af96da 0x2e61b68008816f 0x2205ec2c90011 0x28e400440c193fe) (w 0x3464af80088187 0x2206eca4d0011 0x6400040df95da 0x6622280088003)) (q (w 0x22071c1050011 0x32c00440e794aa 0x18c4c385468013 0x15da030c09700c2) (w 0xee40638ae70312 0xf1c5c6858a80c7 0x139204bca8d0b02 0xee4031858513a6))))) (q (q (q (q (w 0x1502031cae7165a 0x31e4c387db1a7e 0x32e24f849d0abd 0x164074c1991005) (w 0x3be10b804e81d7 0x1f0a078c1bf00b1 0x1db43e680f3870e 0x28ec3eb869481eb)) (q (w 0x3ee078849501a2 0x34c10d85610535 0x26f44c48061013a 0x201461b81810996) (w 0x200c40587c30ffe 0x278c37a88c90e9e 0x2a7401040d38de6 0x312c59f410580b2))) (q (q (w 0xc3a083cc030a16 0x1744082876d0f9a 0x3ba085c059020b 0x41c13582d90362) (w 0x1d7c51180930302 0x42c3ae874b0eca 0x3ec37985ed01a6 0x5d43d8409380b2)) (q (w 0x133c12886a481a7 0x26f40ce8989037a 0x1ddc0c0817313c2 0x200c3e18775100a) (w 0x3be37a88c90e9e 0x20c07dc2af0289 0x42e0508715020f 0x2a743c58857061d)))) (q (q (q (w 0x14c055410f8ba2 0x5cc6124053821e 0x34c07780530e96 0x125402c80930b0e) (w 0x2a7402c405381e2 0x67403a85928127 0x35c42ae828f04b2 0x215c43988751006)) (q (w 0x193436c80930f16 0x3c40688053117a 0x3cc3a54075892a 0x1d4055c76d0f9a) (w 0x3841d4407580b2 0x133435286ab0cda 0x22e42c982970796 0x1b640bd826704d2))) (q (q (w 0x7e404e855d117a 0x2624608813500c2 0x1bd44a4887912fe 0x21d43c586f313c6) (w 0x23c02c809310e6 0x90c03240d380b2 0x712000c0670002 0xa40008183002a)) (q (w 0x21e44bf8989026a 0x1f4c37989e30a86 0x1f6c4c387d91a7e 0x1f343e8874b018e) (w 0x1bcc4f180d30eda 0x6029805900ea 0x5605081071add 0x13042468a3d0b55))))))))) (q (q (q (q (q (q (q (w 0x1e745bb87150d36 0x9b414188030b86 0x13740ce88570f16 0x18142f686030d8e) (w 0x13b44014029826e 0x16400a802904c6 0xa6048810a802b 0xb640f981b1009d)) (q (w 0x252413882170b86 0x4dc30286070bda 0x21d46b880150052 0x13a402980590126) (w 0x3c4000817501a2 0x5602c808f092a 0x16842648387186d 0x1c5421284030b06))) (q (q (w 0x304404580910106 0x232443c897f1312 0x215c3c580590dea 0x16400a808f0126) (w 0x164055800100a6 0x5647a875c8003 0x162014c32d053d 0xa401a40538a5e)) (q (w 0x6c44aa803b0982 0x3c4000849500a6 0x144c02640299006 0x8407880010052) (w 0x8602c8a9d1006 0x84014c0ab00b1 0x6f40bd81228043 0x14bc0fc8989036a)))) (q (q (q (w 0x16401ac6f51292 0x442b878b047e 0x2a74010886d0eba 0x1840f5403b80b2) (w 0x7e44c481bd036a 0x278c37a89490a5e 0x1f443e6823f0de6 0x8401d87d30e96)) (q (w 0x25fc2df800100b2 0x1bd44a4801510f2 0x602c80ab00b2 0x13a00ac36100b1) (w 0x2e8421e89e1012a 0x1652010c4250806 0x202c2b08545179a 0xd40d8823f0042))) (q (q (w 0x22c45e86d903ee 0x4d406b86230c5a 0x28404185d111ca 0x1c2437989e3003a) (w 0x99c02c89890122 0xe1c4c4801504d2 0x278c00a8269003a 0x1744311862d0de6)) (q (w 0x201200ac0591312 0x18b400a885b070e 0x5602c85d10c46 0x200ec43f03f1) (w 0x863b08015802a 0x8401ac41d110d 0x16400a848f0002 0x16200ac0590156))))) (q (q (q (q (w 0x540b9894108a6 0x193422b40218ec2 0xaa201dc1370c02 0x1b82026c9470a76) (w 0x1804671873100a2 0x13422b88230c9a 0xec04580a10106 0xb5400a80210002)) (q (w 0x13600080150a26 0x17444c486230039 0x84030c05900a7 0x194026880680cb) (w 0xcc04f82a0809b 0x235402c899f1242 0x1340108001002a 0xcc0ca85fa8067))) (q (q (w 0x431d8347002a 0x8402c8053009a 0x56014802111aa 0x1d8402c8053100d) (w 0xce61189148043 0xe84046866f0a81 0x14e03087f8809b 0x195c0ab84d10065)) (q (w 0xce000874f0ba2 0x3832030c18f0e9d 0x1bf435c828304ee 0x1d5a030c4d100c2) (w 0x21e433b8061009a 0x12243aa86f313c6 0x1d3c0198355003a 0x542e886230042)))) (q (q (q (w 0x221c02c80530002 0x14c3b0401d80a6 0x1642478001006a 0x7e200ec053003a) (w 0x12241cc854704d2 0x284041820b15f6 0x262431189e30116 0x7402c85d10de6)) (q (w 0x27407040218002 0x34bc36b403382c6 0x1d82026c0030266 0xbc408440538042) (w 0x118445486890316 0x103c07687210d22 0x1d54505876508e6 0xdc467782bb1972))) (q (q (w 0x1d643a2801d0952 0x8400080150ece 0x2bd40c5406180a6 0x32dc2058a0b0eca) (w 0x54000863b1246 0x1840298021003a 0x255c1ae810080cb 0x2fc244855b005a)) (q (w 0x9e41f18b4b0dfa 0x64c3b2840b05c6 0x12a402c8cb70c96 0x543b38745003a) (w 0x1d541d080530002 0x84030875700ca 0x123c01a8052802b 0x402c8021002a)))))) (q (q (q (q (q (w 0xac29340018052 0x602a8000802b 0x760168099009d 0x39a010c41d00b1) (w 0x1a4000402986e2 0x13ec1e1804e8003 0xac42e38023015a 0x21ac5ee80270182)) (q (w 0xfaa013c2cb0ada 0x402c84910686 0xd619b806a8057 0x164248871d07d6) (w 0x502029c0830002 0x11c0188b9712d2 0x1f1a018c00101b2 0x2c8a023c70d051a))) (q (q (w 0x81c195800709aa 0x259424880d1123e 0x2efc26b8320800f 0x1902030c10308be) (w 0x196000871d09da 0x19e0488a9d0e29 0x18a42c080791b91 0x7943a7406b8772)) (q (w 0x11203ac7090f86 0x11638687c7008e 0x13846fa80dd1089 0x11403a40478ada) (w 0x1bf40c7874a808b 0x154022874f00f3 0x1364591404580d2 0xb455a86950652)))) (q (q (q (w 0x302016c491014e 0x4004408d8fae 0xe645cc8760811f 0x102c02a861f0106) (w 0x21400d8a7c8123 0xb2c01380911012 0x11400080550e1e 0x6341f5401b811e)) (q (w 0x30c3e7833f1842 0x1642488b3913ae 0x77a013c00100aa 0x30c02185390696) (w 0x124401380af18ee 0x6c63640278002 0x371200dc055100e 0x144c4108a7d010e))) (q (q (w 0x5c2ff40878002 0x144c4a9891100f6 0x1ff200bc027010e 0x1ee3a7870915b2) (w 0x21e28988590ec9 0x187c041807b09da 0x1cc00b805d029e 0x6e02280550036)) (q (w 0x449080e3022d 0x1ce02a807480bb 0x17402a814f0162 0x21408b405d808a) (w 0x11c41fb839680eb 0x4086858912e2 0x3245eb804280f7 0x1fc00183b90ec6))))) (q (q (q (q (w 0x17424980df00f6 0x6c0228001011e 0x2be426f844680bb 0xac40d38bdd027e) (w 0x540228055008e 0x5600d805d0002 0x53c30f80b10c81 0x5602a805d002a)) (q (w 0x201c3b083310fa9 0x5602a8059002a 0x20240568ccf0a71 0x36f402a808312ca) (w 0x102c00084a70ada 0x17430f810d0026 0x1ee022801500aa 0x17402a861f0c81))) (q (q (w 0x1d2c14a87648123 0x53c30f809109da 0x15402e807b0123 0x11c66782b080f7) (w 0x1740008055014e 0x6c03d8493002a 0x17402a8090802b 0x31442e84015802a)) (q (w 0x11e26183588037 0x1e202ec49104dd 0x23c30f86411312 0x102c01a407b80aa) (w 0x1344008817d098a 0x15c02a89230106 0x190403c800100b2 0x15403d89230c3e)))) (q (q (q (w 0xe42008c015008a 0x59420d40158772 0x19ac0518d2f02d2 0xd6000800306e2) (w 0x325402c80671311 0x44039805500b2 0x4602a807300f2 0x10c1f589d7007d)) (q (w 0xfe000805500b2 0x1a3c01181a90a71 0x141a58b95115e 0x446364005807e) (w 0x10da008c07300aa 0x1a40084023802a 0xa400a87788023 0x56000800306e2))) (q (q (w 0x132014c1331aed 0xfe00083710146 0xddc32986fb0f19 0x12443108011084a) (w 0x17403040458002 0x1c3c3108045063e 0x4248805500b2 0x7c0548042808b)) (q (w 0x424883b90ec6 0x245c03b89d6809b 0x17bc585806480c3 0x20c000871d004e) (w 0x7c419a404d809a 0x124403080591826 0x17441640618002 0x1540228061009a))))))) (q (q (q (q (q (q (w 0x146c53e40458002 0x222c5ee883d0182 0xb2c30a80110002 0x62026c0110002) (w 0x2cbc0b0401988d6 0x9bc1b880030146 0x176000804d105a 0xee403780a90429)) (q (w 0x1860008011135e 0x28401a84751359 0x36a033c0610106 0x4400080191912) (w 0x19c03080830142 0x1343a980350ff2 0x1f1c02a805d006a 0x6602a805d006a))) (q (q (w 0x5600082350029 0xa402c85f10239 0x5404180590142 0xc051876114c6) (w 0x114000882d06e2 0x107c03540158032 0x2a421b8b270166 0x4400083b90b62)) (q (w 0x20c050803a8053 0x11400c80150052 0xa63e38019110e 0xdc405180030045) (w 0x28401f40238002 0xa444380230106 0x28c5318019002a 0x401483710006)))) (q (q (q (w 0x1c029400380aa 0x1e04180010e3a 0xcd43bc836f177d 0x280c00f80df1742) (w 0x42488011084a 0x255411e845e802b 0x5402c802d0206 0x1c3c24880250ade)) (q (w 0x343e540198002 0xcdc2ac839910a2 0x2e841c7806d0816 0xcd4017838112aa) (w 0x20c00c8bdb0c7a 0x1c3c012856f002a 0xc008871d0922 0x23543ea400d8002))) (q (q (w 0x164006808f01f2 0xcd401b8954801b 0x37c4c7802b076e 0x560008491003e) (w 0x1f5458580a100c9 0x1c7400680150106 0x23c46a40158002 0x8e000871d0033)) (q (w 0x23c011800f0f95 0x3e001800d002a 0xc940508a1700b1 0x1a5c04140158142) (w 0x243ea8b0b1386 0x3c02c80010ec2 0x29f2006c055001a 0x144c00082cb011a))))) (q (q (q (q (w 0x401385fc801f 0xc00680e90047 0x3c418402580b2 0x9c0f387c6804f) (w 0x3c01180310106 0x144c1478858804f 0x34ac0ea80b68053 0x1f5c450829d0532)) (q (w 0x1442e584551156 0x16b400087290caa 0x1f343b6800f0a26 0x2d437485ca8057) (w 0x44422d88a105b2 0x1f2c01185130056 0xa4007801712f2 0x9c00b8083027a))) (q (q (w 0xc0118059004a 0xc2012c00d001e 0x2bd40438083002e 0x3c01180250e9e) (w 0x17a007c00d0006 0x5e000805900ae 0x1ce2011ca9d1095 0x338c6b88c83003a)) (q (w 0x16443c897f153a 0x22c2018bb30046 0x109407d888b1312 0x3400b80010022) (w 0x325446a80590006 0xc006801701d2 0x143c092401780b2 0x222c1c1898d03aa)))) (q (q (q (w 0x2c42058bdf0516 0x22f4487897d0c9a 0x1d2c65b87670d02 0x5c3a287590e9e) (w 0x13a400880010b0e 0x5e007800d0006 0x25f44198b450b69 0x284c0bc82710c5e)) (q (w 0x2c10b850b09aa 0x81c2ac88ed0ab6 0x10dc1fe803715be 0x7c06f808b07d6) (w 0x12440688059007a 0x103c003400b8002 0x2c04180a11062 0x5c007800d0006))) (q (q (w 0x31dc00240078f8e 0x34400384511786 0xc00080590922 0x4140754003801a) (w 0x221c00b800300b2 0x162001c055002e 0xa3c6bb40058036 0x441de80ce800f)) (q (w 0x410c400b8002 0x2843148082801b 0x1244c4800f8116 0x2d2c55284c0802f) (w 0x442a5854f00ee 0x3446a401b8002 0x354202400d8032 0x265c10b801100ea)))))) (q (q (q (q (q (w 0x2cb404184930002 0x7624980010ada 0x334052837f08ed 0xee403787630086) (w 0x43108011135e 0x7424988d5003f 0x360008017001a 0x26c5528b6b13ed)) (q (w 0x444d783b9003e 0x5e00084930862 0x24a2006c0030019 0x16200ec46105de) (w 0x36006801f81ea 0x4008842502f9 0x201a011c01911aa 0x109462c4005800a))) (q (q (w 0x265c4b8883d0112 0x4053801102e6 0x2b7427781f4804b 0x208c4158d51096e) (w 0xcdc1cc88331052 0x262404584070806 0x1bcc34f8011084a 0x9e02c86f51292)) (q (w 0x102014c03900b1 0x1164722878506d2 0x32c095402b88aa 0x2ec62680290056) (w 0x2c01280a7004e 0x27b400880fb084a 0x16424985d10002 0x8c001800501d6)))) (q (q (q (w 0x1600f88d5001a 0x1ed405c400b8ec2 0x36c579844f0852 0xb64141804f1c1a) (w 0x12400d812f0162 0x134401080590022 0xa0c07b400d8002 0x1f404186eb0162)) (q (w 0x1c8400687570ea6 0x13440098767003a 0x143a780110016 0x5cc4a0400b8006) (w 0x5c02d8752801b 0x2b72009c74b001a 0x49407e84eb0796 0x4c3ab8cb70dd6))) (q (q (w 0x58c2f586ad099e 0xa2c1428081056e 0x25f434f89490506 0x1a0437986f50162) (w 0x6043b0800d0ece 0x1d2c3af800b0eba 0x143a287590e9e 0x4400080590b0e)) (q (w 0x643ea40058006 0xccc1ad85ae8017 0x41dc8077010a 0x19040458096801b) (w 0x342528555017a 0xce2009c0010772 0x1fe400bc63b0792 0x4400080130556))))) (q (q (q (q (w 0x4e00588d500b2 0x1e3428f84690b95 0x12942aa80bd04fe 0x235400083b9001a) (w 0x24bc009400d8016 0x5c02c4013800a 0x4c00082ab0022 0x3d446a800d0016)) (q (w 0x320c007400d80b2 0x202a008c0011312 0x4407a40138846 0x24bc3fc401180b2) (w 0x210c4fd4017800a 0x210445e890f0c9a 0x1400b863b0816 0x210200bc00d0022))) (q (q (w 0x235200cc80b081e 0x102c0234017802e 0x1f343b687c70c76 0x116419d80590f96) (w 0x5c3e187db0f96 0x4005800d0022 0x3c02580968017 0xee4038800d8116)) (q (w 0x200c0c082170002 0x1c3c3400f80b2 0x1d8c10b805900e2 0x3400184930002) (w 0x43b1898f0772 0x1d8c00780030926 0x142498001131e 0x4a003c00b0006)))) (q (q (q (w 0x1c04180150142 0x16407a80050016 0x20c44980f4800f 0x124c000800700c6) (w 0x14005800300b2 0x2603f8008800f 0x1fe44c480a10106 0x1400580030002)) (q (w 0x31402c400d800e 0x3446a80010012 0x1c002800b0006 0x3fa000c05901ea) (w 0x20c08980e504a2 0x210400c8989082a 0x1ffc405880d0ffa 0x1c00080050eea))) (q (q (w 0x2f7c14580328013 0x2c44c480810226 0x21ec444885313f6 0x193443288730f36) (w 0x16437a8949117a 0x2408f88930106 0x1c000868112fa 0x3d4002800b0006)) (w 0x154002888700b2 0xd2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h48 h55 h59 h61 h95 h96 h97 h112 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u39 := (R u48 (R u40 (R u8 Z2020 8) 40) 48)
  have u38 := (R u48 (R u40 (R u8 Z2026 8) 40) 48)
  have u56 := (R u48 (R u40 (R u8 Z2031 8) 40) 48)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4072 u96 96),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u95 Z1160 95),(R Z2218 u111 111),Z3460⟩,⟨⟨Z492,(R Z4163 u56 56),Z492,Z492⟩,(R Z1391 u123 123),(R u63 Z2398 63),Z3737⟩,⟨Z658,(R Z1547 u96 96),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨Z935,(R u98 Z1937 98),Z3015,Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4103 u39 39),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1248,Z2257,Z3542⟩,⟨Z531,Z1415,(R u98 (R u82 Z2577 82) 98),Z3789⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),Z2794,Z3940⟩,⟨(R u18 Z974 18),Z2076,(R (R Z3118 u123 123) u128 128),Z4016⟩⟩,⟨⟨⟨Z283,Z4121,Z283,Z283⟩,(R u18 Z1290 18),(R Z2302 u61 61),Z3593⟩,⟨Z559,(R (R Z1471 u31 31) u61 61),(R Z2643 u119 119),Z3823⟩,⟨(R u95 Z762 95),Z1779,(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z1053,(R Z2111 u97 97),Z3222,Z4034⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4147,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1341,(R u48 Z2345 48),Z3639⟩,⟨Z631,Z1504,Z2693,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1874 u38 38) u39 39),Z2969,(R Z3977 u56 56)⟩,⟨(R u82 Z1108 82),(R u98 Z2163 98),Z3318,(R Z4053 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4076 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u95 Z1169 95),(R (R Z2222 u111 111) u123 123),Z3465⟩,⟨⟨(R Z510 u66 66),Z4167,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1398,Z2488,Z3747⟩,⟨Z664,(R u127 (R u95 Z1595 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3925 u96 96)⟩,⟨Z951,(R u98 Z1950 98),Z3085,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4108 u39 39),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1265,Z2269,Z3560⟩,⟨Z539,Z1429,Z2594,Z3797⟩,⟨Z722,(R u98 Z1735 98),Z2804,Z3944⟩,⟨(R u82 Z1000 82),Z2086,(R (R Z3122 u123 123) u128 128),Z4020⟩⟩,⟨⟨⟨Z341,Z4126,Z341,Z341⟩,(R u18 Z1303 18),Z2320,Z3602⟩,⟨Z565,(R u95 Z1476 95),Z2647,Z3837⟩,⟨Z804,Z1790,Z2946,Z3963⟩,⟨Z1065,Z2117,(R (R Z3226 u125 125) u128 128),Z4039⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1355,Z2363,Z3661⟩,⟨Z637,Z1513,Z2700,Z3874⟩,⟨(R u82 Z903 82),Z1882,Z2990,Z3981⟩,⟨(R u82 Z1115 82),Z2174,Z3327,Z4058⟩⟩⟩,⟨⟨⟨⟨Z88,Z4081,Z88,Z88⟩,(R (R Z1229 u72 72) u96 96),(R u48 Z2230 48),Z3491⟩,⟨Z518,Z1402,Z2525,Z3760⟩,⟨Z671,(R (R u95 Z1600 95) u96 96),(R (R Z2779 u38 38) u56 56),Z3930⟩,⟨Z962,(R (R Z2006 u104 104) u111 111),(R Z3092 u59 59),Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4112 u39 39),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1277,Z2276,Z3575⟩,⟨Z546,(R Z1441 u96 96),(R (R Z2615 u55 55) u59 59),Z3803⟩,⟨(R (R Z746 u7 7) u16 16),(R u98 Z1740 98),(R (R Z2907 u119 119) u128 128),(R Z3949 u39 39)⟩,⟨Z1023,Z2094,Z3195,Z4026⟩⟩,⟨⟨⟨Z345,Z4130,Z345,Z345⟩,(R u82 Z1322 82),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨(R Z615 u68 68),(R u95 Z1485 95),Z2678,Z3847⟩,⟨Z830,(R Z1795 u97 97),(R (R Z2959 u123 123) u125 125),Z3967⟩,⟨Z1072,(R u34 Z2131 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4044⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4155,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1367 u31 31) u59 59),Z2375,Z3706⟩,⟨Z648,Z1520,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u82 Z910 82),Z1892,Z2995,Z3985⟩,⟨Z1129,(R Z2193 u59 59),Z3337,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R Z4095 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1236,(R u48 Z2242 48),Z3536⟩,⟨Z525,Z1407,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨Z703,(R (R (R Z1630 u16 16) u24 24) u31 31),Z2787,(R Z3936 u56 56)⟩,⟨Z966,Z2064,Z3111,Z4012⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4117,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1285,Z2294,Z3582⟩,⟨Z554,Z1455,Z2623,Z3809⟩,⟨(R (R Z750 u7 7) u31 31),Z1766,(R (R Z2911 u104 104) u128 128),Z3955⟩,⟨Z1037,Z2102,(R Z3200 u61 61),(R Z4030 u56 56)⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4142,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u82 Z1329 82),(R u48 Z2332 48),Z3620⟩,⟨Z621,Z1500,Z2682,Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z3973⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R u63 (R u48 Z3270 48) 63),Z4048⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4159,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u95 Z1373 95),(R u63 (R u48 Z2385 48) 63),Z3724⟩,⟨Z653,Z1535,Z2732,Z3886⟩,⟨Z917,(R Z1900 u97 97),Z3003,Z3991⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2200,Z3424,(R (R Z4067 u39 39) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4073 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,(R (R Z2219 u111 111) u123 123),Z3462⟩,⟨⟨Z497,(R Z4164 u56 56),Z497,Z497⟩,Z1394,(R u63 Z2401 63),Z3739⟩,⟨Z659,(R Z1548 u96 96),(R (R Z2748 u119 119) u125 125),Z3922⟩,⟨Z936,(R u98 Z1938 98),Z3016,Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4104 u39 39),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1251,Z2258,Z3543⟩,⟨Z532,Z1418,(R u98 (R u82 Z2583 82) 98),Z3792⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),Z2795,Z3941⟩,⟨(R u18 Z985 18),Z2077,(R (R Z3119 u123 123) u128 128),Z4017⟩⟩,⟨⟨⟨Z293,Z4122,Z293,Z293⟩,(R u18 Z1293 18),Z2307,Z3594⟩,⟨Z560,(R (R Z1473 u31 31) u61 61),(R Z2644 u123 123),Z3830⟩,⟨(R u95 Z764 95),Z1780,(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z1058,(R Z2112 u97 97),Z3223,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4148,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1343,(R Z2354 u38 38),Z3641⟩,⟨Z632,Z1509,Z2696,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1875 u38 38) u39 39),Z2971,Z3978⟩,⟨(R u82 Z1109 82),Z2166,Z3319,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4077 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u95 Z1172 95),Z2223,Z3467⟩,⟨Z512,Z1399,Z2499,Z3756⟩,⟨Z665,(R u127 (R u95 Z1597 95) 127),Z2753,Z3926⟩,⟨Z952,(R Z1955 u104 104),Z3086,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4109 u39 39),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1268,(R Z2270 u112 112),Z3561⟩,⟨Z541,Z1430,Z2597,Z3799⟩,⟨Z723,(R u98 Z1736 98),Z2805,Z3945⟩,⟨(R u82 Z1007 82),Z2088,(R Z3123 u128 128),(R Z4022 u39 39)⟩⟩,⟨⟨⟨Z342,Z4127,Z342,Z342⟩,(R u18 Z1306 18),(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨(R Z588 u16 16),Z1478,Z2656,Z3840⟩,⟨(R (R (R Z827 u72 72) u96 96) u112 112),Z1791,Z2947,Z3964⟩,⟨Z1069,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),Z4040⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1363 u31 31) u59 59),Z2364,Z3670⟩,⟨Z638,Z1514,Z2706,Z3875⟩,⟨(R u82 Z906 82),Z1886,Z2991,Z3982⟩,⟨(R u82 Z1119 82),Z2179,Z3328,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1232 u72 72) u96 96),Z2233,Z3493⟩,⟨Z519,Z1403,(R Z2537 u97 97),Z3762⟩,⟨Z690,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2781,Z3932⟩,⟨Z963,(R (R (R Z2008 u104 104) u111 111) u119 119),(R Z3093 u59 59),(R Z4009 u56 56)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4113 u39 39),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,Z2281,Z3577⟩,⟨Z547,Z1447,(R (R Z2616 u55 55) u59 59),Z3805⟩,⟨(R (R Z747 u16 16) u31 31),(R u98 Z1742 98),(R (R Z2908 u104 104) u119 119),Z3950⟩,⟨Z1025,Z2096,Z3196,Z4027⟩⟩,⟨⟨⟨Z346,Z4131,Z346,Z346⟩,(R u82 Z1323 82),(R (R Z2328 u111 111) u125 125),Z3617⟩,⟨(R Z616 u68 68),(R u95 Z1487 95),Z2679,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1796 u97 97),(R (R Z2960 u123 123) u125 125),(R Z3969 u39 39)⟩,⟨Z1074,(R u34 Z2134 34),(R u63 Z3265 63),Z4045⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4156,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1368 95),(R Z2376 u112 112),Z3716⟩,⟨Z650,Z1525,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u82 Z912 82),Z1893,Z2997,Z3986⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R Z2195 u59 59),Z3339,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4097,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1239,(R Z2247 u36 36),Z3538⟩,⟨Z528,Z1411,(R u34 (R u18 Z2557 18) 34),Z3774⟩,⟨Z710,(R (R (R Z1631 u16 16) u24 24) u31 31),Z2788,Z3937⟩,⟨Z969,Z2065,Z3112,Z4013⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4118,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1286,(R Z2297 u61 61),Z3587⟩,⟨Z556,Z1464,Z2630,Z3813⟩,⟨(R u95 Z753 95),(R (R Z1769 u36 36) u39 39),Z2912,Z3956⟩,⟨Z1038,Z2103,(R Z3201 u61 61),Z4031⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4143,(R Z351 u72 72),(R Z351 u72 72)⟩,(R u82 Z1332 82),(R u48 Z2333 48),Z3632⟩,⟨Z622,Z1501,Z2690,Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1850 u68 68) u104 104),Z2965,Z3974⟩,⟨(R u18 Z1094 18),(R u98 Z2154 98),(R u63 Z3271 63),Z4049⟩⟩,⟨⟨⟨(R u65 Z452 65),Z4160,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u95 Z1379 95),(R u63 (R u48 Z2388 48) 63),Z3730⟩,⟨Z654,Z1536,Z2733,Z3918⟩,⟨Z922,(R Z1901 u97 97),Z3004,(R Z3993 u39 39)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2205,Z3434,(R Z4068 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4074 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z1163 95),(R Z2220 u123 123),Z3463⟩,⟨⟨Z504,Z4165,Z504,Z504⟩,Z1395,(R u48 (R u40 Z2446 40) 48),Z3741⟩,⟨Z660,(R u127 (R u95 Z1592 95) 127),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨Z937,(R u98 Z1948 98),Z3017,Z3998⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4106 u39 39),(R Z139 u68 68),(R Z139 u68 68)⟩,Z1254,Z2259,Z3553⟩,⟨Z533,Z1420,(R u98 (R u82 Z2586 82) 98),Z3793⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),Z2799,Z3942⟩,⟨(R u82 Z997 82),Z2080,(R (R Z3120 u123 123) u128 128),Z4018⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4123,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R u18 Z1297 18),Z2309,Z3595⟩,⟨Z562,(R u95 Z1474 95),(R (R Z2645 u119 119) u123 123),Z3833⟩,⟨(R u95 Z767 95),Z1781,(R (R Z2935 u59 59) u61 61),Z3961⟩,⟨Z1059,(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4149,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1344,Z2361,Z3642⟩,⟨Z633,Z1510,Z2697,Z3868⟩,⟨(R u82 Z901 82),Z1880,Z2972,Z3979⟩,⟨(R u82 Z1113 82),Z2170,Z3323,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4078 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1212,(R u48 Z2224 48),Z3488⟩,⟨Z513,Z1400,Z2511,Z3758⟩,⟨Z666,(R u127 (R u95 Z1598 95) 127),Z2762,(R Z3928 u39 39)⟩,⟨Z953,Z1997,Z3087,Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4110 u39 39) u56 56),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1271,(R Z2271 u112 112),Z3572⟩,⟨Z542,Z1436,Z2598,Z3800⟩,⟨Z724,(R u98 Z1737 98),Z2898,(R Z3946 u96 96)⟩,⟨(R u82 Z1009 82),Z2091,Z3177,Z4023⟩⟩,⟨⟨⟨Z343,Z4128,Z343,Z343⟩,(R u82 Z1316 82),(R Z2324 u111 111),Z3614⟩,⟨(R Z613 u68 68),Z1479,(R (R Z2670 u36 36) u56 56),Z3841⟩,⟨(R (R (R Z828 u72 72) u96 96) u112 112),Z1792,Z2948,Z3965⟩,⟨Z1070,(R u34 Z2122 34),(R Z3229 u128 128),Z4042⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4153,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1364 u31 31) u59 59),Z2365,Z3697⟩,⟨Z645,Z1515,Z2710,Z3880⟩,⟨(R u82 Z907 82),Z1887,Z2992,Z3983⟩,⟨(R u82 Z1120 82),Z2185,Z3333,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4091,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1233 u72 72) u96 96),(R u48 Z2235 48),Z3495⟩,⟨Z522,Z1404,(R Z2538 u97 97),Z3763⟩,⟨(R (R Z695 u6 6) u16 16),(R (R Z1628 u24 24) u31 31),Z2782,Z3934⟩,⟨Z964,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z3094 u59 59),(R Z4010 u56 56)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4114,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1282,Z2283,Z3578⟩,⟨Z548,Z1452,(R (R Z2619 u55 55) u59 59),Z3806⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3951⟩,⟨Z1027,Z2097,(R Z3198 u61 61),Z4028⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4132,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u82 Z1325 82),Z2329,Z3618⟩,⟨(R Z617 u68 68),Z1490,Z2680,Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1827 98),(R (R Z2961 u123 123) u125 125),Z3970⟩,⟨Z1076,(R u98 Z2145 98),(R u63 (R u48 Z3267 48) 63),(R Z4046 u56 56)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4157,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1370,(R Z2377 u112 112),Z3719⟩,⟨Z651,Z1533,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u82 Z914 82),Z1894,Z2998,(R Z3987 u96 96)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2196 u59 59),Z3341,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4099,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1242,Z2252,Z3539⟩,⟨Z529,Z1412,(R u34 (R u18 Z2560 18) 34),Z3784⟩,⟨Z713,(R (R Z1632 u16 16) u24 24),Z2789,Z3938⟩,⟨Z970,Z2067,Z3113,Z4014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4119,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1287,(R Z2299 u61 61),Z3589⟩,⟨Z557,(R (R Z1469 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3816⟩,⟨(R u95 Z756 95),Z1777,Z2922,(R Z3957 u56 56)⟩,⟨Z1039,Z2106,Z3220,Z4032⟩⟩,⟨⟨⟨Z406,(R Z4145 u56 56),Z406,Z406⟩,(R u82 Z1334 82),Z2339,Z3633⟩,⟨Z628,Z1502,Z2691,Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2966,Z3975⟩,⟨(R u82 Z1103 82),(R u98 Z2157 98),(R u63 (R u48 Z3274 48) 63),(R Z4050 u96 96)⟩⟩,⟨⟨⟨Z455,Z4161,Z455,Z455⟩,Z1381,(R u63 (R u48 Z2392 48) 63),Z3733⟩,⟨Z656,Z1545,Z2736,Z3919⟩,⟨Z924,(R Z1903 u97 97),Z3007,(R Z3994 u39 39)⟩,⟨(R u95 Z1157 95),Z2211,Z3452,(R Z4069 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4075 u56 56) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z1166 95),(R (R Z2221 u111 111) u123 123),Z3464⟩,⟨⟨(R Z509 u66 66),Z4166,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1397,(R u48 (R Z2458 u16 16) 48),Z3745⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),(R Z2751 u125 125),Z3924⟩,⟨Z950,(R u98 Z1949 98),Z3071,Z4003⟩⟩,⟨⟨⟨Z194,(R Z4107 u39 39),Z194,Z194⟩,Z1256,Z2265,Z3559⟩,⟨Z536,Z1424,(R u98 (R u82 Z2587 82) 98),Z3794⟩,⟨Z721,(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z2802,Z3943⟩,⟨(R u82 Z998 82),Z2083,(R Z3121 u123 123),(R Z4019 u96 96)⟩⟩,⟨⟨⟨Z340,Z4125,Z340,Z340⟩,(R u18 Z1299 18),Z2311,Z3596⟩,⟨Z564,(R u95 Z1475 95),(R (R Z2646 u119 119) u123 123),Z3835⟩,⟨(R Z772 u111 111),Z1789,(R (R Z2938 u59 59) u61 61),Z3962⟩,⟨Z1064,(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128),(R Z4038 u39 39)⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4150,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1349,Z2362,Z3651⟩,⟨Z634,Z1512,Z2699,Z3873⟩,⟨(R u82 Z902 82),Z1881,Z2989,Z3980⟩,⟨(R u82 Z1114 82),Z2172,Z3325,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4079 u39 39),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1215,(R u48 Z2229 48),Z3489⟩,⟨Z517,Z1401,Z2512,Z3759⟩,⟨Z670,(R u127 (R u95 Z1599 95) 127),(R (R Z2776 u38 38) u56 56),Z3929⟩,⟨Z961,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3091,Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4111 u39 39),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1274,(R Z2275 u112 112),Z3574⟩,⟨Z545,Z1440,Z2604,Z3801⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1739 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3947⟩,⟨(R u82 Z1011 82),Z2093,Z3194,Z4024⟩⟩,⟨⟨⟨Z344,(R Z4129 u56 56),Z344,Z344⟩,(R u82 Z1319 82),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z614,(R u95 Z1484 95),(R (R Z2673 u36 36) u56 56),Z3842⟩,⟨(R (R (R Z829 u72 72) u96 96) u112 112),(R Z1794 u97 97),Z2958,(R Z3966 u96 96)⟩,⟨Z1071,(R u34 Z2125 34),(R u63 Z3235 63),Z4043⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z4154 u56 56),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u31 31) u59 59),Z2374,Z3704⟩,⟨Z646,Z1516,Z2719,Z3881⟩,⟨(R u82 Z909 82),Z1888,Z2994,Z3984⟩,⟨(R u82 Z1121 82),(R Z2191 u59 59),Z3335,(R Z4061 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4093,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1235,(R u48 Z2236 48),Z3496⟩,⟨Z524,Z1406,(R Z2539 u97 97),Z3764⟩,⟨Z698,(R (R Z1629 u16 16) u31 31),Z2783,Z3935⟩,⟨Z965,(R (R Z2010 u111 111) u119 119),(R Z3096 u59 59),Z4011⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4116,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1283,Z2285,Z3579⟩,⟨Z551,Z1453,(R (R Z2620 u55 55) u59 59),Z3808⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),Z1746,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3953⟩,⟨Z1032,Z2100,(R Z3199 u61 61),Z4029⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4141,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u82 Z1328 82),(R u48 Z2330 48),Z3619⟩,⟨Z618,(R Z1498 u125 125),Z2681,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1828 98),(R Z2963 u125 125),Z3971⟩,⟨(R u18 Z1081 18),(R u98 Z2148 98),(R u63 Z3268 63),Z4047⟩⟩,⟨⟨⟨(R u65 Z449 65),(R Z4158 u56 56),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u95 Z1372 95),(R Z2381 u112 112),Z3722⟩,⟨Z652,Z1534,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u82 (R Z916 u66 66) 82),Z1898,Z3001,(R Z3988 u96 96)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2198,Z3422,(R Z4065 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4101,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,Z2253,Z3540⟩,⟨Z530,Z1413,(R u34 (R u18 Z2561 18) 34),Z3787⟩,⟨Z716,(R u34 (R u1 Z1663 1) 34),Z2793,Z3939⟩,⟨(R u18 Z972 18),Z2070,Z3117,Z4015⟩⟩,⟨⟨⟨Z244,(R Z4120 u56 56),Z244,Z244⟩,Z1288,(R Z2300 u61 61),Z3591⟩,⟨Z558,(R (R Z1470 u31 31) u61 61),(R (R Z2642 u119 119) u123 123),Z3817⟩,⟨(R u95 Z758 95),Z1778,Z2932,Z3958⟩,⟨Z1043,Z2109,Z3221,Z4033⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z4146 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1337,(R u48 Z2341 48),Z3635⟩,⟨Z630,Z1503,Z2692,Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),Z1872,Z2968,Z3976⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3317,Z4051⟩⟩,⟨⟨⟨Z486,(R Z4162 u56 56),Z486,Z486⟩,(R u95 Z1384 95),(R u63 Z2394 63),Z3735⟩,⟨Z657,Z1546,Z2745,Z3920⟩,⟨Z934,(R u98 Z1936 98),Z3013,Z3995⟩,⟨Z1158,(R (R Z2217 u111 111) u123 123),Z3456,(R Z4071 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
