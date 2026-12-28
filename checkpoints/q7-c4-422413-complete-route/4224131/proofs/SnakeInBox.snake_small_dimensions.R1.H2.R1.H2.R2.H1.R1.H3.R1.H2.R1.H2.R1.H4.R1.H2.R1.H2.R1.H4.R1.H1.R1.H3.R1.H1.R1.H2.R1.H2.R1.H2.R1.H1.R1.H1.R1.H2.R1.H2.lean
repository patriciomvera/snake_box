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
private def s2253289 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 981897982156300426) (lf 139104597409980) (lf 138555109113976)) (node (lf 972878685320454292) (lf 5973385241) (lf 3424599) (lf 972878685320454292)) (node (lf 58827831894059) (lf 958565) (lf 13825703964) (lf 58827831894059)) (node (lf 1414163272302936090) (lf 16175169712) (lf 16241279030) (lf 1414163272302936090))) (node (node (lf 13356032135) (lf 50033618214931) (lf 3482023) (lf 13356032135)) (node (lf 10478164998020038606868) (lf 50033349713947) (lf 3424615) (lf 10478164998020038606868)) (node (lf 20267261994) (lf 127558852591782) (lf 827422) (lf 20267261994)) (node (lf 1548449) (lf 68727597867123) (lf 14630469699) (lf 1548449))) (node (node (lf 3422740499) (lf 1089990970819895442) (lf 3440943) (lf 3422740499)) (node (lf 1400995) (lf 68725718605853) (lf 3539315) (lf 1400995)) (node (lf 1482805) (lf 9150634525732254580904) (lf 14362632278) (lf 1482805)) (node (lf 1876173) (lf 136905641074869) (lf 14362124374) (lf 1876173))) (node (node (lf 30238650343447) (lf 48934106587159) (lf 3350935) (lf 30238650343447)) (node (lf 56628003266567) (lf 6376087583) (lf 3473791) (lf 56628003266567)) (node (lf 1396146674501828630) (lf 1639378441399468076) (lf 15435874350) (lf 1396146674501828630)) (node (lf 14564270279) (lf 136905574121656) (lf 1966309) (lf 14564270279)))) (node (node (node (lf 1204363) (lf 13758980237) (lf 1056863) (lf 1204363)) (node (lf 50031738724379) (lf 136903762043081) (lf 3490139) (lf 50031738724379)) (node (lf 7315234859) (lf 2007269) (lf 16107405340) (lf 7315234859)) (node (lf 68723570860077) (lf 1666395641519816786) (lf 1687610) (lf 68723570860077))) (node (node (lf 13624254603) (lf 102158438002440724053245970) (lf 3162391) (lf 13624254603)) (node (lf 8117414157133615890572) (lf 12765570287405265141786) (lf 3211625) (lf 8117414157133615890572)) (node (lf 16174686377) (lf 1621353597059760168) (lf 1966110) (lf 16174686377)) (node (lf 12685090993) (lf 68727597867093) (lf 16912449603) (lf 12685090993))) (node (node (lf 10403094675) (lf 7852466261) (lf 3359031) (lf 10403094675)) (node (lf 1417385) (lf 12839492372788973043740) (lf 3424633) (lf 1417385)) (node (lf 7852236853) (lf 1630362445917470794) (lf 1966243) (lf 7852236853)) (node (lf 1468220762288046086) (lf 9298262528114529304756) (lf 16107880534) (lf 1468220762288046086))) (node (node (lf 47830836371475) (lf 12617996333166656798742) (lf 3227973) (lf 47830836371475)) (node (lf 3825541159) (lf 1859683) (lf 10200924184) (lf 3825541159)) (node (lf 66524279136309) (lf 139104127639757) (lf 16643981358) (lf 66524279136309)) (node (lf 58829979607051) (lf 2072701) (lf 128658296356966) (lf 58829979607051)))) (node (node (node (lf 2617434119) (lf 13893189830) (lf 1056889) (lf 2617434119)) (node (lf 50031738740763) (lf 136903761928345) (lf 3408225) (lf 50031738740763)) (node (lf 11611234445) (lf 1612345848116297766) (lf 1335326) (lf 11611234445)) (node (lf 12684992669) (lf 134706483716307) (lf 15435874362) (lf 12684992669))) (node (node (lf 11476885643) (lf 133605361361107) (lf 3440927) (lf 11476885643)) (node (lf 157236471259158) (lf 120960977617098) (lf 3457387) (lf 157236471259158)) (node (lf 63225878470707) (lf 132506789404841) (lf 376867) (lf 63225878470707)) (node (lf 614467) (lf 139104933028083) (lf 1876174) (lf 614467))) (node (node (lf 12013756563) (lf 16443416787) (lf 3506487) (lf 12013756563)) (node (lf 1876141) (lf 121510733389981) (lf 3219847) (lf 1876141)) (node (lf 16443154611) (lf 130307900334283) (lf 442414) (lf 16443154611)) (node (lf 127008023060679) (lf 66528305946681) (lf 126458467762266) (lf 127008023060679))) (node (node (lf 84022336846697872777953286) (lf 118761685926038) (lf 3211591) (lf 84022336846697872777953286)) (node (lf 12416524455) (lf 106994141370980030466244642) (lf 16107372568) (lf 12416524455)) (node (lf 136901614280857) (lf 132507057627309) (lf 1687606) (lf 136901614280857)) (node (lf 113813212455051) (lf 14020102025498824900668) (lf 16108044394) (lf 113813212455051)))) (node (node (node (lf 11208351879) (lf 1728595) (lf 3326211) (lf 11208351879)) (node (lf 120407060603019) (lf 1794139) (lf 3539297) (lf 120407060603019)) (node (lf 15906250925) (lf 128108608413863) (lf 548894) (lf 15906250925)) (node (lf 139100905906333) (lf 134156727894194) (lf 16643981370) (lf 139100905906333))) (node (node (lf 112161729912970) (lf 120410953375891) (lf 3178789) (lf 112161729912970)) (node (lf 352291) (lf 1810525) (lf 3482023) (lf 352291)) (node (lf 98968060313746) (lf 136905372803241) (lf 1335354) (lf 98968060313746)) (node (lf 1679561) (lf 139104664576181) (lf 16242032754) (lf 1679561))) (node (node (lf 99516339658901) (lf 16443482325) (lf 3440955) (lf 99516339658901)) (node (lf 30239724216359) (lf 778331) (lf 3359103) (lf 30239724216359)) (node (lf 16443154581) (lf 129207784521898) (lf 14362001454) (lf 16443154581)) (node (lf 127008023044231) (lf 13872528070709319761976) (lf 136354072559706) (lf 127008023044231))) (node (node (lf 48932092846103) (lf 5973401685) (lf 3293523) (lf 48932092846103)) (node (lf 15637881001) (lf 1089999767986790562) (lf 10469228572) (lf 15637881001)) (node (lf 33539064422427) (lf 9298240007367613317292) (lf 1876022) (lf 33539064422427)) (node (lf 129207314800843) (lf 139104664527037) (lf 16644964472) (lf 129207314800843))))) (node (node (node (node (lf 1138823) (lf 1053962173263995018) (lf 139104597278908) (lf 1138823)) (node (lf 1269787) (lf 8120901657) (lf 3490135) (lf 1269787)) (node (lf 58827831861259) (lf 1876195) (lf 117658213859356) (lf 58827831861259)) (node (lf 1414162721943142426) (lf 16175136944) (lf 16643981366) (lf 1414162721943142426))) (node (node (lf 1138699) (lf 63227757748243) (lf 3514795) (lf 1138699)) (node (lf 8117414157133615939732) (lf 12765570287955625001034) (lf 3457383) (lf 8117414157133615939732)) (node (lf 20267261990) (lf 127008761233574) (lf 1875998) (lf 20267261990)) (node (lf 1515697) (lf 66528306159701) (lf 15435874371) (lf 1515697))) (node (node (lf 5570224147) (lf 5973385299) (lf 3457327) (lf 5570224147)) (node (lf 1466531) (lf 8389369941) (lf 3309941) (lf 1466531)) (node (lf 3825639475) (lf 9150666052578913616040) (lf 14631067738) (lf 3825639475)) (node (lf 1876181) (lf 139104664330421) (lf 15369683030) (lf 1876181))) (node (node (lf 47830836387863) (lf 48934106488855) (lf 3547567) (lf 47830836387863)) (node (lf 56628540137479) (lf 6376054815) (lf 3506559) (lf 56628540137479)) (node (lf 1396146674501730326) (lf 139104396091627) (lf 15704342574) (lf 1396146674501730326)) (node (lf 15638012103) (lf 136905573990584) (lf 16242221170) (lf 15638012103)))) (node (node (node (lf 1335435) (lf 15906611405) (lf 25636634718) (lf 1335435)) (node (lf 32437673615379) (lf 119311441666201) (lf 3244381) (lf 32437673615379)) (node (lf 7315365933) (lf 1892455) (lf 133051376877596) (lf 7315365933)) (node (lf 68723570860061) (lf 1666395641519816754) (lf 14362001466) (lf 68723570860061))) (node (node (lf 10403045515) (lf 120410953392339) (lf 3391773) (lf 10403045515)) (node (lf 157232243359766) (lf 121510733439179) (lf 3309929) (lf 157232243359766)) (node (lf 1466419) (lf 1621361843598295080) (lf 16241279006) (lf 1466419)) (node (lf 12416589985) (lf 68727597867061) (lf 14362984534) (lf 12416589985))) (node (node (lf 10403111059) (lf 7852499029) (lf 3408183) (lf 10403111059)) (node (lf 1482921) (lf 139103053766869) (lf 3449251) (lf 1482921)) (node (lf 12416622771) (lf 1630362445917470762) (lf 16241680498) (lf 12416622771)) (node (lf 1468229558381068294) (lf 9298276040562678857908) (lf 133055269191766) (lf 1468229558381068294))) (node (node (lf 30238650327047) (lf 12617996332616565440534) (lf 3293509) (lf 30238650327047)) (node (lf 7046766631) (lf 63229100089443) (lf 10200989720) (lf 7046766631)) (node (lf 66524279136297) (lf 139104127639725) (lf 16912449582) (lf 66524279136297)) (node (lf 1486237360089219082) (lf 68727329366109) (lf 16108011622) (lf 1486237360089219082)))) (node (node (node (lf 4764917767) (lf 113813011087502) (lf 3162371) (lf 4764917767)) (node (lf 50031738707987) (lf 1117012018962530504) (lf 3440993) (lf 50031738707987)) (node (lf 15906218155) (lf 1612345848116068390) (lf 376862) (lf 15906218155)) (node (lf 16980091053) (lf 134706483716275) (lf 15704342586) (lf 16980091053))) (node (node (lf 13624369291) (lf 120410819158163) (lf 3473695) (lf 13624369291)) (node (lf 1288081172555055126) (lf 120960977617050) (lf 3539307) (lf 1288081172555055126)) (node (lf 63225878437907) (lf 136904835915977) (lf 1335342) (lf 63225878437907)) (node (lf 680003) (lf 136905641320661) (lf 15436726374) (lf 680003))) (node (node (lf 14161240211) (lf 14832836821) (lf 3522871) (lf 14161240211)) (node (lf 1876149) (lf 139103053766813) (lf 3375485) (lf 1876149)) (node (lf 12685090997) (lf 129758144512202) (lf 475182) (lf 12685090997)) (node (lf 127008023109831) (lf 13872528070710125199448) (lf 128657491050586) (lf 127008023109831))) (node (node (lf 118207768879251) (lf 118761685827734) (lf 3342663) (lf 118207768879251)) (node (lf 15637749927) (lf 133606435250403) (lf 133051108442136) (lf 15637749927)) (node (lf 16711622825) (lf 139104127393965) (lf 14362001462) (lf 16711622825)) (node (lf 129207314784459) (lf 14020102025498824769596) (lf 136355146301546) (lf 129207314784459)))) (node (node (node (lf 13355835527) (lf 50033618231379) (lf 3350935) (lf 13355835527)) (node (lf 85772310036618) (lf 51133398278219) (lf 3162467) (lf 85772310036618)) (node (lf 15906349229) (lf 127558852821190) (lf 1687582) (lf 15906349229)) (node (lf 1135011022027194524) (lf 134156727763122) (lf 16912449594) (lf 1135011022027194524))) (node (node (lf 9597698182) (lf 133605092909203) (lf 3309861) (lf 9597698182)) (node (lf 417827) (lf 6241869909) (lf 3391859) (lf 417827)) (node (lf 133052988022946) (lf 132506789159081) (lf 1687587) (lf 133052988022946)) (node (lf 1745097) (lf 134706483601589) (lf 16644685944) (lf 1745097))) (node (node (lf 117110136348821) (lf 16443416725) (lf 3473723) (lf 117110136348821)) (node (lf 56628003282983) (lf 778327) (lf 3383707) (lf 56628003282983)) (node (lf 9002857885867424759956) (lf 1941613) (lf 14630469678) (lf 9002857885867424759956)) (node (lf 963883583378350214) (lf 136905641238745) (lf 138553095848026) (lf 963883583378350214))) (node (node (lf 828750302635278484) (lf 8120901719) (lf 3342675) (lf 828750302635278484)) (node (lf 1400875) (lf 827491) (lf 10469359644) (lf 1400875)) (node (lf 32439015923739) (lf 132507057856689) (lf 15435874358) (lf 32439015923739)) (node (lf 120410416439435) (lf 139104664395965) (lf 16913399932) (lf 120410416439435))))) (node (node (node (node (lf 1204359) (lf 14832738507) (lf 139104060407996) (lf 1204359)) (node (lf 32437673631771) (lf 136903762043093) (lf 3359067) (lf 32437673631771)) (node (lf 129204227498123) (lf 1908965) (lf 119857237147676) (lf 129204227498123)) (node (lf 1548349) (lf 132506990739632) (lf 16912449590) (lf 1548349))) (node (node (lf 5033385995) (lf 63228026183699) (lf 3547567) (lf 5033385995)) (node (lf 8117414157133615939724) (lf 12765570287955625000986) (lf 3539303) (lf 8117414157133615939724)) (node (lf 166029410254886) (lf 1908841) (lf 15435874334) (lf 166029410254886)) (node (lf 1515681) (lf 66528306159669) (lf 15704342595) (lf 1515681))) (node (node (lf 5570453523) (lf 6241820755) (lf 3522863) (lf 5570453523)) (node (lf 1859747) (lf 6241820701) (lf 3252619) (lf 1859747)) (node (lf 7852171315) (lf 1925227) (lf 15436374118) (lf 7852171315)) (node (lf 125358554317000) (lf 9298276040563618513076) (lf 126458199326806) (lf 125358554317000))) (node (node (lf 47832447000599) (lf 12617996333166656897094) (lf 3178821) (lf 47832447000599)) (node (lf 127004935774343) (lf 761945) (lf 3539327) (lf 127004935774343)) (node (lf 1396146124410372118) (lf 132507057873101) (lf 1966126) (lf 1396146124410372118)) (node (lf 15638143177) (lf 136904768684216) (lf 16644874360) (lf 15638143177)))) (node (node (node (lf 1335443) (lf 15906480269) (lf 8658067577) (lf 1335443)) (node (lf 32437673615371) (lf 136903762043033) (lf 3318163) (lf 32437673615371)) (node (lf 11879686315) (lf 57731273482279) (lf 136349911810076) (lf 11879686315)) (node (lf 12685058205) (lf 1666395641519685682) (lf 14630469690) (lf 12685058205))) (node (node (lf 11476787339) (lf 133605092925651) (lf 3359007) (lf 11476787339)) (node (lf 1288081172555055126) (lf 121510733373595) (lf 3391851) (lf 1288081172555055126)) (node (lf 32439284441139) (lf 136905372803303) (lf 16643981342) (lf 32439284441139)) (node (lf 103366442483872) (lf 112434528969722038816768052) (lf 14631419994) (lf 103366442483872))) (node (node (lf 12013723795) (lf 14564368595) (lf 3424567) (lf 12013723795)) (node (lf 1876137) (lf 121510733455517) (lf 3539321) (lf 1876137)) (node (lf 12685058227) (lf 1630362445917274154) (lf 16644333688) (lf 12685058227)) (node (lf 118211393167559) (lf 2039929) (lf 136353804124246) (lf 118211393167559))) (node (node (lf 47830836371463) (lf 119311441748167) (lf 3342661) (lf 47830836371463)) (node (lf 7046897705) (lf 106993846205060452603936802) (lf 13825671192) (lf 7046897705)) (node (lf 66524279136281) (lf 139104396091597) (lf 475190) (lf 66524279136281)) (node (lf 120410416455883) (lf 68727329366077) (lf 136354877866086) (lf 120410416455883)))) (node (node (node (lf 4765048839) (lf 13893189774) (lf 3187075) (lf 4765048839)) (node (lf 50031738707979) (lf 977398781112287384) (lf 3490145) (lf 50031738707979)) (node (lf 12685025453) (lf 1612345298024710182) (lf 442398) (lf 12685025453)) (node (lf 16980091037) (lf 134706483585203) (lf 1966138) (lf 16980091037))) (node (node (lf 13624500363) (lf 133604958691475) (lf 3490079) (lf 13624500363)) (node (lf 10805813401) (lf 120960977551514) (lf 3309933) (lf 10805813401)) (node (lf 92484965266054652776169490) (lf 136904835915945) (lf 442403) (lf 92484965266054652776169490)) (node (lf 811075) (lf 136905641320629) (lf 15705161834) (lf 811075))) (node (node (lf 14161436819) (lf 16443449557) (lf 3359035) (lf 14161436819)) (node (lf 1026919682631073954) (lf 139103053717661) (lf 3391869) (lf 1026919682631073954)) (node (lf 16443187381) (lf 129758144512170) (lf 548910) (lf 16443187381)) (node (lf 118211393151111) (lf 13872528070710125199416) (lf 16107913306) (lf 118211393151111))) (node (node (lf 118207768879239) (lf 118211594469526) (lf 3162443) (lf 118207768879239)) (node (lf 12416589993) (lf 1053968771944571042) (lf 136349643374616) (lf 12416589993)) (node (lf 16711622809) (lf 8855504637150434525356) (lf 14630469686) (lf 16711622809)) (node (lf 120410282221707) (lf 14020102025498287898684) (lf 138554169589866) (lf 120410282221707)))) (node (node (node (lf 11208417415) (lf 63227757764691) (lf 3416479) (lf 11208417415)) (node (lf 119857170497674) (lf 51133398278171) (lf 3309923) (lf 119857170497674)) (node (lf 15906218125) (lf 127558852821158) (lf 14362001438) (lf 15906218125)) (node (lf 1548473) (lf 133605831098546) (lf 1687619) (lf 1548473))) (node (node (lf 1204243) (lf 981902380739747986) (lf 3326245) (lf 1204243)) (node (lf 811043) (lf 8389369947) (lf 3424627) (lf 811043)) (node (lf 1089970077883973778) (lf 136904835670185) (lf 1687715) (lf 1089970077883973778)) (node (lf 1876169) (lf 139104933028053) (lf 16913121404) (lf 1876169))) (node (node (lf 954862087519248530) (lf 1761367) (lf 3506491) (lf 954862087519248530)) (node (lf 30239724199943) (lf 778271) (lf 3408255) (lf 30239724199943)) (node (lf 31339772796967) (lf 68726792478765) (lf 827438) (lf 31339772796967)) (node (lf 1035941177416278150) (lf 136905641238713) (lf 15436914790) (lf 1035941177416278150))) (node (node (lf 972878684850667668) (lf 5973401625) (lf 3359063) (lf 972878684850667668)) (node (lf 32438747504683) (lf 860261) (lf 10469425180) (lf 32438747504683)) (node (lf 1414163272303001642) (lf 16175169768) (lf 15704342582) (lf 1414163272303001642)) (node (lf 129206509461643) (lf 139104127525053) (lf 136355683172466) (lf 129206509461643))))) (node (node (node (node (lf 1335431) (lf 15906480331) (lf 1139544861982818492) (lf 1335431)) (node (lf 50029859676187) (lf 119311441764505) (lf 3391835) (lf 50029859676187)) (node (lf 94569476931722) (lf 1941733) (lf 128653330300956) (lf 94569476931722)) (node (lf 68723570860085) (lf 1990771) (lf 548922) (lf 68723570860085))) (node (node (lf 10403029131) (lf 102157552558725185994768402) (lf 3383707) (lf 10403029131)) (node (lf 8117414155484147122316) (lf 12765570287955624935450) (lf 3178857) (lf 8117414155484147122316)) (node (lf 16174686381) (lf 66527500754985) (lf 15704342558) (lf 16174686381)) (node (lf 1450145) (lf 68727329415221) (lf 1966147) (lf 1450145))) (node (node (lf 10134659219) (lf 7852433491) (lf 3309875) (lf 10134659219)) (node (lf 10773348927599370633250) (lf 8389369885) (lf 3375481) (lf 10773348927599370633250)) (node (lf 7852204085) (lf 59930565173323) (lf 15704809578) (lf 7852204085)) (node (lf 1630279) (lf 9150688575524852891828) (lf 128657222615126) (lf 1630279))) (node (node (lf 30238650327059) (lf 12617996333166656897046) (lf 3195205) (lf 30238650327059)) (node (lf 92370185240710) (lf 1585337443887579224) (lf 10200793112) (lf 92370185240710)) (node (lf 1515577) (lf 132507057873069) (lf 16241279022) (lf 1515577)) (node (lf 1663051) (lf 1121530463204868280) (lf 16913309820) (lf 1663051)))) (node (node (node (lf 89070240874630) (lf 113813078204559) (lf 1056893) (lf 89070240874630)) (node (lf 50029859659787) (lf 136903762026649) (lf 3375457) (lf 50029859659787)) (node (lf 12684992683) (lf 1612345848116297798) (lf 138548935098396) (lf 12684992683)) (node (lf 16980091061) (lf 1666395090623021106) (lf 1876026) (lf 16980091061))) (node (node (lf 13624270987) (lf 118211795902611) (lf 3408159) (lf 13624270987)) (node (lf 157236471259162) (lf 120410684874907) (lf 3441003) (lf 157236471259162)) (node (lf 32439284424723) (lf 132506789404873) (lf 16912449566) (lf 32439284424723)) (node (lf 581699) (lf 112434676557187076642734132) (lf 1687653) (lf 581699))) (node (node (lf 14161207443) (lf 14832804051) (lf 3473719) (lf 14161207443)) (node (lf 1482925) (lf 139103053766861) (lf 3187075) (lf 1482925)) (node (lf 12148170901) (lf 1630361895557480490) (lf 16912769148) (lf 12148170901)) (node (lf 127007486189767) (lf 66528306077785) (lf 138552827412566) (lf 127007486189767))) (node (node (lf 47832447049751) (lf 118761685926086) (lf 3162439) (lf 47832447049751)) (node (lf 11879653543) (lf 106994141352965631956762658) (lf 117657945423896) (lf 11879653543)) (node (lf 16711622837) (lf 139104396091565) (lf 548918) (lf 16711622837)) (node (lf 129206509478091) (lf 14020102025498824900700) (lf 138553901154406) (lf 129206509478091)))) (node (node (node (lf 10134610055) (lf 13893157006) (lf 3293443) (lf 10134610055)) (node (lf 120407060603027) (lf 1117012018828214424) (lf 3514795) (lf 120407060603027)) (node (lf 11879686285) (lf 128108608643271) (lf 475166) (lf 11879686285)) (node (lf 139100905971869) (lf 134156727894226) (lf 16241279034) (lf 139100905971869))) (node (node (lf 112710479093899) (lf 133605361377491) (lf 3522847) (lf 112710479093899)) (node (lf 319523) (lf 120410617757850) (lf 3342701) (lf 319523)) (node (lf 133602810945683) (lf 136905372803273) (lf 1335350) (lf 133602810945683)) (node (lf 178127595274306) (lf 139104664576213) (lf 1966286) (lf 178127595274306))) (node (node (lf 1220629) (lf 14564368533) (lf 3391803) (lf 1220629)) (node (lf 1368103) (lf 139103053652125) (lf 3416479) (lf 1368103)) (node (lf 16443220149) (lf 129758144315562) (lf 1687598) (lf 16443220149)) (node (lf 127007486173319) (lf 13872528070710125068344) (lf 133055537627226) (lf 127007486173319))) (node (node (lf 1253401) (lf 1777753) (lf 3162451) (lf 1253401)) (node (lf 15637815465) (lf 1089997568963535010) (lf 138548666662936) (lf 15637815465)) (node (lf 33539064487979) (lf 9298226494919463764140) (lf 827446) (lf 33539064487979)) (node (lf 129206375243915) (lf 139104664527069) (lf 16242311282) (lf 129206375243915)))) (node (node (node (lf 13355901063) (lf 63228026216531) (lf 3449251) (lf 13355901063)) (node (lf 1286173) (lf 51133398212635) (lf 3342691) (lf 1286173)) (node (lf 166029410254886) (lf 1044962122311188646) (lf 14630469662) (lf 166029410254886)) (node (lf 1548465) (lf 2007157) (lf 14362001475) (lf 1548465))) (node (node (lf 1812127763) (lf 1089988771796639890) (lf 3408175) (lf 1812127763)) (node (lf 1368227) (lf 6241869853) (lf 3506547) (lf 1368227)) (node (lf 133052920774802) (lf 8855486620552901755048) (lf 14362001443) (lf 133052920774802)) (node (lf 1745101) (lf 139104933028021) (lf 119861129461846) (lf 1745101))) (node (node (lf 1237015) (lf 48934106587207) (lf 3522875) (lf 1237015)) (node (lf 56628540203047) (lf 6376087639) (lf 3441023) (lf 56628540203047)) (node (lf 1396146674501828646) (lf 1639370194860933164) (lf 1876014) (lf 1396146674501828646)) (node (lf 1035945575462789254) (lf 136905574121688) (lf 15705350250) (lf 1035945575462789254))) (node (node (lf 972878685320454294) (lf 8120901717) (lf 3408215) (lf 972878685320454294)) (node (lf 32438747488267) (lf 893029) (lf 10469457948) (lf 32438747488267)) (node (lf 1414163272303001626) (lf 132506990739632) (lf 1966134) (lf 1414163272303001626)) (node (lf 129207314768011) (lf 139104597410012) (lf 138554706460786) (lf 129207314768011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10b2301c23704dd 0x132c220442d89b6 0x852303c4a10c0b 0x2440564609805a) (w 0x1322306c2d90c17 0x5c10b460f8996 0x184e179831a8c23 0x131a145c28b0389)) (q (w 0x132c2494615885a 0x174404885908927 0x185e216848e8ba3 0x109e21384d90815) (w 0x123a30cc4db098d 0x136c26c461b89b6 0x1876205848f09b3 0x128a22ac4db08a9))) (q (q (w 0x1364263461f8842 0x186630c844889b3 0x842310c1f90561 0x74c1084623838e) (w 0x189e07983428c4b 0xad4015c02b0429 0x18ae21284368c53 0x85a316c0df023d)) (q (w 0x138c205462f8032 0x102c21284e48c63 0x12e42194437886e 0xb6c2df46338886) (w 0x244057463585b2 0xb6416e851e8c6f 0x18ee08081208c73 0xfc231ec5130a2e)))) (q (q (q (w 0xeae20683ab030e 0x48a31fc14b0271 0xd8c1be46418882 0x19160ca80a48c87) (w 0xd4a323c3b10735 0x6542cd464986c6 0x193619b83de8c97 0x113224ac4970929)) (q (w 0x264007441f883e 0x136c242464f812e 0x1172329c48f0ca3 0x135c22b46558846) (w 0x122232cc42f0caf 0x150c00746558caa 0x196e32884d28a87 0x11b229cc539001d))) (q (q (w 0x197621e81b70836 0xad226fc4df0815 0xa2a32fc2cf03da 0x1084221428b850e) (w 0x198e26d84488cc3 0x1996183830907fd 0x10c4333c4cb0901 0x11f2134c2690cd3)) (q (w 0x107c218447d89b6 0x14de29b800e8cd7 0x102c22184b909c1 0x109422244438246) (w 0x19b616781c4888b 0x19be2b9827b0b05 0x1352338c47d091d 0x108c21a467389ae))))) (q (q (q (q (w 0x19d614683e28847 0x15062e1854101a9 0x100233bc465036d 0x35233cc3070612) (w 0x10f22a7c5e70a9e 0xf8a20dc0c70836 0x144007443d8762 0x5fc32b844a8bcf)) (q (w 0xec41cc467b82ca 0x19fe17983548cfb 0x11fc243c4d7090d 0x2ae33580aa88ff) (w 0x14b2340c1d3042d 0xdb41c046838822 0x1a1e20885828d0b 0x1562226c6050899))) (q (q (w 0xea302c51305c6 0x1a2610b8211005e 0x144c2ac82690161 0x1a2e0fd82b084d3) (w 0x3a346c533001d 0xb7428e453d8a7a 0xbac29342db85b6 0x1a4616e852b0d1f)) (q (w 0x1442349c2dd0a45 0x10442f6469585ba 0x48c31980b08bdb 0x3bc07983828d2f) (w 0x10d424b84e28d33 0x1a6e21b80b089c7 0xf822fcc4110bf1 0xe0a34ec3050612)))) (q (q (q (w 0x9ec2b4469f83ca 0x46c1ab46a18ab2 0x4040c046a3821e 0x132c25e46a58316) (w 0x1a9e1ad837e897b 0x112a354c1d5042d 0x131a355c4bb09ae 0xc1c1bb46ad88aa)) (q (w 0x494226815e8d5f 0x113622681248d63 0x1ac609881010d61 0x10e4359c4cf0825) (w 0xf5235ac0c70002 0xa0c1eb46b7864a 0x1aee1d0852c8d73 0x58235ec4d70975))) (q (q (w 0x492355c38b0d56 0x1aec29746bf8202 0x105420980008d77 0x10560fd82148827) (w 0xf62360c39f07e1 0x10fa1ecc1630c32 0x1b0e22b861989ae 0x1b162cc81010ad1)) (q (w 0xfca212c42508bd 0x117e20482c70316 0xbda35cc16d0d71 0x134a17bc0c50606) (w 0x108422746c788aa 0xb401783588843 0x1b2e1b183548d93 0x7e4366c2dd0a35)))))) (q (q (q (q (q (w 0xe7c1ff46cf8c72 0x1b4e16e84e68da3 0x19b236ac2dd0a29 0x1b5e158866d8596) (w 0x84234ac695001d 0x2ac0b046d9839a 0x1ac2055c16d00c2 0x186425d46b181be)) (q (w 0xe241ad86d08977 0xae41cf84028da3 0x1b7616e85268db7 0xffa258c4b90961) (w 0x128a25cc40502ae 0x108618a815f0842 0x12b2251c13102fd 0x1b8622586df89ae))) (q (q (w 0x5f2371c35b0809 0xcbc1be46e5884a 0x12b630c84ac8dcf 0x11da30cc2590809) (w 0x48223bc465099e 0x11d220ec41d087e 0xe842de4475899e 0x1bae0fc82b68dd3)) (q (w 0xada376c3bd0805 0x132c25046ef846e 0x1bc612981c48943 0x712379c1e104e1) (w 0x3dc1a046f583da 0x9d237bc37d0702 0x94c15946f983aa 0x7840e246fb838a)))) (q (q (q (w 0x107620e84568dfb 0xf2222bc2050565 0x5561ef83e502aa 0xc44320c4a10c81) (w 0x1b4636883488dff 0xf7c1f180f9067d 0x84e00b82128e03 0x1192381c6610241)) (q (w 0x11960db80010d66 0x1ace096812f0d69 0x1c161ef830902a9 0x31a383c32507c1) (w 0x9541ff465d8cba 0x1c2e12682b08e13 0x37c226c44d02c9 0x156416f855a8e1b))) (q (q (w 0xbd618182f48e1f 0xe5a388c23704e1 0x8c4159871384b2 0x1c5e0fc82108e2b) (w 0x3e41f147198aae 0x1bcc13a40f987be 0x185e30b82e68de7 0xf5a22bc457056d)) (q (w 0xe8426cc40b09b2 0x1c7630e82e68e37 0x102c151848709b9 0x1c7e16c840f057a) (w 0x19ae0b0866b0161 0xe3a1bbc20b06ed 0xe0a0bdc34f02f6 0x86c2324721865a))))) (q (q (q (q (w 0x4641bb421b8442 0x2b2391c38306fa 0x74c13a4725810a 0x1ca615e82a68e4f) (w 0x1cae10b80190d11 0xb9a015c0330055 0x138c05746538ca6 0xda41a944e38816)) (q (w 0x3541b383428e5b 0x352397c3bb0766 0x3e4380814b06ce 0x124c173473187c6) (w 0x125c31844818902 0x125c21a80b28927 0x1cce198831c886b 0x182a236c46d036d))) (q (q (w 0x12441734735886e 0xaf41f784d509ae 0x1cde26e840a8923 0x154a39cc2c70e39) (w 0x15aa39dc5130e6a 0x12461cf83b70922 0x137239ec2bd0e39 0x135620584d509ae)) (q (w 0x15ac15e84dd87de 0x1cca39fc39f076e 0x39606a837901ca 0x1cbc18d80210639) (w 0xeec1db80e50192 0x3960df82f3072e 0xf8a249c4930911 0x9c4026872f8c7e)))) (q (q (q (w 0x1cce1d982850736 0x1cfe1ad82d90e7d 0x584173861b0891 0x15ac15e851300c2) (w 0xb64095856506c6 0x9dc14384e902da 0xa1e39f839b0aa2 0x9c402f82d90e75)) (q (w 0x14cc3998569050e 0x77c10842878ab6 0x125c2414287850e 0xa1e14385568893) (w 0x60c241c42509c9 0x1b1c1fa461b8816 0x4ac2a9818b02fe 0x14cc32784fb0106))) (q (q (w 0xb2c12c856b0736 0xa1c15b82b10572 0x7f4007428786b6 0x9bc13881dd009a) (w 0xe5c1ad84908597 0x1c3c350855b06a2 0x193e1a883970766 0x193c0ff85e70565)) (q (w 0xe7412a82590596 0xa1c1a88533072e 0x193e15c871c850f 0x9c2229c46308a5) (w 0x1cf200fc26f003e 0x6c108446385b2 0xa1c2ab86c7842a 0x1be40ea82128e67))))))) (q (q (q (q (q (q (w 0x1c3c35084908427 0x9541d9801f0923 0x156c3998351072e 0x5fa143c28706b6) (w 0x7e42ab473b8316 0xa1e14387330e7f 0x14cc138804d0271 0xe5c1ce82550776)) (q (w 0x592399c28705e6 0x1ccc248474188a6 0xe5c1d9835b0ab6 0x179a248c28705e6) (w 0x124438a82b10066 0x3941cb839d04b2 0x157c299828705e6 0xd8c207856a81cb))) (q (q (w 0x9ba072c0e50aca 0x77a0eec01f03ba 0x1592143c2110d8e 0x394248c1c506ca) (w 0xb408340e58abe 0x8b414385568bcf 0x157c2b28365038a 0x1a84173473381ca)) (q (w 0x121426d848f0e62 0x15ac20782bd0546 0x9441cc856506c6 0x81c0e2822d049a) (w 0xb6439981e706a2 0x39410c855f0a66 0x136e03780ac890b 0x12142ad82310921)))) (q (q (q (w 0xf92242c55f01ca 0x3c619a831d01e2 0x6da248c10706b1 0x123c173446988d2) (w 0x194e32982a28e63 0xc6c18e802103b5 0x1d0e2f382148e67 0x189e18d86270645)) (q (w 0xd623a2c32d07bd 0xbcc00781fd0e86 0x75c31783228e87 0x1242317c2f30e86) (w 0x39c19144918402 0xcc4248800303b6 0x18ba248c2f30e66 0x8b424883670a66))) (q (q (w 0xd940e282350462 0x157c299856506ce 0x144a072c48501ca 0xec41ff44858122) (w 0x18be30483568923 0x154c3a1c0910305 0x1d260f782868e8f 0x6da3a5c091054d)) (q (w 0x5441e5446b88d6 0x102a1e5c397073a 0x4342f344e189c2 0x7bc1ab82150702) (w 0xc54075832a8bcf 0x179c2ab40eb861e 0x157c07281c50aca 0x1cc274432b8a66))))) (q (q (q (q (w 0x179e13b828304e2 0x15942af80e50ded 0x1d3e04885528e9b 0x6da3a8c10d0701) (w 0x18bc007447788ee 0x7c0ee804d0596 0xb2e299828504e2 0x1cf413b81a307c5)) (q (w 0x1c3c2b283b30702 0xdf239ec0e50532 0x125c2444753864a 0x5fc32a82a68eab) (w 0x154c351808903ce 0x53407c84fb01aa 0xae412982d5030a 0x157c29984910802))) (q (q (w 0x1cf232ac12b0766 0x39432a856b081e 0x39416582990e1e 0xb2e19583b30736) (w 0xac402882530e5d 0x1956299873f056e 0x156a241c4830815 0xecc1cd82cb0caa)) (q (w 0x1d441ab42cb8656 0x4ac07d87468657 0xb2c3a646558a26 0x120e241817e8597) (w 0xd541a980350401 0x18be0fe862e8e1f 0x15aa397c1f9050d 0x1cf615c82bd07fe)))) (q (q (q (w 0x41a39fc06f0aa1 0x60c2a94747821e 0x4ac07d87150106 0x1a8419283d28e9b) (w 0x1d32399c5690e66 0x1ccc26484cb08b2 0x1c54028800f003e 0x9541ce839f0a66)) (q (w 0xd410083970766 0x12143944201837e 0x154c22e84970912 0x9ba242c2d90caa) (w 0x12142ad448983a6 0xedc2b5820103f2 0x79c1cb839d0cfe 0xb2c07282f306a6))) (q (q (w 0x1014242856a8403 0x7140f982050ab6 0x1d1c0f3855f0402 0xbcc1ce8353006a) (w 0x14cc07282cb0cfe 0x1216196837c8403 0x103c2b483b10ad5 0xbcc1cb82010822)) (q (w 0x10bc05742018596 0xbd606282f48597 0x39a09ec0c30279 0xc241e340e7817e) (w 0xf2618483c8878f 0x41a17cc0c505f1 0x30c09f41078182 0xf1618483c4827f)))))) (q (q (q (q (q (w 0x4e209dc0c30275 0xc1c1ba41398186 0xcfe182833e86eb 0xde21a1c3050685) (w 0xc141a04379860e 0x125e061863e8683 0xca2264c0c30e8d 0x6c40f5432985fa)) (q (w 0xebe18083ae83d7 0x4d21d6c3010759 0xbfc1b040bb8176 0xd7e17f835e826b) (w 0x8a2113c1b3044d 0x6bc0e542298366 0x7260d781c88397 0xbb2177c0bd05dd))) (q (q (w 0x2f417842ed817a 0xd8620886b885e3 0x18da16cc2d90e51 0x6cc10d44cb85ba) (w 0x9a630282688437 0x220bc4170001 0x10e406340018832 0x31e21d80c68833)) (q (w 0x102a0dbc467036d 0x135c215440b89ca 0x10e6267849a8857 0x10a221dc4cf08dd) (w 0x13440db4429899e 0x119e2628468836f 0x105a234c48d08f1 0x12342354417891a)))) (q (q (q (w 0x6230800088d7 0x3a05fc0bf001d 0x30400740c5818a 0x30e061800e8183) (w 0x3a230c511001d 0x152c007446f8a8a 0x12362a4800e88f3 0x3a24dc54d001d)) (q (w 0x1c06a400f8a8e 0x2e00580d4800f 0xbba006c00d01a9 0x6d417640d5836a) (w 0xbbe0da82f085db 0xbb206ac2fb01a9 0xbec17742ed85f6 0xbc618182f885df))) (q (q (w 0x118a17cc2e309b5 0xb43464463881e 0xd041c144c5842a 0xd0635781190192) (w 0x30a267c0890e75 0xe62268c00b000e 0xe0211ec23d00aa 0x18433544d78416)) (q (w 0xc9e193865c89b7 0x144a272c1ed050d 0x114c0b045118162 0x151612787128a67) (w 0x151e1cc82510739 0x80a2a4c0af0a25 0x85c108854b805e 0xe0c08c86ae8a9b))))) (q (q (q (q (w 0x46c1ba460586fa 0x1a4000463f8806 0xa9a034c0b100da 0xb0404483f50cb6) (w 0x1cac19042c18316 0x10d621a86308cab 0x1a3232dc00108f5 0x1976005800d000e)) (q (w 0x1012335c73f0a25 0x5cc32e46af840e 0x85a35cc55f02de 0x1c4e017800303be) (w 0x144a38ac3670701 0x44c1bc4729815a 0x1cce1a983590e57 0xd7e1af846b0969))) (q (q (w 0xbc346410b8216 0x7c025868c896b 0xcc346473b84e2 0x7c15882b30096) (w 0x1b1c346473f84e2 0x2ba3a3c2af0056 0x54c32e474d810a 0xf8c1ff840306d6)) (q (w 0x1d462af83bd01f2 0x1cca31fc63f07fd 0x864138473383f2 0x10140ab83c68eaf) (w 0x157c32e415787fe 0x1d66198837c8cbb 0x10141dc81990cba 0x13ec15c836d0e7a)))) (q (q (q (w 0x63c32e473d857e 0xe0419881150eb7 0x1d761b6840106fa 0xca2114c4770451) (w 0xb5c0e240ed81da 0x94c384432985aa 0xaa23afc1570e13 0xe8426e417b82f6)) (q (w 0xaa61ad80e50ace 0x9cc137804f0481 0x744197831a89bb 0x1d8e176838a8ec3) (w 0xdf23b2c1d10635 0xbcc1e5476783c6 0x1da617983528797 0x1dae1db822d072d))) (q (q (w 0xf5a3b6c3b90731 0x12a4076c3d301da 0xb221ebc4c7036e 0x89a164c4670916) (w 0x119e1c58389008a 0x122e1b281f306a5 0x1ca2254c2390d19 0x8dc39f472980be)) (q (w 0x120624082648e7f 0x41a23bc47708cd 0x11432d476f821e 0x38c1c4838b08ce) (w 0xc3c18a8023079e 0x7c0e3868d0aa2 0x14c42aa85e704de 0x11613f827b04ee)))))))) (q (q (q (q (q (q (q (w 0x119e19181e30639 0x9ca32dc06f0161 0x1d9c137477183b2 0x1dce0f286428ecf) (w 0x10023b3c3630ece 0x1cc34647758722 0x1dd4387407380ea 0xad4029823e80eb)) (q (w 0x1dde0f286048eeb 0xe323bcc05f0ead 0x1df6159877b8432 0x1720abc36d02ad) (w 0x11e03f8081008e 0x71202ec7790549 0x1caa040c2d1059a 0x1cae1a983590416))) (q (q (w 0x1b42010c02101cd 0xacc15a821903ce 0xc74010831a8da3 0xd4a3bcc0f10043) (w 0xcdc0e2477f86ca 0xa2414281c48f03 0x1e1601881068f07 0x7123b2c3330ec9)) (q (w 0x5523c3c291051e 0x1e26196874504b2 0x1e2e0dd833702a9 0xac23c6c06f0d35) (w 0x1a8c20247758eea 0xda40e246a386d6 0x1a8c3c283588f1f 0x1e160ba83e48d47)))) (q (q (q (w 0xaca254c4a904dd 0xcb43bc4791812e 0xacc0fa873a8f27 0x7cc39641f58562) (w 0x1a8e35182b48e5b 0x1cee26f84bd0711 0x19743cac0f50705 0x2b23cbc37d06ce)) (q (w 0x664202405d80ba 0xefc32e479986d6 0x65c0cc865c8f37 0x40c11280008333) (w 0xaec236855302f6 0xd3c29885550aba 0x1e7e3a785128f3b 0x13ea1b9c3730809))) (q (q (w 0x1e8615c82bf0f32 0x19723d1c11b0805 0x18405647a586e2 0x82c10382b08f4f) (w 0x1eae16784908f53 0x1e0a3d6c05f04e9 0x1e0c3d582370f52 0xf941da87968f57)) (q (w 0xdbc200479787be 0x8f611e83968f5f 0x8423d8c2f30ef1 0x79c31147b383de) (w 0x194413282a30c47 0x1c72398c73108fa 0x6fc3ba47b584ee 0xcb418b87330e56))))) (q (q (q (q (w 0x1cce0fc82870422 0x15223dbc39f07c1 0x86415b87b98106 0x18ac23e87bb84ca) (w 0x71c1738499091e 0xc6a3dec5570422 0x78414347bf83a6 0x93431047c18422)) (q (w 0x1f160f687748f87 0x1eee10881c70f75 0xc3a3e3c113020d 0x1f260e3856105d6) (w 0x9ba3e5c2110c4a 0x1f2610c84890f92 0x108c289874f00b9 0xf8a02ec6310eaa))) (q (q (w 0x1ae432e83c18782 0x1844139474f824e 0xef438047cd83aa 0x79c3e482a28e03) (w 0x6ec38047c98f96 0x1f3e12881c48e03 0x144a02ec7b500b9 0x1a6298855500d2)) (q (w 0xe241c78145075d 0x1f461de81c4828b 0x15542ae806908d9 0x9438e842304f2) (w 0x18c43aa82a3054a 0x1002034c567043e 0x1a42ac47d386d6 0x7b43e5405d80ba)))) (q (q (q (w 0x137c0e283250942 0x158c17887650f7e 0x12240e9822b0e32 0x155c2b3855f0ab2) (w 0x19b43a8877480d3 0x94431047198abe 0x1ccc1ef815504b2 0x157c10881cf0e32)) (q (w 0x1a412e855703f2 0x1a63da805d0ab6 0x9463bc832d0ac9 0x94238cc1bf0f89) (w 0x1a63da806905e2 0x94610a802d020d 0x7e41a983590226 0x6fc30285648e67))) (q (q (w 0x12a20aac55f02aa 0x1f2c18781fb038e 0x712254c7cd05d6 0x9bc0e6866d03ea) (w 0xe7c1de83890432 0x12a419283df02aa 0x159c2b182eb0abe 0x1ccc26f84a1097a)) (q (w 0x5562ad85570ab2 0x7d60e2874f0701 0x1d3e2a8878d0a25 0x552131c2630d35) (w 0x1a42b082f70e9e 0x85a02ec7b500ba 0x74c31287cd096a 0x55604082b480d3)))))) (q (q (q (q (q (w 0x9d4288c05f0a21 0x18ac32882a30432 0x79c1738499091e 0x9dc2ab81d30c4a) (w 0x99400981ca8ca3 0x87c39841cb84ce 0x9dc32885590e63 0x9ca328c5670aae)) (q (w 0x12240e98069009e 0x1564350873080d3 0x155c02e865100d2 0x1e3a328c55b0ace) (w 0x1a34138856b045e 0x73401685110552 0x84410a835306b2 0x8be2ab87cd0abe))) (q (q (w 0x1a3410c85e70e39 0x8bc0f381fd0546 0x1d5421185570f9a 0x1a8438e422f8c62) (w 0xbdc3da822f0553 0x156c02e85690ca2 0x6ec0e684dc845f 0x7f4304835889bb)) (q (w 0x1dcc38482928bcf 0x94c3e1460986c6 0x1a843de85588ca3 0x1892398c55703f2) (w 0x9423a8c55703f2 0xd4c1ac836703f2 0x8bc0fc875105ee 0x8bc39885650aae)))) (q (q (q (w 0x1cc274422f80ba 0x1ce13b828304e6 0x1d1a128c1ef0efd 0x188415a873180a6) (w 0x64073474783f2 0x3cc3b2c2170ea3 0x1dfe3df81d30646 0x155c117878d85e2)) (q (w 0x3cc0e987648f1f 0x1ef61d083f28ecb 0x1e3e02e878f0551 0x864150872904e1) (w 0xf3c1ad83890692 0x13742b287c90dee 0x157c2ad871d04ee 0x1d5421182eb0aae))) (q (q (w 0x137c25e84a10c62 0x15a42b087370dbe 0xf3c25442a18ace 0x9dc02282190712) (w 0x155c15082990e3a 0x137c25e84a105d6 0xaa42b385690ac2 0x6dc23840458ac6)) (q (w 0x8bc3c78044836f 0x64c3ad404580ba 0x8be04180ae80bb 0x802150c05d0805) (w 0x8d40e24471839a 0x11ac26183ac8953 0x137610286f0875b 0xeb60a482490759))))) (q (q (q (q (w 0x1ca611683b3072d 0xeb61fa83ad07dd 0x156a238c47104dd 0x81c1be471f8e3e) (w 0x1e3e19686250eb7 0x1d1424483910f7d 0xcdc30247c3865a 0x185c31b47c9838a)) (q (w 0xd5c3e684c48c2f 0x1316238823b01ca 0x1d223d8c32d0f61 0x3d43d247498372) (w 0xdf41c18605076a 0x3d6196874507ca 0x1c4c1018231072d 0x1f240dd83b3050e))) (q (q (w 0xcdc0fe84c48e27 0x8ec3e687970d1a 0x8dc38f47a588e2 0xc3c13883470432) (w 0xd1e10881c70a22 0xa8c01e82430451 0x7b40f8855b0d1a 0xdf4192834703ce)) (q (w 0x15542ae83ad06b6 0x134c3e6825d070e 0x18c43aa8423084e 0x1f0c2b084df0942) (w 0x15a413b87a50ac6 0x1ca43e4403d8aae 0xbd42b5855f007a 0x15a413b87c30f4a)))) (q (q (q (w 0x3940fa403d8aae 0x1d243cb83370672 0x7d62ab855f0f62 0x154404780e30001) (w 0x97c19283130a26 0xa8c153837d0442 0x11b42ad81e7040e 0x15740dc84e5050e)) (q (w 0x156413c85310aaa 0x1d5425087130ac2 0x3d417a863109be 0x9dc01e855f03ea) (w 0x11438e85570ad2 0x67c200403d8aca 0x157c3c1836d0702 0x139417a823c811f))) (q (q (w 0x6e40df875d0e92 0x1dcc38481c481c7 0x68c1f040f586c6 0xf820fac3370d3e) (w 0xbd432e832d0f2a 0xe6c1cb836f029a 0x94c12687090806 0x157c07180f5038a)) (q (w 0xec40fa83b1011e 0x454200408f8aae 0xdb432e80e38702 0x1dac1cc81c50296) (w 0xf8c2af87a505ea 0xf7c19b874501f2 0xdbc07141f58762 0x9f427481710cba))))))) (q (q (q (q (q (q (w 0x3e438e81f50ab2 0xf41d8808f07c6 0x155c2b280450ad2 0x18942a58216807b) (w 0x8b4100408f83a6 0xa4a071c55f038a 0x15320b8c1b9037e 0x38a0fac1b9039a)) (q (w 0x842071c4c503de 0x7343e68217096a 0x38e238823b01c6 0x44033802308c9) (w 0x1540af81610d1a 0xe641cb85510256 0x144c1f7839f07a2 0x15742af86f706b6))) (q (q (w 0x107c1e685310aaa 0x1f3439b867309be 0x123c17a82e704fe 0x155c03480e3084e) (w 0x8e10383408023 0x1532008c0110ad5 0x440dc81cd0c06 0x4e2008c55701c6)) (q (w 0x19ac0584069829a 0x1d6c30240e38a26 0x8861e682a88403 0x882011c0230ded) (w 0x159402287b50022 0x1e7c2a44011807a 0x144413a82370ab6 0x1cc17384990c56)))) (q (q (q (w 0x155c10b8211005e 0xbd43b581c484bf 0x74c37b80e506da 0xf342ab855f04be) (w 0x38e071855881cb 0x3961e680e50551 0x1bcc07a82370a99 0x1264315851104e6)) (q (w 0x844017807305ce 0x6e42af81cd042e 0x44110855701ca 0x460228565007a) (w 0xc8a01ec46b0985 0x1812022c7bf0eca 0x7b41878073864a 0x39610b8215038e))) (q (q (w 0x1d1a110c25d04d1 0xaf42ad825f8572 0x42134c5570022 0x1f2212fc55704be) (w 0xad415981ed0456 0x11da143c0af0106 0x1af414385690742 0xbac31887370846)) (q (w 0x15742af877f0ac2 0x156c16182b90aaa 0x158c2b58011057a 0x1f12143c5570ab2) (w 0x18c2748787051e 0xc6c3bc81c70442 0x974178855f065a 0x20c11982b28443))))) (q (q (q (q (w 0x640e280af0d1a 0xc6c10b8323065e 0x8643c842338abe 0x71c0eb82650d1a) (w 0x1eec0fd81ed0466 0x156c16384fb0572 0x11f42168557057a 0xb0c18583a107ae)) (q (w 0x15a42ae85550022 0xaf42ad82b90442 0xbc414385570022 0x159c2b2856b04d2) (w 0x86411782b28443 0x79c1a483eb0712 0x112436f86bd0f76 0xbac31887370846))) (q (q (w 0x156c15c82210ac2 0x158c2ab8011057a 0x15ac13482f1050e 0x3aa110c5670aca) (w 0xbac26f84a104c6 0x11ac25587930ac2 0x88413b827b0d42 0x158c178828704ba)) (q (w 0x15542ae856504d2 0x15ac2b380110586 0x184437c40eb8a26 0x25c346822183aa) (w 0xae411b868b0566 0x3ac2ab82c709f6 0x442b582bd0ab6 0x8be335826681d7)))) (q (q (q (w 0x8bc10c87b90565 0x156431884230892 0x15ac15e855b01d6 0x4417280110572) (w 0x8be126824081d7 0x74c139804f0911 0xdfc07783208467 0xd8c20281990662)) (q (w 0x3ac15c85650f1a 0x442ad82bf09f6 0x6662ac855703a6 0x98e029804b0e4d) (w 0xd4c1aa81fd020d 0x2134c3630f42 0xc3c25b8225002a 0x4d40bd81030622))) (q (q (w 0xdf40848553064a 0x79c1b68349069e 0x14c42aa82110a9a 0x158c175855b07d2) (w 0x426004803a802b 0xd6c1a4829f0a91 0x71c187832506fa 0x1b7c35e84a1002a)) (q (w 0x1cdc26f84230eaa 0x9a42b182eb0c62 0x6642b082f70aca 0x44075855b0ace) (w 0x79431340158aae 0x10ec0e541358636 0x112425f417b8cee 0xd8c0ca84048333)))))) (q (q (q (q (q (w 0xafc27d82b90aca 0x896075855b0022 0x1574318844902f5 0x6fc0ab417b8aaa) (w 0xaec185817a82af 0x159c2ad821f0022 0x7a4000417b802a 0x4c020846d0f3a)) (q (w 0x1af41338265071e 0x1cdc22487550dbe 0x5ec2b082eb0c62 0x15542ae82250ac6) (w 0x87c00882bb0a62 0xb942ad8567002a 0xbc402240158022 0x155c00a81d304be))) (q (q (w 0x1163a785588083 0x1a6418e40418082 0x3bc073417b8662 0x18c421187b883d3) (w 0x5400882b90566 0x9a60fc86a284bf 0x1b7c35e87310da1 0x9a42b182eb0e6e)) (q (w 0x5407580110572 0x1042b082f70aae 0x51200ac25f0ace 0x654201403d807a) (w 0x15340e781c5076e 0x13ec15c85570abe 0x8942b2873d057e 0x44075855b002a)))) (q (q (q (w 0xdb424886f68083 0xbd43b581f5038a 0x18c4211856501c6 0xae42ab855f0082) (w 0x89400880eb002a 0x98c308868c8083 0xd82071c1d30e4e 0x144c2a880ad0c2a)) (q (w 0xe7c0e6827500be 0xbd43b58397052e 0x20c14584e901c6 0xacc310856903da) (w 0x8dc3d582b10d16 0x4415c855f0e7e 0x155c02080eb002a 0x87c1334011808a))) (q (q (w 0x10610f8264802b 0x1160e687cd0d11 0x6e407a81e10a99 0x3ae1df83e281c7) (w 0x51619c83db0541 0x197402e83bf0805 0xdf41c1836f0252 0x82c2004145828a)) (q (w 0xce41ed81c500ba 0x7d6129855f03ca 0x1014201836d0fa1 0x157c19b833900ba) (w 0x19741df83e6844b 0xe0c1b781290d72 0x49c3cd425f86fa 0x17602e83810802))))) (q (q (q (q (w 0xfdc1b786b907c5 0x97c19c822500ba 0x8961df840080bb 0x1ae432e83bf07c1) (w 0xf9212fc1270252 0xee42014269834a 0xa3e1dc8400850f 0xdf2149c45302c5)) (q (w 0x38c0fa81c50416 0x15a40a282530abe 0x1594207856b0822 0x15a42b2856b00ba) (w 0x155c0088411081e 0xa8624287c081c7 0x97c34f42a38416 0x15940a2866d03ea))) (q (q (w 0x44207856b0abe 0x10442b440e381c6 0x15aa071c01101c6 0x103c2b4856500ba) (w 0x4607180110822 0xdf202ec17307c9 0x38e1b683ff07b6 0xf220a2c1190801)) (q (w 0xc420fac3e104aa 0x82401c425f85d2 0xb9604482a48553 0x2fa1a0c2f30c4d) (w 0x118a027c01d009e 0xbcc1ac43478506 0xf260c583f4875b 0xf46045808d0001)))) (q (q (q (w 0x14da1ebc2d50dd9 0xf9e2bc800d0016 0xf9a0f4c01903d1 0x9341cb43e7800e) (w 0x119617983f584aa 0x11b615a80530561 0x6341f3c57907cd 0x124054418d8322)) (q (w 0x4642024049814a 0x7940e24471822a 0x11f6222812088ef 0x12d6025802b0a6d) (w 0x12de32f81cf0389 0x108425fc0df0a25 0x26c0258275038e 0x7ec16e82db013e))) (q (q (w 0xbac31c82af0d9a 0x26e09886cf0dba 0x13e404b82210d29 0x5b415781fb0136) (w 0xa2c36987830a5a 0xb6c31c86cd03da 0xb7428b82dd0d26 0x133402f8532812f)) (q (w 0xe7c34a83610df2 0xe741cb812b00a2 0xc2c17a80970a56 0x5b415781fb0d9e) (w 0xa2c36987830a5a 0xb6c31c86cd03da 0x1a5204bc2dd0d26 0x1c9c13181d30c22))))))))) (q (q (q (q (q (q (q (q (w 0x7ec15780970a4a 0xb7431c86cd05b6 0x1b3431282da812f 0x88601d82148137) (w 0x18e2131c04b0d29 0x134c22f4421856e 0xe6c0c0839f08aa 0x11561ab82f701f6)) (q (w 0x58a22fc66d0565 0x12940b38453097e 0x39601180e507c6 0x1b421b0c4c706c1) (w 0x1b5225fc6df0d7a 0x131616d826f012e 0x1e0c272c7770045 0x84434982db04de))) (q (q (w 0x13a618585290d9a 0x1b3427481ed0421 0x75411044e98c72 0x13ee36682db09d2) (w 0x13ec366802b0841 0x1b5407285288843 0x964138869100be 0xc2c17a82530a8a)) (q (w 0x7340f681c5041e 0x13a431c84210d26 0x8a072c6cd05b6 0x12c13885290f06) (w 0x7b418580e50566 0x7ec34a8693039a 0x13a40ea86390842 0xe2a011c6cd05b6)))) (q (q (q (w 0x111431e40e58262 0xc9418784a5041f 0x7c401582b50e46 0x7540e68695038a) (w 0x8e436e8693038e 0x8c11b86910456 0x7c636682db0c72 0x1f2434a84e50f99)) (q (w 0x1a4c10881ed03f6 0x7c4366863905b6 0x8c11582390616 0x8e29482db0c72) (w 0xb6c0ea85e70d29 0x8dc17b87170d9a 0x1b3416d81f18472 0x11541a9430f8c72))) (q (q (w 0x94c0c581c50f52 0x12c02882710a2e 0x20427c802b0d2a 0xadc0418717039a) (w 0x1b3c18786210426 0xb6c349852f0046 0x8e18586390d9a 0x7c438b81cd0dad)) (q (w 0x1b3416d86930d9e 0x84436641f18c72 0x1a5433686288427 0x1a4c10981d5039a) (w 0xb6c11c80230d9a 0x10fc31e42138c72 0x84c15782ab097e 0xb6c11b852b0d22))))) (q (q (q (q (w 0x8c0f886dd0c72 0x98c13841f18616 0xacc262809703aa 0x1b3416d868b0562) (w 0x5c34440978c72 0x7360e686f3042e 0x73433680970da9 0x18e436682db0d26)) (q (w 0x1952011c1f10046 0x1b5404b866d03ca 0x14940e986930912 0x18e416d86cd0046) (w 0x7143b08134812f 0x1b3c0f682f10f06 0x8c29281d30d26 0xb6c11582370d9a))) (q (q (w 0xb6c31281358c72 0x25c01185250d9a 0x8c3128524839b 0x119a0f8c2db0d9a) (w 0x7ec17881c5009e 0x9cc0f886cf03da 0x25c11b822b039a 0x14940e986390d26)) (q (w 0x25e16d86cd0046 0x13e137804f04e5 0x1b54266816d0525 0x1aec369805f07a6) (w 0x1e0c14587270a5a 0x35c0278277026a 0xbc418d8323064a 0x74c34984090a56)))) (q (q (q (w 0x25c16d80230a4a 0x18e40fd81ed0d9e 0xe7c1b040978d9a 0x1340b1839b0cc6) (w 0x5c190869501ae 0x71410b816d03ca 0x14b436982530daa 0x1e0c14582b300be)) (q (w 0x8dc3018727098a 0x1a4c0f681fb012e 0x8c29281d30c72 0x149404d82db0d9a) (w 0x35c1ec40178046 0x8e18d8323064a 0x47a00bc2dd002d 0x26e1a58097895a))) (q (q (w 0x37c09ac6410629 0x736222812482c7 0x4e20f8c04d0185 0x84e1ce839702a2) (w 0xe72131c35d07e1 0x5441ce4293846e 0xe72157c237072e 0xabe11b82af0272)) (q (w 0x39a16dc4570df5 0xc3e18d832301e6 0x75437c824d04e5 0xd76174834e83ab) (w 0xd4a1b0c6c302f9 0xb6a1ecc3590f8e 0xc8a16dc2710de6 0x7440e2440983a6)))))) (q (q (q (q (q (w 0x11560e9830e8843 0x36e07080db0d69 0x722256c69d0bc9 0xe320dbc1af036e) (w 0x4c40af41c98d7a 0x6d417d86b4897f 0xc1c1be85e085f7 0x133616d84c5860a)) (q (w 0xc8a1b0c3610249 0x9ca00cc0190036 0x93c11f401b83a2 0x1396196831c847f) (w 0x4b6096818702f9 0xdf20efc1e303bd 0x125c1f144e9866e 0x34c23b83e089f7))) (q (q (w 0x13ec23bc139092e 0xec41cc839700aa 0xda403484008a23 0x13ec1fa85108a63) (w 0xe641cb80550a62 0x15423b45118762 0x11de1fa8399072e 0x14c61aa820706b1)) (q (w 0x179c187826d03b5 0xd9419f81070006 0x4e406780cb0372 0x41a0edc0550a62) (w 0xf840ed835303ee 0x14c409c8497019e 0xe641cb805508ee 0x9b6037826683b7)))) (q (q (q (w 0x162428d80850a01 0x11de1b38354867f 0xe5c02a81db09f5 0x1b9420541db8732) (w 0x2c003847889f7 0x1c29c45498bc6 0x152e006858f0016 0x148c003800b08c1)) (q (w 0xc722a9c523001a 0x18641e3455b85e6 0x157e3d183fe8abb 0x13fa1e2c55d0789) (w 0xd8c1bf455d857e 0x5bc0b980068ac3 0x15961ee83848ac7 0x10022b3c6e90b71))) (q (q (w 0xbac2bd45698762 0x100c10583748ad7 0xcb41bf43758802 0xefc0b783e08c0b) (w 0x185619c87948c23 0x18541f083f706f9 0xce402e46158672 0x189e1b184008c33)) (q (w 0xefc314c16f07c5 0x100a31cc6190aa6 0x1002320c3db031e 0x94c0e2836d031e) (w 0xcdc1ed85530c82 0x18e631c85230672 0x18e430886150aa5 0x154c09483828c23))))) (q (q (q (q (w 0x54c1f046158c72 0x184430a83bf0806 0x4041a541538c72 0x185615e851e8c23) (w 0x18e60f281e10c25 0xf6609c800907b1 0xbcc1cb839d076a 0x94612885288c83)) (q (w 0xbcc2918465038a 0x3c42a9465f839e 0x179a078c2f3076a 0xe6402a846105e6) (w 0x75c179865f01e2 0x11840f784a881e3 0x3c408981050ed2 0x3c60e781d70a46))) (q (q (w 0x7f40e2823508c1 0x148c07883590a62 0x3c60e781d705e6 0xecc0e281ef0c81) (w 0xbcc29180f1072e 0xbcc12840f1839e 0xaf413d8480820b 0x14a2128c52f081a)) (q (w 0x1da4128848186c6 0x147c31a846103fa 0x147410c8231046a 0x8d617983d88463) (w 0xc9426786ad07a5 0x444053802109f2 0x4ac08384c90192 0x154a088c517081a)))) (q (q (q (w 0x9ec088847702f6 0x29c27c411183fa 0xde4160811d0236 0x82053c52f06b6) (w 0x41c0bdc0c90686 0x145c08880a70cfe 0x79c0fe846100a2 0x18d4297840d046a)) (q (w 0xeec12d83b70a3e 0x8c41cb8621073e 0x4140e285450a8e 0x73c28e80f10a5a) (w 0xbcc29181d303ae 0x712053c51b038e 0xc3a078c365065e 0x41605382f30006))) (q (q (w 0x33c08341118f8e 0xe042944105820a 0x4440828553021a 0x184c179832301e6) (w 0x12041aa4105814e 0x8a088c2f3020a 0x139c13d816d00ca 0xc8c187801d00fa)) (q (w 0xe5c116851d0a2a 0xeec206814b029e 0x14b42a984650a8e 0x14a4196847701e2) (w 0x3cc29181110a5e 0xd5405386130646 0x71200ec2f3020a 0xcc04e40238666))))))) (q (q (q (q (q (q (w 0x103c2088600813b 0x9ec13e84f4814f 0x3ce14184ee81e3 0x4f2082c28309cd) (w 0x4460a8839500aa 0x3c607880f30b99 0x3ce13781e303b9 0x4f609481270aa5)) (q (w 0xe3a00ec01d0a55 0x66610f80150332 0x3a0ebc3390705 0x177c2b1800b001a) (w 0xa820eec17302de 0xa8a0fec209041a 0x15c40fe80a909ba 0x1e1c14682910afe))) (q (q (w 0x49c1f341fd8af2 0x8c62bf820d8252 0x67c0d381fd00b2 0x8d61b4840483fb) (w 0xae4163857d0b0a 0x123c09082e70202 0x2bc219842d0cc2 0x832128c08504ee)) (q (w 0x16142bf836d044a 0x7f427e8251081e 0x67c2bc8787002e 0x7f62b685150aa2) (w 0x38c2ba82d90b09 0xd5c0f3820503e6 0x3ec080857d06ca 0x10cc24386610242)))) (q (q (q (w 0x2142a880af085e 0x38e2bf85150ada 0x16142ba840f0c2d 0x15e415c83290102) (w 0x314363857084a3 0x7cc15a846d0132 0xaf42ba425b8a62 0x161420782e704b6)) (q (w 0x3ec080857d046a 0x10b4330848f0242 0x29212dc2770866 0x20c2ba82b50412) (w 0x94412d80af0c6e 0x69c0dc80e309fa 0x15b428a8551033e 0x45c01c40e384ee))) (q (q (w 0x95c05180a9004e 0x15e40cf81a7038a 0x188410d8574822f 0x38413382190ae2) (w 0x7940f083210af6 0x3fc080857d022e 0x35c33386610242 0x2c434b84310866)) (q (w 0x15b42a885770a6a 0x1e0c2b9806304ee 0x7f4275857901c6 0x1dcc2bf40e18a2a) (w 0x404207857d0b0a 0x1984247812105ce 0x7140588433085a 0x15442bc82b904a6))))) (q (q (q (q (w 0x45e13b856d0a2a 0x15d40f382bf054d 0x8642b886210f82 0x121c042827704ce) (w 0x1c942188667085e 0x14542b980630ada 0x946196857e8437 0xf8419082550df9)) (q (w 0x4042be821b04a2 0x154434b812101ae 0x1c942198661022e 0x1e0c2b980630ada) (w 0x38427e85150af2 0x1e0c2b98063022e 0x14540d1857901c6 0x38600b81fd09d6))) (q (q (w 0x3fc07e808b01b5 0x108c0908123015e 0x103c27086310cc2 0x5041df857b0b0a) (w 0x14d42b7820d065a 0x28a06dc5510aee 0x2142ba84fd0102 0x15e405786370106)) (q (w 0x5c06d857e81c7 0x68c07083e307ca 0x138a06dc56d0a2a 0x1a1c28a80e1802e) (w 0xe7c0ad411781b6 0x5fc1f980570256 0x10ac32b86730142 0x15c202bc2cb0316)))) (q (q (q (w 0xb9c13b866f008a 0x36c34382b9002e 0x15d427e80810c3a 0x15e408b8091010a) (w 0x1a1c28a80170ada 0x1b1c110404581b6 0x16c37a809c8103 0x20415480a90092)) (q (w 0x33c2bc85710056 0x69c022819f0462 0xdc04085708093 0x29402d81c50412) (w 0x67c2bc80490146 0xde0d380450462 0x100c2c282c700ad 0x8c40cf81a302b2))) (q (q (w 0x21406d8687002e 0x12602285150ada 0x124318842301c5 0x15b40cf803709fa) (w 0x69c3438515002e 0x5c3a6403781b6 0x10dc2b6851500af 0x16e06d8687002e)) (q (w 0x28c05480270071 0x33c0cf805b09fa 0x6e40d380450462 0xa401c4027806e) (w 0x2440528575056a 0x12427e81170106 0x67c01b81b9004e 0x145411880cf0ada)))))) (q (q (q (q (q (w 0x712013c045034e 0xc1c1bb40298786 0xe6170874a806f 0x1ef2022c00d09a1) (w 0xb8c1364049881a 0x5616f801480b7 0x196a04ec1bd0f15 0x2f417d40a185c6)) (q (w 0x2a60d98228814b 0x1c6a05ec1c30e01 0xbf419340db881a 0x10616f804081c7) (w 0xaca08bc58f0a95 0xbac18841418572 0x6f60fc821482b3 0xdfa0fec3070e1d))) (q (q (w 0x41a104c305060e 0x8361aa8353006a 0x126a10ac1a90801 0x1794003800b001a) (w 0x172c1d085ce8437 0x8a60fc86c68443 0x1eba118c3630701 0x312128c36f078a)) (q (w 0xc0c003800b001a 0x96e00680be84af 0x52136c3a10b05 0x8dc00f42a180c6) (w 0x9d40f086f0803f 0x94c1f142a384e2 0x8640a042a7877a 0x103426a80488283)))) (q (q (q (w 0xaa60b983e08093 0x95a0b0c13102c1 0xaa61f082a902de 0x340058007001d) (w 0x1c060400f8bbe 0x1c29e42c1801a 0xb2e2d8800d0016 0xb862d980df0ae1)) (q (w 0x75a0dbc247036d 0x1a140e242e38252 0xa9c0e242fb877a 0xbec200840306da) (w 0xf342568383066e 0x10041bd83e0854f 0xc3e330863a85f7 0x132c191c0850a09))) (q (q (w 0xbec1534327815e 0xd0e196802085f7 0xdde1c584bb023d 0xd0c23782eb01be) (w 0x40412b80270262 0x3c29c81270cba 0x1c2a480c10d96 0xefc12b800d0016)) (q (w 0xbec1cf83090762 0xa9e153812705c6 0x1eda171c10106c1 0x12f4188838b064a) (w 0x116417580df0c3e 0xd0c0be846f08b6 0x3c32e81310202 0x30408b81850d96))))) (q (q (q (q (w 0x95c022867d0a92 0x12b4006800b000e 0xa9c0c78193079a 0xa9c0c7819307ce) (w 0xe2c25e843085f7 0x404042850686c3 0x10bc32b817d02fe 0xfe41c2417f864e)) (q (w 0x4a4153833907c2 0xec41f042a785f6 0xc8e048832285f7 0x57a1bcc3dd0801) (w 0xdee06f86110dc2 0x100a1c2c19d054d 0xe161c282a707ba 0x5bc0b980810595))) (q (q (w 0xcdc1c2866d0406 0xc1c005836306da 0xa9c0b7817306de 0x5bc1b7865c8103) (w 0xdea101c2a702e6 0x11bc08b813105d6 0x11e404082030042 0x34003800f0cfa)) (q (w 0xf9c12b800b008a 0xc1c1ad836306de 0xa9c0b9816f02ce 0x1ac436581dc8103) (w 0x19f42a481170407 0x59c06180c108de 0x5bc0b9825707ce 0x80c2a440c3854e)))) (q (q (q (w 0x59c24b81070cfa 0x5bc0b9825707ce 0x1c2ee858f054e 0xa9c0b9816f0186) (w 0x77410a85608187 0x125c33e85490d62 0xc2418285dd022e 0x2040b380c30016)) (q (w 0x5bc0b9825707ce 0x6a41bf40c3854e 0x204061800d060a 0x1004153816f02e6) (w 0x204061800d0612 0xd0c153817302de 0xa9c0b7817304ae 0xa9c0b9816f0cba))) (q (q (w 0x45e09383808187 0x6a6037806109dd 0x49c15385650801 0x20604080c30326) (w 0x30e2b681010af9 0x226044809109f1 0x15ca0eec08709fd 0x6a60d484eb00c6)) (q (w 0x80e09086330995 0x37c10ac1cd0815 0xdee0808202854f 0x1e9a16dc23705b5) (w 0x7c41384385810a 0x3a40a380c683e3 0xcd402e40e98602 0x51e373832880bb)))))))) (q (q (q (q (q (q (q (w 0x12fa180c7030865 0x131c22983d5061a 0xf7a186c4270816 0x17a21cac309060a) (w 0x48c31d857d01be 0xeee00481388743 0x11aa1e2c62b0995 0x5a420d43d58586)) (q (w 0x11f420543d982d6 0x172c11080e487bb 0x1036258834a81cb 0x82215c1f908d9) (w 0x234209442d81de 0x116e19683e088b3 0x7e42df809105b1 0xc9435342d983ce))) (q (q (w 0xd940f7835688c3 0x11f61ad848488df 0x16fc31a80910905 0xf1420544818a3a) (w 0x126e1da8628878b 0x1ada254c06b0825 0xcec1c144ad873e 0x1af4041877c8677)) (q (w 0x120624087370906 0x12ee0a681510805 0xe0a263c39f0ef5 0x25430d44c9866e) (w 0x13461d88402899f 0x1b0226ac1930a81 0x138e33f81db06b6 0x712277c6bf0b8d)))) (q (q (q (w 0x141e1c0869f0416 0xe2a271c2f309c5 0x127c06382ed074e 0x36401f8001082e) (w 0x4c425f816101ba 0xc441d480e2807f 0xba406f83f10756 0xd5c1ac85c506b6)) (q (w 0x48407d80fd075a 0x103c29f859f05b2 0x17342ac85730b56 0x102c22286310eaa) (w 0x137c250842709a6 0xb662e7840f002e 0x57a1d3c1210ab1 0x10641d4c16b01b2))) (q (q (w 0x2cc033806b0826 0xe9c07f817902ee 0x167c16c8189030e 0x15642b9853f0b82) (w 0x111431884230b9a 0x103c00b840b08a6 0x171a16cc58b0b9e 0x4bc30d43ab8c76)) (q (w 0xb641d543f18116 0x103c20584450ab2 0xb662c580170b9e 0x49406e80d90149) (w 0x186c0be808d0312 0x1094222812d07e2 0xae4240408d8816 0x1ac05243f18092))))) (q (q (q (q (w 0xc340b2816b00ce 0x4c4205845301be 0x106c06c84be814b 0x294176849f07b2) (w 0x17041a283f1030e 0x3fc20584530a7e 0x1474098808d01fa 0x29408085c6814b)) (q (w 0x8840728131011a 0x137c25e82d90b96 0x162c2ac85730b9a 0x173c20780170a3a) (w 0x102c22283a6811b 0x1162052c5cf081e 0x37c22140e58116 0x103c0c3c01702d7))) (q (q (w 0x3ec2b984e30b8a 0x109c26981010b8e 0x2ba110c40f002e 0x108c11082d982f2) (w 0x2942e7840f0c62 0x2962ac858b002e 0x37406c80e50831 0x5f409681250312)) (q (w 0x102c21284450c36 0x127c074876281cb 0x37401f83d1082e 0x128c045844301be) (w 0x12f4205842508a6 0x40407e80ff09be 0x1474207813101ca 0xb642cf85c10a7e)))) (q (q (q (w 0x4c4318842301ca 0x103c04680a50b96 0x14fc2e0859f002e 0x162c2e785590ae6) (w 0x19c254403f8a3a 0x2961778310811b 0x3fc06e80d90d65 0x49c38a40e981fa)) (q (w 0x88608084fa825b 0x49216cc2f30a21 0x12b418e417782ee 0xeac177c2f30732) (w 0x105c07f84ce861b 0xe3c1d18043044e 0x11a439b86bd0716 0xd3416986e28747))) (q (q (w 0x9604a80250b7e 0x110a04ac18f09a9 0x21428e43a78822 0x51c2e443f18a06) (w 0x354308835b080a 0x6540128417093a 0xbbc0c085c707e2 0x4ac097815d01d2)) (q (w 0x14fc2e185c10b3e 0x37406b85c5070e 0xbcc36585c8804b 0x5f42e380fb01d3) (w 0x17141d380250442 0x1cdc36f865702d6 0x9620884df0c1e 0x31c17683a50715)))))) (q (q (q (q (q (w 0x22c28e40c7893a 0x48c06e80c7082e 0x5f41d480ff01fa 0x172c09884a30442) (w 0x1af42228453004a 0x5ac39b840b0cae 0x162c29f85c10b3e 0x5c01f85590ae6)) (q (w 0x1582012c5cd0822 0x48e19285c90252 0x2542a08363051d 0x158204ac1230b92) (w 0xc9404a85c9024e 0x2ce059851c812b 0x1722091c3350551 0xfc012812f8102))) (q (q (w 0x51e07e811e804b 0x2920b5c0df02ed 0x13bc1c38345012a 0x5ac0af83d9093e) (w 0x111422984a1028e 0x1734208840b09be 0x37c00b853f0b82 0x9401f858b025e)) (q (w 0x147204ac5590ae6 0x106410a80ff011a 0x2360b283a902d2 0x11142298147097e) (w 0x167c2e684110816 0x4bc098853f0b82 0x162c06f80950b96 0x5c01f85590ae6)))) (q (q (q (w 0x102c2228176812b 0x5c01285cd0822 0x57a0b4c58b0ab2 0x167c0a38169011a) (w 0x15642b9853f0b82 0x10442058453088a 0x2362c580170b9a 0x1714095815d0619)) (q (w 0xedc201414781ae 0x16fc396866d038a 0xbcc233851d0122 0x61430d83ab0b86) (w 0x57620584450b8a 0x3ec08080e90b8d 0x11142e2814702ba 0x35c26f860f0816))) (q (q (w 0x51e20883dc81d3 0xe3424f83a50835 0x31c1d1804305da 0x105c05987370d7a) (w 0x3fc07e8179018e 0x172c09881470202 0x23406e80d901d2 0x18c439b84230d7a)) (q (w 0x17042cf85cd0822 0x15642b9858b0a7e 0x2540128017007e 0x18b2012c03f025e) (w 0x6a428e403f8202 0x2561298506811b 0x2ce086811906ad 0xe041c183710f01))))) (q (q (q (q (w 0x366080817c818f 0xd3a06ec0f70c85 0x3a617587370dbe 0x4be05886330249) (w 0x51e0d781b304d5 0x18120aec62b05f1 0xa520afc11b022a 0xf8c1f0825303ca)) (q (w 0x6a403284e682d3 0x2c160406584ba 0x1d5413082a482d7 0x5de38e8631086a) (w 0x10d4224829d04cd 0x2820bcc6310e3a 0xce41be41818cd2 0x71419e82ca842b))) (q (q (w 0x94e30a852e8443 0xf920bbc09102ed 0x42c1f94261865a 0x544022410b87de) (w 0xb06048856c8553 0x28e02c81970145 0x2920cbc6c50be5 0xcc41c140a58872)) (q (w 0xbbe18080ae8597 0x123217cc1310905 0x360058007001a 0xc36098821f071d) (w 0x174a1d1c63d0a4d 0xf821d2c5f5057a 0x4043a143a7876a 0xeae086816a8753)))) (q (q (q (w 0x147a1ecc0df02b1 0x942193c58d064e 0x2042f942518326 0x149a1eec5f50be2) (w 0x95a1f7c5930c6e 0x63c12b43f1824e 0x21435244138326 0x1664300850d0a5a)) (q (w 0x106620785fa882f 0x106e2ca81010be1 0x174a221c3070419 0x18c0bc43ef87de) (w 0xd8c3ac406384fa 0x362f0800c82f3 0x94222cc0450cf9 0xd8c1064251819e))) (q (q (w 0xa5e0df829688d3 0x17d220bc4170be5 0x9ca240c59b0202 0x1c12d448d83a6) (w 0x5141ba40078016 0x5160c987d28017 0xb2a12dc55d0b19 0x183428242cb8252)) (q (w 0x3041ac44a38e4a 0x7cc39587748953 0xb7439244ad837e 0x946040825085bb) (w 0x31a17fc2ff06bd 0xb7c0cc40c781a2 0x25610480948333 0x5aa104c48b0959))))))) (q (q (q (q (q (q (w 0x55c01441138226 0xa6069866d0806 0x1d5a069c2370561 0xc8c28f42df84ee) (w 0x2640aa435f8112 0x1c7416f82a48133 0x10d402f86310eaa 0x70410386f685bf)) (q (w 0x7062a682110372 0x14e02880530739 0x140ea82410df1 0xc0c068844283ab) (w 0x13c062840881a3 0x12ca103c1d30466 0x19404642338a66 0x1894102808e80cb))) (q (q (w 0x9062108602811b 0xcb418e80ef03ad 0x5c34d40ef8686 0x5c04882a48687) (w 0x16d41bd85ac854b 0xc0c0fe44218a36 0x110e1da874483fb 0x154a153c017054d)) (q (w 0xe0c1c0833906ce 0xf1600b83c4895b 0xae4048801705bd 0x1086210855685bf) (w 0xb7e20782df0a35 0x133e10280b309ad 0xb7e2de82df0b59 0x4e226ac2a50a35)))) (q (q (q (w 0x13424b44e38476 0xe640b784e2892f 0xa92271c3e3072e 0x1c72249c51b0926) (w 0x9dc32744ef802e 0x109e00b842689f7 0xc0c06683050041 0x84c026839c860b)) (q (w 0x10c392421384e2 0x16bc280851b0152 0x13541738243002e 0x18c42438423092a) (w 0x10da021c0170e6e 0x5c2ec83270822 0x2a41c380428153 0x2a620885ba8087))) (q (q (w 0x10e15c825d0086 0x86a121c6590305 0x4a4093821b8822 0x65e208819684bb) (w 0x16b2193c4110bb1 0x10de2fc80170926 0x712243c1a70461 0xd8c0fe80750ece)) (q (w 0x108c305852880eb 0x17c2ea80170c62 0x65403a85f904e2 0xb7c02182d705aa) (w 0x86421b41fd8842 0xb540ca807503fa 0x108415c804305ae 0x93c137404385be))))) (q (q (q (q (w 0x82c1998317038a 0x104c0a2856905ea 0x3e4271816f04ae 0xec421e839507be) (w 0xd72021c2df0086 0x5c27d40758202 0xb9a021c0430152 0x48c17a41fd802e)) (q (w 0xb7c04085b685ab 0x16f2021c5890086 0x37c2bf42df881e 0x95c22c42e78bd6) (w 0xe562b385ba86bb 0x2c2056c0170159 0x5c13240b1802e 0x2be00b80ae84cb))) (q (q (w 0x99a135c01704d5 0x5c34b4267802e 0x36e00b80da8843 0x102a21bc01709b1) (w 0x5c26f440b802e 0x124e00b873688b3 0x138226ac0170c61 0x5c30d44d9802e)) (q (w 0x10d600b843489bf 0x72a008c0170021 0x5c17241cb802e 0x138600b873a85cb) (w 0x120a024c0170091 0x5c1c24483802e 0x5fe00b817e870b 0x3a2072c01701c9)))) (q (q (q (w 0x5c0bb40e9802e 0x51e00b814682ef 0x136a031c01700c5 0x5c17c44db802e) (w 0xfbe00b83ee85f3 0x4ba177c01705dd 0x5c251412f802e 0x138e00b87388947)) (q (w 0x194a27dc0170e69 0x2042ff4017802e 0xf02280c40f0bee 0x7d430c43c182de) (w 0x204065833902e6 0xce63a084a483eb 0x1960d480650a29 0xcaa063c127018d))) (q (q (w 0x18ac05841a986ce 0x2b430681dc8657 0xf8c19b87ce815b 0xc0405841dd87ca) (w 0x140e11c87268603 0x46624281190e41 0x7f2282c10109bd 0x78438b45078506)) (q (w 0x104428085fc8a1b 0x9ae0c0826a8a03 0x1d220a9c1530a59 0x147627481c5090a) (w 0xdde06f813106ed 0xdda291c13102c9 0x61c2b6453385d6 0x16321d0c3a10b22)))))) (q (q (q (q (q (w 0x1012056c4a3015a 0xdbc36584cf021e 0x7260e484928a73 0xe9a29ec2bd03f9) (w 0x12c426c43a782de 0x15063c3843c8a7f 0xdd606783bf06e9 0x7a618f81e9042d)) (q (w 0x1452177c08505dd 0x198426c40b18162 0x152604280e0863f 0xd3a2a5c6d902a9) (w 0xff401b434f8a7e 0xc3c26c40378236 0xc3e09884de8237 0x8c21fec3650a39))) (q (q (w 0x4363658469021a 0x43e202810f06a9 0x11e208ec11d0809 0x7b40fd828b0f9a) (w 0x172c26682390a96 0x17c030806f09e6 0x2142eb850b0686 0x14ac2f180830122)) (q (w 0x16042dc850101c2 0x8c211cc5970a56 0x1bf41f240dd81ba 0x9aa23cc3e1077a) (w 0x504133426b80de 0x50622c866709de 0x2a6054808105bd 0x5da133c40f0a5d)))) (q (q (q (w 0xec40054177857a 0x137e1678718899b 0x7f2279c2cf02ad 0x8ac22f450184f6) (w 0xc1c089445f8376 0xc1e1d883968227 0x117a285c40f0a79 0x1cb410441c38386)) (q (w 0x117e20784e28413 0x138e201820b0ad1 0xd320c4c18904c5 0xdc41c04097812e) (w 0xa1e0c7828684c7 0x14b21b8c4970735 0x14b224bc6830a0e 0x139c28f852f068e))) (q (q (w 0x10de0b68436868f 0x146c2d680910b11 0xeee1dd81068123 0x8fe15a823f056d) (w 0x129e0e5843b094d 0x44e1a9811306b1 0x1e0a04cc1fb0131 0xc43ba835706d2)) (q (w 0x7fc15882b5049a 0x10143b783568063 0xb3c01881f306d2 0x7ce3c387848063) (w 0x992059c4dd0165 0xd9410a41ff8ce2 0x996026813e842b 0x1634043808909fd))))) (q (q (w 0xb042ba40878646 0x85c01782068113 0xb92103c7cd0c4a 0x85e10f801508fe) (w 0xff2087c36b021d 0x13240e242b1837e 0x14242a485288583 0x13c23342cf8832)) (q (w 0x13e17981d10c72 0x8b42a383f503e1 0x7c616583f083a3 0x3d2172c56b0af9) (w 0x14340e2432389e6 0x3f18ca2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073959),(5,9335151511563211866289),(6,131953476337832),(7,1053941280395296874),(8,46),(10,12618090910408166268950),(11,4722780864069048614986),(12,127008760782983),(13,1040450275608436886),(14,129208119345182),(15,1094495120471548039),(16,127558852821160),(17,9187528014429429596364),(18,1753174),(19,1450038),(20,626472622208528145703354466485),(21,13892804747),(24,626472924439956032711961551053),(27,130307833176253),(28,12765561280205473407007),(30,7504798598752878621158330841317442),(31,11142315362309506523183),(32,12618090910408166268998),(33,1094496220117393614),(34,1026919683100868776),(35,65289816507438526505386137),(36,563016481593065532),(39,8966176092743297212554),(41,133605830647955),(43,157234122448925),(45,12617969311018801094687),(46,136904701575337),(49,576510785921212441),(50,14362542103),(52,12685041810),(57,1135039612953657449),(58,13356465085309967097903),(64,16980582641),(67,119857236664347),(68,119850391560219),(70,8634116679520659103951),(71,8634116677871190270156),(72,14631419931),(74,132505983983792),(75,3984978645766476480550),(76,8412701699742826209419),(77,3984978658960616013862),(78,9298280542513911234761),(80,157236001693727),(81,76472675473257231524511897),(82,117581244339748101895807014),(83,16913465473),(84,16174923905),(85,4464359791307088150553),(86,1288149350664626198),(87,19193389082),(88,19193577494),(89,71032804613071903653241005),(93,11289668611578937106450),(94,9335174029561080512725),(95,91819019944070),(96,94018043199622),(97,128646484713515),(98,124804368777350),(99,136905372631213),(104,1925349),(105,1094495670428688586),(106,194621209362531),(108,11585037196439035723823),(109,563016481593032760),(110,139104396075177),(112,8590188570),(113,299613227610234528381664591906),(114,174245343079359018887799839951105105870879),(115,11275657350),(116,4722884455657577725994),(117,1139547609419415733),(118,113652309276035493841911896),(119,136905372786914),(120,136353804386393),(121,8597218685024632193230),(122,9335137998015148269772),(124,136905573990569),(130,83571004612638),(131,11544125578),(132,9866174598),(133,7707632599820903803469134247395394),(134,139104396075234),(135,1139539913509404845),(136,16443400371),(137,1058470170803470504),(139,16175169709),(140,136905372786861),(141,70375925309487),(142,1139531664621674637),(145,9187577554025263235241),(150,16175161517),(151,211692274780987414),(154,463924642386927654),(156,12081062034),(157,16241819827),(158,132503232192542),(159,16241811602),(160,8080367529002049134614),(162,139104597401773),(163,188022327369750),(169,1139543208419590174),(170,8412701696994047139994),(171,9335169527061703000269),(172,13208386729564038815782),(174,1950106471098474522),(175,1121528813870096557),(176,11437499272096421175318),(177,463924642386993199),(180,9187577548526832779416),(181,1026919682631098536),(184,136354006221005),(187,4722929482856684544031),(188,1139543212648358057),(189,9150666051479267770541),(191,579421830598381365356782805023),(192,188572083085343),(195,70375656841263),(196,114852675792886373519155245),(198,103915124400182),(203,136355146375211),(204,34760233285634986286137366),(212,132506923385005),(219,4316988520495342739462),(222,129207314800782),(224,74962293200719308108980422),(225,1139531116678127770),(228,576524531696025650),(229,12619041175976855396434),(230,238047421874214),(232,8966135551550423122054),(234,8929206034605582499975),(235,136905372336297),(237,1121530463943221474),(238,75264524628593670587252920),(239,1049465171377447046),(244,8560329705973861630129),(245,181425458995210),(248,1085494519024484529),(249,1121523865866567833),(250,136905439977641),(254,193522637176920),(255,1589819052812550214),(256,1135039612953886923),(257,409860004838195231),(259,1040450275608486086),(260,8929282601847367581901),(262,129758144512172),(263,29059014686),(265,1094498968762245330),(266,1121528814138663081),(267,284754017687192385712879280150),(269,1116991675178483841),(272,616564567905782103045137924268),(274,1139547610761625781),(275,12470404365078758055954),(276,129207314800775),(279,1089990971155439762),(280,139104396075184),(281,1634837454752464918),(282,1139539913106628796),(284,1982578),(286,9003105606939157643476),(287,8929210537655118545042),(288,601708682971479263127449272524),(289,1292565532004139034),(296,139104463233197),(297,138553095594014),(299,124806650757288),(301,119857237172282),(302,1117025210820075649),(303,1612413468148555814),(304,1121528813870317752),(305,132504909906093),(306,16241811607),(307,16912490526),(308,136904768684193),(309,391858252256043039),(310,1116961434917298230),(323,139104530170037),(325,1026940026482163865),(327,1139544312226742453),(329,1094498968963571890),(331,1117012018358452376),(336,103367400738063698075312153),(337,8412710711340798935190),(338,12765561280206010277919),(339,576517380843626538),(340,1103507265045233832),(343,1094498968963571858),(344,75264524660125465249964237),(352,9187564041576107311280),(356,37480390175752495332605980),(357,16175128745),(359,138554572505147),(362,9187577555674530676905),(364,1139547611231772903),(365,8966144560948835467414),(366,1288061931101593622),(367,16913121409),(368,126457662005287),(369,3947873480190435123238),(370,1053968764360220726),(371,131956830756903),(374,194620672491619),(375,265738219356938269),(376,16242262243),(378,15705358563),(379,16242229475),(380,4722884429816101527578),(381,1139547611231748280),(383,490950639137341484),(384,25841342078998),(386,1892581),(387,1139547611231699154),(390,111829881506892948957519927),(391,4722884429266077171738),(399,2482304),(401,626472622208528154501326790873),(403,136354072633434),(404,1139536064882999453),(405,29058392086),(412,1616822506151526422),(413,132504641470633),(415,13825703963),(416,614091710584585833374241325254),(417,8590188566),(419,1135043460170186782),(423,576519582752784426),(430,76473745663674068514472104),(431,119857236893723),(432,1292596872448065586),(440,1099011913835552919),(441,1139531665762648237),(442,9335174029561348718773),(443,287236849531992808752303956010),(444,9335174027362258354361),(445,481935191867514911),(450,10551803352778528759833),(458,1135043461781241973),(464,1360215745762426927),(465,20268793886),(466,1135035763588415581),(467,136905507012789),(468,94904624852840169098043423),(469,1026919682966642856),(470,1094503917571096746),(471,13724936103172250435636),(477,98968060395691),(480,136903694917813),(482,70374851567647),(483,1117027414004367540),(484,114852675792881974466011165),(485,623996742166823858302160109778),(488,123615100291544634567647238),(490,1824026575273435202),(491,1139547609218121885),(492,108203104088588605979025455),(494,128651182932074),(499,98967590600758),(503,157245868032106),(504,8670996655769617293516),(516,1040455773166624934),(517,3539072),(518,1914089222441812010),(521,139103456174248),(522,120410415939723),(523,94909975115782900746747951),(524,16913399937),(525,131957099192363),(526,21139677226),(527,3449143),(528,25841073643542),(529,3514655),(530,3547451),(531,3383424),(532,3186967),(533,1058466873409659027),(534,1044962122311016615),(538,70370824765462),(539,4722911482202137485337),(540,3187043),(541,3187015),(542,1139547611231617208),(545,9187573055923462799541),(546,3547439),(548,3514711),(550,2029367053930761338902),(553,3547447),(554,1040455773166624902),(555,120410617782426),(556,3440768),(557,1121530463808970936),(559,8389328925),(560,132502963200105),(561,8389353560),(562,1094503917571219669),(563,127008761258150),(564,1139543212648317100),(565,222657816199234),(566,120960977551507),(567,1085496716705767594),(568,139102986313901),(570,3187019),(571,1085496717980573866),(572,76473745614134474224230584),(574,136905372786797),(576,1135035757279698987),(577,576493741612089370),(578,136905372827879),(579,139104396075169),(580,1040450275608510671),(581,1085496717980950733),(582,1040450275608486038),(584,1139547611231781084),(585,3408000),(586,3514721),(587,1585403414450520089),(589,136905506881717),(592,3449191),(593,10552519480646496935958),(595,13320089508371856285778),(596,8670987639219748421766),(598,9187564045422250295326),(600,3481963),(602,932330345151381558),(603,626467483757186866425871523994),(604,139104060407989),(605,139102986346675),(606,3449203),(607,11437499272096421175334),(610,229),(611,1666466566462398514),(613,157236270161951),(614,76473745663680669208248497),(615,1085496717645291693),(616,1139547611231649980),(618,3506304),(619,132505983885488),(620,3473536),(621,252231819058208793),(622,1026942225639629000),(623,9335142492817743012045),(624,576524531696156754),(625,9335174031760976093372),(626,1121528813870399654),(628,136905372827849),(631,8590688344),(633,9335169527061702992077),(637,576510784042164246),(640,1585337445699518551),(641,8523382168583599734931),(642,4722848400468722704410),(645,193522435842136),(648,1139547611231772898),(657,11437499272096353927190),(664,129207784546474),(665,287236849679589279340117221418),(667,80273610948662),(668,9335137998015013953709),(672,76473745663674070125183129),(673,981864992377716826),(674,133605831188693),(675,133605831123122),(676,70372703854621),(678,1053962173465329862),(679,1135006073687965820),(681,98967590600734),(685,1094503917638443174),(687,139104597278893),(692,1139547611231781052),(744,1035947767907999771),(755,129207784562827),(758,136354877939814),(764,16644964481),(769,1094495120471548102),(771,2941231),(772,9335169526511544508630),(775,3449209),(776,13355929156955920621615),(777,1094503917638443206),(780,136905372663977),(783,3481959),(784,1058466873409683663),(785,13892149319),(786,127008023109834),(787,1139544862318485692),(789,3547423),(790,1360143716006092842),(791,129758144356491),(796,1094503917571219657),(797,166033436925999),(799,9335151511563212128460),(801,139104396075240),(802,9335043381186522202252),(803,1139547611231568050),(804,1139543212648317130),(805,103914385932346),(806,1121530463808848073),(808,1058466323519676623),(810,127558852665542),(811,3416379),(816,3481903),(818,16980418780),(819,3449175),(821,5838848023),(822,1139536064883155144),(823,136353803870262),(825,3416445),(826,1121530462063755417),(827,213311967363138),(828,16980418748),(829,18136064257745605194104854),(830,1139547611231699122),(832,127008023109774),(833,16644055070),(834,139104395829424),(835,16644055094),(839,1053905541636317214),(852,118211392684167),(853,35063091961344752762634262),(855,1139531665762771132),(856,34760565381055563587575855),(862,3416435),(867,13893189767),(868,129207784038539),(875,9335079442422691348680),(877,139100838338653),(879,3416427),(883,132506990731465),(885,1058466323049865370),(887,1094495120404332698),(888,1026942225639637192),(892,968389382498336903),(895,468430992672415782),(898,9298280542513307254996),(899,136905573728361),(901,990912329109119178),(902,3800277004654618165270),(904,1094495120471548054),(907,129207314800838),(912,136905372786864),(915,1040449725517127830),(918,1139539913509396685),(919,8671005662968670707912),(921,129207784661199),(932,1058472370632253645),(936,11275657359),(937,16175169641),(938,3514715),(940,132506990731433),(943,9335169527061367455961),(948,1094504467595583690),(949,1139544311555875029),(950,1139544311555596466),(952,1040450275608019079),(953,1139543212648243401),(954,8929215044004330766538),(959,127008761372879),(961,1121521666105204940),(962,136904768684185),(963,1121521666105114777),(964,623997044361412295409798979800),(967,9187564043225576104141),(972,1139539913106366621),(980,130306826453197),(982,118211594469399),(983,1139544862318100653),(984,9187573055923731357912),(985,129206509478086),(991,1044962122311327951),(992,1035947225669820618)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2253289,get4 s2253289 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2253289 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a21fac0610841 0x7121fec3b10a82 0x14b2232c4650c72 0x17f42ec84f50542) (w 0xec427142a18b9a 0x104420783dc88ff 0x13260e3826a87bb 0x1e003825709c9)) (q (w 0x1aa2216c42d0639 0x115620484550ea2 0x81c046863909b9 0x23602181d30422) (w 0xecc138837107c5 0x6a40834371845a 0x84a0d4c46f03de 0x9d2109c26f062e))) (q (q (w 0xe5c1cd8317009a 0x11bc1ed821288df 0xfb61f6838a8427 0x81a024c18b0091) (w 0xb4c322420783a6 0x138e08080e488df 0x13c2149c2930471 0x13dc20884f50102)) (q (w 0xb9c22644e5881e 0x56a173c0110afe 0x20420d415b82de 0xc040cbc011032e) (w 0x103c240441b8022 0x103c2a74197832e 0x120620785ee889b 0x13c6316860707b1)))) (q (q (q (w 0x13c227ac40f0b09 0x1bc13344f18e0e 0x18413344f789ea 0x13dc012867509ca) (w 0x37c220841f02ca 0x116c24084f50c5a 0x29c226816f02a2 0x13de09381290256)) (q (w 0x1a0c030807b09c9 0x17c0408687034e 0x52c0cb84f7029e 0x65c27b80810436) (w 0x1a0a03dc129024e 0x13dc03d80810836 0xc24154407b832e 0xc2605080248553))) (q (q (w 0x17e220dc07b0831 0x2c0a8813b099a 0x8ca005c07b0836 0x59c0ba834b00ca) (w 0xa8c1cb83fd05d2 0x15a4026805506b6 0x4e41d884d108fe 0x17e42bf83750276)) (q (w 0x1ee1ee86790256 0xe5c02282cb05e9 0x4e402a86790f5e 0xdbc19d82a8808b) (w 0x1141db81c50702 0x65c03d86790016 0x12cc0ae8024808b 0xba417a834b011a))))) (q (q (q (q (w 0x19b41948545010e 0x704021408d838a 0x84405441398c06 0xe5c09c823d0556) (w 0xe0c19781e305ea 0x2541ad808d0376 0x1140a884bb0802 0xf7433c800b0d0a)) (q (w 0x1ec04086830d0e 0xce41ec4045832e 0xe0c2f6832501be 0xa82046c68708ce) (w 0x3c421880ab0cce 0x1f4056808709ca 0x1bc046866d0652 0x25407382a3004a))) (q (q (w 0x12ec002805509ae 0x994065814b029e 0x8e4178813b027e 0x2043438683008a) (w 0x65c33c83dd00f6 0x13d2002c00b0256 0x59c0ba84e509b6 0x1413380a70256)) (q (w 0x116c1c982f08017 0x444138404581de 0x1394012828d0cea 0x1c3402f806100de) (w 0x65c00580450902 0x13d405384190256 0x1662002c00504ce 0xb6c184400b8822)))) (q (q (q (w 0x5f422e842302fe 0x4ac0028185032e 0x13402880cd0016 0x4ec10d86870d06) (w 0x6540c9808100d2 0x1202022c005029a 0xb8c0cd80df02be 0x1ee27a80a7030a)) (q (w 0x113203ec40f0b35 0x37c0c884810596 0x13d403e82e300f6 0x5340c2812b008a) (w 0x95a022c3dd000a 0xec418382f50246 0x64c034813b00aa 0x1140a685f90832))) (q (q (w 0xe9c1784005800a 0xe0a022c32d01de 0x11841a5405583e2 0x73425284b302b2) (w 0xf740cb823905d6 0x1132034c4f501be 0x75c1da807b818e 0x29c00283990a8e)) (q (w 0x1a4043c30b05ea 0x236207850e80d3 0x8e204ac3f509c9 0x56c1cf83b50a66) (w 0xbbc046809500b2 0x4a4093844d00fa 0x140cb80df00d2 0x99c27a80a707ba)))))) (q (q (q (q (q (w 0x3bc022805480b3 0xc940ac4045865a 0x67c04383830472 0x16409284410942) (w 0x29c022848101be 0x1160cb84f507ba 0x100a02ac39d0471 0x86c0e2818f0786)) (q (w 0x1994040836f06da 0x12e408a821a80b3 0x1a604084050702 0xa1c1c182f103d1) (w 0x16410d832f039e 0x204165806906de 0xd2c175823880b3 0x1a410d835b050e))) (q (q (w 0x1a60408129024e 0xd6c1898623012d 0x1a41c18381064a 0x10fc22086df0942) (w 0x1642f680df024a 0x20434383dd032e 0x86a02cc0a9008a 0x1c32034c193031e)) (q (w 0xa92043c6870262 0x9422e821f0eaa 0x25619384550752 0xcbc0e781e90705) (w 0x19e404a866d012f 0x1a1c09880690572 0xbf40db40958102 0xf6418a838b071e)))) (q (q (q (w 0x1bc03584a50982 0x37c1758087039a 0x1a1c09880950bda 0xbc400580a90102) (w 0x1641ee8197070e 0x21e02280810d06 0xfdc04ac1170435 0x2ae04083990eda)) (q (w 0x71419781cf0ca9 0x10041cd836d049e 0xee404a40ad8cf2 0x2ac17a80ad07ee) (w 0x1403480870472 0x16402280810152 0xdc1fb80ac810f 0xfdc1c040378eb2))) (q (q (w 0x4a401b82f50732 0x2560948380806f 0x17b406f82eb0135 0x1a1c1ee835b0596) (w 0x21c01b82390102 0x1402280a900b2 0xde0438095032e 0xdd2022c1970839)) (q (w 0xe7c2784059831e 0xbac358837702ce 0x7141b9800c810f 0xc7423383350652) (w 0xf5c173812f01ae 0x14a433c8059032e 0x2141214095806e 0x18404a8509070a))))) (q (q (q (q (w 0x4c41788529032e 0x25601b85950472 0x1424042824300ad 0x65c04a84e5016a) (w 0x165411c81310a52 0xb4c2844095806e 0xea423880850baa 0xcd432b800d0306)) (q (w 0x17ac090842d087e 0x14a402c8197010e 0x165411c813105e2 0x474237409b806e) (w 0x142404185d505a6 0x195c1c281830752 0x584228844b0846 0x5d400684e500c2))) (q (q (w 0x26c0d6816702e6 0x65c11c8131012a 0xdc294859500b2 0xa2402d802480b3) (w 0x12bc1ef866704ee 0x93c0e2834b0666 0xba417a835b0432 0xec432384d108fe)) (q (w 0x14a402c867d0ad2 0x19e401b8005032e 0xdc2bf405987ba 0x177202cc059012b) (w 0x19f411c8087060a 0x65c18185df0b1e 0xd72043c095000a 0x26e33e83b105aa)))) (q (q (q (w 0x1654098804502f9 0x65c043809b0472 0x64c0c28037000a 0x1604a8059031e) (w 0x106400280370bf1 0xbcc1064005806e 0x1160f08320806f 0xd54102802305ed)) (q (w 0x6b407b83ab06ae 0xefc21e83f707f6 0x96400280d10832 0x126c17b402387c6) (w 0x8142678353089a 0x98419b81c506ca 0x96401180810c32 0x8e1f1800501a2))) (q (q (w 0x33c24d82f70419 0x16408b844c80b3 0x98430c80050102 0x11341e081c4810f) (w 0x21c1b38365012b 0x3440408619066e 0x3dc0d64087800a 0x141b583f9001a)) (q (w 0x654023409b8832 0xefc1de809b080a 0xf8c01180870832 0x16da011c1750f0a) (w 0x1e1c14683350e92 0x1752023c00501a2 0x8e401881310332 0x834174804705f6))))))) (q (q (q (q (q (q (w 0x165413b8175001a 0x942bf852900de 0x3443c38369051a 0x6b2018c419000a) (w 0x11e0c984050166 0x11c018818f0449 0x34420c878706d2 0x8c1488175000a)) (q (w 0x1e1c15882de8063 0xa3401880478102 0x8e00280d10046 0xa3400280d1008d) (w 0x8e410b85d48063 0x8d423f82b90cda 0x14a4284878700de 0xc42bf84190b2a))) (q (q (w 0x9dc148828d004a 0x2d40d0800501a2 0xcf400640318046 0xd54298836b038a) (w 0x60c1c580fb05d2 0x10bc09886570d7a 0xef404280570472 0x14a428480eb087a)) (q (w 0x3442bf84190b2a 0x1e1401180b5000a 0x5d401883e3073e 0x14c423b8094808f) (w 0xc4409282e901f6 0x10c421984a10cc2 0x234240805701be 0xcdc13384f500fa)))) (q (q (q (w 0x11c040861904c2 0x2d40188785064a 0x1406881750046 0xf0404e81c48047) (w 0x11da018c0810936 0x113c07d861f04be 0x37c00281650e1a 0xc4096844c808f)) (q (w 0x20430c800501a2 0xc2c02c807a810f 0xd940df80810c32 0x1c1202cc005010e) (w 0x16424087b1065a 0x140408087037e 0x59c17486aa80b3 0xf7c1f28021073e))) (q (q (w 0x6741bc407b80ba 0x128c1748360810f 0xca4336820506a6 0xe7c0068193046a) (w 0xda404383e301d6 0x1ec02e80d10372 0xb6411c85950262 0x14a40308419000a)) (q (w 0x1642bf802309ca 0xf040a2800c810f 0x21c19981c5077a 0x17411c813100f6) (w 0x106400280d105b2 0x15fc29480610b2a 0x1ee01184e500b2 0xf8c07c816f0019))))) (q (q (q (q (w 0x21e20c8005028a 0x824310810f0441 0x9410f85d505a6 0x8e41c6821904de) (w 0xba40e385090a22 0x1af41888313070a 0x1144225861f0846 0x140688165089e)) (q (w 0x139429480610b2a 0x17ac06f80bd0046 0xefc1cf857f00f6 0xc9402c8419010e) (w 0xb4c01c85d4811b 0x14240f3810f0572 0x5cc1c28113001a 0x11441f284230eaa))) (q (q (w 0xbdc0988165011a 0x21c1df83b10472 0x18403d85eb01be 0x15fc20c85950a52) (w 0x8c272800500b2 0xd5407d870c8073 0x14a4030830b05ee 0x141b584e50afe)) (q (w 0x130202cc419001a 0x84174838b0656 0x8e409880590bd6 0x5141cf83db0762) (w 0x106401c8005001a 0x15fc29480610b2a 0x1bc2006c02309ca 0x100420181e506d2)))) (q (q (q (w 0x5bc0c783bf07c2 0x41c31780428043 0xda41a9835705ee 0xcd43c184dd0cda) (w 0x3241f0816903ca 0x114194405981a2 0xe140b2850901ae 0xe2c260862b08a6)) (q (w 0x83409882e905ee 0xf6c1d883f70472 0x1842ca8059073e 0x8c272857f0a52) (w 0x8400681730192 0x1406880390832 0x130431582dc808b 0xba40ca838b0a12))) (q (q (w 0x1064002820d080a 0x1654098852900c2 0x1dd42ea40598afe 0x1417483510332) (w 0x16da03dc0250472 0x16c2ea82190c42 0x5942288449002a 0x1ec18d85eb01be)) (q (w 0xda43c18479004a 0xec411c813100b2 0x9dc1cf825507b6 0x15fc29480610b2a) (w 0x5cc064802309ca 0xe420c8021001a 0x166022800501a2 0x4ac09886470471)))))) (q (q (q (q (q (w 0x37c042824d0cf6 0xda42f58509038a 0x79419a8185032a 0x1641f0840307fe) (w 0x840068173008a 0x10642ca852900c2 0x139400280d10afe 0x176a006c0390046)) (q (w 0x54054872f081e 0x37c0b284510892 0x116c1f0848103ca 0x7d4098844d02de) (w 0x18403e82770472 0x139404084f504ce 0x1e0c01283670046 0x344006803906ca))) (q (q (w 0x1f0416f4021800a 0x8423281db06a2 0xe406883650f06 0x860068081000a) (w 0x37c17483250dfd 0x140ed82f30902 0x116006808109ea 0x1661f081a306fd)) (q (w 0x8e41068131008d 0xcb4022848105ee 0x140108059064a 0x13d4133806100fa) (w 0x8c272800d0102 0x37c19084808043 0x7140f0842101ae 0x9541ed837d06ca)))) (q (q (q (w 0x99c27a80610042 0x139401c800d0102 0x3600280d10046 0x2a010c0430921) (w 0xd5c34180fb0406 0x1dcc19184dd064e 0x49c10d828f080a 0x1a41b186790462)) (q (w 0x29c00285f902f2 0x9cc012400b801a 0x1a0c180805f00de 0x192418b800b0d0e) (w 0x8141ab80fb0c86 0x19e43138259038a 0xd8c0bc8069080a 0x1400680a70bf2))) (q (q (w 0x1405383630dce 0x17e2005c00d0bf2 0x1400680a7021a 0x29c06e84128047) (w 0x8c00685f9000a 0x8c4147825c8073 0x2c01182f70072 0x342fc80a706c6)) (q (w 0xd0c002c011000a 0x46422180068017 0x3600280e0800f 0xa0c21b86db09dd) (w 0x4142964023800a 0x10e11b82388073 0x8e2022c1370471 0xbcc11c40478736))))) (q (q (q (q (w 0x16e1c383c680b3 0x8e2034c38705e1 0x140fe407b8722 0x21e00283d280fb) (w 0x8e2046c22d0471 0x141f940958476 0x2761d982388137 0xbda053c6ef0471)) (q (w 0x1427740a9870e 0x2b61e582388157 0x8e2059c76b0471 0x1421340bd8c26) (w 0x32e00280ec818f 0x1162066c0050815 0x1424940cf800a 0x35e00284d481a3))) (q (q (w 0x10d206ec00509b1 0xe1c3c440e1800a 0x3b63b4823881d7 0x1d7a078c3870ee9) (w 0xe1c0ab40f7870e 0x4161a0823881f3 0x8e2087c2af0471 0x14270411183b6)) (q (w 0x7e00f82388227 0x8e208ac0050905 0x14072411985b6 0x4761d6823881cb) (w 0x61a074c00501d1 0x140854121800a 0x18e00280628217 0xa2091c00505f1)))) (q (q (q (w 0xe1c1284029870e 0x4a600283c8824b 0x13ca095c00509f5 0xe1c0ea412d870e) (w 0x5e0028016825f 0xa9a029c0530471 0x34c11c4137800a 0x4e6120823881a7)) (q (w 0xe8209dc3870729 0x1418f413f800a 0x52e002830e828b 0x8e20a6c55b0471) (w 0x141a7414f874e 0x55e002854882a3 0x5020acc0050a01 0x140bb4141800a))) (q (q (w 0x5761c384de82b7 0x7220afc387045d 0x140c44161800a 0x5ce1c3823e82d3) (w 0x14120bbc2870471 0x1421b417d800a 0x60e00283c482ff 0x8e2027c04f0471)) (q (w 0xdc411c418788ca 0x6460e882388313 0x8e20c9c7110471 0x1427141978426) (w 0x16002811a8333 0x8e201bc0370471 0x1c11c40218042 0x374175840c800f)))))))) (q (q (q (q (q (q (q (w 0x149c34786108237 0x96c055419b8a4a 0x5f6098817c833b 0x9dc27e845f0b09) (w 0x686040857e833f 0xa5a07cc0f90afd 0x40c0f541a38372 0x15ec172811b0692)) (q (w 0x19dc23a80dd0962 0x40e1a2856f0aee 0x1a408187bf0ae1 0x15c2081c1e5068a) (w 0x784081857d0e2e 0x19442b841038aea 0xd2416582e48237 0xf9c08d857d0c7e))) (q (q (w 0x157c36b818f03ce 0x71412a822b0806 0x3dc1ad81a30206 0xae415f82c50aea) (w 0x117c05584b10b0a 0x15b413b857901ba 0x1612081c4fd00ee 0x13f413b845f0342)) (q (w 0xb1c02441038206 0x15d4096857e8093 0x1242c2807d057e 0xa342c180c7091e) (w 0x15b408184eb0516 0x40e27e82770af2 0x79c1a680c30021 0x3c208dc35b0afa)))) (q (q (q (w 0x374258811b0e16 0x182404080f70206 0xae4081857f0102 0x2ac27e82bf0aea) (w 0x6b206ec19f04ee 0x199c0674027804e 0x12340324015802a 0x60c2b640f180be)) (q (w 0x40e041800c81ef 0x4208bc36f022d 0x60c28a411b8242 0x462096c56d0aea) (w 0x43c1498053009a 0x15c2029c579009b 0x1452087c0430df2 0x20c087805f01c2))) (q (q (w 0x15c2087c0430566 0x78412a81c503da 0x14413a8193008e 0xcc08785370096) (w 0x10c2bc80d30566 0x46402f80b08067 0x1f424c862b055a 0xcc15c82770af2)) (q (w 0x20c0578514808f 0x12643158047014e 0xcc15c827700fa 0xbd425a86ea8067) (w 0x7c02980430912 0x7e2b880330326 0x14da019c05709f9 0x1b1c2bc809908da))))) (q (q (q (q (w 0x7b406e82d10372 0x9b40398086808f 0x9dc2bc87830b06 0x12e067860f07d2) (w 0x1f040f380c301d1 0xfc42be857b0096 0x32a028c579008e 0x183c23580538956)) (q (w 0x9b405580cf0586 0x15dc18580ef0b06 0x1a42bf82770ade 0x15fc02383f100a2) (w 0x15d42b885510af2 0x1612023c27708c6 0x1462bf80470102 0x1ce10e824b0225))) (q (q (w 0x88c07181690175 0x44c1c580870286 0x11ac13680db088e 0x15ec17280730592) (w 0x27c2b785350aee 0x183c13b80ab01ba 0x34433980cf097a 0x72a039c57d0b06)) (q (w 0x15c40478025043e 0x14a03ec2990616 0x15bc2bb83d504da 0x129c06540538b06) (w 0x1f2043c24b048a 0x21c16486770876 0x183c333877f004a 0x3d403480ab019e)))) (q (q (q (w 0x15dc185827707d2 0x37404f85790ade 0x183c029407d8ae2 0x1f42c280ab019e) (w 0x15fc2c1830b04ee 0x914089405380a2 0xb9402582c90496 0x15fc2b8805307e2)) (q (w 0x27c2bc856f0aee 0x2ac096829901ba 0xfc4039404b84ee 0x12c012857100a6) (w 0x14409682990af2 0x4540a483ae8097 0x1460998093071a 0x10a402884cb00e1))) (q (q (w 0x4c23586770986 0x5410f80410576 0x33c25e86670156 0x15c2009c0d70846) (w 0x15b4009857502ba 0x5c414a83cd00ee 0x15bc2bb8277004a 0x12c2c281bf0372)) (q (w 0x563bf85708027 0xba439682e905ca 0xb2412582450712 0x37404f856f0aee) (w 0x161400982990096 0x33c25e82770156 0x37416b80f88083 0xa6c01e40518096)))))) (q (q (q (q (q (w 0x33c0a882bb097a 0x15bc2bb82e50156 0x1a406180150afa 0x8542bf40158aa2) (w 0xda43cc84b907ce 0xf342c2801505ae 0x9dc020857500a2 0x4c02580dd0b0a)) (q (w 0x5b406d4013808e 0x334222813e802b 0x145c06f8522807b 0x107c00585250a2a) (w 0x49c1314041819e 0x12e26281c4808f 0x3aa028c4c50159 0x13143c14053898a))) (q (q (w 0x1ce26280f480e3 0x12da03bc4c50209 0x131408c407d898a 0x23e262816a810f) (w 0x4e2049c4c502a9 0x13140ee409f898a 0x2c626281f2815b 0x26205dc4c50581)) (q (w 0x13140c34099898a 0x32e26283f08187 0x1a018c4c50061 0x13140264007898a) (w 0x36e037800a809b 0x35a06ec26b0b3d 0x4040a840e38846 0x161c0da81b10022)))) (q (q (q (w 0x1bc0c0814681d3 0x1c6038820681d7 0x6bc0fc862501b9 0x167407485a50366) (w 0x16a415e801681bb 0x9dc0d981b100e6 0x167c0e982070f66 0x168407485a501d6)) (q (w 0x5e28c859d01ba 0x6d40d781630aa9 0x15bc2d380170b46 0x1ce24b84e6802f) (w 0x1640c9872d0185 0x12c061801a81bb 0xd9402380368037 0xf6c088403780ee))) (q (q (w 0x13c06180bd006e 0x164001877103b2 0x190c0bd820c806f 0x14e40bd40478632) (w 0xcc42db404f8372 0x11c0a6804f011e 0x25402a8275008a 0x7bc0fb80210182)) (q (w 0x6e4298836901da 0x16405980dd0036 0x6440284021806e 0x11e02c8009012a) (w 0x30c00d808d04e1 0x13e1b285b68037 0x30401a80ed0bce 0x6c2988037008e))))) (q (q (q (q (w 0x13c1a9403580b2 0x6c36481f70d02 0x3241dd404780b2 0x1540a6804501ce) (w 0x11c0608095032e 0x6c2988037006a 0x64a00dc02100b2 0x132438b4021851a)) (q (w 0x600b8000806b 0x19da01bc01708d5 0x5c1e84045802e 0x13e00b82fe808f) (w 0x42a028c01701c9 0x5c0cc4055802e 0x81c0af8726802f 0x2a42f3803c80b3))) (q (q (w 0x7ec05380110c4a 0x10940ac841680ef 0x9406b80cd092a 0x23e167856c811b) (w 0x23c0a2826b0745 0x12c105808d090a 0x8440e381cf0132 0x86403b80250022)) (q (w 0xadc15a824f0572 0xf4008404b83f6 0x84403e804a807b 0xadc15a824f007a) (w 0x71c09a404b83f6 0x145429280df0422 0x7fc0ac407d8022 0x77c1ef85830cde)))) (q (q (q (w 0x941088035038e 0x1ec10580cb00fa 0xd5c08e85e705d2 0xad415c804b005a) (w 0x240b982b70432 0xc0fd841500ee 0x10ac25440038056 0x11b400180c50006)) (q (w 0xae02182b28013 0xb61b2862f0351 0x2611481f90011 0xd615c840504a5) (w 0x622011c02309cd 0x5e4054404b850a 0x9dc103407788d2 0x2361af812280fb))) (q (q (w 0x16d2047c2070b69 0x17a204cc0690efe 0x2662be80990236 0x29e055804d0749) (w 0x35c211804d07dd 0x3a026c2f50132 0x1eb2007c11702ee 0x20c10080e1062e)) (q (w 0xe94021802b01a6 0xae4165800f014e 0x13404c85270156 0x3c13b808e801f) (w 0x502007c04d0be2 0x36c2be404d8106 0x3e00785c70a4e 0x18e23180630a5d))))))) (q (q (q (q (q (q (w 0xc3417680370939 0x15c201bc0d10d7a 0x2dc08f408f80de 0x36c07b40998172) (w 0x55c27e40a7804a 0x424f40b38ada 0x1bc00d80248003 0x24400640b780be)) (q (w 0x1f603e80248123 0x9205cc0bf0811 0x2f613b827b040e 0xaa05fc2b90011) (w 0x2ac07082b90106 0x9dc393805f0183 0x92061c2070086 0x13407040d3810e))) (q (q (w 0x224006404d84f6 0x118c13f805481b7 0x37606384d3057a 0x34e02f806f01a5) (w 0x1a05fc0bf02b1 0x2b407940078c32 0x3fc00040ad87ca 0x5c028838b05da)) (q (w 0x14ec2d785bd0276 0x606784bd0262 0xb4c20180a300b5 0xcfc0e18195016a) (w 0x44000800d0106 0x1ac030802509da 0x244185806f00ce 0x21a000c00b0b12)))) (q (q (q (w 0x9400080910206 0x27a00bc05f00de 0xac22b8277059a 0x13401280430182) (w 0x16ec0708083067e 0x60488001002e 0xa3433a84c704e1 0x18401284ed02ea)) (q (w 0x1624098805f00de 0x406784bd0016 0x9401084ec802f 0x2c02f806f00c2) (w 0x15c40488001002e 0x16409781088003 0x17c03780250d02 0x31405c40178002))) (q (q (w 0x6438b80688043 0x5c00185030042 0x1bc01281d30d02 0x5e005800100be) (w 0x19aa010c0a70ae9 0x8405f857d0c76 0x11142b680c7091e 0x4c1038025019a)) (q (w 0x2c00b85830002 0x63405a80268043 0x3c40ba80330057 0x406b84230ada) (w 0x5c009802100ba 0x5e0ba802a8027 0x72a009c0130015 0x11c15984730432))))) (q (q (q (q (w 0x56415c80af0106 0x123c29a830b04f6 0x35c2248423018e 0x1b42c1856d01b6) (w 0xdec0084021804a 0x7c00d85750afa 0x15b4009805f0042 0x38402680888037)) (q (w 0x15d2010c583004a 0x6c010801f0256 0x47200dc56d0026 0x41c058800f03da) (w 0x5c06483350c76 0xc2b6805709fa 0x35c21180130002 0x19ac00d80cd088a))) (q (q (w 0x9a00bc065004a 0x56c05a8585032a 0x5c2ba856d0166 0x6c012806502ea) (w 0x1c43c7857e802f 0x2c00d8001002e 0x38c01280a1002f 0x400980c28037)) (q (w 0x1d400840218036 0xbc0c185430032 0x3c312809503ce 0x17c05b86810e4e) (w 0x4c068800b0dbe 0x400d8021002e 0x1894357854c8033 0x2dc15c859b0c96)))) (q (q (q (w 0x2c0558463033a 0x81c13b81d3002e 0x163400080130036 0x3ba000c0190042) (w 0x14007401380d2 0x91c11340058022 0x59200bc38f0716 0x484176401985c2)) (q (w 0x11c24f847b002e 0x12f41a2808b0132 0x1ac14c80cd088a 0x2a4399801900de) (w 0x33c20f8131000a 0x108c05780010022 0x4842e8400581ae 0x2bc0008011002f))) (q (q (w 0x1606b8423000a 0x3404180d30015 0x2bc00080168033 0x108c00880050032) (w 0x5e2bf800581ae 0x15c200cc0010079 0x2bc05480890e66 0x160a00dc0d70846)) (q (w 0x32c03d80930c9a 0x1ccc37581f9017e 0x31c047848f005a 0x13f400f80250016) (w 0x6c04180850112 0x640008017000a 0x4842c84005801a 0x14008856d0002)))))) (q (q (q (q (q (w 0x6f4114803a8003 0x14c29640038006 0x9429480bf06c6 0x18843d486250196) (w 0xba4054838f0432 0x52c07d835906ae 0x12f406b84950262 0x160fc8517019e)) (q (w 0x14940cd82eb07d9 0x410780cc8017 0xfc292400d801e 0x56403e40178a2e) (w 0x6606b84950156 0x144a001c0030019 0xd400c400d82fa 0x1dc054852d0826))) (q (q (w 0xd8c0868081024a 0x139a00dc0010a52 0x12fc0b3807900fe 0x149402080df00be) (w 0x7e13b80010a2e 0x81c0128279006d 0x142c13b801f0616 0x1254008801b0a5e)) (q (w 0x1484066845301ae 0x4001851f0a2e 0x1d4c188401b868a 0x14a41b1810d05d2) (w 0x149406f80cf0942 0x11200fc001003a 0x37413f83cf014a 0x125428580cf0942)))) (q (q (q (w 0x4f4256402181ae 0xb4010852d0062 0x14bc285852904ee 0x149400880df003e) (w 0x12541a2801b003a 0xc28f852101ae 0xd6c203401b8002 0x40409b8524803f)) (q (w 0xd341cf801e8043 0xae414e829f02c2 0x14b200fc0d10dbe 0x7c00c85290102) (w 0x3640c281010042 0x145c06684250262 0x3bc296401f8002 0x94c00580190a52))) (q (q (w 0x4406c801f0a5e 0x10940348131001a 0x1b7c06784bd019a 0x428f851701a2) (w 0xb2c2a9400b801e 0x5c00c82b902ee 0x14a404081170a5a 0x3600080cd088a)) (q (w 0x149400c80070a59 0x142c2948277007e 0x44006852f04a6 0x147c00d800f0016) (w 0x35c24a80010a2e 0xe00180cd088a 0x1452003c0010a51 0x146a001c0010006))))) (q (q (q (q (w 0xe001800b8002 0x415a80830009 0xb1c094400583f2 0x1c2438002801b) (w 0x14b401c8014802f 0x694056401589ce 0x12b200dc48b0e66 0xe7c1f181ab02de)) (q (w 0xa0400d825300aa 0x14bc290834504ee 0x7e00080c709a6 0x147c15c80050a35) (w 0x1600084630156 0x1413e801f0049 0x5c29784e7002a 0x2a40008003000e))) (q (q (w 0x13a400d872e803f 0xd6c04682770a36 0x340c5845f0a5a 0x7c05a84f90092) (w 0x31c269852f0152 0xc0038517002e 0x2428d401b8002 0x12541a380730572)) (q (w 0x32c28f400981ae 0x941f1827d00c6 0xb405d804b013a 0x240d381a50016) (w 0xc003801709ce 0x18b2004c01b0002 0x924027801101fa 0xb1c0c5845f0136)))) (q (q (q (w 0x2405a84f9001a 0x111429783450a4a 0x5c06384d3019a 0x2600080030a2e) (w 0x14196827704d1 0x1c00b852f002a 0x4004801d0006 0x3423e852c800b)) (q (w 0x1405a84f90092 0x31c2698009003a 0x1c00180170a5e 0x144a002c0010a2e) (w 0x2600085170042 0x2e05a81950045 0x260028009001d 0xc08b800b02a5))) (q (q (w 0x25a005c0070002 0x63c0bb802900d2 0xafc28f82cb0aa6 0x54c04080190572) (w 0x24002851b0002 0x2c27c8007022e 0xfac308400b8002 0x5406a817f0022)) (q (w 0x11405a843909ce 0x2f416382c309f2 0x3c001852d0032 0x2c29785210616) (w 0x1400480d10dbe 0x1c82001c0010a2e 0x4c196814f027a 0x400280090006))))))))) (w 0xe000851b000e 0x180010a29 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have good : Claims4 f s2253289 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1900 u97 97),(R (R Z3225 u125 125) u128 128),Z4167⟩,⟨(R Z617 u68 68),(R u48 Z2236 48),Z3719,(R Z617 u68 68)⟩,⟨Z1038,(R u34 (R u18 Z2561 18) 34),(R Z3949 u39 39),Z1038⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4047 u91 91),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z130 65),Z2077,Z3335,(R u65 Z130 65)⟩,⟨(R Z694 u16 16),Z2294,Z3787,(R Z694 u16 16)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2645 u119 119) u123 123),(R Z3973 u79 79),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z2966,Z4083,(R u96 (R u95 Z1635 95) 96)⟩⟩,⟨⟨(R u1 Z420 1),(R Z2115 u97 97),Z3539,(R u1 Z420 1)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2339,Z3841,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1288,Z2697,Z3996,Z1288⟩,⟨(R u98 Z1740 98),Z3007,Z4116,(R u98 Z1740 98)⟩⟩,⟨⟨Z518,Z2174,Z3613,Z518⟩,⟨Z936,(R u63 Z2398 63),Z3884,Z936⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2779 u38 38) u56 56),(R Z4028 u87 87),(R (R Z1364 u31 31) u59 59)⟩,⟨(R u98 Z1827 98),(R (R Z3119 u123 123) u128 128),(R Z4146 u56 56),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1938 98),(R u63 Z3235 63),(R u65 Z28 65)⟩,⟨Z628,Z2257,Z3739,Z628⟩,⟨(R u18 Z1083 18),(R u98 (R u82 Z2587 82) 98),(R Z3957 u56 56),(R u18 Z1083 18)⟩,⟨Z1509,(R (R Z2933 u59 59) u61 61),(R (R Z4053 u39 39) u93 93),Z1509⟩⟩,⟨⟨(R u65 Z227 65),Z2088,Z3422,(R u65 Z227 65)⟩,⟨Z723,(R Z2302 u61 61),Z3794,Z723⟩,⟨(R u96 Z1226 96),(R (R Z2670 u36 36) u56 56),(R (R Z3977 u56 56) u79 79),(R u96 Z1226 96)⟩,⟨(R u96 Z1643 96),Z2977,Z4101,(R u96 Z1643 96)⟩⟩,⟨⟨(R u65 Z437 65),(R u34 Z2131 34),Z3572,(R u65 Z437 65)⟩,⟨(R u82 Z906 82),(R Z2354 u38 38),Z3860,(R u82 Z906 82)⟩,⟨(R u18 Z1306 18),(R (R Z2721 u55 55) u61 61),(R Z4010 u56 56),(R u18 Z1306 18)⟩,⟨(R (R Z1768 u36 36) u39 39),Z3016,(R Z4120 u56 56),(R (R Z1768 u36 36) u39 39)⟩⟩,⟨⟨Z525,(R Z2195 u59 59),Z3635,Z525⟩,⟨(R u18 Z972 18),Z2488,(R Z3922 u87 87),(R u18 Z972 18)⟩,⟨Z1398,Z2787,(R Z4032 u87 87),Z1398⟩,⟨Z1872,Z3177,Z4153,Z1872⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 (R u48 Z3270 48) 63),(R u1 Z102 1)⟩,⟨Z634,Z2269,Z3759,Z634⟩,⟨(R u82 Z1108 82),(R (R Z2616 u55 55) u59 59),(R Z3962 u79 79),(R u82 Z1108 82)⟩,⟨(R u96 Z1540 96),Z2946,(R Z4059 u93 93),(R u96 Z1540 96)⟩⟩,⟨⟨(R u65 Z237 65),Z2096,Z3463,(R u65 Z237 65)⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R (R Z2323 u111 111) u125 125),Z3806,(R (R (R Z749 u7 7) u16 16) u31 31)⟩,⟨Z1248,Z2680,(R Z3981 u87 87),Z1248⟩,⟨(R u34 (R u1 Z1666 1) 34),Z2992,(R Z4107 u39 39),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2151 98),Z3578,(R u65 Z449 65)⟩,⟨(R u82 Z912 82),Z2364,Z3868,(R u82 Z912 82)⟩,⟨(R u82 Z1323 82),Z2732,(R (R Z4017 u87 87) u91 91),(R u82 Z1323 82)⟩,⟨Z1780,Z3087,Z4127,Z1780⟩⟩,⟨⟨Z533,(R (R Z2219 u111 111) u123 123),Z3644,Z533⟩,⟨(R u82 Z998 82),Z2513,(R Z3936 u56 56),(R u82 Z998 82)⟩,⟨Z1436,Z2795,(R (R Z4038 u39 39) u91 91),Z1436⟩,⟨Z1882,(R Z3199 u61 61),(R Z4158 u56 56),Z1882⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z2064,Z3327,(R u65 Z126 65)⟩,⟨Z653,Z2276,Z3764,Z653⟩,⟨(R u82 Z1115 82),Z2630,(R Z3967 u79 79),(R u82 Z1115 82)⟩,⟨Z1546,(R (R Z2960 u123 123) u125 125),(R Z4063 u93 93),Z1546⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z2103,Z3488,(R (R Z296 u66 66) u72 72)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2329,Z3830,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1282 u91 91) u93 93),Z2691,(R Z3986 u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R u98 Z1735 98),Z2998,(R Z4111 u39 39),(R u98 Z1735 98)⟩⟩,⟨⟨Z497,(R u98 Z2160 98),Z3593,Z497⟩,⟨Z922,(R u63 (R u48 Z2385 48) 63),Z3880,Z922⟩,⟨(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),(R Z4023 u87 87),(R u82 Z1334 82)⟩,⟨Z1792,(R Z3096 u59 59),Z4131,Z1792⟩⟩,⟨⟨Z575,(R u48 Z2224 48),Z3704,Z575⟩,⟨(R u82 Z1011 82),(R Z2539 u97 97),(R Z3940 u79 79),(R u82 Z1011 82)⟩,⟨Z1455,Z2805,(R Z4043 u91 91),Z1455⟩,⟨Z1892,Z3221,(R Z4163 u56 56),Z1892⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1903 u97 97),(R (R Z3226 u125 125) u128 128),(R u65 Z24 65)⟩,⟨Z618,(R u48 Z2242 48),Z3722,Z618⟩,⟨Z1043,(R u98 (R u82 Z2577 82) 98),Z3950,Z1043⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4048 u91 91),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z194,Z2080,Z3337,Z194⟩,⟨Z720,(R Z2297 u61 61),Z3789,Z720⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2646 u119 119) u123 123),(R Z3974 u79 79),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z2968,Z4091,(R u96 (R u95 Z1637 95) 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2119 34),Z3540,(R u1 Z421 1)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2341 48),Z3848,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1290 18),Z2699,Z3998,(R u18 Z1290 18)⟩,⟨(R u98 Z1742 98),Z3010,Z4117,(R u98 Z1742 98)⟩⟩,⟨⟨Z519,Z2179,Z3620,Z519⟩,⟨Z937,(R u63 Z2401 63),Z3885,Z937⟩,⟨(R (R Z1366 u31 31) u59 59),Z2781,(R Z4029 u87 87),(R (R Z1366 u31 31) u59 59)⟩,⟨(R u98 Z1828 98),(R (R Z3120 u123 123) u128 128),Z4148,(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1948 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u65 Z29 65)⟩,⟨Z630,Z2258,Z3745,Z630⟩,⟨(R u18 Z1094 18),Z2594,Z3958,(R u18 Z1094 18)⟩,⟨Z1510,(R (R Z2934 u59 59) u61 61),(R Z4054 u93 93),Z1510⟩⟩,⟨⟨(R u65 Z231 65),Z2091,Z3452,(R u65 Z231 65)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z2307,Z3799,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨Z1235,(R (R Z2673 u36 36) u56 56),(R Z3978 u79 79),Z1235⟩,⟨(R u96 Z1649 96),Z2978,(R Z4103 u39 39),(R u96 Z1649 96)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z2134 34),Z3574,(R u65 Z443 65)⟩,⟨(R u82 Z907 82),Z2361,Z3861,(R u82 Z907 82)⟩,⟨(R u82 Z1316 82),(R (R Z2722 u55 55) u61 61),Z4012,(R u82 Z1316 82)⟩,⟨(R (R Z1769 u36 36) u39 39),Z3017,Z4121,(R (R Z1769 u36 36) u39 39)⟩⟩,⟨⟨Z529,(R Z2196 u59 59),Z3639,Z529⟩,⟨(R u18 Z974 18),Z2499,(R Z3923 u91 91),(R u18 Z974 18)⟩,⟨Z1403,Z2788,(R Z4033 u87 87),Z1403⟩,⟨(R (R Z1874 u38 38) u39 39),Z3194,(R Z4154 u56 56),(R (R Z1874 u38 38) u39 39)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z2006 u104 104) u111 111),Z3317,(R u1 Z103 1)⟩,⟨Z637,(R Z2270 u112 112),Z3760,Z637⟩,⟨(R u82 Z1109 82),(R (R Z2619 u55 55) u59 59),(R (R Z3963 u79 79) u87 87),(R u82 Z1109 82)⟩,⟨(R u96 Z1541 96),Z2947,(R Z4060 u93 93),(R u96 Z1541 96)⟩⟩,⟨⟨(R u65 Z238 65),Z2097,Z3464,(R u65 Z238 65)⟩,⟨(R (R Z750 u7 7) u31 31),(R (R Z2325 u111 111) u125 125),Z3809,(R (R Z750 u7 7) u31 31)⟩,⟨Z1254,Z2681,(R Z3982 u87 87),Z1254⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2994,(R Z4108 u39 39),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z2154 98),Z3579,(R u65 Z450 65)⟩,⟨(R u82 Z914 82),Z2365,Z3873,(R u82 Z914 82)⟩,⟨(R u82 Z1325 82),(R (R Z2747 u119 119) u125 125),(R (R Z4018 u87 87) u93 93),(R u82 Z1325 82)⟩,⟨Z1789,(R Z3092 u59 59),Z4128,Z1789⟩⟩,⟨⟨Z542,(R (R Z2221 u111 111) u123 123),Z3651,Z542⟩,⟨(R u82 Z1000 82),Z2525,Z3937,(R u82 Z1000 82)⟩,⟨(R u96 Z1438 96),Z2799,(R Z4039 u91 91),(R u96 Z1438 96)⟩,⟨Z1886,(R Z3200 u61 61),Z4160,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z2065,Z3328,(R u65 Z127 65)⟩,⟨(R (R Z665 u79 79) u93 93),Z2281,Z3765,(R (R Z665 u79 79) u93 93)⟩,⟨(R u82 Z1120 82),(R (R Z2641 u119 119) u123 123),(R (R Z3969 u39 39) u79 79),(R u82 Z1120 82)⟩,⟨(R Z1551 u93 93),(R (R Z2961 u123 123) u125 125),(R Z4064 u93 93),(R Z1551 u93 93)⟩⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z2106,Z3495,(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2330 48),Z3835,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1283 u91 91) u93 93),Z2692,(R Z3993 u39 39),(R (R Z1283 u91 91) u93 93)⟩,⟨(R u98 Z1736 98),Z3001,(R Z4112 u39 39),(R u98 Z1736 98)⟩⟩,⟨⟨Z504,(R u98 Z2163 98),Z3594,Z504⟩,⟨Z924,(R u63 (R u48 Z2388 48) 63),Z3881,Z924⟩,⟨Z1337,Z2753,(R Z4024 u87 87),Z1337⟩,⟨(R Z1794 u97 97),Z3111,Z4132,(R Z1794 u97 97)⟩⟩,⟨⟨(R Z612 u68 68),(R u48 Z2229 48),Z3706,(R Z612 u68 68)⟩,⟨Z1023,(R u34 (R u18 Z2551 18) 34),(R Z3943 u87 87),Z1023⟩,⟨Z1464,Z2898,(R Z4044 u91 91),Z1464⟩,⟨Z1893,Z3222,(R Z4164 u56 56),Z1893⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1936 98),(R (R Z3227 u125 125) u128 128),(R u65 Z25 65)⟩,⟨Z621,Z2252,Z3733,Z621⟩,⟨Z1059,(R u98 (R u82 Z2583 82) 98),Z3951,Z1059⟩,⟨Z1500,(R (R Z2911 u104 104) u128 128),(R Z4049 u91 91),Z1500⟩⟩,⟨⟨(R u1 Z212 1),Z2083,Z3339,(R u1 Z212 1)⟩,⟨Z721,(R Z2299 u61 61),Z3792,Z721⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2647,(R Z3975 u79 79),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z2969,Z4093,(R u96 (R u95 Z1638 95) 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z2122 34),Z3543,(R u1 Z426 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2342 48),Z3854,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1297 18),Z2700,Z4006,(R u18 Z1297 18)⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3013,Z4118,(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z522,(R Z2191 u59 59),Z3632,Z522⟩,⟨Z953,(R u48 (R u40 Z2446 40) 48),Z3886,Z953⟩,⟨(R (R Z1367 u31 31) u59 59),Z2782,(R (R Z4030 u56 56) u87 87),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R (R Z3122 u123 123) u128 128),Z4150,(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1950 98),(R u63 Z3265 63),(R u65 Z31 65)⟩,⟨Z632,Z2259,Z3756,Z632⟩,⟨(R u82 Z1103 82),Z2598,Z3959,(R u82 Z1103 82)⟩,⟨(R u96 Z1538 96),(R (R Z2935 u59 59) u61 61),(R Z4055 u93 93),(R u96 Z1538 96)⟩⟩,⟨⟨(R u65 Z232 65),Z2093,Z3460,(R u65 Z232 65)⟩,⟨(R (R Z747 u16 16) u31 31),Z2311,Z3803,(R (R Z747 u16 16) u31 31)⟩,⟨Z1236,Z2678,(R Z3979 u79 79),Z1236⟩,⟨(R (R u96 Z1658 96) u128 128),Z2989,(R Z4104 u39 39),(R (R u96 Z1658 96) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z2145 98),Z3575,(R u65 Z446 65)⟩,⟨(R u82 Z909 82),Z2362,Z3864,(R u82 Z909 82)⟩,⟨(R u82 Z1319 82),(R (R Z2724 u55 55) u61 61),Z4014,(R u82 Z1319 82)⟩,⟨Z1777,Z3071,Z4122,Z1777⟩⟩,⟨⟨Z530,Z2198,Z3641,Z530⟩,⟨(R u18 Z985 18),Z2511,(R Z3928 u39 39),(R u18 Z985 18)⟩,⟨Z1404,Z2793,(R (R Z4034 u91 91) u93 93),Z1404⟩,⟨Z1880,Z3195,Z4156,Z1880⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3318,(R u1 Z104 1)⟩,⟨Z638,(R Z2271 u112 112),Z3762,Z638⟩,⟨(R u82 Z1113 82),(R (R Z2620 u55 55) u59 59),(R (R Z3964 u79 79) u91 91),(R u82 Z1113 82)⟩,⟨(R u96 Z1542 96),Z2948,(R (R Z4061 u56 56) u93 93),(R u96 Z1542 96)⟩⟩,⟨⟨(R u65 Z239 65),Z2100,Z3465,(R u65 Z239 65)⟩,⟨(R u96 Z815 96),(R (R Z2326 u111 111) u125 125),Z3816,(R u96 Z815 96)⟩,⟨Z1256,Z2682,(R Z3983 u91 91),Z1256⟩,⟨(R u34 (R u1 Z1669 1) 34),Z2995,(R Z4109 u39 39),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z2157 98),Z3589,(R u65 Z452 65)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2374,Z3874,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1329 82),(R (R Z2748 u119 119) u125 125),(R Z4020 u87 87),(R u82 Z1329 82)⟩,⟨Z1790,(R Z3093 u59 59),(R Z4129 u56 56),Z1790⟩⟩,⟨⟨Z547,(R (R Z2222 u111 111) u123 123),Z3661,Z547⟩,⟨(R u82 Z1007 82),(R Z2537 u97 97),Z3938,(R u82 Z1007 82)⟩,⟨(R u96 Z1439 96),Z2802,(R Z4040 u91 91),(R u96 Z1439 96)⟩,⟨Z1887,(R Z3201 u61 61),Z4161,Z1887⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z2067,Z3331,(R u65 Z128 65)⟩,⟨(R (R Z670 u79 79) u93 93),Z2283,Z3773,(R (R Z670 u79 79) u93 93)⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),(R Z3970 u79 79),(R u82 Z1121 82)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R (R Z2964 u123 123) u125 125),(R Z4079 u39 39),(R u96 (R u95 Z1633 95) 96)⟩⟩,⟨⟨Z406,(R Z2112 u97 97),Z3496,Z406⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2332 48),Z3837,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1286 u93 93),Z2693,(R Z3994 u39 39),(R Z1286 u93 93)⟩,⟨(R u98 Z1737 98),Z3003,(R Z4113 u39 39),(R u98 Z1737 98)⟩⟩,⟨⟨(R Z510 u66 66),Z2170,Z3595,(R Z510 u66 66)⟩,⟨Z934,(R u63 (R u48 Z2392 48) 63),Z3882,Z934⟩,⟨Z1343,Z2762,(R Z4026 u87 87),Z1343⟩,⟨(R Z1795 u97 97),Z3112,Z4142,(R Z1795 u97 97)⟩⟩,⟨⟨(R Z615 u68 68),(R u48 Z2230 48),Z3716,(R Z615 u68 68)⟩,⟨Z1025,(R u34 (R u18 Z2557 18) 34),(R Z3944 u91 91),Z1025⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4045 u91 91),(R (R Z1469 u31 31) u61 61)⟩,⟨Z1894,Z3223,Z4165,Z1894⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1937 98),(R Z3229 u128 128),(R u65 Z26 65)⟩,⟨Z622,Z2253,Z3735,Z622⟩,⟨(R (R Z1070 u87 87) u93 93),(R u98 (R u82 Z2586 82) 98),Z3956,(R (R Z1070 u87 87) u93 93)⟩,⟨Z1507,Z2912,(R Z4051 u93 93),Z1507⟩⟩,⟨⟨(R u65 Z225 65),Z2086,Z3341,(R u65 Z225 65)⟩,⟨Z722,(R Z2300 u61 61),Z3793,Z722⟩,⟨(R u96 Z1223 96),Z2656,(R Z3976 u79 79),(R u96 Z1223 96)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z2972,(R Z4095 u56 56),(R u96 (R u95 Z1640 95) 96)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z2125 34),Z3560,(R u65 Z434 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u48 Z2345 48),Z3858,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1303 18),Z2706,Z4008,(R u18 Z1303 18)⟩,⟨Z1746,Z3015,Z4119,Z1746⟩⟩,⟨⟨Z524,(R Z2193 u59 59),Z3633,Z524⟩,⟨(R (R Z964 u87 87) u91 91),(R u48 (R Z2458 u16 16) 48),(R Z3919 u79 79),(R (R Z964 u87 87) u91 91)⟩,⟨Z1394,Z2783,(R Z4031 u87 87),Z1394⟩,⟨Z1852,(R Z3123 u128 128),Z4152,Z1852⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1997,(R u63 (R u48 Z3267 48) 63),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z633,Z2265,Z3758,Z633⟩,⟨(R u82 Z1107 82),(R (R Z2615 u55 55) u59 59),Z3960,(R u82 Z1107 82)⟩,⟨(R u96 Z1539 96),(R (R Z2938 u59 59) u61 61),(R Z4058 u93 93),(R u96 Z1539 96)⟩⟩,⟨⟨(R u65 Z233 65),Z2094,Z3462,(R u65 Z233 65)⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),Z2320,Z3805,(R (R (R Z748 u7 7) u16 16) u31 31)⟩,⟨Z1247,Z2679,(R Z3980 u79 79),Z1247⟩,⟨(R u34 (R u1 Z1663 1) 34),Z2991,(R Z4106 u39 39),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2148 98),Z3577,(R u65 Z447 65)⟩,⟨(R u82 Z910 82),Z2363,Z3866,(R u82 Z910 82)⟩,⟨(R u82 Z1322 82),(R (R Z2726 u55 55) u61 61),Z4016,(R u82 Z1322 82)⟩,⟨Z1778,Z3085,Z4123,Z1778⟩⟩,⟨⟨Z531,(R (R Z2217 u111 111) u123 123),Z3642,Z531⟩,⟨(R u82 Z997 82),Z2512,Z3929,(R u82 Z997 82)⟩,⟨(R u96 Z1433 96),Z2794,(R Z4036 u91 91),(R u96 Z1433 96)⟩,⟨Z1881,(R Z3198 u61 61),Z4157,Z1881⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3325,(R u65 Z125 65)⟩,⟨Z651,(R Z2275 u112 112),Z3763,Z651⟩,⟨(R u82 Z1114 82),Z2623,(R (R Z3965 u79 79) u93 93),(R u82 Z1114 82)⟩,⟨Z1545,(R (R Z2959 u123 123) u125 125),(R Z4062 u93 93),Z1545⟩⟩,⟨⟨Z282,Z2102,Z3467,Z282⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2328 u111 111) u125 125),Z3817,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1271,Z2690,(R Z3984 u91 91),Z1271⟩,⟨(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38),Z2997,(R (R Z4110 u39 39) u56 56),(R (R (R u34 (R Z1729 u2 2) 34) u36 36) u38 38)⟩⟩,⟨⟨Z459,(R u98 Z2158 98),Z3591,Z459⟩,⟨Z917,Z2375,Z3875,Z917⟩,⟨(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),(R (R Z4022 u39 39) u87 87),(R u82 Z1332 82)⟩,⟨Z1791,(R Z3094 u59 59),Z4130,Z1791⟩⟩,⟨⟨Z565,Z2223,Z3697,Z565⟩,⟨(R u82 Z1009 82),(R Z2538 u97 97),Z3939,(R u82 Z1009 82)⟩,⟨Z1452,Z2804,(R Z4042 u91 91),Z1452⟩,⟨Z1888,Z3220,(R Z4162 u56 56),Z1888⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z2076,Z3333,(R u65 Z129 65)⟩,⟨Z671,Z2285,Z3774,Z671⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R Z2643 u119 119),(R Z3971 u79 79),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨(R u96 (R u95 Z1634 95) 96),Z2965,Z4081,(R u96 (R u95 Z1634 95) 96)⟩⟩,⟨⟨(R u1 Z417 1),(R Z2114 u97 97),Z3538,(R u1 Z417 1)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2333 48),Z3840,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1287 u91 91) u93 93),Z2696,Z3995,(R (R Z1287 u91 91) u93 93)⟩,⟨(R u98 Z1739 98),Z3004,Z4114,(R u98 Z1739 98)⟩⟩,⟨⟨Z512,Z2172,Z3596,Z512⟩,⟨Z935,(R u63 Z2394 63),Z3883,Z935⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2776 u38 38) u56 56),(R Z4027 u87 87),(R (R Z1363 u31 31) u59 59)⟩,⟨(R Z1796 u97 97),(R (R Z3118 u123 123) u128 128),Z4144,(R Z1796 u97 97)⟩⟩,⟨⟨(R Z616 u68 68),(R u48 Z2235 48),Z3718,(R Z616 u68 68)⟩,⟨Z1037,(R u34 (R u18 Z2560 18) 34),(R Z3945 u93 93),Z1037⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2907 u119 119) u128 128),(R (R Z4046 u56 56) u91 91),(R (R Z1470 u31 31) u61 61)⟩,⟨Z1898,(R (R Z3224 u125 125) u128 128),Z4166,Z1898⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
