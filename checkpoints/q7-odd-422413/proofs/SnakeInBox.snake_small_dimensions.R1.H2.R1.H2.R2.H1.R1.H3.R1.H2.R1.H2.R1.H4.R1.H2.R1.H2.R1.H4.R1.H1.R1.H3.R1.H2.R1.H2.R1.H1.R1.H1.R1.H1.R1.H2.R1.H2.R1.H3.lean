import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s1238583 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 14564335817) (lf 3342661) (lf 9518817198302440800262)) (node (lf 1269787) (lf 136903762043093) (lf 102264245534736) (lf 1269787)) (node (lf 7046832169) (lf 66528037642313) (lf 138550679928886) (lf 7046832169)) (node (lf 16711622839) (lf 2007157) (lf 16711622839) (lf 16711622839))) (node (node (lf 11476770955) (lf 1818832) (lf 3318163) (lf 11476770955)) (node (lf 120409073868939) (lf 1810525) (lf 117658213859356) (lf 120409073868939)) (node (lf 130853696299178) (lf 131407411962027) (lf 128655746220096) (lf 130853696299178)) (node (lf 1548349) (lf 136905641238745) (lf 1548349) (lf 1548349))) (node (node (lf 15944596496403) (lf 63228026216531) (lf 3506539) (lf 15944596496403)) (node (lf 2214846493) (lf 995415378645057692) (lf 133051511095326) (lf 2214846493)) (node (lf 16308953267) (lf 16175194287) (lf 16308953267) (lf 16308953267)) (node (lf 532511) (lf 139104597278908) (lf 532511) (lf 532511))) (node (node (lf 118208171532423) (lf 1540279456911376406) (lf 3539321) (lf 118208171532423)) (node (lf 106113677910161) (lf 133606435250403) (lf 16107552880) (lf 106113677910161)) (node (lf 3691405351) (lf 132507057660081) (lf 3691405351) (lf 3691405351)) (node (lf 614467) (lf 3309861) (lf 614467) (lf 614467)))) (node (node (node (lf 1204363) (lf 15638012041) (lf 3457357) (lf 1204363)) (node (lf 50031738724379) (lf 1117012018828214424) (lf 11678187544) (lf 50031738724379)) (node (lf 129205167055019) (lf 136905372803273) (lf 119859250413626) (lf 129205167055019)) (node (lf 12953526425) (lf 139104933028083) (lf 12953526425) (lf 12953526425))) (node (node (lf 112160656171146) (lf 1949918) (lf 3473761) (lf 112160656171146)) (node (lf 85837127537679366701088780) (lf 8389369941) (lf 11678236702) (lf 85837127537679366701088780)) (node (lf 62125695672337) (lf 129758144512170) (lf 14362894422) (lf 62125695672337)) (node (lf 68723570745373) (lf 136905573990584) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 47830836387863) (lf 8043744303020015894674) (lf 3441009) (lf 47830836387863)) (node (lf 4362346527) (lf 1827031) (lf 12214255651) (lf 4362346527)) (node (lf 133603213598867) (lf 1958119) (lf 133603213598867) (lf 133603213598867)) (node (lf 1432179869768663070) (lf 3293443) (lf 1432179869768663070) (lf 1432179869768663070))) (node (node (lf 7896026202252887867526) (lf 999917878962176150) (lf 3391869) (lf 7896026202252887867526)) (node (lf 725166411895472272) (lf 827491) (lf 102266795671606) (lf 725166411895472272)) (node (lf 100617327796375) (lf 1085498367650955440) (lf 100617327796375) (lf 100617327796375)) (node (lf 630857) (lf 3162419) (lf 630857) (lf 630857)))) (node (node (node (lf 4764917767) (lf 12175328511995280900106) (lf 3473751) (lf 4764917767)) (node (lf 120407194837147) (lf 1558296054712582170) (lf 117657945423896) (lf 120407194837147)) (node (lf 128654538793098) (lf 136355549880520) (lf 136351925076026) (lf 128654538793098)) (node (lf 103916399648939) (lf 139104933028053) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 3422724115) (lf 7583965201) (lf 3162467) (lf 3422724115)) (node (lf 1302559) (lf 8389369885) (lf 10603749406) (lf 1302559)) (node (lf 132504104607919) (lf 68727060930637) (lf 136354072559706) (lf 132504104607919)) (node (lf 139101174472891) (lf 68727329235005) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 100615985504407) (lf 5704933397) (lf 3359091) (lf 100615985504407)) (node (lf 2214830097) (lf 193520221224992) (lf 12886327360) (lf 2214830097)) (node (lf 2007219) (lf 62129722695729) (lf 2007219) (lf 2007219)) (node (lf 106115557171361) (lf 3547567) (lf 106115557171361) (lf 106115557171361))) (node (node (lf 88520954929301) (lf 8120901719) (lf 3506557) (lf 88520954929301)) (node (lf 1315106069726691362) (lf 1612345848116297798) (lf 117659958689846) (lf 1315106069726691362)) (node (lf 100617260679318) (lf 1666395641519816754) (lf 100617260679318) (lf 100617260679318)) (node (lf 1745097) (lf 3309885) (lf 1745097) (lf 1745097)))) (node (node (node (lf 109960827576454) (lf 15906513101) (lf 3391835) (lf 109960827576454)) (node (lf 120409073885339) (lf 122060556427474) (lf 11678220316) (lf 120409073885339)) (node (lf 97318524510375) (lf 1630362445917470762) (lf 117660629778496) (lf 97318524510375)) (node (lf 103366643826858) (lf 1693419988130267224) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 12013723795) (lf 132505178579089) (lf 3342697) (lf 12013723795)) (node (lf 122056529404058) (lf 139103053766861) (lf 10604027934) (lf 122056529404058)) (node (lf 1466419) (lf 131957302051020) (lf 1466419) (lf 1466419)) (node (lf 12953559197) (lf 1711436585662906428) (lf 12953559197) (lf 12953559197))) (node (node (lf 100615985488019) (lf 14832836821) (lf 3375481) (lf 100615985488019)) (node (lf 4362346521) (lf 63229100089443) (lf 14631157850) (lf 4362346521)) (node (lf 2007229) (lf 1657386792527724592) (lf 2007229) (lf 2007229)) (node (lf 106115490054304) (lf 3178789) (lf 106115490054304) (lf 106115490054304))) (node (node (lf 119309428072601) (lf 5973385241) (lf 85771570872336) (lf 119309428072601)) (node (lf 127005338427527) (lf 130857454854310) (lf 128655075131446) (lf 127005338427527)) (node (lf 66524816023577) (lf 134156727763122) (lf 66524816023577) (lf 66524816023577)) (node (lf 56630687883271) (lf 3547567) (lf 56630687883271) (lf 56630687883271))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 3162439) (lf 1138823)) (node (lf 50029859676187) (lf 119311441764505) (lf 105562780467216) (lf 50029859676187)) (node (lf 1400875) (lf 66528037642281) (lf 105565599039546) (lf 1400875)) (node (lf 106115288719513) (lf 68727597867123) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 11476885643) (lf 1949904) (lf 3375457) (lf 11476885643)) (node (lf 1286173) (lf 8389369947) (lf 119857237147676) (lf 1286173)) (node (lf 130853696299174) (lf 130857723322594) (lf 131954281152576) (lf 130853696299174)) (node (lf 68723839311931) (lf 136904835801273) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 46731190542357) (lf 133605092925651) (lf 3285391) (lf 46731190542357)) (node (lf 18144022437905) (lf 14967070935) (lf 136350046027806) (lf 18144022437905)) (node (lf 16308986035) (lf 16040943847) (lf 16308986035) (lf 16308986035)) (node (lf 483383) (lf 1958111) (lf 483383) (lf 483383))) (node (node (lf 118209782210711) (lf 122610110881943) (lf 3187075) (lf 118209782210711)) (node (lf 106113677893785) (lf 128658297348290) (lf 16241770610) (lf 106113677893785)) (node (lf 101717107957927) (lf 132506789224625) (lf 101717107957927) (lf 101717107957927)) (node (lf 811075) (lf 3326245) (lf 811075) (lf 811075)))) (node (node (node (lf 1597579) (lf 58829979623499) (lf 3359063) (lf 1597579)) (node (lf 50029859659787) (lf 1794139) (lf 100065759117336) (lf 50029859659787)) (node (lf 129204361715851) (lf 136355549880550) (lf 126456320278586) (lf 129204361715851)) (node (lf 16711688377) (lf 16712114419) (lf 16711688377) (lf 16711688377))) (node (node (lf 1187857) (lf 1712209) (lf 3490145) (lf 1187857)) (node (lf 121506840682651) (lf 6241820701) (lf 100066161770526) (lf 121506840682651)) (node (lf 62125695639569) (lf 130857656139946) (lf 136353804124246) (lf 62125695639569)) (node (lf 11658630518499585654812) (lf 1121530463204868280) (lf 11658630518499585654812) (lf 11658630518499585654812))) (node (node (lf 47832447000599) (lf 8929188018558074372242) (lf 3457393) (lf 47832447000599)) (node (lf 18143888220177) (lf 14967038111) (lf 12885426211) (lf 18143888220177)) (node (lf 1515699) (lf 16040911023) (lf 1515699) (lf 1515699)) (node (lf 1581121) (lf 3326211) (lf 1581121) (lf 1581121))) (node (node (lf 84628054144109948558278664) (lf 122060287959190) (lf 3416479) (lf 84628054144109948558278664)) (node (lf 352291) (lf 860261) (lf 105565330604086) (lf 352291)) (node (lf 101167352135846) (lf 1990771) (lf 101167352135846) (lf 101167352135846)) (node (lf 11953940565911115726914) (lf 3522875) (lf 11953940565911115726914) (lf 11953940565911115726914)))) (node (node (node (lf 11208417415) (lf 6241787981) (lf 3490135) (lf 11208417415)) (node (lf 102814874558611) (lf 1558295504352788506) (lf 119856968712216) (lf 102814874558611)) (node (lf 4094042157) (lf 1925227) (lf 138550948364346) (lf 4094042157)) (node (lf 103916399648923) (lf 16980582645) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1812127763) (lf 16174948557) (lf 3342691) (lf 1812127763)) (node (lf 122606352326807) (lf 105181121517887267174711324) (lf 13087522846) (lf 122606352326807)) (node (lf 132503030849681) (lf 68727060930605) (lf 138553095848026) (lf 132503030849681)) (node (lf 12685107357) (lf 68726792364093) (lf 12685107357) (lf 12685107357))) (node (node (lf 118208171548823) (lf 14564368595) (lf 3424627) (lf 118208171548823)) (node (lf 4362346525) (lf 193520221159456) (lf 1425475) (lf 4362346525)) (node (lf 1548473) (lf 62129454063665) (lf 1548473) (lf 1548473)) (node (lf 106115557105825) (lf 3383707) (lf 106115557105825) (lf 106115557105825))) (node (node (lf 88520954929289) (lf 5973401625) (lf 3539325) (lf 88520954929289)) (node (lf 1368103) (lf 1612345848116297766) (lf 119858981978166) (lf 1368103)) (node (lf 1515577) (lf 1666395090623021106) (lf 1515577) (lf 1515577)) (node (lf 1745101) (lf 3162431) (lf 1745101) (lf 1745101)))) (node (node (node (lf 109961364447366) (lf 15906611405) (lf 3440987) (lf 109961364447366)) (node (lf 102815008776339) (lf 122060556427418) (lf 100066027552796) (lf 102815008776339)) (node (lf 131403519221931) (lf 1630361895557480490) (lf 119859653066816) (lf 131403519221931)) (node (lf 103366643826842) (lf 1693419988130267192) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 14161207443) (lf 1080978823225868432) (lf 3359083) (lf 14161207443)) (node (lf 122056529404054) (lf 121510733389981) (lf 126454441230366) (lf 122056529404054)) (node (lf 11289668611578869858322) (lf 138554371817676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16980123837) (lf 1711436585126035516) (lf 16980123837) (lf 16980123837))) (node (node (lf 118208171532435) (lf 1761367) (lf 3424633) (lf 118208171532435)) (node (lf 106113677910173) (lf 106993846205060452603936802) (lf 1425509) (lf 106113677910173)) (node (lf 1098981675520901268) (lf 1657386792259289136) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 106115489988768) (lf 3195173) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 7969822190145161576596) (lf 8120901705) (lf 86871082516496) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 130857387704486) (lf 131953610063926) (lf 127005875298439)) (node (lf 66524279021593) (lf 1099011914909499570) (lf 66524279021593) (lf 66524279021593)) (node (lf 12027736542807803314182) (lf 3178821) (lf 12027736542807803314182) (lf 12027736542807803314182))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 3342663) (lf 1204359)) (node (lf 32437539397651) (lf 119311441666201) (lf 85772107743256) (lf 32437539397651)) (node (lf 10994520700901422022666) (lf 108807751456828358694338600) (lf 13087752250) (lf 10994520700901422022666)) (node (lf 136902151184567) (lf 66528306159701) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 42333143965709) (lf 15973728464) (lf 3408225) (lf 42333143965709)) (node (lf 51131384569877) (lf 6241869853) (lf 138548935098396) (lf 51131384569877)) (node (lf 130853629149350) (lf 1071986469458690218) (lf 133053792796736) (lf 130853629149350)) (node (lf 68723570860061) (lf 136905574121688) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 1237015) (lf 133605361361107) (lf 3375473) (lf 1237015)) (node (lf 2214846489) (lf 1827035) (lf 138549069316126) (lf 2214846489)) (node (lf 102816619585683) (lf 1958123) (lf 102816619585683) (lf 102816619585683)) (node (lf 483359) (lf 1949918) (lf 483359) (lf 483359))) (node (node (lf 118209782145159) (lf 122609976631447) (lf 3219847) (lf 118209782145159)) (node (lf 106113677893777) (lf 133056343859394) (lf 16644423800) (lf 106113677893777)) (node (lf 101717107957911) (lf 1085498367919587504) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728707) (lf 3162411) (lf 1728707) (lf 1728707)))) (node (node (node (lf 1597587) (lf 58829040082955) (lf 3408215) (lf 1597587)) (node (lf 50031738740763) (lf 1558296054712647754) (lf 102264782405656) (lf 50031738740763)) (node (lf 129205167022219) (lf 131957033582792) (lf 131953878499386) (lf 129205167022219)) (node (lf 1531963) (lf 16980549875) (lf 1531963) (lf 1531963))) (node (node (lf 26939175837705) (lf 7583965261) (lf 3514795) (lf 26939175837705)) (node (lf 121506840682645) (lf 8389369933) (lf 102265185058846) (lf 121506840682645)) (node (lf 11215908654132547092496) (lf 1941613) (lf 138552827412566) (lf 11215908654132547092496)) (node (lf 12953559227) (lf 136904768684216) (lf 12953559227) (lf 12953559227))) (node (node (lf 47832447049751) (lf 8929206032956583854226) (lf 3482023) (lf 47832447049751)) (node (lf 35736342732825) (lf 1826975) (lf 12215238710) (lf 35736342732825)) (node (lf 1548467) (lf 1958063) (lf 1548467) (lf 1548467)) (node (lf 11806208974138999439392) (lf 3350935) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 84628054252200188107210772) (lf 122060220809366) (lf 3441021) (lf 84628054252200188107210772)) (node (lf 417827) (lf 893029) (lf 12214362166) (lf 417827)) (node (lf 101167352135830) (lf 64329148555347) (lf 101167352135830) (lf 101167352135830)) (node (lf 1679555) (lf 3244349) (lf 1679555) (lf 1679555)))) (node (node (node (lf 13745036271623) (lf 100344827939109294114947084) (lf 3539287) (lf 13745036271623)) (node (lf 102814874558603) (lf 122610379350171) (lf 136349643374616) (lf 102814874558603)) (node (lf 7315267629) (lf 59930565173291) (lf 12885450816) (lf 7315267629)) (node (lf 102816351084699) (lf 16712114389) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 10134659219) (lf 16174948553) (lf 3359079) (lf 10134659219)) (node (lf 122606218076311) (lf 139103053766869) (lf 117658348077086) (lf 122606218076311)) (node (lf 132504104607889) (lf 139104396091627) (lf 132504104607889) (lf 132504104607889)) (node (lf 16980091067) (lf 1711436585663037532) (lf 16980091067) (lf 16980091067))) (node (node (lf 100615582834823) (lf 14832804051) (lf 3506547) (lf 100615582834823)) (node (lf 35736342700049) (lf 193519952724000) (lf 1597614) (lf 35736342700049)) (node (lf 2007225) (lf 1657386792527921232) (lf 2007225) (lf 2007225)) (node (lf 106115288670369) (lf 3522841) (lf 106115288670369) (lf 106115288670369))) (node (node (lf 119307817394327) (lf 66526426882073) (lf 3383707) (lf 119307817394327)) (node (lf 100617059360903) (lf 1612345848116068390) (lf 12214640694) (lf 100617059360903)) (node (lf 66524279136297) (lf 134156727894226) (lf 66524279136297) (lf 66524279136297)) (node (lf 116561924391106) (lf 3350935) (lf 116561924391106) (lf 116561924391106)))) (node (node (node (lf 1138699) (lf 15906480269) (lf 3490139) (lf 1138699)) (node (lf 102815008776331) (lf 120960977617050) (lf 102265050841116) (lf 102815008776331)) (node (lf 131403519221927) (lf 131407546245291) (lf 12885729344) (lf 131403519221927)) (node (lf 103366643761306) (lf 1693419988130136120) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 12013756563) (lf 1728595) (lf 3441003) (lf 12013756563)) (node (lf 122056462254230) (lf 139103053717661) (lf 128653464518686) (lf 122056462254230)) (node (lf 12550856883) (lf 138554573168844) (lf 12550856883) (lf 12550856883)) (node (lf 532539) (lf 139104664527069) (lf 532539) (lf 532539))) (node (node (lf 118209782145171) (lf 1540279456911474758) (lf 3449251) (lf 118209782145171)) (node (lf 88521357598865) (lf 106994141352965631956762658) (lf 15436464230) (lf 88521357598865)) (node (lf 1499191) (lf 132507057856721) (lf 1499191) (lf 1499191)) (node (lf 106115221553312) (lf 3227941) (lf 106115221553312) (lf 106115221553312))) (node (node (lf 7969822186296669536392) (lf 5973286937) (lf 11678122000) (lf 7969822186296669536392)) (node (lf 126455515504774) (lf 1908841) (lf 133053121708086) (lf 126455515504774)) (node (lf 12953526455) (lf 1099011914909499570) (lf 12953526455) (lf 12953526455)) (node (lf 1646665) (lf 3227973) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 1597575) (lf 14564270217) (lf 3342667) (lf 1597575)) (node (lf 32437539397643) (lf 977398781112287384) (lf 86871619387416) (lf 32437539397643)) (node (lf 102816082649227) (lf 136904835915977) (lf 117660227125306) (lf 102816082649227)) (node (lf 136901614297241) (lf 68727597867093) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 112159850864778) (lf 15973728464) (lf 3440993) (lf 112159850864778)) (node (lf 85835946946058649289785356) (lf 68725718605853) (lf 10603487262) (lf 85835946946058649289785356)) (node (lf 1450033) (lf 130857723322538) (lf 136352327729216) (lf 1450033)) (node (lf 68723839311901) (lf 136905574121656) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 47830433718291) (lf 133605361377491) (lf 3408241) (lf 47830433718291)) (node (lf 2214846481) (lf 14967070879) (lf 1425443) (lf 2214846481)) (node (lf 133603213631667) (lf 16040943791) (lf 133603213631667) (lf 133603213631667)) (node (lf 450591) (lf 3162371) (lf 450591) (lf 450591))) (node (node (lf 7895918115861830975622) (lf 122060287959250) (lf 3375485) (lf 7895918115861830975622)) (node (lf 106113677861009) (lf 133056612294850) (lf 16912859260) (lf 106113677861009)) (node (lf 101717107859607) (lf 1085498367919390896) (lf 101717107859607) (lf 101717107859607)) (node (lf 1859779) (lf 3211569) (lf 1859779) (lf 1859779)))) (node (node (node (lf 106662426919046) (lf 58829979607051) (lf 3424599) (lf 106662426919046)) (node (lf 102815008792731) (lf 1558296054712647706) (lf 105563317338136) (lf 102815008792731)) (node (lf 128655344124075) (lf 136355080093896) (lf 133053390143546) (lf 128655344124075)) (node (lf 11584825526706189451290) (lf 16443662549) (lf 11584825526706189451290) (lf 11584825526706189451290))) (node (node (lf 936845489248239752) (lf 7583965257) (lf 3539297) (lf 936845489248239752)) (node (lf 8117414155484147122316) (lf 6241755165) (lf 105563719991326) (lf 8117414155484147122316)) (node (lf 106114751783057) (lf 68727060930667) (lf 133055537627226) (lf 106114751783057)) (node (lf 106115557187741) (lf 2072701) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 100615582834835) (lf 5973385299) (lf 3506545) (lf 100615582834835)) (node (lf 2214830105) (lf 193520221225040) (lf 12483674170) (lf 2214830105)) (node (lf 1466517) (lf 1974385) (lf 1466517) (lf 1466517)) (node (lf 106115557171377) (lf 3482023) (lf 106115557171377) (lf 106115557171377))) (node (node (lf 84628054252200188107210760) (lf 1777753) (lf 3473789) (lf 84628054252200188107210760)) (node (lf 811043) (lf 1892455) (lf 13087719478) (lf 811043)) (node (lf 101167352037526) (lf 1666395641519816786) (lf 101167352037526) (lf 101167352037526)) (node (lf 1679561) (lf 3277117) (lf 1679561) (lf 1679561)))) (node (node (node (lf 40133852274697) (lf 14832771277) (lf 3359067) (lf 40133852274697)) (node (lf 120407060603019) (lf 122610245066907) (lf 86871887822876) (lf 120407060603019)) (node (lf 7315365933) (lf 1630362445917470794) (lf 13087801408) (lf 7315365933)) (node (lf 846779546229620890) (lf 66528306077785) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 16174948497) (lf 3506535) (lf 10403111059)) (node (lf 999887088878043286) (lf 121510733455517) (lf 119857371365406) (lf 999887088878043286)) (node (lf 131953275027600) (lf 132507057873101) (lf 131953275027600) (lf 131953275027600)) (node (lf 139100906021021) (lf 1711436585663037500) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 118209782161559) (lf 16443416787) (lf 3252619) (lf 118209782161559)) (node (lf 2214797329) (lf 1859683) (lf 14362722390) (lf 2214797329)) (node (lf 1548437) (lf 1657386792527921200) (lf 1548437) (lf 1548437)) (node (lf 106115490054320) (lf 3522845) (lf 106115490054320) (lf 106115490054320))) (node (node (lf 119309428007063) (lf 8120901717) (lf 83572547584016) (lf 119309428007063)) (node (lf 127005875364007) (lf 130857454854370) (lf 126456051843126) (lf 127005875364007)) (node (lf 66524279136281) (lf 134156727894194) (lf 66524279136281) (lf 66524279136281)) (node (lf 56630687899719) (lf 3522881) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 5033385995) (lf 15973728464) (lf 3244381) (lf 5033385995)) (node (lf 120409073901723) (lf 122060489244826) (lf 105563585773596) (lf 120409073901723)) (node (lf 131403384971431) (lf 130307900334251) (lf 126456722931776) (lf 131403384971431)) (node (lf 102816283967642) (lf 1693419987324829752) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 14161240211) (lf 63227623530515) (lf 3457387) (lf 14161240211)) (node (lf 1318945) (lf 139103053652125) (lf 131951999451166) (lf 1318945)) (node (lf 12282388627) (lf 1974511) (lf 12282388627) (lf 12282388627)) (node (lf 532535) (lf 139104597409980) (lf 532535) (lf 532535))) (node (node (lf 100615985488007) (lf 1540279456911474710) (lf 3506553) (lf 100615985488007)) (node (lf 106113677910169) (lf 106994141370980030466244642) (lf 15704899690) (lf 106113677910169)) (node (lf 3825655859) (lf 132507057856689) (lf 3825655859) (lf 3825655859)) (node (lf 581699) (lf 3260709) (lf 581699) (lf 581699))) (node (node (lf 7969822190145161560200) (lf 8120901657) (lf 100065222246416) (lf 7969822190145161560200)) (node (lf 3825606697) (lf 66528037642343) (lf 136351656640566) (lf 3825606697)) (node (lf 12416639129) (lf 133605831098546) (lf 12416639129) (lf 12416639129)) (node (lf 5973352521) (lf 3293509) (lf 5973352521) (lf 5973352521))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10d229ac20103e9 0xf441fb443588ea 0x14de22e845a87ef 0x14e622d845d0891) (w 0xb8417b453b86b6 0xa1614281f485ef 0x109a29ec1bf0999 0x116e22d853f88ba)) (q (w 0xbfc1cc454185aa 0x151621a84588a87 0x4922a3c23108f5 0x14ec2a145498212) (w 0x15407a816e8a77 0x153617083228a97 0x153e25481090959 0x154611880d705a9))) (q (q (w 0x154e27581c7095d 0x15560de81bf09d1 0xfa22abc1bd099d 0x18c05e43e988c6) (w 0x156e100826a8ab3 0xbfc1cf853906ad 0x11ac2124539865e 0x14c05d455d88d2)) (q (w 0x14a6294800e8abf 0x12b22b0c42d0855 0x25400745638386 0x11d420b45658126) (w 0x119a2b4c4230acf 0x145c007456b8ace 0x15be282800e8adb 0x1342141c2830509)))) (q (q (q (w 0x11742074285869a 0x15ce23a840a8ae3 0x714257457588b2 0x13bc0074577837a) (w 0xae615c81f489df 0x15e6278827109fd 0x11a22bdc5730845 0x6b4274446988d6)) (q (w 0x15fe04e80b88afb 0xf8a2c0c3fb03d5 0x10041e6c0f1079a 0x41c09243e383d6) (w 0x16160df84aa8b07 0x161e0cd80230331 0xc9a2c4c1e504d9 0xb3405e458b8212))) (q (q (w 0x163e1a683c48b1b 0x10622c8c13103ad 0x11ae206841988d6 0x5aa2c9c1590751) (w 0x7142674595829a 0x3dc2ca45978952 0x3dc1a582f88b2b 0x16661a6822685f3)) (q (w 0x12cc2568583001d 0x7042684583869a 0x79c17d459b8952 0xbd617f82f48b3b) (w 0x3a2cfc4d5001d 0xb6425e45a18b12 0x41c09045a38982 0xd94101830e8b4b))))) (q (q (q (q (w 0x4f40cc45a786ce 0x5b22d5c1ad0b53 0x112a2d6c04f028a 0xc9c17343cf879e) (w 0x9c427243278016 0xcf22d7c4d70897 0x7cc11d45b18432 0x11d421d41f183e2)) (q (w 0x10ee11e829e8477 0x1142229c45d08a5 0x1176222845188ea 0xcea2d9c459073d) (w 0xcee1b483650466 0xd960a581530335 0xe721e3c463078d 0x9fc1ce4385870a))) (q (q (w 0x16de1c184c28b6b 0x16e61b8845108b1 0x111a2dbc5b70989 0x4c41b4444788d2) (w 0x16f6150829a8b77 0xfaa2dfc23503e9 0x5dc2da43d187a2 0x16d602d80bc87d7)) (q (w 0x48211ac2350449 0xad415c45c18212 0xae609884be856b 0xce221fc44d087d) (w 0x79414f45c386c2 0x171e1c0839c8b8b 0x8a22e4c32f0775 0x91c14f45cb868a)))) (q (q (q (w 0x173e19783588b9b 0x87a2e8c3490451 0x4c13645d38692 0x175e13a839c8bab) (w 0xeb22ecc3a90a4d 0x42c09245db85fa 0x177e07e81708bbb 0x17860ee815303b5)) (q (w 0xf4e1e984670775 0x7ac00083c707f5 0x10400b8015078f 0x32c036806f0086) (w 0xd2c1a382e28087 0xfee0a381708197 0xb522f1c147033d 0x10b422745e58462))) (q (q (w 0x66c0a9816c8bcf 0xd1410f45e9828e 0x17ae1e084e6843f 0x105a2f6c13f02d9) (w 0xcbc18b43d387a6 0x9842bd82d4862f 0x5440ac819884c3 0x9fc2a0839e882f)) (q (w 0xb24136454185fe 0xa3c2b482d08bdf 0xf2c1fa84068be3 0x10aa108c0010422) (w 0x51c1bb44078bce 0x24604880b88857 0xb422f3c14b0751 0x178a207c40f0a7e)))))) (q (q (q (q (q (w 0x6dc24c453f821a 0x178e15182a509ce 0x13322f9c2a30bd6 0x165c0a385f5838e) (w 0xe3c1bc45f78952 0x5041bc438f828e 0xe3e1c785968bf3 0x17d22f9c2a10be5)) (q (w 0xe3e16684a9071e 0xe7a200c40103d5 0xbc617f82f10a8a 0xe921c7c38f0b95) (w 0x10b4209454586ba 0x17ee0c481dc8827 0x87a29ec53d09a1 0x13541c781f50432))) (q (q (w 0x17f616684a8843f 0xf0c11145ff838e 0x7d4300c2190447 0x87e10f84d5071e) (w 0x5ac0b6801301f9 0xa661628298871f 0x1332301c2c90b95 0x165c0e385e98bd2)) (q (w 0x92401d803f0952 0x87c26a82c5059a 0x180e0f986030b96 0x165a302c3af0679) (w 0x139c1e0859b0362 0x95c12a82cd0c0a 0x87c26a860303ea 0x4d42fd46038b96)))) (q (q (q (w 0x314268847d0912 0x17ee05f80c9018e 0x15c6213857104bd 0xddc18f81990b2d) (w 0x94c1d485e702a6 0x180c19b81f504ae 0x172c166821f09aa 0x11402685e88c0b)) (q (w 0x133c23a840b04be 0xb44040808d0846 0xa8c30285af0be2 0x8f416684a90bf6) (w 0x139c12284d90b96 0x7d412184d7066a 0x87c26a8603066e 0x2361fe81ea809b))) (q (q (w 0x9b210fc3430789 0xe2c2fc424380c6 0x7ae1ff81ea848b 0xe3a19bc45b0731) (w 0x13340a3837902aa 0xb342548597038e 0x10b420e438f8b96 0xa7e050829e87fb)) (q (w 0x2ea1ffc1c3099d 0x17d4254440b80a2 0x166c04f8556883b 0x23c0d7819a885b) (w 0xb841a1832288eb 0xe3e026838f05c3 0x13560b6801302d5 0xea22f4c2cd0789))))) (q (q (q (q (w 0x79c17245f5830a 0x9260f2824885cb 0x92a126c1e50499 0xb0c2e6424b83ca) (w 0x17e616685988b9b 0x163a2fdc2c90ba5 0x72c2164603859a 0xbae1758304885b)) (q (w 0x412076c0ed0275 0x77c0fd40eb81d6 0x4ee07782dc820b 0xb7a0efc0ef05b5) (w 0xd342d240ef81de 0xb6e16680ba83f7 0x8420e7c1cf0b29 0xf2400041e183c2))) (q (q (w 0x61e580008423 0x3c216ec3d901e1 0xf7407842df87b6 0xf261ef80f0860b) (w 0x722078c3e101e1 0x102410a41c987e6 0xfe41ea4215889a 0xf561fc83d68797)) (q (w 0x100a1ebc4630861 0x118c1f243d988c6 0x72623181c887b7 0xc1216fc46505bd) (w 0x115c046430588ae 0xf2622183c8811b 0x7aa108c4210421 0xfd400041eb8842)))) (q (q (q (w 0x4ee0f1813a8003 0x3ba0efc1e303bd 0xba409d40ef83c6 0x77e17481de8277) (w 0xb8a077c2e901dd 0x8642e141e383ce 0xba61a385dc8433 0xc9a1eec4b3001d)) (q (w 0x61426643278046 0xf121efc1c309a2 0x7fc1f143e1867e 0xf96011811083ff) (w 0xfce1ce857504bd 0x95e1bb825706fd 0xeda1fac03b0491 0x6240ec43f9888e))) (q (q (w 0x102611e83788807 0x137a210c23d04bd 0x15ac14744318b96 0xa3c235825e8887) (w 0xfce02583f2888f 0xf7e267855707bd 0x113602f80590b3d 0x137222bc08f099d)) (q (w 0x12c12f44638ba6 0xfce0bb83f288cb 0x1372235c0370b3d 0xcc41f1456b8ba2) (w 0xe041d443318666 0x20c153828e8aeb 0x10e1e580428b2b 0x9a6165805304d1))))))) (q (q (q (q (q (q (w 0xafe15e82bf03e9 0xc0c1ad80ff0735 0x170e19783b48b4b 0xbda2e9c05304d5) (w 0xe341bb42f78686 0x23420f82b28bbb 0xace1e68438811b 0x107e1dc855d05a1)) (q (w 0x170a191c2e50645 0x28414d44398706 0x1340f7833c8b87 0x97a026c3430a9a) (w 0x6c40ce433d8ae6 0x15362b882d08687 0x5aa2b8c0990335 0xac41694605828e))) (q (q (w 0xaec15b81f48c0f 0xaee1c083a6856f 0xeea304c18503ad 0x694169855d8aba) (w 0x52c0b7460b8562 0x183602f80fb02e2 0x85e12c82170a69 0x14d61c98181074d)) (q (w 0x183e1c981b50781 0x66a308c1810751 0x18560d98613827a 0xa4616885690521) (w 0xb4a2b4c38b0c21 0xf5c16e4611880e 0x7a408240ef81de 0xcc00081e1080a)))) (q (q (q (w 0xa341478011003e 0xf9a000c25f04ba 0x9cc232401f85be 0x8c406882d28067) (w 0x7a60ac819a83c3 0xb4c146c40706b1 0x9740088104880b 0x904000401184be)) (q (w 0x41617783228003 0xb4212ec3830771 0x414000432388b6 0x4162b385730626) (w 0x8d2189c04d09b9 0x8cc2df4235867e 0xaf615e83c08467 0x108a15dc2bb0769))) (q (q (w 0x5b2082c2d1020a 0xb14114445b82fe 0x16fe129824c88cb 0x8a230bc2c90ba1) (w 0xcdc16a46198592 0x186e1178301066f 0x462c083d90021 0xd6a1ecc41308a9)) (q (w 0x160611885e5080e 0x174a30ec24104bd 0xe4c1d445d38506 0x18860c581d68c3f) (w 0x165a10bc2170749 0xb421d2c0db035e 0xc322aec2b10aba 0x188e10283c50692))))) (q (q (q (q (w 0x6b4312c2cd0b2d 0x138a314c1d90c4f 0xbbc26f800105c2 0xd5c186832d065e) (w 0x138426384d3024e 0x6b40eb400185fa 0x15cc2b383cf0002 0x17cc16884230852)) (q (w 0xb1426b859709b2 0x18a405f82c9059a 0x139c1d183a10c46 0xc42000c20504de) (w 0x1332000c001040a 0x12a42fb81c702d6 0xbbe072813685c3 0xaea2f9c1d903ae))) (q (q (w 0x11a42e584df065e 0x126415882d1084a 0x9bc27384e10be6 0x10c215dc1d9017e) (w 0xa342f24623865e 0x415d46298462 0x18ae0ac83a68577 0x1264316c2b1083d)) (q (w 0x18be0d080bf074a 0x62c000862b0575 0x4c01b80668577 0x13340b5816d04c6) (w 0x39c07084a9038e 0x133c0a881370336 0x109423483b9034a 0x17cc24c82b105a2)))) (q (q (q (w 0x139c0eb81d9017e 0x18ac1d3838104de 0x6142ff84cc8be7 0xaee00082bb0be6) (w 0xc0c1c381a907c5 0xed41dd822d045e 0xf3c234835906ae 0xac41688429084a)) (q (w 0x18a423e80e50932 0x49c26384d309b6 0x76431185f3817e 0x17fe272826f03ae) (w 0x14ea205c40b0999 0x8ac231453b85fe 0xf3c1ab835905fe 0x126415883bb08de))) (q (q (w 0x172c26f832f0372 0x118e0d081dd024e 0x109423486230775 0xe9424c82b105a2) (w 0x17fc0d08463017e 0xee2231c4e504de 0xcc41f782a90356 0x11a429b85a50792)) (q (w 0x10a42128427079e 0x12a411885e5038a 0x28c07280db08fa 0x72c26384d309b6) (w 0x2fc1c1861b0666 0x8fc0af80ec8793 0xfa40ef836f06e2 0xcc41e682dd0866)))))) (q (q (q (q (q (w 0xe740d2830301db 0x14dc1dc83990a86 0x1094213845108d2 0x126415882d10846) (w 0x136c1c1861b0792 0xcbc05f84c709a6 0x39c24441df8666 0x8c4198847d02f6)) (q (w 0xe7c1ad8387045e 0xbdc26e82ff0a86 0x10a421383cf0a6e 0xbbc24c82b105a2) (w 0xcbc26f81df09c6 0x76409380bf0be6 0x131c26984db03ae 0x118c313826f09c2))) (q (q (w 0x133211fc4e509c2 0x133a177c1c702fa 0x52c26681c308ea 0xbde17784a902fa) (w 0xf2626f85390ad5 0x12a424480770175 0x158416880c1019e 0x5cc137839f08be)) (q (w 0xf2610f83c880ef 0xac403b82ff09ba 0x76c09382f70932 0x1de0a9817304de) (w 0xbde06d82ef0951 0x83407543e980ee 0x4ec18b80eb8632 0xf341eb83db0802)))) (q (q (q (w 0x137c0d481a505ba 0x1374198821f0776 0xc0c1808383070e 0x14dc1cf839d05fe) (w 0x1094213823b08d2 0x126415882d10846 0x136c03b80bf07d2 0x5cc13784c709a6)) (q (w 0x1dc17785fc80ef 0x1024008407789c2 0xb2416684d70bee 0xe1c1988359045a) (w 0xbfc18183010702 0xf3c29b839f073a 0x108c21484270ae6 0x4626384d309b6))) (q (q (w 0x8361dd8351073d 0xaec2728077047d 0xcc2000c4e70002 0xc040764077870e) (w 0x150c0d481a50606 0x10e41da839d0732 0x108c22883830772 0x109c29b842508d2)) (q (w 0x87e205848881db 0x8bc198817b02ea 0x136c1ad8357073e 0xcc20bac4c709a6) (w 0xe641db82a90602 0x109423483830772 0x5d2116c4270a6e 0x5d6181839f01fe))))) (q (q (q (q (w 0x77e1c181df0769 0x8fe181817b073d 0x85402680eb09bd 0x165a012c12d004a) (w 0x3ae0ec804d835a 0x856117830106b5 0x85403b82cd02e9 0x3ac1d484e5070e)) (q (w 0x14dc1dc83bb0702 0x109421383cf08d2 0x131c26984db0852 0x7640d081dd024e) (w 0xb34067821e82eb 0x133c2cb84990386 0x5d416881ad0372 0xb1c048417583b2))) (q (q (w 0x12640d785970123 0x85615182b109b2 0x122210fc59303b1 0x16bc13f82cb0abe) (w 0x5d4075821f09ca 0x3ae27081d9042a 0x135c26c810509c5 0xf1416482c50716)) (q (w 0xcb419784df068a 0xeb41d482fd06ae 0x10a41e784c709a6 0x41609380bf05a2) (w 0x5b4009810d08d5 0xb8426f81990336 0x17cc271832f0bee 0x133408284e503be)))) (q (q (q (w 0x11a42548597038e 0x75c05f82d1084a 0x8c42ed835a820b 0xf3c08280e108fa) (w 0x49c05f82d10852 0xc4c271410d83ae 0x43427281df05fe 0x18a41ad832f09be)) (q (w 0x414070847d0462 0xf3c27081d7024e 0xb4421284690852 0x139c00080eb017e) (w 0x1364044828e820b 0x5dc0e485cb058e 0xc041c7839f047a 0x8fc03b82dd03fa))) (q (q (w 0x13405880df0912 0xea427281df09c6 0xe04197833309be 0xe9431783bb0932) (w 0x11a429b81050342 0x108c21284270ace 0x131c26984db05a2 0x3ac05f81cb09c2)) (q (w 0x135a082c4e70002 0x1224164810d84e6 0x11f41a280e7078a 0xd6c197823109be) (w 0x5d621483cf06ae 0x5ac03285fb01f9 0x9cc09e84d702da 0x8c423e80e70912)))))))) (q (q (q (q (q (q (q (w 0xbf40ba82d30456 0x165c0e384cd075a 0x5d609380bf0952 0xeb41e782fd06b5) (w 0x11f411882d30852 0x49c05f817501c2 0xd64181833082eb 0xb4c21483cf06b6)) (q (w 0x1224073847d0462 0x139413b827b04fe 0x136c0eb812702ea 0x5d605f84c709a6) (w 0x1320e4c5750771 0xb4c118847d01c2 0x2fc0e484710ac2 0x1320e4c1750342))) (q (q (w 0x139413f848901be 0x138408281750392 0x136273800101d6 0x3941d2813703ad) (w 0x3ac02682b10932 0xf22000c00109ce 0xe0c26e84e30022 0x14dc1cf839d05fe)) (q (w 0x115c24c4011884e 0x122426680cf0386 0xb3405c818902fa 0xbbc254801105a2) (w 0x76c093818b09ca 0x14dc106404d82e6 0x1094213801108d2 0x1360a9804c81d7)))) (q (q (q (w 0x126417780910951 0x13415182b109b2 0xb2c2af404d89c2 0x60c26681c70952) (w 0x13942d7827f0912 0x92026c04d0316 0x10041f383db0276 0xb7c16e84dd0866)) (q (w 0xc041a98387079a 0x138c080835105fe 0x694076839f073a 0x126411d85370226) (w 0x108c21484270022 0x136c16880eb05ee 0x139c27084c709a6 0x4605f81730396))) (q (q (w 0x9606f81830839 0x1340c5801109c9 0x1262008c4e70002 0x13400882b105ee) (w 0x1392008c4e70002 0x1224008827f0316 0x139c000804d004a 0x4c01d800e8003)) (q (w 0x48c07c82e28023 0x48426640258212 0x14c245403b824e 0x13627f857904fe) (w 0x1332029c2a50be1 0xb9419540918c06 0x3b60a6837881d7 0xfd2082c14d0781))))) (q (q (q (q (w 0x15cc2d9413b84a6 0x100a0bac25f05fa 0x5240cd41c98372 0x8360dc81d883bf) (w 0x66210ac0e103b9 0x125a01ec19d007a 0xcb41ac421f81a2 0x99c008826a845f)) (q (w 0x9ee2df826a84ef 0x482154c039001d 0x3dc0b742bb8682 0x17bc129826a85bb) (w 0xb860be816e85bf 0xb0202dc05b016d 0x2de1e083bf0436 0xbf41c083f906ad))) (q (q (w 0xdca171c3ad0752 0x86c19442ef8876 0x5441df42f78536 0xc060ce819b063a) (w 0x1a2181c38906e9 0x92a034c0030012 0x17c07e425584aa 0xc3202fc16d02d6)) (q (w 0x80c1d54313840a 0x158c25543178402 0xca613885f0863b 0x17c2198c34d0241) (w 0x71427443518482 0xdd618e8353838e 0xe1e2a981c10b09 0xe6a1c7c0f50249)))) (q (q (q (w 0x5541bb43a58b72 0xee61a3858a8757 0x5fe0c4817f070d 0x14621ddc09b0179) (w 0x2ea1e4c2cb04e2 0x1e6165826900f2 0x6240bf86030a79 0xf36191839c84d3)) (q (w 0xf5e04d809d0ad9 0x140a1edc0f709a1 0x13ac07c81c307ae 0x2f21ebc3db0a7a) (w 0xb342e843db80a2 0xfa6166822487cf 0x6621f7c58d02fd 0x17a40bf43f582a6))) (q (q (w 0x100621a82f287f3 0xca2201c5370b8d 0xd0419c43298482 0xf041df81110436) (w 0x62414283f88813 0x1441b284e88313 0x6fc0de817f07de 0x52c1fa43ef8312)) (q (w 0xa8c15284a487eb 0x102e1a6812487f3 0x5fa219c61106b5 0x14403c443b8c06) (w 0x51c201837880f3 0x90416884e3084e 0x8f403c84d70b5e 0xa940c384e502e6)))))) (q (q (q (q (q (w 0x9a4069842d09b2 0x5fc2ab808f0932 0x9aa03cc18907de 0x17c413785af0596) (w 0x126415280d300f2 0x10b42ab84d9011e 0xfbc04081890876 0x5fc1348051030e)) (q (w 0x61e1a6812280f3 0x18c2ab83d70bbd 0x6260b182cb0b1e 0x156c13582530511) (w 0x1e416580630442 0xf5e13f805284d3 0xfbe298827f0925 0x9b40c4818504d1))) (q (q (w 0x13420c4c2cb00c6 0xf5c24442698aae 0xf5e27284d90932 0x624201c14b02e1) (w 0x224029418980c6 0x136424c848904fe 0x8c42a0442d89ca 0xb2c0c485588877)) (q (w 0x9a407a84028313 0x8f4123842c8807 0x18c1708402848f 0x35c21d42e18312) (w 0x122423e84dd09c2 0x384144823509ca 0x175413b80bb04a6 0x183420182e101ea)))) (q (q (q (w 0xb2c2c4807902e6 0x6260c4800300c6 0x61411ac60304d1 0x70c27541898312) (w 0x10ba13bc5550a06 0x70c04840438086 0xffa144c1890123 0xa240c484e90c06)) (q (w 0xb2c04d805a8313 0x9ee13d85d480b7 0xbba144c09b0b69 0x16f416942e188a2) (w 0xb8616c82e10846 0xeea177c0f502e1 0xfd40c443bb8596 0x100e04f819c87ff))) (q (q (w 0xeea121c2cb0485 0x624301853d00c6 0x18c16580bc8777 0x10ee301853d085b) (w 0xddc190c3210789 0x94c12681550222 0x27404f819504d6 0xffc12183bb0876)) (q (w 0x624165853d00c6 0x94e0c582438c06 0x180c16583e10001 0x2741b243bb8486) (w 0xa2430181890b3e 0x14ca144c1890596 0xfe61fc84a30562 0x2040ce83010221))))) (q (q (q (q (w 0xb021ebc23d07ae 0xf04133821b04b2 0xf341c083d7077e 0x1264272827f054a) (w 0x5cc1e284d90912 0x94c30182cb00f2 0x90c0e880db017e 0x6241dd82890006)) (q (w 0xc040a8840884a7 0x27c201819b078a 0xa2400183bb04a6 0x90c0c482cb03a2) (w 0x167c03080ba8487 0x16c30182cb0afe 0x138a02dc1890486 0xc8411e824106fa))) (q (q (w 0x17aa05dc4d909ae 0x2ec22382a1054e 0x122424c84e504ea 0x11408884d909ae) (w 0x27c047808100d2 0x5540c583650332 0x16c03c853d0296 0x1a405a836480d3)) (q (w 0x2d619f800080d3 0x2f205dc40f0c39 0x6c405a418980d2 0xb6c16680690452) (w 0x14f2034c41d0a7a 0x14f403481d9035a 0x2d60d681d880d3 0x1a2114c11b07e9)))) (q (q (q (w 0x86c19c42438c06 0xf041df810904a7 0xa260aa826787ea 0x5fc180c57d03b1) (w 0x5fc05a43218916 0xc8205ac387090e 0x6341c380b5038e 0x71c1ee40b58486)) (q (w 0xd1c2a4417f89de 0xeee196858a8643 0xf3627d81c7097d 0xfe0ef803f06f1) (w 0xf020efc3bb0979 0x554129c3bf04a6 0x63418043bb8212 0xc060e38243070e))) (q (q (w 0x13e4197827f0c51 0x13fc05a83f50212 0x4bc23f81270316 0x1a41c38131079a) (w 0x99c28043d78486 0x4c423f80c307ae 0x71c05a8069025e 0xe1c0d6830102aa)) (q (w 0xe1c0d681db0486 0xa240ec40b58486 0x8c41ac4267835a 0xa3a144c46f079e) (w 0x12dc22083fd0546 0xb5c11e82970632 0x131419783ab06f2 0xac424b42978102))))))) (q (q (q (q (q (q (w 0xc0615184b70132 0xf1414b84c10872 0x18a214bc4c3098a 0xd921ebc27f01ae) (w 0x62c0aa814b052e 0x131419781030512 0x76411484bd04ce 0x11ec09883cd035a)) (q (w 0x49c0348387025e 0x52c0cc8243016a 0x90c1c381ad03b2 0x1a42a7819880d3) (w 0x2d40c681d90296 0x1a61218387035a 0x1a4114c1ad03b5 0xd62034c243070e))) (q (q (w 0x48a0efc5cf03be 0xc4c1d442438026 0x84c0ff4267874e 0xed41aa811301fe) (w 0x12ea0ffc357076e 0x4640b5429785e6 0x12b40a884170627 0x72c0de83870b36)) (q (w 0x105c011819a86af 0x75a1fec15102b2 0x6d41df43ff8362 0x6041c3440f8726) (w 0xb0412c83a90316 0xd92145c0a30516 0xd041d383f507ca 0xa2c24b42c186d2)))) (q (q (q (w 0xc2415a82bf096e 0x86c1c984b30582 0x86e20783350c1e 0x85e259835d042d) (w 0xe9c29a818b070d 0x85c10d835f0726 0x85e1c9860f081e 0xe4c1d4818b0aed)) (q (w 0x164210dc217095a 0xa2e2cb85770376 0x86c10b84ad0746 0x12bc29a8584842f) (w 0x85c1c983a70316 0xad611b80e88437 0xa2e18e817d0515 0xafe25681bd095e))) (q (q (w 0x16ea145c28b0959 0x66c01181110812 0xb061df83350332 0x4f40a585910839) (w 0x76c05582b48747 0xe8c0cd82c106c2 0xafc0da83bf0782 0x8f41be84c08583)) (q (w 0xf121b0c5f10652 0xb5c1b084b7052a 0xb44211823b0632 0x12f4150827501b2) (w 0x6640cd81030102 0x166c1c38341027a 0xcb419a82c1095e 0xafc0da83c1077e))))) (q (q (q (q (w 0x121c10d84c3096a 0x8c20486188437 0xefc19a81990336 0x48a10dc21b036a) (w 0x264256429581ee 0x68e0d381a3092e 0x88215fc27507e5 0xeb426142218446)) (q (w 0x1ea111c26f04e2 0x163c266407b80f2 0xdd427882cb0583 0xcd613981c3031a) (w 0x122a188c2030621 0xeb219ac1c3066a 0x9cc24a4361830a 0x9fc248437d84e2))) (q (q (w 0xc341b182ba87e7 0xfcc29542bb8406 0x5440b6436386fa 0xfce2d0852886fb) (w 0x10ca21dc1e306fd 0x49c097847b0462 0x10ce2c881d7097e 0x12d4220c34d0c31)) (q (w 0x11462438273088f 0x114222bc3930989 0xdf2228c1c50c06 0x135c1ef85f500c6) (w 0x122413f827309ca 0xcd422882690b2e 0x76219ac18d04de 0x37c028807b02ae)))) (q (q (q (w 0x1e41378269099a 0x9c42e9851886fb 0x8241d685270792 0x5bc07a801903de) (w 0x7be028851704de 0x7bc03ec14f00f9 0x1440b6826f01ba 0x7bc0a7807a83df)) (q (w 0x9bc13b805102da 0x53c0b641ef80f2 0x37c137805100f6 0xea4026427780f2) (w 0x9dc0ab815900f6 0x1e406f81d904de 0x6f40c6837d03de 0x130a026c3350386))) (q (q (w 0x12d4104827106c2 0x1fc02a80570032 0x774097815700f6 0x1fe137807903b2) (w 0x9c425a82c904d5 0x9bc10483610986 0x12bc2cb807f00e6 0x1340c6831d037a)) (q (w 0x620abc335038a 0x1cc0ab816f01ea 0x165c03f80e700f2 0xc7419a81bd095e) (w 0x660e2804d031a 0x1ce137807d02d9 0x56421982b108ad 0x88c26182fd0bea)))))) (q (q (q (q (q (w 0x1cc02b84b504e2 0x2fc07184970032 0xcd403c826f00fe 0x6f40e284af063a) (w 0x660c6804d0b2e 0x11ec24b82310c0d 0x13605f80e701c6 0x9a039c0570969)) (q (w 0xf641b94027843a 0xfca03ec2410c3a 0x18c2ac809d0136 0x55e0be81d680ff) (w 0x66c0ce81070551 0x7be17f84f68387 0x32a111c1e705cd 0x79400840cb83ce))) (q (q (w 0x2d605a83528023 0x89a0e4c0e30391 0xb2416f41e58592 0x9de03282ee84d7) (w 0x1da012c0cb0049 0x52401f407785da 0x32e1648598807f 0x1fa0a4c14d0745)) (q (w 0x1c012407f8596 0x13606f804c804b 0xdd2154c24100a5 0xf8a048c18d0122) (w 0x29c15582af022e 0x21604280410152 0x22600c808906a1 0x17e2053c34d08c9)))) (q (q (q (w 0xcfc1f440a98456 0x6ec0eb41178456 0x640d2855c8557 0xb7e0dc8156855f) (w 0x131415784970122 0x178405f81c5065a 0x6342cb834106ce 0x45c14581170456)) (q (w 0x15da08bc1c5031a 0x63408b82690152 0x16602c85ec8153 0x8d208bc5f90aed) (w 0x5b211ac577031a 0x9a60be81d7029a 0x36c173c17d03b9 0xbbe19f85e885db))) (q (q (w 0xc7611a817d0121 0xcd61a080f70b4d 0x13121a8c3410246 0xb7c24b828b0c16) (w 0x77405f8351065a 0x8d40548091063a 0x6341778597038a 0x17d403a82b48153)) (q (w 0xbbc0ac81b904d2 0x2a40c281dd03ae 0x125a145c2350122 0xcb416f84c5055e) (w 0x7141b48367042e 0x63417785970682 0x2a40c281dd017e 0x2a614582350122))))) (q (q (q (q (w 0xc5c0b580f70619 0x85e0ac814d074e 0x99a145c4690b91 0xb5c1bd42df81ee) (w 0x56416f4317847a 0x2a40c685970246 0x24411a81850c12 0xa9404443518bd2)) (q (w 0x126427184d709b2 0x8141a5830c8113 0x6ec000430d874e 0x6140ac85f5061a) (w 0x24405486090122 0xb7c0b7418586a2 0xd440c28284861b 0xc740ee4185837a))) (q (q (w 0x8b40774285846a 0x11c016806a81df 0x3c41088041010a 0xf2c1ad8355022a) (w 0x10a41e7842f07aa 0xb542138537047e 0xb1425b402d8032 0x11e11382a50083)) (q (w 0x8ac23d80e5092e 0x158416a85e505a2 0x640e2839f08be 0x1ae1a682ff017e) (w 0xb54168822b008d 0x640e2845f0ac2 0x3bc2004047869a 0xb4419783330846)))) (q (q (q (w 0x640d282b1055e 0x151c1ad408585fe 0x10a424383cf01ce 0x214168823f01fe) (w 0x2fc00c80470562 0x71425c84a70962 0x1da023c06b05fe 0xf3c17a835503ee)) (q (w 0xcdc2118429086a 0x121c118855102f6 0x125c07280e308f6 0x5cc15584c5008e) (w 0x3cc11a801900d6 0x129c2588285017e 0x12ec0c284c305fe 0x12fc048818701ee))) (q (q (w 0x111c0e280a90c06 0x1372023c1c50c06 0x1892035c0470692 0xf1203bc047031a) (w 0x8c42a0807700d6 0x37c070848908fa 0x8d404882e7017e 0x2a4270818d0b2e)) (q (w 0x1ae0c2804709ca 0x740fc81f70059 0x64022844d04c2 0x2fc26984db098e) (w 0x37c24482ed0932 0x165c070847d0462 0x634048823505ce 0x13840c284e505fe))))))))) (q (q (q (q (q (q (q (q (w 0x63a00ec0a9008e 0x7dc18a802d010e 0x4e417a82f303f2 0x740b7816d01e6) (w 0x2fc26984db098e 0x75c0d082ed0932 0x10bc1e8806b02e6 0xbfc1aa8423086a)) (q (w 0xf3c118818509ca 0x38423e85510852 0x165c06f84890032 0x8d417380a909c2) (w 0x76023818d0122 0xb64136824709c5 0x18c0b780f305e6 0x1ac0b9801d09ae))) (q (q (w 0x10d403b80bf05da 0x38423e85510846 0x165c06f84890032 0x634048823505ce) (w 0x13840c284e505fe 0x137a00ec0a9008e 0xd2426e801d068a 0x7603b83c5008e)) (q (w 0xb60c683e70b2d 0x762023c2b305d5 0x1de0dd806b82fa 0x17a042c0db0419) (w 0xb402fc1d9029a 0x6f4268809102fa 0x222043c18d0b2e 0xb2c163816d0282)))) (q (q (q (w 0x34404383e10166 0x11f40be80850932 0x165c00e8091026a 0x2160de84d1031a) (w 0x5f409b80e100bd 0x6f4268802d010a 0x634048801d0b2e 0x17e1158220805b)) (q (w 0x21609785f908f5 0x45a043c2a50521 0x740e28231010a 0xb2042c22b005a) (w 0x83424b40898c06 0xb3c16a82a5017e 0x2440e2817d0032 0x47419240a98aee))) (q (q (w 0xb940b584bd0232 0x13141c58151065e 0xbfc2618535074e 0xd6c17e82f90976) (w 0x10a431483cf065a 0x15c243855101ae 0x11ec04281270032 0x74016817d025e)) (q (w 0x3be0488577038a 0xbf417f83a70985 0xb0c04b82f681e3 0x12dc24b807b0506) (w 0x168c05f80d1090e 0xbcc16a85510152 0x111422784350ac2 0xf7400580f106b6))))) (q (q (q (q (w 0x3cc07a811905ca 0x5040a8813f029e 0xb740b6816f0976 0x11ec04281270032) (w 0x74016817d025e 0x1ee0488577038a 0x10d412f831705e5 0xd6c25a84450ae6)) (q (w 0x3dc25d82ff01de 0x5b40b5804501e6 0x21409380190282 0x24400e802d02fa) (w 0x25e0e284c30aee 0x97c179836d0731 0x11242b984350a6e 0x3bc1ad84b5088a))) (q (q (w 0x3cc07b84bb05fe 0x7409380910032 0x7142618085005a 0x2fc0ec40f1808a) (w 0x5f4042801905aa 0x12ea07fc5770122 0xf3c1ad82ff05f2 0x5ac0a680ff0852)) (q (w 0x5f4042812701e2 0x15dc18884c30122 0xb4110834f003a 0x12da078c1c50982) (w 0xb3c05482a10532 0xbfc1ad844f0ac2 0x1ec25d813f0496 0x6407882dd02da)))) (q (q (q (w 0x2440be8085024e 0x8840f881c50986 0x742bb812f069e 0x14ec25d407b805a) (w 0x25c0b5838101ee 0x64261807b0282 0xb40be8085024e 0x15dc04881c5003a)) (q (w 0x1d407782868033 0xaec1ca83610402 0x5ac07b811905be 0x88410b81d902da) (w 0xb40be834f0032 0x1ee2bb8091003a 0xbf41ad840701fd 0x85c03d8151074e))) (q (q (w 0x2141a781270032 0x24400e802d02fa 0x6604482210aee 0x5b203dc22305f5) (w 0xae42bb408580b6 0x7401680190112 0xcb42ae4019838a 0x158418082d0803b)) (q (w 0x9fc1cf836508be 0x62c19d84c305fa 0x121c0b980bf098a 0x6425685c100f2) (w 0xe7a016c1310682 0xf0417e82a10646 0x12b40b981550436 0x1e4243827f0032)))))) (q (q (q (q (q (w 0x2fc0c584c30292 0x64256802d03a2 0xb40988228805b 0x1642016c019095a) (w 0x12b40168089835a 0x6b40ab402d8032 0x59c09140918262 0x4c40dc8591012f)) (q (w 0x6ec28940a98682 0x59c2c881a10aba 0x4c41b3832d0032 0x3a411b81230682) (w 0x4c413980a9093a 0x123428380bf0682 0x64027805d0122 0x2240e8819a8123))) (q (q (w 0x24401c803706ea 0x22603c80888123 0x4c40ee817d0169 0x4c41a080968153) (w 0x2d6104801a812f 0xc3c0fa82810be9 0x2d401782030472 0x48408580210676)) (q (w 0x2c121806701d2 0x4c41a0812301ee 0xcd4138801c8017 0x1d428383a90a22) (w 0x1274289800b00ae 0x48c0ac81b90376 0x90c05f80190ade 0x16440d081310682)))) (q (q (q (w 0xb40548091012e 0x2e04b8591035a 0x2c1ba81fb09dd 0xd0409882430122) (w 0x2e01680a9038e 0x8ca00ec08906e9 0x861b4833b057a 0xad2044c35d0441)) (q (w 0x169c04483690042 0x48c09080f90212 0x6b42c8818b02aa 0x2a41a08131000e) (w 0x1e00e8375005a 0x3a2010c21d0051 0xd9c05a8021005e 0x7405482b506d2))) (q (q (w 0x1c08383410262 0x66a00ec02d06ea 0x6b40a4801d0126 0x1c1ba810702fe) (w 0x1e1a081310242 0x1c005813104d1 0x7601b819a8017 0x8603382630789)) (q (w 0x16ac016c3e50335 0x185c0334089835a 0x4c07e8597003a 0x5f420e816b02da) (w 0x165c0a481ad083a 0xff40ad40918016 0x4c2cf809100e2 0x5240b6816b003a))))) (q (q (q (q (w 0x5f42cb81ad03b2 0x5b2005c00b083a 0x1cc243409180ae 0x16dc316827f04e2) (w 0x131426184970982 0x24e0a383aa80e7 0x25e18283ed0355 0x2a624b81c70935)) (q (w 0xa8c0a88571096d 0x113c2b082d30752 0x130c1ac826f0316 0x11ec1eb82310c52) (w 0x2c1e680bf090e 0x1a41c380e301ca 0x110427840b586ea 0x11fc245862904e6))) (q (q (w 0x39407180b5038e 0x44c19981a90152 0xdd403480bf083a 0x6841c3800b079a) (w 0x7ac1f881aa81df 0xb4c13e8279055a 0x1a405f80190aa2 0x3c611884f509da)) (q (w 0xb8421c81fd008d 0xa6c27e82a1056e 0x173c1aa812b0b9a 0x42409c84f9065e) (w 0x2640ce819b0b8a 0x132403480bf0586 0x25a023c23109ea 0x25e00c85cf0256)))) (q (q (q (w 0xd1c01d822f0771 0x107404b84f90212 0xf3c11884f50992 0x38c24580f10852) (w 0x2a403480e508fe 0x72c00583cd01de 0x77a01dc375070e 0x12f41a385c1024e)) (q (w 0xb4c21483cf012e 0x3bc05f81cb083a 0x11ec11884b9094e 0x2a4072803b038e) (w 0x2c1e6837500d2 0x62c2614097870e 0x8f40eb84b5057e 0x49c14d829d0586))) (q (q (w 0xecc25b8099016a 0x25c15082a30762 0x38c01d81c7090e 0xdd403483870152) (w 0x71c279403b8342 0xac401d4097896e 0x13f41c184fe81e3 0x71c2db84c081fb)) (q (w 0x13da07ec3af01fa 0x4b207fc4bb038e 0xdda00fc101003e 0x5fc09080250286) (w 0xd341ba81fb007e 0x18841c34025883a 0xe0401280fc807f 0x121a012c1a1007e))))))) (q (q (q (q (q (q (w 0x158429b804d07d6 0x941da847108da 0xdd4034803f0986 0x6841c3800b079a) (w 0xa32012c4ab01e2 0x3a423d804d0462 0x10740128127025e 0x2c1e6837500d2)) (q (w 0x9601d80a3070e 0x11fc01fc2310809 0x75a07ec127025e 0x28c0d080e900f2) (w 0x940e380fd0076 0x1a405f800b079a 0x3c41ba841d070e 0xd6400f83548077))) (q (q (w 0xf3c01d802b00be 0x132407781cb0852 0xf3401281c709ea 0x13c200fc3870016) (w 0x39c245827303ca 0x8ac118802b88fe 0x71c00f82d105a6 0xdd403480bf004a)) (q (w 0x3c41c3800b079a 0x13e200fc41d069a 0xee4012c4bd038e 0x7c01dc32d065e) (w 0x2c1e6841d06ea 0x3e4172401f870e 0xf40bf8143024a 0xf620e83750332)))) (q (q (q (w 0xf341ba803b0839 0x88201dc3870016 0xf40a183270b62 0x74c1958199033a) (w 0x2c20e834700d2 0xd1c0908375070e 0x107201ec41d075e 0xb8c27f405f8662)) (q (w 0x122c314827f04de 0x38c05a81c708fe 0x7c00583cd017e 0x75409781270076) (w 0xdd403481d3083a 0xac407e40a3870e 0x2c1e680bf038e 0xe1c1ba80690076))) (q (q (w 0x17c05180a9083a 0x28c15880a8816b 0xa242e440e780be 0x4bc05a847b01ce) (w 0xf3420e805f024e 0xec00f83870016 0xaa01ec03d004a 0xb441158231069a)) (q (w 0x1724238856105a6 0x2c1e68069017e 0x424012801f070e 0xae20e8375007a) (w 0x9cc14d82c309e1 0x17e238856105aa 0x9bc13f85e709fd 0xa740248420816b))))) (q (q (q (q (w 0x15cc1e7804709e2 0x18a421184290252 0xedc1c080b505aa 0x122c0cd823100be) (w 0x394071809908fe 0xa8c0548097035e 0x2fc01582a10562 0xe1c00583cd00d2)) (q (w 0x10741ba803b003e 0x134034402b8956 0xe1c00583cd06ea 0x12d201dc02b038e) (w 0xb4c139822b0196 0x1a405f841d05a2 0x11e01581c706ea 0x179413f86210985))) (q (q (w 0x6bc07280a308f6 0x2c1e68069017e 0xac0e38375070e 0x2a41588046809b) (w 0xcc25a4047809a 0xa7414d823d0586 0xac404b80a90132 0x11a42e482a10546)) (q (w 0x11c21184250ae6 0x7c1c3800b079a 0xdd401e8109004a 0xce01581c7083a) (w 0x2a421282b10515 0xcc24380e30076 0x424012802b038e 0x2c1e6801f007a)))) (q (q (q (w 0xdd41c3841d00d2 0x9041bc84c0803f 0x4f42564025847a 0xce00f802b8032) (w 0x67c01280a1096d 0x5b425a80450a9a 0x18b41c080330122 0x69c0698079003e)) (q (w 0x2c2cd8107095e 0x7ea012c019095a 0x9c426183a906ae 0x642568091096a) (w 0x2c2cd84af00f2 0x9409e801f04de 0x9600c84ad003e 0xce2d6854b07b9))) (q (q (w 0x65a01dc34701d5 0x5b201ec1b3027a 0x11e0a386050026 0xf72026c13d02d9) (w 0x6040b5405f81ea 0x93c0ff4097827a 0x119c1cc839b06de 0x8ec29b8453088a)) (q (w 0x168c17f8319087a 0xcbc25c84a70962 0xd9204cc4c1097a 0xfec12183dd006e) (w 0x12b42cd8107070e 0x48c2cd40a38032 0x32e07a8122816b 0x16dc17f821b097d)))))) (q (q (q (q (q (w 0x64256839d073e 0x554261807902e6 0x3dc21a829681c7 0xe7c05a845901e6) (w 0x5cc2cd838705fa 0x78c1d540e58986 0xe1c0a380a301ee 0x64256859b0212)) (q (w 0x6404b84ac8147 0xcb419a84be812f 0x8ec179831905fe 0x3940718459086a) (w 0x6042d184c304ea 0x3cc07b81630976 0x12f40818387016a 0x166c00c84ad0212))) (q (q (w 0x12d41b58079090e 0xd342cd40b58c32 0x68c25b40e582fa 0xfdc2b981cd0c3a) (w 0x9d41ce846108b2 0x11ec13b80d5096a 0x11401b813307ba 0x46404c8171097e)) (q (w 0x130405a85b7024e 0x5cc25d81e30126 0xebc2578079090e 0x42408381030986) (w 0x24e2cd8019095a 0x26622c823d0679 0xbf4111839f06f2 0x12d417c82fb04ea)))) (q (q (q (w 0x11401b83dd04ee 0x42404980f702e2 0x12b40cc819b020e 0x1e424381730032) (w 0x6040aa84c30b36 0x12b40728153027a 0x1302049c17d0032 0x46408f80a3016a)) (q (w 0x5f42cd819902e2 0xefa051c019095a 0x64256821b06be 0x294128808c816b) (w 0x187412f82d10426 0x15842a081cd00da 0x117c1fb83cb0ae6 0x38c0fb846108b2))) (q (q (w 0x12ec2d1830b05e2 0x12c4260822305f6 0x130c13a81730972 0x1e424380d9097e) (w 0x8f40ba82f8811b 0x2342ee837903c6 0x48c13a8127016a 0x9dc2618409096a)) (q (w 0x59c1ee809702aa 0x41c0848037008a 0xac0cc819b0146 0x166c04984c502a6) (w 0x64256817d095e 0xae03c848702e6 0x74420e80070775 0x7c262838700d2))))) (q (q (q (q (w 0xfd400c84ad0056 0x1002015c019095a 0xe6c1d2845902c2 0xf3425582ff0b46) (w 0x94c1c684c10702 0x7c26280070362 0xe1c20e8019095a 0x23417d84ba811b)) (q (w 0x88c08d81190986 0x4240d88253071a 0x12b400f84c507fe 0x1074003802b0032) (w 0x46417d408d870e 0x94c1c682230236 0x13141ff81090362 0xac00c84ad003e))) (q (q (w 0x24e1c3841d000e 0x168c1ad845d06e1 0x57c04980ff05fe 0xe342608231011a) (w 0x12ac08482530702 0x49c0d88007079a 0x13141ff812f08f6 0xac00c84ad003e)) (q (w 0x236261841d070e 0xf3422a856103c1 0x24e1c3841d000e 0xdc431483970865) (w 0x2a419582d70126 0xa8405583470982 0x94c09c8143065a 0x6740cc83bf0782)))) (q (q (q (w 0xf34261808d082e 0x6c403480bf000e 0xffc097847b024e 0x64256801f098a) (w 0x23620e83870056 0x183c19682a1007d 0x4bc23d808d081e 0x2fc26283ff024e)) (q (w 0x1a400f8007079a 0x642568387083a 0x9641d440078056 0x16a4256403f8722) (w 0xce2046c0070032 0x6d404640938656 0x5aa046c019095a 0x105c1d34097827a))) (q (q (w 0x28e00c84ad0056 0x3ec133800b0b35 0x64256809701ea 0x28c1d080070056) (w 0x12a400c8583014b 0x6402684ac8153 0xf2026c0070056 0x94010403d812a)) (q (w 0x12b401e84970562 0xd0404684c50032 0xe8401582df009a 0x28c05283dd0952) (w 0x102a010c0a9000e 0xea2012c00701ea 0x941ee83fd0056 0x12a40108019095a)))))))) (q (q (q (q (q (q (q (w 0x5b401b819e8043 0x12b40108145004b 0x86003802b0032 0x136153844304b9) (w 0x92046c1b50989 0x12b400381450056 0x90402640258032 0x25402f859a809b)) (q (w 0x1c00c84ad035e 0xa3c19683d280bf 0xde40f1823d0772 0x3340e6409586ee) (w 0x2441fb848702f2 0x13412e84b508e6 0x105c25780950982 0xd340908127035a))) (q (q (w 0x68401084c3054e 0x12dc02f84970102 0x5b400983dd0142 0x64256819f004a) (w 0x1c0b584a901ee 0x64256808d0056 0x8409e80068043 0x12b42d48019095a)) (q (w 0xf72010c0070032 0x5ac0b68013006e 0x642568023032a 0x4e01080070056) (w 0x66c08f81ad0b35 0x840098019095a 0x4f4015800702d6 0x8e0038019095a)))) (q (q (q (w 0x66a012c0f5012d 0xac01283dd028a 0x12b42cd8107000e 0x9600980210032) (w 0x1c01580f502d5 0x8401281910b36 0xf12026c019095a 0x187402040238046)) (q (w 0x9bc17984370826 0xac1d383a905fa 0x125c066802300e6 0x1140da81590366) (w 0x5ac0b6848701e6 0x12bc003802b0066 0x6440d084c1020e 0x166c08485a3004a))) (q (q (w 0x8e0108019095a 0x5aa019c05d02d9 0x8c25d804181ee 0x1341ee8033096a) (w 0x1c01580250322 0x12b4010859b020e 0x4421d40238032 0x51c302816d01ee)) (q (w 0x166c08381090046 0x1c0158019095a 0x4c0cd40218042 0x12b40d68019095a) (w 0x1c09e80210032 0x66a009c019095a 0x7a42154021836a 0x9609f816a8047))))) (q (q (q (q (w 0x662015c019099d 0x33c23b40338362 0x704009404d81a2 0x17e09781da80bb) (w 0xcaa039c14706f1 0xa8c169408d8216 0x25e15884a0812b 0x2861bf82570491)) (q (w 0x2f204ac2310129 0x52c2c840a3808a 0xe241e040a5829a 0x2d630184b48153) (w 0x3360aa8153077d 0x1402013c027015d 0x1e00f8007038e 0xe9c12c8205050d))) (q (q (w 0xb40cc401f8752 0xb1416684b6805b 0x346060849e815f 0x22e045820f0525) (w 0x31e06080c708f1 0x11ea06ac1bb04a5 0xaa063c0c7043e 0x37e20e80df00d2)) (q (w 0x5b426a804f001d 0x3961c6825281c7 0x123a00fc01f0781 0x121a073c0c9018a) (w 0x1212075c0c901b2 0x125a060c0c50182 0x3060608487019e 0x187a062c27f0a21)))) (q (q (q (w 0x35c23c40cf8302 0x141a026c04d090a 0x31424640d78592 0xd8c16183ee818b) (w 0xb0c04b852c81df 0x64288409787f2 0x22609e808881e3 0xa7a027c04f0bd9)) (q (w 0x212079c5c304aa 0x37c29e408580c6 0x1fe12d807e81bf 0x72065c3c30195) (w 0x4f4011401d8072 0xe61a582948047 0x1fa07cc1890839 0x1fe031809f04f6))) (q (q (w 0x2ea07ec2ff0b01 0xc4c0cc40ff8546 0x3f42404101827a 0x3f600c850d0a16) (w 0xaa085c2710a0d 0xd2c03d4113835a 0x5f4106407b81ee 0x1ae089806a822b)) (q (w 0x1ae03581310bc1 0xac2c785cb0111 0x44e0dd81568113 0x1442044c58f0111) (w 0x4bc07e410b8216 0xdc0e140fd824e 0x3a006c067001a 0x2ec292411785d2)))))) (q (q (q (q (q (w 0x39c07584ae8237 0x8e0f1802281cf 0x2ea075c6030025 0x344257411d854a) (w 0x2361a3808c81a3 0x34406980c9092d 0x3461c1841e8193 0x17ba082c1510209)) (q (w 0x16002826b049a 0xf1a079c00901e5 0xfd40b6411f8416 0x240334129827a) (w 0x81c00d40038006 0x8f403985248013 0xe7c04c80728037 0x166a033c2fd0446))) (q (q (w 0x187428d4099814e 0xe7c22c85730132 0x1240b9852305fe 0x2662578079091e) (w 0x5c00a8031023d 0x1b418d808b070a 0x10fc20c845900de 0x104420685730796)) (q (w 0x90430e807d082a 0x146a00ac0c30092 0x4cc241801508ca 0xd0409281230206) (w 0x10ac29282d90132 0x14740c081550a4e 0x14841c385150996 0xc840f1851f02e6)))) (q (q (q (w 0x123c00c85030b36 0x149a00ac4af00f2 0xe1c00a82750302 0x5c200ac079091e) (w 0x159430a4017827a 0x140c28b801701ea 0xc61c3859b0032 0x5641fc80730235)) (q (w 0x34010861504e6 0x38c01b848f01ce 0x3d428c800f0022 0xb240b48167008a) (w 0x145c00c85030a36 0x14a006c3870b36 0x64281811d0036 0x9bc13885d88023))) (q (q (w 0x127c06480810022 0x41c1fe803d033e 0x1140b38169001a 0xb2428c80190a06) (w 0x361c3859b0a36 0x6428181070251 0x4200dc3870b36 0x123c024827302aa)) (q (w 0x3c0a2816d00f2 0x127c06480830036 0x145c07a800d0062 0x166c25780190a06) (w 0x146c1648519070e 0x6409e8502801b 0x19c2934011870e 0x6040aa82f905f6))))) (q (q (q (q (w 0xf0c2058109002a 0x166c1c38017008a 0x9cc0b980190a06 0x440b58079091e) (w 0x341c382c90a32 0x180c2cd858f058a 0xe0c2eb400d89a2 0x11c03f816e8023)) (q (w 0x56030809b0596 0x5e08780f30221 0x3200dc05d0a2d 0x1514066403180ba) (w 0x6c11983910752 0x97a00dc2ef0442 0x3b201ec2750092 0x4040eb404782b2))) (q (q (w 0x54c3154049835a 0x1760f8822080a7 0x2d2030c39304a5 0x19e26b84f1038e) (w 0x1b600c806909d1 0x1872037c3450bd1 0x1ce13982d50af6 0x1222024c17d0091)) (q (w 0x178c05d407d821a 0x122426b807d01b2 0x161c00e859e80ff 0x6b409e84d502da) (w 0x42a00ec17d0092 0x10407e80c50122 0x544024c019003a 0x33408980bf0b22)))) (q (q (q (w 0x20e0dd83bf00ee 0xd8c18f82fb01f9 0xf0c02a8065071e 0x1dc0b78113017e) (w 0x6ec2c8815101aa 0x5f40b5801d0106 0x54406a8025022e 0x5f40b581bb0b22)) (q (w 0x15400c850480ab 0x7b40494055803a 0x9a045c3c303ce 0xdc01a815b077a) (w 0x164027816d01d2 0x20a013c00f027e 0xe3401d40358c02 0x1c407440378782))) (q (q (w 0xdc1de815b015a 0x23201bc16d0166 0xce401b814105ca 0x22c01380f7006a) (w 0x15407a85910232 0x1dc0be8113025e 0x3c2013c0830376 0x9e0138035803a)) (q (w 0x53422d8051018d 0x60c0ec81dd025e 0x54c10a4037817e 0x134060812f00be) (w 0x45401bc0bf006e 0x12201dc02b017e 0xf4120850f0282 0x75c2c8848d01ae))))))) (w 0x15cc0be81b90392 0x144c15182d10846 0x9c01a803b0032 0x1ec01d0056))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,138554572808366),(1,963857191877664907),(2,1089990971020722311),(3,16912924830),(4,119307213283462),(5,16174817438),(6,1572928),(8,113643639274792352479641625),(9,1294366),(10,64986662715332832934453383),(11,73148646162831089302093995),(12,59),(13,1139547611097399488),(14,12953542839),(15,76473745668169972097417368),(16,139100771729562),(17,8966171588592034832538),(18,101167352037523),(19,9335169516613121007791),(21,1523886),(22,1053945679448522926),(24,1573022),(25,1139516821147631786),(26,136352395354232),(27,869295345141776417),(28,127005875372207),(29,106115355828257),(30,614085664221259589427921616927),(31,1139547609755197624),(32,1040432681274720431),(33,3936217655110472940055403155513522409217073162),(35,16309174461),(41,16712007869),(45,14429921439),(46,16107872400),(48,1139547611030438076),(51,14362787926),(52,12550848672),(53,132504104657056),(54,12215124022),(55,1925279),(57,34759975013199154105229334),(60,1515673),(61,1089999768187756719),(62,117659422359641),(63,4340903653040009563000559871991830),(66,118209782366367),(67,3357703778866424946714),(68,14899749047),(74,12987070839973459787793),(75,1135029712113606742),(80,8966135553199758000274),(81,122056462254103),(82,132504104624303),(84,1139547611231649980),(87,14966013982),(91,9335151499467107565724),(101,1004403334030155911),(103,139104932790455),(104,37783396492987540009615392),(107,122608029450298),(111,12215238809),(114,1139544312495554748),(117,1433630),(119,1117015313335664729),(121,8929224051203585302667),(124,67102319806658481346691226),(126,4868347815632005959108420971462688),(127,37783175023970065347510294),(130,16980345011),(133,1117010367815032890),(137,139101174423728),(138,106115154313373),(142,34759975017706602023329814),(157,981904030141407383),(171,106115490046128),(228,12953297049),(231,8523265060698026549423),(240,1585329197415637009),(241,15705358563),(247,8486321995566612815926),(268,130307833077937),(272,208),(273,16242262243),(290,136905506832567),(297,1139544862251368636),(307,1121530463741853880),(340,34759975017706602023329818),(346,8892271984371414827160),(352,14899658806),(365,10738720918),(366,1040432681274695830),(372,129204361674891),(375,1974431),(380,127558852468911),(385,1139547611231699154),(390,75264635363083714307678358),(392,136355549880529),(404,36574249208860685067616282),(417,1139516821147566234),(486,131953610440816),(493,999899733261762713),(499,1892511),(509,1094477526070509718),(511,1139516821147680944),(513,986391685037899935),(523,16443203754),(534,118209782210714),(536,14899593322),(549,136351119515735),(550,824254399991963786),(553,3449203),(667,3449209),(671,8966176068551893532811),(677,828762948495417479),(678,3394597274164025098262),(691,3383643),(692,136905506881719),(700,1117010367546597430),(704,4169432583401338306577),(712,1085473625686343855),(714,12765709898993713274909),(715,12483674270),(718,130857387450534),(719,95667310641286),(741,1925342),(744,1892574),(762,1121530462130938039),(769,1433759),(777,103366643867802),(783,139104932790456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1238583,get4 s1238583 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1238583 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1040eb859101f9 0x5f400e8141008e 0x143c12080d68093 0x12742ca823d0092) (w 0xb442118567007a 0xec00c85130546 0x740158027006a 0x9c16684ac804f)) (q (w 0x35a013c01d0032 0xd400c802704e2 0xb142844027803a 0x1d405982b48057) (w 0x17d4035813106ce 0x1ea01dc3c304ce 0x3dc02082e90282 0xb0c085403d82fa))) (q (q (w 0x12600c80fd0a12 0xc340ab8035004e 0xb740528151029a 0x1360be801d02da) (w 0xd401381310091 0x165424e4049803a 0x108c24685670392 0x904118809500e6)) (q (w 0x142424084ad0a0e 0x64286850f0a26 0x91409d8568809f 0x2cc022801d009e) (w 0x2fc026812f0262 0x2fc02482c50592 0x98c03a801e809f 0x12402780cf0726)))) (q (q (q (w 0x2fc026817d03a6 0xac0e280ae803f 0xba015c01d004e 0xa4133803b06ba) (w 0xa1c074800303e6 0x17d418480750012 0x2cc015805304ce 0x6e406580bf009a)) (q (w 0x5f400f81d702b2 0x14bc07780d08007 0x17d401a80270a66 0x98c02b8097008e) (w 0xc12d82c304ca 0x75c0d081b902b2 0x1340be801f0226 0xf40074003817e))) (q (q (w 0x1674012854b0013 0x5f400180f70786 0x7e1888220801f 0x17d4183805d050d) (w 0x54409882f9003e 0xe4097800f0082 0x22007c17d0006 0x1674012800f00ca)) (q (w 0x2fc026800301ee 0x122001c17d0786 0xdc0ac81cf04ce 0x45403581dd03b2) (w 0xb2001c17d0006 0x2004c1d30286 0x60df800d05de 0x135c272805b0c3d))))) (q (q (q (q (w 0x1224137827304fe 0x864112400f81be 0xb419f8151077e 0x1a407082cd026e) (w 0x133c0d8805b03ae 0x24267401f8032 0x83c02140098032 0xa9404382d10416)) (q (w 0x3e4040809f09b2 0x131c0bb800907fe 0x37c24484db09a6 0x1264070847d017e) (w 0x6c426f806901b6 0x340078019099e 0xc0a004c15d037e 0xd242a681e3047a))) (q (q (w 0x139405483c50542 0x1a405f82cd0012 0x3c00c84cf0362 0x1bc00f80670096) (w 0x37c24481bf001a 0x5c201400982ba 0x24271811d09b2 0x3c00f80670096)) (q (w 0x126403780010362 0xb3424480bf01b6 0x3ac26780df00d2 0x640ae81bf001a) (w 0xb3404440018026 0x23c15484988013 0x3e00c84cf0102 0xb340cd81650179)))) (q (q (q (w 0x27c00784d8802f 0x1f426b80d9002e 0x133c03c805b0912 0x11f200bc00d0032) (w 0x37421184e103c2 0x112c03e85670036 0x904007828f04de 0x34c152801509ae)) (q (w 0x11342cf849905b6 0x27404d808f09b2 0x642678081013e 0x184c00ac009001a) (w 0x138c00c84cf002e 0x28c03f40178012 0xb341ed401b859a 0x7c216801a803f))) (q (q (w 0x133c004800d09c6 0x113405e401b8032 0x133c166842d01e6 0x6e00d84d90032) (w 0x1e426b807d001d 0x64c00a84d9010a 0x1264069801b013e 0x240068017036e)) (q (w 0x262718019099e 0x6426781470041 0x172c0f1400d8012 0x167c1fd800f81f6) (w 0x27404d80a1089a 0x51c042800d013e 0xb3400c84cf0012 0x21400780a08013)))))) (q (q (q (q (w 0x36166814707f6 0x1224008818109c9 0x13340b6817300f2 0xb64218400f89ce) (w 0x114c007813906e6 0x904147841b0a6e 0x139c153800509ae 0x3426e84e3059a)) (q (w 0x11342cf808f0932 0x27c04d84d9013a 0x6426784cd0102 0x1600983e70026) (w 0x3cc26c807d01fd 0x139c00c84cf06d6 0x113403184d7008a 0xb3426680b9017e))) (q (q (w 0x14fc2e88022801b 0x133c226800d09c6 0x2f426682cd0032 0x2400283db059a) (w 0x400984cd059a 0xf12000c0130c06 0xb02001c34d0006 0x7bc2c04005838e)) (q (w 0x88c27f857905f6 0x4bc072806108fe 0x75a004c123024e 0x94c004811902aa) (w 0x6c400583cd0212 0xc4003806d017e 0xb2400c84e9069a 0xca401f84fe8013)))) (q (q (w 0x13f415080ab016e 0x41404081d5082e 0xcc1a181210286 0xb2427984f10012) (w 0xd3405f8005058a 0x13a4003806d0362 0xc40e38019099a 0x74002c0010162)) (q (w 0x1e00080b10062 0x1400380030b2d 0x80b10062 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  intro h23 h31 h48 h59 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u61 := (R u63 (R u31 Z3240 31) 63)
  have u55 := (R u63 (R u31 Z3245 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1238583 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1836 98),Z3641,(R (R u1 Z18 1) u2 2)⟩,⟨Z618,Z2252,Z3902,Z618⟩,⟨(R u18 Z983 18),Z2664,Z4049,(R u18 Z983 18)⟩,⟨(R u90 Z1424 90),Z2965,(R u90 Z1424 90),(R u90 Z1424 90)⟩⟩,⟨⟨(R u65 Z226 65),(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),Z3756,(R u65 Z226 65)⟩,⟨Z664,Z2329,Z3950,Z664⟩,⟨(R (R Z1179 u71 71) u95 95),Z2739,Z4074,(R (R Z1179 u71 71) u95 95)⟩,⟨Z1500,Z3111,Z1500,Z1500⟩⟩,⟨⟨Z460,Z2076,Z3808,Z460⟩,⟨(R u48 Z781 48),(R Z2377 u112 112),Z3978,(R u48 Z781 48)⟩,⟨(R u90 Z1265 90),(R u127 Z2841 127),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z3226 u125 125) u128 128),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩⟩,⟨⟨Z556,(R (R Z2195 u47 47) u59 59),Z3864,Z556⟩,⟨Z811,Z2525,(R Z4030 u23 23),Z811⟩,⟨(R u31 Z1352 31),Z2901,(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3495,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1841 98),Z3675,(R u65 Z28 65)⟩,⟨Z628,(R Z2275 u112 112),(R Z3922 u23 23),Z628⟩,⟨Z1064,Z2690,Z4055,Z1064⟩,⟨(R u90 Z1432 90),Z2992,(R u90 Z1432 90),(R u90 Z1432 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z3761,(R (R Z298 u66 66) u86 86)⟩,⟨Z693,(R u48 Z2341 48),(R Z3963 u23 23),Z693⟩,⟨Z1198,(R (R Z2751 u101 101) u125 125),Z4082,Z1198⟩,⟨Z1520,(R (R Z3120 u123 123) u128 128),Z1520,Z1520⟩⟩,⟨⟨Z519,Z2112,Z3828,Z519⟩,⟨(R u48 Z787 48),(R u127 (R u103 Z2425 103) 127),Z3983,(R u48 Z787 48)⟩,⟨Z1280,(R u127 (R u103 Z2849 103) 127),Z1280,Z1280⟩,⟨(R u31 (R Z1574 u23 23) 31),Z3325,(R u31 (R Z1574 u23 23) 31),(R u31 (R Z1574 u23 23) 31)⟩⟩,⟨⟨Z562,(R Z2219 u123 123),Z3874,Z562⟩,⟨(R Z825 u112 112),(R u34 (R u18 Z2551 18) 34),Z4034,(R Z825 u112 112)⟩,⟨Z1381,(R Z2910 u128 128),Z1381,Z1381⟩,⟨(R u34 Z1719 34),Z3553,(R u34 Z1719 34),(R u34 Z1719 34)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1875 u39 39),Z3721,(R u1 Z103 1)⟩,⟨Z648,(R (R Z2300 u47 47) u61 61),Z3929,Z648⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z2699 u84 84) u114 114),Z4063,(R (R Z1072 u81 81) u86 86)⟩,⟨Z1478,Z3003,Z1478,Z1478⟩⟩,⟨⟨(R u1 Z414 1),(R u48 Z2031 48),Z3765,(R u1 Z414 1)⟩,⟨Z724,(R u48 Z2345 48),Z3967,Z724⟩,⟨Z1217,Z2767,Z4131,Z1217⟩,⟨Z1530,Z3196,Z1530,Z1530⟩⟩,⟨⟨Z544,(R u34 Z2126 34),Z3833,Z544⟩,⟨(R u48 Z792 48),(R (R u48 (R Z2458 u47 47) 48) u64 64),(R Z4019 u23 23),(R u48 Z792 48)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2872,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨Z1644,Z3339,Z1644,Z1644⟩⟩,⟨⟨Z592,(R u48 Z2229 48),Z3878,Z592⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R (R Z2615 u55 55) u59 59),Z4039,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),Z3603,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R u98 Z1943 98),Z3735,(R (R Z190 u66 66) u84 84)⟩,⟨Z654,(R (R Z2323 u101 101) u125 125),(R Z3943 u23 23),Z654⟩,⟨Z1156,(R (R Z2722 u55 55) u61 61),Z4068,Z1156⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),Z2053,Z3800,(R u65 Z446 65)⟩,⟨(R (R Z774 u71 71) u95 95),Z2363,Z3973,(R (R Z774 u71 71) u95 95)⟩,⟨Z1235,(R (R Z2802 u86 86) u114 114),Z1235,Z1235⟩,⟨(R u90 Z1538 90),(R (R Z3200 u61 61) u64 64),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩,⟨⟨Z550,(R u98 Z2154 98),Z3858,Z550⟩,⟨(R u48 Z796 48),Z2499,(R Z4024 u23 23),(R u48 Z796 48)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2883 u55 55) u64 64),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R Z1655 u95 95) u128 128),Z3488,(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩⟩,⟨⟨Z610,(R u48 Z2236 48),Z3896,Z610⟩,⟨Z962,(R (R Z2645 u99 99) u123 123),Z4045,Z962⟩,⟨Z1413,(R (R Z2961 u123 123) u125 125),Z1413,Z1413⟩,⟨Z1766,Z3620,Z1766,Z1766⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),Z3642,(R u65 Z24 65)⟩,⟨Z622,Z2253,Z3903,Z622⟩,⟨Z1023,Z2665,Z4050,Z1023⟩,⟨Z1426,Z2966,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z237 65),(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),Z3758,(R u65 Z237 65)⟩,⟨Z671,(R u48 Z2332 48),Z3951,Z671⟩,⟨(R (R Z1180 u71 71) u95 95),(R (R Z2747 u101 101) u125 125),Z4075,(R (R Z1180 u71 71) u95 95)⟩,⟨Z1504,Z3117,Z1504,Z1504⟩⟩,⟨⟨Z472,Z2093,Z3823,Z472⟩,⟨Z782,(R u127 Z2420 127),Z3979,Z782⟩,⟨(R u90 Z1268 90),(R u127 Z2843 127),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R u127 Z3260 127),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩⟩,⟨⟨Z557,Z2203,Z3866,Z557⟩,⟨Z815,(R (R Z2537 u81 81) u114 114),(R Z4031 u23 23),Z815⟩,⟨Z1369,Z2904,Z1369,Z1369⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3496,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1860,Z3716,(R u65 Z30 65)⟩,⟨Z633,Z2276,Z3923,Z633⟩,⟨Z1065,(R (R Z2695 u84 84) u114 114),Z4059,Z1065⟩,⟨(R u90 Z1433 90),(R u90 Z2995 90),(R u90 Z1433 90),(R u90 Z1433 90)⟩⟩,⟨⟨Z353,Z2011,Z3762,Z353⟩,⟨Z701,(R u48 Z2342 48),Z3964,Z701⟩,⟨Z1201,(R (R Z2752 u101 101) u125 125),Z4122,Z1201⟩,⟨(R Z1521 u26 26),(R Z3121 u123 123),(R Z1521 u26 26),(R Z1521 u26 26)⟩⟩,⟨⟨Z522,Z2114,Z3829,Z522⟩,⟨Z788,(R u127 Z2427 127),Z3987,Z788⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z2850 127),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z1606,Z3327,Z1606,Z1606⟩⟩,⟨⟨Z587,(R (R Z2221 u99 99) u123 123),Z3875,Z587⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R u18 Z2557 18) 34),Z4035,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2912,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3596,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1916 34),Z3722,(R u65 Z128 65)⟩,⟨Z650,(R (R Z2302 u47 47) u61 61),Z3930,Z650⟩,⟨(R u18 Z1087 18),Z2700,Z4064,(R u18 Z1087 18)⟩,⟨Z1479,(R u90 Z3004 90),Z1479,Z1479⟩⟩,⟨⟨(R u1 Z417 1),(R u103 Z2040 103),Z3774,(R u1 Z417 1)⟩,⟨Z757,Z2354,Z3968,Z757⟩,⟨Z1218,Z2768,Z4132,Z1218⟩,⟨(R u90 Z1532 90),Z3197,(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩,⟨⟨Z545,(R u98 Z2145 98),Z3837,Z545⟩,⟨(R u48 Z793 48),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z4020 u23 23),(R u48 Z793 48)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2878,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨Z1646,Z3341,Z1646,Z1646⟩⟩,⟨⟨Z596,(R u48 Z2230 48),Z3879,Z596⟩,⟨Z917,(R (R Z2616 u55 55) u59 59),Z4040,Z917⟩,⟨Z1394,(R (R Z2938 u59 59) u61 61),Z1394,Z1394⟩,⟨(R u98 Z1739 98),Z3606,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u98 Z1948 98),Z3737,(R (R Z191 u66 66) u84 84)⟩,⟨Z656,(R (R Z2326 u101 101) u125 125),Z3944,Z656⟩,⟨Z1159,(R (R Z2726 u55 55) u61 61),Z4069,Z1159⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3093 u59 59) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z447 65),(R Z2063 u112 112),Z3801,(R u65 Z447 65)⟩,⟨(R (R Z775 u71 71) u95 95),Z2364,Z3975,(R (R Z775 u71 71) u95 95)⟩,⟨(R Z1256 u26 26),(R (R Z2804 u86 86) u114 114),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u90 Z1539 90),(R (R Z3201 u61 61) u64 64),(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩,⟨⟨Z551,Z2170,Z3860,Z551⟩,⟨Z806,Z2511,(R Z4026 u23 23),Z806⟩,⟨(R u90 Z1337 90),(R (R Z2884 u55 55) u64 64),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R (R Z1656 u95 95) u128 128),Z3489,(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨Z614,(R u48 Z2240 48),Z3897,Z614⟩,⟨Z963,(R (R Z2646 u99 99) u123 123),Z4046,Z963⟩,⟨Z1414,(R Z2962 u123 123),Z1414,Z1414⟩,⟨(R Z1769 u39 39),Z3632,(R Z1769 u39 39),(R Z1769 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),Z3651,(R u65 Z25 65)⟩,⟨Z624,Z2258,Z3918,Z624⟩,⟨(R Z1044 u23 23),Z2671,Z4052,(R Z1044 u23 23)⟩,⟨Z1427,Z2968,Z1427,Z1427⟩⟩,⟨⟨Z262,(R u103 (R (R Z2008 u71 71) u101 101) 103),Z3759,Z262⟩,⟨Z690,(R u48 Z2333 48),Z3960,Z690⟩,⟨(R (R Z1181 u71 71) u95 95),(R Z2749 u101 101),Z4076,(R (R Z1181 u71 71) u95 95)⟩,⟨Z1510,(R (R Z3118 u123 123) u128 128),Z1510,Z1510⟩⟩,⟨⟨Z512,Z2096,Z3826,Z512⟩,⟨(R u48 Z784 48),(R u127 (R u103 Z2422 103) 127),Z3980,(R u48 Z784 48)⟩,⟨Z1273,(R u127 (R u103 Z2846 103) 127),Z1273,Z1273⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩⟩,⟨⟨Z558,Z2209,Z3868,Z558⟩,⟨Z817,(R (R Z2538 u81 81) u114 114),(R Z4032 u23 23),Z817⟩,⟨Z1370,(R Z2907 u128 128),Z1370,Z1370⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3517,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1862,Z3718,(R u65 Z32 65)⟩,⟨Z634,(R (R Z2297 u47 47) u61 61),Z3924,Z634⟩,⟨Z1069,(R (R Z2696 u84 84) u114 114),Z4061,Z1069⟩,⟨Z1447,(R u90 Z2998 90),Z1447,Z1447⟩⟩,⟨⟨Z365,(R u48 Z2025 48),Z3763,Z365⟩,⟨Z710,(R u48 Z2343 48),Z3965,Z710⟩,⟨(R Z1203 u23 23),Z2753,Z4123,(R Z1203 u23 23)⟩,⟨(R u90 Z1527 90),(R (R Z3122 u123 123) u128 128),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩,⟨⟨Z531,Z2115,Z3830,Z531⟩,⟨Z789,(R u127 (R u103 Z2428 103) 127),(R Z4017 u23 23),Z789⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u127 (R u103 Z2852 103) 127),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨(R Z1632 u64 64),Z3328,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨Z588,(R (R Z2222 u99 99) u123 123),Z3876,Z588⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2560 18) 34),Z4036,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2920,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1731 98),Z3601,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩⟩,⟨⟨⟨Z146,Z1929,Z3724,Z146⟩,⟨Z652,Z2306,Z3938,Z652⟩,⟨(R u18 Z1089 18),Z2707,Z4065,(R u18 Z1089 18)⟩,⟨Z1490,(R u90 Z3007 90),Z1490,Z1490⟩⟩,⟨⟨(R u65 Z434 65),(R u103 Z2043 103),Z3784,(R u65 Z434 65)⟩,⟨Z763,Z2361,Z3970,Z763⟩,⟨Z1228,Z2781,Z1228,Z1228⟩,⟨(R u90 Z1533 90),(R (R Z3198 u61 61) u64 64),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩,⟨⟨Z546,(R u98 Z2148 98),Z3840,Z546⟩,⟨Z794,(R (R u48 (R Z2460 u47 47) 48) u64 64),(R Z4021 u23 23),Z794⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2880 u55 55) u64 64),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨Z1649,Z3439,Z1649,Z1649⟩⟩,⟨⟨Z598,Z2233,Z3881,Z598⟩,⟨Z960,(R (R Z2619 u55 55) u59 59),Z4042,Z960⟩,⟨Z1403,(R (R Z2959 u123 123) u125 125),Z1403,Z1403⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3613,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩⟩,⟨⟨⟨Z194,(R u98 Z1950 98),Z3739,Z194⟩,⟨Z658,(R (R Z2327 u101 101) u125 125),Z3945,Z658⟩,⟨Z1162,Z2730,Z4071,Z1162⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z449 65),Z2064,Z3805,(R u65 Z449 65)⟩,⟨(R (R Z776 u71 71) u95 95),Z2374,Z3976,(R (R Z776 u71 71) u95 95)⟩,⟨(R u90 Z1262 90),(R (R Z2805 u86 86) u114 114),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z3220,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩⟩,⟨⟨Z554,(R (R Z2191 u47 47) u59 59),Z3861,Z554⟩,⟨Z808,Z2512,(R Z4028 u23 23),Z808⟩,⟨Z1341,Z2897,Z1341,Z1341⟩,⟨(R (R Z1657 u95 95) u128 128),Z3491,(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩⟩,⟨⟨Z615,(R u48 Z2241 48),(R Z3900 u23 23),Z615⟩,⟨(R (R Z966 u81 81) u84 84),Z2647,Z4047,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 Z1421 90),(R Z2963 u125 125),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z1799,Z3635,Z1799,Z1799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u98 Z1840 98),Z3670,(R u65 Z27 65)⟩,⟨Z626,(R Z2271 u112 112),Z3919,Z626⟩,⟨Z1063,Z2681,Z4054,Z1063⟩,⟨Z1430,Z2977,Z1430,Z1430⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u103 (R (R Z2009 u71 71) u99 99) 103),Z3760,(R (R Z296 u66 66) u86 86)⟩,⟨Z692,Z2339,Z3961,Z692⟩,⟨Z1182,(R (R Z2750 u101 101) u125 125),Z4077,Z1182⟩,⟨Z1516,(R (R Z3119 u123 123) u128 128),Z1516,Z1516⟩⟩,⟨⟨Z516,Z2102,Z3827,Z516⟩,⟨(R u48 Z786 48),(R u127 Z2424 127),(R Z3981 u23 23),(R u48 Z786 48)⟩,⟨Z1274,(R u127 Z2847 127),Z1274,Z1274⟩,⟨(R u63 (R u31 Z1572 31) 63),Z3317,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩⟩,⟨⟨Z560,(R (R Z2217 u99 99) u123 123),Z3873,Z560⟩,⟨Z820,(R (R Z2539 u81 81) u114 114),(R Z4033 u23 23),Z820⟩,⟨Z1375,(R Z2909 u128 128),Z1375,Z1375⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3546,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1872,Z3719,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z647,(R (R Z2299 u47 47) u61 61),Z3925,Z647⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z2697 u84 84) u114 114),Z4062,(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1472 u61 61),(R u90 Z3001 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩⟩,⟨⟨(R Z402 u71 71),(R u48 Z2028 48),Z3764,(R Z402 u71 71)⟩,⟨Z722,(R u48 Z2344 48),Z3966,Z722⟩,⟨Z1216,Z2755,Z4130,Z1216⟩,⟨Z1529,Z3177,Z1529,Z1529⟩⟩,⟨⟨Z541,(R u34 Z2119 34),Z3831,Z541⟩,⟨(R u48 Z790 48),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R Z4018 u23 23),(R u48 Z790 48)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2859,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z1643,Z3335,Z1643,Z1643⟩⟩,⟨⟨Z590,Z2223,Z3877,Z590⟩,⟨(R u18 (R u1 Z840 1) 18),Z2594,Z4037,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),Z3602,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1942 98),Z3733,Z159⟩,⟨Z653,Z2315,Z3940,Z653⟩,⟨(R u18 Z1094 18),(R (R Z2721 u55 55) u61 61),Z4066,(R u18 Z1094 18)⟩,⟨(R Z1494 u95 95),Z3085,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩,⟨⟨(R u65 Z443 65),(R u103 Z2047 103),Z3791,(R u65 Z443 65)⟩,⟨(R Z773 u95 95),Z2362,Z3971,(R Z773 u95 95)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2782,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z1536,(R (R Z3199 u61 61) u64 64),Z1536,Z1536⟩⟩,⟨⟨Z548,(R u98 Z2151 98),Z3854,Z548⟩,⟨(R u48 Z795 48),Z2488,(R Z4023 u23 23),(R u48 Z795 48)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2881 u55 55) u64 64),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R Z1654 u95 95) u128 128),Z3458,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩⟩,⟨⟨Z601,(R u48 Z2235 48),Z3895,Z601⟩,⟨Z961,(R (R Z2641 u99 99) u123 123),Z4044,Z961⟩,⟨Z1404,(R (R Z2960 u123 123) u125 125),Z1404,Z1404⟩,⟨Z1754,Z3619,Z1754,Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u103 (R (R Z2005 u99 99) u101 101) 103),Z3745,(R u1 Z212 1)⟩,⟨Z660,(R (R Z2328 u101 101) u125 125),Z3946,Z660⟩,⟨Z1168,Z2733,Z4073,Z1168⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z450 65),Z2074,Z3806,(R u65 Z450 65)⟩,⟨Z777,Z2375,Z3977,Z777⟩,⟨(R u90 Z1264 90),(R u127 (R u103 Z2840 103) 127),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z3225 u125 125) u128 128),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩⟩,⟨⟨Z555,(R (R Z2193 u47 47) u59 59),Z3863,Z555⟩,⟨Z809,Z2513,(R Z4029 u23 23),Z809⟩,⟨(R u31 Z1342 31),Z2898,(R u31 Z1342 31),(R u31 Z1342 31)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3493,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z617,(R u48 Z2242 48),Z3901,Z617⟩,⟨(R u18 Z981 18),Z2652,Z4048,(R u18 Z981 18)⟩,⟨(R u90 Z1423 90),(R (R Z2964 u123 123) u125 125),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u34 Z1810 34),Z3639,(R u34 Z1810 34),(R u34 Z1810 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
