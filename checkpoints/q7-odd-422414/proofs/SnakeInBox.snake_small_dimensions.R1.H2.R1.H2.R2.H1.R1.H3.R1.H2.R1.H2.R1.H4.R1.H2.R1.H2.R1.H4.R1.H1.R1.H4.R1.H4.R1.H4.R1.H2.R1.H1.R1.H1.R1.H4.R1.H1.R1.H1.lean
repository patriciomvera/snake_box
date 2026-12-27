import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 11677810734) (lf 286739) (lf 286739)) (lf 106113677910173) (lf 56630687948871) (lf 68727597867123)) (node (node (lf 17043571204103) (lf 126457662455886) (lf 17043571204103) (lf 17043571204103)) (lf 7046766631) (lf 1728595) (lf 3260709)) (node (lf 1237015) (lf 97318524493969) (lf 123709622395033) (lf 3539303)) (node (lf 102814874558603) (lf 106115288719529) (lf 1612345848116297766) (lf 95667980976156))) (node (node (node (lf 2617434119) (lf 133053121708086) (lf 2617434119) (lf 2617434119)) (lf 123708011454617) (lf 7047028807) (lf 136905641107641)) (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 58827831894059) (lf 14564368595) (lf 3359031)) (node (lf 100615582834823) (lf 92487031319405306755432466) (lf 122059885199514) (lf 3539321)) (node (lf 121506840682651) (lf 1531963) (lf 66528037642343) (lf 10940039198))) (node (node (node (lf 92919001391241) (lf 13087801408) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 927853687049044106) (lf 14020088509751603462204)) (node (node (lf 97316511015053) (lf 15435907174) (lf 97316511015053) (lf 97316511015053)) (lf 1062946280693907596) (lf 119311441649815) (lf 3547567)) (node (lf 84628054252200188107210772) (lf 3825639445) (lf 1843423) (lf 9664225296)) (node (lf 88521357582479) (lf 35738221912093) (lf 7315742763) (lf 12214255651))) (node (node (node (lf 10403045515) (lf 1597541) (lf 10403045515) (lf 10403045515)) (lf 96218610196615) (lf 1071978770998051014) (lf 3383707)) (node (lf 10403094675) (lf 1071953480082833550) (lf 66526963769429) (lf 3424599)) (node (lf 7969714099905612644488) (lf 101167352135830) (lf 123709958062240) (lf 102264782405656)) (node (lf 53328528793625) (lf 680003) (lf 7584161841) (lf 868387)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 113812943986823) (lf 136905641320661)) (node (node (lf 25840603750411) (lf 136353267253326) (lf 25840603750411) (lf 25840603750411)) (lf 11879653543) (lf 16309199059) (lf 3211559)) (node (lf 47832447000599) (lf 132503030849681) (lf 9150562459341049888920) (lf 3309933)) (node (lf 10671579283) (lf 136901614297257) (lf 128108608643271) (lf 10469531676))) (node (node (node (lf 13355786375) (lf 12482797626) (lf 13355786375) (lf 13355786375)) (lf 8265006124671624773776) (lf 7047159881) (lf 136904768684216)) (node (node (lf 96217938911367) (lf 136354475212896) (lf 96217938911367) (lf 96217938911367)) (lf 102815948431499) (lf 14832836821) (lf 3522871)) (node (lf 118209782145171) (lf 133603213615283) (lf 68725987057741) (lf 3391869)) (node (lf 720662262378037388) (lf 3959840795) (lf 136905372803303) (lf 13087522846))) (node (node (node (lf 900812294652502150) (lf 15369502784) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 630797) (lf 3187075)) (node (node (lf 720655664502898824) (lf 16107044970) (lf 720655664502898824) (lf 720655664502898824)) (lf 1360113478899417126) (lf 999917878962176150) (lf 3293509)) (node (lf 101715631349911) (lf 12416622741) (lf 1827031) (lf 123154966773776)) (node (lf 8191075032088930599054) (lf 1581121) (lf 68727060930605) (lf 12885426211))) (node (node (node (lf 13624369291) (lf 1597546) (lf 13624369291) (lf 13624369291)) (lf 100617059360903) (lf 1071978770998018190) (lf 3162395)) (node (lf 14161207443) (lf 35737416622121) (lf 136903762043093) (lf 3244381)) (node (lf 7969822190145161560200) (lf 35737953558581) (lf 1035953273856082082) (lf 117657945423896)) (node (lf 18143888220177) (lf 1728707) (lf 132507124990128) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 113261912113206) (lf 1597579) (lf 1597579)) (lf 88521223381137) (lf 127007486173319) (lf 1117027413064843444)) (node (node (lf 43433863667727) (lf 15369683030) (lf 43433863667727) (lf 43433863667727)) (lf 11879653513) (lf 16309182611) (lf 3457327)) (node (lf 47830836371463) (lf 106114751733905) (lf 14832787611) (lf 3539313)) (node (lf 12550627475) (lf 136901614280857) (lf 131407143526567) (lf 123155772080156))) (node (node (node (lf 11208417415) (lf 123157785346106) (lf 11208417415) (lf 11208417415)) (lf 417827) (lf 13490512009) (lf 942187)) (node (node (lf 6420178585566483398790) (lf 16107044965) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 4094009387) (lf 14832803989) (lf 3277117)) (node (lf 118209782145159) (lf 133603213598867) (lf 15101305045) (lf 85771570872336)) (node (lf 990878240020267148) (lf 12550815914) (lf 136904835915945) (lf 15369224222))) (node (node (node (lf 1812062219) (lf 133053792796736) (lf 1812062219) (lf 1812062219)) (lf 1026919682631073954) (lf 15906611405) (lf 3285391)) (node (node (lf 792721505079361672) (lf 133057014022256) (lf 792721505079361672) (lf 792721505079361672)) (lf 97318524510375) (lf 1777753) (lf 3359055)) (node (lf 119309428007063) (lf 1396146674501828630) (lf 14967038111) (lf 131951059927056)) (node (lf 999886538786652302) (lf 1441187618644951072) (lf 16175194343) (lf 13825064995))) (node (node (node (lf 112710479093899) (lf 16643981379) (lf 112710479093899) (lf 112710479093899)) (lf 6715398561535624495238) (lf 7584096335) (lf 3359007)) (node (lf 29139004497941) (lf 35737416605713) (lf 123709622509721) (lf 3440993)) (node (lf 32437673631771) (lf 66524279136281) (lf 958565) (lf 10201415704)) (node (lf 53328528777233) (lf 1679555) (lf 7852679219) (lf 1015843)))) (node (node (node (node (lf 1105927) (lf 15369420854) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 8486430125394151096454) (lf 1693419988130136120)) (node (node (lf 87420906365063) (lf 133055269191766) (lf 87420906365063) (lf 87420906365063)) (lf 15637749897) (lf 5973385237) (lf 3227955)) (node (lf 118207768879251) (lf 7084346957107568115856) (lf 122060556353738) (lf 3252619)) (node (lf 51129237069845) (lf 136901614182553) (lf 1044962122311188646) (lf 131951865233436))) (node (node (node (lf 84122371432583) (lf 131953878499386) (lf 84122371432583) (lf 84122371432583)) (lf 1466531) (lf 1663051) (lf 8389566525)) (node (node (lf 7600842271574514024582) (lf 16643981413) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11611234445) (lf 1540279456911474710) (lf 3440961)) (node (lf 7896026202252887867526) (lf 1482805) (lf 14832738461) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 35738222026805) (lf 9150666052579048063176) (lf 133051511095326))) (node (node (node (lf 9597722763) (lf 13826023502) (lf 9597722763) (lf 9597722763)) (lf 56628540203047) (lf 5302181903) (lf 3449251)) (node (node (lf 5570224147) (lf 16241361010) (lf 5570224147) (lf 5570224147)) (lf 131403384971407) (lf 66526963769431) (lf 3162451)) (node (lf 119307280490633) (lf 101717107957911) (lf 1585320401323098144) (lf 85772107743256)) (node (lf 35736342749213) (lf 12953518240) (lf 16040911023) (lf 15033720928))) (node (node (node (lf 918828891648401546) (lf 117661569302606) (lf 918828891648401546) (lf 918828891648401546)) (lf 1384489) (lf 6510190609) (lf 3490079)) (node (lf 99516339658901) (lf 106114751783085) (lf 136904298930389) (lf 3309923)) (node (lf 102815008792731) (lf 94300641436780481642561560) (lf 2007269) (lf 10201563160)) (node (lf 53330676293657) (lf 1745101) (lf 134156727894194) (lf 13087653934))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953073193006) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954589) (lf 98531217785703672605851654) (lf 68727597867061)) (node (node (lf 25840603766799) (lf 13825294414) (lf 25840603766799) (lf 25840603766799)) (lf 3825606697) (lf 12470512450370236071954) (lf 3309861)) (node (lf 17044108140563) (lf 132503030849705) (lf 136904298930329) (lf 3211625)) (node (lf 10537361547) (lf 106115288719513) (lf 1612345848116068390) (lf 100066027552796))) (node (node (node (lf 9597689991) (lf 136351656640566) (lf 9597689991) (lf 9597689991)) (lf 123708011454609) (lf 4899528713) (lf 136905574121688)) (node (node (lf 96217938911371) (lf 15033253984) (lf 96217938911371) (lf 96217938911371)) (lf 58827026554891) (lf 14832804051) (lf 3424567)) (node (lf 118207768879239) (lf 102816619602099) (lf 1810525) (lf 3187075)) (node (lf 86322065875085) (lf 4094124083) (lf 108807456308923179341512744) (lf 100066161770526))) (node (node (node (lf 110511187435657) (lf 113262583201856) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 1679437) (lf 1958111)) (node (node (lf 97316511015049) (lf 131956831289446) (lf 97316511015049) (lf 97316511015049)) (lf 1433647) (lf 118211661586583) (lf 3178821)) (node (lf 84628054252200188107210760) (lf 12416622771) (lf 15101321431) (lf 13087408144)) (node (lf 122606352326807) (lf 68723839311917) (lf 1941613) (lf 12215148598))) (node (node (node (lf 11476787339) (lf 1876163) (lf 11476787339) (lf 11476787339)) (lf 100616656707719) (lf 999912930287337614) (lf 3424537)) (node (lf 12013707411) (lf 1071952929991475342) (lf 66526963769417) (lf 3473751)) (node (lf 7969822190145161576596) (lf 101167352037526) (lf 123709823844512) (lf 105563317338136)) (node (lf 35736342749201) (lf 811075) (lf 1657386792527921200) (lf 1335402)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 127008023060679) (lf 136905641320629)) (node (node (lf 43432789794827) (lf 13825441870) (lf 43432789794827) (lf 43432789794827)) (lf 12416524455) (lf 16309215443) (lf 3162411)) (node (lf 30238650327059) (lf 106114751766673) (lf 9150593986187708924056) (lf 3285391)) (node (lf 102815008776331) (lf 136901614297241) (lf 128108608643239) (lf 13087506460))) (node (node (node (lf 10134610055) (lf 13087752250) (lf 10134610055) (lf 10134610055)) (lf 1335331) (lf 7047028745) (lf 1024115)) (node (node (lf 113810124955783) (lf 15033401440) (lf 113810124955783) (lf 113810124955783)) (lf 102816082649227) (lf 16443449557) (lf 3178809)) (node (lf 100615985488007) (lf 102816619585683) (lf 53332555702301) (lf 3416479)) (node (lf 8117288054694580748428) (lf 3959775259) (lf 132506789404873) (lf 113260301500446))) (node (node (node (lf 900812294652559497) (lf 126456722931776) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482925) (lf 14832738507) (lf 3195139)) (node (node (lf 792713258540826760) (lf 16241279082) (lf 792713258540826760) (lf 792713258540826760)) (lf 1360113478899417102) (lf 972895731106496662) (lf 3342661)) (node (lf 119307817394327) (lf 16443187381) (lf 1827023) (lf 15369109520)) (node (lf 999887088878043286) (lf 35738222010417) (lf 110016382146554406048989228) (lf 12886237248))) (node (node (node (lf 13624500363) (lf 16107724912) (lf 13624500363) (lf 13624500363)) (lf 127005875364007) (lf 8781650092016033906830) (lf 3244315)) (node (lf 12013756563) (lf 35737416622097) (lf 119311441764505) (lf 3293533)) (node (lf 1269787) (lf 35737953558569) (lf 827491) (lf 123155503644696)) (node (lf 35736342732825) (lf 1859779) (lf 132507124957360) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 127008023044231) (lf 2039929)) (node (node (lf 87420906365067) (lf 126458199326806) (lf 87420906365067) (lf 87420906365067)) (lf 15637815465) (lf 8929188018558074372242) (lf 3506479)) (node (lf 47832447049751) (lf 132504104607913) (lf 14967005339) (lf 3277173)) (node (lf 12550627467) (lf 106115288604825) (lf 131407143297191) (lf 10469810204))) (node (node (node (lf 13355901063) (lf 12483076154) (lf 13355901063) (lf 13355901063)) (lf 811043) (lf 15638143177) (lf 942139)) (node (node (lf 7600842263877932630150) (lf 16108003440) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094042157) (lf 16443416725) (lf 3350935)) (node (lf 6715326495144419672198) (lf 6863008549520194945170) (lf 15101305037) (lf 86871082516496)) (node (lf 990879889489035404) (lf 12550815898) (lf 136905372803273) (lf 126454441230366))) (node (node (node (lf 2885804043) (lf 136352327729216) (lf 2885804043) (lf 2885804043)) (lf 1368103) (lf 14832738445) (lf 3293443)) (node (node (lf 1812111379) (lf 136355548954736) (lf 1812111379) (lf 1812111379)) (lf 131403519221931) (lf 53332287348821) (lf 3457359)) (node (lf 101715631349909) (lf 1396146674501730326) (lf 14966972575) (lf 133050571571216)) (node (lf 1318945) (lf 106115288670369) (lf 16175194319) (lf 13825761358))) (node (node (node (lf 95118293082253) (lf 16644595832) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 6510206993) (lf 3408159)) (node (lf 46731190542357) (lf 62126769446953) (lf 136903762043081) (lf 3490145)) (node (lf 10404224881745549475850) (lf 66524816023605) (lf 1876195) (lf 131951596797976)) (node (lf 53330676293661) (lf 1745091) (lf 134706483716275) (lf 1335420)))) (node (node (node (node (lf 4764803079) (lf 126456051843126) (lf 4764803079) (lf 4764803079)) (lf 123708011454621) (lf 8486466154191170060422) (lf 1693419987324829752)) (node (node (lf 96216999387271) (lf 136353804124246) (lf 96216999387271) (lf 96216999387271)) (lf 8560118009301034123400) (lf 7852499029) (lf 3277107)) (node (lf 87421443301511) (lf 8855301943827497320616) (lf 122060556353690) (lf 3375481)) (node (lf 51131384569883) (lf 9150449853405433594024) (lf 1071984270166769830) (lf 133051376877596))) (node (node (node (lf 92918464454791) (lf 133053390143546) (lf 92918464454791) (lf 92918464454791)) (lf 1859747) (lf 13893214411) (lf 8389500989)) (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 15906218155) (lf 1540279456911376406) (lf 3473729)) (node (lf 7896026205551489900678) (lf 3825639475) (lf 123709890928797) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 9150666052579048063144) (lf 136350046027806))) (node (node (node (lf 10403029131) (lf 14362001475) (lf 10403029131) (lf 10403029131)) (lf 88859811084653856798556166) (lf 1504245711217672206) (lf 3482023)) (node (node (lf 3422773267) (lf 16644014200) (lf 3422773267) (lf 3422773267)) (lf 792729753094504590) (lf 53332287348761) (lf 3277139)) (node (lf 119309428007061) (lf 101717107859607) (lf 123709958095064) (lf 86871619387416)) (node (lf 53328528793629) (lf 12953452704) (lf 16040714415) (lf 1335397))) (node (node (node (lf 918828892453707914) (lf 123159127523406) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288670247) (lf 6510157841) (lf 3522847)) (node (lf 117108525703317) (lf 97318524526737) (lf 123709622493337) (lf 3342691)) (node (lf 10671595675) (lf 106115288719541) (lf 1892455) (lf 86871887822876)) (node (lf 53330676293649) (lf 1876173) (lf 134156727763122) (lf 117659421818926))))) (node (node (node (node (node (lf 1138823) (lf 136351119769646) (lf 1138823) (lf 1138823)) (lf 88521357598865) (lf 118211393167559) (lf 112434528969722038816768052)) (node (node (lf 43432789811215) (lf 131955220676686) (lf 43432789811215) (lf 43432789811215)) (lf 7046832169) (lf 14430150867) (lf 3326245)) (node (lf 30238650343447) (lf 106114751783057) (lf 136903761928345) (lf 3309929)) (node (lf 12550643867) (lf 136902151184567) (lf 1612345298024710182) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 12214829110) (lf 10134560903) (lf 10134560903)) (lf 7084274890716363292816) (lf 860233) (lf 136905574121656)) (node (node (lf 113810124955787) (lf 131956428636256) (lf 113810124955787) (lf 113810124955787)) (lf 90068884532266470469812234) (lf 16443416787) (lf 3473719)) (node (lf 100615985488019) (lf 133602945179827) (lf 68725987057749) (lf 3219847)) (node (lf 121506572230805) (lf 4094124075) (lf 108807751456828358694338600) (lf 102265185058846))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 761933) (lf 1949918)) (node (node (lf 97316510998665) (lf 136354877866086) (lf 97316510998665) (lf 97316510998665)) (lf 26941189316623) (lf 999917878962176198) (lf 3227973)) (node (lf 101715094462613) (lf 12148170901) (lf 15101321423) (lf 113259361976336)) (node (lf 87421577519247) (lf 68723839311901) (lf 68727060930667) (lf 12482723875))) (node (node (node (lf 13624270987) (lf 15436636262) (lf 13624270987) (lf 13624270987)) (lf 127005875314855) (lf 1071970524325265550) (lf 3490073)) (node (lf 10403111059) (lf 1450033) (lf 66526963769369) (lf 3490135)) (node (lf 7969822186296669536392) (lf 100617260679318) (lf 1859683) (lf 13087473688)) (node (lf 53328528793617) (lf 1630403) (lf 132507124990184) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 12214362166) (lf 1204363) (lf 1204363)) (lf 123705863954577) (lf 127008023109831) (lf 136905641074869)) (node (node (lf 25840603750407) (lf 123159664394326) (lf 25840603750407) (lf 25840603750407)) (lf 15637749927) (lf 14430134419) (lf 3359023)) (node (lf 47830836371475) (lf 132504104607917) (lf 14967087259) (lf 3457393)) (node (lf 10671579275) (lf 106115288703129) (lf 131407277777095) (lf 113260167282716))) (node (node (node (lf 11208351879) (lf 113262180548666) (lf 11208351879) (lf 11208351879)) (lf 319523) (lf 14564270279) (lf 1024107)) (node (node (lf 113811198697607) (lf 868453) (lf 113811198697607) (lf 113811198697607)) (lf 783720904639398026) (lf 14564368533) (lf 3211577)) (node (lf 118208171532423) (lf 133603213631667) (lf 68725987057693) (lf 3383707)) (node (lf 990879889489084564) (lf 102816351084699) (lf 132506789404841) (lf 117658348077086))) (node (node (node (lf 1138699) (lf 12885770304) (lf 1138699) (lf 1138699)) (lf 1876141) (lf 15906480331) (lf 3227907)) (node (node (lf 792721505079378060) (lf 16643981418) (lf 792721505079378060) (lf 792721505079378060)) (lf 1360113478899384334) (lf 999917878962077846) (lf 3162439)) (node (lf 101715094462601) (lf 1499191) (lf 1826975) (lf 126453501706256)) (node (lf 999887088878043278) (lf 1441187618913452064) (lf 132507057627309) (lf 1597475))) (node (node (node (lf 86321394720907) (lf 16241279043) (lf 86321394720907) (lf 86321394720907)) (lf 127005338427527) (lf 6510207053) (lf 3326235)) (node (lf 14161240211) (lf 62126769446959) (lf 123709622509769) (lf 3318163)) (node (lf 17044376608787) (lf 35737953558553) (lf 860261) (lf 15369175064)) (node (lf 53328528777241) (lf 696393) (lf 132506990739632) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 123157516910646) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 8486466157489772093634) (lf 1693419988130267224)) (node (node (lf 96216999387275) (lf 14362165334) (lf 96216999387275) (lf 96216999387275)) (lf 12416524425) (lf 6241820755) (lf 3522863)) (node (lf 87421443301523) (lf 132503030800529) (lf 14966939803) (lf 3309941)) (node (lf 6862900449933387776138) (lf 136902151184553) (lf 1071984270166999238) (lf 15369207836))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 1368227) (lf 14564270217) (lf 876603)) (node (node (lf 7600842271574581174410) (lf 16241279077) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 7315267629) (lf 1761367) (lf 3375425)) (node (lf 7895918115861830975622) (lf 8929043885775664726162) (lf 15101304989) (lf 9663963152)) (node (lf 1302559) (lf 12550750362) (lf 136905372803241) (lf 10604068894))) (node (node (node (lf 2885902347) (lf 12885917760) (lf 2885902347) (lf 2885902347)) (lf 30239724216359) (lf 1062970472097464460) (lf 3326211)) (node (node (lf 3422724115) (lf 16107143280) (lf 3422724115) (lf 3422724115)) (lf 97318524477583) (lf 48934106603545) (lf 3539279)) (node (lf 119307817394325) (lf 1396146124410372118) (lf 1843297) (lf 136349106503696)) (node (lf 18144022470681) (lf 106115221553312) (lf 16175194287) (lf 14362001443))) (node (node (node (lf 112710479126669) (lf 1015875) (lf 112710479126669) (lf 112710479126669)) (lf 8486322021408760414342) (lf 7583948817) (lf 3440927)) (node (lf 86321931657363) (lf 62126769446929) (lf 119311441666201) (lf 3514795)) (node (lf 87421711769747) (lf 66524816023577) (lf 1908965) (lf 133051108442136)) (node (lf 35736342700049) (lf 1679561) (lf 134706483585203) (lf 100067235512366)))) (node (node (node (node (lf 2617368583) (lf 12214681654) (lf 2617368583) (lf 2617368583)) (lf 106113677861009) (lf 598087) (lf 136905641238745)) (node (node (lf 113809185431687) (lf 14362312790) (lf 113809185431687) (lf 113809185431687)) (lf 1400875) (lf 6241820693) (lf 3309875)) (node (lf 100615985504407) (lf 8855234388183685070992) (lf 122060556288154) (lf 3424633)) (node (lf 85837127663781805736280084) (lf 9150418326558640242840) (lf 1071983720075411622) (lf 136349911810076))) (node (node (node (lf 92919001325703) (lf 136351925076026) (lf 92919001325703) (lf 92919001325703)) (lf 10773348927599370633250) (lf 13758980235) (lf 8389369917)) (node (node (lf 3288473615) (lf 1015909) (lf 3288473615) (lf 3288473615)) (lf 11879686285) (lf 1540278906820018198) (lf 3506497)) (node (lf 7896026205551422750854) (lf 7852171315) (lf 123709890863261) (lf 102264245534736)) (node (lf 88521357615255) (lf 68723839311931) (lf 8855486620552901755048) (lf 10604216350))) (node (node (node (lf 11476770955) (lf 14362894422) (lf 11476770955) (lf 11476770955)) (lf 88859811120682653817520134) (lf 131405532717255) (lf 3514795)) (node (lf 5570256915) (lf 1071953480082866342) (lf 66526426882121) (lf 3342675)) (node (lf 119309428007049) (lf 100617327796375) (lf 1013431976714764448) (lf 10939990040)) (node (lf 18144022437905) (lf 106115221553312) (lf 1080995317645164718) (lf 1876131))) (node (node (node (lf 1171471) (lf 13825253454) (lf 1171471) (lf 1171471)) (lf 3825541159) (lf 7584096273) (lf 3178789)) (node (lf 954862087250813074) (lf 132503030849709) (lf 136903762026649) (lf 3424615)) (node (lf 102814874558611) (lf 101717107974297) (lf 57731273252903) (lf 10469269532)) (node (lf 88521357631641) (lf 1026937276964864194) (lf 133605831098546) (lf 123156980039726))))) (node (node (node (node (node (lf 1204359) (lf 11677958190) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 127007486189767) (lf 112434676543674628493180980)) (node (node (lf 43433863553039) (lf 133054732320846) (lf 43433863553039) (lf 43433863553039)) (lf 7046897705) (lf 133605092925651) (lf 3162407)) (node (lf 47830836387863) (lf 132504104607919) (lf 8265118743802991411352) (lf 3342697)) (node (lf 102815008776339) (lf 101717107875993) (lf 131407277777123) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 105565599039546) (lf 11208302727) (lf 11208302727)) (lf 8264866511433774596240) (lf 598025) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 102816082665643) (lf 14295916693) (lf 3506487)) (node (lf 118208171532435) (lf 102816485367955) (lf 53332555767837) (lf 3375485)) (node (lf 121506572181645) (lf 4094124059) (lf 108807751488355205353373736) (lf 105563719991326))) (node (node (node (lf 900812294115631238) (lf 123158187999296) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 893005) (lf 3162371)) (node (node (lf 6493974569610265067656) (lf 15436054630) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11142049619144025096206) (lf 8191327264458147414166) (lf 3260741)) (node (lf 119307280507029) (lf 16443154611) (lf 15101321375) (lf 117657408552976)) (node (lf 720663361889681550) (lf 95509714816837451367415836) (lf 68727060930637) (lf 12483584058))) (node (node (node (lf 11476885643) (lf 868419) (lf 11476885643) (lf 11476885643)) (lf 127004935774343) (lf 1071978770998050958) (lf 3522841)) (node (lf 12013723795) (lf 35737416622125) (lf 123709622509781) (lf 3539287)) (node (lf 7969822190145161576584) (lf 1515577) (lf 106994141370980030466244642) (lf 113259898847256)) (node (lf 53330676293663) (lf 1663171) (lf 1085498367919587504) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 13087719478) (lf 1335435) (lf 1335435)) (lf 123708011454623) (lf 118211393151111) (lf 1103514964915290292)) (node (node (lf 43432789794823) (lf 14362124374) (lf 43432789794823) (lf 43432789794823)) (lf 12416589993) (lf 133605092909203) (lf 3440943)) (node (lf 30238650327047) (lf 132503030833297) (lf 14832787659) (lf 3482023)) (node (lf 12550660251) (lf 136902151184565) (lf 131407143526599) (lf 117658213859356))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 352291) (lf 15638012103) (lf 1024059)) (node (node (lf 113811198828687) (lf 1876074) (lf 113811198828687) (lf 113811198828687)) (lf 1417261) (lf 16443482325) (lf 3326265)) (node (lf 118209782210711) (lf 133602945163411) (lf 12839492372788570325020) (lf 83572547584016)) (node (lf 990879889489084556) (lf 102816283967642) (lf 136904835915977) (lf 123155906297886))) (node (node (node (lf 1006739467) (lf 131954281152576) (lf 1006739467) (lf 1006739467)) (lf 1876149) (lf 13758980237) (lf 3260675)) (node (node (lf 792721505079378056) (lf 1015914) (lf 792721505079378056) (lf 792721505079378056)) (lf 1360112928808026126) (lf 999917328870719638) (lf 3211591)) (node (lf 119307280507017) (lf 1396146674501828646) (lf 14967038159) (lf 9664544784)) (node (lf 999887088878010510) (lf 1441187618913386528) (lf 130307430383788) (lf 1597603))) (node (node (node (lf 95118293049483) (lf 16241942642) (lf 95118293049483) (lf 95118293049483)) (lf 127005875298439) (lf 6510207049) (lf 3391773)) (node (lf 14161436819) (lf 62125695688721) (lf 136904298930391) (lf 3375457)) (node (lf 17044376608779) (lf 66524816023607) (lf 893029) (lf 126454038577176)) (node (lf 35736342732817) (lf 11953940565911115726914) (lf 1990771) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 12214640694) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677893777) (lf 7896134315035445444742) (lf 1693419988130267192)) (node (node (lf 113809185431691) (lf 131955757547606) (lf 113809185431691) (lf 113809185431691)) (lf 15637881001) (lf 7852466261) (lf 3211569)) (node (lf 100615582834835) (lf 132504104607889) (lf 14161633435) (lf 3342709)) (node (lf 1286173) (lf 136902151184537) (lf 1071984270166999206) (lf 10469851164))) (node (node (node (lf 7305658333200028598407) (lf 12483117114) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1400995) (lf 1044953874296258696) (lf 8389566557)) (node (node (lf 7600842271574581174406) (lf 16242221170) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 11879686315) (lf 1540279456911474758) (lf 3408193)) (node (lf 7896026205551489900690) (lf 8929061900174174208146) (lf 14832803997) (lf 10939924496)) (node (lf 1288047087694594070) (lf 102816283967642) (lf 136904835670185) (lf 131951999451166))) (node (node (node (lf 5033385995) (lf 13825065027) (lf 5033385995) (lf 5033385995)) (lf 30239724199943) (lf 1695823) (lf 3350935)) (node (node (lf 1812127763) (lf 136355683172466) (lf 1812127763) (lf 1812127763)) (lf 131403384971431) (lf 53332287348809) (lf 3244369)) (node (lf 101715094446217) (lf 101717107957927) (lf 6510321753) (lf 9664692240)) (node (lf 18144022470673) (lf 12953518256) (lf 16040911055) (lf 14362632278))) (node (node (node (lf 112711552966797) (lf 1597564) (lf 112711552966797) (lf 112711552966797)) (lf 8486322024707295297670) (lf 7584096333) (lf 3473695)) (node (lf 99516339626131) (lf 91882494582086001678942224) (lf 136903762043033) (lf 3539297)) (node (lf 87421711769739) (lf 94300641405253634983526424) (lf 1941733) (lf 136349643374616)) (node (lf 53328528744465) (lf 1745097) (lf 134156727894226) (lf 105564793733166)))) (node (node (node (node (lf 4764852231) (lf 131953610063926) (lf 4764852231) (lf 4764852231)) (lf 123705863905425) (lf 5973286983) (lf 136905641238713)) (node (node (lf 96217938927759) (lf 15369764960) (lf 96217938927759) (lf 96217938927759)) (lf 58827026571307) (lf 7852433429) (lf 3326259)) (node (lf 118208171548823) (lf 1466419) (lf 120960373571738) (lf 3449251)) (node (lf 85837127663781805736280076) (lf 9150449853405299277976) (lf 1908841) (lf 10469998620))) (node (node (node (lf 110511187370119) (lf 12483264570) (lf 110511187370119) (lf 110511187370119)) (lf 1384611) (lf 13893197963) (lf 68727329235005)) (node (node (lf 79724190736521) (lf 1876092) (lf 79724190736521) (lf 79724190736521)) (lf 15906250925) (lf 119311441748119) (lf 3522881)) (node (lf 1253401) (lf 4094107701) (lf 1008927826794610844) (lf 105562780467216)) (node (lf 122606352326811) (lf 35738221977629) (lf 9150634525732254580904) (lf 11678277678))) (node (node (node (lf 13624254603) (lf 15033983072) (lf 13624254603) (lf 13624254603)) (lf 100617059377319) (lf 131405532684431) (lf 3547567)) (node (lf 5570453523) (lf 1071953480082866318) (lf 66526426882073) (lf 3359063)) (node (lf 6789122479188201341064) (lf 101167352135846) (lf 123709958095008) (lf 100065759117336)) (node (lf 35736342749209) (lf 581699) (lf 7584194609) (lf 15436374118))) (node (node (node (lf 17043571204107) (lf 15369617486) (lf 17043571204107) (lf 17043571204107)) (lf 2751782921) (lf 12396716463577138528272) (lf 3195173)) (node (lf 954862087519248530) (lf 106114751783081) (lf 136904298930377) (lf 3457383)) (node (lf 10537361555) (lf 136901614297269) (lf 1612345848116297798) (lf 10940022812)) (node (lf 88521357631633) (lf 1630279) (lf 2007157) (lf 15369355310))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ff246ec48b0989 0x1fda46fc74905de 0x1cfa3fbc2ef05ea 0x1ce63fb873905da) (w 0x19c23fbc0830595 0x238e35a88e18e5a 0x1cb435a48e5836e 0x2294272877291cf)) (q (w 0x197c35f48e991a6 0xf4432e86bc8d7f 0x5ac1d948eb8cf2 0x23be38f871c91db) (w 0x13d41fe48f18d72 0x23d6396868c91e7 0x1c7638e871f0de1 0x6ec47bc8e10ddd))) (q (q (w 0x23ee396871a91f3 0x1cca47ec72d0ddd 0x1a0a47fc7b708fa 0xfbc11e86c90dda) (w 0x1bfe32d86fe9203 0x1a82473c8e70d19 0x103423048fb91f6 0x241623e874e9207)) (q (w 0x19ea483c71d0c31 0x24260dc867b8cbe 0xb22485c09d08d1 0xa741da490d84b2) (w 0x6e4165816b121f 0x198633086710d1a 0xd8a338c32d06c1 0xf42346c12104d2)))) (q (q (q (w 0x1c3c33b491185da 0xa8416549138d22 0x79c0f187488543 0x8e41988016922b) (w 0x24661b7834e922f 0x6e248dc34b0c21 0x23b40dc491d9226 0x247e348865b0cee)) (q (w 0x24860f081050375 0x1572491c3430665 0x15042af49258442 0xf3c47181ba924f) (w 0x24a6280856091c7 0x73a495c5030ac1 0x1f5c00b492d823e 0x1bd4379492f90ba))) (q (q (w 0x1b4a498c6bd0de7 0xc4c1ee46d38e1e 0x196632c86a28e1f 0x1f1c0bf8183002d) (w 0x5a351c1851056 0x5a499c7f310ee 0x5a3e5c8410f96 0x5a3ecc7d910be)) (q (w 0x5dc3e3c82b0f8e 0x13ac479482b82ea 0x1a4632d869089d7 0x65235dc6bb059a) (w 0x5a479c011002a 0xfa428c47dd8fba 0x1cb4350493587ce 0x23c64788618926f))))) (q (q (q (q (w 0xd4c49cc9370d69 0x24f632e86a69277 0x19d4370c71f0dc1 0x1b7a4a0c4bb127f) (w 0x250e38d86df8e5a 0xd524a2c6590ce9 0x4f24a3c679127a 0x1f0c00b494981ca)) (q (w 0x197c34a47c3901e 0x1a5617c83da8cbf 0x2114409836f1135 0x253613583649297) (w 0x205440984d91045 0x1ca63958728929f 0x94232ec65d0cf1 0xdbc4544679851a))) (q (q (w 0x19fa4a8c815108e 0x1ab611e86ad0e4a 0x62c4a9c0a50399 0x201c17c825092ab) (w 0x1a6a4abc8bf0fe6 0x194634083210ca2 0x255e4ab82ff100d 0x1f5e44887d704a1)) (q (w 0x9424acc6c307dd 0x1a123f9c8bf0fe6 0x73232bc23d0cae 0x4540e546858146) (w 0x19124aec18712b7 0xadc1d8495f8a86 0x182c33c496187ae 0x8d431386290af2)))) (q (q (q (w 0x15cc2bc85f88cf3 0xecc03383b092c7 0x259e49883ce92cb 0xd924b4c18f03a1) (w 0x7424b5c2350472 0x133a4b6c18b0146 0xf5a4b7c3e507d2 0x1aec1e74971860e)) (q (w 0x25ce2a286448d77 0x1b424bac1890395 0x16a446a46d18e5a 0x1034234472d918e) (w 0x1b4e369867692ef 0x25e644b85a91125 0xf624bdc30d07b5 0x25fe1c1897d8442))) (q (q (w 0x11a423080650161 0x26061f2841a8163 0x14624c1c9410375 0xcb43d24985887e) (w 0x1ef4315862f0f72 0xef41dd879e930f 0x1e5c1e288ce8777 0x262e47581ba9313)) (q (w 0x5a356c6ad06ed 0x5a3dfc7bf0ff2 0x3fa3fcc96f12d6 0x25ae07084b1034a) (w 0x1f4e42c87d3002d 0x17da1a2c34501fd 0xb7a4c6c5730af2 0x2646053898f8556)))))) (q (q (q (q (q (w 0x264e16689130375 0xb82139c23504e5 0xec24cac25f05fe 0x15e431249978646) (w 0xcac1b049998aea 0x196c386499b822e 0x1fec26c88048cb7 0x104620884688e1b)) (q (w 0xe723fdc59f0bd5 0xf42402c2450496 0x18c063499d85d6 0x7f40e5499f80ba) (w 0x131a4d1c11f1343 0xfa42634485890a 0x15dc2e749a587ca 0x26a60198468934f))) (q (q (w 0xb7a4d5c3430765 0x1c8c32349ad854e 0x8f4001867d135f 0xa8e14f82a31363) (w 0x26ce466836f1099 0x239e16588e7079d 0x191e32486470005 0x186a324c1890fb1)) (q (w 0x14fa47dc35311f6 0xdbc3bb49b58946 0xdc430c49b786da 0x26ee12c85849373) (w 0xf424dec0ab039d 0x11f444249bf86de 0x270e23e87b69383 0x2716420836f10e5)))) (q (q (q (w 0xd424e3c0e90395 0x272e1e689c99272 0xb7a4e6c1910a35 0xe041eb49cf8512) (w 0xf9c1f4852093a3 0x1b6639186d893a7 0x72a4eac5ff0c31 0xbac3a849d7841e)) (q (w 0xb0c17688039006 0x200e39c880293b3 0x13324edc37110a5 0x277e27689dd880a) (w 0x1bf24f0c48b0a41 0x176c23346fd8e3e 0x240e2eb890293c7 0x133a4f2c53307f9))) (q (q (w 0xff24f3c031006a 0x10ec1fe49e98952 0x27b60c481d093d7 0x17942f482930b7d) (w 0x139c27683fc93df 0x27c62e9864489cf 0x157a4f9c40f099d 0x13fc1fe49f58406)) (q (w 0x27e6122839e93ef 0x18624fdc53113c9 0xc7c1db49fd89be 0x189c14b85bc93ff) (w 0xa4c3144a018c46 0x28162e984609407 0x11aa503c6910595 0x9ca504c5db015e))))) (q (q (q (q (w 0x5a505c3610516 0xd423aec7650eba 0xc741ed4a0d8cb2 0x1b0a507c2470496) (w 0x1b0e1f78003135e 0x15a24d7c92307b1 0x1bc0d44a118bb2 0x8fe11f801680df)) (q (w 0xf6c1ec828f0739 0x284e04981cc873b 0x158250ac32d06c9 0x14261fa83f90a12) (w 0x225a50bc32d076d 0x8340e64a1988ea 0x15cc2b44a1b8126 0x92402283fc8ad3))) (q (q (w 0x259e4b38558808b 0x17da50ec48b0991 0x122428d8a1f895e 0x151c104895c9443) (w 0x289626d85589447 0x289e31182970c4d 0x24e61a8893907a1 0x1fd63fa80830e75)) (q (w 0xcf42f886510479 0x6dc49f84b88be3 0x1484225851a8ca3 0x28ae08381b69453) (w 0x157a516c32d0bf9 0x1a42204a2f8446 0x6ea518c51b0a32 0xf32519c351128a)))) (q (q (q (w 0x23c41e64a35878a 0x173e22885ce91e3 0x17aa51bc18f0765 0x28ee3218a398b52) (w 0x157a51ec21307b1 0x13ec1fe4a3f8c86 0xb943fd44fb8a02 0x1fee1ba83d10c36)) (q (w 0x173a27cc4f913ed 0x173e2f585e5057e 0x1d624fbc3470761 0x133a520c72f03ae) (w 0xb8a521c54f081a 0x17e24e7c5db139e 0x5ec0e64a45865a 0xd4449e86e4948f))) (q (q (w 0xd42524c4bb127b 0x25141a84a4b863e 0x6ea527c1b7149b 0x6da528c4b9127e) (w 0x294e08989419282 0x119252ac06d0191 0xe1c1b144658c86 0x1b2c1f7426384c6)) (q (w 0x295e01c815e8d97 0xd442ac88fd0d41 0x23f605281d08d43 0x1b9252cc09708cd) (w 0x87c2b046e58dea 0x1bdc35f8a3494b7 0x1aa636086a894bb 0x297e26280330991))))))) (q (q (q (q (q (q (w 0x2986233802f08c1 0x157a01dc03b0195 0x13442ad4a6383a6 0x299e354835494cb) (w 0x106652f84190989 0x106e2308a610835 0x156a530c4d10ab1 0xc41394a6989de)) (q (w 0x6da535c35f06c2 0x1b8425c4a6d8226 0xe041af4a6f8de2 0x165c145862894e3) (w 0xc942fc4a738b62 0x1b141f74a758c16 0x165c01a84168d8b 0x16a43114a778b2a))) (q (q (w 0x1b2636483ee94f3 0x17dc2fe83470c21 0x161414085a694f7 0x12a428c42818afe) (w 0x16160c985208aff 0x15622d3c11306a1 0x5e41d94a5d94ba 0x29fe07381ca94fb)) (q (w 0x1312540c5410ab5 0x16a42f24a83881a 0x2a1e1b683d0950b 0x2a261b0803106bd) (w 0xd12545c3850c4d 0x8ec2b440e381c6 0xcde11c8336868b 0x9da138c23504e1)))) (q (q (q (w 0x15e43074277846a 0x10561f284148ad3 0xcd220bc3e5082d 0x8dc15643358472) (w 0x124e1f48492855b 0xcca13ac23504e9 0x15e448d43338472 0x18462bc86108c1f)) (q (w 0x16ea220c3e70881 0x15d42dc45bb8aea 0x16f62ba85bc8b73 0x248a2dfc5750b7d) (w 0x15244f0491b8472 0x240e2a789029247 0x2822401c3c91005 0x8ec50849e18aa6))) (q (q (w 0x28462a18a689413 0x181a2d1c56d0b45 0x8bc15246078ae2 0x16962b685a4854b) (w 0xc82302c5710c09 0x15bc2e543218462 0x120e1f084828b97 0x96a12ec22d04b9)) (q (w 0xf7c201425b845a 0x8ce11985668807 0x26122b3c5db1321 0x153c4f949858a96) (w 0x277e2a189de9323 0x98a50dc5471435 0x15142b042638242 0x26be11c89ae94d3))))) (q (q (q (q (w 0xa8a2f8c5710be1 0x194c00142a3845e 0x195632a80028ca7 0xa325c64b0005) (w 0x193c001464d8c9a 0x193e33e823c8007 0x8f233ec67f0479 0x1a0c11e467f8d02)) (q (w 0xfbe36383ee847b 0x198a337c72b0cdd 0x1bd433246638e3e 0x199e36086668ccb) (w 0x19a2340c7230d99 0x1c8c34346698e46 0x1a1e391868a8d07 0x19f2325c7250c95))) (q (q (w 0x1c6434c467d8e4a 0x193638c864c8d17 0xa34cc7190d89 0x1c2c33f40038e16) (w 0xfbe38583ee8cff 0x194a360c6ed0dd5 0x1bb436446538dda 0x19b6359866c8d8b)) (q (w 0x1aba34fc6b30d3d 0x1acc32a46af8d66 0x8d611a80168cab 0x5a121c243002d) (w 0x8ac00b423b8476 0x8de11b80168457 0x5a11cc239002d 0x1f6c00b42418482)))) (q (q (q (w 0x1b1e3d080168d67 0x5a364c7df002d 0x1f9c00b46cd8fd6 0x1bb63bf80168dd7) (w 0x5a37ac7ef002d 0x1cdc00b470b8fc6 0x260048250802f 0x942007c00f04a1)) (q (w 0x1f3c12840138026 0x15ac1f1823284a3 0xf8e43187dc8467 0x28221a2c3eb0689) (w 0xfac11d456b8ae6 0x8ae3e6822a8477 0x942359c8610d65 0x1ea4363425190c6))) (q (q (w 0x1b2643286c88d8f 0x1baa366c86f0d99 0x1e2c37646eb90d6 0x1bd643986f48ddb) (w 0x5a385c8690e15 0x8c42f840178e86 0x9142df85ea8be3 0x8e22dfc9a7057e)) (q (w 0x119a38cc00f0012 0xac09c471f8ba6 0x1c9603382ac8e47 0x1a72395c0ed0765) (w 0x18b4403469d8ca6 0x1dfe21d841a8e6f 0x1e8633a88ef0c35 0x287a3e6c6a906a1)))))) (q (q (q (q (q (w 0x12942fe47cf8946 0x174432244a58bf2 0x1f762eb86448fb7 0x17942f582bf134d) (w 0x44408686548fbf 0x8642af47e38376 0x243df47e78a7a 0xd823f5c00f0026)) (q (w 0x20023f7c32f024a 0xcb41d947378e6e 0x21862998a109003 0x133a431c1070ca1) (w 0xd9c1eb486f8826 0x282608484b8934f 0x1c22508c02d0469 0x168a2e5c5cb0d8a))) (q (q (w 0x73a384c67d0e06 0x1ad43fd4a1f8132 0x2a3633a88e111de 0x2402547c2091259) (w 0x28d22e3c5c90b8e 0x5ac0db45c986ce 0x2a4e0b58a6c9523 0x5ac54ac31f0765)) (q (w 0x2a6601784ce952f 0x168a3f5c7ff0fd5 0x37432a47ff850e 0x2a761a383b29537) (w 0x17aa54fc31707b5 0x3642414aa1862e 0x186206cc4b70976 0x14ba3ffc6150ffe)))) (q (q (q (w 0xf72374c6990dd2 0x113c0644aa3862e 0x21be098886e954b 0x1562383c6570e0d) (w 0x191a498c3cd1262 0x10bc2cb4aa7809a 0x44c4e54aa98b3a 0x2ab603583b49557)) (q (w 0x1b7c0dd84590975 0x29be5378558955f 0xeca558c06b0559 0x6041da4ab3830a) (w 0x2ade20084b6956b 0x1582395c0ef0e55 0x150c2b04ab98a82 0xcb41af4abb89da))) (q (q (w 0x14e429b83fc957b 0x2b061c283d6957f 0x165c2ca803504e1 0x2b162d983fc9587) (w 0x13a627984e907f9 0x29de2ca842d14ed 0x2b1e28284fd07f9 0x189a564c39707b9)) (q (w 0xe5c3144acb8ad2 0x2b3e0bf851a959b 0xa0636287050501 0x189a568c32b06c9) (w 0xc8c1d94ad386fe 0x2b5e1c4862895ab 0x2b4a56cc5d10bd5 0x12442fe4ad38c16))))) (q (q (q (q (w 0x173418785ec95b7 0x182c19485fa8bdb 0x2b7e0c783b495bb 0x29aa570c54d0399) (w 0x7fc0e64ae3865a 0x10b420d4ae58142 0x10ec481441b88c2 0x16d42d482729207)) (q (w 0x282626d8a0884e7 0x1f8e0dc816f0fc5 0x1182573cabf0a39 0x4040dd4ae9880e) (w 0x1c7638e855895d7 0xf62576c1130375 0x1c543024aef870a 0x122c2fb47158d8a))) (q (q (w 0x2bce30485f695e3 0x11342f24487890e 0xff42d987de95eb 0x123c2644af78ba6) (w 0x113622685be95f3 0x27ba2dfcaf50fbd 0x8041ed444d889a 0x2b3e2488ace93df)) (q (w 0x153c26680e91505 0xe643144af5881a 0x152c3ee4afb8b62 0x2bfe2a5864495fb) (w 0x72a580c9170765 0x4145194b03824a 0x2c1e1ca8628960b 0x15a2584c30d0bd5)))) (q (q (q (w 0x1e2585c6250956 0x3a411a444f889e 0x11cc4084b0d8062 0x2c46316881c961f) (w 0x1f0a589c2ab0769 0x11d439d4b1582ea 0x29762968a5c962f 0x2c661e2852d12cd)) (q (w 0x208a58dc4730e75 0xbd440f4b1d86ea 0x2c860338236963f 0x24c258ac1771629) (w 0x193a498c4e506ea 0xff2591c2e705d2 0x8f229dc53d0a76 0x1482592c2e705d2))) (q (q (w 0x3c3e14b27831e 0xed2594c8190026 0x245944b2b830a 0x12ac25085f69653) (w 0x2cbe04d82e0965b 0xb8a598c54b08cd 0x20524e7c9cf04ea 0x12a44f24b338abe)) (q (w 0x260e083898293cb 0x151c0bc82030399 0x2cde19483b0966b 0xf72594c8191651) (w 0x2cee1888b398726 0xf6a59ec38d07b1 0xcc41d94b3f8616 0x1f0c48b8ada9683)))))))) (q (q (q (q (q (q (q (w 0x182c2fc4adb901e 0x3ac1d84b438652 0x1bbc2ac4b45876a 0xe341c98b28968f) (w 0x20c419688a69693 0x11a25a5c62f0c56 0x7c43bd4b4d8bb6 0x242e207890a969f)) (q (w 0x1eba5a8c2530599 0x13325a9c7331386 0x23ea5aac4c5161a 0x16542ce859f04a6) (w 0x39c015823896af 0x27b609389ec96b3 0x1f6249dc93b07a1 0x39c11c4b5b825a))) (q (q (w 0x17dc1a3833296bb 0x49c4ba4b5f8bfa 0x2d8623a874892eb 0x17f25b1c48b0bf9) (w 0x2d9624585f7068e 0x17f24d8c2b11361 0x2d9e2458b650666 0x2da611b823505c5)) (q (w 0x27861f283e713c1 0x192249dc36d1275 0x175c2084649831a 0x2dae09381ca8823) (w 0x2db63b481270eb9 0x7325b7c40d0b39 0x102c1fe4b71831a 0xd5414e89fe96e7)))) (q (q (q (w 0x22ea5bac2c913ff 0x1a1c3274b779332 0x2a1e1768a8696f3 0xd3a5bdc30d07ad) (w 0x16721a7c6b5126e 0x14725bec02d005e 0x2dfe2c284930946 0x2e06002800d0271)) (q (w 0x2282251c4a30925 0x10bc2344b8384b2 0x24023efc5d30fbe 0x10bc4c04b858786) (w 0x2e262168980970f 0x210a5c5c1770399 0x1cca5c6c84708e2 0x1d125c7c0870122))) (q (q (w 0x2e3e5c787ab0106 0x20525c8cb6110f5 0x44c25c4b839706 0x24ee12c893a9727) (w 0x79439f4b9585da 0x72a5cbc8470f4e 0x5c43c64b9982f2 0x22aa5cdc82d0f56)) (q (w 0x15625cec8310c5e 0x44c5194b9f8a5a 0x2e8e23887aa9743 0x11c443c4ba58f6e) (w 0xbb44214ba7912e 0x1b325d4c5e308e2 0x2eae45b800f0012 0x2eb617f82f90011))))) (q (q (q (q (w 0x2ebe17f82f90e31 0x20d400780090f8d 0x2ece0c783b69763 0x9d25dac18912b5) (w 0x2ede16f82db0bb2 0x2411b823505b9 0x22ca5dcc251001e 0x1845084bbb88e2)) (q (w 0x1cf2508c2df05ba 0x4c5d84bbd88e6 0x26f62a989bc9763 0xed25dfc251046d) (w 0x2d145084bc18316 0x2ee60098bb89423 0xa9c5e1ca110769 0x2400786c6978b))) (q (q (w 0x2f1e3d880130f62 0x1f2a5e4c4750e65 0x2124004800f0026 0x9a409083649797) (w 0x17e4252860e979b 0x2f462ea85ea979f 0x211c5e9c4731085 0x1c7430c4bd58e7e)) (q (w 0x61c0c587ca8e3b 0xd0c1ab839a97af 0x2aa420b4bd98516 0xa3c14582dc9553) (w 0x2f761028a1e97b7 0x148451480af0881 0x2f8601f816097bf 0x234a5f1c473110d)))) (q (q (q (w 0xa9c1da4be588ea 0x2fa61a183b097cf 0x2fae147828b05b5 0x1f624e0c4731381) (w 0x2fb6418818b030e 0x17e25f7c4750dd5 0x5d45b54bf18ad6 0x2fd6273856097e7)) (q (w 0x2dae2a8818716d5 0x2a404f80a3002d 0x2fde23887508147 0x2fe62908a290881) (w 0x154409680a903a1 0x12345ef89ec97f7 0x63c4e98bfb046e 0x23224f6c2ab0aa2))) (q (q (w 0x9a41b24bdf88fa 0xe3c1ca800897f7 0x2ffe239874e97fb 0x1d4a600c4730ea9) (w 0xed2601c7570c02 0x30160c581cd00c6 0xeca603c5d10689 0x20425acc1cd16b2)) (q (w 0x30145ac4c098802 0x30162b0881496b3 0x57a605c4730ecd 0xbfc1284c0d8522) (w 0x6b42298078981f 0x2d844524c118352 0x11cc3a34c1390f6 0x1d1260bc879182b)))))) (q (q (q (q (q (w 0x30664e08bf797ee 0x271c5fc4c139826 0x220a4e3c00d0a9a 0xe541ee4c1b88e6) (w 0x132452f8132983b 0x30861308b2e983f 0x984611c09b05b5 0xc41704c258602)) (q (w 0x30a63218c278056 0x30ae1b1835f16ba 0x1582616c62d0f69 0x19c1d94c2f83a6) (w 0x27ea618c34713ee 0x1582619c7b10f52 0x17442f34c358446 0x11cc3994c378b52))) (q (q (w 0x30ee2da85ea9873 0x1ed261ec3030bd5 0x146a61fc7a50c6a 0x8842af4c41830a) (w 0x118e23284629887 0xd7a232c2210ac1 0x1c343fe4c45870a 0x1ff61c286288e1b)) (q (w 0x311e26c84df0ed5 0x311c3bb84db1151 0x22342728768988f 0x312e272875a9893) (w 0x311e6238c491135 0x312645184db0ee1 0xb72626c2f907ad 0x39c19b4c4f80c6)))) (q (q (q (w 0x1eaa19bc36306be 0x313c1704c5188e6 0x314e27d8560989f 0x3156189830d178d) (w 0x315e1ca838f178d 0x3166149828d05c1 0x18a23efc3f50fbd 0x1d3a62dc4c5085e)) (q (w 0xc9c1d94bdf97be 0xed41558b5c98bb 0x17643224c5f8766 0x318e291851a98c3) (w 0x1eba632c39707b1 0x245648a873303f6 0x319e189830d1651 0x2ca2306c60d07f9))) (q (q (w 0x249a634c30b0622 0x14f46294c6b8a6a 0xe4407c816898db 0x13b44f24c6f958e) (w 0x45408d87c293cb 0x31ce106855e98e3 0x31d61fa83f90a0d 0x2c322b5c3eb0ad5)) (q (w 0x17c2274b0d87d2 0x113e2a488dc80bf 0x2d2246ec5d11509 0x24545cb4a858706) (w 0x2d261098b3c922b 0x31925cbc21d1675 0x4746384c778426 0x2a0e2a78a82823b))))) (q (q (q (q (w 0x2b92547c551151d 0x15345234ae58aa6 0x25d62a88974948f 0x1c62485c54f1215) (w 0x46c5ee47198026 0x2ed62a68bb497bb 0x2fea5b7c5d716dd 0x13cc62d4bfb8262)) (q (w 0x24d649a8a3089e7 0x1c52518c98d14f5 0x176c4e745718ae2 0x25de2a789768e2b) (w 0x271a4e7c1f31631 0x93c63749c78312 0x1dfe1fa877e94f7 0x19122e3c56f0b8d))) (q (q (w 0x1405b4b198baa 0x1c09d40b5816a 0x94438c40b7826e 0x4ee2eb8976826f) (w 0x24c238cc54b0efd 0x76c3cf477f83f2 0x20d45d849319156 0x129430885f892ef)) (q (w 0x2a660158a98894b 0x2ec600280070329 0x3407b81751821 0x316e239875681ef) (w 0x11cc3c64c6f9116 0x94c1704c718e62 0x11cc3a64c7980fa 0x15d42bb85e698f7)))) (q (q (q (w 0x222c20088c68bcf 0x31fe015836298fb 0x8d2640c1751605 0x7b43c34c8384a2) (w 0x275e2a389d6990b 0xf62643c4731111 0x1c1c2d24c898402 0x176c05689a88e0f)) (q (w 0x32360098b689917 0xbfc1288bad001e 0x4c37a4bad85f2 0x323e45d8009001e) (w 0x2cc2554caa90b39 0x15046304c91887e 0x32562a0851c9927 0xeca560c30d1581))) (q (q (w 0x1c941d94c9781ca 0x326612589970e4b 0x2f3a4e8c31313a1 0x9941a24c9b865a) (w 0x14f42734c9d894a 0x2b8c1448abc993f 0x3c009823a9943 0xec2651c5730012)) (q (w 0xc8c09b4ca5853a 0x32a60098234994f 0x32ae4cb82d107ad 0xf5a358c67f0d61) (w 0x32be1ca8cad85fe 0x106e20d83e508c1 0x297a658c5db12e5 0x329c64c4cb38916))))))) (q (q (q (q (q (q (w 0x32de37284bc996b 0x32e64cd868d0d8d 0xb8a65dc323075d 0xc446534cbd8136) (w 0xcb41d84cbf8616 0x2af401883609983 0xd2c2fc4cc3865a 0x25bc21689e8998b)) (q (w 0x592216c4c9099e 0xb463f4cc78242 0xcb4191856898ff 0x32ee0c08cba9993) (w 0xd841b18265194d 0x333661687bc9997 0x16d4667cb0b0ff9 0xc4c2d685ea99a3))) (q (q (w 0x334e20087aa8b5b 0xf72530ca610c51 0x23ea66ac3930442 0x23ee1b884df0212) (w 0x105a4b9c5d712e5 0x248a20bc5490a96 0x2db266bc06700d6 0x1d725b6c4b5025a)) (q (w 0x243b6800f0026 0x243854cd98eda 0x336e4578013001e 0x33761c3825f06c5) (w 0x337e0098009046d 0xe04670cca30949 0x243e94ce3870a 0x339643f8013001e)))) (q (q (q (w 0x339e4bb863519b5 0x17962ba85770bc9 0x33a608981050ed1 0x3c00980090fb1) (w 0x7c40f6872e99d7 0x1d7c083881299db 0x7843a44ce999d2 0x3c00b4cef83ba)) (q (w 0x33ae44f8cea99e3 0x264a679c0131755 0x9644624cf584b2 0x10b428d48c59046) (w 0x33de2a4848b1452 0x23ce00586a311e5 0x100422dc09108b5 0x33ee089835299f3))) (q (q (w 0xb3416480531361 0x33fe10583da99fb 0xf3a680c02b0395 0x77c1e64d0385da) (w 0x16c45834d0586da 0x342604889929a0f 0x229e455862b114d 0x342e17580831315)) (q (w 0x15243d781131119 0x1a7c38b4d0d8a9a 0x15e42ba86228d3f 0x276439c884e9a1f) (w 0x2766147831a8e73 0x1e3c29e885d09f5 0xc6a688c4f11122 0xc6e06680c90522))))) (q (q (q (q (w 0xb72689c30507b5 0x28c268ac3b106ae 0x345e1f583e907e6 0x17ea68cc2a91981) (w 0x27245434d1b865a 0x39c26449c986da 0x34762b582ac950f 0x27e268fc2091251)) (q (w 0x148c0d749f98496 0x98613082e09a43 0x348e2a3820f0399 0x24ba692c5250d89) (w 0x72a693c1cd02ee 0x34a60bc8b5996b2 0x1b2a029c0530549 0xb32695c5290a4a))) (q (q (w 0x3492029c2c900a6 0x28841fe4d258a52 0x34b60bc8ae49443 0x256a697c17d125d) (w 0x10fc52c495b82ea 0x273624889cc94b3 0x58a04ec09d0821 0x2544c74d318242)) (q (w 0x2df65be8aa8931f 0x1e3a695c6551a55 0x2440dc4d338a5a 0x34de0bb8a129a6b) (w 0x34e60bc820116b1 0x314a0b8c1710f1d 0x1d1c3c78d3b8fce 0x79c0f181d9111a)))) (q (q (q (w 0x1da442e889103a6 0x5d40e34d3d83be 0x94c1aa4115822a 0x350610983da9a7f) (w 0x1f5a6a1c07d05c1 0x35045a482ff05f2 0x351e29a855e9a8b 0x3526305838f0c4d)) (q (w 0x191a2d5c5ab0bd5 0xd0c4b84d4b821e 0x20bc31a88949a9b 0x354615e81a89a9f) (w 0x156a6a9c4fb0ab9 0x23840dc4d5589f6 0x23841d481b69aaf 0x19d41d18a0c8753))) (q (q (w 0x1ad21d1c3a7036e 0x112436143a98752 0x35662a0851a941b 0x25f26adc3990fad) (w 0x81c59c4d5d871a 0x225c4bc8ad89673 0x42c6a548939126 0x25e612c83548217)) (q (w 0x15826a5c38f07b1 0x157c29e8d5f89f2 0x358e24d86069ac3 0x194a6b2c7130c0d) (w 0x1eb26b3c08d0112 0x244c1654d6999d2 0x35b610789269ad7 0x2b126b7cbcf06c1)))))) (q (q (q (q (q (w 0x17362f485eb0b9a 0x40447a8b5106c5 0x2b161e788e30d6a 0x1f5a5a8c32514d5) (w 0x22526b8c315061e 0x313c6154d738c5a 0x35d612985829857 0x185c30d84970c0d)) (q (w 0x16bc2828628892f 0x4041b146178716 0x157a6bbc1bb04a6 0x18ac44c421f843e) (w 0x347e2a38d1e9af3 0x35ee17580870595 0x236a6bec8551116 0x36064668d7f8c5a))) (q (q (w 0x8a26c1c4d9190d 0x1a741904d858a9a 0x94c54a89188d3b 0x156437b86a905c2) (w 0x36260428aec9b0f 0x19ec6c387a71086 0x23c26c3c5590dee 0x18fc30c4d8b8c6e)) (q (w 0x24dc35a871b079a 0xdbc1d9831f1232 0x31bc5e982e104a6 0x321c2a58b0f1b0e) (w 0x74c48cc1850a96 0x13646c04c8783fa 0x2e82643cd85190e 0x167c3d04a95952a)))) (q (q (q (w 0x1eac2f5836f15da 0x11cc4e088431022 0x22226c3c07d0a96 0x363e2398d8d8a96) (w 0xbc411e4d879b0e 0xf341e7836906d6 0x364626c8d8e85e3 0x7f40e98c871b0e)) (q (w 0xbac4df4c879b0a 0x243e48782ca9b27 0x31426cac54b161d 0x365e35a88e115da) (w 0x2e3c6cb8d9317a5 0x364e6c78d950a96 0x11e41b4836b1709 0x2e16089898b11c6))) (q (q (w 0x74c6438d930e6d 0x2e4a643cd8503fa 0x1fc0408a6d1536 0x215c3e887ab0d96) (w 0x126c294847308f6 0x186c30c85590ada 0x238436f88ef0de6 0x1ad435c86bd1b2e)) (q (w 0x152c5e9836f07a2 0x222a03fc2e51b2a 0x262c04280818a96 0x20943de836f0226) (w 0x1fe172807f10aa 0x363a23dc0851b19 0x11ec5c2407f80fe 0x1fb442988db0f76))))) (q (q (q (q (w 0x134c4a788711172 0xb9403f84d909ae 0x7f40e984b5190e 0x94c163447b9b0a) (w 0x4041da8363053a 0x19ec0dc81bb02d6 0x18dc30a42c78cbe 0x1f4a42bc5eb0b3e)) (q (w 0x30ac13483b50556 0x6144cd847310b2 0x215c4e048598a96 0xb1c37b87210ab2) (w 0x152c42c873705d6 0x21662a58c5110af 0xaac3e980851971 0x1cdc17082df04d2))) (q (q (w 0x152c42c807d171e 0x152c5e948599336 0xb1a42cc8591537 0x21646c74b8585d6) (w 0x30ae2a58c6e90b3 0xaac55a485990b2 0xaac65d8ce4956b 0x22143e982fd0606)) (q (w 0x266c23e84730a96 0xadc1da4c878d1a 0x221a6c7c3191977 0x363c1448abd0c56) (w 0x365e23981850a96 0x365a628c54b18a1 0x21666158859190e 0x2162428c62b10a1)))) (q (q (q (w 0x36140fe847b1b22 0x18fc2ac447b83a6 0x1bbc31fc619079a 0x19d447088ef0d6a) (w 0x1ad438d863e990f 0x18fe35389370de6 0x31e65768c7919f5 0x44c5368a9706a1)) (q (w 0x321c31f854d0e66 0x1d5c0e9873b06de 0x1d4a54bc4d90e7e 0x6ec31581010ce2) (w 0x1d4a338c6f70cf6 0x366655e8d978c56 0xed415d8ca70765 0x17a42f58d99051a))) (q (q (w 0x1d143a584710ea2 0x5a6cdc1850a96 0x36764cd868d156a 0x6146c782891b31) (w 0x36661148d9b1b3a 0x70c1b0832d1b2d 0x1d5c3aa8a971b32 0x251467d41c388f6)) (q (w 0x1cdc6c3891888f7 0x2a4a03fc07f1b26 0xe6c35a89ab11c2 0xd9c172828f07a2) (w 0x8a46c8807e9233 0x1d5203fc54d03a6 0x1fe03f8a93952e 0xb8415380ad177d))))))))) (q (q (q (q (q (q (q (q (w 0x159e2b38ad105ba 0x159c54bc3570765 0x2efe2398ce48acf 0x159c54b82dd054e) (w 0xbf44684567830a 0x2a5e5688a151756 0x9a416886a3076d 0x11f43008a9706ae)) (q (w 0xf4435c88ef0c32 0x159c1b383a105ca 0x18dc2ac435783a6 0x1af447786f30c32) (w 0x1cdc17583d10d72 0x8a41b381d306ae 0x159e1538d1486af 0x8d41b246019772))) (q (q (w 0x9440098009001e 0x11f446a4a97994e 0x180645f860105fa 0x167c46a8d8f0bd5) (w 0x6e430d847d02d6 0x1ad435c88e111de 0x1cdc175808307a2 0x22fc3de8a970c02)) (q (w 0xd9c0e984d906ae 0x18061538b2a86af 0x1ae61da82b90361 0x1ad447081b902d6) (w 0x1cdc175808307a2 0xd5c3dd8c8f0c02 0x1806114836703a6 0x2f2c5dcc1850d71)))) (q (q (q (w 0x1562300c2290c02 0x15343004d159b06 0xdf41c381530292 0x8a2300c1c300fe) (w 0x1d2c54b854d1772 0x1fc1c3837d0c02 0x1fe0e1814902a6 0xf320e1c0950f85)) (q (w 0x1ad453685590336 0x1a9c49b865d0de6 0x18061b78b108337 0x273c5dcc62d0f2d) (w 0x321c5888c7905ca 0x29743bd84d90c7e 0x2352300c4d90c02 0x167c2f082e50bd6))) (q (q (w 0x23bc35a861b07a2 0x17860db867511c2 0x66c1a8831f11da 0x1ef41b7819b8226) (w 0x1804476c8250f3e 0x8446c0860189b2 0x360e0e9807f040a 0x21546c3c62d1099)) (q (w 0x4340b786529b1f 0x36760dd81b90222 0x19ec2a588110122 0xb9c1b986f7047a) (w 0x273c52e855905d2 0x1f0440687830a5a 0x5ca6cfc4d9102e 0x36c6d0c64d0cd6))))) (q (q (q (q (w 0x1df412b80891b47 0xd440dd81b70f12 0x321c31f8a5d19f6 0x13646cf836f0226) (w 0x1dec1b78a5c9b3f 0x369626c8d9f0f46 0x23b61d084d911da 0x2bb4536816d1acd)) (q (w 0xda437b8b250cf6 0x14b44e78a5d0ab2 0x2bb40488d8c9b4f 0x190431586049b1b) (w 0x195c3628717088e 0xb9c1b58369164a 0x1ad41e78a350c0b 0x363433988e10e52))) (q (q (w 0xf146d384d709a6 0x1e7441187bb0a5a 0x21c445c87ed11b6 0x363c6c1873711da) (w 0x1fc102821103a6 0x360e0c983b68e2f 0xb7c12f82fb194e 0x36a6155809505c6)) (q (w 0x1b326d5c7950dda 0x2eaa6d6cabd189e 0x2b541d9832d17ce 0xd841d682de9b5f) (w 0x6dc0dc810100fa 0x64c65c4db182d6 0x36b412f8daf1b62 0xb9437b867b0c56)))) (q (q (q (w 0x36ac29689cf0ab2 0x24ca65cc68d1336 0x136465c88bf1b52 0x2a4265cc68d1336) (w 0xedc4708a918202 0xf3c65386b506c2 0xb7c12f82e505f6 0xf14155809505c6)) (q (w 0x236c3ce87bb0dea 0x266c3468cb91176 0x32e6315879a9177 0x244c1674da9865a) (w 0x94c080829d0376 0x244e1af8361076e 0x152c3c680911b52 0x330c65c4dab8e6e))) (q (q (w 0x1dec6d581930dda 0x232a6d5c8bb1336 0x36be1d98dad865a 0x22d443686531649) (w 0x4341b0832d0fd2 0x6dc044808d0202 0x330c36340898372 0x5ac04487b90326)) (q (w 0x19ec315862d1b5e 0x29742ac83730dee 0x266c6d5852d139e 0x22626c88bb0e6e) (w 0x17a43f4c2bb0769 0x233a45acca710db 0x36c646c8dab8c62 0x2444898db3865a)))))) (q (q (q (q (q (w 0x22ec39b854b1116 0x36c245dc0890f7a 0x22ec0c989331986 0x235a044c99b0112) (w 0x236c40088bb8c56 0x74c10882050112 0x36de0c982349b6b 0x22ec4398abd1986)) (q (w 0x74c04488db1b6a 0x36d64cd82050422 0xeca6dcc32d10a1 0x19ec6dc83611522) (w 0x14b426c85590dee 0x2a4642988550f0e 0x74c38b8db50f4e 0x1c5e03f82050422))) (q (q (w 0x1e0c3c0891918f1 0x321c31f83a11b4a 0xd9c26c8a5d0ef6 0x29746d483b28c7f) (w 0xf3431c86188f03 0x1bdc37886bf11de 0x11bc6954da586ce 0x15642a5878d0116)) (q (w 0x6e4088810d1b4a 0x18fc3c0816b036e 0x1e243c9877d0ef6 0x13641b38a5d190e) (w 0xd9c0cd463f9b1e 0x66e3cf885509b2 0x11c446a830f10d9 0x201a3c0c54b1116)))) (q (q (q (w 0x1f411e8d67135a 0x186c1df82e5050a 0x23bc1e683d10372 0x1bdc37886bf0cf6) (w 0xabc3f888bd10ea 0x167c3d081b88de3 0x195418785eb0116 0x11bc23886cb11aa)) (q (w 0x149c295854b1116 0x44408686f10ab2 0x2a5c3c0816b0bc2 0x66c412838706fa) (w 0x22fc3f8879f0f7a 0x18fc43a88bd10aa 0x1c320cdc36709b2 0x208c6c6891918f2))) (q (q (w 0x17864298367096a 0x434224804f0d85 0x6dc0dc819f0222 0x22ec19683b302d6) (w 0x238449b866f0bc2 0x1ad435b84d709a6 0x28d429683c514ba 0x214c46d879d0f76)) (q (w 0x66c43888b90fda 0x81438b83670292 0x13e0e9807f0422 0x1fe455862d1145) (w 0x1fa2f0c0831325 0x16d440f404f809e 0x19b436e463f9652 0x19b606e848302e6))))) (q (q (q (q (w 0x12f236ecd950e75 0xd521efc3df07c2 0x1a2c3268321045a 0x37400f81730cd6) (w 0x2e4c1ef84bb00a2 0x44c1b48aed14da 0x1aa436f83cd103a 0x156437b86ef0d7e)) (q (w 0xb8439b464d8742 0xb9403e8253058a 0x8c406d869c858b 0x1cdc62c8cda81b7) (w 0x1b5c23f80830463 0x171c22c84470d32 0x1adc39486410ade 0xd5411682c5079e))) (q (q (w 0xe841b5836901b6 0x116600f805100fa 0x33ec1a8822d1b45 0xf7c25e801f08b2) (w 0x19b408989370dbe 0x1d4222cc3a100a2 0x2f42ef85c30bd2 0x1c9c1e7864105ca)) (q (w 0x2bb453684590d6a 0x189c31485ff0dba 0x193426884d709a6 0x1d1222cc62b0c5a) (w 0x1d0406d854b011e 0xb141b480bd06aa 0x1afc35483cf079a 0x1440898b930dce)))) (q (q (q (w 0x11fe2a58b8e811f 0x23c26886290462 0x29b403e80510cda 0xe8422c852515da) (w 0x23e316881d0c56 0x120c00082f10e9d 0x107469289590db2 0x2e4c25d85290a4a)) (q (w 0x22b408983df0ab2 0x177c22385ca8003 0x200a118c641056a 0x18b400042b59876) (w 0x16d45ef40018c56 0x1bbc00084d10c52 0x19d447086e10d6a 0x266409b808f0c5a))) (q (q (w 0x11fc17588e28003 0xed415387370e9e 0x18b40cb81130002 0x147a000c3b30dba) (w 0x189c02f84fd0926 0xca41a383270362 0x270202fc24b01f2 0x16d42f187510a96)) (q (w 0xf2c26886290b3e 0x196c37783510ab2 0x19d433b88e10cb2 0x2142a58882811f) (w 0x23c57642f18e9e 0x2bb2047c6dd0226 0x1d3c40e82eb1ad6 0x23c09b82a70e6e))))))) (q (q (q (q (q (q (w 0x18ec1da829d05e2 0x18b402f80010c7a 0xecc18f8999096a 0x23842688b4680bf) (w 0x8440e9805e88b3 0x170e0c2804f03fa 0x170c2e3cc510e65 0x29b22e1c21103fa)) (q (w 0x1e22e5c113149a 0xae402e813707f6 0x6141d983b50362 0x170c1c8839902a6) (w 0xf1a03cc211009e 0x84461541538d62 0x1ae4653407980f2 0x52c0aa8363051a))) (q (q (w 0xe2c4cc86270c4a 0x98c35c800882ab 0xed402e81b0878f 0xfcc07d83c70472) (w 0x266419181551992 0x6141d9838b1336 0x238a03cc079009e 0x182407141558106)) (q (w 0x369a0d8c62702ca 0x207443388ad0fc2 0xf1e268862d0f2e 0x18b440e89791181) (w 0xfee0db86750cb2 0x17cc08080330b3a 0x1cdc1e386270362 0x170e01c831f197a)))) (q (q (q (w 0xf1c39b82fb1421 0x4dc2e180310362 0xcd41d6899902d6 0xc601c800b01d6) (w 0x6c457d810107f5 0xda459243c7863e 0x1e0c36289cb079e 0x149431e87930efa)) (q (w 0x12ec2ac841d0a5a 0xf8437086b50dde 0x6dc328867511c2 0xf84089881c87c3) (w 0x134456384430c5a 0xc46128737078e 0xeb418f899902d6 0xe400580eb066a))) (q (q (w 0x245c31688688063 0xc607583350062 0xf1e316862b1195 0x64c018c0310652) (w 0x6fc03c822903a6 0x11c446443e1809e 0xadc2e683fb9106 0x18ec5d487988a4b)) (q (w 0x15bc11845c3878a 0x170c1e785df8c82 0xa4c2da8c290e6e 0x134c31481650b3e) (w 0xf7c2ac84d109ae 0x1b8432d86b50dde 0x19d433b88e10e52 0x18b40898a6d0ce6))))) (q (q (q (q (w 0x207c31f85ea82cb 0x20722e1c2e505da 0x2664292800902ca 0x26ea0b2c62d0072) (w 0x14b43cb45258802 0x3fc1f5862d02ca 0x17ec11d85ff0c12 0x144c0c883c70bfa)) (q (w 0x5ac1d880670a96 0x144c56e83c682cb 0x13c0e983e102ca 0xf860df80790452) (w 0x11c4268872d0c51 0xcc0d8463f8ab2 0x17cc2cb859d0c3a 0x1894238872c8363))) (q (q (w 0x1cdc12c88c70362 0xeb41aa8253197a 0xa020d8c039063e 0x11bc23684d30802) (w 0x184c2ac84710c7e 0x1cda140c8bd10ea 0x1cb22cbc2a705da 0x155c25d84710802)) (q (w 0x99c3f945578c52 0x31f446a859b0bda 0x2b1c25d847107fe 0xa042ab84d10c3a) (w 0x6c42fe85fb0aca 0x1964089899915ba 0x1bbc33a86fd0dc2 0x222c0b58a6d11c2)))) (q (q (q (w 0x6c64998db10016 0x152c0c985130322 0x13c0e983e1104a 0x99e0df80790452) (w 0x17341d885970f31 0xfac651860905ca 0x17f42fd8a3507a2 0x172c470831f0d6a)) (q (w 0x2832140c98d14da 0x6e40cf810d0116 0x1adc470866f036e 0x6426b84d30d6a) (w 0x14b41e28a5d146a 0x20343c187c31022 0xa041f0c8170f82 0x152c0c985130322))) (q (q (w 0x28d465c428182d6 0xf8453688e10d6a 0xa042a581930322 0x30dc463428182d6) (w 0x1cdc176825911aa 0xb941d882a70576 0x196435a8cfb07a2 0x172c33a88e1063e)) (q (w 0xa0441287f314da 0x99c1b383910732 0x1e40b5804f03a6 0x29ba133c1bf199a) (w 0x2b74313848109a2 0xb1453343e18c16 0x13442ac89670dee 0xc7c1a38627058b)))))) (q (q (q (q (q (w 0x2445f387368aaf 0x19dc1e58a068b2f 0x134c2b882308b3b 0xf3c2ac846f08da) (w 0x238439486b50dde 0x15c42ef42318ce6 0x156422484d709a6 0x1bbc0cf83df079e)) (q (w 0x19bc39486e10d6a 0x29b4339867511c2 0x177a0cfc3c50226 0x135c26986270bfe) (w 0xf7c1e7855909a2 0x1ca437086b50dde 0x1126339867511c2 0x1cdc2b8c0911105))) (q (q (w 0x316455845df97ce 0x147c2ef8137076a 0x266431386290bea 0xb1403e83b30a96) (w 0x2ee41e2844915da 0xf841d9831f0c5a 0x2ee2162c3c70226 0x99c0e982c50a5a)) (q (w 0x6ea1e3c04f00f2 0xf1c58845df8892 0x1ad451a8bb8878f 0xc7c0898351126e) (w 0xd9c1d98b110bdb 0x99c03c81d3078e 0x19062a6877a878f 0x30b2326c5b70c51)))) (q (q (q (w 0xf1c03c8d85040a 0x19462968640878f 0x1ef42a9820518dd 0x2e842cb80808cd7) (w 0x28cc2ce8aec8103 0x30822cec1130122 0xaac3f989330602 0xcc42ce8807054e)) (q (w 0x233c14e863111b2 0xbda345c31f076a 0xd5431f847104b2 0x19d447086590dde) (w 0x19f457688e30d2e 0x1fc445e82af0b2e 0x308449942f78226 0x233c31888d90662))) (q (q (w 0x298231fc2ab0602 0x235447085b50dde 0x1cdc048847115da 0xbdc3f983b50c7e) (w 0x1a2c4e5836b06d2 0x2ec08983b3063e 0x189c22c8aec8177 0xbde08983470aae)) (q (w 0x222c05d83e11b61 0x238a05dc1130a96 0x18fc39b8091164a 0x8f415787f3076a) (w 0x1a2c4e5836b06d2 0x1fc445e83b3063e 0xca46d843e18226 0x11bc36283e10766))))) (q (q (q (q (w 0x149c295854b1116 0x1e7c45e88750176 0x1fcc18f808087c3 0xd9c1c883990766) (w 0x74c0da822907c2 0x1e413383c7104a 0x99e1e3866b009e 0x12cc11c8039198d)) (q (w 0x266c3138cc907e6 0x15416743c78716 0x330c376445984a6 0x14b422444b38f36) (w 0x40409086c7036e 0x12cc1e28dad06c2 0x74c0b581bf0326 0x18ac316838b1336))) (q (q (w 0x12ce316862b1b5e 0x24ca187c30f0b99 0x266c1b081210326 0x12cc6d984b30716) (w 0x155c4008db08aaf 0x13c03c82670966 0x84454d873e809f 0x1cfc2a98bd280f3)) (q (w 0x2f2a03cc0790452 0x13c6c742678b2e 0x155e05682e2809f 0x5522cbc6591a7d) (w 0x13c03f415585d6 0x165e2cb8674809f 0x12e231fc07d15d9 0x1aac268864701ba)))) (q (q (q (w 0xce41a383790c4e 0x9f400e82e1175a 0x1f40288253045a 0x29b41aa835107be) (w 0xc7c1e4811315da 0x166a00ec9990c26 0x31544e143478e5a 0x19ae26c85588c8f)) (q (w 0x1564345c4d90ea9 0x14b463746979a2a 0x1a7634b869998e2 0x30642d48c7b1101) (w 0x1ac62ac84d1159a 0x1ac435bc52d18e1 0x1964377835504b2 0x44c576867511c2))) (q (q (w 0x1ae618f847f0dba 0x353456685b5026d 0x1b5e2ac8c1909a2 0x1aa436f801d0db9) (w 0x7637b86ef0cf6 0x313400e86b70dad 0x2ddc09f86b90e6e 0x152c63783970c26)) (q (w 0x27dc2008ce4803b 0x167c2da829d0b06 0x9645668627059e 0x15643588c1909a2) (w 0x238437e86910dde 0xe5c57686750cee 0xe5c4b0847f0dba 0xe5c4b88c1888ff)))))))) (q (q (q (q (q (q (q (w 0x1ac61788aec8b07 0x1a6423f85830e6d 0x84c0e9801d0a96 0x8742e38207043a) (w 0x74c358401d840e 0x222a23fc62d0dba 0x11fc41287571b12 0x152c34e86f70cf6)) (q (w 0x84c00e85c703a6 0xf5a00ec207043a 0x30c4007447f9976 0x221c23987528b07) (w 0x31bc196854b0c56 0x7410e85c78a96 0x1b32358c04f0d33 0x1ae649986b78c56))) (q (q (w 0x2a2c33c828d0b06 0x25840a58121159a 0x2664358836106be 0x13c00e83831336) (w 0x32ac1558c828b07 0x5ac39b83b7132a 0x6ec0db807d171e 0xd7c34e86f70cf6)) (q (w 0x152c1b0810112c2 0x160c2e383610242 0x81c10e821303a6 0x13c00e83831336) (w 0x171e19186468b07 0xecc1d881211641 0x1ccc1eb85c706c2 0x81c10e85830f52)))) (q (q (q (w 0x13c00e83831336 0x11f426c88d2803b 0x7403f404f8ab2 0x160e5a588aa803b) (w 0x19742e3caed1039 0xbac16586930c5a 0xa7415387370106 0x431d808e8c8f)) (q (w 0xbc44cc831f026e 0x152c5f140018c5a 0x191c31580010652 0x18b43a740018a46) (w 0x30ac000c001011f 0x6841da81d300f2 0x1a8231dc01d0452 0x236c08984d906de))) (q (q (w 0x3452323c855104a 0x19ec2e346a18a96 0x18b417886a10dee 0x148c18f863b0c8e) (w 0x18ec54981d3003a 0xaac130870a85e3 0x2f9c09b83b50602 0x2ee41e285df00fa)) (q (w 0x18b44cc83290662 0x18ac31688cb0226 0xf142b885de8b8f 0x18b42a585231772) (w 0x148c2e387370226 0x15c6316884d0a1a 0x8440e9862d103a 0x20922e3c01d05e2))))) (q (q (q (q (w 0x74c2e388550176 0x74178850d0a46 0x367c30087368177 0x191c6c08d8f0742) (w 0x74c17882110176 0x333418f801d0a46 0x1ee431587bc8177 0x171e28683b285e3)) (q (w 0x2ee00e854d0176 0xa9c15d85e91005 0xb9405e874b026e 0xd4449b86b507a2) (w 0x2f618f81131742 0x177e40e862d1049 0x1e40d083b5017a 0x742a681d30452))) (q (q (w 0x2ec1cc839106ce 0x2e84133884280f3 0x2f6588831f0bda 0x2f441280810fe5) (w 0x1e4108854b0a1a 0xd9c00e81d3063e 0x171c05d83990722 0x20c3454079803a)) (q (w 0xb8437987370ab2 0x2e841a8807d0d4e 0x2c7c1e840818226 0x1bdc39b86bf17a2) (w 0x1cec4a785591b26 0x12d410880811016 0x742a6852303a6 0xa3c5ec831f06ce)))) (q (q (q (w 0x1e41a1839b052e 0x66c6c040818176 0x15340e980810452 0x333403c80bb0292) (w 0x1e600e854d0b8e 0x2132040c4af1991 0x366c3168083170a 0x36c405dc5590dee)) (q (w 0x329c15b82a70e6e 0x13440a58363051a 0xe2c5bb86270c4a 0xcb429181d30c26) (w 0xed410880790102 0x1d52040c01d0342 0x2ec133c4d91b22 0x2ee15b82a70e6e))) (q (q (w 0x366214bc4d910b1 0x1e42a681d310b2 0x99e10882670422 0xa5e3ab829711b5) (w 0x1e42a681d304ce 0xcb445d42678422 0x156460189068c03 0x74c30084d906ae)) (q (w 0x844191854d0a46 0xe1c0a48367003a 0x1e4040832d04ce 0xd5c46d46019b0e) (w 0xe1c30088550eae 0x84404082670292 0x20603c83230a9a 0x36c403c84b310a1)))))) (q (q (q (q (q (w 0x99e0408079065a 0x1e40e98db51521 0x99c2a680810452 0x12ce45d88da86af) (w 0xd5c0a486018336 0x8a403c832d03a6 0x171c133854d0102 0x261c03c4081803a)) (q (w 0x742e380810a9a 0x7428683b30d32 0x4244e5401d80fe 0xbec16f407986da) (w 0x11c44454081854e 0x2c743af422991aa 0x276c3b14267936e 0x4243ad4357936e))) (q (q (w 0x1dd22e3c4b519d2 0x7c6d0463b8c56 0x12e425d80dd00a2 0x19ec36f8a2b0376) (w 0x191e08386f70dde 0x41c345c0910375 0x18ee31d87788d33 0x1a86128800f19bd)) (q (w 0x1afc16383671339 0x18c444346b185d6 0x1c941d846cd9106 0x1b6631888d08daf) (w 0x22dc67946f19192 0xadc2f48c188e1b 0xdbc39d4717876a 0xcb437847258eaa)))) (q (q (q (w 0x1d4611a835e8e4f 0x1ae23a9c009001e 0x244a3bec23b145a 0x190c00e47818122) (w 0x1e4e6b9889c8f13 0x17a23c4c7890a92 0x173444b47a19ae2 0x1fa438b480d85da)) (q (w 0x21462a4888c8e2f 0x5ac44b87e90f41 0x1ad447081b908e2 0x1eb43c78091146a) (w 0x190c4228879113a 0xf1446a47a18496 0x1a841db47e98f32 0x152460b4859826e))) (q (q (w 0x1f5c3058d7890e3 0x189c23888970b6a 0x154152460b8c52 0x96416781b90c5a) (w 0x224c343865f0cf6 0xbb41738b230dee 0x273c2ac836905ca 0x223c30584d114ba)) (q (w 0x24444e852d0faa 0x182c1c88d5a8c17 0x21e440987ad0f1e 0x182e1d08549108a) (w 0x5bc087846d0d85 0x23840dc81bb02da 0x297435a84e109c6 0x252c3c78091146a))))) (q (q (q (q (w 0x204c44e87ad1136 0x223c3ea884510f2 0x198435a410f90b6 0xab41da44e187a2) (w 0x14ac29386ca89c7 0x2252330c46f0a4f 0x552440c8990c62 0x20c4443c3bd0226)) (q (w 0x224e45588150e92 0x226633b83a5140d 0x222a44dc62f1061 0x20444168745110e) (w 0x35f41d28154910f 0x19dc31786910eae 0x6d45c7811315da 0x22ee317882482ab))) (q (q (w 0x224c4438bbd02aa 0x1ad42e441559a9e 0x6ec31688e10892 0x44c048852d078a) (w 0x20b43d2883f0f0a 0x18bc44545c99012 0x224e31a88ce910f 0x17262e489078c5e)) (q (w 0x17c2489c54d0f45 0x18645c985f181be 0xb9c17488ef0dc2 0x2bb44c58ba10cea) (w 0x20f404884d906de 0x213248cc113105a 0x20da413c8270c6a 0x19842ac494b8c5a)))) (q (q (q (w 0x198632e86f30fc6 0xefc1e0827d0d59 0x1af41e783d1059a 0x252c41f49678d26) (w 0x24444347898f12 0x1fca1ddc3bb158a 0x1e224a5c5b516a2 0xeac6ab4789920e)) (q (w 0xeae1e788e70d6a 0x15624b8c67b1b39 0x25c437b48f991f2 0xe9c0dc49718ab2) (w 0x18d43a748999132 0x265631a879692f3 0x1eaa4d6c6351199 0xd9c1b149b78a9a))) (q (q (w 0x26ee16683d104a6 0x19dc47086910d6a 0x270e2d486289383 0x2b12356c8170d59) (w 0x20c175881783ce 0xfac1f2859493b7 0x281e19486d68b2b 0x6a43138453158d)) (q (w 0x3e41c88a9d035a 0x283603a80c888a7 0x220a526c63d1b15 0xeca52ec88b0c5a) (w 0x67c0b582c50ae2 0x79c321836706d2 0x18b4315852d0c26 0x15c62a58a5c858b))))))) (q (q (q (q (q (q (w 0x35e2530c2a90769 0x329c5354a67865a 0x2a460c08d2e9517 0x322549c073035d) (w 0x233254dc06d012e 0x2a7632188950112 0x59c0af84ad01c5 0x1cc15b80c681c7)) (q (w 0x98c63f8009076a 0x1f4a256cad50072 0x3062558c1930322 0xadc0d785370b9a) (w 0x114c00483b50572 0x26640c286430016 0x2b362398016958b 0x306258ec1131049))) (q (q (w 0x17c58e4b1f88ae 0x14141728abf11c6 0x2c7c2da86290bd6 0x1cdc04881b50c86) (w 0x17e0f38999030a 0xa74282c59d0db9 0x17c1d983b5063e 0x79c22b8737158a)) (q (w 0x2c763c481850016 0x2c7e1da82b90351 0x61456680f51822 0x6bc0008824968f) (w 0xc7c14e805d0b3a 0x3c02f83b3076a 0x2d1c008845314c2 0x190c4cc8c15163a)))) (q (q (q (w 0x61439b81e70f12 0x1c5a000c1b50ae2 0x321a02fc1850c86 0x1cec3ab8aed06de) (w 0x79c0da84d91b26 0x1c5e60a80911802 0x62b887370002 0x2c760898d0b0e95)) (q (w 0x1cdc02f8b290012 0x17c6084b4783ce 0x61422b8acd01ea 0x2ca458e800e80bf) (w 0x30545a3805f14c2 0x1cdc22b81e70732 0x1c5c0c289ab06ce 0x15c439b87890002))) (q (q (w 0xed415b80d08003 0x61401c800900e6 0x18b4385405f9332 0x3d458ec9330e2f) (w 0x21645a3cb1f14c2 0x2d2e4cc818500be 0x148c3e1859d05ed 0x4400a831f053a)) (q (w 0xecc1da81ad0016 0x79c32180f908a6 0x16d446142f79332 0x94c12c829b0b62) (w 0x16744ff82ce8b3b 0x1a4448782e505da 0x2bb433a86770cb2 0x170a2cec1e70226))))) (q (q (q (q (w 0xf0c35645c38c86 0xa7427088e7067e 0x1ab63e081e7076a 0x23840dc80551b41) (w 0x1ab23e0c10d0d6a 0x170e41286130b86 0x238c1e781110f81 0x170a356c1e711ce)) (q (w 0x91413c80410b3a 0x24409f82f71696 0x3d412042f7830a 0x1f5c02f8b1f14c2) (w 0x26640c2885d08a6 0xbb461d889680bf 0x138a229c64305ca 0x3d449744e3800a))) (q (q (w 0x404085815f009a 0x1a4c327865d0376 0xda447382cb0786 0x79c1da84e1053a) (w 0x138c3ea888f10b6 0x91413c804108a6 0xbdc409889d00be 0x17e0c287370122)) (q (w 0xbb42e68ba1103d 0x138407d831f056e 0x93458f83b3076a 0x22da17bc1e70c86) (w 0x2e8418f862b0bf2 0x2ca43f980090af2 0x79c00582f71946 0x2a5459442f78122)))) (q (q (q (w 0x2440f382f7168e 0x3ec15b880c85ef 0x1f5c58f83b509c2 0xe6417b889110ba) (w 0x190c02f83671356 0x61439b809103ce 0x18f431c871c80bf 0x15c67c42f78796)) (q (w 0x6ec12e80d71b42 0x19ec36882cf0372 0x156437b86ef0cbe 0x2c945918d250d06) (w 0x23c212ec09103ce 0x8c21e1c3730c06 0x2c94315862d1a4a 0xda445c87ed11b6))) (q (q (w 0x1ad41ef83cd06de 0x238c33a88e10dc2 0x79c0898aed08de 0x15448442318122) (w 0x1a1c2ac82a50dee 0x2c94591825d1a4a 0x976173809103ce 0x243c18f83cb1741)) (q (w 0x8c433b86910766 0xa9604881e715da 0x974692811111f1 0x97604881e7164a) (w 0x61439b82a50bbd 0x1e24000879300be 0x298435c40018ae2 0x2ddc0c28ac5194e)))))) (q (q (q (q (q (w 0xcb41c5899b0c26 0x1cd4553801680bf 0x11cc06b81110e82 0x1aac32e81b90376) (w 0xb2c19f83770d26 0x2440f384e111ce 0xb9415a42a5869a 0x9e413182a5854a)) (q (w 0x190c1da829d00be 0x266c3098457027e 0x1cdc0c2838b0f02 0x31a02fcc1503ce) (w 0xadc1e380b902b2 0x329c0398b1f14c2 0x184c5bb84ad076a 0x33e436442b58716))) (q (q (w 0x5cc665804d00ae 0x6ec33480d70202 0xddc32e86ab0372 0x138436a8693067e) (w 0x79c16388e70596 0x2ddc1a680910742 0xf1c2da8b0a80af 0xb94176899f0dd6)) (q (w 0x4fc1da829d00ae 0x1e04196899b0c26 0x9e412281e70716 0x24440b40578082) (w 0x1b403180c882e7 0x1041da8057125e 0x1e0402f84ad056a 0x184c1c58b771336)))) (q (q (q (w 0x1cdc22b81e7036a 0x15e0c28ad5032e 0xc6426c88570e95 0x79c3218c8f194e) (w 0x2ea02fc18515aa 0xa5c02f82b91a42 0x79c0da87890c86 0x17e0c283b3076a)) (q (w 0xbac05dcd970ead 0xcb402f836709c2 0x6140f387370766 0x366a02fc7370122) (w 0xad632182e505d6 0x5cc37b863d0d2d 0xe1c14b82b5058e 0x79c0da864300be))) (q (q (w 0x305439b809108ae 0x15c43c4800100ae 0x18f433588d680bf 0xb1c0b986f70c56) (w 0x1c5a14bc09103ce 0x266c1268a61095a 0x329c2f388b2856b 0xa5c17282ed056a)) (q (w 0x79c3c0832d0c86 0x12b45308932856b 0x266c56a88bf0fe6 0x55c06842b5856a) (w 0xc660398b1f058f 0xc6618c862b1755 0xc643f9886d11a9 0xcb419582e505da))))) (q (q (q (q (w 0x79c32183b309c2 0xad41b38ad50122 0x1ada15ac737030a 0x36c414b82e5133e) (w 0x79c3c0832d076a 0x1041c382631336 0xa5e0c28737056a 0xad60f38a670f01)) (q (w 0x1cc58f82b7058d 0xad41c387d7076a 0x15c02f8297113a 0x1e240c2800115aa) (w 0x1cc2000c5710e6e 0x79c1e783c508e6 0x14b41e2844880af 0x79c39d87310226))) (q (q (w 0x17c175805680bf 0x15e47086b50c5a 0x2440b581b918b6 0x2bb436e405f83ce) (w 0x15e04881e700ae 0x2440f3850511cd 0xa5c1758756852f 0xecc1da831f053a)) (q (w 0x4c67842978e6e 0x17c14b42b58012 0x316a02bc73700ae 0xf344ce8731078a) (w 0x5ac0dc88e10d6a 0x1cea02fc09103ce 0x138418f82eb1742 0xd9c02f81e70766)))) (q (q (q (w 0x305439b809100ae 0x67a02bc0010ae2 0x18b43cd88210a5a 0x59419c8add0c56) (w 0x184c0f386430062 0x6c4412403182d6 0x64c28984570c86 0x64c01881e70322)) (q (w 0x15c00085710a26 0x18b416287968063 0xecc58881e70bda 0x79c32183e080bf) (w 0x4018805f104a 0xaec61b403180ae 0xc7c12c83b1118e 0x20943f98ba119f6))) (q (q (w 0x244417282810fd2 0x196435a83cd07a2 0x5ac0dc867511c2 0xeca02fc1e70c86) (w 0x209205ec1e7017a 0x2441d9831f1742 0xe441cc805f017a 0x2440f3803106ce)) (q (w 0x42b884570e6e 0x126423786048063 0x1bbc0ce83cf0ab2 0x238433787290d6a) (w 0x2440f381b90ce6 0x251a02fc52d078a 0x194c18f81bb04ae 0x5b40b783b30216)))))))))) (q (w 0x8f4327805f02d6 0xabc3d0836b06d2 0x204c3c7860b113a 0xc442d888f0faa) (w 0x79c0da861300ae 0x1cdc2b8809108ae 0x318002 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,304930057332454448473386139701768159240223),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,71939351412820989820739671),(24,2776747707274395035569670606308889148671926303),(29,6494015102006911402119),(34,7822338328240803946633),(39,871584749912597875665628561425),(41,747805852612901954708832616486),(55,6383294111765882896523),(60,26296534923593984359268377),(63,1835104),(64,8781492448434943303822),(68,1520413689654244782451234264100963106795171926325772951584),(71,9664700432),(78,1040453573605990535),(81,788217355763310608),(88,589326561720673477681269047430),(90,927837191354318991),(91,963870386419859607),(93,16241524752),(108,103375628089503363965288518),(109,282270278373146871828672757766),(113,55617192357313042611093640),(123,54710239738186688332193936),(135,337595669013110004594552146977665216536608),(138,5903674262249740066958),(142,716156463526002742),(155,1026919683100868776),(157,127008023109774),(169,2515266397298923014271456770277404),(170,304928561788699913311879393933592369561631),(184,7895909072372517560347),(185,3732416482445651811172275261399071),(205,1520413689654300538397951300709024736804150328498789736480),(225,55012581810496695578968118),(271,1013431976714248337),(276,131955220775009),(277,80273610948643),(280,5030277768370287083861044227334175),(281,194621209395299),(282,873790146729820294),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(296,107214464712872),(301,10847144907794660253702),(302,3451230433831107143175007117928778748411052616819627829510566401510989852),(304,8781442908838773768327),(305,100616656593031),(307,1116992773347090489),(312,819750800968704134),(313,9187564044322335940742),(314,1035927981128999046),(315,1035927981531652230),(336,11142315338119512449038),(337,2170465435547780508135207559380998),(338,6874941496753278062269267348051711560113807354486641938453985708210380824),(342,95669055742090),(346,8412526040113757683728),(376,16241639454),(379,309521583406453114062399479840),(391,616566986126428274669580034193),(397,594269253716565678909459382412),(400,11289920815357093109778),(409,837769598330101906),(410,1089971177462849682),(411,8929061902373466046630),(418,1884387),(419,616566079173674013383478607974),(423,1445686270402904102),(427,1116998270905163831),(462,9150454355355659141272),(465,18438295717155610491609110),(468,11843075435739241242646),(469,160950341171325654495018606606),(477,34231353307961860518387657599038521375),(481,37783396371375504784531488),(495,188022327369750),(497,125903880405126),(503,14794739153262386675778),(509,131955220627553),(513,12027736546106405347334),(520,1040453573605965959),(522,1035945575865450695),(523,122608969900166),(524,569519521424225367597751271618),(525,71939572769262770939617482),(534,68916963067816319242567830),(544,113263389532298),(550,74962293218733707289518280),(551,133605160050886),(556,11142585547498675355659),(557,12322780866295170981919),(561,113813011087502),(562,1013431976446140569),(573,10588822942266880737311),(575,869297544769151130),(577,1522279351851835410),(578,8191327264458348740758),(579,1121529913046393045),(585,1089988771796639890),(587,931043344219167655751412285492),(593,1089992620221554834),(594,1117026313418735794),(601,16644980856),(627,8412728726839155589314),(628,9187505488733838868674),(629,8412692696941886718105),(633,9187478466036227449016),(636,9187505493132019597506),(637,8412728726838417309849),(644,74961702850856956909060248),(658,108202661326189092844003375),(659,123314123386407213708361757),(669,8412728729037172129949),(683,8781582520427289559175),(691,71937986182620551457398957),(692,134706416484532),(693,16040878255),(696,1826894),(703,999918428583772362),(705,123157584699488),(706,999914579554689163),(714,130857454854339),(715,1292624905967648790),(721,13282160193960348811304),(722,13282196222757367775272),(723,11437373169657520209951),(725,1085498367583789232),(726,1085498367583723689),(732,1117024664621465800),(733,1117024664621465768),(734,1080992019110232232),(735,132507124957387),(739,6715326495140123959319),(740,338955468847125015405084655133942132105248),(741,26296202859679909463449626),(742,616566986126428274669580058797),(743,1085498367651119325),(751,1490998),(752,14508844000472858901004305),(754,16175186149),(755,132507124932784),(760,4316911943906366947368),(768,1520416684180157245441406685377937937849544739061647466528),(771,13724936101522781667380),(774,75264672202539662455619765),(775,136355885252793),(776,136355885252788),(779,1121523314298642585),(797,16241590296),(799,10552181672741024563231),(800,122606015725596),(803,58653970381476050490533055638718873625),(804,1008893738108371040),(805,14499438098204019736582),(806,1121515067961442473),(808,8227950487142316875806),(809,14942159955973048975366),(810,15089733908562725388294),(811,15089887040847405711394),(812,3449143),(813,3481969),(814,3514655),(815,3547439),(816,4783645974150261555607468780998928684235857934),(817,3449113),(818,3514649),(819,3547417),(821,12987052816778924843040),(822,34457485285851971472023562),(823,3416349),(824,58655978580222543880742335894519939086),(828,9187573042176412975271),(829,3547423),(830,14499591230488700059682),(831,14794739135668052885538),(832,3187015),(834,8191142586633432547467),(837,10551893420373096783894),(838,828762948495417479),(840,3481903),(842,106114617548960),(844,86441406191725022686732313),(846,871584748658485019619367772192),(847,3055923),(848,1026919682631098536),(849,86322065752122),(852,3547447),(854,1081704571359873179369896810349960670333861902),(855,3350841),(856,8782746403266620561577615816794126),(857,80273610948709),(860,133050705985670),(861,19647258394225192422604814),(863,3547457),(864,3318109),(865,2028448957264014187361744988487686),(866,14942313105852063088706),(867,711649014735487006),(868,1035908187906162790),(869,15052993570294320398402),(870,16242032718),(873,2744607),(875,102816284000428),(876,133057014005867),(879,3383639),(880,3449175),(882,3514711),(884,307039356319737415769300418588),(885,1080944184179867760),(886,702641815480746012),(888,16242311280),(889,3514721),(890,1116972981198831736),(894,3449191),(895,3481959),(899,2434149150677748454006948261855266),(900,2271889873848535090615370251567138),(901,80273610948714),(902,1089970077414260850),(903,1085473625417785504),(906,69520872399639044158505094),(908,8781686124661679169730),(910,36574286124867380446691360),(911,1085489569880162446),(913,7896026202252887867535),(914,9150404794861318774800),(915,1080966727188504688),(917,14161502355),(918,1121524408642306150),(923,1425454),(924,8855301942176215605295),(936,58639691477385238230941830),(937,4624869765985163605556354891448466),(942,684627416971264024),(958,7748474784703442927750),(959,4464548965583463874585),(960,3793266213132243371076600690114591),(964,123160268906649),(969,1753174),(991,783706608773414958),(993,819735405792378934),(995,837749804301860922),(997,864771402066083904),(998,1950089428668399638),(999,133605831188693),(1001,927821796849270862),(1003,963869287847886934),(1004,1008886590141939808),(1005,16175128798),(1006,15503966415),(1007,1085489569880154254),(1009,8296213655892576140887563882962958),(1011,1013431975707648145),(1012,1080949679992610877),(1013,810743601982406702),(1015,1094475876803010707),(1017,98967590600828),(1018,6715398548333900587023),(1019,11142049619144025038865),(1020,67103315912804819283296390),(1021,7626978365444732549724533231452185),(1022,1121523865061171383),(1023,931039717331005828323848421448),(1024,133603213631642),(1025,1080959577744744497),(1026,1116994424628682904),(1043,12886425664),(1045,6862904954082770862138),(1064,123160268374102),(1068,8412557569709464420506),(1072,136904298913997),(1073,26599578134303431016529945),(1079,8523395679382683443335),(1080,1004415976265752662),(1088,16242098262),(1091,13825065019),(1097,1015867),(1100,18438295681122415426134030),(1101,123157785583712),(1107,16242180192),(1114,4888650042854424037756719785640090),(1117,12214296630),(1122,9150620988537844391975),(1134,136905372827879),(1135,8264925050529462878257),(1136,3383583),(1137,19647258394216945615552526),(1138,1445673074652561430),(1140,9150666047626010296409),(1141,1292568830941724704),(1142,2654092241570833822208637923432732830864891936),(1143,3449209),(1144,36574286084320138514333728),(1145,878304192523100218),(1146,3383599),(1147,2892063),(1149,4464580488031405129753),(1150,8191286701271417012363),(1151,1080950781651984414),(1152,2028448957264014187371642338213922),(1153,127008023109837),(1154,79172421369953),(1155,59),(1157,1071974922706886791),(1158,11142297321521979711530),(1160,11806425149669892284448),(1161,122607760752670),(1162,1008911880251637793),(1163,8965991420966902775942),(1164,337594339379230790282761860818420357136415),(1165,837771247731761298),(1166,1364608281359892494),(1167,11179569179656989171726),(1168,10551974489564368805902),(1169,133605092835482),(1170,8302034753247350628505),(1171,15101296800),(1172,1013431975439237273),(1173,1121520017172856985),(1174,8191322730618527359118),(1175,963850593868234838),(1176,1008892086759727135),(1177,80273610948732),(1178,999920077649854668),(1179,3383607),(1180,19647110851799450076315670),(1181,255035295166715121084143968278),(1182,1544765462205054998),(1183,2810143),(1184,26599578080260235488083990),(1185,3088727),(1186,2547999),(1187,1292563332980850710),(1188,7896026205551691227270),(1189,41377150591096721250920895438914945148),(1190,1040432131183337622),(1191,9150593984536427307062),(1192,9150593972441799458873),(1193,8191286701821508403339),(1194,8191286716664982528139),(1195,869293696008290350),(1196,14315123807345938333762),(1197,8191075032089131950227),(1198,8191196629828960985235),(1199,15973753047),(1200,869297544769192109),(1201,16309330098),(1202,12550815883),(1203,4772522824638343840398824986836989585221943310),(1204,999901932284985486),(1205,121508115734677),(1206,8191196638075298168971),(1207,122060220686486),(1208,551273553167568790195065428607495573839886),(1209,15503990991),(1210,118208238706835),(1211,837768498281513018),(1212,9664159760),(1213,132504104575136),(1214,123708011643033),(1215,123708011634841),(1216,1035945575462789254),(1217,26599578080260235488075790),(1218,120960373612683),(1219,100617327722526),(1220,85769021038653),(1221,19647110820264355939139598),(1222,16309330130),(1223,8781492448984833335435),(1224,968389382498336903),(1225,14508844000472858901004302),(1226,10469466140),(1227,102816619602090),(1228,16711983288),(1229,842274297670213779),(1231,6494024117452704669832),(1232,8191070527389791625366),(1233,8191322730068637335705),(1234,999917878962053270),(1235,12953452601),(1236,8781650092012610896007),(1237,102816753819802),(1238,16643981371),(1239,7121280982050149761170),(1240,16616688737389691836617105506075492358),(1241,1116998267818156087),(1242,1008927826727501980),(1243,122609371562014),(1244,13872496542762075086873),(1245,6491118844266153468700924303376398),(1246,932333094467453063),(1247,11806461178466844147744),(1248,710632896440371629556918124558),(1249,1121528813870317752),(1250,1116999922856960055),(1251,113260436381843),(1252,279794095952431733781381193750),(1253,19647258430258388293386262),(1254,1094496770007195795),(1255,4612122915974116933661),(1256,132504104657065),(1257,14899765402),(1258,1693488158186602552),(1259,1013416029702013078),(1260,8855301948225745174700),(1261,455617246392228427711555821585),(1262,8191327264457946112150),(1263,1013428127551529110),(1264,113812541137055),(1265,999912930287149198),(1266,8412728729038313152706),(1267,999917328870465671),(1268,8412710712439907877058),(1269,8412670174545636294850),(1270,968376735967305887),(1271,106114684543133),(1272,16175055055),(1273,8191322758109539254407),(1274,1013431976714297501),(1275,134702725243050),(1276,1116998273120706712),(1277,1026944424931295426),(1278,13872496542762007986201),(1280,75264635363109006095352008),(1281,1121515066820534441),(1282,1085489569880162502),(1283,1094477525936357548),(1284,12618009843415447429145),(1285,69519986937908557633470598),(1286,7563885732482690171016),(1287,8855306449626147848336),(1288,71938244446040934288015515),(1289,8191075032088930558091),(1290,1094477526070509718),(1291,1094477526070542490),(1292,1080981564085100561),(1293,1013397337668722827),(1294,1094496769738989718),(1295,8191075032088662122631),(1296,601707776203341080061535600794),(1297,1013412731167121555),(1298,12986944727638752886809),(1299,136905573990569),(1300,122059885224090),(1301,10551929440923711389721),(1302,1094498968359362743),(1303,1013431976714576017),(1304,1117026313418997970),(1305,16926990841650492131688462),(1306,11806479192865420607517),(1307,12550815903),(1308,1121528814340202672),(1309,1121528813870375088),(1310,106115221397657),(1311,131406740816032),(1312,5756068777307792465944),(1313,1040449725517127830),(1314,1099011914909311159),(1315,87971601817742),(1316,26599578080273431238426646),(1317,1396214294534086678),(1318,37783396393906147640672288),(1319,16926990841650492131721238),(1320,26599578134303431016497166),(1321,26599578080272879938953242),(1322,5903665248452677296264),(1323,55616491349509745386070151),(1324,1071978770997584011),(1325,1013431976445812881),(1326,1687630),(1327,999917878962176135),(1329,123709958094881),(1330,123709958094937),(1332,123709555335328),(1333,8486331036855090659496),(1334,10551929453568162258970),(1335,29319845722928921511723030),(1336,869295345343209638),(1337,9187550532427432263849),(1338,1121529913046130869),(1339,589329584920792354225089265858),(1340,1121530463808970968),(1341,616555801939071663091001532552),(1342,102816283877533),(1343,8191160601031942029459),(1344,15101296856),(1345,1040450275608510671),(1346,869296444452053046),(1347,8191327264458147258515),(1348,101167352135815),(1349,569521333742904006832356163752),(1350,710650429111635222223405711385),(1351,1013428124329910414),(1352,7896048723000072126550),(1353,8117346603139205382289),(1355,68915671624575129729958038),(1356,999917328870269063),(1357,7637672708777528352904),(1358,185596003967233326430443062538070694255200709986754592),(1359,132504104468625),(1360,1085498367650832529),(1361,1085473625417711761),(1362,7564079388915934544008),(1364,71939609680763667063554182),(1365,215421214094086426220741001247),(1366,111612980838539),(1367,1022624913892845366625987452950),(1368,927844337978490958),(1369,12550815901),(1370,102816082534539),(1371,12618036865563303231567),(1372,15101264032),(1373,123709488177312),(1374,1094477526137757862),(1375,1026942224498704541),(1376,1121528811319910573),(1377,71939646596776408078729384),(1379,9187505488733100589209),(1380,1121502421899804825),(1381,9187568538578664751284),(1382,5387097863744826122319),(1383,1094496770006950035),(1384,842273746773524627),(1385,1121529912375042229),(1386,102816619602074),(1387,1121523865061089449),(1388,132506722295984),(1389,73450582312183234219262006),(1390,1121529911972421813),(1391,12550750367),(1392,87971601793166),(1393,73450729886136926427529384),(1394,932332544577454225),(1395,68916962982239678911193242),(1396,8781690632659353026761),(1397,1288112508703596558),(1398,10551929453568162258958),(1399,136902151168160),(1400,134156727894231),(1401,1121529913046376658),(1402,1040450275608486035),(1403,75264524628591471295561922),(1404,8966117537701803770003),(1405,1121523315305160857),(1406,1892559),(1407,1949903),(1408,8965991420965225054342),(1409,8191178615430451511443),(1410,16926990841650492131713038),(1411,1121523865061171369),(1412,1085498367650832557),(1413,9187568547375093317812),(1414,116009685147786),(1415,927841585306451985),(1417,102816082509963),(1418,6715331001493094449206),(1419,819734304602578998),(1420,16175055023),(1421,819734303528837174),(1422,9799024774),(1424,873792346357121158),(1426,122105197422654854925770786),(1427,999914579554689183),(1428,819754099772031030),(1429,12550750365),(1430,133605831155925),(1431,8781442908838572466311),(1432,130855776895118),(1433,8191345260711358758966),(1434,1013412731167154318),(1435,133603213615274),(1436,869291496448450713),(1437,869287647553724561),(1438,106115020095641),(1439,106114483224721),(1440,133603213394067),(1441,1121529913046163637),(1442,12550750355),(1444,106115020071065),(1446,999912930018713742),(1447,5829873742162616893457),(1449,1080987066475610142),(1450,67103352950434546278785162),(1451,4827785482278861670450123736801302),(1452,8191228169869826711706),(1453,67707778714526292569571424),(1454,873796744135131270),(1455,8966135548799832473746),(1456,1008885488952279119),(1457,133605831139506),(1458,133605831139509),(1459,8966135551548611543186),(1460,71938244391981243870298246),(1461,968376734960574611),(1462,7932816107608877383704),(1463,1040455773166624934),(1464,999887088877944971),(1465,69823878766432928203858114),(1466,6288294749438710112992674367979542),(1467,15369437304),(1468,11031603344631304355874),(1469,132504104665261),(1470,71939609680763667063554191),(1471,599230082293228958457462407307),(1472,963870386017198219),(1473,8486511180284925698087),(1475,1049465171377447046),(1476,1035947225669755014),(1477,8191075032089131860107),(1478,1008919579114479680),(1479,927828394320977935),(1480,1008919575893254240),(1481,12617969311018801094687),(1482,279805581116675472230868787222),(1483,106114214731921),(1484,8191196629828961018006),(1485,7600896314770914394139),(1486,15033909344),(1487,12987070831177165439005),(1488,26296202859679909463449614),(1489,927828392241012766),(1490,1080977170870575134),(1491,1080981572138311766),(1495,564559297937638673671957897362),(1496,837756402579759239),(1497,102816283967647),(1498,87971601784979),(1499,55012618834602977764950150),(1501,131956764057679),(1502,837748702038319162),(1503,7600869300870537027601),(1504,102815747006603),(1505,8781523980229606236330),(1506,8781523980229606236333),(1507,810742502202261534),(1508,711647913545687070),(1509,864790096045736000),(1510,824256600088977543),(1511,1117026313418776754),(1514,1008919579114733632),(1515,7084391984856363483200),(1517,1071958427885191337),(1518,999886538719502471),(1520,65289410570967669760229511),(1522,1117024657036926993),(1523,102816082665626),(1524,102816753819818),(1525,833262149740863630),(1526,8264857502583775559738),(1527,8855094756801476419601),(1528,9003105614084372316335),(1529,8191322730618527391891),(1530,68917073752784360724512928),(1531,1080977169931051024),(1532,999914579822854282),(1533,968374537145409671),(1534,9187505475537685807239),(1535,79171951534159),(1536,1116971880478941263),(1538,8191327246312849276982),(1539,16175194339),(1540,7600878270131204579382),(1541,927825092631789585),(1542,55617118610871343442477204),(1543,7195099482442733838508),(1545,131956429406352),(1548,131955220938849),(1549,113256811995153),(1550,1121502421899878560),(1551,549710667370013839713662861458),(1552,8781442908838773792903),(1553,6494042137350181625991),(1555,1071953480082710663),(1559,123709958062113),(1561,1013431425616298014),(1562,1013431976446140561),(1563,1121528814205984944),(1564,711647912471945246),(1566,1085498367650685097),(1567,12483543070),(1568,999920077649698973),(1569,1013431976714576025),(1570,1121502422369714342),(1571,1117015867252736089),(1572,1008889886528970839),(1573,5829855740962542395422),(1574,106115221545133),(1575,1071953480082833547),(1577,68917073752778312739192985),(1579,9187347845151808798750),(1581,79173159493711),(1582,102816485163155),(1583,7158178969947227742342),(1584,15503966383),(1585,122059884806237),(1586,136902150979737),(1587,8892199938323725557814),(1588,7121262966551994310710),(1589,15100805277),(1590,564568668182836499153134264473),(1591,113259362353249),(1593,1013431976714297489),(1594,1008925627905581208),(1595,136902150955161),(1598,1035941172315086919),(1599,101167351849095),(1600,8191178615430451536019),(1602,7084252339176946802713),(1603,710615365946220198338247458848),(1604,106115221414045),(1605,999912928475013255),(1606,39549157744366023161490262293113553030),(1607,1116991675178483832),(1608,130855776403595),(1609,15503990959),(1610,123709823729818),(1611,102816283811987),(1612,842273747780386990),(1613,9150679559526753444023),(1614,74962366757984531475931303),(1615,68917073748281861346967709),(1616,73450729886136926427553966),(1617,124806650757288),(1618,12550815787),(1619,8412557571359201657000),(1620,564559297457987292910505246854),(1621,58337570707452373950128295),(1622,106115221545129),(1623,136902151102633),(1624,15101190319),(1625,1094496769738989703),(1626,68915671624575679620022440),(1627,1932092074401251350),(1631,68915893003520062491336849),(1632,133603213631658),(1633,1094477526137757831),(1634,1094498966681591986),(1638,1294366),(1639,75264561540083570320007348),(1640,616567288468406001388272124073),(1641,7600770183740147687454),(1642,1013416030842986649),(1643,133605092581515),(1644,810742502202212376),(1645,98967590600810),(1646,824254950418882710),(1648,9150679534237381918888),(1649,73449364818067722708861100),(1650,927840490828922958),(1651,102266662387880),(1652,963870386016215063),(1653,1008905284121591904),(1654,684626314707345437),(1655,1008885483583037465),(1658,255032272593907155633241767950),(1659,1094500068206264470),(1661,11437373169657520111647),(1662,3367548648892260790728930442054176270729756678),(1663,106114684543121),(1664,8191075032088930541703),(1665,11806425149670160719904),(1666,11806208974138932191257),(1667,1121523315305357481),(1668,23878056036510077672480790),(1669,19647110815760756311769105),(1670,1008928918520389655),(1671,16711983320),(1672,8302030247994227081244),(1673,106114617442449),(1675,16644989123),(1676,1094477526070567051),(1677,1099011913835569335),(1678,1076485117055426698),(1679,123708548309145),(1681,1013416029702013070),(1683,4503224818710384533219968612876374),(1684,8191228169869826711709),(1686,932347937874485393),(1688,65288783485255803557019783),(1689,7895909093815544946774),(1690,10551893420373096783898),(1691,8191075032089131884683),(1692,8191228173170173534365),(1693,564568668182714883271296229521),(1694,8191318186330660544543),(1696,106114684526745),(1697,1071953480082833423),(1698,7896075754493575372886),(1699,123709957603485),(1700,1121529912375124149),(1701,136902151151776),(1703,14362820694),(1704,6530926612800183943316),(1705,564568668182832001053346758809),(1706,68917073752787109503582361),(1708,123709823795354),(1710,123708011618457),(1711,75264044999740253321838752),(1712,75264044999740252650471581),(1713,13724936101522781741108),(1714,14757953769650516557876),(1716,7896026205551489368087),(1717,1292559484488859662),(1718,123709823656095),(1719,9150679559526484951190),(1722,1612380482799722566),(1723,86444985328445285539766286),(1725,11142189240628413808657),(1727,16643981419),(1728,2031736),(1729,102816283967627),(1735,1572928),(1744,163425615864559321056148537350),(1749,1015923),(1755,7158178965549248299142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c43ce83c511b5 0x79c0da864311da 0x23b441140578e6e 0x1cdc0f3864300ae) (w 0xc400081b50ae2 0x79c0da8031021e 0x439b857108ae 0x1acc17589668063)) (q (w 0x15e37680170456 0x2a241b1802701c5 0x197402b405f8242 0x79c0b581930372) (w 0x5c1e289da80af 0x9e415240bd8dda 0x266432182a910b2 0xa740f387810646))) (q (q (w 0xd343098057076a 0x24ca02bc7370122 0x4fc39b8057017a 0xe2c02f899b0ae2) (w 0x15e3c480010062 0x266c28981930ef9 0xfc429f851e817b 0x38e1f483f307ce)) (q (w 0x267c1498b0b15ad 0x2664154800f0082 0x38c11c83b50716 0x1e04191832d1336) (w 0x79c1c5805f017a 0x15c439b878900ae 0x2f202bc0310002 0x28d446d40bd80be)))) (q (q (q (w 0x48449940e38f3a 0x38c26c819b190e 0x190c34e80bd06ce 0x1ad40c88193036a) (w 0x5ac0dc88e10dde 0x24422b878903ce 0x19c43ab40bd8e6e 0x79c34e86f70d62)) (q (w 0x2246bf8a9c81c7 0x2440f3864301c6 0x401880570e6e 0x2260da857108ae) (w 0x1a7437b86b10175 0xcb41ac860103ce 0x79c32180890766 0x15c05e87370122))) (q (q (w 0x6d422b80010062 0x20e2000c7930ae2 0x20b2018c8d50c5e 0x42a58057910e) (w 0xe45068a7a8113 0x183431340bb8486 0x2f653d8ac70086 0x2b1a071c0750355)) (q (w 0xac15f816708aa 0x42e01c80c901a2 0xd9c1e882e501a1 0x79c12080390216) (w 0x241c479410b80e6 0x18f441f410f836a 0xb2c1e78559074a 0x3440b382e509a2))))) (q (q (q (q (w 0xc6c05c80390056 0x24422b81e7036a 0x944a441658e6e 0x68c563816302d2) (w 0x2bec1a2416f80ea 0xccc2b485fd1946 0x5543c481648337 0x1bbc35a86770d22)) (q (w 0x2440b581b911c2 0x60c00081e70e6e 0x18a20b2c08908ae 0x67e56383fd0b66) (w 0x2e20cdc19b0c4d 0x34406483150012 0x6cc07d819b02b2 0xe4015815e8173))) (q (q (w 0x2e407c80bb0486 0x2ee2da86288173 0x144c0b780b902c9 0x238435a810f0216) (w 0x1454048816b0372 0x6d40c1817f0a1a 0x2240f3845702aa 0x2e63c487370002)) (q (w 0xf343f983bd12ed 0x2e41b383910732 0x145428687890216 0x5ac0dc88e10d6a) (w 0x60c0bf810f0122 0x22422b81e702aa 0x20d205cc7370002 0xc3c018410b920e)))) (q (q (q (w 0x190c549853708e2 0x2d7c35c410f8216 0x2c1f48011002a 0x11c4018415987d6) (w 0x3ec0b2c19f0063 0x5be0d78075035a 0x5bc29c853702c9 0xe441cc8ce682cb)) (q (w 0x42c05c810f02ca 0x1cdc0f3878902aa 0x4044815908ae 0x3ec02381688173) (w 0x2664563819f07ee 0x266456380bb008f 0x3ec69840bb8716 0x2664563819f008e))) (q (q (w 0x11e05d82630716 0x185c2db813714d5 0x6b205dc38b1332 0x2ec1fe80fb095e) (w 0x2f456386290c4e 0x20b205dc38b1332 0x3ec0d540bd8c5e 0x3e40af410b8a6e)) (q (w 0x55609b8752821f 0x6e412081211381 0x79c0b5818302fe 0x115c0238c1882cb) (w 0x5be317873c808f 0x2440b282eb18b6 0x14e403b81ae8337 0x66e39b80470336)))))) (q (q (q (q (q (w 0x1f1c49983bd13b5 0x2c0088015002e 0x66e39b838b0336 0xb9401c8c7f018d) (w 0x60c0bf81650482 0xa8446440c780e6 0x19dc23886911072 0x59c17281010376)) (q (w 0x67c1fe804301a2 0xe2c4cc81e7158e 0x59603987370122 0x5940cfc539035d) (w 0x2441c580c70216 0x24ca063c0730e6e 0x54085c7c70c5e 0x66a0b2c00b0022))) (q (q (w 0x43a063c165018e 0x98c1b18009004e 0x59402340278242 0x43e11c8750808f) (w 0x5520cdc18302fe 0x6b407c80f5047e 0x11c29c81af00e2 0x266406380270336)) (q (w 0x67a023c38b02ca 0x66c02380bb00ea 0x26640b280c7004e 0x1e2405c80890716) (w 0x152c2e440278002 0x353c0f38737036a 0xcda023c0270002 0x18a431382730c12)))) (q (q (q (w 0x190c12585cd09fa 0x20ea044c38b1332 0x25dc53583250c56 0x2242f585b50b52) (w 0x11c40b9883905ca 0x190c41f8785078a 0x2e61c581650e6e 0x23642f58a3b1295)) (q (w 0x18cc31788d50112 0x2e41dd847105ca 0x190c2a5805702ca 0x17c1c581e70e6e) (w 0x1e2401380470716 0x246440440278002 0xea44e5404783ce 0x23341b783a3079a))) (q (q (w 0x22ec0f381130c6a 0x353c39b854b008e 0x19ec57589ba808f 0x156437b86bf0cbe) (w 0x79c4e786ad0c7a 0x79c17b405f8122 0x14b44b8408989b2 0x2440f3825d164a)) (q (w 0x22431683c305d2 0x11bc26c834d00be 0x20a4419883f03ce 0x1164329405f8f8a) (w 0x404088810d06c6 0x197c33d81b90376 0x20b402f883c8113 0x2e60f3889880bf))))) (q (q (q (q (w 0x2ee39b89ad00bd 0x221c04880b90755 0x1ba205cc1e70e6e 0x1562063c46d0936) (w 0x23bc37786191ac6 0xe9c0dc867511c2 0x22f433f87130c66 0xef41e584d90fe2)) (q (w 0xba417381e70772 0x10043ff41658122 0x14bc24a849b096e 0x1c842ac846d0a4e) (w 0x22438186e70dee 0x2c9433e86570d82 0xbb426c836706e6 0x24423782e905ce))) (q (q (w 0x31c2ac408983ce 0x23c435e86f30cc2 0x11bc26c8089079a 0x219c45681e70122) (w 0x59431a862f0fc2 0x17c05d80b9110e 0x353c01380470a96 0x62a487370002)) (q (w 0x9e0c0817d0fb1 0x26da000c00100fd 0x153466640478a96 0x190c5be40018002) (w 0x7cc0fd873080bf 0x2e631b86188113 0x2ee46a862d1191 0x31e1b784d90c35)))) (q (q (q (w 0x22120b2c3290765 0x22220b9c8830b8a 0x1bb20cdc81106de 0x67e00780090026) (w 0x3c00480130dd5 0x17e4077891a8357 0x32dc35340ef8bee 0x8ae18f83548363)) (q (w 0x1e1a118c5f30c49 0x46c7423d83b6 0x95e0c087ca8003 0x306212ec3111831) (w 0xadc3504263843a 0xa063158daa84e7 0xa04465862d11b1 0xe344bd8ce6852f))) (q (q (w 0x2ef2150c3d90726 0xa9602b8bff0c6a 0xa8615082c5843a 0x4150803100ad) (w 0xb1e1858c188543 0x1cc2174c9ad1079 0x1b5a17bc1db03ca 0x281c189830d026e)) (q (w 0x8741ed430f861a 0xc661ec8000862b 0x2f3c0778579026d 0xe344bd80ef9946) (w 0x463283190726 0x18bc41b4319852e 0xb1418c431b8c5a 0x18b441f42c58002))))))) (q (q (q (q (q (q (w 0x319400043198c6a 0x3be1c680ee8667 0x202219bc9310f79 0x3bc1ec43399176) (w 0x306459d83db0616 0xb1419982970002 0x3be00082c504c6 0x3392162c24f061d)) (q (w 0x4c004800f159a 0x2b241898317058a 0x44bd83971332 0xb1616283da861f) (w 0xe4c199c13719c1 0xdce32185e707ba 0x328c25285e5026d 0xdce32183730626))) (q (q (w 0x44bd82c5061e 0x7410e8870858b 0xa5c00082c50c86 0x18b466d40ef81de) (w 0x33945dd8332858b 0x31941ed8b3d04ba 0xb1c000829701de 0x98c077800107b6)) (q (w 0x33aa077c00101de 0x18d4418425d967a 0xb1e0778b9c84c7 0xdcc67583131591) (w 0x2e42187cb3d12f6 0x2d82199c0011676 0xccc67583db0616 0x459e830f114a)))) (q (q (q (w 0xc3e077887b052e 0xb1c187801d10a1 0x55200ec64301de 0x2a8a077c2510026) (w 0x190c2f24155843a 0xbdc5a78732858f 0xcce10e83d8861f 0xe0c1eb43738706)) (q (w 0x329c64c80ee86ef 0xb1c1bb830d0626 0xa84000801d0706 0xa841b98c188543) (w 0x33aa150c001003a 0xddc1868313196a 0x227c00086351062 0x8745c842c79146))) (q (q (w 0x9721b9c00107ba 0x2d8410e8b3b0616 0x21ec16388a506e6 0x400e83830542) (w 0x235423a87568003 0x75c3c8401d9116 0x5c60b8882e84bb 0x2ac43df8d090d8d)) (q (w 0xecc4b2810104a6 0xa861b0835f1512 0x1d8a000c54b0001 0x1d6a163c1e703c2) (w 0x26aa1b9c1e703f2 0xdec647437782f2 0xf6c1ec830b0622 0xc2c66c43a3842e))))) (q (q (q (q (w 0xe960f281e10e5e 0xe9e0f081db0eb1 0xe9c3ad81ed0ef5 0xf5c18b8226874f) (w 0x22cc0d543a987b2 0xeae23888828357 0xa820b8c1711a69 0xb9465f8361192e)) (q (w 0x139444442a187ae 0xee647484710ece 0xb321ddc217167d 0xef632f867b1aee) (w 0xec21e1c30b19fd 0x7dc3a343c78d42 0x1d2c15a43cb8ed2 0x1d640fb873087c3))) (q (q (w 0x7b40cf43f399da 0xeec399444999b2 0xeec3974453978e 0x152443c445599b2) (w 0x1f5c1dd874688b3 0x11b622c84730a92 0x12663bc86990f79 0x1d843e288290c8d)) (q (w 0x19ec24c862f0f4a 0x2e3c0dd449b8dee 0x1d9c67281070776 0x1bdc33d849b008e) (w 0xe8c3aa449b832e 0xeec05c8c6e8747 0x1a6433a8ce711de 0x11cc22983a308aa)))) (q (q (q (w 0x11b424d855906ce 0xb0c000837b070a 0x15e2a580570aaa 0x2e62aa8549188d) (w 0x11642a481710f59 0x1524699889c82e3 0x5c62a581708747 0xe8c2ac86f70cf6)) (q (w 0x1e9434c876088ab 0x1bdc33d84990c5e 0x1d9c5cd8a2a88db 0x11b4023854b0937) (w 0x2e422a86f70cf6 0x11562aa82c30002 0x14b432886990eb1 0x155416180010932))) (q (q (w 0x12b6296879c88db 0x233c296862f0f09 0x14b444544e18632 0x13842ac44e38f1a) (w 0x405c805708aa 0x15e1c285550586 0x7b40fb84530ef5 0xf6c229c3a50eb6)) (q (w 0x41bd805703a6 0x6ea02bc5550586 0x11cc0b744558106 0x31bc1ec8217017a) (w 0x152c02b83d9042e 0x23542968798817b 0x5be2ac84e308e2 0x2b4c3b086330ee9)))))) (q (q (q (q (q (w 0x40b784d109b6 0x136c66c85550586 0x425a816f188e 0x11620b7c5550586) (w 0xc62a5816f0062 0x19ec1de80910935 0x15541618001174a 0x19ec0b8854b05ca)) (q (w 0x89c18580310dee 0xf5c0e980bd0752 0xb0c000805707b2 0x152c60c40318aaa) (w 0xf5c188831300af 0xc601880bd8702 0x3bc67284730e95 0x5be186818515aa))) (q (q (w 0x5bc18e818508fd 0x15541618001044e 0x138c5dd82a082df 0xc5c1ec82170ab2) (w 0x343c150417187ae 0x5bc0b884d10172 0xc42aa82c30002 0x22720b7c3d707b2)) (q (w 0x5ba0b8c77909b6 0x179c45a416f8a96 0x1d2c54b42a18c86 0xd64150830d177e) (w 0x21c434e81850766 0x15e1c2837b00ae 0x339423883170355 0xa8610b83bb07b6)))) (q (q (q (w 0x235218bc4ad11b5 0x18642cf86371542 0x19d447783170c36 0xe8c271847108da) (w 0x2e42ac80570542 0x155416180010c86 0xe141bd83670062 0x1dc202bc54b02de)) (q (w 0x1a6424c80b98c5a 0x152444089870d9a 0x11620b7c3b3065a 0x6dc0488767020e) (w 0x5bc0b58ccd0372 0x19ec2aa82c30002 0x152c01880570dee 0xe042294031817a))) (q (q (w 0x74c1ec83db06f6 0x155416180010062 0x291431588b68063 0x15e3f98ca30af2) (w 0x307205ec62b0e19 0xf720b7c311042e 0x333a150c311042e 0x91c1448293157a)) (q (w 0xee42ac42898702 0x7dc3ad43178aaa 0x784397431d83ca 0x222a18ec31d0e66) (w 0x5ce2f1847102e6 0xed2018c54d0061 0x7b43ca43a382f2 0x3f21d4c44919b2))))) (q (q (q (q (w 0x3f60d481af0962 0x4d2018c0311b1d 0x29ac1af836104de 0xef65bb81368773) (w 0x260c46a87db18f9 0x784445809108e2 0xc6c18c88ce8893 0x164453a80128633)) (q (w 0x2af457189610772 0x19141c28999065a 0x4d407288008637 0xee61968cc306c2) (w 0x19145718c071935 0x11c405d44538fb6 0x112431683fa88b3 0xf24018845309b6))) (q (q (w 0xac50a44498586 0x8ec137841108db 0x328c68c83b30322 0x112464c84a5068a) (w 0x12d418c831b065a 0xb0c1e48031027e 0x4fc1dc4449852e 0xc642248381096a)) (q (w 0x2dec09b4449852e 0xc946a78af10af2 0xc963ed834514d6 0x148c0db88f7062d) (w 0x17f223fc51902d6 0x126e62284998b22 0x113a118c5870461 0x133a256c7fd0b1a)))) (q (q (q (w 0x16621b1c3630b26 0x12b430e835d0982 0x122c24d823115e2 0x126624c835e86bb) (w 0x14fa23fc47f0a41 0x155460c82170952 0x102c2c78a208937 0x1a449a849b089e)) (q (w 0x2d741ec847f087a 0x4041ae8d170932 0x122c437898d06c6 0xb0c32285dd174e) (w 0x28c224dc3c90062 0x12ac20c44a9965a 0x24d2256c60f07ee 0xfe630783f9095e))) (q (q (w 0x78422483250935 0xb0c1e48031027e 0x122c2568af0864b 0xc43ed83451a9e) (w 0x126e1c28d170792 0x102c034857f0a15 0x33dc26784c90ff2 0xd14197835910de)) (q (w 0x26341fc85f70bf6 0xe1424d8ba70916 0xf240188555064a 0x2e9a192c449027e) (w 0xfe6224832513a2 0x2445c782a11735 0x1bdc33d81bb036e 0x1a428d8523062e)))))))) (q (q (q (q (q (q (q (w 0xd7423f8d1716ba 0x21bc1b184990202 0xe0416186450bba 0xfe41e480310916) (w 0x78409f832513a2 0x12418580ca80d3 0x2ec4113805b00c2 0x248c28c81a1032a)) (q (w 0xf9c4f540498916 0x13cc243804900b7 0x2d8c09b83d9065e 0x1265b2848b131a) (w 0x1f3c227845d0a31 0x1220cac48b165a 0xd140ca8a31070a 0x155424586450fba))) (q (q (w 0xf5c18882268093 0x684577422787b2 0x16c24589230a32 0x65451884f3044e) (w 0x263432287dd068a 0x353c02483810916 0xf24018855500d2 0x3542024c449027e)) (q (w 0x4dc671405b87a6 0x25c234406986f6 0x91c64e8a70832b 0x89e1bd8ce28343) (w 0xe1418d835d14d5 0x2e9a150c645065a 0xecc072823b0262 0x114c2528ca31a32)))) (q (q (q (w 0xc5e1968c990542 0x326c18dc5910689 0xcb41b08a15070a 0x12943ee8344864b) (w 0x191419282a1062e 0xee2150c32d1932 0x9941a28a2d0916 0xcb4150838114e2)) (q (w 0xf2401882c30092 0x1fca024c449027e 0x2b0454540bd817a 0xa5a150c3851332) (w 0xc8c64c40498092 0xfdc2198aca862f 0x29ac1918ccf0b7a 0x91c668432f870a))) (q (q (w 0x1034266435d8702 0x9440048ca886c7 0xb0c2ee43d3801e 0x102e0248c3e87f3) (w 0xec41b080e51641 0x1ea41968cc30766 0xbc6024840b05e2 0x1edc23887dd0f55)) (q (w 0xa861ae82a08893 0x18ac3dc84530891 0x1ef41c283810586 0xbc420583c90062) (w 0xd1464d435d8092 0xd7431587b90893 0x1243de82f1070a 0x18bc3bc40498816))))) (q (q (q (q (w 0x11f43ab42f18ec2 0x1d2c5a482b486bb 0x1d3a15ac1e505ee 0x11f43a542f782aa) (w 0x114e02482f08817 0xe0c0aa85d30549 0xf24018864508a6 0x2324199890482ab)) (q (w 0x55422983830c6a 0x11f4199873c854b 0x114c1c182a51072 0x2e43bc415582aa) (w 0x2c32024c0490173 0x258418b8499001e 0xcb41b08b770c8a 0xa5c132cabd04ca))) (q (q (w 0xc40aa80490706 0x682152c2c30792 0xa341ee814b0ffa 0x2af45718ca106c2) (w 0xe0c15282c3065a 0xf5a146c1550092 0xb0c150832f0512 0xa3425981550706)) (q (w 0x1292144c2a50092 0x2af432283170b22 0xe0c14b828d865a 0xb0c14486130092) (w 0xa861e4803102aa 0x8d42528d191945 0x2af468b81a11932 0x68457142a5865a)))) (q (q (q (w 0xa2430982c3065a 0x55402483830542 0x24741654049852e 0x67e3ca819e82ab) (w 0x2dc2144cc491129 0x4ac50f42a18126 0x345c1208068865f 0x1a61f18381070a)) (q (w 0x1ce2199c5491965 0x47c5b643838586 0x114e2a08d0c87c7 0x16aa1a6c34d0b8d) (w 0x151c639445d8ba2 0x4560fe811488ff 0x34da243c5db0aad 0x1534150449983fe))) (q (q (w 0x126e1f887188543 0x3da256c0e7192d 0xe9416340f78496 0x12c62b68706874b) (w 0x342a259c2111a75 0x274c57344c183c6 0x13862e985e88993 0x291a271c5511259)) (q (w 0x80407b44fd8402 0x14161bd8caa81ef 0xc92285c06516fd 0xcb432283b3037a) (w 0x4ac0928236837b 0xc40de82968a1b 0x145602483190792 0x142c2868239076d)))))) (q (q (q (q (q (w 0x7340e58b030056 0xc6428a818f13a6 0x142e1e480310092 0xa963f78cc30549) (w 0x184c1328ca107b9 0xc4161850b054a 0x145418c80490792 0x330415b83da8063)) (q (w 0xc4285832d044e 0x1a2018c3190a2a 0x11241d9826f030e 0xd8411383851a32) (w 0x4bc14b832d142a 0xc602483190062 0x28da097c2bb0d41 0xadc1564265865a))) (q (q (w 0x11262458a98854b 0x142e018820f114d 0x83c28582651739 0xc445342658062) (w 0x1456018807e8a17 0x1d5a28fccd30f65 0x554177808f811e 0x33041d9829d02d6)) (q (w 0xd1405d8973171e 0xc5c19684a5180e 0x333432282c30632 0x99414b85150446) (w 0x6f41dc426583a6 0xd844b086790296 0x226c1c2832d157a 0xc4132850b1156)))) (q (q (q (w 0xc641c283b8837b 0x6f44bf820f052e 0x12643ec41bd84ca 0xee60ee873084cb) (w 0x1e7a297ca410eb5 0x314a29bc7bd03aa 0xee22abc21f0a66 0x89a1dcc52f03aa)) (q (w 0xc641968cc1056e 0xa5c0de83db07b2 0x89e1ef885a837b 0xf7e44a84df0ee1) (w 0x1eba2b4c3810179 0x976187874904ba 0x326c25285051579 0x191419687370ad6))) (q (q (w 0x22ac26c889c861f 0x6f418783188a0b 0x7543c841bd852e 0xd1418b84a4861f) (w 0x1d3a2b8c297065a 0x265c252457f88ea 0x19141968abd05ae 0x15c41a282971936)) (q (w 0x163e19682968ae3 0xc62285c50b0e6d 0x346403445718ae2 0x4c409484a51946) (w 0xc940d08317051a 0x1a6322832d0bb2 0xc620d0c48b0a31 0x6f42b8829700d2))))) (q (q (q (q (w 0x6f65f787d280d3 0x14bc3bd81e90e65 0x7545e3428d8772 0xa341858cd9033e) (w 0xc962058cea862f 0xf721dcc4711145 0x39462f440b85fe 0xec2297c135002a)) (q (w 0x1a82168c35f05a2 0x329c1684571854e 0xb1c1b987a685a3 0x16760fb873e8b27) (w 0x129455e82d713ed 0xcb42b58bf11936 0x282c50a45ab9a2e 0x8144ae45c3865a))) (q (q (w 0x13260c184c88b8b 0x360a2e3c9e116d1 0x130c23145c98556 0xcac0c883b28b9b) (w 0x1e1c0be82568bcf 0x95e5eb87a703b6 0xed41d9832b046d 0x62c0c0877a8bd3)) (q (w 0x61c0bc86ec8bdb 0x180e0c886ea8c03 0x1474240852314dd 0x16743b146058a42) (w 0x3d4108815e8b3b 0x8f611e87a68c17 0x2b42235c5db08d5 0x8440d4460d8252)))) (q (q (q (w 0x8e411b83b68c2f 0x7cc0f3877a8c57 0x79c363423d847a 0x8f412b817d0c5f) (w 0x18be31787ca8c67 0x17f22f4cb130bd1 0x1cba076c0eb01da 0x2f2a31ec1fb03f2)) (q (w 0x7cc300464783ce 0x18ca12bc2570316 0x1cfa319c23d0302 0x226044878703e2) (w 0x118a327c5d314b1 0x10ec27c46518066 0xb8c14785708ca7 0x145c231457185c2))) (q (q (w 0x19a60c688fc8cc3 0x2be2ed80af0b8d 0x14622e3c2ab076d 0xf942624671887a) (w 0x15d42df467987d2 0x64c28e444d889a 0xf9c329443d887a 0x2d5411d8b6e87cf)) (q (w 0x24d2206c40d15ea 0xbb42f145bf8ce2 0xd361a68d688ca7 0x2d62338c50f08c5) (w 0x7bc3974683831e 0x1a5e0968a1e8d0f 0x1a760f581f50e61 0x1d62355c12715f1))))))) (q (q (q (q (q (q (w 0x46c4de46878d0e 0x1ac615e807a8d5b 0x2dca359c1f5002d 0x2bda35bc44f0cf2) (w 0x62c37546b98bca 0xaac38a4187830e 0x1b060c58a1a8d7b 0x5840b3834901fd)) (q (w 0x1a1e34e868681ff 0x1cc2366c3571015 0x1eda368c1e303b2 0x31bc45546d59792) (w 0x1dac67787ae8dbb 0x79c426431d863a 0x7ec3a247079146 0x1d3a386c87b1086))) (q (q (w 0x1c1c3da471583f6 0x1c6623888d48e2f 0x1e1c3b181d50f4d 0x1cc60ef87588e53) (w 0x1cd642681f90ee1 0x210239cc38f1911 0x414472474b83be 0x1c5445147519a0a)) (q (w 0x1dac0fa87488e2b 0xc4c60e463d8c7a 0x1d866878a008ea7 0x162631185890bed) (w 0x307210dc21b1ac1 0x22aa3bac3951406 0x2d243f9477d88e2 0x7643984781972e)))) (q (q (q (w 0x102e1c9840a8e63 0x1eba39ac7351145 0x8f4423879103b2 0x1e2618482e0847b) (w 0x211a22ec30908b9 0xf422cec63d0b3a 0xc4460e478d84ce 0x1d74360872e8f33)) (q (w 0x1a723cdc1eb03de 0x1d6437685ed1436 0x1dea2f6c1b50f36 0x1a1a34ec75b03d6) (w 0x17b409681cf0132 0x1a722f6cb6b0a86 0x158234ec7290e62 0x76442a472989e2))) (q (q (w 0x96439d47318f3e 0xa9c09b479b8e9a 0x2a1c60f479d8652 0x1e9655a8b008f43) (w 0x1e761da879d0765 0x268a3dcc26d165d 0x1d723e0c1790aa2 0x8dc1d847c78932)) (q (w 0x2ad43d2891702fa 0x1f4e082868a8f4b 0x222a3eac2ab046d 0x8342b0477d8efa) (w 0x1dec0f787328fdb 0x20540f387a28ef7 0x20040338cc08fdf 0x1b46368877a8ff3))))) (q (q (q (q (w 0xd945fd8129046d 0x1dee2da8b068253 0xd36674834d0f45 0x174c20d85e507cd) (w 0x260a20dc54109de 0x24fc25e47fd8122 0x20264fd855a8fff 0x6ea13ac02d04e9)) (q (w 0x14ec2b1480d810a 0x1fb62a387ec9027 0x6ea394c5430e51 0x152c23448179ad6) (w 0x1b0a410c3ff08d3 0x26c2361c49d01a6 0x35c02a802104fa 0x6ec0dc82cd0596))) (q (q (w 0x8619f867b0cbe 0x237415f85d11471 0x5e40ff81ca80ab 0x6e62a7836281af) (w 0xf3a15fc2870961 0x8635f83d10042 0x40c0a080d3036d 0x40e4fd855e81a7)) (q (w 0xb2e2ae896b02c1 0xc821b1cc6d0abd 0x72a258c6070d3e 0xbbc3fb4607840e) (w 0x1fde1018b988d3f 0x346c2b5834b0ae1 0x208e6618571945a 0x8e2414c0950101)))) (q (q (q (w 0xeda243c487014e 0x2fe2195c32b01ca 0x250c4fe482d81d2 0x4b409387ca905f) (w 0x3c0048c8c9063 0xe641c886a0906b 0x99e13386cc8723 0x1b362ea82fd1789)) (q (w 0x204a3a8c1df0ea1 0x1cc068804302ba 0x66e0cd884282bb 0x204e26f81070971) (w 0x32b241dc1df1455 0xb441eb483d8702 0x93c168cc4d107a 0x22346ae8768907b))) (q (q (w 0x7bc0f881e9108a 0x215e2a384b290a3 0x2f7424c85c5125d 0x224442e88570002) (w 0x2f74360892e8b8b 0x22343d685471446 0x353c2a386828d83 0x26aa42bc85d03a6)) (q (w 0x1eb40ea878f030a 0xf641c6876910ae 0x1eb242bc1d31a9e 0x7b40f0878f06ee) (w 0xe343b48857111a 0xdde6a781d307b2 0xf6a42bc07b01a1 0x2cfc1bb87d70622)))))) (q (q (q (q (q (w 0x1b043b4437783a6 0x353c0f581f303b2 0x24ba360c377108a 0x286c06b8099095a) (w 0x1e3c6a78547166a 0x14f407148598d82 0x1eb42a08d3c81c7 0x6141bb884510b2)) (q (w 0x2166360878f1a9e 0x27c0e3811b18bd 0x1da43d685c502f2 0x216444681f903ce) (w 0x353c42286c10f1e 0x27e0e9885d06ee 0x1eb40e981151a4d 0x1e3c6a2800103ca))) (q (q (w 0x1d1c0fd884503e2 0x45604f888d0796 0x18403183b51a9d 0x44ad8115125e) (w 0x1e3c0f287ad1a8a 0x1d1c0fd884503e2 0x74c04f888d0796 0x181c0bc8d4e822b)) (q (w 0x351400081150236 0x794422878f0f5a 0x22340fd81f10796 0x157a08ac09f0e8e) (w 0x65c08a81d31a22 0x71e08a81d30ac2 0xe4c3eb830d1431 0x2d246a08a3d06ef)))) (q (q (q (w 0x1eb443c81e3108a 0x1d1c0e385470a8a 0xdda0e3c115013e 0x1d1c1ed83d91aba) (w 0x74c43c8115013e 0x75c42287ad0d5a 0x74c0e3878f03de 0x2cd20e3c09f0e8e)) (q (w 0xdde2a381791a02 0x353a1e5caef00d1 0x4540ee87ad06ee 0x1da40f4878f03a6) (w 0x71e04f8747038e 0x1eb21bbc1d30795 0x7a40ee878f0746 0xe5c1c7876904e6))) (q (q (w 0x353c04f87471122 0x74c1ed83d9051e 0x25745e0892e8797 0x17166a781c703a6) (w 0x75c3c78a910769 0xe7413985c50f5a 0x71c04f87471122 0xf6414783771a9e)) (q (w 0xf2e1e581d307b6 0x1eb40e580f70271 0x1da43c781dd1522 0xf641e5838d10a2) (w 0x71c04f874703a6 0xed207bc3771a9e 0x28f4548828f04e6 0x2d246a08d4f1122))))) (q (q (q (q (w 0x75c0ee878f0ed2 0x1d1c07b85470f5a 0x3de0e38115013e 0x1e3c3d6854706c5) (w 0x7d40f781e30ed2 0x1d1c08a80f7108a 0x224442e81d3013e 0x3de14780d0813f)) (q (w 0x45615382f91785 0x20e3c0010a0d 0x144c2fe43778a82 0xb721e5c3290766) (w 0x9da13ac2df04ea 0x1aa45ba4277805a 0x151c00042df8cbe 0x14062808a5a8a0f))) (q (q (w 0xd8a142c2850e11 0x32944864215842a 0xca412586d686c7 0x152c2eb84608b8b) (w 0x134c26b86ca88c3 0x1ad438d87fa89a7 0x1234245833489af 0xf641478272866b)) (q (w 0x80c63546c187b6 0x1d1e0c986ea8e13 0x9a443585e9168a 0x1da415586028ed3) (w 0x17a6134886b0bd2 0x17a62f48a150de1 0x180e1be83870355 0x4ac37581870b8d)))) (q (q (q (w 0xeda0c3c5e9024a 0xaac5f585c780c2 0x225c41788128de3 0x17e45b184810bfe) (w 0x15ac31888d10bfa 0x1edc46488d306ce 0x1da62f48359030e 0x2f6c61381290a5d)) (q (w 0xa3c0c3886b0ed2 0xd6c1ac86f10ee6 0x61e30181ab0bd2 0xac30681250a5d) (w 0xaac2e341258bd2 0x21ac01581250486 0x4962f4835906b6 0x218a2e3c2ab17d1))) (q (q (w 0x5ac411860d8902 0x18c44d5852f11a2 0x225c3db84df03be 0x171c5f481290a1a) (w 0xdec42781251192 0x22cc43588d3030e 0x1dcc2f4835906b6 0xe240d541258c06)) (q (w 0xec2092c12506fe 0x17a41ac8125054e 0x1d1a0c3c35f024b 0xcac1db818704d2) (w 0x28b20c3c7270bd2 0x2af41358b0d068a 0x49436c81ab8556 0x4960c388c90bd2))))))))) (q (q (q (q (q (q (q (q (w 0x61e3cb81d91099 0xb22163c2c7108d 0xdec41e42c985da 0x313417c85668657) (w 0x1ffc0db43598c86 0x11ac0b5848107fe 0x1ea235c51d0a32 0x146606780d100b2)) (q (w 0x340c8872b17f1 0x32244d586c08a5f 0x159e0bc83b50402 0xd0e1ec83430d81) (w 0x171e1b681df1609 0x57c0b1843513d1 0x17a636f8a0882c7 0xd4a301c1051391))) (q (q (w 0x2bb2318c10506da 0x148236cc1130ffe 0x160a378c51d136a 0xbf409b45838062) (w 0x42a481348e4f 0x1cae2a68b26826b 0x1ecc45081e10edd 0x1ebc0ef82c68e8f)) (q (w 0x1ff2163c5930ed6 0x5c444e877918fa 0x164e22b88ab0f7a 0x1da606582b90559) (w 0x178c42787e9079d 0x19dc470865b0d6a 0x235417688548edf 0x1a2c369845a8ee7)))) (q (q (q (w 0xd64196850a88b7 0xbfc19281248a17 0x160c39b82d1060a 0xc961eb850b0646) (w 0xc1c67580310fd5 0xc8c1eb832513a2 0xc8c19685690a16 0x97c07743238a16)) (q (w 0xc43df40ef8656 0xd844b284ad0fb2 0x258407783231512 0x15a077c32306be) (w 0x3bc4b08249049e 0x291405e40578646 0xdec2b98579049a 0xf1a05ec0570702))) (q (q (w 0x3be1c0837b06b2 0x1b040df804900fd 0x2f41d8837b0766 0x3bc39b80570646) (w 0x1261918057017a 0xf7202bc8f7173d 0x109415f40bd8616 0x6fe08484ba81df)) (q (w 0x264c3d742bf89b6 0x1cda191c8a511be 0xe144cc82d10a2a 0xc9618c804900d2) (w 0x1a41c2899905a1 0xb4619285410632 0xc96192854100d1 0x1b5a195c58f0631))))) (q (q (q (q (w 0xe14168832b12c2 0x2972168c319064a 0x150402443258ba6 0xc9619286448093) (w 0xd6601a80331429 0x28b2016c02d08d9 0xd7e11b823b07d2 0x170a1e3ccc1095a)) (q (w 0x2004076856b0b22 0xcb400384ad06ca 0xd9418d864487bb 0x1984516431b865a) (w 0x17741acc02d06b2 0xd94400864504de 0xf741928db7065a 0xfa41b288010c8a))) (q (q (w 0xc6e196831b145a 0xc6c13485db1561 0x191419683651002 0xd661a283588637) (w 0x1a841b2c3890b55 0x176c5f8887f0696 0x3304322832d054e 0x1fe41e38cc30016)) (q (w 0x347466243dd8636 0xd621cfc9f9073e 0x23ac41d43598bae 0x1d9c43c82ed03be) (w 0xd6444288430f56 0x4ac1b383dd0e6e 0xf1c66181210262 0xc6c40087f902d6)))) (q (q (q (w 0xc9616883250c8a 0xd662ea85b51879 0x24421eec43b08c5 0x2ac0e8434f869e) (w 0x10964f68ade83a3 0xe7c68d85130c89 0xdec1bf837d0696 0x33043fc8801048e)) (q (w 0x6ac1b0437b852e 0x330436b837b0357 0x12e21bdc24b052e 0x4d21bec89507be) (w 0x4d664a851d0a9a 0xb40ef860d0ae1 0xf1c44a83df0f6a 0x4a446687710a1a))) (q (q (w 0xe241c3884d142a 0x6ac66d838104be 0xdec43488af054e 0x20040b58cc10ff2) (w 0x28d43cb4129852e 0x238446786b5030a 0x5ac426883b03be 0x228a0d5c77106ce)) (q (w 0xc41c280690a82 0x4c409088950356 0x21a428683c70f6a 0xa5c66087f91002) (w 0x24427088828063 0x6ae16482cf1192 0x244444184e11191 0x23d448f86b50122)))))) (q (q (q (q (q (w 0x5743a741ab8356 0x7640f187710f2e 0x6ac0e9870703be 0x21341b38869115e) (w 0x1fe4152829d05a2 0xaec0188a1504a6 0x4a439b86d71982 0x63c3da4031852e)) (q (w 0xc614b88010062 0xc466183c706c1 0xf1a018c2970ff2 0x330c1b081298ff2) (w 0x330414b415d852e 0x1fcc1b282608357 0x97e0168005055a 0x1cdc26080cb0ead))) (q (q (w 0xb9412f82b9054e 0xb41b3885507a2 0x1de429b8ccd052e 0xe14024806884bf) (w 0xe7c17082ac8093 0x91c125837f05ca 0x12442a825f07a2 0x14dc51588e10d6a)) (q (w 0x333444e8779030a 0x4041b380310c5a 0x140d5815d06b6 0x4840988297005a) (w 0xb60b5812b004a 0x2002034c577025d 0xa5c0948297005a 0xc6c5408592805b)))) (q (q (q (w 0x144428986210716 0x28b42fc8d6f16c6 0x9bc0ec8737068a 0x8d4666885504d2) (w 0x6440c780490f3e 0x18b443b81850326 0x200450a815d0062 0x2c2016c297005a)) (q (w 0x79c1314031832a 0x1cf2024c8270e0e 0xb418c40b192f2 0x4a6150810a805b) (w 0xbc40588d130001 0x2e7402481e103ca 0x74c2a68541187e 0x1e9c0eb873e8093))) (q (q (w 0xa32095c6d10f0e 0x63c1c686d71a26 0xec436082b7030a 0x74c1ec83db0766) (w 0x255c17f82c4825f 0x93c36b81318586 0xf6c1d8812f056e 0x1c2a097c31903a6)) (q (w 0x2ed45ee815d8542 0x21540f388aa832b 0x193a0d5c7070c5a 0x62c300425f8a96) (w 0x6862a481a084c3 0x1712131c5510d55 0x17442d642698baa 0xade2a5866884df))))) (q (q (q (q (w 0x1a0a15dc5d90f71 0x7f44ad42c58a9a 0x38e10c80e285e3 0x16fa0e8c55303a1) (w 0xc5c34e431b930a 0xd6e2f285ce862f 0x29da1b2c6790831 0x153c206437b8b2a)) (q (w 0xe060e985ec86ff 0x2fd21c2c2511069 0x15b414243878a86 0xc60028030850b) (w 0x11aa1c4c5d30d71 0x152435b438b8a96 0xf1e2a08a2e873f 0x61a1efc3b30631))) (q (q (w 0xf7c0c287310c5a 0xc640978a37199a 0x61e2788332825f 0x2d8c26784130689) (w 0x1e4c08085490916 0x4bc14b8a6d036e 0x106627b8332881b 0x13442818b9f1145)) (q (w 0x1cdc15d874e88d7 0x270c05d82ed05ea 0x2b41c5446d85ca 0x2ec17687370717) (w 0xffc2008883140a 0x144c28b8511097a 0xd1446085fd0902 0x1e4c089846b08da)))) (q (q (q (w 0xd9c1b788cd0832 0x1ad437783cf079a 0x103433a88e10dc2 0x20741e287510ee2) (w 0xa5c42688cf0f2e 0x6140b5812f005a 0xc640c98191163a 0x11ae1c58806878b)) (q (w 0xffc63e8a050ee6 0x144c28b8511097a 0xa5c1a285fd0902 0x103433a86e1025e) (w 0xc640c98191163a 0x18b4412811302d6 0xd1a236c02d078a 0x1d5c17082f5005e))) (q (q (w 0xb9413682bb0bb2 0x1cb456c42f58af6 0xbd439b82ed0ee6 0x2c74172846d0af6) (w 0x215418c81930322 0x104217ac3c50c5a 0x24444583478a96 0x1dbc2e0815500fa)) (q (w 0x10a406c41558c5a 0x3662d283ed0842 0x2e4c2698c931155 0x96c1aa832101be) (w 0x1dbc0aa8447100e 0x17bc2bd89c301b2 0x640b583a1052e 0x21d40c98191163a))))))) (q (q (q (q (q (q (w 0x184c33a86e10cb2 0x1a6c32b83670226 0x1c0c344867f0db6 0xf3c1e083bf0cfa) (w 0x22f418c81850f3e 0x1ad41e8836b0fe2 0x366316885511c2 0x31f41c583630e6d)) (q (w 0x120428b8511097a 0xa5c1a288c70bfa 0x1a4433a86e1025e 0x64458e840d0cee) (w 0x44c0b583190326 0x149a0aac02d104a 0x25044558559083a 0x55406c84d10a06))) (q (q (w 0xf041df836b0cae 0x44c17a83cf07a2 0x215409784190f26 0x1fc40c2879f10ea) (w 0x238437786b5117a 0xf143168825081a 0x64c0c88b1d005a 0x36614b816b0632)) (q (w 0xc8426880d50281 0x19fc3c9869b0666 0xacc1df827b05ea 0x18c4082835107a2) (w 0x3643bc836d1a0a 0xe8409782970bde 0x1fc40c2879f10aa 0x19d432c8663117a)))) (q (q (q (w 0x209420688e10d6a 0x2c7401683c50c5a 0x5ac18c81930322 0x17ec26889d481b3) (w 0x96a0aac48b0666 0x13742be828505da 0x125c06f8b93097a 0x1a6c38986890642)) (q (w 0x172c13d867f0cfa 0x5543c9811319f6 0xf441e682b3077e 0x1ad406c88db06de) (w 0x238447786590dc2 0x1fc445e840d0cea 0x18b442a879f104a 0xa5c2f7802d078a))) (q (q (w 0x6140b583a1025e 0x64c0c88b1d0032 0x11943bc40d98632 0x134428284df0a82) (w 0x100a0aac8db096a 0xd542be85a308e2 0x1b6c340848301be 0x1b141f789590e0a)) (q (w 0x10842ac852b092a 0x37c4be88aa81bf 0xa1c1b383710ef2 0x17ec2ff86150c32) (w 0x55425c89410902 0x4bc14b85ef11b6 0x196447780d90032 0x1b8411388e10dde))))) (q (q (q (q (w 0x64458e840d0cea 0x12d4089816b0326 0x22f418c81850f3e 0x14cc517801c81bf) (w 0x301c4b9862909f2 0x2c2fe83450b0e 0x22fc0c98191163a 0x36414b85410c8a)) (q (w 0x29945c9401d8632 0x1b8400e84810a22 0x64458e840d0cea 0x37c0b583190326) (w 0x15446a401d8a82 0x1d5c12c869f118e 0x1b0415382230e6e 0x2ff467d83b1053a))) (q (q (w 0x196400e8367071e 0x103433b86910cea 0xc640c98191163a 0x36406f88bf02d6) (w 0x108c0788900803b 0x504295849504fe 0xafc5048a250286 0x2ff43bc8171055e)) (q (w 0x22fc25a8227072e 0x8a20aac8bd0fe2 0xd146518afd04de 0xa5c18c85fd15ba) (w 0x31f412c846a84b7 0x18a43f985b1118e 0x2e4c25e84d11a92 0x96c24085170a22)))) (q (q (q (w 0x4bc67d815512c2 0x1b8432c86630226 0x103447086ef0cea 0x5ac0c98191163a) (w 0xa5c18c81850f3e 0x7445580d901be 0x2ec10e835c82ab 0x35243f9877b0eea)) (q (w 0x12045c984d102e2 0x5541b3896104b6 0xa5c06f801d1156 0x19d437084b501b2) (w 0x64c0c88b1d081a 0xde200ec16b0632 0x1bec36286af09aa 0x160419d82330df2))) (q (q (w 0x1cdc12c8cfb06aa 0x145c28888830716 0x230422185fd0802 0x9e42d883fd068a) (w 0x336c2cf85b70c12 0x107c6a486290c4e 0x17bc5c984bd09a2 0x19641e4800b025e)) (q (w 0x19d437082270dfa 0x12d4089816b081a 0xa5c30988ad115e 0x14cc517857e81bf) (w 0x11c4451854109f2 0x9bc68388830176 0x2b741a28ca315fa 0x258406f84810bfa)))))) (q (q (q (q (q (w 0x64c0c88b1d0016 0x7431688af0632 0x2e7a06fc0d9052e 0x1d3c11188a30512) (w 0x230461b80bb0d3e 0xa94034873704b2 0xec414e86c1054e 0xe541cb8bfd19f6)) (q (w 0x4bc06f8367071e 0x19d432c84b501b2 0x238437786770d22 0x64c0c88b1d081a) (w 0x18b43cb88af02d6 0x1a618c8185003a 0x37e25c85f10c31 0x136445182210d81))) (q (q (w 0xa9c39b825501be 0x92c15788050762 0x233445783a1005a 0xe34004415586ce) (w 0x17fc2fd42338726 0xdf43b8848113fa 0x172c0aa82330497 0x4bc14b836719f6)) (q (w 0x23344578113096a 0x12d4125829682ab 0x25f4451424b919a 0x1864137c4d904b7) (w 0x228a13cc8cd0bfe 0x2e4c26884d9124a 0x17ec24085130a22 0x44c14b824b04f2)))) (q (q (q (w 0x9bc466424b919a 0x9bc5cf825a84df 0x55412583710ee2 0x18b43cb8069119a) (w 0x196437086ef003a 0x103433a88e111de 0x2c740c2816b025e 0xc6406c81930322)) (q (w 0x7601685df07be 0x1a66d0805115d9 0x220c0aac5db15fd 0xd142a48c608497) (w 0xee212dc29716c6 0x184444180bb09de 0xccc255813b0fb6 0xa9458e89f71532))) (q (q (w 0x17ec2a481930322 0xa5c5b183450916 0x743c9825b0632 0x13bc30783d684b7) (w 0x23843778b9f1146 0xccc20684d10956 0x64412d8797163a 0xf7c0b58193030a)) (q (w 0x17ec2ef8319025e 0xb400e87930916 0x228a12dc8cf052e 0x139c46683570e3a) (w 0xe7c26884eb09d2 0x28a428d8523095e 0x177c097825b01b2 0xd141f589630a92))))) (q (q (q (q (w 0x122c2fd85ff16c6 0xa5c016801d0f26 0x1f6c22c88aa81b3 0x1de44dc88db09de) (w 0x4ec09188ef1116 0x103426884cf0cea 0x2c7454c83330826 0xf7c0b581930322)) (q (w 0xd142ff80d90c5a 0x15242458b630bf6 0xc6414b801d0f26 0x333200ec02d0bbe) (w 0x7618c801d146e 0xcf424f80d50961 0xdc44dc814106a2 0x1aa433384df0212))) (q (q (w 0xb636f871b0dce 0x3562a6817b1341 0x36645686351065 0x1c72097c6a90b4d) (w 0xb946a1413b89b2 0x2d2410986c08323 0x9be59f8bc684b7 0x303a07ec05901f9)) (q (w 0x18242c4427985f2 0xe9c187876a84f7 0xa164a3868a84ff 0xa1e24783310bf9) (w 0xd541a9833b01b5 0xace000831c855f 0xaca17ac4ab0c21 0xace0e983bb0d2a)))) (q (q (q (w 0xc3e18086431841 0x1d22190c1190c15 0xd76677833d901a 0xb8a181c3030e4d) (w 0x176c39b4363890e 0x1474251852086fb 0xe3e5a4825c8717 0xd521cac43f0991)) (q (w 0x44c3d941b18362 0x7bc3a443b99036 0x2260448791108e 0x1e120f7c59f1ae9) (w 0x30241dc43c1932a 0x147c25c84b71726 0xc045e343b9896e 0xca414b43c585f6))) (q (q (w 0x10462a08556881b 0xe1a20ec79d052d 0x106c404441f8fce 0x20744df88cc8843) (w 0xd240b04423909a 0x2e5c128442982ce 0xc44022851884a3 0x111e18f801c808b)) (q (w 0x11963c581d91081 0xe72235c4df09ad 0x78c39d446d85a2 0xca436044879016) (w 0x721d9c3b3076a 0x1d8a24bc2970652 0x128e3ac876b03e6 0x27d20f5c1eb0f21)))))))) (q (q (q (q (q (q (q (w 0x152422444ab8a76 0x12b628089fa8893 0x74c0448a471229 0x121e24387a28963) (w 0x125c1e98c21122d 0x204170801d052e 0x46c0e442e1931e 0x340452344b58132)) (q (w 0xa5a264c17b0a9a 0xa943b44325864a 0x11362268466854b 0x174c26ac02b1351) (w 0xb0422881ae89af 0x174c57f42c180ee 0x74196831888a3 0xfc21b44dd852e))) (q (q (w 0x29c35e44e18812 0x7643ca450b800a 0x13c42a18c2e83b3 0x21240ec87b08a1b) (w 0x145615086ec83b3 0xf32254c4a914bd 0xf3637b86bf0c72 0x14660bb80930391)) (q (w 0x5a28fc11f0c0d 0x49c09683e303ee 0x7fe0ff85188a4f 0x131228cc2011715) (w 0x152427483fd04f6 0x14ae2a88bf284f7 0x107a29bc4731151 0xc7c58242198432)))) (q (q (q (w 0x96c1da441f86e2 0x96e12d83ae8aaf 0x40a1d7c3490351 0x5a22b4c5411252) (w 0x136425d41a7834e 0x17543c445718802 0x6fe26f81be8ae7 0x102a2a2c5451885)) (q (w 0x88462945778426 0x3f607e81cc8afb 0x1cda034c069036d 0x98c14b457f8baa) (w 0x160666b829684c7 0x160e3b5854d06e5 0x126434b852b0eb9 0x7fe5c081fe8b0f))) (q (q (w 0xcbe1978c810f8d 0xf24251817b15c9 0x162631e876b06e6 0x13242c4882d0eb9) (w 0x72c31e832f03fe 0x1dac1b9817b03a6 0x161c1e484a30b06 0x18f41b984a30b06)) (q (w 0x7fe3b581d30792 0xe92197cb63052d 0xf641ed834b0622 0x15242c3875b03a6) (w 0x1dac0ff876303a6 0x39c19489ae8697 0x1db4245842d0bf6 0x14e431d854905a2))))) (q (q (q (q (w 0x17ec62089ae8653 0xca431d848b159e 0x74c1a5854905a2 0xf6a194c1ff0ec6) (w 0xe740e9816f074a 0x161c3ad82d10652 0x7fc3b181d30a92 0x294605416f8ed6)) (q (w 0x13244ba84fd0eba 0x1dac0b7831d0e5e 0x5be0e981ff0ec6 0xa8434b89750eb9) (w 0x15240b783a707e6 0x22a20b7c76b03a6 0xc8a027c755009e 0x2e0c3a481130106))) (q (q (w 0xa0c1664323902a 0x19d432c825519f6 0x2e212ac6770d22 0xbbc67a4283820a) (w 0xb3604188d5118e 0xa5a194c3670b95 0x12042b2834b8bfa 0x150c277836486e7)) (q (w 0xe760c6868486cb 0x151c162818f13a5 0x128e48b8296874b 0x1e0068007003a) (w 0x25437a456590e6 0x150429b45838136 0x2f9229bc7551112 0x1d5429b88891632)))) (q (q (q (w 0x1bd229bc5650b06 0x14dc05380ad000e 0x1ea4208453790e6 0x8f409581d903a6) (w 0x119420845658d3a 0x4ac0ec81d30aca 0x71a0ecc23d0d3a 0x16c42d7813717ce)) (q (w 0x71e321837b0aea 0x28243ce80010171 0xd9c2d386a70dca 0x71c687862714e6) (w 0x17dc24085130912 0x150403f831f0c86 0x15243c9854d199a 0xcb424b854b0bbe))) (q (q (w 0xf5a0e3c01d0632 0x11f45c687450616 0x2e40f0860308e2 0x1cdc0008ac30c3e) (w 0x333403f831f0c86 0x125c00e81370bbe 0x2bb2232c5790632 0x44c03e805f0b2e)) (q (w 0x9b40c98b1c8acb 0xa9c32182e317ce 0x74c1ed81aa84db 0x9b402f82d50aca) (w 0x4dc02a80bb08ca 0xcc418f864314e6 0x33342a085490f26 0x125c2a585df0a9a)))))) (q (q (q (q (q (w 0x15e400e8319065a 0x18741bd405f838e 0x190c2a581c700be 0x6ac576405f8a92) (w 0x190c136811500fa 0x71e2a68ccd0a82 0x1f4444585290d85 0x2894028842710fa)) (q (w 0x5040a18a2b0fa6 0x2e400c81e1160a 0x71c39b800104e2 0xffc2cd828b1946) (w 0x1b9437982270976 0x169c35386650cba 0x333403f85df0226 0x7418f84970c86))) (q (q (w 0x15042a683eb0f26 0x152431283670a96 0x17cc18c832d0662 0x89e268801d00be) (w 0x19dc172865b02e5 0x190c15381c705ba 0x2ec2a0807f0a96 0x2ec2388a5c82e7)) (q (w 0x16a4136c07f038f 0x89e2a58541044e 0x12740ccc1990cd9 0x6dc5c9855900a2) (w 0x78426d8b050282 0x199432e86e50de6 0x169c00086a70172 0x1fc2ef811302e6)))) (q (q (q (w 0x167c2c58ca3199a 0x29e43118a2706ce 0x15342a082270c4e 0xcc418f84970bde) (w 0xc6419687930742 0x17c2f983eb0a92 0x30740d5405f803a 0x16d422c417383a6)) (q (w 0x152c52e854100fe 0x9c631688c0844f 0xa2e52e840118fa 0x2ec34583590e6d) (w 0x12ec373867b08e2 0x2e417f800085ab 0x1fc0d581e102e6 0xe64113862882e7))) (q (q (w 0xb5426884db0172 0x44c2a0807f02e6 0x29742a68ccd0bbe 0x1e4c02f854b0516) (w 0x152400e8319065a 0x9d417e845882e7 0x2e409b8001054e 0x190c26884db1a1e)) (q (w 0x29742a0807f02e6 0x152419687930a96 0x17c00e8319092e 0x1cdc5f38136844f) (w 0x19ec05d868b0bca 0x294c373847102d6 0x1fc32182270976 0x33342ef81130a82))))) (q (q (q (q (w 0x125c1458a5d0a9a 0xcb43c9805f0a96 0x5cc2a4801d0632 0x2b2417c813080bf) (w 0x6ac0f080b90002 0x333403f805f03a6 0xc6424b854d0a82 0xf6c13c811480bf)) (q (w 0x7fc3b141158c86 0x7fe15a8bc682e7 0xf12113c3051591 0x9d617d83010c8e) (w 0x190c18082fb0709 0x1ccc0ef872e84f3 0x7d40f1875a83bf 0x312c3dd41df83be))) (q (q (w 0xad6245829683c7 0xa5a16ac5f7052d 0x122414b42dd8bf6 0xbf62f7849285c7) (w 0xa5a182c491052d 0x17d414b432d891e 0xdee304829686b3 0xa5a198c331052d)) (q (w 0x28b414b43859246 0xf1651882968733 0xa5a213c7cf052d 0x2d9c14b444f889e) (w 0x11965b2829688b3 0xa5a244cb43052d 0x2d0414b448b95b6 0x12462528296891f)))) (q (q (q (w 0xa5a199c333052d 0x2d7c14b449395e2 0x129667b8296893b 0xa5a26dc9cd052d) (w 0x3b414b42318462 0x14a63d2829681db 0xa5a0d0c1a1052d 0x2c0414b439f873e)) (q (w 0x15d650b82968acb 0xa5a1e5c3cb052d 0xd7c14b426984d2 0x15e6400829686bf) (w 0xa5a20cc419052d 0x17bc1c5458395e6 0xece1d982968717 0xa5a143c287052d))) (q (q (w 0x2cdc14b416582ca 0x9ee13d82968b0f 0xa5a0c3c187052d 0x12a414b4589943a) (w 0x112622482968953 0x1cfa02fc05f052d 0x12b410f42978e4a 0x123c3ea83b4843f)) (q (w 0x164615a8bf8895b 0x992077c0ef0bc5 0x76c3da42658d2e 0xa843e145938f2e) (w 0x1cec2cacbdd176a 0x165e3d189130ebe 0x166e107820904cd 0x7e43d18cff1015))))))) (q (q (q (w 0x1b408e45a383c2 0x16520e4c1c90192 0x76c2cb459583a6 0x74c40a81ed03e2) (w 0x206410f45978f06 0xe9419c45a5901e 0x16a60e983da874b 0xe962cb81d30749)) (q (w 0x75c39d88190821 0x165c40781d50ebe 0xe943d1878303a6 0xe9663480d083af) (w 0x69e27d81a70ac5 0x202c208cb4918d1 0x74c0af811d0fde 0x1fbc405459783ae))) (q (w 0x3e40d18c690392 0x1d403681a70b2e 0x203c40c80c9019e 0x1fba0e4c1d703a6) (w 0xf543e1880b096a 0x1b40e981a301ea 0x59783ae 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(1,14794586003383372562438),(3,13020651667),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,178),(16,71946493676246668789299004826024402958),(19,8264983604474263158880),(22,6957173539756478022558477596229657),(24,71939277553793149131014283),(29,6494015102006911402119),(34,4300375974150206034262998354460817),(35,14965915678),(36,14966800417),(39,7140022271288687504652877993533472),(41,747805852612901954708832616486),(42,136905372786861),(43,10588994101594923728925),(45,58337496888945382551404692),(47,2040031),(52,3189124992620875076991142087282901425968005126),(55,6383294111765882896523),(60,26296534923593984359268377),(63,1835104),(64,8781492448434943303822),(68,1008911880117420065),(71,1179664),(78,1040453573605990535),(79,14362001441),(81,788217355763310608),(87,7637740263871517638790),(88,12483428368),(90,927837191354318991),(91,963870386419859607),(92,1245208),(93,1966192),(94,869295894763405457),(99,113643491624268673533354039),(105,708186330525489717430808944659),(106,87421711753366),(107,8191196629279070929041),(108,1523813),(109,282270278373146871828672757766),(111,511841506800300719987525046715560516452374),(113,8301958157414907936913),(118,15167873171),(119,61146921975065661993044060364001869858),(123,6826056503580221866120),(126,4503140638787713127365674190127243),(127,534854175943384603354314457224),(129,8412728729586927943840),(133,102264380407942),(135,7158165463545855164550),(138,67404735729000126487044256),(142,716156463526002742),(146,1080966727188471920),(148,6862909458781305970822),(149,864778000343892001),(151,15975272211790069907487),(152,869293696008708268),(154,66498373347121390960132230),(155,1026919683100868776),(157,36574286124867380379582496),(169,2515266397298923014271456770277404),(170,1695919),(172,13087752374),(174,5903674256201889136746),(177,4624936620792319960538468557439124),(178,12550840474),(183,1008924524231794712),(184,963853891463290969),(185,1008911879848075288),(195,123709487784071),(200,1071952929722081295),(202,8191075032088863449194),(204,282278439581799577845237981194),(205,9150512907648506642489),(207,810742502202245148),(208,14765711562),(211,37887561927169099723412832410770972808),(213,123158187483167),(216,26297162157928486757777430),(220,1040450275608486038),(222,8855364977177434046481),(223,12618117929805699014681),(225,55012581810496695578968118),(227,16107815009),(228,4503150548956898003309655656677409),(232,932332544376094855),(235,100066027552801),(236,105563720744993),(239,711652313672458273),(241,9150296712870456139806),(245,8264843959344669401113),(247,1612416770911297606),(255,3914950763908924189811467533164577),(266,8412728729586524987545),(268,68917073752784360053121169),(269,75264044999740252650741917),(271,8412728729586524954769),(275,9187347839653445312657),(276,131955220775009),(277,1396214294466838550),(280,9187555036027126481075),(281,8412584594056007590023),(282,873790146729820294),(283,873792345753075846),(284,873796743799586950),(285,124804368777350),(286,1008911880251736097),(287,873791246241448070),(288,873793445264703622),(289,873797843311214726),(293,11744919630),(296,7195099482442398113937),(298,86743637538542289527496718),(299,58035339139943329654644769),(301,68915893003517312235683993),(302,1008893188419747873),(303,132505043869835),(304,842260551895662620),(305,118761685508243),(306,4543809461581083362354806909968480),(307,1116998272919207993),(308,132507191697589),(310,16107962574),(311,58337312380965102051008542),(312,15436062822),(313,1026919682966642856),(314,475423383278404302773246763041),(315,1035927981531652239),(316,68916999776635988869259406),(317,616563963442885808728456102082),(319,8264852999535111446559),(320,115),(321,83566574952471),(322,195611150781995882031524077590),(323,124259243876499),(324,1008923974476578905),(325,126457662332999),(326,711654513233231905),(331,9150449851753615007760),(336,87971601719435),(337,2170465435547780508135207559380998),(338,6420237132911327920264),(342,95669055742090),(343,51509897194785923004818461721001803782),(345,67708074015565954686361633),(346,1761491),(347,113810125013131),(349,1040428282691068039),(351,12618009843414642122777),(352,61963942288379895728021658),(354,106665178562719),(355,1008911880251703329),(356,11142342363015744405542),(357,4564091871487704361947860422541448),(358,4868347794773201938262183125368849),(360,1581239),(362,16376414418),(366,16376283314),(367,1072112596985051201050039861270),(368,589328374629738015213334175886),(369,1745107),(372,16644522104),(376,999886538988003475),(378,136355885293748),(379,8892199939421424664592),(382,963886882650996851),(385,8892357563211104788655),(386,1728659),(391,1004398935513636999),(394,106114684493969),(395,54408192786752015330115617),(396,186),(397,122060556353675),(398,1008893188151312417),(400,64986551913254707258335368),(401,2676402520823317751747073096962196836840636447),(402,122058341539918),(404,55916029138370894235951130),(405,1499315),(406,14430134419),(407,15168364722),(408,12550824083),(409,14497276039),(410,968389930576674995),(411,1008893188419584033),(412,12483739702),(414,708169407630230618701518069782),(417,1026926829926441120),(418,1884387),(419,127007485706375),(421,15168323762),(422,963870386419859479),(423,279794095989347741577211330592),(427,1116998270905163831),(428,16443400371),(429,132507124957405),(430,708169407630230618701450911766),(431,6899906536317224304774),(433,589322027769149009063056818322),(434,75264118786712700272099528),(441,11946188883),(443,14966702233),(445,16712114389),(446,16040714286),(447,69823436044572409723961478),(448,557138004341023851702978617377),(449,1080969473349263407),(450,14430060698),(451,8412728725738905682080),(452,9187564032779678744770),(453,8191318250108308570227),(455,67706967156870089911959585),(456,9187505471138766872729),(458,8412715210541708320907),(460,124258908332215),(462,999895335282401419),(463,8523422701530539262156),(465,102815747006621),(466,477899867930497773938318311478),(467,711654513232846881),(468,54408008319310178454085665),(469,113257281831009),(471,6826110546776555733132),(473,1026926830463221914),(476,846820507706706249576388157522),(477,106114483200145),(478,6789212565475876470904),(480,12483526684),(481,106114483216529),(482,136354610184402),(483,123709823656081),(485,124259780747445),(486,13023964330318157512736),(489,1026919682631073959),(494,113813212414094),(495,1458330),(496,810742502202146832),(497,968361341193633816),(499,9187505493132019622091),(503,14794739153262386675778),(505,702645114417979425),(508,1080995317645164591),(509,131955220627553),(513,12027736546106405347334),(517,869290946692645017),(518,12550840499),(520,58337386208472143932563510),(522,1035945575865450695),(523,122608969900166),(524,136903627317383),(525,9187564042676491460815),(526,1026923531123097754),(527,54103894787536067051593742),(528,5050916747929848845426131891454146),(529,96723216019022085041291296),(530,118210050777247),(531,15168413909),(532,7969808679346279465096),(534,68916963067816319242567830),(542,999920077314154635),(544,113263389532298),(547,51),(548,14429577351),(550,614091106047866526817467302030),(551,14497276102),(552,1974479),(553,122601989398551),(554,10551749296938616537105),(556,1017931725769457810),(557,23879015370789649801011222),(558,1085494517279613073),(560,127007486197958),(561,113813011087502),(562,15168364725),(564,130855776862350),(565,1020135438932980290398430953497),(566,1116998822540869784),(573,10588822942266880737311),(575,123709823377553),(577,1522279351851835410),(578,8191327264458348740758),(579,7084369466307731963937),(580,136904365793461),(581,8338770594511855861814),(583,12550619283),(584,136354609922226),(585,16376414423),(587,1532085),(588,999886538987937931),(589,1071983169514365133),(590,1017928976990388370),(593,873801144060690566),(594,125358755233942),(596,9150602996135944142983),(597,68917073752776113715929245),(598,873801143792386182),(600,1008911879312097313),(601,68917073752772812697968785),(602,67101286662872519668801671),(608,2398328957001978265617),(612,87971601817735),(617,123314123386405015691821122),(618,1071978770997633159),(619,1085489569879744647),(621,122060556165267),(622,183),(624,8560262141533687586951),(625,968361891486441614),(627,8412728726839155589314),(628,9187505488733838868674),(629,8412692696941886718105),(633,9187478466036227449016),(636,9187505493132019597506),(637,8412728726838417309849),(638,106113543676046),(640,1013431975439179921),(642,1008923972597653593),(643,122607224742041),(644,74961702850856956909060248),(645,8486434621845811880075),(646,123709487783969),(650,48362899551842422576168988),(652,8191223650876835086475),(655,8191322748760469225625),(658,108202661326189092844003375),(659,64985629549024475609833505),(660,873801143792410758),(661,968361891486474387),(663,122059616641171),(667,1116995523670302840),(669,8412728729037172129949),(674,1013430876330533017),(683,8412584595154512593049),(690,873801142382968966),(691,1026926830463213725),(692,1026944423119028377),(693,16040878255),(696,103367622153040725921095702),(697,1085463728604979342),(698,102816619511962),(699,869290946692620441),(700,12550856858),(702,68917073752778312739463321),(703,16175194158),(704,14429806731),(705,136904366006482),(706,999914579554689163),(707,12550840490),(708,122060287959190),(711,12550856883),(712,999917328601923722),(713,711654510145839137),(714,67102098319611212595642401),(715,304929890570457925123245403177451958747169),(717,9150598470542459920441),(718,1008911879848984609),(721,55012618699454849118117913),(722,8302034732352401449014),(723,11437373169657520209951),(724,12953452577),(732,1117024664621465800),(733,1117024664621465768),(734,1080992019110232232),(739,2398324455051618361358),(740,102816284008587),(741,26296202859679909463449626),(742,7933050325029493072014),(751,1490998),(752,14508844000472858901004305),(755,12550856851),(756,15237447501882203758617),(770,549706433878633453079281008662),(776,136355885252788),(779,5792971277609987088524),(789,7158178958401818673286),(791,58034269170230913495998497),(793,58035339135439730027274273),(799,10552181672741024563231),(800,122606015725596),(804,1008893738108371040),(805,14499438098204019736582),(806,1121515067961442473),(808,932356183674699911),(809,13577312604388730609711),(810,15089733908562725388294),(812,3449143),(814,3514655),(815,3547439),(816,950373334117474446),(818,3514649),(821,12987052816778924843040),(823,3416349),(824,995411530018766990),(828,122060287959235),(829,3547423),(835,702645114417717281),(837,10551893420373096783894),(838,828762948495417479),(840,3481903),(842,106114617548960),(843,8191322730618527293575),(844,86441406191725022686732313),(846,864778000343957537),(848,1026919682631098536),(849,86322065752122),(852,3547447),(854,932333094467477639),(855,3350841),(856,918831641232777354),(857,44131105699797613446176793),(861,19647258394225192422604814),(863,3547457),(867,711649014735487006),(868,1035908187906162790),(869,15052993570294320398402),(870,1085474175374975149),(874,1080950781651836958),(875,102816284000428),(876,26297162157928485549760526),(878,123159127916668),(879,3383639),(880,3449175),(882,3514711),(884,307039356319737415769300418588),(885,1080944184179867760),(888,8265141256302898675866),(889,3514721),(894,3449191),(895,3481959),(900,15100797085),(901,80273610948714),(902,8265069192107898028065),(903,1085473625417785504),(906,1008885488482263073),(907,1008911880251326497),(908,131949717626959),(911,1085489569880162446),(913,7896026202252887867535),(914,9150404794861318774800),(916,123709487841433),(917,115462278439071),(922,1008911879848673313),(923,1425454),(924,1121502422235340957),(931,8486511167094544711713),(933,878307482668359705),(937,1121528811319795872),(942,684627416971264024),(944,9187577558973267247304),(953,1080969472007086127),(958,123159127752817),(959,4464548965583463874585),(960,7121217917909726273660),(966,96723215973969593341706272),(969,1753174),(972,1121502421430042769),(973,8486322008206566809616),(976,549710667370013839715072196760),(992,968376734893449369),(993,819735405792378934),(997,864771402066083904),(998,1950089428668399638),(1001,86441110935733452277014553),(1002,7158178969948368552070),(1004,1008886590141939808),(1005,16175128798),(1006,15503966415),(1007,1085489569880154254),(1009,8296213655892576140887563882962958),(1014,123709554942097),(1015,8264961087019841667105),(1017,98967590600828),(1018,6715398548333900587023),(1019,8302034735101583270038),(1025,1080959577744744497),(1035,14508844018487257410486286),(1040,130855776403527),(1043,12886425664),(1044,8781492448434943303819),(1045,6862904954082770862138),(1048,7932964730244871307328),(1067,505132735110898818910633672840),(1072,136904298913997),(1097,1015867),(1122,9150620988537844391975),(1136,3383583),(1137,19647258394216945615552526),(1143,3449209),(1149,4464580488031405129753),(1151,1080950781651984414),(1153,127008023109837),(1155,59),(1157,1071974922706886791),(1158,11142297321521979711530),(1161,122607760752670),(1162,1008911880251637793),(1168,10551974489564368805902),(1171,15101296800),(1173,1121520017172856985),(1177,80273610948732),(1179,3383607),(1180,19647110851799450076315670),(1181,255035295166715121084143968278),(1182,1544765462205054998),(1183,2810143),(1184,26599578080260235488083990),(1186,2547999),(1190,1040432131183337622),(1191,9150593984536427307062),(1192,9150593972441799458873),(1193,8191286701821508403339),(1194,8191286716664982528139),(1198,8191196629828960985235),(1199,15973753047),(1204,999901932284985486),(1206,8191196638075298168971),(1207,122060220686486),(1210,118208238706835),(1211,837768498281513018),(1213,132504104575136),(1216,1035945575462789254),(1217,26599578080260235488075790),(1220,85769021038653),(1221,19647110820264355939139598),(1223,8781492448984833335435),(1224,968389382498336903),(1225,14508844000472858901004302),(1234,999917878962053270),(1235,12953452601),(1239,7121280982050149761170),(1241,1116998267818156087),(1244,13872496542762075086873),(1246,932333094467453063),(1250,1116999922856960055),(1251,113260436381843),(1252,279794095952431733781381193750),(1259,1013416029702013078),(1260,8855301948225745174700),(1262,8191327264457946112150),(1263,1013428127551529110),(1265,999912930287149198),(1266,8412728729038313152706),(1267,999917328870465671),(1271,106114684543133),(1272,16175055055),(1273,8191322758109539254407),(1277,1026944424931295426),(1282,1085489569880162502),(1284,12618009843415447429145),(1287,8855306449626147848336),(1288,71938244446040934288015515),(1289,8191075032088930558091),(1293,1013397337668722827),(1298,12986944727638752886809),(1299,136905573990569),(1300,122059885224090),(1303,1013431976714576017),(1305,16926990841650492131688462),(1307,12550815903),(1310,106115221397657),(1311,131406740816032),(1313,1040449725517127830),(1315,87971601817742),(1316,26599578080273431238426646),(1317,1396214294534086678),(1318,37783396393906147640672288),(1319,16926990841650492131721238),(1320,26599578134303431016497166),(1322,5903665248452677296264),(1323,55616491349509745386070151),(1326,1687630),(1329,123709958094881),(1332,123709555335328),(1334,10551929453568162258970),(1342,102816283877533),(1343,8191160601031942029459),(1344,15101296856),(1345,1040450275608510671),(1346,869296444452053046),(1350,710650429111635222223405711385),(1351,1013428124329910414),(1357,7637672708777528352904),(1359,132504104468625),(1362,7564079388915934544008),(1364,71939609680763667063554182),(1365,215421214094086426220741001247),(1366,111612980838539),(1367,1022624913892845366625987452950),(1369,12550815901),(1371,12618036865563303231567),(1372,15101264032),(1373,123709488177312),(1375,1026942224498704541),(1379,9187505488733100589209),(1391,12550750367),(1392,87971601793166),(1396,8781690632659353026761),(1398,10551929453568162258958),(1405,1121523315305160857),(1406,1892559),(1410,16926990841650492131713038),(1412,1085498367650832557),(1415,927841585306451985),(1418,6715331001493094449206),(1419,819734304602578998),(1420,16175055023),(1421,819734303528837174),(1422,9799024774),(1428,819754099772031030),(1429,12550750365),(1432,130855776895118),(1433,8191345260711358758966),(1436,869291496448450713),(1438,106115020095641),(1439,106114483224721),(1444,106115020071065),(1446,999912930018713742),(1449,1080987066475610142),(1451,4827785482278861670450123736801302),(1453,67707778714526292569571424),(1454,873796744135131270),(1461,968376734960574611),(1463,1040455773166624934),(1468,11031603344631304355874),(1469,132504104665261),(1472,963870386017198219),(1473,8486511180284925698087),(1475,1049465171377447046),(1476,1035947225669755014),(1482,279805581116675472230868787222),(1483,106114214731921),(1486,15033909344),(1487,12987070831177165439005),(1488,26296202859679909463449614),(1489,927828392241012766),(1490,1080977170870575134),(1495,564559297937638673671957897362),(1497,102816283967647),(1498,87971601784979),(1499,55012618834602977764950150),(1507,810742502202261534),(1509,864790096045736000),(1510,824256600088977543),(1514,1008919579114733632),(1518,999886538719502471),(1520,65289410570967669760229511),(1526,8264857502583775559738),(1531,1080977169931051024),(1532,999914579822854282),(1536,1116971880478941263),(1538,8191327246312849276982),(1542,55617118610871343442477204),(1545,131956429406352),(1549,113256811995153),(1551,549710667370013839713662861458),(1553,6494042137350181625991),(1559,123709958062113),(1561,1013431425616298014),(1562,1013431976446140561),(1564,711647912471945246),(1567,12483543070),(1571,1117015867252736089),(1575,1071953480082833547),(1579,9187347845151808798750),(1582,102816485163155),(1584,15503966383),(1585,122059884806237),(1587,8892199938323725557814),(1588,7121262966551994310710),(1589,15100805277),(1590,564568668182836499153134264473),(1591,113259362353249),(1594,1008925627905581208),(1595,136902150955161),(1598,1035941172315086919),(1602,7084252339176946802713),(1604,106115221414045),(1605,999912928475013255),(1608,130855776403595),(1615,68917073748281861346967709),(1617,124806650757288),(1619,8412557571359201657000),(1623,136902151102633),(1624,15101190319),(1638,1294366),(1642,1013416030842986649),(1644,810742502202212376),(1645,98967590600810),(1646,824254950418882710),(1653,1008905284121591904),(1662,3367548648892260790728930442054176270729756678),(1665,11806425149670160719904),(1667,1121523315305357481),(1673,106114617442449),(1679,123708548309145),(1681,1013416029702013070),(1684,8191228169869826711709),(1686,932347937874485393),(1692,8191228173170173534365),(1699,123709957603485),(1701,136902151151776),(1705,564568668182832001053346758809),(1706,68917073752787109503582361),(1708,123709823795354),(1711,75264044999740253321838752),(1712,75264044999740252650471581),(1714,14757953769650516557876),(1718,123709823656095),(1725,11142189240628413808657),(1728,2031736),(1735,1572928),(1744,163425615864559321056148537350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ae04980990f85 0x75a071c0e309f5 0x3041ea45ad8c2e 0x38c3f7880b0b5a) (w 0x206408e87c301ca 0xac0b481d7101e 0x38e0e481d302be 0x19403083850279)) (q (w 0x38c049c00d0126 0x7240e9815f0056 0x16b625987ee81c7 0x203c40c8c691016) (w 0x69c2cb45b183ae 0x203c40c80d100ea 0x34607181d703a6 0x3440eb80f90b61))) (q (q (w 0x72407180f50b56 0xe341d240d183ae 0x5d430b40e383a6 0x20642d6817582b6) (w 0x202c06881d7101e 0x74c29e81b2834f 0x16ac06441c983ae 0x69c0e487ef0b2f)) (q (w 0x202c068815b03a6 0x1fbc0ba8596834f 0x203c40c81a709f6 0x202c06881d703a6) (w 0x1fbc06b833882eb 0x202c0ba807509f6 0x5440eb880f1032 0x1cc07140d781a2)))) (q (q (q (w 0x3440eb80d7150a 0x68c25a87c281af 0x74c08e816101ea 0x16b40eb806d01ae) (w 0x20640398a851016 0x38e06881d7101e 0x75c3e180e50c2d 0x24c06880e3028a)) (q (w 0x38c0e980c90056 0x74c07180c88127 0x358407b839a81cb 0xf2407285ab0fde) (w 0x38c068880f1032 0x24c0b080f50852 0x3460eb80d703a6 0x10a406883a51015))) (q (q (w 0x74c06b80e30126 0x1f0c03182c08127 0x6a407d80f507fa 0x75c0e9880f1032) (w 0x2ca407c861681a3 0x2a12068c1d701a2 0x1fbc40583d50776 0x75c0e980d1162a)) (q (w 0x30c02080390086 0x20642598093017e 0xf62020c1d7101e 0x16543f7880b029a) (w 0x2fe04981d30b4a 0x74c02084110199 0x16942ca87ef1016 0x2a140b1404183ae))))) (q (q (q (q (w 0x2064020807500e6 0x202c0eb81d3101e 0x2fc2d285950fde 0x55c63483d48083) (w 0x1d60eb81d301f2 0x1cc0628a8507a9 0x202c03a80410366 0x24c2d285950fde)) (q (w 0xf62020c1d703a6 0x354c40a407383a6 0x1dc4f787a303ca 0x1cc54281b3057a) (w 0x75c0e9880f1032 0x2cca03ac0410e76 0x1d4049c80b03f6 0x1d6020873b03a6))) (q (q (w 0x7ec40a8d1f0a75 0x203c40c880b090e 0x1d4020873b03ae 0x30e29e857c817f) (w 0x1ab458a89530f85 0x1e8c17881d3018b 0x1d4061881503ca 0x10439d8819101e)) (q (w 0x205458780bf03ae 0x75c03a80bf0186 0x10439d8819101e 0x319c2b18c1280eb) (w 0x1041ec89ef02b6 0x72c03a81a501f2 0x24c0eb811d03a6 0x74c08e81cb034a)))) (q (q (q (w 0x75c03a80410e76 0x2fe10a88148127 0x10439d81fb1809 0x74c03a81cb028e) (w 0x202a061c1d702ee 0x72c0a280c307b2 0x75c0e9809302ee 0x79405f409380ea)) (q (w 0x203c0eb80930f46 0x24e020873b1032 0x203c40c8c6d14c5 0x1e8a05fc1d703a6) (w 0x2fc40a81e5018a 0x1cec03a80f50126 0x1060eb81d30082 0x2d2434a840b1651))) (q (q (w 0x244a03ac1d703a6 0x1d4405881503ce 0x10203ac0410002 0x249a020c0750a82) (w 0x75c03ac53503a6 0x1cec63485a28127 0x20540fc880b03ee 0x2fe020875f0126)) (q (w 0x1e8a061c48105a9 0x7e40f0880b13de 0x316020875f03ae 0x5ec27e80c10351) (w 0x1cec3d18c890692 0x7dc0f080c51016 0x75c0e9881503f2 0x24c05f80410ebe)))))) (q (q (q (q (q (w 0x24e10b83b28083 0x217a05fc54d1631 0x30600580110c5e 0x316119803902d1) (w 0x3361c68393001d 0x3463ec81e5002d 0xf641478349001d 0x1a5c3e540d787b6)) (q (w 0x38e2a8852b0932 0x7aa072c12716b5 0x321442340f783f2 0x1eba07bc17301ee) (w 0x25d43ec40fb874e 0x4762a886970542 0x49e3cb81f10e9d 0xcbc07680e70949))) (q (q (w 0x7ec3e540e788b2 0x57a0a8c0170fb2 0x814609403d807a 0x5d6212873682bf) (w 0x1fda0bbc62d115d 0x14d42b141a38a8e 0x5de0bb87f2834f 0x5da0e4c54d12d1)) (q (w 0x5de126824f0492 0x5dc095857d0519 0x8dc1db810a83af 0xfa401580a516ba) (w 0x18bc3ec41eb81d2 0x92648a809703e3 0x156a126c09708c5 0x152c26a424f8ce2)))) (q (q (q (w 0xb062a58d46851f 0x4f21a4c803079d 0xa3e26e80e9051e 0x118c287843b1aa9) (w 0xcc2a580b707d2 0x1374074813d0056 0x11543a7439b82ee 0xb343ab43a58f6a)) (q (w 0x236a166c5df0c5a 0x19c40d643cf8a0a 0x10460a283d88817 0x97420886610815) (w 0xcc1cd80b70962 0x1374074813d0056 0x3144ec440b83a6 0x5dc25084a702d2))) (q (q (w 0x10460e981ac818b 0x51c004829309c1 0x3141fe841101f2 0x143c21d86b1057a) (w 0x118c06480cf0a2e 0x2dc1f481d30816 0xac0198025000a 0x176c2e980e9027a)) (q (w 0x3160bb84dd051e 0x145c149c3b50631 0x176c0028463054a 0x4f40158033004a) (w 0x9626e828f01d2 0x11f4152c62d0ead 0x178215ec47d0e9e 0x1d3c460825905de))))) (q (q (q (q (w 0xaf405d42ef903a 0x11f415282ee857b 0x1cdc205c3230176 0xe6c3c9810116a6) (w 0xa3c2eb85db0ba6 0x9601280c509ba 0x1b1a062c2ef1191 0xad4012428f81a2)) (q (w 0x1d043cd82ae804b 0x1cdc3fa8083011a 0x1361d0804d0a16 0x93a157cb5d0039) (w 0x154c4aa42ef8a9e 0x82468f81028737 0x5dc07483e90272 0x15840e082ee8207))) (q (q (w 0x942a984bf0986 0x202c01688528383 0x1e3431686350ec6 0x74c35f83830846) (w 0xbf451f86e71a46 0x12e4287851708fe 0x93c26884a107ce 0x135423187370ba6)) (q (w 0x2ac019811b1916 0x4040e087930206 0x942a980e90902 0x4e2016c4dd02ee) (w 0x942a980e909aa 0x174c0e0c4dd0207 0x12fc261844e849f 0x2e5439b424f849e)))) (q (q (q (w 0xf8c05787c30d92 0x404375883106fe 0x4b426e80e907d2 0x93c21f84bf004a) (w 0x2bc2eb81c0815f 0x215449d87788383 0x40a177c825118e 0x2132057c4dd015e)) (q (w 0x18b405c831f1392 0x40e00e80bb0bbe 0xbf6081877305dd 0x40405785db0e6e) (w 0x2be26e824f0382 0x135c0e0c2bd00fd 0x2ac28b81cd0416 0xb42a980e90272))) (q (q (w 0xad401280af09ba 0x46c21f82ae8157 0x2ae01283e90156 0x2ac32880e90215) (w 0x2bc3288564815f 0x1bda057c3e90156 0x1364462804f05be 0x14742918605129e)) (q (w 0xd3c423420b8f26 0x20545c18951114a 0xd641c186270416 0x8140a58149063e) (w 0x40409c8a37040e 0x154c0e6802d01d2 0x176c39b85d3004a 0x13740558b310bae))))))) (q (q (q (q (q (q (w 0x2ac2e680af000a 0xb601281eb0632 0x940e280ab08c5 0xcc08540ab805a) (w 0xb40c7818d0156 0x7aa016c02501d2 0xc62019c025038a 0xcc0e680ab831e)) (q (w 0xb40e980250aa6 0xeec5a4800e804b 0x5dc2ab402d82ee 0x2be05285188067) (w 0x153c21f81830a41 0xb44002813d004a 0x18403880c881d3 0x13ac27882131826))) (q (q (w 0x1c40d481770022 0x440a3814f09d6 0x140998213027a 0x1c60bb80e905a2) (w 0x14099814d1479 0x1bc06640c985a2 0x4cc10980c902d2 0x5dc03882d1000a)) (q (w 0x3262a1800080df 0x28f2085c55d1825 0x14099806f028a 0x694085406f85a2) (w 0xa4417f81690192 0x84c1c98b9707aa 0xbe40668a3c8217 0x5dc00282d1176e)))) (q (q (q (w 0x3242b08c12828b 0x42c0308213028a 0x3a4038806f00ce 0xb44002813d0266) (w 0x3260bb821880cf 0x1bc085802d00cd 0x4f409980e900e2 0x1c3a016c2d1000a)) (q (w 0x25ec06640678726 0x4cc109802d147a 0xb60bb82d1000a 0xff2037c4970631) (w 0x5dc275407182ee 0x42e0bb84e681d3 0x4a0a2c17709f1 0x5dc007401382ee))) (q (q (w 0x260bb8008801f 0x2afa0a3c17709d1 0x5dc563414b82ee 0x4de0bb8136829b) (w 0x329a0a7c177175d 0x5dc216416982ee 0x6960bb84a4831b 0x10720e2c1770d41)) (q (w 0x5dc1cf41eb82ee 0x8660bb89fa8417 0xe42127c177193d 0x5dc2b3429182ee) (w 0x8560bb8214855f 0xe1a10dc1770435 0x5dc13942bd82ee 0x58e0bb816284e7))))) (q (q (q (q (w 0x8ca16fc17707a5 0x5dc210423382ee 0xe1e0bb83b286ff 0xc0a1c8c1770729) (w 0x5dc13d430382ee 0x96e0bb825a84f7 0x15a21cac1770955 0x5dc1a1439f82ee)) (q (w 0xb860bb82e08687 0x9e210fc177043d 0x5dc6af427982ee 0xf4e0bb857c8767) (w 0x332049c1770125 0x5dc06b40cd82ee 0x39e0bb80e681af 0x30fa0bbc17713c9))) (q (q (w 0x21d21eac015000e 0x940dc43e78c5a 0xff60a381b99506 0x10460a5817f0359) (w 0x6ea1f3c3e710cd 0x1afc33d83d10322 0x3262a180c88323 0xbec61143f187e2)) (q (w 0x4960928838883b 0x742210c5d31215 0x7743d34423825a 0x77e0ef87630e7e) (w 0x10b63d4874b0ec9 0xd42060c0150181 0x115632c843b888e 0x8e422cc1930631)))) (q (q (q (w 0x69426780eb0826 0x15244b7801d056a 0x89e10e82268827 0x72243c3050695) (w 0x150410f449981d6 0x63608c818c843f 0x15842a1824f0abd 0x24aa252c5430943)) (q (w 0xf9c15144a78442 0xe1f380028547 0x1ba2255c3e70ca9 0xf9c1f744b387ce) (w 0x12d61f386ca87df 0x33f225fc3e70c95 0xf9c6d044c387ce 0x36e1f380da899f))) (q (q (w 0x8226ac3e70fc5 0xf9c269402187ce 0x1a61f3806889a7 0x275a1f3c5810769) (w 0x1aa452544d7825a 0x13862ff86f705ba 0x1cda273c58115bd 0x6d413f44ad895a)) (q (w 0x9fe2a48588836b 0x3ea016c00d0059 0xb444d740fb836a 0x13a62a88696836b) (w 0xe5212bc2570c65 0x176c1b143958a8e 0x13ae2a4859086c7 0x1121bfc54b06fd)))))) (q (q (q (q (q (w 0x3407e4045848a 0xadc012852081fb 0xc62038030848b 0x10fc2a580a713c5) (w 0x101e4ef8218814f 0xc7c041879b0361 0x177c00e86d90226 0x101c0958793199a)) (q (w 0x12040128535056e 0xffc2eb85210a3a 0x10fc2a5846308ce 0x44053873709ba) (w 0x175c2058ccc88cf 0x102e053873709ba 0x177c20581131999 0x102e23384dd1922))) (q (q (w 0x10fc20583850f25 0x152c12284670962 0x10fc2a5871f087e 0x102e5c48462848b) (w 0xc8e39b83230f5d 0x118c3b0842f0c45 0x1eea027c66b009e 0x188c4a784d90226)) (q (w 0xffc5c384b7097a 0x134576442f8f26 0x10bc231404d94da 0xd6402786ef0dbe) (w 0x1e4c2058323003a 0x174c0538005056a 0x175c28e85230902 0x9415b84dd1662)))) (q (q (q (w 0x13e21f854b0a42 0xc7412e80330631 0x9415b8245009e 0xce21f854b0a42) (w 0x177c33d86a90099 0x12f43738ccd0632 0x1e4c1c583ff069a 0x101c23183d303ae)) (q (w 0xadc01985350a66 0x14742eb8481004a 0x342a58b310a42 0x91400884dd087e) (w 0x29a454d86f08067 0x260421883f50816 0x2cc42eb8385000a 0x10fc019854b049a))) (q (q (w 0xb9408182ee809b 0x85c10880cb069a 0xbf2027c1d300da 0x14fc2808c35069a) (w 0x1cdc02681d3009e 0x102c26e80a704be 0xfd401282b70a3a 0xe1400289810862)) (q (w 0xb8c1268b310bae 0x10fc019854b0a42 0x23fc0f280b08067 0x59c0668b09173a) (w 0x18c124831d076a 0x2e1c26e813d03a6 0x34218845f1712 0x25c05280051302))))) (q (q (q (q (w 0x3fc146404d8066 0x69c026404f83a6 0x2e241fb8431009e 0x4f40e980971302) (w 0x29426e8005001a 0x10dc0a5404d8066 0xe5c1c985bb035e 0x92426e813d02ce)) (q (w 0x974502800d000a 0x1640528097063a 0x13421f81d30066 0x28f2027c54b0022) (w 0xe42065c1a902ae 0x6d424840ff8a96 0x5341a28a0f076a 0x3fc1fa80cb009e))) (q (q (w 0x92418e825d140a 0x3400880050a96 0x18c04b80a7087e 0x74c01980a500b2) (w 0x74c160400d809a 0x14cc1e9404d801a 0x134095828d0a8a 0x25c008854b001a)) (q (w 0x862006c033014a 0x29c008854b0062 0x10fc2a5851d0bae 0x3fa018c033014a) (w 0x175c018825d15d2 0x25c21f854b001a 0x10fc1c28033014a 0xc616680c4801b)))) (q (q (q (w 0xc601881130bbd 0x177a026c43f0709 0x2814027c3ff0db2 0xcc04b807d0062) (w 0x12040268793001a 0x137421f854b0a42 0x1182018c0a70e6e 0xcc03e8031009e)) (q (w 0x13426e8793001a 0x10fc2a585210902 0x116401980a5199a 0x2a34557846a801b) (w 0x2354018c10711b6 0x190c000877908e2 0x22ac0f383cf113a 0x11c401881248067))) (q (q (w 0x22743218779120e 0xb4442a81e71116 0x152c2a0877c8063 0x17fc1a282d4809b) (w 0x1b340b4404f8902 0xd9c4498361107e 0x337402688d510ee 0xcc45583cf0062)) (q (w 0x222c02f82d110aa 0x15042a687bd0a96 0x22c25540978a92 0x11bc25a84b309aa) (w 0x25c09d8445092a 0x404088810d009e 0x238436f8571156e 0x79c46d87f1117a)))))))) (q (q (q (q (q (q (q (w 0xf3c44582d110aa 0x1ef42a088ab00be 0x22742a588c70a9a 0x263c087404f8a92) (w 0x25c346883f022e 0x167c30d83671126 0x1c6c63783090bd6 0xc446d864310ee)) (q (w 0x222c16888550066 0x1504455805f079e 0x13446a854d0f7a 0x13e02785490a96) (w 0x31ba045c32b1299 0x4844998c4f0612 0x13c135808b022e 0xcc018804d11aa))) (q (q (w 0x1ef432182d110aa 0x22ac2a5888b0a9a 0x15042a4805f079e 0x162c0c887208063) (w 0x105c2cf8b57018e 0xc2422e82bb0bd6 0xf3c2a5864318de 0x79c2a4889d0226)) (q (w 0x1504455854d0f7a 0x236c018882506de 0x87454f403380be 0x15ca026c8ab18de) (w 0x1c84129867b0c7e 0x17ac2cf861b11f6 0x1de40f0837118de 0xcc42a8307009a)))) (q (q (q (w 0x15343de889d0c86 0xf3c46d88ab0a96 0x20942a0854900be 0x115433a40338062) (w 0x2443bc892106e2 0x44c45587370002 0x21541598780809b 0x79c19b87570ef2)) (q (w 0x22ac3de81e503c2 0x1340198718809f 0x152c44587bd113a 0x152402f88db1156) (w 0x15342a08031104a 0x15cc0f785ea8067 0x2bb439b807d0612 0x19ec37f88d50d16))) (q (q (w 0x1b9c371875708e2 0x231c63e857108e6 0x2094089804f0066 0x22ac02f88db0062) (w 0x150444e87bd1116 0x190c2a4854d0a96 0xce15a851a8063 0x2a92026c28701cd)) (q (w 0x187416a404f8072 0x25e104839e8117 0xed2052c5ff0185 0x29e0bc8a7d0686) (w 0x34c25d801b00d1 0x199432e86e50286 0x6e08285a70d4e 0x25ec5a4806703fd))))) (q (q (q (q (w 0x1a62aa831d03a6 0x25bc33c84f10265 0x41452740c38a92 0x7843dd40c586e2) (w 0x61404940c78eee 0x2e92065cc3f0127 0x155418e81d3153e 0x19411d40ff83c2)) (q (w 0x132469c852101ce 0xb442a4817b09fa 0x1452081c975056a 0x41e1f984e912ea) (w 0x43607f81ed03a6 0x43415781590205 0x3fe07f82d103a6 0x15540e9810701f5))) (q (q (w 0x28427e410383da 0x5c29389bc820f 0x14ac0578107021b 0x41e0fb81d30a92) (w 0x78461f81850349 0x43e07f8103020e 0x186c39086a90875 0x1f743a341118b42)) (q (w 0x4cc21087b70222 0xdc418e854907aa 0x43c08082d10082 0x31c0f081e30aaa) (w 0x31e07f8103020e 0xf6418e83bb18ad 0x15540e980ff874e 0x432081c0c703c2)))) (q (q (q (w 0x15241f9852b015e 0x20ac3c240af83a6 0x13a448381cd04c2 0x152408180af0142) (w 0x2be0f681f703a6 0x1e641e18d4b0751 0xe8c4bb410383a6 0x40c39c83bb038a)) (q (w 0x241c0e980c70f32 0x25ec3a983e08207 0xfcc057873917ee 0x74c0fb80c70206) (w 0x74c0f080c701fe 0x2be2aa816f0aaa 0x31e295854904c9 0x39402c83af01f9))) (q (q (w 0x32242a481cb039a 0x16605781d302f6 0x2dac5f68a130fb1 0x39627485490742) (w 0x1e440f4811d0e91 0x2bc05c81d300b2 0x25d411d80e680b3 0x74c27482d103a6)) (q (w 0x13a45b58b1c81fb 0x74c15081d301fa 0x2c40f483c081fb 0x1272058c0fd0172) (w 0x14ac16883eb07d2 0x13b41ca40fd83a6 0x152405880fd0ac2 0x2c72058c05903a6)))))) (q (q (q (q (q (w 0xe1207ec18f09ae 0x63c0e680fd00ca 0x1640588b6b0a92 0x74c689405983a6) (w 0x1ea40ee87428163 0x3f40e984a481fb 0x164058828d0172 0x30a058c0af00fe)) (q (w 0xb44064800b002a 0x1b406b81a88187 0x35c62e87d881af 0xc2c1888ceb004e) (w 0x141568586804f 0xc440618ceb004e 0x16a40618b9d0616 0x2c402c80af03a6))) (q (q (w 0x13b46198a2e804f 0x2be2a48c350a92 0x2bc0ea878b0431 0x9c05c805901f6) (w 0x15242768c34815f 0x2bc2a48a2e8163 0x16401380fb0162 0x74c29e82bc804f)) (q (w 0xc7414680b901fa 0xc742af8059004e 0x74c2a48059004e 0x1660e98729004f) (w 0x2be5a483bb04a1 0x9a058cb97004d 0x4dc1d840c3862a 0x295a07ec30b04e6)))) (q (q (q (w 0x60406b40ff8246 0xe3407c80ff0486 0x2c40e980af01fa 0x35e01380c30616) (w 0x5f4009832704b5 0xc2c058802701ae 0x10c20840d78186 0x6a207ec0f90642)) (q (w 0x3f4121806d0306 0x1b61c680f901fe 0x1b465182d101cd 0x74c01380af01ae) (w 0x1b6061830b0162 0x67c5e381db19d5 0x74c5cb80af967e 0x1b60368059004e))) (q (q (w 0x1ca058c5931145 0x9c0368073871a 0x9c02c838f00db 0x5406887a88187) (w 0x22068c00b0022 0xf60918233007a 0x9c08c802d051d 0xb602c806d04ba)) (q (w 0x9740c1817f051d 0xa4242807081af 0x1dc0748161007e 0x6cc06b8123007a) (w 0x9c0e98549035a 0x16403680d104ba 0x48c5f040298186 0x16c066403d89ea))))) (q (q (q (q (w 0x131c24683db051e 0x35c0b181610862 0x14e427a803d005a 0x9c0e985490296) (w 0x16403680d104ba 0x1a467540298052 0x16a4189825d061a 0xf602c806d0186)) (q (w 0xb601381230059 0x1640368a3d04b9 0x34147403f804e 0x3d42668c13081e) (w 0x164036825d007a 0x9c014803f02b6 0x3032014c02d0a92 0x3840098b390726))) (q (q (w 0x8ec11c832e8027 0x1242009c0610026 0x138a016c23b0472 0x4c271403d8892) (w 0x152408f896f0a3e 0x74c0138029007a 0x13dc17a82dc8027 0x90419680eb04c6)) (q (w 0x138c030803d0026 0x47c4b7851f03a6 0x4e2a480270052 0x4e0098073004d) (w 0x9e2a484f10595 0x264044812d01a9 0x8c01380298026 0x74c2a4812d0396)))) (q (q (q (w 0x10a42788028804f 0x8c09681d3004e 0x1d340fd88a08047 0x8c0e740279096) (w 0x8e09681d30a92 0x132c2ae85110395 0x5da014c12d0a92 0x74c2a4855f0016)) (q (w 0x167401480130b3a 0x4c0e98099005e 0x7a43c340238046 0x73a014c6870e7e) (w 0x4b40e985490046 0x42c1f881de8047 0x764199800b09e2 0x3a2017c0230026))) (q (q (w 0xbc1638915009e 0x2c00981d30342 0xbe22483330046 0x93c0a584f5058d) (w 0x4c0ec8333005e 0x77a011c0230016 0x2e2017c69d0192 0x2692014c0130052)) (q (w 0x7d405c83e309e2 0x152400888410e86 0xb6c39b403d8026 0x9601284c4807f) (w 0x2952017c42d005d 0x52c0f8804300ca 0xcc1c28a29031a 0x74c2a48185056a))))))) (q (q (q (q (q (q (w 0x245411e82c70046 0x10e18c80130182 0x10c009802f0a1a 0x7d45478cd8805f) (w 0x2cc121823f0482 0x1f2c212803d002e 0x74c18c802f16d6 0xe0200bc0230026)) (q (w 0x5c286847f0a6a 0x2dac01180130f96 0x5e18c802f03a6 0x72c08f84a10051) (w 0x5c008818b1436 0x74c18c802f0a92 0x34b435983e2802f 0x5c1cd87cb0346))) (q (q (w 0x74c18c802f16d6 0xe02014c0230026 0xe6c3e580290a1a 0x2dac0118013002e) (w 0x5e0e98319005e 0x47c07282570395 0x74c2a480f70112 0xc6401780230026)) (q (w 0x7e40714023802e 0x1f040b9859d018e 0xc6401780170046 0xb2009c1d30026) (w 0xa8409340178486 0x1dc2011c1d3014e 0x7b438581cb0236 0x1e5c2a68023031e)))) (q (q (q (w 0x740e98331014e 0x6d40c48a7e8047 0x740e980230092 0x2d245cb8cda8047) (w 0x7843a787710776 0x8c3da80b103ca 0x132409440238aaa 0x13240ae4029976a)) (q (w 0x7cc3cb80290662 0x213438b87350e2a 0x74c2aa801d0046 0x81c2a681948047) (w 0x745da81b48053 0x306a017c3a1040e 0xa43a782070d5a 0xf6c17f8cda807b))) (q (q (w 0x81c2838b3d022a 0x1c2c1cd8c1a8087 0x20dc01e804312ba 0xa43a78207005e) (w 0x2cfc0338cda8053 0x220c239874f043a 0xd142a4846513e2 0x128c0918990805f)) (q (w 0x741d582b5001a 0x39c01788c910d2 0xeaa017c2d1068a 0x48c08c870b001a) (w 0xbc2a487db1192 0xf452183aa807b 0x15243ed88c9056a 0xcfc0ce402f805e))))) (q (q (q (q (w 0xd5413e83790682 0x19cc33781130b96 0xf653686750cb2 0x11dc23c82f71191) (w 0x336c2bb82ac8087 0xed40d782b900ba 0x84c5598185081a 0x148c29687970632)) (q (w 0x1abc2694049919e 0x146c0b5803d0086 0x1e5c00e831f06b2 0x1554456800118ee) (w 0x207409f83c90046 0x12401487b505a2 0x136446683970c4e 0x10e268802f112a))) (q (q (w 0x89c3a784730495 0x13644668043009f 0x344a021c02f112a 0x220c239874f043a) (w 0x146c1bb80598a96 0x29b425c816b0902 0x1bdc377867b0dbe 0x44c01180430ab2)) (q (w 0xb4440e802f112a 0x10e02480290f6a 0xffc2008b4d1105 0x16c63088c080b7) (w 0x12ec576807d00b2 0x1bbc36f86f70cf6 0x44c02480230ab2 0xa43da82d1103a)))) (q (q (q (w 0x7202cc02f112a 0x1a2c20182590456 0x120c1f680590e6e 0x12fc00186cf0db6) (w 0x12ec028801f01ba 0x1b7c5768a6d0972 0x1bdc377867b0d52 0x44c01187e10ab2)) (q (w 0xb4440e802f112a 0x12414080290f6a 0x28a40b5803c8007 0x134c18f83590d5e) (w 0x1e5c29f8443003a 0x1554456800118ee 0xb4440e83c90046 0x12401487b5027e))) (q (q (w 0x23341cb8627095e 0x1344017889509b2 0x233402780430006 0xbc44a800309b2) (w 0x2c642ed83fa8007 0x138409d401f8c8a 0x18dc4dc40298ab2 0x24dc379871b0cd6)) (q (w 0x42446783510d4e 0x1dc41b88023112a 0xc7c168881d0006 0xc2aa8289003a) (w 0x2332017c01f0a92 0x7e00f802f00be 0x27ca017c05f0c89 0x4040848895066a)))))) (q (q (q (q (q (w 0x24c3cb403d903a 0x11f43a788cf173e 0x1bcc2e988c90046 0x128c01e83550d4e) (w 0xc6424b8869001a 0x96400187710c86 0x207400f87371182 0xc7c168802f0bae)) (q (w 0xccc144402f803a 0x34251802f09a2 0x1554434801d0632 0x139c385402f8006) (w 0xa2419a8333183e 0x17c00e82d109a2 0xc644348007092e 0xc640c983e6807b))) (q (q (w 0x1f4c02b88ce8087 0x63c0c287b50f2e 0x2074011804309d6 0x7c39b877105a2) (w 0xf418c802f1106 0x1a62021c5550006 0x6143da879700ae 0xc3b88023031e)) (q (w 0x1f32024c01f0e6e 0x282431386e706ce 0x1104240835918ea 0x42418f855517f2) (w 0x233c0248605155a 0xf402188950212 0x155400e805f0632 0x1dc4168881d0046)))) (q (q (q (w 0xbe01788830006 0x51c13d83f70415 0x197406984ce807b 0x1a9c028808d0cca) (w 0xc7c0628351160a 0x41448388371566 0x1cdc01187e10f6a 0xb4440e8371003e)) (q (w 0x1dc401788cd09ca 0x11b200fc7970006 0xc017801f0402 0x127200fc06f0f2e) (w 0xad41a280ed031e 0x22543da8413034a 0x20740808109020a 0x10e001877105a2))) (q (q (w 0x10ac22283ef1ac9 0x26e430d80f301e2 0x5040a18559173e 0x24dc33286f30e36) (w 0xa0418f83510d4e 0x1262728371003a 0xbc466801f0086 0xb4440e80030ee2)) (q (w 0x311a00fc023115a 0x1cda011c54900be 0xc7c1b94043854e 0x13e12c852506aa) (w 0x4ea011c5410045 0xdd4526877f0c72 0x1bbc24085e880af 0xafa014c5590052))))) (q (q (q (q (w 0xce202cc31f127a 0x15c018405b89ba 0x8c2a4879305d2 0x18d43e2801a80af) (w 0x364024801f063e 0xdc44138c3f003a 0x8c02d82e900ae 0x15242a6834d0f26)) (q (w 0x9e4170401b89ba 0x15e26e85de8093 0x28244dc849f0331 0x1994372871b0282) (w 0xd4402886a7126e 0x7418f80c51466 0x8c6c083710052 0x15341a687930502))) (q (q (w 0x6c1d084dd0a92 0x6e2a68ccd00ae 0x122011c37108a9 0x1f439b8b9d092e) (w 0x19d41ae8aed0d16 0x21ec42f86430046 0x22a42a687af0a96 0x15341a6801b102a)) (q (w 0x6e2a484dd0f26 0x190416380cb0639 0x6c0f681e10a9a 0xc740498b9c8047) (w 0x8c2a682c701f6 0x17c05c85410036 0x8e17185828037 0xa60c8825306a5)))) (q (q (q (w 0xb3a017c02f1145 0x2aa202bc22f045a 0x1524321800905be 0x190c354802880b7) (w 0x17612381ea8053 0x15c202dcca300b5 0x15d2030c0290dce 0x8ec1af83990a26)) (q (w 0x163c2e48bcd0bce 0x122033c01b0002 0x14dc60080498c86 0x6c00084d910e6) (w 0x1a624b85490f26 0x11cc3a7862d0061 0x12404d81c280db 0x14dc0244073901e))) (q (q (w 0x254251407790e6 0x2d5a024c0490136 0x1241f583e5138a 0x1a4036807300ee) (w 0x19c00d80010c86 0xc6400e8331092e 0x2c6a034c54b14ba 0x1a4089881100e6)) (q (w 0x424b801d0662 0x19c3c9854b0036 0x30e2034c3190a92 0x11c24b801d0092) (w 0x403480478f52 0x1a618c854d0036 0x7433a80490679 0x25442298455092e))))))))) (q (q (q (q (q (q (q (q (w 0x217c3d7887b102a 0x6c000806900db 0xc64033854d0a96 0x26c508856480d3) (w 0xa9c414808105f6 0x1ce00d80010c86 0x122a034c05f00d1 0x2ca4180830f131e)) (q (w 0x2c6c03983450796 0x6c0008643101e 0x206034831900ce 0x1d3439f872500c1) (w 0x1e4c0898c0108e6 0x271403040a78a92 0x1dc024884110ca 0xd141e5801d014e))) (q (q (w 0x6c00080810226 0x19c2a480690f26 0x29430c40498632 0xd1437387210972) (w 0x66c26c81130052 0x12442188891022 0x1e4c2a5801b0002 0xc64033854900d2)) (q (w 0x153400d8001008e 0x6c000806d0632 0xc64033854d0a96 0xc3c294402980be) (w 0x2454039854b00b6 0x7640c2805d0182 0x418c854d0052 0x1c3e540478036)))) (q (q (q (w 0x9d45e5898f061e 0x1cc666864303ce 0x61402e80c1122a 0x6c000831903b2) (w 0xd2a024c54d0052 0x7c42518305068a 0x33ac180830f131e 0x1cc02e80470092)) (q (w 0x76448a80c1030a 0x432183190052 0x2bb2000c54d0036 0x18b4001402988f6) (w 0x1fc000801b0062 0xe3ed80018a82 0x191200dc23516dd 0x463040318002))) (q (q (w 0xb243f240478e6e 0x5dc1054049845a 0x76202dc5310a66 0x458c405d80ea) (w 0xd2c18d823880bf 0x87c3ab40618002 0x1a604d873680cf 0x1f7c00085d30899)) (q (w 0x2774038406d8002 0x15c010407381d2 0xbcc1e840218cbe 0x16bc038405786d6) (w 0x1de0008c3480eb 0xf2040c221073d 0x6a01ec2b510c2 0x4253401b8476))))) (q (q (q (q (w 0x464091801a8137 0x2960008c2e8037 0x1dc51784ff0431 0x7c45140a78002) (w 0xd4c19d80da803f 0x14412c808d06aa 0x94000807280a3 0x4038840501d2)) (q (w 0x6dc02881ba804b 0xe72039c67b0d52 0x40e540b18002 0x30e000851a8183) (w 0x1422063c00113cd 0x451440c98002 0x33600085848197 0x2f72068c001183d))) (q (q (w 0x45fc40d38002 0x35e00084f281ab 0x27206cc00118c5 0x426d409d8002) (w 0x376000831a81b7 0x25b2070c0010879 0x43d040e38002 0x39e0008d2881cb)) (q (w 0x852074c00105e1 0x410d40eb8002 0x3ce000852e81e3 0x12a207ac0010649) (w 0x41d940f78002 0x3f600081d681f3 0x30a000c0010065 0x16cc1ad403382d6)))) (q (q (q (w 0x174c20d837f1502 0x2b605687368187 0x2ca054c0a90e6d 0xb0c15640b38586) (w 0x40e155873681ff 0x1cda083c2d90e6d 0xb5c39b4095812a 0x43616987368217)) (q (w 0x1cda087c2f90e6d 0x53c39b41118ad6 0x28e0518736822b 0x2d208bccaf0e6d) (w 0x32c439b40b58586 0x47650887368233 0x1cda071c0e30e6d 0x7ac39b405f80be))) (q (q (w 0x4866898736823f 0x9da092c2c30dad 0x55439b41278586 0x4ae16181348253) (w 0x1cda096c1310e6d 0xc0c39b413186c6 0x4d628587368267 0xd2209ec7d50e6d)) (q (w 0x2fc39b41418586 0x50e20e8736817f 0x27a058c0b10e6d 0x1c8c570409f8026) (w 0x52e00981d30182 0x7620a6c0a7162d 0x13dc0dc414f81d6 0x174c24d838882ab)))))) (q (q (q (q (q (w 0x4ac03280b282af 0x5ec52384c90182 0x11fa095c2030a6a 0x5663f684ff0432) (w 0xc620adcb2b0631 0x128c18c415d881a 0x58e0c2831882c3 0xc620b4c3ad0631)) (q (w 0xec418c416f82f2 0x5de1db831882e7 0xc62021c0430631 0xcc418c41038206) (w 0x5ee154831882f3 0xc620bec9070d45 0x122418c40cd819a 0x60656f831882ff))) (q (q (w 0x14a0c1c48f0631 0x47418c4053920e 0x36e06d8318823b 0xc620a9c90702a5) (w 0x38418c41858c56 0x38e071831881c3 0xc6208fc11f0631 0x159418c40e781ce)) (q (w 0x62e16283188313 0xc62092c1250631 0x9a418c40f381e6 0x37e48380de831b) (w 0xc620c7c72b0631 0x2acc18c40f581ea 0x64e2bc83188323 0xc620caca370631)))) (q (q (q (w 0xa1c18c4199870e 0x5960b28318833b 0xc620cfc5870631 0x1c18c4135826a) (w 0x6865d98318800f 0xc620d1c2570631 0x12b418c413d827a 0x5d60ba8318834f)) (q (w 0xc620d4c39b0631 0x24c18c41ad8392 0x14648380508127 0x11a2039c90700e5) (w 0x58424341af8812 0xdbc42a413d827a 0x4a413641b38c5a 0x2b401a8468836b))) (q (q (w 0xd600e81610262 0x13423280f70059 0x31c01f402d856a 0x45422c81610892) (w 0x37201fc2b50526 0xad40168611084e 0x3332026c4650926 0x1b9c33d85df15da)) (q (w 0x37602f81b4818f 0x192207bc1690039 0x6bc03841318346 0x14c41718d588347) (w 0x126c05681a2835f 0xa4c1a2895f027a 0x3740d7837d001a 0xad41a283c4815b))))) (q (q (q (q (w 0x4f20d1c0dd035e 0x4bc373413d8206 0xffc25e8ccd0bbe 0xd341b38295006e) (w 0x1e4c66a83d7016e 0x6be10f8296825f 0x1b9c35485a706ae 0x44c36c84bd010a)) (q (w 0x333452e828b0bbe 0x47c1ef831f025e 0xc4083810d0216 0x12040d1879301ba) (w 0x2b40d3800501aa 0x21607b80058526 0xdf400284990069 0xcba01ac085026a))) (q (q (w 0x177a01fc19f007e 0xc7c1eb8ccd0652 0x1e4c0cf816b0922 0x1424c8085007e) (w 0x43c096403f868a 0xfe042819f007e 0x172c23a81af0171 0x297405d85df018a)) (q (w 0x26ca062c7931b02 0xc7c06240f78366 0x21401f816b02e6 0x1401a8345009a) (w 0x4ca01acccd01ba 0x21400e811d02ba 0x1600280350afe 0x37201ac1d30331)))) (q (q (q (w 0xd40ec81d318d6 0x14cc07e4035800a 0x3740e98121124e 0xfe01a8163000a) (w 0xd401f816303b1 0x45c0e24005800a 0xd9201ac1650086 0xa4a01fc2b501ae)) (q (w 0x9fa01ac005006a 0x216080834d09de 0x293a062c4ef0665 0x177c18f8115134e) (w 0x5fc0b58ccd003a 0xd4018811101da 0x374002809b010a 0x26e14c85bc806b))) (q (q (w 0x134427783b90f25 0x3e40a480e481af 0xad40d2832f007e 0xea01fc4ef10c2) (w 0x4f408681c500f6 0xa4c08880430206 0x25403481608077 0x71201dc3df0076)) (q (w 0xa4c02182910c9a 0x14cc10c803b044a 0xd45408ab90a6a 0x14018811102fe) (w 0x26c01b403581ba 0xd541b382530c4a 0x2c7418f83590b4e 0x1f4666801d0bbe))))))) (q (q (q (q (q (q (w 0x35c37380c70d52 0x32c07080db0902 0x86420a8085016e 0xd427f8503028a) (w 0x46402f803f0f26 0x37400280310222 0x4dc0a1808e806b 0x18a41aa85b704a6)) (q (w 0x11d433a83670cb2 0x177c0898a6d149e 0x8640bf8a5d0176 0x3143c98169063e) (w 0x2a04288834b02c2 0x44402f811902d6 0x1401a84590062 0x250201dcccd01ba))) (q (q (w 0x21466687930516 0xec26884ef0a06 0x37408c803502d6 0xf1c1464035800a) (w 0x13fc28182190d3a 0xd40e98c6b014a 0x28a002c0dd000a 0x2b844e380a9037a)) (q (w 0x24f201ac0ab0162 0xa2c05c81bf0212 0x7418f8d810bbe 0x37401a82090b36) (w 0x2ac05681750f26 0x2a43ae403b800a 0x40408481ad01c6 0x1405f803a8087)))) (q (q (q (w 0x1404b80dc8077 0x1344513811e80d3 0x2a40d681010972 0x3540b0848106b2) (w 0x38a03dc1750f26 0x363a042c1751702 0x10c354835106da 0x1ec2ef80b90dce)) (q (w 0x83c003801d063e 0x1a4042805f006a 0xec00281750f26 0x14055812901ba) (w 0xa2002c04709ba 0x2de4029403586de 0x174c234403b8562 0x13c25e404380fa))) (q (q (w 0xb2401d8d02808f 0x1f2201dc2ed00ae 0x15c2024c22f0092 0x22c2027c68b127e) (w 0x14e2b6856f0ca6 0x17e0c8834302b5 0x972033c0670ef1 0xd1a034c1d3015e)) (q (w 0xac059407b80fa 0xf7a042cae10182 0x11a04ac00d16ba 0x3a40a840478802) (w 0xac05080890b3a 0x74c0d480c115c2 0x83404c8ae08137 0x28622389c88133))))) (q (q (q (q (w 0x171a051c36d0171 0x177c52e8091088e 0x333405c80051b1e 0x1ac0c040a589ba) (w 0x1ae055838509d6 0x42400e828b00b1 0x1e4c2ef80b906da 0x9b40018d8f00d6)) (q (w 0x30202cc07f014a 0x26610680990272 0xa743ab86911af5 0xd440c0862d0d4a) (w 0x2e403c81091312 0x1e4c051807994ba 0x363c1ef831f00d6 0x2ac00280f30296))) (q (q (w 0x164052870902b2 0x16c00040a38bbe 0x363c22380788003 0x1e4c05182670296) (w 0x3cc05580990256 0x177c02c8005014a 0x69408080a080b7 0x16c05c85df0176)) (q (w 0x14079814b1b1e 0x1e202dc0a50156 0x26400e85df063e 0x1c241a2804d0f26) (w 0x28c133805b0006 0x29405580f30296 0x137400280591b1e 0xff202dcafd00b3)))) (q (q (q (w 0x2ea03cc0591206 0x26605c80050142 0x189c314837b00e9 0x28604c85de80eb) (w 0xd346c7845701ea 0x16422b80f500f2 0x11241ee40798006 0x3440b08147081e)) (q (w 0x3d415a819d065e 0x363a051c00d08ae 0xd14051834d0142 0x1e402c845701ea) (w 0x8c05181568143 0x1e402c80a1068a 0x2861a2804c80f3 0x115c07a807900b6))) (q (q (w 0x137c06f40a580b2 0x231417388ef0dc2 0xa44c5867504aa 0x2922054caed1742) (w 0x137c18f807d1042 0x2e400e80a90ba6 0x3d400280991b02 0x1e4c1a685df08ae)) (q (w 0x16c6c78267014a 0x16422b80f500f2 0x174163405b999a 0x7440c2405b80b6) (w 0x2ea02ec0ab001a 0x4042ef80b91392 0x6241ef81d1063e 0x115c07a80ab001a)))))) (q (q (q (q (q (w 0x16c6c78451000a 0x108c0b0407980b2 0x26600e80ab001a 0x3d400380ab0295) (w 0x1e402d805908ae 0x6540bc814a80b3 0x11c002405b8156 0x2ec238807e808f)) (q (w 0x18203cc0310ba2 0x14cc2c6804b006e 0x1d4314835907ea 0xc41188d070c4e) (w 0x166201bc059014e 0x29441ff84810116 0x2d401b84d11306 0xd9c1298231014e))) (q (q (w 0x1c18f8b0506aa 0xf43c980b7003a 0x1a2c33a865900f2 0xc416880050122) (w 0x2e452e810500b2 0x1e646a5826e806f 0x2e8c3d786d50446 0xc42e887ab0f6e)) (q (w 0x53440a404b80b2 0xdc408881f08e2 0xc416885d10096 0xc4c09b403780b2) (w 0x3443108b7b07ae 0xb4415a832f0926 0xfe40ce8031031a 0xd1400280590062)))) (q (q (q (w 0x1e613888c68097 0x1bf40258793008e 0x1a2c33a86590dc2 0x297401b80050506) (w 0x333402c82d10bbe 0x7420f80b8806f 0x177c00280911b02 0x297402c82d1006e)) (q (w 0x12e57e8037999a 0x12042918033036d 0x1a9c25c8a250cba 0x1cc1aa86e70dee) (w 0x18b40b888c704b2 0x414002802f00fe 0x7418f80b9199a 0xa041a280a30f26))) (q (q (w 0xbe02c80370096 0x6ec1d280830549 0x9641aa86a70cba 0xc7c01780a700f2) (w 0x333400e80b9020a 0x177c02c804b000a 0x282017c05905a2 0x1b405d403385a2)) (q (w 0xa447d807d0b42 0x2e403c837104b2 0x1401987931b02 0xbc025803700b2) (w 0x67c0044029999a 0xb4401485de805f 0x8a4455402980b2 0x175c001801f0c5a))))) (q (q (q (q (w 0x1aa018c0590062 0x120406c40338132 0x1b9437984b9144a 0x42412c83550d4e) (w 0x2e4455817100f2 0xc7c31680330f26 0xc400e801f0156 0xc602c8029000a)) (q (w 0x8640158abb0271 0x2ac6b689d71a46 0xb44018820f000e 0xa4a014c0590052) (w 0xa42ef403182f6 0xc72014c05905a2 0x16401480fb0126 0x29c078828c8067))) (q (q (w 0xde02c80330052 0x10d4007831710ad 0xdc0648071008a 0xa3459f80770026) (w 0xcc01481d300be 0x574092401380b2 0xf1c2988013006f 0x1402f828d167e)) (q (w 0x164019802903a6 0x164168805a8027 0x4ea009c0130052 0x13645268559079a) (w 0xce0288a6c8053 0xa0400288e1126e 0x197401940458226 0x1434786930cb2)))) (q (q (q (w 0x11a019c1130502 0x1c04373868b128a 0xa04002811300e6 0x12e1b788c4808f) (w 0x40408981a50f25 0x4c0aa81c680a3 0x11f404e874e80b3 0x170438880ee80b7)) (q (w 0x205c01083690562 0xbb40898ba111c6 0x18b445e87f100f6 0x71c006816100b6) (w 0x184c00e80bb063e 0x1643c980050af6 0x14fa010c00300fe 0x2c7403080cd0896))) (q (q (w 0x8c0098419056a 0x5b40a94059800e 0x130c14f862d14da 0x243401d865d1a06) (w 0x1a9c02986b50092 0x1c4404680450066 0x44c039899306aa 0xdac1b480590f26)) (q (w 0xc7c12c82ed069e 0xa0400e80790176 0x16e0108005068a 0x10e4012845b14b9) (w 0x113c1c280cb07fe 0x1400984f7056a 0x54a030c3450046 0xec681829f0c5a)))))))) (q (q (q (q (q (q (w 0x14c35a8049121a 0xdac1b480450066 0xbb41a789930e22 0x2ec18f825900e6) (w 0x14140801d00f2 0x14403087930067 0x8402d819702c6 0x5842c082928077)) (q (w 0x1064197805902fa 0x2972022c3450026 0x1e4c0ab8079008e 0xd14011803b008a) (w 0x33342ef8d8f0042 0x584006819a8043 0x40409184711272 0x1405d841305da))) (q (q (w 0x7403f831f0026 0xbb449c403b9b1e 0x7405d836f063e 0x1e4c08980459b02) (w 0x177c0028d8f0076 0x360201dc0030042 0x12c519404981ee 0x10a025c091050a)) (q (w 0x29245d0888b07fe 0x136418f804f0052 0x1fc03c8049008a 0x363c0898d81003a) (w 0x1343c985df000a 0x3334010803b068a 0x8666681ab09ba 0xd9c03a85331501)))) (q (q (q (w 0x44c02a83831272 0x2bec10f8793026e 0x4c0028503007a 0x116458e4029863e) (w 0x1c0098001030e 0x19c31689888003 0x44c55584c101d6 0xa402480010f26)) (q (w 0x84009813f000a 0x177c00e831f00de 0x116401f40019b1e 0x218420c8025163a) (w 0xd1401180070026 0x5b400c82a28047 0xe940a08057077e 0xe0c58e890d036e))) (q (q (w 0x197435a80bb0066 0x30c00680530d22 0x1c4435286a7126e 0x11c039835514ba) (w 0x87c01187930226 0x1c01080130502 0x9646c7801d063e 0x142ef800100f2)) (q (w 0x1f40368a5c8033 0x2ec08980350096 0x124026834f0f26 0x1e412c80191b02) (w 0x177c6c78001068a 0x333400e831f000a 0x13740108013029e 0x6608d81d08003))))) (q (q (q (q (w 0x4009815f0315 0x17408d80948043 0x400980ab0042 0x622001c003000e) (w 0x4c055800d0032 0x26c35681308033 0xa840c4402183a6 0x4c06982050156)) (q (w 0xbac35d40238002 0x23c12c80871312 0x1e452e862d0bbe 0xc36e800517aa) (w 0x7f407340258046 0x640008013004a 0x12040c740198002 0x18c0bb831f0362))) (q (q (w 0x2b84200810100ca 0x96438680c1010a 0x27c020802102de 0x64013808903a6) (w 0x4c00280030046 0x25c00940038002 0x64a001c0010006 0x600080030156)) (q (w 0x2e5c59f80371945 0x4c000821d000a 0x2cfc1de801c8007 0x184c1cb8d4b0f32) (w 0x660098001043a 0x76316806f0fe5 0x3e22c8165001d 0x3c00b80ff005d)))) (q (q (q (w 0x8740028b97167e 0x3a010c0130002 0x5c22c8031172e 0x82007c0130002) (w 0x16e200bc0f30032 0xac14d81670866 0xb440098005024e 0x2418880cf0002)) (q (w 0x410e80390466 0x60c00740098026 0x2e5c59e80688033 0x860098001043a) (w 0x7c00b862d0db9 0x5840d040178002 0x30408d8bb5046e 0x4c00082070156))) (q (q (w 0x31dc00180588047 0x290a001c0010026 0xc01683450036 0x41688013056a) (w 0x7a001c017001a 0x8743cc8b3f003a 0x3a00dc0130002 0x5c04e80190932)) (q (w 0xd9c05e400f8036 0x136400487210c36 0x2c7408985a100e6 0x1c2ef8d8100de) (w 0x1466680790176 0x410e82d10502 0x1e4c00b800d0026 0x1fc00780030036)))))) (q (q (w 0x410e805e8007 0x70400180210026 0xc22880168007 0x81c0d480228007) (w 0x400980170006 0xc04080128007 0xe00580018002 0x2002c0110001)) (w 0x140018b1d002a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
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
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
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
  intro h40 h59 h61 h94 h95 h109 h117 h123 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4029 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,Z806,Z1763,Z2966⟩,⟨⟨Z305,Z4108,Z305,Z305⟩,(R u18 Z974 18),Z2064,Z3493⟩,⟨Z512,Z1214,Z2267,Z3792⟩,⟨Z652,Z1425,(R (R Z2616 u55 55) u59 59),Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4047,(R u1 Z102 1),(R u1 Z102 1)⟩,Z822,(R u34 Z1802 34),Z3113⟩,⟨⟨Z335,Z4135,Z335,Z335⟩,Z1038,(R u98 Z2145 98),Z3572⟩,⟨Z546,Z1260,(R (R u109 Z2328 109) u125 125),Z3864⟩,⟨Z701,Z1447,Z2652,Z3962⟩⟩,⟨⟨⟨Z184,Z4066,Z184,Z184⟩,(R u82 Z902 82),(R Z1901 u117 117),(R Z3203 u64 64)⟩,⟨⟨Z382,(R Z4153 u117 117),Z382,Z382⟩,(R Z1126 u94 94),Z2205,Z3620⟩,⟨Z588,(R u18 Z1302 18),(R u127 (R u109 Z2411 109) 127),Z3904⟩,⟨Z755,Z1514,(R u61 Z2709 61),Z3983⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4089,(R u65 Z231 65),(R u65 Z231 65)⟩,Z949,(R Z2005 u104 104),Z3341⟩,⟨(R u65 Z437 65),(R Z1180 u95 95),Z2235,Z3719⟩,⟨Z613,(R (R Z1390 u95 95) u123 123),(R (R Z2486 u104 104) u128 128),Z3924⟩,⟨Z784,(R u34 (R u1 Z1668 1) 34),(R u40 Z2878 40),(R Z4007 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,Z1779,Z2994⟩,⟨⟨Z314,Z4112,Z314,Z314⟩,(R u82 Z997 82),(R u109 Z2096 109),Z3500⟩,⟨Z522,Z1218,Z2273,Z3816⟩,⟨(R u109 Z657 109),Z1429,Z2623,Z3947⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4051,(R u65 Z118 65),(R u65 Z118 65)⟩,Z827,(R u34 Z1813 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z343,Z4139,Z343,Z343⟩,Z1057,(R u98 Z2154 98),Z3579⟩,⟨Z554,Z1268,Z2343,Z3874⟩,⟨(R Z718 u94 94),(R u61 Z1466 61),Z2678,Z3968⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4072,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),(R u40 (R u34 Z1918 34) 40),Z3318⟩,⟨⟨(R Z401 u104 104),(R Z4158 u117 117),(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1151 u31 31) u55 55),(R Z2219 u123 123),Z3639⟩,⟨Z597,(R u82 Z1328 82),(R u127 (R u109 Z2420 109) 127),Z3909⟩,⟨Z772,Z1606,Z2768,Z3987⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4094 u117 117),(R u65 Z238 65),(R u65 Z238 65)⟩,Z960,(R Z2009 u104 104),Z3441⟩,⟨(R u65 Z447 65),Z1187,Z2252,Z3745⟩,⟨Z617,Z1395,(R Z2537 u117 117),Z3929⟩,⟨Z788,(R u98 (R u65 Z1694 65) 98),(R (R Z2909 u104 104) u128 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4038,(R u65 Z30 65),(R u65 Z30 65)⟩,Z814,Z1791,(R Z3017 u126 126)⟩,⟨⟨Z320,Z4117,Z320,Z320⟩,(R u82 Z1008 82),(R u109 Z2109 109),Z3540⟩,⟨Z530,Z1225,(R u109 Z2309 109),Z3832⟩,⟨(R u109 Z663 109),Z1436,Z2633,Z3952⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4056,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1829 98),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z347,Z4145,Z347,Z347⟩,(R u18 Z1081 18),(R u98 Z2161 98),Z3602⟩,⟨Z558,Z1280,(R u109 Z2356 109),Z3896⟩,⟨(R Z722 u94 94),(R (R (R Z1495 u94 94) u95 95) u125 125),Z2682,Z3974⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4076,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1948 98),Z3324⟩,⟨⟨(R Z405 u104 104),Z4162,(R Z405 u104 104),(R Z405 u104 104)⟩,Z1156,Z2223,Z3680⟩,⟨Z601,(R (R Z1364 u31 31) u59 59),(R u127 Z2427 127),Z3914⟩,⟨(R Z776 u95 95),(R (R Z1631 u31 31) u64 64),(R u127 Z2837 127),Z3993⟩⟩,⟨⟨⟨Z282,Z4099,Z282,Z282⟩,Z964,(R u40 Z2019 40),Z3460⟩,⟨Z471,Z1196,Z2256,Z3760⟩,⟨Z621,Z1404,(R u34 (R u18 Z2561 18) 34),(R Z3935 u117 117)⟩,⟨Z792,(R u98 Z1731 98),(R u61 Z2919 61),(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4043,Z88,Z88⟩,Z818,Z1795,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z331,Z4121,Z331,Z331⟩,(R u82 Z1012 82),(R u34 Z2132 34),Z3557⟩,⟨Z542,Z1229,(R (R u109 Z2323 109) u125 125),Z3854⟩,⟨Z678,Z1440,(R Z2644 u123 123),Z3957⟩⟩,⟨⟨⟨Z172,Z4061,Z172,Z172⟩,(R u82 (R u65 Z864 65) 82),Z1852,(R u61 Z3184 61)⟩,⟨⟨Z352,Z4149,Z352,Z352⟩,(R u82 Z1108 82),(R (R Z2193 u47 47) u59 59),Z3616⟩,⟨Z562,Z1288,(R u109 Z2364 109),Z3900⟩,⟨(R (R Z748 u31 31) u47 47),Z1501,Z2694,Z3978⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4080,(R u65 Z221 65),(R u65 Z221 65)⟩,Z935,(R u40 Z1965 40),Z3333⟩,⟨⟨(R u1 Z421 1),(R Z4166 u126 126),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1171,Z2229,Z3697⟩,⟨Z606,Z1370,(R (R Z2458 u47 47) u64 64),Z3918⟩,⟨Z780,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u127 Z2850 127),Z4000⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4103,(R Z296 u66 66),(R Z296 u66 66)⟩,Z970,(R u40 Z2026 40),Z3465⟩,⟨Z497,Z1210,Z2261,Z3773⟩,⟨Z647,Z1420,(R u98 (R u82 Z2587 82) 98),(R Z3939 u126 126)⟩,⟨Z796,(R u98 Z1739 98),(R (R Z2960 u123 123) u125 125),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4030,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z807,Z1769,Z2978⟩,⟨⟨Z308,(R Z4109 u117 117),Z308,Z308⟩,(R u18 Z981 18),(R Z2089 u45 45),Z3495⟩,⟨Z513,Z1215,Z2268,Z3794⟩,⟨(R u109 Z653 109),Z1426,(R (R Z2619 u55 55) u59 59),Z3944⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4048,(R u65 Z115 65),(R u65 Z115 65)⟩,Z823,(R u34 Z1803 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z340,(R Z4136 u117 117),Z340,Z340⟩,Z1039,(R u98 Z2148 98),Z3575⟩,⟨Z547,Z1262,Z2329,Z3866⟩,⟨Z702,(R u61 Z1454 61),Z2670,Z3964⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,(R u82 Z903 82),Z1905,(R u127 Z3260 127)⟩,⟨⟨Z385,Z4154,Z385,Z385⟩,Z1129,Z2211,Z3632⟩,⟨Z590,(R u82 Z1316 82),(R u127 Z2414 127),Z3905⟩,⟨Z757,Z1515,Z2753,Z3984⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4090,(R u65 Z232 65),(R u65 Z232 65)⟩,Z951,(R Z2006 u104 104),Z3434⟩,⟨(R u65 Z440 65),(R Z1181 u95 95),Z2240,Z3721⟩,⟨Z614,(R (R Z1392 u95 95) u123 123),(R (R Z2487 u104 104) u128 128),Z3925⟩,⟨Z785,(R u34 (R u1 Z1669 1) 34),(R (R Z2881 u55 55) u64 64),(R Z4008 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4035,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,Z1780,Z2995⟩,⟨⟨Z315,(R Z4113 u126 126),Z315,Z315⟩,(R u82 Z998 82),(R u109 Z2102 109),Z3517⟩,⟨Z524,Z1222,Z2275,Z3823⟩,⟨Z658,Z1430,Z2624,Z3948⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4052,(R u65 Z125 65),(R u65 Z125 65)⟩,Z830,(R u34 Z1815 34),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z344,(R Z4140 u126 126),Z344,Z344⟩,Z1063,(R u98 Z2157 98),Z3581⟩,⟨Z555,Z1273,Z2344,Z3875⟩,⟨Z719,(R u61 Z1467 61),Z2679,Z3969⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4073,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z910 82),(R u98 Z1936 98),Z3319⟩,⟨⟨(R Z402 u104 104),(R Z4159 u117 117),(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1153 u31 31) u55 55),(R Z2220 u123 123),Z3641⟩,⟨Z598,(R u82 Z1329 82),(R u127 (R u109 Z2422 109) 127),Z3911⟩,⟨(R Z773 u95 95),Z1617,Z2776,Z3988⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4096,(R u65 Z239 65),(R u65 Z239 65)⟩,Z961,Z2010,Z3445⟩,⟨(R u65 Z449 65),Z1190,Z2253,Z3747⟩,⟨Z618,Z1399,(R u34 (R u18 Z2551 18) 34),Z3931⟩,⟨Z789,(R u98 (R u65 Z1695 65) 98),(R (R Z2910 u104 104) u128 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4039,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,Z1792,Z3071⟩,⟨⟨Z328,Z4118,Z328,Z328⟩,(R u82 Z1009 82),Z2114,Z3542⟩,⟨Z531,Z1226,(R u109 Z2315 109),Z3847⟩,⟨(R u109 Z664 109),Z1437,Z2639,Z3953⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1839 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z349,Z4146,Z349,Z349⟩,(R u18 Z1087 18),(R u98 Z2163 98),Z3613⟩,⟨Z559,Z1282,(R u109 Z2357 109),Z3897⟩,⟨(R Z723 u94 94),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2690,Z3975⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4077,(R u1 Z206 1),(R u1 Z206 1)⟩,Z917,(R u98 Z1949 98),Z3325⟩,⟨⟨(R u1 Z411 1),Z4163,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1159,Z2224,Z3684⟩,⟨Z603,(R (R Z1366 u31 31) u59 59),(R u127 Z2428 127),Z3915⟩,⟨Z777,Z1649,(R u127 Z2840 127),Z3994⟩⟩,⟨⟨⟨Z287,Z4100,Z287,Z287⟩,Z966,(R u40 Z2020 40),Z3462⟩,⟨Z472,Z1200,Z2257,Z3762⟩,⟨(R Z643 u45 45),Z1407,(R u98 (R u82 Z2577 82) 98),Z3936⟩,⟨Z793,(R u98 Z1732 98),Z2947,(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4044,(R u1 Z92 1),(R u1 Z92 1)⟩,Z819,Z1796,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z332,Z4122,Z332,Z332⟩,Z1021,(R u34 Z2134 34),Z3559⟩,⟨Z543,Z1230,(R (R u109 Z2325 109) u125 125),Z3858⟩,⟨Z681,Z1442,(R Z2645 u123 123),Z3958⟩⟩,⟨⟨⟨Z173,Z4062,Z173,Z173⟩,(R u82 (R u65 Z866 65) 82),(R u109 Z1880 109),(R u61 Z3186 61)⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3617⟩,⟨Z563,(R u18 Z1290 18),Z2368,Z3901⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,Z2695,Z3979⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4081,(R u65 Z225 65),(R u65 Z225 65)⟩,Z940,(R (R Z1984 u47 47) u55 55),Z3335⟩,⟨⟨(R u1 Z423 1),(R Z4167 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1176 u95 95),Z2230,Z3703⟩,⟨Z607,Z1375,(R (R Z2482 u104 104) u128 128),Z3919⟩,⟨Z781,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u127 Z2852 127),Z4003⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4105,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z971 18),(R u40 Z2029 40),Z3467⟩,⟨Z498,Z1211,Z2262,Z3774⟩,⟨(R u109 Z648 109),Z1421,Z2594,Z3940⟩,⟨Z797,(R u98 Z1740 98),(R (R Z2961 u123 123) u125 125),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4032,(R u65 Z24 65),(R u65 Z24 65)⟩,Z808,Z1777,Z2989⟩,⟨⟨Z309,Z4110,Z309,Z309⟩,(R u18 Z983 18),(R u109 Z2091 109),Z3496⟩,⟨Z518,Z1216,Z2269,Z3799⟩,⟨(R u109 Z654 109),Z1427,(R (R Z2620 u55 55) u59 59),Z3945⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4049 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,Z824,(R u40 (R u34 Z1811 34) 40),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z341,Z4137,Z341,Z341⟩,Z1048,(R u98 Z2151 98),Z3577⟩,⟨Z550,Z1265,Z2341,Z3868⟩,⟨Z704,(R u61 Z1456 61),Z2671,Z3965⟩⟩,⟨⟨⟨Z186,Z4068,Z186,Z186⟩,(R u82 Z906 82),(R u40 (R u34 Z1916 34) 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z391,Z4156,Z391,Z391⟩,Z1135,(R Z2217 u123 123),Z3635⟩,⟨Z594,(R u82 Z1322 82),(R u127 Z2416 127),Z3906⟩,⟨Z761,Z1516,Z2755,Z3985⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,Z952,(R Z2007 u104 104),Z3437⟩,⟨(R u65 Z443 65),Z1182,Z2242,Z3722⟩,⟨Z615,(R (R Z1393 u95 95) u123 123),Z2488,Z3927⟩,⟨Z786,(R u98 (R u65 Z1689 65) 98),(R (R Z2906 u104 104) u128 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4036,(R u65 Z28 65),(R u65 Z28 65)⟩,Z812,Z1789,Z3007⟩,⟨⟨Z317,Z4115,Z317,Z317⟩,(R u82 Z1000 82),(R u109 Z2103 109),Z3536⟩,⟨Z525,Z1223,(R u109 Z2306 109),Z3829⟩,⟨(R u109 Z659 109),Z1432,Z2626,Z3949⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4053,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z345,(R Z4143 u117 117),Z345,Z345⟩,(R Z1072 u117 117),(R u98 Z2158 98),Z3582⟩,⟨Z556,Z1274,Z2345,Z3881⟩,⟨(R Z720 u94 94),Z1490,Z2680,Z3970⟩⟩,⟨⟨⟨Z194,(R Z4074 u117 117),Z194,Z194⟩,(R u82 Z912 82),(R u98 Z1937 98),Z3321⟩,⟨⟨(R Z403 u104 104),(R Z4160 u117 117),(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1154 u31 31) u55 55),(R Z2221 u123 123),Z3642⟩,⟨Z599,Z1341,(R u127 (R u109 Z2424 109) 127),Z3912⟩,⟨(R Z774 u95 95),(R (R Z1629 u31 31) u64 64),Z2795,Z3990⟩⟩,⟨⟨⟨Z275,Z4097,Z275,Z275⟩,Z962,(R u40 Z2013 40),Z3449⟩,⟨(R u65 Z450 65),Z1191,Z2254,Z3756⟩,⟨Z619,Z1400,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨Z790,(R u34 Z1720 34),(R (R Z2911 u104 104) u128 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4041,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,Z1793,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z329,(R Z4119 u117 117),Z329,Z329⟩,(R u82 Z1010 82),(R u34 Z2122 34),Z3543⟩,⟨Z539,Z1227,(R u109 Z2317 109),Z3848⟩,⟨Z665,Z1438,(R Z2641 u123 123),Z3954⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1840 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z350,Z4147,Z350,Z350⟩,(R u18 Z1089 18),Z2170,Z3614⟩,⟨Z560,Z1285,(R u109 Z2359 109),Z3898⟩,⟨Z724,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2691,(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4078 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z922,(R Z1955 u104 104),Z3327⟩,⟨⟨(R u1 Z414 1),(R Z4164 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1161,Z2227,Z3688⟩,⟨Z604,(R (R Z1367 u31 31) u59 59),Z2435,Z3916⟩,⟨Z778,(R (R Z1653 u94 94) u95 95),(R u127 Z2841 127),Z3995⟩⟩,⟨⟨⟨Z288,(R Z4101 u126 126),Z288,Z288⟩,Z967,(R u40 Z2021 40),Z3463⟩,⟨Z486,Z1202,Z2258,Z3763⟩,⟨Z645,Z1413,(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨Z794,(R u98 Z1735 98),Z2948,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4045 u117 117),(R u1 Z100 1),(R u1 Z100 1)⟩,Z820,(R u40 (R u34 Z1800 34) 40),Z3111⟩,⟨⟨Z333,(R Z4123 u126 126),Z333,Z333⟩,Z1023,(R u34 Z2135 34),Z3560⟩,⟨Z544,Z1231,(R (R u109 Z2326 109) u125 125),Z3860⟩,⟨Z694,Z1444,(R Z2646 u123 123),Z3959⟩⟩,⟨⟨⟨Z175,Z4063,Z175,Z175⟩,(R u18 (R Z900 u2 2) 18),(R u109 Z1887 109),(R u61 Z3187 61)⟩,⟨⟨(R u40 Z363 40),(R Z4151 u126 126),(R u40 Z363 40),(R u40 Z363 40)⟩,(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3618⟩,⟨Z564,(R u18 Z1297 18),Z2370,Z3902⟩,⟨Z751,Z1504,Z2696,(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4082,(R u65 Z226 65),(R u65 Z226 65)⟩,Z941,Z1996,Z3337⟩,⟨(R u1 Z424 1),(R Z1177 u95 95),Z2231,Z3706⟩,⟨Z611,Z1381,(R Z2484 u128 128),Z3921⟩,⟨Z782,(R (R Z1657 u95 95) u128 128),(R Z2855 u117 117),Z4004⟩⟩,⟨⟨⟨Z300,Z4106,Z300,Z300⟩,(R u18 Z972 18),(R u40 Z2031 40),Z3488⟩,⟨(R Z509 u66 66),Z1212,Z2265,Z3787⟩,⟨Z650,Z1423,Z2604,Z3941⟩,⟨Z804,(R u98 (R Z1745 u66 66) 98),(R (R Z2964 u123 123) u125 125),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4033 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,Z1778,Z2990⟩,⟨⟨Z310,Z4111,Z310,Z310⟩,(R u18 Z985 18),Z2093,Z3498⟩,⟨Z519,Z1217,Z2271,Z3800⟩,⟨Z656,Z1428,Z2621,Z3946⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4050,(R u65 Z117 65),(R u65 Z117 65)⟩,Z825,(R u40 (R u34 Z1812 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,Z4138,Z342,Z342⟩,Z1051,(R u98 Z2152 98),Z3578⟩,⟨Z551,Z1267,Z2342,Z3873⟩,⟨Z715,(R u61 Z1457 61),Z2673,Z3966⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4070,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),(R u40 (R u34 Z1917 34) 40),Z3317⟩,⟨⟨Z400,(R Z4157 u126 126),Z400,Z400⟩,(R Z1150 u31 31),Z2218,Z3637⟩,⟨Z595,(R u82 Z1323 82),(R u127 Z2418 127),Z3907⟩,⟨(R Z771 u95 95),Z1525,Z2767,Z3986⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4093 u117 117),(R u65 Z237 65),(R u65 Z237 65)⟩,Z953,(R Z2008 u104 104),Z3439⟩,⟨(R u65 Z446 65),Z1184,Z2250,Z3724⟩,⟨Z616,Z1394,Z2513,Z3928⟩,⟨Z787,(R u98 (R u65 Z1692 65) 98),(R Z2907 u128 128),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4037,(R u65 Z29 65),(R u65 Z29 65)⟩,Z813,Z1790,(R Z3016 u126 126)⟩,⟨⟨Z318,Z4116,Z318,Z318⟩,(R u82 Z1007 82),Z2106,Z3539⟩,⟨Z529,Z1224,(R u109 Z2307 109),Z3830⟩,⟨(R u109 Z660 109),Z1433,Z2632,Z3950⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z346,(R Z4144 u117 117),Z346,Z346⟩,Z1076,(R u98 Z2160 98),Z3587⟩,⟨Z557,Z1277,(R Z2354 u45 45),Z3895⟩,⟨(R Z721 u94 94),(R (R Z1494 u94 94) u95 95),Z2681,Z3972⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4075,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z914 82),(R u98 Z1938 98),Z3323⟩,⟨⟨(R Z404 u104 104),(R (R Z4161 u117 117) u126 126),(R Z404 u104 104),(R Z404 u104 104)⟩,(R (R Z1155 u31 31) u55 55),(R Z2222 u123 123),Z3644⟩,⟨Z600,(R (R Z1363 u31 31) u59 59),(R u127 Z2425 127),(R Z3913 u117 117)⟩,⟨(R Z775 u95 95),(R (R Z1630 u31 31) u64 64),(R (R Z2804 u117 117) u126 126),Z3992⟩⟩,⟨⟨⟨Z281,Z4098,Z281,Z281⟩,Z963,(R u40 Z2016 40),Z3452⟩,⟨(R u65 Z452 65),Z1192,Z2255,Z3758⟩,⟨Z620,Z1401,(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨Z791,(R u34 (R Z1729 u2 2) 34),Z2912,Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4042,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z817,Z1794,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z330,Z4120,Z330,Z330⟩,(R u82 Z1011 82),(R u34 Z2131 34),Z3546⟩,⟨Z541,Z1228,(R u109 Z2320 109),Z3849⟩,⟨Z671,Z1439,(R Z2642 u123 123),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z139,(R Z4060 u117 117),Z139,Z139⟩,(R u82 (R u65 Z862 65) 82),(R Z1850 u104 104),(R u61 Z3183 61)⟩,⟨⟨Z351,Z4148,Z351,Z351⟩,(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3615⟩,⟨Z561,Z1286,(R u109 Z2362 109),Z3899⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1499 u95 95) u125 125),Z2693,Z3977⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4079,(R u1 Z212 1),(R u1 Z212 1)⟩,Z934,Z1958,Z3328⟩,⟨⟨(R u1 Z417 1),Z4165,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1168,Z2228,Z3691⟩,⟨Z605,Z1369,(R u40 Z2446 40),(R Z3917 u126 126)⟩,⟨Z779,(R (R (R Z1654 u94 94) u95 95) u128 128),(R u127 Z2849 127),Z3996⟩⟩,⟨⟨⟨Z293,(R Z4102 u126 126),Z293,Z293⟩,Z969,(R u40 Z2025 40),Z3464⟩,⟨Z491,Z1205,Z2259,Z3764⟩,⟨Z646,Z1418,(R u98 (R u82 Z2586 82) 98),Z3938⟩,⟨Z795,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4046,(R u1 Z101 1),(R u1 Z101 1)⟩,Z821,(R u34 Z1801 34),Z3112⟩,⟨⟨Z334,Z4134,Z334,Z334⟩,Z1027,(R u34 Z2137 34),Z3561⟩,⟨Z545,Z1235,(R (R u109 Z2327 109) u125 125),Z3861⟩,⟨Z695,Z1446,Z2647,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z176,(R Z4064 u126 126),Z176,Z176⟩,(R u82 Z901 82),(R u109 Z1893 109),Z3196⟩,⟨⟨Z380,(R Z4152 u126 126),Z380,Z380⟩,(R u82 Z1115 82),Z2200,Z3619⟩,⟨Z565,(R u18 Z1299 18),(R Z2381 u126 126),Z3903⟩,⟨Z754,Z1512,Z2697,Z3982⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4086,(R u65 Z227 65),(R u65 Z227 65)⟩,Z948,Z2003,Z3339⟩,⟨(R u1 Z426 1),(R Z1179 u95 95),Z2233,Z3716⟩,⟨Z612,(R (R Z1389 u95 95) u123 123),(R (R Z2485 u104 104) u128 128),Z3923⟩,⟨Z783,(R u34 (R u1 Z1663 1) 34),(R u40 Z2875 40),Z4006⟩⟩,⟨⟨⟨Z302,Z4107,Z302,Z302⟩,(R u18 Z973 18),(R u40 Z2034 40),Z3489⟩,⟨(R Z510 u66 66),Z1213,Z2266,Z3789⟩,⟨(R u109 Z651 109),Z1424,(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨Z805,Z1746,Z2965,Z4027⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
