import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2398165 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15435874362) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7583703087) (lf 50033349713947) (lf 3277083)) (node (node (lf 927820697673220230) (lf 136355548954736) (lf 927820697673220230) (lf 927820697673220230)) (lf 33539064487979) (lf 133606435250403) (lf 3162451)) (node (lf 10404224881745549475850) (lf 50033081294923) (lf 62129722466349) (lf 3449251)) (node (lf 1368103) (lf 63227623530515) (lf 1117027414004367540) (lf 128653330300956))) (node (node (node (lf 10134610055) (lf 123159127523406) (lf 10134610055) (lf 10134610055)) (lf 63225878470707) (lf 53332555817037) (lf 3309867)) (node (lf 12013707411) (lf 8389107757) (lf 128108608643271) (lf 3375457)) (node (lf 8117288054694580748428) (lf 1053962173398221003) (lf 1135039063399170220) (lf 83572547584016)) (node (lf 12416524455) (lf 1089990970954121427) (lf 14020102025498824900700) (lf 14631067738))) (node (node (node (lf 5033287691) (lf 138552827412566) (lf 5033287691) (lf 5033287691)) (lf 12685058227) (lf 123709890977949) (lf 3440955)) (node (lf 954862087250813074) (lf 11806492700915523780640) (lf 108807751456828358694338600) (lf 3309929)) (node (lf 53328528777241) (lf 15906480269) (lf 1666395641519816754) (lf 136349106503696)) (node (lf 90068884532266470469812234) (lf 1761367) (lf 1056893) (lf 475182))) (node (node (node (lf 95118293082253) (lf 15435874405) (lf 95118293082253) (lf 95118293082253)) (lf 3825655861) (lf 6510338127) (lf 3260741)) (node (lf 14429642899) (lf 47834057990151) (lf 130307900334283) (lf 3482023)) (node (lf 352291) (lf 13893214353) (lf 68727329415221) (lf 131951596797976)) (node (lf 15906250925) (lf 15101255833) (lf 3449251) (lf 14362001462)))) (node (node (node (node (lf 1204363) (lf 16643981370) (lf 1204363) (lf 1204363)) (lf 3288670225) (lf 12765570287405265141786) (lf 3244321)) (node (node (lf 9731956873) (lf 138555109113976) (lf 9731956873) (lf 9731956873)) (lf 1414163272303001642) (lf 827491) (lf 3359063)) (node (lf 14698127515) (lf 58829174300683) (lf 139104396091627) (lf 3219847)) (node (lf 56628540203047) (lf 102157552558725185994768402) (lf 66528306077753) (lf 138548935098396))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 92487031319405306755432466) (lf 51133398294557) (lf 3457327)) (node (lf 14161207443) (lf 139100905906333) (lf 127558852591782) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1679437) (lf 13577380161132188991536) (lf 9664053264)) (node (lf 15637749897) (lf 1744981) (lf 139104664395965) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 12685058197) (lf 121510733389981) (lf 3277117)) (node (lf 47830433718291) (lf 811075) (lf 136904835915945) (lf 3441003)) (node (lf 53328528744465) (lf 52232104501263) (lf 134706483585203) (lf 10939990040)) (node (lf 3288703019) (lf 1540282755446358038) (lf 8657969249) (lf 14630469678))) (node (node (node (lf 43431850270731) (lf 16643981413) (lf 43431850270731) (lf 43431850270731)) (lf 8120639543) (lf 1843297) (lf 3211591)) (node (lf 31337759301653) (lf 98531217785703672605851654) (lf 1062978719843958954) (lf 3391859)) (node (lf 1400995) (lf 16175079629) (lf 112434528969722038816768052) (lf 10469269532)) (node (lf 26941189349415) (lf 16711852185) (lf 3383707) (lf 15435874358)))) (node (node (node (node (lf 1105927) (lf 14630469699) (lf 1105927) (lf 1105927)) (lf 132503030800529) (lf 120960977617098) (lf 3260709)) (node (lf 1204243) (lf 1548349) (lf 1892455) (lf 3539287)) (node (lf 14698111115) (lf 129206509478091) (lf 139104127639725) (lf 3506557)) (node (lf 92370185240710) (lf 118211795902611) (lf 1693423836756508728) (lf 1335350))) (node (node (node (lf 22541666230281) (lf 119861129461846) (lf 22541666230281) (lf 22541666230281)) (lf 1482805) (lf 68725987057741) (lf 3277107)) (node (lf 7748434236364146507923) (lf 4094107681) (lf 62129454243913) (lf 3309923)) (node (lf 10403111055) (lf 1679563) (lf 16175177905) (lf 117657408552976)) (node (lf 32438613270539) (lf 1745107) (lf 139104060407996) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 138553095848026) (lf 11476885643) (lf 11476885643)) (lf 31339772796951) (lf 139103322218701) (lf 3440961)) (node (lf 47832446984211) (lf 11953940565911115726914) (lf 136355549880488) (lf 3178861)) (node (lf 10805813401) (lf 12322848423038629232654) (lf 134156727763122) (lf 10201096216)) (node (lf 7315267629) (lf 14430134423) (lf 3187075) (lf 15704342574))) (node (node (node (lf 43433863536647) (lf 133056342933606) (lf 43433863536647) (lf 43433863536647)) (lf 8120639541) (lf 1585337444088922144) (lf 3162443)) (node (lf 10268893321) (lf 127007486173319) (lf 1941613) (lf 3178869)) (node (lf 10773348927599370633250) (lf 131956429406412) (lf 136905641320661) (lf 10469457948)) (node (lf 1360113478899417102) (lf 136353804877976) (lf 3162391) (lf 16643981366)))) (node (node (node (node (lf 4764852231) (lf 16241279043) (lf 4764852231) (lf 4764852231)) (lf 32439284441139) (lf 990912328639266970) (lf 3260711)) (node (lf 3422773267) (lf 8389107771) (lf 1612345848116297798) (lf 3539291)) (node (lf 86322065875085) (lf 129207314800843) (lf 132507057627309) (lf 3441023)) (node (lf 7046832169) (lf 133605361377491) (lf 2072701) (lf 13825761358))) (node (node (node (lf 92369178402950) (lf 128657222615126) (lf 92369178402950) (lf 92369178402950)) (lf 4094107701) (lf 105181121517887267174711324) (lf 3473719)) (node (lf 86321931657363) (lf 1441222253529727024) (lf 57731273269289) (lf 3457383)) (node (lf 87971266216078) (lf 1941709) (lf 64329148555315) (lf 126453501706256)) (node (lf 58827026554891) (lf 1810645) (lf 25636634718) (lf 16644333688))) (node (node (node (lf 15944059559947) (lf 131956428636256) (lf 15944059559947) (lf 15944059559947)) (lf 1396146674501828630) (lf 139103053652125) (lf 3547567)) (node (lf 10268893331) (lf 47834058006599) (lf 1630362445917470794) (lf 3375473)) (node (lf 15100813465) (lf 113813078204559) (lf 68727597867123) (lf 123155503644696)) (node (lf 11611234445) (lf 15101255893) (lf 3285391) (lf 16912449582))) (node (node (node (lf 113809185431687) (lf 133056611369066) (lf 113809185431687) (lf 113809185431687)) (lf 136901614280857) (lf 63229100089443) (lf 3408207)) (node (lf 1269787) (lf 126458200121478) (lf 68726792478765) (lf 3252619)) (node (lf 1417385) (lf 131956429389968) (lf 134706483601589) (lf 119857237147676)) (node (lf 3288719405) (lf 51133398278171) (lf 3424537) (lf 14362001466))))) (node (node (node (node (node (lf 1138823) (lf 15704342586) (lf 1138823) (lf 1138823)) (lf 62125695688721) (lf 12765570287955625001034) (lf 3293467)) (node (node (lf 26940249612303) (lf 138554572243056) (lf 26940249612303) (lf 26940249612303)) (lf 33539064487963) (lf 128658297348258) (lf 3277139)) (node (lf 10404368996933625331722) (lf 58829174317131) (lf 110016382146554406048989228) (lf 3473785)) (node (lf 30239724216359) (lf 63228026216531) (lf 1135041812513849524) (lf 131951865233436))) (node (node (node (lf 11208351879) (lf 13825253454) (lf 11208351879) (lf 11208351879)) (lf 63225610002451) (lf 68725987057755) (lf 3359023)) (node (lf 14161191059) (lf 8389107741) (lf 127558852821190) (lf 3408225)) (node (lf 8117414157133615939732) (lf 981897982156300426) (lf 1974385) (lf 85771570872336)) (node (lf 15637749927) (lf 981902380739747986) (lf 14020102025498824900668) (lf 15033172003))) (node (node (node (lf 2885902347) (lf 123159932829786) (lf 2885902347) (lf 2885902347)) (lf 12148170901) (lf 139103053766869) (lf 3473723)) (node (lf 954862087519248530) (lf 581699) (lf 108807751488355205353373736) (lf 3342697)) (node (lf 2214830097) (lf 1695823) (lf 1666395641519685682) (lf 138548129792016)) (node (lf 94569476931722) (lf 52232641470487) (lf 8658034801) (lf 548910))) (node (node (node (lf 112710479126669) (lf 15704342629) (lf 112710479126669) (lf 112710479126669)) (lf 66524279136309) (lf 6376087639) (lf 3293509)) (node (lf 14429642887) (lf 56630151012359) (lf 129207851638955) (lf 3506545)) (node (lf 417827) (lf 16175079631) (lf 64329148440629) (lf 133051108442136)) (node (lf 12684992653) (lf 16711868569) (lf 3482023) (lf 14630469686)))) (node (node (node (node (lf 1335435) (lf 16912449594) (lf 1335435) (lf 1335435)) (lf 7583703081) (lf 121510733439179) (lf 3178789)) (node (lf 11879456909) (lf 1414163272303001626) (lf 860261) (lf 3424599)) (node (lf 120407060603027) (lf 99739700883462732043010058) (lf 132507057873101) (lf 3375485)) (node (lf 56628540137479) (lf 102158438020455122562727954) (lf 1693423836756607080) (lf 376867))) (node (node (node (lf 13356032135) (lf 133054732320846) (lf 13356032135) (lf 13356032135)) (lf 133602810945683) (lf 68725718605853) (lf 3506479)) (node (lf 12013756563) (lf 103915929829532) (lf 127008761233574) (lf 3514795)) (node (lf 1319067) (lf 6241755211) (lf 1657395039200706608) (lf 9664118800)) (node (lf 1400875) (lf 6241820755) (lf 139104597410012) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 131956025983066) (lf 13624254603) (lf 13624254603)) (lf 16443220149) (lf 139103053766813) (lf 3350935)) (node (lf 30238247673863) (lf 630857) (lf 136905372803241) (lf 3457387)) (node (lf 6509830169) (lf 1504253957890457670) (lf 133605898215603) (lf 10200924184)) (node (lf 4094009387) (lf 1540282755446259734) (lf 1056881) (lf 15033172014))) (node (node (node (lf 25839664226311) (lf 16912449637) (lf 25839664226311) (lf 25839664226311)) (lf 66524279136297) (lf 1585337444088922204) (lf 3293511)) (node (lf 10330428900450345598996) (lf 98531217821732469624815622) (lf 129758144315562) (lf 3424627)) (node (lf 1466531) (lf 15101173905) (lf 112434676543674628493180980) (lf 10940022812)) (node (lf 26941189349391) (lf 16711950489) (lf 3162383) (lf 15704342582)))) (node (node (node (node (lf 1006706695) (lf 15033172035) (lf 1006706695) (lf 1006706695)) (lf 97318323159184) (lf 990912328639266970) (lf 3309861)) (node (lf 1812127763) (lf 4094124085) (lf 57731273482311) (lf 3359067)) (node (lf 981870491076804746) (lf 129207314784459) (lf 130307900154029) (lf 3359103)) (node (lf 1384489) (lf 133605361361107) (lf 16712114409) (lf 475171))) (node (node (node (lf 40133852274697) (lf 123159664394326) (lf 40133852274697) (lf 40133852274697)) (lf 3825639475) (lf 53332555702301) (lf 3359031)) (node (lf 15944596496403) (lf 4094042145) (lf 62129454243881) (lf 3342691)) (node (lf 1269911) (lf 14832738507) (lf 132506990739632) (lf 119856431841296)) (node (lf 58827831877675) (lf 14832804051) (lf 1139544861982818492) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 15033213024) (lf 13624369291) (lf 13624369291)) (lf 31339772698647) (lf 123709890863261) (lf 3473729)) (node (lf 47832446984199) (lf 1745101) (lf 1925227) (lf 3244397)) (node (lf 10805813393) (lf 13893198023) (lf 1099011914909499570) (lf 113259898847256)) (node (lf 7315365933) (lf 14430036119) (lf 3195139) (lf 16107044910))) (node (node (node (lf 9961593089371192508422) (lf 136354877866086) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 3825541145) (lf 1843421) (lf 3244363)) (node (lf 12416393367) (lf 127008023044231) (lf 68727060930667) (lf 3277173)) (node (lf 1384611) (lf 123159128408208) (lf 136905641320629) (lf 10469531676)) (node (lf 1360113478899384334) (lf 136354475966616) (lf 3211543) (lf 16912449590)))) (node (node (node (node (lf 2617434119) (lf 16912449603) (lf 2617434119) (lf 2617434119)) (lf 63225610018867) (lf 120410617757850) (lf 3457321)) (node (lf 5570256915) (lf 68723570860085) (lf 1612345848116297766) (lf 3244381)) (node (lf 103914386186389) (lf 120410416439435) (lf 139104127393965) (lf 3473791)) (node (lf 7046897705) (lf 120410953375891) (lf 68727329366109) (lf 14362001443))) (node (node (node (lf 1138699) (lf 131955757547606) (lf 1138699) (lf 1138699)) (lf 7852204085) (lf 123709890978005) (lf 3522871)) (node (lf 117108525670547) (lf 1441222253529727008) (lf 66528037642313) (lf 3506535)) (node (lf 1318945) (lf 1679501) (lf 64329148424243) (lf 128652524994576)) (node (lf 58827831861259) (lf 2007253) (lf 8658067577) (lf 16912449571))) (node (node (node (lf 24740957921293) (lf 133055940280416) (lf 24740957921293) (lf 24740957921293)) (lf 1396146674501730326) (lf 8265136760400524181660) (lf 3178821)) (node (lf 10268893319) (lf 56630151028807) (lf 1630362445917470762) (lf 3408241)) (node (lf 88521223381137) (lf 113813011087502) (lf 66528306159701) (lf 10201374744)) (node (lf 15906218155) (lf 16711868629) (lf 3293443) (lf 475190))) (node (node (node (lf 13892722831) (lf 136355146301546) (lf 13892722831) (lf 13892722831)) (lf 136901614182553) (lf 106993846205060452603936802) (lf 3440975)) (node (lf 50031738724379) (lf 7047028807) (lf 59930564993069) (lf 3375481)) (node (lf 1482921) (lf 1728595) (lf 139104933028053) (lf 123155772080156)) (node (lf 62125695688749) (lf 51133398212635) (lf 3490073) (lf 14630469690))))) (node (node (node (node (node (lf 1204359) (lf 16107044922) (lf 1204359) (lf 1204359)) (lf 3288702993) (lf 12765570287955625000986) (lf 3375389)) (node (node (lf 79724190736521) (lf 136355683172466) (lf 79724190736521) (lf 79724190736521)) (lf 33539064422427) (lf 133056343859362) (lf 3293523)) (node (lf 10537361555) (lf 58829979639883) (lf 110016824868412175078228012) (lf 3506553)) (node (lf 56628540153895) (lf 50033618214931) (lf 1135043461982617780) (lf 133051376877596))) (node (node (node (lf 13355835527) (lf 126457662455886) (lf 13355835527) (lf 13355835527)) (lf 63225878437907) (lf 53332555816989) (lf 3408175)) (node (lf 10403111059) (lf 95509714816837451367415836) (lf 127558852821158) (lf 3440993)) (node (lf 8117414157133615939724) (lf 1053955576194228362) (lf 62129722695729) (lf 9663963152)) (node (lf 12416589993) (lf 1089988771796639890) (lf 14020102025498824769596) (lf 15033720928))) (node (node (node (lf 5033385995) (lf 14630559834) (lf 5033385995) (lf 5033385995)) (lf 16443154611) (lf 121510733455517) (lf 3506491)) (node (lf 1237015) (lf 614467) (lf 136905372803303) (lf 3359083)) (node (lf 6509830173) (lf 43435743043599) (lf 1666395090623021106) (lf 85772107743256)) (node (lf 128654404575394) (lf 47834326425623) (lf 8658034785) (lf 13825065006))) (node (node (node (lf 918828891648401546) (lf 16107044965) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825655849) (lf 6376087631) (lf 3342661)) (node (lf 963853893275631750) (lf 56630687883271) (lf 129758144512202) (lf 3539313)) (node (lf 811043) (lf 15101190289) (lf 68727597867093) (lf 136349643374616)) (node (lf 15906349229) (lf 16711950549) (lf 3514795) (lf 15033172022)))) (node (node (node (node (lf 1335443) (lf 13825065027) (lf 1335443) (lf 1335443)) (lf 7583703057) (lf 121510733439131) (lf 3195173)) (node (lf 11879587985) (lf 1414163272302936090) (lf 893029) (lf 3473751)) (node (lf 120407060603019) (lf 99740291233316286277107722) (lf 132507057873069) (lf 3391869)) (node (lf 88858040197222780681601030) (lf 120410953392339) (lf 13872528070710125199416) (lf 1335342))) (node (node (node (lf 7305658333200028598407) (lf 136353267253326) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 98968060313746) (lf 68725987057749) (lf 3522863)) (node (lf 14161240211) (lf 138551150149804) (lf 1908841) (lf 3539297)) (node (lf 1319063) (lf 7315497035) (lf 1657395039200673840) (lf 9664151568)) (node (lf 32438747504683) (lf 7852433491) (lf 139104597409980) (lf 15704809578))) (node (node (node (lf 11476787339) (lf 133055537627226) (lf 11476787339) (lf 11476787339)) (lf 16443154581) (lf 139103322218709) (lf 3375425)) (node (lf 47830433718279) (lf 696393) (lf 131957033582760) (lf 3506539)) (node (lf 6509830161) (lf 1504253957890457614) (lf 134156727894226) (lf 10200989720)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 1056865) (lf 827438))) (node (node (node (lf 43433863553039) (lf 128658296356966) (lf 43433863553039) (lf 43433863553039)) (lf 66524279136281) (lf 12987084341976450695200) (lf 3342663)) (node (lf 10330428900450345598984) (lf 127008023109831) (lf 1062978719843958954) (lf 3473779)) (node (lf 1859747) (lf 16174915729) (lf 112434676557187076642734132) (lf 10469359644)) (node (lf 25841409253391) (lf 136354475983060) (lf 3211535) (lf 16107044918)))) (node (node (node (node (lf 1543626759) (lf 15435874371) (lf 1543626759) (lf 1543626759)) (lf 131953275011240) (lf 120960977617050) (lf 3326245)) (node (lf 3422740499) (lf 4094124077) (lf 57731273482279) (lf 3391835)) (node (lf 1286173) (lf 120410282221707) (lf 139104396091597) (lf 3383707)) (node (lf 2751782921) (lf 120410819158163) (lf 16712016057) (lf 1335354))) (node (node (node (lf 84122371432583) (lf 14362124374) (lf 84122371432583) (lf 84122371432583)) (lf 4094074931) (lf 68725987057693) (lf 3408183)) (node (lf 29139004497941) (lf 3825606689) (lf 66527500755017) (lf 3359079)) (node (lf 1269903) (lf 15906480331) (lf 1990771) (lf 123154966773776)) (node (lf 32438747488267) (lf 16443416787) (lf 1139544861982818492) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 126458870415456) (lf 13624500363) (lf 13624500363)) (lf 30239992635415) (lf 139103322218653) (lf 3506497)) (node (lf 10256632912558071889926) (lf 1736908) (lf 59930564976683) (lf 3342701)) (node (lf 15100813469) (lf 13893197967) (lf 133605831098546) (lf 117657945423896)) (node (lf 11879686315) (lf 118211661586583) (lf 3227907) (lf 16241279022))) (node (node (node (lf 9731956875) (lf 138553901154406) (lf 9731956875) (lf 9731956875)) (lf 8120639529) (lf 1843361) (lf 3342667)) (node (lf 12416393365) (lf 117661570228358) (lf 62129722712141) (lf 3309941)) (node (lf 1417379) (lf 131955221430416) (lf 139104664576213) (lf 113260167282716)) (node (lf 1360112928808026126) (lf 1794139) (lf 3277079) (lf 548922)))) (node (node (node (node (lf 4764917767) (lf 117661569302606) (lf 4764917767) (lf 4764917767)) (lf 63225475784723) (lf 1810525) (lf 3162411)) (node (lf 5570453523) (lf 68723570860061) (lf 1612345848116068390) (lf 3342685)) (node (lf 103914386186381) (lf 129206509461643) (lf 1080994218401956012) (lf 3506559)) (node (lf 89464347826477860678582280) (lf 133605092909203) (lf 68727329366077) (lf 14362632278))) (node (node (node (lf 1812062219) (lf 133055269191766) (lf 1812062219) (lf 1812062219)) (lf 7852236853) (lf 123709890977997) (lf 3359035)) (node (lf 99516339658901) (lf 1441222253529661472) (lf 66528037642281) (lf 3539303)) (node (lf 18143888220177) (lf 15906611405) (lf 63228563054643) (lf 131951059927056)) (node (lf 90067113590792198824411146) (lf 1745045) (lf 8658067569) (lf 16912769148))) (node (node (node (lf 86321394720907) (lf 136354475212896) (lf 86321394720907) (lf 86321394720907)) (lf 1396146124410372118) (lf 6510338139) (lf 3195205)) (node (lf 14429659287) (lf 56630687899719) (lf 1630362445917274154) (lf 3441009)) (node (lf 123705863938193) (lf 15101190349) (lf 66528306159669) (lf 126454038577176)) (node (lf 12685025453) (lf 14430150809) (lf 3326211) (lf 548918))) (node (node (node (lf 13892706443) (lf 138554169589866) (lf 13892706443) (lf 13892706443)) (lf 101716906541208) (lf 106994141352965631956762658) (lf 3457359)) (node (lf 50031738707987) (lf 1477237857281687560) (lf 68727060930637) (lf 3408249)) (node (lf 1482925) (lf 50033618231379) (lf 139104933028021) (lf 10469810204)) (node (lf 3288719401) (lf 52232909905947) (lf 3162395) (lf 15033172026))))) (node (node (node (node (node (lf 1335431) (lf 16241279034) (lf 1335431) (lf 1335431)) (lf 7583703085) (lf 12765570287955624935450) (lf 3178785)) (node (node (lf 9731956877) (lf 138554706460786) (lf 9731956877) (lf 9731956877)) (lf 32439015923739) (lf 133056612294818) (lf 3342675)) (node (lf 10537361547) (lf 50033081278475) (lf 110016824881924623227781164) (lf 3187075)) (node (lf 30239724199943) (lf 63227757748243) (lf 2039929) (lf 136349911810076))) (node (node (node (lf 11208417415) (lf 128656685744206) (lf 11208417415) (lf 11208417415)) (lf 92487031301390908245950482) (lf 68725718605909) (lf 3440943)) (node (lf 12013723795) (lf 139100905971869) (lf 1044962122311188646) (lf 3473761)) (node (lf 8117414155484147122316) (lf 1053962173263995018) (lf 1657395039200706664) (lf 10939924496)) (node (lf 15637815465) (lf 1089990970819895442) (lf 14020102025498287898684) (lf 15435874339))) (node (node (node (lf 5033517067) (lf 126458467762266) (lf 5033517067) (lf 5033517067)) (lf 12685090997) (lf 139103053766861) (lf 3522875)) (node (lf 30238247673875) (lf 680003) (lf 132506789404841) (lf 3391851)) (node (lf 2214797329) (lf 52232104534031) (lf 134706483716307) (lf 10200834072)) (node (lf 1417261) (lf 1540282755446358086) (lf 1056889) (lf 14362001454))) (node (node (node (lf 1171471) (lf 16241279077) (lf 1171471) (lf 1171471)) (lf 3825655833) (lf 6376054863) (lf 3162439)) (node (lf 1253401) (lf 98530627489893313900199942) (lf 129758144512170) (lf 3359091)) (node (lf 1368227) (lf 16174932113) (lf 68727597867061) (lf 138548666662936)) (node (lf 15906218125) (lf 15101239449) (lf 3547567) (lf 827446)))) (node (node (node (node (lf 89070240874630) (lf 14362001475) (lf 89070240874630) (lf 89070240874630)) (lf 132503030833297) (lf 120410684874907) (lf 3227941)) (node (lf 6493974569610265067656) (lf 1414162721943142426) (lf 958565) (lf 3490135)) (node (lf 14698111123) (lf 120410416455883) (lf 139104127639757) (lf 3416479)) (node (lf 88859811084653856798556166) (lf 133605092925651) (lf 1693423836756607032) (lf 442403))) (node (node (node (lf 13745036271623) (lf 138552290541646) (lf 13745036271623) (lf 13745036271623)) (lf 133052988022946) (lf 53332555767837) (lf 3162419)) (node (lf 14161436819) (lf 4094107697) (lf 66528037642343) (lf 3162467)) (node (lf 1319055) (lf 7315628109) (lf 16175177961) (lf 113259361976336)) (node (lf 58827026571307) (lf 7852499029) (lf 139104597278908) (lf 16107044899))) (node (node (node (lf 13624270987) (lf 136354072559706) (lf 13624270987) (lf 13624270987)) (lf 31339772796967) (lf 123709890928797) (lf 3408193)) (node (lf 47832447000599) (lf 696397) (lf 136355080093864) (lf 3539307)) (node (lf 10625756950164750401552) (lf 1504253957890424846) (lf 134156727894194) (lf 10201022488)) (node (lf 4094042157) (lf 14430134471) (lf 3162371) (lf 15435874350))) (node (node (node (lf 43433863536651) (lf 131956831289446) (lf 43433863536651) (lf 43433863536651)) (lf 3825639449) (lf 12987084341976450695200) (lf 3424585)) (node (lf 10268893333) (lf 118211393151111) (lf 129207784521898) (lf 3539315)) (node (lf 434217) (lf 16175079569) (lf 139104933028083) (lf 10469425180)) (node (lf 1360113478899417126) (lf 123159665344664) (lf 3293455) (lf 16241279030)))) (node (node (node (node (lf 2617368583) (lf 15704342595) (lf 2617368583) (lf 2617368583)) (lf 1466419) (lf 120960977551514) (lf 3162407)) (node (lf 5570224147) (lf 4094124061) (lf 57731273252903) (lf 3490139)) (node (lf 85835946946058649289785356) (lf 129206375243915) (lf 139104396091565) (lf 3408255)) (node (lf 3825606697) (lf 133604958691475) (lf 136905574121656) (lf 13825064995))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 7852171315) (lf 68725718556701) (lf 3424567)) (node (lf 46731190542357) (lf 1441184869865881632) (lf 66527500754985) (lf 3424615)) (node (lf 1237135) (lf 1810637) (lf 64329148555347) (lf 9664503824)) (node (lf 58827831894059) (lf 14295916693) (lf 1056863) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 128657893703776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1396146674501828646) (lf 139103053717661) (lf 3522881)) (node (lf 10256777027746147745798) (lf 1630279) (lf 58830516477995) (lf 3285391)) (node (lf 10805780625) (lf 13893165199) (lf 2007157) (lf 119856968712216)) (node (lf 12684992683) (lf 118211594469526) (lf 3260675) (lf 16643981358))) (node (node (node (lf 9731956871) (lf 131957099724906) (lf 9731956871) (lf 9731956871)) (lf 8120639513) (lf 1859683) (lf 3359055)) (node (lf 6789122479188201341064) (lf 126457663250566) (lf 62129722712109) (lf 3342709)) (node (lf 1482915) (lf 131956429406352) (lf 139104664576181) (lf 117658213859356)) (node (lf 1450033) (lf 51133398278219) (lf 3293463) (lf 13825065018)))) (node (node (node (node (lf 13355786375) (lf 119860592590926) (lf 13355786375) (lf 13355786375)) (lf 32439284424723) (lf 53332555817045) (lf 3244331)) (node (lf 10403094675) (lf 8389107765) (lf 1612345298024710182) (lf 3318163)) (node (lf 6936696433977169445004) (lf 129207314768011) (lf 1135037413930401964) (lf 3539327)) (node (lf 11879653543) (lf 133605361344659) (lf 68727329235005) (lf 14630469667))) (node (node (node (lf 2885804043) (lf 136353804124246) (lf 2885804043) (lf 2885804043)) (lf 12416622771) (lf 139103322218715) (lf 3391803)) (node (lf 117108525703317) (lf 1441222253261226016) (lf 108807456308923179341512744) (lf 3211625)) (node (lf 2214830105) (lf 14832738445) (lf 1666395641519816786) (lf 133050571571216)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 8658067553) (lf 442414))) (node (node (node (lf 95117487743115) (lf 138553498501216) (lf 95117487743115) (lf 95117487743115)) (lf 1515577) (lf 6510338135) (lf 3227973)) (node (lf 118207768879239) (lf 56630687948871) (lf 1630361895557480490) (lf 3457393)) (node (lf 319523) (lf 16174932173) (lf 68727329415253) (lf 128653061865496)) (node (lf 11879686285) (lf 16711950551) (lf 3350935) (lf 13825065014))) (node (node (node (lf 13892706439) (lf 133057014022256) (lf 13892706439) (lf 13892706439)) (lf 136351858458792) (lf 106994141370980030466244642) (lf 3490127)) (node (lf 50031738707979) (lf 1663051) (lf 68727060930605) (lf 3424633)) (node (lf 98967590600866) (lf 63228026200147) (lf 1135043461982863540) (lf 126454307012636)) (node (lf 3288719377) (lf 52232909840411) (lf 3244315) (lf 827450))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca2445c48d0a09 0xd2a446c20d0402 0x59424d488f88c2 0x2234296489182be) (w 0x225638a86b49127 0x217244bc7010c4d 0x193244cc855095e 0x179c32b489b8e2a)) (q (w 0x227638086fe8caf 0x1c0436e489f8ca2 0x83415f46ff8dfe 0x228e24084a29143) (w 0x1a92452c7150c45 0x12bc2c546a58e02 0x17a438985b8914f 0x22ae38a86fa9153))) (q (q (w 0x1a84456c7150e25 0x22c623888af8b72 0x18f2459c8950df5 0x178c35c463d8e2a) (w 0x1bea45bc49f116b 0x22e62dc88ad915a 0x18ca311c89b0c45 0xc6420848ab9156)) (q (w 0x22f60d184d09177 0x1b6245fc33105a9 0xd8416a48c18e2a 0x23160d584e69187) (w 0x183c463c6f90da5 0x231c32f48c98a0a 0x7ba282c2d10a0a 0x229436c48c78312)))) (q (q (q (w 0x233610082be9197 0x233e42584250f05 0x1e0a468c71d0b71 0x117c41848d3852e) (w 0x118c42148d588ba 0xd6a46ac8d51066 0x12bc44948d7917e 0x23660db81f09127)) (q (w 0x89c30587070c5d 0x9a412b422782e2 0x236e14c82b88c5f 0x237610081ef0c46) (w 0x16ec2b3829b0b45 0x238619c853291bf 0x149c35ac8c10d69 0x23961af82d491c7))) (q (q (w 0x8fc11648e785ee 0x75c0ed85ac847f 0x23ae31e864c91d3 0x1054476c3b1117d) (w 0x15bc2a848ef882e 0x23ce3ce800e91e3 0x195447ac6ab0d51 0x23e6370867c91ef)) (q (w 0x18ac33fc6ab0cfd 0x17862f086368c57 0x23ee386870f0c9d 0x1a4e35087150d25) (w 0x18fa2f2c5e50c89 0x179434b48fd8e1e 0x23fe2e687fc8bcb 0x210a480c5c110bd))))) (q (q (q (q (w 0x1e8400749038b9a 0x214423188408f43 0x1ef63de800e920b 0x3a3d2c7a5001d) (w 0x41408387958f2a 0xb442ef8664920f 0x113416a49098c2a 0x10f416a490b88a2)) (q (w 0x243e38c85b8921b 0xf9c488c35d05a9 0x111c18784169227 0x245e1ee82d4922b) (w 0x246623284671061 0x246e3d0807d103d 0x7cc48ec5e30c51 0x1f4410491f8ca6))) (q (q (w 0x1f400749218f4a 0x248422f879d103a 0x118423388329247 0x1f1a491c923124b) (w 0x1f8a493c7cb08be 0x3a494c7e108c6 0x2142495c10f0222 0x18ca496c85f08ba)) (q (w 0x227c2c746338e2a 0x24c6319864c925f 0x85c145493384b6 0x10fc45f8410926b) (w 0x24e6380868a926f 0x1bec49dc7150d11 0x1e463c8800e927b 0x18a449fc6e10e35)))) (q (q (q (w 0x25060f986298b72 0x19ea316c5e70c59 0x9a441f467b9272 0x111c16a49438fc2) (w 0x251e49d86a0928b 0x21724a4c70f0e19 0x1f7a4a5c7e504d2 0x1764318494d9226)) (q (w 0x5fa114c6110452 0x196c16845d98f3a 0x5c42ef86148c63 0x185618d84168bbf) (w 0x1e763fe845f0ff1 0x18d2464c8c902e1 0x15bc2a7494f91fa 0x254e24084e692a3))) (q (q (w 0x1a524aac7150ced 0xda416a46958e1e 0x25662e3883e92af 0x256e41783631105) (w 0x257641d84c5106d 0x257e2e185c910b9 0x25862e685c710b9 0x1e2231bc8970c6d)) (q (w 0x1c4a44bc299052e 0x258e2dc82bd1136 0xa5c3bf49658546 0xa5c40349679002) (w 0xa8c3ec49698f0a 0x12bc24e496b8eda 0x25be3c6800e92db 0x14ca3ccc799001d)))))) (q (q (q (q (q (w 0x1aac38e44cf899e 0x21642e288808e3b 0x178c36f495f92be 0x210a4b9c52d12e3) (w 0x25d63bd885f0856 0x25de0eb81e509d5 0x1b124bcc3390a41 0x1bfc2c8497b8e2a)) (q (w 0x6dc14646ff8a4e 0x25fe0ff82be92fb 0x16dc0ff891f057d 0x260e1bd841a9303) (w 0x1904375c7010dd5 0x230646086c4930b 0x19344c3c7150dcd 0x262e19c851e9313))) (q (q (w 0x226c362498d8a66 0x5f413f46c58576 0x23ec15d427f82f2 0x624423489b8b4a) (w 0x6244c0498f8fc6 0x264e1c682d49323 0x3a4cac6fb0b21 0xa2a4cbc0e301c2)) (q (w 0x26024ccc2bb11d6 0x1194421499b829a 0x1c1c2e7499d9042 0x5c4000860b133f) (w 0x6e60d781b91343 0x163a4d1c4ad0b19 0x1ec39649a58ab6 0x1c3c37449a78fee)))) (q (q (q (w 0x17a437d858e8dd3 0x26a62db86e78dce 0xf0c12c88ab0b1d 0xf0e2db89a90a86) (w 0x21ea4d4c1b703e9 0x188c15e49ab84d2 0x7fc14c89ad83e2 0x173c00049af8b6e)) (q (w 0x252436d45cf8ba2 0x26c62ab85a28ba3 0x1e924d9c5590a85 0xbe41ad49b5821e) (w 0x18fc3878624936f 0x99c13487648c7f 0x23ae475828c9373 0x26ee2db82990576))) (q (q (w 0x26f640481b70fad 0x20aa4dfc2690f7d 0x1f7a4e0c85b08c2 0x20b24e1c7e508c2) (w 0x217a4e2c85d08c2 0x207a4e3c82f08c2 0x26764ce845d08c2 0x1d522f3c5e70c8d)) (q (w 0x11dc27249c984ce 0x2736136858e9397 0x12124e7c189093d 0x178c31c448582da) (w 0x274e18c835a93a3 0x20724eac5590785 0xc644ebc82108be 0xafa4ecc92511aa))))) (q (q (q (q (w 0x12bc4ca49db84d2 0x2776134899a932b 0x139a4efc4af0b21 0x178c32949e18a12) (w 0x278e2ab85aa8bc7 0x26662db82971331 0x16ba2f1c5e30dbd 0x95a4f2c5570522)) (q (w 0x14242d5494f929e 0x27a6110899893cf 0x25124f5c2210a89 0x27b620889458886) (w 0x1602492c92513ad 0x24c412c49d78776 0x155c2d749ef8576 0x1b2e37086ca93e3))) (q (q (w 0x92c2d549f38c86 0x274435c49f58b62 0xa2a4e8c49f04ae 0x6dc26e49f78442) (w 0x13744f9828c93f3 0x1b1e38786c693f7 0x1e624fec4df0c6a 0xe924ffc7a508c2)) (q (w 0x14c428e4a01876a 0x281627885b09407 0x55c3984a078522 0x282e2f382889413) (w 0x246a465c8cb03e1 0xd0c03f892108ba 0x62412b491b933a 0x1fec22e87fc9243)))) (q (q (q (w 0x215422e8846941b 0x28461df85b0941f 0x284e42a84611049 0x19c2340c7070d01) (w 0xb44185865b0e0e 0x243621d890c8ce3 0x228250ac07f12dd 0x7fc39e48a18b6e)) (q (w 0x28661008a178fa6 0x277a50bc88d142d 0x13cc2d34a1b8b6e 0x287e03f835a943b) (w 0x106a510c3d905a9 0x13cc2954a238732 0x289e38086b6944b 0x105a514c2ed06b5))) (q (q (w 0xac1eb4a2b887a 0xee416a4a2d804e 0x106a518c337145f 0xccc20a4a339256) (w 0x28de1dd82d4946b 0x105251cc2ef07ad 0x28f616a8a3b8772 0x96c31bc63703dd)) (q (w 0x29061d982d4947f 0x1b62521ca31082d 0x1ad424e4a458c66 0x137235ac5b70a5a) (w 0x4c41ad4a478d96 0x1e8423188f28263 0x1d263a4800e9493 0x17a62f4870b0b4d))))))) (q (q (q (q (q (q (w 0xb44000899f0cb5 0x2cc019802f0cb7 0x4f407580ed016e 0x86410f89a0933f) (w 0x20b4232884e9497 0x5ce0b9800e949b 0x293e3f184650fbd 0x29463a984650ead)) (q (w 0xfc2529c4770a9d 0x118c40e4a5585a6 0x5c248cc919103e 0xeec2d549099212) (w 0x209c233883894af 0x1cc4233872e94b3 0x1f1423387c694b7 0x20ec233882894bb))) (q (q (w 0x29862f3828a94bf 0x298e3fc84630ff5 0x211a532c63704b9 0x2992533c83708c6) (w 0x118c3e44a658312 0x118c3ab4a698f8e 0x99c3a54a6b8eaa 0x118c4254a6d8f7e)) (q (w 0x8045324a6f9076 0x29963e588590fca 0x29c6413846110ad 0x29ce3e284610f95) (w 0x1f409c805306b5 0x29de35586e294eb 0x29e62238313082d 0x105453dc3bf0a99)))) (q (q (q (w 0x10fc2d74a7d8726 0x96449882be94ff 0x8a611481709503 0xa3251aca350835) (w 0x22b42c74a83853a 0x2a162ac88ad8b72 0x1c5a543c8af08d9 0x16e42018a898d2a)) (q (w 0x11742df84231517 0xc04183865a951b 0x2a46240854c951f 0xc92549c1e50b55) (w 0x2a5620a841100a6 0x2a5e2e082a30575 0x24be2e3892f0575 0x153425685570b15))) (q (q (w 0x13cc26c4a998946 0xf2c4a384709537 0x2a7e14c87f2953b 0x2a861c2837d0cb5) (w 0xb52551c3e705a9 0x146416a4aa587ca 0xe3419145198a66 0xbb41eb4aa785aa)) (q (w 0x2aae21184069553 0x1a4e202869308d9 0xc44556c50f09c9 0x29de53b86a8955f) (w 0x1ca40a684711126 0x2ace25885269563 0x1d2a55ac5090fb1 0x2ad43e94ab7819e))))) (q (q (q (q (w 0x11b255ac5c30b76 0x1a3a352c68b0d4a 0x16e238ec5b90e3a 0x10d45434ab98e2e) (w 0x2af62118a869577 0x16e4386870f0e2d 0xb422d0c5a10e1b 0x79c09446658cca)) (q (w 0x1c5e38585a28e1f 0x12642dc893f0d71 0x24fe3e984af0d73 0x12bc24c88b30b21) (w 0x169a55fc7cf0fa6 0xa640a582bb11f6 0x1f6421187c111f7 0xf5c16b8abf0a12))) (q (q (w 0xd6a560c26d09e2 0x29c1e9800f00fa 0x1e341ee874b1582 0x153423b85510f7e) (w 0x1f241ed87d70776 0x12bc47184989583 0x2b0451087ca91c7 0x97c47d4ac185a6)) (q (w 0x14bc3ec85970846 0x1ec3e083790a12 0xb4c27883e90e96 0xf943e584690ae2) (w 0xde247dc2f906b6 0xa643e04ac380f6 0x1aac38885a7158b 0x1f64211846b0d52)))) (q (q (q (w 0x11a42788ac30a12 0xbe617c835b05a6 0x1b84388c71b0b71 0x12bc29386df8dbe) (w 0xbe43e583630fa6 0x2b0453488fb0fae 0xbe63e487cf09e2 0x22c237fc4af0dfd)) (q (w 0x1d2c23288fb8296 0xb4c51083dd0f96 0x33c0a58a9c9583 0xfa455b83ca953b) (w 0x16e438c87010d16 0x1f3c16f84650f7e 0x2b0e1f287ca956f 0x17a2563c6ab0d1d))) (q (q (w 0x16e43e087130532 0x1f6421184650bd3 0xb7c47187d30a12 0x298438f4ac989e2) (w 0x16e42f483f90532 0x1f6434783c70f82 0x2afc46885090d56 0x154423b8217137e)) (q (w 0x119427883bb0a9a 0x1a3e3e787c505be 0x2b043e38ab70fae 0xbe63e482f90f8a) (w 0x1c7a530c6d90a4d 0x16e41478ab78bce 0x2b063c6892a957f 0xbe63c68a3305f1)))))) (q (q (q (q (q (w 0x1f4c519c8b9114d 0x2b363c6822c9597 0x1384567c3bb0a99 0x196431d42f985f2) (w 0x16e412c871f0c77 0x2b4e067826d15a3 0x17a621184f10bd1 0x11741698a210f96)) (q (w 0x2b561698a210f96 0x11aa56bc14b150d 0x5f411648af915e 0x1e341b1852115b3) (w 0xf943eb4adb800a 0xeec2a88adb0d1e 0x166416985e90f96 0x1f2456a87c714d2))) (q (q (w 0x841ad45e985f2 0x1efa010ca3905de 0x1f5c37f868f84da 0x1bfe1ee83db0e96) (w 0x2a761f48a9d0e95 0xb5c54e88e30fad 0x13c41bc807906b6 0x14243e987cf05a6)) (q (w 0x2a743eb43798f96 0xde43e282df1592 0x1f1c3e587cf0f7e 0x15d42a684770dfe) (w 0x1f3c17c85090fa6 0x904116437989e2 0xde43c6890b0b5e 0xbe42ba8551000a)))) (q (q (q (w 0x14243e986ff14d2 0x1f3c27885e90fb2 0x15e456643798f92 0x15e6270854d0aaa) (w 0xde617c800506f2 0xde42f4c3b90821 0xbe617c80050af2 0xde62938a7708d5)) (q (w 0xbe617c8481159d 0x1f4c2e48aa50f95 0x1f642df8ac28af3 0x2ad43eb85790a12) (w 0x1ca217cc2d305f2 0xce416a46ff80f6 0xb5217cc2f911c7 0xbe419c8a9d8762))) (q (q (w 0x2ad61c788e285f3 0xb7c38ec71d078d 0x12bc2e48a609587 0x1c54350846a94c3) (w 0x2b361d883a29593 0xbd232fc65f05a1 0x128c56ac4a50056 0x12aa56ec4ad15b7)) (q (w 0xa2245ec4a3117a 0x15bc2d54adf958a 0x2b8e21188ae95c3 0x1e344cb4ae588ba) (w 0x2b9e0a68728932f 0x11643b68141150d 0x1f64574cae1083a 0x11741f1874b15ca))))) (q (q (q (q (w 0x24aa572c2d505f2 0x1f02495c78d0042 0x191427581ab1506 0x29cc23586a90d56) (w 0x25143b687d91256 0x3e4208841d0892 0x2b943e48a350626 0x191616a82f908d2)) (q (w 0x191632283df0f95 0x1f643e5890b15c1 0x1c4a495c5bd0b92 0x108c2dc845f1592) (w 0x1042541c7c708be 0x2b263e48313066e 0x1f02541c2d51506 0xf3412a8adf95be))) (q (q (w 0x127c258818b1542 0x13ac23b81ab0932 0xd2c17f830709ca 0x191c34586b70cfa) (w 0x1c6c32c87010dc2 0x1f0c2dc871f0e32 0xb5419487cd0f16 0x1f1416f8a5d0f7e)) (q (w 0x1f1c54187cb1222 0xbe43e9892b0c8a 0x10f4208418b8f9e 0x1a2e3e482558626) (w 0xb5454187cb0316 0xbe43e9892b0c8a 0x191619b8ae08317 0xbe416a818b0fb2)))) (q (q (q (w 0xf2c4a3846a8317 0xf5c06e83f2928f 0x1c0435b849905ae 0x139423b85b90e32) (w 0x117417c82d50622 0x1f2c3eb84af0b86 0x15440be85849507 0x14400780ab0386)) (q (w 0x13ac54187c9146a 0xbe43c683110042 0xb42010c59905aa 0x1a7c16d86638cc6) (w 0x5c423b86130932 0x15942b381970a9a 0x229c2c8852d0aae 0x1aac38286bb0dc6))) (q (q (w 0xde423584ff0d52 0x104216dc4af0b86 0x108c3e483798626 0x1f1453982db083a) (w 0x1e2c3e187cb0042 0xb5419487cf0f9a 0x860c587d70fa6 0x12642ab84770a99)) (q (w 0x1c0437d86b7114e 0x170c38987190e2a 0x9142c242db895e 0x16e235bc54d0aaa) (w 0x22e42c842db85b6 0x11943df826d0e0b 0x1f4c3eb84af0b86 0xf843a5868b0f9e)))))))) (q (q (q (q (q (q (q (w 0xb54010835d0f8a 0x170c57140218316 0x1a2e3e384630fae 0x24443e282df0d71) (w 0x170c231868b0f96 0x1f3c3e987d7095e 0x62c2cc86b708ee 0xb5456480210f8e)) (q (w 0xb6e2e182da8043 0x1a2e3e9845d0f9e 0x1a2c16b80dd07ad 0x62c3eb87cb07e6) (w 0x119445c858a8d73 0x16ac2ab835d0f8a 0xb5417c86b91216 0x62c3eb84af0b86))) (q (q (w 0x843ec87cf0fa6 0x1c6618989ec8d73 0x1f3c2e183611561 0x1f1416f868a9173) (w 0x1f5c3e987cf1172 0x1c6453487c70f92 0xb6c3eb468b8fb2 0x1f2c48887c505be)) (q (w 0x1ae43e38a690d16 0x843ec87190f92 0x1f4c0c582d50f9e 0x16fc232846a8043) (w 0x1c4c38a86a10846 0x1f1423285bf0b72 0x62e16a802106be 0x62c16dc3690f95)))) (q (q (q (w 0x1bfa0c5c02105aa 0x22bc3e5468b829a 0x26fc0a682ba8d73 0x16e438987150c9a) (w 0x16c439485c50522 0xcdc1b687cb14e6 0x19143eb835f12ae 0xb5417c818b0fb2)) (q (w 0xdf454740218042 0xf1c25a801b070a 0x1a2424c849f0696 0x1aac38a86bb0cee) (w 0x11ac4a386a90d42 0x2b220c5c2df0b8a 0x2b5a010c2d50042 0x2b843a587d90846))) (q (q (w 0xb4c2bc83b907d2 0x85c0d58ade8af3 0xaec1f48a6c8c8b 0x9643df4677958a) (w 0x1aac32a86768d13 0x1ca40a6846f0d52 0xfd4534857906ce 0xd2a2bcc42305f2)) (q (w 0x19f432284eb05fe 0x1c6c32c86e10c8e 0x1f1416f85b90e3e 0x29a43e787c70af2) (w 0x1a5a2bcc2f907ea 0xee457046458d56 0x1f642df85788cef 0x2a943e582f90cee))))) (q (q (q (q (w 0x15c42a882d307b6 0x2b1414545798042 0x16e438f86590c8e 0xee420a80f90f82) (w 0x110c5704647842e 0x29742e086468cb3 0x17a61ed85e90632 0x1f62323cab70b71)) (q (w 0x15e43e486590bd2 0x842b8855105f2 0x17a649f87ce8af3 0x1f3a32cc065024d) (w 0x1b6444946779596 0x1a5e2dc87130e2a 0x1d2a354c3bb0041 0x1bfe3e586bb91f6))) (q (q (w 0x8416983d9122e 0x1c5656987be8e27 0x2b8c3e583e70e96 0x154410b88bb0f92) (w 0x16ac3ec87130f8e 0x1f5c35482f90772 0x62a38cc0210af2 0x1d2c1f387cb0846)) (q (w 0x1f343c587c30e2a 0xd2a45cc7cf0fae 0x16e438d86e10cfa 0x22e43e4841105fe) (w 0x1f1c38c87c505be 0xee42d587d90e26 0x1f3c2bc802105f2 0x154410b854d08ee)))) (q (q (q (w 0x191c145467d8d52 0x2ac56c81c28c8f 0xc64275841b00a2 0x1c6622185aa8e27) (w 0x1c6e53983d914b9 0x1f2a45cc13f1331 0x1f24534845d07b2 0x154433e871b0e26)) (q (w 0x8417c878d0d52 0x139402a83228cfb 0x11342d546a989ce 0x1f2c38dc5750e27) (w 0x1e362dd85c50fb2 0x108c47dc5ab0fb1 0x1f0c0c5893f883a 0x19f20c5c7cd0f16))) (q (q (w 0x842bc87d70f1a 0x2a24202402185f2 0x10ec45d45798b72 0x1e3648585aa8cfb) (w 0x223a4a3c2df0695 0x2b3c45f4a8385be 0xbe4010848109ca 0x11941b586968043)) (q (w 0x2a2613382be8d2f 0x24ae49585c30fad 0x120a54eca9d0041 0x59c0c8448382da) (w 0x121e0b684868323 0x7120e1c1690385 0x5ac11741c582d2 0x8b60b5822c845f)))))) (q (q (q (q (q (w 0x285211fc16b047d 0x5840df4a1580fa 0x229e2e188a6837f 0x15aa25fc48b097d) (w 0xb0c175456b891e 0xc36162830c85d7 0x702185c2c50615 0x122c26041c182c2)) (q (w 0x130e24584c28983 0x15a22b6c48f0ad9 0x57c0c64569891e 0x141e2468506831b) (w 0xe2a281c48d0a05 0xb1c1c4438b858e 0x6f60b081bc8713 0xba20c7c15f031d))) (q (q (w 0xb0c17342e98586 0x11f60b2847c85cf 0x11fa23dc16508f5 0x17144e6447f82ca) (w 0x2aae22e8aaa939b 0x89a558c5c908e1 0x172c46e422782c6 0x6e60b081b891bb)) (q (w 0x2af2547c2c5151d 0xb1c5504ab788ba 0x1a4e22e86929543 0x24b2c5c112c9) (w 0x177400045db8bb6 0x174e2e980008bbb 0x22eac5d50001 0x182c0b840018bae)))) (q (q (q (w 0x182e30681708baf 0x5c2306c60f02e1 0x184c0b8460f8c22 0x67630d819c82e3) (w 0xb42308c65d05a1 0x19bc17e42d18cc2 0x16e638f85b885fb 0xbf22fcc7010bf1)) (q (w 0x1b840ce42fd8e02 0x17ee35585fa833b 0x199a309c7070d5d 0x1c1c2f5461b8e0e) (w 0x17c638385f08bd7 0x185a2fec7070bf9 0x1c1c30e46178e0e 0x174e38485d28c3b))) (q (q (w 0x1842305c7090c15 0x1be42ea46118e12 0x183637c860c8bab 0x186232ec6f90cbd) (w 0x1b5c00046198dae 0x183e36b860e8003 0x17ba168c6d705a1 0x1a7c2fb45ef8d3e)) (q (w 0x180e34f86028bef 0x1a1232fc69f0cd5 0x1a7c2ed46618d3e 0x198e34f86628bb7) (w 0x3a2eec64b0bb9 0x5dc007416782ce 0x5b60b6800e82ef 0x3a0b4c169001d))))) (q (q (q (q (w 0x5d4007416b82d6 0x192e3d4800e82eb 0x3a333c7b5001d 0x1dac007466b8f62) (w 0x1a163dc800e8cdf 0x3a34fc7ad001d 0x1c0bf400f8e4e 0x2e005817e800f)) (q (w 0x11f2006c00d02fd 0xb2423d417f8592 0x11f6164847e88f7 0x11ea0bfc48902fd) (w 0x122423e447b8912 0x11fe19c8a0288fb 0x224a355c5c111b5 0x16fc55b46af8b86))) (q (q (w 0x1b861bd871c8daf 0xcc427246f98042 0x1c1e2e087d88e03 0xda43e947098f1a) (w 0x1be438fc92b0e3b 0x1f1c48887c505be 0xb4c3e782f914d2 0x1a3c2c84727953a)) (q (w 0x1a3c257871c8d1f 0x1f5c3a5890f113a 0x2a743e783df07c2 0x1c761ae87c48d1f) (w 0xdac357476b88ca 0x2a743b5868e8d5f 0x2a7417c87270e3e 0x2b14146468f8f92)))) (q (q (q (w 0x3e43e08ab911fa 0x13ac21e84170356 0x1e343ec85c10626 0x24442728a5d0a8e) (w 0xbe434783990626 0x1a3e54e82d30042 0x82393c5c70fad 0xbe424084e511da)) (q (w 0xc144a3468f8d1e 0x13cc3c687d88f53 0x1f44257852709e2 0x1ea43e247ad8d1e) (w 0x1a3c241854c8f63 0xec416a83bb0f6b 0x1c0b547b985aa 0x1eb43e948938016))) (q (q (w 0x1eb6388897106d2 0x1eb43b5c76b0f91 0x236e14b82ba8f5b 0x1f5c3e787ad0f71) (w 0x23e41ae87b08f5b 0x2bc2a747b18e22 0x1ed41ef892b8746 0x1ee416984830f5a)) (q (w 0x2ad438447ad8d1e 0x153c16980af0746 0x1eb434784830a9a 0x1a5c3e247098f72) (w 0x1f5c1b4835d0fa6 0x1f1234bc7b90f9e 0xda41ae867708ca 0x1a5e34b87c88f5b))))))) (q (q (q (q (q (q (w 0xf7c3e38a690f61 0x1f443e487b90f9e 0x193234bc6970d1e 0x1b7c29547b19152) (w 0x1bec4df858e8f6b 0x33c3df49479152 0x234456383c91407 0x1c9c2b78706953b)) (q (w 0x104234bc7090d2e 0x1c2621e87078662 0x24f62c7893d0791 0x2ad61ae8ac30f89) (w 0x1f1c55a835d14b9 0x1f3c384837b0732 0x1c7a34bc7b90d2e 0x1ee434b87098672))) (q (q (w 0x1c7e31d82588d2f 0x15523dcc3b314f5 0x1f5a53dc54f076a 0x2a943e3874b0e2a) (w 0x154410b83d907ce 0x14aa38ac2d50776 0x1b2c3884ab5841a 0x2a6e3e887d31536)) (q (w 0x147255bc2410459 0x2b0e2d78abd83ca 0xec438a47138e26 0xe3c534471585aa) (w 0x26fc45c4ac98726 0x85c07c876d0f82 0x1f5c2a884150212 0x2a941dd8a690e96)))) (q (q (q (w 0x1c5456483d907ce 0x14aa38ac2d50772 0x177a45cc365111a 0xb6432d4ac98542) (w 0x178c15e465b85c2 0x25c42954acb8532 0x2b6623b88bc959f 0x25ec1a584d905ae)) (q (w 0x223429586d912aa 0x11dc56e4adf86d6 0x2b9605483a295bb 0xae2575c5dd0d65) (w 0x1b941f5865714da 0x2b14446852b15be 0x1c5434b830506d6 0x1a3c3e887d309e6))) (q (q (w 0x29b63d882be8d2f 0xda438a86970e39 0x1c4b746978e2a 0x154238ec00b001a) (w 0x2bb610b8adf86f6 0x2bbe25681810951 0x31409c4af185ae 0x10241e480f915e7)) (q (w 0x6403482d91542 0x2b1c1a6834b00ce 0x234418286950cfe 0x11d439487c51572) (w 0x1e2c3e6836b06ba 0x1c5434787d10652 0xce457040698f8e 0x1efc13688ac95eb))))) (q (q (q (q (w 0x1e342ab83e10e96 0x1f6403487d70672 0x114457a87150d2e 0x1a638a86970fb2) (w 0x89a34bc21714a5 0x94404a8233097a 0x1bec1e488ad0b16 0xa2c4688ac71152)) (q (w 0x1e342d885570522 0x14ac27984f70fb2 0x2ae445488fd0db2 0x14d43e6888d0f82) (w 0x1f2421e868f0fa2 0x89e07c871500d2 0x1f1a3dac4f30f69 0x1f4c1bd8399044e))) (q (q (w 0xce41b48411082e 0x1f2421e836b0662 0x89e3eb871500d2 0x1db2446cac50575) (w 0x2234529c13f0212 0x4244b5488d84ee 0x1d2a4b5c147057a 0x1b9432b896b07d6)) (q (w 0x1f4c50b84f30a56 0xcc41b48729082e 0x1f6421e87d106d6 0x3e41bd841492d7) (w 0x10f41cc870695ef 0x89c57a896a95f3 0x1a3c03487c9087a 0xe6452e40698e2a)))) (q (q (q (w 0x10f4198835d0822 0x1a638a80690ed6 0x89e16a83e50e4d 0x1a6034870900d2) (w 0x24f2347c6570575 0x1ec415d4709819e 0x1c9e11087be8e2b 0x14823b5c3b50b5d)) (q (w 0x1394277893d83b6 0x2bee45e87ce92d7 0x149a57ec0cf0791 0x2a1257fc5ab09e2) (w 0xf42044b0184ee 0x2a3c2e78b03869a 0x1f1406480cd0bae 0xf24103820b0976))) (q (q (w 0x157415c85271172 0x1b6434a867f158e 0x2ae446888ad0c9a 0x1e2c3e187cd1152) (w 0xa4427882770706 0x2c043ec85af0b56 0xeec3e98a2f0752 0xf643e383e70e96)) (q (w 0x1f5c03487d505aa 0x1c261368708819b 0xb8445cc2d9151d 0x1b0633186c0960b) (w 0x162a583c5dd0d85 0x1efa56ec53f15ba 0x1c52384c5590e12 0x1c243ec85af0522)))))) (q (q (q (q (q (w 0x9dc1b78729028e 0xeec3e3874b0706 0x28bc16a83d907ce 0x33403487d50fae) (w 0xaec4f2858e819b 0x1a4449d86570df6 0x182c35f84be8e13 0x2c2e575847a9613)) (q (w 0xf1c26c86cb0d19 0xe0c18282df08f2 0x22363d8888c961b 0x1f02587c06706b5) (w 0xb7c57d47278e4e 0x294c38a4afb85ae 0x22343ec8a7f0522 0xeec3a5841504ee))) (q (q (w 0x3343e483b107ce 0x3363eb8a2f05aa 0x4f413b89e90f7d 0x1a43ea83650e52) (w 0x1f043b68a5d0fae 0x10543a580f90212 0xf641d883e714d2 0x33651782d5019a)) (q (w 0x1c5627f84fd1211 0x332446c4f30a4d 0x16aa529c2d507ca 0x2c462bd8ac39586) (w 0x1042589c57b0b55 0xc644b54b1585fe 0x2c5e2f1852c92d7 0x2c5c15e4b19857e)))) (q (q (q (w 0x155c2ac88fa962f 0x2c6e125858091f7 0x4a4092809f0181 0x1f1c1c18adc963b) (w 0x243c44e86eb0f5a 0x1eb603487d514a6 0x2c061f08b010e95 0x1a43ea85590f5a)) (q (w 0x1bac44e8adc8f5b 0x1f5a56ec677121e 0x2c6c2d847ad8f5a 0xce45294b1b8b56) (w 0x114403482d31636 0x1f243d687d914a6 0x16bc17c8abc8f5b 0xb542ba841d127e))) (q (q (w 0x184433482ea963f 0x223c1a684bb0032 0x234444e867f0b16 0xce449f4b21921e) (w 0x2c8e46888f508d6 0xaf2592c33309c9 0x14cc0fb836d15ce 0x145420e85b10522)) (q (w 0x23d42dc865708d6 0xb741e34b2791a2 0x184c1bd866302fe 0x9c42eb854d02e2) (w 0x137426c81b308ee 0x108449f84f10f82 0x1f543c587c30f9a 0xb541d4857508d6))))) (q (q (q (q (w 0x162c256819b164e 0x24e444e86c711ea 0x243c55c88d1115a 0x1f243e287d1060a) (w 0x62c3e741b38faa 0x1f5c23b84810a8e 0x1aa20c5c02105f2 0xbe40c582dd8e02)) (q (w 0x1f243e287d70366 0x196a0d9c7c70faa 0xdec14583c701fa 0x11dc53d854d042e) (w 0x137426c82d50376 0x13c428a87c10522 0x10841d7893f0b5e 0x1e2c3e187cd083a))) (q (q (w 0x23d423583050aae 0x23442f389390d8e 0x1f642dc890f1572 0x279c59286a88377) (w 0x6ec3e882f90316 0x1f143e381b30aae 0x62e3ea87d90f92 0xb7c3e7848115f5)) (q (w 0x6ce010837b078e 0x17720ddc8fb15b9 0x137420480430126 0x2c0c2ee465b860a) (w 0x11ec2a28095151e 0x1ac40dd84f10cb6 0x108420f86630cca 0xb7c16c82e1083a)))) (q (q (q (w 0x23d41e383c908d6 0x1bac34a86c70cfe 0x243c55c88d11272 0x1f143c587c30f9a) (w 0x2a2a0ddc7c70706 0x64175465b860a 0x2a2e1a6888f0e03 0x1f0414881c90519)) (q (w 0x155c2ae85af02e2 0x2b7620e878b0f9a 0x11ec56e83f70a7d 0x1ac4545830507f6) (w 0x12ec30886630cd2 0x149c29584af097a 0x107c21087c30f9a 0x243c37585b90bce))) (q (q (w 0x22a436c88d10cfe 0x12b40c084a49517 0x2b7611085910c5e 0x1f3c3df89bf0f82) (w 0xc1427884d908f2 0x26fe29a84d3090e 0x22b42c5819b097d 0x227423c853715f7)) (q (w 0x116416a4b03921e 0x11dc2a24b2588ae 0x2ca62ef86d4964f 0x1f2c54583c10375) (w 0x6ee3e287d30fae 0x13c449f83bb1635 0x10743e585350376 0x29842ab8b208377))))))))) (q (q (q (q (q (q (q (q (w 0x1f0c3e688a91646 0xbe43e883050fa6 0x1f541e087d709e2 0xa340d5895294c3) (w 0x179c18283fb0fa2 0x1f0c3e685b91642 0x19dc248841f0842 0x16c43e085570522)) (q (w 0xfb41e08a61127e 0x6ec3ea8b1f05a6 0x1ae420e8421083e 0x1f143eb87cb0fa6) (w 0x1b1c4df41bb8fb2 0x243c55c863b113a 0x19de28487d10b72 0x1c724dfc3b914ad))) (q (q (w 0x2c6a52bc211041e 0x14d433b8a61937e 0x1b1426c46778fae 0x1d2c23b814b04ee) (w 0xa440c589170a9a 0xc142ba83b10b5e 0xbe428a87d105aa 0x1f243e287d709e2)) (q (w 0x251a0c5c7d90faa 0x19dc0c5893f0aae 0x1f2c0dd86b9083a 0x1f643e487c50fae) (w 0x6ee0a582ba8317 0x12f429681970b19 0x11a41a1818a8cef 0x140a0c5cae307ea)))) (q (q (q (w 0x11dc2a045038da6 0x24fe0ea81c28d8b 0x1c061a687010695 0x1ada545c2a102e1) (w 0x541a84b1f8902 0x1392590c2e10796 0x8ec2b54b2b8902 0xe3c2a64b2d8b22)) (q (w 0x2cb42c54b2f8aea 0xf1c1fb888e965b 0x142426e87d0911f 0x145454a4b3189e2) (w 0x632599c3430a12 0x16440ca801304a6 0x12d417e834f093a 0x1f0c3e6861905a2))) (q (q (w 0x2a2a009c89d144e 0x66c25a82390cc6 0x1564542858b0b46 0x10c400986830716) (w 0x1f342788b330fb2 0x10743e4878b0f86 0x19fc55c8949113a 0x25c1d5837b11a2)) (q (w 0x243c49c83c70796 0xcac1a5418d85be 0x14cc52b8372832b 0x162c2568b1b05a6) (w 0x16c42d585570496 0x542ee42538fae 0xbf61a7834b0082 0xb7c1e583c7012e))))) (q (q (q (q (w 0x19943e1878b0f8e 0x1f642ac858b096a 0x1a0c1c5853504a6 0x25c0c681950026) (w 0x19fc1e383cb0756 0x243c4688939113a 0xd0c3e187cd05be 0x10740c584690fae)) (q (w 0x15ac45640138f8e 0x2cb425f816f0336 0x184433186bf0dea 0x1efa0b7c90f113a) (w 0x26942a183c904a2 0xe2a0c6c55b0756 0x18661e383cb012e 0x145416a83931665))) (q (q (w 0x3443df46838faa 0x1a0e20e868294af 0xf1c1e5838705f9 0x1a6c34e865d05b2) (w 0x1a0c0c6869d8872 0x1f243c587c30f9a 0x243c44e86eb1272 0x11c40a285990cfe)) (q (w 0x2cb20c6c8d111ea 0x184c25186f1095a 0x1a0e23b87cf02fe 0x1bc61c38b071605) (w 0x314545c1090271 0xfc34186f10792 0x2cc426c82d700ce 0xcac0ca834d1642)))) (q (q (q (w 0x1db40c682cb059e 0x166428487d1028a 0x148c3e4878b0f86 0x1b1c487889d1272) (w 0x4ec278867f1572 0x63646888f508e2 0x25c1c582fd0d0d 0x1362165c3c70796)) (q (w 0x2a6424087d1162a 0x1b1c487889d06f6 0xb5c3ea87c91572 0x1f4418484d8859f) (w 0xf2452b85dd05f2 0x1994358817f059e 0xb2c16c82e10cc6 0x1e2c3e187cd0faa))) (q (q (w 0x1b1c48789390f9e 0x13c4468867f1572 0x2a1415885a285fb 0x10c421682fd0ab2) (w 0x1f5c238818d0fb2 0x4c3e3841d0316 0x234447a8ab91292 0xb64165418d89e2)) (q (w 0x243c44e8afa85fb 0x4ec0338a8a8717 0x42420b46f1818a 0xc2452b85dc9517) (w 0xd3417f8b2b0fa2 0x166c16783c90de2 0x1db417084710716 0x1a0421a817f0c32)))))) (q (q (q (q (q (w 0x18c40b786bf0d62 0x1f3430886630cca 0x23d43e78523083a 0x19fc17e87c90faa) (w 0x1e2c487893911a2 0xb3c1e4416f8f86 0xd3416b86f10d06 0xcac0ca876d08e2)) (q (w 0x5bc2188433065e 0x24e43e7841d0f92 0x23d433f890f113a 0x1afc1c5416f91a2) (w 0x1bc41a741958c22 0x65416c84710796 0x10d421885590eda 0x5bc29a82530fb2))) (q (q (w 0x1f5c1a187c30f9a 0x10740c587c908d2 0x24e400985230f8e 0x23d433f890f113a) (w 0x1c720b7c18d11a2 0xaa415384a9033e 0x16c416b84ad0a66 0x1db43ec83c70b16)) (q (w 0x10bc21683ab075e 0x24e444e818d02de 0x1f1c20e87d7121e 0x105a009c0130f9e) (w 0x636086816f863e 0x1f541e3837b0041 0xb541c98020859f 0xeae08484148717)))) (q (q (q (w 0x139a217c0a912dd 0xc7c29f8477127e 0x42420a841706f6 0x73c2d146118a66) (w 0x8cc0b884ff0a56 0x198c358847b0a82 0x2a1433b858b0976 0x243c44e86eb0ab2)) (q (w 0x1c444b88ab91292 0x149c2cd858a839f 0xb3c16b88a28b37 0x1f3426981cf0faa) (w 0x243c49c878b0f86 0xad454242cf8f9e 0x5c446f81bc8cef 0x2a6c26d83090392))) (q (q (w 0x13cc295867702fe 0x1e2c3e682cf0fa2 0x25c455c89490d8e 0x12bc35887d30e22) (w 0x12ec32e86630c3e 0x10b42cd84ad097a 0x22743e187cd0862 0x11c43888971121e)) (q (w 0x6f63e988d111ea 0xcbc167c2b50a55 0x1f340a2869d0613 0x1a722cdc78b0f86) (w 0x1e2c3e187cd028a 0xf2429d86888d3b 0xcac3b6834d0de2 0x166c456869d0866))))) (q (q (q (q (w 0x24e42dc863b0f92 0x1c444b8867f121e 0x1a2646888f508e2 0x24e434481b30fa9) (w 0x4c0de87d3121e 0x6ce0c587d70f8e 0x136437885370791 0xcbc195876d069a)) (q (w 0x166c456869d0866 0x1b1c48789390f92 0x1c444b8867f1572 0x10ce46888f508e2) (w 0x10e632e869b0871 0xcbc195868309b1 0x1f0c3e681450872 0x10cc17e82cb05ae))) (q (q (w 0x1e2c3e181b30fa2 0x1b1c487889d1272 0x23d4238867f1572 0x4c0de87d311a2) (w 0x6ce0c587d70f8e 0x17a41e385370595 0x6cc24882df114e 0x62c3eb878b0f86)) (q (w 0x243c44e89390f8e 0x4c3e988d10cfe 0x4c1d789468027 0x2741c440138fae) (w 0x820d9c5410a7e 0x1ac423d41bd8732 0x142c18984e485fb 0xbcc51684a88867)))) (q (q (q (w 0x105418f810b12de 0x142c4c945378822 0x25ba29bc6110a6e 0x104420b839b021a) (w 0x14dc24384a305e6 0x12b417d834b05fe 0x14d42ac81950b16 0x227437587c30f9a)) (q (w 0x148c468867f121e 0x37c1eb41958922 0x42c4b783f305e6 0x104420a82d3062a) (w 0x1f541cc81bd152a 0x11a43eb8343032a 0x62c3e48013083a 0x10d43b6842d0862))) (q (q (w 0xd2c020830c81bf 0x124c23c8195869e 0x18c433986810366 0x15642c584b50cba) (w 0x227437587c30f9a 0x10c4468867f121e 0xe641d541b3885a 0x6f621a876d083a)) (q (w 0x1f5c06f81b30f9d 0x4c0de87d50782 0x14aa06fc18b0f92 0x229c0e784f30cee) (w 0x156423880df0fa6 0x10c421681bd0faa 0x1f5c3c587c30f9a 0x2274009818b0f92))))))) (q (q (q (q (q (q (w 0x25c446888f5121e 0x264c54a40df8e22 0xd0c12985090a2a 0x2274009841d08d2) (w 0x1f2406f87d9121e 0x10e20d9c5350316 0x162c25d81450612 0x22743e187cd115a)) (q (w 0x11c43888971121e 0x1c020e7c8d111ea 0x81c0b884af0cbe 0x12ec0a284390656) (w 0x13c4293852b097a 0x1f340e7855d11f6 0x19fc20e878b0f86 0x23d4238871112e2))) (q (q (w 0x13c416741cf91a2 0x73c1d489a51636 0x14d40d987d308e2 0x4c1e0841d0fae) (w 0x234447a890f113a 0x37c3ec871112e2 0x265c1eb40df8316 0xbfc029834b05ae)) (q (w 0x1f541cc8411082a 0x1074468867f01be 0x22bc0c587c90026 0x37e2ef86c28027) (w 0x8b20c5c10d1445 0x1dc09c41b3848a 0x1db439480db0212 0x52c0a2814d0e96)))) (q (q (q (w 0x42415541cf8276 0x2cac19986a884a7 0x193415f42cf8902 0xc3605c80b08613) (w 0xcae20b80ad0749 0xb4c21e831304aa 0x4c3e580cd0927 0x1f2c1a187ac896b)) (q (w 0x255a25ac4b50026 0x4c16d453785a6 0x33600987cb019a 0x1f4c27982990b45) (w 0x1f5c3ea8559019a 0x12d43e88ab91292 0x24d2066c7c10fb2 0xb6e20a855101f2))) (q (q (w 0x1d2a25ac29912c5 0x1a4066459b9406 0xf1a066c0130f96 0xdec1e345e985be) (w 0x197e27e85268c23 0x33233bc3d912ad 0x1f5400987cb1602 0x1f2c03487d70fb2)) (q (w 0x11ec29f40cd8026 0xce41698b1a8d03 0x3344858a530d07 0x2c6a066c0130f96) (w 0x83429646898a2a 0x1f2c03480cc8d37 0x279415d40138026 0xfa416a40cd915a))))) (q (q (q (q (w 0x1bc647a84708d3b 0x10ba380c8b10f95 0xd34033813901b6 0x105420b82ff063e) (w 0x52c3b6874b0212 0x1c4447c813b028a 0xb52217c7cb0e02 0x1db43d6c449088a)) (q (w 0xcf449e47d7828a 0x22ba453c4e509de 0x10be3e5842f083a 0x169412f85570b2d) (w 0x1a8c32b89490576 0x6fa351c46f0d5a 0x1a8a0dfc60d0c3e 0xc4c16a461f898a))) (q (q (w 0x1f2246fc57b0d47 0x147c299442f885e 0x105c0bc819f0662 0x12940158ac10322) (w 0x130228fc4c50946 0x2bdc2a246c18d82 0x1f043df82210516 0x1bac47e88fb958a)) (q (w 0x1f3c23c890f1572 0x60415a8256926b 0x12942d187bf0a72 0x14ac2568ac511f6) (w 0x23f44a489710a4e 0x2ae438885e10dd6 0x1f4c29cc4f3121e 0x1f64009851f0fa2)))) (q (q (q (w 0x1c043ec87d1126a 0x10bc24387c90faa 0xae01581908a3f 0x128a47dc5150b55) (w 0x165a015c4a50056 0x1c7428e84cb04f6 0x16ac15381e5066a 0xdec2a185570b5e)) (q (w 0x51420a84170eda 0x52c3938ac10e96 0x4c48786eb039e 0x1f2c28f88b10faa) (w 0x2a1a217c42f0f92 0x1f2c217841d0fae 0x142c272442f8f92 0x1f5e1ed82d48a3f))) (q (q (w 0x13bc28980510385 0x10b4235451389ca 0xcae1958410926b 0x24f628889770b61) (w 0x105249fc2990575 0xa6415e49478216 0x12b42c98afe9327 0x26961898aac932f)) (q (w 0x280e48786eb0a7d 0xf94516c8bf0655 0xf7c3e48aa5087a 0x16c2217c42f0026) (w 0x2a662888a578552 0x294a560c1d50425 0x2b2c2964a5385a6 0x13b617f84ec958b)))))) (q (q (q (q (q (w 0x1c722cdc27b0b35 0x10ba565c2a70552 0x2b2c2da4afb95c6 0x107421284f10eda) (w 0x1f4c36c88af0a4e 0x164c26284c91152 0x2bec3ec842f095a 0xf8c35d4afb8026)) (q (w 0x1ba455c46bb8026 0x2b6c1c184770a8a 0xd0c39386bb0f8e 0x1f2c57d87d5085e) (w 0x17a61c185e88d77 0x17a43e383e30dfd 0x1aec3e788d1158e 0x1aee00987d5085e))) (q (q (w 0xe0c1f58a9d0e95 0x4c35d83df0f8e 0x82217c42f0faa 0x228c2408adb079e) (w 0xbe41678ae08d77 0xbe44a28ae08dff 0x187e14c861e8e4f 0x10942d78acb0ed9)) (q (w 0xcd42084a9d883a 0x111c5704afb867a 0xe6457d87d695ff 0x1b8c0a286f095f7) (w 0x1f4c56589970eda 0x1f2a371c4c50992 0x6f456b46f195c6 0x1f2c00983e30e96)))) (q (q (q (w 0x6f621786f10f92 0x1a3445a89cb0931 0x2cac3e782df078e 0xbe41c5837b0626) (w 0x15321c5c7c90042 0x1f3c24182df0c22 0x22343e984c50c23 0x22a446886d9158e)) (q (w 0x12b42c9838b0fa2 0x1f1c21786f10026 0xb7c37c438b837a 0x10bc1a186bb0f9e) (w 0x1be61c581bd0f8e 0x642383c7071529 0x1d2c2cb827b039e 0x12a4383814b0a8e))) (q (q (w 0x24d420e82cb05ae 0x1e2c3e1846b08e2 0x2b6c3e485350686 0x1f643e383430f9e) (w 0xb7c49a82ca911b 0x1a8433f8ac7111a 0xe2c37c88a911a2 0x1f6437881bd0f8e)) (q (w 0x10bc29a878b0f86 0x1d2a0dec7cb0026 0x1f5c1f1850f15d2 0x10bc0de80130f96) (w 0x11dc45a84988597 0x2bc1e3854f0d1a 0xdec1d883a305be 0x12b437f80210f9e))))) (q (q (q (q (w 0x863e3856f0686 0x1ae433f8ac7111d 0x1f3c16f87cb11a2 0x6f41fa80210d76) (w 0x1f1c1a1842f0026 0x1c9c3e440218596 0x10bc0de80130042 0x132454e88ae8043)) (q (w 0x6f4009856f0f96 0x2c8c3e542cb885e 0x10bc0de80130ade 0x1d2a1c5c0130fae) (w 0x16bc13d82910376 0x97c35c841d153a 0x15bc3e582cb0b2e 0x193421781bd0026))) (q (q (w 0xe2c3e386111152 0x4c2b788d1158e 0xb2e010842f037a 0xe2e3eb8afb15fd) (w 0x24ec12c8aed0791 0x52c15d864d0c66 0x9ec2cd874b0f7e 0x165c12f82470e3a)) (q (w 0x16bc14881e50dc6 0x1f2c35c841d15c2 0x1f241c587c70ade 0x4c21781bd0596) (w 0xb7c370854c8933 0x1f1c24c87cf0906 0x8416587c90716 0x4c21781bd0ade)))) (q (q (q (w 0x8628b85ac8027 0x6f616a851515c1 0x1532165c393128a 0x24c2ed438b9256) (w 0x10bc03480128933 0x10be28582d48027 0x19c22cdc2ed0945 0xec445d4611808e)) (q (w 0xfa418882d48ce3 0x1aee0ed81c28d1b 0x14fc2a282370ad9 0x1b8e2bd82d48dc3) (w 0xb52378c13706b5 0x2c4c16a46f99622 0x1eb420b46ff928a 0xf1c00e82e88e3b))) (q (q (w 0x143c58d47278792 0x26fc1f6478b85aa 0xee4338488d8a12 0x147e188851e8ce3) (w 0x177a447c5590b49 0x126a45dc2070416 0x95a0c2c4b7030a 0x15c42a6492b84be)) (q (w 0x5341b38728932f 0x2a761af87d69397 0x2b2e28489bf05a9 0xd6a1f6c2d307d9) (w 0xccc5204ae385fe 0x2ba653b84709483 0x25c426d8ab30c21 0x2ae43888a9b0d8e)))))))) (q (q (q (q (q (q (q (w 0x4c3e187cd08f2 0x18463e887d309e6 0x10523e6c2f106b5 0x13140154a9b872a) (w 0x251e1cf89469567 0xe9a576c2f10951 0x67c2544afb8762 0x2b40528aa895ff)) (q (w 0x2c0e2ab85429603 0x2af2344c2d30d11 0x2af62d785ab0672 0x19c43e884870a71) (w 0x534394836105aa 0x108c3e48701083a 0x4c3e287cb0d72 0x14e63e987d90faa))) (q (q (w 0xb543e786710c21 0x1ca41b383610a72 0x1c0400987c5029a 0x108c3e48431085a) (w 0x1f543e586b90fb2 0xb541c983aa885b 0x1db4216872906c2 0x1f2400987c5086a)) (q (w 0x10743e587d90846 0x1f2c380814d0d72 0x10b61c183c88757 0x3dc0c0863b1255) (w 0x102401a802d0d32 0x29d417f80f912de 0xb5c062835b0272 0x4e229cc3c70792)))) (q (q (q (w 0x1a660628611820a 0x1d2a394c383078d 0x14e23e7c14b122e 0x1f1c1c183c90d32) (w 0x1f0411080bf0f9e 0x4ec0a587bf0e96 0xb544688ac70e02 0x1f2c212876d06c2)) (q (w 0x1f143e487d50d72 0x1f2c380868b0026 0x1c0457380130f8a 0xaa428e45398f96) (w 0x15d42d585af05f2 0x1db420e836105aa 0x1f143e586b9084a 0x14e457383ab0026))) (q (q (w 0x272c3e587c90e02 0x1f2c38080130f8a 0xeae18d896e85f3 0x4e40e7841701b2) (w 0x52c3a5813b0212 0x107417c80130f8a 0x1a2c3e587010d72 0x4c3e287cb0e02)) (q (w 0x1f2c38081450eda 0xbe62ac892e839f 0xa3229cc8a91329 0x294c488468b8bca) (w 0x4e0e780130f8a 0x2a941ef843d0655 0x10f6485878a839f 0x1f2a34cca310b55))))) (q (q (q (q (w 0x172c3e946b98b9a 0x15dc2d647018026 0xda411380128edb 0x1b3633f86cc844f) (w 0x4c35c82270e01 0x89e2f3828c8027 0x2a9235cc63b04b5 0x8942e7470186ba)) (q (w 0x1e2e2ed86f4844b 0x1c523e0c3bb0b05 0x10123e7c5670aca 0x120445e47d181f6) (w 0x1f664a5858c8fa7 0x24ae01380a902cd 0x26562eb861d0381 0x1fba4e5c1050f21))) (q (q (w 0xd6420d4a538aa2 0x1fc2573c39b07ae 0x1ec43554b0784ee 0xd6c1b083269623) (w 0x2c4e14e85a6864f 0x28e4177840f06b5 0x2c861d888d6962b 0x1c52591ca3905de)) (q (w 0x272a596c4bb097a 0x156452949cb820e 0x178c5124a538aae 0x7e40fe85d69663) (w 0x114c22782d49667 0xa4c13782ba966b 0x7e40fe8170966f 0x3400587909673)))) (q (q (q (w 0xec42a64b3b800e 0x2cfe2408b3d8776 0x16ba571c06715c5 0x2b42084b418482) (w 0xf944ab4b43882e 0x2d1e17f8350968b 0xc8a572c3b115c9 0x12725a4c4e7066a)) (q (w 0x4a2459c5911166 0xb5204fc125013e 0xf8c3ac4b4b967e 0x10525a6c2671296) (w 0x8842a04b4f928a 0x19ce306867296a3 0x14b25a9c4f10a55 0x7c2460c4df1182))) (q (q (w 0x6dc4654b558c5a 0xcc41b948cb944a 0x1dec14e89c696af 0x2d664ce87ad128a) (w 0x27be2db826713dd 0x99c5404b5b852e 0x2d7649982be9503 0x5aa5afc0e30f49)) (q (w 0x6cc2a64b61814e 0x24cc15d41b38aaa 0x24ce2db829704ce 0x15525b1c2f707ad) (w 0x85c110885b0732 0x1534122855496cb 0x72c4d04b678732 0x2d9c116855496d3)))))) (q (q (q (q (q (w 0x16dc5404b678732 0x44408789fe9503 0x28d451e4b6b933a 0x8345988992947b) (w 0x2d761338b5c9663 0x2db607180e10f41 0x128c25581a30321 0x6d40c389a096df)) (q (w 0x7cc11c8265052a 0x18b415f82bd03e2 0x11dc2a286ef0cae 0x5340ff822116de) (w 0x2441ce8733109a 0x19c48d807b00fe 0x2aa41bd83b111ae 0x21143e488430b6e))) (q (q (w 0x267417688110f3e 0x176a5b8c7e311aa 0x96c59c821f030e 0x18ec15f8b3704b2) (w 0x6dc26f86cf0cae 0x99c17f831d1092 0xec1ad84770296 0x2db409b8b6f0eae)) (q (w 0x2dc406280e301ba 0x16dc17687e30ff6 0x1f2442188d5133a 0x2dc6408879f108a) (w 0x7fc42583670e65 0x2c841eb4b738402 0x1934319825b018a 0x1d5c0a58267057e)))) (q (q (q (w 0xd6c1988b73122e 0x213c1f187569643 0x5344c889dd04ce 0x2c84033807b0e66) (w 0x27763f181890b6e 0x212c25782010d69 0xf741f1884f11ce 0xbbe17782d70312)) (q (w 0x88423b85551099 0x225412b849f042e 0x2dcc15f864d0c66 0xbbc3ab814b04ce) (w 0x6243fd85b7079e 0x2c864ee82d70fc6 0x2541108aeb08f9 0x127c0db81b5002a))) (q (q (w 0x7bc0f9825b04ae 0x19344528633112a 0x2bae0c485b7057e 0x210c46a8b211339) (w 0x2c865b88a0f0f92 0x7ba5b8c14b0ead 0x18fc1464b75836e 0x4fc499463f83de)) (q (w 0xa5c0a182bc96ef 0x2d365a687e496f3 0x216c3ac839d0619 0x260410b8221028e) (w 0x2de43bd8b4d04ae 0x189c45285e10c9a 0x1ff43f285b703e6 0x4d403388d501c2))))) (q (q (q (q (w 0x267403d873503fe 0xc36590845d0f96 0x151442c89730dd9 0x216c16a822106be) (w 0x11dc1bd839d095a 0x2dbc55484a90762 0x6040c4885505da 0x1ec39a81ff061a)) (q (w 0x1f943e5899d0b6e 0x14590845d0ffa 0x2162186c8d501c2 0xf8c24e88e71132) (w 0x19343ac889507ba 0x16dc57582b9027e 0x62400287a31026 0x1bb616b82970f96))) (q (q (w 0x21644b9c3670e69 0x1bb44c0c20103fe 0x283c3bd83d7169a 0x4e45808105015a) (w 0x23544ce80e1061a 0x11743fe87e50f96 0xec451c430d9642 0x50c5a68aea8ddb)) (q (w 0x29d408382d70ef6 0xd7c16a86ed0f4a 0x1e8c40983670e6a 0x1f2c4c087fd0fca) (w 0x1174186891b0272 0x1bb646a899d1642 0xf8c575813f0eb1 0x1dec35a8899169a)))) (q (q (q (w 0x204c53a810705ae 0x4e44c087fd0f46 0x23544ce830d1236 0x1f943e581890922) (w 0x2c8422e86ed10b2 0x1ad417688548d6b 0x267459187a514ea 0x246c590845d11aa)) (q (w 0x51c45046b5861a 0x23541e986b48ddb 0x21640a389729473 0x1b6c32b852d057e) (w 0x12b426f86cf0d8e 0x21545b784a908ee 0x260451f81810312 0xbfc18e8857036e))) (q (q (w 0x1d641338a3906b6 0x31407180dd0f4a 0x1ff4186891b0d6a 0x2c8422e87cb0fca) (w 0xc362db899d11aa 0xd6c42c82ff1181 0x1ad62db807b06ce 0x25ec0f88ae309bd)) (q (w 0x51c15f864d114a 0x11dc25686b50e6a 0x26042db84ab0952 0x29452146db8f96) (w 0xbc4176835301ca 0xc640988a42814b 0xc3405286db10ae 0x1fc3e640a581ce))))))) (q (q (q (q (q (w 0x290c088810f0f4a 0x4444da41318632 0xbc41ab81390f9b 0x4c442b80a50db6) (w 0x1f3452140a5861a 0xd5e18682f106a6 0x4e406d80d90f49 0xc34521831b06aa)) (q (w 0xa5c4758b788db7 0x3e408487fd0ef6 0x99c05248c18b6e 0x1cd446086db0eb2) (w 0x12a423b84ad0d6a 0x4c442b83570956 0x604186818910aa 0x1ff2052c7cb1302))) (q (q (w 0x2940988857036e 0x1f940c48855061a 0xe5416a40a58f96 0xd5e23b84de8263) (w 0x215235ac22113dd 0x120413282d715d6 0xc64277817106b6 0x88442b85db10b6)) (q (w 0x6b40da821f0432 0x7bc14581ab036e 0xaf432688a50c7a 0x1e8c42988130b6e) (w 0x19c442b48c18f96 0xb5431f87cb036e 0x23040a1873506c2 0x4403f82971302)))) (q (q (q (w 0x4243e687fd0ef6 0x1f943e5830d01f2 0x1b6c3ac463f814a 0x1b6e31f87e504ce) (w 0x7cc12d806715e5 0x302475c8a50c66 0x93409c87a501b6 0xc6c1aa80a3076e)) (q (w 0x105420b81230b5e 0xa5c42f877b0896 0x193415c86ab0522 0x16dc4c086db11d6) (w 0x2943f287cb061a 0x28f2052c7fd0c7e 0x1d43d283558736 0x27aa31fc92500ee))) (q (q (w 0x13bc4e0837b08ee 0x1b6e4928a230836 0x2040128aa707ad 0x215c36d804f0626) (w 0x261c0f881ab036e 0x51c15f864d114a 0x270c49285b704ce 0x7fc09b80670ffa)) (q (w 0x246e3e5863f0e6a 0x62423b84ab10a9 0x1f2c4c388eb0a8a 0x25ce4f889c691d7) (w 0x1aac2c7829116b2 0x23ac32686fb0572 0xf8c4e089c50442 0xf5c1bd8399169a))))) (q (q (q (w 0x24942db8023004a 0x7fc09b87fd1386 0x1d643e5863f0e6a 0x23ae18680a51236) (w 0x16dc5bc87ad0ef5 0x246e3e581ff0ffa 0x7c436d81b714e1 0x246c32688a5130e)) (q (w 0x204027804d082e 0x18fc39a81ff11d6 0x270c3e5830d00ce 0x271a31fc7fd014a) (w 0xa2453282990a12 0xc7c27286db0356 0x2dbc509847910ae 0x23f4374854508ee))) (q (w 0x270411082590c6a 0x1ff41bd839907aa 0x38c07089ff018a 0x249406e875904ce) (w 0x2d6414446db9386 0x88412c863511fa 0x29c40db89c31382 0x31ac7fd0f96)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,770094),(16,1139544862318100653),(21,127558852821160),(52,16309297198),(79,8117414157133615882380),(82,1008920126722670687),(102,792358097817877920942007975968),(111,13318999609771288756258),(152,120410684883091),(179,91819019944070),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,1058466873409224843),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194621209362531),(194,13208413748962376736809),(197,8966104026352293486731),(198,1058466873409249419),(199,10847144907794660253702),(200,11275657350),(202,827043686533885362014251483206),(206,128452205509049651562856456),(217,133605831098514),(220,2170465435547780508135207559380998),(221,11806492721256757395481),(222,9335174031211086184660),(223,2150183021712667094620374800023562),(224,10994736881380184383498),(225,11544125578),(226,15704883371),(231,9187568543526937067722),(274,963152109616575732607795412998),(275,1950091627960025114),(276,2312442300355490579888528234397714),(278,12081062034),(279,16241819827),(287,12416606354),(297,986392234323968155),(298,1058469622188753101),(319,16644513965),(357,9335174031211086176467),(359,73450951463264434129682638),(360,14794739153262386675778),(365,777500098112323837167787278395),(366,1062978719844090062),(371,12027664488512367419398),(372,12027736546106405347334),(373,12027736550504451858438),(375,313096003391379157454919249599437684006959),(380,4612231017208245321760),(382,222108463186019),(388,1855553418979311648),(389,12175256455500821782538),(390,123159933354079),(403,70730204160225928333607050),(405,8929215044004330766538),(426,120410952908947),(427,1630427866859126826),(444,1058466873409683661),(452,12470404365078758055954),(453,9003105606939157643476),(469,8080606261017878511662),(481,299616552599009877521965965362),(502,136354475983053),(534,12618090912057635037206),(535,132507057873108),(537,1085496717980950733),(540,2515266406971510306941989988876316),(542,9335169527061300388052),(573,194620672491619),(574,194621209395299),(575,130307832815788),(577,15705358563),(578,16242229475),(579,16242262243),(585,8929282601297611768013),(588,122406174359336165880971270),(602,4722929484504072847392),(607,13282160193960348811304),(608,13282196222757367775272),(609,13282196226605859799080),(615,9150670557827942449320),(630,1062978719843696715),(641,14610325769466728251436),(642,2515288693821595292415957181939756),(643,13429788193594314162220),(649,1058470171004977307),(652,1085495067773632685),(655,1085496717980852429),(667,16175079629),(668,4722911480553876996152),(692,13724918087124272185396),(693,13724936101522781667380),(694,13724936103172250435636),(700,4722789871818260496410),(717,1044962122311327951),(720,4722929496601989464156),(732,28992077918),(743,14351864145614343323654),(744,3121521),(745,14499438098204019736582),(746,14647012050793696149510),(747,14315123789751604543522),(748,963869287847886934),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,3449143),(753,3023169),(754,2842939),(755,3547451),(756,103367400792110192407535695),(757,3186959),(759,3318031),(760,3186967),(763,3318039),(764,3449113),(765,3514649),(766,3186971),(769,3318043),(773,14499591230488700059682),(774,14647165183078376472610),(775,14794739135668052885538),(776,720662262109593742),(777,3187043),(778,990912328437547147),(779,3186983),(780,846853145309238580850876645446),(781,3187015),(782,3186987),(783,41377110001486974984899440450235490336),(785,2629935),(788,20335034462),(789,2744623),(790,3547439),(791,1396182408629731366),(792,14315123807345938333762),(793,3383607),(794,4908922547730090087658007178969110),(795,1400645875545751590),(797,3547447),(798,3383611),(799,8264862005634251096159),(802,3514715),(803,4722789854223926706202),(805,1035908187906162790),(811,3547457),(812,4462635249165255837419295248351370),(813,38689574254288856049926223),(814,14647165200672710262850),(815,13577380167729594302541),(816,3318099),(817,14942313105852063088706),(818,15052993570294320398402),(819,1089951383434608754),(821,1080944184179867760),(823,702641815480746012),(824,129207314849999),(825,12212194965348715659298),(827,16175079639),(829,2810191),(830,8670983144970466771151),(831,3514703),(832,111838699131638170830815314),(833,1139547061408727245),(834,1116972981198831736),(836,9335169527061703000269),(837,1562782060006162458),(838,1121525513724715161),(839,1950129011422593056),(841,38689205310399632243949594),(842,3416411),(843,134156726853683),(844,16980541676),(845,1657395039200673809),(846,16711778457),(847,1053922586415644778),(849,129207314841803),(850,12655042948649678766112),(852,8707921672962785788108),(853,1441220604195176496),(855,13577817060874451296359),(858,284754923237728342131576348694),(859,9298276039463033012434),(860,1950089428668301334),(861,15906201738),(864,2434149150677748508063339809095720),(866,1666456664482406450),(867,3416427),(869,3481963),(870,2974031),(875,68725987041312),(877,554663334073928089403321483359),(879,24764219486),(880,921139219441970303187357958226),(881,139104933028044),(883,1670905838619754552),(884,3416435),(885,3449203),(886,11806425166162566520849),(888,113813011087511),(892,9335174029561348980940),(895,1139547610761879756),(896,16711950543),(898,576527279736995896),(899,1053963273782313166),(900,103674724075318043650490400),(902,25569525854),(903,71636972226331059244212372),(904,28455207006),(905,626471413208890032881827225804),(906,20771479616325677961960456857401491490),(907,15200693646216236204092),(908,1139544861982810325),(909,1139544312227045589),(910,120410080518298),(911,1950089428668399638),(915,846849518089057877544720253000),(916,12618090912057635037254),(932,684627416971264024),(949,1139531666299707580),(950,1139544312226742453),(965,13761568335255637671942),(966,139104597410017),(968,80273610948662),(970,80273610948666),(972,927821796849270862),(974,123159664386106),(976,981864992377716826),(978,1008886590141939808),(980,100949254004975754705297487),(982,14832853149),(984,21542994014),(986,4722929494952654913584),(988,133605831188693),(990,1134987379708313724),(992,138554908754100),(998,1008926723457204320),(999,20771641895413477735266988153133924386),(1000,104575551798932480008347677),(1001,9150679567226556440774),(1003,16711868620),(1004,931005871208139946035394707552),(1093,13429788191944845393964),(1094,9335169526511544565974),(1095,114852675792889122835365948),(1096,196819561537571),(1097,810746350761476242),(1098,3383655),(1099,138548934582331),(1100,9150621011627119288416),(1101,38690238436154699315347488),(1102,3449209),(1103,3088705),(1104,11806425166162566578193),(1105,1094503917638443206),(1106,3383599),(1107,9298240006267967611082),(1108,27717009502),(1109,3088695),(1110,576527280542302264),(1111,70375254507612),(1112,70375254507552),(1113,38690090808164962095530022),(1114,3481959),(1115,1914086473058533414),(1116,16617195862012337906097615151594356742),(1117,15089945614031377539106),(1118,1117024664487215302),(1119,1736907),(1120,167636706394187985001630634128882692057208055769808902),(1121,14228775057),(1122,129758144512043),(1123,11142297321521979711530),(1124,2515288693821595256373964144181282),(1125,316950433158366385793187307534),(1126,11806492730052581908512),(1127,8855419025868775497821),(1128,28723642462),(1129,1080949679992578107),(1130,123159933796447),(1131,116562125701262),(1132,11142315338119512449038),(1133,11806492700365767835677),(1134,37783101092860987563130918),(1135,9335174032310195151051),(1136,132506722082992),(1137,1941716),(1138,16174973135),(1139,1085493968262193286),(1140,139104596893867),(1142,1728715),(1143,14765744282),(1144,1139547611231568050),(1145,963850593868234838),(1146,3514721),(1147,2892097),(1148,3481935),(1149,1139544862318362829),(1150,3416379),(1151,15033442362),(1152,138553498542176),(1153,123159933100122),(1154,1135026967227105375),(1155,86322065752122),(1156,2028448957264014187371642338213922),(1157,16980386013),(1158,15101305051),(1159,28186771550),(1160,15101231311),(1161,15101190297),(1162,1139531116141191322),(1163,14430077081),(1164,119861130412127),(1166,3481903),(1167,1445681871819423758),(1168,11437445227251558137903),(1169,8265105195616082903135),(1170,123159665295455),(1171,123159664386094),(1172,119861129502774),(1173,116009685147786),(1174,1135030266030424159),(1175,544999330613231648),(1176,2629943),(1177,235226441149374570499183681558),(1178,12987084357369814827093),(1179,1139534415481438418),(1180,3449175),(1181,3383639),(1182,1139539913106604205),(1183,11806492736649853075488),(1184,4722789847626051534862),(1185,136353803845689),(1186,16980353243),(1187,1094495670428213395),(1188,3416445),(1189,136354475016249),(1190,123705326420022),(1191,1418664672638681126),(1192,1139547611231699122),(1193,1094504467595583658),(1194,3383631),(1195,16175079636),(1196,136353804197974),(1197,1135030809477906510),(1198,9187528005075795230806),(1199,136355549806721),(1200,16644833409),(1201,576512433376854048),(1202,563001633689305117),(1203,126454307012669),(1204,133051376877629),(1205,76171182131347190535807180),(1206,13208413754460270542886),(1207,80273610948654),(1208,3481969),(1209,67707963393656551640047711),(1210,9298167939323382202461),(1211,129206173802669),(1212,138554573168812),(1213,3383659),(1214,11585037196439035699226),(1215,11806492698715896414225),(1216,1008920122427318319),(1217,120410080493651),(1218,3039547),(1219,3383667),(1220,3039553),(1221,138554371817644),(1222,9298244509318241452204),(1223,1035947767102824487),(1224,255044362147287244147764895758),(1225,11806492736649853009952),(1226,2150183023526277184971203076702218),(1227,1121529913046376658),(1228,28714165183877209697525786),(1229,29319956259256182507708430),(1230,123159933730911),(1231,381132867843024945416319464148066944294922),(1232,2028404384168011861222355525255174),(1233,13873000952519625441336),(1234,1139539913509396685),(1235,78620316352528),(1236,11142315338119445266446),(1237,1117021357562339383),(1238,38687840053155602192662542),(1239,309513723986488409139785637902),(1240,14020628948305098670140),(1241,13651153631026661179442),(1243,8486466158039661658246),(1244,136349642858551),(1245,37782437010074333683646490),(1246,136347495784491),(1247,16980476117),(1248,1089994268951330911),(1249,123159127515190),(1250,1117015866715603039),(1252,963853888912826423),(1253,86322065752118),(1254,13872496542762679066649),(1255,13208332681418425950255),(1256,31133455732197912253710374),(1257,1058466322848465038),(1258,309521584070567438007627341874),(1259,136355885498548),(1260,1058469072097337439),(1261,11806492734450561318944),(1262,4422097670382173405573050486439983),(1263,13872528070709923864632),(1264,1139543212648317098),(1265,139104060407925),(1266,139102985822269),(1267,1139544862318485724),(1268,284754923200821343185275166746),(1269,13651108582383788974135),(1270,139102919475402),(1271,28714202072861757489225750),(1272,139102986403957),(1273,2974011),(1274,139104060407989),(1275,11585073225236054728730),(1276,13355929156954310008879),(1277,32644945066126123295129626),(1278,1400678314561585194),(1279,8265069166818728394847),(1280,1103514963975757970),(1281,4722888963654916227154),(1282,139102986403949),(1283,139102985756733),(1284,963858841211682832),(1285,1950091627960090666),(1286,123159932821562),(1287,1035951074228093023),(1288,1139545411738575036),(1289,1035951073422786655),(1290,113809252540462),(1291,16107307057),(1292,131951059410991),(1293,13872496541113814605880),(1294,114852675792884724251983932),(1295,113813011087495),(1296,15101255884),(1298,13577380167729594327088),(1299,3449191),(1300,1040449725315760270),(1301,1013430326440575130),(1302,1089992070801309908),(1303,1810636),(1304,221),(1305,4722911482203815600222),(1306,120410617782426),(1307,2007244),(1309,120410819149978),(1310,14698561690),(1312,14832787659),(1313,14698496154),(1314,3023159),(1315,1914089222441615402),(1316,8043744266731232739423),(1317,16616688732438838669006218255830958086),(1318,1117012568180719711),(1319,119860592631862),(1320,981897978665754648),(1321,7748434220419281494070),(1322,136353804820632),(1323,1139540462862180509),(1324,1053959974374162527),(1325,963883579619401744),(1326,117661569376302),(1327,1080981572138434655),(1328,1139547061408858332),(1329,119861129502778),(1331,1035947775424774239),(1332,119861129502766),(1333,981902376712265752),(1334,576512433108418592),(1335,1080983771698561119),(1336,1053965471932301407),(1337,123159127515182),(1339,3023201),(1340,1139539913039519898),(1341,133605831123122),(1342,1094498968963555482),(1343,1139544861244612796),(1344,28714017582901922745229334),(1345,12322888965331752706122),(1346,4722929499351238295608),(1347,576514084926357536),(1348,11806492698166207709209),(1349,120960977551517),(1350,563003285842837578),(1351,2028466290842674116885172300431366),(1352,1099011915513651410),(1353,1139544860908822701),(1354,8634067138824709456076),(1355,1441220603993653277),(1356,1139539913106366621),(1357,990912328840200339),(1358,136905372655823),(1359,138542559223862),(1360,2028466291749516060052333485178886),(1361,15101165721),(1362,16711950540),(1363,7933050324479871901834),(1364,1040449725517127830),(1365,12765709902292852490266),(1366,1139539913509281994),(1367,1139539913509298381),(1368,1585329197751713824),(1369,1121528813870399656),(1370,1657395039200706577),(1371,12685041810),(1372,27918336094),(1373,4722929486155688968221),(1374,1139544862251368668),(1375,4722789853673566847002),(1376,97318256050320),(1377,9335151511563212128460),(1378,38690238422650497435828256),(1379,3514711),(1380,123617277192007761833295906),(1381,139104396075212),(1382,119861130453138),(1383,1914100217960824880),(1384,4722789852024635015190),(1385,38690090763120168722120729),(1386,8560329705974331457735),(1387,576514084926357529),(1388,1117024664486985827),(1389,1044962122311319758),(1390,62480003920864785225875750683276673079),(1391,134156727500883),(1392,1139547611231781084),(1394,119861130453143),(1395,66196621656182437750923407),(1396,1661898637754220576),(1397,140212121173808690997425793219730342166560),(1398,1044962121035858055),(1399,127006881423399),(1400,127000640020519),(1402,1139547611231649997),(1403,120960976576539),(1404,1094498419207758029),(1405,133055538421906),(1406,12617996332616565317657),(1407,1044962120431968425),(1409,1666466560019677234),(1410,2028466291749552967052931537059858),(1411,136343267491865),(1412,2271889873848535090615370251567138),(1413,262474119589653374185372729350),(1414,284758853980834212433132970063),(1415,113813011087375),(1416,4722929484504072912944),(1417,114852675792881974466011165),(1418,66196621656182987506696327),(1419,4722875446806169649184),(1420,4722875446805901213728),(1421,9335169527061367455956),(1422,544757697290793403921059741836),(1423,76171477315286115515269330),(1425,968387729405624455),(1426,16980353181),(1427,1666456664415027250),(1428,13466573562360965169186),(1429,1094504467595583690),(1430,20771641885508748347590385332159676450),(1431,1139544311555875029),(1432,38690238422652146703138833),(1433,14315123789751940145186),(1434,15101304989),(1435,11806492700365566509081),(1436,14905419600110645796898),(1437,98967590600758),(1438,16309305557),(1439,133606435250389),(1440,1139544860908757171),(1441,120960977551507),(1442,16712081633),(1443,12323339323644685369358),(1444,71032730812578762820239498),(1445,133606435250380),(1446,123159731503161),(1447,139102919475354),(1448,13651113095330338922551),(1449,1657454963591094320),(1450,1950085030084952078),(1451,123159128400016),(1453,235226441149428613694712127510),(1454,38687655585709916623675414),(1455,8265109701964690702432),(1456,98416425255046),(1457,8486470663288824971398),(1458,559616605683532534473373966387),(1459,1094498968963571858),(1460,16616688737389691836617105506075492358),(1461,1008919576631623775),(1462,981902926401323098),(1463,127008761233542),(1464,981868288160776225),(1465,981898524260442159),(1466,11142315338119512449062),(1467,28714165179367012799029270),(1468,11806492700365230940177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398165,get4 s2398165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ce40b882950571 0x61c10f82190bb6 0x18ec12d82590306 0x11dc26f86cf0cae) (w 0x29c40db863516ce 0x106c20a82ff063e 0x27fc133803b0db6 0x38c06e80e10eb2)) (q (w 0x16dc31f8139018a 0x1e8c4298813061a 0x2944e189250f96 0x6d42ed46358ffa) (w 0x179c15c828d1672 0x1af410f82190cae 0x6242db849f13a2 0x2d944a7828a8c7f))) (q (q (w 0x284c0c4863f08ee 0xf5c16b82f3169a 0x1f2c3d188531026 0x1af600889c3124a) (w 0x62442a82f30955 0x2d3412b46db8302 0x1bac2a284770db6 0x88414586410bc2)) (q (w 0x1af41bd83991382 0x2dac099877b052e 0x1ff431a80f90212 0x24943e5830d1386) (w 0x1aec27240a5814a 0xcf416a463589de 0x1aee20b864189d6 0x29c435d8313154d)))) (q (q (q (w 0x1aee1c681ab036e 0x1dd42a1844b13e1 0x20bc14882970dd2 0x7c44d789ad0c4a) (w 0xe644e082210d76 0xf5c0a681ff06f6 0xc03b80250e5e 0x2074033830d0b6e)) (q (w 0x1fdc4e187c508be 0x1aee0528461026a 0x20bc14b844b0ee9 0x7fc2db89af135a) (w 0x6dc3208a708d7b 0x1cbc20b814d0d7a 0x1e6403a804f009a 0x19c186838d0736))) (q (q (w 0x1fdc3e2845f103a 0x1aec0528461026a 0x27141f187528c83 0xc343208a3c8d77) (w 0x7fc5404641826a 0x190609b86408d7b 0x23ae3aa80e10e91 0x192c48dc2ed0955)) (q (w 0x5b400781671322 0x1f40338a151246 0x1a124a7c07f00f6 0x253c13489b587c6) (w 0x1ec00780a5029a 0x1e4403e807f1246 0x1d24320807f00fa 0x248e320807f00fa))))) (q (q (q (q (w 0x1dda4e2c30f1485 0x26b442082970896 0xc6441c81b7135e 0x7fc2db841b082a) (w 0x26bc4e28130935f 0x249c398879d029a 0xc34491810f15ce 0x1ec03380a508be)) (q (w 0x2c2a491c1370c82 0x7c42a281b7036a 0x20f445289870442 0xdec1cf81870c9a) (w 0x26bc4cd8991057e 0x1e740a481ff1392 0x1e6c40787310fc2 0x2440878ae7124e))) (q (q (w 0x29422f830d0b6e 0x4dc320807b00ce 0x253a09bc92301ce 0x1fc03e879104ce) (w 0x248c09b800f0292 0x190403e807b00fe 0x26d43a44137814a 0x27a20a4c26704d2)) (q (w 0x2d9c3338149028a 0x1e443ca866f02da 0xbcc31f8a128293 0x2d9c1eb847705ae) (w 0x444f489c10732 0x1aea31fc2971386 0x18fc320c26704d2 0x270c3fb8775028a)))) (q (q (q (w 0x208c40687970f8a 0x2942308149162a 0x4e4088810901f2 0x165a0a4c137061a) (w 0x5ec126835f099a 0x3dc1f4869d0186 0x1a72061c2f1003e 0x2724061835b0662)) (q (w 0x2494084825f1286 0xc3409c811111e6 0x30e052845f0fc2 0x20dc0c182d7093d) (w 0x12040b8835b08ee 0x20e42ed831909de 0x6ac0db81ad036a 0x193431e8895051a))) (q (q (w 0xaec41e8219043e 0xa5c06189e91332 0x1e743bb8011028a 0x20d447987c70fc2) (w 0x524492879b101e 0x4e407c81090222 0x29422f830d0b6e 0x25ec1ab40c3826e)) (q (w 0xaec41b864d0956 0x6dc49982970312 0x5043e385b70f3a 0xd6c18c883905fe) (w 0x29422f8925061a 0x117c4e44141826e 0xa4435a4149814a 0xedc1c98123107a)))))) (q (q (q (q (q (w 0x52c3d682d5082a 0x1ddc08489c50f3a 0xa43aa81490282 0x31418680db004e) (w 0x506052845f124a 0xc6c0a4c1111485 0x23cc0a087e086af 0x117c186892506ae)) (q (w 0x27f20a0c0c3014a 0x6dc333825b08f2 0x5b43ca8b6704ce 0x192c34f87910312) (w 0xd6c25582ff0632 0x59e1ab816702da 0x52c49987ad0cdd 0x6240998795082a))) (q (q (w 0x59c17683d50c96 0x117c06e88eb018a 0x59e07183570f22 0x25ba266c5e104b9) (w 0x59e071835702ce 0x59c0718b6b1479 0x50418680a5026e 0x112c092463f8186)) (q (w 0xa64397805d105e 0x27bc35e87750522 0xefc16a46b596b6 0x27041cc863e8d77) (w 0x1fdc0a586b50442 0x1e645b589c30ea6 0x37407181670f8a 0xc3406180c50282)))) (q (q (q (w 0x30e09b80a508c2 0x21020a0c6bb0aa1 0x27bc3bb82990896 0x50441e822116b6) (w 0x1d5420a8a350296 0x29c054879d0fc2 0x4e406280e101b2 0xc3409b80c3021e)) (q (w 0x2dba052c0a508be 0x8043e540c385da 0x16b419e845a826f 0x26142a141418b5e) (w 0xc36110854282cf 0x13aa31fc12b0149 0x4b405246b589e2 0x1f1616b8aea8d77))) (q (q (w 0xe34521830f05a9 0x8045ae48f3947a 0xe6c18d87909247 0x4b451e8b231486) (w 0x2943f2845d0fc6 0x1ba42a149338c7e 0x25be31681ee929f 0x261639a845d0e65)) (q (w 0x26463ac845d0ead 0x26663e5845d0f91 0x27724cdc22104ad 0x210c40887fb0f8a) (w 0x193445281ef02c2 0x29409d85b7057e 0xc40ce47c58312 0x17b42eb80730966))))) (q (q (q (q (w 0x174c2e781ad0432 0x117440988530ffa 0x95c0b0803f0f8a 0x229431981ef03e6) (w 0x31c065864d0ca6 0x16dc1338923057e 0x6241a180a50276 0x35c12d419d8402)) (q (w 0x176c0b885f304ca 0x1ac10f82190ba6 0x7cc14581ad036a 0x2294319863d03de) (w 0xa5c5bc80fb0c9a 0x214c3d187fd0ef6 0x17ce2db845d1026 0x17cc42182ef13b9))) (q (q (w 0x26440a88157130a 0x62410088f3033a 0x24cc24883c1014a 0xe6c1d5419d8c7e) (w 0x2c8c3e48a3d1486 0x1aec0ce87cb08ba 0x18fc479419d8c7e 0xeae1008a8885df)) (q (w 0x17ce3f2845d0fc5 0x1aec3e2c8ed1551 0x6741778a0f1452 0xbbe3e28a28833b) (w 0x1aee1d883cf11ad 0x1f1642c845d1095 0x1f123e4c62303dd 0xbbc591819d11ce)))) (q (q (q (w 0x21320cec6bb07ae 0x11dc2a9885b08ba 0x95c24f82170442 0x26640c48633112a) (w 0xa642d7892c8f8b 0x1f1432682bb0522 0xf741ed83bb1372 0xf5c16b819d0772)) (q (w 0x29409d85b70d76 0xbbc5078a0d0be6 0xb2424489a0833b 0x294096819c8be7) (w 0x4b435d8a3c825b 0x18cc12b412d8c7e 0x290c4ce419d8c9a 0x18fe09680a50256))) (q (q (w 0x150c4c9829112e5 0x23f4374864d0512 0x6dc0f78625114a 0x27fc2438a710db6) (w 0x16dc16a83150626 0xe341bd8a730276 0x27043fe82210816 0x2940958a3d0732)) (q (w 0xa22312c9c3133a 0x18f412b86bb83d2 0xa5c15d864d0c66 0x1d643bd86db84ce) (w 0x7fc39a815702a6 0x16dc3fe82210c4a 0x27044e18a730276 0x2940958a3d0732))))))) (q (q (q (q (q (q (w 0x1b6c3ba4625933a 0x1cbc0ab81530ea6 0x1e6236dc13b03fe 0x12ac17982d5062a) (w 0x26740c081891426 0x190412b431594e6 0x261c2a28477062a 0x5443ba43158c66)) (q (w 0xaf413382970ea6 0x1b6c18a864d057e 0x189423087f70442 0x29cc09d85b70c7e) (w 0x27041c6837b1386 0x2940958a3d0732 0xd5218ac12d133a 0x267418a8625821e))) (q (q (w 0x9417b412d825a 0x9425542f787ae 0xd6431a43158046 0x18fe0ff899286b3) (w 0x4b6052812f0259 0x1ad4295412f924e 0x112c20b464193b2 0x190441c46b58212)) (q (w 0xc00480e48c83 0x6ac0db864081cb 0x194c31e8971051a 0x1ddc14b82bd0c9a) (w 0x4ec2db80f90212 0x117c100879d11aa 0x190609680a5025e 0x4b446a89d91485)))) (q (q (q (w 0x12b425388368db7 0x14b40c08477092a 0x25ec4b881ef09be 0x12563268653114a) (w 0x1ddc0a889c90fc1 0x125415e82bf052e 0x6dc09d85b706a6 0x1e7432086db1072)) (q (w 0x294097845f0402 0x1256096892505fe 0x26410c84f70be5 0x125452144a7807a) (w 0x1256096864111aa 0x4ec2db83ab0fc9 0x190624a812f014a 0x19344bd8a0509b9))) (q (q (w 0xc6442b81b70c82 0x112c35a875905fe 0xa643bd885f02a2 0x235449280a5052e) (w 0xa440968495025e 0x1f1611089d48c83 0x3e43e680111181 0x6dc03388570db6)) (q (w 0x235449281ef03e6 0x1934452812f025a 0x4ec24a8137057a 0x1f2e2db8641014a) (w 0xa3426f84a709b9 0x18f44bd81f10512 0x61c0c181b7114a 0x1f2c17f88570c9a))))) (q (q (q (q (w 0x4ac52186db057a 0x29409d85b70fca 0x1e8c097812d11aa 0x4de3208495026e) (w 0x1e7224ac3b30749 0x216209bc12d026e 0x4dc096883b08be 0x19060c48854894f)) (q (w 0x7dc4a1895d0a65 0xaf415d847909e2 0x1b2c32684df09ba 0x4ec14486430c7a) (w 0x28c32c47cb8442 0x10542d88a010a2e 0x1ddc0a9844b0b5e 0xa4414c82971082))) (q (q (w 0x19623e5c83d0f96 0xed42bb85170182 0x16bc20a85b1128e 0x1ddc0a881530896) (w 0x272232cc291052e 0xaf415d81ff1412 0x4bc052813b0b6e 0xb52460c12d0fc2)) (q (w 0x25ec26f847714fa 0x6dc3e588c10c9a 0xc6c36d8839025e 0x1f8452182ff061e) (w 0x129c492812b0f3a 0x29409688d5026e 0x196442048c18b6e 0x6dc3e588c10532)))) (q (q (q (w 0xbfc187831b1072 0x16dc3f08a430db6 0x24942538137025e 0x2354052812b0f3a) (w 0xe4c5a74137825a 0xe4c51d44a785aa 0x2494521830f05aa 0x4b446a80a50256)) (q (w 0x19344c082bc8cb3 0x4ec2db82890c7a 0x1b6c42b81b7124a 0x88409780a50256) (w 0x4b43ce865910b6 0x4ae09b845f0fca 0x110e221876b169d 0x1d6439a80cf0d79))) (q (q (w 0xa5c3bd815102a6 0x196442d82210256 0x1e7409b845f0fca 0x4bc09680a50276) (w 0x4ae26284a4814b 0xa22096c3bb0b2d 0x2d72097c2190536 0x4de0a385b7019e)) (q (w 0x1d5a14dc9130149 0x246405281371226 0xd94399465988c6 0x246405286590d7b) (w 0x118c48c8b7308c6 0x29ac0a383aa8cb3 0x1b6e48c85b70536 0x154451285751209)))))) (q (q (q (q (q (w 0x213424083971092 0x1dae2db82170442 0x33c3cec3e70ead 0x1e723e5c463014a) (w 0x1dac3e5825904ce 0x12a425282f11492 0x18cc4b8852d095a 0x298c36d864d0ca6)) (q (w 0x244453787330406 0x2942db836306ca 0x624533818108c6 0x246232cc9190cb2) (w 0x1f8a36dc0a50e02 0x29232cc4630cb2 0xa6c48c476b8e02 0x1f2e1108b5a8f3b))) (q (q (w 0x1f8a23ac4750149 0x14042eb48c1819e 0x2d4059852b0b9e 0x267c07680eb005e) (w 0xc744db402f8b6e 0x11e442440b38006 0x17ec32a88a08a03 0x20443cf8845005e)) (q (w 0x118c32c88c10076 0x2282017c203027a 0x4f401786e50cae 0x1b6c13b884e805f) (w 0x292017c463005e 0x39409c45fb86c6 0x24a40c181368db7 0x24642fd8a6f0406)))) (q (q (q (w 0x24642fd8a6f005e 0x246423180a50d7a 0xbc3ce8756805f 0x1e7436d402f88c6) (w 0x11d40178779020e 0x118c48c865900fa 0xafc44f8a1a805f 0x29a22fdc5b704ee)) (q (w 0x16c4d0402f805e 0x11e42a0405980b2 0x143c55b85ac80b7 0x1af659e82d48cb3) (w 0x153c2a680af0cb2 0xcd427746598ade 0xc5c0e146db89ce 0x5f419c84e5062f))) (q (q (w 0x2bc35e86db045a 0x1f9235ec54f0a9a 0xc4c51546418c82 0x1e7e49080128f3b) (w 0xd42460c5cb1105 0x2356414886f05be 0x16e2293c5c90a4d 0x23ce14c88e79416)) (q (w 0x241600580070ccd 0x3400580070f29 0x10341d983a69243 0x1036309847c874f) (w 0x1292491c4810955 0xecc1d149258902 0x15fc5088580924f 0x108c21287888aff))))) (q (q (q (q (w 0x24b628485329253 0x24ce2ef86b302fd 0x4a24b9c3050699 0x2d8a229c4530676) (w 0x28d41924985873a 0xcd451049918836 0x26764c385429333 0x24a43bc843510a1)) (q (w 0x26be2b785ac9253 0x1472352c6a50859 0x155c56f49b5867a 0x24a64948974936f) (w 0x25d62d689b50b5d 0xb520cec19d0571 0x251422d49b586d6 0xefc59283371216))) (q (q (w 0x270e15485ac9383 0x14a24e2c2d306e5 0x272610089c7895e 0x16c230dc61b0bad) (w 0x14ca4e0c5ad1382 0x173456b49d1898a 0x276628485ac93ab 0x101a4eec57d0b55)) (q (w 0xa9c2d749ef860a 0x7c401e828c93fb 0x27fe0db88a50c7a 0xaa500c1b709b5) (w 0xe8a504c17909a2 0x7ca505c2f5000a 0x1bdc2b54a0d8c56 0xcc0188908941f)))) (q (q (q (w 0xce2e689008063 0x52c2e6826714d9 0x11e445b87109203 0x24261698374916f) (w 0xb4c226851d0b69 0x165c1dd842e9423 0x132c4c6442f931a 0xb0c16c86c09427)) (q (w 0x143c2d846c18916 0x286e22088ee942b 0x27042d78339146d 0x36c3c84a239462) (w 0xf040174a2b81b2 0x11fe0f0847e805f 0xe9a51cc3d115c9 0x15d438c43a7815a))) (q (q (w 0x264e2e089928e33 0x224a512c5bd1449 0x16ec4474893801a 0x28762de8a1c911f) (w 0x1ea2216c4630859 0x117c49a47a988ca 0x17a623285e8926b 0x11ba2f9c1650be5)) (q (w 0x170c4e4446f8b92 0x6ee2e681ba9393 0x1f2a51dc5cb1661 0x5e450947cb827e) (w 0x1b0616f86c09427 0x2a12519c5c31465 0x17244574a3f8b76 0x226e2e0889a915f)))))))) (q (q (q (q (q (q (q (w 0x1c52524c5bd1589 0x122c5964715891a 0x1f3e24687ce94c7 0x1c220e7c3e5039d) (w 0x16fc49a47098b8e 0x197e2de865e926b 0x1ca222fc45f15f9 0x11841a6446388c6)) (q (w 0x11be230846e8e53 0xeaa31fc5c10c7d 0x118445743ab8b96 0x196e232865a88c3) (w 0x23ca25ac5c10969 0x119c58648af8b82 0x232e2de88ca91e7 0x258a30fc5cd0c3d))) (q (q (w 0x16142a74a65852e 0xa8c44d458594f6 0x299e20e84149137 0x29a6451848115a9) (w 0x290a535c4790935 0xb7c24e4a6f8632 0x29ce359847c94e3 0x129253ac3310645)) (q (w 0x12bc4444a8189a2 0x1540e14a8590ea 0x1302544c4e709ca 0x92c2cb40df81be) (w 0x139c36d85208497 0x21c425788848983 0x21b4257887a954f 0x2c0068684958b)))) (q (q (q (w 0xbd42554ad5800e 0x210c21688328957 0x15644204ad790b6 0xc1426f4adf907a) (w 0x2b961c1853e95c7 0x8628b857f0041 0x1c005800d02d9 0x220c2ac887e8aff)) (q (w 0x1926307864895cf 0x1632575c5590fe1 0x17445124af3895e 0x25c451245d1943a) (w 0x299e1bd8a6695fb 0x1c362dd870d111d 0x1c2c20289b70b49 0x26de46888a90c8a))) (q (q (w 0x2c062dd8a630b15 0x2dba586c22104b1 0xa743a74b1585ea 0xa8c1068b169643) (w 0x23aa58bc5b70286 0xae2596c3c101c6 0x2a4c2d7491f923e 0xdec0b3828e9527)) (q (w 0x59e20b841101f2 0x3400580070d3d 0x7c431182b89663 0x3400381688c47) (w 0x20940c487de96b3 0x2d962b7859696b7 0x210a4fdc1b713f5 0x20aa5b5c821060a))))) (q (q (q (q (w 0x6dc3f54b7380da 0x1c3d24b7b8fb6 0x22c25bec00b001a 0x25cc3ef4b7f8b8a) (w 0x3448249738fd6 0x7c4315834c920b 0x25be4b785b88c57 0x2e063f8818910e5)) (q (w 0x1c425c1c3991479 0xfc5b44b858b7a 0xae25b4c1f303de 0x155c34b4b878f92) (w 0x289c2c6862f0936 0xaf234bc89d0bc2 0x87c12e4b898402 0x48a5c6c0931717))) (q (q (w 0xc3219fc11f067e 0x112c2d7430d8706 0x2e3e42088310eee 0x23643f5818910d9) (w 0x1aac43e4b9183e6 0x2c462e08b109727 0x22025cac1a50429 0x28025cbc5cb0b8e)) (q (w 0x241164b9989e6 0x29b61348a6c9737 0xd3a5cec3bb07e1 0x1a2c2034b9f85be) (w 0x2e8613b81ba8d17 0xae2564c29f1591 0x22ec37b4ba3913e 0x2e9e01f81c0974b)))) (q (q (q (w 0x8ee11d8ba50ad1 0x2e960f78ba703e5 0x24ce2ac85671265 0x177a00dc01b031d) (w 0x168a0c7c26b04c6 0x2d42131c5290b12 0x14122c4c83d15be 0x1b2c26d4505865e)) (q (w 0x2d4618c8b4295bf 0x165a255c3150955 0x18342814ba7898a 0x13cc56f8b848a07) (w 0x89e11385b89753 0x13aa5d5c50d0bb1 0x2a8a5d6c50b0626 0x29ec1d14baf86d6))) (q (q (w 0x2dfc41f4bb18aaa 0x24b25d9c833014a 0x155c4d144c7898e 0x2ed619c8aa29347) (w 0x15b23e8c4250fa1 0x185c2eb4bb7875a 0x2ee6359847a8c2f 0x2afa5ddc3eb1285)) (q (w 0xef40944bbd81fe 0x13c44f1858c977f 0x16ba4f1c9c7095e 0x18f44fb4bc18ade) (w 0xc1440e4bc38c9a 0x2f1e2128a86978b 0x2e9c21783bb0a31 0x20dc41d895d13a2)))))) (q (q (q (q (q (w 0x25760da85ce8a33 0x254c35e84f11361 0xc640a486349363 0x127c0db847c8293) (w 0x35c00a801d03ea 0x87c59986130be2 0x95c12d899b0432 0x28fc41e45f18312)) (q (w 0x42454688309793 0x6cc09c82ff06f6 0x1403b80db0c6a 0x12041b38b150006) (w 0x1cc4100883b1792 0x1ddc3aa813b03fe 0x17c441b82bb028a 0xa6441986570376))) (q (q (w 0x18b431d890f144e 0x210458885c10b72 0x250c41a879b014a 0x1fe43f087c7107e) (w 0x40c1b38bc49793 0x17f40bf84df008a 0x88410f8b330c26 0x6dc457812f051a)) (q (w 0x5142f88bc91072 0xaec0dd883b0e62 0x289c363820103fe 0x195c316863b0bce) (w 0x16e44878ab91622 0x1f843cd88351286 0x1fe414c85c10f8e 0x2f1641980a51082)))) (q (q (q (w 0x20c43bb83191515 0x2a2e20e8423086a 0x13aa5e4c2b50be1 0x8040f781ab0d1a) (w 0x1d5439883671076 0x13c4543814b029a 0x18b414c8a8b0b4e 0x1704454870b0b72)) (q (w 0x127c17d84c28d1b 0xb8c5a344c38936 0x6d40f585cf09de 0x27dc4578b8d0356) (w 0x130c23b847d0442 0x2ccc2ef86130d86 0x8040fe81f904c2 0x62414c84b50576))) (q (q (w 0x18ec32b88d10cfe 0x243c51385b90bce 0x191a545c4d30b82 0x16e431d821f171a) (w 0x6b403889a0968f 0x7cc1328261036a 0x16e43168b1103de 0x170414c8189168e)) (q (w 0x2074545814b1792 0x1e6c41a880f0d1a 0x18ec31681890b0e 0x20dc4878a270b72) (w 0xd9c40e468d8b82 0x1cc42e780711517 0x7fc599803d1076 0x4bc14681f50402))))) (q (q (q (q (w 0x1a3441c81b703de 0x16e431685e7168e 0x20d440788370312 0x1a3614c85c10f36) (w 0x7dc100825f0a31 0x195c14c84b50576 0x2e3642085c10b72 0x1a725e4c2010d55)) (q (w 0x52c3aa8bcb86c2 0x1a725e6c14d0e62 0x2f4641d8bcf86da 0xbec23584230329) (w 0x13f42ef80df0cea 0x2f44296852b09fe 0x20d4588826504c2 0x19fc24885870f36))) (q (q (w 0x22a436c88d111ea 0x2eaa06fc4d30b82 0x14644e8827b04f2 0x37c0fb82011076) (w 0x52c3aa8bcd103a 0x12445c6814d0e62 0x7ba06fc8410d1a 0x16e43168b11049e)) (q (w 0x28020cac8af0b82 0x184c4e8817f09e2 0x7dc1008b331076 0x22bc0978221032a) (w 0x1b1c06f8839036e 0x20d42dc8ab90bce 0x1a3424885c10f36 0x2944198bc51082)))) (q (q (q (w 0x37e3e387e10ff2 0x175c358847d0309 0x6b400a85cf0bb6 0x22540f7825b036a) (w 0x86410f88a50c66 0x67448f864d0442 0x62414c85c10d56 0x14661b78730832b)) (q (w 0x1a3610081ff1076 0x140d9839312ad 0x177240ec481162a 0x61c04986b3036a) (w 0x2c344fb847b0512 0x20f42c482211336 0x24622c4c79b101e 0x20dc5888363103a))) (q (q (w 0x18cc31e89870b12 0x1a340ca86ab0c9a 0x203c41a879b01be 0xa6441f894309a6) (w 0x1fe43f087c71082 0x2a040bd8584903b 0x7bc1448181042e 0x14a4256802a971b)) (q (w 0x254c26084f102f2 0x207441d8b8d0356 0x261c4b885890902 0x20dc45286330c7a) (w 0x1aac0ca864d0ca6 0x20d440784d30d1a 0x17043e387e10f36 0x1fe4420829901be))))))) (q (q (q (q (q (q (w 0x1aaa0cac943107e 0x7fc28c45898f92 0x62446e883b0b12 0x146641c81b71082) (w 0x1ac427c817f1401 0x87c2e785db0bae 0x27fc144812f0442 0x61c0c1863d12f6)) (q (w 0xa6435585890c9a 0x146434684f9836e 0x203c4a181951072 0x1f1c3f0879b106a) (w 0x6563fc884101be 0x12e4173c34905cd 0x19b423e849b093e 0x176c2ee85d70d62))) (q (q (w 0x225412d80150b9e 0x88410c821f0c66 0x247c32681b5035a 0x2c443558589033a) (w 0xd260c482990b82 0x146613383eb0ea9 0x1e6c41a880f0692 0xd2634684d31082)) (q (w 0x71c2b984c90bb1 0x12040b886bd094a 0x88410f883d0bb6 0xf40c081870306) (w 0x1624144812f051a 0x1e6c41a880f0c46 0x18f414c85c10fc2 0x26c22ecc6ab0c9a)))) (q (q (q (w 0x15842a047c98902 0x176c359817108f6 0x61c0c180930bba 0x27dc110899b161a) (w 0x6d40d687c9107a 0x261c4a485d90356 0x193432786330c7a 0x1e6c41a880f0d56)) (q (w 0x134c14c85c10fc2 0x1a341a48519106e 0x16221a4c8410fc2 0x146427c45898a32) (w 0x6dc34685890312 0x37c0ca83491072 0x1f843cd8835101e 0x37e3fc88410f8e))) (q (q (w 0x656135818304ad 0x6d40c381831495 0x6dc4734349835a 0x61c0c189a089f3) (w 0x177453981848b13 0x11ea0c2c21f1496 0xae22ecc5d70c26 0x18ec5138ba10be2)) (q (w 0x16e448786570c5a 0x29e4253464f8b9a 0xaec0a287770212 0x250c32747c98b9a) (w 0x2943cd8835107e 0x17c2327c7e11066 0x20762e682b90376 0x254441c821709f1))))) (q (q (q (q (w 0x126c23b88dd8cb2 0x6242b78597095a 0x239e3f0890f144e 0x12b44d0c92d1075) (w 0x7cc24e81f70402 0x5c42ed8015003a 0x97441c81b5035a 0x20f411084f90512)) (q (w 0x97c132826111ce 0x18b431d8a27103a 0x243c5a388fd0cae 0x20d44078ab90b72) (w 0x20cc2e680a50f36 0x1fe432787e10312 0x254a327c0df0f8e 0x6ac0db88390a12))) (q (q (w 0x17dc06b801503ea 0x7e410c883b02e2 0x18bc12d820103fa 0x18b431d8ba10572) (w 0x20d42dc8b470cae 0x1f1c3f087f90f36 0x20cc2e680a501be 0x266c31d85b8903b)) (q (w 0x1f843fc881d107a 0x207641985cd014a 0x5fc3e484df1071 0x3fc02286131062) (w 0xa3410c8a4b1666 0xae40fc81e90512 0x16e447e86c70cae 0x20d440785351572)))) (q (q (q (w 0x29406f87f90f36 0x60c0c388330b9a 0xae23e4c7c70fc2 0x195c14488e783d2) (w 0x88455c85b911fa 0x1fe440e87c9107a 0x173405287c70fc2 0x20fc4a188371066)) (q (w 0x274441d481d8c9e 0x7bc27881f70402 0x120441c81b709b6 0x18b446e89b188ee) (w 0x20dc55c85b90d8e 0x20e4287895291bb 0x1d5427c81ab0d3a 0x23f4133824f0512))) (q (q (w 0x23743f08ab90f92 0x29441985cd106e 0x1f263fc87c701be 0x151246ec57b11c9) (w 0x11ec539c541176e 0x175c2ef86130dee 0x2c46132826114f3 0x6b458888e704ad)) (q (w 0x1ba432b863b0512 0x13e455c85b911fa 0x20d43e4883d0442 0x1f1c3f087f90f36) (w 0x173405280df0b32 0x19623e4c5871066 0x1f2440e48e78902 0xebc2b5464f8c9e)))))) (q (q (q (q (q (w 0x1bdc2f889cd13aa 0xa040f781fd0bbe 0x2274513862f1336 0x16e4487862d0c76) (w 0xa4c14a85cd0312 0x1cc40378a8a8be3 0x7fc0fe8a4b1076 0x7d40f780150402)) (q (w 0x203c317825b0502 0x1cc614a879b106a 0x12042a789a30949 0x141c10088d88f93) (w 0x137c26d832d0082 0xa0452587c91072 0x177c36a880f042e 0xa4c3cd8295106a))) (q (q (w 0x129425685908dab 0x20fc41985cd0902 0x11424c481d9286 0x20e40db84df157e) (w 0x5fc36a8ad1103a 0x60c0b885d70c26 0x22743988181030e 0x243c363862d0c76)) (q (w 0x173429a8ab90b72 0x17c441b8293052a 0x20cc327883f1286 0x1f1c06f8599014a) (w 0x20d43cd87f90fc2 0x6d45de4499901e 0x156c04b83890bb6 0x2ae437485410a8a)))) (q (q (q (w 0x52c5d9455b8cc2 0x6dc55f809301ae 0x17dc309855b08f6 0x6540c381710bae) (w 0x16e4568863b1336 0x17c424c883d0442 0x1f843cd8835101e 0x29406f85990f8e)) (q (w 0xa4c14a88330b9a 0x250c41f87f90c9e 0x2724522862e8933 0x18dc317455b8312) (w 0x1a7448087548be3 0x120c284883b0402 0x115c22c844b0716 0x2942b789af1782))) (q (q (w 0x1a4a2fbc4911066 0x155c2b68b8f075e 0x542ed80970a86 0x7cc37b81b5050a) (w 0xabc0b885df03de 0x266c12e82650562 0x18ec2fb883d0442 0x2ae42dc86e90c5a)) (q (w 0x1e6c41a880f0312 0x20cc2e680a50b32 0x1ddc14982950522 0x2f022b6c587052e) (w 0x2dd458845f7964a 0x88414a8257055e 0x13742258a048c6f 0x1a4e07f80451062))))) (q (q (q (q (w 0x3f404d8b03171d 0x6dc55f86930bb6 0x184c37b8a7308f6 0x60c0b885d70bbe) (w 0x18b431d8637030e 0x2ae42dc86c70dd2 0x15b42fb883d0442 0x16643cd8835101e)) (q (w 0xa4441985cd014a 0xa5c3bb8293052a 0x1fe432784990b0e 0x126606f87c70fc2) (w 0x7dc25684af1341 0x5400e81f3093a 0x18de27b8a008adb 0x13c425685291075))) (q (q (w 0x12044a984a513c2 0x11ec2ae85408c9f 0x292a36ac6b102e2 0x6b40f74731802a) (w 0x2be057822c903b 0x96a418c5750b5d 0x18cc44a81850ada 0x19340da81ad114a)) (q (w 0x20e434682b9170e 0x171c3cd8835101e 0x1a345c341858312 0x171c0c2856d836e) (w 0x1a340ce41858312 0x240411081849203 0x20ea0c2c1890b8e 0x268e10089a192ae)))) (q (q (q (w 0x227436c89e31341 0x268c0f78627114a 0xa0441e85af0aea 0xa440c485c70442) (w 0x61414b877708aa 0x14242ad883a9343 0x7ba2adc5b109e2 0x156c41c81b70d1a)) (q (w 0x26843178639123a 0xa4414b877708aa 0x1cc20c2c189030a 0x163412d883b097a) (w 0x155c319889d13c2 0x19440d581b5035a 0x247c5c3854f0c9a 0x203c34684810572))) (q (q (w 0x85c2e3879b106a 0x20e22adc221107a 0x20dc2e3855b0ada 0x126441f8943030a) (w 0x1fe43f087c701be 0x1a345d187c88ab7 0xd1c185456d8b8e 0x280426f84fb07fe)) (q (w 0x1774358867502fe 0x22a41468a4b0bb6 0x193431e897b13fe 0x87c11082b90c46) (w 0x15b441c868d068f 0x6040c381830692 0x85c110883d0ab6 0x171c3cd8835101e))))))))) (q (q (q (q (q (q (q (q (w 0x20fc4a18185106e 0x1f843e380df0932 0x193c41e43ff8ff2 0x6d40d685db0daa) (w 0xa2c14480930356 0x18f44c3897104b2 0xae432686530c66 0x20d440788390d1a)) (q (w 0x6040c288370f36 0x171c4808183030e 0x193434682b889f7 0x13ec0db82890c7a) (w 0x20fc4a185c707fe 0x1f843e380df0932 0x143c16a43ff8ff2 0x11542d785750b62))) (q (q (w 0xa4424c82970eee 0x1f84110883d07fe 0x163a27dc0df0ff2 0x7bc313855b913a) (w 0x1b222b6c5c71346 0x188e500855b8ab6 0x60c2eb861302fe 0x15d427d88390ada)) (q (w 0x16c42d784f10aae 0x20d41108281107a 0x250c0c285c70f36 0xa443f087c7107e) (w 0x1ddc22a8293052a 0x37c3fc83ff052e 0x15d416a44fb8932 0x20f437385408adb)))) (q (q (q (w 0x175c309847b0ada 0x1e6c41a85f10306 0x18e22b6c5570b8e 0x2a8c3aa4627959e) (w 0x61c0b885db018e 0x189c317819504b2 0x143c41d856d036a 0x16c42d784f10a12)) (q (w 0x20d440788390d1a 0x11540c285c70f36 0x17c634685f08adb 0x1b1c04986930bb5) (w 0x203c55c8ad1157e 0x155c31146278f36 0x5fc2d885af09e2 0x2462311c5c70a6a))) (q (q (w 0x156c26e463986c6 0x155c278816705fe 0x20ec31c8a7f0b62 0x11542d8416788aa) (w 0xef4387851c8ab7 0x55419c8aa307e2 0x20f40b385230ab6 0x134c0c285c70c46)) (q (w 0x1f8441f8455036e 0x5c42eb86130c4e 0x6dc2f881870306 0xa4c3bb84fb0ada) (w 0xffc1488295052e 0x1e6c41a89430b8e 0x37c3e387e10ff2 0x29820b3c83f0932))))) (q (q (q (q (w 0x1dda0c2c43f176a 0xa4414b8bc108aa 0x99c5dd875487e3 0x239c41c43ff8fc2) (w 0x60c41b834709f7 0x203c5c38189030e 0xd1e3f0879b106a 0x127c25c866d05cd)) (q (w 0x20dc52585dd0936 0x247c12d89b10196 0xd1c0da81ad0692 0x85c10f895108ee) (w 0x1f843cd8835101e 0x25ec44a8633114a 0x32e15c864d1152 0x6240db84fb106d))) (q (q (w 0x1f84065819d0512 0x32e15c864d0c7a 0xb9e2e58b451075 0xffc1f587550196) (w 0x1a3406f87f907e2 0x32e3e381670932 0x15142b183fd0711 0x1ac4343847b0a82)) (q (w 0x6b42ed85dd14f2 0xa2404981b7036a 0x261c4548b0d13ee 0x61c0c186330c7a) (w 0xae40ce864d0312 0x15f4060419d8442 0xcec19c809f0b6a 0x2a941f583e508a6)))) (q (q (q (w 0xa5c3bb845502aa 0xb9c0ce43478522 0x16643cd8835101e 0x1f843e3868d0b0e) (w 0x32c41e8519068e 0x126406f87e10ff2 0x78427540cb82ce 0xdb416a40df83aa)) (q (w 0x6760db828882cf 0x141a0f0c06d0699 0x1b0c26142e79652 0x80425a43478bbe) (w 0xfc618289f88713 0x194a1fec10911dd 0x10bc29943ff95fa 0x126603681f0885f))) (q (q (w 0x276a25cc2690edd 0x192415244fb83fe 0x146616f89ce854b 0x15262a4854b0d79) (w 0x152e0f281dd13a1 0x1d322b1c3b907dd 0x258a2b6c9b9160e 0x2c5ac45f18402)) (q (w 0xe2e2b7838a8c47 0x2502313c6df0a59 0x142443d46398312 0x80442c46499102) (w 0x7fc03689ac8c9f 0x1d04134872a8ceb 0xaf415d81ff0d0f 0x1a4e100852a8d1b)))))) (q (q (q (q (q (w 0x1b7e3498a7708dd 0x1cca373c3051555 0x220a387c7430846 0x2332398c7830546) (w 0x20ca3cdc46f11ee 0x28345cf47c78b9a 0x85c32347c98312 0x123c245858a8ff3)) (q (w 0xaa403081249067 0x20e605e80f6906f 0x225605e82a70245 0x29b2452c9bd10f5) (w 0x17c2480c5c70402 0x88432345f18b96 0x1cc2e985ec923f 0x17542ff81009283))) (q (q (w 0x5140a687228203 0x25ee0c48a709287 0x26862e682690b21 0x1e1a4d1ca310241) (w 0x9a441644b98972 0x9a456a49ad8fbe 0x13242cb49b19676 0xa9c490427b84f6)) (q (w 0x112c2d849bd8552 0x1c006866a9393 0x5143ba400b8016 0x8841c18544801b) (w 0x17340a28a64939b 0x21f4211884893ab 0xab40f1812093c7 0x3f407f85da93f3)))) (q (q (q (w 0x10661bd841893ff 0x2022502c18914d5 0x2836400880515e6 0x291640481b710f5) (w 0x21da538c1911501 0x1cba53bc805036e 0x1d82540c8290406 0xb7c4374a8b8296)) (q (w 0x207c03687329557 0x2bce2548800959f 0x2a22449c89312a1 0xb4c1f94afd8a12) (w 0x220c51f887e87e7 0x202c0db887c9607 0x2c46268859a960f 0x235a581cb031101))) (q (q (w 0xed454a4b2985da 0x16bc2d885810a36 0x2d1e25788248a37 0x13ba313c4af0c4d) (w 0x229c1954b5982d2 0x23a5bac2d30626 0x1b44164b878072 0x2dcc39f4b8d8e82)) (q (w 0xe60d4803896e7 0x2e7a0d4c0dd1659 0x172c34d4b2d88ce 0x1f4622e87d08d37) (w 0x271a466c5cb1199 0x113438949c78b86 0x860be80208e27 0x140a499c1651265))))) (q (q (q (q (w 0x12342824503891a 0xd260b183488a0b 0x292a173c48d05cd 0x17343cd4a4b82c6) (w 0x117622e86a48f37 0x1c4a352c46513dd 0x123c49947138aea 0x27be2e586929267)) (q (w 0x29b227dc5c709f5 0x16f43da4a6d8b8e 0x1b7e2e586de8f6b 0x203a5bac43316e9) (w 0x2e3e161881908c6 0x188a4e3c9c71095 0x3ec3c041db83b6 0x2e7e27988568c47))) (q (q (w 0x2e863828a3f1509 0x255a227c44f177d 0x3ec4234ba387ce 0x2e845534bab8efe) (w 0x15643b34aa78e0a 0x2a9e5538b029743 0x2ece1cc82551441 0x166c48d81a31621)) (q (w 0x232e10188ca9623 0x28825dac3990821 0x271c4274bb786d6 0x109442749c7908e) (w 0x13060b484c09777 0x1c725dec14b0e9d 0x13c42d9410d821a 0x2ba6574852c8b67)))) (q (q (q (w 0x2efe05c815b01ed 0x47a5e2c38f0aa1 0x112c20a411f82b6 0x1ec63d8897e979b) (w 0x2f460b181650a89 0x2bf44f081d70041 0x22a432680cc97a7 0x27840eb8afc819b)) (q (w 0x9161228b4097ab 0x15525a0c3051049 0x1c825ebc0ab015a 0x19ba5ecc14d0296) (w 0xaac2d74bdb828a 0xbc42424bdd9526 0xc18c89d30c6a 0x211c232882497bf))) (q (q (w 0x2f8e287878c97c3 0x2f9642584651051 0x26ca5f3c4650e65 0x15d45e249899312) (w 0x2fa61ae8a20978b 0x14740be81e50a35 0x10fc54a838d1636 0x43c54d451b814a)) (q (w 0x185608886148a3b 0xcd616983350655 0x20fe41f84671059 0x2a6e3fb84650ff5) (w 0x2fae4288465105d 0x1cba5f6c2010a51 0x1a0c5104be797ce 0xdec4ce468387be))))))) (q (q (q (q (q (q (w 0x28842c782550df6 0x146a4cec0a50b6e 0x13aa28dcb1b0672 0x26243554b1b8356) (w 0x1bba4c4c2690442 0x255c28d4bef96aa 0x262610689888a37 0xd8c1ae87131221)) (q (w 0x232e03688ca97e3 0x18ba2fdc20d0bf5 0xa444974bf38312 0xa8c405492f8aae) (w 0x1c825fbc89717eb 0x11944244bf98286 0x86c3174bfb904e 0x8341ff86ec97fb))) (q (q (w 0xb4c1c98a9487ff 0x3006233882e97ff 0x300e09f81470e45 0x21ba602c07d0271) (w 0x1d125f9c7ed17e6 0x51c3b04bf997f2 0x5d42604c078e7a 0x30261c981b28983)) (q (w 0x119641584651099 0x5ba260c16d0981 0x3004420416f8222 0x1ddc23387749083) (w 0x20f4233882a8eef 0x3b405a80309803 0x119c3ef403181d6 0x119c3aa40b58fc2)))) (q (q (q (w 0x131456d40ed8ea6 0x33c3e587f68fc3 0x1f2e05a80cb08ce 0x302e3bb80ed1802) (w 0x1314252819f1425 0x11cc0524a139566 0x303e33b80a4981b 0x26e41ff4c119232)) (q (w 0xffc5db8be69827 0x293c1368919014a 0x2fec6088be5149a 0x30461f08a5097f7) (w 0x2fac48c80a517f6 0x1e340a3892e97f7 0x26d419c8be71382 0x29448c83d91442))) (q (q (w 0x24be5268a4f04da 0x1944319889d15b9 0x2fea319c5b70c9a 0x24640528c11125e) (w 0x2b761f080a4925f 0x246405283df125d 0x2fee2fd886c925f 0x21ea608cbe90149)) (q (w 0x2c6454283ff17f6 0x39c2b685b7041a 0x30444974bfb828e 0x30565f880a4925f) (w 0x24be017892f0195 0xaf413382a30e89 0x289437286571142 0x292372c20d0b6e))))) (q (q (q (q (w 0x243438348a187be 0x305e49780a50732 0x1e0c39e81431135 0x107421d8441136a) (w 0x424092489b814a 0x301c17c82910e62 0xf6451089b50676 0x9a4573889b07c2)) (q (w 0x303c3f6888110fe 0x11d44978c17014a 0x11d4607888288eb 0x21e41ff876288eb) (w 0x83439647318e7e 0x25c42d18a250532 0x163c37e87031292 0x1bf627985b70ab2))) (q (q (w 0x1bf43a083ff0ec9 0x2434052489b8ada 0x2b743984ae7925e 0x303e3f7888504d2) (w 0x1fac39d89891005 0x306656e856c9313 0x1bf660c86fd1311 0x28ea4c4c8ef125d)) (q (w 0x20243c38a3b8286 0x42437e887b0e82 0xe344da8c0f1312 0x294573870706f6) (w 0x1bf623a8c17125e 0x1d0c376863317f5 0x2b743b383d9136a 0x1fcc4448269014a)))) (q (q (q (w 0x1bf424388871016 0x146a23ac475182e 0x10fc3838399071a 0x304449780a508ea) (w 0x1fda23ac0a507be 0xec4383451b8f8a 0x2b9c49780a512ae 0x26d451d8a5a8c67)) (q (w 0x9a43e28c0117fe 0x296405a892f014a 0x1ddc23387f708ea 0x24bc4c481090196) (w 0x18cc52f883f15ce 0x193416046ed88ea 0xa3431e82690286 0x29741488203036e))) (q (q (w 0xce423385b10fee 0xb54065877714b6 0xec407c8109136a 0x1bb4420870711de) (w 0x296441f863314be 0x24bc05285b7016a 0x1a2160cae708ea 0x3022034c0a5036e)) (q (w 0x190c36584df08ee 0x1e0c14e8069051a 0xbfc07c8109100a 0x21dc1c98411082a) (w 0xb541a1895b0a3a 0xd8c4978ae706ba 0x1fb2319c0a50582 0x18f6052836304d2)))))) (q (q (q (q (q (w 0x21fc31e87c51009 0x20ec1a1895b0c66 0xd8c3f6888108ea 0x2012319c0a50582) (w 0x155c1e186438442 0x3054561863d10fe 0x20ec44087ed0c66 0xd8c1ae8ae708ea)) (q (w 0x200a1e1c0a50582 0xd94398889b0f8a 0x32c1e180a50582 0x1b92319c26908ea) (w 0x18f639087450286 0x300c39680691375 0x3e4084863d07fe 0x2941b28393082a))) (q (q (w 0x1a6052835d05aa 0x1a7c256818115d9 0x51c28e8a49026e 0x1d7c488820d17f6) (w 0x9a4034873b1006 0x18541e180a506ca 0x32c573892f0582 0xffc3a6406988ea)) (q (w 0x15b403487eb0e56 0xf0c05282c106ca 0x1d92034c2c10536 0x1d0414d863d9826) (w 0xd9403487f110f6 0x1a61e180a50582 0x18cc398889b0fd5 0x29416083650ada)))) (q (q (q (w 0xd7455180690786 0xf0a034c0a50582 0x1d0443d87f10c7a 0x294160836500d2) (w 0xb04052835d1546 0xbc45778b1880d3 0x8345fd8147026e 0xd943a183c30b6e)) (q (w 0x294488851d0f7a 0xb04573892f0c2a 0x11d4065888904da 0x1a43b380690fe6) (w 0xb04052835d1546 0x2b0c1dd891080d3 0xb041ae836300d2 0x2ffa034c0a515ce))) (q (q (w 0x2944ab8137921a 0x4dc4da429b925e 0xa6c52f83ff14b6 0x99c52c892f014a) (w 0x262214dc475016a 0x1f2c3ba81090882 0x3b4420829b1802 0x32c233892f014a)) (q (w 0x1dac034429b88ea 0x2bd40e7429b8536 0x1c1c477840f154a 0x29414d843f00d2) (w 0xd8c37c41cf925e 0x29421f806906ba 0x73e14d81cf125e 0x2940e783eb00d1))))) (q (q (q (q (w 0x51c2fd8be080d3 0x119c136851a839f 0x2104065883f1802 0x2cac0e7429b816a) (w 0x22fc4da833917ce 0x1a405283d91442 0x19dc5f281cf9232 0xb065268919014a)) (q (w 0xbe44da814717cd 0x9b448c80a507b2 0x29345f58299149e 0x2a6c52882c108ca) (w 0xb06052891907be 0x2945da83131441 0x2d6c52e43c380d2 0x119c0348a551696))) (q (q (w 0xffe05a80cf16ee 0x11960da81ad1495 0x1fdc1fe83ff0eed 0xb041e180cb08ce) (w 0x30341e180ed181a 0x2fdc17c43c38582 0x26ec4048771100e 0x202c4f4888687ff)) (q (w 0x6ac1ff87f30f12 0x26d419c84eb1806 0x4241ec8a21117e 0x1a405288ef01f2) (w 0xf0c14d8c0d0582 0x15b44ce429b8ada 0x8843b2855900d2 0x1d9c3a787630e9a)))) (q (q (q (w 0xb041e1829b01da 0x267c0d880308537 0xca44dd80b714b6 0x2a9407c80eb136a) (w 0x19442fc88ef07ca 0x33c133813f152e 0x203441180b5014a 0xff43bb84670f2e)) (q (w 0x119c3fb80ed1142 0x303445088410196 0x2a92018c29b0582 0x304401840b78926) (w 0x24441c9867c81d7 0x1a407580cb005e 0x32a0d8c0a50062 0x274a075c02f01d6))) (q (q (w 0x2d0c260807f05e2 0x25ac242890d0c2a 0x1a40d880eb0632 0x294018836306ba) (w 0xc41f089188063 0x2b7401840eb814a 0xa6e5d180a48363 0xce45958b47162d)) (q (w 0xf9c45f8a5b107e 0x1ddc5d783eb1546 0x210405280690212 0xa6c52f80cb08ce) (w 0xa6e07581b10062 0xc414d879d1545 0xa6e0758069014a 0x1a414d84931545)))))))) (q (q (q (q (q (q (q (w 0x3ac0d880a50062 0xc605280311226 0x2c2a075c33909c9 0x1a0c05241b18592) (w 0x73c526429b8062 0x29433b8be507be 0xa6a0e7ca511232 0xc405281cf1216)) (q (w 0x73e48c8add1232 0xb0605280691766 0x10fc4f3857512ad 0xf0e052803100d2) (w 0x2d742568a6916b5 0x119c067813f1632 0x297413387770402 0x3b41fe8a5f0196))) (q (q (w 0x16dc1e182c1016a 0x2940e7843f00d2 0x10fc14d40b58062 0xff2076c0a50062) (w 0xa6e0528031087e 0x22fc5f185471559 0x2ebc4848375126e 0x1a40e783c3016a)) (q (w 0x302a05ac0a50062 0x2d40e7829b01da 0x2b7405b818481db 0x2940e780b501da) (w 0x2fa4018c0690062 0xbe01780cb014a 0xc401786711221 0x2fe2017c0a500d2)))) (q (q (q (w 0x6dc3af40319806 0x170c2dd888280d3 0x20840a6872e814b 0x2de0a6873a816b) (w 0xbc07d829d0d15 0x6160a5875e81db 0x3ec01787f9136d 0xa6e01784b4839f)) (q (w 0x1cd205bc0b710ad 0xb065ec8759028e 0xbc41781e10e85 0x62431481f483c3) (w 0xbc54343c3805e 0x73e14e81ce87fb 0x13aa1ffcb9f10b1 0x13cc1f844678386))) (q (q (w 0x12d62e3882c88eb 0x22a228dc5c7109d 0x61442b451d805e 0x116e19b845a830b) (w 0x1de22dbc2710bad 0x80415c45f9828a 0x11840a287828bf7 0x18560178a87001a)) (q (w 0x2222314c56d057d 0x1caa319c5c10b8e 0x248231ec7390312 0xd3a33ec20f0422) (w 0xffc42f434f805e 0x1a2e2e088c087ff 0x1fb234bc2690d2d 0x1e6a372c86f0312))))) (q (q (q (q (w 0x2082376c14b04ce 0x51442c400d801a 0xbc2bc46fd8f06 0x1c1e28489c08af3) (w 0xf1a398c57f1125 0xbc23843c7805e 0x11b6017846c88e3 0x1012203c02f080d)) (q (w 0xbc2014405805e 0x11ae017846a8807 0xf321e5c02f0795 0xbc1e443cd805e) (w 0x102601784088793 0xd2a1a6c02f0699 0xbc1a8434b805e 0x1dae017896486a3))) (q (q (w 0x28fa3bbc02f1561 0xbc5684779805e 0x1f160178ad28f37 0x16e23e5c02f1159) (w 0xbc48745b9805e 0x20fe0178ab88ff3 0x1c42420c02f11a1 0xbc55f4711805e)) (q (w 0x186601786189127 0x4a30fc02f0c3d 0xbc3934013805e 0x226e01788d48e4f) (w 0x1e7a450c02f1161 0xbc457479f805e 0x22b601788b69153 0x2992457c02f1405)))) (q (q (q (w 0xbc51948b1805e 0x23060178972916f 0x1682315c02f0c55 0xbc38645a1805e) (w 0x191e01786468e1b 0x2dfa468c02f14d9 0xbc5c248d5805e 0x24260178ba891df)) (q (w 0x1ed227cc02f09f1 0xbc1c447b5805e 0x243e01789628713 0x25ba48cc02f178d) (w 0xbc31c4921805e 0x1f2601787c88c73 0x2752113c02f044d 0xbc480492f805e))) (q (q (w 0x17c601785f09203 0x2a9a48fc02f123d 0xbc29c495b805e 0x258e0178b028a73) (w 0x2aea382c02f0e09 0xbc5744965805e 0x1ec601787b092df 0x332313c02f0c4d)) (q (w 0x145c3e0402f805e 0xf2a066c9d1174e 0x10ac07647c1958e 0x25ce100801281db) (w 0xd3a4c4c05d0241 0xeac3ea499d85ae 0xc140db862a933f 0x8041b7887e8c57)))))) (q (q (q (q (q (w 0x11b4197852a936f 0x2742197c6a10db2 0x264c445450d8a1a 0xa4c15c488b836e) (w 0x6d42ed817104c2 0x7c40c18187035a 0x26ee32b862d03e6 0x2c9405c80870241)) (q (w 0xab41238bbe93ab 0x4840918061010a 0x4e44ea8a310172 0x53439f8085820a) (w 0x52c3b181450f0a 0x1d433349d58276 0x147435049e980ee 0x28ce2e68a0388d6))) (q (q (w 0x28ca51dc0bf02cd 0x11fc0474a338846 0x288c4df8acb023a 0x28cc443816706da) (w 0x28ce1488a2288ff 0x28fe07b825f0572 0x28fc08d8b530b61 0x9942324a3f9462)) (q (w 0xa6435582270c8e 0x195c36c8a3f110e 0x21fc10085b90a3a 0x2134008803508fe) (w 0x3e408381090cce 0x1f544ea89e90272 0x173440c8867100e 0x1e140a6873f0fde)))) (q (q (q (w 0x4ec0a58763028a 0x1c5417d83ca88cb 0x994296852b126a 0x2b1c10086ab04c2) (w 0x16e432b884111ea 0x11fe2e6851d0db2 0x3bc34e84590241 0x16224eac269110a)) (q (w 0x96c1498295043e 0x221c4ea82b904b2 0x16e432b863b08fe 0x4ec3d9881910ce) (w 0x37441e80c50b9a 0x53439f805d0076 0x36406d8667020e 0x5143c2814b0ec6))) (q (q (w 0x11fe3ea887f0402 0x59a2c4c45702cd 0x11fc51d81210772 0x199c02e8107100e) (w 0x1fbc23280d901b6 0x5343b187850e7e 0x119609d814b028a 0x4a223fc5c51405)) (q (w 0x12a4438408b8116 0x14b41a78181092e 0x1cfc1018b7303e6 0xce427546679056) (w 0x20664a4883e8f67 0x20f62328baf10b5 0xd3c25682d70ccd 0x1b6448e88f90d36))))) (q (q (q (q (w 0x20ac5b9851d0e22 0xda41ae85c710fe 0x216c1f58aa3110a 0x20f439f87d508ca) (w 0x216c4db87d486bb 0x1d8c0a3873f08ca 0x1aac403469b86ba 0x9dc2e0851d0c9a)) (q (w 0x216c1b58aa5110a 0x1d8c0a3873f08ca 0xa442d9483d86ba 0x193436c82b90a56) (w 0x172c442851d04ee 0x21fc4da83bb154a 0x20f4443845506de 0x1cfc232885b06d6))) (q (q (w 0x1d8c09f8785028e 0x482232c69b06ba 0x134234dc05d020e 0x6dc44944d182f6) (w 0x27562e3802e907b 0x1d8c23289e984ee 0xee41f283e7110a 0x52c13b802e9407)) (q (w 0x280c42d85cd0772 0x9de2e688a0805f 0x216c017876306ba 0x52c450402f9406) (w 0xbc44283e90ec6 0xbe501885b0b9a 0xd7648e88f90ccd 0x12940d0812d05a9)))) (q (q (q (w 0xbc16a412d8992 0x1f5423285f0805f 0xbc28785b10522 0x199e1af8aca805f) (w 0xbc20e846507f9 0xbe333887f0b92 0x216a333caa510b6 0x199c169802f1222)) (q (w 0x199e49d83c8805f 0x17a6596867b0bd1 0x1bfa33dc3830af1 0xe0c20447d586da) (w 0x1a2c5a286329277 0xccc19140338066 0x1a2e2e68b7c8c67 0x2162501c36312c1))) (q (q (w 0x2a7451dc5cd0b96 0xd8c5cb4a3f87be 0x202251fca3f12c2 0x171c4424a498b8e) (w 0x293e2e68854949b 0x215a528c5cb10fd 0x173442d4a558b9a 0x293c26d847914b3)) (q (w 0x136e47f8a55036e 0x21ea52dc5cd0fc9 0x27ec0094a5d8b8e 0x26fc27882ff11fe) (w 0x2d3c07c85af0522 0xeec01989450762 0xc3c16a83e514aa 0x28ea4fdca030632))))))) (q (q (w 0xc3c4fd8b97154a 0x2e5c3808a3a861f 0xec416583a493f7 0x28fc4a289ed1686) (w 0x280c4fd830f0066 0x27cc0ce42cb93f6 0x23fc0098a01061f 0xa44278821708ee)) (w 0x2f0457085510a9a 0x4f9ca550066 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,1080962878159519856),(6,1008919576698273825),(7,657604719695413264),(9,46),(13,10847144907794660253719),(16,9335169527061702738093),(21,127558852821160),(23,9335174030660927610994),(24,85772108693537),(25,2064513),(28,128103306305670),(44,16616688715103144019930474951534026758),(45,13651113095330943262770),(52,8633760806078177959960),(66,5903665252851260743825),(69,66497856851801424912351377),(79,8117414157133615882380),(82,138554572284025),(87,14161445043),(89,8671005660219421343883),(90,1008919575892967457),(91,1053965467771551777),(97,1040455773166624902),(101,1753174),(102,616567288468577138173910843565),(111,129206173704365),(114,117657945956491),(117,129207784546506),(118,4612095886679368613917),(128,163425615864559321056148537350),(134,120410080518283),(143,56825306493165181198278796),(149,1121528813870399654),(150,1121523315976536233),(151,11585118260682304167978),(152,120410684883091),(155,8966171585845403492558),(160,76473561110659443088392348),(164,129207784661199),(179,16174973073),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,129207382007947),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(191,194621209362531),(194,1053965468308422689),(197,8966104026352293486731),(198,1058466873409249419),(199,123617129618052973334986786),(200,11275657350),(202,11437526291494759424041),(206,11585037196439035723823),(212,118207634554904),(216,32040297801453765893636102),(217,133605831098514),(220,2170465435547780508135207559380998),(221,1441205211099496473),(222,9335174031211086184660),(223,2150183021712667094620374800023562),(224,10994736881380184383498),(225,11544125578),(226,15704883371),(231,73446966471072129072193565),(237,130304208887976),(240,100954604024655382099607599),(274,963152109616575732607795412998),(275,576493741612023834),(276,2312442300355490579888528234397714),(278,12081062034),(279,16241819827),(285,2434178864865948503441732438204450),(287,12416606354),(290,139102986346675),(293,1121523863249158325),(297,986392234323968155),(298,1058469622188753101),(305,63145794043468081231188187460934246448),(315,794656),(317,1121530463137374361),(319,16644513965),(333,68723436552224),(338,2515266397298923014271456770277404),(352,123155504037921),(357,14698537089),(359,73450951463264434129682638),(360,14794739153262386675778),(365,777500098112323837167787278395),(366,1062978719844090062),(371,307042983687456028022492430370),(372,12027736546106405347334),(373,12027736550504451858438),(375,1040449725315334286),(379,8486470663288824971407),(380,4612231017208245321760),(382,222108463186019),(388,1855553418979311648),(389,12175256455500821782538),(390,111829918476942290041921591),(391,13392818115662571782191),(394,127008760782983),(395,1058458625998422187),(403,70730204160225928333607050),(405,8929215044004330766538),(407,124524082295749764014538784),(410,8929291605748087439565),(415,7564011834922329391252),(419,487304290122605574901487157182466651111458),(420,247607957310063223079140941863),(421,183623744045126),(422,183623744045070),(423,183623744012302),(424,1504245711217672206),(426,120410952908947),(427,14698537099),(428,8670987641972084301962),(430,578541173162319084546808336196881076854831),(444,1058466873409683661),(452,563012079788089376),(453,76473745663672971553325268),(467,133055739748507),(469,11806425144171730042905),(481,4722830383870988599310),(483,188022327492678),(484,188022327492630),(485,188022327394326),(486,1540278906820018198),(502,136354475983053),(504,109411771653779054783848495),(505,136354475909272),(510,70375254491168),(511,9298240005718076661856),(513,1558296054712647754),(514,1558296054712647706),(515,1558296054712582170),(516,1558295504352788506),(518,213862662881379),(524,990912328102002771),(534,1540294300586926102),(535,76171514199765411257778348),(537,1085496717980950733),(540,2515266406971510306941989988876316),(542,9335169527061300388052),(545,1139531116543705242),(551,8301994203254759858316),(553,8301958174457740894356),(557,1008927827197329564),(558,316947410253454002461937500182),(559,12618009843415447429145),(560,62128917282895),(561,1540294300586926150),(562,16241279009),(563,1062978718233100426),(565,193522637217884),(566,1585337444088905760),(567,12987016787981905813536),(568,193522637217824),(570,896306371543924372040243961903),(573,194620672491619),(574,194621209395299),(575,8120967260),(577,15705358563),(578,16242229475),(579,16242262243),(585,8929282601297611768013),(586,1089992620221554834),(588,11142189231282564972561),(595,1139544311086022810),(597,8523413693231168536719),(602,136353267327054),(604,136349911293980),(607,13282160193960348811304),(608,9298240006262598221958),(609,891425031574052344718489354278),(611,9335137998015349260457),(614,1896045683048497174),(615,9150670557827942449320),(616,136355549880501),(621,896341737088814181656361271343),(630,1062978719843696715),(636,4722848401019082522671),(637,11806461172968749006865),(640,8634058074443668545626),(641,277331515939561726010775109666),(642,307042076882487431396084695084),(643,13429788193594314162220),(646,9187564045425672847533),(649,1058470171004977307),(652,108202661326189092844003375),(653,136354072633434),(654,3383424),(655,1085496717980852429),(659,1657386792527921249),(667,16175079629),(668,576527280341049400),(676,133606435086515),(677,1121528813870096557),(685,1139540463197847709),(689,123160135123096),(692,13724918087124272185396),(693,13724936101522781667380),(694,16644243513),(700,576511335945879578),(703,124806650757288),(706,9298276039463032750258),(708,1139543211708227729),(717,1044962122311327951),(720,576529479565672540),(729,1139544860908814445),(731,117270269065076169429549090),(732,3539072),(743,14351864145614343323654),(744,4612194984015327363120),(745,14499438098204019736582),(746,14647012050793696149510),(747,14315123789751604543522),(748,262474119626695491017844785186),(749,14942159955973048975366),(750,15089733908562725388294),(751,15089887040847405711394),(752,3449143),(753,3023169),(754,2842939),(755,3547451),(756,4243215057748434214926),(757,3186959),(759,3318031),(760,62126433886240),(761,29922832695026112912244742),(763,1139547611231387805),(764,981870487184031777),(765,11806492730052850417711),(766,3186971),(769,3318043),(773,14499591230488700059682),(774,14647165183078376472610),(775,14794739135668052885538),(776,720662262109593742),(777,3187043),(778,8855364982674320793692),(779,10884029392041627942946),(780,103375628089504463476916294),(781,12064621012759039246370),(782,3186987),(783,616566985867709923647262515232),(785,8633778846318163615771),(786,14698602643),(787,576527280341049392),(788,11807033183453174956064),(789,32342123337929554938683406),(790,3547439),(791,1396182408629731366),(792,14315123807345938333762),(793,995415378242396298),(794,129207784521866),(795,109411956121223638827786285),(796,4722830383871055749134),(797,3547447),(798,1035907082286850064),(799,11806479189566281744401),(800,1035951066040360999),(801,1080927140004159539),(802,3514715),(803,576493741612089370),(804,9335169524304802873450),(805,1035908187906162790),(807,1080987062314082351),(811,3547457),(812,1139547611231772898),(813,4722848418613416312911),(814,14647165200672710262850),(815,1657393389933232205),(816,3318099),(817,14942313105852063088706),(818,15052993570294320398402),(819,227054990278678),(821,1080944184179867760),(823,702641815480746012),(824,129207314849999),(825,12212194965348715659298),(826,38688541083473598684069905),(827,16175079639),(829,4722884447410435317786),(830,1085466478122246202),(831,3514703),(832,111838699131638170830815314),(833,1139543761732993239),(834,1116972981198831736),(835,136349105987600),(836,9335169527061703000269),(837,1008905284121591937),(838,96723215802819613026541600),(839,1950129011422593056),(841,1657395039200706607),(842,3416411),(843,1042418960044743255793500348454),(844,16980541676),(845,8117288054694178070667),(846,16711778457),(847,1053922586415644778),(849,129207314841803),(850,12765628834750780792858),(852,8707921672962785788108),(853,1441220604195176496),(855,13577817060874451296359),(858,139102919409821),(859,9298276039463033012434),(860,1950089428668301334),(861,94902890714777104454901799),(862,134156727967970),(864,297137346941367964621597106216),(866,1666456664482406450),(867,3416427),(869,3481963),(870,2974031),(874,549957784193497929607120731413282958934050),(875,68725987041312),(877,129207784546474),(879,34156139337732942140399648),(880,921139219441970303187357958226),(881,139104933028044),(882,1080990361922691111),(883,104576695564622343550132250),(884,3416435),(885,3449203),(886,34155733486838173957218329),(888,113813011087511),(892,9335174029561348980940),(894,1080987066341130273),(895,1139547610761879756),(896,16711950543),(898,70376865202232),(899,139104396075196),(900,12655605966224876830752),(902,563016481593065532),(903,9298140877039728304144),(904,3473536),(905,76473524289237686672859340),(906,2535581007851665260734022372622370),(907,15200693646216236204092),(908,1139544312226996437),(909,1139544312227045589),(910,120410080518298),(911,1950089428668399638),(915,103375185313601849316196424),(916,1504255607157899278),(920,9335174031206992150696),(932,684627416971264024),(949,68722698223645),(950,1139544312226742453),(955,193521630584864),(956,68727597850680),(965,13761568335255637671942),(966,139104597410017),(968,80273610948662),(970,80273610948666),(972,927821796849270862),(973,576491542320398358),(974,1058469622188712090),(975,1396172513092231218),(976,981864992377716826),(978,1008886590141939808),(980,12322906983029065572431),(982,14832853149),(984,576491541783379985),(985,129206375235754),(986,68727060914224),(988,133605831188693),(990,1134987379708313724),(992,235851083202582),(994,4722911466257004249113),(995,123159664664662),(996,31133049944360137064308750),(997,70376865300536),(998,1008926723457204320),(999,2535600817311215543840439949131810),(1000,12765583798204147130397),(1001,9150679567226556440774),(1002,9335174030111239004305),(1003,16711868620),(1004,931005871208139946035394707552),(1008,9187564043226314358990),(1020,3440768),(1036,3121280),(1038,11142099159290017587238),(1048,1139544311153205436),(1049,206716776947813),(1051,76472675437228434505547921),(1052,55617266144289887205113992),(1054,4722848400468722704410),(1055,3408000),(1056,3506304),(1093,60486364449180741083376461566812971040),(1094,9335169526511544565974),(1095,14020088512500852293692),(1096,196819561537571),(1097,576493191252230170),(1098,76472675473257231524511897),(1099,138548934582331),(1100,9150621011627119288416),(1101,827016490278240978391219650574),(1102,3449209),(1103,3088705),(1104,8590729248),(1105,1094503917638443206),(1106,136355146301483),(1107,9298240006267967611082),(1108,68723436568618),(1109,3088695),(1110,4722884455657577693222),(1111,576524531696156754),(1112,576493191117930525),(1113,38690090808164962095530022),(1114,3481959),(1115,66528239034471),(1116,16617195862012337906097615151594356742),(1117,15089945614031377539106),(1118,1117024664487215302),(1119,1736907),(1120,12323478996806590185486),(1121,14228775057),(1122,129758144512043),(1123,11142297321521979711530),(1124,2515288693821595256373964144181282),(1125,37783101309046414865981457),(1126,1441214006924009504),(1127,8855419025868775497821),(1128,66524144861216),(1129,1080949679992578107),(1130,8120967200),(1131,116562125701262),(1132,11142315338119512449038),(1133,11806492700365767835677),(1134,1139547611366039759),(1135,9335174032310195151051),(1136,132506722082992),(1137,1941716),(1138,16174973135),(1139,1139547611231772903),(1140,139104596893867),(1141,5608490317826732245016),(1142,1728715),(1143,28455182449),(1144,1139547611231568050),(1145,34760602292582301121044559),(1146,3514721),(1147,2892097),(1148,3481935),(1149,1139544862318362829),(1150,3416379),(1151,15033442362),(1152,544997681010171936),(1153,123159933100122),(1154,1089970077414260850),(1155,86322065752122),(1156,563012083009732650),(1157,16980386013),(1158,15101305051),(1159,70372771102752),(1160,15101231311),(1161,15101190297),(1162,1139531116141191322),(1163,14430077081),(1164,576514084724539421),(1165,1040455773166624934),(1166,3481903),(1167,4722884429816101527578),(1168,576487143736950822),(1169,1094503917571063974),(1170,1094503917638443174),(1171,995415378779332754),(1172,1135030266030686301),(1173,116009685147786),(1174,1139543212648366256),(1175,53330273763357),(1176,2629943),(1177,37783396502000237560561704),(1178,1585335794821423189),(1179,1139534415481438418),(1180,3449175),(1181,12765664862997775466522),(1182,1139539913106604205),(1183,11806492736649853075488),(1184,193138594659002634868287946758),(1185,85771571437601),(1186,16980353243),(1187,1094495670428213395),(1188,3416445),(1189,136354475016249),(1190,123705326420022),(1191,1878064824006098994),(1192,1139547611231699122),(1193,1094504467595583658),(1194,3383631),(1195,16175079636),(1196,136353804197974),(1197,623996742129952887596410413112),(1198,963137300016976988774896648198),(1199,136355549806721),(1200,16644833409),(1201,9298276038914215903288),(1202,576529478289981469),(1203,126454307012669),(1204,133051376877629),(1205,76171182131347190535807180),(1206,13208413754460270542886),(1207,4722875446808652677152),(1208,3481969),(1209,925745),(1210,9335151511563211866284),(1211,129206173802669),(1212,138554573168812),(1213,108202698242195238399959087),(1214,11585037196439035699226),(1215,11806492698715896414225),(1216,1008920122427318319),(1217,120410080493651),(1218,73450730012249808406995078),(1219,3383667),(1220,66496823744058005491163275),(1221,138554371817644),(1222,9298244509318241452204),(1223,1035947767102824487),(1224,8634062630277010899082),(1225,1441220604195110944),(1226,2150183023526277184971203076702218),(1227,1121529913046376658),(1228,130307229147339),(1229,11437499272096421175334),(1230,183631797149710),(1231,96722994306774493017931801),(1232,1693419987324903479),(1233,720662262378037388),(1234,1139539913509396685),(1235,78620316352528),(1236,11142315338119445266446),(1237,1117021357562339383),(1238,136353266909241),(1239,1139547611231781052),(1240,1116991675178483769),(1241,13651153631026661179442),(1242,15101231249),(1243,8929237521313825169455),(1244,136349642858551),(1245,589390329183402363656569190938310137233422),(1246,1139514620849135674),(1247,16980476117),(1248,16980476092),(1249,1139544861982433437),(1250,123159598186640),(1251,911198831170329092483483123760),(1252,1139540462795194525),(1253,86322065752118),(1254,111829881506892948957519927),(1255,13208332681418425950255),(1256,1121528814205984944),(1257,1058466322848465038),(1258,1139531660124422176),(1259,136355885498548),(1260,1139544862318485692),(1261,11806492734450561318944),(1262,1139547610761887925),(1263,13872528070709923864632),(1264,1139543212648317098),(1265,9298212975316300472413),(1266,139102985822269),(1267,1139544862318485724),(1268,1139531660124225561),(1269,13651108582383788974135),(1270,139102919475402),(1271,202317723697199),(1272,139102986403957),(1273,616567893005287454575135703169),(1274,139104060407989),(1275,11585073225236054728730),(1276,623988277693590458920372224148),(1277,16107823233),(1278,1139544860908757149),(1279,122407096840672632358789126),(1280,13355929156955920621615),(1281,136355616776321),(1282,108203104088588605979025455),(1283,139102985756733),(1284,1117024664487215277),(1285,8043744303020015993031),(1286,931005871798895127404382470200),(1287,15053101674829869383732),(1288,626471413208890032881357258924),(1289,9298280541963685781730),(1290,1139539913106628796),(1291,16107307057),(1292,131951059410991),(1293,123709756252314),(1294,14020088508102268911676),(1295,113813011087495),(1296,15101255884),(1297,2072764),(1298,1657393389933256752),(1299,3449191),(1300,1040449725315760270),(1301,84122774093878),(1302,1089992070801309908),(1303,1810636),(1304,221),(1305,2072637),(1306,120410617782426),(1307,2007244),(1308,14631461015),(1309,16107962497),(1310,14698561690),(1311,14430101633),(1312,14832787659),(1313,14698496154),(1314,1117021358501781547),(1315,1914089222441615402),(1316,16644055098),(1317,2028404386284037923462673126735878),(1318,136355683246194),(1319,126458870636646),(1320,133057014145138),(1321,7748434220419281494070),(1322,128657893892202),(1323,1139540462862180509),(1324,133055940403314),(1325,15033442358),(1326,136355146375274),(1328,1139547061408858332),(1329,2535600816102142132265419658395682),(1331,120406858768467),(1333,13208386729564038815782),(1335,129207314800794),(1336,9150666051479267508358),(1337,921139219441970303187357696050),(1338,119860593516682),(1339,1080992560945946667),(1340,4125806661722910743014263376384913609589063714),(1341,133605831123122),(1342,1094498968963555482),(1343,1139544861244612796),(1344,8855364976073895190575),(1345,12322888965331752706122),(1346,9298276032309361516649),(1348,129758144512172),(1349,1080947480969617441),(1350,563003285842837578),(1351,2028466290842674116885172300431366),(1352,1099011915513651410),(1353,139104597278893),(1354,8634067138824709456076),(1356,1139539913106366621),(1358,136905372655823),(1359,138542559223862),(1360,2028466291749516060052333485178886),(1361,15101165721),(1362,16711950540),(1364,1040449725517127830),(1365,8855473044873370263623),(1367,1139539913509298381),(1369,1121528813870399656),(1370,1657395039200706577),(1371,12685041810),(1374,1139544862251368668),(1376,97318256050320),(1377,9335151511563212128460),(1378,9150639029324163661929),(1379,3514711),(1380,15089999657227509891106),(1381,139104396075212),(1382,119861130453138),(1383,8043708236831480209423),(1386,1116991675178483832),(1387,103372086810108647520862230),(1388,1117024664486985827),(1389,1044962122311319758),(1391,1914089222441812010),(1392,1139547611231781084),(1393,13355924648408021327914),(1394,13651113095330339184727),(1397,1116961434917298230),(1400,127000640020519),(1401,1044943976342011962),(1402,1139547611231649997),(1403,120960976576539),(1404,1094498419207758029),(1405,133055538421906),(1406,1139543212648317100),(1407,1044962120431968425),(1408,62476251402708055010567875212901515298),(1410,2028466291749552967052931537059858),(1411,1135035757279698987),(1412,2271889873848535090615370251567138),(1414,11437499272096421175318),(1415,113813011087375),(1416,9150666051479267893455),(1417,114852675792881974466011165),(1418,1040455773099507846),(1421,129758144315435),(1422,544757697290793403921059741836),(1423,76171477315286115515269330),(1424,684615866930929688),(1425,968387729405624455),(1426,16980353181),(1427,1666456664415027250),(1428,1040449725651345550),(1429,1094504467595583690),(1430,1504258906229694478),(1431,1139544311555875029),(1432,1053941280395296874),(1433,14315123789751940145186),(1434,15101304989),(1435,11806492700365566509081),(1436,14905419600110645796898),(1437,98967590600758),(1438,16309305557),(1439,133606435250389),(1440,8486430074260350001227),(1441,120960977551507),(1442,16712081633),(1444,71032730812578762820239498),(1445,133606435250380),(1446,123159731503161),(1447,139102919475354),(1448,1058466873409659027),(1450,1950085030084952078),(1451,123159128400016),(1452,8670987639219748421766),(1453,1035941169227751463),(1455,8265109701964690702432),(1456,98416425255046),(1457,8486470663288824971398),(1458,1139547611231748280),(1459,1094498968963571858),(1460,3367548648892260790728930442054176270729756678),(1461,8265123242997524987979),(1462,981902926401323098),(1463,127008761233542),(1464,981868288160776225),(1465,8929151952371149299727),(1466,76171255918323485374070989),(1468,11806492700365230940177),(1469,128646484713515),(1470,1008905284121591904),(1472,1117019159478525991),(1473,133605361377434),(1475,435805674616520401644369838214),(1476,11806492730052850343968),(1477,11437247068317056942099),(1478,9150512881256066572303),(1479,1540364127829712963),(1480,91282533492991351870316558),(1481,96723363782084074471358512),(1482,131953811923116),(1483,16644964481),(1484,109412398870107956040917039),(1485,12081062027),(1486,136355885269144),(1488,9297843626821280489496),(1489,16175079577),(1490,747805852612901954708832616486),(1491,1121530463808970936),(1493,8486484144393913065499),(1494,1085496717511073962),(1495,15100747921),(1496,8966135553199758000274),(1499,15101255825),(1500,224307486441571),(1501,9150566911255912357917),(1502,83569393745953),(1504,1139547611231649980),(1505,11843327642267988451354),(1506,1139544310817661106),(1508,11806479219253901197359),(1509,136903090446481),(1510,1139531116342124698),(1511,136905372147857),(1512,203417369329699),(1513,9335169527061703123170),(1514,1139543212648317117),(1515,133605830647955),(1517,5756041752418271895585),(1518,1139544860908748956),(1519,8929282597998270988423),(1521,1139544861915750605),(1524,15101255887),(1526,13577380161132188991535),(1527,1670861853187981326),(1528,1139544312092827855),(1529,93700606493183583889801263),(1530,138542559215645),(1534,11437526324480443850790),(1535,8966171583096624423118),(1538,932333094131908747),(1539,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27cc243812d1565 0xcc1af8acb1462 0x4b647283b10776 0x297e0198517137d) (w 0x3fc0b1801d0f15 0x118c5c786e101fa 0x1bac146819d085a 0x1b3c36485e71272)) (q (w 0x166447f84db036e 0x11e43e383830066 0xa365278a5514b2 0x132c29789f50d15) (w 0xa32265c0330b2e 0x14cc27880130522 0x161c123868b034a 0x297c26585950b5e))) (q (q (w 0x2b2c51882cb1206 0x23941dd83a906be 0xcc51f8363025a 0x4b4241854d1406) (w 0x239456583bb0762 0xcc501836306be 0x674311412d93f6 0xb2e2e58804851b)) (q (w 0x212a146c28d1091 0x172c3b044cb8b96 0x16562e5883a89b7 0x188e09685cd1041) (w 0x188c03685cd0e69 0x6ac5f785408d93 0x295457e84eb08ee 0xaac35a89030c56)))) (q (q (q (w 0x27042d581dd0aae 0x2d5c52d88ff0442 0x27740fb8623025a 0x28ec2988ae114b2) (w 0x1b3e518803312c2 0x1b3c108820f0d15 0x2584019853113ba 0x240a298ca311476)) (q (w 0x1f545278a590bd2 0x258401989d115c2 0x293a2f4c6231476 0xfc447f468b8fc2) (w 0xc141a686790d8e 0x2b2c52a86231206 0x17a4278803306da 0x25840b383db0f8e))) (q (q (w 0x2a5451d8a310a62 0x59c1b683b11596 0x28c451d812d0066 0x179c4be88fe8bd3) (w 0x155c23c853f0dde 0x29541bd80f90522 0x104452189c10b56 0xdcc19c8b570866)) (q (w 0x4b44e281bd14b2 0x19e64b080331476 0x6dc1a686cd09bd 0x2f5452a8479060a) (w 0x188c51d803311fe 0x121433c89030b62 0xce452c89d1149e 0x17a44e28373037a))))) (q (q (q (q (w 0x258409680330a62 0x1a2a0deca311476 0x1f1c31184f111e6 0x2a544818a5507b6) (w 0x4b4518836d1596 0xec41dd854d14b2 0xcc4b08a3b02ce 0x28ec0198167137e)) (q (w 0x14c44f984868a63 0xdb41dd83b11596 0xcc0de86c902ce 0x4c5188a3b12c2) (w 0x6f45528a5c837b 0x4b455284b48a63 0x2d1452644b5837a 0x171c55288728bd3))) (q (q (w 0x14bc4798adb037a 0x12d44ac812d09e2 0xda40198acb0a62 0x2a5428d8a61037a) (w 0xf641f28acb090e 0xda4239812d0066 0x6f2297c1bd0bd2 0xec429745e992ae)) (q (w 0xc3c524452f8bd2 0x85c59e847709b2 0x146c14883050aa2 0x14c454a85af09e2) (w 0x2b2c1dd83b10e36 0x12d42978b4512ae 0xcc23983690026 0x1d02187c1bd025a)))) (q (q (q (w 0x114434444b591a2 0x33c2e587ec8a37 0xf7c2ca83eb09b6 0x14be18781bd172e) (w 0xc3c00981b70595 0x286424c873c8597 0x18b416585cb136a 0xe0c29783c90d22)) (q (w 0x2e5c1f283df0b2a 0xb2e00981bd061e 0xade15b82670fd9 0xb54019845115e9) (w 0xc3c0de8b9707ca 0xc3c1658a510a5f 0x11441ef8a2c8597 0xc3c5cb83e505aa))) (q (q (w 0xb2c2658033037a 0x20a2165c52f061e 0xada096c12d0b96 0xade2e586910cae) (w 0x10b4297c0cf0fd9 0x26d450b8c07056e 0x294424982910996 0x21dc2878ae10b62)) (q (w 0x136c1ef85950b96 0xf9416a845107d6 0xb2c01981bd172e 0x4a019c30f025a) (w 0x20409c412d8312 0x13ac06f81c2837b 0xade28b8a5681bf 0x1f6a165c51d0611)))))) (q (q (q (q (q (w 0xc265c888010c72 0xf32187c9450b5d 0x236c3bd44938706 0x1ec2265c0330ffa) (w 0x75c2d844db828e 0x14c628b89e1066e 0x73a2cac9710e21 0x2b1c1e641cf8856)) (q (w 0x17a64a7883e8857 0x101a311c68f0b71 0x291c388440785fe 0x1a2e211846c8cf3) (w 0x268a347c3050699 0x2e409046c9810e 0x91e123824a8d9b 0x8560bd817d0429))) (q (q (w 0x1c5a125c6cb0e21 0x16f627985bd0a3a 0x8a2367c5751585 0x15f44ba46e1812a) (w 0x66458446ef82fa 0x1e2e12784c28e2f 0x19e23e3c67f1081 0x20642d34679860a)) (q (w 0x1f564858a608b4f 0x1fc42e189df0fd1 0x1ea63e387a89033 0x243a479c5bf12c9) (w 0xbfc58d48ff8066 0xb7c3e088409207 0x169e14c85a68f83 0x16da2d0c5590b41)))) (q (q (q (w 0xaf415d82050412 0x82655083c6840b 0x2022125c24b09bd 0x145c26745b784d2) (w 0x88444944cf82f2 0x256610081ee929f 0x24c65868931127d 0x216a4b0c0331241)) (q (w 0x7fc39f89b711aa 0x1fbc009846511a2 0x1cfc5a288848e7f 0x168c1d7856891ab) (w 0x147438582990b4e 0xcc23288a08ad3 0x216a46ac8d510b6 0xcc5d789659142))) (q (q (w 0x99c165497d88ca 0x1fbc232897d0ec6 0x235443f82010066 0x178c4f7497d8026) (w 0x1a743b1899f0bc7 0x22143f784f10a1e 0x21fc1c488870e7e 0x4c403846511aa)) (q (w 0x1d8c376885a933f 0x2592376c69d154a 0x1fbc20e86ed08a2 0x221c39f88850066) (w 0x119446a887f0712 0xd72376c013100e 0x194c4aa8971133a 0x25f45c48b730c9a))))) (q (q (q (q (w 0x16ac2d885930522 0x2214019899f0dda 0x21fc1c488870e7e 0x4c403846511aa) (w 0x75c273435d8686 0xbc41546538b62 0x221c39f888506ba 0x119446a887f0712)) (q (w 0x16c2017c013100e 0x3e4092890503ce 0xa3c0a884c9164a 0x93c3778763094a) (w 0xa442f382670302 0x16e416589210f0a 0x21e40db88b10be2 0xcc3f7802f090e))) (q (q (w 0x221c100873f110a 0x119446a887f0712 0x2482017c013100e 0x79e4038879036e) (w 0x99c50a869d0ec5 0x22142f882cb0522 0x11941c488870e7e 0x21c40c481e7100e)) (q (w 0x21fc10087ef005e 0xa3e009803311aa 0x112c27784071099 0x25a432281ab050a) (w 0x10742f888411242 0x21c40c481e7051e 0x804443802f090a 0xcc46a887f0712)))) (q (q (q (w 0x119400987ef100e 0x79e2f18b88805f 0x131a147c2010a59 0xf9c21e435d83ee) (w 0x22e046808a880f 0xf22046c6e30b2d 0x1fe449c83fd14ce 0x131e1008a2488cb)) (q (w 0x124a2f1c36b1549 0xcc43d9449385be 0x16e02d87808ddb 0x2fb239fc0331081) (w 0xffe019885907fe 0x2e1a3b1c2011105 0x9f202fc00300be 0x59c2b88ba707d2))) (q (q (w 0x1f7a13ec17902fa 0x255c1f747859222 0xf2a1f7cba70776 0x15ec18747b3819e) (w 0x1fbe1c68b4e861f 0x201e1dd86831459 0x1532415c20114ed 0xb4c389484d8ade)) (q (w 0x216e22386888e27 0x2e22438c5c1127d 0x54c34d45cb8b96 0x16fe2df868a8d37) (w 0xcba19ac33d0669 0x5e402f432f8b92 0x1a2e4d28b7480bf 0x6fa43cc5c912dd))))))) (q (q (q (q (q (q (w 0x122c38b41bf82c2 0x79e2e681e68e2f 0x101a43fc5c11261 0x170c313440787d6) (w 0x7360e6888a8c4f 0x256a30ac0330c29 0x171c34b40a5814a 0x1a5e0a289188b8f)) (q (w 0x14e215ec0330579 0x5f406645398b86 0x16862dd85a0819b 0x22822d3c5c10b4d) (w 0x11cc34145bb8b92 0x2962c380a48b83 0x262a2e4c5cd0d2d 0x26ba13ec9d104fa))) (q (q (w 0x1c5a341c5af067a 0x125c174469783f2 0x125e17988bc85d3 0x221606183151651) (w 0x10fc3ea8999082d 0x221e07d877a8fab 0x2a52445c36f0e85 0x255c1b483b11596)) (q (w 0x22c6036873c9143 0xc8245ec3050ff5 0x2ef43fe48d58662 0x24c629086a8920b) (w 0x48a49fc50b05b9 0x9b43e5495593f2 0x25965cd81c292b7 0x216442e88990fb1)))) (q (q (q (w 0x16dc3ed47d992be 0x1fb413488808b6f 0x25a62dd888092bf 0x25be5e081e515c1) (w 0x20ba4bec26910e1 0x2fd43b8498b8846 0x15dc4fe4897912e 0x262e4c5881e8aef)) (q (w 0x106a4ccc2df078d 0x13ba24ac417092a 0x20a20edc4e503b6 0x50c39a499f9556) (w 0x62a4a1c9430ef6 0x15cc35e418b863e 0x285c48749b783b6 0x10c0e481be921f))) (q (q (w 0x16c20dfc28b0512 0x72659282d50a2a 0x1f222f2c5e513ed 0x21ea101c06d0406) (w 0x196a4edc7eb13b6 0xcc41f49dd8066 0x19ee019867a93bf 0x89a3bac2970ee9)) (q (w 0x279418649f3836e 0xc3637488fd13ee 0x21724b4c96910b9 0x5143b28741175e) (w 0x89a4f2c13f0286 0x1d024fcc0fb052e 0x26124fdc85d029a 0x54c3a04985800a))))) (q (q (q (q (w 0x20742eb4a038f0e 0x207613082651666 0x28960da806f0785 0x194a516c0d11715) (w 0xce44e846538a22 0x28fe16988e49477 0x2f5a338c67111c9 0x26e40dd4a478902)) (q (w 0x115c41841bb8eca 0x2926219893e9063 0x2484326824f0d55 0xa640db851d09f2) (w 0x22a41278920949b 0x293e28e864d0d56 0x29463a281450eb1 0x29440a5813f0ef5))) (q (q (w 0x200c23c880094ab 0x29660db88c694af 0xd4252dc85b1595 0xcc3e34a5d8cfe) (w 0x146252fc2df069e 0xf0c3fc84d7144e 0x1f1e16f87c706a2 0x4ac4e8819f1565)) (q (w 0x1acc0c787048257 0x1c4445a849b08fa 0x191c1a48226831f 0x1a745528562833f) (w 0x158e211847e8693 0x299603b80db0271 0x17406082490249 0x165429640c18012)))) (q (q (q (w 0x74c339830a8b2b 0x20d2185c48d065a 0x1224422886715ca 0x15bc3414673891e) (w 0x20d618886348d07 0x1ff442c838910bd 0x299e454888290cf 0x1cd2534cac70791)) (q (w 0x25dc2334a6d8f62 0x21e6100887888cf 0x1dda4bbc2010595 0x8cc36a48f791ee) (w 0x41c03a81388467 0x2dbc1ea81b2950f 0xe740708aa8952b 0x2ca403f807d02da))) (q (q (w 0x2a1e0a98a86952f 0x154425080a707ad 0x22ba250c5930a9a 0x2a3c358855f08f6) (w 0x153618383050bb6 0x5840b28ae30f55 0x22ec37b85688abf 0x21ec4b987b48ad3)) (q (w 0x113c0308a108d63 0x1861b589b5146e 0x113e0fe82730595 0xd2a4b9c26d04b5) (w 0x10744ea43f787ee 0x69e0d38afe9423 0x1512547c54b0559 0x173c32e821d0702)))))) (q (q (q (q (q (w 0x141c17386d10da6 0x640e881990a4a 0x7d449082fb0082 0x22d42dc862d14d6) (w 0xcb441f86e90e22 0x22da10ec4790496 0x1d4a1c0c43d1742 0x1aba283c3d91222)) (q (w 0x1d340c485c70dba 0x28840098765095e 0xba2e3c75d07be 0xf642e387650702) (w 0x1d821c0c3df0eba 0xf641c085c792ae 0xbc590870c8703 0xcf43b38745059e))) (q (q (w 0x10744858b35121a 0xdfc3098680859f 0x15640e98a630bae 0x109c5648664867b) (w 0x1d1c11c833d0b42 0x1fe4375875b0ea2 0xcf625d819b0b86 0x13fc53186630465)) (q (w 0xcf42d285a3084e 0x15643ad87510e8e 0x1fe4375851d0e16 0x8ce25d819b0b86) (w 0xdec1e78ad90a7d 0x162c119875704aa 0x14743fc86fb0dd6 0xca401785590ef2)))) (q (q (q (w 0xe0424884d31442 0x1d841ef87650b86 0xf3c58f42338cee 0xf7c2cc82330fa6) (w 0x8ce33b838107b2 0x13944a98653062d 0x1d9c21e850f0902 0xe0416783d90466)) (q (w 0xf7c3b285070686 0xe6416d42339442 0xb6e2de85c6859f 0x155c2ac82cf005d) (w 0xf7c3b283d905b6 0x16e42f3890d0e9e 0x1d3c14c82330ebe 0x1f541cc8b4e859f))) (q (q (w 0x27cc00942db87be 0x1d8455a8720862f 0x16c42788515176e 0x147436c83170522) (w 0x8cc3a7875f1442 0x1d9c16d80f9121a 0x2752167c033059e 0xae216dc7650ada)) (q (w 0x1c8414880830ada 0xb6c4da8a23069a 0x16e4388865711f2 0x1d5c18283d907be) (w 0x8cc3af8507059e 0x1c32041c0331216 0x232c009429d853a 0x19dc3b08bb70e42))))) (q (q (q (q (w 0x1d7c3a780830ece 0x2b0a041c5070466 0x10cc5a54233876a 0x248c01742cf8902) (w 0x1314147876085b7 0x12a425689a10eca 0x1b6437d875d051f 0xa3a18bc51d0f82)) (q (w 0xacc490428f8b9a 0x1084318433d844e 0xfdc235437f883e 0xfde39f88f50703) (w 0x173439f867f05be 0xb5c1c0441f8eb2 0x10861bd80e307ae 0x97440e809d0b9d))) (q (q (w 0x3140c48a2504b6 0x1d1c5b189050e9a 0xd0c1bd875b0ea2 0x16e431d862d0922) (w 0x1d5421087590b9a 0x1cfc47a867f083e 0xd3a04ec7590b9a 0x19fc04e807105c6)) (q (w 0x1a6a04ec74b0e7e 0xef406042e38182 0x30651881070d36 0x107e09d82c114a2) (w 0xd4415984010c8d 0x1cfc2dc867f1376 0x120431a44018442 0xd4417f83050ebe)))) (q (q (q (w 0x1004017873f0cfe 0x244082813900ce 0xf5c16b82f30e92 0x1d2c3a6841f0352) (w 0x1d6c3a88747120a 0x4ec3ac8a510b9a 0x100604e875d06f6 0xfda20fc0e5150d)) (q (w 0xfde2e688410cfe 0xad440e895d1241 0xf14147818104b6 0x1d2c1fb82d705c2) (w 0x1d6c3a88747120a 0x18b404e875d070a 0x1bec36c85b90c76 0x17343aa874d0a3a))) (q (q (w 0x89a04ec7590802 0x6d407f89bb0566 0xdfc23542e180de 0xf1c00e82d90b9e) (w 0xb843508ac70792 0x17342dc851d1082 0x1c1c347875e85c3 0x16e44dd82010ec2)) (q (w 0x17343ad87510e8e 0xe16341802e86ff 0x19c420867f06fd 0x24417088eb0272) (w 0x1d6c3a887470e92 0x1d521bfc5cd0276 0x6a40148027062e 0xdfc03b8139018a)))))))) (q (q (q (q (q (q (q (w 0x4ec3a5874d0b9a 0x17459281248053 0x1d82014c13b0052 0x1d2c278850913de) (w 0x1024182875f0b62 0x15e436c8645083a 0x3e42e6851d1082 0x8842f440298052)) (q (w 0x2b842d5802f0aae 0x27bc15c84f10ada 0x1b642dc86570402 0x16aa18bc5cd0a3a) (w 0xfc43af437f946e 0xdb41bf84f10a12 0x1b2c3a683170ec2 0xa4459285cd0e22))) (q (q (w 0x27448280290e96 0xa6160875914a2 0x8040fc81fd0a05 0x13ac0d58a4f025e) (w 0xbfc180875f09e2 0x2a3432d85a70bce 0x108c2e687470b72 0xa43b389050e96)) (q (w 0xa63ac874d013a 0xb5c17689cf0eb9 0xf5c06081a8813b 0xe3c59e8477013a) (w 0x1d7a180c74b0e9a 0x1d74242847909ca 0xbc176809d06a6 0x231c462875e813b)))) (q (q (q (w 0xbb62cd875d14b2 0x121418e81a905dd 0x2741ad82ed090e 0x165434984ad09e2) (w 0xc041b387610402 0x16e4316874d1186 0x1c4445a851d0db2 0x1b3a04ec07b0e96)) (q (w 0x1d845cc8767164a 0x120416a875f06ce 0x6d44a042ed88ee 0x1d8410089590c72) (w 0x28b424f82e506ce 0xbc176875d0312 0x1d443a38477139a 0x16e431d862d0ea6))) (q (q (w 0x1bac38886cb116a 0xba176c74b0ff2 0x13c434943018cb2 0x29640d5875f09ce) (w 0x6242e6820112b2 0x139403443178e9a 0x128c0c0835312b2 0x1a4c25684f1094a)) (q (w 0x80418b875d0b2a 0x1d5417683670ec2 0x24143a58361013a 0x16e4316874d029a) (w 0xa43a9851d0db2 0x173409d82c114a2 0x8cc46140298eb2 0x13cc3b3844b179a))))) (q (q (q (q (w 0x1a6537875f0a46 0x137403483670ec1 0x6dc17f87110d96 0x1d7c5218361120a) (w 0x4243a585cd14de 0x1d6452880290eae 0xa3c3ae40698582 0x24ac1e682d705be)) (q (w 0x276062875306f6 0x2b1c04e87ad0829 0x147442086d90df6 0x1d34084874b0b9a) (w 0x88435d899a813b 0xbc3d689468467 0x26ec15982b50466 0x19c03b87490122))) (q (q (w 0x27431d85e70272 0x1d6c3a887470b72 0x1d34084874b0b9a 0xa43ab89050276) (w 0x1d645288755083e 0x1d22034c0690582 0x28f409c839b00ee 0x884454409d8352)) (q (w 0x112c01781ab0ece 0x6340c5831f00ae 0x1d8401c898c8317 0x7dc100805f011e) (w 0x1d7c0018767149a 0x112c3f782e28073 0x1d402e818b0072 0x1d2c0348905013a)))) (q (q (q (w 0x1d3401487570212 0x4ec16085cd14a2 0x2bdc2f440398eb2 0x1d82034c221129e) (w 0x1714238409d8a5e 0x1d640678ad68317 0x10fc1b188a0831b 0xbb62aa802e851f)) (q (w 0xba18bc3830805 0x292c1444137826e 0x11dc29e82ec86ff 0x1bac53c439b86f6) (w 0xc3620e830c879b 0x2b821fbc8f1005d 0x10b406544019462 0x2614017441f87be))) (q (q (w 0x14b415a87048843 0xcc28e86d90976 0x9d438a82628947 0x22ec01982b904e2) (w 0x53400742638cca 0x200c3da880484eb 0xcc2fd44ff9016 0x14be01985948a0f)) (q (w 0x14f60ef81dd1639 0xd3229fcac510ed 0x9840df4555960a 0x1cb20cbc1970442) (w 0x1b45ad41bf80da 0x22c441445958c7a 0x170e4a9802e8b43 0xba1ccc399005d)))))) (q (q (q (q (q (w 0x15cc017422b8456 0x153e2a7802e8ae7 0xba2a8c551005d 0x120401745538aa6) (w 0x160629a85808903 0x121a2c1c5350b05 0x151c01744878a6a 0xafe01982be8a8f)) (q (w 0x11c215cc0330571 0xcc23644718066 0x15be2b7802e88db 0x163a2bac575005d) (w 0xcc2c8458f8066 0x162e019858a8b23 0xba2c6c0330b19 0xe4c017438f871e))) (q (q (w 0xe5e1cb802e8727 0xe921d0c5350741 0xe7c01743a58a6a 0xe761ce802e873f) (w 0x14a2295c0330a55 0xcc2d145298066 0x11ae019846a8b47 0x8ba2d2c0330b49)) (q (w 0x15c4017422f8a6a 0xaee01982ba8ae3 0x1212296c0330a59 0x14d44eb44858a6a) (w 0xff601983fc8b8b 0xba2e3ca7d005d 0xcc3cd45cd8d6e 0x1966570802e8bf7)))) (q (q (q (w 0xba32dc0330f89 0x1c4c017465d8e36 0x1a0657c802e8ccb 0xba341cb1f005d) (w 0x228c0174693965e 0x1476019851c8d5f 0x16e235bc0330f95 0xcc3fc45b98066)) (q (w 0x1b3e01987108d77 0xba368c0331125 0x29ec01746dd8f72 0x1c4638c802e8e1b) (w 0xcaa389cb2b005d 0x14d421e432b8a6a 0x1c6629a8a60887b 0xba344c5350d11))) (q (q (w 0x2cf4017471b8fa6 0x1d1659f802e8e43 0xba3a4c033166d 0x1af4017474b96ce) (w 0x129e253802e8d7b 0xba3a8c03316f1 0x14d41d347559696 0x1d6e01988ac874f)) (q (w 0xba3b2c033115d 0x1614017479b92a2 0x8629a80208b0b 0xba3dcc9af005d) (w 0x6cc01747c596ca 0x191e01986468367 0x13e23e5cb83005d 0x2f0401744f98066))))) (q (q (q (q (w 0x17de2fb802e8fa7 0xba3eacbb1005d 0xcc48c47ef91ce 0x20ce01988328ff3) (w 0x18e241fc03312fd 0xcc11346398066 0x1176019845c844f 0x283233ac0330ce9)) (q (w 0xcc45948418066 0x2286019891e9127 0x258a052c5350149 0x2a4401748a38a6a) (w 0x1c160198704915b 0x1a2a457c0331625 0xcc3d8468b8a6a 0x22c65e2802e8f63))) (q (q (w 0xcd2459c53517a5 0x14d442d43358a6a 0x22ee29a8bde90b7 0xba2e0c5350b81) (w 0xcc1e148c597ae 0x18a601986288787 0x15e2465cbff005d 0xcc0e745798066)) (q (w 0x152401741cf805e 0x33629a80cc8a93 0xb2a28dc5350a35 0xcc4dd42cb8066) (w 0xc26019830891cf 0xba1c5c38b005d 0xcc26d484d909a 0x23ae019894e89b7)))) (q (q (q (w 0x1a3246dc03311b5 0x2494017468d8066 0x816019820491e3 0x92a3e0c0330f81) (w 0xcc33c424b8066 0x1ea601987a88cf3 0xba232c03308c9 0x14d457d427d84fa)) (q (w 0x201e29a8806921b 0x17a2203c535080d 0x265c01745e98066 0x125629a84949233) (w 0xba48fc96f005d 0x15dc01747318e62 0x243e019890e8aef 0x188a490c03313f1))) (q (q (w 0xcc55a46238066 0x20f6019883c9247 0x276a492c03312b5 0x26dc017492b8066) (w 0x251e0198a249283 0x113a418c831005d 0xcc4f9444f8066 0x67e019819e929f)) (q (w 0xba4a8ca47005d 0xcc5364953952e 0x2576019897692b7 0x19ca3e3c0330f8d) (w 0x2a5401746738a6a 0x1536019854c92c7 0x29324b7cbf1005d 0xcc2b449778066))))))) (q (q (q (q (q (q (w 0x25fe29a8a5a8ad3 0x63a250c4a1005d 0xcc10e418f8066 0xb3e167802e843b) (w 0xe0219ec0330679 0xcc03443818066 0x1a629a818c8067 0xba0c6c76d005d)) (q (w 0x234c402402f8802 0x14d65dd885c8803 0x29423b6c2670c45 0x15b416548d38106) (w 0x1b3c23c8ade930b 0x200c3ad8800931b 0x200450287da932f 0x52c01449af9006))) (q (q (w 0x26ee3798a72936f 0x275e40285bb0ff9 0x99c4edc2210bf5 0x27e63b087ed13e7) (w 0x1ada502c2211079 0x28962a88a0d8aae 0x1f92523c0fb0cf5 0x1de4479856d07c2)) (q (w 0x1f8a526c7f10ede 0x17c449087ed10b6 0xb9a527c7db052e 0x113c4c6826f03f2) (w 0x4ac3f48623125e 0xa5c3c785230a2a 0x121c3f583290fb6 0x4c5bd8145149e)))) (q (q (q (w 0x23dc2e5426f8fe6 0xf8c3a6826f0fda 0x1dbc14b8145149e 0x4c5bd87f30fb6) (w 0x20c09f8a4e84df 0x9bc3f283df07c2 0x4c3f9876f16f6 0xb4c1ef843c84df)) (q (w 0xaac0eb86ec887b 0xaae28789f50b62 0xaac227c41d07f9 0x9bc21e87e5028a) (w 0x188a137c7f30ede 0x245c3f2856d028a 0x1dbc14b8a210fae 0x51447942ab8fb6))) (q (q (w 0xaac137876f087b 0x20c09f8a4c91ef 0x23dc3f283df07c2 0x9be3b782ab04de) (w 0x1a8214ec4350539 0x51413b42ab8a3a 0x111c19548f78ede 0x1caa526c2d30626)) (q (w 0x50c3a68a4f975e 0x11c1124a51827e 0x248410286471276 0x1474326829701f6) (w 0x1cac3ed873f0c8a 0x1f9c1f58baf0fe2 0x7452887dd0f1e 0x1cfc5638463085a))))) (q (q (q (q (w 0x23dc3f287e30196 0x45a102c76f04de 0x1d2413980e900b2 0x1f6c14b80fb11b6) (w 0x19343ee878f0fce 0x74528851d0c0a 0x1dbc47b87e508c6 0x10b4102874d0192)) (q (w 0x32c3f1873f158e 0xdbc3f6405984de 0x4c3ed82970be2 0x1f9452880590e56) (w 0xcaa02cc76f11ee 0x1d32074c4110762 0x1c644f483351546 0x1f9421f826f0fe2))) (q (q (w 0x3a208bc05911ee 0x1f9402c843f11da 0x24da102c26f11ee 0x1f9402c820507ca) (w 0x4fc08b420591ee 0xcd4551874d0ede 0x164137843f0e32 0x16610288f70fca)) (q (w 0x1fcc3b7843d0fc9 0x8341b487ec822f 0x26d409f872b0ed6 0xf941f5874d0ede) (w 0x1643f98117154a 0x255c58087ec822f 0x9c444785a3086e 0x1e3c2b683e70546)))) (q (q (q (w 0x1bec385876f0fba 0x1fc43bc8aeb0a3a 0x81602c87f3022e 0x1fcc3b7829d0fb5) (w 0x16608b87f100b2 0x16602c82050fc9 0x2a8c19c83eb0e31 0xb4208bc059166a)) (q (w 0x15342fa8403084e 0x26cc00e809501aa 0x1f9c1c1842d08c6 0x32c07387dd0f1e) (w 0x2b1c551832907c2 0x1aec375873f0c8a 0x12ec45b89130fbe 0x45c3f98aeb0b16))) (q (q (w 0x2e8c3f6851d0df6 0xe9206ac3eb0fe2 0x42420981210146 0xcc419d80d50fc6) (w 0xf8455183e7166a 0x286a051c05902aa 0x21c03240d58212 0x48c09c81e30092)) (q (w 0x287c3ef40658242 0x272c49d82ff1172 0x314064806501f2 0xf1c1e482d7003a) (w 0x1cfc1c18ac70c8a 0xea41ec83bd0196 0x1d343c787e705a6 0x55405180d50fc6)))))) (q (q (q (q (q (w 0x1bb45bd406580b2 0x4c0a386750356 0x45e49c86ba8193 0x3243a641e3885a) (w 0x1f7c4da872b05aa 0x32605180651222 0x2c7412685b5153d 0x1f6c064829108a6)) (q (w 0xb5419d83390146 0x28c402c815500ca 0x50c52787e480b3 0x14e43f44065828a) (w 0x272c36687908147 0x21e043807500ee 0x32604380ef0271 0x326064811b1445))) (q (q (w 0x28ac59d81a501ed 0x4a434d82a70552 0x326043808f0192 0x28ac09c811d1445) (w 0x21e04380c900ba 0x272c41b88951675 0x4ec0438035006e 0x1943b740379462)) (q (w 0x22b40514037806e 0x15b41d886650fda 0xdbc51b80590fe2 0x1f941b585e3136a) (w 0xde01b874d0296 0x1c4c3df806d1181 0x1cfc257867f0fd2 0xce410687e30a5e)))) (q (q (q (w 0x2a8c3f687f10d6a 0xfac1f388bf00b2 0x1d34489894d1746 0x1cac0a681470fca) (w 0x50c3b74065806e 0xde01b872b00ca 0x1932032c7130fd1 0x28e15c80878a3a)) (q (w 0x1dbc0a28a510fc9 0x3be1698a2e8193 0x1e4208eca2b01ed 0x4ec08c80b914ca) (w 0x4ec08e80c900ba 0x28aa08cc0c900ba 0x4ec07b8a310d36 0x77415640f78192))) (q (q (w 0x4ec5188124823b 0xce406f41a58192 0x108c2e882d50fd6 0x41c08487e314ea) (w 0x4743ed8299034a 0x2f446181670fda 0x2ebc3f280f7017e 0x4ec08c808f03ee)) (q (w 0x2f606480370fe6 0x37e03a80770f21 0x32405e80f70172 0x23c0b38b94817b) (w 0x414364813881ef 0x154208cc0f501e6 0x4ec08c41a58156 0x22a102c0bd0192))))) (q (q (q (q (w 0x23c07b8a3103ba 0x4ec169820501be 0x81605e80f50192 0x3dc35b83b114a5) (w 0x9fc08c80df047e 0x4ec102869d0fe2 0x97c06480370fe6 0x8fc52940df817a)) (q (w 0x48c12080b081ef 0xec407b810512aa 0x3d401b87f30772 0xb5406480f30276) (w 0x18c34e87f10d6e 0x2f412f80c901be 0x4e2044c089017b 0x32409d89cb01e2))) (q (q (w 0x22604480bd006a 0x14bc3f584af00c9 0x83419c87f10f6a 0x2a8c1f388bf07d6) (w 0x1f945d187ed00b2 0x1cac01b87f3029a 0x85c2a840658112 0x1f3c4f780128113)) (q (w 0x1c1435b86d9097a 0x1e3c2b684a30a3a 0x19401b87f30fba 0x178c3f8836f0fda) (w 0xdc0a3872a806f 0x1f9201bc0650e9a 0x1943a680370296 0x1bec2b68818806f)))) (q (q (q (w 0x11d400940658a3a 0x2f409b87e2817b 0x1b2c03287550fd6 0x1fb402c87f311de) (w 0x2062032c7db0fbe 0x1d142b682bb113e 0x19441886650522 0xdbc4da83650fda)) (q (w 0x178c5d7836b006e 0xa64311406580b2 0x32603687be817b 0xdc2b687b10f7d) (w 0x230206fc0650e56 0x19fc078c7e90e26 0x3543f1873f14be 0xcc419c87df0192))) (q (q (w 0x2a8c1f080cb1226 0x194395805901be 0x32452f80f081bf 0x1e14065873f0cfe) (w 0xf9438088bf0672 0x19439583df154a 0x16406a87e301be 0x9a4452828880cb)) (q (w 0x3262dc86230bce 0x4a06fc945123d 0xadc4a182910d1a 0x25142d8895702ce) (w 0x16e432b85170e22 0x97c16540df81be 0x3ce127854081e3 0x200c52b8a6b0c46))))))))) (q (q (q (q (q (q (q (q (w 0x1aec3758a271002 0x150c07c841881eb 0x3d207bc2211142 0x59c19880f71286) (w 0x1aec3758557056e 0x27844ab86ff095a 0xa442a581d7090a 0x15ec06f85170b62)) (q (w 0x77429989451526 0x3d628b89450b62 0x188c0a2828f0ff9 0xae207bc7710b6e) (w 0x4c45282690466 0x179c144863b0cae 0x8414885b90442 0x4a08cc0df01ea))) (q (q (w 0x46407b420589f2 0x3d401082a90522 0x37c07a897f01be 0x3d64f2878681bf) (w 0x2a4a07bc2a90041 0x4660be85c51462 0x2702106c0670c71 0x19744ab42258a2e)) (q (w 0x16aa137c517049b 0x250c0b3857501de 0x46411282a904de 0x15d447240ef8a2e) (w 0x9c620e847e8233 0x9ce3b881450ff9 0x22845ea84f90519 0x9cc01784850442)))) (q (q (q (w 0x145c00985b90bce 0xaa42a5829101be 0x8940778b4501de 0xaa428b855a81df) (w 0x9fe0bc8ab2844b 0x1aec1fe893900d1 0x11643eb869d0196 0x1ee411282b7083a)) (q (w 0xaa407780df0a2e 0x202452c887280d3 0x1a603480f6844b 0x1a407bc8310391) (w 0x22d436740698552 0x236a14ec49b051b 0x7fc0f842a38c9a 0x1e2c53942b7836e))) (q (q (w 0x183c2ef86f30d86 0x2702168c26104ca 0x1e4c16886230522 0x71c2cc85230ffe) (w 0x1bac51380ef0a2e 0x7f41a343358d76 0xdae2988aca86cb 0xdac2c38a570669)) (q (w 0xa443114335890a 0x20021f2c0210b6e 0xcd607783e5066a 0x1dfc1f2c2971141) (w 0x140416843e79756 0x5840d5884513c2 0x27dc144826901f6 0x1664291829711b6))))) (q (q (q (q (w 0x88424280ef038e 0x289c2dc85e70cae 0xcd41f386bb0dd6 0x1e02209c0df00d2) (w 0xdac02d441988f2 0x16e28b85ad0aae 0x2784134841905a1 0x16c14881d70c46)) (q (w 0xf9c20987690efa 0x88435d8a270dd6 0x16642918485066a 0x37c03480ef038e) (w 0x12e40fb89d080b7 0x9fa19ac62311fe 0x16b401085570d8a 0x252c265436b8a2e))) (q (q (w 0x16ac226841d07fa 0x1504376855705aa 0x16e432b8477090e 0x132a1f3c6bb0dd6) (w 0x104e2dc86571216 0xff4209890b1295 0x9a42c64413883a 0x22942098a930aae)) (q (w 0x14cc25683e713c2 0x152c0ee81d70512 0x145c110836b0522 0x179c02d806901de) (w 0x1aec375889d0b72 0x152c383848686d7 0x11b43fe43e784fe 0x155c2d5841d1216)))) (q (q (q (w 0x195444e88f50b1a 0x20242db82bb0ca2 0x210a209c533095a 0x3ec4274419910e) (w 0x163444f82ba884f 0x7741b58412886f 0x16c1f380210522 0x10da010c0ef0a2e)) (q (w 0x109c3c3405b84d2 0x16c29a833486d7 0x1a407780df07fa 0x145c2678533095a) (w 0xcd402d885c866b 0x3bc28b8533095a 0x16c518891e80b7 0xefc22d405b8042))) (q (q (w 0x16c403480df0b5a 0x16e28b805b03ba 0x16c2ab85170d31 0x255a010c02104de) (w 0xa442d885ad077e 0xefc22d85170042 0x8414885b10b5a 0x8628b80df00d2)) (q (w 0x6e12c801b04ad 0x2d7a02dc63b0b71 0xacc119406981c2 0xc44da8a5481bf) (w 0x3be5928a55089a 0x77642a81450efd 0x9be3a588c50f95 0x9da044c5570111)))))) (q (q (q (q (q (w 0x16419ac7e5006e 0x66c11c82a480b3 0x23342e5887903a6 0x25c4356865713de) (w 0x23aa0cdc7770d4e 0x53438743bf81fe 0x8be120822e87cf 0xe82209c6eb0d75)) (q (w 0x5343d243b38766 0xa5453c4427801e 0x10042f287d0886f 0x10f640287830fda) (w 0x1f9439a82670f61 0x275a226c2c10eb2 0xe0c22f4453920a 0x118e13482ba88bf))) (q (q (w 0x1e5223ac3830bd1 0x277a23cc10f0222 0x2632267ca1d1292 0x10742da450189e6) (w 0x14d620e846e8a2f 0x4822a1c95d1009 0x1cfa025c04b00a6 0x56c4c4442b8856)) (q (w 0x153650b82bc82b7 0x10222adc48116dd 0xec4488458b8c8a 0x11c433386a08b1b) (w 0x17464ad80128b6b 0x4a205c40b124d 0xd9c2e845e592ba 0x1d6413385e510b2)))) (q (q (q (w 0x32a2e8c58d0fca 0x16d61bd80c50b6a 0x17422f2c2670595 0x10221e8c3d10b6a) (w 0x210c3bd87fd01f6 0x103c23287a48b6b 0x36c0658a390636 0x2a406283d101ba)) (q (w 0x4cc52143d18b1a 0xdec062842a881f 0x1bc41ea80cb05ae 0x88426643d187a2) (w 0x62406287950d76 0x2a400983d1006e 0x1c34461827488cb 0x1e940b68b6107a2))) (q (q (w 0x9d6232858d0152 0x2dbc232c2d70855 0x9d432580c30196 0x2a40b6837b018a) (w 0x31408b83c884eb 0x9d407180cb06f6 0x29041db804a84eb 0xd6c1608a551186)) (q (w 0x4ec2c680e507aa 0x39613a807d07a2 0x191420185f90b69 0xd9c561873f1252) (w 0xbfc18e804b1286 0x119403e813b06b6 0x249c16983b7076a 0x2a41bd80c50746))))) (q (q (q (q (w 0x37406582750b1a 0x103a025c3d101ca 0x12e13a804b0636 0x3961e983dd11ad) (w 0x292213ac62d0b71 0x16545aa431b8a3e 0xcaa1dac9610b72 0x25ca1e8c2d30626)) (q (w 0x111c1a443d3819e 0x23fc1d7823a87ab 0x8ee2de84cf0c46 0x85c1e4837b07ed) (w 0x33c39f85fb158e 0x103e06983ca8807 0x92a266c555069d 0xb241628013036e))) (q (q (w 0xa44383451f8fea 0x27aa2c6c4630aab 0x1dca2cac2c70592 0x171c093881101da) (w 0x8b405080ab0dba 0xc6c2c2881b05aa 0x5f401081d703b2 0x170c0958a890356)) (q (w 0x205c3fa8481058a 0x142c3aa40ab8a3e 0x2ae28f88170156 0x2ac076c4130b29) (w 0xa3424f40ab8fea 0xb0c3e1818903b3 0x2ae05588150592 0x273a2cac57105a9)))) (q (q (q (w 0x2652164c2c90586 0x23e41a545b58396 0x16f616282c30d9e 0x2212076c0ed0fe9) (w 0xb221ecc48107b2 0xf64146c815051a 0x3b42de880d0f86 0x203a1ecc51f102e)) (q (w 0xb0c08b83d9078e 0x2a3440843d9858e 0x12043f781491036 0x1aec51382c9102a) (w 0x20343e182c7058a 0x147c40b80ed0b7a 0xb1c16183c6858b 0xa342408b108587))) (q (q (w 0x205c16282c3101e 0x1f0c28f80ed022e 0x204c2de880d0156 0xc644f640ab87b2) (w 0x23ec3eb40ed8732 0x2ac3ee41178ade 0x120400281b28157 0x12042a4870c851b)) (q (w 0xb541b4871a8587 0x22fa146c28d0586 0xa3435e89410ae2 0xb6c35781a30902) (w 0x12040d941a38ab6 0xb0e48882dc851b 0xb0a162c3cf1415 0xd4c35442c38902))))))) (q (q (q (q (q (q (w 0x120438982c305a6 0x5ec01541a38346 0x68a161c22d0902 0x3aa0d1c74511c6) (w 0x2342075c96b0632 0x22043f6873d029a 0x109415983fc858f 0x81e103820b054a)) (q (w 0x74410081fd05cd 0xb260a5827683a3 0x20fa16ec13f11b5 0x26943aa4353828e) (w 0x1c1442e43698902 0x24fc38d43d99296 0x164c35e44258902 0x1abc1eb8399084a))) (q (q (w 0xc543a287551652 0x282218ac48105e6 0x143c0178a890a62 0x1096240869305aa) (w 0x12041ce87210d05 0x22044be88048a3f 0xb0a298c8830fda 0x29c2161c22d09a2)) (q (w 0x1204161858502f6 0x1d5428583150a3e 0x147c0b480550e26 0x12043aa86db062a) (w 0x2dbc1e781b282f7 0xb0e24083150012 0x8ac0c8817912c9 0xe7425082ed11e2)))) (q (q (q (w 0xc540bd82c302d2 0x109424087550db6 0x172c4af862282f7 0x25720c8c51d0c9a) (w 0x1fa2115c829135a 0x2e0446882c38c4e 0x804367891d03e6 0x80416187f085db)) (q (w 0x25a45d7856c8587 0x1b434382c31202 0xb0e115895d05da 0x2ac038806f0b9d) (w 0x7d4140880485db 0x25411a8b3305da 0x257c12d825711a2 0x1ebc3f686e51102))) (q (q (w 0x178411582c310ca 0x644367891d0d76 0x10960a986108587 0x128610b85570a9d) (w 0xc5401382f305b5 0xb6e2008622804f 0x153218ac10f0f95 0x10060ab81510802)) (q (w 0x43c42c844f0829 0x28d455284d1873e 0x2a92285c39f021e 0x147e1cf810f146a) (w 0x147c42c869d1515 0x142c1cf810f146a 0x10fc37e84d08a17 0xe7c0878415179a))))) (q (q (q (q (w 0x1d845d7873c89a3 0x1bf409f81430a3f 0x23e444d45498f06 0x17344c884810d9e) (w 0x1cf409c806700f6 0x2164545814d01b2 0x4ec2a484450882 0x106c17f84150012)) (q (w 0xa64311810f073e 0x20144af84d11106 0xc5628583151076 0x216220dc95f1145) (w 0x2362220c91108da 0x4c43b827584ea 0x10541e88130888b 0xad406f41318f5a))) (q (q (w 0x19c00988e701bf 0xf46055813b0272 0x544441844b0245 0xb6c43882910172) (w 0x201428e864d0c46 0x34c12e44d1821e 0xa240da81e90bb6 0x4c4738b39055e)) (q (w 0x23f42dc813900ce 0x98435d85e113be 0x9dc42c450b8156 0x1ebc28581590a93) (w 0xf8c41d454d90ca 0xf44268895f0a9a 0x21943d780910442 0x277c47e88050b72)))) (q (q (q (w 0x36418a86bb0bc2 0x1792268c7ed021e 0xd5441d454d9432 0x43c26889f9013a) (w 0x1fb2087c315100a 0x3ec21e431593b6 0x5643c1885901f7 0x3ec3c1435582a2)) (q (w 0x8bc19f869c81f7 0xe8419fc0b90162 0xfac42c80fb07d2 0x36418a895f06aa) (w 0x43c425883b0706 0x51423640fb900a 0x20218ac783119e 0x240028913175e))) (q (q (w 0x21640ac813906ab 0xc5606c810f062a 0x21bc240835916dd 0x1ec50b84450c72) (w 0x20143f68009000a 0x2c521acc01300ce 0x1f0443743a18902 0x11dc5b7443d9052)) (q (w 0x29dc1a78ae305ae 0x1b2c21e83a110ee 0x20a439f86cf0cfe 0x4e4033801306b2) (w 0x212c002831502a2 0x3ec41d80d9021e 0x20a4347887681f7 0x100609d84008743)))))) (q (q (q (q (q (w 0x4e207dc2ab01f5 0xcfa0abc15700f6 0xa444af81230766 0x21640a682bd107e) (w 0x1d443c180b906aa 0x20141ac851d0c9a 0x1cf4009810f0272 0xaae06c8157142e)) (q (w 0x56442c88cf07f9 0x43c155813b02a2 0xaae128850a82b3 0x19fc170837d0999) (w 0x48a19fc0ab0e7e 0xcfc15d8291089e 0x2e45d788590556 0x20140338081062a))) (q (q (w 0x193435084010272 0x4c0ac88290a3a 0x1ebc0488009000a 0x364087884b10ca) (w 0x3ee07d87ed1076 0x56642585c90f05 0x43c0ac80b90d91 0x4e404083e110b2)) (q (w 0x1428e864d0802 0x56607d80d90012 0x54409083410b55 0x220c20e88cf0172) (w 0x163c2df846d0aae 0x194432a889d11ea 0x22044af814d107e 0xf8448b83e310b2)))) (q (q (q (w 0x4c0ac81570e7a 0x364087884b01f6 0x5662d0801281f7 0x56439f867f0999) (w 0x2ebc41483e11076 0x233c21488591226 0x212c43287af0122 0x3ec0828783021e)) (q (w 0x2ebc0ac8b2c8557 0x1a9443b895110de 0x291c39f867f0c8a 0x212c41483e11076) (w 0x1e0c087880501f2 0x244c15580fb020a 0x5642e4885882b3 0x212c07d81050f06))) (q (q (w 0x3840bd40fb821e 0xaae133835282b3 0x2aa4061837b164d 0x1b94133899a8187) (w 0x1d8400280130186 0x16e431d822101f6 0x30e3f689df0dd2 0xb7439e84250f05)) (q (w 0x4c13383590556 0x30c3f6851d0c9a 0xb72061c0fb0ec2 0x1d843c182dd84ce) (w 0x1fb428e864d01f6 0xd64212873c862b 0x2743b089f90556 0x1fb428e864d01f6))))) (q (q (q (q (w 0xc5400980c31076 0xd842ca88808187 0xaac2ab873d0b1e 0x27e400982670aa2) (w 0x1fb428e864d0df6 0x30c06280a9014e 0x2202053c0fb0ec2 0x10942f180a9144a)) (q (w 0x136c10b88590e7a 0x2744fc85fb0592 0x1fb413380131076 0x1532054c0fb0ec2) (w 0x38409c84250276 0x3ec3b081050152 0x1c5a054c0130fda 0x196c2c882d90432))) (q (q (w 0x220404e83cb0f82 0x1ebc5db85e31076 0x147437d87ed0ec2 0x9da061c73f158e) (w 0x7e406188591516 0x19c04085b911ce 0x4c13383150152 0x24400480050fda)) (q (w 0x3ec3b088650f5e 0x20605580a71052 0x2012053c18907a5 0xa6444140818102) (w 0x30e05581b88153 0x207dc0ab0ba9 0x2ac2ed40018156 0xaae05585dc8373)))) (q (q (q (w 0x198a164c0ab0871 0x2ac31843158156 0xd0605585ce867f 0x1c521a9c0ab0ba5) (w 0x2ac5b443558156 0xd860558a4a86b3 0x27fa1bec0ab0a09 0x2ac08043b38156)) (q (w 0x100605588e68203 0xb820cfc0ab033d 0x2ac10e42e18156 0xdfe055837e843b) (w 0x16e2055c0ab04c5 0x1fb400986e50d72 0x1adc04485fa84c7 0x10a623489b68113))) (q (q (w 0x21ea21cc17d0a79 0x21f43f5880312fa 0xd5c5a88b58887b 0x113e5a1835702da) (w 0x1262268c3990829 0x14ec534449983fe 0x33c49285fb0e7e 0x14ec12c44db84da)) (q (w 0xa2a282c2690b1e 0xaf2285c2890086 0xd042eb453b9786 0x153606c84248a7b) (w 0x179c58682b10511 0x88435d85b90bc2 0x1176211845c8ab7 0x1cfa10ec21d1319)))))))) (q (q (q (q (q (q (q (w 0x1fb22c2c2df14ba 0x1a843bb45938c86 0x1314066842e8b7b 0xd0424785d6819b) (w 0x8840d681b50a82 0x6d41b0442f82c2 0x179c1458227035a 0x4f43c442278b72)) (q (w 0x4f43a0428b8e86 0x17642a0413d8f0e 0x19044b045c3832a 0x39607282ee8b9b) (w 0x9d642b82750ff9 0x217a0d2c39d0349 0xbaa177c743029a 0xbec11e81cb0c36))) (q (q (w 0x60c38286b70146 0x7cc0f8826902be 0x1bec316834f1066 0x1cfc28e85b90cfe) (w 0xbae03380110c72 0x7f415982270e59 0x4417585cf83fe 0x2d428e86fb1066)) (q (w 0x2bca175c9fb006e 0x28c3828285095a 0x19c31c81f104d2 0x16e431680250046) (w 0x1c1425688e0804b 0x940fb8a1904d2 0xdc4fd83c105d6 0x1fc1f1891707c2)))) (q (q (q (w 0xf5a012c01300ee 0xa440514285921a 0x2c9434485af1432 0x1adc3bc855705de) (w 0xf8c48b89fb04d2 0xbae4a18013006e 0x8fe11f88390459 0x155c4fd82690d6d)) (q (w 0x174601b855107c6 0x1b42bc870f0e69 0xb142e84579959e 0x1409d801f047e) (w 0xb1a162c3dd1286 0x1cd439c88fb0a72 0xd3c03685790b9e 0x1bec41982d50022))) (q (q (w 0x9a435b85570a3a 0x2d401b873f0cfe 0x6dc0df42c793f6 0x6042e7896103e6) (w 0xb1c0bd84a9016e 0x441348705095a 0xf5c1bd8a31006e 0x1bec41985b90c5a)) (q (w 0x6fe4fd80b50a3a 0x16bc0c0857903e5 0x12b42ab82910952 0x173c38286b70146) (w 0xf5c1bd8a3104d2 0x1bec41985b90c5a 0x2152163c0b50a3a 0x18e22bcc739029a))))) (q (q (q (q (w 0xd1420445cf8b9e 0xb1c2bc85cf159e 0x191437d8833037e 0xdec4fd873f0a3a) (w 0xf7416283d707c6 0x2d44a1810905d6 0x3e401b80130022 0x38c0128b230272)) (q (w 0x1aac54240b58276 0x7dc2ab886f0b56 0x1c140b38339066e 0x18c134808f0b1e) (w 0x4ec43981dd1002 0x6fe28e86fb0c9a 0x25400085f501ad 0x6241e0879f04b6))) (q (q (w 0x21a411342c58026 0xb1e13482b104ca 0x58401f82c50b6e 0x18ec3168639118e) (w 0xb1600980370b72 0x6fa047c33b011d 0x7dc01b8011058a 0xf7448b813b011e)) (q (w 0x4e407c80e707c6 0x941f080b5006a 0xd620dfc13b01c6 0x28c11a8095097a) (w 0x18bc3828a7704b6 0x22940b3883304d2 0x1bec316863b02c2 0x5ec28e85b912c2)))) (q (q (q (w 0xf8c1ee80130022 0xbcc0168181006e 0x2d401a808f03ee 0x940df891707c2) (w 0x225a016c0e30276 0x22842f4829113e2 0xe9c08482730442 0xf5c1bd802d050a)) (q (w 0x3e41f081bf05e6 0x4ec0128139006e 0xa2a012c0e3000a 0x15b409e85c10ef2) (w 0x295446983df136a 0xec409d81390212 0x1c140a38740805b 0x20c1ef84ad0ada))) (q (q (w 0x1dc01182c10952 0xf5c012802d0047 0x1407182f3050a 0x1cb414c8742805b) (w 0x151c3c681470146 0x15b450c84970672 0x2edc1ef8a210cee 0xf5c00980250106)) (q (w 0x2d6071802d05e6 0x2dac204869513bd 0xe40c2814b1086 0x4d459180b5027b) (w 0x5ec1bd802501f2 0x38c17983d70732 0x8c09c402d805a 0x94071813b005a)))))) (q (q (q (q (q (w 0x6ac376402385e6 0x18b433b8a1903e2 0xb0451080670b72 0x4c0338308805b) (w 0x16e431686771432 0x1dc1608013005a 0x2b12016c023004a 0x106c2978a85098e)) (q (w 0x19dc2e083df1432 0x2d628e86d90582 0x4d64828a050309 0x9409a8bb70169) (w 0x4c09c80f9006e 0x8c09d80e3005a 0x4d60848a74816b 0x9401881bf8006))) (q (q (w 0x2d431a8b230272 0xb401184850006 0x29520f8c13b01c6 0x18d40f88bb7026a) (w 0xb409c8b23016a 0x38c001813b090a 0x2952016c023004a 0x4e45db8025037e)) (q (w 0x4ec07180771646 0x75c0be8b1c816b 0xce409e84eb0386 0xec40b3837100c6) (w 0x3e400183d706f6 0x2edc52a81091462 0x4ec5918139004a 0x4d605a80e300ee)))) (q (q (q (w 0x13ac148894f0309 0x10e410a81c3163a 0xb4c0318339011e 0x2954009813b06e2) (w 0x31c200408f920a 0x5840f681e910c2 0x1b4412b879f0bf6 0x15b41dd8551042e)) (q (w 0x18ec009838f07b6 0x59c04740c78b72 0x2d409a801f018e 0x3e401c89051462) (w 0x4e401b8b23176e 0x38c001813b00ee 0x7e0168023004a 0xae412b82810e59))) (q (q (w 0xb60f6814704ce 0xb40f981470c79 0x14743268037076a 0xb62dc863b0c5a) (w 0x4c50c80830046 0x941608be90cee 0x26d4018401f803e 0x4fc1f080828047)) (q (w 0x28f408881090cde 0xda012c625003e 0x42423c866f07ca 0x189400f80f90222) (w 0x8a018c0250732 0xe340188a1b07c2 0xbfc38e4023804a 0x19c39f867f0e52))))) (q (q (q (q (w 0x6a40ab81390f32 0x5340a5800f0072 0x4ec312801f0f4a 0x112448b400f8046) (w 0x37409c804f082e 0x3144f940258276 0xc601c82c1150e 0xdc01887ad09a1)) (q (w 0x8c0078025120a 0x1d45ed87a4801f 0x29544a180dd0272 0x4ec312801f001e) (w 0x2f6c3e6400f8046 0x8c00781110212 0x1e1a007c01f0c4a 0xdc0a284b90112))) (q (q (w 0x1bc00085f501ae 0x25442af834f00e2 0xb5c2fc80ad0122 0x1b3c365873f0cfe) (w 0x160411885c28047 0x3d40a088330aae 0x5840d68291112e 0x23ac1108a051142)) (q (w 0x1bec31d86eb0046 0x124428e85b90d76 0x7c1e0800d16c6 0x3e40738273001e) (w 0xf5c52a83dd006e 0xf741f188c3015a 0x295406e89430026 0x692011c00f0226)))) (q (q (q (w 0x2d3442e88a1141a 0x9607c803707c6 0x92018c94f10ad 0x44c011877b052e) (w 0x8e52a8273001e 0x228442b817b0841 0x1dec20c8297129e 0x374009801f0f4a)) (q (w 0x26741eb402594aa 0x1df41e8408f873a 0x179c31d81450ed2 0x1cfc2dc867f011e) (w 0x19c0128bdb0122 0x55c09c8037001a 0x3c00f813b0046 0x295406e894304e6))) (q (q (w 0x253c2e487808047 0x23e2d88291004b 0x13ac04788970049 0xf7422d82d50672) (w 0x4c139800f0bf2 0x4e4028805301f2 0x3744a1802300ea 0xc2012c13b14aa)) (q (w 0x4c16a833909d6 0x4e4028805301f2 0x3744a1802300ea 0x1dec14b813b14aa) (w 0x29541ee8273004a 0x1a421287a48047 0x6ac320833c804b 0x17418e80571452))))))) (q (q (w 0x7c03d8025020e 0xc601180130ffa 0x4ec54380dd0181 0x2c4117815880a3) (w 0x2ec1dc82f70246 0x1e9401281050722 0x4ec00f805100d2 0x26040d585cc80a3)) (q (w 0x17418e80571452 0x1ec018802501f2 0x8c009801f00a2 0xf6c044885c8063) (w 0x12c014826713b6 0x9454380c501ba 0x1ff401b801f00f6 0x96011800f1086))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,1080962878159519856),(6,1008919576698273825),(7,14698602529),(9,46),(13,767611684168065468537604784168),(15,14429511713),(16,139104395567159),(17,123159731994657),(18,67707778957751458705702945),(19,1058472920454586482),(21,127558852821160),(22,69520835334944283655675929),(23,139104932954226),(24,71032657012095513497698337),(25,66499000275189672045895722),(27,442401),(28,123155503128600),(37,14161666199),(44,942134),(45,311),(47,53199119357152700186869899),(48,626470204061668936626499461265),(50,15100780598),(52,1008924524165546080),(64,16107331696),(65,123709487775768),(66,5903665252851260743825),(67,321),(69,8117414166479464726673),(70,1139547610493321400),(78,1080947480969535511),(79,8117414157133615882380),(81,4026990640),(82,9298240003512141242424),(83,93696215596118192817561625),(84,1135039055009390651),(85,34714767659307675242682296609783011436340995063842),(87,14161445043),(89,8671005660219421343883),(91,1053965467771551777),(94,68723436617760),(96,720662262243795083),(97,264949393471234821048244518918),(100,74962034162581921828585504),(101,1753174),(102,76171514199764861501964403),(106,15101288605),(111,777520040665255825968759955489),(114,1040449725315358862),(116,990912328907702387),(117,9298240006267967594703),(118,9335110967620418527346),(119,139103053217825),(120,12415533088),(121,111829918476946136319320103),(122,136349911810081),(123,1139543209493635186),(125,1787947744971800582),(128,17530678889124769464139782),(134,120410080518283),(135,131956093378672),(139,9335174030110165229682),(140,1139545412074070130),(142,138551150149809),(143,56825306493165181198278796),(149,1121528814205984994),(150,6912663591),(151,11585118260682304167978),(152,71032472540120391053631603),(155,8634089656823047635058),(160,76473561110659443088392348),(164,129207784661199),(171,932329795529916561),(172,1058472920454684786),(173,66496713050082214595928203),(179,16174973073),(180,94018043199622),(181,98416089710726),(182,124804368777350),(183,129207382007947),(184,14905419600110310195234),(185,92918531571846),(186,95117554827398),(187,99515601338502),(189,1058472920454709362),(191,194621209362531),(194,1053965468308422689),(197,193522167455776),(198,1139540460714762354),(199,20106885893416393068388679796971061282),(200,1117024653010133024),(202,11437526291494759424041),(203,52174531574135881641439197620817240110),(205,2515298595528410048462234574913564),(206,11585037196439035723823),(207,30225359365397192252907546),(209,1058472921126355058),(211,127006882013353),(216,32040297801453765893636102),(217,124258907996274),(220,1823976541990764550),(221,96723215838844014482128951),(222,62265583361893805205831814),(224,10994736881380184383498),(225,11544125578),(226,15704883371),(228,1139543211104501917),(230,7383589410300383433029353218596896),(231,563012631691485213),(232,37480722140563735369343010),(236,56631426072614),(237,1058470170803470504),(238,1035951070067343393),(240,100954604024655382099607599),(241,63228026216470),(243,4169450602748455542816),(257,34155954825249060334985233),(258,58827899101234),(259,20605326094568736334550798092787392546),(260,56826525286096902824425371630515077126),(262,644071375254192175),(270,20605366676720917908702815054700265506),(274,747790745615228557737144483887),(275,247606143921333798935885725702),(276,2312442300355490579888528234397714),(277,9150666037725439057952),(278,12081062034),(281,6369444173129812637842476311650351),(285,2535598340524442599377111775199264),(287,54105334093007506828837000),(290,139102986346675),(291,136904768463029),(293,58830449360938),(294,1139543212715417714),(297,986392234323968155),(298,1058469622188753101),(305,1080990361922764822),(311,124259512541298),(312,14832050273),(313,123155771768865),(314,8634085085592380891150),(315,794656),(317,1121530463137374361),(318,623997044324487282061497999474),(319,1121528813870399661),(322,8043748798918967836787),(326,1058472920119132274),(327,139104395993307),(333,68723436552224),(334,57181517660198),(337,1855515485828022301),(338,2515266397298923014271456770277404),(341,1841990940500246534),(347,11142315338119445094414),(348,175925887434800),(349,175925887434784),(350,175925887369248),(351,175925618933792),(352,123155504037921),(353,9150666050928168525856),(355,614036093244564480353424850950),(356,307039356319764441765379637276),(357,3758489632),(359,1085496718316494962),(360,33801217365467661710479232388333880489371964375074),(365,1080949679992537120),(366,1441184320042803225),(368,1115169304606629705935590357291068850610380818),(369,544757696257672149703024844939),(371,307042983687456028022492430370),(372,98531328466168114862940166),(374,14351922699557398528015),(375,1135030261064368161),(380,4612231017208245321760),(382,222108463186019),(384,1139547610694828146),(388,11142887389280432676878),(389,2211005499581924213504224828604426),(390,8458391237142673787398800298926106),(391,1139547609620979900),(394,1824012830304206920),(395,12765664863547799822410),(397,132506923581645),(403,70730204160225928333607050),(405,8117553798412569755763),(407,15200626076826045120544),(410,1835062),(414,2176927492972508094490),(415,1747451636638908488),(416,1751918947952836614),(419,487304290122605574901487157182466651111458),(420,136904030470348),(421,183623744045126),(422,183623744045070),(423,183623744012302),(424,1504245711217672206),(425,1769933346462318598),(426,309519165997517732022256468002),(427,14698537099),(428,411077715827796721407849408258558233034758),(430,9335137998015349202993),(432,247605841542286926641138581510),(434,3991996744684384869592982791661288652735299618),(436,1139539913844940914),(437,9150566931048664883227),(444,1058466873409683661),(446,37480722275694266527842348),(447,52174227224088951577941800193437548550),(448,106397794988027802559307846),(450,1139547608681250930),(452,563012079788089376),(453,76473745587107379573063794),(457,120410819158130),(459,117112149532786),(460,120410953375858),(461,97863179329587),(462,118211661160562),(463,120410684416114),(464,100954161428932486692036622),(466,963886882650996851),(469,11806425144171730042905),(473,14942272559708702466054),(474,8486430094597690875946),(479,4243160996958571937803),(481,463901001343385614),(483,188022327492678),(484,188022327492630),(485,188022327394326),(486,4694475664285441633123424192337446827991564322),(488,4828538781645441308013817529345676446766735378),(489,11437526309087280939033),(490,1139547609755246806),(492,136354475081824),(499,9298140877039728304161),(502,136354475983053),(503,9187564043225508806808),(504,109411771653779054783848495),(505,136354475909272),(507,1139547609016713330),(510,6510313504),(511,911200040096166724809433808943),(512,8782530964222715566986650928168974),(513,76473745082632192691462169),(514,1558296054712647706),(515,1139539913441747059),(516,1558295504352788506),(517,995413179554685074),(518,213862662881379),(519,1540278906014588935),(521,371),(527,12618694466427324948502),(528,8486470661086043594866),(530,707147614735442062),(531,8264798949741574537249),(532,83569394016289),(533,47834259308566),(534,1540294300586926102),(535,503637012683250568798615480422418822086662),(537,1085496717980950733),(539,33798608172834084806772845579677294219875745857570),(542,11807051250635356586016),(544,106394327518119675931885600),(545,1139531116543705242),(546,8855491059270000443406),(550,1008889889079164975),(551,8670960626971927199878),(553,131956428963898),(558,37783175050993312379174934),(559,103367400765086945107173401),(560,62128917282895),(561,1441218405239021600),(562,109407246106646),(563,1062978718233239690),(565,23623114844),(566,193520556802080),(567,12987016787981905813536),(568,23623114784),(570,522480784801194034),(573,194620672491619),(574,194621209395299),(575,8120967260),(576,129208120270962),(577,15705358563),(578,15436898419),(579,15705333875),(585,103367400792108542871592982),(586,8080637785666051260531),(588,1360130521329647633),(592,124252666609715),(593,66528037380129),(595,1139531115939446898),(597,8523413693231168536719),(602,9150233609146070204432),(607,13282160193960348811304),(608,9298240006262598221958),(609,891425031574052344718489354278),(611,1657393389933256751),(613,11806925099258993901600),(614,6774572423133787505700802631188494),(615,563012083009683516),(621,544998782669348889),(630,1062978719843696715),(636,481918149437308975),(637,11806461172968749006865),(639,1135039063196647472),(640,4612203994514123972650),(641,277331515939561726010775109666),(642,113650464570099624745295894),(643,1441214007192518703),(645,1414163272303001611),(646,9187564045425672847533),(649,1058470171004977307),(651,1139544861982556253),(652,108202661326189092844003375),(653,9335169526510873321587),(654,413),(655,1080987613143433232),(659,1657386792527921249),(660,1657386792527921200),(661,202317723697200),(662,202317723664432),(664,11807051250635759288352),(666,12987503185538090393632),(667,16175079629),(668,66528037625912),(669,34758831188952051725107226),(670,247603725516224686323537100806),(671,9150666053128802877545),(673,1080895800164605984),(675,134705409843314),(676,131956428636192),(677,1121528813870096557),(678,707149264002883726),(679,134155586650226),(680,134154512908402),(681,1099002567986659442),(682,139104396075069),(685,4243016879570600337430),(689,68727597703259),(692,20771621605576233810990787261303758882),(693,13724936101522781667380),(694,16644243513),(695,139104933027954),(696,136905641074802),(697,136905640812658),(698,139104664330354),(699,1139531664151781490),(700,1035951069262037025),(703,124806650757288),(705,1135041810500321395),(706,463918595677175822),(708,1139543211708227729),(709,1932094273424539674),(710,96723400707168341942788128),(711,206716307144760),(712,206716307046456),(713,131949113770035),(714,136905641001074),(717,1044962122311327951),(720,8855364976076176875535),(721,1711436585663037500),(722,1711436585662906428),(723,68726725247035),(729,1139544860908814445),(730,2150183024433192946639856491315210),(731,16643473465),(732,432),(733,7584096288),(734,226506979418144),(735,1585335794821455904),(736,139103322169459),(738,136355884990579),(739,1017933926604423282),(740,6510305309),(741,1441214007192444960),(742,8486511133002704478250),(747,14315123789751604543522),(751,15089887040847405711394),(752,3449143),(753,16711950481),(755,3547451),(756,63779392602162),(757,3186959),(759,3318031),(760,62126433886240),(761,29922832695026112912244742),(763,1139547607540146290),(764,981870487184031777),(765,30790016974870),(766,3186971),(769,3318043),(773,14499591230488700059682),(774,14647165183078376472610),(775,14794739135668052885538),(777,3187043),(778,1080977170736357468),(779,10884029392041627942946),(780,103375628089504463476916294),(782,3186987),(783,616566985867709923647262515232),(785,4026990624),(788,1441288230401343520),(789,32342123337929554938683406),(790,3547439),(791,1396182408629731366),(793,995415378242396298),(794,129207784521866),(795,109411956121223638827786285),(796,463901001410535438),(797,3547447),(799,11806479189566281744401),(800,1035951066040360999),(802,3514715),(803,32989308665882),(804,9335169524304802873450),(807,1080987062314082351),(809,1139539913509404845),(811,3547457),(812,1139547610761887858),(813,544983387359035417),(814,1139540463198052466),(815,1657393389933232205),(816,3318099),(818,9335133493865563725938),(821,1080944184179867760),(824,132506923524303),(825,1666451723256750181),(828,486447589735653418),(829,517964540790104090),(830,1085466478122246202),(831,3514703),(832,1013430327111688306),(833,76171477279255118197964914),(834,1116972981198831736),(835,136349105987600),(837,8670987648570161209459),(838,11807033179050565034016),(839,1504261105521385486),(843,277330306866150144393750110242),(844,16980541676),(846,16711778457),(847,1053922586415644778),(849,129207314841803),(853,1441220604195176496),(856,1117021358837923953),(858,139102919409821),(859,8121122872),(861,420),(862,134156191023218),(864,297137346941367964621597106216),(867,3416427),(868,5903665253400882323599),(870,66496823744058005826723980),(872,32438948806682),(874,549957784193497929607120731413282958934050),(875,68725987041312),(877,129207784546474),(879,34156139337732942140399648),(880,2312442300355490579888528234397719),(881,139104933028044),(882,1080990361922691111),(883,104576695564622343550132250),(885,3449203),(887,9335174029561348718773),(892,9335174029561348980940),(894,1080987066341130273),(895,1139547610761879756),(896,16711950543),(898,8121024568),(899,139104396075196),(900,12655605966224876830752),(903,9298140877039728304144),(907,277330306866150144393750085666),(908,1139547061006073971),(910,120410080518298),(911,1950089428668399638),(915,103375185313601849316196424),(920,9335173996571838972018),(927,428),(938,129208120082546),(941,517972787932479526),(945,1135039055814598703),(946,63779392733266),(950,32989040082969),(954,927827290380279867),(955,193521630584864),(956,68727597850680),(966,139104597410017),(970,80273610948666),(972,927821796849270862),(973,1139547610090455154),(974,1058469622188712090),(976,981864992377716826),(978,1008886590141939808),(980,481941791085092943),(982,14832853149),(984,30789479956497),(985,1540278906014588953),(986,68727060914224),(988,1139547610761625714),(990,1134987379708313724),(992,56630687948822),(994,1139547610493157490),(995,32342566095827116572925966),(996,31133049944360137064308750),(1001,1139547609687883890),(1002,8338910223695174844530),(1003,16711868620),(1004,113648177709826071799431264),(1008,9187564043226314358990),(1015,1139547610694869106),(1020,53332421115933),(1027,9335156006915562758259),(1038,7870322672225898957079418149060642),(1045,1080992556718088235),(1049,25233924197),(1050,1058470171139219594),(1051,76472675437228434505547921),(1054,481917599077490714),(1055,1441182670238515217),(1056,113648177709826064551198776),(1062,1139547610090717298),(1069,9335169526510470668403),(1075,9298240000211928080416),(1080,1441220604195176480),(1087,37783174879837282938126358),(1090,1040455773166665935),(1093,1135039612349022224),(1094,9335169526511544565974),(1096,196819561537571),(1097,4464580496828504932390),(1099,16912711741),(1100,9150621011627119288416),(1102,3449209),(1104,517946946456313882),(1107,9298240006267967611082),(1108,68723436568618),(1109,3088695),(1111,14020088505352482938909),(1112,1139528917520367730),(1113,9335169526511544582259),(1117,8670956116770867437683),(1118,981843547941068858),(1119,1736907),(1121,14228775057),(1123,11142297321521979711530),(1124,2515288693821595256373964144181282),(1125,8634067138824910782578),(1126,1441214006924009504),(1128,66524144861216),(1130,128657491869899),(1132,11142315338119512449038),(1133,1441184320109936669),(1134,1139547611366039759),(1135,9335174032310195151051),(1138,16174973135),(1140,139104596893867),(1141,517946396431958042),(1145,68725986557981),(1146,3514721),(1149,1139544862318362829),(1150,3416379),(1151,4026925088),(1152,544997681010171936),(1153,129758143275051),(1154,123155503333409),(1155,86322065752122),(1156,563012083009732650),(1157,16980386013),(1159,131951059501088),(1160,15101231311),(1161,15101190297),(1162,1139531116141191322),(1163,14430077081),(1164,1121520566325100658),(1165,1040455773166624934),(1168,50031738830877),(1169,202317723697169),(1172,1135030266030686301),(1173,11807033228531675299872),(1174,1139543212648366256),(1175,53330273763357),(1176,623994324019996184319509495980),(1177,37783396502000237560561704),(1178,1585335794821423189),(1180,3449175),(1181,12765664862997775466522),(1182,1139539913106604205),(1184,9187537018878160076914),(1185,123155772473377),(1186,16980353243),(1187,3800385095994014294027),(1188,3416445),(1189,136354475016249),(1191,481918149437284378),(1192,1058472916428152946),(1193,8523418197380954710130),(1195,16175079636),(1196,1360149213027319846),(1198,62126165450784),(1199,136355548889145),(1200,26391433527334),(1201,69823804979423094368157810),(1203,126454307012669),(1206,13208413754460270542886),(1207,1139539363686375538),(1208,3481969),(1210,9335151511563211866284),(1211,4612167936026800947247),(1212,138554573168812),(1213,108202698242195238399959087),(1214,11806479223651947700256),(1217,120410080493651),(1218,136349642784800),(1219,3383667),(1221,9298140911124588765262),(1223,1035947767102824487),(1225,1441220604195110944),(1227,8634112117636982063142),(1228,1540287703248683087),(1229,11437499272096421175334),(1231,8855473096552094556231),(1232,1693419987324903479),(1233,720662262378037388),(1234,1139539913509396685),(1235,78620316352528),(1236,11142315338119445266446),(1237,1117021357562339383),(1238,136353266909241),(1239,108207494967626950399967279),(1240,1116991675178483769),(1242,15101231249),(1244,136349642858551),(1245,990463861641951598581708652594),(1246,1139514620849135674),(1247,16980476117),(1249,1139544861982433437),(1250,123159598186640),(1251,911198831170329092483483123760),(1252,1139540462795194525),(1254,111829881506892948957519927),(1255,13208332681418425950255),(1256,1121528814205984944),(1257,1058466322848465038),(1258,1139531660124422176),(1259,131956428193824),(1260,1139544862318485692),(1261,517946396499173398),(1262,481935743771099215),(1263,416),(1265,9298212975316300472413),(1267,1139544862318485724),(1271,202317723697199),(1274,139104060407989),(1275,11585073225236054728730),(1277,1117015862554853409),(1278,1139544860908757149),(1280,13355929156955920621615),(1281,1116981226327212048),(1282,4243233054552609906714),(1283,139102985756733),(1286,16442662968),(1287,15053101674829869383732),(1288,1139477232419799072),(1289,9298280541963685781730),(1290,1139539913106628796),(1292,131951059410991),(1296,15101255884),(1297,2072764),(1298,945853786403782712),(1299,3449191),(1302,11437373171306787553299),(1304,221),(1305,2072637),(1306,120410617782426),(1309,1121528813870227632),(1311,16174932173),(1314,1117021358501781547),(1318,9335110967620351402099),(1322,123155772538913),(1323,1053968764360220730),(1324,91277847448039477437923375),(1330,720660613043462279),(1331,9298239938636793921578),(1335,129207314800794),(1338,119860593516682),(1339,1080992560945946667),(1340,4125806661722910743014263376384913609589063714),(1343,1139544861244612796),(1344,8855364976073895190575),(1345,12322888965331752706122),(1347,86321730297995),(1348,129758144512172),(1349,1080947480969617441),(1350,563003285842837578),(1351,9298280541963484111028),(1353,139104597278893),(1356,1139539913106366621),(1358,136905372655823),(1361,15101165721),(1362,16711950540),(1367,1139539913509298381),(1369,1121528813870399656),(1371,12685041810),(1374,1139544862251368668),(1376,97318256050320),(1379,3514711),(1380,15089999657227509891106),(1381,139104396075212),(1382,119861130453138),(1386,1116991675178483832),(1389,1044962122311319758),(1393,13355924648408021327914),(1400,127000640020519),(1411,1135035757279698987),(1414,11437499272096421175318),(1415,113813011087375),(1418,1040455773099507846),(1425,968387729405624455),(1426,16980353181),(1430,1504258906229694478),(1432,1053941280395296874),(1433,14315123789751940145186),(1436,14905419600110645796898),(1440,8486430074260350001227),(1442,16712081633),(1444,71032730812578762820239498),(1446,123159731503161),(1453,1035941169227751463),(1461,8265123242997524987979),(1462,981902926401323098),(1464,981868288160776225),(1470,1008905284121591904),(1472,1117019159478525991),(1478,9150512881256066572303),(1481,96723363782084074471358512),(1486,136355885269144),(1489,16175079577),(1490,747805852612901954708832616486),(1491,1121530463808970936),(1494,1085496717511073962),(1495,15100747921),(1499,15101255825),(1500,224307486441571),(1508,11806479219253901197359),(1509,136903090446481),(1510,1139531116342124698),(1511,136905372147857),(1512,203417369329699),(1514,1139543212648317117),(1518,1139544860908748956),(1521,1139544861915750605),(1529,93700606493183583889801263),(1534,11437526324480443850790),(1538,932333094131908747),(1539,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398165 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c0e281d500bd 0x2a1c03a805d01ba 0x85c27c4029820e 0xee409180b10522) (w 0x1e9408283910176 0x94190802900d2 0x1ff4009803110ae 0x8c007801f0276)) (q (w 0x10a45b8402585a6 0x9400783dd0053 0x3742148b6c804b 0x28c408382e28063) (w 0x4ec06e803100a3 0x14e08286cc8063 0x153c34289b11419 0xa4415688a10e62))) (q (q (w 0x4ec090812901f2 0x7c3ca816d006e 0x18ec2f383d080bf 0x14c48240898b72) (w 0x16c2047c13b0f2a 0x19c3de81390236 0x4c100862b12ee 0x19ac274805f1662)) (q (w 0x5dc0b5817502e6 0x1e840b681690f32 0xdc007801f0276 0x14c014405f950e) (w 0x59c19c808f00be 0x4ec03183370662 0x230c0188a87003e 0xa6011800f004a)))) (q (q (q (w 0xa4018c02505a9 0x2a3c32789768053 0x2841fb885710be 0x4841f9817b0492) (w 0xe742108053013e 0xc403180891462 0x230c3d28091020a 0x9401b801f150e)) (q (w 0x4c3fe88530f46 0xc609d80230052 0xc406e805100d1 0x8c09d80250052) (w 0xa60838c04804b 0x7c09d81050379 0xb0406e801f084e 0x27ec13480a28063))) (q (q (w 0xab428a8a1907c6 0xa4401b801303ca 0x12409081250492 0x28c416080dd0272) (w 0x4ec0128031020e 0xadc4d540518046 0x18b435b86870b6e 0x23ec4fd85570b72)) (q (w 0x19c01b8013022e 0x1441bb804d09d6 0x4ec0838139009e 0x28c401882c101ba) (w 0x11aa026c0250046 0x1a841f183d907ce 0x14cc25682c10a3a 0x4840928249023a))))) (q (q (q (q (w 0x4e4024805106ee 0xb0406e813b020e 0x3c0118a310062 0xf8c2e2400f804a) (w 0xddc00788fb009a 0x12409081250492 0x28c416080dd0272 0x4ec0128031020e)) (q (w 0x48405f82d50046 0xc408381390092 0x28c416080dd0276 0x14a007c023004a) (w 0xa448b84270676 0xb0406e8a31001e 0x7c09d8023004a 0xa645118742801f))) (q (q (w 0x51c15c872d0522 0x14dc50c851d0c9a 0xf841ef80830ada 0x3c5108013001e) (w 0x8e0a3872c803f 0x3a012c20112ed 0x2222007c01f176e 0xac44ed401f8d62)) (q (w 0x2fc4d140299142 0x9da018c8d51186 0x175a024c7a5001e 0x20bc43583c305da) (w 0xa6414a828103fa 0x8640b186230596 0x59c161404d843e 0x124431182910fa6)))) (q (q (q (w 0x28c410b804d1162 0x624007899b04ae 0xdb4191404d80b6 0x8428481c309d6) (w 0x2d342dd8760809f 0xb0c028c00f07c6 0x89423e405b801e 0x184c1578a31022e)) (q (w 0xb5c40e8227050a 0x126c24e88910912 0x99413481890922 0x1aec51385b90c5a) (w 0x24ac1f1875e80bf 0x122c11382af14b2 0x3c02d804f00be 0x99c24880f90022))) (q (q (w 0x18b428e864d04ca 0x424591804d0b72 0x1dc0a980e30272 0x2222027c0130092) (w 0x89c14c876707c6 0x296423e405b8916 0x89c1428613055e 0x224424482d7103a)) (q (w 0x13c02d849b093a 0x16e435d862d144e 0x134133826904ca 0x3e459180110312) (w 0x54c07181390212 0x136009804900ee 0x134027c2770fc9 0x28cc4c5404d801e)))))) (q (q (q (q (q (w 0x16e5b58305129e 0x16c02fc27710ad 0x4c00784050812 0x2c8c39f864501f2) (w 0x1dc0a981390212 0x38c17983d706f6 0x16c13b884280b7 0x38c09c8109001e)) (q (w 0x281a02dc07702a6 0x19e44a788751462 0x211c43686d7036e 0x3c02d8855104a) (w 0x4e407c81090026 0x38c03b8b2302a6 0x1f4c28482c280d3 0x64c11382910b62))) (q (q (w 0x28c42bb8a99000e 0x18d2003c011001e 0x23ac24281ab1692 0x211c36b8875000e) (w 0x4c007885510c2 0xbcc142817a800f 0x4240268069000e 0x2c8c0a9813901f2)) (q (w 0x1e02480e300ee 0x1fa402d805902f5 0x124071804d000e 0x1362878658800f) (w 0x200c39f83050b15 0xa141eb802706f6 0x16e3fd80e305e6 0x1b5c0cd81671009)))) (q (q (q (w 0x45400783d70762 0x762034c7ff0f26 0xb5c1e781b308ee 0x20040c487fb00d2) (w 0x42459187f700b6 0x54c071813901f2 0x1a600987db00ee 0xb5c4cb8a750c69)) (q (w 0x6240348285090a 0x1ff43fb805b1002 0x3e408480070fb6 0x1dc0718b230272) (w 0x1e00981530092 0x54c36480bb02cd 0x1260708105084a 0x2044ae85bb1699))) (q (q (w 0x1c009800f0092 0x3740a980c0800f 0x2b32003c007150e 0x26ac5124049801e) (w 0x11ac4f183f710f6 0x16e39f88f50fd6 0x16a034c2f1064d 0x29940848049047e)) (q (w 0xd40a287810276 0x11a40c280db016e 0x1a600180688107 0x228431d82b11335) (w 0x24643681890b72 0x209c01480d105c1 0x20c1c1809100d2 0x299407c81091092))))) (q (q (q (q (w 0x1fac43187ab00ee 0x5143c088030026 0x3c0658185016e 0xb82041c4690276) (w 0x32c1c1802901fa 0x93c1444091801e 0xbb42eb881d035a 0x99413082b10802)) (q (w 0xd8204fc62d056a 0x60c0c382b903f2 0x27c2fd825b0506 0x19344ef88fd01fa) (w 0x2862dc863b0a3a 0xdec2fd821700b5 0x277c47e82e1013e 0x212441380910b72))) (q (q (w 0x32c3f580131006 0x16e3d58863001e 0x87c0cf82b104b1 0x18ec050805b145a) (w 0x218c3d588270b72 0xec40180130fd6 0x5143c08a87018a 0x11a400780cb016e)) (q (w 0x90c08f405b9092 0x230a048cab7045a 0x169443e40a1817e 0xa4420e85570b52) (w 0x2b40f18550815b 0x2524050815b023e 0x212402d804b13be 0x1740488a87018a)))) (q (q (q (w 0x32c041869f020e 0x2dc0a28781001e 0xf22025c469030a 0x2a1c062841506f6) (w 0x12c39f8ac7020e 0x5143c080830d3e 0x3c23480cb016e 0x5143c0804b0f5a)) (q (w 0x12c06c80848097 0x61405b81450f02 0x17ea025c13b08d2 0xc5437a856b046e) (w 0x5c00c875a80b7 0x10c022824a80bb 0x1161768b328087 0xe6a041c2990ed9))) (q (q (w 0x62428c825d042e 0x24650883fc810b 0xf22050c29905f1 0x22742f089390a0a) (w 0x2c61c98918815b 0x1ff43fd845d1015 0x8841c187fa816b 0x2ee1578196816f)) (q (w 0x12b42c888ab1335 0xa6c05d88708183 0x277c47e851d0c9a 0xa6411d40bb8712) (w 0x266416f8380818f 0x35e416884f10e6 0x1aca00dc6170035 0x7ca070c47d0556))))))) (q (q (q (q (q (q (w 0x21a2071c1f51056 0xd7456a40e79066 0xa4415382a9057a 0x1b9c40140fd8e0e) (w 0xa644fb41058ffa 0x20ba083c7f11112 0x1fdc41687df12fa 0x16dc3bc880a8227)) (q (w 0x115c47241179012 0x4762df87fc8237 0x246c2cd81810181 0x213c0c588428183) (w 0x39603380e4823f 0x1882090c43108d9 0x82c00d41258372 0x1a0a00dc2950526))) (q (q (w 0x120421d88a70816 0xe4c4a8828c8253 0x113a09ac4810b8e 0x1234293413d8f5a) (w 0x6c23141538916 0x16413480c08037 0x2f341ca88e480b3 0x11dc2a740c18216)) (q (w 0x57c4ac87ae8217 0xa3c4038abc82b7 0x9a400f4169887e 0x2fc093416b92be) (w 0x21042ae8206817f 0x1f6c2db88d108c6 0x1e4c40488050ff6 0x147437d864d0ffe)))) (q (q (q (w 0x9a4480801a824f 0x1e9c3f4822111a2 0x1474326886f10c2 0x18200dc6bb0bc2) (w 0x2ebc39c406182ba 0x168a0aec8550eba 0x1d3a0b6c48f091a 0x26920b9c72d175e)) (q (w 0x5de12a8be30a8e 0x24b40fb855511fd 0x1a642bd8166830b 0x9e42cb41938a12) (w 0x82c15f41978ae6 0x1fec36b880a8337 0x66e132819a833f 0x6960ff81670e65))) (q (q (w 0x3320d4c04d0fad 0x33643881f704be 0x1c1a0d9c8a7082d 0xc3c0e441bd97aa) (w 0x1dd20dfc29112ce 0x7262f882910bee 0x21d2066c0cd0535 0x24243dd41d59152)) (q (w 0x75e0b081650f56 0x1d520ecc6810fad 0x12c13a41e587da 0x155c2f441f191b2) (w 0x82e26d874e840f 0x382025c04b10ad 0x140410e40e182ca 0x59417280c282cb))))) (q (q (q (q (w 0x265c25982230436 0x1ffc0c489af04ba 0x200c3ed88010f26 0x59635d8a270bc2) (w 0x1fda10ac26d0b21 0x86e40087fb0926 0x20043fb82030e59 0x1cc1a985ec843b)) (q (w 0x2732118c015045f 0x8c20d8c0d30362 0x274a11ac03d0126 0x155c2d9423b80f6) (w 0xfe41fd85e909ba 0x90e4ef86c7083a 0xbf2124c3831519 0x202a12ac9cd0766))) (q (q (w 0x125208ec7fb023a 0x9660048111063e 0x38406980850855 0xb7c28c8947145a) (w 0x16e431d84d30312 0x22ba042c6bb144e 0x11ec2a2426d886a 0x1e6c057884c84eb)) (q (w 0x1d3c10a8808815f 0x1d9c22f8850842b 0xa0e4cf89ce84f3 0x25ea142c30d0cf5) (w 0x200440487f7095e 0x6d41da428b900a 0xa741728a8101c2 0x289c257896d12f6)))) (q (q (q (w 0x18ec0c48a2d0d76 0x168459642a98b72 0x80c3a042ab9052 0x19fc15582a9105a) (w 0x34c07042038e7e 0xaae27884ec8553 0x32c105c20b1011 0x1de4128842c855b)) (q (w 0x20243fd855908ea 0xade39f8ac71016 0x2ca15ec00f0195 0x251c154407d80fa) (w 0x273424040b38a32 0x2bc41e942a988ee 0x20243a782150f66 0xafe2178288842b))) (q (q (w 0x14f2162c06d0d1d 0xdec2a842e181a2 0x33c10b85570792 0x1bec065865b0b1e) (w 0x1d7c39f8ac70a3a 0xbae1d9817085c7 0x1ff2178c4850291 0x4b43174127824e)) (q (w 0x8842dc801b0c76 0x14e4402401b824e 0x24ec4e341279002 0x139c27784f105fe) (w 0x23ac4fb81ab0566 0x19cc0af83d101f2 0x1bac06280d10c5e 0x1b64322863b0bce)))))) (q (q (q (q (q (w 0x1cfc2dc86bb0bf6 0x3c13484850a3a 0x49c096c221057a 0xbc42cc82690036) (w 0x1cc27889228037 0xfc0d585eb09ce 0x231c12e881d002a 0x80446681890c72)) (q (w 0x193411083430026 0x18ec316851d0db2 0xfc11842f18b72 0x18e4463825d145a) (w 0x53400982010312 0x18b431d82f1057a 0x220443982210b72 0x202442e87b710d2))) (q (q (w 0x6e24283430036 0x4a118c269024d 0x42404442f18586 0x4c0c4886103ba) (w 0x31417882bd01a2 0x18bc0af82690bf6 0x22611085b90c76 0x8c4044812d05e1)) (q (w 0x1ad406b40898036 0xaf407a8a8305fe 0x1a8433f8ac705e2 0x20b4439851d0e7e) (w 0x22cc00d808910ba 0x2404009401b890a 0x16dc09388088113 0x1c0c4b8852c81af)))) (q (q (q (w 0x12bc00982011342 0x1ff440088051012 0x6b40fd81ee824f 0x12bc2dc818f0c5a) (w 0x9a4382412d8312 0x7be1348090831f 0x4c0f7890110b1 0x15ac1d6872683f7)) (q (w 0x183c30586f30cd2 0x1e9c14a82930463 0x14e425d84bd0a0e 0x42402442f18916) (w 0x19ac10b8a650aa2 0x20437e873d17e6 0x193431d855705e2 0x16e438286b7158e))) (q (q (w 0x4ec1a1873f0a3a 0x52c01c82bd029a 0x1f413485990093 0x4b442c42f3801e) (w 0xbcc3d1885310aa 0x6c269801303f6 0x248c03942f3824e 0x17ac3698015039a)) (q (w 0x6d440e860d04ba 0x18b431d82950502 0x98432686d9065e 0x64431c896104ca) (w 0x8044ae851d0b72 0x220443487b70686 0x12cc1b08256839b 0xb1c31d81b5035a))))) (q (q (q (q (w 0x11dc2dc8961053a 0x8fc07c81090faa 0x4401a8a6501b6 0x1ec01c854d0d0a) (w 0x27ec07a814b00fa 0x8040e6813b001e 0x220443980131702 0x49c179885d10d2)) (q (w 0xebc1be40358036 0xbc414a89ef08c2 0x2ca06dc4bb0a0e 0x1b944148263145a) (w 0x18ec51380db10de 0x1adc563864d0db2 0x14742dc86bb0e0a 0x2ce13480d70e7e))) (q (q (w 0x4c0fd82bd0b32 0x36e269801b006a 0x208444c82df1125 0x36c42a88590c82) (w 0xd40fd82bd04d2 0x38428c40db8026 0x1aec31d8a27145a 0x1c403780e18b72)) (q (w 0x80416182bd0f92 0x20b444088731702 0xd400980db1012 0x163200dc01b09a6) (w 0x21e00d8035810e 0x289c24d84ad0309 0x21c4398b810d76 0x6c00981bd08ee)))) (q (q (q (w 0x155c13889e6810f 0x3c44640db8d6e 0x64200dc01b010e 0x4c06b89010152) (w 0x3e411340878036 0x98c26080d314ca 0x141c50c81fd0102 0x20cc02482990d56)) (q (w 0x4ec0a58039014a 0x3c03e8269057a 0x4c28e86fb0c9a 0x19044cd812c8093) (w 0x1e8c429885510b2 0x16e431d80130092 0x6c06b826909a6 0x4245374049810e))) (q (q (w 0x49e06981b88153 0x98c0b88a2d128e 0x1ebc43786e51052 0x159c28381f903fa) (w 0x4c05982990d56 0x134c05286b71066 0x6c0438269057a 0x147437d864d01ae)) (q (w 0x12602485b90c76 0xa642b285670155 0x217c3ec84a30cbe 0x1e8c42988591132) (w 0x1b6437d870b0092 0x21c06b851d0c9a 0xe2400940498036 0xd02043c8891102)))))))) (q (q (q (q (q (q (q (w 0x207434281b50022 0x141c2a68a2d12b2 0x1f4009807b0312 0x29643988690f6e) (w 0x141c055ca2d013d 0x29441680130312 0xaf44fd81450f0e 0x179c0dd8087001e)) (q (w 0xa64326862d0c76 0x2224439851d0b72 0x21743db88691102 0x12600d80491012) (w 0x273a043c311122d 0xd9c3a140a588fa 0x4b61b3872c8167 0x9dc3fe80bd10bd))) (q (q (w 0xf0a05ec01b04d2 0x3e4143813900ce 0xcf41408226830b 0x96c06280d3030a) (w 0x1c1431d84b70c5e 0x21ac43a81890b72 0x9a415e813b1016 0xa840fc80a2839b)) (q (w 0x18bc12d80950452 0x1adc31d84b70ace 0x6242dc87050ef2 0x9a43c987ff1002) (w 0x89e0c2822683f7 0x18bc12d80c501a6 0x7f42dc863b0312 0x186211fc2690146)))) (q (q (q (w 0x2ce417d86610ac6 0x7e411f87a70e2e 0x2b1c24585650ace 0x1c143bc86b70146) (w 0x98e14c82690e7e 0x148c00d81cd03f6 0x2f400982bd0276 0x8fc00942718092)) (q (w 0x214c42a885f0532 0x4ec15e82710ffa 0x20b205ec01b017a 0x17cc0ab801d069e) (w 0x3e404981eb018a 0x2284454825d0a16 0x1afc261847d0442 0x20740fc86130c16))) (q (q (w 0xa6c346826504c2 0xa6443487b70c46 0x18ec316851d0c9a 0x1cfc33f85b90bce) (w 0x89a00ec6bb144e 0x95c06280d303fa 0x16e431d825b0146 0x8bc008868483d7)) (q (w 0x19c0da807d0a9a 0x27c31c8961105a 0x28b43c381eb056a 0xaf44fd8145029a) (w 0x6ec00e813b001e 0x16e4326863b0bce 0xa640098b810a3a 0x1edc434888910e6))))) (q (q (q (q (w 0x148c05e880910ba 0x6e269801b0092 0x9a400ec45513a9 0x2f625082568093) (w 0x124134890105b5 0x6f4242824c8093 0x124126c509044f 0x1cb2024c0130036)) (q (w 0x21c4445427186de 0x14c413487b104e2 0x147432680130112 0x572024c0490036) (w 0xa2a044c143027e 0x289c11082ad1226 0x14e43b0413f8d76 0x572143c91302bb))) (q (q (w 0xa1c1458203175e 0x18ec05386bb144e 0x62412b813f0b72 0x12415e800f09a6) (w 0x4c13485b90c76 0x28342d7413f8036 0x141c3bf829108aa 0x9a409f886f0112)) (q (w 0x124234851d0c9a 0x6c12680130036 0x90427085528113 0x19742d78bdd0822) (w 0x2a8c16a8b9d0762 0x57621f80d502ee 0x20044378bc910e9 0x14743268269027e)))) (q (q (q (w 0x1d3a09fc0130112 0x4fc00d899b1746 0x18ec053818904d2 0x12415e80130b72) (w 0x6c1b1813e814f 0x9360fd880a82ef 0xa040708823047d 0x9340c2833d036a)) (q (w 0x31406980a702ee 0x16e431d825704b6 0xaf409d84d30312 0x9a400980890092) (w 0x7fc1b787388093 0x21d414c80a3014f 0x22413480491002 0x12600d813f0026))) (q (q (w 0x22616189130c51 0x1c6448889b50405 0x11544f784f1137e 0x80404482bd01ea) (w 0x202400d84d30026 0x1b64326888110e6 0x11f2044c0490a3a 0x6412e89cf0442)) (q (w 0x28b4309834101a6 0x7cc0da82bd103a 0x8044ac83890a0e 0x222414c80131702) (w 0x18b431d8a270112 0x14742dc86bb0c9a 0x21a43db880909a6 0x226024888110e6)))))) (q (q (q (q (q (w 0x148c2698649044d 0xa641b7868c81c3 0x5de5d189b8827f 0x4fc09d82bd03d6) (w 0x193407088890532 0x20240098b810a3a 0x224024887310d2 0x28c40d4401b8036)) (q (w 0x13619b804c8093 0x28b40b080d306b1 0x2260c488c704ba 0xfc2da40e18502) (w 0x1e4c4008639118e 0x2243d38a78830b 0x8e40c28221052a 0x8042f8819b12ba))) (q (q (w 0x18ec316851d0c9a 0x80e35d86eb0b72 0xa1400880ff0681 0x19ac4cd8a2d103a) (w 0x20440286e51096 0x1f433982030f5e 0x52455787d70196 0x16642c384d3090a)) (q (w 0x16e431d862d13be 0x3fe00d86bb0dd6 0x17c414885f70281 0xf6c20e84410ade) (w 0x1f4a076c0ed0352 0x5062f882910692 0xb5c1ad84e10d31 0x21bc33589cf00fe)))) (q (q (q (w 0x1f402681410102 0x15bc180847701da 0x289c28e86a101fe 0x3b600d80130d76) (w 0x3fe24784890a81 0x122c430897b1045 0x257402880cb0406 0x19342cc85870756)) (q (w 0x14635d8a270a3a 0x28b40d4c0d30681 0x99c3b083e30196 0x266c12e881d128e) (w 0x201437288290b26 0x1443d7886510de 0x1462dc863b0c5a 0x504148850f0f71))) (q (q (w 0xa0c43742278be2 0x1240658227049b 0x3b4028830108ee 0x4c35d8a2709a6) (w 0x25409240518036 0x540b081cb0382 0x266c12b825b007e 0x3b60c48639118e)) (q (w 0x266c149818314f1 0x20043d38221052a 0x496100850701da 0x6ac27384f113dd) (w 0x29e20e0c201118e 0x884113c289035a 0x9840e088010f4e 0x134c09282b104ca))))) (q (q (q (q (w 0x147436c864d0b32 0x16e42f3863b0c5a 0x3c35d86eb0ce6 0x4c242814900a2) (w 0x10020e0c01b0b0e 0x97414282b5046a 0x212c0a6899b145a 0x1ebc40286e50b26)) (q (w 0x52433981c110b2 0x16e431d89df090a 0x3c00986bb0dd6 0x7061a18051057a) (w 0x1a7412f84030071 0xa7211ac2bd0f8a 0x1a7401c42838312 0x2154143c14b050b))) (q (q (w 0x11dc11a84ad0506 0x6c0e08301009a 0x141a026c0510026 0x2a0a076c20101da) (w 0x1ff43fb89ef0556 0x9740d485d68383 0x88451681ad01fe 0x3b413282610382)) (q (w 0x231c01f81610356 0x121426981890c72 0x98411341a98402 0x88409282b104ca) (w 0x6a440087a710c2 0x166400d858709a6 0x2ac4cd41a9857a 0x70637288290157)))) (q (q (q (w 0x6a43d78865100a 0x18b428e86d90c9a 0x19fc2dc85e70c76 0x4c35d86eb0e7e) (w 0x6a60268051057a 0xfc516814d045d 0x1fdc410879705ca 0x14644e78639118e)) (q (w 0x16e431d862d0312 0xfe15e86bb144e 0x27bc2788b250cb1 0x1b64100803f03ba) (w 0x6c18084770a3a 0x6a41808477049a 0x289c02882bd009a 0x13600d80130d76))) (q (q (w 0x1394028c50f1549 0x1fdc16f834b05fe 0x6a638082bd1002 0x17c40cd82610309) (w 0x1ffc40285430402 0x16e4316851d0c9a 0x89e1ef80ca830b 0x1bac07f85870406)) (q (w 0xfac3b0424d8d76 0x934372899b04ce 0x166426981850442 0x4c2dc863b009a) (w 0x6a4026424d8036 0x121400d873f0cfe 0x541a041a9849a 0x62431c8a2d04ba))))))) (q (q (q (q (q (q (w 0x5840d68a790bae 0x994130850b0512 0xaf410081250562 0x70200ac22101fe) (w 0x3fc38080150f5e 0x93415e81a90442 0x1342cc858709a6 0x18ec316851d0c9a)) (q (w 0x1aec37585b90bce 0x2a92092c01b0026 0x134092856f17c6 0xc6409e404d8036) (w 0x4f61f180ca824b 0xe241d582030ece 0x3fc28e864d0b0e 0x6a611086bb0dd6))) (q (q (w 0x1d8406280f902ad 0x20c12e890f1142 0x6a444186e50532 0x134c0c28221009a) (w 0x70600d85b90c76 0x169c13684230205 0x9842fe85030126 0x251c45081f903fa)) (q (w 0x21c440e825d0242 0x1b9441482990536 0x6a444187af10de 0x18ec37580ff0382) (w 0x1934350870b0c5a 0x14742dc86bb0442 0x134c0098867030a 0xd520e0c04d0036)))) (q (q (q (w 0x25ec4f789350962 0x9941308bcb0fee 0x20140a680ed0e5a 0x1ff4400880b120a) (w 0xaf402684d30f26 0x1b64350864d0382 0x16e431d862d0a3a 0x6c00986bb144e)) (q (w 0x193400a8882849b 0x179c31d862d0a3a 0x9b635d86eb0b72 0xaf406280d107a1) (w 0x9d2145c5e70c76 0x175c1a086b3070e 0x6240c382758bbe 0x17ec12e826504c2))) (q (q (w 0x5840d680f90516 0xa6445488a10a16 0x93411080ff04da 0x1aec31d85e70dd6) (w 0x70415e80130b72 0x13400d858709a6 0x93607c828a8383 0x28b4069850b0681)) (q (w 0x21c414ec81d04ba 0x1ebc37280cb0532 0x19340d483df1106 0x179c31d862d0a3a) (w 0x61411080ff0b72 0x13426986bb0dd6 0xaae00d80130382 0x99c161c3eb0e9d))))) (q (q (q (q (w 0x1934400880501da 0x16e431d862d0a3a 0x6241f5875c858f 0xa2c2fd825d04ce) (w 0x22a4450816101f2 0x88407f826d0532 0x18ec37582ab058e 0x70400985b90d76)) (q (w 0x13400d858709a6 0x217c2dd88828383 0x18e416b8b0e84db 0x289c43a8763139e) (w 0xb5c11d42ab8d76 0x18fc437873d139e 0xc6423b82ab0712 0x1474326804d0292))) (q (q (w 0x4c0c286bb144e 0x21409e423b89a6 0x20c43788290ec2 0x13411d826d0712) (w 0x6c00981850382 0x21c155423b89a6 0x184c044847d0196 0x207413087670502)) (q (w 0x25741d585f10336 0x220c3b1818912b2 0x134c3dd886b10ea 0x18ec316851d0c9a) (w 0x1b5c42540878b72 0x1c3a043c0870712 0x1e2403680cb000e 0x172431c808508de)))) (q (q (q (w 0x220c3b1882f10a2 0x22628e86a110ea 0x48421185030b4d 0x212c0fc81fd04c2) (w 0xe2414d88710f5e 0x61411d80870112 0x219c28e864d0d42 0x70402684d30026)) (q (w 0x2265d78760810f 0x21d44178085044d 0x20c28f41218026 0x1c0409083890c7e) (w 0x4c0c2851d0c9a 0x6c02684d3010e 0x1e409240878382 0x11dc24f82d706b6))) (q (q (w 0x62439681490632 0x1ff44008273029a 0x4c35d8a27010e 0xad4106835a80f3) (w 0x6244e781eb05ae 0x1aec51382bd0276 0x48405481dc8243 0xaac03c829902da)) (q (w 0x1340a4831908ee 0x4c28e870b010e 0x2564278890280f3 0x1fdc0c489ef1506) (w 0x1b643fe8801100a 0x19fc2dc862d0a3a 0xaf403c80a98e7e 0x20ba090c013010e)))))) (q (q (q (q (q (w 0xfa092c875010a 0x1e5c15a881d081a 0x134c0c4808503d6 0x5b42dc862d0276) (w 0x1e409081250532 0x70404382bd0026 0x61628e870b009a 0x27c36080d10795)) (q (w 0x24d429684fd04ca 0x209410089ef0a0e 0x6143d3885510de 0x484092829902da) (w 0x704026858700f2 0x1a843268087057a 0x179c28e870b0db2 0x6c39f8ac70b72))) (q (q (w 0x2f2c39640798026 0x6c3fe8905029a 0x443de409f810e 0x28b40da854d045e) (w 0x18e403d84290f12 0x17240a68189118e 0x21d43b182ef10a2 0x18b415e87bb10be)) (q (w 0x461a185b90c76 0x8bc30980190149 0x18e40b081b5103a 0x28b40f582b5118e) (w 0x18b415e813b0312 0x1aec51385b90c76 0x2945e58578814b 0x134c0a6814b0072)))) (q (q (q (w 0x4414c816d0686 0x1474385800f00fa 0x1ac0da83408243 0x28b44ac81f3103a) (w 0x190405282010a0e 0x4843d1885510b2 0x27c008829902da 0x134269834300fa)) (q (w 0x21c15e800f0382 0x18b428e870b0c9a 0x4c00d85b90c76 0xaf4054801180f2) (w 0x292035c013010e 0x1f615e84d3010a 0x211c04fc42308d5 0x5b4350814d00fa))) (q (q (w 0x2a628e870b0532 0x48642a80851041 0x4403581250152 0x704026801300f2) (w 0x1c04008c087057a 0x15c44da404d8036 0x87428c84770d7a 0xaf440088050fee)) (q (w 0x13400986bb144e 0x70400d8011010e 0x1d4c042875c80d7 0x178c50c802d07d6) (w 0x44026801300d6 0x6c0e08087057a 0xb65578aca8023 0xb43fe8149033d))))) (q (q (q (q (w 0xefa026c011090a 0x28b40698341036a 0x99c3b383e30196 0x6244cd825d103a) (w 0x18b43dd887510a2 0x88407f85b90c76 0x40a035c6bb0dd6 0x2d3203cc84311e6)) (q (w 0x34c06580790dae 0x9742fe80930682 0x142c0b081e90bae 0x7e40fe82611142) (w 0xa6c43882991152 0x3fc009814900d6 0x1214016804d0442 0x18ec28e864d0022))) (q (q (w 0x1aec37585b90bce 0x19c4008402d8036 0x21e36b87fa809b 0x2b2c3fe880b009a) (w 0x382026c01106be 0xb2c463823904ca 0x16e431d862d11fe 0x2a40ff80b28153)) (q (w 0x21ac43a8a9d0196 0x44009835f1596 0x11dc14140b38036 0x1af42cb875d095a) (w 0x97c472857107d2 0x4c059808310e2 0x1474326802d009a 0x2d2016c01b0022)))) (q (q (q (w 0x136065874f019e 0x1a4413380cf0e3d 0x1fea059c2790ece 0x2d63fe880b0492) (w 0xb02070c3670af1 0xb41af869d06ce 0x441b1801b0022 0x99c067887e805b)) (q (w 0x40c0008600830b 0x191c28580d101a6 0x62dc85e70bf6 0x20043fb82df0695) (w 0x20720e0c73f0cfe 0x16144cd8a2d05da 0x20bc3dd88750312 0x28b4093825c83bb))) (q (q (w 0x5840da81e91672 0x21c4454829b04c2 0x193411080ff03ba 0x16e431d862d0a3a) (w 0xbfc0e086bb0dd6 0x1f5c06582590c6a 0x6f4016801b0866 0x49e0098011090a)) (q (w 0x24c30186d700f1 0x7a44508b3904ba 0xa6c1308161036a 0x3fc43888a90532) (w 0x19340cf822100d6 0x1bac2dc863b0a3a 0x34c06541b58d76 0x2ce41f183b30383))))))))) (q (q (q (q (q (q (q (q (w 0x9743ac82611142 0x20c43882990536 0x217c42186410442 0x6d43fe87a310a6) (w 0x18ec28e864d024e 0x12140de801b0b72 0x1532093c0130022 0xbfc3ca835100ce)) (q (w 0xb7c084863514ca 0x9cc3fb872d04b2 0x3c09d84851002 0xd345ad41b5857a) (w 0x3e4145825d03da 0x22a414c81611142 0x96431a82ff03ba 0x18b40da822101fe))) (q (q (w 0x1cfc33f85b90c76 0xaf400786bb0dd6 0x6f40a58039029a 0x440168013090a) (w 0x40433d41b5824e 0x108c18380d301a2 0x1fec40580b50436 0x263a0eec7930fee)) (q (w 0x994130818705d6 0x3e41458b0d04ba 0xa640b081ad1142 0x774110806b1152) (w 0x18ec0a281b50ce6 0x1bac39f8ac70b72 0x49c15e800f0d76 0xb40098485037a)))) (q (q (q (w 0x2aa035c01b0022 0x1e8c42988210c82 0x49c15e806b0ffa 0x4c2dc85e70c76) (w 0x4cc51a406b805a 0x273c16b83d70fae 0x289c137839908ee 0xf8c3ae40ab8d76)) (q (w 0x2ac40088750106 0x49e18d87d68157 0x1d0c1a281ff0c71 0x1fe43c4800703c2) (w 0x21440938477139e 0x1cfc33f882f10ea 0x49e02486bb144e 0x49c14d86d70349))) (q (q (w 0x12405583db033e 0x4c016806b0022 0x1c39a41278036 0x217c0e7863f0ef6) (w 0x2ac09388430ffa 0x1ac28e864d0092 0x1ff2024c0130036 0x2f3c39740ab84ee)) (q (w 0x11c442a41278ea6 0x20c31f8127010a 0x193400880ab024a 0xb4009851d0d42) (w 0x124065806b0036 0x124284802e8093 0xbe035801b0022 0x12640085190fed))))) (q (q (q (q (w 0x292093c1930af1 0x21401f882303fe 0x11dc1488049024e 0x134c28481bd0f72) (w 0x6c00886bb144e 0x4c035802f057a 0x15c40b3403f805a 0x53423b872d0d7a)) (q (w 0x289c00887fd0092 0xbc15e801b0d76 0x216016801300d6 0xe403e8bcf0af1) (w 0xa640b6814b029a 0x494090851d0e16 0xbc15e803f010a 0x4400d801300d6))) (q (q (w 0x6c0088b45005a 0x202448088048023 0x24442c401b8026 0x9a448080a11106) (w 0xf32016c01b0026 0x1aec1328261052a 0x25741c4802f8be2 0xfe3db88691102)) (q (w 0x4424884d3005a 0xb600d82210026 0x147432685c10a61 0x1c24216884a80d7) (w 0x115420380d5013a 0x1f6480826905b6 0x32c03e80a11105 0x4c134890100d6)))) (q (q (q (w 0x88401f802d0036 0x4424884d30036 0x74c4f7401b8026 0x1b6411e84bd054a) (w 0x147405186b70e0a 0x1ff41008779028a 0x4c3c987ff100a 0x1002016c2690036)) (q (w 0x191c47582b303da 0x3fc0af83d101f2 0x1bac06280d11336 0x1aec2fd863b0bce) (w 0xfe11082bd0b72 0x9a400d8013005a 0x225c06a82b6805b 0x3c15680a3080e))) (q (q (w 0xb4134801b057a 0xb600988050402 0x18ec2f382330d55 0xb2035c2990cae) (w 0x6c0098269007e 0x6e41c38544805b 0x974309818708f6 0x6b414581710bae)) (q (w 0x191c144850b01f2 0x98431d85e70dd6 0x16e435d82b104ca 0x1edc4348221007e) (w 0x6c15e802d1012 0x4c008849109a6 0x45c01a88088037 0xd613b885e805b)))))) (q (q (q (q (q (w 0x1474326858d12fa 0x7e453c407d805a 0x236c497826504c2 0x134c2cc80fd0f0e) (w 0x3fc28e864d0922 0x1edc11086bb0dd6 0xdac5d68916810b 0x70421740a1800e)) (q (w 0x1acc04980a108f6 0x6ac0f485df04ba 0x6ec0fc81fd04c2 0x264c43888a90e82) (w 0x2224083863f0532 0x1f43db885d010a 0x18ec2f386eb01fe 0x14742dc86bb0c9a))) (q (q (w 0x1244269802d0442 0xb600d80130022 0x4c2db87b104e1 0x222a03ec02d0036) (w 0x16344be808589f6 0x222428d8aca8143 0x147432680a1027e 0x6c009802d00fa)) (q (w 0x1f6084871c805b 0x45a03fc07f1175 0x20242db87fd01b6 0x34c0c3825c8143) (w 0x3d40ca86d4814b 0x6e42ff8103022a 0x5840d680a501f6 0xa4432382890a16)))) (q (q (q (w 0x15041c3855713b2 0x1bac07f85450552 0x16e435d863b0bce 0x88415e849109a6) (w 0x28400981bd08ee 0x356008801b005a 0x9d206dc269007d 0x98428580fb835a)) (q (w 0xfc14c88a904ca 0x3fc06d87b71112 0x18ec2f386eb014a 0xaf426985b90d76) (w 0x124405080d50442 0xb400d80130022 0x6c5d182ac8143 0x356050802d001e))) (q (q (w 0x6c0098177007d 0x6e06a80a1005a 0x9c0bd815912c5 0x25742a440278902) (w 0x12040de802d84d2 0x286008801b0026 0x12040de895d1101 0x35600980110036)) (q (w 0xcbc14a88c90a55 0x1edc28e81910db2 0x984440820110d2 0x202442e80d504ca) (w 0x6f42cc84d30142 0x4400d80130902 0x2841b481a28143 0x4a050c01b0022))))) (q (q (q (q (w 0xe2444440d5805a 0x4c06a88091102 0xa6401a40db8142 0x9a43508623023a) (w 0x6c06d82cf0a3a 0x222207ec0a10022 0x3f4427885d0dae 0x6c05080db059e)) (q (w 0x1a8c31a40db8022 0xe7c094816f01fb 0x68c09a82cf0d06 0x28401380db020f) (w 0x9e00d80110902 0x16e435b863b0179 0x9c00781e48143 0x68a05ec0110036))) (q (q (w 0x6c00880bd02ba 0x2f206dc027001e 0x9c00780db020e 0x6e008801b0902) (w 0x16b2013c45913f9 0x15f4153869d0a1e 0x16c40b78466817b 0x36e28784470626)) (q (w 0x1bfa083c4c915b5 0x804294411d8a22 0x1a7404e81e28243 0xac25681211096) (w 0x23204ec51d0db2 0x23626484a50342 0x143c04684f10139 0x1b8c474409d9512)))) (q (q (q (w 0x194c0ed84e70666 0x4860be81790a22 0x2164110802f12b9 0x9dc3fe87a310a6) (w 0x16642c3849109a6 0xbe00d80110026 0xbd41f182770899 0x22fc38384670006)) (q (w 0x84c2bd88dd034e 0x142449681930d32 0x4c01784c50042 0x2a001c0110036) (w 0x149c37e8a8b017a 0x1bfc36c865309e2 0xac256851d128a 0x2e007868b011a))) (q (q (w 0x6c008809d0579 0x6c00580130242 0x27f2005c0030022 0x15f434e8a5501de) (w 0x2934143801a8043 0x17e2017c003001e 0xaf400882730552 0x15f40138020813b)) (q (w 0x150405b8764804f 0x270a05bc6bb0dd6 0x155c13d857f0a22 0x9c0a58039016e) (w 0x1aec375802f013a 0x4400d800b08ee 0x2df2005c003057a 0x1a2c0468021023a))))))) (q (q (q (q (q (q (w 0x1543194027801e 0x1b6c55784e513ea 0x232010c0210a1e 0x1a72017c107155e) (w 0x2df432980ef0666 0x9c010802f03b6 0xc00780110036 0x99c14240218016)) (q (w 0x6c5268013007e 0x2c3fe8003001e 0x210c20982a8804f 0x2c3fe8021004e) (w 0x2e00182bd0022 0x11dc34e80db016d 0xb042ab88dd0fc2 0x2c28481930d32))) (q (q (w 0x6c001800f057a 0x143c54440038022 0x242c329400b954a 0x1444fa400b8016) (w 0x1e741298a148043 0xc21f8021154a 0x237c49e40218036 0xc21f80211526)) (q (w 0x2a9400140218036 0x170400140278036 0x11dc05b80ca805f 0x143c2d585570042) (w 0x6c005802708a2 0x2a22001c02f0006 0x86001800b8a42 0x8433887d70fc1)))) (q (q (q (w 0x6ca010c0110036 0x8421983130a26 0x3e44c140218006 0x1bac11088eb0a8a) (w 0x16ec40240278d76 0x6ac2718026805f 0x7f4217405188ee 0x220c2b089931152)) (q (w 0x1a8432688670eee 0x16e431d80a50a3a 0x8842a283870a82 0xafa02ac6bb0dd6) (w 0xfc158826104ca 0x1aec37585b90bce 0x1a74229408d8442 0xe1c046409d8036))) (q (q (w 0x88402a80a50a8a 0x18ec3758013013a 0x32c23b85b90d76 0x6c00180210fae) (w 0x225c52a88fe80ab 0x91c34e83bd0116 0x84451882d50afe 0x13144e8837303ee)) (q (w 0xc01080550ce2 0x3a202ac0110036 0x1f5c02a84e11462 0x1dc202ac0210036) (w 0x1ff440588f300fa 0x434139800300a2 0x13ac0d581c3004e 0x154189802108ee))))) (q (q (q (q (w 0x69a010c00312f2 0x2b041bc832b079e 0x2eb451d836d1462 0x15416983130042) (w 0x217a010c0110036 0xc0cf40278166 0x212c05d885080a3 0x88435d86eb01fe)) (q (w 0x66c130843680ab 0x220c03ec95d0be2 0x22e11080ff0f76 0x193437580550dae) (w 0x1244269851d0d76 0x4443380510b0e 0x1192028c0030036 0xbfc09c835b018a))) (q (q (w 0x269c33d80b501f2 0x1fec0a684230706 0x4ec1a187fd1016 0x58407d4055857a) (w 0x98413282890a16 0x29407f803f0562 0x1aec31d85e70dd6 0x23611082bd0b72)) (q (w 0x1244269805100aa 0x1fea02ac0030022 0x2343fe880b013e 0x14743508051013b) (w 0x4424884d30026 0x132028c0210006 0x108c30f404d8d3a 0xd60018034813f)))) (q (q (q (w 0x332043c0870ff9 0xd4043851d0c9a 0x84001801b0022 0xdb4396402180a2) (w 0x1ff4482814d0d3a 0x1244269808c806b 0x1440098021006a 0x3ca010c01b0022)) (q (w 0x18742958ba50b3a 0x175c36c862d0dd6 0x99428e85b90d76 0x257410085f104c2) (w 0x1e4c3ff88051016 0x22a01ac00309a6 0x43c32686eb0712 0x1fc0ba851d0d76))) (q (q (w 0x5241ab8477006a 0x1244269801300aa 0xc008801b0b0e 0x132028c021038e) (w 0x2a7451f80030ce2 0x9a026c01b00a2 0x24a2013c2210d3a 0x187c04f8757017e)) (q (w 0x1544e6884280ab 0x14ec32680f9130e 0x9c14c81851326 0x32c5188477009a) (w 0x239413f81f703be 0x14342a58a9d147e 0x4400d80510ce2 0x2162013c0210006)))))) (q (q (q (q (q (w 0x9dc429885f0176 0x13600184d313ae 0x27142c180f1174d 0x13428681f7041e) (w 0xc008801b004e 0x1e52013c02102fa 0x4243968a650262 0x2414139814d04b2)) (q (w 0x136007813b0ffa 0x3fc144816104e9 0x98413280a50a16 0x18ec2f386eb0562) (w 0x4c2dc86bb007e 0x13411082bd09a6 0x9c01081c70922 0x1a8404e40218022))) (q (q (w 0x124426980130a3a 0x8401380030022 0x9e04680128043 0xa845648bb90069) (w 0x19340cd80130be2 0x1ffc402880b0a3a 0x4424884d30f26 0x22448740358006)) (q (w 0x22c14c83890106 0x147435d864d0dd6 0x124426980350026 0x8400180110b0e) (w 0x6c0108b450036 0x178c01182c28007 0x4424884d3004e 0xe001801b0042)))) (q (q (q (w 0x219a010c3971231 0xc3f7801304ee 0x1d52013c0110036 0x3ac08389410626) (w 0x1fbc01381a303b2 0xc008801b0902 0x8441a82d4804f 0xb4c00540098012)) (q (w 0x1f5411683a302fa 0x1fbc0758009051a 0x4440d940098902 0x1fbc09a80fd063e) (w 0x5f4498400b8902 0x1f541d1822d05a6 0x2c52010c481051a 0x2c2408021000a))) (q (q (w 0x1fbc013800f0012 0x1600180110036 0x1435e831b0b29 0x4400d80030902) (w 0x1d7c16e87808007 0x88400180c8800b 0x1c04489820a8013 0x88c4dd400b857a)) (q (w 0x72c02e80c30c1e 0x172c13080e312b2 0x150c0c484af0966 0x295c4d78803100a) (w 0x19343c987ff1002 0x289c2dc862d0a3a 0x4c00186bb0dd6 0x1d7c101813c8023))))) (q (q (q (q (w 0x1bac11080ff10ee 0xc35d80130022 0x24041d5887b0b0e 0x4c28e864d10ee) (w 0xabc4cd401b8006 0x88427c818914b2 0xecc4e4898e8043 0x14ac0b8818709e2)) (q (w 0x259c100819b12b2 0xa4c14a802110de 0x281427c815b0522 0x88407f801b036e) (w 0x147436c864d0022 0x1bac2dc863b0c5a 0x462cc80130d76 0x30c2a282370ec9))) (q (q (w 0x34c0688959078a 0x5940c489cf0966 0x295c4d78803100a 0x16e431687ff1002) (w 0xc35d86eb144e 0x9a4076401b8026 0x193443b886d002a 0x179c31d862d0a3a)) (q (w 0xc35d86eb0b72 0xaf400d85990026 0x56c12640158022 0x540db8a050ab6) (w 0xaf400d822101fe 0x1bac2dc862d0022 0x202a008c0130d76 0x1b644018805098e)))) (q (q (q (w 0x4c00180158a3a 0x6a421e401b8022 0xc28e864d10ee 0x9e00d80110026) (w 0x8840db802103a9 0x62414e82bc806b 0x21b4013806b0532 0x3fc01a87ab10fa)) (q (w 0x4c008801b0442 0x18b431d85e70dd6 0x4600185b90d76 0x11c06884d70361) (w 0x191447580291276 0xe0c5e889cd0e7e 0x6e35d86eb057a 0x56a013c5570065))) (q (q (w 0xfac3fe402982c2 0x201446685b7005e 0xeac3a7851d0c9a 0x4c28e864d100a) (w 0x251448a86f8805f 0x10fc0138a7e8067 0x21dc100892a804f 0x23342de894a808f)) (q (w 0x2202026c51d0c9a 0x21da016c04d005a 0x3fc28e864d00fa 0xa435d86eb0442) (w 0x16b2026c5b90c5a 0x13c41a0809b040e 0x175c2958187007a 0x8040cd895911b2)))))))) (q (q (q (w 0x3fc28e86d90c9a 0x18b401486bb0dd6 0xa4450281b70b72 0x88427c82950526) (w 0x212c12183fc80a3 0x2f32019c0f90066 0x1761878055874a 0x212c1828243062d)) (q (w 0x1cf400380cb00ba 0x20401988290932 0xa5c02888590f06 0x281427c80f90522) (w 0xb42c3804d036e 0x19142dc862d0922 0xb62cc82210e7e 0x22040308a1911a1))) (q (q (w 0xa4414b80510f06 0x14743268191008e 0x212c2d083a08067 0x1e0c013870100c2) (w 0x13e40288291052e 0xcc2c3804d036e 0x442488599005a 0xc009873f0cfe)) (q (w 0x21f2013c02f0442 0x88407f88770176 0x219a016c6bb0dd6 0x22a428e88830b7a) (w 0x9c0168221036e 0xce0098003005e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(1,1925175),(2,96722699348041941914181687),(3,123159732002961),(4,9150103007506393915424),(5,8301967141517975281697),(6,1008919576698273825),(7,1761313),(8,131956831313975),(9,46),(10,1135039063196647471),(13,34760380859571630896324634),(14,9335065897532974891040),(15,1135043461243666545),(16,767614102499549753682281553967),(17,79168729784345),(18,4612194984013112729647),(19,1139542654838038560),(20,166042362306595),(21,127558852821160),(22,623994323982602735030934888480),(23,131945288097824),(24,4746623650470508315699344653295756),(25,1080987063589199904),(26,6288294769086558857078016349495343),(27,442401),(28,123155503128600),(31,4243016880121228681249),(33,58830448975883),(34,247611886060695529794364915727),(35,96723216235223454457389088),(36,886434588963460076969784696879),(37,128657893703713),(39,15032827936),(41,8117288054694513631372),(42,626463856463187633036961398899),(44,69823804979453879015858235),(45,20605407258870378477400997210175758358),(46,5132066190060021413763101286875251),(47,128657893703712),(50,15100780598),(52,70730683825116388485349511),(53,130870832177248432049020975),(60,5720194171258440170273557541175306),(64,16107331696),(65,562982392705581081),(66,6490995067794416592449124583202848),(71,554663634312837386727342948385),(72,1139477232688234528),(80,8338473319547550490662),(81,4026990640),(82,11437373169107428827143),(83,8892366595144202723375),(84,255045874448277913801855459360),(85,15032860704),(86,15532703508846111809558),(87,1139547610090471538),(88,1121520566727778418),(96,9335137989217645469843),(97,264949393471234821048244518918),(99,2535598340524442599377111708090400),(101,1753174),(106,1080987063991853088),(107,136355549855802),(111,777520040665255825968759955489),(112,8892366594601493774369),(114,1040449725315358735),(115,25234964581),(122,136349911810081),(123,1139543209493635186),(127,203417369485362),(128,17530678889124769464139782),(130,856725237610634951045295849498),(133,134152364900451),(137,11807051250633477308448),(139,138555109040186),(140,1139545412074070130),(141,1139543211708637341),(143,12987624843759045001248),(149,1121528814205984994),(150,132505043157008),(151,11585118260682304167978),(155,8634089656823047635058),(159,792356587435803505111870070816),(160,626472923406798690316500459552),(169,202317723639905),(171,932329795529916561),(179,16174973073),(180,1139539363686473843),(181,9298276037814301171767),(182,208915598712892),(184,14905419600110310195234),(185,123698950635536),(187,1117025213838991415),(191,194621209362531),(197,193522167455776),(198,1139540460714762354),(199,8121024567),(203,1121523862712033394),(206,11585037196439035723823),(220,1823976541990764550),(223,76473745654667971388031037),(226,15704883371),(228,5132066186127322813387405420519456),(230,76170812696508422339026977),(232,37480722140563735369343010),(235,138554169499683),(243,4169450602748455542816),(245,26586649251501797787657512950042058790),(247,1139477232688226336),(248,747786514153224225637118779406),(253,8486065290384161300527),(258,58827899101234),(260,56826525286096902824425371630515077126),(266,7627032855660800925121601107083319),(274,747790745615228557737144483887),(276,2312442300355490579888528234397714),(277,9150666037725439057952),(280,31240980303421450062231068343233701551281568808994),(282,626472924070971598440682151969),(287,3245485149207303925595685842772015),(290,139102986346675),(293,58830449360938),(294,8782568114815531384915487118024727),(298,503637012845616319352831089184252593659910),(305,38218550373874499573148265308091768879),(311,124259512541298),(312,132506251116560),(313,123155771768865),(315,794656),(317,1121530463137374361),(318,623997044324487282061497999474),(322,1121519466208043032),(325,8782664678673580119171776286826519),(327,139104395993307),(333,68723436552224),(337,1855515485828022301),(338,2515266397298923014271456770277404),(342,9150548914450796593207),(348,175925887434800),(349,175925887434784),(350,704545),(354,12322906976431190171665),(356,307039356319764441765379637276),(357,3758489632),(360,33801217365467661710479232388333880489371964375074),(368,16617114653136088087164933247317655558),(369,579420621525262547955529220151),(371,307042983687456028022492430370),(372,98531328466168114862940166),(374,14351922699557398528015),(375,1135030261064368161),(376,255944015300691540639463309854056591482684358703644719),(388,11142887389280432676878),(389,2211005499581924213504224828604426),(410,1835062),(415,1747451636638908488),(416,1751918947952836614),(419,487304290122605574901487157182466651111458),(420,136904030470348),(422,183623744045070),(432,247605841542286926641138581510),(434,3991996744684384869592982791661288652735299618),(447,52174227224088951577941800193437548550),(450,1139547608681250930),(452,563012079788089376),(453,76473745587107379573063794),(466,963886882650996851),(469,11806425144171730042905),(473,14942272559708702466054),(481,463901001343385614),(483,188022327492678),(485,188022327394326),(490,1139547609755246806),(503,9187564043225508806808),(504,109411771653779054783848495),(511,911200040096166724809433808943),(519,1540278906014588935),(527,12618694466427324948502),(542,11807051250635356586016),(545,1139531116543705242),(546,8855491059270000443406),(560,62128917282895),(568,23623114784),(575,8120967260),(577,15705358563),(579,15705333875),(588,1360130521329647633),(595,1139531115939446898),(597,8523413693231168536719),(602,9150233609146070204432),(607,13282160193960348811304),(611,1657393389933256751),(613,11806925099258993901600),(614,6774572423133787505700802631188494),(615,563012083009683516),(636,481918149437308975),(637,11806461172968749006865),(639,1135039063196647472),(643,1441214007192518703),(645,1414163272303001611),(651,1139544861982556253),(654,413),(664,11807051250635759288352),(666,12987503185538090393632),(668,66528037625912),(670,247603725516224686323537100806),(671,9150666053128802877545),(685,4243016879570600337430),(689,68727597703259),(692,20771621605576233810990787261303758882),(693,13724936101522781667380),(694,16644243513),(695,139104933027954),(696,136905641074802),(698,139104664330354),(699,1139531664151781490),(700,1035951069262037025),(708,1139543211708227729),(711,206716307144760),(712,206716307046456),(720,8855364976076176875535),(731,16643473465),(732,432),(733,7584096288),(734,226506979418144),(741,1441214007192444960),(742,8486511133002704478250),(747,14315123789751604543522),(751,15089887040847405711394),(753,16711950481),(755,3547451),(757,3186959),(759,3318031),(760,62126433886240),(763,1139547607540146290),(765,30790016974870),(766,3186971),(774,14647165183078376472610),(777,3187043),(778,1080977170736357468),(780,103375628089504463476916294),(785,4026990624),(788,1441288230401343520),(790,3547439),(791,1396182408629731366),(795,109411956121223638827786285),(797,3547447),(800,1035951066040360999),(802,3514715),(812,1139547610761887858),(813,544983387359035417),(816,3318099),(818,9335133493865563725938),(821,1080944184179867760),(825,1666451723256750181),(830,1085466478122246202),(831,3514703),(838,11807033179050565034016),(843,277330306866150144393750110242),(846,16711778457),(853,1441220604195176496),(858,139102919409821),(859,8121122872),(861,420),(867,3416427),(872,32438948806682),(875,68725987041312),(879,34156139337732942140399648),(880,2312442300355490579888528234397719),(885,3449203),(887,9335174029561348718773),(894,1080987066341130273),(896,16711950543),(898,8121024568),(907,277330306866150144393750085666),(927,428),(945,1135039055814598703),(954,927827290380279867),(966,139104597410017),(973,1139547610090455154),(980,481941791085092943),(984,30789479956497),(986,68727060914224),(988,1139547610761625714),(992,56630687948822),(994,1139547610493157490),(995,32342566095827116572925966),(1001,1139547609687883890),(1003,16711868620),(1038,7870322672225898957079418149060642),(1051,76472675437228434505547921),(1054,481917599077490714),(1055,1441182670238515217),(1062,1139547610090717298),(1069,9335169526510470668403),(1075,9298240000211928080416),(1080,1441220604195176480),(1090,1040455773166665935),(1100,9150621011627119288416),(1104,517946946456313882),(1108,68723436568618),(1118,981843547941068858),(1123,11142297321521979711530),(1125,8634067138824910782578),(1126,1441214006924009504),(1128,66524144861216),(1132,11142315338119512449038),(1133,1441184320109936669),(1138,16174973135),(1141,517946396431958042),(1146,3514721),(1149,1139544862318362829),(1151,4026925088),(1152,544997681010171936),(1154,123155503333409),(1155,86322065752122),(1157,16980386013),(1159,131951059501088),(1161,15101190297),(1168,50031738830877),(1169,202317723697169),(1177,37783396502000237560561704),(1181,12765664862997775466522),(1185,123155772473377),(1187,3800385095994014294027),(1191,481918149437284378),(1193,8523418197380954710130),(1195,16175079636),(1196,1360149213027319846),(1198,62126165450784),(1199,136355548889145),(1200,26391433527334),(1203,126454307012669),(1207,1139539363686375538),(1210,9335151511563211866284),(1211,4612167936026800947247),(1214,11806479223651947700256),(1218,136349642784800),(1229,11437499272096421175334),(1232,1693419987324903479),(1236,11142315338119445266446),(1237,1117021357562339383),(1238,136353266909241),(1242,15101231249),(1244,136349642858551),(1246,1139514620849135674),(1256,1121528814205984944),(1262,481935743771099215),(1263,416),(1271,202317723697199),(1277,1117015862554853409),(1280,13355929156955920621615),(1281,1116981226327212048),(1282,4243233054552609906714),(1287,15053101674829869383732),(1289,9298280541963685781730),(1292,131951059410991),(1298,945853786403782712),(1299,3449191),(1302,11437373171306787553299),(1304,221),(1305,2072637),(1309,1121528813870227632),(1314,1117021358501781547),(1323,1053968764360220730),(1324,91277847448039477437923375),(1330,720660613043462279),(1331,9298239938636793921578),(1339,1080992560945946667),(1347,86321730297995),(1361,15101165721),(1362,16711950540),(1369,1121528813870399656),(1374,1139544862251368668),(1379,3514711),(1389,1044962122311319758),(1393,13355924648408021327914),(1411,1135035757279698987),(1414,11437499272096421175318),(1418,1040455773099507846),(1426,16980353181),(1433,14315123789751940145186),(1436,14905419600110645796898),(1440,8486430074260350001227),(1442,16712081633),(1472,1117019159478525991),(1478,9150512881256066572303),(1481,96723363782084074471358512),(1486,136355885269144),(1489,16175079577),(1491,1121530463808970936),(1495,15100747921),(1509,136903090446481),(1510,1139531116342124698),(1534,11437526324480443850790),(1539,1080947483117223969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398165 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x5ac026c3eb0ecd 0x220c46683ab0066 0x9c01681b71152 0x1474326802f0442) (w 0xe92013c0030026 0x2f3409183b70172 0x13dc4f7402d8896 0x163c25e855d054a)) (q (w 0x20242db89a10a0e 0x147437d86d90c9a 0x1ff400188030ffe 0x15c5e680308067) (w 0x23c0e283a500ea 0x1164031883700a6 0x2994139800f05a6 0x1fda018c13b120a))) (q (q (w 0x1fec49d8069060a 0x3e4483810900ee 0xc434e40519006 0x534396803300a2) (w 0x1ff44828273028a 0x166415e873f0c8a 0x107c15640318006 0x1cb40b98baf019e)) (q (w 0x2c3fd87f7058a 0x200c402803102d2 0x1cfc563867f0022 0xa401382bd001e) (w 0x4c00185b90c5a 0x3440c1853c8017 0x156c4ac8293052a 0x281427c8031807a)))) (q (q (q (w 0x18b402581f1036e 0x29435d86eb01fe 0xc2dc863b0442 0x6a019c201057a) (w 0x1aec375884904aa 0xc446c401b857a 0x6c0db8a0509f2 0x18b4100803302d2)) (q (w 0x29435d86eb01fe 0xc2dc863b0442 0x9342ad401b857a 0x21dc53b8031940a) (w 0x2c11080ff0036 0x18b400884910052 0x4c35d86eb0b72 0x54005c0270006))) (q (q (w 0x299a008c0130006 0x9c0258033036e 0x16e431680290016 0x4411080130006) (w 0x99c1f5875e802b 0x14743268b9302d6 0x54008800b0006 0x2c0db80308017)) (q (w 0x16e43168029004e 0x1bac008822101fe 0x4406f80130d76 0x16e431d85e7004e) (w 0x904377400b8026 0x2c001879b015e 0x23d429a86588023 0x172c0f3865509e2))))) (q (q (q (q (w 0x107427886de802b 0x5414887d30f72 0xb4c4a98884802b 0x131c583401b8fae) (w 0x62406b89610022 0x4c10084831002 0x200c28e86d9100a 0x71c4ba40278006)) (q (w 0xc61488599054a 0xc4019c7b51015 0x1adc25e8557047a 0x20242db89a10146) (w 0x4c10087ff0f26 0x147437d8145100a 0xbc00188030ffa 0x9ec4de85f68063))) (q (q (w 0x9c01884ff0ade 0xc005890504e6 0x20140098201005e 0x1b426a834c804f) (w 0x28a017c4991246 0x4c10085b71466 0xbc3964031900a 0xc438087f7136a)) (q (w 0x1cfc36c862d0cfe 0x2c332851d0b72 0x4c40280031006 0x4c1008033004e) (w 0x9e0018803100a 0xc629f818f10f5 0x240401882010449 0x4c00185b90c5a)))) (q (q (q (w 0x21640f788808063 0x13c428b40318062 0xbc414889ef08c2 0x9a435b85070aae) (w 0x8042e682251342 0x1b6432685990016 0x16e4316851d0df6 0x6dc15e873f158e)) (q (w 0xc402580270026 0xacc52c40338006 0x21944378881047e 0xaf402580130066) (w 0x16e431680310276 0x2172018c003004e 0x4c28e89010b7a 0xcc06a88808067))) (q (q (w 0x14e5928abc8067 0x184c306817f0c6d 0xb2202bc6070c12 0x6dc1f884dd0606) (w 0x18e06882ec80c3 0x149402d833f11b2 0x12ec1d7806109ea 0x16e431687050d6e)) (q (w 0x8c202dc9df0d8e 0x268407386b70976 0x1cfc563851d0df6 0x824185406184d2) (w 0x12ec17484f50082 0x5fc2c88a0109be 0x214c2ef86b30cda 0x1cfc56386fb00c2)))))) (q (q (q (q (q (w 0x80446c89df0d8e 0x6dc4ac81870306 0xa5414985b90c5a 0x147432682690a0e) (w 0x54c02d846080c3 0x53a02dc51d0db2 0x214c02b83610cb6 0x184017806f00b6)) (q (w 0x61c14b8293052a 0x256428388d90306 0x166401482690402 0x1b6432682bd0922) (w 0x19fc2dc862d0a3a 0x6dc4ef86c70e7e 0x2b8c42740578096 0xbfc02086b500e6))) (q (q (w 0x1acc2f5817f09be 0xa4c14a85df0bae 0x672034c7b710d2 0x61c0348507049e) (w 0x25640a688d90306 0x15c07a885d0402 0x179c3638013036e 0x16e44ef864d0c5a)) (q (w 0xc424880270a3a 0xc019804b0016 0xdec16c83c68063 0x85c10c8a250e2e) (w 0xaf415981f9033a 0x15e2dc85e70e0a 0xd842eb80630bf5 0x1adc2ab805280c7)))) (q (q (q (w 0xc437e888112be 0xe12018c0030066 0x14e0a085f10522 0x188c47f826103a1) (w 0x13c419687b90522 0x21dc53b8a0109be 0x18b4363802900a6 0x9c00d85b913be)) (q (w 0x120c23b800b0b32 0xc00980310022 0x542fb877a8037 0x17c40e48291052e) (w 0x1ad420e8614802b 0x13c442582ff0cb2 0x20a45008ae30496 0x5443b885914ee))) (q (q (w 0x9c00d89df0d8e 0xc400884770016 0x258200ac0030026 0x8640e882b9049e) (w 0x1ee4148819d02c6 0x1b1c50084f1065a 0x277c125864d0bce 0x12c0db851d0b72)) (q (w 0x4423b8013002a 0x2c00185990062 0x5ac4ae4011804e 0x5628e864d0a62) (w 0x14e4100897710e9 0x220200dc003003e 0x9c00d888304c6 0xffa00dc00302d6))))) (q (q (q (q (w 0x4ec00d88591132 0x1b64019804b057a 0xc00880130a3a 0x25dc02d80608037) (w 0x5ac15e801f0402 0x5142dc862d0052 0x12c009801b0922 0x2c01380110006)) (q (w 0xbec207401f8066 0x24cc38b80430372 0x7f44a78b39043e 0x22a44d0858f03f2) (w 0x22044bb8299025e 0xaf400f88651106 0x1bec39f8ac7036e 0x1244014816b0bce))) (q (q (w 0xcc025851d0036 0x442dc862d004e 0x217a00dc0130006 0x6c00fc859004a) (w 0x9c019804b0026 0x32a00dc0030022 0x1cc1f180190796 0x2ccc176803d0bde)) (q (w 0x93c12881f51672 0x18b43b08219043e 0x22a44a78623158e 0x1ebc39f85b90106) (w 0x25dc0ff829910ca 0x16ec441887714ee 0x4c00d8011004e 0x4400988670006)))) (q (q (q (w 0x15a410c80008033 0x133c21187b5056a 0x5b40a281d709e6 0xaf428e870b0532) (w 0xa4c17085fa8003 0x13dc1bf83610562 0x2f2c41789ef00de 0x25640f88183030e)) (q (w 0x21ac441876305de 0x147436c804b036e 0x16e431680290bce 0x4400d8013057a) (w 0x52c01c8003004e 0x61c12d40258032 0x2a1c1bf80c50063 0x204532866b0076))) (q (q (w 0x7e40fe86fd01f2 0x253c0b682b51432 0x9414c89770002 0x6dc09d814b0072) (w 0x18ec28e870b0096 0x161c00985b90bce 0x4400580270036 0x4c00f80190006)) (q (w 0xc00880190096 0x1d1c0634001804e 0x20c0b6875f0ec2 0x4628e870b0532) (w 0x8ac50c84990969 0x16e43168913175e 0x18a44da8a188033 0x193402381b70032))))))) (q (q (q (q (q (q (w 0x9c00586650a3a 0x5400180130002 0x243a00ac0030026 0x242c3e989b50522) (w 0x54000800b0cca 0xeac02640198006 0x193400080270712 0x6400980150a3a)) (q (w 0x243c1f489b48037 0x6c44182990022 0x40058587004e 0x4600c8003002a) (w 0x5639d81430f01 0x663a181470ecd 0x16c200dc6651369 0xa44551801f8672))) (q (q (w 0x5428382e308aa 0x193400789ab10f6 0x7c1ba40258a3a 0xbc3ba401f88aa) (w 0xa4414b801f0e46 0x23645c682690a0e 0x6c012896f0402 0x1cfc33f800b004e)) (q (w 0x18b428e86d90c9a 0xc00880010b72 0x13c43c6401b8026 0x2c00d856f13de) (w 0x4c000851d0db2 0x111448985a08037 0x6c4da8a19180e 0x9c00580030cca)))) (q (q (q (w 0x6e00980110002 0xd042fd80930da1 0x5fc125804106c2 0x60c2ef85d70d66) (w 0x296446c8959002e 0xa4c14a886b160e 0x80428386ab1726 0x147432680270016)) (q (w 0x6c2dc862d0052 0xc200fc0130006 0x10c1b0802581a6 0x7f4599861302fe) (w 0x22a411f894f03f2 0x220414c8977025e 0x2194441887714ee 0x9c005816b003e))) (q (q (w 0xa42f3863b0276 0xaf400d85b90c5a 0x2e00980030022 0xfac00c89770ebd) (w 0x80400f82670bc6 0x4400d8001004e 0x4600580130006 0x21dc4bb85e31431)) (q (w 0x6c00580111106 0xc01380010026 0xa940c48bfc8003 0x2e3c987ff1002) (w 0x2c4cd80910c81 0x18ec13486230b32 0x23440fe81f90b72 0x152005c1150026))))) (q (q (q (q (w 0x16408f80c10886 0x216c19286b48023 0xd0401d8011023e 0x23ac07c80930766) (w 0x61c0f48b3302e2 0x2c344cd80ff02be 0x2c05582930442 0x16e431d873f11ea)) (q (w 0x7f40fc86bb0dd6 0x188c148801311a2 0xc24382690002 0x2c13b84ca8017) (w 0x2e28e864d04d2 0x188c008c29101ed 0x2c13480010037 0x7e17689a88017))) (q (q (w 0x193400580910995 0xdfa005c2690a3a 0x251c0388b330526 0xd9c516882d05da) (w 0x1edc43480070196 0x7f40fc88731702 0x26b2013c1ff0e82 0x207410f82ed06ce)) (q (w 0x1e1c14b88db09f2 0x7fc4d48741004e 0x21a440482251702 0x4c52287b710f6) (w 0x18ec316851d0c9a 0xc00585b90bce 0x3944d640278002 0x1ec424c898511b2)))) (q (q (q (w 0x18b4003874103fe 0x1ec25540298b72 0x280c0c080c50272 0x1ec44cd8b0d0e82) (w 0x213a017c5b90c76 0x54401681710766 0x29401789b904ca 0xa4c07c80290196)) (q (w 0x8845028291052a 0x21a440484870012 0x4c52287b710f6 0xc00585b90c76) (w 0x1a32014c115004e 0x147432683670022 0x87c127801e805b 0x18b447f84f91666))) (q (q (w 0x1a200fc2610b72 0xabc46c8961002e 0xb44168499003e 0x2024014801b04ca) (w 0x29143db887b10d2 0x1b1c2dc862d0026 0x4001800b13be 0x129a013c0270922)) (q (w 0x253c42780f906da 0xa5c49080090d1a 0x147432680270f0e 0x2c404887b148a) (w 0x2e00980010006 0x295c0a6812d0091 0x401f87fd004f 0x2582014c003057a)))))) (q (q (q (q (q (w 0x34c11480c303f2 0x18bc12d8237012a 0x26840c486b7096e 0x1e4c3ff87fd1002) (w 0x18ec28e86fb04d2 0x1cdc11f402d8b72 0x28c0ff83670af2 0xbe13482bd0276)) (q (w 0xbc1598a5901c1 0xa401685b90c5a 0x413486bb144e 0xc005804b057a) (w 0x15c412402f8026 0xaf409d80e7047e 0x9a4051851d0df6 0xc602584f902c6))) (q (q (w 0x5c037818300c5 0x1e9c43088250067 0xa4c52c88d912c2 0xaf401882b3052a) (w 0x6dc2dc862d04d2 0xa4016802f0096 0x1cfc35d8ac7144e 0x12c15e80010a46)) (q (w 0x9a400980030016 0x29940ab8b14805f 0x121c0568051018a 0xd9c00040318006) (w 0xee45e84d88073 0xb5427884771196 0x14cc1b68b2515b6 0xe43fb80010006)))) (q (q (q (w 0x13c423b803a8083 0xa9c0c6802b0896 0x10433e82110aee 0x12b401880390fee) (w 0x9cc0a689a10e5a 0x3c09d87fd120a 0x191435d804b057a 0x1b1c28e86fb0e7e)) (q (w 0xbc001800113be 0x85c085402b8016 0xa4427884f91402 0x464018c5af0b56) (w 0xbec1e3403b8236 0x2684512871706f6 0x106134851d0df6 0x86402080571041))) (q (q (w 0x13e40fc8163042e 0x9a402582bd0146 0x148c01d80110083 0x12c24889df0d8e) (w 0x124429180408023 0x1df43b480328077 0xa5c14988d912c2 0x3401d82b3052a)) (q (w 0xfc008894306ce 0x9a4017802b036e 0x1cfc563804b057a 0x2c00085b90c5a) (w 0x13e2006c0130006 0x4601f82210562 0x2c9416a85750061 0x27ec07a801106da))))) (q (q (q (q (w 0x277c363800d1012 0x4001800b0096 0xdbc391400b8026 0x193413888db003a) (w 0x2c009851d0f62 0x1d02006c2690002 0x48a00ec1ff06de 0x11540aa8957077a)) (q (w 0xa4414b80f90f0e 0x40058009140a 0xc006887b1012 0x5dc00d40098026) (w 0x1a345d789b88037 0x6c3c3829711b6 0x202428e864d0012 0x40058013001a))) (q (q (w 0x545d780048013 0xdbc011874e800b 0xc4171400d9746 0x277c36384551746) (w 0x142398030802b 0xfc35b8557002a 0x14744ef864d0d8e 0x3400780030026)) (q (w 0x9a4000800b0012 0x2e8c5ce8030800b 0x21ec07a801108aa 0x344ef80050d8e) (w 0x4c0058009001e 0xd22002c0010006 0x90412283850fae 0x231a004c79b015e)))) (q (q (q (w 0xfba005c1af03f2 0x14540d0869d0fae 0x1314252812b1566 0xecc0df8846802b) (w 0xa4c0f48b3911d6 0xb2c0af8189030e 0x16e431d899b0c46 0x1aec375822101fe)) (q (w 0x1405580010026 0xd04157850a8037 0x32c0698a2d0152 0x1eac3af881d07c6) (w 0x18b40c4802104ba 0x3fc2dc85e70c76 0x99c35d86eb0442 0x36402e88468043))) (q (q (w 0x5c09c83b301ba 0x23644b0815100ce 0xa54157896702e2 0x20f427c80f90522) (w 0x21b43d3875d036e 0x98413382650042 0xc11080ff0036 0x1aec37585b90c5a)) (q (w 0x2400980050156 0x2600280030906 0x132c39a85890061 0x97c3d8827710ae) (w 0x54243856f0f8a 0x1b1c0098009098a 0x2ac28e89df0c9a 0x2600280010006)))))))) (q (q (q (q (q (q (w 0x1400184870029 0x2d1400440158002 0xb42004c0050002 0x295c40080290016) (w 0x148c3c987ff0026 0x12c2c385990002 0x289c2dc862d0006 0x2400286bb0dd6)) (q (w 0x289c0148012802f 0x81200dc0090d76 0x5c110801b0562 0x5e00480030096) (w 0x5c006803f0025 0xc2200dc0090002 0xa2c12e801303da 0x228414480f902c2))) (q (q (w 0x88400d82b50562 0x179c3758673001a 0x16e435d862d0c76 0x5c147800f0006) (w 0xe2a006c0090002 0x2bc1d8824507aa 0x120c006884d0f36 0x2400780050006)) (q (w 0x23ea00ac015001b 0x2a9411a40179462 0x131400a856f002e 0x40028009001a) (w 0x4c01a8117000b 0x18b428e864d087a 0xc00285b90c76 0xb2c14f83648013)))) (q (q (q (w 0x289c28e864d0576 0x9941a3400d8d76 0x624005800d04c2 0x200c52b88011016) (w 0x429187930ffe 0x1aec51385b90c5a 0x1aa006c003000a 0xd443e886d0042)) (q (w 0x242c38013001a 0x142dc862d0c76 0x9c00940098006 0x2415e80010ffa) (w 0x3600186bb144e 0x18ec00680350025 0x12c00285b90c5a 0x122006c0030012))) (q (q (w 0x40068a5706c6 0x4c00186bb144e 0xd02006c009057a 0x62440e850b145a) (w 0x21f4436806b0532 0x3fc05280350f56 0x2415e800d0442 0x18ec2f386eb0026)) (q (w 0x142dc86bb0c5a 0x7ec40440098006 0x1b82006c0051016 0x95c12d829f03fa) (w 0x147432682bb0596 0x16da00ac5b90c76 0x99c3a780ab07d6 0x4c0c4800b002a))))) (q (q (q (q (w 0x1ffc40188011016 0x16e431680090f26 0x1a7200ac003000a 0x9a4050401786be) (w 0x1443a88890312 0x2400184830026 0x7c1b381128037 0x21c434687b70043)) (q (w 0x6c14c816d12fa 0x193421e870b0002 0x5400180050a3a 0x207412b401b8026) (w 0x251c03882ed06c2 0x32c4728a2d105e 0x24241826f0162 0x21ac3dd80010c76))) (q (q (w 0x29640fe800b0312 0x16e4316801510fa 0x1458388750786 0x20ba005c0130006) (w 0x1c1b380cb0f52 0x2c42889210f12 0x21d452c81ff0e86 0x16e4316887d160e)) (q (w 0x4c00a8003000a 0x2082003c0010036 0x13e40b1801f08e2 0x120c05888e500be) (w 0x2400d80010d42 0x4c385829902da 0x1474326800710e2 0x1d7a005c0150006)))) (q (q (q (w 0x1b5c3ac4023802e 0x17f401e8079002e 0x87c1278b331352 0x8c4a784f902c6) (w 0xa640b685b90c5a 0x98414d80830e16 0x5e28e864d10e2 0x8e42b86d71091)) (q (w 0x7c41086d7103d 0x5c01184f902c6 0xa640b688710016 0x1934000801b000e) (w 0x54001851d0e16 0x2d1400040078026 0x1e00d80070017 0x24009802d1011))) (q (q (w 0x1c001804b057a 0x140e68888802b 0x4ec0c481ea802f 0x98c439401b857a) (w 0x25dc15a801b10aa 0x4c00b829902da 0x1c2c0008523002a 0x12c15e813b0a3a)) (q (w 0x59a00ac0070006 0x25c08040178162 0x108c3e0810513ba 0x1bc03880170ff6) (w 0x1cb401c87f70f8e 0x202c3fe814d028a 0x43c980131002 0x1cfc32280090906)))))) (q (q (q (q (q (w 0xc02582bd000a 0x7aa00ac015000e 0x29640c482b3056a 0xaf409d886b10ea) (w 0x92c5a08102802f 0x5fc0a283670086 0x184c2fe88550e72 0x58c10f8b330036)) (q (w 0x4bc4a782b503fe 0xa640b689771152 0x5400981b7002e 0x1c2c00480010096) (w 0x16e42f3862d0a3a 0x260038003000a 0x8fa006c00d0025 0x218c43e887b0532))) (q (q (w 0xad40b681ea802b 0x5400b8a590532 0x5615e813b0312 0x21b443a80a712ed) (w 0x18b428e870b002a 0x14000800d0b72 0x4c00480070006 0x217a003c0090016)) (q (w 0x1a84326897d0316 0x1a32004c0050a3a 0x1edc14c88710042 0x2ac00488691112) (w 0x428e864d087a 0x260098003000a 0x193440484fb04e1 0x2400980010a3a)))) (q (q (q (w 0x4fc04288888017 0x193400980090016 0x2600280010a3a 0x9a40078ba305c5) (w 0x1c140cc89608017 0x1862006c26b0306 0x2ce438b866105f6 0x167c23f400f83f2)) (q (w 0x2b1c1fa800f0146 0x15942b389a10e7e 0x147437d82690b1e 0x3c2b187fa801f) (w 0x1ffc40587fd022e 0x1c24885230f26 0x4c15e80050002 0xb34507400f8012))) (q (q (w 0x8640fc86970bbe 0x15aa00ac4f90146 0x1b0c37b84bf059a 0x5414a82930bbe) (w 0x217c4d0858f001a 0x147437d87bb10d6 0xdfa006c1b704d2 0x560bf8043004a)) (q (w 0x5b40b185df0d66 0x4bc0fc81fd129e 0x344bb82991152 0x9a400781b7007e) (w 0x1c2c00384910a46 0x16e42f3863b0a3a 0x4c15e80050002 0x3600480030096))))) (q (q (q (q (w 0x7f44a786130029 0x4459982b503f2 0x29144bb8299025e 0x202443488890f6e) (w 0x1c248804b001a 0x142dc85e70c76 0x4c00482bd0006 0x1c5d18214801b)) (q (w 0x16e431d851d0df6 0xaf4000873f158e 0x62007c00d0012 0x140068ba306de) (w 0x1332008c0010012 0x1ccc0978099008a 0x4dc0db894f09f2 0x2c39787250752))) (q (q (w 0x7fc1b1836f12ae 0x4414c86ab02da 0x1934134800f007e 0x16e42f3851d0e16) (w 0x2415e873f0cfe 0x4001800d0026 0x21ec00e89768013 0x3400488091112)) (q (w 0x400180050026 0x7dc13e87428013 0x121c43882cb107e 0x2e28e864d1426) (w 0x1eec14a82e71401 0x7dc14d88ff10fa 0x15c416a83291476 0x97c1308265174e)))) (q (q (q (w 0x277c36380ab0016 0x284c24384770a46 0x1c00280010026 0x9f2005c0030012) (w 0x5340cb872d0cfa 0x121c26287fd120a 0x1c00280011426 0x3600580030012)) (q (w 0xbbc0a5836d0509 0x27440fb897710be 0x1b1c0068a0109e2 0x11dc005804b13be) (w 0x1400080131426 0xe00480070006 0xc0008b450011 0x1dbc14b85f08003))) (q (q (w 0x43ed87ed00ca 0x16ec3f640038026 0xc00087e50002 0x13a001c001006e) (w 0xa8c3b740058002 0x1f6c032856d0a3a 0x140018ba30002 0xcd2002c001006e)) (q (w 0xc0028b450002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h32 h55 h59 h61 h79 h95 h97 h104 h108 h114
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u108 (R u104 (R u98 Z1836 98) 104) 108)
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398165 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4059 u93 93),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u32 Z1191 32),Z2294,Z3446⟩,⟨⟨(R Z349 u87 87),Z4163,(R Z349 u87 87),(R Z349 u87 87)⟩,Z1452,Z2525,Z3697⟩,⟨(R Z639 u15 15),Z1854,Z2769,Z3861⟩,⟨Z917,Z2074,(R Z3015 u114 114),Z3956⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4105,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1248,Z2331,Z3524⟩,⟨(R u65 Z440 65),(R u32 Z1515 32),Z2623,Z3758⟩,⟨Z719,(R Z1899 u97 97),(R Z2805 u114 114),Z3895⟩,⟨(R u82 Z998 82),(R Z2111 u97 97),(R Z3198 u61 61),Z3998⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4123,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1319 82),Z2359,Z3593⟩,⟨(R Z509 u66 66),(R u32 Z1632 32),Z2671,Z3799⟩,⟨Z790,(R u98 Z1950 98),(R (R Z2934 u59 59) u61 61),Z3916⟩,⟨Z1048,Z2170,(R u63 (R u32 Z3268 32) 63),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R u32 Z1395 32),(R u63 Z2390 63),Z3637⟩,⟨(R u79 Z551 79),Z1764,Z2732,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u104 Z2041 104),Z2972,Z3936⟩,⟨(R u82 Z1115 82),(R u108 Z2256 108),Z3333,(R Z4039 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4063 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u32 Z1199 32),(R Z2302 u61 61),Z3471⟩,⟨⟨(R u104 Z386 104),Z4167,(R u104 Z386 104),(R u104 Z386 104)⟩,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R u79 Z648 79),Z1868,Z2781,Z3868⟩,⟨Z935,Z2086,Z3086,Z3960⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1260,Z2336,Z3540⟩,⟨(R u65 Z447 65),Z1546,(R (R Z2645 u119 119) u123 123),Z3762⟩,⟨Z723,Z1905,(R Z2881 u55 55),(R Z3900 u87 87)⟩,⟨(R u82 Z1012 82),Z2117,Z3222,Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1331 82),Z2364,Z3602⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),Z2682,Z3805⟩,⟨Z795,Z1976,Z2948,Z3921⟩,⟨(R u18 Z1077 18),(R (R Z2193 u44 44) u59 59),(R u63 Z3272 63),(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z304,Z4149,Z304,Z304⟩,(R u32 Z1401 32),Z2435,Z3644⟩,⟨Z568,Z1769,(R Z2749 u119 119),Z3835⟩,⟨(R u82 (R u65 Z862 65) 82),(R u104 Z2051 104),Z2989,Z3941⟩,⟨Z1130,(R u108 Z2265 108),Z3341,(R Z4044 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4083,Z88,Z88⟩,Z1227,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z406,Z1500,Z2594,Z3724⟩,⟨(R u79 Z659 79),Z1881,Z2788,Z3878⟩,⟨(R (R Z964 u87 87) u91 91),Z2094,(R (R Z3096 u44 44) u59 59),(R Z3984 u91 91)⟩⟩,⟨⟨⟨Z158,Z4114,Z158,Z158⟩,Z1288,Z2343,Z3559⟩,⟨Z455,(R u32 Z1618 32),Z2653,Z3773⟩,⟨(R u79 Z761 79),(R u104 (R u98 Z1932 98) 104),(R u104 Z2901 104),Z3907⟩,⟨Z1031,(R u108 (R u98 Z2145 98) 108),(R (R Z3227 u125 125) u128 128),Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4132,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1344,Z2369,Z3616⟩,⟨Z528,(R u34 (R Z1729 u2 2) 34),(R (R Z2699 u100 100) u114 114),Z3810⟩,⟨(R u79 Z804 79),(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),Z3926⟩,⟨(R u18 Z1089 18),(R u108 Z2200 108),Z3318,(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z319,Z4155,Z319,Z319⟩,(R u32 Z1407 32),(R (R Z2460 u40 40) u44 44),Z3661⟩,⟨(R u108 Z600 108),Z1791,Z2753,Z3842⟩,⟨(R u18 (R Z900 u2 2) 18),(R u104 (R Z2058 u100 100) 104),Z2994,(R Z3945 u93 93)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u108 (R Z2273 u100 100) 108),Z3422,(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4097,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1236,(R Z2327 u125 125),Z3503⟩,⟨(R u1 Z423 1),(R u32 Z1504 32),(R (R Z2615 u55 55) u59 59),Z3741⟩,⟨Z702,Z1892,Z2795,Z3883⟩,⟨(R u18 Z983 18),Z2102,Z3177,Z3994⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4119,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,(R u18 Z1299 18),Z2354,Z3577⟩,⟨Z486,(R u32 (R Z1628 u31 31) 32),Z2657,Z3789⟩,⟨(R (R u79 Z772 79) u111 111),(R u104 (R u98 Z1943 98) 104),Z2921,Z3912⟩,⟨Z1039,(R u108 (R u98 Z2154 98) 108),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4014⟩⟩,⟨⟨⟨Z249,Z4137,Z249,Z249⟩,(R (R Z1364 u31 31) u59 59),Z2375,Z3620⟩,⟨(R u79 Z539 79),Z1751,(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨(R u79 Z810 79),Z1997,Z2966,Z3931⟩,⟨(R u82 Z1108 82),(R u108 Z2250 108),Z3324,(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z333,Z4159,Z333,Z333⟩,Z1436,Z2499,Z3682⟩,⟨Z618,(R (R Z1796 u97 97) u100 100),Z2762,Z3854⟩,⟨(R u82 Z906 82),(R u104 (R Z2063 u100 100) 104),Z3001,Z3951⟩,⟨(R u32 Z1184 32),Z2283,Z3434,(R Z4054 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4060 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1192,(R Z2297 u61 61),Z3447⟩,⟨⟨Z361,Z4164,Z361,Z361⟩,Z1453,(R (R Z2537 u97 97) u114 114),Z3703⟩,⟨(R Z640 u15 15),Z1855,Z2776,Z3862⟩,⟨Z922,Z2076,(R Z3016 u114 114),Z3957⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1251,Z2332,Z3536⟩,⟨(R u65 Z441 65),(R u32 Z1516 32),(R (R Z2641 u119 119) u123 123),Z3759⟩,⟨Z720,(R Z1900 u97 97),Z2859,Z3896⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),(R Z3199 u61 61),Z3999⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4124,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1322 82),Z2361,Z3594⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),Z2673,Z3800⟩,⟨(R u32 Z791 32),Z1958,(R (R Z2935 u59 59) u61 61),Z3917⟩,⟨(R (R Z1070 u87 87) u93 93),Z2183,(R u63 Z3269 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨Z288,Z4143,Z288,Z288⟩,Z1398,(R u63 Z2394 63),Z3639⟩,⟨(R u79 Z556 79),Z1765,Z2745,Z3831⟩,⟨(R u18 (R u1 Z838 1) 18),(R u104 Z2045 104),Z2975,Z3937⟩,⟨(R u82 Z1119 82),(R u108 Z2259 108),Z3335,(R Z4040 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4064 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1200 32),Z2307,Z3488⟩,⟨(R u104 Z395 104),(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨Z651,Z1874,Z2782,Z3873⟩,⟨Z937,Z2089,(R (R Z3092 u44 44) u59 59),(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1271,Z2339,Z3542⟩,⟨(R u65 Z449 65),(R (R Z1547 u93 93) u96 96),(R (R Z2646 u119 119) u123 123),Z3763⟩,⟨(R u95 (R u79 Z753 79) 95),(R u34 Z1910 34),(R (R Z2883 u40 40) u55 55),(R Z3901 u91 91)⟩,⟨Z1023,(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4129,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1332 82),Z2365,Z3613⟩,⟨Z520,(R u34 Z1719 34),Z2691,Z3806⟩,⟨(R u32 Z796 32),(R (R Z1979 u40 40) u55 55),Z2958,(R Z3922 u87 87)⟩,⟨(R u18 Z1081 18),(R (R Z2195 u44 44) u59 59),(R u63 (R u32 Z3273 32) 63),(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z306,Z4151,Z306,Z306⟩,Z1403,(R (R Z2456 u40 40) u44 44),Z3649⟩,⟨(R Z588 u44 44),Z1770,(R (R Z2750 u119 119) u125 125),Z3837⟩,⟨(R u82 (R u65 Z864 65) 82),(R u104 Z2052 104),Z2990,Z3942⟩,⟨Z1132,(R u108 Z2268 108),Z3382,(R Z4045 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4085,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1229 u87 87) u96 96),(R Z2324 u111 111),Z3495⟩,⟨(R u1 Z417 1),(R u32 Z1501 32),Z2597,Z3733⟩,⟨(R Z669 u93 93),Z1886,Z2789,Z3880⟩,⟨Z970,Z2096,(R u108 Z3111 108),(R Z3985 u93 93)⟩⟩,⟨⟨⟨Z159,Z4115,Z159,Z159⟩,(R u18 Z1290 18),Z2344,Z3572⟩,⟨Z460,(R u32 Z1620 32),Z2654,Z3774⟩,⟨(R u95 (R u79 Z762 79) 95),(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128),Z3908⟩,⟨Z1032,(R u98 Z2148 98),(R Z3228 u125 125),Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4133,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1349,Z2370,Z3617⟩,⟨Z532,(R u98 Z1739 98),Z2700,Z3813⟩,⟨(R u79 Z805 79),(R u104 Z1985 104),(R Z2963 u125 125),Z3928⟩,⟨(R u18 Z1094 18),(R u108 Z2205 108),Z3319,(R Z4030 u87 87)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4156,(R Z322 u15 15),(R Z322 u15 15)⟩,(R u32 Z1411 32),(R u108 (R u104 Z2472 104) 108),Z3665⟩,⟨(R u108 Z601 108),Z1792,Z2755,Z3847⟩,⟨(R u82 Z901 82),(R u104 (R Z2059 u100 100) 104),Z2995,Z3947⟩,⟨(R (R Z1154 u31 31) u55 55),(R u108 (R Z2275 u100 100) 108),Z3424,(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4101,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1239,(R (R Z2328 u111 111) u125 125),Z3512⟩,⟨(R u1 Z424 1),Z1507,(R (R Z2616 u55 55) u59 59),Z3745⟩,⟨Z703,Z1893,Z2799,Z3884⟩,⟨(R u18 Z985 18),Z2103,Z3194,Z3995⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,(R u18 Z1303 18),Z2356,Z3579⟩,⟨Z492,(R u32 (R Z1629 u31 31) 32),Z2664,Z3791⟩,⟨Z777,(R u104 (R u98 Z1944 98) 104),Z2922,Z3913⟩,⟨Z1043,(R u108 (R u98 Z2157 98) 108),(R u63 Z3265 63),Z4015⟩⟩,⟨⟨⟨Z261,Z4138,Z261,Z261⟩,(R (R Z1366 u31 31) u59 59),Z2377,Z3632⟩,⟨(R u79 Z543 79),Z1752,(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z814,(R (R Z2010 u111 111) u119 119),Z2968,Z3932⟩,⟨(R u82 Z1109 82),(R u108 Z2252 108),Z3325,(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1440,Z2511,Z3683⟩,⟨Z628,(R u34 Z1802 34),Z2763,Z3858⟩,⟨(R u82 Z907 82),Z2064,Z3003,Z3952⟩,⟨Z1186,Z2285,Z3437,(R Z4055 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4061 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1196 32),(R Z2299 u61 61),Z3451⟩,⟨⟨Z380,Z4165,Z380,Z380⟩,Z1455,(R (R Z2538 u97 97) u114 114),Z3704⟩,⟨(R u79 Z645 79),Z1866,Z2778,Z3863⟩,⟨Z926,Z2077,(R Z3017 u114 114),Z3958⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4108,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1254,Z2333,Z3538⟩,⟨(R u65 Z443 65),Z1525,(R (R Z2642 u119 119) u123 123),Z3760⟩,⟨Z721,(R Z1901 u97 97),Z2872,Z3898⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),(R Z3200 u61 61),Z4000⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4125,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1323 82),Z2362,Z3595⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),Z2678,Z3801⟩,⟨(R u32 Z793 32),Z1971,(R (R Z2938 u59 59) u61 61),Z3918⟩,⟨(R (R Z1071 u87 87) u93 93),Z2185,(R u63 Z3270 63),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4145,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1399 32),(R u63 Z2396 63),Z3641⟩,⟨(R Z562 u91 91),Z1766,(R (R Z2747 u119 119) u125 125),Z3832⟩,⟨(R u18 (R u1 Z840 1) 18),(R u104 Z2046 104),Z2977,Z3938⟩,⟨(R u82 Z1120 82),(R u108 Z2261 108),Z3337,(R Z4041 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1202 32),Z2309,Z3489⟩,⟨(R u104 Z399 104),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),Z3721⟩,⟨Z653,Z1877,Z2783,Z3874⟩,⟨Z938,Z2091,(R Z3093 u59 59),(R Z3982 u87 87)⟩⟩,⟨⟨⟨Z139,Z4112,Z139,Z139⟩,(R (R Z1282 u91 91) u93 93),Z2341,Z3543⟩,⟨(R u65 Z450 65),(R (R Z1548 u93 93) u96 96),Z2647,Z3764⟩,⟨(R u95 (R u79 Z756 79) 95),(R u34 Z1911 34),(R (R Z2884 u40 40) u55 55),(R Z3902 u93 93)⟩,⟨Z1025,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4130,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1334 82),Z2367,Z3614⟩,⟨Z521,(R u34 Z1720 34),(R (R Z2696 u100 100) u114 114),Z3808⟩,⟨(R u32 Z797 32),(R (R Z1982 u40 40) u55 55),(R (R Z2959 u123 123) u125 125),(R Z3923 u91 91)⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),(R u63 (R u32 Z3274 32) 63),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z310,Z4153,Z310,Z310⟩,Z1404,(R Z2458 u44 44),Z3651⟩,⟨(R Z590 u44 44),Z1789,(R Z2751 u125 125),Z3839⟩,⟨(R u82 (R u65 Z866 65) 82),(R u104 Z2053 104),Z2991,(R Z3943 u87 87)⟩,⟨Z1141,(R u108 (R Z2270 u100 100) 108),Z3384,(R Z4046 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4091,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1230 u87 87) u96 96),(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨(R u1 Z420 1),(R u32 Z1502 32),Z2598,Z3735⟩,⟨Z671,Z1887,Z2793,Z3881⟩,⟨(R u18 Z973 18),Z2097,(R u108 Z3117 108),(R Z3986 u93 93)⟩⟩,⟨⟨⟨Z172,Z4116,Z172,Z172⟩,(R u18 Z1293 18),Z2345,Z3574⟩,⟨Z471,(R u32 Z1623 32),Z2655,Z3784⟩,⟨(R u95 (R u79 Z764 79) 95),(R u98 Z1937 98),Z2912,Z3909⟩,⟨Z1037,(R u98 Z2151 98),(R Z3229 u128 128),Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4135,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1355,Z2371,Z3618⟩,⟨(R Z533 u15 15),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u114 114),Z2710,Z3817⟩,⟨(R u79 Z807 79),(R u104 Z1988 104),(R (R Z2964 u123 123) u125 125),Z3929⟩,⟨(R u82 Z1103 82),Z2211,Z3321,(R Z4031 u87 87)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4157,(R u79 Z328 79),(R u79 Z328 79)⟩,(R u32 Z1412 32),(R u108 (R u104 Z2479 104) 108),Z3670⟩,⟨(R u108 Z607 108),(R (R Z1794 u97 97) u100 100),Z2756,Z3848⟩,⟨(R u82 Z902 82),(R u104 (R Z2060 u100 100) 104),Z2997,Z3949⟩,⟨(R (R Z1155 u31 31) u55 55),Z2276,Z3427,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4103,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1245,Z2329,Z3517⟩,⟨(R u1 Z426 1),Z1510,(R (R Z2619 u55 55) u59 59),Z3749⟩,⟨Z705,Z1894,(R Z2802 u114 114),Z3885⟩,⟨Z995,Z2106,Z3195,Z3996⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4121,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1306 18),Z2357,Z3589⟩,⟨Z497,(R u32 (R Z1630 u31 31) 32),Z2665,Z3792⟩,⟨Z788,(R u98 Z1948 98),Z2932,Z3914⟩,⟨Z1044,(R u108 (R u98 Z2158 98) 108),(R u63 Z3266 63),Z4016⟩⟩,⟨⟨⟨Z275,Z4139,Z275,Z275⟩,(R (R Z1367 u31 31) u59 59),(R u63 Z2385 63),Z3633⟩,⟨(R u79 Z545 79),Z1754,(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z818,(R u104 Z2039 104),Z2969,Z3934⟩,⟨(R u82 Z1113 82),(R u108 Z2253 108),Z3327,(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4161,(R u79 Z341 79),(R u79 Z341 79)⟩,(R (R Z1441 u91 91) u96 96),Z2512,Z3684⟩,⟨Z637,(R (R Z1824 u40 40) u44 44),Z2767,Z3859⟩,⟨(R u82 Z910 82),Z2065,Z3004,Z3953⟩,⟨(R u32 Z1187 32),Z2289,Z3441,(R Z4056 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4062 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1197 32),(R Z2300 u61 61),Z3469⟩,⟨⟨(R u104 Z383 104),Z4166,(R u104 Z383 104),(R u104 Z383 104)⟩,Z1464,(R (R Z2539 u97 97) u114 114),Z3706⟩,⟨(R u79 Z646 79),Z1867,Z2779,Z3866⟩,⟨Z934,Z2080,Z3071,Z3959⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4109,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1259,Z2335,Z3539⟩,⟨(R u65 Z446 65),Z1545,(R Z2644 u123 123),Z3761⟩,⟨Z722,(R Z1903 u97 97),(R (R Z2880 u40 40) u55 55),Z3899⟩,⟨(R u82 Z1009 82),(R Z2115 u97 97),(R Z3201 u61 61),Z4005⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4127,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1325 82),Z2363,Z3596⟩,⟨Z515,(R u34 (R u1 Z1668 1) 34),Z2680,Z3803⟩,⟨(R u32 Z794 32),Z1973,Z2946,Z3920⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),(R u63 (R u32 Z3271 32) 63),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z300,Z4147,Z300,Z300⟩,(R u32 Z1400 32),(R u63 Z2399 63),Z3642⟩,⟨Z565,Z1768,(R (R Z2748 u119 119) u125 125),Z3833⟩,⟨(R u82 (R u65 Z859 65) 82),(R u104 Z2047 104),Z2978,Z3939⟩,⟨(R u82 Z1121 82),(R u108 Z2262 108),Z3339,(R Z4042 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4081,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1224,Z2320,Z3491⟩,⟨Z400,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3722⟩,⟨(R u79 Z657 79),Z1880,Z2787,Z3875⟩,⟨Z940,Z2093,(R (R Z3094 u44 44) u59 59),(R Z3983 u91 91)⟩⟩,⟨⟨⟨Z146,Z4113,Z146,Z146⟩,(R (R Z1283 u91 91) u93 93),Z2342,Z3553⟩,⟨(R u65 Z452 65),(R u32 Z1617 32),Z2652,Z3765⟩,⟨(R u95 (R u79 Z758 79) 95),(R u34 Z1922 34),(R u104 Z2897 104),Z3906⟩,⟨Z1027,(R u34 Z2134 34),(R (R Z3226 u125 125) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4131,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1343,Z2368,Z3615⟩,⟨Z522,(R u34 Z1723 34),(R (R Z2697 u100 100) u114 114),Z3809⟩,⟨(R Z799 u15 15),(R (R Z1983 u40 40) u55 55),(R (R Z2960 u123 123) u125 125),(R Z3924 u93 93)⟩,⟨(R u18 Z1087 18),(R u108 Z2198 108),Z3317,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z316,Z4154,Z316,Z316⟩,(R u32 Z1406 32),(R Z2459 u40 40),Z3654⟩,⟨(R u108 Z595 108),Z1790,(R (R Z2752 u119 119) u125 125),Z3841⟩,⟨(R u18 Z891 18),(R u104 Z2057 104),Z2992,(R Z3944 u91 91)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u108 (R Z2271 u100 100) 108),Z3388,(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4093,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1235,(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨(R u1 Z421 1),(R u32 Z1503 32),Z2604,Z3739⟩,⟨Z692,Z1888,Z2794,Z3882⟩,⟨(R u18 Z981 18),Z2100,(R (R Z3119 u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,(R u18 Z1297 18),Z2348,Z3575⟩,⟨Z472,(R u32 (R Z1627 u31 31) 32),Z2656,Z3787⟩,⟨(R u95 (R u79 Z767 79) 95),(R u104 (R u98 Z1942 98) 104),Z2920,Z3910⟩,⟨Z1038,(R u98 Z2152 98),(R u63 Z3235 63),Z4013⟩⟩,⟨⟨⟨Z244,Z4136,Z244,Z244⟩,(R (R Z1363 u31 31) u59 59),Z2374,Z3619⟩,⟨(R Z534 u15 15),Z1746,Z2719,Z3823⟩,⟨(R u79 Z808 79),(R u104 Z1991 104),Z2965,Z3930⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3323,(R Z4032 u87 87)⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4158,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u32 Z1413 32),Z2488,Z3680⟩,⟨Z612,(R (R Z1795 u97 97) u100 100),Z2757,Z3849⟩,⟨(R u82 Z903 82),(R u104 (R Z2062 u100 100) 104),Z2998,Z3950⟩,⟨Z1182,Z2281,Z3428,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1247,Z2330,Z3521⟩,⟨(R u65 Z437 65),(R u32 Z1513 32),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨Z718,Z1898,(R Z2804 u114 114),Z3886⟩,⟨(R u82 Z997 82),Z2109,Z3196,Z3997⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4122,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1316 82),Z2358,Z3591⟩,⟨Z498,(R u32 (R Z1631 u31 31) 32),Z2670,Z3794⟩,⟨(R u32 Z789 32),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z3915⟩,⟨Z1046,(R u98 Z2160 98),(R u63 Z3267 63),(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨Z276,Z4140,Z276,Z276⟩,Z1394,(R u63 Z2388 63),Z3635⟩,⟨Z547,Z1763,(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u104 Z2040 104),Z2971,Z3935⟩,⟨(R u82 Z1114 82),(R u108 Z2255 108),Z3328,(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4162,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R Z1442 u91 91) u96 96),Z2513,Z3686⟩,⟨Z638,Z1852,Z2768,Z3860⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2070,(R Z3013 u114 114),Z3955⟩,⟨(R u32 Z1190 32),Z2291,Z3445,(R Z4057 u93 93)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
