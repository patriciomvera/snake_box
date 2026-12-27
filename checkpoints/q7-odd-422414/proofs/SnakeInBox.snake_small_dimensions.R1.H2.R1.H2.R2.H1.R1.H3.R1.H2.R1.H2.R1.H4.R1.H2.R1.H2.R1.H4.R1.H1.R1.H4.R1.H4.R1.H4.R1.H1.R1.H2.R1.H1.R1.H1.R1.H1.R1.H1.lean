import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 30239724199943) (lf 7315529805) (lf 131957301805228)) (node (lf 96216999387271) (lf 11879686285) (lf 1089990970954121427) (lf 25636634718)) (node (lf 87421443301511) (lf 7852236853) (lf 120960977551514) (lf 3277113)) (node (lf 85837127663781805736280084) (lf 103916332548268) (lf 1612345848116297798) (lf 3539307))) (node (node (node (lf 11208351879) (lf 1917034) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 5033746447) (lf 63228563054643)) (node (lf 114910844559497) (lf 97318524477583) (lf 16443482325) (lf 3449251)) (node (lf 84628054252200188107210760) (lf 1396146674501828630) (lf 123709890977997) (lf 3162443)) (node (lf 8117414157133615890572) (lf 1630279) (lf 66528037642281) (lf 3539321))) (node (node (node (lf 2885804043) (lf 136355146301546) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 53331750395921) (lf 7852679253)) (node (lf 10403094675) (lf 132503030833297) (lf 14430126230) (lf 3178785)) (node (lf 32437673615379) (lf 66524279119897) (lf 778331) (lf 3490135)) (node (lf 18144022470673) (lf 5436416071) (lf 1117024664621220008) (lf 1179664))) (node (node (lf 95118293082253) (lf 129204361715851) (lf 63228026200147) (lf 13872528070709319761976)) (node (lf 1237015) (lf 102816485367955) (lf 53332287234073) (lf 3309867)) (node (lf 120407060603019) (lf 1414163272303001642) (lf 15101296800) (lf 3162467)) (node (lf 123705863954585) (lf 7181279307) (lf 129207784521898) (lf 1277980)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 10847144907794660253702) (lf 14832738507) (lf 13577380161132188991536)) (node (lf 711647915559436422) (lf 15906218125) (lf 1744981) (lf 8658034801)) (node (lf 118209782161559) (lf 16443154611) (lf 53332555817037) (lf 3473723)) (node (lf 121506572230805) (lf 1499311) (lf 128108608643271) (lf 3408241))) (node (node (node (lf 13356032135) (lf 123159664394326) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 1504253957554880526) (lf 1666395090623021106)) (node (lf 7674638256168252850316) (lf 26941189365777) (lf 1761367) (lf 3383707)) (node (lf 101715631349909) (lf 101717107957927) (lf 123709890928797) (lf 3408207)) (node (lf 18144022421519) (lf 6912925767) (lf 136905372803303) (lf 3391869))) (node (node (lf 10403029131) (lf 32438747488267) (lf 123709085556881) (lf 13724918087124272185396)) (node (lf 14161207443) (lf 1466419) (lf 53332287348821) (lf 3293473)) (node (lf 50031738740763) (lf 101717107974297) (lf 778271) (lf 3391835)) (node (lf 53328528793617) (lf 7047094345) (lf 1630362445917470762) (lf 136349106503696))) (node (node (lf 2080514063) (lf 1053937981860438154) (lf 63228026183699) (lf 136905574121656)) (node (lf 47830836387863) (lf 133602945163411) (lf 1794139) (lf 3506479)) (node (lf 102815008776331) (lf 12685107379) (lf 63229100089443) (lf 3408231)) (node (lf 123705863938193) (lf 58829979607051) (lf 7315742765) (lf 100066161770526)))) (node (node (node (node (lf 2617368583) (lf 126456320278586) (lf 2617368583) (lf 2617368583)) (lf 127004935774343) (lf 15906513101) (lf 132506789224625)) (node (lf 783713206178758790) (lf 25841409253391) (lf 6241853525) (lf 3187075)) (node (lf 118209782210711) (lf 12685058197) (lf 6241869901) (lf 3547567)) (node (lf 121506572181645) (lf 630857) (lf 127558852591782) (lf 3391859))) (node (node (node (lf 92919001391241) (lf 136354072559706) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 5436448785) (lf 133605898215603)) (node (lf 1543675923) (lf 62125695672337) (lf 47834326425623) (lf 3490077)) (node (lf 828750302635278472) (lf 12282388631) (lf 1008927827197264028) (lf 3539279)) (node (lf 10551960966121102950414) (lf 12027736550504451858438) (lf 136904835915945) (lf 3408255))) (node (node (lf 11476787339) (lf 10994520702001000833034) (lf 132505178546321) (lf 136905641074869)) (node (lf 7748434236364146507923) (lf 32439284424723) (lf 53332287348761) (lf 3260709)) (node (lf 85232590831888008332066826) (lf 136901614280857) (lf 53332287299617) (lf 3539291)) (node (lf 53328528744465) (lf 15638012103) (lf 130307900334251) (lf 1245208))) (node (node (lf 3154239499) (lf 7315234859) (lf 120410953392339) (lf 7852630077)) (node (lf 47832446984211) (lf 1089971177462849682) (lf 12765570287955625001034) (lf 3162419)) (node (lf 120409073868939) (lf 1548349) (lf 133606435250403) (lf 3539303)) (node (lf 1417385) (lf 129206375243915) (lf 13429734148749316948012) (lf 123155906297886)))) (node (node (node (node (lf 9597689991) (lf 1753174) (lf 9597689991) (lf 9597689991)) (lf 819750800968704134) (lf 8707854109071898132620) (lf 132506722107568)) (node (lf 97316511015053) (lf 1360112928808026126) (lf 7852433429) (lf 3285391)) (node (lf 48929945346069) (lf 31339772796951) (lf 6510321693) (lf 3260741)) (node (lf 8117288054694580748428) (lf 1679561) (lf 62129454243913) (lf 3309941))) (node (node (node (lf 900812294652502150) (lf 136354475212896) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 7584096337) (lf 133605831098546)) (node (lf 5570224147) (lf 132503030849709) (lf 12617996332616565440534) (lf 3440927)) (node (lf 50029859676187) (lf 1515577) (lf 6510338135) (lf 3342675)) (node (lf 10671579279) (lf 127008023044231) (lf 132506789159081) (lf 3539327))) (node (node (lf 13624500363) (lf 129205167038635) (lf 1080978823225868432) (lf 66528306077785)) (node (lf 117108525703317) (lf 11289668611578937106450) (lf 66526963769429) (lf 3211559)) (node (lf 120407194837147) (lf 1531963) (lf 106390194929471083827036192) (lf 3375457)) (node (lf 88521357631641) (lf 15638012041) (lf 129758144512170) (lf 126454038577176))) (node (node (lf 3154370575) (lf 11879686315) (lf 133605361377491) (lf 1711438234930479164)) (node (lf 47832446984199) (lf 4094074931) (lf 121510733439179) (lf 3473719)) (node (lf 8043618172539877081226) (lf 4094124077) (lf 1892455) (lf 3342697)) (node (lf 1368103) (lf 128656552321162) (lf 132507057627309) (lf 136350046027806))))) (node (node (node (node (node (lf 141838208024582) (lf 126456051843126) (lf 141838208024582) (lf 141838208024582)) (lf 56628540203047) (lf 5436448781) (lf 1974385)) (node (lf 96217938927759) (lf 15906250925) (lf 981902380739747986) (lf 1056889)) (node (lf 118208171548823) (lf 12416622771) (lf 120410617757850) (lf 3359035)) (node (lf 85837127663781805736280076) (lf 1532087) (lf 1612345848116297766) (lf 3309933))) (node (node (node (lf 13355835527) (lf 1966192) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 1504253957957566534) (lf 1666395641519816786)) (node (lf 6493974569610265067656) (lf 11745452199) (lf 14832803989) (lf 3482023)) (node (lf 84122774184073) (lf 1396146674501730326) (lf 123709890977949) (lf 3244363)) (node (lf 1302559) (lf 5839069255) (lf 13282160193960348811304) (lf 3187075))) (node (node (node (lf 5033287691) (lf 136355548954736) (lf 5033287691) (lf 5033287691)) (lf 32438747504683) (lf 62128917192777) (lf 7852679221)) (node (lf 14161191059) (lf 132503030800529) (lf 118211594469526) (lf 3211553)) (node (lf 50029859659795) (lf 66524279021593) (lf 6376087583) (lf 3539287)) (node (lf 53328528793629) (lf 5973286983) (lf 1925227) (lf 119856431841296))) (node (node (lf 112710479126669) (lf 129205167022219) (lf 63228026216531) (lf 16712106216)) (node (lf 17044108140563) (lf 133603213615283) (lf 66526963769369) (lf 3359023)) (node (lf 120409073885339) (lf 1414163272303001626) (lf 123709823778976) (lf 3260771)) (node (lf 123705863954577) (lf 7181393995) (lf 1941613) (lf 119857237147676)))) (node (node (node (node (lf 9799024774) (lf 1523770) (lf 9799024774) (lf 9799024774)) (lf 10847144912192706764806) (lf 15906480331) (lf 13577380161132188794928)) (node (lf 783705509597364358) (lf 8707709976289488486540) (lf 5973385299) (lf 8658034785)) (node (lf 118208171532435) (lf 12685090997) (lf 6510321755) (lf 3506491)) (node (lf 121506572230797) (lf 1499295) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 1712209) (lf 134706483716307)) (node (lf 7674638256168252850312) (lf 62125695688749) (lf 48934106587207) (lf 3522841)) (node (lf 6789122479188201341064) (lf 101717107957911) (lf 123709890863261) (lf 3440975)) (node (lf 17044242358287) (lf 5839052807) (lf 132506789404873) (lf 3416479))) (node (node (lf 11476770955) (lf 58827831894059) (lf 132505178579089) (lf 136905641320661)) (node (lf 12013756563) (lf 32439284441139) (lf 66526426882133) (lf 3178789)) (node (lf 50031738707987) (lf 136901614297269) (lf 1843297) (lf 3440987)) (node (lf 18143888220177) (lf 5436416009) (lf 1630362445917274154) (lf 85772107743256))) (node (node (lf 3154255887) (lf 1417261) (lf 12470404365078758055954) (lf 16712007864)) (node (lf 47832447000599) (lf 133603213598867) (lf 51133398278219) (lf 3522863)) (node (lf 120407194820747) (lf 12550824107) (lf 194620672491619) (lf 3424615)) (node (lf 123705863905425) (lf 12175328519691929477130) (lf 7584194637) (lf 102265185058846)))) (node (node (node (node (lf 4764852231) (lf 128655343566906) (lf 4764852231) (lf 4764852231)) (lf 127005875364007) (lf 14027432077) (lf 132506990739664)) (node (lf 1187857) (lf 1360113478899417126) (lf 7852466261) (lf 3195139)) (node (lf 118209782145159) (lf 16443220149) (lf 6241869853) (lf 3178821)) (node (lf 121508719730837) (lf 696393) (lf 127008761233574) (lf 3424627))) (node (node (node (lf 110511187435657) (lf 126458870415456) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 6510223433) (lf 134156727894226)) (node (lf 1812111379) (lf 11215841098488869093392) (lf 12617996333166656897094) (lf 3522845)) (node (lf 828750302635262088) (lf 100617327796375) (lf 995415378645057692) (lf 3162451)) (node (lf 10551960965571011592206) (lf 127008023060679) (lf 128108608430249) (lf 3441023))) (node (node (lf 13624270987) (lf 10994736874783114616842) (lf 132506252353681) (lf 134706416484532)) (node (lf 86321931657363) (lf 63225878470707) (lf 66526426882121) (lf 3309861)) (node (lf 85232590957988797898440714) (lf 136901614182553) (lf 106390194929471084095537232) (lf 3244381)) (node (lf 10625473221738958618640) (lf 13490512009) (lf 130307900137643) (lf 117657945423896))) (node (node (lf 25840603750407) (lf 4094042157) (lf 133605092925651) (lf 7852499005)) (node (lf 30238650327047) (lf 1089973376486105234) (lf 12765570287955625000986) (lf 3277107)) (node (lf 6862900449933387776138) (lf 33539064504349) (lf 15705358563) (lf 3178857)) (node (lf 1482921) (lf 129207314768011) (lf 132507057873101) (lf 126454441230366)))) (node (node (node (node (lf 10134560903) (lf 1785946) (lf 10134560903) (lf 10134560903)) (lf 1035923583082487942) (lf 5436432455) (lf 1085497268139327664)) (node (lf 97316511015049) (lf 97318524510375) (lf 14832804051) (lf 3293443)) (node (lf 31338296188951) (lf 31339772698647) (lf 6241820701) (lf 3293509)) (node (lf 8117414157133615939732) (lf 1745097) (lf 62129454243881) (lf 3252619))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 6510223377) (lf 2007157)) (node (lf 3422773267) (lf 97318524493969) (lf 118211661586583) (lf 3473695)) (node (lf 32437539397651) (lf 66524279136309) (lf 794719) (lf 3408215)) (node (lf 720663361889681550) (lf 117661167575174) (lf 136904835670185) (lf 85771570872336))) (node (node (lf 7453250302387237781643) (lf 129204227498123) (lf 1728595) (lf 13872528070710125199448)) (node (lf 117110136348821) (lf 11289920813158069854226) (lf 53332287332377) (lf 3309863)) (node (lf 102814874558611) (lf 33539064487963) (lf 123709890896033) (lf 3490145)) (node (lf 88521357631633) (lf 1044949476249747592) (lf 1062978719843958954) (lf 136349643374616))) (node (node (lf 87420906365067) (lf 12684992683) (lf 120410953375891) (lf 1711438234930348092)) (node (lf 87421443301523) (lf 7852171315) (lf 120960977617098) (lf 3506487)) (node (lf 1286173) (lf 4094124061) (lf 57731273482311) (lf 3359083)) (node (lf 30239724216359) (lf 5436448843) (lf 131957302051020) (lf 1425454))))) (node (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 7315628109) (lf 62129722695729)) (node (lf 96217938911371) (lf 12684992653) (lf 1089988771796639890) (lf 1056881)) (node (lf 100615582834823) (lf 12685058227) (lf 1810525) (lf 3391803)) (node (lf 121506840682651) (lf 1532079) (lf 1612345848116068390) (lf 3285391))) (node (node (node (lf 11208417415) (lf 1982578) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 1504253957957566478) (lf 1666395641519816754)) (node (lf 7674566190327676371080) (lf 792729753094504590) (lf 16443416725) (lf 3514795)) (node (lf 101715094462613) (lf 1396146124410372118) (lf 121510733455517) (lf 3342667)) (node (lf 18144022454295) (lf 6912811079) (lf 13282196222757367775272) (lf 3219847))) (node (node (lf 2885902347) (lf 58827026571307) (lf 62128917192721) (lf 8121131093)) (node (lf 10403111059) (lf 797232803100295312) (lf 14430027926) (lf 3244321)) (node (lf 32437673615371) (lf 11511025036863824265240) (lf 778327) (lf 3178841)) (node (lf 18144022437905) (lf 7047028807) (lf 59930564976683) (lf 123154966773776))) (node (node (lf 1171471) (lf 837765199746654346) (lf 50033618214931) (lf 136905574121656)) (node (lf 17044108140551) (lf 133602810945683) (lf 66526426767385) (lf 3440943)) (node (lf 102815008776339) (lf 1414163272302936090) (lf 15101198496) (lf 3309923)) (node (lf 88521223381137) (lf 6107521035) (lf 7584194667) (lf 126454307012636)))) (node (node (node (node (lf 1105927) (lf 119859250413626) (lf 1105927) (lf 1105927)) (lf 127005338443943) (lf 13758980237) (lf 13577380161131920359472)) (node (lf 783713206245908618) (lf 1433647) (lf 6241820755) (lf 8657969249)) (node (lf 118209782145171) (lf 12416622741) (lf 53332555816989) (lf 3522875)) (node (lf 121506840682637) (lf 1433759) (lf 127558852821190) (lf 3482023))) (node (node (node (lf 92919001325703) (lf 126458467762266) (lf 92919001325703) (lf 92919001325703)) (lf 12416524455) (lf 6510223437) (lf 134706483716275)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 48934106587159) (lf 3244315)) (node (lf 720660063086346376) (lf 12416639143) (lf 1008927827197329612) (lf 3457359)) (node (lf 10551960966121102983190) (lf 6912794631) (lf 132506789404841) (lf 3359103))) (node (node (lf 13624254603) (lf 58827026554891) (lf 132506252353737) (lf 136905641320629)) (node (lf 14161240211) (lf 63225610018867) (lf 53332287348809) (lf 3195173)) (node (lf 50031738707979) (lf 101717107875993) (lf 53332555800609) (lf 3473755)) (node (lf 53328528777241) (lf 7047159881) (lf 1630361895557480490) (lf 86871619387416))) (node (node (lf 25840603750411) (lf 3288703019) (lf 12470512451469814947858) (lf 136905574121656)) (node (lf 30238650327059) (lf 837769598330101906) (lf 51133398278171) (lf 3211569)) (node (lf 120409073901723) (lf 12550824091) (lf 194621209362531) (lf 3457383)) (node (lf 725166411895472272) (lf 129207314784459) (lf 7584194605) (lf 1294366)))) (node (node (node (node (lf 2617434119) (lf 131953878499386) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 15906611405) (lf 132506990739632)) (node (lf 44532435656719) (lf 1360113478899417102) (lf 7852499029) (lf 3227907)) (node (lf 6715326495144419672198) (lf 16443154581) (lf 6510321749) (lf 3195205)) (node (lf 121508719730829) (lf 696397) (lf 1908841) (lf 3506547))) (node (node (node (lf 110512261177481) (lf 128657893703776) (lf 110512261177481) (lf 110512261177481)) (lf 11879653513) (lf 7583965257) (lf 134156727894194)) (node (lf 1812127763) (lf 11216124826914660876304) (lf 12617996333166656897046) (lf 3359007)) (node (lf 1269787) (lf 12282290327) (lf 1008927826794610844) (lf 3277139)) (node (lf 10805829787) (lf 118210990497927) (lf 136905372803273) (lf 3473791))) (node (node (lf 11476885643) (lf 10994736881380184383498) (lf 1080987069898653896) (lf 136355885252788)) (node (lf 117108257235091) (lf 63225610002451) (lf 48934106505241) (lf 3326245)) (node (lf 87421711769747) (lf 833265998702641304) (lf 106390194929471084095537184) (lf 3342685)) (node (lf 10625756950164884619280) (lf 15638077641) (lf 129207851638955) (lf 119856968712216))) (node (node (lf 2080497671) (lf 7315267629) (lf 118211795902611) (lf 7315628093)) (node (lf 47830836371463) (lf 1482805) (lf 12765570287955624935450) (lf 3309875)) (node (lf 8043618172539944263826) (lf 4094124085) (lf 16242229475) (lf 3211625)) (node (lf 1482925) (lf 128657491853515) (lf 132507057873069) (lf 128653464518686)))) (node (node (node (node (lf 13355786375) (lf 1835104) (lf 13355786375) (lf 13355786375)) (lf 1035927981128999046) (lf 5436432399) (lf 1990771)) (node (lf 97316510998665) (lf 11879702699) (lf 16443416787) (lf 3326211)) (node (lf 48932092846103) (lf 30239992635415) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 8117414157133615939724) (lf 1745101) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 1006739467) (lf 136354877866086) (lf 1006739467) (lf 1006739467)) (lf 15637749897) (lf 7583965201) (lf 8121131123)) (node (lf 5570256915) (lf 132503030849705) (lf 14430126278) (lf 3490079)) (node (lf 32437539397643) (lf 66524279136297) (lf 6510338079) (lf 3424599)) (node (lf 1318945) (lf 126457260597382) (lf 1080992019110232232) (lf 86871082516496))) (node (node (lf 86321394720907) (lf 102816082649227) (lf 50033618231379) (lf 13872528070710125199416)) (node (lf 954862087250813074) (lf 11289920815357093109778) (lf 66526426865689) (lf 3326247)) (node (lf 120407060603027) (lf 33539064422427) (lf 15101296848) (lf 3514795)) (node (lf 123705863954589) (lf 1663051) (lf 129758144315562) (lf 86871887822876))) (node (node (lf 96216999387275) (lf 15906218155) (lf 133605092909203) (lf 1711438234393477180)) (node (lf 100615582834835) (lf 4094107701) (lf 990912328639266970) (lf 3522871)) (node (lf 33537319477275) (lf 103916399665309) (lf 57731273482279) (lf 3391851)) (node (lf 56628003282983) (lf 6241755211) (lf 131957302050988) (lf 1490998))))) (node (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 14027432139) (lf 13577380161132188991568)) (node (lf 96217938911367) (lf 15906349229) (lf 1089990970819895442) (lf 1056865)) (node (lf 118207768879239) (lf 12148170901) (lf 53332555817045) (lf 3440955)) (node (lf 86322065875085) (lf 1532063) (lf 1612345298024710182) (lf 3375473))) (node (node (node (lf 13355901063) (lf 2031736) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 1504253957957533710) (lf 1666395641519685682)) (node (lf 7674638247921714299016) (lf 1450033) (lf 1098999269653364884) (lf 3547567)) (node (lf 101715631349911) (lf 12416639155) (lf 121510733389981) (lf 3359055)) (node (lf 18144022454287) (lf 56630687899719) (lf 13282196226605859799080) (lf 3375485))) (node (node (lf 5033385995) (lf 58827831877675) (lf 132506252353741) (lf 8121131061)) (node (lf 12013723795) (lf 1080961229026328744) (lf 118211594469526) (lf 3277089)) (node (lf 50029859659787) (lf 11511308765289616048152) (lf 6376054815) (lf 3359067)) (node (lf 53328528793625) (lf 5973352521) (lf 1630362445917470794) (lf 131951059927056))) (node (node (lf 1140973575) (lf 1053944579064430763) (lf 63227757748243) (lf 16712106168)) (node (lf 30238650343447) (lf 133603213631667) (lf 103972048137830297449857048) (lf 3457327)) (node (lf 120407194820755) (lf 1414162721943142426) (lf 1859683) (lf 3342691)) (node (lf 123705863938201) (lf 7181262859) (lf 7315742797) (lf 136349911810076)))) (node (node (node (node (lf 1543626759) (lf 123157785346106) (lf 1543626759) (lf 1543626759)) (lf 127005875314855) (lf 14832771277) (lf 132507057856721)) (node (lf 783713206245908614) (lf 26941189349415) (lf 7852433491) (lf 3162371)) (node (lf 118208171532423) (lf 16443187381) (lf 6241869909) (lf 3350935)) (node (lf 121508719763613) (lf 102266796621982) (lf 127558852821158) (lf 3359091))) (node (node (node (lf 110511187370119) (lf 131956025983066) (lf 110511187370119) (lf 110511187370119)) (lf 11342766217) (lf 7583965261) (lf 134706483585203)) (node (lf 1204243) (lf 62125695688721) (lf 48934106488855) (lf 3277083)) (node (lf 828750302635278484) (lf 12282388647) (lf 1008927827197329564) (lf 3490127)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 136904835915977) (lf 3383707))) (node (node (lf 10403045515) (lf 58827831861259) (lf 123709085524113) (lf 134706483601589)) (node (lf 14161436819) (lf 63225878454323) (lf 66526963769431) (lf 3227941)) (node (lf 85231410240267290920763402) (lf 136901614297241) (lf 53332555735073) (lf 3490139)) (node (lf 53328528777233) (lf 14027399367) (lf 130307900334283) (lf 102264782405656))) (node (node (lf 2080497675) (lf 4094009387) (lf 12470512453668838203410) (lf 7852630109)) (node (lf 47830836371475) (lf 1089973376620331187) (lf 51133398212635) (lf 3244337)) (node (lf 120409073868947) (lf 846779546229620890) (lf 194621209395299) (lf 3506535)) (node (lf 160532187676712) (lf 120410282221707) (lf 7315497005) (lf 119857371365406)))) (node (node (node (node (lf 4764917767) (lf 136351925076026) (lf 4764917767) (lf 4764917767)) (lf 127005875298439) (lf 14832738445) (lf 132506990543024)) (node (lf 44533509529617) (lf 1360113478899384334) (lf 6241820693) (lf 3260675)) (node (lf 1253401) (lf 1499191) (lf 6510321741) (lf 3227973)) (node (lf 6936696433977169445004) (lf 178126521466952) (lf 66528037642343) (lf 3277173))) (node (node (node (lf 900812294115631238) (lf 131956428636256) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 5436416017) (lf 134156727763122)) (node (lf 3422740499) (lf 97318524526737) (lf 12617996333166656798742) (lf 3408159)) (node (lf 32437673631771) (lf 828762948696850582) (lf 6510338139) (lf 3293523)) (node (lf 10805829783) (lf 127007083520135) (lf 136905372803241) (lf 3506559))) (node (node (lf 13624369291) (lf 102815948431499) (lf 1008921229187940496) (lf 2039929)) (node (lf 99516339658901) (lf 63225878437907) (lf 66526426882073) (lf 3162407)) (node (lf 87421711769739) (lf 1116994424628740264) (lf 106390194929471084095471648) (lf 3318163)) (node (lf 10625756950164750401552) (lf 14027399305) (lf 129758144512202) (lf 123155503644696))) (node (node (lf 3154239495) (lf 7315365933) (lf 133605361361107) (lf 1711438234930479196)) (node (lf 47832447049751) (lf 3825639475) (lf 12765570287405265141786) (lf 3424567)) (node (lf 8043618172539944263818) (lf 33539064438813) (lf 16242262243) (lf 3309929)) (node (lf 12081004712) (lf 119860459298954) (lf 130307900154029) (lf 131951999451166)))) (node (node (node (node (lf 10134610055) (lf 1884262) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 5436399631) (lf 64329148424243)) (node (lf 114908697043081) (lf 11879702695) (lf 14295916693) (lf 3350935)) (node (lf 84628054252200188107210772) (lf 1396146674501828646) (lf 123709890978005) (lf 3342663)) (node (lf 8117414155484147122316) (lf 14228750536) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 1812062219) (lf 131957099724906) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 62128917192781) (lf 66528306159701)) (node (lf 5570453523) (lf 132503030849681) (lf 118211594469526) (lf 3522847)) (node (lf 50031738724379) (lf 66524279136281) (lf 6376087639) (lf 3473751)) (node (lf 18144022470681) (lf 1646665) (lf 1117020816129196200) (lf 102264245534736))) (node (node (lf 95117487743115) (lf 129205167055019) (lf 63227757764691) (lf 13872528070710125068344)) (node (lf 954862087519248530) (lf 133602945179827) (lf 66526963769417) (lf 3244331)) (node (lf 102814874558603) (lf 32439015923739) (lf 123709823778976) (lf 3539297)) (node (lf 88521357598865) (lf 6107537483) (lf 1062978719843958954) (lf 102265050841116))) (node (node (lf 87420906365063) (lf 12685025453) (lf 133605361344659) (lf 1056863)) (node (lf 118207768879251) (lf 7852204085) (lf 120960977617050) (lf 3211577)) (node (lf 51129505521691) (lf 103916399599773) (lf 57731273252903) (lf 3457387)) (node (lf 56628540153895) (lf 6241787981) (lf 130307833036972) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fea422c4790979 0x108a423c7c1055e 0x12f2424c4390a76 0x1ebc35a484b8742) (w 0x20cc2cb88388d6b 0x213e0a481ac909b 0x1b8a428c5710b19 0x165c32d46e38f5e)) (q (w 0x215635a875890a7 0x1eb434048578362 0x1ebc3d648598d52 0x216e34087590f5b) (w 0x1ebc381485d8ab2 0x217e351876c8e07 0x1eb43ce48618b0e 0x1702431c6810f5b))) (q (q (w 0x1ebc3c348658462 0x21a620c839e90cf 0xa4a435c6a70d7d 0x18ac2eb486d8406) (w 0x1b8e371878690df 0x1ee2438c7b70d01 0x1afe35f86810d4e 0x21ce373878d0d75)) (q (w 0x6ba43ac1070989 0x92c14a48778292 0x21ee175800a90f3 0xb6c36587a30de1) (w 0xc3c32a42db83de 0x191c1ba86788de3 0x1684304487d8d06 0xf3c262487f855a)))) (q (q (q (w 0x220e1e783bc9103 0x6c2442c873035d 0xbb2443c1c701ce 0x79c40e48898606) (w 0x1d4c3cd87169117 0x1e9a3a9c51d072e 0xd34095488d8d52 0x1d6e3ae875a911f)) (q (w 0x1ed4396c78d0e59 0x224e22685649123 0x1ba4397c75d0e5d 0x1bde35086f68dd3) (w 0x2a42ac8550aad 0x225e0ae889582c2 0x1c2a3a3c7af0e8d 0x1eac38248998d4a))) (q (q (w 0x1d3a44dc6b70e0b 0x1d1c3d348999132 0xe5c34f871c913b 0x1ecc340489f8daa) (w 0x228635186e68f67 0x5d60bb800902e9 0x59e0b3816b0015 0x1bea0bbc2c906c5)) (q (w 0x1e7c39e46fb8d4a 0x12dc451c6b90e7b 0x229e37b86b8914b 0x1bee35e86fb0649) (w 0x1a04373878d0f69 0x1baa454c2970dcf 0x1eac3d446eb8d4e 0x1a9635286bc9157))))) (q (q (q (q (w 0x7bc37f87a50d99 0xb7434c86f28d7b 0x1c4c1cb46998da2 0x7bc34f86d4915b) (w 0x1b5606484fe8d3f 0x1302457c3871015 0x97c2ee48b188f6 0x22d62b885d89167)) (q (w 0x1d6445bc7af0e4d 0x22ee3d587489173 0x22fe27988bd8e76 0x1612460c683104d) (w 0x1cb435d48c38ed6 0x1a8635088c2918b 0x230e34386831071 0xc44251819301bd))) (q (q (w 0x206c23188248327 0x23262cb8584918f 0x6c2465c5690fe9 0x1302466c29710e6) (w 0x8c430c48cf88ea 0xf542df48d18456 0x1eda469c6170c2a 0x1afc0d847b78eba)) (q (w 0x235e351878a91ab 0xd923bdc7af0ef5 0x140a3d7c37b0496 0x1e7c3c948d988b6) (w 0x28a383c7070f27 0x17fa46dc04b00a2 0x186430a88dd8822 0xd5a470c23b11bf)))) (q (q (q (w 0xb121abc1f103ea 0x1dec3d348e38466 0x2236446878e91cb 0x8ec1ed48e78cf6) (w 0x43c085800a91d3 0x23b63d1868e91d7 0x23be0f780030d96 0x197a478c245049a)) (q (w 0x18f43fc48f389c6 0x1e463d5879091eb 0xa47bc24b0531 0x1e22347c6910d1e) (w 0x18f431346919156 0x1a9e353870c8f13 0x23ca386c5670bad 0x80c2c348f3867e))) (q (q (w 0x23ee282867691f3 0x1be247ec7030f4d 0x15c2f046a38d46 0x14c2f048ff80aa) (w 0x219c393490180a2 0x219e169880e8e4f 0xf6a481c0ff097d 0x1e343bf49058b2a)) (q (w 0x1db2384c7090eff 0xb4c1b146a38d46 0x241e12585ca8edb 0x1c262e5870906c9) (w 0xd823bec7ab0ef9 0x1b8c14a49098d4e 0x1cce3d187328dc7 0x1e8c390490b8e26)))))) (q (q (q (q (q (w 0x24362f2867c8e43 0x2062487c33f104d 0x11e428149118a8a 0x24562f2860a9227) (w 0xe7a3b5c79f0ed5 0xdec3f0479f8a42 0x24662a0881a922f 0x209a48dc53b1039)) (q (w 0x247631d863d0cc6 0x13fa48fc8b10015 0x15243f649218812 0x24961ea855c9247) (w 0x16fa493c4c51221 0x24a63098617046e 0x158a495c4c11031 0xf3c1cf492d83ba))) (q (q (w 0x13e42ae84c5080e 0x206c40c84c108e2 0x14ec2a08545103a 0x24c62ee8820925f) (w 0x194a499c49b073d 0x24d6331866b061e 0x15743cfc51f0f3d 0x1fb440c8167076a)) (q (w 0x206c49385490a8a 0x24e61c587fc926f 0x1aa43c7862705a6 0x19fc1bd867b0f4e) (w 0x209422d891d115e 0x141449789130982 0x249c1e885230fc2 0x147c290839f1246)))) (q (q (q (w 0x140449b881b1222 0x1504497881b126e 0x14040da85608d53 0x248c49785411036) (w 0xe7c28f89188f1f 0x1aa41e7878f081e 0x2082354c91b124e 0x189a3c7c81f0ad2)) (q (w 0x19fc169837b11ce 0x19fc1ea891c8cff 0xe1c0db880b0aca 0x141422d8479104a) (w 0x147c1cf85230fc2 0x4443fe891b0a42 0x19fe35485490fda 0xf3c35481b70ac9))) (q (q (w 0x15243f6867f097a 0x246c28f8521073e 0x1fb40db85608cff 0x1aa433f891b0a92) (w 0x161435183228cff 0x1aa618183548d47 0x198c333823b0b79 0x19fe33f89188b7b)) (q (w 0x2442473c77f0b95 0x1b8c305467f8cfe 0xc47687128dc7 0xb4447748ed872e) (w 0xc4c32a49118596 0x130424d85609233 0x249e226839e9247 0x24be2b2840f0ac1))))) (q (q (q (q (w 0xe7a44fc89f03dd 0xe742984035806a 0x11142ac452f8a5e 0x24de23c84c08a63) (w 0x13fc49dc4a10c65 0x148c27f493d88ee 0x198c11d8666927f 0x1a6634c81ee8477)) (q (w 0x1ada490c9210a05 0x1eb432f49418f56 0x250e31e87ad8d02 0x1ec24a2c85b0aa9) (w 0x1a0427889479176 0x14dc343850b1293 0xf7c1f288ec9297 0x253e2b88632929b))) (q (q (w 0xfe244dc89b06c9 0x254627f84fb00ae 0x229e19088a70361 0x15742b081e908b1) (w 0x17fa4a9c39d0736 0xd7c3144955882a 0x12ec25349578b9a 0x256e2f285c692b3)) (q (w 0x257600e83d30071 0x1d224afc5a90c31 0x117447647499282 0x1ed4340494188ca) (w 0x249a3c6c78d0f6b 0x4e427a4927888e 0xa0c4aa496187c6 0x6b24aac6190c26)))) (q (q (q (w 0x11c41fb4963826e 0x142c27a4965873e 0x1664221860692cf 0x25a621c85568887) (w 0x181a4b5c5f503ed 0x22940d6496d8872 0x17402d48a581ee 0x25c62d6858e92df)) (q (w 0x10cc2ac4973841e 0x25de2b7858092eb 0x1ede34087b70e81 0x1afc4274979896e) (w 0x25f63d8868092f7 0x1ec24bfc50b1289 0x1ea634087a90f56 0x1c741cb47ab8cee))) (q (q (w 0x1ec63d386788e3b 0x7dc300821112e1 0x26062b385e092e3 0x1d024c1c60f0cc5) (w 0x3dc4bc47418eba 0x26160f5856492f3 0xbb44c3c00904c9 0x262e35387b89313)) (q (w 0x12f24c6c68106ce 0x1c4437e498f877a 0x1a0419087b90dfb 0x264e075833f1323) (w 0x9e25e80270981 0xd8a4cac34f0ccd 0x1c9c303499786f6 0xc92393c4391092))))))) (q (q (q (q (q (q (w 0x9c4c749998dfa 0x214e4318852931f 0x1e2a4cdc1491319 0x1e36303878b8f1a) (w 0x6b24cec3a90965 0x10442ae499f81ee 0x268e1cf89a1882a 0x26961d487b70965)) (q (w 0xe5c3b087a30e25 0x269e2cb85808e27 0x19aa4d4c3dd0bc1 0x26ae2d8858f045a) (w 0x163a4d6c3270c69 0x18d24d7c5b1041e 0xe5a4d8c64d05be 0x216c2a947178e2e))) (q (q (w 0xa41dd49b38872 0x26de2c689b58b1e 0x21962c688650b25 0x198a4dcc5a90cc5) (w 0x5241b349bb893a 0x26fe01580a4937b 0x27061f6852109f5 0x13d24e1c5670b01)) (q (w 0x1c6c1cb49c58292 0x271e2b386328e37 0x18cc31c83090ca9 0x198643186609393) (w 0x1a421288b90aad 0x119422e894c90c7 0x242e485839688bb 0x140a3a7c75d0e9d)))) (q (q (q (w 0x262c34049cb82e2 0x27362ca85809317 0x129a4e7c0f70641 0x262c1b149d181b2) (w 0x175c02c83f69317 0x251c27949d38bb2 0xea442449478d02 0x275e13d826493ab)) (q (w 0x23524ecc5a90c25 0x224434049db80d2 0x277603481ae9123 0x233a443c53d110d) (w 0x1a2c47949df81fe 0x213e2a1884e91e7 0x21fa4b3c53712cd 0x1a34298487f8d12))) (q (q (w 0x254e29489528a63 0x25fa393c68d0e4d 0x1a6c001497f8a6e 0x1a7634e80028d37) (w 0xa349c6930005 0x1a5c00146958d2a 0x1a5e36581ee8007 0x7ba365c6cd03dd)) (q (w 0x1b440f746cd8d9e 0x7be36981ee8d9f 0xe5a368c715072d 0x1ee434043978e32) (w 0x1ac63ae86b08d03 0x1aca355c7110d55 0x1e8c3b046b38e22 0x1b5e3d186d68da7))))) (q (q (q (q (w 0x1b2a349c7a50d25 0x1e9436846cb8f4a 0x1a563cd86948da3 0x1c5a366c79b0d99) (w 0x1e143b147118f36 0xe3c280028e2b 0xe5a367c7850d9d 0x1d5c36443978f0a)) (q (w 0x1c5e3ab87368d93 0x1c6a34dc7570d35 0x1c3c36e47198eae 0x1a76387869c8dbb) (w 0x25fa387c547133d 0x151c4bc471b8d0e 0x12e40d584288e6f 0x22ec39e872d09ee))) (q (q (w 0x1d5e4be87b30f6a 0x265a3aec8bb0e51 0xcac4444761827e 0x1d8e1f184f68657) (w 0x18d23c2c3e31291 0x185a3cdc483019e 0x167c44f47a3882a 0x1e2c30547a58b3a)) (q (w 0x1bd634d86f48f73 0xc824a4c13706c5 0x4e438749798dfa 0x24ee24d893a92ff) (w 0x265e31a849d0c71 0x267e21488c5035d 0x184c30c82830bfd 0x3d4077869c93c3)))) (q (q (q (w 0x227427a49e38362 0xdec289813f0cfa 0x279632589b8913b 0x279e1d583a311d9) (w 0x271a4f4c51312c1 0x1a743b349c788b6 0x27b60f4856293d7 0x1ce24f7c6bf0359)) (q (w 0x116c31b49f18d3a 0x27d60fc859093e7 0x25524fbc3a10b2a 0xf8c44e49f98b52) (w 0x1ee62f287b8913b 0x4d44fdc45b09fd 0x11e420384fa93fb 0x131a290c5210aba))) (q (q (w 0x11dc4a849ff8772 0x280e234894c9403 0x1dba502c7a90cf5 0xea42c084f10e9e) (w 0x1cb42144a0787c6 0x1d8430f84f29413 0x9f43004a0b8cf6 0x1312507c5e1141b)) (q (w 0x3ac25a4a1181c2 0xeac1d1894c9427 0x159c31d8622942b 0x286638c8776942f) (w 0x9dc2f887190f05 0x5b60b6850084ef 0x227a2f8c0c50015 0x181a3c1c5ed0bd6)))))) (q (q (q (q (q (w 0x4d427f4a1b8bca 0x287e22d84c0943b 0x282a510c63b0ccd 0x13ca505c513027e) (w 0x372511c1390a26 0x28960d0819d0182 0x175a513c023098d 0x242c2364a298812)) (q (w 0x28b611485a29457 0x13c2517c1030981 0xb040fb4a3188b6 0x89432e4a338586) (w 0x19da51ac5a10c1a 0x3242434a378bca 0xecc51cc4c5097a 0xecc2d5858c9477))) (q (q (w 0x28ee1cd8a3a947b 0x130251fc45b09e5 0xecc2c64a4181c2 0x291608484c49487) (w 0x274a523c3b30989 0x15c451e4a498732 0xf441e786129497 0x293e08184c4949b)) (q (w 0x2722528c3b910e9 0x15c42eb4a538ae2 0x295e1d9859094ab 0x29661ff83fd0845) (w 0x108c021800f0d39 0x2e42374a5b884e 0x1ce252ec4b3096e 0x12dc05c846f14b6)))) (q (q (q (w 0xfcc2804a5f8966 0x197a531c16114c3 0x15aa516c65b145a 0xfb42eb4a658eca) (w 0x11ec44a4a678be6 0xfaa44ac4fb0a02 0x29a621384230086 0x27fa206c40d0149)) (q (w 0x11ec00541138226 0x29ae1d084c493ff 0x12f2536c69f0ef1 0x18f451b4a6f8766) (w 0x29c60b08912946f 0x178211fc031047d 0x29ce1f9850100aa 0x29d62c983d10b1d))) (q (q (w 0x15c452a840913a5 0x29e61dc84c494ef 0x2a42ac8550359 0x34253dc10701fe) (w 0x3342424a7d81a6 0x249c2b14a7f8a02 0x18dc09a81769503 0xf74518417789fe)) (q (w 0x2a0e2f1861a9463 0x181a542c0f51299 0x2a262178a878bd6 0x2a2e1cd83cf1471) (w 0x2782541c5951505 0x287a546c3990b56 0x116c3134a8f81c2 0x2a4e1ee85009523))))) (q (q (q (q (w 0x2a562938525073d 0x175c2f084151419 0x1b3436f8252941b 0x2a5e0878a788dbf) (w 0x155a54cc10f0989 0x1c84456485b90b6 0x28642d2472194d2 0x163401482189433)) (q (w 0xce43334a9b8b1e 0x26e424e8934953b 0xcb454d4a9f8b52 0x2a862c789ab0cd6) (w 0x184a551c3ed073d 0x13ea552c5f30896 0x3bc25c4aa788b6 0x16d41cf4aa988ce))) (q (q (w 0x17dc02a82649557 0x290a556c5d70bc2 0x13242a94a438b5e 0x128449a4aaf8a2a) (w 0x2ace2d489b91563 0x2ad61cd85b51269 0x184a55bc933131d 0x8cc0fb4ab98be6)) (q (w 0x29fe53f84fa9577 0x2a8255ec15d09fd 0xb2419b4abf8b52 0x1a6c36d4ac18672) (w 0xe6c1ea89348db7 0x2b1611683549587 0x2b1e3d987930c45 0x4c2564c3130ca5)))) (q (q (q (w 0x9e41624acb8062 0x11862308a02858b 0x2ae2501c4631339 0x1edc5014ab9924e) (w 0x280e4d58a9a8f6f 0x2a82566c47f0c71 0xdb41764aa18ae2 0x18dc18180cb064e)) (q (w 0x2b4607381ac959f 0x2b4e20a840b09f5 0x286a56ac40f073d 0xb8c31b4a1b8872) (w 0x116c4c74ad78c9a 0x2b6e03080a295b3 0x177a3cdc79b0c65 0x15c452145df8ace))) (q (q (w 0x282e1bd8a0a95bb 0x1bb256fc27d04c9 0x12741cf46ed8d96 0x284e2688a1295c3) (w 0x1402571c3d50cc5 0xb343124ae5952a 0x3540684ae78c86 0x2ba631e867a81ab)) (q (w 0x2bae2cf81ff0b05 0x862576c0f70361 0x1e643244aef8042 0x16542c847998e32) (w 0xc04249879895e3 0x11f408684c095e7 0x2bde325863295eb 0x2bcc33b4af988e6)))))))) (q (q (q (q (q (q (q (w 0x11f42604af38cfa 0x2bf62d48aa095f7 0x213a57fc2330c31 0xc141764b0181ee) (w 0x2c1631d86369607 0xb62583c4091265 0xb2431442d98de6 0x2af623f8abc8de7)) (q (w 0x19aa3cac7410f29 0x2c2e2d88b0986a6 0x12d2586c22b0431 0x5540dd4b0f88c6) (w 0x2c4e23184b29623 0x22f627888bd0971 0xd9244cc89906c9 0x10e43064b158d4e))) (q (q (w 0x191c3228782962f 0x2c6e09f84f29633 0x2a432c57110c9 0x178258ec0250192) (w 0xdec33e4b1f8ae2 0x2c8e1f184f49643 0x2c960a081450d39 0x2c9e0a181470d35)) (q (w 0x2ca62958529073d 0xa8601082a11619 0x22fe5898463117d 0x2c3628080cd09f5) (w 0x1732106c20d0b1d 0x102c1fb4b1387c6 0x2cb62f08b2b8bb2 0x294054823512b9)))) (q (q (q (w 0x67406081a092bb 0x29542b88a0e965f 0xb8c3268634941f 0x196632c867685c7) (w 0x1eba4e3c9c712b5 0x150c0d74b31827e 0x1dac2c14b338272 0x2ac65588662966b)) (q (w 0x115a59bc63b0cd1 0x31c0054b39880e 0x140424d8ad49677 0xc241764ad58a06) (w 0x2cfe31c8633167b 0x18e25a0c5e90cf1 0xc2431c4b4388f2 0x18e25a2c4790c66))) (q (q (w 0x2d1623c8b4505da 0x8621fcc3f909f9 0x2d1e2c685930462 0x17325a4c0d3025d) (w 0x10543004b4b8ace 0x178456f85d6969b 0x2d3e1d0858695bf 0x23ba5a8c3b3073d)) (q (w 0x189a5a9c20503fa 0xb4c31347078e0e 0xf742f185dc96ab 0x2d663c8862696af) (w 0xc7a5adc6eb0525 0xf442624b5d85a6 0x84011859296bf 0x2d8e24d848496c3))))) (q (q (q (q (w 0xd825b2c5a90b1d 0x198a5b3c2cb06ea 0x16d43094b69939a 0x176420585e096d7) (w 0x1ac03c87bc96db 0x2c5e3438b1696df 0x23525b8c43d0c19 0x10f43e24b7380f2)) (q (w 0x2dd607b84b48f8b 0x20743f681c90f81 0x2de628c855496ef 0x2d1a5bdc5f50bb1) (w 0xe141fb80050776 0x16f41cf8af908ee 0x9642f08b6d16f6 0x199c18181f71112))) (q (q (w 0x18d431980cf0476 0x1c9e1d4872695f3 0x2df60de80ad16ed 0x20725bfc0f7114d) (w 0x208c40f88190e4e 0x18cc3cd84f90aba 0x2c5a393c5e307ba 0x235c411881d108e)) (q (w 0x246c5be81b10d76 0x1fbc4a587f0962f 0x2b43fd8b6f162e 0xd5407081270aca) (w 0x16541c3838516be 0x1c9c23c83d507b2 0x2be41cd85af07aa 0x17641ee82890506)))) (q (q (q (w 0x2dec2ca845b0bc2 0xc0c0fb888904b2 0x33c331823b0cce 0x14ca181c6350c66) (w 0x1c9e2ae8565030a 0x25b257cc4390849 0x2424340496d8d1a 0x2c5e03c87ec9213)) (q (w 0x9445c0c69b0dc1 0x2e0e1d487f284a3 0x1bc25c2c6d30add 0x2a378c635132e) (w 0x4b2042c085010e 0x5a40054b87806e 0x29d41dd416582ca 0x2e262b8859282d3))) (q (q (w 0x2e2e40f83a91031 0x164a5c6c5710b1d 0x126c2414b8f8742 0xbe017812c9723) (w 0x115a4cec4cf1339 0x138c3e54b93873a 0x138c3ea47cb8fce 0x2d7c2df47d59062)) (q (w 0x2e5649386189063 0x15b25cbc8b70849 0x2e6e34f8b998ece 0x1d325cec3e30845) (w 0x282627883a11412 0x2e7e2b0892f0a65 0x244a5d0c5691005 0x97c5964ba380a6)))))) (q (q (q (q (q (w 0x27ce31d89f284bf 0x2cb61cc839b0a65 0x2e9626080270229 0x2e9e040807d0015) (w 0x2ea6224844f073d 0x15925d5c27d03ed 0x2e4a5d6c1bd0856 0x24ec2ae4b938736)) (q (w 0x16341e788d0975f 0x7da5d8c5b90b1e 0xcc0964bb38586 0xe6c4938a8c976b) (w 0x18562d48614951b 0x18a25dbc5890979 0x249c2ae4bb98f26 0x25f445d8b229777))) (q (q (w 0x2efe228839e977b 0xef25e0c16309fd 0x2f0e2438a39000e 0x1e3634285e50f19) (w 0x26b62b889ad0605 0x1fba5e2c24b0b91 0x11f40054bc78a16 0x2f2e1f9800a9793)) (q (w 0xc0a5e6c6e9052d 0x280a5e7c63505be 0x16ac1cf4a03870a 0xe0c1324bd18be6) (w 0x16bc1cf42138426 0x2f5602b817897a7 0x20725ebc3350989 0x21843da4bd98d0e)))) (q (q (q (w 0x118c45e48618ad2 0x2f6e1ea85c0917b 0x1f5e26784d70fad 0x1f5c3ed84d11071) (w 0x20a427187d28faf 0x18bc06782f28fa7 0xea42c247db8612 0xe6c1ce84589053)) (q (w 0x1f5c3e9882a9073 0x1f5e3c386068fa7 0x263a415c88d0cf1 0x1312446c4bd07a2) (w 0x114c5b74bdd877a 0x31c1988b3c97bf 0x265c23984c10c66 0x2f862db88de967b))) (q (q (w 0x19aa568c1bf15a1 0x28625f1c4bd07a2 0x10e44034a198746 0x2f9612085dc900f) (w 0x17725f3c5230ac1 0x4ca5f4c4070822 0x1e40d84beb81ae 0x2b262508ac897db)) (q (w 0x24524e2c5431389 0x1a0c57449158d0a 0x2436342890c95d3 0x2c3a5bac54716e9) (w 0x15044b04b0f8a7e 0x288e2a18a2292c3 0x27a24eec54913b9 0x14e455749e98a82))))) (q (q (q (q (w 0x21de2a18876955f 0x2bb2554c5471551 0x1a344b44aed8a8e 0x286e3468a1a92d3) (w 0x2df23dbc5410f6d 0x7c45f04b7d8346 0x28661d48a1897c3 0x250a429c68910a5)) (q (w 0x1a344d949438d06 0x28d63448a349367 0x278a109c213066d 0x151450349e38a8e) (w 0x1d5e2a48756940f 0x2360468005011d 0x2aba047c68d0885 0x1a1454444438d0e))) (q (q (w 0x284e29c8a129513 0x25a2557c53b15f1 0x1a2451b49698a76 0x26ce29d89b2946f) (w 0x22fa3c2c5410f09 0x14fc45e48bf8a7e 0x10ec03584268a7f 0x18d229cc5390752)) (q (w 0x289a32ac9970caa 0x1c0b948bd803e 0x2ea42af4173800a 0x2be606684c0944f) (w 0x26d642885711369 0x17fa5f7c5690b05 0x1d9c2b745ff8732 0x2fce20383f697e3)))) (q (q (q (w 0x1f822dfc5ff0b7d 0x29d42e041cd839a 0x1bfc1a245ff8b1e 0x1641324bf58d96) (w 0x16925fbc5d90bae 0xe9c4a045a594da 0x2fee1bd8ae897f3 0x2ff62ec8b6d0c01)) (q (w 0xe20b4c1690b25 0xd0c44f4bff87b2 0x227e2cb8b708687 0x194a600c43d1229) (w 0x18f44044c03893a 0x301e2cb865c980b 0x18ca376c6ed0565 0x58c2804c0988f2))) (q (q (w 0x272e1f989ca9817 0x1a4648686911229 0x19aa606c4d7161d 0x1e543134c0f87aa) (w 0x16fe2df88de8f2b 0x1ea634187a915d1 0x1e9c27989f30cf5 0x27ce43888590e9e)) (q (w 0xc8252fc3a914bd 0x20ac3124c1185a6 0x21c439784289057 0x116c38383669827) (w 0x1c1e28084fb026a 0x1afe03486bf10ed 0x21dc3f1c1370fc5 0x16a454d4c15835e))))))) (q (q (q (q (q (q (w 0x1c261258708982f 0x1a8a3f1c1490fc5 0x1a2c42d46a38406 0x1a2c27189449833) (w 0x246e48d880f0f9e 0x1f7609f81490fb9 0x1d8a5cec5411739 0x1bdc3954c1b8a82)) (q (w 0x233610188cc983b 0x1ba614a86e90849 0x80c5adcb5b0d01 0x30861e88844983f) (w 0x2232611c3cf1089 0xe7c49d88450b12 0x11e427f89211842 0x25a403c88569843))) (q (q (w 0x267e2a4899e90af 0x10a2612c6850f69 0xc8a613c3a900f2 0x4dc5684c2981ee) (w 0x30ae59d84c095a3 0xa4a616c0790fe1 0xb441924c2f8482 0x88417f81ee9863)) (q (w 0xd441a581149867 0x14b261ac009000a 0x30de0cd819700c6 0x208a5aac46316a9) (w 0x8cc1634c39908e 0x30f62f28bc49877 0x2a40528235058d 0x310606384c0987f)))) (q (q (q (w 0x13d2621c3a9084d 0xa0c05448999132 0x145438c42898512 0x2a1e21f8a86988b) (w 0x311e28b85150e39 0x25d2624c3f30bc1 0x145c622497589be 0x312e3b2856c988b)) (q (w 0x31362c683cf136d 0x1a7a627c0150411 0x19642a94c518486 0xcf419d869e8cb3) (w 0x315602e819698a7 0xeea62bc15f0015 0x316653a859316c2 0x1a3a62dc77f0b91))) (q (q (w 0x16a43324c5d828a 0x317e21c885c8ccb 0x31862f28c5b1849 0x177258acb150d01) (w 0x2ea2631c5f307da 0x31962b285610a52 0x319e31c89970905 0x171633e85c509e9)) (q (w 0x2582634c9e5124d 0x1592635c8710e9e 0x3cc3474c6d9752 0x3c1e388ec98df) (w 0x100c01e84990162 0x6b42aa85570cf6 0x1e9c0c18181035e 0x1c0c35886a50eb6))))) (q (q (q (q (w 0x4dc28c83630e16 0xf6343853d06f6 0x14f40a4850b10a9 0xd6c4c840b18d0e) (w 0x100e2868b1a8307 0x2a4224cc6d70d2d 0x16d45ca450d8c76 0x1c0e1bb86968d63)) (q (w 0x19b2385c689180d 0xf142d345bb8b76 0xe7a42ac5830b0e 0x7ec18f4a91882a) (w 0x6ac1924c07867a 0x50462e4c718532 0x7ec639c69718bb 0x2d9c63883790402))) (q (q (w 0x1bf4375898d06c2 0x31ba638c6810d4e 0x137c2a94c6f81da 0x2426125890898eb) (w 0x15aa63bc5e30c29 0x1a6a63cc6970da6 0x158a63dc07300da 0x114c4f64c7d88a6)) (q (w 0x9e414185dc93db 0x18642fc8aaa98ff 0x112c5df45f98c2e 0xd822fcc5f9177f) (w 0x10cc2114c818496 0x1c9438e83eb074a 0x321603080a89907 0x1862643c50b12d1)))) (q (q (q (w 0x19aa644c5ab08a2 0x2152645c34f0b5e 0x1e443b48558ef2 0x2b361748acc991b) (w 0x1582483c3e3120d 0xd245f54c8f83d6 0x324e38d881a9923 0x54a16ec6f505b9)) (q (w 0x2dd20a9c6950d5a 0x2ec16e46f588b6 0x67a64ac07505bb 0x17dc2ee4c978096) (w 0x32661d488f88bef 0x18be31786310605 0x235264dc2590bed 0x32763f687fb162e))) (q (q (w 0x1f1e21d84390f8d 0x1fa2502c50b1409 0x243c3e84c9f80f2 0x328612c8b7a921f) (w 0x1832651c0e917d9 0x80c454478b8f16 0x80c1d488609153 0x329e21c8822994b)) (q (w 0x2cca654c06b0f81 0x2f346214cab90d6 0xb244c54bcd8406 0x32be2d4866a995b) (w 0x2cca658c14311d9 0x100413b4b338d4a 0x7da13bc6770cf6 0xb046424cb386a2)))))) (q (q (q (q (q (w 0x32d61fd84f4990b 0x66265bc30903ed 0x2cbc5ea4cb980c6 0x3640cc4bd58832) (w 0x35c0954cbb8a4a 0x2b2e1a68aca997b 0x32fe0af815b0015 0xa2a660c05d0149)) (q (w 0xa2e03082590bea 0x262a5eacbd50339 0x1ab40a74cc385a6 0x31d20a7c0bd0d2a) (w 0x118427946ad8866 0x1934333446189ea 0x80c4144c7586a2 0x331606c812e9053))) (q (q (w 0x331e16984630c51 0xa161c082850331 0x18cc31a80cf1111 0x5360a6869a819f) (w 0x53259ccb3913b1 0x1af41a3414d8296 0x332622f88ec8d7b 0xb9c405824b1335)) (q (w 0x2fe425b42e78592 0x6a438d499b896a 0x133c039806d1336 0x32d24cdc7b30e7a) (w 0x14244a28553034e 0x25f43ac88bb1336 0x1f824cdc4cf10b2 0x92c4de4bf98386)))) (q (q (q (w 0x32d61f08a18937b 0xfa60a383e909ed 0x7da665c3d30261 0x333e11b8ccd84f2) (w 0x1d425f7c20317dd 0x8642ff4cab9956 0x27a665589e899a3 0x258a3f5c0790fd5)) (q (w 0x178c37149638386 0x4dc3dd46e38482 0x71c3e84cd38f7e 0x33562718816838f) (w 0x335e41287b7103d 0x3723e7ccd50f9d 0x33560cb819d0946 0x1f2e3e789630f95))) (q (q (w 0x2e5e3ac843b172d 0x198266cc2630bc1 0x19bc3eb4cdb8b2e 0x165c42989b310b2) (w 0xaac0f7466f8872 0x1fde21c87f68faf 0x33763ef81391019 0x1e2a66fc0290435)) (q (w 0x92c58a478b8b2e 0x17943d54ce186f6 0x83c11b858e99c7 0x2216442829499cb) (w 0xe741f68a0d14fd 0x33a617c82da99cf 0x17f42fd84110511 0x17ee31e88528513))))) (q (q (q (q (w 0xe240bc91b102d 0x246e05180a907ae 0x30e25ffc23d17fd 0x15146214c39851a) (w 0x100e29b84029887 0xfa229ec53d12c5 0x151461343e98a86 0x2a1e3428a8692c7)) (q (w 0x1ab24bac53b12e9 0xb0414546ad8d16 0x2dfe2a38b7e8517 0x3192358c39b0d61) (w 0x15146514c2783ca 0x151e2a388a49947 0xf242bc53b10ad 0x1a1c502403d8386))) (q (q (w 0x15262a48b72914b 0x304a502c5451949 0x1a2c32c4b738a82 0x25d634589748cb3) (w 0xa2a356c53b0d59 0x1504591428b86fe 0x1ee634287b89647 0x22922fcc2c10bf1)) (q (w 0x299c67345378a6e 0x11862a08460914b 0x320a2a0c5410d7d 0x150c173453b8a76) (w 0x150e2a28a5e85cf 0x30f443f887d1735 0x10f462145458bca 0x21fe1438bfc8d7f)))) (q (q (q (w 0x297e3f2813f1059 0x234a16cc00305b1 0xe8450845bf8b7e 0x191428d867691a7) (w 0x19de23c84fa8a37 0x2ea24a4c37b1291 0x29bc1cf49239246 0x29be2898bfa9423)) (q (w 0xb6c36c80010415 0xbe410f80018d96 0x26f41b2829904e6 0x1c14450824b10f2) (w 0xb6e0a486b70d76 0x26f63ee87e30fdd 0x22c216dc2db1919 0x10e4621410d821a))) (q (q (w 0x2fee0e387ec9737 0x2092609c22f0435 0x7443e045fb8bf6 0x320e58b829883a3) (w 0x17ee40f85fb1045 0x208c2a587d318bd 0x1f4c1c58bfa8fa7 0x329627187d08fa7)) (q (w 0x18f429b4ce78bf6 0x13ec02b800a99d7 0x141423c8af509fe 0x1f4c67389451926) (w 0x1f4e652838b17f6 0x189c32e81f91581 0x20942cb88c90c7a 0x1e4442c879d103e))))))))) (q (q (q (q (q (q (q (q (w 0x208c3d9876b12fa 0x131426083a108b6 0x17ec26788190212 0x19bc40f45fb8fa6) (w 0x52c34746279046 0x232427988ad040a 0x235c42f874f150e 0x309401d850b10e2)) (q (w 0x202c005881b0b2e 0x137c26c87fb103e 0x13141d0845b15ea 0x206408484c108f2) (w 0xe0c2fd8627099e 0x142c486414b8fa6 0x208c1c4814a8bf7 0x70c65f87e08297))) (q (q (w 0x1f420b2c1650fda 0x42445841c383a2 0x133c27188190fa2 0x34c0f2812a83a3) (w 0x19be267892a8c4f 0x1f323e9cbf90fd9 0x1f2e07081090f96 0x1f343e7884f0fa9)) (q (w 0x31223e6c0e10212 0x7940cb47cf84c2 0xe2c62a87d28fab 0xbcc1828307037a) (w 0x20843b1881a9583 0x67e183819e8ec7 0x1d3c183ca3f0981 0x1d745ce4a3f90e2)))) (q (q (q (w 0x52e0a588268ebb 0x2f76243839b17b9 0x2fe6405897b0fd9 0xe2c4058c8d0fd9) (w 0x31563fd88710d4a 0x31523e6c1110f99 0x2f742604c558706 0x3152673c7cd17bb)) (q (w 0xb9c3f64c558712 0x133c38d4ced9042 0x33c620483f699df 0x206a679c3890ff5) (w 0x4245ee4c5598aa 0x196c541867899eb 0xfcc4ff881899ef 0x15a42bd88210966))) (q (q (w 0x13fc280845b158e 0x18f44a2865b0a0a 0x21c43a088590f3a 0x14042f188fa8af7) (w 0x15a441083f30bae 0x424337845b158e 0x74440c87d10016 0x15d42bd84cf09c6)) (q (w 0x209442c87a70c7a 0x2f2c281457b903e 0x23ee2678819021a 0x86a2bdc57b18a9) (w 0x2e2c25948d191a2 0x133c43887411797 0x13fc22d84791032 0x272267ccc550af6))))) (q (q (q (q (w 0x4443e585730a4a 0x206423c84c111f6 0x21c426784e30d4a 0x31542bd8383128a) (w 0xf6a2bdccf90a0a 0x206201ac5b9006a 0x133c271866f0f9a 0x20640668ce68b73)) (q (w 0x324c26784e30b72 0x15ec1c188710d4a 0x5bc0b8800a8b73 0x1f2e28c87e082e3) (w 0x31560b088fb928a 0x23ee005815d11f5 0x33843f04c5598aa 0x4d4679880b1042))) (q (q (w 0x2064086800b02c2 0x16e40b88c55099e 0x23fc47d41718af6 0x43400548fb8aea) (w 0x23fc47d84cf1032 0x15d42bd81710b72 0x5c61c687fa821b 0x2f2a2dcc0c50981)) (q (w 0x15c47dc4fb08b6 0x234419b4bcb8016 0x2064677881a91a3 0x32c066863898ab) (w 0x1f342858a3e99c3 0x15ec09a868110d6 0x138c1c1881b18aa 0x14145e547cd9926)))) (q (q (q (w 0x133c3d989450e7a 0x28fe2bd87cd1032 0x13040848ca51289 0x2c02b84fb0a0a) (w 0x1f346708a3f08f2 0x28fe2bd810d0ae6 0x1eb4215833911a1 0x141447d48d190ba)) (q (w 0x133c3d989450e7a 0xe6c4c748fb9032 0x23ec23c84fb0a6a 0x1540b085dd0be6) (w 0x15ec2a5800b00ae 0x1f340868a3f0296 0x19bc31d88d08a6b 0x32c06280cd0c6e))) (q (q (w 0x4342bd814b0a6a 0x335c40d410d8712 0x2dda29ac819099e 0x2fea2bdc54b1466) (w 0x23461c587cd99ea 0xdc44128ceb1035 0x152c5bb81bd186e 0x234406989df0fa6)) (q (w 0xe2c5fd87d30a6a 0x2be43e648d1821a 0xe2c5fd85350212 0x319a29ac10d11a2) (w 0x1f3640d857319da 0x12cc4b1859d08b9 0x170c2b78b8b0b02 0x3d434d87650f9a)))))) (q (q (q (q (q (w 0x266c0a481b301de 0x1874405881b0fda 0x21ac3d9876b0e7a 0xec3da872d0d02) (w 0x1f3640f8819099e 0x524183c50b060d 0x22ec405881b0fda 0x2c3e6810912fa)) (q (w 0x2346086838b17f6 0x116c23e899d1031 0xba407e80d301a2 0xe0c3d9873d11a2) (w 0x1fec5fd87d3103e 0x234629a810d0716 0x1f3408483071035 0x22ec5fd81350016))) (q (q (w 0x596086816512fa 0xc1e19c8b050cbd 0xc1c19b8c130255 0x31406080cd0cde) (w 0x21643ce81650196 0x23441c58bfb0ff6 0x32e08681bd0a6a 0x1ea2095c3ef15c9)) (q (w 0x16741a28c4706ea 0x18f44a1865b0452 0x1a7437f88590f3a 0x12dc55480f50d26) (w 0xec40c84cf1716 0x202c41287b30e7a 0x18641a4857a82cb 0x220c10d8831066e)))) (q (q (q (w 0x59408484c51596 0x45c0a583170fda 0x2b040de8bfb103e 0xe2c5bb800b0706) (w 0x33da0b2c10d0a96 0x6641b8809f013a 0x189c0198a950336 0x1e9c31e89430672)) (q (w 0x20940e888590f3a 0x3f42a58b77037a 0xe2c3e98bfb01a6 0x52c08680cb02ca) (w 0xfcc2b989c8813b 0x133c4d241658a06 0x59422d84791032 0x2fec0de805d1976))) (q (q (w 0x207c3e9854b16ee 0xba407e8a7c82cb 0x2740b2800b08fe 0x32c1c587d317f6) (w 0x574005409d821a 0x1f4c44b809c82cb 0x27608680cb0716 0x1f02065c93b0a59)) (q (w 0x272086c7e1039e 0x119c664409d8712 0x74632585bc839f 0x86e174847d0c71) (w 0x4b2183c3ef09f5 0x2b0c22c4345893e 0x14d61e883bc88b3 0x13ea183c30712a1))))) (q (q (q (q (w 0xfe22bdc95107e6 0x164a1fcc009018a 0x1bfe53c83b9004a 0x1f3627f857b0be1) (w 0x2832418c3850ff5 0x220e49d89c9160e 0x1592468c1e71659 0xe7450048fb837a)) (q (w 0x26760858afa9337 0x298225fc3b5097d 0x2d4442249a582d6 0x163c1158be09403) (w 0x158251fcc170b52 0x11cc4c74a6183c2 0x19aa554c9e514fb 0x26ac2d4865106aa))) (q (q (w 0x2ca42b04ac19372 0x2f2e1e784bc960b 0x2cfa609c79f1335 0x1e2260bc98f0ae2) (w 0xc3406f49fb93f6 0x2c8a06fc12d0262 0x243c3fe475d8eba 0x315620483f4986f)) (q (w 0x2084341813f1779 0x209c405881b0fc2 0x23343fe4ca58cfe 0x19fc3f68b17103e) (w 0x332600f84c4919b 0x1a1444e4cd78046 0x1f8440d88210bca 0x1eea44ec67f1046)))) (q (q (q (w 0x1a1442147bb80d2 0x1a43e148438d06 0x1f0e33f897b11aa 0x1fbe3f787850fe9) (w 0x339e33f814909e5 0x1fba3a4c84f0e92 0x384460845b0f86 0xf445af85b5097a)) (q (w 0x156c0f489551652 0x249c2b28505037a 0x5243ae47c38a52 0x1fec15f87c08ebb) (w 0x1f843f68b3113ba 0x6fc3f64b318fba 0x22620dfc7e10fa2 0xf8c33f813f06f6))) (q (q (w 0x2c8c1ae890c9133 0x1dfc3a787a70b96 0x1a14612887110b2 0x2512675c67f0bca) (w 0x77444949458cfe 0x32b44f94ced9652 0x24ec29949f38cfe 0x32b653b8571082a)) (q (w 0x116c3be8b4b167d 0x4fc4f94b4b92fa 0x1f84125889899df 0x1fec282881b1042) (w 0xb1267acced071a 0x24a42ee86170b6e 0x78c4d084091572 0x126c5cf85330ab6))))))) (q (q (q (q (q (q (w 0xe345968cad131e 0x33b667a8ced058b 0x6f44d08b310c2d 0x2aa44938b9f0a66) (w 0x1d4443586a7194a 0xd643ee88211646 0x206c2828ced165a 0x7dc1a5838e9663)) (q (w 0x18ac13c829d0cce 0x175c2ee86170b6e 0x26842048ab91252 0x126c5cf85330ab6) (w 0x2cb45988cad131e 0xd5255ccced06b2 0x1ac433182330c9a 0x116c460888d17c6))) (q (q (w 0x39c034874911aa 0x1fb43e887c10ffa 0x79c0de8a4b0a0a 0xe24594889303d2) (w 0x16a3a4c81b0cfe 0x293400586390ba2 0x130425e80270662 0x271467383dd08b6)) (q (w 0x1fb464686b71176 0xe3c046881b15ea 0xd6428287490ff6 0x224c0c681e9037a) (w 0x14a449387271652 0x2ae42958ced0f86 0xe641cd852c831b 0x1ac5cb85568663)))) (q (q (q (w 0x26e22e8c67f0876 0x2d2c4a546b78c9a 0x92c1c5867f06b2 0x206c410881d07c6) (w 0x2f644ce838d0ff6 0x267460b4749831a 0x9041538c1e8f87 0x29dc2ee8617103e)) (q (w 0x2c1c296840f082a 0xe2c3fe87c30936 0xcc41ac838d0ff6 0x1d2433f818d17b2) (w 0x80c37382988e93 0x5245de46e78cfe 0x141440d87ed1042 0x19fc0c68bd90e92))) (q (q (w 0x15c420a80ca8f87 0x16dc4b540cb94ee 0x339a4a5c6190c2e 0x14144be88bb15b2) (w 0x19fc0c680cb0662 0x1f0c5ec87490fda 0x103c3d1418d831a 0x6360c6881a8e93)) (q (w 0x1e8e20784151251 0xf8c67547c38a5a 0x6344118821138b 0x2ae640d8a4d8a0a) (w 0x208a56cc37b19dd 0x2b643f04af5831a 0x2cc60c688430a0a 0x22b45a5cb8515d5))))) (q (q (q (q (w 0x207c59483bf1632 0x17ac3228a770ffa 0x141433e867b0bc6 0x25f445585c30c3a) (w 0x2e1633f87b30ed6 0x19fc5298a31141d 0x40c6658a4e9463 0x1a7a5cbc339186e)) (q (w 0x124c38e88ad1696 0x2a245cb8cdb0cba 0xefc518881f0b2e 0xdd41bc87fd1652) (w 0x170c30e8505170a 0x1e1c4be88bb1572 0x1ecc3b588590f3a 0x14a457a818d1086))) (q (q (w 0x19fc59881dd0a56 0x5243f64b4b8716 0xe842b389a6970b 0x207c22d84bd1392) (w 0x2d2c3f68a3119ce 0x2bd459885290a56 0x25f445d8ab90a0a 0x63442187b30ed6)) (q (w 0x113c2b24a318cfe 0x28c6518882695eb 0x20cc598c6ad1631 0x200410388c89067) (w 0x7bc35683a5029a 0x191c1c588331632 0x2cc43f843a58bda 0x1fea1d2c149074a)))) (q (q (q (w 0x10e4306838d055a 0xe942d0881d0fda 0x19f433d81491046 0x1d6c4be88ab13e6) (w 0x1dac42c878710e2 0x28d21d2c67f0f66 0x25b426c87830ce2 0x165c21c89b30d5a)) (q (w 0xdd4411881f103a 0x1d6c3c3879d074a 0x210c33f887110b2 0x141451880cb104e) (w 0xe9640d8ab9031a 0x14a42958bd30cc5 0x1e0e03d800a8b43 0x2b746568b290195))) (q (q (w 0x1592419c3a5149a 0x27ce2de81dd15c6 0x116c3fe818309e5 0xce425e80e10222) (w 0x303c1e788810cf6 0x7744f985650c76 0x19fc4be88ab1176 0xf3c47d8bf88223)) (q (w 0x116c26084bd01c2 0x2ca408887ed19ce 0x22ec2828ad90fc2 0x44633f835912fa) (w 0xf742de862b1419 0x14144c7845b09e2 0xcc4526897d1176 0x6341d288330222)))))) (q (q (q (q (q (w 0x31c19541118cfe 0xcae34288228307 0x18ca088c18d0222 0x12f40c6c6630b12) (w 0x20ce24d84a1074b 0x26fa088c1111035 0x7a457a49bf99ae 0x28c643c882093e7)) (q (w 0x241a526c9b31045 0xf8c4ad49078bca 0x261622789849573 0x216243ac3b510e9) (w 0x26443fe4ae38cfe 0x208257ac67f186e 0x1f4c40e4b198f0a 0x2cfc06386389663))) (q (q (w 0xafc6444b4b8982 0x34c07f812c972f 0x70e0e1881c977b 0x29d42628025168d) (w 0x32725f1c5710766 0x19fc3f687fd01ce 0x31ac3f64bf98fa2 0x141433f88210fc2)) (q (w 0x44440583871182 0x1df431d89c6982f 0xf8c4be8ce30f0a 0x1e8e3d18ab6938f) (w 0x263a55bc1111015 0x227c40f4c1f8936 0x1e1c41388230f82 0x78c61c867f10b2)))) (q (q (q (w 0x227e4608bf890b3 0x2dbc61c8be50529 0x1a04375889f03d6 0x102445981bd1182) (w 0x21641c1867f082a 0x102445987fb1182 0x1e8c2978533082a 0x305c6568c1f156e)) (q (w 0x32b460f8b9f165a 0x206c60b8b2d0a5e 0x216633f89c68f47 0x10a244fccab1445) (w 0x20843e083e300d6 0x2c5c44f49c78cfe 0x6f41c387e10fda 0xe143fd881b08b6))) (q (q (w 0x263c5cf81111016 0x2cb4554892713f2 0x202a44fc7a30a5e 0x2c5c4f449f9870a) (w 0x22bc3f088210fda 0x6f408889f90ff6 0x20cc0e848af9036 0x7444578b9e83a3)) (q (w 0x14bc3d18b2d113e 0x2c5c09c888483a3 0x20ce33f87e10fda 0xa9c14e87fb1036) (w 0xb142ee87490482 0x14cc20a898f160e 0x32b460f8b9f037a 0xb162978b2d03a2))))) (q (q (q (q (w 0x2c5c40f86e70ff9 0xb1443785bc8a5f 0x307c5838533082a 0x1e8c0e88cad131e) (w 0x2a341cf41d1965a 0x1742162c5290a56 0x10ec431453387c6 0x17466208ba48b7b)) (q (w 0x2c8c01f8067029d 0x22dc3a3842509e2 0xf8c21d85570eb2 0x19fc2de40678cfe) (w 0x1fd403387bc829f 0x16f61c28ab680cf 0x14ce41085330f81 0x1304262845b1411))) (q (q (w 0x212c21447478cfe 0x1ed43c2872d08b6 0xe1c4108b1707c6 0x202c5ec85050ff6) (w 0x7442de8111058a 0x2c62162c81b0cfe 0x15cc4e4845b1182 0xb142b9893b0a0a)) (q (w 0x249c2da89e08f47 0x2c623dec52b1652 0x1414425c98f08b6 0x1e8c3de8bd90662) (w 0xb142b9893b03a2 0x216441142c59036 0xb1428288c11042 0x1ef621c883e8f47)))) (q (q (q (w 0x28443158a431651 0x1686294852b0b42 0x20dc55c88e51219 0x9c43d483f906a) (w 0x8542c948638c72 0x9a41b7486f8772 0x2c2c5d2800902b6 0x315c0cb489f83ee)) (q (w 0xd54093812501fe 0x14b420b889f03e2 0xe9433584a10c5a 0x12f41c18589070e) (w 0x202c56b84c1004e 0x4440e885a10b7a 0xf8c3de41258f46 0x49e33f8429084e))) (q (q (w 0x16240fb8c350989 0x95c331823b0cce 0x32fc005836f070e 0x6bc03387f0874b) (w 0x1d445bb8b6f10d6 0x4d40c284f3014a 0x19e33f817b0a0a 0x8ec33381f506a9)) (q (w 0x6c033836f04d2 0x2a5c53c8cd7020e 0xe0c3fd800517b2 0x14b42078417074a) (w 0x11f424d86310c56 0x16f4405812508b6 0x4440e887a30b42 0x103c05685328037)))))))) (q (q (q (q (q (q (q (w 0x128461d82390a5a 0x2f645fd823b0cd6 0x1fec2828567107e 0x202c2d883871616) (w 0x63c0ca83710222 0x6c1bf837d03ee 0xb140e885a11016 0x6e2de87a30222)) (q (w 0x49a033cbc910c5 0x95c02d80651122 0xe8465f806703ee 0x2f6440e8b471356) (w 0x168440582e3082e 0x202c1c186ff0cfe 0x16f400d893b0a5a 0x74408887a30b42))) (q (q (w 0x6e40d82c518aa 0x2162033c1c9029d 0x205440985050d0a 0x10945d68bec824b) (w 0x1d1c435872d01c2 0x13c403c87510e9a 0x1592093c67f0fde 0x12f40f3814f879e)) (q (w 0x49c22d86390ba2 0x1fec1c3882107c6 0x4945948573070a 0x744162801b0222) (w 0x4941c1832b0a0a 0x212a088c2c50222 0x44419885050656 0x6e40d82c50036)))) (q (q (q (w 0x22ca088c56715bd 0x13c2092c4150812 0x174422d86311352 0x14ba093c67f06de) (w 0x22ec09381958482 0x63c0f3867f12fa 0x224c39387fb1182 0x2ca4493838717c6)) (q (w 0x2adc00d85050706 0x74429585290b7a 0x15c45f18882824f 0x22a44f98c3884d3) (w 0xe1c40f87fd162e 0x9a455b867f1086 0x744594801b024e 0x2adc1c185bd0ff6))) (q (q (w 0xcc460f87c2824f 0x9a600d81270196 0x80c12085df0b05 0x209c3fe852f0b2e) (w 0x1ecc3b58823103e 0x19fc1c387fb1186 0x307c29684150812 0x6c0658331156e)) (q (w 0xe0c2de812704d2 0x17d44714127956e 0x2dac358866b03d2 0x9a649385b51126) (w 0x63c0c2819506dd 0xdfc1b741858656 0xfdc300827d02be 0x12f43158a0d13a6))))) (q (q (q (q (w 0x15941ea83cf0cc6 0x1fec2d0852b030a 0x14a45948269070e 0x74400d8ab7070a) (w 0x12f4468814e830b 0xe1c0c2862f0ba2 0x6c0938ab71652 0xe0c55b412783a2)) (q (w 0x30ba093c127029f 0x10543a485dd054e 0x2f6429741858812 0x10542ee83870482) (w 0x14b409287fb0812 0xcc40658c1f156e 0x6e0a7801b024e 0x165459a40cb9036))) (q (q (w 0x175c30986e50ace 0x102420a840f030a 0x49e03487be824b 0x15920a7c67f0f65) (w 0x28bc3e8418583c6 0x65633f8946831f 0x2f0a0e8c5b70c25 0x9a6065898f183e)) (q (w 0xb1653788fd0ec1 0x6c20d6c67f0359 0x19fc25941b18cfe 0x105e33f8558874b) (w 0x6ba259c67f0aa9 0x19fc0d941af8cfe 0x13ce33f84f48367 0x155a278c67f09e1)))) (q (q (q (w 0x19fc2a944f58cfe 0x12de33f84b68a53 0x12d225cc67f0971 0x19fc27b44b58cfe) (w 0x109633f842489ef 0x108a213c67f084d 0x19fc21444238cfe 0x14ce33f88d48853)) (q (w 0x14c22a9c67f114d 0x19fc4a145318cfe 0x155e33f89908aab 0x1eb22acc67f1325) (w 0x19fc34045a18cfe 0x174633f897c8b7b 0x1ed22efc67f10e1 0x19fc534462d8cfe))) (q (q (w 0x1a0633f8a5a8c63 0x2972372c67f1319 0x19fc4f746ff8cfe 0x1e8e33f8a0a8e4f) (w 0x1c823d6c67f14b1 0x19fc42e47218cfe 0x1ed633f8b1a8f67 0x21823c6c67f0f19)) (q (w 0x19fc56347bd8cfe 0x1f0e33f885a8f7f 0x1ba23f7c67f10a5 0x19fc3d546e98cfe) (w 0x20fe33f8c148f57 0x262a3d4c67f0f51 0x19fc56848438cfe 0x214e33f8c189097)))))) (q (q (q (q (q (w 0x318242cc67f1849 0x19fc2e2485b8cfe 0x217633f89088b8b 0x31c23dcc67f0f71) (w 0x19fc32c48618cfe 0x218e33f8b5a8cb3 0x2f32438c67f1151 0x19fc64e48838cfe)) (q (w 0x227e33f8b149123 0x330a453c67f13b5 0x19fc44248a98cfe 0x22be33f8ce2910b) (w 0x1982459c67f16f1 0x19fc5f646618cfe 0x27633f809c9187 0x52a3b1c67f0ec5))) (q (q (w 0x19fc62f414b8cfe 0x1e2e33f878a91a3 0x177a33fc67f12f5 0x1d3c2ef48d59666) (w 0x23f603c8cf291cb 0x2acc484c79f04d1 0x251e3a084b69287 0x10a24bdc1ad0fd9)) (q (w 0x262e39f897d8e5a 0x7da4c6c72f138d 0x2aea4c8c79b0c9a 0xa0c331866b0c9a) (w 0x264e3588b6b0b6a 0x3a43fe834f0fa1 0x25fc3dd49db81ee 0x12e43a1886b0362)))) (q (q (q (w 0x7b409484a708b6 0x1bc64a4129837a 0x6c442781ad139e 0x12e43a1886b0dfa) (w 0xbd418684a708b6 0x1ff409481e706aa 0x1fb40de83a90672 0x6c442781268253)) (q (w 0x1354008894c824f 0x1614621842308ca 0x1dac39684b9096e 0x49c35c86bb0e7a) (w 0x4a41a783830fa2 0x8ec24487ed13b6 0x192c33185950cce 0x49e2b081bd0752))) (q (q (w 0x1ff407586a302e1 0x49c0f087d10716 0x10ac33383390b2a 0x207c1d4866308a6) (w 0x192c2ae881913ca 0x2eec2b0839b1552 0x2b3c27f4127904a 0x199c093881b08ee)) (q (w 0x49e4128bbb0c96 0x1fb441089610fc1 0x1cb44e387fa8253 0x26443a685f90572) (w 0xea440d85730252 0x2a42094c819103e 0x7b633186130c96 0xc9c3b889790ff9))))) (q (q (q (q (w 0x160419c89db0592 0x126c2b386670c6e 0x1fea253c93b0c96 0x1774120829d1066) (w 0x10243a482a70252 0xea4253839f1342 0x6f440c881b0a0a 0x207c41281271652)) (q (w 0x16dc2ca85650fda 0x209409381ed0b52 0x199c35486368253 0x1dba14ec64b0936) (w 0x4941d48829131a 0x1fec101829d073e 0x7841c5838d0ffa 0x16a440f812903c6))) (q (q (w 0x20940f685950b6e 0x159440c881b024e 0x202c1bd8c80824b 0x492094c8210fc2) (w 0x209400d88251326 0x270a00dc81b024e 0x108c395893b0ed6 0x3ec5c3412587ba)) (q (w 0x1fb414e8889000e 0x18dc253832706d6 0x8ec251849b0bba 0x198c2ca881f0cce) (w 0x15cc49d40fb8c96 0x16541d4812501f6 0x20643318983103e 0x249c554864b13ca)))) (q (q (q (w 0x10ac22684530ab6 0x6e09388250036 0x7da07dc8a30971 0x1ac45b582330506) (w 0x198c335864d089a 0x209400d879f0b6a 0xdec408401b824e 0x183c4e941258fca)) (q (w 0x1a40d84127888e 0xa76469842683db 0x1c72193c05d0331 0xd52253c4db09c2) (w 0x27dc2134355861e 0xa740d844d5852e 0x199c2da8ae089b7 0x1e421344e18cd6))) (q (q (w 0xcdc1c187da8ab7 0x142427a460f8cce 0x101c22a46a3885a 0x1ac646284268d53) (w 0x1a723a4c137035d 0x10e420b474d81c6 0x1ad43ac84168f77 0x23b23edc8c30872)) (q (w 0xa4a3f2c48d017a 0x2cc47648338442 0xa1c0ce4497892e 0x16b41a6823e9113) (w 0x22e427a423f841e 0x2764141895e869b 0x17d62fa86149147 0x38c08f80b30359))))))) (q (q (q (q (q (q (w 0x38e57187588167 0x165441448b98a52 0x1a2c26788b892c3 0x25e603c81b29173) (w 0x6cc4c6c6a50bbd 0x1740ab81989323 0x270e0f985c09327 0x30a24e3c24b0dc9)) (q (w 0x206a4f4c6b90dee 0x7143e849ef961e 0x27de04e882693e7 0x6ca504c4630329) (w 0x10ac2114a0b81f6 0x288e03484249423 0x2102521c34f0ff9 0x15a45034a598ad2))) (q (q (w 0x296e6548170940f 0x3dc3e881e10fd9 0x175a52ecbd901d6 0x157455985751342) (w 0x2304195801b0c3a 0x26543e84a6997b2 0x1db425c81190ffa 0x1acc353873d0302)) (q (w 0xdec45f87510e96 0x118c3f0813f0f6a 0x2f64460832b0036 0x32a414c41199036) (w 0x1fb43a181e30dd6 0x80c52e897f0972 0x207c1d48565037a 0x118c30e855d1566)))) (q (q (q (w 0x2304195801b1032 0x1d0c43587e117b2 0xe0c3fe8a5d0972 0x97c2f087fb0482) (w 0xe7c25081191016 0x15940de8cf114d2 0x207c1d485750a0a 0x1574596861d1566)) (q (w 0x6c40c881b08c6 0x6065ec88c10656 0x202c08c863b16a9 0xf7439d879119b2) (w 0x6f452e853f0972 0xcac00d881b08c6 0x28a212fcbd91182 0x464250839f1342))) (q (q (w 0x97c3fe83831016 0x15940de8b2d0302 0x207c1d485750a0a 0x6c30e855d1566) (w 0x2064460832b17b2 0x46455a879e8233 0x2f6400d861d0aba 0x2ca208cc8c10656)) (q (w 0x18742ae8119156a 0x23041958bd90036 0x118c50388208233 0x16542da879f1036) (w 0x207c282881912aa 0x6c30e855d1566 0x464460832b17b2 0x60614b87fa8233))))) (q (q (q (q (w 0x97e398886b035d 0x12842ba898313a5 0x6c30e8ab30f3e 0x249c22684471182) (w 0x14fe5ec832b0232 0x29742ad88c51185 0xe1c3fe87fb0fda 0x10ac40c8383070a)) (q (w 0x14fc2b081bd0232 0x6d44bd46b397b2 0x118c40d84ff026a 0xcac00d84b908b6) (w 0x2f642b081bd1182 0x1cac39e873110d6 0x206c2708a1c836b 0x32a443b89db035e))) (q (q (w 0xe241c587fb0fda 0x21ac0da8a5d0ffa 0x114c40c88c10e62 0x6f41958119088e) (w 0x1acc4058bd90ac2 0x14fc08c842b084e 0x7b44f487fc836b 0xce44ed81f9065a)) (q (w 0x23042d48caf0b22 0x14fc2b081bd1032 0x1f0403481b50742 0x2f64195811908a6) (w 0x1a40da83a9103e 0x46422987c11032 0x2b12196cbd90656 0x26e465785910ca2)))) (q (q (q (w 0xe841d4881f0b52 0x46449388191182 0x6d2270cbd90656 0x7841c584e114b6) (w 0x464229832d0fda 0x2f6429f85610656 0x18a416987fc836b 0x5b422d838b1016)) (q (w 0xf743cf89510fda 0x109c211881b00d2 0x1da43978791173a 0xea42b485810ede) (w 0x6c2ca85a9103e 0x111c21588191182 0x46422987c1089a 0x6d44108bd90656))) (q (q (w 0x1e7c4dd895082db 0x249c22684471182 0x6d45ec832b0232 0x276c3f6432d82da) (w 0x29743fe838b0cd6 0x13c425c85050ac2 0x1ca439588bb0e7a 0x206c23183e3173a)) (q (w 0x2304195801b065a 0x464215881917b2 0xcb60b681b51042 0xcb41d489b7103d) (w 0x11340da857702da 0xcac00d861d0232 0x46640c8bd91182 0xcac5ec845314b5)))))) (q (q (q (q (q (w 0xeb45a9825082db 0x11413880bb05f6 0x18a42c0858312ae 0x13dc58985c70c46) (w 0x22ec3be87910ed6 0xf8c2b487290e56 0x1a40b687ec8177 0x10ac1f180bb084a)) (q (w 0x116c40f84530f82 0x198c2ca84711036 0x187455a898f093a 0x2f6419589270036) (w 0x208205dc8c10232 0x12744c180bb13a6 0x2ad42ba898f08e2 0x230408c801b0c3a))) (q (q (w 0x2f641958927088e 0x1a435881ec8177 0x5b40db87ec82db 0x130425e80e10742) (w 0x18740de80bb153e 0x10ac46081190036 0x2f6419584530f82 0x15845598c1e8177)) (q (w 0x46455a89270176 0x23045ec801b0c3a 0x250c2ae40bb8656 0x187408c8ab50176) (w 0x2f6419588c10036 0x2ee1a8866c8037 0x1ff208cc3831015 0x202a0b6c7d101d6)))) (q (q (q (w 0x1ff20dac385109e 0xb4c40541b799e6 0x9c6169832484a3 0x1582045c38d0115) (w 0x241fb42fb83ba 0xcb65e184808657 0x1092223c03f0d1d 0x79c3f0425f84be)) (q (w 0x13862d489b68903 0x207229fc6331049 0x16dc584463397f6 0x1ac657687fc8cdb) (w 0x1ace2ae842b0849 0x274a39dc4630971 0x53a3a5c5d7080e 0x13d23a8c6250f26))) (q (q (w 0x235c31647698a0a 0x135c07484b48edb 0x1ed62898ad88edf 0x10a245fc7410971) (w 0x230639781b30962 0x32c24a1cb590ba1 0x144428784f707d2 0x1e141d583a31176)) (q (w 0x118c1f187570ba2 0x6cc21084b887d3 0xac055475789ee 0x239c31649518102) (w 0x224e4498b0491cf 0xb60168105111d 0x1a94447c01b0bbd 0x19a4bdc1ad12af))))) (q (q (q (q (w 0x1862033c50b07c6 0x112c056497f8b5a 0x34c0cc498380c6 0x251600d89449343) (w 0xb1a4dbc5890cc5 0x6ba163c1f303ea 0xd5433549bb80f2 0x1dfc31643558cc6)) (q (w 0x1a1457187b093b7 0x10e43dc47b18bca 0x28760f38892940f 0x239a514c72f0bbd) (w 0xf7421248e787c6 0x231e463876294b7 0x207a52ec79f0ac1 0x133438e49a7934e))) (q (q (w 0x10bc38e4a698992 0x14643e14435886a 0x251c2ef4a6f8d0e 0x1eaa548c3a9128f) (w 0x11343cf47ab8c7a 0x2aa64a083a4889b 0x174255bc9090ab9 0x276c2e64abb8036)) (q (w 0x20bc0a4881493b7 0x71e0e3881c902b 0x1b92417c9990b79 0x1a142ef499985a6) (w 0x12e4245846e958b 0x101c2064ac7896e 0x1b5606286d4881b 0x2ed2567c0e70cfd)))) (q (q (q (w 0x254c22a4ad183ca 0x2b5e0ad819692a7 0x2bb256cc0790851 0x1d4207dc0f701f6) (w 0x1e5425a47518ad2 0x1cee1d4873a8f2b 0x20724f7c9ef1031 0x12742434ae19436)) (q (w 0xfc42ee449d8cce 0x2c565e387f09613 0xc9a462c8c515b1 0x6f45988b7702be) (w 0x1f1c3e288369633 0x1aa61ea86a88f8b 0x17e002805f1235 0x17e23e3c98d10ed))) (q (q (w 0x31a4451487793ca 0x2c6e21e8426931b 0x1992596c3dd12b5 0x19aa1a5c34b0c9a) (w 0xf143034665869e 0x3ac25b4b338782 0x53a5a9c4d1166b 0x1d444124b558e7a)) (q (w 0x1d4600d8821103e 0x12ca5acc21514e9 0x7043e04b5b899e 0x71a0e0c7e10fda) (w 0x1a1c4594b6b822e 0x8fe161823e8d0f 0x1eea459c1db1325 0x1a0c28d47bb8d1a)))))))))) (q (q (q (q (q (q (w 0x276345809c8a37 0x17a345c5131131 0x3241fc405f83e2 0xfe61cd8c1e8193) (w 0x22ba44cc01b13ed 0x1a243c548af8d0a 0xd61cd80348d13 0x254a3c5c68d0fb5)) (q (w 0x6c57a47db8736 0x27632b809c92a7 0x2342341c6830f55 0x114401a468d8d1a) (w 0x1eae1ce87da806b 0x14ba3edc01b1121 0x6c173452f8036 0x2246203855c85cf))) (q (q (w 0x18544af887711b9 0x2346549842490ef 0x2d0246ec62b0979 0xf74508499386f2) (w 0x1b3437782b493ef 0x1d2409b889a856b 0xfd620383f49137 0x6320c1c1830c6d)) (q (w 0x18044e9418d8c96 0x185c66786129423 0x184e5b685f30e96 0x5e40ba80490341) (w 0x5d6142819a8093 0x306a142c33f0b41 0x33740d74af58292 0xbac31c483f907e)))) (q (q (q (w 0xf6c43442eb88fa 0x2d06027817890d3 0xb725bccb150f85 0x67459842dd85ee) (w 0x1a944dd42f7837a 0x30e444249bb8bbe 0x3fc313488596de 0x2de65bc87f08c4f)) (q (w 0x206c3e085411015 0x38a2a0c7ed0036 0x3fc06840e38036 0x126024819a81a3) (w 0x140a5c3c3a90749 0x17825b1c50116c6 0xd0a5d2c5d71756 0xd0626e84e50682))) (q (q (w 0x2b621a1c9d70bb9 0x207226ec6f90e5a 0xfcc538410d821a 0x15c44d58ba489cb) (w 0x7462f981d08df3 0x13fa4ebc64d179d 0x9c1f984c10be2 0x30a22f8c67708f2)) (q (w 0x77c0964a71983a 0xff439041df8056 0x275c5d24bad8846 0x105c2198c46976b) (w 0xaec0fb4bc38966 0xe841d242b7856e 0xe9620287528577 0x2aea3a9c0d315ad))))) (q (q (q (q (w 0x162c3074ad79156 0x4241a784c50982 0xb1616982c48b17 0x1ae03582af1105) (w 0x1092157c97d0c59 0xc34096488387c6 0x1f743ef430d8262 0x1f763f1880d0272)) (q (w 0x1f7e00d88e5118d 0x227a3f1c6a51181 0x14c20c48c18496 0x239665187d0918f) (w 0x25f61d088651715 0x21425e3cb171061 0x16ce1d08b8b0b66 0x208c3e08c391801))) (q (q (w 0x2f3648980ca9793 0x1b9a55ac61d1569 0x30c25e7c24900e2 0x10042e34bd981e2) (w 0x8842c1440187f6 0x10444af4be38452 0x15c4670495f8c2a 0x2fb623984c097cb)) (q (w 0x2fe62398c2b132d 0x199a309ca670c25 0x73440e40cf819e 0x2e8440241cd8fa2) (w 0x300626787b29743 0x6d260ac24b10d9 0x2dac00d85bd10d6 0x1f443fe80e70a96)))) (q (q (q (w 0x4401f8152836b 0x6b405983231822 0x21ac35586fd110e 0x18f4343865f0f42) (w 0x152c5b584e30036 0x30444fc40b381ce 0x2ca32fc0e70dfa 0x209c0da865f0ebe)) (q (w 0x2ce3e88c370ffa 0x6d63d0863d11e5 0x4403683cb092d 0x6b4090811f0646) (w 0x21ac35586fd110e 0x105c25983ff036a 0x152c5b584e30036 0x2cc3fd80e301ce))) (q (q (w 0x30dc3fe88270fa2 0x2ce594892c80db 0x28a2071c72f0851 0x258430c411f8036) (w 0x21c40a782a70ed6 0x2c6c21388230856 0x4861d4801b023e 0xaba0dac8eb126d)) (q (w 0xaba1e5c01b1716 0x2b34577839f0b66 0xf2c2b88169127a 0x248428183dd036a) (w 0x20c005816708fe 0x19400d807f00f6 0xf2c5b0808a8107 0x22e1ee80650106)))))) (q (q (q (w 0x11fc042838715bd 0x24e2042c08b0a06 0x207c0a7876b1932 0x1404285670ae2) (w 0x206404387fb0036 0x15c448080848117 0x1c4428d8af2810b 0x148c39185e30fc2)) (q (w 0x14440e83eb0bba 0x10ec21884370076 0x14142138b870016 0x1cbc3a0845b08fe) (w 0x177c28185010f4e 0x2e2c1e583dd15c6 0x6e40458085103e 0x170c30e80651032))) (q (w 0x20c3e084e90036 0x59c5d181b48107 0x20e0418479117a 0x206449c81210f81) (w 0x21c03f87fb19ae 0x8c5c4881f00ca 0x858042 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(13,129),(19,14430126215),(22,6752269527285920596103),(23,7416311777694326096007),(26,8892249488366194991249),(30,436881602803654685),(36,4462669911486872350414054800654482),(47,53199119357152700186869899),(51,4722848421362194964497),(53,34155954825249610090799121),(54,9150404799262721056799),(65,1094503916765438095),(66,1094503912738775175),(70,95668115996815),(71,13577312604388663763017),(78,1035928528602734689),(88,29319808793396580555415574),(89,1013424278790725789),(93,1121530463204581529),(100,8634067138824306352275),(101,133605495619799),(103,9187577560622266007734),(104,64987511238522682488291475),(106,64383048328715367900954771),(111,64078972100324597892792456),(113,235850210787342),(125,26297162157928485549760526),(134,123155772473377),(136,8670879544034477555811),(137,1040449725516931207),(140,1499194),(143,335),(146,1035930179346415677),(147,72846451650959024357851345),(148,11585609222867453886511),(149,8080597252170094690443),(165,74962256289190918019350625),(166,1824007880823758854),(167,3440768),(169,27202970889757340920266758),(178,986374640459923590),(179,120407194820742),(180,1040455773099180166),(182,100065759387671),(184,1302574),(185,837756402579759239),(186,66497783078335928956305556),(187,777500098112323837167787278395),(192,1360182748199043086),(193,9003105598140916899991),(194,123709018071185),(198,9187573050424696651975),(199,118211594149912),(201,121508719665298),(202,576511335945879578),(207,66497856869826268782346380),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,1288046537603203086),(219,442414),(223,86871888822305),(224,86871888756769),(225,123155504037921),(227,123155503128607),(230,123155772538913),(231,34759827421229969580310534),(232,9187564045424129581225),(239,5866753748655930482823),(246,1288047087694561297),(247,222104838832168),(262,1044962122311000233),(265,571983915489858026226276548746),(269,1094498968694874259),(285,16712106153),(287,8892371075658583056529),(296,102262299353139),(303,2951812335760220307470),(308,1035949424961577160),(312,11437499272096353927190),(315,7707632597100673135379230344486984),(322,4722911482202137485337),(324,8855504637145870639246),(325,8892389092256384262289),(334,1504320478410629134),(336,100067437764751),(346,4132304886632550826000),(347,98967926202513),(349,1540340479873966162),(354,4464630029826598035485),(355,131953543487662),(364,17531416866987303042629638),(365,18943669410329915171187442776304508942),(366,34456525938062699905761286),(369,1121529913046163637),(371,73448995856122863337988127),(373,1094498968694907027),(379,67707963312575267686416417),(381,123709823377565),(385,9187577560622870315190),(387,1053963273782313099),(390,815239503753166984),(403,66496823744058005491163275),(405,119860459298963),(406,8929260079450714431688),(408,123160135155913),(416,4464512927989814886425),(417,71335294236808805858263178),(418,7859263322892843270280),(421,9187573055923462529205),(422,12359895043470191624224),(426,1121523862779265176),(427,136351858475181),(459,220457719136328),(466,32946770778245046251094044),(485,126458199097358),(500,4722884455656772526111),(506,128657491894475),(508,126458670014677),(512,1630361895557537869),(513,12765583798204147130397),(518,7564079388915934544008),(523,12987084341976047943712),(529,183623811153990),(530,183623811153934),(531,183623811121166),(532,183623408467982),(538,224307956056145),(545,1585320400987529296),(547,1751915099662180358),(550,1085491220087267537),(556,9187568551772603121808),(558,3357699280217485934598),(560,104576326562183575138156550),(576,123705863905308),(588,162181455118376),(590,9187568539678109270162),(595,1837521980254421017),(601,12987084341976316444704),(602,1540279456911474710),(603,1540279456911376406),(604,1540278906820018198),(607,968389382095683719),(618,827035228664883612133678768142),(621,100955858443749600448995342),(622,1400660170740457503),(624,9187564043226314358984),(626,8966176086146227085451),(632,1558296054712647754),(633,1558296054712582170),(634,12987084341976316379168),(635,1558295504352788506),(646,1666466566462398514),(656,1094498419207758029),(660,12987084341976316444752),(663,1035927980456927274),(664,12987016787981636993041),(665,576478346570022926),(666,128108541304966),(667,63778184716348),(668,12322888965331752443921),(669,8276050094276458852959615952977930),(670,10551974491763392094230),(671,134155586912370),(672,981886983952531488),(673,6937411062853300212682059015684176),(674,517290349550164463064450039035320150122540),(675,26599578080272879938953242),(676,576486592974413846),(681,16926990841650492131688462),(682,66528171720760),(683,576491542320398358),(684,4722911466257004249113),(685,1504246260704862239),(701,990912328639283339),(709,9187528014428556943513),(720,576527280542253112),(722,36271648864101102147436584),(732,118211594117267),(733,1121530461124231337),(734,3539072),(735,74962293200719305290121384),(738,7708172342584394489531290641326106),(744,3408000),(751,3506304),(760,1094503916833038551),(762,9187564045425672847533),(763,1058458625931321514),(764,1121528812594897041),(765,14020034461607534485564),(767,9150666051479267508390),(775,9187428909396083916950),(777,1085496717980836020),(778,1121528814205984944),(787,64986551913254707258335368),(790,3473536),(791,9187573052623585460403),(792,100957481266341228285886534),(793,123155906756641),(810,1117026313418735794),(812,940940819793613608619046830160),(816,576527279736946744),(818,136904768413849),(822,136905372278937),(823,945838393240854617),(827,1094495670428688586),(831,4722776342873476685846),(832,15090940898555117887506),(833,66528171884636),(836,544997684231667760),(837,481935191867473949),(838,62128917250080),(839,213856219643910),(840,4169446096401391386672),(841,216055242899462),(842,218254266155014),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(848,1896072624640409638),(849,12987084341976249245728),(850,3514655),(851,3547451),(852,1080992018707652811),(854,1585333595798208585),(856,10552357313124948500494),(857,1504325985364426766),(858,3383583),(859,1121529914053157045),(862,4427475311459307946008),(863,12322934004626560786446),(868,3318049),(869,216057524879400),(870,218256548134952),(871,220455571390504),(872,216059672625224),(873,3187043),(874,120960977133715),(875,3186983),(877,162179173138438),(878,3350823),(879,32038452888361113923944458),(881,586835264922934209310628372494),(882,576493191252230170),(883,4722830383870988599310),(884,2951812344557387202574),(885,3547439),(886,1918682085339255078928),(888,1117026313418776754),(889,1666430276136091730),(890,12618523254323059023903),(891,3449143),(892,9187573052624927801524),(893,1292563332980850710),(894,3547447),(895,846853145309220565352855535686),(897,14314948153214964662301),(898,3416379),(899,544759813427198308464242081834),(900,32644945066126123295170586),(901,13872496542763753201720),(902,129758144315491),(903,10551929453568162258970),(905,195168951697480),(906,3285347),(907,3318099),(908,222656742391880),(909,53332421574688),(910,224306009833544),(912,826975986097646090927729082438),(915,576478346570055702),(918,3481935),(919,3514703),(921,3187027),(923,4722762847470307696671),(925,12618090917005437362198),(926,3449175),(928,3514711),(931,7932775542222855159822),(932,10551803340134145040398),(933,1062978719844090065),(934,15089576277628300640262),(935,3514715),(936,1089999768120098866),(937,56826413324833400894414988),(939,7018560560291902968519430714376214),(941,3514721),(942,32342160285472444234817567),(944,1414180314733232157),(945,1558374128561045530),(948,12987503193784427610144),(949,3449191),(950,3022976),(951,12618117929806504124441),(957,3383659),(958,3416427),(959,3481963),(961,716152614832693382),(962,576519582350270546),(964,1666398390298755122),(965,34155733468806181718056982),(966,62129588469840),(967,128658296430691),(968,3416435),(969,3449203),(970,35063091916325800731099158),(972,36272091640008665385730100),(973,9003105606939157643476),(975,123709890977992),(977,940939013525417476616874319901),(978,36573880323514957748928556),(980,66528171753532),(981,131955691233437),(982,183624683593798),(983,11585037195888474431514),(984,63779258589244),(985,576514084523606048),(986,1094445084302598173),(987,4722884453457749278807),(988,62129588273200),(989,1585329197751664672),(990,4722884455657577693222),(991,576524531696156754),(993,576514084792041504),(994,131956428898385),(995,4722776342873476685838),(997,10469777501),(998,8117553796213009211526),(999,1058470171944280203),(1001,86871888371745),(1002,56825306493165181198278796),(1003,14905478146905801613352),(1005,95668115079190),(1006,8043618172539943247899),(1007,1089999767314554906),(1009,129660504260977257531785230),(1010,28110587807869520008265734),(1013,837756396002205711),(1015,544999334170386520),(1019,1080950778497736734),(1027,1080963972637270070),(1034,8855419042361449373723),(1035,74961665795205130460020768),(1044,13208337187767973240879),(1045,38689906390266571559239730),(1047,576490992228941846),(1048,1531950),(1049,11142090152090762821673),(1052,131955691233424),(1055,86446239720617418101612558),(1057,576493741612089370),(1058,133605361377478),(1059,95667176218673),(1060,1504264404458881094),(1061,10551803352778528759833),(1062,9150621011627119288416),(1063,10551947470165694996502),(1064,1094503917638443206),(1065,544988887400448032),(1066,1010267275345448851108805279782),(1067,34155733486820580227538966),(1068,3473521),(1069,62129588420650),(1070,4722848401019082522671),(1071,3481959),(1072,38687803191194301768220703),(1073,576487143736950822),(1074,74962367014719950362837190),(1075,8264979077780931534899),(1076,4787223137138765071650748412035208),(1077,3547423),(1078,11142297321521979711530),(1079,1040455773166362759),(1080,4722830383871055749134),(1081,2482463),(1082,118210990121095),(1083,75264598474126657527873681),(1084,11142315338119512449038),(1085,1094477525801844870),(1086,1711434386102509621),(1087,8855504637700055998634),(1088,118211527385238),(1089,1504261105521393678),(1090,594258976739731295306709721114),(1092,71636972158769917806723212),(1093,88521223381088),(1094,128108541436114),(1095,428),(1096,123709823754443),(1097,132506251952285),(1098,8117553798961654112390),(1099,120407060603014),(1100,1117019163707097185),(1101,18136064199188913963900942),(1102,1080992568060379195),(1103,576493741612023834),(1104,3481903),(1105,1121528813870252205),(1106,8929282601847367581901),(1107,576478346570022929),(1108,4722884429816101527578),(1109,3416445),(1110,213310893555784),(1111,63779258589276),(1112,120410952876179),(1113,8117283551094550700171),(1114,1094504467595583658),(1115,3383631),(1116,544988887400505424),(1117,3416411),(1118,118211594018951),(1119,1932092074401251350),(1120,4722848401019082498074),(1121,1288055334098952214),(1122,1292573779683565599),(1123,71334740861516985543000203),(1124,13208413754460270542886),(1125,8633787858466026315806),(1126,69519949954279140380377110),(1127,118211795402899),(1128,12323415953562860650510),(1129,14428987415),(1130,4722776328030002585614),(1131,3481969),(1132,120410080493651),(1133,6494024117452704669832),(1134,1103515514604019910),(1135,1085496168627437740),(1136,8892384587557446713513),(1137,833263249520951440),(1138,10552222205137134026783),(1139,576520133112717354),(1140,7674750867052342616200),(1141,118208171532426),(1142,3099395317538511470598),(1143,1918659564040838266886),(1144,32340684347767820887670790),(1145,13872496542762679066649),(1146,1116979576859156510),(1147,11142315338119445266446),(1148,13208332681418425950255),(1149,15101198369),(1150,12281176079),(1151,129207784136843),(1152,129207784038539),(1153,968389381894381715),(1154,936859236700323945),(1155,13355951674953587712047),(1156,1035951624186159304),(1157,186372858675272),(1158,1711429987989159996),(1159,136349642858551),(1160,17833685210871661313736710),(1161,1094495120404332698),(1162,1657386792460615728),(1163,10469482555),(1164,136355885252797),(1165,435805674616520401644369838214),(1166,15570215027),(1167,986406525961584774),(1168,120410617782426),(1169,8302003221998886633617),(1170,128108205932745),(1171,132506252378321),(1172,9150670557827942711496),(1173,14094090326),(1175,15101173920),(1176,129755929460842),(1177,121510196510920),(1178,136905439903956),(1179,133605361377430),(1180,1302582),(1181,133605831188693),(1182,1094498968963555482),(1183,1013430326775750810),(1184,27506272503542194532073478),(1185,576524531696025650),(1186,53332488683552),(1187,576509136654090262),(1188,1414162721943052317),(1189,9187564045424129376432),(1190,3357685765020355543046),(1191,1099011915513651410),(1192,62870636662092568835793031),(1193,1116992773346967574),(1194,1085496168627806416),(1195,287),(1196,73752592532275843088703636),(1197,1630365194696540234),(1198,62871485144761566481203340),(1199,1121528813870227632),(1201,12322888959833321889823),(1202,7933050323380293140618),(1203,1558298803491651610),(1204,1585329197751697440),(1205,1085497818096238760),(1206,1657386792527921249),(1207,61057026490673648194666635),(1208,71637378225854510466957447),(1209,1085494518957400233),(1210,1585333595798052896),(1211,108211921663782136115421254),(1212,1288055334031802390),(1213,17594266632214),(1214,74962367014719949221986375),(1215,1085494517749383337),(1216,129206173646947),(1217,72845344589573134576918664),(1218,123708548259985),(1219,837765199746654355),(1220,56221766037669437796352171),(1221,188571210792974),(1222,9187573055923462873261),(1223,126458267320520),(1224,576477796478664718),(1225,14020102020550418194477),(1226,136905573720217),(1227,133605831123122),(1228,4722884429266077171738),(1229,1094503367077224661),(1230,133605092483219),(1231,2730433392477196206094),(1232,66496823744058005826723980),(1233,130307229122760),(1234,1058466873409265803),(1235,13208904651218371756102),(1236,129207784259659),(1237,136904701657257),(1238,9187577560622870356153),(1239,1121523315976364201),(1240,1121529913046130869),(1241,62128917282904),(1242,8966176093294126874824),(1243,1121530463137849543),(1244,136905574195431),(1245,576486592974413850),(1246,981871590654828571),(1247,64987437370481044064665735),(1248,1058469622188753101),(1249,1117024664621220021),(1250,508965587939713083),(1251,4722848400468722704410),(1252,1117026313418997970),(1253,1058466323049701515),(1254,1612416766616289350),(1255,11437373169657520209951),(1256,9003002017000365203609),(1257,1062978719844090060),(1258,12322934004627232448586),(1259,1121529913650462901),(1260,1121528814205984976),(1261,576519582752784426),(1262,1288047087694594065),(1263,118211795427475),(1264,1085496168627699916),(1265,123623216985036756824997898),(1266,1121529914053157077),(1267,3210111812980367835146),(1268,10588822942266880737311),(1269,195164521971718),(1270,1085491220019650705),(1271,12618554848791562485782),(1272,186368428949510),(1273,83565098557457),(1274,127558852591655),(1275,183632469254214),(1277,111833755868118619773624370),(1278,120960976576539),(1279,986406530055225478),(1280,8966158071747718054092),(1281,9187523510829667803318),(1282,38689869460746877603864623),(1283,62129588412464),(1284,4722884447410435317786),(1285,26297162157915291007500302),(1286,1080993118353596618),(1287,8966198612941531087050),(1288,8855495625552462184620),(1289,12618009843415447429145),(1290,3357699280767241740306),(1291,1666466567536140370),(1292,36271648796553706417479720),(1293,1657386792460812385),(1294,132506251927705),(1295,14429634643),(1296,16711614581),(1297,1504246260973166609),(1298,544757697290793403921059741836),(1299,1013430876665806993),(1300,2744448),(1301,34457559077345613054541842),(1302,7627077366491404415415201427030088),(1303,118211594150041),(1304,11142887295272188502030),(1305,132503232192657),(1306,113652604392412726822567977),(1307,14020070494803673833564),(1308,1089990971021230278),(1309,1089998118048161993),(1310,1085494518957662409),(1311,75264524655623515695136942),(1312,14430126103),(1313,136901614051382),(1314,118210789040281),(1315,127008023060630),(1316,1062978719844090057),(1317,8966203116541158547657),(1318,131947905646680),(1319,118210788843673),(1320,127008022667399),(1321,9150679564477508780242),(1322,1094504467595583690),(1323,1044962121573015718),(1324,9150638968851158327395),(1325,183632065593358),(1326,123709756604576),(1327,8486484144393913065499),(1328,123709823377561),(1329,1058466873409249419),(1330,222108463186019),(1331,1085496717980950733),(1332,1837521980254511180),(1333,14429634631),(1334,198465338834984),(1335,53331682918429),(1336,12359710373342997692447),(1337,1058470172011749515),(1338,127008761258150),(1339,8966180598543021744346),(1340,127008022642823),(1341,118207768879242),(1342,1094501167718375624),(1343,8929215044004330766538),(1344,1085491220020101280),(1345,1085481871217631337),(1346,225331384385906642155947089938),(1347,1657386792259428429),(1348,202317723664461),(1349,1089990971021205705),(1350,1085496168560730313),(1351,14429085719),(1352,576517383058546710),(1353,120960977158219),(1354,121510733349021),(1355,127008022716551),(1356,118210788843655),(1357,8560329705972183711912),(1358,16712106041),(1359,1121529364297343187),(1360,9187573052624995147950),(1361,1058466323184050376),(1362,1085496718383489169),(1363,120960977551443),(1364,6936809416135599331503817682403334),(1365,1121528814004502732),(1366,71032730754029767500349595),(1367,1504264404458881038),(1368,136905439903965),(1369,1121529364297343197),(1370,136905372541043),(1371,1035951623783448776),(1372,1630365194696540251),(1373,416),(1374,1094495670428213395),(1375,1121528813870399662),(1376,75264524642109967161540760),(1377,136905439715529),(1378,3506289),(1379,846853145309220564801958363154),(1380,134706416558269),(1381,6752269527285920612497),(1382,1094498968963309715),(1383,38688983800832165461352473),(1384,7416298266895443984529),(1385,130306826453197),(1386,986403230916870298),(1387,381),(1388,1504242962169978911),(1389,53199119357155448965939336),(1390,9187573052624927908041),(1391,8670987639222433071242),(1392,1657447815758831720),(1393,3383424),(1394,986399382491603098),(1395,1666395090622799925),(1396,1711434386572542012),(1397,13208413748962376736809),(1398,10551929453568162258958),(1400,127006881923177),(1402,12765628834200420835359),(1403,1121529913046376658),(1404,118207903088787),(1405,133605092409491),(1406,9187573055923731357870),(1407,1085495067505270953),(1408,86441553801713007995387935),(1409,851282596369686674),(1410,123708481208477),(1411,121510196502728),(1412,1062978718434410635),(1413,136904701190297),(1414,120960977551507),(1415,12618090910408166268950),(1416,5903674262249538740366),(1417,1630361895557619754),(1418,1008926173902381086),(1419,10603585551),(1420,67707963308071667656384545),(1421,1504264402646474766),(1422,116009685147786),(1423,1094503917571096746),(1424,14020102016151365050397),(1425,1558304301117038618),(1426,1842004685268148230),(1427,1824007878944710662),(1428,123709890822301),(1429,8670987648019666911370),(1430,1630414673122517090),(1431,8117414157133615882380),(1432,123155906789409),(1433,13577380161132188737607),(1434,12617969311017995788313),(1435,136904768422005),(1436,616566986052654815771297906832),(1437,98416425255046),(1438,1094498968695120058),(1439,8966135548799832473746),(1440,8043618172539877081231),(1441,1094498968963571890),(1442,73450582456316567458594962),(1443,8523413684433464967302),(1444,6789122481387425939603),(1445,8966135551550222188726),(1446,131957301944492),(1447,1612398074918617126),(1448,1040449725651321031),(1449,12618009843414642122777),(1450,2809984),(1451,129204025663563),(1452,1040455772226838663),(1453,106390195037559124419862560),(1454,11437499272096421175334),(1455,128107534688406),(1457,8929210537655118545042),(1458,1121528813870399654),(1459,1414162722278776874),(1460,13208990287230585815110),(1462,129207784546474),(1463,86871082655759),(1464,13577380161131920097297),(1465,576510785049116686),(1466,12617969311018801094687),(1467,123155906691105),(1468,67707889390474486385737758),(1469,1085496717980573866),(1470,67707520536664406315245599),(1471,26296202859679909463449614),(1472,164378196393990),(1473,1035914781552861214),(1474,86867525984283),(1475,1540287703315832914),(1476,1094503917571063974),(1477,15436791879),(1478,1094503917638443174),(1479,127008760971335),(1480,995415378779332754),(1481,123159598211216),(1482,1085495068646342832),(1483,1085494517279613073),(1484,224308023312483),(1485,12322934004627232448526),(1486,1504261105521393734),(1487,1013429777154179228),(1488,8634112154473641828406),(1490,1058470170803470504),(1491,96217066512527),(1492,123709286916241),(1493,130304208887976),(1494,826975986208353579167042306118),(1495,1094498969366208720),(1496,1085494518957547689),(1497,1085466478122467473),(1498,9187573052624592257192),(1499,1049465722005807314),(1500,1896078671618916402),(1501,132506252443860),(1502,7932820613957418115208),(1503,132505379938449),(1504,990912328639144093),(1505,15054128501591082991648),(1506,13355929156955920621615),(1507,12550651919),(1508,1657456613932228655),(1509,118211594559689),(1510,1094496219915960474),(1511,4722830386070548766731),(1512,8892398125847945208020),(1513,1121524415823773900),(1514,321263112565330333312722423503567937839244),(1515,118210789040295),(1516,11437373171306787553299),(1517,1117024664621293736),(1518,73148498570861897797746822),(1519,8892344068353730928655),(1520,1121528814071316649),(1521,1612345298024603689),(1522,1094503917570711699),(1523,123709756276893),(1524,129206643695786),(1525,6789217058629136621704),(1526,133605092925590),(1527,108203104088588605979025455),(1528,224308023345251),(1529,119860794843274),(1530,2103172047373022330904),(1531,8707921672960638042284),(1532,8966135551550423122054),(1533,86871619936289),(1534,1080993118353195178),(1535,128103306305670),(1536,4722911471756710117408),(1537,134706416476340),(1538,1116992770998689846),(1539,11437526291494759424041),(1540,1099011914909573335),(1541,990912328102273181),(1542,103367622207080622914215958),(1543,136903225057464),(1544,11437499272096421175318),(1545,8966171585845403492552),(1546,91277847448039477437923375),(1552,1094502817254269082),(1553,1094495120404390089),(1555,123705595469969),(1556,11437373169657520111647),(1558,1008893184392421391),(1561,1819518574713471015),(1562,9187311814154826997899),(1563,136351656902713),(1564,131951059410991),(1565,1080965627274182828),(1566,13355951674954057474095),(1567,594274089419844137426158207116),(1569,1504258906229702670),(1570,222657614946376),(1571,224306882388040),(1572,1058470171944239243),(1573,222109000056931),(1574,1044962122311319761),(1575,10847144907794660253719),(1576,15089702393262884872232),(1577,1842038771873669164),(1580,1040455773099180175),(1581,1914089222441812010),(1582,1751932692720738310),(1585,1085496717511073962),(1586,123705796829329),(1587,8966135553199758000274),(1588,9187573055923462873297),(1590,123709286514833),(1591,1751930493697449994),(1593,17833574498879822037737478),(1594,136905506594969),(1595,1121528813869989997),(1596,3911169165217732329512),(1597,1823983689688825871),(1598,1085491220019675281),(1599,129206173704365),(1600,11585037196439035723823),(1601,1360173952038944806),(1602,72845455256526777952116878),(1603,1585329197751689248),(1605,1121523314298642585),(1606,10551947470166701637663),(1607,123709823328401),(1608,6752323570481717518472),(1609,119853277708320),(1611,66497856824778177679360139),(1612,13208332681419566800943),(1613,1058458625931436205),(1615,819741997224288271),(1616,1085496717980688557),(1619,16106922065),(1620,9664061455),(1623,136905372786872),(1625,1121498023584923801),(1626,297137952068374072137322389544),(1627,134702188298408),(1628,66498483964537087903039633),(1629,66196547657538609962229900),(1630,55617266144289887205113992),(1632,62870046285209169762017416),(1634,7859141725703172726934),(1635,111829881506892948957519927),(1636,118210788712583),(1638,98967926169768),(1640,614090803558139169737283010694),(1641,6862891436128740794384),(1642,465519862336850895076083253388),(1643,14429577351),(1644,1058470170803527819),(1647,1035937327380496551),(1650,1040455771018895529),(1651,12765561280206010277919),(1652,34456636605016344422055954),(1656,121510666264714),(1657,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x524043c6e104a9 0x26441368147164e 0x462045c6e710e2 0x22c0d987fd0292) (w 0x22e00d85bd10d6 0x23404987b503ad 0x3bc12486950d8a 0xe0c40587c701d2)) (q (w 0x3404580f70ffa 0x2143f680650b86 0x2e2440f87fb1032 0x23600d80210046) (w 0xd9c0fe827319d1 0x4661b28299052a 0xf7c21985511551 0x2345c583cb1886))) (q (q (w 0x5243e381190492 0x3bc3fe83831016 0x1cbc3a0808b01ee 0x16f42ef86eb0d4e) (w 0x170c30e80650ff6 0x2143f6800d0036 0x2e2440f88191036 0x12e2045c0210046)) (q (w 0x10a421b845d16aa 0x1ff407b8a291886 0x2043e08b8b0712 0x6c03288190116) (w 0x8c5c4881f001a 0x206c04287ed0042 0x22f2045c0231992 0x255c0d7408d88f2)))) (q (q (q (w 0x2143f680650233 0xfac4c58b868243 0x310a0dac72514d2 0x5140da842d1452) (w 0x1ff41c1880b164a 0x12ca0dac01b01f6 0x21ac3ac81b1095a 0x14142148731116e)) (q (w 0x116c28184ff07ba 0x1940908135036a 0x1fb4006801b0b86 0x207c40c84e9010a) (w 0x2e24045808d1716 0xf2a090c0210046 0x7f628181b587ba 0xd9e04682af80ca))) (q (q (w 0xf7e00d8b55170d 0x13ec1c1852302e5 0x267c2a383dd0ffa 0xf7c22d8367026a) (w 0x20643f6881f00ca 0x25da0b9c81d011a 0xf6c45685950da6 0x10ac1fd83c70f3e)) (q (w 0x1cb41ee8c4309f6 0x1ae435d899f0ed6 0x122c1b381b1026a 0x1874032845b095a) (w 0x20643f680190b86 0x4840b9881d103e 0x214045808d1716 0x5ce01080231712))))) (q (q (q (q (w 0x140208cc1190fd9 0x46608c8135036a 0x6d62de886b0e91 0x202c08c85230fc2) (w 0x5cc07d87fd0706 0x1945c58121103a 0x206404287ed0036 0x8c5c4808b011a)) (q (w 0x37c0df41198042 0x4860de851f0a46 0x2d520b9c1bd0ac2 0x15445c343678036) (w 0x1cbc27d8c4308b6 0x6c1e585df07ba 0x5cc40e881f1032 0x8c5c4808b011a))) (q (q (w 0x1c00f80210032 0x2d5408c808500ca 0x290c41343c78036 0x12e426780f70262) (w 0xd240fb43db970e 0x2df4097802d0582 0x62c0c4842b194e 0xf7439785031886)) (q (w 0x206400d83cb0bbe 0xb640e81bd103e 0x4c4621833914e1 0x3dc10184b70aa2) (w 0xf6c22d802d0ffa 0x2e2c3fd83c706ce 0x2ddc59886330102 0x4640de8173103a)))) (q (q (q (w 0x1fb4045808d1032 0x8c5c4881f010a 0x1c00f80210032 0x13c0b2401980ca) (w 0x29a200fc019055e 0x2e1c216855113c6 0x21ac39787411886 0x6c03285bd0bbe)) (q (w 0x148c40e803b0fda 0x116c23f800b14c6 0x12a40418019003e 0xfec621401f8af2) (w 0x267c35d83eb0e5a 0x1e7a010c1370e92 0x2cc409080238066 0x1a7439280210382))) (q (q (w 0x3a407780f50fa2 0x13a409b8a0b01c2 0x1e7a010c7e10fda 0x2cc40df802d930a) (w 0xe0c3fe80fb0382 0x116c5c580211016 0xec02985030a02 0x1fb42e180650012)) (q (w 0x7c2bc84a90106 0x2c23f81fc8043 0x12a400c80650042 0x6c0da40218af2) (w 0x4b2042c80b0103 0x2cc40df85610046 0x1940448085037a 0x30406287e10fda)))))) (q (q (q (q (q (w 0x84027800b02de 0x7e0418019003e 0xb2407b81f9105d 0x2b3431c87fd02d2) (w 0x15c4480800b08fe 0x6c254801f103e 0x7e04187ed0032 0x14cc3198523037d)) (q (w 0x13fc070805314f6 0x6c03289371226 0x206423c80830fda 0x16e40054021803e) (w 0x11e400c8021009e 0xc8a00cc01f1032 0x1d9c6298661095e 0x18b442f85830ade))) (q (q (w 0x178200fc5bd0dfa 0x27ca010c5d70dc6 0x283a011c7c1143a 0x220c212882107ba) (w 0x1a421e862d0e5a 0x2c6a041c7c10036 0x1cb403480cb1716 0x6c3e080830c5a)) (q (w 0x206c29580231046 0x20e0e08b770a46 0x672042c50b1171 0x2402e80dd0622) (w 0x208c61c89148113 0x2363b6860c8117 0x303c33384a5073d 0x3163a084b48183)))) (q (q (q (w 0x208a06ec3491979 0x46640e87c10a62 0x1312090c48d08d9 0x248c2b2416599be) (w 0x2cc40e081bd02df 0x6264c28a5c82e7 0x62e1ec823d0b81 0x312a0dac87f0bb1)) (q (w 0x92c43c886d18f6 0x31ec373856c83fb 0xab434b81ef0da6 0x92c61e81fd0556) (w 0x55c03d81ba83fb 0x2d1c25d8b3e855f 0xf3c46e8a3c8693 0xe7c56e89e1073e))) (q (q (w 0x16a44af89e51372 0x13040c18666878f 0x19aa0c1c4730c96 0x29f21e5c5b715fe) (w 0x2f2c4c743d98736 0xf7e073884e87b7 0x67e1768b03033d 0x12f2157c1db055d)) (q (w 0x63425e43eb936e 0x16245a543fb873e 0x162417543ff897a 0x31921ffc4bd07fe) (w 0x11342b2443183d2 0x2e427b44378ac2 0x177c3a781430e4e 0xea426784b6889b))))) (q (q (q (q (w 0x14141a68424892f 0xd3628184ff07ba 0xf743ac876909f5 0x4d40d7825f0d6a) (w 0xcfc191425f869a 0x12a621c8a6e869b 0x1d5a28dc4d71669 0x109a077c46501de)) (q (w 0x14ae3468439095e 0x2b1a253c74d094d 0x5240d945318e72 0x16ce09f87e08a8f) (w 0x16e60bf817d15d1 0x5de412847902ed 0x1ec232fc37b0f51 0x11cc1ed46878c7a))) (q (q (w 0x2e721edc55d1776 0x308c3cf46959452 0x2b8a35ac0cb0d57 0x15a455c46e38036) (w 0x1a414e81ec8e23 0x11662078458853b 0x1a16342837b1085 0x2c8c391c8bb1575)) (q (w 0x22a427689428e4f 0x13b631e82d30f52 0x108a3a6cb891049 0x12e4266855108ba) (w 0x1d0439783a91522 0x142445644238bbe 0x22445945df8a0e 0x142421685288113)))) (q (q (q (w 0x60e0c1839e8a13 0x21823abc06312b9 0xb440fe47698496 0x1bac3bf82d30596) (w 0x7f62de862d0ed2 0x1db629385251401 0x250a3d0cb431049 0x213e169899913fa)) (q (w 0x21b635d872d0ab5 0x7ec6148225052d 0x1aec45086b90dee 0x221e07387d090ff) (w 0x209231cc6391049 0x24441b048bd9826 0x159c310863891bb 0xb3c1b1462188b6))) (q (q (w 0x29dc412492386e6 0x151e03c8546925b 0x173235fc0690d7d 0x2a42127c24f07ce) (w 0x10f403545cd8036 0x1bee37d81ec80d7 0x208a4abcafb1049 0x323a4b0c8210d0e)) (q (w 0x6224bbc1890196 0x26160df81c1037a 0x1ed440d498b9662 0x262e00d87e11316) (w 0x267e2af842b1469 0x22ec3d181891035 0x2b8c2e887a70e0a 0x6fc0e081bd104a))))))) (q (q (q (q (q (q (w 0x262c00d87e11662 0x228c35b81f68ba3 0x3dc5e389908d6f 0x206c09c83830ffa) (w 0x1f842e881891016 0x6f459881c1037e 0x1fb44bb801b1032 0x2cc40df81c1037a)) (q (w 0x25de22985648e0b 0x202a4c5c01b1375 0x227440545d18ba2 0x23600d808c936f) (w 0xa06140827f1449 0x26ee2b881271369 0x27860a383e509ed 0x208a077c14301dd))) (q (q (w 0x285421249a7934e 0x27e603c855b13e7 0x193e529864f129d 0x20ba4a7c07d12dd) (w 0x6c4cc82d30522 0x20be45a88248523 0x209245ac57113ad 0x1874179447988f2)) (q (w 0xb7e16f882485e7 0x2092172c2e51049 0x18d4412464d8c9a 0x18de31b88248c6b) (w 0x194a2b8c5711049 0x21ec41246538c3a 0x15de30e857690f7 0xbc2315c62b1049)))) (q (q (q (w 0x187424342f18c3a 0x105e00d8416890f 0x196a259c01b0965 0x6c32e465b8036) (w 0x11ce23988248cbb 0x121223bc4771049 0x11fc41244858c3a 0x11f623e882488ff)) (q (w 0x181a305c01b0c15 0x6c33e46078036 0x182600d86088cfb 0x13d233cc01b0cf1) (w 0x6c29444f58036 0x19ee00d867a8a53 0x2092177c61d05dd 0xba4412464b8c96))) (q (q (w 0x183600d860c85d3 0x2092299c01b0a65 0x18742ba49139226 0x24d630e89348aeb) (w 0x209249ec93d1049 0x6c2ab496f9392 0x156600d85588aaf 0x209239bc01b0e6d)) (q (w 0x294c41245218a42 0x282e30e8a389393 0x20924f2c9e51049 0x21444124a159496) (w 0x168600d85a090a3 0x16f2514c01b1459 0x6c0a745bd8036 0x18b600d862c829f))))) (q (q (q (q (w 0x1b923c2c01b0f09 0x24ec41246e58036 0x265e4cb88249277 0x2aca3d1c01b0f45) (w 0x2b744124a2d8c3a 0x28e657e8824946b 0x28ea51eca551049 0x21144124a3b8c3a)) (q (w 0x290e30e8a7e908b 0x2b0a525caa11049 0x18745454a538c3a 0x1e6e3cd882494ab) (w 0x20923dbc01b0f6d 0x2af4412486590ca 0x29be5a2882494bb 0x1eca181c3031049))) (q (q (w 0x283c41247b38036 0xb8e1718824941f 0x2b22538c61d1561 0x6c3de4a778c3a) (w 0x26b64d688248f7b 0x2dc23dfc01b0f7d 0x2ebc4124a7d8036 0x1bc6378882494ff)) (q (w 0x209232ac6551049 0x302441249b5936a 0x1f0e00d87c29517 0x20aa548cb3d1049) (w 0x2cfc412482b8036 0x210e00d88429543 0x2092554cc211049 0x24dc4124ab19846)))) (q (q (q (w 0x2ace00d8b72926f 0x21722e2c01b0b89 0x26c4412485d8036 0x2af663388249363) (w 0x2092430c01b10c1 0x6c4314ac3963e 0x21c600d887090c7 0x152213bc01b04ed)) (q (w 0x6c44f45498036 0x229e00d88a6913f 0x2092502c01b1409 0x6c45442e785ce) (w 0x198600d86609153 0x2292563c01b1641 0x6c0a548a58c3a 0x86e10d88248297))) (q (q (w 0x19fa564cacd1049 0x18745ee467f8036 0x32e0658824959b 0x2092373c01b0dcd) (w 0x19dc412499b9336 0x280650088248cef 0x20920cac01b0329 0x6c3da499d933a)) (q (w 0x18bc41247b5904a 0x2a7e30e8a9e8c5f 0x2822351c01b0d45 0x18741964a098036) (w 0x2b7630e8c02865b 0x2b3a4ccc01b1331 0x2e344124acf8036 0xfa600d83e895c7)))))) (q (q (q (q (q (w 0x276a46ac01b11a9 0x6c47349db8036 0x2bbe00d8b5a91cf 0x251a4c8c01b1321) (w 0xd2c41249478036 0x21de43b88248697 0x1d4224ec61d0939 0x263441247518c3a)) (q (w 0x2bce00d8b32931b 0x264a4a1c01b1285 0x63441249938036 0x2bde57b8824831b) (w 0x19a57dc61d16c5 0x18743ef40678036 0x17c62f888248fbf 0x209257ecbcd1049))) (q (q (w 0x275c41246f98df2 0x271e00d89c693af 0x1f1a142c01b0509 0x6c5e147c78036) (w 0x2c0e00d8b7895ff 0x2092272c4e51049 0x25f441242eb85d6 0x2c7e5da882492fb)) (q (w 0x2302590c01b179d 0x2f9441248c18036 0x6600c88249667 0x20921fdc3fb1049) (w 0x31a441243498692 0x2cf65fc8824966b 0x8259fcbed1049 0xf1c41240218036)))) (q (q (q (w 0x33e0678824878f 0x2092041c0831049 0xffc41243d987b2 0x97e00d825e87ff) (w 0x7a226c01b0899 0x6c600401f8036 0xf6e1ed88249687 0x209234ac01b0d29)) (q (w 0x1ad441246ab8d56 0x116630e84588d6b 0x108a276c01b09d9 0x6c28444238036) (w 0x60e0c188248a13 0x7f230ec01b0ed1 0x1db441241fd8036 0x6e00d884e8ed3))) (q (q (w 0x209235bc6b71049 0x1c14412476d98ea 0x213e4dd88248e0b 0x2092327c64f1049) (w 0x211c0c04825916a 0xb60168c8e8303 0x2382423c5691625 0x144c39348b583e2)) (q (w 0xdec2e283648e4f 0x325a09fc13f0a26 0x15a462d45c580aa 0x1a2c3f048e18c5a) (w 0xc044a1468b9042 0x16f435382cf1902 0x2cbc0bc819c8603 0x1ff4169875082f3))))) (q (q (q (q (w 0x20845f787fc9377 0xb4c2ab4b13903e 0x2d2e16989c6968b 0x11825aac0750365) (w 0x223c3a7875b0d5a 0x2d6e2f1867888c3 0x290a5b0c5190cbd 0x19e25b1c39d07da)) (q (w 0xe9631e8ae9074a 0x2f9a242c0c30909 0xd9c5874b6b83ba 0x128e251812e96e3) (w 0x2dce13f83870701 0x28c0528bbf1875 0x2df613f838096f3 0xcc59480d9144d))) (q (q (w 0x2e3637585bc9713 0x2a4a5cec2c90c6d 0x148c0654a938a46 0x2ebe1c28a9a9747) (w 0x276a5dac50b0f85 0x1f0c4334bc38ada 0x16cc40d48678aae 0x17be2f7867c8b67)) (q (w 0xc7a5e3c43f0a51 0x2b2190c321189e 0x26425e5c2c100c2 0x25443c42918522) (w 0x2f3e4ae84bc979b 0x2f762b58c330c49 0x207a5f2c2010649 0x60458d857f0b22)))) (q (q (q (w 0x234375872f0b2a 0x180c61c85bd111e 0x15fe3e0843d0ff6 0x29bc3d080c7126d) (w 0x29be31d8b9c818f 0x2da2116c22d03ed 0x12543df4b698ace 0xe9c2c0449588be)) (q (w 0xafc4af43a78792 0x257e1d08b1a8793 0x53a177c30505dd 0xc3c0fb4b9d8f26) (w 0xaf415c8caf1372 0xaf623189428573 0x1382187c961104d 0x19cc4a144e1956a))) (q (q (w 0xb4c23188a91412 0x243656b890c92c3 0x157a5f6c5e511c1 0xa9c4384bf98856) (w 0x300e1b384b49803 0x13602680570331 0xc9a02bc8bf111d 0x2d0c413432783ca)) (q (w 0x245c40548bf903a 0x6f40268b30922f 0x303e27c8b909813 0x19aa609c4870195) (w 0x10ec2134c178b6e 0x255620789549833 0x217434783730e05 0x2d2c169813d0276)))))))) (q (q (q (q (q (q (q (w 0xd321b9c1fb0402 0x22d42df434d81d6 0x2f44f8846e8b7f 0xea42e680570916) (w 0x14cc4bd803f00ea 0x1a3e23c881888df 0x117420d80f9096d 0x153c219819509e6)) (q (w 0x153e447874f0e82 0x17c2381c9f3084d 0x299c545839f0942 0x31a45ac571142a) (w 0x2bda4f8c571070a 0x1bc410949f388ee 0x2e92109c1f505be 0x2a84184836b1656))) (q (q (w 0x2144118853f0c72 0x85c2b88007000a 0x49c43243098e9a 0xe6c4cb8a7f0c5e) (w 0x120a093c8510ae2 0x94184812714f2 0xc263a68217000e 0x2db41cf80cb1249)) (q (w 0x1d341c282a31522 0xc242b88b4710a2 0x2a8409384828c5f 0x2b0c5b683f70012) (w 0x2d1c3a683850546 0x49e31783090ae2 0x1d342b8832f0c71 0x15c419789968c5f)))) (q (q (q (w 0x120a378c1270e9a 0x1d3431786f117ae 0x2242317c009024e 0xcbc31c839f160e) (w 0x8c42b885af163e 0xcbc10986548463 0x1d342b88231066a 0x84e317812710a2)) (q (w 0x8c64cb82e90015 0x8c41098b2b1585 0x15c418481270c5e 0xca433589c8824f) (w 0x15c45b6839f14ea 0x2a8450189c88427 0x2455e84830426 0xe7c1e883b307ee))) (q (q (w 0x49c2b88b6d1586 0x192c4d686668427 0x17044da42318426 0xeea174c60103e2) (w 0x2b0c23983f7000a 0x84c1cd812716da 0x23140d843098ae2 0x3840de87ed17be)) (q (w 0x13042b083870aba 0x8341dd8aa10ff6 0x32dc4b889730b5a 0xf7441783a116f6) (w 0xe6c0938b6d1586 0x14fc10989971276 0x8c4184864f0ae2 0xccc5d78aa0841b))))) (q (q (q (q (w 0x7c426085ff0b82 0x20bc106860105d2 0x84c4cb839b16da 0xcac18482310ae2) (w 0x8362b88b6d1586 0x15c43a5892d0ab9 0x8c62b88a7e8427 0x8c4427836b1521)) (q (w 0xe6c1ce8997141e 0x83410985d30ae2 0x7cc16f8a9a8463 0x83c17643098ae2) (w 0x15c45718309174a 0x8c44d182128613 0x2af41c189868653 0x8ac14d8cb71536))) (q (q (w 0xecc5078b950f36 0x15c41cc8a7507a2 0x84c13e85d3024e 0x49e1948231041a) (w 0x8360378147035d 0x250c2ab863b1539 0x8ae17386388427 0x8c62e1878f13b5)) (q (w 0x1c8c3b1845b0455 0x13a43f6852f0292 0x92c11885c30ae6 0x185a115c38b07c6) (w 0xa6e548827d977e 0x2f64173c22711dd 0x208c14d88191052 0x15cc1ac890716ce)))) (q (q (q (w 0xf8c59082310b86 0x1bf437380771952 0x2aec3be85bd0d4e 0x9d42f1814f0ed6) (w 0x80c43182a711ce 0x207c11587fd0496 0x170c125868a8457 0x9d63ef88188463)) (q (w 0x2c744b285ab0b21 0xa6e01383b914f2 0xe7a194c5230abd 0x11d406a432b90ea) (w 0x14b424d84c081ab 0xcd62718944865f 0x1f443e081c50fd9 0xdae2b88654838b))) (q (q (w 0xe7a1e8c159127d 0x2cf44e4453f948e 0x17062b8800908fa 0x174e17689c30611) (w 0x174c32a81f319a1 0xe645b6840b04c2 0x15c455084730a7e 0x174e53c85c10016)) (q (w 0x174a29fcb3f0a7d 0x17cc005840b19b2 0x29e42e0853f0ae2 0x2dbc01088148817) (w 0x29c3e28c39110a 0xc24672823d05ee 0x49c32a81f70702 0x1fb43fd85711202)))))) (q (q (q (q (q (w 0xa64439883e8043 0xc5417b85c500f2 0x17fc31a81f91232 0x1fb401081f305be) (w 0x1fec2f9840b0716 0x28f4208804b15fa 0x164130825b04c6 0x29e42e0800b00aa)) (q (w 0x14fc5b68241073a 0x1be2010c1270ae2 0x15c429f83f113ae 0x7c44c440218042) (w 0x2b8c17282a30432 0xbac10d83ff0c72 0x29e4010800b08fa 0x24dc2b8853f16da))) (q (q (w 0x12e0ed8b108043 0x16742c083c30cb5 0xb2431d863480b3 0xfc3d688ec814f) (w 0x253455984f109ee 0x86623184d30996 0x10a427b84470e89 0x105a10dc94d09ce)) (q (w 0x31bc2ef423d89a2 0x25143528433041a 0x295a16fc88f0f66 0xee43a642e596be) (w 0x1982012ca79004a 0x47c2ad430995e2 0x2ef411c812e823f 0x1fea18ac0d303ce)))) (q (q (q (w 0x107c3d943b99316 0x3dc29943ff928e 0x105e5c688788817 0x1c0a214c0ff0981) (w 0x82223c88f0e5e 0x80c1a644e78216 0xdc1eb856489e3 0xee201bcbbd062a)) (q (w 0x11f406843158712 0x168453785568773 0x156e0d187dc8a7f 0xa022cecc131721) (w 0x68c041428183ea 0x1706039869c8107 0x20640580810fc1 0x8c0e045c58fda))) (q (q (w 0x22a43fe402396ee 0x11e427f45d39016 0x18be53584268bbf 0x2b9232ac8ff0375) (w 0x1eb4534468b82c2 0x1a0607884af0d02 0x155c447861f0189 0x31619f80eb050a)) (q (w 0x1822142c3ff0a65 0x1b8c43187870afa 0x18260f0843687ff 0x208c3f686bf0f81) (w 0x25e43fd461f903e 0xd8402283628d7f 0xadc06b87d48de3 0x153e2a780848df3))))) (q (q (q (q (w 0x4ca3a2c5711541 0x174005413386a6 0x2fec0de80a912a2 0x152c5bb8ba70fa6) (w 0x1d2e2a58b77177e 0x28223cdc0e10649 0x6a40d38b0f0a9a 0x38e071888e8fa7)) (q (w 0x42c45847dd8752 0x15f62be86248fbf 0x10b421283fd0f85 0x25fa40ac88f0e5e) (w 0x524405484f8586 0x142c34148659036 0xb7c26c88ac90e7 0x223c352820d18de))) (q (q (w 0x22460738548910b 0x22c6083802b0619 0xc923a5c2bf0e95 0x46e1698b5d0236) (w 0x244229bc63b0a6d 0xd8c44f82430492 0x158a1b1c5bd0d4e 0x72c3e445638196)) (q (w 0xb143f047c98fce 0x1f9e2b88a9a858b 0x23165948a551745 0xa4614887eb1321) (w 0x37e06f83450981 0xc8a3f5ca411821 0x31e431248e781c2 0x41c01748ed980e)))) (q (q (q (w 0x20d420b880e805f 0x1f046548c18882f 0x1cbc26283a1103a 0x203e1c687fb111e) (w 0x2a5c4844835821e 0x1d8a488c87514c2 0x103463f888f0e9e 0x5641cf8b790146)) (q (w 0x37c22d8345030e 0x1c51781df0262 0xac43a81bb026a 0x335c1c68911106a) (w 0x28a0c3c1bd021e 0x20820efc0ab0826 0xe2c3fe880b1696 0x1fec0dd8135070e))) (q (q (w 0x6f40878cd7071a 0x2fcc1da80b28827 0x43c0028159098a 0x1f040e587e08167) (w 0x70c3e880b3106b 0x104c56f81bb030e 0xe3454b8575000a 0x6f40878cd7070e)) (q (w 0x2fcc3ab83f68167 0x5bc0e68159098a 0xe1c2098adf0166 0x15d466b81bb071a) (w 0x61c0878005037a 0x13dc40d40b3952e 0x18c4ae84c708b6 0x141ee8bf307ee))))))) (q (q (q (q (q (q (w 0x564447874f026a 0x6ec0b78187039a 0x104e0de810f00fe 0x17741b888c11041) (w 0xa041638265144a 0xe74031841103be 0x7343fd81bd08aa 0x11cc01342819016)) (q (w 0x2945df82808eaf 0xed43ab839f00c6 0x32c2098a99003a 0x5bc09a81cd02b2) (w 0x1fc1c683870376 0x61c0878005037a 0x1ad42b0416f8166 0x6f40c381c30166))) (q (q (w 0x2cc2b1428182de 0xa040c3816f0386 0x43c0598937037a 0x5be06e81f68167) (w 0xe7c0fb83b511d1 0x26fa0c3c06300c2 0x15945bb4281837a 0xa0605981bd0502)) (q (w 0xa041dac5650c65 0xed2140c0b3037a 0xba1dac0b3037a 0xbe2af8b290322) (w 0x4c409680d9030d 0xbc5bb802b1162 0x6f414083b5020e 0x1594598402f8166)))) (q (q (q (w 0xbe05981bd005e 0x18cc0c3c4310389 0x2c140e04191837e 0xf5c05981bd16ee) (w 0x10c40df4281805e 0x2cc140802b0c66 0x61e0c381be8503 0x167425f43b58166)) (q (w 0x3642b085231652 0xed4083812d000e 0x41c06f8281037a 0xa0400381bd076a) (w 0x10ac3dc893081bf 0x33341538411081a 0x77c45881310466 0x208c66b8875073e))) (q (q (w 0x41c09680d9177e 0xbc59886330502 0x2cc06f81bd16ee 0x6741b88686805f) (w 0x17453181611042 0x2ce5bb8b31037a 0x37e598802f1129 0x21c440f85ab14ad)) (q (w 0x1fec03282a70542 0x2efc3a580a5015a 0xbc005805d037a 0x2ddc31980331662) (w 0xe844824107862e 0x19415384270c1a 0x207a0efc0a5015a 0x1bac438829713ea))))) (q (q (q (q (w 0xa3c3cd42818b7a 0xa3e3f68861098a 0x1bf41478b170501 0xdc437c42818b7a) (w 0x253c12088db06c2 0xf541e782810ff6 0x41c411843903be 0x16f43c3872f0d4e)) (q (w 0xb4c40e86e3111e 0x2c02e880b037a 0x18cc0198b31005e 0x105c3fd410796ee) (w 0x1f415385dd0296 0x9e41418bcb00ca 0xecc1a780a5015a 0x1314098888103ee))) (q (q (w 0x1ff408480dd1596 0x17429281bd020e 0x2ddc3198a950066 0x2c0b080df15fa) (w 0x2a52083cb31005e 0x41c07f80d315a2 0x2ddc598863301be 0x67406b8b7c81bf)) (q (w 0x12f2083c05d064e 0x28c1e7810709f2 0x32ec1cf8033014a 0x6f402e805307de) (w 0x52e5bb8b310c66 0x77e54a80331779 0x77c0cd830502e9 0x2c069847b01a2)))) (q (q (q (w 0x18cc01781bd0296 0x37c44b8b771662 0x158206fc02f1662 0x37c0a5c523037a) (w 0x1f2206fc0df130a 0x1aac5d484590f52 0x1594282851f086e 0x24fc3e881bd0ac2)) (q (w 0x24fc48b84c10206 0x59a0efc02f02ce 0xf3c56a4281805e 0x6ec02984c50aca) (w 0x31b43e0428f8206 0x2c14787d10396 0x6f43ef802f0fc2 0x77c238828117ce))) (q (q (w 0xbc00541cb837a 0xa0606f87df03bf 0x24041ab88e30b7d 0x109c2ba81310f8a) (w 0x1cbc1d083b307a6 0x2d7c4478a4f126a 0x194029847115ca 0x24dc0dd84c1055e)) (q (w 0x6f41c681030716 0xce4510890e851f 0xc161698b451286 0x16bc49084550149) (w 0x19ac657845b17fe 0x2d144878339060a 0x1bf408d8203103e 0x38402e807b0b7a)))))) (q (q (q (q (q (w 0x1fec3e881c3055e 0x15ca182c1bd071a 0x139429285271402 0x1ff418285df018e) (w 0xa04147880b0716 0xa0606f81cb005e 0x43408187830375 0x1f7c0178281039a)) (q (w 0x59c06f81cb037a 0x100a06fc02f01be 0x223c3a787e1143e 0x202c06f881d1036) (w 0x17a086c1cd0206 0x40c02d826704f2 0x55c157807b00ba 0x72e164885c82cf))) (q (q (w 0xbc47588cf0015 0x12f43d5895c839b 0xce440f8caf093a 0xb4c608820312a6) (w 0x99e3fe81bd0236 0x22cc0cf84a50c6d 0x1bf413380cb08e6 0x40c3e8880b0b7a)) (q (w 0x1ec02e87fb01c2 0x241c68157055e 0x4341c580df039a 0x2a411a8038833f) (w 0x55c0444039814a 0xcc420780388113 0x1ec02e80890a5a 0xbc0de810311d6)))) (q (q (q (w 0x18a43868820839b 0x1e4c260845b0f0a 0x32c20a82d3029e 0x8d640d850519e2) (w 0x38e03283dd01c5 0x38c20c82870701 0xc4406184c70742 0x6e411a819d0332)) (q (w 0x6f440580390016 0xabc1c587fd005e 0xe6406f819f039a 0x268201cc10d00c6) (w 0xbc0de800b02aa 0x2082071c063055e 0x204a0dcc2d310ba 0xd0c0dc880d0f0a))) (q (q (w 0xdc417780d108b6 0x2c0aa80d30faa 0x141467880cb082a 0xe41c687fb01c6) (w 0xabc1c587fd005e 0x18c06f819f039a 0x6e43fd4039821a 0x2cbc1c683710686)) (q (w 0x1ff4017800b037a 0x77a068c2af0716 0x202c068899d055e 0xe420784070822) (w 0x37c0cf81cd00c6 0x159c5dc4039821a 0xdc40dc8adf029e 0x11f406182d30336))))) (q (q (q (q (w 0xe3426087fb08b6 0xe2c3fe81bd02aa 0x2c15780df07ee 0x73440582af005e) (w 0xe408680df033e 0x67c06f80390a5a 0x70c081880e8073 0x6f449740398072)) (q (w 0x23142b040d18072 0x28bc440893281c7 0x20d43e8410d8206 0x6f42b080e3021a) (w 0x37c0de80d10aca 0x197c41340d18072 0x263a086c80b0fc2 0x16cc2e98473024e))) (q (q (w 0x114c06f89b71016 0x319448b8ba9089e 0xe406881bd0716 0x22a201cc03911f6) (w 0xe42e840d1937a 0x67e0de8c648337 0x6f4071419b8336 0xe40cd81c101be)) (q (w 0x6e634a88208337 0x2faa0e1c4730979 0x28615b80a1186a 0xf8c10e882f1041) (w 0x4d402a84f7054a 0x48c22a81990822 0x28405180310066 0x17431981bd00fa)))) (q (q (q (w 0x66203ecb771662 0x27c1cf840f15f2 0x3fc0de8bbd15a2 0x2ddc598863301a6) (w 0x6e204fc0390336 0x88419240a1947a 0x1a5417e86fd0dbe 0x26645a2826f0b7a)) (q (w 0x1ff42e982d30522 0x121c26080e10212 0xe43f680df10ca 0x101c20880a10373) (w 0xe841e783bd073e 0x206c40586330856 0x27c005803b01be 0x28601780390336))) (q (q (w 0x1fec2b882611351 0x1d3c58b876309ee 0x219440d888f1322 0x27c00587ed01be) (w 0x13140708039005e 0x73605084bd08b6 0x17844138567134d 0x9841ee842100fa)) (q (w 0x2c5c3b184f70ff6 0x53c4c8874f0ed6 0x38422d81cd111e 0x206c06584c5097a) (w 0x2efc3f680df10ca 0xbc04f800b16ee 0x66c31980a1148a 0x37c0508a0b0072))))))))) (q (q (q (q (q (q (q (q (w 0x24134804880fb 0xe406f8b31037a 0x2c23a8902813f 0x29142e98371013e) (w 0x37c432802f077a 0x18cc06c839b0fda 0x253204fc0391662 0x38423484df16aa)) (q (w 0x339c2798529104e 0x206c2828a2d065e 0x174a050c75b0d4a 0x339c22d84c10212) (w 0x7363f6880b0c66 0x6f402483710a16 0x37c432881d1036 0x77e01c8b310fda))) (q (q (w 0x202c0ef80a1111d 0x1fb406f8865103a 0x27c4ef87230072 0x18cc06c8489073a) (w 0x14da04fc0391662 0x277c02489d106e2 0x115404f80cb08e6 0x1f41cd839d01b2)) (q (w 0x18cc598881b103a 0xe406f81bd0336 0xe40c8407d8856 0x28603e88fa813f) (w 0x2d220c8c8731039 0x274c1f8800b14f6 0xce40c885e30bae 0x27c01781bd0e16)))) (q (q (q (w 0x1e7440d8b310aea 0x18f440f80df0dc6 0x66e01c80a1104e 0x66c4118a491251) (w 0x6442f1857500fa 0x28406f881b104e 0x92c16981b68323 0x20842b488470c4a)) (q (w 0x18f455d87910efa 0x206c40f8191104e 0x255a0c8c80b01be 0x2d04083419b81fe) (w 0xf4c083c0ad014a 0x6f40dbc4c5077a 0x17406f80cb00fa 0xbc04f819b0016))) (q (q (w 0xe45bb81910e0a 0x19443887fa83bf 0x2b405282a7056e 0x87602e80d70246) (w 0x20dc426841d0c0d 0x142c4c885e30be6 0x20841cf8b150832 0x11cc27b819507c6)) (q (w 0x223c3a7881b08b6 0xcc4c786e30f0e 0x13409a8b41014a 0x4243fe821d0332) (w 0x2c02e81df01c2 0xbc0de8b77103e 0x32c01c870500fa 0x27c0c8819b01be))))) (q (q (q (q (w 0x6f40c880cb0abe 0x1ff2026c07d01be 0x3840848339168a 0x2ef429a8acd0cd6) (w 0x9a41fc80331416 0x2ddc598802f0196 0x27e0de85650c66 0xce424e888d0cd5)) (q (w 0x38408487fd168a 0xcb20c8c02f159a 0x34c4ef84c115a2 0x2ddc598819101fe) (w 0x33465c41918c66 0x34c4ef84c1073e 0x64440541df81fe 0x1f402681bd0aca))) (q (q (w 0x2a20c8c0df0072 0x1241938b7d1682 0x8743fe423580ba 0x8d40db81bd0212) (w 0x1db40cd800b00ba 0x37c017809f0322 0x207c4058b771662 0x6f403e85650c66)) (q (w 0x41a026c04d0072 0x1e14498409f80ba 0x65c18581f704f6 0x4bc018845b019a) (w 0x3fc0de8bbd0982 0x102406f881b01a6 0x277c1cf8063082a 0x18f432d40cd8a0a)))) (q (q (q (w 0x2b4406681de820f 0x33606980ff037a 0x6f4066803716ed 0x5cc07f8039005e) (w 0x209a01bc03901fe 0x29040d940cd8f52 0x65403a86a508b6 0x1fb44138461111e)) (q (w 0x16242ed4191903a 0x181c25e83dd0bc6 0x1e1c22d882109e6 0x6544e282410e9e) (w 0x1ff44cc888f0dc6 0x329c53885950b16 0x21940c88a2d1046 0x141406587ed103a))) (q (q (w 0x28406f881b1016 0x6e20c8c039009a 0xdc41d081a101b2 0x1d3c22d81cd097a) (w 0x202c0de888f032a 0x2c02e803b1036 0x2ddc598802f006e 0x1fb406f88650322)) (q (w 0x28440e8ca70072 0x37c40d881d0a16 0xc2c11a403b8142 0x121c06c812f0092) (w 0x37c0de81090982 0x2c5bb8b3100fa 0xbc01c80370142 0x2d04444419b8322)))))) (q (q (q (q (q (w 0x6861608c850c2e 0x12409a83711151 0x213c0fb41b78332 0xec0d081b701ae) (w 0x174405807d037a 0x2cc401780370016 0x64401c80a116ee 0x66c3fe804d01be)) (q (w 0x66e4ac81c28077 0x1c240d0c2bf0ff5 0xe7c20c85e30512 0xc4c185812f0336) (w 0x9fc41081f707c6 0x2a456180310066 0x2d0402a8371014a 0x6646048049026a))) (q (q (w 0x206c405807d037a 0x2c02e804d01be 0x2ddc598802f006e 0xec0c880390142) (w 0x6f4091809e8077 0xdc00580df00fa 0xec0c88b77005e 0x15601c80a11662)) (q (w 0xc405682330261 0xa1c46380a8813f 0xe7c04f81f716fa 0x6f402a84c50766) (w 0x2c02e804d00fa 0x6445bb802f006e 0x2cc401d80d901ae 0x2f52026c0390142)))) (q (q (q (w 0xcc0fb839f0506 0x2d0405280a90062 0x35c06c804d05ee 0x2c02e81910076) (w 0x6f40508b3116ee 0x1f401c80df005e 0x2843194037806e 0x330201bc039006e)) (q (w 0x2c0198ab100a6 0x177c4898429152a 0xbc0de816308f2 0xdc5bb8b310c66) (w 0xee065819c8073 0xdc0de815f00ba 0x56c06983b8809b 0xdc017800b10f6))) (q (q (w 0x207a02acb310c66 0x209c1b588230d12 0x10ac0608bbf054e 0x6f40528b790146) (w 0x87404f407d96ee 0x2b0c300881f177e 0x6f403e80530bba 0x2c641c187fd00ba)) (q (w 0xdf40fb80310196 0x18cc01c804d06fe 0x98c598838516ee 0x2b203ec03700aa) (w 0x1044032881f1802 0xfc42ee805b1586 0x6f41c287fb00fa 0xe0c3fe826300ba))))) (q (q (q (q (w 0xdf40fb803102be 0xe402a804d06fe 0x2ddc31980371662 0x2ddc01c804d06d2) (w 0x13601b8b3100aa 0x13406c80cb1631 0x15401b80390c66 0xecc40f404d9662)) (q (w 0x8dc1cf887110d2 0x6f40568419054e 0x253c3fd83830ffa 0xc458c80d900ca) (w 0xbdc1bf837d03ee 0x57c01c805b0196 0xdc598805500ba 0x207203ecb770c66))) (q (q (w 0x220c39488ab0bf6 0x208c2fe807d0856 0x19402688211036 0x32c17b837f06e2) (w 0x1740af803900b6 0x2cc401b8b7700aa 0x2efc16180ac80b7 0x3640fb803100b6)) (q (w 0xbdc58c837f06fa 0xe431981bd0196 0x15402e803702be 0x65a02dcb771662) (w 0x1a4203ec0d706fa 0xbdc03c8371162a 0x208c06583e30dd2 0x29415382c30856)))) (q (q (q (w 0x1fec0fb803111b6 0x90412b825d00a2 0x13441080391036 0x57c5bb805d00fa) (w 0xdc3198b3100aa 0xfd405240a1837a 0xdfc01d40ad8062 0x16c02980ad03ee)) (q (w 0x174026807d0142 0x6f401c805502be 0x2ddc5988633006e 0xe0c178836e8073) (w 0x2c0af82570077 0x7d4030837f0ea6 0x18cc01b802f037a 0x13601c8b771662))) (q (q (w 0x6f401b807d0075 0x14e16189828077 0x2c242f18ad70cf1 0x15631e86871042) (w 0xe402a823b104d 0x18cc01880531046 0x2cc45bb804d03ee 0x4245654053837a)) (q (w 0xe74329805280ab 0x36458c40538072 0x2cc43198a770ca6 0x4cc28280cc80b7) (w 0x18cc01881bd1632 0x87440f406196ee 0x1ff41e783b3013e 0x15403080d9073e))))))) (q (q (q (q (q (q (w 0x7dc01d837100a6 0x2ddc01c8009009a 0x18cc598815f00fa 0x207202ac1bd006e) (w 0x2cc3d4881b0a16 0x16ea04fc8230072 0xd404f882706a6 0x3640c9839f00aa)) (q (w 0xdc4029805b00c2 0x2401c8b770076 0x2cc40af807d03ee 0x1340de80370c66) (w 0x208c21587b8806b 0x208405282a70586 0xd4131805111b6 0x57c03e81f70062))) (q (q (w 0x2cc43198037037a 0x4b201ac04d16ee 0x34c03e81f70062 0xd4005815b01fe) (w 0x18cc01b802f037a 0xd60268b771662 0xe7c0fb82e101a9 0x3fc0698ad10062)) (q (w 0x18c0058bbd02b6 0x2ddc026803500ba 0xbc0de86331662 0x128c5d4402f806e) (w 0xbc08b81868063 0xe60cf802e806b 0x1afa01dc8fb005d 0x1a940b980e1070a)))) (q (q (q (w 0x1e7c40d888f0272 0x1f8401b803b089e 0x323c01780390fda 0xd601780350fa2) (w 0x7042b28be701c5 0xbe0de802f006a 0xba01ac0e30ac9 0x442017c037070e)) (q (w 0xe8427b858707ba 0x43c01384c508b6 0x53c3b5888f0e9e 0x206c101822b1042) (w 0xe1c1c585790ffa 0x56409a838d0ff6 0x1fc0ed810f0376 0x29e440f40378016))) (q (q (w 0x202c0058037021e 0x33c465c4037870e 0x10540cc403987ee 0x18645af839f00c6) (w 0x208201dcbbf04fa 0xe456f881b0456 0x13042ba80c31016 0x76c3ef87fb12ae)) (q (w 0x18ba026c10b02aa 0x223c397881d194e 0x42c025806500a3 0x209c19a87d080a7) (w 0x28b431385dd082e 0xe7c282830b082a 0x6640cb826503ee 0x26416182c105ca))))) (q (q (q (q (w 0xec153809b0542 0x11d4061803900a6 0x1fec1c5802f08fa 0x1940aa81db0fbe) (w 0xdc026810b0096 0x130201cc387071a 0xde01b80390216 0x2ffc335823906a9)) (q (w 0xb0c30883548073 0xe601c80a3014a 0xbc2828b45102d 0xe2c0818c3701c2) (w 0xe1c49c8037055e 0x22cc24f80888077 0x11e42ce404b83b6 0x24025849b0076))) (q (q (w 0xee01b82af0206 0x59c1fa8a950bbd 0x55c004838b0e8a 0x1741578103179e) (w 0x1ff2025c1db00f6 0x384017850510ce 0xdc1578103186e 0xe02026c3870716)) (q (w 0x76c5b9805380be 0x22cc0ce80db00f6 0x2efc4c7804b009a 0xec5e7842b08a2) (w 0x1ec1c6838703b6 0xabc081805d02ae 0xe2c0ed8039006e 0x40c02e807b000a)))) (q (q (q (w 0x335201cc037055e 0x40c004815716fa 0x14c02e81db055e 0x1ec0ab805d19aa) (w 0xabc08181db0012 0x7cc163891a8077 0x17408180390076 0xdc002807b055e)) (q (w 0x160ed8387071a 0x7e00f86a1029d 0xde4bd8a8f0329 0x1a5c3708c0704a5) (w 0x1041bb8c6f0d36 0x3b44cc88a91246 0x14f43a4813701e6 0x116c4a1403985a6))) (q (q (w 0x19fc35188848077 0xe5a020c6e30eb2 0x1af438083790bde 0xbfc33d404b868e) (w 0x1e52025c04b05fa 0x13622f86410992 0x2c92029c2c90649 0xe6c500405580ea)) (q (w 0x25ea02fc3fb00b7 0x4c3de40618286 0x11c4ed40138022 0x894419407b808a) (w 0x1fe2b389cc80fb 0x2194044ca091035 0xc9416486208133 0x1fb204dc2031932)))))) (q (q (q (q (q (w 0xe9a036c81d00da 0x27e22e869d17e2 0x1454219890b0dfd 0x1ecc39e872d0f5a) (w 0x2860a7862d128a 0x822051c9e50bf1 0x5144c840a58db6 0x82436c869300de)) (q (w 0xb4c6088325067a 0x27ba056c5bd0dfa 0x3dc13840b38e7a 0x1f044af857e8183) (w 0x7e4447872f1046 0x1bac3fd8c39052e 0xfa441040c38b7a 0xe641dd40cd9036))) (q (q (w 0x36607b87fc81ab 0x15ba06dc9e915d9 0x3dc2a440df93d6 0x3fe0a3894081c7) (w 0x4263e1841d09e5 0x422085c9751109 0x223c35281af0a16 0x2aec45d8865103a)) (q (w 0x212088c81b021f 0x264440e8967083a 0x22ec0a487fd01ee 0xbc40c88271576) (w 0x4b6120889e8247 0x1172091c3890245 0x142c4b381950d5a 0x223c3ad8abb1176)))) (q (q (q (w 0x3d440e802f1032 0x1a9409187fb0a8e 0x202c4138149111e 0x206c087802f1032) (w 0x245c4458564821f 0x15042e9888708a6 0x262c3fd83890ffa 0x68c40581490cfe)) (q (w 0x8a091c10f0a96 0x48c099c1bd12ee 0x11b2091c10f0346 0x1234001873501b2) (w 0xf8c57a8b23089a 0x1d43fd83891042 0x52433f87c7191a 0x22ec352820d1016))) (q (q (w 0x48c0938abb111e 0x43c0d18133021e 0x9ec0bc410f9036 0x1f4450e87e08247) (w 0x3dc010881882ab 0x137c16f415781c2 0x127c02440418082 0x130451d81df090e)) (q (w 0x21ac4bc404983ca 0x2ca4024415b8b7a 0x206440e8a3b122e 0x3dc02083710fa2) (w 0x3843fe85d307be 0x19fc18a854110d6 0x219440d81a30b7a 0x141c38140419016))))) (q (q (q (q (w 0xbc40c84390fa6 0x10f424a87028093 0x1b1c3b281d70ad6 0x151c07a80030d36) (w 0x12423189e100f2 0x1d3c2de886b01de 0x1cbc3a0802f1032 0x2d540564049911e)) (q (w 0x12467987fd01ee 0x1d043a780ef0ede 0x16f4447809910d6 0x21942bc82750b86) (w 0xbc40c84631016 0x1042e8817b1036 0x43c41388230346 0x12634f8a688083))) (q (q (w 0x4820afc8650629 0x1a743b18b230e72 0x55c07680f71042 0x19fc3a7807500de) (w 0x57c3fe888f0f8e 0x202c432881b0082 0x35e06b83268243 0x6a403789e7096d)) (q (w 0x14242948507088e 0x1b8c3ac8439099e 0x223c3a0874f01de 0xbc40c85bd10d6) (w 0x1d9c2b68ab882bf 0x1f8c03a806f0d3a 0x49c410876307c6 0x1df4077815f103a)))) (q (q (q (w 0x2aec43587410e9e 0x1042bc85bd111e 0x43c41188651036 0x4840178819104e) (w 0x10b428b84f48083 0x21ac397829c821f 0x29a2090c5bd111e 0x1d43ac8b25021e)) (q (w 0x14cc14286e312f6 0x2b8c47f8aa882bf 0x943d083331676 0x9da0b3c5710042) (w 0x251442984d90c7a 0x1e9c28089750a0a 0x262c37181350eb2 0x12f20b9c8270b86))) (q (q (w 0x1f8454a83b30076 0x1ff4169863d007a 0xcac005403b9016 0x1f841208a6318c6) (w 0x11c431e803d0e0e 0x10401d8b0d09f6 0x202c3fe82d3104e 0x133c07b82848077)) (q (w 0x1b401d803d9032 0x68c0b98cf30ffa 0x180c40e88270082 0x18fc22f87be8077) (w 0x1c7c38e856b0762 0x2b6400b8b250ece 0x223c3ac872f12ea 0x262c2a488150dc6)))))))) (q (q (q (q (q (q (w 0x247a0b9c1a3162e 0x1b401e8a7b0536 0xfcc0b98cf30ffa 0x68c01d83dd07da) (w 0x202c2e180410af2 0x279a01dc81d104e 0x2840a281410a2a 0x2c5c4c58815128a)) (q (w 0x364142406d8346 0x2064267806d19e6 0x104274803b116a 0xee40e88271016) (w 0x33cc52283a1023d 0x130453c89fe82e7 0xe43f08a6314f6 0x1a9c3e881730ffa))) (q (q (w 0x141435286f71032 0x53c45f85bd09c6 0x1043468853111e 0x329c413880b0b86) (w 0xe601d8823103a 0x20620b9c1f91905 0x1040b38179917e 0xe401d881d194e)) (q (w 0x61c0638178830f 0xec65380390ae2 0x272201cc81d0082 0x15c428f8a0d181e) (w 0xba40f88bf68077 0xfb410b8a750bfe 0x2b240b38adf0016 0x29cc0bcc3890ae2)))) (q (q (q (w 0xa7c5ca41878076 0x1e7c28f85ab14ea 0x11dc59987448323 0xe3a0c9c571127a) (w 0x64c2b88bbb0322 0x15ac31e87be8323 0x2b6400b8b250ece 0x13fc280845b07ba)) (q (w 0x223c09a85230e5e 0x2c5c2a4898b0102 0x1042e185790346 0x206413880b0072) (w 0x1414291891715d1 0x574437800a832f 0x159c4e084ff0af6 0x2524312845b0fc2))) (q (q (w 0x1a9c0cb863d0f12 0x53c2de87a70f26 0x209c02080390dc6 0x57640587fd05a6) (w 0x14cc0a080750159 0x57440c80f712f6 0x2043fd8cf30ffa 0x206413880b0af2)) (q (w 0xc54074813702a9 0x2064679880b0a92 0x59c564818702ce 0x2042b880410072) (w 0x1f3c5ac800a82ab 0x11fc02b87db12fa 0x55c40c89c908b6 0x1ff406381930322))))) (q (q (q (q (w 0xe4040857102aa 0x279a01cc1a30082 0x116c02b84b50996 0x4d40a2814109fe) (w 0x223c3a086a512f2 0x4d421788d08103 0x1cbc35289790102 0xac1a24155911e)) (q (w 0x68c63e802282bb 0x117c25a4167837a 0x1e9c3a0827701c2 0x1b8c44788b901ba) (w 0x133c4d9823f03ee 0x1e9c13b41878c7a 0x64631e86e31172 0x1ff407b82d3009a))) (q (q (w 0x208c2288bcb030e 0x2a544d983bf0066 0x2ddc31981bd0a0a 0x206440e84cf0346) (w 0x145c0c84187805e 0xe7a0c8c391072a 0x11445e54199998a 0x66401980dd03ee)) (q (w 0xce40c8808101c2 0x6f4679823f0aaa 0x20742678b770c66 0x17440c38b631032) (w 0x170c40588270346 0x180c01c802f0082 0x119c04080ac8333 0x1cdc4a181910756)))) (q (q (q (w 0x18f416980f7099e 0x15e430181990ffa 0x61c40e802f1032 0x202c41381a30ba2) (w 0x20602085c30072 0x2c3427d815d0015 0x109407083dd1486 0x18cc0de8b1702aa)) (q (w 0x223c39781a316ee 0x2b20aac02f1032 0x1cdc5ba83ab08ce 0x55467987fd01ee) (w 0x208c653888f0e82 0x15e40c38a630102 0x174440580410b86 0xbc40c881d099e))) (q (q (w 0x20601c81a3104e 0x2f443a082bb10a1 0x13e451e8a0f111e 0x149429389c908b6) (w 0x209c0178819099e 0x28cc56d81f682ab 0x1d120aec23f1922 0x1d040ae87fd0dea)) (q (w 0x206426781bd111e 0xac00c8827005e 0x55452e8a630016 0x10404085d1103a) (w 0x68c01c863316ee 0x116c1b38b7482bb 0x5740bc87fd0e8a 0x1040aa8a6314ba)))))) (q (q (q (q (q (w 0x207426781a30ba2 0x209c01c802f1032 0x52c2e840818102 0x20402080390346) (w 0x20607b815e8073 0x540a5c6db0415 0x29a457f4015843e 0x48621d812082ab)) (q (w 0x50443c801511ed 0xc5458b8549028a 0x15e40d1831719e6 0x2bfa00ac5bd0dd6) (w 0x43c4ba871d09b2 0x2d74111832082bb 0x57436e8c530cba 0xb4c31e89930c3a))) (q (q (w 0x202c2bc80150ffa 0x1d6440e8821104e 0x1bdc37187a70f3a 0x5ba0bcc039029e) (w 0x3164082801d15b6 0xa9c0fc859302d2 0x25cc58b887911ee 0x2084405857719e6)) (q (w 0x2b200ec5bd0dd6 0x1cdc23383ab0c3a 0x1d0416980f716ea 0x2b60178819111e) (w 0x73c10583010931 0xf841f383a30756 0x23dc08f82ad0556 0x208c6538879155e)))) (q (q (q (w 0x1ff4679801d162e 0x2cc45bb84cf015a 0x6f401788190c66 0x16f439786eb02f2) (w 0x209c410881d111e 0xe42bc81a31016 0x2974183800a803b 0x2b623c81130ed2)) (q (w 0x18d2089c0f30361 0x17a431d85c90ace 0x1f820b7c2471326 0x7405689171136) (w 0x2084405824b0082 0x33cc0d18b170072 0x2064267806c815b 0x7402084e9015a))) (q (q (w 0x33cc40e88271016 0x2b6347825e80db 0x5140a083ab0295 0x20a5c979096e) (w 0x23044e3827305f2 0xa6410f814b034a 0x1a943a086eb052a 0x2064267888f0b7a)) (q (w 0x68c58b806d005e 0x2074413801d0af2 0x202c679824b062e 0x25ea000c0391042) (w 0x1a7202ac53300aa 0x1b602a80f301da 0x31c2b3824f02ba 0x1df43fe88211016))))) (q (q (w 0xf437187591576 0xd7c192403d8ffa 0x159c3f189db03f2 0x25bc20d841f0b22) (w 0x2a5429285290b56 0x1bdc37187590a0a 0x2dd422d80f7029e 0x1cdc1d0888f0e82)) (w 0x297 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,9150625515231646244895),(1,220453289410566),(2,1008924524702572689),(9,517972787932028935),(10,8523219979613453418527),(12,129207314276466),(13,66499000275189672045895722),(14,9150625515231645687839),(15,2454453844411180794473893188698150),(16,1058472920454709362),(17,1085454381278830623),(18,1058472920454586482),(19,14430126215),(22,123709756219537),(23,1761313),(24,557139818541522605079736270993),(26,1013429777355505821),(27,7932514332890752081946),(28,1117021915707818015),(29,41210936229538910693161489344259833970),(30,4746626121213463647685383102398495),(32,1117019715812147231),(36,29319735037954830299922472),(37,7707612782805456480798398090641432),(38,4243188033951512281110),(40,1080987070300864526),(41,1396214294466838550),(42,1842004685335289878),(43,47834259308566),(44,113652235457531251960594505),(45,8523382168583398826098),(47,75264155653179249926963314),(48,409845160357314579),(51,481938492549750801),(53,4169428079252425007121),(54,15089702394911145582602),(61,58830448975883),(62,1360118426701742121),(63,1612416774937829446),(64,3579060195906518515743),(65,995374690136760351),(66,544988887333396560),(67,14905446625006609326090),(68,981847946860093466),(69,13577884581332817412143),(70,62129386946608),(71,13577312604388663763017),(76,8043618148896148742175),(77,886458763679773548573985464342),(78,1035928528602734689),(79,3991988576910657747944928656694332966159073286),(80,34457964932739581946150944),(81,9187564043222757023858),(82,30829305680793252013359110),(83,124252666609715),(86,542252195171911281187515260942),(88,29319808793396580555415574),(89,15533140412437671641110),(93,1121530463204581529),(96,93695994163116321102151711),(97,131953073455118),(98,4464630028179209642009),(99,8338914727845095194738),(100,8634067138824306352275),(101,121510666362994),(102,1053962167290355743),(103,9187577551273732784242),(104,65892287042749350055206967),(106,117661503119494),(107,66497598507309101627875467),(108,100061396852759),(109,26296202859673312393682958),(110,55315034689386229911437448),(111,4206335084793312657414),(113,391843407305375775),(119,104584702257691367991140371),(125,26297162157928485549760526),(127,225331384349017657608155389958),(131,1693419988063158360),(132,104575662479396918909943823),(133,7139707791294703826635941063417879),(134,1116994972639191132),(135,193520556679200),(136,1008926175780929567),(137,10551785325735635435527),(140,12987588814957059964960),(141,93695994037013331371630617),(143,43985163116575),(144,968327248346341393),(145,36558191909944769534374045653771845770),(146,1035930179346415677),(147,1058472921126355058),(148,11585609222867453886511),(149,8080597252170094690443),(150,94012271190042),(153,1085491215857885215),(159,114860719424477891580616733),(165,185597648346177942100482615973369260165057595727863839),(166,1824007880823758854),(167,420),(169,27202970889757340920266758),(170,15054128484547981574176),(171,8671010108833265868823),(173,25840603840534),(174,1837662170134618144),(175,3579060195904975003670),(178,8486470643495065673878),(179,1085491220018634783),(180,1040455773099180166),(182,100065759387671),(183,114861309107802550328320045),(184,1302574),(185,1360178907290394666),(186,66497783078335928956305556),(187,777500097263769103972054827067),(192,11142617126028152455182),(193,9187446934790850691186),(194,123709018071185),(196,1013430323420274833),(197,136355549880457),(198,9187518997333362139250),(199,118211594149912),(201,71032915284526946693070962),(202,50583642456090),(203,114856254893638867550675059),(208,132503030603822),(214,1288047087694594070),(215,1288047087694594062),(216,1288047087694561294),(217,1288046537603203086),(218,1080993118353334442),(223,86871888822305),(224,86871888756769),(226,86871620321313),(227,123155503128607),(229,806203161198420015),(232,9187564045424129581225),(246,1288047087694561297),(247,222104838832168),(254,4169446078257771700255),(265,9186996507748172447766),(268,57495885442121480643095490468843241478),(269,31608697295080418924138855075098418329493780447238),(277,1035886744274690095),(278,101716906573991),(280,702620371849273391),(286,12986944724889504055321),(287,8892371075658583056529),(295,1630361895557357579),(296,102262299353139),(303,66196436693305051794628622),(325,8892389092256384262289),(334,100955858443749600448995345),(346,4132304886632550826000),(348,1121528813869998255),(350,522480784801194034),(354,5755929149780317921335),(364,17531416866987303042629638),(365,18943669410329915171187442776304508942),(366,34456525938062699905761286),(369,1121520564580032626),(371,31736221446968253834412038),(373,1017931725836279922),(377,837768498751094899),(381,123709823377565),(385,9187577556224219463794),(388,8523287566047618203704),(390,815239503753166984),(391,1117024664687632444),(394,100607461679130),(404,1013430326641557661),(416,4464512927989814886425),(420,38386042735230309766337391595998986354),(421,9187564043223428407410),(422,11437526309087280939033),(426,1121523862779265176),(427,136351858475181),(433,18136064257743956060880902),(437,9150643533478043730034),(441,34760565182894980355907613),(466,7707615265637301317279372867502108),(483,9187564043225575850098),(484,9187564043224904753297),(485,136905372598441),(488,1013430326775767197),(492,126458267345010),(493,8892366595152122929266),(501,9187577554025263587538),(509,75264155635162102235725938),(511,34156139364758386114945066),(512,1630361895557537869),(517,391843406298734606),(529,31133418933302397962993670),(532,118211594100883),(536,15100780689),(538,224307956056145),(539,132506252435616),(545,1585320400987529296),(547,3357699280767576850446),(558,3357699280217485934598),(567,34458186293667913013649430),(571,120410819158130),(572,120410953375858),(575,120410684416114),(576,123705863905308),(578,963886882651021427),(587,12618117938603604238358),(595,240187269024894923367306575878),(596,62128916791325),(601,1585320401323098144),(603,1540279456911376406),(604,1540278906820018198),(618,827035228664883612133678768142),(621,100955858443749600448995342),(622,1400660170740457503),(624,9187564043226314358899),(627,8671010164365583343730),(630,4464630029826665177143),(632,93696215596118192817561625),(633,1558296054712582170),(634,1585320401323032608),(635,1558295504352788506),(646,1666466566462398514),(653,12618117929805699014681),(656,1013430327111688306),(660,1585320401323098192),(661,100949475338879189205049358),(663,1035927980456927274),(664,1010262439420710375717817466898),(665,17594266599438),(668,12322888965331752443921),(669,8276050094276458852959615952977930),(671,63473070155292609173970966),(672,981886983952531488),(673,6937411062853300212682059015684176),(674,517290349550164463064450039035320150122540),(675,10551947470166701629462),(676,25840670990358),(679,299610809315891467297868750874),(681,16926990841650492131688462),(682,66528171720760),(683,30790016974870),(684,544983387359035417),(685,981886983817388059),(696,129208120270962),(698,15436898419),(699,15705333875),(702,111829918476949987696984103),(720,66528238829624),(722,36271648864101102147436584),(729,119857236893723),(732,14020070494798304485403),(734,432),(736,15089648338520537948170),(738,837756402578751502),(742,56630755123222),(744,102265185861665),(745,837769593967050778),(751,990912328974418034),(760,1058466873409724530),(762,9187564045425672847533),(763,1058458625931321514),(764,1121528812594897041),(767,9150666051479267508390),(772,1085491219952558233),(773,1657386792527724592),(774,1657386792259289136),(775,9187428909396083916950),(777,1085496717980836020),(778,1121528814205984944),(783,12323506031602990973015),(789,134705409843314),(790,424),(792,100957481266341228285886534),(793,123155906756641),(796,124258908258418),(805,136905641074802),(806,136905640812658),(807,9150643533480057020530),(810,71032730551344142352498827),(812,940940819793613608619046830160),(813,1693419988130267224),(814,1693419988130267192),(816,66527433523256),(818,136904768413849),(822,136905372278937),(823,945838393240854617),(827,990912328974811250),(828,208914994790460),(829,208914994659388),(830,208914457788476),(831,409860003831472150),(832,826973266125254944301039149079),(833,66528171884636),(834,508939196841566234),(837,986399382491603083),(838,62128917250080),(841,216055242899462),(843,213308745809960),(844,34456525915544702910005266),(845,222652312666118),(846,224851335921670),(847,224853617901608),(850,3514655),(851,3547451),(852,1080992018707652811),(856,10552357313124948500494),(857,1504325985364426766),(859,9187564043225106022514),(862,4427475311459307946008),(863,1288125153020166166),(868,3318049),(869,216057524879400),(870,218256548134952),(871,220455571390504),(872,216059672625224),(873,3187043),(874,120960977133715),(875,3186983),(878,3350823),(881,413),(882,32438948806682),(883,463901001343385614),(885,3547439),(886,1918682085339255078928),(888,1414163272303001611),(889,1666430276136091730),(891,3449143),(893,16624574865262902214049809),(894,3547447),(898,86871888511009),(901,13872496542763753201720),(903,10551929453568162258970),(904,13355960685452451438683),(905,195168951697480),(906,3285347),(907,3318099),(908,222656742391880),(909,53332421574688),(910,224306009833544),(912,826975986097646090927729082438),(915,58829979230234),(918,3481935),(919,3514703),(921,3187027),(923,396364600662482975),(925,12618090917005437362198),(926,3449175),(928,3514711),(930,71032915243979706371031154),(931,7932775542222855159822),(932,10551803340134145040398),(933,596751178461064942661185314849),(934,1058472919313989746),(935,3514715),(936,1053968764427460658),(941,3514721),(942,32342160285472444234817567),(944,1414180314733232157),(945,1558374128561045530),(948,8523391177982414659698),(949,3449191),(950,136901345615986),(957,3383659),(958,3416427),(959,3481963),(962,58830046847058),(964,1666398390298755122),(965,34155733468806181718056982),(966,62129588469840),(967,128658296430691),(968,3416435),(969,3449203),(972,36272091640008665385730100),(975,123709890977992),(976,1017933926738837618),(977,114860719424482289627127837),(978,36573880323514957748928556),(980,66528171753532),(982,183624683593798),(983,11585037195888474431514),(984,63779258589244),(985,53332220182560),(986,62678270173213),(987,517970588104065111),(988,62129588273200),(989,1585329197751664672),(990,517972787932479526),(991,63779392733266),(993,53332488618016),(995,409860003831472142),(997,10469777501),(998,8117553796213009211526),(999,1058470171944280203),(1003,14905478146905801613352),(1005,95668115079190),(1006,56630687907854),(1007,120410952949907),(1010,28110587807869520008265734),(1011,71032952232041246404968562),(1013,93699684065904603773206583),(1015,544999334170386520),(1019,1080950778497736734),(1027,1080963972637270070),(1034,53331481591822),(1042,1121525515335147634),(1044,13208337187767973240879),(1045,4280162598437968642098),(1048,1531950),(1052,131955691233424),(1055,86446239720617418101612558),(1057,32989308665882),(1058,120410953269362),(1060,1504264404458881094),(1061,10551803352778528759833),(1064,1058473471284658290),(1066,1010267275345448851108805279782),(1067,34155733486820580227538966),(1068,3473521),(1069,62129588420650),(1070,481918149437308975),(1071,3481959),(1072,2176963526168177623071),(1073,26391433527334),(1074,119859249930267),(1077,3547423),(1078,1292577078218448927),(1079,1040455773166362759),(1080,463901001410535438),(1083,75264524655623512339390578),(1084,11142315338119512449038),(1085,842271545871089778),(1086,1711434386102509621),(1087,86743637538542289527496718),(1089,1504261105521393678),(1091,83566574952471),(1093,88521223381088),(1094,128108541436114),(1095,428),(1096,247723820176367641),(1097,132506251952285),(1100,1117019163707097185),(1102,1080992568060379195),(1104,3481903),(1105,1121528813870252205),(1106,8670987648570161209459),(1107,17594266599441),(1108,517946946456313882),(1109,3416445),(1110,213310893555784),(1111,63779258589276),(1115,3383631),(1116,544988887400505424),(1118,8634089656823047585906),(1120,481918149437284378),(1121,1288055334098952214),(1124,13208413754460270542886),(1125,8633787858466026315806),(1126,69519949954279140380377110),(1129,14428987415),(1130,409845160357371918),(1131,3481969),(1132,120410080493651),(1134,6368825186185023938097789209231366),(1135,1085496168627437740),(1136,517973337956999210),(1138,10552222205137134026783),(1139,1396198901371297830),(1142,4126059831970073725397927969633190445918314540),(1143,1918659564040838266886),(1144,32340684347767820887670790),(1145,13872496542762679066649),(1146,1116979576859156510),(1148,13208332681418425950255),(1150,12281176079),(1151,129207784136843),(1155,13355951674953587712047),(1156,1035951624186159304),(1158,62129588371516),(1162,1657386792460615728),(1163,12483526717),(1166,15570215027),(1171,132506252378321),(1173,14094090326),(1174,8707921675711766282354),(1178,136904768651379),(1179,120410952876146),(1182,1017933926604423282),(1184,27506272503542194532073478),(1185,63779392602162),(1186,53332488683552),(1188,1414162721943052317),(1189,9187564045424129376432),(1193,1116992773346967574),(1194,1085496168627806413),(1197,1630365194696540234),(1200,4243161012352003268634),(1201,12322888959833321889823),(1203,1558298803491651610),(1204,1585329197751697440),(1205,1085497818096238760),(1206,1657386792527921249),(1207,1117016966630621298),(1210,1585333595798052896),(1212,1288055334031802390),(1213,17594266632214),(1216,129206173646947),(1217,72845344589573134576918664),(1221,25840670990362),(1222,9187564043226246914162),(1223,126458267320520),(1224,17044175241230),(1225,1711431637256331309),(1226,136905573720217),(1227,124259109585010),(1228,517946396431958042),(1229,1053963273782337650),(1231,7627097202852136760644284137218089),(1234,1058466873409265803),(1237,136904701657257),(1239,1121523315976364201),(1240,1121520564311597170),(1241,62128917282904),(1242,8671014676764995158130),(1244,136905574195431),(1245,8634112154473709068347),(1250,508965587939713083),(1251,481917599077490714),(1252,9150643533480191475826),(1253,1058466323049701515),(1255,11437373169657520209951),(1257,1062978719844090060),(1258,12322934004627232448586),(1260,1121528814205984976),(1261,58830449360938),(1262,1288047087694594065),(1265,123623216985036756824997898),(1266,1121528813870293106),(1267,3210111812980367835146),(1270,1085491220019650705),(1272,71032915284528045936205938),(1273,1121520566727778418),(1275,183632469254214),(1276,826971452515142071624120131602),(1277,111833755868118619773624370),(1278,120960976576539),(1282,4243233078744013266991),(1283,62129588412464),(1286,1080993118353596618),(1288,8855495625552462184620),(1289,12618009843415447429145),(1291,1666466567536140370),(1292,36271648796553706417479720),(1293,1657386792460812385),(1294,132506251927705),(1297,1504246260973166609),(1299,1013430876665806993),(1300,931039717331005828323848421448),(1301,34457559077345613054541842),(1302,1121528813870358643),(1304,11142887295272188502030),(1305,132503232192657),(1306,9187537021627811831922),(1307,14020070494803673833564),(1308,9187564045425672831090),(1311,75264524655623515695136942),(1312,14430126103),(1314,118210789040281),(1315,127008023060630),(1317,9187537022178641166450),(1318,131947905646680),(1319,118210788843673),(1320,127008022667399),(1321,136903225057395),(1324,9150638968851158327395),(1325,183632065593358),(1326,990912325082046578),(1327,8486484144393913065499),(1328,123709823377561),(1329,1058466873409249419),(1330,222108463186019),(1331,1085496717980950733),(1332,1837521980254511180),(1334,198465338834984),(1336,136904768725107),(1338,127008761258150),(1341,118207768879242),(1342,1657386792259026961),(1344,1085491220020101280),(1345,1085481871217631337),(1346,225331384385906642155947089938),(1347,1657386792259428429),(1348,202317723664461),(1350,1085496168560730313),(1353,1013430323218956363),(1354,121510733349021),(1355,127008022716551),(1357,8560329705972183711912),(1359,1121528813870276723),(1360,8338874179505261527154),(1361,1058466323184050376),(1362,1085496718383489169),(1363,120960977551443),(1365,1121528814004502732),(1366,71032730754029767500349595),(1367,1504264404458881038),(1370,136905372541043),(1371,1035951623783448776),(1373,416),(1374,8338910223695174844530),(1375,1121528813870399662),(1376,75264524642109967161540760),(1378,3506289),(1379,1711427238203187229),(1380,1017933924591100018),(1381,6752269527285920612497),(1383,3357573164031870754841),(1385,130306826453197),(1388,1504242962169978911),(1390,134704335847539),(1391,8670987639222433071242),(1392,1657447815758831720),(1393,1058473471284396146),(1394,986399382491603098),(1395,1666395090622799925),(1397,13208413748962376736809),(1398,10551929453568162258958),(1399,12987052816778924843040),(1401,1657386792527667271),(1405,8080637785666051260531),(1407,1837662168523931680),(1408,86441553801713007995387935),(1409,8265123216607433457694),(1412,1062978718434410635),(1413,136904701190297),(1414,120960977551507),(1417,108207494967663784778072111),(1418,1008926173902381086),(1419,10603585551),(1421,1504264402646474766),(1422,116009685147786),(1423,9187537018878160076914),(1424,463903200903553035),(1425,1558304301117038618),(1426,1842004685268148230),(1427,1824007878944710662),(1430,1630414673122517090),(1432,123155906789409),(1433,1058472916428152946),(1434,9187564043226247209074),(1435,136904768422005),(1436,616566986052654815771297906832),(1439,118211795402866),(1441,544988887064903712),(1443,8523413684433464967302),(1444,6789122481387425939603),(1445,4243233054552609906714),(1446,131957301944492),(1447,1612398074918617126),(1448,1040449725651321031),(1449,12618009843414642122777),(1450,1288046537603203079),(1451,129204025663563),(1453,208923115028540),(1454,11437499272096421175334),(1456,544998783340470301),(1458,1121528813870399654),(1459,1414162722278776874),(1460,13208990287238907355206),(1461,123709756268701),(1462,129207784546474),(1463,86871082655759),(1464,517963990832963606),(1466,12617969311018801094687),(1467,123155906691105),(1471,26296202859679909463449614),(1472,164378196393990),(1473,1035914781552861214),(1474,86867525984283),(1475,1540287703315832914),(1476,68007981018575742270840969),(1477,15436791879),(1479,127008760971335),(1481,123159598211216),(1483,1085494517279613073),(1484,224308023312483),(1485,12322934004627232448526),(1486,371),(1487,1013429777154179228),(1488,8634112154473641828406),(1489,1013431426622922866),(1490,1058470170803470504),(1492,123709286916241),(1493,130304208887976),(1494,826975986208353579167042306118),(1496,1085494518957547689),(1497,1085466478122467473),(1498,53332421509152),(1499,1049465722005807314),(1501,132506252443860),(1503,132505379938449),(1504,990912328639144093),(1505,13060808273374600577066),(1506,13355929156955920621615),(1507,12987016787981905887309),(1508,1657456613932228655),(1509,72845455256526777952116872),(1510,747748125482682656079890096145),(1513,1121524415823773900),(1516,11437373171306787553299),(1517,1117024664621293736),(1518,67133519155187911042231414372339908647),(1519,8892344068353730928655),(1520,1121528814071316649),(1521,1612345298024603689),(1522,11437229051170372370439),(1523,123709756276893),(1524,129206643695786),(1526,517976086736068650),(1527,108203104088588605979025455),(1530,2103172047373022330904),(1531,8707921672960638042284),(1532,123709823385681),(1534,1080993118353195178),(1537,48384350765078),(1538,1116992770998689846),(1539,11437526291494759424041),(1541,990912328102273181),(1542,103367622207080622914215958),(1544,11437499272096421175318),(1546,91277847448039477437923375),(1547,136905372401833),(1555,123705595469969),(1556,11437373169657520111647),(1558,1008893184392421391),(1563,136351656902713),(1564,131951059410991),(1566,13355951674954057474095),(1567,594274089419844137426158207116),(1569,1504258906229702670),(1570,222657614946376),(1571,224306882388040),(1572,1058470171944239243),(1574,1044962122311319761),(1576,15089702393262884872232),(1577,1842038771873669164),(1580,1040455773099180175),(1582,1751932692720738310),(1586,123705796829329),(1590,123709286514833),(1593,17833574498879822037737478),(1595,1121528813869989997),(1597,1823983689688825871),(1600,11585037196439035723823),(1601,1360173952038944806),(1603,1585329197751689248),(1605,1121523314298642585),(1607,123709823328401),(1609,119853277708320),(1612,13208332681419566800943),(1613,1058458625931436205),(1615,819741997224288271),(1616,1085496717980688557),(1619,16106922065),(1620,9664061455),(1623,136905372786872),(1625,1121498023584923801),(1626,297137952068374072137322389544),(1634,7859141725703172726934),(1635,111829881506892948957519927),(1641,6862891436128740794384),(1644,1058470170803527819),(1651,12765561280206010277919),(1657,1499182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13fc3a581350d7d 0x202c0a5899b14ba 0x2ddc59886a51042 0x1ff45ba845b01ee) (w 0x2064267888f0e82 0x68c000803d005e 0x20740208039003a 0x159c4ad414b904e)) (q (w 0x297427d8aa107ba 0x52c41189b30a0a 0x2cc42678b7508b6 0x1df401e802f1032) (w 0x744478abb0e82 0x208441381a30082 0x43fe881d0072 0x202c00a88208003))) (q (q (w 0x2a343cf40158072 0x2f9c2e8401d82ce 0x6f400080410346 0x221c4a94015802a) (w 0xb4c4a487e1143a 0x1a9c3fe880b0002 0x1f0201ec0150b7a 0x212c4ee87d103d6)) (q (w 0x229c3e0414b826e 0x1f8450e81e9110e 0x22f43cf8a810296 0x4020803d151a) (w 0x223c35287fd1016 0x120201ec039002a 0x288c159414b8296 0x1bbc28e860b07fa)))) (q (q (q (w 0x314c3668755086a 0x3844954179867a 0x64660889cf030f 0xde4246845b02f2) (w 0x28dc4a4878906ea 0xb4c18781fd0bca 0x42a5804109d2 0x1ff441088271016)) (q (w 0x1cbc37187a70f0e 0x53c3c986f7111e 0x5401c85bd0d4e 0x20620bcc03d1046) (w 0x1c3c282863b02ee 0x245c09b8ac70f62 0x5de2f2880b0fc2 0x1d9c280856d1659))) (q (q (w 0x1564bd8055026a 0x3dc0ccc9371031 0x148c02a819b81c2 0xf4411817902ee) (w 0x1e9c35286a70efa 0x1b8c44785bd1576 0x15e440588210ffa 0x5400080390082)) (q (w 0x441ae8990807b 0x1b5c1fe82090b96 0x1d5406086970a3a 0x314c37b833d091a) (w 0x155c45789430efe 0x17941ba8379029e 0x5ec31e81fd10b2 0x1744411830f05a6))))) (q (q (q (q (w 0x7440588271042 0x10427485790346 0x3dc000854b0072 0xf43fe802f1032) (w 0xeac62e401d802a 0x1a458d86971322 0x24543e082270562 0x3dc2158ba90f1a)) (q (w 0x5e642c872d11ae 0x21f42af88211336 0x208c2f286e30f4e 0x59c40588271042) (w 0x1ff400e87050a46 0xf40de802f1032 0x10401c8001002a 0x17a42e440018346))) (q (q (w 0xd6c4fd4015848e 0x18f434186790a0a 0x22643fe401d826a 0x57434e806d001a) (w 0x209c40581450282 0xf600086e30eb2 0x1ff42c283a11489 0x1f440f78c530442)) (q (w 0x138c40c8c45188e 0x197432d84cf09be 0x145c28a83790f4a 0x202c341867910fa) (w 0x1b8c3d3879d0c7a 0x1a72020c14f0ed6 0x1b940ae806f05ae 0x1042f185d90482)))) (q (q (q (w 0xf44bd81af001e 0x209c40f880b0aea 0x223c35286e30eb2 0x1a4359403d8002) (w 0x27b428087c107ba 0x219409b81970fc2 0x1e9c413880b026a 0x59e447872f0dc6)) (q (w 0x1e8c3f084310a81 0x1e9c40581a31036 0x16f4353874f0dc6 0x245c5ad419d911e) (w 0x114c15f89ed0c2e 0x2c5c4ee87fb0f82 0x6740cb81af0346 0x18f401e881d02ce))) (q (q (w 0x1a9437187a7104e 0x31744c5403d911e 0x2741c4800d0ff6 0x22b438e8c530ffa) (w 0x2a1c26c84df0bda 0x165c3c3880b0082 0x1fbc371879d0e16 0x18f4000881f1046)) (q (w 0x267c5fa4167904e 0x1f4416982cf1116 0x17b422d83410f12 0x1f8400e84ff0bd6) (w 0x4d44328137032e 0x1e743c3863d1016 0x53c3c986e30f4e 0x2e242a0401d903a)))))) (q (q (q (q (q (w 0x1f84445812f0262 0x202c0d1881b0f46 0x1a9c3a786e30f4e 0x384447881d0b7a) (w 0xb43e0419d92f6 0x1f440ce819f93ba 0x207400e897b023a 0x1fbc385833902ce)) (q (w 0x18f440f803d1046 0x1a94371879d104e 0x1ea200ec001111e 0xf60a2835b0fca) (w 0x12cc32d85150f49 0xf44bd80e10cde 0x10404e85e7001a 0x264c3ce8759103e))) (q (q (w 0xb3c37187a70c7a 0xe9201ec45b1016 0x4dc1ad87a9091a 0x23f40d740418292) (w 0x20844dd803d0082 0x53c3b5879d00b2 0x1d443c787bf103e 0x1b8c3d3863d003a)) (q (w 0x223c352880b104e 0x6ac237401d8002 0xf7440c803d8fba 0x47607b84968083) (w 0x38449b80d91031 0x25a428285f08293 0x574006869c82cf 0x142c01b400d813a)))) (q (q (q (w 0x1562918054806f 0x1f1c447874f0211 0x206c405809d8a16 0x52c443410990ca) (w 0x1a941c487fd0aca 0x19fc44784530ff6 0x202c0d185411316 0x20720cec8651036)) (q (w 0x1d6440d8823190e 0x32c51341a58dc6 0x221c40c814b167e 0x1fec1c487fd01ee) (w 0x1f1c0d18541162e 0x202c40d867f01c2 0x74088888f0d4a 0x3a464787d08223))) (q (q (w 0x141434e873908da 0x2c8c03780b9091a 0x21940d185410ec6 0x19fc3e3800f1042) (w 0x223c3a7880b1036 0x3403687fc8297 0x202c0a2814102ba 0x522006c6e30eb2)) (q (w 0x25ec4c587fb0712 0x4413800d036f 0x2074006c111003a 0x2e2c07480568373) (w 0x17c43e8845b1032 0x1f842918a1d09fe 0x70e4058135026e 0x1f043fe802d110d))))) (q (q (q (q (w 0x262c3fd89dd0712 0x223c35281c312f6 0x17c402085008387 0x4d409b87e10a46) (w 0x6dc020c4e91016 0x444000881f003a 0x148c3f041b78372 0x6e609a813709fe)) (q (w 0x202c23c80c7062a 0xf454987e0839b 0x67c2748135026e 0x206423780e90fa2) (w 0x13a440f880b039a 0x3440e888f0d4a 0x7408881b70ae6 0x3d410c400d8002))) (q (q (w 0x1edc1d480ef0e76 0x1d3c3a0872f0d4a 0x2d5c33e401d911e 0x134c4a0403d89e6) (w 0x6a403a806f0b9a 0xbc40c84f70fba 0x15c2698a8481d3 0x143c07484eb170e)) (q (w 0x1a943a080ef0a22 0x20641d4888f0e9e 0x1eb40744111805e 0x20641d48b2307c6) (w 0x4446440e9805e 0x134c25581b31282 0x27c6214137895a 0x17341f281a901ea)))) (q (q (q (w 0x223c3a7872f01d2 0x2064232814f0ed6 0x68c099409f805e 0xf9409b809e81d3) (w 0x1e1c01788191512 0x1dac2cb86a50dc6 0x1d3c2798195029e 0x1a74298409f911e)) (q (w 0x2d5425c806f017e 0x3d63a086a50366 0x116c19489f709f5 0xca2099c5230972) (w 0x4cc0d48c430856 0xbc40c81bd0752 0x4ce44787410e5e 0x2f2c06e8acb03ed))) (q (q (w 0x22642158ca70056 0x3840d487fd1886 0x223c2e687370e5e 0x2ddc319881f037a) (w 0x209c40e84cf0346 0x17440178b8b1032 0x4de00681a30002 0x3a44118111013d)) (q (w 0x206440d8865003a 0xbc09b881f104e 0x207a00ec001001a 0x1744000801d0266) (w 0x609b81a3001a 0x184c4e989ab12d5 0x1ada006c8250ae2 0x193405d401d8796))))))) (q (q (q (q (q (q (w 0x2ee03a8112813f 0x18642f985b50305 0x183c26040e98c2e 0x1d7c43584da8223) (w 0x3a2089c759116e 0x13fa074c2bf177e 0x97a099ca2d153e 0x26e400e862b0856)) (q (w 0x60e5068500826f 0x63202dc39900b5 0x1d3453a839f08ee 0xfb41f9800b042e) (w 0x26bc56489b1174a 0x4dc55f418d8ae2 0x4de1c487fb00f2 0x263a095c1610255))) (q (q (w 0x14ac299416188e2 0x1f320cac88f0e5e 0xfac26080270942 0x2f4c49a402788e2) (w 0xf2459c4027804e 0x25541c78ad30cee 0x16c23c85a907f6 0x21da02dc0c70ae2)) (q (w 0x16a415f8b97136a 0x2a8459984fe833f 0x29611080a48353 0x17e23c852100bd) (w 0x1304262847116a1 0x50405283248367 0x199a052c2d31822 0x7e418441b78c96)))) (q (q (q (w 0x16ac5d887e6839b 0x75e0a280a4839f 0x2aa0edc7130ad5 0x2b9401582370d52) (w 0x5a462c858f0bfe 0xff43f240ab94ea 0x26cc1d183ab16ea 0x11c44787410e6e)) (q (w 0x1a6c3b38bdc83bf 0xd840a08b250486 0xb4c4548c810de2 0x16f4353814f0f26) (w 0x2c7409841e58402 0xc8c16483390c72 0x29d401981f9064a 0x15c41f983ed073e))) (q (q (w 0x73e2b881ce8067 0x15c40c98a67073d 0x27e426481de83d7 0x26443978143155e) (w 0x3020efc0f7111e 0x123c235420b8406 0x2d3a106c6290c4a 0x3dc0ad42198406)) (q (w 0xb3c1ba885c82b7 0x87e2468944843b 0x206211ac56d0029 0x56e3fe802f02b6) (w 0x8de16a82cd11e1 0x1bdc299832500e6 0xb741914239829e 0xfc1018073064a))))) (q (q (q (q (w 0x9b434d808680e7 0x6ac3738871008a 0x2aba043c0ed01e6 0x1be03781af008e) (w 0x1bf40d680730361 0x11bc40c407390d6 0x204439d880c835b 0x6b606381ac8477)) (q (w 0x1a944bd81ed19a5 0x53453241ed911e 0xf20a6c961198e 0x49452f83650482) (w 0x72092c82d1022 0xea45d642478856 0x1334264843912d2 0x95e267868c84a7))) (q (q (w 0x9763ef8a970015 0x240b583f315f5 0x1fdc58a87c284bf 0x1d9c62987ea84c3) (w 0xde422d88190ad6 0x13b43c482bd0c4a 0x1bf416985790c7a 0x99e0a787930b7a)) (q (w 0x1302134c47b0851 0x286a137c47b0daa 0x1a7c0ae42718b2e 0x3e404d805684e7) (w 0x32645908bd901be 0x1bf42e182030752 0x37e0a7876b0b7a 0x106c1d487651785)))) (q (q (q (w 0x133c57780a1188a 0x223c3ad89751686 0x9d628c8ac68143 0x15f432e42778bca) (w 0x9e6169863d16ba 0x99210ac2150ff5 0xa341c74265851a 0x9f615187fa84f7)) (q (w 0x292a048c28d0121 0xa3454d427f851a 0xa0e1468aac8503 0x2b7a142c28d157d) (w 0xa345a34287851a 0xa3e1468c3e8513 0x1f6a148c28d17ed 0x1f3c3fd4295851a))) (q (q (w 0xa7e1468a3e8537 0xd22150c86f0ff5 0xa340b242a3851a 0x606146818082cb) (w 0x1fea152c2b90ff5 0xa3451c42af93e2 0x30e14680c28563 0x73a159c28d0fcd)) (q (w 0x67c3fd41cf851a 0x3a607487fa833f 0xa5a146c02f1031 0x84a04ac097012a) (w 0xde41b0421388c6 0x1e4c19d88ed0486 0x53c2aa86fd0d4e 0x217215bc2d30b7a)))))) (q (q (q (q (q (w 0x5ba0bec9c702fa 0x2f320b7c3790396 0x5bc2a241cb812e 0x159c66385708573) (w 0xa2406a83f68577 0xe840e640d5850e 0xaf600087ec839b 0x1bac12182ab0525)) (q (w 0x80c2cb85bd003e 0xafe0b882bc803f 0x1614373859f18a1 0xb2c34e83ad001e) (w 0x1bf418f8323016e 0x80c0a7876b0b7a 0xb4434e400f9642 0xde4373836100ee))) (q (q (w 0x2c840078c530486 0x1d64353815d057e 0x207c40e86e30b7a 0x194373400f9016) (w 0xb1e09a835f0376 0x1964361844103a5 0x19c433987a50d96 0xb1c1b1837906f6)) (q (w 0x191432380e101f2 0x1684191831f0b3e 0x80c26781bd0cc2 0x13c437187a70eb2) (w 0xb1e14685bd0dfa 0x145c33987a50cb5 0x74c04a88b90886 0xde41bd86cb0d86)))) (q (q (q (w 0x1e743ac828d099e 0x2562de86eb0dc6 0xc64477824306c1 0x2542e68b2101f2) (w 0x2f64163833d0676 0x16f437e86a709e2 0x202c40f81710406 0xa3426782bd0002)) (q (w 0x3e413881d001e 0x2d7404ac0a7063d 0x1bf4371879d0e16 0x80c2c185670b7a) (w 0x90e0a7876b0b2e 0x16cc289812d0079 0x1d3c37187a71036 0x206201ec7e1111e))) (q (q (w 0x116c07084b10986 0x1bf41698789064a 0x23241d087930b7a 0x2062096c14f0ed6) (w 0x30dc096801f149e 0x80c46483a10486 0x170c18b880b103e 0xafc0a7876b057a)) (q (w 0x4b60ee8892803f 0xf4304816d0331 0xc8c070812d122e 0x1b8c3ce831704f2) (w 0x53c3c985bd0dfa 0xf20ccc81f1016 0xf650e8609122e 0x207c1018199186e))))) (q (q (q (q (w 0xaf400783171016 0x209c15f801f1046 0x199c286888c803f 0x37c40f41998cd6) (w 0x9e640c82439016 0x2c5c0708655050d 0x2e6c19283dd00ca 0x208c169820313aa)) (q (w 0x1bf4405881f103a 0x15d4447872f0b7a 0xb1e121828c80cb 0x15c432845b0371) (w 0x16f443580f70e1e 0x5c43f641b99016 0xa720dcc1b90597 0x44639429d887a))) (q (q (w 0xb3e57680c10e1e 0x16144a18595166d 0x131426083a108b6 0x16f437e832501c2) (w 0x14ea168c14f0ed6 0x1bc5da851500da 0x1fb4653810f12d2 0x170c40f881d1046)) (q (w 0x16f443586e30eb2 0xb5e405888f0e5e 0xb4440c42dd82e2 0x2d74129833905a3) (w 0x329c101868d176a 0x1d64169881f1046 0x1cbc2de86fd0dc6 0xb7440e880b111e)))) (q (q (q (w 0x2582129c01f0b86 0xb76146881b170a 0xf7402b8a0d154d 0x208c3f6884901ee) (w 0xb7e447872f103a 0x202c14682dd0752 0x5c41298575103e 0xa340de806485c3)) (q (w 0x1f02032c2e104a6 0x187a129c431053a 0x1f8412988190862 0xb4c03287ed1292) (w 0x2b1439786a51016 0xa762de86a71046 0xa342e88c650c3d 0x1cbc0b8829d037a))) (q (q (w 0xb860328823158a 0x148c28f8ba90381 0x7060de85650ac2 0x7843e080310ac9) (w 0x20640b6806b14c2 0xc9419c80e10332 0x207c411820316ba 0xc5c40582d3053a)) (q (w 0x1e4c2de86fd00ca 0xc600f82e1029e 0x78640f820b0fd9 0xb842de86fd1016) (w 0x1b0a105c031051a 0x1ac07c81d50d26 0x46c5ec83251642 0x152c40f88230406)))))))) (q (q (q (q (q (q (q (w 0x68c14685bd0dfa 0xc4105880b05a6 0x2062018c06505c2 0x9843f8406582ce) (w 0x25ec020881e80d7 0xb5c01883170292 0x222c01a40418fda 0x2c043e887e11032)) (q (w 0x152c40d8acf0f6a 0x16f443582d70062 0xd63f680411016 0x90c032404182e2) (w 0x1d6440e80311046 0x206a020c0410dc6 0x20740208ca7176a 0x21142b382188083))) (q (q (w 0x90c40c8065818e 0x53c3b58317103e 0x46e018803502e2 0x1ed406582fb0fc1) (w 0x46c121881b1032 0xd402081711016 0x12c2ab40358062 0x13342c380f503fe)) (q (w 0x3dc2b381a70a9a 0xb7c5cd84430a86 0x20744118ca70fda 0x1cbc37187a70eb2) (w 0x53c3b5888f0e82 0xa341d48633022e 0x2da4181404189d2 0x207c32b804081eb)))) (q (q (q (w 0x3dc03a84228083 0x207441187ed1736 0x206c447872f051a 0xc440f880b0082) (w 0x1060b8801f006a 0xd414680310485 0x37c14640418082 0x187c632870480eb)) (q (w 0x6f4018824302e2 0x1cbc0208035051a 0x219401b4031911e 0x2aac33540359036) (w 0xb744054041836e 0x2ad40b0839e81bf 0x207404087ec8237 0x46c0a4c8190103))) (q (q (w 0x7c405857514ce 0x88402541678062 0x273c026854d099a 0x1fb407b87370182) (w 0x18cc08b828d103a 0x16f437e86e30f4e 0x202c1d4804d85a6 0x195c0b3828d103e)) (q (w 0x219404e4167803e 0x202c40e87ed1036 0x5c40b380df02ce 0x48407487c0813b) (w 0x1fb4040881907b2 0x2740b8880b103a 0x1aba06fc01f0062 0x3c407c81510006))))) (q (q (q (q (w 0x1a9c2ab88430de2 0x17e40fb40e98b7a 0x3d43b6866d0c96 0xea40a7876b062e) (w 0xa3440f8b770c66 0xc404e817101be 0xc5c13d409d803e 0x3e434e815481bf)) (q (w 0xce4168810f17b2 0x80c590832516ba 0x202c40f881d05a6 0x16f437e86e30eb2) (w 0x14ea07ac09d003e 0x74c1c883930ec2 0xc3bc86c70b4e 0x2f6411480f90d3a))) (q (q (w 0x68c5a98b5d064a 0x80c59085391052 0x20740f08b8b05a6 0x1a9c37e880b103e) (w 0x223c3a0872f0b7a 0xa34017814f0ed6 0x180c32b85c301ea 0xe00f809d0062)) (q (w 0xc5c0a7876b00c9 0x1f8400287c080cb 0x206c5da87b50876 0x2074121881900ca) (w 0xc13d880b103e 0x204207ac317013a 0xb1c07a41219932 0x1502001c09d0006)))) (q (q (q (w 0x2eec229816102e2 0xc455a8909156e 0xa04ec01f0006 0x2745c588190372) (w 0x78401e816c813b 0xc9419c81991032 0xc5c40f820316ba 0x16f437e80310006)) (q (w 0xb4c00f814f0f26 0x32a01ec09d1016 0x672032c3db00ca 0x5c400187ed0386) (w 0x207a04ec03d0062 0xf404e827900ca 0x258201ec0030062 0x10dc449881b0b66))) (q (q (w 0x245c0b880d080cb 0xf40de84371016 0x6f444980310006 0x2760188003007a) (w 0xf345cf84890435 0x118c07580f901e2 0x224c1d488290f6e 0x195c408880d0476)) (q (w 0x1d3c3a0872f0a96 0x1940a7876b111e 0x6f421b828d013a 0x7c0188003007a) (w 0x19ec31d830280cb 0x245c14681210ace 0x1b8c3d385610a0a 0x1c140b8814f0ed6)))))) (q (q (q (q (q (w 0xf40de83171126 0x7c03280030062 0x7c03a8124803f 0x223c3d386a70e9e) (w 0x14140b886e30b7a 0x19444985610e0a 0xc01e81bd086e 0xe43f640038062)) (q (w 0x208a00fc1710006 0xc6413881d04ae 0x32a43e8810300a1 0x2074002811909c6) (w 0xf45b087e0807b 0x1b8c3ac80311032 0x7c3f68827103a 0xf640580030072))) (q (q (w 0xf42028c9a504b9 0x99c3c4881b08b6 0xf416987ed0b86 0x202c0a78793104e) (w 0x206a01ec0030072 0x1e24342850513fa 0x209c169810d058a 0x202c411814f0f26)) (q (w 0xada01ec03d0fc2 0x2074032c4cf0c7a 0x1a6a03ac28d0b86 0xc943b282490402) (w 0x12b42b581970036 0xadc312881b08ce 0x1d431e82670f12 0x53c3d386fd0f26)))) (q (q (q (w 0x209c16986e30b7a 0x7c2bc85c31016 0x6e01e828d0006 0x1e24479845b031d) (w 0x1b8c3ce82d30c7a 0xf60a787931016 0x170c01e80651031 0x209c405801f0af2)) (q (w 0x207400180390fda 0x206c0cb8050803f 0x1e9c00185c304ce 0x206a01ec80b0dc6) (w 0x15643e8860904ce 0x6c2e1803d1032 0xc01c87ed104e 0x6e00f880b05a6))) (q (q (w 0x2f9200fc15915c9 0x139c151403d81f2 0x1462b880250042 0x40425b83a10511) (w 0xc440c406581c2 0x1fb418b817100a2 0xc600180390036 0x133c64981cf03d5)) (q (w 0x1d60288819103a 0xa040f982ed06d5 0x7ac4e485ab08fe 0x1fb40b885710326) (w 0x1d40b8409d8072 0x6c01880390fda 0x3312018c3170006 0xb243b087e103b2))))) (q (q (q (q (w 0xc44134075932e 0x21445ed855c8063 0xe7c53a83b70422 0x2694143800b07da) (w 0x2744e4847f0076 0x14401881270326 0x15c401c87ed02e2 0xc600d83170006)) (q (w 0x16f42d086fd0129 0x7e42ca8ae2812b 0x15c404a866101a3 0x2b8c1178280812b) (w 0x8b2075c5710316 0x3c6098830d06ae 0x1f844e480d30905 0x27440d87b500ea))) (q (q (w 0x194098812f01d6 0x1d0404a8339186e 0x16f444784cf0d4e 0x15c44058827103a) (w 0x1fb40b8828d037a 0xc018802f0072 0x158201cc01b062e 0x2744e4847f0076)) (q (w 0xbc01c81270326 0xc5c00d8031037a 0xaec40d401b8006 0x202a018c0031016) (w 0x212440e40398102 0x223c39783a11046 0x175c13e83dd0b26 0xc5fe86010522)))) (q (q (q (w 0x9bc47f800a8077 0x13840148a2d0266 0xec2d48b650b1a 0x2a014c0030036) (w 0x2c3447f82830542 0xfb44528183141a 0xa6001802914ce 0x2664314813511b1)) (q (w 0xee0a7879305a6 0x18ec22d8bb70cd1 0x304431286290672 0x16f437e856705a6) (w 0xea032c14f0f26 0xee2b382410baa 0x18ec5858cb30ccd 0xe416986330c4a))) (q (q (w 0x20642b381711016 0x1e4c0018029004e 0x26ca01cc01b029e 0x1c425589e70a2e) (w 0x20744118aaf1092 0x1894314848f08ce 0x17741ee880b05a6 0xe413d825f04ca)) (q (w 0x223c0a7872f0f26 0x9c40c86010ace 0xc5c001801b0052 0x2a7c51684fa804f) (w 0x19444dc40398b9e 0x115c161839f03ee 0x9c4ec861514a6 0x9c01c80030036))))))) (q (q (q (q (q (q (w 0x9e01480030036 0xa42ee803b1015 0x18a201cc02707da 0x116c0a7879304a2) (w 0xa42b3803915a6 0x29040324027804e 0xb4c2b3862908b6 0x692014c14f0f26)) (q (w 0x5c416e4039804e 0xe440580270077 0x19628580988073 0xee0d2803b1015) (w 0xf4038c14d1035 0x16f40a786fd0f26 0x1d640582d3051a 0x15e42e18039034a))) (q (q (w 0x32ca01cc0270006 0x130204accaf1616 0xd441aa4099953e 0x10ac1e58caf03ee) (w 0x16a440e881b176a 0x9c00d8003062e 0x2e74018409d8072 0x274017828d09c2)) (q (w 0x6c00180270072 0x1c741e18630804f 0x1bc03640318e4a 0x223c39785bd10d6) (w 0x18a426681da8073 0x13fc12e845b1032 0xc401c87ed02b2 0x1e4c282851714c6)))) (q (q (q (w 0x1f0c3f084910e5e 0x12a4346888f029e 0x170c40e8823194e 0x202c16984e90af2) (w 0x24d2018c1a50006 0x228c2fa82c11726 0x6c018809d8b52 0x311a018c0270006)) (q (w 0x884104804b0dba 0x3044e783ab0746 0x18cc3f6804d022e 0xb4c40e828d02e2) (w 0x16f437e86e30f4e 0x26441ae81e481a7 0x3dc43080c1139e 0x1bf416987ed162e))) (q (q (w 0x8a404640f58b7a 0x1c82025c04b044a 0x12bc0fd85a5150e 0x3a42ab831f06ea) (w 0x26cc26684d10096 0x16f437e87a70f0e 0x1d64221888f0e5e 0x127c242404b8dc6)) (q (w 0x12c28284ff02ea 0x195c2e1817b02b2 0x6f4013826b03ea 0xb4c40e84e9005e) (w 0xa3440580f50346 0xc2bc801b0062 0x1a742f58a688097 0x1bc433e8a4d0276))))) (q (q (q (q (w 0x245c3e587e10ba6 0x110c069803d0096 0x1d643d386fd0d4e 0x329c16986e30b7a) (w 0xc5c405881d1046 0xa3400d86570af2 0x6c04e80030062 0xec025c0270006)) (q (w 0xc2bc85c300ea 0x9c04e804b0062 0x1c3a013c0030036 0x206407a80f703ae) (w 0x2ec4a487e104a6 0x21ac37e86a70e5e 0x1fb416985bd111e 0xc2bc880b1046))) (q (q (w 0x3e41094031804e 0x2a01dc81b00e2 0x1f7c0148a971892 0x13fc2d7879e8053) (w 0x18a4312845b123a 0xf434d87650ad6 0x4d412080291032 0x174c1b086f10276)) (q (w 0xc5c5b589170fc2 0x9c00185790b86 0x1a9c37e880b05a6 0x6c0a787930b7a) (w 0x32a426a860c8053 0x1594632842b1872 0x206c3b087e103ba 0x1a9c39781710052)))) (q (q (q (w 0x16f444787870dd6 0x202c41182d30dc6 0xc601880270006 0x1a45bf81870aa5) (w 0x159c63b882a8097 0xd5456089170466 0x12c3f68a6103ba 0xc5c40587c105a6)) (q (w 0x24d454f89b90c76 0x114c65783390ac2 0xc2d48a710aba 0xc601380310036) (w 0x1fb440d886512c1 0xa34013880b0382 0xb4c01d40278062 0x5c201dc14f0f26))) (q (q (w 0x15e42e1803b0052 0xc4013880b051a 0x1582013c0030036 0x2062014c5a914e2) (w 0x2c440d82af02be 0x55c405881d194e 0xc5c00180270fda 0x9c3f68157052a)) (q (w 0xee0b880318006 0x7643a68b1d0375 0x5641d081a914c6 0x133439085050fa2) (w 0x8f422180190fc2 0x1a340878969176a 0x208c65381a50952 0x1b8c3ac85710b86)))))) (q (q (q (q (q (w 0x206440e888f0e5e 0x9c018803b00a2 0x7b200cc3170006 0xb43f681e702ae) (w 0x31341aa81710aca 0xfb41cf85af04fe 0x64c02f89ab163e 0x6c2b88019024e)) (q (w 0x6601383170006 0x2a018c6010521 0x60c3a68b33042a 0xa6c16f80330742) (w 0x2ddc0de85710326 0x1bf43f681570c66 0xc5c00180270b7a 0x1172019c019051a))) (q (q (w 0x2d544b389b3099a 0x206c432850b19ce 0x223c435874f0066 0xa3440e88230b7a) (w 0x1fb40ab80191016 0xce0b880270006 0x49c0b88be70e09 0x9c00c81bd0066)) (q (w 0x5ac0c140338006 0x7c4018403b87e6 0xfb41cf85af0566 0x15c40c9803b050e) (w 0xe740fa8a108063 0x1d1455e848305da 0x2406a403b8ae2 0x262b8803b000e)))) (q (q (q (w 0xcc004803104f5 0xc00d8019005e 0x72004c027062e 0x184c325839f079e) (w 0x16a4412830310a2 0x6c01385710012 0x1e32001c3170006 0x1b438e84350b32)) (q (w 0x256c127864107c2 0x1fb4410878f1376 0x1df418b881f1046 0x5c440580031576) (w 0x88c10388ee8013 0x190c3de858108ce 0x2e2c00a824f0c52 0x207c410878f1376))) (q (q (w 0x2aec3be876b062e 0x660a7879305a6 0x24017828d1016 0x6414640098006) (w 0x18145e24019805e 0x20843c78b13182a 0x202c18b881f1046 0x53c3b585bd0dd6)) (q (w 0x240018abb0efa 0x51400880a48013 0x30407b8aed0e1e 0x1b41e68c468023) (w 0x25b43dd896900de 0x1b8c3c38759103a 0x223c39785bd10d6 0x1f8440c82531046))))) (q (q (q (q (w 0x1fb42f289490022 0x242bc88231042 0x16f435386fd10d6 0x202c169888f0e5e) (w 0x132008c1710006 0x30432b81f9171e 0xa342bb87ed0002 0x6e00185bd0dfa)) (q (w 0x9e008880b0012 0x10ac62685950f19 0x6f441188210aca 0x242bb8027005e) (w 0x260b880030022 0x208c41081fd0fd9 0x4600180091016 0x208c3e084450115))) (q (q (w 0x1eec1568048804f 0x1440c8a07021e 0x1e1c3ac881d004e 0x1a9c09480110dc6) (w 0x21741bc821d0b7a 0x202c410882305a6 0x206a002c0090006 0x1414277845b09fa)) (q (w 0xf7409a8a370f12 0xce6328bc88063 0x2084094800503ba 0x16f435386e30f0e) (w 0xb4c00880030012 0x1b240e940059016 0x28640f7803b96a6 0x281c1f08443044e)))) (q (q (q (w 0x17941468ca712da 0x1d6401380931046 0x223c3a086e30f0e 0xcc40e40498346) (w 0xde42e580310092 0x5f410e85e50252 0xb4c1258b4b10ba 0x202c41188210022)) (q (w 0x1a9c37187a70f0e 0x1df40a787930b7a 0x6f400180091576 0x124c3244005800a) (w 0x209a004c8af128a 0x208440f881d04e2 0xc37187871046 0x15e415c88268023))) (q (q (w 0x1df441188210022 0x1b8c55d87870f4e 0xc4058005057e 0xc606380348023) (w 0xe428a83cd0e39 0x1a344b48a1b021e 0x207441088231016 0xc37187870eb2)) (q (w 0xde437640358596 0x1ee4486859b06ea 0xe62a8854d0f1a 0x72401c8b8b0e6d) (w 0x207441088231016 0xc01a802f051a 0x169201cc2cb103e 0x1334486837506f2))))))))) (q (q (q (q (q (q (q (q (w 0x2862024c28d0a9a 0x12439b85290a2e 0x281c50d8443044e 0x4432b880b194e) (w 0xa3440e88211046 0xd437187870eb2 0xb2c01c85790006 0x31143cb8008806b)) (q (w 0xab415581ef0d9e 0x1a9c1ff808f16ce 0x1b8c2de885b0f0e 0x4432b8005103e) (w 0x92c41185e5103a 0xc410880b006a 0x206c1df801e8073 0x1e5c004850b188a))) (q (q (w 0x1d9438a87e107ba 0x15b413b8b670b96 0x1e9c353877d0fda 0x16f455d81fd10b6) (w 0x15e412585e50dc6 0x195c40580050072 0xc41088230022 0xea004c035103a)) (q (w 0xaac47781ef075e 0xffc5ec8043055a 0x1bf414682030dce 0x7e44787410b7a) (w 0x22bc5e3848f0f31 0x284c5a98af3188a 0x1d9436481d309a2 0x172c049801f0ada)))) (q (q (q (w 0x1df4013827716ce 0x1e1c3d386a70e82 0x2aec0fe885b0eb2 0xa3437185bd111e) (w 0x179401a824b0012 0x144118821103a 0x4432b80031016 0x460e6851a8013)) (q (w 0x1f840bb813f1035 0x2084411880b000a 0x1a9c43586e30f4e 0xc447874f0b7a) (w 0x222c5f38540803f 0x5c4165801f0862 0x187a013c0090a96 0x31c5f3881903d2))) (q (q (w 0x1fb400f8acf1036 0x244058005062e 0xc2b9888f0e5e 0x18ec06740358fa2) (w 0xe65b589170f62 0x27140ee85050ac1 0xd401c881b113a 0x202c18b8573004e)) (q (w 0xafc00288211046 0x206a01ac0030012 0x7c4438acf00aa 0x1441088231016) (w 0xc55d877d0012 0x15e401382cb0fa2 0x9e06f801f806a 0x245c09480a70f61))))) (q (q (q (q (w 0x159c5e481e318ca 0x202c4118821187a 0x1e1c00280270012 0x1df42de86a70dc6) (w 0x7e001801f1576 0x15841ba85050cf9 0x31942f2883902f2 0x6f441087ed0aca)) (q (w 0x2aec4558823051a 0x2440580050e0a 0x160b88003003e 0x1f84460817f1219) (w 0x1b8c3c38033122e 0x2440588231042 0xc002801f037a 0x4b41b987e0800b))) (q (q (w 0x262de86fd16ba 0x1d4200fca6d0b4d 0x202c16988270c7a 0xb4c0c840278006) (w 0x25ec0a0846a8067 0x7bc0738acf0e2e 0xcc5f186bd059e 0x190c00a862908b6)) (q (w 0x207c3c787ed0c82 0x1bf443588210ea2 0x2aec3be876b0b7a 0x53c3c982d30cae) (w 0x9c001880b02e2 0x21743388bc4804f 0x1df441087510f1e 0x9c40582d31576)))) (q (q (q (w 0x202c00180190006 0x1fb401881488033 0x642b98317103a 0x6b2013c80b0006) (w 0x1fb40a584e90336 0xc2b98317103e 0x9e0b880270032 0x2c84414807705cd)) (q (w 0x31c0b7881917b2 0x1b8c3d38573062e 0x1df40a7876b0dfa 0x80c3758c151576) (w 0x1b9c2de86a716ce 0x207c40588210496 0xc600c80270006 0x2084018822b1035))) (q (q (w 0x9e00180271016 0xc665484530309 0x7dc40d89f30bf1 0x15342a8876d0eba) (w 0x3dc5f08b8b0b9a 0x2ddc31987ed0342 0x2084146802f0ae6 0xc0b8881d103e)) (q (w 0x3c002880b004e 0x5bc477400f8032 0x2c844148077044e 0x80c5b386e717b2) (w 0x207c007824b182a 0x1b8c3d380191016 0x16f435386fd0dd6 0x2aec3be814f0ed6)))))) (q (q (q (q (q (w 0x9c0018821051a 0xce4498704801f 0x6f400c800502e2 0x1201ac00f004e) (w 0x9c0de80190066 0xc43734019801e 0x202c410881f0496 0xd40078003000a)) (q (w 0x264c139400f8032 0x1d64169863d180e 0x2d9c37e86e30f4e 0x202c2de86a70496) (w 0x24dc0fd88e68033 0x5bc40c869f18a6 0x1bf43d384e90142 0x92c5b38abb0efa))) (q (q (w 0x1d640ae85bd0d4e 0x2f459140278dc6 0x136426787851456 0x9c40d8c930a16) (w 0x1d6400c810f12ea 0x202c447874f0dc6 0x30dc50e81288033 0xc18b800905a6)) (q (w 0x43f6880b000a 0x22f43cf8bba8013 0x206c0968230804f 0x20745468009004e) (w 0x202c3f688270032 0x16f43538001001e 0xafc00180051042 0x19d404b88b88033)))) (q (q (q (w 0x1b242e58a3103a6 0x23bc0f78047007e 0x2174603803d1326 0x1e245b080c5017a) (w 0x45a582d30c7a 0x1bf437586e30f4e 0x2aec3be814f0f26 0xafc410824b16ce)) (q (w 0x202c00185bd0d4e 0xa34413881d099e 0x89c43140318032 0xce19e81fb0cc2) (w 0x1b1436982350d99 0xf0425b40358d82 0x19140f7871901f2 0x19ec2f485e711ba))) (q (q (w 0x1ebc13a813d1172 0x1b8c3d3837b0a32 0x1a9c5b3888f0e82 0x92c26780330b7a) (w 0xcfc008834c8073 0x223c3a085bd0dfa 0x1a7c5cc89da8023 0x564280816f07ba)) (q (w 0x21445c881b0a0a 0x1f8400881d30396 0xc401980350072 0x3c2bc881d099e) (w 0x1df437586e30f4e 0x1fb400c828d1576 0x92c5b388270002 0x16f435382bf1042))))) (q (q (q (q (w 0x42000c80b0006 0x8c450e87d109ae 0x2a3400480271036 0x202c41088270002) (w 0x142de86a7001e 0xafc00c828d0006 0x2d7419c8cae8003 0x262bb8b6503f2)) (q (w 0x1502008c5bd0dfa 0xf1c0b8805b0342 0x44058011062e 0x460018005001e) (w 0x4440c81710101 0x5c400d40119016 0x66008880b001e 0x640cf817116ed))) (q (q (w 0x3c0028011005e 0xa9446f40118002 0x16a40088009131a 0x16f437e800f0002) (w 0x2600180051016 0x1f0c2948a690519 0x80434f88dd0cea 0x21e4149804303f6)) (q (w 0x10ac59a82a7103a 0x178c2f389d90c2a 0x2d9c00a8bc513b6 0xa7c12585670aee) (w 0x1bac353877d0012 0x1b8c2de8abb0eb2 0x1418b880b1042 0x6000800f0006)))) (q (q (q (w 0x1667980038ffa 0x3841d084c51031 0x1fb414a811f032a 0x208c40e8ca7162e) (w 0xe2c0014009800a 0x30a004c009001f 0x10c4008c00516de 0x1d243f040098012)) (q (w 0x2440587ed162e 0x26002888f0d4a 0x56001838b0579 0x26001838b0011) (w 0x6cc3cf84490ab9 0x11240644019948e 0x643cf81150aba 0xb6c4104019805a))) (q (q (w 0x202c3f68b171036 0x329c08f401b8002 0xea400287ed103a 0x9e004828d103e) (w 0x265464784a118d9 0x9c018cc65037e 0x243fe8015037a 0xf7457d40278002)) (q (w 0x25e4557881b026a 0x1fb440e8b170a8e 0x1bca019c80b005e 0xd60b483370ace) (w 0xa3c0fb804f01ad 0x2c245f485f7169a 0x7e41078c830482 0x4ac40d8463006a))))))) (q (q (q (q (q (q (w 0x6f4662839f07e2 0x2284002834f005e 0xa340a787930c5a 0x9c00087fd1916) (w 0x2cc402e8633002a 0xca01ac0110012 0x14005803501c2 0x223c352862d0e5a)) (q (w 0x2d22019c0091046 0x2cc40de803301fa 0x5400087fd069e 0xbca019c0090c66) (w 0x414015833701ba 0x1ff40de8007042e 0x5cc2c940078002 0xcc41085770496))) (q (q (w 0x228464580070776 0x44013802f0c5a 0x18cc1a7880b1662 0x5400080090ffa) (w 0x96c0914007800a 0x26bc5d581f7125a 0x6342b8882516da 0xce00087fd037a)) (q (w 0x7e42c8859515c1 0x1dec37587871906 0x202c410824b0f02 0x2b24095800a806b) (w 0x30f448385671036 0x1ff401783bb006a 0x20844058b310002 0xac09840358012)))) (q (q (q (w 0x18c0198035020a 0x1c64581b7073e 0x18cc598834f000a 0x9c00087fd037a) (w 0x4400480151046 0x540de80110062 0x3c00080090ffa 0x305c0b28110800f)) (q (w 0x87c5c34009869e 0x278c2198a690e3a 0x51400488191886 0x384435872d0e82) (w 0x18b4447898b102a 0x207c00385490b7a 0x202c3fe881d162e 0x2c5c2e240098002))) (q (q (w 0xaf40028009143a 0x16d45384009800e 0x157455b8ba30023 0x129c57f4015800e) (w 0x1d6c0728145164a 0x223c14a898b102a 0x1f4458b881d1016 0x2ada013c0050012)) (q (w 0x11c44938bbb0022 0x10ac00a4011800e 0x1a9403c811f107e 0x38426283a1111e) (w 0xaf401380050a92 0x540088478802b 0xaf42a480e10982 0x2392008c027000a))))) (q (q (q (q (w 0x2400ac88f0d4a 0x1fb40088819000a 0x42409a81328013 0x1440e80071316) (w 0x6a008c2bd0012 0x4dc2bc8007001a 0x4400287fd103a 0x2415e80070002)) (q (w 0xe8443681b08023 0x2f7c26084bd01c2 0x28b42ae8a9f0856 0xaf40048011000a) (w 0x5440c401b800e 0x1400186650036 0x1c00482bd0b52 0x2794493801c8007))) (q (q (w 0x2415e80110006 0x206a001c7ed000e 0x2640e828d00ca 0x2f141538a830b01) (w 0x1c4108a310ad2 0x2ad434540119016 0x2400382bd050e 0x310c1ee842b0022)) (q (w 0x2cc440f89630752 0x1df4447872f0aea 0x1bac316885f1576 0xc03c828d0b7a) (w 0x156c0444005800a 0x158421884370a0a 0x6f40038023000a 0x163f68003051a)))) (q (q (q (w 0x1ff4319834f195d 0x1c00280010006 0xc0de8029057a 0x160038005057a) (w 0x2600380230fd9 0x74458f807f1549 0xac04840118896 0x206c4c180a90d16)) (q (w 0x208451883e3054e 0x1e44b183dd0022 0x1bac396885f19e6 0x207c1d485bd0c5a) (w 0x18c1cc880b051a 0x18cc1a780410896 0x1ff40de87051126 0x2400380050002))) (q (q (w 0x7da008c2bd0006 0x561a580a3047e 0x18cc00a80110fd9 0x2400287051126) (w 0xaf400181bd0ffa 0x600780070002 0xe40d8c0d0fa1 0x2002c3590001)) (q (w 0x98c000400784b2 0x3e43d80008013 0x2008c1630001 0x1412a401586de) (w 0x761c180008037 0x2013c8310001 0xdb40004029870e 0xc617180008057)))))) (q (q (q (q (q (w 0x2019cbc10001 0x326c00040359396 0xee00281528073 0x201ec28b0001) (w 0x3364000403f9816 0x12600286988083 0x2025cca10001 0x1416c400185d6)) (q (w 0x13e0028086809b 0x18a2002c00500e5 0x3b405b80b91742 0x2e84602862280a3) (w 0x16e52c883c80ab 0x1764038bb50ffd 0x209c3fe811d103d 0x1a94358881880bf))) (q (q (w 0x20c2b04063911e 0x19638281bd0862 0x208440d87270fc1 0x1a409c881a80d3) (w 0x1fb2034c7ed0fc2 0x19c40e406d819a 0x19e41087c11036 0x1ff2037c52f004d)) (q (w 0x2c5c5c587ed01f6 0x3dc05940719032 0x206441387fd099e 0x1be120806e80e7) (w 0x1ff403ac04f035d 0x170c14a8b17103e 0x1de44786a50fda 0x1d4299407f804e)))) (q (q (q (w 0x170c40f8b1700eb 0x2063fe888f0d4a 0x1c4416687390419 0x3cc07b88f10d3a) (w 0x166c126823900a2 0x2c4c3c7820317da 0x18b442f881f1042 0x2aec3c8877d0ffa)) (q (w 0x9c41180770fda 0x1f463d87d680ef 0x18b445086e710c6 0x6d400a407d8406) (w 0xb54166807d0482 0x80c61483250592 0x53c37b8575103e 0x9c3fe828d01ee))) (q (q (w 0x8da00ac8230fda 0x1ef42cd8325075e 0x2084589820317da 0x9c03ec0f7103e) (w 0x18b442f87fd051a 0x1ef2041c14f0dee 0x1fcc3fa82031706 0xa3401380150106)) (q (w 0x5603b88230ffa 0x7dc448866d0fb1 0x9c03c80748107 0x21e44786a50b86) (w 0x1d644786a500e9 0x226166833b063d 0x15a434d8aeb03dd 0x144079824d048a))))) (q (q (q (q (w 0x217c29986e700ea 0x80c04487930c5a 0x9c03c814f0dee 0x93434e88548117) (w 0x1b9c02880f3044e 0x53c3c9853310e2 0x18b442f82030b06 0x16c4208079011b)) (q (w 0x16e01386030116 0x1ddc3998b2708d5 0x122c1e685a30ee6 0xc742aa865d1286) (w 0x1b8c3ce81fb0636 0x1972045c0f30c7a 0xa64478833d044e 0x23e0458089052e))) (q (q (w 0x2bb40d7805101e6 0x1e7444786a50a66 0x1bdc31688a10dc6 0x18f441d814f0f26) (w 0x9c02d883d00f2 0x10c47740518c06 0x23844ed80130bd2 0xeb447840138dce)) (q (w 0x189404482d50026 0x232c1018aeb11f2 0x1fcc47a87f90fea 0x1bdc316885f00a2) (w 0x4e013814f0f26 0x1ea433c84050fc9 0x10e05f804d05f2 0x10c10280170f79)))) (q (q (q (w 0x1a9429981af00f6 0x1e4c31287a7111e 0x18b442f8059029e 0x201464f86e30f3a) (w 0x1545d08809180a 0x1e4c00988030fd2 0x54013807f029e 0x9c0438082802f)) (q (w 0x15d400a80170096 0x1362158a5a8087 0xa9c120894b0bc2 0x1463f988710dce) (w 0x1ecc08d86811031 0x2f7c6168b030f86 0x2dbc519894b0856 0x223c39780510c26))) (q (q (w 0x15d400a80170086 0xce43354051804e 0x53c37b80510646 0x1fcc0fb82030b6e) (w 0x15d4013804b0086 0x232021c015002e 0x180c03c80750ad2 0x198c2ca8b1280a3)) (q (w 0x38440c84c115ba 0x223c352853315da 0x1e4013862d10be 0x91400f4055804e) (w 0x7e43886e7044e 0x112c5ef811b1605 0x20642e385e30c36 0x2e0c5198421083e)))))))) (q (q (q (w 0xf14573801f16de 0x232c5f788f90b2a 0x1e4c02a87f30fea 0x18b40a7885f0efe) (w 0x195c30180270086 0x5e3fe8015002e 0x1b9c112826d0569 0x180c011809310e2)) (q (w 0xc94166801f80f2 0x1ff407b82030646 0x9c0a786f7051a 0x5600b8015103e) (w 0x1fb200bca050fe9 0x7d45fe4015802a 0x1145c0801a8087 0x195c02887ec8037))) (q (q (w 0x207c03f80770026 0x30a2009c7fd004e 0x80c0a786f7003e 0xa3417a8027103e) (w 0x1fb400a80130ffa 0x15d40378042803f 0x1f200ac01f002a 0x53c37b862d10be)) (w 0x5400987fd051a 0x7c4118017004e 0x9c00a881f051a 0xac0130ffa)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,124259243548786),(1,103371201042080603333910550),(2,1072090532207275337998464704534),(3,15772000427),(4,15771984011),(6,9187564045425673191538),(7,98415552807026),(8,14698127515),(9,1035927980457484320),(10,1035927980457803891),(12,38884604670466447118350084666912022662),(13,3910907925651341328390),(14,183),(16,1058472920454709362),(17,1085454381278830623),(18,1058472920454586482),(19,46),(20,159),(21,1466523),(22,123709756219537),(23,1761313),(24,136904365744242),(25,120960977617053),(26,129207314825355),(27,7932536850888888934426),(28,129206375235757),(29,3320540048901900681222),(30,1085496714423672977),(31,120960977551517),(32,129207784521867),(36,4206091864026900660242),(37,132506923581613),(38,183632469254158),(39,32040334496790677406572567),(41,1396214294466838550),(43,47834259308566),(46,8855419040161419673632),(47,103372308198039330738593823),(48,409845160357314579),(49,963870377963151374),(50,1013396785227636767),(51,1053965472737919007),(52,128657491476636),(53,8855446081554486657054),(54,1053962170176266327),(56,69521130654046724337033248),(57,1042420474522850584994792611871),(58,32040334496790677473714190),(64,71032878224375367162134559),(66,544988887333396560),(69,1349351633011147291466810020125894740254318610),(71,1267245035125492071165627571198974425592210589822099492553506596962310),(74,1121528813869957273),(76,9187564043225575637107),(77,886458763679773548573985464342),(79,1121523862712033394),(81,9187564043222757023858),(85,22655951782511281176564196945700335026439319658641),(86,542252195171911281187515260942),(89,15533140412437671641110),(101,121510666362994),(104,1058472913676345383),(108,100061396852759),(109,26296202859673312393682958),(113,391843407305375775),(117,614090803705735640322612805679),(119,104584702257691367991140371),(120,74960116183138948078551176),(127,225331384349017657608155389958),(131,1693419988063158360),(133,7139707791294703826635941063417879),(137,13024369633941440946190),(143,43985163116575),(147,1058472921126355058),(167,420),(173,819680972919529498),(192,11142482000992471924750),(196,1013430323420274833),(205,986350994248163351),(210,131956429504544),(215,1288047087694594062),(217,1040451924875903126),(223,86871888822305),(226,86871620321313),(227,123155503128607),(231,72846451641938078321229871),(239,2292152473086532611699218925740046),(291,1121528813869482065),(297,827030392740739663027035701279),(308,120410952900755),(322,1121528813870399535),(324,8523413684433464639535),(326,704545),(330,86864572973078),(335,75264524655623515695136815),(344,9187564045425672339503),(345,71032952232041246001872943),(385,9187577556224219463794),(512,1630361895557537869),(517,391843406298734606),(538,224307956056145),(539,132506252435616),(545,1585320400987529296),(547,3357699280767576850446),(572,120410953375858),(604,1540278906820018198),(622,1400660170740457503),(624,9187564043226314358899),(634,1585320401323032608),(665,17594266599438),(671,63473070155292609173970966),(676,25840670990358),(679,299610809315891467297868750874),(682,66528171720760),(696,129208120270962),(699,15705333875),(732,14020070494798304485403),(734,432),(736,15089648338520537948170),(751,990912328974418034),(790,424),(793,123155906756641),(796,124258908258418),(805,136905641074802),(807,9150643533480057020530),(822,136905372278937),(845,222652312666118),(846,224851335921670),(850,3514655),(872,216059672625224),(881,413),(885,3547439),(891,3449143),(893,16624574865262902214049809),(894,3547447),(898,86871888511009),(909,53332421574688),(910,224306009833544),(918,3481935),(919,3514703),(923,396364600662482975),(926,3449175),(928,3514711),(931,7932775542222855159822),(935,3514715),(948,8523391177982414659698),(949,3449191),(950,136901345615986),(958,3416427),(965,34155733468806181718056982),(969,3449203),(975,123709890977992),(976,1017933926738837618),(993,53332488618016),(997,10469777501),(1034,53331481591822),(1067,34155733486820580227538966),(1071,3481959),(1077,3547423),(1083,75264524655623512339390578),(1087,86743637538542289527496718),(1089,1504261105521393678),(1091,83566574952471),(1095,428),(1104,3481903),(1116,544988887400505424),(1121,1288055334098952214),(1126,69519949954279140380377110),(1129,14428987415),(1130,409845160357371918),(1131,3481969),(1179,120410952876146),(1182,1017933926604423282),(1197,1630365194696540234),(1201,12322888959833321889823),(1206,1657386792527921249),(1207,1117016966630621298),(1212,1288055334031802390),(1213,17594266632214),(1216,129206173646947),(1221,25840670990362),(1224,17044175241230),(1227,124259109585010),(1237,136904701657257),(1242,8671014676764995158130),(1244,136905574195431),(1252,9150643533480191475826),(1261,58830449360938),(1267,3210111812980367835146),(1273,1121520566727778418),(1283,62129588412464),(1288,8855495625552462184620),(1291,1666466567536140370),(1300,931039717331005828323848421448),(1306,9187537021627811831922),(1315,127008023060630),(1320,127008022667399),(1321,136903225057395),(1331,1085496717980950733),(1332,1837521980254511180),(1341,118207768879242),(1342,1657386792259026961),(1354,121510733349021),(1361,1058466323184050376),(1367,1504264404458881038),(1373,416),(1388,1504242962169978911),(1393,1058473471284396146),(1398,10551929453568162258958),(1405,8080637785666051260531),(1412,1062978718434410635),(1413,136904701190297),(1419,10603585551),(1422,116009685147786),(1423,9187537018878160076914),(1432,123155906789409),(1446,131957301944492),(1462,129207784546474),(1464,517963990832963606),(1466,12617969311018801094687),(1467,123155906691105),(1477,15436791879),(1485,12322934004627232448526),(1497,1085466478122467473),(1498,53332421509152),(1508,1657456613932228655),(1513,1121524415823773900),(1523,123709756276893),(1532,123709823385681),(1537,48384350765078),(1555,123705595469969),(1564,131951059410991),(1577,1842038771873669164),(1586,123705796829329),(1612,13208332681419566800943),(1619,16106922065),(1626,297137952068374072137322389544)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x206200bc09b0971 0x1524013401f8816 0x2d340048b088087 0xfb401c800b0a02) (w 0x4d452881b304d2 0x384073898b0fa2 0x2600f80270a66 0x69446a82530fc1)) (q (w 0x3dc40c88231036 0x223c299886b0e5e 0x1fb400980090b7a 0x3dc04c88188013) (w 0x6a00fc53301c2 0x1bac14b829904da 0x2d407b80f30116 0x209c4c582950b7a))) (q (q (w 0x180c2e18579004e 0x260098009003e 0x1fb200dc03d0129 0x1fb401380790012) (w 0x207400c881a8013 0x47c56c843907c6 0x2f2452884c50742 0x1cbc41088230fa2)) (q (w 0x9c3718787111e 0x1a945768819148e 0x14cc07080e7111e 0x9c03c80130012) (w 0x208431e808e8033 0x1b8c3ce86fd104e 0x3cc07685bd0dd6 0x6bc14f86030af2)))) (q (q (q (w 0x1a945768533004e 0x6403c8577111e 0x1fb400480270026 0xa1450b89b88013) (w 0x243fe401388c6 0x1524469811e8013 0x7400440198872 0xf8c28587468013)) (q (w 0x41c413401f9036 0x2bec057803a8073 0x47c1ee80470756 0x20740bd8439155e) (w 0x13a4146802f1662 0x294c3cf403b826a 0x1cbc01d85650ac2 0x6f40138991111e))) (q (q (w 0x116004828d01ee 0x188c2498435088d 0x1a6c34e87650ad6 0x51c3c980570756) (w 0x53c2318b710286 0x2c5c022881b1322 0x2414680f7004e 0x15e43fe88230b86)) (q (w 0x208c01d8978808b 0x223c39786a5162e 0xa343fe80f70077 0xfa023c0270012) (w 0x1f84291855f009a 0x2c5c41389790b72 0x1a9407b81bd004e 0x1b8c3d3888f0e5e))))) (q (q (q (q (w 0x1ff40238009051a 0x1cc40e403f808a 0x10bc4f34047805e 0x3bc0a3844700ae) (w 0x206c4bc84cb08c6 0x2c5c41388230166 0x1d3c3a086a501ee 0xbc01f814f111e)) (q (w 0x9c004828d0ffa 0x6240df403f808a 0x208401d8bc917ce 0x243718787037a) (w 0xa343fe80f7004e 0xa3201dc03f0012 0xec004803f00da 0x71c00d85768077))) (q (q (w 0x6f421b84e11662 0x6e0048023005e 0x1414368842d1171 0x117c2d184ff0eea) (w 0xe41e2833d08b6 0x133c39b855516ea 0x6c4138437103a 0x26443a0879d026a)) (q (w 0x9c58b888f0dc6 0x2414680f7037a 0x4a00dc6030af2 0x4e146814f0f26) (w 0x209c0238c270005 0x4e43a087e10026 0x206c4c8888f029e 0x3dc0138023162e)))) (q (q (q (w 0x1ff401d801b051a 0x56c00440038012 0xc00a8135004e 0x5a001c7ed003a) (w 0xa400140098752 0x2c7c2d78aa28007 0x1fb2009c9ab0566 0x39c02140158086)) (q (w 0x18cc3e887fd0fda 0x1ff444380428037 0x1c1463281c48047 0x6c0018023037a) (w 0x6e014801d0fda 0x26d2011c05d1001 0x28440fb83990b62 0x1e2b88031000e))) (q (q (w 0xda018c0050b79 0x240134039809e 0xee40a810a8013 0xc60018031004d) (w 0x7401389f30025 0x3a009c0030ae2 0x11e43d08025006a 0x265a007c0030ae2)) (q (w 0x52015c93d0056 0x3c40c87ed01b2 0x299c0e7839e802b 0xc2b8802b004e) (w 0x5600e8014807f 0x11e449b803514f5 0x215a01ac0030036 0x1bdc00b40458f96)))))) (q (q (q (q (q (w 0x1435c87430ee2 0x2c5c40f8b8b15da 0x206407b8003004e 0x543f68035000b) (w 0x10200ac01d0ffa 0xfc458f404787e6 0x4585839f0016 0x15c400d8a35004a)) (q (w 0x2f4c159404d8006 0x9c00389ab16da 0x15c4181864b009a 0x9a003c0150006) (w 0x207441180198032 0x14011404d80d6 0x1c00a806b009a 0x207c07b8030800b))) (q (q (w 0x51c2e040078ffa 0x184299843f14d2 0x3dc5da871b12f6 0x1ff440e88231036) (w 0x3dc267878a8047 0x1fb401380191032 0x207441188270ffa 0xe40184005800a)) (q (w 0x7400240199032 0xe658b8074800b 0x207a006c0030019 0x10a01cc7fd0072) (w 0xe2021c81901ee 0x170c00a8005001a 0x1c00c400d804e 0x1ff440e881f1036)))) (q (q (q (w 0x343f64007804e 0x7e426e8324801b 0x7dc16485ad15c6 0x104327863907ba) (w 0xa2400583a10976 0x84012800101c2 0xc2b8804b004e 0x407188188003)) (q (w 0x1ff40068005004e 0x170c01c80268003 0x743f68001000b 0xc00981268003) (w 0x29f2002c001000a 0x1f0461c818101a2 0xb44118003004e 0x1aec46b88a10036))) (q (q (w 0x1ff407b8b171186 0xfc0078819004e 0x2fc024400b8002 0x1bec43f833b0552) (w 0x3dc57680db119a 0xb440c80710f82 0x6c0018b17006a 0x80c00288270002)) (q (w 0x9c3fe800b103e 0x140938080800b 0x1fb401380010006 0x2c5c0ef4001803a) (w 0x206c40e828d194e 0x9c4118013000b 0x9c15880010ffa 0x2c74078400b8006))))) (q (q (q (q (w 0x11c01580ab1392 0x3ac2b8801b0022 0x208c0028003004e 0x1c1401781bd004e) (w 0x2c00187fd16ee 0xeac07f40058002 0x1cdc601842d0866 0x133c07b854f010a)) (q (w 0xfc006c81b051a 0x1ff40058827000a 0x5a002c81d0002 0x1cac37e873d0ed6) (w 0x2c5c5c58b9b0e62 0x2074146802f004e 0x1414680f7103e 0x7da005c0010ffa))) (q (q (w 0x6c001866d0eda 0x1c140058823007a 0x2e0008b770006 0x326412083dd1301) (w 0x1cb442f829912c6 0x2c5c3a1873f0dd6 0x1ff4101828d00be 0x207c00580270002)) (q (w 0x1943f6881d000a 0x1fb40008003003a 0x2c5c07b80ac8003 0x9c0018045194e) (w 0x91c3e140059046 0x1600180050f96 0x4400187690bbd 0x206407b82948017)))) (q (q (q (w 0x9c40e80050016 0xc0cd8030800b 0x2eca002c005103e 0x16a404f88770146) (w 0x1ff2005c01b0006 0x44c27a4005800a 0x3e0138ca7162e 0x142c00780231031)) (q (w 0x14013881d1036 0x3c0058066801f 0x7a007c001000a 0xdc01881ab01c2) (w 0x2074003881b103e 0x1ff40218005001e 0xec14a40058fda 0x206c3718759162e))) (q (q (w 0xc0cd8294800f 0x66c2a4400f804e 0x4e3fe80270006 0x9c40e8007104d) (w 0x1fb43fe8013000a 0x89c65a4005803a 0x281c557811f0886 0xa3458b8ca712da)) (q (w 0x1b8c3c38759103a 0x208400588230bca 0x18b4396865716ee 0x1e0008027000a) (w 0x3dc0038009103d 0x53c3b5873d0dee 0x1fb4002828d0ffa 0x1c743228a28800f))))))) (q (q (q (w 0x10041228c530ef2 0x25bc2b389db12b6 0xc01385790a7e 0x14a004c6e30f3a) (w 0x15cc40f86390406 0xf7445c83bf0012 0x140c2828525152a 0x133c5ba845b0066)) (q (w 0x1c4138821103a 0x1bdc55d877d01ee 0x4013814f0e7a 0x1c14008828d0ffa) (w 0x207400680050006 0x143fe8007104e 0x1ff2002c01d0fda 0x79c5fc4007801e))) (q (q (w 0x2c5c06580691106 0x206c002801b0006 0x4410862d0e5a 0x2c5c0314001804e) (w 0x1fb400380270002 0x1fb4002800300ca 0x29003a 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h39 h55 h59 h61 h95 h96 h97 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,Z934,(R u34 Z1917 34),(R (R Z2805 u114 114) u126 126)⟩,⟨Z332,(R u82 Z1114 82),(R Z2111 u97 97),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z543,(R u18 Z1306 18),(R (R Z2326 u111 111) u125 125),Z3585⟩,⟨Z694,(R (R Z1548 u96 96) u126 126),(R (R Z2615 u55 55) u59 59),Z3809⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4074 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u39 Z1971 39),Z2932⟩,⟨Z398,Z1161,(R u98 Z2160 98),Z3333⟩,⟨Z590,(R (R Z1364 u31 31) u59 59),Z2357,Z3661⟩,⟨Z723,Z1746,Z2665,Z3864⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4160,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z2026,(R u62 Z2971 62)⟩,⟨(R u65 Z437 65),Z1224,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3469⟩,⟨Z630,Z1410,(R u63 (R u39 Z2396 39) 63),Z3722⟩,⟨Z779,(R u34 Z1800 34),(R Z2699 u114 114),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨Z287,Z1065,Z2070,(R Z3096 u59 59)⟩,⟨Z512,Z1267,Z2241,Z3524⟩,⟨Z653,(R (R Z1469 u31 31) u61 61),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3765⟩,⟨Z810,(R u39 Z1855 39),(R (R Z2752 u119 119) u125 125),(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z940 u17 17),(R u98 Z1936 98),(R Z2881 u55 55)⟩,⟨(R Z348 u103 103),(R u82 Z1121 82),Z2117,(R u63 Z3269 63)⟩,⟨Z548,(R u82 Z1323 82),Z2331,Z3594⟩,⟨Z704,(R u127 (R u95 Z1597 95) 127),Z2623,Z3827⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4115,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R (R u39 Z1984 39) u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨Z403,Z1185,Z2170,Z3341⟩,⟨Z603,Z1369,Z2368,Z3682⟩,⟨Z729,(R u39 Z1763 39),Z2678,Z3874⟩⟩,⟨⟨(R u65 Z225 65),Z1037,Z2052,(R Z2989 u50 50)⟩,⟨(R u65 Z447 65),Z1235,Z2224,Z3473⟩,⟨Z634,Z1423,(R u63 (R u39 Z2402 39) 63),Z3735⟩,⟨Z786,(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3916⟩⟩,⟨⟨(R u39 Z309 39),(R Z1072 u81 81),Z2083,(R (R Z3121 u108 108) u123 123)⟩,⟨Z519,Z1277,Z2276,Z3542⟩,⟨Z658,(R u95 Z1474 95),Z2499,Z3786⟩,⟨Z818,Z1872,(R u62 Z2762 62),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4059,(R u1 Z100 1),(R u1 Z100 1)⟩,Z953,(R u98 Z1943 98),Z2904⟩,⟨(R Z352 u103 103),Z1141,(R u34 Z2128 34),Z3318⟩,⟨Z557,(R u82 Z1331 82),(R u62 Z2337 62),Z3620⟩,⟨Z715,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨Z184,Z4131,Z184,Z184⟩,(R u82 Z1000 82),(R u39 Z2015 39),Z2958⟩,⟨(R u1 Z408 1),Z1198,Z2185,Z3456⟩,⟨(R Z616 u108 108),(R u95 Z1379 95),(R Z2379 u126 126),Z3688⟩,⟨(R Z749 u31 31),(R Z1770 u33 33),Z2682,Z3882⟩⟩,⟨⟨(R u65 Z232 65),(R Z1044 u17 17),Z2056,Z3007⟩,⟨Z455,Z1247,Z2230,Z3493⟩,⟨Z640,Z1436,Z2453,Z3741⟩,⟨Z795,(R u98 Z1828 98),Z2733,(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u39 Z316 39),(R u18 Z1083 18),Z2091,(R u62 Z3195 62)⟩,⟨Z528,(R Z1285 u81 81),(R Z2297 u61 61),Z3553⟩,⟨Z664,Z1500,Z2525,Z3792⟩,⟨(R u82 Z906 82),Z1888,(R Z2776 u50 50),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z4068 u32 32) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z964 u81 81),Z1955,(R (R Z2910 u119 119) u128 128)⟩,⟨Z382,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3324⟩,⟨Z569,Z1344,(R u62 Z2345 62),Z3637⟩,⟨Z719,(R u98 Z1735 98),Z2653,Z3848⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4139,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),(R u39 Z2019 39),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1212,(R Z2196 u59 59),Z3463⟩,⟨Z622,Z1394,(R u63 Z2388 63),Z3706⟩,⟨(R u95 Z764 95),Z1792,Z2692,Z3886⟩⟩,⟨⟨(R u65 Z239 65),Z1058,(R Z2060 u103 103),Z3085⟩,⟨Z498,(R Z1256 u17 17),Z2235,Z3500⟩,⟨Z648,Z1447,Z2460,Z3758⟩,⟨Z804,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3934⟩⟩,⟨⟨(R u39 Z320 39),(R u82 Z1103 82),Z2102,(R u62 (R Z3199 u61 61) 62)⟩,⟨Z532,(R u18 Z1293 18),Z2307,Z3577⟩,⟨Z670,(R u62 Z1509 62),Z2594,Z3800⟩,⟨Z917,(R (R Z1901 u97 97) u103 103),Z2795,Z3979⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4044,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z935,(R u34 Z1918 34),Z2859⟩,⟨Z334,(R u82 Z1115 82),(R Z2112 u97 97),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z545,(R u82 Z1316 82),(R (R Z2328 u111 111) u125 125),Z3589⟩,⟨Z695,(R u127 (R u95 Z1592 95) 127),(R (R Z2616 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4075 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R (R u39 Z1979 39) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨Z400,(R u95 Z1166 95),(R u98 Z2161 98),Z3335⟩,⟨Z593,(R (R Z1366 u31 31) u59 59),Z2359,Z3665⟩,⟨Z724,(R u39 Z1751 39),(R Z2670 u50 50),Z3866⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4163,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1025,Z2028,(R u62 Z2972 62)⟩,⟨(R u65 Z441 65),Z1227,(R (R Z2220 u108 108) u123 123),Z3470⟩,⟨Z631,Z1414,(R u63 Z2398 63),Z3724⟩,⟨Z781,(R u34 Z1801 34),Z2700,Z3908⟩⟩,⟨⟨Z288,Z1069,Z2076,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z513,Z1268,Z2242,Z3536⟩,⟨Z654,(R (R Z1470 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3771⟩,⟨Z812,(R u39 Z1866 39),Z2753,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z4050 u32 32) u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z941 u17 17),(R u98 Z1937 98),(R Z2883 u55 55)⟩,⟨(R Z349 u103 103),Z1126,(R u34 Z2119 34),(R u63 Z3270 63)⟩,⟨Z551,(R u82 Z1325 82),(R u62 Z2332 62),Z3595⟩,⟨Z706,(R u127 (R u95 Z1598 95) 127),Z2630,Z3829⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,(R u82 Z997 82),Z2011,Z2946⟩,⟨Z404,Z1186,Z2172,Z3439⟩,⟨Z612,Z1370,Z2370,Z3683⟩,⟨Z735,(R u39 Z1764 39),Z2679,Z3875⟩⟩,⟨⟨(R u65 Z226 65),Z1038,Z2053,Z2994⟩,⟨(R u65 Z449 65),Z1236,Z2226,Z3488⟩,⟨Z637,Z1424,Z2435,Z3737⟩,⟨Z788,(R u34 Z1812 34),(R (R Z2724 u55 55) u61 61),Z3918⟩⟩,⟨⟨(R u39 Z310 39),Z1076,(R Z2086 u33 33),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z522,Z1280,Z2281,Z3543⟩,⟨Z659,(R u95 Z1484 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3787⟩,⟨Z821,(R Z1877 u33 33),(R u62 Z2767 62),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4060,(R u1 Z101 1),(R u1 Z101 1)⟩,Z961,(R u98 Z1944 98),(R (R Z2906 u119 119) u128 128)⟩,⟨Z353,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3319⟩,⟨Z558,(R u82 Z1332 82),(R u62 Z2339 62),Z3632⟩,⟨Z716,(R u34 Z1720 34),(R (R Z2646 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨Z185,Z4135,Z185,Z185⟩,(R u82 Z1007 82),(R u39 Z2016 39),(R (R Z2959 u123 123) u125 125)⟩,⟨(R u1 Z411 1),(R Z1203 u32 32),(R Z2191 u59 59),Z3458⟩,⟨(R Z617 u108 108),Z1381,(R Z2380 u126 126),Z3697⟩,⟨(R Z750 u31 31),Z1780,Z2683,Z3883⟩⟩,⟨⟨(R u65 Z233 65),(R Z1046 u17 17),Z2057,(R (R Z3016 u114 114) u126 126)⟩,⟨Z486,Z1248,Z2231,Z3495⟩,⟨Z643,Z1440,Z2456,Z3745⟩,⟨(R Z798 u32 32),(R u98 Z1829 98),Z2736,Z3929⟩⟩,⟨⟨Z317,(R u18 Z1087 18),Z2093,(R u62 Z3196 62)⟩,⟨Z529,(R Z1286 u81 81),(R Z2299 u61 61),Z3559⟩,⟨Z665,Z1506,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3793⟩,⟨(R u82 Z907 82),Z1898,Z2782,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z4069 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z966 u81 81),(R u39 Z1959 39),(R Z2911 u128 128)⟩,⟨Z385,Z1156,(R u98 Z2148 98),Z3325⟩,⟨Z571,Z1349,(R u62 Z2348 62),Z3639⟩,⟨Z720,(R u98 Z1736 98),Z2654,Z3854⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,(R u82 Z1011 82),(R u39 Z2020 39),Z2965⟩,⟨(R u1 Z423 1),Z1214,Z2211,Z3464⟩,⟨Z624,Z1398,(R u63 (R u39 Z2390 39) 63),Z3718⟩,⟨(R Z772 u111 111),(R (R Z1794 u97 97) u103 103),Z2693,Z3896⟩⟩,⟨⟨Z244,Z1059,Z2064,(R Z3092 u59 59)⟩,⟨Z504,(R Z1259 u17 17),Z2236,Z3505⟩,⟨Z650,Z1453,Z2476,Z3762⟩,⟨Z805,(R Z1850 u108 108),(R Z2749 u119 119),Z3938⟩⟩,⟨⟨Z328,(R u82 Z1107 82),Z2103,(R u62 (R Z3200 u61 61) 62)⟩,⟨Z539,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3578⟩,⟨Z671,(R u62 Z1510 62),Z2597,Z3801⟩,⟨Z922,(R u34 Z1906 34),(R (R Z2800 u114 114) u126 126),(R (R Z4019 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,(R u34 Z1922 34),Z2872⟩,⟨Z340,(R u82 Z1119 82),(R Z2114 u97 97),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z546,(R u82 Z1319 82),Z2329,Z3591⟩,⟨Z701,(R u127 (R u95 Z1594 95) 127),(R (R Z2619 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4076 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R (R u39 Z1982 39) u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨Z401,(R Z1178 u119 119),(R u98 Z2163 98),Z3337⟩,⟨Z594,(R (R Z1367 u31 31) u59 59),Z2362,Z3670⟩,⟨Z725,(R u39 Z1752 39),(R Z2671 u50 50),Z3868⟩⟩,⟨⟨(R u1 Z211 1),Z1027,Z2031,(R u62 Z2977 62)⟩,⟨(R u65 Z443 65),(R Z1229 u96 96),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3471⟩,⟨Z632,(R Z1415 u32 32),(R u63 (R u39 Z2399 39) 63),Z3725⟩,⟨Z782,(R u34 Z1802 34),Z2710,Z3909⟩⟩,⟨⟨Z300,(R Z1070 u81 81),Z2077,(R (R Z3119 u123 123) u128 128)⟩,⟨Z517,Z1271,Z2243,Z3539⟩,⟨Z656,(R (R Z1471 u31 31) u61 61),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3773⟩,⟨Z814,(R u39 Z1867 39),(R u62 Z2755 62),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z4055,Z88,Z88⟩,Z950,(R u98 Z1938 98),(R Z2884 u55 55)⟩,⟨(R Z350 u103 103),Z1129,(R u34 Z2122 34),(R u63 Z3272 63)⟩,⟨Z554,(R u82 Z1328 82),Z2333,Z3596⟩,⟨Z712,(R u127 (R u95 Z1599 95) 127),(R (R Z2641 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨Z175,Z4127,Z175,Z175⟩,(R u82 Z998 82),(R u39 Z2013 39),Z2947⟩,⟨Z405,Z1189,Z2174,Z3445⟩,⟨(R Z613 u108 108),(R u95 Z1372 95),(R Z2376 u126 126),Z3684⟩,⟨(R Z747 u31 31),(R u39 Z1765 39),Z2680,Z3880⟩⟩,⟨⟨(R u65 Z227 65),Z1039,Z2054,Z2995⟩,⟨(R u65 Z450 65),Z1239,Z2228,Z3489⟩,⟨Z638,Z1428,Z2448,Z3738⟩,⟨Z790,(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3919⟩⟩,⟨⟨Z314,(R u18 Z1077 18),(R Z2088 u33 33),(R (R Z3123 u108 108) u128 128)⟩,⟨Z524,(R Z1282 u81 81),Z2283,Z3546⟩,⟨Z660,(R u95 Z1485 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3789⟩,⟨(R Z824 u96 96),Z1886,(R u62 Z2768 62),(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4061,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128)⟩,⟨Z362,(R (R Z1153 u31 31) u55 55),(R u34 Z2134 34),Z3321⟩,⟨Z559,(R u82 Z1334 82),(R u62 Z2341 62),Z3633⟩,⟨Z717,(R u34 Z1723 34),Z2647,Z3840⟩⟩,⟨⟨⟨Z186,Z4136,Z186,Z186⟩,(R u82 Z1008 82),(R u39 Z2017 39),(R (R Z2960 u123 123) u125 125)⟩,⟨(R u1 Z417 1),(R Z1208 u32 32),(R Z2193 u59 59),Z3460⟩,⟨Z618,(R u95 Z1384 95),(R Z2381 u126 126),Z3703⟩,⟨(R u95 Z753 95),Z1781,Z2690,Z3884⟩⟩,⟨⟨(R u65 Z237 65),(R Z1048 u17 17),(R Z2058 u103 103),(R (R Z3017 u114 114) u126 126)⟩,⟨Z489,Z1251,Z2232,Z3496⟩,⟨Z645,(R Z1441 u96 96),Z2458,Z3749⟩,⟨(R Z802 u32 32),(R u98 Z1837 98),Z2745,Z3930⟩⟩,⟨⟨(R u39 Z318 39),(R u18 Z1089 18),Z2094,(R u62 Z3197 62)⟩,⟨Z530,Z1288,(R Z2300 u61 61),Z3560⟩,⟨Z667,(R u62 Z1507 62),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3794⟩,⟨(R u82 Z910 82),(R (R Z1899 u97 97) u103 103),Z2783,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z4070 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z967 u81 81),(R u39 Z1962 39),Z2912⟩,⟨Z391,(R u95 Z1157 95),(R u98 Z2151 98),Z3327⟩,⟨Z575,Z1355,Z2351,Z3641⟩,⟨Z721,(R u98 Z1739 98),Z2655,Z3858⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1012 82),(R u39 Z2021 39),(R u62 Z2966 62)⟩,⟨(R u1 Z424 1),Z1215,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3465⟩,⟨Z626,Z1403,(R u63 Z2392 63),Z3719⟩,⟨Z777,(R (R Z1795 u97 97) u103 103),(R Z2696 u114 114),Z3897⟩⟩,⟨⟨Z275,Z1063,Z2065,(R Z3093 u59 59)⟩,⟨(R Z509 u66 66),(R Z1260 u17 17),Z2239,Z3506⟩,⟨Z651,Z1455,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3763⟩,⟨Z807,Z1852,(R (R Z2750 u119 119) u125 125),Z3940⟩⟩,⟨⟨Z329,(R u82 Z1109 82),Z2106,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z541,(R u18 Z1299 18),(R Z2324 u111 111),Z3579⟩,⟨Z674,Z1532,Z2598,Z3803⟩,⟨Z924,(R u34 Z1910 34),(R (R Z2801 u114 114) u126 126),(R (R Z4035 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,(R u98 Z1932 98),(R Z2880 u55 55)⟩,⟨Z343,(R u82 Z1120 82),(R Z2115 u97 97),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z547,(R u82 Z1322 82),Z2330,Z3593⟩,⟨Z702,(R u127 (R u95 Z1595 95) 127),(R (R Z2620 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4077 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R (R u39 Z1983 39) u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨Z402,Z1182,(R Z2166 u108 108),Z3339⟩,⟨Z597,(R u95 Z1368 95),Z2364,Z3680⟩,⟨Z726,Z1754,(R Z2673 u50 50),Z3873⟩⟩,⟨⟨(R u1 Z212 1),Z1032,Z2051,(R u62 Z2978 62)⟩,⟨(R u65 Z446 65),(R Z1230 u96 96),(R (R Z2222 u111 111) u123 123),Z3472⟩,⟨Z633,(R Z1420 u32 32),(R u63 Z2401 63),Z3733⟩,⟨Z784,(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3914⟩⟩,⟨⟨(R u39 Z307 39),(R Z1071 u81 81),Z2080,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z518,Z1274,Z2249,Z3540⟩,⟨Z657,(R (R Z1473 u31 31) u61 61),Z2488,Z3774⟩,⟨Z816,(R u39 Z1868 39),(R u62 Z2761 62),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4056,(R u1 Z99 1),(R u1 Z99 1)⟩,Z952,(R u98 Z1942 98),Z2897⟩,⟨(R Z351 u103 103),Z1130,(R u34 Z2125 34),Z3317⟩,⟨Z556,(R u82 Z1329 82),(R u62 Z2335 62),Z3613⟩,⟨Z713,(R (R u95 Z1600 95) u96 96),(R (R Z2642 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨Z176,Z4129,Z176,Z176⟩,(R u82 Z999 82),(R u39 Z2014 39),Z2948⟩,⟨Z406,Z1192,Z2179,Z3446⟩,⟨(R Z614 u108 108),(R u95 Z1378 95),(R Z2378 u126 126),Z3686⟩,⟨(R Z748 u31 31),Z1766,Z2681,Z3881⟩⟩,⟨⟨(R u65 Z231 65),Z1043,Z2055,Z3001⟩,⟨(R u65 Z452 65),Z1242,Z2229,Z3491⟩,⟨Z639,Z1430,Z2450,Z3739⟩,⟨Z792,(R u98 Z1826 98),Z2732,Z3924⟩⟩,⟨⟨(R u39 Z315 39),(R u18 Z1081 18),(R Z2089 u33 33),(R u62 Z3194 62)⟩,⟨Z525,(R Z1283 u81 81),Z2285,Z3547⟩,⟨Z663,(R Z1498 u125 125),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3791⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1887,(R u62 Z2773 62),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4063,(R u1 Z103 1),(R u1 Z103 1)⟩,Z963,(R u98 Z1949 98),(R (R Z2909 u119 119) u128 128)⟩,⟨Z373,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3323⟩,⟨Z565,Z1341,(R u62 Z2343 62),Z3635⟩,⟨Z718,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2652,Z3847⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4137,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R u39 Z2018 39),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z420 1),Z1211,(R Z2195 u59 59),Z3462⟩,⟨Z621,(R Z1391 u123 123),(R u63 Z2385 63),Z3704⟩,⟨(R u95 Z756 95),Z1782,Z2691,Z3885⟩⟩,⟨⟨(R u65 Z238 65),Z1057,(R Z2059 u103 103),Z3071⟩,⟨Z497,Z1254,Z2233,Z3498⟩,⟨Z646,(R Z1442 u96 96),Z2459,Z3756⟩,⟨(R Z803 u32 32),(R u98 Z1838 98),(R (R Z2747 u119 119) u125 125),Z3931⟩⟩,⟨⟨(R u39 Z319 39),(R u18 Z1094 18),Z2096,(R u62 (R Z3198 u61 61) 62)⟩,⟨Z531,(R u18 Z1290 18),(R Z2302 u61 61),Z3575⟩,⟨Z668,Z1508,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3799⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1900 u97 97) u103 103),Z2789,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),(R (R Z4073 u32 32) u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u39 Z1965 39),Z2922⟩,⟨Z392,(R u95 Z1160 95),(R u98 Z2152 98),Z3328⟩,⟨Z588,(R (R Z1363 u31 31) u59 59),Z2356,Z3651⟩,⟨Z722,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2656,Z3861⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4158,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,Z2025,Z2968⟩,⟨(R u1 Z426 1),Z1218,(R (R Z2218 u108 108) u111 111),Z3467⟩,⟨Z628,Z1404,(R u63 Z2394 63),Z3721⟩,⟨Z778,Z1799,(R Z2697 u114 114),Z3902⟩⟩,⟨⟨Z276,Z1064,Z2067,(R Z3094 u59 59)⟩,⟨(R Z510 u66 66),Z1265,Z2240,Z3521⟩,⟨Z652,Z1464,(R (R Z2483 u108 108) u111 111),Z3764⟩,⟨Z808,(R u39 Z1854 39),(R Z2751 u125 125),Z3945⟩⟩,⟨⟨Z331,(R u82 Z1113 82),Z2109,(R u63 Z3235 63)⟩,⟨Z542,(R u18 Z1303 18),(R (R Z2325 u111 111) u125 125),Z3582⟩,⟨Z675,Z1534,Z2604,Z3806⟩,⟨Z926,(R u34 Z1916 34),(R (R Z2804 u114 114) u126 126),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
