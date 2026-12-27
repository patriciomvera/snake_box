import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2404528 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 139103053766861) (lf 141838208024582) (lf 141838208024582)) (node (lf 981886983751221386) (lf 1958111) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 97318524526737) (lf 105564793733166) (lf 97318524526737) (lf 97318524526737)) (lf 14228750536)) (node (node (lf 10403045515) (lf 16040878251) (lf 10403045515) (lf 10403045515)) (node (lf 105563922071704) (lf 3408175) (lf 105563922071704) (lf 105563922071704)) (lf 1532083) (lf 14027432139)) (node (node (lf 7674638256168252850316) (lf 1974511) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1044931881915957384) (lf 3359067) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 103366643826842) (lf 7852466261)) (node (node (lf 1237139) (lf 204517015191604) (lf 1237139) (lf 1237139)) (node (lf 12684992653) (lf 3416479) (lf 12684992653) (lf 12684992653)) (lf 139101174472861) (lf 5973385241))) (node (node (node (lf 1543626759) (lf 995415378645057692) (lf 1543626759) (lf 1543626759)) (node (lf 121506572181645) (lf 3326211) (lf 121506572181645) (lf 121506572181645)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (lf 15638012103)) (node (node (lf 13624369291) (lf 129757540335786) (lf 13624369291) (lf 13624369291)) (node (lf 1482921) (lf 3359035) (lf 1482921) (lf 1482921)) (lf 12148170901) (lf 14832771277)) (node (node (lf 12013707411) (lf 1657386792259289136) (lf 12013707411) (lf 12013707411)) (node (lf 11611234443) (lf 3408225) (lf 11611234443) (lf 11611234443)) (lf 68723839311931) (lf 16443449557)) (node (node (lf 119307817394327) (lf 16980549813) (lf 119307817394327) (lf 119307817394327)) (node (lf 26941189349391) (lf 105562780467216) (lf 26941189349391) (lf 26941189349391)) (lf 9298023808193998979228) (lf 1794139))) (node (node (node (lf 11208417415) (lf 6241853521) (lf 11208417415) (lf 11208417415)) (node (lf 19193348118) (lf 3244301) (lf 19193348118) (lf 19193348118)) (node (lf 132504104607913) (lf 131954281152576) (lf 132504104607913) (lf 132504104607913)) (lf 15638143177)) (node (node (lf 1171471) (lf 16980517101) (lf 1171471) (lf 1171471)) (node (lf 11745435815) (lf 3350935) (lf 11745435815) (lf 11745435815)) (lf 1458326) (lf 1712209)) (node (node (lf 14161436819) (lf 1085498367650955440) (lf 14161436819) (lf 14161436819)) (node (lf 837765199746654346) (lf 3309933) (lf 837765199746654346) (lf 837765199746654346)) (lf 106115557187741) (lf 14564352151)) (node (node (lf 3959660571) (lf 1711436585663037532) (lf 3959660571) (lf 3959660571)) (node (lf 1071953480082866318) (lf 102264782405656) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 12953551024) (lf 999920078253867210))) (node (node (node (lf 900812294652502150) (lf 1908841) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 106113677893785) (lf 3408159) (lf 106113677893785) (lf 106113677893785)) (node (lf 1466419) (lf 138553095848026) (lf 1466419) (lf 1466419)) (lf 119860459298954)) (node (node (lf 1187857) (lf 16980484269) (lf 1187857) (lf 1187857)) (node (lf 11879653543) (lf 3547567) (lf 11879653543) (lf 11879653543)) (lf 1414163272302936090) (lf 1728595)) (node (node (lf 1677910035) (lf 16376414418) (lf 1677910035) (lf 1677910035)) (node (lf 11611234445) (lf 3252619) (lf 11611234445) (lf 11611234445)) (lf 106115557138589) (lf 122060287918230)) (node (node (lf 120407060603019) (lf 139104597410012) (lf 120407060603019) (lf 120407060603019)) (node (lf 62126769446959) (lf 1277980) (lf 62126769446959) (lf 62126769446959)) (lf 178126521466952) (lf 8389369947)))) (node (node (node (node (lf 1138823) (lf 139103053717661) (lf 1138823) (lf 1138823)) (node (lf 10478164998020038606868) (lf 1949918) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 132503030849709) (lf 1425454) (lf 132503030849709) (lf 132503030849709)) (lf 13423403142)) (node (node (lf 11476787339) (lf 130857723248842) (lf 11476787339) (lf 11476787339)) (node (lf 105563922038928) (lf 3457327) (lf 105563922038928) (lf 105563922038928)) (lf 1466515) (lf 14832738507)) (node (node (lf 7674638256168252833928) (lf 16175194287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1400875) (lf 3391835) (lf 1400875) (lf 1400875)) (lf 103366643761306) (lf 7852433429)) (node (node (lf 1237127) (lf 2072821) (lf 1237127) (lf 1237127)) (node (lf 15906349229) (lf 3539325) (lf 15906349229) (lf 15906349229)) (lf 139100905906333) (lf 1777877))) (node (node (node (lf 9597689991) (lf 1135028616763703452) (lf 9597689991) (lf 9597689991)) (node (lf 8117288054694580748428) (lf 3514795) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106114751766673) (lf 131953878499386) (lf 106114751766673) (lf 106114751766673)) (lf 14564335817)) (node (node (lf 13624500363) (lf 130857051963562) (lf 13624500363) (lf 13624500363)) (node (lf 1482925) (lf 3391803) (lf 1482925) (lf 1482925)) (lf 16443154611) (lf 15906513101)) (node (node (lf 10403111059) (lf 1085498367919587536) (lf 10403111059) (lf 10403111059)) (node (lf 12550791339) (lf 3490145) (lf 12550791339) (lf 12550791339)) (lf 68723570860061) (lf 16443482325)) (node (node (lf 972865490711134356) (lf 1999080) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1360113478899417102) (lf 1179664) (lf 1360113478899417102) (lf 1360113478899417102)) (lf 1581121) (lf 1558296054712647706))) (node (node (node (lf 13355901063) (lf 23623073880) (lf 13355901063) (lf 13355901063)) (node (lf 19193348110) (lf 3490077) (lf 19193348110) (lf 19193348110)) (node (lf 132504104607889) (lf 1785946) (lf 132504104607889) (lf 132504104607889)) (lf 15638012041)) (node (node (lf 3154255887) (lf 16175177933) (lf 3154255887) (lf 3154255887)) (node (lf 11342766215) (lf 3375425) (lf 11342766215) (lf 11342766215)) (lf 1360022) (lf 7583965261)) (node (node (lf 954862087250813074) (lf 16443531475) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7315234829) (lf 3482023) (lf 7315234829) (lf 7315234829)) (lf 139101174472891) (lf 14967054487)) (node (node (lf 6107144219) (lf 1711436585662906428) (lf 6107144219) (lf 6107144219)) (node (lf 1071953480082833550) (lf 1245208) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 12953551008) (lf 999920078253867162))) (node (node (node (lf 1006739467) (lf 16175145129) (lf 1006739467) (lf 1006739467)) (node (lf 106113677893777) (lf 3473695) (lf 106113677893777) (lf 106113677893777)) (node (lf 12550840499) (lf 138554572243056) (lf 12550840499) (lf 12550840499)) (lf 7315529805)) (node (node (lf 114909770817679) (lf 139104396091565) (lf 114909770817679) (lf 114909770817679)) (node (lf 15637749927) (lf 3178821) (lf 15637749927) (lf 15637749927)) (lf 103916399648939) (lf 1745107)) (node (node (lf 1677910023) (lf 16376283314) (lf 1677910023) (lf 1677910023)) (node (lf 15906218155) (lf 3187075) (lf 15906218155) (lf 15906218155)) (lf 139101174472885) (lf 118761350283414)) (node (node (lf 120409073868947) (lf 139104597409980) (lf 120409073868947) (lf 120409073868947)) (node (lf 62125695688721) (lf 119857237147676) (lf 62125695688721) (lf 62125695688721)) (lf 1679561) (lf 6241869853)))) (node (node (node (node (lf 1204363) (lf 139103053652125) (lf 1204363) (lf 1204363)) (node (lf 10478164998020038606860) (lf 3162371) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106114751783081) (lf 131953073193006) (lf 106114751783081) (lf 106114751783081)) (lf 5973352521)) (node (node (lf 13624270987) (lf 130857723248810) (lf 13624270987) (lf 13624270987)) (node (lf 434221) (lf 3506479) (lf 434221) (lf 434221)) (lf 12550824083) (lf 15906480331)) (node (node (lf 1543675923) (lf 1958063) (lf 1543675923) (lf 1543675923)) (node (lf 11745468587) (lf 3318163) (lf 11745468587) (lf 11745468587)) (lf 102816283967642) (lf 14832804051)) (node (node (lf 1253401) (lf 2007253) (lf 1253401) (lf 1253401)) (node (lf 15906218125) (lf 3383707) (lf 15906218125) (lf 15906218125)) (lf 9298023808194401697964) (lf 1777865))) (node (node (node (lf 10134610055) (lf 1135028616763637916) (lf 10134610055) (lf 10134610055)) (node (lf 8117414157133615939732) (lf 3547567) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 132504104607917) (lf 138550948364346) (lf 132504104607917) (lf 132504104607917)) (lf 15638077641)) (node (node (lf 9887797121270329483274) (lf 1941613) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12081004712) (lf 3506491) (lf 12081004712) (lf 12081004712)) (lf 12013854871) (lf 15906611405)) (node (node (lf 12013723795) (lf 1085498367919587504) (lf 12013723795) (lf 12013723795)) (node (lf 11745452171) (lf 3514795) (lf 11745452171) (lf 11745452171)) (lf 106115557187765) (lf 16443416725)) (node (node (lf 972861642219094152) (lf 1999064) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1360113478899384334) (lf 131951059927056) (lf 1360113478899384334) (lf 1360113478899384334)) (lf 175926223011896) (lf 1558296054712582170))) (node (node (node (lf 13356032135) (lf 23623073872) (lf 13356032135) (lf 13356032135)) (node (lf 19193315342) (lf 3522845) (lf 19193315342) (lf 19193315342)) (node (lf 8855301943827497320616) (lf 1966192) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1663051)) (node (node (lf 3154239499) (lf 16175177901) (lf 3154239499) (lf 3154239499)) (node (lf 11745419399) (lf 3408193) (lf 11745419399) (lf 11745419399)) (lf 1531963) (lf 7583965201)) (node (node (lf 954862087519248530) (lf 16443531443) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879686315) (lf 3539313) (lf 11879686315) (lf 11879686315)) (lf 103916399599773) (lf 14967005335)) (node (node (lf 6107389979) (lf 1711436585126035516) (lf 6107389979) (lf 6107389979)) (node (lf 1450033) (lf 138548666662936) (lf 1450033) (lf 1450033)) (lf 106115489988768) (lf 999919527894007962))) (node (node (node (lf 2885787659) (lf 132506789159081) (lf 2885787659) (lf 2885787659)) (node (lf 106113677861009) (lf 3490079) (lf 106113677861009) (lf 106113677861009)) (lf 1482931) (lf 5436448781)) (node (node (lf 6493974569610265067656) (lf 139104127393965) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11879653513) (lf 3293509) (lf 11879653513) (lf 11879653513)) (lf 103916399648923) (lf 1794259)) (node (node (lf 10268893319) (lf 15168323762) (lf 10268893319) (lf 10268893319)) (node (lf 12685025453) (lf 3375485) (lf 12685025453) (lf 12685025453)) (lf 106115557073053) (lf 122059885166742)) (node (node (lf 120409073868939) (lf 139104597278908) (lf 120409073868939) (lf 120409073868939)) (node (lf 62126769446929) (lf 131951865233436) (lf 62126769446929) (lf 62126769446929)) (lf 1745097) (lf 68725718605853)))) (node (node (node (node (lf 9799024774) (lf 1135028616763703500) (lf 9799024774) (lf 9799024774)) (node (lf 121508719730843) (lf 3227907) (lf 121508719730843) (lf 121508719730843)) (node (lf 97318524493969) (lf 1523770) (lf 97318524493969) (lf 97318524493969)) (lf 14564270279)) (node (node (lf 11476885643) (lf 130857723052202) (lf 11476885643) (lf 11476885643)) (node (lf 1417385) (lf 3522863) (lf 1417385) (lf 1417385)) (lf 12685058227) (lf 13758980237)) (node (node (lf 3422740499) (lf 1974385) (lf 3422740499) (lf 3422740499)) (node (lf 12550774955) (lf 3375457) (lf 12550774955) (lf 12550774955)) (lf 1548349) (lf 14832836821)) (node (node (lf 48932092846103) (lf 2007221) (lf 48932092846103) (lf 48932092846103)) (node (lf 1433647) (lf 95667175669776) (lf 1433647) (lf 1433647)) (lf 9298010295745849426076) (lf 1777817))) (node (node (node (lf 11208351879) (lf 1827035) (lf 11208351879) (lf 11208351879)) (node (lf 8117414155484147122316) (lf 3383707) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106114751733905) (lf 1572928) (lf 106114751733905) (lf 106114751733905)) (lf 14027399305)) (node (node (lf 112710479126669) (lf 1639371844329504812) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (lf 1458342) (lf 15906480269)) (node (node (lf 14161207443) (lf 1085498367919390896) (lf 14161207443) (lf 14161207443)) (node (lf 12550758539) (lf 3539297) (lf 12550758539) (lf 12550758539)) (lf 106115557187757) (lf 14967054547)) (node (node (lf 1269787) (lf 1900760) (lf 1269787) (lf 1269787)) (node (lf 1071953480082866342) (lf 85772107743256) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 175926223011888) (lf 122610379350219))) (node (node (node (lf 900803498022609030) (lf 23623041104) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 88521223381137) (lf 3359007) (lf 88521223381137) (lf 88521223381137)) (node (lf 8855234388183685070992) (lf 2064508) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698504331)) (node (node (lf 3154239495) (lf 16980484301) (lf 3154239495) (lf 3154239495)) (node (lf 95668787273862) (lf 3506497) (lf 95668787273862) (lf 95668787273862)) (lf 1414163272303001626) (lf 114912656949392)) (node (node (lf 1237015) (lf 16443400371) (lf 1237015) (lf 1237015)) (node (lf 12684992683) (lf 3309941) (lf 12684992683) (lf 12684992683)) (lf 139100906021037) (lf 122060287918278)) (node (node (lf 102814874558603) (lf 139104664527037) (lf 102814874558603) (lf 102814874558603)) (node (lf 35737416622097) (lf 102265050841116) (lf 35737416622097) (lf 35737416622097)) (lf 12953452704) (lf 1810525))) (node (node (node (lf 13624254603) (lf 131957033337000) (lf 13624254603) (lf 13624254603)) (node (lf 88521156264080) (lf 3522847) (lf 88521156264080) (lf 88521156264080)) (lf 12550824083) (lf 7315496973)) (node (node (lf 7674566190327676371080) (lf 1135039063399170220) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 15637815465) (lf 3342661) (lf 15637815465) (lf 15637815465)) (lf 103366643826858) (lf 1728659)) (node (node (lf 1253527) (lf 2007157) (lf 1253527) (lf 1253527)) (node (lf 15906250925) (lf 3391869) (lf 15906250925) (lf 15906250925)) (lf 139101174472877) (lf 1777753)) (node (node (lf 981870491076804746) (lf 139104060407996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106114751783085) (lf 138548935098396) (lf 106114751783085) (lf 106114751783085)) (lf 1745101) (lf 8389369885)))))
set_option maxRecDepth 65536 in
private def p2404528 : Prog := (q (q (q (q (q (q (q (q (w 0x3ee07d80fd0601 0x3ec17380f905d1 0x3f60c5818081f7 0x242173c2e5052d) (w 0xb9c16342e980ea 0xaa218ec0950603 0xa3414f42a985ca 0x2d605a8132853f)) (q (w 0xa6e15182d30535 0x24a151c0570261 0x5405b42d380ea 0x3c40128226863f) (w 0x31408182350643 0xa6e14d80928647 0xb72192c1e704dd 0xb34165428f851e))) (q (q (w 0x854193c2b70597 0xa3e14782968653 0xb0214bc3010429 0xb8415542c185ca) (w 0xb960de81d68557 0x4da193c32702dd 0xa34153432b8232 0xb7e17082de854f)) (q (w 0x2b2145c28b0539 0x98c136429d8176 0x5c406a813e865b 0x99c14e432f829e) (w 0x4fa14ec26d04de 0xb0a198c141004e 0x49c09742c385c2 0x156094805485c3)))) (q (q (q (w 0x4a60a6811b027d 0x62e0c5819104a1 0xcce06b80e3044d 0xa120d5c1ab047d) (w 0x59c0b8428585b6 0xa3614682ae85b7 0xabe01380290455 0x934127818d036d)) (q (w 0x8c012822a866b 0x35c06e80f0866f 0xc1407b82ec8673 0x7d207bc0e701f2) (w 0x71c0c042ed837a 0x86610c826e860b 0xaea19dc0bf04dd 0xa160bc8001050a))) (q (q (w 0x5ca15dc1210289 0x84a19ec17701ba 0x5fc1064327864e 0x484098417f8416) (w 0x24418082128417 0x7d40d181f2841b 0xc06090825c83eb 0x5ca19fc0e304f1)) (q (w 0x1c404843418132 0x10400580188687 0x33c15d400b8086 0xd1616482128087) (w 0x75a15fc2bf02f1 0x4c0ec43478306 0x2da009c34703ae 0xd1e09781310022))))) (q (q (q (q (w 0x4ca027c04f0261 0x98c13c434980c6 0xd2e08c813084f3 0x96a1a6c0bb043d) (w 0x7b21a7c267023a 0xaf40bc435180ea 0xaf6120828282f3 0x894111802b0331)) (q (w 0x4c4008812e86a7 0x126024805486ab 0xc8a02ac20f05d9 0xa2400042438486) (w 0x614380008513 0xa52143c2cd0525 0xb6400042938572 0x5e616281788003))) (q (q (w 0x96a144c2b10511 0xa5608c81b98372 0x1a147c28f04e1 0x5e4168400f801e) (w 0x1bc048422f845e 0x13e028804e8563 0x14610182050301 0x636127818d0499)) (q (w 0x152101c2970121 0x4840974297832e 0x44e08981768573 0x602162c1df04d9) (w 0x3f2166c1e503c6 0x5b207ec1c70352 0x5240b742d18292 0xbb610d826e85b3)))) (q (q (q (w 0x9b2191c149064d 0x6940f8432784ce 0x80413c4357835a 0x83c1ab82cc8403) (w 0x4840a04357837a 0xb341ab820086b3 0xd5e09083468403 0x6021adc0bf043d)) (q (w 0x36c068435d8466 0xd8604d817286bf 0x5e60bc82d704c1 0x762130c1a30609) (w 0x96216bc1bf00c2 0x5120ddc1bb04ca 0x7e41914125824a 0x7e419482d884cb))) (q (q (w 0x8940d281988647 0x5640b943298456 0xd96163821286c7 0x6da1b3c0730125) (w 0x13400341b78342 0x7640c3818286d3 0xd7c111436b83ba 0x6b4104435f8456)) (q (w 0xdb613e827b0413 0x600082910059 0xd72016c0e3047d 0x69411542918316) (w 0xcc17541a5844a 0xc1c03882f886bb 0x894016814286df 0x84007402d834a)))))) (q (q (q (q (q (w 0x892007c0f101de 0x35c0a0402181be 0x6d418a4143828a 0x7e40fd82fe86e3) (w 0xdce118824c85ff 0xc621bac2450651 0xdde17f82fb03fe 0xdd2012c02500a9)) (q (w 0x97c0dc40cb8196 0x3400880f28373 0x4cc09783690502 0x9b40c8834c801b) (w 0x654199434d84d6 0x74c09941ed83da 0x8c6118827a86eb 0x5c21bcc2450505))) (q (q (w 0x3ba1bdc0ff02be 0x33419040238046 0x8e01180f28643 0x9bc13581c90521) (w 0x75c0c4826e8393 0x7dc0f983768313 0xb9610782e48523 0xc821b9c24106e5)) (q (w 0x7940c44321848a 0x6660d081988313 0x3421bec34d0265 0xdfe11282230056) (w 0xe0611281a5047d 0x50203fc04b00fd 0x17c09843838096 0xe1e1078282870b)))) (q (q (q (w 0xd5c1c4c0b90571 0x43c08d80ac8717 0x48409f411b8216 0xae40088130871b) (w 0x61c18240118242 0xe020c3c1d903ba 0x18409840218042 0x7ac0dc827283b3)) (q (w 0x9c01580548373 0xc1619f827c8057 0xc4a19fc0b10265 0x86c1b9438f841e) (w 0x1c417d43738222 0xe4e04982d30723 0xdcc11882690159 0x2b2118c171021a))) (q (q (w 0xdcc118815b02be 0x57e131826a82b7 0xbda118c0750721 0x61c0f9437380e6) (w 0x61e10781bd03ea 0x8fa0f9c0f902dd 0x97c16241f5835e 0xc42162c2730426)) (q (w 0x45207bc0f701f6 0xfe020803f017a 0x5d205ec12104b5 0xcc04940fb8216) (w 0x7e410a403380ea 0xb7c16181b8822b 0x5660ac83408373 0x452188c09b02ed))))) (q (q (q (q (w 0x6141424115836a 0x6c0e180450012 0x84c10a8273033a 0x21404180930122) (w 0xa1c14582cb05ba 0x7fc09b82ad0552 0x80a004c14b00e2 0x60200dc07503f2)) (q (w 0x116127818b035a 0x112041c1f904e5 0x1d40dc4045838e 0x62e03a832b03f2) (w 0x67606a80df044d 0x7040bc80a5045d 0xb7c13a82730336 0xc8c13282b5030a))) (q (q (w 0x2960fc814902de 0xd6a006c0230019 0x8e196815f0322 0x25405780570265) (w 0x2be0e4824c812b 0x67c00e80d30001 0x4e413a805900b6 0xa3416f8343010a)) (q (w 0xb3c164829f0526 0xd1a000c0710296 0xc7410b401d8212 0x51406b816880b3) (w 0x33c003405b8282 0xa6416f82c4810b 0x942069c2e7058e 0x77c1b241458436)))) (q (q (q (w 0x5e6071822482bf 0x4ca0c8c37105d5 0x1cc106419b8176 0x40608080f0833f) (w 0x3ce08380b101e5 0x122083c1fb033d 0x8641244049839a 0x6d60fb8214833f)) (q (w 0xd0a0e0c31f03b5 0x70e06981190546 0xa9c14f809501d9 0x95c05d81c0812b) (w 0xe14192826d0266 0x62a076c1e700be 0x4e20e0c2ab0292 0xadc156816f01d2))) (q (q (w 0x77c108819e81d3 0x1ec003413985aa 0x4ac056407b80fa 0x81411e827e80fb) (w 0xd2c09b416382c6 0x7261408328833f 0x22e0b280e10115 0xa0411280d706fd)) (q (w 0x88c0d1827e81c3 0xa041a9828101c2 0x3840f7827e839b 0x3860e682810446) (w 0x73605f80d50159 0xbaa038c0710125 0xd9c18940338066 0x79e169830c83b7))))))) (q (q (q (q (q (q (w 0xbda0dac1b504fd 0x49c1a341db83b6 0xc5c00482f8824f 0x5340a780ac83df) (w 0xd5403d8140829f 0x65e0cb800683f7 0x70a034c0690265 0xbf418580090296)) (q (w 0x1fc09841c38636 0x46c0a0833100ff 0x8160b88173013e 0x46e0b8811b03f5) (w 0x9f413d81e30411 0x43c056826904da 0x5cc0b8809f0216 0x95407041e3841e))) (q (q (w 0x4c4099834d04ee 0x78c0a9832d03a6 0x38607380ed02b6 0xcd207dc09b01f5) (w 0x58c07d823b021a 0x6d20b1c1610502 0x5840b180df0322 0x39c0ad811682c7)) (q (w 0x5cc04d82cf02c6 0x9ba08bc16102e2 0x64410b815b83be 0xb3c08b8111017e) (w 0x26c07a835d012a 0x3840b0817302e2 0x83c1bb40e1861e 0xbe40ff8316822f)))) (q (q (q (w 0x6d60fc831682c7 0xd7404a41e38426 0x7fe16780f503f7 0x9b4086807d0039) (w 0xc6c04a8138803b 0x740c8821503f2 0x3d41ae81e303be 0x26c1c781ff003b)) (q (w 0xba203ec17102e6 0xbe418b814b01a6 0x4c402b82ff060e 0x77c13680ad0256) (w 0xc5a04ac2ff0426 0xbcc18382f90002 0x42c1c7809505fe 0x5c403e809f0072))) (q (q (w 0x607380ed02e6 0xb3a01cc191042d 0x2fc0ad803903f6 0x5c407a810f0222) (w 0x46c10240018002 0x7404d82048073 0x39c076838f03d2 0x760b881730002)) (q (w 0x5cc04d80ed0071 0x5c407a81fb01ce 0x76000801d059e 0x400e838902e1) (w 0xdc02382888003 0x241a182bf006a 0xbe406981e105a6 0x6cc18b82f3060e))))) (q (q (q (q (w 0x6c40c2824f0386 0x3b41408213042a 0x7b200ec2ff01ce 0xb1c160830700ea) (w 0x38c1c782ff003a 0x49c056815d01ba 0x40a380e70502 0x51200ec001029e)) (q (w 0xc4201ac2810222 0x74c0cd4037821e 0x79a01cc26d04d6 0xb2414f82df0106) (w 0x6d410a4047859e 0x77c137821b0322 0xe412f804703c6 0x51c01b835d071e))) (q (q (w 0x11e0008151003a 0x4ec09e82550059 0x9bc01a80bb025e 0x84c10a81df0362) (w 0x29c05481670502 0xe402382ff0002 0xc5a01ac01d071e 0xb2416f807d84e6)) (q (w 0xbfc01c825f006a 0x740238147071e 0x6070830f0002 0x16200ec09b0225) (w 0xd8201ac35d0322 0x884180403982c2 0x11e027804b024a 0x12e0b580010579)))) (q (q (q (w 0x4cc0ee801506d5 0x1661b78090802b 0x60c173815f05c9 0x1bc0fb81890122) (w 0x1840cb805503e2 0x6f400a805700c6 0x20e0b5800100ab 0x5cc0b8810f013d)) (q (w 0x25605380a902ce 0x9b413581e5043d 0xc1c1748312813f 0xddc10982cf053e) (w 0x9bc0ef80350136 0x62400a821f00ae 0x2b419e809f04ae 0x9040738347023a))) (q (q (w 0x5c204fc16b0002 0x32411480e301be 0xa0c041809e81a7 0x3ea041c16b0002) (w 0x90401a409f82ba 0x29c097829d03be 0x15c0b580010506 0x95c0e8826c81bf)) (q (w 0x44410d80c081c3 0x5c0eb81df006a 0x4b407081890306 0x402b806301be) (w 0x95c135401782d6 0x4c409980150176 0x404a8037002e 0xc4404a401782d6)))))) (q (q (q (q (q (w 0x5c0414037821e 0x1d418c401780ca 0xac415d4065861a 0xc041678221053e) (w 0x15c0ef81d10426 0x5441bb826f0506 0xe2c02a81710176 0x48409882b906ae)) (q (w 0x18403180068107 0x39c041801680c3 0xc4a00bc16b0002 0xc1a019c3070066) (w 0x41c17c409583de 0xd401c80550626 0x12c02b816b0002 0x95c1a64039802e))) (q (q (w 0x5ac000804b002a 0xe601c81310266 0xcb2025c2630699 0x5e00b803903be) (w 0xc040278011000d 0x4840a080270442 0x41418153071a 0x1d409b403982d6)) (q (w 0x5640ae80ac809f 0x1ce039830880ab 0xbca060c0550681 0x15c01a40df802e) (w 0x3040bb80b90266 0x46404a40e18132 0x38401a80570262 0x30405f8176806b)))) (q (q (q (w 0xa4410a40958132 0x34c1738029058e 0x15c02e836900b2 0x954024819300da) (w 0xd1c056821f04ae 0x254193826d0322 0xaf401a81df04de 0x37c073816b0002)) (q (w 0x29c05f82da8093 0x9bc19380950092 0x37c15e803503be 0x2b201ac16b0002) (w 0xbbc04f809b06c6 0xdc1a381190012 0x59a004c2f105ea 0x43c0858055024e))) (q (q (w 0x2404e817702e6 0x2600b80e7006a 0x5da00bc35d01d5 0xcb4011804b00d2) (w 0x5ac00080df057a 0xba417d40098012 0x39c04140238686 0x6004816b0002)) (q (w 0x201ac29b01d5 0x62000c0090072 0x2601e8041031e 0x3da00cc0e503e9) (w 0x1341c1403781ce 0x36140800c8073 0xf600083790605 0x1260ae80ff02e1))))) (q (q (q (q (w 0xa5a026c11f03b1 0x48c0ec405580f2 0x3c4007802480b3 0xab40cf400f8056) (w 0x48c0df825c804b 0x6e00d83128057 0x81a02ec32b0371 0x96a034c17b02fa)) (q (w 0x7140e5828d0656 0x6b413a820705c6 0x172036c1f7045a 0x17615982b50552) (w 0x81c03cc1cb04d9 0x3d405240838352 0x20c1274095848e 0x90403a806d012a))) (q (q (w 0xaf2036c30f0292 0x2b2036c06d071e 0x9bc181821b0092 0x1b40bf8001064e) (w 0x224020406d862e 0x6c4179809700d6 0xc402b806705d6 0x84c08a821501ea)) (q (w 0xb4416c82d305d2 0x70402e82990592 0xc54187814900ea 0x106036817f03ee) (w 0xc0a02ec2ab0315 0x88c12280018002 0x1ae136801304a6 0x6a041c33b02ed)))) (q (q (q (w 0x6e04d81910546 0x2b40ae819d02e9 0x88c12a801b0106 0x6b40d1806b0502) (w 0x9b403c818104ce 0x104036817f00d2 0xd1200dc3170626 0x106189830f0382)) (q (w 0x102022c2410089 0x10600d81df03ee 0x9541be406b807a 0xca03cc13100db) (w 0xd7407582a50516 0x11407a81090606 0x10403c8135003a 0x6b411182270186))) (q (q (w 0x1a410380fd04c2 0x1ac14081d302fe 0x6e18b801b038e 0xa540f5401d865a) (w 0xb3c1468075009e 0x77c10982c70582 0xdb4189814704c6 0x6c13181c703ee)) (q (w 0x740f28051003a 0x744098401b8036 0xce0908301003b 0x1060e281cb0179) (w 0x4e009825304d9 0x8a200dc01b060d 0x4c16b8063010a 0x21c15d40138416)))))))) (q (q (q (q (q (q (w 0x4c0198221071a 0x6b4034817f0506 0x4e02082070346 0x89c008804d0109) (w 0x6b40d180130502 0x4e00d8041040e 0x9e1ac80270719 0x48405e801d0659)) (q (w 0x4e009801b04c6 0x6e04882e906e5 0xcb200ec21b015d 0x6dc19940338402) (w 0x8c00d83088083 0x88c0d083528037 0x36058800c8047 0x402022c1fd0371))) (q (q (w 0x3140bc404d818a 0xd4417b404f8502 0xdc00b405185f6 0xa040d58022802f) (w 0x33c157802c80d3 0xe4003402d8502 0x4a40a680cf0073 0x74c137406b815a)) (q (w 0x4c41aa806b0176 0x1ae090812f065e 0x1e614083870025 0x1f2006c1050019) (w 0x1f61a6825f022e 0x634127803b0081 0xb7c03e80e30502 0x51c0bb80490532)))) (q (q (q (w 0x35c077833906f6 0xee07f828102e2 0xa0419c803100e1 0xd9c10783088083) (w 0xa0419c80310082 0xbdc10783928083 0xa0419c80310082 0x3fc03581710092)) (q (w 0x474098403b8076 0x1040ea834e8083 0x10401d80ac8083 0x601e8001001a) (w 0x1ea006c0470415 0xa6402283130022 0x51c17c83170122 0x4840aa805b00de))) (q (q (w 0x15c00080ab02ae 0xb8412280b68077 0x34003403d8152 0x5a402582b8808b) (w 0xec000804500ee 0xa0c01e82bd0416 0xec02180068077 0x360088283001a)) (q (w 0x3401380110071 0x2cc15c400d8416 0x9e13182588023 0x1ca002c005001d) (w 0x664113400f8462 0x3141218103049e 0xb40654039846a 0xf611f83528077))))) (q (q (q (q (w 0xcdc021c02101e1 0x93c0e6824a808b 0x11e0d282330046 0xc1a024c08b0119) (w 0xd4a025c31300ea 0x88a00cc02f0032 0xbe14081af034e 0x2b202dc2cd04dd)) (q (w 0x72400380c70022 0x9c40324011805a 0xdc150803505be 0x28401f835d002e) (w 0xabc19b808f06ee 0x3440b2802f045a 0xa04034803d06fe 0x14c000830300f2))) (q (q (w 0x6ec015801101da 0x142016c0c3041e 0xa8401a82c3001e 0x2c1ae8017006e) (w 0x6541bb80a102f6 0x204047802306a6 0x32406c80db06be 0xb405380d501ae)) (q (w 0xc0c03c82810186 0x4407680530002 0x2e10781bb0056 0x24c007c28f062d) (w 0x284004835d0096 0x8b4071808f06ee 0xc1578337003e 0x8ac1128021014e)))) (q (q (q (w 0x4400583810392 0xa04076830300a6 0xac0dd8079041e 0xe4c0ed40038002) (w 0x1c05883488013 0x89406280cd015a 0x2e140800f045a 0xcfc05680c50085)) (q (w 0x6c00480570062 0xec01582810016 0x202004c20f0006 0xddc004400b855e) (w 0x13c0b24009841e 0x28c00c808e801f 0x1e402980090092 0xa04015800b0376))) (q (q (w 0xc107803b001e 0x1140e440098002 0x17c19f80ad018a 0x83c14080030012) (w 0x9640e7826c8007 0x16a001c00304be 0x2b40dd8181043a 0xa040238353046a)) (q (w 0xdd2001c003041e 0xcb2004c2ed0172 0xe0018027039e 0x554199802900fd) (w 0x83c14080c7027e 0x2e05681210286 0x3e18381c1061d 0x9fc06e8321068d)))))) (q (q (q (q (w 0x95409880610472 0x242008c079060a 0xb24109816d00ce 0x7e40a482b50532) (w 0x1d418b830f001e 0xc4c183801105e6 0x1b41c2400f841e 0x83c076803900be)) (q (w 0x2c000800f0502 0x72005c003015a 0x2600582810012 0x3e136834d06e9) (w 0x4c409781d30539 0x29c001800f04aa 0xe02080090016 0x132004c0630169))) (q (q (w 0x8dc13c400b848a 0x4600182bc801f 0x9200bc00306f1 0x3c16640198516) (w 0x17415a400f865a 0x3c18b814905b2 0x5c181831501f2 0x3e00883070026)) (q (w 0x2e00580f30159 0x2a007c00f0625 0x154003400b848a 0xdbc0c380630027) (w 0x914002401780de 0x7cc00380f50606 0x64159806302de 0xc5400b809305ce)))) (q (q (w 0x1618383170292 0x80a003c059002d 0x4c0c8805702c6 0x6f4004800b06d6) (w 0x26001803100b2 0xa2c04880570029 0x1c004830301d2 0xcc18b8149000a)) (w 0x6f402c834f0022 0x160078003060e 0xc3a001c0030019 0x180050002)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2404528 : (runProg 5 (evenMask 217) (s2404528,get4 s2404528 0) p2404528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h16 h39 h59 h79 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u48 := (R (R (R Z4105 u39 39) u103 103) u112 112)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u51 := (R (R (R Z4108 u39 39) u103 103) u115 115)
  have u60 := (R u63 (R u59 (R u51 Z3023 51) 59) 63)
  have u57 := (R u63 (R u59 (R u51 Z3029 51) 59) 63)
  have u43 := (R u63 (R u59 (R u51 Z3035 51) 59) 63)
  have u27 := (R u63 (R u59 (R u51 Z3036 51) 59) 63)
  have u91 := (R (R (R Z4038 u27 27) u39 39) u103 103)
  have u107 := (R (R (R Z4103 u39 39) u43 43) u103 103)
  have u121 := (R (R (R Z4111 u39 39) u57 57) u103 103)
  have u124 := (R (R (R Z4112 u39 39) u60 60) u103 103)
  have good : Claims4 f s2404528 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z2363,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R Z670 u79 79),(R u127 Z3260 127),(R Z670 u79 79),(R Z670 u79 79)⟩,⟨Z1211,Z4019,Z1211,Z1211⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,⟨⟨(R u65 Z231 65),(R u117 Z2739 117),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z826 u79 79) u112 112),Z3538,(R (R Z826 u79 79) u112 112),(R (R Z826 u79 79) u112 112)⟩,(R u121 (R u91 Z1274 91) 121),(R u98 Z1932 98)⟩,⟨⟨Z403,(R u127 (R u117 Z2834 117) 127),Z403,Z403⟩,⟨(R Z1021 u92 92),Z3733,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R Z1496 u95 95) u125 125),(R u34 Z2131 34)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z2989 u50 50) u57 57) u60 60),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u82 Z1119 82),Z3875,(R u82 Z1119 82),(R u82 Z1119 82)⟩,Z1542,(R u48 Z2236 48)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z2377 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z715,Z3327,Z715,Z715⟩,⟨Z1217,Z4055,Z1217,Z1217⟩,(R u98 Z1828 98)⟩,⟨⟨(R u65 Z238 65),(R (R u117 Z2751 117) u125 125),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u82 Z907 82),Z3589,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u82 Z1322 82),(R u98 Z1942 98)⟩,⟨⟨(R u65 Z440 65),(R (R Z2884 u55 55) u64 64),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u117 Z1059 117),Z3759,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z1504,(R u98 Z2157 98)⟩,⟨⟨Z598,(R u124 Z3004 124),Z598,Z598⟩,⟨Z1132,Z3903,Z1132,Z1132⟩,Z1552,Z2276⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u48 Z2446 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z3375,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨Z1226,Z4075,Z1226,Z1226⟩,(R u98 Z1839 98)⟩,⟨⟨Z300,(R u117 Z2781 117),Z300,Z300⟩,⟨(R u91 Z948 91),Z3613,(R u91 Z948 91),(R u91 Z948 91)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2011⟩,⟨⟨(R u65 Z452 65),(R Z2910 u128 128),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1070 u81 81),Z3816,(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z1529,(R u107 Z2200 107)⟩,⟨⟨(R u15 Z621 15),(R (R Z3198 u61 61) u64 64),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1179 u95 95),Z3924,(R Z1179 u95 95),(R Z1179 u95 95)⟩,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2323 u125 125)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z2647,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z815,Z3462,Z815,Z815⟩,⟨Z1235,Z4132,Z1235,Z1235⟩,(R (R Z1900 u97 97) u103 103)⟩,⟨⟨Z353,(R u117 Z2788 117),Z353,Z353⟩,⟨(R u82 Z997 82),Z3620,(R u82 Z997 82),(R u82 Z997 82)⟩,(R (R Z1471 u31 31) u61 61),Z2064⟩,⟨⟨(R u15 Z513 15),(R (R (R u121 Z2959 121) u123 123) u125 125),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u82 Z1108 82),Z3854,(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z1538,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨Z653,(R (R Z3224 u125 125) u128 128),Z653,Z653⟩,⟨Z1191,(R (R Z3949 u39 39) u103 103),Z1191,Z1191⟩,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u48 Z2332 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2374,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z694 u16 16),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1212,(R (R Z4022 u39 39) u103 103),Z1212,Z1212⟩,(R (R (R Z1795 u97 97) u103 103) u115 115)⟩,⟨⟨(R u65 Z232 65),(R (R u117 Z2747 117) u125 125),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z828 u79 79) u112 112),Z3540,(R (R Z828 u79 79) u112 112),(R (R Z828 u79 79) u112 112)⟩,(R u121 (R u91 Z1277 91) 121),(R u98 Z1936 98)⟩,⟨⟨Z405,(R u127 Z2841 127),Z405,Z405⟩,⟨Z1023,Z3735,Z1023,Z1023⟩,(R (R Z1497 u95 95) u125 125),(R u34 Z2137 34)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R u124 (R u121 Z2992 121) 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u82 Z1120 82),Z3879,(R u82 Z1120 82),(R u82 Z1120 82)⟩,Z1546,(R u124 (R u107 Z2252 107) 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z2378 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z719,Z3337,Z719,Z719⟩,⟨Z1222,Z4061,Z1222,Z1222⟩,(R u98 Z1836 98)⟩,⟨⟨(R u65 Z239 65),(R (R u117 Z2752 117) u125 125),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 Z910 82),Z3591,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u82 Z1323 82),(R u98 Z1943 98)⟩,⟨⟨(R u65 Z443 65),(R Z2906 u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u117 Z1064 117),Z3762,(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z1510,(R u98 Z2160 98)⟩,⟨⟨(R Z614 u92 92),(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z3906 u39 39) u103 103),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,Z1606,(R (R Z2299 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z3456,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨Z1228,(R (R Z4104 u39 39) u103 103),Z1228,Z1228⟩,(R u98 Z1841 98)⟩,⟨⟨(R u15 Z308 15),(R u117 Z2782 117),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u91 Z951 91),Z3614,(R u91 Z951 91),(R u91 Z951 91)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u48 Z2025 48)⟩,⟨⟨(R Z509 u66 66),(R u121 Z2946 121),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u18 Z1095 18),Z3830,(R u18 Z1095 18),(R u18 Z1095 18)⟩,Z1530,(R u107 Z2203 107)⟩,⟨⟨(R u15 Z622 15),(R (R Z3200 u61 61) u64 64),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1180 u95 95),(R (R Z3928 u39 39) u103 103),(R Z1180 u95 95),(R Z1180 u95 95)⟩,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2325 u125 125)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u124 Z2691 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z817,Z3464,Z817,Z817⟩,⟨(R u91 Z1262 91),Z4164,(R u91 Z1262 91),(R u91 Z1262 91)⟩,(R u34 Z1917 34)⟩,⟨⟨Z388,Z2794,Z388,Z388⟩,⟨(R u82 Z1000 82),Z3632,(R u82 Z1000 82),(R u82 Z1000 82)⟩,Z1478,(R u121 (R u107 Z2093 107) 121)⟩,⟨⟨(R u15 Z517 15),(R (R (R u121 Z2961 121) u123 123) u125 125),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u82 Z1109 82),Z3866,(R u82 Z1109 82),(R u82 Z1109 82)⟩,Z1539,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z663,(R (R Z3225 u125 125) u128 128),Z663,Z663⟩,⟨Z1192,Z3951,Z1192,Z1192⟩,(R u98 Z1735 98),(R u48 Z2333 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z2375,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z695 u16 16),Z3317,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1213,Z4030,Z1213,Z1213⟩,(R u34 Z1810 34)⟩,⟨⟨(R u65 Z233 65),(R (R u117 Z2748 117) u125 125),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u18 Z894 18),Z3542,(R u18 Z894 18),(R u18 Z894 18)⟩,(R u121 Z1280 121),(R u98 Z1937 98)⟩,⟨⟨(R u1 Z408 1),(R u127 (R u117 Z2847 117) 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u117 Z1053 117),Z3756,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z1499 u95 95) u125 125),(R u98 Z2148 98)⟩,⟨⟨Z565,(R u124 (R u121 Z2994 121) 124),Z565,Z565⟩,⟨(R u82 Z1121 82),Z3881,(R u82 Z1121 82),(R u82 Z1121 82)⟩,Z1548,(R u124 (R u107 Z2257 107) 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z2379 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z720,Z3339,Z720,Z720⟩,⟨Z1223,Z4064,Z1223,Z1223⟩,(R u98 Z1837 98)⟩,⟨⟨(R Z270 u2 2),Z2753,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z3595,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,(R u91 Z1381 91),(R u98 Z1948 98)⟩,⟨⟨(R u65 Z446 65),(R Z2907 u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u117 Z1065 117),Z3763,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z1527,(R u98 Z2163 98)⟩,⟨⟨(R Z615 u92 92),(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1154 u31 31) u55 55),Z3914,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2300 u47 47) u61 61)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z3458,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1230,(R (R Z4110 u39 39) u103 103),Z1230,Z1230⟩,Z1852⟩,⟨⟨(R u15 Z314 15),(R u117 Z2783 117),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u91 Z960 91),Z3615,(R u91 Z960 91),(R u91 Z960 91)⟩,Z1447,(R u48 Z2031 48)⟩,⟨⟨(R Z510 u66 66),(R u121 Z2947 121),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u82 Z1103 82),Z3832,(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z1534,(R u107 Z2209 107)⟩,⟨⟨(R u15 Z634 15),(R (R Z3201 u61 61) u64 64),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1182,Z3939,Z1182,Z1182⟩,(R (R Z1656 u95 95) u128 128),(R Z2328 u125 125)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z2692,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z820,Z3465,Z820,Z820⟩,(R u121 (R u91 Z1265 91) 121),(R u34 Z1918 34)⟩,⟨⟨Z400,Z2799,Z400,Z400⟩,⟨(R u82 Z1008 82),Z3639,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z1479,(R u121 (R u107 Z2102 107) 121)⟩,⟨⟨(R u91 Z546 91),(R (R (R u121 Z2964 121) u123 123) u125 125),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u82 Z1113 82),Z3873,(R u82 Z1113 82),(R u82 Z1113 82)⟩,Z1540,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z664,(R (R Z3226 u125 125) u128 128),Z664,Z664⟩,⟨Z1202,Z3957,Z1202,Z1202⟩,(R u98 Z1736 98),Z2339⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z2376 u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z707,Z3321,Z707,Z707⟩,⟨Z1214,(R (R Z4053 u39 39) u103 103),Z1214,Z1214⟩,(R u98 Z1827 98)⟩,⟨⟨(R u65 Z237 65),(R (R u117 Z2750 117) u125 125),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u82 Z906 82),Z3543,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u82 Z1319 82),(R u98 Z1938 98)⟩,⟨⟨(R u1 Z420 1),Z2859,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u117 Z1058 117),Z3758,(R u117 Z1058 117),(R u117 Z1058 117)⟩,Z1500,(R u98 Z2154 98)⟩,⟨⟨Z575,(R u124 (R u121 Z2995 121) 124),Z575,Z575⟩,⟨Z1129,Z3900,Z1129,Z1129⟩,Z1551,(R u124 (R u107 Z2259 107) 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u107 Z2420 107) 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z722,Z3341,Z722,Z722⟩,⟨Z1225,(R (R Z4067 u39 39) u103 103),Z1225,Z1225⟩,(R u98 Z1838 98)⟩,⟨⟨Z288,(R (R Z2776 u50 50) u53 53),Z288,Z288⟩,⟨Z917,Z3596,Z917,Z917⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u98 Z1950 98)⟩,⟨⟨(R u65 Z447 65),(R Z2909 u128 128),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u117 Z1069 117),Z3764,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z1528,(R u107 Z2197 107)⟩,⟨⟨Z618,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z618,Z618⟩,⟨(R Z1177 u95 95),Z3918,(R Z1177 u95 95),(R Z1177 u95 95)⟩,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2304⟩⟩,⟨⟨⟨(R Z189 u66 66),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z814,Z3460,Z814,Z814⟩,⟨Z1231,(R (R Z4113 u39 39) u103 103),Z1231,Z1231⟩,(R u117 Z1898 117)⟩,⟨⟨(R u15 Z317 15),(R u117 Z2787 117),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R (R Z966 u81 81) u115 115),Z3618,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,(R (R Z1470 u31 31) u61 61),(R (R Z2059 u103 103) u112 112)⟩,⟨⟨Z512,(R u121 Z2948 121),Z512,Z512⟩,⟨(R u82 Z1107 82),Z3848,(R u82 Z1107 82),(R u82 Z1107 82)⟩,Z1535,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z652,Z3221,Z652,Z652⟩,⟨Z1190,Z3945,Z1190,Z1190⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2329⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z2696 u114 114) u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z3467,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,(R u91 Z1273 91),(R u34 Z1924 34)⟩,⟨⟨Z401,(R Z2805 u114 114),Z401,Z401⟩,⟨(R u82 Z1009 82),Z3641,(R u82 Z1009 82),(R u82 Z1009 82)⟩,(R (R Z1495 u95 95) u125 125),(R u121 (R u107 Z2106 107) 121)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z2965,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u82 Z1115 82),Z3874,(R u82 Z1115 82),(R u82 Z1115 82)⟩,Z1541,Z2223⟩,⟨⟨(R Z666 u79 79),(R (R Z3227 u125 125) u128 128),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1210,Z3960,Z1210,Z1210⟩,(R u98 Z1739 98),(R u48 Z2345 48)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2404528 ok2404528)
