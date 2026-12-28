import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981413) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6863008549520194945170) (lf 53332555816989) (lf 3490139)) (node (lf 1237015) (lf 106115288604825) (lf 130307900137643) (lf 13087473688)) (node (lf 106113677893785) (lf 4228309039) (lf 139104664330421) (lf 100067235512366)) (node (lf 102815948431499) (lf 15906480269) (lf 3162391) (lf 1597526))) (node (node (node (lf 11208417415) (lf 136355683172466) (lf 11208417415) (lf 11208417415)) (lf 16443220149) (lf 63229100089443) (lf 3506535)) (node (lf 48932092846103) (lf 103916399583387) (lf 139104396091597) (lf 100066027552796)) (node (lf 1482921) (lf 106115221553312) (lf 136904835801273) (lf 138550143057966)) (node (lf 12685025453) (lf 50033618214931) (lf 3522863) (lf 16912449603))) (node (node (lf 94568470126730) (lf 100617327796375) (lf 1612345848116297798) (lf 3424627)) (node (lf 10404224881745549475850) (lf 68723839311925) (lf 1990771) (lf 138548935098396)) (node (lf 100616656707719) (lf 1876169) (lf 139104597410012) (lf 138550679928886)) (node (lf 96768768688294) (lf 16443482325) (lf 3350935) (lf 1876054))) (node (node (lf 14161207443) (lf 35737953443865) (lf 132506789404873) (lf 3441021)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 66528306159701) (lf 1335386)) (node (lf 15637749927) (lf 50033081294923) (lf 116061638501487749844697152) (lf 12885450816)) (node (lf 1466419) (lf 66526963769369) (lf 3342663) (lf 827488)))) (node (node (node (node (lf 1597575) (lf 128658296356966) (lf 1597575) (lf 1597575)) (lf 1482805) (lf 68725987057693) (lf 3375457)) (node (lf 47832446984211) (lf 7084382990303170461848) (lf 129207784521898) (lf 10201333784)) (node (lf 352291) (lf 11806492703664705601592) (lf 9298276040562678857908) (lf 13087653934)) (node (lf 129205167055019) (lf 647245) (lf 3522845) (lf 1597536))) (node (node (lf 204807) (lf 31339772796967) (lf 8634112179769926238370) (lf 3391851)) (node (lf 972865490711134356) (lf 103366643826842) (lf 8855504637150434525356) (lf 13087506460)) (node (lf 1876149) (lf 680003) (lf 1121530463204868280) (lf 13087719478)) (node (lf 15906218125) (lf 133055135768770) (lf 3424567) (lf 786510))) (node (node (lf 95667109314694) (lf 100617260679318) (lf 128108608643239) (lf 3277173)) (node (lf 102814874558611) (lf 68723570745373) (lf 1666395641519685682) (lf 12215148598)) (node (lf 127005338427527) (lf 1026937276964864194) (lf 1056831) (lf 12482887738)) (node (lf 106114751783085) (lf 48934106488855) (lf 3473729) (lf 16241279062))) (node (node (lf 7748434236364146507923) (lf 106115288719541) (lf 136905372803273) (lf 3441023)) (node (lf 10805797007) (lf 139101174472861) (lf 68727597867061) (lf 1876131)) (node (lf 1044936280432255142) (lf 58829174300683) (lf 3227907) (lf 12885639232)) (node (lf 63225878470707) (lf 119311240331416) (lf 3457359) (lf 16107044960)))) (node (node (node (node (lf 1335443) (lf 138553901154406) (lf 1335443) (lf 1335443)) (lf 12416622771) (lf 138553297895628) (lf 3514795)) (node (lf 100615582834835) (lf 1531963) (lf 68727060930605) (lf 128653061865496)) (node (lf 1400995) (lf 106115557171377) (lf 70926620893241) (lf 11677728814)) (node (lf 8633859947400709554314) (lf 7584096333) (lf 3309861) (lf 15704342595))) (node (node (lf 10403029131) (lf 34638307581975) (lf 860261) (lf 3539307)) (node (lf 972878685320454292) (lf 1548349) (lf 8657969261) (lf 10469769244)) (node (lf 56628540153895) (lf 1728707) (lf 68727329366077) (lf 12214599734)) (node (lf 166030416928810) (lf 7852466261) (lf 3211577) (lf 15704342606))) (node (node (lf 5570256915) (lf 35737953558569) (lf 127558852591782) (lf 3424633)) (node (lf 1286173) (lf 106115557187757) (lf 134706483585203) (lf 12886237248)) (node (lf 8486322021408760414342) (lf 56630687883271) (lf 8658067553) (lf 12483076154)) (node (lf 132504104607919) (lf 1540278906820018198) (lf 3178821) (lf 827482))) (node (node (lf 99516071190675) (lf 106115288719513) (lf 9150634525732254580904) (lf 3277185)) (node (lf 10403111055) (lf 9298023808194401697964) (lf 139104933028083) (lf 15704809578)) (node (lf 32438747488267) (lf 630859) (lf 3416479) (lf 128655746220096)) (node (lf 100617462112403) (lf 1558296054712647754) (lf 3424599) (lf 15435874405)))) (node (node (node (node (lf 4764917767) (lf 138554169589866) (lf 4764917767) (lf 4764917767)) (lf 12685090997) (lf 6510321753) (lf 3359079)) (node (lf 12282159251) (lf 11584834534455803985946) (lf 132507057873069) (lf 138548666662936)) (node (lf 1384611) (lf 869298094524989600) (lf 13872528070709319761976) (lf 128654538260526)) (node (lf 7315365933) (lf 1728595) (lf 3359023) (lf 16241279043))) (node (node (lf 13624270987) (lf 11437260579116744491030) (lf 1908965) (lf 3457393)) (node (lf 32437539397643) (lf 68723839311931) (lf 132506990739632) (lf 128653330300956)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 14020102025498287898684) (lf 128655075131446)) (node (lf 97318524510351) (lf 16443416787) (lf 3473723) (lf 16912449614))) (node (node (lf 12013707411) (lf 66524279136297) (lf 66527500754985) (lf 3219847)) (node (lf 121506572230805) (lf 139100906021045) (lf 1099011914909499570) (lf 639011)) (node (lf 7046897705) (lf 14564270279) (lf 8658034753) (lf 131953878499386)) (node (lf 1080961229026328744) (lf 48934106603545) (lf 3293509) (lf 16107044954))) (node (node (lf 117110136316053) (lf 136901614297241) (lf 1630362445917470762) (lf 95667712540696)) (node (lf 87971266216078) (lf 4362592311) (lf 139104664576181) (lf 16643981347)) (node (lf 90067113590792198824411146) (lf 15906480331) (lf 3547567) (lf 138551351017536)) (node (lf 102816619585683) (lf 1810525) (lf 3359067) (lf 16107044965))))) (node (node (node (node (node (lf 1138823) (lf 16644874360) (lf 1138823) (lf 1138823)) (lf 8929061901273753084066) (lf 51133398294557) (lf 3539291)) (node (lf 47830433718291) (lf 136902151184553) (lf 129758144512202) (lf 10201186328)) (node (lf 105563922071704) (lf 1581121) (lf 9298276040563618513076) (lf 102266258800686)) (node (lf 129205167038635) (lf 183623744045126) (lf 3490073) (lf 737347))) (node (node (node (lf 13355901063) (lf 138554706460786) (lf 13355901063) (lf 13355901063)) (lf 16443154581) (lf 106993846205060452603936802) (lf 3539303)) (node (lf 10330573028832560988180) (lf 102816351084699) (lf 139104396091565) (lf 102265050841116)) (node (lf 1876137) (lf 1597507) (lf 136905574121688) (lf 102266795671606)) (node (lf 15906250925) (lf 63227757748243) (lf 3162419) (lf 16913031292))) (node (node (lf 112161729912970) (lf 101167352135846) (lf 1612345848116297766) (lf 3506547)) (node (lf 10537361555) (lf 35738221912093) (lf 64329148424243) (lf 11677319203)) (node (lf 127005875314855) (lf 1745101) (lf 139104597409980) (lf 105565599039546)) (node (lf 96768768688270) (lf 14832803989) (lf 3375425) (lf 15435874390))) (node (node (lf 12013756563) (lf 66524816023593) (lf 132506789404841) (lf 3359103)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 66528306159669) (lf 786467)) (node (lf 12416589993) (lf 58829979623499) (lf 3162371) (lf 13087801408)) (node (lf 32439284441139) (lf 136903762026649) (lf 3359055) (lf 1876064)))) (node (node (node (node (lf 1204363) (lf 131956831289446) (lf 1204363) (lf 1204363)) (lf 7852171315) (lf 105181121517887267174711324) (lf 3408225)) (node (lf 47832446984199) (lf 9150449853405433594024) (lf 1941613) (lf 10201374744)) (node (lf 417827) (lf 1441222253865320508) (lf 2039929) (lf 11677581358)) (node (lf 129204361715851) (lf 7584096335) (lf 3178789) (lf 1597541))) (node (node (lf 1138699) (lf 31339772796951) (lf 8929260084949279064226) (lf 3441003)) (node (lf 7969822190145161576596) (lf 103366643761306) (lf 9298226494919463764140) (lf 10469621788)) (node (lf 1026919682631073954) (lf 811075) (lf 136904768684216) (lf 12214452278)) (node (lf 8707709976289488486540) (lf 116562394103954) (lf 3473719) (lf 827470))) (node (node (lf 1204243) (lf 1515577) (lf 127558852821190) (lf 3309941)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 1666395090623021106) (lf 12482723875)) (node (lf 127005875298439) (lf 1630279) (lf 25636634686) (lf 12482953274)) (node (lf 132503030849709) (lf 1540279456911474758) (lf 3506497) (lf 16643981398))) (node (node (lf 15944596496403) (lf 101717107974297) (lf 136905372803241) (lf 3473791)) (node (lf 1319067) (lf 139100905971869) (lf 112434676557187077582389332) (lf 15435874339)) (node (lf 1400875) (lf 58829979607051) (lf 3293443) (lf 12885688384)) (node (lf 63225610002451) (lf 136354006204568) (lf 3490127) (lf 16241279072)))) (node (node (node (node (lf 1597587) (lf 131957099724906) (lf 1597587) (lf 1597587)) (lf 12685058227) (lf 121510263619740) (lf 3539297)) (node (lf 10268893319) (lf 32439015923739) (lf 110016824881924623227781164) (lf 131951596797976)) (node (lf 1466531) (lf 106115557171361) (lf 13872528070710125199448) (lf 11677769774)) (node (lf 8633913990596238000266) (lf 794701) (lf 3326245) (lf 15705071722))) (node (node (lf 11476770955) (lf 11437260579666835947558) (lf 893029) (lf 3342701)) (node (lf 1269787) (lf 35738222026805) (lf 1657395039200706664) (lf 10469810204)) (node (lf 30239724199943) (lf 1859779) (lf 14020102025498824900700) (lf 12214640694)) (node (lf 166030416928806) (lf 7852499029) (lf 3359035) (lf 16107044942))) (node (node (lf 82814444134824463330082835) (lf 35737953558553) (lf 127008761233574) (lf 3449251)) (node (lf 33537051025429) (lf 106115557187741) (lf 134156727894226) (lf 1597475)) (node (lf 1384489) (lf 12027736546106338197510) (lf 8658067521) (lf 15369453626)) (node (lf 132504104607917) (lf 1777753) (lf 3195205) (lf 1876058))) (node (node (lf 117108257235091) (lf 136902151184567) (lf 9150666052578913616040) (lf 85772107743256)) (node (lf 1269911) (lf 9298010295745849426076) (lf 136905641320661) (lf 16107044899)) (node (lf 58827831894059) (lf 761933) (lf 3449251) (lf 131954281152576)) (node (lf 133602945179827) (lf 1558296054712647706) (lf 3473751) (lf 15436914790)))) (node (node (node (node (lf 10134610055) (lf 133057014022256) (lf 10134610055) (lf 10134610055)) (lf 12416622741) (lf 8657838169) (lf 3408231)) (node (lf 12282159239) (lf 11584834533905444192282) (lf 139104127639757) (lf 10469269532)) (node (lf 1417379) (lf 106115490054320) (lf 136905641238745) (lf 131953073193006)) (node (lf 11879686315) (lf 50033618231379) (lf 3408175) (lf 16241942642))) (node (node (lf 11476885643) (lf 101717107957927) (lf 1941733) (lf 3482023)) (node (lf 50031738724379) (lf 33539064438813) (lf 16175169712) (lf 131951865233436)) (node (lf 100617059377319) (lf 1745091) (lf 139104664527037) (lf 131953610063926)) (node (lf 97318524477583) (lf 14832836821) (lf 3506491) (lf 737366))) (node (node (lf 14161191059) (lf 66524279136281) (lf 66528037642281) (lf 3375485)) (node (lf 121506572230797) (lf 103916399599773) (lf 133605831098546) (lf 1335374)) (node (lf 860201) (lf 15638012103) (lf 8657969249) (lf 133053390143546)) (node (lf 1080969475564880044) (lf 66526963769431) (lf 3342661) (lf 16241279066))) (node (node (lf 954848893111279762) (lf 106115288703129) (lf 1630362445917274154) (lf 100065759117336)) (node (lf 10805813401) (lf 4362592303) (lf 139104933028053) (lf 16644333688)) (node (lf 102816082665643) (lf 13758980237) (lf 3383707) (lf 639043)) (node (lf 133603213631667) (lf 53332555817045) (lf 3391835) (lf 16108003440))))) (node (node (node (node (node (lf 1204359) (lf 16912449637) (lf 1204359) (lf 1204359)) (lf 8929043885775664726162) (lf 68725718605901) (lf 3244381)) (node (lf 47830433718279) (lf 136902151184537) (lf 129758144512170) (lf 10201251864)) (node (lf 1335331) (lf 1441187619047702584) (lf 9150688575524852891828) (lf 105564793733166)) (node (lf 129204227498123) (lf 6510207053) (lf 3522841) (lf 1597530))) (node (node (node (lf 13356032135) (lf 138555109113976) (lf 13356032135) (lf 13356032135)) (lf 9002857885867424759956) (lf 106994141370980030466244642) (lf 3342697)) (node (lf 119307817394327) (lf 846779546229620890) (lf 132507057627309) (lf 105563585773596)) (node (lf 1482925) (lf 581699) (lf 136905574121656) (lf 105565330604086)) (node (lf 12684992653) (lf 63228026183699) (lf 3359031) (lf 704590))) (node (node (lf 11745222795) (lf 101167352135830) (lf 1612345848116068390) (lf 3539315)) (node (lf 10537361547) (lf 68723839311917) (lf 1666395641519816786) (lf 11678277678)) (node (lf 100617059360903) (lf 1876173) (lf 139104597278908) (lf 12482797626)) (node (lf 96768768655502) (lf 16443416725) (lf 3408193) (lf 15704342614))) (node (node (lf 14161240211) (lf 66524816023577) (lf 136904835915977) (lf 3383707)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 68727329415253) (lf 1335392)) (node (lf 15637815465) (lf 58829979639883) (lf 3187075) (lf 12885540928)) (node (lf 63225610018867) (lf 136903761928345) (lf 3408207) (lf 15435874400)))) (node (node (node (node (lf 1335435) (lf 133056342933606) (lf 1335435) (lf 1335435)) (lf 7852204085) (lf 139103053717661) (lf 3440993)) (node (lf 10256632912558071889926) (lf 9150418326558640242840) (lf 68727060930667) (lf 15369175064)) (node (lf 811043) (lf 1441222253865320504) (lf 66528306077785) (lf 11677646894)) (node (lf 129205167022219) (lf 794703) (lf 3195173) (lf 1876163))) (node (node (lf 2885902347) (lf 31339772698647) (lf 8929278099347788546210) (lf 3457387)) (node (lf 972878684850667668) (lf 846779546229620890) (lf 9298240007367613317292) (lf 10469687324)) (node (lf 1368103) (lf 1630403) (lf 1121530463204868280) (lf 12214517814)) (node (lf 1433647) (lf 7852433491) (lf 3506487) (lf 1876046))) (node (node (lf 1812127763) (lf 35737953558581) (lf 127558852821158) (lf 3252619)) (node (lf 12550627475) (lf 95509714830349899516968988) (lf 134706483716307) (lf 12483584058)) (node (lf 6715398561535624495238) (lf 56630687948871) (lf 8658067577) (lf 12482986042)) (node (lf 106114751783081) (lf 1540279456911474710) (lf 3522881) (lf 16912449622))) (node (node (lf 46731190542357) (lf 136901614297269) (lf 136904835670185) (lf 3506559)) (node (lf 1319063) (lf 139100905906333) (lf 112434676543674628493180980) (lf 15436374118)) (node (lf 32438747504683) (lf 112163810721930) (lf 3326211) (lf 15369502784)) (node (lf 92484965266054652776169490) (lf 136354006106264) (lf 3359063) (lf 16643981408)))) (node (node (node (node (lf 873787397950750854) (lf 133056611369066) (lf 873787397950750854) (lf 873787397950750854)) (lf 12148170901) (lf 138553297895580) (lf 3162467)) (node (lf 12282175639) (lf 11584834534455804051498) (lf 139104396091627) (lf 133051108442136)) (node (lf 1859747) (lf 106115557105825) (lf 13872528070710125199416) (lf 15369355310)) (node (lf 1417261) (lf 925773) (lf 3211559) (lf 16107044931))) (node (node (lf 10403045515) (lf 11437260579666835947542) (lf 958565) (lf 3285391)) (node (lf 32437539397651) (lf 35738222026797) (lf 132507057856689) (lf 15369207836)) (node (lf 56628540203047) (lf 1459221260487196738) (lf 14020102025498824900668) (lf 15369420854)) (node (lf 1360121175480811558) (lf 14564368595) (lf 3391803) (lf 16241279054))) (node (node (lf 10134659219) (lf 66524816023607) (lf 1908841) (lf 3506553)) (node (lf 10478164998020038606868) (lf 139101174472891) (lf 134156727894194) (lf 1335363)) (node (lf 3825541159) (lf 126457260597442) (lf 8658034801) (lf 126456320278586)) (node (lf 132504104607913) (lf 53332287348821) (lf 3227973) (lf 15435874394))) (node (node (lf 99516339658901) (lf 101717107875993) (lf 1925227) (lf 10200834072)) (node (lf 1269903) (lf 9298023808193998979228) (lf 136905641320629) (lf 16107462768)) (node (lf 58827026554891) (lf 893005) (lf 3482023) (lf 133053792796736)) (node (lf 102816485367955) (lf 1558296054712582170) (lf 3490135) (lf 15704342629)))) (node (node (node (node (lf 11208351879) (lf 136355548954736) (lf 11208351879) (lf 11208351879)) (lf 16443187381) (lf 1585337444088905816) (lf 3424615)) (node (lf 819738705199775878) (lf 103916399648939) (lf 139104127639725) (lf 10940022812)) (node (lf 1482915) (lf 106115490054304) (lf 136905641238713) (lf 133052584837166)) (node (lf 12684992683) (lf 63227757764691) (lf 3440943) (lf 16643981379))) (node (node (lf 13624369291) (lf 101717107957911) (lf 2007269) (lf 3359091)) (node (lf 50031738707987) (lf 68723570860061) (lf 16175136944) (lf 133051376877596)) (node (lf 96218610196615) (lf 1679561) (lf 139104664395965) (lf 133053121708086)) (node (lf 96218744414351) (lf 16443449557) (lf 3522875) (lf 786518))) (node (node (lf 10403111059) (lf 35737953542169) (lf 13282196226605860028456) (lf 3391869)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 2007157) (lf 1335382)) (node (lf 11879653543) (lf 15638143177) (lf 8657969217) (lf 136351925076026)) (node (lf 1080969475564880040) (lf 53332287348761) (lf 3162439) (lf 16643981402))) (node (node (lf 954862087250813074) (lf 136902151184565) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 12953329821) (lf 4228341815) (lf 139104933028021) (lf 16912449571)) (node (lf 96218878664843) (lf 15906611405) (lf 3391763) (lf 1597518)) (node (lf 133602945163411) (lf 53332555817037) (lf 3440987) (lf 16241279077))))) (node (node (node (node (node (lf 1335431) (lf 16913309820) (lf 1335431) (lf 1335431)) (lf 8929061900174174208146) (lf 68725718605853) (lf 3318163)) (node (lf 47832447000599) (lf 136901614182553) (lf 129758144315562) (lf 10201284632)) (node (lf 319523) (lf 11806492703664705601592) (lf 9298262528114529304756) (lf 11677491246)) (node (lf 102816082649227) (lf 7583948877) (lf 3244315) (lf 786499))) (node (node (lf 891803995751956615) (lf 1499191) (lf 133606435250403) (lf 3359083)) (node (lf 828750302635278484) (lf 103366643826858) (lf 139104127393965) (lf 10469531676)) (node (lf 1876141) (lf 614467) (lf 136905573990584) (lf 12214362166)) (node (lf 15906349229) (lf 133604958691475) (lf 3408183) (lf 737358))) (node (node (lf 11745222791) (lf 101167352037526) (lf 1612345298024710182) (lf 3178869)) (node (lf 12550643867) (lf 68723839311901) (lf 1666395641519816754) (lf 12214255651)) (node (lf 127005875364007) (lf 1876181) (lf 139104060407996) (lf 13087752250)) (node (lf 96218677297294) (lf 48934106587207) (lf 3440961) (lf 16107044950))) (node (node (lf 14161436819) (lf 94300641436780481642561560) (lf 136904835915945) (lf 3408255)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 68727597867093) (lf 1335397)) (node (lf 15637881001) (lf 50033081278475) (lf 3195139) (lf 12885606464)) (node (lf 32439284424723) (lf 136354006204616) (lf 3440975) (lf 15704342624)))) (node (node (node (node (lf 1597579) (lf 136354877866086) (lf 1597579) (lf 1597579)) (lf 7852236853) (lf 139103053652125) (lf 3490145)) (node (lf 10268893331) (lf 9150449853405299277976) (lf 68727060930637) (lf 126454038577176)) (node (lf 1368227) (lf 1441222253865304120) (lf 66528306077753) (lf 11677679662)) (node (lf 6862972516324592599178) (lf 925775) (lf 3260709) (lf 15436636262))) (node (node (lf 5033385995) (lf 34638307680279) (lf 827491) (lf 3506539)) (node (lf 972878685320454294) (lf 102816283967642) (lf 1974385) (lf 10469720092)) (node (lf 30239724216359) (lf 1663171) (lf 2072701) (lf 12214550582)) (node (lf 1360121175480811558) (lf 6241853525) (lf 3522871) (lf 15435874382))) (node (node (lf 3422773267) (lf 31339772813337) (lf 1044962122311188646) (lf 3375481)) (node (lf 12550627467) (lf 106115557187765) (lf 134706483716275) (lf 12885426211)) (node (lf 8486285992611741450374) (lf 47834057990151) (lf 8658067569) (lf 12483035194)) (node (lf 132503030849705) (lf 1540279456911376406) (lf 3547567) (lf 786522))) (node (node (lf 86321931657363) (lf 106115288719529) (lf 8855486620552901755048) (lf 3539327)) (node (lf 1319055) (lf 7084401006900703232156) (lf 112434676557187076642734132) (lf 15704342563)) (node (lf 58827026571307) (lf 1679437) (lf 3350935) (lf 126456722931776)) (node (lf 102816619602099) (lf 50033349713947) (lf 3408215) (lf 16912449632)))) (node (node (node (node (lf 1105927) (lf 136355146301546) (lf 1105927) (lf 1105927)) (lf 16443154611) (lf 138553297830044) (lf 3309923)) (node (lf 100615582834823) (lf 11584834534455804051482) (lf 132507057873101) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 106115288670369) (lf 13872528070710125068344) (lf 126455514972206)) (node (lf 7315234859) (lf 925793) (lf 3309867) (lf 16107724912))) (node (node (lf 11476787339) (lf 11437260579666835849238) (lf 1876195) (lf 3375473)) (node (lf 50029725442067) (lf 35738222026781) (lf 16175169768) (lf 126454307012636)) (node (lf 56628540137479) (lf 1646787) (lf 14020102025498824769596) (lf 126456051843126)) (node (lf 97318524510375) (lf 14832804051) (lf 3440955) (lf 16643981390))) (node (node (lf 10403094675) (lf 31339772715033) (lf 66528037642343) (lf 3187075)) (node (lf 1279072875734867994) (lf 103916399665309) (lf 134156727763122) (lf 1597603)) (node (lf 7046766631) (lf 109964519030918) (lf 8658034785) (lf 128655343566906)) (node (lf 864788446912544936) (lf 66526426882133) (lf 3260741) (lf 15704342618))) (node (node (lf 117108525703317) (lf 136901614297257) (lf 1630362445917470794) (lf 10939990040)) (node (lf 1237135) (lf 4362592315) (lf 139104664576213) (lf 16241680498)) (node (lf 58827831861259) (lf 14832738507) (lf 3514795) (lf 136352327729216)) (node (lf 133603213615283) (lf 1558295504352788506) (lf 3539287) (lf 15705350250)))) (node (node (node (node (lf 13355835527) (lf 138554572243056) (lf 13355835527) (lf 13355835527)) (lf 12685058197) (lf 1859683) (lf 3457383)) (node (lf 1253401) (lf 103916399648923) (lf 130307900154029) (lf 95667980976156)) (node (lf 1417385) (lf 106115489988768) (lf 136905641107641) (lf 136351119769646)) (node (lf 15906218155) (lf 63228026216531) (lf 3457327) (lf 16644595832))) (node (node (lf 13624500363) (lf 101717107859607) (lf 1892455) (lf 3391859)) (node (lf 50031738707979) (lf 35738221977629) (lf 132506990739632) (lf 136349911810076)) (node (lf 127005338443943) (lf 1745097) (lf 139104127525053) (lf 136351656640566)) (node (lf 792729753094504590) (lf 14564368533) (lf 3277117) (lf 827478))) (node (node (lf 12013723795) (lf 66524816023605) (lf 136905372803303) (lf 3416479)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 68727597867123) (lf 737315)) (node (lf 12416524455) (lf 1663051) (lf 8657838145) (lf 138550948364346)) (node (lf 1080969475564863656) (lf 66526426882073) (lf 3211591) (lf 16912449626))) (node (node (lf 954862087519248530) (lf 136901614280857) (lf 130307900334251) (lf 105563317338136)) (node (lf 12953329817) (lf 4228341807) (lf 136905641074869) (lf 16912769148)) (node (lf 129204361732267) (lf 14832738445) (lf 3490067) (lf 704579)) (node (lf 133603213598867) (lf 68725987057755) (lf 3473755) (lf 16242221170))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1672413c6650c31 0x20ae30e88298ca6 0x20b63f284570fd9 0x1a4a417c6650b85) (w 0x20c640e87e907c2 0x19422e6c5790b99 0x20d62e388338ca6 0x112a41bc30d0a2a)) (q (w 0x6243a74839884e 0x20ee17d82f70e22 0x166241ec1b10e21 0xbe4380483f8cca) (w 0x194c306484185f6 0x152a422c6511087 0x198a423c57b0cc6 0x152c30488498cca))) (q (q (w 0x16ce33285b29097 0x111c426c5750c3d 0x9240af8244909f 0x2126424864e90a3) (w 0x20bc2cc48538a96 0xcbc199848290ab 0x2166332863690af 0x6ba42dc189038d)) (q (w 0x514123485d826a 0x7ec153485f812e 0x1f6420086ba90c3 0x15ec2cc81b090c7) (w 0x2196336854a8b33 0x1d3c433c3970eb1 0x111c096824890d3 0x21b61cb877290d7)))) (q (q (q (w 0x1c8a437c2ff0e09 0x6c2438c2f705f2 0xbdc381487382e6 0x7fc00a487585f6) (w 0x195c2d148778226 0x21e612a82328b47 0x142243dc2b9060d 0x116c259487d843a)) (q (w 0x186642c861890ff 0x21660e18039090d 0x150a440c2110401 0x170a441c19d033e) (w 0x16740d948858b66 0x222624a84b6910f 0x135a445c1470899 0x1254241488d89e2))) (q (q (w 0x224613d812a911f 0x224e32e865f0c15 0x22563c086dd0029 0x1ca436480450029) (w 0x15ec32d48978e02 0x226e17b830a9133 0x172c44ec6110c1d 0x17a631d85e8913f)) (q (w 0x17aa450c1d50641 0x15cc2d445eb8c22 0x197432f85c49147 0x17e2453c30b114b) (w 0x22ae30488a98cca 0x16d2456c5770b75 0x22b430048af8cbe 0x1d0c2af874e915b))))) (q (q (q (q (w 0x22ce2a987ee9163 0x22d63e7855f0ed1 0x1b863c286e10029 0x5245bc8a90cb5) (w 0x5245cc6ff0f46 0x52368c7630da2 0x52372c6e50f12 0x176a45dc7470d9a)) (q (w 0x22f62c983350ade 0xc7a334c6690a95 0x22fe17385470346 0x702448c2811121) (w 0x15d42cf48c1828e 0x52462c1b31187 0x231e1a486e98dd2 0x170c2d2c6650b49))) (q (q (w 0x16b2465c2371193 0x10f42a045778aee 0x194c2f848cd8876 0x234633285ec919f) (w 0x1b2400a48d38c9e 0x18ec33548d58e52 0x6cc2cfc54b0b3e 0x16862bc85a091af)) (q (w 0x72418f48d98366 0x92246ec2e711b7 0xf6c39f48df828e 0x1822470c7310e5a) (w 0x197c32e48e391a2 0x239e0b0812a91cb 0x1fb2474c82f0bd9 0x23ae398876b04aa)))) (q (q (q (w 0x45c2d886590b19 0xb3c0e6812a8b1b 0x1cd436487010b63 0x1c32476c1a10e46) (w 0x1d2c3e086dd0b62 0x1bfc44845b18342 0x23be16882d5100e 0x1c84478c1c90255)) (q (w 0x2242479c8070dfe 0x1c8c39a86c905a2 0xc040e487028d93 0x1b343a987231122) (w 0x23cc0e687208d9b 0x1f0436e812a8e07 0x1f062e883348dbb 0x23ce0888113054d))) (q (q (w 0x23d621d843d0a85 0x4aa448c8f31122 0x224437fc8070dfe 0x164a479c27b0502) (w 0x71a2b7c1170ade 0x8ec00a8593806a 0x5ec15582a700c6 0x23e6278852691ef)) (q (w 0xa9a478c1cd11e1 0x23ee168831b0336 0x14ac21e84f511cd 0x1352473c10f0a4e) (w 0x23fe21b88fd887a 0xa9a480c2d50551 0xc2a481c2a90076 0x114385489f913e)))))) (q (q (q (q (q (w 0x33c06686e0920b 0x24260c481c0920f 0x1caa485c3010e09 0x121a486c76505f2) (w 0xbe4398490f8312 0x74418d49118ed6 0x245645785a69227 0x135248bc239052e)) (q (w 0x109c242491989e2 0x178e33285e29237 0x17bc2fdc65f0bf5 0x207a48fc3f3123b) (w 0x207a490c81108be 0x148a491c72103a2 0x15343f6492589e2 0x156c3f649278aa2))) (q (q (w 0x155c3bb49298aaa 0x15643f6492b8ed6 0x1cfa495c92b0abe 0x17ca496c7310aae) (w 0x20a42d4492f909a 0x20a60e9831e8b53 0x44c121493185ce 0x84c1214933821e)) (q (w 0x23c6499814711e2 0x71a499c14708a1 0xe7c3ea4935828e 0x1b0249cc80d126f) (w 0x198a49dc2b9056e 0x198e2a5830b105e 0xb1c390482f858e 0xccc229493d8d3e)))) (q (q (q (w 0x164c155493f865a 0x1c2400a4593830e 0x36403f46c58d8a 0x5206cc0570786) (w 0x1f9a36dc77d0db6 0x85403f47098842 0x1f942ab880e9283 0x10dc21e84d29287)) (q (w 0x53e087814e928b 0x7124a3c1610979 0x19b24a4c13b039a 0x155c40e466d8c22) (w 0xa9a4a5c9290fd2 0x14924a6c2cf03de 0xf9a4a7c439087a 0x9124a8c341068e))) (q (q (w 0x2556048895383f2 0x18e24abc35d0979 0xf6c38f49598aea 0x101c3e7495b8e1a) (w 0x121a4aec6b10fde 0x189a4afc19d034e 0x115425e46278cca 0x258e0b9829892c3)) (q (w 0x259608f81250519 0x16dc4b3c6530c81 0x18f24b5c4c712d3 0x122c25d496d8cca) (w 0x25c60b384bc92df 0x25ce08f81250515 0x25d629b88a50611 0x25de39781350fa9))))) (q (q (q (q (w 0x25e631f865f0b4d 0x146244cc8990c79 0xe5c3e3497b8c9e 0x14dc2b9866092fb) (w 0x10ec25545738ca2 0x84410c82a88957 0x6d42d482328ca3 0x16a62d481b48cc3)) (q (w 0x25fe0f481730cc1 0xaa4157819d0321 0x260e32b85629303 0x261608b80010b16) (w 0x145a0b7c16f02ea 0x197c31f498789c2 0x262e4b6864e9313 0x111a4c6c1730369))) (q (q (w 0x197c30d498f825a 0x264626584470c7e 0xc2a4c9c3bf00fd 0x242ac1b110aa) (w 0x12f22b1c5650ac6 0x137429a456583a2 0x265e26f84c8932b 0x166a4ccc19b0325)) (q (w 0x26762da899b8cbe 0x267e12982550d2d 0x1c7a4d0c2f30635 0x16f24d1c75d02e6) (w 0x137c29b45798af2 0x269609a84468b7b 0x10ae08a84370855 0x1d3a4d3c5750b55)))) (q (q (q (w 0x26a60f081e9055e 0x26ae01d803d0911 0x23ac12d80ff0d11 0x1fa24d6c7ed044e) (w 0xe424449af871e 0x95418649b1806e 0x26d61cb87b29367 0x25ea4dbc8450a31)) (q (w 0x125424249b988ae 0x18e42ba85c89377 0x137415885448aeb 0x245648a82328c73) (w 0x1a4a4dec4950a81 0x9543cf49bf872e 0x26d43d449c18ec6 0x27161de85049387))) (q (q (w 0x1512464c8c90469 0x266c31f49c7842e 0x272626e85448c7f 0x18ec31649cb87f2) (w 0x151c1108540939b 0x6740d081c2939f 0x274e0ae81c293a3 0xa5a30fc9a70c3d)) (q (w 0x5cc23d49a783d2 0x275e32f862893ab 0x9bc18d49d98b4e 0x2776245854693b7) (w 0x194c31549df8562 0x15e414a46418c82 0x278e23084b693c3 0x151a314c99b0c51))))))) (q (q (q (q (q (q (w 0x137428b499b8782 0x15c42cd81b093cb 0x279e04386888ae3 0x1ee24f4c30d0cfd) (w 0x4444c049eb89be 0xb542a24981855e 0x27be096823693db 0x1dda4f8c48d0a71)) (q (w 0x194c30e49f384b6 0x27d61dd83488c3b 0x11c24fbc12503bd 0x27e625b84bb02ca) (w 0xd224fdc5a9046d 0x15c42da49fd86b2 0x16d608f828e8ae3 0x18f62bd863d0989))) (q (q (w 0x148c295821d0a0d 0x28061ef851693ff 0x47c0ed4a0389be 0x169431b41db83ba) (w 0x111430f823683bb 0x281610882888c3f 0x71a503c1650a55 0x273423d4a098316)) (q (w 0x1a0433b80149417 0xc8410c831e8cef 0x48409281d9141b 0x15ec32d8538941f) (w 0x44c185d08af7 0x1ac01485d1866a 0x2612014c0a300da 0x14220f1c1e303ce)))) (q (q (q (w 0x524c1c53d0442 0x58c14641198232 0x922508c31f063a 0x11542924a1383f6) (w 0x285e0fd82ae942b 0x45a50cc2d10555 0x68418e48bd917a 0x15c414c4a1b8642)) (q (w 0xac42a34a1d82e6 0x28861de8540943f 0x10a2511c5a90471 0x157c3bc4429886e) (w 0xd641ab4a258aa2 0x227e44f841c944f 0x105620a8343082d 0x149a20bc3c109a5))) (q (q (w 0x136a514c52302ce 0x7c41224a2b83f6 0x152c4248516945b 0x1072517c4df1093) (w 0x17ec3334a319096 0x28d62a583f11467 0x174251bc55107fe 0xc222e8c36106ce)) (q (w 0x17e251cc553058e 0x1cb22bdc3f10af6 0x12e22fcc72f073e 0x123423b4a3b83aa) (w 0x28fe22f84bc947b 0xc32520c1010639 0x18ec2ff4a4384ca 0x18b623e83f10c5a))))) (q (q (q (q (w 0x5f4095463b86ca 0x29160a4813f002a 0x291e10b8221054d 0x71a524c3ff07e9) (w 0x22ac20e49d393a6 0x190a526c3f31497 0x293e30084c50c22 0x17d2528c1fb09a9)) (q (w 0x294e11a85778aee 0x17c432985e70705 0x194e1c687108bcf 0x210c20e4a558e16) (w 0x118c22645f18be2 0x176c19a48438286 0x295e1f0841c8bb7 0x28c252cc38d0e15))) (q (q (w 0xba418e4a5b87f2 0x152c33685f494bb 0x197c305841c8cdb 0x199c2a54a5f8cba) (w 0x298e2048a3094c3 0x29960a08275048d 0x2902533c3ff1461 0x197c3334a6985a6)) (q (w 0x14cc32ec54b0cba 0xe161c285da8ccf 0x17b42238231079d 0x182430886650c42) (w 0xba452042318c1e 0x183e012844c8bdb 0x21da2fac6110be9 0x15e43374665831a)))) (q (q (q (w 0x29b62a5829b14d7 0x19bc2d7c5cf0b5d 0x96c537c54b046a 0x9e42934a71810e) (w 0x29d615e829694e7 0x8e253bc1d50635 0x840a74a798b5e 0x1c4253dc243048a)) (q (w 0x110253ec71b072e 0x58c1234a7f88ae 0x183446783cc9503 0x2a1613782429507) (w 0x922543c0610489 0x14aa544c4530046 0x2a2e233844d02be 0x1352546c1430899))) (q (q (w 0xcd2547c4f503e6 0xe4419a45d58baa 0xe4632486350bae 0xd5a2ebca4b07e1) (w 0x292e225844d004a 0x1502548c45f0a45 0x24f43824a9389e2 0x2a560b0846e8e0b)) (q (w 0x135a54bc4dd0a6d 0xcd254cc4f503e6 0x107c26945d98bb2 0x136c10b85089537) (w 0x19ac2a54a9d89a6 0x180630886008cd7 0xdb2535ca6b0a95 0x2a7e2428483007e)))))) (q (q (q (q (q (w 0x120a535ca6b052d 0x2a8e20f8aa186be 0x28ce2a58a3307e5 0x2a9606382d30551) (w 0x12da553c4550971 0x841214aa988be 0x9cc2934aab848a 0x10ae199842a955b)) (q (w 0x10a24a0c0591281 0x44c1034429822a 0x536087814c840f 0x14121d5c3310755) (w 0x10f42834505887a 0x10b608a842c8a0f 0xd5a1aac32d06a9 0x44c1024357865a))) (q (q (w 0x63e088818e840b 0x6420c9c1110325 0xcbc1b641918222 0xea619883a886db) (w 0x140a0a8c10f02a1 0x44c1014503887a 0x80608982008407 0x142243ec43d10f9)) (q (w 0x10ec2544509887a 0x11be21c846e8953 0x12b2239c43908e5 0x10e423844ad8876) (w 0x2206089888088e3 0x26624e2c43d1389 0xcb451349998222 0x260e1e08982944f)))) (q (q (q (w 0x1172276c43509d9 0x10d4277445d8862 0x13ae21a84ea89df 0x4e20f6c10b03d9) (w 0x10cc2494139820e 0x5e608481788927 0x108a1a9c32506a5 0x4342124423821a)) (q (w 0x1b2613886c8884b 0x2992504c0451411 0x155443f4a65812e 0x21ee17b887a90ff) (w 0x23ca43cc2f910f1 0x9c436648ef91de 0x23c618888f08d9b 0x245a479c1111489))) (q (q (w 0x4240b7491785fa 0x174619385d082df 0x23da44fc55f113d 0x15ac00048f78236) (w 0x15b62b680008ad7 0x22b3c5670001 0x15fc02940018ad2 0x14e2be80528ad3)) (q (w 0x45a2bec58b022d 0x164408b457f8b1e 0xcd62e98334822f 0x15822a5c66f0a95) (w 0x197c02945618ce2 0x160e308858280a7 0x16122b4c6110ad1 0x173c2c445858b9e))))) (q (q (q (q (w 0x162e32b86148b13 0x16022c7c6570bb9 0x19642b345818cae 0xcd632c83348acf) (w 0x1752000c64d0001 0x18d42bf45918c9a 0x15ae303856a8aff 0x15b22e7c6070bb1)) (q (w 0x43c00a456d8b82 0x47608e8014821f 0x5208ac1150029 0x44400a4105820a) (w 0x44e08980148223 0x5208dc11b0029 0x1b9c00a45c18daa 0x175637680148ba7))) (q (q (w 0x522ecc6f70029 0x1a7400a45dd8dea 0x184637d80148c0f 0x4aa00ac6f10029) (w 0x340954007800e 0x46008812a801b 0x108a095c6d70255 0xcac21244238656)) (q (w 0x108e2178422884b 0x1ba2212c42f0849 0xccc21446158f1a 0x10b621b842c8c6b) (w 0x452326c43d1305 0x1b4c08241158666 0xc8e19185c0820b 0x4aa2e0c78b0ba5)))) (q (q (q (w 0x1e3c2ea412b8f1a 0x17563cd85d88ba7 0x181a2ecc7970bb9 0x1e7c30845dd8d52) (w 0x563c980148c0f 0x2242308c55310f5 0x1544533465785aa 0x17962fd85e48cb3)) (q (w 0x135232fc0bb14e9 0x1c089466f80ce 0x19bc1d54671801a 0xadc184466f89a6) (w 0x1b4e2fd8a608d3b 0x12ea36ac3651469 0x116445e46d786fa 0x1ba601d81908dcf))) (q (q (w 0xf32376c8470b85 0x105a378c51711a6 0xee426d4417876e 0x24741fb43b989aa) (w 0x12f40d184aa8deb 0x69c25446f7896e 0x31c15446fb8a8a 0xb16162856e8f17)) (q (w 0x224604d80990229 0x14e2469c3991535 0x1841d548a7914e 0x28d6376830c9307) (w 0x3400880070d89 0xa0413d81d3148b 0x299e38a831d063e 0x114253ac39909ad)))))))) (q (q (q (q (q (q (q (w 0x2641224a9b825a 0x229a558c1fd155f 0x229e22f84b70916 0xfc2559c2d50a8d) (w 0x239430d45e58bca 0x22de45b83f2956b 0x2ade1f9891d0799 0x15ea378c0870de1)) (q (w 0x188255cc48d06ca 0xd3422083f10c02 0x1bb451c4abb86ca 0x9f41418a44957b) (w 0x1bb41844abf8e2a 0x2ec45b85369583 0x173418748b7857a 0x197c26183f29587))) (q (q (w 0x126425d4ac58a6e 0x26c04c86c4958f 0x2b2e04383cc9593 0x1bc2566c01d021d) (w 0x15cc28b46f184b6 0x107c26e84c48ae7 0xc2431c8516959f 0x17dc46885cd0c9e)) (q (w 0x11dc4e685f295a3 0xd941a684210796 0x101c45b4ad3873e 0x2b5626f8720916f) (w 0x1246248848f1179 0xc8418e81a103b1 0x74c168831e917b 0x15b42f0835295af)))) (q (q (q (w 0x13ec37d85408bc3 0x2b6624c84b88df7 0x2b1620380bb1589 0xfc256dc2210a8d) (w 0xddc2414a4f949e 0x291638a8a4495bb 0x22c56fc5d10705 0xf2c1e783a10736)) (q (w 0x19a443288cf0bd6 0x1034207834895c3 0x2b9620f84ca95c7 0x2b9e25d81a10a8d) (w 0x2882319c56f0c65 0x227420e4a218776 0x3ec07f870495d3 0x2bae1a783828e0b))) (q (q (w 0x1352576c4270905 0x50c1234aef89f2 0x1644302840a95e3 0x164652f85368817) (w 0xd6e229835b0899 0x1072302c2d50555 0xadc44f4a5f9506 0x2bce204841c9507)) (q (w 0x109c5768377153d 0xaac1098204953f 0xd744444af5855e 0x32e06582aa95ef) (w 0x197429b4af9831a 0xae4376889a95f7 0x2bfe1a683ca95fb 0x2c06154819b0dd1))))) (q (q (q (q (w 0x122424181830959 0x2c160c182aa9607 0x118437b4b0785a2 0x7ec1214b09867a) (w 0x2c402a807e9617 0x18e41844b0d815e 0x92c1844b0f9092 0x2c4e139831a9623)) (q (w 0x53258ac8930a71 0x12842a04b17804a 0x113458b844a9633 0x91c1088206962f) (w 0x26c0a58b1b8492 0x2c7e1e98526963b 0x2c861848a310496 0xe0a591c24b0619))) (q (q (w 0x11a41a44b25869a 0x112c1ac8a4a964f 0xf941f183489653 0x2cb614283209657) (w 0x27fe19f846913fd 0x151a597c2850a55 0x1512598c49d05ba 0x812599c4fd05b2)) (q (w 0xa9c59ac2ab00c6 0x19a44b384c4966f 0x2cee0b184bc9673 0x149a59ec1f90491) (w 0x7bc1544b3f84da 0x8842834b4185ae 0x127417685469687 0x2d1e13b852a968b)))) (q (q (q (w 0x58c2954b4988ce 0x2d2e24a846b0972 0x1b125a6c4fd1489 0x22ac1fa4b4f83f2) (w 0x8c51348ab883a 0x2d4e1cf8afe96a3 0x13d459f466d8cda 0x2d565458b16967f)) (q (w 0x1512453c2b9114d 0x22743174b57834e 0x2d6e0fd82a896b3 0x2d7627a81f709ad) (w 0x19ba5afc4a30a85 0xb4418d4b61883e 0x2d960fd8a7a96c7 0x2b125b3c3d30cb1))) (q (q (w 0x5942374ac5857a 0x2dae26e852496d3 0x64017804d0bc1 0xf341e583f107e6) (w 0x2db60cf818e8bc3 0x53a5b7c4ff0a4d 0x13ba5b8c46b08be 0x2dce26284cb0416)) (q (w 0x2b2a5bac49d0a85 0x9e45aa4acb87ba 0x1bec1a44b778a56 0xf2c00c83528df7) (w 0xe7c2f04353879a 0x18f620f863c8bc3 0x177a422c8450839 0xb8c52245df866a)))))) (q (q (q (q (q (w 0xcfc2094b7985ce 0x1164098844296f7 0x116616a82a68263 0xc72261c4c30469) (w 0xa145204b7d84e6 0x2e061bb89f496ff 0xfa25c1c3b71525 0x28841a44b85876a)) (q (w 0xf9a57bc49515ee 0xf9a5c3c33d0686 0x84c1004b8986ba 0x12ec0d3831e9717) (w 0x3f418f4b8d83a6 0x2e4604a8244971f 0xaba5c9c4631475 0x87c0584b9583fe))) (q (q (w 0x234445485e0972f 0x2dda2f0c41d0c12 0x17d43214b9988be 0x119c143852a9737) (w 0x2e7e1a184a8973b 0xf2a5d0c39f0799 0x21dc1544ba3873e 0x137c1cf86f0974b)) (q (w 0x26e642389b8974f 0x2ea61f8891d07a1 0x1c7a5d5c8ad0531 0xac43314bad87be) (w 0x2ec60f08242975f 0x149a429c8530a31 0x13f42a24bb389fa 0x291427e852c976b)))) (q (q (q (w 0x12f425181d5157e 0x74c5a6452d896e 0x2d365bc84bb0a86 0x128c25a8abf0635) (w 0x14b42358b79169a 0x291427e85248a5b 0x2d360e981d5157e 0x150a5bcc4f90a89)) (q (w 0x15e414c4bb789f2 0x2eee141852a9773 0x12da5dec56b0c95 0x2efe25085410a36) (w 0x10725e0c1a30a85 0x141a58ac409162a 0x2f162928bc3877a 0x2f1e090812503b1))) (q (q (w 0x2f262a484df0ae5 0x1c325e5c0bb07e5 0x1840874bcd87ba 0x5242144bcf8042) (w 0x1caa5e8c189038a 0xe5c3984bd3871a 0x1d0416f86a097ab 0x1cea5ebc3ff0802)) (q (w 0x10045414bd9872e 0x2f6e0c382aa9507 0x6c25eec38f0e75 0xe343984bdf82d6) (w 0xb1c204889e97c3 0x2f965ea873a97c7 0x1cfa5f3c38b0e75 0x6241574be984ca))))) (q (q (q (q (w 0x2fb615b889a97d7 0x18425f7c4270911 0x116c2484bf18dda 0x2fce0c682ae88b7) (w 0xaac5fac213055d 0x4400688d497ef 0x7440e04bf98e6a 0x2ff62008a4c97f7)) (q (w 0x134a5fcc00717f1 0x1cba5ffc3bd076a 0x6241554c0187fe 0x30162138bfe9807) (w 0xeaa603c1cb0385 0xe7c48f4c09876a 0x26640e3491f9746 0x64c0e04999838a))) (q (q (w 0x303617585449817 0x260a607c13f0899 0x23444bd4983876a 0xd342f38b5292f7) (w 0xe7c37a8b528bcf 0x30460fb82a68deb 0x304e06780cd11a9 0x1224242837906d9)) (q (w 0xfac19f83ec982b 0xfb639a8bf887d7 0xc725fcc2810641 0x30661708c1784f6) (w 0xc7260dc1ff0551 0x5840a84c1d85c2 0x7dc27a84d4983f 0x308e09f81c09843)))) (q (q (q (w 0x309616882cf07d9 0x309e1558063054d 0xfc2614c1a10975 0x16840d84c2b923a) (w 0x3840d28042985b 0xa041f64c2f81be 0x74425d4c3184f6 0x30d609681b29867)) (q (w 0x12ea61bc2170409 0x18a40d74c398396 0x236646c86229877 0x1d3a61ec5a10369) (w 0xe3c3d44c3f90e6 0x310e10982f49883 0x9041574c458342 0x232e465830c988f))) (q (q (w 0x802624c05f0225 0x312e26d84d3042e 0x1fa2465c2531195 0x61c57a4c4d9882) (w 0x314622f8564989f 0x314e1cb84bd0f65 0x71a62ac147048d 0x40a62bc111021e)) (q (w 0x5840a64c5983a2 0x1f9a62dc44b08a6 0xa5a62ec74f02e6 0x267414a4915922a) (w 0x12245b68482933b 0x6c4314847a96db 0x231646285b88c53 0x174a62fc35d08a1))))))) (q (q (q (q (q (q (w 0xdf42094c61826a 0x31962a2854318c7 0x200a633c1e90991 0xf4c2914c69929e) (w 0x31b64c484c898d7 0x8ca637c16b1879 0x10bc4c24c7183d2 0x74c5b1432b8656)) (q (w 0x31d64eb861a98e7 0x6d263bc44708fa 0x7c229499d933a 0x12ec3ac4c79803a) (w 0x31f60b1897098f7 0x225263fc4f109a5 0x2ec2640c09b0132 0x6bc14a8bb1825a))) (q (q (w 0x3122641c5a10af2 0x321612382430136 0x1faa643c1350fc9 0x117c2264c8989ae) (w 0x47c0ae89a09917 0x90c04d814f0242 0x24c37049a1848a 0x129c2a34c8d811e)) (q (w 0x324621087d6991f 0x324e0e382a30491 0x2de05b806b01a9 0x12da06ac421098d) (w 0x13c43374c9588d2 0x150a64ccbff192f 0x10e4338849d05ba 0x28a429188810422)))) (q (q (q (w 0xcc40338c990a4e 0x326627884d509a6 0xde624283790911 0x1d9264dcbff0cdd) (w 0x327e3b58c9d8716 0x32863d9838d0fd1 0x6ba651c6590f4d 0x242c392459f8b3e)) (q (w 0xc8417a490b9082 0x4d446b4ca581be 0x32a61c58772994f 0xd22643cc870e61) (w 0xb1c3584cab86f2 0x32be0b18524995b 0xdb2658c4990909 0x69c24482ab007a))) (q (q (w 0xf60c18379090a 0x220451482110ce2 0xcc426a80670a4e 0x134c64d85230872) (w 0x327e64f87729937 0xae44f0c9e10a95 0x5e42b585969967 0x3400385d482f3)) (q (w 0x72400345978ffe 0x1c45d4cb5839a 0x1cba65bc753001a 0x31ea65cc74d05fa) (w 0x43c0e04c7b871e 0x4ac00680070222 0x61c02281c29977 0x3e415081c2997b))))) (q (q (q (q (w 0x3fc0238093063e 0x32f430a8cba997f 0xe2c3fd4cbf997e 0x1f8c25c8cc18f5a) (w 0x32fc00884390876 0x330e1ed8a4c997f 0x70c0e080351599 0x2b361cf8a4c806b)) (q (w 0x32fc16880ff063d 0x291265fc28104f6 0x331661282d10602 0x9c465f80ff063e) (w 0x1cc265fc28104f6 0x33261388cc797a6 0x1d22665c0f50385 0x31ec3a44ccd871a))) (q (q (w 0x3fc18f81a718f7 0x33460088cb6999f 0x332417e8753199e 0x32fe140827b197e) (w 0xbfc61881c90e01 0x309a664c27105fa 0x23c06680f90372 0x10f41a3866e999f)) (q (w 0x81466ac43719a7 0x335e09582a90ce2 0x44c1534cd9999e 0x1f8a66dc0cf0222) (w 0x337e3fd8cdd872e 0x333c66c8cdb196a 0x9c40e4812b03a2 0xc4418b828104f6)))) (q (q (q (w 0x333e65f8cc90d9a 0x2f92533ca6714f9 0x299c1808c3115ae 0xc4466486cd199e) (w 0x1b361388cbf062e 0xd2533c0cf0555 0x4465d4cbf984e 0x32fe65f82aa9977)) (q (w 0x68447b4cc982f6 0x150c1e0850491ef 0x1b4266cc547199f 0x1db4003800d0022) (w 0x51404b824899b7 0x13541dc887c99c3 0x338e02386d090fb 0x1dac672c38d0ec9))) (q (q (w 0x114023811c99cf 0x33ae0cf84ba99d3 0x442671c04519c5 0x7040e2817d008e) (w 0x1b346734ced8396 0x2116422851699df 0x1b42678c3db0ecd 0xaa2679c0cd019e)) (q (w 0x243267ac2af033a 0x21bc3a14cf7871a 0x33e61ad835690df 0xa9a67dc453003e) (w 0x1d9a67ec485034e 0x113267fc76f069a 0xd343b24d01884e 0x8641534d038ece)))))) (q (q (q (q (q (w 0x341e03284d69a0b 0x34260b1815f0381 0xb7424e8ccf1661 0x333e1a584529663) (w 0x1dd24f2c83313c9 0xe7c6614d0b89b6 0x213c2ff4cc38a92 0x343e07582a89a1b)) (q (w 0x2cda688c2110432 0xedc1d54d1385ba 0x151468bc4d71a2b 0x266e4cd85049a33) (w 0x1d3a5abcb570a81 0x5fc4cc4d1b999a 0x7e468d4d1d838e 0x347e1248cef05ee))) (q (q (w 0xbec43a8cf51489 0x8ec13a826b19de 0x104c2a04d219a3e 0xd141a3843b05ea) (w 0x3e400880fb087a 0xabc15481bd02f6 0x34961c687b89a47 0x30e2693c38d0f69)) (q (w 0x12742424d298946 0x1d3a696c17f1a57 0x1d2417b8d2f871a 0x347c11d8d211a46) (w 0x9ac67782f70d9a 0x72c4334d1f84ea 0x1140be81c30e9e 0x5140238d1c9a43)))) (q (q (q (w 0x348665b8d211176 0x348e0bd89d10555 0x34c6157823b038d 0xd0421c844d06a9) (w 0x5140038027086e 0x4ac698818718ae 0x9e13a826b1a46 0x11436d838d0dc9)) (q (w 0x34840138355808e 0x9d41358cef05ee 0xbec52a40279a3e 0x9e0138d1f99de) (w 0x348667782f917a5 0xbe40138731004e 0x58c006402799de 0x61c0e186511a46))) (q (q (w 0x1c8c39a889711aa 0x254049808f1082 0xbe417d82f7004e 0x844682402799de) (w 0x1b3469089109083 0x140e4cd85029a0b 0x1b024cdc38d1369 0x71a360c3ff0802)) (q (w 0x3332690cd05028a 0x3346664d33819e 0x34de1c686da9a6b 0x1b92699cd331a6a) (w 0x34d63a780cf019a 0x33bc17b8d211a66 0x3d40134d21804e 0xe3c2ec4d219a42))))) (q (q (q (q (w 0x347e6908d1e9a73 0x18340fd89e509ad 0x256c1cf841d0e3a 0x92c2a483990e1a) (w 0x1c3c20082790e3e 0x31c34f8d050e22 0x33bc17d802710ea 0x27944ad8a4c93cb)) (q (w 0x424f2c7110802 0x330a690c0cd0ea6 0x1f8c3e987ff0802 0x1c50988030d6a) (w 0xbec5228095028a 0x34ee08782489987 0x44465b80c71985 0xbdc0958d210dba))) (q (q (w 0x2792661c03b0166 0x1a7c38780b30a92 0x330c0bd82fb018e 0x9ac13c82751a3e) (w 0x279667780271a0a 0x21d40a28ced10d1 0xbdc002800913ca 0x9ac13c82751986)) (q (w 0x347c67780271a0a 0x66c17b8c7a93cb 0x9e413a8cc3033e 0x33bc0138d0504d6) (w 0x5ec3624c7b9a3e 0x330c4f28c7b019a 0x9e41358cef05f6 0x347c01d8d0504ea)))) (q (q (q (w 0x15245fe49e5804e 0x330e1c586aa98f7 0xe2c3ec4d1f8d76 0x1a1a69ec7a71a43) (w 0x21ba69fc7dd07c2 0x12f44cd486f90ea 0x3506426844490eb 0x1c926a1c2110491)) (q (w 0x21c6438874305fa 0x32de65b82fd07d9 0x35163a784010d45 0x441f682fd0ea5) (w 0x352624a84b89a8f 0x704023815f02a1 0xa8418f4d4b8386 0x10745ac847c9a9b))) (q (q (w 0x2d662a4840106ca 0x1f926a7cd270fd5 0xe343d64d51871a 0x1dc417c87389aa7) (w 0x355e1c687ce9aab 0x1e226accd250fdd 0x1a6adc77d071a 0x26ba6aec27d0506)) (q (w 0x31da6afc9c31336 0xbe444b4d618842 0x338e0d6804719c6 0x244269cc1d11a71) (w 0xbec5224d63871a 0xc0455f4d6599b6 0xa0c13e827307da 0x359e28e84be957f))))))))) (q (q (q (q (q (q (q (q (w 0x1e9a2f2c5e50705 0xc043974d69871a 0x12f439d4d6b8e1e 0x1c4418087309adb) (w 0x35c61c586829adf 0xe343db4d7387c2 0x1f7a6b9cd731aeb 0x35cc4184d778812)) (q (w 0x1b046bb86ae9063 0x27ae4f587b49ae7 0x21126bbc3971039 0x15245d34d798a92) (w 0x8c420e4ba787be 0x1cec180871a8463 0x1cb4180870c9af7 0x35fe2e883f49afb))) (q (q (w 0x2e826c0c4f10a85 0x108439b45f18be2 0x116c51d8d7a9b07 0x20cc29c85190916) (w 0x1074305860d11ca 0xac42b984e909ce 0x1cfc0b38163063e 0x92c4858549051a)) (q (w 0xf7439986c70e4e 0x35f44f2867b1ade 0xc7c0cd82aa8ae7 0xa0c55f8c251b0b) (w 0x15cc3a04abf9216 0x58c18f82d517ae 0x242c3288abf051a 0x15ce3978d6f13ca)))) (q (q (q (w 0xe6c30488a91afd 0x31ec55fc41d0742 0x31c00b86a10802 0xf742b980b31826) (w 0x1ccc6b7872f0e56 0x27942a4867b0d8e 0x174438545739afa 0xe6c30488a907ea)) (q (w 0xf7455b841d0742 0x21c36187130a92 0x2cc6be89e50cf2 0x33c36280171ad6) (w 0x35bc06685730602 0x1c4c2008d6e8e27 0xc040638d6b0d3e 0x31f452247138ae6))) (q (q (w 0x19441808a7d15ae 0x15ce38985731216 0x1c4e12d83df1791 0x331252fc54914bd) (w 0x35ea5e4c90b059e 0x2f246b781d5072e 0x15cc4858321063a 0x2bc4c980a68ae7)) (q (w 0xc725e4c0931327 0x1c3668c25859e 0x7340e486930ff6 0x31ee2b98ce503a2) (w 0x32d41a389511619 0x2546366831d059e 0x15cc63d8c9d1ae2 0x302437a8d0a961b))))) (q (q (q (q (w 0x1dbc67780af06ca 0x1d9433f87670ee2 0xa8c150831f0ed2 0x840a480f90166) (w 0x70c0e2818917a2 0x2f460238009000a 0x32d2586c573161a 0x31ee18e894f059e)) (q (w 0x31ec4f2868d1ab9 0x145e44c7b8392 0x52420f845298fb 0x8bc3b789670996) (w 0x2adc1a58d030bfa 0x1da41cf891f07e6 0x135a117c2f90ece 0x13d40fb85271812))) (q (q (w 0x29c1f1807e956f 0x8bc3ba8ab7015e 0x24c67780f90166 0x2f445868c7b0cfe) (w 0x15cc02380051ae6 0x31ec4a8422f85f2 0xc8255bc6cd0642 0x1a12366c6cd12a2)) (q (w 0x1b36366869707b6 0xc84346817b1ab9 0x1b3463d8b2d0386 0x33bc05746cd808e) (w 0xf4c366867f0126 0x8be2b982f9045e 0x8bc3b58ab70d11 0x12a2117c2f90ae6)))) (q (q (q (w 0x150c0c486cd86fa 0xe3434149518a8a 0x2794586c689156f 0x2e1c0554bd1863a) (w 0x13f428082230826 0x11ec24585430a8e 0x31f41fa85ff139a 0x1dc42008cef06ca)) (q (w 0x19fc35287690eca 0x6241508bd10ed6 0x2f4607980b302d6 0xa9c4f282110519) (w 0x15cc16a831d18f6 0x250416c82a698f7 0x2bc05383bf00fe 0x4f463d867f19de))) (q (q (w 0x3cc5e881c3038e 0xbe41178047000a 0x8441544bd18ae6 0x1a3416a831d196a) (w 0x8404981c50cfe 0xbe41178bd101f2 0xc82117c573008e 0x331a5e8c31d11da)) (q (w 0x33dc398422f845e 0x6b4609802717a2 0x29a013c2910ae6 0x31ee1578bd180b2) (w 0x9e11780270cf5 0x84c0ae8cd50ce1 0xabc69181c3038e 0x33c0c38c4f0556)))))) (q (q (q (q (q (w 0x4aa63ec573001e 0xb441678c9d839a 0x331618e832118ae 0x331e2b98c7d0da2) (w 0x3356066808f01f1 0x1b6a663cd05198e 0xc84677c0451a72 0x34e62b98d0519c6)) (q (w 0x339a63dc1b918f5 0x3340478c7b0642 0x15cc6828cc71a72 0xb3c0fa82a498f7) (w 0x6e40e481cd0022 0x331e1c68688854b 0x9c17c8c7b1619 0x57c0e24027845e))) (q (q (w 0x4420a81cd194a 0x348c16a82cf0082 0x3e402a805f0552 0x335a020c00b019a) (w 0x348c32881cd00be 0x3e418e831f0552 0xa9418f40558ae6 0x15402380450cee)) (q (w 0xbe433f80c705a6 0x9c2b9867b0d1a 0x105603780a6845f 0x8bc6828c7b811e) (w 0xb4c18c4ca5804e 0x11c6528ce319de 0x8bc68280270ae6 0x331417c87628633)))) (q (q (q (w 0x31f404988d518ae 0xc640638cd501f2 0x15cc013822f1a0a 0x1c0e7886c804f) (w 0x266a117c76d05ae 0xe7c6154319839e 0x1dd41fc8ba11857 0x336c10a81f701c2)) (q (w 0xd9411782a90632 0x1d9c3b4876507ba 0x17e452f422f818e 0x38439e83f918fb) (w 0xb5c154821503ee 0x329601383dd018e 0x1cb4652831907d9 0x6246aa822f05f2))) (q (q (w 0x348c01081c5038e 0x3e44888081013a 0x9c04f857319c6 0x6e4155422f818e) (w 0xb4c02a8ca5863e 0x8be2b980c7045e 0x15ca66bc1891829 0x354c3f1435586aa)) (q (w 0x840e28cb519df 0x3e402a82cf013a 0x9c04f857306aa 0x1dbc17c873680ab) (w 0x34164cd891086ab 0x34e666d82f907d9 0xe641cf841f1a15 0x1d941ee8a5f16b2))))) (q (q (q (q (w 0x1cf2685c7670ed2 0xe642fc841f09b6 0x1cac1ee8a5f16b2 0x342c17c872d0e5e) (w 0xf7463e4b599222 0x297a63ec72d0e7a 0x1da43ba83dd073e 0x244463e82f90ece)) (q (w 0x1a8417c86a498fb 0x31f40fb8b589a17 0x1da418c840119b6 0x7dc33843199222) (w 0x341463e8b59039e 0xbe439a872f0802 0x5ac0e289110632 0x338c0e381891aaa))) (q (q (w 0x348c00480211a16 0x338c07c8081013a 0x9c04f857300aa 0x2afc5264055845e) (w 0x244439583dd0802 0x5c39986c70a92 0x9c609872d0e5e 0xd94455409d8166)) (q (w 0x24443b283dd0802 0x1d9c05980270a92 0xc6604e82f90ed2 0x107c1ee84010461) (w 0xd5460a8d031222 0x35540c4885b0292 0x1d9c3b486d10632 0x338c685809d05f2)))) (q (q (q (w 0x8bc01385730a92 0x122204ec055019e 0x137453a422f8312 0xc661c687a48463) (w 0x27453ac1d11abd 0x353401a4abf8ae6 0x2404e8055157e 0x342465d4ce38ae6)) (q (w 0xc7c15082d1059e 0x2afc06786150642 0x15cc02a809d19c6 0xd0421c8a4a80ab) (w 0x440a88437013b 0x14167832102be 0xbe43b442a18026 0x1004671c72f157f))) (q (q (w 0x2d664888d5516b2 0x15cc69182a10389 0x33407c805f0552 0x337c0204d4d80aa) (w 0x15cc02a8d4d03a2 0x1045ac8d0a8083 0x6240b58081004e 0x33407c805f055e)) (q (w 0x1d02020c57300aa 0x2afa5acc77905f2 0x10a255fcc0107fe 0x73c26d81c5027e) (w 0xabc0c48d0518fa 0x244469c8b59157e 0x10455282df05ae 0x18402f8d230552))))))) (q (q (q (q (q (q (w 0x9c2b980f90102 0x10602a80cd0026 0x2432214c4d70ee9 0x6e418f4aa59ac6) (w 0x329255fc2d50c0a 0x35cc4ae4c01819a 0x440b38c5292bb 0x3132629c38d0f5a)) (q (w 0x1f8c0088167097a 0x300416782d118a6 0x6e4552832100aa 0x702629c5730082) (w 0x10460082d10542 0x1546298aa50ae6 0x31a438987fe8543 0x16c44768703054a))) (q (q (w 0x2e544ae82a10622 0xac416982cf18a6 0x6b41488abf1802 0x15406680270ae6) (w 0x3422013caa50082 0xa0c19040418312 0xa866838c1a80ab 0x15ce2a186cd0a89)) (q (w 0x5240e245b1843a 0x840e246cd98f2 0x90c381cc490036 0x5fc6584713848e) (w 0x149c1ae8a9491db 0x2a542954abf8a4a 0x2afc28383bd067e 0x291c01d82a88a0f)))) (q (q (q (w 0x70254ac2170442 0x64a600c19f0346 0x342460dc1c5006e 0x314e0b1815f023e) (w 0x10aa63ec4570965 0xb5418d4ca5899e 0x125456d89bc99bf 0x341622f84b895b7)) (q (w 0x341e27e82d90a85 0x12f26a6c28319bd 0x94c51a4d5388d6 0x35ee0e784bc9ac7) (w 0x28c26bec4950a85 0xd941fa4d7f8abe 0x362647285ee9b0f 0x11e22ccc1730b31))) (q (q (w 0xd6441c4d8b82e6 0x119c2264d8d86ba 0x11340b281c49b1f 0x1bc61ef86f09b23) (w 0x180a2d1c5a30af9 0x151a6c9c1b50b42 0x9cc5b14d9587f2 0x1fbc2ab88249b2f)) (q (w 0x22cc3b54927924e 0x9cc12148b3944a 0x358e2af8d62944b 0x213e210884f0cd5) (w 0x1cb24adc95b0e21 0x19ec17e873107ba 0xf7c3034d9985fa 0x69c25d4d9b8cee))))) (q (q (q (q (w 0x367e139852a9b3b 0x446d0c10f1909 0x68465a812b001a 0x149c18e83210442) (w 0x31a26d1c273129e 0x1a226d2c7e307b6 0x1fb26d3c3db07be 0x36a66d3869707ba)) (q (w 0x36ae3de83e10d09 0x368c6d4cda90f96 0xc826d1cd9907a6 0x36646d181cd04de) (w 0x1d9c1ee876a9b47 0x368e17b8da30cfe 0x1d9c1ee82f70ed5 0x36a26d6c2f70cfe))) (q (q (w 0xf743d24daf84e6 0xe2c6504db18d06 0x85c1214db39b62 0x36de44c85349b6b) (w 0x1a4255acab50885 0x1faa6dcc7e707ba 0x1a4a34ac69507ba 0xf746d88dbb8716)) (q (w 0x266c3de4dbd989a 0x274465d4dbd9b7a 0x253c28381d11226 0x724173831a9b7f) (w 0x13c410380111b83 0x274418d4dc3842e 0x370c6df88e70392 0x91c1228147042e)))) (q (q (q (w 0x2ab407780ed1292 0xf4c6d78da9129e 0x36b46d18d990522 0x368e01b81c09b33) (w 0x91c121805f040d 0x19e45e687109b5b 0x2ba6ccc2ff1b32 0x1c0407f8dbf812a)) (q (w 0x1c064f283d310de 0xf142938cf10eed 0xf4c07d80ad1282 0x2540578095048a) (w 0x27941e988710ed6 0xf4c5cb83ec99e3 0x7340e48dbf13ca 0x33c407f831d0642))) (q (q (w 0xbdc14883d30e02 0x36644f282fd05fe 0x21660c588588e03 0x132a5cbcda30389) (w 0x33c61cf8ba11736 0x36660b281610389 0x357400680110029 0x3576141827d0fee)) (q (w 0x254a6d1c1bd055d 0x7d415449538132 0x2f6a6e1c0cd1b7f 0x6dc1554dc5819e) (w 0x34cc6e4c31b1b8f 0xb3c6e18dc50dca 0xa446994dcb8522 0x1b941c5877c9a67)))))) (q (q (q (q (q (w 0x24e26e6c10f0bb2 0xe6426d83cf069a 0x26d44be8087079a 0x152420e860911a2) (w 0xf4c2958da892fb 0x26fc4be8bd8936b 0x32ea4becc1f136a 0x25f204ec13f013a)) (q (w 0x25f604e8c1f097a 0x10dc31a813f1975 0xf3c6c489f0937f 0x26d4043834d0fd2) (w 0x1ef43d487ef097a 0x1f9c39886890fca 0x26fc04e897d183e 0x70c4ae8189053a))) (q (q (w 0xac418a82d105aa 0x3e46e480fd01fe 0x152400980cd12a6 0x251c6e6497d9b96) (w 0x372418a82d11976 0x18543728dcb1a66 0x25f64be8cc512fa 0x371407c83151979)) (q (w 0x10b404e4bd9819e 0x8ec43b818902a2 0xaa415586510256 0xc4c0af80eb1a46) (w 0x33165ec897d062e 0x136c200891f0f35 0x177436d834d0662 0x174c0878115112a)))) (q (q (q (w 0x31c48380cd1a6a 0x51c11d8daf0166 0x2794662802701f2 0x25f61488bd912fa) (w 0x279405589410489 0x247c1e983dd0d02 0xcec2008a2b0f36 0x177436d834d0662)) (q (w 0x43c3728115112a 0x33c48380cd0ba6 0x3e40a380b3018e 0x7bc0954bd9804e) (w 0xbe446a813b048a 0x3582662c0130ec6 0x1cf41a68d3386ca 0x1d926b0c72d0e56))) (q (q (w 0xbe468187751a66 0x5ac0c48d551ac2 0x57409f81c306aa 0x4b443b81f51a72) (w 0xfc2699cce3021e 0x18041e58d618832 0x32a21e5c3650bea 0x18bc23d848b0972)) (q (w 0x1dd426d83990796 0x307c6818c770842 0x1d9c488812d06aa 0xd56671876506ca) (w 0x149c32d85bd0eed 0xea41f883b51152 0x1a44ae87750732 0x87c16b877909aa))))) (q (q (q (q (w 0xd5404e82d90442 0x338c2a4876506ca 0x6dc0b582a90562 0x254c15781891aaa) (w 0x1824470841c813b 0xfc41da88a90a4e 0x135403483990752 0xd562a48221043e)) (q (w 0x34e40b0838b1ad9 0x2f5c395836506aa 0x338c488809d05f2 0x6246aa81b70552) (w 0x243204ec953055e 0x135c4ae83990c76 0x26fc16c822105ae 0x355404e841f085a))) (q (q (w 0xabc0b58189036e 0x254c6718d330552 0x348c4be8cc5021e 0x111a04ecbd901d6) (w 0xd345a98421125e 0x12143f985970fee 0x1eb46d2814703f6 0x34e421b843b0fa6)) (q (w 0x84c0ae86710dba 0x61c6e28cbd055e 0x348c04e800f0016 0x2f644be812d01d6) (w 0x108468683f6813b 0x335c3c9435586ca 0x174c1cf834d06aa 0x304c51581470f36)))) (q (q (q (w 0x225417c83310efa 0x334679810f022a 0x4b405980cf120e 0x10e41f485228797) (w 0xd0421e879b868e 0x34c40db8cbb121b 0x57c3288d39051e 0xf2c04e8d2313ca)) (q (w 0x61c624409d92fa 0xc724bec2a90556 0x291a5ecc28505a6 0x74c1f64c138312) (w 0x126c2a34ca983aa 0x1d603a80b0998b 0x2352058c5010691 0xfa2280c08f0126))) (q (q (w 0x10b2679c33d0686 0xcc45e7442d8666 0x30c61388c30979f 0x36aa60cc1011831) (w 0xcbc5c04d039b4e 0x2f660808bd89703 0x19c2280c0950a01 0x15342de46718022)) (q (w 0x27c62a789f08b7b 0x27fa65bcd47196d 0x43419549ff8682 0x2cc60928b308657) (w 0xc222aac55518f9 0x251454e43098abe 0x2a760028b1c928b 0x5e2541c2f71505)))))))) (q (q (q (q (q (q (q (w 0x253c55f41798212 0x2c760908bc8957f 0x25d2517c54d145d 0x10cc24849758aa6) (w 0x116e218845a8923 0x2bf242ac2fb10a9 0xbe44654bc985ee 0x31f617b8cb29197)) (q (w 0x358a373c4310dcd 0x15645684cb385f2 0x320e17f8c8295a3 0x229a521c5591485) (w 0xfc1b648a785ee 0x19c2686c483090a 0x7fc15046718256 0x313e0058c4e8543))) (q (q (w 0x2d3258ec0051639 0x154c5e44b4d83a2 0x31f62a98c7c9793 0x198a453c55f114d) (w 0x67c2544d31856e 0x33463a98cd09a67 0x351e1dc850909a9 0x12e258dc1451635)) (q (w 0x125439d4d638a42 0x109c30783569b13 0x1084221460f9072 0x36964b2831a9073) (w 0xbf439582fd17c1 0x69c65d8a4485fb 0x369e25e84bb0872 0xc8418f8a0d04de)))) (q (q (q (w 0x2c526d5c2fd05fe 0xbfc52a4b158a92 0x4ec0228c0a85ff 0xb8c18d4c0b9292) (w 0x302c65d8daf84d2 0x1aaa605c4a3092a 0xaf458a4dc9871a 0x1c063808d251b92)) (q (w 0x2ab258ac19f0325 0xcf41a1847107d2 0x1b926e5c19f0956 0x84c6e5818b155e) (w 0x32ec134831b0442 0x36640a38145033e 0x10e417e81c50386 0xbfc605870101de))) (q (q (w 0x12f425d84390916 0xbf414880ff01fa 0x2e5c58a42fd9b56 0x9a418d47018382) (w 0x12aa58accbb155f 0xbdc6734c0b867a 0x111217ec2fd05ef 0x2645164dab869a)) (q (w 0x373622a8ad89b97 0x34322f3c3650bcd 0x10dc6e7c3450876 0x33ae67581c29ba3) (w 0x374e13782691489 0x81e1038005029d 0x375621c843b0971 0x11c26ebc01b048d))))) (q (q (q (q (w 0x51c55f44719816 0x2640fe82489817 0x302e60582469bb3 0x11ca01ac03b0069) (w 0x4426edc44d06b6 0xe5c6204ddd8132 0xbf617e8d5e9bbf 0xd3422b897b079d)) (q (w 0x372c008497b8a92 0x70c01d80f89b97 0x105c3374de1808a 0x120c01f818e9bc7) (w 0x3f452e4de5890a 0x379e188854294bb 0x43a6f4c0fd1839 0x22aa6f5cc85028a))) (q (q (w 0x88429248ab8802 0x149410b82449bdb 0x12141bc84ac9bdf 0x37ce0088c569be3) (w 0x7340958cb5001a 0x443034cb58392 0x37d64018007001a 0x1ef267cccf908a5)) (q (w 0x1fac6fbc7cf1742 0x37ee1b2847c9bf3 0x3282455c5491155 0xbf417f82f703a2) (w 0xed405642f79bbe 0x12ea039c07300d2 0x5fc0e042fd8946 0x6b41678da685ff)))) (q (q (q (w 0xb441678cba9943 0x37fe17b8ccc9bfb 0xaa26cbc1d31b2d 0x1ba41544e0180ba) (w 0xb3c092894d1c07 0x2ace24a8ab2929b 0x21f24edc1d513b5 0x128c2a34e0583f6)) (q (w 0x38261cf84c49c0f 0x382e251850316bd 0x35e2706c19f054d 0x912707c3e10812) (w 0x2ad429a4b4f969e 0x2ad62a4848d0842 0x2d965b2815d1615 0x200c3ff84df100d))) (q (q (w 0x22e426f85969c23 0x1c00680110c0e 0x4408a4e119c22 0x384e21b8007001a) (w 0x19c270ac16b054d 0x440874e1783de 0x386e0e48b629c33 0x206a70ec8990991)) (q (w 0x16fa70fc81f09be 0x137c39f4e218afe 0x73418d4e238e7a 0x32fa713c2831c4b) (w 0xce45814e298312 0x136a581c333065e 0x8c1234e2b80ca 0x2c2c01082449c5b)))))) (q (q (q (q (q (w 0x385c1224e2f83f6 0x16c20a0c0210282 0x152452b45b1824a 0x60c4308b3094af) (w 0xe1c2ed4e3185a2 0x33645cf85049c67 0xeec2934b9f8ae6 0x746eb4e3589f6)) (q (w 0x2e6e5cd84c89baf 0xaba71bc1a1172d 0x38e60fc824500ba 0x2ad271dc8e50b79) (w 0x336255ac4df08ae 0x121271ecb9f0346 0x2aea71fcdf10346 0x11c425e4e41873e))) (q (q (w 0x390e0a3824288e3 0x91412381431c2d 0x226644c85bc9c8b 0x391e2a6865d0b79) (w 0x8c61f982310a6d 0x219442386010cb6 0x107444985bc9c93 0x2f165e28d9e9127)) (q (w 0x14aa725c1cd1845 0x119c726c5251786 0x6247254e4f8506 0x394614185249c97) (w 0x131a729c1e90469 0x34247094db79b6e 0x9f47094e559082 0x384a728c5251ca2)))) (q (q (q (w 0xaa272bc26d04ee 0x9c33e4e5985b2 0x26c33b4e5b85ee 0x4433b4e5d8132) (w 0x1a34003868d001a 0x3400380149cbf 0x91a730c7f70022 0x309a731c2750276)) (q (w 0x1c0884e6582f6 0x57c0958e678022 0x39a612482450432 0x1b6a735ce131a8d) (w 0x1eb4008800d000e 0x110c63a8d8a9cdb 0x12d42924c75826a 0x20ac2214e6f8a86))) (q (q (w 0x16844394e718366 0x7c41214e7385ee 0x39062108e4083e3 0x131a737ce6f0635) (w 0x19062108d8b0c82 0x190273ac2431951 0x117c58b464183d2 0x131c31f81ae9cef)) (q (w 0x174c21081350c7f 0x39d411381e91cee 0x5cc095810f1c26 0x22ec17b81d3148a) (w 0x4444dd8e61054e 0x4400680070b2e 0x13f470986710256 0x39bc26e843d09e2))))) (q (q (q (q (w 0xc6c0e98a771226 0x26760b9899c94ef 0x110c263845516d5 0x108409a884d12ce) (w 0xa542e985b90b6e 0xbdc0d681731cee 0x29125b5c1e9044e 0x26ec7308b6b17f6)) (q (w 0x44416a8cd10562 0x384c33889190b2e 0x440068007021e 0xb9c095850b18d2) (w 0xfb25b5ca7705c6 0x1c0878b6b0486 0x31a400686710022 0xb8c173812b0a16))) (q (q (w 0x10ec25b4b6b94ee 0x14ec25f4bfb8872 0x75453b846b0a4a 0x13c42924a7796d6) (w 0x1d342f3874a96d7 0x179e3ab875b0eaa 0x39be3d483650f9d 0x39d617b83010e45)) (q (w 0xa9c2968c7519a1 0x44424583131976 0x115413983ed0256 0x174c2108521096a) (w 0x4400385d508be 0x10ec3388919001a 0x12542518e611c26 0x148653b828304fa)))) (q (q (q (w 0x4d46c589d90465 0x33446d381e90a5b 0x122c12582d5196e 0x108425a827307da) (w 0x1c2ea845f0ba6 0x19c448c800d0022 0x128c7308e130876 0x29dc141827d092a)) (q (w 0x12d4290831e93b3 0x2d340e0452193b2 0x1c088810f148a 0x128c008812b001a) (w 0x29dc141827d0876 0x108429649d98a42 0x3342296c1e90602 0x2c5c2e9852d08b2))) (q (q (w 0x44429089d9035a 0x1c73089190baa 0x4ac00686710022 0x125425183ed1c26) (w 0x9f4125843b0916 0x148653b828304e6 0x14b6180813512fd 0x25fe29689bb1ab9)) (q (w 0x24642cb845919a2 0x92c08981110ba6 0x4ac709827307da 0x276653b827d0506) (w 0x63c48c897f0b2d 0xfb412582911102 0x9f41418e1304e6 0x150a4bfc1ad14ee))))))) (q (q (q (q (q (q (w 0x25fc3a98b4d85aa 0x2764003843d0fe6 0x148453b828304fa 0x35746f38d4892ff) (w 0x220448c85970a5a 0x10e43f98b4d19a2 0x92c4bf800d087a 0x384c13983ed0a42)) (q (w 0x25fe53b827d0506 0x10f414283410f35 0x9f4141897f0022 0x9cc0d68e7714ee) (w 0x29dc13e82831c26 0x25fe6ea8cba8f37 0x9f43cd8a4503a2 0x150a3cdca770506))) (q (q (w 0xb9c0e98a771ace 0x187a290c5210f36 0xf84518461f826a 0x1b9420086e08f37) (w 0x4400389d98bba 0x1c3724a77801a 0x31c263ac00d0022 0x64c0e14c7185ee)) (q (w 0x544001801d196f 0x31d63f18c749abb 0xc726b3c13518e1 0x442cb4da785c6) (w 0x1cfc09a880e8b2f 0xbdc2a7866a9bcf 0x29ae17b8a6a9cf3 0x2bba73dc047038d)))) (q (q (q (w 0x60c6954e7d83ee 0x39fe0c188609a57 0x2eea740c141048d 0x13f44954e8388ce) (w 0x2646f54e859166 0x1d3c3888245152a 0x1e2417b82fb1222 0x3a1e3b5821d042e)) (q (w 0x3a263f784f90fd5 0x3a1e7438e8510c9 0x88454a8e01021d 0x87412182450042) (w 0x13d43f54021842e 0x153c27e87ee952b 0xc72745c7e91296 0x8847438e8d81da))) (q (q (w 0x3a1e10e8217048a 0xc7442482650ed5 0x25407686891b52 0x137427c89270fda) (w 0x87410b82450442 0x36a46fc4e8f85ee 0x9140408e8f012a 0x382747c21d042e)) (q (w 0x1ac41a480dd06fe 0xe7c4da88b708ca 0xc743e78df91d0a 0x1fac04a80ed01e6) (w 0x13f427a84ff0fde 0x3a1c2fa87bd1d1e 0x29ec04080210e9e 0x4843c487e3048a))))) (q (q (q (q (w 0x88c110821709ba 0x3844ae4021843a 0x1fbc15c853707f2 0x1fac4758e52916f) (w 0x196c45b84f909fa 0x3a142a588470b5e 0x3b4079831d0ed6 0x874111822109ba)) (q (w 0x2040108d6f0e62 0x1d3c07982a8916f 0x22de1108217116e 0x79c1d0806b00a5) (w 0x4bc09981170ad6 0x6c40d9817102da 0x2ec2a58a610b42 0x1a24358874f010e))) (q (q (w 0x37a43de87cf0552 0x1f843c380eb01fe 0x1c4410b82090dc6 0xc7401087311ade) (w 0x1582743c221043a 0x8d41e6865f0a22 0x15a42d385ef0b76 0x79c1d0806b00a6)) (q (w 0x4cc08b857f0ad6 0x5c405d8087025e 0x7a454a405382da 0x228c11b8239135a) (w 0x3a22035c1b30b3a 0xa6414d82bd03d2 0x14c0d8859b115e 0x1d3c04380bb00d6)))) (q (q (q (w 0x1f3c15486890d62 0x3ac07f8de90f7a 0xc747438e8b095e 0x1b8c3f087870606) (w 0x87411082170412 0x843988d6f0e22 0x152c2d0883c80a7 0x846b780531d0a)) (q (w 0x1ae3a78a4702d6 0x2ac07d8a390d61 0x21242e683d31b52 0x1fb447587ef0a96) (w 0x88c26e84f509f2 0x1dac45b8d6f043a 0x5c601080531d0a 0x259c26481e900d5))) (q (q (w 0x1fac3de839f0cd2 0x14c74287cf02e2 0x137401087311ade 0x1dac5f686b08043) (w 0x319a029c0ff01f6 0x137458f406b873e 0x10f421c852282e3 0x14462a98bf083cf)) (q (w 0x7022b0c2551469 0x25122b4c2a70476 0x197e19983310676 0x20f613f82871cd9) (w 0x22de17b80270e91 0x37aa4a2c1fb09ad 0x16d251cccbd12a6 0x2eac1fa45b5824a)))))) (q (q (q (q (q (w 0x2c7e0a38c00952b 0x3e25d5c13d0389 0x319e0238bf18126 0x36b2160c2c10589) (w 0x4d422142c58982 0x30b6616854a9d0f 0x21520f6c5a303d9 0x62c0e145a382d6)) (q (w 0x272745c9b11d13 0xbdc4234e8f837a 0x3a4e22f85249d23 0x152a74ac13f1b1d) (w 0x126461c4bb99772 0x3a661c587c69d2f 0x3a6e04780c301f1 0x3a7626d83b90755))) (q (q (w 0x3a7e3d2838d0f79 0x8c647285fb0461 0x3a8627a827d0a4d 0x12f2751cda91461) (w 0x8444894ea588c2 0x307c25e4ea78426 0x86410f80a69d53 0x34c62af8d309d57)) (q (w 0x2f2a60fc01d183d 0x157c3314ead8802 0xeb61d684ee9d5f 0x12842358b2b0a55) (w 0x84c4e34eb1850e 0x3ace04080f8938f 0x15124d3c2f7134d 0x7a45354eb589e2)))) (q (q (q (w 0x3ae617b8a309d6f 0x3aee2e185b3134d 0x3af60b38d4918a5 0x2fe275fc579134d) (w 0x107c6c54ec181fe 0x326c24589949d87 0x173459049959236 0x11742214b218a96)) (q (w 0x144411481ae88bb 0xbdc2a9854b0b42 0x109c4ca4ec598fa 0x3b1e25a8b16932b) (w 0x96612c812f0465 0x3b2614d82f70ae1 0x2782765c27d0639 0xa5a4f0c2f702e6))) (q (q (w 0xbdc48a48c5918a 0x3b360f089e0922b 0xeb626383ad0995 0x21e2767c4271931) (w 0x77609a855503ba 0x29722d4c5a910f1 0x119c72848798496 0x3b4603382009ca3)) (q (w 0x15aa769c4f70a89 0x16fc16680b9016a 0x12ea166c1170afe 0x21f412245bf892a) (w 0x31ae22a8c6a9dab 0x3b5e0cd81a3090d 0x226c2e182f70b31 0x12f42528b268b33))))) (q (q (q (q (w 0x5cc14a489b8976 0x157c54b8b20964f 0x90c5cb8702952f 0x2a5a381c14718aa) (w 0x141a54bc8470cb6 0x150a76ccabf042e 0x73c75e4edb8432 0x3b6e10e8eda9d7b)) (q (w 0x4ec389cb970e25 0x3b7e21084ca9dbb 0x23e45b5835d16d1 0x3ad41ae8ae296d3) (w 0x26f2770c8f916d6 0x59c5464ee387f2 0x3b960b28888951b 0x124a773c4631111))) (q (q (w 0x128c55444938c66 0x11941f2852a8c67 0x275c23e4ee984f2 0x1084776ca611dd7) (w 0x84c10c82429ddf 0x3bce1b289d49de3 0x29ea77ac13b1b59 0x3bde139845f03a2)) (q (w 0x1ddc39f82f9108d 0x3bee32c87689df3 0x2f8c18682550d41 0x184c2e68cf71df6) (w 0x2d644d94be3883a 0x3be45f187790e82 0x107430985cd0c12 0x33de0d082f497c7)))) (q (q (q (w 0x2f8c77cc3db1ae9 0x28e25f1c95d1166 0x7bc7318d230256 0xbec44f4efb848a) (w 0x3bf63ba871d113f 0x16f43bc889f0e41 0xe7c4cb47219dfa 0x28c417d87690eea)) (q (w 0x227e20e860912da 0x227c3bc82fb10c9 0x239444e87210e0a 0x28c2382c41d0c16) (w 0x1c143bb871f05f6 0x1afc17d882e8e0b 0xf6c4ad8777104a 0x1c164ae88b30e0a))) (q (q (w 0x348c77d82f51b8d 0x7840fd81ef0e0a 0x3b45f18245048e 0x32a382c0ef01d6) (w 0x3ec38240cb830e 0x1c861c68e6c8e0b 0x44003800d1a75 0x107244fce170256)) (q (w 0xf6c32c495b9df2 0x1de43b4877717c7 0x256c30985cd061a 0x92c45980fb12ba) (w 0xbd2382c70513ca 0x34ee15482af033a 0xaaa4a2c3991289 0x3be60d38dc7833e)))))))))) (q (q (q (q (q (q (w 0x3bee1a6884f102d 0x2af277ec6511a75 0x2af63b5891111d6 0x137c1cf8e1d0b79) (w 0x7840fd87eb1c3b 0x34ec32882449dff 0x25743e78abd1dfe 0x1ac416380eb01da)) (q (w 0x1fb43b588b301f6 0x1cea382c7050fde 0x295255ec3ed08d6 0x944186485590aa) (w 0x176c160830a9dff 0x170c1ea83931dfe 0xb2a780c8470cb2 0xb6c15442cb9c42))) (q (q (w 0x3c0e1ff85369c43 0x1aaa24fc49f090d 0xd344d24f05858e 0x3c1e0328c08934b) (w 0x6241558c43055d 0x1a6c78086ae9887 0x3c2617c86a70d66 0x22cc78482c7152d)) (q (w 0x2cac2934f0985f2 0x3ec78487049e17 0x1b0420486ae9e13 0x1b047848bd28d83) (w 0x6846824f0981f6 0x3c246924f0d834e 0x88405285269e13 0x9e469d82a9048a)))) (q (q (q (w 0x3c461638dc89e1f 0x3c4e6918e631c2d 0x3c4445986c1152d 0x3b47898a588d83) (w 0x3c3c36082fb01de 0x349413c894f01d6 0x339438280fb1e12 0x3c2626e8e928d83)) (q (w 0x259c1e681710991 0x2194334824b0bea 0x20bc358417194de 0x1fbc3b588b301f6) (w 0x3c5636089111e23 0x3c3a788c6c11e21 0x3ac07687111e26 0x3c4417d80ef01f6))) (q (q (w 0x1b043b587e31e2a 0x35cc4ad46c18e0a 0x1cdc22f873a8e0b 0x3c460ea8d529e1f) (w 0x2862789c38d0f5d 0x385c5b1cb630336 0x11342338c749e2b 0x30d278bc4271842)) (q (w 0x30d633582471186 0x30b2360c0ff0d81 0x17344d94f1982d6 0x153c3f449b38c26) (w 0x10741ff8d689e37 0x3c7e1c68db09e3b 0x14941dd835d07d1 0xffc57d4f218a4e))))) (q (q (q (q (w 0x3c8e1c5881295f7 0x2fa64cf8be90cf5 0x267e4cf89f30cfd 0x328a4f9c1831961) (w 0xbec33c4ca3871a 0x2a040e24cb18cfe 0x347334f258276 0x9fc2934e678256)) (q (w 0x318c6c04f2789fa 0x28a47094c639d6a 0x4b446b8a549e53 0xd2425085469e57) (w 0xb6463a4f2d95c6 0x57458b4f2f85ba 0x3cce78c82aa9e63 0x227428b89cb0839))) (q (q (w 0x171e2e385cb1066 0x3cd613a826b113d 0x912706c2dd1c19 0x67c59a4f359e6a) (w 0x6446134b35824a 0x15cc27e82050016 0xd344274f37966a 0xa9a79dc1351e73)) (q (w 0x1ffc2cb4e039c06 0x384c73384848b2f 0x2c1616e8b049e7b 0x2caa6e3c2dd1b8d) (w 0x18d41998f3f8936 0x2dac1f184670cde 0x7dc33882871452 0x8127a0c43b09e2)))) (q (q (q (w 0x3c0058b2b1e4e 0xaac79b81910942 0x266a79bcdc70876 0x81433880131d62) (w 0x266a7a1c43b05b2 0x371c7a18f37092a 0x266a7a1cdc71e82 0xaac0cd8f458976)) (q (w 0x2cac5144f4785ba 0xccc21b8e1306ee 0x2a4c2788c99090e 0xfe45908ce49e93) (w 0x13c46c08a930562 0x6445d78c269643 0x184a7a5c2050016 0x114420e812d187a))) (q (q (w 0x10ac5ce846707a6 0xcf41bb83570906 0xfe41e0816b0826 0x151c2a182ab0ce2) (w 0x2ebc6838a5511ea 0x2c8410280051e96 0x33947a18d071e8e 0x30f61cf86d49643)) (q (w 0xac40b5885519c9 0x1b0459082a9055e 0x1faa42ac0eb01f6 0x36043f383f9187a) (w 0xb745828dc70a8e 0x3d045d78542960b 0x8b40d94b2189e2 0x152c2e685a1061a)))))) (q (q (q (w 0x2c843f5839f02e2 0x2c8639887cf03c2 0xaa415782b10b45 0x1f3c3d48b051642) (w 0x1b0407588550ed6 0x13ec44d45a394aa 0xb741558b5f0336 0x19c416c8f3690ab)) (q (w 0x21547a08eb1092a 0x2ebe2af8ce49643 0x31d461ec46b096d 0x1e2442a8b211a0e) (w 0x8ac1824b218fc6 0xe7c2648df91e6f 0xf4c4c488cf0b86 0x167441f87eb09ba))) (q (q (w 0x2dac292852b0b36 0x5ac143846b0362 0xaa415782b11e5e 0x1cc42ae87e91642) (w 0x22d40758baf0ed6 0x168e2d18a550d82 0x20fe4ad84011b91 0x1cac3db87a71366)) (w 0x3394495895b871a 0x1fb42b087309367 0x24ac07d89b30ed6 0x5a38b46)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(16,134702322532448),(19,102816552321087),(20,381132868086438622484051445136945460723722),(26,7158129430351393734795),(30,129207784399021),(32,1058448729185837225),(41,11806641370835349930043),(42,1121502421899878560),(53,111829918476942290041921591),(57,64382089098023535004270739),(58,7969822201690503487641),(78,56523739179593322934091839),(88,76473598022154291630325941),(91,85837127803408787347546131),(101,846779546028187787),(106,13651113095330943262770),(108,121508115734677),(130,80273610948643),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,14905419600110310195234),(140,873791246241448070),(141,873793445264703622),(142,873797843311214726),(149,107214464712872),(152,13208413748962376736809),(156,10846928735012546469894),(160,68915671629080378624761991),(166,819750800968704134),(167,1035923583082487942),(168,1035927981128999046),(183,2170465435547780508135207559380998),(184,5050636938719150409631911977041942),(188,163425616307353245215308726278),(199,837765199746654346),(200,1053937981860438154),(201,1053944578930204810),(237,131954281685166),(238,299615645646426766220475121711),(241,16616688732438838669006218255830958086),(243,16711983320),(246,2028384577732141402395546015252498),(248,828762948898177171),(256,837769598330101906),(257,1089973376620331187),(258,1089971177462849682),(259,599232499111751435999570624679),(279,1058470170803527855),(280,8458366497383761163934009743867930),(300,93696215411453015573782569),(336,1099011912359174291),(338,564558995484809328130700501135),(352,123617277192009961460531234),(354,6863017558368784269427),(357,2515266397298923014271456770277404),(358,1382782326223096200647307908425985351982735366),(379,516155),(382,139104395591853),(383,1058442681200779430),(388,11806353092076257116216),(396,794710),(401,80273610948675),(405,29922832695026112912244742),(410,1769969634775760962),(425,103375185313602399407587406),(426,2332742054721546701969483549163546),(427,13423403142),(429,127008761258150),(438,13691871370),(444,129207784546474),(450,15052993577441682907202),(456,13761780040727310008386),(468,16242082003),(469,14228807826),(470,921139219441970303187357696050),(476,133605831123122),(485,58035339212007522171928639),(501,16644776088),(502,819754099772031030),(517,307039356319764441765379588124),(522,6789122481387425939603),(523,133605831188693),(529,194620672491619),(530,194621209395299),(532,9002956969457071571008),(533,16242229475),(534,16242262243),(556,1139516821147631786),(557,2535600816102142132265419658395682),(558,891425031574052344718489354278),(567,1080992019110232232),(568,5111781311226231937892171847663784),(569,1117024664621220008),(584,309519165997517728723721584674),(585,2515296122368525333366585419956258),(591,1058458625931321514),(596,1080994218401956012),(597,1135037413930401964),(598,1135039063399170220),(609,767558189680284468151704805398),(629,13724936103172250681428),(630,13724936101522781667380),(631,13724936103172250435636),(640,84122774093878),(641,9150688575525389566132),(642,1117027414004367540),(643,5111783787408652626005323712725159),(644,1135043461982617780),(648,562985691710447672),(656,139104932995265),(662,34760565381055563587575855),(677,28992077886),(682,1657391190910009447),(688,576527277119488055),(689,14351864145614343323654),(690,132506721984687),(691,14499438098204019736582),(692,56826413437437686773571754),(693,14942159955973048975366),(694,15089733908562725388294),(695,15089887040847405711394),(696,173177242509354),(697,9335151511563211866284),(698,3023169),(699,2810167),(700,3547451),(701,316950432973831408656149200956),(702,14315123789751604543522),(703,14794739135668052885538),(704,3186967),(705,3514649),(706,3547417),(708,3547421),(709,3187043),(710,11548112178695171801122),(711,3187015),(712,38690238436157450242162748),(713,846779546028261515),(715,1089970077414260850),(716,4722848403767928774703),(719,576494840318345254),(720,3547439),(721,475425499083051567161574875198),(722,3383607),(724,299601136839274754860111970342),(727,3547447),(728,9335133493863080468661),(729,3383611),(730,1116998273120706712),(734,14020088512500852293692),(735,139104396075184),(736,80273610948709),(739,794833976715857060774596509752),(742,3547457),(743,1824012830304206914),(744,247615514018881117781284241414),(745,1035908187906162790),(746,1089951383434608754),(747,38689205310399632647012426),(748,1080944184179867760),(749,1837523629186318402),(750,702641815480746012),(751,1472732059369308226),(752,174243681585005869207664093169994271572002),(753,3383631),(754,3394610782213927157830),(755,73148646198841735922704442),(756,3481935),(757,3514703),(758,1139516820946133145),(760,316947410253454002462005059606),(762,3514711),(764,100063276326966),(765,3416411),(768,3514715),(770,1139516821147566234),(771,1116972981198831736),(775,1094503917638443208),(776,1441220604597854264),(778,125903880405126),(780,3023207),(782,3449191),(783,257522660594037598166517669910),(787,3383659),(788,3984978645767483154474),(790,32342381650910976496189482),(793,1139547611097522349),(794,15705358563),(796,139102985822269),(797,32342381650910976496230442),(798,1860111448459337810),(799,287236849347363233480283865126),(800,287236849716500806075570118703),(806,136355885326525),(808,102816753819802),(809,11677589550),(811,9334921798841869369497),(812,563003285842886718),(814,25569525822),(815,138555110088899),(816,18740416487088478128259110),(817,70373106761788),(818,73450914385104509913620614),(819,4722929496601989447742),(820,28186771518),(821,28455206974),(822,316947410474810426097557692478),(823,134156727894228),(824,1026919683100868776),(827,684627416971264024),(842,1089954680358510679),(846,96718788228421268221132829),(864,1135009921240342615),(866,783706608773414958),(868,7121294494496553648182),(870,1040455770549117063),(872,864771402066083904),(873,23287824446),(874,38689574245281106435366974),(875,132505983885488),(877,80273610948686),(878,98967590600790),(880,80273610948698),(882,80273610948704),(883,2454431560583041301546289728946210),(884,1053937981860438171),(886,21542993982),(888,38690090862199362336251929),(890,284757342233196325944452268058),(891,1135039612953886924),(893,5132066196407620016681475903127746),(895,1135006073687965820),(896,8744810635517526139046),(897,8523269561548874842287),(898,106394770402078995073736791),(900,1053905541636317280),(905,7158165463547868733606),(912,98967590600801),(965,103366643826845),(973,4722911471757045514265),(992,1747451636638908482),(1043,3383655),(1044,1085473625686253728),(1045,2941231),(1046,1117019159009239136),(1047,576529476142743581),(1048,1117024659184558169),(1049,3449209),(1050,3088705),(1051,38690090862208707044294712),(1052,13208386729564038815782),(1053,1058439927119224895),(1054,1121498023584800846),(1055,106394622413779844436025431),(1056,102816753819818),(1057,1085494518957400233),(1058,38690090862204860565749816),(1059,27717009470),(1060,4722911482202137542712),(1061,23690477630),(1062,3481959),(1063,38689869460746876463071270),(1064,100617260703894),(1065,4722911475605067776056),(1066,626472924403031000673305338010),(1067,15839617219),(1068,1062978716488294539),(1069,1058448728514674830),(1070,11142297325370740170794),(1071,828762948495417479),(1072,1094478076094898346),(1073,1080949679992873053),(1074,28723642430),(1075,131953878376506),(1076,16107651130),(1077,108205613165563492789141574),(1078,131954281029696),(1079,105565599940671),(1080,105565600006207),(1081,1360145915499208751),(1082,15570698337),(1083,8965991420966902775942),(1084,139101174210617),(1085,11806492736650255753272),(1086,9298276039463032791218),(1087,1657391190910009385),(1088,837771247731761298),(1089,139104596893867),(1090,2629947),(1091,230901602967590),(1092,139104396075240),(1093,1044962122311065775),(1094,1139547611231568050),(1095,1139543212648317130),(1096,124806851911818),(1097,316950433453550340663233151036),(1098,80273610948694),(1099,6715272446999947296814),(1100,13688047119174080364604),(1101,75264524628591470422917293),(1102,3514721),(1103,68915671624575129729958038),(1104,1085473625417785504),(1105,3449143),(1106,3121473),(1107,616566985867709923647262564411),(1108,3383643),(1109,29319808829433625991946266),(1110,2842939),(1111,3416379),(1112,105565599572026),(1113,16913006721),(1114,12885958746),(1115,100066296184895),(1116,1134987379708313724),(1117,837749804301860922),(1118,8855306451275415355552),(1119,1139531664957218976),(1120,1040432131049119914),(1121,3481903),(1122,18740564079055466314121242),(1123,64080595611984007657504902),(1124,11843088949288446083094),(1125,4722659247084544401430),(1126,16980418780),(1127,3449175),(1128,3383639),(1129,134156726853715),(1130,819735405792378934),(1131,70372905312294),(1132,197366498320422),(1133,869298093920985248),(1134,1139516820342284448),(1135,1040432131183337622),(1136,136351656386614),(1137,2892119),(1138,3416445),(1139,9187573042176412975271),(1140,2810177),(1141,1116998272918749241),(1142,1085496717980590253),(1143,7121285487298574753916),(1144,69823878667341090608521391),(1145,571997214079711165617330774162),(1146,16980418748),(1147,480377259350914093897645138054),(1148,1139547611231617208),(1149,869297544769192109),(1150,133606032556210),(1151,16309330098),(1152,1139516821147631770),(1153,103366643826827),(1154,78624410157102),(1155,102814740168794),(1156,1058448728581857446),(1157,105565331505215),(1158,16711983256),(1159,1062978718233223343),(1160,105565330866239),(1161,1085473625686343855),(1162,18136064262251954405949466),(1163,18136064257745605194104854),(1164,1139547611231699122),(1165,1094504467595583658),(1166,2842967),(1167,34760011924706101771681818),(1168,9298280537558256320614),(1169,9298028305192797995054),(1170,1139547611231748312),(1171,16913465473),(1172,16644055153),(1173,16644571265),(1174,136351656714294),(1175,2941271),(1176,1139543209829310624),(1177,1044962120432017583),(1178,1040432130981970062),(1179,1035891143059628115),(1180,1089997560506671187),(1181,1134992872366907451),(1182,9297942725251046023214),(1183,15503745190),(1184,116560246309013),(1185,136354877939814),(1186,1099011912292032595),(1187,132502963691687),(1188,869295345141883022),(1189,16644964481),(1190,70729281732942006387622062),(1191,16711983288),(1192,626471413208682846405227020459),(1193,102816686727315),(1194,842274297670213779),(1195,132505715417264),(1196,3481969),(1197,614073271366301747059251224638),(1198,16912711773),(1199,129206173802669),(1200,16174678121),(1201,94904624722236330264092698),(1202,1116994424628682904),(1203,3449203),(1204,3039547),(1205,1418697662014439474),(1206,3383667),(1207,16174678125),(1208,132503567728809),(1209,1116998273120780461),(1210,37783211921949166332772408),(1211,1035927975893524519),(1212,3039543),(1213,2454451367623817491130021256298518),(1214,58639839069350577686372486),(1215,8892141388229699272872),(1216,8633918497494601515146),(1217,14564352151),(1218,2028404384168011861222355525255174),(1219,113643749955256794804297784),(1220,3416435),(1221,3088755),(1222,11142315339769518088230),(1223,1612380482732572742),(1224,34760417784597621097512998),(1225,55617229250801190030196882),(1226,63143380721484705236679081946948542524),(1227,13651153631026661179442),(1228,8633913992245169733770),(1229,1966177),(1230,32341053341204886998868006),(1231,1116998270905163831),(1232,5111736730875826035725387250909340),(1233,9150422825756194070571),(1234,108202661326189092844003375),(1235,11585073225236054728730),(1236,6272586602632224104499),(1237,129207784136843),(1238,1116981224716836919),(1239,16106913871),(1240,129207784038539),(1242,127555698098265),(1243,13023977843318680387640),(1244,38690090848697359949873208),(1245,1139543212648317098),(1246,1139544862318485724),(1247,70730536080009972552138919),(1248,1116999922856960055),(1249,1966158),(1250,1117027414004408500),(1251,139102986346675),(1252,139102986403957),(1253,139100838338653),(1254,3481963),(1255,139104060407989),(1256,103915594293390),(1257,96218677321870),(1258,13355929156954310008879),(1259,3416427),(1260,702641815480746077),(1261,1085473625686335657),(1262,139102986403949),(1263,139102985756733),(1264,4722848401019082522671),(1265,132506990731465),(1266,12416393279),(1267,684599925757370391),(1268,96721149803512154710016024),(1269,1135040155125456974),(1270,1139544860908855483),(1271,11437733460926311882774),(1272,14020088508102268911676),(1273,1085496717980688557),(1274,8412710712439907877058),(1275,1080969475833340072),(1276,9150670557827942875336),(1277,18740416487086828525240342),(1278,8412692695292619317442),(1279,9298280542513911234761),(1280,113643749955257344492765209),(1281,930969599781064652067789275161),(1282,7084382990303103352984),(1283,1121515066820534441),(1284,129204361674891),(1285,1914089222441615402),(1286,106115020226720),(1287,1080970025589129376),(1288,74960522106096258303393944),(1289,1094477526070509718),(1290,136905573728361),(1291,1094477526070542490),(1292,869297544030929050),(1293,106115221528736),(1294,3947882487940049657882),(1295,139104060407869),(1296,139104060383445),(1297,18740379571080682969284630),(1298,1121502422369714342),(1299,14564253830),(1300,136905573990569),(1301,1094498968359362743),(1302,828762948898046099),(1303,4612231017210124419128),(1304,576514084792107070),(1305,4722780864068645797914),(1306,70373106761784),(1307,4612122917624525439038),(1308,7158178974896976429231),(1309,1085497268139204777),(1310,13356005721448725102666),(1311,136905372786864),(1312,869298094524833945),(1313,1441218405574623257),(1314,810743601982406702),(1315,134702725243050),(1316,12765709902292852490266),(1317,1044962122311205058),(1318,38689205310399632647012378),(1319,35063091961364546388115530),(1320,1099011914909311159),(1321,12654745688531666354198),(1322,1425454),(1323,12987052816778924646425),(1324,11677737006),(1325,995365892903338046),(1326,139101174431901),(1327,29319845722928921511976982),(1328,27918336062),(1329,4722929486155286560797),(1330,100616656593031),(1331,103366643761291),(1332,869297544769020057),(1333,576493741612089370),(1334,4722645738485490991130),(1335,4722645736836559159318),(1336,38690090731581227435180057),(1337,1121530462130856089),(1338,12953460911),(1339,8412526040113757782109),(1340,15975159621249294188566),(1341,8486331036855090659496),(1342,16107552814),(1343,13208413754460270772294),(1344,824256049930616982),(1345,3579078226248617910301),(1346,869295345343209638),(1347,950360688727310483),(1348,8523413676186859257991),(1349,1121523315976634537),(1350,1040455771153162409),(1351,1121529913046130869),(1352,1121530463808970968),(1353,1139547611231781084),(1354,227808473021303582470382632986),(1355,616532829802469963206494765116),(1356,1121529911972389045),(1357,127558852591655),(1358,1089998115900416135),(1359,8966180598543021744322),(1360,129758144512075),(1361,129758143471691),(1362,12886392895),(1363,132506990280809),(1364,136905372827879),(1365,101167352135815),(1366,1121530462130938039),(1367,869298094457921712),(1368,133603012305043),(1369,9335137998014611202235),(1370,2535600816706752625042968336105510),(1371,10201341976),(1372,2596457948433337581060219975884860),(1373,2170475350252355925755882562535503),(1374,75264229273503114548084790),(1375,9187577558973266985127),(1376,576496490592567352),(1377,1950129011758170168),(1378,63145348290971402350547984298977746973),(1379,132506923172013),(1380,824254399454986286),(1381,12618009843415447429145),(1382,316947410253454002462005059610),(1383,1666466567536140370),(1384,849303339624973870246088130616),(1385,284758853980834210783664201807),(1386,9297942706013082640430),(1387,1085473625619144864),(1388,1085496718383251629),(1389,1139543212648267957),(1390,1062978719844114637),(1391,6774572423133676802713414434701318),(1392,21269676398850705861563331246190682146),(1393,9335079443521531822237),(1394,1666456664415027250),(1395,1139543212715376813),(1396,1932114615396434008),(1397,1504250109599760391),(1398,1094504467595583690),(1399,1139544311555596466),(1400,1040432681274646678),(1401,12987084357369814777885),(1402,8929066404872709161106),(1403,76473450479740094625972418),(1404,1058449279075721355),(1405,38690238436157450174840892),(1406,576529476142743611),(1407,12618036865563303231567),(1408,70729097265498520244568235),(1409,1135039063264878779),(1410,344407131338597500216301198610642460336190),(1411,1058452027854921882),(1412,1135039612953878729),(1413,1094477526137757862),(1414,1245208),(1415,6490997537324055928353631408472120),(1416,11806749443478283337788),(1417,1121502422705299632),(1418,564558995521729838427049132200),(1419,8560329705972183711912),(1420,1139544862318362829),(1421,73146875099735434166681735),(1422,6789163015433541066887),(1423,1067480117562171565),(1425,1441253594174595134),(1426,1504258906229694538),(1427,94904624722236330264117295),(1428,1044962122311344322),(1429,9187505488733100589209),(1430,1121502421899804825),(1431,1121523865061171353),(1432,9335169527061300076717),(1433,1139547609687875765),(1434,73148756690155549895319725),(1435,8929070911221921120426),(1436,4722888963654916128830),(1437,132506721919145),(1438,842273746773524627),(1439,1121529912375042229),(1440,842273747780214938),(1441,1135041812513849533),(1442,1139539913106366621),(1443,1121523865061089449),(1444,1121523315305275561),(1445,9335174030111171870889),(1446,1139544861982597307),(1447,463045192032726535539801505838),(1448,14564253847),(1449,103367400792108542938767439),(1450,75264192600716640590938286),(1451,139104597278893),(1452,1135012671428460607),(1453,1094478076094898330),(1454,1121529911972421813),(1455,1139544862318100653),(1456,134156727779427),(1457,869297544769151130),(1458,73450729886136926427553966),(1459,977349845126438974),(1460,76473745663680668939780273),(1461,1139547611231748280),(1462,8670987639222433071242),(1463,1121515068766748853),(1464,9187564044322335940742),(1465,921139219441970303187357958226),(1466,1139544861915447469),(1467,75264192600716640590872729),(1468,1139544311153000629),(1469,121509726724252),(1470,1121502422705299616),(1471,1121502422705086617),(1472,1026942225639629000),(1473,9335174031210750582995),(1474,119311173222552),(1475,16644776141),(1476,136355079987412),(1477,851282596369686674),(1478,132504104575136),(1479,106115489988765),(1480,101167352135833),(1481,1085497268072095913),(1482,1094477525197996179),(1483,96768768655499),(1484,75264524642109967362801817),(1485,1544798451580682290),(1486,1121523315305160857),(1487,626472622208523650349258932396),(1488,12618090910408166268950),(1489,12618090910408166268998),(1490,73449401725068866288173190),(1491,309521584070549423609587621913),(1492,27808651550416138681237526),(1493,792729753027199111),(1494,9150368735829206351897),(1496,101167351095335),(1497,1139547609419415733),(1498,1139547609687883957),(1499,1139544312226742453),(1500,4722645739035850784794),(1501,1121523865061171369),(1502,13761568335255637671942),(1503,9335174030110165246157),(1504,1139544858761240749),(1505,1135041812513890484),(1506,623997044361371742119478616244),(1507,131953543487662),(1508,8389140539),(1509,12765561280206010277917),(1510,783679667449479193),(1511,116009685147786),(1512,6789208051429613420691),(1513,12214607926),(1514,12214738998),(1515,57128644878783260614418486),(1516,1121502422637977753),(1517,846779546028163211),(1518,131953609793590),(1519,166037731917871),(1520,12214460470),(1521,4612231007314721300542),(1522,16107618358),(1523,1080963972637253686),(1524,1116992773347090489),(1525,1058448728716075162),(1526,1441222253865295901),(1527,1094503917571096746),(1528,720660613043437703),(1529,1058448728715903115),(1530,851283146058317978),(1531,102816485294234),(1532,869291496448458905),(1533,1974501),(1534,38689205305894383349112858),(1535,133605831155925),(1536,130303873360038),(1537,1058449279075868826),(1538,1094503917571219669),(1539,1085463729074946190),(1540,14564352146),(1541,75264635363083714307678358),(1542,1139544860908757149),(1543,1044962122311000233),(1544,1094478076094881962),(1545,1103511113872875695),(1546,129207784259722),(1547,869298094323531929),(1548,106115020071065),(1549,70729023428980979902275750),(1550,869295895300276381),(1551,1049465169229701263),(1552,1121529913046163637),(1553,1040428282691272873),(1554,869297544769216672),(1555,103366643761299),(1556,132506990387373),(1557,12654984399105542512714),(1558,70372905312298),(1559,66498447071048940483936394),(1560,869296444452053046),(1561,132506990420143),(1562,6789226060328886321199),(1563,1103514961828012178),(1564,132506990272685),(1565,1634840752750411814),(1566,136905372827817),(1567,11142671148881575133231),(1568,925792),(1569,623992811276126011666770133146),(1570,9298023808193931911324),(1571,6899906535768877908119),(1572,873796744135131270),(1573,8966135548799832473746),(1574,1966176),(1575,8929066404873044705419),(1576,1121528813870129327),(1577,1053944579802652841),(1578,1040432681274695830),(1579,7158124910807975280774),(1580,8892127876880121692312),(1581,8523413684433464967302),(1582,1053944573828915243),(1583,1040450824424702118),(1584,69518621698681120282239015),(1585,9335174031209139765404),(1586,1139544860371943580),(1587,788217906056077447),(1588,15369437304),(1589,136905573081177),(1590,1878064824006098994),(1591,1950152651056734246),(1592,11437499272096421175334),(1593,1085473625619234989),(1594,98967590600800),(1595,32342566145363964701524006),(1596,127008760782983),(1597,828750302903738515),(1598,562985691509047338),(1599,1139547611231699154),(1600,100615448510550),(1601,130873009199294454394380330),(1602,873799495061913738),(1603,1035927976296177703),(1604,1098993769745629280),(1605,1121528813870399654),(1606,84122774093914),(1607,1139531665762648237),(1608,1053905541636317274),(1609,56524034363536096271450254),(1610,136905372827849),(1611,1139547611231699156),(1612,9335174031210683580598),(1613,9187577560622870315190),(1614,7195099482442733838508),(1615,16107700288),(1616,72844901926277005385785512),(1617,68725987016766),(1618,134705611301043),(1619,576517381313454127),(1620,8892199938323725557814),(1621,71032804635587153011163306),(1622,702630267789516861),(1623,1121530463204548777),(1624,864786796167815192),(1625,53330676473881),(1626,8412584591307564245134),(1627,70729023428980979902038154),(1628,102266795933759),(1629,8412526042313250930856),(1630,102816149790859),(1631,7158183480145401471146),(1632,16108003425),(1633,85769491062812),(1634,1139539913106628796),(1635,10201194520),(1636,7158183480145401471149),(1637,96768768688283),(1638,12483043386),(1639,127008760971335),(1640,837768498281513018),(1641,16309330146),(1642,842261101517365390),(1643,1058470169796796554),(1644,9335169527061367193780),(1645,864790096045736000),(1646,1876081),(1647,1139516821147680944),(1648,824256600088977543),(1649,105565330817087),(1650,12885696576),(1651,1572928),(1652,873797845257437327),(1653,1085464278965002382),(1654,8892204438074592379026),(1655,229),(1656,34760233285634986286137366),(1657,14564303000),(1658,102816283992218),(1659,9298023808193999020188),(1660,127008760971398),(1661,127008760971407),(1662,8670987630975558983850),(1663,1035933472713662528),(1664,1094503917638443174),(1665,10201538649),(1666,1121528814205984944),(1667,1139547610761617589),(1668,101716571013289),(1669,864791194482761756),(1670,129758144512204),(1671,103366643826849),(1672,102816753819809),(1673,76473487157030168680571050),(1674,14832787602),(1675,1099011914573693074),(1676,9335151513209392218258),(1677,1523770),(1678,6862977020473640075402),(1679,131951865110556),(1680,131947905630287),(1681,842269349196808334),(1682,16912449633),(1683,16241279073),(1684,139104395583661),(1685,1139539913509134509),(1686,1139539913509036205),(1687,12482895930),(1688,436884902144073757),(1689,1080994218401956011),(1690,85221144526906),(1691,80273610948705),(1692,7084369478404239851583),(1693,76169411027718040785748122),(1694,16106922074),(1695,1116976276981891161),(1696,1914087023149891622),(1697,833266548525547670),(1698,837755298839748666),(1699,9298276039463032750258),(1700,1139543212648366256),(1701,8486335539904828006570),(1702,9335174003719671251113),(1703,1982578),(1704,15435874383),(1705,136905372336297),(1706,1053947878135644223),(1707,737359),(1708,2064508),(1709,195),(1710,4746653355894328173782950527434919),(1711,240),(1712,12765583798204617080906),(1713,9187564045974489211056),(1714,7084360467906450227263),(1715,93695994235173915207327791),(1716,794714),(1717,100067235807295),(1718,1044935180920160310),(1719,100067235856447),(1720,83570467807256),(1721,138548934877277),(1722,16643981409),(1723,136355548954721),(1724,36574286124867380446748728),(1725,132506721837225),(1726,1139544862318485692),(1727,436899747295928382),(1728,1139547611231781052),(1729,8486321992267675230262),(1730,7121289991997780918426),(1731,12765628834750780792858),(1732,9335119983613550919734),(1733,13355929156955920621615),(1734,1094503917571219657),(1735,1121523315976249510),(1736,8523413671788208767118),(1737,1562783158712483878),(1738,139104060145757),(1739,9187564022332975931565),(1740,128104850071694),(1741,74959009283906837427200087),(1742,132503836164269),(1743,1121523865061171383),(1744,7158165463545855164550),(1745,6899884020519520125071),(1746,74960522106096258035064984),(1747,1139516820946329760),(1748,16644243545),(1749,13208337187767973437478),(1750,8929061902373466046630),(1751,1139516820879220912),(1752,83569393999950),(1753,131951596675161),(1754,1103483076057931942),(1755,316950433269082905973854011442),(1756,1053925882802675799),(1757,1080947479962837016),(1758,16107372633),(1759,846779546430816403),(1760,1139516820946280621),(1761,103366643851411),(1762,103366643802251),(1763,1139541010403401882),(1764,10469777436),(1765,8412544060559849750675),(1766,1085496714625130601),(1767,15772459234),(1768,1925349),(1769,7121276478999942758446),(1770,16175112368),(1771,101167351849095),(1772,133602945056915),(1773,9150666051479267508390),(1774,7158160953349493571718),(1775,113),(1776,792729752423284875),(1777,134156727894237),(1778,8707921672960638042284),(1779,9150620988537844391975),(1780,106115221594269),(1781,7158165463547801387146),(1782,1121523863249158325),(1783,9187523484988258820246),(1784,9298240006267967209642),(1785,4624869764775942602002249773301894),(1786,1116991675178483832),(1787,1540294300922478614),(1788,1540364119910842390),(1789,13355924648408021327914),(1790,68915893012529460567990440),(1791,12483043391),(1792,846779546229465235),(1793,8633923006042299809964),(1794,76171477315281164759933111),(1795,1139543211641372845),(1796,13651113095330339184727),(1797,76473708765689468830515373),(1798,1139541010403442861),(1799,309521584107469920160161439769),(1800,76171477310752275358351477),(1801,124806650757288),(1802,103366643826731),(1803,8412557571359201657000),(1804,564559297457987292910505246854),(1805,869297544769167533),(1806,309521584070553929409848901682),(1807,9298249016208954138736),(1808,842270998464274586),(1809,9150675031733708955702),(1810,869298094524981417),(1811,1121502422705234089),(1812,8670843516337842946223),(1813,1094498966211616915),(1814,896317493198766215),(1815,1094477526137757831),(1816,76473708734137883092770989),(1817,15053052125886106165314),(1818,1139547609755197624),(1819,851276548451647627),(1820,842274297670353043),(1821,15385147573955359113276),(1822,626472622208523650349258932401),(1823,9298240006267967250602),(1824,284758551638698843234070356047),(1825,1040432681274720431),(1826,69823878640316744065187990),(1827,4612231017210392854588),(1828,4929066279031579836464804787617818),(1829,8671010152272834715817),(1830,9298280542513306992820),(1831,76171514204268461733347497),(1832,75264635322574957832405161),(1833,93695994050526330485137430),(1834,8375664084311025746090),(1835,1121521114201645228),(1836,1139513522210095258),(1837,819743103312715800),(1838,824242304827080728),(1839,810742502202212376),(1840,1053941280395296874),(1841,824254950418882710),(1842,846779546028318867),(1843,1026919682631098536),(1844,564557786411420262863350186122),(1845,76171477315255875388407976),(1846,98967590600782),(1847,7181434955),(1848,3837386691973436792870),(1849,238051448545327),(1850,102266795712559),(1851,75264524642109965081100456),(1852,233104854622267),(1853,96218677297287),(1854,1139544311555645621),(1855,8966176069101918019757),(1856,68915671629080378624622727),(1857,1121523315305357481),(1858,134703060787329),(1859,13208337187768711438383),(1860,1058442681200525451),(1861,1058470169058599051),(1862,106115490054295),(1863,56523739197617067829280831),(1864,27717009467),(1865,1121530463808970936),(1866,1121523315976298665),(1867,132506923163821),(1868,131947905597519),(1869,720662262310920334),(1870,133605830836370),(1871,86),(1872,1121529912375124149),(1873,9150269678078552408126),(1874,132506654941360),(1875,1085473625216540847),(1876,8892366571509669748870),(1877,851279846114009238),(1878,12765583798204147130397),(1879,53330676531260),(1880,626472924403071551762119073945),(1881,87971266150423),(1882,1139547611231649980),(1883,4722884429816101527578),(1884,576514084792107067),(1885,11843327642267988451354),(1886,9335137971074227364009),(1887,15975398314778928013338),(1888,106114684625049),(1889,13356465085861937504303),(1890,4611978784842451378218),(1891,596758736313779134917015617704),(1892,2287662005008944414746),(1893,1121502422705283232),(1894,6604510897968222003247),(1895,9335174031210683621558),(1896,950361788171845811),(1897,1139544311153205436),(1898,76171477315281164491440278),(1899,129206173704365),(1900,5111783787408652626005323712716967),(1901,139104060121269),(1902,7158165463547868733609),(1903,13651108587333000773682),(1904,626472924476817976968210743453),(1905,1139544862318485597),(1906,1139543212647915689),(1907,1139543212648358057),(1908,1121523314298642585),(1909,1878059875062857770),(1910,4722848421910810181674),(1911,38689869460746876731506730),(1912,103916131229862),(1913,109411771653779054783848495),(1914,73146875104243433854066857),(1915,616566985941803192001534238888),(1916,130304678666394),(1917,41210814270128568625758067323782545446),(1918,76169411027720789564817562),(1919,11806492703664705560617),(1920,174245343079435780842822754133390645452834),(1921,114852675792886372848328764),(1922,702630266581557309),(1923,14564352155),(1924,1121528813870055541),(1925,75264635309051514633781401),(1926,1121528813870096557),(1927,9187527987483609186358),(1928,136905372475561),(1929,15435874401),(1930,564558995484840857727816499354),(1931,616567590478671114595420389472),(1932,94016834617391),(1933,131950053400672),(1934,1585337445967994968),(1935,10201342041),(1936,1121530462466408600),(1937,1080992560543703119),(1938,824254950418858126),(1939,1139547609419391129),(1940,9187577551825501847724),(1941,95668719845438),(1942,626470506071704371203474423965),(1943,1139514622124294240),(1944,70126220951324129169359015),(1945,6936818029516095471663),(1946,68915671624574030218207382),(1947,96716463925156082155413527),(1948,316947410622438421332469727270),(1949,2596433187819015547555592005935151),(1950,8707921674059747000488),(1951,626472924255488591974731628697),(1952,626472924476858505515962302617),(1954,15839133793),(1956,42041886288399468133360006612479459481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ce42489cb1461 0x90a50fc3f9143d 0x2c86003800d021e 0x9e44a780971d01) (w 0x21d60b08874975f 0x21544cd4e8182ba 0x3d0e27d84130672 0x2dc40ae8eb10971)) (q (w 0x2ebe42a8baf0ce2 0x157c2ad87630ee6 0x3d1e0f78279129e 0x1dac2ae8baf0fd1) (w 0x7bc7958f470f12 0x3ac0768245048e 0x168c3608279129e 0x7ec6e38cd8975f))) (q (q (w 0x3cae47a82a90ce2 0xd141a384131199 0x3d2e16e8f2a9e8f 0x30d413a826b113e) (w 0x3ec07580ed1e8e 0x24ac2d18a550d82 0x3ce400a45a3975e 0x203a5d7c5d50ba6)) (q (w 0x26ca77dc8211df6 0xbec3884f3987b6 0x3d0c2a14f4d8ed6 0x3d1c16e8dc70a8e) (w 0x3a046b24dc79e9a 0x7bc1238dc71acb 0x3d3448589e5048a 0x3a0608f8f4a9b8f)))) (q (q (q (w 0x7bc7a68dc71aca 0x3ac0768245048e 0x168c4f2890b01f6 0xf1403f45a38d82) (w 0x399c157405780ae 0x168c74f407f8ce2 0x35962b087b68b47 0x1f8c75884a318e9)) (q (w 0xafc2b74dc78f12 0x1c3417d87669e87 0x7ec2138ed49e97 0x3d467068f349e9f) (w 0x14aa7a9ce171e69 0x3c043a64f558496 0x1b2c3a287510ebe 0x3492780c7230e9e))) (q (q (w 0x3ec4ae893b152e 0x2a5c57e87ee952f 0x2a5e74f88b31e02 0x3ec33182b71b91) (w 0x2bf62d1886f1a36 0x346c57e86ed00a5 0x1112029c5a310de 0x2bf61a6813511b2)) (q (w 0x2aa4780c4550fca 0x28743f384951112 0x1ac415b87cf0176 0x3ec3d487310fd2) (w 0x14c458855f0aba 0x3a7c4378a55152e 0xf541c24a978b46 0x3d5e2b087ec870b))))) (q (q (q (q (w 0x1cba4adc0fb12b6 0x238407d86a11506 0x21bc4ad87310e46 0x2a5c49585a31d3e) (w 0xf542ed495b99ce 0x2a5e0f08a6a9507 0x1aaa703c2ed1c0d 0x75a7acc7a70176)) (q (w 0x50c6d641d782ca 0x1ecc2df87b09eb7 0x10d421885129ebb 0x3d860ae84b89ebf) (w 0x2aac0528b710a55 0x29613c82450486 0x91c05d812d1189 0x1ac407682b7116a))) (q (q (w 0x1fa405281e101f6 0x22c42af855d04f2 0x21bc52a80531256 0x14e673895b0b46) (w 0xc34096824b048d 0x117c29540a58366 0x3a7448181148b47 0x174a45ac1fb1c5e)) (q (w 0x399a462c80915f2 0x19c24adc2a71c1a 0x256e47a895b166a 0x2cd6199832d0895) (w 0x3cf47b1c183166d 0x17da79ececf12b6 0x7dc7014f6594f2 0x23e41f18c629ecf)))) (q (q (q (w 0x3da609a87ae98c7 0x7ec71781151d39 0x3db670b8a7a9ed7 0x2bc05383bf1281) (w 0x3470b8e589283 0xaa457c88769edf 0xb6416e807e9ee3 0x3dce10b867080ff)) (q (w 0x250604b89411555 0x384c0068e770ba5 0x14aa7bac0070022 0x3dde595834908d2) (w 0x2eba7bcc46b0a55 0x312c62d88d518c2 0x3c009832f16da 0xccc0048331065a))) (q (q (w 0x75c25b4c6194aa 0x90405741d78976 0x13ec1a48ee914f6 0x9e44a78b2b0a4e) (w 0xbb42078c8e9dd3 0x23e40b08dac991f 0x19c45904f7b8a56 0x3ba47708dac9643)) (q (w 0x49408f82ed191e 0xc32774c279129e 0x205a2e3c55f0b8e 0x118c25e4f7d9346) (w 0x3d4c13a8e449eff 0x3cd416e8e7e9f03 0x7ec79a4f8383f6 0x12741768d809f0b)))))) (q (q (q (q (q (w 0x2bc613a8af09f0f 0xfca281c0210a05 0x272e1cf84c91396 0x6d27c4c55d0cc5) (w 0x16840b989e11762 0x107c6674bb18a96 0x59c0af844c9f17 0x3e3e47585109f1b)) (q (w 0x944126808902dd 0x2be464680f882df 0x2ca45cc4c8d818e 0x8cc045816e9733) (w 0x5ac15381e10472 0xbec2a585af0b3e 0x20be2af882e82df 0x600085870181))) (q (q (w 0x1adc0638bf11189 0x4b467c40c199aa 0x3e404981b3022a 0x161e66a80c715f2) (w 0x180452480510001 0x157c432882f0daa 0x3e2028c36507fe 0x23160638af90a02)) (q (w 0x292435583650d71 0x5ac15580b3018e 0x20bc30085a10362 0xbec2af88650a96) (w 0xd7c5f786bc95f3 0x2cc1f98a49073e 0x161c0b586ad0556 0x18042d080c10362)))) (q (q (q (w 0xffc432854b105e 0x11d417d855f194e 0x3e40498f708183 0x30457c4bf1818e) (w 0x3dc607a8f328183 0x20bc57c88c50d41 0x1992060c0c105f6 0x302462c42718f2)) (q (w 0x296417d855f1ee2 0x3066928d6900a6 0x14617d817500a1 0xd7c1cf8bef0eb5) (w 0x5d61ff8a4907e6 0x2fbc3ae81710eb5 0x28dc1e6835f07b6 0x41d08089009e))) (q (q (w 0x1443ab8175005a 0x6c40d9816b0266 0x152c2fa86010b42 0x329c3aa882f10ca) (w 0x1d14391875f0e92 0x35a40608e9f0d96 0x14652c82fb0abe 0x3061ed82550b8d)) (q (w 0x34647a084a31a41 0x34820bac4f11b02 0x5d4216844d08be 0x5bc09681350faa) (w 0x1e0c3e887bb0abe 0x2f7c613416f8fae 0x157c2a5816f0b42 0x3d04153416f85f6))))) (q (q (q (q (w 0x360464c849d08fe 0x341c79f8f2682eb 0x399c1438b1c8367 0xa9c1548183120e) (w 0x20be66a8c8d040a 0x8140c680050091 0x20bc07a82a90556 0x23d40b781750366)) (q (w 0x3043ee416f8f0a 0x1e9c39787bb02de 0x5be0298a5905f6 0x34647a08b5f1335) (w 0x3604278805319aa 0xaa477c8f40905f 0x20be6c0882f01ea 0x2ccc1be83e30825))) (q (q (w 0x2cdc0638d071e4e 0x2b8c6624a498556 0x30b257cc3e51656 0x29240b582fb0abe) (w 0x3592417ca59105e 0x30440b4a498abe 0x158435f4b1d8f8a 0x18041b283f50802)) (q (w 0x31c58e88651492 0x3ccc17d855f0166 0x2a2524c2fb0abe 0xdf406c84130776) (w 0x305426785430a8a 0x7dc07980c7019e 0x176206cc2a70556 0x174c245849503ba)))) (q (q (q (w 0x1e7c0f08c5b0906 0xccc004832d065e 0x33540638bf10552 0x104c5c380a883bb) (w 0x13dc02b847f0a8e 0xa8c68c8e9d09f2 0x171a02bc0d901e6 0x225430389c107b6)) (q (w 0xaa407c80930cca 0xbec66a81dd00ae 0x20bc52480d9031a 0x15e0298a5902de) (w 0x1edc4628f690b51 0x7840b582fb0efa 0x151423f8de283bb 0xe340ee45a98a86))) (q (q (w 0x36402b80f50552 0x14c52c816f1492 0x21040534057905e 0xaac59b80f3042a) (w 0x157c02b8f19054e 0x2f4c0298a5905f6 0x11dc46986d480af 0x360475a848b07f2)) (q (w 0x12a206cc36509e2 0x6a41c08cd11d62 0x15142a380e309fa 0xfdc1fc8d450166) (w 0x3643ad839f0daa 0x19ac1b28601139a 0x1d343a9875710ca 0x2cac7938f2882df))))))) (q (q (q (q (q (q (w 0x360464c849d0936 0xe2c3ac41dd89e2 0xfc22e3c4950953 0x13741fc84c51546) (w 0x259c2e385430a8e 0xe7c43286690c02 0x157c0b781dd0eb6 0x5be3a6875305f6)) (q (w 0x1d720eec41f088d 0x1d24630816f0182 0x14402b8e9f0e46 0x14c52c82fb0abe) (w 0x250408a8c1480a3 0x3340a5811a80af 0xaa44818e030c6a 0x7ec32f8a131daa))) (q (q (w 0x44c08d8f348183 0x3d442a3416f8c2a 0x272c1f981e107f2 0x4522e3c39f11ea) (w 0x33474e86350296 0x7ec50982a91206 0x20be12589b28ccb 0x31c06782a300ad)) (q (w 0x15e04a824512aa 0x292462ce7f1f09 0x152c052c5cd0b42 0x234e04a82fb0abe) (w 0x166a028ca5900a2 0xa1c7bc49b39dd6 0x9fc27a85269493 0x2c7609a8daa9547)))) (q (q (q (w 0x2f7e1b2839f146d 0x2fc61dd83c30151 0x2d52646c34d088d 0xf140554b559652) (w 0x9e45958f770a4e 0xac417d8eae878b 0x1460288cc594b2 0x1ee266ace131829)) (q (w 0x3466a4d078716 0x9543db4cd59cce 0x24645d74d198e56 0x1c008843f026a) (w 0x33547098671001a 0x17725d7c3ed1eea 0x348600680070022 0x359661a824b1581))) (q (q (w 0x2aa757c9b11829 0x142055c3e300ee 0x1762775cd251792 0x3c6600680070022) (w 0x3ca60f4839f0995 0x19241ea84ef00d5 0x3b842bf8a310f6a 0x142c297824b04a2)) (q (w 0x1b642af866912ce 0xad43d6877d0f56 0x1ac3da4f338566 0x3ccc1864f3f89ba) (w 0xbec2af854b0b9a 0x13740354f338f4e 0x3ad479f85449e83 0x3d441fc8f329ea3))))) (q (q (q (q (w 0x157c33489670f4e 0x3cfc2934f3385f6 0x3ccc183824b1dc2 0x152c2e6840f1656) (w 0x1e9c7a887ad0efa 0xbec2af866912ce 0xbec698872b0d56 0x15bc1c28a309dc3)) (q (w 0xc341c2c55f04a2 0xbec2af854b0b9a 0x1f44799c2b3056a 0x2eba3c1c7830dbe) (w 0xe2c3ec84a31d62 0xfe42a2854709fa 0xa4463087d30f06 0xe123c1c2fb0abe))) (q (q (w 0xe2c37987f90f2a 0x157c2a585cd061a 0xe1615982b505f6 0x2ebc27d8c8f1eed) (w 0xf4c7938a490a4e 0x157c125894f1462 0xe1418686f385f6 0xa44630854b0b9a)) (q (w 0x20521c2c2fb0abe 0x3bcc1c5881b092a 0x151c26e848b00d6 0xe141fc8eb50a8a) (w 0x259c33589cd0f06 0xe1617d855f0cd2 0x2f40b6808b0655 0xa540b884cb017e)))) (q (q (q (w 0x18040f4839f1396 0x259c2a5857910ca 0xe1433147838cd2 0x1af21c2c2fb0abe) (w 0x1e5675a85451e82 0x93463187830d79 0x3ccc183824b04a2 0x1a6c353879507f2)) (q (w 0x17341c286af0d66 0x157c33489670a96 0x2f9a1c2c2fb1a62 0x152c2e6830d0de6) (w 0x1ce2353c2fb0abe 0x122c779838b1b12 0x151c1fc86a68de7 0xe1439786a10de6))) (q (q (w 0xa446988ee118c2 0xbec33589cd00a2 0x3bac74f855f14b2 0x157c17d8f3880a3) (w 0x1441c687b71a32 0x14674f8a591dd6 0x14602888d314b1 0x1421c2c2fb1ac9)) (q (w 0xffc3eb4051998a 0x69406f46a79032 0x2541c240df85e2 0x1bce0d082fc834b) (w 0x253c29d849b1e15 0x12140ce8de48f07 0x135403388808f2b 0x3b4426a47f989a6)))))) (q (q (q (q (q (w 0x13d474948d389a6 0x2ebe03780dc9397 0x122c20f84170a81 0x39bc0b98ef308fa) (w 0x105e27b87cf0f52 0x122c24a8ef30fcd 0x1e544f087e697cf 0x1c442a182b118c3)) (q (w 0x2cac2914c638522 0x1f9c259849b08aa 0x122c5f38ef30fd2 0x7a426e841f18c6) (w 0x1e243f1806b1e52 0x1fe45b54c638e22 0x269458e841f08aa 0x2d8423e4c8f89e2))) (q (q (w 0x1f9c7378173082e 0x13c464787e51d9e 0x27344b38c630fd6 0x19ac3348637109a) (w 0x1c443d487bd108e 0x105e39887cf0522 0x5cc21089b3035d 0xddc2a349b39cde)) (q (w 0x1e546868b618906 0x4d44d987e7092a 0xa4438887e50856 0x117c5cc4c638fd6) (w 0x2e64444842c9733 0x22263c48c6308be 0x1ea409a88d9191d 0x2aa2631c7310522)))) (q (q (q (w 0x1f945488b2b0942 0x1fa444484f118c6 0x1e243f184170aba 0x105e39887bd0e22) (w 0x105c444c92b1ead 0x105e0288f4d0e62 0x2be47938f7b18e9 0x1e243f182791dd2)) (q (w 0x140e281854295f3 0x173c21184e10989 0x45c2be83870b16 0x2f9c3f4887f0aaa) (w 0x1fac1cf85030916 0x1c443c386e30fc2 0x329443541178fda 0x1f94686834d083e))) (q (q (w 0x150c2a38a9f081e 0x31321c3c7a90f12 0x2be408b838717ce 0xad415987e70d62) (w 0x27344b382b1056e 0xe147398637109a 0x152c423866b0cd2 0xa4438887a90f7a)) (q (w 0x1f9208bc0950f9e 0x10b44d982b39732 0x1fac38887890fce 0x10ac3ca8b60870b) (w 0xe162508291070a 0x2a4c5b88ae31281 0x1284554838516d6 0x91c1e2812d067a))))) (q (q (q (q (w 0x24ac2ae82790fd2 0x14c20b8095022e 0x1447a687890fc6 0x1f9c75780f8822f) (w 0x107c059808102d6 0x269c0b88c7d13c2 0x1ef41cf81e91e52 0x259c2a585790572)) (q (w 0x26921c2c7cf0cd2 0x26542c587e5084a 0x93412887e70afa 0x14440b5817302da) (w 0x1f841c287eb1d8a 0x196c15c87bd0dc6 0x1ea4335884d108e 0x14c7c787310e22))) (q (q (w 0x45c4598f4d0fde 0x22cc38881a500a2 0x14408b87ef0572 0x69665387e4822f) (w 0x235c63a812d1b1d 0xfe40598b33160a 0x10b473786d507ee 0x2194300839f0fce)) (q (w 0x1ef43d487cf0fd6 0x8b40b84385834a 0x3cbc79e422d8452 0x2b3c29243878fc6) (w 0xa1c5ce84671652 0x6941c281b3070e 0x1fac1cf866912ce 0x1cc43e787890fc6)))) (q (q (q (w 0x2c743f243858f7a 0xa1c5b5845508ce 0x21344e680d91e5e 0x31bc7a440d98cd6) (w 0x4d44d287830c46 0xb743f2841f050e 0x5d47678c9b1e5e 0x13c406c87e70366)) (q (w 0x1ef43c487e3070a 0x36639887a90f9e 0x1f9c2168f3b0565 0x1ea43de87110f12) (w 0x11545aa41b38fd6 0xace3f4848d0966 0x1e243f3842d0366 0x161c35841b38e62))) (q (q (w 0x33ec18382b1058e 0x173446b812d045a 0x1f3c1cf854b0b42 0x1294554422d8f7a) (w 0x9fc1438b2b18ea 0x1e243f18e931522 0xc1c1288490870b 0x3d8a1c3c4b30a62)) (q (w 0xa1c1838c750562 0x1154292824b04fe 0x13941c287e9070e 0x132c26281e509ba) (w 0xe7c0d9822d083e 0x1e1c37187eb034a 0x211c31b854b0b9a 0x3643f7866912ce)))))))) (q (q (q (q (q (q (q (w 0x1ef439887110f9e 0x1e245cc82b2834b 0x122c55487e88367 0x6cc20f8477147a) (w 0x18dc7378ca70fca 0x1fbc33589cd108e 0x366398871101b2 0x3c5c1ad81831955)) (q (w 0x326c46b84f3025a 0x1f9c65387e5084e 0x1e243f181a501b2 0x26a206cc7310e22) (w 0xfdc265816b0166 0x16843008989035e 0x269431186210c36 0x69609a839f0842))) (q (q (w 0x134c3378dc71705 0x6943f584f11cfa 0x1f3c3de87e50c6a 0x3cbc2a141a58fce) (w 0x13c413f82871b8e 0x2e6422f842d16d6 0x1e243f38e6f034a 0x75a0d2c7a90e22)) (q (w 0x6be24a89bb0306 0x3cbc143846b16d5 0x2aa4215417582ea 0x69424a81af02ea) (w 0x364459855d0fd2 0x45c3a78f4d00a6 0x1cc206cc0510e62 0x1447a680d91112)))) (q (q (q (w 0xd34210899081b3 0x1fa42ae8c3482eb 0x10b40ba87e51732 0x1c443d487890fce) (w 0xe7c123812d03c2 0x9e412281fb0fd6 0x1ef43e7874f012a 0x10ac77c8f80834b)) (q (w 0x6344d88039090e 0x15c07c8dd702de 0x255412281fb034a 0x1d3c3c487e304f2) (w 0x2c943f24039812a 0x2cc2e387ea80af 0x1ef416e8e810cca 0x5be09287cf012a))) (q (q (w 0x257405981e11c41 0x137c36a83f70992 0x34d469d41a5873e 0x284c060814b05b6) (w 0x1fbc0d287eb03f6 0x15c7c0812502de 0x19a42f5860112ce 0x1f8c3f38e6f10ca)) (q (w 0x1d3c3d487cf0f7a 0xe43f6892b012a 0x14c7a6811701b2 0x9d405740c180a2) (w 0x2cc43368f5307a6 0x1f8c7c187e30fd6 0x78401e8f3482df 0x10ac1cf84df0992))))) (q (q (q (q (w 0x1f3c3de87e30fd6 0x4b40ee403d812a 0xf40fd8a131daa 0x19ac334884d12ce) (w 0x1f941a687ed012a 0x5bc3f787a90f7a 0x1f3c3d487bd0fca 0xb74462403d812a)) (q (w 0x69c242416f9662 0x78420f8cfc834b 0x137c4b384c91672 0x3d3c3f58669073e) (w 0x3e040c1816f0fde 0x24ac3f680c1007a 0x1d3c06c80950072 0x3d343de87cf022e))) (q (q (w 0xe602980510fc6 0xf61cf81e902e9 0x18842fa841b16a5 0xb32028c421134a) (w 0x278412c84e30332 0x7a40358a3707ee 0x16bc4328601073e 0x14e33489670a96)) (q (w 0x24c1e7834b18b5 0x2ca405740c18102 0xe601c8ce681b3 0x22c04485d11ac1) (w 0xe7c33683d107aa 0x45e43286010bea 0x36658b8f8d01b1 0x5be09a81730b3d)))) (q (q (q (w 0x39c20ccc46d0691 0x163413341af88aa 0x75e27a85248367 0x336a0eecb2916ed) (w 0x4b466741e59a56 0x96620086a4845b 0x13404685810f81 0xff45d083f715d6)) (q (w 0x233c2fd85e907f6 0x19a4530866b0daa 0x12e2046c39f06ca 0x2ec14c4267834e) (w 0x33447308d2102e6 0xb36290899a8567 0xb541c2c0ff0639 0xf160cd8e66870f))) (q (q (w 0x3cec3de441782ca 0x1f9c39887eb0fca 0x1096166841b8f52 0x12466f38efb0f6d) (w 0xacc252c1d51335 0xac416a82e705c6 0x297418e83211e8e 0xace53088af01fe)) (q (w 0x2054271c1351319 0x13963ad873d101a 0x122c3a782d50a05 0x108423e847702e6) (w 0x1f9c3f587e51cde 0x29844eb84250566 0x2782159ca550072 0x1f6c3eb82b103d2)))))) (q (q (q (q (q (w 0x3fc397831d0e9a 0x14c609a8838884b 0x295401c83870849 0xb346ba42b38566) (w 0xacc01c8557059b 0xe1e1c3874e8567 0x4d43d4803d1d3d 0x1f941c387cf0e62)) (q (w 0xe415987e70fd6 0x2d4c40442b394aa 0x14c4ea43878f62 0x2341b287550dd6) (w 0x3d7c53089d716a6 0x6419288470c9e 0x233c1ed8ba31742 0x359c3d740198cd2))) (q (q (w 0xe1c00c87490e56 0xf6c33488cf1146 0x20340b788148033 0x124400c875b0e7a) (w 0x3cec3ea40199d3e 0x1cbc74f87db0fae 0x336200cc0190f4e 0x359a029c2d512b6)) (q (w 0x1fac3f2874f1146 0x6600c86690e62 0x205c410852d0eb9 0x5be1738e0a811b) (w 0x250c046855718ea 0x14c00c892d1296 0x92c142828104f6 0xe4181809f0566)))) (q (q (q (w 0xd94397405394aa 0x1ce40b9842108fa 0x275c65387230e56 0x152c2d084e514c2) (w 0xaf452086b6811b 0x20440f489e10562 0x1d5439b8809101a 0xd3408b408d811a)) (q (w 0x1f5c37787f50f8a 0x85c70141178f62 0xf8c5e18b43024a 0x45a159cb2f0a4a) (w 0x19a430e81351072 0x11041a6872c870f 0xe1c39587390842 0x1f0a1c3c6690c3a))) (q (q (w 0x10243ea86d5073e 0x20241f1c8110d6e 0x1f221c3c3870f5e 0x1ed4334861d163a) (w 0x11541c3873d101a 0xe1e52a8bd90566 0x45e39c81171011 0x78415888fb1c05)) (q (w 0x137c20484c70a6e 0x329c39f87410d42 0x211c32d83870842 0x29a408b866912ce) (w 0x295401c8053011a 0xe1c1f187ae870f 0x14c0468a69022e 0x2032046c03914aa))))) (q (q (q (q (w 0x2954046873d194e 0xc7c5808b36811b 0x295208bc2d30202 0x115c6b64387994e) (w 0x2cdc28a819b08aa 0x30c43a086c909be 0x9ec02983870e7e 0x92c14280190522)) (q (w 0x27c01c8303011a 0xe1e52a88470c9e 0x204451783db0f85 0xa140298387101e) (w 0xe1e01c808d0496 0xaa415782d11ccd 0x2cc6c387da87c7 0x45c35e840907c6))) (q (q (w 0x228c2fd823303c2 0x208c09a866914c2 0x20343da87ff102a 0x9ec00c83870e7a) (w 0x23412582850502 0x295401c8303013e 0x6652a841b00a6 0x1f7c2a880510f99)) (q (w 0x204441187b91032 0x1ef2028c5510e82 0xf63e78135007a 0xf43a781af0565) (w 0x1fac3f281350842 0x1443d487e70e62 0x14c00c8927050a 0x398200cca550072)))) (q (q (q (w 0xa042a1831f0346 0x1ae460c8a5d05d2 0xe7c0358ead09ba 0x1ce43ab80ff1d3e) (w 0x29842fd866912ce 0x1dc282403d8fae 0xba4142854501c2 0x14607f8c1914ba)) (q (w 0x7a477989df0529 0x2cc02886a302e6 0x1b541fb83f90802 0x295401c8e9f073e) (w 0x275c2fd88af06ca 0x4b4638405394c2 0x2974571824b06b6 0x29b40598f5900a2))) (q (q (w 0x1eb43be817303d2 0x6421680530e92 0x19a44518039007a 0x144350405394aa) (w 0xfdc75683f90166 0x1cac1b285f90daa 0x29842fd80530e46 0x3e2028c039007a)) (q (w 0x4b404080b319f6 0x7a46388e5314da 0x10943a6824b02e6 0x19a4451842d01fe) (w 0xe401e801900a7 0x1443978a5500a2 0x5c4045856a807b 0xd9c05e88170c2e))))))) (q (q (q (q (q (q (w 0x28dc1f984df0846 0x259c1cf806b1e52 0x1e4453085fb0cd2 0x1a9c74f81e90dde) (w 0x1d5c39c87b11032 0x33344398a5480a3 0x10fc028854b0b42 0xe201ec03d0032)) (q (w 0x6401e87d700a6 0x21cc391405194aa 0x152c2d087d700a2 0x38f201ec03d14aa) (w 0xa1413d88ef1c16 0xb54297831f063a 0xf401c80ff00a3 0x2cdc21c83c480a7))) (q (q (w 0xc74140827b162e 0xb4c0808077863e 0x1edc7278e6c811b 0x1dc1ed82cf05a2) (w 0x1e9420486c11462 0x2341c687b90d56 0x10b401e80530072 0x30fa01ecd270032)) (q (w 0x29543f3854b0b42 0x257436a4053807a 0x3fc3de8051073e 0x2343e787eb0fce) (w 0xe401e87a900a6 0x205a01ec019085a 0x14e40c88130a42 0x1de4a58e0b1be9)))) (q (q (q (w 0xba452e82850502 0x5cc54a408d9832 0x1aec43187590176 0x2ec2008a94822f) (w 0x14843ae86bf1346 0x1da0b8ca55022e 0xc74142828104f6 0x156c04681710562)) (q (w 0x1de01c80ff0aae 0x1e8c493892103b9 0x2362a8855b087e 0xd943d985210f6d) (w 0x156c01c808d00ee 0x14c00c842d0aae 0xf42ad85570aa2 0x14843ec40778072))) (q (q (w 0x155c2ad808d0fba 0x10b400c803d00ee 0x12c477940778072 0x2ec14d85b9139a) (w 0x1fa435887cf02e6 0x7a414285210bda 0x6be1408c7482e3 0x30641748a5d1c16)) (q (w 0xa6c45683f683bb 0xe7c0ee86b10176 0x1ea41b287eb0f7a 0x5c44a587cf02e6) (w 0x5c63f581e90f52 0x249c2a78b990fd1 0x1d3c0b881dd8fde 0x1dc3c487e70e62))))) (q (q (q (q (w 0x642168a550072 0xb340464077807a 0x10b400c803d0aae 0x14844d7408d8072) (w 0x75476341718f52 0x140c251865719be 0x10b416a81711296 0x1dc046878903ba)) (q (w 0xe42168019007a 0x234c090846e8033 0x23e42788b6b07ca 0x2b8201ec2850a42) (w 0x205c3eb834d07b6 0x1ec440487f50dde 0x4474e40778e72 0x10f40e9808d8ce2))) (q (q (w 0x2974469831f0502 0x77607f8c1905d2 0x1f543a684e30e5d 0x18240ee883e8567) (w 0x168403b82b3108e 0x18d401e8e9f0a96 0xe1e1ed8848859b 0xe1c6f389a30b3d)) (q (w 0x234c125841b89ba 0xf452a8c1914ba 0xac41c581168847 0x1fe208bc365063a) (w 0xf452a824b0836 0x3d644b1441b8c6a 0xc7408b82b10e92 0xacc16684230836)))) (q (q (q (w 0x152c45785a100ee 0x295407f8e9f14c2 0xe400c8635007a 0x2ec6c983f480ef) (w 0x1f7435f83650802 0x268c3ae8a5503ba 0xace0e98df4822f 0x4d440b81170f6d)) (q (w 0x250c2ab892d1296 0xe431a803d00ee 0x384a01ec01914aa 0xc7c140807783a6) (w 0x30641748a5d03ba 0xb8c469411781fe 0x92c26e81dd863a 0x36422a85190a26))) (q (q (w 0x384a060c0ff0182 0xe1a06cc2e705c6 0xc742a1824b09ba 0x362c2458b9301b2) (w 0x1e141ed80c1083e 0x20fc3eb87dd0e9a 0x193c46789d7022e 0x211c3348a610c12)) (q (w 0xf400c8a550a42 0x266c74f803901fe 0xc840ea80d88183 0x20a47094117863a) (w 0x45c140827b01b2 0xc7423380d8822f 0x1132166c28516d6 0xa04190816502ba)))))) (q (q (q (q (q (w 0xb9c1718df4870f 0xc7c13d82b28837 0xace290841b063a 0x252c14284f103b9) (w 0x252a0eec3870566 0x3fc0ee8117059a 0xe401e80c10aae 0x19c4701403d8032)) (q (w 0x3d9c060c1d503a6 0xbf4477411783a6 0x23d4297811719be 0xf400c899b05aa) (w 0x84c26a403d8072 0x329c7ba41dd89ea 0x75452a81dd1952 0x272c70941dd83a6))) (q (q (w 0x7540e981dd0c6a 0xa144a78b2d063a 0x351c7668cd083bb 0xb3611084d48567) (w 0xacc73043878426 0x1c12159c2b1070e 0x18241598e131832 0x6840ea8e9f108e)) (q (w 0xf452a831d0642 0x108e01c801903ba 0x21f43fc843d0ce1 0x9ec5c684259c26) (w 0xe40ee84230502 0xc6a0eec03d0032 0x772211c1d31b3a 0x2a6a0eec03901fe)))) (q (q (q (w 0x1544692446f88be 0x266c01e81dd0923 0x156c2a8881e83bb 0xb9470982b28963) (w 0xb9414084248567 0x109660c831f0642 0x138e3ac81731025 0x13961a284390ded)) (q (w 0x3b04046ce130119 0x45a281cdd5141a 0x334a08bc129059e 0x75408b808d1c26) (w 0x1c82281cad70a06 0x2b5c59681d5022e 0x45c506456b8072 0xa043388e6a822f))) (q (q (w 0x19c22becdd50642 0x7547098d4709ca 0x45c2b5857d8afa 0xe407f803915ae) (w 0xf60ee803d0032 0x266a08bc2cf182d 0xb9c0d7403d807a 0x6be18f8321141a)) (q (w 0x31d40eec2e3182d 0x6be0d781d503a6 0x2ee42b5c0bb0f9d 0x109449382b10d62) (w 0x10963a78b2d063e 0x1ac4158856b1439 0x31d413d8c19063a 0x6bc21281d503a6))))) (q (q (q (q (w 0x3fc626874f02e6 0x1f9c00c8a550072 0x6bc6264425807a 0x31d40ea8b2c835f) (w 0x26bc08b8ad70afa 0x1ea400c8039035e 0xe407f8425007a 0x33442ab8bb08033)) (q (w 0x14840ea8df51cc2 0xc7417382b103ba 0xf64cd82710642 0x6be09580111641) (w 0x295400c80ff0079 0x3fc190403d8072 0x642b5c271084b 0x254755457d8072))) (q (q (w 0x13940d783150b03 0x15f40ea81d3007a 0xe1401c801904e2 0xf601c801904e2) (w 0x22f42bec15d048d 0x9c407f80950642 0xf601e899a8b0f 0x1440ea84e5113d)) (q (w 0x140c08b832115ae 0x14613880ff012a 0x74c06081ef1c05 0x30616a8cdf11ea) (w 0x9c419086c10631 0x385c4a681ae8633 0x139418c81d303aa 0xe400c82710182)))) (q (q (q (w 0x31d201ec99b007a 0xc840d081d50b02 0xe413880ff063a 0x6601e8019189a) (w 0xf60138e7514a9 0x5740d740c181fe 0x91412381a10426 0x3fc04a831d0642)) (q (w 0x1444f282f70ea6 0xe400c80c10b0e 0xb8c7a38cd48033 0xc8418e81a10bda) (w 0x384c21d879480a3 0x39243da431999aa 0x1ee47ac85511d6e 0xe343a4872b0f4e))) (q (q (w 0x39243f5450392ba 0x3c0429245819d6e 0x2ec2c089271d26 0x1d3c35887ef0f9e) (w 0x257428187a90e62 0xc6460c82210426 0x295400c8e9f00a2 0xc740d082b10182)) (q (w 0x14601c832103aa 0x3fc0288c4d1336 0x2b1c66a40518072 0x10ec6f245039baa) (w 0x140c0e98e1319aa 0x64028827b0502 0x140a028cd5f0072 0x140e07f8ec1022e))))))))) (q (q (q (q (q (q (q (q (w 0x160666a8e131b9d 0x74c2c5c0ff022e 0xe400c850303aa 0xb4418e405180a2) (w 0x357a281c0ff0b16 0x84c18c405180a2 0xc8418e82450342 0x14413880ff012a)) (q (w 0x6428180390032 0x6601c805104e2 0x6476081d50b0d 0x15ca00cc03900a2) (w 0xc6a01cc12509f2 0x3c842a2405183a6 0x3400386e08a07 0x2dac6d645878022))) (q (q (w 0x2e4a2c5c14308ce 0x1fec78c458d892a 0x17b60e982fc8b8f 0x185e34183e10f6d) (w 0x1f4c2c3461b871a 0x18862f6899a8b0f 0x2eca30dc61b0839 0x38f418f46a784da)) (q (w 0x38c407980eb0cca 0x20bc6fa46659e56 0x348429081af05d2 0xfe420085c7119a) (w 0x1b741ee841d0716 0x212c3108e5f0b0e 0x39b2360c1ad0032 0x296a310c6c10c42)))) (q (q (q (w 0x85c29085451b52 0xc740768245178e 0x188413482e3155e 0x37fa310c1ad0032) (w 0xb9c13985ed0cca 0x3ac5b18ccc8ccb 0xbdc1738665063a 0x1b0673384588ccb)) (q (w 0xb54364c8f51c2e 0x199617b866519a2 0x3b412281ef1999 0x199413482e3063a) (w 0x3b42be466585ee 0x15f6137831d0636 0xc840768947048d 0x9bc4cd86f783aa))) (q (q (w 0xb5466646218c42 0x188417b86650afa 0x2ac445a462199ca 0x2fbc0cf8aec8ccb) (w 0x1a641f088248e5b 0x1e464ae8a308f07 0x1f2620e83ff1a49 0x74c77b8217035d)) (q (w 0x1f4e5568d9f129e 0x2a3c0f9842714f5 0x186c1ff87828fff 0x1a641ee87cc8c37) (w 0x1c860e987208f07 0x2f1230dc61b0f91 0x4840ae81651616 0x20c420e47c984de))))) (q (q (q (q (w 0x37a417281ae902b 0x3f4139894f063a 0xc6427281ae905f 0xc746f482d305ca) (w 0x1c8418f483181fa 0xc641598e108e43 0x1c8415882e50a6e 0xffc20e860b11ca)) (q (w 0x36a407e8d691a4a 0x1bfa159c1ad0032 0x9a41598ad71946 0x644178da91062) (w 0x2282159c0fd035a 0x3f4159831984de 0x30a417942b39336 0x122c74989a10426))) (q (q (w 0x9cc29b853909ba 0xacc3c847218562 0x20c61ee868e905f 0x1f4c589865d0e41) (w 0x6441783d30f06 0x9cc159895d035a 0x9141678e8c8e43 0x1c846cb8e17035e)) (q (w 0x647518273129e 0x1c86159895d035a 0x3a7416784370019 0x7ec3328f6b11f6) (w 0x36cc41746659562 0x1c8639081ad0032 0x3b40758b631c89 0xb3c16881ae8fa7)))) (q (q (q (w 0x9140fd8506905f 0x15407687d3048e 0x48c0908f110f92 0xbcc751850784de) (w 0x1c84090811f0afa 0x6b400c82b312ba 0x253c417831c8567 0x37fc159472184e6)) (q (w 0x2d8c0a0814e905f 0x3b407587d3048e 0x20bc139894f0e42 0x3434272414f835a) (w 0x19c470983450876 0x9145b181d903de 0xc7418d80ed01d6 0x35e47028e1089cb))) (q (q (w 0x1bfc6fa8e1307fe 0x3612390c24b0b0e 0x12ea3e9c0fd018e 0x2b5c0e980eb1df2) (w 0x139413487211336 0x6b400c814f1b52 0x165a272c82f0566 0x295c332860b1c76)) (q (w 0x397c6fa872112ba 0xb3c16882d30dfe 0x36a441784e50562 0xacc0d68019029e) (w 0x3b443a8246829f 0x53c137857d062a 0xacc25283208567 0x19620a7c14f04de)))))) (q (q (q (q (q (w 0xf0c03e42b387ba 0x3392071c0dd01c6 0x266a0a7c621029e 0x31a433844a583a6) (w 0x1886683881e89cb 0xfa2332c6711231 0x2dac47c8bff08da 0x5be092816e8e43)) (q (w 0x10aa417c4951bc9 0x3c7241fc1211eb6 0x186e30d87df1a7e 0x2062425c63510f9) (w 0x3d6a435c75f02e6 0x365c7b648738242 0x14243ac273129e 0x1c70c405185ce))) (q (q (w 0x15ca43ec00d0256 0xb9c5ba487f9782 0x22862788abe9113 0x3dfa45acd450e99) (w 0x43c51248bd83aa 0xe5c2e348c58022 0x23be0488a2c91af 0x81e53d82071b59)) (q (w 0x206c4098e1f01a9 0x25060e98ac69243 0x34824a3c48d0ccd 0xf743e3494d8d6a) (w 0x36e43e249558d26 0x19f41ee874a92b7 0x19cc1ee86ac92c7 0x36840a58c84931b)))) (q (q (q (w 0x2656181814e9323 0x99e0e98267063d 0x1d7435184df1c1d 0xbdc33e875f0eb6) (w 0x20a617288289343 0xfa419e84ab097d 0x26ce04a8e5c9347 0xa5a060c0c11215)) (q (w 0xbdc14c429785ee 0xa6e17b829a8533 0x16c214ac2f70529 0x3ec74d45b18432) (w 0x1f4e17287d29397 0x37ba0b7c52102dd 0x17c70049d584da 0x277e0908e4e80bf))) (q (q (w 0x3a024f0c55d0619 0xbec1864a1d824a 0x290617c8efe945b 0x39a2534c1251c15) (w 0xbdc54a4a9b833a 0x21560938854952b 0x124a2c5c2770b15 0xbdc53644338866)) (q (w 0x187e180861e8927 0x78a2b0c2f90ac1 0x49c44d41e38216 0x29b62a88afa9137) (w 0x2f1254fc3011445 0xbdc5624aad84e6 0x2b1e4a78ed8958b 0x2782567c2f71ca5))))) (q (q (q (q (w 0x154478149e185f6 0x2bb617b8b2695c3 0x15822c5c1210b15 0x26c6ee45618ab2) (w 0x2074490880a95f3 0x2e8c3bf4921872e 0x399a3bfc3250f32 0x19c43604799833e)) (q (w 0x2bee05d8bfc8d83 0x2c161718bc7155d 0x369a590c19b0321 0x12343f34b2584d2) (w 0x2cbe19884d2964f 0x1a8a5a1c42119e1 0x391a5aac74d080e 0x1fb43f587ef12ba))) (q (q (w 0x1c00688c496c3 0xb3c3e4812b09ca 0x684139894f0a16 0x4840b28aac8f93) (w 0x2e841a687d4918b 0x66c3644aad879e 0x2c9416a8861063e 0x1adc05d87d48d93)) (q (w 0x2dd607e82f296e3 0x44a484c13b1211 0x51c6ed4b7783f2 0x2e6617b88689707) (w 0x2e763a583db0e9d 0x2c0e0c48b03197d 0x1c0e0a3893f0e05 0x25fa238c4710975)))) (q (q (q (w 0xc6452a81d1141a 0x1fbc1ed87cc92ff 0x236e17288da9763 0x2ee626f84211b6d) (w 0x30725e0c1211de9 0x306c0e04bc384d2 0x37d41ed8c74978b 0xf6c3f446dd8dba)) (q (w 0x1d723e3c81d0f8e 0x734190481d973a 0x2f6620087dc973b 0x1b225f3c12d1071) (w 0xc7c18e8e3d04de 0xa9a364cb2505aa 0x399a5f7c243036e 0x70430a8bfd82f6))) (q (q (w 0x305e0fc823b172e 0x2e5a60dce1717dd 0xbec38d4c1d8276 0xb042ed4c318ee6) (w 0xaac16e8f6e986b 0x318e20085f0987f 0x30fe61f81811edd 0xaac15481f90221)) (q (w 0x33406385dc98df 0x33c06685d8991f 0x15d62ba89e09947 0x32960c481f9055d) (w 0x2c4212cc2590ed1 0xbdc6984b118562 0xad615a856e994f 0x32ae06680cf0c0d))))))) (q (q (q (q (q (q (w 0x28b2662c34d0f69 0x3b7a376c2fb0dda 0xcbc0894ccf873e 0x32940c482af0912) (w 0xf3c662880c99a7 0x73c60e480d9742 0x44c4dd8d46983b 0x331608a8111023a)) (q (w 0x70266ac2651401 0x33f60e78ce58276 0x2c3e42385c3161d 0x20be4dd819d105d) (w 0x91a5edcbdb18dd 0x19c543498f931e 0x2b61ac80ac950f 0x38aa637ccff0ec9))) (q (q (w 0xed41a44d0780c6 0x2fb444282989a43 0x71c0b18bfc910b 0x61c1574bed838a) (w 0x34c644c89969a4f 0x36841248095051d 0x47408c810f0226 0x25a64b489a69a7f)) (q (w 0x351616384df12e9 0x27c256acad50e39 0x281426a4d65858e 0x2ca2502c5271452) (w 0x5746a94d6788be 0x35b673b845f089a 0xccc19880131895 0x10dc21d84829af3)))) (q (q (q (w 0x362624a8d0c9b0b 0x1f3a4cfc99f0e49 0xe2c40f4d8f9336 0x365e31087ee9b27) (w 0x2a526cec2e11d95 0x367e1b280bb057a 0x39226d0c27d1bd1 0x367a54bc2f7152e)) (q (w 0xcfc2084d9f82e6 0x13d45484da7867a 0x36e60ea80549b6f 0x371e1bb8ed70dad) (w 0x36e44148d9d18e9 0x2d1e2358b469053 0x2a5e15e80bb152d 0x1374293824b10f5))) (q (q (w 0x281c02a487b8a6e 0x2c9c3f44d9d8506 0x20a607e8828964f 0x2e726e7c48d1de5) (w 0x236c70982818502 0x28f25cec1011832 0x18047564a3d86ca 0x375e14c83990b76)) (q (w 0x10dc0918439162d 0x2ec15b8a949bbb 0x1f9c3588e6f02e6 0x2dee19e8b7a9bdf) (w 0x37fe2ad855f0ee5 0x38063d485570f6d 0x381663a85571be9 0x1f9a705c1d503a6))))) (q (q (q (q (w 0x29540b98f7d0aae 0x155c3e74e0f8522 0x37bc3b54e198fba 0x387e72886349bdf) (w 0x5c6290899b02e1 0xc2a710cf050f71 0x5ec3384e2b85f6 0x32c5d24e3183ee)) (q (w 0xaac71882a8974b 0x260643b89809c63 0x38ee3d485510f71 0xa9a156c16b0559) (w 0x2e9443b80c90222 0x2c9c3f740cb8196 0x38f6080828c974b 0x442724c1cd19a1))) (q (q (w 0xddc4874e4f830e 0x1964398490f86fa 0x4d439d4e538e82 0x3c6c3f74e5d9016) (w 0x15843f644b18962 0x283e5078a109cd3 0x1992735c16316d1 0xec43046659c26)) (q (w 0x27ac3db4e7196b6 0x385c420824493d7 0x3424123489f913e 0x71a44fc89f0276) (w 0x7e412081130036 0x164e71b85928037 0x3d451c8c17055d 0x7040a2813b0386)))) (q (q (q (w 0x305e1b283829473 0x14844114e37869a 0x206e2ad85511036 0x2dba411c46b1775) (w 0xccc5974b6f84fa 0x2eee2fa83ce965f 0x294e2a48a530799 0x38b273ac5e90705)) (q (w 0x4d454f4025804a 0x38b67398630953f 0x17fa739c1d31135 0x84c1034e759cea) (w 0x54243ac87514f6 0x9f465d4a7b803a 0x747544e778506 0x70a00ec1c10386))) (q (q (w 0x1ce260fc1c1183e 0xd7c1f84e7d86ca 0x37543cc84b89d03 0xb5413e8b369d1b) (w 0x23d45fe4e9b99be 0xb546a68e9b04fa 0x5ec0d54bfd99be 0x3a6e10e82888357)) (q (w 0x36d61368db51d25 0x3a8e55481a3147d 0x14e2754c045180d 0x33c5f9445b88b6) (w 0xd6005803497e7 0x2c3a757c2fb1f11 0x206c4104b0f8ab2 0x53c3b548218aae)))))) (q (q (q (q (q (w 0x3ac6210876e829f 0x9140a281f9021d 0x31140df4ec5848e 0x348c4e9800c837f) (w 0x82c0f64c45830e 0x7b617b84cb098a 0x114a763c2770489 0x52404e4ecd828e)) (q (w 0x3b560a2809c9da3 0x9a2f2c3650bc9 0x3ac0134ed981de 0x28ce1cf8a329dbf) (w 0x2a22770c26b0489 0x3a4c4954a898296 0x8b41e84ee99bfe 0x8b645188cf0472))) (q (q (w 0x147466d81cb040d 0x12ec55484b708d6 0x95c219420789fa 0x37fa219c67f049e) (w 0x150c6c0876b040e 0x792103c92b1166 0x36045548c3d0856 0x1d920f2c54309fa)) (q (w 0x131c32186011b0e 0x215415380b303c2 0x108466d87690336 0x2aa425b876f08d6) (w 0x36043ba87630976 0xfe42a184fd09ba 0x81c0f287710a8e 0x24ac459876b1bfe)))) (q (q (q (w 0x14b4219864083cb 0x295400c87710e86 0x66c0e58dc7166e 0xd2466d836f032a) (w 0x12dc64a876f08d6 0x79439284bb1552 0x1dd426e84fd09f6 0x24ac6c085430a8e)) (q (w 0x1d8c3b688b30a5e 0x1dac6ff855b0d9e 0xe941b58bbc83cb 0x3ab41fa83ad026e) (w 0x213430089670886 0x10842dc85bb0b6e 0xe1c3ba81e9134e 0x24ac28587710c6a))) (q (q (w 0x1dac3b086cf0a5e 0x2ec104876f0562 0x81e45982eb0d4a 0x10ac0b58dd709ad) (w 0x2ec1038483090e 0x1a941fc8b810ed2 0xbac10989cf0a4e 0x11ac66d82210432)) (q (w 0x12dc64a86f308aa 0x1db4459892b1552 0x794158876b1bfe 0x91404a8f20840f) (w 0x273c3a182070e4a 0xb6411082190426 0x12dc379846b19b6 0x24ac3b58dff03ca))))) (q (q (q (q (w 0x8645c841e59166 0xe7c64442078426 0x8ac1e6436b8732 0x15e44678305052e) (w 0x2f2c30185fd0b9a 0x3c84103873106d6 0xfe415885490f7a 0x1ac43e780bb0426)) (q (w 0x86429383d30abe 0x1bcc57188b118ea 0x1f8c2a185411e5e 0x11ac64a88b30f12) (w 0x157c2ae87e9096e 0x1ea2103c92b03ca 0x1f3c3de839f1576 0x151c3f383f90842))) (q (q (w 0x1fac0cd81a106f2 0x13c463a83490856 0x11ac10384fd09f6 0x12dc64a87e508aa) (w 0x22cc49584bb1552 0x15743f487890fc6 0x1f920f2c1e50abe 0x11344da820795a6)) (q (w 0x11ac25e815d02c6 0x13c463a87eb085a 0x1f3c3de87e709fa 0x11ac65784bc860b) (w 0x1f942378236874b 0x180c1a5834d0b5e 0xfe404383f11752 0x9b42a2836b0e62)))) (q (q (q (w 0x152412582190422 0x11be1c38d4e8867 0x1f9431a854515a6 0x149c7498f2107a6) (w 0xc141d28c750866 0x1ef42ae87e9013e 0xc163f38e6f0f9e 0x2cac5248f2718e9)) (q (w 0x122c18244338f12 0x12842198689092a 0x1dac2ae87e90946 0x24ac45981e50876) (w 0x2bbc3ba43058f52 0x233c23b8ba1083e 0x10ce2ff85fd139a 0xfc41cc839f0851))) (q (q (w 0xf7404383650866 0xfe43b387690eca 0x9b433f85450e4a 0x24ac13f82190422) (w 0x37fc24a87710916 0xc142af88b303ca 0x2b4c3b244299d0a 0xd245ff87750ed2)) (q (w 0x11a43b786350ece 0x149c2928ee907a6 0x10ec4958e850852 0x1dc43b184a10916) (w 0x22cc0f28dff092a 0x33fa214c3050abe 0xf3a219c34b0896 0x7841a582350aee)))))))) (q (q (q (q (q (q (q (w 0xed431a84d708a2 0x255c043834917fe 0x57c13b8a290e4a 0x2dac278824b02c6) (w 0x1254250843b0a92 0x10a466d846b0ec6 0x157c0f288b30946 0xc141ee892b1bfe)) (q (w 0x13142268eb08a83 0xe9425e84dd02ba 0x1dc45d185ef1312 0x128c2148cdb08d6) (w 0x125421683dd1256 0xe7c45981e51bfe 0xc142af85410eea 0x190421987648c83))) (q (q (w 0x12543b48541085a 0x128c2148cdb08d6 0x24ac6ff81e51166 0x10ce182855f0ece) (w 0x14aa2a0cb2b1491 0x10cc33f46419676 0x1d8c2148cdb0a82 0x37fc2af84a30942)) (q (w 0x22cc0f2843b060a 0x3b9c21541e59256 0x10a61cf83f6860b 0x149a219c2190a89) (w 0x1aa367c4fd1db6 0xddc1b6476192d2 0x340038df28ec7 0x1dd64208b368edb)))) (q (q (q (w 0x361a42ac4b50a55 0x18fa458c62f0c02 0x18fe2a4813503d2 0x1c92459c45f1669) (w 0x267a495c67f010e 0x7a4529496997d2 0x29262f58382933f 0x18d43374a538c5e)) (q (w 0x2aee42b87929553 0x117c569cb351495 0x2a2c5a5842c95df 0x39b2545c46b124a) (w 0x2a4427e8a8b1d46 0x2cee0678c3e9517 0x1ac25a5c39f07a1 0x7943b5874f0d3a))) (q (q (w 0xbec6d88d7e9723 0x151c385801907f2 0x1ea473686f30396 0x1b3e5a384bb0d9e) (w 0x3322591cb230a4d 0x6742a34ba98396 0x2ef625189bb1b8e 0x1a9c73684a30d9d)) (q (w 0x1e9a353c765168e 0x137459c87a5073e 0x1a9c39582f903ca 0x170c59187b50eca) (w 0x1d9439582f9108e 0x802367c1e50d4e 0x20f40338b5f05ba 0x281426984d51e4e))))) (q (q (q (q (w 0x281635388f909e2 0x28143da84210d9d 0x2a2c3d784750c6a 0xfc3b189bc8d9f) (w 0x1ec44dd84950906 0x32541a4403f8d9e 0xdde3d6877d06ee 0x151c0ce8c3d1cd9)) (q (w 0xfc27e84fb06ee 0x1ec424a89bb0906 0x2c446c0403f8d9e 0x125401f842b11f2) (w 0x211c2e186cf0f62 0x1a9c395876505f2 0x149a01fc1e51516 0x9dc76e43779082))) (q (q (w 0x1a9e68c876489f7 0x3642367c407152d 0x712502cddb19f6 0x17d41e84a8b996a) (w 0x2c461fc83f2952f 0xe7c591cc6d14c1 0x88410984d697d3 0x30fe1378e24987b)) (q (w 0x386c61f8c1b0635 0x31b609482cf1837 0x14aa644c1e50cc5 0xc32657c24716a2) (w 0x37f2186c30303ca 0x282c3354bf997f2 0x33fe10c8dec9417 0x5ec16881c9197d)))) (q (q (q (w 0x75e13e81d69a33 0xfa26bfc0eb0639 0x3a6c2954d918032 0x3c345d44dd78a46) (w 0x37b603283aa9bb7 0xe1c15484db0772 0x68c581438783ee 0x702581c1a71a56)) (q (w 0x29ec0e04d2b9142 0x2cac47c4a7b8386 0xb5475787669be7 0x36043ba4dff8562) (w 0x26e2712c19b0346 0x3b440e349b99a06 0x49427e85729d0b 0x27de09089f69d37))) (q (q (w 0x712758c4b50899 0x8a422e4ee79da2 0x12dc22a883688bb 0xc16182842c906f) (w 0x1ba2774c25b1091 0x3b6c4208651092a 0x135c1508d148dd3 0x7dc68b4eeb93da)) (q (w 0xd9450542a18542 0x345e1db8dec9417 0x18d24dbc9b715e5 0x244a579c2a70312) (w 0x197429c4ded84f6 0xbdc01387228cbb 0xc740b183c49de7 0x14843a04ef5863e)))))) (q (q (q (q (q (w 0x2ec15b88849def 0x71c4e98150910b 0x2f760e78bdc82a3 0x322618182b71911) (w 0xd345ddcbbb10c9 0x322617b8c889df3 0x1972561cac30c89 0x286c0f2465d8572)) (q (w 0x171c10c82449437 0x3bee09d87fb1c2e 0x4940d0819d1471 0x2f6a51cc7971df6) (w 0x328c51c81450f2e 0x3bee1238a39828a 0x70468481a10b8d 0x61c77d8dc50432))) (q (q (w 0x11c5f64dc59472 0x2cf412485d903de 0x371451c87fb048e 0x371663c89349473) (w 0x349a2d8c5b1173d 0x26404d85d91946 0x11400d4b9f9472 0x1e5c5cf8241038e)) (q (w 0x61c57c401b9472 0x6e51c87970036 0x1d0a51ccc2b1745 0x1cc25cfc75d04aa) (w 0x328e3b58c2b9cd2 0x124a593cb270aa9 0x1f24190449383d2 0x2c523e4c27316fa)))) (q (q (q (w 0x9a46364b159bfa 0x5ec168856898db 0x2b3a2b4ce1b0392 0x21c2bbc3cf0aee) (w 0x3bee57b803e9cd3 0x3bd2772cee50b7d 0xaac07e8a5d0ca2 0x216a77fc0c705be)) (q (w 0x3c060c481c302ba 0x3c0e16f80c70555 0x1e2a782cc230855 0x6345334f0b85be) (w 0x9d413585869e2f 0x3c6e0e586709e33 0x3c760f78cfd0382 0xf32795c967098d))) (q (q (w 0xe7c1ee84dd1736 0x364437086e50a4e 0x8f404081e10baa 0x44c19d833703f6) (w 0x2e6e64089b303f2 0x7141f48a070789 0x3dc04a8b9b038e 0x44c30a83370676)) (q (w 0x90411e81ef03f2 0x1ebc66787a48c2b 0x281e3d387b50f62 0x3aba384c7090fc9) (w 0x33c43e74b9b8562 0x3cd63f58f338f7a 0x229618588a515c1 0x2d2a2b6c56d1505))))) (q (q (q (q (w 0x60c2434ae1869a 0x185604d86149697 0x1f5a79cc1871e39 0x1ae23edc7db01aa) (w 0x69c61440d581aa 0x19c430a818114ce 0x7bc4a78e4d08d6 0x1c3a0c0c1fb047a)) (q (w 0x1c3438c87171686 0xbec6734a678e3a 0x3be449c83cc9687 0x3d345a18bcc9853) (w 0xc2c3b34bcd9962 0x259c2e18a071852 0x2d0c3348847119e 0x26ec79dc1e514ce))) (q (q (w 0xac45a884510856 0xf4c29080810556 0x299c5a18c2c96a3 0x5ac0c683051086) (w 0x2d1c0f283d316a2 0x60459d852108d6 0x7844a78f39019e 0x90411e808103f6)) (q (w 0x1c2479a41818c2a 0x2d0c43248438fd6 0x2e942594b5183ca 0x1064616c1e50fd2) (w 0x211c31b852f128e 0x30b279ac1e51686 0x25543f447838f06 0x13242108938985b)))) (q (q (q (w 0x3c5234ac695098e 0x3c5630a80cf047a 0x141e28382d50af9 0x26d479d4f159e2a) (w 0xd0c37d4f3982ca 0x3cf628d8d911e42 0x19a46ff89670d29 0x256c6168bcd14aa)) (q (w 0x3cf429384dd1e76 0xac479c816908da 0xe3c503416983ca 0x30b45e6866912ce) (w 0xe2c503446d83ca 0x28c4334886312ce 0x11b453388431686 0x5a4155803301c6))) (q (q (w 0xc67c81e5001e 0x30a474c40e3885a 0x19a42fa8967140e 0x299c4218b4316a2) (w 0x38c59d416983ca 0x137431b8f350f06 0x149c52a884708aa 0x256c6168bcd136a)) (q (w 0x311467c816907a6 0xc04080f701da 0x79421680cf012a 0x7e40fd81e11e2a) (w 0x604120823d03de 0xfa429440e38c2a 0xd0421e83470872 0x38e04a823d01c6))))))) (q (w 0x5a6264839f0fb5 0x1dcc38d8b430cc5 0x2e6c78b434783ca 0xac41a38ce714aa) (w 0x3479e2e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163425615864559321056148537350),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(12,1425561),(13,1080966727188471920),(14,8892366571509669814442),(16,134702322532448),(18,109413756493959),(19,102816552321087),(20,381132868086438622484051445136945460723722),(26,873795096478441611),(28,9335147007963584495797),(30,100067236380735),(31,9335174030109896605774),(32,1058448729185837225),(40,1139543209829400749),(41,8633945489401927565418),(42,1121502421899878560),(43,12323460921934672945226),(47,103366643605651),(53,111829918476942290041921591),(57,64382089098023535004270739),(58,7969822201690503487641),(59,8892353066758370107560),(63,9335079425928473149594),(70,1094500065857601704),(78,56523739179593322934091839),(82,130872972157224903070171183),(85,75263491412736369298186390),(86,7416487435122425118868),(88,76473598022154291630325941),(91,85837127803408787347546131),(96,100067236323391),(101,73449401725068867697614982),(106,916146356987535491015058538524),(108,1139535513248047272),(111,41875144472763757057525538908229812372),(113,9187532493836780986519),(130,80273610948643),(135,873790146729820294),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,869297544567718041),(140,873791246241448070),(141,873793445264703622),(142,873797843311214726),(149,107214464712872),(152,13208413748962376736809),(156,10846928735012546469894),(160,68915671629080378624761991),(166,819750800968704134),(167,864791742359535663),(168,8486322025257252274310),(180,916148777716866795772098306098),(183,1139543762806513837),(184,16980582593),(186,284758551601733291994249576486),(188,163425616307353245215308726278),(192,9187564019034172579991),(199,837765199746654346),(200,1053937981860438154),(201,1053944578930204810),(204,75264229480686291741327529),(210,1058470169930997930),(213,71333560175304735186067596),(215,8412544060560386654376),(217,2434136759790973803798492227059736),(223,5111642646223656232253289531670670),(235,1121529913448865973),(237,131954281685166),(238,1139516820744831129),(241,2028404386284037923462673126735878),(242,1572993),(243,16711983320),(246,503637012723911955489638223225871143288850),(248,828762948898177171),(256,837769598330101906),(257,1089973376620331187),(258,1089971177462849682),(259,4665238967693865000193454068392015),(278,8539466439743022005193428015923222),(279,1058470170803527855),(280,8458366497383761163934009743867930),(300,864776896872423488),(307,1085495066498539680),(320,869290946692645017),(330,1414163272303001642),(331,1414163272303001626),(332,1414163272302936090),(333,1414162721943142426),(336,9003105604188365086901),(338,564558995484809328130700501135),(342,846779546229489707),(345,4612122917624860885017),(346,1012665177679282912195445588002),(352,123617277192009961460531234),(354,6863017558368784269427),(357,2515266397298923014271456770277404),(358,1094498966950027442),(379,516155),(382,139104395591853),(383,1058442681200779430),(386,1139543762806792361),(388,11806353092076257116216),(390,175926223028280),(396,1085473625350676640),(401,80273610948675),(405,29922832695026112912244742),(410,1769969634775760962),(419,8855495606858683891851),(425,103375185313602399407587406),(426,2332742054721546701969483549163546),(427,13423403142),(429,127008761258150),(437,9002812801486598889555),(438,13691871370),(443,9187577545776241746090),(444,129207784546474),(450,106115490054297),(451,133605830910133),(456,13761780040727310008386),(466,136905574195369),(468,16242082003),(469,14228807826),(470,921139219441970303187357696050),(476,133605831123122),(482,1026919682966642856),(485,58035339212007522171928639),(497,68915893003518413156712602),(501,16644776088),(502,819754099772031030),(517,307039356319764441765379588124),(522,6789122481387425939603),(523,1049464069583937707),(525,9335169500120178032760),(529,132504104665261),(530,106115221553305),(532,12765664862997775466522),(533,16242229475),(534,16242262243),(537,1139544860908789941),(556,1139516821147631786),(557,4237315833064323802892618661685551047951941666),(558,59822521210098784730594229708680224808),(567,124257498996850),(568,623996742093032377854448730280),(569,1117024664621220008),(584,16912490593),(585,4722884429266077171738),(591,1058458625931321514),(594,106114751766625),(596,1080966171660509242),(597,1135037413930401964),(598,1135039063399170220),(600,16913399937),(609,767558189680284468151704805398),(625,8855491099955487432747),(626,6789212565475876470904),(629,13724936103172250681428),(630,13724936101522781667380),(631,13724936103172250435636),(637,9187352347652193116329),(640,84122774093878),(641,9335174031757284933784),(642,1117027414004367540),(643,1121502422638190761),(644,1135043461982617780),(648,562985691710447672),(656,139104932995265),(662,34760565381055563587575855),(664,108203104088588605979025455),(672,75264524628587072376348825),(677,28992077886),(682,1657391190910009447),(688,8120705079),(689,14351864145614343323654),(690,132506721984687),(691,14499438098204019736582),(692,869297544702058669),(693,106115154444441),(694,16617317561422626556905373725637033990),(695,15089887040847405711394),(696,173177242509354),(697,9335151511563211866284),(698,1661890389269217327),(699,284752808613717738307371589654),(700,3547451),(701,316950432973831408656149200956),(702,106115490046121),(703,14794739135668052885538),(704,129204697268392),(705,3514649),(706,3547417),(707,98967590600794),(708,3547421),(709,9335174024610325127337),(710,9335137998015349399721),(711,3187015),(712,38690238436157450242162748),(713,842269349196906635),(715,1089970077414260850),(716,4722848403767928774703),(719,576494840318345254),(720,3547439),(721,1121528813870317752),(722,3383607),(724,9335151513212546416811),(727,3547447),(728,626472622208523650349258973356),(729,3383611),(730,1116998273120706712),(734,14020088512500852293692),(735,139104396075184),(736,80273610948709),(739,1080962878159519856),(742,3547457),(743,1824012830304206914),(744,247615514018881117781284241414),(745,1035908187906162790),(746,1089951383434608754),(747,38689205310399632647012426),(748,1080944184179867760),(749,1837523629186318402),(750,702641815480746012),(751,1472732059369308226),(752,174243681585005869207664093169994271572002),(753,3383631),(754,3948017612972844769350),(755,73148646198841735922704442),(756,3481935),(757,3514703),(758,139104395731117),(760,316947410253454002462005059606),(762,3514711),(764,100063276326966),(765,3416411),(768,3514715),(770,1139516821147566234),(771,1116972981198831736),(775,1094503917638443208),(776,1441220604597854264),(778,9187320822455002652810),(779,1116976276981882958),(780,3023207),(781,12987642871347265142881),(782,3449191),(783,31435871654542306642878486),(784,138554572243041),(787,3383659),(788,3984978645767483154474),(790,32342381650910976496189482),(793,1139547611097522349),(794,15705358563),(796,139102985822269),(797,32342381650910976496230442),(798,1860111448459337810),(799,2616718075720597477497947719852074),(800,1121528813937426601),(806,136355885326525),(808,102816753819802),(809,11677589550),(811,9334921798841869369497),(812,563003285842886718),(814,38690238400125902631977019),(815,138555110088899),(816,18740416487088478128259110),(817,70373106761788),(818,76473745663674068514472104),(819,4722929496601989447742),(820,28186771518),(821,28455206974),(822,316947410474810426097557692478),(823,134156727894228),(824,1026919683100868776),(827,684627416971264024),(846,96718788228421268221132829),(851,1116998272918601785),(864,76472970675220451356410024),(866,783706608773414958),(868,626472622134709629916601049248),(870,1040455770549117063),(871,8965694149300729634845),(872,864771402066083904),(873,23287824446),(874,38689574245281106435366974),(875,132505983885488),(877,80273610948686),(878,1116991675178483801),(880,80273610948698),(882,80273610948704),(883,2454431560583041301546289728946210),(884,76473450263543670596026540),(886,70373106712623),(888,38690090862199362336251929),(889,139104395698349),(890,284757342233196325944452268058),(891,1085473625417900201),(893,5132066196407620016681475903127746),(895,1135006073687965820),(896,8744810635517526139046),(897,1040432681274704047),(898,106394770402078995073736791),(900,1053968764360220768),(905,7158165463547868733606),(912,76473745663672969271255192),(918,1094503917571096749),(944,287236849089221411937397956634),(945,14832722058),(950,68915929865478614002499726),(954,8929070911222122463402),(959,1540364119575298115),(965,103366643826845),(968,9297861645066738270270),(970,8707921672960839467182),(972,1067478468093370536),(973,4722911471757045514265),(992,1747451636638908482),(995,136355548889177),(996,9298280515572252205216),(1001,106115422855325),(1020,9003105606937009922230),(1023,616567590478459443214514765992),(1030,103372086837060417840930838),(1034,106394622792095409355104348),(1037,9187568525928710422625),(1038,136351924822074),(1040,1089977221353717857),(1041,1121528812863496361),(1043,3383655),(1044,1121528811319697504),(1045,2941231),(1046,1117019159009239136),(1047,76473450479738993235148974),(1048,8486186877131357364311),(1049,3449209),(1050,3088705),(1051,596758430281822037823279579192),(1052,13208386729564038815782),(1053,1058439927119224895),(1054,1121498023584800846),(1055,8929246551057766998185),(1056,102816753819818),(1058,38690090862204860565749816),(1059,27717009470),(1060,4722911482202137542712),(1061,76171477315285565692125362),(1062,3481959),(1063,38689869460746876463071270),(1064,100617260703894),(1065,4722911475605067776056),(1066,9187564046524177907889),(1067,15839617219),(1068,1062978716488294539),(1069,1058448728514674830),(1070,11142297325370740170794),(1071,828762948495417479),(1072,1094478076094898346),(1073,1080949679992873053),(1074,28723642430),(1075,131953878376506),(1076,16107651130),(1077,9298212957725321977899),(1078,131954281029696),(1079,105565599940671),(1080,105565600006207),(1081,8929264565456276480169),(1082,41377130308686209539849217613772472488),(1083,8965991420966902775942),(1084,139101174210617),(1085,63144820787416098778774548763889860667),(1086,1026919682631073959),(1087,9335151511563211866289),(1088,837771247731761298),(1089,139104596893867),(1090,4722776346173823598621),(1091,230901602967590),(1092,1139544861915488429),(1093,1044962122311065775),(1094,1139547611231568050),(1095,1139543212648317130),(1096,124806851911818),(1097,316950433453550340663233151036),(1098,80273610948694),(1099,6715272446999947296814),(1100,13688047119174080364604),(1101,9187564032778806100141),(1102,3514721),(1103,68915671624572380950904982),(1104,76473745663680668939780263),(1105,3449143),(1106,316950433269001831832497930300),(1107,616566985867709923647262564411),(1108,3383643),(1109,29319808829433625991946266),(1110,2842939),(1111,3416379),(1112,13392818133256905547802),(1113,136905372786883),(1114,102265051127866),(1115,100066296184895),(1116,1134987379708313724),(1117,837749804301860922),(1118,132506654875817),(1119,1139531664957218976),(1120,1040432131049119914),(1121,3481903),(1122,76171514204247570341306537),(1123,64080595611984007657504902),(1124,11843088949288446083094),(1125,4722659247084544401430),(1126,16980418780),(1127,3449175),(1128,3383639),(1129,9003105606937009897652),(1130,819735405792378934),(1131,1080962878159519841),(1132,197366498320422),(1133,869290946961080477),(1134,1139516820342284448),(1135,1040432131183337622),(1136,136351656386614),(1137,2892119),(1138,3416445),(1139,9187573042176412975271),(1140,2810177),(1141,1116998272918749241),(1142,1085496717980590253),(1143,828762948898070675),(1144,69823878667341090608521391),(1145,571997214079711165617330774162),(1146,16980418748),(1147,480377259350914093897645138054),(1148,1139547611231617208),(1149,869297544769192109),(1150,133606032556210),(1151,16309330098),(1152,1139516821147631770),(1153,103366643826827),(1154,78624410157102),(1155,102814740168794),(1156,8670811988390934077609),(1157,105565331505215),(1158,16711983256),(1159,1058467422225785007),(1160,105565330866239),(1161,1085473625686343855),(1162,18136064262251954405949466),(1163,18136064257745605194104854),(1164,1139547611231699122),(1165,1094504467595583658),(1166,2842967),(1167,34760011924706101771681818),(1168,7505115550093248009750285254402098),(1169,9298028305192797995054),(1170,1139547611231748312),(1171,16913465473),(1172,16644055153),(1173,7084369463005371957271),(1174,136351656714294),(1175,2941271),(1176,1139543209829310624),(1177,1044962120432017583),(1178,1040432130981970062),(1179,1035891143059628115),(1180,1089997560506671187),(1181,1134992872366907451),(1182,9297942725251046023214),(1183,15503745190),(1184,132506923311277),(1185,136354877939814),(1186,1099011912292032595),(1187,38690238436166247341850686),(1188,869295345141883022),(1189,16644964481),(1190,810742502202245148),(1191,16711983288),(1192,626471413208682846405227020459),(1193,102816686727315),(1194,1080947480969617497),(1195,132505715417264),(1196,3481969),(1197,128653061865561),(1198,16912711773),(1199,129206173802669),(1200,16174678121),(1201,837753100084912186),(1202,1116994424628682904),(1203,3449203),(1204,1116998272919207993),(1205,1418697662014439474),(1206,3383667),(1207,16174678125),(1208,132503567728809),(1209,1116998273120780461),(1210,37783211921949166332772408),(1211,1035927975893524519),(1212,3039543),(1213,2454451367623817491130021256298518),(1214,58639839069350577686372486),(1215,8892199938872944361518),(1216,601709588411321238805166506118),(1217,14564352151),(1218,2028404384168011861222355525255174),(1219,113643749955256794804297784),(1220,3416435),(1221,3088755),(1222,702645111263797276),(1223,108205650081569638345097286),(1224,8523269561548874596490),(1225,55617229250801190030196882),(1226,869295341987176495),(1227,13651153631026661179442),(1228,8633913992245169733770),(1229,1966177),(1230,32341053341204886998868006),(1231,2616715591679679256470698315931670),(1232,5111781311526581473576653576200248),(1233,5111763977949877214230895838724248),(1234,108202661326189092844003375),(1235,11585073225236054728730),(1236,6272586602632224104499),(1237,129207784136843),(1238,1116981224716836919),(1239,16106913871),(1240,129207784038539),(1241,100615448510488),(1242,127555698098265),(1243,316950433453500801067063377949),(1244,45943904056836462515568696),(1245,1139543212648317098),(1246,1139544862318485724),(1247,70730536080009972552138919),(1248,1116999922856960055),(1249,1966158),(1250,1117027414004408500),(1251,139102986346675),(1252,139102986403957),(1253,86321931640974),(1254,3481963),(1255,139104060407989),(1256,103915594293390),(1257,96218677321870),(1258,1121523862846480534),(1259,3416427),(1260,702641815480746077),(1261,1085473625686335657),(1262,139102986403949),(1263,9298280542513239957673),(1264,1441214007528063023),(1265,132506990731465),(1266,12416393279),(1267,684599925757370391),(1268,96721149803512154710016024),(1269,1135043461780512846),(1270,1139544860908855483),(1271,11437733460926311882774),(1272,14020088508102268911676),(1273,1085496717980688557),(1274,8412710712439907877058),(1275,131954281717937),(1276,9150670557827942875336),(1277,18740416487086828525240342),(1278,8412692695292619317442),(1279,9298280542513911234761),(1280,113643749955257344492765209),(1281,930969599781064652067789275161),(1282,9150666051479267565734),(1283,13651680614313187983410),(1284,129204361674891),(1285,38689611206323248063561770),(1286,106115020226720),(1287,614090802156015483349516943512),(1288,74960522106096258303393944),(1289,1094477526070509718),(1290,136905573728361),(1291,1094477526070542490),(1292,869297544030929050),(1293,101166680899713),(1294,9335169496821240537242),(1295,139104059367485),(1296,139104060383445),(1297,18740379571080682969284630),(1298,1121502422369714342),(1299,14564253830),(1300,136905573990569),(1301,1094498968359362743),(1302,1441222253865271343),(1303,4612231017210124419128),(1304,576514084792107070),(1305,38689869393186286123597850),(1306,70373106761784),(1307,4612122917624525439038),(1308,34760011924706101771714630),(1309,1085497268139204777),(1310,109412398870107956041179215),(1311,136905372786864),(1312,1441222253865263145),(1313,1441218405574623257),(1314,810743601982406702),(1315,134702725243050),(1316,235850546364486),(1317,1044962122311205058),(1318,38689205310399632647012378),(1319,35063091961364546388115530),(1320,1099011914909311159),(1321,199566662647878),(1322,1425454),(1323,12987052816778924646425),(1324,11677737006),(1325,995365892903338046),(1326,139101174431901),(1327,29319845722928921511976982),(1328,27918336062),(1329,4722929486155286560797),(1330,100616656593031),(1332,9335169527061702738093),(1333,576493741612089370),(1334,4612208489316584243260),(1335,4722645736836559159318),(1336,38690090731581227435180057),(1337,1121530462130856089),(1338,12953460911),(1339,8412526040113757782109),(1340,15975159621249294188566),(1341,8486322025807343861928),(1342,16107552814),(1343,13208413754460270772294),(1344,824256049930616982),(1345,123314123386405015691821122),(1346,869295345343209638),(1347,116010826260627),(1348,1040455771018903687),(1349,8412584591307429953678),(1350,1040455771153162409),(1351,1121529913046130869),(1352,1121530463808970968),(1353,1139547611231781084),(1354,27808651491857247890653210),(1355,1932092074401251350),(1356,1121529911972389045),(1357,68915745411550324989280394),(1358,1089998115900416135),(1359,3800277004654618165270),(1360,129758144512075),(1361,1121529912375025817),(1362,12886392895),(1363,132506990280809),(1364,1099011915446534356),(1365,101167352135815),(1366,103371643597287042329468950),(1367,869298094457921712),(1368,133603012305043),(1369,9335137998014611202235),(1370,2535600816706752625042968336105510),(1371,10201341976),(1372,2596457948433337581060219975884860),(1373,15839289450),(1374,75264229273503114548084790),(1375,9187577558973266985127),(1376,576496490592567352),(1377,1670905834861199416),(1378,7708172398800220013494626989596701),(1379,623997044361407791257462661287),(1380,824254399454986286),(1381,12618009843415447429145),(1382,316947410253454002462005059610),(1383,11437499272096421175318),(1384,849303339624973870246088130616),(1385,127558852821192),(1386,9298248979925070422062),(1387,1085473625619144864),(1388,1085496718383251629),(1389,1139543212648267957),(1390,1062978719844114637),(1391,6774572423133676802713414434701318),(1392,103367400792108542871592982),(1393,9335079443521531822237),(1394,1666456664415027250),(1395,1139543212715376813),(1396,1932114615396434008),(1397,1504250109599760391),(1398,11585037196439035723823),(1399,1121528813870399688),(1400,1040432130579177622),(1401,8486524694388450672815),(1402,8929066404872709161106),(1403,76473450479740094625972418),(1404,873798944500670602),(1405,38689205305894383349358621),(1406,31435871731116145161723951),(1407,12618036865563303231567),(1408,70729097265498520244568235),(1409,72544293992038858606633133),(1410,9335133471322756522158),(1411,1058452027854921882),(1412,1135039612953878729),(1413,1094477526137757862),(1414,1245208),(1415,76472675203001665288912952),(1416,1558366973212639258),(1417,1121502422705299632),(1418,564558995484836350279630028968),(1419,8560329705972183711912),(1420,1139544862318362829),(1421,73146875099735434166681735),(1422,108202698242195238399959087),(1423,1067480117562171565),(1424,1053939631262097546),(1425,4722888963653842223154),(1426,1139516820879220896),(1427,911196413096856003053766893664),(1428,1044962122311344322),(1429,9187505488733100589209),(1430,1121502421899804825),(1431,16376553667),(1432,9335169527061300076717),(1433,1139547609687875765),(1434,15571148995),(1435,8929070911221921120426),(1436,4722888963654916128830),(1437,9335079424828693086347),(1438,842273746773524627),(1439,1121529912375042229),(1440,842273747780214938),(1441,12885418031),(1442,1139539913106366621),(1443,1121528812863414441),(1444,1121523315305275561),(1445,1062978718233223341),(1446,1139544861982597307),(1447,463045192032726535539801505838),(1448,28724166703),(1449,103367400792108542938767439),(1450,837755300987248698),(1451,139104597278893),(1452,1135012671428460607),(1453,1094478076094898330),(1454,1121529911972421813),(1455,1139544862318100653),(1456,76171477310739076117676092),(1457,869297544769151130),(1458,73450729886136926427553966),(1459,977349845126438974),(1460,76473745663680668939780273),(1461,1139547611231748280),(1462,8670987639222433071242),(1463,1121515068766822581),(1464,1035913683047768091),(1465,921139219441970303187357958226),(1466,76169447930216686128824481),(1467,7158178974346951868550),(1468,1139544311153000629),(1469,14832705692),(1470,1121502422705299616),(1471,1121502422705086617),(1472,1026942225639629000),(1473,74962256293718160435437736),(1474,119311173222552),(1475,16644776141),(1476,136355079987412),(1477,851282596369686674),(1478,132504104575136),(1479,106115489988765),(1480,96721149956649937485152312),(1481,1085497268072095913),(1482,1094477525197996179),(1483,96768768655499),(1484,16107651135),(1486,1022423230030520473),(1487,9150449853946866901047),(1488,12618090910408166268950),(1489,12618090910408166268998),(1490,1135039063197065312),(1491,309521584070549423609587621913),(1492,8892204445222357557421),(1493,792729753027199111),(1494,9150368735829206351897),(1495,56825417187140972429074572),(1496,138546787590233),(1497,1139547609419415733),(1498,1139547609687883957),(1499,1139544312226742453),(1500,2596457950851484440261049218203698),(1501,4722762847470307754006),(1502,9335137998015013953709),(1503,9335174030110165246157),(1504,8929061902373466005673),(1505,869295345544462493),(1506,8633913992795529773222),(1507,131953543487662),(1508,8389140539),(1509,12765561280206010277917),(1510,864786796168028223),(1511,116009685147786),(1512,6789208051429613420691),(1513,12214607926),(1514,12214738998),(1515,57128644878783260614418486),(1516,1116958684795871261),(1517,58639839069354977142194310),(1518,6715412076182930841654),(1519,309519770386699120284871024702),(1520,12214460470),(1521,4612231007314721300542),(1522,16107618358),(1523,13208620921142909927527),(1524,38689906390257224972222514),(1525,1058448728716075162),(1526,68915671633582329186009230),(1527,56826413432934087280435375),(1528,995412626375909526),(1529,129205167079563),(1530,851283146058317978),(1531,102816485294234),(1532,564558995558641340972977619097),(1533,1974501),(1534,626472924439766858985140256943),(1535,133605831155925),(1536,130303873360038),(1537,1058449279075868826),(1538,1094503917571219669),(1539,1085463729074946190),(1540,14564352146),(1541,75264635363083714307678358),(1542,1139544860908757149),(1543,1044962122311000233),(1544,1094478076094881962),(1545,1103511113872875695),(1546,129207784259722),(1547,1504261105521385542),(1548,106115020071065),(1549,68915893008025861477556399),(1550,1085468127255666827),(1551,8597218666330316988586),(1552,1121529913046163637),(1553,1040428282691272873),(1554,869297544769216672),(1555,103366643761299),(1557,136351656443969),(1558,131951596798041),(1559,66498447071048940483936394),(1560,1080969475363045439),(1561,132506990420143),(1562,2535548813854562293328116384596002),(1563,1103514961828012178),(1564,132506990272685),(1565,1634840752750411814),(1566,133604757184693),(1567,869298094457872553),(1568,925792),(1569,623992811276126011666770133146),(1570,68915671611061580860604555),(1571,6899906535768877908119),(1572,873796744135131270),(1573,8966135548799832473746),(1574,1966176),(1575,8929066404873044705419),(1576,1121528813870129327),(1577,1053944579802652841),(1578,1040432681274695830),(1579,7158124910807975280774),(1580,8892127876880121692312),(1581,8523413684433464967302),(1582,1053944573828915243),(1583,1040450824424702118),(1584,321264108898082814760610985651127359782959),(1585,316947410253449497213042663446),(1586,1139544860371943580),(1587,788217906056077447),(1588,15369437304),(1589,136905573081177),(1590,869297544702107823),(1591,126456722677824),(1592,11437499272096421175334),(1593,1085473625619234989),(1594,98967590600800),(1595,32342566145363964701524006),(1596,127008760782983),(1597,828750302903738515),(1598,562985691509047338),(1599,1139547611231699154),(1600,100615448510550),(1601,130873009199294454394380330),(1602,873799495061913738),(1603,1035927976296177703),(1604,4362559517),(1605,1121528813870399654),(1606,13208332681419566997542),(1607,842258351731556380),(1608,1053905541636317274),(1609,56524034363536096271450254),(1610,136905372827849),(1611,1139547611231699156),(1612,9335174031210683580598),(1613,9187577560622870315190),(1614,7195099482442733838508),(1615,16107700288),(1616,72844901926277005385785512),(1617,136352328237152),(1618,8670811988390866796691),(1619,53330676506653),(1620,8892199938323725557814),(1621,1116995522328051832),(1622,702630267789516861),(1623,9187523493234663153830),(1624,864786796167815192),(1625,53330676473881),(1626,8412584591307564245134),(1627,70729023428980979902038154),(1628,102266795933759),(1629,8412526042313250930856),(1630,102816149790859),(1631,7158183480145401471146),(1632,16108003425),(1633,85769491062812),(1634,614091710621479301175191879814),(1635,10201194520),(1636,7158183480145401471149),(1637,96768768688283),(1638,12483043386),(1639,111829881547431942942285874),(1640,837768498281513018),(1641,581900129672843494267743715462),(1642,113643749955257344492838937),(1643,1058470169796796554),(1644,9335169527061367193780),(1645,864790096045736000),(1646,1876081),(1647,1139516821147680944),(1648,824256600088977543),(1649,105565330817087),(1650,824255500577489065),(1651,1572928),(1652,873797845257437327),(1653,1085464278965002382),(1654,8892204438074592379026),(1655,229),(1656,34760233285634986286137366),(1657,14564303000),(1658,102816283992218),(1659,9298023808193999020188),(1660,127008760971398),(1661,127008760971407),(1662,1085468127255675049),(1663,136904768463029),(1664,1094503917638443174),(1665,10201538649),(1666,1121528814205984944),(1667,133605830647955),(1668,101716571013289),(1669,864791194482761756),(1670,129758144512204),(1671,103366643826849),(1672,102816753819809),(1673,76473487157030168680571050),(1674,14832787602),(1675,14832787611),(1676,873804443132747949),(1677,1523770),(1678,6862977020473640075402),(1679,131951865110556),(1680,8412692694742863511746),(1681,842269349196808334),(1682,16912449633),(1683,842270998598467723),(1684,139104395583661),(1685,5132066197314535751308738464964778),(1686,1139539913509036205),(1687,12482895930),(1688,37783396492987539606962226),(1689,1080994218401956011),(1690,85221144526906),(1691,80273610948705),(1692,7084369478404239851583),(1693,76169411027718040785748122),(1694,16106922074),(1695,74960559017599351705911430),(1696,1914087023149891622),(1697,833266548525547670),(1698,309521584070553915114519986205),(1699,9298276039463032750258),(1700,1139543212648366256),(1701,8486335539904828006570),(1702,9335174003719671251113),(1703,1982578),(1704,15435874383),(1705,136905372336297),(1706,1053947878135644223),(1707,737359),(1708,2064508),(1709,195),(1710,4746653355894328173782950527434919),(1711,240),(1712,12765583798204617080906),(1713,9187564045974489211056),(1714,114852565058373786924490781),(1715,9187564043226314383554),(1716,794714),(1717,100067235807295),(1718,9187564043226314096814),(1719,100067235856447),(1720,83570467807256),(1721,138548934877277),(1722,16643981409),(1723,136355548954721),(1724,133603750527158),(1725,132506721837225),(1726,1139544862318485692),(1727,106115490054299),(1728,1139547611231781052),(1729,8486321992267675230262),(1730,15772459210),(1731,12765628834750780792858),(1732,1139543212648317132),(1733,13355929156955920621615),(1734,1094503917571219657),(1735,1966170),(1736,119311240331438),(1737,1135039055814991951),(1738,139104060145757),(1739,16913399932),(1740,128104850071694),(1741,74959009283906837427200087),(1742,1121515067424448672),(1743,309517351981630540618521763869),(1744,136902151151773),(1745,6899884020519520125071),(1746,74960522106096258035064984),(1747,16913244361),(1748,16644243545),(1749,13208337187767973437478),(1750,8929061902373466046630),(1751,1139516820879220912),(1752,83569393999950),(1753,131951596675161),(1754,9187564043223428407462),(1755,9187573055923462799541),(1756,1121528811319795872),(1757,1080947479962837016),(1758,16107372633),(1759,846779546430816403),(1760,1139516820946280621),(1761,103366643851411),(1762,8523413676186657964167),(1763,1085496717645291693),(1764,10469777436),(1765,8412544060559849750675),(1766,1085496714625130601),(1767,896306371543924372040243961903),(1768,1925349),(1769,7121276478999942758446),(1770,16175112368),(1771,75264192533143952200892568),(1772,133602945056915),(1773,75264524642092373230608557),(1774,127008962429102),(1775,113),(1776,792729752423284875),(1777,134156727894237),(1778,8707921672960638042284),(1779,9150620988537844391975),(1780,106115221594269),(1781,7158165463547801387146),(1782,8892199941622327533721),(1783,579413972580716017998425972783),(1784,9298240006267967209642),(1785,626472924476817982466171535513),(1786,1116991675178483832),(1787,1540294300922478614),(1788,1540364119910842390),(1789,13355924648408021327914),(1790,68915893012529460567990440),(1792,16644055118),(1793,8633923006042299809964),(1794,1116991675178483841),(1795,1139543211641249949),(1796,13651113095330339184727),(1797,9150670534185087017089),(1798,1139541010403442861),(1799,9150638998538911440939),(1800,76171477310752275358351477),(1801,124806650757288),(1802,103366643826731),(1803,8412557571359201657000),(1804,16644055130),(1805,869297544769167533),(1806,309521584070553929409848901682),(1807,75264635336085756714516649),(1808,1134992873239355453),(1809,9150675031733708955702),(1810,626472922447491476327232839853),(1811,1121502422705234089),(1812,8670843516337842946223),(1813,1441222253865304111),(1814,199568541573167),(1815,1094477526137757831),(1816,73450656103665879947215002),(1817,15053052125886106165314),(1818,1139547609755197624),(1819,12322906983029065572431),(1820,842274297670353043),(1821,16912490574),(1822,614076596982460083579682824349),(1823,9298240006267967250602),(1824,284758551638698843234070356047),(1825,1040432681274720431),(1826,69823878640316744065187990),(1827,4612231017210392854588),(1828,58337533795946529083981882),(1829,8671010152272834715817),(1830,9298280542513306992820),(1831,7158178969948368552070),(1832,75264635322574957832405161),(1833,9297978718315480596534),(1834,8375664084311025746090),(1835,1121521114201645228),(1836,1139513522210095258),(1837,819743103312715800),(1838,8855473083357954695207),(1839,810742502202212376),(1840,1053941280395296874),(1841,824254950418882710),(1842,846779546028318867),(1843,1026919682631098536),(1844,284752808613717738307371589657),(1845,76473745663680668939722921),(1846,98967590600782),(1847,7181434955),(1848,1094478076094898315),(1849,9187564032778806239405),(1850,190770569625670),(1851,75264044855604722401665196),(1852,233104854622267),(1853,96218677297287),(1854,8633895931661332865078),(1855,8966176069101918019757),(1856,1558357077675171922),(1857,1121523315305357481),(1858,69822365953251805557276735),(1859,13208337187768711438383),(1860,1058442681200525451),(1861,1058470169058599051),(1862,8892375577609412894888),(1863,56523739197617067829280831),(1864,27717009467),(1865,1121530463808970936),(1866,1121523315976298665),(1867,132506923163821),(1869,9335174029561348718773),(1870,133605830836370),(1871,86),(1872,1121529912375124149),(1873,136905372786861),(1874,132506654941360),(1875,1085473625216540847),(1876,1085463729074946187),(1877,851279846114009238),(1878,12765583798204147130397),(1879,62126769537071),(1880,8892398123648451748006),(1881,87971266150423),(1882,1139547611231649980),(1883,4722884429816101527578),(1884,576514084792107067),(1885,11843327642267988451354),(1886,9335137971074227364009),(1887,15975398314778928013338),(1888,106114684625049),(1889,13356465085861937504303),(1890,58639802162356030840946826),(1891,1121496924475957398),(1892,2287662005008944414746),(1893,1121502422705283232),(1894,1040455772025577647),(1895,9335174031210683621558),(1896,69822365953250156289835071),(1897,1139544311153205436),(1898,56524034363536645691654207),(1899,129206173704365),(1900,102816552181823),(1901,139104060121269),(1902,7158165463547868733609),(1903,102816552280127),(1904,824258249557745814),(1905,1139544862318485597),(1906,139104396075177),(1907,69822365957758153963716671),(1908,38690090862199910749888537),(1909,76473561196214090502463666),(1910,4722848421910810181674),(1911,38689869460746876731506730),(1912,103916131229862),(1913,100066296062006),(1914,8412584595705812050080),(1915,9187564022332639903798),(1916,38689426653311919024750614),(1917,5132066196709888365064483851731022),(1918,76169411027720789564817562),(1919,1139536063003844765),(1920,1058448728514699406),(1921,139100771664029),(1922,8929246545559604773033),(1923,14564352155),(1924,1121528813870055541),(1925,139100771729565),(1926,1121528813870096557),(1927,9187527987483609186358),(1928,136905372475561),(1929,15435874401),(1931,129205234262155),(1932,833266547921461338),(1933,72846193157825370428661928),(1934,596756014607177867081553363110),(1935,10201342041),(1936,1121530462466408600),(1937,1080992560543703119),(1938,824254950418858126),(1939,1139547609419391129),(1940,111829881506892948957519927),(1941,1896079222515712050),(1942,626470506071704371203474423965),(1943,1139514622124294240),(1944,70126220951324129169359015),(1945,4243192542499143303190),(1947,96716463925156082155413527),(1953,1012665177679282903948303024157),(1954,15839133793),(1955,16980418716),(1957,105564793913407),(1958,105564793995327),(1961,68915671624570731414888598),(1962,136904768684089),(1966,1139507470265040974),(1967,1693423836756484184),(1968,1085497268139008167),(1970,12654745687981574897686),(1973,8965959894120512241802),(1977,1103507265045233832),(1982,9150639005139001606187),(1983,132506654736553),(1987,9335174031210683146397),(1989,127004733890631),(1990,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1c583850709c9 0x7bc28580e31412 0x33c0c08241047a 0x156c4ca40e38c2a) (w 0xd1e656876a8303 0x11b613b846b1c99 0x11b41238e45158d 0x7bc0fd867104ee)) (q (w 0x9e4486446d81c6 0x28cc3de4507929e 0x2d8a294c7eb0f9e 0x35fc5b1461581d6) (w 0x262c4cb469585a2 0x1f3c3de839f1406 0x1fb43f587ef0d12 0x2b544224773924e))) (q (q (w 0x25743b989950e3e 0x9cc49387d31b52 0x7ec0f086950496 0x1b223b9c5690032) (w 0x5bc5988a1d01d6 0x9cc30a8b7c8d93 0x7ec16887730d92 0x23d42be86708c2b)) (q (w 0x1b2630a81ef05aa 0x7bc4ca857d18e9 0x1dce36489270c2a 0x29f460d8cdd0035) (w 0x265452247738ee6 0x1dcc4ed81d118ea 0x249c30a81ef0636 0x257470e47738d92)))) (q (q (q (w 0x1fac3f787bd0f9e 0x7843c1c9950fda 0xac4364892703f6 0x32823e9ca5505a6) (w 0xa743e981d119fa 0x39842468bb88fa7 0x13945c18df10fe6 0x19c437f85971c26)) (q (w 0x734672448d83c2 0x7bc0fd801b091a 0x12343c18a7c891b 0xac414e82d30fa6) (w 0x18540fd81e10ee6 0x1212246c6c9124e 0x10843fb84e58312 0x145c327896d098e))) (q (q (w 0x26541f087f31ba6 0x397c21c843b089a 0x384c63a8df51c22 0x9c413786710b2e) (w 0x249c246824b0476 0x18540f781fb03c2 0x31a423643e18d92 0x1b241f0850b04e6)) (q (w 0x4ec0d743e18c2a 0x3b43e4446d98da 0x123613983e1048a 0x176437281810d89) (w 0xb54290890300be 0x914555846d091a 0x9cc5128c6911f6 0x26520c0c3e10a16))))) (q (q (q (q (w 0x1b14303848d8aae 0x604481805f0dca 0x17661f08aab048a 0x57430ac0ed0641) (w 0x11b42ec82cf035e 0xf84122824311f6 0x1fec55a894688db 0x32940db84711cc2)) (q (w 0x3844096805d1c72 0x10dc5288597100e 0x200c0918129087a 0x744660405d8fe6) (w 0x43c0c382af006a 0xb4c35a840900ba 0x2aac12282430562 0x2d3440388fb0f1a))) (q (q (w 0x1c54721843d0876 0x1764018557132a 0x1c5402e8bef0635 0x200c3f18557132a) (w 0x1760c083e108da 0x3304087c1d11ba9 0x1f8c2ab89951ba6 0x1740c081271006)) (q (w 0x399c18882a685a7 0x9bc1348569162a 0x37d42468dd28813 0x11b6137826918ea) (w 0xb4415380eb1de9 0xb4c1f1840908da 0x60402e826904de 0x6065cc805d87c2)))) (q (q (q (w 0x3b6c169c9131335 0x10266e081ae87c3 0x13742b4c5571089 0x9c46d484090496) (w 0x151c1fc83e10812 0xf8647a8c3f0a86 0x73409d826f0e25 0x1c4c42b81928813)) (q (w 0x4ec1378b970382 0xc440d74597839a 0x165c7a383119976 0xf8417382e905c6) (w 0x2cbc38943e180ba 0x73409d826f1782 0xb9c29d82e30622 0x74446b43118876))) (q (q (w 0x3b412345d99976 0x155474886368d6b 0x176413482d28c6f 0x174188843b187e) (w 0x3b412242d387c2 0x67c07781c28bb3 0xf8416988dd0392 0xb4c2518d7685a7)) (q (w 0x12ec1698d7687c3 0x35da1f0c1c907c2 0x30fc6fa82691226 0x165a364c3e105a6) (w 0xf84364841b0622 0x39b2169c2d300ba 0x197c38943118716 0x73409d826f1782)))))) (q (q (q (q (q (w 0xbdc3cd8e5e84df 0x43c18887fa87c3 0xffc1f08271035e 0x43e1378cd10dfe) (w 0x25418e82131dc1 0x3b82188c26901fe 0x340c75c43e183e6 0xc441698d75124e)) (q (w 0xb4c4938d75021e 0x248a20dc05d14aa 0x2574170831b072e 0x43c134841b07fe) (w 0x295416989271aea 0x564195441b80ba 0x2934262804d010a 0x2e8450185130592))) (q (q (w 0x234426f8893073e 0x1834419860912da 0x1d52164c3ff083a 0x390c20f812d191a) (w 0x1d6c0f98e9d0486 0x1a8c33e802b0592 0xc446f5874b0e92 0x18244138de91b96)) (q (w 0x824094826f083a 0x249c6ba810f04d2 0x106c3af83ff0e8e 0x207402e8a5505a6) (w 0x1d2a087c05d0836 0xb2602e8d7507b6 0xc8418d80ef13a1 0x5fc425432b8392)))) (q (q (q (w 0x2a2c0e181470476 0x106e0e48127024a 0x99c158845b0eb1 0x115420d80ef063e) (w 0x14643ad84e709d2 0xcac1258a031402 0x20cc3a5856b0cfa 0x1074305860d11ca)) (q (w 0x1d1436583ff0592 0xb4c6ba89270ebe 0x17452a810f0392 0xc7c0d38f448593) (w 0x3f43c8441b8392 0x249c2b58d030836 0x106e0e482d31aea 0x295408782c905ee))) (q (q (w 0xb26139832a821f 0x106a22dc9270c35 0x43c3a6441b8592 0x106c17b81ad00ba) (w 0x340c429441b8592 0x6740e08147105a 0x1743a782f70392 0x1fa4164894b0fda)) (q (w 0xcac138824b0836 0x1f9417b89b889d3 0x2a2a289c7ed0e9e 0xc7c289814701de) (w 0xcac125827109d2 0x49c092894b0fd2 0xb2402e841b0392 0x13a60e48cea84e3))))) (q (q (q (q (w 0x214a289c2fd124d 0x340c125826708aa 0xbdc2b5832b01de 0x13a43f6805d0e9e) (w 0x106c16482710a26 0x30cc55f42678392 0x1b3c17b8b6084e3 0x390c3e78271124e)) (q (w 0x3bc411087ef0d62 0xac417182e10426 0x165c63a82690e9e 0x1762138c26700ba) (w 0x85c2ec42c983e6 0x1fb2195c54305c3 0x6dc5638df1164e 0x25640768247048a))) (q (q (w 0x10ac19587ef1cf2 0xb2616487e90fca 0xc7416480ed18a9 0x9a41388913155e) (w 0x1d3c133859718ea 0x256473c427180ba 0x2afc3f287ed0aaa 0x1fa4778822111e2)) (q (w 0x25fc190831d0fde 0x1743a781ad164a 0x9a4138848b0fc6 0x99c3c4840918ea) (w 0x1fb449486368593 0x85c3f287e91816 0x3b41228c551d4e 0x102463a82690592)))) (q (q (q (w 0x1e243a782710916 0x2482138c26700ba 0x37c45cc866912ce 0x10ac169894b036e) (w 0x84c0f98c0b155e 0x31540f08ea7042e 0x99c02e8247048a 0xb26076826904e2)) (q (w 0x1abc6d48a630fbd 0x2afc08781810622 0x12c4778822111e2 0x2f0c4bf8321063a) (w 0x4a413482c9164a 0x6061388267035a 0x99c1398507035d 0x9bc2c342c98302))) (q (q (w 0x6b402e82d3021e 0x43e0c0827104ce 0x4ec4a480f7048d 0x43e08782730592) (w 0x9cc02e8b750635 0x60418a857c8303 0x9cc2858c69035e 0xcf42568c608303)) (q (w 0x78426783e90e9e 0x2a1429284f3132a 0x59446282b10962 0x1545be831902ba) (w 0x17452a81811b3a 0x31a40d7810f0032 0x36b20c0c2730a16 0x99e2c5815d1cd6))))))) (q (q (q (q (q (q (w 0x148413386b50641 0x1742858c69035e 0x1852137c18104e6 0x320c322427184e6) (w 0x1f9c38484c702e6 0x43c52a874f0fd6 0x10844b542c980ba 0x202c2718813052a)) (q (w 0x26542ad881b0eb2 0x9c476381e10592 0x162c290810f14aa 0x174139831b0562) (w 0x137429d883f0f2a 0xc6c1378abf1142 0x604290858b04ce 0x31a402e810f035e))) (q (q (w 0x31320c0c2730a16 0x99e0c082730846 0x12c417384a51625 0x9be0878a55132a) (w 0x154413780511a49 0x9cc0c08267132a 0x14a20c0c10f14aa 0x1ac417b80bb0d9e)) (q (w 0x26543a787ef0f9e 0x43c52a892712ba 0x2e3c17e826780ba 0xb94133426f83a6) (w 0x31d2137c26f05ce 0x249c07e89950632 0x1bdc0d7427185e6 0x29541388a5d1e8e)))) (q (q (q (w 0x43c137846d00ba 0x12346fa42718302 0x9bc138857d18ea 0x9be0c0810f14aa) (w 0x9bc4a589951899 0x6060c0810f14aa 0x1fbc3d48d9f0d61 0x25743a787cf0fce)) (q (w 0x9bc248899484df 0x29540c082691bd2 0x5d2137c05d021e 0x1f7440b87cb073e) (w 0x155c4108e011286 0x81c3f54271932a 0x1f3c3f387bd0f52 0x12d419d8a4b04e2))) (q (q (w 0x31942168b7b0916 0x85c0f989c70a86 0x9146d4812d03c2 0x148407680fd048e) (w 0x9bc59282e31b5e 0x9a4087801914aa 0xb846be42078302 0x6041348b2505c6)) (q (w 0x9c609087fe84df 0x21d46f284b5155d 0x9c474985250856 0x9c613481250242) (w 0x88412280ed16f9 0x37a41338271042e 0x43c02e820704de 0x1d3a02ec18104d2))))) (q (q (q (q (w 0x81e7be8e0f0aae 0x99e70085211c75 0x6040878b050961 0x1944733418180ba) (w 0x31e468e426982be 0x9be0a38cf90006 0xf3a138c8b30f2d 0xc6a139c3dd010e)) (q (w 0x70c6fe817b1cee 0xb4e768885a8593 0x1ee425e8455136d 0x1d242a482d505c3) (w 0x152417042f385ee 0x15141fc8a5685c3 0x39b432a821d113a 0x152422a81670a32))) (q (q (w 0x244c4b282e1097a 0x1edc30b825b05e6 0x1a0c3d480fd0d56 0x74411388b701fe) (w 0xb864e182f919ce 0x244c36d8e651ced 0x354c1648dfd008e 0x74465e87ad05c2)) (q (w 0xbdc3a482f919ce 0xc0438542e19386 0x26543d442e185c2 0x1cac5a1854905e7) (w 0x1caa188c2e10e16 0x3b5442d42e185c2 0x315c0a28c928633 0xbdc3a4877d019a)))) (q (q (q (w 0x39b2195c31105c2 0x3c946918ec50ca2 0x1df417083110656 0xc42195c2f70e92) (w 0x92417b87491b46 0xbdc3a480cd03f2 0xcac02386db05c2 0x164c44f432b8622)) (q (w 0xc4828187013a 0xb8418881ad0656 0xcae17b87490f5a 0xbdc3a48187038d) (w 0x26c04c86db120a 0xc440d682e10656 0x1b6c0678187188e 0x1d24195809b0132))) (q (q (w 0xb8617b831105c2 0xdaa188c4f110fd 0xbcc52a432b83c2 0x91a087c10f0302) (w 0x384c47e42f381c6 0x7ec50b819d04d2 0x28aa19dc21902be 0x102608881150662)) (q (w 0x2d6a02fc86100be 0x7ec12282490676 0x106e2358d7a8677 0x344a211c1cf1efd) (w 0x5241ad446d824a 0x12361ed841c86b7 0x17a179c2f30485 0x10ec3cc405f9ce2)))))) (q (q (q (q (q (w 0x12461fc841c8877 0x323a0c0c18103c9 0x148401f44a5819e 0x99e13381e4807f) (w 0x38aa256c26b11dd 0x3c01a44e98aba 0x141e0be8ea8806b 0x53a289c30110b9)) (q (w 0xe34170414f8302 0x15ae17b899c8303 0x280a2a0c1230a81 0xbdc34e457d8a9a) (w 0x139658184e48b17 0x27e22c9c8b31bb5 0x2cd4594459797f6 0x182e4bd82e08bb3))) (q (q (w 0x2ae22c8c5510b21 0x4ac3b6454f8a9e 0x186e17b865c8c2b 0x3bea31bc1250dd1) (w 0x68471246558a42 0xd561aa82e08cbb 0xc2a2a6c54d1125 0x33c622455d8aba)) (q (w 0x157e2af88a48d3b 0x28c235acdef0f9d 0xbec05246c983ca 0xbee2ac8836814b) (w 0xc2e18181e50615 0x13922acc1890385 0x154c30d44e593e6 0x186e4598d668aa7)))) (q (q (q (w 0x207a34ec0450d39 0x182424846e99d46 0x1bde23386348923 0x3baa385cad10799) (w 0xf6c2b4471385aa 0xb7416c8e128e97 0x110a3b9c5450edb 0x13744f644318862)) (q (w 0x11ee61d847a8f07 0x43a3c6c0bb0d61 0xe3c0874799871a 0x1e6e1718b78821f) (w 0x1b0616a88f50d81 0x43e08787990fd1 0x1ac23ccc1c91939 0x1fbc3a787cf0d9e))) (q (q (w 0x17602e810e8f5b 0x24e2087c4ab0975 0x5a6591898902d2 0x7943eb85990ed1) (w 0x1aec66186b08957 0x1f264d88f008b33 0x335a3e9c9c70ce1 0x118c60747c98f92)) (q (w 0x70a3edc8ed0b02 0x1ffe4d887fb9c7e 0x125c25d8417096d 0x37c070441786f2) (w 0x19f4132875c81bf 0x40608088da9007 0x204e2318f610899 0xa3a065c2df0195))))) (q (q (q (q (w 0x17446f82450032 0xe041bd84829037 0xe063ff8c1486f7 0x31d23ffc15d1501) (w 0x2e9450548219336 0x12c43e787a90fce 0x20de14781ae905b 0x3ad454981a70ce1)) (q (w 0x2e7c391483f9232 0x105e20b8d889087 0x21161688ef5054d 0x212e75a81a71525) (w 0x2c2a42ec1cb1abd 0x21d609d890902c6 0x1e9c3dc86170cb1 0x224e5298dfa8c2f))) (q (q (w 0x1d7a44fc3ff0f71 0x229649d86a3058e 0x1e9a45bc4f91819 0x73c78d489f913e) (w 0x120c21d8488918b 0x132c0f088de8907 0x235e260841f0856 0x1a3a477c92f07a1)) (q (w 0x2bfc1e68737010e 0x13d45478c9a91e3 0x2cbc69084d691f7 0x231a47ec4f9138e) (w 0x384c008812b0772 0x23f40068671000e 0x155430c8a7e8257 0x15560e78edc8773)))) (q (q (q (w 0x18665e588ad134d 0xf42378c39f0de1 0x2861cf8ba30142 0x22b60f282f91469) (w 0x29fa369c6d31b0d 0xa9a463c34d0842 0xb640fb80390b52 0x2bc10d80a88073)) (q (w 0x23f62788a288b53 0x2812481c1e513d1 0x18e40354905827e 0x18e64c488af134e) (w 0x242602e82e91421 0x248634382530ed1 0x1ed2491c8fd0cc9 0x1ed63d287a717d2))) (q (q (w 0x1da43ee8cd50d0d 0x292494c1e50f76 0x1a92052c05d03ca 0x96c13286a100ba) (w 0x10ce10e84329273 0x24ee29785510e09 0x251e1a88137088d 0xe7c5d0891d1795)) (q (w 0x37242008d689293 0x398c7a9494f9462 0x25ee07e8dc892d7 0x30924bfc4c113fd) (w 0x130c1e6498b84fa 0x11da261c8d10b4a 0x110a1b8c37106ea 0x19920aac15902aa)))))))) (q (q (q (q (q (q (q (w 0x23e447e81e70432 0x103476941599d6a 0x1de45e807686eb 0x10363ab84210ea9) (w 0x624cacd830e71 0x5cc289499794f6 0x63e0dc818e933b 0x5624dbc87717d5)) (q (w 0x2b746c441599096 0xb3c60849b9892a 0x19ec5bf86a09387 0x39ac6a649d180ba) (w 0x13c438989c30ce2 0x13c46f98f2093b7 0x2a603780a893d3 0xd224f9c4df00d5))) (q (q (w 0x2a524fccc051b1a 0x23343e94a0186ca 0x28962e6830c9407 0x1f443fe8e090f7d) (w 0x2982217c435085e 0x59c70b416982d2 0x1efe21c82470492 0x1ff63a78bc90fdd)) (q (w 0x2c6a522c5f50799 0x18419d4a4b800a 0x7ec5158e9d00ca 0x155c2a8805280c3) (w 0x39c4452405383ca 0xaac45240658562 0xebc2994a518562 0xb042ed84e71092)))) (q (q (q (w 0x211c32d85c3060e 0x26404d85dc89cf 0x25e04b8a4a8a67 0x28024cfc39f133d) (w 0x28063ae88171efa 0x25f434e818717e9 0x21f47098c8a92fb 0x190623586409497)) (q (w 0x24ee4cd845f1275 0x1fb4529c45f1abd 0x295e49d8689174e 0x23c4418c8310fc9) (w 0x295c3984a6385c2 0x233c3048a631276 0x25741f885fd1152 0xe7c29780fd01fe))) (q (q (w 0x196c2de871e9277 0xfc438d88a908be 0x24f41b284070a9e 0x16f629787190d3e) (w 0x30f420f83990c59 0x73c718808d070e 0x5ac1b2838b0e76 0x310c0e281c70e72)) (q (w 0x3b44888d231da2 0x1cd420380eb01de 0x1cf4013890b1a16 0xbe429782e110e2) (w 0x3c243ac4a5799ce 0x359429b824b1006 0x189c2e6865b061e 0x1a8c5aa8dfb0c62))))) (q (q (q (q (w 0x24d40b581870eae 0x25408a804500ca 0xb842a482f70136 0x51c2168dd9083e) (w 0xe2c3d640658a5e 0x7cc0468ced0eb2 0x315446f8a1318a6 0xbdc2168dd900ca)) (q (w 0x339c29782e10a92 0x1960a384370666 0x11c0e088f71ca9 0x1d6c642885b0312) (w 0x51c03284271412 0x1961998a5705ee 0x17c0678ef11a75 0x2d0c509809b1592))) (q (q (w 0x18b202fc86f03f6 0x34ec0b58221128a 0x7ec73880cf142e 0x2602351c2e106ca) (w 0x52c35186c5019a 0x101c213871900be 0x19434f886f0e3a 0x2d0c2978333083e)) (q (w 0x18438e405f94ae 0x237a032cb4310de 0x8c5468e6703e6 0x33e413780251b8a) (w 0x222c21c8ecd028e 0x237c10883c48d47 0x7c0118a8d038a 0x10e467c80251b8a)))) (q (q (q (w 0x7e0a38ecd1116 0x17e52b805f00ca 0x8c3df81831829 0x113467c85bd0006) (w 0x21bc67382e108a6 0x7c5a1870d073e 0x2c2438d402380be 0x1c642de854f15a6)) (q (w 0x1a7c203870d073e 0x3bf20c1c52f127a 0x16f65f986c5019a 0x8c0a5823b0306) (w 0x17c00f8ce710de 0x8e1708b430a5e 0x385a362cac9169d 0x2fcc78b818d034a))) (q (q (w 0x1c540a1814b0d8a 0x114c0128cf8831b 0x940c68182804b 0x21bc67382e10046) (w 0x8e5a1805f003e 0x190c4af86011d01 0x78436284cb1e2e 0x91c1228e450296)) (q (w 0x52c11d85bc804b 0x395a0c1c86f1686 0xd7c38f848b1696 0x196c1f8857d0a72) (w 0x190c4b686010c9e 0x60c12481e10996 0x9412589e50cf2 0x24f421b841f0a92)))))) (q (q (q (q (q (w 0x10b434f840719ce 0x8c437870d073e 0x17c5a1852f0982 0x38c5d68cf0804b) (w 0x2b2433c8bf303c2 0x1c340128081012a 0x10b420f8b4310de 0x9602f84c10046)) (q (w 0x3a7c1cf8ac311ad 0x22441258549114a 0x14bc260842d1412 0x2cf4023811481c7) (w 0x321444880e310b6 0x10b401281471412 0x130467380230666 0x3b4742402380be))) (q (q (w 0x21c2012c18901de 0x28e2071c0231db2 0x153c74f8f0f11c2 0x114c226834b0bf2) (w 0x101c21f80e31da2 0x13042168d0b058e 0x9439c836500be 0xbe443880271216)) (q (w 0x3b4170802319ce 0x8e0118871004e 0x44a02fc42d003d 0x3294504885b008e) (w 0x25f457c40e397d6 0x7ec50b809b11fe 0x31c071805f1426 0x2662071c147127e)))) (q (q (q (w 0x20c1c115008e 0x17ac3008d8715d6 0x18ec6fd83a10c5e 0xac022893502d6) (w 0x3764351841f0306 0xb843ab805f06ca 0xbdc3a286cb028e 0x109c35141839d3e)) (q (w 0xd3c04283d0831b 0xfc41f983670002 0x12c32185f50c02 0xe7c448811511ae) (w 0x6343ad801f153a 0x282464289e50cfa 0x1b2c3a28e9f0306 0xbdc0a3893f01c6))) (q (q (w 0x200fc0d105c2 0x2934041808506ce 0x61cf85f10bae 0x438e842700c9) (w 0xbdc7a58f4d179a 0x1b0c38382e10a92 0x2ba2025cb430cf2 0x37ec3178f4d179a)) (q (w 0x285c032816b083e 0x6417085490982 0x2d0c38c886f018e 0x3d345e685d680cb) (w 0x2d0c386839f0a92 0x19438e82e106ca 0x3445a1804b0e32 0x2a94011801f0032))))) (q (q (q (q (w 0x3d34071874e803f 0x8c552801f07fe 0x34bc170401f85ee 0x272025c2f70047) (w 0xc15781c70482 0x31c032c187008a 0x61ee800081c7 0x1b9403083ff0baa)) (q (w 0x26cc64081050646 0xbdc04c809b1122 0x520c1c2e10a92 0xe7c170834d0bca) (w 0x2fb4486828e831b 0x11c6f58f2513ca 0x6960028009028a 0x2cf4191ce8f055d))) (q (q (w 0xffc0c643f383f2 0xfcc44a85d50dca 0xcec2158cd7034a 0x7c0718b410306) (w 0x63602580c701a2 0x60c0d283f30ba5 0x38c06380d11682 0x2a940c6801f0096)) (q (w 0x60e50a844481c7 0x2dc0f68155061d 0x17342c4884d12ce 0x65c30185ff0bfa) (w 0x152431683f10af6 0x339c163840705f2 0x2de17083650842 0x55612481450795)))) (q (q (q (w 0x542ea839f016d 0x4142e08cd700c2 0x174c4488c811366 0x2de04d8099003e) (w 0x2f6c1578241037d 0x3c0228187019e 0x2dc299400f8136 0x3e071852f001e)) (q (w 0xd94321860107e1 0x175400a8ccf073e 0x7840fc85d3112a 0xaa40948a9a816f) (w 0x335c05b82af1a76 0x416170833b0856 0x284c66b80b702a9 0x41406683cb022a))) (q (q (w 0x14bc071801f05c2 0x92205bc407001e 0x2dc0a281a503de 0x33c03240b7801e) (w 0x27944c68a3880cb 0xd94762895d0d62 0x10ac35e8cd70d72 0xd3435480650676)) (q (w 0xb8435b852f0d5a 0xd9473a83f6820b 0xc6435e86b9073e 0x12940a280471426) (w 0x1ab41a681050166 0x3c03280b70d6e 0x3e071801f05c2 0x2f745d540b79dbe))))))) (q (q (q (q (q (q (w 0x348c69d808d10ee 0x14bc17080ef070e 0xbe439a8729004e 0x348c621863519ce) (w 0x416013852f01de 0x390426e8c6b1c45 0x3a7c4888a4f0bae 0x7c39b85490bf2)) (q (w 0xd9467382f90e7a 0x335c39c899505c2 0x2dc082873d0856 0x101c67382f9003e) (w 0x7e071800f1a16 0x1140c3809d038d 0x9c076801f0006 0x3e17b8023001e))) (q (q (w 0x3c00fcb4314a9 0x8e1c68f4c801f 0x2de170838d1add 0x41600780e380ba) (w 0x6361ee808714bd 0x37f20dfc41f19f5 0x270c21541ed862a 0x15640e88cb50ff6)) (q (w 0x3c140f641ef8312 0x1b946018b95054a 0x11402380e919ae 0x472152cdd10312) (w 0x32d40a48f17184e 0x156442d81ef062a 0x6246e88789054a 0x4143a7805d004e)))) (q (q (q (w 0x14bc0c082f7001e 0xa960438e9e83df 0x4240868dfb0ddd 0x2574720893a821b) (w 0x174025802701fa 0xb841b2800f0a5e 0x3341d584d68797 0x244c7188ea7043a)) (q (w 0xeae0e881ed1976 0x22f423585091551 0x34643f183ab0242 0x1740138789097a) (w 0xd0c08743ab83a2 0x7443c48d190756 0x1fac1e584bc821f 0x7440f787e7021e))) (q (q (w 0x14bc02581810fd2 0x3a7c00781051bbe 0x6042b287e8821f 0x4146ef810f08aa) (w 0x2fe418f400f801e 0x1f9c36987a8820b 0x7be13d8cba821f 0x182a1d5c1491cf5)) (q (w 0x9221e5c26507be 0xfe445843f395f2 0x12967658ef4880f 0x1492299cc590389) (w 0x14e60c48841148e 0x58608f81611789 0x11322a7c2790489 0x300c155842d036e))))) (q (q (q (q (w 0x15ee04a8c548ab3 0x2c3a212c1d10849 0x33e22bec26507be 0x3a8c52545bd8006) (w 0x175602e8ce68b83 0x1a1a2f2c0bb0d49 0x12f2305c699001e 0xae443d416182c2)) (q (w 0x18ee16f89dc8c5f 0xfc234fc14705e5 0xff43e046a38ba2 0x148434946a987f6) (w 0x1ab62ab855b0d2e 0x240235ec5510d32 0x3a6074804710ee 0xa8c36084f90e25))) (q (q (w 0xb5447a826902be 0x9a407481c484d3 0xc6c68c8cbf030e 0x3a66ad82d5063e) (w 0x1b044e184f912a1 0x3a40e881cd0392 0xcbc11740e985aa 0x25c465d422f8666)) (q (w 0x1dd40c485b11a22 0x29d418d831f17fa 0x3a416a88f500ba 0x9a40bd846c84d3) (w 0x1cc2074c05d01d2 0x1a22134c73b0ab6 0x5bc6af45b18d7a 0x66c2788da48d7b)))) (q (q (q (w 0x1b0e16a805d1106 0xc7418f865d1421 0x197609282d500ba 0x2862362c0e90031) (w 0x1b14361865d01d6 0x11fc4ed465d8d7a 0x36042b98ecf1932 0xb5447a805d09e2)) (q (w 0x89235ec5210cba 0x156c3e746c384fa 0x17450746c58fb2 0x13e40fb87128da7) (w 0xe5c431841c8e0f 0x1a4c043873a872f 0x21c02e8bd28e27 0x1cc238ace9f156e))) (q (q (w 0x17474f871513ce 0xf3c1a687a88e2b 0x96c11b85ad0bea 0x321c3f287310d12) (w 0x36a40718a550fda 0x3a402e8e9f02e2 0x96c3db47198e2a 0x1c761fc87828e37)) (q (w 0x38043db841d0a2e 0x16b42d2889d0c9e 0x4d41c6871b046e 0x5c46d480e314aa) (w 0x3c4c38c871501d2 0x2adc38c40e38e32 0x17438c8bd301c6 0x145e02e872a81c7)))))) (q (q (q (q (q (w 0x145e28b805d17c1 0x17c231bc6370da5 0x1abc2ab86f10e3a 0x12444f646d38d7e) (w 0x96c77484dd0986 0x3802248cc630fba 0x35ac24844c3871a 0x17436984c318c6)) (q (w 0x124616a88f51dfe 0x1ab43398c630d0d 0xb5447a8eff0922 0x2cc5888ab28923) (w 0x8d40f082a91c06 0x17bc1cf85af0bf6 0x26b46fc87cf0bee 0xb5474f84911ade))) (q (q (w 0x145c02e865d01d2 0x1c1c6a781711b52 0x124445e86c08923 0x1f4a248c0e30cba) (w 0x130e47a8e0314b6 0xaa40598acd0d0d 0x2acc6be83f9042e 0x1b043838d4f0986)) (q (w 0x19e43568301117a 0x36a424880870d12 0x197407482d51d3e 0x124628b80e302e2) (w 0x130e34480871bf1 0xe5e2fa889d072e 0xe5c52a830110c9 0xb5447a8e9f1dfe)))) (q (q (q (w 0x252c6d4851701d2 0x34021cbc49102e2 0x3e3466f815d02ca 0x5742de4517884e) (w 0x3e343028cdf0322 0x133c32e80e901d6 0x1b0428b8e030ae6 0x3a416a83970e0e)) (q (w 0x38e24880e30cba 0x17450880e90c6d 0xb54071831d02e2 0x38c32b838481c7) (w 0x3172071c2d50cba 0x81c29084e30ab6 0x156c029419194aa 0x154443540538fce))) (q (q (w 0x6b40f281910e9e 0x1bfa0b9c05302e6 0x262c0c8cc750aa2 0x79456b85211b72) (w 0x21040b186c0840f 0x249c16a831d063e 0xe5e0f28ad7040e 0x3a6c18f8311166d)) (q (w 0xe5c258894b05aa 0x5ac0f2805d02e6 0x79407184b0872f 0x2042267c1730923) (w 0x1e1a271c7e50aa2 0x79429087a10aa2 0x20142a887e08a2f 0x10b42668b5c8b7b))))) (q (q (q (q (w 0x22f47498d6d0322 0x794639892700ba 0xb3e1678190899b 0x1cc449685511ded) (w 0x249a302c1e500ba 0x18de0f2817301c6 0x7945fb8a190321 0x14941de89a28caf)) (q (w 0x195c189846b1046 0x79429082ab1432 0x5cc0b580eb0caf 0x133c31b839701fe) (w 0xb44167465d83ca 0x16c40f242cf83ca 0x115446c853085a3 0x74c0c882170a4a))) (q (q (w 0x7942908549062e 0x74c0c88c211a9e 0x4d431a81730cba 0x79431b852109c6) (w 0x14c1cb84cf0c0a 0x181670a81728b63 0x79432e81d50b61 0xc5432e45b1899e)) (q (w 0x133218ac1e5072e 0x181432e85b1062e 0x5cc31b8521062a 0x6b40f28397099e) (w 0x144c415853082e7 0x1cc42a88740862b 0xc5218bc1e500ba 0xe141684397942a)))) (q (q (q (w 0xc5c0f28385810e 0x167445182391d3e 0x138c18b8513026a 0x64413e82171d26) (w 0x7540f08549124e 0x24b2266c1e503a6 0x3a7c0f2805d070a 0x13342908e050422)) (q (w 0x7940ea81d302e6 0x2e405a8984870b 0x22bc576829b0576 0x4bc09981b10b36) (w 0x20043ce81e10a92 0x794290875d0df2 0x4ce2a48a22816b 0x14c6f480b50d7d))) (q (q (w 0x24b409982110412 0x7840f2805d0a42 0x34c14d40b582e6 0x160c45780a315da) (w 0x36a411a85ad0b4e 0x3fc4d686b105a2 0x155c3a7831d1bd2 0x7842a480e3016a)) (q (w 0x3814108805d125a 0x5cc02984cd0a42 0xe140f281d503a6 0x34e21e8f72816b) (w 0x80a099c0b50961 0x2c59041b1978e 0x21fc74d8b37186e 0x6c418881e500ba))))))))) (q (q (q (q (q (q (q (q (w 0x79402e894b0622 0x2d609980b5035a 0xd2c2278a9f1285 0x17d423c83cf083e) (w 0x16ac2d6848b139a 0x59c0af82350972 0xb441468da9010e 0x92c496854901fe)) (q (w 0x14840f2805d1d3e 0x84418f81e102e6 0x14c05a81e50636 0x16bc15282348267) (w 0x31fc20f84790c62 0x122c248888100ce 0x92c0f085491b02 0xb4402e826900a6))) (q (q (w 0x6c60f2894b050a 0x4cc0d880e30405 0xc6c108817300ba 0x1982099c0b503ca) (w 0x3a8c27141b18a92 0xa0c0c881b1026a 0x8442588927062e 0x5cc0f2831b0496)) (q (w 0x2d609980b503c2 0x4ce3a785570eb9 0x6c63a785510ebd 0x31fc31a8e511c25) (w 0x2e2c101806709e2 0x252c25882d505ce 0x19e10981e500ba 0x122c29d8ec311a5)))) (q (q (q (w 0x79416a805d1726 0x250c09a856a8577 0xa542dc89cd0576 0x80c702892d0266) (w 0x17416a82e70a42 0x79410982b103c2 0x22f478681908407 0x6c215dc92703ca)) (q (w 0xe1615881e10ad6 0x81c0ea8ec10cad 0xe1414e829f059e 0xc5c15d84e3026a) (w 0x14c0338203124e 0x5cc0f280b50426 0x7947888926816b 0x1ac405c81e28407))) (q (q (w 0xf44565825706a2 0x228c4678299046e 0x6d42cd859d115e 0x21c09a85490ad6) (w 0x13d40c881951d3e 0x5cc26d84d50732 0xc5c2de8053016a 0x6c4101843f0c6a)) (q (w 0x249c0f280fd0a2e 0xb4410182cf0562 0x353c0f4856a8173 0x4d415880530172) (w 0x80c16781b1062e 0x16e446185128173 0x12f20f1c1e9052a 0x79402e88d30a3a))))) (q (q (q (q (w 0x18d44938a0d0642 0x2e40f18d4f087e 0xac410182cf0362 0x2e60b9831703ca) (w 0x2e40d082cd0321 0x2d40b981e31a9e 0x10fc31a82b1062e 0x2e610182cf0362)) (q (w 0x78c0c882cd1a9d 0x2e414280ff1436 0x18d410182cf0362 0x249c05a8173087e) (w 0x2e615881e5062e 0x138c22f8cff0575 0x10b205cc9270172 0x17422f8d6d03ae))) (q (q (w 0x18fc70181b0840f 0x49405a852509ba 0x14c0eb8d4f0842 0x9f40d6820709c6) (w 0xc5c0f280b9124e 0x16c03d41d782e6 0x3a8436184d9076a 0x115418a8d4f09ea)) (q (w 0x81c31a84e303ae 0x9f46f4831d01fe 0x14c05a8173035a 0x2e40f28317124e) (w 0x75e05a84d480f7 0x14740eb83151a9d 0x138c0c881d30636 0x115422f846b0c6a)))) (q (q (q (w 0xc5c493805302e6 0x75e03d80b903ca 0xb444fd82a5062d 0xc7c18d80ff0496) (w 0x4d4101819103a6 0x79418b81730a92 0x12f205cc07b0172 0x2e42718d6d00ee)) (q (w 0x79449381ad00ba 0x353a03bc1d700f6 0x38f4498407b89b6 0x174092811f00a2) (w 0x155c3cf40b98a42 0x9ec70241d78f12 0x148407f831d1262 0x96c4cf420383ca))) (q (q (w 0x24b41688da9010e 0x81e0f2805d1d3e 0x24c4109c2e31c09 0x79429080ff0406) (w 0x79417382128407 0x267c43c86be8427 0x21c6d482071292 0x17449682d11d3e)) (q (w 0x38c0f2420783ca 0x187458e8e9e84af 0x79402e892d0b3a 0x152425f81b508aa) (w 0x2e4c4a1813503aa 0x5cc133805d125a 0x6d60f280770a42 0x152423d83651c31)))))) (q (q (q (q (q (w 0x122c029826702e6 0x14844968135036a 0x6d60f2805d00ee 0x14840da88bd1285) (w 0x18a20dac07703ca 0x5cc70c854906ca 0x1dc290805304ce 0x842a1429d83ca)) (q (w 0x84c0e98e05071a 0x122c0d681e50a42 0x1dc0da8267053a 0x381410e831a853f) (w 0x1484109816f0a86 0x25920b7c4c103ca 0x2edc70280510406 0x122c14f816f1a9e))) (q (q (w 0x1740da8213053a 0x1460f280770a42 0x1d3a03bcb0108b1 0x1ac20b7c7590ab6) (w 0x15c20dac6bb0ab6 0x31d214ec1730a92 0xe5a14fc5c70ab6 0x14b431f824b09ba)) (q (w 0x156c40542bb8842 0x3cc422642cd8fca 0x1ea42ad87b2862b 0xe1605d86c486a3) (w 0x79428e80fd0639 0x5bc1c281b510fe 0x7940d680b500ee 0xb3418a8ec900a2)))) (q (q (q (w 0x15240b781e90576 0x10b46a7817300ba 0x2d403b80510622 0xa6a03bc1e5035a) (w 0x2b3c2d388af070a 0x3192188c08703d2 0x13c44468eb5076e 0x3f40da83111a9e)) (q (w 0x95c0b78e9f03ca 0xc6c125828505a2 0x5cc0f28077063e 0x1e3a03bc051016a) (w 0x1dc0294311966a 0x1440f2805d04d2 0x14402e826880ef 0x37743f9439783ca))) (q (q (w 0x1d4c48c8d4f0576 0x6b402e84370fee 0x1dc16a80b502e6 0x199215dc39703ca) (w 0xf4648c84f11c3e 0x113e3cb855b0f11 0x5bc0f4829d0529 0x5cc15d83d11a9e)) (q (w 0xb9c1588051016a 0x79403b82d505c6 0x1444a54077872e 0x14602884b100ee) (w 0x1de05d82bd0c31 0xd2205ac3991489 0x14847508b6f13fe 0xa7613e829e82e7))))) (q (q (q (q (w 0x15141ae849b13e9 0xb8c27e85250a86 0x353a15dc1e504fa 0x27f42284397911a) (w 0x4d427188b30b46 0x7942908317025a 0x7a468781b088b3 0xc5c2a488a30472)) (q (w 0xc7427a8d4f0a42 0x11ee0f2827d0442 0x12463ef85510f9d 0x11ee2a4847b110d) (w 0x12fe3c485510f45 0x31cc21587950635 0x64427981d30932 0x147423581730692))) (q (q (w 0x1440d6846908be 0x79421e8521097e 0x7940e98ad882e7 0xa0c13e8190899b) (w 0x133429584cf83ca 0x794290805102e6 0x34c22c847a82e7 0xb440ea80870322)) (q (w 0x146c59584cd097a 0x3a7c0b9851f077a 0x148425f831700a2 0x36420b9c43d03ca) (w 0x5cc1a1833d035a 0x125c0d68de4877b 0xc74687805102e6 0x10ac0f28521099e)))) (q (q (q (w 0x88427a83bd0b46 0x34c0f28521099e 0xef60f285210322 0x11661a18e7303c9) (w 0x11641de846b1475 0x12fc0288173092e 0x14920b9c1e50a42 0x7942908173099e)) (q (w 0x1b0c1df8d90877b 0x7840f481b1059e 0x2e842fb85af0472 0x138c09a81ad0a92) (w 0xc5c0b984cf1d26 0x1484235819108d2 0x11661de83d303ca 0x135c31181e114f1))) (q (q (w 0x364420f83b50886 0x6b402e85491936 0x3a4c271813500a2 0x148418b8173099e) (w 0xef4234845503ca 0x353c22c849088f7 0x3a7c0f2852108f6 0x11a41a18d9088b3)) (q (w 0xb4223dc1ad077a 0x11ec5958e9f010e 0x148425f831708b2 0x149c1de843903ca) (w 0x5cc0f28521099e 0x5ce02881e51282 0xa760f282830539 0x2ecc2958165053d))))))) (q (q (q (q (q (q (w 0x121a1dec29d0962 0x6d41af8b8f0336 0x190c3008bcb07e2 0xfe4362839f00d6) (w 0x137427885471a9e 0x9a41738889093a 0x5bc02e8e9f00a2 0x5cc0f284b101c6)) (q (w 0xfe44da894888b3 0x2e8223dcb6b1a9e 0x11ec31c85ef136a 0x5940438b6b1a9e) (w 0x6d40ec82d10176 0x9a40d68a5d01fe 0x38c0b7805d1d3e 0x116414e81e50962))) (q (q (w 0x3b3c5b441d982e6 0x5b40a981b288f7 0x21c21a820d0212 0x24543b081e3053e) (w 0x2ec15882e3122e 0x29740ec81b5063a 0x3a7c2858303026a 0xa7423d8d4f03d2)) (q (w 0x38c0b7805108b2 0x1740b982690962 0x107c18a416d83ca 0xa7c043816519e2) (w 0x641e982bb05a2 0x5b41668ddd077a 0x6b423d8d4f03d2 0x3a7c028844f04d2)))) (q (q (q (w 0x12c4071816f00ba 0x5cc22c829d03ca 0x245c7418c8682db 0xb44261808707a6) (w 0x17d430080ff1d5a 0x7a41cf89a70b76 0x17474f82690982 0xb8c14f83210562)) (q (w 0xc6c17481b50176 0x5bc22c829d02da 0x1b140f284b101c6 0x2e1426b41b382e6) (w 0x15e414b81e101fe 0xd7409a84430c46 0x2dac166841f08aa 0x3b3c64c84f11246))) (q (q (w 0x2ec09181b31a9e 0xba417181b5053e 0x5b418d83210562 0x17402882690d8a) (w 0x79425880e302de 0x5b60b98459053a 0x80c07182070265 0x353c2a383f91c32)) (q (w 0x16fc0e98e05176e 0x252c2c68213092a 0x5b449381e500a2 0x2cc1fa8e1882e7) (w 0x37942cd89010bf6 0x74c0ea851301a6 0x151c2df8d7d07f2 0x79402e892d035a))))) (q (q (q (q (w 0x5ac0b98943092a 0x252c447835f1376 0x6ce028816d124e 0x7940d982d5105d) (w 0x249c4a58051035a 0x3b9406c41b382da 0x5b44a58051124e 0x382a0ecc1b303ca)) (q (w 0x10ac0ec85bf176e 0x249c24a81730366 0x794028816d1296 0x2954619894a80a3) (w 0x353a0b6c1e500a2 0x135c0438133133e 0x24b474f80e31b52 0x386416881e500ba))) (q (q (w 0x37540eb8349076e 0x3a9c25081d10496 0x38146f68913043a 0x14452a81e50946) (w 0x744752816d1296 0x252c0288a5503ca 0x3814489821d0a8a 0x29540f2816d0946)) (q (w 0x1c020b9c94b00a2 0x14452a805d1aba 0x16fc0b9825703ca 0x14452a81e503a2) (w 0x25c44a5816d0946 0x29544a581d11226 0x7940b881e500a2 0x5ce290829c82db)))) (q (q (q (w 0x14940d9c0ef1b31 0xd1436b8cbb1296 0x14452a82e305ce 0x5b40f283130a7a) (w 0x149471a819883af 0x14fc42c836c8333 0x75c0288a5502da 0x36140cc8cba83b3)) (q (w 0x215c29e82e305ce 0xc4c0288a550a7e 0x7640eb816d03ca 0x252c6cc8d488333) (w 0x5b417182e71c0a 0x6640288a5503ca 0xb9c0b9419981de 0x7940cc832102da))) (q (q (w 0x381475e894a82e7 0x29540cc832102e6 0xb5417182e700a2 0x252a0b9c1e502da) (w 0x3b0416841998b7e 0x2dac40641d783ca 0x3664152813f136a 0x3bc74f86c5038a)) (q (w 0x1542fa81d71d82 0x14452a805d04d2 0x34aa0ecc1e50a42 0xa646a7816b1d9e) (w 0xe140ec85bb134e 0x39dc134816f036a 0x233465d81990a42 0xb9c158805d02e6)))))) (q (q (q (q (q (w 0x5b416a82e305d2 0x5ce0288a5503ca 0x6660e881cd053d 0xb9c0288a5502e6) (w 0x5ce0f2816d05c6 0xb9c028819914a9 0x6660f2816d05c6 0x6644a581610425)) (q (w 0xb540b9805114aa 0xd420ecc1e502da 0x158c0bb847d06d2 0x41c12783ad0c8e) (w 0xe8c0438917159e 0xca40eb8e9f128e 0x273445189670996 0x269c2dc85b7109a))) (q (q (w 0x66428582b10a5e 0x3a54166842103d2 0x14c0288a55085a 0xa7c09183d11a9e) (w 0x764290806705ce 0x7940b9816d05c6 0x76429081b5070a 0x14e0f2816d05d2)) (q (w 0x174496852104d1 0x5ba029c05303ca 0x5b416a80530a42 0xb54029813303ca) (w 0x249c029c1e502da 0x41e6a38d4e80cf 0x2cb2091c4d51a9d 0x4ce0f2806701fe)))) (q (q (q (w 0x4cc0b6c1d10961 0x14c0f2805114aa 0x1440b68a548267 0x12c20b7c05303ca) (w 0x28fc033417380a6 0x1740b78173003a 0x760f2805114aa 0x149c41182210321)) (q (w 0x19c02984cf0636 0x14452a817303a2 0x354c167417783ca 0x29540f281d100a6) (w 0x5da0ccc06700a2 0x12ea0bbc01d033a 0x389c13e81b58876 0x5cc0e881771226))) (q (q (w 0x19c0288a5503ca 0x358c4894173803a 0x29540f2819d033e 0x5cc00e806700a2) (w 0x11ac61e819082ef 0x5dc26784bd0636 0x7944ab83e9076a 0x12c4033817300a6)) (q (w 0x5be0b780530266 0x138c1e7834d04cd 0x4cc1688a3f010e 0xa542dd85f51d3e) (w 0xac40cc81b103d2 0x5dc26783170636 0x5ac033805303ca 0x353c0b983d3003a))))) (q (q (q (q (w 0x5b402984b102de 0x7940288a5500a6 0x353a028c663003b 0x5fc1c04053972a) (w 0x20fc23385d880cf 0x13c46f188cd02b2 0x27a400c82888267 0x150c0d184a71992)) (q (w 0xccc709876d0ee6 0x34620b6c6bd086e 0x41609381050f32 0x10b20b7c01d060d) (w 0x5ce5778d050932 0x2ce20bbc19d0949 0x64600e839f09be 0x74202848f0ccd))) (q (q (w 0x68e16b8e128333 0xbfa0d8c5cb0615 0x3acc53741d78396 0xbdc24981e90166) (w 0x246c6a741d9803a 0x1e94043868283c7 0x109c47d41e58032 0x27ac44f85688407)) (q (w 0x83626e8d7c840f 0x353a0f9c1f31a9d 0x13d46a741f783ee 0x93e27c8d4e8427) (w 0x353a12bc4d31a9d 0x109c6a7426789ae 0xa5e260850484d3 0xc3a14ec4c10859)))) (q (q (q (w 0x1304102429f803a 0xa9600e841c840b 0x353a15dc4f11a9d 0x7428c42cd89ee) (w 0xb4600e8514859f 0xea216ac3a71a9d 0x13446a742ff8982 0xc1e00e84b28607)) (q (w 0x14da187c01d0a69 0x7ec6a74313803a 0xc5e2798d4e83f7 0x353a0ffc1ff1a9d) (w 0x239c6a741fd83fa 0xca6260842a8637 0x261a1a2c4c11389 0x745184351803a))) (q (q (w 0xe8e5158d4e870b 0x353a1d3c01d14dd 0x7453843a99426 0xf4654c8d4e877b) (w 0x211a20ec01d1499 0x744244427803a 0x10b600e854a8857 0x298221ac01d0cd1)) (q (w 0x74432444f803a 0x11ee00e866a88b3 0x353a23ec01d0da9 0x74562448f9562) (w 0x12662608a9c8923 0x353a24ec66f1a9d 0x7433644a7967e 0x12ce00e8e908963)))))))) (q (q (q (q (q (q (w 0x178225fcbff1a9d 0x7446544cd803a 0x13466108d4e899f 0x213a269c4c1189d) (w 0x7459c44d5803a 0x136648c8d4e89af 0x353a26dc60f1a9d 0x130453444e396ca)) (q (w 0x13ce7178d4e89e3 0x353a27ac8611a9d 0x36046a744f79616 0x141632f8d4e89f3) (w 0x277a289c4c119b1 0x7433345158982 0x14665b58d4e8a2f 0x353a28fcb5d1a9d))) (q (q (w 0x13042f3452d9896 0x14d600e8a6a8a63 0x353a29bce7f1a9d 0x23e46a7453b9d6a) (w 0x14fe74e8d4e8a7b 0x8c600e82311a9d 0x3bba2a4cecf1a9d 0x742cf454b803a)) (q (w 0x155e7b58d4e8aa3 0x28b22adc01d1ebd 0x745204569803a 0x15c600e85f08ad7) (w 0x20522c1c01d0e09 0x130459b459b803a 0x167e3fc8d4e8b3b 0x353a2d3c8d31a9d)))) (q (q (q (w 0x7475b45af8e5a 0x2360468d4e8b63 0x2d822dbc4c11341 0x7457d45b98982) (w 0x16f6260877e8b77 0x353a2e3c7211a9d 0x7442945e19142 0x17c626088728bcf)) (q (w 0x1bb2302c4c11781 0x74631460f803a 0x188e6628d4e8c33 0x353a2ebc01d0bad) (w 0x38c46a746299a0e 0x18de7c38d4e8c63 0x353a31ccdb71a9d 0x74367463f9af2))) (q (q (w 0x39ac6a746439a9e 0x195e00e8a328c8f 0x1dd232eca171a9d 0x7451a465f8982) (w 0x198e64b8d4e8cc3 0x353a332cc7f1a9d 0x24946a74667965e 0x19ae7508d4e8cd3)) (q (w 0x353a336c4c1186d 0x742494387870e 0x162e00e858a8927 0x3be2337c01d1c55) (w 0x747764679803a 0xa861508d4e8d5b 0x353a35dc01d1415 0x130418246bd987a))))) (q (q (q (q (w 0x123600e848c860b 0x353a360c01d1775 0x130450346c39bc6 0x10262048d4e8d8b) (w 0x2bd219dc33b1a9d 0x7429446cf8982 0x1eb46a745298982 0x743c846d3803a)) (q (w 0x1b5e00e8b228dab 0x353a236c4c108d9 0xe46a746ed9096 0x1bc600e894e8073) (w 0x353a065c0cb1a9d 0x22dc6a747058f36 0x1c5647d8d4e8e0f 0x2b0238cc01d1109))) (q (q (w 0x13043da471b803a 0x23f46a7471d803a 0x4ae0958d4e8e3f 0x353a390c8751a9d) (w 0x27a46a7437586ea 0x1cf64fc8d4e8e5b 0x43a02fc4c100bd 0x740b4410f803a)) (q (w 0x130421741698982 0x600e8000885f 0x353a04bc4c1012d 0x26dc6a7415982b2) (w 0x139e00e84e68e8b 0x353a030c0611a9d 0x13042ac47539bb2 0x7600e862e8ab3)))) (q (q (q (w 0x353a261c4c10985 0xf846a7462f9546 0x4ce0998d4e87c3 0x5ca0b6c16d1a9d) (w 0x80c6a741738982 0x81e26082068407 0x48410e80d30485 0x10e422644c1824a)) (q (w 0x357a3adc6711c26 0x1d3a3b0c14703ae 0x16cc44e82950b06 0x20ea2e5c5c30b96) (w 0x22942e5816f0b6e 0xd5c19e8da7185e 0xd5e0b580ef1d3e 0x1daa2dbc7fd0ed5))) (q (q (w 0x92c02e85cb8cc2 0xaba3bac74f05ee 0x7e406682a91536 0x11437280990fc6) (w 0x357a3bac775008e 0x3b943f4477f9d7a 0x26ec3f44783871e 0x31d40f881bd071e)) (q (w 0xca43d48d2d0f06 0x1b9404c8c55091e 0x372a0f8c047008a 0x34a40c98cfd0fc6) (w 0x254c0f8838f0fd2 0x11437287a90eea 0x37343f341f1808e 0x21343f484d5088a)))))) (q (q (q (q (q (w 0x3a7c23d838f069a 0x4b40dd8dcb05ee 0x91c30287e50e9e 0x1f8c62a8953091e) (w 0x11437280990f52 0x27459e4775808e 0x26400282f70e9e 0x9b468e80108f07)) (q (w 0x2c1238b3d04ee 0x350423d47918132 0x1e5e3d487bd069a 0x1e4409681470fca) (w 0x3a323ccc7830fc6 0x31043f48c070396 0x1e4409d826d0022 0x4ee3cc84550fc6))) (q (q (w 0x14ac3e783d316a5 0x1ea421a87bd119e 0x1e6422a813b091e 0x1e0c3c881470fca) (w 0x7e467a413b8fc6 0x1e0e002874f1a6a 0x1e0c17b824b0b95 0x1dd413b826d0022)) (q (w 0x4ee02e87e30276 0x1d3c06884910da5 0x113c47285fb115e 0x12463f787cf001e) (w 0x2d62369c8a30869 0x1fba3bacce3001e 0x339a3c1c7cf001e 0x2f643f642f985f2)))) (q (q (q (w 0x39dc0bd8c1e8f23 0x7446ea805d08be 0x1cbc00787408f33 0x1e86129871a8f37) (w 0x142229c9ef08a5 0x9546a247a585f2 0x1140c581508f5b 0xe2c34441518006)) (q (w 0xa7467c47b58d26 0x51c3e0c18b0f7f 0x1f8e0228003126a 0x6dc397896f0d75) (w 0xc14e8cf90e56 0x1fae0c5873902d6 0x1fce10089bf0a7d 0x11f4028848b143d))) (q (q (w 0x744392872b0d76 0x1ce474f839f02d6 0x3340fa8e5880a3 0x2e5c02388970326) (w 0x4940d68051038a 0x1314158820c80a3 0x17f42bc89670532 0x1a8405d8ead0c06)) (q (w 0x107c19489e315c6 0x2b6c39187311372 0x1cd43948189092a 0x15644ca420d82d6) (w 0x150c1fc84b50c5a 0x7146e1866d0fa6 0xb6407580ef0552 0xb84779872306ca))))) (q (q (q (w 0x83439c805105ee 0x5ac39a8121024a 0x34e2028ce9f073e 0x3a402881c5039e) (w 0xbdc39180ef02f6 0xd3463b40519de6 0x4b476889950e6e 0x3bc39c836500a2)) (q (w 0x1c8c0c48e9f01da 0x5ac17b82e11de6 0x273c0ce83ec80a3 0x122c1fc84230a8e) (w 0x152c35d847d0e6e 0x5ac2fc872b06ca 0x2c2074c73900a2 0x4a42a385450942))) (w 0x163 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,156546007539287600218266355743692219973657),(3,1026919682631073927),(6,1026919682631073931),(7,8389353535),(8,1026919682631073939),(10,1053922586415644778),(12,1425561),(13,1080966727188471920),(14,940931153109909574209830920251),(15,12886327359),(16,134702322532448),(17,105564793856063),(18,8671010148973494411327),(19,102816552321087),(20,381132868086438622484051445136945460723722),(26,96768768565387),(28,9335151511560057692274),(30,100067236380735),(31,1139547611097399374),(32,1058448729185837225),(37,1523775),(40,5132046371835390093621346051809334),(41,842266599142613106),(42,1121502421899878560),(43,12323460921934672945226),(46,1581239),(47,1053969318680060019),(48,124257364795506),(50,842273747377414207),(51,9298240006267967234221),(53,111829918476942290041921591),(57,64382089098023535004270739),(58,7969822201690503487641),(59,309519769833269771526138683421),(61,124258908258418),(63,9335079425928473149594),(70,1026919682631073906),(75,6863013050369298194547),(78,56523739179593322934091839),(80,103367400738063147178860569),(82,1950159254032228399),(84,7969714102104837243027),(85,75263491412736369298186390),(86,7416487435122425118868),(88,76473450412170705508991157),(90,1932160244524965910),(91,12215238719),(92,1139543209829310621),(96,100067236323391),(101,76471716269595242729095282),(105,134702188298408),(106,916146356987535491015058538524),(108,1139535513248047272),(111,5111711971772808855189187672096916),(113,16980123835),(116,5132046387551684021073743702614070),(128,869290946961055897),(130,58337570689433576857141401),(131,9298276030114096889970),(134,1630431714076123171),(135,8633508622643940016154),(136,873792345753075846),(137,873796743799586950),(138,124804368777350),(139,869297544567718041),(140,873791246241448070),(141,873793445264703622),(142,873797843311214726),(145,134155586650226),(149,5132014196880713635240889820708978),(152,13208413748962376736809),(153,9335174024613009457266),(156,10846928735012546469894),(157,1121496924274450528),(160,68915671629080378624761991),(166,819750800968704134),(167,105565397712943),(168,1058472368484507787),(170,475425499119963077404219588671),(172,1139547609688113266),(176,8892384588107202551977),(180,70730646472210497646608434),(182,5132066197616287397210596090118258),(183,1441187619047702584),(184,16980582593),(185,75264524642095671027277939),(186,284758551601733291994249576486),(187,9187505475536880492704),(188,163425616307353245215308726278),(192,794687),(193,108208048433037489553850406),(198,29319845718422571830403097),(199,6862986027123474555018),(200,37783396492990838746046526),(201,1053944578930204810),(204,4612208498112677388350),(209,8375673092609590755485),(210,3894685688790811317068912124813375),(213,71333560175304735186067596),(215,8412544060560386654376),(216,235299850928188),(217,128104850071713),(218,1085466478055350440),(223,127004734251107),(235,1085496714558021798),(236,48362272177848497000079402),(237,131954281685166),(238,1139516820744831129),(241,1062978720179241074),(242,95662746558487),(243,16711983320),(246,68915893012529460500824225),(247,564558995411017848237443055769),(248,1139511322783899744),(249,100617462112370),(251,102816485367922),(253,102816619585650),(254,100617327632498),(255,102816350888050),(256,837769598330101906),(257,1121525515335147634),(258,819754100241612915),(259,623996737665277798685069656120),(265,136905640812658),(278,8539466439743022005193428015923222),(279,129205704024239),(280,1032495794575179479632694444058),(295,139104664068210),(299,134155586912370),(300,864776896872423488),(307,134154512908402),(308,129208120270962),(311,8523413677836462317741),(312,136904701403248),(313,12618009843414642122777),(320,869290946692645017),(330,1414163272303001642),(331,1117027411990839411),(332,1414163272302936090),(333,1414162721943142426),(334,15705333875),(335,175926223011896),(336,9003006506854553919602),(338,193520556802136),(342,846779546229489707),(345,4612122917624860885017),(346,1012665177679282912195445588002),(349,139104933027954),(352,123617277192009961460531234),(354,6863017558368784269427),(356,616563055457122893113695993998),(357,2515266397298923014271456770277404),(358,139104664330354),(359,1693419987324829752),(360,1693419988130267192),(361,71032915140390865480040511),(362,117112149532786),(368,639039),(377,1121499123901980838),(379,516155),(380,12885418039),(381,72846488039983529633235000),(382,139104395591853),(383,14228807795),(385,134704335839346),(386,1139543212110979187),(387,202317723697256),(388,11806353092076257116216),(389,175926223028284),(390,175926223028280),(391,1711436585663037500),(392,15570853990),(393,1711436585662906428),(394,8560329705972183736494),(395,136905641074802),(396,71031291808897980530016319),(397,9187451427393482580082),(401,463043378348817685419123589183),(404,15436898419),(405,9002443503568106971187),(410,1769969634775760962),(413,842273745968218226),(418,1117027412326383731),(419,864776898751496253),(424,13872496542212319518776),(425,103375185313602399407587406),(426,2332742054721546701964535277076506),(427,12656157509982143886111067373794191668794753379508599369695282),(429,1040455772226838663),(437,9002812801486598889555),(438,13691871370),(440,199018786078797),(442,1139527816330846322),(443,9187577545776241746090),(444,129207784546474),(445,129207784546445),(448,9298240006267967234218),(450,53332488683582),(451,124257364779122),(456,13761780040727310008386),(459,1139547609016713330),(465,1017928977057505394),(466,136905574195369),(467,279253966913945622),(468,842273746773524594),(469,127005338452103),(470,921139219441970303187357696050),(476,4464621031976145272902),(478,4464503913093844582425),(482,1026919682966642856),(485,299615645461887267889878343702),(488,1121511768218574962),(496,824258247879999602),(497,68915893003518413156712602),(501,16644776088),(505,7158160957199126675594),(515,13393331551860762992666),(516,56524034345510701504708722),(517,307039356319764441765379588124),(518,8634112156672665083962),(522,6789122481387425939603),(523,9335137998015148343476),(525,136905372328105),(526,3579082731499056414746),(529,132506654728361),(530,1085473625417834649),(531,3383358),(532,12765664862997775466522),(533,544999332492329016),(534,3539006),(535,24831221861),(536,1612345298226266150),(537,139102986379445),(538,3440702),(541,130304208887976),(551,3407934),(553,767592648161838583403851997206),(556,3506238),(557,1585405623943757921),(558,59822521210098784730594229708680224808),(566,9334894774494520754291),(567,124257498996850),(568,623996742093032377854448730280),(569,1117024664621220008),(573,3473470),(574,3948017612972844769342),(577,1058470170803470504),(582,1585333595798208599),(583,101167351881842),(584,138550948134941),(585,517946396431958042),(588,1040433780785995891),(590,134155586928754),(591,1058458625931321514),(594,9187505475537887125664),(595,1121515066753458290),(596,1080966171660509242),(597,8633940967106575556655),(598,100617461899411),(600,34760417753075723381891134),(601,3383355),(607,124259378307186),(608,134702456807590),(609,103368765905215941753102391),(614,19109721485375914416294164928947306530),(615,292764214899187734),(616,1121520564580032626),(617,6899902034917157068915),(618,4243233078742872473638),(619,522480785270915134),(620,1139547610090455154),(621,1058473471284674674),(625,69520134538887693547716722),(626,1058470169796796589),(627,170161290224653326758528291302702187872290),(628,1441214007528095791),(629,13724936103172250681428),(630,13724936101522781667380),(631,13724936103172250435636),(632,9335169526508390031475),(633,842274297670066290),(634,846779546565165170),(635,842274297670320242),(636,1139547610761625714),(637,9187352347652193116329),(640,84122774093878),(641,9335174031757284933784),(642,138555109695602),(643,132502896615563),(644,1135043461982617780),(648,562985691710447672),(649,9335169523759611019379),(650,9298280536463375671411),(651,563013732344234046),(652,1139547610493157490),(655,1121511768487010418),(656,139104932995265),(660,517966739880263706),(662,8338874179505261527154),(664,70730646787462471629791290),(665,72844237739893265418879118),(666,32989308665882),(667,8670816494190054449266),(668,9187537022175688433839),(669,1139547609687883890),(670,1139547609419415666),(671,124256760512626),(672,9187564028380759531673),(676,9335174026812368273522),(678,37783396492990289057349692),(679,1121496924475826326),(680,34088014921766),(681,563009333223759931),(682,8892204443023065866409),(683,6899911046513921441906),(685,206716307021912),(686,1441214007528112188),(687,37783211944481458322128956),(688,8120705079),(689,14351864145614343323654),(690,132506721984687),(691,14499438098204019736582),(692,175926222979119),(693,175926222970921),(694,16617317561422626556905373725637033990),(695,15089887040847405711394),(696,34760196396652087829258262),(697,9335151511563211866284),(698,1661890389269217327),(699,284752808613717738307371589654),(700,3547451),(701,1040432681274695833),(702,76472675203001115533099033),(703,14794739135668052885538),(704,129204697268392),(705,12987642871347533324375),(706,3547417),(707,98967590600794),(708,3547421),(709,1441187618846343197),(710,9335137998015349399721),(711,3187015),(712,4612208489316651565116),(713,9187564043223696793773),(715,1117025214578606280),(716,16107405340),(717,12987624852550708895836),(718,6936818044912748806259),(719,9003029023753044934770),(720,3547439),(721,1121528813870317752),(722,3383607),(723,9003029023752843591794),(724,972877036053012630),(727,1058472919582482546),(728,517946946456313882),(729,3383611),(730,1116998273120706712),(731,138551351525472),(732,76171476923406968175444028),(733,3579078226249758760989),(734,1540294300586934339),(735,139104396075184),(736,9187564043226448298152),(739,76473745587088684855001202),(741,105559559225400),(742,3547457),(743,1824012830304206914),(744,247615514018881117781284241414),(745,1035908187906162790),(746,1499200),(747,3579082731499056414794),(748,127558852821209),(749,1837523629186318402),(750,702641815480746012),(751,1472732059369308226),(752,76473745650164369412382834),(753,3383631),(754,7084252335878412132379),(755,544992735422562360),(756,3481935),(757,3514703),(758,139104395731117),(760,8523233532751855820915),(762,3514711),(765,3416411),(768,3514715),(770,6863017558368448749683),(771,1116972981198831736),(773,138548666163224),(775,4362534959),(776,1441220604597854264),(778,8412526041763293757582),(779,9298275989426595807294),(780,34760196392146838866862102),(781,1121528813870399705),(782,3449191),(783,31435871654542306642878486),(784,138554572243041),(785,614091105937023891002551746674),(787,3383659),(788,124255217016946),(791,1121515066619011186),(792,68915708536074926610923634),(793,1139547611097522349),(794,15705358563),(795,9335174026808475754610),(796,9187564043225642999922),(797,1139531664554434669),(798,1860111448459337810),(799,107214867447922),(800,136905372663977),(801,563012631691485213),(803,76473745650164368942637170),(806,136355885326525),(808,102816753819802),(809,11677589550),(810,626472924403062544563535626318),(811,4243165518152533000218),(812,563003285842886718),(814,842273747041992818),(815,6936818046562150465651),(816,4362584120),(817,1139547610090733682),(818,1139547610090717298),(819,16376160370),(820,1139547610493419634),(821,1121515067424546930),(823,175926223011887),(824,1026919683100868776),(827,684627416971264024),(828,3800425643785434152982),(842,106115422945453),(846,1026923531458699403),(847,9187518983037966016687),(849,57491139286466450060460596463057125382),(851,1116998272918601785),(852,14315123814493904920642),(854,481939041164967978),(858,70729244699794435790561327),(861,3984978655114472964138),(862,115461405974642),(864,396364600662540310),(865,134155587002482),(866,13651644583309428244530),(868,864744460943818814),(870,1040455770549117063),(871,6899902032168378056819),(872,864771402066083904),(873,2547774),(874,1134992874514612286),(875,522480784197009458),(877,80273610948686),(878,1116991675178483801),(880,80273610948698),(882,80273610948704),(883,2454431560583041301546289728946210),(884,9298280536462033125488),(886,1139547609687761010),(888,85768417247294),(889,139104395698349),(890,284757342233196325944452268058),(891,1121524965713928361),(893,5132066196407620016681475903127746),(895,1135006073687965820),(896,8744810635517526139046),(897,1040432681274704047),(898,1139531664957284466),(899,1139531664151781490),(900,1053968764360220768),(901,42041297796418856933272514777275891734),(905,8855256894083166822423),(906,1121525514999603314),(908,409863304178384925),(909,35738289143864),(910,522480783928574002),(911,1139547609419292786),(912,8670811988390866919538),(918,626472923923384135057493393522),(926,71032915325061543570718834),(930,581890458266250536891381235826),(933,4464634536726975143992),(937,100616455217266),(941,8523206508404574322854),(944,1058472918307430573),(945,14832722058),(950,1139535512979595432),(953,9335151504415446753448),(954,138551351492671),(959,1139512972722692265),(961,16912220223),(965,103366643826845),(966,702614324535320603),(968,136347495669789),(970,8707921672960839467182),(971,468430992538320934),(972,75264524651099022729617583),(973,138550679429174),(976,292768064666525721),(978,105557478834231),(982,309521584070553915114519978013),(986,131951596527640),(991,1053969317538873459),(992,69821923213377438257037427),(995,136355548889177),(996,1058470169796796585),(1001,9335079442970366541992),(1005,8892389116449197031599),(1009,1040432130981716083),(1013,4888632697790784340941676804030518),(1017,38883691855559650948938427527842644082),(1022,138550948134977),(1023,100617193595030),(1033,1085497268072366249),(1037,74961924036126762446684310),(1038,136351924822074),(1040,131953476337832),(1043,3383655),(1044,1121528811319697504),(1046,9298240005709486342186),(1048,1035911484024758359),(1049,3449209),(1050,3088705),(1051,614087175341640632216791089304),(1052,13208386729564038815782),(1054,1121498023584800846),(1056,102816753819818),(1057,9150449853955188408377),(1058,68915893003518413156753568),(1062,3481959),(1064,100617260703894),(1066,9187564046524177907889),(1069,1058448728514674830),(1070,11879702701),(1071,828762948495417479),(1075,131953878376506),(1076,16107651130),(1078,131954281029696),(1080,105565600006207),(1086,1026919682631073959),(1087,9335151511563211866289),(1089,139104596893867),(1092,1139544861915488429),(1096,124806851911818),(1097,32342381646400779262148650),(1098,80273610948694),(1100,13688047119174080364604),(1101,9187564032778806100141),(1102,3514721),(1103,138544975421518),(1105,3449143),(1106,1135009371148263485),(1107,616566985867709923647262564411),(1108,3383643),(1109,29319808829433625991946266),(1110,105557478801463),(1111,3416379),(1114,102265051127866),(1116,1134987379708313724),(1117,837749804301860922),(1118,132506654875817),(1119,1139531664957218976),(1120,1040432131049119914),(1122,8892357563211104788655),(1123,886401642377635721902182555727),(1124,11843088949288446083094),(1127,3449175),(1128,3383639),(1130,819735405792378934),(1133,869290946961080477),(1134,1139516820342284448),(1135,1040432131183337622),(1136,136351656386614),(1137,2892119),(1138,3416445),(1140,2810177),(1141,1116998272918749241),(1142,1085496717980590253),(1143,1616840100485316630),(1144,846820506821127387566534443087),(1145,571997214079711165617330774162),(1146,16980418748),(1153,11806780981869613088792),(1154,9150666051479267565737),(1155,102814740168794),(1156,76473708544979550105477272),(1157,105565331505215),(1158,16711983256),(1159,1058467422225785007),(1160,105565330866239),(1161,1085473625686343855),(1166,2842967),(1167,34760011924706101771681818),(1168,864774697379110967),(1172,13873068541700488462426),(1173,7084369463005371957271),(1175,2941271),(1177,1044962120432017583),(1178,1040432130981970062),(1179,1035891143059628115),(1180,702628066148712473),(1183,15503745190),(1190,810742502202245148),(1193,102816686727315),(1194,1080947480969617497),(1195,132505715417264),(1196,3481969),(1197,128653061865561),(1198,16912711773),(1200,16174678121),(1201,837753100084912186),(1202,1116994424628682904),(1203,3449203),(1204,1116998272919207993),(1205,68915671624572380950765718),(1208,132503567728809),(1209,1116998273120780461),(1210,37783211921949166332772408),(1211,1035927975893524519),(1212,3039543),(1213,106113677402140),(1215,9298280541962477576307),(1217,14564352151),(1220,3416435),(1222,702645111263797276),(1223,108205650081569638345097286),(1224,8523269561548874596490),(1225,55617229250801190030196882),(1227,8486322025807008301209),(1229,1966177),(1230,11142315362309506523183),(1234,108202661326189092844003375),(1235,11585073225236054728730),(1236,6272586602632224104499),(1237,129207784136843),(1239,16106913871),(1240,129207784038539),(1241,100615448510488),(1242,127555698098265),(1244,1139543212648317149),(1245,1139543212648317098),(1246,1139544862318485724),(1248,1116999922856960055),(1251,139102986346675),(1252,139102986403957),(1253,86321931640974),(1254,3481963),(1255,139104060407989),(1256,9187347846793156329496),(1257,96218677321870),(1258,1121523862846480534),(1259,3416427),(1260,702641815480746077),(1264,1441214007528063023),(1265,132506990731465),(1266,12416393279),(1272,14020088508102268911676),(1273,916113412467674390415538610231),(1275,131954281717937),(1280,41210814413745933865844880046157168666),(1281,1139531664017686696),(1282,9150666051479267565734),(1284,129204361674891),(1286,106115020226720),(1292,869297544030929050),(1294,9335169496821240537242),(1296,139104060383445),(1298,238048629997624),(1299,14564253830),(1300,136905573990569),(1303,4612231017210124419128),(1307,4612122917624525439038),(1310,109412398870107956041179215),(1311,136905372786864),(1313,1441218405574623257),(1316,235850546364486),(1317,75264524642111064458494120),(1320,9297924710858509262909),(1321,16712016103),(1322,1425454),(1324,11677737006),(1326,139101174431901),(1330,100616656593031),(1334,4612208489316584243260),(1337,1121530462130856089),(1338,12953460911),(1339,8412526040113757782109),(1341,8486322025807343861928),(1343,13208413754460270772294),(1345,123314123386405015691821122),(1347,116010826260627),(1348,1040455771018903687),(1352,1121530463808970968),(1355,1932092074401251350),(1360,129758144512075),(1362,12886392895),(1363,132506990280809),(1366,103371643597287042329468950),(1373,15839289450),(1374,75264229273503114548084790),(1381,12618009843415447429145),(1383,11437499272096421175318),(1385,127558852821192),(1389,1139543212648267957),(1391,6774572423133676802713414434701318),(1392,103367400792108542871592982),(1393,9335079443521531822237),(1394,1666456664415027250),(1395,1139543212715376813),(1397,1504250109599760391),(1400,1040432130579177622),(1401,8486524694388450672815),(1403,76473450479740094625972418),(1404,873798944500670602),(1406,31435871731116145161723951),(1407,12618036865563303231567),(1411,1058452027854921882),(1414,1245208),(1415,76472675203001665288912952),(1419,8560329705972183711912),(1420,1139544862318362829),(1423,1067480117562171565),(1429,9187505488733100589209),(1430,1121502421899804825),(1433,1139547609687875765),(1437,9335079424828693086347),(1438,842273746773524627),(1441,12885418031),(1442,1139539913106366621),(1443,1121528812863414441),(1444,1121523315305275561),(1448,28724166703),(1449,103367400792108542938767439),(1451,139104597278893),(1455,1139544862318100653),(1459,977349845126438974),(1462,8670987639222433071242),(1464,1035913683047768091),(1465,921139219441970303187357958226),(1467,7158178974346951868550),(1469,14832705692),(1472,1026942225639629000),(1475,16644776141),(1476,136355079987412),(1477,851282596369686674),(1478,132504104575136),(1479,106115489988765),(1480,96721149956649937485152312),(1483,96768768655499),(1486,1022423230030520473),(1488,12618090910408166268950),(1489,12618090910408166268998),(1490,1135039063197065312),(1492,8892204445222357557421),(1495,56825417187140972429074572),(1496,138546787590233),(1497,1139547609419415733),(1498,1139547609687883957),(1502,9335137998015013953709),(1503,9335174030110165246157),(1506,8633913992795529773222),(1508,8389140539),(1509,12765561280206010277917),(1511,116009685147786),(1512,6789208051429613420691),(1513,12214607926),(1514,12214738998),(1515,57128644878783260614418486),(1519,309519770386699120284871024702),(1521,4612231007314721300542),(1522,16107618358),(1523,13208620921142909927527),(1525,1058448728716075162),(1526,68915671633582329186009230),(1528,995412626375909526),(1529,129205167079563),(1531,102816485294234),(1536,130303873360038),(1537,1058449279075868826),(1539,1085463729074946190),(1540,14564352146),(1545,1103511113872875695),(1546,129207784259722),(1547,1504261105521385542),(1548,106115020071065),(1550,1085468127255666827),(1553,1040428282691272873),(1555,103366643761299),(1557,136351656443969),(1558,131951596798041),(1560,1080969475363045439),(1562,2535548813854562293328116384596002),(1564,132506990272685),(1568,925792),(1572,873796744135131270),(1574,1966176),(1576,1121528813870129327),(1577,1053944579802652841),(1579,7158124910807975280774),(1581,8523413684433464967302),(1583,1040450824424702118),(1586,1139544860371943580),(1587,788217906056077447),(1591,126456722677824),(1592,11437499272096421175334),(1594,98967590600800),(1597,828750302903738515),(1598,562985691509047338),(1600,100615448510550),(1602,873799495061913738),(1603,1035927976296177703),(1604,4362559517),(1608,1053905541636317274),(1610,136905372827849),(1615,16107700288),(1617,136352328237152),(1619,53330676506653),(1620,8892199938323725557814),(1621,1116995522328051832),(1623,9187523493234663153830),(1624,864786796167815192),(1625,53330676473881),(1626,8412584591307564245134),(1627,70729023428980979902038154),(1628,102266795933759),(1629,8412526042313250930856),(1630,102816149790859),(1635,10201194520),(1637,96768768688283),(1638,12483043386),(1639,111829881547431942942285874),(1640,837768498281513018),(1641,581900129672843494267743715462),(1643,1058470169796796554),(1645,864790096045736000),(1648,824256600088977543),(1649,105565330817087),(1651,1572928),(1652,873797845257437327),(1654,8892204438074592379026),(1655,229),(1656,34760233285634986286137366),(1657,14564303000),(1658,102816283992218),(1659,9298023808193999020188),(1660,127008760971398),(1661,127008760971407),(1662,1085468127255675049),(1663,136904768463029),(1666,1121528814205984944),(1668,101716571013289),(1670,129758144512204),(1674,14832787602),(1675,14832787611),(1676,873804443132747949),(1677,1523770),(1679,131951865110556),(1681,842269349196808334),(1682,16912449633),(1683,842270998598467723),(1684,139104395583661),(1686,1139539913509036205),(1688,37783396492987539606962226),(1689,1080994218401956011),(1690,85221144526906),(1691,80273610948705),(1694,16106922074),(1695,74960559017599351705911430),(1697,833266548525547670),(1701,8486335539904828006570),(1704,15435874383),(1705,136905372336297),(1706,1053947878135644223),(1707,737359),(1708,2064508),(1711,240),(1712,12765583798204617080906),(1716,794714),(1720,83570467807256),(1721,138548934877277),(1722,16643981409),(1726,1139544862318485692),(1731,12765628834750780792858),(1732,1139543212648317132),(1733,13355929156955920621615),(1735,1966170),(1736,119311240331438),(1737,1135039055814991951),(1738,139104060145757),(1739,16913399932),(1741,74959009283906837427200087),(1744,136902151151773),(1748,16644243545),(1749,13208337187767973437478),(1752,83569393999950),(1753,131951596675161),(1754,9187564043223428407462),(1757,1080947479962837016),(1758,16107372633),(1759,846779546430816403),(1763,1085496717645291693),(1764,10469777436),(1765,8412544060559849750675),(1767,896306371543924372040243961903),(1768,1925349),(1771,75264192533143952200892568),(1774,127008962429102),(1776,792729752423284875),(1779,9150620988537844391975),(1781,7158165463547801387146),(1787,1540294300922478614),(1789,13355924648408021327914),(1795,1139543211641249949),(1798,1139541010403442861),(1801,124806650757288),(1803,8412557571359201657000),(1805,869297544769167533),(1808,1134992873239355453),(1812,8670843516337842946223),(1814,199568541573167),(1817,15053052125886106165314),(1819,12322906983029065572431),(1825,1040432681274720431),(1826,69823878640316744065187990),(1827,4612231017210392854588),(1828,58337533795946529083981882),(1829,8671010152272834715817),(1831,7158178969948368552070),(1833,9297978718315480596534),(1836,1139513522210095258),(1837,819743103312715800),(1838,8855473083357954695207),(1839,810742502202212376),(1840,1053941280395296874),(1841,824254950418882710),(1842,846779546028318867),(1843,1026919682631098536),(1844,284752808613717738307371589657),(1846,98967590600782),(1847,7181434955),(1850,190770569625670),(1854,8633895931661332865078),(1857,1121523315305357481),(1859,13208337187768711438383),(1860,1058442681200525451),(1861,1058470169058599051),(1865,1121530463808970936),(1866,1121523315976298665),(1867,132506923163821),(1869,9335174029561348718773),(1871,86),(1873,136905372786861),(1877,851279846114009238),(1878,12765583798204147130397),(1879,62126769537071),(1880,8892398123648451748006),(1885,11843327642267988451354),(1886,9335137971074227364009),(1887,15975398314778928013338),(1888,106114684625049),(1890,58639802162356030840946826),(1891,1121496924475957398),(1893,1121502422705283232),(1896,69822365953250156289835071),(1899,129206173704365),(1901,139104060121269),(1904,824258249557745814),(1905,1139544862318485597),(1907,69822365957758153963716671),(1912,103916131229862),(1913,100066296062006),(1920,1058448728514699406),(1921,139100771664029),(1923,14564352155),(1925,139100771729565),(1928,136905372475561),(1931,129205234262155),(1932,833266547921461338),(1934,596756014607177867081553363110),(1935,10201342041),(1936,1121530462466408600),(1937,1080992560543703119),(1939,1139547609419391129),(1940,111829881506892948957519927),(1941,1896079222515712050),(1942,626470506071704371203474423965),(1943,1139514622124294240),(1945,4243192542499143303190),(1947,96716463925156082155413527),(1953,1012665177679282903948303024157),(1955,16980418716),(1962,136904768684089),(1966,1139507470265040974),(1970,12654745687981574897686),(1983,132506654736553),(1989,127004733890631),(1990,127008761127081)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17d444e845b1bed 0x238c5d141299b52 0x83620083db091a 0xfb63f68ead0d7d) (w 0x2e42250c3f90709 0xe12262c42d0b9a 0x1a822a5c74f116a 0x156620086731966)) (q (w 0x17e613384dd0855 0xfc22fec0bb0cad 0x104c1cf890f1cfa 0xbdc39182e10e5e) (w 0x3a7c071890b07f2 0x1cc415286091152 0x1c8c1e983f90776 0x39f42eb462d85ee))) (q (q (w 0x18543988f010802 0xe7c07580ef1a46 0x3a7c071890b0e5e 0x3bcc17083d30e6a) (w 0x18b459982f70e46 0x1e6c17b87230d42 0x1cdc1698d548c5b 0x10042eb834d06ca)) (q (w 0x3b40778731041a 0x1e6c071872f073e 0xb8417b872307a6 0x19b674f873f1de6) (w 0x18b433680c107d5 0x5ec23640c18d42 0x19b65df87408c5b 0x30606083d30709)))) (q (q (q (w 0x1cba3fbc3f90549 0x1cc406086a10802 0x2e8446784348183 0x92c4e4842a8ff3) (w 0x1fee1e982e9063a 0xad62ed82b50615 0x99a287c50f0cc1 0xe6412b480383c2)) (q (w 0x1c8c288874084af 0x20561708660901b 0x74c17c88eb0b95 0x3d0a2e5c2bb0976) (w 0x1ddc541830b0ad6 0x1e7440086f90d7e 0x109c1c285c307b6 0xd24571836f0617))) (q (q (w 0x6ac06d86308f3b 0x18fc62d8413118a 0x19c4004832d0672 0x2c5c230879c81b7) (w 0x3a7c0e981cb05f2 0xb342e580db0976 0x2b9c32683f9032a 0x10f412788130ce2)) (q (w 0x1a9a06dc07b0576 0xb363a581ab871a 0xb343b588eb05f5 0xbee7aa8660859b) (w 0xcb61c6876b08d2 0x1dac19cc2530cc1 0xb74289443d8d12 0x7a479544bb824a))))) (q (q (q (q (w 0x1e3c3a38421086a 0x128c25782711576 0xcb2138c52105f2 0x1ab2196c03f0a42) (w 0x361c21080b3055a 0x1e3c138820506ca 0x2b8c00987851576 0x17ec2a184dd065a)) (q (w 0x4941138ea3089e 0x13e429082f9024e 0x381c1fc82ed0946 0xe143c4403f807e) (w 0xe1446784c284e3 0x9c45958e9f086a 0xfe4207803f07a6 0x148427c82f91c0e))) (q (q (w 0xfe17684a3024e 0x9c601f82ed09e1 0x18243b5848d1d3d 0x128c2a383f9084e) (w 0x1982156c2f905da 0xab617c82ad04aa 0x15ac126899d0595 0x17342d0866f0ad2)) (q (w 0x1ddc40b880f085a 0x295415688010df2 0x3440ca852f1a52 0x3cb2156c2f9007e) (w 0xcc406d42cb93c6 0x9c42a182270666 0xab416584a305da 0xbb41388375024e)))) (q (q (q (w 0x3a1c3b740db8946 0xbe421a85610c3a 0x107c0f184b708aa 0xb2e426847a855b) (w 0x379c25b84550886 0x78c20f82ad101e 0x72c1e28a551376 0x89c17c80db0b7e)) (q (w 0xfc093811f024a 0xfe05c84a304e2 0x1daa05cc39f0839 0x36e17c86610616) (w 0x2ec2c582b71d75 0x1f5c35c87710eae 0x189422e83ac824f 0x9442bf856f0c92))) (q (q (w 0x1b2c330824d849a 0x65429784af0ea2 0xbe421a89670c3a 0x5ec53d42518bda) (w 0x8a42184271823e 0x131c08588ad049a 0x94416e854309ba 0x128c0ca852f095e)) (q (w 0xbe421a89670c3a 0x2ef46c4410b8bda 0x11b40b585508453 0xb745d48a55026a) (w 0x42c210840d0f26 0x142c2f682f9044e 0x1672085c3290452 0x1d943b88dfb02d6)))))) (q (q (q (q (q (w 0x1d0c3b882dd0842 0x89c114810b0ed2 0x11ec4e68329024a 0x1d0a085c5ed05f2) (w 0x12ec42182b10e36 0x3a7a09ac4a309e2 0x1ebc3ea847d126e 0x202416e854707f2)) (q (w 0x4d4114810b0eaa 0x17b417c84a3044e 0xadc2d8410b8652 0x2dc435b876f026b) (w 0x26ec648824c84a3 0x2ec084816b0fa2 0x162c4d3829504aa 0x65429784af056e))) (q (q (w 0x15e42e681e90652 0x10d44b3861d085a 0x17b4085825105f2 0x4262f68ce7007e) (w 0x352156c4210d71 0x128c2a184dd0452 0x954156824c81ab 0xac40ce871b1376)) (q (w 0x1a6c35286b301aa 0x18744b382510212 0xca408581e9086a 0xfc0ca852f095e) (w 0x2e4206ac5ed05f2 0x17943b4410991d6 0x6763c687ce8217 0x5ba114c0bb0fb9)))) (q (q (q (w 0x1d94126c2d1106a 0x13c2128c6a70f6e 0x35606a86330de6 0x1afa126c2550499) (w 0x13e2114c24d0452 0xb34500424d8de6 0x295414882510956 0x72c17c84b708aa)) (q (w 0x3a7c6e383f90bda 0xf0420980d509f2 0xbf40d085470a86 0x946113803f0946) (w 0x115412882290215 0x13e42f682f9096e 0xbf40d0803f01aa 0x17b43d2410b8946))) (q (q (w 0xdbc1858e9e8453 0x151c2a183c10826 0x1d0c3b5825905ba 0xfc25181950452) (w 0x93408585ed05f2 0x2d7a085c0d50946 0x42e08584dd0de6 0x17b411381ab11d5)) (q (w 0x128c08582b109f2 0x36c74f41ab81aa 0xf04209836f0356 0x151c2a184f907f2) (w 0x17b406a810b0562 0xfe0ca84a3007e 0x19f206dc35918bd 0x63a085c6871e52))))) (q (q (q (q (w 0x21fc24488891362 0x42c07c835f083e 0x2cc04084dd07e2 0xe9c36b860112ce) (w 0xe7c22c84350cae 0x17472d831f0d0e 0x1d320c7c67d03d2 0x6ae1d387f903d2)) (q (w 0x4840a68ce91d11 0x16c03d414d823a 0x17244ac830680b7 0x1374401407b89d2) (w 0x1cc432c872e844f 0xe74205422987a6 0x1ccc39b88f116a6 0x2bdc14e861b0e4e))) (q (q (w 0x3441e9838b0e76 0x2cac1b987310182 0x1d0439a87291d3e 0xf4c1c282290e56) (w 0x8a621a88cf0e62 0xfaa126c39f06a5 0x9460608ef301f6 0x300c0288d331b29)) (q (w 0x242c0638f030002 0x2cac0b88e9f0cf6 0x1e6c39182df04a2 0x1c9c36382f705c2) (w 0x30406887350e52 0xd12000c72f0e62 0x2f5c7858545138e 0x1461fc87310182)))) (q (q (q (w 0x1ccc131825f0569 0xff41fd87270d8e 0x1c8c39f84270b86 0x8a432c874100a2) (w 0xf4c3988001070a 0x10aa028c7250e5e 0x1c9402885e70a1e 0xf4c00082290e7e)) (q (w 0x14407e87fa80a3 0x1cfc1c283f90182 0x432c87410452 0x61e9872f0e62) (w 0x30477980fb07d1 0x1460008343067a 0x196439d83f90cd9 0x1cbc395838b070a))) (q (q (w 0x1cc40008051170e 0x3c2c3a4400187a6 0x124a028c1e103d2 0x26f4434816b017e) (w 0x1b1426e8cd7182a 0x10fc19480510992 0x163c2b183530056 0x1fe4044808b0d52)) (q (w 0x1b643bd889f073e 0x259c217838d0f4e 0xe1421a83f9119e 0x60474f800107a6) (w 0x8a624886b08303 0x399a128c7831059 0x10e4569417782ee 0x3a4c6af42558682))))))) (q (q (q (q (q (q (w 0x5dc252827d0442 0x84180838482ef 0x3a4c52a89b50182 0x357c628845f0b46) (w 0x3fc07e805d12ba 0xb8c281402184fa 0x3fc13e802109fa 0x2d5c23388208043)) (q (w 0x1cc2110cf210a4a 0x10d437888cf0986 0x3f402e82599d3e 0x63212fc0ff1b52) (w 0x22d4391867d073e 0x97c17b8cb90e9e 0x17474f80e302e2 0x9620c6c0ff01fa))) (q (q (w 0x3f402e825f8096 0x14cc502426381fe 0x3bc1698ed1053a 0x174131825901da) (w 0x97a131c0ff01fa 0x243428a8cb50592 0x3f402e82630042 0x97e0c680ef01fe)) (q (w 0x10ec131cd051abd 0x3a0c0108cb50386 0x97c1e98da903ce 0x5ca0f3c0ef01fe) (w 0x1454525897f03a6 0x74e180879a82e7 0x8428a85c11abd 0x1740c681e71bba)))) (q (q (q (w 0x97e6d482588043 0x79c52a81d30042 0x17407e80ff031a 0x3f602e825e8043) (w 0x8b20c6cf1f04b1 0x10d44d4896715ca 0x14a41cf80870166 0x6343e787310d12)) (q (w 0x3f4486851502ee 0x2574010805d1d3e 0x5de6d9838481fb 0x11f20c6c0270095) (w 0x161c73081d3873e 0x414736858103cf 0x1d22082c281022e 0x1aac39587b900ee))) (q (q (w 0x1e9a12fc39f08fa 0x1dc3ab42ad9aae 0x97c40c86b90e72 0x6408282ad073e) (w 0x840c6895d01fa 0x35a03bc05d1d3e 0x180c2c48d59057a 0x35e1cf8bcb0176)) (q (w 0x10940e88e9703dd 0x347a0f7cdd10032 0x8a44338d3d01ae 0xa04082807703de) (w 0x3a7c4ae80fd0032 0x1de02e8021031a 0x161c37f8bdf1cc1 0xa04736858118ea))))) (q (q (q (q (w 0x63400c8c190202 0x21c3fc40d780ba 0x1e9c6d886830e56 0x3f602e8e9f071a) (w 0x21c6d08da90ff1 0x1f3c398868918ea 0x3f607e805d1d3e 0x3f428a88bd1209)) (q (w 0x3a7c06b818d053a 0x8403b88db00ba 0x1c4c6b8868881fb 0x21a45f285771cd2) (w 0x92c0b384510696 0x4fc0e68da90642 0x35c28a8e4b0846 0x17474f802100ee))) (q (q (w 0x29d4506410581fa 0x236c07e81050b02 0x28ba07ec02100ee 0x1fe43ef87dd04b6) (w 0x8ac36b4105810e 0xe7c3fc84df145e 0x19ec34386990d2e 0x414729872e83df)) (q (w 0x41674f8da903de 0x1cbc39882b30e81 0x3a7c3fc82ac83df 0xf740b98c4c8457) (w 0x7bc043822b07a6 0x35c0828da11bba 0x63474f807701fa 0x1a4207ec05d0042)))) (q (q (q (w 0x11f41af8b8f1dae 0xe7c1ff8a3705ca 0x1a0c34386991cbe 0x14546d080fd0d12) (w 0x63403b80d7020a 0x1de010805d1d3e 0x274445f83f9031d 0x92c14282831cbe)) (q (w 0x3441748a5d1b42 0x34629080e31d3e 0x641fc81770d11 0x17f206bc8dd117e) (w 0x25342c38cd114ee 0x6420f810a81fb 0x119c06081cd062a 0x15602e8e8300aa))) (q (q (w 0x15407e82e31d95 0x14840688f4701ae 0x259c03b80e30042 0x17f202ace9f086a) (w 0x1a1c33e80c18802 0x3f2068c6730d12 0x640ee828111ba 0x2812068cf4701a2)) (q (w 0x4045ce81d110fa 0xba447a89090032 0x4066d487f681af 0x35c60c84330d12) (w 0xba452e8b8f02c6 0x109c304805501a2 0x1dc07180211d3e 0x2f9437884c280ab)))))) (q (q (q (q (q (w 0x3f40ea8165136a 0xc8452e82e71e8e 0x10d446780e3063a 0x6aa068c05d1d3e) (w 0x2b3a06bcbe5010e 0x3f6398874f010e 0xa347c6858d0539 0x3f41ee80d70a42)) (q (w 0x38c01080d10496 0x228c02a809f00ee 0x34602e8e9f086a 0x3f406bcda90941) (w 0xc74125827d0866 0x10d445180d105c6 0x17474f8055013e 0x15603b80e30042))) (q (q (w 0xbdc3a781010865 0x3af445a859a81a3 0x23740688cd11212 0x2344304809f007a) (w 0xe7c0108ef31596 0x1d3c02e8e9f1972 0x1dc071805505ee 0x9f41418cd081a3)) (q (w 0x237417b80e301a2 0x8402e8055007a 0xb8c72440d180ee 0x3f646e831d0642) (w 0x3f44f280d10cf9 0x38c02a82f7007a 0x8602e802100ee 0x1d2466880d50951)))) (q (q (q (w 0x1d6201ec7230e9e 0x11f41c587571afa 0x864219821d07f2 0x12a202ac9e50e9e) (w 0x51c137829d03ae 0x1dfc02a803d19a2 0x1d341cf874f0e92 0x28ba01ec0191d3e)) (q (w 0x334202ac75d103a 0x3a5c02a842304fe 0x11f43ab838b0eb2 0x279401e875f07fe) (w 0x1d3c33e839f0032 0x3a7c125874d0e92 0x22404585d0807b 0x16944548acf07e2))) (q (q (w 0x184440085c3073e 0xf6c1ea88e10df2 0x28ba02ac2f7070a 0x8402a877707b6) (w 0xae4698405585ee 0x1cc43b587ed03d2 0x84135827f00aa 0x391a03bc39f0496)) (q (w 0xbdc3b587ed0572 0x1d6c3b0829c81a3 0x2540a388df19f2 0x3f600c849904ea) (w 0x156010805501a1 0x3004243835f146d 0x3460bf839f05ee 0x40663889791e51))))) (q (q (q (q (w 0x4b4080880d0e49 0x3a5c1c0841f01a2 0x3a7c010858102fe 0x3a8c79140d185ee) (w 0xbdc23e80d11cc2 0x10d2068ce9f073e 0xe0420f8f2912ce 0x1cc463a817f1d2e)) (q (w 0x15414380d10fce 0x64125807701fa 0x3a7c1cf82f708fa 0x22c27086a280ab) (w 0xe9c36b85fb017a 0xe7c17b844f0cae 0x1bfc13f882503d2 0xe2c40f8e970846))) (q (q (w 0x206440286fd0496 0x1de1cf82f708fa 0x15205ec26b01f9 0x2f4398874107fe) (w 0x3e409681be81a3 0x2cc04082331e52 0x14d41d388a312ce 0xae40f482f7086a)) (q (w 0xffc4ae876b01f6 0x3a7c125802100aa 0x5ac0ec405581a2 0x3d408e8149038e) (w 0x39c07080310186 0x1e8c12582190436 0x1dc6b980fb07f2 0x71a018c7ef0032)))) (q (q (q (w 0x33ec0e28f8d078a 0x8cc794812d083e 0xc421a88a312ce 0x3440f48055100e) (w 0x6417b8e9f0496 0x1da417b871a8063 0xc43b487df0572 0x27ca018c24b0042)) (q (w 0x229c4cd40559132 0x227c15c80550f6e 0x1ea43b2872b0f72 0x8405e80310f4e) (w 0x144434c40319d3e 0x92c01080310cfe 0x19fa018c03d05ee 0x15617b824b0cc2))) (q (q (w 0x70467d817f0539 0x384c12a4077838a 0x357c51f81cb1496 0x15400c827f050e) (w 0x336a02ac03d0042 0x31c447040bd8cc2 0xbdc21a86c11146 0x2dec07d85a90102)) (q (w 0x2b4c2ec812d0696 0x12d414e844d0896 0x10cc10e8edb1afa 0x72c05e826b0432) (w 0x6417b824b0042 0x68428940d182c6 0x51c46f875b163e 0x3444fb828b012a)))))))) (q (q (q (q (q (q (q (w 0x34600c802102c6 0x39e0a380771975 0x11fc28940fd84ea 0xa2c7c68c2318a6) (w 0x2a207ec8f501fa 0x11c07b8111144e 0xccc0e28b9708a2 0x57c0b38c2301f6)) (q (w 0x25cc14582ef1f1a 0x1dc3ad41018032 0x9d404a814711be 0x6401080fd0202) (w 0x70423f8a0481fb 0x4161db82fe8203 0x2dec23f847315a5 0x1a407a80c30386))) (q (q (w 0xcdc23983108217 0x534047810a82e7 0x15cc080814902e6 0x4940908019087e) (w 0x1a40c98cca8203 0x2e00c800b011e 0xd607a8035196d 0x1fac15681d3024d)) (q (w 0x64c0de80f901f6 0x6417b8e9f0042 0x2fc45c483108217 0x70c0778ce90b52) (w 0xd41fc843f0216 0x3a2085c019024a 0xab41cf847d024e 0x70c0c9803301ba)))) (q (q (q (w 0xd408580f701da 0x4042df87010016 0x3b6c10d83f9020a 0x864219821d0422) (w 0x34407e812504d6 0x3a7c12580210032 0x1284587400b85ee 0x19fc3448da90d2e)) (q (w 0x92c01080550016 0x2e018803d05ee 0x1982018c3db0999 0x2c010876505ee) (w 0xa72005c24b007a 0x58c7c68c230312 0x8440a87648067 0xf6200841c806b))) (q (q (w 0x257202ac24b0069 0x2e2068c3f90866 0xab408785a907a6 0x31c079818901a2) (w 0x210474f80b301d6 0x3f64f280190ca2 0x40646f82a31269 0x4160bd818903cd)) (q (w 0x4140e18cf70cbd 0x18b430a410592ba 0x40474f81051e8e 0x8406380f301ea) (w 0x3f400c803313ca 0x1fe7a3807e820b 0x1fc17a85931abd 0x3f4019828b0556))))) (q (q (q (q (w 0x1fe08280190042 0xb6c70982550021 0x64019820500fe 0x41415582af01fa) (w 0x23040d0875a80ff 0xabc155807f028e 0x41407e80190066 0x384c12a8e6680ff)) (q (w 0xcc07e807f02f6 0x9c0bb407f8032 0xf4c6d4826d1522 0x3ac06380d1083a) (w 0x34610e86510166 0x92c0198cb10cc1 0x3a8c6dd40fd8cfe 0x34407e8e5f051e))) (q (q (w 0x1a243438685073e 0x84005805500fe 0x1a747328dea8017 0x1a3417c8cb10cf6) (w 0x182c16e81250d02 0x1a646b9854c80ab 0x1fe15882dd05b6 0x1fc27886590d31)) (q (w 0x1ed47518da90d2e 0x1a24010800b00aa 0x36a202ac6870d06 0x1a4c32c83d30b46) (w 0x1a2430586990716 0x119c72f407f8d0e 0xf4c4da80d19766 0x346068852a81fb)))) (q (q (q (w 0x397c2ec83051b75 0x34428184fd0a36 0x2642082c6830d12 0x11fc78b859d184e) (w 0xa5c19f8ad3053a 0xf4339410b8a26 0xf61548f0b0166 0x240a085c2170215)) (q (w 0x173433d896905f2 0xa9404086131c8a 0x36ea093c68d0ae2 0x15143e9810b08c6) (w 0x36a401e812707f2 0x1a043468689020a 0x1543428687073e 0x2c010868300fe))) (q (q (w 0x17444b48350807b 0x18341a78e451066 0x175c1068081009a 0x1a5c30c841d054a) (w 0x1a2c33a868d1b52 0x1a242008685073e 0x182426e863c820b 0x119c15285250bb2)) (q (w 0x100408280fd01a2 0xb7c16c86731cbe 0xe7c02a807f007a 0x1a2434186870d0a) (w 0x160201ec00b0042 0x186c14e85390846 0x357c75185a308be 0x12842a240558032)))))) (q (q (q (q (q (w 0xd203fc2e105b2 0x29a01ac0210d4e 0x88c72c80eb01e6 0x3192068c12501a6) (w 0x151478582250786 0x1b3430340fd85b2 0x115425a82cf197a 0x2b404083ce820b)) (q (w 0x4142258ad30696 0x182430688d11066 0x2b600c8e9f054a 0x1f7440b82f903a5) (w 0x8405683db11c2 0x15ec02a80351d3e 0x1f9a056c29d0032 0x2b43e7891103a6))) (q (q (w 0xfe407e81f5042a 0xb6406885450a86 0x15401a8e9f0042 0x2b600c84230af6) (w 0x181c3728be31171 0x33c26941058dc2 0x2bc03c83e68217 0x1eb440b4079814e)) (q (w 0x206435c87710e72 0x2574156839f08fa 0x24c1ad807901f6 0x843ba829d1d3e) (w 0xbfa03cc0190af6 0x1c40fa806900e6 0x1e408280cd011e 0x42c74f80210eea)))) (q (q (q (w 0x642bd8055006a 0x4744e088d4806b 0x52475886cc80d3 0x150c07e81f500d2) (w 0xd416c80d1015a 0x1542bd810b0042 0xd614e80190846 0x24003814919d9)) (q (w 0x2f443674005800a 0x3d407780f719ea 0x33e443e817b180e 0xa7412a8035000a) (w 0x1e00c84230af6 0x33462b814910b5 0x6242c08bf701ea 0x108c0038e97045e))) (q (q (w 0x357c00c857b0216 0x357a003c00b007a 0xd604f800b0b46 0xf6c01a83ed1039) (w 0x113c37885fb07a6 0x2c00c857b10e2 0x3a7c156839f0042 0xd607d809f000e)) (q (w 0x1dac3a787190d61 0x7a415b872480ab 0x180c2bc829b0532 0x4d2034c0bb1d5a) (w 0x1d3c39886b1033a 0x8407d80350ed6 0x2c00c857b000e 0x3a4c4d74035813e))))) (q (q (q (q (w 0x1c63d486d709ba 0x12cc2e188eb0619 0x2c2bd876b10e2 0x6404f80070e9e) (w 0x1cc40f480710042 0x642bd88710e9e 0xab41cf80210016 0x1c604f80071d3e)) (q (w 0x204039c6d30471 0x52469b80c501f2 0x1e60e389cb025a 0x1140dd811519f1) (w 0x3046e440ad808e 0x642bd88711d3e 0xab404f80070016 0x2b2060c02100e2))) (q (q (w 0x1e400c80f7082a 0x15ec43881e90182 0x1c010800b0032 0x2f4c0388035013e) (w 0x27c00580190af6 0x1c0388ccd00e2 0x1f0462b4071813e 0x1c68d4079927e)) (q (w 0x3e2c26540ad813e 0x15e42fb86451746 0xf4c00081e90536 0x3e405980af073e) (w 0x27c74f800b0af6 0x6e40db816b055a 0x24c03c40c18032 0x6e405680c1011e)))) (q (q (q (w 0xd400c8071036e 0x5f403a800c80e3 0x7a41168434801b 0x21c40068501022a) (w 0xe7c010800b0af6 0x27c0038e9f055a 0x24c0478081006a 0x1c407b81c5027e)) (q (w 0x7a47b2400d8032 0x1d61e980011742 0x1ca056c43704a9 0x15403486a103d2) (w 0x340b5839f10e2 0x8443880ad00ea 0x1c04082ad1d3e 0x4b404f800b0af6))) (q (q (w 0x23c07b809300f2 0x3c9c3af400d8032 0xd941e9881d146e 0x23cc0c587570ff2) (w 0x1d1c3a4874f1176 0x3dc0498079001a 0x21c40568081011e 0x8400580190af6)) (q (w 0x1c74f82ad073e 0xd4057400d813e 0x1a6006809f0016 0x11c0a480710389) (w 0x1d624988ba80e7 0x15424988b50839 0x2cc01d80750186 0x105201dc16b073e))))))) (q (q (q (q (q (q (w 0x21c42a5407581f6 0x21c4378805480f3 0xab403483d302d6 0x27c003800b0af6) (w 0x45202ac0190042 0x33ec02a8de100ea 0xd403880f9037a 0x1c74f80210076)) (q (w 0x41e9800d055a 0x2c00c857b00d2 0x600c8073013e 0x1d3c39881350d61) (w 0xd60ce800d8ed6 0x6400080710385 0x1b940c080ae8077 0x3dc053804500de))) (q (q (w 0x3202ac01901de 0x362cc80bb0b76 0x255c034ca3f07cd 0xf4c1df8079001a) (w 0x1540578e9f073e 0x3bc07b8071014e 0xab400083ab0076 0x6400580070af6)) (q (w 0x5da000c021013e 0x3401a898d0802 0x1e74f839f10e2 0x248404383dd0355) (w 0xd4003872f0d0e 0x1e4388e9f10d2 0x21c15b88c90611 0x1a1c49086af03d2)))) (q (q (q (w 0x3722005c72f0ed2 0x2e005839f0b76 0x67415b8ebf0bed 0x1dac39884c30d62) (w 0x36a2005ce9f0016 0x2c68d400d947e 0x1e4388007001a 0x94c005ca250bed)) (q (w 0x3a7c3b587310986 0x40c0138258806b 0x1dac19c87308077 0x9c01d83dd00ab) (w 0x40c74f8007007a 0x1ea2003c0010042 0x28fc6de403b9b62 0x2b4073403d9b52))) (q (q (w 0x2e5c10883f280e3 0x1ce0a387031182 0x230402f81890095 0x845a182e10ca6) (w 0x144c1ab4075800e 0x78402c893305de 0xa7423f81670066 0x1cc65d88511a7e)) (q (w 0x2be402380f519f6 0x71449f80770496 0x51c38188c1172e 0x842ea8001015a) (w 0x23e125866080f3 0x175204fc5d50be2 0x2ee0038075011e 0x78420f86f11e65))))) (q (q (q (q (w 0x90c040809b19f2 0x50c04f80bb1c8a 0x401e80ad023e 0x116204fc075000e) (w 0x91c59d80810252 0x4056893f190a 0x4a415881b08177 0x2040798e590552)) (q (w 0x2b443e8e171c8a 0x33d2060c5d50002 0x30e092881b01e6 0x241c69a89d90171) (w 0x2e614880b3019e 0xdc3788a510b71 0x2e450e80f90092 0x30406181f90482))) (q (q (w 0x408180bb0296 0xde03c80210baa 0x334124814b0171 0xa3c70b865101e6) (w 0x405680370b6a 0x32243a740378042 0x27c01b86f10d62 0x4003803d0baa)) (q (w 0x28fc6af400780ea 0x1e74f8007006f 0xce381803300e1 0x1263f682650c1d) (w 0x116c7bf8e07106d 0xe143048d5f07f2 0x1a2203acb43084e 0x175403a80498092)))) (q (q (q (w 0x2043fc878480eb 0x10cc23082450162 0x116c25e87d305d6 0x109c1c2860907f2) (w 0x1d409081250092 0x2b45a18d5f147e 0x1ca01ec03d0baa 0x1260a38071127e)) (q (w 0x1c66af8f7f14b2 0x107c02581910fdd 0x1240198f8d03e2 0x1cc0a38703038a) (w 0x1f3c3c487ed0e22 0x12452a403380e2 0x3a7c01e80331692 0x1e00380210002))) (q (q (w 0x9c07780ed1dcd 0xa7467d403390e2 0xf60e081c50312 0x12609f8a531bad) (w 0x840038001007a 0x33ec23f8262807b 0x2e5c0e081c50326 0x401e804900ee)) (q (w 0x36ca01ec021000e 0xfe43854049801a 0xe7c0438031040e 0x1d94341872b0f6e) (w 0xe343d386d90ef6 0x10fc024803d12d2 0x1c0198e9f0002 0xd434440318042)))))) (q (q (q (q (q (w 0xf61c78c2c806b 0xc43d48035001a 0x1c01080010066 0x1cc4129860e801b) (w 0x15a2018c76b0d12 0x7941298ba111d2 0x1e9c3b286830e56 0x29540188049071a)) (q (w 0x40038e9f001a 0xdc1f540078042 0x292003c001000e 0xd421687f90102) (w 0x932006c7cf0ed6 0xfec2de842f0bbe 0x17d44b3838d0726 0x10fc5a88435070a))) (q (q (w 0x375a006c00d1ad2 0x92c0b1860f029e 0xf4c6d485a308be 0x6b40ed8e9f001a) (w 0x3600380210002 0x168c548821d1495 0xec01e81cf0396 0x405683d31b52)) (q (w 0xc60068a55000e 0x1fc6be84990f7d 0x13043db8265040e 0x1ea40a38db51de2) (w 0x434180210eca 0x94c0058aca8067 0x39b41cf80330e56 0x1e9c3d487650d06)))) (q (q (q (w 0x73c01880210002 0x3452a8d5f0396 0xe3401a400b800e 0x24fc3f18c848067) (w 0xcc2ea808f028e 0xc401080010016 0x674f800d14aa 0x2e04d889119f1)) (q (w 0x237c10887610ce1 0x24fc64281630016 0x2b402f81471412 0x41708023000e) (w 0x3a540ef400b8042 0x348c14e80e9140a 0x3b40128ed1038e 0x338c77980ef01d6))) (q (q (w 0x2c52a88710eea 0x1c00082f91686 0x198449540018042 0x12842be4007874e) (w 0x1b6a005c7a90f6e 0x241c214801506ca 0x1b5a006c0b3019a 0x8bc7144021873e)) (q (w 0x96125871a8047 0x1162018c48b060d 0x2ec44124033952e 0xde6778348806b) (w 0x1bea008ccef0021 0x33bc57b403d99de 0x17e6778b2a8093 0x2e02038ccef15c5))))) (q (q (q (q (w 0x33bc70b407399de 0x1de6778dca80eb 0x399a03cccef0281 0x33bc0d7407f99de) (w 0x236677808c811f 0x2fb204fccef07c5 0x33bc31840a599de 0x2e6677869c815b)) (q (w 0x3c7205dccef0ca9 0x33bc42240c199de 0x316677896a8187 0x105a068ccef0255) (w 0x33bc39640e799de 0x3f6677873c81d3 0x12081ccef03d9 0x25c4238400599de))) (q (q (w 0x49e5d28476823b 0x9428c4129883e 0x1dac1588f2f08ce 0xe641cb40259222) (w 0xe9c2fa81e1079a 0x92c095c08708b2 0xdf402f80e90d12 0x2444012853b09f2)) (q (w 0x1cc474f878901c6 0x38b46c5402587a6 0x4ac398893314aa 0xdc344841f06b2) (w 0xeec02f87bd0cc6 0x1464291824b07a6 0xbdc3f382bb0f12 0x14ec27c837d0916)))) (q (q (q (w 0x1c40ce810e826b 0x1f3c3c4813508ca 0x14ec1fc874f05ee 0xa1438d876a821f) (w 0x148c1e9812b0d12 0xbdc12587310576 0xbb426241358562 0x4d42338c7505ce)) (q (w 0xa4417b824b0432 0x167a09ac291021e 0xa4409a813f8c6a 0x1e417941358576) (w 0x116203cc12504da 0x1dec19383251492 0xb841c687868283 0xb2c53f41418282))) (q (q (w 0x53625f849c8293 0x392069c0d30a9d 0x1e540fe862900b6 0x1d8c240811106f6) (w 0x2db460a832f06da 0xb5c6df405b80c2 0x58e0d180ac81cb 0x34f444f83ff1b25)) (q (w 0x1d620bbc251070a 0x13fc01b401b8036 0x302416a803682fb 0x33fc35e852708d2) (w 0x363a01bc2130432 0x21c2674181895e 0x1a1c3b4872f12ee 0x138c5e4874c831b))))))))) (q (q (q (q (q (q (q (q (w 0x9dc28c87df097a 0x1da423587bb031a 0x1c3c0c087d91e22 0xc5c6c8418d8032) (w 0x19041d2815d01b6 0x1f640c6846b097a 0x6043ec841b0302 0x315c0c587f282bb)) (q (w 0x274c4e5813d1c9e 0x60608f8121038a 0xbc406f837f01b9 0x1d120c6c11f0242) (w 0x73c6af418f81ea 0x354c6af41918032 0x32bc22841918322 0x50e23382770286))) (q (q (w 0x14620c9cf111abd 0xf20d1c5c70dee 0x36c1f483bb074a 0xaec333871f19e6) (w 0xf60c881a302be 0x18d206dc4bf0cc5 0xf638f80db007a 0x1e38d80070e49)) (q (w 0x9dc6848e9f1216 0x11fc0c881930496 0xac406d803d1442 0xe5c0f083bb0a76) (w 0x1c920afc71f076a 0x2af20d1c76f1d0e 0x68c757869304a6 0x3a7c00384350c3a)))) (q (q (q (w 0x2d0c22a811f0242 0x202c33c87b2800f 0x53c74f808100f6 0x29545a18007048e) (w 0x14642f084550382 0x11fc15881e102be 0x288429d83970916 0xf4c0c983bb076a)) (q (w 0x3f432380db083e 0x644679803d0092 0x1e38f82bb0cce 0x16ac42689a51eb9) (w 0x397439d8713046e 0x7841cb407b9016 0x16941e682350732 0x26940f2415f91a2))) (q (q (w 0x3a7c0af80870d1e 0x170c5ea8827035a 0x2d0c03d8c9f13c2 0x327a03dce9f083e) (w 0xac421385c302de 0x10423f88710a86 0x9dc03d8a551a12 0xfa41ae85190496)) (q (w 0x12407e8647000e 0x199c06d803d08ea 0x1c7c15d83d319e6 0x394a003c1930322) (w 0x1dd45b3403d87a6 0x10f40ae80070326 0x1c0c98775007a 0x1a62020c15d0322))))) (q (q (q (q (w 0xf402087790672 0x64400381930eea 0x1c6ac403d82ba 0x155c5f986348083) (w 0x1ff2024c06103f6 0x12203dc00f0cb2 0x154c3a74049891e 0x3844ae88a50b22)) (q (w 0x122c07980ed029e 0x155464a87ff14aa 0x1f419b8d5f097a 0x137418b83e90822) (w 0x123c02083d30a4a 0x33cc0a1804905e2 0x1c01e82770322 0xf608f81210326))) (q (q (w 0xf601e846b1abd 0x1a043c482b30f45 0x295403d814e8093 0x1ff45e4896280f7) (w 0x365c52a814f00f6 0x3a7c025804909f6 0x14ac18d816509ee 0x57408f8277168e)) (q (w 0xf400381930322 0x1ee44e84588093 0x2a0a03ec2b31d3d 0xe1453682c10332) (w 0x1a2c33a867f0d26 0x28a426e815300fa 0x19040a083ff1d3e 0x1c01e80490eea)))) (q (q (q (w 0x57402081910326 0xf402a8688807b 0x64c00380490eea 0xe5427340078322) (w 0x1dac47587e9174a 0x54c37187e10fde 0x63a01ec1410eea 0x1f240464041808e)) (q (w 0x202a024c38709ca 0x1ecc3ec80010962 0x17400d8c3080ab 0x2794212401b85ee) (w 0x9c0d9856480fb 0x2b2070c05d0096 0x259408e800101d6 0x1e6425e40238046))) (q (q (w 0x38408189130046 0x1f4025802701c6 0x17405b805d03a2 0x1cc24f40239abe) (w 0x220c074863506ba 0x1bb436185190a7a 0x26e456d40278576 0x1f61c7801a80e7)) (q (w 0x2d0c0fd8e4314a9 0x2de00080230096 0x1e1200fc023003d 0x7ec00a8175073e) (w 0x1e3c117812d03c2 0x91c12280090f02 0x2dc17080651d8a 0x26025801f12a6)))))) (q (q (q (q (q (w 0x1e14223892f15c1 0x541d1834d0842 0x2f3c64085d31bd6 0x26c040895305c2) (w 0x7c5f58635025a 0x2dc00482410096 0x90400f804b1a4e 0xd543c940e18012)) (q (w 0x335c1d1834d073e 0x2f3c64085d31bd6 0x2cc06789071122 0x2dc170812d01c2) (w 0x26c025801f12a6 0xf2c00d40e18012 0x32044d985d30182 0x339c06782a31956))) (q (q (w 0x20400f8953016e 0xbcc01180090136 0x3a607082430096 0x1e4c2108cf10f09) (w 0x32042e98cd31b36 0x20400f89531892 0xbcc00480950136 0x2dc02584f70652)) (q (w 0x3a4070824303c2 0x61c060807c8013 0xb8407082430012 0x32004c01f0096) (w 0x216c0308ae1123a 0x8fc0788891120e 0x2417080810136 0x39d203ec04b019e)))) (q (q (q (w 0x241c00a800d06ca 0xd3402580cd019e 0x38dc170400d85c2 0x244f2895a816f) (w 0x17fc2f480b681c3 0x2de17083650852 0x247c37a84030ba1 0x1a4435c80e10106)) (q (w 0x2cc05b87f50dde 0x3400b834d018e 0x33c21f832919ae 0x244f282e10096) (w 0x1ae40708028816f 0xd841b283670d22 0x262408683f7085e 0x17bc2c289cd0bf6))) (q (q (w 0x2dc57085f70be6 0x31c059824b073e 0x33c21f832919ae 0x244f282e10096) (w 0xdc419a40298282 0x56c03681390b2a 0x273405184470882 0x17dc2f98585109a)) (q (w 0x8c5a182f9155a 0x1084170834d087e 0xf743e7406d8282 0x28e00489e50d0e) (w 0x20cc16783510dcd 0x1f7424584790c56 0x71c03c8edb02d6 0xb1c16187df014a))))) (q (q (q (q (w 0xb841c4829f057e 0x11c004824b19ce 0x1b7c011804b028a 0x1e60a087d70842) (w 0x16542b383690705 0x111c22081570272 0x1e42e185e3104e 0x1084051806d0106)) (q (w 0x1f4435786870fae 0x3400b80290dbe 0x2d0c17c832919ae 0x33c00489e50496) (w 0x10fc011804b018e 0x360a082e1069a 0x1f400681fb02a9 0x2d0c52a804b0046))) (q (q (w 0x22ac3f2400d8046 0x20243ea86b706ca 0x26c02383190202 0x12c06380b305c2) (w 0x33c00085d2802f 0x20c2014c04b019a 0x26c02380170202 0x2794025801f0052)) (q (w 0x1c5a00bc00d0012 0x22441d481550296 0x5c0fd8061022a 0x3340678b43001a) (w 0x37ea006c0230096 0x8740b58545080e 0xb8405281c705b2 0x1f143e184210096)))) (q (q (q (w 0xc6408083a90f9a 0x1eec0238145001e 0x3438688951902 0x2d0c05980cf019a) (w 0x3600480230096 0xc04d86510349 0x34004804b0046 0x5e59e88948007)) (q (w 0xc0258065013a 0xa60118b430e1a 0x26411e8e4f055d 0x1e04006804b0052) (w 0x245a1870d0006 0x320400b40298046 0x1c340018029008a 0x5e011804b1686))) (q (q (w 0x1145bb800d055d 0xc02587810052 0x1b60118b430e1a 0xa403681bd002d) (w 0x5e0118b430e1a 0x61c00187530811 0xd9444940298096 0x174c210834d0dc2)) (q (w 0x5ac00b82e1002a 0xe3c25e801a802b 0x1944008816705c2 0x54004800d0096) (w 0x5ec00181b90002 0xa40258189030e 0x24328804a8023 0x12c00880a5001a))))))) (q (q (q (q (q (q (w 0x209c46340118012 0x204167833b0c9e 0x339c17083cb08ae 0x24125804b0046) (w 0x5600b83df001a 0x1d2008c011003d 0x5416e879f04ee 0x400785d31172)) (q (w 0x19dc370822f0f26 0x304032801b16ee 0x279415782ab03f2 0x12c008865d0012) (w 0x3e00f8003001a 0x8fc11d80030645 0x340258009001e 0x8c5524003803e))) (q (q (w 0x106423e40038006 0x232004c003073e 0x9a410187db00ce 0x23ba006c0070a92) (w 0x21c108844106d6 0x1a2420f852708aa 0x18bc38a82131bae 0x3e0038e9f0e62)) (q (w 0x2346208e970fd1 0x343f2834d001e 0x15a007c0071d3e 0x11ec2f487e706ca) (w 0x4a2008c0031d3e 0x84410c81231d36 0x1f9c10986390a4e 0x23475189ae802b)))) (q (q (q (w 0xd944eb8011002a 0x1c00787e7089e 0x17a460b400f8006 0x114a008c00308f6) (w 0x1f9c008834b0792 0x5600184351146 0x13c016829302f1 0xf241e383a707ee)) (q (w 0x50422785fb069e 0x37ec0cb83830006 0x1f9c1b281ad08ee 0x11ec2f4844f13ae) (w 0x5402b40178006 0xd942f48017083e 0x5600187e708f6 0xc3f281490fd9))) (q (q (w 0x31f42a28034802f 0x7845c583031a2a 0x1ac44e5853f0a5a 0x6e40e8da90e32) (w 0x1f1c6c486111761 0x17340b5838f06f2 0x20743f6842d0036 0x3a7c39880150092)) (q (w 0x2a4358401b8006 0x3054372816b0e32 0x11c02280f701de 0xf4c024881d0036) (w 0x3a7c39880151b52 0x184476d80348037 0x24c0e780af017a 0x1f1c22a86230972))))) (q (q (q (q (w 0x29fc22080fb1396 0x1c6430e85cd0d62 0x5fc40e8435085a 0x1dac1e9816b0312) (w 0xc6d487ed0f12 0x5c2cb87c6803f 0x110200bc36d067a 0xe3c30e87c7154e)) (q (w 0x121c00f81b9086a 0xc3f2834d002e 0xc3c1b98c34802f 0x1104098850d0a2e) (w 0x113c21a88e50c3a 0x1f1a00fc0030282 0x7c01a84950772 0x1f941a680170916))) (q (q (w 0x6c20f826902a2 0x1fb447583d7002a 0x1b8c3b583d3001e 0x3a7c1c687310fc2) (w 0x7845f5874e802b 0x8403580b30fce 0xebc1d8865708fa 0xcc044808b15be)) (q (w 0x11ec1a689890bd2 0xe7c00087e5089e 0x1cc437187e1002a 0x560018e9f071a) (w 0x17d46eb8ae1000d 0x8dc30f85ad08aa 0x94c3f28c87069a 0x1cc434480870ed6)))) (q (q (q (w 0x1b4a00bc0031d3e 0x94c2ba401b8006 0xb0427c87ee803f 0x38cc245871b0562) (w 0x7c11b8307025e 0x115422f87e90036 0x5c00080071bae 0x1a24129808707b2)) (q (w 0x1cc43b586e30fc2 0x36a474f8a5507a6 0x50400180150032 0x117c57e8830802f) (w 0x36a422a838b12aa 0xc74f83dd0cf6 0x5c1ee867f05f6 0x5452a80191b52))) (q (q (w 0x560018e9f07a6 0x1ec400bc10b19ad 0x135c0f484210e92 0x419487af0e3a) (w 0xc74f872b073e 0x7e06380ac8037 0xac471082b90e92 0x227c4ba80238f72)) (q (w 0x6c33480298f72 0x14ac26e824b050e 0x643d487650a46 0xa43b240358006) (w 0xa600180070f52 0x18dc03884650c69 0x5b43a48ca70d56 0x147401481590d86)))))) (q (q (q (q (q (w 0x1ea43b2877d0496 0x157a014c0071cda 0xa429e87b90046 0xd400c87a90eca) (w 0xa6001862f000e 0x8c025c0030e35 0xe443d94023800e 0x8c297803f09d6)) (q (w 0xa426e85270496 0x1eac003862f1cda 0x6439587a90eca 0x21fa011c1410f6e) (w 0x220c6968d4b0342 0xa6000832901aa 0xd8c0f581370ad9 0x120c3d886c51072))) (q (q (w 0x28dc32b835f005e 0x187401487b9113e 0x20f422784351312 0x1eac143827f0a3a) (w 0xec00c872b0db2 0x11543d483db0f6e 0x1ebc1948e9f073e 0xa600181410002)) (q (w 0xa429384dd0035 0xf543db80350046 0xec3d4801907b6 0x5674f83d3002a) (w 0xab200dc0030cc1 0xc03d4015802a 0xac405982308047 0xa60fd853719ea)))) (q (q (q (w 0x1162017c8310f85 0x170c79b40358006 0xee00184270a6a 0xb4298863b0d75) (w 0x204435b8563017e 0x1bac51b84010d52 0xe7c23e83f90fe2 0x17ac57586010852)) (q (w 0x202422c87d506ca 0x35840a080030f86 0x1804214839f009a 0x1f0c3f2836508b2) (w 0xb600188090faa 0x1f9401680091559 0x1f543e184590bea 0x2600188090f5e))) (q (q (w 0x109a016c07301cd 0xc227403f8006 0x13e00187a0809b 0x2c3a02bc1470ea5) (w 0xc1c240658006 0x1b6001865880d7 0x290a039c003074d 0xc1de40758006)) (q (w 0x1ee001842a80f3 0x10d203ec0030859 0xc23e40898006 0x24e0a085ce8117) (w 0x158a04cc1410bb5 0xc258409b8282 0x28e00184d4813b 0x179a052c00314d9))))) (q (q (q (q (w 0xc36440a98006 0x2f6001855c816f 0x19e205fc0031721 0xc36a40c18006) (w 0x35600186f0819f 0x1c72070c0030c2d 0xc0b440e78006 0x3b6001857c81d3)) (q (w 0x412078c1410d51 0xc3cb40fd8006 0xce00180328203 0x17e2081c0030ff1) (w 0xc00541058006 0x42e00184c48017 0x2892086c0030255 0xc0bb411d8006))) (q (q (w 0x35e00180d6823f 0x152084c0030211 0xc01040558006 0x861fc806a8007) (w 0x1ca091c2650035 0x32a2094c07b044e 0x4006412b80ba 0xe61278038801b)) (q (w 0x2ea2097c45517cd 0x3022098cc39034e 0x129c1e8826d150e 0x3a5c00386ff026f) (w 0x5060a38db48273 0x12141e988550385 0x62c3dc809d1362 0x50419488110fbe)))) (q (q (q (w 0x1e8c2aa8e97011e 0x1f3403b8deb0272 0x23e3d185551d2e 0x23c13682770dfd) (w 0x137412b408f9d2e 0x62c09e81108273 0x73c4e981c51396 0xe343be8110827b)) (q (w 0xd3452480348283 0x4440a087888287 0x66c0d082aa8223 0xbac03880b08283) (w 0x19e696806680e3 0x91a032c3f900c9 0x83c14f40b19a86 0x116a0a4c4ef04ba))) (q (q (w 0x48c3f6414b8a5e 0x29626e80a4829f 0x54e10e821104cd 0x13d20aac5cd00f9) (w 0x147a0abc26d0876 0x55c0b686511a2e 0x55e361876d0a86 0xbc1a680a10035)) (q (w 0x1f3c58687a90002 0x3c7c3de80350bea 0x6e78f805d0ed6 0x1ea41a68001005d) (w 0x1f3c1cf80330f7a 0x2c3400d8731010e 0x55a00dcf1f0f7a 0x18d2017c53d0576)))))))) (q (q (q (q (q (w 0xac405f8637021e 0x1b0c01f804b0b86 0x1bb429e82bb0496 0x1c1e984a718ea) (w 0x36a400d805d0ed6 0x101404c40339e3e 0x98412e801d0ade 0xfc02585c30cb6)) (q (w 0x65401987ef0572 0x174253876b18ea 0xf643f086e307a6 0x1c3e78b0d0f7a) (w 0x3c7c3a78da90036 0xaec4448134803b 0x20a46af40338a7a 0x1fbc32186b10133))) (q (q (w 0x543358c750066 0x1ef41e9874f003a 0x6c0038f1f0f9e 0x383427c401d9b52) (w 0x92c02540339e5e 0x34d406384f3068e 0x31d467a80330fde 0x17425381fb0ed6)) (q (w 0x6c0038f1f07a6 0xce00e82911b52 0x52017c02f02b1 0x30a050c3d30cd6) (w 0x1cc0f0809f01d6 0x31d400a86950496 0xcc39880870142 0x2c346d48007003a)))) (q (q (q (w 0x6e78f87bd0036 0x760c48c1306ed 0x203a019c2b9009d 0x2e8c04e8c6f00ea) (w 0x2e00580e0809f 0x1ea403ac09d0fc9 0x99403287cc813f 0x1eec3b3806d00d6)) (q (w 0x1e9a032c7cb0f7a 0x6c050cba1155a 0xd42fa804e817f 0x1ea2027c03f0b86) (w 0x2e8c637804f0016 0x19400080350bea 0x1f7a005c01b00ba 0x1da426f80d701da))) (q (q (w 0x2c49487cf0fba 0x193c00d805d00ca 0x27439b400b807e 0x2fa027c72b0e5e) (w 0x3a7c000804f010e 0xd42fa801b0016 0x19608e86128017 0x1746ba812319cd)) (q (w 0x1740a7876a817f 0xcfc24e40bf817e 0x1cfa061c26909b6 0x35e05f81231966) (w 0x1c1435f897b1211 0x1ac41283f90f22 0x6c3ee877700da 0x297449c40e18016))))) (q (q (q (w 0x1cbc03684010e82 0x3b6125825b12d2 0x1c945f2812b0979 0x1e6104820b00f2) (w 0x192c03c814b09d9 0x1ec22a83b30126 0x193c2ad80ed0152 0xd401f8373113a)) (q (w 0x3a7c005801b00d6 0x1e606b80e1017e 0x21c01a80b50251 0x1e43f6873104b6) (w 0x2fc74f800b0036 0x1e616d80ac8017 0x2c663407b82c6 0x4dc005c00b0d06))) (w 0x2b6751800a8153 0x18d45f58f070039 0x760fb851f09a2 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1892467),(1,522480784801194034),(2,8892371074009718390919),(3,16711491698),(4,128658296430694),(5,2031768),(6,1121525515335155887),(7,5050854839441391964379266050383951),(8,58829979639878),(10,12886392921),(11,8670987630975827435635),(12,1425561),(13,1245273),(14,9187514479438137254002),(15,6936818041063652696178),(16,14831853656),(17,353),(18,626472924034046575754586505312),(19,76473745605108581929427058),(20,8458346693065245050021560651055195),(22,139104396075234),(23,9335174016364054904946),(24,202326045237352),(25,562985691509088281),(26,428),(27,75264524520495183425871986),(28,1139542659670909042),(29,2398346977999168159767),(30,5111781310923889613346499197870176),(31,413),(32,71031550081329410503426162),(36,1058470169796796530),(37,4362567736),(38,416),(39,8486321992266400063542),(40,9334759629665683824691),(41,842266599142613106),(42,1080927140004429911),(43,1040432130981781618),(45,581900129525228999384742543474),(46,1581239),(47,1121515617918664857),(48,124257364795506),(50,23689961528),(51,1080993118353219757),(52,8892371094353166794928),(53,6510313560),(54,68725987041368),(56,9335137978771412787357),(57,30790016974870),(58,69517477811373728655401039),(59,828762948294213779),(60,56523739206624817309761650),(61,68613440133636077340803186),(62,432),(63,98967590625448),(68,420),(69,481935743771099215),(70,98967590600818),(71,76171514199767060458102908),(73,222657816199244),(75,6863013050369298194547),(76,136902150955104),(77,1751918947952836614),(78,4243215057748501389391),(79,8486020240646207111255),(80,12618608837559453409302),(81,517972787932479526),(82,1103450634692812860),(84,100617461891186),(85,75263491412736369298186390),(86,132506654711960),(88,100617462005910),(91,105559626580056),(92,102816418226315),(93,76473745654670719161221198),(94,175929444278332),(96,463919145969901590),(97,1099007517265813618),(98,6899906538517992513686),(101,76471716269595242729095282),(103,138548934877272),(104,626464158805286995980201558130),(105,75264671999860084890083478),(106,10469777496),(108,1139535513248047272),(109,1139547610090774642),(111,5111711971772808855189187672096916),(113,16980123835),(114,842272646657949843),(115,63779392569394),(116,8634112118189758013490),(120,1747451637511463003),(126,9298275986130812846167),(128,57181517643814),(129,517963990832963606),(130,7748434218219788238904),(131,9298276030114096889970),(132,96723216019024289165705312),(133,864793393506287672),(134,626472919716927443170583044121),(135,626472924144790091141651251296),(136,94018043199622),(137,873796743799586950),(138,124804368777350),(139,869297544567718041),(140,873791246241448070),(141,873793445264703622),(142,29058670648),(143,1135039063196893226),(147,896344759624742097188811440202),(151,13208918187306155597927),(152,1085474175374975149),(153,9335174024613009457266),(155,136901480063090),(156,124252666609747),(157,1121496924274450528),(158,596758130485580575418757619854),(159,73753109108649057020461170),(160,102816216883354),(161,56630687948874),(164,921124107869225121421246079001),(166,134155586969714),(168,1058472368484507787),(169,115461137539186),(170,321),(171,626472924513679936069746098290),(176,8892384588107202551977),(182,5132066197616287397210596090118258),(184,16980582593),(185,1117024662070820966),(190,9187582042779671871669),(192,3935238126481917125329971018055794),(193,108208048433037489553850406),(198,5111674833571630244241344797294740),(206,85768349900827),(218,1085466478055350440),(241,1062978720179241074),(249,100617462112370),(251,102816485367922),(253,102816619585650),(254,100617327632498),(255,102816350888050),(256,837769598330101906),(257,1121525515335147634),(259,623996737665277798685069656120),(265,136905640812658),(272,626472924513765528651854938264),(276,138550948626528),(295,139104664068210),(308,129208120270962),(311,8523413677836462317741),(312,8486344547104082747565),(313,12618009843414642122777),(320,869290946692645017),(330,1414163272303001642),(336,9003006506854553919602),(338,193520556802136),(349,139104933027954),(354,6863017558368784269427),(391,1711436585663037500),(393,1711436585662906428),(395,136905641074802),(404,15436898419),(405,9002443503568106971187),(419,864776898751496253),(437,9002812801486598889555),(444,129207784546474),(451,124257364779122),(469,127005338452103),(496,824258247879999602),(522,6789122481387425939603),(529,132506654728361),(530,1085473625417834649),(535,24831221861),(537,139102986379445),(567,124257498996850),(583,101167351881842),(590,134155586928754),(598,100617461899411),(620,1139547610090455154),(626,1058470169796796589),(642,138555109695602),(643,132502896615563),(644,1135043461982617780),(652,1139547610493157490),(655,1121511768487010418),(666,32989308665882),(667,8670816494190054449266),(670,1139547609419415666),(672,9187564028380759531673),(676,9335174026812368273522),(679,1121496924475826326),(684,55011880861217100745367617),(704,129204697268392),(705,12987642871347533324375),(713,9187564043223696793773),(723,9003029023752843591794),(727,1058472919582482546),(729,3383611),(731,138551351525472),(735,139104396075184),(742,3547457),(744,247615514018881117781284241414),(746,1499200),(747,3579082731499056414794),(750,702641815480746012),(762,3514711),(765,3416411),(768,3514715),(770,6863017558368448749683),(782,3449191),(784,138554572243041),(787,3383659),(791,1121515066619011186),(794,15705358563),(795,9335174026808475754610),(799,107214867447922),(801,563012631691485213),(814,842273747041992818),(818,1139547610090717298),(819,16376160370),(847,9187518983037966016687),(851,1116998272918601785),(858,70729244699794435790561327),(862,115461405974642),(865,134155587002482),(866,13651644583309428244530),(872,864771402066083904),(877,80273610948686),(878,1116991675178483801),(880,80273610948698),(882,80273610948704),(884,9298280536462033125488),(886,1139547609687761010),(899,1139531664151781490),(900,1053968764360220768),(912,8670811988390866919538),(930,581890458266250536891381235826),(953,9335151504415446753448),(965,103366643826845),(1038,136351924822074),(1054,1121498023584800846),(1070,11879702701),(1071,828762948495417479),(1076,16107651130),(1078,131954281029696),(1089,139104596893867),(1101,9187564032778806100141),(1103,138544975421518),(1108,3383643),(1111,3416379),(1116,1134987379708313724),(1117,837749804301860922),(1120,1040432131049119914),(1127,3449175),(1138,3416445),(1141,1116998272918749241),(1142,1085496717980590253),(1183,15503745190),(1195,132505715417264),(1196,3481969),(1198,16912711773),(1200,16174678121),(1215,9298280541962477576307),(1217,14564352151),(1220,3416435),(1223,108205650081569638345097286),(1225,55617229250801190030196882),(1227,8486322025807008301209),(1237,129207784136843),(1251,139102986346675),(1252,139102986403957),(1255,139104060407989),(1258,1121523862846480534),(1259,3416427),(1272,14020088508102268911676),(1275,131954281717937),(1281,1139531664017686696),(1292,869297544030929050),(1310,109412398870107956041179215),(1311,136905372786864),(1322,1425454),(1330,100616656593031),(1337,1121530462130856089),(1341,8486322025807343861928),(1348,1040455771018903687),(1360,129758144512075),(1366,103371643597287042329468950),(1381,12618009843415447429145),(1400,1040432130579177622),(1401,8486524694388450672815),(1407,12618036865563303231567),(1411,1058452027854921882),(1414,1245208),(1420,1139544862318362829),(1430,1121502421899804825),(1442,1139539913106366621),(1465,921139219441970303187357958226),(1478,132504104575136),(1495,56825417187140972429074572),(1498,1139547609687883957),(1506,8633913992795529773222),(1508,8389140539),(1509,12765561280206010277917),(1525,1058448728716075162),(1536,130303873360038),(1539,1085463729074946190),(1540,14564352146),(1546,129207784259722),(1550,1085468127255666827),(1557,136351656443969),(1564,132506990272685),(1574,1966176),(1587,788217906056077447),(1594,98967590600800),(1597,828750302903738515),(1598,562985691509047338),(1617,136352328237152),(1625,53330676473881),(1639,111829881547431942942285874),(1648,824256600088977543),(1651,1572928),(1654,8892204438074592379026),(1657,14564303000),(1662,1085468127255675049),(1670,129758144512204),(1676,873804443132747949),(1682,16912449633),(1684,139104395583661),(1694,16106922074),(1701,8486335539904828006570),(1704,15435874383),(1707,737359),(1711,240),(1716,794714),(1744,136902151151773),(1749,13208337187767973437478),(1767,896306371543924372040243961903),(1805,869297544769167533),(1841,824254950418882710),(1846,98967590600782),(1847,7181434955),(1861,1058470169058599051),(1865,1121530463808970936),(1867,132506923163821),(1871,86),(1873,136905372786861),(1877,851279846114009238),(1886,9335137971074227364009),(1888,106114684625049),(1891,1121496924475957398),(1904,824258249557745814),(1905,1139544862318485597),(1920,1058448728514699406),(1921,139100771664029),(1932,833266547921461338),(1936,1121530462466408600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f9205ac11d0bed 0x4b422a838d0202 0x2ab404080b113aa 0x3a7c00580350bea) (w 0x271c12240bf8036 0x1ac04087b907f2 0x1e9c3d4810300da 0x2c1368e9f017e)) (q (w 0x28205fc01b0002 0x2fc74f804f010e 0x400d80350bea 0x355c04e8d508143) (w 0x13a05fce9f0036 0x2d1403f8acb1d8e 0xc3d881e1182a 0xac5b981490842))) (q (q (w 0x24c355809b0c96 0xfec1fe840101e2 0x20c04283f9113e 0x40c035806d0102) (w 0x1e9c3d487af073e 0x3a7c05f86d90eca 0x17d42e18989085e 0x6c01a803f009a)) (q (w 0x4194800b0a16 0x9bc52a40038142 0x175a015cdcf083e 0x54c219839907f2) (w 0x119467980d080ff 0x1fc28c853d1e42 0x2c10981250036 0xd9438386b880ff)))) (q (q (q (w 0x1ac03f83f90802 0x1fe00582030036 0x1cc4040c2530219 0xc00d807f0ed6) (w 0x32cc3a0407f8016 0x20e00d806d19ce 0x94c1e6832b00e5 0x17d43b58731010e)) (q (w 0x1fc0414085806a 0x84c0548007010a 0x6c0018e9f0016 0x1cac040889e80ff) (w 0x214035807f0eca 0x2a41098e9f0036 0x1cba03fc00b0006 0x1fc3b487cf1966))) (q (q (w 0x19203fc0030152 0xfe479082a50496 0x2c00d82bb0dda 0x1ad44608a5480cb) (w 0x1d3c08782ed0342 0xfe4790815704d2 0xaec37681331106 0xc4a040c00b000e)) (q (w 0x3432041c3f10272 0x30c1a184550062 0x2a22018c269093a 0x61414a805b03c2) (w 0xc3c24581e302d6 0x20c4ae803109ba 0x16cc45488e512b2 0x2f42e185c50b92))))) (q (q (q (q (w 0xd7c3a787e90572 0x16bc030826f1d46 0x28f2018c7ef04d2 0x2f42e186270056) (w 0x1ea2015c74f0572 0xaec110405b80ca 0xe2c37440838016 0x1b42ea800b00ca)) (q (w 0x16c3dc40658036 0x175400d806d00ca 0x28f420f806080b7 0x1f9c05687e90056) (w 0x1fbc026803113ae 0x175402d87a90102 0xae0058007011a 0x1e2a018c06d0c41))) (q (q (w 0x1d3c158834703c2 0x94c019804b00e6 0x1dac39887ef010e 0xa2405680830062) (w 0x23474f801b0056 0x2c001800700fe 0x1f3c0568d3c8057 0x1c03f808d0056)) (q (w 0x1bb2015c0030016 0xc6005801b0042 0x35a400d806d1a49 0xc604680310067) (w 0xc0058007026e 0x18d431b810a8097 0x9c36181570496 0x2c00382bb0dda)))) (q (q (q (w 0xb6c4ae405b8f12 0x2f243a780290a6e 0xa63e787ef009a 0xa43f38e6f0285) (w 0x1ea40038137011a 0x1dac02d87bd0fca 0x1c09b808d0096 0xa601580030016)) (q (w 0x84c3338b19006d 0x156469e4037976a 0xfe4383803710da 0xde005801b00d6) (w 0x1ee4025c0870181 0x16e74f88110e82 0xd3412980b504e5 0x1b43d387d50e5e))) (q (q (w 0x6c01b8ce700b6 0xc01580291d3e 0xdc04287ce806f 0xc74f801b0426) (w 0x1c01880290016 0x1cc2001c0030016 0xc63d487e50096 0x3a7c015801b0006)) (q (w 0x5c400540038052 0xae1c6889e8053 0xa600180290065 0x152433280d9021d) (w 0x8a2019c05d01c6 0x47a01bcda10a3e 0x504583816b147e 0xfd43a780b31432)))))) (q (q (q (q (q (w 0x264358895d0c86 0xcc3f78037011a 0xe641cd83a10ba2 0x21c1e783cd069e) (w 0x1cc437187e10f52 0xa42fd88cf0f9e 0x4003804d0112 0x17474f800b0036)) (q (w 0xa4018400b8006 0xc02e8e9f0036 0x3a8c04640038016 0xe0018b0c8017) (w 0x39200dc49b139d 0x9e434f40298192 0x25fc0be8e6c8063 0x2ec2a0805f0a4e))) (q (q (w 0xce001877d107a 0x1d3440e806d0ebd 0x3ec0118582806f 0x6402289ab01f2) (w 0x3f42db8e9f0006 0x2547318581095a 0x419488ed005a 0xc00c80971d3e)) (q (w 0x31f404e87de8047 0x81a025cce71aa2 0x7a402587b70d4e 0x54027802d006e) (w 0x54460a816b1d3e 0xca401180030032 0x27c3e740378002 0x400a803700b7)))) (q (q (q (w 0x36aa011c0231d3e 0x1b404487d50c3a 0x1b6c0c58378806f 0x1f3a032c8ed0066) (w 0xf4c032803700ea 0x4b44ea8a7308aa 0x91c2c08077042e 0x2540478605048a)) (q (w 0x644768279012e 0xca40168e9f0006 0x1d340f4804a806f 0x12e74f8d51013a) (w 0xe7c24b8aa10bad 0x12c3d38033113e 0x3a7c0278329005a 0x54460a816b00b6))) (q (q (w 0xca44768037002a 0x3a7c00180190002 0x25406240238046 0xc00c8017005b) (w 0x644768023002f 0x8e00083290006 0x25473181df1d15 0x44460a40338006)) (q (w 0x398c2c084ad0066 0x19c04b8003012a 0xc00c80010652 0xfe44e4889e8067) (w 0x16c1c5806b01ce 0x7a40b582950562 0x21a40278055182a 0x22bc019801502a2))))) (q (q (q (q (w 0xca40018019009a 0x8e74f80010046 0x6401184e5002d 0x5e00083290006) (w 0x8e00182750c09 0x205c77081e1199d 0x8c74f83db0dba 0x3b82019c0030032)) (q (w 0xfe444f8e6d1406 0xde001806b013a 0xf4c01980d314e5 0x640118e9f006e) (w 0xc04a804d1312 0xd34210898e8067 0xcc3d387d71e32 0x254044861d1d3e))) (q (q (w 0x2ebc2c140338006 0x3f460380ef01ea 0x30e40cf81a9034e 0xc00c85071a52) (w 0xd3426e8182806f 0x78409686c501d2 0xdc13c854f058a 0x2404a8033024a)) (q (w 0xc00c80971d3e 0x1344c4803f0c12 0x400b80890c3a 0xd344b084448013) (w 0x25405840338396 0x12e201bc00318ea 0x4b401b81cb1802 0xd3422080a308aa)))) (q (q (q (w 0x1ea43f387e50e12 0x4044861d0012 0x640118e9f002e 0xb400c40098006) (w 0x4bc25e40238006 0x8c0e5817b0382 0xc00c87c30f8a 0x1e3a016c0890c3a)) (q (w 0x4b4098877d0066 0x8c0e5817b0382 0x64044861d005a 0x5c00080090006) (w 0x1b14028889e8013 0x1344c480d5071a 0x400a804f00d6 0x5e0048e9f002e))) (q (q (w 0x9c2011c1cf02c1 0x2743e7402d8396 0x2474f87a9002a 0x357c00080170fca) (w 0x1740da89968013 0x5e001801903a2 0xce13d84251abd 0xde00180190012)) (q (w 0x240e88ec1002d 0x401b80030032 0x7cc12140019abe 0x4001814704d6) (w 0x9fc1098e928013 0x44200bc0010006 0x299460e8cfd0122 0x2a01bc0031cc6))))))) (q (q (q (q (q (q (w 0x12e0008007002e 0x149422489f71789 0x84c13f8203029a 0x402581250c5e) (w 0x4fa025c0030032 0x18fc01382bb0c6e 0x33b4046404f8002 0x2401b8057127e)) (q (w 0x352028c001028e 0x640288055802a 0x55408440578006 0xc00c805100ae) (w 0xfe4383802a80af 0xae00a800100d6 0xc02b801900a2 0xc00c80511946))) (q (q (w 0x141c63d811a80b7 0x108c046828b000a 0x18fc02b80fb00b6 0xc00c800100a2) (w 0x93c3618544800b 0x357a02bc00108de 0x2541f04005800a 0x15402dc0010006)) (q (w 0x17402d802a80bb 0x16e02d8ca30057 0x73c00a85bf019d 0x6474b8581006e) (w 0x44a02ec05b0006 0x41c60081fd028a 0x141c6948c390a0a 0x1960008037011a)))) (q (q (q (w 0x6469480230119 0x16c000805d0006 0x18d40328015019e 0x14001801900ba) (w 0xdc084402380b6 0x17343f78d29011a 0x1d3c358807d0c86 0x6400080230f9e)) (q (w 0x462011c05b0006 0x11c02280f7082a 0x73c75e863f0302 0x4694808d006e) (w 0xde00180fb0032 0x1bc06e818d0085 0x11c02280f50232 0x3a5c2c0813d05e2))) (q (q (w 0x37a021c00301f6 0x80403180590782 0x1942d381070a12 0xdc28280430c6a) (w 0x402d802301f6 0x357c00280030032 0xc00c8033000b 0x2345c68d5e8047)) (q (w 0x6414080010046 0x16001800501fe 0x14003800b0096 0x6a005cd5f0002) (w 0x5402f86350042 0xc09b862f00ae 0x1415d86670016 0x21746a5401b8002))))) (q (q (q (q (w 0x234441802704f2 0x6415d86670036 0x400280070006 0x190c45c401b8016) (w 0x123c2ee88bb0dc2 0x4001827910be 0x8400a806a8043 0xac046850712ba)) (q (w 0x40018019000e 0x292010c0050036 0x1b8445c849d0572 0x123c05586d11176) (w 0x413c809510be 0x226a011c00301f6 0x8c31f85a7062e 0x3a5c0e586350042))) (q (q (w 0x2c00180190a0e 0x1c015808d0036 0x6e6af8001000a 0xdac31a8ee31795) (w 0x1fbc0f082bb09b2 0x67415b86430a6a 0x1f3c3b580010d62 0x3a7c01a86010e9e)) (q (w 0x86002800b0036 0x9e409b80270119 0x8e00080070006 0x3c04683e500e1) (w 0x1c0018023009e 0x141c37240238002 0x4dc09d885f011a 0x1c001801904f2)))) (q (q (q (w 0x50a013c001000a 0x30457f803b07de 0xae401380150e62 0x6401080230fde) (w 0x1ea43c4876b0006 0xd42fa874f0f9e 0x2c00d8e9f0fca 0x29a005cd5f000a)) (q (w 0x18bc35e821f1306 0x2cb418e81c9011a 0x1c00580ff050a 0xc00c8001000a) (w 0x93c1508772800b 0x2e000838705b2 0x540028121019e 0x6e001801900a2))) (q (q (w 0x29c4ab83bf00d1 0x301c07780f7015e 0xa2c046817b0396 0x6402880050002) (w 0x6c010c4230006 0x14a00dc0030032 0x5ec1d5811b019a 0x10fc0008173011a)) (q (w 0x25457840238172 0x6c6af40278006 0x48403d83868037 0x8400c402b8002) (w 0xac6af80218006 0xc00c801b018e 0x5b406d401b800a 0x4003802f0576)))))) (q (q (q (q (q (w 0x5c01c80ce805f 0x2da019c0050002 0xcc017803592ba 0x6400d8031002a) (w 0x18ba019c003000a 0xc28f80291812 0xb6c00f40298002 0x1c0198029011a)) (q (w 0xc00c80010036 0x1c8431a401b800a 0xa9a00fc00100c2 0x62407980eb1d56) (w 0xe1c0fb863517d6 0x452014c0010006 0x7ec670865d019a 0xce000800300c2))) (q (q (w 0x33407980eb1325 0xcc1458a7b0282 0x4001808d02f6 0x3c0201bc0290172) (w 0x419986350082 0xdc00f80548073 0xc00c80050036 0xbc00a8034803f)) (q (w 0x2340bd80b90066 0x400f8007003a 0x6c00280030032 0x7dc16b8af2803b) (w 0x41a00fc001070e 0x4e00981ff0196 0xd600080790119 0x141201bcc670005)))) (q (q (q (w 0x408c81111e06 0x1c01c80370026 0x3ec06380b9006a 0x400d801d003e) (w 0x4e00280030032 0x1f9c08283990115 0x9a400a88eb12ba 0xe1c0fb80090016)) (q (w 0x1400180190002 0x4c3f687a90f9e 0x2401080228013 0x2600280030032) (w 0x5c20f8025024d 0x275c3f38001070e 0x1400c8031009a 0xd1c4f8400b8006))) (q (q (w 0x164c4ae87ef0fd2 0x196c0058c75005e 0x3c3f38e6f007e 0x40048031001a) (w 0x1f3c00280030032 0x30aa004c0130f52 0x40048007004e 0xf2004c0130ed6)) (q (w 0x1c01387ed0042 0x2e401a80cb0e8a 0x3ec063802b006e 0xc00c80010012) (w 0x1e0098789000a 0x5ec019802d1899 0xa405c801318ea 0xc00c8005000e))))) (q (q (w 0x12400887e68013 0xd343e780010072 0x4c3d487bd0fca 0x1400380290172) (w 0x1e00480030032 0x386c68c82850a09 0x2607180010006 0x3fc14081170119)) (q (w 0x400280070012 0x30032 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h79 h95 h111 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4149,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1282,Z2333,Z3739⟩,⟨Z512,Z1437,Z2736,Z3927⟩,⟨Z815,(R u63 Z1571 63),Z3010,Z4017⟩,⟨Z1057,(R u98 Z1950 98),Z3422,(R Z4082 u107 107)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4165,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1332 82),Z2499,Z3791⟩,⟨Z575,Z1481,Z2793,Z3944⟩,⟨(R u82 Z907 82),(R (R Z1657 u95 95) u128 128),Z3117,Z4033⟩,⟨(R u82 Z1113 82),Z2077,Z3543,Z4101⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1381,(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R Z639 u15 15),Z1513,Z2912,Z3960⟩,⟨Z951,(R u98 Z1737 98),(R (R Z3224 u125 125) u128 128),Z4049⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2160 98),Z3613,(R Z4117 u107 107)⟩⟩,⟨⟨(R u65 Z447 65),Z1411,Z2679,Z3876⟩,⟨Z720,Z1538,Z2968,(R Z3998 u109 109)⟩,⟨(R u82 Z1000 82),Z1854,Z3290,Z4065⟩,⟨Z1235,Z2242,Z3651,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4153,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1288,Z2345,Z3758⟩,⟨Z528,Z1441,(R (R Z2752 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1629 u16 16),Z3017,Z4021⟩,⟨Z1064,(R u40 (R u8 Z2015 8) 40),Z3458,(R Z4086 u112 112)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1343,Z2537,Z3803⟩,⟨(R Z613 u68 68),(R (R Z1496 u95 95) u125 125),Z2802,Z3948⟩,⟨(R u82 Z914 82),(R u34 (R u1 Z1668 1) 34),(R Z3121 u123 123),Z4037⟩,⟨(R u82 Z1121 82),(R (R Z2111 u107 107) u109 109),Z3575,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z1393 u95 95) u123 123),Z2624,Z3847⟩,⟨Z650,Z1520,(R (R Z2935 u59 59) u61 61),Z3984⟩,⟨Z962,(R u98 (R Z1745 u66 66) 98),(R u63 Z3236 63),(R Z4053 u103 103)⟩,⟨Z1210,Z2179,Z3617,(R Z4121 u107 107)⟩⟩,⟨⟨Z455,Z1421,Z2690,Z3883⟩,⟨(R u79 Z752 79),Z1542,Z2978,Z4004⟩,⟨(R Z1021 u68 68),Z1868,Z3321,(R Z4069 u109 109)⟩,⟨Z1248,(R (R Z2271 u107 107) u112 112),Z3684,(R Z4137 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4157,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1316 82),(R (R Z2376 u109 109) u112 112),Z3763⟩,⟨Z541,Z1447,Z2768,Z3935⟩,⟨(R u82 (R u65 Z862 65) 82),Z1643,Z3090,(R Z4025 u112 112)⟩,⟨Z1072,(R u40 Z2025 40),Z3495,Z4093⟩⟩,⟨⟨(R u65 Z225 65),Z1358,(R u34 (R u18 Z2557 18) 34),Z3809⟩,⟨(R Z617 u68 68),Z1500,(R u40 Z2873 40),(R Z3952 u112 112)⟩,⟨Z926,(R u98 (R u65 Z1694 65) 98),Z3195,(R Z4041 u112 112)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),(R u34 Z2131 34),Z3582,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z424 1),Z1399,(R (R Z2645 u119 119) u123 123),Z3860⟩,⟨Z671,Z1528,Z2948,Z3988⟩,⟨Z967,Z1766,(R u63 Z3267 63),Z4057⟩,⟨Z1217,(R (R Z2196 u47 47) u59 59),Z3632,(R Z4125 u109 109)⟩⟩,⟨⟨Z488,Z1426,Z2697,Z3890⟩,⟨(R u79 Z761 79),Z1548,Z2992,Z4008⟩,⟨Z1037,(R u40 (R u34 Z1906 34) 40),Z3331,Z4074⟩,⟨Z1264,(R (R Z2297 u47 47) u61 61),Z3719,Z4141⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1325 82),(R u40 Z2446 40),Z3784⟩,⟨(R u79 Z550 79),(R Z1471 u61 61),Z2783,Z3939⟩,⟨(R u82 Z901 82),(R Z1653 u95 95),(R Z3096 u59 59),Z4029⟩,⟨(R u18 Z1094 18),Z2064,Z3536,Z4097⟩⟩,⟨⟨(R u65 Z233 65),(R Z1367 u59 59),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨Z626,Z1504,(R (R Z2907 u119 119) u128 128),Z3956⟩,⟨Z938,(R u98 Z1731 98),(R Z3201 u61 61),Z4045⟩,⟨Z1158,(R u98 Z2151 98),Z3594,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z440 65),Z1403,Z2656,Z3868⟩,⟨Z704,Z1533,(R Z2962 u123 123),(R Z3993 u103 103)⟩,⟨(R u18 Z985 18),(R u98 Z1827 98),(R u63 Z3271 63),Z4061⟩,⟨(R Z1231 u72 72),Z2227,Z3639,(R Z4129 u109 109)⟩⟩,⟨⟨Z501,Z1430,(R (R Z2722 u55 55) u61 61),Z3922⟩,⟨(R (R u79 Z771 79) u95 95),(R u63 Z1560 63),Z2998,Z4013⟩,⟨Z1044,(R u98 Z1937 98),Z3339,Z4078⟩,⟨Z1273,Z2329,Z3733,Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4150,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1283,Z2336,Z3741⟩,⟨Z516,Z1438,(R (R Z2747 u119 119) u125 125),(R Z3928 u103 103)⟩,⟨(R (R Z829 u72 72) u112 112),Z1606,Z3013,Z4018⟩,⟨Z1058,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3437,(R Z4083 u109 109)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4166,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1334 82),Z2511,Z3792⟩,⟨(R Z588 u16 16),Z1490,Z2794,Z3945⟩,⟨(R u82 Z909 82),Z1659,(R (R Z3118 u123 123) u128 128),Z4034⟩,⟨(R u82 Z1115 82),Z2080,Z3553,Z4102⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1389 u95 95) u123 123),(R (R Z2616 u55 55) u59 59),Z3840⟩,⟨(R u79 Z645 79),Z1514,Z2922,Z3981⟩,⟨Z952,(R u98 Z1739 98),(R (R Z3225 u125 125) u128 128),Z4050⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2161 98),Z3614,(R Z4118 u107 107)⟩⟩,⟨⟨(R u65 Z449 65),Z1412,Z2680,Z3880⟩,⟨Z721,Z1539,Z2969,(R Z3999 u112 112)⟩,⟨(R u82 Z1007 82),Z1860,Z3317,Z4066⟩,⟨Z1236,Z2265,Z3680,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4154,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1297 18),Z2354,Z3759⟩,⟨Z532,Z1442,Z2753,Z3932⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1630 u16 16) u24 24),Z3071,(R Z4022 u103 103)⟩,⟨Z1065,(R u40 Z2019 40),Z3488,Z4089⟩⟩,⟨⟨Z194,Z1344,Z2538,Z3805⟩,⟨Z614,(R (R Z1497 u95 95) u125 125),Z2804,(R Z3949 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z3122 u123 123) u128 128),(R Z4038 u103 103)⟩,⟨Z1126,(R (R Z2112 u107 107) u109 109),Z3577,(R Z4106 u103 103)⟩⟩,⟨⟨Z406,Z1394,(R (R Z2641 u119 119) u123 123),Z3848⟩,⟨Z652,Z1525,(R (R Z2938 u59 59) u61 61),Z3985⟩,⟨Z963,Z1746,(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R Z4054 u107 107)⟩,⟨Z1212,(R (R Z2191 u47 47) u59 59),Z3618,(R Z4122 u107 107)⟩⟩,⟨⟨Z460,Z1423,Z2691,Z3884⟩,⟨(R u111 (R u79 Z754 79) 111),Z1545,Z2986,Z4005⟩,⟨Z1023,Z1872,Z3325,(R Z4070 u112 112)⟩,⟨Z1251,(R (R Z2272 u107 107) u112 112),Z3686,(R Z4138 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4158,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1319 82),(R (R Z2377 u109 109) u112 112),Z3764⟩,⟨(R u79 Z543 79),Z1464,Z2779,Z3936⟩,⟨(R u82 (R u65 Z864 65) 82),Z1644,(R Z3092 u59 59),Z4026⟩,⟨Z1074,(R u40 (R u8 Z2026 8) 40),Z3496,Z4094⟩⟩,⟨⟨(R u65 Z226 65),(R Z1363 u59 59),(R u34 (R u18 Z2560 18) 34),Z3817⟩,⟨Z618,Z1501,(R (R Z2881 u24 24) u55 55),Z3953⟩,⟨Z934,(R u98 (R u65 Z1695 65) 98),(R Z3198 u61 61),Z4042⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R u34 Z2134 34),Z3589,(R Z4110 u103 103)⟩⟩,⟨⟨Z429,Z1400,(R (R Z2646 u119 119) u123 123),Z3861⟩,⟨Z677,Z1529,(R (R Z2959 u123 123) u125 125),Z3990⟩,⟨Z970,(R Z1769 u36 36),(R u63 Z3268 63),Z4058⟩,⟨Z1223,Z2223,Z3633,(R Z4126 u109 109)⟩⟩,⟨⟨Z489,Z1427,Z2699,Z3918⟩,⟨(R u111 (R u79 Z763 79) 111),Z1551,Z2994,Z4009⟩,⟨Z1038,(R u40 (R u34 Z1916 34) 40),Z3333,Z4075⟩,⟨Z1265,(R (R Z2299 u47 47) u61 61),Z3721,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4162,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1328 82),(R u40 Z2452 40),Z3786⟩,⟨(R u79 Z555 79),(R Z1473 u61 61),Z2787,Z3941⟩,⟨(R u82 Z902 82),(R (R Z1654 u95 95) u128 128),Z3111,Z4030⟩,⟨(R u82 Z1103 82),Z2065,Z3538,Z4098⟩⟩,⟨⟨(R u65 Z237 65),Z1369,(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨Z628,Z1508,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3957⟩,⟨Z948,(R u98 Z1732 98),Z3221,Z4046⟩,⟨Z1161,(R u98 Z2154 98),Z3595,(R (R Z4114 u107 107) u109 109)⟩⟩,⟨⟨(R u65 Z441 65),Z1404,Z2665,Z3873⟩,⟨Z706,Z1534,(R (R Z2964 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨(R u18 (R u4 Z986 4) 18),(R u98 Z1828 98),(R u63 Z3272 63),Z4062⟩,⟨(R Z1232 u72 72),Z2229,Z3641,(R Z4130 u109 109)⟩⟩,⟨⟨(R Z507 u66 66),Z1432,(R (R Z2724 u55 55) u61 61),Z3923⟩,⟨(R u79 Z804 79),(R u63 Z1562 63),Z3003,Z4014⟩,⟨Z1051,(R u98 Z1938 98),Z3341,(R Z4079 u103 103)⟩,⟨Z1274,Z2330,Z3735,Z4146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4151,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1285,Z2337,Z3745⟩,⟨Z521,Z1439,(R (R Z2748 u119 119) u125 125),(R Z3929 u107 107)⟩,⟨Z830,(R (R Z1627 u16 16) u24 24),Z3015,Z4019⟩,⟨Z1059,(R u40 Z2013 40),Z3439,(R Z4084 u109 109)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4167,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1337,Z2513,Z3800⟩,⟨Z598,(R Z1494 u95 95),Z2795,Z3946⟩,⟨(R u82 Z910 82),(R u34 (R u1 Z1663 1) 34),(R (R Z3119 u123 123) u128 128),Z4035⟩,⟨(R u82 Z1119 82),Z2083,Z3572,(R (R Z4103 u103 103) u107 107)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1390 u95 95) u123 123),(R (R Z2619 u55 55) u59 59),Z3841⟩,⟨(R u79 Z646 79),Z1515,(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨Z960,(R u98 Z1740 98),(R (R Z3226 u125 125) u128 128),Z4051⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3615,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z450 65),Z1413,Z2681,Z3881⟩,⟨Z722,Z1540,Z2971,(R Z4000 u112 112)⟩,⟨(R u82 Z1009 82),Z1866,Z3318,(R Z4067 u103 103)⟩,⟨Z1239,Z2269,Z3682,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1303 18),Z2374,Z3760⟩,⟨(R Z533 u15 15),Z1444,Z2755,Z3933⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1631 u16 16) u24 24),Z3085,(R Z4023 u107 107)⟩,⟨Z1069,(R u40 (R u8 Z2020 8) 40),Z3489,Z4090⟩⟩,⟨⟨(R u1 Z211 1),Z1349,Z2539,Z3806⟩,⟨(R Z615 u68 68),(R Z1498 u125 125),Z2805,(R Z3950 u107 107)⟩,⟨Z917,(R u98 (R u65 Z1689 65) 98),(R Z3123 u128 128),(R Z4039 u107 107)⟩,⟨Z1129,(R u34 Z2125 34),Z3578,(R Z4107 u103 103)⟩⟩,⟨⟨(R u1 Z417 1),Z1395,(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨(R u79 Z656 79),Z1526,Z2946,Z3986⟩,⟨Z964,Z1763,(R u63 Z3265 63),(R Z4055 u109 109)⟩,⟨Z1213,(R (R Z2193 u47 47) u59 59),Z3619,(R Z4123 u107 107)⟩⟩,⟨⟨Z472,Z1424,Z2693,Z3885⟩,⟨(R u111 (R u79 Z757 79) 111),Z1546,Z2990,Z4006⟩,⟨Z1025,(R (R Z1900 u103 103) u109 109),Z3327,Z4072⟩,⟨Z1256,(R (R Z2274 u107 107) u112 112),Z3716,(R Z4139 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4159,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1322 82),(R (R Z2378 u109 109) u112 112),Z3765⟩,⟨(R u79 Z544 79),(R Z1469 u61 61),Z2781,Z3937⟩,⟨(R u82 (R u65 Z866 65) 82),Z1646,(R Z3093 u59 59),Z4027⟩,⟨Z1076,(R u40 (R u8 Z2027 8) 40),Z3500,Z4095⟩⟩,⟨⟨(R u65 Z231 65),(R Z1364 u59 59),(R u34 (R u18 Z2561 18) 34),Z3823⟩,⟨Z624,Z1502,Z2898,Z3954⟩,⟨Z935,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z3199 u61 61),Z4043⟩,⟨(R (R Z1155 u7 7) u55 55),(R u98 Z2145 98),Z3591,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z1401,Z2647,Z3863⟩,⟨(R Z694 u16 16),Z1530,(R (R Z2960 u123 123) u125 125),Z3991⟩,⟨(R u18 Z972 18),(R (R Z1793 u103 103) u107 107),(R u63 Z3269 63),Z4059⟩,⟨Z1226,Z2224,Z3635,(R Z4127 u109 109)⟩⟩,⟨⟨Z497,Z1428,Z2700,Z3920⟩,⟨(R u111 (R u79 Z765 79) 111),Z1552,Z2995,Z4010⟩,⟨Z1039,(R u40 (R u34 Z1917 34) 40),Z3335,Z4076⟩,⟨Z1267,(R (R Z2300 u47 47) u61 61),Z3722,Z4143⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4163,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1329 82),(R (R Z2458 u16 16) u47 47),Z3787⟩,⟨(R Z562 u107 107),Z1478,Z2788,Z3942⟩,⟨(R u82 Z903 82),(R (R Z1655 u95 95) u128 128),Z3112,Z4031⟩,⟨(R u82 Z1107 82),Z2067,Z3539,Z4099⟩⟩,⟨⟨(R u65 Z238 65),Z1370,(R u98 (R u82 Z2587 82) 98),Z3833⟩,⟨Z637,Z1510,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3958⟩,⟨Z949,(R u98 Z1735 98),Z3222,Z4047⟩,⟨Z1167,(R u98 Z2157 98),Z3596,(R (R Z4115 u107 107) u112 112)⟩⟩,⟨⟨(R u65 Z443 65),Z1406,(R Z2673 u36 36),Z3874⟩,⟨Z718,Z1535,Z2965,(R Z3996 u107 107)⟩,⟨(R u82 Z997 82),(R u98 Z1839 98),(R u63 Z3273 63),Z4063⟩,⟨(R Z1233 u72 72),Z2230,Z3642,(R Z4131 u109 109)⟩⟩,⟨⟨(R Z509 u66 66),Z1433,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨(R u79 Z806 79),(R u63 Z1566 63),Z3004,Z4015⟩,⟨Z1052,(R u98 Z1948 98),Z3403,(R Z4080 u103 103)⟩,⟨Z1277,Z2331,Z3737,Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4152,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1286,Z2339,Z3756⟩,⟨Z522,Z1440,(R (R Z2750 u119 119) u125 125),(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1628 u24 24),Z3016,Z4020⟩,⟨Z1063,(R u40 Z2014 40),Z3445,(R Z4085 u112 112)⟩⟩,⟨⟨(R Z139 u68 68),Z1341,Z2525,Z3801⟩,⟨(R Z612 u68 68),(R (R Z1495 u95 95) u125 125),Z2799,Z3947⟩,⟨(R u82 Z912 82),(R u34 (R u1 Z1666 1) 34),(R (R Z3120 u123 123) u128 128),Z4036⟩,⟨(R u82 Z1120 82),Z2100,Z3574,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1392 u95 95) u123 123),(R (R Z2620 u55 55) u59 59),Z3842⟩,⟨(R u79 Z647 79),Z1516,(R (R Z2934 u59 59) u61 61),Z3983⟩,⟨Z961,(R u98 Z1742 98),(R (R Z3227 u125 125) u128 128),Z4052⟩,⟨(R (R Z1181 u95 95) u119 119),Z2172,Z3616,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z452 65),Z1420,Z2682,Z3882⟩,⟨Z723,Z1541,Z2977,Z4003⟩,⟨(R u82 Z1011 82),Z1867,Z3319,(R Z4068 u107 107)⟩,⟨Z1247,(R (R Z2270 u107 107) u112 112),Z3683,(R Z4136 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1306 18),Z2375,Z3762⟩,⟨(R u79 Z539 79),Z1446,Z2767,Z3934⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1632 u16 16) u24 24),Z3086,(R Z4024 u109 109)⟩,⟨Z1070,(R u40 (R u8 Z2021 8) 40),Z3493,Z4092⟩⟩,⟨⟨(R u1 Z212 1),Z1353,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R Z616 u68 68),(R (R Z1499 u95 95) u125 125),Z2859,(R Z3951 u109 109)⟩,⟨Z922,(R u98 (R u65 Z1692 65) 98),Z3177,(R Z4040 u109 109)⟩,⟨(R (R Z1151 u24 24) u55 55),(R u34 Z2128 34),Z3579,(R Z4108 u103 103)⟩⟩,⟨⟨(R u1 Z423 1),Z1397,(R Z2643 u119 119),Z3858⟩,⟨(R u79 Z658 79),Z1527,Z2947,Z3987⟩,⟨Z966,Z1764,(R u63 Z3266 63),(R Z4056 u112 112)⟩,⟨Z1215,(R (R Z2195 u47 47) u59 59),Z3620,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z486,Z1425,Z2696,Z3886⟩,⟨(R u111 (R u79 Z759 79) 111),Z1547,Z2991,Z4007⟩,⟨Z1027,Z1905,Z3328,Z4073⟩,⟨Z1262,Z2294,Z3718,(R Z4140 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4160,Z88,Z88⟩,(R u82 Z1323 82),(R (R Z2379 u109 109) u112 112),Z3773⟩,⟨Z546,(R Z1470 u61 61),Z2782,Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),Z1649,(R Z3094 u59 59),Z4028⟩,⟨(R u18 Z1083 18),(R u40 (R u8 Z2031 8) 40),Z3524,Z4096⟩⟩,⟨⟨(R u65 Z232 65),(R Z1366 u59 59),(R u98 (R u82 Z2577 82) 98),Z3826⟩,⟨Z625,Z1503,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3955⟩,⟨Z937,(R u98 Z1730 98),(R Z3200 u61 61),Z4044⟩,⟨Z1156,(R u98 Z2148 98),Z3593,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z437 65),Z1402,Z2652,Z3866⟩,⟨(R (R Z695 u6 6) u16 16),Z1532,(R (R Z2961 u123 123) u125 125),Z3992⟩,⟨(R u18 Z974 18),(R (R Z1794 u103 103) u107 107),(R u63 Z3270 63),Z4060⟩,⟨(R Z1229 u72 72),Z2226,Z3637,(R Z4128 u109 109)⟩⟩,⟨⟨Z498,Z1429,(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨(R u111 (R u79 Z768 79) 111),(R u63 Z1557 63),Z2997,Z4012⟩,⟨Z1043,(R u98 Z1936 98),Z3337,Z4077⟩,⟨Z1268,(R (R Z2302 u47 47) u61 61),Z3724,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4164,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1331 82),Z2488,Z3789⟩,⟨Z565,Z1479,Z2789,Z3943⟩,⟨(R u82 Z906 82),(R (R Z1656 u95 95) u128 128),Z3113,Z4032⟩,⟨(R u82 Z1109 82),Z2076,Z3540,Z4100⟩⟩,⟨⟨(R u65 Z239 65),Z1375,Z2594,Z3835⟩,⟨Z638,Z1512,(R (R Z2911 u104 104) u128 128),Z3959⟩,⟨Z950,(R u98 Z1736 98),Z3223,Z4048⟩,⟨(R Z1176 u95 95),(R u98 Z2158 98),Z3602,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z446 65),Z1407,Z2678,Z3875⟩,⟨Z719,Z1536,Z2966,(R Z3997 u109 109)⟩,⟨(R u82 Z998 82),Z1852,(R u63 Z3274 63),Z4064⟩,⟨(R Z1234 u72 72),Z2233,Z3644,(R Z4132 u109 109)⟩⟩,⟨⟨(R Z510 u66 66),Z1436,Z2733,Z3925⟩,⟨(R u79 Z809 79),(R u63 Z1568 63),Z3007,Z4016⟩,⟨Z1053,(R u98 Z1949 98),Z3408,(R Z4081 u107 107)⟩,⟨Z1280,Z2332,Z3738,Z4148⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
