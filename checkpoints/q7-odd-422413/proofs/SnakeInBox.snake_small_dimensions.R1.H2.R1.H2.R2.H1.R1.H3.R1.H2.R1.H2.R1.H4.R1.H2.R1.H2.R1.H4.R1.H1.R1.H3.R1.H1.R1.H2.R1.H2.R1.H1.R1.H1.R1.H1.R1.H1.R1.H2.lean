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
private def s1319549 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136281) (lf 123709890928797) (lf 3359079)) (node (lf 47832447049751) (lf 385055) (lf 136904835915977) (lf 119857237147676)) (node (lf 1859747) (lf 8634004080183119200394) (lf 132507192074417) (lf 138550143057966)) (node (lf 1433647) (lf 122609976631495) (lf 139104597409980) (lf 138552290541646))) (node (node (lf 11208417415) (lf 136902151184565) (lf 193520556802136) (lf 3482023)) (node (lf 119307817394325) (lf 1859779) (lf 131407546245347) (lf 14362001438)) (node (lf 96218610196615) (lf 999912930287337614) (lf 134156727894194) (lf 138550679928886)) (node (lf 132503030849709) (lf 136904298930391) (lf 3440927) (lf 138553095848026))) (node (node (lf 112160656171146) (lf 1548349) (lf 8929278099347788546210) (lf 3219847)) (node (lf 120409073868939) (lf 113812943986823) (lf 68726792478765) (lf 12483584058)) (node (lf 15637749927) (lf 133605092925651) (lf 139104933028053) (lf 12885450816)) (node (lf 133603213631667) (lf 1558296054712647754) (lf 3522881) (lf 133056342933606))) (node (node (lf 14161240211) (lf 139101174472885) (lf 131407277777063) (lf 117657945423896)) (node (lf 8117414157133615890572) (lf 58829174317131) (lf 9298226494919463764140) (lf 100067235512366)) (node (lf 129205167022219) (lf 14832836821) (lf 136905574121688) (lf 15033983072)) (node (lf 12685058197) (lf 53332555816989) (lf 3490135) (lf 12685058197)))) (node (node (node (lf 1597575) (lf 66524816023577) (lf 139103053717661) (lf 3506535)) (node (lf 118209782161559) (lf 106115557171361) (lf 132506789159081) (lf 131951865233436)) (node (lf 1482915) (lf 761933) (lf 132507124990128) (lf 13087719478)) (node (lf 131403519221931) (lf 972895731106496662) (lf 1949918) (lf 128657222615126))) (node (node (lf 335897) (lf 9150418326558640242840) (lf 123709890961569) (lf 3473779)) (node (lf 972878685320454292) (lf 1745091) (lf 130307900334251) (lf 1875998)) (node (lf 127004935774343) (lf 8781650092016033906830) (lf 133605831098546) (lf 113262180548666)) (node (lf 132504104607917) (lf 136904298930389) (lf 3309861) (lf 131956428636256))) (node (node (lf 95667109314694) (lf 68723570810909) (lf 958565) (lf 3441021)) (node (lf 10478164998020038606868) (lf 118211393151111) (lf 132507057873101) (lf 13825761358)) (node (lf 1044936280432255142) (lf 120410953375891) (lf 9150688575524852891828) (lf 119859653066816)) (node (lf 8929043885775664726162) (lf 122610379350171) (lf 3227973) (lf 136355146301546))) (node (node (lf 15944596496403) (lf 9298023808194401697964) (lf 1071984270166999206) (lf 128653061865496)) (node (lf 123708011454621) (lf 58829979607051) (lf 16175194319) (lf 13087653934)) (node (lf 8633913991695749628042) (lf 14832803989) (lf 1121530463204868280) (lf 16107724912)) (node (lf 3825655831) (lf 68725987057693) (lf 3440987) (lf 3825655831)))) (node (node (node (lf 1335443) (lf 136901614297269) (lf 15101321435) (lf 3441003)) (node (lf 963853893275631750) (lf 106115490054304) (lf 8855486620552901755048) (lf 1335326)) (node (lf 1482925) (lf 15906611405) (lf 64329148555347) (lf 123157516910646)) (node (lf 131403384971431) (lf 66526963769431) (lf 3449251) (lf 138552827412566))) (node (node (lf 11476770955) (lf 103916399648923) (lf 123709958062240) (lf 3375481)) (node (lf 50031738724379) (lf 1876173) (lf 1071986469458690218) (lf 16241279006)) (node (lf 127005875298439) (lf 925773) (lf 68727597867093) (lf 12483076154)) (node (lf 1466419) (lf 123709622395033) (lf 3162411) (lf 15436914790))) (node (node (lf 10134659219) (lf 106115557187741) (lf 2007269) (lf 3383707)) (node (lf 121506572230805) (lf 8486466154191170060422) (lf 130307900154029) (lf 1876131)) (node (lf 102816082665643) (lf 8929188018558074372242) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 93091568025198314593337364) (lf 122610245001371) (lf 3162443) (lf 138554572243056))) (node (node (lf 954862087250813074) (lf 532535) (lf 1908841) (lf 138548666662936)) (node (lf 123158188531868) (lf 129207314784459) (lf 16040943791) (lf 123156980039726)) (node (lf 12684992683) (lf 1540279456911474758) (lf 1711436585662906428) (lf 16913031292)) (node (lf 100617327796375) (lf 123709890978005) (lf 3318163) (lf 100617327796375)))) (node (node (node (lf 4765048839) (lf 101717107875993) (lf 14967070927) (lf 3375473)) (node (lf 5973155865) (lf 811075) (lf 1630362445917470794) (lf 12885426206)) (node (lf 1368103) (lf 5302214727) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 1071953480082866318) (lf 66526963769369) (lf 3522841) (lf 128657491050586))) (node (node (lf 11476885643) (lf 103366643826858) (lf 106994141370980030466244642) (lf 3473785)) (node (lf 120407060603027) (lf 56630687948871) (lf 1941613) (lf 11678277678)) (node (lf 1384489) (lf 63227757764691) (lf 136905641320629) (lf 131953878499386)) (node (lf 133602945179827) (lf 9150562459341049888920) (lf 3350935) (lf 16644874360))) (node (node (lf 10403111059) (lf 103916399599773) (lf 1612345848116297766) (lf 100065759117336)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 139104127393965) (lf 16241279011)) (node (lf 129204227498123) (lf 14564368595) (lf 136905641238745) (lf 136352327729216)) (node (lf 16443154611) (lf 990912328639266970) (lf 3359063) (lf 16443154611))) (node (node (lf 47830836387863) (lf 483375) (lf 66528037642281) (lf 100066027552796)) (node (lf 811043) (lf 120410416439435) (lf 8855513644349823500462) (lf 128654538260526)) (node (lf 15906250925) (lf 119311441748167) (lf 139104664527037) (lf 128656685744206)) (node (lf 101167352037526) (lf 139103053766869) (lf 3490145) (lf 101167352037526))))) (node (node (node (node (lf 1138823) (lf 66524816023605) (lf 139103322218701) (lf 3408231)) (node (lf 100615582834835) (lf 1581121) (lf 136904835915945) (lf 123155772080156)) (node (lf 10773348927599370633250) (lf 8634058123378647646346) (lf 132507057856689) (lf 102266795671606)) (node (lf 3154468903) (lf 122609976533143) (lf 139104597278908) (lf 123159664394326))) (node (node (lf 13355901063) (lf 106115288604825) (lf 123710025212121) (lf 3359091)) (node (lf 828750302635278484) (lf 1459221260487196738) (lf 131407546245323) (lf 14630469662)) (node (lf 127005338443943) (lf 1071970524325265550) (lf 134156727763122) (lf 105565599039546)) (node (lf 106114751783081) (lf 123709622509721) (lf 3522847) (lf 15369764960))) (node (node (lf 112161729912970) (lf 68723839311931) (lf 827491) (lf 3375485)) (node (lf 981870491076804746) (lf 127008023060679) (lf 68727060930637) (lf 12885426211)) (node (lf 12416589993) (lf 133605361361107) (lf 139104933028021) (lf 13087801408)) (node (lf 133602945163411) (lf 1558296054712647706) (lf 3547567) (lf 136354877866086))) (node (node (lf 14161436819) (lf 106115557073053) (lf 128108608413863) (lf 123155503644696)) (node (lf 2080595991) (lf 58829979623499) (lf 9298240007367613317292) (lf 102266258800686)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 136905574121656) (lf 1876163)) (node (lf 16443220149) (lf 68725718605901) (lf 3539287) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 66524279021593) (lf 139103053652125) (lf 3539303)) (node (lf 118209782145171) (lf 106115557105825) (lf 136904835670185) (lf 133051376877596)) (node (lf 1417385) (lf 14832738507) (lf 132507124957360) (lf 113261912113206)) (node (lf 97318524477583) (lf 999917878962077846) (lf 3162371) (lf 131955757547606))) (node (node (lf 1138699) (lf 9150449853405299277976) (lf 123709958095064) (lf 3506547)) (node (lf 1269787) (lf 1679561) (lf 130307900137643) (lf 15435874334)) (node (lf 100617059360903) (lf 7584096335) (lf 2007157) (lf 117660227125306)) (node (lf 132504104607913) (lf 123709622493337) (lf 3326245) (lf 133055940280416))) (node (node (lf 113259295359110) (lf 68723570745373) (lf 1876195) (lf 3473789)) (node (lf 1279072875734867994) (lf 127007486173319) (lf 132507057873069) (lf 14362632278)) (node (lf 1400875) (lf 133605092909203) (lf 9298262528114529304756) (lf 123158187999296)) (node (lf 8929061900174174208146) (lf 121510733439131) (lf 3293509) (lf 138554169589866))) (node (node (lf 29139004497941) (lf 9298010295745849426076) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 123708011454617) (lf 99739700883462732043010058) (lf 16175194287) (lf 113261375242286)) (node (lf 1417261) (lf 16443416725) (lf 2072701) (lf 16241279043)) (node (lf 101717107957927) (lf 68725718556701) (lf 3473755) (lf 101717107957927)))) (node (node (node (lf 1597587) (lf 106115288719529) (lf 15101321431) (lf 3457387)) (node (lf 963870386017198226) (lf 106115489988768) (lf 9150634525732254580904) (lf 11677319198)) (node (lf 1876141) (lf 14832738445) (lf 1666395641519816786) (lf 12214640694)) (node (lf 131403384938639) (lf 53332287348761) (lf 3482023) (lf 123159932829786))) (node (node (lf 10403045515) (lf 103916399583387) (lf 123709823844512) (lf 3408249)) (node (lf 50029859659787) (lf 1876181) (lf 1071986469458493610) (lf 16643981342)) (node (lf 6715398561535624495238) (lf 925793) (lf 68727597867061) (lf 15369453626)) (node (lf 92484965266054652776169490) (lf 136904298930329) (lf 3309867) (lf 15705350250))) (node (node (lf 10403094675) (lf 139101174472891) (lf 1892455) (lf 10200793112)) (node (lf 103914654638221) (lf 8486466157489704943750) (lf 139104396091597) (lf 15436374118)) (node (lf 129204361732267) (lf 8929206032956583854226) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 12416622771) (lf 999920078253867210) (lf 3408207) (lf 136355683172466))) (node (node (lf 954862087519248530) (lf 532527) (lf 66528037642343) (lf 10469228572)) (node (lf 319523) (lf 120410282221707) (lf 16040911055) (lf 11677769774)) (node (lf 15906218155) (lf 1540279456911474710) (lf 1711436585126035516) (lf 123159127523406)) (node (lf 828762948696850582) (lf 123709890977997) (lf 3375457) (lf 828762948696850582)))) (node (node (node (lf 10134610055) (lf 136901614297257) (lf 14967038159) (lf 3408241)) (node (lf 10330573028832560988180) (lf 1630403) (lf 1630362445917470762) (lf 548894)) (node (lf 56628540203047) (lf 183623744045126) (lf 134706483716275) (lf 131953610063926)) (node (lf 1071953480082833550) (lf 123709622509781) (lf 3522845) (lf 131956025983066))) (node (node (lf 13624369291) (lf 103366643826842) (lf 133606435250403) (lf 3506553)) (node (lf 102814874558603) (lf 56630687883271) (lf 68727060930667) (lf 12214255651)) (node (lf 3825541159) (lf 63228026216531) (lf 139104664576213) (lf 133053390143546)) (node (lf 102816485367955) (lf 9150593986187708924056) (lf 3375425) (lf 16913309820))) (node (node (lf 12013723795) (lf 139100906021037) (lf 1612345848116068390) (lf 102264782405656)) (node (lf 8117414157133615939732) (lf 127557845983430) (lf 9298240007368016167116) (lf 16241680498)) (node (lf 102816082649227) (lf 14832804051) (lf 136905641238713) (lf 138551351017536)) (node (lf 12685090997) (lf 999919527894007962) (lf 3408215) (lf 12685090997))) (node (node (lf 47832447000599) (lf 483359) (lf 136905372803303) (lf 102265050841116)) (node (lf 1368227) (lf 129206509461643) (lf 1974385) (lf 131953073193006)) (node (lf 12684992653) (lf 119311441748119) (lf 139104664395965) (lf 131955220676686)) (node (lf 100617260679318) (lf 139103053766861) (lf 3514795) (lf 100617260679318))))) (node (node (node (node (lf 1204359) (lf 66524279119897) (lf 123709890863261) (lf 3424615)) (node (lf 118207768879251) (lf 175926223011896) (lf 136905372803273) (lf 15369207836)) (node (lf 1384611) (lf 1679437) (lf 132507124990184) (lf 105565330604086)) (node (lf 97318524510375) (lf 999917878962176198) (lf 139104060407996) (lf 15369683030))) (node (node (lf 13356032135) (lf 136902151184553) (lf 123710025212065) (lf 3391859)) (node (lf 972878684850667668) (lf 1646787) (lf 131407546245291) (lf 15033171998)) (node (lf 100616656707719) (lf 1071978770998050958) (lf 1099011914909499570) (lf 12482797626)) (node (lf 132503030849705) (lf 136903762043081) (lf 3178789) (lf 126458870415456))) (node (node (lf 113811198697611) (lf 68723570860061) (lf 860261) (lf 3391869)) (node (lf 1286173) (lf 127007083520135) (lf 68727060930605) (lf 12886237248)) (node (lf 15637815465) (lf 133604958691475) (lf 139104664330421) (lf 113262583201856)) (node (lf 133603213598867) (lf 1558296054712582170) (lf 3178821) (lf 138553901154406))) (node (node (lf 7748434236364146507923) (lf 139101174472877) (lf 131407143526567) (lf 15369175064)) (node (lf 157232243359766) (lf 58829979639883) (lf 16175194347) (lf 105564793733166)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 136905573990584) (lf 15436636262)) (node (lf 9002857885867424759956) (lf 68725718605853) (lf 3359067) (lf 9002857885867424759956)))) (node (node (node (lf 1335435) (lf 106115288719541) (lf 8265136760400524181660) (lf 3359083)) (node (lf 118209782145159) (lf 106115288670369) (lf 9150666052579048063176) (lf 138548935098396)) (node (lf 1482921) (lf 15906480331) (lf 132506990739632) (lf 117659958689846)) (node (lf 131403519221927) (lf 999917328870719638) (lf 3293443) (lf 133055269191766))) (node (node (lf 5033517067) (lf 1531963) (lf 1013431976714764448) (lf 3539315)) (node (lf 17044376608779) (lf 1745097) (lf 131407411962027) (lf 15704342558)) (node (lf 127005875364007) (lf 794703) (lf 68727597867123) (lf 119859250413626)) (node (lf 1080961229026328744) (lf 136903762026649) (lf 3211559) (lf 136354475212896))) (node (node (lf 1204243) (lf 106115557187765) (lf 1908965) (lf 3506557)) (node (lf 88521223397517) (lf 7896134315035445444742) (lf 139104127639757) (lf 14631067738)) (node (lf 58827831894059) (lf 133605361344659) (lf 9298276040562678857908) (lf 12885729344)) (node (lf 1482805) (lf 121510733373595) (lf 3342661) (lf 133057014022256))) (node (node (lf 46731190542357) (lf 9298023808193998979228) (lf 1071984270166769830) (lf 133051108442136)) (node (lf 105563922071704) (lf 120410416455883) (lf 16040943847) (lf 117659421818926)) (node (lf 4094009387) (lf 1761367) (lf 1711436585663037532) (lf 16241942642)) (node (lf 101717107957911) (lf 68725718491165) (lf 3490139) (lf 101717107957911)))) (node (node (node (lf 873787397950750854) (lf 106115288719513) (lf 15101321423) (lf 3506539)) (node (lf 963870386017198214) (lf 106115221553312) (lf 9150666052578913616040) (lf 12214255646)) (node (lf 1876149) (lf 1062970472097464460) (lf 1666395641519816754) (lf 15369420854)) (node (lf 792729753094504590) (lf 66526426882073) (lf 3547567) (lf 15369715802))) (node (node (lf 11476787339) (lf 102816351084699) (lf 1859683) (lf 3424633)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 1062978719843958954) (lf 16912449566)) (node (lf 8486285992611741450374) (lf 1728595) (lf 139104933028083) (lf 126456320278586)) (node (lf 102816619602099) (lf 136903761928345) (lf 3326259) (lf 16108003440))) (node (node (lf 12013707411) (lf 103916399665309) (lf 57731273482311) (lf 10939990040)) (node (lf 121508719763613) (lf 14564270279) (lf 139104396091565) (lf 15704809578)) (node (lf 102815948431499) (lf 5704933397) (lf 1693419988130136120) (lf 131954281152576)) (node (lf 12685058227) (lf 999920078253867162) (lf 3440975) (lf 138554706460786))) (node (node (lf 1237015) (lf 532511) (lf 62129454243881) (lf 10940022812)) (node (lf 352291) (lf 129206375243915) (lf 16040911023) (lf 15369355310)) (node (lf 12685025453) (lf 1540279456911376406) (lf 14020088509751603462204) (lf 15369617486)) (node (lf 101167352135846) (lf 139103322218715) (lf 3408225) (lf 101167352135846)))) (node (node (node (lf 11208351879) (lf 136901614297241) (lf 1008928926708973774) (lf 3441009)) (node (lf 88520954929301) (lf 1663171) (lf 1630362445917274154) (lf 1597470)) (node (lf 88858040197222780681601030) (lf 122609439662223) (lf 134706483585203) (lf 133053121708086)) (node (lf 1071952929991475342) (lf 136903762043093) (lf 3359007) (lf 133055537627226))) (node (node (lf 13624500363) (lf 103366643761306) (lf 8634112179769926238370) (lf 3539321)) (node (lf 120409073885339) (lf 12027664488512300269574) (lf 62129722712109) (lf 12215148598)) (node (lf 11879653543) (lf 50033618214931) (lf 139104664576181) (lf 136351925076026)) (node (lf 133603213615283) (lf 1794139) (lf 3440961) (lf 128658296356966))) (node (node (lf 14161207443) (lf 139100906021021) (lf 1612345298024710182) (lf 105563317338136)) (node (lf 8117414157133615939724) (lf 1663051) (lf 9298240007368016167084) (lf 16644333688)) (node (lf 129205167055019) (lf 16443416787) (lf 136905641107641) (lf 13826023502)) (node (lf 12416622741) (lf 1810525) (lf 3424599) (lf 12416622741))) (node (node (lf 47830836371475) (lf 450607) (lf 132506789404873) (lf 105563585773596)) (node (lf 1400995) (lf 129207314768011) (lf 202317723697256) (lf 133052584837166)) (node (lf 15906349229) (lf 122610110881943) (lf 139104127525053) (lf 133054732320846)) (node (lf 1515577) (lf 139103053766813) (lf 3539297) (lf 1515577))))) (node (node (node (node (lf 1335431) (lf 66524816023593) (lf 139103322218653) (lf 3457383)) (node (lf 100615582834823) (lf 106115557171377) (lf 136905372803241) (lf 126454307012636)) (node (lf 1417379) (lf 630859) (lf 1085498367919587504) (lf 12214362166)) (node (lf 97318524510351) (lf 999917878962176150) (lf 1958111) (lf 126458199326806))) (node (node (lf 204807) (lf 136902151184537) (lf 123710025179297) (lf 3424627)) (node (lf 972878685320454294) (lf 1679555) (lf 130307900334283) (lf 827422)) (node (lf 127005875314855) (lf 1071978770998018190) (lf 1099011914909499570) (lf 13087752250)) (node (lf 132504104607919) (lf 136903762043033) (lf 3195173) (lf 128657893703776))) (node (node (lf 113811198697607) (lf 68723839311901) (lf 893029) (lf 3416479)) (node (lf 51131384569877) (lf 127008023109831) (lf 139104396091627) (lf 1597603)) (node (lf 15637881001) (lf 133605361377491) (lf 9298276040563618513076) (lf 117660629778496)) (node (lf 6863008549520194945170) (lf 1558295504352788506) (lf 3195205) (lf 131957099724906))) (node (node (lf 1220629) (lf 139101174472861) (lf 1071984270166999238) (lf 126454038577176)) (node (lf 106113677893785) (lf 50033081278475) (lf 16175194343) (lf 11677491246)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 136904768684216) (lf 15705071722)) (node (lf 1499191) (lf 53332555767837) (lf 3391835) (lf 1499191)))) (node (node (node (lf 1597579) (lf 101717107974297) (lf 9298154428528259072156) (lf 3391851)) (node (lf 819738705199775878) (lf 106115490054320) (lf 9150666052579048063144) (lf 286750)) (node (lf 1876137) (lf 13758980237) (lf 1990771) (lf 119858981978166)) (node (lf 96218744414351) (lf 1777753) (lf 3350935) (lf 136353804124246))) (node (node (lf 9597722763) (lf 103916399648939) (lf 123709958095008) (lf 3252619)) (node (lf 50029859676187) (lf 1745101) (lf 1071986469458690250) (lf 16107044894)) (node (lf 127005338427527) (lf 925775) (lf 66528306159701) (lf 123157785346106)) (node (lf 1080969475564863656) (lf 136904298930377) (lf 3309863) (lf 138553498501216))) (node (node (lf 3422724115) (lf 106115557187757) (lf 1941733) (lf 3539325)) (node (lf 121506840682651) (lf 8486430125394151096454) (lf 139104127639725) (lf 15033720928)) (node (lf 90067113590792198824411146) (lf 8043744303020015894674) (lf 2039929) (lf 15369502784)) (node (lf 4094107701) (lf 122610245066907) (lf 3211591) (lf 136355548954736))) (node (node (lf 117108257235091) (lf 532539) (lf 1071983720075411622) (lf 136349643374616)) (node (lf 123156108116120) (lf 129206509478091) (lf 16040943823) (lf 119858445107246)) (node (lf 11879686315) (lf 48934106587207) (lf 1711436585663037500) (lf 16644595832)) (node (lf 101717107859607) (lf 105181121517887267174711324) (lf 3244381) (lf 101717107859607)))) (node (node (node (lf 1105927) (lf 136902151184567) (lf 14967070935) (lf 3539307)) (node (lf 1253401) (lf 581699) (lf 1925227) (lf 12482723870)) (node (lf 1026919682631073954) (lf 1695823) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 1071953480082866342) (lf 66526426865689) (lf 3383707) (lf 126458467762266))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 63229100089443) (lf 3449251)) (node (lf 102814874558611) (lf 1630279) (lf 1071985919098699946) (lf 11677319203)) (node (lf 8486322021408760414342) (lf 50033618231379) (lf 136905641320661) (lf 128655343566906)) (node (lf 100617462112403) (lf 8265118743802991411352) (lf 3522869) (lf 16242221170))) (node (node (lf 14161191059) (lf 139100906021045) (lf 1612345848116297798) (lf 95667712540696)) (node (lf 121508719730837) (lf 15638012103) (lf 132507057627309) (lf 16107462768)) (node (lf 129205167038635) (lf 6241853525) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 12148170901) (lf 999920078253801626) (lf 3457359) (lf 138555109113976))) (node (node (lf 17044108140563) (lf 483383) (lf 66527500754985) (lf 95667980976156)) (node (lf 417827) (lf 129207314800843) (lf 16040714415) (lf 126455514972206)) (node (lf 11879686285) (lf 1540278906820018198) (lf 139104664527069) (lf 126457662455886)) (node (lf 101167352135830) (lf 123709890977949) (lf 3440993) (lf 101167352135830)))) (node (node (node (lf 13355835527) (lf 106115288703129) (lf 1843297) (lf 3457393)) (node (lf 119307817394327) (lf 1728707) (lf 1630361895557480490) (lf 13825064990)) (node (lf 100617059377319) (lf 1071978770998051014) (lf 134156727894226) (lf 136351656640566)) (node (lf 106114751783085) (lf 123709622509769) (lf 3408159) (lf 136354072559706))) (node (node (lf 7453250302387237781643) (lf 102816283967642) (lf 8929260084949279064226) (lf 3187075)) (node (lf 120409073868947) (lf 118211393167559) (lf 68726792478797) (lf 12482723875)) (node (lf 12416524455) (lf 63227757748243) (lf 134706483601589) (lf 138550948364346)) (node (lf 102816619585683) (lf 51133398278219) (lf 3473729) (lf 131956831289446))) (node (node (lf 12013756563) (lf 106115557138589) (lf 128108608643239) (lf 13087473688)) (node (lf 8117414155484147122316) (lf 50033081294923) (lf 8855504637150434525356) (lf 16912769148)) (node (lf 129204361715851) (lf 14295916693) (lf 136904835801273) (lf 14631329882)) (node (lf 16443187381) (lf 68725987057755) (lf 3473751) (lf 16443187381))) (node (node (lf 47830836371463) (lf 450591) (lf 132506789404841) (lf 13087506460)) (node (lf 1466531) (lf 8043708269824413548682) (lf 132507192107241) (lf 136351119769646)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 139104597410012) (lf 136353267253326)) (node (lf 66524816023607) (lf 139103322218709) (lf 3162467) (lf 66524816023607))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb23ecc6510c01 0x1223edc7a508e6 0x16542e047dd806a 0x181431b85a08b83) (w 0x1f7e31b86348c0b 0x1f8631a86370c39 0x1b823f1c01b064d 0x17da3f2c27304e2)) (q (w 0x1fa631a87e78c6e 0x15523f5c4730aa1 0x18c23f6c5910c6a 0x1fac22b87ef8fb2) (w 0xccc3df47f188e6 0x1fd619986ae8fe7 0x7da3fbc5930c0d 0xbdc1e947f9827e))) (q (q (w 0x1ff6163831e8ff7 0x18623ffc1410929 0x16542d148018ca2 0x168e0ae819c8b2b) (w 0x200e3e783330f59 0x2016043812b03f1 0x8f2403c01d064d 0x70411c48098156)) (q (w 0x203615b83269017 0x203e349815d0d2d 0x1cbc408c3330e71 0x205619987549027) (w 0x1c16382827f0d31 0x205e139826f0dc5 0x206607f81c50029 0x206e16b84630925)))) (q (q (q (w 0x13f240ec1df0a99 0x20862ab881f8fc2 0x12ca411c4bb08e6 0x71a412c199006e) (w 0x5cc2c0482783a6 0x1044217482982e2 0x20b609684689057 0x20be3ad82510e7d)) (q (w 0x1c8a418c21f022d 0x20be417826704ba 0x20ce32286470be9 0x17e241ac5970c85) (w 0xecc2b445f98bf6 0x113422887b9044e 0x20e60d58294906f 0x1a5a41dc8350b39))) (q (q (w 0x2ec00a483d84ee 0x19442f2483f816e 0x392421c5f31083 0x1b3400a483b9076) (w 0x210432146cd8ebe 0x1b7c3b880148ebf 0x1d0c3628014908b 0x1b3c3b080148d8b)) (q (w 0x1c9c36080148d9f 0xa8c2c785cc8d83 0xffc15a47618b56 0x5e414948478806) (w 0x20c2424c2650b0a 0x13dc37248318446 0x1b4400a484b8e8a 0xa7414f83d28da3))))) (q (q (q (q (w 0x213e31b85dc909b 0x21461ba85a18b42 0x18c4429c6510bb1 0x215e2aa837510ab) (w 0x1a622cec8010b39 0x52400c26f04f6 0xa4a42cc7090d7a 0x2176132885b833e)) (q (w 0x1c7a1fdc3fb0569 0x217e388870d0722 0x45a430c6470c89 0x68c08b48638282) (w 0x1af43708865849a 0x219e0ba87030e2a 0x1e1436588650dd9 0x45a432c1750e56))) (q (q (w 0x1b7c3808869833e 0x93c418486b8f76 0x1af638187150d7a 0x1c02418c85101c9) (w 0x45a428c86b0346 0x1602365c7850d96 0x45a3c2c44f08a2 0x1a4a36fc7bb0dbe)) (q (w 0x21b6370886b84fe 0x21be140827d0d29 0x163c2d5487190da 0x1140ce458f8206) (w 0xcc0ce45ab82b6 0x17c0f5801510e7 0x21d60a8823d0472 0x1a5243bc5d906e9)))) (q (q (q (w 0x14d42b2487984e2 0x21f6209858890f7 0x8e2434c1a310d1 0x21fe127828f02de) (w 0x159c228853910c5 0x1482431c0fb0aca 0xe411c488188a2 0x56c36748838476)) (q (w 0x5740cb48858de2 0xa6c14f838c910f 0x222e0ae84b29113 0xa3a446c4f70b11) (w 0x14d4290488f834e 0x224e21d84b09123 0x179a44ac4150b11 0x22662ed88978c8e))) (q (q (w 0x1fdc2ef489b8786 0x45a44ec37508b6 0x15942b381e3028a 0x3fc0fa489f82ea) (w 0x20dc44f88a181f6 0xa4414a854f0766 0x1ca41bc21501d6 0x35e0f0836901ae)) (q (w 0xc9c18f80370091 0x228e14d82d0913f 0x634452c1d503e9 0x35a453c8a110d2) (w 0x9ec37140d780a2 0x9e434b48a98d26 0x21a2455c8a90502 0x21a6450812d114a)))))) (q (q (q (q (q (w 0x228609684f508d9 0x52456c12d0339 0x13dc34e86970b56 0x19dc1238700915f) (w 0x1a6413986929163 0x9d414086e49167 0xa8423748b39166 0x11cc22d48b58536)) (q (w 0x56c439823c916f 0x1ba400a48738b0e 0x34403948b98d72 0x52029c05306d2) (w 0x1ab2068c75d0d92 0x1ca1b4c6b1086e 0x2bc3c946c983ae 0x114428f475d8d06))) (q (q (w 0x56c0cc48bb8896 0x3ec09a48bd808a 0x23060a0850a917f 0x230e08f81a30335) (w 0x934462c1b50471 0x11342288562918f 0x232e0df81f69193 0xb6428548cd8106)) (q (w 0x164e2c9861e919f 0x3c01d84b30881 0x1bb41c886fe8c3f 0x1ebc1f2879291a3) (w 0x5f425946838d06 0x194430648d382e2 0xc9a46bc63111ab 0x44411448d98596)))) (q (q (q (w 0x18dc31348db8216 0x237605e80ee8c4f 0x142246fc6510c45 0x51c28548e18972) (w 0x23960df823a91c7 0x188a473c8df0c31 0x18c42ab4835906a 0x23ae199878a91d3)) (q (w 0x18d42b885910c91 0x23b622784e08b23 0x8ea477c023064d 0x18ca478c1d303b6) (w 0x5c40b248f390c2 0x162a47ac23b047e 0x14bc2aa458b8c7e 0x23e61cc855491ef))) (q (q (w 0x189247dc52d0d65 0x237c31848fd8c8e 0x1452480c51511ff 0x180a481c5970c46) (w 0x1ad2312c6250c8e 0xb7424c48fb91f6 0x1fb63f68648920b 0x594127816f051d)) (q (w 0x183424d416982d2 0x218430d460d8b2e 0x24260d3850a920f 0x7fe37081ff0dc9) (w 0x23e2485c52d0ae1 0x112c21f48f98402 0xfa42b6443f8202 0xe401d84b6921b))))) (q (q (q (q (w 0xd401b84b6921f 0x244e199877a9223 0xfea48ac4730aad 0xd8c2a443fb87f2) (w 0x24660d386ae922f 0xf5248dc52b0b05 0x1884309491d817e 0x5c40ba8198923f)) (q (w 0x248e09e81989243 0xd42307c6470c1d 0x84c147492586ba 0x24a61b38584924f) (w 0x24ae14e829f07b5 0xbac2e2863f0ba1 0x3f447a42eb8546 0x160a47ac23f0ba3))) (q (q (w 0x12ec2b9492d84a6 0x24c60a5823e925f 0x10aa499c3590855 0xad449ac35906b6) (w 0x24e61978754926f 0xca23fcc7f9117d 0x1ff249dc4f3058e 0xde421547fd89e6)) (q (w 0x24fe1f982b4927b 0x25061cd83f10855 0xad24a1c0ed085d 0xfcc1e9494586c2) (w 0x25262758938928f 0x141428481450925 0xe6c1cf82b49297 0x253e2748588929b)))) (q (q (q (w 0x8aa4a8c3af0569 0xc2c1ea49538216 0x155447f851692ab 0x165c311851292af) (w 0x25663f784588c47 0x15842b381df0a95 0x257611d872292b7 0x1d624afc4370ea5)) (q (w 0xc943a249618aca 0x15940a3849092c7 0x5142b349658ac2 0x25a63fc81fa92cf) (w 0x195632f86550029 0x197e14a81db0525 0x165e2cb86430ae5 0xa8c000858b0b89))) (q (q (w 0x1b403480270b17 0x13c421e40698136 0x78c2a6406d89ea 0x41400a496b8af6) (w 0x25b60e081fa820b 0x8fa4b7c33100d1 0x4d40fa49718382 0x8f24b9c10d041a)) (q (w 0x1d840814975849e 0x25de24585608ec3 0xb3221ec44b0879 0x4fc08b497985aa) (w 0x7dc0fd81db02ae 0x25ee0e0823b047e 0x1bac4bec32f0df5 0x260627784e512ff))))))) (q (q (q (q (q (q (w 0x260e27782f7063d 0x15924c2c3f50b05 0x1c024c3c561028e 0x13b444949898b06) (w 0x25564aa83da9127 0x167a4c5c1c10a51 0xb9c2c5498d8c8e 0xec180498f85be)) (q (w 0x45a4c8c3d507a6 0x261c2bf81db02fa 0x14742a449938aca 0xc44270499583b2) (w 0x165e2cb85e489c3 0x142a4cbc4bb0931 0xa424ccc58708f6 0x26342f3499b81ce))) (q (q (w 0x26362c3842e8bcf 0x1f419bc3370b15 0xcda4cec37506e2 0x11d408e4337867a) (w 0xf0a19ec45d08ae 0x181c31085eb01c6 0xd5c2f885af067a 0x2674000898f0b1a)) (q (w 0xb9c15c807f066e 0xea44a8407f85be 0xb9405783c485bf 0x14140bc84e085cf) (w 0x186427e43378a16 0x17aa1abc651067b 0xf0423ac6130c42 0x78c11c45af893e)))) (q (q (q (w 0xb1c1c6461383b2 0xf7c1e249518836 0x13dc491819c931f 0x267642184209247) (w 0x17ec315499f8786 0x14824d0c5ed0a26 0x15e427149a38382 0x42c09e823d0a16)) (q (w 0x7642c38133038e 0x269e267854c934b 0x49c0f581170ace 0x147c29481d9134a) (w 0xab416b834f08d2 0x161c25882cd12f2 0x132c24a49a58876 0x14fc29b81171353))) (q (q (w 0x45c2b289a89357 0x14841ac81b903d6 0x50415a89ab0a3e 0x26b619586f09353) (w 0x26be374834f0826 0x14a40ec89a7022d 0x120437d89af0a3e 0x4cc4d482ad08fa)) (q (w 0x1ae4233846f0282 0x10ec2c386e90dea 0x269e12888b288fb 0x2bc3718677047a) (w 0x19442f2898f016a 0x1c041ef856d0c86 0x1bc415a852b0a76 0x104c16186930a3e))))) (q (q (q (q (w 0x1bbc23e89a50702 0xbd401d84b90dd6 0x12c416e82fb05fa 0x1ba437a86b9096e) (w 0x2d6005843b0b0e 0x177431b85d50635 0x11f619686f085eb 0x1bea4c7c6eb0826)) (q (w 0x26962c3832f0a16 0x45a4d4c3df0e01 0x25940e989af8996 0x10824d8c565130e) (w 0xc8a2eec5dd0fce 0x1bea3f3c41b05a2 0x106c4c749b38656 0x26de0b08970936b))) (q (q (w 0x49c4dcc47f08d1 0x14fc29d811709c6 0x10ec05a851f02b2 0x161c15786f50d72) (w 0x17362e682a282b3 0x26ee43689b71155 0x17cc26389a90841 0x176419586510df6)) (q (w 0x26f609e88be9353 0xcc191c5870645 0x27060e088aa937f 0x10744e1c0c11155) (w 0x3ac04849c5883e 0x6ac109829503ee 0x234c13684e3022e 0x148c11c853f0a76)))) (q (q (q (w 0x161c157883f0382 0x1ae44e286f11156 0xe400586e90dea 0x26d416889bb137e) (w 0x56643681590dd2 0x5660ac803b1375 0x8fa41fc2770dc5 0x26d640c85290952)) (q (w 0x191432385f50841 0x191e1ef856d0c8b 0x12dc40c817302c5 0x22aa4ddc5870a52) (w 0x25a24dac6e9136a 0x1b840e189b500b2 0x544dd843b10d6 0x21ae35c86e902b2))) (q (q (w 0x540e182770dc1 0x14a440c86e30d72 0x56443586e9094e 0x1c0412e867682b3) (w 0x21da0e1c3df07c2 0x70c4c4486b8ca2 0x9fc37041c387be 0x1a4c45581c110ef)) (q (w 0x11f623e86ea9313 0x14dc4dac9890a45 0x8fc4d380c29377 0x262c0e084a90472) (w 0x1c024d3c0050006 0x26fe295853b0c8e 0x2716092821903f1 0x70a4d3c9a71155)))))) (q (q (q (q (q (w 0x269c43b41c387ba 0x45a4d3c4190d26 0x49411c853f11a6 0x7044b684a90a46) (w 0x190c2b749c79316 0x90438085d90ca2 0x8e4295853b06ea 0x271c254852300ea)) (q (w 0x1bd435c898b0382 0x22aa4e4c8ab0972 0xe5432b8087138e 0x21dc37a86b91392) (w 0x263c37682b90d26 0x26ec37f89a70dd6 0x263e37b81590b0e 0x105437888d1137d))) (q (q (w 0x1ba437782ff0836 0x22aa4d3c537055e 0x94433b49c79316 0x15542ba81ff07d2) (w 0x176432886310c86 0x20411e83750482 0x23444e386e1038e 0x1bc437586930572)) (q (w 0x104420c83d10dda 0x1bfc38089a7082e 0x14ac29f85370a76 0x129c255851f0a52) (w 0x12e435c86f7131e 0x2060ac80050006 0x45c27181291371 0x7fe01284688253)))) (q (q (q (w 0x4a408589ab08ce 0x10ec28f853f0a76 0x161c0ac8081055e 0x1bc2040c6f50d72) (w 0x13bc2c441598856 0x14fe04085888957 0x26bc4b2457589de 0x209c2b245d9930e)) (q (w 0x209c0de85d8904f 0x115c3f78556904f 0x1bdc37d898f88e6 0x147c2508588934f) (w 0xe144d5c3630943 0x271e19986fa935f 0x272604085370941 0x12824e5c5fb0bc1))) (q (q (w 0x20624e6c4b9137e 0x23444e649cf82c2 0x27461f28676939b 0xd8c4e9c3670855) (w 0x18024ebc08113ab 0x275c250435786ae 0x26bc4e489cd0de2 0x1bbc2ba86e9059e)) (q (w 0x274c25045758102 0x2c0b14601871e 0x270c00a49af838e 0x148c35c86e900be) (w 0x15d41ed83d306ce 0x12e44df45758102 0x18842eb831a937f 0x270e25185888baf))))) (q (q (q (q (w 0x1baa2bac5750102 0x8c1c349c98656 0x26ae4d589cd870a 0x1bc24e9c3630855) (w 0x128404089bf13aa 0xc7a4dfc0810dde 0x209a4ebc325003e 0x209e29b86f50d72)) (q (w 0x148c413821d0ac9 0x23441c985370cae 0x15d44d586ed000a 0x18022bac38f0102) (w 0x26fc2ba86f10102 0x18064d686ea8aeb 0x2041e983670941 0x20604089c30aea))) (q (q (w 0x12861ba86210bbd 0x15d631a86370bd1 0x1b8a413c23502c5 0x1b8e12082450472) (w 0xa3a4d5c38f0855 0x13b429f49bf8356 0x13bc4e440818102 0x273416783848a7f)) (q (w 0xc7c4eb82d09387 0x271a4e6c9c905a3 0x1ba404082b50992 0x161c3f349d98dea) (w 0xd44e781628fcf 0x27761d0896493b7 0x1bfc239835708ad 0x12dc21a851b13ba)))) (q (q (q (w 0x1ba437a86b913b6 0xd5e27786f70df6 0x1fc228dc3a10855 0x10d428d86ff1356) (w 0xd5c29185290a56 0xc944eb82d1056e 0x1bec37484ef063e 0x2764378897f0dee)) (q (w 0xc34264831109a2 0x20437a86e9056a 0x8445f43578972 0x277e0fa81f71357) (w 0x1b824f0c32f0dd5 0x128430349c19382 0x218c03a845d071e 0x86c0fa81f70232))) (q (q (w 0x26aa250c539022e 0x15340fa81f7021a 0x9fc37084a1103a 0x26242918529086a) (w 0x1bac34986ed0572 0x1bc41ab84150826 0x133426886b913b2 0x1ba404082b50dee)) (q (w 0xe441343578dea 0x104420c86008943 0x49c4e789ae904f 0x120c2338469004a) (w 0x12dc0ec81170a9a 0x10ec276851f0a52 0xc3426684d106ae 0x1bd435c8081056a)))))))) (q (q (q (q (q (q (q (w 0x14fc37d40818dd2 0x1bec19986f086af 0x1f963f286e48a7f 0x15942ec82210422) (w 0xdc24d7c6f50d72 0xb4437582b91352 0xd7437689af11a2 0x132415a834106b2)) (q (w 0x1ba437a853f09ca 0x1bc437b8081066a 0x26c446884209353 0xf042f286510be6) (w 0x271c263870107be 0xd041ac835d0a42 0xb74253830d056a 0x1ba437a86b91352))) (q (q (w 0x129e3788081066a 0x1bec1a383571399 0xd0c15a830d0992 0x1ba404084a70dde) (w 0x10aa1abc6f10dea 0x179615a84a78622 0xad416f835d12c9 0x26a627789e08ca3)) (q (w 0x1bec4f0893d063d 0x17fc31f85c4863f 0xb444f045c58546 0xc3418889a9063e) (w 0x1bec1ab80810dd2 0x2043748936863f 0xc7e37a831f06ae 0xd5c18f84c9126d)))) (q (q (q (w 0xc7e04086e90dea 0xc7c1abc41b1391 0x25ec37045ff8df6 0x1bd435c88ab04fe) (w 0x24de02e80610d26 0x1ba420c893d869e 0xabc2ff831f0102 0x22aa4bdc6fb1392)) (q (w 0x5cc0be899f1012 0x1bd42b583df09c6 0x22cc12988aa9013 0x1c044e4c583135f) (w 0x25944688809139b 0xd641ae835b0dde 0x17fc4bd82b50686 0x20419a86e90dea))) (q (q (w 0x202623984568bff 0x20437482af1279 0x17fc37884130822 0x2694375493d863e) (w 0x15ac2718179082a 0xd6c24689cd0dea 0x24f415a865106ba 0x1bc404086e90dea)) (q (w 0x205a246c31f0bfe 0x148437284a90472 0x17644d881db0442 0xd741ac86b90aca) (w 0x1ba424684c9056a 0xdca2ffc0810dea 0x24f62fb8817909e 0x25ee4cf842101c6))))) (q (q (q (q (w 0xf7c2ff88d10d26 0x1c041a186ef066a 0xad41a086ed098e 0x1bd4374848d0992) (w 0x88445945ff8102 0x7d22ecc5650bb2 0x46408b89a58426 0x10d4254845d118e)) (q (w 0x22cc45581c10a42 0x1b842f085fb0c12 0x1bd435c827f06e2 0x3ac21945e18d26) (w 0x26c61ca86571166 0xae42ec86ff0bc2 0x17fc37884150dd6 0x132c18f83350d72))) (q (q (w 0x1bb41ad835d06b2 0x123426482b50682 0x1bdc04086f50dd2 0x12362768588863f) (w 0x4fc2b345d9863e 0x45a2f0c48308d2 0xd7429c82b509a2 0x10ec2f085650bff)) (q (w 0x58c25b49cf89da 0xc34268800b02c7 0x11a24ecc2b5069e 0x264c2c149e3824e) (w 0x14d415a835906b6 0x12841eb4993899a 0xc3418884d1096e 0x13b421d8343056a)))) (q (q (q (w 0x17262e482a28943 0x13b421d85e10bfd 0x1ba4040838f063e 0x191a4f2c6b90dea) (w 0x264c38084b90a56 0x1ae437a86e90102 0xb744ce83c08c8f 0xabc2718173096e)) (q (w 0x14840318357069e 0x13b421d83350c8e 0xef42ec86fb063e 0x2044c9870107be) (w 0xd5e35c86f50dd2 0x195c10e82270fc9 0xad41a086ed0726 0x14840e9811709a2))) (q (q (w 0xe3c4f285e1139e 0xc7c276843b06ae 0x1ae437a86e90102 0x119c24185fe844f) (w 0x1403182cd0a42 0x2d21abc4ed0876 0x5cc25b82ff0006 0xd5c1a782af09c6)) (q (w 0x89c37884150826 0xc7c276843b077a 0x1bd437480811326 0x1bba05ac5d90d72) (w 0x1bec2ec80b5104e 0x11a401282cc816b 0x276c192422788ce 0x119c3ff846e86af)))))) (q (q (q (q (q (w 0xd041bc85e48bb3 0x20437486f50702 0x15340f1823a86f3 0x133403080630a42) (w 0x1ae415a834f13b2 0xde41de80810dd2 0x13b42ec89c70de2 0x2d418f86f50876)) (q (w 0x271c3788081126a 0x160c11781c68703 0xbfc0948521096e 0xd3c157835d06b6) (w 0x8c086810b03f2 0x5040a38003000a 0x105411382cd092a 0x1ae41de83790702))) (q (q (w 0x2d42ec80810dd2 0x1bd418f843b09da 0x7fa094c9c70de2 0xe40868015092a) (w 0x148425b83d70a9a 0x128418684cd0622 0xd0c1a68411056a 0x271c37881290dde)) (q (w 0x1bd435c80b50bb2 0x13b421d80810dd2 0x11ec2b040b5863e 0xbec1ab84b68253) (w 0x71e276843b002a 0x71c165880708dd 0x58a0e3c4ed0876 0x4cc237416385fe)))) (q (q (q (w 0x6f40b18003059a 0x89c23f81170372 0x71a0b1c4ed0876 0x71e26586e90d72) (w 0x1bc41ef88d112f5 0x58c0e384150d26 0x1bbc37685210252 0xd0c1a0835906ba)) (q (w 0x132438082b5068a 0x1ae405a84c70996 0x20419a86e90dea 0x270a040c31f0876) (w 0x271c37883a10956 0x106c30040b58dd2 0x2d637d80b50826 0xad427782ef05a1))) (q (q (w 0x2d437a86e912fe 0x4a61788946816b 0x148a0b1c1410921 0x14fa0e3c5390372) (w 0x26b437d41ff882a 0x7fc4f042d18dd6 0xa8a05ac0b50df6 0x82432b41ff8b96)) (q (w 0x14a40ec854c863f 0x26bc2c243458a3e 0x8409a4357908e 0x15340fa81f7021a) (w 0x1b840e08523103a 0x1ae42b588ab04fe 0x1c0209ac6930dea 0x271c378813506ae))))) (q (q (q (q (w 0x20437a86e9016a 0x4d62728588816b 0x71c43b4357816a 0x1424243816f022e) (w 0xbbc34984b30a0a 0x1ba415a80b509ca 0x11f435c86f50102 0x7542138290838f)) (q (w 0x14e411085230aca 0x121c45981a9022e 0x1ae40e385050a12 0x2d427286f50102) (w 0x1bd4040894b06ae 0x17b205ac0b509ca 0x3041ed41c78bf6 0xd5e4dd80b485df))) (q (q (w 0xcac37d84e51295 0x1bd41bcc4ab0dd6 0xd8c0ac83570102 0x26ca0acc0b506ce) (w 0x252c37d438189ca 0xde437844a18656 0x2d41ab86f50736 0x8044e043798102)) (q (w 0x269c37883ab0cae 0x139437582b90702 0x10d429186f709de 0x1bb42c4838f0a3e) (w 0xd5c37f80b506f2 0x7a44e0437982b2 0x18842ef89a706ea 0x1bec23984570c0e)))) (q (q (q (w 0x3ac45941e98dee 0xe5432b84310703 0x1bec19586f103d2 0x1bfc37b86ed0572) (w 0x139428f84350a46 0x13bc4e184ef0dd6 0xde40ac83570dd2 0xf417f41598b12)) (q (w 0x10820f4c4b1095e 0x1bea1bcc3df0bee 0xde22e5c6f71012 0x1fc21bcc6350c6e) (w 0x1bac15c86fb1362 0x7a421a894b0dee 0x1ba437a8411082a 0x1baa2f0c5870dfe))) (q (q (w 0x161c250c6f50942 0xd8c1b385e10de2 0x56437689b50a56 0xd5c04080b5055e) (w 0x1bec1bc87ea8bcb 0x1064377894b0dee 0x178437888d10bca 0xd8c29d83670e02)) (q (w 0x1bd437689b50a56 0x1bfc0ac8587055e 0x2d604080b506ae 0x1bc22f0c241051d) (w 0x2d4209841b0942 0x2041ab81590b0e 0x5661c78430816b 0x15fa1abc2510475))))))) (q (q (q (q (q (q (w 0x104421544a1908e 0x17b620a842a8bcb 0x10ec2fdc9890a51 0xb1c1c240b5816a) (w 0x180608c84588bff 0x7d231ac0af0d25 0xf1a31bc1f70042 0xddc071807d00fe)) (q (w 0x181c31085df0bd6 0x1bec32886ff0b96 0x1bd437986b70dce 0x1bdc15c83350dd2) (w 0x85c2b2407d84fe 0x1b8403e894b00ff 0x1bac34988b304fe 0x148421a8589082a))) (q (q (w 0x1bbc4c080811312 0x1ba415a835d06b2 0x1f637680b50dea 0x1b2221fc2a1087d) (w 0x40421e405580aa 0x72e07f81ca887b 0xd3a099c0fb0265 0x11442a4434f853e)) (q (w 0x152e228854a8a93 0xb4a220c1010881 0xa6c16642d38536 0x72607f81c8859b) (w 0x59a1a9c29f06a5 0x3f40b2416781fa 0xbfe14e82fe82cb 0x4da1a8c29f06a1)))) (q (q (q (w 0x113440d413781f6 0xb3e14d82ce8c0f 0x20722a3c4510a8d 0x11442a6462188a2) (w 0xc0e14e83028a9b 0xc0226fc44f09bd 0x11342474301853a 0x12462268490891f)) (q (w 0x138a24ac44d0929 0x113c26d44e3889e 0x137622784dc89b7 0x1ff2249c44d0925) (w 0xa7c49246478836 0x1ae622889168ca3 0x25e2036c10100d9 0x11444ca429b8536))) (q (q (w 0x1f961b3896a8d93 0x146a3f8c2831165 0x3dc0d9451b8826 0x3ce079811c81ef) (w 0xaf208ec0f5029d 0x3e421c414f852e 0x6ce10a86bc81f3 0x275a15ec4f71179)) (q (w 0x21c4e24439882a 0x1fee20c87fa8d7b 0x5a23fec4131281 0xa1c434416981fa) (w 0x42608489728fff 0x187a403c691115d 0x41c43a461f8202 0x62c680009037))))) (q (q (q (q (w 0x40a2c6c5a50205 0x16a408145a58b4e 0x7462db81d08207 0x1662151c5c70545) (w 0x170c2cd45998b86 0x7462e181d08b37 0x16922d3c63f0b61 0x190415145a58c82)) (q (w 0x16a631785c88547 0x7fa000c5f10001 0x16e42da41ff8be2 0x3ee07d80148b63) (w 0x52080c1010029 0x3fc00a40fd81fa 0x41e083801481ff 0x522dac6910029))) (q (q (w 0x1b6c00a45b78da6 0x170e36b80148b73 0x522e3c6750029 0x1b5400a45c98dba) (w 0x1e0038116802b 0x45a006c00d022d 0x1b1c08b40118022 0x110c14c80f8822f)) (q (w 0xa663b186d081f3 0x1102221c2a10879 0x50430344418896 0x1b6225806c8be3) (w 0x1f92303c35d0d91 0xa84080462f88a2 0x45e3b181168203 0x16da2dac69d0b69)))) (q (q (q (w 0x1db42dc45b78eca 0x170e3b485c28b73 0x17222e3c67f0b8d 0x1d9c00a45c98ede) (w 0x18fe14388a6802b 0x1f230fc0390c3d 0x2d415a83410686 0xd3a03ec6f50dd2)) (q (w 0xd062c48413126e 0xd041a1c4110b11 0x2d403e8981055e 0x421a0c48d00fb) (w 0x18840ef858502e2 0x50409981f70ab6 0x18c166852108de 0xc2c1a7800500ba))) (q (q (w 0x104411382ff055e 0xf41a08413082a 0x10ec44984ed095e 0x1ba404080b500fa) (w 0x124c285407d8dea 0x20647681790216 0x85c37041339296 0x1ba421e851e8683)) (q (w 0x1bd415a89d500fa 0x1bd415a89350dd2 0x262429046418dd2 0x19d603e86e9087a) (w 0x19fe006800701fd 0x32a348c3dd085d 0x32e2b8864f0b36 0x17ee374843d0bf5)))))) (q (q (q (q (q (w 0x11dc3b046c780fa 0x1b262ad828e88ef 0x444368c03902c9 0x18bc2a6823b0472) (w 0x1744b4462f908e 0x18d433b46d3800a 0x8ec01c80c28c6b 0x15c412086e30dab)) (q (w 0x18d41e188410c86 0x211c33b87010da6 0x21b421583dd080a 0x1bbc37a86e91156) (w 0x1b1c28e83350a56 0x22aa31ac6410cea 0x1b5e37a86e90c5e 0xc36dc0c30475))) (q (q (w 0x8ac45f828901d2 0x7dc0fd81df027e 0xe0436983b906f6 0x1b5c21788ab10da) (w 0x2c03088f48daf 0xe841a788ab0dbb 0xabc03e86350dae 0x19d4363851d0c82)) (q (w 0x7dc01080908c6b 0xe041dc855d03ea 0x1484217842b10da 0x1f4374843d1312) (w 0xd1c32083f3055e 0xdca31ac635069a 0x2612320c55510aa 0x18d42fd467584a6)))) (q (q (q (w 0x24b438045fb80fa 0x14841ae85288c6b 0xd3a36bc9890d8f 0x262445585290dba) (w 0x1ba421e86d70dc7 0x1f42fd84110826 0x175e2eb85ea8bf7 0x162236bc4e70b11)) (q (w 0x17fc375476589e6 0xd6c1b389b48ecf 0x26244e985228edb 0x1ba437a82b50eda) (w 0x142c0bc88ec8edf 0x24cc3b747e58a0a 0x1ba437a82b50eda 0x20763af83c48edf))) (q (q (w 0x9141f280b10ae6 0x215623c8760904f 0x1dbc434c41512fd 0x9444e883c490eb) (w 0x52c11f82390156 0x21de44b860f093e 0x1d4449c0af01c9 0x117c07481fb0cee)) (q (w 0x21dc2cf87e50866 0x9fc36386e1086a 0x1a4c45589891166 0x229e2b586f905ca) (w 0x229a457c3e505cd 0xad42fd88750eda 0x1bac2c386e90dea 0x1dbc20886ef082a))))) (q (q (q (q (w 0x14ec4e4476d80fa 0xad43b68701108e 0x26d229dc6e90dea 0xad429d835906c6) (w 0x25fa29dc6f50dd2 0x1db62c484f309ce 0x10544f0476f8bf6 0xd3a453c76f10eb)) (q (w 0x18bc0fd852300ba 0xcde19b847b08be 0x195c33b80791125 0xcdc219838101d2) (w 0x10d437088770b3e 0x1b8c45588b304fe 0x17ec37a86e91312 0x1a4c376856b077a))) (q (q (w 0x1bec03e86f905ca 0x104c20a86eb114e 0x14ec157876f0b0e 0x117e2a68522866f) (w 0x1624317c4f313c1 0x21d437d85fb0dc7 0x241c2b7476f8df6 0x9341a7845e90eb)) (q (w 0xee410a8291119a 0x44003809090ef 0x6ac0d481f70a72 0x26641d982170ac6) (w 0x9fc370887708f6 0x1a4c4c488ab1166 0x1bd42c48413084e 0x22e229cc5fb09ce)))) (q (q (q (w 0x21de0068011000e 0x1dba449c3350a45 0xabc2b583370a72 0x1b4219bc3bd0a76) (w 0x161411d823909b2 0x262445589af0806 0x14ec03e83370e02 0x17ec208876c80fb)) (q (w 0x14e61298584866f 0x1f603e83370ddd 0xcde045808d1171 0x14ee0e085d112e1) (w 0x12ec28988350ad9 0x1faa2e8c52d086e 0xcec1ca83c30aea 0x17ee43086028aeb))) (q (q (w 0x10dc25d85cb0ada 0xadc2c484ef0df2 0x15d437689c3070a 0x3ac3498657015e) (w 0x19dc1ad836107ba 0x14b41f886ef0802 0xffc380807d0dfa 0x1bdc37486f5056a)) (q (w 0xc7c2a945758df6 0x15c432487df0702 0x10c42ba86e51162 0x14b4200836107ba) (w 0xffc380807d0dfa 0x11cc37486f5056a 0x15b218fc6f70df6 0x21040f486430972))))))))) (q (q (q (q (q (q (q (q (w 0x2bc2e883c30df2 0x105437686930676 0xf7418f85870826 0xfc437784010cee) (w 0xffc38086fd0a5a 0x10fc37486f5056a 0xc7e37b86fb00fa 0x15b42bac75f0785)) (q (w 0x1a4c25c833b015e 0x161c209894b0dda 0x1bf437f852d0dea 0x22641b945cb80fa) (w 0xe5403c85d18786 0x253c4e1476d8676 0x195c057876d0dda 0x1bf41ad80eb0d26))) (q (q (w 0x19dc2e5843100fa 0x1bbc1ff87010802 0x1bfc18f83dd07e2 0x1ba437a82b506c2) (w 0xc7c3f886e4863f 0x15b43af83c0863f 0x1be437584bb05ca 0x172e2c484ed09e6)) (q (w 0xcec19787670dd9 0xf74380852d0b96 0x1bec03e86fd0dfe 0x12ec0f486f88b97) (w 0x144c2b684350972 0x17a442086270c86 0x1a4c19d80af0786 0x161c20984150dda)))) (q (q (q (w 0xd6c1b083dd0b96 0xfc437784010cee 0x1f437e86ff0a5a 0x1bd415a83ff0e02) (w 0x172e37d831f0dd2 0x15b421a84b903d1 0x210431386430a26 0x19020f4c3c30bd2)) (q (w 0x7f4148407b80f6 0x15c42a982411166 0x1f943ef864308e2 0xf0c0f485e91082) (w 0x1bb4349833b015e 0x1b5c2098415084a 0x14b418f85cb09ce 0xffc38083dd0dfe))) (q (q (w 0xfc437784010cee 0x1bf437486f5056a 0xd04459431f80fa 0xd842b2869304fe) (w 0x1ba437a82b506ce 0x71c304431f863e 0xb9415c84570782 0x88411288768683)) (q (w 0x23842b943f18dea 0x2c42ba857087ff 0x17041424401848a 0x132c28445cb8c9e) (w 0x1d9e18f842a8c83 0x1db23b7c0e91165 0x50c43b47e5815e 0xa44149858303be))))) (q (q (q (q (w 0x1bd445989af1092 0x16862d080e4914f 0xe5403c88b186e6 0x19dc05783810cae) (w 0xc7c34984330ede 0x1f437e833b0dfe 0x241e1ae8582917b 0x22f437684130ecd)) (q (w 0x245e0b984e2917b 0x10ca492c4af096e 0x89c37b4433863e 0x15443f5843508e2) (w 0x214c47e86310a26 0x1c041b9852d0bb6 0x105434988a700f2 0x1f437e86e90b0e))) (q (q (w 0x7407d49338dda 0xc7c499842e926b 0xeac32b838f0df6 0xad41cd86ed0676) (w 0x1f437e86e90dea 0x1ea499c8bd0dfe 0xf9431a407b8402 0x18d634980af0eda)) (q (w 0x91c2c8c5910aa9 0x1bda49bc52d07ca 0x16f427687df122a 0x9040be828509be) (w 0x24dc38085830afe 0x162431a86e50412 0x1bec3b786771156 0x1bb432b8933084e)))) (q (q (q (w 0xe3c1cd83ab06c6 0x1ba437a82b5117a 0x1f437e86ff063e 0x89c0d589aa8c6b) (w 0x11c414a81f703ea 0x15440d8843503fa 0x18c428b85130aaa 0x14b42ed885311fa)) (q (w 0x9fc38083730dc2 0x105434988a700f2 0xe3c374842f0b0e 0x1f437e86ed0676) (w 0xe6c1d58657063e 0x22cc37486f5056a 0x89e31a86ff0866 0x1a4c31ac3e50fc9))) (q (q (w 0x195c45980e90cee 0x2bc45847e58702 0x3a433b869300f2 0xe0432b83951166) (w 0x104c21548a78676 0x1bf418f88a70dda 0x247c2ef48a780fa 0xae421b83710932)) (q (w 0x2732458c33b05ca 0x1f437e831f0fca 0x229c1cd86ed06c6 0x89c37486f5056a) (w 0xdc45c42278dfe 0x1d9e20887668fcb 0x10dc3f588d7132d 0xb2c2ec48a78a5a)))))) (q (q (q (q (q (w 0x110445386f709e6 0x1ba44f087fb0df2 0x1bec37f86fd0dea 0x1c02453c3d305ba) (w 0x2fc45c88a70cea 0x1fc401d86e51156 0xd641b183d307aa 0xad403e8767071e)) (q (w 0x104418f86e90dea 0x20c233ac2270dde 0x165407246e58572 0x10dc24c86178c2e) (w 0x1fec4a586f90972 0x1e437286eb09d2 0x195c16e80ab0d26 0xeac37683d307aa))) (q (q (w 0x17941c7839b06b2 0xad433a86d70dee 0x1bf418f86e90dea 0x89c377841100fa) (w 0xe6e1f28400844f 0xeae26284c30ec1 0xa5414881750359 0x6a412782928803)) (q (w 0x89c1d484328987 0x10ce37486f5056a 0xf94057852b03d1 0x3a410b86770aca) (w 0x1ba42c386931166 0x1bb20f4c6ef10da 0x10ac20981e90676 0xea418f807d0dfa)))) (q (q (q (w 0x10cc37486f5056a 0x12aa0f4c6ef044e 0x150403f44c5882a 0x13140f487011166) (w 0x1ba437a82b50752 0x10aa0f4c22710da 0x1ba437a82b50752 0x179e2f380e48ceb)) (q (w 0x1fc60578767915e 0x22cc03c80e90cee 0x19d420986ed0d26 0x17b41c086570dd6) (w 0x1bd415a83a9063e 0x1bbc21982270dd2 0x27220f4c1e90df2 0xc7c0f487010a82))) (q (q (w 0x89c37486f5056a 0x89c1d4831f0bca 0x7a637486f5056a 0x115a113c2f71249) (w 0xf941e1431f8572 0x1b4a2f2c0af0867 0x189c2f445ed80c6 0xf064d083c08ceb)) (q (w 0xe32369c2151335 0x7c1c647fb856e 0x21de37a88769063 0x1026204840b0569) (w 0xd4a453c4bb0ad9 0x22f61c5838500ba 0x148248ac43b0689 0x17bc1f7453d8a7a))))) (q (q (q (q (w 0x19142b843ef8b52 0x245415680b48b53 0x14b445340b58dea 0x30417e83d68bdf) (w 0x229e42983728c8b 0x245623782d708d1 0x1082492c2530479 0x2ec11e4933927a)) (q (w 0xd424a0c161127b 0x4a44a3c3d700c2 0x104415783f305e2 0x25a625c84fc8253) (w 0x1b724b5c2b906e1 0x55c27146dd80c6 0x2a24b9c4b7095e 0x35e14880a701ae))) (q (q (w 0x93c4bcc1570479 0xab416188bc92f7 0x260620984308587 0x1844c9c30107ad) (w 0x26564c883510016 0x266619684310de1 0x1ca4cec1c103e9 0x14605380a900a2)) (q (w 0x12bc25b8311122d 0x268610b828e922f 0x1592419c8330ae5 0xe7415a49a7871e) (w 0xeb415a439d874a 0xd9c4ad43ad876a 0x26b62a585649357 0xf524a3c94707a5)))) (q (q (q (w 0x8442b140b98172 0x96c2c249b18a86 0x95c2c149b3899e 0x13b421f49b58a86) (w 0x16342d3811c9377 0x169e0df81fa8b1b 0x270612a81b50475 0x159a4e2c1e30a95)) (q (w 0x272624189c78436 0x7a24e6c54310ed 0x152a4e7c2ad055e 0x22e24e8c491021a) (w 0x6d443b49d3837e 0xcdc0fc81f7024e 0xf124eac16102ae 0x25aa421c4211086))) (q (q (w 0xc341e9496b8676 0x70411d49d78622 0x3e62e280f893b3 0xa3a2e2c4d50b01) (w 0x7044ef49db849e 0x245c157894693cb 0x5142484227844e 0x279e2958562922f)) (q (w 0x27a627982c708cd 0xe2a176c2ed128d 0x2592164c2c90fc6 0x22fa3f1c2ad0a82) (w 0x16024f5c48708f6 0x1f9419349ed899e 0xb2616386470592 0xe2a113c2f7044d))))))) (q (q (q (q (q (q (w 0x17fc16382c900ba 0xab415f88bc8593 0xbde3f48420857f 0x21da151c2a30b9d) (w 0x8e22e7c26504c2 0x23cc2a847e584a6 0x22f623884fc8fd3 0x21da4f7c2170521)) (q (w 0xc3404049f18356 0x71411f40819296 0x27d60f080a893e7 0x13a44fbc4190b11) (w 0x2e61a680b893f3 0x27ee030805912a1 0x1762164c41b0591 0x18aa233c46705b2))) (q (q (w 0xabc26f49fd9396 0x2806160832693ff 0xdc2501c33b06e5 0xcec03d4a058676) (w 0xfcc176407b8a5a 0x251e1f9894685db 0x7d2503c2df0742 0x16c42e64a098362)) (q (w 0x21dc2a185688b63 0x142c26a81ab07e2 0x6a44e645698a0a 0x27362e785090b02) (w 0x135428183f1051d 0x15a424385cf139a 0x27362bc828e8ad3 0x14042e786c90b01)))) (q (q (q (w 0x158a280c48709fe 0x6ac1f888770a86 0x27342b145cf8352 0x14342e784d507e2) (w 0x27c21f8c5010b9e 0x18c1a845018352 0xfc61f885688d93 0x22aa2b4c1790b01)) (q (w 0x20cc21049cd84a2 0x262437e483387d2 0x282e1b1854a93e3 0x7d43704a0d8ac6) (w 0x2626349898904fe 0x6b22d4c3e90b51 0x1d82507c10d0222 0x4f40d64a118496))) (q (q (w 0x285617b85569427 0xeaa50bc52d0b21 0x155a50cc5330a62 0x21b250dc4790416) (w 0x17407d486d842a 0xcb43854a1d8042 0x8f2510c711143f 0xe8c1c54a2382b6)) (q (w 0x289e197870a944b 0x1c72514c32d0e21 0xcac38d4a2b8a46 0x28be0ae823e945b) (w 0xeaa518c3990e3d 0x14b4515447988f2 0x3442c4a2b8a56 0x8f2519c7150022))))) (q (q (q (q (w 0xf844cf4a35817a 0x28ce0038a32946f 0x28e61b183590a3d 0x28ee2858141032d) (w 0x226a51ec1a10331 0xad244dca050676 0xd8449f4947928e 0x28fe296871c927f)) (q (w 0x23a2520c5850e41 0xdcc23888e990a6 0x29162c187209487 0x291e15c82f512d5) (w 0x22661e3889906e1 0x29161ee83e51489 0x12dc258830d05fd 0x127c23a83c49493))) (q (q (w 0x1c5638a8a3288eb 0xa42519c1c50475 0x1fbc22d4a4b84be 0x50409b47ef8aae) (w 0x293e3ef87ea949b 0x2946127824d0e29 0x294e11e805f0471 0x295610f82230e29)) (q (w 0x1a9252bc1a70a11 0x296e3578a598666 0x158252ec3fb07a9 0x27444b245619356) (w 0x1894289495b92b6 0xe1450e838a9357 0x297e0d0850893a3 0x144a312c6250a29)))) (q (q (q (w 0x9b247fc7eb11fe 0x8fa530c17503aa 0x16c07f4a6383e2 0x299e16a82ce94cb) (w 0x154a534c38d070e 0xd1c2944a6b8fbe 0x29be23d8a4c94db 0x7e2538c4eb0b11)) (q (w 0x3ec0ce4a73825a 0x13cc46c4a7581fa 0x29de163846e91b3 0x53a53cc8c90f71) (w 0x1ec20a7c2970546 0xa5e225844d13d2 0xe2a151c1a913b5 0x180a53dc2d905ae))) (q (q (w 0x117424f8a7d8c1e 0x2a062bd89c494ff 0xe341c3801f14cd 0x2a0e0be84e294cf) (w 0x2a1600e801f08dd 0x170a1a5c34b0881 0xd2c2374a878666 0xe1a1a5c2c712a2)) (q (w 0x152c2b143bb8776 0xd441ad83d692a3 0xf741eb4a8985de 0x2a360bc84de9517) (w 0x2802479c8f30add 0x241c52e4a0189d2 0x241e49582ad07f2 0x17ba52ec4370935)))))) (q (q (q (q (q (w 0x10dc28a47ed8fda 0x5cc20184de951f 0x100e2c085830472 0x2a46258830d096d) (w 0xf5a549c32f0e51 0x2a5620882f107e6 0x1aba54bc1570969 0xcac3524a9984fe)) (q (w 0x2a76357869f1537 0x2a7e3aa83330e95 0x103a3f9c7f30f49 0x2a862158431019e) (w 0x1abc551c32b0d3d 0x12c4541823c954b 0xa044f84a839522 0x1cbc41b873c93e3))) (q (q (w 0x2a9e32d87030e46 0x9d4459884b032d 0x42d94aa98502 0x1c2dc4001823a) (w 0x1a08ec7b7001a 0x19fa2d9c1a3033e 0x216a555c1a3033e 0x6cc3888a5501d6)) (q (w 0x216e10a827f04f6 0x1b0252ac6a90021 0x2ab6399800d000e 0x1aa400680070b69) (w 0x1c5413f8a5594aa 0x88c10f8215155f 0x20f641e86949563 0x9f441f4ab390b6)))) (q (q (q (w 0x6cc13c86e0907f 0x1c6a0d9c215107e 0x6ca370c32f0a12 0x107c10a824f1566) (w 0x65a0d9c0eb0526 0x3400380fd01f6 0x6cc558483f822e 0x2ac61c8899e8367)) (q (w 0x740198a530b69 0x1aba559c199032e 0x13ac54e4ab59536 0x54411e8ab309ee) (w 0x161c27b8990956f 0x65c01989349573 0x28b438549358332 0x54449a84f709d6))) (q (q (w 0x267a516c27f0e12 0x294c5164abb8676 0x2adc42d823d02a2 0x854557824f02a2) (w 0x6ce0d98223043e 0x6cc10a886f10d9 0x9fc13d87028367 0x6cc42dc83d0e07)) (q (w 0xcb439441b3842a 0x21be0088aac90db 0x16d2516c3330f45 0x1aa42d9800d0022) (w 0x8540cf871504fe 0x6ce0d98223043e 0x87e1ee83e51481 0x6ce10a81b310e1))))) (q (q (q (q (w 0x20fa520ca531269 0x290411e483f8022 0x20fc55bc1511483 0x21e255ec69d0d52) (w 0x1a7a382c70504ea 0x2afe0238879865e 0x2b061e5835b06a5 0x21e255fcabf0339)) (q (w 0x172c4974ac3900e 0x2afa2e5c24707ca 0xd9c2a44abf8256 0x2b1e2c28ac58b02) (w 0x1abc34e8abf1035 0x1a5c0b781750342 0x12ec07c4abf94aa 0x13f447d85310662))) (q (q (w 0x1f7c2c984590aa6 0x16ec2de85bf0fb2 0x15ac55e8241050a 0x11cc08c86a70d36) (w 0x5440cb812d0d56 0x206a07cc6b314aa 0x207449745bb84b6 0x3e435a45bd85ca)) (q (w 0x14240be8abc81f3 0x4ac2dd80f90d5e 0x1a740fe8abf032e 0x3e634b8a5502a2) (w 0x23ec2dfc9010aa5 0x6c40e086b106d2 0x23cc2a949018d66 0x23ec29086b0957f)))) (q (q (q (w 0x8e41208abf0a56 0x1ab435a84bb1202 0x1aba564c6b308e6 0x13dc2758acb90f2) (w 0x200434c80f9159b 0x86410e820f1166 0x1d1a07cc1b30e0a 0xae40d881fb0112)) (q (w 0x116422b85150232 0x1c3624acf886e 0x8ec0a8815b00c2 0x1d5c4c581c10472) (w 0x1b44258753159e 0x1d0c3a7818109e2 0x2b4600886c4959f 0x1d3c0a8815b000e))) (q (q (w 0x1454258895e95a7 0x2b3c49a843f02f2 0x154c31887d911be 0x6c411e845308e6) (w 0x1d0c3a78a530cfe 0x2b4c11c81c10eae 0x2b3e197874492bf 0x6742dd8ad5808e)) (q (w 0x7f44af875109ea 0x19fc0f5821d0eb2 0x8e43a1874f14a6 0x22cc107821915a6) (w 0x9d438288010e46 0x2aa22ddc1b301f2 0x16ec2958569065e 0x8e452981eb0cfe)))))))) (q (q (q (q (q (q (q (w 0x86456987430e9e 0x1c8c4598705041e 0x6cc40080f904ea 0x1c0068ad08b77) (w 0x68449a4aa98e9e 0x8f43aa8ad189d6 0x1d0c12d85bb14a6 0x22cc400872315a6)) (q (w 0x86407c82751552 0x16ee0d98705041e 0x13d40ce8ad51035 0x2b443aa895f0ea2) (w 0x7040f587570a5a 0x1d0c0fe8239047a 0x1c8c569821d0eb2 0x86455488b31002))) (q (q (w 0x16ec3ad8705041e 0x257e07c82750366 0x2b560cb81eb046d 0x1c8c5698a5312bd) (w 0x83c10c88b31002 0x3e413a81b30e0a 0x12ec2398abe92bf 0x297e2758a5e95af)) (q (w 0x1d642968ad70eaa 0x188256cc2750ea2 0x1d5c56dc5210d8e 0x7f424b844315b2) (w 0x15c256cc2750eb6 0x20761f2852b103a 0x2fc03087490a46 0x12c449a82dd087e)))) (q (q (q (w 0x2b643a984f11116 0x4b40f5823f0156 0x2b6613a875b0e86 0x14ac29689a30ead) (w 0x1d4c3a8875515ae 0x13c427a84eb00da 0x5f433e8ad9032e 0x257c120817504b2)) (q (w 0x2b4c55485bb0eb6 0x9d43a187230eb2 0x83c10e821901f2 0x7f440088b30e0a) (w 0x13ac0cb40f98366 0x876275850a8367 0x16ee27589391095 0x1d124afc1730a11))) (q (q (w 0x2b763a58ad9865a 0x2b7e28a86750789 0x257217bc2f70aa9 0x8ea4aec1d303b6) (w 0xf6a570c23f02e2 0xae43a34ae380c6 0xcec1cd4ae58ea2 0x2b9e0ed82388737)) (q (w 0x65a574c0610a45 0x26ca575c143027e 0x2b1612d84cf158a 0x1522558c33b1561) (w 0x13ac26f49299252 0x160c2c081650622 0xccc3da4aed9052 0x1dfc19787ce95df))))) (q (q (q (q (w 0x2bce2968ad695e3 0x2b9a57ac4d514bd 0x4fc0ca4ae783a6 0x24a42a34af78286) (w 0x244e19689129253 0x2be61ef83e10d19 0x162257dc0fb03f5 0x29ec24941938326)) (q (w 0x2a4e549873895fb 0x142a57fc4f50b11 0x9dc38a4b0189d2 0x9dc3994aad955a) (w 0x29a213bc0110e2a 0x25541804b0389ea 0x4ac0fd430187b6 0x8841128006960b))) (q (q (w 0x2c262788a48960f 0x1432585c4ed08d9 0xd4c1dd455b8ab6 0x8f21ddc2ab055e) (w 0x12b42214b0d82aa 0x162411c8adb0262 0x1e82587c1c112da 0x1a0657c868107d2)) (q (w 0x255a3cec52d0f39 0x145a3d0c335071e 0x110a4abc5e90c4e 0x285a57cc4e509ce) (w 0x1c0437f86fd07ca 0xe5403d4b118cee 0xf9419d85d080f7 0x2c5629a85809627)))) (q (q (q (w 0x280a58bc4e50a15 0x175c1e245dd8bba 0x14a4279843c9633 0xa4258dc589098a) (w 0x6245734b1d849a 0x2c8618884de963f 0x2b9c2c1858102ba 0xa52592c1df1647)) (q (w 0x3e4433c29110ce 0xa543824b278cb2 0x2c7452a4b2981f2 0x3e459481a3033e) (w 0x2ca638288710ca6 0x1c14594827f164d 0x2c9e4388181045a 0x2ca642c827f0b69))) (q (q (w 0x36406d83130085 0x3660d288148087 0x168a06dc15d1611 0x14ac449431389e2) (w 0xaac156840e8b47 0x2c2625c888a9127 0x1c42340c6810d05 0x1c6a341c6a504fe)) (q (w 0xa4c3824a999532 0xe6447d82f69657 0x1c3a596c6b30d62 0x9fc19a834d0bca) (w 0x14ac40c8523069b 0x218448585710e3a 0x10842f985f51082 0x2c00980050732)))))) (q (q (q (q (q (w 0x1c841f48b270482 0x94413f867904a6 0xa52597c7051656 0x28fc2aa4b31844a) (w 0x214c44b8631069a 0x9fc19a83730bb6 0x1c3c208891c869b 0x1c7248ec3dd07ca)) (q (w 0x164450b8a2b038a 0x1e41ca834d123a 0x206456d434d84fe 0x20660058013000a) (w 0x13c438e8af30e31 0x1b454c87171032 0x104c2c484eb09ea 0xa540fe834d0e1a))) (q (q (w 0x19e438f8b2f0e22 0x2c9c438827f0e42 0x94c12882410026 0x93c1268aaf1662) (w 0x1ab21a6c7051656 0x13c454c86ab15ae 0x1aaa48ec4eb09ea 0x142c54c8ad708d2)) (q (w 0x2bac0ae86ad0882 0x1ad435888fb123a 0x4fc34a86b30402 0xc74025491d828e) (w 0x2c002858908da 0xc7421e8818863b 0x4fc575819b02ba 0x2cc41a6891d028e)))) (q (q (q (w 0x93c129824d155e 0x2c9c59582410e0a 0x206218ec01310e2 0x21c448e831d00da) (w 0x94c1208013164e 0x93c1268aaf1662 0xa541a687051656 0x2ba4519431d8e0a)) (q (w 0x2c05b8042869b 0xb7458486ac8087 0xf941e285ef0ada 0x210405580bf0d46) (w 0x23c431988610c62 0xe544c086a0887b 0x23e42aa86a5071e 0x23ec0218673087a))) (q (q (w 0x774359834d0d62 0x7f41108b1f03be 0x1ad40dd824d033e 0x69c54c8b270522) (w 0x67c0d18aaf049a 0x21c4382831d0d2a 0x16045908582887b 0xa440ae81df1033)) (q (w 0x1c5a47cc24d14a6 0x190c4fd88d514ba 0xcbc2b6870d0e16 0x1c3c25d821f0eda) (w 0x2ac05f871909ba 0x294c11d814b02ba 0x19e413f87210a5a 0x1c7c1a680430e3a))))) (q (q (q (q (w 0x2c9c11081df03ba 0x9fc0dd824d1532 0x68c55788f9087a 0x1c1418e819f034e) (w 0x10f413f886710e2 0x69c0d18aaf11f2 0x604116831d033e 0x219a021c70510e2)) (q (w 0x1c144388181045a 0x105446c41bb84fe 0x208c38b832f0e16 0xe544c0870c843f) (w 0xccc388821f071e 0x56c0c380fd0e32 0x10c5938ae702ba 0x88438f81fd0e12))) (q (q (w 0x21c438281a71532 0xe3c1ee87ec843f 0xc762968431085e 0x69c10f8b230e41) (w 0x77c088827f10e2 0xa4c382824d0376 0x141a0ddc705049a 0x12e423c871b09d6)) (q (w 0x21843ef85730aae 0x14c429985f50bee 0xe641f482f70842 0x87e38986bb0e0e) (w 0xf741f2882b0e1d 0x3f40238a26887b 0x10c575819b02b6 0x51c10e8a990e12)))) (q (q (q (w 0x1c141498a51027e 0x5642ab447990e2 0x10f449786490fbe 0x13c438b871908e6) (w 0x7f423c858709ea 0x1c7c12886790482 0x51c10e8a991662 0x21c4382829314a2)) (q (w 0x51c38f821f0e22 0x94452886791662 0x21c40fe82930482 0x219c13f8705164e) (w 0x1c144388181045a 0x94c149421f84fe 0x9fc382821f0e42 0x67c0d18aae843f))) (q (q (w 0x1c1443881bb043e 0x93459282908377 0x1a9421c869e843f 0x127416e8333065e) (w 0xd3a21cc64311aa 0x1a0a21ec4110826 0x1a7c1e1841507be 0x1a8c30a832f038e)) (q (w 0x10d419a83cf0936 0x1ad425d8adb0a46 0x104c35244798156 0x1ec1ef86a10c2b) (w 0x1a0c1f4867280f7 0x1ec3518411017a 0x162423c86b10bde 0x23c435986b50d2a))))))) (q (q (q (q (q (q (w 0x2c9c11081df03a6 0x1a7402180fd0872 0x1ad425d814b02b6 0xa4458f86ad043e) (w 0x67c0d18aaf049a 0x21c438281a71532 0xa440e982390376 0x67c0d18aaf049a)) (q (w 0x8e2021c70510e2 0xa440e98043101e 0x9340dd8181045a 0x21c40cf81a3155e) (w 0x20ac35140438e0a 0x2b6a03dc3dd07ca 0x190c46a849b086a 0x1ab425d807b125e))) (q (q (w 0x9040a5815d045e 0x13dc43c407b8d6a 0x1ec21cc197043f 0x2a6409f83330d4a) (w 0x2cc40a3891d043a 0x94c1268a550ce6 0xa54120824f04a2 0x6ec34e80430526)) (q (w 0x10e4388b270e0a 0x1ee00d80210335 0x7e40fa8a650b0e 0x6940d08a5488f3) (w 0x42c0888abc8d77 0x1c1e0be817909e2 0x2fc291881d0d45 0x24d403086730d6a)))) (q (q (q (w 0x5d412c825b0156 0x70411c823f0482 0xb640b147098d3a 0x159a389c5630aca) (w 0x152c1b182ad02c6 0x8141d547178e26 0x1164355471b8416 0x1a8c1cd86b08fdb)) (q (w 0x7d21cdc4110a46 0x1aec0ec8613030a 0x9bc38288b30d2e 0xe411d480f8506) (w 0x20760ec81e30c26 0x65a433c12d10e5 0x23662c3817302f2 0x28d247cc47309f9))) (q (q (w 0x94c147491d84ba 0x28962098a2493f7 0x142428684e70925 0x150c12b85809457) (w 0x88410887049467 0xef420683610aca 0x23c251ac0c5083e 0x13ac2b18ae70da2)) (q (w 0x211c3524a3f8a16 0x10243518673146a 0x1a7451f848507f6 0x26d418885430d52) (w 0x1c124daca33098e 0x150c2b189b10442 0x3b60768430946b 0x28cc4da85031469))))) (q (q (q (q (w 0x15dc0a1850c936b 0x211c1d789770ace 0x25de24386a90d3a 0x28ce112821b0e09) (w 0x13a451fc32d0d3d 0x28cc2b185770a0a 0x14164bb86a5090e 0x142a4bbc22513f5)) (q (w 0x28cc2b14a5d890e 0x6942854aaf890e 0xa0c24388b309d6 0x1a640d589fa95d3) (w 0x2abe557855d15d2 0x159a574c3850d41 0x29542438aaf1466 0x271c41e49b5936a))) (q (q (w 0x2002519c9b5090e 0x29542a185650442 0x28ce4da86971466 0x22ac4008261111d) (w 0x121c2af8a55155f 0x28ce51989b50d2e 0x2952579c1db0ac5 0x14165198a350a0a)) (q (w 0x22aa51ac4eb1155 0x26d451a850b0d76 0x2bcc2c14a359466 0x28cc2828a350a86) (w 0x20f41068aae8a0b 0x1a5c1378699146b 0x28d651a8696955f 0x30a579c415129d)))) (q (q (q (w 0x8e411d8039069a 0x2bb448441bd837a 0x8e411d803902ca 0x21c2484c581098e) (w 0x74e0da81d3111e 0x2c2655782571212 0xcd458fc5270d61 0x1aaa590c99f1562)) (q (w 0xf242c44b2386d2 0x126c21a8b210d46 0xe5421085f311aa 0x2c8605586ad07ba) (w 0x30c0c2805903f5 0x1a944c284070a16 0x8ec0a5815b1642 0x1c1427581b50472))) (q (q (w 0x12e42638b091166 0x2abc12b85830b02 0x194c28286b30d42 0x104c48480ec955f) (w 0x1aa434e894d080e 0x3b62c084d30b06 0x1a8c484c2e50789 0x106c1e488410d3e)) (q (w 0xf7421085890be6 0x3b435283990156 0x8e411d803915da 0x160c32985050d66) (w 0x95c2c084c70d5a 0x224c21540ed955e 0x224e05e83d48a0b 0x1a5a4d5c9ab08ad)))))) (q (q (q (w 0x91c1218673017a 0x5360a6849a8487 0x1aba557c17514a9 0x7044384b09865e) (w 0x7dc5264b219156 0x1d82526c00500ba 0x3ac21740298052 0x1d8401486528ec3)) (q (w 0x92c12486a30822 0x1a3c1f283ed07d6 0x92e1ee86a70d36 0x1aca190c3230641) (w 0xc8e1c783910ace 0x7d23b0c21713b5 0x13cc2484b25842e 0x23443784b2789d2))) (w 0x1cf41ca865a91a3 0x1657 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782648789837784812605715595270),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(20,247613398103490327562007363609),(33,12550848672),(40,65289816507438526505386137),(41,121508115734677),(42,116560246309013),(52,381132868086438622484051445136945460723722),(54,131406874820783),(61,1071953480082710663),(62,1094498417932353582),(63,1121530462130938039),(64,5111781311226268831380322756681928),(90,623996742166823858300951838766),(92,8966117539901095518355),(101,4612208486565724528666),(104,927821796849270862),(107,8154433764214355263641),(108,7084346957657122021440),(109,71032730812578761746538634),(118,42041784871398479021154815372195725342),(121,10846928735012546469894),(123,11289668611578937106450),(124,1515673),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,124804368777350),(129,14905419600110310195234),(130,873791246241448070),(131,873793445264703622),(132,69520355895311878990446726),(139,107214464712872),(142,8929034874177625145458),(148,8929282601297611768013),(153,5111781311226268831380322756690120),(154,16175161566),(155,1035927981128999046),(166,13355929156955920621615),(167,30226318708691662163992582),(172,123709957603417),(177,8855486620552901755047),(178,1053937981860438154),(179,1053944578930204810),(180,8633945522390900760714),(201,122057536102543),(217,1085464278964977830),(221,102816552321055),(222,73753441096000287909781660),(225,73751374862455614747664430),(227,3514715),(228,1089971177462849682),(229,1089973376486105234),(232,130870499888155476302905364),(233,8892199941622730236083),(244,1013422079767593006),(255,1824012830304206914),(270,132506721845423),(271,131403384496158),(275,41875590804632092314949770240880984271),(289,8080372030950865346590),(293,68009198359536427770036253),(315,6863008549519725232275),(331,125908511481958),(332,125903880405126),(333,977398780709625990),(337,1085473625619234989),(350,932347939015483531),(351,73148203422957272563310793),(353,73148535482366097423524041),(356,71939609635728220612837422),(358,963883583378350214),(359,1035941177416278150),(360,1080987069697081390),(361,1035945575865442438),(367,9187505493132019597506),(371,104576031414278396255133725),(373,247615211787421711076870864906),(374,599230989282818150649661350093),(375,8191340772507713495179),(378,188571546370118),(379,4464634536726975152184),(383,981897982156300426),(384,70730351788228314701971594),(385,1053962173263995018),(393,1058448728514674830),(398,4564091854560713569832565541265464),(399,13208337187768711700559),(400,113813011087502),(401,8560117965864955469854),(411,7932924206094562181166),(414,226506979508328),(416,2170475350252355925755882562535503),(417,15973753051),(418,76171477315282266889027794),(421,4827792911430882233916415177572499),(422,9003105586046356045971),(423,981902380739747986),(424,1089988771796639890),(425,1089990970819895442),(427,869297544366366874),(436,1089999759597133854),(444,1697925785505718360),(448,123706736386201),(461,332152979175714721331812582017485980811293),(462,9187505488733838868674),(469,2535581007852255610587576606720034),(470,9187505488733100589209),(477,41210976767120716790848391944898527378),(480,35063091961364546388115530),(503,307039356319764441765379588124),(504,76473745654660273062395950),(509,9335079443522806939842),(511,114856845265986776327749692),(512,8855306451275415355552),(513,626471413208890032879679529138),(516,9335079443521531822237),(537,12765709898993713258522),(540,6494042137350181363742),(542,1013432525933666450),(543,16242229475),(544,133056612294850),(545,15705358563),(559,76171477315273469722001586),(563,614090803816416130059611087046),(570,32342381650910975959056410),(571,20106703344301110340738612848971055138),(572,552179897212756986745675104394),(574,123159128162350),(582,15772475614),(583,1117024664621465768),(584,1080992019110232232),(585,1117020816129196200),(586,1117024664621220008),(592,76473561164708137047490754),(595,1067476821644869837),(597,15772401871),(609,1085473625619144864),(610,15772426447),(621,1135039063399416012),(622,1135039063399415980),(623,1080994218401956012),(624,9298226494919463903404),(625,1135039063399170220),(640,8892199937224012578862),(642,76170628670473785845555356),(653,136904298954967),(668,1139540462862344379),(669,73450877460088965743984778),(670,1139544311555596466),(671,131956429144110),(675,1135043461982863540),(676,1117027414004367540),(677,1135041812513849524),(678,1135043461982617780),(685,9187582063123052830896),(688,76171514204269013838307544),(692,1139544858761240749),(698,1715922041670615066),(709,247613398103490317664657686534),(710,2028384577127457100133599765872650),(711,15089887040847405711394),(712,37783396497491139636985912),(713,3481969),(714,3547423),(715,1562817797422809148),(716,3547417),(717,3547421),(718,3023135),(720,188568324751382),(721,133602609111123),(722,14499591230488700059682),(723,842273746773524627),(724,4612208489316382900253),(725,8781582527024694870155),(727,32342381650910976496189482),(728,1382660066821898306),(729,8412584591307564245127),(730,80273610948638),(731,1035908187906162790),(732,1089951383434608754),(733,1076465875802390574),(734,309519165923766794971609792538),(735,36574286205938771480215602),(736,3547457),(737,1080944184179867760),(738,1139544862318100653),(739,702641815480746012),(740,1116972981198831736),(741,37783101309053012338475037),(742,1837523629186318402),(743,626472924403049014521387925550),(744,27808651554922487624187926),(747,190770569625670),(748,614090803816416130059610947782),(750,34760196396652087829258262),(752,106115221553213),(754,12765709898993713274909),(755,190767348006934),(758,1035943925054292115),(759,114852565094406983399596124),(760,136355079839911),(764,3514721),(765,3121511),(767,8523395679932775022799),(768,1612380482799722594),(770,2941215),(771,136355885244595),(774,1860046026913366058),(775,3416427),(777,134702725243050),(778,122609975689246),(779,199563441029142),(783,73148793799839022436278411),(784,1135043461982617785),(785,1860050425496748114),(786,1616856045618741298),(787,3449203),(791,1076487316212424750),(794,309521584070549423607439925273),(795,101167352135815),(799,72241730306570348957933743),(800,1085498367852019885),(802,8670969634721742938251),(803,127008023109834),(808,1103514963975757970),(810,684627416971264024),(815,106115020226720),(826,3039579),(831,68915929865480813025755282),(832,1135030266030686301),(833,15033876576),(840,123709957603421),(860,1117027414004408500),(861,1085466478122491934),(862,100616656593031),(864,837749804301860922),(866,864771402066083904),(867,133605831123122),(868,1089988771796639923),(869,963869287847886934),(870,981864992377716826),(871,1008886590141939808),(872,1053937981860438171),(873,869298094457725081),(874,65893393987040003142942866),(875,16175128798),(877,65893393987040002136227978),(878,1053958323832209555),(879,1135006073687965820),(880,8781713128665175941174),(881,1040453571391135790),(882,31133086873890274500886550),(897,12483739679),(898,1573046),(899,8744815139666842198046),(900,4929214849670090117569979613790238),(905,75264635363109006095089831),(906,819754099772031030),(907,5111783787408652626005323712725159),(909,20771641885508748163050877104817455129),(942,8265123215508995563547),(943,3121499),(944,9187347846252058771629),(946,15503966415),(947,309517351944682982885281710102),(950,299616249518986732073845473305),(951,123706736386205),(962,16980418748),(974,8929205985121787617370),(976,65592010785092072462811186),(1004,3383655),(1005,9150621011627119288416),(1006,95668988403846),(1007,3449209),(1008,3088753),(1009,76473745650164372365574357),(1010,1139516821147631786),(1011,569519823323580325634753282182),(1012,1715937986267119704),(1013,13872496542763753201752),(1014,13208904641871515795486),(1015,36573843430029008950460454),(1016,37782879876059934434238486),(1017,131956832206950),(1018,16106922014),(1019,3481959),(1020,69519986937908557633470598),(1021,999917328870326343),(1022,123709756727509),(1023,69823878667341090608521391),(1024,1572923),(1025,136355549806712),(1026,828762948495417479),(1027,62568368273160669619503134),(1028,13208413754460270772294),(1029,1094478076094898346),(1030,1071978770997559367),(1031,9039990064794825138206),(1032,131953878376506),(1033,131956429242426),(1034,131954281029696),(1035,1896063827473743894),(1036,9335151511563211866284),(1037,4827693863230753725883793372717190),(1038,134702725243019),(1039,207265526022248),(1040,4464621031976212299832),(1041,37783396483988588098945080),(1042,71939794188715908004135051),(1043,4612172457219889520669),(1044,139104596893867),(1045,123709823869088),(1046,8781695141208057634991),(1047,851266649557827642),(1048,8191322758105713991815),(1049,4612172460519363936285),(1050,3121523),(1051,1121520015226888345),(1052,1085473625417785504),(1053,209459045679126),(1054,12483739678),(1055,71939498793112749145948328),(1056,3383643),(1057,3579082731499056349210),(1058,1134987379708313724),(1059,9335079445721964413122),(1060,1139531664957218976),(1061,1076465869292830766),(1062,122060556427459),(1063,3449175),(1064,9298028306845622304814),(1065,3383639),(1066,20106865608529699711243525526577840162),(1067,36574286084332233813327894),(1068,819735405792378934),(1069,1523894),(1070,1139516820342284448),(1071,9150593984536427307062),(1072,3416445),(1073,9187573042176412975271),(1074,64684652643872754857623598),(1075,69823694177381255864508555),(1076,1080987620593745966),(1077,1860035030454681622),(1078,113262180704314),(1079,8412553066109837049914),(1080,1491118),(1081,8228094636420488282251),(1082,1661896989761962044),(1083,810743601982406702),(1084,13825351710),(1085,1139547611231617208),(1086,15973753047),(1087,869297544769192109),(1088,133606032556210),(1089,103366643826827),(1090,67706745750898610778406958),(1091,8781708627814328426662),(1092,122060220686486),(1093,8781713157803979792559),(1094,14899863727),(1095,1085473625686343855),(1096,1139547611231699122),(1097,8191345281055680061597),(1098,15973753039),(1099,3416411),(1100,27506309415048039130251290),(1101,34760011924706101771681818),(1102,31435871735624143372337174),(1103,8781650092015765274758),(1104,1044962120432017583),(1105,1035945575462789254),(1106,851281496925184166),(1107,1860035030454779926),(1108,12483674158),(1109,1523886),(1110,8781690611216728539278),(1111,104576695564619044209549341),(1112,284758853980834210783664201807),(1113,1573038),(1114,130857387450534),(1115,13208413754460270542886),(1116,783706608773414958),(1117,16309330130),(1118,202325776801900),(1119,1035923583082487942),(1120,1085498363892539559),(1121,8781519474430888452238),(1122,846779546565255338),(1123,869297544702107818),(1124,16711983288),(1125,842274297670189203),(1126,842274297670213779),(1127,1085498366644265136),(1128,9150593984535890436142),(1129,1071985917487980717),(1130,3383659),(1131,3088747),(1132,1067475718978773158),(1133,1116994424628682904),(1134,8265127736155416256664),(1135,3383667),(1136,132507124498541),(1137,1085498364496576681),(1138,846779546565034131),(1139,3039601),(1140,1544801199621603384),(1141,131955757424726),(1142,1135037413930401964),(1143,8781650092012610896007),(1144,102816753819802),(1145,1697925786780926012),(1146,8633918497494601515146),(1147,13872496542212319518776),(1148,1657391190910009447),(1149,1135043453391888414),(1150,3416435),(1151,299616552599090951114170499154),(1152,41875712484219018030674546376369963038),(1153,1860050425496748082),(1154,1630414672786972770),(1155,76472970805842434950922394),(1156,12765628834750780792858),(1157,14020088512500852293692),(1158,14020088509751603503133),(1159,1071985919098314891),(1160,1071985919098216587),(1161,16107815009),(1162,1071983720075436198),(1163,1080992019110232241),(1164,869292046606532638),(1165,139102986403957),(1166,1139531114798727325),(1167,3481963),(1168,1071960626908471438),(1169,932341341543014542),(1170,1139516821147566234),(1171,869298094457880745),(1172,9150688575525389566132),(1173,122060489121946),(1174,1139544860908855483),(1175,14020088508102268911676),(1176,102816283836459),(1177,3579082729849721864214),(1178,71938244396500788295458962),(1179,309521584070549424159477661725),(1180,131954280882240),(1181,8523395679382482272398),(1182,846779545692643467),(1183,68917073748282960992862402),(1184,1058449279075721355),(1185,8302034753245739712664),(1186,8412710712439907877058),(1187,40213771819023458878244350337406795970),(1188,1076465875802513472),(1189,74962293218737005958824136),(1190,8412728726839155589314),(1191,16175055055),(1192,76171514204269012764262580),(1193,9150449853405299318936),(1194,999919527894032538),(1195,1562812850090164274),(1196,1697914241036337190),(1197,5111783787408652626005325860470984),(1198,7084382989751668965434),(1199,1085498363892572331),(1200,9002983991055238496320),(1201,71939277531271850311139392),(1202,75264635363109006095352008),(1203,1121515066820534441),(1204,202326045237352),(1205,103367400792108542938767439),(1206,1094477526070509718),(1207,381135028325350398777107808037383010697226),(1208,1094477526070542490),(1209,623994324130717185556325417147),(1210,869297544030929050),(1211,9335174003719671251113),(1212,1058449279075852442),(1213,1058452027854921882),(1214,131953072922670),(1215,131955221184558),(1216,123709555400864),(1217,1058467972921286854),(1218,1139544861244612796),(1219,136905573990569),(1220,1094475876199088174),(1221,1094498968359362743),(1222,131406740816032),(1223,36574175471427834488602680),(1224,579423041886100376785130193090),(1225,579423041886100374585972310154),(1226,40213893506052836089644805057200881858),(1227,13356005721448725102666),(1228,8191327241914802626606),(1229,869298094524833945),(1230,1094477526137757862),(1231,3579082731499056414746),(1232,1121502422705299632),(1233,1099011914909311159),(1234,869295345343209638),(1235,136905573728345),(1236,1076489515235680302),(1237,35063091988392191936053318),(1238,76171514204260216671240372),(1239,16980091054),(1240,1139547610493149365),(1241,1139539913106481325),(1242,9335174030107950284830),(1243,8966176068551893532811),(1244,8892402627248079052966),(1245,133056947904739),(1246,1035925232752582790),(1247,1085473625686343849),(1248,842273747780214938),(1249,569519521424225367597751271618),(1250,1135041812513849533),(1251,1121523865061089449),(1252,1121523315305275561),(1253,3514711),(1254,106115557081245),(1255,123709353738286),(1256,67103352950434546278785162),(1257,56524034381554891686461486),(1258,4766938250142955110647441388822574),(1259,1067475172176052429),(1260,1094478076094898330),(1261,869297544769175725),(1262,616567892894588977933727752392),(1263,8486331036855090659496),(1264,113261375529006),(1265,8781695141208057634985),(1266,73450729886136926427529384),(1267,136904768422005),(1268,1044962122311327951),(1269,9187564044322335940742),(1270,1139544861915447469),(1271,1121502422705299616),(1272,98417968562207),(1273,1094477525197996179),(1274,7969844721339317092505),(1275,15973703887),(1276,16175030479),(1277,1139516821147680944),(1278,3039575),(1279,1080994218402029740),(1280,8892330556458223648903),(1281,12618090910408166268950),(1282,12618090910408166268998),(1283,41377130276498258431201094587790213314),(1284,101167352037427),(1285,1135041812513890484),(1286,76171514204269013099806900),(1287,131953543487662),(1288,20771215883096574306925910076298641437),(1289,1080961229026328743),(1290,4464580493531446706232),(1291,37783396492987540009615416),(1292,2535600817311215543855833111920674),(1293,13872496541112807530521),(1294,950366185211486346),(1295,113261912268854),(1296,123159128227894),(1297,846779546028163211),(1298,1013428126947156118),(1299,113261912399926),(1300,123157516771382),(1301,9150670557825929183400),(1302,15369764977),(1303,1058448728716075162),(1304,9150404769024406110233),(1305,9335174030111037292574),(1306,9335137974922585219102),(1307,3579078226249758515226),(1308,133605831155925),(1309,8892402597008086745257),(1310,8892402596458196713614),(1311,13825220638),(1312,71938244450550581296488618),(1313,70424393500982588605923350),(1314,73751411791970360027955229),(1315,34760417753075723381891146),(1316,71939757254718455763255434),(1317,869295895300276381),(1318,70428415445186744212054163),(1319,15532703509397612847192),(1320,7121294495598012334134),(1321,103366643761299),(1322,98967590600734),(1323,1085498367919268015),(1324,15033311262),(1325,16107962398),(1326,1121528814339752105),(1327,132506990272685),(1328,9298023808193931911324),(1329,6899906535768877908119),(1330,873796744135131270),(1331,69521425950599287017750671),(1332,69521425950599287017750662),(1333,1896081971361939512),(1334,1094498968963571890),(1335,9187564044322872811654),(1336,16175055023),(1337,1040432681274695830),(1338,71938244391981243870298246),(1339,8781690634858913194150),(1340,15369437304),(1341,1049460773398061206),(1342,2974055),(1343,32342566145363964701524006),(1344,1103514964445528253),(1345,623994324130717185555184304282),(1346,1071983720074961031),(1347,1080944184179867745),(1348,4908892835657731691631724427624587),(1349,999919527356743773),(1350,1080994218401956017),(1351,13651113095330943262770),(1352,1071985919098724522),(1353,131955221282874),(1354,1058469622188712090),(1355,8707921672961711890605),(1356,16107618416),(1357,123152886259742),(1358,131956429406238),(1359,131956429291584),(1360,623989790068521253647528067227),(1361,113257281757214),(1362,131955220553758),(1363,56219478263038699408637976),(1364,864790096045736000),(1365,564559297937638673671957897362),(1366,6863008549519725232274),(1367,851279297499168798),(1368,36574249231379233229168666),(1369,589316285113237911743661039646),(1370,131956428365854),(1371,71938244450550581296488621),(1372,591806069056413023421511254191),(1373,34760196396652087829258266),(1374,589316285113255926692261986334),(1375,37783396497499936803749944),(1376,1089992620019769490),(1377,52896629584771718423461918),(1378,76473708765686170228523181),(1379,9335169527061367193780),(1380,343045836670818756239423834386959838937118),(1381,16107814942),(1382,16040452126),(1383,113262583488576),(1384,72844938756707061037490322),(1385,58035339234529919429312576),(1386,4827679007647977050429494905880730),(1387,309521584107542001946609549368),(1388,113262583357504),(1389,9298276039463032791218),(1390,123159128309824),(1391,287236849347498364010905354266),(1392,102816283992218),(1393,8191340768108123209875),(1394,8486466149785069477952),(1395,102816753819818),(1396,8191327261708562120734),(1397,1071958427885191337),(1398,76473561178222231981219978),(1399,16108003425),(1400,136355549659256),(1401,16175079631),(1402,139104395583661),(1403,833262149740863630),(1404,16175194339),(1405,58639654561363699512197254),(1406,74961998034795331998515350),(1407,15503966383),(1408,132506722099376),(1409,591802442094446204199275511942),(1410,824256600088952967),(1411,9187505475537685807239),(1412,16106774558),(1413,1058473471284658342),(1414,846779545893945483),(1415,41875712506512517023236533399537762439),(1416,41875712504022128653806377683435061294),(1417,309519769796362775326603034646),(1418,1139547611231781052),(1419,132506923630768),(1420,3394610780564324139034),(1421,73450545576336471551918258),(1422,869297544769216672),(1423,9003029036946714148894),(1424,16308920494),(1425,1089999768119959582),(1426,1121502422369714342),(1427,1076488417939357864),(1428,100065357152390),(1429,9150422813659485626426),(1430,623996742129308796978561531929),(1432,1121502421899878560)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1319549,get4 s1319549 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1319549 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cbe38f83950cb1 0x1422599c22d10b5 0x18fc2c44b3582fa 0x159a59bc2910c7f) (w 0x78c5574b39842e 0x85c2b28291052a 0x1a841ca86b3155f 0xe3c0ac84130ca6)) (q (w 0x198a59dcb3304f6 0x1eb2331c391072a 0x198e331866f0726 0x19863c183990cc1) (w 0x1acc35283990ca5 0x9ec1c78b3b155e 0x84c14a4aaf9666 0x2ccc5578b3b8346))) (q (q (w 0x18c0e54aaf9002 0x1622031c1d90a3a 0x19843c7451d89e2 0x13dc56546618cc6) (w 0xe1416b82b48cc7 0x10ac3fe83cb07e6 0x13d445647fd8822 0x2cf604585b4915b)) (q (w 0x104c59fcacd0b11 0x2d0e41a856e9683 0xe643508b410d49 0x9ec32986b3072a) (w 0x17409580909683 0x2cfe13d8b3e968b 0xb5c4e14b478822 0x1fdc22c49c3870a)))) (q (q (q (w 0x7d428981190c52 0xd1c03186b106d2 0x13d435589c3066a 0x14ac34e84f709e2) (w 0x105c2c4841708e2 0x2d1c35283930d42 0x2d0410b807f1672 0x9ec116838f0ca6)) (q (w 0x1162031c8011666 0x180c22c45fb8bf6 0x64e0c981f88d3b 0xa3a5a0c4430a51) (w 0x1fd25a3c19f04ca 0x5f441f4b49911e 0xccc35784870a12 0x1aa45a4828b03c6))) (q (q (w 0x2d2e01a81969693 0x2d2610b8b490d49 0x2d2427b84eb1549 0xe64359807f1672) (w 0x2a96329838f0d4a 0x1a7c35685bd0d5d 0x2d2627b84f109d6 0x2c41f282450195)) (q (w 0x32e295827b0ce6 0x28ce5198265111d 0x7e40fa805b0395 0x47c5a38a54969b) (w 0x1ad429a8543169a 0x1a8c1c7807f0196 0x2ccc0318aa501d2 0x9ec5578801045a))))) (q (q (q (q (w 0x2cfe2098b3e8197 0x162259acb3504d5 0x1ad41f282451692 0xe5459f86a0969f) (w 0x2a9432980cb0d66 0x9ec4008aaf1666 0x19cc0588b4e8197 0x1a8420986a301d2)) (q (w 0x32c10b86b3072a 0x20040318aa50ca6 0x18e13d8b33155e 0x2bd4357821f10f9) (w 0x29541ca86a100c6 0x85c10682130d66 0x20043298aa50196 0x22ac599827b155e))) (q (q (w 0x27d452a4063845a 0xa4414a81a3033e 0x32e07c80eb0163 0x2c61c780f90161) (w 0xe241c3841b059d 0x1fc35983910d42 0x154156835f06d6 0x7dc052812d0256)) (q (w 0x2cd202ac38f03f2 0x13ac4478a3303c6 0x1acc03f87f5034e 0x22435083910646) (w 0x1a9405880e700aa 0x18c07c838f0196 0x9bc13d8699107a 0x1a8202ac22d1156)))) (q (q (q (w 0x97c52a40638112 0x57c41240b184c6 0x57e5a5819a8197 0x87e0d581a914a9) (w 0x9be112822114a9 0xcec50189fd0a31 0x5140a0819a86bf 0xaac181832486d7)) (q (w 0x20fc0a88ad48713 0x20961478213041a 0x8ec11e815b14c9 0xf741ea8680907b) (w 0x1106150844093eb 0x2872036c2a100d9 0xd9c5404a1d853e 0x6ee0dd87029467))) (q (q (w 0x1382381c0611581 0x11340b144e1889e 0x222e278888a82c7 0x17fa49dc41b1275) (w 0x4433f45ff8836 0x29de2798a768cff 0x2ab2540c08d1609 0x112c30f427784ee)) (q (w 0xafe20d82be8c3f 0x2b12552c5871605 0x13c40654aad8222 0x264642689908197) (w 0x1f8a1a2c8bb0689 0x3d400047e38566 0xace15989068003 0x2ae2389c8c90e25)))))) (q (q (q (q (q (w 0x111c1d548bb89e2 0x89e27782268757 0xd2a223c4471431 0x111423b434b8026) (w 0x11de4268994888b 0x281a426c411128d 0x1404a49078752 0xf417f40938126)) (q (w 0x260a04ac4af0962 0x45c33f44af8832 0xafe1d282be8cff 0xd324a3c4f71549) (w 0x139432041c5838a 0x74e0ea81d2869b 0x89a2e7c1a70b9d 0x5744ea42278832))) (q (q (w 0x241e20889068c83 0x260e129824d0a99 0x265601d83cd0605 0x1482437c73310dd) (w 0x20c24eac6c70a9a 0xcec51b48318036 0x5f441f8876940f 0x28662858509089a)) (q (w 0x143451582d91331 0x13a443b86eb02fa 0x85c50c858709d6 0xa54149865f0426) (w 0x11f213ccb3304f2 0x2666275847d89d2 0x2a961068261051d 0x59a122c2451065)))) (q (q (q (w 0x23cc2a84aaf82e6 0x91602a82449573 0x2abe0cb815f155d 0x1f6422c852106d1) (w 0xab42ab854d0c62 0x8340f584930d66 0x2c414781fd042e 0x4b408f86ab0886)) (q (w 0x2ccc02a8aaf0232 0x19cc238822d1156 0x9ec25c86b5048a 0x1536106828e80ab) (w 0x1aa40588ac1907e 0x4c23c85888163 0x47c02380450b6a 0x1a7c05888c30426))) (q (q (w 0x19cc02a832d0996 0x12e42858b33048a 0x8b445584eb0a12 0x9aa02ac27b0d6a) (w 0x20fa058c28f114a 0x1fa122c213041a 0x12bc28248a585be 0x23ec1cd4505882a)) (q (w 0x148452686a10d62 0x66425481350826 0x124c16c85050096 0x16d400988a50be2) (w 0x78c26486b50ce6 0xa3c135810d03aa 0x914058812d0256 0x142c28484cb0d52))))) (q (q (q (q (w 0x8b44558b3309d6 0x2440fb439b84f6 0x29362c485058826 0x2c4095839b0016) (w 0x914147826b03aa 0x9ec3548b330996 0x8b445584eb0a12 0x2b1615588ec8737)) (q (w 0x2b561168a711155 0x1a8c34f82e5104d 0x2b5413d8411082a 0x3a4339839b0d5a) (w 0x1ad402a86a501d6 0x142425c827904f6 0x15611688ab09d6 0x28d4557811f107d))) (q (q (w 0x142402a84d5098e 0x8b445586a909d6 0x1564008b3304f6 0x20fc14781d503ed) (w 0x113c04a4279848a 0x257c0cc40958562 0x83443b439b89d6 0x1445f48278426)) (q (w 0x113c28341cb8396 0xb3c1c5495f889a 0x28d65578508859f 0x142256ac17d14bd) (w 0x6c0fc4b0389d6 0x2b165628492960b 0x1c4a599c12d0e25 0x8b44554b35824e)))) (q (q (q (w 0x2d2e1bd8090967f 0x12525a7c0391269 0x1dda24ac469122a 0xcbc3bf4915865e) (w 0x23a647483748eff 0x2425a8c2b908e6 0x1545844b538036 0x225452c4b5584f6)) (q (w 0x2d545abc69f09ee 0x15613d80550d5e 0x2d563e284730fad 0x13f25acc3d50d45) (w 0x186431887eb088e 0x1054446444788e6 0x2d7620c86a296b7 0x2cfa079c5ad01e5))) (q (q (w 0x209c148405580aa 0x2d7e26289e08b5b 0x2262421c3e11085 0x1142da48998676) (w 0x11c4774b61808e 0x2d6c34f48ef89ee 0x9ec19986a5065e 0x7640fb4b63967e)) (q (w 0x22843554b658ac6 0x1aca5b3c2b70572 0x2da623884730ac6 0x2a462588a9109c5) (w 0x3453ac01114e9 0x67c0d181170b66 0x3400885b696d7 0x2db60d1819f0b66))))))) (q (q (q (q (q (q (w 0x2dbe3d88751041a 0x1c00680110b91 0x83410b8b718f72 0xf1a5b9c143033e) (w 0x14b43c84b7585ca 0xb9424f4b778f1a 0x2d8c48c880096f3 0x15613d8055167e)) (q (w 0x83414482131579 0x15434b84eb034e 0x6cc11781f284f7 0x276c126883f023e) (w 0x69c4af827b111e 0x200602a869709d6 0x24660028af30095 0x15c24d852706d1))) (q (q (w 0xe3c32180a511aa 0xabc41985731306 0x90428481330972 0x1224243822f0296) (w 0x6cc0ae84430d5a 0x20fc10e847f0d56 0x13ac4af824d13b6 0x69c4fd86b507d2)) (q (w 0x1a5c44782510ce6 0x1a0c12880ef00aa 0x66c0af888f1232 0x69c02a869709d6) (w 0x12e441945279002 0x23ec4ea86b0967f 0x194c10088e1157e 0x1a7c196868301d6)))) (q (q (q (w 0x110c359852716c2 0x8bc238848708fe 0x6cc0cd821d02ba 0x1ad412088010d2a) (w 0x9344ed883f13f6 0x257c02a8697111e 0x20fc46084eb034e 0x257c44789db049a)) (q (w 0x15434b84eb034e 0x574559823c8a4f 0x2fc3408b2c91c3 0x77c47881c5016e) (w 0x9bc2858147157a 0x194c0fe8a5302a2 0x13ac02a869701f2 0x56c5204ab3834e))) (q (q (w 0x69c55985b5001e 0x2ace02a869709d6 0x15434b82bd147d 0x236c53781b2957f) (w 0xe6417b48db82a2 0x236e46d850a94df 0x2ace34182891565 0x140a88ad10479)) (q (w 0x2f43514b638012 0x10841f483df0ce6 0x155c478863b0bf2 0x11c40a38399157a) (w 0x2d8c137850b0d66 0x194c0fe86b51566 0x15434b828901f2 0x2ace34181a709d6))))) (q (q (q (q (w 0x160c23883dd1429 0x1a5c0fe81df01da 0x3e4329839900aa 0x2df627588e296f7) (w 0x2df455e81d316f5 0x13ac0d3826f0d66 0x1a5c55986830512 0x13542844b7b80aa)) (q (w 0x69c5598b7b16fb 0xd741c34ab389d6 0x13ac5b188da96f7 0x295e2758a5691b7) (w 0xb945bfc3430d45 0x154c31888d5093a 0x12e435986b111f6 0x6f42088afe9703))) (q (q (w 0x2e04579869e837b 0x23b41558493037a 0x77c573814b14ae 0x142c2388147107e) (w 0x238435681fd12be 0x236c13780e909d6 0x200407c82891566 0x149c0d380550d2e)) (q (w 0x160c2128588837b 0x257c0a3883f03be 0x9be14484eb034e 0x2acc46d84eb0a16) (w 0x69c40080f90512 0x15434b81bd0a4e 0xa542618244837b 0x13ac0d3895f0086)))) (q (q (q (w 0x149e02c80c28087 0x3e40de887d0125 0x10c13d8ab309d6 0x28ea049c0550d2e) (w 0x2754596427b89d6 0x2464100868307d2 0xdac23f86b30886 0x9ec0ae850b14ba)) (q (w 0x1ad4275800b00b6 0x276c1268a5513f6 0x223c1288673034e 0x6f432986950126) (w 0x80602a86970086 0x3ac15e8a3f0d05 0x6f403d808f1652 0x13ac02a86970086))) (q (q (w 0x23ec58f4695834e 0x110c1c885a90a56 0x142c52e847f0d66 0x2140ae86830d42) (w 0x174100827b01d6 0x6f4275869500b6 0x27ec35a82410086 0x69c4ed824d14aa)) (q (w 0x24c44782510ce6 0x7d2021c0550d2e 0x10c08f81b3045e 0x223c4ed824d14aa) (w 0x69c02a86970126 0x230c48c80ee8087 0x93c12682510022 0x13ac0d3895f104a)))))) (q (q (q (q (q (w 0x47c43740938016 0x6f612f826303ea 0x28d2100c0550512 0x69c100888f03de) (w 0x6ca100c05b09d6 0x257c12281ef02a6 0x223a13dc4eb034e 0x24c100827b037a)) (q (w 0x154041805900b6 0x2c20dec08301de 0x2abc0a9827b098e 0x13ac0d385090366) (w 0xae444a87288163 0x4640968735113a 0x1d428584710162 0x15439581a709d6))) (q (q (w 0x15940f18a1882a7 0x7bc1c78b2b111e 0x3a40588153023e 0x20c049872b037a) (w 0x13ac0c080550116 0xdaa049c059034e 0x13ac4478a511232 0xa2411d40b18016)) (q (w 0x69c28580b102a7 0x216c021827f09d6 0x6f6049805b00b2 0x1c84243885f1065) (w 0x223c4fd824114a2 0x1c440d380f9010a 0x121c5188832810b 0x27ec1208a510e42)))) (q (q (q (w 0x54c100c1a7111e 0x142425c80850cb2 0x19e40de87110a16 0x69c275804304fe) (w 0x24c42d805b00b2 0x164049885b06ae 0x2b54122408580b6 0x257c14a82930376)) (q (w 0x1b02049c4eb034e 0x7bc0d9815f02a2 0x1ec4af8055048a 0x223a0a9c1a709d6) (w 0x24c042815315aa 0x3ac52641bb8086 0x1ec360815f03e2 0x2140a981a709d6))) (q (q (w 0x6f602a80430126 0x1cf45818391167d 0x22404f872b0aca 0x1cfc0de872f01de) (w 0x78c12f82610cf6 0x1b040af811f10de 0x69c275807b00aa 0x2140a9888f0482)) (q (w 0x6f60dd80430126 0x121c23f82a70265 0x8740ae81050912 0x20fc08f81b302be) (w 0x6ec0de89fb049a 0x1ec4af8153111e 0x24c04281a709d6 0x3ac51041338086))))) (q (q (q (q (w 0x216c42c808f057a 0x69c03d80850266 0x10c049827f09d6 0x23e15e8a1e810b) (w 0x19e41f484eb07fd 0x9044fd872101ce 0x3ac38880f9111e 0x10c13f809310b6)) (q (w 0x2bc3874133834e 0x106c06482b513ae 0x217c033805700de 0x1c2c2448487014a) (w 0xe3c196850b0a12 0x19342cd85f90842 0x2ca400981330c9e 0x23c04284eb12be))) (q (q (w 0x1c84073867907d2 0x223c1208a5113f6 0x216c075871101f2 0x69c021827f0126) (w 0x66c0238a1e80af 0x1c4452880570242 0x69c07c80eb111e 0x9fc42d809309d6)) (q (w 0x10441eb40578086 0x190c42082e70e1e 0x12e427085730102 0x142413f87210e32) (w 0x19e13f870b12be 0x1c3c208808107ad 0x11fc03383dd07ca 0x297433c80ef0912)))) (q (q (q (w 0x94411981490e42 0x257c120828904a6 0x57408580570126 0x69c275885b0366) (w 0x223a033c04304fe 0x11c033806f91c6 0x13ac0d381210336 0x20606780ee80cf)) (q (w 0x14244c284a711d9 0x1c3420988f10186 0x14001838f165e 0x1c3a047c22903be) (w 0x32638c82e50686 0x32424e84b90dc1 0x23c2ab863111aa 0x11c4196868301d2))) (q (q (w 0x52c0ae8719043a 0x1c7c0fe80930366 0x69c4af8b63160e 0x2944447805709d6) (w 0x10c13f885b00ce 0xaac13788ec811f 0x13ac0d385090926 0x13ac0d3850b0193)) (q (w 0x6640ae8a29111e 0x24c047812f003a 0x69c4af8b63160e 0x19c528888f09d6) (w 0x23e021827f10b6 0x280419084190605 0x142c00184930556 0x664097802502ba)))))))) (q (q (q (q (q (q (q (w 0x23c38580470336 0x29444478b63160e 0x13ac0d3895f00ce 0x19e42d804304fe) (w 0x23e0cd85f1064d 0xdcc055833500c9 0x18c42ca885301ca 0x2cbc03c85570c7a)) (q (w 0x23c0c7834b0e1a 0x11c407780c9082a 0x196404280930a16 0x7f40ee81d300ae) (w 0x257c00882210e3e 0x56c59484eb034e 0x2944447815100ce 0x196021827f10b6))) (q (q (w 0x74c03280b70475 0x69c4af8a510022 0x544021827f09d6 0x19c42d815b1652) (w 0x69c128806e80cb 0x1a0a037c85b09d6 0x51c25c82010162 0x1bc33c850b0a12)) (q (w 0x196427581a700ca 0x2ca4021827f00ae 0x196033885b02b6 0x1c3c3868a450ed9) (w 0x162405580bf0826 0x1c7c0e2871d11e2 0x4423d888f03be 0x66c1b5813714a2)))) (q (q (q (w 0x13ac0d3895f0096 0x2ca402b865910b6 0x3bc021827f00ce 0x9fc33c80570126) (w 0x13ac0d3850b0086 0x19442d815b02a2 0x1bc0748a2880df 0x9fc04980650e16)) (q (w 0xcc11e40658086 0x2ca2047c85b00df 0x216c128808f14a6 0x69c275819900ce) (w 0x13ac44a80ee8163 0x4864608a508193 0x10c047c27f011e 0x1940cc81b310b6))) (q (q (w 0x32402581a709d6 0x69c03281990162 0x15c021809309d6 0x23c0d9405780ce) (w 0x5740d384eb0332 0x196021885b00ae 0x194594812114a5 0x19c02b815d0366)) (q (w 0x9fc27581a710b6 0x93450c40578086 0x13ac0d380658302 0x914152881a80cf) (w 0x19c4d0888f0926 0x47c27581a712be 0x6cc285812d0256 0x19e0d384eb00ae))))) (q (q (q (q (w 0x23e127824d107d 0x8bc047811f03e5 0x19c0a88245111e 0x21427581a712be) (w 0x257c13c406780ae 0x47c04284eb034e 0x2c64478ad500ae 0xae459580791139)) (q (w 0x2bf2090c0550cb6 0x11c4090872b082e 0x1ca428580550e6a 0x2b6c39d412180aa) (w 0x17ac48f8499086e 0x48439682e5115e 0x13ac33d80c90e52 0x1cfc07c87350232))) (q (q (w 0x32622180550e6e 0x1cea090c05510d9 0x1cfc295852d0a42 0x2e421b873a825f) (w 0x1f64238841908b2 0xf7c318850b0e5a 0x4bc17b855507ba 0xe6409080450d82)) (q (w 0x110c06480e90e5e 0x1cfc25c84cb0e6e 0xe6c57a8a5f0e7a 0x91410b81eb0cb6) (w 0x1cd405881fd01f2 0x46408f812b025a 0x13ac0d3895f00aa 0x15c04280430126)))) (q (q (q (w 0x5cc52f404380ce 0x13ac0d3895f048a 0x10c0d381b303f2 0x1d82021c08500ae) (w 0xd8c4e240578352 0x121c4d08b390ac6 0x70433f81ab12ee 0x15c10b88c903a6)) (q (w 0x19e02188ab10e2 0x13944c586dd1695 0x27c2a5850b15f2 0xa5459c856306c6) (w 0x2684126821713f6 0x87c1408876810b 0x2140d580570127 0x7dc0fa802113d6))) (q (q (w 0x22ac438821700ce 0x16411d40b18086 0x2441be85888173 0xa4404f80b90193) (w 0x22fc27380b1049a 0x27ac59c80850356 0x19c0fb81f50042 0x10c43888ab042e)) (q (w 0x21614085b480cf 0x22ac46381610c82 0x8ea058c871041a 0x93408888c70da2) (w 0x21604288b88243 0x22fc04880b10241 0x2e40fa8021021a 0x934438820d03ee)))))) (q (q (q (q (q (w 0x2c602188ab03a6 0x1bb4097c0af1561 0x1bfc37786770de2 0x792099c2810dfa) (w 0x214058809d103a 0x7dc0fa80b90042 0x22ac126829103a6 0x2760218871041a)) (q (w 0xbdc0fe8501051d 0x1c040e183990a5a 0x195c37f86ef0de2 0xbda058c5470dfa) (w 0x23ec1cc83df03fa 0x1acc35186a5051e 0x87c35886b50ca6 0x10c45580b10502))) (q (q (w 0x2b1a058c09d00ce 0x27403380b1098e 0x54e2638538826f 0x1c0ddc1ab124d) (w 0x2140a989d50896 0x8ec0ab80cf016e 0x250409b81c10472 0x19c438825101ce)) (q (w 0x4de02188ab013a 0x164008821303ed 0x54e0ab81610186 0xa240fa88c113c9) (w 0x10ec0a982390516 0x21c40e089d50896 0x10c455809d00ce 0x7da0a9c13709ca)))) (q (q (q (w 0x6ac04941bd8112 0x24e04e80430352 0x1c00680110109 0x74e19b81f88387) (w 0xa040e989890265 0x1af432941dd90e2 0x1ac447d85a90732 0x1acc33986a5133a)) (q (w 0x21409281dd0d6a 0x77634088711156 0xe641c880630ca5 0x1a9435888fb0b52) (w 0x18e35a86b30ce6 0x14b432b83990b51 0x19dc37887010112 0xa0409989f10dfe))) (q (q (w 0x21c40fc81f500c6 0x139446081e58d02 0x8040a989b68403 0x90409b806710e2) (w 0x22ac4ed81c3051e 0x274272809312be 0x12a428342018086 0x54c4ce89f30282)) (q (w 0x8040ee81bf13aa 0x13944af89db0386 0x24c1478241013a 0x22ac4388067026e) (w 0x4cc031421d8086 0x7dc34088710116 0x8040ee81bf043a 0xa3c4ed82410386))))) (q (q (q (q (w 0x19c02188711156 0x1394049895f013a 0x54c4bd4133826e 0xa2410980b10386) (w 0x274438813301f2 0x24c4af80431156 0x131c284413389ca 0x4ce27280930266)) (q (w 0x70a09bc61f0185 0x2744388213069a 0x1394049895f0086 0x776272850882a7) (w 0x23ec48583950fd1 0x1ac432986a107ca 0x1ad435986a30ce6 0x11c424481e90502))) (q (q (w 0x19c0ee84c90a16 0x9044fd838101d2 0x54c4ed81c3051e 0x21f404e809312be) (w 0x10c45584e50266 0x4cc460899c8267 0x22ac0a989db0386 0x257c04e804310e2)) (q (w 0x70a099c4e50126 0x4cc14a84c30426 0x21c445584e512be 0x4ce049809d0086) (w 0x209c0a9c28114a9 0xa5426182130387 0x27402188711156 0x70c43841dd8126)))) (q (q (q (w 0x27c20e1c09d0086 0x104c11c86ed0eda 0x7a41f288cf0856 0x135426b8701081e) (w 0x19dc057850902e6 0xa0437780e9139e 0x155c1bc87008403 0x142c284847109aa)) (q (w 0x87e4f88238843b 0x80437883990439 0x1bbc37f828903fa 0x80607c82810cae) (w 0x24c0ee81c308fa 0x19c02182811156 0x8a63b686ec843b 0x2a844f883e5129a))) (q (q (w 0x135c4ba82390e02 0x273c2c3817309aa 0x1bbc05781130dd2 0x14ac535426f8502) (w 0x103c17385810bd2 0xaac16c842b07ba 0x9bc2868a2b08e2 0x87407489cf0cee)) (q (w 0x8042c384e90dd6 0x1bfc37c86ef0cae 0x19c02188ab0502 0x3e40fe81330126) (w 0x8060e181dd0512 0x8e436e81550185 0x7044c5821d8476 0x16045be892915f2))))))) (q (q (q (q (q (q (w 0x9e60e08ada84df 0x8e4055814b08e9 0x2bf4286427b8476 0xcec350827b03da) (w 0xda435888fb0782 0x1a7c35582e504f2 0x161c57c84e909ce 0x1ad41f285090d5a)) (q (w 0x1a8c43888ab04de 0x2c0434f426f8ce6 0xf142a982e508e2 0x190c32488410fbe) (w 0x70435888fb0ada 0xf944ba82390156 0x12e40b984d50d6a 0x22ac074867304de))) (q (q (w 0x7f4049809d10e2 0x10c0e181dd0512 0x19c35981330d5a 0x148a137c2010d46) (w 0x267a10ec1c1043a 0x148c11d83350156 0x14ac2e280b10382 0x10c43888ab05ee)) (q (w 0x1ad426a85848163 0x1a8c05883dd07be 0x19c35986a50732 0x70c100826f0ca6) (w 0x7740fe80f90512 0x54e0a988768163 0x10c45580b113b6 0x253a058c093013a)))) (q (q (q (w 0x1bac19d86ed0836 0x190c42088af0bca 0xf94140852d0ae2 0x275409384428403) (w 0x27c413dc99d04df 0x1c0433b82010dfa 0xa0437f86f90dde 0x70413d42018426)) (q (w 0x127c055893084f7 0x145417281b1078a 0x1aac27483690d3e 0x1ab40a081270a16) (w 0x104c36b42a58d62 0xcec1b486a10d56 0x7d40d885170a2a 0x190c46f887103ca))) (q (q (w 0xf9435888fb0ae2 0xa9435a86730d46 0x190c42088d511be 0x9ec35888fb0ae2) (w 0x1a8c35a867307ca 0x27ec12089cd0402 0x4cc0588213051e 0x19c02188711156)) (q (w 0x1452058c093013a 0x190c46f81339412 0x79635888fb10e2 0x40c102806b03a1) (w 0x18b40fa81b103fe 0x1a941c086530266 0x130425f83e907d6 0xda40f2856f0ae2))))) (q (q (q (q (w 0x19cc35886ab11f6 0x1a9c35686b30d6a 0x19c438869b0d1e 0x273412088ab13f6) (w 0x10c0ee8093051e 0x10ac1bd83508207 0x1bc420889cf07aa 0x190c2b883dd07d2)) (q (w 0x6fc118851511be 0x9040fa81f90362 0x1bdc29684370dfa 0x1be438086770dfa) (w 0x21c408182810dfe 0x22ac4fd80b100ce 0x10c049828f139a 0x139c4dc41038272))) (q (q (w 0x190a081c4410206 0x275c2b783350c46 0x4ce28684b911da 0x1bf437b852d086e) (w 0x161c37f86f90e02 0xda409941d18a16 0x1ad435886ab11f6 0x142c2c381d10502)) (q (w 0x21c40818141024e 0x276c4fd80b100ce 0x24c14782411156 0xa0437b41038086) (w 0x105c2c441338d56 0x1ad4140870083a3 0x194c1c086a483cb 0x2ae20ffc3950722)))) (q (q (q (w 0x142c28484710972 0x1ac435088fb03fe 0x90403382810d66 0x27ec0f281dd051e) (w 0x40c27281d10126 0x80602188ab0162 0x4a40f484890a15 0x23442d4412989ca)) (q (w 0x1bf429681290de2 0x74410086ff0cee 0x2c4033810309ca 0x79414789cd0482) (w 0x10c04988ab13f6 0x9ec0a08b168207 0x19c4388103133a 0x24c45589fb013a))) (q (q (w 0x22ac4ed81530086 0x276049809d0086 0x40e26a89290b89 0x2c419689f90d3d) (w 0x7460b982388253 0xb841cb82490889 0x190c24c85550ade 0x18a446f891f0c62)) (q (w 0x1ac41b488fb0a2a 0x8e40d881c11202 0x1a6c0b584b902e6 0x80635686b30d1e) (w 0xa9648084710a19 0x1a7c0f282010472 0x1b5c1a68133129e 0x3a433980930822)))))) (q (q (q (q (q (w 0x3e432981290d4a 0x77414482130386 0x19c058809d03fa 0xb8602188ab10e2) (w 0x18c435087d9063d 0x11c416c85530ffa 0x214004850d1456 0x554152823b017e)) (q (w 0x1ac41b488fb05c2 0x7f40f2820104f2 0x3e432986b30226 0xd3422180e90ce6) (w 0x1a7c36b813300ce 0x84c0e18411129e 0x24c058809d0512 0x1a9402188ab10e2))) (q (q (w 0x8060ee82810252 0x80426a83f50b09 0x2c414081290d4a 0x84c0e181dd0512) (w 0x4a60218871013a 0xae419a89c30dd9 0x1f6446f84570a26 0x10dc29685530c62)) (q (w 0xfd40f282790dfa 0x1be423882d90856 0x4cc375850d1456 0x1b5c4a7834d0886) (w 0x22ac05880930822 0x27410981c303fa 0x4a437f86e910e2 0x1422100c0670086)))) (q (q (q (w 0x4a410080931332 0xe641f482f68127 0x1dc01680008403 0x247c072849b0932) (w 0x145431686290b2a 0x104436b8133086e 0x14b400b82010de2 0x6c44f880850cee)) (q (w 0x79405580bd0182 0x25d411c8a530df2 0x12e40b984cb09aa 0x1b9c37f86570126) (w 0x70c0b581290d26 0x7f407c82890426 0x19c0ee80b1013a 0x15402188ab10e2))) (q (q (w 0x129c3d089d68003 0x26a426d40178822 0x1bec2088589002e 0x1f7c1c785548087) (w 0x1bb43248413070e 0xd4c1f2876d0ada 0x6c40f680430dde 0x25d411c8a530156)) (q (w 0x273c34981e50002 0x3a433b88ab049e 0x209c0b984b90a1e 0x2a5c37c404390e2) (w 0x21841e285ef05ba 0x154c31886331082 0x18bc21f813308e6 0x1db437684130b12))))) (q (q (q (q (w 0x1a4c28783e5015e 0xbc425a40679156 0x3042768041087e 0x55c4bd858902fe) (w 0x18bc37b4077849e 0x1f7c2a984730b12 0x92401440938c92 0x15b42b783eb07da)) (q (w 0x1dc37c84bb0126 0x10c03386ef0822 0x79400086fb0a1e 0x5ac37386f30d6e) (w 0xa344558871104e 0x1842021c0e90cee 0x1bb424d8395102e 0x2c3c1a384bb00ea))) (q (q (w 0x10f410e86f91172 0x52c0ab8155086a 0x8e456d833500c2 0x1bf44f885230476) (w 0x1bec074804300ef 0x188434981e50002 0x209c127854f139e 0x2632021c8ab10e2)) (q (w 0xc7437c84b5079a 0x2532049c4110b12 0x3842098387080a 0x19c19d86770dda) (w 0xcd421a80930dde 0x27c403885170a2a 0x8e452981b103da 0x1a4c00086fb12ea)))) (q (q (q (w 0x25c4e786e90dea 0x5e40bb816f041a 0x209c455824f0526 0x19e31888df10e2) (w 0xe3c1ca89810dd9 0x79402180670aaa 0xf7441586ee8087 0x564033ca171622)) (q (w 0x21dc09e899d0dfa 0x9040ba824d04a2 0x21c445582950522 0x7da049c54f03ca) (w 0x74c19b812513a6 0x1a405680e4813b 0x191404e86ed00f2 0xfb425d86ef0df2))) (q (q (w 0x15bc43b83dd07ca 0x1adc120824d0b22 0x16642ca86e70de6 0x155431988610c7a) (w 0x15b4063856e80d3 0x26c19c806b0756 0x25ba035c07906e6 0x74c0fc802b00ea)) (q (w 0x267437e806b0dda 0xa3c0d68139027a 0x1bcc35b86fb00d2 0x214c31e85990dce) (w 0x155431988610c62 0xfb4124885480d3 0x15b42b784fd07d6 0x12ec5af86f880d7))))))))) (q (q (q (q (q (q (q (q (w 0x1a40b5806b015b 0x18cc31c88610b26 0x1bec43888ab0aaa 0x1bcc35b86930002) (w 0x13cc16440698dce 0xcbc23986eb0dee 0x1be425d84fd00d7 0x1ac2a940b196be)) (q (w 0x1bb4058861d0fbe 0x19dc034838f072a 0x437d809301d2 0x117a021c04303ca) (w 0x27c419a80b50242 0x214c50183730dfa 0x2d442aa86f70c62 0x1bbc375839500f2))) (q (q (w 0x104c20884150dda 0x1bec43888ab0086 0x153c4e786930002 0x1bf41c780668087) (w 0x21dc09e899d00a2 0x9040ba824d04a2 0x3e41c082950522 0x195a033c54f139e)) (q (w 0x21c445580670086 0x1674072404383ca 0x109c371849080cf 0x158c452807f0556) (w 0x1bec43f81c10a96 0x4444e786e90dea 0x85c12782910216 0x5144ce895080d3)))) (q (q (q (w 0x6b4035c10d027a 0x85c4e7806980d2 0x1bbc0578b128127 0x1d41a880b192aa) (w 0x7e437681bf0462 0xe3c1d0842703ea 0x158c452807f0282 0x1ba437a854b0dfa)) (q (w 0x19dc1268217139e 0xebc43140b5939a 0x21dc05a899d00fa 0x26843b08295049a) (w 0x39203ec2170126 0x11cc05584590c0a 0x287403a8133136e 0x7dc08c8127086a))) (q (q (w 0x26744ea827b0a46 0x1a4c43888ab0382 0x20ec2b840938dfe 0x30437780e187ca) (w 0x1d405580591172 0x10dc2fd856e8253 0xae444e41778976 0x27437681c3872a)) (q (w 0x1d4094823f02c2 0x138c25a412983ee 0x8a20e9c2fd152a 0xd4c05783e514d2) (w 0x2a0c2c381d30dde 0x8c411781f11172 0x13143758129037e 0x49c21f8125139e))))) (q (q (q (q (w 0x46423981770df2 0x4cc37d82410dfa 0x1a4c0f288ab024e 0x382094c6ff10e2) (w 0x1d40e986ef015e 0x7d40fc81610462 0x111a04ec241013a 0xe5403c82b910d6)) (q (w 0x1314375809d0dda 0x1bfc37386b70df6 0xe5c0a7409d8272 0x64183832f072a) (w 0x1f7c22b84990fd6 0x190c32487d911aa 0x12ec21b81770ade 0x10fc239809d0df2))) (q (q (w 0x1bec43888ab0266 0x1bfc379869303ca 0x1bba04ec6fd0482 0x104c20886ed0c6a) (w 0x274317858901c3 0x195c04986fd0252 0x260c075867710ee 0x276c14a89cd049a)) (q (w 0x7f44e786fb051e 0x1a4c03e86ff0086 0x4455887103ca 0x104c0118090813b) (w 0x6fc317858908da 0x4f40a281f503f2 0x5d412688770253 0x21c400086fb1156)))) (q (q (q (w 0x21c409488aa829f 0x125420881368253 0x4de37d862f0b12 0x1db4317887d0dd9) (w 0x21406086ef07ca 0x27c405581370262 0x21fc4ba8a530382 0x1a4c00086fb1156)) (q (w 0x3a433b88710dfe 0x6b40b781790522 0x1bec04b814f0252 0x105414d41298002) (w 0xe8c317858908da 0x4f40a286bd0152 0x934128887700e6 0xe04466829102ea))) (q (q (w 0x21c445581290cae 0x1ce4e780010df6 0xf743758415085d 0x18cc4308571065e) (w 0x944028838f0fd6 0x273c1c082910482 0x2184348857080a3 0x3840ac87eb0c66)) (q (w 0x90414582510cee 0x7f404e80730266 0x1a4c03e86ff0086 0x1bec455887103ca) (w 0xeac27e40a98002 0x1c6c508856e81c3 0xfb4070861b10c2 0x386102847307d6)))))) (q (q (q (q (q (w 0x15b43f583970e35 0x186c30e88610fbe 0x4a405684fc8253 0xa44074867701c2) (w 0x4e402886570152 0x1b9c37986b7021a 0x1bf437d813308e6 0x10c0fe809d00e6)) (q (w 0x21c4349807d0dfe 0x1460f280011156 0x1bac37c84ef0961 0x4a427e832f0976) (w 0x19dc32b820b01c2 0x5bc0bc80e901d6 0x10fc02881ad0802 0x11cc37386f30d6e))) (q (q (w 0x7f404e80730266 0x1a4c03e86ff0086 0x1bec455887103ca 0x4f44ce40518002) (w 0xefc2f740a993ca 0x2a402840ad8a26 0x10c0fe809d00e6 0x21c4455807d0dfe)) (q (w 0x10e34981e50002 0xa54149824f104d 0x5bc296821e80a3 0x85c41382870dfe) (w 0x1bfc29686fc80e7 0x100409e806b133a 0x1bfa028c05100e6 0x144146852d00d2)))) (q (q (q (w 0xe450e4069939e 0x148c0fb82390476 0x1a437e89f1133a 0x144295828d0516) (w 0x2cd40494069939e 0x1bec43888ab133a 0x2d429686fe80d7 0x93443b806b0dfa)) (q (w 0x144295828f13b6 0x1a4c0218069139e 0x4455887103ca 0x1bfc296807680d3) (w 0x1a410b88270512 0x14407480eb0cae 0x1a4c4e780430a56 0x22ac43886fb03ca))) (q (q (w 0x2adc12240438002 0x2daa028c28d0512 0x1a61498239030e 0x1440348287011d) (w 0x9e4150844b00da 0x84c10b820d0382 0x112c036824480a3 0x1edc29687ba80d3)) (q (w 0x14b408e406b8f72 0x3400885c9108a 0x1dfa039c06b000e 0x67c095819709ee) (w 0x1040bf407782a2 0x294c2e4404189b6 0x5444ba407d82a2 0x2760f582388127))))) (q (q (q (q (w 0x38601980b5832a 0x14b403bc0770f9d 0x1df2094c2170002 0x4de3e68133865e) (w 0x427b804b0252 0x67c1278151016a 0x83410b821300e6 0x14cc29880288253)) (q (w 0x1dac36c87d30cda 0x14b403e40298892 0x12ac02083050052 0x65c095804b082a) (w 0x5ac07c80010252 0x24c070829301d2 0x67c1278151016a 0x85c109805100e6))) (q (q (w 0x2dda014c043041a 0x155c03c838f070e 0x1f642ca863101ca 0x1f2c21b84590c16) (w 0x1845aa87c50956 0x211408c812d03de 0x13dc0238415032e 0x1f543eb80ab03fa)) (q (w 0x1e0203ec0f90ce2 0x1f4403e8129865e 0x38405a80290d6a 0x67c12781510126) (w 0x85c106800100e6 0xa602180510426 0xc3c21587a107a5 0xfcc208801702fe)))) (q (q (q (w 0x6c40cf800100ee 0x4dc12781510472 0x30c49a84f10082 0x402580050012) (w 0xa4028821703fa 0x54404980e1016a 0x10c0cf829301d2 0x5e0218b5b049e)) (q (w 0x85c3dc8b730489 0x218405689968083 0x18c431988d511be 0x1ecc23984370aa6) (w 0x1edc3dd87950f62 0xc7400a40778f6a 0xa34428811d0b86 0x914003800d0022))) (q (q (w 0x7f400084ab00ee 0x84c106802900a2 0x5c27b8041082a 0x574258407d8086) (w 0x24e21f844f00ee 0x1c006804b16d5 0x40208093048a 0x106109820d03fa)) (q (w 0x5411c824115ad 0x17242db85c301fa 0x19fc0068011108a 0x1ee2049c117000e) (w 0x104278809300ee 0x8340fe800100fa 0x10c0288213042e 0x402020c0170052))))))) (q (q (q (q (q (q (w 0x112c003800d0022 0x1061a1804080ef 0x4020812d0929 0x5c03b82170086) (w 0x265a020c20d0426 0x1f6446a84570632 0x10dc23985530c62 0x1ee43db87bb0f62)) (q (w 0x24c3d987750f6a 0x10427a84f109ee 0x84c0288029002e 0x40fe820d042e) (w 0x6d433f40178086 0x3400880fa8053 0x67c4ed4041822e 0x1461ae854a8087))) (q (q (w 0x1f3203ec8350a2d 0x23a049c7d10a5a 0x2b61478197023e 0x231c070c185051d) (w 0x8bc0564137849a 0x2b608781a3051e 0x11cc28a88e709f9 0x5b42c64139886e)) (q (w 0x41998a98829f 0x21e413f8a2682b3 0x5b638280011532 0x8940e9c1a3051d) (w 0x8f401d80c283bb 0x9fc34f421d94a6 0xd9c4ad421f8e16 0x41978a988453)))) (q (q (q (w 0xda418f42458e0a 0x8ea124c6a10d56 0x2d4213fc0bf15c6 0x2d6c0b642a5872a) (w 0x564382416d90e2 0x25ca0acc16d0d06 0x5b6150829d054e 0xc9214ec0610a51)) (q (w 0x148c35842c9882a 0x922170c3350676 0xdc23883a71116 0x141c2b2812d0d3e) (w 0x23ec0d982bd0332 0x7040da86b10d76 0x22cc0ad84eb01f2 0x14ac02a86970002))) (q (q (w 0x1a8a0ccc56b02b2 0x24cc11f82e10182 0x6f40fb86a100ea 0x12e429587d90332) (w 0x108441985a90be6 0x1a6412380f902b2 0x1a5c00088b302b6 0x203c15e419980aa)) (q (w 0x1f6422d82b90d3e 0x159429585710c86 0xc8c35586b308e2 0x1a8408c812d0722) (w 0x15434b81bd03ea 0x4459869901f2 0x29a170c159071e 0x1aec0d981f101e2))))) (q (q (q (q (w 0x6641c782e1036a 0x15434b815902b6 0x91c35280c501f2 0x29e00088b30d32) (w 0x3c646688050b69 0x1fd20ccc6bb157d 0x22b421f42478002 0x8f412c802885c3)) (q (w 0x6d411b42f1847e 0x26ec25a42fd84aa 0x91c45943038966 0x22cc0008a5a848f) (w 0xc3e05b8236860f 0x5bc509431d84a2 0xc8e01181f8863f 0x7044ce802103ed))) (q (q (w 0x49401481f6864b 0x4ac2da43378042 0x6c01b85b48687 0x1c2421f8a73115a) (w 0x1c1c44584b105ba 0x13c402a869702ba 0xa410881f4868f 0x2c221a5c6a914aa)) (q (w 0x84435d434d8002 0x1abc23d850b0ac6 0xd3445984f5065e 0x169c02c823686af) (w 0x6740ba8b61037e 0xd9e0a884f7032e 0x6b4147437990f2 0x15434b8a55049a)))) (q (q (q (w 0xe8404843978002 0x8dc19980590d4a 0x1d84148816f013e 0x1a5c0fb8397049e) (w 0x50403f86af00aa 0x438981310ac6 0xe6e1a6869e872f 0xccc3528427113e)) (q (w 0xe5c014824f0522 0x118423181410262 0x15434b86a90e26 0x158c03f80010d5e) (w 0x1444482884c872f 0x280c1b980090d46 0xe841d486a10122 0x1864352885311aa))) (q (q (w 0x1aa425d84fd0666 0xe8e1c780750d62 0x1ab42468427060d 0x1ad21d1c09f0746) (w 0xb6424883a30b02 0x11c4357852b0aca 0xf441af86a28747 0xdf425984350d42)) (q (w 0x1d424684ed0962 0x92c33943a7871e 0x22ca125c19f0ede 0x15bc2c4824b09ea) (w 0x1a9443084270ada 0x12ec27e83330c36 0x13ec24883a70d5a 0x5e40a282d908e2)))))) (q (q (q (q (q (w 0x15434b8175047a 0x1aec459424b82de 0x92c35843a78002 0xd5c1b3869e8497) (w 0xa421abc0550d2e 0x12441ab88b30496 0x160435a83a70d5e 0x5141a5817502f2)) (q (w 0x1a5c0da81b1133a 0x159416c81f900aa 0x5e40df83a28497 0x7d40fc82910496) (w 0x93c10b828f133a 0x42c02a86971166 0xd5e01985b48497 0x7ec11f801b00b2))) (q (q (w 0x1a5c1bc824a8747 0x1a5a125c6af00aa 0x198a1d1c0550746 0x22ca1d5c111074e) (w 0x69458443bf959a 0x6943578b571166 0x235419e43c19166 0xda419ec4730936)) (q (w 0x7d21f5c6ad0976 0x51c08283f3837e 0x41623488b5150a 0x7d402d807b0b69) (w 0xadc42b43ff83f2 0x51c35988a1072a 0x14ac2218a550436 0x1a84291852911e2)))) (q (q (q (w 0x16d4045805d00b2 0x7044b6807500f6 0x56c0a8815d0e0a 0x7f402a86971166) (w 0x23a2202c0f90ca6 0x1acc03a86a1072a 0xadc1a585a70116 0x11bc08284710b6a)) (q (w 0x15434b8469150a 0x41607c865303fa 0x1ec2da805911e1 0x1aa452a802903f6) (w 0x1a5c382815102b6 0x1aba207c8b300aa 0x155c25c84730a0e 0x214c48f86310936))) (q (q (w 0x1a7a21dc6b30bbe 0x280c5b386a313ee 0x1a841ca843b06ea 0x52c2d3808b00ea) (w 0x3e432981fd0d5a 0x41435583690d62 0x5440ad819b0882 0x15434b815d0e0a)) (q (w 0x51c35984051166 0x1044180443d881e 0xcb435183350d4a 0x1c145b3896b06e2) (w 0x1a5c459815b02ba 0x1a921b8c69f00aa 0xe342098445865a 0x160447d4447866a))))) (q (q (q (q (w 0x126c2aa84b90a56 0x18a446f891f0c62 0x7c34f84470a32 0x66c0d8822f16c2) (w 0x16d403d812b1502 0x574356815b0296 0x7f445980550d2e 0x9fa223c7050d66)) (q (w 0xb7417286a3082e 0x1aba13fc0550d2e 0x155c47d847301da 0x7f402a86970aaa) (w 0x105e0ef86b301f2 0x144c07b852f0b61 0xca207bc0550a32 0xb7413f869f0836))) (q (q (w 0x235422e849f056e 0x76c20b86310fb2 0x46408f818f14aa 0x52c22381bf087a) (w 0x1a5c0ae86ad02a2 0x9fe38288b300aa 0x1c1413f882d0d55 0x1a5c0ae850f0882)) (q (w 0x1fb213fc8b300aa 0x18c408c812d0fb2 0x11c40a38557081e 0x1acc0fe88b30e0a) (w 0x110c0ef85208893 0x101408f812d14aa 0x5440ae87050382 0x101602a86971166)))) (q (q (q (w 0x2954108844904fd 0x1aac1b48151023e 0x1a5c0ae8705025a 0x9fe28788b300aa) (w 0x180c17188fd01ed 0xd2422e8a7f0d46 0xe2c1c382b7066a 0xe3c1cc86a50826)) (q (w 0x8441b486b304fe 0x2954355804d039a 0x47c09681ef0b6a 0x1a9c34d81190256) (w 0x5440a5869904e2 0x1a5c0ae86ad02b6 0x3e432988b300aa 0xe2a026c7050a1e))) (q (q (w 0x7c1c783990c2a 0x10f42da844700f6 0xda407c86530d66 0x11040cd81050d56) (w 0x1c140a8815b009a 0x22cc02a869702ba 0x86c1a540f78a1e 0x1c1402680f7039b)) (q (w 0x15434b88b302a2 0x1540e68696809b 0x7ec11a837081ef 0x16d45b0843b00f6) (w 0x103c21e8395028e 0x1aac1b480f70d66 0x52c382819b020a 0x7f4356815b02a2)))))))) (q (q (q (q (w 0x143c22080f90ca6 0x22cc02a869702ba 0x1aba082c04d0d42 0x126c23984b91606) (w 0x18c43ec88d508b2 0x1acc1ca8449082e 0x2954355821106d2 0x46408f812d03d6)) (q (w 0x5440a58705020a 0x15434b815d0d5a 0x143c07c86531166 0x22ca026c04d0d42) (w 0x2852082c21315d6 0xf7421286a50732 0xa4c2df852b0b06 0xda42c48ac702f2))) (q (q (w 0x125435584731592 0x3e432981fd0882 0x85c35980010d5e 0x7ac0d8880b0d62) (w 0x83452a824f0472 0x154a0e6c0550d2e 0x12e426788fb103e 0x114c239843f0962)) (q (w 0x1a92138c6b10d66 0xe541cc86a110fa 0x9c4355427f8ca6 0x237c28a8435092a) (w 0x23ec13f85550c62 0x6c40f581cd155a 0x1abc07c81fd0472 0x1ac410b86b30002)))) (q (q (w 0x83452a824f1016 0x16ba0e6c0550d2e 0xf3c35183e305c6 0x173411d8435066a) (w 0x163c0e089a30a46 0x23ec29885330d62 0x1a6c2c488290d6a 0x5ac35986a70d1e)) (q (w 0x1a5c0ab86ad0296 0x155450d852b00aa 0x4357865303fa 0x15434b824f04fe) (w 0x9c607c82170d66 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1974465),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(11,76170628539852352141058094),(20,8412557571359201657000),(32,8412526040113757872262),(33,869297544769167533),(38,71938170650057439926181918),(40,1135041812513841332),(41,121508115734677),(42,59),(43,9187564022332975931565),(49,5111781311527983547725648088236062),(50,596759037143114858534882631848),(51,202861975912470),(52,68613661539609205741576364),(53,1135043461781430389),(54,16040878255),(55,846779545692528779),(57,76171477310752275358351477),(59,124806650757288),(61,1071953480082710663),(62,1715935237420761138),(63,1121530462130938039),(64,1008927823371657368),(66,95667310641286),(71,589328374592853540312551121064),(73,9298249016208954138736),(74,8781708650907428405454),(78,6936818046562217574567),(83,596754804426781467364139712541),(84,73450729886136926427553966),(86,589317796270548463225799041193),(88,20280677075272578413384448996602813945916785139734),(90,465521978879489530049099808910),(92,846779546229465235),(100,8781627543777904312454),(101,1062978716488294539),(104,927821796849270862),(107,8154433764214355263641),(108,7084346957657122021440),(109,71032730812578761746538634),(112,7121289990348647784615),(118,42041784871398479021154815372195725342),(120,56524071293057988377526302),(121,14462490573459618586630),(123,9187311815255278272542),(124,1515673),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,124804368777350),(129,76473708765689468830515373),(130,1071958428422062249),(131,873793445264703622),(132,69520355895311878990446726),(139,107214464712872),(142,8929034874177625145458),(144,70729281732942006387622062),(148,138552290541681),(151,299616249703458678613349752861),(153,133054732320881),(154,16175161566),(155,58337570707452373950128295),(156,299616552599090953863553671218),(166,13355929156955920621615),(167,2028392006581302911773276692037642),(169,98967724851368),(172,182),(175,1071953480082833547),(177,1080992019110232231),(178,1053937981860438154),(179,1053944578930204810),(180,8633945522390900760714),(182,9298240007917838819515),(187,2535588437306359771240771785031718),(201,8191183131675536310415),(204,8892141387677526925342),(217,1085464278964977830),(221,1085473625686335657),(222,968375087236792473),(225,299612925378793142669138927638),(226,1099011912359174291),(227,3514715),(228,1089971177462849682),(229,599232499111751435999570624679),(230,71938207543549435569307678),(232,1067456478330634413),(233,869298094524981417),(238,1121502422705234089),(242,16912859260),(244,1013422079767593006),(255,6420192083717357494302),(256,37783396497493886268317721),(270,8043694750228364476572),(271,13825917006),(275,623994928667413969166757707983),(276,41875732793879927379801613684080050376),(289,8080372030950865346590),(290,1491023),(291,11677736990),(292,886438216774531133957932179486),(293,616567892894602463990108176414),(311,5111781311830583937523975525310631),(312,931002847750149516159912075294),(315,837769598330044584),(316,76171477315281164759933111),(317,5111781311830583955540573393682601),(319,1071940282318790686),(331,125908511481958),(332,125903880405126),(333,977398780709625990),(334,1094498966211616915),(337,1085473625619234989),(338,299615645461887275585989976086),(345,9335052420825128337562),(350,932347939015483531),(351,9187568539678377894089),(353,73148535482366097423524041),(356,1071980420265492622),(358,963883583378350214),(359,569519521424225365398324953222),(360,1080987069697081390),(361,1035945575865442438),(367,9187505493132019597506),(368,8929246549407895470222),(371,104576031414278396255133725),(373,247615211787421711076870864906),(374,599230989282818150649661350093),(375,8191340772507713495179),(376,68915671624569631903293594),(378,188571546370118),(379,4464634536726975152184),(382,6899906541816393212058),(383,981897982156300426),(384,70730351788228314701971594),(385,1090000867967975594),(387,15033810974),(391,6936818042713054355603),(393,1058448728514674830),(398,7121285483450149871763),(399,1080961229026320551),(400,113813011087502),(401,896317493198766215),(402,1094477526137757831),(411,68915671629080378624761991),(414,36574175493950781434642474),(416,2170475350252355925755882562535503),(417,6752296552731505672222),(418,9298276039463033012434),(419,71031181128433539816243230),(421,75262532177547534582202398),(422,12952657950),(423,981902380739747986),(424,1089988771796639890),(425,1089990970819895442),(427,698138216188919838),(431,34760233285634986286137366),(435,62568811071595577850773534),(436,1089999759597133854),(437,1071984816164249742),(444,56524034363539945300041758),(448,123706736386201),(452,589330189051624733917454647434),(459,616567891160387844679736287262),(461,13826007070),(462,9187505488733838868674),(465,6752310065180997443614),(467,132503232192542),(469,1076457629466075166),(470,9187505488733100589209),(477,41210976767120716790848391944898527378),(479,16040591390),(480,105564995919902),(501,599233705786802524969515696158),(503,307039356319764441765379588124),(504,76473745654660273062395950),(505,842274297670320275),(509,9335079443522806939842),(511,589315076039844344524541345822),(512,8855306451275415355552),(513,626471413208890032879679529138),(514,73451025056560653203234846),(516,9335079443521531822237),(523,511825890622937902013159709788298550116382),(537,12765709898993713258522),(540,6494042137350181363742),(543,16242229475),(544,16242262243),(545,15705358563),(546,15033032734),(563,614090803816416130059611087046),(571,4908922547125590342974219367334092),(572,552179897212756986745675104394),(582,15772475614),(583,1117024664621465768),(584,1080992019110232232),(586,74962256325246109491724454),(592,76473561164708137047490754),(595,1067476821644869837),(597,15772401871),(599,129207314800838),(609,1085473625619144864),(610,15772426447),(621,1135039063399416012),(622,1135039063399415980),(623,1080994218401956012),(642,557140422082090715004756181126),(653,136904298954967),(654,15772401839),(659,981870491076845706),(668,1139540462862344379),(669,73450877460088965743984778),(670,1139544311555596466),(671,131956429144110),(675,1135043461982863540),(676,1117027414004367540),(677,1135041812513849524),(678,869298094457921712),(685,9187582063123052830896),(688,76171514204269013838307544),(692,1139544858761240749),(698,1715922041670615066),(709,247613398103490317664657686534),(711,15089887040847405711394),(713,3481969),(714,3547423),(715,1562817797422809148),(716,3547417),(720,188568324751382),(721,133602609111123),(722,14499591230488700059682),(723,842273746773524627),(724,4612208489316382900253),(725,8781582527024694870155),(726,58337607596431973335433262),(729,8412584591307564245127),(730,80273610948638),(731,1035908187906162790),(732,1089951383434608754),(733,1076465875802390574),(734,309519165923766794971609792538),(735,36574286205938771480215602),(736,3547457),(737,1080944184179867760),(739,702641815480746012),(741,37783101309053012338475037),(742,1837523629186318402),(743,76473745654669069155442734),(744,27808651554922487624187926),(747,190770569625670),(748,614090803816416130059610947782),(750,34760196396652087829258262),(752,106115221553213),(754,12765709898993713274909),(755,190767348006934),(758,1035943925054292115),(759,114852565094406983399596124),(764,3514721),(767,1040450275608510671),(768,1612380482799722594),(771,136355885244595),(774,1860046026913366058),(775,3416427),(777,134702725243050),(779,199563441029142),(786,1616856045618741298),(787,3449203),(795,101167352135815),(799,68916962941701234212872367),(803,127008023109834),(808,1103514963975757970),(810,684627416971264024),(815,106115020226720),(816,1117015867252736089),(826,3039579),(831,1026919683100868776),(832,1135030266030686301),(846,1873554626503786534),(860,1117027414004408500),(861,1085466478122491934),(864,837749804301860922),(866,864771402066083904),(867,133605831123122),(868,1089988771796639923),(869,963869287847886934),(870,981864992377716826),(871,1008886590141939808),(873,869298094457725081),(874,65893393987040003142942866),(875,16175128798),(877,65893393987040002136227978),(878,1053958323832209555),(879,1135006073687965820),(881,1040453571391135790),(882,31133086873890274500886550),(897,133055739748507),(898,1573046),(900,4929214849670090117569979613790238),(905,9187577558973266985127),(906,819754099772031030),(907,5111783787408652626005323712725159),(942,8265123215508995563547),(943,3121499),(944,9187347846252058771629),(946,15503966415),(947,309517351944682982885281710102),(959,136353267253361),(962,16980418748),(974,8929205985121787617370),(1004,3383655),(1005,9150621011627119288416),(1006,95668988403846),(1007,3449209),(1008,3088753),(1009,9335174029561080512725),(1010,1139516821147631786),(1011,569519823323580325634753282182),(1013,13872496542763753201752),(1015,36573843430029008950460454),(1016,37782879876059934434238486),(1017,131956832206950),(1018,16106922014),(1019,3481959),(1020,69519986937908557633470598),(1021,999917328870326343),(1023,69823878667341090608521391),(1025,136355549806712),(1026,828762948495417479),(1027,62568368273160669619503134),(1028,13208413754460270772294),(1029,1094478076094898346),(1030,1071978770997559367),(1031,9039990064794825138206),(1032,131953878376506),(1033,131956429242426),(1034,131954281029696),(1036,9335151511563211866284),(1038,134702725243019),(1040,4464621031976212299832),(1041,37783396483988588098945080),(1043,7121276478999942758446),(1046,8781695141208057634991),(1047,851266649557827642),(1048,999917328870269063),(1049,4612172460519363936285),(1051,1121520015226888345),(1052,1085473625417785504),(1054,58639839069350577686372486),(1055,71939498793112749145948328),(1056,3383643),(1057,3579078226249221644314),(1058,1134987379708313724),(1059,9335079445721964413122),(1060,1139531664957218976),(1061,1076465869292830766),(1063,3449175),(1064,9298028306845622304814),(1065,3383639),(1070,1139516820342284448),(1072,3416445),(1073,9187573042176412975271),(1074,64684652643872754857623598),(1075,69823694177381255864508555),(1076,1080987620593745966),(1079,837768498281513018),(1080,1491118),(1081,8228094636420488282251),(1082,1661896989761962044),(1083,810743601982406702),(1084,13825351710),(1085,1139547611231617208),(1087,869297544769192109),(1088,133606032556210),(1089,103366643826827),(1090,67706745750898610778406958),(1091,8781708627814328426662),(1092,122060220686486),(1093,1062978718233223343),(1094,14899863727),(1096,1139547611231699122),(1097,8191345281055680061597),(1098,15973753039),(1099,3416411),(1100,34759975017706604842237978),(1101,34760011924706101771681818),(1102,31435871735624143372337174),(1104,1044962120432017583),(1105,1035945575462789254),(1106,616567892451844588970341572791),(1107,1860035030454779926),(1108,12483674158),(1109,1523886),(1110,1040432130981970062),(1111,104576695564619044209549341),(1112,284758853980834210783664201807),(1113,1573038),(1114,130857387450534),(1115,13208413754460270542886),(1116,783706608773414958),(1117,72241435275770306198257839),(1118,202325776801900),(1119,1035923583082487942),(1121,8781519474430888452238),(1122,846779546565255338),(1123,869297544702107818),(1124,16711983288),(1125,842274297670189203),(1126,842274297670213779),(1129,1071985917487980717),(1130,3383659),(1131,3088747),(1132,1067475718978773158),(1134,8265127736155416256664),(1135,3383667),(1138,846779546565034131),(1141,131955757424726),(1143,999912928475013255),(1144,102816753819802),(1145,1697925786780926012),(1146,8633918497494601515146),(1147,13872496542212319518776),(1148,1657391190910009447),(1149,1135043453391888414),(1151,299616552599090951114170499154),(1152,41875712484219018030674546376369963038),(1153,1860050425496748082),(1155,616567287988934789903635005634),(1156,12765628834750780792858),(1157,14020088512500852293692),(1158,14020088509751603503133),(1159,1071985919098314891),(1160,1071985919098216587),(1161,16107815009),(1162,126457662546022),(1163,1080992019110232241),(1165,139102986403957),(1166,1139531114798727325),(1167,3481963),(1168,1071960626908471438),(1169,932341341543014542),(1170,1139516821147566234),(1172,9150688575525389566132),(1173,122060489121946),(1174,1139544860908855483),(1175,14020088508102268911676),(1177,3579082729849721864214),(1178,71938244396500788295458962),(1179,309521584070549424159477661725),(1180,131954280882240),(1181,1040449725315760270),(1182,846779545692643467),(1183,68917073748282960992862402),(1185,8302034753245739712664),(1186,8412710712439907877058),(1187,8818512056613516525702),(1188,1076465875802513472),(1189,74962293218737005958824136),(1190,8412728726839155589314),(1193,9150449853405299318936),(1195,1562812850090164274),(1196,1697914241036337190),(1197,5111783787408652626005325860470984),(1198,7084382989751668965434),(1199,132507124932784),(1200,9002983991055238496320),(1201,71939277531271850311139392),(1202,75264635363109006095352008),(1203,1121515066820534441),(1204,202326045237352),(1205,103367400792108542938767439),(1206,1094477526070509718),(1208,1094477526070542490),(1210,869297544030929050),(1212,1058449279075852442),(1213,1058452027854921882),(1214,131953072922670),(1215,131955221184558),(1218,1139544861244612796),(1219,136905573990569),(1221,1094498968359362743),(1223,36574175471427834488602680),(1224,70730351792736862400528588),(1225,579423041886100374585972310154),(1226,1053963822531436699),(1227,13356005721448725102666),(1229,869298094524833945),(1230,1094477526137757862),(1232,1121502422705299632),(1233,1099011914909311159),(1234,869295345343209638),(1235,136905573728345),(1237,35063091988392191936053318),(1238,76171514204260216671240372),(1239,16980091054),(1240,1139547610493149365),(1241,1139539913106481325),(1242,9335174030107950284830),(1243,8966176068551893532811),(1246,1035925232752582790),(1247,1085473625686343849),(1248,842273747780214938),(1249,576949579732942313738684973250),(1251,1121523865061089449),(1252,1121523315305275561),(1253,3514711),(1255,123709353738286),(1256,67103352950434546278785162),(1258,9298276039463032750258),(1259,1067475172176052429),(1260,1094478076094898330),(1261,869297544769175725),(1262,616567892894588977933727752392),(1263,8486331036855090659496),(1264,113261375529006),(1265,8781695141208057634985),(1267,136904768422005),(1268,1044962122311327951),(1270,1139544861915447469),(1271,1121502422705299616),(1273,1094477525197996179),(1274,76170591776981236353024093),(1277,1139516821147680944),(1278,3039575),(1279,1080994218402029740),(1281,12618090910408166268950),(1282,12618090910408166268998),(1283,34760196392146838866862106),(1284,101167352037427),(1285,1135041812513890484),(1286,76171514204269013099806900),(1287,131953543487662),(1289,1080961229026328743),(1292,72846562133239790954676270),(1294,116009685147786),(1297,846779546028163211),(1298,1013428126947156118),(1302,15369764977),(1303,1058448728716075162),(1305,134706416558269),(1307,3579078226249758515226),(1308,133605831155925),(1310,8892402596458196713614),(1312,71938244450550581296488618),(1313,70424393500982588605923350),(1315,34760417753075723381891146),(1316,71939757254718455763255434),(1317,869295895300276381),(1319,15532703509397612847192),(1321,103366643761299),(1322,98967590600734),(1324,15033311262),(1327,132506990272685),(1328,9298023808193931911324),(1329,6899906535768877908119),(1330,873796744135131270),(1331,69521425950599287017750671),(1332,69521425950599287017750662),(1334,1094498968963571890),(1335,4464634536726974890009),(1336,16175055023),(1337,1040432681274695830),(1338,39549157744366023161490262293113553030),(1339,1040455773166624934),(1340,15369437304),(1341,1049460773398061206),(1342,2974055),(1344,968374537145409671),(1345,623994324130717185555184304282),(1347,1080944184179867745),(1348,4908892835657731691631724427624587),(1349,999919527356743773),(1350,1080994218401956017),(1351,13651113095330943262770),(1352,76171182144862937689718954),(1353,131955221282874),(1357,123152886259742),(1358,131956429406238),(1359,131956429291584),(1361,113257281757214),(1362,1139516820879220912),(1363,56219478263038699408637976),(1364,864790096045736000),(1365,564559297937638673671957897362),(1366,9335169527061300076717),(1368,36574249231379233229168666),(1370,131956428365854),(1373,34760196396652087829258266),(1374,589316285113255926692261986334),(1376,4827778044664619290737872855204008),(1377,52896629584771718423461918),(1378,623996741945458426917663637672),(1379,9335169527061367193780),(1380,343045836670818756239423834386959838937118),(1381,16107814942),(1383,113262583488576),(1384,72844938756707061037490322),(1385,58035339234529919429312576),(1388,113262583357504),(1390,123159128309824),(1391,287236849347498364010905354266),(1392,102816283992218),(1394,8486466149785069477952),(1395,102816753819818),(1396,8191327261708562120734),(1397,1071958427885191337),(1398,76473561178222231981219978),(1399,16108003425),(1400,136355549659256),(1402,139104395583661),(1403,833262149740863630),(1405,58639654561363699512197254),(1406,74961998034795331998515350),(1407,15503966383),(1408,132506722099376),(1409,132506990280879),(1410,828762947891355783),(1412,16106774558),(1413,1058473471284658342),(1414,846779545893945483),(1418,1139547611231781052),(1420,3394610780564324139034),(1421,73450545576336471551918258),(1422,869297544769216672),(1424,16308920494),(1425,1089999768119959582),(1426,1121502422369714342),(1427,1076488417939357864),(1429,9150422813659485626426),(1432,1121502421899878560),(1433,75264635363083714307678375),(1435,564567760418393992673713578144),(1436,1121523865061171383),(1437,869295345141883040),(1438,7932924193449306013726),(1440,1094503367748239538),(1441,1670904189016703036),(1442,64685316699636716562219159),(1443,1139516820946280621),(1444,591788233895120311053086605338),(1446,8929061902373466046630),(1447,71938244396500787288752267),(1448,299615645461891783585207615510),(1449,963853893275631759),(1452,8191345276104118845470),(1453,15101190319),(1454,122609438769182),(1456,932341339932188702),(1458,9187523484988258820246),(1460,9002839832431151603742),(1461,71939498851661743459262606),(1462,69521647212432485109850214),(1463,69520060747404500412448832),(1464,1116991675178483832),(1465,7121276479000144109688),(1466,12765628834200420999194),(1467,9298249001915302977622),(1468,13355924648408021327914),(1469,9039904513996642492566),(1471,130856983937054)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1319549 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dc35183e50ce5 0x4c411d85b5017e 0x17bc355849503d6 0x10d413c86b106d2) (w 0x1abc35a84bb0936 0x5540a586b30002 0x1a5c12781570d5a 0x18c446a821700aa)) (q (w 0x734138863310c2 0x1a921a4c20d14aa 0xf7421283718842 0x162414983490a72) (w 0x9fc138863b0bf2 0x3e40e6816f02e6 0x295412782170d66 0x73602a8697041a))) (q (q (w 0x7ec294846509f1 0x4c02c86dd1636 0x29bc35283f50186 0x14ac0e0853b019e) (w 0x2bb41498539158e 0x5440b7815502e6 0x407c865303fa 0x93c10b86b3041a)) (q (w 0x9c62c380550d2e 0xd2630387030b05 0xe3444482d51289 0xc8443c43cf870e) (w 0x30c44d8033056e 0x435789850d46 0x33c05586b114a6 0x1acc32986a1072a)))) (q (q (q (w 0x13644ba8349079e 0x1aa42c3823903da 0x2b1c0bc82930b06 0x83452a824f1016) (w 0x85c0e680550d2e 0xb1423543e381f2 0x11cc00486ab056a 0xfe42ab85b508e2)) (q (w 0x17dc35187df0182 0xf8c35284211562 0x26541e786a1072a 0x194c0fe86a90b06) (w 0x1acc00086af01f2 0x11043588a530b0e 0x13640f681eb0156 0x25d411c8349158e))) (q (q (w 0x93c0e682711016 0x15434b820d14aa 0x10ac35242c5842e 0x14ac2bb86b914de) (w 0x9c44058ac7058a 0x1acc07c865303fa 0x83452a824f042e 0x7342c380550d2e)) (q (w 0x55c4058aac84e3 0x13cc4c842c5849e 0xcec1b486a30d56 0x18c446f85170a2a) (w 0xe1c35083950aaa 0x1ae40d881ed0692 0x202c4ba82390d62 0x160c26c81730a56))))) (q (q (q (q (w 0xb1413883dd0a72 0x1acc07c865303fa 0x83452a824f042e 0x7342c380550d2e) (w 0x1aac279839a84e3 0x1abc0fe84411592 0x1a5c127880b0002 0xe6a1f1c21700aa)) (q (w 0xf8e1f1839b89de 0x1aac1fcc4f310f1 0x10d413c8369081f 0x186447c840e8877) (w 0x1abc25d849b11aa 0x55c356843b0002 0x9c435a83e30296 0x1abc3598a55039a))) (q (q (w 0x1a5c0008217041a 0x90411c41cd80aa 0x190c28a856f0362 0x126c30888d50c4e) (w 0xe8c0ca4271886e 0x30421986a28747 0x21041d1812b0b6a 0x1842b786730c86)) (q (w 0x9640ba80ab066a 0x202c4b8898b0482 0x1b402a86970382 0x1abc27886ad0976) (w 0x13ac58443e389d6 0x10ee1f285bc8867 0x1a8a1dfc1cd077d 0xcc21d85b5017e)))) (q (q (q (w 0x8fc02a86970156 0x1a5c12c86730482 0x2fc11f443d80aa 0x1a7c5b085cb0d46) (w 0x22cc0a88699087a 0x15434b82590ce6 0xb74384843e887b 0x4b40be88d30962)) (q (w 0x1a5c0a88175032e 0x2864357444780aa 0x7ac22386ad087a 0x5d44908197003a) (w 0x1a5c0ed8a5502a2 0x9cc45981fd00aa 0x10f61df81cd0d32 0xe9c0f583790d5d))) (q (q (w 0x4440a88abd0472 0x73445980550d2e 0x1a8a223c43d077e 0x214c1428a030486) (w 0x155431e86310b82 0x16d454086a1072a 0x6140fd807500b2 0x9e4358804d11f6)) (q (w 0x3e432981fd0886 0x56c359856b0d32 0x22cc02a869702ba 0x18c419a88a68487) (w 0x11042ab85230893 0x2284237839508e2 0x16d454080230d42 0x4b40fd807500b2)))))) (q (q (q (q (q (w 0x8ec0ad815d0486 0x7f402a86970472 0x1acc45980f90ca6 0x116e1ca8a028487) (w 0x295410881df0485 0xefc21e84470052 0x73402a86970d52 0x101402686b08487)) (q (w 0x7ec0c28191009b 0x1a5c0e688b30472 0xe9c56543bf80aa 0xa41b381b5157a) (w 0x15434b88b30d52 0x10f612d8a54880b 0x10cc202444783b6 0x7ac01483670d3e))) (q (q (w 0x111c0e688b30d52 0x15434b82430d6a 0x3b4281858086cf 0xfba076c0550d2e) (w 0x108418480c706aa 0xa1404d8a0306e6 0x17042cc88530bf2 0x105c31e86310c76)) (q (w 0x110423786ab091e 0x7f4353869b0d62 0x100c35286b3072a 0x1ad42238a5503be) (w 0x3e432980550d2e 0xcd452188a0818f 0x31c29e85230886 0x1a840cd839501da)))) (q (q (q (w 0x6c01186b315da 0x16d407b81df1502 0x16403a81ef14aa 0xefc0a8815b02ba) (w 0x111c1b382390476 0x1a6445982430d6a 0x7f402a8697039a 0x65a063c0f90ca6)) (q (w 0x22cc0a1813f009a 0x1a82026c0c70426 0x16d454080ed854a 0x8ec0fd805900ea) (w 0x194c0fe80550d2e 0x86c359813f01f2 0x13d435584eb0d5e 0x22cc02684f70d3e))) (q (q (w 0x16fa07bc0c70426 0x1ac41b48aed0a56 0x3dc0d881c11202 0x7f402a869702b6) (w 0x13d4355847309e2 0x13ac357821b0d66 0x31c10988b3009a 0x16fc188891a81ef)) (q (w 0x1ac41b481b109be 0x2b244058239158e 0x7f402a869701ee 0x1b4278810b021a) (w 0x1acc27a86ab08e6 0x13427586af0436 0x3de06382131166 0x299c54e83b90855))))) (q (q (q (q (w 0xabc18683d706a6 0x73626f857d0556 0x90e1ca82b9131d 0xd6c1a983f51535) (w 0x15fc12186a114ce 0xda42df852b039a 0x6fc0f682310d62 0xe8c0ca81b10382)) (q (w 0x7f402a86971592 0x4fc08580f90ca6 0x1b427885870286 0x1aac23984f70d3e) (w 0x1abc10d86b309ea 0x84c459804d09d6 0x2cf20e6c0f7018e 0x7ec03a80ed1502))) (q (q (w 0x3dc0e6815b045e 0x13dc35786ab0d3e 0x1acc02684eb09ea 0x4fc109821b1166) (w 0x7f402a8697018e 0x1360ac80f90ca6 0x1522063c4070185 0x3b640c8ac713fe)) (q (w 0x16d207bc3cd0439 0x15920e6c009001e 0x2ba2152c54106c2 0xf0c21082b706de) (w 0x1fdc0e385f908ae 0xda428a86290c56 0x11ec3fa43098d62 0x1a7a1aac04d0ace)))) (q (q (q (w 0x115c1e287e70632 0x18ac3fb81c70612 0x1aac1b485150c52 0x1ac42b3847106aa) (w 0x1340d881591016 0x1452184c0550d2e 0x1a7c46f86471646 0xcec17285f30d42)) (q (w 0xe3c51b88430842 0x14ac18186ad0612 0xc4400180330b02 0x19cc07b86a30186) (w 0x1aa420483fb056a 0x2ac11c81b10d62 0x1c0c1ee8a53039a 0x15434b823d1016))) (q (q (w 0xc260268159054a 0xc0c2f983691205 0x8f406280f70842 0x6c40ac880b0d62) (w 0xf7402a86970472 0xff455d86a2818b 0x14ac2bb80c50ce6 0xb641d285630d42)) (q (w 0x202c358804d071e 0x1a5c11e80ab02b2 0xc6618483dd00aa 0xa44459812b06f1) (w 0x1a5c05d80cf0b6a 0xd560ac804d00aa 0xe4c32980870149 0xf242da83850d42))))))) (q (q (q (q (q (q (w 0x19cc20680c50182 0x15dc357802906aa 0x121424582d70a56 0x1aac18c85670aca) (w 0x202c3818a530d52 0x8f411c81b500a6 0x56415280550d2e 0xc24155841f009a)) (q (w 0x22cc040829080a7 0x159c16a83b51142 0x107c18480530902 0x1a5c11e8159009a) (w 0xb9456f405380aa 0xc0c34f86ad06d2 0x14ac2bb86ab0642 0x159c2b2848105ae))) (q (q (w 0x87406183af0066 0xfd442384070d46 0x1aa41ee80530d4a 0x56440586b1009a) (w 0x8f405582390362 0x15434b8a53039a 0x1d8452088b280a7 0x10ac014858702f2)) (q (w 0x2062c282390916 0x51443989fb1165 0x104401481630186 0xad425384d909a6) (w 0x294c11e82390102 0x159c2c185410b0a 0x24d427b8aa2814b 0x5144fd80c59166)))) (q (q (q (w 0x136426980290d5e 0x13402a86970d52 0x3120b1c1cd02b2 0x1abc01481790ec2) (w 0x58c15a84850916 0x1aa42b380a50d4a 0x8e40ac823d009a 0x160c2a08a53039a)) (q (w 0x15434b80530b0a 0x5e425b84de814b 0x1624520880f07a2 0x13434c88b31176) (w 0x1a5c52981cd047a 0x3bc14840c580aa 0x194450386a3018a 0xaac1d283b50d42))) (q (q (w 0x56440586b114a6 0x16142c1823d0156 0x13420f838f00a6 0x31602a86970ce6) (w 0xcac1f083e705d5 0x126424d8421005a 0x18a4315891f0bf2 0x1abc35683690a2a)) (q (w 0xad418284d3099a 0x1a9c34d86a9018a 0x73411c81b10d62 0x160c2a0852b14a6) (w 0x1aac02985850972 0x1a5c0ac880b087e 0x2941c7867300aa 0x1a7c4518320818b))))) (q (q (q (q (w 0x30c45880030066 0x1a8448386ad0d46 0xe841d7830d099a 0xe3c06286a505be) (w 0x1ac411e86a9014a 0x294c0e681591016 0x1a5c02985850972 0xdda052c6ab00aa)) (q (w 0x272c19d869f0572 0x8c31586a10642 0x145403a801b011a 0x133419b836903f2) (w 0x1a5c354830d09b2 0x1ac40ac804d00aa 0x7600e8b04818b 0x2ad20b1c2c10641))) (q (q (w 0xad42b384850102 0x8f405d85b5018a 0x1aac052891d0d46 0x8e40d885850a56) (w 0x294c0e686a91016 0x1a5c02985830a82 0x206026815900aa 0xcec4b589fd0a2d)) (q (w 0x2041c7839d0d42 0x3140e686b10d52 0x294c11e80bb0b6a 0x1aac052891d0d46) (w 0x14c2c285830a56 0x1a5c40582390362 0xf1a040c15900aa 0x1a8416e833b12ae)))) (q (q (q (w 0x20434f82bf02c6 0x16d406282b5003a 0x29448e80bb0d46 0x1ac402686a90d56) (w 0x8e40d881591016 0x294c0e6823d0156 0x160c2a0852b0b0a 0x20602a869700a6)) (q (w 0x16d400e82cb0641 0xb741f086730176 0x18ac0e383c70786 0x1a84351833b0a2e) (w 0x105420d84190d4a 0x15434b84f30b12 0x2960558159009a 0xb5435288a1048d))) (q (q (w 0xad4240856705be 0x3160ac804d0d52 0x11ac011837f0599 0x120c4e4812703f2) (w 0x136426680290882 0x20405280c50556 0x160c2c2852b0a82 0x1ac40d881cd00a6)) (q (w 0x202c11c823d14a6 0x1a5c0ac804d0d52 0xdf414d405380aa 0x2d8400d858908da) (w 0x22b427a84831392 0x47c0fa81f900b6 0x95c12d8a55135e 0x56402a869700a6)))))) (q (q (q (q (q (w 0xbc18a4081809a 0x65400d85b5006e 0x5142bc857b056a 0x159c2b287e30916) (w 0x16c0e689b50d52 0x26bc08f81f503f2 0x14c12b825b14aa 0x1340ac80550d2e)) (q (w 0x51421c402f8102 0x26bc08f89b50d5e 0x14c12b825b14aa 0x2960ac80550d2e) (w 0x3161d083b30121 0x26d435783330d4a 0x47c0fa81f900b6 0x95c12d8a55135e))) (q (q (w 0x13401780550d2e 0x2d620b1c05302b2 0x19442c3836906be 0x2340ce83130d42) (w 0x1a5c4ce86b1003a 0x7e402d807500aa 0x1340ac81f50362 0x2942b1857b02c6)) (q (w 0x204355802f071e 0x295408f81f50462 0x14c12b825b135e 0x56402680550d2e) (w 0x7d40da8a0c805f 0x13402a8697133a 0x282a029c02f02b2 0x2440fb8b650382)))) (q (q (q (w 0xc1c1d083b30103 0x13402a86970ac6 0x158a052c02f02b2 0x2061d083b30102) (w 0x58e0e081b50a95 0x91e11f80331241 0x282c52a880b07c6 0xd8c0b1852b0d6a)) (q (w 0x15434b8159005e 0x47c2da85630c26 0x1340ac8053014a 0x672029c0550d2e) (w 0xcdc0fa40a58256 0xd8c50581630222 0x1aa402983250ac6 0x56402680550d2e))) (q (q (w 0x44594053805e 0xa9609581310e26 0xd7c34f84ef06d1 0x16241ea86a3065e) (w 0xd441db8429084e 0x1abc35086b1071e 0xc1a160c8b30002 0x2cc411882c10752)) (q (w 0x120c0a286ab051e 0x22cc000824b14aa 0x23403a832505b2 0x6d40d881f9010e) (w 0x1342ac82a503ea 0x92e02a869702b2 0x22b40ca83a7122d 0xa940fa81b50496))))) (q (q (q (q (w 0x13402a8697003a 0x14c16c855902b2 0xa9635d81b28497 0x201c34f82c19612) (w 0x1340fa81b50496 0xb2e02a869702b2 0x7e416580c5060d 0xb2e1258159009a)) (q (w 0x56402683971165 0xb3602982cb0ab2 0x111416f84d70a11 0xa435d82bd0d3e) (w 0x1a5c35481f7036a 0x7340ac804d00aa 0x2ec17e42d589d6 0xfa405380c885af))) (q (q (w 0x1a940cc82d70ce6 0xbc35a80550d2e 0x13459982d509d6 0x16d40a082cd0ab2) (w 0xb2c0ac80530496 0xb3459982d5018a 0x92c2da82cb0282 0x56402680530ab2)) (q (w 0x1a5c50c823680a7 0x7c415240a780aa 0x295435d8ad1014e 0x5642758181039a) (w 0x1543098696814f 0x32602680530aca 0xda40ccc62508b1 0x7dc0d881c10d62)))) (q (q (q (w 0xa9405383470232 0x15434b80c914aa 0x1aac2b2852b08e2 0x134029856708f6) (w 0x7405240a782b2 0xd2c1d5819c8193 0x1a5c00e812b032a 0x92e0ac804d00aa)) (q (w 0xab452a83e30a95 0x1594248852b0c26 0x15434b84f50ace 0xbc35a8159009a) (w 0x91e12382388597 0x219c166c17502bd 0x58c1568491025a 0x21e216ac589048e))) (q (q (w 0xbae45682df96c2 0xbc02a82d50d2d 0x29c165824b0b6a 0x14c2b3815900a6) (w 0x1340298565009a 0x184c0268564814f 0x15434b80a714aa 0xb7c0ce40a780a6)) (q (w 0x56408f82a50d5e 0x922125c0a7021a 0x14544e186290fee 0x14ac2a5836906ba) (w 0x1594355869f08e2 0x13d427b84f10ace 0x1ac40d8824b0b0e 0x43408f899d03ea)))))))) (q (q (q (q (q (q (q (w 0x13402a8697014e 0x14c0e6802f02b2 0x9262158306814f 0x12ec0bb818304e1) (w 0x9242c38a910d5a 0x1ac421f82411466 0x514355899d1342 0x1a5c08589c90282)) (q (w 0xbc35a804d00aa 0x14ac00086af0d26 0x22cc59c847100fe 0x60e0298159014e) (w 0x1624183841510f1 0x29c45980010d5e 0xab459388788493 0x231c52a887f02c6))) (q (q (w 0x2ce435781830492 0x29c459800100fe 0x13402a869700a6 0x2952017c02f02b2) (w 0x93c1268717024e 0x15434b86a90002 0x8fa029c159009a 0x60e0fb80a780b2)) (q (w 0x1a5c0178249837e 0xbe0ac804d00aa 0x92e1f285751215 0x9c635a82570879) (w 0x5640df804d0305 0x8e20c1c0550d2e 0xcec12542cb837e 0x2ec1a188b28497)))) (q (q (q (w 0x56402a869704a2 0xb7e00d835685ab 0x1ab42c989690969 0x242c0bb843f0c96) (w 0x11cc35a850f11f6 0xbf601786b30d56 0x9ec181c4ef10f1 0x14142c482fd0d62)) (q (w 0x4f409382950702 0x1abc52a83e5060e 0x4127824d0d6a 0x90401788b3135e) (w 0xec16a86730232 0x842da80c10d46 0x1340ac81f503ee 0x15434b823f0306))) (q (q (w 0xf0c25c859685fb 0x148c22183351116 0x82414243058a42 0x193c0de85c10ca6) (w 0x1ac4125890b0d42 0x9343098699060a 0xf945a4824714aa 0x2ac120802f0d66)) (q (w 0x1a8c01d82d50ce6 0x7dc01085b50182 0x15434b823f0306 0x7d417e812d023e) (w 0x47c138804d02b2 0x15434b81f505fa 0x12da138c159009a 0x13c4488428589e2))))) (q (q (q (q (w 0x2b0a17ec31305ab 0x47c0c180550006 0xda4121430582b2 0xc4c35082090d3e) (w 0x7404686531246 0x1aac18285b501e2 0x1a640c1802f0d66 0x7e402a8697124a)) (q (w 0xbac0ac811f009a 0xa9435781590306 0x1aa412d8029023e 0x8c40ac81b50382) (w 0x90e02a869704e2 0x56413881b50581 0x2d8434f80550d2e 0x742da42c18306))) (q (q (w 0xc1625d813885d7 0x22b418986ab0d5a 0x1acc15286af0582 0x23ec35a81b50362) (w 0x9c40e086b10486 0xbc02a869702b2 0x11cc52f86ae8583 0x145431487f708b2)) (q (w 0x1aac1a3817d06d2 0x46408f812d0052 0x1aa412188fb0582 0x60c01786b3009a) (w 0x9c40e086b10362 0x90e02a869702b2 0x5dc35683031521 0x49c355843f08e6)))) (q (q (q (w 0x1ad435981590232 0x1abc01786b111f6 0x22ca160c8b30002 0x13bc183c69f069a) (w 0x22cc000843f1522 0xf945bf86a48613 0x237c321890b07d2 0x13b454184350a2a)) (q (w 0x1acc02a86970612 0x23ec35a88b30002 0xc26339802f0d62 0x1abc25d88bd08d1) (w 0xc1a18cc8b30002 0xda4355831909e6 0x192c46f85930a2a 0x110425d856f0c86))) (q (q (w 0xa416083090d5a 0x93c35a88fb0d5e 0x22cc4d7800104a2 0x70411886b10486) (w 0x1a5c35482710362 0x904017815900aa 0x5de23981768487 0x1abc52a81270d56)) (q (w 0x1a5c000824f049a 0x464120815900aa 0x14b40bb42718a5a 0x1a5c35d8a4082ef) (w 0x13ac12181cd00aa 0xb060c180011166 0x56402a88c50d2d 0xb0616083078486)))))) (q (q (q (q (q (w 0xbc35984730d5e 0x1a5c12182388613 0x12ec27e431980aa 0x3b40bc8ac68687) (w 0xd0c35a89fb0697 0xda428a86290b26 0x1ac4017804d0d5a 0x1a5c0ac82431016)) (q (w 0xc640d8830700aa 0xd0e18482c10d5e 0x7e404480990ca5 0x1fac2a981ff0d42) (w 0x4f427e861d0fbe 0x2b1c14880290972 0x1aa44fd8aad1556 0x73401786b3009a))) (q (q (w 0x564121880b0306 0xc6418380550d2e 0xd0c18482c10d5e 0x5e425840998d32) (w 0x1abc18183079522 0x114c21f804d051e 0x1a5c0ac82431016 0x1a641a182c100aa)) (q (w 0xf0449a40998132 0x1aa41a384f10052 0x60c0e68159009a 0x90c02a8697047a) (w 0x169407943439166 0x116440484bd0032 0x80c10387f70272 0xda428a85bf0c52)))) (q (q (q (w 0xa0c13983430d5a 0x1abc18c81b10132 0x1a9c34783090582 0x1ac401786b303ce) (w 0x1a5c0ac82431016 0xb7c539401980aa 0x60c0ac804d115a 0x13401982ea8133)) (q (w 0xfe423740f382b2 0x13409881f90046 0x4c60ac80190d56 0x12e425d8ac70d69) (w 0x90c026828e8407 0x27a434f42079166 0xcec17284710d42 0x164c1e183c509fa))) (q (q (w 0x17bc321864b1082 0x81c1a586b507ca 0x30433986a30406 0x26409885b50176) (w 0x8e411e81b50156 0x1ac40c1802f0d66 0x110435680190d56 0x1a5c0ac82431016)) (q (w 0x7d2098c4fb00aa 0x22cc09682a5036a 0x13402a86970002 0x1054352420382b2) (w 0x162419783330d3e 0x80c357813109da 0x1a8200cc0190d56 0xe0c35186a51562))))) (q (q (q (q (w 0x7e458583c9084a 0x13425b843f0b12 0x3dc1ee80ab0d66 0x8f42958583019e) (w 0x202c358801911f6 0x1a5c01781590486 0x4f40a2830300aa 0xd2c1488aad0052)) (q (w 0x6d402686a913f6 0x1ac400c88fb0472 0x564121802f1016 0x3de27d80550d2e) (w 0x1a84351833b0681 0x7c42da8a690182 0x1a7c0ca83dd0256 0x3cc1a585830692))) (q (q (w 0x14ac0c1858709ee 0x1acc23984fb036a 0x8e41a183690d5a 0x3dc45980990d56) (w 0x1ac400c88fb047a 0x1a5c01781591016 0x24d204cc24300aa 0x22cc1a180990696)) (q (w 0x60c0e684fb01ee 0x23ec11c81b5047a 0xbc40586b10032 0x15434b81590486) (w 0x22cc27589348033 0x643578001074e 0x90c11c823d036a 0x15434b8183039a)))) (q (q (q (w 0x1642da401982b2 0x8d40fa81f70042 0x13402a86970072 0x1aca017c01902b2) (w 0x1ad4358805304e2 0x3ce2d486a48133 0x218c295838f0102 0x110c04c827b0a42)) (q (w 0x842da81610d5a 0x26bc35a824103ee 0x50409382510ce6 0x644459824d14aa) (w 0x15434b823b02e2 0x5640fa8019005e 0x2da40e14081809a 0x1a7c02985470d66))) (q (q (w 0x1a8425684ef1316 0x22c02e81650ca6 0x1aac040800b119a 0x9343578a55024e) (w 0x5c445989af0002 0x8ec08c819100ea 0x15434b81f503ee 0xbc00c8159009a)) (q (w 0x418f828e8103 0x26611781911166 0x52c35a83eb081d 0xe6c00c80010d5e) (w 0x56404081c10d66 0xe6c07680550d2e 0x40ac81b50382 0x8bc026828f02de))))))) (q (q (q (q (q (q (w 0x6402a86970102 0x3bc20580de81ef 0xc404883a1073a 0x592098c09f0006) (w 0x282c03881310606 0x159c2b18363013e 0x2aac0d6814501ee 0xa3c14886af02de)) (q (w 0x6d40e0802f0002 0x7e40df81cd045e 0x1a5c00c80810132 0x1340ac86a900aa) (w 0xb741ed86a281ef 0xddc24f83350676 0x182430189cb0c1e 0x52415c847108ae))) (q (q (w 0x1a7c04683690d42 0x20f401486ad0d56 0x5740c484f509ee 0x1d407b88b302a2) (w 0x1ac40e6809903f2 0x2040e081bf045e 0x1a5c3548587005e 0x52c0ac804d00aa)) (q (w 0xdac01440818032 0x266095801d03ea 0x1aa404c88e50b69 0x5440408159009a) (w 0x15434b88b302b6 0x56204cc02f0032 0xbc02a869711ca 0x108c1c7837081ef)))) (q (q (q (w 0x16142c4856707ba 0x126c25c84bb0d6a 0x18a4315891f0bf2 0x20400c814b009a) (w 0x4c44f385148263 0x1a5c0ae86ad009a 0x4c6357801900aa 0x11cc104834b1201)) (q (w 0xe9c35781310d66 0x7d40cd81b1036a 0x3dc2da812b003a 0x26441686ab06d2) (w 0x56402680f10ca6 0x1ac40ad86990102 0x1a5c459815d0882 0x66a04cc01900aa))) (q (q (w 0x4ac0fa40f7835e 0x8bc4598159009a 0x15434b80190132 0x526562850a8263) (w 0x2d720b0c0810b11 0xae44e5869f1406 0xe3c22c889d0c12 0x1342b1856508e2)) (q (w 0x24dc20886a28307 0x1acc0318209072a 0x1ad433981610306 0x295412b81e304aa) (w 0x194c08c811f00ea 0x13407881f503ee 0x56c0a8869902b2 0x26411782410d62))))) (q (q (q (q (w 0x1a5c459815d06d2 0x7da031c01900aa 0x4b40fa40f18116 0x1a8403186ab02c3) (w 0x8bc09885b501e2 0x56c0ac804d0132 0x15434b80191166 0x4b450e8b4080c7)) (q (w 0x18c0e0899d03ee 0x1a5c459815b02ba 0x640ac804d00aa 0x11cc4ac87ea80c7) (w 0x4357808104fe 0x109c079409980c6 0x18c14a8863071e 0x1a5c0ac804d133a))) (q (q (w 0x264359858900aa 0x295409e81270d56 0x10d429586730d6a 0x5c41288253049a) (w 0x20c29485230482 0x46450e85b50476 0x2674192802f03ee 0x56402680550d2e)) (q (w 0x26603180810032 0x15434b825300a5 0x1a5c017823b00c6 0x284a017c09900aa) (w 0x14e147816f030a 0x18c0008019009a 0x1a7c11386a281e7 0x22dc48582b907ca)))) (q (q (q (w 0x18c431987d910c2 0x1a8414a81ff0fd6 0x1aac21f85b501e2 0x4f409381250d5a) (w 0x23ec52a8271023e 0x94c12686730d6a 0x3cc120817104a2 0x1a5c08c802f0d66)) (q (w 0x640ac804d00aa 0x1ac403180010d5e 0x56402681f50132 0x5444bd8168805f) (w 0x18c02686a90052 0x5640178019046a 0xffa04cc0550d2e 0x20402686a91556))) (q (q (w 0x4940e681b500c6 0xbc0df85b50132 0xbe02a869702b2 0x2962026c85308b5) (w 0x1abc197869f098a 0x6401781650002 0xbe04c80630216 0xccc34f82c90d49)) (q (w 0x43578081065e 0xbc01a803d00c6 0x49c01440198032 0xa3a017c1f703f2) (w 0x168c2b84035845e 0x283459c40638786 0x159a04cc4870103 0x10b2079c5631416)))))) (q (q (q (q (q (w 0xa5206bc0eb01ae 0x2252092c22301d6 0x2d0c28a413189e6 0x60e12b823a82d3) (w 0x199400680110ca9 0x520d7c665000e 0x1ecc008800d000e 0x7fe0a88a52839b)) (q (w 0x80e008800701f9 0x85c109807713a9 0x3400380d0840f 0x532068c7750022) (w 0x46e08d845914fa 0x5362c085030ac5 0xa3a0dbc1b703e9 0x154360414d829a))) (q (q (w 0x3400380fd0472 0x150c33f81170022 0x6a44df814d08a2 0x154437414d851e) (w 0x98413282530413 0x15e42864243829a 0x6ac0a684870ac6 0x14d42b1414d8486)) (q (w 0x1dcc17287928487 0xfc408d886e84e3 0x12e4144883f0472 0x85c38a811701fa) (w 0x157c27f850308e2 0x16e423d85b7086e 0x22440068011000e 0x73403b844f0cfe)))) (q (q (q (w 0x89411084c709aa 0x94c13b411b829a 0x89411084d5042e 0x46c1494273829a) (w 0x6ca08dc2730a06 0x3f407d88770b9e 0x4408b800d000e 0x894110844f09aa)) (q (w 0x1c5413e811b029a 0x89410b822109aa 0x9f438a411b829a 0x5341108225042e) (w 0x9de129858084e7 0x13ac13ec95f107d 0x8841398877034e 0x1462110c14d044a))) (q (q (w 0x156c2c042738cea 0x88413281a9029a 0x1c367411b8236 0x1caa0a6c00d0022) (w 0x88632d869700f2 0x16da0a6c7a30299 0x1ec40068011000e 0xa96130829084ff)) (q (w 0x202a08ec0110239 0x9d400c42c182ae 0xb7e14080188593 0x344014813703e9) (w 0x1dd414780430346 0x47c05681f485d7 0x93c12980d1002e 0x1543948587049a))))) (q (q (q (q (w 0x1bac1648745043e 0x7ac0cb40ad85be 0x5440cf83038472 0xbac109820d01a2) (w 0x87c3a286eb015a 0x1ca42c382c905be 0xaa41a240ad80aa 0x202a10fc2a1053e)) (q (w 0x148a175c24f02aa 0x12b40b243098382 0x4444a9431980da 0xd0609688d8863f) (w 0x18c2123c15b048d 0xbe450e43438c1a 0xd16573822a85f3 0x15921a3c47b0ac5))) (q (q (w 0x1b1c1a7434d8766 0x225c031434f8a52 0xabc176406390c2 0x3a414842ed8822) (w 0x76c0f080a286ab 0x78603685888147 0xd5e0b781790965 0x7d40af807b14c9)) (q (w 0x1c5a03dc12d14e6 0x11e20ecc71303b2 0x10dc28c436182be 0x90c16c891686c7) (w 0xb642b2436790f6 0xda64d885430922 0x14f21b7c14713c5 0x76c0fa43718372)))) (q (q (q (w 0x1ae421541d583aa 0x1d40fc4379930a 0xe0e01b835686fb 0xe16345852d0d19) (w 0xe5e004812b06c1 0xbc21cdc15b1279 0x3457d43a38176 0xa408b8011000e)) (q (w 0x5f40b9823c874b 0xcec03e890a874f 0x6c40e087ab0a5a 0xea6022892280fb) (w 0xeae0ab84d10965 0x321d7c0470339 0x120c23643b3903a 0xede5198564876b))) (q (q (w 0x80e08b800d0405 0xee6008800d0185 0xefe441825b0019 0x83e10c820f0749) (w 0x7da0e8c25b03a1 0x1edc08e420f841e 0x86612d8978823b 0x341e0c0fb03e9)) (q (w 0xf7c3cd43c3800e 0x2bc3cd43c58fa2 0xee411f43c98d12 0xa410743cd8406) (w 0xf460938b4c841f 0x4021eac47b0acd 0x704192834f1106 0xd3e01489de8203))))))))) (q (q (q (q (q (q (q (q (w 0xf6e00180050185 0xf8e00680290305 0x2c321e6c67f0799 0x19fc1e143e784b2) (w 0xf0607f83c08787 0x8e4441863701f9 0x2ec05b86ce87d7 0xfc60b1856487df)) (q (w 0x171a1fcc5871491 0xfee00680070022 0x3400380110b85 0x1f2c1ef879887ff) (w 0x101612d8aa88807 0xf1a204c0c1047d 0x15b2059c0b305d2 0x5bc10142e98ebe))) (q (q (w 0x3b40d5867e881b 0xf0a0d5c2530f0a 0x14fa1e1c1170022 0x14fa207c2df0002) (w 0x103c459441785be 0x10b619787d08847 0x2541e644338f02 0x80a21cc0770b0e)) (q (w 0x1dc2c383f9012a 0x18dc04180fa812b 0x1cba1fcc1f703ea 0x1c366443d80aa) (w 0xffa222c011001a 0x1e5422243ff8f6a 0xa410187e4888b 0xfa434444478f0a)))) (q (q (q (w 0xccc1e244578fa2 0x5144ce8080878b 0x117e109810d027a 0x2b62231c2131071) (w 0x29e433f446d8836 0x262c256853a88eb 0x2c2f6805913e6 0x16240fb81270122)) (q (w 0x11e60e0899d064a 0x1532160c24f0581 0x944077447b835a 0xacc364447d851e) (w 0x2f41fe88930476 0xe340128a688567 0x78c23d43fd83f2 0x11944ea85210222))) (q (q (w 0x81a23dc4e703ea 0xe2a23fc20d0cfe 0x9bc4d2448188ce 0x834103426f821a) (w 0x12162328442840f 0x7dc4b6821704f2 0xa5c24044898382 0xbe43234481858e)) (q (w 0x119c2ec85ff0586 0x125422982c7052e 0xb0e02a873c852f 0xf42163c4530901) (w 0x15c1a742f9821a 0x4821e8c2171192 0xeec26d4121836a 0xab416c89ac8777))))) (q (q (q (q (w 0x277c0da80810922 0x1fac3d84453842e 0xffc5b8802900e6 0x43404c4467836a) (w 0xf2c1ed40998426 0x15a440c43cb819e 0x124e13289ec8903 0x7d44ef813d051d)) (q (w 0x13641ae8990893b 0xd762c185850a92 0x99426789290925 0x1ae45bd85488927) (w 0x84c19280fc894f 0x262c101829f0bda 0x13e416084ad06e2 0x70411d80390f0a))) (q (q (w 0x3f21b8c2531016 0xf2e29c82930796 0xf3e25383cf0b05 0x7dc0fc813d0051) (w 0x129e129878513f6 0x5bc0b980610795 0xbac405898b0476 0x2c921e5c2530382)) (q (w 0xa6a254c01101f6 0x6b214dc02306fe 0xccc1ff437f82f2 0x12ce01288be895b) (w 0x72e4ef81cb1699 0x2a3a25ac0550e69 0x12f63e687c70126 0x7042c4826f08f5)))) (q (q (q (w 0x514234447b891a 0xfa42f744bf824e 0x170c2dc85c7002a 0x1a141fd4015908a) (w 0xfee199845687d3 0x55e4ed8157060d 0x94c3c282a3069d 0x2ce404f84a68547)) (q (w 0xc1e10a82530522 0x244a1a7c0551021 0x12ec4194457864e 0x87c083847e8983) (w 0x11fe14c8213042e 0x2b2263c30b1329 0x2ec1f340ad882a 0x13263d88b6c87cf))) (q (q (w 0xeca265c4f51059 0x13dc1d743b388a2 0xe5e2c38396875f 0x2e2249c1110925) (w 0x88c06b40b980b6 0x1ee27a807a81af 0x262111c58706c1 0xb7c00b40998236)) (q (w 0x40e0888102802f 0x20207ac0f5029d 0x9741594081842e 0x97620d82c6829f) (w 0x9ea159c8c90e2d 0x23240ec427b821a 0xa5e20d829683b3 0x2a2209bc20d026d)))))) (q (q (q (q (q (w 0x113c33f42c7806e 0xd8646384b10472 0x1cc1f484bb1219 0x13460e683ff0dbe) (w 0x12f63e784bd0f7d 0xd441ad82af1325 0x5cc10142af8602 0x984507854c86b7)) (q (w 0x134e0b7816484c3 0x291a152c20d0549 0x9c63b9879304e2 0x28142a884550a25) (w 0x192442988df0fbe 0x27ea22ac33b0c86 0x11e44ef44d58426 0x13b40e082c1040e))) (q (q (w 0x6ac26a44798b12 0x249411d835b02e6 0x6ae1298ac70f0a 0x48412983f506f1) (w 0xf2c24281fa86f3 0xfd4061801300b2 0xe40b281730a72 0x94c0e0880b0476)) (q (w 0xbb4546853882e7 0xa7c28f42ed87ea 0x13561068b1c890b 0x190c32d804d0e59) (w 0x1caa026c90b00aa 0x6fc18e44d79656 0x136e1098208863b 0x1386127824d16e1)))) (q (q (q (w 0x138e127824d0239 0x12a2272c93f085d 0x45c23a8007001a 0x23242a7824d08be) (w 0x20222fc175042e 0x81a040c10d028a 0x12a60e0880b02de 0x1ce2273c47b0151)) (q (w 0x15454944e980aa 0x704127820689db 0x1e241ca866889f7 0xa4c0b7844689ff) (w 0x140615282531016 0x4e4011846b0ded 0xe040df81b10122 0x14b425d81f503f2))) (q (q (w 0x22a429f86ff0df2 0x4f40a286fd0df6 0x84c08681a310a2 0x1f43c9446b8882) (w 0x244c3d687af0f06 0x7402582c70d02 0x8bc11884f7032a 0x7d42c481bf04a2)) (q (w 0x43429f811f169a 0xb7c235828f0482 0x28240b4407d8426 0x14b425d84370232) (w 0x1be438086f702ee 0x140e37e86fb0dfe 0x16c0ca801d0121 0x47c0fa81f9045e))))) (q (q (q (q (w 0x494074826b0a06 0x904085810d00fa 0x84c16f846b051e 0x214c22d86ee80fb) (w 0x15bc00186430602 0x12ec04883510cae 0x1bb44e783810a5a 0x14fc37f86f90e02)) (q (w 0x1d427a86fd0df6 0x16243b2823100b6 0x49c17c81f503f2 0x11ac147824100fa) (w 0x1faa03ec21305be 0x1e92092c8f90fc2 0x1e0c3d587a704e2 0x9c647987ea824f))) (q (q (w 0x92a235c0af0b41 0x12bc3754505815e 0xdd419786ef056e 0x1fac318885308b6) (w 0x1bdc349839500f2 0x14b41c0848d0cae 0x1bec29f86ff0dda 0xb7c0d188510dfa)) (q (w 0x132257c07d021a 0x1cbc110872d07be 0x154395882f0e76 0x89c16182830482) (w 0x9ac00e80e70096 0x66c0cb815f02ba 0x43429f811f09e2 0x10fc109828f0216)))) (q (q (q (w 0x19dc28286ee809b 0x221a282c6fd0e02 0x2782283c11f09e2 0x1bb43498505044e) (w 0x9ac28386fb0dfe 0xb7c21f804d01d2 0x90403e810b021a 0x123410984af051e)) (q (w 0xe4422a404d80fa 0x1cc08e844509a2 0x1f60cf84c90d96 0x11560f980830db5) (w 0xa40da807d0f45 0x56c22a407d833e 0x1f603e8239030a 0x1cb4395812f0e75))) (q (q (w 0x6403e872f0cf6 0x3bc340880300aa 0x2ac072407d851a 0x6140f980750476) (w 0x1f7c23382390032 0x10842fe85f70b2a 0xc143d8412f8cc2 0x1ac3dd87b70f6a)) (q (w 0x115a182c1b10052 0x8ec02c80910046 0x6140c4818703e6 0x4bc20183050472) (w 0x12ec2968124825f 0x1eac3d487a70f4a 0x198409784038f5e 0x200c3308403069e))))))) (q (q (q (q (q (q (w 0x67c146807d01ce 0xbdc199809280fb 0x10dc47f412f878a 0x1e943c9852d0676) (w 0x1e0c3d587a90f4e 0x24ca097c12f0f5e 0x1e7c19d807907be 0x1e3c3eb86b30cde)) (q (w 0x198409787d30f5a 0x1f414781fd042a 0x1f616f853f009a 0x4be01483050f65) (w 0x15440880bd0476 0x67c330840301de 0x2fc043801485ef 0x231c11d81f302b6))) (q (q (w 0x1f7c2688467026e 0x67c2fa85f710c2 0x108200ac99b051e 0x266c408801507f6) (w 0x541c888ea802b 0x221404381f2802b 0x8ec11c8137017e 0x1e8c0a6872f0052)) (q (w 0x14fc147819f002a 0x1f402682f700aa 0x200c16f853f051e 0x8f40a884ac802b) (w 0x3bc02a8811017a 0x6bc10083e885ef 0xbda100c0730dbe 0x8e217bc215041a)))) (q (q (q (w 0x16fc39781b102a2 0x14b43ed843700aa 0x1eac3d487a70f4a 0x7f417b814d0f5e) (w 0x237411e42f7841a 0xbdc401430582a2 0x14fc026807d002a 0x13d424a401585be)) (q (w 0x110400a807d825a 0x5616f853f009a 0xbde278815d06c1 0x2902199c0551025) (w 0x5b6278815d02da 0xb7c29f851d0029 0x12ec1ca8124802b 0x1bdc32b834f8a5a))) (q (q (w 0x1bfc37c87010dda 0x7ca1b0c6fd0df6 0x6140ad80c300b2 0x23e21e2c2390476) (w 0x1b943c0406780ce 0x23bc48a80670976 0x10dc1a1406780ea 0x1e343c387eb0976)) (q (w 0x19e0338b770f22 0xca416e8617093d 0x1e2c21b86e50ef6 0x1d403387bf0f9a) (w 0x23bc3bc40678046 0x19c3c487bd0dca 0x12ec19e406780ea 0x19b43388329886e))))) (q (q (q (q (w 0xca43c3433d8cce 0xcf41ca87910f1a 0x1e2c1ca866a8653 0x24403384ff0652) (w 0x61c05580bf03e6 0x8ec0a581850312 0x10c09783c50472 0xd8400b8019051e)) (q (w 0x3ac074804d05be 0x185c24d4067802a 0x8e411d814b0156 0x12ec3dc80430052) (w 0x1e3c359866f00f2 0x1f243e18437002e 0x19c3e987d70f9e 0x3ac02682df06c2))) (q (q (w 0xd3c39a4067802a 0x1cac39f873b0e72 0xca602a87370cb6 0x5407580670586) (w 0x13bc37286ea80cf 0x1e44bd81570156 0x1bb437b8657035a 0xcf602182f682af)) (q (w 0x1bb432b839502ad 0x5c00c828f067a 0xbdc0cf816c82af 0x5b40ab86fe82db) (w 0xae4113872882af 0x214c50183750e5a 0xe5429687eb0c62 0x1cec39c87350442)))) (q (q (q (w 0x1cf432d872b0e7e 0x55c113c055087e 0x13416f843f00ce 0x1bea00ac01501d6) (w 0x110403e80678dc6 0x13416f8015091a 0x1b7c1c885a8802b 0x5341f486cb00e6)) (q (w 0x904128824d049e 0x19ec1c884c082af 0x1cac39f87390e5e 0x82219ec0550e6e) (w 0x55c19e825f04c6 0x16a21a1c8030482 0x1cbc33d83910a5a 0x55c395873f0e76))) (q (q (w 0x2a420abc24100aa 0xd3e278824f02ba 0xb0c0ab80e7044d 0x2bfc21f8343069e) (w 0x5402682df0a7e 0x1f7c3f5827e82af 0x12ec1ca856f0c92 0x1cc36f83ff035e)) (q (w 0x93412781cd0d96 0x14b413843438482 0x1ce439a84bb1656 0x1cdc395873f0e76) (w 0xca61a1832884e3 0xca619484e10585 0x934127834f10ed 0x89e21f8329044e)))))) (q (q (q (q (q (w 0x22a4126824f10ed 0x13d445a807a8653 0x3ac1138329025a 0x54144828b02ae) (w 0x142200ac2df009a 0x400a404d8292 0x15bc1f28384802b 0x5262b7879d0ae6)) (q (w 0x2dcc0abc2010299 0x68c14881fd041a 0xd0c2704361833e 0x68c1b08385869e) (w 0x8045b84361887e 0x93c0fe8213029a 0xd8432f8293052a 0x19241c88a4e8403))) (q (q (w 0x13445b880730992 0xd3c43283ff029a 0xa4402181a3049a 0x10fc1008215052a) (w 0x732100c22d0a7e 0x21440b683ff1046 0x2dcc0cf8b6f0cc2 0x1b4c0fe820d0286)) (q (w 0x80412882910526 0x541418aff087e 0x822100c2df0a7e 0xd860cf81a3041a) (w 0x1dc3ff820d0521 0x67c0d1807d0896 0xfee27884b087bf 0xcca12fc25f0411)))) (q (q (q (w 0x90448542018402 0x18cc00b88610522 0xe5421787eb07ba 0x1bb437b86570a5a) (w 0x1bf437d86ff0e02 0xf7600a820105be 0xffc36583951045 0x2dbc0e68851035e)) (q (w 0x5b40fe820d16e6 0x67c0d182830522 0x10fc1ee81a3070a 0x19a0b6c01505be) (w 0x19e16f816d15fe 0xec434984e50a09 0x1bd437f832901ae 0x90410082df0dd2))) (q (q (w 0x35e00a82150522 0x73425d887511f1 0x90421f84c9069e 0x5d412681a307fe) (w 0x13840398aff02db 0x219442880d70346 0x8541488175049a 0x8b400a82df00ce)) (q (w 0x94400b829080cf 0x19e100801500ce 0x2dc457f834f0685 0x854109882700d2) (w 0x197c1498295049e 0x19e00a82df00ce 0xd8414881a3044d 0x19c16f88a907be))))) (q (q (q (q (w 0xfb42c54069802a 0x242c19c833f0576 0x214c430837306ea 0xac3f586310c66) (w 0x1afc33d86c10a5a 0x1cec39c87310e4a 0x12d402a872b0e7e 0x20c0438431071e)) (q (w 0x67c13580a300ea 0x97c10a82910482 0xf7c0cf81a30402 0xa4416f80671152) (w 0xae00a8069042a 0x25c0158055154d 0x107c14181e700d2 0x9c2015c0670402))) (q (q (w 0x5c421f805507f6 0xb0c135824102fa 0x19c45484db04c6 0x854149865f05be) (w 0x2bfc00a802b052a 0xae16f80671152 0x9f2033c3290b59 0x19c0d384eb0cbe)) (q (w 0x5f4581406788c6 0x6a426182931152 0xb7c00a802b00ce 0x9ec23d89de802b) (w 0x7041c08479002e 0xa4425482928057 0x13ec273829480cf 0xae29f802b00ce)))) (q (q (q (w 0x9e44ea81371339 0x16240e0802b00da 0xb7c00a83330057 0x2274406872880cf) (w 0x4640c5818d0386 0x2cac0dc847303ea 0x21bc39a865b0442 0xb0c02a872b0e72)) (q (w 0x22a40cf81a3051a 0x1a616f80150056 0x2bfc03480eb00cd 0xb7c00a802b1152) (w 0x12ac411873680cf 0x8845958b510e52 0x1cac39f87390e6a 0x854034c0550e7a))) (q (q (w 0xb7c015828f03fa 0x1ca2033c01500ce 0x1cbc1958097911a 0x25a051c0550e72) (w 0x35e42983750572 0x1fac19885310b99 0x5ac2c780d70c62 0x35e35f87250e62)) (q (w 0x7540fb8b450a49 0x35c13581e30372 0x88403482050416 0x196c26b80a301d2) (w 0x1cac39f87390e6a 0x147422180550e7a 0x5416f802b1152 0x1cf2034c0670512)))))))) (q (q (q (q (w 0x39c0758055067a 0x1474033824100d2 0x5416f802b1152 0xb7c01588a915fe) (w 0x2cdc14a4067802a 0x1cf441181fd0e66 0x1cdc26b87390e7e 0x22a402a87350a3a)) (q (w 0xb7c00a802b00ce 0x84c0b8886e80d3 0x1ec32f8293032e 0x1a41ef812d09ea) (w 0xac45480550e4e 0x1a603382df002a 0xa5414881150c7d 0x68c0cf8209042a))) (q (q (w 0x19c0348215052a 0x5416f802b1152 0x13ac13789de8057 0x110c2c481c104f2) (w 0x29c44544067826a 0x5401582df00ce 0x7d200ac02b0dae 0x18640d887d90c02)) (q (w 0x10dc25d84fd0272 0x1bf437c84730a5a 0x1bec37f87010dee 0x3d2015c28d05be) (w 0x154c09d802d039e 0x116424c849b0ade 0x1f6446a88610fbe 0x13f430c861b0c3a)))) (q (q (w 0x11cc25d84370a5a 0x1c0437b86fd0df2 0xb7c37d86f30dfe 0x1784281402d845a) (w 0x1a616f897e80cf 0x2752016c02d0956 0x28e0e084430242 0xf9423980630d39)) (q (w 0x1bec37f87010dee 0x30416f86770dde 0x2ec12084350156 0x46414789d5136e) (w 0x139c078810901f6 0xb041038325133a 0xb40e0821f0146 0x2d802a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1974465),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,9298276027917355458743),(11,9298172429181195329719),(12,30),(14,101167351849095),(20,8412557571359201657000),(21,343045836833112709596349666462335828869281),(22,5111781310923742174507946864992430),(23,69823878640316744065187990),(26,7121285486749288890539),(32,8412526040113757872262),(33,869297544769167533),(38,5111781311226268831380319266767016),(40,1135041812513841332),(41,8855306453475109724327),(42,59),(43,9187564022332975931565),(49,1032515441575152628765896966170),(50,596759037143114858534882631848),(51,2810231495336859317013296467663962008393728046),(52,16107815086),(53,1135043461781430389),(54,16040878255),(55,846779545692528779),(57,76171477310752275358351477),(59,124806650757288),(61,8523269561548874842287),(62,74962256293718160435437736),(63,1121530462130938039),(64,76171514204247570341306537),(66,95667310641286),(71,589328374592853540312551121064),(73,9298249016208954138736),(74,581899224122280501407271682186),(75,999901383602323514),(76,9187568552321285021865),(78,6936818046562217574567),(82,8781474434036232470663),(83,842270998262898835),(84,73450729886136926427553966),(86,15101321294),(88,20280677075272578413384448996602813945916785139734),(89,12765628834200420605963),(90,465521978879489530049099808910),(92,103366643605651),(98,9187491977930661314694),(99,76472860120873839417770122),(100,8781478942034242125959),(101,1062978716488294539),(104,927840490828922958),(108,7084346957657122021440),(109,71032730812578761746538634),(112,7121289990348647784615),(118,626472622208523650349258932396),(120,968375087236792467),(121,9298280542513306992820),(123,594283157027587551196007940238),(124,1515673),(125,873790146729820294),(126,873792345753075846),(127,873796743799586950),(128,601704753445917053985316331666),(129,9335169527061702738093),(130,1071958428422062249),(131,873793445264703622),(139,107214464712872),(141,139104932995265),(142,1089970077414260850),(144,8633945524040772264110),(146,4464634545524142039128),(147,4908922549543589551652467362234456),(148,138552290541681),(151,2810231495336859317013296246298527324959998073),(152,15503990991),(153,133054732320881),(154,16175161566),(155,7121285486199667286183),(164,7707939644315490162489976549113916),(166,1008905284121591904),(167,76473487314676498885468317),(169,98967724851368),(171,343045836833073079192454034578659120980024),(172,182),(175,1071953480082833547),(176,1040432681274720431),(177,9298262511619103187123),(178,1053937981860438154),(179,1053944578930204810),(180,37783212025555599678210098),(182,2810223328227543289924432929298501434229071988),(185,42041764584037721077259275385930367132),(187,309521584070648513799190446118),(193,1139513522210095258),(201,8191183131675536310415),(204,35063091988392191935791142),(213,5132063721132004198084110382956698),(215,810742502202212376),(217,1085464278964977830),(219,828762948898177171),(221,1085473625686335657),(222,968375087236792473),(226,1099011912359174291),(227,3514715),(228,1089971177462849682),(229,599232499111769452597506064552),(230,1053941280395296874),(232,1139541010403442861),(233,869298094524981417),(234,103916131229862),(236,623997044361407791257462661287),(238,1121502422705234089),(240,15235530927),(242,16912859260),(244,1013422079767593006),(255,846779546028318867),(257,1026919682631098536),(263,68915671624570731414888598),(268,1139539910891774106),(270,8043694750228364476572),(273,67404772608979124358602918),(276,41875732793879927379801613684080050376),(289,1139547611231748280),(290,1491023),(291,8781492450084345192587),(292,842274297670353043),(293,309521584070549423609386082330),(302,614090803816416128959361179798),(304,9335133471322756522158),(311,623996742166819333808791634089),(313,1562812299193499698),(315,1139544861982597307),(316,76171477315281164759933111),(319,1035926881885814886),(322,1058470170803429546),(331,41210976806739634230923910271968018583),(332,125903880405126),(333,119310837670039),(334,1094498966211616915),(337,5132046386343164083879083056152744),(338,1139516820879220896),(343,4908922547125553426963671872061578),(345,623997044361407791257462669479),(350,932347939015483531),(351,9187568539678377894089),(354,76473708734137883092770989),(355,4908892835657731624059587538313355),(356,65),(357,846779546565165203),(358,8781501455634198216843),(359,569519521424225365398324953222),(360,1080987069697081390),(361,1035945575865442438),(362,1058470168991228043),(363,6899906541816393212043),(367,47),(368,8929246549407895470222),(371,104576031414278396255133725),(372,1562817797959811164),(373,8965986917367544127627),(374,344405969339219947555034893711824534331569),(375,8191340772507713495179),(376,68915671624569631903293594),(378,188571546370118),(379,4766925864093507155963178305028264),(380,8929264565456276480169),(382,8670987630975357599883),(383,981897982156300426),(384,70730351788228314701971594),(385,589316285113278448538756702378),(386,554663333225292305166111088792),(387,626472924070831977511016300697),(388,1099011913835569335),(391,6936818042713054355603),(393,1058448728514674830),(396,1076485117055426698),(398,7121285486198928941203),(399,1116998273120706712),(400,113813011087502),(401,896317493198766215),(402,1094477526137757831),(411,68915671629080378624761991),(416,8744797145060078903469),(418,74960485208106159853338776),(419,1121530463808970936),(420,76473708765672976156090523),(421,626472622208523650349258932401),(422,1121530462734844057),(424,1089988771796639890),(425,1089990970819895442),(426,1013416031648415901),(427,1071985917487882413),(429,1067478468093370536),(430,344406966300781604542585463709637830672557),(431,34760233285634986286137366),(433,13651108587333000773682),(435,76473745663680668939780273),(436,626472924366146514227314466984),(437,1071984816164249742),(439,8781690634856899731625),(440,42041764586515112497630545053251723438),(444,344406966300781605449353615389757657243822),(446,101167352037399),(447,1080994214576505000),(449,8781708622316568699019),(452,589330189051624733917454647434),(459,8228076619823022727303),(461,846779546028187787),(462,9187505488733838868674),(465,68915671624569631903293579),(466,68915671624575129729958038),(467,130304678666394),(468,932341341543014539),(469,8781708637711678005421),(470,9187505488733100589209),(471,932341341542989959),(473,1103484724587069579),(474,9187550532425552830630),(475,9187568541327712297144),(476,68916815309192502525001883),(477,23021416409799551585830066364949683297206356066450),(479,76472970648195005167239307),(480,7158165463545855164550),(481,8412544060560386654376),(482,4422030815574906748463502106943644),(484,8855419025868774957083),(485,626471110460746133581170401453),(486,68916815340722098231640220),(487,344406966300766749261929531172105787703446),(488,616566985831122729758635704488),(490,1121528813870317752),(493,119857237680263),(497,626466575550026989830371754123),(499,102815948316811),(500,810742502202245148),(501,58639839069355527435075730),(503,8264983604474263158880),(504,623997043402050974995499638963),(505,842274297670320275),(508,7158165463548002771082),(509,1062978719843737770),(510,569519521387309359251695526038),(511,1080962878159519856),(512,8855306451275415355552),(514,76471642491632745759178816),(516,986391134678106251),(518,1026919682966642856),(519,15033966766),(523,16107962542),(529,1835182),(534,138554572243023),(537,138554572914812),(540,4766918444009721899057965327253660),(541,309519165923762284773637333018),(542,15033909344),(543,16242229475),(544,16242262243),(545,15705358563),(546,981883686357368922),(547,626455997486016870419141066920),(548,1697973063901700118),(553,41875732786451682312077987517155360936),(557,103367622207080622914215958),(559,76171513983568989845381297),(565,1544784702047756310),(566,1004420927289303104),(570,6789212565475876470904),(571,4908922547125590342974219367334092),(573,41875712506515238360736286024773591214),(574,67706967183905982870986904),(575,623995229164649726269585440902),(576,9335151511563211866289),(578,134156727894211),(580,623995230861970862932915314838),(582,15772475614),(583,1117024664621465768),(584,1080992019110232232),(585,9335169527061300125869),(586,74962256325246109491724454),(590,69520355917831526730317998),(592,76473561164708137047490754),(595,76471679376112044857458838),(597,15772401871),(598,1080962878159519841),(601,1035937327380496551),(606,7505115550093248009750285254524978),(607,8781690634856765464745),(610,15772426447),(611,128657693171867),(613,1044962122311065775),(617,1053939631262097546),(618,869297544702107808),(622,1135039063399415980),(623,1080994218401956012),(624,9150454359204419666040),(625,8929093430319905046642),(628,16107651184),(630,16107815098),(640,76473524077542662844252320),(643,8670811988390934077609),(653,136904298954967),(654,15772401839),(659,981870491076845706),(668,1139540462862344379),(670,1139544311555596466),(671,131956429144110),(676,1117027414004367540),(678,869298094457921712),(688,76171514204269013838307544),(709,247613398103490317664657686534),(713,3481969),(714,3547423),(716,3547417),(720,188568324751382),(723,842273746773524627),(725,8781582527024694870155),(729,8412584591307564245127),(733,1076465875802390574),(737,1080944184179867760),(744,27808651554922487624187926),(747,190770569625670),(750,34760196396652087829258262),(754,12765709898993713274909),(755,190767348006934),(777,134702725243050),(795,101167352135815),(803,127008023109834),(808,1103514963975757970),(816,1117015867252736089),(826,3039579),(831,1026919683100868776),(832,1135030266030686301),(866,864771402066083904),(874,65893393987040003142942866),(875,16175128798),(879,1135006073687965820),(882,31133086873890274500886550),(898,1573046),(905,9187577558973266985127),(942,8265123215508995563547),(944,9187347846252058771629),(946,15503966415),(947,309517351944682982885281710102),(959,136353267253361),(962,16980418748),(1004,3383655),(1006,95668988403846),(1010,1139516821147631786),(1015,36573843430029008950460454),(1016,37782879876059934434238486),(1017,131956832206950),(1020,69519986937908557633470598),(1021,999917328870326343),(1026,828762948495417479),(1029,1094478076094898346),(1030,1071978770997559367),(1032,131953878376506),(1034,131954281029696),(1040,4464621031976212299832),(1041,37783396483988588098945080),(1043,7121276478999942758446),(1048,999917328870269063),(1051,1121520015226888345),(1054,58639839069350577686372486),(1055,71939498793112749145948328),(1056,3383643),(1057,3579078226249221644314),(1059,9335079445721964413122),(1060,1139531664957218976),(1061,1076465869292830766),(1063,3449175),(1064,9298028306845622304814),(1065,3383639),(1070,1139516820342284448),(1076,1080987620593745966),(1080,1491118),(1081,8228094636420488282251),(1083,810743601982406702),(1087,869297544769192109),(1088,133606032556210),(1090,67706745750898610778406958),(1093,1062978718233223343),(1094,14899863727),(1099,3416411),(1100,34759975017706604842237978),(1104,1044962120432017583),(1105,1035945575462789254),(1106,616567892451844588970341572791),(1109,1523886),(1110,1040432130981970062),(1111,104576695564619044209549341),(1112,284758853980834210783664201807),(1113,1573038),(1114,130857387450534),(1116,783706608773414958),(1119,1035923583082487942),(1121,8781519474430888452238),(1123,869297544702107818),(1124,16711983288),(1125,842274297670189203),(1126,842274297670213779),(1129,1071985917487980717),(1131,3088747),(1135,3383667),(1143,999912928475013255),(1144,102816753819802),(1146,8633918497494601515146),(1147,13872496542212319518776),(1148,1657391190910009447),(1156,12765628834750780792858),(1159,1071985919098314891),(1161,16107815009),(1162,126457662546022),(1167,3481963),(1168,1071960626908471438),(1170,1139516821147566234),(1173,122060489121946),(1174,1139544860908855483),(1175,14020088508102268911676),(1178,71938244396500788295458962),(1180,131954280882240),(1181,1040449725315760270),(1185,8302034753245739712664),(1187,8818512056613516525702),(1188,1076465875802513472),(1189,74962293218737005958824136),(1190,8412728726839155589314),(1197,5111783787408652626005325860470984),(1198,7084382989751668965434),(1199,132507124932784),(1200,9002983991055238496320),(1201,71939277531271850311139392),(1202,75264635363109006095352008),(1203,1121515066820534441),(1206,1094477526070509718),(1208,1094477526070542490),(1210,869297544030929050),(1214,131953072922670),(1219,136905573990569),(1221,1094498968359362743),(1224,70730351792736862400528588),(1227,13356005721448725102666),(1230,1094477526137757862),(1232,1121502422705299632),(1233,1099011914909311159),(1234,869295345343209638),(1235,136905573728345),(1237,35063091988392191936053318),(1241,1139539913106481325),(1246,1035925232752582790),(1248,842273747780214938),(1251,1121523865061089449),(1252,1121523315305275561),(1255,123709353738286),(1256,67103352950434546278785162),(1258,9298276039463032750258),(1259,1067475172176052429),(1260,1094478076094898330),(1261,869297544769175725),(1262,616567892894588977933727752392),(1264,113261375529006),(1268,1044962122311327951),(1271,1121502422705299616),(1274,76170591776981236353024093),(1277,1139516821147680944),(1281,12618090910408166268950),(1285,1135041812513890484),(1294,116009685147786),(1297,846779546028163211),(1298,1013428126947156118),(1302,15369764977),(1303,1058448728716075162),(1305,134706416558269),(1307,3579078226249758515226),(1308,133605831155925),(1310,8892402596458196713614),(1312,71938244450550581296488618),(1317,869295895300276381),(1328,9298023808193931911324),(1329,6899906535768877908119),(1330,873796744135131270),(1331,69521425950599287017750671),(1332,69521425950599287017750662),(1334,1094498968963571890),(1336,16175055023),(1337,1040432681274695830),(1338,39549157744366023161490262293113553030),(1339,1040455773166624934),(1340,15369437304),(1341,1049460773398061206),(1344,968374537145409671),(1347,1080944184179867745),(1348,4908892835657731691631724427624587),(1349,999919527356743773),(1352,76171182144862937689718954),(1359,131956429291584),(1362,1139516820879220912),(1364,864790096045736000),(1365,564559297937638673671957897362),(1376,4827778044664619290737872855204008),(1379,9335169527061367193780),(1383,113262583488576),(1384,72844938756707061037490322),(1385,58035339234529919429312576),(1390,123159128309824),(1392,102816283992218),(1394,8486466149785069477952),(1395,102816753819818),(1397,1071958427885191337),(1399,16108003425),(1400,136355549659256),(1402,139104395583661),(1403,833262149740863630),(1406,74961998034795331998515350),(1407,15503966383),(1408,132506722099376),(1418,1139547611231781052),(1420,3394610780564324139034),(1424,16308920494),(1426,1121502422369714342),(1432,1121502421899878560),(1433,75264635363083714307678375),(1436,1121523865061171383),(1437,869295345141883040),(1443,1139516820946280621),(1446,8929061902373466046630),(1447,71938244396500787288752267),(1448,299615645461891783585207615510),(1449,963853893275631759),(1453,15101190319),(1461,71939498851661743459262606),(1463,69520060747404500412448832),(1464,1116991675178483832),(1465,7121276479000144109688),(1466,12765628834200420999194),(1468,13355924648408021327914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1319549 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231c11c812f16e1 0xfba051c1a30312 0x7d40c282371226 0x3bc578812f1502) (w 0x223402181a30516 0x35e016801508fa 0x162207ac32f0ef1 0xb4021828b0146)) (q (w 0x24bc54581488147 0x23e448a41098976 0x12ec084864b0b26 0x74025803701ea) (w 0x4bc117811f032a 0x3207ac2410462 0x4741e081770f62 0x46408f8117039a))) (q (q (w 0x45e54080f103ea 0x4be296843702d1 0xbba099c4bb0266 0x22bc28b8797066a) (w 0x1f043bb86870a5a 0x190c42088df0266 0x3d408b41098212 0x4a207ac24116b6)) (q (w 0xf2207ac0f516b6 0x190c07285711516 0x18b446f80370b2a 0x23425e81950b86) (w 0x6fc118822f00ea 0x47c0fa81f90362 0x3d43e8809307fe 0x1dfa049c2410032)))) (q (q (q (w 0x93404987cf16b6 0x35c07480a3051e 0x24e0168043002a 0x2144270807302d9) (w 0xa4414a824d0346 0xb40c080430126 0x5341cc88228127 0x21440e683ff035e)) (q (w 0xa0c0cf8b6f16e6 0x84c10681fd0302 0x35e256814c8147 0x2f40f683bb02fd) (w 0xc744ba8239019a 0x3360a8829301de 0x28c109820d01ae 0x9440ab40d7802e))) (q (q (w 0x8340fe80d7049e 0x2dc206bc0170426 0x28c06b84e1019a 0x24c1068213002e) (w 0x2752049c02d002a 0x7044ce8191118e 0x110c04982790b12 0x1002016c02d0a3a)) (q (w 0xae0e0802b027a 0x7e401582df00cd 0x8540de81c10112 0x662015c015005a) (w 0xa43d88473086e 0x73408e83ff00e6 0xac021811f16e2 0x7e408c81b50362))))) (q (q (q (q (w 0x8540de81c10112 0x105a015c015005a 0x4f445f8025144a 0x9610a808903f2) (w 0x9414a80eb082d 0xb410a802b0a3a 0xcbc04b4025802a 0x13a401288ab00aa)) (q (w 0x3a43f94025804a 0x9740a082968057 0xb627989e914ee 0x110401682df13c1) (w 0xb600a8025091a 0xb601682df0df5 0x22d410984bf00f5 0xb4096807d09ea))) (q (q (w 0xb6012848d0882 0x11fa033c21305f1 0x22c4ea807705d6 0x9bc090847b011a) (w 0x16240e084f50912 0x9401688ab091a 0x40128aff002a 0x961068a4a802b)) (q (w 0x85432b83951041 0xd2c4ed84b903fa 0x94c09080ed158e 0xb637f86fb08e6) (w 0xb437d84ab13c1 0x1bdc00a82df0dda 0xd241e7402d85be 0x13641ad87e503da)))) (q (q (q (w 0x2b1c1a5810b13b6 0x1e1409081ab01da 0x13bc034408984a6 0x5401685890112) (w 0x1a614f83ca805b 0x12ac22181651316 0x202c1b8823b0072 0x94c01685890382)) (q (w 0x834151402d802a 0x94c0dd8103088e 0xe403481648127 0x202c221823b0a52) (w 0xb404981350382 0x231a016c01504a6 0x1a6129834b0312 0x1f1c3bd88b10f35))) (q (q (w 0x4943bf40938f16 0x28c04987cc8147 0x161425c88ef0056 0x1984077814f019e) (w 0x94c240852b0122 0x2a1c442402b80b2 0x56c0c0802b010e 0x4dc0f98059118e)) (q (w 0xa41a58183051a 0x1e1401681a3033e 0x1612015c01504a6 0xbb41fa847713ae) (w 0x194401580e9078a 0x4dc2a281f300b2 0xd2c24080290306 0x1e14146819f0346)))))) (q (q (q (q (q (w 0xae00a802d04a6 0x19841828913024d 0x30c1fa835c8127 0xcc27b809301d2) (w 0xd6c0ff80b50b12 0x84c56384470356 0xac4fd854d042a 0xb400a82530f0a)) (q (w 0xbdc0d185068057 0x299a049c2530926 0x1f9405a81ed0692 0x84c56381ab06b6) (w 0x13dc03489fb0a9a 0x24c12987850b12 0x13541a54069887e 0x94c034802b0526))) (q (q (w 0x54016843f0126 0x13ac57a8ac08057 0x111a034c1bb034e 0x14f40c88151134a) (w 0x16240e0880b0886 0xb4034802b0a3a 0xae00a82530f0a 0x11ac22d402d9156)) (q (w 0x24e109883e80d3 0xb42c484f709d9 0x29c4016402b8056 0xb7c168402b8056) (w 0x1402016c02b0eca 0xa4c148834b0426 0x1a2051c2a504a6 0x195c34986ef00f2)))) (q (q (q (w 0xde437f86fd0cee 0x5cc04482df0dda 0x54015848d0b12 0x22ac01680eb01d2) (w 0xb405188aa805b 0x2bfc00a802b091a 0xb601586d70056 0x20f2034c1bf01e1)) (q (w 0x4e048801300b2 0x2260fa81850471 0xa6405ac1510405 0x6fc0f5815f032e) (w 0x33e0148088819b 0x8da06bc5dd0ead 0x9d440a40ed84b2 0x25b2078c02d0032))) (q (q (w 0xf8a07ac1c10ff2 0x1772081c23d04b6 0x60c569411787c2 0x3e40de4121847e) (w 0xe441cc87470cba 0x40c0aa83e2824b 0x8ec0df80fc8207 0x22c2d34127847a)) (q (w 0x5740df823e8253 0x1d245ba87448267 0xd6416741358ea6 0x22ca09cc353055a) (w 0x3c60788a71005a 0x65a09cc13914d1 0x13ac0d2813b823e 0xf40058a888293))))) (q (q (q (q (w 0x53e5118126807b 0x24ac093803d0479 0x49e5728744807b 0x2d202fc05f0539) (w 0x2d60cd819d0286 0x55615584cd0941 0xf4a0abc48b138d 0x252a0b4c99105e6)) (q (w 0x5ae18583110c8e 0xe2a0b6c22912c9 0x242200fc01f0036 0x2cc20b9c4bb05d2) (w 0x265a0bfc22512ce 0x3f449a418185ca 0x6020c5c0bb016e 0xed20c0c5eb123e))) (q (q (w 0x23d2091c4f50246 0xf9c006418d8016 0x6a612883548333 0x1f920d5c2e30b15) (w 0x19fa0dcc2530daa 0x50c1b341bd8346 0x2a0404580fc8387 0x2b9c0fb408b83f6)) (q (w 0x7e20e7c3a50052 0x161c0e7811f15d6 0x3fc00d819c839f 0x2920f3c1bf03e2) (w 0xb3443940a58036 0xa8424242018b0e 0x81e17a8374840b 0xb6a104c537130d)))) (q (q (q (w 0x109c2b2420b85a6 0x8861db842a843f 0x244008824d0171 0xa40fb8b25066e) (w 0x85c02b80991192 0x57410e828480af 0x896129845e843b 0x50c1b785070881)) (q (w 0x29cc0fd831f0052 0x652113c12d09ea 0x8a60ad80c114c6 0xc3a116ca7b0921) (w 0x13ac51e425d837e 0x2f605e82f084bf 0x98e001800b0121 0x2d3a137cb390059))) (q (q (w 0x28403842718016 0x37c06e836503ae 0x2c11e823b0062 0x20dc00a40318176) (w 0x38c2eb8134802b 0xbd41bb4071862e 0xb941de869900e2 0x1d5a038c2b9092e)) (q (w 0xc22050c3350612 0x11c422085570892 0x2d4442580f681bb 0x7f445982df0eaa) (w 0x1a6407c865d00f2 0x9c02781aa81bf 0x26c24f80b311ee 0x166448f88970c62))))))) (q (q (q (q (q (q (w 0x178c2ef85db10a6 0x1e419d8a0306be 0x16844068374804f 0x2ac37287450832) (w 0x52c013874911e2 0x10dc06f84eb033a 0x77c3ac89a30eae 0x1d3408681110422)) (q (w 0x1d4c38287410d86 0xc4c221875103fa 0x1e402a87231166 0x9e34c80f90cba) (w 0x5d411e80ab0dc9 0x86c5548ad3032a 0x212c3aa8b510eb2 0x1d3c01380b509d6))) (q (q (w 0x22cc16f80550e46 0x1e43a881fd0e0a 0x9e34c80f90cba 0x844027c5bb0169) (w 0x1d3c01383950eb2 0x22cc16f80550e46 0x9e07c865d0e0a 0x106c0ff804b1241)) (q (w 0x8fa04dc387128e 0x2aa40df809b00c2 0x3ec034821115a6 0x15439187430256) (w 0x26e38288b3023e 0x10dc3aa84731355 0x1d6c3a9850b0a5a 0x4840ae8191030a)))) (q (q (q (w 0xadc19a8061046e 0x1d5c4e8838715fa 0x76c3a581c50826 0x1d64115812503be) (w 0x1d4408f838f0136 0x1a407c81bf025a 0x1d0c459812b01f6 0x2ce02a87230e0a)) (q (w 0x8fa06fc05512b9 0x6fc08f80df15a6 0x22cc09580fb00d2 0x15439187050e86) (w 0x117420d87fa81bf 0x1d4c17384370e8a 0x17cc1d588410fb2 0xf84421842105ba))) (q (q (w 0xe84184874b0eae 0xc7c04d855d073a 0x1d4408c86990e9e 0x1d2405580b3025a) (w 0x3e405b867d017e 0x251c02a872300d2 0x1d0c07d80df00c2 0x26e45987050256)) (q (w 0x210c20d82e50e89 0x5ac4a140e381e2 0x1d0c3a7839f129a 0x11cc3aa83870826) (w 0x29a41c682b70fde 0x4b43a881190826 0x3e40fe80b70166 0x1d6406f8061128e))))) (q (q (q (q (w 0x47c04d8aa90422 0x22cc09580fb00d2 0x15439187050e86 0x38c10e875281ef) (w 0xc2421f80f70e96 0x2aa410881df03b6 0x1843a4867d0136 0x1a405580bf016e)) (q (w 0x1d0c07d80b301be 0x4b409580550e46 0x26e38288b3023e 0x5f41a0880b087d) (w 0x57444581cf096e 0x1d3c16e82e50ea6 0x2bc42140b38b0e 0x41c09583ae816f))) (q (q (w 0x5441f3825903fe 0x6d402380b481bf 0x169c0fd81f901fa 0x2702071c15b0b0e) (w 0x47c0c28aa90316 0x37c0e780e30256 0x15439187430e9e 0x3de2c387051166)) (q (w 0x37c1238527047d 0x35a06fc58702a2 0xe4c0f186810612 0x197400981831382) (w 0x3ec50e83f900b2 0x7bc03a812b0e8e 0x10740f880df1552 0x1c8c3a5874908da)))) (q (q (q (w 0x22cc08f874300aa 0x28451b40d78e0a 0x28602a8723022e 0x2841c7839112c1) (w 0xe8c11f867d0156 0x37c06b815b0766 0x1d3c03a81ef03e2 0x1d1c02a87230e86)) (q (w 0x1d2c3a4846d083a 0x35e38288b3023e 0x1140e7825f1029 0x154391874f02b6) (w 0x7fa07ec7051166 0x262c554844311a6 0x1d5c16e833503be 0x45c05b8a370142))) (q (q (w 0x3e432e80790726 0x3f407d81bf03ee 0x35c07b867d015e 0x1d0c095812d023e) (w 0x22cc34c80550e46 0x10743a385870e0a 0x2863a5874908da 0x2d41d7804501fd)) (q (w 0x7e42d380e3036a 0x2b4a05bc58703f6 0x6d40f3822301b2 0x154391874303da) (w 0x35e2c387051166 0x228423780dd0eb1 0x2d4013821103be 0xebc00d802302ba)))))) (q (q (q (q (q (w 0x1c1405b80750b0e 0x1d0c02a87231166 0x205205ac1fd0e9e 0x440a381431602) (w 0x2d4362801303aa 0x37c07c865d0726 0x11b43a380d703ea 0x1c8c4598705016e)) (q (w 0x16ac3a7874300aa 0x1c8c236841d0142 0x1d2c2c388b300aa 0x4420c8adc8023) (w 0x2860df80a68023 0x29e15b88a115c9 0x1d5a05acad30179 0x225c1e3406380c6))) (q (q (w 0x1d5c18d833b0ba6 0x7c40e081270166 0x1c8c1008247025a 0x161c38288b300aa) (w 0x104c3a38415015a 0x2de00884110e92 0x167c1f2824b00c5 0x95c07287590eb6)) (q (w 0xfac03a834d0482 0xa4554820f0766 0xe8c33e80af016e 0x233440286c502b6) (w 0x15439187430e9e 0x1d1c38288b30d32 0x4420887490826 0x1d4c1728b1880c7)))) (q (q (q (w 0x1d6c0ae80af07ca 0x95412b80a10cfa 0x18dc09380130122 0x1c8c0da816103ee) (w 0x1c14459869900aa 0x1d2420a80ad0826 0x19f206bc0110822 0x1d3c0cc80b7015e)) (q (w 0x1d2434c80550e46 0x2de55480110822 0x92405b80c90d89 0x1c8c03180d715a6) (w 0x161c38288b300aa 0x1d5c093889880c7 0x1d3c02c81c5044e 0x1c1445980550e46))) (q (q (w 0x2ac2088749082a 0x104c3a38759072a 0x2de205bc65d0022 0x11c421a855711ae) (w 0x8c01388a108de 0x1b1409581fb0036 0x1d4c1ca82e5016e 0x52c0ae815b0eb2)) (q (w 0x76c10881df11e2 0x15439181b515ce 0x2b42c387051166 0x10443a484130e8e) (w 0x3e432e81fd0022 0x8040f58246816f 0x68449c40c98b0e 0x161c362812b032e))))) (q (q (q (q (w 0x3245698011015a 0x1c1403180b71552 0x32602a87231166 0x1d6c09383e51631) (w 0x2cc055812d0cfa 0x8fc0fd825904b6 0x3240df81ff0142 0x18c05b8aa915a6)) (q (w 0x1c1445980550e46 0x1d2420a80ad0826 0x81a031c0110822 0x1e43a9839505ca) (w 0x19740ae80a70eb2 0x3e408281470436 0x161c34c80550e46 0x1d242098747015a))) (q (q (w 0x22cc03180110822 0x69449c40b38e0a 0x18c08f80b30446 0x22cc3a18011015a) (w 0x52449c40118e0a 0xb943a9815d00c7 0x22cc02a87230636 0xdf41bb40b38e0a)) (q (w 0xcec05985d5109e 0x22cc08f899d0eae 0x2ce02a87230e0a 0x2b94053814500f5) (w 0x22cc3a380b30e86 0xfcc36240a78e0a 0x2840f940b3808e 0xebc1d486c5037e)))) (q (q (q (w 0x1c8c38288b3023e 0x2cc38240b780aa 0x15439188b302b6 0x132c19188a28167) (w 0x2cc1b58389064e 0x2dc0ad815d0882 0xef405387451096 0x47c4ce801105be)) (q (w 0x15439187051166 0x2ce53281f4814f 0x7e402d88ef01fd 0x56c008874303ea) (w 0x1c8c38288b3023e 0x8d415740c980aa 0x17418040d7837e 0x35c0fa40d9817e))) (q (q (w 0x2674008815b0192 0x1c8c38288b3023e 0x29e053874900aa 0x18e05b80630e89) (w 0x29e05388b30e0a 0x1c8c053815d00c5 0x18e38288b300aa 0x5243aa83a9159d)) (q (w 0x22cc02a872302b6 0x7e404686c50e0a 0x1c8c08f806300d2 0x18e38288b300aa) (w 0x2bc0d9843b0ea9 0x1d6c33e8a610482 0x40c178814f03e2 0x1a643a1874f047e)))))))) (q (q (q (q (q (q (q (w 0x1c8c0ad80030e0a 0x1a62053c8b300aa 0x95c20240b78ece 0x1c8c05b875b0193) (w 0x2b4449c40b780aa 0x19f405b82390052 0x1d3c05380ab0176 0x56c00587050e86)) (q (w 0x1d445980550e46 0x28cc1bd8960816f 0xdc1eb82ef0212 0x1ec0d981950eaa) (w 0x7c43ad8a610482 0x2f411f8103029e 0x1d3c05b87490182 0x4438286990e86))) (q (q (w 0x56c001831700c6 0x37645980550e46 0x40c1638a610451 0x30401e80bd047e) (w 0xf60ad800b0006 0x1c401988ad0ea1 0xf43a4833b014e 0x1c143a780dd0e8e)) (q (w 0x1c8c0ad80630022 0xf63ab88b300aa 0xb5c05d80ed1551 0x8e2053c0550e46) (w 0x2f602a87230192 0x1d6c3f884090e91 0x6c4053867d017a 0x18c3828699007a)))) (q (q (q (w 0x22cc02a872302b6 0xe0c0ce403d80ea 0x56c0f88029032e 0xb8448740c989e2) (w 0x13c4064823f0066 0x1c143a7803d0ea6 0x154391815b00c6 0x604457403d9166)) (q (w 0xcec1fe87468193 0x19d41e340dd866a 0x10dc17280dd0a32 0xec3a482850ea6) (w 0xc5c00880ab0182 0x6c4539843f0ea2 0x56c3ab803d03ee 0x1c1445980550e46))) (q (q (w 0x37413988ae81bf 0x10dc18b80110d32 0x1c144598a730ea2 0x440c9803e81bb) (w 0x1d0c0a7802902f6 0x1c140ad81f70006 0x15439180630e9e 0x97c3aa403f9166)) (q (w 0xfc16e8037132e 0x10dc3ad8629123e 0xa40be80cb0ea6 0xc3a1814f14c2) (w 0x40c0ad82f103ee 0x15439180630e9e 0x1c144598a730ea2 0x2ccc0ca403f8eae))))) (q (q (q (q (w 0xff43ac82c704be 0x145419a852b0a5a 0x3743a4803f0a32 0x5f40658753086e) (w 0x53c3ad867d14c2 0x1d0c06f810305e2 0x2c00183170022 0xa40d88a730ea2)) (q (w 0x56c3ab803d03ee 0x18c3a787051166 0x1d2201ec0550e46 0x8fc060803f816e) (w 0x22cc0ad87050382 0x1d4a06ec0550e46 0x7040fb80dd0a3a 0x22cc02a8723007a))) (q (q (w 0xf603180110e0a 0x1644c581330885 0x2674362812d143a 0xcec0384063864a) (w 0x36c3a3875301bb 0x1b143a8843f00d2 0x154391812b025a 0xf418b87051166)) (q (w 0x1b1206fc757077a 0x1543918069011a 0x1d4427a846e80d3 0xc4c3a9844101ba) (w 0x154391801b0046 0x1d1c05987571166 0x1d0c03180df00d2 0x1c1445980550e46)))) (q (q (q (w 0x7dc38240b3807a 0x3743a340e38166 0x70406f81f881bb 0x15439180b301c6) (w 0x7e438240b38e0a 0x4ac46586c481bf 0x154391803d01be 0x36206fc7051166)) (q (w 0x29206cc0bf0266 0x6c18980d71292 0xc5c06c86c50256 0x1c8c45987050022) (w 0x1b1409581f500aa 0x37c031806901b2 0xc5c01e80b30e92 0x1c1445980550e46))) (q (q (w 0x269c2e8403d8022 0x1a6008858880c7 0xf616f803d1096 0x7dc09581bf01f5) (w 0x64403440a583f2 0x153c1a240b39166 0xf407c80550e46 0x37e12c825c81af)) (q (w 0x1d2c1bb8b5b024d 0x17442f48393109e 0x1d1c03c88b30bca 0x1a6401e80f90cba) (w 0x78429440e387ca 0x1d24071833b0eae 0x8fc05580bf00c2 0x84455480df0cfa)))))) (q (q (q (q (q (w 0x2f43ad80d70eb2 0x26c07d87470166 0x7ec095812d023e 0x22cc02a87230e86) (w 0x18601e80110e0a 0x2bc19d85e70bc9 0x1c8c38281c10eae 0x1a6432e807900aa)) (q (w 0x1e601e80f90cfa 0x4445989490b11 0x1c406d87528137 0x15439183bd0676) (w 0x26c3a240718e8a 0x7ac4598027008e 0x6fc3a180ff007a 0x2bfc02a87230e0a))) (q (q (w 0x11e459801100c2 0x155c2398a710ea9 0xf40fe80111166 0x2ce3a780b48137) (w 0x6d40f582df009d 0x22cc382803d00c2 0x13e3a780550e46 0x22cc1d08a71153d)) (q (w 0xd8c3a940b58022 0x50c318850711be 0x2d43ac822b0136 0x7c418838f066a) (w 0x1d440238747009e 0x6fc07f875715fe 0x1840d881c1036a 0x22cc02a87230e86)))) (q (q (q (w 0xf407c80110e0a 0xfd41fb826c803f 0x11e1eb88f1029e 0x11c3a4813901b9) (w 0x89c3a880f10e96 0x15439187430e9e 0x2c00180110e0a 0x1143a280370066)) (q (w 0x3e418f801f1166 0xb52023c757007a 0x11c1138753087e 0x22cc00f80f90e9e) (w 0x1543918705007a 0x8b405a8560808f 0x3243a482c707ae 0x1d543a98751086e))) (q (q (w 0x57c0d980cb09ea 0x7ac530817d0cfa 0x1d0c11f814f05e2 0x2c00180110d32) (w 0x1d5c0228745006e 0x40c3ad82111552 0x56c4b880470436 0x1d3c382803d1166)) (q (w 0x154391801f0066 0x10dc0648962808b 0x202c11b87570076 0x1a6412f89210eaa) (w 0x19f445687510022 0x7ac05e875b014e 0x11457b8705033a 0x1c8c00f815b007a))))) (q (q (q (q (w 0x32023c8b300aa 0x1d3c3a4804715ce 0x56c01e804515ee 0x22cc02a8723003e) (w 0x1c140ce81eb0812 0x1c8c00f815b007a 0x11e02288b300aa 0x53c0f58a610329)) (q (w 0x3040598103047e 0xc38287430e9e 0x56c573804515ee 0x1c8c01e88b3003e) (w 0x1e43a3404f80aa 0x8fc17881390eb6 0x443a789710206 0x1c14456800b0006))) (q (q (w 0x56c01e804515ee 0x13dc02a8723003e 0x18602787491166 0x7ac09c80270e8d) (w 0xc01e80110382 0x1c1402288ad0016 0x154391801f02b6 0x1e602788b309ee)) (q (w 0x8e43ad82410875 0x2ec33e8079017a 0x13c3a480610156 0x11c275884b0eaa) (w 0xf40228af705be 0x154391801f02b6 0x91c55440479166 0x13c41898ae703d6)))) (q (q (q (w 0x11457b80470ea6 0x154391801f02b6 0x7e01e87051166 0x28411f80330d89) (w 0x7c0f680550e46 0x9a022c03d0e0a 0x7bc07c836d16a6 0x13d401e8705003e)) (q (w 0x2bda013c8b300d2 0x1d240ad80b7008a 0x1d1c0468a6d0d8a 0x1c8c4c5805d004e) (w 0x1c1400f81ed00aa 0xb7c425806d007a 0x22cc03484f10ea6 0x30457b803e808f))) (q (q (w 0x1b140ad823f008a 0x1543918129011a 0x1c1400f81ed03de 0x1d4c16f884b007a) (w 0xfe459806909e2 0x1c401380d90e91 0x1d5c01f874704c6 0x13d40368751008e)) (q (w 0x3e400f806909ee 0x22cc3828011007a 0x131a008c0550e46 0x7e193832109de) (w 0x29d2013c30b05fd 0x42003c00d000e 0x55c15a400d8592 0xf608f82228023))))))) (q (q (q (q (q (q (w 0xec013403f8436 0x161c1ab89b30432 0x161c5b5819a804f 0x116127800c8077) (w 0x2c5421280a30019 0x11e12d81d10b0a 0x21fa027c0450471 0x11c030c00d002e)) (q (w 0x85c00640478382 0x7dc12d81d1158e 0x2b42168ae100b2 0x744063858480d3) (w 0x1a4030825b077e 0x2b8402381130822 0x101c074884880c3 0x1c64f780a280d3))) (q (q (w 0x82c26c82df03d1 0x12542138415091e 0x7ac2c384410ec2 0xf6c2098179051e) (w 0x1c42128585074e 0x33412d80690822 0x5e41d3828f07b6 0x1a403884250b0a)) (q (w 0x18402384110b0e 0xcbc056404784b6 0x18602a80010e72 0xa9433f83b9145d) (w 0x1e1442e80711676 0x84c0e9407984a6 0x83409b81b68137 0x1e1401483cd0372)))) (q (q (q (w 0x133c02340a384a6 0x10942c280a30222 0x26c000841100f2 0x25203cc06104a6) (w 0x1a41cd8071004a 0x105404d807901d2 0x18412980010822 0xa3a012c0ad048a)) (q (w 0x1a6021809b019e 0x9341e688510079 0x1dc4021806904a2 0x940ac80170f76) (w 0x9603082df0822 0x4042a48145138d 0x2e44968261035a 0xa442538425084e))) (q (q (w 0x104c208882713f6 0x94c4e788710002 0x18416f80250e02 0xb1401389a0807b) (w 0xf4088810b008e 0x94380887104a6 0x416f8411082a 0x4434402580c2)) (q (w 0x57c025402785be 0x68c1cb88c3023e 0x15ac00b84150b0e 0x9c012815900c2) (w 0x15ac00b81a8807b 0x11e012815900c2 0x1c608a824d00d1 0x2bc0b989a300d5))))) (q (q (q (q (w 0xf940e684511192 0x10e41e6807707d2 0x11c03883ff088a 0x5c0138043007a) (w 0x184012856b02b2 0x105400c80ad0002 0x67c52040178822 0x822012c151049e)) (q (w 0x3ac21140279472 0xd1c50583d4807b 0x211c21482da808f 0xffc0ed81f680c3) (w 0x11408f87b50052 0x4ac3b4814e808b 0x384165406b808a 0x8340ff83fe80f3))) (q (q (w 0x1a204ac11f00f2 0x2542e18039013a 0x4ac022806b001a 0x1160fc80398f6a) (w 0x65c575817507fd 0x85c016406b83b6 0x2764398095801a 0x27403585870129)) (q (w 0x11601c815b008a 0x76c109824f07fd 0x1143b480a5001a 0x26c012883e808b) (w 0x2aac4d0802d0b0e 0x340fd81bf036a 0xe43da8769008a 0x88c01280928073)))) (q (q (q (w 0x84c00640258b0e 0x834006404587fe 0x5440274045808a 0x11601c81ed008a) (w 0x21fc1ff404f83ea 0x13c08f800d049a 0xac006404f808a 0x1ae2c384f50057)) (q (w 0x2aac3aa82750d5d 0x6d40f8806b032e 0x2843da8769009e 0x2aac006404f8072) (w 0x1da4019819500d7 0x24e11e82390f6a 0x6c0ca85b30019 0x6d40f8809314ca))) (q (q (w 0x1da4050804f0472 0x262a027c0390f6a 0x26740968a1d0886 0x1a04ac15b02ba) (w 0x1da4006824d1186 0x1e02781510f6a 0x61c111807b0055 0x1143b48007031e)) (q (w 0x20c0094007809e 0x6c53285c30116 0xe43b4815b031e 0x6fc0da806a8027) (w 0x1da43da819b03ea 0x13c0038013008a 0x170c03c800c8027 0x56c00380130256)))))) (q (q (q (q (q (w 0x32003c04f008a 0x7d41178013851e 0x13c00381910312 0x78c1ff4007808a) (w 0x7d408f8b3300f2 0xe43b48a650b86 0xae02280070086 0x2aac0ee822f0329)) (q (w 0x6c0fa81b50052 0x10c01580050042 0x11401c87b50ed2 0x1e6a015c00d000e) (w 0x88c3448169115e 0x2aac12887d100a2 0x18ac0e3800d124a 0xbf43e384370a2a))) (q (q (w 0x1ed43b487bf087e 0x1abc015815b0016 0x8c40da81b10f9a 0x28cc295877b03ea) (w 0x48a027c045133a 0x3ba035c9c90536 0x2cc404f826313ba 0xb640a2800d04a2)) (q (w 0x1ac02785650ac6 0x56c01c87b50752 0xe602280070056 0xe401480430019) (w 0xe602281f50f6a 0xe40ad800b0125 0x1140fa81b50056 0x2ccc30983fe8073)))) (q (q (q (w 0xe408f800d0086 0x114003802b02b6 0x27bc22f82948057 0x23c5604039842e) (w 0x83403840458b0e 0x5441278302809f 0x1ae2c38043033e 0x134c0b287610391)) (q (w 0x9aa038c23d0476 0x2cec08f80e7133a 0x4203cc2150dbe 0x24401b8315073a) (w 0x6c02584dd004e 0x65428e806d09ee 0x34c06a803f032e 0x2d3459d8aab00f2))) (q (q (w 0x16c0a4826b04d2 0x232433f811f03f2 0x13dc21940118ee2 0x7040798145032e) (w 0x19fc08f81490022 0xd3404840119192 0x27c07780278742 0x282c0068b3b04a2)) (q (w 0x3cc0a081f90036 0x394489875c807f 0x27d42b8864f0b2a 0x9415e842b0032) (w 0xf6415482510482 0x146c0484025806e 0xde20b801b01d6 0x299401b80250021))))) (q (q (q (q (w 0x14411782310552 0x27ec147816d12b6 0x27240bf81450916 0x6fc0e0810b0132) (w 0x6c0f88075036a 0x14ac59c81ed1192 0x1bc024401180fe 0x276c021824f02de)) (q (w 0x6d400880258cfe 0x460f688c90036 0x232400d81b50049 0xcc492402583da) (w 0x105a019c7dd0092 0x6d40198a0b004e 0x44012809903da 0x6e0e081bf0036))) (q (q (w 0x68c0ee89fb007d 0x70400880250036 0x460f681b5037e 0xb641f8401b801a) (w 0x7040798491055a 0x68433f4025836a 0xce0da81490366 0x3201bc1bf0109)) (q (w 0x6d401b803b8076 0x6c0df829903e2 0x8bc0c48012807f 0x3402181bc8027) (w 0xdc2c48013032a 0xa640f881ed036a 0x4e01f801b037e 0xea01bc09907a1)))) (q (q (q (w 0x4c00e81f1036a 0x3201dc1ed1192 0x15c29f403f802e 0x21c16f81c11166) (w 0xfc009808d0076 0x2aac01a81948077 0x15c4648417006b 0x6d40df81c1001a)) (q (w 0x7b400e800903e2 0xfe009808d010e 0x10342c2814500c1 0x16244928071094a) (w 0x58c1f280628093 0xcec057804903ca 0x8c03a86ef0186 0x1bf44e780190076))) (q (q (w 0x19dc04686ed0382 0xb7c11289ef01d2 0x7401f88c9006a 0x7b40f880130012) (w 0x2782011c1bf036a 0x70404080250262 0x137a024c2df0df6 0xf4c18681790946)) (q (w 0x162402483f50b0a 0x15c01d82250046 0xb7c4e78351010e 0x7401f88c9006a) (w 0x6d40f681f10012 0x6fc009808d0382 0x19dc1c780b08047 0x8c41288565114a))))))))) (q (q (q (q (q (q (w 0x27ec14781e502c6 0x1bf437683510046 0x70416f8019139e 0xd401d808d00ea) (w 0x2400e803f1192 0x6d40f681f10026 0x32004c00d037e 0x56c01940138236)) (q (w 0xe741d680908047 0x11c01b800c8067 0x8c0e081b50026 0x7c400481ed1192) (w 0x232401a800c8027 0x6fc0da81ed001e 0x6e00d81f10012 0x6c375801312f9))) (q (q (w 0x8e20580308037 0x159200dc2df0035 0x3141104027804e 0x4c0018417082a) (w 0x232400880350036 0x6fc0f88009001e 0xc60da81ed0382 0x29dc49d82fb0881)) (q (w 0xdc01e8090806f 0xc41478145004a 0xc0e080f30072 0x4401a801b0026) (w 0x7c4004800f1192 0x4e0df81b503da 0x10341d1803d01dd 0x94c14889fb1192)))) (q (q (q (w 0xcc01180ee8063 0x42c0a28b39060e 0x232400780030062 0x8e129829113f6) (w 0x24442383f5057d 0x105406288370856 0x4401a80130046 0x7c40da81bf0382)) (q (w 0x6c004800f0006 0x2600681ed1192 0x3e10d848701e5 0x3c0fc802f03b1) (w 0x6d40e0867f0436 0x1ac207400f8012 0x19fc04d84228023 0x440da82530f0a))) (q (q (w 0x1a451680068027 0x54a00dc2df0a7e 0xa3c00d81bb034e 0x19200dc011036a) (w 0x161c21181a70292 0x12ec0974023845e 0x1f454887b1039a 0x1b7c08e807708ea)) (q (w 0xbe0d885870cfe 0x1c01781a30275 0x105c0da81c10b0e 0x6c120822f0046) (w 0xfea003c0130022 0x145421b87b302ba 0x209c2aa863111be 0x11a416f83990f62))))) (q (q (q (q (w 0x1cc0d7844d089e 0x47403b814d16e2 0x7ac10a82130cfe 0x6c42c3800703fa) (w 0x4c00881b50382 0x85c53c800e800f 0x4400980070a9e 0x13c08f83c2800f)) (q (w 0x29e4008c87f0846 0x85c0038b250a9e 0x1c00881f48027 0x7340bb87b48023) (w 0x9240998185009a 0x1eec08c858700b2 0x114422589a3023a 0x1ec43dc810f022a))) (q (q (w 0x9c40d38aee8037 0x6c07d815b047e 0x7dc0fa85870482 0x9dc43f87630c6e) (w 0x1bd40b08451089e 0x224147401b85be 0x1e8c16f86f50036 0x4600980070022)) (q (w 0x2bbc2c381a712bd 0x44c3d182df104e 0xa1c11c40138022 0x83403580450406) (w 0x44009840f0426 0x44084007800e 0x1c21e800700aa 0x85c53c83c28023)))) (q (q (q (w 0x70c5a640138a9e 0x23c4101401b827a 0x94c01c4023827e 0x4dc068402f93de) (w 0xa04375811f0086 0x32018c019001a 0xe841374033918e 0x541318141005a)) (q (w 0x14fc45c8877015a 0x6400680010502 0x442c440158042 0x54010c4f716b6) (w 0x1640198239049e 0x7bc018800d0fca 0xc60f8823f03e2 0x14fc00a84c50319))) (q (q (w 0x7c400082810dd6 0xc4127823304a6 0x5600c800d049a 0x138c0e6817709c1) (w 0x25415986df04fe 0xac096811f145e 0x8cc127824d002a 0x34000824104a6)) (q (w 0xc40f781f10232 0x40f7803100a6 0x2b40084015801a 0x2c94018c02d0057) (w 0x240184033801a 0x540194031801a 0x15404b40158062 0x3401580151156)))))) (q (q (q (q (q (w 0x47c014401582b2 0xa60fc81f70086 0x84c016806b01a1 0x1dd4014820d042e) (w 0x340ac80150042 0x1e05680068057 0xc60068159005a 0x1e0ac80070019)) (q (w 0x12cc29c801d003d 0x1d944ba8453137a 0x103410b89db0216 0x85c08589db06fe) (w 0x7c253800e803f 0x7dc59081b5000e 0x1bd4018821703f2 0x4140802b0dd6))) (q (q (w 0x640068159002a 0x22ac0108728800f 0x1540068159000e 0x3a413389ee800f) (w 0x2a40408024802b 0x6610b89a1093a 0x47c09581370081 0x10c014800903ea)) (q (w 0x7e200fc2171192 0x5c405c40098012 0x1dc44040218142 0x7044b881710046) (w 0x262a011c1db027e 0x28402e80210632 0x8c4ec400b8016 0x860e081f703f6)))) (q (q (q (w 0x17c036846501e9 0x1400581fb0042 0x240fa40058382 0x1600285888013) (w 0x1a000c0010019 0xac40aa400b865a 0x8e19780068043 0xda2010c2a70041)) (q (w 0xfd41ed40258422 0x46008802c8053 0x4600880170059 0x43400882170035) (w 0x120c12180668037 0x42015c011042e 0xac00d40138026 0x59c0ca84f88037))) (q (q (w 0xc00e85890042 0x814013821f114a 0x7e45a6805b0a6a 0x29e40038317164a) (w 0x4c01582170a9e 0x444d08265154a 0x8c00587a88007 0x2e01184e8800f)) (q (w 0x2bfa00ec011005e 0x4a00bc8ab002e 0x443b089a1049a 0xb7c01186fa8043) (w 0x85c0058009025a 0x7c00c40238022 0x66011800b0022 0x7dc21380050189))))) (q (q (q (w 0x3c1598141138e 0x93c1268021066e 0x2401180190516 0x153c53c801d0016) (w 0x22aa002c011042e 0x26841328013023e 0x27ec14a8003154a 0xe0088217000a)) (q (w 0x940098b470395 0x4410b83670036 0x26f401485848017 0x10345a38179124a) (w 0x1c4c09e85430026 0xc005800904a6 0x5410b854f14f2 0x159a001c011000a))) (q (q (w 0x1094214858908c2 0x4f4096837f0b0a 0x85c004802f04a6 0x2600180050022) (w 0x2600480170005 0x27ec132802b0025 0xc00489a1154a 0x1c0088217000a)) (w 0x681590002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h31 h55 h59 h61 h79 h95 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s1319549 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1404,Z2368,Z3784⟩,⟨Z531,(R u63 (R u31 Z1573 31) 63),Z2681,Z3951⟩,⟨(R u82 (R u65 Z866 65) 82),Z1901,Z2892,Z4033⟩,⟨Z1129,Z2207,(R (R Z3225 u125 125) u128 128),Z4113⟩⟩,⟨⟨(R u65 Z128 65),Z1433,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3830⟩,⟨Z604,(R u98 (R u65 Z1695 65) 98),Z2727,(R Z3970 u79 79)⟩,⟨Z949,(R Z2006 u104 104),(R (R Z2960 u123 123) u125 125),Z4049⟩,⟨Z1212,Z2255,Z3463,Z4132⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1500,Z2539,Z3868⟩,⟨Z664,Z1779,Z2762,Z3986⟩,⟨(R u82 Z1000 82),Z2093,Z3003,Z4065⟩,⟨Z1274,(R (R Z2297 u47 47) u61 61),Z3619,Z4155⟩⟩,⟨⟨(R u65 Z450 65),Z1539,Z2627,Z3929⟩,⟨Z723,Z1855,Z2804,Z4017⟩,⟨Z1069,(R u98 Z2154 98),(R (R Z3118 u123 123) u128 128),Z4086⟩,⟨(R u82 Z1331 82),Z2333,Z3722,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1413,Z2374,Z3791⟩,⟨Z548,Z1644,Z2692,Z3957⟩,⟨(R u82 Z903 82),(R u40 (R u34 Z1916 34) 40),(R (R Z2909 u104 104) u128 128),Z4037⟩,⟨Z1159,(R Z2220 u123 123),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4119⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1444,Z2474,Z3839⟩,⟨(R Z617 u68 68),(R u98 Z1732 98),Z2733,(R Z3974 u79 79)⟩,⟨Z953,Z2010,(R (R Z2964 u123 123) u125 125),Z4053⟩,⟨Z1223,Z2261,Z3495,Z4137⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z1519,(R u34 (R u18 Z2561 18) 34),Z3876⟩,⟨(R Z694 u16 16),Z1790,Z2782,Z3994⟩,⟨(R Z1021 u68 68),Z2103,Z3015,Z4069⟩,⟨Z1285,Z2306,Z3635,Z4160⟩⟩,⟨⟨Z460,Z1548,(R Z2642 u123 123),Z3935⟩,⟨Z819,Z1872,(R u127 Z2840 127),Z4021⟩,⟨Z1075,(R u98 Z2161 98),(R Z3123 u128 128),Z4096⟩,⟨(R u31 Z1347 31),Z2345,Z3737,(R u31 Z1347 31)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1424,(R u127 Z2411 127),Z3805⟩,⟨(R Z560 u79 79),(R (R Z1655 u95 95) u128 128),Z2696,(R Z3962 u79 79)⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2920,Z4041⟩,⟨Z1168,Z2229,Z3333,Z4123⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R (R Z2486 u104 104) u128 128),Z3858⟩,⟨Z628,(R u98 Z1740 98),(R Z2748 u125 125),(R Z3978 u79 79)⟩,⟨Z963,(R u40 (R u8 Z2027 8) 40),Z2977,Z4057⟩,⟨Z1235,Z2267,Z3517,Z4142⟩⟩,⟨⟨(R u65 Z434 65),Z1529,(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z704,Z1796,Z2789,Z4004⟩,⟨Z1051,Z2114,(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨Z1311,Z2317,Z3661,Z4164⟩⟩,⟨⟨(R Z509 u66 66),(R u63 (R u31 Z1560 31) 63),Z2647,Z3939⟩,⟨(R (R Z827 u72 72) u79 79),Z1886,(R u127 Z2847 127),Z4025⟩,⟨(R u82 Z1107 82),(R (R Z2191 u47 47) u59 59),(R (R Z3200 u61 61) u64 64),Z4102⟩,⟨Z1381,Z2356,Z3756,Z1381⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1428,(R u127 Z2422 127),Z3826⟩,⟨(R u4 Z585 4),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3966 u79 79)⟩,⟨Z917,(R u40 Z1959 40),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨(R Z1179 u95 95),Z2242,Z3439,Z4128⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1495 u95 95) u125 125),Z2513,Z3862⟩,⟨Z651,Z1763,Z2753,Z3982⟩,⟨Z970,Z2067,Z2995,Z4061⟩,⟨Z1265,Z2273,Z3613,Z4150⟩⟩,⟨⟨(R u65 Z443 65),Z1534,(R (R Z2616 u55 55) u59 59),Z3923⟩,⟨Z718,(R u98 Z1839 98),Z2799,Z4011⟩,⟨Z1059,(R u98 Z2145 98),Z3111,Z4077⟩,⟨(R u82 Z1323 82),(R Z2327 u125 125),Z3716,(R u82 Z1323 82)⟩⟩,⟨⟨Z519,(R u63 (R u31 Z1568 31) 63),Z2665,Z3944⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,Z2855,Z4029⟩,⟨(R u82 Z1115 82),Z2198,Z3221,Z4109⟩,⟨(R (R Z1392 u95 95) u123 123),Z2361,Z3762,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1407,Z2369,Z3786⟩,⟨Z541,Z1606,Z2682,Z3952⟩,⟨(R u18 (R Z900 u2 2) 18),Z1903,Z2898,Z4034⟩,⟨(R u31 Z1140 31),Z2214,(R (R Z3226 u125 125) u128 128),Z4115⟩⟩,⟨⟨(R u65 Z129 65),Z1437,Z2462,Z3833⟩,⟨(R Z612 u68 68),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2729,(R Z3971 u79 79)⟩,⟨Z950,(R Z2007 u104 104),(R (R Z2961 u123 123) u125 125),Z4050⟩,⟨Z1213,Z2256,Z3467,Z4134⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1504,(R u34 (R u18 Z2551 18) 34),Z3873⟩,⟨(R Z666 u79 79),Z1780,Z2767,Z3987⟩,⟨(R u82 Z1007 82),Z2096,Z3004,Z4066⟩,⟨Z1277,(R (R Z2299 u47 47) u61 61),Z3620,Z4156⟩⟩,⟨⟨(R u65 Z452 65),Z1540,Z2630,Z3931⟩,⟨(R u31 Z736 31),Z1860,Z2805,Z4018⟩,⟨Z1070,(R u98 Z2157 98),(R (R Z3119 u123 123) u128 128),Z4090⟩,⟨(R u82 Z1332 82),Z2337,Z3724,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1414,Z2375,Z3792⟩,⟨Z554,Z1646,Z2693,Z3958⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R (R Z2910 u104 104) u128 128),Z4038⟩,⟨Z1161,(R Z2221 u123 123),Z3317,Z4120⟩⟩,⟨⟨Z194,Z1446,(R (R Z2482 u104 104) u128 128),Z3840⟩,⟨Z618,(R u98 Z1735 98),Z2736,(R Z3975 u79 79)⟩,⟨Z960,(R u40 Z2019 40),Z2965,Z4054⟩,⟨Z1226,Z2262,Z3496,Z4138⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z1520,(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨(R (R Z695 u6 6) u16 16),Z1791,Z2783,Z3996⟩,⟨Z1023,Z2106,Z3016,Z4070⟩,⟨Z1286,Z2309,Z3639,Z4161⟩⟩,⟨⟨Z471,Z1551,(R Z2644 u123 123),Z3936⟩,⟨Z822,Z1874,(R u127 Z2841 127),Z4022⟩,⟨Z1076,(R u98 Z2163 98),Z3177,Z4097⟩,⟨Z1369,Z2348,Z3738,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1425,(R u127 Z2414 127),Z3806⟩,⟨(R Z561 u79 79),(R (R Z1656 u95 95) u128 128),Z2697,(R Z3963 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨Z1174,Z2230,Z3335,Z4124⟩⟩,⟨⟨(R u65 Z231 65),Z1481,(R (R Z2487 u104 104) u128 128),Z3859⟩,⟨Z633,(R u98 Z1742 98),(R Z2750 u125 125),(R Z3979 u79 79)⟩,⟨Z964,(R u40 (R u8 Z2031 8) 40),Z2978,Z4058⟩,⟨Z1256,Z2268,Z3524,Z4144⟩⟩,⟨⟨(R u65 Z437 65),Z1530,Z2594,(R Z3919 u79 79)⟩,⟨Z711,Z1798,Z2793,Z4006⟩,⟨Z1053,Z2115,(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨(R u82 Z1316 82),(R Z2323 u125 125),Z3682,Z4165⟩⟩,⟨⟨(R Z510 u66 66),(R u63 (R u31 Z1562 31) 63),Z2652,(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R u127 Z2849 127),Z4026⟩,⟨(R u82 Z1109 82),(R (R Z2193 u47 47) u59 59),(R (R Z3201 u61 61) u64 64),Z4105⟩,⟨(R Z1388 u95 95),Z2357,Z3758,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1429,(R u127 Z2425 127),Z3827⟩,⟨(R Z588 u16 16),(R u98 (R u65 Z1689 65) 98),(R (R Z2722 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨Z935,(R (R (R Z1984 u7 7) u47 47) u55 55),Z2947,Z4046⟩,⟨(R Z1180 u95 95),Z2250,Z3458,Z4129⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1496 u95 95) u125 125),Z2525,Z3863⟩,⟨Z652,Z1766,Z2755,Z3983⟩,⟨(R u18 Z972 18),Z2076,Z2997,Z4062⟩,⟨Z1267,Z2275,Z3614,Z4152⟩⟩,⟨⟨(R u65 Z446 65),Z1535,(R (R Z2619 u55 55) u59 59),Z3924⟩,⟨Z720,(R (R Z1850 u68 68) u104 104),Z2800,Z4012⟩,⟨Z1063,(R u98 Z2148 98),Z3112,Z4078⟩,⟨(R u82 Z1325 82),(R Z2328 u125 125),Z3718,(R u82 Z1325 82)⟩⟩,⟨⟨Z522,(R u63 (R u31 Z1569 31) 63),Z2678,Z3945⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,Z2859,Z4030⟩,⟨(R u82 Z1119 82),Z2200,Z3222,Z4110⟩,⟨(R (R Z1393 u95 95) u123 123),Z2363,Z3763,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1410,Z2370,Z3787⟩,⟨Z542,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2690,Z3954⟩,⟨(R u82 Z901 82),Z1905,(R (R Z2906 u104 104) u128 128),Z4035⟩,⟨Z1156,(R Z2217 u123 123),(R (R Z3227 u125 125) u128 128),Z4117⟩⟩,⟨⟨(R u65 Z130 65),Z1438,Z2465,Z3835⟩,⟨(R Z615 u68 68),(R u98 Z1730 98),Z2730,(R Z3972 u79 79)⟩,⟨Z951,(R Z2008 u104 104),(R Z2962 u123 123),Z4051⟩,⟨Z1215,Z2257,Z3488,Z4135⟩⟩,⟨⟨Z342,Z1510,(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨Z671,Z1782,Z2768,Z3988⟩,⟨(R u82 Z1009 82),Z2100,Z3010,Z4067⟩,⟨Z1280,(R (R Z2300 u47 47) u61 61),Z3632,Z4157⟩⟩,⟨⟨Z455,Z1541,Z2633,Z3933⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1866,(R u127 Z2834 127),Z4019⟩,⟨Z1072,(R u98 Z2158 98),(R (R Z3120 u123 123) u128 128),Z4092⟩,⟨Z1337,Z2339,Z3733,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1421,Z2377,Z3801⟩,⟨Z558,Z1649,Z2694,Z3960⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),(R (R Z2911 u104 104) u128 128),Z4039⟩,⟨Z1162,(R Z2222 u123 123),Z3325,Z4121⟩⟩,⟨⟨(R u1 Z213 1),Z1447,(R Z2484 u128 128),Z3841⟩,⟨Z620,(R u98 Z1736 98),Z2739,(R Z3976 u79 79)⟩,⟨Z961,(R u40 (R u8 Z2020 8) 40),Z2966,Z4055⟩,⟨(R Z1231 u72 72),Z2265,Z3500,Z4139⟩⟩,⟨⟨Z406,Z1527,(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨Z699,Z1794,Z2787,Z3998⟩,⟨Z1038,Z2109,Z3017,Z4071⟩,⟨Z1288,Z2311,Z3641,Z4162⟩⟩,⟨⟨Z472,Z1552,(R Z2645 u123 123),Z3937⟩,⟨(R (R Z824 u72 72) u79 79),Z1880,(R u127 Z2843 127),Z4023⟩,⟨(R u18 Z1081 18),Z2170,(R (R Z3198 u61 61) u64 64),Z4098⟩,⟨Z1370,Z2349,Z3739,Z1370⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1426,(R u127 Z2416 127),Z3808⟩,⟨(R Z563 u79 79),(R (R Z1657 u95 95) u128 128),Z2699,(R Z3964 u79 79)⟩,⟨(R u82 Z914 82),(R Z1955 u104 104),(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨(R Z1176 u95 95),Z2233,Z3339,Z4126⟩⟩,⟨⟨(R u65 Z232 65),Z1490,Z2488,Z3860⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),(R Z2751 u125 125),(R Z3980 u79 79)⟩,⟨Z966,Z2064,Z2992,Z4059⟩,⟨Z1262,Z2269,Z3561,Z4146⟩⟩,⟨⟨(R u65 Z440 65),Z1532,Z2597,Z3921⟩,⟨Z713,(R u98 Z1827 98),Z2794,Z4008⟩,⟨Z1057,(R u34 Z2126 34),(R (R Z3094 u59 59) u64 64),Z4075⟩,⟨(R u82 Z1319 82),(R Z2325 u125 125),Z3683,Z4166⟩⟩,⟨⟨Z512,(R u63 (R u31 Z1563 31) 63),Z2654,Z3942⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R u127 Z2850 127),Z4027⟩,⟨(R u82 Z1113 82),(R (R Z2195 u47 47) u59 59),(R Z3203 u64 64),Z4107⟩,⟨(R (R Z1389 u95 95) u123 123),Z2358,Z3759,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1430,(R Z2430 u79 79),Z3828⟩,⟨Z592,(R u98 (R u65 Z1692 65) 98),(R (R Z2724 u55 55) u61 61),(R Z3968 u79 79)⟩,⟨Z938,Z2002,Z2948,Z4047⟩,⟨(R Z1181 u95 95),Z2252,Z3460,Z4130⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1497 u95 95) u125 125),Z2537,Z3864⟩,⟨Z654,(R Z1768 u36 36),Z2757,Z3984⟩,⟨(R u82 Z997 82),Z2077,Z2998,Z4063⟩,⟨Z1268,Z2276,Z3616,Z4153⟩⟩,⟨⟨(R u65 Z447 65),Z1536,(R (R Z2620 u55 55) u59 59),Z3925⟩,⟨Z721,Z1852,Z2801,Z4014⟩,⟨Z1064,(R u98 Z2151 98),Z3113,Z4080⟩,⟨(R u82 Z1328 82),Z2329,Z3719,(R u82 Z1328 82)⟩⟩,⟨⟨Z525,(R u63 (R u31 Z1571 31) 63),Z2679,Z3946⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4031⟩,⟨(R u82 Z1120 82),Z2203,Z3223,Z4111⟩,⟨Z1394,Z2365,Z3764,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1412,Z2371,Z3789⟩,⟨Z546,Z1643,Z2691,Z3955⟩,⟨(R u82 Z902 82),(R u40 (R u34 Z1906 34) 40),(R Z2907 u128 128),Z4036⟩,⟨Z1158,(R Z2219 u123 123),(R u127 Z3260 127),Z4118⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1439,Z2468,Z3837⟩,⟨(R Z616 u68 68),(R u98 Z1731 98),Z2732,(R Z3973 u79 79)⟩,⟨Z952,(R Z2009 u104 104),(R Z2963 u125 125),Z4052⟩,⟨Z1217,Z2259,Z3489,Z4136⟩⟩,⟨⟨Z345,Z1516,(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨Z690,Z1789,Z2781,Z3992⟩,⟨(R u82 Z1011 82),Z2102,Z3013,Z4068⟩,⟨Z1282,(R (R Z2302 u47 47) u61 61),Z3633,Z4158⟩⟩,⟨⟨Z459,Z1542,(R Z2641 u123 123),Z3934⟩,⟨Z815,Z1867,(R u127 Z2837 127),Z4020⟩,⟨Z1074,(R u98 Z2160 98),(R (R Z3122 u123 123) u128 128),Z4094⟩,⟨Z1341,Z2342,Z3735,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1423,Z2380,Z3803⟩,⟨(R Z559 u79 79),(R (R Z1654 u95 95) u128 128),Z2695,(R Z3961 u79 79)⟩,⟨(R u82 Z909 82),(R u98 Z1938 98),Z2912,Z4040⟩,⟨Z1167,Z2223,Z3328,Z4122⟩⟩,⟨⟨(R u65 Z221 65),Z1478,(R (R Z2485 u104 104) u128 128),Z3854⟩,⟨Z622,(R u98 Z1739 98),(R Z2747 u125 125),(R Z3977 u79 79)⟩,⟨Z962,(R u40 (R u8 Z2021 8) 40),Z2968,Z4056⟩,⟨(R Z1234 u72 72),Z2266,Z3505,Z4140⟩⟩,⟨⟨(R u1 Z414 1),Z1528,(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z701,Z1795,Z2788,Z4000⟩,⟨Z1044,Z2112,Z3071,Z4072⟩,⟨(R u18 Z1299 18),Z2315,Z3644,Z4163⟩⟩,⟨⟨Z489,(R u63 (R u31 Z1557 31) 63),(R Z2646 u123 123),Z3938⟩,⟨(R (R Z825 u72 72) u79 79),Z1881,(R u127 Z2846 127),Z4024⟩,⟨(R u82 Z1103 82),Z2172,(R (R Z3199 u61 61) u64 64),Z4100⟩,⟨Z1375,Z2354,Z3745,Z1375⟩⟩⟩,⟨⟨⟨Z88,Z1427,(R u127 Z2420 127),Z3809⟩,⟨Z565,(R u34 (R u1 Z1663 1) 34),Z2700,(R Z3965 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R Z1177 u95 95),Z2239,Z3341,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R Z1494 u95 95),Z2499,Z3861⟩,⟨Z650,Z1746,(R Z2752 u125 125),Z3981⟩,⟨Z967,Z2065,Z2994,Z4060⟩,⟨Z1264,Z2271,Z3570,Z4148⟩⟩,⟨⟨(R u65 Z441 65),Z1533,(R (R Z2615 u55 55) u59 59),Z3922⟩,⟨Z716,(R u98 Z1828 98),Z2795,Z4010⟩,⟨Z1058,(R u34 Z2128 34),(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨(R u82 Z1322 82),(R Z2326 u125 125),Z3684,Z4167⟩⟩,⟨⟨Z513,(R u63 (R u31 Z1566 31) 63),Z2656,Z3943⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R u127 Z2852 127),Z4028⟩,⟨(R u82 Z1114 82),(R (R Z2196 u47 47) u59 59),Z3220,Z4108⟩,⟨(R (R Z1390 u95 95) u123 123),Z2359,Z3760,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1432,Z2435,Z3829⟩,⟨Z598,(R u98 (R u65 Z1694 65) 98),(R (R Z2726 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨Z948,(R Z2005 u104 104),(R (R Z2959 u123 123) u125 125),Z4048⟩,⟨Z1210,Z2254,Z3462,Z4131⟩⟩,⟨⟨Z244,(R (R Z1499 u95 95) u125 125),Z2538,Z3866⟩,⟨Z663,Z1777,Z2761,Z3985⟩,⟨(R u82 Z998 82),Z2080,Z3001,Z4064⟩,⟨Z1273,Z2281,Z3617,Z4154⟩⟩,⟨⟨(R u65 Z449 65),Z1538,Z2624,Z3927⟩,⟨Z722,Z1854,Z2802,Z4016⟩,⟨Z1065,(R u98 Z2152 98),Z3117,Z4084⟩,⟨(R u82 Z1329 82),Z2332,Z3721,(R u82 Z1329 82)⟩⟩,⟨⟨Z530,(R u63 (R u31 Z1572 31) 63),Z2680,Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),Z1900,Z2886,Z4032⟩,⟨Z1126,Z2205,(R (R Z3224 u125 125) u128 128),Z4112⟩,⟨Z1401,Z2367,Z3765,Z1401⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
