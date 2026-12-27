import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2253604 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 868387) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357598865) (lf 113813212455051) (lf 66527500640313)) (node (node (lf 25839664226311) (lf 868442) (lf 25839664226311) (lf 25839664226311)) (lf 15637749897) (lf 63227757748243) (lf 3457327)) (node (lf 14161240211) (lf 3691421747) (lf 50033349713947) (lf 3342691)) (node (lf 972865490711134356) (lf 12617908384) (lf 108807751456828358694338600) (lf 86871619387416))) (node (node (node (lf 13355786375) (lf 126455514972206) (lf 13355786375) (lf 13355786375)) (lf 1859747) (lf 14027432077) (lf 134156258083004)) (node (node (lf 96217938927759) (lf 16108003440) (lf 96217938927759) (lf 96217938927759)) (lf 7315234859) (lf 14564368595) (lf 3522875)) (node (lf 17044108140563) (lf 7852204085) (lf 6510338135) (lf 3244397)) (node (lf 87421711769739) (lf 125358554317000) (lf 1630362445917274154) (lf 136349643374616))) (node (node (node (lf 5033271307) (lf 136351656640566) (lf 5033271307) (lf 5033271307)) (lf 30239724199943) (lf 113813011087502) (lf 3514795)) (node (lf 82208726765350394861289480) (lf 1360113478899417126) (lf 119311441748119) (lf 3162443)) (node (lf 84023517438318590189256710) (lf 12282380454) (lf 106390194929471083827036192) (lf 3342709)) (node (lf 8117414157133615890572) (lf 118211393151111) (lf 13577380161132188991568) (lf 136349911810076))) (node (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8486322024707362447522) (lf 114912858316945) (lf 3440927)) (node (lf 1204243) (lf 11879702701) (lf 53332287234073) (lf 3490135)) (node (lf 118209782145159) (lf 172627352502314) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 87971601760398) (lf 15638012103) (lf 1666395641519816786) (lf 136350046027806)))) (node (node (node (node (lf 1204363) (lf 933923) (lf 1204363) (lf 1204363)) (lf 10805813401) (lf 6241755211) (lf 136905641238745)) (node (node (lf 43433863553039) (lf 827488) (lf 43433863553039) (lf 43433863553039)) (lf 7181017131) (lf 118211795902611) (lf 3359031)) (node (lf 15944596496403) (lf 3691405331) (lf 12765570287405265141786) (lf 3457383)) (node (lf 50029859676187) (lf 1441952) (lf 132506789404841) (lf 100065759117336))) (node (node (node (lf 11208417415) (lf 136351119769646) (lf 11208417415) (lf 11208417415)) (lf 1482915) (lf 8707854109071898132620) (lf 8658034785)) (node (node (lf 113810124955787) (lf 16644874360) (lf 113810124955787) (lf 113810124955787)) (lf 11879686315) (lf 14832836821) (lf 3309885)) (node (lf 47830836387863) (lf 16443154611) (lf 6376087631) (lf 3375473)) (node (lf 86871821664394) (lf 56630687899719) (lf 62129722712109) (lf 95667980976156))) (node (node (node (lf 2885902347) (lf 15435874371) (lf 2885902347) (lf 2885902347)) (lf 88858040197222780681601030) (lf 62128917192783) (lf 3244303)) (node (lf 97316511015053) (lf 97318524510351) (lf 118761685926038) (lf 3457359)) (node (lf 87421443301511) (lf 31339772813337) (lf 15302680738) (lf 3449251)) (node (lf 18144022421519) (lf 1035941177416278150) (lf 13577380161131920359472) (lf 100066161770526))) (node (node (node (lf 86321394720907) (lf 14362083414) (lf 86321394720907) (lf 86321394720907)) (lf 1384489) (lf 132505178579089) (lf 3178789)) (node (lf 5570224147) (lf 11879702673) (lf 119311441764505) (lf 3391835)) (node (lf 7896026205551422750854) (lf 1548349) (lf 127558852821190) (lf 95667175669776)) (node (lf 18144022470673) (lf 14027399305) (lf 2007157) (lf 12215148598)))) (node (node (node (node (lf 1006706695) (lf 100067235512366) (lf 1006706695) (lf 1006706695)) (lf 1335331) (lf 5436448781) (lf 16712007896)) (node (node (lf 43432789794823) (lf 16107044960) (lf 43432789794823) (lf 43432789794823)) (lf 7181000715) (lf 1744981) (lf 3506487)) (node (lf 117108525670547) (lf 92487031301390908245950482) (lf 53332555816989) (lf 3211625)) (node (lf 2080595987) (lf 811075) (lf 136905372803241) (lf 10201284632))) (node (node (node (lf 40133852274697) (lf 12214550582) (lf 40133852274697) (lf 40133852274697)) (lf 1482925) (lf 12322848423588720623686) (lf 3195139)) (node (node (lf 113811198697607) (lf 136354877866086) (lf 113811198697607) (lf 113811198697607)) (lf 15906250925) (lf 9003002018649834406036) (lf 3195205)) (node (lf 30238650327059) (lf 1499191) (lf 6375989279) (lf 3391859)) (node (lf 85837127663781805736280084) (lf 56630687883271) (lf 16175177901) (lf 10469720092))) (node (node (node (lf 10403029131) (lf 16643981379) (lf 10403029131) (lf 10403029131)) (lf 127005338443943) (lf 53331750395921) (lf 3277079)) (node (lf 114910844559503) (lf 96768768688270) (lf 53332287348821) (lf 3162451)) (node (lf 118207768879239) (lf 66524279136281) (lf 958565) (lf 3416479)) (node (lf 10551960966121102950414) (lf 5973286983) (lf 132506789224625) (lf 10603937822))) (node (node (node (lf 918828891648401546) (lf 14362165334) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825606697) (lf 1080978823225868432) (lf 3309861)) (node (lf 10134659219) (lf 16174686381) (lf 136903762026649) (lf 3318163)) (node (lf 48932092846103) (lf 12685058205) (lf 1908841) (lf 9664413712)) (node (lf 53328528793617) (lf 50033081294923) (lf 13724918087123332661300) (lf 14362632278)))) (node (node (node (node (lf 2617434119) (lf 11677679662) (lf 2617434119) (lf 2617434119)) (lf 811043) (lf 15906480331) (lf 1941725)) (node (node (lf 87420906365067) (lf 15436914790) (lf 87420906365067) (lf 87420906365067)) (lf 94569476931722) (lf 6241853525) (lf 3391803)) (node (lf 954848893111279762) (lf 1482805) (lf 14832803997) (lf 3457387)) (node (lf 6107160603) (lf 1745097) (lf 59930565173323) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 126456051843126) (lf 900812294115631238) (lf 900812294115631238)) (lf 1368103) (lf 114912858267791) (lf 3326211)) (node (node (lf 7600842263877932630150) (lf 16107061360) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1433647) (lf 12617996333166656897094) (lf 3342661)) (node (lf 47830836371463) (lf 1396146674501730326) (lf 106390194929471084095537232) (lf 3539315)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 1974385) (lf 126454307012636))) (node (node (node (lf 13624270987) (lf 13825253454) (lf 13624270987) (lf 13624270987)) (lf 127005875364007) (lf 62127843385361) (lf 3490077)) (node (lf 7674566190327676371080) (lf 26941189365777) (lf 66526426882073) (lf 3359063)) (node (lf 118209782145171) (lf 11511308765289616048152) (lf 2007269) (lf 3441023)) (node (lf 87421577519247) (lf 5436416009) (lf 132506722107568) (lf 126454441230366))) (node (node (node (lf 17043571204107) (lf 786522) (lf 17043571204107) (lf 17043571204107)) (lf 11342766217) (lf 63228026200147) (lf 3309863)) (node (lf 10403111059) (lf 132503030800529) (lf 1117012018828214424) (lf 3514795)) (node (lf 84628054252200188107210760) (lf 1548445) (lf 66527500755017) (lf 131951059927056)) (node (lf 53328528744465) (lf 50033081278475) (lf 2039929) (lf 1335392))))) (node (node (node (node (node (lf 1138823) (lf 1335402) (lf 1138823) (lf 1138823)) (lf 10805829785) (lf 13691871370) (lf 13872528070710125199448)) (node (node (lf 43431850270727) (lf 16107044954) (lf 43431850270727) (lf 43431850270727)) (lf 1400875) (lf 63228026183699) (lf 3506479)) (node (lf 14161436819) (lf 63225610018867) (lf 12765570287955625001034) (lf 3359079)) (node (lf 972865490711134344) (lf 1540272) (lf 108807751488355205353373736) (lf 10200834072))) (node (node (node (lf 10134610055) (lf 11677810734) (lf 10134610055) (lf 10134610055)) (lf 434217) (lf 15906611405) (lf 1056863)) (node (node (lf 113810124972175) (lf 933989) (lf 113810124972175) (lf 113810124972175)) (lf 4094042157) (lf 14832804051) (lf 3178813)) (node (lf 30238247673875) (lf 7852236853) (lf 6510338127) (lf 3309933)) (node (lf 86871888846994) (lf 1630279) (lf 1630361895557480490) (lf 86871887822876))) (node (node (node (lf 1812062219) (lf 14362001475) (lf 1812062219) (lf 1812062219)) (lf 56628540203047) (lf 1712209) (lf 3547567)) (node (lf 82209907429036952849072140) (lf 1360113478899417102) (lf 119311441649815) (lf 3342667)) (node (lf 87421443301523) (lf 12282380438) (lf 1859683) (lf 3252619)) (node (lf 1302559) (lf 127007486173319) (lf 13577380161132188991536) (lf 10603487262))) (node (node (node (lf 15944059559947) (lf 13825359950) (lf 15944059559947) (lf 15944059559947)) (lf 8486285992611741450374) (lf 132505178595529) (lf 3473695)) (node (lf 1812111379) (lf 132503030849709) (lf 66526963769369) (lf 3539287)) (node (lf 6715326495144419672198) (lf 172627352502298) (lf 1612345848116068390) (lf 85771570872336)) (node (lf 87421510402190) (lf 13490512009) (lf 1666395641519816754) (lf 11677319203)))) (node (node (node (node (lf 1335435) (lf 1335410) (lf 1335435) (lf 1335435)) (lf 10805813393) (lf 7315497035) (lf 136905574121688)) (node (node (lf 25840603750411) (lf 1876064) (lf 25840603750411) (lf 25840603750411)) (lf 3154468875) (lf 117661972979858) (lf 3408183)) (node (lf 46731190542357) (lf 7717969971) (lf 1810525) (lf 3506535)) (node (lf 1946378259) (lf 581699) (lf 136904835915977) (lf 10201096216))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 1417385) (lf 1695823) (lf 8657969249)) (node (node (lf 113811198697611) (lf 15435907174) (lf 113811198697611) (lf 113811198697611)) (lf 12684992683) (lf 16443449557) (lf 3350935)) (node (lf 30238247673863) (lf 16443220149) (lf 6376087583) (lf 3457393)) (node (lf 1286173) (lf 56630687948871) (lf 13429720636300764741676) (lf 100066027552796))) (node (node (node (lf 5033385995) (lf 868419) (lf 5033385995) (lf 5033385995)) (lf 88859811084653856798556166) (lf 53331750412305) (lf 3326223)) (node (lf 97316511015049) (lf 97318524477583) (lf 118761685827734) (lf 3490127)) (node (lf 100615985504407) (lf 66524279136309) (lf 827491) (lf 3539321)) (node (lf 17044242358287) (lf 1035945575462789254) (lf 132507057856721) (lf 10603749406))) (node (node (node (lf 95117487743115) (lf 14362124374) (lf 95117487743115) (lf 95117487743115)) (lf 3288670247) (lf 132505178546321) (lf 3195173)) (node (lf 3422773267) (lf 16174686383) (lf 136903762043081) (lf 3490139)) (node (lf 1253401) (lf 4094074909) (lf 127558852821158) (lf 100065222246416)) (node (lf 53328528793629) (lf 15638143177) (lf 66528306159701) (lf 13825064995)))) (node (node (node (node (lf 1543626759) (lf 11677491246) (lf 1543626759) (lf 1543626759)) (lf 319523) (lf 7315628109) (lf 136905574121688)) (node (node (lf 43433863667727) (lf 933984) (lf 43433863667727) (lf 43433863667727)) (lf 90068884478223274941366282) (lf 5973385299) (lf 3522871)) (node (lf 99516339658901) (lf 100617462112403) (lf 53332555767837) (lf 3309929)) (node (lf 50029859659795) (lf 630857) (lf 8855486620552901755048) (lf 10201333784))) (node (node (node (lf 84122371432583) (lf 12214599734) (lf 84122371432583) (lf 84122371432583)) (lf 1876141) (lf 12322848423588720623630) (lf 3227907)) (node (node (lf 113811198828687) (lf 16107044970) (lf 113811198828687) (lf 113811198828687)) (lf 12684992653) (lf 1761367) (lf 3227973)) (node (lf 47830836371475) (lf 31339772698647) (lf 53332555800657) (lf 3424627)) (node (lf 85837127663781805736280076) (lf 98530627489893313900199942) (lf 132507057627309) (lf 10469769244))) (node (node (node (lf 13624254603) (lf 117661569302606) (lf 13624254603) (lf 13624254603)) (lf 100616656707719) (lf 62127843418129) (lf 3490073)) (node (lf 97316510998665) (lf 96768768655502) (lf 53332287348809) (lf 3277139)) (node (lf 118209782161559) (lf 66524279119897) (lf 1876195) (lf 3359103)) (node (lf 10551960965571011592206) (lf 7047028807) (lf 132506990739664) (lf 10603986974))) (node (node (node (lf 918828892453707914) (lf 131955757547606) (lf 918828892453707914) (lf 918828892453707914)) (lf 7046832169) (lf 1728595) (lf 3326245)) (node (lf 10403094675) (lf 132503030833297) (lf 136903761928345) (lf 3375457)) (node (lf 48932092911641) (lf 1548469) (lf 66528037642343) (lf 9664462864)) (node (lf 18143888220177) (lf 58829174317131) (lf 16712114389) (lf 737315)))) (node (node (node (node (lf 4764917767) (lf 11677728814) (lf 4764917767) (lf 4764917767)) (lf 1368227) (lf 13758980237) (lf 1941693)) (node (node (lf 113809185431691) (lf 868453) (lf 113809185431691) (lf 113809185431691)) (lf 1417261) (lf 5973385237) (lf 3440955)) (node (lf 954862087250813074) (lf 4094074931) (lf 14832738461) (lf 3506539)) (node (lf 6107127827) (lf 1745101) (lf 59930565173291) (lf 10201415704))) (node (node (node (lf 900812294652502150) (lf 12214681654) (lf 900812294652502150) (lf 900812294652502150)) (lf 30239724216359) (lf 114363102478534) (lf 3350935)) (node (node (lf 7600842271574514024582) (lf 136355548954736) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 26941189349415) (lf 12617996333166656897046) (lf 3162439)) (node (lf 47832447049751) (lf 1396146124410372118) (lf 106389051217826615441096736) (lf 3178869)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 62129722695761) (lf 10469851164))) (node (node (node (lf 11476885643) (lf 15369617486) (lf 11476885643) (lf 11476885643)) (lf 127005338427527) (lf 62128917192721) (lf 3522845)) (node (lf 7674638247921714299016) (lf 62125695688749) (lf 66526963769429) (lf 3408215)) (node (lf 100615985488007) (lf 4094058523) (lf 1892455) (lf 3473791)) (node (lf 720663361889681550) (lf 7047159881) (lf 1085497268139327664) (lf 10604068894))) (node (node (node (lf 25839664226315) (lf 827482) (lf 25839664226315) (lf 25839664226315)) (lf 15637749927) (lf 63227623530515) (lf 3309867)) (node (lf 12013723795) (lf 16174686353) (lf 51133398278219) (lf 3539297)) (node (lf 119307817394327) (lf 12685058205) (lf 66527500754985) (lf 9664610320)) (node (lf 88521357631641) (lf 58829174300683) (lf 66528306077785) (lf 1335397))))) (node (node (node (node (node (lf 1204359) (lf 16107044899) (lf 1204359) (lf 1204359)) (lf 10805829777) (lf 1679437) (lf 13872528070710125068344)) (node (node (lf 25840603766799) (lf 933978) (lf 25840603766799) (lf 25840603766799)) (lf 3154485291) (lf 102157552558725185994768402) (lf 3522863)) (node (lf 7748434236364146507923) (lf 7717953587) (lf 12765570287955625000986) (lf 3408231)) (node (lf 1269787) (lf 1540256) (lf 136905372803303) (lf 10939990040))) (node (node (node (lf 11208351879) (lf 131953073193006) (lf 11208351879) (lf 11208351879)) (lf 10773348927599370633250) (lf 14832738445) (lf 25636634718)) (node (node (lf 113811198713999) (lf 1876082) (lf 113811198713999) (lf 113811198713999)) (lf 7315267629) (lf 16443416787) (lf 3244349)) (node (lf 17044108140551) (lf 12685058227) (lf 6510338079) (lf 3342701)) (node (lf 86871888846986) (lf 47834058006599) (lf 1941613) (lf 10469269532))) (node (node (node (lf 2885804043) (lf 737347) (lf 2885804043) (lf 2885804043)) (lf 56628003266567) (lf 53331750412365) (lf 3383707)) (node (lf 82209907429036952849072136) (lf 1360113478899384334) (lf 118211661586583) (lf 3359055)) (node (lf 100615582834835) (lf 12282282134) (lf 63229100089443) (lf 3375481)) (node (lf 18144022454295) (lf 127008023044231) (lf 13577312604388730732592) (lf 10940039198))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 8486322021408760414342) (lf 114912858284177) (lf 3490079)) (node (lf 1812127763) (lf 11879702697) (lf 103972048106303450790821912) (lf 3178841)) (node (lf 7895918115861830975622) (lf 172627352436762) (lf 1612345298024710182) (lf 86871082516496)) (node (lf 1318945) (lf 14564335817) (lf 1666395641519685682) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 10805780625) (lf 5167996941) (lf 16712106216)) (node (node (lf 43432789794827) (lf 15435874400) (lf 43432789794827) (lf 43432789794827)) (lf 7181033515) (lf 14228807826) (lf 3424567)) (node (lf 86321931657363) (lf 63225610002451) (lf 53332555817045) (lf 3539303)) (node (lf 1946378251) (lf 614467) (lf 136904835915945) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 113261912113206) (lf 13356032135) (lf 13356032135)) (lf 1482921) (lf 44535523139599) (lf 3162371)) (node (node (lf 96217938911367) (lf 131956831289446) (lf 96217938911367) (lf 96217938911367)) (lf 12685025453) (lf 14564368533) (lf 3547567)) (node (lf 47830433718279) (lf 16443154581) (lf 6376054863) (lf 3482023)) (node (lf 51131384569883) (lf 47834057990151) (lf 13429734148748914294828) (lf 113260167282716))) (node (node (node (lf 5033517067) (lf 16107044931) (lf 5033517067) (lf 5033517067)) (lf 88859811120682653817520134) (lf 62127843434513) (lf 3490065)) (node (lf 97317584773263) (lf 96218744414351) (lf 118211594469526) (lf 3539279)) (node (lf 118208171548823) (lf 31339772715033) (lf 860261) (lf 3187075)) (node (lf 10551960966121102983190) (lf 1646665) (lf 132507057856689) (lf 113260301500446))) (node (node (node (lf 112710479126669) (lf 15369683030) (lf 112710479126669) (lf 112710479126669)) (lf 3825541159) (lf 1080978823360118984) (lf 3227941)) (node (lf 5570256915) (lf 132503030849681) (lf 119311441666201) (lf 3539291)) (node (lf 31337759301653) (lf 4094009373) (lf 127558852591782) (lf 113259361976336)) (node (lf 18144022437905) (lf 15638012041) (lf 66528306159669) (lf 13825761358)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 352291) (lf 14027432139) (lf 2007277)) (node (node (lf 81605370651179753903570950) (lf 16643981408) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 96218878664843) (lf 6241820755) (lf 3277113)) (node (lf 117108525703317) (lf 98968060313746) (lf 53332555702301) (lf 3342697)) (node (lf 2080595979) (lf 11953940565911115726914) (lf 9150634525732254580904) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 1876149) (lf 12322848423588720590862) (lf 3260675)) (node (node (lf 6420178585566483398790) (lf 933994) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 15906349229) (lf 48934106587159) (lf 3260741)) (node (lf 47832446984211) (lf 1396146674501828646) (lf 53332555800609) (lf 3473779)) (node (lf 103914386186389) (lf 98531217785703672605851654) (lf 15906480301) (lf 10469810204))) (node (node (node (lf 10403045515) (lf 13825163342) (lf 10403045515) (lf 10403045515)) (lf 127005875314855) (lf 62128917192777) (lf 3522841)) (node (lf 114910844690577) (lf 96218677297294) (lf 66526963769431) (lf 3293523)) (node (lf 100615985488019) (lf 66524279021593) (lf 1908965) (lf 3383707)) (node (lf 88521357615255) (lf 5973352521) (lf 132506990739632) (lf 10604027934))) (node (node (node (lf 918828892453732493) (lf 14362230870) (lf 918828892453732493) (lf 918828892453732493)) (lf 7046897705) (lf 50033618231379) (lf 3162407)) (node (lf 12013707411) (lf 11879653521) (lf 1117012018962530504) (lf 3440993)) (node (lf 84628054144109948558278664) (lf 12684992669) (lf 62129454243913) (lf 126453501706256)) (node (lf 53328528777241) (lf 58829979623499) (lf 16712114357) (lf 1335386)))) (node (node (node (node (lf 4765048839) (lf 11677769774) (lf 4765048839) (lf 4765048839)) (lf 1400995) (lf 14832771277) (lf 1810621)) (node (node (lf 87420906365063) (lf 1876074) (lf 87420906365063) (lf 87420906365063)) (lf 3288703019) (lf 7852499029) (lf 3473723)) (node (lf 954862087519248530) (lf 7852171315) (lf 121510263619740) (lf 3539307)) (node (lf 6107127819) (lf 1876173) (lf 1630362445917470794) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 131953610063926) (lf 1138699) (lf 1138699)) (lf 56628003282983) (lf 114363102478478) (lf 3449251)) (node (node (lf 1187857) (lf 16643981426) (lf 1187857) (lf 1187857)) (lf 26941189316623) (lf 12617996333166656798742) (lf 3211591)) (node (lf 47832446984199) (lf 100617327796375) (lf 106390194929471084095537184) (lf 3277173)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 62129722695729) (lf 131951865233436))) (node (node (node (lf 13624369291) (lf 126457662455886) (lf 13624369291) (lf 13624369291)) (lf 127005875298439) (lf 101553901283135817486237712) (lf 3359007)) (node (lf 7674638256168252850316) (lf 62125695688745) (lf 53332287332377) (lf 3424599)) (node (lf 118208171532423) (lf 4093992987) (lf 57731273482311) (lf 3506559)) (node (lf 87971601793174) (lf 14027399367) (lf 64329148555347) (lf 131951999451166))) (node (node (node (lf 43431850270731) (lf 1876058) (lf 43431850270731) (lf 43431850270731)) (lf 11879653513) (lf 63228026216531) (lf 3408175)) (node (lf 14161207443) (lf 8855234388183685070992) (lf 51133398278171) (lf 3162467)) (node (lf 119307817394325) (lf 12684992669) (lf 66528037642281) (lf 136349106503696)) (node (lf 88521357631633) (lf 58829979607051) (lf 66528306077753) (lf 15435874339))))) (node (node (node (node (node (lf 1335431) (lf 16107462768) (lf 1335431) (lf 1335431)) (lf 88521223381137) (lf 5436448843) (lf 13872528070709319761976)) (node (node (lf 43432789811215) (lf 16643981402) (lf 43432789811215) (lf 43432789811215)) (lf 58827026571307) (lf 102158438002440724053245970) (lf 3309875)) (node (lf 1220629) (lf 63225475784723) (lf 12765570287955624935450) (lf 3424615)) (node (lf 2080612379) (lf 12617908384) (lf 132506789404873) (lf 95667712540696))) (node (node (node (lf 13355835527) (lf 11677876270) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 15906480269) (lf 8658034801)) (node (node (lf 96217938911371) (lf 16643981413) (lf 96217938911371) (lf 96217938911371)) (lf 7315365933) (lf 14295916693) (lf 3277117)) (node (lf 30238650343447) (lf 12148170901) (lf 6376087639) (lf 3285391)) (node (lf 85772310036618) (lf 56630151028807) (lf 62129722712141) (lf 10940022812))) (node (node (node (lf 5033287691) (lf 786499) (lf 5033287691) (lf 5033287691)) (lf 56628540137479) (lf 53331750412361) (lf 3244301)) (node (lf 82209907429036952849055752) (lf 1360112928808026126) (lf 118761685926086) (lf 3408207)) (node (lf 118207768879251) (lf 100617260679318) (lf 106993846205060452603936802) (lf 3424633)) (node (lf 18144022454287) (lf 963883583378350214) (lf 13577380161132188794928) (lf 95668115193886))) (node (node (node (lf 9887797121271134789642) (lf 14362034262) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 8486322024707295297670) (lf 132505178595473) (lf 3522847)) (node (lf 3422740499) (lf 97318524493969) (lf 136903762043093) (lf 3359067)) (node (lf 7896026202252887867526) (lf 172626681348122) (lf 128108608413863) (lf 10939924496)) (node (lf 18144022470681) (lf 15638077641) (lf 1666395090623021106) (lf 12214255651)))) (node (node (node (node (lf 89070240874630) (lf 16644333688) (lf 89070240874630) (lf 89070240874630)) (lf 725166411895472272) (lf 6241787981) (lf 16712106200)) (node (node (lf 25840603750407) (lf 868448) (lf 25840603750407) (lf 25840603750407)) (lf 58827026554891) (lf 14363025554) (lf 3473719)) (node (lf 99516339626131) (lf 7717937171) (lf 53332555817037) (lf 3178857)) (node (lf 6107144219) (lf 680003) (lf 136905372803273) (lf 117657945423896))) (node (node (node (lf 13745036271623) (lf 117659958689846) (lf 13745036271623) (lf 13745036271623)) (lf 1876137) (lf 44535523106831) (lf 3187075)) (node (node (lf 113810124955783) (lf 15435972710) (lf 113810124955783) (lf 113810124955783)) (lf 11879686285) (lf 14832803989) (lf 3178821)) (node (lf 47832447000599) (lf 1098981675319574676) (lf 6376054815) (lf 3506545)) (node (lf 85837127537679366701088780) (lf 56630151012359) (lf 16175177933) (lf 117658213859356))) (node (node (node (lf 9597722763) (lf 933955) (lf 9597722763) (lf 9597722763)) (lf 100617059377319) (lf 62128917192781) (lf 3162391)) (node (lf 114909770817679) (lf 96768768688294) (lf 1777753) (lf 3211601)) (node (lf 100615582834823) (lf 66524279136297) (lf 893029) (lf 3219847)) (node (lf 10551960966121102983182) (lf 5436416071) (lf 132507057660081) (lf 117658348077086))) (node (node (node (lf 112711552966797) (lf 126458199326806) (lf 112711552966797) (lf 112711552966797)) (lf 7046766631) (lf 941365585509941392) (lf 3260709)) (node (lf 5570453523) (lf 11879686289) (lf 136903762043033) (lf 3244381)) (node (lf 31337759301641) (lf 1423171020843745308) (lf 127008761233574) (lf 117657408552976)) (node (lf 53328528793625) (lf 1663051) (lf 13724904574675183108148) (lf 14362001443)))) (node (node (node (node (lf 4764852231) (lf 117659421818926) (lf 4764852231) (lf 4764852231)) (lf 417827) (lf 14832738507) (lf 2007229)) (node (node (lf 81605370723237347941498886) (lf 15435874405) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 95669055742114) (lf 7852433491) (lf 3326265)) (node (lf 117110136348821) (lf 100067571941522) (lf 12839352759550854397980) (lf 3391851)) (node (lf 50029859659787) (lf 1679561) (lf 9150666052578913616040) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 15369420854) (lf 92919001391241) (lf 92919001391241)) (lf 1026919682631073954) (lf 12322848423038629232654) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 16643981418) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 15906218125) (lf 48934106488855) (lf 3293509)) (node (lf 30238650327047) (lf 1396146674501828630) (lf 70925010313297) (lf 3506547)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 1080994217999302828) (lf 15369207836))) (node (node (node (lf 11476787339) (lf 13825212494) (lf 11476787339) (lf 11476787339)) (lf 100617059360903) (lf 53331750363153) (lf 3391773)) (node (lf 6493974569610265067656) (lf 1450033) (lf 53332287348761) (lf 3342675)) (node (lf 118208171532435) (lf 11511025036863824265240) (lf 1941733) (lf 3408255)) (node (lf 88521357582479) (lf 7047094345) (lf 132506990543024) (lf 15369224222))) (node (node (node (lf 1171471) (lf 136353804124246) (lf 1171471) (lf 1171471)) (lf 11879653543) (lf 63227757764691) (lf 3211559)) (node (lf 14161191059) (lf 16174686377) (lf 977398781112287384) (lf 3490145)) (node (lf 84628054252200188107210772) (lf 1548461) (lf 62129454243881) (lf 9664544784)) (node (lf 53328528777233) (lf 58829979639883) (lf 1117027413064843444) (lf 786467)))) (node (node (node (node (lf 9597689991) (lf 15369355310) (lf 9597689991) (lf 9597689991)) (lf 1466531) (lf 15906513101) (lf 16443613373)) (node (node (lf 113809185431687) (lf 16107044965) (lf 113809185431687) (lf 113809185431687)) (lf 4094009387) (lf 6241820693) (lf 3506491)) (node (lf 1237015) (lf 4094107701) (lf 6510338139) (lf 3178861)) (node (lf 87421711769747) (lf 1876181) (lf 1630362445917470762) (lf 10201481240))) (node (node (node (lf 1006739467) (lf 12214747190) (lf 1006739467) (lf 1006739467)) (lf 56628540153895) (lf 114363102445710) (lf 3482023)) (node (lf 44533509398543) (lf 25841409253391) (lf 12617996332616565440534) (lf 3342663)) (node (lf 84022336846697872777953286) (lf 100617260679318) (lf 106390194929471084095471648) (lf 3309941)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 70926084153393) (lf 10469916700))) (node (node (node (lf 13624500363) (lf 13825294414) (lf 13624500363) (lf 13624500363)) (lf 6715398561535624495238) (lf 132505178595533) (lf 3408159)) (node (lf 7674638256168252833928) (lf 62125695688721) (lf 66526963769417) (lf 3473751)) (node (lf 118209782210711) (lf 3422904347) (lf 1612345848116297798) (lf 3539327)) (node (lf 87971601793166) (lf 14564270279) (lf 63228563054643) (lf 10604134430))) (node (node (node (lf 17043571204103) (lf 15435874394) (lf 17043571204103) (lf 17043571204103)) (lf 15637815465) (lf 50033618214931) (lf 3440943)) (node (lf 12013756563) (lf 1466419) (lf 51133398212635) (lf 3309923)) (node (lf 720660063086346376) (lf 12685025441) (lf 108807456308923179341512744) (lf 85772107743256)) (node (lf 10805829789) (lf 99740291179273090748661770) (lf 70926621024313) (lf 15436374118))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22fe3b982df1035 0x10c22d5c54f0b55 0x157a460c4490a46 0x1582461c38b0722) (w 0xe82462c2130432 0x110c21e48c787ca 0x11041ee843c9193 0x233604282c29197)) (q (w 0x19fa32ec7550cb9 0x234638388cf8e92 0x15cc44a48d38582 0x138c3cc48d5911a) (w 0x2244271879c91af 0x6640e648d99176 0x22c446b888c91b7 0x23763a4874691af))) (q (q (w 0x1bd246fc4ed0741 0x1d1e2a087470e92 0x1bca470c5730c05 0x23960e888e38cba) (w 0x239e32287530c49 0x1d4a474c7550de5 0x189437988eb8eaa 0x1dd2477c54111db)) (q (w 0x1d92478c8ad08b6 0x19c2479c7dd08b6 0xe5411286b70de2 0x23de31f870891eb) (w 0x23ac3a248f98aca 0x23ee470862511d7 0x10fa47ec27b0b2d 0x105446348ff8046)))) (q (q (q (w 0x1ca2481c43f1203 0x190c33349058eaa 0x193637c864c920f 0x1ef2484c2430581) (w 0x1892485c8830a22 0x190c3af490d8eba 0x198a333c6670c4a 0x10fa487c6810e5a)) (q (w 0x7e42a049118746 0x1484433491388b6 0x149c43c49158a3e 0x73a48ac91510d2) (w 0x240c22049178332 0x22b412a883c9207 0x147c29287d09233 0x21e429587d29237))) (q (q (w 0xa34161491b9236 0x21fa48fc7c7123b 0x78a490c867077e 0x159c2ca492382be) (w 0x100421d492587c2 0xf94265492788be 0xef4131492987ba 0x2414381492b805a)) (q (w 0xf2422f83a08e07 0x243c0e7492d87ba 0x7bc09381d0925f 0x240625089009263) (w 0x782499c4ef0c21 0x5340ee4935829a 0x77a49bc7c7102e 0x1fc400749398166))))) (q (q (q (q (w 0x2044059882c9277 0x24fe37c86f6927b 0xe22364c72d0d91 0x1be4365494185ee) (w 0x1a324a1c6830d97 0x1d5437349458c7a 0x1a624a3c6f30dcf 0x252632f86998ea2)) (q (w 0x3a3fac7f5001d 0xefc21d494b8ff2 0x1d663ac8624929b 0x215246fc4e911bd) (w 0x21524a7c8190166 0x1a024a8c7f50152 0x255616289538c7e 0x255e4a580a910ad))) (q (q (w 0x1fc442980a9001d 0x21a24acc9570a42 0x5344ac85230a5a 0x80c0ef81dd0286) (w 0x215c059881a92b3 0x69400481a292b7 0x222c28f887c8347 0x25763aa8688834b)) (q (w 0x1b724afc6410d21 0x258633086dd8e92 0x1d5436c4963897a 0x25964a286608db3) (w 0x1d6a3f4c7e9001d 0x189434089678e5a 0x5fa4b4c2c50d03 0x190c342496b8296)))) (q (q (q (w 0x25b614a82d08d0b 0xddc4b7c2e1070d 0x20bc26a884092e3 0x1b6437949739066) (w 0x1996320866492eb 0x14fa4bbc4ef0c1d 0x8da320c6410dee 0x2cc168497985c2)) (q (w 0x21b43f8823692f7 0x21b635783948fe3 0x19ca4bec377070d 0x77a31dc2250c76) (w 0x50c0ee4673814e 0x25e6172897892ff 0x1fd24b5c20312d5 0xd1a4c0c94b0a3e))) (q (q (w 0x78a4c1c21b043e 0xbac1c149858166 0x262634c868a930f 0x1b124c5c33b06c6) (w 0x263637987558eaa 0x1b6c4c7c7510dd1 0x264e23e85049323 0x10d44cac6c90cc5)) (q (w 0x1f4c31487e0932f 0x189c31588949333 0x20cc31488409337 0x8dc4bc897c933b) (w 0x1fe63fc888b1036 0xe1a467c8cf0d19 0x25f61bb897985e2 0x1f74430899703a1)))))) (q (q (q (q (q (w 0x10ec02c80b4932f 0x258c0e8499f887e 0x22bc23e887e92c7 0x268e2b985629343) (w 0x3a4d2c7e5001d 0x1fb400749839306 0x269e2a287da8fdb 0x151444749a98fbe)) (q (w 0xc9e193811c9357 0x26b63d9818910f1 0x26be44686291161 0x26c6162890f03a1) (w 0x26ce28d837d037d 0x13a627484890991 0x1652131c21b04c5 0x26d62eb85d507ce))) (q (q (w 0x1ee24dbc3290629 0x1d724dcc7d9030e 0x199c0e8475d8df2 0x224431488ba9377) (w 0x156430649bd9336 0x105423849bf8aaa 0x10fc22083e51383 0x1cae31f872a9387)) (q (w 0x271640b84d51051 0x271e1cc839b08e1 0x1cca4e4c3c3087d 0x272e34d87338e92) (w 0x7724e6c5a50ba9 0x21fa4e7c14d03f6 0x1a2a4e8c8310486 0x275639889d38ea2)))) (q (q (q (w 0x3a4ebc7450c0d 0x10fa4ecc15d02ae 0x233c16349db8886 0x215c294887893bb) (w 0x27863a6862c93bf 0x278e11280010cd2 0x1812143c287051e 0x1d44398428f89c6)) (q (w 0x279e14682c693cb 0x25664ac83510f25 0x27562f189d50675 0x4724acc9591129) (w 0x18b4000411d895a 0xf741e5462d8c5e 0x27a60ff81de8c5f 0xb024f5c6990e09))) (q (q (w 0x18bc21e49ed92a6 0xaa414c462f8882 0x27be3a8867c8553 0x20a2130c21b04c1) (w 0x148c42a49f1851a 0xe824efc9df0a3e 0xc2c1b349f388c6 0x27de12182c693eb)) (q (w 0xa3a321c6430d41 0x47c0f1428f86a2 0x27e612185648d43 0x1a3a4fdc0af03c1) (w 0x80c3c949fd8c7e 0x181a4ffc89506a2 0x24143624a018ae6 0x15cc22d85c88d8b))))) (q (q (q (q (w 0x280e18585e6920b 0x17da502c0fd03b9 0x27bc3984a078956 0x282604287728e63) (w 0x1a7438cc72d0e31 0x9dc168472d8b46 0x27f64fe87089417 0x28362b289eb13e9)) (q (w 0x1682507c30b06c5 0x1d4438b4a11851a 0x1e3a50ac68b1427 0x16da50bc3510406) (w 0x190c1b045cf8b9e 0x1c5e4f787169433 0x2bc4ab851f12a1 0x21fa4a8c9df0856))) (q (q (w 0x22024f7c88d0a3e 0x28764478a1b8a3e 0x1abc368c74d0da1 0x1b063a686c0943f) (w 0x288605780b31349 0xce2500c6231401 0x1d243834a238472 0x1d2646885648e0f)) (q (w 0xe82512c3bf0881 0x2cc21e4a278952 0x28ae39885e69453 0x170a480c9010995) (w 0x28b616085610b36 0x174c2eb827f0b29 0x28c61e084cc945f 0x1ba2519c8cf0581)))) (q (q (q (w 0xbfc1a349d393a6 0x26264c48336868f 0x28b251ac5710c21 0x18fc394867f0e12) (w 0x1a3434786450c7a 0xd442b983390d12 0x158a31ec2430c46 0x18fe31185c90e06)) (q (w 0x1102322c27f0c21 0x3fc1a1468d8166 0x1e163c2800e8e07 0x26264fa830b1311) (w 0xe5400089e10d5d 0x424018802f0d5f 0x7cc0bb81790216 0xc0418489e28063))) (q (q (w 0x42e04c81de8213 0xc061c482ad0709 0x220c440863d110d 0x278640c879110fe) (w 0x28b6433818f0f5d 0xf1a519ca330675 0x116c2a04a3787be 0x1cbe37c872e9473)) (q (w 0x28ee40880850ed5 0x28f60e688e30a79 0x28fe29781290399 0x197a520c3130685) (w 0x23ac3024a438ea2 0x23b429e48eb8c4a 0x29164c7875691db 0xcda523c6250a06))))))) (q (q (q (q (q (q (w 0x11f4185850513a6 0xfc41fc86ae93a7 0xcdc4b281d09493 0x168c1af85e69497) (w 0x131426184b0949b 0x294617b85d4949f 0xf8e01083e30075 0x294e25e89750a81)) (q (w 0x1ba252ac2090709 0x11d435746e99486 0x15c42ec447f88fe 0xfdc0c485069487) (w 0x238e471854094af 0x181a52cc1870399 0x1d1e2b984e30e8e 0x37c06e801f0075))) (q (q (w 0x29761df84cc94b7 0x267a505ca0b05a9 0x10f24cfc43f004a 0x14f252fc05d00aa) (w 0x1b0a530c505128e 0x41ff86390d56 0x298e10081e08d87 0x1b8237bc72f0ded)) (q (w 0xe12397c33712be 0x238c0e6495f86f2 0x299622485c091c7 0x1ea2533c51111d9) (w 0x7bc0fa87c70342 0x9542c4856a94d3 0x29b6223854094d7 0x98a537c2f50711)))) (q (q (q (w 0x7bc3c34a7184ee 0x18943ae86e094e7 0x1d5c312475d897a 0x1ae635c83948eaf) (w 0x2952019c03302fd 0x259c3844a7586f2 0x15cc2af87098c4a 0x23a43444967904a)) (q (w 0x1d4c47485388d13 0x1b8637c86e08ea7 0x1d7a3aec13b0eb9 0x18941b388e98c86) (w 0x29e60ee87c694ef 0x1d7c349c6ad0d25 0xd4453dc625066e 0xac2644a7d825e))) (q (q (w 0x9c21d4a7f898e 0xac2204a81887a 0x2a1617b83829507 0x131a543c6930675) (w 0xf2a544ca7f0792 0x98a545c43b1502 0x2a361a083430052 0x1da4547c1f10f8d)) (q (w 0x2a4e09d81cc9523 0x17bc35b86f10e7d 0x15cc2af45ef872a 0x2a5e2c68610952b) (w 0x2a662c682550ad5 0xf1a359c6b30729 0x2a6e2b4856b005a 0x23f62b488fd0add))))) (q (q (q (q (w 0x1f1a54ec5850c15 0x27640a38a7394e6 0xd9a3f2c7e5001e 0x9ec2c949d98332) (w 0x2a860cc8506953f 0x131c266815309f1 0x1ade35b83949547 0x157c2b2826f0b05)) (q (w 0x1d4e3a98624954b 0x1da250fca1f0729 0x2aa60f88aa785f6 0x1892375c6f90dd5) (w 0x23ec41248e991d2 0x259e4b388209557 0x206a555caab1041 0xd8a556c8190a3e))) (q (q (w 0xda41c148e991d2 0x18945228504955f 0x2ac61d58430948b 0x131a559c3ab1181) (w 0x21c0e74ab5877e 0x2ae61d18434956f 0xc52193c0f5064d 0x86c12f4315843e)) (q (w 0x99e10d826684bf 0x15222fbc5590bed 0x87414b45498442 0xa6610e8298852f) (w 0xc5a132c21b04c9 0x15544924317843e 0x16de2ab85b6924b 0x165a2c9c5550b25)))) (q (q (q (w 0x15542ca45978aaa 0x26de10f89b68b2b 0x28824a8c9511235 0x15645034a218152) (w 0xaa610e82a8940f 0x24aa149c2150525 0x189c470492b8436 0x15fe2a6857e91c3)) (q (w 0xffa1dbc38b076d 0x15342c043ff871a 0x160e2a685828b03 0xc422f8c5510be1) (w 0x84c1244311842e 0x16b62a785ac8493 0x121a242c38f0909 0x84c1264487871e))) (q (q (w 0x92e109824a849b 0xeca1dac38b0769 0x8642a343b38716 0x24c629289308a8f) (w 0x26ca274c14709d1 0x18a4147406f80de 0x173e2ab85ce851f 0x244a46dc52b11b5)) (q (w 0x285c43b49138c56 0x285e3158a389367 0xa1a361c38d0d85 0x14845294287842a) (w 0x29261c68a489473 0x238a23fc38f08fd 0x147c53048e38a4a 0x1d1e314874694a7)))))) (q (q (q (q (q (w 0x2530c1ed11b5 0x18e400046378c6e 0x18c631880008c73 0x2319c6330001) (w 0x19a411240018c6a 0x19a633582248c6b 0x892335c66d0449 0x19c4112466d8cde)) (q (w 0x19be3588394844b 0x18921cac6b50729 0x1d6c31246718ebe 0x195e3a886568c4b) (w 0x1962329c6f90ca5 0x1ab432a46598df2 0x196e356865a8cab 0x1aea356c74d0df9))) (q (q (w 0x1d3432746b18e9a 0x19d63a686748c9f 0x19a2318c74f0c61 0x1d3c33746698e9e) (w 0x18ce3a186328cdf 0x1aca335c7430cd5 0x1c9c00046b38e86 0x19b6393866c8003)) (q (w 0x1b521cac7270729 0x1bc431b46b58de2 0x1ade37886b68c6f 0x1a5a325c6ab0c95) (w 0x1aac31c46978d56 0x86e10d800e8c73 0x3a114c229001d 0x84400742218442)))) (q (q (q (w 0x87610e800e8423 0x3a10fc21f001d 0x1fec0074227844e 0x1aee3e2800e8d57) (w 0x3a36ac7ff001d 0x201c00746f19016 0x1bf63d3800e8df3 0x3a393c80f001d)) (q (w 0x1d9c00747439006 0x1e0038236801f 0x8da005c00b046d 0xe442a3400d801a) (w 0x154c2a442378a96 0x152613d89248a8f 0x2a4a20fc41f0b9d 0x14bc3ae45cf8a5e))) (q (q (w 0x1d3e29389d28e9b 0x1b1a3a8c3f71561 0x1c10f475b931e 0x108c2eb475d8016) (w 0x15e42bd88f48847 0x1d7e07e83428af3 0x173a3b3c4031505 0x16bc51747a78312)) (q (w 0x1fee4ca81ce8f8b 0x73c3e347ff886e 0x201e02c84029007 0x1892405c43f0876) (w 0x4cc31c480f8e32 0x1aba47ac1d10272 0x122a492c3ad074a 0x1c4d249d381fa))))) (q (q (q (q (w 0x2a4e0058a83801a 0x10ca558c2390ad9 0x140d347fb8ff6 0x21c22687fa9577) (w 0x2af60c285088ff7 0x269255fc2ff0685 0xd020b0c15902c2 0x19940e64ac184ee)) (q (w 0xda41c34ac3921a 0xebc21a4ac585ae 0x120c5244ac78106 0x292629485050a0e) (w 0x1c2a564c3a30861 0xeac2af85030dd6 0x7343e34acb87ee 0x13ec56484c6959b))) (q (q (w 0xb5c1c14acf88e6 0x2b4e08f84ca95a3 0x86a56ac12f0975 0x1adc3894ad7804a) (w 0x1b7e38c86de95b3 0x78256dc0591349 0x1dc4884add813a 0xdc45414911897a)) (q (w 0xe241c282f5055a 0xb5c2e44a83903e 0xbf256fc5fd0712 0x2b861c48385055a) (w 0x1ca43a28adf0c0d 0x6ea56fc7450c06 0x1afc1da4ae3830a 0x11cc2644ae58c72)))) (q (q (q (w 0x1d7e081875e95cf 0xc63a586550061 0x16b23a5c0270999 0x2ba62d1859d0542) (w 0x121a549c81f1525 0x39431c4a1f943e 0x1684284804915d7 0x143c35c8aed87ee)) (q (w 0x12ec28183a5075a 0x1b744c78a130972 0x12441fb87590eae 0x16942d783a11046) (w 0x1f8c409881d103e 0x291e1fb8a4695df 0x2304578c017076d 0x1d4a579c4490866))) (q (q (w 0x9d42bf47538892 0x177447586030aff 0x2ba43ac88dd0a8a 0x19bc35987110e42) (w 0x284c1fb8a4708f2 0x2a9c2eb45dd8eae 0x14e4553c4430896 0xfdc2a2859c95eb)) (q (w 0x1afa57bc5a51046 0x120c02180170c72 0x141c460843315e6 0x132257cc4490a06) (w 0x146c1d04afb829a 0x150c2f345198a32 0x2bec0e387c695fb 0x11cc28384330a7e)))))))) (q (q (q (q (q (q (q (w 0x291c4c786cb127e 0x2bfe1fb8757121a 0x2bcc460855d0b81 0x284c36587290b3a) (w 0x15763ab890d11ce 0x2bba580c63b0e49 0x29342844aef88fa 0x11e424186ae949b)) (q (w 0x168c2d38291149a 0x15cc2a283a70b82 0xe8c00b88fd1042 0x209422488c10866) (w 0x1f8c409881d103e 0x2692581c3f71052 0x29fc0ef81bd009e 0x205c3e387a90222))) (q (q (w 0x6140cc818f0962 0x291c283847308fa 0x2c163ab898f07ee 0x10cc21886bd15e1) (w 0x2c1e26f85330cde 0x110c2b582770bb1 0xe8c54984310b12 0x45e25884c7022e)) (q (w 0x11cc2538ae30a11 0x205c4e28aee8963 0x14443d484b1022e 0x2bdc1d08821160a) (w 0x186c30c85af0b62 0x2c0c1fb881f0c2a 0x243436586250e56 0x1ccc3ab898f1426)))) (q (q (q (w 0x209c41185470eb2 0x2bd42718786822f 0x11f40c28199126e 0x263c1fb8a470a0e) (w 0x2b8e486893f0eae 0x2c1c56785451499 0x143428783f70a66 0x2a9c2184acf8966)) (q (w 0x12c2577c4c70746 0x28143e344b186f2 0x6142588199091a 0xfdc57784730a12) (w 0x24343658757131e 0x2b8c28887a90a16 0x29e2258c819104e 0x12ec0c28199023e))) (q (q (w 0x205c4e2847d0a12 0x2c0c08b84b0940b 0x243436586250e56 0x28142a387331426) (w 0x1d6436e8757131e 0x209c41183f71052 0x186c1c241179032 0x111c22285dc8963)) (q (w 0xde431045dd8a72 0x10842e94a058956 0xcb430181c10ae2 0x133c31085e9140e) (w 0x1ea450283a106f2 0x12c42ee850b0a22 0x2c0c2dc8117099e 0x284c365893f0e56))))) (q (q (q (q (w 0x189439988dd131e 0x151c3ac8757121a 0x207440f88271046 0x2054414881b1026) (w 0x108621581179032 0x138c3d482090f0d 0x79429f85410a22 0x2bbe23984c695c7)) (q (w 0x2bfc4114af58746 0x138c3c384cf0892 0x2c0e4148753138a 0x11431c84831499) (w 0x2c1c1d785450b46 0x208c1fb88c10866 0x1bac36587e309aa 0x1d5c50987590e66))) (q (q (w 0x204c40e850f0d72 0x24fc5718421079a 0x14344148449121a 0xde41c34b059606) (w 0x17b41358224960f 0x151447085610b92 0x157457985a90ae6 0x1d6446e87070892)) (q (w 0x2baa2aec6250e56 0x11f425d85090086 0x230421980170aba 0x1af4582882307ee) (w 0x143433786b70d72 0x10841e68b030a1e 0x1b84375893f15c6 0x2074224890d0d96)))) (q (q (q (w 0xf3641487e31026 0x132c26380fd0919 0x73c0098a488843 0x1ea43e381891586) (w 0x112c3b482070402 0x1f8c40e81e50a7e 0xef42c385688403 0x20842a28ae88abb)) (q (w 0x284c41281170aba 0xfdc21585470eae 0x2bfc22286b30e42 0x138c3c382011046) (w 0x133c4e284df09b6 0x19941e68813103a 0x20a4486893f0dd6 0x8042ee88228403))) (q (q (w 0x204c40e890d127e 0x97a100c3cd1052 0x292601485dd82a6 0xde4571c2fb070d) (w 0x7d43b487a915d7 0x208a579c1e503f2 0x1bac3998a13159e 0x24343ac87570d96)) (q (w 0x8044148813103a 0x1da2567c9c5099e 0x7942a0844b0416 0x151c410855d022e) (w 0x243449f842b15ee 0x2bfe0f2895e95ef 0x13b42e983e10841 0x1da410381170732)))))) (q (q (q (q (q (w 0x2bfc2a084430896 0xbec2eb4b038856 0x2a9e5538540960b 0x2bdc581878715e6) (w 0x208a57bc90d127e 0x1f8c40985a515da 0x161c2a3856895db 0x45c0f28aa69607)) (q (w 0x208435c8aed1606 0xeac1d683a3074a 0x205c23e84bb0972 0x1bac49f8a1315ee) (w 0x207448687570dc2 0x1434287842b1026 0x209410085110f52 0x1ea208bcacf079a))) (q (q (w 0x7940f5820192be 0x175c1f385d4879b 0x10cc5788430954f 0x2bb617d85d8959f) (w 0x209a575c20b15d5 0x4a43e34117822e 0xe1452a81ff0f0e 0x103c204843095e3)) (q (w 0x11c009863895ef 0x1812581c4350862 0x2a4a2bfc6030afe 0x1c442bf4b0986e2) (w 0x1bbc28b4b0b8cde 0xde457845178d66 0x2bc61b8800a8ddf 0x1f940ae815114e5)))) (q (q (q (w 0x47c0a68acc8fcb 0x2c361d184ca94e7 0x2c3e20984090b39 0x2062588c63b0e29) (w 0xf842b54117822e 0x51c4d24b138ade 0xeac25c4b1582a2 0xe641ee8420962f)) (q (w 0xe641de842087bb 0x45e08b881a9633 0xe2258dc2d71399 0x7e43b44b1d85f6) (w 0x77c3f287870132 0x205c3e381dd126e 0x1904486493783ca 0x2c7e56c85808c83))) (q (q (w 0x97a590c07703bd 0x2c8e2b58569005a 0x2c960ad825d0689 0xef61de84eb0995) (w 0x78c26580771571 0x2ca62c783a0964f 0x2cae27584e70741 0x2a6a596c58b0ad1)) (q (w 0xe8254dc56907be 0x231a278c4f309e2 0x2c7a279c4a9083a 0x17042e383db04e6) (w 0x132c2b38344918f 0x183258fc1530c22 0x1ccc2f04b2f8bea 0x66c31c4b318eb2))))) (q (q (q (q (w 0xe9428486b90086 0x2a4a599c01708fa 0x108259ac37b06fa 0x205c59a86210be6) (w 0x143428887a91666 0x1f8c409881d0a16 0x2be2599c3a3104e 0x291c3a9847d07a2)) (q (w 0x10cc2d285a71666 0x209422488c10b82 0x204c2ad85850b1a 0x206c1fb81170fc6) (w 0x1b2c47387290ae2 0x2064411890d0dd6 0x120c31c4af9904e 0x143435c8a4d0522))) (q (q (w 0x1f8c409881d0a1e 0x2bbc5234b338b46 0xebc1d388171666 0x15142af83a30756) (w 0x1ccc5098af91042 0x1d643ab86eb0e0e 0x208c1fb8827121a 0x291e2b8881b1032)) (q (w 0x174c2b484431591 0x291c30881169593 0x2b265648824948f 0x2b3608f815f1599) (w 0x208a57cc1990f8d 0x2cd43104b3787ee 0x14442d287a91673 0x11243a985c10a16)))) (q (q (q (w 0x163447388250e52 0x20642b886090b0a 0x170608b8a47099e 0x2a4c46085b51591) (w 0x2cbc2b48a990746 0x291c08b881f1656 0x16d648686cb0b82 0x1704523842b1535)) (q (w 0x110c2ec4a998a8e 0x9dc4608431104a 0x15a42b58b230746 0x24343658a990b6a) (w 0x206459b85c10a8e 0x2bcc41245b59036 0x2c5a2e0c53d0ea6 0x170440d475388fa))) (q (q (w 0x13bc3c388e70de6 0x24343708753102e 0x206426785b51042 0x45e08b8a47104e) (w 0xfdc1d783a71665 0x5459943a78a8a 0x10c421b8565088e 0xfdc2a28117074e)) (q (w 0x1c1c3998a131046 0x1d643ab86cb0dd6 0x206c2da8821121a 0x14fa08bc8271032) (w 0x49c0e643a78dee 0x28c0fe81de8b6b 0x63c3e387a90b83 0x164a460c1850332))))))) (q (q (q (q (q (q (w 0x17a43064a4784fe 0x2b261df85689533 0x29a405187e503c1 0x7e43e389370ed2) (w 0x2a2a49bc1e503de 0x24da534c43b07be 0x1e1c47689378966 0x206c08b881509de)) (q (w 0x71453c4a8b899e 0x141408f818514f3 0x1b8437581e50976 0x2bce23e890d11da) (w 0x209c40d8a8b102e 0x28844014a8b899e 0x2a2c40c480380ee 0x1afc1c983b49517))) (q (q (w 0x12c07286390d86 0x12e428185050036 0x151c2b743938976 0x2cde2a2855e962f) (w 0x253459dc3a31042 0xe8c59b4b3d8876 0x2ad459d84c6966f 0x288457c4b3b88e6)) (q (w 0x2be623984890a0a 0x23fe1e088ff0995 0x140a59fc5f30c1d 0x2cee59e83ef1676) (w 0x45c40a8823146a 0x1d64383890d0dd6 0x91c4084b41904e 0x1ac437284e49687)))) (q (q (q (w 0xf4421083b30922 0x15842af801d0746 0x132c524856e89cb 0x1b961df8ac90b1a) (w 0x151451a84b309c9 0x208c2a386e51042 0x24dc3c385f9104e 0x1c1c29c853f102a)) (q (w 0x110c47387590de6 0x206c54581171682 0x27c04d89a489cb 0x21b436083fe8dcb) (w 0x12fc08f8a7887ff 0x7940c2843b0746 0x16442c282628d83 0x20943088345146b))) (q (q (w 0x4f43b4881108b6 0x3943e3862d0146 0x14fc25f88f5023e 0x2a0436083a300ee) (w 0x1f8c409843b087a 0x157a360c117102a 0x182c31685710762 0x17842f385e901d6)) (q (w 0xc742f840eb8a8a 0xe821d8c5e10bce 0x117c54e84630be6 0xec42cc88c7104a) (w 0x1b0422180eb1042 0x21b435c83950e7a 0x207440f882307ea 0x45c40a87e31026))))) (q (q (q (q (w 0x1bcc26884d30bf2 0x1b8433288e70e52 0x2bcc3ac87330e0e 0x140c282804b07de) (w 0x209c23e890d0dd6 0x2a2c40d84e5102e 0x139626b8ad481d7 0x204401e830d0c71)) (q (w 0x54c3f286bf0bce 0x131c26583b308e6 0x15841d183d1003a 0x205c3f188130abe) (w 0x3ae07588188b33 0x253447f8adb087d 0x1bdc2e346c1877e 0x12e400d83b4918f))) (q (q (w 0x3f426543b58976 0x1b0655a83bf0d82 0x10821c9c47d0725 0x10f247ac3990772) (w 0x2c543c348ff80ae 0x292626784e30996 0x58455181030685 0x100c4d2825f0736)) (q (w 0x10fc1f58059004a 0x9ec07586c1129a 0x151c56483bf0ade 0xe220b0c117102a) (w 0x237c502815f041e 0x207c55a8a5d09e6 0x45c40a8af9140b 0x97a53cc02504be)))) (q (q (q (w 0x140c0018473140a 0x29e422083ef0806 0x206c29c86f30dce 0x110c40c856f04f6) (w 0xe8423385d10b96 0x3ac1df88fd08be 0x151c564816107ce 0x58640f8117102a)) (q (w 0x132c3c380030bb9 0xf9e26784e31492 0x2b242b7827b02c2 0x3ac414881b077e) (w 0x58608b88150a8e 0x205c2eecaf31031 0x206c0b089c5104e 0x1af41d9416181d6))) (q (q (w 0x17ac2b0866f003a 0x2aac2b98455089e 0x204c40e882512ce 0x1d643838821022e) (w 0x1f9423984cc940b 0x10fc1f780590a06 0x2c243d447e58876 0x1da40fb838505ee)) (q (w 0xfbc3e3843d0146 0x17642ce82b11552 0x157c51785710b4a 0x207c3f283a30772) (w 0x28143f2c1e51042 0x45c40a88ed0a72 0x1bac47386f30a8a 0x284c3ac8707121a)))))) (q (q (q (q (q (w 0x12cc41488210eae 0x20942b98b3a940b 0x24343758117102a 0x209c41087590e0e) (w 0x1322524c4cf1032 0x1674239850114e6 0x28bc2fd85a50bc2 0x1e1c52487e51676)) (q (w 0x281426784e311ea 0x45c40a881f1032 0x243437586650a8a 0x284c3ac87330e0e) (w 0x209c41488210eae 0x1da457d8a8e8fcb 0x20942f0846708e6 0x1e1c2cc85730bf6))) (q (q (w 0x14e429f84cf09c6 0x205425987e50886 0x239c3798545022e 0x20843ac87330e0e) (w 0x167a2ccc8271052 0x8942d485c3053a 0x181c2b086b704da 0x115422785eb0bda)) (q (w 0x20744128aab0ae6 0x1ca42a287e31026 0x1d6438388e70e8a 0x1f9641087571426) (w 0x166440b89c50bb9 0x1af22ccc8271046 0x5842cc45dd8cde 0x2a4a075c0eb1036)))) (q (q (q (w 0x15820b0c37706e6 0x74211fc57b047e 0xfbc21e45998276 0x2816012825e8d7b) (w 0xe0c2b882d70b85 0x82c1c24a498c1a 0xf0401b826294f3 0x54c26583450306)) (q (w 0x24dc3c384ef03ca 0x289e20b8a26806f 0x2a2e48686eb0a0d 0x47c0f083cd0f8d) (w 0x245c3e343cd83ca 0x2a7622f89f2951f 0xefc4a68807087d 0xe5c1cd84f4900f))) (q (q (w 0x2aa602e81de89eb 0x7fc1c34aab8882 0x7940fb820095ab 0x1b6437383928403) (w 0x1cfa1c9c53d0de6 0x16145644adb8d6e 0x15bc2c483e695e7 0x11021f3c3bf1592)) (q (w 0xf9c41443c38786 0xf5c58543e795e6 0x1bcc3a285410c06 0x2c2614885a295f3) (w 0x2a3e0518077151d 0x285c2218769087e 0x243437986650a82 0x209408b881511ce))))) (q (q (q (q (w 0x2c56250848c9617 0x26940118b3b94ba 0x2534360843f00b2 0x2c2c40c4059877e) (w 0x45c40a83bf1036 0x3dc55146c1902e 0x941cd81bf04be 0x10fc40380590836)) (q (w 0x15a42b7827b129a 0x2ad2551c3bf0a8e 0xe8431084a50956 0x2cd4551845f0b96) (w 0x15a4579855d04f6 0x207c36085470ade 0x206428887a90a16 0x20541df881b01d6))) (q (q (w 0x29722aec817022e 0x100a360c10101f2 0x110402e8aa3882a 0x150437d89071006) (w 0x61436080590886 0x205c40d83bf0aba 0x157a2aec117102a 0x2ccc2dd8561003a)) (q (w 0x1f941d884fb0b3a 0x243437588210a8a 0x1c1c3ab89e51426 0x115435b873f0eb2) (w 0x1434409881d104a 0x208c075881b0a1e 0x206c47386f30a82 0x120c00e86388fcb)))) (q (q (q (w 0xa442b0855f0e4a 0xa842b885ad149a 0x16bc2ce85a30ba6 0x204c21d880b07de) (w 0x16e440c850f0fc6 0x412392c8230a8a 0xbfc05a8a4f033e 0x2424481110bd2)) (q (w 0x10f440185e10bce 0xfbc27f84fb017a 0x1b3c2ce83a108ba 0x174c33785a50b5e) (w 0xf042af857107ae 0x110c39283a30772 0x284c4f287070a82 0x1d6437986650dd6))) (q (q (w 0x1514473890d0eae 0x20843f285b91046 0x204c40e881f0aba 0x205c413850d0a1e) (w 0x206c40c85110f52 0x45c40a80eb0a16 0x129430788fc820b 0x2ad458c83e70842)) (q (w 0xf9e267881f077e 0x13245998acd1685 0x178423984fb09fa 0x15c41ed860b0bd2) (w 0x259c2af85651052 0x151426780eb1036 0x284c48686eb0cca 0x1d64383875713ca))))))))) (q (q (q (q (q (q (q (q (w 0x2bbc1d8445d9042 0xecc00e85610ae6 0x21b435b86b10e7e 0x209422e83a307a2) (w 0x14342878813103a 0x45c40b881b01d6 0x1d5c4f28545099e 0x117641087590e0e)) (q (w 0x13fc0e8807f1665 0x47c0a68a730f8e 0x137c27187870996 0x1da41d08b3f1052) (w 0x1c94233845f08c6 0x15142678819103e 0x13ec574407f9046 0x1c8c55285fb0bc2))) (q (q (w 0x157c1ed86b70e26 0x11742dc807f0746 0x1bac50989e50e0e 0x24343ab87590cca) (w 0x151c1f388210a8a 0x207440b81051046 0x143c08b88151026 0x3ac40c88270a1a)) (q (w 0xfac47e407f9036 0x1ac41da41058ad2 0x1b8439b43e790da 0x150422a83e688bb) (w 0x239c48686f30dc2 0x45c409881d104a 0xac45978a928913 0x110c2ec85d304ee)))) (q (q (q (w 0x12e436e86f50a82 0x16142b4856b0746 0x16bc2f48b3889ff 0x15a440586030b12) (w 0x12e41f383a307a6 0x1bcc37a86d911ba 0x20542ad8813103a 0x1b9c55e81be87cf)) (q (w 0x17a42fb8af9065a 0xfbc20d8b350c42 0x10ec2c4839b0b5e 0x204c40e85691016) (w 0x16e42ad85471032 0x2a3c21e455d9052 0x1676460850907de 0x174c31085891669))) (q (q (w 0x1c408881be8bf7 0x1f1c51080a9033e 0x5d2088c077122e 0x4543c3812d005e) (w 0x6fc0cd8639020e 0x1740298509007a 0x44421e83ef0806 0x16c42d7861b0742)) (q (w 0x1da422b86b90bf6 0x263c57c85e90b3a 0x1b6c36c89070caa 0xe8c1dd84b90dc6) (w 0x207c1f385410aba 0x142c3f18813103a 0x20a42dc85110f52 0x14342ad848909fe))))) (q (q (q (q (w 0x11f42a380eb0a1e 0x206c03f88271032 0x12ea083c117102a 0x150437986d90dde) (w 0x14443d481070886 0x1fc23e881b01d6 0x18e2083c819104e 0x39c35c8b3307fa)) (q (w 0x12e42f3801b0752 0x1bac50989e50976 0x151448687570dc2 0x207441181071042) (w 0x143428787e31026 0x1fc23e881b01d6 0x1ea2083c819104e 0x206c075851114aa))) (q (q (w 0x14443d48a97166a 0xec2088c81b01d6 0x208c2a2875713ca 0x1e1c39f81111042) (w 0x271426984d70d6e 0x11f408384cf09aa 0x143c286807f0966 0x206c409881d1032)) (q (w 0x2cb203fc82701d6 0x9dc12f41078776 0x4b656d83b08223 0x17220bac39b0b6d) (w 0x288454843a98dee 0x11f425d43e78dca 0xf9c40b83cd0913 0x166413881900b2)))) (q (q (q (w 0x6ea27fc1e51505 0x1f1c0868379033e 0x1da40fc81f10f0e 0x1b8402c800909fe) (w 0x14d40f2850b121a 0x206407585110f52 0x45c40a881b00fe 0x70403481a880b3)) (q (w 0x1e1c08a83790376 0x4560f281c303de 0x6844d284030785 0xf9c08a87c70b82) (w 0x205c1e684bc8787 0xf3622083a3077e 0x100c1e680d1160d 0x11941d083c30012))) (q (q (w 0x3460f2881f08c2 0x1da40fc8a750f0d 0x243437080d10787 0x1ea402c850b0a6a) (w 0x1fc07588190a22 0x16608b88151036 0x205c59980371685 0x159423e88290aea)) (q (w 0xe8c28489670abe 0x209421e843f07de 0x1ccc383890d0dd6 0x15143ab8a130eb2) (w 0x3ac46088211046 0x45c40a881b00fe 0x79404d8a82806f 0x6843b389a481a3)))))) (q (q (q (q (q (w 0x4543e385c103c2 0x13a43c3411583ca 0x100c22083cb126e 0xe8408a80050012) (w 0x34401b846108ca 0x1ea4413807f103e 0x142c40d88190a22 0x16408b881501d6)) (q (w 0x36413e8b34806f 0x297c03481bd01ba 0x36623e84b880b3 0x1ea403f80370785) (w 0x206c07588190a22 0x188419681c0806f 0xbcc17c8b351526 0x100c2d7841b0bae))) (q (q (w 0x794068843d00b2 0x14443d4803708ce 0x2054075850b1032 0x1da440d807f022e) (w 0xde40d807f0402 0x12fa02cc15503b9 0xd0203fc5031322 0x5841c240d185fe)) (q (w 0x12c42eb85d304fe 0xdfc304862081d7 0xe0a08ac5d70ba6 0x186c30681178b9a) (w 0x1b9c28342018c2a 0x14ec3d486f3031e 0x142c25483a10a36 0x3ac0f2811507d6)))) (q (q (q (w 0x8042e9881f099e 0x18ac41286291052 0xf0e2fa860e865b 0x2a4c3b4844b065a) (w 0x174c13f82f105f6 0x208c1fb82010bae 0x18ac41286291052 0x2a4c2fa8612865b)) (q (w 0x174c2ec85b105ee 0x16440b083828797 0x17d431043cd8ba2 0x294417881611526) (w 0x207c27983cd0baa 0xf3430841618402 0x187c1c143cd82c2 0x20541e6832c87cf))) (q (q (w 0x18ac41286291052 0x292a196c8191036 0x190c1b243cd824e 0xcb6196803688c3) (w 0x456100811501d5 0x178c1ca873d0be1 0x14ec185847908ae 0x24fc4f288110a0a)) (q (w 0x1c140c783450dd6 0x1ea413184c30e16 0x2a0421d8a69167a 0x151420284170a36) (w 0x1da441083a10632 0x15c42c2858f1526 0x79413f82f105f6 0x3ac41385d70ba6))))) (q (q (q (q (w 0x142c25488230402 0x204c40e881f022a 0x209431488291032 0x20a40b084cf0c56) (w 0x3ae31588250c52 0x175c17883c31525 0x4561e582010b22 0xe820b0c12f0e9d)) (q (w 0x45422f8463167e 0x18ac414882501d6 0xcb401b881f0c52 0x18dc39f40379036) (w 0x45630485d281d7 0x80622d88c7142d 0x1412196c0a303c1 0x3f410d43cb831e))) (q (q (w 0x67c3f444658052 0x13fe55c84ca8963 0xb4229ac2e905a5 0x1284481455d8506) (w 0x167651883c10996 0x20ca258c1a10961 0x65431c45c183ee 0x2c3f445fb8322)) (q (w 0x1daa309c837001a 0xb2c088461f8896 0xbac1674111804a 0x1b3e2888a528cab) (w 0xb52309c0070c25 0x188236cca0b04ca 0xaa416a46db8bd2 0x4a44b142a985a6)))) (q (q (q (w 0xbb617682d28dc7 0x274a372c0b3087d 0x264425c46ef8942 0x263421946f58a12) (w 0x184e41b86128def 0x184a382c3710709 0x1c961ba870b86e2 0x1d3e0de80f30381)) (q (w 0x37c14083ed14b5 0x1d9e13d826481bf 0x187a3b4c2050711 0x187e408893d0142) (w 0x11243b580a31059 0xacc03847c788b6 0x73a3f1c1b90376 0x1e8a3f2c1890a56))) (q (q (w 0x16942cf480383ee 0x131c23284ca9027 0x20564fe856488cb 0xb8e11582e31369) (w 0x207648d80b313bd 0x252a40fcb150995 0x3ec10f482182ba 0xc01482a89047)) (q (w 0x9941158298904b 0x16c414c2a90db2 0x2a8c21f48c18db2 0x230249bc68d118f) (w 0xf041df821b0e06 0x78c48a89df126e 0x183249bc81d1236 0x18fc46a8343136e))))))) (q (q (q (q (q (q (w 0xbac16b88910b26 0xe8c1df826513de 0x24a434682d11416 0x297c02e805b0886) (w 0x8e449b80030012 0x246c0f1891513be 0x16c1544929903a 0x78c494893785aa)) (q (w 0x10fa494c81d1236 0x28c4346893d9202 0x262444949638782 0xbac2c9861113fe) (w 0x21e43d9818f05ca 0xa0c0af8833023e 0x1a3426183b9077e 0x16c0ef82d300be))) (q (q (w 0x24540ab894b05aa 0x246c4ef8929104a 0xc2c4494967903a 0x77c0ff89669313) (w 0x55c4a582d500b6 0x24a441289151236 0x6844f44967903a 0x246c0ab894b138b)) (q (w 0x20744948825122a 0x270c4e3842093a7 0x1b6417583bf087e 0x1a644fa828305a2) (w 0x224c185833b0d16 0x277c412811f040a 0x24a40af8833103a 0x259c11c89151236)))) (q (q (q (w 0x21e44e987b3031e 0x1a341df86d892cf 0x274e0ef805d00b6 0x57c0ab894b12ce) (w 0x277c48a8929104a 0xf2240ec91b103a 0x209626684c907be 0xd12494c29f13c5)) (q (w 0x86c16a496784b2 0x5744b149f5843a 0xd0c41449638166 0x1743fa86c101fe) (w 0x219c4b180b303c6 0x207428f887d0a42 0x78a414c91b13be 0x258c3fa89fd8e06))) (q (q (w 0x147c43e852110ce 0x246c4ef80b3103a 0x20a434683bf1182 0x2cc0f1887d12c6) (w 0x147c433891b13be 0x13e2460c81d0a42 0xbac4e385930c1a 0x15cc31f4a2181aa)) (q (w 0x13bc22f88871106 0xd0c4db8a2111be 0x110c1dc89210746 0xefc36c8a0b0012) (w 0x148443389630d1a 0x8e440e851f10fa 0x16c16882d705aa 0x20a451481e31182))))) (q (q (q (q (w 0x246c4ef80b303c2 0x123417589c6936f 0x28a416880d50012 0x230402d882903c2) (w 0x246c4ef80b303c6 0x147c43389b70992 0x1b62414c81d0a42 0x10fc21e83bf00be)) (q (w 0x26de18588849183 0xd4427180311401 0x164c2028611110e 0xbac3d884711106) (w 0xee426181ff05ca 0x27bc36c805f0d1a 0x47c42287f310f6 0xf4418814d0f22))) (q (q (w 0x1fd446080d50ee2 0x258c414815f02ae 0x2cc290886710fa 0x207428f891b13be) (w 0x11c44e183dc8063 0x57c46080d505d6 0xefc34684010166 0x20a40ab87f50062)) (q (w 0x21f4290886712c6 0x277c48d881d0a3e 0x151440a833a8063 0xe8c49088850616) (w 0x8e402f88810d1a 0x2cc01882d305a2 0x1fd40af8831023e 0x219c4b1882902ae)))) (q (q (q (w 0x207428f887d0a42 0x1fd44e9891b13be 0x258c414815f02ae 0x277c059887d10ce) (w 0x246c40e85210a3e 0xf760548aaa8063 0x1a360ae81570fe9 0x7840ee86c112a1)) (q (w 0xefc48d83dd0d1a 0x97a40ac91513be 0x97e2b4856f04f6 0x7840ee870312a1) (w 0x207648a891b02be 0x19f434c89b706c5 0xe1416b8369058a 0x61440c82430712))) (q (q (w 0x1dc054868d03ba 0xc448a89df1236 0x2074418881513de 0x20a614682c08d1b) (w 0xe141b489b71315 0x7840ef811f030a 0x207441882430d1a 0x246c40c881513de)) (q (w 0x26244c5468d8062 0x1a3428f838506d2 0x255c48d81df030a 0x10ac48a815d02ae) (w 0x206c121891b13be 0x2056018868d0a3e 0x22fc2b885d91121 0x23dc162856305ae)))))) (q (q (q (q (q (w 0x2306018881b12a6 0xcea4c5c28d111d 0x10e4460868f1312 0x28c08084cd0746) (w 0x7840ee807712a2 0x246c48a89df102a 0x1a3428f881b0486 0x26241b148158062)) (q (w 0x26de1b483849313 0x10e4460869d1312 0x61408084cd0746 0x77403b89510146) (w 0x90c40a811f03c2 0x147c40d891513be 0x205648d80310d1a 0x23060ab86c103b9))) (q (q (w 0x252c4c4c15d03c1 0xefc1ee88c112a2 0x147c48a89df1236 0x205441948c18d1a) (w 0x147c46089ef103a 0x1284265468d8d1a 0x7721e0c3c11462 0x55c3c2481582ae)) (q (w 0xefc2b7481d8f1e 0x274e1df825e9183 0x90c14685451419 0x147c40c88811403) (w 0xc541a14a0d8062 0x28861a28263045a 0x24841df8a0d1062 0x61425984410746)))) (q (q (q (w 0x7544c0851f00ba 0x283648d80310d1a 0x292e16f82050ee1 0x283628f8a0d1109) (w 0x1a3448d8205117d 0x28044194a4d8062 0x7540c288931442 0xc440d891b0d1a)) (q (w 0x91411e89e2949f 0xe8c527888e94b7 0x283451289ef0882 0x224a506c98100ba) (w 0xc440d89ef1402 0xd0c0c28833111e 0x246c0ea84cd0746 0x28044424a4f8d1a))) (q (q (w 0x147c40c88311436 0xd0c26683a3149e 0x1b0407f810113de 0x7540c28031141a) (w 0x123240cc68d1236 0xf0651883c1000a 0x1a3448d81d51032 0x280618585e49033)) (q (w 0xb041628081050d 0x28364df88a88103 0x17761c585dd0765 0x20c2238c41d08e1) (w 0x248c50dc8330a3e 0x1792527c91b1032 0x18f444a4a5f93ca 0x292c4f0463d949a))))) (q (q (q (q (w 0xc448d863d0a3e 0x18f62ad85b90d1a 0x27862608b3f0919 0xc0c18686850101) (w 0x15944ea85770e1a 0x183c1d185e90c7e 0x2062a28243098e 0xc0e26184e71205)) (q (w 0x47c44289e10101 0x224a186c84510f6 0x147c2a688470102 0x90c08f830d0c7e) (w 0xe8c48d815713c2 0xb02040cb3f0842 0x2324040430d8d0a 0x147c3b84081949e))) (q (q (w 0x1004040463f8ee6 0xc0c59f88f50742 0xb7c0d2814d0c7a 0x293c08f82050c7e) (w 0x20650e868d1236 0xc0e3c9851f0f21 0xc418180811559 0x5744c0891b029a)) (q (w 0xcd2040c91b02ae 0x2040f1463d8616 0x2262040c8191236 0x23262a985551592) (w 0x5744eac54704bd 0xefc48d88191246 0x278604089ef0062 0x2972525c0311559)))) (q (q (q (w 0x289421f89e11202 0x20446489ef077e 0x289449e8a5c8103 0x147c4414901877e) (w 0x147c442493d9122 0x147c44349e19126 0x20640f1495992b2 0x249c4f94a4d9236)) (q (w 0x100421e4927887e 0xefc1dc892d0742 0x152c4f143b9924e 0xc2c4f044018722) (w 0x158c38686930676 0xe8c1df89ef0486 0x292c40c89231436 0x15c448d8a4d023e))) (q (q (w 0xd842a2872c924f 0x188418589ef06d2 0x151c4f0828d04be 0x172c25284a3143a) (w 0x110421f84c707de 0x248c50d8031124e 0x26041dc8a4b1032 0x246c526815d02ae)) (q (w 0x172e0d28081127a 0xd4430889591235 0x221c28f88948e5b 0x24b62a289e0924f) (w 0xa3422083ef0b45 0x27bc2a285650746 0x292c2a389e11592 0xefc2b64959943a)))))))) (q (q (q (q (q (q (q (w 0x8e412189ef0adb 0x151c4e949f39496 0x1c6447b8958949f 0x47c4f983390d1e) (w 0x53418185cb0e5a 0x248c526815d1436 0x25622e5c91b1032 0x1c643a286070ae2)) (q (w 0xce4347895d11ee 0x47c52586230486 0x139c4938351099e 0x53418181a50772) (w 0x260440c89231436 0x172c48d815d02ae 0x206040893d149a 0xc40408a4f13dd))) (q (q (w 0x29340ae88191246 0xf8426540819236 0x90c11b41a587d6 0xee604482c48607) (w 0xd12040c08113bd 0x2c322e5ca21004a 0x9c2b74623899e 0x2544040472d804a)) (q (w 0x249e22d88b89033 0x27da4a8c4f90991 0x286a3a4c2430e92 0x27bc1d18749068a) (w 0x2040eb80771496 0x28aa3a4c68d1236 0xd0c50d89f70616 0x1d2426684730206)))) (q (q (q (w 0x1a340eb807713c2 0x27bc40c891b0102 0x24b450e8a4b051a 0x2c5a3a4ca1d13de) (w 0x1d264ef8749077e 0xefc018833113a9 0x20448d89df015e 0x20641a18a1a9033)) (q (w 0x1d2410d8a5d0206 0x1a340eb80af0152 0x206648d808113be 0x8e42b285451439) (w 0x13341d189e113de 0x206413383430206 0x2a43a4821b0062 0x1a3448d81d7015e))) (q (q (w 0x24f2496c08113be 0x1a1416282df0bb2 0x133421c892d0e1a 0xd0c13d82770206) (w 0x18fc40c826704c6 0x28c03b80311496 0x2a43a4821b0472 0x2040eb89df015e)) (q (w 0x59a018c68d1236 0x342040c0030012 0x190c16083610472 0x56c41140d18d0a) (w 0x24520b3c3450682 0x90c44640318062 0x18fe2c2856a8873 0x290a346c2390581))))) (q (q (q (q (w 0x2bc4e447498886 0x24562a2859e9033 0x278a1a3c239068d 0x178a031c06300ca) (w 0x24c3b240658a8a 0x2143b6491b8112 0x172248dc91b0f9a 0x24c4dd492d889a)) (q (w 0x10e621c8832927b 0x18ac22486f70a81 0x256609d84ba8def 0x25763e681870f59) (w 0x26063ee81870f79 0x29924eac4490865 0x286433849df8c56 0x27be174877a93c3))) (q (q (w 0x229400580070de1 0xb94170800693e7 0xb94170875c93ef 0x52405681e09433) (w 0x87410d82ce9437 0x2b5a50ec00b000e 0x28ae16882cf00aa 0x2872521c47d14a5)) (q (w 0x2c35d4a1d801a 0x1f5c00687d7000e 0x29c05682289497 0x2c5c58983c6949b) (w 0xb8e2d882e2878f 0x293e225845b10c1 0x1e1a12bc25705a9 0x1dfa3c3c7a903ea)))) (q (q (q (w 0x1e423d4c7c109c6 0x1652529c88709c6 0x40c18a41a5834a 0x10c61fb843094cb) (w 0x2052539c3f70865 0x57c4c14815833e 0x18d4095862c9507 0x26404e8982951f)) (q (w 0x2e40f1409d82be 0x12344a84a919046 0x14724a8c3970736 0x151441c451d8952) (w 0x60c08e817e9547 0x11fa01ac149006a 0x5fa08ec3f907e2 0x1094038427d84fa))) (q (q (w 0xb4a038c1b70376 0xb4a1f8c72d04b6 0x2a7a1fcc0230052 0x1096306860f07d6) (w 0x2aae04d809f0d75 0xa62556c4490a7d 0x170a55cc2d300ae 0x1ccc2f34abd8ae6)) (q (w 0x294417b83e6959b 0x292a1f3c60f0b22 0x188256bc3e70786 0x186c1c14adb86e6) (w 0x2b6e3048adb0b9a 0x29a423e8acb0f99 0xe1410784ef0f9e 0x1f6c3ef89a905f6)))))) (q (q (q (q (q (w 0x187401887d90bae 0x1f441d085af082e 0x142c28c84f30952 0x163c2c28a4b15b6) (w 0x2b5c3eb85710b22 0x174c30a860c882f 0xe842f9860c8ba7 0x1f5c17b85d50b5e)) (q (w 0x2b5c52585d307ca 0xf9620b8b2f082e 0x141a20bc3f70fa1 0x11ac1d045d387ee) (w 0x1f5e146859e88d7 0x10f2534c58d0ad5 0xdf43104acb814a 0x23e4312437d8a32))) (q (q (w 0x11f403f48f98a8a 0x2a2e0c78a8a80ff 0x2b5e001802d08c9 0x2b6e26a84d90f25) (w 0x2b6c3d084d71129 0x21a4271878e95d3 0x2bce271878095df 0x299257cc2e50711)) (q (w 0x2bbc43b4b078652 0x135c4294b0b95d2 0xca41a04b158f1a 0x2cce08084c8965b) (w 0x2a2626383e11511 0x2cd644784d70f35 0x2ce63cf84d71125 0x2cf617083770705)))) (q (q (q (w 0xc525a0c057059d 0x2d0e1a2834101f6 0x292a5a2c5b70c41 0xb4a5a3c37506e2) (w 0xbc45254b419682 0x11742f34b4985ee 0xb4a22ec47d0912 0x16d25a5c27f04f6)) (q (w 0x184458545b583ce 0xbc43094b4d899e 0x14c0394b4f85ee 0xbbc17a861296a3) (w 0x1ae4045863896a7 0x50c0a487e896ab 0x107e158841e96af 0x2a7a377c4c10ddd))) (q (q (w 0x2b6c5774a9f8aaa 0x2aae0518aaa95b7 0x2a82577c14b16ad 0x343ae4aa18a56) (w 0x256629789588ebb 0xb8a244c5270911 0x14a452b42e38466 0x1d46294875094af)) (q (w 0x245a55bc531156d 0x14a43a949178a56 0x166629785988ea7 0x2ab2200c2190801) (w 0xe3c50f4aad8c56 0xffe1c683fe943f 0xdf2212c9bf0849 0x8b401a437d8466))))) (q (q (q (q (w 0x23ee31388fa806b 0x1bd23fdc5310ff5 0x18ac10046f58a4e 0x296e1098a5a8403) (w 0x1b8a2bcc54d0af1 0x189c56f452f8a5e 0xe4e28f83928dc7 0x362272c52109c9)) (q (w 0x13ac47a40d98a4e 0x275629189d491eb 0x1bda556c5231559 0x1401a46f78a46) (w 0x1fe293807e806b 0x25e3198649012d 0xe12324c0230e95 0x67c038474b86e6))) (q (q (w 0x1c60048371021e 0x290a087c6170c19 0x1582521c511031e 0xc55d4adf8a8a) (w 0x1d9a5abc1e31577 0x14f25acc02d0ace 0xdcc1c14b5b927e 0x1eb25afca1d16bb)) (q (w 0x29025b0c7630896 0x9ec5a14a4182aa 0xc54002826296c7 0x15542ab85d496cb) (w 0x186e30d85d496cf 0x26d21e4c3c90995 0xd124dac259049e 0x2ae41674b698046)))) (q (q (q (w 0x2dae0cf80589573 0x10925b6c2590849 0xd125b7c61704aa 0x16c5154b7196da) (w 0x15ac58985969457 0x2c4e520800c8b2f 0x1660aa870300b1 0x1fc25b9c1a103bd)) (q (w 0x14443b84b7586ee 0x2de60a581dc96ef 0x257a041c0830189 0x2c442c040c583fe) (w 0x2dee13b8b429623 0xcfa5bec1ff0e09 0x56c4fa433f8626 0xcac3064b7f82aa))) (q (q (w 0x1dcc22688569703 0x2c405586ba9707 0x2e1e1898340970b 0x27dc005800d13e9) (w 0x1b525c4c2e105ca 0xb844fb800b001a 0x3439349f785ca 0x2e2e45480070016)) (q (w 0x21a2381c1550e05 0x2e3644988790912 0x168a5c7c9c709ed 0x12942644b9187ee) (w 0x2e56273860e9727 0x36a039c42700e5 0x152421f4427814a 0x54c1a14b9785a6))))))) (q (q (q (q (q (q (w 0x178623e85e09733 0x1c005800d0441 0x3410d4b9b8aa6 0xe0a5cfc00b173b) (w 0x49431c4ba185ca 0x2e9617a8a4a9747 0x183a5d3c4d90911 0x2da25d4c5f30952)) (q (w 0xb7c3b24b69804a 0x2eb60ac83429757 0xcda5d7c2590681 0x57440e4bb18616) (w 0x2cc5cb481d8966 0x2c0068784972f 0x2ece3cb80070f2e 0x3400580070e85))) (q (q (w 0x1c3f64bb5913a 0x1fb642d800d0016 0x15825dbc4970bb9 0xc2c121836713d6) (w 0x15140c7828d0fd2 0x1d0c3fa86d51686 0x8a44d286f10dfa 0x14ec2258862934b)) (q (w 0xe8c3bd88930876 0xc42b085630a8a 0xc2c0c783669773 0x2ee43dc88af051a) (w 0x1a0c34c8707127e 0x2ee6414867d0cfe 0x151441488d10ac1 0x20a65dc883f1072)))) (q (q (q (w 0x1ec5dcc36d14b5 0x1a1432d891d0366 0x84c11e824500c6 0xfdc22b85dc8cb7) (w 0x14ec2af847d08f2 0x1bec38683cb0a0e 0x1514122865b0dda 0x20d43b58839031e)) (q (w 0x20cc3d5883f1056 0x10f442e465b8062 0x254c48e80770112 0xc2c0c783670d3a) (w 0x1dd44578897050e 0x90411d87b91092 0xa1e414865b0486 0xa3412188d30ac1))) (q (q (w 0x221443f88310a8a 0x115c1ff4287850e 0x14ec14584790896 0x24fc1b383cb0a0e) (w 0x19f43418699131e 0x10f442f465b831e 0x196c16280770112 0x22d4440830b0486)) (q (w 0x22ac44d883b111e 0xc414387bb0eee 0xcbc0be8118850f 0x269418b800702fb) (w 0xc64143426184c2 0x79413080e1001a 0x9860188037099e 0x140068a35170d))))) (q (q (q (q (w 0xd140a7820e850f 0x61c3d8414f82ce 0x20a60e789170cb7 0x246c41489550cc5) (w 0x8e401481e307ca 0xb5c5408b69029e 0xc40f282f105f6 0x53c51a89a4829f)) (q (w 0xb5c1308287034e 0x16142e885710a16 0xe842028519144e 0x17e4506860d0b1e) (w 0x2a1417d82f11752 0x18843078031006e 0x53e4c38383070a 0x5ec27b815f041d))) (q (q (w 0xc5c0be42619442 0xc004800b04c2 0x163c2c28519029e 0x2ea4506860d0c1e) (w 0xbc41c285f90c42 0x261c542838305f6 0x53c2e6860c829f 0xd045a7414f8706)) (q (w 0x9862c28b2282fb 0xa1e2f187310581 0x98436a85450486 0xb5c0be83310616) (w 0x2a4c146821b1736 0x1c4f98bb505e2 0x17d43ae800d0016 0x261c0a785e90ab2)))) (q (q (q (w 0x53e1c182f1150a 0x2a620bec6851239 0x15842c7c5e30ae2 0x151412188f70e66) (w 0xd8436a869d0d36 0xcc415c828d04c2 0x195454942618616 0x8741b48bb504c2)) (q (w 0x1c10d8b9b13e6 0x17e4506800d0016 0x9860a7837306ee 0x86c13083410c25) (w 0x2c3ae800d000e 0xdcc1bb85f9141a 0x61c3dd4261829e 0x1a641b08363051a))) (q (q (w 0x43a32ac8290cbe 0x53e130814f0b22 0x98642b83f710f1 0xcd232dc1990cb5) (w 0x151412187d7142a 0x125c56c47318616 0xf4c13985830816 0x15942d185e70bc6)) (q (w 0xa3439882c10ac2 0x1c6447b89530a8a 0xcd434589e50d1e 0xb3a2c1c2430616) (w 0x218a345c2390506 0x49c3c748498112 0xa3441d48d38276 0x2696314864092ab)))))) (q (q (w 0x1cc43eb899d101d 0x23b2398c5450062 0x2856314880f89c6 0x223446b89af11d9) (w 0x28543cf4a358062 0x1fd250ac0311126 0x2a0637e894b0a22 0x2a4e005800d000e)) (q (w 0x2c00680071295 0x7dc0fa87609533 0x2d3e31488ee95b3 0x223c44987311119) (w 0x9414c82d08e63 0x6643d14ba98006 0xbbb831e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(24,95),(25,5903647236803349586055),(26,6235720160275852370055),(27,11677712430),(44,100616052662419),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(55,923333041904107668),(56,54710239738186688332193936),(57,1067447680156934282),(63,34760011924705551143452694),(64,963870386017198219),(65,673463562802440916150167601159),(75,1582191371073917348503010435743750),(78,7932924197847889485967),(98,1302685),(104,15975704559552850944042),(108,12618090910408166268998),(111,70427603630808318149271692),(117,13761568335255637671942),(130,74962256293719262833090758),(131,1121523315976560841),(132,2028404385074964498368057458114566),(133,720663361889640587),(135,16712007869),(136,100067437764751),(138,9187582063123053093072),(139,132507057856700),(142,2028466291749516073564784185065478),(150,61479228978961233119319965065135325250),(167,2040049),(176,284754017687187865070553219097),(179,100616455315594),(186,131957301878956),(190,1950117465745121294),(209,10604478619),(210,9150634525731381903510),(256,279807093454717274161278091281),(264,80273610948643),(269,91819019944070),(270,94018043199622),(271,98416089710726),(272,124804368777350),(274,14905419600110310195234),(275,95117554827398),(276,99515601338502),(283,194620672491619),(287,13208413748962376736809),(292,10846928735012546469894),(293,10847144907794660253702),(294,10847144912192706764806),(299,824254950485901447),(303,8523413684433464967302),(304,113256879095883),(305,1035923583082487942),(306,1035927981128999046),(307,1035927981531652230),(318,6530908598401405993108),(323,287236849347309189185243791398),(327,13872496542762679066649),(329,10994736874783114616842),(331,11678351531),(332,11544125578),(340,96218408665226),(369,1117025214175502509),(374,1085463728604979342),(384,1417376),(385,13060772240176380764199),(390,1950085030084952102),(392,11289920813158069854226),(394,12081062034),(395,12215279762),(403,116560246309013),(406,932333094467453073),(415,824258248752414867),(419,100615380688935),(446,1099008064873668765),(457,11693295535792812055505823179131254668426733699104),(458,14794739153262386675778),(467,111528129662833258087972896),(468,13023977838920633810992),(472,112443752355270242096283730),(473,12027664488512367419398),(474,6937391252185562137352696987500616),(475,12027736550504451858438),(476,11142189231282564939793),(478,1121523315238314134),(480,118211392749703),(481,16711876789),(483,8523413693231168536710),(484,69521204589668203077222534),(485,12765570287955625000989),(486,232749654376493142173167067150),(494,932353985255563403),(497,109412682498185),(498,1121528809910419486),(499,136905372663977),(504,1040455770549117063),(508,96768768532615),(511,262473514573395310948597170186),(512,29922832695026112912244742),(523,711627570298839070),(527,15906513073),(528,118761685942470),(529,1085489020191482032),(530,1121530463741853863),(531,62871780364736984255660168),(536,100949253964441708053258310),(540,1035927976296177703),(558,284755831186615783449415794710),(560,238048294289434),(562,972895730300936330),(565,8892357580805304320145),(568,1080985420631179408),(575,2028466291749516060052333485178886),(578,12470404365078758055954),(579,12470512451469814947858),(580,12618090910408166268950),(600,6715331001493094449206),(626,12618009843415447429145),(628,118211795427475),(632,1121521666105114777),(633,125359158403281),(634,136354006221005),(639,827009236169668756929677746190),(651,247616118703174372530829410332),(652,125359158263965),(654,121510599164060),(663,26599578080260235488075790),(666,96218408689806),(675,227),(676,136355079839911),(686,96768768458795),(694,1044962121573064870),(700,2454431560583041301546289728946210),(703,7627077366491404415415201427030088),(704,13282196222757367775272),(705,19940752691209069401735408180477222959),(711,13651712074081249280050),(713,1080992019110232232),(714,1117020816129196200),(715,9150666051479267508390),(716,10551929453568162258958),(718,8412683685340961161351),(725,1639370194860736556),(726,1639371844329504812),(730,86441664338046867269173273),(731,131957301805228),(736,819684821210210321),(741,8486326528305781686415),(743,10551929453568162258970),(745,104576031423286146071388186),(750,247614002861602096447494873094),(752,13651113095330339184727),(759,289712427268365160154757873716),(760,1675405039931916340),(763,136355885252788),(765,15089733908563597942790),(777,819754099772031030),(781,132506721951920),(783,55011991501149145550733358),(785,118207567044679),(786,28455207006),(790,14351864145614343323654),(791,8486466158039661658246),(792,14499438098204019736582),(793,14647012050793696149510),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,1396179110161997862),(799,1121528813870399654),(800,4722803383716721328160),(801,3547451),(802,136903694622889),(804,118211594018951),(805,3350799),(806,3514641),(807,3186967),(809,3514649),(810,386265704227634084221318062094),(811,3416349),(812,3514653),(813,10469236763),(814,3383583),(818,3514655),(819,19261292638),(820,14499591230488700059682),(821,14647165183078376472610),(822,14794739135668052885538),(823,14499591248083033849922),(824,28992077918),(825,788217906391629963),(826,3186983),(832,20335034462),(834,3547439),(836,2892087),(837,96768767647783),(838,1360178899908419626),(841,3547447),(843,3350841),(844,3416379),(848,87421510336535),(853,80273610948709),(854,3187043),(855,2028448957264014187361744988487686),(856,3187015),(857,14647165200672710262850),(858,3318099),(859,14942313105852063088706),(860,15052993570294320398402),(861,711649014735487006),(862,114363101986891),(864,1040449725315375251),(865,262466865186225991416331452422),(866,3023183),(868,3481935),(869,3514703),(871,316941969865886788396133883930),(872,3187027),(874,1035908187906162790),(876,8486322025257252274310),(877,129757137567861),(878,3449175),(879,2974039),(880,3514711),(881,124525262923408076350095440),(882,936862535235526815),(883,3383643),(884,2842911),(885,3514715),(887,14564352151),(888,80273610948722),(890,27506309415048039130251290),(891,34155733468823776722681870),(892,1080944184179867760),(894,702641815480746012),(897,100615985520787),(898,12148015261),(899,3449191),(900,24093130846),(901,6973689009563667505206),(907,2973999),(908,3481963),(914,851280396406726710),(915,1116972981198831736),(917,3481969),(918,127008760782983),(919,1544765462205054998),(920,74961887138095427477766191),(921,3449203),(929,80273610948714),(931,2454451367624149564049094705676313),(932,132502963167313),(933,1482912),(934,4722762847470307696671),(935,8117414157133615882380),(936,100949254004974105169363023),(937,103367400792108542938767439),(938,3383631),(939,27918336094),(940,28186771550),(941,2842959),(942,1026919683100868776),(943,14161469587),(947,1049465169229701254),(948,11812462737),(962,684627416971264024),(963,6420169582762187407393),(979,86441553801710807428620317),(980,9150287705671201398812),(994,74962293182703809416765640),(995,55011991501157942717718582),(1003,1630362445917470767),(1009,544755278406032920444406988938),(1010,10551947455322220896270),(1012,819735405792378934),(1014,927840490828922958),(1016,963869287847886934),(1018,80273610948698),(1020,810740302641627182),(1021,34155069322960886986653713),(1023,232756606401022273084432007182),(1025,5829873742162616893457),(1027,1040449725382910156),(1029,114363102494918),(1031,38690090776634818377809945),(1033,1630433364417462314),(1034,968361891486474387),(1036,1040445877024710791),(1038,7932816107608877383704),(1039,968389931650171026),(1040,7932816107058786025568),(1041,98416425255046),(1042,8486470663288824971398),(1044,10552240223382927564814),(1060,927804198555361295),(1078,14315123807345938333762),(1119,783705507583754289),(1120,1040455773166624934),(1121,196819561537603),(1122,196819561537571),(1123,932356736584630410),(1124,125908511481958),(1125,113813011112078),(1126,11142049619144025038865),(1127,2548015),(1128,2941231),(1129,963853886832238615),(1130,1117019159009239136),(1131,1117019161626460249),(1132,1117024659184681049),(1133,1288079523354763286),(1134,3449209),(1135,1026940026482163865),(1136,13872496542763753201752),(1137,316941969755170267668999782422),(1138,13023824671998182866958),(1139,27717009502),(1140,576512433376870426),(1141,4722911482202540408888),(1142,4722803383716721393696),(1143,4722803383716452892704),(1144,8855473062466563088465),(1145,8855148803293056737310),(1146,136903627759817),(1147,3481959),(1148,38689869460746878073749542),(1149,4464634545523806421080),(1150,74962256293719262832951494),(1151,936862535503929483),(1152,8523422700980246069390),(1153,8412692695292820635790),(1154,911162559004888579686309167121),(1155,3547423),(1156,11142297321521979711530),(1157,1080949679992873053),(1158,28723642462),(1159,2482463),(1160,846813858651195502013163159567),(1161,106389641527148872540037137),(1162,13355960682703672369194),(1163,1288079523354763278),(1164,8855198355534348337206),(1165,927828394320977935),(1166,1360145914559586318),(1167,91280319559469721832374286),(1168,932354531118497878),(1169,968374535870169230),(1170,16617114724944771795730637837180223498),(1171,1080926589241925649),(1172,16616688737389691836617105506075492358),(1173,7933005284633293947047),(1174,111225898279992691517685777),(1175,11179150264627227738126),(1176,10551974489564368805902),(1177,136904768675993),(1178,968361891486441614),(1179,96218408771726),(1180,932341340871843994),(1181,963850593868234838),(1182,38689094571364202219560982),(1183,3514721),(1184,16174620832),(1185,2744623),(1186,3449143),(1187,2892123),(1188,2580767),(1189,80273610948704),(1190,1040449725382910154),(1191,716150961873731630),(1192,9150553447189965881490),(1193,3481903),(1194,100059182391339),(1195,5866722219609308266574),(1196,12617969311018801094687),(1197,716150962276384814),(1198,927828395126538267),(1199,1310877),(1200,2810143),(1201,8412683685342639022215),(1202,2547999),(1203,127005875363990),(1204,4722789847626051534862),(1205,824246153252077704),(1206,792729753295634571),(1207,103365838479520),(1208,11745468576),(1209,1117010367546597430),(1210,2892119),(1211,136905573982361),(1212,132503769030816),(1213,932341891634380959),(1214,16174653600),(1215,720663361889706131),(1216,1080950782457413659),(1217,824241204979908742),(1218,932341340804694166),(1219,16174776495),(1220,968361891486351495),(1221,6442836011),(1222,2892111),(1223,3416411),(1224,2842967),(1225,104576326571191325424279578),(1226,2744607),(1227,39881018441148734236699133739830263822),(1228,136350046101534),(1229,16644055153),(1230,136351656714294),(1231,62871780463815627778539664),(1232,126450683011155),(1233,13208413754460270542886),(1234,4464548966684787605536),(1235,711631969956159518),(1236,86868331618334),(1237,63228831621216),(1238,85768349671451),(1239,136354877939814),(1240,232747236229651964539936358414),(1241,74961296747737513472761911),(1242,614091105974070521880817033383),(1243,1310781),(1244,1035914786183626779),(1245,4722789838828884639758),(1246,16644964481),(1247,2040037),(1248,1080978823158759568),(1249,8855414550312466382990),(1250,87421711663243),(1251,131955691233424),(1252,1040445877024571527),(1253,3039547),(1254,132506721845357),(1255,968361341596418201),(1256,1035927975893524519),(1257,69823804979453883109982342),(1258,12322934001327489499150),(1259,15200693644016407478328),(1260,1414180314129186847),(1261,113812742193233),(1262,1400645325454360590),(1263,13577312604388730871887),(1264,576512433376870442),(1265,2028404384168011861222355525255174),(1266,3416435),(1267,1360145914492403726),(1268,87421711761550),(1269,2941243),(1270,1914056233065988134),(1271,97318524043280),(1272,1116988373153439787),(1273,810742502202163314),(1274,788210208669253766),(1275,8486529193589360418918),(1276,13208332681418425950255),(1277,932333094467453063),(1278,824246153050742926),(1279,9150310227517561577527),(1280,1666395641519685687),(1281,1666395090623021111),(1282,819750800968704143),(1283,136355885293748),(1284,648571126053855247),(1285,96218677321870),(1286,1876088),(1287,1414193508939915290),(1288,1630362445917274159),(1289,3416427),(1290,684613671464960032),(1291,106389641527148872540094481),(1292,8412526043962652614802),(1293,788217906391621767),(1294,8412526042313250930856),(1295,282280555275775397087943393298),(1296,8486326528305781686406),(1297,1396207697464320022),(1298,1040449725315760270),(1299,1026942225639629000),(1300,936862535503962271),(1301,792729752087707787),(1302,117658213859355),(1303,74962293209726508034818248),(1304,968389382498336903),(1305,16624574910307145563291670),(1306,9150620972043962384416),(1307,977398780709625990),(1308,316941969755201819257287737366),(1309,6715398548333900587023),(1310,2596388618048186536226288233037846),(1311,10551929440923711389721),(1312,100617461948563),(1313,316947410253449497213042688029),(1314,4722789871818260496410),(1315,1080992019110232241),(1316,111230362982076263191945324),(1317,810742502202261534),(1318,815247750492995727),(1319,1080977166776803345),(1320,132506990739625),(1321,1116976276981891161),(1322,12617752729),(1323,104576031414278396255133725),(1324,10551960966121103007766),(1325,2089335797133173826439968242941962),(1326,1040449725517127830),(1327,1878064824006098994),(1328,10551947454772062371857),(1329,716156463458951310),(1330,14161445043),(1331,38689205319406831901343773),(1332,1121523315976249510),(1333,1085494518957400233),(1334,871548476862227118711013711904),(1335,11342708881),(1336,1035925232752582790),(1337,100949253964441708053258254),(1338,1286297),(1339,576512432705716250),(1340,12617752721),(1341,4722789852024635015190),(1342,38690090763120168722120729),(1343,118761685926023),(1344,702641815480746077),(1345,7932924197847889428614),(1346,16174776489),(1347,1950088878576943126),(1348,8597218685024632193230),(1349,4722789871818260430877),(1350,1035928531555958952),(1351,136123914015001898205888760669593382567946),(1352,510085402036187522577743298694),(1353,8412526040113757782109),(1354,13208413754460270772294),(1355,136904701575337),(1356,1026919682631073888),(1357,8560329705974532849870),(1358,1085492868750647503),(1359,1080992019110232231),(1360,1558296054712582175),(1361,8486321992267675230262),(1362,7302553858654636807934968194465862),(1363,132506990485680),(1364,914318695957905547),(1365,932325396946477086),(1366,12987016787981905813536),(1367,1441853),(1368,127558852591655),(1369,100949475365906288218857546),(1370,1040450275608510671),(1371,10551893412126692425745),(1372,96768768704678),(1373,10470252679),(1374,111225898316026438285582384),(1375,12282150963),(1376,100617260769449),(1377,4722789838828884672534),(1378,10737918001),(1379,100949106390483070995275783),(1380,1044962122311327951),(1381,936862535503962257),(1382,1896078671618916402),(1383,6775131975356348764950071230414920),(1384,1540145),(1385,118761685827607),(1386,103365905473693),(1387,118761685573767),(1388,684626314707345437),(1389,117657945710681),(1390,720663361621205127),(1391,13208386729564038815782),(1392,1080959579356135568),(1393,132503768924305),(1394,2068998919981883390543564107759622),(1395,118761685434451),(1396,136349643120727),(1397,16174522513),(1398,132506722107537),(1399,716156463526002742),(1400,8412566572510404124811),(1401,5829855740962542395422),(1402,118761684885575),(1403,12322848430735546228806),(1404,11745435808),(1405,972895731106177177),(1406,1666456664415027250),(1407,1286177),(1408,13466573562360965169186),(1409,67963555842068352477073370509482319890),(1410,132506990542993),(1411,16443400371),(1412,1630361895557480459),(1413,136353804386393),(1414,118761685434439),(1415,1630361895557636173),(1416,2434149150677748454006948261855266),(1417,8412539550912639918227),(1418,7896134288640320413774),(1419,15503769766),(1420,127008090284233),(1421,132506721296433),(1422,16174547089),(1423,9187518998982964994201),(1424,87971601793039),(1425,8560329705972183711912),(1426,127005875232903),(1427,6774859662702258768415708425093199),(1428,9187564044325960188108),(1429,1121521666105204940),(1430,134702456807590),(1431,16712007861),(1432,4722888963654916227154),(1433,972895727415115923),(1434,83569997979735),(1435,13208765036330985783399),(1436,83570534850647),(1437,8523373161384344993938),(1438,1433773),(1439,16711876821),(1440,96768768655499),(1441,12282396838),(1442,9003092092840800911532),(1443,851272699154243614),(1444,1085466478122352670),(1445,128104850071694),(1446,127557711364185),(1447,4464548966684519170080),(1448,918845935957803149),(1449,819754100107386934),(1450,136126905203972540194209550650157849239558),(1451,716158112726368391),(1452,128106460790951),(1453,129662016957052695708631072),(1454,1482928),(1455,1026917483809177768),(1456,7600761199081552486428),(1457,128105387032745),(1458,8486313020257289437351),(1459,16175112368),(1460,12282093703),(1461,824246703410618515),(1462,9187577558970112794791),(1463,9187559516534056755367),(1464,9187577558970112794774),(1465,720663362090942603),(1466,963874236187082838),(1467,648571678896660496),(1468,824246703410593945),(1469,100617394987177),(1470,12148007069),(1471,6752296548333794738314),(1472,136904768463029),(1473,927820695659610193),(1474,7637740263321761865758),(1475,100617462005907),(1476,1026919682966675598),(1477,1116991675178483832),(1478,1540348726748053526),(1479,72543556027690973073178768),(1480,13355924648408021327914),(1481,1103500670391722134),(1482,136905573982421),(1483,74961997935707891241967775),(1484,118209782366361),(1485,124806650757288),(1486,68915413320611904489603206),(1487,8412526040113757872262),(1488,12617900201),(1489,1012654900665982928595003260938),(1490,6641625098238087536670),(1491,103367622207080622914215958),(1492,792729753228730503),(1493,5829819707764255350814),(1494,118209782366355),(1495,127005875388591),(1496,1396179110161997846),(1497,810742502202212376),(1498,98967590600810),(1499,2373289537630070148210128476233734),(1500,17115838850117680253771304298539532298),(1501,86871888322587)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2253604,get4 s2253604 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2253604 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c3c48129105d 0x20ec539882c91a7 0x7b40f7877294e7 0xb0c4878916977b) (w 0x2a664458a98977f 0x2c00680070da9 0x233c31e4bc19132 0x223414682430582)) (q (w 0x2c6c4498833111e 0x186c1c147318e62 0x18942ff85608c37 0xb0433f89530e0e) (w 0x22342a282430e62 0x225444988330062 0xae4591888f051a 0x17fe01880370a8e))) (q (q (w 0x178c31e85fd0ac1 0x19fc4f289450e0e 0x151412182c10cfa 0x221c43f828d0616) (w 0x1cc644088851062 0x10ca467c00d13e5 0x17fa4a1c2c31286 0xbac17b82d7029e)) (q (w 0x2145df45ff8c36 0x57c5d3886893e7 0xd9c17f8343023e 0x19f433f86990dba) (w 0x2d3422e88689637 0x223408f815f0a8a 0xd042b5834505fe 0x63c58d82c10472)))) (q (q (q (w 0x31410187b30f26 0xe140f289f30fa6 0x2a6440d828d06e6 0x21e444788950ee6) (w 0x53c2ff80311126 0xbec17b82d70a8e 0x17fe30d82eb05e2 0x2d34431848910a5)) (q (w 0x56c0a5815f0c5e 0xfdc2b58345023e 0x141c03b823907de 0x1b84375891d0582) (w 0xc434e869f12a6 0x12f443b462f851a 0x1b7449f853d0c52 0xb041d1867f0d06))) (q (q (w 0x8e42b481e5169a 0xe1408f814b02be 0xda41a18341151a 0x18bc1b3836505fe) (w 0xd02317c28d0062 0x19c417f86850d1a 0x14443e0862914ee 0x18be14680310c5e)) (q (w 0x1ebc08f8ba70efd 0xe1449181e30406 0x34448e836900ee 0x1d6433886dd0d0a) (w 0x63c3e087bf0c52 0xa34018862f030a 0x1a3618686708c5f 0x1eac3dc86290486))))) (q (q (q (q (w 0x22f2491c0310f82 0xd9c4ce86290616 0x19f44a986990c4a 0x90c4584ba78062) (w 0x245450a4bc39082 0x79410185ad146a 0xdb431b83850e46 0x14141b280ef06d2)) (q (w 0x284c1c683f507fa 0x2a2c53b86eb0d32 0x2f0c314890d0eae 0x24741608213002a) (w 0x248c288818f174e 0x16e4146862f1646 0x203c3cd40ef8062 0x18a428883850406))) (q (q (w 0x22dc3dd837303ee 0x53c0778bb50eee 0xbec17b82d70a8e 0x17fc018803705e2) (w 0x3be062861b05d6 0xdac53b818b14b5 0x21fc06882ff06da 0x8e42b58731151a)) (q (w 0x1a1448e82c100f6 0x1ec414686290ce2 0x211443d8771110e 0x53c06280ef1102) (w 0xbec17b82d70a8e 0xbac2ff8031006e 0x5f433840ef8c36 0x221c3e88629010a)))) (q (q (q (w 0x5f601888810ee2 0x296c53b80ed0bcd 0x3441a082a705fe 0x90c2a287c90fae) (w 0x2d242b583190fb2 0x1ec11c87cb0faa 0xa3448e82c1010a 0x284c3ac873305ae)) (q (w 0xfd633886850eae 0x1f6c04281f1122d 0xc4486866507ea 0xc2c1a0876a87eb) (w 0xb041b3823905fe 0x1ddc3b2828d0332 0x19c434c868507ea 0xc417d82d70eae))) (q (q (w 0x7c44f943f58c52 0x1dec3ef862f851a 0x18bc3f04731916a 0x1cc41fa88b70efa) (w 0x5f417d82d70a8e 0x17fc018803701de 0x186c16b82fb05d6 0x119c2ec40ef829e)) (q (w 0xfd629887fe82fb 0xb1416080451251 0x18be0c385b48bff 0x892398c205070d) (w 0x1ffe2a8826d0642 0x2e32407c0931361 0x2243b949158dc2 0x24a623e8a009247)))))) (q (q (q (q (q (w 0x28062ac85550c15 0x10cc1d583f71155 0x90c4554a15886a 0x28d6162891d1076) (w 0xe1a5a4c2e9070d 0xeac21a4ba785de 0x66404281ce978b 0x2f2614689f2978f)) (q (w 0x2f2e0ef81a11275 0x29b25e6c03111cd 0x641254a6d89be 0x113c15085aa979f) (w 0x25fa2d5c5c90b86 0x27c4e4497f833e 0x1af603b86bc813f 0x1212384c7090ac1))) (q (q (w 0x2840ef49c98332 0x2f4e28889a497a3 0xb425eac7190b3d 0x6840854bd78156) (w 0x2f660ca862c8217 0x1eba534c25114d1 0x11843384bdb830e 0x27362b889cc88c3)) (q (w 0x76e0a1819f03b5 0x1dba5eec3750fe1 0x1dc2ae4905920a 0x29522aec1cf06ca) (w 0x8241c44bdf86e2 0x241c321855c97c3 0xb9417087f08abb 0x2f725f0cbe117be)))) (q (q (q (w 0x2f843c74bdd86e2 0x2f8e0f581ef0f5e 0x7a43c78bdf0f5d 0xb843b787f103da) (w 0x18b20f6c2e505d2 0x15743384be5826e 0xd6e1ad8a7a8abb 0x17c25f3c5110795)) (q (w 0x1dc1684be9892e 0x29dc3328283122e 0x1d5a5f5c199121a 0xc2c43a4bed8062) (w 0xfc3164bef905e 0x29640e78131026e 0xc4338403f830e 0x2fce0ce8a7697e3))) (q (q (w 0x21d41858a2d06c5 0x2fd601888e8945b 0xd4450b86891761 0x1e3c4698b0b10ea) (w 0x21cc43b882f17c2 0x7b4174876f05d6 0x219a344c8690062 0xdb431a4bd397a6)) (q (w 0x1a245e987ae97ef 0x116c01881ed10ee 0x21cc174876f10d2 0x298443341ed85d6) (w 0x1a265f0878f11a6 0x11c646584710879 0x11c41f78aa110cd 0x73c55b807710a6))))) (q (q (q (q (w 0x1b9c34487af030e 0x14fc37d86f3120e 0x7b60f687ce88e3 0x3143d781f717a5) (w 0x21a422d803110ee 0xbac43982e90ede 0x61c2ae41ed83da 0x219c1858bea8abb)) (q (w 0x7b44178be310ea 0x21dc43486290062 0x1b9e10183888d13 0x232e34f851116b5) (w 0x2c2c0fa8a2d10ce 0xde43d786e70f1e 0x21a4314803106d2 0x7b434487cf10ee))) (q (q (w 0x7b60f68383105e 0x21a2344c61d0705 0x183c26780310402 0x18841c285a503ca) (w 0x1dbc3f883730bea 0xb5c17282e905c2 0x1572100c14f10e6 0x21cc434862b0062)) (q (w 0xda44348be3029e 0x8041bc87af03da 0x8041c187cf03da 0x1444320455d83da) (w 0x1dbc22d886714c3 0x1ebc1c481e5040a 0x53c439862b06f2 0x21a42ae838316b7)))) (q (q (q (w 0x8060f682010062 0x15761b48a2d105d 0xba43b7845b08e1 0x21cc31580310a16) (w 0x1f3c4348be3029e 0x10441ea886c88e3 0x14f429f849b007e 0x199449f81b10366)) (q (w 0x157201fc1870cb2 0xde43d7803f0d3e 0x1fbc435884306d2 0x18ac018850b105e) (w 0x21a45f1814f10e6 0xe0c0f682010f9e 0xfe10081ed08e2 0xddc5ad82e50fe1))) (q (q (w 0x6c6434803106e6 0x17240d9c5710c19 0x10440f283a68823 0x1fc422d85f5070a) (w 0xb5c17482e10ede 0x2e840a788730c56 0x1dbc22d8640874f 0xe9c1c3873103ca)) (q (w 0xc4434862b0362 0x142c01f814f10e6 0x5f201fc1ed0402 0x8ec19a41b185f6) (w 0x72c19d41ed869e 0x6445ec4201858e 0x10460988be4874f 0xa2c120823b0211))))))) (q (q (q (q (q (q (w 0xa344f04109850a 0x126e185887108e3 0x15762f18be90bcd 0x1ab432cc741046e) (w 0x21d2356c6350c76 0xfc40b882f0936 0xa2c5f9449b8062 0x17ac07484850c6e)) (q (w 0x1d5c4f285e30bce 0x67443346b58d6a 0x61c37387ce93c3 0x28b61c183790f5e) (w 0x2d6e19c83510f1e 0x47c0e581e30f9d 0x2d6c5e9c077030a 0xd9416082c705ae))) (q (q (w 0x1a143498871051a 0x90c3ab86710d32 0x2dd61b98b7496b7 0x1e3c16282d71459) (w 0x18f419d835117a6 0x17b42f14a2d8616 0x2f6637f8225046e 0x2f863e780c50f5d)) (q (w 0x2f6431b81910316 0xa2c1428a2d0482 0x283c238836103da 0x1a1434988750616) (w 0x1d5c338869913ca 0x1fbc435884316b6 0xc401f8817105e 0x28b643488770c52)))) (q (q (q (w 0x53c439862b0935 0x18da24dc869145a 0xb02516c08f0116 0xb1a5adc2a3050a) (w 0x19c43428a7717a6 0x1f3c4d9838497c7 0x2f8c14584111367 0xcec0f6834b0c6a)) (q (w 0x1a143498b5b0c7a 0x210c43b86290ce2 0xc2c1b487ef10d6 0x1c7c35883b297cb) (w 0x17242d5844908aa 0xd621d9c62b0ac6 0x19b42ff86950246 0xb1400983b30aee))) (q (q (w 0xa34568831f0486 0x2d6c31e833b17c6 0x1a1434987070e52 0x18ac338875911ce) (w 0x2f942fc814f10e6 0x210c12188750616 0x205c41787ef10d6 0xda44348031007e)) (q (w 0x2f9443a43598936 0x205c01888690936 0x1eba1d9c82f007e 0x15de1b4836d14aa) (w 0x17fe353818b06dd 0x15dc31a866d0c5a 0x15de1a8834b0f1e 0xa3c26d89c90281))))) (q (q (q (q (w 0x18d419188eb0bca 0x18b415186d70ca2 0x39448e86390002 0x21ac4218bb117a6) (w 0x1a143ab89e50fde 0x1d6446e86710d26 0x27842bb830b0c52 0x21ac4218a7710e2)) (q (w 0x21d418586290fde 0x1c042f6863a8283 0x1ad407482370bca 0xa3e3ab89e517b2) (w 0xa3c53d81d31365 0xd7415f8bd90c6e 0x504146828b050a 0x90411d88750616))) (q (q (w 0x1d5c33289e50766 0x210c43b8629121a 0x205c41787ef10d6 0xda44348031007e) (w 0x19620a0c3590936 0x104404a428f8e02 0x112422d871f0026 0x9d416285c90b56)) (q (w 0xa3c325863b04e2 0xc7c5f1828d0516 0x210c5ad83350676 0x1d5c4f287ef10d6) (w 0x1ca433886930d0a 0xe0204ac62b11ce 0x1f3c4698271841a 0xb5c16f876f0e62)))) (q (q (q (w 0x2f82147cbd30586 0x210c31d85fb06da 0x16021d9c7ef10d6 0xa9c2e385c307ae) (w 0x17fc20045778546 0x15744f085770cda 0xc7c1d987150e82 0x21ac53b828f06b6)) (q (w 0x17e41b4882f0fde 0x1a144f2814f10e6 0x2fbc47387290ce2 0x3a45d8428f8eae) (w 0x8dc3808639063e 0x1ab419185e30bca 0xa3c146828b050a 0x21d404a82410476))) (q (q (w 0x19c44f2869317de 0x1fbc43588430eae 0x17e424d8031105e 0x18ac01f881706b2) (w 0x21a40a0814f10e6 0x25646987ce807f 0x17ea0a0c90f0585 0x16cc594428f824a)) (q (w 0x11aa1acc5d70bb2 0xd821acc35908d2 0x15142f3435b851a 0x164c1f5860e8767) (w 0x16b2234cb2f0bea 0x1dc0f0446b9602 0x168a24dc685123a 0x15de2a287571426)))))) (q (q (q (q (q (w 0x245a2d5c3250681 0xfdc50845b38126 0x192e1278b428bff 0x2f72319c6330c8d) (w 0x191e1c2838905ea 0xe141c482f516e9 0x196647285408ca3 0xb1a0bec58902f9)) (q (w 0xda336c1d1121e 0x1dc11c82bd05a6 0x111c51c469585ae 0xe2353c3a509a6) (w 0x11243bc403987da 0x28f21f6ca4f0eda 0x135445d46ad8312 0x1ad629f853d08b6))) (q (q (w 0x21523b6c0871375 0xfac27b48178896 0x20be307860d0952 0x119c2c882f90bb1) (w 0x234c09787808b23 0x5941a248e58966 0x26ce04981d0921f 0xb9e173824f05a5)) (q (w 0x175a4e4c9610911 0x90c4b449e18b62 0x284613b8b2292d3 0x124c203808f16a9) (w 0x141428387e50906 0x23b44c783d5120e 0x14443ab86410ce2 0x14441c94a398312)))) (q (q (q (w 0x22d43dd884b1002 0x212c4008a388727 0x212e45a87bb1136 0x20f251ec3a301b1) (w 0x1ab2527c76b08b6 0x13f425d46ad8a22 0x24344768ac30dc2 0x233e45288ce89fb)) (q (w 0xc3611c830d0df5 0xfd210dc21b0681 0x2ab21fac09307ee 0x1ae21d4c4490752) (w 0x1f92580c5150a26 0x66456147e5920e 0x2d5612a8b429653 0x2d6e2a8854d0c05))) (q (q (w 0x20c25e9c5850c21 0x141a5eec8670276 0x1d5c320898f080e 0x13541c94be18a1e) (w 0x6e21c9c8b71102 0x87c10d4be380da 0x87e4f888b68437 0xcea0bec2f902f9)) (q (w 0xc2c47449dd93ba 0x27c611c868c91d3 0x1bf25f2c3ab0ac9 0x2fa60058007001a) (w 0x2c003800d0df1 0xc2c23e85e697d7 0x2fce2ff87da97df 0x2fe60cd819d0c6d))))) (q (q (q (q (w 0x1aba23fc44508fd 0x272c1b34bfb88ee 0xa344ec49cb8bce 0x295e2888a5693b3) (w 0xe125fec2b50ba9 0x90c56f4bff8406 0x168c28085e69803 0x7ac3f286ec9807)) (q (w 0x53c45b46ed94ae 0x1fea52bc8b30fcb 0x1d8a3fdc3f70312 0x2e2a602c1eb03e2) (w 0x1f72603c37706e6 0xa344594bab9756 0x8b411882fc9813 0x2c761068b1c9817))) (q (q (w 0x200e60288030ec9 0x1ecc3e98187156d 0x30360f282090406 0x1eca607c1eb14b1) (w 0x15143eb4c1183d2 0xe0a60ac7b91827 0x4a427e4c1785e2 0x1c3fa44fd89ae)) (q (w 0x1f0260cc00d0016 0x1dfa60dc8870d5a 0x1e8a60ec1ef03d6 0x307e60e878103ea) (w 0xe141c182fb041d 0x2fae4508bea9843 0x308e3c684e310c9 0x3062612c199110d)))) (q (q (q (w 0x138c3b04c1990fa 0x14fc611844b0efa 0xbbc3984c278a7a 0x1e3c0fc876e9853) (w 0x1dfc0fc87628f1f 0x7d45f44ad995b2 0xddc6144c2b9766 0x30be2f9811a985b)) (q (w 0x30c617782fb17d5 0x30ce17a820b0711 0x14fc611844911b1 0x7e43c04c358a7a) (w 0x7bc3b04c3783e2 0x1dc261ccc370eca 0x1eb261dc8550112 0x1ef261ec78d03ea))) (q (q (w 0x1eda61fc79d03ea 0x30ae6158bb303ea 0x932620c5ab1685 0x12bc08d424d84d6) (w 0xfb208dc1b7037a 0x1d720dbc2ef05e2 0x82c5d341bd941a 0x26ec36e8910895f)) (q (w 0x310e22189118eb2 0xdc460c4c4591de 0xfb432c4c4786ea 0xde453c4c499236) (w 0x24f44ae8ac294f3 0x14ba4aecc4914f2 0x258446d452f8756 0x24f442a88630912)))))))) (q (q (q (q (q (q (q (w 0x258609484d703de 0x4a426b81ef1889 0xb4412496192c2 0x23ba624c345099a) (w 0x82c3234c4b8892 0x183427585928c8f 0xabc0df4c4d8c1e 0xe0a0dfc3750706)) (q (w 0x313e17780db0566 0x12ba0dfc1bf041d 0x18242b444af86ea 0x10642eb44c7898e) (w 0x119c17d8807129a 0x314e08284ca98a3 0x73404281990ee1 0xe6c27c4c5583a2))) (q (q (w 0x83c1b8838298af 0x31661188ae105fa 0x26ea578c37515e1 0x2b0a62dc76f010a) (w 0x1dea5edc64717b6 0x1a3262ec8630896 0x31864388c5f851a 0x267c26584a11539)) (q (w 0x156c52e83bf1192 0x1d742368c4e933f 0x24ac27c839f0736 0x2ec26684c907c6) (w 0xd0c18a80090206 0xf8e04986f68177 0x11b61df88c918a5 0x23240828b1911f9)))) (q (q (q (w 0x260a082c55b077e 0x73a37bc34504ba 0x11b247ec2c70092 0x1a1447e446d8ab6) (w 0x22c48686710cca 0xd140168a2091fb 0x8b45aa475f8ebe 0x24c22486589257)) (q (w 0x108232cc87310a6 0x12942104b558ace 0x132a252c3bf156a 0xddc60b4c4f877e) (w 0x27ce4f9877c982f 0x306c1c18a7905ae 0xae4603821f110e 0x18842f4860298a7))) (q (q (w 0x2374379853d0a16 0x173462a86610cba 0x15c4610838314f2 0x1c5ce4c6381de) (w 0x31965a18b9d8016 0x305c6298c6306e6 0x3bc2aa892b029e 0x275e47389d698a7)) (q (w 0x314a5edcbdb18b5 0x14643104c53823e 0xe0c1948c210b9a 0x305c1a1875d06e6) (w 0x161e07785870aaa 0x267e4608c51133d 0x161e4958c530b0d 0xdcc1c182fb18a9))))) (q (q (q (q (w 0x308608f80fb062a 0xd0417b827b0bb1 0x199461082b9151a 0x3ba610c443121a) (w 0xe0c19486210b9a 0x9ec30d4c5186e6 0xc54002826305ee 0x30841a1834518a2)) (q (w 0x161c47688ef0a16 0x161e0b581ef0572 0x186e0cc811f1585 0x132c61183a307e9) (w 0x294c0cc861b133e 0x22dc58584cf0572 0xec21fac547029e 0x1c4439e8aa515ea))) (q (q (w 0x167c205866f072a 0x284c4f287070b46 0x235c2a287570eb2 0xae410f88bd07ea) (w 0x214458584cf0b72 0x138c0a788b7114e 0x5ac2c384dd09c2 0x66442a43f583de)) (q (w 0x7440e680930b0f 0xde41bb8a928c37 0xb1c12682c28cdf 0x1bec31b86850cf2) (w 0x11241f1854107f6 0x484092828d0126 0x21cc32c887110a6 0x9360f787ef1086)))) (q (q (q (w 0x21fa1f1c66718a9 0x13e232cc7b90d5a 0xf7e26484cd07be 0xe0a27cc57313ad) (w 0x1bee1a08a8d04ee 0x7bc333c6670c35 0x29e43b74711823e 0x1ab416b87af1792)) (q (w 0x21c45ba88670706 0x12343778b3e8d5b 0xcbc53c81188ddf 0x240a3f7c37318b2) (w 0x19bc29e4903877e 0x197416b86f30706 0x240c03b81d11362 0x2ad426384e70fde))) (q (q (w 0x230411c833d0dde 0x26fc35683bf02b2 0x24ac2a382b9023e 0x131c0828bda898f) (w 0x5ac3888547023e 0x131e1fa896103de 0x40c5838b950919 0x1bc177820e8cdf)) (q (w 0x3fc07a8383070a 0x183418a875d0c2e 0x13345958567165e 0xd0c495866f0992) (w 0x934037c9bf068a 0x156c4b0816b0662 0x214a07ac4c707ea 0x1882356c8731896)))))) (q (q (q (q (q (w 0x8c41b985b70946 0x2c1c18a8951091a 0xdcc5a246ef8206 0x6fc57047118462) (w 0xc543ae80bb01fe 0x12ac25684a90e22 0x13241ef839f0736 0xd1412e83431256)) (q (w 0xae41a180f50dde 0x156c12684c702d6 0x2ee198896107ea 0xa3434e82d713d9) (w 0x21c443389d90706 0xbfc495806f16ea 0x1be1a282390686 0x11b45ba8ad118c1))) (q (q (w 0x24ac1a2823900de 0x5ac26380bb0a8e 0x2c5205dc3f512c2 0xe0c21082d7101e) (w 0x185c08f82390ace 0x17d42f9806f1686 0x1be26786110c1e 0x1ae40e8828f039d)) (q (w 0x250c34183f30cca 0x11241c182d7123a 0x229c10f88b70126 0x308c6038851101a) (w 0x5ac495806f11b2 0x138426e82b903de 0x2f243b7406f89c6 0x1fc41c182d705de)))) (q (q (q (w 0x129430b887110ce 0x3d6495860f0bea 0x151c07a81051615 0x5ac05d806f099e) (w 0x1be1fa896103de 0x47c1a1866f1891 0x1bbc62440bb92ba 0x2ec333811f0686)) (q (w 0x1fb46258bea8177 0x2ee05d86ac81eb 0x98c54680050629 0x183c2fa8b4304f6) (w 0x1b2c27f41bf8c22 0x24f4224890d023e 0x23645858c230126 0x2ec26781bf099e))) (q (q (w 0x25840f7816b0572 0x177205dc06f07ea 0x157c3d782450a26 0x1dbc2dd86470ac2) (w 0x1c1c22d844f0fae 0x23b42a284551426 0x21c43ab875911de 0x21ac43a886f10e6)) (q (w 0x31342fa8314849b 0x185c1c1428f951a 0x2d0c212846d84ee 0x564147822d094b) (w 0x1efc465835a82b3 0x26ea147c8b5110a 0x1ae431c8125011e 0x8641c8854b092a))))) (q (q (q (q (w 0x115414785e30bca 0x23b447e89e51216 0xda41bc875711de 0x38413182770706) (w 0x2c1c20283151462 0x109459585e90bea 0xd0c1a282ff0472 0x26fc0df824d02b2)) (q (w 0x56621582b903de 0x230c24e85fb0d71 0x11542b988fb118a 0x306c485865916b6) (w 0x2b0c4dd8a79011e 0x1c1c473874507c6 0x23bc476840f0eb2 0xde403b8654851f))) (q (q (w 0x100c1c1843d06d2 0x98c1cd800904ee 0x1bbc51883df1442 0x47c1a1834505fe) (w 0x9344778443051e 0x5ac0ac842b0572 0x23c2fd415983de 0x132408f8ac31376)) (q (w 0x1ae439f83b108e6 0x1f5c2d1840b0d6e 0x1d5c2a28a1313ca 0x2034453821f116e) (w 0x2c2c46b88bd10a2 0x137427084e3037e 0x7bc0b58159099e 0x2e4c2fb41598572)))) (q (q (q (w 0x82c0dd424d940e 0x56405d428f86f2 0x1be1fa896100de 0x2ee1c28c33168d) (w 0x307c61b87650416 0x2eac48d891e82b3 0xc345a143df8572 0x2eac3b28c591226)) (q (w 0xc363ee816b0572 0xc3453c8a670f45 0xa340a781590fa2 0x5ac495806f0fb6) (w 0x17cc5aa8b4287c7 0x184430787cf0bea 0x1bc1f184cf09ae 0xfd628887d087c7))) (q (q (w 0x1d94254ca790f46 0x133c47788ed08b6 0x5643ee83e3037e 0x1bc0b582b9029e) (w 0x7944af8c1e87c7 0x180c2e686da898f 0x292c2b883730706 0xc3227fcc1701de)) (q (w 0x23b428584ff0952 0x239c3a2828d09c6 0x1bc3ed83e30fc2 0xc360b584c71256) (w 0x305c5258c511519 0x12a417b85d68953 0x1f6c4d487d70b4a 0x342254c7d90572))))))) (q (q (q (q (q (q (w 0x1e8c14282db06da 0xd5435b8a79044a 0x275c2f585ed0eca 0x15cc47d8a1708aa) (w 0x142c20784a90fba 0x1f2c5a788ed0886 0x19c427187d50f86 0x1d5c50988e70de6)) (q (w 0x1f8418687d90fbe 0x5ac263806f07c6 0xac2618a3680df 0xb6e15882fc81a3) (w 0xc36605832b0705 0x13240c084a7064d 0x1722193c1531732 0xf8e2b9845b05be))) (q (q (w 0x12a65468b651685 0x1d82263c4ef163d 0xe0c53c82d7119a 0xa34338868506f2) (w 0x295403787810f36 0x28e43c844ff86f2 0x1e2c3c187950f3e 0x13fc3bf8781183a)) (q (w 0xbd45f4406f80de 0x236c3d8451386e6 0x212c44045bb94b2 0xd0c17f8a77051a) (w 0x20a42dd811f0396 0x17de486866509fe 0xe243db83770a25 0x7940f58c05070a)))) (q (q (q (w 0x264a289c4ff0bee 0x1bac3e885111776 0x131c3e787df121a 0x144c27f87a300de) (w 0x1f344a687ce898f 0x17442e983ef08fa 0x14445dd8a8b0a0a 0x3bc1b987d10706)) (q (w 0x13fc3d18c171496 0x144c3ed890d0dd6 0x135419387ce8bef 0x11241068b4f099e) (w 0xc9e3ee87cd07be 0x2a2c16384430d79 0x1f4411c851114c2 0x1a142fb83270b2e))) (q (q (w 0x1f7c49585470ce2 0x1f6c14684c70fc2 0x13fc28987a300de 0x133c1fa88ec864f) (w 0xdac5dc41bf837e 0x15c41b284830ac2 0x14445dd850507fa 0x1f543e587d101de)) (q (w 0xa342d1828d0f46 0x243437587db1352 0x1d5c50986710c86 0x1f643ef87590e0e) (w 0xf7e28984ff064e 0xe241bb83731749 0x1f82241c20d070a 0x239c0df872907c6))))) (q (q (q (q (w 0xc9c1ef87d90fba 0x1e8c24187651006 0xae427f806f0a26 0x6fe1068a6e80df) (w 0x2fa2193c92f0585 0x1c0c54843df8f6e 0x21ca1f1c3150012 0x1ef2241c79d09ae)) (q (w 0x21c2263c76308b6 0x135c3d744ff966a 0x9740b345138efe 0x26455441678436) (w 0x2740af81e08bef 0xbc45fe8386813b 0x3741f4803a8c8f 0xdd44bc403b81ae))) (q (q (w 0x1df4044886481af 0xfa6424877a81bb 0x2e12039c2b700e5 0x53440e42b78166) (w 0x196610987fe8cab 0x30c2333c33111c9 0x22644fb466f85ea 0x14b62968bc48d5b)) (q (w 0x2f9a218c5290861 0x7ec0ed451f8a3e 0x14962928c0e83b7 0x1c2085c1fd0215) (w 0x14c440740718462 0x148e2918a6c8d7b 0x2c4236dc6271579 0x85c08446ef8a9a)))) (q (q (q (w 0x7a60f487fa8213 0x2852235c54f08d5 0x8cc1ac47038a4e 0x14c6298893c86b3) (w 0x24d2290c5210d69 0x7fc03846b58406 0x148e314852280e3 0x2f1a294c5290ba5)) (q (w 0x18ac1d4452b8a56 0x1176293845c8753 0x10ca179c2f306b1 0x36442143598896) (w 0x59a1c5c38b109e 0x9c40f41678016 0x14443b145278c92 0x116c5bb45d38ee2))) (q (q (w 0x23b4477890b098e 0x1b3e0c786ce8c93 0x1fc44678a4307bd 0x30543dd47119832) (w 0x304c440478b8f7e 0x1e2c288887f110a 0x1f2e0aa833e8f17 0x3184224828d0725)) (q (w 0x23b448588ef0d1a 0x8e413b84a90ab6 0xb5c15c8c0b1686 0xb1430180dc8727) (w 0x8e434288dd087e 0x19c43ac856703ae 0x2a341a183410bd2 0x23b42858c510c42)))))) (q (q (q (q (q (w 0x1c442b885cd0ba2 0xe4c60b82f701de 0x8140ff81e50572 0xb5c03782031616) (w 0x16943c543938706 0x23bc50984430bae 0x29ac58588ed0eae 0xe4c324837f0a8e)) (q (w 0x7fc10282031616 0x79438881e500de 0x1bc1018b0b03fe 0xdfe1c9837706e6) (w 0x31432482f50e21 0xddc1b9838900de 0x69a1c9c37f070a 0x7840c0805501e6))) (q (q (w 0x133c585814b03ba 0x1bc062837f0726 0xdcc5bd83888727 0x126c33845cd870a) (w 0x17346158bb50296 0xdcc1bb82d70726 0x1bc06283850712 0x2c8448e414b86fe)) (q (w 0x11843428393830a 0xbdc5da828d0ce2 0xe241b4837305ae 0x3ba24dc385182e) (w 0x126c0a545cd8ae2 0x12920a5c06f06fe 0x53c1bfc22d1256 0x59e58981668937)))) (q (q (q (w 0x129621f89c10881 0x53c10280c50c91 0x13fa388c14b00de 0xe0c16b871118be) (w 0x12a411c816706ee 0x126c10189bf1686 0x126e15c806f0296 0xdcc388cc0b0705)) (q (w 0xae4102849b0f17 0x126e0a5814f00de 0x2d0c13b81670951 0xe141c4837306ee) (w 0x79424d47ef937e 0x1bc15c814b0fde 0x7fc0f286488297 0x1fbe037849b840a))) (q (q (w 0x3fc0818a5d1521 0x30d2081c3150012 0x294c288851f128e 0x1324239875f077e) (w 0x1fbc26787a90996 0x80c0ff81e502be 0x1d7e15c806f0296 0x6960d2822d16c5)) (q (w 0x1fbe1a18a651891 0x1d7c0d2c1a501dd 0x1fee0a5806f02be 0x15244a8851d0995) (w 0xd14589816718a2 0x7fc0af8343182e 0x3bc2aa892b0406 0x52c3af87fb02cf))))) (q (q (q (q (w 0x11b4254451d80de 0xc540028103084a 0x1e2c0af83450686 0xae428e8205029e) (w 0x172a081c06f0296 0xc560af81e100b2 0x15418a80590ded 0xc560af81dd03c2)) (q (w 0x15402c8b691305 0x40c0af81dd03c2 0x89202cc06f0296 0x17ac35b888f0b52) (w 0x114c22c835306aa 0x170c2e489d70c06 0x237444487f7108e 0x1be312872b0eb2))) (q (q (w 0x63c08f8abf06cd 0x190c36e8879171a 0x223c14686710eb2 0x80c57481ff0f66) (w 0x1f4a081c05910d2 0x26b2081c10300b2 0x73c09487930412 0x243433281e51376)) (q (w 0x1e4c0948b8c8297 0x2143b9820d1616 0x21a448686e10296 0x27c2081c10300b2) (w 0x1e2c4478b43051a 0x40c0a78891117e 0x2b0a081c0590572 0x1f4c3c98129135a)))) (q (q (q (w 0x40c102820d0416 0x40e02c886903ca 0x29620a5c12914b1 0x2dec54c435383ce) (w 0x21fa236c38900b2 0xddc236451d8756 0x40e081874b070a 0x11b65a182771739)) (q (w 0x172e56d88d513ad 0x180e3dc818f10fd 0x1ef237bc2590b2d 0x52e3ce87dd0296) (w 0x200c3b98c110fa5 0x52e0a588728ebf 0x1ada3fdc1291885 0xdd44b7445988b2))) (q (q (w 0x203e45f88908fff 0x742ee481d840a 0x210e54a881f8ac2 0x2b4a424c1e70f65) (w 0x9dc254484b8746 0x114c22c48c59686 0x1ea43d94453844a 0x138c22d876088b3)) (q (w 0x233660588c49197 0xe0a325c22d0c95 0x2f22472c37505c2 0x133c57348fd85ae) (w 0x61c1468a769237 0x1ecc44787d305fe 0x8b453c8205151a 0xdc02c88c5119a))))))))) (q (q (q (q (q (q (q (q (w 0x24741778a08919b 0xb5c54c888f0fa6 0x1d2c462491f8d0a 0x2b7a462c383119a) (w 0x224c446888f11aa 0x8e438388cd9122 0x1644628c410eb2 0x2b0454648c5806e)) (q (w 0x235416b806e925f 0x1e4c3b983730706 0x2a644488893112a 0x8141018b0b0c92) (w 0x192c0628b3d03ca 0x15cc384493d918a 0x2fac5c582390a8a 0x1ab45a188cf176a))) (q (q (w 0x192c49e874b0712 0xd82356c8c5167a 0x3d2384c3690506 0x2a645d988ef0ff6) (w 0x244207aca4b0fe2 0x1dbc3b287610252 0x23bc50b844307da 0x114a3fdc90d127e)) (q (w 0x17242f584538b52 0x235447d86db06aa 0x223c3c985cb0ee6 0x225444488470fee) (w 0x1cac3fd8893111a 0xfb21aacb0b0c4a 0x1e744778129188a 0xd5443988910fba)))) (q (q (q (w 0x83c1bc838305ae 0x192c58580f50632 0x231435681e5167a 0xdcc17483828253) (w 0x2c2c07a812906ab 0x2cf432581e50d5a 0x1a5c5804129918a 0x1584136835708aa)) (q (w 0x23bc29e85ed1186 0x2d6c470857309f2 0x2e2c5e08a990a8a 0xf7c4678bb517d6) (w 0x1c1c46e890d127e 0x9b422943578eb2 0x13e436d85c90bd6 0x189439588d511f6))) (q (q (w 0x211c4448895111a 0x23343b988910fee 0xb5c3248893111e 0xd5c18c83730706) (w 0x192c3ac87070662 0x2a62229c8c5167a 0x172e3f88b8b09aa 0x1a5e26a890510dd)) (q (w 0x2c0436dc0790c71 0x14840e781390266 0x1df426981870a4a 0x214445387c10fc2) (w 0x21ca290c877101a 0x148629084d50d2e 0x151452c84b70abd 0x223c3d987d311aa))))) (q (q (q (q (w 0x21a44488893111a 0xdcc1c182d70a42 0x83410484530b96 0x794356812902d6) (w 0x1c1c486893f0cca 0x192c312872b0eb2 0x3d2094c8c5167a 0x292c54c8bb303de)) (q (w 0xba4401835681eb 0x5ac1c2838906f2 0xcc43258a9901ea 0x4a44b8874b0d5a) (w 0x25c43a585cb118a 0x3d6462812915f2 0x210a094cb3d1531 0x15cc47085450bd6))) (q (q (w 0xd5e5e088cf176a 0x103c2248455167a 0x2d6c09488ed11de 0x4a63ac870711ba) (w 0x82c3e08511110d 0x22544768a170efa 0x114e486893f03ca 0xd14290c2391199)) (q (w 0x126e07a815f0936 0x236c2af801b0bb9 0x1d942b985450a1a 0x23c44f787770ee2) (w 0x285c207844908aa 0x24fc33288ed11de 0x23745ad8707121a 0x1bc44945cb8eb2)))) (q (q (q (w 0x172c3c9877311aa 0xb5c3ac87070936 0x114c0948b5d05d2 0x231425981e50c96) (w 0x172c290406f81ea 0x1bc0a98203068a 0x12cc0948b5d05d2 0x114c3ac87070c96)) (q (w 0x1be46280f503ca 0x1ae409281210db5 0x1e7428688db122e 0x7fc10488830fba) (w 0xba43bc864908ae 0x199459e8beb16ba 0x23b4477890d081e 0x2014426889f1122))) (q (q (w 0x794462864b00de 0x1154227835680df 0x237438386e30892 0x23ec3ac88e70aa2) (w 0x2f045c58beb0ae6 0x1d2c4b88af90ff2 0x3d425982b900de 0x2cdc3cd406f918a)) (q (w 0x57c10184cb0f3e 0x47c586855e8253 0x1e7c3cd8a590a8a 0xd5e26784590f02) (w 0xd141d182391345 0x1772229c1530996 0x132c587811f0eda 0x1d841d1801d134a)))))) (q (q (q (q (q (w 0x82c2af85611196 0x1e6c3ca83570a8a 0x4a422987810f3e 0x79426784b30ae6) (w 0x199426f84db09c6 0x1c1c3ab8a13121a 0x298443f401d8eb2 0x83410488f10f72)) (q (w 0x794037801d11ae 0x236c43c401d81ea 0x4a608f815f0fa6 0x1c1c2af83a30996) (w 0x151448687590cca 0x223444788d51126 0x79403784cf003a 0x14541ca401d81ea))) (q (q (w 0x13841d886410e7a 0x1e84239845b09ba 0x80c264877d0f82 0x133c0af820503fe) (w 0x2794453885103ca 0xd1c2b243578eae 0x132c23983a30bce 0x236c52943478992)) (q (w 0x1f841a3811f02a6 0x19944f2870706ae 0x151448687570eb2 0x22c445e88b7112a) (w 0x1bc26780f5003a 0x251c294401d83ca 0xd1e0c78511155a 0xe8c11c88f91171)))) (q (q (q (w 0x23640a984cb068a 0x54e26788ad1166 0x2ecc3ac870708a5 0x1fe45e08b8b09c6) (w 0x743a5897115f2 0xae403784cf02a6 0xaa200ec8c501ea 0x196c3e8406f8472)) (q (w 0x4a40d240f59776 0x40c486866503ca 0x54e01b8059003a 0x6963a5897d1531) (w 0x16400e81531282 0x192c50e4153806e 0xb8c5b38b5d06af 0x7600e815305d6))) (q (q (w 0x20743b980891239 0x245c43c4153840a 0x54c1cac7d30126 0x243433886650d0a) (w 0x7942a3810510ae 0x40c447803700b2 0x54e00e803700b2 0xddc338891f070d)) (q (w 0x1643a5892b1532 0x54c01b8103062a 0xddc5d34153803a 0x151c32586f6862b) (w 0x40a0a9c01d02a6 0x740a9803702ce 0x267c2d9885682cf 0x241c09481670fa6))))) (q (q (q (q (w 0x1642a388790ce2 0x740a980370206 0xdc02c81a503ca 0x40e00e81531256) (w 0x964094cb5d1685 0x740a9810305d6 0x40e0f88a16803b 0x14b20a9c2f50701)) (q (w 0x28453141678892 0xec62248430834b 0x5fa229cb2910a9 0x1c9a0bfc10d040e) (w 0x7ec5bc449b8216 0xe6425083c88a43 0x8642f343c9891a 0x117c03a44a1842e))) (q (q (w 0x172e02f88fe80eb 0x20921d9c47d0765 0x1f141d043c98792 0xe7420c8a2e8c93) (w 0xe76405843b072e 0x117e1cd845f0c91 0x1dc2324c1d716fd 0x12045fd4671902e)) (q (w 0x2c605882a88d2f 0x27d2293c0050a4d 0x25b400546ad8166 0x8e45a046db9712) (w 0x1bde09387a28dc7 0x2b7204ac6670129 0x5340d2466782ba 0x1d5e0a489fa8e7b)))) (q (q (q (w 0x2a6a3b6c23f0449 0x8e431e47958b0a 0x1fe620184408f8b 0x9e01380230995) (w 0x2ca44dd80870ee1 0x114e01884530062 0x141601881990a09 0x1f4a3fdc8db0dd2)) (q (w 0x200e61c8793177a 0xb1a374c6e90a51 0x1a0601882430d02 0xe2220ec41d0845) (w 0x2dac04e44238c8a 0x21542248882813b 0x21e452988ec8c8b 0x155459148178062))) (q (q (w 0x1f7240ec553045e 0xd9a412c7cd0892 0x18a443248439292 0x18a45c5486f90ae) (w 0x18a444748c39532 0xc401b828d043e 0x221c3148878918b 0x7945a488029197)) (q (w 0x23565dd8362919b 0x1daa470c20b1691 0x73a473c7750486 0x15ba374c0310dd2) (w 0x20f212dc3c504b6 0x29121e2c8ad0486 0x105c3ed48fb8062 0x1dcc0f487d2882f))))))) (q (q (q (q (q (q (w 0x21e43d9888f1122 0x73601881cc83d3 0x12e20e8c03103a1 0xc42a044b98062) (w 0x14f6018853c8a83 0x74a0e7c031039d 0xc448941d38062 0x141e018850691ff)) (q (w 0x14fa281c0310a05 0xc429d453f8062 0x14e601885388a77 0x12fa25ec0310979) (w 0xc425d44bf8062 0x142601885088977 0x10d2219c0310865 0xc421b44358062))) (q (q (w 0x241601889ba886f 0x26c2488c031132d 0xc447649138062 0x247e0188a1691db) (w 0x1d1a49ec03114b1 0xc453d47478062 0x25260188a7c928f 0x1d62475c03111d5)) (q (w 0xc448647598062 0x18960188624921b 0x2c0a4a8c031159d 0xc453b495d8062) (w 0x25b60188ac292c3 0x2bda4b7c031158d 0xc459349798062 0xde01880369307)))) (q (q (q (w 0x23ba1dac0310769 0xc454548ef8062 0xf2e01883ca9327 0x2cc247cc03111f1) (w 0xc432049978062 0x16d601885b48c83 0x250a4cfc03114e5 0xc441449438062)) (q (w 0x18be018862e9053 0x11c24d2c031169d 0xc453044718062 0x15de01885769353) (w 0x25a2346c0310d19 0xc434a49698062 0x26c60188be08d2b 0x309a230c03108c1))) (q (q (w 0xc461a49bb8062 0x13f601884fc9383 0x23a21e6c0310799 0xc419348e98062) (w 0x1660188058864f 0x19b227cc03109f1 0xc41ac466d8062 0x16ee01885ba86b3)) (q (w 0x31520a5c0310295 0xc41a949ed8062 0x275e01889d686a7 0x7230dc0310c35) (w 0xc4625401d8062 0x27d60188b2893e3 0x40a4d9c0311365 0x8c12b40318062))))) (q (q (q (q (w 0x95e375890c8207 0x27de315814f1171 0x1dc04482d1006d 0x282637084bc940f) (w 0x25646980950f91 0x2772397c72f0975 0x1c0c43848d38486 0x21c0e8470387ee)) (q (w 0x285e0c48884942b 0xe22293c0230a4d 0x1ad40c18ae10196 0x32e277814d0406) (w 0x6e2425c84b0869 0x138435c4a2f80d2 0xfdc45a4a3189ba 0xa344a14a378866))) (q (q (w 0x2cb43074a3987ee 0x14fc20985c69487 0x104e22786f30e52 0x113e222850f0a7d) (w 0x18e2522c187039d 0x5040e84a598242 0x5920e8c0850283 0x1aba530c0030012)) (q (w 0x1aba531c49501da 0x13da071c49f01c6 0x9d437743bb8776 0x1bbe2a38104893f) (w 0x29960ee819f0de1 0x299e0a481430de1 0x233a535cbcd0de5 0xe2417782f50e96)))) (q (q (q (w 0x1efc0fb877b14db 0x1efa539c1e5018a 0x7c40f5877b14f2 0x29ce53987df14ef) (w 0x74c53dc90717e1 0x2a2e308801c94fb 0x28aa539ca731125 0xa344b04a2b8012)) (q (w 0x15044c68434951b 0x80c0ee4a918892 0x18a44fb88bc9537 0x40e081816493ef) (w 0x11023adc75b0865 0x1d403048c7918e 0x11f447d4061887a 0x2a9623e850880eb))) (q (q (w 0xda1f2c3e50fc1 0x14c0394aa9858a 0x1f4a039c43d01b6 0x36e3b9888f1792) (w 0x1bd255ec2ff06cd 0xa1a37ac47d031e 0xd92143c2430616 0x1cba150c2a70542)) (q (w 0xc2c19d472f8616 0x250e0448942957f 0x2ada305ca890c15 0xbca4cac433132a) (w 0xbce2d8837d0be6 0x2400280b913f9 0x2140e7415582aa 0x26b64d6896c93fb)))))) (q (q (q (q (q (w 0x1fe2544c003118d 0x1cac31247f98006 0x2b0e37084be9583 0x2fb2381c7030865) (w 0x6242da4a5f94be 0x16d623385d68313 0x2f2a328c1e50ca1 0x7c43e781e503b6)) (q (w 0x1e3c3b781f70f5e 0xfa0edc65110d2 0x76c49d80550a42 0x1ebc0f887cf12fe) (w 0x21a43c7876f03ee 0x29520edc1e50ca2 0x7c01f896b036a 0x76c0a48a9b03c2))) (q (q (w 0x1e3c0f887af0f9e 0x1dbc0f2886903ee 0xd1c3ed401f8ca2 0x1f343e987dd0fa2) (w 0x1c6431241498f46 0x76e22d853e836b 0x2432290c5110a0d 0x44421f46518d96)) (q (w 0x1e3e051843e8edf 0x3a424980470d5d 0x1bac4d883cb1542 0x243433281cf0026) (w 0x23b41ea818712da 0x134c35c46af8c82 0x21c4ca44d189a2 0x1d4632887508f5f)))) (q (q (q (w 0x135c2a089750911 0x14860c785209277 0xeac4b5ca091219 0x2626056898892eb) (w 0x2656228845710d9 0x168a504c40b08d5 0x2f743e841b5836a 0x2fc2563c0d9097a)) (q (w 0x11c3164a87950e 0x2b4e1858960959f 0x2b6e3b083510ef9 0x47c09d890110e9) (w 0x49c4fa48a5914a 0xc9e042832695bb 0x1e4a3a3c4490e8d 0x22343e988690a5e))) (q (q (w 0x1f7431587d28a5f 0x21741d9885295cf 0x214e42a886310be 0x1f6444681ef0f31) (w 0x26ae4d5888c95d3 0x224c434845d10f1 0x106e20d8b5088bb 0x2bd659584f102c9)) (q (w 0x2bde44280651101 0x25d64ba89a10975 0x2bda241c4831121 0x2242580c5e508fa) (w 0xea581c3ed1706 0x206a01dc00300d6 0x124c1ff406b8f0e 0x1e1e53d891687ff))))) (q (q (q (q (w 0x223a583c3731531 0x266402c4b0d88e2 0x1645864b118fa6 0x221c10f89f2961b) (w 0x27ce01b80590c52 0x2c444f980db10f1 0x53c0f282d705f6 0x2c4e01b874b16ba)) (q (w 0x10d2437c14f10dd 0xf5c24f444d889a 0xc39682a8893f 0xe22154c259078e) (w 0x4bc25e4b1585d2 0x3e40f04b1f89ae 0x24e207cc0b31272 0x2c8610282e91456))) (q (q (w 0x93c1948b3d0379 0x17e41a2834316e2 0x17d43f64b23803a 0x2cf400e824f16da) (w 0x2ca658b8592964f 0xca4068860d07d6 0x26fc1728a191486 0x4a400e834101f6)) (q (w 0x2db2094cb23164e 0x741c18c410c2e 0x8745c785ca9433 0xb544e1802b077e) (w 0x2cc0b2421d82f6 0x15bc460821d0056 0x2cbc0bd83eb0b26 0x2d0c07d83851486)))) (q (q (q (w 0x151c00e83411882 0xb2c2fa8b8882cb 0x744df816516da 0x4a450c82e505d2) (w 0x105421f41299646 0x159c4e141658882 0x105600e860f0c1a 0x12ac4e189030775)) (q (w 0x159c25243bb82f6 0x10541dd8a8b0b16 0x2e7c15682ef070a 0x744df892f04ee) (w 0x2e7a1ddc33d0052 0xa44df825506ee 0x129600e83bb0706 0x1294255c6170849))) (q (q (w 0xeee00e83bb0706 0x1f4a186c30d0829 0x7941058415935a 0x172e56085c8894b) (w 0x15c42b3843f0886 0xe141c48b8105ae 0x8142524617803a 0xc3444880590c2e)) (q (w 0x1641dd822d04c6 0x98e014811f006e 0xc3619e84ab0df5 0x224445f89130fa5) (w 0x2b840f281d7067b 0x1dc11c811f04aa 0xdc02c830d04ab 0xe0c0668384861b)))))))) (q (q (q (q (q (q (q (w 0x1640f28414819b 0x79c48243bb823e 0x5143c987d30f66 0xdc02c83710452) (w 0x28c03b8029023e 0x98c18680cd0136 0xab45cf4145803a 0xeea0f3ca6f0712)) (q (w 0x3340a281e70416 0xa4131830d0146 0x51601b801d137e 0x98e011809b1045) (w 0xe6c53089030b25 0x2bd4306820d072e 0x16ac5218329070a 0x26fc4118b43045a))) (q (q (w 0x98e1a0826301f6 0x814186cc410709 0xca4252830c8653 0x2d0a186c11f00b2) (w 0x51418683831816 0x5160a28c41006e 0x2b82186c2ad0379 0x21e2194c38904ee)) (q (w 0x19f434c8367031e 0x1ecc447828d0582 0x22fc0ff83bb80b2 0xbfc1a282390652) (w 0x16444881450686 0x8141964415806e 0x10560a28415065b 0xe2453783250619)))) (q (q (q (w 0x6f2186c5f9070a 0x2c32252c27705de 0x17e4252838306d2 0x5141a182ff068a) (w 0xeea252c037003a 0x1294192838305ae 0xd1411c830d0416 0x740a2834305fe)) (q (w 0x14ac43c43bb806e 0x21416286830cca 0xca43b988bf03ca 0x224420a87d30776) (w 0x1640a283450472 0xdc02c8857006e 0x79c1c241298252 0x18ac42b41458e96))) (q (q (w 0x26fc0a241e790c2 0x12b40788118828b 0x17d41b983c3065e 0xbd41778b9e81e3) (w 0xddc5b78b9e8653 0x83407883290706 0xd0c0148a79028a 0xd120a2c9bf0682)) (q (w 0x27c21f856704c6 0x514186820510ae 0x243a131c129137a 0x27c21f8567077e) (w 0x164c131862b10c2 0xf0c06683eb01aa 0xc941898b2f16ba 0x5141868205041a))))) (q (q (q (q (w 0xe0a04fc129137a 0x1d72066c37705de 0x51406689bf013e 0x22e204fc129137a) (w 0x246421285e900ca 0x1dc08f83451202 0x1ccc0a581cf06a6 0x22cc34f869b0cca)) (q (w 0x1ef44c087dd06c6 0x26fc19888610f3a 0x82c10681e505fe 0xda40a2830d040a) (w 0x26f404f82f50706 0x26ac2f140658252 0x240421285e91126 0x1dc434811f068a))) (q (q (w 0x1ccc0e78a3f06a6 0xd8c34f869b0cca 0x1ecc3e98793030e 0xda4032862b10ae) (w 0x81404f82f50706 0xc340f2820d0416 0x26f44df814505fe 0xdfc4de40658252)) (q (w 0x26f4094409f8252 0xe0c47e803681ab 0x40a0a2c377167a 0x87446080b30592) (w 0xfac0bd8b870b26 0x2d741e18b7116da 0x1e2c3a585f5165e 0x57c43941038a8e)))) (q (q (q (w 0x147c17f847d0686 0x1a644c7818f06ce 0xb040ff867d0f7a 0xb5c0a28c090fba) (w 0x8e41c181e5006e 0x2d0c1bb8301167a 0x22e4448810317d6 0x21843bc88b31106)) (q (w 0x51606a809f00ca 0x188451384f30875 0x1a6455e414b8c12 0x95433e818f0686) (w 0x7fc0b282c10f66 0x21e406d83a1051a 0x79401b89bf111e 0x52c30785f30472))) (q (q (w 0x1e2c5a189bf0ace 0xe0c16b8547020e 0x13dc10180da8297 0x184456485f310f2) (w 0xb5c16d814b0c1a 0x41c5cf83770706 0x2d0c254854704ba 0x7943c58037137e)) (q (w 0x27c032885715c2 0x4a40a2862b01aa 0xfac0688b2881b7 0x2cbc1e18b7116da) (w 0x2cf43f681078bea 0x9640818b428253 0x40c2348c648207 0x19406d8b3d0252)))))) (q (q (q (q (q (w 0x19606a89bf013e 0x2a6204fc3790705 0x27c16b82f113e6 0x7941bc8a851626) (w 0x53c0ff8b110416 0x18a43be409f806e 0x27c1c240d58ee6 0x1d2c461409f86f2)) (q (w 0x36e0a7894112fa 0xc9a081c14f043d 0x174421f4129830e 0xd0407781d70a92) (w 0x53c00e80db0686 0x63c44341458706 0x51417f83670297 0x2664161867d0d32))) (q (q (w 0xb5c17d877d0252 0x36c0f28c070706 0x21da0a2c14f003a 0xd1408f815f00fe) (w 0x10f41d1854907de 0x221c2e88511087e 0x26640a2807701de 0xb5c17d877d0252)) (q (w 0x36c0f28c070706 0x53c00e89f70c52 0x8b45b180ee80ff 0x1f04081807f028b) (w 0x7404f80370c52 0x514032407f829e 0x75c19f89568207 0x168c36f8b8c82f7)))) (q (q (q (w 0x57c0308b0b07de 0x8a41a2811f03aa 0x186538817b0f96 0x5ee057815b16ad) (w 0x223c44989ab00c1 0x21a458586f480c3 0x10f41d183bf07de 0x21e44ab85d1087e)) (q (w 0x5ec0308a4101de 0x1dcc09489990406 0x2a645ae82d705f6 0x1fc44987b30206) (w 0x79404f8037052e 0x53c00e88c501b6 0x1860328c1700ca 0x18442b886f00b1))) (q (q (w 0x2d7a030c065006e 0xbac5b3807f967a 0x8b41158356813f 0x1841758b67013e) (w 0x82c388406180ca 0x2a7a032c3710e0a 0x135429e409f8ace 0x4a610681528207)) (q (w 0x76a0a9c1fb12fd 0x18ac209417b8c56 0xee115803a83ab 0x298a0edc1ef09f9) (w 0x12cc563421d871e 0x9761c7869684ab 0x2a42131c62709f1 0x18ac4f842978c56))))) (q (q (q (q (w 0xc3604980368593 0xefc001890308c9 0xc4e4e988c10e5a 0xc962d08717058d) (w 0xb0a193c18f0f65 0x1e4c044818f1636 0x31410187730f66 0x2d7458982d705f6)) (q (w 0xca601b887900c2 0xca460b81451531 0x26f406d8893118a 0x2da0a2c01d0c52) (w 0x93412d80cf0c92 0xaa431082d31682 0x278417185b104b2 0x192c175807e816f))) (q (q (w 0x26f4314888b028a 0x33c237407f803a 0x107455385d705a6 0x18421582eb136a) (w 0x26f4077855501b6 0x2252067c619003a 0x7fc3e0407f80fe 0x263c2d985210fc2)) (q (w 0x79436686c7120e 0x1f845dd86e8828b 0x1df429b82050416 0x18a40f283590866) (w 0x8143f0425b87ee 0x51412d809301ba 0x3761fb86290856 0x301c5ae80b71439)))) (q (q (q (w 0xdc32582eb019e 0x18a44438a5701ba 0x36c2a3855500fe 0x744cd89bd01de) (w 0x219a00ec0610856 0x1fe38184350a3a 0x141a05bc5a50b89 0x13c08d40cf8eb6)) (q (w 0x51659e84a881b7 0xaa62ad822b0462 0x2a62171c22d16f5 0x22fc162432988d2) (w 0x2d0c11c824f006e 0x2e0c29686cd0d0a 0xca411680610856 0xcc600e862b0ab6))) (q (q (w 0x8342978b631699 0xca41168331040a 0x18ac00e806103ca 0x11b2198c55b0966) (w 0x283419883890e96 0xaa6154801d0bf2 0x2e74162824f006d 0x10ac5c143318472)) (q (w 0x6f45ce8340867f 0xd4e00e85f9141a 0xd4c315892b1119 0x13dc0ba862086af) (w 0x5d600e820d105e 0xbfc2b7854308b9 0x2db45d7811f01a2 0x133c0ba878b16e2))))))) (q (q (w 0xf0c1b984690b16 0xd5c11685f5165e 0x18ac00e80610856 0xb8c1a941758966) (w 0xdc61c483578e96 0x223a0bac2a902ea 0x10ac5c1843304c2 0x1a0c365862b00c2)) (w 0xb5c5a18239058a 0xddc59e8383006e 0x5d60ba8231019a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(14,2031799),(15,14362001441),(19,118761685377159),(24,12987016787981636984849),(25,5903647236803349586055),(26,6235720160275852370055),(27,1425454),(28,1049431081818857606),(29,53199119357152700186869899),(31,14362787926),(44,100613904670767),(48,1499214),(49,16616688715103144019930474951534026758),(50,131953543463069),(53,783712107270357025),(55,96216798019623),(56,815238954265763984),(57,586846450401634976841080094856),(58,4722884447410435317786),(63,12323460986805389221902),(64,963870386017198219),(65,673463562802440916150167601159),(74,963870386419859479),(75,1582191371073917348503010435743750),(78,7932924198398517813393),(79,1080992017096958119),(88,932341341274325127),(91,13577871053491303743536),(93,720662812335153182),(98,1302685),(101,75264487676535635382100121),(102,1417361),(103,27808651518889292021841934),(104,119310837670039),(106,136349106577424),(107,132502762291357),(108,12618090910408166268998),(109,3813538712263482532463274011779211),(110,614066923509530014683861999663),(111,70427603630808318149271692),(113,16617236399593237087901235419493253126),(117,13761568335255637671942),(119,1974504),(120,9187293798106915864727),(122,10604478491),(124,932341340871843987),(129,106390195037559124419862560),(130,9150666051479267893455),(131,75264487636008187410636968),(132,30225580708309479234822183),(133,87421711687819),(135,16712007869),(136,100067437764751),(138,9187582063123053093072),(139,132507057856700),(141,465519862336850895076083253388),(142,2028466291749516073564784185065478),(148,103365435662481),(150,61479228978961233119319965065135325250),(160,14508844018487257410486286),(162,1035928531690168488),(164,8855364983775710937118),(165,136347495145499),(167,2040049),(169,87421711753363),(170,7600882812768327196816),(172,711652310518079518),(176,284754017687187865070553219097),(178,113813212414094),(179,100949475365906288218857486),(186,8855261385038477582350),(189,12987016787981905428497),(190,1085494517682217105),(191,5792966772361025167496),(196,10551947467966604615705),(209,10604478619),(210,788217356233130129),(216,132506722099345),(217,16712106089),(218,576519582752784426),(219,927838841628008529),(222,810746350761476216),(223,11342651537),(230,1288047087694594070),(231,1288047087694594062),(232,14508844018487257410486289),(233,1288046537603203086),(234,15200626076826045120544),(237,4722803382067117940761),(243,131955220815950),(244,8855148809893280743503),(246,11437526291494759424041),(256,6288294709540321106910483858055195),(264,80273610948643),(269,100615112966278),(270,2028471242300489109506482273075206),(271,136351119769643),(272,124804368777350),(274,14905419600110310195234),(275,95117554827398),(276,99515601338502),(283,194620672491619),(287,13208413748962376736809),(292,10846928735012546469894),(293,10847144907794660253702),(294,1117027412192166038),(298,103369872903525593663594566),(299,2842752),(301,6774938874543167451613065791528974),(302,2332724718724998253256490438705158),(303,8523413684433464967302),(304,113256879095883),(305,544997684231733304),(306,1035927981128999046),(307,1035927981531652230),(312,103365905424529),(318,6530908598401405993108),(323,287236849531992806552810938410),(327,990878240020267153),(329,10994736874783114616842),(331,34155733468823776454246414),(332,11544125578),(336,172630640795674),(347,932341339932188702),(356,508960090113040416),(365,8855504605810728960144),(369,12282372265),(371,824254950418817166),(374,1085463728604979342),(377,9187564026180326891665),(384,1417376),(385,13060772240176380764199),(390,95662813470735),(392,11289920813158069854226),(393,571997215260460432665081200814),(394,11611144337),(395,12215279762),(402,32644945066118975328665614),(403,85768350162971),(404,9187559539073306919008),(406,113810125013137),(408,747784699252406793381859426318),(414,39880369404051088863440824376135696398),(415,648580475191435343),(419,34156102444244244965359645),(425,100617394946216),(426,12148138129),(427,100617193619616),(428,12322861933837510909966),(429,1414189110893363247),(440,12282331296),(446,1099008064873668765),(453,1540348726412509251),(457,91279803055139257592438811),(458,10552249231684848181280),(462,9150670554527931424966),(467,14351864145615215878150),(468,34155991763780352463994912),(472,100949475383920686996774982),(473,111829881547431942942285874),(474,846849518089030855946956030024),(475,12027736550504451858438),(476,11142189231282564939793),(478,1121523315238314134),(480,118211392749703),(481,16711876789),(482,8855473083357954695207),(483,8523413693231168536710),(484,8486470661086043586694),(485,1558296054712647709),(486,16926990841650492131713038),(494,932353985255563403),(495,810742502202245148),(497,510086611183458149080102994054),(498,1085462078800461854),(499,136905372663977),(500,927820695726317583),(502,1080977169931051089),(504,1040455770549117063),(506,711622073679855645),(508,96768768532615),(511,2150183032896596138257680794451978),(512,29922832695026112912244742),(520,117570471175457090184601610),(523,86866720808990),(525,111611974221965),(527,15906513073),(528,118761685942470),(529,136903694557344),(531,62871780364736984255660168),(536,12322906976431257542726),(537,1504246261309063182),(538,1504246261309030414),(539,1504245711217672206),(540,1035927976296177703),(550,12322933991431280402446),(551,106390194929469433955590176),(553,7600707147085568532502),(556,1116978479696125980),(559,74962293182703809349656776),(560,70372771053594),(562,972895730300936330),(564,1121528264047108264),(565,33853944681719847509622818),(568,576519580202450991),(575,136129065503738978077645951747797083570182),(577,1080981568514555993),(578,12470404365078758055954),(579,12470512451469814947858),(580,12618090910408166268950),(589,74959267587867864047075448),(591,297137347494756763937762803746),(592,203417369329699),(599,11611119761),(600,6715331001493094449206),(604,1540279456911474758),(605,1540279456911474710),(606,1540279456911376406),(607,1540278906820018198),(611,8855139796093801996316),(616,123314123386405015691821122),(626,12618009843415447429145),(628,118211795427475),(632,1121521666105114777),(634,136354006221005),(639,117657945587801),(641,1558296054712647754),(642,1558296054712647711),(643,1558296054712582170),(644,1558295504352788506),(649,7895909108658951888924),(651,247616118703174372530829410332),(652,125359158263965),(655,1558298803491717149),(656,1558298803491651613),(657,12987052816778052313120),(658,1288082821822521366),(659,14429577351),(660,12765628834750780792858),(661,10551947463568625229841),(662,12322888959833724805134),(664,4722722293080878473238),(666,96218408689806),(668,12987084341976316444752),(669,12986944727638820388896),(670,12987084341976316444704),(671,12987084341976316379168),(672,12987084341976047943712),(675,227),(676,136355079839911),(686,112443752355270242096021554),(694,1044962121573064870),(699,4722884455657577725994),(700,2454431560583041301546289728946210),(703,7627077366491404415415201427030088),(704,13282196222757367775272),(705,19940752691209069401735408180477222959),(707,113254932406299),(711,13651712074081249280050),(712,1121528812259319953),(713,1080992019110232232),(714,1117020816129196200),(715,9150666051479267508390),(716,10551929453568162258958),(718,8412683685340961161351),(726,1639371844329504812),(729,10551947481161817915423),(730,1085497266461343889),(731,131957301805228),(733,1288115257482666006),(736,819684821210210321),(741,576522881690370096),(742,1974377),(743,10551929453568162258970),(745,702640713217318928),(750,247614002861602096447494873094),(752,13651113095330339184727),(759,289712427268365160154757873716),(760,1675405039931916340),(763,914318695957930123),(765,15089733908563597942790),(767,13355929156955451023407),(769,126454307012635),(773,75264635318065312367788238),(777,819754099772031030),(781,10552465377525772836886),(783,55011991501149145550733358),(785,118207567044679),(786,3473536),(790,14351864145614343323654),(791,1288059732078338073),(792,14499438098204019736582),(793,9924645567924050935814),(794,14315123789751604543522),(795,14942159955973048975366),(796,15089733908562725388294),(797,15089887040847405711394),(798,1396179110161997862),(799,1121528813870399654),(800,576514084792041504),(801,3547451),(802,1080977166776877137),(803,132506721820832),(805,12282355881),(806,3514641),(807,3186967),(808,2744448),(809,3514649),(810,968361341193633816),(811,3416349),(812,1819518574713471015),(813,10469236763),(814,3383583),(818,3514655),(819,968361891486376071),(820,14499591230488700059682),(821,14647165183078376472610),(822,14206428078128464511811598),(823,98967925956720),(824,927820694585819217),(825,788217906391629963),(826,3186983),(832,4722830383870988599310),(834,3547439),(836,1810608),(837,96768767647783),(838,576487143736950822),(841,3547447),(842,3288653839),(844,3416379),(848,87421510336535),(851,38689205287875036433350678),(853,80273610948709),(854,7637740263871517638790),(855,21269676413707195406322895175452712989),(856,3187015),(857,14647165200672710262850),(858,118208171548814),(859,14942313105852063088706),(860,15052993570294320398402),(861,711649014735487006),(862,23878056036510077672480790),(864,1040449725315375251),(865,262466865186225991416331452422),(866,3023183),(868,3481935),(869,3514703),(871,38689205305894383349137437),(872,3187027),(874,1035908187906162790),(876,8486322025257252274310),(877,8412526041763025109131),(878,3449175),(880,3514711),(881,96768768434215),(882,936862535235526815),(883,11812462745),(885,3514715),(886,32342344752912628957028366),(887,1117024664487125199),(888,80273610948722),(891,5829873719072537124887),(892,1080944184179867760),(894,702641815480746012),(898,12148015261),(899,3449191),(900,172636010537010),(901,6973689009563667505206),(907,2973999),(908,3481963),(914,851280396406726710),(915,1116972981198831736),(917,3481969),(919,34759864332735812970405910),(920,103365905473681),(921,3449203),(926,968370137823649937),(929,80273610948714),(931,299615645461932311582263738393),(932,132502963167313),(933,1482912),(934,4722762847470307696671),(935,8117414157133615882380),(936,38689574294820702671994959),(937,103367400792108542938767439),(938,3383631),(939,932333094467477639),(940,3440768),(943,86871888756769),(947,1049465169229701254),(948,11812462737),(950,67133275189388981916361330632406958114),(951,7674777888649905578151),(962,684627416971264024),(963,576510782230224910),(965,131953543463056),(967,936862535235395729),(970,75264524642109967430238414),(979,86441553801710807428620317),(980,9150287705671201398812),(983,24181431311140196295327761),(994,1396207701423751223),(995,55011991501157942717718582),(1003,1630362445917470767),(1009,544755278406032920444406988938),(1010,16174219370),(1012,819735405792378934),(1014,927840490828922958),(1015,8486470661088258457750),(1016,963869287847886934),(1018,80273610948698),(1020,932357286340444295),(1021,3394610782210772688918),(1023,96218878574749),(1025,86871620321313),(1027,1040449725382910156),(1029,114363102494918),(1031,1080959577744998449),(1033,1630433364417462314),(1034,968361891486474387),(1035,9150269678078216847392),(1036,1040445877024710791),(1038,127008962429102),(1039,487301631484064890391735115939970007236679),(1040,7932816107058786025568),(1042,8855364983771751915550),(1044,1288115257482665998),(1057,157783274373146),(1060,702614320642777113),(1061,100953275899579284265820174),(1065,13651626560120932646962),(1078,14315123807345938333762),(1079,132504976629838),(1106,69823103674365173534285847),(1119,783705507583754289),(1120,1040455773166624934),(1121,1116991675178483841),(1122,136351119843371),(1123,113812742193290),(1124,125908511481958),(1125,16644055130),(1126,846772947817529377),(1127,98967590600818),(1128,2941231),(1129,31131869222130632009891854),(1130,11585266932798737317938),(1131,1117019161626460249),(1132,1117024659184681049),(1133,1288079523354763286),(1134,3449209),(1135,1026940026482163865),(1136,103365838348433),(1137,316941969755170267668999782422),(1138,11745468573),(1139,8486322008206566809616),(1140,576523978249003034),(1141,576527280542253112),(1142,576514084792107040),(1143,576514084523606048),(1144,8855473062466563088465),(1145,8855148803293056737310),(1146,136903627759817),(1147,3481959),(1148,4722884455657577693222),(1149,576511335945879578),(1151,12987016787981636935697),(1152,8523422700980246069390),(1153,69823878775441777262977166),(1154,576478346570022926),(1155,3547423),(1156,11142297321521979711530),(1157,1080949679992873053),(1158,3506304),(1160,4868288383929288784197417332555790),(1162,1932161894329286678),(1163,1288079523354763278),(1165,118207567044691),(1166,1360145914559586318),(1167,12987016787981636993041),(1168,932354531118497878),(1169,648571128201469967),(1170,16617114724944771795730637837180223498),(1171,1080926589241925649),(1172,13651113095329869389879),(1173,15503646889),(1174,111225898279992691517685777),(1176,10551974489564368805902),(1177,136904768675993),(1178,968361891486441614),(1179,96218408771726),(1180,932341340871843994),(1181,2596433184796258276661797782233110),(1182,1288047087694618646),(1183,3514721),(1184,16174620832),(1185,24181431311148993462222865),(1186,3449143),(1187,576491542320398358),(1188,4722911466257004249113),(1189,80273610948704),(1190,1040449725382910154),(1191,716150961873731630),(1192,827042477460455760500823244872),(1193,3481903),(1194,100059182391339),(1195,5866722219609308266574),(1196,12617969311018801094687),(1197,716150962276384814),(1198,8296332496021207130562548075782162),(1199,1310877),(1200,70372099964954),(1201,8412683685342639022215),(1202,2547999),(1203,127005875363990),(1204,4722830383871055749134),(1205,576509136654090262),(1206,576478346570055702),(1207,12322888955985366491143),(1208,11745468576),(1209,1117010367546597430),(1210,103371643655833837485285398),(1211,136905573982361),(1212,1504253408134668358),(1213,932341891634380959),(1214,16174653600),(1217,827009236169709322316370542671),(1218,932341340804694166),(1219,16174776495),(1220,968370137890807943),(1221,6442836011),(1222,2892111),(1223,3416411),(1224,2842967),(1225,576511335945814045),(1226,117269494288329120636485649),(1227,576524531696156754),(1228,136350046101534),(1230,136351656714294),(1231,100952906816085069752877070),(1232,126450683011155),(1233,13208413754460270542886),(1234,544988887132012576),(1235,711631969956159518),(1236,4722803382066648186909),(1237,126451555524704),(1239,136354877939814),(1240,4722803382066446860314),(1241,10551893420373096783894),(1243,1310781),(1244,1035914786183626779),(1245,7140022261010161706786314215194656),(1246,16644964481),(1248,7140022271288023457899419850735648),(1249,8855414550312466382990),(1250,87421711663243),(1251,131955691233424),(1252,10588949062300115591190),(1253,4243192534800011706394),(1254,132502963200105),(1255,968361341596418201),(1256,1035927975893524519),(1257,69823804979453883109982342),(1258,12322934001327489499150),(1259,576527279736946744),(1260,11585037213480861949983),(1261,113812742193233),(1262,16624574905800796888285198),(1263,13577312604388730871887),(1265,2028404384168011861222355525255174),(1266,3416435),(1267,1360145914492403726),(1268,87421711761550),(1269,2941243),(1270,10552186154348875866134),(1271,97318524043280),(1274,576510782230224918),(1275,8657977441),(1276,13208332681418425950255),(1277,932333094467453063),(1278,10551749296938616569873),(1279,9150310227517561577527),(1280,16711983320),(1281,1666395090623021111),(1282,819750800968704143),(1283,792726998207307791),(1284,33853944677216247882252322),(1285,96218677321870),(1286,1876088),(1287,1414193508939915290),(1288,70126220951324129169359015),(1289,3416427),(1290,10551893412126692392977),(1291,62674243395611),(1293,788217906391621767),(1294,8412526042313250930856),(1295,282280555275775397087943393298),(1296,8486326528305781686406),(1297,1396207697464320022),(1298,1040449725315760270),(1300,936862535503962271),(1301,96768768565387),(1302,122406174417886809864421391),(1303,66496823744058005491163275),(1304,123314123386405014953541657),(1305,16624574910307145563291670),(1306,11142869348493644128270),(1307,12322938501628649136142),(1308,32342123342444149682331662),(1309,6715398548333900587023),(1310,12618469225971206258775),(1314,1288047087694618638),(1315,1080992019110232241),(1316,111230362982076263191945324),(1317,810742502202261534),(1318,815247750492995727),(1319,8855256889684113629238),(1320,132506990739625),(1321,1116976276981891161),(1322,12617752729),(1323,8053981290),(1324,1012654900665982928595003195398),(1325,2089335797133173826439968242941962),(1326,1040449725517127830),(1327,576524531696025650),(1330,48362899556348220757033074),(1331,716156463526002802),(1332,1121523315976298665),(1333,2891904),(1334,10738606194),(1335,11342708881),(1337,933921),(1338,1286297),(1339,62678672613407),(1340,1286289),(1341,2351232),(1342,576477796478664718),(1343,118761685926023),(1344,702641815480746077),(1345,7932924197847889428614),(1346,16174776489),(1347,576490992228941846),(1348,113812742193287),(1350,576519579531337754),(1351,136123914015001898205888760669593382567946),(1353,8412526040113757782109),(1354,13208413754460270772294),(1355,136904701575337),(1356,98967590600800),(1357,87421510426774),(1358,1085492868750647503),(1360,1558296054712582175),(1361,8486321992267675230262),(1362,12765664862997775466522),(1364,1360182748199043086),(1365,932325396946477086),(1366,12987016787981905813536),(1367,1441853),(1368,127558852591655),(1369,100949475365906288218857546),(1370,1040450275608510671),(1371,10551893412126692425745),(1372,96768768704678),(1373,10470252679),(1375,1396179110094749718),(1377,1932092074401251350),(1378,10737918001),(1380,1044962122311327951),(1381,936862535503962257),(1382,1896078671618916402),(1383,117570803266390011985125382),(1384,1540145),(1385,576523977913352218),(1386,103365905473693),(1387,118761685573767),(1388,702645114417979425),(1389,9150269686871960772624),(1390,4722776340674453430297),(1391,13208386729564038815782),(1393,132503768924305),(1394,2068998919981883390543564107759622),(1395,131951999590430),(1396,1035914785915191329),(1397,16174522513),(1398,132506722107537),(1399,716156463526002742),(1400,1026924630164873355),(1401,5829855740962542395422),(1403,1666395640714444850),(1404,11745435808),(1405,972895731106177177),(1406,1666456664415027250),(1407,1286177),(1408,13651113095330674696242),(1409,131955220938833),(1410,132506990542993),(1411,103915392925792),(1412,1630361895557480459),(1413,136353804386393),(1415,1630361895557636173),(1418,11745362065),(1419,15503769766),(1420,127008090284233),(1422,16174489745),(1423,12618009843414642122777),(1424,932341340804620427),(1426,127005875232903),(1429,1121521666105204940),(1431,16712007861),(1433,972895727415115923),(1436,83570534850647),(1437,8523373161384344993938),(1438,1433773),(1439,16711876821),(1440,96768768655499),(1441,12282396838),(1445,128104850071694),(1449,819754100107386934),(1452,128106460790951),(1453,1693423836756484184),(1454,1482928),(1456,7600761199081552486428),(1462,9187577558970112794791),(1465,720663362090942603),(1470,12148007069),(1472,136904768463029),(1473,927820695659610193),(1476,1026919682966675598),(1477,1116991675178483832),(1480,13355924648408021327914),(1483,74961997935707891241967775),(1485,124806650757288),(1486,1026919682631073959),(1488,12617900201),(1489,1012654900665982928595003260938),(1492,792729753228730503),(1494,118209782366355),(1496,1396179110161997846),(1498,98967590600810),(1499,2373289537630070148210128476233734),(1503,27504833495356164219854862),(1504,1035926881885814886),(1505,9150620988537844391975),(1510,3383424),(1511,10847144907794660253719),(1512,788217906391629969),(1513,136905372786904),(1514,1914089222441812010),(1515,932341891634380939),(1516,549957784193497929607120731413282958934050),(1519,12147990681),(1521,66498483964537087903039633),(1522,13208332681419566997542),(1525,1080962878159519856),(1526,3408000),(1527,13651108582384393183287),(1528,3539072),(1529,109413616332690025366282270),(1530,70372771119130),(1531,117269494126181939113377821),(1532,14942272563556993163270),(1535,12617769113),(1536,108203104088588605979025455),(1537,7505387856700126030734667175772187),(1539,136352126795896),(1540,131948911910955),(1542,10552262773820952797201),(1547,1974445),(1548,98967590600794),(1551,711654513232846881),(1553,9150512885652569923662),(1554,136347495161883),(1556,103365704147089),(1557,54408008319310178454085665),(1558,11611136145),(1559,9187582029582310744210),(1561,11342684305),(1565,927820694115704847),(1566,7600761203479598972961),(1567,8855139800492855271457),(1571,103915124400218),(1575,1040450275608486038),(1579,1117012018358452376),(1582,927820695726727249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2253604 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a04fc3e1013d 0x8c459e87ef164a 0x57c1a180610856 0xbf412c83288553) (w 0xd1410282770552 0x2882154c01d02be 0x24ac129824f02aa 0xe0c5ae8377037a)) (q (w 0x57c1a183450552 0x17e4030842b040a 0xebc2004155803a 0xc3c01e85630ac2) (w 0x86c2df829d060a 0xa411c83311126 0x2eb41a18341111a 0x2a6417f82691256))) (q (q (w 0xda41bb836306ca 0x2834030838316ba 0xf6315801d0bf2 0x6f600e82e30651) (w 0x25dc40d82e9041d 0xd4c44785f5123a 0x55400e81bd1256 0x247444741bd85ae)) (q (w 0xb5c0de8b3d006e 0x1a643838953007a 0x61c32f86610cc6 0x21a40aa87d3148a) (w 0x6ac0ba81e50c56 0xe241808356807b 0xda01ec03d02eb 0x18459e80cd1246)))) (q (q (q (w 0x206c1738772837b 0x5543e98093010e 0x86e03b806110d2 0x7a40a482e90619) (w 0x184215886902aa 0x86c1a98b5d03ca 0x5563158175037a 0x2d740f4c64b06a5)) (q (w 0x206c3b9821b85d2 0x93e0308093010e 0x259c2a3815b078d 0x206c325832904b2) (w 0x1f4c10287730112 0x18421581bd049e 0x5542598175003a 0xf60d5803d0c56))) (q (q (w 0x2faa0aac0d1162d 0xdc59e864b020e 0x74030842b0112 0x24c10d8036820f) (w 0x1de410280cd0fba 0x7a2083c061020e 0x8141f6415b967a 0x63c1fb87dd019e)) (q (w 0x295c441890b0dda 0x17e4030842b1122 0xf408381ab003a 0xb5c1708aa8807b) (w 0xf601e8174820f 0x742fa8b6d0f15 0x104319806683d3 0x1b2c0618433081a))))) (q (q (q (q (w 0x10609281210c9a 0x41c01b833d0d06 0x9dc1a9829b11ca 0x1f4c1c1808705ae) (w 0xde43b98b830f26 0x29e40f4820903fe 0x18ac42387f70f66 0x8e401e80610856)) (q (w 0x1af2033c17503ca 0x41c01b86830082 0x9dc1a9829b11ca 0x7a41bc838305ae) (w 0x1de4448844b010e 0x7fc105879d0fba 0x1ef442688050412 0x8e40ba81e500ce))) (q (q (w 0x2d0a020c03d00c2 0xb243de40678462 0xf0c03284cf0f66 0x79401e80611686) (w 0x74020806706e2 0xf0c0aa8468807b 0xd14030842b045a 0xf40ad8065803a)) (q (w 0x5141a9403d8082 0x10600e82e308d2 0x19e3b988bf0771 0x8143e980931489) (w 0x24344a9866500ce 0x8e444887b30c4a 0xf401b8b4300b2 0xe0c1c481e506f2)))) (q (q (q (w 0x2d740ad806116ba 0x964032835280cf 0x19c02082e3167a 0x24c4c58bbe8083) (w 0x79410287d310f2 0x19c16b874b0f16 0x10401b805900c2 0x28e443c4065807a)) (q (w 0x3344478b83037a 0x164448806506a6 0x10ac1718041006e 0x19c16b803d00c2) (w 0x268200ec01d029e 0xf652f89e51602 0x10660f88490f25 0x1663c881271061))) (q (q (w 0x6a40d180510381 0x18610487fe80a3 0x1f32032c35111d5 0x2b743c940678b0e) (w 0x3363e988791066 0x73a083c5110d5d 0x2e0c3d741458cca 0x1f4c42b88910ee6)) (q (w 0x21e442b888f07ee 0x56e53589c082ab 0x5d621989d51705 0x1d1a0bfc14702fd) (w 0x1440dd41a386a2 0x6a61d584b880a3 0x6ee4018bdf0ebd 0x6f61da86b10e1d)))))) (q (q (q (q (q (w 0x1e620f4c01d007d 0x6a425d8839025e 0x8c660f87d28437 0x188207dc0fb062d) (w 0x95c2944115822a 0x94e1fb8432849f 0x283a12bc28d08c1 0x197c34c8259955e)) (q (w 0xa760cc883084ef 0x220c45983b31159 0xdba154c8731172 0xa24136866b0d4a) (w 0xd9c5d8833b063e 0x198434c894511aa 0x1e943da85bb0cbe 0x1eec3d1865b0f62))) (q (q (w 0x157a171c7bf0616 0x743d542e7903e 0x26441e542fd86a2 0x19c217fc47d0912) (w 0x23b44778b610a22 0x7fc1028b608603 0xbf617e877e861b 0x23ba194caa31075)) (q (w 0xb4544433189aa 0xb605982d50db2 0x118219ec28d1211 0xe2084cbf50212) (w 0x7e447740398502 0x178443543418896 0x15442a5887b1146 0xf601e8bec8687)))) (q (q (q (w 0xd4e3ba83b30eed 0x1f643e883b30fb5 0x1de404287dc86af 0x2434477891486cb) (w 0xdfe54e839c86e3 0x14242838495090d 0x26c448686c30dd6 0x18a452b43af8c56)) (q (w 0xee623e872e8767 0x3a1ddc14d1535 0x55c0ae865503f2 0x2e745cd863e878f) (w 0x23042e8876e8797 0x16721f1c3bf1592 0x23044e98a050052 0x5960b283a087db))) (q (q (w 0x240a206c12711b5 0xc4a209c8c90166 0x23240b244159192 0x81401d4165877e) (w 0x7fc55d403b8132 0x10760ae81e103c6 0x24b2212c1ff1029 0xbc041445d8d8a)) (q (w 0x223c1278856805f 0x225412d88868107 0x1a4c3648bf10712 0x93e43288b70d1e) (w 0x1e841a4834d151d 0xcec08f81dd0406 0x2144406824f066a 0x22dc1448291114e))))) (q (q (q (q (w 0x281c420835f030a 0x38411c897b10ca 0xb4401280a70e4e 0x9610f8283059e) (w 0x52e0ff814b0f81 0x29340c780710f81 0xb945c581df110e 0x940c280bd05c2)) (q (w 0x9600e821f0296 0x943be820517a1 0x9610f87e1030a 0x1c610a82190b3d) (w 0x199c08588150de1 0x2b405386f08297 0x87e4fb8892814f 0x1a1416289b70211))) (q (q (w 0xb5c1c4410997e2 0x14843df41098212 0xcf41d788b8849f 0x7441f82d705f6) (w 0x213c40480010da6 0x229410688af0712 0x22c09d81310f3e 0x2b7434280770026)) (q (w 0x29cc5f8878712da 0x664431801d107e 0x1f7c449821f104e 0x29ec295425b910a) (w 0x1f7c12d877b03e2 0x224c10f8885104e 0xebe06287be84b7 0x224c22d846d9352)))) (q (q (q (w 0x40c28883ae88df 0x24fc539814f117a 0x81453643af921a 0xebc45c846f0ef6) (w 0x29cc449821f110a 0xe8c55843af84b6 0x4bc1a88b1f0672 0xa341ea83fe88df)) (q (w 0x26c447d89930516 0x1444340864111da 0x54c36087bf115e 0x2a40ee86f1030a) (w 0x1ad43ab814d00ee 0x7441f88a30406 0x287a0a9c86314e6 0x23b424983098612))) (q (q (w 0x147c2288457151a 0x1dec0c785111352 0x228c0ff82050f7e 0x2434375801d107e) (w 0x26c41848a8c87ab 0x1bac451818f0a3e 0x30bc1be4309921a 0xabc158850b0382)) (q (w 0xdd445c838702f6 0x2df43bd88cf01ae 0xc243df814b102a 0x137445e88f50846) (w 0x20fc26784e309c2 0x24fc3cf8875003a 0x221453983d5121a 0x24241f188ae81af))))))) (q (q (q (q (q (q (w 0xe1c47f82d71172 0x1efc0a583790ef6 0xf5406b88ed0a22 0x1a1445a828d0a8e) (w 0x20fc4868bf1127e 0x1e7c4318a73003a 0x35e442887502a6 0x35a0a9c0af0839)) (q (w 0x87c413825b075e 0xfa451b40d79126 0x10ac0ff814b18ba 0x4220a5c90d0d96) (w 0x26a42168c5d040a 0x1efc0c785111326 0x228c4278a730296 0x21d4215801d107e))) (q (q (w 0x221453985b28297 0x209c06b890d0cca 0x67423f425b843e 0x243436581090866) (w 0x1444217830d023a 0x23b447786a7075a 0x2ce40978b1f09ca 0x228c42788090f3e)) (q (w 0x1b84215801d107e 0x476449814b121a 0x112462e8b1d1171 0x29cc08e846d0856) (w 0x224c06b825b0fbe 0x35e4138885043e 0xad415980df0bb5 0x47609389b281bf)))) (q (q (q (w 0x23bc28684470d71 0x24fc2278a3111da 0x3a4284414b921a 0x2434375819312da) (w 0xabe50b87be84b7 0x19ca158ca6714c9 0x286c15882b38342 0x1f7a158c0d703f6)) (q (w 0x35c03b80b3039e 0xda44c380d6856b 0x9ec55c430988c2 0x87c184430d8456) (w 0x22f42be82248613 0xf6c1508b2f0d6e 0x12642e485c70ae2 0x190439481d50c86))) (q (q (w 0x116c5e68bf111de 0x213c404889313ee 0xb5c18488b91146 0xb84467831913de) (w 0x11821bac0d705ca 0x87e10f8375155e 0x35c4f782eb124d 0x110402f88c686eb)) (q (w 0x21d40ab898286fb 0x29c4318b39033e 0x1e1c3ef897b0562 0x29cc06b82d100ee) (w 0x87a053c4cf13ee 0x1b2405381990506 0x14443df88ef0c4a 0x87e4fb8a730c82))))) (q (q (q (q (w 0x10c41d18b3f0841 0xb4c04f8610875b 0xeb443180b306fa 0x138c43a88bd014e) (w 0x1f7c158879f1672 0x14443df88b5043e 0x133c31286c901ae 0x29cc4fb88ef0c82)) (q (w 0x2964518409f8b72 0x27e04f8884843f 0xa0c3ef81990611 0x14443df80a70562) (w 0x22f4271879f110a 0x190447786250d92 0x27c45c89f714e6 0x27e04f88b9029e))) (q (q (w 0x2212053c20915f1 0x233c5ef87bf1352 0x138c3cf82e105ca 0x27dc47780d7117a) (w 0x2cba158c09f14e6 0x233c2e483098ae2 0xbac17082e51172 0x27dc5e6872901ae)) (q (w 0x27e158809f05ae 0x9e4619841b084d 0x93c44242798456 0x9e41f788cf095e) (w 0x2941aa82d3087a 0x112422d88630ef6 0x263c06b814f1172 0xdd422189f717da)))) (q (q (q (w 0x2d74467424f813e 0x110c1ba85d70b62 0x218c22488b9013e 0x24c43cf4279813e) (w 0x28458e87df0563 0x176413c8b4b00ee 0x218c62e84491172 0x27dc486866501ae)) (q (w 0x7441f83750886 0x47c0d24279813e 0x1d344b5879f0fbe 0xefc43a84d508de) (w 0x176445c89a3115e 0x10fc11c83a30a92 0x251406b80a505a6 0x27dc3ac87070dba))) (q (q (w 0x7441f83750886 0x9e404f824f117a 0xb4c5ac843e875f 0xe2410482ae87ab) (w 0x17641ea8a73056a 0x1dc15880d7003a 0x17645cb87df07aa 0xebc3bd845b1172)) (q (w 0x7441f824f04f2 0x199404f844306ea 0x27e4fb80d7121a 0x224a06bc3d50bb1) (w 0x1174226409f813e 0x36e06d81de849f 0x1acc183847b0bcd 0x11ac38f87210c5a)))))) (q (q (q (q (q (w 0xa9413985bd0b5a 0x1a341e98047002e 0x2fc43428adf058e 0x2fb44f2862511ee) (w 0x9ce2a281b50816 0x285213cc6510861 0xd82157c0871096 0x1a4c321863d0d16)) (q (w 0x143c43642b18616 0x111429c42b58a1a 0x53c3ce43078a1e 0xdd6314862b0f42) (w 0x23a21d7c1e50709 0x743c4809f136e 0x1e1404c81df030a 0xf56333879306ea))) (q (q (w 0xdd44c983f70f35 0x28c3c6877f0a22 0x307c1ea815703c2 0xf563c8879303ca) (w 0xdd43c943db95fe 0x1dac043882c86eb 0x1df4043886487d3 0x1f844d287d2810f)) (q (w 0x20f431588328837 0x22fc1308942884f 0x223c3b9889110ae 0x21e2217c0371606) (w 0x1502226c8830c56 0x1364443444f8c52 0x12f425f847d0f22 0x247c2e9853c88a3)))) (q (q (q (w 0x22544a4879288bb 0x3024315898a88d7 0x11b601b88c5029e 0x18ac3be814f0ef1) (w 0x11b40e887730c52 0x18ac1d941d1806e 0x11be097803e8767 0x11b21d9c3b3111d)) (q (w 0xbec06a446d8572 0x24244688c0088f7 0xdd20d9c1b308ff 0x196c1b3448797fe) (w 0xdd45ef867d0d32 0x53c4ce8999024e 0x6140d74493803a 0x31c03b85370d42))) (q (q (w 0x5b41a680630182 0x1f04091812b02de 0x2b6c42888a7101a 0x27fc101862906ea) (w 0x193419a849316fa 0x19fc3418657128a 0xbec16b82c10cfa 0xc6400e814f133a)) (q (w 0x2662060c38503ca 0x267409d812f090e 0x210c41440c7803a 0x8041b3416d8cb6) (w 0x5be34286930c86 0x5b20d7c55501dd 0x2b440e8416d8ebe 0x6ec5ef8375024e))))) (q (q (q (q (w 0x2a1446141d186f2 0x5b41bc8c1703a2 0x744ce809f0616 0x2140b6c14f1332) (w 0x266423682b901aa 0x9dc0e641d1829e 0x82c1ba865b024e 0x2b8c04f81e5041a)) (q (w 0x266400e899d06e6 0x9de0a781d105f6 0x49c336807700e5 0xe2453c837503ca) (w 0xa044d78243037e 0x16c413b88c302fa 0xbec0d885b508ce 0x2674236899903a2))) (q (q (w 0x1ce437801d029e 0xc2c56f89eb06c1 0x10e41b4809f02fb 0x15c42c48383135e) (w 0xbdc00e814f133a 0xecc236862901de 0x9de2c480ee83a3 0x1a742ea87191025)) (q (w 0xda40be83610ae2 0xbdc2a2830b0706 0x744ce83b3013e 0x9dc4d78bc3029e) (w 0x53c236801d03a2 0xf84231839c82fb 0x5f443780ef0b2a 0x1b8422841d1829e)))) (q (q (q (w 0xe1406387370406 0x744ce85e91252 0x31c08b8620818f 0x7401f814f110e) (w 0x301c40c825f0746 0xfb4077809f029e 0xe0a063c01d035e 0x301c07780c70ba2)) (q (w 0xae40e88547029e 0x31e0be886f00e6 0x16541cc83e106fd 0x4bc1a883b8822f) (w 0xfc4ce83751616 0xdcc46141d1803a 0x80c5ff897d04ef 0xddc13b4281829e))) (q (q (w 0x45c1f681d084ef 0x3bc43c809f0a8e 0x5f406386290502 0xae400e81af00e6) (w 0x28ca039c14f10de 0xe0c46182d70182 0x274c4d78243182e 0x21bc23682b902a6)) (q (w 0x53c4ce830b04ee 0x1f02060c547003a 0x2c2c0e882ff018a 0x26741ba803f025e) (w 0x142c06088cb003a 0x27c140814f00e6 0x30042b881b08183 0x5bc042870d01aa)))))))) (q (q (q (q (q (q (q (w 0x2674185824311a6 0x1bac28240c7803a 0x276401f869f08fa 0xae440e88cb07da) (w 0x142c00e899d0616 0x102c5db4117829e 0x178c2f3854d07a6 0x30042b2859f0b46)) (q (w 0x4dc386871d0e72 0x1514063816f0276 0xc2c08b89af0486 0x21bc00e814f133a) (w 0x1cc1d9846d0a8e 0x27c0a780c11332 0x30417b86888183 0x1cc406a407380e6))) (q (q (w 0x30604980891332 0x151416387170b3d 0x11b44d7809f0486 0x53c00e899d0766) (w 0x10dc1d1856e818f 0xc9438d82390d96 0x151c46583f70b42 0x53c1d9807308da)) (q (w 0x11ec06040c7818e 0x10740e840c18112 0x15bc12f82810222 0xd641d1889502da) (w 0x7446583f7086e 0x27c17d80d50766 0x11fa06ac14f0a8e 0xae406a89af0b9a)))) (q (q (q (w 0x1b2c00e899d0766 0x11b416b82c30d06 0x9dc03980c1013e 0xc9a06ac14f02fa) (w 0x190c1ca836715aa 0xc2c12986cd120e 0x232c22181e501ba 0x744ce85d7070e)) (q (w 0x27c0a782770182 0x30406385a501aa 0x11b41d9817d04ee 0x278a039c073029e) (w 0x1eca060c18b06d6 0x1002063c7bd0c56 0x314063818d06da 0xe140f2814115ce))) (q (q (w 0xcdc11d8241063e 0x109c33f89450676 0xd841b3801d00e6 0x11b4161867d0d32) (w 0x2fac3158a9881ab 0x239c16f83c481bb 0x11b400e82c70586 0x18ac1b2411180e6)) (q (w 0x21657380850ee6 0x45e17782f501b9 0x151414385e90365 0x223431588ac82a7) (w 0x5be508856a82db 0x284c4f28c0306cd 0x18ac430417d8d32 0xfc1f681e6835f))))) (q (q (q (q (w 0x31c0c789cb08fa 0x2e442d286210a32 0x6ce00e881d0b3e 0x63c57389e9018d) (w 0x190c1b389d9030a 0xb0c03b81b30e3a 0x11b4226817d0cfa 0x16342c5809f05ae)) (q (w 0xae400e854702de 0x304063417d80e6 0x10c1c6854f018a 0x214109823b002a) (w 0xd841b385a30b3e 0x190c38c82c30582 0x1ce439a829b0d0a 0x17d42f1811701ba))) (q (q (w 0x1634185817d0bd2 0x5b400e854702de 0xb5c04f82b902a6 0x1132060c07308da) (w 0x49c0a0417d831e 0x2954573808506ea 0x45c1c281e503fe 0xb5c039846d0bea)) (q (w 0x1dc08f80d48283 0x2b9c0ff81df03ba 0x31c226819b0332 0xc2c16b818502fa) (w 0xb6a06ac073013e 0x50428c862114f2 0x14ea0a0c0730572 0x10bc581862b1216)))) (q (q (q (w 0xdd40c48ae7040a 0x36401f83ed12ee 0xe1430781e5099e 0x31c04f846d089a) (w 0x5bc2c6858b0282 0x7415c881d0a8e 0x10c40d7414180e6 0xfc1f68b03085e)) (q (w 0x151c04f844d1252 0x45c2f4801d103a 0x15bc1d181410bea 0x24fc39982c10472) (w 0x254c36486650dc2 0xd9c34e869f0d36 0x5bc2c680c101aa 0x74185815302da))) (q (q (w 0x151c04f82d708da 0xb8a060c2b900e6 0xe0a06ac77f0dee 0x7421383b30182) (w 0x7421340c180e6 0x1ec200414180e6 0xb641a480130246 0x18f419d82c70bc6)) (q (w 0x183411c85e90582 0xc2c236858d0ad6 0xd24504407b84d2 0x160c2d1859f05b2) (w 0x1ec0b6854502a6 0x201444f884d0ef2 0xecc2fc807308da 0x1ec0b6418984d2)))))) (q (q (q (q (q (w 0x18ac45f877302a6 0x1cc23682b90312 0xb5c373407b8766 0x5b40888153010a) (w 0x2161d9807308da 0x1b9c088c3a304a9 0x13bc0b78569007e 0x21454b858d099e)) (q (w 0x2514399807b06ea 0x1a6c4a987190dc2 0xc2c1b0869d0d3e 0x7404f854701ba) (w 0xda4039846d0572 0x504060837306ee 0x15a4088803e80f7 0x2a5c2c684cf09de))) (q (q (w 0x3002042c09f003a 0x2140b685450b1e 0x1b84399862f06ea 0x1a7c34d88f70cca) (w 0x2b9c18583610d3a 0x45c3b4809f0a8e 0x11b41d980dd018e 0xdcc1bb836900e6)) (q (w 0x1ec0a080c106f2 0xd8a039c073137a 0x16d203dc36b060a 0x261c4de408585f6) (w 0x2442060c073006e 0xe8c0aa8b030c56 0xb542b7894d00ee 0x12241418239007e)))) (q (q (q (w 0x16dc20c83670676 0x1a644a286dd083e 0x146432f86610c42 0xdd41078127081a) (w 0xba40e181bb0a8e 0x164c2678385046a 0xf0c2fa860d07d6 0x2e8406e830b0332)) (q (w 0x27c039803705c2 0x74060814f084e 0x4ec4e487a68223 0x13bc52a803f018e) (w 0x6ec1e184cf0222 0xba404f80dd084e 0xdc5d0801d05c2 0x70c060814f00e6))) (q (q (w 0x3040a7844d0706 0x2b5417080dc8223 0x1cc01b8ba116fa 0x1cc59e8036822f) (w 0x188405b88908283 0x1d5428585110e52 0xfdc21880b7819e 0x133403b83a303ce)) (q (w 0x3cc07b8b0303c6 0x12b427b81190826 0x45c063832f01e2 0x1cc01b8355029e) (w 0x33e2ad80c10bea 0x79c1fb80b704a5 0x78c4c280771606 0x33c07d831701fe))))) (q (q (q (q (w 0x11342b883eb0b26 0xb5c101817d0c1a 0xe141aa85f50786 0x740a080dd0706) (w 0xecc03980371742 0x4445738117018e 0x37205bc0c1029e 0x1cc01b82eb05ca)) (q (w 0x30605b837306ee 0x26f413b830d01dd 0x30405b8073006e 0x17a4186860c819f) (w 0xc2c34d87330bc6 0x151c534816d0a8a 0xda404f8a0f0766 0x53c06e8073006e))) (q (q (w 0x2dc1b98377019e 0x53c063817d0182 0x1ce05b8379019e 0x744ce814f084d) (w 0x514486407380e6 0x1e1205bc0730126 0x1cc2e540c183f2 0x85c10989dc818f)) (q (w 0xafc54340cf842a 0x3760398ad30616 0x1502078caf30fc1 0x1cc29e40fb80e6) (w 0x446039860481ff 0x171a08bc0730c0d 0x1cc2e1411980e6 0x516039853e8283)))) (q (q (q (w 0x17220a9c0730a71 0x1cc482415580e6 0x5be03988ec82db 0x25220bec073128d) (w 0x1cc471418980e6 0x6ce039874c835f 0x23aa0e8c0731799 0x1cc2bf41e780e6)) (q (w 0x85e0398bf0841f 0x2fb2129c0730eb1 0x1cc486426980e6 0xa06039862484ef) (w 0x25b2143c07312c1 0x1cc47742bf80e6 0xb1e03989928583 0x265a16cc07311f1))) (q (q (w 0x1cc32042e380e6 0xc5e0398bf485ef 0x26a2192c07308e1 0x1cc2bb432780e6) (w 0xd56039868c865f 0x25a21acc07316b5 0x1cc298436580e6 0xdfe03989b086eb)) (q (w 0x26ea1c6c07308c1 0x1cc0ed439580e6 0xe6603988e883b7 0x275a1d9c0730d9d) (w 0x1cc4fa43b980e6 0xfb6039868087c3 0x23ea200c073102d 0x1cc229440d80e6))))))) (q (q (q (q (q (q (w 0x1d603980748827 0x2b7220fc07315a5 0x1cc49d442780e6 0x6d603981b4885f) (w 0x2922083c073020d 0x1cc3a8443180e6 0x40e0398102886f 0x29f2226c07312e9)) (q (w 0x1cc4b5445180e6 0x11860398a5e88a7 0x56a180c0730601 0x1cc546415b80e6) (w 0x196039806488c7 0x332233c0730f0d 0x1cc12b40cd80e6 0x20e039808284af))) (q (q (w 0x52a01ec0730079 0x1cc084414b80e6 0xd0603983408213 0x96a1b8c07306e1) (w 0x1cc127425b80e6 0xcc60398330849f 0x9e2139c07304e5 0x1cc183427980e6)) (q (w 0x1176039845c860f 0x2402039c07308d5 0x1b24140446b8166 0x11b642b826102ea) (w 0x1fa220ec0ad0839 0xc2c0be44719506 0xa042a28bd488f7 0x121e06287ba88ff)))) (q (q (q (w 0x7a2249c283083d 0x269c3eb44a58996 0x1182254c7d90fb6 0x190c182835b0646) (w 0x83458a44ab842e 0x165c2b9887e895b 0x2ae416b82e502aa 0x2cf4256877108b6)) (q (w 0xa0439588830a8e 0x9fc1c144af910e 0x27441b485970ad6 0x190c440854706b6) (w 0x27c418830b042e 0x12bc43c44b98472 0x8e43c884b9006e 0xc2c0be833b06a2))) (q (q (w 0x221c10b86931062 0x47c00e84af813e 0x13362b98ade897b 0x1f4226cc01d1061) (w 0x118c10081851536 0x18040aa44dd851a 0x79416b845b134a 0xdcc1c2838310f2)) (q (w 0x12b41288b9d0ee2 0x1e4426e8037167a 0x20c4185863d06a2 0x8e4266887f003a) (w 0x1a14441888110fa 0x23dc39582170d26 0x12f404f88870502 0x137455c803684a3))))) (q (q (q (q (w 0x15ac3c8822b04fe 0x18f443f83510b2e 0x220c4408547099a 0x23dc10b86930d0a) (w 0x20c418588870502 0x27c25e8251068a 0x12d41d184a4899b 0x98c54a85e7099e)) (q (w 0xda252c09f0a8a 0x15ac13f830d0972 0xccc252887f0b2e 0x20c4257830b099a) (w 0x279425e8251068a 0x221c140826911ee 0x220c440809f0a8e 0x72c0f187d084a3))) (q (q (w 0x72e0c2811f00ee 0x72c252cad11239 0x1a14231835b06d2 0x1f42257c2170c86) (w 0xdac0ca87b115aa 0x107c1b086690c62 0x89c141867701c2 0xfc4125829b0556)) (q (w 0x9ac55c8b41059e 0x1fcc422854705ae 0x85c321830b10f6 0xdc11c855b013e) (w 0x2841278770844f 0x21e2127c1e3129e 0x7142cc89210c8a 0x6140e5824f0fa2)))) (q (q (q (w 0xe8c08f8217120e 0xa043958155006e 0x3ac2f8424f9106 0x179c24b832301d2) (w 0xe642cd82910bc6 0x89c0a0824f083e 0x15ac2b78571095e 0x18f419b82390032)) (q (w 0x22043f988450a8e 0xc2c12885f91106 0xa0439582170d26 0x156c04f826913ca) (w 0x157407480ea8033 0x127c0a040eb8bce 0x1b4424242278232 0x3a409ec73b027a))) (q (q (w 0x179c2ae80eb092e 0xc7c113859b0bc6 0x107c1cc82910512 0x2794140872b0616) (w 0x125c09e40e984d2 0x178c2f3855d01d6 0x3062075c2270b36 0x3aa09ec319167a)) (q (w 0x1cac18582910512 0x39413489e50502 0x117443c40e581d2 0x1884267858b0a32) (w 0x7942fa83c30c1a 0xe0c17483851832 0x151c534887d167a 0x169430a843081d3)))))) (q (q (q (q (q (w 0x3941b0836901d2 0x17e444087f3108a 0x24fc10b86430616 0x156c140872b04ee) (w 0x27c2a38a69027a 0xe0c1b98c1881cb 0x394075c2d7167a 0x118a072c54714d2)) (q (w 0x39401b89e70396 0x1a1418588810666 0x30ea072c09f042e 0x12fc0ef81fd1242) (w 0x62c07687d10f62 0x16a431a862d074e 0x1dc34a80430282 0x1b8443d87f3108a))) (q (q (w 0xe8c140872b04ee 0xda418f84a5030a 0x1a14120846306b6 0x1a4c19d826d0c86) (w 0xda407440ed842e 0x1d042ae859b06c2 0x5042d285a90c76 0x3b401b813d01d6)) (q (w 0x15ac2b785710b1a 0x39419d823904da 0x1fcc2a3855b0032 0x17e4441888110f6) (w 0x190c349830b04a2 0x1cac13b893f042e 0x27c13489e50502 0x39613f830c8033)))) (q (q (q (w 0xfac6008593006e 0x2204306860f0ae2 0x17a414088f704a2 0xc2c00c887f15ee) (w 0x6604f826913ca 0x1362074c22d08d1 0x254c14040198032 0x3b6370827681d7)) (q (w 0x151c2b783a301b2 0x640f4809f099e 0xfac0728592827b 0xf418583288283) (w 0x17a42fa8b4305c6 0x86a01ec09f08fa 0x11f44ac83570dce 0x1ccc26782770dc2))) (q (q (w 0x72e194830b04a6 0x28d4063807713b5 0xb7c1968352844f 0xd5c0e58853044e) (w 0xca418589590552 0x85c34282530e66 0x12ec08f80d90746 0x6423e82770dc2)) (q (w 0x72e0f484cf013e 0xcbc2d483fd14b5 0xc3c1828adf0fae 0x20ec41e883912aa) (w 0x11f40e58bef0bce 0xe2c14087190e0e 0x133c00c82770dc2 0x7a412987330686))))) (q (q (q (q (w 0x8b413f8b43013e 0xfac0a08593006e 0x4f401e860d0ae2 0x43a01ec1e90032) (w 0x43e1c28389148e 0x2d0a09ec4eb03ca 0x29e43d540e981d2 0x5bc22d85110ed6)) (q (w 0x6441e88330582 0x1d9421387608397 0x131a113c1ff14f2 0x1e7206ac0d5040a) (w 0x89c479891f084e 0x144406a81ff14f2 0x24fc00c82c102de 0x118c01b40d584ee))) (q (q (w 0x1ecc306818f0282 0x3342f180c50bd2 0xc2c06a888f1356 0x1ccc26781cb0032) (w 0x3a4087809f04a6 0xf427784eb027a 0x20f4164882c819b 0x8143e940d581aa)) (q (w 0x215c13c84271706 0x224444787931066 0xea206ac01901aa 0x2fac54c87ed1526) (w 0xdcc1bb837905ae 0x35606a83850712 0xddc1bc8c2b1531 0x3540f2838506e6)))) (q (q (q (w 0x16341d180d1068a 0x15bc46085710aaa 0xf427780cd0ad6 0x118a01ec547099e) (w 0x63c03a40cd8616 0x356288883081a3 0x1eaa074c4cf02de 0xd1c00c413d81aa)) (q (w 0x72e1cb8c568283 0x1eac41981f501d1 0x1f1c58e883c81d3 0x7dc3e4876b0d6a) (w 0x35407f815303d6 0x3a43c481d10de6 0x3563d584cf1066 0x1eac09e80d11061))) (q (q (w 0x35641980d5007e 0x2a92074c0ed0911 0x257c06a40ed808e 0xb242eb883c827b) (w 0x133c41982c10886 0x89e06287aa82a7 0x1da41c2837316a5 0x8b42e0876a845b)) (q (w 0x7ac419422d83ca 0x93c11687c8849f 0x8b44af87aa845b 0x6141cc422d83ca) (w 0x94623d809e849f 0x9ae19b8bcf0669 0x9fe41884670f91 0x7c64a581f1001d))))))))) (q (q (q (q (q (q (q (q (w 0x10214dc0dd08a1 0xaae57f80418386 0xbfa16fc1571041 0x63c097816102e6) (w 0x5ce0f2874a82c3 0x5cc61582f50ed1 0xaac57f8231185a 0x7c0b0887885c7)) (q (w 0x1ecc00e822d0a16 0x20a0b0caff05c6 0xb7c19681dd030a 0x334447408390f2) (w 0x1ae00e822d00d6 0x16c03582e905a1 0x20c04c81df030a 0x142c0f282e302c2))) (q (q (w 0x1ae1558aff0462 0xf5400f80d10f21 0x2bfc285806b0efe 0x1e4c0f987b280d7) (w 0x2bfc0358ad90ee6 0x79430e838480d7 0x8ec16e82c48107 0x2660e484110c6a)) (q (w 0xc7c1b782a30585 0x19642f1416186ba 0xc9414281c9846e 0x1bfc354816106c2) (w 0x64412182410c6e 0x5f419d8195038e 0x1a4c342830b0536 0x94c39982170c86)))) (q (q (q (w 0x18f418185e282c3 0x26437f831f0646 0x107c142828b0c6e 0x4c40e284630732) (w 0x1a4c3998161026e 0xc2c10b82530d0a 0x58622182c08133 0x71641984cf045a)) (q (w 0x86c3a984770a2d 0x1e5441588351072 0x1124223883d0a8e 0x3540d584cf0856) (w 0xfc278840f1066 0x202a10dc8371656 0x7140a78019147a 0x20b441b8b2b007e))) (q (q (w 0xb0412986dd0436 0x8b4267883302de 0xa8e23e83b48437 0x156c4168807007e) (w 0x2942eb8a4e8557 0x59420c83130596 0xa8c01f894d1182 0x110c2ad8837105a)) (q (w 0x2c12052c39b072e 0x112c41e876b0b5e 0xad435880a50892 0x1b742a3882b106a) (w 0x5bc160844304a6 0x29611684cf1066 0x127424a81bd041d 0x21b435882aa82cb))))) (q (q (q (q (w 0x201c01f81650a2e 0x71446e86dd081e 0x133c0b782530582 0x8b441588350ab6) (w 0x20b441980d50356 0xa8a0b2c8410b72 0xfc41882b50d62 0x1b740b7882b106a)) (q (w 0x8b4160845504a6 0x1bbc419883d099e 0x6f6416855b0436 0x201c01f80d91061) (w 0x6f436e8165079e 0x94c16081c50436 0x20cc11684cf105a 0x6f606280d482cb))) (q (q (w 0xb6429580150491 0xb9c1d1827f0af6 0x20e4194883b073a 0x20f441681650cea) (w 0x116c2258457132a 0x82c3c4876b03b6 0x20ac41a895f0412 0x14340e282c101aa)) (q (w 0x94c383816f0a1e 0x86c42082770cca 0x8b426788311066 0x17c20b2c1bd0f92) (w 0x66c2f283170646 0x22c48b419b861e 0x193c0cd813f0c5a 0xf3c35b886d0e7e)))) (q (q (q (w 0x11f406c850d0036 0x1b74160816f01d2 0x9dc33282530e66 0x13dc2fc816b1062) (w 0x20d4267803f09ea 0x20cc116882b0fce 0x2044202839b072e 0x81c09e413f82ca)) (q (w 0x4f60b281cb01aa 0x20f441680a508bd 0x1dac22d844b08ae 0x8b426782c1027a) (w 0x5941cb8833106e 0x1ccc27d812c82d7 0x94c0da84570a1a 0x20d419482c102de))) (q (q (w 0x4b641d822d1056 0x22407d898d133d 0x156c20a882d0896 0x8b42a38955025a) (w 0x17e4202839b1022 0x184c17c8152825b 0xbcc2d7811506f6 0x20cc1168449107a)) (q (w 0x59406a851b072e 0x164438541538886 0xe5c17985af022a 0xca40da41158a36) (w 0xfbc41d8955014a 0x11fa052c81102ca 0x20e42d2883b12aa 0x1154052894d0852)))))) (q (q (q (q (q (w 0x54c4168115107a 0x4b43b5806d0886 0x4fc418816b099e 0x59440880d50a36) (w 0x8b426782c11066 0x2b3c552406d9066 0xf3c00d813310da 0x3a4233850d0332)) (q (w 0x1b744c7883104aa 0x5bc12982690582 0x1f9c41a84cf007e 0x1014419822d1056) (w 0x20ea00dc7c902ca 0xd9c28485df036a 0x1a640cc8045008e 0x8b42338269131e))) (q (q (w 0x52c4ca8096814b 0x48405286390c5a 0x119c1f0850d024a 0x1f9c41a816f0582) (w 0x20cc267822d1056 0x1e243e4806d0572 0x6e418801b09de 0x110c09e843d07d1)) (q (w 0x1f2423380770582 0x133c00d88331062 0x96c3164097845a 0x25c3b583ef132a) (w 0x2942868013027a 0xb04418846707c2 0x133c3e4801b02de 0x8b441587e7106a)))) (q (q (q (w 0x286c258401b9066 0x13d40e589cf03f6 0x7f41a0876a812f 0x5744b181e1105a) (w 0x20cc41b84cf015a 0x6c04b84ef0f12 0x29606a816500da 0x20b40f184c30dc9)) (q (w 0xb041a084430c3e 0x8b426781fd0ed6 0x13bc3c482b91066 0x12c40b2806d012e) (w 0x25e06a801b014a 0x25c159881508e1 0x1b400d80d5014a 0x2bbc25881e2812f))) (q (q (w 0xb041598a1b0c3e 0x133c04b84f703f6 0xe5c41980d5045a 0x6c15c81650736) (w 0x1124063401b80da 0xbec5c08c3f0ae2 0x1b61c4838505ae 0x1e4c3c8851101a1)) (q (w 0x1ac0b740978efe 0x2b63998252814b 0x1eda068c3b30f79 0x139428f879714ea) (w 0x9a423e86dd131e 0x3bc00c809f04a6 0x8cc41b85550fe2 0x3561178235003a))))) (q (q (q (q (w 0x15a442d83a30761 0x15542a988991192 0xe8c54a88a8822b 0x4b61cf84211402) (w 0x188428583af02dd 0x4b426785570ab2 0xa0436481150a8a 0x94c3838019113a)) (q (w 0x27c2aa80ef1142 0x63c3db40d581aa 0x3541b483790732 0x15540778019013e) (w 0x356445801d106e 0x1102077c0fd091d 0x1740dc411580ba 0x2b0c13b405380a6))) (q (q (w 0x16ec1038a2e825b 0x4fe26280ee827b 0x5a4011802b0ff1 0x3f4245839b003a) (w 0x122c1cd840282a7 0x5a60f886ba82cb 0x280a0b5c37d05a9 0x1ccc239809f134e)) (q (w 0x743e487d904a6 0x4141e186da8337 0x2f5a0dec0d50a8e 0xadc1be81bd07c6) (w 0x1194014827b13a6 0x66c2a388c10ad2 0x1314260801d01fa 0xdf45eb419b82a6)))) (q (q (q (w 0x151c4e983e30156 0x2ac1be86d8837b 0x6f623281bd04ce 0x2f5a0e2c9d304cd) (w 0x110402f81c505d2 0x202c0de89c70136 0x151c00e84650052 0x130426284210736)) (q (w 0x2ac0b5405f82a6 0x2ae09e89ec8137 0x6e4029804f0881 0x196c06e81d2809f) (w 0x2ac0f2822d009e 0x13c02a8114809f 0x26c01b82770cca 0x66c08f800302c6))) (q (q (w 0x108425184a701fa 0x54c02f84c1098a 0xc2c566404f803a 0x1d0c36a854504a6) (w 0x8e011844080a7 0x100c01180530fd1 0xe6c07e8473009e 0x230426084c50842)) (q (w 0x742a3815300be 0x57c2474023813e 0x592027c02301fa 0x14e02780fd0102) (w 0x21e43d9818f0a11 0x1304262842080bf 0x140c200409b80a6 0x294c28884588157))))))) (q (q (q (q (q (q (w 0x53c055805f0582 0x9dc375843f0886 0x17c4e3880a80bf 0x1740ef820503fe) (w 0x26c1cd84030152 0x131401183ef08e6 0x534247405380a6 0x14e07e802300a6)) (q (w 0xe8c26284bf007d 0xbda02ec473023e 0x255c22187e31502 0x28c0ec80a903ae) (w 0x129c25184410876 0x123c246815d0736 0x3f42158053027e 0x14243fa40538046))) (q (q (w 0x6140ec844107de 0x17e01180fd08e6 0x77c03b89e70e85 0x1bac342805d00be) (w 0x79413b82170dc2 0x13c029822d0486 0x8c07e86ad006e 0x97c1d1812c80bb)) (q (w 0x274c01f8473023e 0x8c356805d0daa 0x17602780fd0442 0x174057802b118d) (w 0x13141ee402b8046 0x14c0f2804f0102 0x3ba015c0230056 0x8e011802b029a)))) (q (q (q (w 0x2bc2015c0a91389 0x29d40b1404f81aa 0x2872001c01d0006 0xe82029c0d500c2) (w 0x35446f405d81aa 0x3606a800c80bf 0x1a005c0d50015 0x354595400781aa)) (q (w 0x26e06a85188103 0x2402054c0d50b39 0x35454e40ab81aa 0x37606a8b88815f) (w 0xf2a077c0d50625 0x35423540fd81aa 0x77c101807281ab 0xc2c4608185007e))) (q (q (w 0x53c04f8547019a 0xb0c03b808910ae 0xd5434282390872 0xdc3b9828d042e) (w 0x223c16b82eb05f6 0x2fda039c01d1066 0x62c192862d06d6 0x904066830b031a)) (q (w 0x61412b41158476 0x2abc192413d86d2 0xdc447809f0616 0x288a09fc01d1066) (w 0x28ac5a080570d42 0x18f404f40578532 0xac404f41538472 0x53c4ff415f86d2))))) (q (q (q (q (w 0x74419821702be 0x1cc09f83830712 0x4fe03b846c80e7 0x223c102897b05a2) (w 0x740a9883282bf 0x4fe09f82d282c7 0x94c4a2820502c6 0x35401f41639122)) (q (w 0x8e419c811f025e 0x1e4c0b180b305a6 0x20cc12989450406 0x2a42374163803a) (w 0x8e4132833907f2 0x1a82054c0b305a6 0x99419c8005034e 0x2a409f8239059a))) (q (q (w 0x7fc0af829502c6 0x251410282030f26 0x224400e883304a6 0x2a6115888f00e6) (w 0x1dc09fc26102e9 0x15c4bd82d110ae 0x94c36589450152 0x74419820504ee)) (q (w 0x15e44780731122 0x1b2c03b80a1027d 0x2a642b888f04ee 0x94c4a28153126d) (w 0x2a209fc01d1066 0x1cc09f88910166 0x1cc0548890827f 0x4fc0ef813f1272)))) (q (q (q (w 0x25143e289368153 0xc2c0be82530d42 0x2cc00e8833013e 0x18dc03e80c2827f) (w 0x16a4137822500c6 0x2ec408c863d0246 0x1ca418c809f005e 0x31c54c864d128a)) (q (w 0xb8413b825303a2 0x224458182d705ca 0x4fc42b807300ae 0x8143d987930ee6) (w 0x2a40f281ff0406 0x223c44488470fee 0x2a62017c01d1066 0xb5c17280c70612))) (q (q (w 0x7441989ff167a 0x2244102833f005e 0x25bc31b405780e6 0xa245348225111a) (w 0xd8454c80490316 0xe0c1b483730732 0x1dcc1a6834900ae 0x8144ff833f0f26)) (q (w 0x222442387f70406 0xbc06287b3167a 0x85c32182770d96 0x151c44780731122) (w 0x15e00e88330616 0xe241c282e5160d 0x1c245054063967a 0x2d64306407d9742)))))) (q (q (q (q (q (w 0xf0c2fa803d1386 0x215c4ad807d1532 0x27fc04f830b00ae 0x85c3218063040a) (w 0x20cc15c8b3d00e6 0x21e2017c02f003a 0xfc09d803d87c2 0x7943e9801d1066)) (q (w 0xf202bc02f00c6 0x1db42ae403d83ca 0x1ec1cc89ab06da 0x223444487f70616) (w 0x104431b873b013e 0x291403b80790156 0x8343d98773030e 0x4c409387930412))) (q (q (w 0x190c01e811f026e 0x85c33287070e66 0x211c3fb827704a6 0x1f4c0f2801d1066) (w 0x15e02b802f00c6 0x1e4c1068c0d0ee5 0x9dc01e8665024e 0x15c42b801d1066)) (q (w 0xbe031802f0fa6 0x1e043e78095085d 0x2ad40118c4e807b 0x29c5ef80528047) (w 0xe3c1c88a0280a7 0x20aa02bc09f015a 0x73a02bc057003a 0x2e8a031c08d032e)))) (q (q (q (w 0xafa03ec0570242 0x2563c987d3024e 0x29628580f10149 0x10940ff86670935) (w 0x2760fe809c814f 0x17ba054c21d0975 0x2b602b850f0a1a 0x5bc16085110c89)) (q (w 0x31e48588908187 0x10c0c9801715c9 0x5b415f812d09a6 0x4b602b847d01d2) (w 0x84c10c8be50ff9 0x54e26a844e827f 0x9e20afc4d701f5 0x15c29982b507a2))) (q (q (w 0x59602b892482c7 0x5ae19b89650399 0x5d601184ef0209 0xd02075c0eb1239) (w 0x62e3ce88910906 0xe020c6c36906c1 0x2a6a0cbc2cf0e12 0x67c063419b8286)) (q (w 0xcb43bc40c78336 0x6e644887bd03ee 0x134146845707fd 0x103417b837f02de) (w 0x2cc01b82c707da 0xcb435a877900ee 0x220c456842b113e 0x224406387bd030a))))) (q (q (q (q (w 0x1b040a1819f0372 0x7441e88730336 0x13403a809e809b 0x31c0cd81851106) (w 0x1bac29488b2809b 0x66c0c2888304ee 0x1360268861018e 0x1d64858c3f01fd)) (q (w 0x11f4448848301a1 0x1de40f9888310e6 0x31e3de804d0f3a 0x29744e9847315f9) (w 0x109403a889081a3 0xf1431e833b02e2 0x1e74002803701a2 0x744379830b009a))) (q (q (w 0x9a44f282170d26 0x124c36c40d1907a 0x261405980d5030a 0x74002883d01a2) (w 0x31c04f4005813e 0x772002c005065a 0x16002819f03fe 0x31e448848300e9)) (q (w 0x744379804d018a 0x16b2002c00502ae 0x17fc391838d054e 0x22cc60486b7033a) (w 0xc1c23a83a502ca 0x224424184e5163e 0x21843ce889f100a 0x9dc37081d10de6)))) (q (q (q (w 0x15c43982810e32 0x140708bd1006e 0x13440a8883033e 0x3440c5877881a3) (w 0x14430804d102a 0x7441e40d183fe 0x246c28f40d181a2 0x220c44880c700ea)) (q (w 0x120c06140c78f7a 0x1bac06340c39122 0x55c0e882770de6 0x1ef44488c3f0186) (w 0x16026800501a2 0x2b2026c3790251 0x45c07f831d07ae 0x197446e86f30222))) (q (q (w 0x7340d7816b0cc2 0x602b8000815b 0x18e2061c0570c6d 0x15c35b40c780ae) (w 0x35602b886c81a3 0x18b2070c0570d71 0x15c318411180ae 0x50e02b895c822f)) (q (w 0x296a0b2c0570bf5 0x15c2bc418b80ae 0x67602b8a2c8337 0x2fe20cfc0570821) (w 0x15c07141af80ae 0x6e602b84d081c7 0x52a083c057020d 0x15c084414b80ae)))))))) (q (q (q (q (q (w 0x6f602b82728213 0x87a0e2c0570569 0x15c04c41cb80ae 0x15e02b81148133) (w 0xa08ac01d0e49 0x10411840038012 0x7365d48ab88083 0x36a083c1eb020d)) (q (w 0x2cec01140db8012 0x75e187846283a7 0x1dda0ecc35d0585 0x73c4fe8a3b019a) (w 0x76e01b82770cca 0xa0206ac11101a9 0x6e20f1cadf11ee 0x4d425b814312f2))) (q (q (w 0x16040688712826b 0x55408c82750b4e 0xf3c207821c81a3 0x57c0b78043002e) (w 0x1bcc0f789310b9e 0x4bc25d866503a2 0x2c2208cc2770dc2 0x1241b1412f87f6)) (q (w 0x143c07141f186c2 0x3fc07d83d90022 0x194c49f817902ee 0xcdc0b580430d22) (w 0x4609381ef079a 0x18d2060c0c1001d 0xa405840e38222 0x2cc07c81e10d5a)))) (q (q (q (w 0x14e17580528053 0x352058c30b1079 0x101c023847909be 0x2a8428f80ff028a) (w 0x1994375893f039e 0x1a7c12c40478a22 0x20d4063814a81ab 0x47409281210fce)) (q (w 0x9dc332806306ea 0x10cc20482f681f3 0x47613b86cb088a 0xafc04881930221) (w 0x1994031807d02da 0x13b404d407d84ee 0x1e840f787e08123 0x16945f987d08243))) (q (q (w 0x19438c85e90c42 0x233401b81ef0502 0x8b460f837900d6 0x484078809f003a) (w 0x1960f787cd03de 0xa2c071406b818a 0xdc1cc841f053e 0x7840ee80a1030a)) (q (w 0x47c095812304de 0x1a4c2f68bb10c7a 0xd4410b81e70772 0x1ea43d287b50f82) (w 0x19404f806b15b2 0x7411681f503ca 0x1a4c121833880cb 0xdc51282170f72))))) (q (q (q (q (w 0x55c37e8b210bee 0x199c1968351023e 0x10456c87c10146 0x7411681f503ca) (w 0xd44128406b80ca 0x29e19680a7023e 0x3e00783c713f5 0x79440a802b014e)) (q (w 0x29e00e822d03f2 0x27c07b80a5051d 0x98c5748a5d0d82 0xee42b881b10fba) (w 0xd440f780f11006 0x19403580a70242 0x1f72052c01d045a 0xee413185710362))) (q (q (w 0x2aac05587d901c7 0x7bc0788803014a 0x1ac053812106a2 0x29600e822d00ca) (w 0x2ba419c82390ad9 0xee407186930ae2 0x200c052811f042e 0x4841a881ef01e2)) (q (w 0x8b4032806b014e 0x2ec60f4065803a 0x7bc0ac406b9006 0x29e4db8398814b) (w 0x38e0c280bb813e 0x3a051c0a303be 0x79456c88150056 0x8b40f280a50146)))) (q (q (q (w 0x46a007c1f9003a 0x77c1bc8ad50192 0x1d0a015c81516fa 0xc2c01b80a388c6) (w 0x6141bc809f11c2 0x8b440a810b0056 0x2960f28667003a 0x29bc036831507bd)) (q (w 0x7940078c3d00ca 0xf1a007c0a503ea 0x1960f281e116e6 0x30402a837901b5) (w 0x19440a8b7d0a4e 0x1ac0f2800f15b2 0x8b2007c1e503de 0xf6a032c01d0132))) (w 0x35c803001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,86871955923083),(2,131952066846832),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,968357489278197785),(8,16617317566374688207582504735411003417),(12,1966170),(13,119309226369078),(14,183),(15,14362001441),(17,127008090284239),(18,1116958681171476507),(19,118761685377159),(20,932341340871843978),(21,64985666478548567947673745),(22,8486434619096563007647),(23,1433696),(24,12987016787981636984849),(25,5903647236803349586055),(26,6235720160275852370055),(27,1425454),(28,128102769434758),(29,6494033124102673408139),(30,35560540677029360042707556189195206686),(31,14362787926),(32,86871888822305),(35,39187862002565851698234414048136619002776208424966),(38,92919269892241),(39,103915124400267),(40,66497856775239131735425170),(41,132502896484505),(43,284758551490908693119778439197),(44,819738701105192983),(46,14228750536),(47,119311441690777),(48,96218878550169),(49,10551947481160811274251),(50,284760364879602079119293276188),(51,113260301500443),(53,968360791504592929),(55,96216798019623),(56,199018853261347),(57,16174538848),(58,106394327265887860229415000),(61,1414193508469940250),(62,1012752523529061812034269863961),(63,12323460986805389221902),(64,136903762043084),(65,1810465),(66,132506990534801),(67,9150512881256066441231),(72,995414829090185369),(74,5829855727215828008986),(75,702645112471740440),(77,14832697501),(78,968374535870193809),(79,114),(81,5387070839942401089562),(83,87968648192026),(84,3813563557349565451057300626683036591835922438),(85,1040449725315334286),(86,1349350269887736214376938461898709597021224982),(87,132505379938511),(88,1080963973845483571),(91,355810211233259546),(93,10737868826),(97,1823976541990764550),(98,1302685),(99,1841990940500246534),(101,75264487676535635382100121),(102,517972784711065626),(103,247723820377620494),(104,500915584819735427168524935864474682204208),(106,1927637405255786522),(107,72845455409661261185933454),(108,12618090910408166268998),(109,465519862336859903924739702923),(110,98967926202510),(111,596749970051835241733584781457),(112,1837523629186318408),(113,10738688055),(114,15637799081),(116,517963990832963606),(117,58827093696526),(118,104576326557677773400432651),(119,69823804979456633566838958),(120,9150296712870456139806),(122,10604478491),(124,450639494108667306447139495961),(125,1585320401054597152),(126,9187564043223227007144),(127,1585320401323098144),(129,12987052816778924843040),(130,9150666051479267893455),(131,3689785713935826280477),(132,5903408493789517660174),(133,87421711687819),(135,1121528264047263904),(136,1751918947952836614),(138,103915124400182),(139,1769933346462318598),(140,2028481147332366490944535259242521),(142,436892599731879950),(148,103365435662481),(150,19109721485375612037220243545558081558),(151,1630361895557521419),(154,454633859523945113938808465196839636058135),(158,103914251575343),(159,1612415116274950179),(160,72539718622976900585488413),(161,1012735900393213761052850970642),(162,1585320401323032608),(164,8855364983775710937118),(165,123314123386406114666217497),(167,2040049),(169,12987052816778589241376),(170,1657386792259289136),(173,74962256181087482048905248),(175,12986944724889504055321),(176,114905475383328),(177,960673812940915499691307376719),(178,1841990941372801030),(179,100949475365906288218857486),(180,5829828732011913723937),(182,17594266599438),(183,53332488683552),(185,1482785),(186,8855477611153751400601),(189,12987016787981905428497),(190,30790016974870),(191,7932807100959110078600),(196,544983387359035417),(197,255045873156951779398740230154),(198,172636009545770),(203,11585348008042424434738),(205,299613227610234533879222730786),(206,14942074387581001416719),(207,14351814606019314769930),(209,299615645461932311582196629529),(210,788217356233130129),(212,12618036865563303231567),(215,1824007879146037254),(217,396364600662482975),(218,58830449360938),(219,927838841628008529),(220,15052993577442018517068),(221,99516406693921),(222,19109863487005265641663488428377161762),(223,11342651537),(226,14315123814493904920648),(228,67133519155187911042231414372339908647),(229,16617317561419300461217300369379508230),(230,96768768704647),(231,1288047087694594062),(232,413),(233,1040449725315334290),(234,15200626076826045120544),(235,517972784174022675),(236,11142108166489272180750),(237,55012544907984848780779546),(241,517972787999858726),(244,1753174),(246,11437526291494759424041),(248,172627352502283),(256,6288294709540321106910483858055195),(263,931039717331005828323848421448),(264,80273610948643),(267,432),(270,2028471242300489109506482273075206),(272,124804368777350),(274,14905419600110310195234),(275,100066228879388),(276,99515601338502),(278,12214255649),(283,194620672491619),(287,13208413748962376736809),(293,10847144907794660253702),(294,1117027412192166038),(295,85219869163575),(297,420),(299,58827899002906),(302,2332724718724998253256490438705158),(305,544997684231733304),(306,1035927981128999046),(308,416),(309,767611684168065468537604784168),(312,103365905424529),(315,428),(316,481935193277063238),(318,6530908598401405993108),(319,819741997224165390),(323,3355787290),(327,990878240020267153),(329,10994736874783114616842),(331,34155733468823776454246414),(333,4242998860773306089494),(334,100059182260251),(336,172630640795674),(337,6937391256114866212516770131591240),(340,13651671604913836523570),(343,6775032974612055878588697816588305),(351,17594266632214),(352,53332220182560),(356,508960090113040416),(364,517972787932479526),(365,8855504605810728960144),(371,59485062437019639940397353020015870024),(374,1085463728604979342),(379,53332488618016),(382,702645112874147868),(384,7600761199081552543776),(392,11289920813158069854226),(394,11611144337),(402,58827899027503),(403,436899197002973213),(404,1035927977571672118),(408,544988887064903712),(414,11142315362309238030383),(416,436897547668365329),(417,24832032869),(419,34156102444244244965359645),(426,26391433527334),(428,206716307021912),(429,1414189110893363247),(434,463901001410535438),(440,963818704137879574),(447,436899196801646618),(454,4026875930),(457,91279803055139257592438811),(458,871584748658467005220858331168),(460,63225945579546),(470,827019209844866806891131043919),(471,1540129),(475,12027736550504451858438),(476,66527433523256),(477,118208171557017),(478,1121523315238314134),(480,118211392749703),(481,16711876789),(484,8486470661086043586694),(490,7932802596809591758872),(495,810742502202245148),(496,50029926801430),(498,1085462078800461854),(499,136905372663977),(500,7600878292668978028559),(502,463901001343385614),(506,711622073679855645),(521,927820690223259670),(523,86866720808990),(525,9150296677684942733342),(526,118209245339783),(527,63225609928730),(528,118761685942470),(529,136903694557344),(530,118208171581587),(531,409857804808216601),(538,1504246261309030414),(539,3948067152569081397327),(540,1035927976296177703),(550,12618608822715979259926),(552,17044175241230),(553,48384350666774),(556,1116978479696125980),(558,106391228158818840012849184),(560,63779392602162),(561,58827227914266),(563,50029926801422),(575,517973337956999210),(578,12470404365078758055954),(579,10671177756),(592,203417369329699),(596,109416272889029816995930142),(597,517972786523054127),(598,11745304721),(628,118211795427475),(639,117657945587801),(643,1558296054712582170),(649,7895909108658951888924),(655,1558298803491717149),(656,1558298803491651613),(657,12987052816778052313120),(658,1288082821822521366),(662,12322888959833724805134),(666,96218408689806),(675,227),(686,112443752355270242096021554),(715,9150666051479267508390),(729,10551947481161817915423),(733,1288115257482666006),(742,1974377),(743,10551929453568162258970),(745,702640713217318928),(750,247614002861602096447494873094),(769,126454307012635),(773,75264635318065312367788238),(781,10552465377525772836886),(785,118207567044679),(794,14315123789751604543522),(797,15089887040847405711394),(798,1396179110161997862),(801,3547451),(803,132506721820832),(810,968361341193633816),(813,10469236763),(818,3514655),(819,968361891486376071),(823,98967925956720),(825,788217906391629963),(834,3547439),(841,3547447),(853,80273610948709),(856,3187015),(864,1040449725315375251),(869,3514703),(874,1035908187906162790),(880,3514711),(881,96768768434215),(883,11812462745),(885,3514715),(892,1080944184179867760),(898,12148015261),(899,3449191),(915,1116972981198831736),(921,3449203),(926,968370137823649937),(929,80273610948714),(932,132502963167313),(933,1482912),(935,8117414157133615882380),(939,932333094467477639),(943,86871888756769),(947,1049465169229701254),(948,11812462737),(967,936862535235395729),(980,9150287705671201398812),(1003,1630362445917470767),(1010,16174219370),(1012,819735405792378934),(1014,927840490828922958),(1021,3394610782210772688918),(1025,86871620321313),(1031,1080959577744998449),(1034,968361891486474387),(1036,1040445877024710791),(1042,8855364983771751915550),(1044,1288115257482665998),(1065,13651626560120932646962),(1131,1117019161626460249),(1132,1117024659184681049),(1133,1288079523354763286),(1136,103365838348433),(1144,8855473062466563088465),(1145,8855148803293056737310),(1146,136903627759817),(1155,3547423),(1157,1080949679992873053),(1163,1288079523354763278),(1166,1360145914559586318),(1167,12987016787981636993041),(1176,10551974489564368805902),(1177,136904768675993),(1178,968361891486441614),(1179,96218408771726),(1180,932341340871843994),(1182,1288047087694618646),(1183,3514721),(1184,16174620832),(1186,3449143),(1192,827042477460455760500823244872),(1194,100059182391339),(1199,1310877),(1208,11745468576),(1209,1117010367546597430),(1211,136905573982361),(1214,16174653600),(1219,16174776495),(1220,968370137890807943),(1235,711631969956159518),(1237,126451555524704),(1243,1310781),(1244,1035914786183626779),(1254,132502963200105),(1256,1035927975893524519),(1257,69823804979453883109982342),(1260,11585037213480861949983),(1263,13577312604388730871887),(1266,3416435),(1267,1360145914492403726),(1276,13208332681418425950255),(1278,10551749296938616569873),(1289,3416427),(1290,10551893412126692392977),(1300,936862535503962271),(1314,1288047087694618638),(1317,810742502202261534),(1320,132506990739625),(1321,1116976276981891161),(1322,12617752729),(1323,8053981290),(1326,1040449725517127830),(1338,1286297),(1339,62678672613407),(1343,118761685926023),(1355,136904701575337),(1356,98967590600800),(1366,12987016787981905813536),(1369,100949475365906288218857546),(1371,10551893412126692425745),(1372,96768768704678),(1375,1396179110094749718),(1378,10737918001),(1381,936862535503962257),(1386,103365905473693),(1387,118761685573767),(1388,702645114417979425),(1391,13208386729564038815782),(1397,16174522513),(1398,132506722107537),(1403,1666395640714444850),(1404,11745435808),(1405,972895731106177177),(1407,1286177),(1409,131955220938833),(1411,103915392925792),(1413,136353804386393),(1415,1630361895557636173),(1420,127008090284233),(1422,16174489745),(1423,12618009843414642122777),(1433,972895727415115923),(1439,16711876821),(1470,12148007069),(1472,136904768463029),(1488,12617900201),(1496,1396179110161997846),(1498,98967590600810),(1504,1035926881885814886),(1513,136905372786904),(1516,549957784193497929607120731413282958934050),(1519,12147990681),(1521,66498483964537087903039633),(1536,108203104088588605979025455),(1547,1974445),(1548,98967590600794),(1553,9150512885652569923662),(1554,136347495161883),(1556,103365704147089),(1558,11611136145),(1561,11342684305),(1571,103915124400218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2253604 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2b62036c0cd0f35 0x1ac00780c507aa 0xbd41778b06801f 0x7cc3b983af0ed2) (w 0x3c3c980c50f66 0x4442a8863480d7 0xc2c142828b0bc6 0x7941c44099842a)) (q (w 0xbbc3828a98814b 0x79400780a505ea 0x1ac401806b0082 0x3a020c04d001f) (w 0xca026c37904e2 0x146c3a7403382a2 0x5fc0c080d300be 0x70202fc113028e))) (q (q (w 0xc03481810122 0x44c019805f0452 0x844032809e8067 0x2c003800d0d56) (w 0x6ac019866f1496 0xbbc02081e5001e 0xde402682e9006e 0x292c0f58a988067)) (q (w 0x4a418a804187be 0xddc00781e50066 0x1340df8040809b 0xce0b98033001e) (w 0x106003800b02d1 0x60c26580210071 0xe6075888e8043 0xce0198aff0ebd)))) (q (q (q (w 0x1b541b28ac50731 0xdc00e822113a6 0x3413e86e6809b 0x1d5c026405f81e6) (w 0x61449a805500ee 0x31401a404d8776 0x17c02680b9000e 0xeec49a8055029a)) (q (w 0x93416d8620800f 0xddc4be80cb070e 0x20c0a680070456 0xcc3a5801d045a) (w 0x1e04f81e5001e 0x25c402f80c5034d 0x24d402a814d000e 0x3c019874b0776))) (q (q (w 0xc2c051400783ca 0x30b401b805f013e 0x1d2c00381a50cce 0x1540a6801d045a) (w 0xeec0c281e5126a 0x8a003c00f0066 0x4045f1400f899e 0x43427484c900ba)) (q (w 0x38c0154033828e 0x205404e87e9029a 0xae08581fd0cce 0x1aac04e81090fd1) (w 0x7f433388150216 0x61403b80a1006e 0x7f401581dd03c2 0xd631184348057))))) (q (q (q (q (w 0x3343ed81270535 0x2ed2026c03700da 0x1763a58315037e 0x7dc3bb81f50f36) (w 0x17e57f87bb03ca 0x196440851105ee 0x2ed202ec20300b9 0x80c4a0874b182e)) (q (w 0x17c160845b1166 0x2ed202ec05d0eee 0xe1430784230656 0x154080874280d3) (w 0xe14156806880ab 0x152034c2030712 0x24d457d83bb004e 0x1a445b84d510e2))) (q (q (w 0x9e02e84cf0406 0x24f43a180030f75 0x132453f811f028e 0x1994185846108e6) (w 0x25dc2f4809f04ee 0x7441d805f09de 0xa4a001c0270fb6 0x30c31a867b03da)) (q (w 0x1ec022836d033e 0x4dc098841f0732 0xc2c2928a45030e 0x17653a87ba80ab) (w 0x17c44d880100aa 0x9c3ed801d1076 0x85c3218693120e 0xe04f8003116e)))) (q (q (q (w 0x11f43fd851100b9 0x4ec02f8881013e 0x7441d800310e2 0xcea001c0270fb6) (w 0x5b4349807700de 0x53c4594027842e 0x1d241dc40558592 0x24c43ed405d8582)) (q (w 0x1ae08c81b280d3 0x295c02ec35100b9 0x1e6c00e883b00be 0x22cc17588b30006) (w 0xde4470877708b6 0x5bc16085110f76 0x1a2036c88100be 0x7441d80770166))) (q (q (w 0x2b52034c0030f36 0x2e845da87db05c2 0x7141bc83c300fa 0x52c03282f70f76) (w 0x226c400885f0892 0x22dc270888100be 0x1e6c27187e51166 0x1be03684cf0006)) (q (w 0x7456b87670c21 0xb4c1e180dc80f7 0x9dc332806900f6 0x138c45b806f0046) (w 0x1e6c03684cf09fe 0x151c07740698006 0x1a400e802309ce 0x5c4102845c80db)))))) (q (q (q (q (q (w 0xc2c19d810f018a 0x1f6c04f88f50c7a 0x17c0a78a57084e 0x90c2fc80030f36) (w 0x1bcc440883b1156 0xdc10b869303a2 0x1b600e806d00d2 0x1e3c3bb845b14ad)) (q (w 0x110c3ed8b1f0746 0x9dc160806b0dc2 0x20ec02f889b1002 0x7443885f90f36) (w 0x1ae001806d09fe 0xc02f84ff00a9 0x1dda02ac06b10be 0x68406d403b8076))) (q (q (w 0xea027c1ff009e 0x1eec032844b036e 0x3e43ed822b009e 0xc3cd801d1102) (w 0xdc02f806b10be 0xf9c459403b80d2 0x17c0b78aad099e 0x1ac0e886f310be)) (q (w 0x13c2888486809f 0x3e43ed803b176a 0xc3cd801d1102 0xdc02f806b10be) (w 0x2ab452b403b80d2 0x17e45be87bb0a22 0x3e43ed81d10de6 0xc3cd801d1102)))) (q (q (q (w 0xdc02f806b10be 0x37c614406d80d2 0x2ed43bb82f1040a 0x13c221844b1166) (w 0x1bcc2888065155a 0x220407c87db03a2 0x217c001879b003a 0x1a401b805f00d6)) (q (w 0x57401a404f80da 0x1d0c044844b0682 0x1eec01584250eee 0x1f6c036803b009e) (w 0x15413b80f90d96 0x17c035885f1102 0xdc001879b003a 0xc2c056402b80d2))) (q (q (w 0x1f6c09380110332 0x17c44d8801018a 0x138c00e883b06a2 0xc3cd802b116e) (w 0x5ba008c8810f76 0x138c02f88810a22 0x1e6c008802b116e 0x5c16c40038006)) (q (w 0x12c0da4011802a 0x103c054402b8092 0x1b841e780170086 0x114c15f816d02de) (w 0x21ec1b8887904ee 0x71200bc0e90fe6 0x3641e782a30d62 0x9dc0b782c10dc2))))) (q (q (q (q (w 0x92c0618678806b 0x1260cc88788077 0x45c046819508a1 0xcec1a7824b0cee) (w 0x85c349830b1762 0x13e1b4824e8097 0x31a02ac13b157d 0xdfc0dc81330272)) (q (w 0x22b202fc035025a 0xaa2032c85d0592 0x1a613489e50162 0x382035c4550581) (w 0x11dc1f981430aea 0x2acc224855f0902 0x4fc1d581a9089a 0x1c1c13b86e10d96))) (q (q (w 0x119a036c54504a6 0x20cc14e805f01da 0x279425082770dd6 0x12202fc47d04d2) (w 0x17c09d85cf025a 0x19944f283430942 0xfc23e827704d2 0x360068040807f)) (q (w 0x22c445b8449086d 0x10643288871176 0x1f844328a150ef9 0x17e13b83310cca) (w 0x1f8443280870869 0xb0419886cb096e 0x229a02fc27700be 0x41c418406f86b2)))) (q (q (q (w 0x1ee41a87e70f56 0x1f617b842d0a0d 0xaba03dc07b1065 0x3c0f44083899e) (w 0xc440ce8686801f 0x2361f78aca810f 0xcc24684a700a1 0xce10384c91632)) (q (w 0xb0448386cb0105 0x146225821704ee 0x20e2a6854f13bd 0x167a048c35f0675) (w 0x1f204ec289054a 0x1f613b86eb0a22 0x2ed460c82790fd9 0x9b4109803a8147))) (q (q (w 0x23846198c468077 0xdc46d85bb0ee2 0x1994209861b017a 0xbc01b40a584ee) (w 0x37418c836e8153 0x67c168807d0d46 0x854141829f005e 0x107c1cc8077006e)) (q (w 0x66423380630b66 0x64031c2770cca 0xcc010407d829e 0x1eb41b4809b0412) (w 0x41c1cc84ef1266 0x215c3f580670f1a 0xef403e885510b2 0x47c09d812703d2))))))) (q (q (q (q (q (q (w 0x8604f81c3014a 0x6443f980150095 0x186c19d8c2500ce 0x70c0b682bf07c2) (w 0x94c4a282770cca 0x33413540338616 0xdbc111834b17b2 0x219442c8857020e)) (q (w 0x30c351867700c6 0xa7c022819f022e 0x119c20f8399042a 0x1ccc4a2855b0332) (w 0x4dc098830b04a6 0x17ac14b820e808b 0x1c5407083b709b6 0x2dc08e81650d7e))) (q (q (w 0x1dc425680370126 0x215402c852300a2 0x221c3f9887b10f2 0x4ec09b81e9008a) (w 0x1bcc2ad801d0066 0x8404f81d10e8a 0xfa447080368043 0x1ec23380b706f2)) (q (w 0x7414e882d1062 0x14c3c140218042 0xcea019c8050f4a 0xc2c5d881910076) (w 0x150c02981748077 0xc2c23385e700b2 0x1dc52e8473003a 0x94c399811f0156)))) (q (q (q (w 0x1dc13b86651052 0x4ec0f4811f0156 0xa3c05a40458042 0x1240b7850b008a) (w 0x3dc33281cf1052 0xf0413b80090d82 0x297426781c303a6 0x7a405580770046)) (q (w 0x26010811f0276 0x133c21f81610091 0x5a022c023077e 0x7a415f804909aa) (w 0xafc03b8c25008a 0x26004802102da 0x13bc03b891700b1 0x4ec0f480230156))) (q (q (w 0x7540dc404b823e 0xec0b28883057a 0x133c02a801517a6 0xfc00b80490fe6) (w 0x10c02281e90686 0x12c0b682bf00ee 0x84215855b003a 0x251413b866503a2)) (q (w 0x2600482530e66 0x156c00e803f1061 0x8400d80230856 0x2952004c009003a) (w 0x2404f4015822a 0xe001888e8013 0x3200bc0530cb5 0xb9417482e10376))))) (q (q (q (q (w 0x70c006c1e50712 0x8dc04c40218012 0x94c39982c3123a 0xe0201dc2170d0a) (w 0xfe16b82bb031a 0xec11b83210bc5 0x594380803f123a 0x33c02a82410476)) (q (w 0x251439986850c86 0x85c0be81c70322 0x156c185829b04a6 0x74116813b03ca) (w 0x260048007003e 0x260048021006d 0xa1406187010391 0x7c41b0819102ca))) (q (q (w 0x1ccc185839906b6 0x84c10b864304a6 0x71c0ec40218482 0x79401f80210536) (w 0x5f410b86430d0a 0x251402a830b0276 0x8b4003801f04a6 0x2404f4021803a)) (q (w 0xcec11c81968013 0x85c3218253128a 0x8412180548077 0x74003801f045a) (w 0xdbc06186a88043 0x23c04580e7060a 0xf844ec82570542 0xa7413f847f0356)))) (q (q (q (w 0x20e43f3807b1062 0x85c321828d0386 0x7412989450042 0x274410040218012) (w 0xc2c06689d9007f 0x251434286430042 0x2400e8253042e 0xe02010c003051a)) (q (w 0x27a021c33d05ae 0xe1a010c0370042 0x1e241048bdf01ba 0x1dac01880790396) (w 0x1dc009837911c2 0x9fc1f0837f0de6 0xbc0e181d100f6 0x20f43f388350042))) (q (q (w 0xc600e829d1062 0x179c2f184970909 0x660cc8018808b 0x1841048af91781) (w 0x1e6408387b917be 0x12e44b87fd10fe 0x15741b780470089 0xc8c351873b0da6)) (q (w 0x178c0cf80010aa2 0x151414f82150522 0x1ccc1cc830b083e 0x9dc33285cf04a6) (w 0x615f81370262 0x27a023caf90fd9 0xafc093804b0002 0xc00480310032)))))) (q (q (q (q (q (w 0x2ea000c021005e 0x40f2822d0032 0x137c0354001803a 0x90c04883ec8033) (w 0x1c00f813b038e 0x26e402987988043 0x59436b80450a8a 0x4ec09b81270066)) (q (w 0xc2c00485b90386 0xc60c88199030e 0xc401386e30675 0xbac12989450e66) (w 0x9e00080030616 0x1dc1688283050d 0x9c06a8665039e 0x9e00082eb0616))) (q (q (w 0x1772018c01d0539 0x124420583d3096e 0x6d416c8adf0582 0x8e422180af08fe) (w 0xb4416980d70506 0x2adc03b801307d2 0x1c1c01882bf039e 0x1dac13b82530cca)) (q (w 0x9c41c88350652 0xbac0018009003a 0x5c02c40138002 0x4c04f4017803a) (w 0xe341b489868027 0x73c03b82d10506 0x9e17582770cca 0x2c7417e814f0f81)))) (q (q (q (w 0xbb411c833915d6 0x94c0b6894500ee 0x9c0c38199002e 0x2bac00e807a802f) (w 0x4e0008013002e 0x3341858199007d 0x94c4a2828d003a 0x5e00482170d0a)) (q (w 0x20b2013c037013e 0xc405b81db010a 0xdc146847f0b4a 0x7400480271072) (w 0xc601380308067 0x39c18d8087039d 0x118c12b82bf0cca 0x1f9c019803104ee))) (q (q (w 0xc0098037004e 0x124009c001003a 0x1dcc16b8270804f 0x95c4fe833d06d2) (w 0x25401b86650d0a 0xc0178277042e 0x223400e88330386 0x4e01380090026)) (q (w 0x79400082eb0075 0x8b4003801f0276 0xda000c01d0026 0xc2c0018001002e) (w 0x600e8013045a 0x60008a770025 0x8402183690719 0xdc4a28685051a))))) (q (q (q (q (w 0xc0178253042e 0x223400e822d03ca 0x600480130002 0x24fc0b78103001d) (w 0x26dc1ad400984ee 0x6f44fc400f8616 0x12a42a282430027 0x284c12987070fb2)) (q (w 0xa343e187d504d2 0x29c4af80f4802f 0xcf405f83ec803f 0x7c04f4021851a) (w 0x9e0c280a6803f 0x2ccc0ee40319272 0xe1402781dc8067 0xee185833b023e))) (q (q (w 0xc401b800f0005 0x27c00f82170c86 0xb402d8028803f 0x4f41c3402d9272) (w 0xd5403b82d703be 0xa3410b868513ce 0x12ac28083668063 0xfe10b8643060a)) (q (w 0x8940c581af03ad 0x2a5c00a87888087 0x147c4b984d70f56 0x8c0f4847d006a) (w 0x20cc41a842b0036 0x9dc375855b003a 0x2741c982a0802b 0x284c1fe803f0086)))) (q (q (q (w 0x8f412286850c86 0xc410b8269036a 0x1f9c41a832908fe 0x255404f801d1072) (w 0x20c4001802d006e 0x7c00e80010f92 0x6c00a88308037 0x5604f801f003a)) (q (w 0x56c17b873d1605 0x7e05085348037 0x191c07e8b810709 0x18ea018c9410b0a) (w 0x277c07085ed0b52 0x8fc58785e30932 0xb2455685730032 0x1f743f0830b134e))) (q (q (w 0x1f543e187cd0fb2 0x7443948277127e 0x284c12987330e0e 0x64173403f84d2) (w 0x15142b9850f0a1a 0x216442a886110ca 0x10e129870710ba 0x1b5439381a30ca9)) (q (w 0x55c01940458792 0x107416484cf008a 0x1be2019c001007e 0xfc20e8033000a) (w 0x9c33940338002 0x6c0218033008b 0x190c259800f006e 0x4001803f042e)))))))) (q (q (q (q (q (q (w 0x214c03680648037 0xd0c020830b09aa 0x7400d81e900d2 0x5412987330006) (w 0x134c008825c8037 0x11cc30581e902ce 0x2c3c2f185e70bd2 0x2ab44d384cf025e)) (q (w 0x1f643ee830b0592 0x1b2c3ea87c30f9a 0x94c3998277127e 0x872008c2691426) (w 0x101405384550056 0x133c04082c102de 0x179c2f484730c16 0xec2a282470bc6))) (q (q (w 0x21643f588610616 0x1ccc10b869310ba 0xae000801104a6 0x25c421083a30145) (w 0x133c2118b3f0786 0x1be2019c2c90892 0x26240198005008a 0x190c015800f006e)) (q (w 0xc00d8011042e 0x214a002c001002a 0xae12987330616 0xb5c03b852d01a1) (w 0x29c0c2838903be 0x126426981351762 0xb242248083155a 0x1a4c13b893f0d96)))) (q (q (q (w 0x1a40e88729042e 0x140f4802b027e 0x7400d85f90022 0x94c38380030002) (w 0x4c3eb4005802a 0x26ac01b8439051a 0x22243fb802f111a 0x94c3838003003a)) (q (w 0xfa009c2691426 0x1400940118022 0x4e3588950800b 0x1b2c3e8841702c6) (w 0x165a00dc7d504ee 0xdc11c856b01ca 0x1a4c2a3800f0076 0x2ae2015c2170c86))) (q (q (w 0x21840aa82d712e2 0x1dc49b81de8067 0xe8c5818033086a 0x15ac2b7801f0ae2) (w 0x3c01d80370472 0x9dc36585470006 0x1ca410b86430d26 0x257c0a4401f83a2)) (q (w 0x1400a8001003e 0xdc1758388800b 0x85c321800f0067 0x11a002c0050006) (w 0x22401c403b8e96 0xe601b880f0ee6 0x1f4a002c005013d 0x89a01fc00100e6))))) (q (q (q (q (w 0x1bac41883f70a42 0x1f24416883304ee 0x5400280030002 0x117403a4005803a) (w 0x7a426b8096802b 0x133c01188d68083 0x269c2b982e68087 0x133c0f480230fb2)) (q (w 0x247c0a984990a2a 0x1d9447987a302f6 0x1f54215820d0412 0x94c3838277127e) (w 0x6600087dd0032 0x98c0f481050fb1 0x1e0407883510312 0x1f742a387e10032))) (q (q (w 0x23200cc0010616 0xc9c290804d0886 0x83410587a301ea 0x43e882770dd6) (w 0x17a44d385e2808b 0x1ccc011860f0fb2 0x1e8c104803d04a6 0x23cc48f8327099e)) (q (w 0x743e880450eca 0x9dc49f830b0fba 0x1400087d30032 0xfbc51480368033) (w 0x63c2908443019a 0x1bac52987a9064e 0x23c4193403d84ee 0x178c2a2887f0f72)))) (q (q (q (w 0x1ccc011860f0bd2 0xf4185804104a6 0x9dc49f8015099e 0x7fc10282030006) (w 0xd5200ac0050032 0xdc407828d00ae 0x22243fb87b3005e 0x6410281ff002a)) (q (w 0x52200ac0050006 0x400a80050412 0x135c270801a8033 0x442ad80190f02) (w 0xbdc3e687dd0592 0x400a87d3104a 0x50446c40118006 0x7fc10187a91846))) (q (q (w 0x81458182c10006 0x6600a80050022 0x7fc3d6832710a9 0x1400882051606) (w 0xeb42894023802a 0x182a020c4cf0f62 0x7a42f385e908e6 0x21fc0af854515ee)) (q (w 0xc2c02083470f22 0x1ccc13b893f0d96 0x10616084cf04a6 0x58c0af84e10025) (w 0x1b2c3d8877f07ee 0xb0417b8277127e 0x20c020855b0282 0x1ca400181ff0406)))))) (q (q (q (q (q (w 0x441028b0303a2 0x8c00c8015000a 0x2c0c17b81ff1216 0x540028011040a) (w 0xbc01c88568027 0x5400882050026 0x18f2008c09f000a 0x2ae411c8adf0bfa)) (q (w 0xc2c01b85e305d6 0x1a4c3ec8017134e 0x94c3998707042e 0x27c0008c1707ca) (w 0x35a009c0110006 0x5600e82eb0166 0xdc06680210c05 0x3ec2e98443002a))) (q (q (w 0x24fc342803d01fe 0x80c0018277042e 0x1400981ff040a 0x4e04f8011029e) (w 0x300423f82d71399 0x1f4200cc28d067a 0x1d943d1844b064e 0x1f34002820d0412)) (q (w 0x2bb2010c0010026 0xee422187650ae2 0x3c41a8841b0682 0x53c1f280210f02) (w 0x43e68011182e 0xd2c0cd40218026 0xa2401281e30a2a 0xd8446b87a90932)))) (q (q (q (w 0xda403882c10732 0x17644c385a50886 0x9943b3863d14a2 0xbac55c81cd0472) (w 0x7fc0018001003a 0x85c3218693182e 0x24fc1ca82691426 0x440a7830b04ee)) (q (w 0x140108203040a 0x6b43dc40238026 0xdc06683250032 0x1a140ff80030046) (w 0xe541298707042e 0x53c1858277127e 0x8410182050022 0x1eb2009c013000a))) (q (q (w 0x1dfc3b184590682 0x4e009809e8033 0x53c07885cd0771 0xf94104878106a2) (w 0x440008005182e 0xf941fa80088043 0x6c0a240098002 0x1d94225841b00be)) (q (w 0x1f3413b893f0ab6 0x1e04078805c8037 0x148c00d82fb041a 0x9dc49f80090f9a) (w 0x53c0098003000a 0x1e8c0088c1707ca 0x2c2a004c0010042 0xd43d8401b8086))))) (q (q (q (q (w 0x33419281e9035a 0x206400a803713a6 0x1bc0b782c10886 0xc00e842b0036) (w 0x7443a285470ab6 0x80c0ff814f0616 0x4c004809f000a 0x294c18040138022)) (q (w 0x4c00c83950a22 0x80c0a78277127e 0x2400281ff040a 0x26008803f0022) (w 0xda008c971006d 0xa401b40138076 0x660168036802b 0xda006c00d006d))) (q (q (w 0x5c04f401b95f2 0x400487db001a 0x4e0f28012802f 0x2e0f2874b0015) (w 0x1fc03b802703bd 0x27c00980690892 0x2a400380110066 0x5c00c82770d96)) (q (w 0x1e00e800903ca 0x27c10b8643001d 0x7940018007001f 0x3400440078012) (w 0x27c019802a801b 0x1c006800303ca 0x5400f40138012 0x3404f80110016)))) (q (q (w 0x1c00980310036 0xa003c00903ca 0x240f28007001e 0x20f40a788408007) (w 0xc9c0b7845b09c6 0x20c4288801d045a 0x1dac0ff87ab1066 0x141018789040a)) (w 0xc00087c9045a 0x3a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h29 h31 h55 h59 h92 h95 h96 h97 h112 h125 h126
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u93 := (R u29 Z1447 29)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have good : Claims4 f s2253604 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4007 u117 117),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z808,Z1882,Z3091⟩,⟨⟨Z306,(R (R Z4128 u109 109) u117 117),Z306,Z306⟩,(R u82 Z1012 82),Z2080,Z3540⟩,⟨(R u65 Z450 65),(R u29 Z1236 29),Z2294,Z3774⟩,⟨(R Z614 u92 92),(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2671,Z3919⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1944 98),(R (R u126 Z3229 126) u128 128)⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,(R u18 Z1083 18),(R u98 Z2145 98),Z3596⟩,⟨Z513,(R u18 Z1303 18),(R u63 Z2388 63),Z3813⟩,⟨Z646,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3938⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4048,(R u1 Z201 1),(R u1 Z201 1)⟩,Z934,(R (R Z2010 u111 111) u119 119),Z3337⟩,⟨Z374,(R (R Z1151 u31 31) u55 55),Z2200,Z3661⟩,⟨Z534,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2460,Z3849⟩,⟨Z723,Z1790,(R Z2880 u55 55),Z3959⟩⟩,⟨⟨⟨Z244,Z4110,Z244,Z244⟩,Z965,Z2041,Z3463⟩,⟨Z406,(R u96 Z1210 96),Z2241,Z3722⟩,⟨Z558,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1828 98),(R (R Z2933 u59 59) u61 61),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4011 u121 121),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z815 96),(R u34 Z1910 34),Z3111⟩,⟨⟨Z310,(R Z4133 u112 112),Z310,Z310⟩,(R u29 Z1032 29),Z2094,Z3572⟩,⟨Z460,(R u29 Z1247 29),(R Z2302 u61 61),Z3789⟩,⟨Z622,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2680,Z3923⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4032,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z903 82),Z1955,(R u63 Z3270 63)⟩,⟨⟨Z341,Z4150,Z341,Z341⟩,(R u82 Z1103 82),(R u98 Z2154 98),Z3603⟩,⟨Z519,(R u82 Z1323 82),(R u63 Z2396 63),Z3826⟩,⟨(R (R Z670 u93 93) u109 109),Z1754,Z2757,Z3943⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4091,(R u1 Z211 1),(R u1 Z211 1)⟩,Z938,Z2019,Z3385⟩,⟨Z382,Z1158,(R (R Z2219 u111 111) u123 123),Z3684⟩,⟨Z543,Z1397,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3861⟩,⟨Z729,(R Z1795 u97 97),(R Z2884 u55 55),Z3964⟩⟩,⟨⟨⟨Z275,(R Z4115 u112 112),Z275,Z275⟩,Z970,Z2053,Z3488⟩,⟨(R u1 Z421 1),(R u96 Z1216 96),Z2253,Z3735⟩,⟨Z564,Z1500,(R (R Z2641 u119 119) u123 123),Z3900⟩,⟨Z779,(R u98 Z1838 98),Z2965,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4017,(R u1 Z89 1),(R u1 Z89 1)⟩,Z830,(R u34 Z1918 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z318,(R Z4137 u112 112),Z318,Z318⟩,(R u29 Z1043 29),Z2117,Z3578⟩,⟨Z492,Z1259,Z2333,Z3794⟩,⟨(R u29 Z630 29),(R u34 (R u1 Z1669 1) 34),Z2691,(R Z3930 u109 109)⟩⟩,⟨⟨⟨Z159,(R Z4040 u109 109),Z159,Z159⟩,(R u82 Z910 82),(R Z1979 u55 55),Z3319⟩,⟨⟨Z345,Z4156,Z345,Z345⟩,(R u82 Z1115 82),Z2166,Z3633⟩,⟨Z524,Z1341,(R u63 Z2402 63),Z3835⟩,⟨Z694,Z1766,(R u126 Z2794 126),(R Z3951 u109 109)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4099,(R u65 Z225 65),(R u65 Z225 65)⟩,Z950,Z2026,Z3427⟩,⟨Z389,(R (R Z1179 u95 95) u119 119),Z2224,Z3697⟩,⟨Z547,Z1404,(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨(R Z749 u31 31),(R u34 Z1801 34),Z2904,(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4119 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z981 18),(R Z2063 u112 112),Z3495⟩,⟨(R u65 Z434 65),(R u96 Z1223 96),Z2265,Z3756⟩,⟨Z575,(R u96 Z1538 96),Z2647,(R Z3908 u109 109)⟩,⟨Z786,Z1854,(R Z2991 u62 62),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4024 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨Z328,Z4142,Z328,Z328⟩,(R (R Z1074 u93 93) u117 117),(R u34 Z2128 34),Z3591⟩,⟨(R Z507 u66 66),Z1288,(R u126 Z2374 126),Z3806⟩,⟨(R u29 Z634 29),(R u98 Z1736 98),Z2706,Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4044,(R Z190 u66 66),(R Z190 u66 66)⟩,Z917,Z1991,Z3327⟩,⟨⟨Z349,(R Z4162 u121 121),Z349,Z349⟩,Z1129,(R Z2191 u59 59),Z3641⟩,⟨Z530,(R (R Z1366 u31 31) u59 59),Z2456,Z3841⟩,⟨Z719,Z1777,Z2859,Z3955⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4106,(R u65 Z233 65),(R u65 Z233 65)⟩,Z961,Z2030,Z3456⟩,⟨Z401,Z1185,Z2233,Z3716⟩,⟨Z554,(R Z1420 u32 32),(R u98 (R u82 Z2587 82) 98),Z3883⟩,⟨Z761,(R u34 Z1812 34),(R (R Z2910 u119 119) u128 128),Z3975⟩⟩,⟨⟨⟨Z302,(R (R Z4124 u109 109) u112 112),Z302,Z302⟩,(R u82 Z999 82),Z2070,Z3505⟩,⟨(R u65 Z443 65),Z1227,(R Z2275 u112 112),Z3763⟩,⟨Z590,(R u126 (R u96 Z1542 96) 126),Z2655,Z3914⟩,⟨Z795,Z1867,Z3071,(R Z4000 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4008 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u96 Z809 96),(R (R (R Z1903 u97 97) u109 109) u117 117),(R Z3092 u59 59)⟩,⟨⟨Z307,(R Z4129 u109 109),Z307,Z307⟩,Z1023,Z2083,Z3542⟩,⟨(R u65 Z452 65),Z1239,(R Z2297 u61 61),Z3784⟩,⟨(R Z616 u92 92),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2673,Z3920⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4029 u117 117),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z891 18),(R u98 Z1948 98),(R u63 Z3235 63)⟩,⟨⟨Z335,(R Z4147 u121 121),Z335,Z335⟩,(R u18 Z1087 18),(R u98 Z2148 98),Z3598⟩,⟨Z515,(R u18 Z1306 18),(R u63 Z2390 63),Z3816⟩,⟨(R (R Z667 u93 93) u109 109),Z1746,(R (R Z2726 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4081,(R u1 Z205 1),(R u1 Z205 1)⟩,Z935,Z2011,Z3339⟩,⟨Z377,(R (R Z1153 u31 31) u55 55),Z2205,Z3670⟩,⟨Z539,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2488,Z3854⟩,⟨Z724,Z1791,(R Z2881 u55 55),Z3961⟩⟩,⟨⟨⟨Z249,(R Z4111 u121 121),Z249,Z249⟩,Z966,Z2043,Z3464⟩,⟨(R u1 Z411 1),Z1212,Z2242,Z3724⟩,⟨Z559,(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R Z2619 u55 55) u59 59),Z3896⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1829 98),(R (R Z2934 u59 59) u61 61),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4012 u121 121),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u96 Z817 96),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z314,(R Z4134 u112 112),Z314,Z314⟩,(R u29 Z1037 29),(R (R Z2112 u97 97) u109 109),Z3574⟩,⟨Z472,(R u29 Z1248 29),Z2329,Z3791⟩,⟨(R u29 Z624 29),(R u34 (R u1 Z1663 1) 34),Z2681,Z3926⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4036,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z906 82),Z1958,(R u63 Z3272 63)⟩,⟨⟨Z342,(R Z4153 u117 117),Z342,Z342⟩,(R u82 Z1107 82),(R u98 Z2157 98),Z3613⟩,⟨Z520,(R u82 Z1332 82),(R u63 Z2398 63),Z3829⟩,⟨Z671,Z1763,(R Z2778 u62 62),Z3944⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4093 u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,Z940,Z2020,Z3390⟩,⟨Z385,Z1161,(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨Z544,Z1398,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨Z735,(R Z1796 u97 97),Z2897,Z3967⟩⟩,⟨⟨⟨Z276,Z4116,Z276,Z276⟩,(R u18 Z971 18),Z2056,Z3489⟩,⟨(R u1 Z423 1),(R u96 Z1217 96),Z2257,Z3739⟩,⟨Z565,(R u29 Z1506 29),(R (R Z2642 u119 119) u123 123),Z3901⟩,⟨Z781,(R u98 Z1839 98),Z2968,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4020,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z320,(R (R Z4138 u112 112) u121 121),Z320,Z320⟩,Z1046,(R u34 Z2119 34),Z3579⟩,⟨Z497,Z1264,Z2342,Z3799⟩,⟨Z631,(R u34 Z1719 34),Z2696,(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z172,(R Z4041 u112 112),Z172,Z172⟩,(R u82 Z912 82),(R Z1982 u55 55),Z3321⟩,⟨⟨Z346,(R Z4158 u117 117),Z346,Z346⟩,(R u82 Z1119 82),Z2170,Z3635⟩,⟨Z525,Z1349,Z2446,Z3837⟩,⟨Z695,Z1768,Z2795,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4103,(R u65 Z227 65),(R u65 Z227 65)⟩,Z951,Z2027,Z3437⟩,⟨Z391,(R (R Z1180 u95 95) u119 119),Z2228,Z3703⟩,⟨Z548,Z1410,(R u98 (R u82 Z2577 82) 98),Z3880⟩,⟨(R Z750 u31 31),(R u34 Z1802 34),(R (R Z2906 u119 119) u128 128),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4120,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z983 18),Z2064,Z3496⟩,⟨(R u65 Z437 65),Z1224,Z2269,Z3758⟩,⟨Z584,(R u126 (R u96 Z1539 96) 126),Z2652,(R Z3909 u112 112)⟩,⟨Z788,Z1855,(R u126 Z3003 126),(R Z3997 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4025 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1938 98),(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨Z330,(R Z4143 u117 117),Z330,Z330⟩,Z1076,(R u34 Z2132 34),Z3593⟩,⟨(R Z509 u66 66),(R u18 Z1293 18),(R u126 Z2375 126),Z3808⟩,⟨(R u29 Z637 29),(R u98 Z1739 98),Z2707,(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4045 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z922,(R (R Z2005 u111 111) u119 119),Z3328⟩,⟨⟨Z352,Z4163,Z352,Z352⟩,Z1130,(R Z2193 u59 59),Z3642⟩,⟨Z531,(R (R Z1367 u31 31) u59 59),Z2457,Z3842⟩,⟨Z720,Z1778,Z2871,(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4107,(R u65 Z237 65),(R u65 Z237 65)⟩,Z962,Z2031,Z3458⟩,⟨Z402,Z1186,Z2235,Z3718⟩,⟨Z555,(R u29 Z1453 29),Z2594,Z3884⟩,⟨(R Z771 u95 95),(R u34 Z1813 34),(R Z2911 u128 128),(R Z3976 u117 117)⟩⟩,⟨⟨⟨Z303,(R Z4125 u109 109),Z303,Z303⟩,(R u82 Z1000 82),Z2074,Z3524⟩,⟨(R u65 Z446 65),(R u96 Z1228 96),Z2281,Z3764⟩,⟨Z598,(R u126 Z1545 126),Z2656,(R Z3915 u121 121)⟩,⟨Z804,Z1868,Z3085,Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4009,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z811 96),Z1905,(R Z3094 u59 59)⟩,⟨⟨Z308,(R (R Z4130 u109 109) u121 121),Z308,Z308⟩,(R u29 Z1025 29),Z2086,Z3543⟩,⟨Z455,(R u29 Z1242 29),(R Z2299 u61 61),Z3786⟩,⟨Z618,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2678,Z3921⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4030,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1949 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z336,(R Z4148 u121 121),Z336,Z336⟩,(R u18 Z1089 18),(R u98 Z2151 98),Z3601⟩,⟨Z517,(R u82 Z1319 82),(R u63 Z2392 63),Z3817⟩,⟨(R (R Z668 u93 93) u109 109),Z1751,Z2753,Z3941⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4083 u109 109),(R u1 Z206 1),(R u1 Z206 1)⟩,Z936,Z2013,Z3341⟩,⟨Z378,(R (R Z1154 u31 31) u55 55),Z2211,Z3680⟩,⟨Z541,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2499,Z3858⟩,⟨Z725,Z1792,(R Z2882 u55 55),Z3962⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,Z967,Z2044,Z3465⟩,⟨(R u1 Z417 1),(R u96 Z1213 96),Z2247,Z3725⟩,⟨Z560,(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R Z2620 u55 55) u59 59),Z3897⟩,⟨Z777,(R u98 Z1836 98),(R (R Z2935 u59 59) u61 61),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z820 96),(R u34 Z1912 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z315,(R Z4135 u112 112),Z315,Z315⟩,(R u29 Z1038 29),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3575⟩,⟨Z486,Z1251,Z2330,Z3792⟩,⟨(R u29 Z626 29),(R u34 (R u1 Z1666 1) 34),Z2682,Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4038,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z907 82),Z1962,Z3317⟩,⟨⟨Z343,Z4154,Z343,Z343⟩,(R u82 Z1113 82),(R u98 Z2158 98),Z3620⟩,⟨Z521,(R u82 Z1334 82),(R u63 Z2399 63),Z3830⟩,⟨Z681,Z1764,(R Z2779 u62 62),Z3949⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4095,(R u1 Z213 1),(R u1 Z213 1)⟩,Z941,Z2021,Z3397⟩,⟨Z387,Z1167,(R (R Z2222 u111 111) u123 123),Z3688⟩,⟨Z545,Z1402,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R Z747 u31 31),Z1799,Z2898,Z3969⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,(R u18 Z972 18),(R Z2058 u112 112),Z3491⟩,⟨(R u1 Z424 1),Z1218,Z2258,Z3741⟩,⟨Z568,(R u29 Z1508 29),(R (R Z2645 u119 119) u123 123),Z3906⟩,⟨Z782,(R u98 Z1841 98),Z2969,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨Z322,(R Z4139 u112 112),Z322,Z322⟩,Z1052,(R u34 Z2122 34),Z3585⟩,⟨Z498,(R (R Z1286 u93 93) u121 121),Z2344,Z3800⟩,⟨(R u29 Z632 29),(R u34 (R Z1729 u2 2) 34),Z2697,Z3932⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u82 Z914 82),(R Z1983 u55 55),Z3323⟩,⟨⟨Z347,(R (R Z4159 u117 117) u121 121),Z347,Z347⟩,(R u82 Z1120 82),Z2174,Z3637⟩,⟨Z528,(R (R Z1363 u31 31) u59 59),Z2448,Z3839⟩,⟨Z703,Z1769,(R u126 Z2799 126),Z3953⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4104 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,Z952,Z2028,Z3439⟩,⟨Z399,(R (R Z1181 u95 95) u119 119),Z2229,Z3704⟩,⟨Z550,Z1414,(R u98 (R u82 Z2583 82) 98),Z3881⟩,⟨Z751,(R u34 Z1810 34),(R (R Z2907 u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4121 u121 121),(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z985 18),Z2065,Z3498⟩,⟨(R u65 Z440 65),(R u96 Z1225 96),(R Z2270 u112 112),Z3760⟩,⟨Z587,(R u96 Z1540 96),Z2653,Z3912⟩,⟨Z790,Z1860,(R u126 Z3004 126),(R Z3998 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4026,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1942 98),(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨Z331,(R Z4144 u117 117),Z331,Z331⟩,(R u18 Z1077 18),(R u34 Z2134 34),Z3594⟩,⟨(R Z510 u66 66),(R u18 Z1297 18),(R (R Z2377 u109 109) u112 112),Z3809⟩,⟨(R u29 Z638 29),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3936⟩⟩,⟨⟨⟨Z194,Z4046,Z194,Z194⟩,Z924,(R (R Z2008 u111 111) u119 119),Z3333⟩,⟨⟨Z353,(R Z4165 u121 121),Z353,Z353⟩,Z1135,(R Z2195 u59 59),Z3644⟩,⟨Z532,Z1381,Z2458,Z3847⟩,⟨Z721,Z1780,Z2872,Z3957⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4108,(R u65 Z238 65),(R u65 Z238 65)⟩,Z963,Z2034,Z3460⟩,⟨Z403,Z1189,Z2236,Z3719⟩,⟨Z556,(R u29 Z1455 29),Z2597,Z3885⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1826 98),Z2920,Z3977⟩⟩,⟨⟨⟨Z304,(R Z4126 u109 109),Z304,Z304⟩,(R u82 Z1008 82),Z2076,Z3538⟩,⟨(R u65 Z447 65),Z1231,Z2283,Z3765⟩,⟨Z604,(R u126 Z1546 126),Z2665,Z3916⟩,⟨Z805,Z1872,Z3086,Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4010,(R u65 Z26 65),(R u65 Z26 65)⟩,Z814,(R u34 Z1906 34),(R Z3096 u59 59)⟩,⟨⟨Z309,(R Z4131 u109 109),Z309,Z309⟩,Z1027,Z2088,Z3560⟩,⟨Z459,Z1245,(R Z2300 u61 61),Z3787⟩,⟨(R u29 Z621 29),(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2679,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u121 121),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z902 82),(R u98 Z1950 98),(R u63 Z3269 63)⟩,⟨⟨Z340,Z4149,Z340,Z340⟩,(R u18 Z1094 18),(R u98 Z2152 98),Z3602⟩,⟨Z518,(R u82 Z1322 82),(R u63 Z2394 63),Z3823⟩,⟨(R (R Z669 u93 93) u109 109),Z1752,Z2756,Z3942⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4085 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,Z937,Z2016,Z3375⟩,⟨Z379,(R (R Z1155 u31 31) u55 55),(R (R Z2217 u111 111) u123 123),Z3682⟩,⟨Z542,(R (R Z1393 u95 95) u123 123),Z2511,Z3860⟩,⟨Z726,(R Z1794 u97 97),(R Z2883 u55 55),Z3963⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4114 u109 109),(R Z272 u2 2),(R Z272 u2 2)⟩,Z969,Z2047,Z3467⟩,⟨(R u1 Z420 1),Z1214,Z2252,Z3733⟩,⟨Z562,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2630,Z3899⟩,⟨Z778,(R u98 Z1837 98),(R (R Z2938 u59 59) u61 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4014,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z825 u112 112),(R u34 Z1916 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨Z317,(R (R Z4136 u112 112) u117 117),Z317,Z317⟩,Z1039,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3577⟩,⟨Z491,(R u29 Z1254 29),Z2331,Z3793⟩,⟨(R u29 Z628 29),(R u34 (R u1 Z1668 1) 34),Z2690,Z3929⟩⟩,⟨⟨⟨Z146,Z4039,Z146,Z146⟩,(R u82 Z909 82),Z1965,Z3318⟩,⟨⟨Z344,(R Z4155 u121 121),Z344,Z344⟩,(R u82 Z1114 82),(R u98 Z2161 98),Z3632⟩,⟨Z522,(R Z1337 u92 92),(R u63 Z2401 63),Z3831⟩,⟨Z693,Z1765,(R u126 Z2793 126),Z3950⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4097 u121 121),(R u65 Z221 65),(R u65 Z221 65)⟩,Z948,Z2025,Z3422⟩,⟨Z388,(R (R Z1177 u95 95) u119 119),Z2223,Z3690⟩,⟨Z546,Z1403,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R Z748 u31 31),(R u34 Z1800 34),Z2901,Z3970⟩⟩,⟨⟨⟨Z293,Z4118,Z293,Z293⟩,(R u18 Z974 18),(R Z2059 u112 112),Z3493⟩,⟨(R u1 Z426 1),(R u96 Z1222 96),Z2259,Z3745⟩,⟨Z573,(R (R Z1526 u32 32) u62 62),(R (R Z2646 u119 119) u123 123),Z3907⟩,⟨Z784,Z1852,(R Z2990 u62 62),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4023,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z323,Z4141,Z323,Z323⟩,(R (R Z1071 u93 93) u117 117),(R u34 Z2125 34),Z3587⟩,⟨Z504,(R (R Z1287 u93 93) u121 121),(R Z2354 u62 62),Z3803⟩,⟨Z633,(R u98 Z1735 98),Z2699,Z3933⟩⟩,⟨⟨⟨Z184,Z4043,Z184,Z184⟩,(R u82 (R Z916 u66 66) 82),(R Z1984 u55 55),Z3325⟩,⟨⟨Z348,(R Z4160 u117 117),Z348,Z348⟩,(R u82 Z1121 82),Z2179,Z3639⟩,⟨Z529,(R (R Z1364 u31 31) u59 59),Z2449,Z3840⟩,⟨Z718,Z1770,(R Z2802 u117 117),Z3954⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4105 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,Z960,Z2029,Z3452⟩,⟨Z400,Z1182,Z2230,Z3706⟩,⟨Z551,(R Z1415 u32 32),(R u98 (R u82 Z2586 82) 98),Z3882⟩,⟨Z755,(R u34 Z1811 34),(R (R Z2909 u119 119) u128 128),Z3974⟩⟩,⟨⟨⟨Z300,Z4122,Z300,Z300⟩,(R u82 Z997 82),Z2067,Z3500⟩,⟨(R u65 Z441 65),(R u96 Z1226 96),(R Z2271 u112 112),Z3762⟩,⟨Z588,(R u126 (R u96 Z1541 96) 126),Z2654,(R Z3913 u117 117)⟩,⟨Z792,Z1866,(R Z3015 u121 121),(R Z3999 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4027,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1943 98),(R u126 Z3221 126)⟩,⟨⟨Z333,Z4145,Z333,Z333⟩,(R u18 Z1081 18),(R u34 Z2135 34),Z3595⟩,⟨Z512,(R u18 Z1299 18),(R u63 Z2385 63),Z3810⟩,⟨Z645,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),(R Z3937 u121 121)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4047 u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,Z926,(R (R Z2009 u111 111) u119 119),Z3335⟩,⟨Z363,Z1141,(R Z2196 u59 59),Z3651⟩,⟨Z533,(R (R Z1388 u92 92) u95 95),Z2459,Z3848⟩,⟨Z722,Z1789,Z2877,(R Z3958 u121 121)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4109 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,Z964,Z2040,Z3462⟩,⟨Z405,Z1192,Z2240,Z3721⟩,⟨Z557,(R u29 Z1464 29),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1827 98),Z2932,(R Z3978 u121 121)⟩⟩,⟨⟨⟨Z305,(R Z4127 u109 109),Z305,Z305⟩,(R u82 Z1009 82),Z2077,Z3539⟩,⟨(R u65 Z449 65),Z1235,Z2285,Z3773⟩,⟨(R Z612 u92 92),(R u96 Z1646 96),Z2670,Z3918⟩,⟨(R u96 Z806 96),Z1875,Z3089,Z4006⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
