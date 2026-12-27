import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155655) (lf 35738222026781) (lf 8657969217) (lf 13825065027)) (node (lf 10256632912558071889926) (lf 1810635) (lf 3342667) (lf 10256632912558071889926)) (node (lf 1859747) (lf 14832853149) (lf 100065222246416) (lf 1859747)) (node (lf 32439284441139) (lf 139104127639725) (lf 12482723875) (lf 32439284441139))) (node (node (lf 1138699) (lf 1532087) (lf 3211543) (lf 138552290541646)) (node (lf 32437673615371) (lf 936862535504150670) (lf 3359079) (lf 32437673615371)) (node (lf 6715398561535624495238) (lf 133606435250403) (lf 12482723864) (lf 6715398561535624495238)) (node (lf 4094074931) (lf 64329148555315) (lf 16912449571) (lf 4094074931))) (node (node (lf 43432789811215) (lf 12953460897) (lf 3162407) (lf 138553901154406)) (node (lf 18144022454295) (lf 16174948497) (lf 3359091) (lf 18144022454295)) (node (lf 129204361715851) (lf 1908841) (lf 102265050841116) (lf 129204361715851)) (node (lf 1515577) (lf 66528306159669) (lf 105565330604086) (lf 1515577))) (node (node (lf 97317584773263) (lf 7047028807) (lf 3359035) (lf 97317584773263)) (node (lf 35736342732825) (lf 12765570287955625001034) (lf 3375485) (lf 35736342732825)) (node (lf 11745452199) (lf 130307900137643) (lf 102265185058846) (lf 11745452199)) (node (lf 33539064487963) (lf 14020102025498824900668) (lf 126456320278586) (lf 33539064487963)))) (node (node (node (lf 1335431) (lf 68723570860061) (lf 3227907) (lf 15704342595)) (node (lf 12282224791) (lf 1712269) (lf 3277139) (lf 12282224791)) (node (lf 1482915) (lf 16980353181) (lf 119856431841296) (lf 1482915)) (node (lf 63225878470707) (lf 1974385) (lf 13825761358) (lf 63225878470707))) (node (node (lf 2885902347) (lf 1499295) (lf 3359007) (lf 131956025983066)) (node (lf 120407194837147) (lf 1712209) (lf 3391851) (lf 120407194837147)) (node (lf 7046897705) (lf 827491) (lf 14630469656) (lf 7046897705)) (node (lf 12685058227) (lf 1666395641519685682) (lf 12886327360) (lf 12685058227))) (node (node (lf 113809185431687) (lf 811075) (lf 3162411) (lf 133057014022256)) (node (lf 10551960966121102950414) (lf 16309248211) (lf 3539315) (lf 10551960966121102950414)) (node (lf 3288703019) (lf 66527500754985) (lf 119857237147676) (lf 3288703019)) (node (lf 35737953558553) (lf 112434528969722038816768052) (lf 12214640694) (lf 35737953558553))) (node (node (lf 3422740499) (lf 12175328513094792527882) (lf 3375425) (lf 3422740499)) (node (lf 10805829777) (lf 120960977617098) (lf 3539325) (lf 10805829777)) (node (lf 35737416605713) (lf 129207784521898) (lf 119857371365406) (lf 35737416605713)) (node (lf 1414163272303001642) (lf 139104597410012) (lf 12483231802) (lf 1414163272303001642)))) (node (node (node (lf 1006706695) (lf 139101174472891) (lf 3326211) (lf 16912449603)) (node (lf 1269787) (lf 1695823) (lf 3490139) (lf 1269787)) (node (lf 56628540153895) (lf 1810641) (lf 133050571571216) (lf 56628540153895)) (node (lf 133602945179827) (lf 13577380161132188794928) (lf 15704342563) (lf 133602945179827))) (node (node (lf 11476787339) (lf 35738222010417) (lf 3490079) (lf 16107044965)) (node (lf 120409073901723) (lf 1712335) (lf 3178861) (lf 120409073901723)) (node (lf 15637815465) (lf 1892455) (lf 16107044888) (lf 15637815465)) (node (lf 31339772796967) (lf 133605898215603) (lf 1425509) (lf 31339772796967))) (node (node (lf 113811198697611) (lf 56630151012359) (lf 3211569) (lf 138554706460786)) (node (lf 1318945) (lf 133055538421906) (lf 3375481) (lf 1318945)) (node (lf 7315365933) (lf 15638249640) (lf 131951865233436) (lf 7315365933)) (node (lf 66524816023605) (lf 16913440948) (lf 133053121708086) (lf 66524816023605))) (node (node (lf 14161240211) (lf 15772377291) (lf 3506497) (lf 14161240211)) (node (lf 12953329809) (lf 68725718605909) (lf 3441023) (lf 12953329809)) (node (lf 62126769446929) (lf 68726792478765) (lf 131951999451166) (lf 62126769446929)) (node (lf 12685107371) (lf 1139544861982818492) (lf 119859653066816) (lf 12685107371)))) (node (node (node (lf 13355786375) (lf 1581243) (lf 3514795) (lf 128656685744206)) (node (lf 32437539397643) (lf 100948774286038799349235726) (lf 3514795) (lf 32437539397643)) (node (lf 127005338443943) (lf 1859683) (lf 10603446296) (lf 127005338443943)) (node (lf 133602945163411) (lf 132506990739632) (lf 16241279011) (lf 133602945163411))) (node (node (lf 13624500363) (lf 11806492703664302850080) (lf 3227941) (lf 128658296356966)) (node (lf 1286173) (lf 132505178595473) (lf 3441009) (lf 1286173)) (node (lf 10994520700901422022666) (lf 127558852821190) (lf 86871887822876) (lf 10994520700901422022666)) (node (lf 1396146674501828630) (lf 133605831098546) (lf 16241770610) (lf 1396146674501828630))) (node (node (lf 113811198828687) (lf 127007486173319) (lf 3359031) (lf 113811198828687)) (node (lf 18144022437905) (lf 1728711) (lf 3473785) (lf 18144022437905)) (node (lf 15906349229) (lf 1630362445917470794) (lf 10603487262) (lf 15906349229)) (node (lf 94298575369917379513745432) (lf 1693423836756508728) (lf 12482797626) (lf 94298575369917379513745432))) (node (node (lf 17044108140551) (lf 120410416439435) (lf 3195205) (lf 17044108140551)) (node (lf 811043) (lf 1810651) (lf 9663873040) (lf 811043)) (node (lf 132503030849681) (lf 13429788193594314358828) (lf 1425443) (lf 132503030849681)) (node (lf 12550758555) (lf 8658067569) (lf 131954281152576) (lf 12550758555))))) (node (node (node (node (lf 548875) (lf 68723839311931) (lf 3162371) (lf 14630469699)) (node (lf 10671546515) (lf 1941707) (lf 3359055) (lf 10671546515)) (node (lf 368681) (lf 139103053766813) (lf 102264245534736) (lf 368681)) (node (lf 63225610018867) (lf 15906726061) (lf 12483584058) (lf 63225610018867))) (node (node (lf 1812062219) (lf 1532079) (lf 3375385) (lf 14630559834)) (node (lf 50029859659787) (lf 114363102478478) (lf 3424615) (lf 50029859659787)) (node (lf 8486322021408760414342) (lf 128658297348258) (lf 12885426200) (lf 8486322021408760414342)) (node (lf 4094107701) (lf 64329148424243) (lf 16912769148) (lf 4094107701))) (node (node (lf 43432789794827) (lf 581699) (lf 3211559) (lf 133056611369066)) (node (lf 17044242358287) (lf 1728595) (lf 3391859) (lf 17044242358287)) (node (lf 129205167022219) (lf 66528037642343) (lf 105563585773596) (lf 129205167022219)) (node (lf 35737953558581) (lf 68727329415253) (lf 12214362166) (lf 35737953558581))) (node (node (lf 7674566190327676371080) (lf 7047094345) (lf 3391803) (lf 7674566190327676371080)) (node (lf 35736342732817) (lf 12765570287955625000986) (lf 3391869) (lf 35736342732817)) (node (lf 11745452175) (lf 129758144512202) (lf 105563719991326) (lf 11745452175)) (node (lf 33539064422427) (lf 14020102025498824769596) (lf 128655343566906) (lf 33539064422427)))) (node (node (node (lf 1335435) (lf 68723839311925) (lf 3260675) (lf 16107044931)) (node (lf 12282159239) (lf 1941725) (lf 3342675) (lf 12282159239)) (node (lf 1482925) (lf 6376087631) (lf 126453501706256) (lf 1482925)) (node (lf 63225610002451) (lf 62129722695729) (lf 14630469667) (lf 63225610002451))) (node (node (lf 5033517067) (lf 1433759) (lf 3408159) (lf 133055537627226)) (node (lf 120407060603027) (lf 62127843434569) (lf 3441003) (lf 120407060603027)) (node (lf 11879653543) (lf 860261) (lf 827416) (lf 11879653543)) (node (lf 16443154611) (lf 1666395090623021106) (lf 1425475) (lf 16443154611))) (node (node (lf 113810124972175) (lf 1459221260487163970) (lf 3244331) (lf 16107110512)) (node (lf 88521357615247) (lf 14698569875) (lf 3309941) (lf 88521357615247)) (node (lf 4094009387) (lf 66528037642313) (lf 10469810204) (lf 4094009387)) (node (lf 66524816023607) (lf 112434676557187076642734132) (lf 126456051843126) (lf 66524816023607))) (node (node (lf 5570224147) (lf 14698537163) (lf 3408193) (lf 5570224147)) (node (lf 12953329823) (lf 120960977617050) (lf 3359103) (lf 12953329823)) (node (lf 62126769446957) (lf 1941613) (lf 10604027934) (lf 62126769446957)) (node (lf 1414163272303001626) (lf 139104597409980) (lf 138550948364346) (lf 1414163272303001626)))) (node (node (node (lf 1543626759) (lf 139100906021021) (lf 3350935) (lf 119860592590926)) (node (lf 32437673631771) (lf 44535523139655) (lf 3539291) (lf 32437673631771)) (node (lf 56628540137479) (lf 1810593) (lf 9664659472) (lf 56628540137479)) (node (lf 133603213615283) (lf 13577380161131920359472) (lf 15704809578) (lf 133603213615283))) (node (node (lf 13624270987) (lf 11806492703664571351088) (lf 3522847) (lf 16241279077)) (node (lf 120409073868947) (lf 16174948559) (lf 3244397) (lf 120409073868947)) (node (lf 1400875) (lf 1612345848116297798) (lf 16241279000) (lf 1400875)) (node (lf 31339772796951) (lf 134156727894226) (lf 15436464230) (lf 31339772796951))) (node (node (lf 96217938911367) (lf 12027628456416746422278) (lf 3162419) (lf 16912449656)) (node (lf 18144022470681) (lf 6241820755) (lf 3408249) (lf 18144022470681)) (node (lf 12684992683) (lf 16108036264) (lf 133051376877596) (lf 12684992683)) (node (lf 66524816023593) (lf 1693423836756607080) (lf 12214796342) (lf 66524816023593))) (node (node (lf 14161436819) (lf 14698504331) (lf 3522881) (lf 14161436819)) (node (lf 319523) (lf 68725718605853) (lf 3473791) (lf 319523)) (node (lf 11216124826914660876304) (lf 68727060930605) (lf 133051511095326) (lf 11216124826914660876304)) (node (lf 103916399648939) (lf 1056863) (lf 12885729344) (lf 103916399648939)))) (node (node (node (lf 11208351879) (lf 1581239) (lf 3547567) (lf 131955220676686)) (node (lf 50031738724379) (lf 12322848423588720623630) (lf 3162467) (lf 50031738724379)) (node (lf 127005875364007) (lf 63229100089443) (lf 286744) (lf 127005875364007)) (node (lf 133603213598867) (lf 132506990543024) (lf 16241680498) (lf 133603213598867))) (node (node (lf 1171471) (lf 96718788228420168508112928) (lf 3260709) (lf 131956831289446)) (node (lf 103914654638235) (lf 1974481) (lf 3457393) (lf 103914654638235)) (node (lf 10994736873683535806474) (lf 127558852821158) (lf 10469269532) (lf 10994736873683535806474)) (node (lf 1396146674501730326) (lf 2007157) (lf 1425528) (lf 1396146674501730326))) (node (node (lf 6420178585566483398790) (lf 15503777927) (lf 3424567) (lf 6420178585566483398790)) (node (lf 35736342749209) (lf 1728663) (lf 3539321) (lf 35736342749209)) (node (lf 11879702699) (lf 1630362445917470762) (lf 10940039198) (lf 11879702699)) (node (lf 105565532881064) (lf 13872528070710125199416) (lf 113262180548666) (lf 105565532881064))) (node (node (lf 30238650343447) (lf 129206509461643) (lf 3293509) (lf 30238650343447)) (node (lf 1368227) (lf 16980353243) (lf 85771570872336) (lf 1368227)) (node (lf 132504104607889) (lf 139104396091627) (lf 1425571) (lf 132504104607889)) (node (lf 1548349) (lf 8658067521) (lf 133053792796736) (lf 1548349))))) (node (node (node (node (lf 9518817198302440800262) (lf 68723570860085) (lf 3187075) (lf 827459)) (node (lf 12282159251) (lf 1810641) (lf 3457359) (lf 12282159251)) (node (lf 10773348927599370633250) (lf 2072797) (lf 105562780467216) (lf 10773348927599370633250)) (node (lf 63225878454323) (lf 16980517101) (lf 12885426211) (lf 63225878454323))) (node (node (lf 2885804043) (lf 1532063) (lf 3424537) (lf 126458467762266)) (node (lf 50031738740763) (lf 114363102445710) (lf 3457383) (lf 50031738740763)) (node (lf 3825541159) (lf 133056343859362) (lf 548888) (lf 3825541159)) (node (lf 7852204085) (lf 1666395641519816786) (lf 12215238710) (lf 7852204085))) (node (node (lf 43432789794823) (lf 614467) (lf 3309863) (lf 15704457322)) (node (lf 10551960966121102983190) (lf 63228026200147) (lf 3424627) (lf 10551960966121102983190)) (node (lf 6862972516324592599178) (lf 62129454243913) (lf 10469531676) (lf 6862972516324592599178)) (node (lf 66524279136309) (lf 68727597867093) (lf 113261912113206) (lf 66524279136309))) (node (node (lf 7674638256168252850316) (lf 1663051) (lf 3522875) (lf 7674638256168252850316)) (node (lf 35736342700049) (lf 12765570287955624935450) (lf 3416479) (lf 35736342700049)) (node (lf 792729753094504590) (lf 129758144512170) (lf 10603749406) (lf 792729753094504590)) (node (lf 32439015923739) (lf 14020102025498287898684) (lf 131953878499386) (lf 32439015923739)))) (node (node (node (lf 1335443) (lf 68723839311917) (lf 3285391) (lf 16241279043)) (node (lf 10330428900450345598996) (lf 1810573) (lf 3359067) (lf 10330428900450345598996)) (node (lf 98967590600866) (lf 6376087583) (lf 128652524994576) (lf 98967590600866)) (node (lf 63225878437907) (lf 13577380161132188991568) (lf 14631067738) (lf 63225878437907))) (node (node (lf 9597722763) (lf 864793395251757214) (lf 3440927) (lf 14630715482)) (node (lf 120407194820755) (lf 62127843434513) (lf 3457387) (lf 120407194820755)) (node (lf 15637749927) (lf 893029) (lf 15435874328) (lf 15637749927)) (node (lf 16443220149) (lf 134706483716307) (lf 13825851470) (lf 16443220149))) (node (node (lf 113811198713999) (lf 1630279) (lf 3309867) (lf 138554572243056)) (node (lf 10805829787) (lf 16309182611) (lf 3342709) (lf 10805829787)) (node (lf 4094042157) (lf 66528037642281) (lf 126454307012636) (lf 4094042157)) (node (lf 66524279136281) (lf 139104664576181) (lf 128655075131446) (lf 66524279136281))) (node (node (lf 3422773267) (lf 15772278987) (lf 3440961) (lf 3422773267)) (node (lf 10805813393) (lf 120960977551514) (lf 3383707) (lf 10805813393)) (node (lf 35737416572945) (lf 68727060930667) (lf 126454441230366) (lf 35737416572945)) (node (lf 1414163272302936090) (lf 139104597278908) (lf 12885450816) (lf 1414163272302936090)))) (node (node (node (lf 2617434119) (lf 139101174472861) (lf 3449251) (lf 13825253454)) (node (lf 50029859676187) (lf 52232104534087) (lf 3342685) (lf 50029859676187)) (node (lf 10846928731713944436742) (lf 1712289) (lf 138548129792016) (lf 10846928731713944436742)) (node (lf 133602810945683) (lf 132506789224625) (lf 16107044899) (lf 133602810945683))) (node (node (lf 11476885643) (lf 11806492703664571351072) (lf 3178789) (lf 983141)) (node (lf 120409073868939) (lf 16174948559) (lf 3285391) (lf 120409073868939)) (node (lf 58827831877675) (lf 1612345848116297766) (lf 983064) (lf 58827831877675)) (node (lf 30239992635415) (lf 134156727894194) (lf 15704899690) (lf 30239992635415))) (node (node (lf 113810124955783) (lf 15503843527) (lf 3277107) (lf 113810124955783)) (node (lf 18144022470673) (lf 7852433491) (lf 3424633) (lf 18144022470673)) (node (lf 15906218155) (lf 1925227) (lf 10469965852) (lf 15906218155)) (node (lf 66524816023577) (lf 13872528070710125199416) (lf 138550679928886) (lf 66524816023577))) (node (node (lf 1237015) (lf 15772246155) (lf 3547567) (lf 1237015)) (node (lf 352291) (lf 68725718556701) (lf 3506559) (lf 352291)) (node (lf 132503030849705) (lf 13429734148749317144620) (lf 10604183582) (lf 132503030849705)) (node (lf 103916399648923) (lf 25636634718) (lf 126456722931776) (lf 103916399648923)))) (node (node (node (lf 13355835527) (lf 1581231) (lf 3383707) (lf 133054732320846)) (node (lf 32437673615379) (lf 12322848423038629232654) (lf 3309923) (lf 32437673615379)) (node (lf 127005338427527) (lf 106993846205060452603936802) (lf 1425432) (lf 127005338427527)) (node (lf 6863008549520194945170) (lf 132506722107568) (lf 983075) (lf 6863008549520194945170))) (node (node (lf 17043571204107) (lf 12953559217) (lf 3309861) (lf 133056342933606)) (node (lf 8117414157133615939724) (lf 1712273) (lf 3482023) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 127558852591782) (lf 11678220316) (lf 129204361732267)) (node (lf 12282388631) (lf 68727597867123) (lf 16912859260) (lf 12282388631))) (node (node (lf 26940249612303) (lf 126457663250566) (lf 3522871) (lf 26940249612303)) (node (lf 35736342749201) (lf 14094483606) (lf 3187075) (lf 35736342749201)) (node (lf 97318524477583) (lf 1630362445917274154) (lf 11678236702) (lf 97318524477583)) (node (lf 1531963) (lf 2072701) (lf 119859250413626) (lf 1531963))) (node (node (lf 30238650327059) (lf 129207314768011) (lf 3342661) (lf 30238650327059)) (node (lf 1400995) (lf 14832853149) (lf 86871082516496) (lf 1400995)) (node (lf 7084346957107568115856) (lf 16175177963) (lf 12214255651) (lf 7084346957107568115856)) (node (lf 35738222026805) (lf 8658034801) (lf 12885884992) (lf 35738222026805))))) (node (node (node (node (lf 1204359) (lf 68723570860077) (lf 3195139) (lf 15435874371)) (node (lf 10671546503) (lf 1941713) (lf 3490127) (lf 10671546503)) (node (lf 1384611) (lf 1810589) (lf 9664225296) (lf 1384611)) (node (lf 32439284424723) (lf 139104396091565) (lf 12886237248) (lf 32439284424723))) (node (node (lf 5033287691) (lf 1499311) (lf 3244315) (lf 128657491050586)) (node (lf 85232590957988797898440714) (lf 113813011087502) (lf 3359083) (lf 85232590957988797898440714)) (node (lf 3825606697) (lf 133056612294818) (lf 13825064984) (lf 3825606697)) (node (lf 7852236853) (lf 1666395641519816754) (lf 12483674170) (lf 7852236853))) (node (node (lf 9961593089371192508422) (lf 680003) (lf 3326247) (lf 138554169589866)) (node (lf 10551960966121102983182) (lf 12470512450370236071954) (lf 3506547) (lf 10551960966121102983182)) (node (lf 8633913990596238000266) (lf 66527500755017) (lf 113260167282716) (lf 8633913990596238000266)) (node (lf 35737953558569) (lf 68727597867061) (lf 119858981978166) (lf 35737953558569))) (node (node (lf 1812111379) (lf 58829979639883) (lf 3350935) (lf 1812111379)) (node (lf 10805829789) (lf 12765570287405265141786) (lf 3441021) (lf 10805829789)) (node (lf 1450033) (lf 129758144315562) (lf 113260301500446) (lf 1450033)) (node (lf 11584825526706189451290) (lf 139104664527037) (lf 133053390143546) (lf 11584825526706189451290)))) (node (node (node (lf 89070240874630) (lf 68723839311901) (lf 3293443) (lf 983107)) (node (lf 10330428900450345598984) (lf 1062970472298791052) (lf 3391835) (lf 10330428900450345598984)) (node (lf 1368103) (lf 6375989279) (lf 131951059927056) (lf 1368103)) (node (lf 92487031319405306755432466) (lf 13577380161132188991536) (lf 15436374118) (lf 92487031319405306755432466))) (node (node (lf 10403045515) (lf 1581121) (lf 3473695) (lf 138553095848026)) (node (lf 120407194820747) (lf 62127843385361) (lf 3539307) (lf 120407194820747)) (node (lf 11879653513) (lf 958565) (lf 15704342552) (lf 11879653513)) (node (lf 1499191) (lf 134706483585203) (lf 14631157850) (lf 1499191))) (node (node (lf 113810124955787) (lf 56630151028807) (lf 3326251) (lf 16241328242)) (node (lf 10805829775) (lf 133605361344659) (lf 3252619) (lf 10805829775)) (node (lf 7315267629) (lf 132506789404841) (lf 128653330300956) (lf 7315267629)) (node (lf 35737953542169) (lf 16443654324) (lf 131953610063926) (lf 35737953542169))) (node (node (lf 12013756563) (lf 13893197963) (lf 3473729) (lf 12013756563)) (node (lf 12953329821) (lf 1810525) (lf 3408255) (lf 12953329821)) (node (lf 62126769446953) (lf 62129722712109) (lf 128653464518686) (lf 62126769446953)) (node (lf 1414162721943142426) (lf 139104060407996) (lf 113262583201856) (lf 1414162721943142426)))) (node (node (node (lf 4765048839) (lf 7084401006900703232156) (lf 3482023) (lf 126457662455886)) (node (lf 32437539397651) (lf 12322848423588720623686) (lf 3318163) (lf 32437539397651)) (node (lf 10847144904496058220550) (lf 14765654176) (lf 10469212184) (lf 10847144904496058220550)) (node (lf 133603213631667) (lf 132506990739664) (lf 16107462768) (lf 133603213631667))) (node (node (lf 13624369291) (lf 11806492703664571285536) (lf 3195173) (lf 16912449637)) (node (lf 6862900449933387776138) (lf 14027448465) (lf 3375473) (lf 6862900449933387776138)) (node (lf 58827831861259) (lf 1612345848116068390) (lf 16912449560) (lf 58827831861259)) (node (lf 1396146674501828646) (lf 134156727763122) (lf 16107552880) (lf 1396146674501828646))) (node (node (lf 113811198697607) (lf 13893165191) (lf 3309875) (lf 113811198697607)) (node (lf 35736342749213) (lf 7852499029) (lf 3449251) (lf 35736342749213)) (node (lf 12685025453) (lf 59930564976683) (lf 138548935098396) (lf 12685025453)) (node (lf 66524279021593) (lf 1693423836756607032) (lf 105565599039546) (lf 66524279021593))) (node (node (lf 17044108140563) (lf 129207314800843) (lf 3178821) (lf 17044108140563)) (node (lf 417827) (lf 1567303803656110108) (lf 3539327) (lf 417827)) (node (lf 132504104607919) (lf 13429788191944845590572) (lf 138549069316126) (lf 132504104607919)) (node (lf 12550824107) (lf 8658067577) (lf 128655746220096) (lf 12550824107)))) (node (node (node (lf 11275411590) (lf 1581215) (lf 3244303) (lf 13825409102)) (node (lf 50029859659795) (lf 114363102478534) (lf 3342691) (lf 50029859659795)) (node (lf 127005875298439) (lf 106994141352965631956762658) (lf 12214255640) (lf 127005875298439)) (node (lf 3825639475) (lf 1990771) (lf 1335416) (lf 3825639475))) (node (node (lf 17043571204103) (lf 12953559201) (lf 3326245) (lf 15436021862)) (node (lf 1302559) (lf 16174948497) (lf 3539313) (lf 1302559)) (node (lf 129205167055019) (lf 127008761233574) (lf 100066027552796) (lf 129205167055019)) (node (lf 828762948696850582) (lf 66528306159701) (lf 102266795671606) (lf 828762948696850582))) (node (node (lf 44533509398537) (lf 5436416071) (lf 3211577) (lf 44533509398537)) (node (lf 18143888220177) (lf 1794139) (lf 3219847) (lf 18143888220177)) (node (lf 11879702671) (lf 1630361895557480490) (lf 100066161770526) (lf 11879702671)) (node (lf 33539064487979) (lf 14020102025498824900700) (lf 12483076154) (lf 33539064487979))) (node (node (lf 30238650327047) (lf 1712331) (lf 3211591) (lf 30238650327047)) (node (lf 1466531) (lf 16980353243) (lf 11678122000) (lf 1466531)) (node (lf 1466419) (lf 16980484331) (lf 12215148598) (lf 1466419)) (node (lf 35738222026797) (lf 8658034753) (lf 138551351017536) (lf 35738222026797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195627f81710b51 0x195e07980f90669 0x10a232cc4ed0941 0x196e234842989da) (w 0x13b4234465d818a 0x198605280c48cbf 0x11c2239c41b08e5 0x11c621882390832)) (q (w 0x11b426ac4d709a9 0x8e2332c3d50cc7 0xc8419c466782e2 0x19ae1a183d28cd3) (w 0x19b620e84eb07e9 0x1342337c4ed09d5 0x19ac19986718cb2 0x13b423046738686))) (q (q (w 0x11ec24b843c88c3 0x8e233ac24b020a 0x105c25246778cc6 0x19be33784d08cf3) (w 0x19f6335867b87ea 0xd4a33fc27705d1 0x9fc1524681825a 0x1a1620d84328d07)) (q (w 0xddc21c84cf0965 0x13d41fa4377820a 0xfd420d84f689eb 0x8042a844338866) (w 0x8d410085488d0f 0x157409f85608d13 0x1a3605280c68d17 0x3a347c683054d)))) (q (q (q (w 0xa920cdc0ff0336 0x13742294691856e 0x1a4e0e581b688a7 0x11a234ac2030465) (w 0xbec2ff469788c2 0x9fc18b46998be2 0x8742ae469b85da 0x12f4242469d843e)) (q (w 0x121a34fc4f3090b 0x105422d44878932 0x138c272846a882b 0x1a86276848c88b7) (w 0x3a231c4e508c5 0x1a84270458d8b1a 0x168e2d1800e8d47 0x3a2c3c587001d))) (q (q (w 0x104c23e45838b06 0x1a9e12a829e8d4b 0xbb2354c4f107e9 0x17ba355c2ff04d6) (w 0x13b422c46ad8562 0x1abe33183d688b3 0x3a358c17f03d5 0x1394271457f8afe)) (q (w 0x106620c84308d67 0x10ec0c7840d08a9 0x10c623b824a881b 0x104e0828413087d) (w 0xd9a21dc0590b51 0xc841b2443f827e 0x120e276848288ab 0x17f235ac4e5091d))))) (q (q (q (q (w 0x17f235bc3fb07ee 0x10ba35cc3fd0802 0xe141cd46bb890a 0x4641a7833c8d7b) (w 0x1b061ff85a88d7f 0xa9414f803300b5 0xc5c140829e80b7 0x1572362c2b10d87)) (q (w 0xba2363c5ad061e 0x8042ab46c984f2 0x197c27546cb8406 0x153232fc3f5046e) (w 0x179a366c5e10402 0x16f2367c5530402 0x18b2368c53d041e 0xcda369c575061a))) (q (q (w 0xc3c30f43378686 0x11c406446d58aea 0x1b5e2bd800e88e3 0x15ba2c4c589001d) (w 0x32236cc5730636 0x105c25d46db8866 0x54c0ac83668dbb 0x129e27684a68dbf)) (q (w 0x135c26246e189a2 0x1b8e27684c0898b 0x116c11a46e588d2 0x1b9e26883d888b7) (w 0x1acc26946e9883a 0x7aa375c3d507be 0x100a376c2350d2e 0x1421a86ef89ba)))) (q (q (q (w 0xefc1eb46f1820a 0x130e27284c28de7 0xf5a37ac6e309a1 0x1306260841d09a2) (w 0x100e20284030009 0x14d2202c3bd0751 0x7b237bc1c90396 0xfcc10182350d2e)) (q (w 0x16940e585a88df3 0x106e20d84648df7 0x1b9a192c1010649 0xd0c1ec44658686) (w 0x1bf61bd83648dcf 0x1bb220bc41708dd 0x12ea376c3f30402 0xe4411c8417882e))) (q (q (w 0x1c060fd83ec8dff 0xdec1f447038776 0x1bb60c486ec8e0b 0xeaa383c1cb0ac5) (w 0xbfc17447098312 0x1c3605982ea8e17 0xfa2256c4bd0959 0x7aa387c3ef035a)) (q (w 0x139425447118312 0x1c4e20d81e88953 0xf5a38ac36b072d 0xef431047178776) (w 0x15402c86d68e33 0x199e1f986668e37 0x16da108c21107d9 0xfcc373471d8caa)))))) (q (q (q (q (q (w 0x1c7e1b683e48dcf 0xbb403880af0b0d 0x7342fe40af85d2 0x1c8e11585a88e43) (w 0xe4212ec25d05b9 0x135c251472586da 0x1ca612a82a68e4f 0xba2395c2f905d9)) (q (w 0x8242a1472d85f2 0x16602c82a28e5f 0xc3c391c7230ac5 0xe6c09883508e63) (w 0x55c10b4131872e 0x1cce12b82dc86a3 0x1cd6398826b0bdd 0x1cd42f8830d0e45))) (q (q (w 0x14e02985a88e6b 0xea2398c7310d59 0x1cde1de83d70dea 0x158c39a80cd05d9) (w 0xa8418b85ef061e 0x17ba39cc7350e62 0x33c2b1830f053e 0x1cee39a8739062e)) (q (w 0x158c39a8053015d 0x1ce439d86ad061e 0x1cd421d82a680a7 0xc342b1830b0bde) (w 0xa14029c0530be2 0x10ee0258654815f 0x1cd42f780af053d 0xc2c17c85f0815f)))) (q (q (q (w 0xba2029c053015e 0x14c2f882d90e6a 0x16a2029c5f105f2 0xc342f7856300b2) (w 0x1cc439a80530616 0x17d418d85f680a7 0x1ab617c82ea815f 0x1cc6356803705d1)) (q (w 0xa8239ac4ad06b9 0xa7a39cc2b70096 0x13841f2473b856a 0xc2c2d7441d883a) (w 0x1437784768e7b 0x1cf42d644778496 0x6040c386f08ddf 0x187c185862c830f))) (q (q (w 0x41e083800e8e7b 0x171239fc30b0b59 0x7aa3a0c5c70616 0xbec1f647438836) (w 0x103620681048e8b 0xc5a3a3c4e50855 0x1d2e0788749857a 0x1d361fa866f07ad)) (q (w 0x5641f4474f877a 0xfec107823482b3 0xffc35782348ea3 0xd7c0f283aa8d5f) (w 0x107620e848c8ea7 0xdb41ac42e185c2 0x6600c801e891b 0xfd200fc747091d))))) (q (q (q (q (w 0x1d1e25e848f89e6 0xd041ce4755894a 0x8e41ec875782ce 0x254172475983aa) (w 0x24c062475b84ce 0x1d7e12a82dc8ebb 0x16e152801b00b5 0x1d8628e81d507b1)) (q (w 0xed23b1c37f06c5 0xdec2de4765832e 0x1d9e1fe83f70b6e 0xfd23b4c4330cc1) (w 0x84c29e476b89de 0x138c27284ee8427 0xf7c272c3f509c7 0x11f623e824a89df))) (q (q (w 0x3123b6c4e107c1 0x1d54199476f8866 0xf623aac5b70686 0x16dc1a183330ce2) (w 0x1d542d946718b66 0x16a410185a68eab 0x1dc62ae869d044a 0xe3425dc7470975)) (q (w 0xfd427183e48e8f 0x50e0a1819a89c7 0x13dc05282030e85 0x86c1fa855d0b52) (w 0x106c27b419b8452 0x1dce1fa81ef0e87 0x15723bac67d0b6d 0x11cc3a84777844a)))) (q (q (q (w 0x117623a845c8ef3 0x11d61fa81b909ee 0x169a3bdc2090a79 0xa7a0cdc1970336) (w 0x7aa00ec2a3003a 0x50c0a2477d8412 0x1a7421d41438062 0xe3c1fa830d0aba)) (q (w 0x13b425e84b709e6 0xd0c19984a1094a 0x50c1b483190b76 0x50e2d985b70af6) (w 0xeec18c86730b75 0x9340a183b70772 0xfe414f82a3003a 0x50e2de85b30b6e))) (q (q (w 0xab437d874b09fd 0x12dc268838d07b2 0x10ee1fa84eb09da 0x5fc2dd819b0686) (w 0x16f42d985b707f2 0xe0c0a185ad0616 0xdfc1be828b050e 0x16ea0cdc36b0506)) (q (w 0x66c1db83bb0cfa 0xdac0a185ad0616 0xfe41c182870506 0x16f41be85b30b6e) (w 0xba42d7414386fe 0x50e14582830286 0xecc1dc81ab07a1 0x50c1c1c3210337))))))) (q (q (q (q (q (q (w 0xb6414f414386fe 0x13ac0ea86e887a3 0x10ec10d83f50b52 0x75428e443b8a3a) (w 0x16a426887608943 0x16b4185843a8dd3 0xd0c16485af07a2 0xa2c14385b30b6e)) (q (w 0x1d9c0a1836b0506 0xcca21dc37d0b76 0x1a0419f46fb8686 0xb640a146818672) (w 0xdf421d83210d02 0x16940e6851c8287 0x7bc05287708877 0x9c4396476783d2))) (q (q (w 0x13fa3bfc5af0ee3 0xaa4156831701da 0x11ee23d824a8f03 0x1a742d484a10ce1) (w 0xfd2338c5b707fa 0x1cb42d74783861a 0x12f427986710f06 0xc641268333094a)) (q (w 0x9b41588363053e 0x16cc2db834307fa 0x1e0c33783d8894b 0xc641d944bd839a) (w 0x19ac19983bb09e7 0x13b426b84d10946 0xd0c1fe84eb09e2 0x16dc2dd83fd07ea)))) (q (q (q (w 0x1a94223466f8b66 0xf140eb81150496 0x128c33583d9066a 0x13c427684d709a2) (w 0x157425e878309d6 0xff42d885790b56 0x66c18c85bb0686 0x19ec1ec41d787ba)) (q (w 0x2242d281cd088f 0x93c12882dd03ae 0xff4185866f049a 0x16cc2db85bb0686) (w 0x12942d6851d0efe 0x512044c5bb0286 0xa3c15181f1005a 0x9b415883670dbe))) (q (q (w 0xc2c33d83d2805b 0xfbc1dd802d0b5a 0x50c2bd830507d2 0x16dc2dd834307fa) (w 0xb604485bd0b66 0x16ba0ebc2710e15 0x2242de81d7005a 0x22615d8130805b)) (q (w 0x169a016c02d0286 0x84e05280950426 0x169a0bdc17b09fd 0x5fc09981f70ece) (w 0xa3e24c849084a3 0xfd2248c7770b4d 0x1dd42d944998e86 0x25404d84908947))))) (q (q (q (q (w 0x129624c81ea8923 0x512275c30507d1 0x66a0f9c1f302a6 0x7cc14084ed87de) (w 0xc841dc83630072 0x15ec0a1802d08aa 0x13c602086da805b 0x1aba2bdc69f07e9)) (q (w 0x104063466f83aa 0x16ea34fc0950ce3 0x40419146a587fa 0x48607d81208647) (w 0x512193c101064d 0x3f40a3414581fa 0x48e07d8122828f 0x1c720cec0ff0339))) (q (q (w 0x13c38d470b845e 0x7ce07f81f28e37 0x19aa09dc0f50275 0x914134466b87fa) (w 0xf2e19783ca84d3 0x63a1e4c32f0791 0x3cc08a418f81ee 0xde61968378822b)) (q (w 0xb1a1bac32d06e9 0x3d409c42c7848e 0x3ce07981168273 0xc7a08bc24304a5) (w 0x3e418e425381f2 0xc7e1868660863b 0xc7a330c3fd0ce5 0x103c002467381b2)))) (q (q (q (w 0x10462088004881f 0x12203c4070009 0x102c00244098812 0x102e21a8104800b) (w 0x41221ac4370209 0x10f408244378872 0x92e23c824a820b 0x10921fac4f707e9)) (q (w 0x137424d442589ae 0x10f626e84408873 0x101a220c4dd0891 0x137c21a440789be) (w 0x92e26f824a886b 0x10da204c4cf0811 0x12d40024437899e 0x103e24b840e800b))) (q (q (w 0x113a224c49708f5 0x119c208444f88ce 0x3ee07d800e8823 0x3a084c109001d) (w 0x3f400741018202 0x3fe07f800e81fb 0x3a233c55b001d 0x166c00744798b1e)) (q (w 0x125e2cb800e88f7 0x3a24dc59f001d 0x24086400f8b26 0x2e005810c8013) (w 0x94a006c00d0219 0x92418e410d8492 0x436194810c84a7 0x1a52129c32904a5)))))) (q (q (q (q (q (w 0x1264128431d87f6 0xec427583650b7a 0x9460168143075e 0x7040e681bf0b49) (w 0x70619a83d9021e 0xd0c1d7c0890b6d 0x1aa439384d50382 0x16cc16d85bb0a3a)) (q (w 0xb40a183b50632 0x128c2dd41c184a2 0xeb41b1827f0262 0x70401681430776) (w 0x9b438d82a28383 0xc342d6855d0562 0x93414f42518616 0xb3412881c08763))) (q (q (w 0x1a941d741c1805a 0xb242d781430382 0x47c0ce41c1805a 0x96c0a2833f0216) (w 0x7de03980ff03ee 0x9041ea86770b51 0x47c1cd843b02ce 0xce419f86810682)) (q (w 0x16ec16682d901fa 0x3440fb83b50776 0xa0413f8039062e 0xc841b1802d08aa) (w 0x1b02016c1c10286 0x16dc1cd85bb0482 0xa0418b802d0d4a 0x50c190836304fe)))) (q (q (q (w 0x13ac2de402d8382 0xd0c1c6836b06da 0x1df208fc02d0b6a 0xc8c1d941438136) (w 0x8c41ea41c1805a 0x2c00480fe83ef 0xaec08f85b684a3 0x14f418383170552)) (q (w 0x1dac36e84630286 0x1ec3bb411f891e 0x16b21d7c1cd08ea 0x12662d7830b0d8a) (w 0x5fc0cb83af0b49 0x13ac1438316875f 0x169c08f85bd060a 0xb6428e8499075e))) (q (q (w 0x16f208fc17f0b5e 0x14f43a882350e02 0x157407580e70b52 0x169421d847500f6) (w 0xebe1fa847301a2 0x99413382a10b59 0x29406382e70076 0x133e1008234896b)) (q (w 0x39c2d4853d03aa 0x169c25a855d01d6 0xa3c23983af032e 0x5fc27a83f50832) (w 0x1c6c152419781a2 0xc342d683af8aba 0xc4c28e81970616 0x1cc08f82d9062a))))) (q (q (q (q (w 0xb42da8323076a 0x70416185b30b5e 0xa2c1cd411f8b76 0x16dc1c284ea832f) (w 0x16ec1fb83fd0b7a 0x13541e9411f823e 0x1cfc25141c189ce 0x8e226bc2bb0562)) (q (w 0x16a432a84dd83aa 0x11cc28e80eb01d2 0x19ac18684db0aba 0x16bc2d985b70946) (w 0xe1409844a381a2 0x135c18b84a309bf 0xb4191819b060a 0x16bc08f85bb0776))) (q (q (w 0xd1c1a486748947 0xc1c3bd83e289cf 0x19b423444f785de 0x12ee25d83908ab7) (w 0x15741eb830d0cf5 0x16ec11082250876 0x163e2d7811f0776 0x138433682d90931)) (q (w 0xc4c18285bd09ee 0x13de114855c8933 0xf5c21d82d9096a 0x13d426886b50832) (w 0x16ec161866d0ed6 0xb641d7443b81a2 0xc2c18685ad059a 0x169c24c83170876)))) (q (q (q (w 0x16bc2dd84d70b1e 0x128c1dd802d0b6a 0xe14044411f823e 0xfdc1fe85bd0b6e) (w 0x103c22b43af8b76 0x47e1d7811e8877 0x3ac2d4866f0a39 0x7ec0fa80bb016e)) (q (w 0x1bc2dd819b07de 0x3441d983bb0772 0x9cc141827f062e 0xbe419186ad05d2) (w 0x2ee04981ea816f 0xb2405b41f58402 0x16da05bc11f005a 0x31a08fc2bb0d4a))) (q (q (w 0x86c2d243af8d76 0x1266063855c88af 0x16dc24684ad091d 0x83420944a38b6a) (w 0xf9435182e4896b 0x135e10482f30136 0x13ca2c7c2f30eb5 0x13ce17383590586)) (q (w 0x1a022c9c6dd0721 0xd6412685978632 0x12dc24184a7052e 0xaa415e86550722) (w 0xbcc20e875a8907 0x10761ee853d0da2 0x19540ea82ad0dfd 0x16a4076851d09fe)))))))) (q (q (q (q (q (q (q (w 0xbcc271459b81a2 0x16a41ee853d0da2 0x167e2ad823889c7 0x3b428e865503aa) (w 0x3442dd85a909c6 0x19be18c83b889c7 0xaf433bc0ed062d 0x10742d4467b860e)) (q (w 0x169c11282190aba 0x107613380b909ae 0x1a740738483062d 0x15ec14d80410aba) (w 0xc1c3c0867b09fe 0x2dc133841d0a7a 0xb42da85b706da 0x120e15886a6883b))) (q (q (w 0x13842d4820f07c9 0xb942d386a10432 0x1246179849109ae 0x124429e80ef09c5) (w 0x120c1328281062e 0x2dc20e85ad0562 0xb42da85b706da 0x99c35385ac883b)) (q (w 0x198c1ec448384ca 0x59c1a0823909c7 0xe722bdc39b072e 0x10641a0867302f6) (w 0x5ee03d84f5097a 0x169a25ec2410735 0x86c10c85a502f6 0x13fa0bdc2bb0d3a)))) (q (q (q (w 0x14f42d6867b09e2 0xdac14184910d4e 0xaec241807b0af6 0x122a248c0db03aa) (w 0x4dc17882c70822 0xb94173801300ee 0x1a8406280c703da 0x8d4234842908c2)) (q (w 0x8842d380a50406 0x16ac06d84910b4a 0xaec241839f0af2 0x1d5c3b0449183aa) (w 0x75423484d1063a 0x169c336851d0b76 0x16a4248855d044a 0x16d42dd851d02f6))) (q (q (w 0x107415d80b7005a 0x107616183b682f7 0xebc14d449182fe 0x198e1098041075f) (w 0x1a72339c1cd0e99 0x85429e80df0cc6 0x13da10ac5ad09fe 0x8542d480e50cc6)) (q (w 0x99c28e86730b4a 0x13ac1f785ad0776 0xaf414382b109fe 0xc1401685b50552) (w 0x8560bd85bd0b76 0xebe02082ad075d 0xa0c27bc23f07dd 0xe1427b46638d4e))))) (q (q (q (q (w 0x198c2d683af0b6e 0x157427f853d012a 0x120c075874b01de 0x13de182831701a2) (w 0x1dc169834b08ed 0xb9c1ed80430026 0x135406380c505ca 0x11a423684290d42)) (q (w 0xeec0fd8213046a 0x16ac2d884eb07de 0x5ec2de83050af2 0x129c27943db83aa) (w 0xf9c11a84690d42 0x19ba1f3c36b03f6 0xb9c1ac817f0586 0x118435084a703d6))) (q (q (w 0x169c100823508d2 0x10a401d80c688ef 0x8d412a8469054a 0xf6c0fd82130b5a) (w 0xc5c068848307de 0x2dc27b85a903aa 0x14742dd802d0b6a 0x5ec2de8305042a)) (q (w 0x169411084768427 0xf9c1f683bb0ce6 0x16b42cd853d012a 0x84c1b582830d4e) (w 0x75418b80d10906 0x16d405b84f70b52 0xc1410a851d0b76 0xb42db817b0b7a)))) (q (q (q (w 0x3a432a859e8427 0x3442db82130aba 0x13dc2d481d5062e 0x16ec01685b5016e) (w 0x16f418282150a3a 0x199411a421382f6 0xe5c1dd81fb0682 0x84c1c284eb07de)) (q (w 0x147427b85a903aa 0x16ec10a831701a2 0xc1405b802d0b6a 0x19d20bdc17b0b7a) (w 0x3641d74213826a 0xebe1b684ba842b 0x9fc1edc2c905d1 0xf9e0bd85af05f2))) (q (q (w 0x16b410a84bd0b6d 0x244132826b0506 0x147416486ad05d2 0x1d2c07584ff0aba) (w 0x5f210ac2f9062e 0xe6c1f7834f02ae 0x128a0bec385072e 0x22c36b44778af6)) (q (w 0xc6423b4483810a 0x3442dd85bd0336 0x7ec35744778b52 0x11dc27583ef0776) (w 0xba40ea82650506 0x8542d482c90a3a 0xbe4016831701a2 0xf9c2dd817b0b5e)))))) (q (q (q (q (q (w 0x5ee16182ea805b 0xb7210ac27f05d1 0x1c6c04183e7859a 0x15741588255054a) (w 0x16bc185830d0b5a 0x128e12d82dc88ef 0x1b1c05686d7010e 0x1ab4174827304d6)) (q (w 0xb423b82f90592 0xfdc2dd402d816e 0xb418280878b7a 0x16dc1c284bc816f) (w 0xffc1fe85bd0b52 0x47c18b85bb07ee 0x8d2016c0b7005a 0x99c17040b788e6))) (q (q (w 0x156c11a411f86da 0x13a4239823a85c3 0x50c1d182e28477 0x1b84246414387c6) (w 0x11de1de831b0cd6 0x115e1de867308ad 0x1a0225dc3730ce9 0x80c35744bd864e)) (q (w 0x26c0a144e983aa 0x105c1c9414385e6 0x1a7c27f44f38472 0x137428e44f78aba) (w 0x34407785a90caa 0x166e0d683ee89bb 0x13720d6c1ad079d 0x6b41f743cf81da)))) (q (q (q (w 0x43c19d41ad87d2 0xdb41ef44dd8682 0xdd625983748b4f 0xd8a259c3410e29) (w 0xf341da46558642 0x9c41b141918322 0xef42d3466386fa 0xbb401a83688b4f)) (q (w 0x19961408654806b 0xc5a337c4690471 0x24435846738576 0x197a34ac2eb076e) (w 0x115c28e469d8406 0x1286250874e88af 0x16a234fc16b0209 0x16ec2de85b90942))) (q (q (w 0x99417644a1805a 0x16ec22b84a08d47 0xe9222bc5bd0b72 0xb422b44a184a6) (w 0x1a9614381ac88af 0x1ac622b8305062e 0x8e422483c10d3d 0xd341a586f30e9a)) (q (w 0x16c42d486e903aa 0x19b406885790b56 0xfd423986a909aa 0x157433884fe8af3) (w 0x14742bc80eb01e2 0x16dc27a80910832 0x6b4141838505da 0x3442dd85b908ae))))) (q (q (q (q (w 0xe140d644ff8d62 0x147234fc4570b63 0x3c427b45798af2 0xf3c29e857901d6) (w 0x13d41fa841908e6 0x13fc2d7869f0b6e 0x1ac406885bb0b72 0x3c601686b10626)) (q (w 0x13de3a687030469 0x4ea27fc28b06c5 0xfa2225c4370896 0xdf41b1469f870a) (w 0x1ad61be83968d63 0x1aee1c086df07dd 0x8da360c2030469 0x9c43b146d78406))) (q (q (w 0x102c22081388dbf 0x1aa426283a48273 0x1ad615d86b48883 0xf8a370c2a90735) (w 0xb3c1dc445b88b6 0x1ba603d80c4859f 0x1bfe145828305d1 0xec2380c6790665)) (q (w 0x8240a1470384ca 0x1c5612a83388287 0x126238ec1f10289 0x51224cc03b0e36) (w 0x10d4228471b82aa 0xdfc0d6417382e6 0xc601882a288a3 0x1ac2396c2ff0e09)))) (q (q (q (w 0xef41f146b184da 0x92e125847e8e7f 0x11fe0b5816f0825 0x1d0e1a481110669) (w 0xf220d8c1b107a9 0xe5a265c4490996 0x9b414f47578506 0x6a60d4819c8ec3)) (q (w 0xa9a3b1c2830261 0x2b42ae425984b2 0xec0488499018e 0x4ae0958120854f) (w 0xa9a24cc283053d 0x95415242a78866 0x1dd61de86ae8ecf 0x66a232c66d08c9))) (q (q (w 0xc1422847778646 0x1d523bdc45708a3 0x1d9c12685b30636 0x3c42d682b1054a) (w 0x16ec07585788eab 0xac422b8305062e 0x1d522bcc0f10b5a 0x157404a80c70076)) (q (w 0x3441e7853d0af2 0x16b41588305062e 0x11cc2db845701e2 0x16d42dd83f50d0a) (w 0xf3e2dc85af0ef6 0x115c29ec3050b61 0xa821e7c02d079e 0x1aac17482d9054e))))))) (q (q (q (q (q (q (w 0xbec18b80d104d6 0x16b41588457079e 0x21e04380f181e2 0x16c2153c41b03d9) (w 0xff42db8087005a 0x21c18280f10b76 0x3c604d82e2810f 0x174a1e7c3210d01)) (q (w 0x95c347445783aa 0xd2c1a684ba8af3 0x105e20b87248977 0x16b604e80a10821) (w 0x16d60e8820b0469 0x1aae04f80a3081d 0x1d560fe81cf0469 0x15fa15fc2bf0d79))) (q (q (w 0x4aa2bfc00d0016 0x15fa095c01b02ba 0x8ac2d2457f8012 0x1d9e0ad839a8d7b) (w 0x1dee1b481630545 0xba235ec6bd0abd 0xcea3bec2ed00e2 0x80c3ba477f8232)) (q (w 0x1b861b586e08f03 0x18c032812f0031 0x18e09681228033 0x31a091c1570735) (w 0xa92097c095061a 0xbaa024c2570092 0x1abc029415785fe 0x1e0e14282ec84af)))) (q (q (q (w 0xee41d981ab0339 0xdc61b883e08f0b 0xb241d981ab0771 0x1e1c0ce83b88f0f) (w 0x105c36b419d8592 0x4b4090441782e2 0x8da090c339067e 0x199a19cc20101c6)) (q (w 0x1c6c1b1478781ca 0x95419f471b86d2 0x1e0e3c182a28f13 0x45a3c5c31b0749) (w 0x6da08bc2430496 0x1a0c394424b8312 0xb64347468384aa 0x160e10185828e53))) (q (q (w 0x8160c0820503d1 0x1e3631583bd0c5d 0xda23c7c31b074d 0xe4a3c8c3650506) (w 0x9c43954393855a 0x80c38983f48e57 0x2400584668e27 0x8ec38f4793801a)) (q (w 0x8ee10780e305e6 0x24005800d0b0d 0x1e56190833e8b0f 0xa5a3cbc37b0731) (w 0xb3412e479984ce 0xea637183a88f37 0x190a38cc7190c39 0xef4288479d877a))))) (q (q (q (q (w 0xeec20e479f8a2a 0xfac14583ec883b 0x1e861a1838e87d7 0x166e1bd859b0e09) (w 0x48a382c30507dd 0x99c1724123870e 0x4f609e855c85cb 0x1d1e1fc836d0e8d)) (q (w 0x157c3a681cd0a31 0x9d418584670332 0xdfc36f86550ad2 0xeec2ba819b07fa) (w 0x1e8e19083b90766 0x5061b481410ab9 0x15c412a87a30acd 0x51408c833b069e))) (q (q (w 0x46601c83210f26 0x4640a9866509d9 0xc840038073032a 0x96c233411986c2) (w 0x1e4a08cc0390232 0x774345413d827a 0xb3423341198232 0xee40eec25b032b)) (q (w 0x1e4419080390232 0xc840a081198642 0x7741bf819a8283 0x50408c86550642) (w 0x19541be83528233 0xc8419f812d0072 0x5120a0c1190cd2 0x1cc0c98467023a)))) (q (q (q (w 0x652039c3b3076a 0xf340cd855d023a 0xc8419f810b00e6 0x4b409e81410232) (w 0x4643348321067e 0xa8a039c3210f22 0x134151410b84ee 0xac41514119856e)) (q (w 0x1ce0398572825b 0x120209ec0d30dd1 0x8a42b04141889e 0xbf434d41938442) (w 0x7761588316832b 0x1c1215bc21d0b49 0xbe43a0433b850e 0xd4e10d82b6867f))) (q (q (w 0x1c92227c3fb0dad 0x34128448187f2 0x13b61fb873e84a3 0x1d6a334c3f90e3d) (w 0xc3c338468b8616 0x163e185858e8ce3 0x16d2346c30d0d19 0xcbc26545b587ee)) (q (w 0x105e20084168997 0x1d3a33ec3fd0cf9 0xfec22d46d787ee 0x12ee19584ba88b7) (w 0x8ea273c32b09cd 0xffc2bd423b8802 0x1ba61ff87588af7 0x1a722d3c3fd0b4d)))))) (q (q (q (q (q (w 0xfec389469d87f6 0x8ee0b8823a8e27 0x11e204841f008d 0xcd220fc20f08b5) (w 0xdbc33a471f8636 0x10d422f81d88e4b 0x19041a1865283b3 0x1cfe221811488bf)) (q (w 0x1d0631e83430c9d 0x24005800d0935 0x1d6613382e68e9f 0x4023adc26706bd) (w 0x26004800b001a 0x2e28882ad0c39 0x3632683bd0c91 0xbce2aa82f30c59))) (q (q (w 0xf5209cc14b0271 0x15c12c47a38686 0x1e9616483b284b3 0x1cfa3d3c6dd0901) (w 0x139427647a9886a 0x10741f144e587ee 0x19b414784e105c6 0x6240dc441d89ea)) (q (w 0xc3417c85288f57 0x1464115851c8f5b 0x5641f647ad8f5a 0x1ebe1c2870482b3) (w 0x1ec605280930a91 0x1ece04d80a50a71 0x1ed6185830d0acd 0x1ab23dbc0950a81)))) (q (q (q (w 0xfe424747b98592 0x4f6049813c8f77 0x1ef60e480db0469 0x7a40f580290275) (w 0x10041ff864a8f7f 0x167e0e5859e8f83 0x3ca105c20b0969 0x12b41ad44b5802a)) (q (w 0x1f1613b877c8f87 0xdd23e3c0a10805 0x1f0c3dd4375886e 0xb041cd443786da) (w 0xa9e15383f48f93 0x1f2e1be827106cd 0x100a1c9c1710725 0x4cc0b247cd80fe))) (q (q (w 0x1f461a787968f9f 0xf2a3e9c33b062d 0xff43d142d585aa 0x10ce21986708fab) (w 0x102c04ec09d0f8d 0x1f3603e87cc8f8f 0xb561d382d50755 0x104c21c84cd04a6)) (q (w 0xf041d347d78816 0x94e24e810504a6 0x19da24ec2c10ced 0x66416747d985fa) (w 0xd0c0fb87a08333 0x1e9c23741f787fe 0x154c1de8556859f 0x1e9e0e5853e8aa7))))) (q (q (q (q (w 0x29a21dc43b031d 0x10ea053c409084e 0x8e2036c0f700da 0x109e0e3840982da) (w 0x29a21dc1c30815 0x147a3edc043008a 0x148a22bc6f708ae 0x193237bc6f70e42)) (q (w 0x18a2390c551041e 0x12c23eec551012a 0x1a1409744b18806 0x1f7e0bf84a4825f) (w 0x15d42af81cb05c1 0x6ae0d5825085c3 0xe72128c0a50b7d 0x108404047e1869e))) (q (q (w 0x108613184ca8103 0x1552265c1890949 0x72c30f47a78f4e 0x72c3a747e38b8a) (w 0xc0c1f7457f8afe 0x18c430586748fcb 0xec03246758b2a 0x4be097849280cb)) (q (w 0x17842f287a30bd1 0x4be097858e8927 0x163e2f580a50c5d 0x4023d1c2830735) (w 0x19223f3c0850116 0x1a023f4c64d0dae 0x1fa432547eb84aa 0x1fb63d186a68fd3)))) (q (q (q (w 0x1e7202dc05b0f11 0x3f41b4479d86da 0x1e66185879881fb 0x1e821c9c4010725) (w 0x3d409c440187fa 0xcb619683748273 0x10ca07bc0f7030d 0xc2c1724187861e)) (q (w 0xdd61ff859e85cb 0x155a1d7c3f9075d 0x1b5c22f44338136 0x34c2a8459f888e) (w 0x167c3a047a18ae2 0xef429b459f888e 0x167e2cf87e88e83 0x14c2157c2af0891))) (q (q (w 0xefc08b47a18f42 0x7ac24880f08fd3 0x1dc2078c4610d42 0x82405d44918592) (w 0x95415a805a8177 0x1fbe113808680b7 0x17dc2f887590bdd 0x1fc618185548eb3)) (q (w 0x1022018c0390061 0x1d8c14f440983a6 0x1fd615984de8fe7 0x13de336846909ed) (w 0x3f2260c1d50981 0x8ac04347f784ee 0x1bc03883b88ff3 0x56410b83ec80e3))))))))) (q (q (q (q (q (q (q (q (w 0x15a4187861282b3 0x9ac00e47b58f6a 0xc3c30b401d8562 0x36c29346178ada) (w 0x1ff611386c68ff7 0xc3c30d401d803a 0x8a400e47ff8ae2 0x14641878526803b)) (q (w 0x200e10787749003 0x16e42de86d10ee9 0xd0c27186668da3 0x15b2271c1d507e6) (w 0x15da402c625061a 0x1ca2403c62f061a 0x22c399802d00ae 0x1ed4003873305a2))) (q (q (w 0x76114808b003a 0x1e32045c37f09d5 0x1012168c7190616 0xbe436446e58dca) (w 0xee40cc801d01fe 0xc3c2c441998592 0x6f412e458988ce 0xb2400e83b90332)) (q (w 0x15dc18786208333 0x6643b88322837b 0xc342c646c98592 0xc342b8446788ce) (w 0xc342ae458d8c52 0xc3428c455d8b5e 0x89c2ae45af8a52 0x1b2611486c90e67)))) (q (q (q (w 0x15b42b984770ae1 0x120e11384828f1b 0x86c24181db037d 0x41c07f810901f6) (w 0x9ac12e40ff803a 0x3fc04282cb0efa 0x3fe399801d05f6 0x41e1a183f30381)) (q (w 0x86c110858300a5 0xfcc1de810707c2 0x3c24b85a306da 0x11ec23c849b003a) (w 0x3e07f86c9003a 0x97413582f90ef9 0x7400780850596 0x1e34186862a801f))) (q (q (w 0x2162c6880508ee 0x3fe313830d0add 0x1622007c00f0e65 0xb2c3b841098fee) (w 0x1b24192801d0212 0x89c38d4109801e 0x4243da826d0442 0x3e3648325001e)) (q (w 0x9e4176802f0259 0x6b2084c2fb005f 0x6fe17d82db0dfe 0x42600781090ff9) (w 0x169a017c02f001d 0xbe40174107820e 0x70616d8730805f 0xc6c0edc30f0c39))))) (q (q (q (q (w 0x12dc253848d0db2 0xb6e1f9836d071a 0x11e62b7830f0c31 0x1e2a0edc1db0ae5) (w 0x12dc17486e30586 0xef416d838d04ca 0x11e41b683f30686 0x70400742db83b6)) (q (w 0x1e2c37a866a8383 0xb0c241c6d5077a 0x1ffc00e81c104ba 0x1b240ed8109037a) (w 0xbe017861708f2 0xba083c3bd020d 0xc9401a402f85f2 0x3c01786c904fa))) (q (q (w 0xc94017827d09fe 0x3e399800f0d92 0xbe315830d0ae5 0x3a01ac7030cc1) (w 0xb64174400f8452 0xad418987630e76 0xbe418b4109801e 0x42600782b50212)) (q (w 0x1cca0e0c28b0261 0x1aba084c2290212 0x2d4176425d841e 0x13043c540b584e6) (w 0x1bfc10d82c300a6 0x6640ed83bd07e6 0x6f41be832308f2 0x1b5440084df0262)))) (q (q (q (w 0x4243da8617001e 0x18bc18586208213 0xaec11481088333 0x1f9c1f3400f801e) (w 0x16a084c3270202 0x46c3f680610452 0x42434086730f12 0xa9401982810ec2)) (q (w 0x3c00e86a704aa 0x1624165870c801f 0xb6425e401d816a 0x3c3fe40338592) (w 0x176c1878560801f 0x3e114800e80b7 0x1862a3830b0a91 0x8a400782b10ff9))) (q (q (w 0x157c18785c4801f 0x87436340b5801e 0x344274810980a6 0x20040de83bd062e) (w 0x88c363411b8daa 0x76c2d8811b00b6 0x82403d85388237 0x162402d80ab0f56)) (q (w 0x96c3568731003a 0x136c22e86810066 0xf5c26986b307c2 0xdb405a8801039a) (w 0xef41f987ff08f2 0x1bfa00ec1bd0daa 0x46c00e81ad0066 0x1a0200ec1db064e)))))) (q (q (q (q (q (w 0x1b8c1d283190cc6 0xb641de83d709a2 0x11443b881bd0586 0x7340ed83f3003a) (w 0x7605a86d51002 0x1e2c161876305d1 0xef41eb84d10dc6 0x7341f985b1037a)) (q (w 0x11e405a86d51002 0x45a019c61703b6 0x97c14982d30c2a 0xb6c083848308ee) (w 0x196419a86fb002e 0x20040e686e709a2 0x11e418d8343016a 0xcbc3f4411783b6))) (q (q (w 0xe343c5829504be 0xb741b582c306b2 0x45c0de81bf035a 0x1bec19a824d002e) (w 0x196425386e30dba 0xd0c37384d109b2 0x11e418d80330ffe 0x20040e681db07e6)) (q (w 0x7430b80b50daa 0x16c0fc87908067 0x134437184050312 0x6f416187ff0dce) (w 0x11443b8872b0cc6 0x7430b83250066 0x2d40ed8801039a 0xb0c1d4401d8daa)))) (q (q (q (w 0xfcc1eb877109a2 0x45e09f86c68067 0x6b416187370379 0x9fc14381cd05d2) (w 0x76c1f986d51002 0x1a0430b411b816a 0x1ffc161848305b2 0xaec193847903b6)) (q (w 0x6f209fc01d042a 0x4fe00e813f0d4a 0x6241b3811700b5 0x76c08d827f050e) (w 0x7609f801d016a 0x16e05a81cd1001 0x72c0c486e50639 0x9ac1e882e8822f))) (q (q (w 0x5c408b411b803a 0x74158811a822f 0xa0c095839a803b 0x46e35387890d06) (w 0x3c2af830d0b8d 0xac1958138827f 0x60c19983e106b2 0xdac3a1835b0312)) (q (w 0x4c418d878f049a 0x1acc08d88050fe6 0x134c32c84a70dc6 0x16bc0e683d709a2) (w 0x4fc3da800f07e6 0x3fc01786d3077a 0x21209cc327003a 0x16341de87b5006a))))) (q (q (q (q (w 0x1fac01788050636 0x3fc36987b50272 0x1e3a01ac327003a 0x1b8c26a83350362) (w 0xe3425b84b90cb2 0xdb440283430636 0xaa415a858d0fd6 0xfcc07f8327006a)) (q (w 0x1b4c1de813f0f6a 0x4c201ac01d005e 0x9b4353808586fa 0x60e13686a68273) (w 0x15720d8c16306d1 0xc943da826d0ef6 0x201c01a87b50306 0x7342d74035803a))) (q (q (w 0xac401a41bf827e 0x1faa01ac01d0f6a 0x6b208dc3270236 0x93414f81db8506) (w 0x1b9c26886590df6 0x201418d87f50b1a 0xbc00781bf0236 0x1b4c07f80350f6a)) (q (w 0x743da82b1003a 0x14a00ec03508a2 0x3441cd857b0482 0x162403a84a2806b) (w 0xedc0bf806f0372 0x117426a83d70776 0x7341f984af0956 0x19ca037c0b51002)))) (q (q (q (w 0x1bc24687ff006a 0xdc1328801039a 0x7416482eb05d2 0x66c18c8323016a) (w 0x11e436a81bd0dfe 0xba4135801d0592 0xb2410a801d0592 0x1abc0844037803a)) (q (w 0x34402d83bb03f6 0x1bfc18b83e907de 0xb2401b86d5042a 0xb24174826b003a) (w 0x124400e4037803a 0xa0c01a4037806e 0xb640cd40358d4e 0xc8c3fa87f300b7))) (q (q (w 0x1d7a01ac317006a 0x3ec0dd82cd00ea 0xd0419e810f0036 0x12ac22e84d507b2) (w 0x6e12a83f3095e 0xeec0fd823f04ad 0x201c037c3e907de 0x9bc18c801b091a)) (q (w 0x1a0c34082650506 0x743da86a704aa 0x4fc36985af039a 0xdc2c6831701a2) (w 0x14c33384fc8037 0x6e410e811900f6 0xb641dc817f005a 0x11cc00e87b5053e))))))) (q (q (q (q (q (q (w 0x73437384db08ba 0xdc09f86d30b5e 0x119c02b855c816b 0x9bc0cd82cd0e52) (w 0x6c4028323016a 0x73401a858d01fe 0x74369813f0b5e 0xdc3da831701a2)) (q (w 0x34405a828300de 0xc8c402858d062e 0x16bc0e680350036 0x743da86d3027e) (w 0x1ed4158803701fe 0xc640d8401b806e 0x134432c86fb0aba 0x734402824d0dce))) (q (q (w 0x16bc35382a3053e 0x1634369813f04da 0x1ed400d801d8272 0xdc3da82b1006e) (w 0xd600785a48037 0x1a9a01bc2f90035 0xad4037c1c10502 0x2d601b87b50036)) (q (w 0x16343f581071009 0xbbc07f8327016a 0xc14403802f0da6 0xbe01b801b0f6a) (w 0xc9400d828109fd 0xdc3da802f0306 0x1dda017c01b0622 0xa0436286a705b2)))) (q (q (q (w 0xc1401787b50626 0x1baa017c0370036 0xc4401740b587e6 0xdc3da801d0036) (w 0x33400dc01b0622 0x1bdc36885ba803b 0x14c07380d1006a 0x1902017c01b01d6)) (q (w 0xd631e854d1006 0x14042df82ad082d 0x173c2ea85c50b9a 0x3439086ae806f) (w 0x3ac02980e701a2 0x8ac01740fb8036 0xa0c176402f8036 0xbc0d680cd01ff))) (q (q (w 0x1ab2017c3170036 0xc5c01782c9003a 0x664168825c803b 0x33611586ee805f) (w 0xb200ec01b003a 0x17aa083c01b0456 0x6c365820f044a 0xab40b885928213)) (q (w 0x8d438c879f08de 0xba08cc3f30d5e 0x1244228402f81c2 0x5fe007833e827f) (w 0x6a0c1c21f00a5 0x41c0174199843e 0x664029830700c2 0xbe439e81cd060a))))) (q (q (q (q (w 0x7600e817f0f5a 0x83c357879d0231 0xbe00d80e901a2 0x1bcc1c883c10e49) (w 0x1b741a6834b07ae 0x11b423784f309aa 0x18840b88787055a 0x168430886370a2a)) (q (w 0x3ec01786510c8e 0x6c07480d107e6 0x1e1c15682ce80c3 0x13ec28b854f02e2) (w 0x4662a885570a8e 0x5fe07080e509f5 0x3c06884570ea1 0x6c6115801a8333))) (q (q (w 0x34321823b0c55 0x6f62a983bd0f3e 0x15341b683430169 0x116c10787210a9e) (w 0x16436840b5837a 0x344083801d0ec6 0x3ac029845701ce 0x14420dec00f0036)) (q (w 0x994286851508ee 0x1b4423980590cce 0x6f407d86e709b6 0x14c22b811b006a) (w 0x34407380e901d6 0x41c00e801b001e 0x1ce40258018806b 0x5fc05a40198036)))) (q (q (q (w 0x1eb4177828d0032 0x16400784570b7a 0xa0418381830036 0xd418b811b00de) (w 0x41c00e801b001e 0xdac08d81308033 0x11ac32586b307ca 0x1bdc10781990476)) (q (w 0x1554179851300a6 0xfcc07380e901d6 0x18b4083801d0036 0x1914329800f0ba6) (w 0x1642dd40358032 0x6401a83170502 0x16da00cc01d0036 0xd60ed801b00b2))) (q (q (w 0x11b426a86e70b65 0x16ec1f9870b0472 0x1fd422b80350362 0x3a4075811b00a6) (w 0x3c182831701a2 0x64083801d0036 0x143c07285308033 0xc1c0bf86d0806b)) (q (w 0x115c08384510f5a 0x33c18b4053801e 0xa8c025805900a6 0x16ec00e826d0036) (w 0x7400d826d00b2 0x6600c801b0306 0xbb416c80cb0541 0xbe418b801b05d2)))))) (q (q (q (q (q (w 0x6600c801d04d6 0x19a200ec0cd0035 0x178c2f285eb041e 0xb3c3c3404b8a82) (w 0x14e00c82a902e2 0x135412584dd07b1 0xfcc234846d08b2 0x1be271863880b3)) (q (w 0x6205ac3110031 0x1bc32240cb8562 0x5c4279845f00a6 0x115c00c82a907e6) (w 0x72037c0e5001e 0x83c28b40cd8196 0x11cc33382370392 0xaa41f98481097e))) (q (q (w 0x62067c1710032 0xbe433940fb862a 0x143c071841e8237 0xbbc17e82bd0aa2) (w 0x2a405e41998032 0xd43ba81fb0e42 0x340cc82bd0512 0x173c32586490396)) (q (w 0x6400d800f0236 0x3607d80cd020e 0x6400682bb0c99 0x462006c01b0306) (w 0x6c07480e7005e 0x33c289402f8712 0x34401b802f0c8a 0x3a4073800f08ae)))) (q (q (q (w 0x6c11283890036 0x14c299402f801a 0x140a01ac5110c86 0xf84240820302e2) (w 0x134c26c86b30dba 0xaa41f983bd07ae 0xd201bc36d0032 0x3c2e8864f0396)) (q (w 0x143408b85e2806b 0x115a029c00f0b9a 0xdc02940bd801e 0x1a6c0664037817a) (w 0x1554071841680a7 0xdc32285130bd2 0xd402980b10152 0x2d410a82c3057a))) (q (q (w 0x33400c82a90036 0x60c0068107005e 0x18429b402f8036 0xe2400d80e70aae) (w 0xd600785d50396 0x14543c3805900dd 0x72c00c8537057a 0x17ac00785d50ca6)) (q (w 0x41c01783270ca2 0x2c40294037801a 0x6c05a8035006e 0x194c083800d019a) (w 0x3600d8183005e 0xbec10a82c90d49 0x32c0668019001a 0x3413883da801b))))) (q (q (q (q (w 0x1dd2017c0b5003a 0x17a42a085e70212 0x1bb432840358df2 0xd42ea85570bd6) (w 0xa1c1b3817f0266 0x244054827f057a 0x6400d80fb0d36 0xbc05a801d001a)) (q (w 0x6c0c1800f08ae 0xde0bd8404806b 0xef400684570065 0x3c28f81890a6a) (w 0x14dc29085330306 0x7400d802f006a 0x64158801b044a 0x343528018801b))) (q (q (w 0xbc00e800d05f6 0x1502006c0190562 0x1702007c52101c2 0xfdc32640198dee) (w 0x10cc317401b87fa 0xbe00682e0803b 0xce1fb83f90c95 0xd600680a505c5)) (q (w 0x14e2b480d70a91 0x150c29180d30ac5 0x18606d851680b3 0x1be00687df0839) (w 0x1972058c00d0ff1 0x2d600687bd00f6 0x3405ec21d010d 0x336006869c8197)))) (q (q (q (w 0x65a067c00d0fdd 0x3408f40d3850a 0x82404d806e81c7 0x18204dc6b70a86) (w 0x1ecc037406181ae 0x1adc04d82030162 0x3842ad86c080df 0x14a42f8854903aa)) (q (w 0x1adc177806f0c5a 0x3405e8307001a 0x21e006808680df 0x1c5a04dc2670919) (w 0x11a423680f109aa 0xffc0ea80e1046a 0x155c31782ef0d96 0x17fa00ec00d003a))) (q (q (w 0x194c29b801d0196 0x17e200ec06f060e 0x1702037c6b90f82 0x2f6006801908ea) (w 0x72074c1d10815 0x1a1c2fc401d860a 0x3ee22b823881e3 0x1adc32983ff0bfd)) (q (w 0x1a843458192820f 0x1d441ba84690b7e 0x3417780d302ce 0x88c016410983aa) (w 0x14840078108822f 0x17ac2a085e90bae 0x7408b85db0bc6 0x26e18c809a8213)))))))) (q (q (q (q (q (q (q (w 0x138416184a70336 0x1794107804b01c6 0x178c2f585410bae 0x7408b81070bb6) (w 0x14e2025c10905de 0x164030851901c2 0xfd40e5877880b3 0x18600685d70b7e)) (q (w 0x59c2818065018d 0xfd432f81870d0a 0x1841148561012a 0x175c2a0820f0bb6) (w 0xa14146800f001a 0xc4c00e85d70bd6 0x3e083801d0bd2 0xa04007843f0059))) (q (q (w 0x1772007c04b0516 0x32c007801d022e 0x7610e802c801f 0x21a016c15b0059) (w 0xc1c007404b8446 0x88c2d2400f860a 0x19600680c480c3 0x31a062c00d0191)) (q (w 0x3417340c7801a 0x38e006829a8193 0xa5a084c00d0531 0x3414e4117801a) (w 0x46e00686da8233 0x1b5a08fc00d08e1 0x343ae417b801a 0x60e006847482ff)))) (q (q (q (w 0x1d320c9c00d0cd9 0x341fa4199801a 0x6f600686a88363 0x13d20dfc00d0ed5) (w 0x3424741c1801a 0x7e6006877283b7 0x50a10ac00d0edd 0x3426b4143801a)) (q (w 0x8ee0068712844b 0x1102125c00d0e8d 0x3433e4257801a 0x97600684ee84b7) (w 0x1292137c00d09c9 0x3409e4271801a 0x9ce0068374827b 0x10da13ec00d0f75))) (q (q (w 0x341d74289801a 0xa4e006865e851b 0x13c214ac00d054d 0x342654297801a) (w 0xa6e006859e8533 0x111a14ec00d08c9 0x343ac42a1801a 0xb3e0068768854f)) (q (w 0x16e2006c00d09ed 0xb6e2fd82d1843a 0x1eda0bbc177010d 0x312170c065063e) (w 0x9ac35342e38082 0xba6115857285cf 0x31a179c27908f5 0x89c2e8430b8126))))) (q (q (q (q (w 0x2340338064861b 0x1a140d8406780ee 0xc3e18487d2811b 0xba2189c6b3037d) (w 0xb442fd853301b6 0x36429142d18b72 0xcae156850485d3 0xde200fc01f0191)) (q (w 0xffc2c3432f8962 0x57c043433d8e9e 0x4dc09a832e867f 0x6622b8018826f) (w 0xaec083833109bd 0x18fc1ff85f4865f 0xd3c091833c869b 0x1c3c15d832f069a))) (q (q (w 0xaec1cb810707de 0x41c1828107070a 0xaec1cb406f80de 0xcbe0c9866e820f) (w 0xd8a19ec37b0e09 0x13140de434d84fe 0x36c05a434f874e 0xda63f185ee816b)) (q (w 0x4ea1bac1710721 0x52c01582690282 0xa3c0f781eb0192 0xeac26484c70836) (w 0x2dc0d8402b814a 0x50639a81da816f 0x1db20f7c4ad03b5 0x9a61b683f90326)))) (q (q (q (w 0x6ec0d080690819 0x11cc22e8235036e 0xcbc0d8816f02d6 0x6860d0840c8377) (w 0x7de1dd836b03ed 0x502095c12b0549 0x99c064414184ce 0xc4e18983e486f3)) (q (w 0x17c21d4c0d10525 0x17d21d5c06f0d12 0x4d437843af8df6 0x31c0f680250026) (w 0x118c0e08419042a 0xc140d643b7837e 0x11a426886e887a3 0x65e0cb831687cb))) (q (q (w 0x972189c2030625 0x5b4074425d877a 0x3a611b823502d2 0x6fa1f3c0d7099d) (w 0x14c2f843f380de 0x7be0f7835e80a7 0xd7e2f481cb0bad 0xfd6037832f0ac5)) (q (w 0x14e2ee80530755 0xeae31480a50bc9 0x91412483590c11 0x72c03782a087f3) (w 0x8742fd82270ba2 0x1a42206c64f0686 0x134206863d04aa 0x5541b08146881b)))))) (q (q (q (q (q (w 0x95403181650062 0xa8c152839d0736 0xae40bc80498092 0x89c111840d0c92) (w 0x51e0438063809a 0x5c42dc82730619 0x144432780cb0bf6 0xf220a3c2d1028e)) (q (w 0x80c18983e105ae 0xd920aac19309c2 0x19420a9c3ef02a6 0x179c36782030612) (w 0x8bc03782d10526 0xaa433b800a82cb 0x1b3c1f7836b0722 0xa4c32884b703f6))) (q (q (w 0x179c16880cd0326 0x51c0b2822f00de 0x51e0e485328017 0x78420587cd0305) (w 0x2840a3823503fa 0xb442cc86330c1a 0x64c23480b10ae6 0x412050c22f00de)) (q (w 0x103c0f5816583fa 0x1f403f804301ee 0x106c3428215018e 0xc36117806f0362) (w 0x1834031861d0142 0x15cc16885990c66 0x144411385d10162 0x5bc0b8816b0b72)))) (q (q (q (w 0x122005c5e70016 0xae41138179009a 0x2c32480870093 0x2863e380c680c7) (w 0x1fc0e181c703fe 0x46c19782930d0a 0xae6117806f0362 0x15e43c182cb05e5)) (q (w 0x31c31580910d5a 0xb440d886850d1a 0x8bc03780b10ae6 0x7ac0fe840a85e7) (w 0x10ea061c0c30f9a 0x30c10a8183013a 0x1bc0d8841b01ee 0x7fc14940c3845e))) (q (q (w 0x11a421380c302d2 0xfc117806f0326 0x18cc30682f3007a 0x2c42b982d10b32) (w 0x1fc04e80c681ef 0x102c0d8811b0d0a 0x8e411a816903fa 0x15cc2cc86330c1a)) (q (w 0x1bc16884270162 0x5a405042f3845e 0x46c15c868500fe 0x18cc30681c30362) (w 0x2c42b982d10b32 0x109c179822f00de 0x1744117806f05a2 0x64c23440a1844e))))) (q (q (q (q (w 0x174407b803b0142 0x1bc2f38087044e 0x18e0318511045e 0xdec1b382810359) (w 0xeec396862a8143 0x13540f683d5014a 0x8d4234846d08c2 0xcf40fd864f0396)) (q (w 0x4cc0ad87970682 0x2c42b982d10142 0x89c2e8822f00de 0x11a40a386c08143) (w 0x64c117806f05a2 0x89c2e880a10ca2 0x21c324822f00de 0x244351862a8143))) (q (q (w 0x53c0f6814106ba 0x6c420d814d0292 0x30a07bc1bf0952 0x7fc0e38043008a) (w 0x11a411b82390572 0x506117806f0326 0x144436082bf0ca1 0x11a41868671024e)) (q (w 0x1bc0d886850326 0x15cc0a08167045e 0x18cc2cc82d10162 0x9fc3d141478c1a) (w 0x244052862b05da 0x1bc06980f7028e 0x15cc0a08167045e 0x18cc2cc82d10162)))) (q (q (q (w 0x16e411385d10c1a 0x18c30e80a10c86 0xb6c2f3800b0c92 0x18e226813a8017) (w 0x47a050c07b059d 0xd3a069c1c900f6 0x23434640f78636 0x97c130838c811b)) (q (w 0x4ee3fd8566823f 0x17dc2fa80f70bf5 0x5e41ce40f780de 0x56e065806e828f) (w 0x1b0212fc2ff0b61 0x36c069426187f6 0x9fe1ff840881a7 0x112a09cc2b50271))) (q (q (w 0x1bc05e42b981ea 0x4de07a8136817b 0x3200dc01b0535 0x1bc11b400d87fe) (w 0xff414e4237845e 0x9761fb825c8537 0x1a9214ec3fb0625 0x1c1c2af42d18622)) (q (w 0xbce103837085b7 0x3fe17d80ff07a1 0x171a186c0750189 0x17a2188c52900f6) (w 0xde2189c52103aa 0xb6c2ba434f814a 0xd7e1af85be86c3 0x149a1b8c1cb04c1))))))) (q (q (q (q (q (q (w 0x184c2e285db0142 0x5c427e43918ace 0x104046439d8ae2 0x17c42f785050bae) (w 0xf462b183c980de 0x1b2c2a0820f0bd5 0xa40a482b887f7 0x76a014c1eb03d2)) (q (w 0x15020f4c3190e02 0x1ec42ee80950f66 0x151c10085ee812b 0x17f43de853483d7) (w 0x9442e343ff80de 0x10260ba87d084a3 0x99c0ed84ad06b1 0x103603785f10bee))) (q (q (w 0x150a1bac2ad06e9 0x7340ea853f0436 0x4ee09d85ee839b 0x145a003c0070f35) (w 0x49419a41cd839a 0xe040a941258252 0xa04353800e82a7 0xe141f782ff0703)) (q (w 0xc6c2f044178676 0x121c08c441d8bc6 0x10ce12d85f8883f 0x1412114c2290031) (w 0x37427c42e985d2 0x322174c2e901b6 0xc41b34437814a 0xb4c163403184f6)))) (q (q (q (w 0x8cc1c583e084f7 0x94e0cf82528717 0x5ea21dc19309a1 0x15d221fc555039a) (w 0xe5409544418162 0x4ae12a87150f12 0x6a2142c2850701 0x1ec18f41a9859a)) (q (w 0xb34041875e872b 0x1a0c02a804f0202 0x15615484b2809f 0x3d407c875b0b21) (w 0x3e626681548107 0xd6c11d847f0742 0x9f4256836d040a 0x80c13481b10836))) (q (q (w 0x3e623f80f882ab 0x98413880c10371 0x117423981c30302 0xbda060c2030362) (w 0x62438880bb014a 0x106c23f80f9092a 0x30414e82030362 0xe84210838e8177)) (q (w 0x8141ad823b02aa 0x106c13e84ad0dba 0x80c13482d70362 0x84a07cc36d053a) (w 0xe3c0e380f904c6 0x9f436e831d051a 0x9a416b81b108e6 0x3e61b6829d0406))))) (q (q (q (q (w 0x21c05d822b0ae9 0x18d4307859d01f2 0x9a416b83890066 0x19141b6829d0406) (w 0x30422040bb8bd2 0x17a41c480330176 0x19401f809c8067 0x1d543e3403f818a)) (q (w 0x2e111800a80cb 0x32202fc05f011d 0xa3c04f821500d6 0x2c2dc406b8382) (w 0x9a40d280b68017 0xcf204fc47f0416 0x7840c140bb83f6 0x8bc0378215016e))) (q (q (w 0x3260ea800c8183 0x3e610d82270b51 0x1d4a0aac0d905c5 0x574043418184ca) (w 0x11443a0825a82bb 0x84e29a839f040b 0x66e1ee81e90335 0xd9c01881630e39)) (q (w 0xc141bf83ef0d76 0x84c005819b0a6e 0x93416c852d0686 0x9b43b086a70546) (w 0xc6293853507fa 0xecc27582d90931 0xc8c158825b0776 0x14d429387f50a62)))) (q (q (q (w 0x33c00c41638a5a 0xabc27c874b0337 0xf140938149020a 0x92c1c7835d034a) (w 0xd0c1b6825b0536 0x12dc29585250a36 0xfdc0ed84ad0326 0xa0413285350a5e)) (q (w 0x7a4098853083d3 0x14b429382b10506 0xa7a0f4c1630a6e 0xac40b181e900b6) (w 0x1bea02dc3230a4e 0xff40ed86790762 0x58e29a85270562 0xd6c0d1814b09cd))) (q (q (w 0x138425683d307c2 0x64c0ed82d309a2 0xfdc0bd825d04ae 0x4c429b836b077a) (w 0x14d4292851b0fea 0x14da0a5c52d0636 0xef41408283035a 0x52c298825b02c6)) (q (w 0x14b402d800b0636 0x14bc29382b10a6a 0x1e240ae87ec80b7 0x1a0c1cf83270fd6) (w 0x52e29382b100b6 0x16c341833f0fd9 0x1d7a0aec5270562 0x1b0c1d680d1061a)))))) (q (q (q (q (w 0x123428c853709d6 0x14c43408319009e 0x76c34284ad02ba 0x99412a852f0362) (w 0x1a9c341803b0506 0x2c29382b100b6 0x8f43f6404f8296 0xff429b853107de)) (q (w 0x13c29a806f07ee 0x16c35382810506 0x14c2027c5270562 0xac402781390062) (w 0x6415040318a4e 0xff40438535044e 0x14b400e85350686 0x14d4102800a803b))) (q (q (w 0x21200ec52d003a 0x7600e85310576 0xb61be802d08a9 0x88412080fb0a45) (w 0x148a027c0d102ce 0x13c290844f02ee 0xfdc1e984db08e6 0x2c2288537077a)) (q (w 0x14d433980d1005a 0xe6c0b386b50682 0xb600e82bb06fa 0x2c1de843b07a5) (w 0xbe429b828507ee 0x1ad41a0802d060a 0x1482016c01d0a6a 0x824027c5230432)))) (q (q (q (w 0x1994005826f041e 0xc1c14585370a2e 0x128202dc2ef060a 0x12ec20582c50872) (w 0x13a042c3bd02a2 0x11f4082820b040e 0x21412e82f10892 0x14ac292851b0346)) (q (w 0x4a41fe81bd098a 0x1124129404f8696 0xf8417883730976 0x149428d804f07c6) (w 0x64c27083bd0a56 0x4a41fe81bd098a 0x165c1d2404f8696 0x14a43b882c305b2))) (q (w 0x134426283d3009e 0xef40bd8193037a 0x7419883550016 0xb4298853507fa) (w 0x9f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(3,1094501167113879699),(4,124806650757288),(5,1982578),(6,9335043359739870642208),(7,133605495619790),(12,12886392889),(13,9298249016216269037624),(14,15772467224),(15,1292583126337929242),(20,6368939089060312379133258705018920),(21,2332739577330310856690096788619295),(22,16175161368),(23,55011954540089410125561886),(24,639000),(25,70729023199267158376325175),(26,12765561280206010277919),(27,916142128071627735384957280306),(31,7890565457472423925014783756255249),(35,193138594659002634868287946758),(36,1085481322133446801),(37,187),(39,133056678567960),(41,792347518684199853932508037176),(42,132498466873425),(44,105563720744993),(45,1058472920857124888),(47,693270904813916180415372247057),(48,12550848566),(49,1819512526527094794),(50,239464121388520886614409874171908670464150277449785350),(51,86448526531346436739768339),(53,4722776351119813894163),(54,282270278373146871828672757766),(55,1572993),(56,133605830647955),(57,1058472916629209118),(64,14462490561363849658374),(65,1630431714076123171),(67,174),(68,16175169766),(69,16980541675),(70,4722776342873476685838),(74,8043618172539943247899),(77,109416162059945487457017935),(78,117570471193471488694116358),(79,556723222466168892127839933873859724591136),(80,38688983800832165461352473),(83,1825580289944514897476308764278790),(87,8634112159971199967296),(88,159),(90,38688024574643932124889113),(91,576496490458316832),(93,139104396075069),(94,864791188308639766),(96,19647221536770239666315286),(97,9135121246392914320891094153031535434934031302662),(98,1288047087694561294),(99,1288047087694594062),(100,9335043359739870445593),(101,193),(102,562985691509030944),(103,183),(105,38688024552122085697331214),(113,1504246261309063182),(116,64474048483590812123112580156039102481),(120,8855301932278463569979),(121,1324114368224616454),(123,73148646198845036336513074),(124,1499200),(126,8670987639219748421766),(127,139104463052954),(128,124804368777350),(130,14905419600110310195234),(131,16175169768),(132,12322785372643846045710),(133,1058466322915647630),(134,194621209362531),(138,1324087979945549830),(139,1504246261309063238),(140,1504245711217672206),(141,576478346570022926),(143,13577380161132188737607),(144,8523413684433464967302),(145,1139543210836074669),(146,1612345298024603689),(149,8892371099300633428145),(150,13893189774),(151,309517351944682983435171766286),(152,132506990723280),(155,2515296122368783542751469303382022),(157,927847086958428193),(158,10551803352778528759833),(159,16980467931),(160,16616952421097869300463539164922773535),(161,7708172398800220013494626989596701),(162,837765199746654346),(163,1085495067505189009),(169,1139539913509404845),(170,10551893411576533925905),(171,139102919475354),(172,76473561092630749182853276),(173,129),(178,1000285777286429109445917474850),(185,277328793864097631546246447120),(189,68727597850680),(190,626470506182420868840662876304),(191,10551803340134145040406),(192,7505387883296789250697935456788507),(193,576491542320398358),(195,4722722284834474115089),(199,11289920815357093109778),(200,1139544311555612853),(201,3383424),(202,120407261946010),(203,132505111232672),(204,70376865300536),(205,1572921),(206,8966135553747634798738),(208,2312442301262406305528384630046738),(212,8966067983260549824691),(213,134702188298408),(214,139104463192284),(216,3539072),(221,174243515654620321212117155498786189230112),(222,3440768),(223,3408000),(224,3506304),(230,85770027606044),(235,139103993290962),(236,2028399433919380983149711151349784),(237,3473536),(238,14765645984),(245,7600923335263932358715),(247,576519582752784426),(249,851278747542053002),(250,11584848044704326213661),(251,7627097208897392872371151748735037),(252,576493191252230170),(264,1139544860908855483),(266,576478346570055702),(274,38690238400125353480118301),(276,12886204473),(283,1441187618913386528),(293,563012083009781840),(296,8043618185727237677083),(299,576524531696156754),(300,1040445326933483655),(301,66528239034471),(302,563016481593196636),(303,139104463233243),(304,11806479192865622130720),(308,563013732679901244),(311,563016481593065532),(312,576493741612089370),(313,544971292731113504),(317,1522279352455815186),(318,28455182449),(319,11806461178465904492561),(322,133606166733018),(324,563012083009732650),(327,3514715),(329,576496490458251296),(330,576493741612023834),(331,4722722284834474082321),(332,4722884429816101527578),(333,66528037625912),(336,70376865202232),(339,856725237389638869256136818714),(347,12953501750),(348,32040223802813787805122570),(351,139104395591825),(355,1522279351851835410),(359,4722776342873476685846),(360,16980525265),(362,921139219441970303187357696050),(365,7084369466306188484638),(368,86445058993852977741291542),(370,12765628834750780792858),(371,127008291553487),(372,105562780213279),(377,114852675792886373519155245),(389,10551803340134145040398),(391,139100838690973),(392,981884780364947479),(393,102258943934521),(398,11806479192865622130736),(399,10551947470165694996502),(401,15705358563),(402,16242229475),(403,16242262243),(405,7084198304778652606528),(406,33853944816827836330737698),(407,576496490189815840),(411,13208413754460270542886),(412,96718788228419618215272465),(413,16980254908),(414,139104396075196),(422,129758144512209),(423,104576031409769848825667615),(424,7084401006900703273116),(425,1581110),(431,864793395250806841),(432,864791194616930334),(436,927847088569040953),(440,96718677800160054364004384),(442,111225898279994890541080593),(443,307042076882518938999410982946),(444,12765628834200420999194),(448,1094501717876883664),(449,1135040712532615378),(453,63144820487807105766540395606845128760),(456,539804123671144490680659329056),(457,13577312602188029632529),(458,86441553675610017862246425),(462,8855148803290908991518),(468,725149913113395248),(469,8855419042361449373723),(471,886434588447054839993682411584),(475,11693206324639258850398830625206598190873434079250),(484,539804123892523426262806691871),(485,13724936103172250435636),(487,1094506666618839238),(488,539804123892523433964757057568),(493,133605428519114),(498,124528251687765580307496985),(499,96718788228419618752159773),(501,16980541628),(505,3408064),(506,7084261323835139424286),(508,199027308986435),(509,1135009371148263485),(511,11806780964277292818463),(512,13577348635934797389872),(513,14351864145614343323654),(514,13651153631026661179442),(515,14499438098204019736582),(516,9335137998015349252265),(517,14315123789751604543522),(518,70730204092622452745166912),(519,14942159955973048975366),(520,15089733908562725388294),(521,15089887040847405711394),(522,3449143),(523,1139544312562639036),(524,3514655),(525,3547451),(526,8634112156672665083962),(527,1932087675817869326),(530,3449113),(531,96718788228417418722279441),(532,3383583),(536,1747451636638875714),(537,8855301913037278863424),(538,14499591230488700059682),(539,12765556771658043711519),(542,3186983),(543,85770296516636),(544,983070),(551,11806479192865622065184),(552,16980525291),(553,3186995),(554,1094504467595583658),(555,12214345785),(556,3383607),(558,3547447),(560,3383611),(561,3416379),(569,3547457),(574,1837523629186285634),(575,123616834470152191827386402),(578,3481935),(579,3514703),(582,13356005721448725102666),(584,16309379291),(585,931003453578122858288237723704),(587,1080944184179867760),(590,132505916383377),(596,3416427),(598,3481963),(602,1324114368224616471),(609,3416435),(610,3449203),(615,96718788228419618752167965),(618,3449209),(623,139104396034256),(627,299613227610234528381664591906),(629,16980541676),(630,14020088512500852293692),(670,16980525297),(700,13892698247),(701,72846488431799445993488416),(703,6715425585332478287929),(711,9298140900131283918875),(717,1139543212648267957),(726,123615100291544634567647238),(730,11806479223652350337056),(810,1094504467595583690),(811,196819561537571),(813,2629919),(818,1094504467595583709),(820,14020088508102268911676),(824,10551893412126692425745),(825,16175038624),(826,72539681625892216029675560),(828,3481959),(829,1286289),(831,1058466873409683663),(832,131956899332294),(833,15503843470),(834,3547423),(839,13893157006),(841,11437526296992653131814),(842,777500098112323837167787278395),(843,2629947),(844,995401079087382592),(847,139104597450972),(853,122407096840658888262115334),(854,14698561690),(855,4464634519132641361952),(856,132506923581647),(857,3416445),(862,12214255646),(863,1085494517078286505),(870,8486340029205837258813),(878,3481969),(879,139103993348315),(880,132502963200081),(893,13208413754460270772294),(894,1139543212648317098),(898,16980476092),(900,13651108582383788974135),(903,139104060407989),(904,11585073225236054728730),(911,13208386729564038815782),(913,12885426206),(915,3449191),(916,14161666190),(919,7084252354570109820987),(925,132505044336838),(927,1765440743427858438),(930,139104597270716),(932,14765260945),(933,14765531281),(935,98967590600824),(937,7505387856700126030729720984199195),(938,96718788228419618550841369),(939,132506722107595),(941,13355924648408021327914),(946,1099011914909311159),(947,1085497266528444587),(952,15772377298),(958,120960977551507),(959,1044962122311000233),(960,37783396492972694656450592),(962,8966135548799832473746),(968,15772434602),(969,810742502202261534),(970,1094503917571063974),(972,12322906976431257542726),(976,1080950782457413665),(978,134156727894235),(979,819740898450939932),(980,247604330274300416515931127814),(981,11437499272096421175318),(983,16980517052),(988,16309248154),(991,94911671576630870917136428),(993,1914089222441812010),(994,1058466873409659027),(996,132506990280849),(997,132506923524266),(998,117570471175457090184601610),(999,792729752825872427),(1002,13872496542763753201720),(1003,4125806661722910743014263376384913609589063714),(1004,120410483171473),(1005,14955417426364607916704153666395979791),(1006,8855419025868774957083),(1008,1085494517749383337),(1010,1139540462795194525),(1013,131956899332303),(1014,1085494517749637296),(1016,1139532216457429020),(1018,139104396034255)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c1e782d90705 0xb6016801d07ba 0x34429180190d5d 0x51418b8227043a) (w 0xd340a9827503e2 0xeec1b1845503f6 0x22c1bf83ef0642 0x16c016853708a2)) (q (w 0x147200ec535003a 0xb2434a402d8446 0x41a02dc3bb009f 0xf841a0853106d6) (w 0x2a042c3d304d2 0x2141dd83bd009e 0x106c17c85210a6a 0x64c27084d10362))) (q (q (w 0x13e00e852f005a 0x80c042c0cb0a45 0x13e0168521009e 0x55a07dc2270a39) (w 0x2a07fc0ff0592 0x115c0c4819900b6 0x9c404382270a3e 0x16e0d8841b0a6a)) (q (w 0x19ec298837509f1 0xfbc28b836b070a 0x12dc02d81fb0402 0xb429080310326) (w 0x14dc07f809105f2 0x87428e404f809e 0x13e027808480b7 0xe141f7823d0735)))) (q (q (q (w 0xff429b85310576 0xbe4027806f07ee 0x12143cc404f8a6a 0xab434081db049a) (w 0x6207fc38907fa 0x148c29a800d01f6 0x8cc114851881f7 0x13e40fd804100ba)) (q (w 0xaa415e833b01c6 0x121407d80d1062e 0x99c0d881db08e6 0x14bc018804f0a52) (w 0x148c0378305003a 0x115c05b405b80b6 0x14841018087044e 0x16c29b83f7005a))) (q (q (w 0x17606880850a6a 0x145c28c8041025d 0x1d2c07780eb09f2 0x174339406f81a2) (w 0x2c104826e80bb 0xbbc18383810a2e 0x148429a82bb00ba 0x16c29b804f005a)) (q (w 0x3fc256809a80bb 0x19ec27c83f703b6 0x14c41b682250a2e 0x16c29b83f700ba) (w 0x1484027852904ce 0x742978535005a 0xef4134404f8062 0x3c3a5852280b7))))) (q (q (q (q (w 0x11f420087a508fe 0x6941dd83c509f2 0x96c15682ab096e 0xdb412581930542) (w 0xa4429585250a36 0x7419180310a5e 0x14b429a834307fa 0x8640d4405d809e)) (q (w 0x86c1f683b3076a 0x26e1dd825a810b 0xc8c2968535010a 0x14dc182801d009e) (w 0x562042c53100ba 0x1d940c884f90cf6 0x12dc00c83bb0726 0x148c0c982a104b6))) (q (q (w 0x17429b8305010a 0xff400e83230062 0x14b429a85310686 0x11fc1d4405d809e) (w 0x11f40fd8523062e 0xc141f5821105a2 0xefc37d8537049e 0x1c9c0d283bb077a)) (q (w 0x146c0de82a104b6 0xff4018852b0a4a 0xc6c29a85310686 0x13c296805d0016) (w 0xd6a042c01d0a5e 0x11f4209836f026a 0xefc25686fb049e 0x76c39381a5024a)))) (q (q (q (w 0x14840de82a104b6 0x174005831b010a 0x146c29883fd0686 0x74297852b0a4a) (w 0x14d4027852d0062 0x80c16983e280bb 0x6240c281d909ce 0xf4c1798125074e)) (q (w 0x13442708727098a 0xef40c981bd04ae 0x137c29b83f702f6 0x149428d800b0636) (w 0x21629a852d0a56 0xf84075c36b0261 0x145a07dc3f70406 0xbbc17a867301de))) (q (q (w 0xfdc07583de81ff 0x71427340eb8a6a 0x86c075851f01fe 0xf4c17980fb0a46) (w 0xaec292851b0332 0x64c27084d100ba 0x74297852107ee 0x3ae29a804f0a5a)) (q (w 0x1bc291819b04c1 0x14a4007867301a2 0x11cc07583bb0f4a 0xa4429b83f70362) (w 0x148404285350646 0xc4027805d0576 0x13c26f801d0a5e 0x76016805d0576)))))) (q (q (q (q (q (w 0x2a016c2b903d9 0x1042e240318f2a 0x10430f404f8a02 0x1ec00e405d8a26) (w 0x21615a82a280df 0x2a075c3b90015 0x1c00540fb8cca 0x158c1ce83f4800f)) (q (w 0x65a083c36101ff 0xc742b0412982f2 0x13e2097c5630aee 0x146209cc4fd01b6) (w 0x4e609c80e501ba 0x17820a2c3af0bf1 0xa20a5c5e50df6 0xa609381890386))) (q (q (w 0x2a0acc2c90015 0xc84005415d879a 0x5de1cf832682c7 0x8ca0c8c15b0471) (w 0x56c1eb419b82b6 0x6a60ad83d88347 0xf520e2c15b07a5 0x56c1c641d982b6)) (q (w 0x8160ad83e083d3 0x46a103c15b0469 0xe7c192411b82b6 0x60e0ad81828413) (w 0x6b2105c3830015 0x56c0c941ad873e 0x6660ad81988327 0x6f20d8c15b0361)))) (q (q (q (w 0x56c0df41bd82b6 0x7060ad81c0837f 0x7e20edc15b03b5 0x56c10a41f982b6) (w 0x50e0ad8142841f 0x1d52108c6550015 0x674005421382b6 0x8560ad8338833b)) (q (w 0x2a10cc15b04ad 0x56c13842258f0a 0x8ce3dc800a8453 0x61a11ac15b0525) (w 0x56c017418782b6 0x8e60ad8294805f 0xa5a11dc15b084d 0x56c249423d82b6))) (q (q (w 0x92e0ad82988483 0x2a00dc39f0035 0x56c15042538922 0x98e0ad82ce84af) (w 0xb4212fc39f04bd 0x1c40054271873e 0x2d60ad80b480e3 0x2a007c00f0015)) (q (w 0xe7c29e427587b6 0xa2e0ad832e8503 0xeda146c15b07cd 0x56c0dd429382b6) (w 0x2860ad80a08377 0x133a069c15b01a5 0x56c074429582b6 0x7be0ad81ee81d3))))) (q (q (q (q (w 0x47a07bc39f01ed 0x56c05b411f82b6 0x2360ad808c816f 0x2a14bc15b0721) (w 0x105c0054285850a 0xa660ad838a8017 0x1aa032c15b00c9 0x56c04f406b82b6)) (q (w 0x79c0a48236813f 0x70c0d9840b03fe 0x56e20d8473038e 0x1d6a078c0f10bc9) (w 0x17d42f885ef0636 0x11a422c87aa838f 0x76c18d87c283cf 0xa761a1871e846f))) (q (q (w 0xa7e2e0818901ed 0x1702150c1890305 0xdac102421f843e 0x174c22b817a8557) (w 0x14043a585c0855b 0x6405b80df01c2 0x8041178305003a 0x175402585bf0a7e)) (q (w 0xadc2e040df855a 0xd4c00c40df81be 0x32070c5d302f6 0xc5c07785c10032) (w 0x3642e9830904e2 0x3842ea867b0a02 0x37e28f855f01be 0x2a607380a90329)))) (q (q (q (w 0x1af206fc0b101bd 0x14fc1a985c101ae 0x39410f40d78cf6 0x147c28080d90abe) (w 0x80c05b40d781ae 0x3862df80d70baa 0x772072c0d70019 0x392073c30701de)) (q (w 0x1842e980e10612 0x18607385c10032 0x13c04682230b7d 0x169406b822b0abe) (w 0x39602086bc81c3 0x19ec03080e10b8d 0x31c34281b081c3 0x35c0ac86ad0122))) (q (q (w 0x384054855f01be 0x171433d850101ca 0xaec091406180c2 0x80405b40a987de) (w 0xe1c18280a881af 0x6e425a81b68153 0x674038823281c3 0x39626281bc80e3)) (q (w 0x66a073c1cb040d 0x17fa0cac1b108e6 0x7a20cdc3fb0e5e 0x29400f419d8552) (w 0xfec2eb401f863e 0x88c2ec419b8336 0x45c37083f8836f 0x7040df84870952))))))) (q (q (q (q (q (q (w 0x6e61aa82450486 0x15940e08041083d 0x141c12282430456 0x180404381b902f2) (w 0x87e11585648373 0x7c301826b0e75 0x91429280db00f6 0x176406585ed048e)) (q (w 0x87c0dc82550096 0x3b4094401f810e 0x72402f41298582 0x42410e85ed01a6) (w 0x10b42178425090a 0x141c02080d902aa 0x90c292806f0252 0x70c016405f848a))) (q (q (w 0x8ec146820102d2 0x118c23485ed042a 0xc2c2158429043a 0x35411185d90126) (w 0xe00186050082 0x141c0bc837d0f91 0x182402f85450006 0x8742f64003803e)) (q (w 0x984014844e805b 0x2ec073405f8406 0x91c12487088177 0x3560b186b081a7) (w 0x180c12a82770e75 0x92406a81890056 0x180400f8609048e 0x10da001c1b70006)))) (q (q (q (w 0x16aa00fc247048a 0x8ac2d540038006 0x19fa001c0030aca 0x141a015c1590602) (w 0x45c02082a9028e 0x151401586010232 0x11cc00f828d0c06 0x12140e081b1051e)) (q (w 0x1594122824303b6 0x176410e85ed0456 0x76a015c3410446 0x90c01583330cf2) (w 0xae00186070492 0x34a06ac01f043d 0x6dc01580d381ca 0x34e06985d88057))) (q (q (w 0x16aa015c02b0b55 0x72c30740e58446 0xae2d5802b005a 0xccc08b805506b1) (w 0x76c3938485095a 0x9241228243037a 0xac30480030c0e 0xd0415a8396805b)) (q (w 0x90c0de87270666 0x76c256835906d6 0x181c01586090492 0xb430082450006) (w 0xae06d85248007 0x15e200fc28f003d 0x394069402d80ae 0x1c9c37d860e80ab))))) (q (q (q (q (w 0x181c1248243037a 0x1f9202bc0030c16 0xa34073854503f6 0x72c11585650056) (w 0x183c2d5821d0bda 0x11cc25683f906d6 0x3942ec81b103b6 0x176400f85648057)) (q (w 0x7e111822b0382 0xa3c06a80710c05 0x88c2ec81630382 0x6bc2d5805700aa) (w 0xac00f860280ab 0x76c256848d0c22 0x92412280550c12 0xe2d580030c16))) (q (q (w 0x16ac00182270b85 0xc408e80868007 0xc40b08790803f 0x33c00f81630242) (w 0xae0b18790803f 0xf22018c2d9003d 0x156062805d0d5e 0x135423481d907fd)) (q (w 0x1bc02a842d0852 0x3b400c834100e6 0x89c3bf822b00c2 0x8fc0f980d1042e) (w 0xeec0d581fb03e2 0x54c387831701d6 0x3ec018808b07de 0x84401c834d04da)))) (q (q (q (w 0xae015816306fe 0x7e00f82d90415 0x28c063402b8056 0x37414540318086) (w 0x196c0c8403982e2 0x3642b14055818e 0x15e09c85230a0a 0x17601581630dbd)) (q (w 0x173c32583710bc9 0x7a045c64d0bf2 0xd1c0e2401f80ba 0x17e407880b680bb) (w 0x28c0d982288147 0x173c07885e5041e 0x2440658087044e 0x2ac3d085710166))) (q (q (w 0x28e16586ad015a 0x143a055c1e70529 0x179405080d90cf6 0x15c405186290096) (w 0x772056c5310162 0x10404640b3860e 0x8842f2867b0a1e 0x28c31480b30c36)) (q (w 0x17e4058857101b6 0x14c405685cf0436 0xeac10180b4815b 0xeec0d140b38bca) (w 0xc2426a864b07da 0x2d4326842d03f6 0x17941d580b3072a 0x33c2e781c90096)))))) (q (q (q (q (q (w 0x34407785310bf2 0x15c40518629015a 0x1bc10740ad8162 0x1f743d080cf0b9e) (w 0x2c405680a30ae2 0x1600180048147 0x1042056c003081d 0xc21840b38006)) (q (w 0x316001847c816b 0x101a069c0030805 0xc35540d58006 0x37600185ac81b3) (w 0x272072c0030f99 0xc053409d8006 0x1b6001806c814f 0x4da075c0030fb5))) (q (q (w 0xc14940ef8006 0x30e00180c281f7 0x11a084c0030281 0xc03240478006) (w 0xe001803e80cb 0x25201fc2230091 0x24c11c4049817e 0x175c12585c0812b)) (q (w 0x9e4028812c822f 0x178c1b8864480a3 0x46632385cd0bee 0x3f2028c051010d) (w 0x14408080510f8a 0x56417540518efa 0x40606785d481fb 0x47611481b3041d)))) (q (q (q (w 0x29a090c0250571 0x8c04780670022 0x1c4434b80e68023 0x73c0d382068047) (w 0x2942eb40678796 0x354040408f8be2 0x29e21f85568103 0x32c02c867b00ad)) (q (w 0xcc32940578162 0x35607c81168067 0x76201fc03f010d 0x1ca416e41178532) (w 0x18e05680628253 0x6a206ec04501b9 0x4b61a0842d09aa 0xa209bc0ad0889))) (q (q (w 0x166c3c940298462 0x64c234805e8283 0x1f2202fc1bf08c6 0x80c017414782f2) (w 0x1ac06941538aee 0x17242e680b504ce 0x2d60e084190062 0x1bc11e867b0a05)) (q (w 0x55403782e082ab 0x70420c82270b7e 0xc4c0bd4155810e 0x13e0a3804e82c3) (w 0x89c0a3c06f01bd 0x1bc2e04191810e 0x5540c882628347 0x1c3c1a8415580ae))))) (q (q (q (q (w 0x5f41c2867b057e 0x19cc113800b062a 0x6460fd87ae82fb 0x69e11385bf01ce) (w 0x83c0c1804500d9 0x89c2df806f0236 0x69c2f585b50626 0x106401881b108e6)) (q (w 0x21c2f485d70382 0x115c146406d82aa 0x1842e081558a7e 0x122416341a780de) (w 0xb9403582d3000a 0x69a002c267069e 0x1b41318087044e 0xc5a036c1b108e6))) (q (q (w 0xba402c82c1060e 0x1b605f806d01a2 0x36e2f880db0a51 0x171c0e583110181) (w 0x18b406d8087044e 0x1b603685dd0be2 0x188206dc03b0d05 0x176c30f85c506e2)) (q (w 0x5ec2f541a78bde 0x2320bdc5e906be 0x69c0bd80db81b6 0xa0406781b108e6) (w 0xacc3f641a780da 0x7fc0b2412b8256 0x34c05680e904fe 0x2dc0fd800a81a7)))) (q (q (q (w 0x17bc0d380cf06d2 0xa140be400b80da 0x241c2870e81d3 0x8b435f80a90256) (w 0x2fc12a828501d2 0x1fb2004c00b034e 0x95415982a502be 0x3a60ba87e08017)) (q (w 0x2da005c00b0459 0x188410180cf06d2 0x2403685ef0bb6 0x4ae1f285208013) (w 0xad439d82830af5 0x57e2eb85e906be 0xec00c816700a9 0x29415a86830fda))) (q (q (w 0x1d5c096839480ab 0xad439d801d0032 0x57c02a85c10bfa 0x26067800904aa) (w 0x1b430980bf0015 0x4ea004c009019e 0xba4036803f017e 0x3b418740098012)) (q (w 0x1bc33d82e08017 0xe420c8503007f 0x16fc1af85e50382 0x1540a3826280ab) (w 0x1eaa02ac009019e 0x33c2e381cb0622 0x177431681b108ba 0x134341405580aa)))))))) (q (q (q (q (q (q (q (w 0x21c01c8503009b 0x4b601c862880db 0x21c096804d0a11 0x13631685c70396) (w 0x148a02ac05700a9 0x33c34285c1072a 0x4b62eb85f10362 0x173a02ac05500ae)) (q (w 0x33c131813b80de 0x51e00485e50c52 0x4da0afc00b0a11 0x6840c180e100fe) (w 0x99c0b5816f00d6 0xd7c2f1827301ce 0x11cc2ef85e90b7e 0x6c4342803108ba))) (q (q (w 0x4de1f984a90106 0x140b2c06f0b99 0x2940468263008a 0x1a140188083026e) (w 0x12a40e0828f0362 0x7ec0af400587e6 0x39c01c80530c5e 0x18b42e381cb06e2)) (q (w 0x6c423980bf0bba 0xa5a018c147019e 0xac0678031000a 0x15419880bf028e) (w 0xd7c03685e4800b 0xae06780050012 0xc603080d70a7d 0x13400280db0055)))) (q (q (q (w 0x160048005019e 0xa9c172848b04f5 0x7c03e81650166 0x98c14780450086) (w 0x3e42e081c1011a 0x17c42c280550bde 0x36c00285d7011e 0x1600285f10bae)) (q (w 0x12004c3090e91 0x7f405b400580ae 0x106c26180290fae 0x6c41f9816b02de) (w 0x174c32581890212 0x194a00fc6350b3a 0xae31a85d300be 0x5bc02180450185))) (q (q (w 0x10e084811b02d6 0x1160288259010d 0xaec1be87670f95 0x33c05f8005045a) (w 0x7c1ee802a809b 0x5ea00fc61f0bd2 0xae0678005027e 0x804028c457016d)) (q (w 0x1bc15040538a7e 0x7c01580df0396 0xcc41aa80cf009a 0xae0c580ea803f) (w 0x58c026c0cf00e1 0x11200fc005003e 0x1400f827705f2 0x1a640cd84ec803f))))) (q (q (q (q (w 0xb7c17782fd05f6 0x10141618770808b 0x6f4262813f0bfe 0x17040c485fd000a) (w 0x7c07c801f0bae 0x1c400f80f880ab 0x15c002805502c6 0x15540c481f4803f)) (q (w 0xa3202ac5e90ba6 0x11a40498201023a 0x5742bf406d8326 0x20e1f783ed070e) (w 0x48c2bf815d0d3d 0x20e17f80e90106 0x2ce08d80dd041d 0x142061c25f0009))) (q (q (w 0x30c0cd80d7819e 0x160401585da8187 0xa840c1811b041e 0x64015c06f0172) (w 0xb7c06180db81be 0x32061c0cf000a 0x106c02a80dd86be 0x1417d80cf0362)) (q (w 0x152c037804281d7 0x7ac10080530a76 0x30c06b80f101d6 0x1416f80db019e) (w 0x16c2ea4043819e 0x14e0cd805501ce 0x37c01981cb0055 0x10c045811900a6)))) (q (q (q (w 0x64c0d884690836 0x7c00282df0186 0x48c3a7402b819e 0x20c38783ef0af6) (w 0xbec15d80e9070a 0x10c0cd80508087 0xac06780bf045a 0x16040084043800a)) (q (w 0x30408d820f003a 0x2e4030801900de 0x70421184190086 0x1406782df0326) (w 0xbec06e85e88023 0x30200ec0cf000a 0x1b43d3804380de 0x1460c9846902aa))) (q (q (w 0x14403084570085 0x63a00ec0cf003a 0x114c07080f30002 0x8340b7840b087a) (w 0x9cc07381bb0b6a 0x17a42df835f0bd6 0xac19885df0b02 0x11a404581bd082a)) (q (w 0x7406780110326 0x67c03480fa8003 0x7d40bf85c90afa 0x1e9c093809300da) (w 0x10640cd80b7046a 0xae0d8841b0382 0x18401981cb0085 0x22c08c80010056)))))) (q (q (q (q (q (w 0x4400e819308d2 0x2f2000c0cf003e 0x175c0c4801180de 0x148a00ec0cf0b82) (w 0x8f4282402b827a 0xac2a180ed00de 0x175c00282f90ce6 0x70420c85c10bde)) (q (w 0x1702019c001019e 0x400e40118022 0x260768008803b 0x14140c3809101f9) (w 0xbec01585430012 0xa22004c5c10bae 0x2cc0f2849f021a 0x16140378011041e))) (q (q (w 0x7400485ff0b82 0x70420c80330bf2 0x42eb85f70bde 0x33c00f80050662) (w 0x2613582748003 0x400282b505cd 0x7c00081770fd6 0x4417c80088023)) (q (w 0x602b8001000a 0x3ba002c2010129 0x4c0f7835900d6 0x21a004c263011a) (w 0x1fc417640118f9e 0x60200ec0910126 0x33c2e9402b8586 0x274311840a8067)))) (q (q (q (w 0x89c2e94043814a 0x55c316405180be 0x61407d8091014a 0x8641d382c3031a) (w 0x6f4262859d0c6a 0x4d40a7835a80a7 0x16e140865280ab 0x1554184837f07dd)) (q (w 0x1ae2f481fb0402 0x1ac11a80290065 0x6c420d85e90c6a 0x19ec2aa402986aa) (w 0xa401c82950a26 0xa60c984690bd2 0x7bc00980270159 0x7840ef820f018e))) (q (q (w 0x41426682d5031a 0x10640fe81ff0826 0x9e0de84c50382 0xd4132801d0c59) (w 0xe8c16b80fb0ea6 0x14d416a8067031a 0x14c0d2847f099a 0x18d40928027046a)) (q (w 0x64c23486530b3a 0x131439381c1051e 0x9a00ec31b037a 0x7405b828b02de) (w 0x12a401486450636 0x194c02d864b07e6 0x18d42ce863f0bd2 0xf4063401d8002))))) (q (q (q (q (w 0x1e403b8065015a 0x41420581730006 0xc1a482568007 0x7fc29b81d50516) (w 0x18dc2f5838903fa 0x10640c984690b42 0x75429b40278382 0x1eaa013c027016e)) (q (w 0x9c320402980de 0x9e00e80010502 0x75404382270a3d 0x89c03040338396) (w 0x5441bb4035810e 0x7440e982310802 0x64c25b829b00a7 0x9c2f285810bbe))) (q (q (w 0xd5400085e1003a 0x19618980b680b7 0x8c4200836f0f51 0x12dc0e581d103a6) (w 0x1942c085df0326 0x177401f811480cf 0x140c21a87450886 0x5ac0b783bb0782)) (q (w 0x19c14582410072 0x107414e814b002e 0x1940fd805b0bc6 0x177c2c085e10bca) (w 0x64c2688027003a 0x6f439381c10832 0x14c296403f8002 0x754298852b0a36)))) (q (q (q (w 0xc24064405b86aa 0x14fa032c54d0a5a 0xd240014067819e 0x7642ca86310a62) (w 0xc241f683bb0faa 0x11a4014806500ce 0x70420c819309a2 0x8040fd81bd082a)) (q (w 0x16c14581ff03fa 0xc2a02dc193096e 0x70420c80050242 0xc5c1b5819c80cb) (w 0x73418480ed035a 0x5c40b584f900ca 0x14c4295852d0686 0x7540e88193096e))) (q (q (w 0x634031406583a6 0x3d40a480250026 0x140bf830b03ea 0x6c420d81c10832) (w 0x2dc0328234800b 0x9c00e835500b6 0xfc202dc03f0002 0x1004184836b0136)) (q (w 0x18e298852d039a 0x1bec032c0170e7d 0x8c40314067886a 0x7ec0c984b703aa) (w 0x19419940638402 0x5bc14e831b086a 0x153c29d854b0686 0xa032c0f10d9a))))))) (q (q (q (q (q (q (w 0x14c433d850f02da 0x142a035c5950c62 0x1ac01c829b0cf6 0x64c234802900ca) (w 0x1c9c20a81c10832 0x7fc0fe8201037a 0x19a014c0630516 0x14b418d829d00aa)) (q (w 0x14bc298852b0a36 0x39c0e881d503a6 0x16c01480b7046a 0x11a4013801d007e) (w 0x12a40de87270326 0x6a014c00107e6 0x19040c984b700a6 0xd5432685a10c6e))) (q (q (w 0xfc0738100807f 0x40c98469003a 0x1ea201fc0270052 0x168431b81cb03a6) (w 0x17ac0ff81fd002e 0xc6c37d829d0036 0x6f439386410c8e 0x5ac3d4401b8c9a)) (q (w 0x8d407381d103a6 0x1bec00b801b016e 0xfc323831b053a 0x190431b85a10c9a) (w 0x6f423487270052 0x9c00e80010326 0x7b40a480028037 0x106c0e08419014a)))) (q (q (q (w 0x33409382030362 0x64c234821304c2 0x144c0b48002803b 0x7431682fd093a) (w 0x142aa85350426 0x17a40668261024e 0x11a41c486350b3a 0x760e084190326)) (q (w 0xd5400e81610035 0xd0432b40278036 0x53c2968399065a 0x59c09381d506d6) (w 0x80c0668261040a 0x741de85b5004e 0x6f423484e10e4e 0xe2400d80010326))) (q (q (w 0x73c001401d86aa 0x12a402a8535024e 0xfcc05b841908d2 0x3340e081930636) (w 0x18fc2f486450406 0x6c00086350b3a 0x2da001c01d0712 0xc0b082030066)) (q (w 0xd5402840038036 0x762f480870c6a 0x3141a2811f0665 0xc6c134809f0786) (w 0x49c00e864506da 0x33405b86dd0cf2 0x17a4325820304fa 0x7631a859d0c7e))))) (q (q (q (q (w 0xef42f0825b0bc9 0x1401a80a6804f 0x80c05b81cb07ba 0x19d2002c0cd003a) (w 0xc6c10c805d05a6 0x53c002836d0c76 0x138409381d1040a 0x33405b826f09a2)) (q (w 0x9c10183bd0326 0x6c0008003003a 0x8e412f808e8007 0x1bf4099833d03f6) (w 0x400185d70412 0x6e067829e800b 0x7604882ed011d 0x72013c69907dd))) (q (q (w 0x3ea00ec08f05f6 0x83c1148069030a 0x7401581568053 0x6b2015c091011e) (w 0x23c04985430606 0x10342f740338bae 0xec1dd80850e8a 0x78c0ef80c701ee)) (q (w 0x17d41ac823704ca 0xfcc25481c10832 0xd60fd85f7015e 0x71a013c0270bfd) (w 0x241328357010a 0x31c01d802705be 0x7ec01a836b0066 0x70420c83890bae)))) (q (q (q (w 0x405783f30952 0xc2ff80050bee 0x131401585d68013 0xae1f984a9037a) (w 0x2bc2fb800901aa 0xc2ff8001000a 0x21c11381a2800b 0xcac2f74009841e)) (q (w 0x742a182770fb2 0xaa4004808f0126 0x17e41a185d703d2 0x64c25b85f50bfa) (w 0xc2ff8001000a 0xdac38285fe8013 0x8e40998364803b 0xdac019801d03f6))) (q (q (w 0x17fc2eb82090012 0x42004c0010006 0x46200823702ce 0xb4c113806f0169) (w 0xa9c12782e5010e 0x5c14785850bde 0x1c9c2fa8343066a 0xac10781c1037a)) (q (w 0x1a3c2f880af0bee 0xac063803b049a 0x17dc05781c10832 0xa409281d8802f) (w 0x9c1f481fb0776 0xdac00b82df05f6 0xac063803b0022 0x17dc0a28335021e)))))) (q (q (q (q (q (w 0x10643938009015e 0x6f41a184b709a2 0x142fc81930382 0x175c2f985850bfe) (w 0x400185f50bfa 0xbbc0f08036800b 0x2441de825d040a 0x38c15481308013)) (q (w 0x99413b85ef0082 0x1274176836b0a0a 0x24c02285430012 0x17f42eb8091011e) (w 0x704243819309c2 0x2600081bd098a 0xf4415a826d0545 0x17c40a185430cf6))) (q (q (w 0x64c27085d7017e 0xec0d8841b051e 0x460e08419018e 0x12741cd819b0555) (w 0x21c28282c102f2 0x5e1ee85ef0ce2 0x11400b82b50215 0x24063803b0022)) (q (w 0x13842fe8005077a 0xc0e084190326 0x141de85f50866 0x6c00080030bfa) (w 0x175c2fe8005077a 0x32001c0010006 0x1618485e90626 0x7ec1f781f707d9)))) (q (q (q (w 0x163c00280488013 0x460678250800b 0x1fc02181110d25 0x3040a681fd03c2) (w 0x162c13981cb01ce 0x10540c98469014a 0x18b43128011037a 0x160008005014a)) (q (w 0xc008c15902ad 0x24400840178bd6 0x3f2008c003000a 0x24c008855705fa) (w 0x2440018005002e 0x4603d8520800b 0x21c11380178b7e 0x21a00dc005041e))) (q (q (w 0x3940ad401d805a 0x83c0d88039007a 0x174c0508534804f 0xa600d862d019e) (w 0xdec05d804f0459 0x72c006402b817e 0x17341bc85c4801b 0x894161800d0b8e)) (q (w 0x3c003802b0646 0x1d4147819308d2 0x83c0e08419018e 0x1e0008003019e) (w 0x1a006c03d01a5 0x552003c0010fea 0x24296402b80c2 0x1ec26884b70276))))) (q (q (q (q (w 0x64c23480e7041e 0x64c234800f0056 0x1c0018001019e 0x26002801b0052) (w 0x1f4010800d008d 0x18c42e780a3092e 0x7400982910b2a 0x172c03d852c801b)) (q (w 0x64018400f841e 0x11c01281f8803b 0x7403e8027036a 0x93419b86fb0652) (w 0xec03a82910252 0x341a186570026 0x11a40e08419018e 0x6f4393820f0326))) (q (q (w 0x1c00480cf001e 0xa400d80050002 0x175403d8536800f 0x1c10780cf0013) (w 0x75c1914007800a 0xc003815900e2 0x83c0048001019e 0x2da002c005019e)) (q (w 0x29406785d3023a 0x142f482030c5a 0x19cc18a812a800f 0x41408980d88013) (w 0x241d5816f0376 0x17842ee820d060e 0x72c07385df0b02 0x124128827306e2)))) (q (q (q (w 0x260c984690b6a 0x15f403480250101 0xdc4114823903aa 0x4c00b820304c2) (w 0x1064004820f018e 0x33c0c981c108d2 0x1c00180050002 0x83c04880030466)) (q (w 0x1e06785bf0022 0x1c1018019016d 0x160968005019e 0x1e002800304a5) (w 0x1400383230099 0x602b80010006 0xe0e883c7022d 0x15c2002c409010d))) (q (q (w 0x64c23440078536 0x158c2b680070176 0x15840a981af06c2 0x6bc06580010ac6) (w 0x15c41bd8088800f 0x15b2004c56d0536 0xb0409c400d8536 0x3440ca8167032e)) (q (w 0x342b8800f8406 0xd842b180090aee 0x42b08007035e 0x1102003c0b10196) (w 0x1e00380cb0002 0x14e2004c0b10ac1 0x7ec10085770016 0x15ac01780ff00be))))))))) (q (q (q (q (w 0x15d416d85610ac6 0x32c00f8355035e 0x2e02b80b1000e 0x502006c7810aed) (w 0x340548309000a 0x40c3df40058aea 0x2b4222844d01c2 0x11642308693002a)) (q (w 0x8c2348099012e 0x14e410082950156 0x15d41988355000a 0x158c02b81890ab2) (w 0x6bc2ba82db0ac2 0x2c0658007003e 0x2c403940058162 0x1400380cb003e))) (q (q (w 0x32c0008560800b 0x2e0658000800f 0x42b140098012 0x4391400d8196) (w 0x80429c40118196 0x2c4083802f0cf6 0x6bc00480110002 0xa1c27540138196)) (q (w 0xc240cc83170776 0x34402c83610aea 0x32c00081af0026 0xd2c12b40138162) (w 0x9a423f82d7018a 0x4bc10180030cd2 0x15bc2ac856b0aee 0xd842ba85630ae2)))) (q (q (w 0x1acc00481af0002 0x134423480cb07e6 0x2c400980050326 0x40c8802e8007) (w 0xc0d780110196 0x54a002c0570162 0x140d780cb0002 0x260588009001a)) (q (w 0x41b0800f0aed 0xc00281af0196 0x2c400480070022 0x400586bc8003) (w 0x4b019e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h95 h97 h107 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u112 (R u108 (R u107 Z2250 107) 108) 112)
  have u100 := (R u112 (R u108 (R u107 Z2254 107) 108) 112)
  have u124 := (R u112 (R u108 (R u107 Z2255 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2256 107) 108) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1503,(R u63 Z3273 63),Z4079⟩,⟨(R Z536 u43 43),(R u102 (R u98 Z1936 98) 102),Z3670,(R Z536 u43 43)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u102 Z2364 102),Z3901,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1236,Z2788,Z3985,Z1236⟩⟩,⟨⟨Z194,(R u127 (R u95 Z1592 95) 127),Z3424,Z4113⟩,⟨Z632,(R Z2006 u111 111),Z3784,Z632⟩,⟨Z964,Z2525,(R Z3924 u76 76),Z964⟩,⟨(R u18 Z1293 18),Z2921,Z4015,(R u18 Z1293 18)⟩⟩,⟨⟨Z309,(R u95 Z1640 95),Z3498,Z4157⟩,⟨Z725,(R u112 Z2057 112),Z3833,Z725⟩,⟨Z1065,Z2647,Z3945,Z1065⟩,⟨Z1394,Z2969,Z4035,Z1394⟩⟩,⟨⟨Z387,(R u34 Z1802 34),Z3589,Z387⟩,⟨Z789,(R Z2297 u61 61),Z3873,Z789⟩,⟨(R u95 Z1166 95),Z2736,Z3965,(R u95 Z1166 95)⟩,⟨Z1453,(R Z3199 u61 61),Z4059,Z1453⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1510,Z3321,Z4093⟩,⟨(R u107 Z557 107),(R u102 (R u98 Z1944 98) 102),Z3703,(R u107 Z557 107)⟩,⟨(R u82 Z903 82),(R u112 Z2371 112),Z3908,(R u82 Z903 82)⟩,⟨Z1248,Z2859,Z3994,Z1248⟩⟩,⟨⟨(R u1 Z211 1),(R u127 (R u95 Z1598 95) 127),Z3460,Z4129⟩,⟨Z648,Z2011,Z3803,Z648⟩,⟨(R u18 Z985 18),(R u34 (R u18 Z2551 18) 34),(R Z3930 u76 76),(R u18 Z985 18)⟩,⟨(R u82 Z1319 82),(R (R Z2935 u59 59) u61 61),(R Z4019 u23 23),(R u82 Z1319 82)⟩⟩,⟨⟨Z333,(R u34 (R u1 Z1669 1) 34),Z3517,Z4162⟩,⟨(R Z749 u31 31),(R u107 Z2102 107),Z3841,(R Z749 u31 31)⟩,⟨(R u18 Z1077 18),Z2656,Z3951,(R u18 Z1077 18)⟩,⟨Z1400,Z2989,Z4042,Z1400⟩⟩,⟨⟨(R u1 Z420 1),(R Z1875 u38 38),Z3614,(R u1 Z420 1)⟩,⟨(R u112 Z812 112),(R (R Z2323 u111 111) u125 125),Z3879,(R u112 Z812 112)⟩,⟨Z1196,(R (R Z2752 u119 119) u125 125),Z3971,Z1196⟩,⟨(R (R Z1469 u31 31) u61 61),(R (R Z3224 u125 125) u128 128),(R Z4063 u124 124),(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1530,Z3327,Z4101⟩,⟨Z618,Z1958,Z3739,Z618⟩,⟨Z926,(R u112 (R u108 Z2472 108) 112),Z3915,Z926⟩,⟨Z1265,(R Z2883 u55 55),Z4007,Z1265⟩⟩,⟨⟨(R u65 Z232 65),Z1617,Z3465,Z4145⟩,⟨Z660,(R u112 (R u102 Z2039 102) 112),Z3810,Z660⟩,⟨(R u82 Z1009 82),Z2594,(R Z3936 u76 76),(R u82 Z1009 82)⟩,⟨Z1343,Z2958,(R Z4026 u23 23),Z1343⟩⟩,⟨⟨Z342,Z1765,Z3546,Z4166⟩,⟨Z777,(R (R Z2115 u97 97) u106 106),Z3858,Z777⟩,⟨(R u18 Z1094 18),(R (R (R Z2697 u100 100) u114 114) u124 124),Z3957,(R u18 Z1094 18)⟩,⟨Z1407,(R (R (R Z3017 u106 106) u114 114) u124 124),Z4047,Z1407⟩⟩,⟨⟨(R u65 Z450 65),(R u102 Z1886 102),Z3618,(R u65 Z450 65)⟩,⟨(R u112 Z823 112),Z2335,Z3883,(R u112 Z823 112)⟩,⟨Z1202,Z2762,Z3977,Z1202⟩,⟨(R u95 Z1475 95),(R Z3229 u128 128),Z4069,(R u95 Z1475 95)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 (R u95 Z1583 95) 127),Z3337,Z4109⟩,⟨Z626,Z1980,Z3763,Z626⟩,⟨Z950,Z2488,(R Z3919 u76 76),Z950⟩,⟨Z1277,(R (R Z2907 u119 119) u128 128),Z4011,Z1277⟩⟩,⟨⟨(R u65 Z239 65),(R Z1631 u31 31),Z3491,Z4153⟩,⟨Z671,Z2047,Z3828,Z671⟩,⟨(R Z1044 u23 23),(R (R Z2641 u119 119) u123 123),Z3940,(R Z1044 u23 23)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2964 u123 123) u125 125),(R Z4031 u23 23),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z346,Z1791,Z3572,Z346⟩,⟨Z782,(R u108 (R u107 Z2198 107) 108),Z3862,Z782⟩,⟨(R u82 Z1120 82),(R (R Z2721 u55 55) u61 61),Z3961,(R u82 Z1120 82)⟩,⟨Z1415,(R (R Z3096 u44 44) u59 59),Z4051,Z1415⟩⟩,⟨⟨Z517,Z1893,Z3633,Z517⟩,⟨(R u18 (R u1 Z840 1) 18),(R u112 (R u102 Z2357 102) 112),(R Z3895 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1218,(R Z2779 u38 38),(R Z3981 u23 23),Z1218⟩,⟨(R u95 Z1487 95),(R u63 Z3266 63),Z4075,(R u95 Z1487 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1504,Z3317,Z4083⟩,⟨(R u107 Z551 107),(R u102 (R u98 Z1937 98) 102),Z3680,(R u107 Z551 107)⟩,⟨(R u18 Z890 18),Z2365,Z3902,(R u18 Z890 18)⟩,⟨Z1239,(R u102 Z2789 102),Z3986,Z1239⟩⟩,⟨⟨(R u1 Z205 1),(R u127 (R u95 Z1594 95) 127),Z3432,Z4125⟩,⟨Z633,(R (R Z2008 u111 111) u119 119),Z3787,Z633⟩,⟨Z967,(R (R Z2537 u97 97) u114 114),(R Z3925 u76 76),Z967⟩,⟨(R u18 Z1299 18),Z2922,Z4016,(R u18 Z1299 18)⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1663 1) 34),Z3500,Z4159⟩,⟨Z735,Z2064,Z3835,Z735⟩,⟨Z1069,Z2652,Z3946,Z1069⟩,⟨Z1395,Z2971,Z4036,Z1395⟩⟩,⟨⟨Z401,(R u34 Z1811 34),Z3591,Z401⟩,⟨Z791,(R Z2299 u61 61),Z3874,Z791⟩,⟨(R u95 Z1169 95),(R (R Z2747 u119 119) u125 125),Z3966,(R u95 Z1169 95)⟩,⟨Z1455,(R Z3200 u61 61),Z4060,Z1455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1513,Z3323,Z4095⟩,⟨(R u107 Z558 107),(R u102 (R u98 Z1948 98) 102),Z3706,(R u107 Z558 107)⟩,⟨(R u82 Z910 82),(R u63 Z2396 63),Z3912,(R u82 Z910 82)⟩,⟨Z1251,Z2872,Z3997,Z1251⟩⟩,⟨⟨(R u1 Z213 1),(R u127 (R u95 Z1599 95) 127),Z3462,Z4130⟩,⟨Z651,Z2017,Z3805,Z651⟩,⟨(R u82 Z997 82),(R u34 (R u18 Z2557 18) 34),(R Z3932 u76 76),(R u82 Z997 82)⟩,⟨(R u82 Z1323 82),(R (R Z2938 u59 59) u61 61),(R Z4020 u23 23),(R u82 Z1323 82)⟩⟩,⟨⟨Z335,(R (R u34 (R Z1729 u2 2) 34) u38 38),Z3521,(R Z4163 u124 124)⟩,⟨Z752,(R u107 Z2103 107),Z3848,Z752⟩,⟨(R u18 Z1081 18),Z2664,Z3953,(R u18 Z1081 18)⟩,⟨Z1401,Z2991,Z4044,Z1401⟩⟩,⟨⟨(R u1 Z421 1),(R u102 Z1880 102),Z3615,(R u1 Z421 1)⟩,⟨(R u112 Z813 112),(R (R Z2325 u111 111) u125 125),Z3880,(R u112 Z813 112)⟩,⟨Z1197,Z2753,Z3973,Z1197⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z3225 u125 125) u128 128),Z4064,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1536,Z3328,Z4104⟩,⟨Z621,Z1959,Z3741,Z621⟩,⟨Z937,(R u112 (R u108 Z2474 108) 112),(R Z3916 u124 124),Z937⟩,⟨Z1268,(R Z2884 u55 55),Z4008,Z1268⟩⟩,⟨⟨(R u65 Z233 65),(R Z1628 u31 31),Z3467,Z4147⟩,⟨Z663,(R u102 Z2040 102),Z3813,Z663⟩,⟨Z1023,(R (R Z2615 u55 55) u59 59),(R Z3937 u76 76),Z1023⟩,⟨Z1344,(R (R Z2959 u123 123) u125 125),(R Z4028 u23 23),Z1344⟩⟩,⟨⟨Z343,(R Z1768 u43 43),Z3553,(R Z4167 u124 124)⟩,⟨Z778,(R u34 Z2122 34),Z3859,Z778⟩,⟨(R u82 Z1107 82),(R (R (R Z2699 u100 100) u114 114) u124 124),Z3958,(R u82 Z1107 82)⟩,⟨Z1412,(R (R Z3092 u44 44) u59 59),(R Z4048 u124 124),Z1412⟩⟩,⟨⟨(R u65 Z452 65),(R u102 Z1887 102),Z3619,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2339,Z3884,(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1205 u23 23),Z2768,Z3978,(R Z1205 u23 23)⟩,⟨Z1478,(R u63 Z3235 63),Z4071,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 (R u95 Z1586 95) 127),Z3339,Z4110⟩,⟨Z628,(R Z1982 u55 55),Z3765,Z628⟩,⟨Z961,Z2499,(R Z3920 u76 76),Z961⟩,⟨Z1280,(R (R Z2909 u119 119) u128 128),Z4012,Z1280⟩⟩,⟨⟨Z300,Z1632,Z3493,Z4154⟩,⟨Z700,(R u112 (R u102 Z2051 102) 112),Z3829,Z700⟩,⟨(R Z1046 u23 23),(R (R Z2642 u119 119) u123 123),Z3941,(R Z1046 u23 23)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2965,(R (R Z4032 u23 23) u124 124),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z347,(R u107 Z1792 107),Z3575,Z347⟩,⟨Z783,(R u108 (R u107 Z2200 107) 108),Z3864,Z783⟩,⟨(R u95 Z1157 95),(R (R Z2722 u55 55) u61 61),Z3962,(R u95 Z1157 95)⟩,⟨(R (R Z1446 u76 76) u124 124),(R Z3097 u44 44),Z4053,(R (R Z1446 u76 76) u124 124)⟩⟩,⟨⟨Z518,Z1894,Z3639,Z518⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2358 112),Z3896,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1228,Z2781,(R Z3982 u23 23),Z1228⟩,⟨Z1500,(R u63 Z3268 63),Z4076,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1507,Z3318,Z4087⟩,⟨(R u107 Z554 107),(R u102 (R u98 Z1942 98) 102),Z3684,(R u107 Z554 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 (R u102 Z2369 102) 112),Z3903,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1242,(R u102 Z2793 102),Z3987,Z1242⟩⟩,⟨⟨(R u1 Z206 1),(R u127 (R u95 Z1595 95) 127),Z3434,Z4127⟩,⟨Z634,(R (R Z2009 u111 111) u119 119),Z3789,Z634⟩,⟨(R u18 Z972 18),(R (R Z2538 u97 97) u114 114),(R Z3926 u76 76),(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),(R (R Z2933 u59 59) u61 61),(R Z4017 u23 23),(R u18 Z1303 18)⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1666 1) 34),Z3505,(R Z4160 u124 124)⟩,⟨(R Z747 u31 31),Z2070,Z3837,(R Z747 u31 31)⟩,⟨Z1070,Z2653,Z3947,Z1070⟩,⟨Z1398,Z2977,Z4038,Z1398⟩⟩,⟨⟨Z403,Z1852,Z3596,Z403⟩,⟨Z794,(R Z2300 u61 61),Z3875,Z794⟩,⟨(R Z1178 u119 119),(R (R Z2748 u119 119) u125 125),Z3967,(R Z1178 u119 119)⟩,⟨Z1464,(R Z3201 u61 61),Z4061,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1515,Z3324,Z4097⟩,⟨(R Z588 u44 44),(R u102 (R u98 Z1949 98) 102),Z3733,(R Z588 u44 44)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u63 Z2398 63),Z3913,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1254,(R Z2880 u55 55),Z3998,Z1254⟩⟩,⟨⟨(R u65 Z221 65),(R u95 Z1600 95),Z3463,(R Z4131 u124 124)⟩,⟨Z657,Z2021,Z3806,Z657⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),(R Z3934 u76 76),(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),Z2946,(R Z4022 u23 23),(R u82 Z1332 82)⟩⟩,⟨⟨Z336,Z1746,Z3524,Z4164⟩,⟨(R u95 Z753 95),(R u107 Z2106 107),Z3849,(R u95 Z753 95)⟩,⟨(R u18 Z1087 18),Z2665,Z3955,(R u18 Z1087 18)⟩,⟨Z1404,Z2998,Z4045,Z1404⟩⟩,⟨⟨(R u1 Z423 1),(R u102 Z1881 102),Z3616,(R u1 Z423 1)⟩,⟨(R u112 Z818 112),(R (R Z2326 u111 111) u125 125),Z3881,(R u112 Z818 112)⟩,⟨Z1199,Z2755,Z3975,Z1199⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z3226 u125 125) u128 128),Z4065,(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1542,Z3333,Z4106⟩,⟨Z622,Z1969,Z3749,Z622⟩,⟨(R Z938 u23 23),(R u112 (R u108 Z2479 108) 112),Z3917,(R Z938 u23 23)⟩,⟨Z1271,Z2904,Z4009,Z1271⟩⟩,⟨⟨(R u65 Z237 65),(R Z1629 u31 31),Z3488,(R Z4149 u124 124)⟩,⟨Z664,(R u112 Z2045 112),Z3823,Z664⟩,⟨Z1032,(R (R Z2616 u55 55) u59 59),(R (R Z3938 u76 76) u124 124),Z1032⟩,⟨Z1355,(R (R Z2960 u123 123) u125 125),(R Z4029 u23 23),Z1355⟩⟩,⟨⟨Z344,(R u107 Z1789 107),Z3559,Z344⟩,⟨Z779,(R u34 Z2125 34),Z3860,Z779⟩,⟨(R u82 Z1109 82),Z2700,(R Z3959 u124 124),(R u82 Z1109 82)⟩,⟨Z1413,(R Z3093 u59 59),Z4049,Z1413⟩⟩,⟨⟨Z512,(R u102 Z1888 102),Z3620,Z512⟩,⟨(R u18 (R u1 Z836 1) 18),Z2348,Z3885,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1215,(R Z2776 u38 38),(R Z3979 u124 124),Z1215⟩,⟨Z1479,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4073,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 (R u95 Z1588 95) 127),Z3341,Z4111⟩,⟨Z630,(R Z1984 u55 55),Z3773,Z630⟩,⟨Z962,Z2511,(R (R Z3922 u23 23) u76 76),Z962⟩,⟨Z1282,(R (R Z2910 u119 119) u128 128),(R Z4013 u124 124),Z1282⟩⟩,⟨⟨Z302,(R u95 Z1634 95),Z3495,Z4155⟩,⟨Z721,(R u112 (R u102 Z2052 102) 112),Z3830,Z721⟩,⟨Z1053,(R (R Z2645 u119 119) u123 123),(R Z3943 u23 23),Z1053⟩,⟨(R u95 Z1379 95),Z2966,(R Z4033 u23 23),(R u95 Z1379 95)⟩⟩,⟨⟨Z361,(R (R Z1795 u97 97) u100 100),Z3579,Z361⟩,⟨Z785,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3866,Z785⟩,⟨Z1161,(R (R Z2724 u55 55) u61 61),(R Z3963 u23 23),Z1161⟩,⟨Z1447,Z3177,Z4055,Z1447⟩⟩,⟨⟨Z524,Z1898,Z3641,Z524⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2359 112),Z3897,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1229,(R u102 Z2782 102),Z3983,Z1229⟩,⟨Z1501,(R u63 Z3269 63),(R Z4077 u124 124),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1509,Z3319,Z4091⟩,⟨(R u107 Z556 107),(R u102 (R u98 Z1943 98) 102),Z3686,(R u107 Z556 107)⟩,⟨(R u82 Z901 82),(R u112 (R u102 Z2370 102) 112),Z3904,(R u82 Z901 82)⟩,⟨Z1247,Z2794,Z3988,Z1247⟩⟩,⟨⟨(R u1 Z207 1),(R u127 (R u95 Z1597 95) 127),Z3445,Z4128⟩,⟨Z643,(R (R Z2010 u111 111) u119 119),Z3801,Z643⟩,⟨(R u18 Z981 18),(R (R Z2539 u97 97) u114 114),(R Z3928 u76 76),(R u18 Z981 18)⟩,⟨(R u18 Z1306 18),(R (R Z2934 u59 59) u61 61),(R Z4018 u23 23),(R u18 Z1306 18)⟩⟩,⟨⟨(R Z323 u23 23),(R u34 (R u1 Z1668 1) 34),Z3506,Z4161⟩,⟨(R Z748 u31 31),(R Z2088 u43 43),Z3840,(R Z748 u31 31)⟩,⟨Z1074,Z2655,Z3949,Z1074⟩,⟨Z1399,Z2978,Z4040,Z1399⟩⟩,⟨⟨(R u1 Z411 1),Z1866,Z3613,(R u1 Z411 1)⟩,⟨(R u112 Z807 112),(R Z2302 u61 61),Z3876,(R u112 Z807 112)⟩,⟨Z1182,(R (R Z2750 u119 119) u125 125),Z3969,Z1182⟩,⟨(R Z1468 u31 31),Z3221,Z4062,(R Z1468 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1516,Z3325,(R Z4099 u124 124)⟩,⟨(R Z590 u44 44),(R u102 Z1955 102),Z3735,(R Z590 u44 44)⟩,⟨Z917,(R u63 Z2402 63),Z3914,Z917⟩,⟨Z1260,(R Z2881 u55 55),Z4006,Z1260⟩⟩,⟨⟨(R u65 Z231 65),Z1606,Z3464,Z4132⟩,⟨Z659,Z2030,Z3809,Z659⟩,⟨(R u82 Z1008 82),(R u34 (R u18 Z2561 18) 34),(R Z3935 u76 76),(R u82 Z1008 82)⟩,⟨Z1341,Z2948,(R Z4024 u23 23),Z1341⟩⟩,⟨⟨Z341,Z1752,Z3525,(R Z4165 u124 124)⟩,⟨(R u95 Z758 95),Z2109,Z3854,(R u95 Z758 95)⟩,⟨(R u18 Z1089 18),Z2680,Z3956,(R u18 Z1089 18)⟩,⟨Z1406,(R (R (R Z3015 u106 106) u114 114) u124 124),Z4046,Z1406⟩⟩,⟨⟨(R u65 Z449 65),(R u102 Z1882 102),Z3617,(R u65 Z449 65)⟩,⟨(R u112 Z819 112),Z2329,Z3882,(R u112 Z819 112)⟩,⟨Z1200,Z2757,Z3976,Z1200⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z3227 u125 125) u128 128),Z4067,(R (R Z1473 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1547,Z3335,Z4108⟩,⟨Z624,(R Z1979 u55 55),Z3756,Z624⟩,⟨(R Z940 u23 23),(R (R u112 (R Z2485 u111 111) 112) u128 128),(R Z3918 u76 76),(R Z940 u23 23)⟩,⟨Z1274,(R (R Z2906 u119 119) u128 128),Z4010,Z1274⟩⟩,⟨⟨(R u65 Z238 65),(R Z1630 u31 31),Z3489,Z4151⟩,⟨Z665,(R u112 Z2046 112),Z3826,Z665⟩,⟨Z1043,(R (R Z2619 u55 55) u59 59),(R Z3939 u76 76),Z1043⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2961 u123 123) u125 125),(R Z4030 u23 23),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z345,(R u107 Z1790 107),Z3560,Z345⟩,⟨Z780,(R u34 Z2134 34),Z3861,Z780⟩,⟨(R u82 Z1113 82),Z2710,Z3960,(R u82 Z1113 82)⟩,⟨Z1414,(R (R Z3094 u44 44) u59 59),Z4050,Z1414⟩⟩,⟨⟨Z513,Z1892,Z3632,Z513⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2351 u38 38) u48 48),Z3886,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1217,(R Z2778 u38 38),Z3980,Z1217⟩,⟨(R u95 Z1484 95),(R u63 Z3265 63),Z4074,(R u95 Z1484 95)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),(R u127 (R u95 Z1589 95) 127),Z3385,(R Z4112 u124 124)⟩,⟨Z631,(R (R Z2005 u111 111) u119 119),Z3774,Z631⟩,⟨Z963,Z2512,(R Z3923 u76 76),Z963⟩,⟨(R u18 Z1290 18),Z2912,(R Z4014 u124 124),(R u18 Z1290 18)⟩⟩,⟨⟨Z305,(R u95 Z1635 95),Z3496,(R Z4156 u124 124)⟩,⟨Z724,(R u102 Z2053 102),Z3832,Z724⟩,⟨Z1064,(R (R Z2646 u119 119) u123 123),Z3944,Z1064⟩,⟨(R Z1391 u123 123),Z2968,Z4034,(R Z1391 u123 123)⟩⟩,⟨⟨Z372,(R u34 Z1800 34),Z3582,Z372⟩,⟨Z788,Z2276,Z3868,Z788⟩,⟨(R u95 Z1163 95),(R (R Z2726 u55 55) u61 61),Z3964,(R u95 Z1163 95)⟩,⟨Z1452,(R Z3198 u61 61),Z4057,Z1452⟩⟩,⟨⟨Z529,(R u102 (R u98 Z1932 98) 102),Z3644,Z529⟩,⟨(R u82 (R u65 Z864 65) 82),(R u102 Z2363 102),(R Z3900 u23 23),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R u102 Z2787 102),Z3984,Z1235⟩,⟨Z1502,(R u63 Z3271 63),Z4078,Z1502⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
