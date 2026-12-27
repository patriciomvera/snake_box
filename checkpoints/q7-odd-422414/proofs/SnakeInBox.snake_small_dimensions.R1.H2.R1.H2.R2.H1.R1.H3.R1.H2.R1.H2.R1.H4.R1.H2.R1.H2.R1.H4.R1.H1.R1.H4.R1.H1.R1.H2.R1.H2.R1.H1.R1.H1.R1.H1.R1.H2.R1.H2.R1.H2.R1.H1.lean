import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s1137521 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 106115221553312) (lf 3391835) (lf 141838208024582)) (node (lf 1253401) (lf 5973385299) (lf 2031736) (lf 1253401)) (node (lf 6912548903) (lf 66528037642343) (lf 6912548903) (lf 6912548903)) (node (lf 97318524493969) (lf 16443613405) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 756688309946753158) (lf 14564335817) (lf 3457387) (lf 756688309946753158)) (node (lf 120407194837147) (lf 136903761928345) (lf 120407194837147) (lf 120407194837147)) (node (lf 15637881001) (lf 129758144512170) (lf 15637881001) (lf 15637881001)) (node (lf 1482901) (lf 3350935) (lf 1482901) (lf 1482901))) (node (node (lf 87420906365063) (lf 15906513101) (lf 3383707) (lf 87420906365063)) (node (lf 88521357615247) (lf 14832853149) (lf 88521357615247) (lf 88521357615247)) (node (lf 7315267629) (lf 132507057856721) (lf 7315267629) (lf 7315267629)) (node (lf 66524816023577) (lf 3309861) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10403111059) (lf 7583965201) (lf 105563719991326) (lf 10403111059)) (node (lf 4362346521) (lf 194621209395299) (lf 4362346521) (lf 4362346521)) (node (lf 1450033) (lf 1675405039931916340) (lf 1450033) (lf 1450033)) (node (lf 1532061) (lf 3350935) (lf 1532061) (lf 1532061)))) (node (node (node (lf 9799024774) (lf 1745101) (lf 3490145) (lf 9799024774)) (node (lf 1269787) (lf 14564368595) (lf 1269787) (lf 1269787)) (node (lf 96218610196615) (lf 132506789404841) (lf 96218610196615) (lf 96218610196615)) (node (lf 132504104607913) (lf 16376496348) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 2885902347) (lf 8560262142083443769480) (lf 3359091) (lf 2885902347)) (node (lf 120407194820747) (lf 121510733373595) (lf 120407194820747) (lf 120407194820747)) (node (lf 58827026571307) (lf 1639370194860736556) (lf 58827026571307) (lf 58827026571307)) (node (lf 170428060811302) (lf 3514795) (lf 170428060811302) (lf 170428060811302))) (node (node (lf 96217938911371) (lf 114912858300559) (lf 3506559) (lf 96217938911371)) (node (lf 87971601793166) (lf 778319) (lf 87971601793166) (lf 87971601793166)) (node (lf 1450157) (lf 132506990543024) (lf 1450157) (lf 1450157)) (node (lf 136901614182553) (lf 3408175) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 14161436819) (lf 132505178595473) (lf 1523770) (lf 14161436819)) (node (lf 88521357598865) (lf 16242262243) (lf 88521357598865) (lf 88521357598865)) (node (lf 35737416622097) (lf 2040051) (lf 35737416622097) (lf 35737416622097)) (node (lf 1581229) (lf 3473729) (lf 1581229) (lf 1581229)))) (node (node (node (lf 4764852231) (lf 127007486173319) (lf 3309923) (lf 4764852231)) (node (lf 50031738724379) (lf 16443482325) (lf 50031738724379) (lf 50031738724379)) (node (lf 126455515504774) (lf 136904835670185) (lf 126455515504774) (lf 126455515504774)) (node (lf 3959840787) (lf 8658034753) (lf 3959840787) (lf 3959840787))) (node (node (lf 13624270987) (lf 129207314784459) (lf 3375481) (lf 13624270987)) (node (lf 8043618172539944263818) (lf 120410617757850) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 10994736874783114616842) (lf 15906726061) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1515577) (lf 3375377) (lf 1515577) (lf 1515577))) (node (node (lf 113811198697607) (lf 114363102478478) (lf 86871082516496) (lf 113811198697607)) (node (lf 2214846493) (lf 12987084340327049003040) (lf 2214846493) (lf 2214846493)) (node (lf 1360113478899417126) (lf 1666395641519816754) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 1414162721943142426) (lf 3359031) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 1677910023) (lf 1080978823225868432) (lf 128655746220096) (lf 1677910023)) (node (lf 106113677861009) (lf 1612345298024710182) (lf 106113677861009) (lf 106113677861009)) (node (lf 62126769446957) (lf 2039929) (lf 62126769446957) (lf 62126769446957)) (node (lf 864793395117523100) (lf 3178821) (lf 864793395117523100) (lf 864793395117523100)))) (node (node (node (lf 11208417415) (lf 7047159881) (lf 3457383) (lf 11208417415)) (node (lf 50031738707987) (lf 5973286937) (lf 50031738707987) (lf 50031738707987)) (node (lf 11342766217) (lf 1630362445917274154) (lf 11342766217) (lf 11342766217)) (node (lf 133603213598867) (lf 3162371) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1171471) (lf 1053955576194228362) (lf 3187075) (lf 1171471)) (node (lf 17044242358287) (lf 6241820701) (lf 17044242358287) (lf 17044242358287)) (node (lf 837765199746654346) (lf 1974385) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 4362543129) (lf 3408159) (lf 4362543129) (lf 4362543129))) (node (node (lf 114910844690577) (lf 7583965263) (lf 105563317338136) (lf 114910844690577)) (node (lf 2214830105) (lf 1859683) (lf 2214830105) (lf 2214830105)) (node (lf 96768768688294) (lf 16309182643) (lf 96768768688294) (lf 96768768688294)) (node (lf 12953542813) (lf 3359035) (lf 12953542813) (lf 12953542813))) (node (node (lf 87421443301511) (lf 120410819158163) (lf 1884262) (lf 87421443301511)) (node (lf 1417385) (lf 15504007367) (lf 1417385) (lf 1417385)) (node (lf 106114751783085) (lf 13872528070709319761976) (lf 106114751783085) (lf 106114751783085)) (node (lf 1441222253865205792) (lf 3490127) (lf 1441222253865205792) (lf 1441222253865205792))))) (node (node (node (node (lf 1138823) (lf 178126521466952) (lf 3318163) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 7852433491) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 3154436103) (lf 66527500754985) (lf 3154436103) (lf 3154436103)) (node (lf 132503030849705) (lf 2007277) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 900803498022609030) (lf 15638077641) (lf 3342701) (lf 900803498022609030)) (node (lf 102815008776339) (lf 119311240331416) (lf 102815008776339) (lf 102815008776339)) (node (lf 8560118009301034123400) (lf 129758144315562) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 2007221) (lf 3416479) (lf 2007221) (lf 2007221))) (node (node (lf 96217938927759) (lf 1695823) (lf 3408255) (lf 96217938927759)) (node (lf 720663361889681550) (lf 14832803997) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 11879686315) (lf 132507057660081) (lf 11879686315) (lf 11879686315)) (node (lf 136902151184565) (lf 3326245) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 12013723795) (lf 132505178595533) (lf 1294366) (lf 12013723795)) (node (lf 4362346513) (lf 133606435250403) (lf 4362346513) (lf 4362346513)) (node (lf 35737416622125) (lf 16712114389) (lf 35737416622125) (lf 35737416622125)) (node (lf 12953493661) (lf 3375425) (lf 12953493661) (lf 12953493661)))) (node (node (node (lf 1105927) (lf 14228750536) (lf 3514795) (lf 1105927)) (node (lf 32437673631771) (lf 14832804051) (lf 32437673631771) (lf 32437673631771)) (node (lf 127005338443943) (lf 128108608430249) (lf 127005338443943) (lf 127005338443943)) (node (lf 132503030800529) (lf 1056863) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 5033385995) (lf 1663051) (lf 3391859) (lf 5033385995)) (node (lf 120409073901723) (lf 120960977617098) (lf 120409073901723) (lf 120409073901723)) (node (lf 32438747488267) (lf 16175177963) (lf 32438747488267) (lf 32438747488267)) (node (lf 170428060811286) (lf 3547567) (lf 170428060811286) (lf 170428060811286))) (node (node (lf 113810124955787) (lf 114912858267791) (lf 3539327) (lf 113810124955787)) (node (lf 87971601760398) (lf 778271) (lf 87971601760398) (lf 87971601760398)) (node (lf 1941677) (lf 132506722107568) (lf 1941677) (lf 1941677)) (node (lf 172627285393450) (lf 3440943) (lf 172627285393450) (lf 172627285393450))) (node (node (lf 7748434236364146507923) (lf 132505178579089) (lf 1572928) (lf 7748434236364146507923)) (node (lf 106113677910169) (lf 1892455) (lf 106113677910169) (lf 106113677910169)) (node (lf 62126769446959) (lf 2040039) (lf 62126769446959) (lf 62126769446959)) (node (lf 1581213) (lf 3506497) (lf 1581213) (lf 1581213)))) (node (node (node (lf 4764917767) (lf 126457260597382) (lf 3342691) (lf 4764917767)) (node (lf 32437673615379) (lf 9003002018649834406036) (lf 32437673615379) (lf 32437673615379)) (node (lf 1384489) (lf 1117020816129196200) (lf 1384489) (lf 1384489)) (node (lf 7718002739) (lf 1056881) (lf 7718002739) (lf 7718002739))) (node (node (lf 11476885643) (lf 129207314800843) (lf 3408249) (lf 11476885643)) (node (lf 8043618171440365453450) (lf 1810525) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102816082665643) (lf 16175177933) (lf 102816082665643) (lf 102816082665643)) (node (lf 4362543157) (lf 3162391) (lf 4362543157) (lf 4362543157))) (node (node (lf 113811198828687) (lf 114363102445710) (lf 105562780467216) (lf 113811198828687)) (node (lf 2214846489) (lf 12987084340327048937504) (lf 2214846489) (lf 2214846489)) (node (lf 1360113478899417102) (lf 1666395090623021106) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 102816283967642) (lf 3408183) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 2080563207) (lf 1728595) (lf 133053792796736) (lf 2080563207)) (node (lf 725166411895472272) (lf 128108608643239) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 35737416572945) (lf 66528306077785) (lf 35737416572945) (lf 35737416572945)) (node (lf 1581121) (lf 3195205) (lf 1581121) (lf 1581121)))) (node (node (node (lf 13355901063) (lf 5973286921) (lf 3178857) (lf 13355901063)) (node (lf 50031738707979) (lf 8120901657) (lf 50031738707979) (lf 50031738707979)) (node (lf 15637749927) (lf 1630361895557480490) (lf 15637749927) (lf 15637749927)) (node (lf 133053390684339) (lf 3187075) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 43433863553039) (lf 1053962173263995018) (lf 3219847) (lf 43433863553039)) (node (lf 10551960966121102983190) (lf 6241755165) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1053937981860438154) (lf 13577380161132188991568) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 8120705081) (lf 3490079) (lf 8120705081) (lf 8120705081))) (node (node (lf 1204243) (lf 5436465169) (lf 1245208) (lf 1204243)) (node (lf 2214830097) (lf 63229100089443) (lf 2214830097) (lf 2214830097)) (node (lf 96768768688270) (lf 1099011914909499570) (lf 96768768688270) (lf 96768768688270)) (node (lf 1581243) (lf 3391803) (lf 1581243) (lf 1581243))) (node (node (lf 86871620378770) (lf 133605361344659) (lf 1917034) (lf 86871620378770)) (node (lf 12081004712) (lf 15503777959) (lf 12081004712) (lf 12081004712)) (node (lf 97318524526737) (lf 16712114361) (lf 97318524526737) (lf 97318524526737)) (node (lf 11806492703664302850080) (lf 3162451) (lf 11806492703664302850080) (lf 11806492703664302850080))))) (node (node (node (node (lf 1204359) (lf 1679561) (lf 3375457) (lf 1204359)) (node (lf 101715631349911) (lf 6241853525) (lf 101715631349911) (lf 101715631349911)) (node (lf 6912598055) (lf 13282160193960348811304) (lf 6912598055) (lf 6912598055)) (node (lf 132503030849681) (lf 2007261) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 900812294115631238) (lf 15638143177) (lf 3375473) (lf 900812294115631238)) (node (lf 120407194820755) (lf 136354006204568) (lf 120407194820755) (lf 120407194820755)) (node (lf 1400875) (lf 129207784521898) (lf 1400875) (lf 1400875)) (node (lf 3825623079) (lf 3449251) (lf 3825623079) (lf 3825623079))) (node (node (lf 113810124972175) (lf 12322848423588720623630) (lf 3441023) (lf 113810124972175)) (node (lf 720663361889681550) (lf 14832738461) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1417387) (lf 132506990739664) (lf 1417387) (lf 1417387)) (node (lf 106115288604825) (lf 3162411) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 14161207443) (lf 132505178595529) (lf 1425454) (lf 14161207443)) (node (lf 88521357631641) (lf 15705358563) (lf 88521357631641) (lf 88521357631641)) (node (lf 26941189365777) (lf 16712114357) (lf 26941189365777) (lf 26941189365777)) (node (lf 1581237) (lf 3408193) (lf 1581237) (lf 1581237)))) (node (node (node (lf 4764803079) (lf 1630279) (lf 3539297) (lf 4764803079)) (node (lf 32437539397651) (lf 16443416787) (lf 32437539397651) (lf 32437539397651)) (node (lf 126455515512999) (lf 136905372803273) (lf 126455515512999) (lf 126455515512999)) (node (lf 1466419) (lf 25636634718) (lf 1466419) (lf 1466419))) (node (node (lf 10403045515) (lf 58829979639883) (lf 3424627) (lf 10403045515)) (node (lf 120409073868939) (lf 120960977617050) (lf 120409073868939) (lf 120409073868939)) (node (lf 58827831894059) (lf 132507057873069) (lf 58827831894059) (lf 58827831894059)) (node (lf 170428060712982) (lf 3383707) (lf 170428060712982) (lf 170428060712982))) (node (node (lf 96217938911367) (lf 113813078204559) (lf 83572547584016) (lf 96217938911367)) (node (lf 87421510402190) (lf 6376087583) (lf 87421510402190) (lf 87421510402190)) (node (lf 1433647) (lf 1990771) (lf 1433647) (lf 1433647)) (node (lf 172627285393434) (lf 3457327) (lf 172627285393434) (lf 172627285393434))) (node (node (lf 1237015) (lf 132505178546321) (lf 119859653066816) (lf 1237015)) (node (lf 106113677910161) (lf 1612345848116297766) (lf 106113677910161) (lf 106113677910161)) (node (lf 62125695688721) (lf 1990887) (lf 62125695688721) (lf 62125695688721)) (node (lf 1482909) (lf 3522881) (lf 1482909) (lf 1482909)))) (node (node (node (lf 10134610055) (lf 1646665) (lf 3408231) (lf 10134610055)) (node (lf 32437673615371) (lf 1777753) (lf 32437673615371) (lf 32437673615371)) (node (lf 11879653543) (lf 1630362445917470794) (lf 11879653543) (lf 11879653543)) (node (lf 7717937171) (lf 8657969217) (lf 7717937171) (lf 7717937171))) (node (node (lf 13624369291) (lf 120410416439435) (lf 3424633) (lf 13624369291)) (node (lf 10805813397) (lf 6241869853) (lf 10805813397) (lf 10805813397)) (node (lf 129205167038635) (lf 16175177901) (lf 129205167038635) (lf 129205167038635)) (node (lf 8120639541) (lf 3293463) (lf 8120639541) (lf 8120639541))) (node (node (lf 26939175854089) (lf 113813011087502) (lf 1179664) (lf 26939175854089)) (node (lf 2214846481) (lf 12987084340326780502048) (lf 2214846481) (lf 2214846481)) (node (lf 1360113478899384334) (lf 16443662547) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 12953542837) (lf 3424567) (lf 12953542837) (lf 12953542837))) (node (node (lf 10256524826167014998022) (lf 1522266157712302098) (lf 1687630) (lf 10256524826167014998022)) (node (lf 864779649611399312) (lf 15638257863) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 62126769446953) (lf 13872528070710125199416) (lf 62126769446953) (lf 62126769446953)) (node (lf 1441222253865271344) (lf 3293509) (lf 1441222253865271344) (lf 1441222253865271344)))) (node (node (node (lf 13356032135) (lf 14027399367) (lf 3309929) (lf 13356032135)) (node (lf 87421711769747) (lf 12691900403601361141784) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416589993) (lf 130307900137643) (lf 12416589993) (lf 12416589993)) (node (lf 133052988022930) (lf 3293443) (lf 133052988022930) (lf 133052988022930))) (node (node (lf 25840603750407) (lf 6241755211) (lf 3416479) (lf 25840603750407)) (node (lf 10551960966121102983182) (lf 14832853205) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 1053944578930204810) (lf 13577380161132188794928) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8120639529) (lf 3522847) (lf 8120639529) (lf 8120639529))) (node (node (lf 1812127763) (lf 7583965261) (lf 105563585773596) (lf 1812127763)) (node (lf 4362346525) (lf 194620672491619) (lf 4362346525) (lf 4362346525)) (node (lf 96768768655502) (lf 2007157) (lf 96768768655502) (lf 96768768655502)) (node (lf 1532085) (lf 3473723) (lf 1532085) (lf 1532085))) (node (node (lf 83573018345606) (lf 133055135768722) (lf 1966192) (lf 83573018345606)) (node (lf 1368103) (lf 1044962122311188646) (lf 1368103) (lf 1368103)) (node (lf 132503030849709) (lf 16712016057) (lf 132503030849709) (lf 132503030849709)) (node (lf 12953526449) (lf 3211609) (lf 12953526449) (lf 12953526449))))) (node (node (node (node (lf 1204363) (lf 1745097) (lf 3440993) (lf 1204363)) (node (lf 7969822190145161560200) (lf 7852466261) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 6912532487) (lf 132506789404873) (lf 6912532487) (lf 6912532487)) (node (lf 106114751733905) (lf 1941725) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 1812062219) (lf 14564270217) (lf 3482023) (lf 1812062219)) (node (lf 102815008776331) (lf 12765570287955624935450) (lf 102815008776331) (lf 102815008776331)) (node (lf 32438747504683) (lf 1941613) (lf 32438747504683) (lf 32438747504683)) (node (lf 3825623063) (lf 3482023) (lf 3825623063) (lf 3825623063))) (node (node (lf 113811198713999) (lf 12322848423588720590862) (lf 3473791) (lf 113811198713999)) (node (lf 87971601793174) (lf 778331) (lf 87971601793174) (lf 87971601793174)) (node (lf 15906218155) (lf 132506990739632) (lf 15906218155) (lf 15906218155)) (node (lf 136902151184553) (lf 3359023) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 14161240211) (lf 114912858284177) (lf 105565599039546) (lf 14161240211)) (node (lf 88521357631633) (lf 16242229475) (lf 88521357631633) (lf 88521357631633)) (node (lf 35737416622121) (lf 1117027414004367540) (lf 35737416622121) (lf 35737416622121)) (node (lf 12953428125) (lf 3440961) (lf 12953428125) (lf 12953428125)))) (node (node (node (lf 1543626759) (lf 127007486189767) (lf 3162467) (lf 1543626759)) (node (lf 32437539397643) (lf 14564368533) (lf 32437539397643) (lf 32437539397643)) (node (lf 126455112851590) (lf 136905372803241) (lf 126455112851590) (lf 126455112851590)) (node (lf 3959857203) (lf 1056889) (lf 3959857203) (lf 3959857203))) (node (node (lf 11476787339) (lf 120410416455883) (lf 3342709) (lf 11476787339)) (node (lf 8043618172539944263826) (lf 120960977551514) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 58827026554891) (lf 15906726093) (lf 58827026554891) (lf 58827026554891)) (node (lf 170427658059798) (lf 3326217) (lf 170427658059798) (lf 170427658059798))) (node (node (lf 113810124955783) (lf 114363102478534) (lf 85771570872336) (lf 113810124955783)) (node (lf 1318945) (lf 12987084340327049003088) (lf 1318945) (lf 1318945)) (node (lf 26941189349415) (lf 1666395641519816786) (lf 26941189349415) (lf 26941189349415)) (node (lf 172627285327898) (lf 3522863) (lf 172627285327898) (lf 172627285327898))) (node (node (lf 2080579607) (lf 941365585509941392) (lf 126456722931776) (lf 2080579607)) (node (lf 106113677893785) (lf 1612345848116068390) (lf 106113677893785) (lf 106113677893785)) (node (lf 35737416605713) (lf 16644980966) (lf 35737416605713) (lf 35737416605713)) (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)))) (node (node (node (lf 11208351879) (lf 5973286983) (lf 3424615) (lf 11208351879)) (node (lf 50031738740763) (lf 5973385241) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416524455) (lf 1630362445917470762) (lf 12416524455) (lf 12416524455)) (node (lf 102816485367955) (lf 1056833) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 13624500363) (lf 129207314768011) (lf 3449251) (lf 13624500363)) (node (lf 18144022454295) (lf 51133398229021) (lf 18144022454295) (lf 18144022454295)) (node (lf 129205167055019) (lf 1080994218401956012) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362543145) (lf 3375385) (lf 4362543145) (lf 4362543145))) (node (node (lf 82209907429036952849072136) (lf 1712209) (lf 85772107743256) (lf 82209907429036952849072136)) (node (lf 4362346527) (lf 12987084339227268874272) (lf 4362346527) (lf 4362346527)) (node (lf 1360112928808026126) (lf 16309313747) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 12953542829) (lf 3522871) (lf 12953542829) (lf 12953542829))) (node (node (lf 87421443301523) (lf 133605361361107) (lf 1785946) (lf 87421443301523)) (node (lf 160532187676712) (lf 15638257831) (lf 160532187676712) (lf 160532187676712)) (node (lf 62126769446929) (lf 13872528070710125068344) (lf 62126769446929) (lf 62126769446929)) (node (lf 1441222253865271328) (lf 3342661) (lf 1441222253865271328) (lf 1441222253865271328)))) (node (node (node (lf 9740205152083657170950) (lf 15638012103) (lf 3391851) (lf 9740205152083657170950)) (node (lf 87421711769739) (lf 136903762026649) (lf 87421711769739) (lf 87421711769739)) (node (lf 15637815465) (lf 129758144512202) (lf 15637815465) (lf 15637815465)) (node (lf 1515701) (lf 3326211) (lf 1515701) (lf 1515701))) (node (node (lf 87420906365067) (lf 15906480331) (lf 3359103) (lf 87420906365067)) (node (lf 10551960966121102950414) (lf 14832853197) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 3288703019) (lf 13577380161131920359472) (lf 3288703019) (lf 3288703019)) (node (lf 8120639513) (lf 3178789) (lf 8120639513) (lf 8120639513))) (node (node (lf 5570453523) (lf 7583965257) (lf 1277980) (lf 5570453523)) (node (lf 2214797329) (lf 194621209362531) (lf 2214797329) (lf 2214797329)) (node (lf 96218677297294) (lf 66528306159669) (lf 96218677297294) (lf 96218677297294)) (node (lf 1532077) (lf 3522875) (lf 1532077) (lf 1532077))) (node (node (lf 86871620378758) (lf 133055538421906) (lf 1982578) (lf 86871620378758)) (node (lf 3154452519) (lf 1908841) (lf 3154452519) (lf 3154452519)) (node (lf 106114751783081) (lf 1121530463204868280) (lf 106114751783081) (lf 106114751783081)) (node (lf 12953460897) (lf 3359067) (lf 12953460897) (lf 12953460897))))))
set_option maxRecDepth 65536 in
private def p1137521 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8a241c4370795 0x25c05d44858882 0xfb61d583ec890f 0x101a244c4370869) (w 0xb5421ac435086e 0xe32246c3770917 0x1012247c3ad087e 0x110421f44918882)) (q (w 0xb54249c38d080a 0xf6622083d8892b 0x106617883a70831 0xaaa24bc485078d) (w 0xeac1de44998466 0x127609b815e8937 0x112a224c4490719 0xef424fc38d0756))) (q (q (w 0x128603c80ca877b 0x22163c2c708ed 0x6ec0d441998332 0x12961ec83e28947) (w 0x22253c32b0689 0x102c20444a98092 0xb4c255c3eb0813 0xfe620583f8895b)) (q (w 0xffa205c3a507a9 0x10f41ed43ff8882 0x12b625681f8895f 0xe32258c09f0011) (w 0x127c1eb4445888a 0xafc11782ae893f 0x12d625581f88967 0xfa40aa83a70799)))) (q (q (q (w 0x11d40258008879b 0x31c03b83e98592 0x119225bc0eb0192 0x2ba25cc47500a6) (w 0x22057c0b1000e 0x11041e840b18152 0xf3e1d583ce8977 0x12f623581bb0901)) (q (w 0xeea25fc2bf0415 0xe841e143a98752 0x19415643a181ee 0xf0e03b80c68777) (w 0x28c00444c18146 0x14c06640a3814e 0xb8e1718320814f 0xaaa241c48307a9))) (q (q (w 0x121421f44c3846a 0x118a242c38d03f2 0x8941a544c58596 0xc1c11442218442) (w 0x1dc058422584ca 0x2c606580c900f2 0x7ea114c16903f5 0xf361c58169079a)) (q (w 0x10a2216c4370859 0x45c08644298882 0x11460718450821b 0xf4a263c4290849) (w 0xb5a264c42b087a 0xf642184435886a 0x3ac05844cb8396 0x11e41b6847e8163))))) (q (q (q (q (w 0x7dc25281cc899b 0xf3607183cc894b 0x4b40c681d308d1 0xf440ab81a9024a) (w 0x120c0d444cf878e 0x64c09681570907 0x3ec0eb846909a3 0xf3423581c3038e)) (q (w 0x11d4082804508aa 0x6c423c847f08f6 0x12e401c836906d6 0x4ea1e6c4c50592) (w 0x28c09dc1d3028a 0xe62051c04b009e 0x3dc00083bf0872 0x4a6094812f09a7))) (q (q (w 0x10aa097c29b06ed 0x14c05144d5887a 0xb24262847508d2 0xd4426481ae8147) (w 0x135e1b584788993 0x64c05144d98902 0x2403680630992 0xb2423a804b009e)) (q (w 0xda423f44c9898a 0x7e226ec48109b7 0x224bc153092e 0x13321ccc39b0732) (w 0x72c1cdc1050326 0x84a26fc12d02ae 0x1c03e4213843a 0x64c26e44e18006)))) (q (q (q (w 0x138e0d681af037e 0x332272c4e10199 0x13921ddc0a50776 0x84c12844e58152) (w 0x50c09e421384aa 0x139e0ad84648287 0x50e0af814302b9 0x13a6266810508c9)) (q (w 0xeb4275c3e303ed 0x3f40d684ed87a2 0x82a277c06d0716 0x4140ab44f184ca) (w 0xeae1d583de89e7 0xf7e23581b908b5 0x10d4097c1bf025d 0x63424144358536))) (q (q (w 0xb1c11984748907 0x5b419f44f58592 0xc8227bc38b04c2 0xd741c443218656) (w 0x13ee00e815c89f3 0xe22252c38b0949 0x64c25244fd8656 0x13fe1c3831e894b)) (q (w 0x14061b5836905cd 0x64c19e84c706a5 0x115423f847d02da 0xbe412782570716) (w 0xb9c193832b08d2 0xc9419181d305b2 0xb1c27a82b104e6 0x13dc1b9834e867b)))))) (q (q (q (q (q (w 0x1014212842b05ae 0xf1c1e483ad0746 0x120423e816d02a6 0x95c132845508fe) (w 0xb9c10582f9049e 0x12cc1c582d90a02 0xaf415982b104e6 0x13fc16384f5055e)) (q (w 0x9ec034833d024a 0xac415784b907d2 0xe4060804f008a 0x90c06782c709ea) (w 0x2427d81388183 0xabc1dd84e50156 0x9c415e80e900b2 0xcc4195832f0416))) (q (q (w 0x94410e8325063e 0xaf425f405984aa 0xdbc1ab82ab0273 0x87402c850105f2) (w 0x13d4060825504a2 0xb2423a4059858e 0x16626280590183 0x302121c01b0011)) (q (w 0x2a4052824304aa 0x13d426280c90196 0x31a138c059058e 0xfa405282b100ca) (w 0xb1c27a80c1009e 0x166262827100b2 0x9c61a7832709f1 0xf7417cc4270841)))) (q (q (q (w 0xcbe0d18388863f 0x5160a2814902b5 0x57a198c11502b5 0x73219ec1430066) (w 0xc7c0e743578326 0x107a18fc12d0632 0x3ac22d4373887a 0x13741f4c4bd037e)) (q (w 0x6a417882db09b6 0xf6c1d183d3082a 0x9dc15541d183a2 0xd541c44415857a) (w 0x82c15f82410556 0x4b40e84415882a 0xcf423c8465020a 0x7410880cb0326))) (q (q (w 0x2ac004824308d2 0xeec15780890152 0x16423d820d098a 0x95410e841508fe) (w 0x4e416380c104a2 0x954128821d058e 0xb941ad40a98182 0xd0c19b41d186da)) (q (w 0x3d413381388423 0xd6403c8253055a 0x18c0ce80090486 0x2ac06680c9046a) (w 0x30416384c50152 0x6760ed81e103ba 0x90e03c80770011 0x3d4277818102b9))))) (q (q (q (q (w 0x67409d824307be 0x7840ed80fb08d6 0x33406781df03ba 0x131402c80ab0192) (w 0xb1c06080a9046a 0x64c0a184e88277 0x60627181ab01fa 0xe2c23583df09da)) (q (w 0x1b409d846900b2 0x30411a824308b6 0x32406780a9058e 0xb6c26e419d898a) (w 0x154041426789b2 0x1374082829b02a2 0x137c0e58193099a 0x4f40ad8465025a))) (q (q (w 0xf6c1e581ff03d2 0xeb41d183a5076e 0x6041e883d307aa 0x4ec234805908f6) (w 0x8d4121845b00da 0x33c05482c70182 0x3240ce80ed08aa 0x4b42734055898a)) (q (w 0x7a41ed81cb027a 0x11ec1e983a303fe 0x64c0ce80c900b2 0x116c02a81bf09ba) (w 0x131405482350486 0x4ec23480c1058e 0x4140a184648107 0x136404184e301fa)))) (q (q (q (w 0x11a402c8055037e 0x90c22d806d0276 0x2a416380c1046a 0x6fc26c4055898a) (w 0x20e2718181020a 0xe8c0c0c3db039d 0x1194096808307a6 0x29400480190286)) (q (w 0x90c22d80550112 0x2a411a84c500da 0x16423d82c70182 0xcba02ac13b08d2) (w 0x42412980fb0422 0xcf40a2815b003a 0x11ec092812d08ca 0x51408480fa8107))) (q (q (w 0x4bc22d4145867a 0x2841c581f10162 0x3a422a40b1819a 0x7e40e0816908b6) (w 0x2c40f4846b03ee 0x68c0a2846504ce 0xc64193838906ba 0xf741d384210636)) (q (w 0x32c067838b039e 0x6041d1843307ca 0x8d405280090106 0xb1c15480c1045e) (w 0x131402a80cd0112 0x16423d813b08d2 0x48a02ac0a90456 0x3ec188837f044e))))))) (q (q (q (q (q (q (w 0x3d40ff81e903ca 0x20e1608139070a 0x2a61d183c909e5 0xd3c051842b025a) (w 0x20c156827300d2 0xf3408884c9018e 0x120413382eb020a 0x11ec01c84d909ba)) (q (w 0xb2425c814d00b2 0x13c00480a5008a 0xb1c02a80c10096 0xeac0e54083898a) (w 0x4bc0c984ca8163 0x1a423f80a3025a 0x12e41c582ad04f6 0x29402c847b0592))) (q (q (w 0x304025804f0012 0x20c26282c700aa 0xc1c1a2413b8102 0x10d412b826108fa) (w 0x1104267414581be 0x4bc0df81050862 0x4e41c3814508f2 0xe41c5813b0566)) (q (w 0x16423d82c90972 0x24052804508aa 0x154060804b009e 0x20404184c5058e) (w 0xc1c07e82fc8107 0x28c105833709a2 0xe2403482790296 0x12e401c8059055a)))) (q (q (q (w 0x29425982c900aa 0x4be06082c7098a 0xc1c010811905f9 0x40c0944021844a) (w 0xf1c267815301fe 0x5b416b8405075a 0xa94010847d04c2 0x4bc15982bd0272)) (q (w 0xb2425c80390716 0x24052805b08f6 0x204163804b009e 0x304022845501be) (w 0xdac1ae84c500aa 0xa6c04184cd06be 0x6fc02c836d05d2 0xaba010c4d908f2))) (q (q (w 0x84126820f0272 0x13c00480a508f2 0xb1c02a80c10096 0xe6c1784021898a) (w 0xe94215841706a6 0x54c1e483cb0746 0xe1c1a2405b82da 0x92c10f805b08fa)) (q (w 0x9cc22a8039041a 0x9ec23f82db0272 0x4b402282af0042 0x29415880690146) (w 0x12c0278009058e 0x12e402c847b0182 0x16e26282c900aa 0xe8c215819306a5))))) (q (q (q (q (w 0x11f40b681530792 0x4b402d824f04ca 0x4e423f80a305b6 0xabc139827b00d2) (w 0xb2425c80390562 0x24052805908f6 0x1154163804b009e 0x131402a80c1008a)) (q (w 0x3d4063405b8042 0x11a403181e103b6 0xb2425c812d0146 0x294022805908f6) (w 0x304025804f0012 0x18e26282c700aa 0x414279848303a1 0xb6c23f827b037e))) (q (q (w 0x12e4163803904ce 0x2402c847b0592 0x154060804b009e 0x84041835d098a) (w 0x107a041c08100c6 0x18c041831b0152 0x204010805b0456 0x12e402c847b0072)) (q (w 0x8626280550592 0x38c01c838b092d 0x12e425b846b02d2 0x29402284550592) (w 0x304025804f0012 0x116c26282c700aa 0xc2c17e405b8042 0x55407e810508f2)))) (q (q (q (w 0x7e41f183ad078e 0x3ec174824d0272 0x77c0cc82b1055a 0x28c234819700d2) (w 0x38c0b4805b025a 0x8422d84b708d6 0x1140048455014a 0x30423d804b009e)) (q (w 0xe2c16482c70972 0x15401c84c500b2 0x11621c83fa8043 0x13c004405587e2) (w 0x16e02784a080b3 0xc4a031c437082d 0x1a61a28349023e 0x134a040c2710629))) (q (q (w 0x322041c18f0322 0x24422f403f807e 0x19403e409188ee 0x28e25a82d080cb) (w 0xaba054c26105a9 0xee2060c2bf0462 0x124c1684119887a 0xaac01a8238823f)) (q (w 0x6241a34129855a 0x121c08c8400825f 0xde204bc097054e 0x466180829b0916) (w 0x94209dc33102bd 0x3220a2c035005a 0x127c0d541538142 0x2ee1de80ba82db)))))) (q (q (q (q (q (w 0xe320c0c2590675 0xfdc10141978886 0x10fc24882ce8333 0x68e1d5844a833b) (w 0x80a0e8c3ef07ad 0x6741c641f187ea 0x15602a8202833b 0xe320ffc0ad0561)) (q (w 0xb4a0d1c1cd0346 0xfa4240420d8926 0x2a61c980a8841f 0x462051c3970145) (w 0xe740004119871e 0x61cf80008423 0x3da112c3bf01ed 0xfcc10140f78782))) (q (q (w 0x89e225838c8407 0x103a118c4470719 0x10e41d942398872 0x92e21c83c48487) (w 0xed2101c43b0405 0x100c108424d8806 0x7c620181f08423 0x2127c3e1075d)) (q (w 0xb3404b400187c2 0x9c624783e2812f 0x32a152c14b066d 0x9c40fd42b18036) (w 0xafe13881f6857b 0x32a163c0170011 0xa941c440418082 0xd1a166c363054b)))) (q (q (q (w 0x37405142cf865a 0x67612c819c8147 0xb0e16182c50415 0x7da162c1c501f5) (w 0x27400442d781c2 0x87c10e834485cb 0xd241118346843b 0xd3c02f8274843f)) (q (w 0x12ac168405f86a2 0x15402f422383ee 0xabc033827c80ab 0xbf60d881f680bf) (w 0xabc139822b0101 0xa7c1054081855a 0x17c155429f8542 0x1114216834e80bf))) (q (q (w 0x7b40f780fa860f 0xc4612b83488617 0x1262117c22f00bd 0x82a148c291051a) (w 0x82411742cd859a 0xc4e0f280fa845f 0x5d41d0431583d2 0x404176417182e2)) (q (w 0x98c27841018606 0xc0e184812e82eb 0x31213cc2790559 0x1bc04b409d813a) (w 0xce019800880df 0x88a04bc12502b5 0x892062c29b0382 0x57a111c16302ce))))) (q (q (q (q (w 0xaaa09dc13b021e 0x94a033c2af00ce 0x714100425380a6 0xcb61cb84488633) (w 0x1f217dc2fb021d 0x46c087401b8036 0xcbe085815880fb 0xd9a0a4c1490691)) (q (w 0xab2146c355051a 0x3e409e43318272 0x4ee0a1813b021e 0x72a19dc1930351) (w 0xb04157433d8326 0xa2c15742c18142 0x220ffc1ff04fa 0x9dc198427b84f6))) (q (q (w 0x35422942778416 0x96412240d588c2 0x6061c9818084fb 0x3ea058c0b1044d) (w 0x32a145c17f02f2 0xf0a026c079009a 0xb41634331814a 0x562163c15b02b2)) (q (w 0x1021aac11d022e 0x52c1c4404181d2 0x37c13081188297 0xd6619583468233) (w 0x8021adc11702b9 0x640ae4367838e 0x5f407d4019802a 0x4741a3417d8306)))) (q (q (q (w 0xe3612c82d28717 0xd540ae802f0279 0x3e608e811701f2 0x91c10d800d003d) (w 0x3612d805705aa 0x9c200fc2570419 0xe0c09740578042 0xd940cf837e8437)) (q (w 0xd061a0838886cb 0x82a1cdc26901e5 0x4b418b426d84da 0xe5c0dc82bc873b) (w 0x1064118439f81c2 0xa6c22d43a385b6 0xbc0ac429b8902 0x35c228402f82ba))) (q (q (w 0xe9e06e84ac874b 0x8ec10282090545 0xe9406a420589c2 0x7600e82fa81ab) (w 0xcb2020c0790081 0xe4c1c640798596 0xb5e1cb82d68413 0x3120cec3930339)) (q (w 0xb2400640c5871e 0x1ec002807e801b 0x1fe164827c80f7 0x672104c2c90411) (w 0x384062419d8592 0x3b4078807a818b 0xd1c120826e80f7 0xb6c17642418696)))))))) (q (q (q (q (q (q (q (w 0xbc0a3813c84df 0xcac1a4402f82b2 0x9f620982e0828f 0x6aa164c39b0695) (w 0x14c09d41ab8326 0x3cc01181230222 0x1c00283590482 0x4a4057806a8047)) (q (w 0x8c13480ed00f6 0xa7c105828f0512 0xccc1c3837f0442 0xd1c1a5819b0706) (w 0x7ac0ed836906d6 0xc3c1b3835903ca 0x902011c3150312 0x3cc10d837f0542))) (q (q (w 0xc540c4830f06ce 0xa7c1bf406b83d6 0x98c1a3838300f7 0x7ac079806b0696) (w 0xc54187818906ce 0x33400d825480d7 0x6e00480b3009e 0x6c001804b0425)) (q (w 0x92410280cc8037 0x6e00d823b006a 0x1194234831f08f5 0x8ac09e8089058e) (w 0x6c15584c3055a 0xdac1bf82a30512 0xd1c1938383070e 0x76c1a5826304ca)))) (q (q (q (w 0x8c1ac81eb03d2 0xc3c1b3806b01d6 0x90200dc3150312 0x6c10d837f0442) (w 0x6e18a830f0312 0x8e18a830f0435 0x624187835908f5 0xad4037404f862a)) (q (w 0x116c22f8477045a 0xa24094846908ea 0xb2419983870546 0x76c1bf83470442) (w 0x3c4067835903d6 0xd9c00d80ed08c6 0x13c18a8189061e 0xcd407d401b8046))) (q (q (w 0x8e00d81c70386 0xdf401181fd068d 0x364226401b8036 0xe3c24a402381b6) (w 0x5c09e815a809f 0x434087806b8006 0x4940a8406f822e 0x1740c881ae815f)) (q (w 0x734014813080bb 0x8422440298396 0x3ce0dd82bc81e3 0x322086c1c105ad) (w 0x8424741118962 0x6f40da83a0822f 0x4a60ee80fa8247 0x27c01f413183be))))) (q (q (q (q (w 0xb2c06b82be807f 0xf8c05b81f6813f 0x2de24781a302da 0x2ee0d181a70175) (w 0x7340368089014d 0x64c25d83d90356 0x27603b809c814f 0x1840ad80190065)) (q (w 0x73c01c80968033 0x79c1624033817a 0x25e07781e30402 0xce24d83ab0065) (w 0x116c04b81e30515 0x25e06880d308be 0x84240829b009d 0x2f614d811e809f))) (q (q (w 0x12f2068c25b009d 0x3be0fb80d386d2 0x27a09dc30906b1 0xda426e84bd0722) (w 0x4f61a6846308d6 0x7e03e801f0695 0x5b601083970909 0x89a0c4c46b02c2)) (q (w 0x5c03e40338066 0x69e01082be8337 0xd820b6c16d08d5 0x1cc0d741ab8506) (w 0x89423c8399020e 0x72c092813f065e 0x7440d98093012a 0x121405b81a3095e)))) (q (q (q (w 0x11fc0c98197044e 0x118c18583970226 0x11a423581890042 0x840cb40b7827a) (w 0x7060e684af0313 0x11fc0c984630116 0x11ac05b845f072e 0x118c06b8469027a)) (q (w 0xc400440b788d6 0xb041988153009a 0x84113403181ca 0x4f41f680ee827b) (w 0x11fc0e1c46b01df 0x69a0e3c4690326 0x12a20e6c45b0372 0x1de06380c900ee))) (q (q (w 0x4fc11283990016 0x7dc0e581b70366 0xeac044809b0132 0x89c24281a307da) (w 0x39401884770042 0x71c05b846b08d2 0x116a005c46b039a 0x134088403181c2)) (q (w 0x11540218099813a 0xe5c00580cf01c6 0x2c01880b708d6 0xb92005c46b072e) (w 0x13404c80770092 0x15c0fd403181ca 0x32202bc1610093 0xcea00cc0cb0032)))))) (q (q (q (q (q (w 0x19204cc47f093e 0x31c06482ad002a 0xa200ac0890122 0x8941a9824b04ce) (w 0xab40dd81b304e6 0x1354044809103ee 0x5cc0b783ed0756 0x121411381970346)) (q (w 0x11540e1847f0326 0x2dc0a680e90042 0x73423584690016 0x2240e0402988d6) (w 0x68a026c04d00ee 0x116c00a81b9094a 0x70c23f8193009a 0x11a400580b70052))) (q (q (w 0xe5c235401588d6 0xa406e80148053 0x2e005845f08d6 0x94c10e82f500d1) (w 0x95c12d834508ea 0x137200ac021074e 0xeac0fb83570376 0x374169840d07da)) (q (w 0x95c09c80210122 0x117c1598349043e 0x14c0748018809b 0x824130847508aa) (w 0x116c1f5840905a6 0x120425e80c503ee 0x10c0ad406588d6 0x5dc0e58455024a)))) (q (q (q (w 0x64c11384850756 0x38402b406989b6 0xdfa02bc03108b6 0xa6c186836b00de) (w 0xcac19a802f023e 0xacc110821f0702 0x15c07080210586 0x2c018845b0372)) (q (w 0x2f2037c46b016e 0x11ac22d80e10042 0x84070806880ef 0x11f403b803108b6) (w 0x116c0dc805700de 0x2dc23584690062 0x50a018c00b0566 0x74195815f006e))) (q (q (w 0x96c23a8053002a 0xacc2358021074e 0xcf200ac0b70016 0x540af84db024a) (w 0x14c1298251003a 0x60c22a825b08ea 0xe9c12b80b7030a 0xf6400582b30042)) (q (w 0x117c06e81f907c6 0x58423584690062 0xaa40a280b2802b 0x94406580c900c2) (w 0x6e405384da803b 0x74074845b0536 0x96422a84750086 0xf8c00a847d04c2))))) (q (q (q (q (w 0x374051825703f2 0xacc05b8021074e 0x11a4018845f0016 0x1f200ac16108d6) (w 0xbc1a5806b05ee 0x13412b832b066a 0x11f41f5840905a6 0x8406e806503ee)) (q (w 0x117c00582b3016e 0x5423584690062 0x1ac00f401d897a 0x1341958335005e) (w 0x2dc034847d06d6 0x54234800b0566 0x11ac06e8021003a 0x11ac1cb803108be))) (q (q (w 0x5e40bf83128017 0x3e200ec00b002b 0x2a00fc12106b2 0xe3c019403183d6) (w 0x120404b80210116 0x2c00e803108be 0x95c027403188d2 0x13f4017811b0696)) (q (w 0x7c10080cf0712 0xc44246402f8016 0xa6c017835d0706 0x80406780eb041e) (w 0x12041c78021003e 0x2c0f281e901f6 0xdbc084827a803f 0x8dc18e832f02b2)))) (q (q (q (w 0xa341c4823f066e 0x22404882af055a 0xeac1ab402f81f6 0x46405484cd081a) (w 0x83c22a845b0536 0x8424080ed01d6 0x11540688474806f 0x640e2804300a6)) (q (w 0x7ac01780370402 0x6623e81e901f6 0x62017c0eb0631 0x116c06c8469003e) (w 0x7940f480fb005e 0x117c00e803108c6 0x11d200cc00b03d6 0x42c0ae8053033a))) (q (q (w 0x4bc23e830108f2 0x101c244837905fe 0xa6c0df80d905a2 0x3ec22f802f08b6) (w 0x7940f481eb070e 0x12041c780210566 0x74005803108c6 0x8401940198032)) (q (w 0x25c00d847d0726 0x11a40f5845f0116 0x118c0058019002a 0x11e408381ae803b) (w 0x494000832f00e2 0xd5c0e5808f011a 0xda40cc847f0326 0x102c14c82970576))))))) (q (q (q (q (q (q (w 0x111424a820d095e 0x116c22a8261032e 0xd9c01780cf01da 0x7a40f580fb08be) (w 0x6c23e839303ca 0x6400a8021003a 0x2fa005c4690016 0x2541cc803d00e6)) (q (w 0x2ec11183a90126 0x35c04f848500f2 0x540d9809e802b 0xbc409682e0802b) (w 0x1d4007801302ae 0x64411182390486 0x6a40d6833b031e 0x1740d14019820a))) (q (q (w 0x7611381d10322 0x7e0de80ff0351 0x402018c12d0161 0x644041800104fa) (w 0xce1cb80148003 0x18c086801903e9 0x11141f683cf03a2 0x9da01bc397044e)) (q (w 0xcac050821f0182 0x5ac06e847d08be 0xe5c0fa81f702c2 0x12f40198036807b) (w 0xce23580210902 0xe5c0fa82d70031 0xde1ac847c8033 0xbbc0b0816b05fe)))) (q (q (q (w 0x844007801302aa 0x11ec095812701ee 0x64c01881cb035e 0x6dc0d9836908fe) (w 0xf3c0e880630032 0x111400e84af07da 0x840cb8015044e 0x11a40198105072e)) (q (w 0x56235800b08ca 0x4b423d832b05c5 0x1d40078157024a 0x63c23e80f7049a) (w 0x6b40b5816702c6 0x74408681f50946 0x27c00e83ed079e 0x2c2328469044e))) (q (q (w 0x11a404c83970042 0x11ea00cc3970042 0x11dc16f803d0636 0x88c04d802b0472) (w 0x72c0e7818f0106 0x118c0fa8163029e 0x27c257837307da 0x11a41a68197044e)) (q (w 0x3fc08183970042 0x7d2015c00b08ca 0xfb40e58033829e 0x64c0cb8227095e) (w 0x11a400c802b08fe 0xe5c010800b08ca 0x11ac24084bd08f2 0xd8c0ba4019802a))))) (q (q (q (q (w 0xd440d583528057 0x8e421782dd007b 0x6dc0d982250742 0x10c01981a88087) (w 0xfb40e881cb024e 0x65c11384af09aa 0xda423f81930062 0x84005846508d2)) (q (w 0x5400c8371072e 0xdb423c401588d6 0x30c07684548033 0x3c231800102ca) (w 0xe4044806d0172 0xbc2314027804e 0x7ac07d845f0116 0x116c017c1e503d2))) (q (q (w 0x9c019c1ad037e 0x73c0a8815702c2 0xc0401b4027820a 0x554177816105fe) (w 0xd62007c00f0026 0x4423e815502c2 0xbb417882ff0602 0x6b4091841305c2)) (q (w 0x4ac0938001001e 0x6082847b004e 0x1b405c80cd08c5 0xcc008c0390112) (w 0x73c0a8815702c2 0x3c2694013825a 0x6bc0958127036a 0x4140e5801f0352)))) (q (q (q (w 0x3c0c98000801f 0x744031801308f6 0x111400e84af079e 0x60828197044e) (w 0x116c0aa8161005d 0x3e0d781bf0022 0x4e1c780010031 0x3e0c9800f0675)) (q (w 0x3dc16e835f06a1 0x7ac22f40198822 0x64108808d003b 0x4ac093800f0206) (w 0xd5c01881cb003e 0x744009847f0326 0x89c25784d5079e 0x11942348001032e))) (q (q (w 0xe3c00a80210016 0x7ac04840018902 0x8cc03f8474801f 0x49400783250456) (w 0x72c0d7801108f6 0xb9c0c983570062 0x12bc0e8836908fe 0x11240cb822707f2)) (q (w 0x11f41c982eb020a 0x8423484d90036 0x4005846506e2 0xc3c07d4001802a) (w 0x80c1fe829c8017 0x46135826c801f 0x4e0db817303f5 0x56099817b02b5)))))) (q (q (q (q (q (w 0x125a00cc16b0909 0x21a00fc1690076 0xe5400c4025804a 0x374071844e8033) (w 0xbe15a845c804f 0xe72018c10504dd 0x37c227403385b6 0x202011c02308ae)) (q (w 0x12c066403785b6 0xfe073803e8073 0x3ca021c397013d 0x37c229404d8722) (w 0x15e07484c0809f 0x11b2027c04f08b1 0x9c4114402f805e 0x11cc01b847080bb))) (q (q (w 0xb4109403788de 0xcc239402d806a 0xce238846f08ce 0xd607180e10899) (w 0x9c22e80db08a5 0x1c05681fe804f 0x1860528278800f 0x13a003c235000d)) (q (w 0x584057404f806a 0x1a6010844480cb 0xb42035c02105a9 0x84153406d8042) (w 0x1c601082d280df 0x91a039c0210489 0x8411840758042 0x1e6010849480ef)))) (q (q (q (w 0xc1a03ec0210745 0x841cf407f8042 0x20e010820c8103 0x62026c0210099) (w 0x8402e40198042 0x56c00b810e8043 0x5640cd815a802f 0x21e19a814880bb)) (q (w 0x562045c1290001 0x4741a54017802e 0x236187837f061e 0xdfa047c35b01f5) (w 0x21c04540918682 0x24e1b28087861e 0xcd407d83830119 0x21e04383450126))) (q (q (w 0x186105813900c1 0x9a406a82570105 0x20a046c0870052 0x25612b80938052) (w 0x118c0d8804308d5 0x234159802b0122 0xe2c1bf4043810e 0x16c012408d861e)) (q (w 0x9a404a80cf0046 0x67c0f681a104ca 0xe1c1c2808d01f6 0x7bc0138082804b) (w 0x95c1348029004a 0x32404284e0804b 0xe001802d0072 0x9e10982b104a9))))) (q (q (q (q (w 0x24c07d81c9009d 0x33c0a98022805b 0x67c12b802c8047 0xac1c483350122) (w 0x242012c02504d2 0xe025802b0006 0xe2419a8343011d 0xac048819f06f6)) (q (w 0x18411d402d80a6 0xda01cc0090426 0xdcc0fb80330156 0x1a40c483e3085a) (w 0x8e0118029022e 0x9c14980b501e9 0x14011823b04fe 0xc9c0d881c90072))) (q (q (w 0x78401940058712 0xd40fb4023805e 0x6241f183730046 0x1402c8061022e) (w 0x5d41b480fb0392 0x6c40cf8327066a 0xac27e80910712 0xacc001802d08ca)) (q (w 0x9941348029004a 0xdac043804304c6 0x1615980708007 0xcbc17982cf01f5) (w 0x8e09b817d02b2 0x117c0e280d908b5 0xfc02b8008804b 0x37423540278082)))) (q (q (q (w 0xb60ea80008057 0x61c10081d90049 0x40eb802d01f6 0xae0158025819e) (w 0x35c22d802708c5 0x11ac015845f01c2 0x72012c0250002 0x1154071846b01b6)) (q (w 0x784000401d804a 0x9e25e81f6804b 0x2015c1db08d5 0x64235402d83b6) (w 0x66232801d005a 0x69a017c26100e1 0x11fc0698033803a 0x22a01ac46b0052))) (q (q (w 0x4dc24e815b022a 0x45a01cc001006f 0x14401c403f8052 0xd8c00482cd0296) (w 0xce402f8067040e 0x411780070032 0xd742168054800f 0xa941338069042a)) (q (w 0x1c119847b059a 0xd340148339045e 0x1f426b400788ee 0x5040b884230652) (w 0x86410b8181067e 0x11d412c806b001e 0xae415a82bb000e 0x6cc0dd801d0566))))))))) (q (q (q (q (q (w 0xd401f8405084a 0xa425e846b0372 0x26133807e800f 0x54004803708f5) (w 0x3c02382870502 0x11d412f825d08aa 0x824038802f00da 0xa400c801d000e)) (q (w 0x101423581bb0372 0x117c0008035007e 0x742754007804a 0x45c014846b000e) (w 0xf2003c02d0052 0xdac23f847905b6 0x6940b8842f06d2 0x7e425e81bb0366))) (q (q (w 0x11ac003801d03ee 0xa4034842d07c6 0xb40148117005a 0xb400e816c8013) (w 0x409b815902c2 0x2423d800701fa 0x4dc19040078032 0x11ac1c780328013)) (q (w 0x3e1b8802d097a 0xc9c0ee800b068d 0x2e0928133062e 0xccc1c1807b08b5) (w 0x7dc1aa83470372 0x74005801700ba 0x45c1f1846b0002 0x6c014807705f2)))) (q (q (q (w 0x5f2005c00708fa 0x11e416d800b03ba 0x1c23e847b0002 0x24007848106d6) (w 0x1c23e800108fe 0xb9c0ee80228013 0x11f4000800905d2 0xadc0374009800e)) (q (w 0x74c13a81f10112 0xd3c0c681950502 0x106c20e804506a2 0xddc1ba8219060a) (w 0x1427e400b8456 0x120425e800b06ba 0xffc21484890812 0xf8c1f383eb06d6))) (q (q (w 0x11ac22f825703f2 0x78425381610052 0x44c184813b0606 0x740ee81df01f6) (w 0xb9c17582d908fe 0xba419580010646 0x11da002c00708fa 0xacc15a84fd0522)) (q (w 0x11d4204817500e2 0x7e400f845f07d6 0x129c22a825703c2 0xba400e83090316) (w 0x584235802905ce 0x24232808b0276 0x494173800708fa 0xba40008005026a))))) (q (q (q (q (w 0x242002c00103b6 0x74013836305fa 0xacc003847d0022 0x45c1f181f3052a) (w 0x95c00e80790106 0x32005c0010056 0x93c0b480130102 0x85c0ed819908d6)) (q (w 0x20c03c8285047a 0x115401d807300ea 0xec420283f90016 0x11d408b80f107c6) (w 0x24232801d0002 0x12f4010400b84ae 0x40ed846b0006 0xa54003847d003a))) (q (q (w 0x24232801d00f2 0x2c134845504ae 0x116a001c00708fa 0x12040dc8087053e) (w 0xb4235804d0092 0x5841a2801d0666 0xc003847d0696 0xc2409880008017)) (q (w 0x6003847d0016 0x11ec018806300d1 0x194190400d88fe 0x3409e83cf028e) (w 0xbfc0008479020a 0x1c23e80030016 0x6002800908ca 0x11f400d838f0901)))) (w 0x3bc0008029000e 0xb4235801d0052 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1137521 : (runProg 5 (evenMask 217) (s1137521,get4 s1137521 0) p1137521).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  intro h31 h43 h48 h55 h59 h61 h91 h94 h95 h97 h107 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u27 := (R (R (R Z4039 u43 43) u91 91) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have good : Claims4 f s1137521 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1657 u95 95) u128 128),Z3735,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z565,(R u34 Z2119 34),(R (R Z4122 u43 43) u107 107),Z565⟩,⟨(R u27 Z926 27),Z2652,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1214,(R u126 Z3220 126),Z1214,Z1214⟩⟩,⟨⟨(R Z188 u66 66),(R u98 Z1836 98),Z3806,(R Z188 u66 66)⟩,⟨Z648,Z2269,Z648,Z648⟩,⟨(R u82 Z1011 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z3328,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩⟩,⟨⟨Z331,(R u98 Z1943 98),Z3881,Z331⟩,⟨Z752,(R u126 Z2365 126),Z752,Z752⟩,⟨(R u18 Z1089 18),Z2897,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1413,Z3495,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z443 65),(R u48 Z2031 48),Z3966,(R u65 Z443 65)⟩,⟨(R u48 Z796 48),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1182,(R (R Z2991 u50 50) u62 62),Z1182,Z1182⟩,⟨(R u126 (R u94 Z1536 94) 126),Z3613,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u98 Z1739 98),Z3762,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z618,(R u98 Z2145 98),Z618,Z618⟩,⟨Z949,Z2680,Z949,Z949⟩,⟨Z1226,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z1226,Z1226⟩⟩,⟨⟨(R u1 Z211 1),Z1850,Z3833,(R u1 Z211 1)⟩,⟨Z659,Z2311,Z659,Z659⟩,⟨Z1027,(R (R Z2778 u50 50) u62 62),Z1027,Z1027⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),Z3337,(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩,⟨⟨Z340,Z1988,Z3885,Z340⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 (R u48 Z2390 48) 63),(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2909 u119 119) u128 128),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z1440,Z3538,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z452 65),Z2047,(R (R Z4054 u43 43) u107 107),(R u65 Z452 65)⟩,⟨Z808,(R (R (R Z2539 u81 81) u97 97) u114 114),Z808,Z808⟩,⟨Z1190,(R u127 (R u123 Z3045 123) 127),Z1190,Z1190⟩,⟨(R u126 (R u94 Z1541 94) 126),Z3617,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1791,Z3773,(R u1 Z101 1)⟩,⟨Z628,(R u98 Z2160 98),Z628,Z628⟩,⟨(R (R Z969 u81 81) u91 91),Z2693,(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨(R u27 Z1247 27),(R u63 Z3271 63),(R u27 Z1247 27),(R u27 Z1247 27)⟩⟩,⟨⟨(R u65 Z233 65),Z1886,Z3858,(R u65 Z233 65)⟩,⟨Z668,(R (R Z2328 u111 111) u125 125),Z668,Z668⟩,⟨(R Z1046 u17 17),(R u126 Z2788 126),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨Z1394,Z3392,Z1394,Z1394⟩⟩,⟨⟨Z345,(R (R Z2008 u111 111) u119 119),Z3897,Z345⟩,⟨(R u48 Z781 48),(R u48 Z2458 48),(R u48 Z781 48),(R u48 Z781 48)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2934 u59 59) u61 61),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3572,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u27 Z520 27),(R Z2063 u112 112),Z4074,(R u27 Z520 27)⟩,⟨Z820,(R (R Z2620 u55 55) u59 59),Z820,Z820⟩,⟨Z1197,Z3071,Z1197,Z1197⟩,⟨(R u94 Z1547 94),Z3632,(R u94 Z1547 94),(R u94 Z1547 94)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1813 34),Z3789,(R u65 Z128 65)⟩,⟨Z637,(R u48 Z2241 48),Z637,Z637⟩,⟨(R u82 Z999 82),(R (R Z2724 u55 55) u61 61),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1280,Z3317,Z1280,Z1280⟩⟩,⟨⟨Z300,(R Z1901 u97 97),Z3866,Z300⟩,⟨Z735,(R u48 Z2342 48),Z735,Z735⟩,⟨(R Z1070 u81 81),Z2859,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u27 Z1400 27),Z3462,(R u27 Z1400 27),(R u27 Z1400 27)⟩⟩,⟨⟨Z399,(R u48 Z2019 48),Z3925,Z399⟩,⟨(R u48 Z790 48),Z2488,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2954 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R u94 Z1529 94),Z3589,(R u94 Z1529 94),(R u94 Z1529 94)⟩⟩,⟨⟨Z543,Z2097,(R (R Z4118 u43 43) u107 107),Z543⟩,⟨(R u82 Z906 82),(R u123 Z2634 123),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1210,(R Z3096 u59 59),Z1210,Z1210⟩,⟨(R (R Z1630 u30 30) u31 31),Z3686,(R (R Z1630 u30 30) u31 31),(R (R Z1630 u30 30) u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3756,(R u65 Z24 65)⟩,⟨Z590,(R u34 Z2125 34),Z590,Z590⟩,⟨(R u27 Z934 27),Z2656,(R u27 Z934 27),(R u27 Z934 27)⟩,⟨Z1215,(R u126 (R u94 Z3221 94) 126),Z1215,Z1215⟩⟩,⟨⟨(R Z189 u66 66),(R u98 Z1837 98),Z3817,(R Z189 u66 66)⟩,⟨Z656,(R (R Z2271 u107 107) u112 112),Z656,Z656⟩,⟨Z1021,(R (R Z2750 u119 119) u125 125),Z1021,Z1021⟩,⟨(R u94 (R u82 Z1332 82) 94),Z3331,(R u94 (R u82 Z1332 82) 94),(R u94 (R u82 Z1332 82) 94)⟩⟩,⟨⟨Z334,Z1958,Z3882,Z334⟩,⟨(R Z771 u95 95),(R u126 Z2374 126),(R Z771 u95 95),(R Z771 u95 95)⟩,⟨(R u82 Z1103 82),Z2901,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1433,Z3496,Z1433,Z1433⟩⟩,⟨⟨(R u65 Z446 65),Z2040,(R (R Z3970 u43 43) u107 107),(R u65 Z446 65)⟩,⟨(R u48 Z797 48),Z2525,(R u48 Z797 48),(R u48 Z797 48)⟩,⟨Z1184,(R u126 Z3003 126),Z1184,Z1184⟩,⟨(R u94 Z1538 94),Z3614,(R u94 Z1538 94),(R u94 Z1538 94)⟩⟩⟩,⟨⟨⟨Z88,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3763,Z88⟩,⟨Z621,(R u98 Z2148 98),Z621,Z621⟩,⟨Z950,Z2683,Z950,Z950⟩,⟨Z1227,(R u63 Z3235 63),Z1227,Z1227⟩⟩,⟨⟨(R u1 Z212 1),Z1852,Z3835,(R u1 Z212 1)⟩,⟨Z660,(R (R Z2323 u111 111) u125 125),Z660,Z660⟩,⟨Z1037,(R u126 Z2781 126),Z1037,Z1037⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z3339,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩,⟨⟨Z341,Z1991,Z3886,Z341⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 (R u48 Z2392 48) 63),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u94 (R u82 Z1120 82) 94),(R (R Z2910 u119 119) u128 128),(R u94 (R u82 Z1120 82) 94),(R u94 (R u82 Z1120 82) 94)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z3539,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z455,Z2053,(R (R Z4068 u43 43) u107 107),Z455⟩,⟨Z809,Z2594,Z809,Z809⟩,⟨Z1191,(R u127 (R u123 Z3049 123) 127),Z1191,Z1191⟩,⟨(R u126 (R u94 Z1542 94) 126),Z3618,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1796 u97 97) u107 107),Z3774,(R u1 Z103 1)⟩,⟨Z630,Z2166,Z630,Z630⟩,⟨Z970,(R Z2697 u114 114),Z970,Z970⟩,⟨(R u27 Z1248 27),(R u63 (R u48 Z3272 48) 63),(R u27 Z1248 27),(R u27 Z1248 27)⟩⟩,⟨⟨(R u65 Z237 65),Z1892,Z3859,(R u65 Z237 65)⟩,⟨Z669,Z2329,Z669,Z669⟩,⟨Z1051,(R u126 Z2793 126),Z1051,Z1051⟩,⟨(R u27 Z1395 27),Z3422,(R u27 Z1395 27),(R u27 Z1395 27)⟩⟩,⟨⟨Z346,(R (R Z2009 u111 111) u119 119),Z3903,Z346⟩,⟨(R u48 Z784 48),(R u48 Z2459 48),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2938 u59 59) u61 61),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3574,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u27 Z529 27),Z2064,Z4076,(R u27 Z529 27)⟩,⟨(R Z825 u112 112),Z2624,(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1199,Z3085,Z1199,Z1199⟩,⟨Z1606,Z3633,Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1814 34),Z3793,(R u65 Z129 65)⟩,⟨Z638,(R u48 Z2242 48),Z638,Z638⟩,⟨(R u82 Z1000 82),(R (R Z2726 u55 55) u61 61),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z1283 u81 81) u91 91),Z3318,(R (R Z1283 u81 81) u91 91),(R (R Z1283 u81 81) u91 91)⟩⟩,⟨⟨Z310,(R Z1903 u97 97),Z3868,Z310⟩,⟨(R Z747 u31 31),(R u48 Z2344 48),(R Z747 u31 31),(R Z747 u31 31)⟩,⟨(R Z1072 u81 81),(R Z2880 u55 55),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u27 Z1401 27),Z3465,(R u27 Z1401 27),(R u27 Z1401 27)⟩⟩,⟨⟨Z406,(R u48 Z2020 48),(R (R Z3929 u43 43) u107 107),Z406⟩,⟨(R u48 Z792 48),Z2499,(R u48 Z792 48),(R u48 Z792 48)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2963 u125 125),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z3591,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩⟩,⟨⟨(R (R Z561 u91 91) u107 107),Z2109,(R (R Z4119 u43 43) u107 107),(R (R Z561 u91 91) u107 107)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u123 Z2640 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1211,(R u123 Z3101 123),Z1211,Z1211⟩,⟨(R Z1631 u31 31),Z3697,(R Z1631 u31 31),(R Z1631 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1735 98),Z3758,(R u65 Z25 65)⟩,⟨Z597,(R u34 Z2128 34),Z597,Z597⟩,⟨(R u27 Z935 27),(R Z2670 u50 50),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1218,(R u126 (R u94 Z3222 94) 126),Z1218,Z1218⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1839 98),Z3826,(R Z190 u66 66)⟩,⟨Z657,(R (R Z2272 u107 107) u112 112),Z657,Z657⟩,⟨Z1023,(R (R Z2752 u119 119) u125 125),Z1023,Z1023⟩,⟨(R u27 Z1343 27),Z3333,(R u27 Z1343 27),(R u27 Z1343 27)⟩⟩,⟨⟨Z335,(R Z1982 u55 55),Z3883,Z335⟩,⟨(R Z772 u111 111),(R u126 Z2375 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2906 u119 119) u128 128),(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨Z1437,Z3517,Z1437,Z1437⟩⟩,⟨⟨(R u65 Z447 65),Z2043,(R (R Z4023 u43 43) u107 107),(R u65 Z447 65)⟩,⟨Z804,(R (R (R Z2537 u81 81) u97 97) u114 114),Z804,Z804⟩,⟨Z1185,(R u126 Z3004 126),Z1185,Z1185⟩,⟨(R u126 (R u94 Z1539 94) 126),Z3615,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1746,Z3764,(R u1 Z92 1)⟩,⟨Z624,(R u98 Z2151 98),Z624,Z624⟩,⟨(R (R Z965 u81 81) u91 91),Z2690,(R (R Z965 u81 81) u91 91),(R (R Z965 u81 81) u91 91)⟩,⟨Z1235,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1235,Z1235⟩⟩,⟨⟨(R u65 Z231 65),Z1866,Z3837,(R u65 Z231 65)⟩,⟨Z664,(R (R Z2325 u111 111) u125 125),Z664,Z664⟩,⟨Z1038,Z2783,Z1038,Z1038⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z3341,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩,⟨⟨Z343,Z1997,Z3895,Z343⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z2398 63),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,Z2912,Z1129,Z1129⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z3540,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩⟩,⟨⟨Z512,Z2056,Z4069,Z512⟩,⟨Z811,(R (R Z2616 u55 55) u59 59),Z811,Z811⟩,⟨Z1192,(R u127 (R u123 Z3055 123) 127),Z1192,Z1192⟩,⟨(R u126 (R u94 Z1545 94) 126),Z3619,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1799,Z3786,(R u65 Z125 65)⟩,⟨Z632,Z2223,Z632,Z632⟩,⟨(R u82 Z997 82),(R (R Z2721 u55 55) u61 61),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u27 Z1251 27),(R u63 Z3273 63),(R u27 Z1251 27),(R u27 Z1251 27)⟩⟩,⟨⟨(R u65 Z238 65),Z1893,Z3860,(R u65 Z238 65)⟩,⟨(R u94 Z709 94),(R u48 Z2333 48),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨Z1058,(R u126 Z2794 126),Z1058,Z1058⟩,⟨(R u27 Z1398 27),Z3428,(R u27 Z1398 27),(R u27 Z1398 27)⟩⟩,⟨⟨Z359,(R (R Z2010 u111 111) u119 119),(R (R Z3907 u43 43) u107 107),Z359⟩,⟨(R u48 Z786 48),(R u48 Z2460 48),(R u48 Z786 48),(R u48 Z786 48)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u123 Z2941 123),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R u94 Z1527 94),Z3575,(R u94 Z1527 94),(R u94 Z1527 94)⟩⟩,⟨⟨(R Z534 u43 43),(R (R Z2086 u33 33) u43 43),(R (R Z4103 u43 43) u107 107),(R Z534 u43 43)⟩,⟨(R Z829 u112 112),(R u123 Z2628 123),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨Z1200,(R Z3093 u59 59),Z1200,Z1200⟩,⟨(R (R Z1628 u30 30) u31 31),Z3639,(R (R Z1628 u30 30) u31 31),(R (R Z1628 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z1826 98),Z3799,(R u65 Z130 65)⟩,⟨Z645,(R Z2247 u43 43),Z645,Z645⟩,⟨(R u82 Z1007 82),Z2736,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1285 u81 81) u91 91),Z3325,(R (R Z1285 u81 81) u91 91),(R (R Z1285 u81 81) u91 91)⟩⟩,⟨⟨Z317,(R u34 Z1910 34),Z3875,Z317⟩,⟨(R Z748 u31 31),(R u126 Z2361 126),(R Z748 u31 31),(R Z748 u31 31)⟩,⟨(R Z1074 u81 81),(R Z2883 u55 55),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨(R u27 Z1403 27),Z3467,(R u27 Z1403 27),(R u27 Z1403 27)⟩⟩,⟨⟨(R u1 Z417 1),(R u48 Z2025 48),Z3946,(R u1 Z417 1)⟩,⟨(R u48 Z793 48),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u48 Z793 48),(R u48 Z793 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2965,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z3594,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩⟩,⟨⟨(R (R Z562 u91 91) u107 107),(R (R Z2114 u97 97) u107 107),(R (R Z4120 u43 43) u107 107),(R (R Z562 u91 91) u107 107)⟩,⟨Z917,(R Z2643 u119 119),Z917,Z917⟩,⟨Z1212,(R u123 Z3106 123),Z1212,Z1212⟩,⟨(R u94 Z1643 94),Z3726,(R u94 Z1643 94),(R u94 Z1643 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),Z3760,(R u65 Z28 65)⟩,⟨Z617,(R u34 Z2131 34),Z617,Z617⟩,⟨(R u27 Z937 27),Z2679,(R u27 Z937 27),(R u27 Z937 27)⟩,⟨Z1225,(R u126 (R u94 Z3223 94) 126),Z1225,Z1225⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1840 98),Z3830,(R u1 Z205 1)⟩,⟨Z658,(R Z2300 u61 61),Z658,Z658⟩,⟨Z1025,Z2753,Z1025,Z1025⟩,⟨(R u27 Z1344 27),Z3335,(R u27 Z1344 27),(R u27 Z1344 27)⟩⟩,⟨⟨Z336,(R Z1983 u55 55),Z3884,Z336⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 (R u48 Z2385 48) 63),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1438,Z3536,Z1438,Z1438⟩⟩,⟨⟨(R u65 Z450 65),Z2044,Z4050,(R u65 Z450 65)⟩,⟨Z805,(R (R (R Z2538 u81 81) u97 97) u114 114),Z805,Z805⟩,⟨Z1187,(R Z3015 u114 114),Z1187,Z1187⟩,⟨(R u94 Z1540 94),Z3616,(R u94 Z1540 94),(R u94 Z1540 94)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1778,Z3765,(R u1 Z99 1)⟩,⟨Z626,(R u98 Z2158 98),Z626,Z626⟩,⟨(R (R Z967 u81 81) u91 91),Z2691,(R (R Z967 u81 81) u91 91),(R (R Z967 u81 81) u91 91)⟩,⟨(R u27 Z1236 27),(R u63 (R u48 Z3270 48) 63),(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨(R u65 Z232 65),Z1880,Z3849,(R u65 Z232 65)⟩,⟨Z667,(R (R Z2326 u111 111) u125 125),Z667,Z667⟩,⟨Z1039,(R u126 Z2787 126),Z1039,Z1039⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z3359,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩,⟨⟨Z344,(R (R Z2005 u111 111) u119 119),Z3896,Z344⟩,⟨Z777,(R u48 Z2456 48),Z777,Z777⟩,⟨Z1130,(R (R Z2933 u59 59) u61 61),Z1130,Z1130⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z3543,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩⟩,⟨⟨(R u27 Z518 27),(R Z2059 u112 112),Z4073,(R u27 Z518 27)⟩,⟨Z815,(R (R Z2619 u55 55) u59 59),Z815,Z815⟩,⟨Z1196,(R u123 (R (R Z3068 u91 91) u107 107) 123),Z1196,Z1196⟩,⟨(R u126 (R u94 Z1546 94) 126),Z3620,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1801 34),Z3787,(R u65 Z126 65)⟩,⟨Z634,(R u48 Z2236 48),Z634,Z634⟩,⟨(R u82 Z998 82),(R (R Z2722 u55 55) u61 61),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1267,(R u63 (R u48 Z3274 48) 63),Z1267,Z1267⟩⟩,⟨⟨(R u65 Z239 65),Z1898,Z3861,(R u65 Z239 65)⟩,⟨Z725,Z2338,Z725,Z725⟩,⟨Z1064,(R Z2802 u114 114),Z1064,Z1064⟩,⟨(R u27 Z1399 27),Z3432,(R u27 Z1399 27),(R u27 Z1399 27)⟩⟩,⟨⟨Z378,Z2011,Z3918,Z378⟩,⟨(R u48 Z787 48),(R u48 Z2461 48),(R u48 Z787 48),(R u48 Z787 48)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u123 Z2952 123),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨(R u94 Z1528 94),Z3579,(R u94 Z1528 94),(R u94 Z1528 94)⟩⟩,⟨⟨Z539,Z2096,(R (R Z4114 u43 43) u107 107),Z539⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u123 Z2629 123),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1202,(R Z3094 u59 59),Z1202,Z1202⟩,⟨(R (R Z1629 u30 30) u31 31),Z3641,(R (R Z1629 u30 30) u31 31),(R (R Z1629 u30 30) u31 31)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u98 Z1828 98),Z3803,(R Z165 u2 2)⟩,⟨Z646,Z2265,Z646,Z646⟩,⟨(R u82 Z1009 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u94 (R u82 Z1325 82) 94),Z3327,(R u94 (R u82 Z1325 82) 94),(R u94 (R u82 Z1325 82) 94)⟩⟩,⟨⟨Z328,(R u98 Z1937 98),Z3880,Z328⟩,⟨(R Z749 u31 31),(R u126 Z2363 126),(R Z749 u31 31),(R Z749 u31 31)⟩,⟨(R u18 Z1077 18),(R Z2884 u55 55),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u27 Z1404 27),Z3488,(R u27 Z1404 27),(R u27 Z1404 27)⟩⟩,⟨⟨(R u1 Z426 1),(R u48 Z2028 48),(R (R Z3950 u43 43) u107 107),(R u1 Z426 1)⟩,⟨(R u48 Z795 48),(R (R (R Z2512 u17 17) u33 33) u50 50),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2969,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z3596,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩⟩,⟨⟨(R (R Z563 u91 91) u107 107),(R (R Z2116 u97 97) u107 107),(R (R Z4121 u43 43) u107 107),(R (R Z563 u91 91) u107 107)⟩,⟨(R u27 Z922 27),Z2647,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1213,(R Z3123 u128 128),Z1213,Z1213⟩,⟨(R u94 Z1646 94),Z3733,(R u94 Z1646 94),(R u94 Z1646 94)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1137521 ok1137521)
