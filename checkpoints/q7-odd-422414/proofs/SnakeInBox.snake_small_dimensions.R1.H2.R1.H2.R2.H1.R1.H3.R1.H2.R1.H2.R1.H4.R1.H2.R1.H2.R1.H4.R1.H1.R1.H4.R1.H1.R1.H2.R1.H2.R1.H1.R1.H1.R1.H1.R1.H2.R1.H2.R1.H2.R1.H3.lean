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
private def s2522281 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 119856968712216) (lf 90119) (lf 90119)) (lf 18143888220177) (lf 125358554317000) (lf 62129722712141)) (node (node (lf 918828892453707914) (lf 102266258800686) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653543) (lf 7315628109) (lf 3162371)) (node (node (lf 12013707411) (lf 14630666330) (lf 12013707411) (lf 12013707411)) (lf 35737416622121) (lf 7852466261) (lf 3359031)) (node (lf 85232590957988797898440714) (lf 1396146124410372118) (lf 14832853149) (lf 3359083))) (node (node (node (lf 4764852231) (lf 10469810204) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 7047094345) (lf 62129722695761)) (node (node (lf 81605370651179753903570950) (lf 14630469686) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 58827831894059) (lf 12322848423588720623630) (lf 3326217)) (node (node (lf 117108525703317) (lf 131957099724906) (lf 117108525703317) (lf 117108525703317)) (lf 97318524493969) (lf 1777863) (lf 3506497)) (node (lf 120409073868939) (lf 106115288604825) (lf 12987084340327049003040) (lf 3473779))) (node (node (node (lf 84122371432583) (lf 10604027934) (lf 84122371432583) (lf 84122371432583)) (lf 434221) (lf 50033081294923) (lf 63228563054643)) (node (node (lf 113811198697607) (lf 131953878499386) (lf 113811198697607) (lf 113811198697607)) (lf 8633913991695749628042) (lf 62127843434513) (lf 3244315)) (node (lf 87421443301511) (lf 32439150206995) (lf 119311240331416) (lf 3244363)) (node (lf 121506572230805) (lf 12550840477) (lf 57731273482279) (lf 3408255))) (node (node (node (lf 9597722763) (lf 13825761358) (lf 9597722763) (lf 9597722763)) (lf 30239724199943) (lf 129207314800843) (lf 70926621024313)) (node (node (lf 114910844690577) (lf 15704342595) (lf 114910844690577) (lf 114910844690577)) (lf 26941189316623) (lf 1728595) (lf 3244331)) (node (lf 7969822190145161560200) (lf 7852204085) (lf 120960977551514) (lf 3342685)) (node (lf 720663361889681550) (lf 1441222253865205792) (lf 108807751488355205353373736) (lf 119856431841296)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 2214830097) (lf 12027628456416746422278) (lf 13429734148748914294828)) (node (node (lf 17043571204103) (lf 119858445107246) (lf 17043571204103) (lf 17043571204103)) (lf 12416589993) (lf 13758980237) (lf 3227907)) (node (node (lf 14161207443) (lf 15704342629) (lf 14161207443) (lf 14161207443)) (lf 62125695688721) (lf 7852433429) (lf 3506487)) (node (lf 120407194837147) (lf 66524279136309) (lf 778331) (lf 3178861))) (node (node (node (lf 10134560903) (lf 131951865233436) (lf 10134560903) (lf 10134560903)) (lf 864779649745649808) (lf 14027399367) (lf 13577380161132188991536)) (node (node (lf 113809185431691) (lf 15704342582) (lf 113809185431691) (lf 113809185431691)) (lf 90068884478223274941366282) (lf 114912858300559) (lf 3244303)) (node (node (lf 1237015) (lf 16107110512) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 1728663) (lf 3195205)) (node (lf 1286173) (lf 1531963) (lf 1859683) (lf 3342709))) (node (node (node (lf 110511187435657) (lf 131951999451166) (lf 110511187435657) (lf 110511187435657)) (lf 1482915) (lf 50033081278475) (lf 1666395090623021106)) (node (node (lf 7600842263877932630150) (lf 113262583201856) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 7315267629) (lf 7583965201) (lf 3408159)) (node (lf 10671546503) (lf 63225878470707) (lf 51133398212635) (lf 3490127)) (node (lf 14832378013) (lf 12953493661) (lf 1612345848116297766) (lf 3539327))) (node (node (node (lf 11476787339) (lf 1876131) (lf 11476787339) (lf 11476787339)) (lf 88858040197222780681601030) (lf 981897982156300426) (lf 13872528070710125068344)) (node (node (lf 7674638256168252850316) (lf 119860592590926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1360112928808026126) (lf 12470404363979179180050) (lf 3359023)) (node (lf 32437673631771) (lf 1482931) (lf 6241869909) (lf 3490145)) (node (lf 87971601760398) (lf 106115221553312) (lf 59930564976683) (lf 131951059927056)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 4362346513) (lf 13490512007) (lf 15906726093)) (node (node (lf 43433863553039) (lf 128654538260526) (lf 43433863553039) (lf 43433863553039)) (lf 15637881001) (lf 15906611405) (lf 3326211)) (node (node (lf 15944596496403) (lf 933989) (lf 15944596496403) (lf 15944596496403)) (lf 62126769446953) (lf 14295916693) (lf 3440955)) (node (lf 120407060603019) (lf 31339772715033) (lf 6376087583) (lf 3285391))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (lf 352291) (lf 14564335817) (lf 132507057660081)) (node (node (lf 96217938927759) (lf 105565599039546) (lf 96217938927759) (lf 96217938927759)) (lf 129204361732267) (lf 114363102478478) (lf 3277077)) (node (lf 30238650343447) (lf 106114751733905) (lf 8120901717) (lf 3342661)) (node (lf 51129237069837) (lf 172627285327898) (lf 827491) (lf 3449251))) (node (node (node (lf 900812294652559497) (lf 11678277678) (lf 900812294652559497) (lf 900812294652559497)) (lf 1482925) (lf 99740291179273090748661770) (lf 66528305913909)) (node (node (lf 44533509398543) (lf 12885737536) (lf 44533509398543) (lf 44533509398543)) (lf 1450157) (lf 132505178595529) (lf 3178789)) (node (lf 84628054252200188107210760) (lf 92487031319405306755432466) (lf 12765570287955624935450) (lf 3277139)) (node (lf 1302559) (lf 1581213) (lf 66528037642343) (lf 9663963152))) (node (node (node (lf 13624500363) (lf 15704809578) (lf 13624500363) (lf 13624500363)) (lf 1384489) (lf 1679437) (lf 1056863)) (node (node (lf 1812111379) (lf 128656685744206) (lf 1812111379) (lf 1812111379)) (lf 792729753094504590) (lf 120410819158163) (lf 3522863)) (node (lf 50031738724379) (lf 2007221) (lf 51133398229021) (lf 3342691)) (node (lf 35736342749213) (lf 811075) (lf 1630362445917274154) (lf 86871619387416)))) (node (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 5436416071) (lf 132507057627309)) (node (node (lf 25840603750407) (lf 12482723894) (lf 25840603750407) (lf 25840603750407)) (lf 32438747504683) (lf 44535523139599) (lf 3482023)) (node (node (lf 86321931657363) (lf 15704342630) (lf 86321931657363) (lf 86321931657363)) (lf 106114751783085) (lf 16443482325) (lf 3350935)) (node (lf 102815008776331) (lf 66524816023605) (lf 8657805393) (lf 3482023))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (lf 1400995) (lf 14564270217) (lf 132506722107568)) (node (node (lf 113810124955787) (lf 12483076154) (lf 113810124955787) (lf 113810124955787)) (lf 129205167022219) (lf 5436465229) (lf 3375385)) (node (lf 10256524826167014998022) (lf 8855301943827363070096) (lf 8120901657) (lf 3293511)) (node (lf 10478164982626875817996) (lf 102816283967642) (lf 1876195) (lf 3219847))) (node (node (node (lf 5033287691) (lf 12483584058) (lf 5033287691) (lf 5033287691)) (lf 1368103) (lf 113813212455051) (lf 70926621122617)) (node (node (lf 114908697059469) (lf 12885884992) (lf 114908697059469) (lf 114908697059469)) (lf 1941677) (lf 132505178546321) (lf 3309861)) (node (lf 7969714099905612644488) (lf 1482805) (lf 121510733373595) (lf 3391835)) (node (lf 10551960966121102950414) (lf 1581121) (lf 66527500754985) (lf 102264245534736))) (node (node (node (lf 112709673787531) (lf 1335410) (lf 112709673787531) (lf 112709673787531)) (lf 3825606697) (lf 5167996941) (lf 8658034753)) (node (node (lf 5570224147) (lf 15369715802) (lf 5570224147) (lf 5570224147)) (lf 96218677297294) (lf 5973385299) (lf 3277107)) (node (lf 50029859659787) (lf 30239992635415) (lf 14832853205) (lf 3178857)) (node (lf 2214846489) (lf 1745097) (lf 129758144512170) (lf 10200989720))))) (node (node (node (node (node (lf 155659) (lf 15369175064) (lf 155659) (lf 155659)) (lf 35736342732825) (lf 1630279) (lf 62129722712109)) (node (node (lf 1171471) (lf 105564793733166) (lf 1171471) (lf 1171471)) (lf 12416524455) (lf 14027432139) (lf 3187075)) (node (node (lf 14161191059) (lf 14630715482) (lf 14161191059) (lf 14161191059)) (lf 26941189333009) (lf 5973385237) (lf 3408183)) (node (lf 87421711769747) (lf 1515577) (lf 14832803997) (lf 3391851))) (node (node (node (lf 4764917767) (lf 15369207836) (lf 4764917767) (lf 4764917767)) (lf 106113677893777) (lf 5436416009) (lf 62129722695729)) (node (node (lf 81605370723237347941498886) (lf 827446) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 58827026554891) (lf 12322848423588720590862) (lf 3178765)) (node (node (lf 810733705035423890) (lf 15704408170) (lf 810733705035423890) (lf 810733705035423890)) (lf 132503030849705) (lf 14564253847) (lf 3522881)) (node (lf 6862900449933387776138) (lf 105565532881064) (lf 12987084340327048937504) (lf 3539315))) (node (node (node (lf 110510650499207) (lf 15369224222) (lf 110510650499207) (lf 110510650499207)) (lf 10773348927599370633250) (lf 58829174317131) (lf 1666395641519816786)) (node (node (lf 113811198828687) (lf 12483182650) (lf 113811198828687) (lf 113811198828687)) (lf 3288703019) (lf 7583965261) (lf 3375389)) (node (lf 10671562903) (lf 63225878454323) (lf 1794139) (lf 3342667)) (node (lf 10537361549) (lf 1532085) (lf 57731273252903) (lf 3441023))) (node (node (node (lf 10403029131) (lf 14631067738) (lf 10403029131) (lf 10403029131)) (lf 56628540203047) (lf 120410416439435) (lf 66527500640313)) (node (node (lf 6493974569610265067656) (lf 16107044931) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1360113478899417126) (lf 63228026200147) (lf 3260715)) (node (lf 1269787) (lf 7852171285) (lf 990912328639266970) (lf 3318163)) (node (lf 720663361889681550) (lf 11806492703664302850080) (lf 132506789159081) (lf 15369109520)))) (node (node (node (node (lf 1335431) (lf 10201481240) (lf 1335431) (lf 1335431)) (lf 4362346525) (lf 12027736542807803314182) (lf 16175177963)) (node (node (lf 25839664226311) (lf 11677769774) (lf 25839664226311) (lf 25839664226311)) (lf 11879653513) (lf 14832771277) (lf 3260675)) (node (node (lf 14161240211) (lf 15705350250) (lf 14161240211) (lf 14161240211)) (lf 35737416605713) (lf 14564368595) (lf 3522871)) (node (lf 102814874558611) (lf 35737953558569) (lf 778319) (lf 3244397))) (node (node (node (lf 11208302727) (lf 10469916700) (lf 11208302727) (lf 11208302727)) (lf 864779649611399312) (lf 14564270279) (lf 13577380161132188794928)) (node (node (lf 87420906365063) (lf 16107044918) (lf 87420906365063) (lf 87420906365063)) (lf 90068884532266470469812234) (lf 113813078204559) (lf 3375377)) (node (node (lf 17044108140563) (lf 983154) (lf 17044108140563) (lf 17044108140563)) (lf 106114751766673) (lf 1630359) (lf 3227973)) (node (lf 18143888236565) (lf 32439015923739) (lf 63229100089443) (lf 3252619))) (node (node (node (lf 110512261177481) (lf 10604134430) (lf 110512261177481) (lf 110512261177481)) (lf 1417385) (lf 58829174300683) (lf 2007157)) (node (node (lf 7600842271574514024582) (lf 119859653066816) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 11879686315) (lf 101553901283135817486237712) (lf 3440927)) (node (lf 1253401) (lf 63225610002451) (lf 50033349713947) (lf 3539279)) (node (lf 121506572181645) (lf 1581237) (lf 1612345848116068390) (lf 83572547584016))) (node (node (node (lf 13624270987) (lf 835619) (lf 13624270987) (lf 13624270987)) (lf 96218610196615) (lf 1053955576194228362) (lf 13872528070709319761976)) (node (node (lf 7674638256168252850312) (lf 13825253454) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318524510375) (lf 12470512450370236071954) (lf 3408175)) (node (lf 50029859676187) (lf 1515701) (lf 6241869901) (lf 3514795)) (node (lf 87421510402190) (lf 581699) (lf 58830516477995) (lf 9664610320)))) (node (node (node (node (lf 89070240874630) (lf 10940022812) (lf 89070240874630) (lf 89070240874630)) (lf 88521357631641) (lf 13893165191) (lf 15906726061)) (node (node (lf 25840603750411) (lf 131953073193006) (lf 25840603750411) (lf 25840603750411)) (lf 15637749897) (lf 8707854109071898132620) (lf 3350935)) (node (node (lf 46732801122323) (lf 1876082) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 14832836821) (lf 3473723)) (node (lf 120409073885339) (lf 66524279136297) (lf 6375989279) (lf 3375473))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (lf 417827) (lf 15638077641) (lf 132506990739664)) (node (node (lf 113810124972175) (lf 12482797626) (lf 113810124972175) (lf 113810124972175)) (lf 102816082649227) (lf 114363102445710) (lf 3211543)) (node (lf 30238247673863) (lf 132504104607913) (lf 5973385241) (lf 3162439)) (node (lf 51129505521685) (lf 1414162721943142426) (lf 860261) (lf 3506553))) (node (node (node (lf 1138699) (lf 442403) (lf 1138699) (lf 1138699)) (lf 1876141) (lf 99740291233316286277107722) (lf 13724904574675183108148)) (node (node (lf 82209907429028706310520840) (lf 128655746220096) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 11879686285) (lf 114912858284177) (lf 3195173)) (node (lf 119309428007063) (lf 102816485367955) (lf 12765570287405265141786) (lf 3342675)) (node (lf 17044242358287) (lf 1482909) (lf 62129454243913) (lf 10939924496))) (node (node (node (lf 7453250302387237781643) (lf 16107044899) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288670247) (lf 5436448843) (lf 25636634718)) (node (node (lf 3422724115) (lf 131955220676686) (lf 3422724115) (lf 3422724115)) (lf 96768768688294) (lf 14698569875) (lf 3178801)) (node (lf 32437673615379) (lf 31339772796967) (lf 6241820701) (lf 3408231)) (node (lf 2214846493) (lf 630857) (lf 1630361895557480490) (lf 10200834072)))) (node (node (node (node (lf 4764803079) (lf 105563585773596) (lf 4764803079) (lf 4764803079)) (lf 106113677910169) (lf 5973286983) (lf 15906480301)) (node (node (lf 43432789794823) (lf 12885426230) (lf 43432789794823) (lf 43432789794823)) (lf 58827026571307) (lf 44535523106831) (lf 3514795)) (node (node (lf 117108257235091) (lf 16107044966) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526737) (lf 14832803989) (lf 3375425)) (node (lf 120407194820747) (lf 66524816023593) (lf 6241787937) (lf 3359091))) (node (node (node (lf 7305658333200028598407) (lf 10603749406) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466531) (lf 15638012041) (lf 1085497268139327664)) (node (node (lf 113811198697611) (lf 15369453626) (lf 113811198697611) (lf 113811198697611)) (lf 6862972516324592599178) (lf 5436465225) (lf 3424537)) (node (lf 10256632912558071889926) (lf 1466419) (lf 12691900403601361141784) (lf 3342663)) (node (lf 10478164982626875768844) (lf 12953542837) (lf 1908965) (lf 3416479))) (node (node (node (lf 2885902347) (lf 12885426211) (lf 2885902347) (lf 2885902347)) (lf 30239724216359) (lf 129207314784459) (lf 66528306077785)) (node (node (lf 88520417992841) (lf 13825065027) (lf 88520417992841) (lf 88520417992841)) (lf 1433647) (lf 1080978823360118984) (lf 3326245)) (node (lf 7969822190145161576596) (lf 3825639475) (lf 120410684874907) (lf 3490139)) (node (lf 88521357615255) (lf 35737953509409) (lf 66528037642313) (lf 105562780467216))) (node (node (node (lf 112711552835723) (lf 983075) (lf 112711552835723) (lf 112711552835723)) (lf 7046832169) (lf 6241787981) (lf 1056881)) (node (node (lf 3422773267) (lf 14630568026) (lf 3422773267) (lf 3422773267)) (lf 1450033) (lf 6241820755) (lf 3309875)) (node (lf 50031738740763) (lf 1396146674501828646) (lf 121510733455517) (lf 3211625)) (node (lf 35736342749201) (lf 1745101) (lf 129758144315562) (lf 102264782405656))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201382936) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2214830105) (lf 56630151028807) (lf 59930564993069)) (node (node (lf 17043571204107) (lf 11677491246) (lf 17043571204107) (lf 17043571204107)) (lf 11342766217) (lf 14832738507) (lf 3195139)) (node (node (lf 10403111059) (lf 835685) (lf 10403111059) (lf 10403111059)) (lf 35737416622097) (lf 7852499029) (lf 3424567)) (node (lf 87421711769739) (lf 35737953558581) (lf 14832738461) (lf 3457387))) (node (node (node (lf 4765048839) (lf 10469818396) (lf 4765048839) (lf 4765048839)) (lf 106113677861009) (lf 7047159881) (lf 62129454063665)) (node (node (lf 87420906365067) (lf 1876022) (lf 87420906365067) (lf 87420906365067)) (lf 58827831861259) (lf 12322848423038629232654) (lf 3162383)) (node (node (lf 954862087519248530) (lf 15704457322) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783057) (lf 1728711) (lf 3547567)) (node (lf 8043492070650799079562) (lf 105565532881048) (lf 12987084340326780502048) (lf 3277173))) (node (node (node (lf 92919001325703) (lf 10604036126) (lf 92919001325703) (lf 92919001325703)) (lf 1384611) (lf 58829040082955) (lf 1666395641519816754)) (node (node (lf 6420178585566483398790) (lf 12483231802) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 7315234859) (lf 7583965257) (lf 3490077)) (node (lf 10268893319) (lf 63225475784723) (lf 51133398278219) (lf 3359055)) (node (lf 121506572230797) (lf 1532077) (lf 56631493189671) (lf 3473791))) (node (node (node (lf 13624254603) (lf 1876003) (lf 13624254603) (lf 13624254603)) (lf 56628003266567) (lf 129206509461643) (lf 13872528070710125199448)) (node (node (lf 7674566190327676371080) (lf 933955) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1360113478899417102) (lf 63227623530515) (lf 3309867)) (node (lf 17044376608787) (lf 11363716797751741530132) (lf 120410617757850) (lf 3375457)) (node (lf 87971601793174) (lf 12953526433) (lf 128108407095464) (lf 9664512016)))) (node (node (node (node (lf 1204363) (lf 10201530392) (lf 1204363) (lf 1204363)) (lf 2214797329) (lf 13893181639) (lf 132507057873101)) (node (node (lf 25840603766799) (lf 15369355310) (lf 25840603766799) (lf 25840603766799)) (lf 15637815465) (lf 15906513101) (lf 3285391)) (node (node (lf 14161436819) (lf 16107044965) (lf 14161436819) (lf 14161436819)) (lf 62126769446957) (lf 14832804051) (lf 3359035)) (node (lf 120407060603027) (lf 35737953558553) (lf 778271) (lf 3309933))) (node (node (node (lf 13355786375) (lf 10469965852) (lf 13355786375) (lf 13355786375)) (lf 1335331) (lf 15638012103) (lf 13577380161131920359472)) (node (node (lf 96216999387271) (lf 933942) (lf 96216999387271) (lf 96216999387271)) (lf 102816082665643) (lf 114363102478534) (lf 3490065)) (node (lf 30238247673875) (lf 132504104607917) (lf 118761350283414) (lf 3260741)) (node (lf 51129505521691) (lf 172627285393450) (lf 106993846205060452603936802) (lf 3375481))) (node (node (node (lf 900812294115631238) (lf 10604183582) (lf 900812294115631238) (lf 900812294115631238)) (lf 1482921) (lf 58829979607051) (lf 66528306159701)) (node (node (lf 1187857) (lf 12885729344) (lf 1187857) (lf 1187857)) (lf 1417387) (lf 132505178595533) (lf 3490079)) (node (lf 48932092846103) (lf 63225878437907) (lf 12765570287955625001034) (lf 3211601)) (node (lf 14832345237) (lf 12953428125) (lf 1612345298024710182) (lf 85771570872336))) (node (node (node (lf 11476885643) (lf 1335398) (lf 11476885643) (lf 11476885643)) (lf 95668787273890) (lf 1053962173263995018) (lf 1941725)) (node (node (lf 7674638256168252833928) (lf 15369617486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 97318524510351) (lf 14698586323) (lf 3440943)) (node (lf 50029725442067) (lf 12416622741) (lf 6241869853) (lf 3539297)) (node (lf 1318945) (lf 614467) (lf 1630362445917470794) (lf 9664659472)))) (node (node (node (node (lf 1105927) (lf 95667980976156) (lf 1105927) (lf 1105927)) (lf 88521357631633) (lf 113263121064070) (lf 16175177933)) (node (node (lf 43432789794827) (lf 11677876270) (lf 43432789794827) (lf 43432789794827)) (lf 8560118009301034123400) (lf 1695823) (lf 3416479)) (node (node (lf 46732801187861) (lf 983141) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 16443449557) (lf 3506491)) (node (lf 102815008776339) (lf 66524279136281) (lf 6241853521) (lf 3441009))) (node (node (node (lf 11208417415) (lf 10603642910) (lf 11208417415) (lf 11208417415)) (lf 811043) (lf 14027399305) (lf 132506990739632)) (node (node (lf 113811198713999) (lf 113262180548666) (lf 113811198713999) (lf 113811198713999)) (lf 129205167055019) (lf 113813011087502) (lf 3277079)) (node (lf 30238650327059) (lf 132503030800529) (lf 8120901705) (lf 3211591)) (node (lf 10477894764999764770828) (lf 12550824107) (lf 893029) (lf 3539321))) (node (node (node (lf 1812062219) (lf 1335350) (lf 1812062219) (lf 1812062219)) (lf 1876149) (lf 120410416455883) (lf 13724918087123332661300)) (node (node (lf 82209907429036952849072140) (lf 131954281152576) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 15906250925) (lf 132505178595473) (lf 3227941)) (node (lf 119307280490633) (lf 102266662445218) (lf 121510733439179) (lf 3211609)) (node (lf 10551960966121102983190) (lf 1417373) (lf 62129454243881) (lf 95667175669776))) (node (node (node (lf 9887797121270329483274) (lf 16107462768) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 3825541159) (lf 6241755211) (lf 8658034801)) (node (node (lf 1812127763) (lf 13825359950) (lf 1812127763) (lf 1812127763)) (lf 96768768688270) (lf 119860996235410) (lf 3211569)) (node (lf 50029859659795) (lf 31339772796951) (lf 6241755165) (lf 3424615)) (node (lf 18144022437905) (lf 11953940565911115726914) (lf 130307900137643) (lf 10939990040)))) (node (node (node (node (lf 1543626759) (lf 113260167282716) (lf 1543626759) (lf 1543626759)) (lf 106113677910161) (lf 7047028807) (lf 8855504637150434525356)) (node (node (lf 43433863536647) (lf 548918) (lf 43433863536647) (lf 43433863536647)) (lf 58827831877675) (lf 43435743043599) (lf 3547567)) (node (node (lf 117108525670547) (lf 933990) (lf 117108525670547) (lf 117108525670547)) (lf 132503030849709) (lf 9003002018649834406036) (lf 3440961)) (node (lf 120409073901723) (lf 66524816023577) (lf 5973352481) (lf 3391859))) (node (node (node (lf 1122313) (lf 113260301500446) (lf 1122313) (lf 1122313)) (lf 1859747) (lf 8560262142083443769480) (lf 64329148555347)) (node (node (lf 96217938911367) (lf 12483084346) (lf 96217938911367) (lf 96217938911367)) (lf 8633859947400709554314) (lf 7583965263) (lf 3490073)) (node (lf 87421443301523) (lf 32439284441139) (lf 14564368537) (lf 3162443)) (node (lf 10805813403) (lf 12953542829) (lf 1941733) (lf 3359103))) (node (node (node (lf 5033385995) (lf 12886237248) (lf 5033385995) (lf 5033385995)) (lf 56628003282983) (lf 120410282221707) (lf 66528306077753)) (node (node (lf 97317584773263) (lf 1876035) (lf 97317584773263) (lf 97317584773263)) (lf 26941189349415) (lf 941365585509941392) (lf 3211559)) (node (lf 7969822186296669536392) (lf 7852171315) (lf 120960977617098) (lf 3244381)) (node (lf 88521357615247) (lf 1441222253865271344) (lf 66528037642281) (lf 9664225296))) (node (node (node (lf 95118293082253) (lf 1335416) (lf 95118293082253) (lf 95118293082253)) (lf 7046897705) (lf 7315529805) (lf 8657969217)) (node (node (lf 5570453523) (lf 128657491050586) (lf 5570453523) (lf 5570453523)) (lf 35737416622125) (lf 7852433491) (lf 3391797)) (node (lf 50031738707987) (lf 1396146674501828630) (lf 14832853197) (lf 3309929)) (node (lf 2214846481) (lf 1876173) (lf 129207784521898) (lf 105563317338136))))) (node (node (node (node (node (lf 1138823) (lf 128653061865496) (lf 1138823) (lf 1138823)) (lf 35736342732817) (lf 56630151012359) (lf 13429720636300764741676)) (node (node (lf 25839664226315) (lf 113261375242286) (lf 25839664226315) (lf 25839664226315)) (lf 15637749927) (lf 15906480331) (lf 3219847)) (node (node (lf 12013723795) (lf 1876070) (lf 12013723795) (lf 12013723795)) (lf 62126769446959) (lf 6241820693) (lf 3473719)) (node (lf 102815008792731) (lf 31339772813337) (lf 995415378645057692) (lf 3539307))) (node (node (node (lf 9597689991) (lf 128653330300956) (lf 9597689991) (lf 9597689991)) (lf 864779649745649816) (lf 7047028745) (lf 13577380161132188991568)) (node (node (lf 96216999387275) (lf 835638) (lf 96216999387275) (lf 96216999387275)) (lf 90067113590792198824411146) (lf 114912858300615) (lf 3211535)) (node (node (lf 954862087519273109) (lf 16107061360) (lf 954862087519273109) (lf 954862087519273109)) (lf 132504104607919) (lf 14161600663) (lf 3178821)) (node (lf 8043618171440365453450) (lf 105565532782744) (lf 12987084339227268874272) (lf 3309941))) (node (node (node (lf 92919001391241) (lf 128653464518686) (lf 92919001391241) (lf 92919001391241)) (lf 1417379) (lf 58829979639883) (lf 1666395641519685682)) (node (node (lf 7600770206283894702214) (lf 12885450816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288702989) (lf 5436416017) (lf 3359007)) (node (lf 10671546515) (lf 32439284424723) (lf 51133398278171) (lf 3457359)) (node (lf 14832345243) (lf 1532061) (lf 1612345848116297798) (lf 3506559))) (node (node (node (lf 10403045515) (lf 1335397) (lf 10403045515) (lf 10403045515)) (lf 56628540137479) (lf 129207314768011) (lf 13872528070710125199416)) (node (node (lf 7674638247921714299016) (lf 983107) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1360113478899384334) (lf 63228026183699) (lf 3326251)) (node (lf 17044376608779) (lf 12416622771) (lf 1810525) (lf 3440993)) (node (lf 87971601793166) (lf 12953460897) (lf 1925227) (lf 128652524994576)))) (node (node (node (node (lf 1335435) (lf 86871887822876) (lf 1335435) (lf 1335435)) (lf 4362346521) (lf 113812943986823) (lf 132507057873069)) (node (node (lf 43432789811215) (lf 11677777966) (lf 43432789811215) (lf 43432789811215)) (lf 12416524425) (lf 14027432077) (lf 3293443)) (node (node (lf 7748434236364146507923) (lf 16108003440) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416572945) (lf 16443416787) (lf 3391803)) (node (lf 102814874558603) (lf 66524816023607) (lf 6376087631) (lf 3342701))) (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (lf 319523) (lf 13490512009) (lf 111225898279994892218925104)) (node (node (lf 113809185431687) (lf 983094) (lf 113809185431687) (lf 113809185431687)) (lf 96218878664843) (lf 936862535504150670) (lf 3178773)) (node (lf 17044108140551) (lf 132503030833297) (lf 1777753) (lf 3293509)) (node (lf 51129237069845) (lf 172627285393434) (lf 15302680738) (lf 3424633))) (node (node (node (lf 900812294652502150) (lf 11677319203) (lf 900812294652502150) (lf 900812294652502150)) (lf 1876137) (lf 99739700883462732043010058) (lf 66528306159669)) (node (node (lf 26939175854093) (lf 15369502784) (lf 26939175854093) (lf 26939175854093)) (lf 15906218155) (lf 114912858316945) (lf 3522847)) (node (lf 84628054252200188107210772) (lf 92484965266054652776169490) (lf 12765570287955625000986) (lf 3162451)) (node (lf 8117288054694580748428) (lf 1581229) (lf 1908841) (lf 86871082516496))) (node (node (node (lf 13624369291) (lf 15704342563) (lf 13624369291) (lf 13624369291)) (lf 92370185240710) (lf 1053962173398212746) (lf 16376496348)) (node (node (lf 1204243) (lf 13825261646) (lf 1204243) (lf 1204243)) (lf 97318524477583) (lf 14295916691) (lf 3457327)) (node (lf 32437539397643) (lf 1482901) (lf 51133398294557) (lf 3309923)) (node (lf 18144022470673) (lf 680003) (lf 1630362445917470762) (lf 85772107743256)))) (node (node (node (node (lf 1006706695) (lf 10469425180) (lf 1006706695) (lf 1006706695)) (lf 106113677910173) (lf 1646665) (lf 16175177901)) (node (node (lf 43433863536651) (lf 11677925422) (lf 43433863536651) (lf 43433863536651)) (lf 1400875) (lf 44535523139655) (lf 3449251)) (node (node (lf 10182981059645553156114) (lf 1876088) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 91882494649641645356941328) (lf 14564368533) (lf 3522875)) (node (lf 120407194820755) (lf 35737953542169) (lf 6241853473) (lf 3457393))) (node (node (node (lf 13355901063) (lf 102265185058846) (lf 13355901063) (lf 13355901063)) (lf 1368227) (lf 15638143177) (lf 132506990543024)) (node (node (lf 96217938911371) (lf 119859250413626) (lf 96217938911371) (lf 96217938911371)) (lf 129204361715851) (lf 1712209) (lf 3293463)) (node (lf 30238650327047) (lf 132504104607889) (lf 5973286937) (lf 3260743)) (node (lf 10478164982626875818004) (lf 12550758555) (lf 958565) (lf 3187075))) (node (node (node (lf 2885804043) (lf 12482723875) (lf 2885804043) (lf 2885804043)) (lf 1026919682631073954) (lf 129206509478091) (lf 134705476960436)) (node (node (lf 79724190736521) (lf 12885835840) (lf 79724190736521) (lf 79724190736521)) (lf 1417357) (lf 132505178579089) (lf 3260709)) (node (lf 6789122479188201341064) (lf 98968060313746) (lf 121510733439131) (lf 3359067)) (node (lf 10551960966121102983182) (lf 864793395117523100) (lf 66527500755017) (lf 9664118800))) (node (node (node (lf 86321394720907) (lf 933923) (lf 86321394720907) (lf 86321394720907)) (lf 7046766631) (lf 7315497035) (lf 1056889)) (node (node (lf 3422740499) (lf 13825409102) (lf 3422740499) (lf 3422740499)) (lf 96768768655502) (lf 1744981) (lf 3162419)) (node (lf 32437673615371) (lf 31339772698647) (lf 12839352759550854397980) (lf 3457383)) (node (lf 35736342749209) (lf 1679561) (lf 129758144512202) (lf 95667712540696)))) (node (node (node (node (lf 2617368583) (lf 119857237147676) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 5973352521) (lf 1974385)) (node (node (lf 43433863667727) (lf 13825065014) (lf 43433863667727) (lf 43433863667727)) (lf 32438747488267) (lf 12322848423588720623686) (lf 3383707)) (node (node (lf 99516339658901) (lf 983142) (lf 99516339658901) (lf 99516339658901)) (lf 106114751783081) (lf 1777875) (lf 3473729)) (node (lf 120409073868947) (lf 106115288703129) (lf 12987084340327049003088) (lf 3424627))) (node (node (node (lf 9740205152083657170950) (lf 119857371365406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 368681) (lf 1663051) (lf 64329148424243)) (node (node (lf 113810124955783) (lf 128655343566906) (lf 113810124955783) (lf 113810124955783)) (lf 8633913990596238000266) (lf 5436465169) (lf 3522841)) (node (lf 10268893331) (lf 63225610018867) (lf 14564270233) (lf 3195211)) (node (lf 121506840682651) (lf 1581243) (lf 2007269) (lf 3383707))) (node (node (node (lf 5033517067) (lf 13825064995) (lf 5033517067) (lf 5033517067)) (lf 56628540153895) (lf 129206375243915) (lf 66528305946681)) (node (node (lf 114909770817679) (lf 835651) (lf 114909770817679) (lf 114909770817679)) (lf 26941189349391) (lf 1080978823225868432) (lf 3162411)) (node (lf 7969822190145161576584) (lf 3825639445) (lf 120960977617050) (lf 3293533)) (node (lf 87421577519247) (lf 1441222253865271328) (lf 108807456308923179341512744) (lf 113259361976336))) (node (node (node (lf 112710479126669) (lf 11677384750) (lf 112710479126669) (lf 112710479126669)) (lf 7046766601) (lf 5436448781) (lf 1056833)) (node (node (lf 10403094675) (lf 131956025983066) (lf 10403094675) (lf 10403094675)) (lf 26941189365777) (lf 6241853525) (lf 3424565)) (node (lf 50031738707979) (lf 1396146674501730326) (lf 121510733389981) (lf 3342697)) (node (lf 4362346527) (lf 1876181) (lf 1941613) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24b618483131105 0x24b43ea83070fb5 0x24be2c5849e925b 0x8d42e44931897a) (w 0x10c42004933845e 0x12d421484b0926b 0x24e604682e4926f 0x1c6c363c7bf0d8d)) (q (w 0x24f63d886ec9277 0x1c6a49fc5391009 0x24ec1f049418f7e 0x24a429c88089277) (w 0x25160bd81d49287 0x2134462858903fe 0x133c25849479206 0x1c8a4a5c0b51293))) (q (q (w 0x24fc48f47238d3a 0x25363d887ae927f 0x1ec43ca471d8e3a 0x14fc200494f8f5e) (w 0x254e3df86e892a3 0x1ec43b349558f5a 0x25662d289578f5e 0x256e0ff858d0b49)) (q (w 0x1f3c2e883130c59 0x1d9c3ca895b108a 0x257e2e8866492bb 0x258634f87bd0ce5) (w 0x1ef24b1c7bf0ec9 0x19cc3b289658f7e 0x1c324b4c5a512cf 0x13243f2496b8f7e)))) (q (q (q (w 0x13243e7496d9236 0x1d8c36c496f9092 0xfd44b8c2430e5e 0x25d634c877692e7) (w 0x25943d649778b9a 0x257c4bcc67312cb 0x25ee230855c92bf 0x1e4a4bec4831269)) (q (w 0x10024bfc7bd0f7e 0xea4c0c4cf09a6 0x1b3a4c1c4a9086a 0x1eac3c549858d3a) (w 0x181e1fa86070e56 0xbe2356c76b0d59 0x98c1714987856a 0x254e4a987929313))) (q (q (w 0x20a24c5c30707c5 0x19ca4c6c8ff0ada 0x1a743e447c78f8e 0x1b3e367898f8ce6) (w 0x264641982b5106d 0x16924c9c14103d1 0x75a4cac4c9041a 0x26660ff899782f6)) (q (w 0x266e2c4858d107d 0x18b24cec2a105c9 0xf8c2d2899f8cc6 0x268638d87650f26) (w 0xdea37bc7b70ded 0x10b42f249a3871e 0x7e409881d8934b 0x26a64b5871a934f))))) (q (q (q (q (w 0x17da4d5c60b0c65 0xf1c45849ad8c16 0x50c0f449af87a2 0x26ce0a181e49363) (w 0x30c0f349b59066 0x21fc061889e936f 0x215405b80129373 0xf4441c49bb90fe)) (q (w 0x1da63b58768937b 0x1d223a3c7990e8d 0x1a5c38247498ed6 0x6340c88012937f) (w 0x1d5e3df87569383 0x1a6c38a49c38eca 0x271e3dd870e938b 0x27143ad49c98d92))) (q (q (w 0x272e4318012938b 0x4a4e6c85d0025 0x60c0c289cf90b2 0x274e279801293a3) (w 0x1c2a3e1c7c30ce5 0x11542b0498f931e 0x14f44a849d58afa 0x222406188e892a3)) (q (w 0x272c05c88e893af 0x276e34c86ee93b3 0x26ca38fc71f05ce 0x274c2b249dd8436) (w 0x21a6434801293a7 0x66c00949df8802 0x23e24f1c19713c3 0x1efc38049e58b12)))) (q (q (q (w 0x16f42df866e93cf 0x1b2e4df86ca93d3 0x1f124f5c8550025 0x19cc37789ed8f32) (w 0x1bc24f7c2e70ddf 0xabc17a46f18d3a 0x27c62be8400855f 0x79a34dc69b0d99)) (q (w 0xc6412b46cd8172 0x27d606182f493e7 0x1b6a4fbc72707e9 0x25c2349c2430d26) (w 0x79a1afc3f506be 0x4f40f246db816e 0x27ca4fcc19512e3 0x6740f549f3863e))) (q (q (w 0x27f605c89cc93f7 0x27fe05c80b7110d 0x6740cc81951395 0x27f64fe88c89403) (w 0x280e0cc81950025 0x7aa502c2b50bf5 0x271c3814a078186 0xe04505c3af1413)) (q (w 0x283e0cb81e4941b 0x1d163b287bf0e89 0x12ca3dfc7bb0eb1 0x19dc4264a11881a) (w 0x19fc33b88d89427 0x285e33b88ae942b 0x157249ec93d0e09 0x25043de4a1988c6)))))) (q (q (q (q (q (w 0x172a50dc67307c2 0x21440094a1d8ba2 0x28864308012943f 0x211a511c58d1089) (w 0x16344258a258b56 0x28a62c68842944f 0x247a515c58d1061 0x10cc2f24a2d8cee)) (q (w 0x2092517c6370c6a 0x28c645e884502d2 0x24a2519c6cf03b1 0x18e251ac67b0cee) (w 0x1e5a51bc431086e 0xb642fd47978d32 0xfec26f4a39859a 0x253c3354a3b87f2))) (q (q (w 0x28f615083b0929f 0xe961d3824d0749 0xf8a1d3c30507c5 0x1c7e33883050e3e) (w 0x1e7a51fc4e10a59 0x17fc31a4a418f62 0x291620984b29487 0x50c523c21303c9)) (q (w 0xf7c4a087809493 0x1594242846a9283 0x29360618a4b8abe 0xea527c2db13ae) (w 0x1c7c3f04a518826 0x232c4eb80b304c6 0x20c2c5858911d2 0x295605f801294a7)))) (q (q (q (w 0x295e450826311f5 0x14b252cc2630e3d 0x11542558a5b92a2 0x2976279813f0aca) (w 0x2bc4198a590f9d 0x1f3a52fc0830182 0x2bc52f8a618422 0x297e2c6858b107a)) (q (w 0xcec1a483b9106d 0x1e6c2f98645052e 0x19a43d6869f0f02 0x4c52e87f10a72) (w 0x20f4338843f08c6 0x163442588350b16 0x299620984b494c7 0x18cc4244a678026))) (q (q (w 0x67c5314a698bfe 0xa4421e4a6b8012 0x29be3d6866a94db 0x29c60a481470025) (w 0x29ce2b281eb08c6 0x278253ac4b70965 0x7a40f381050292 0x29de10d89b093c3)) (q (w 0x29ce0f5852914e5 0x29e61ef89a9075d 0xdea38fc2110e3d 0xa84174893d927a) (w 0xb3415e4a7b8692 0x29f253fc3b914fb 0x1a02540c3b900d2 0x143688a838f6e))))) (q (q (q (q (w 0xa6c1518a858486 0x2a263268668950f 0x16cc12186030bc1 0x8fc2ea86089517) (w 0xfd42998a891516 0xa8c2f785f3088a 0x1a1435a80050272 0x1b4439387790f12)) (q (w 0x1cdc34186870d1a 0x8c20487330e6a 0x17342d983eb083a 0x1c143ba837f0b92) (w 0x1a5434b87ad0f06 0x1ba437586ed0d3e 0x16ac2c6858b0ce2 0x20dc05987d8847f))) (q (q (w 0x14e43344445916a 0x1a363dd879c8d0f 0x28840cb84f3149d 0x27fc4eb8887017a) (w 0x1cde15082e88d6b 0x28ac3f88a5d0025 0x1de606180bb1452 0x49235ac6b51079)) (q (w 0x86c3ff41258a2e 0x65c52e45179192 0x203405f80b90026 0x213448b88f710fa) (w 0xe3c4694a4f9206 0x1a040024a8b924a 0x85c0f346818d06 0x271c3b94a8d8312)))) (q (q (q (w 0xe541a4892a8ee7 0x12ca547c37f0702 0x4443404a91806e 0x21c12181b50da2) (w 0xba417f8303019e 0xb2c15f40cf85c6 0x2a4e3dd86ea836b 0x2a5617c81b505ed)) (q (w 0x2a5e11b823905f1 0xe3c4064a95952a 0x26a41d84a99871a 0x2a7611b826c9537) (w 0x2a74528843500a1 0x2314150889680a3 0x21fc1c78882886b 0x2a862c588f4953f))) (q (q (w 0x23da551c58b113d 0x6742af4aa58b16 0x16242c588e8954f 0x2aae131837e9553) (w 0xeca556c4d10801 0x98c1744aaf8692 0x1a7634e87169563 0x23ea38bca731039)) (q (w 0x2ace04189d71562 0x274e23080bf13a5 0x294a343c3950d0d 0x7b410d88cb071e) (w 0x240c0a189b303d6 0x7aa55ac58911f6 0x98c2e64ab78252 0x8f42dc85ae9573))))))) (q (q (q (q (q (q (w 0x2af605f81e89577 0x17f255fc6990e0d 0x17e2560c06d00de 0x118425a4ac38bfe) (w 0x18dc21984dc958b 0x1ac2fe4ac78c6a 0x254c1734ac980d2 0xc2426482630c5e)) (q (w 0x2ac05e87df110e 0x18be041858b0ce2 0x157a4a9c38f07c5 0x18bc51084f30cda) (w 0x17fc30588f30ba2 0x18be2c588ef0bf2 0x2b2e34f870d0759 0x255c3354acd8f26))) (q (q (w 0x14e41ca89578b4e 0xc4c464821b0ffe 0x17442648acd0c5a 0x22d4563834911e6) (w 0x2c415a82ed0fbe 0xa5c0f6858b0ce2 0x1a7c2e88a6e959f 0x1ba454c853911e6)) (q (w 0xba446487ff0c6e 0x87410c80dd01be 0x2b3c44380c904c6 0x2884279855f0ace) (w 0x2a845528aa30ce2 0xa5c041858b11de 0x1324184862c81bb 0x1c7a567c67114df)))) (q (q (q (w 0x1744335471f871e 0x2b1c29c839511e6 0x232410d83e70ffe 0x1ba434f87ad0e3e) (w 0x1f7c443826305d2 0x17d406e80ab017a 0x794041862f052e 0x21844778a7103d6)) (q (w 0x119c55d86710b16 0x11845528aa308b6 0x18be30585f881bb 0xd24568c3bf116d) (w 0xbec31c88fe95a7 0x19ac17385cf0ba2 0x1a7c34b87ad0dda 0xdec56ac7010e0a))) (q (q (w 0x7b4529826315a6 0xe5404184a913ae 0x20040f581e50a72 0x240c47d8ab514e2) (w 0x1624450890110c6 0x374554849508ca 0x163441e40dd8ce2 0x266c2308ad38b16)) (q (w 0x2b66325866e95af 0xecc12c829705f1 0x1c04386837b15b7 0x29e63388a7895bb) (w 0x294256fc2b505e9 0x95a528c2810516 0x17e452886130786 0x2002570c2b515be))))) (q (q (q (q (w 0x272c1ca810b14b6 0x12ac4f288a11206 0x1bc2308457017e 0x296e2c48ad701ba) (w 0x1ffc013895102bd 0x116c0cb83950026 0x2aa45518aa511da 0x1bc53881e914b6)) (q (w 0xe0c2c58ad701ba 0x2184230886294b7 0xdec2978ad495c7 0x22dc08583490a5a) (w 0x275c50089cb04c6 0x2284480890311f6 0x118405f84a90956 0x7a40418a5b0ce2))) (q (q (w 0x16242c58ae314e2 0x2b5656b80dd00de 0x19ac30585d111e5 0x1a7c15d87ad0bf2) (w 0xdec4648701079e 0x824131852f14b2 0xcc3ef88870a5a 0x20741a480ab017a)) (q (w 0x65c0c488b50026 0x2a84477855b033a 0x2b545548aa3154a 0x19c452d81e90106) (w 0x162c5718a711576 0x2b5c06e806f0b12 0x221c1f382f694b7 0x282c1bd825904c6)))) (q (q (q (w 0x22d41a48a791192 0x2a8c55088ef033a 0x7b42c581631552 0x2b5c06e8a5b03ba) (w 0x1744264862c95ab 0x87419387e111fe 0x1c6c3c983e31196 0x22dc1a48add0d3e)) (q (w 0xbdc17c82fb056a 0x19c412c82631112 0x18b256ec1ed0b12 0x282c1bd494f929e) (w 0x2b44573c34915cb 0x23ec56e858902c6 0x58c0ee85891206 0x137c14b862e95a3))) (q (q (w 0x9b417180e11306 0x104c52888890966 0xd2445b8a0115c2 0x1a7c374870106f6) (w 0x19c417d83e30e36 0x279422b81ed1576 0x77448188fb15ba 0x240456888cb02c6)) (q (w 0x2b8c5388a5b1142 0x2b5c06e806f0b16 0x9b656a84610b12 0x28ec528c60b0cdd) (w 0x14b427a850d0a1e 0x104c11584b312a2 0x7745008195030e 0x2b761a48a789477)))))) (q (q (q (q (q (w 0x7b451d8ae1916e 0x232c0b189e508ae 0x296c450890115a2 0x1bc2c58ae314e2) (w 0x11842c48ad701ba 0xc1c4a74a3b95aa 0x12dc26a88ff0ba2 0x2b7c20988890966)) (q (w 0x14e456e88b71402 0x9b451d82191002 0x240c47d8ad11196 0x2b5423088a11202) (w 0x7b42c481630ce2 0x2b5c06e8a5b03ba 0x232c10d880081bb 0x2284481838f072a))) (q (q (w 0xe3c1ca851684db 0x9b42308aa3154a 0x16242c58a5b01ba 0x2abc3fd40dd95ae) (w 0x274a4a7c163033a 0x253c4e9ca730172 0x189c3c9869f0e1a 0x182c40485d10992)) (q (w 0x17f42fb82970bfe 0x1fd43ff87cb1576 0x19c41ca880b100a 0x774533494f8b16) (w 0x2aec4e98ac1032e 0x253c43e88f71477 0x86c10e80dd0b16 0x296e2c687f0929f)))) (q (q (q (w 0xb8a533c66d0ac1 0x2abc4c882630612 0x1ba43868a6702c6 0x132431387930d3e) (w 0x17fc30588490ba2 0x2aec2fe85f7052e 0x19c42c6884b0f9e 0x894568ca2301ba)) (q (w 0x2b564a7839514b6 0x253c56a858d1099 0x2b561c78838929f 0x232256bc58d109a) (w 0xe3c42e858b1476 0x2b8e4a78ad701ba 0x66c0cb84130025 0x21f452789d3096a))) (q (q (w 0x162c47b81d10a86 0x23641c68ad701ba 0x227a4a7c94f15c6 0x3742c588551476) (w 0x163441a4a3b929e 0x253e4a78a3b15c7 0xb2c1e5833104ad 0x16bc1f48ad10bfa)) (q (w 0x28ac41a8ad7109a 0x253c1c180dd1452 0x2f40094a3b8b1a 0x7940ce81970576) (w 0x184c4f0806914e2 0x2aec2fe85f70472 0x2ba61a4864895a3 0x2bae036806903cd))))) (q (q (q (q (w 0x253c06e8ad11475 0x27cc03682ba929f 0x20041df83cb1366 0x240c136839507d2) (w 0x8e430985891142 0xe0c06e85fd0bee 0x28ee4a789e51336 0x232a2d7c23d0b5d)) (q (w 0x16244508903071e 0x253c4f285af1476 0x30c50082ba929f 0x1b453881e9017e) (w 0x2e45384a3b8472 0x8e451d81e703ca 0x58c5008ae09477 0x12d4209852b03d6))) (q (q (w 0x232c51d81ed14a6 0x1624450890111f6 0x17f4554899b129e 0x27942d785f70c26) (w 0x103426f4ae181ba 0x19aa26fc4b50962 0x137c29c8ab312aa 0x174410d821d1002)) (q (w 0x240c47d88ff1476 0x184457085891142 0x17dc14b86130c16 0x2aa424a85af0bfa) (w 0x374338899b13ca 0x8e42fe44df929e 0x190a4aac9d31576 0x7744aa49d38cb6)))) (q (q (q (w 0x27c251dc4df01ba 0x2ace2ae89f18af2 0x65c2bc857d13bd 0x2554209855d0336) (w 0x12d425884290a4a 0x255626f80dd1476 0x149420889e30ac9 0x1324566862693bf)) (q (w 0x22d43ef85d10692 0x278e33888ef11e6 0xec17580e70b16 0x4c29684310872) (w 0x65c0ed80810576 0x2a8c2b2819b033a 0x16044aa8aa1154a 0x182c30985ff052e))) (q (q (w 0x17dc2de840113be 0x17f411c857d0af2 0xbae06e84df1576 0xbac2ab852903d5) (w 0x8744f142eb89be 0x162c45a8add1192 0xbac2b08163033a 0x17dc14b85ff0c16)) (q (w 0x2a945508abb0bfa 0x137c4a780dd1546 0x17da175c95503da 0xbac55d81dd14ce) (w 0x15920eec4df01ba 0x25560cf82eb89e6 0x2d405782bb0026 0x58c3bc49e380d2)))))))) (q (q (q (q (q (q (q (w 0x20cc4c880c1155e 0x1ebc33585391562 0x1a7c34b86e90e1a 0x132431387930f2a) (w 0x21242e889e30f9e 0x163441a884d1096 0x137c4a786710106 0x17f414b8a231456)) (q (w 0x17dc30586130bfe 0x2b4c06e8a290b5e 0x15e4200470d83ba 0x149420687798aba) (w 0x1844569870d096a 0x77451485af0bee 0x1de20eec4df01ba 0x17dc292840d0c22))) (q (q (w 0x28a456985af096a 0x37456884df01ba 0x2b42386c1dd09be 0x7760ee84df01ba) (w 0x20e23bcc10903c9 0x1e562c6883514be 0x16bc2fb8a6709bd 0x1ebe06e81dd1452)) (q (w 0x28ac06083b70575 0x1c342fe806915a6 0x28a42d785f70c26 0x184e3d780dd03ba) (w 0x14b24a7ca2b0025 0x103425689918862 0x15742bc89e38802 0x184c4a784f3020a)))) (q (q (q (w 0x17dc03486110f5e 0x28a456985af0bfa 0x37426f870d03ba 0x67c16682be81bb) (w 0x250226fc56503bb 0x20e42f98ad70416 0x16344238835101e 0x3745118a270ce2)) (q (w 0x184e4cd8581077e 0x157c386c2cd057e 0xa5c26f843f03ba 0x266c2798a2b01ba) (w 0x137e21f861283bb 0x29ac173864f047d 0x212c4198ad704c6 0x16344238835109a))) (q (q (w 0x28ac06280ed05f6 0x20c06e8a23144e 0x137c11884a901de 0xee4083852d0872) (w 0x2042bc84010956 0xefc1138455078a 0x2b4c5148a5d0b02 0x13cc0cf855f03ba)) (q (w 0x2572113c99b129e 0x1744264866b129a 0x21243e7883915ae 0x19c42c68835109a) (w 0x18cc11380b51446 0x1004296852f086e 0x15e408383bf0cda 0x28a40cf855f0772))))) (q (q (q (q (w 0x11544a781dd09e6 0x2b4c25584a91336 0x16044e0855e844f 0x254409f852c847f) (w 0xf42e7843c89bf 0x1ae43d681510cd6 0xd241be87010d3e 0x20dc1ca85390412)) (q (w 0x2134425880f0f9e 0x15e4200858d106a 0x14b409481050abe 0x13cc26f8a5b0ce2) (w 0x29a201eca291336 0x1e0c2d385ed0992 0x1c0c34f86950eca 0x184e2c686710e02))) (q (q (w 0x20e426483271091 0x1c6c3b283e30b4e 0x1ebe17d858d0ce2 0x90c3a787b70da1) (w 0x17cc324829d09d2 0x1ebc34f87810f36 0xdec12c825f05e6 0x193420084370c26)) (q (w 0x298c2b385790c9e 0x14bc21f85430abe 0x213441d882f1082 0xd2411f880f0412) (w 0x184e2c6884b106a 0x96417983cb13e5 0x282c53c837b1072 0x8241a4861302c6)))) (q (q (q (w 0x203c3e78837072a 0x211c41a884d1096 0x288c5138a290b1a 0x1154515823f01ba) (w 0x2b4c05a84a91336 0x98c53d461394b6 0x2d4309803c8f37 0x20dc1ca879b1066)) (q (w 0x211c41a884d1096 0x89c26f8a5b0b1a 0x37422a84a90956 0x20c5118ad31452) (w 0x13cc11f81dd01de 0xf64cd8a2b129e 0x4142bc857d13c5 0x13cc01e85650aba))) (q (q (w 0x2b4c514899b129e 0x15e42be8934807b 0x1e6a0eec55d095a 0x212c41b8833072a) (w 0x16344238835109a 0x29fc1b48356844f 0x3742ac82270c27 0x89e5118a2b1336)) (q (w 0x20d442683950f29 0x288c1df87958b1a 0x77422a895114b6 0xf45698a290826) (w 0x1e523d7c99b0a3e 0x157c3d781a307a2 0x11544a88a5b044e 0x28a44cd851f03ba)))))) (q (q (q (q (q (w 0x104c00480831446 0x776569803d0182 0x19245588a930f39 0x20dc41983490542) (w 0x163442388351096 0x17fc56c4227944e 0x20e23cac6430a3f 0x20cc131871f077e)) (q (w 0x163441a884d0f9e 0x77429684e1044e 0x104c05780c1005e 0x288c56980dd007a) (w 0xf0c1ab403d8106 0x138411381dd9502 0x19c05d806b0aca 0x374041803d001a))) (q (q (w 0x288c5698a2b1336 0x118c2ad8612807b 0x89e29284f3096a 0x100420689910965) (w 0x157c1ab8579020e 0x1872309c9d50772 0x195c200866f09a2 0x14740a281228f3b)) (q (w 0x163441941238a5a 0x17b410689408f5f 0x163442387cf1072 0x48c4a88a5b0ce2) (w 0x19bc2ff861d09aa 0x1e7421f8a23144e 0x12cc4cd84b508aa 0x28a4569803d0826)))) (q (q (q (w 0x48e5718ad701ba 0xbec1ee868711b1 0x1ddc2e485cf052a 0x1a7c34c871b0f5a) (w 0x296c1d287010e0e 0x51401a802906fe 0x192c28a852d0252 0x15643ce8ad70246)) (q (w 0x104c25a84b308aa 0xaf4309819f129e 0xefc1e183c504ae 0x98c5138671078e) (w 0x89c51187af15c6 0x28a45158ad3007a 0x157a091c0dd1336 0x253c2bc8295833e))) (q (q (w 0x115420684130802 0x28a44cd84b10966 0x253a1d2c03d15a6 0x254426f852d028a) (w 0x28a44cd8455094e 0x118c2b2461395a6 0x37411381230342 0xf45698a2b1336)) (q (w 0x10344f88a188247 0x89e23184b50a4a 0x12d42ae840d13e1 0x25762c688469283) (w 0xa845478a090759 0x163442588370692 0x25f452d852d0252 0x100420684b30c26))))) (q (q (q (q (w 0x3744ae82270af2 0x288c3d78ae304c6 0xf44a084550246 0x184e569899b1452) (w 0x1c4c3ccc7990f09 0xa8455785f31323 0x163442588371383 0x10fc309855f02c6)) (q (w 0x2b4c514899b1282 0x2b8c01e8a23144e 0x48c3d780dd12ba 0x92c126879c8247) (w 0x15542008983153a 0x12d4259894f08aa 0x14a429284f309da 0xf411380dd0246))) (q (q (w 0x48e4cd8a2915a6 0x1874309c3710cdd 0x1e7620084d10f3a 0x195c17a82d50cdd) (w 0x12cc3ce8251059a 0x149427685550f3b 0x10343ce47af88aa 0xb5417a479d8802)) (q (w 0xb4417a495d859e 0xedc17c4983859a 0x4144a78035152a 0x37433785150a5a) (w 0x28a4569803d044e 0x253e4cd855f0246 0x18c417a83b7057d 0x28ac253894f0c3a)))) (q (q (q (w 0x1e743d7855f044e 0x28a4569899b08aa 0xf4091898301ba 0x253e14082f48f3b) (w 0x104c54a82bf04de 0x260c3ce84b3074a 0x48c3d782271456 0x266c5148ad3007a)) (q (w 0xd413743a581ba 0x1e7617a82f90502 0x14b43ce82970e19 0x100420684b312fa) (w 0x11543d783a50af2 0x89c51580dd087e 0x266c5148ad3007a 0x14944a041238246))) (q (q (w 0x2b4c01e8123096a 0x250201ec99b1452 0x14940cd819710d2 0x48e209852b03d6) (w 0x22221d2c58910c5 0x2b9c12c8263152a 0x37445b88a102c6 0x2222386c5891202)) (q (w 0x2b9c12c826305f2 0x9b445b870d00da 0x1624450890111f6 0xe9450181e902c6) (w 0x1c3601e852b03d6 0x1ebe54a806d05f1 0x17341bd8abf0eed 0x104c091870c90c7))))))) (q (q (q (q (q (q (w 0x277c2004123807a 0x15f42c5886111da 0x48c554855d0af2 0x195a091c525007a) (w 0x1c36243866f06e2 0x11ac476855907f6 0x218603780dd1552 0x11b41fd84850e19)) (q (w 0x2aba386c0dd13ca 0x98c15085cd0ee6 0x2a5c42888590b56 0x21c442a886d10f2) (w 0x21842098a010026 0x100c06e85890b16 0x1bc386819702c6 0xf429581eb0246))) (q (q (w 0x266e1a483ae8247 0xbd434c88810e26 0x17b415f86310f0a 0x19bc2ff82d90c3a) (w 0x524296897d0a2a 0x6740b180dd0016 0x12cc22a89e9007a 0x15642ad858b10c2)) (q (w 0x48c21f806f0e1a 0x4c54b8a1e93bf 0x1bc386819713be 0x2a1c06749df807a) (w 0xdfc1bd864f01ee 0x1eb437587030cd2 0x1a7c34a82710d86 0x1e043c187d900a2)))) (q (q (q (w 0xb6430e85ed09aa 0x1fec33783950bfe 0x14bc4a8897d0a2a 0x29c40f680150a5a) (w 0x22e445989e10026 0x216440c88c510ae 0x277c16d82631382 0x6740b180dd0ce2)) (q (w 0x27a401e8189032e 0x162c43084b308aa 0x1bc38685590ab6 0x2242028c123087e) (w 0xafc318826305ea 0x282c16c861d06f6 0x1454403866f072a 0xd24296895112fa))) (q (q (w 0x2494067c8bf14e2 0x58c06e805110e2 0x11544f4803d033a 0x156c2c588610966) (w 0x48c037870d0ab2 0x22f44e089de80a3 0x10fc06e80511232 0x1bc386819d02c6)) (q (w 0xa842f84051807a 0xbd434c888f0f0a 0xebc15f86310e26 0x19bc2ff82d90c3a) (w 0xd24296897d0a2a 0x16ac43688bd14e2 0xf40ce816301ba 0x2184259845513d2))))) (q (q (q (q (w 0x1c342ac855b0b16 0x144091843f00de 0x2494067891880a3 0x58c06e805110e2) (w 0x11544f4803d033a 0x156c2c588610966 0x48c037870d0ab2 0x17c44c883b080a3)) (q (w 0x18c417a88950542 0x17fc16c861d057e 0x14b44be85150cde 0x248c43c88c314e2) (w 0xf40ce816301ba 0x2184259845513d2 0x1c342ac855b0b16 0x33e091843f00de))) (q (q (w 0x1a6443f87131479 0xafc318878505ea 0x17fc16c861d0bda 0x14b44be85150cde) (w 0x229c44c8a710b56 0x33c02888a910aa 0x162c43084550966 0x6742ac855b13d2)) (q (w 0x3740b1806f0e1a 0x14621f8123007a 0x29cc067c5891141 0x1b0e01e88551546) (w 0x1a1c2f685670a3d 0x1d943d687830b4e 0x1c04381869f0d2a 0x14e413184b706fe)))) (q (q (q (w 0x200444484b30b56 0x240448188fb04da 0x3743388aa911fa 0x16240f68123007a) (w 0x9fc00d8a868a3f 0x17cc2e683630222 0x53c0a886870cd6 0x1ae43d687830eee)) (q (w 0x1c1c34f86950d32 0x98c1bf87010e06 0x221c2d58539072a 0x236c47588ef0ffe) (w 0x2a9455088f110be 0x147c539823f0e2e 0x10fc06e86710b16 0x14a409481e703da))) (q (q (w 0x1c43ce86c30286 0x7ac0a481470026 0x1e0a00dc03d00a2 0x17cc38181118f76) (w 0x216413182a1151e 0x1fd41dc85ab143e 0x21c44368879152e 0x6c00782390476)) (q (w 0x51c0a181490d86 0x10fc02881eb0252 0x159200dc03d01ba 0x2882028c1eb0a52) (w 0xa74121427f8b16 0x2abc368864f0bb2 0x1c3c34186870cd6 0x1a7c34a87330f5a)))))) (q (q (q (q (q (w 0x218c38087030812 0xe5401d825906f6 0x10043ff84170872 0x144c2be852f12a2) (w 0x54338855d0a5a 0x23b447588db10be 0x12d42c588ef0b56 0x1c441d743638692)) (q (w 0x1384324879f0d2e 0x22d42d5834906c6 0x3742c588f111de 0x58c5508aa51546) (w 0x65c13f8149033a 0x2aa401e80510336 0x6e091801b096a 0x1872091c4d10965))) (q (q (w 0x16ac495427f8c62 0x1c3c1d84363923e 0x1a741d6451f8d2a 0xb9454987828d07) (w 0x1e4c56746998be6 0x1ba41b1869f0ba2 0xd8e18482e50d32 0x1b0e34b870506f5)) (q (w 0x7941df80b30455 0xf1c47d88ef14ba 0x22f42c4858b1402 0x51c004801b120e) (w 0x1c7c467470d807a 0x2ad452e8a4f0fc6 0x744059822b0296 0x162c2c4801b0106)))) (q (q (q (w 0x1c5e01e814703ca 0xefc38b8a4b1551 0x37453f83c7021a 0x1c5e008800d05b6) (w 0x27c44608a370a59 0x15942af83090956 0x22d445d844509e6 0x6c0e88717116e)) (q (w 0x1c34131803d028e 0x1c7e2c5858905f6 0x1c7c0cb8a01116d 0xb9c004803d0b12) (w 0x1c3400d808304c6 0x29741df822a8e3f 0x280c1e388a103ca 0x2a8c44c80b30b12))) (q (q (w 0x440a3871f114a 0x1c7e00d803d0012 0x215455180b914a9 0x7742c588b48f03) (w 0x37400980670172 0xee23c2c01b007a 0xe9442c879f833a 0x27621d2c03d0476)) (q (w 0x2aa424a80bf0b12 0x162c05f88b490ab 0xe9400d803d0f0a 0x1e140ce81dc8f0b) (w 0x6c01e80dd10aa 0xe3c52c41dd874a 0x293c3f188cf114a 0x2cc115814b14ba))))) (q (q (q (q (w 0x157c242846b092a 0x74406e85430aca 0x7b4006801b0106 0x1e1601e814703ca) (w 0xf4450826d14a5 0x1e142c481ed0036 0x2a0408683bf078e 0x1c341d2801b01ba)) (q (w 0xb6c0ee814703ca 0x17fc2f643a5807a 0x230421f863310b3 0x174427985650952) (w 0x172445b88b50b9e 0x98c2c4858b0b56 0xe9444c88c3118a 0x1a543c1870d0036))) (q (q (w 0x1bb434b87750dd6 0x1c3616d81dd0e3e 0x65c0ca8589116d 0xa840ee870d0e3f) (w 0x218614b82db007a 0x132417d86391241 0x1d9437685a705ce 0x1c04382869f0d2e)) (q (w 0xd24296837b086e 0x159c4f883950a72 0x7b445f84a90956 0x1c5c2b2855f100e) (w 0x65c2798a5d03ca 0x2cc53880130fce 0x23f447880b9017e 0x248c2c4858b04c6)))) (q (q (q (w 0x242c45489251232 0x374338886110e2 0x1a5e00d8083007a 0x201c37683950d85) (w 0x297455882630692 0x22a449289191246 0x11ac00d80831216 0x3406e855f090a)) (q (w 0x249a361c4f30aca 0x17fc3f5863306c6 0x1e0c2f985f10b56 0x1bac2a08695086e) (w 0x20c3c28ab113ba 0x24008823f0d2e 0x12a40598579087e 0x121423584ab0a5a))) (q (q (w 0x6c00680dd0abe 0x13cc01e81470aca 0x1c062ff86328ddb 0x1e0c2d385f112da) (w 0x1bac34f86950eca 0x246a2d3c6710dd2 0xb9417d83090c72 0x1f944f884370b4e)) (q (w 0x159c00d8083120e 0xbec31c45a78a5e 0x10dc34c88ab0d3f 0x1f5c2a085ab06c6) (w 0x1e1437689dd115a 0x7b434b80830b4e 0x24008823f03ca 0x12a40598579087e))))))))) (q (q (q (q (q (q (q (q (w 0x121423584ab0a5a 0x6c00680dd0abe 0x13cc01e81470aca 0x1e6a1b1c6970d86) (w 0xf42c4890104da 0x23ea136c01b0106 0x162447e45a78b12 0xd8c2d380cf04da)) (q (w 0xf40a380dd03ca 0x2abc2c4890084db 0x2ac437586950e1e 0x58c0cb85a7019e) (w 0x6c041803d04da 0xe9445f40cf8d2e 0x33c38f80dd0e1a 0x340088a7d007a))) (q (q (w 0xd5a067c2db01ba 0xaf40ce8a8104a2 0x94611c80690582 0x162c00980bf11e1) (w 0xb062c588ee84db 0x1c3c34a86eb1562 0x145a1b1caa1155e 0x2a941c783950b16)) (q (w 0xe943cd82c0874b 0x2a841b1816303ca 0x9b40098149017e 0x9440ee87810106) (w 0x37401e801b10aa 0x98c49e426d85b6 0x7941d282c11562 0x2a842b283490a52)))) (q (q (q (w 0xf403380b900d6 0x2aba160c01b0106 0x1fd438789dd02c6 0xe3c1ca869510ba) (w 0x21e4558879b0dd6 0x9b443e887110da 0x215412881dd0582 0xb6c34b80cf0f02)) (q (w 0x6c041803d01ba 0x7763db874e819f 0x17444ab42518e4e 0xf9c51b426d8992) (w 0x14e4296826d1126 0x12ac2b389f1072a 0x157c0f687f70456 0x79452e823f0aca))) (q (q (w 0x1f54538819709e6 0x225c4478a1f111a 0x2fc06180b310a2 0x1ad44eb89ff1372) (w 0x19c406785890b16 0x6c01e81d101ba 0xf63db873c8037 0x33e05f80c3143d)) (q (w 0x33c44380bd1441 0x79403389d7032e 0x11842b240dd83d2 0x9b605f8992847f) (w 0x1fa2160c63911a9 0xc1c1b1c893060a 0x24b41b143a585b6 0x145e1ca88d886c7))))) (q (q (q (q (w 0x169e05f803503d5 0x1dd2338c55b03d5 0x144c20046958f62 0x1a6606184b08d2f) (w 0x27f235ac40d0959 0x7aa361c8c9017e 0xa342f246e9832e 0x10022f2c6330c6e)) (q (w 0x16ac46946eb8856 0x1e542f646ed91a2 0x1c363cc85f08e0b 0x4a387c0c30969) (w 0xdac1f447178fea 0x1cf63c9862a8e3f 0xfd40028a830e4d 0xcf41a38a848e4f))) (q (q (w 0x9161228012867b 0x19ba1a3c0a503cd 0x12c20045158a2a 0x13242d2404b849e) (w 0x1dd605c81e88e9f 0x1f5a3c0c4610959 0x157a3c1c87f011a 0x1b223c2c565090a)) (q (w 0x259433446c98f76 0x259c2d046698ce6 0x1e6e3df87c08f2b 0x1c9a3fac6730a9a) (w 0xec2220c4410892 0x1bc23544499392 0x76242ac55f0aba 0x192242ec37d0d96)))) (q (q (q (w 0x1472430c5f30756 0x18d2291c5270a46 0x1b243ac45278666 0x1d662e786388d93) (w 0xe741f1866b05f6 0x111c0b5855090c7 0x255e0b481d4927b 0x174429c89590cd5)) (q (w 0x3a4013804e92b3 0x253c17c402781da 0x1bc03384b0809f 0x153c4e185a0929f) (w 0x1a4438c874292cb 0x17da4bec00508a2 0x8640f449918c22 0x27060c481e69327))) (q (q (w 0x7824c7c98f06f9 0x7524e4c0a50432 0xcdc44149d78d9e 0x277e25e862693b3) (w 0x81441981851029 0x12ec2d249e183f2 0x279619883e893c7 0x25124f9c1f90fed)) (q (w 0x1f0433949fd8d9e 0x27fe1e388148f83 0x1cc41fa4a038ada 0x19cc4f687768e63) (w 0x1dde44985d10b8e 0x167a4f6c1ed03c9 0x1f223dec7bd12c6 0x19cc1d989638d3a)))))) (q (q (q (q (q (w 0x282e1df88809413 0x12b2385c7250e15 0x3a2511c4b10066 0xe0c1f44a278102) (w 0x18e414883e89453 0x25fc3394a2b8666 0x28ee2e885c692ff 0x20ca395c72b07e9)) (q (w 0x29c409f89f393e6 0xeca527c8510026 0x5ec2a84a5382f6 0x1cbe39783f494ab) (w 0x1782303c2c90c0d 0x9de2e385cd04ee 0x4a3dec7bd0ce5 0x29c40f481830156))) (q (q (w 0x20cc40a87d5030a 0x7fc1058211136a 0x2202428c85103da 0x27fe0bd816b13fe) (w 0x1d6a128c25107e9 0x258c339475b8ed6 0x29664af889292c7 0x223a3bbc777111d)) (q (w 0x48428e4a5994b2 0x17dc038846894b7 0x258c1d74a5f8bf2 0x298e4b385a292c7) (w 0x299e339879b0a9d 0x5c4339879b0aa1 0x29a604781d68f37 0xd5a2dfc5bf0cad)))) (q (q (q (w 0x8e415d43578476 0xafe11c82be8577 0x9ba15ec2390579 0x16ec4d2426f846e) (w 0xd5611d83548caf 0xd8a30ec5bd0c39 0x2e4067436387b2 0x6d611c81b4819f)) (q (w 0x177a154c2310551 0x16dc32945df8b66 0x256e33f895a8ca7 0x114a205c3eb0815) (w 0xfb4228445387da 0x113e1f6844e88a3 0x1782155c2310555 0x16dc32a45e18b66))) (q (q (w 0xd4611983508cab 0x9a21a7c233069d 0x16d43044269845e 0x13a61f784e88c13) (w 0xa9a275c3ef09d5 0xfac20442a78462 0x16b611a85ac8813 0x1a1a4d2c58d134d)) (q (w 0x16f413f46878cee 0x25162c8894484ff 0x1e724cac67b1329 0x19ec3a7479d952e) (w 0x26662c689988e9f 0x2a1a4bec3ed12f9 0xfb422049a78462 0x25962c489648883))))) (q (q (q (q (w 0x2562535c23914f9 0x19e44d049598cee 0x1a3e34780049343 0x12348c6910009) (w 0x1a2400246858d0a 0x1634580048d13 0x90a345c6d10485 0x1b5412146d18da6)) (q (w 0x1b5636b82428da7 0xd92121c6d90485 0x1bfc1b246d78dfa 0x1b6639483f486cb) (w 0x19ca1fac72d07e9 0x1f1433946fd8f92 0x1b5e3dd86d68ce7 0xd9235dc7b10d75))) (q (q (w 0x1dac35e43658f62 0x1b163b586c48d7b 0x1cca35fc7250d7d 0x1edc35246ff8f6e) (w 0x1b7e3db86de8d4b 0x1a12392c7b90e7d 0x1ee436846858f72 0x1b663dc86d88da3)) (q (w 0x1b4a344c7ab0d11 0x1eac39546d38f56 0x1b8e3c886e28e53 0x1b52002c7910009) (w 0x1e441fa46d58f22 0x1ade3b186b687eb 0x1d7a395c7630e71 0x1d8c347472d8ec6)))) (q (q (q (w 0x1cbe3b1872e8d1f 0x1b9a350c7190d41 0x1c6434846e78e32 0x8de11b80128d23) (w 0x4a124c2490025 0x8b4009423d847a 0x8e611c8012845b 0x4a11dc23b0025)) (q (w 0x219c0094247848e 0x1cce41880128e33 0x4a39cc86d0025 0x21d4009473f90f2) (w 0x1d8e40980128ebf 0x4a3b5c87d0025 0x1f4c009479190e2 0x2e00582568027))) (q (q (w 0x95a007c00f04ad 0xfc42d640118022 0xa1c32b42578b62 0x9fe246827e8b5b) (w 0x195e007800b0475 0x25ca3d5c4910c6d 0xee23d8c5d70bb2 0x3408587b794d6)) (q (w 0x1eee4b0871a8f73 0x179237dc68f0df5 0x75c41947c58c2a 0x12b4035846c8f93) (w 0xb6430e47d38966 0x20c63dd83e29027 0x3c008800b143d 0x21b600481a690cf))))))) (q (q (q (q (q (q (w 0x21c60b184e10abd 0x110243ac4070945 0x153c2a8844189ce 0x1eec1ef48798b1e) (w 0x29c62ff863690fb 0x8da539c1d51065 0x182c52f4a798062 0x29f605581e894f7)) (q (w 0x64c440834910fd 0x253c5118a1e94ff 0x51450f4a818ab6 0xbec3164a8389be) (w 0x65c50f4a8787d2 0x204c3374a8f8336 0x2a4e1db82ba9027 0x19bc54bc3710b7d))) (q (q (w 0x2a8624285f6953b 0x2a8e2f682c50c11 0x22344334aa58be6 0x94612884ea90cf) (w 0x102a554c4470fe9 0x1284498840b8042 0xb0c1d84aaf897a 0x193c50182431102)) (q (w 0x190a558c84f1116 0x152412b8ab10a8a 0x1cd43b78aaf088e 0x17742ed86d90e5e) (w 0x222c313862b0ba2 0x12f42b4856b110a 0x1f0c52086fd0d3a 0x25843c987c70e92)))) (q (q (q (w 0x19a41e88a9e8edf 0x1dbc2ff8aaf95b2 0x15b440a8567112e 0x159c55788968edf) (w 0x1ef2557c56d102a 0x9f42ef47bd897a 0x16ac31e86690cca 0x1e2c55287c3129a)) (q (w 0x138c36c87290ef6 0x1f0408884471552 0x111c2d585ec8bbf 0x1dee2ff860b1122) (w 0x224c5578ab1911e 0x221c3e081110ede 0x173c54f866a8edf 0x182c31b8633066e))) (q (q (w 0x12fc2ef87d51122 0x167c25b84bb0972 0x1f0c3e3894d0ed2 0x1ef444988851116) (w 0x221c44a876f112e 0xf7c441476f9112 0x205444b83d1153e 0x165c37e87230ada)) (q (w 0x160c2c28400955f 0x2afe1e88882956b 0x7cc0ff8acd902a 0x220c54f83e2959f) (w 0x18dc3ea82fb066e 0x2b462d184b7097e 0xf2c1f483a110cd 0xbec44183cf15a7))))) (q (q (q (q (w 0x168c56bc62d10a2 0x21e256ec4bd0ba2 0x29dc0b1808310ea 0x214441989b51106) (w 0x1dec5688acf0b3a 0x1e4c4478add1126 0x1efc08887490ed2 0x1f043e389610e46)) (q (w 0x221c427888b0dfa 0x14e43fb85310a6a 0x225444b8889155e 0x1a4c3c7476f8ede) (w 0x21d657488808ef7 0x220c10583d31029 0xcd4197833710ce 0x12fc3ea8acf8c6e))) (q (q (w 0x1e543b4859f096e 0x144c28a4ad18f8e 0xcd419788668a2b 0x2b8e28a8a9c95c3) (w 0x177a573c8610aa5 0x177e2cf84bb0972 0x1fda576c20f07bd 0x12543b7485190a2)) (q (w 0x2682578c54315df 0x88410f8883125a 0x15b429c88150fee 0x2bce0f685a30b4a) (w 0x1f1c3b4896115e2 0x21e2578c897097a 0x5ac4eb81d7003a 0x87c10c88151066)))) (q (q (q (w 0x7b42d184bf0faa 0x1fdc577884f1116 0x150c29a85310a72 0x1f1c3b4875b0d36) (w 0x182c5684879912e 0x1c062e7870095a3 0x21e456885df1121 0x221444587c70ed2)) (q (w 0x177e5788893112e 0x21e610782051599 0x177a428c20f10a1 0x7b43b74aaf955e) (w 0x1f5410f876e959b 0x125456685a5097e 0x18dc43189d88edf 0x169425b84bf0faa))) (q (q (w 0x2ac43b787f710f2 0x225c3e387690a86 0x1f04391894d0222 0x15b440a86fd0f86) (w 0x2abc57888930bbe 0x1dbe56e888e8bbf 0x219a2efc5df1129 0x18ca4ecc3a1073e)) (q (w 0x18d2557c42d0852 0x127a219c6370866 0x18e2205c4a10816 0xd843294ab1866e) (w 0x2152566c6650cd6 0x2b8426e4ad18c2a 0xfe41fd86330c6a 0xdc433285cf153a)))))) (q (q (q (q (q (w 0x2b7644b866f0c96 0x220c3ea833715a5 0x1fdc0f6820b0412 0xcc4433487990f2) (w 0x2b4e1e783e90796 0x8244418ae18faa 0x2afa577c1ed0416 0x12041edc62b07b6)) (q (w 0x1ca43ae857695e3 0x2bbc40a8af10ebb 0x190c07e84e895e3 0x116c2fb40fd8c8a) (w 0x1642294af58c1a 0xea57bc4a3093e 0x52405584110086 0x75c12c8833151e))) (q (q (w 0x125c24c87d50b9a 0x58c43c85a5097e 0x10fc22185610eba 0x16ac32185ed0c9a) (w 0x13b42008417111e 0x1854448885509c2 0x2b742ff860b0c2e 0x1254442888b111a)) (q (w 0x1bf44c28567112e 0x1f0c4a68a410d2a 0x1f1c3b487c10222 0x2bc201dc5df1112) (w 0x19a433283830bb6 0x1f0c4a688851116 0x1da42d286730f2e 0x27643fb40438f8e)))) (q (q (q (w 0x82c1028aef1106 0x1744395840a93b3 0x11d4441830d0486 0x276440a875d07a2) (w 0x189c31585dd0bb6 0x193c56c85ff05b2 0x213c442888b0086 0x19cc3cb87490ace)) (q (w 0x1f1c3b484bd0b4a 0x20542ff83da8087 0x13dc2b98a89153a 0x224c25e85a50086) (w 0x25342b388970076 0x1e5c3e387690f86 0x27ca01dc5df0ce6 0x10e5278149028a))) (q (q (w 0x29ca01dc03b1129 0x181a1edc1290286 0x1744313862d0902 0x119c549855e8817) (w 0x17dc2fc850f059a 0x224c3058a51153a 0x221444585e70816 0x176e55d8567112e)) (q (w 0x90c441829d1415 0x17fc12f85ef07be 0x196c32f8ad90b92 0x27dc0ee80fd0c9e) (w 0x213c442888b0e5e 0x11d42f645dd8b56 0x177443f46078902 0x1a5437e8723112e))))) (q (q (q (q (w 0x1f0408887c31482 0x22442d586071122 0x4443cb888f0bb6 0x22242b387c10ce6) (w 0x165c29885350bbe 0x225444b803b0b2a 0x82c1e788828077 0x160440a88790b2f)) (q (w 0x1776349877e8bb7 0x2b3a395cad115b9 0x29fc2b049f38c16 0x21e4324843f102a) (w 0x17fc30b84e10bda 0x176c4488add0e56 0x223c4f988910b56 0x4443e1894d1482))) (q (q (w 0x12fc3ea88950f82 0x1e543b4859f096e 0x12543de88930f8e 0x176e2ef88890076) (w 0x157c1db82cd0575 0x2abc541852c8e57 0x1cae446872b13e2 0x1cac27685551539)) (q (w 0x17dc2fc845b08ce 0x17b22aac60b1576 0x1cae34584430c0a 0x17cc3028057054d) (w 0x12e422184a10bda 0xd243a886e307ea 0x2214445864501fa 0x1b8e39589f68887)))) (q (q (q (w 0x287c1a580530d01 0x4a409f8145131e 0x2a72395c84f110a 0x17b41dc85ff0aae) (w 0x2204029844b14d6 0xcec1a583490d02 0x14b427084ed0c92 0x101c12f86e30e56)) (q (w 0x193c2e385c90806 0x21fc221865b0cbe 0x4443a4888f0b56 0x1f043e386951482) (w 0x22542aa88910f86 0x14bc42788851116 0x14e43fb85310a6a 0x177c44488970bb6))) (q (q (w 0x14e43b787f68887 0x19cc3cb88970bb6 0x1f1c3b485a303da 0x110c44984bd0076) (w 0x110e23385608077 0xee42edc36906ad 0x10c421b89aa8bbf 0x51409f8a1e8863)) (q (w 0x1b8e08687b8886f 0x1002395c43f0ac1 0xfa22bdc57f0af6 0x1b84154457f866e) (w 0x8343ea42a98da6 0x79c02187f7014a 0x7b441981e5136a 0x2bdc01e89f68da7)))))))) (q (q (q (q (q (q (w 0x1dbe04181e68dc3 0x1584270843f0e09 0x165c4ec47058abe 0x1ee630685f68b2f) (w 0x21e6289848b1269 0xa9a22dc45b1321 0x190a49ac68b0dbe 0x1a424c8c7c31482)) (q (w 0x220457382a509ce 0x15ac2b48a030e62 0x17cc42788851116 0x11062718440936b) (w 0x27662b683d51029 0x124624884870ab9 0x79a4f9c48b0801 0x7a2505c0b3042a))) (q (q (w 0x1f544f080b30086 0x7e410688330da6 0x2cc0f3404383da 0x20543ea81890da7) (w 0x7e4102820d1066 0x142c4bd49e183da 0x20c06787c8949f 0x29ae16782ba8f93)) (q (w 0xc5618a86d10de9 0x1bd605780a9143d 0x29ce4fb803d08a1 0x190c324835d0ca9) (w 0x1464287897a94ff 0x33e09e80ce8a33 0x17f4541c0690961 0x144c5274a8f88ca)))) (q (q (q (w 0x14644f88a50949f 0x1ee622b87b88a33 0x288c15d8955143d 0x17dc2fe82cf151e) (w 0x42c540495588c2 0x11844bd85611503 0x1cd426186d8951f 0x18a416185ee959f)) (q (w 0x1cbc13a82430c06 0x1934327866b0b92 0x29642e884c50986 0x213c442888b1126) (w 0x25843d687930b56 0x1f0408887c30d2a 0x1b6439a4ad1911e 0x168c567840895b3))) (q (q (w 0x219e1e58866959f 0x220c264838315c1 0x7b4428859f0cd6 0x25843ca87650f5a) (w 0x2b7644788930ba2 0x28ac433c3cf10cd 0x21442cf8883096e 0x25843ca876503da)) (q (w 0xfe42c34a2b95ba 0x2b86515889695bb 0x2a1a569c22515a5 0x2b4c3ea84c915e6) (w 0x1e4c3b28383153e 0x2b4c1d08866950f 0xc34188869290cf 0x219c44183e3153f))))) (q (q (q (q (w 0x132426187d50e62 0x213c442888b0b46 0x7b42ce8ad695a7 0x199c3278ad28b3b) (w 0x12dc4aa8889150e 0x1e4c3d6859d0b46 0x221c4b0871b0eca 0x14d444685af0076)) (q (w 0x174429c87f70a62 0x17924aac88f1126 0x1fd2543c40d094e 0x10dc543852d09c2) (w 0x17dc444843f08ca 0x1fdc297860b0aaa 0x225c57089550a72 0x221c44685af112a))) (q (q (w 0x167456744378076 0x1ddc2e885c9004a 0xec442888b1126 0x25843c987650b56) (w 0x14c429a87c30d2a 0x223c51585390fee 0x176412f85c88aab 0x17241b986668b3b)) (q (w 0x1fd61df88828b5f 0x12dc31c82fb07c6 0x21443fa49558b46 0x16bc2e7866312aa) (w 0x1c6c32283491102 0x1a542aa87ad0eca 0x25843e18a411456 0x16be43f888f0b56)))) (q (q (q (w 0x135404180d30fa9 0x11e416184ad096a 0x17b42f7843f08e6 0x1b443508605007e) (w 0x102439a873b0db2 0x171c2e48403004a 0x16742d7864f0cb6 0x14d429885390aaa)) (q (w 0x1aac34a81111456 0x16ac4b087c30f82 0x21fc44784371122 0x221c42788851116) (w 0xfe44a88970076 0x1f22069c4b71355 0x12c221bc163033e 0x1bd450f847988ca))) (q (q (w 0x16be22b89488aab 0x18162e480250811 0x2ab2350c4570959 0x134435a46ab899a) (w 0x10c428a84008d6b 0x1bc0f344318c16 0x25e43354515896a 0x252639787a68feb)) (q (w 0x17ca4aac40314e9 0x1bd45224979854a 0x27fc0eb45558aaa 0x27fe04180b31066) (w 0x296432585210a39 0x1004277811d112e 0x12c42598457081a 0x159c446855513fe)))))) (q (q (q (q (q (w 0x221c01f856d102a 0x12dc3e3869b0076 0x1d943a787d50b4a 0x171a290c89312c2) (w 0x26d431085c9004a 0x2b4453f85450bda 0x1f1c3ad888f0b56 0x1a543e0868d0222)) (q (w 0x131439787a70f86 0x15a4442888b1126 0x22422aac03f0ad6 0x1d942d285550a42) (w 0x119415d452192c2 0x276450185f70bf2 0x9434845558c16 0x17242e3878f09ce))) (q (q (w 0x173c3048ae7054a 0x280c31982c51102 0x10fc30a85ed0be6 0x213c44284ad0fa6) (w 0x16ac30f88890ad6 0x60c087478f9122 0x192c19d80c50a46 0x192400684ef023a)) (q (w 0x33425887c90c86 0x132c21f85490a8a 0x18543a685ed0802 0x108431986d90bfe) (w 0x103420985c70b9e 0x169425b878f0806 0x1d6c088868d0d2a 0x1f043e187650d36)))) (q (q (q (w 0x22442d589610f8e 0x2aec290861f0aaa 0x2214445888d111e 0x205444a85690ad6) (w 0xfc2b388890ada 0x102a08ec03b110e 0x1e4c44b85950a6a 0x2aec2aa889312c2)) (q (w 0x221444585e7111e 0x221c01f88890ad2 0x1ddc44b44cb8076 0x225a290c88f0b56) (w 0x102401285c90ba2 0x148420d89f70dfe 0x15ac442888b1126 0x16ac01d803f0ad2))) (q (q (w 0x148644787c30d2a 0x15240ec80891369 0x4a40a183db1066 0x280c43a887e8113) (w 0x1fdc044852d09c2 0x1f5444b85350a72 0x14bc444878f09aa 0x2a92044c8910b56)) (q (w 0x9dc32d86430a8a 0x1094397877d0f1a 0x187c04484030b8e 0x44434686950a42) (w 0x1f043e1869b0eb6 0x224444785ab0f8e 0x2214445811d0996 0x15a42b5803b110e))))) (q (q (q (w 0x22601f8889112a 0x4761fd86151539 0x1f240eb81971065 0x224a13bc08302c6) (w 0x171c2e786210c66 0x12dc25985ff0806 0x1a542d282770bda 0x1f0c3b2869b0222)) (q (w 0x16ac4b087c70f82 0x157c4bd843f1122 0x221c01f85670aba 0x225444780890076) (w 0x1c1425b8a8084ef 0x1d94088868d0b4a 0x22442d589610f82 0x12d44c2843687b7))) (q (w 0x2b04292876d0576 0x12dc2b085fd0b4a 0x159c54784611472 0x22401d8887007e) (w 0x9dc1ed82771576 0x221c044803f0ace 0x9de44a888f0076 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,95),(19,515043509127709532471063355532),(29,783696710215524398),(30,3187019),(31,783696710215630894),(33,932340783464587289),(37,954875282531164297),(39,96218677321870),(40,986399379740115086),(68,8043564112847579758624),(103,7637668202979280412718),(105,132506923630673),(110,5903674258397220945966),(126,111838108835827811588194388),(136,3416427),(142,16175038669),(145,1085481323140268174),(146,977380085656101010),(218,1053944579265749130),(238,3187027),(275,1026941125456412811),(278,80273610948643),(283,91819019944070),(284,94018043199622),(285,98416089710726),(286,124804368777350),(287,1058466323049865370),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(292,99515601338502),(296,282280555201983913344918634514),(299,194620672491619),(308,10846928735012546469894),(310,932333094467477639),(311,11275657350),(315,6420043450086179848224),(319,1067481768574460076),(330,990912328639144083),(339,10994520702001000833034),(340,2150183021712667094620374800023562),(341,10994736881380184383498),(343,792729753295634571),(349,837765199746654346),(350,1053937981860438154),(351,1053944578930204810),(352,8560226104488653357120),(373,120410080493715),(394,2271877479334687806636249575604240),(414,16616688732438838669006218255830958086),(419,720663361889640587),(423,11289668611578937106450),(424,11289920815357093109778),(426,12483723443),(427,12081062034),(431,16617053857906804222971012032785301525),(433,1080959577744744497),(434,15532680958410100195348),(466,1080943079768596527),(467,96718788228417968880746513),(506,14794739153262386675778),(516,1468216364308684806),(517,4103511361208363789542352484517682080536657986),(536,1085496718115152076),(537,132506990485680),(538,837765196256469035),(544,2332724719933924086383570313297926),(545,1058466873409224843),(546,6862832853051513225232),(548,157783878352922),(551,12175256455500821782538),(552,12175328513094859710474),(553,12175328519691929477130),(557,129207784661197),(572,1058460275534053515),(584,130306826453197),(623,8412661165696778182803),(628,1522266157712302098),(629,1522279351851835410),(650,7637843847213575422091),(651,864726316652879897),(652,72846451628437177124905160),(655,229252134158362),(659,1085497268139204777),(701,1026942225773822109),(703,1085473625417711761),(715,95660598894621),(718,13208413748962376736809),(723,932336942758183047),(726,15637995687),(727,1058459725644046478),(735,16443408564),(749,1466514),(750,13318999609771288756258),(751,102815746965650),(752,13282196226605859799080),(754,1085497267870892232),(770,886463599420017561080022237255),(771,1630361895557636173),(772,1639371844329504812),(777,15839494325),(782,1080994218401956012),(791,132506923581610),(809,1675403390463148084),(810,1675405039931916340),(811,8412526043962317013138),(820,4722911482202540408888),(824,8080624275417260540046),(825,28455207006),(832,14351864145614343323654),(833,238048227246122),(834,14499438098204019736582),(835,1693419988129865753),(836,14647012050793696149510),(837,14315123789751604543522),(838,3416435),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3449191),(843,1026942225639637192),(844,936862535503962271),(845,3514655),(846,3547451),(847,132506722107441),(848,1058460275534569670),(850,3186959),(853,1085492868750647503),(854,3514641),(858,132505044336841),(859,3318039),(861,3449113),(862,3514649),(863,3547417),(865,7084265876919165763648),(866,3514653),(867,3383583),(868,2842911),(869,2547999),(870,932333094467485835),(871,19261292638),(872,14499591230488700059682),(873,932333094467485841),(874,14794739135668052885538),(875,15385107005820423782420),(876,14499591248083033849922),(877,788217906391629963),(879,3186987),(880,3724368744495445259213762556098501381221564482),(881,1053958323832209555),(883,3350827),(884,986375739636080782),(885,1026940026280837319),(886,1053947873639292992),(887,20335034462),(888,3547439),(890,7637735753124997619758),(891,3186995),(893,11326598117525976858630),(894,28992077918),(895,3187015),(896,132505110683753),(901,3547447),(902,1914089222441615402),(903,932356186829086879),(907,684627416971264024),(908,80273610948709),(910,3088705),(911,106115020226720),(913,3547457),(914,3219787),(915,2028448957264014187361744988487686),(916,14647165200672710262850),(917,120960977158219),(918,3318109),(919,14942313105852063088706),(920,15052993570294320398402),(921,711649014735487006),(923,11142315338119445266446),(924,80273610948710),(926,15200693639618629337136),(927,80273610948722),(930,2892111),(931,3481935),(932,3514703),(935,12987016786332369551377),(939,3383643),(940,132505111232617),(941,3514715),(942,247616118703174372530829410332),(943,1080944184179867760),(945,702641815480746012),(948,3514721),(949,80273610948728),(951,87971601793039),(953,2941243),(954,932333094467453067),(956,950347492976967827),(957,13466573562360965169186),(960,1058466322915647686),(961,783705503623798799),(962,120410617782426),(968,1053922586415644778),(970,576512435524665376),(971,3481969),(972,3481963),(973,38689094629935189449990173),(974,96218677174414),(975,986391134678106271),(981,1085489020191482032),(983,8633913992245169840270),(984,20106703344301110340738612848971055138),(987,8633918497494601515146),(988,1085496717980852429),(989,21542994014),(990,4722875441310759321679),(991,3416411),(992,27918336094),(993,28186771550),(994,1085492868482179272),(995,28723642462),(1001,8634058125577939419334),(1018,4722911475605470642232),(1033,1099010266179010764),(1048,4722789856972504432672),(1064,95661874069537),(1066,8634067138824709456076),(1068,1630433364417462346),(1070,232749654376493142173167042574),(1072,7505387856700126030729720984199195),(1073,62480206769714182362099314979481321497),(1075,869290395862966318),(1076,125903880405126),(1078,8043618171440365387911),(1080,120960976576539),(1084,125359158403281),(1086,576512433712463904),(1174,864786795631353905),(1175,1504246261309063238),(1176,1504264403250921542),(1177,196819561537571),(1178,2028384577127457100133599765872650),(1179,113813011112078),(1180,11142049619144025038865),(1181,1292603466161979424),(1182,856686849419560108616812060701),(1183,10201383001),(1184,8412701701392563781774),(1185,131951596798041),(1186,10551947470165694996502),(1187,86446239720618523519098902),(1188,13761721485134651785282),(1189,932357836364963985),(1190,3449209),(1191,114363102093451),(1192,125358889861273),(1193,96718788480624496352821280),(1194,113808983597127),(1195,86441664356061815668711446),(1196,299615645461918801333137440793),(1197,1585315452715278367),(1198,130303873360014),(1199,38690090862213657397018712),(1200,27717009502),(1201,576512433309761562),(1202,38689020838453646253621274),(1203,23690477662),(1204,576512435256164384),(1205,3383611),(1206,131951059845201),(1207,1080950781651853342),(1208,720663361889706131),(1209,2028448957264014187371642338213922),(1210,3481959),(1211,1914086473058533414),(1212,13355924648406880313355),(1213,1058466873409683663),(1214,262466865186225991416331452422),(1215,24764219486),(1216,1026937277300465809),(1217,11745468558),(1218,3547423),(1219,1058448728514674830),(1220,11142297321521979711530),(1221,96718788444595699400957984),(1222,1080983767806247005),(1223,4722789852024635015190),(1224,4722888963654916227154),(1225,716156463458951310),(1226,12987016786332369494033),(1227,86441664500191847218667534),(1228,10551947473466041819150),(1229,1414193508872806426),(1230,11142315338119512449038),(1231,911162559004888571988586995760),(1232,1020099166546584232057572294688),(1233,11437526296992653131814),(1234,1288059732078305294),(1235,2170465435547780508135207559380998),(1236,2629947),(1237,132506923630800),(1238,132506923581642),(1239,10536615994),(1240,87971601784974),(1241,87971601793177),(1243,932341340871843994),(1244,716150961068228654),(1245,5866722219609307922478),(1246,86871955210270),(1247,3449143),(1248,986376289995956366),(1249,2892123),(1250,2842939),(1251,3416379),(1252,5866758253904959512715),(1253,981864992377716826),(1254,864771402066083904),(1255,837749804301860922),(1256,6862904954082770862138),(1257,111830102944390724457275474),(1258,120410416455834),(1259,4722789838828884672534),(1261,3481903),(1262,106113543651481),(1263,13577380161132188991567),(1264,8080606245068248195097),(1265,106390194915956985806004256),(1266,869295894494970001),(1267,3383607),(1268,1876188),(1269,80273610948662),(1270,87421510402081),(1271,4722789847626051534862),(1272,125359158419656),(1273,1026942225304133832),(1274,932341891634380959),(1275,14315123807345938333762),(1276,842261101920067731),(1277,986391133402873998),(1278,38689094625413994817773590),(1280,842260551895662682),(1282,1062978718233223343),(1283,932341340804694166),(1284,4722789853673566847002),(1285,932332544577454225),(1286,2176963526167573512214),(1287,986376289995899027),(1288,114363102470286),(1289,10604257310),(1290,1572993),(1291,1056822),(1292,990912328639307915),(1293,576512433712398368),(1294,13208413754460270542886),(1296,927821796849270862),(1297,114363102478471),(1298,8633787858466026315806),(1299,4219246330294658346999938901196938),(1300,106114684551225),(1302,1056870),(1303,1085497267870630056),(1304,837756402579324955),(1305,4722789838828884639758),(1306,1966209),(1307,132505715417264),(1308,15772237997),(1309,13208413754460270772294),(1310,1414189110826229786),(1311,118760544583763),(1312,3449203),(1313,132506721845357),(1315,716158662750707862),(1316,87421711761561),(1317,8634062630277010899082),(1318,579422134822602597914417160330),(1319,1058466323519676623),(1320,134156593750236),(1321,11584965138294637936671),(1322,104575551798932479471476767),(1323,119852807610407),(1325,73752592536779443454320793),(1326,68916852324267943271751823),(1327,8707921672962785788108),(1328,711647910324084766),(1329,576512435524599840),(1330,113813010628743),(1331,4722789871818260496410),(1332,86441664446133808216096785),(1333,1067455377946534026),(1334,65289669010057027776749704),(1335,13577380161131920089105),(1336,132505111232621),(1337,2150183031385254387290908018622474),(1339,106113543643278),(1340,91819019985034),(1341,8892389113699881304268),(1342,720663361621205127),(1343,112443752355270242096283730),(1345,936862535503929483),(1346,2028404384168011861222355525255174),(1348,113643749955256794804297784),(1349,1053947873034969143),(1350,986394431937814670),(1352,936862532081139847),(1353,783720904639340682),(1354,8633913992245169733770),(1355,2007252),(1356,83567246254135),(1357,176475576025114),(1358,15839494356),(1359,123616834470152191827386402),(1360,1062978719844114637),(1361,901329760518984575619112189995),(1363,990912328639144095),(1364,38689574254288856049926223),(1365,11437445227251558113302),(1367,132506990485703),(1368,1085495067505336465),(1369,1026941125658230984),(1370,125359158263965),(1371,87421510336535),(1372,13208332681418425950255),(1373,227),(1374,932333094467453063),(1375,95668048232494),(1376,129207784136843),(1377,129207784259693),(1378,1058466322848465038),(1379,8892393606303452627088),(1380,129207784038539),(1381,227053110968362),(1382,931043344366741608341088960596),(1386,7084261359569871495198),(1388,12064621030353373036610),(1389,94907133839717774592892954),(1390,995415378108162204),(1391,1058448728581857422),(1393,15839494361),(1394,2176968032516785356826),(1396,13651108582383788974135),(1397,94018982895755),(1398,1441222253865271321),(1402,1085496717980950733)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522281,get4 s2522281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15842fe8ac11525 0x221c2b384611472 0xfc55d80890076 0x10de246840087b7) (w 0x171a265c1dd01f9 0x77407e865b0c0a 0x225c29a89f70dfe 0x1a5430388851116)) (q (w 0x1f043e181110d1a 0x150c1ed88910b56 0x225444780890076 0x22601f827709fe) (w 0xf8a0eec3990d25 0x1c6c2d2866b0c4a 0x1f0c4b08769129a 0x33c0f242778f8e))) (q (q (w 0x220c4198189151a 0x1fdc0f6821103fa 0x84455f40cf93c2 0x219c3fb43db8faa) (w 0x22442880431106 0x18b2021c03b110e 0x10c1ed45218ba2 0x22242b688150112)) (q (w 0x33c3ea403f807e 0xfc2cb88150086 0xee044803b110e 0x217201fc9c50761) (w 0x1a741d840438262 0xec33b88968113 0x33e05981e88077 0x205a1edc1710a9d)))) (q (q (q (w 0x17ea291c56d078e 0x140c1af4555856e 0x6dc13c82c708fe 0x60c4f541b78372) (w 0xb1e1ce88ae8373 0xee21afc1430ff1 0x1b411c447f856a 0x22bc29c835e8a07)) (q (w 0x181614b82f48b2f 0xee20dcc1850371 0x5dc34842b98572 0xc0434546ff82e6) (w 0x5e4347470585fa 0x11f4304474d82ea 0xe5e1cb83de8eef 0x1df617e83010485))) (q (q (w 0x15923c7c4571295 0xda41dc47c9833a 0x4400789ea8fab 0x12fc3eb4815914a) (w 0x213e00588149067 0xbd2428c0ad05ed 0x4f40f5485d863a 0x9bc17c4867832e)) (q (w 0x42c2ae4875809e 0xafc17948818ac2 0x221e19482f69107 0x11aa444c0c30965) (w 0xee43c28565056a 0x2236241846c9117 0x27aa447c889096a 0x11a2448c199032a))))) (q (q (q (q (w 0x225e2fe85f9090e 0x38a4a4c9491599 0x2294427494b8386 0x282c13681b8909f) (w 0x83c40b88350ff2 0x26d60f6820b03fe 0xfa24e2c1b91415 0x278619889d98742)) (q (w 0x27841e683c91029 0x20540fc87f8902b 0x226c0f689c5106a 0x2cc53b4815936a) (w 0x8140f987f9106a 0x26d444d8815102e 0xf241e6800a902b 0x9b441a81f3102e))) (q (q (w 0x226c0f688a513c2 0x213a4e2c815136a 0x252c19583310792 0x205c50581e90052) (w 0x1fe40fc8205106a 0x226c40a80af138a 0x1baa014c1ed136a 0x1bae25884b3090a)) (q (w 0x22ba40ac67f0f8d 0x2d417b494b8a72 0xa4c21d8026936b 0xa1c137402781da) (w 0x10ee10e83e88527 0x21fc4dc80b11065 0x1f5c059889e9067 0x213a43fc4c9097a)))) (q (q (q (w 0x75a4dcc39f0742 0xbe24e2c16b0b22 0x82440749ff84b2 0x104c05784b29407) (w 0x287e4f8855e9417 0x28ba515c5ff0bdd 0x1ba251cc24b063a 0x41c11d46e9828e)) (q (w 0x158428689f2948b 0x12ca4f9c4290aca 0x51c507488d911a 0x296615985de941f) (w 0x29d611c823705f1 0x2a06258807110e9 0x7a228ac0b90a29 0x81c1f04a878292))) (q (q (w 0x17f453585f6951b 0x2a3e0a381e494d7 0x12c2549c1470e2d 0x79a4f9c4b513e6) (w 0x98c39c4aa58336 0x2afe23085fc955b 0x2b3e132825d1509 0x1022568c3090fb1)) (q (w 0x191a569c3eb15b2 0x1bc417146478d1a 0x2b661a4837a95af 0x2b861f885b11509) (w 0x1002573c4c9124d 0x4240f54a37946e 0x16042b04aef832e 0x48a579c18915e3)))))) (q (q (q (q (q (w 0x12dc3ac4123881e 0x17e424385fc881f 0x2be604f8a3295ef 0x2bee41c81fd0fb5) (w 0x22d441e81691039 0x21240b4882895fb 0x183c2fc4aff9182 0x3b40ff8afa9603)) (q (w 0x12f42504b0383da 0x277e33d89de960b 0x20e2341c6830df9 0x1b92583c8c9013e) (w 0x235a584c2a70d1e 0x1cfa585c7eb064a 0x2c36489800f0016 0x2c3e18f83190015))) (q (q (w 0x22ec007800b139d 0x2c4e05e81e89623 0x65c4b84b158282 0x8e411b82f2962f) (w 0x29e211bc00f0016 0x29e617a82f300ce 0x8da588c0111621 0x143427a42378022)) (q (w 0x3c399450d8aae 0x210c00888430016 0x3c00889cc8aaf 0x273258cc8cf0016) (w 0x6540f54b1b817a 0x2dc58d4b1d827a 0x6540cc89cc9637 0xa2414182f2963f)))) (q (q (q (w 0x2c8e10c8a7c9643 0x2c9617c82b11529 0x7aa593c6171471 0x13244794b29817a) (w 0x14e43f74b2b897e 0x14e44004b2d905a 0x13244ac4b2f9206 0x15b440c4b31841a)) (q (w 0x2cd630586349667 0xbcc05e828304dd 0x111c24f4b3785ea 0x2cee0c18a8e9673) (w 0x4a547c195151d 0x2cf605e80b1016e 0x1ba259fc1491651 0x2cfc11c84f3149a))) (q (q (w 0x293615a82b3033a 0x2d0634581330d01 0x2025a1c5ab114d 0x2d1607180eb091e) (w 0x1140af812502ad 0xa2c0ab40458282 0xc7c1dd8010824b 0xad444b428b8632)) (q (w 0x2d2601a81e8968f 0x292a5a5c2b50bf9 0x21423bcc00d0ef2 0x29c399485184d6) (w 0x2b41784b4d815a 0xbda178c32104d6 0x2c025a7c02f006a 0x2bc3994b018562))))) (q (q (q (q (w 0x12f42d14b518152 0xbdc03482be96a7 0xa24141824b1642 0x2d5e2e8862896ab) (w 0x2d6619783350aad 0x8945adc04902b1 0x2d7e1b88a5096bb 0x111c3e387490941)) (q (w 0x29043244b618b1e 0x2d9600d87ba96c7 0x10025b3c4470aa1 0xa842f74b6989b2) (w 0x2db623084b096d7 0x83c33f838d1061 0x16ac4bb867296df 0xbbe17783e892ef))) (q (q (w 0xbca5b8c5390fe1 0x2ec5404b7380d2 0x2dce5b982f69503 0x2dd6146828705ed) (w 0x213a530c1ff14c1 0x227a5bbc333065a 0x213a5bcc8ab097a 0x5825bdc32b0662)) (q (w 0x27c44f4b7d823e 0x1cc4049869096ff 0x4f40a089ea9703 0x9fe16a827e9707) (w 0x1bd216ac10b0a19 0x298457d450d816a 0x278611289e08deb 0x2d42530c03904dd)))) (q (q (q (w 0x164452a4afb8166 0x195e008865694ab 0x2c9a591c1411645 0xac442e4b2784a6) (w 0x24f62c7893c90bb 0x265a534c59314d1 0x163440a45918b22 0x265e11a8ae0902b)) (q (w 0x2bb2570c67b16a5 0xfbc1284aed8cfe 0x29ce1f68a7284a3 0x2c0a540c0071501) (w 0x144c3754b0383a2 0x2c261188b088dd7 0x1de2022c24d0089 0x19d44af4779832e))) (q (q (w 0x1ef633d87bc92bf 0x1ec2567c22f159d 0x19e443147b18b66 0x2c162c58b0490c7) (w 0x28e2570c58b15c1 0x3452c4a3984a6 0x116004804494b3 0x2aa23dec58b0f79)) (q (w 0x30c4474aa98b1e 0x102e33a840a911f 0x1aa634486a90145 0x68a588c8bb1621) (w 0x17225a8c0070012 0x1c4364b538b56 0x2e1623089f290db 0x2e1e3e684bf1039))))))) (q (q (q (q (q (q (w 0x1c45c4c2cf057d 0x2dcc5c445f58bea 0x96417b4b8985e6 0x182c31b4b8b8106) (w 0x2e3e2418468971b 0x2e462dd85bd0c69 0x12ca5c9c2051035 0x1c415d4b95816a)) (q (w 0x9a25cbc5f90bee 0x2fc0914b998dba 0x2e762308a949737 0x24da548c0c11521) (w 0x17444954b9f88c2 0x4453a4ba1923a 0xc7c587800f1747 0x443b54ba58632))) (q (q (w 0x2e9e48b800b001e 0x17ca5d4c46313e5 0x142c0ae4bab888e 0x2c42285c11b021e) (w 0x16b42594bad8796 0x15b449e4baf85ee 0x18dc25485f69763 0x3c008823c9767)) (q (w 0x199a5dac5b90016 0x5943484bb78ba2 0x4bc348416582ce 0x2ee619482f4825f) (w 0x1cc203ac0750375 0x1b445cc41bb953e 0x2eee0cf8a789733 0x2a4a5dec34906f9)))) (q (q (q (w 0x30c5d74a938292 0x3c0088716977f 0x200e401800b1006 0x44007800b0f21) (w 0x2c11c4bc19216 0x98c44f4bc38022 0x5a440f4bc591de 0x2f260eb8591178f)) (q (w 0x2f1a5e5c5ab11f5 0x24447a4bc782f6 0x226415088a8979b 0x2f4633b8a62979f) (w 0x272e3b1856d1395 0x2f4e3b182090025 0x2f5610482050f95 0xbd25ebc67712d1))) (q (q (w 0x2f660038031057e 0x2f6e0b8817b101d 0x4a5eec16b1031 0x2c39c4bdf801e) (w 0x241e483800f0022 0x1bf2586c0111619 0x98c48f4ad795ae 0x135431c4be1915e)) (q (w 0x2f9618383e097c7 0x2f9e09f81450471 0x2d7a5f4c01b0f8d 0x24b446a4beb8ace) (w 0x98c48c43a5874a 0x24b6173899d1152 0x2ee2418c38f1061 0xcdc31b4bed8162))))) (q (q (q (q (w 0xfc2a84bef8c16 0x1aee35d8766807f 0x2bb23b3c26b05ed 0x6c4b04aed873a) (w 0x2fce23385fc97e3 0x1a4a4f1c53513c5 0x25c25fac3930712 0x2d45b649718306)) (q (w 0x2fe605881e697ef 0xbd25fdc7990bdd 0x11844404bfd8176 0x14c429a8ad297ff) (w 0x300e0c283469803 0x1a02602c4611445 0x22437e4c0782ee 0x16340ff887c8113))) (q (q (w 0x290e2e78a428b1b 0x171a604c0390969 0x20c3024c0b892e 0x96417946058762) (w 0x303e09b8680981b 0x286a608c4c30375 0x27c2609c01b0cfe 0xc41494c158866)) (q (w 0x306600d887c982f 0xa5c6064c1b8cfe 0x30762b683da981b 0x1f0260fc4fd0ca9) (w 0xebc4e38c218036 0x309600d86fc9847 0x29425b2cb6507c5 0xd244b14c278c96)))) (q (q (q (w 0xa5c05882f49853 0xa4459a8b549857 0x30be10d89d8985b 0x29a2618c675176d) (w 0x15b453146cf8d9e 0x173420e85e09867 0xcdc5f14c358b92 0xe4c12d837a97c7)) (q (w 0xba40e983808727 0x301e0b98c06986f 0xcf2607c135181d 0xa6414f826104b6) (w 0x30e629a859e84b7 0x1922341c2a10d05 0x1a2a60fc645183e 0x1a3a61dcc0f0712))) (q (q (w 0xb8a61ec0990126 0x1b44f94c3f8532 0x14ea620c5fd1592 0x2da229dc6d90eaa) (w 0xa841d6475589ae 0x101425d849e96d3 0x127e3a1873108a6 0x30b2621c07d01d1)) (q (w 0x2dcc4414c2d8646 0x1dee3bd86089107 0x25fe2e8897f0c59 0x16ac3e081110be5) (w 0x311e04f8590988b 0xd42624c38f102d 0x29c449446fb8df6 0x1a24360818094e3)))))) (q (q (q (q (q (w 0x1b0606082f68303 0x96417082f70075 0x1bea170c2fb0106 0xf8a37dc23301f6) (w 0x31361c58c4b861e 0x1a2a627c0bb009d 0x9644c34c51870a 0x315606082f898a7)) (q (w 0x2cac3ef84bd0fd1 0x315e25f88e89657 0x20d262cc31b05e9 0xb1c3fc4b7f96fe) (w 0x145c3fe42c79532 0xc1c50d45179532 0x2f0e0078bc298b7 0x696008800f0349))) (q (q (w 0x2e024f7c26313dd 0x139c27c84730132 0x26142a78551138a 0x1bf43ca87bf083e) (w 0x5ac2b687c114c6 0x2c364898b0c8dfb 0x2e063f6838f0fad 0x31761f083df060a)) (q (w 0x18e243ec38f10f9 0x119c2fd4c5f8bc6 0x232404887da98c3 0x3196340878898c7) (w 0x6965e181a50771 0x319e2ba85730e61 0x21f641a887d1099 0x310a634c69b1389)))) (q (q (q (w 0x11cc2a84c43865e 0x15ac3e08a630f7e 0x69632b81a48f83 0x2f7a635cb91121d) (w 0x22625efc00b0022 0x10d44924c6d82f6 0x4ee359813a886b 0x20c2359c6ef05d1)) (q (w 0x392377c679060e 0x19f462d4c6f80ee 0x82c10887cc98b7 0x30e625d8c3898e3) (w 0x11062a884410a9d 0x31ce289851b02b1 0x31d60a080ab03c1 0x23da624cc491059))) (q (q (w 0x2e9a63bc89f071e 0x1d8a63cc84f071e 0x31ee007800b0022 0x286a4e4c1851391) (w 0x443af4c7d8416 0x207263fc00f0016 0x19fc63e4c818416 0x2434471897298fb)) (q (w 0x20c074497390e6 0x5fc3474c8385f6 0x26bc40d4c8582fa 0x32260f9881a990f) (w 0x206a529c2a114a5 0x63c4e64c8b8ada 0xb2e1658bc2991b 0x7cc40c4c8f851a))))) (q (q (q (q (w 0x324e1318b529923 0x231264ac25915b1 0x325e45e88c1176e 0x32660f981fd0f99) (w 0x326e1e783cb174d 0x1f3a2bfc2250afd 0x20da501cc991406 0x230264cc8b5013e)) (q (w 0x16f45cb4ad195a2 0x7fc0fc87fc993b 0x7fc10787f0993f 0x328e1e98b189943) (w 0x32960fc81f30fdd 0x32943f88205101d 0x31fe4878c7e994b 0x329e3ff853911ed))) (q (q (w 0x2312654c4bd12d1 0x14e43e54cab8a72 0x168c65384bf0fda 0x1f8c5ef4cad8b42) (w 0x1fbc10687cc97bf 0x81463d4bd597aa 0x32ac3fd4caf9006 0x329c25e89429957)) (q (w 0x2072658c5a10b46 0x20a240ec7ff040a 0x208a659c809040a 0x200e6578803040a) (w 0x2522657c46114d5 0x131423d894d0a0a 0x1e543e185d112be 0x182c5cb450597ae)))) (q (q (q (w 0x15061fd85409293 0x2e5e47a84bf0fd5 0x22da65ac5d10fe9 0x5ac45b4b339666) (w 0x17445374cb79032 0x255c4a2881e94df 0x279611289e49973 0x31ea65dc2390bf9)) (q (w 0x13244144c7b9046 0x6143664cbd8f9a 0x2bae57582ba8d9b 0x2072552c0a51549) (w 0x20763ca8cb30f7a 0x7aa5e6cbcd0fd5 0xb6c1d24cbf8172 0x2a4e0a18a92874b))) (q (q (w 0x307259cc58f1671 0x8546014c1d8b12 0x262e33e898a9807 0x2d5a4f1c58b13c5) (w 0x19dc61c4b578cea 0x29be33a8a6e9873 0x24d2517cb91145d 0x8cc12d49358462)) (q (w 0x1dee2da877a84b7 0xcf22c6c67f0b19 0x164c57c433d8466 0x164e2c986ce95f3) (w 0x278a2c4c5890df9 0x162c61c46cf8cee 0x278e2c78b668dfb 0x1102418c6791061)))))))) (q (q (q (q (q (q (q (w 0x162c24f44418b1e 0x16260f98588893f 0x1f322c5c4bf0941 0x2f0a2c7c7e10ada) (w 0x1dbc4ce4b67859e 0x29bc47f476f82c6 0x30e647d87e11206 0x2e9a660c6030485)) (q (w 0x23ea1dec3bd0776 0x2b4a661c82502e2 0xeba662c5c9004a 0x1ec2494cc782d2) (w 0x332614b83ac80f7 0x240a665c31f07d1 0x270c4f14ccd8ada 0x333e0b8856d15c2))) (q (q (w 0x20fa668c2591529 0x1d3a669cbdb178e 0x328441c4cd583fa 0x8343ed4cd7993e) (w 0x22c410787fa99b3 0x337610c89f899b7 0x323266fc0b11325 0x20e40f9881b0316)) (q (w 0x27542004c8d963e 0x61c3b14ce1881a 0x2a423c4ce3832a 0x339666c87fc88f3) (w 0x339e08c821f02ad 0x11c1ea83d30021 0x3226644883899d3 0x2fca675c047001d)))) (q (q (q (w 0x8e41dc4bf3856e 0x322c465423b8476 0x82c0ff880e9917 0x7fc41e4c899912) (w 0x16042af4ced9192 0x23440ff884499df 0x33ce0ff873299e3 0x33d66448c8d0316)) (q (w 0x6ea679ccf31399 0x258c26284f906b6 0x30741ef87950f82 0x15b463e81711866) (w 0x1f1c3ad89610e36 0x6540cc876a8377 0xe9e3dd83a68f8f 0x234a3ddc0711505))) (q (q (w 0x258646888d712ee 0x10024b1c39b1895 0xb3431747c58f8a 0x121c2f24a839292) (w 0x1f4c25683f707fa 0xfec26687c4890f 0x183e3078a388f8b 0x2e443e9c66d1829)) (q (w 0x10ac217815c9723 0x178c025843c982b 0x10f662b87e08097 0x1f2a2f1c4a908d1) (w 0x338a3e5c211041e 0x312e64681990416 0x63e644818f19e9 0x2eaa62bc20b0ec5))))) (q (q (q (q (w 0x33d64648c8d8b56 0x31c440d82090fb5 0x210c0ff88ce98e3 0x33e655d8a6a99ef) (w 0x32762dc82531939 0x3a67dc0c314e9 0x2dca157cba5055e 0x16f43194b7384b2)) (q (w 0x13cc14a45bb8b76 0x2154233855c99fb 0x33fe13189a288cf 0xee253ec14914f9) (w 0x50c66f4a4d949a 0x22ac67f891a9a03 0x110e0cd844299ff 0x39407582d30101))) (q (q (w 0x224e67f889285a7 0x2a5415f824b14c1 0x6540cc875e99ff 0x341615988749a07) (w 0x7aa683cac903cd 0x17da684c149017e 0x226a685c5b90b7a 0x5ec2a74d0d8a2e)) (q (w 0x7fc469454f8036 0x34460ff88ca9a1f 0x344e46482110fbd 0x1f863f082111195) (w 0x20fa68ac2110fcd 0x343c4234d119a22 0x1b2636489e29a1f 0x1ace00d82630d65)))) (q (q (q (w 0x1e423d5c48b0f55 0xb345754d179806 0x346e10887e49a33 0x347647484bd11fd) (w 0x226a68fc3a11995 0x348600d8d0d131e 0x348e08c813f02b1 0x2b72219c60b0865)) (q (w 0x12f44244add87ee 0x82c40f4d25907a 0x1f2c672481f9196 0x349e33b8ba699cb) (w 0x34a642686751091 0x240a695c6770869 0x32044644d2d8cee 0x34be16383e29903))) (q (q (w 0x1f5a698c09f0d65 0x226a699c7e504c6 0x34d658388d10d66 0x1b2600d86c903ad) (w 0x2482524c1871491 0x12942518447097a 0x61c59f4d378036 0x34ee15982389a73)) (q (w 0x22aa69ec1fb14d1 0x212269fc91b04c6 0x34c648d88ab1a62 0x264a3e1c01b0f85) (w 0x259c6584d418286 0x32c60ff884c92cf 0x1d926a1c1ff1069 0x28d44b34d4597e2)))))) (q (q (q (q (q (w 0x6c53349678036 0x75600d81d494cf 0x16920ecc01b03b1 0x6c2d045a58036) (w 0x75e00d81d68b43 0x15424cac01b1329 0x6c2a645518036 0x168e00d85a28a9b)) (q (w 0x154a2cfc01b0b3d 0x6c4d045538036 0x128600d84a09343 0x1292251c01b0945) (w 0x6c51944a58036 0x1e5600d87949467 0x255a3a7c01b0e9d 0x6c4ac49578036))) (q (q (w 0x263e00d898e92b3 0x19ca334c01b0cd1 0x6c50446738036 0x275e00d89d69413) (w 0xea370c01b0dc1 0x6c4b4403b8036 0x1e6e00d879a92d3 0x25da1edc01b07b5)) (q (w 0x6c4c849778036 0x2cc600d8b309323 0x298a5b7c01b16dd 0x6c4af4a638036) (w 0x2f2600d8bc892bf 0x20c201fc01b007d 0x6c5eb48318036 0x2f4600d8bd097af)))) (q (q (q (w 0x286a341c01b0d05 0x6c6194a1b8036 0x311600d8c449867 0x21f256bc01b15ad) (w 0x6c4f7487d8036 0xb8600d82e093df 0x2223e0c01b0f81 0x6c65640898036)) (q (w 0x31f600d8c7c995b 0x10a377c01b0ddd 0x6c62d40438036 0x30a600d8c2898b7) (w 0x32d2282c01b0a09 0x6c2c54cb58036 0x32e600d8cb88b17 0x20723fac01b0fe9))) (q (q (w 0x6c1d3481d8036 0x258600d8960874f 0x9da654c01b1951 0x6c4bf42778036) (w 0x27f600d89fc92ff 0x6ea66ac01b19a9 0x31a45f4401b8036 0x24417a803a8377)) (q (w 0x5c401f40918106 0xbd4018826e98d3 0xbcc60b82f49a8f 0x7544a28bdc982f) (w 0x352604781d897bb 0x14ce29985370e61 0x1ea6a5c09f0945 0x15ac2d1407b8c32))))) (q (q (q (q (w 0x5a40eb4d4d8972 0x354609586909a9f 0x3c628380f10e4d 0xf82283c7450b45) (w 0x60c39f4d538e46 0x27245918d5583ca 0x2ac052873e9393 0x8444e487ea9aaf)) (q (w 0x83c405820b1056 0x27260f681ff1096 0x4f40a08c030e7d 0x202c41587eb1392) (w 0x83c10582111096 0xf4446b49c983fe 0x4f439f4d599392 0xf2c5864d5b8282))) (q (q (w 0x8140a1880a9abb 0x2c326accd591056 0x20aa6afc3a1073e 0x358e0f98d6187a2) (w 0x235c6ac8d659096 0x7946b24d599392 0x35644e488d703da 0x27246b188d69acb)) (q (w 0x249c29787bc9ac7 0xf3c6af857f02b6 0x3fc0cb89010ada 0x1fac0598d5711ea) (w 0x7a41e8882b0412 0x7b46b28d631096 0x27266ac89c911ae 0x7940c18d5703d1)))) (q (q (q (w 0x81442587eb1056 0x272440581f9041a 0x3924e4c1ed1ab2 0x261461241c5838a) (w 0x1bc412d82e69ab3 0x358e6128c230112 0x35964728911179a 0x31ba15cc1990571)) (q (w 0x5540764c6f8152 0x1cf20aac07f039e 0xbec50d473d97e2 0x35a61508a089acf) (w 0x2b326b5c4150a59 0x1a4c3d487310842 0x11ec17e83010732 0x1e5450d8c190f5a))) (q (q (w 0x272433f8bf112d2 0x14bc43b88e51222 0x7926b6c92b09ee 0x120c2f14d6f8436) (w 0x19ec105801a8bc7 0x270e4e185508037 0x24aa49cc3091271 0x223425a4d718cee)) (q (w 0x35ce15a8874911b 0x12fc2d187450b15 0x5240a389cc8e8b 0x5ec0b58c869aeb) (w 0xb4416b80ec9aef 0x35ee2d589249af3 0x18226bec3230075 0x12142344c6598ca))))))) (q (q (q (q (q (q (w 0x1d2c4c281d688d3 0x3c0058ba2890b 0xbca42ec85d0e97 0xbe401d4ba39a8e) (w 0x35fe27385529a8f 0x3196152829d18c9 0x34326c0c2c50761 0xb143bd4d0d858e)) (q (w 0x15c62b889f69b07 0x12826c2c30b0d25 0x2340eb4485890a 0x22f44f788989b0f) (w 0x16ac456492d925a 0x36262e585c704c6 0xdbc12484f10a39 0x32e45ee88b689e3))) (q (q (w 0x17dc2418a5e8a3b 0x28f60b88a3c97bb 0x32e63228a410f85 0x19ca6c5c5670b45) (w 0x31dc4644d8d8f2e 0x2d943cb899e98ef 0xac462c47978ce6 0x31661838b64933f)) (q (w 0x17ca323c6471841 0x18da6c7c231046a 0x1c343394d9189aa 0x364e1828d528e1b) (w 0x5626caca1517d1 0x135c0764d97805e 0x4640e74d9980fe 0x159c29787949b37)))) (q (q (q (w 0x367e3cc86729b3b 0x600180010271 0x168a001c10d06ad 0x19f462c43578992) (w 0x368625e85a498b3 0x154a6d1c56d0aa1 0xad43174da58c82 0xdce1b98c349b4f)) (q (w 0x12ca61ac74917d1 0x111c3864da98166 0x76409b81648e1b 0x285460c4dab83ae) (w 0x36be5c181e49b5b 0x3e427c80590e4d 0x1d6c3e083db14aa 0x2fa434d81d7003a))) (q (q (w 0x1e5420f816913ae 0x11cc22743db94c6 0x36ce51d88d09b63 0x15c00e829d1509) (w 0x1a6c4eb81d70762 0x36d661089c717d2 0xa5c1db80891131 0x1eb44314db782c6)) (q (w 0xb3415f48638e36 0x36ee50b87949b73 0x36f64a58a170b41 0x12ca6dfc94b1b75) (w 0x103421984d105da 0x370655d862e881b 0x5240a38a5913d5 0x8aa6e1c891140e))))) (q (q (q (q (w 0x5245034dc5878e 0x371c50a8db69b8f 0x2e726dbc03518aa 0x69a5cec0c3033a) (w 0x36dc15a8b0f0792 0x315425a8b9d111e 0x229401a8037169e 0x371c00480070186)) (q (w 0x1c0de81a6973b 0x2e740f48dc70012 0x2a326dbc0c3130e 0xf9c50a889b1536) (w 0x2db440b80e10fae 0xbec44c8db70312 0x315417b8987052e 0x2e740f48dc702c6))) (q (q (w 0xefc0d34a9b8186 0x36de0048007042e 0x58c2b689c30b45 0x228425b843f03da) (w 0x2b1425a8db7142a 0x22246e38187102e 0x2e740f48a9b0072 0x252c4b449c38186)) (q (w 0x270c0d382130ff2 0x2b1425b8db7142a 0x1c54d80391112 0x7a40f68dc70012) (w 0x184a4e1c0c3173a 0x260c4278bd904fe 0x15640038a9504d6 0xe425a8889111a)))) (q (q (q (w 0x30c6e38007152a 0xedc62a427f9386 0x9fc0ce888f0072 0x9fe0038dc71386) (w 0x32fa4e1c0c310e9 0x270c67f806d0a56 0x2a6e13f8dc30186 0xafc54a824b04dd)) (q (w 0x2a6c25a8071173b 0x21d413f8dc30186 0x270a54dc27f0186 0x2f444574cbf84fe) (w 0x205c0cb88a10ada 0x4140f481ed0372 0x2a6c65f82b713d6 0x33fe25b80c304fe))) (q (q (w 0x27ac67f8147140d 0x9fc54d8cbf056e 0x368e0b88da299ff 0x31a26dbc14713d5) (w 0x228440b8c698ada 0x60c6db8a069b8f 0xa5c6e188991b8e 0x2db413f82b713d6)) (q (w 0x30c67f84b1087e 0x1d9a13fca9b197e 0x182c54e47678646 0xca465488aa9537) (w 0x1fe41028b4f1296 0x4145c1881713d6 0x2fe455281e91382 0x285c13f889f0162)))))) (q (q (q (q (q (w 0x32fe0dc81e49383 0x8240cb8c331141 0x205c41989bb0fae 0x2c540dc81e919be) (w 0x285c16d89b30286 0x22844e087d69067 0x36ec2d2856d097e 0x285c13f889f040a)) (q (w 0x20ce41987f91296 0x79c0f281471375 0x2fc43b288329377 0xb6c4dd81b9102e) (w 0x2f45434833942e 0x226a419c8331377 0x86410e87f915da 0xc2c18781dc9383))) (q (q (w 0x86c44d8a8d07be 0x168c4a58c670ff2 0x27043eb84bf12d2 0x2fc438d87650d9e) (w 0x285c429889d1146 0x9fc44f88af03da 0x12fc5eb41dd9066 0x8543fc87d71296)) (q (w 0x22bc0ee88170426 0x20cc0f6827f113e 0x9fe3058a0483bb 0x3082187c1f107bd) (w 0x367c2f945a3942a 0x23141c788b09067 0x23640f8882c9383 0xae62ed82b8940b)))) (q (q (q (w 0x2a1e1258617145d 0xb8a546c3491411 0x17b447042e3860e 0x2b5a67fc3ed07e2) (w 0x367e46189230542 0x31426dbc1d3075d 0x36dc4eb898f180e 0x2854612869d067a)) (q (w 0x14643554c5187b2 0x18404044d189a2 0x14662308c4080c3 0x340cf86e31495) (w 0xcb41998b0c8dc7 0x310609889fc865b 0x26aa5adc21f16b5 0x261a146cb8d051a))) (q (q (w 0xa0615a82f50502 0x10a6dbcba10c59 0x1a5a0fbc38d03ee 0x10e60ab815b0872) (w 0x36e0ae80db02b5 0x25622f1c06b0bc5 0x6fc0e24697897a 0x71604f84a4837f)) (q (w 0x2e3426b8d9114bd 0x89407644d78c16 0x195e18e865692b3 0x17e265cc5ab1971) (w 0x13e45394dbb856a 0x371e10d83e89b87 0xfa22c8cd590b21 0x4140f44dc9864a))))) (q (q (q (q (w 0x22326e5c0c3136e 0x18c419c4dcd8072 0x12d424184b29b9f 0x33e10e80ce8907) (w 0x234c4688cb911ad 0x6745264cb9942a 0x37462be811c949b 0x12d230ec3c50c39)) (q (w 0x374e060841308aa 0x37561fc84ed143d 0x32225b3c5bd16cd 0x138442a4dd799de) (w 0x2c8c55287909bb3 0x6646714ddb962e 0x327e0a58c9e99c7 0x25c233ec67d17c9))) (q (q (w 0x19ec1ab49718426 0x2f9633d8da086af 0x258a233ca1908cd 0xffc6ea49638cf2) (w 0x17962dd85e49433 0x25fa154c2310551 0xfe4025497f8cea 0x35ae0a18d6a8097)) (q (w 0x5521b8c37109e1 0x8346de4155843e 0x136e1fc84da89e3 0x9da15cc00d0571) (w 0x285469042778cfe 0x31961188c648cff 0xf8233cc6791831 0x32d21f0c3d9142a)))) (q (q (q (w 0x28544b04cb58cea 0x32a633d8ca892c3 0x136a025c4d90095 0x285469a44d987f6) (w 0x162633b858889b7 0x2a49dc93b03ad 0x2ca2690c3a1073e 0x6245234b298282)) (q (w 0x2bcc03581e2948f 0xf141e18bb49a6b 0x2b5656a88349b43 0x10de49b84370961) (w 0x88c4268bdb0d91 0x12843f68599043a 0x111c33b81ed0b16 0x1fb433a87e88b33))) (q (q (w 0x154c3208baa8d93 0x20b433a8828926f 0x230433a88c49b7b 0x2d1c56482808ceb) (w 0x37565ba8b349593 0x2f7431b8c8f0c65 0x29ec306caf70c1a 0x200409888a097bb)) (q (w 0x19a61ca8668991f 0x20f4474817b1169 0x2f1c2248bc89bbb 0xac61588ba28893) (w 0x2f265e48cb703ad 0x31a65bc06b08dd 0x298a6efc009001a 0x9426f0c1fd097e))))))))) (q (q (q (q (q (q (q (q (w 0x32c446c425189f2 0x2b5656a884c89f3 0x24a24e0c9c11131 0x378e45588d5071e) (w 0x2cc21edc56d07b5 0x1fc442487cf072a 0x2cc64228835109a 0x24a26f2cd5903ad)) (q (w 0x23c26f3c8f71952 0x75c04f82df0bde 0x30845f481110d36 0x37ae4a88d229bd3) (w 0x1a5a6a2ca151a89 0x4fc0874697872a 0x195e19186569bdb 0xec14b80830d65))) (q (q (w 0x17dc5a585fd086e 0x17f221bc45707f6 0x172a22bc5f716ce 0x4a45554b4b8806) (w 0x2aae0f5889b1a1a 0x2d9e0cd81971399 0x219e59488671399 0x30c2588a910ce1)) (q (w 0x2a540708dc48ce3 0x19c450385a7169e 0x169e0618aef139a 0x6742ad8c091529) (w 0x30c57789cd0b4e 0x384677822a8b4f 0x26dc4338a91169e 0x14b2548c0c3140e)))) (q (q (q (w 0x12cc25b89690a5e 0x30c50a8a950072 0x2a440ed81ed033a 0x76c230894083b7) (w 0x2a520edc0c3119e 0x2ca601a8037158a 0x2a440ce81db157a 0x1ba44e641db8186)) (q (w 0x169a0edc0c303b6 0x281c4338037158a 0x76c0618aef139a 0xce412683d68b4f) (w 0x18c455d85f68dd3 0x2a5459280e10dd2 0x19c425a803905ee 0x2d9c0cd81db0ab6))) (q (q (w 0x76e061819d0312 0x233c0ed8ba90b4d 0x66c59441db8186 0x79c0f4819d16ce) (w 0x25a20edc0c303b6 0x5244e6420d841a 0x30c0f48dcb0a2a 0x273403688748a2b)) (q (w 0x79c6e58515006e 0x351a01bc0c303d2 0x232228ac25904c6 0x23022d3c8d5097a) (w 0xb0c1544671897a 0xaa61d783ad00b6 0x55a0dbc41f036d 0x41c08083b51642))))) (q (q (q (q (w 0xefc1e38c888dd3 0x2a46003888c90cf 0x234c45489531249 0x234429088d892a7) (w 0x232a290ca1511aa 0x1282577ca1516ca 0xdb40ac4b25888e 0x1ac234436d82be)) (q (w 0x5ac5ed881888d3 0x3aa594cbc7116e 0xa84044406180c2 0x20041c688ca96cf) (w 0x2f1e63688a09753 0xfdc1fc85bf1025 0x19cc3cc85ec8b7f 0x285446588d3088e))) (q (q (w 0x302666285c697b7 0x25a45c3856d0879 0x30fc345443d8f2a 0x2e1e1c2838b0e0a) (w 0x11ce239847d0bd9 0x9d613e82750b91 0x1da41ab81b101a9 0x183206ac4c90d5a)) (q (w 0x82c3fe41b195ea 0x16ac45e460d8fde 0x2d0c45446ad917e 0x21d401c8a909687) (w 0x2622548c0c305f2 0x2a444644c3f8542 0x33166e8843098db 0x314e0418c531161)))) (q (q (q (w 0x1c2c4d2894506fe 0x343450a8c25130a 0x1ff444d8131193e 0x285406985a49b8b) (w 0x314a069cc9f0a72 0x1c2c4d2837f177a 0x1432629c131130a 0x11845b687db1102)) (q (w 0x34c46a85a7132a 0x19ac25b85670b9e 0x1db43da85a50b42 0xb6c6e288cb18a6) (w 0x226c46c8539142a 0x34e3fe8c9f1a1a 0x3c2286ca151849 0x7c04987b58846))) (q (q (w 0x7540a8814f06fe 0x261435f870b134a 0x16942d0847b0a1a 0x216c46388cd142a) (w 0x35140988c9f0a72 0x23643fe80d30076 0x17f2069cd0d1136 0x4f42814c539576)) (q (w 0x337c5fc8bed162a 0xec14b86b28a07 0x226c50a8b1b0bbe 0x111c6224b1b8106) (w 0x281c5a388c911a6 0x234450a86b30076 0x13046c14bed8a86 0x1a542f6859d08fa)))))) (q (q (q (q (q (w 0x16ac5b0864f0222 0x32e461087c3088e 0x2d1c63687db11a6 0x216c50a8a070162) (w 0x2fb414b88d10a86 0x25da636c89b0106 0x4e400082ab0046 0x90c34586b70dbe)) (q (w 0xe041bd8389072a 0x3094161870b0726 0x31b401d826313de 0x2fb414b83b90676) (w 0x234458d800d01de 0x233450a8abb11b2 0x20c1d481d110b6 0x128a09cc89b03d6))) (q (q (w 0x1b94155468b897e 0x182c5508a7a8dcb 0x16c20387269543 0x106427384e31756) (w 0x16ac4f184a508e6 0x1d1c2238b251552 0x2fa43ad86730f32 0x20e46448de8894b)) (q (w 0x177c0b1819d0326 0x17a446588b10dc6 0x234c22385ab0542 0x235c4f7843f0bfa) (w 0x285435982971576 0xb02271c8c905b6 0x169a160c5cf0ba2 0xb0464988d30c5e)))) (q (q (q (w 0x236427184a1096e 0xa5c17d88d71576 0x1d1c46486b313de 0xb0650a867312ea) (w 0x60e0f281831399 0x23446a0819d1555 0x3434094899289c7 0x17a61a48ad90702)) (q (w 0x206c340856f0ae1 0x58c0c3834b0882 0x145c55588cb06f6 0x17a44588d4109c6) (w 0x25c5838c63013a 0x233446482c10106 0x98c46b885b118e 0x1c2c5f4875b1136))) (q (q (w 0x138e50a88d1184a 0x23440f581431555 0x10fc64585508a2f 0x104c5f484b50eb6) (w 0x67458f81871196 0x1434385851702c6 0x3674296450d942a 0xbac27982950956)) (q (w 0x2a3c09c81ed1196 0x2fc3618d75163e 0x235c50a850d0172 0x10dc469450d892a) (w 0xe2406d89a712a2 0xdec09b83831a1a 0x40406283930702 0x34077833b148a))))) (q (q (q (q (w 0xa5c2ef83b90012 0x285461286b30e16 0x2aec46388cd119e 0x234413182db11b2) (w 0x31604188391136 0x2b641c98c3b0701 0x27bc38582c3053e 0x22c41a48c250d66)) (q (w 0x216c46388cd142a 0xb0221bc26311ae 0x20e40418437018a 0x31646c88d11136) (w 0x20c44d82c111a1 0x63c05786f48a2f 0x145c5f4869b03ae 0x20c21b80c502c6))) (q (q (w 0x234444d88d9142a 0x5ec61440c59072 0x10dc2c48c86886f 0x236444d88d71196) (w 0x285446688c710b6 0x174464944379072 0x135446988d50a2f 0x15be2098a0b158a)) (q (w 0x174425984d511a9 0x28544bb8c930806 0x234413188d711b2 0x67c4e645719136) (w 0x234c5c28ac1195e 0x2aec467856f0ae2 0x235c44d88d111b2 0x10fc42c456f85b6)))) (q (q (q (w 0x100c2e784b50c6a 0x234c4b085ab1926 0xa5c17d83a5157e 0x1f6c04686b313de) (w 0x19cc4ba87990ade 0x235c55d8a15086e 0x20e444d88d104c6 0x2c1c16040c5818a)) (q (w 0x31644d88d1018a 0x25d420285d70b95 0x236450a867309c6 0x232444d88d104c6) (w 0x10de05985e88583 0x234c65c865d1925 0x2a0a271c8d711a2 0x138c16d856f9576))) (q (q (w 0x98c612870b15b2 0x234450a867312ea 0xb0428688b10692 0x236444d88d7018a) (w 0x138c53788d489c7 0x1e4c38584370fb6 0x14344588bf1184a 0x285413180c50582)) (q (w 0x235c44d88d111b2 0x308c12d8088818b 0x83625f820c84b7 0xb0634987a90ca9) (w 0x33c221bcd8d0c59 0x138e658830712fe 0x138c286c1ff1091 0x15c66c98c2489c7))))))) (q (q (q (q (q (q (w 0x8fa2aac4650aa9 0x13aa082c109020a 0x1d6c2a9855109f6 0x19ec3e08be912fa) (w 0x13ae33b89248213 0x13ee00380bb1a09 0x116403c87bb00e5 0x2eda039c0a9129e)) (q (w 0x51c3b5407997ea 0x2940f144598292 0x1b0e10a85e9830a 0x1b8e1e483cd0021) (w 0x79c36d80bd139d 0x1c0625b87008e4f 0x2b7a0f0c2ef03c1 0x85c43642ef8106))) (q (q (w 0x1ea60a481e903d6 0x21ba42cc2171675 0x233e11882351756 0x90c34780230d15) (w 0x2454473887b070a 0x534106468b915e 0x23640f0821b101a 0x9e409480f50d16)) (q (w 0x9641bd83810706 0x23dc0b182f30122 0x1c2c45782fb13ea 0x1a2e3398747184a) (w 0x25861f48b551935 0x162c481843f05d5 0x1d1c61289610b32 0x249446287070e16)))) (q (q (q (w 0x2d02175c8f702c6 0x86c40683870722 0xe041c1812903c2 0x239c43d82eb06f6) (w 0x249414e82a5122a 0x24445783ab02c6 0x96446289f511ee 0xc405b876b01de)) (q (w 0x10d414b82f305ea 0xc418f8c9a8063 0x8745fc4031886a 0x21340b180310fda) (w 0x30ac4264031886a 0x2fe40f68a1a8123 0x58c3f6809105f6 0x236450a8435109a))) (q (q (w 0x84450d40918062 0x285446c80910d16 0xa9414b884d0062 0xeac492829d086a) (w 0x8d42f74031918a 0x66439f40918462 0x2b5c131891c81df 0xf3c6af41e1915a)) (q (w 0x2c8c07781e6846b 0xdfa077c9f91aae 0xbec1f4838304b6 0x96e612870b1ac6) (w 0xf344be8da31055 0x21dc1f48d5f16ce 0x249a175cbe90eb6 0xbec19b8c3f0212))))) (q (q (q (q (w 0x21dc0028751115a 0x89448e82eb11ca 0x7404981351016 0x275c62087c10de2) (w 0x22b44e48c250b22 0x212c6b8889502f6 0x42648083bf1186 0x1fac0fe808d0b21)) (q (w 0x230c44a884b0212 0x4266b88901077e 0xfa2175c56d1ac1 0x107c6e14391865a) (w 0x299c3cd829f0542 0x1acc53187950f82 0x25c4415891d0ada 0x2e40f2873f02c6))) (q (q (w 0x29dc13681430106 0x272445689110436 0x14e4495443591ea 0x166417587948b33) (w 0x240421a880b1392 0x10d605f87a885d7 0x230c44a82eb0211 0x942084cd71077e)) (q (w 0x30cc60e87950976 0x35343ad89110ada 0x96a128cbe90ed2 0x12645cb80f9043a) (w 0x1e6c6198c1d04a2 0xf4441581710ada 0x22b448888e51392 0x9465f4875b092a)))) (q (q (q (w 0xefc46189c9188d 0x4245f4869b1202 0x212a12dcd71112a 0x35c4084825b04a2) (w 0xefc46188951202 0x2f3406a8d648213 0xcb419889270fd6 0x20ac1e582fb161a)) (q (w 0xf3c6af83d107d2 0x22544e48d71115a 0x202a06ac3bf1186 0x12544b480d50b32) (w 0x3566b88be91392 0xb6416b80270c75 0x10ec1488ab0804f 0x2c5c39f4251866e))) (q (q (w 0x35e4013804104b7 0xcdc38f8251161a 0x12f45cb8927154a 0x125408480d5096e) (w 0x202c2cc820c804f 0x9c10e821b0fd6 0x7e451940279ae2 0x27c6b888ad0262)) (q (w 0x11d420d89f681ab 0x2c145708d4b09fe 0x94604f84bd1952 0xf341e48d5f0721) (w 0x20ac1108251124e 0x4dc0eb8d4f180e 0x28cc34d87490ed2 0x35440589c917d2)))))) (q (q (q (q (q (w 0x35c4013884b013e 0x22b448888e510ee 0x9e44a83bf1186 0x2aec06ac519195d) (w 0x23d41df891304a3 0x78216bc109004e 0x248c6b888c30542 0x21c19e83ac83c3)) (q (w 0xbfc48e86b30116 0x30844e381e10606 0x22b448888e51ae2 0xb5c46189230542) (w 0x147a0f0c3bf112a 0x35c40f38c2102c6 0x248c150821d0166 0x275c0b48d6085b3))) (q (q (w 0xb6442581311ae2 0x20c5c289c9115a 0x244c0ea81d902c6 0xb5c16c42eb9392) (w 0x23d41df88c3112a 0xb5e0f087eb004e 0x212c0988d5905d5 0x7843f58d7105ae)) (q (w 0xefc46188ad112a 0x78601388f50212 0x262417d823507d1 0x309415086f1123a) (w 0x8946b882511246 0x230c45688951226 0x42401388f5077e 0xe0211ac1e11016)))) (q (q (q (w 0xcf410d81e90252 0x23404580871096 0xbfc15086b30106 0x367c49189bf0606) (w 0x2aec13180d50f86 0x244c48888e5123a 0xefc46188ad112a 0x202c084802711ea)) (q (w 0x9e11a87eb03c2 0x9a043cd5f07d1 0x83c6d640279ae2 0x202c01388d7073a) (w 0x12ec398408b9256 0x14cc3ca89690ad2 0x4265f487691a9a 0x7862b3872b1609))) (q (q (w 0x28544e483071435 0x8d644a802711ae 0x5d44eb80f90aa5 0x286a128cbe90eb6) (w 0x9c46b8a151392 0xb661c788ac85af 0x1854074807708d9 0x20ac5c68637043e)) (q (w 0x135425885430ada 0x1d646c442eb8116 0x248c2018895123a 0xbfe26a84b316da) (w 0x3ac02383c11619 0x5ac415821f1886 0xbac52a85511186 0xb5c17d82ff1202))))) (q (q (q (q (w 0x1d6c04584b1087e 0x28543e1869517d2 0x8d449384d5004e 0xbfe1c18c1885d7) (w 0x2714415811901b6 0x1cfc5f4869b0116 0x28cc09480a9015e 0x235c4e482eb0106)) (q (w 0x73a181c027142a 0x5645ad80d70af6 0x1eda196c21f0232 0x36c0808103047e) (w 0x353c461858d0706 0xc0c480832d1056 0x2bc39f808b1226 0x58c51981290152))) (q (q (w 0x2724175808303ae 0x28545f4869b11ae 0x35b451b40db804e 0x244c2b6890113aa) (w 0x285429785a1112a 0x40e01388d71392 0x35c2c6838319cd 0x20ac10f8119039e)) (q (w 0x14bc2d085670206 0xbec094816301b6 0x354c51981d70e7e 0xbac04180af0152) (w 0x249c46b89c90116 0x1da434d8c25046a 0x2be0138a1517d2 0xbec489815512a1)))) (q (q (q (w 0x75c0b18c251aa6 0x22c34d8895013e 0x2bc47a8969096e 0x2fa43b485a10ace) (w 0x9c46b89c9142a 0x36e17f815a81af 0xcc03e804b1619 0x366407580ed0802)) (q (w 0x12e10f89130082 0x100458686190925 0x3b40358049008e 0x12c39f807701d2) (w 0x36c08c8121023e 0x168425b856701ae 0x8d4493891312d2 0xbec57c81290ed2))) (q (q (w 0x2bc47a8c251aa6 0x2fa446b89c9112a 0x22c10f8027142a 0x2c340e6807a81af) (w 0x1ac02480470802 0x1cfc03b80e901da 0x48408f87550096 0x36c10f89130232)) (q (w 0x22c10f80d70a5e 0x2be40948235124e 0x23d46128d5305f6 0x235c4e48895015e) (w 0x1d2025c027142a 0x319c3be86a3022a 0x59434786810e62 0x128420c80230972)))))))) (q (q (q (q (q (q (q (w 0x3d417e809f038a 0x17ac2e6407582ce 0x98c456407b85d2 0x10cc491891d00f6) (w 0x159c531849713e2 0x240403a843f0ac2 0x58c025882b02d6 0x2be46a981d705f6)) (q (w 0x276c05788f5013e 0x1b1434d87490d2a 0x2fa43e18673184a 0x244c48888e510ee) (w 0x235c4e48a15112a 0x8d449380cd004e 0x159c28384a08097 0x1d62b2855f087e))) (q (q (w 0x10fc3b28d8b0ab9 0x58c0eb84850d8e 0x28542b8407b80ea 0x1fac01388d71392) (w 0xb5a025c8950096 0x235c44a80af860a 0x356c6aa40d7804e 0x22c59182191806)) (q (w 0x20aa06dc04b1096 0x35c3f580db1866 0x12dc01389c9142a 0x2c8c552825a81af) (w 0x12c425808b0432 0x40c05787ea8207 0x9c46b80d71202 0x28f446140af912a)))) (q (q (q (w 0x36c34e80ef1056 0x1fac4918c250432 0x285417d8305171a 0x2bc025884b0116) (w 0x272462d89271202 0x286c01388d7112a 0x9c46b89c9142a 0x40c2b887ea8097)) (q (w 0x272450a88950096 0x1b6a013c02711ae 0xbbc0eb404b830a 0x309450d898505f6) (w 0x2be3e98a508117 0x20c06181d71095 0xa1c44140d7804e 0x35c404440db8496))) (q (q (w 0x2c2c1938ae681df 0x371a081c02711ae 0x82c6194115864e 0x12d4038888c82ab) (w 0x8d66a88532838b 0x19bc398864b00f1 0x22b42ff86030c02 0x24ac5d085350c4e)) (q (w 0x253448888e510ee 0x159c5f887930f86 0x35c44b48a6309fe 0x1e6491891d1392) (w 0x247212dc5351255 0x2444472892b0816 0x96c2f38bf10f26 0x25a453184ff00f2))))) (q (q (q (q (w 0xf7a03cc9c91ae2 0x2fc438d89c9071e 0x303c02b80ee84b7 0x255c0b48dab13ee) (w 0x230c4158c670aea 0x21c1df884b0442 0x21dc12d88d7022a 0x2fa434d891111ca)) (q (w 0x249c0138a6309fe 0x14e4405853500f2 0x3be4e48d7112d2 0x3bc6af825b11ad) (w 0x249c01388ad164e 0x24ac29c880b00f2 0x1e64e48d7112d2 0x22b2077c2211a3d))) (q (q (w 0x272403c82fb1062 0xc9c6db8926822b 0x9c495811511ae 0xbec6b88bf10f26) (w 0x287448e407980f2 0x26d425982590806 0x132447a87eb016a 0x45625b8027097a)) (q (w 0x272449582d91831 0x185c6ae425b9ae2 0x96c46b81030c6e 0x12f44938079096e) (w 0x202a16bc07911ea 0x15fc42582d9934a 0x2dd414880830162 0x12f4493863905ae)))) (q (q (q (w 0x1a6c01388f5172e 0x40c25b8d7117d2 0x1e412d88d7115a 0x18e408a89268523) (w 0x2d417b84b30b5a 0x35c43e18695004e 0x24ac12d8103096e 0x240208ac29100f2)) (q (w 0x884415816b14ba 0xa4c17982cf010e 0x35c0b186371226 0x30405d873f1392) (w 0xb640138639175e 0x2efc4258baf0106 0x1fac26489270c72 0x40c4568291022a))) (q (q (w 0x1e425b825b11ae 0x35c40138be90d36 0x9341dd8338804f 0x30425a407985a2) (w 0x18e2043c4610826 0x18542f240d7975e 0x5c440d410387ee 0x93621f8860822b)) (q (w 0x1ca41a284e50c91 0x1dec3c4878b0d02 0xb2413d86230c12 0x2b5c20e80590042) (w 0x30943788b5305d2 0x3084346867312ea 0x96e2d5883308ee 0x9a148cc351671)))))) (q (q (q (q (q (w 0xeb2167c7f90692 0x1c2c34e8ad9181a 0x15ac4fb42d78692 0x2cec38b42d98ad2) (w 0xf643068c0314fa 0xbae0f687cb1942 0x191a177c6771019 0xbfe1a48a8d10e2)) (q (w 0xc0e17583d10ff9 0x2a9453e8a0f0e2d 0x7b41818ca517aa 0x1fdc33b8d688607) (w 0x2b043ce880d100e 0x1fe401383491576 0x1fec036816303d2 0x1c5c05281e70332))) (q (q (w 0xb3c611432d94fa 0xcb454787fb02e2 0xbbc0f687ef194a 0x227a167c3031002) (w 0x1682177c7d7011e 0x34aa181c74f0b1e 0xefc50a432d85b6 0xb4026432d865a)) (q (w 0xb6296815d182a 0x1122026c43f0969 0x1b246de867503de 0xefc1aa41ef9a52) (w 0xcf633b88c48673 0x349a19cc3690671 0x16ac01343458796 0xeee1e88a028723)))) (q (q (q (w 0xd245a987730759 0x18d43cc8a2a8783 0xf041d685cf0e26 0x285419985ab0692) (w 0xf0650b84eb004e 0x2f841e083bf0679 0x28541968677145a 0xcb464d8a14865b)) (q (w 0xf3c1a2432d8cee 0x19ec63f4345942a 0xcb61968a348783 0x2a0a1d7c343075d) (w 0xcb416d8a15077e 0x28d2196cabb146a 0x30c50944198f56 0xcf451a8449158e))) (q (q (w 0xefc1e8832d0076 0x10640f68083142a 0x1f4c51a44858cda 0x1216685848509cb) (w 0x11a45c680c303dd 0xf44196803b0bc6 0x7be0418a15077e 0x7bc2308ac71469)) (q (w 0xa5c20c84850cda 0x13941278d2683df 0x106650a83cb079e 0xf3c6938dd51469) (w 0xcb401d8a150796 0x28d20f7c1ef08d3 0x17e45da82870c6a 0x19b41e583cf05e6))))) (q (q (q (q (w 0xa1e50a832d0076 0xcf450980830891 0xefc1e8841908d2 0x7bc21d829703da) (w 0x7be50a83e5050e 0xfa46938c2d1469 0xf3c196803b03de 0x7be50a83bf0796)) (q (w 0x47455d8bb309b9 0x37c219860b171a 0x28d45c68c2d07d2 0x27a411b83bf08d2) (w 0xcb401d83cf03de 0xf0206fca150796 0x37c0f7c327063e 0xf2c1e7832d0076))) (q (q (w 0x7bc01d40df942a 0x28541e583cf065a 0x3e41b08a8483df 0x16cc01182a5053a) (w 0x24467f86490c8a 0x29045a985cd0bde 0x1c4c38889750f32 0x9c44cd8ae5141a)) (q (w 0x16ac1a482590bfe 0x18d45c48a2d09d6 0x28541df8a3501b6 0xcb401d81ef01be) (w 0x5a44164287868a 0x2d4c2f786610062 0xefc1e889750f32 0xf062d580df142a)))) (q (q (q (w 0x16dc32c83610581 0x1914118829d09fa 0x1c4c3d083ad0c92 0x34b2160c5ab0782) (w 0x10fc2a584e10ac6 0x1e1c3d185ed0c92 0xa1c0b182c105ae 0x9c427583490b56)) (q (w 0x28b412c866d0bfe 0x28d406d86351712 0x7bc06f8a15077e 0x9c1a2832d0076) (w 0x28541df833d142e 0x37e0cd86da81b7 0xad449283911065 0x12d421f891f052e))) (q (q (w 0x7be06d84130182 0xa1e060804f0779 0x14b438d89511a5d 0x156c5f8884d140a) (w 0x1c446819d0326 0x245c20984b50906 0x64e06d88d90182 0x17fc318873d1251)) (q (w 0x2aec14381931b76 0x315453c803505f6 0x12cc25b800903de 0xd606d84130182) (w 0x58c4578c29004d 0xd601a80db118a 0x75c0c9c08310e9 0x240b18be90d36))))))) (q (q (q (q (q (q (w 0x7be06d8195109a 0x21340f781f31059 0x1daa0f7c18b032a 0x2132143c4fb006a) (w 0xb0604180c303b2 0x1c2c16bc0db1849 0x359a19ec381065b 0xbcc14588d903f6)) (q (w 0x313c060876b122e 0x2d43f680c3109a 0x20b2145c0db009e 0x1e1448181bb078e) (w 0x1ba40ae81ed12a2 0x43448b8131101a 0x20320ddc0db0202 0xb040f681f502ae))) (q (q (w 0x6ec1c087090d36 0xee419d8a450202 0x30c42680831642 0xa1412c80b50fda) (w 0x13c060876b03de 0x55e14588af189e 0x1f545d382d11745 0x91a0ddc15703de)) (q (w 0xb444c18bfd0182 0x6ec0ab87d5174e 0x55c0dd828682af 0x24945b0890282af) (w 0x242ed41bb81b6 0x20c58e8d0c83df 0x24f42528c19109a 0x236441685670416)))) (q (q (q (w 0x17fc1df83c70cde 0x245447384470bda 0x7bc3b588f710f6 0x19cc3cc8be90eb6) (w 0x247c2d586450c96 0x55c3e18a41004e 0x240a0fac0db0676 0x43449281f51496)) (q (w 0x7d60ab81ef0ed6 0x36ec142c66d19f9 0x2aec0ab81f5168e 0xee452c81ef0ed6) (w 0x23640b1808a83df 0x22e06d884d140a 0x9fc6d08b8f0519 0x22e1df808a83eb))) (q (q (w 0x7ba143c0b103d5 0x7ec49d428b856a 0x1e458781fb91b2 0x31c6ef8a7905f6) (w 0x55c48b8083109a 0xad4145806702c6 0x1f1a03cc0db0fda 0x62c04540c7817a)) (q (w 0x19c03c80ad0ed6 0x2d1a03cc28b018e 0x19c1948bbb03ea 0x1e414582b502ae) (w 0xbec19381fa8117 0x22c3f68ddf14f2 0x58c0ab808300f2 0xa2c063884d056a))))) (q (q (q (q (w 0x1304538407981b6 0x240c0dd870d096e 0xed452680db124a 0x23dc041829705da) (w 0x2c43f680790186 0x292c086879e8117 0x7d425f81ba83eb 0x23dc06380830116)) (q (w 0x2f43b580790186 0x22e05887ed016e 0x31e06d809f1bc9 0x10da0ddc2eb0ff9) (w 0x36cc46a41f581b6 0xd241c282a883f7 0x2dc442642a984f2 0xd1606d83e28583))) (q (q (w 0x16921c8c0db07b9 0x36c2d043bd81b6 0xf7606d866a8783 0x199a1f1c0db0cc9) (w 0x36c31543e581b6 0x10de06d86268833 0x167a224c0db0c51 0x36c1ef446981b6)) (q (w 0x121606d862c87bf 0x2a22260c0db1465 0x36c3ca44e581b6 0x13ee06d898e89d7) (w 0x2fc2283c0db12c9 0x36c3e1451981b6 0x158e06d8c208a3f 0x19ca2b8c0db17d1)))) (q (q (q (w 0x36c566457b81b6 0x167e06d8a088b33 0xe5a2d0c0db13ad 0x36c4b4439781b6) (w 0x16b606d89768b4b 0x298a2edc0db1321 0x36c61145eb81b6 0x185606d86828c1b)) (q (w 0x164a30bc0db1865 0x36c622459381b6 0x189e06d887c8c33 0x2be2314c0db13dd) (w 0x36c3e0462b81b6 0x22606d80888c5b 0x32b2318c0db1899 0x36c64b465981b6))) (q (q (w 0x199606d8c288cc3 0x1fd2282c0db0a09 0x36c40e466781b6 0xe9e06d83a68cd7) (w 0x1aca339c0db13f9 0x36c533467581b6 0x19ee06d8d308cef 0x354a341c0db1a99)) (q (w 0x36c5b2468b81b6 0x1ace06d892c8d47 0x2a32187c0db061d 0x36c6da46c981b6) (w 0x1c1e06d8c5c8dd3 0x20ca388c0db0f2d 0x36c386471381b6 0xf6e06d83da8e1b)))))) (q (q (q (q (q (w 0x10f2323c0db0c8d 0x36c6b4443d81b6 0x19a606d86688e7b 0x254a2c8c0db0b21) (w 0x36c5b3473f81b6 0x129606d84a48eb3 0x1d123b9c0db1bc1 0x36c084474581b6)) (q (w 0x1d606d80748213 0x1ea106c0db0419 0x36c128407b81b6 0x55606d815484a3) (w 0xa4212dc0db04b5 0x36c17f429181b6 0x36e06d830285ff 0x273a181cb810fb5))) (q (q (w 0x19c17487910542 0x1e1e0f281e90106 0x1ea23cac20f19b1 0x278c47b4797817a) (w 0x1d6c4818035124a 0xd60b185711062 0x1e6e0038413111d 0x1e764688cf51195)) (q (w 0xd44188ccd1059 0x1c6c3cc873f0f3a 0xbec3cd85190af6 0xbe417b8987052e) (w 0x5240f481ed1a72 0x67401381dd017a 0x111c49b4035967e 0x1e7e64589e28e7f)))) (q (q (q (w 0x1e861ef8aef1192 0x14b40ae851109e9 0x343466f843d0a5e 0xbec3d0415d8706) (w 0x1c6c0b183b705ea 0x5742b8875b0a32 0x7b401c802b0f36 0x52469c80bd03d2)) (q (w 0xd459f819d0012 0x15b43678440887b 0x249447e882711e2 0xdec119843d1212) (w 0x54004879b02ba 0x7a40f681631a72 0xe412c80bd0292 0x14643b280350056))) (q (q (w 0x147c4df85710eb6 0x2cfc0ce802703ba 0x25740708dce8057 0x2b7c5a38dbb1112) (w 0xd401c826b0056 0x2cfc0ce80071576 0xefc05e814903d2 0xd628c87928057)) (q (w 0x306a070c0c309b9 0x81c418415d8406 0x22443e382fb167a 0x2c7c69d8a7914ea) (w 0xac0ca8ce3077e 0xac11d82078332 0x306c1c780788057 0x1d1203cc20703d6))))) (q (q (q (q (w 0x33f43e48567087e 0x1e409c87db1196 0x20c54781ed077e 0xac0a381eb0162) (w 0x81c3ea83b90006 0x8cc03c88c88467 0x2a3c0f68a07077e 0x1e60158147040e)) (q (w 0x234c60d838f1249 0x2a3c0f683bf00f2 0xe3c04540798056 0x2a3c0f6808b9836) (w 0x81c015814703d6 0xefc03c82b511a6 0xe3460d4079804e 0x22c09c88ca8467))) (q (q (w 0x2a3c0f68a4b0117 0x51c50381eb004e 0x1e42f382070056 0x13cc0454079877e) (w 0x7b41df802700f2 0xac0a381eb151e 0x81c52c81dd040e 0xc8418d800e8057)) (q (w 0x2dc15b887480f3 0x16ac5fd408b800e 0x2f2c2f740b78af6 0x4e62bd87990e1a) (w 0x81e45f85ad1179 0x21144238a2516d5 0x1a741a18b688477 0x17445a9426b85ae)))) (q (q (q (w 0x22f46498898887b 0x131460844dd917e 0x1c362b384ea8a23 0x32e2175c20f05d5) (w 0x226a3a2c89b0692 0x2ccc275479b9926 0x1e8e3d28c1e8f43 0x1e6e468879b11a5)) (q (w 0x1ea64608ca91169 0xe343e0c34909f5 0x1f0e46a88091156 0x32fa3e3c3490e79) (w 0x283c56e47c99706 0x19c0dc841513d6 0xce29681e90066 0x8340dc8a7d0fad))) (w 0x7cb95ba 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252017190694215691),(1,14161445043),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,279804675381591002585202180125),(19,114),(20,113809184702497),(21,12550791327),(22,534853572365972554773314044048),(24,8633913962000344662043),(25,4482947375980196756960860920004662),(26,369),(27,7637816833862215655488),(29,1425454),(30,3187019),(31,3394610777814538207258),(33,16926990841650492131713038),(34,55616823422433217888854151),(37,788217906391654539),(38,113812742193227),(39,96218677321870),(40,986399379740115086),(48,4219246330294658346999938901188744),(57,936862535705043083),(58,66196436950010233708871694),(60,8412526042863006523531),(61,66196436616743308373516302),(67,1058466322848276615),(68,3959767066),(69,129204361617547),(72,199018853261347),(87,9003096604688376357040),(91,517973337956999210),(98,12885426223),(99,355810211233259546),(103,932351236409311377),(105,8670834489342546149407),(106,71032804635591001771557038),(107,8892267506061763010702),(109,106393515609144219029667872),(110,5903674258397220945966),(111,986384536400289931),(112,63173901247262591288475791),(119,869290946692620441),(120,16617236399593237087901235419493253126),(126,111838108835827811588194388),(129,16174940365),(130,1058466322848080019),(132,123314123359377918959812633),(136,3416427),(138,7084252335878412132379),(142,16175038669),(145,1085481323139809415),(146,55617118610871343442477204),(151,1012654900665982928595003260938),(156,8043298389475321307178),(157,14462490561363849658374),(170,50033148305437),(171,932347938948333688),(174,35737886236697),(178,123615100178952994481725446),(192,1825580289944514897476308764278790),(193,475417337985142373782020735040),(199,7084391984306607669281),(201,96218677035023),(210,564566551271195428713596698780),(216,72846451628441024945823924),(218,1053944579265749130),(219,3166841946426044148030950625025317933238427674),(220,716158662817660982),(221,105563317084184),(223,66800826086393288456257672),(226,8634058125027579355278),(234,1288047087694594070),(235,1288047087694594062),(236,1288047087694561294),(237,8080606254972510920768),(238,11745353782),(240,100953386305342292135370766),(247,842269348995481720),(250,62129386946608),(251,2398324455051618361358),(253,108207716157422347206836288),(259,8633913959253377761318),(262,48383813427217),(275,1026941125456412811),(278,80273610948643),(281,35737819152409),(282,16617155269953007911884985071055224838),(283,8412526042313250930856),(284,94018043199622),(285,896339316432751875460639875102),(286,124804368777350),(287,1058466323049865370),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(292,99515601338502),(294,7505387883296789250697935456788507),(296,409868250168680467),(299,194620672491619),(301,156548001685547136136507382776407676731426),(308,10846928735012546469894),(309,517972784979550255),(310,932333094467477639),(311,11275657350),(314,1612345298024603689),(315,4464621020978478514208),(319,1085496716370075823),(320,1058448728514699406),(322,130306826264723),(323,788217356300238993),(325,1058448728514576504),(326,132506923434153),(328,481935193277063238),(329,15637733510),(330,990912328639144083),(339,10994520702001000833034),(340,52174531574135881825906638357912756270),(341,10994736881380184383498),(343,68915892971990466314748043),(344,1058442681200779432),(348,129205166923915),(349,837765199746654346),(350,1053937981860438154),(351,1053944578930204810),(352,86871619870750),(355,10201079865),(357,1026919682966642856),(359,702645114484563992),(361,515044717463179285298995609736),(362,14832787611),(363,432),(364,14315123812294747291714),(368,3288653839),(369,11142342363015744405542),(373,10201079841),(375,927820691699654671),(376,788223404620783751),(383,66499000275189672045895722),(385,105562780409872),(391,1441187618644811805),(394,2271877479334687806636249575604240),(406,311),(412,1581235),(414,30239925518358),(418,1441187618644951072),(419,720663361889640587),(423,11289668611578937106450),(424,11289920815357093109778),(426,12483723443),(427,1585329197415661585),(431,87421308289048),(433,1080959577744744497),(434,15532680958410100195348),(438,7969808679346279465096),(440,66499000725603519040667782),(441,59822521210098784730594229708680224808),(456,175926222979120),(457,11437526291494759424041),(459,1441187618443493401),(466,1080969473349263407),(467,292764765259038737),(471,1414193508872790042),(477,106113476460577),(478,193519952724000),(480,193520221224992),(493,247615513354708236595070492701),(494,1693419987324829752),(495,175926222979104),(496,175926222913568),(497,1693419988130267224),(498,1693419988130267192),(506,14794739153262386675778),(516,1468216364308684806),(517,500915750973232424705161973518060919259202),(518,8892389103253379735723),(519,132502963167313),(524,1657386792527724592),(536,1085496718115152076),(537,132506923376816),(538,8043712767375585828999),(539,1657386792527921232),(540,564567458592767445992035500180),(541,869295894964723857),(542,108203325485551235583762470),(544,57491443542417847953778846112267059206),(545,1058466873409265803),(546,6862832853051513225232),(548,1657386792527921200),(551,12175256455500821782538),(552,12175328513094859710474),(553,12175328519691929477130),(555,1058470170803470504),(556,87421308977272),(557,129207784661197),(563,990912328639283339),(564,193520221225040),(569,1630361895557537869),(572,1058460275534078091),(575,1058448728716075162),(577,113813212414094),(578,1657386792259289136),(579,8892384605701536342214),(584,130306826453197),(591,555396320233986056471557229193251877568522),(592,1504246261309063182),(593,1504246261309030414),(594,19109822912281631034617071769791774734),(608,17594266599438),(613,117581687070618017579352148),(616,8892389114799460065487),(619,8892389113699881058449),(620,131955691233486),(621,7600923336362504347690),(622,108207494769468566795665455),(623,8412661165696778182803),(625,72542633438214780902301729),(626,13872496542212319518776),(628,1522266157712302098),(629,6174736416),(632,1585317649993375761),(636,105563720450081),(637,30790016974870),(641,8892118861434395500689),(642,299615948062349129858532524064),(643,3394610785512663023642),(645,527418073891008798754985894024),(646,1080950779504238625),(648,2292159898610926715681485860773922),(650,765690008891220007),(651,886401642377635721902182293551),(652,413),(654,86446239720617418101612566),(655,420),(656,13577884607719284408368),(657,102810579066934),(659,1085497268139204777),(665,15052993573043099418649),(669,297135835857880420980431011864),(672,119310770569368),(678,1558296054712647754),(679,12765561280206010277919),(680,1558296054712582170),(681,1558295504352788506),(682,1062978718568669323),(683,810742502202261534),(689,416),(695,132506923253934),(696,428),(701,424),(703,1085473625417654417),(708,2454456318477390853811404921888797),(709,1504245711217238030),(710,4362534943),(711,981870490338172944),(712,409860003831472142),(713,355801964828901393),(715,87421308575798),(716,113652751966364216383438932),(718,13208413748962376736809),(719,32438948806682),(720,17594266632214),(721,3408064),(722,5906235424),(723,1080977173152145472),(726,517972787932479526),(727,1058459725644046478),(733,16175112400),(735,1080992568194965684),(749,63779392733266),(750,13318999609771288756258),(751,102815746965650),(752,13282196226605859799080),(753,119860794843279),(754,132506990543048),(756,5903674262249538723979),(757,6174670880),(762,130305752514731),(770,11585348008035242688527),(771,1630361895557636173),(772,1639371844329504812),(774,3959832602),(775,132506923163821),(777,15839494325),(778,58827831918639),(779,50033148035101),(780,517972787932512298),(782,1080994218401956027),(787,86865780932638),(788,463901001410535438),(789,355810211233259542),(790,50032946708506),(791,132506923581610),(792,11806208971389213605905),(803,63779392602162),(809,1675403390463148084),(810,1675405039931916340),(811,8892357563211104788655),(812,12987435652987310800928),(816,13873032509602518220856),(818,63225878470682),(819,66527433523256),(820,544999332492271641),(821,8855364982675931365464),(824,1080966170586767418),(825,409860003831472150),(826,463901001343385614),(827,50583642456090),(828,66524816015392),(829,8855148785699662454826),(830,1441214007527989280),(831,864774695634223126),(832,14351864145614343323654),(833,1585317101915709472),(834,14499438098204019736582),(835,1693419988129865753),(836,14647012050793696149510),(837,238048629882912),(838,3416435),(839,14942159955973048975366),(840,15089733908562725388294),(841,15089887040847405711394),(842,3449191),(843,36574175471417386913234969),(844,936862535503962271),(845,3514655),(846,3547451),(847,132506722107441),(848,1058460275534569670),(849,35737886392352),(850,3186959),(852,1582191371073917348503010435743750),(853,1085492868750647503),(854,1053944575104409658),(857,11142887365091176865806),(858,132505044336841),(859,3318039),(861,2892057),(862,3514649),(863,3547417),(864,932341891634348167),(865,716158662482206859),(866,3514653),(867,3383583),(868,517946396431958042),(869,2547999),(870,932333094467510411),(871,1585333594590093344),(872,14499591230488700059682),(873,932333094467485841),(874,14794739135668052885538),(875,15385107005820423782420),(876,14499591248083033849922),(877,788217906391629963),(879,3186987),(880,454634856505781752285016908601761049657410),(881,1026926829188128915),(882,14905446625006609326090),(883,3350827),(884,145657469730894100293893100078064612884498),(885,8412710712440176369806),(886,1053947873639292992),(887,4464621008333423632416),(888,3547439),(890,105563720646689),(891,3186995),(893,282270278373146871828672757766),(894,1585333595462557769),(895,123615100291544634567647238),(896,132498466873425),(898,117269494144196338226946082),(899,1441231049958219808),(901,3547447),(902,14831779872),(903,932356186829086879),(904,36574175408367542557081632),(905,58830449360938),(907,684627416971264024),(908,80273610948709),(910,3088705),(911,106115020226720),(913,3547457),(914,3219787),(915,56221507693169416856551482),(916,14647165200672710262850),(917,120960977158219),(918,3318109),(919,14942313105852063088706),(920,15052993570294320398402),(921,711649014735487006),(923,11142315338119445266446),(924,80273610948710),(926,481917599077490714),(927,7343088965789655503642497999257626),(930,8633940981403917746235),(931,3481935),(932,3514703),(933,8412526041763293757582),(934,122407096840658888262115334),(935,1585329197147226129),(938,1085492868750647441),(939,3383643),(940,58827831894042),(941,3514715),(942,247616118703174372530829410332),(943,1080944184179867760),(945,702641815480746012),(947,1085463728806281351),(948,3514721),(949,80273610948728),(951,747764146627700804244639965211),(953,50582836731921),(954,932333094467453067),(955,1639371844329545772),(956,8634062628074900676755),(957,33853944681719847509622818),(958,122105197422654854925770786),(960,1058466322915647686),(961,783705503623798799),(962,120410617782426),(963,50183103385289886206684203268931182630),(967,1058459725644292241),(968,1053922586415644778),(970,105562780213273),(971,8043649713131773747335),(972,3481963),(973,108207494796490164559937583),(974,896334482500707629042877595690),(975,7018253522754801600073995938955290),(976,8043618171435868438560),(977,120906233092572646318964786),(980,8855364999164310536224),(981,132505983885488),(983,8633913992245169840270),(984,2454431560583041301546289728946210),(986,136128400686889749762659555718424179056646),(987,8633918497494601515146),(988,1085496717980852429),(989,114363102224523),(990,62128581705807),(991,3416411),(992,517946396499173398),(993,72542633411212427745779734),(994,1085492868415070408),(995,4243233054552609906714),(996,48362899556349870024474678),(997,36724345446552155745390267983154561049),(1002,102816485294234),(1008,981890281547448353),(1025,6641602578040793268257),(1033,1099010266179010764),(1034,28723126303),(1039,981890282352754721),(1048,544971292731113504),(1063,98967590600758),(1064,792729753027223687),(1066,8634067138824709456076),(1068,106113543676051),(1070,72846451628415734097707150),(1072,7505387856700126030729720984199195),(1073,1020135437826175646525613670425),(1075,12550651937),(1076,125903880405126),(1078,981886983818403975),(1082,96218677100678),(1084,125359158403281),(1087,716150963417260086),(1088,120960977551507),(1089,8633913992795529773222),(1091,1085463728604979342),(1093,542281213413427157804422217866),(1094,8634058125027579117706),(1096,842260551895662646),(1097,93700606240982004757176370),(1099,8670987648019868237962),(1127,1630431714076123171),(1155,98967590600806),(1175,1504246261309063238),(1176,1504264403250921542),(1177,196819561537571),(1178,247605539200129040543652315146),(1180,11142342353119804121105),(1183,10201383001),(1184,8412701701392563781774),(1185,131951596798041),(1186,10551947470165694996502),(1187,86446239720618523519098902),(1188,8892389113697733558444),(1189,5973131289),(1191,114363102093451),(1192,125358889861273),(1194,113808983597127),(1195,10551803340134145040406),(1196,62871263855890825760309384),(1197,1585315452715278367),(1199,544999334170386520),(1201,11806461178465904492561),(1203,1080977170467880992),(1205,3383611),(1206,131951059845201),(1207,1080950781651853342),(1208,87421711753363),(1209,594245071879327059109264850984),(1210,3481959),(1212,13355924648406880313355),(1213,1058466873409683663),(1216,1026937277300465809),(1217,11745468558),(1218,3547423),(1220,11142297321521979711530),(1221,11806425149669892284448),(1222,1080983767806247005),(1226,1585329197147168785),(1227,29922832695026112912244742),(1228,10551947473466041819150),(1229,1414193508872806426),(1230,11142315338119512449038),(1231,1058442131310518414),(1232,124523824041323385426673696),(1233,11437526296992653131814),(1234,1288059732078305294),(1235,2170465435547780508135207559380998),(1236,2629947),(1237,132506923630800),(1238,132506923581642),(1239,10536615994),(1240,87971601784974),(1241,87971601793177),(1242,932341891634348177),(1243,932341340871843994),(1244,869296444452053046),(1245,96218006151303),(1246,86871955210270),(1247,3449143),(1248,105565598990393),(1249,932341341542932614),(1250,10551947455322220896270),(1251,3416379),(1253,8043483057952845250653),(1254,864771402066083904),(1255,837749804301860922),(1256,6862904954082770862138),(1257,111830102944390724457275474),(1258,120410416455834),(1260,869291496448458905),(1261,3481903),(1262,106113543651481),(1263,1657386792527921231),(1264,106114214731921),(1265,12765628834750780792858),(1266,869295894494912657),(1267,3383607),(1268,1876188),(1269,80273610948662),(1270,87421510402081),(1272,125359158419656),(1273,8412701699742960402574),(1274,932341891634380959),(1275,14315123807345938333762),(1276,842261101920067731),(1277,986391133402873998),(1279,96218677100583),(1280,842260551895662682),(1281,86871888756769),(1283,932341340804694166),(1285,114363102011527),(1287,120407261962387),(1288,114363102470286),(1292,14698586266),(1294,13208413754460270542886),(1295,1026941125658214554),(1296,927821796849270862),(1297,114363102478471),(1298,8633787858466026315806),(1299,4219246330294658346999938901196938),(1300,106114684551225),(1303,132506990280872),(1304,837756402579324955),(1308,132506990272685),(1309,13208413754460270772294),(1311,118760544583763),(1312,3449203),(1313,132502963200105),(1314,98416425255046),(1315,986375740105891990),(1316,102815008792729),(1317,8634062630277010899082),(1319,1058466323519676623),(1320,134156593750236),(1321,94904624852840169098043423),(1322,12765561280205473407007),(1323,119852807610407),(1324,102816082509963),(1325,73752592536779443454320793),(1327,8707921672962785788108),(1328,13356040359),(1330,113813010628743),(1332,10551893412126692425745),(1333,8670987639222433071242),(1334,65289669010057027776749704),(1335,13577348635934461386769),(1337,262473514573395310948597170186),(1338,788210208669253766),(1339,106113543643278),(1341,8892389113699881304268),(1342,87971601719431),(1343,112443752355270242096283730),(1344,114363102257291),(1345,1085496717980680366),(1347,16174678189),(1349,1053947873034969143),(1351,102815075917971),(1352,8634058125026035843231),(1353,87421308977176),(1354,8633913992245169733770),(1355,2007252),(1356,83567246254135),(1357,132506923532500),(1358,15839494356),(1359,123616834470152191827386402),(1360,8892389113700082729166),(1361,901329760518984575619112189995),(1362,986376289995858059),(1363,990912328639144095),(1366,5387070839942736633895),(1367,132506990485703),(1369,1026941125658230984),(1370,125359158263965),(1371,87421510336535),(1372,13208332681418425950255),(1373,227),(1374,932333094467453063),(1376,129207784136843),(1377,129207784259693),(1378,1058466322848465038),(1379,8892393606303452627088),(1380,71032730812578761746538665),(1381,227053110968362),(1383,2089335797133173826439968242941962),(1384,8855274904080005603375),(1385,30226244894692669781499910),(1386,105563719933982),(1388,11437499272096421175334),(1389,94907133839717774592892954),(1392,1585329197416046624),(1393,15839494361),(1396,13651108582383788974135),(1397,6862972516324592582815),(1398,175929981149209),(1400,120410080518298),(1401,120410080534685),(1402,1085496717980950733),(1403,129207784546474),(1405,932325396946477086),(1406,7600896314770914394139),(1407,8855274911783164182555),(1408,1085496717980590253),(1409,62871226962395530910769183),(1410,1504264403250921486),(1412,163425616307353245215308726278),(1416,837768498281513018),(1417,788217906391597191),(1418,788217906391621767),(1419,986376289995923603),(1420,864790096045736000),(1422,842260551761551502),(1423,7084391984856363483200),(1424,101716571013289),(1425,87421443252359),(1426,12322906976431257542670),(1428,8043618172539943247899),(1429,131955220938833),(1430,85772108242972),(1431,119856968712281),(1432,1080950782189240350),(1433,981886983817895994),(1434,132506923630768),(1435,833262699832230047),(1437,87971601817747),(1441,128650578780214),(1442,435806883542358030672054009992),(1443,71032730812578761746538634),(1444,752189109372567687),(1445,1612398074985766950),(1446,6457072074813548388382),(1447,96768768532615),(1448,837756402579759239),(1449,13208386729564038815782),(1450,1053944579802652841),(1451,13577348635934797389872),(1452,8892141388778314014750),(1453,65289410557456870878118033),(1454,65289410719586457463455889),(1455,132506923532469),(1457,1896078671618916402),(1460,1414189110826254383),(1461,13355929156955920621615),(1462,1058466322915647630),(1463,35737819283481),(1465,96768768434215),(1466,128104850071694),(1467,1085473625149415478),(1468,131955220422710),(1469,869293696008462390),(1470,65288783476248604570755208),(1471,927828388281180175),(1473,716156463526002742),(1474,8670996655768945770638),(1475,64473683330876377718920003313610309666),(1477,96768767614991),(1478,132506923434160),(1480,132505984000176),(1481,864776894657339417),(1482,936862535235526801),(1484,2028374673607142817089751238328326),(1485,1085481323139948679),(1486,70729023424475179238113414),(1487,1058466322848489614),(1489,96768768688296),(1490,8412584591307564245134),(1491,98967590600824),(1492,8043645190834743615543),(1493,13355924648408021327914),(1494,869296994207989818),(1496,12765628834200219279389),(1498,124806650757288),(1500,1085463728873414798),(1501,8080516174183870578843),(1502,11437499272096421175318),(1504,1053941280395296874),(1505,1026919682631098536),(1506,113254932537383),(1507,981886976972283931),(1508,86446239720617418101612558),(1511,1053944571010342955),(1512,66526628151328),(1513,5756041755717075517473),(1514,85772108693537),(1515,66526359715872),(1516,70729023428980979902242951),(1517,70730204092622452745166912),(1518,72846451628441025751138484),(1519,810742502202146832),(1520,8053448743),(1521,1085495067438227601),(1522,1585329197147611168),(1523,94018513068170),(1525,132506923212893),(1527,1085496716772778129),(1529,1058470171944280203),(1531,8670956117324985655441),(1532,788217906391629969),(1535,1058466873409659027),(1536,36573695793020527335497734),(1537,87421711687819),(1538,1058466322915647623),(1540,7261360160768999016160686343028808),(1541,108202698242201285848326219),(1543,117570471175457090184601610),(1545,4362469408),(1547,128104917229738),(1549,4362534944),(1550,1558295504352665629),(1551,112443752355270242096021554),(1555,132506923532405),(1558,1085469777194246313),(1559,869291496448450713),(1560,13872496542763753201720),(1563,6288294709540321106910483858055195),(1564,13577884622017230749743),(1566,122406174417886809864421391),(1567,91277847448039477437923375),(1572,85766269509660),(1573,7084391984856363483169),(1576,9135121246392914320891094153031535434934031302662),(1577,15772237994),(1579,5756041752418271633441),(1580,508942495779250208),(1581,62126769430560),(1583,1085481872895901865),(1584,1062978719373934731),(1586,2271899778879121177442568313651206),(1587,15052993575241854238749),(1588,409868251980709917),(1589,15369371760),(1591,62871780292669494613074056),(1592,105563586428961),(1593,8154420235271450837128),(1594,5903674260600472608903),(1595,113262583201849),(1596,810742502201499705),(1597,810742502202245148),(1598,4362469405),(1599,1080962878159519856),(1600,927847086824210465),(1601,7674566190327541407759),(1602,122407096840672632358789126),(1604,105563720744993),(1605,981890282352779328),(1606,109412029908202684592807978),(1607,981868287690530839),(1608,837755296490463263),(1609,108203104088588605979025455),(1610,11437733490063571353655),(1612,7600896314764337471503),(1614,129207985717422),(1617,864785697730699328),(1618,86871888822305),(1619,113259898937422),(1620,62128313196576),(1621,102264782659642),(1625,1080949682677350433),(1626,544997684231733304),(1627,1053962173398212751),(1628,1053947873706115122),(1629,8670987639219748421766),(1630,1080949682140225564),(1632,1000289707918863523600560095266),(1633,981870487519322139),(1634,1085496718115168473),(1635,1414162721943052317),(1636,172634801659954),(1637,869295894897696928),(1639,34156102417216048789192733),(1640,8633913992243559088167),(1641,981871590654828571),(1642,1585329197147217937),(1643,105563720712225),(1645,864793393237540897),(1646,842260551761551505),(1647,788217356233130129),(1648,8412701702492075384986),(1650,105563317993505),(1652,8412422446875558420617),(1653,68915413320603656676008073),(1654,927847086958428193),(1655,120410617389210),(1656,105563720302625),(1657,7084261373319203307553),(1659,125906967576609),(1660,1058456975590146186),(1661,7637740263871517638790),(1662,120960977428627),(1664,96217938993297),(1665,8855279415932480438384),(1667,8670987616130876784779),(1668,113810125045895),(1670,12886147129),(1671,1053947876525031457),(1672,981890282486972449),(1673,927847086018904097),(1674,1053921484755968033),(1675,70728027219216661935603818),(1676,837765199679455391),(1677,79171682836513),(1678,1080983771161509969),(1679,869290946692645017),(1680,8412584594056007590023),(1681,7969714102104837218440),(1682,1080977170870444062),(1689,79167991635984),(1690,66194592298163197122363531),(1691,100954161428869262558674958),(1693,842269349062525062),(1694,10551893430268634284049),(1695,131948911910951),(1697,86865781112865),(1699,93469629595694),(1700,10551893412126692392977),(1703,10551803340134145040398),(1717,65289742819552418518474886),(1719,869282149592932502),(1721,1058448728514478214),(1722,864778549764112448),(1723,864741160529420315),(1725,1053908291220725859),(1726,132503030800430),(1727,12765664862996902658067),(1728,1414190210337841178),(1730,1012665177679242374300435759121),(1731,10551749296938616569873),(1735,199018785882147),(1736,1085497266461343889),(1738,3506368),(1739,65287897906425678936473735),(1741,66496823744058005826723980),(1745,1558295503815794717),(1746,104576326593708772664172570),(1747,1085496717980688559),(1748,936862535235395729),(1749,8296213649545309759541139105619982),(1751,5903674260600472551478),(1752,12175256457150223441930),(1756,128655344099466),(1757,1062978719843836079),(1759,50581159018521),(1760,16175161514),(1764,869295894897623185),(1765,932341340871843987),(1766,70730204160208885702017159),(1768,16175030477),(1769,986402131606364295),(1771,8080619765770252140577),(1772,8634067138824441004115),(1773,70730240842023453326450794),(1774,8043708259925788049435),(1777,131954281152569),(1779,1080977168320364576),(1781,68916298710278198766231688),(1782,7748434236364347834515)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62440b820509d5 0x159c29f87f90f96 0x22944f847cb8a5e 0x1f5c5f788a88fa7) (w 0x82445589e31136 0x13ac3de875b0416 0x159c44f81630ae2 0x228445288790a5e)) (q (w 0x11023f5c8170fa6 0x15c43ad87690dfa 0x1fac0dc8015115e 0x214c45187d31142) (w 0xcc2b3889f02c6 0x227c01987cb05aa 0x7cc275403385aa 0xfa216ac817106a))) (q (q (w 0x226c3eb833702a6 0x82c10488ab0ff2 0x14bc27587bd040a 0xb5440b889f0066) (w 0x1baa019c5670a5e 0x18f44af415383be 0x228445586771476 0x10ac20089f10f8a)) (q (w 0x14bc2b388a50806 0x147c34a88af0a26 0x10fc25641df914e 0x27ac0cb88a10aa2) (w 0x159c3ba84b3017e 0x229443c815302c6 0x58c16a803303be 0x15c43ad85670a5e)))) (q (q (q (w 0x20d44d987f88067 0xcc27581f3040a 0xce40b852f0ace 0x226a0a9c52f0e19) (w 0x205c0a9820b077e 0x374c67e89ea82a7 0x227c25b88a11502 0x13ac65485a50ada)) (q (w 0x254408e88ab0a5e 0x20d40f88153114a 0xefc44d88170056 0x77c163867883bf) (w 0x22bc1df889b03e2 0x77e0158835102e 0x22944a88d0d0cf1 0x22aa163c89b115e))) (q (q (w 0x82c163811d18b6 0x77c01d83bf1136 0x22aa0a9c81702a6 0x15cc45085111ba2) (w 0x13ac2d283990ada 0x228c4578c1b18fa 0x82c297889d10a6 0x82c60d41df902e)) (q (w 0xf6445289511a1a 0x15020efc1df102e 0x1ec460542d587ee 0xa9414e864f1b62) (w 0x2d0c05b80fd0bda 0x290434a8853114e 0x1d442bd87990a3e 0x228c4fb803d07ea))))) (q (q (q (q (w 0x22aa01ec5e7113a 0x169207ec89f1952 0x110620b852f007a 0x22a4218878101f9) (w 0x12dc452842b0882 0x10ae450852f0b4a 0x2294527843101f9 0x2d0c2f644418a5e)) (q (w 0x2acc21f84411152 0xb54215840109da 0x15cc4508ae30bfe 0x1e642b3856d0aea) (w 0x2294457857b09d6 0x52c0a988990a5e 0xf02215c817040a 0x14bc2b3803303da))) (q (q (w 0x22aa019c5190eca 0x29dc4dc887f0afe 0x82441a87d7079e 0x11061e0846903e6) (w 0x1f5c20c82fb0875 0x7cc104859b106a 0x1694262803c88d3 0x186c45489b908d2)) (q (w 0x22ac57185ff0c22 0x15b42b988a11ba2 0x1d943c980330882 0x254423888af0a32) (w 0x77c44d842b0ff2 0x14bc45281531132 0xf4444d4033902e 0xf820a9c033007b)))) (q (q (q (w 0x146438d88ab0c4a 0x10ae28883e083bf 0x10ac455810312a1 0xf8c68683990c9a) (w 0x227442988a307ba 0x1eb438d88af114a 0x14bc4ad84b707b2 0x20d40ff85190eca)) (q (w 0x77c34f83e08207 0x256c25b81030b9e 0x1c6c3b2815303fe 0x40e41a852f0a32) (w 0x205a0a9c205102d 0x81444d81df87a2 0x2dea215c7f9041e 0xf3c4dc843b0796))) (q (q (w 0x110410487d68883 0x226c0f988350856 0x84401e44698416 0x27aa238c469102e) (w 0x14462f48b5b0232 0x2ad42888c031705 0x7045ad4511914a 0x2ad42888c750282)) (q (w 0x2ac0df41c1914a 0x1dc5c141bf98ea 0x36ba288c1e301ca 0x6fc0dc8511014a) (w 0x2ad402481c110f2 0x350c01e41bf914a 0x11c43eb81bf007b 0x7b42158469102e)))))) (q (q (q (q (q (w 0x6e46cd89ea837f 0x79c06c80a50156 0x36459181b881b3 0x3940e1851081b3) (w 0x2ac3e440d981b2 0x213a06cc0d9014a 0x36402383d507a6 0x6fc0f6803d01b3)) (q (w 0x226c2208834807b 0xf440b820b03e6 0xf40a987f8807b 0xf44107889a82a7) (w 0xf60a9803d0ff2 0xf601e84710fad 0x54e05280ab13d5 0x18ea0dfc36b0745))) (q (q (w 0x2ccc2f541c18bfe 0x10ae01883ac8387 0x2a1a220c9750af5 0x6140f242d185a2) (w 0x22c41058818830b 0x11c658a803a88d3 0x18a2288c5670bd5 0x12dc2f54541811a)) (q (w 0x1dfc1b98c1e8aff 0xe2c36a86930f4a 0x2e8a1b9cc1b070a 0x19922cdc24b055a) (w 0x45446545e99986 0xf9438e83de822b 0x5ac063461b871e 0x101c4d341f183e2)))) (q (q (q (w 0xdec2d6833f0696 0x20ec1318bab0b3a 0x21145128ad5109a 0x1a5416b870b1082) (w 0x18962bd87990a3e 0x173c17d86391051 0x324c1318629087a 0x2c94412882d096e)) (q (w 0x1a54312809f03e2 0x18962bd87470a3e 0x189441381f1108d 0x7b43be88308c4b) (w 0x27404b81e90d1e 0x57400040978106 0x1c1435b86df0556 0x18a433a82fd0efa))) (q (q (w 0xcfc1a58129012e 0x98c4d1837f15b2 0x242447089251232 0x616b870b1516) (w 0x269c1c583010721 0x269a04ec33f0696 0x19241c2838b09ce 0xfac203809d06f6)) (q (w 0x98c5d585cd0b66 0x1c2c39185ab1926 0x147c520869505ae 0x224a0aec57b0f32) (w 0xc1c2ff84b70c6e 0xb9409c8b2505f6 0x1d1c37889a7012e 0x9841c985430af6))))) (q (q (q (q (w 0x4a416b870b06f6 0x35fa04bc38f09f6 0x6cc4f1413982da 0x193c1b28c1b0356) (w 0x4e41c7851f012e 0x25e2b187bf088e 0x540cc81950e71 0x237c14b809d0772)) (q (w 0x306a00ac33b120a 0x2eac320854d035a 0x25c45e80150e7e 0x241448f85e9071e) (w 0x4223815d11be 0x150c1ec81f10c4a 0x1efc16b87230352 0x15ec3cc88cf0ac6))) (q (q (w 0x22842c888348003 0x1f407640159132 0xcd462f4097865e 0x1241e980970022) (w 0x33dc66b8ab50eaa 0x2762c181ed0dea 0x10e41cf83a10021 0x2761e8809c8273)) (q (w 0x5b642181f31045 0x1d54200804912b1 0x46c09c41ab866e 0x3404081ab027e) (w 0x4e619b87aa8237 0x4e40b6811b1949 0x322416881ed1406 0x1040b0409d813a)))) (q (q (q (w 0xe84007411b9a42 0xf2c67541ad873e 0x46c39981ad02c2 0x18208dc5130a36) (w 0x1d5420081ab0092 0x5b404e8ca50236 0x7b45018139066e 0xfa2030cc8905a2)) (q (w 0x7cc3b1411b835a 0x31cc0178b448367 0x2040d980410356 0xb440308ca50236) (w 0x280c0b683370272 0x18604e81ed1912 0x182040c1fd0025 0x14fc5ad411b87a2))) (q (q (w 0x72c03b8cf3005e 0x2740f68b0301d6 0x1bd466b804900c2 0x4e629f8cd6805f) (w 0x47c09c836b02c1 0x7fc01783351632 0x1bd466b8049012e 0x10043aa81ed00c2)) (q (w 0x16142c1811b0dea 0x4e4200402f80c2 0x25e03085830b0a 0x2bec5a68d970195) (w 0x3b407581cb00ee 0x2d641b58b7c8197 0x1d5402480970196 0x2740f686f519ae))))))) (q (q (q (q (q (q (w 0x160c2c2802f0802 0xbe03083d100c2 0x18401783d119ed 0x1861e8816c805f) (w 0x2cec6018a7d1399 0x335c0dd8795012f 0xf440dd820f03da 0x6ec1078b92813b)) (q (w 0x1832075c09d0197 0x79408dc34902c6 0x2a3c0a388190273 0x10ea0b0c20503da) (w 0x200c19880e3051e 0x2940f380630796 0x7b453e81610ec6 0x329410283cf007a))) (q (q (w 0x225a031c0eb013a 0x18c16740eb9576 0x82463d4063813a 0x19b414a409d97be) (w 0xf4401e82c682c3 0x364081416d8066 0xb540198585043e 0x47445540d982da)) (q (w 0x169406c87d70992 0xcc2c2803d0a5e 0x6444f5403382da 0x2dd43a540d9831a) (w 0x5b61b483548207 0x147a07ec03d01f9 0x315c4e641ab9482 0x4c10889cc8367)))) (q (q (q (w 0x2b240b08dba8027 0x72e63b8c1a82c3 0x273a0f8c38f07bd 0x210a0fec1970336) (w 0x2c8c4344209936e 0x18404e8b17154a 0x93c12a81ed1006 0x27a41e8858704a6)) (q (w 0xea030c3fd07fe 0x23b430a821d136e 0xd5c570890b17be 0x16ec14b890f0bf2) (w 0x5a425b83ad1086 0x17ac3b2869d02c6 0x95428c82d70cca 0x159c129824f0b72))) (q (q (w 0x16f41e8882313d2 0x9c452834900c2 0x82464e40619176 0x10fc14b803f02f6) (w 0x95422b85f914be 0x16f41fe824f0b72 0x23e445d89e90ace 0x113406886a8807f)) (q (w 0x29544cc801d01f2 0x304c2f589450a9e 0x12544db8cf70aae 0x93c58c88dd10ca) (w 0x158c3df82d7130a 0x72447c803f1216 0x16042b388bb038e 0x94c12a806107ae))))) (q (q (q (q (w 0x1f8a04ec2db13d2 0x79c5fc80830b16 0x23b42238a551086 0x1d1c2b187bf013a) (w 0x23e401f890b0af6 0x159c45d81c70392 0x95403083d70b02 0x31aa04ec9e904a6)) (q (w 0x20c4ce82fb060e 0x1d640bd884303ce 0xb5c378809d0076 0x160447c803f1216) (w 0x2c641eb81c70392 0x93c12a88bb00c2 0x306a01fc9e904a6 0xf1c411820b18f2))) (q (q (w 0x93c01f83bf1632 0x106201fc25304aa 0xd1a030c4c90626 0xc242a0409d8332) (w 0x1bd40548cf2838f 0x19403781ce8413 0x6460c88af080cb 0x1cca0e7c36307c1)) (q (w 0x34c41c40818102 0x20dc0fc87fa81a7 0x7b40328c888417 0x147c1a48b6280cb) (w 0x1e4439c89cf0b56 0x20e456a8c58843f 0x84c025424f9092 0x94e31388388097)))) (q (q (q (w 0x95601f83cd046d 0x6c63dc803f0361 0x2542130c03f0801 0xfc4f8428f807e) (w 0xb1e01f89408557 0x137a113c03f044d 0xfc00842d5807e 0x3e01f800e8023)) (q (w 0x10c2005c03f0015 0xfc43c4309807e 0xcd601f8ab4865f 0x2aca1a3c03f13e5) (w 0xfc50f4355807e 0xd9601f86aa86c7 0x2e9211bc03f046d 0xfc0d24369807e))) (q (q (w 0xe2e01f8bc2834b 0xaba1c8c03f19c1 0xfc42e42af807e 0xe7e01f87548727) (w 0xb2a1fec03f0e95 0xfc21c42cb807e 0x100601f898087ff 0x3482218c03f09a1)) (q (w 0xfc32b4439807e 0x134601f8b8488af 0x1b8a26fc03f17b9 0xfc06a44e7807e) (w 0x2be01f80ae81ab 0x1e2289c03f1989 0xfc6744079807e 0x153e01f8dea8a83)))))) (q (q (q (q (q (w 0x40a0d6c03f0359 0xd2430a403f807e 0x160e0b187588207 0x1c7c1f48b55046d) (w 0xbd44c182be8b0b 0x53c3da81508b0f 0xefc41b458b88f6 0x3bc1e482548b73)) (q (w 0x309c30d40ef864e 0x18d421985cf066a 0xfc457442558c16 0x6ae01381ab07de) (w 0x2aec0d58da71165 0x98c22085cc8357 0xfac0d583ef910a 0x239a0d5c8df07e2))) (q (q (w 0x1c042f645bb871e 0x1d1c3cc85c7125e 0xfac28f857b0d2a 0x238446f83f107da) (w 0x8441a245bd8356 0xbec16b87230b76 0x18cc26a87dd0c6a 0x147c34a85c70b9e)) (q (w 0x1e642f685ff07d6 0x6ac47083f10af6 0x16f446d83ed11be 0xd1419388c6868b) (w 0x17b42e785ff0c6a 0x15ec34a87990b8e 0xfc41f683eb0a3e 0xfbc46f81ab11c2)))) (q (q (q (w 0x6ae1f883eb11be 0xfac46f8a3b11cd 0xd521a2c44107e2 0xd1447143eb973e) (w 0x75a0d5c89d0356 0x4ba1a2c09502f2 0x1c4a095c1ab0256 0x28fa097c5e70dda)) (q (w 0xfb62e386490806 0xfbe0a480ab03d5 0xfc659a8b75145d 0x118425a8525058d) (w 0x158444081a2858f 0x98427683548347 0x260c3ea83fc86ab 0x282a140c2b50502))) (q (q (w 0x14e4275452589aa 0x92e12582b08b77 0xb2418383010ef5 0x16f610782328563) (w 0x306a101c20307bd 0x1c6c33e85e99bc6 0x16c607461b8a32 0x186a312c1ab018e)) (q (w 0x9d41be463387b2 0xb145848935026e 0x18fc2a587130bda 0x26fc2b181110b56) (w 0x5d40bc851f0d2a 0x106c1f1463d8356 0xb21f1c5d70b8e 0x2a845af402d89c2))))) (q (q (q (q (w 0xd1460782d88baf 0x1694275869b0976 0xa4225dc1ab0ae2 0x6ac2ca82d90836) (w 0x137e2eb84de8caf 0x7522ebc3230c71 0x2352336c37d0d96 0xcb444946778a1a)) (q (w 0x20a40f98848865b 0x1aae60d88d48d3f 0x22ac0cf811b1181 0x72411446b7804e) (w 0x2d40fb880907fe 0x22ac0278b210106 0x31fc503884911aa 0xa54080833b076a))) (q (q (w 0x291435b878506a6 0x5b419c8009001a 0x4060b683c5021a 0x18cc0f681e50a19) (w 0xce446a81010076 0x1adc004800d148a 0x31fc0b0832c8203 0x3455d8a4b078a)) (q (w 0x23520b0c6b71252 0xd4c19d8161077e 0x4060b6810d0202 0x58635b84f319dd) (w 0x9c01d81031155 0x1adc279823f1242 0x96419e416d9182 0x281c0618129152a)))) (q (q (q (w 0x1adc279823f001a 0x9c460834902da 0xa5c0c98d4e8393 0xd242b8859f0d36) (w 0x1a7c57f88291182 0x240e4884902c2 0x586455816d004e 0x7b46e58cef0d3d)) (q (w 0x5820b6c4f30d6e 0x5b460d4193877e 0x64c6f1819311aa 0x3408087b682db) (w 0x13cc11f816d02c2 0xa5c33d41618d6e 0x58447986b70772 0x32466e812682db))) (q (q (w 0x27ec1b7851b039a 0x2a9c0068009021e 0x1adc0b0816d028e 0x222c01d410f85b6) (w 0x1adc0b0800d021e 0x2482087c10109e6 0xe5449441278b56 0x202409884fb02db)) (q (w 0x64e45583491092 0x37b408c8aff0c19 0x1adc45583490326 0x404013810f1182) (w 0x35bc355410189e6 0x378c35b8101027a 0x40409e8d6f13da 0x250c10641938d6e)))))))) (q (q (q (q (q (q (q (w 0x202447982150fd2 0xe0c66584e68393 0x79409484fb0f86 0x64c0b086b70392) (w 0x43c46088ab0692 0x31fa0e6c101004e 0xfa418f83190796 0x4a427d87c30706)) (q (w 0xd240c986b703ca 0x9c08788c11156 0x5b440442298202 0x1d20b6c8ab0326) (w 0x2adc0418b2b09e6 0x23cc35b816d177a 0x147c4df88c102c2 0x4044558027021e))) (q (q (w 0x87409487c280eb 0x1adc1148075050e 0x64c013810f1182 0x2fe43f440758202) (w 0x20a403a81ed0402 0x202408086b7039a 0xe3435140758326 0x13ea0e6c8d5074a)) (q (w 0x240648ab702da 0x4040b086b7001a 0x43c46088ab0692 0x283a03ac075004e) (w 0x1d603a8101043a 0x80c41481c9141d 0x22ac03a88d5071a 0x146438d81931012)))) (q (q (q (w 0x78a03ac10102c2 0x73a080c2190166 0x79446a81ed0432 0x4f46b785190e36) (w 0x2cac4c685ea821f 0x337c0f281ed0426 0x4f403a810f140e 0x5b63328026821f)) (q (w 0x340c0b188ab1182 0xf02087c10f0012 0x2fe20c9c98d1966 0x21640c941c9842a) (w 0xe041c6814d11aa 0x202401d8d3f15b2 0x14643b28349021e 0x1d445582d70e16))) (q (q (w 0x21d414b86c8829b 0x53450380c302c6 0x2cea0a6c0091156 0x53401341cf83da) (w 0x3614084414d828e 0x23545b78631072e 0x7b410a82170fd2 0x21cc28c871b1676)) (q (w 0x23fc0878809121a 0x6ac0a688f300ea 0x250c33541099156 0x1d40a68109131a) (w 0x8cc46a4109821e 0x3400480c9043a 0x6540f5810f1012 0x2a3c0f6802b028e))))) (q (q (q (q (w 0x64a0a6c1091182 0x2cc0e688591286 0x202428c8765029a 0x6540f58075021e) (w 0x7b4015803b028e 0x22ac08488c1151e 0x111c5518baa80eb 0x43e0d589a68213)) (q (w 0x120a6c1ab0d11 0x6ac34740058356 0x8060d58690839b 0x1d72101c1ab0815) (w 0x6ac39442298356 0xa1e0d583f48467 0x27da14ac1ab0e5d 0x6ac398431f8356))) (q (q (w 0xce60d586d8865b 0x1a1219ec1ab0d01 0x6ac37043538356 0xfd60d5874c86df) (w 0x2c221ffc1ab0dfd 0x6ac567440b8356 0x14360d587b089cf 0x127a0b2c1ab02c9)) (q (w 0x6ac61e449f8356 0x19ae0d58c0e8a37 0x60233dc1ab18cd 0x6ac2c441818356) (w 0x1a060d586fa8b13 0x1412342c1ab1909 0x6ac00d45058356 0x14ce0d585328037)))) (q (q (q (w 0x3c2344c1ab18c9 0x6ac37440f18356 0x1a460d58c508d1f 0x14ea34fc1ab1b55) (w 0x6ac1ed453b8356 0x1aa60d586a887b7 0x12920dbc1ab036d 0x6ac12d44a58356)) (q (w 0xb660d582d884b7 0x162a11ac1ab0469 0x2ec3af41ab8356 0x162e0e88b288177) (w 0x1e5a0c7cc4b031d 0x2f6444146ab8056 0xf6e0f983da8d6f 0x222365c34d0e79))) (q (q (w 0x199444d46d982d2 0xd5c3eb46df9162 0x118c1a346e19156 0x1c1dd82088dc7) (w 0x1b8c05c80a9001a 0x159c2bf84ac8153 0xe4405484630ac2 0x2a6231856509da)) (q (w 0x1e0c3f387c70fb1 0x15c434d81d71b0e 0x19c11344638076 0x1d6441b40a98152) (w 0x2a45ff8cba844f 0x13b644080a9047a 0x13941a5833d063d 0xb1420544e586fa)))))) (q (q (q (q (q (w 0x111c5d585ed0aff 0x11062208b528dc7 0x1b5a225c44b12f1 0xe6432881130682) (w 0x1b741a983390da2 0x18245b5411384d2 0xe6432883e50b82 0xcf42738789063e)) (q (w 0x1e6430a875901f6 0xdd42d040fb8af6 0x15ac07842698c1a 0xf041de8423002e) (w 0x1af43b48151029e 0xdf433680550e12 0x10e09881f90086 0xef400b81790355))) (q (q (w 0x5440ea89a50782 0x7e435e869b0ed2 0x18fc28340178262 0xa1c1a881790ad6) (w 0x1abc35886f7067a 0x640798509022e 0x7e40a8814f084e 0x1394340401986ba)) (q (w 0x5e400f856b0842 0x7544d283c1077a 0x1ae435f86c70eda 0xf741bf835d0032) (w 0x5c3d987090d0e 0x14e40fc81310086 0x301423084ec802f 0x10e5a48cfa8033)))) (q (q (q (w 0x33ea078c33313b1 0x3ce366826d1b96 0x20da08bcb150305 0x1ea0c1c8b103fe) (w 0x96c05b407b897a 0x7e60b181d68357 0x268a199c2b718c1 0x26a40f8433995b6)) (q (w 0x1c544cd43419336 0x304c36281b686a3 0x205427585eb0b1a 0x11d42f5416b82d6) (w 0x15c43a484b90942 0xd3e1cb834e86eb 0xe5e69b8d1d0945 0xf76465817b1161))) (q (q (w 0x8420d833d05b1 0x5d42a4892f0942 0xd4c09d43e5868a 0x12ec298831e8277) (w 0x15c434d83450cd6 0xc6c18c86f48847 0x514020836c8637 0x11d6648883686db)) (q (w 0x4e2250c3d11949 0x20645de84b98252 0xe5416b870b077e 0x128401383d1105a) (w 0x81601e820503da 0x1286279818d047d 0x2f52272cdc90075 0x81610283d1059e))))) (q (q (q (q (w 0x155a167c3530e69 0x25220f9cc7b03e6 0x27840f944ed9576 0xf2c1e88205079e) (w 0x3c04041f38776 0x19944e740818016 0xe8409243bb877e 0x49607f8011185e)) (q (w 0x26c4033826d0775 0x112136c9dd02c6 0x32421c800b07a2 0x19c0a1812504da) (w 0xf3c022c9dd1362 0x8140f983cb007a 0x2f4a136c02703da 0xf3c58a812507a2))) (q (q (w 0x26c4033814304da 0x8140f983cb13ba 0x5b44e7426d83da 0x29f41df83cf024a) (w 0x50c01e83cb04da 0x58c0f689b100ce 0x19e10281f313ba 0x4960338d1b0189)) (q (w 0x7ce01e80830c52 0x314092815d1a29 0xb4415d8dc1004e 0x344c00381f3074a) (w 0xf403387e10076 0x19c6388a471492 0x52405f80ab162a 0xbec35940ab83da)))) (q (q (q (w 0x7b405581e8824b 0x29f467240ab8292 0x2ae055806703da 0x29b20aeca950075) (w 0x1f4130800b0822 0xa241d1400b80fe 0x1041b6815f01da 0x1bd40a2806703da)) (q (w 0x19c66b80ab00ce 0x19c66b407d8156 0x2a102c0ab03e7 0xdb40af81590242) (w 0x8140a286f50082 0x2ac03381ed00fa 0x2e05580671912 0xec67886290079))) (q (q (w 0x3b404180ad05f6 0x1bd4020807f01ca 0x19c0f6828f1912 0x19c66b800b0156) (w 0x19c37a400b8156 0x335a056c0ab00fb 0x2ac03380ad0082 0xec27180c48083)) (q (w 0x12dc1d1828910a2 0x4841cf815f06da 0x1040f6814502b2 0x2ac37a8c8919ae) (w 0x19ba020c00b00ce 0x104147848d065e 0x19c055800b19ae 0x335c020853d152e))))))) (q (q (q (q (q (q (w 0x375a005c0670156 0x19c64484f3031a 0x1040c88cf28083 0x2ae0338c890016) (w 0x38c144852902bd 0xa3c130800f0092 0x119c08f812107aa 0x1dc032806b08ba)) (q (w 0x7b40208cf30b02 0x1bd46448cd70016 0x291a007c0ab00ce 0x273410781bb1526) (w 0x7b4507800b00ce 0x50c69a4041801e 0x2a94672406583da 0x19c020806503da))) (q (q (w 0x2940d94041801e 0x32c638814303c6 0x283c00580670082 0x6ca020c00f03da) (w 0x283c020819b0312 0x2c03381ed001e 0x3140008826801f 0x19c40f8abb112e)) (q (w 0x1b243e382970076 0xf401d800f02c6 0x32040a18cdf08d2 0x19c0658c710166) (w 0x50c0f681e9004e 0x7a2000c0670196 0x40f2404183da 0x19c065814303da)))) (q (q (q (w 0x19620084b08003 0x50c00080a503d1 0x19c0f680cb18e2 0x50c1758d748003) (w 0x102035cc0300ce 0x9a020c06b0166 0x1e1a031c14300c6 0xb5c3788897155a)) (q (w 0x8e411e800f03da 0xbac66f803b0016 0x2c03381cf139a 0x18c3618041007a) (w 0x73c00940418002 0x7b40c280670016 0x1040338ce50286 0x11c0df40018002))) (q (q (w 0x1992009c15b02b2 0x366c27a404199a6 0x18e1fd848b091e 0x13d2035c5411a45) (w 0x1052031c0630216 0x2a72052c4290016 0xa3c246853d065e 0x2ae000806719ae)) (q (w 0x98c01d80a7110d 0x33c427c89a304b2 0x9c1a482d70e16 0x29e03386f5007a) (w 0xe3c29681290f81 0x9c26c84f909ea 0x33cc053803d001e 0x60c05280ab0016))))) (q (q (q (q (w 0x982053c00100ce 0x14b402484ef00c6 0x2ac053813f1a46 0x335c00781ed014a) (w 0x19c00086f51912 0xf7436f802680c7 0x18c052c839001e 0x292031c00100ce)) (q (w 0x4a052c0670002 0x192c19a8a5b0a52 0x2b5428c87ad1862 0x48437a81ed09f2) (w 0x19dc0ff8c8919ae 0xa3c052806719e2 0x133c26a84d30802 0x40338cd70dea))) (q (q (w 0x2d401d401380c6 0x17942fa8bb880c7 0x58c36440a5816a 0xa41b38ded014f) (w 0x984013815b09de 0xb2c679878f023e 0xa5c3dd8be7036a 0x7b417b82f90642)) (q (w 0x19c0c18c890016 0x4c000807d016a 0x29433b8a1d04b2 0x2d425884b30806) (w 0x4c03e851f0d2a 0x19c0008cf109f2 0x98c56c80268053 0x4640ad8383007a)))) (q (q (q (w 0x7b410480a5827e 0xb5c3858c890016 0x2ae01d806719e2 0x29601d81ed0149) (w 0x343c17d8c3f0079 0x33cc03b847901d2 0xa401d80ab014a 0x7b416b86f10e16)) (q (w 0x3224009807d0016 0x19c0008cf10306 0x31bc2a78cf28053 0x322401483f70092) (w 0x1f4005806703da 0x2bda014c0010026 0x19d42e682970b52 0x16bc35080830806))) (q (q (w 0x126131851f0d2a 0x343c61f8c830e6d 0x1bc401e82630092 0x60c0f6803b05ae) (w 0x14f4130807f19e2 0x3224009807d0a7e 0x126000802900ce 0x11c18d83d30021)) (q (w 0x12405a80e501d2 0x2c0f6807319e6 0x14fc29e826100fe 0xa4644801300fa) (w 0x19c66b800100ce 0x40f940298002 0x1934349832c8093 0xd242ce86450c9e)))))) (q (q (q (q (q (w 0x180c51d8405007a 0x174449985ab0c02 0x1ce2da851f0d2a 0x297c22f806b19e5) (w 0x322400581ed0bee 0x17b2035c0670dea 0x1ce2d5844700e6 0x343c03585ff13bd)) (q (w 0x344455d85d100e6 0x44428c879309f2 0x33b467885a30d1a 0xa402480670306) (w 0x19c33b800f0002 0xfe42f2406b8002 0x111c2f685ff153a 0x47453d8d0f0b56))) (q (q (w 0x4446888abb005e 0xbe6768cf10b46 0x32dc237807901d1 0x17fc01d849307a6) (w 0x111c64685ed0542 0x60c0f68d0f0b56 0x1bd403f8ced1a22 0x184454e40739912)) (q (w 0x14fc147833500e6 0x444017806b0a7a 0x19c6448cf10b46 0xa40098001001e) (w 0xea000c0270092 0x219c000400f8652 0x50c0c781e48027 0x2c03381ed0196)))) (q (q (q (w 0x25a005c0010026 0x29240dd8ce5041e 0x19c00080130016 0xe341bf400b83da) (w 0x1bc2ad846c8053 0x6b44f28bc0805f 0x1e42024c3cb079e 0x19e59189f9013a)) (q (w 0x79407f8b5d1ad5 0x1243c8813d019e 0x15c43ad8c1d09c2 0x19c45f852f1646) (w 0x209c10d8ddb11fa 0x2c8c4b88d168093 0x15b4275804900cf 0x376c47e8067104e))) (q (q (w 0x2f02024c21b0016 0x86c07883cb05a2 0x1694264892100cf 0x1ae02487e70016) (w 0x2494037c5350405 0x13fc49089191212 0x19c49084c906ae 0x146403587650f26)) (q (w 0x12602487e70016 0x1992033c3bf117d 0x1384323406b82d2 0x209c035806680e7) (w 0x12442388a907a2 0x19cc34184228093 0x9a035c5190eca 0xf4441340498092))))) (q (q (q (q (w 0x201c29c892480ef 0x26c1ff40798092 0x20c668838080ff 0x25e16b84c10e16) (w 0x24843f384c90b49 0x2760058327064a 0x2962d2840f0ccd 0x246404e8cb51242)) (q (w 0x201c49283950016 0x1e603c88a90092 0x22fc0b7829f0761 0x19ec4e38201077e) (w 0x199c27585630842 0x2c484886f17ae 0x14e41ca80790076 0x4b40998077124a))) (q (q (w 0x1e602488071152 0x1e9c329835d09f5 0x1aec0a8409d852a 0x2742108427077a) (w 0x1e429c83950cce 0x22a40248807124a 0x15d42b989090016 0x249429c866900ee)) (q (w 0x13ac4548049100e 0x12440389250a72 0x16ec492409d8016 0x2ae0058049100e) (w 0x271c0a781af1335 0x2ef438487030d7a 0x1e404e80ab00ce 0x24941ca853900ee)))) (q (q (q (w 0x2c4548049100e 0x12460d88d28093 0x1de0ba85a080cf 0x7e00f80210b59) (w 0x1e602d805d0e25 0xea04ec2ad0075 0x1e40eb40ab8502 0x32e18c824a815b)) (q (w 0x213456a82771091 0x6840f740e39072 0x166a072c76b0566 0x32a448d40e9863a) (w 0x13142d240ed91de 0x2dc521844081e3 0xba207fc29704b2 0x202085c231045e))) (q (q (w 0x141445740818022 0x1c6a08cc8a71146 0xc4c181411d8a32 0x2282090c3e107be) (w 0x214c44c881707b6 0x12642a8412d9146 0x19ac32b41338bd6 0x245445789250976)) (q (w 0x4fe2b8869b068a 0x1e242d881091211 0x111c128833c828b 0xd1445188a9063e) (w 0x5120a7c5710d36 0x1b3c0a7806b0cd6 0x1a0c099813f0ad2 0x16841a288cf0ed2))))))))) (q (q (q (q (q (q (q (q (w 0x15c434d81d70136 0x23dc1a0889e80d7 0x74446488b51bba 0x5ec33288ae8267) (w 0xc4c26489a0827f 0x2ee06080ba828b 0x984057850f06c5 0x1dca057cdd10866)) (q (w 0x31dc1818c7917d6 0xaa460d414f8d46 0x10c4155801882a3 0x230425e8bd082b3) (w 0x331a0adc8b5118a 0x2314457882d0692 0x5be1cd831482bf 0x146438d81f11155))) (q (q (w 0x16cc2da89de82eb 0x255c04a866a830b 0x626114831f1a9e 0xc3a0c6c1f11131) (w 0x146438d816904d2 0x64609b81d8831f 0x66e11782e310e5 0x1fe260807f0b41)) (q (w 0x1fc09b81350401 0x6be62d8928835b 0x228444f8bc700d5 0x168c3ad81111132) (w 0x187c55d84df0ae2 0x33bc0b180888367 0x160454d8a510a1e 0xa5c44c86d9102e)))) (q (q (q (w 0x6d60d98abb0c5e 0x1cdc367826501f5 0x209c416882105fa 0x5dc1ba810b1826) (w 0x31c04f8a3102d2 0x14643d6876503a2 0x1d6207dc2d70de2 0x3ec0e888f115fa)) (q (w 0xb0c534816e81f7 0x5a418783af0db2 0x1c6c40b80fb18fa 0x1a742b8869b0a32) (w 0x22bc451889f05ae 0xeac34740fb90a6 0x17fc2c680b70736 0xd341a1864b0cde))) (q (q (w 0x215427086490c86 0x22a45a180fb0b02 0x229c45188af10a6 0x6d428f8a411132) (w 0x3ee30f81b31ba2 0x15645a8837107ad 0x2e340578ac7073e 0x7c20b7c5130c16)) (q (w 0x6ce462811d823a 0xca40a741b581f6 0x7440b782fb0646 0x2a0c19982d108b6) (w 0x2aec30585f709be 0x294432582fe829f 0xa5c0da814f0b02 0x3ec55d862f09be))))) (q (q (q (q (w 0x1d6c0bd806a829f 0x7c4481406b8ae2 0x4cc28c871b00d6 0x1ae2d181110366) (w 0x146438d81f102bd 0x247a0b7c2d70d3a 0x306c0f88a8b0b56 0x1c6c42a84e10c92)) (q (w 0x6d628f8a410a32 0xd240da858102dd 0x53c0358dd10366 0x154207dc61f01f6) (w 0x53e45b858b1666 0xdac08f802d0a99 0x1fec1fe8be717d6 0x5c191832905da))) (q (q (w 0x1d5c0a781a904aa 0x22644e081f10e36 0x22dc45c8857118a 0x2a0c2aa8b010c5e) (w 0x1ee43058309087e 0x3ec55d89ad08c2 0x178c01f8b34802f 0xfe442785e50646)) (q (w 0x2c043058a9b16be 0xcd2016cabb135a 0x1184317802d081a 0x31a440b8abb135a) (w 0x18bc14b8a831142 0x2aec4d68461087e 0xfe425385e4805b 0x159c2708a9b0a5a)))) (q (q (q (w 0x75452a85530252 0xecc38a869b0eb6 0x10fc317829702f6 0x26b43dc860b0612) (w 0x1c6a08fc3491576 0x47c48181f11596 0x118400b802d0692 0x2aec31789ad052e)) (q (w 0x1c8c0c6401781f6 0xd52016c8c505ae 0x5be21f811f8d6a 0x1c4c2f682510d11) (w 0x6363398591003a 0x171c11a84250a75 0xd9420185a509ee 0x113425884b5096e))) (q (q (w 0x1a54088818d087e 0x168c3168083003a 0x164433985ab0a3e 0x240c48f892502f6) (w 0x6a630f891510f6 0x2f5c2e3854513a5 0x12d425b840317a2 0x4440c6843f0962)) (q (w 0x168c31686951482 0x2d0c00a80830a3e 0x229c4508bc71152 0x3ec30f81d10352) (w 0xfb20c6c02d002e 0x4740d441b58cb6 0xb40c6801701f6 0xa741b988ae831b)))))) (q (q (q (q (q (w 0x1a54520816f0e26 0x247c49285ab0a3e 0x374430f891510f6 0x14b427088608353) (w 0x76409480331686 0xd941c884b30106 0x15c434d81631432 0x4ea0ddc51f1482)) (q (w 0x331c57681bf869a 0x213c3b380d8839f 0x160454e86131432 0xec51c81cf102e) (w 0x17b415082a50bfe 0x740418b430e26 0x1c6c0dd85a103ae 0x1a742b8869b0a32))) (q (q (w 0x5bc4548d8f05ae 0x1c6c08881f11ba2 0x6340d485190b46 0x5e07d8017005a) (w 0x80a06cc4e10499 0x2b843678531097a 0x227c45180fd1156 0x1d9400b88af114e)) (q (w 0x240a07dc5190f26 0x3ec0f8813f827e 0x302207dc5190e36 0x15a4320863f07c6) (w 0x15c52a85530b3e 0x1d6c28c87ad00b2 0x63628f86950ae2 0x944353872508a1)))) (q (q (q (w 0x63430d86a90146 0x19cc3168145003a 0x2f1c45585d10b22 0x229c45188531142) (w 0x1c6c09f81f10a32 0x5c07d84950a32 0xce2051c02d0bce 0x304a0c6c9e712d6)) (q (w 0x24540d788af02a2 0x179c16b869d118a 0x1e4c298806e82a3 0x14640ad8ca900df) (w 0x230445a84bd1172 0x5c0a885e702b7 0x12dc5fb41a9917a 0x1e4c0a284370fb2))) (q (q (w 0x11842fb85ff0a32 0x22f42e881a901aa 0x28c0a88abb1182 0x7c445341a9802e) (w 0x6ee28c871b035f 0x2b8436785310405 0x73e0c284bd1952 0x6ec0e781f1113d)) (q (w 0x5c0a885e702ea 0x14643c987650e36 0x2ec532875e82eb 0x2ee23080a902c2) (w 0x1b2405a816309a1 0x32f20eac8a70fca 0x2db400c80b50b02 0x7542e88437096e))))) (q (q (q (q (w 0xa5c36c80bb028a 0x11842fb85fd0bfe 0x14643c9817501aa 0x28c0a88abb0352) (w 0x4fc4624019802e 0x5c03588aa8147 0x19ac03f406b8032 0x101c18f832d0226)) (q (w 0xc4422585c70c0e 0x17442d5822f061a 0x6ec21e87110a62 0x61425e8ca915c2) (w 0x1b3c01680fb00d6 0x1d9431981330146 0x147c34a85190f26 0x1ae00b85a30222))) (q (q (w 0xa9435486310d21 0x4d43e386c9053a 0x22bc0bd8591026e 0x21ec4818925128e) (w 0x146438d81d1122a 0x1aa203fc5710d36 0x12d4029843f04a2 0x20c24a82db111a)) (q (w 0x24c1ce81be8147 0x28c01d8c5914a6 0x19cc51d801f0806 0x214c4508b43002a) (w 0x1a540e888a9114e 0x51416b869d0a3e 0x1254016807f0bd2 0x5c00c851900d6)))) (q (q (q (w 0x1254016807f03e2 0x6428c871b00d6 0x15dc0d68760802b 0x13fc0c7844b0c0e) (w 0x379c45785ab15c2 0x247c492892911ee 0x1ae28c876510f6 0xc3418880250225)) (q (w 0x7d451d844b0c0e 0x10f436784bd15c2 0x22a444f88a31686 0x24cc08885190eca) (w 0x1fe28f86950ba2 0x14bc03385ab07d9 0xe3c1be82770252 0x6ec2e8807f0692))) (q (q (w 0x18cc016806b0bd2 0x147c5208695137e 0x5c00c85a30222 0x204a033c0150a86) (w 0x192c270855d08aa 0xd242c086450c92 0x2494457815f0b56 0x1a7428f8a41123e)) (q (w 0x304668406b85ae 0x22ac3af803b15b2 0x26fc0b086331bc6 0x2b4a03fc0a90a3e) (w 0x2f4427b85350c0e 0x125425b84010b4a 0x2e5430d803a8147 0x28ec20180250146))))))) (q (q (q (q (q (q (w 0x228c3eb8b43087a 0x5142d181111152 0x147c34a81bb0a32 0xb4035807f023a) (w 0x5400b801900ce 0x128404389ce802b 0xb242f740178152 0x180421b4019853a)) (q (w 0xc8c651406788e6 0xf740b480af1036 0x183c14b808902c6 0x22c455d8a830c5e) (w 0x1cac1ee406b802a 0x1d1203fc12f02c6 0x22c427580878cbe 0x58c2b083dc8147))) (q (q (w 0x3ee2b386df0177 0x4442f6843f0146 0x44e46986ed0b46 0x22c4162807f1b01) (w 0x193c1a18cb880ff 0x159c303807f0ef6 0x234c13a81130146 0x22c442d806b0dda)) (q (w 0x1a5430f88d111b2 0x44416b869d0a3e 0x1e32089c0150b46 0x107c3bb8531052a) (w 0x4ce2f584eb08e6 0xc7c44d866b1779 0x13ac239841f0a62 0x26fc466885b0bd6)))) (q (q (q (w 0x17b402f88b10a3e 0x234405b85a30222 0x4442f6843f01f6 0x3ee46986ed0b46) (w 0xf740b485811035 0x1fe4588d8100fe 0x5a42bb84f71539 0x4fe2b388b102f6)) (q (w 0x75c00e834d0d11 0x4fc2d080890c1a 0x181c304878d0e5a 0x3ec2ff807f0266) (w 0x187c46c88b1119a 0xb5c34e85710d36 0x1bb408985a30222 0x1ae00a806b11a6))) (q (q (w 0x1e0404185911195 0x1204600407f8966 0x12dc5e88bd7086e 0x1724201802500fe) (w 0x23542e888cd03f6 0x14643c988d111b2 0x3ee464851f0d2a 0xf7426880b501a9)) (q (w 0x15a4119411382c6 0xf746d2859e827f 0x10fc23082971196 0x1d6c45885f70bf2) (w 0xb840eb41518ae2 0x1f6c2018113143a 0x10dc25b84c900fe 0x3ec0a885ff16ae))))) (q (q (q (q (w 0x22c455d81cf1192 0x234446c88d50ba2 0x1a6c28c87930eca 0x1ac28f86950ae2) (w 0x2ea03fc0150bce 0x206c2c08cef01b2 0x22c40b183dd02d2 0x168c088851f1482)) (q (w 0x1b3c211889a8177 0x1d94466885b1192 0x14d466a40d98a32 0xa9419e82d90d52) (w 0x4bc1288a550542 0x14643b288cd10b6 0x125402685710eb6 0x234c03388b101b2))) (q (q (w 0x14643c985a30222 0x1bb42e480250806 0x147c34a88d10ba2 0x62444d40d98106) (w 0x32a457086cf0a62 0x22c4466885b1192 0x20c026812e81f7 0x44c150815c8227)) (q (w 0x36446580fb0152 0x44403387651162 0x100c28c87930b46 0x17442e4825903f6) (w 0x147c34a88d111aa 0x2ec0eb80830b42 0x15c434d86ed11a6 0x5446c806b00fe)))) (q (q (q (w 0x12f41f28ae0802b 0x5600a802680d7 0x1fe2008a1104c1 0x182c4d5842d0bc9) (w 0x1ee03d89288177 0x75a06cc3291b21 0x20c26840fb8106 0x32a40378bd08227)) (q (w 0x11ec101406f8a32 0x2c00a415187e6 0x1d841ba8576802b 0xd601a818482bf) (w 0xffc095809b03b1 0x19c445a416182ee 0x26e04d819082eb 0x101c12883450679))) (q (q (w 0x17ac223869b0cae 0x22fc2b885a50522 0x215c45e88b502ea 0x13fc0af41899172) (w 0x204c248866e82bf 0x1914324864b09c2 0x4b61e8812c831f 0x21cc40880ef0fe5)) (q (w 0x6a616688828323 0x8da0dfc0ef0b15 0xf2468f8081064a 0x162a040c1ed079a) (w 0x278458841d587a2 0xb4c21784ae83b3 0xaac2be80830802 0x205c0d18d4f0af2)))))) (q (q (q (q (q (w 0x24e421f87d707a2 0xa845a188ab0be6 0xb5c37885710d36 0x2a40e885630222) (w 0x98c1e8882483e7 0xd243e38c3702d2 0x147c4df82a103e6 0x36fa0f9c2d70de2)) (q (w 0x8940d187f90ace 0x24e421f87d707a2 0xa845a188ab0be6 0x158c08882d70de2) (w 0x1240f980a903a2 0x24e411187e483ff 0x5a469f8263104a 0x7fc1a487c7186e))) (q (q (w 0x26fc02482a103e6 0x7ce16b86f10a3e 0x7445bf8d4f03bd 0x2b8404f815e83ff) (w 0x98c5e281ad01da 0x5a40bb822f1a7e 0x7fc1a487c7186e 0x14643b282a103e6)) (q (w 0x147c4df85710d36 0x150c02482d70de2 0x57e5e3875881db 0x1f1c5298a57186d) (w 0x2c076815f0692 0xb5c4df86f10d3a 0x9c02482a10a3e 0x5a40ef40ed8076)))) (q (q (q (w 0x17544ff844082bf 0x183407b83430d1e 0x228c4538089052e 0x1a6c0eb808310a6) (w 0x57c01385a10ae2 0x22645580ed0092 0x192432284fd09d1 0x6b61e88a3081db)) (q (w 0x188460441f383a2 0x17b42f58ae108fa 0x157c20b843f0ace 0x16dc27e83630aca) (w 0x16ac324864509c2 0x1a5428c87650692 0x158c088851f1482 0x80e1e8882c83ff))) (q (q (w 0x7fe0b181ff004d 0x7fc102c3d115fd 0x5b40ea81d103e6 0x113a044c0490112) (w 0x2c04441ff88ee 0x8262988c088113 0x99c26080211439 0x8628f8695026e)) (q (w 0x54626181510bd5 0x30c465a8501063e 0x3b450e85b106ee 0xffc39d87530812) (w 0x17440e789330cd6 0x5ec0b481370406 0x1e4c3b2817302ee 0x290434a85190f5a))))) (q (q (q (q (w 0xda2101c3490a3e 0x20c12c82f70796 0x179c10184c10702 0x8141a4851f137e) (w 0x74450c8261082e 0x2aec22d816303e6 0x7540b481df0112 0x73c44f41f3804e)) (q (w 0x22ac2f382c7115e 0x75c0418665114e 0x15c43b287930d36 0x9c0f980890a32) (w 0x7cc332812c8407 0xe02096c0270406 0x1ea0f9c62b178a 0xe241b088f700e6))) (q (q (w 0x2b6414c8279132e 0x95c13186750c52 0xffc3b8875301da 0x5dc0b981d30216) (w 0xb5c3788a410bce 0x3540f981370a86 0x26fc1a480891576 0x1994096803b0a3e)) (q (w 0x1cc0ea866480e7 0x7845704073804e 0x2f1c06a889f16fe 0x1ee01d81d102c6) (w 0x802078c53501e1 0x3c41968a7304a2 0x18b403f84f7115e 0x24c2d780d51142)))) (q (q (q (w 0x227c3eb80830132 0x1ec0638d8703ae 0x15c43b2869b0e92 0xec2f38abb0a32) (w 0x1ee45588531146 0x1ea085c5670dc1 0x2c0398089025a 0x28c4077880480e7)) (q (w 0xffc3a980ed0b56 0x74409b81310322 0x5ec0b483490c3e 0x2dcc1c0407b82e6) (w 0x26fc520807b012e 0x1ee1a483270a3e 0x167a044c0730092 0x20c17a812d852e))) (q (q (w 0x2241a8869b03ae 0x22603983270692 0xdd410681610a65 0x214c451889f05de) (w 0x5862b8869b0fae 0xeac05b81ff0e25 0x4ac3a1875301da 0x5dc0bd851f1482)) (q (w 0x134389412b82e6 0xbdc5ce82970072 0x4ac260808305ea 0x1fe40b084950152) (w 0x5a45e3881701de 0x2d0c42988a7064e 0x11dc20e8ad28073 0x1c4c2d68b5309ee)))))))) (q (q (q (q (q (w 0xa5c12c8365016e 0xbbc17a82f701ae 0x75c5348083003a 0x1a6c34a80390b42) (w 0x2d0c3eb85710a3e 0x12404488a71146 0xe60138073064e 0x2ee2026c1bf191d)) (q (w 0x1a6c0eb8083025a 0x1ee1a4807b06a2 0x2ee2044ca43016d 0x353c041888701fe) (w 0x15c434d83d1102e 0x1ee193807b114e 0x3fe26a80b501ad 0x1cc01c807b004d))) (q (q (w 0x98c0d640398092 0x7443e38349186e 0x1bc428f89bf0542 0x57c01d802705ae) (w 0x12401c803b0eb2 0x13419380ae8073 0x5ec0b1803900e6 0x13045c58380809b)) (q (w 0xd24026851f137e 0x1360138073064e 0x1ee57a8461023d 0x75c041860b07e1) (w 0xc9c01c83510d36 0x57c013804d00e6 0x1a7430281d6809b 0xc9c2b882d70d36)))) (q (q (q (w 0x1ca026c04d00e6 0x2c01c804d0ade 0x128c20d867a8073 0x5d43d48ae10302) (w 0x1d9445c88b50312 0x23042b887490a32 0x4d409b820103a6 0x22fc35680791132)) (q (w 0x1074204404d90ae 0x22fc45e820716a6 0x904205871280e7 0x1924076863d0a96) (w 0x125403983790c8a 0xd4c3a88735009a 0x22e409b8135000a 0x1a5444c88bd10ae))) (q (q (w 0x1ab403c851f1482 0xd2c2bf404d917e 0x10fc32487130bda 0x159c2af856109c2) (w 0x22d40c48ae1116e 0x290428c87651132 0x23042b181110a3e 0x22fc260801f0d5a)) (q (w 0x19ea039c039117a 0x81c5a98357083a 0x96435482010302 0x2a404b8a950696) (w 0x1d9442b88b90a86 0xb6c28f86950a32 0x7c04186ad00f2 0x125445e88bf0982))))) (q (q (q (q (w 0xb6429a8a7e812f 0x33541ab85470ad2 0x1dc3d386a9067a 0x125404b88b707ea) (w 0x134260801f00e6 0x215c45c86ad00f2 0x1d9445f8899117a 0x230428f8a410a32)) (q (w 0x9c0b182db0072 0x1ce21e88c4809b 0x330203bc8bf117a 0x14c1ac80b7039a) (w 0xbe454a8369052e 0x1dc12c825f05ee 0x22fc45e88571172 0x4dc460851f0d2a))) (q (q (w 0x20c44c85a1026a 0x15c434d804d03ae 0x1022026c0270072 0x14e09b8135059e) (w 0x2641a5833f021d 0x147c4df84c10702 0x1a5403988be80ef 0x22f444c82630a3e)) (q (w 0xf2c1e781d880e7 0x71c3ec81310ff6 0x13401d8899117a 0x1a0204bc0391182) (w 0xdfc04c809306b6 0x25c2d084c10702 0x13401d826300e6 0x147c4df8899117a)))) (q (q (q (w 0x26ba026c0391182 0x744039c47507b2 0x118a026c039009a 0x12545f1805302f2) (w 0x2c9204bc89910ae 0x326425d84a50b2a 0x22e40e88097116a 0x15c43a488bf10ae)) (q (w 0x10742e782db009a 0x22f444c8263040e 0x9c28f869509ba 0x1e423140978072) (w 0x215c24a8be300a6 0x173c16d86ad117e 0x22641318207083a 0x147c34a84dd117a))) (q (q (w 0xc5c33d87728133 0x9ec0c082010de6 0x18a403c829b0c4a 0x22d464c80c70cea) (w 0x81c20e80970132 0x7441ec826309ba 0x22fc45e88571172 0x13430f851f0d2a)) (w 0x4d409b80270d5a 0x3cc0391132 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523745),(1,14161445043),(2,1805962143481282566),(5,33),(7,132503030603822),(8,98967590600851),(9,1294369),(10,12886425631),(11,71032472508611137990008890),(12,13355924648405873598509),(13,34155844162791320274092061),(15,517972787932028935),(16,36574175471404191230189575),(19,114),(20,11437274089914821189654),(21,12550791327),(22,102258943934496),(23,1053958324973297819),(24,8633913962000344662043),(25,14563565622),(26,7584129103),(27,7637816833862215655488),(28,106115354812447),(29,1425454),(30,442401),(31,1049437680969285774),(32,8043492070648114012215),(33,512560072930688757814973808778),(34,32071276662894876119710680604014960695),(36,15705055338),(37,788217356501590155),(38,1080992566382903327),(39,96218677321870),(40,986399379740115086),(41,193140409412957761349448032266),(48,1657386792527601681),(49,113809185431598),(50,954876934013198478),(51,111234531356220838533414989),(53,3925385819705789055908942782879184890057973787),(55,299615645572639809168768360480),(57,869296993267564577),(58,131952066846832),(59,156547669236452464418905822690118446866454),(60,70729281728363629969137687),(61,1085496717980950735),(62,10604380193),(63,954876934147416206),(64,7121231429258632699937),(67,579413971289529499580598018105),(68,72844274403668141605183530),(69,129204361617547),(72,199018853261347),(77,10551893424771143294983),(78,102815948431406),(81,4746559272449091707339851377877024),(82,8892123343588780605472),(83,698121168120897578),(84,14698537099),(85,1058448727105191982),(86,86442144147048117584379915),(87,1085496717510836378),(91,517973337956999210),(93,132506923434183),(98,12885426223),(99,355810211233259546),(101,129205569708205),(103,932351236409311377),(105,8670834492643564478528),(106,8670987648569691291822),(107,8892267506061763010702),(108,1085497266461335697),(109,106393515609144219029667872),(110,5903674258397220945966),(111,986384536400289931),(112,63173901247262591288475791),(113,8855301933376364347422),(114,8080516173632168312952),(116,132503701938349),(117,1058465773025312906),(119,1085473624813707417),(120,66528037380128),(121,7637740264422146023577),(125,1288108110657085466),(126,131955220480054),(127,1085481321462358161),(128,7637668203529170501777),(129,517972784979566639),(130,1058466322848080019),(132,901329760518984575620118863948),(133,12987588813307792244768),(135,264949393471234821048244518918),(136,3416427),(137,1058466322848104463),(138,8043645193032022056987),(139,3894655971277770160843957770207296),(140,513472485833228320),(141,85219869155383),(142,66524816007200),(144,11806780977474989203488),(145,1085481323139809415),(146,11142887365099833909262),(147,8855491060922825105507),(151,7084067697090454093866),(153,60150021258161001077581892936331001888),(156,5903674258398898511927),(157,16321753051493542756696070),(159,14647165205621519253576),(162,15200662114418351669265),(166,1787947744971800582),(167,104580127014836858540998687),(168,7464226349789387355821757510033440),(169,716152614832693302),(170,50033148305437),(171,932347938948333688),(172,1085496717511090376),(173,594273485399426474609970987040),(174,8633913987295756763182),(178,15089589791726120427526),(181,247615816508527365535605973021),(182,3959873562),(183,1085487920612737099),(186,1080977172749492282),(193,864793393640194081),(194,202317723639887),(198,8377068488243220769338017951662106),(199,916148173254425419994167525426),(201,106394327545113238834118744),(205,11142914320168420458531),(209,66499000662538279307149450),(210,65893357062023359596052636),(212,8633913992795529765030),(213,2332742054721878693805620354924578),(215,1441218408057675808),(216,1085496717980836020),(217,837705268711579680),(218,503677390377172193885976389446409657196594),(219,386577386038335467288602325038540618178586),(220,716158662817660982),(221,66527299117088),(224,1085495067505197165),(225,8043618171435331567648),(226,8634058125027579355278),(227,4169428061659701960721),(228,788217356501598353),(229,927847081589612576),(230,1823976541990764550),(231,911230258850787000569763061792),(235,1288047087694594062),(236,58337533795943778828296250),(237,8080606254972510920768),(238,11745353782),(239,12952453148),(247,842269348995481720),(248,1441218405574565920),(250,62129386946608),(251,2398324455051618361358),(252,1288114707726852110),(253,108207716157422347206836288),(254,8080511661237051899962),(256,1841990940500246534),(259,8633913959253377761318),(260,59485407240459688865571053884112732232),(261,837756402310529057),(262,48383813427217),(271,579412158823240888856177426487),(275,6862900422988104187930),(278,80273610948643),(283,810744701695393960),(284,94018043199622),(285,896339316432751875460639875102),(286,124804368777350),(287,1058466323049865370),(289,14905419600110310195234),(290,92918531571846),(291,95117554827398),(292,99515601338502),(295,8855301933373612883998),(296,409868250168680467),(297,105563719729182),(298,596758129821416697577467207712),(301,19109863487005265641663488428377161762),(304,14228750536),(309,517972784979550255),(311,11275657350),(315,4464621020978478514208),(319,1085496716370075823),(322,130306826264723),(323,1805998431794724936),(325,1058448728514576504),(326,132506923434153),(328,481935193277063238),(329,15637733510),(330,1824012830304206920),(339,10994520702001000833034),(340,52174531574135881825906638357912756270),(341,14832853192),(343,7121253956603356496011),(344,32946032782360415232712738),(348,129205166923915),(350,1053937981860438154),(351,1053944578930204810),(352,86871619870750),(355,129207314800782),(357,98967926169768),(360,1974445),(362,945868085222645907),(363,432),(376,788223404620783751),(399,1747451636638908488),(406,1837523629186318408),(414,1751918947952836614),(418,10551947481160811274251),(419,986402131404865678),(423,6491128712119761822664052644716562),(425,1769933346462318598),(427,1585329197415661585),(431,87421308289048),(436,869293696008708238),(439,55497419007053436558229603100800909382),(442,43435876941838),(453,98967590625448),(456,986404880519848090),(457,8892389088408227872910),(459,827016490425869025852934111246),(467,292764765259038737),(478,193519952724000),(480,193520221224992),(495,175926222979104),(496,175926222913568),(501,8670956118424497504398),(502,7505377983706775189520537713655858),(503,87421510361223),(510,810744151738220686),(512,116562259992721),(516,1468216364308684806),(517,17531121683048928624328710),(524,1657386792527724592),(533,777497073694395528257556693019),(536,1085496717511106767),(537,132506923376816),(538,8043712767375585828999),(539,1657386792527921232),(541,869295894964723857),(542,108203325485551235583762470),(544,517972787999858726),(545,1058466873409265803),(546,6862832853051513225232),(548,1657386792527921200),(549,13355924648407215857675),(553,12175328519691929477130),(555,1085466478256726191),(556,87421308977272),(564,864793393505976353),(568,720663361822449710),(570,837756402578964513),(572,1058460275534078091),(575,1058448728716075162),(577,113813212414094),(578,1657386792259289136),(579,8892384605701536342214),(591,67797402372312751034125638329254379530),(604,5903674239153686896663),(608,17594266599438),(613,117581687070618017579352148),(616,1058466322848104590),(619,8892389113699881058449),(621,7600923336362504347690),(622,108207494769468566795665455),(623,1085496717980942542),(626,869295893890867246),(627,255045873156951779398740230154),(629,6174736416),(630,1085496715296227500),(632,1585317649993375761),(637,30790016974870),(641,8892118861434395500689),(645,527418073891008798754985894024),(646,299613227610234533879222730786),(648,14831714336),(650,765690008891220007),(651,886401642377635721902182293551),(652,413),(653,14942074387581001416719),(654,86446239720617418101612566),(655,420),(656,13577884607719284408368),(657,102810579066934),(658,132505043869831),(659,1085497268139204777),(669,36271464338120168576712728),(680,1558296054712582170),(689,416),(695,132506923253934),(696,428),(701,424),(705,85219332284463),(706,70729281728434558066852000),(707,8633913992795529527434),(708,299616249814134615263167111197),(710,4362534943),(711,981870490338172944),(713,355801964828901393),(715,87421308575798),(716,113652751966364216383438932),(718,13208413748962376736809),(720,17594266632214),(722,5906235424),(723,1080977173152145472),(726,517972787932479526),(727,1058459725644046478),(732,106113475756062),(734,4362526745),(735,1080992568194965684),(747,1085495067505189033),(749,63779392733266),(750,13318999609771288756258),(751,102815746965650),(752,13282196226605859799080),(753,119860794843279),(754,132506990543048),(757,6174670880),(771,1630361895557636173),(778,58827831918639),(779,50033148035101),(780,517972787932512298),(781,1080969468047646752),(782,1080994218401956027),(787,86865780932638),(788,463901001410535438),(790,50032946708506),(791,132506923581610),(793,131945757794336),(803,63779392602162),(810,1675405039931916340),(812,12987435652987310800928),(816,13873032509602518220856),(818,63225878470682),(821,14351814606019314769930),(826,463901001343385614),(828,66524816015392),(829,1837523629790265373),(830,1441214007527989280),(831,864774695634223126),(833,1585317101915709472),(834,14942272559708702466054),(837,238048629882912),(841,15089887040847405711394),(842,3449191),(843,36574175471417386913234969),(844,936862535503962271),(845,3514655),(846,3547451),(847,1012721392360838498943123038222),(849,35737886392352),(850,3186959),(852,193132550029904561722414415878),(853,981890833384202375),(854,1053944575104409658),(857,11142887365091176865806),(858,132505044336841),(859,8633913992795529773191),(864,932341891634348167),(866,3514653),(868,517946396431958042),(869,4243233054552072863763),(871,1585333594590093344),(873,932333094467485841),(874,14794739135668052885538),(877,788217906391629963),(881,60149737269758787654810196241998233606),(882,14905446625006609326090),(883,3350827),(886,1053947873639292992),(887,4464621008333423632416),(888,3547439),(890,105563720646689),(899,1441231049958219808),(901,3547447),(903,932356186829086879),(905,58830449360938),(907,684627416971264024),(908,80273610948709),(911,106115020226720),(913,3547457),(915,56221507693169416856551482),(921,711649014735487006),(923,11142315338119445266446),(924,80273610948710),(931,3481935),(932,3514703),(935,1585329197147226129),(939,3383643),(940,58827831894042),(941,3514715),(943,1080944184179867760),(948,3514721),(949,80273610948728),(951,747764146627700804244639965211),(956,8634062628074900676755),(958,122105197422654854925770786),(960,1058466322915647686),(968,1053922586415644778),(972,3481963),(973,108207494796490164559937583),(974,896334482500707629042877595690),(975,7018253522754801600073995938955290),(976,8043618171435868438560),(977,120906233092572646318964786),(980,8855364999164310536224),(983,8633913992245169840270),(995,4243233054552609906714),(1002,102816485294234),(1048,544971292731113504),(1068,106113543676051),(1073,1020135437826175646525613670425),(1078,981886983818403975),(1088,120960977551507),(1089,8633913992795529773222),(1096,842260551895662646),(1099,8670987648019868237962),(1155,98967590600806),(1176,1504264403250921542),(1177,196819561537571),(1178,247605539200129040543652315146),(1183,10201383001),(1185,131951596798041),(1189,5973131289),(1191,114363102093451),(1194,113808983597127),(1201,11806461178465904492561),(1203,1080977170467880992),(1206,131951059845201),(1207,1080950781651853342),(1209,594245071879327059109264850984),(1210,3481959),(1213,1058466873409683663),(1218,3547423),(1220,11142297321521979711530),(1221,11806425149669892284448),(1226,1585329197147168785),(1229,1414193508872806426),(1231,1058442131310518414),(1232,124523824041323385426673696),(1233,11437526296992653131814),(1238,132506923581642),(1240,87971601784974),(1242,932341891634348177),(1243,932341340871843994),(1245,96218006151303),(1246,86871955210270),(1247,3449143),(1248,105565598990393),(1249,932341341542932614),(1250,10551947455322220896270),(1253,8043483057952845250653),(1254,864771402066083904),(1256,6862904954082770862138),(1258,120410416455834),(1261,3481903),(1263,1657386792527921231),(1264,106114214731921),(1265,12765628834750780792858),(1267,3383607),(1269,80273610948662),(1270,87421510402081),(1274,932341891634380959),(1280,842260551895662682),(1283,932341340804694166),(1287,120407261962387),(1292,14698586266),(1294,13208413754460270542886),(1296,927821796849270862),(1297,114363102478471),(1298,8633787858466026315806),(1299,4219246330294658346999938901196938),(1300,106114684551225),(1309,13208413754460270772294),(1312,3449203),(1317,8634062630277010899082),(1324,102816082509963),(1328,13356040359),(1333,8670987639222433071242),(1335,13577348635934461386769),(1338,788210208669253766),(1342,87971601719431),(1345,1085496717980680366),(1349,1053947873034969143),(1352,8634058125026035843231),(1353,87421308977176),(1354,8633913992245169733770),(1356,83567246254135),(1358,15839494356),(1359,123616834470152191827386402),(1362,986376289995858059),(1367,132506990485703),(1372,13208332681418425950255),(1373,227),(1374,932333094467453063),(1376,129207784136843),(1377,129207784259693),(1378,1058466322848465038),(1384,8855274904080005603375),(1386,105563719933982),(1388,11437499272096421175334),(1392,1585329197416046624),(1397,6862972516324592582815),(1398,175929981149209),(1401,120410080534685),(1403,129207784546474),(1405,932325396946477086),(1410,1504264403250921486),(1417,788217906391597191),(1420,864790096045736000),(1422,842260551761551502),(1423,7084391984856363483200),(1425,87421443252359),(1426,12322906976431257542670),(1429,131955220938833),(1430,85772108242972),(1431,119856968712281),(1432,1080950782189240350),(1433,981886983817895994),(1434,132506923630768),(1435,833262699832230047),(1437,87971601817747),(1441,128650578780214),(1443,71032730812578761746538634),(1445,1612398074985766950),(1447,96768768532615),(1449,13208386729564038815782),(1450,1053944579802652841),(1451,13577348635934797389872),(1460,1414189110826254383),(1461,13355929156955920621615),(1467,1085473625149415478),(1468,131955220422710),(1475,64473683330876377718920003313610309666),(1478,132506923434160),(1480,132505984000176),(1482,936862535235526801),(1484,2028374673607142817089751238328326),(1485,1085481323139948679),(1487,1058466322848489614),(1491,98967590600824),(1492,8043645190834743615543),(1494,869296994207989818),(1496,12765628834200219279389),(1498,124806650757288),(1501,8080516174183870578843),(1502,11437499272096421175318),(1506,113254932537383),(1508,86446239720617418101612558),(1511,1053944571010342955),(1512,66526628151328),(1515,66526359715872),(1517,70730204092622452745166912),(1520,8053448743),(1521,1085495067438227601),(1522,1585329197147611168),(1523,94018513068170),(1525,132506923212893),(1529,1058470171944280203),(1535,1058466873409659027),(1538,1058466322915647623),(1540,7261360160768999016160686343028808),(1545,4362469408),(1547,128104917229738),(1549,4362534944),(1558,1085469777194246313),(1560,13872496542763753201720),(1564,13577884622017230749743),(1567,91277847448039477437923375),(1572,85766269509660),(1577,15772237994),(1581,62126769430560),(1588,409868251980709917),(1595,113262583201849),(1598,4362469405),(1604,105563720744993),(1605,981890282352779328),(1606,109412029908202684592807978),(1609,108203104088588605979025455),(1610,11437733490063571353655),(1612,7600896314764337471503),(1619,113259898937422),(1620,62128313196576),(1621,102264782659642),(1626,544997684231733304),(1628,1053947873706115122),(1633,981870487519322139),(1636,172634801659954),(1639,34156102417216048789192733),(1641,981871590654828571),(1645,864793393237540897),(1646,842260551761551505),(1660,1058456975590146186),(1661,7637740263871517638790),(1662,120960977428627),(1664,96217938993297),(1667,8670987616130876784779),(1668,113810125045895),(1670,12886147129),(1676,837765199679455391),(1682,1080977170870444062),(1689,79167991635984),(1693,842269349062525062),(1694,10551893430268634284049),(1695,131948911910951),(1699,93469629595694),(1700,10551893412126692392977),(1717,65289742819552418518474886),(1721,1058448728514478214),(1722,864778549764112448),(1723,864741160529420315),(1725,1053908291220725859),(1726,132503030800430),(1728,1414190210337841178),(1731,10551749296938616569873),(1738,3506368),(1745,1558295503815794717),(1747,1085496717980688559),(1748,936862535235395729),(1756,128655344099466),(1757,1062978719843836079),(1759,50581159018521),(1765,932341340871843987),(1766,70730204160208885702017159),(1768,16175030477),(1772,8634067138824441004115),(1777,131954281152569)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522281 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80204bc2d11105 0x2dc2f6867b00be 0x18d425b85ff0bd6 0x2d4c20e85cf0c72) (w 0x206404b8259040e 0x1e401d832701de 0x4dc09881350ff6 0x226445e88571172)) (q (w 0x44428f8695117e 0x9c356804d0ac6 0x2f8c3ec405f8072 0x137464c808d0b9e) (w 0x2245a9407983a2 0xbdc17a8259052e 0x20c03c803b064e 0x22f4013805f0982))) (q (q (w 0xe428f8695117e 0xe40e88073009a 0xb0c0e686e4809b 0x74c33a862900b6) (w 0xc7a02dc135026e 0x13dc31688c501e2 0x19ac06a807f116e 0x20c0498c990b5e)) (q (w 0x71c3ec805b03ae 0x215c45c81d105b6 0x2aec02685e7117a 0x22642b8869b1182) (w 0x14c50e405f8072 0x1ce28f869501e2 0x5e45b80171031 0x2314039817902ce)))) (q (q (q (w 0x230445e8857092a 0x17c01d80391132 0x80424f4079809a 0xdd403584ff00ba) (w 0x22d43d48ae1160a 0x215c45c81d300f2 0x230402685e7117a 0x1d2434d85190eca)) (q (w 0x226409a81370ae2 0xf240ec40798072 0x16456287d9029e 0x28740398403010a) (w 0x22f442b8495118a 0x147c34a875b1182 0x32c44c81310ff6 0x20c026805f0076))) (q (q (w 0x15c434d807903ae 0x56c46240738072 0x179c45e807300f3 0x542039c039009a) (w 0x5a044c5190f26 0x5e42b816502f2 0x25e17b83250fb1 0x5c0eb8083010a)) (q (w 0x22418f832d0cd6 0x19840788cb50a02 0x22f442b88b9118a 0x14643d688c10bce) (w 0xec09b85710d36 0xddc12c804d00be 0x5e01c889900e6 0x2540eb805d1609))))) (q (q (q (q (w 0x2c141ba845280bb 0x14643b281d300d6 0x15c434d874900ba 0x164c041809680d7) (w 0x5343a0806b03ae 0x5c45a87a900ba 0x17c01d807304b2 0x215c45c8137026a)) (q (w 0x230402685e71132 0xe42b887490d36 0x1a6c1e8851c802f 0x20c0b184d10ae2) (w 0x17e26085a1009a 0x179c45e8079002e 0x5e0058039009a 0x68a035c07b1791))) (q (q (w 0x17ac2b38b3308c2 0xbd406b82b7096e 0xc9c077806b0106 0x13400b8abb03a2) (w 0x4c43fd85710d36 0x13454180391132 0x2ba035c0171576 0x1ce0eb8bc902c6)) (q (w 0x8944f0871f0725 0x1cc041808f0fb2 0x5c026832701de 0x4c43fd85710d36) (w 0xe403588b51132 0xec02d80c680e7 0x215c03588b500e6 0x179c01c8899117a)))) (q (q (q (w 0x17e02f806b809a 0x8943fd83951189 0x17c45a8d490fb2 0x9641bf838307d2) (w 0x5c44c832705ee 0x147c4df85710d36 0xe403584c10106 0x173c5a584b280bf)) (q (w 0x2343ec8be309aa 0x17c01d82631932 0x1a5403584c10106 0x226445e81d10a3e) (w 0x2a0a02fc0170072 0x17c23a820b0102 0x7440268abb002e 0x2d467c40178072))) (q (q (w 0xe6054846109a2 0x1a9a026c3d119a5 0x17e00e80a106a6 0x5c41b844503cd) (w 0x1ac01c804c80d7 0x58c3698495019a 0x2d419285868073 0x15407a805e809b)) (q (w 0x154514837e80ab 0x98c61f867505f6 0x2a4026803b0542 0x20bc24a80cd00d6) (w 0x1b4c00b8845108e 0x26f4669405582c6 0x1c2c37883d900aa 0x1254066806b05ae)))))) (q (q (q (q (q (w 0x58c36980170072 0x2b141418a608073 0x2d419289b509ca 0x14445ff405585b6) (w 0x2b143c08afb096e 0x16a455c884480d7 0x147c34a803b01aa 0x154039c403002e)) (q (w 0xfaa02ac01700d6 0x15406780b30a52 0xa0c1fe405588c2 0xbdc4cf84e50e3e) (w 0x1e616d80b5064a 0x10fc25b847919f1 0xf444078da30c2e 0x1e441b85710eb6))) (q (q (w 0x5c02a883f002e 0xcc41958bac80ab 0x98c1bf83830876 0x33c094807b917a) (w 0xb5c38580790076 0xf440d3405580aa 0xe40b6805480f3 0x20600b822680ab)) (q (w 0x1345aa836b055d 0x13601d84e5016a 0x20602680810091 0x13416b870b00f5) (w 0x2043ac80cf0252 0x1540248039009a 0x301427987328073 0x15842b385eb096e)))) (q (q (q (w 0x118400b80a9047e 0x17ac305896e809b 0x1924270897b0ace 0xa5c2fe85fb0b52) (w 0x147c52083490d92 0x9c02ac461106e 0x13600b804d02c6 0x12dc4b783270c6d)) (q (w 0x159c2f685eb0bfe 0x13842b2855f087e 0x44428f8a410c92 0x2894422407b8ac6) (w 0x20dc1a4803b00f6 0xb5c34e8b69002e 0x5c41b834902c6 0xe402680270092))) (q (q (w 0x13600b883702da 0xec06e852b0e1d 0x4140f2407b892a 0x14ac5624081832e) (w 0x20411e8abd017e 0x118403d82db01aa 0x1eba03dc0a90a86 0x26dc0618dcb0086)) (q (w 0xe0c5de8ad08087 0x1acc17d83e91722 0x4a429480830abe 0x1c2c37881e503ce) (w 0x10c01d803905ae 0x206054804d00f6 0x7f4044c1491579 0x12404081630f8e))))) (q (q (q (q (w 0x13403d80430076 0x2da2026c0270152 0xf4402040818692 0x9c0268017106e) (w 0x98c12d8ab88083 0x1a54422823b0b56 0x21042b181110a3e 0x19d2046c2a1105e)) (q (w 0x23e1508c3f01a2 0x270a03cc08b00f1 0x1e4021800700da 0x1062003c9b71b96) (w 0x262426482971586 0x22f45418ad11182 0x1bc43ec803b1576 0x1e628c879305ae))) (q (q (w 0x20a43e68a6f1059 0x2cec412409587a2 0x30e46d180950e72 0x10d4629843f08ca) (w 0x2a0c01d83cf15d6 0x1e4c2b8875b1576 0x1e600380790a32 0x2561a484b90701)) (q (w 0x134020803900f1 0x32ac1e5804480f3 0xb4424384b70b4a 0x22f4462843d1182) (w 0x22f455c85c30806 0x147c34a86ad09ba 0xb5c34e803b0102 0xe403c80070092)))) (q (q (q (w 0x1e0138041009a 0x26dc548806d0085 0x20c2c181e68073 0x10616b86f10e6e) (w 0x1166e5808b19f5 0x5643058aaf0f01 0x30b411b404d8862 0x2a0c19383e90e3e)) (q (w 0xc9c5a781e880db 0x42a03cc0c3008a 0x25e0cb88810da6 0x20d404b808913d5) (w 0x9a044c0a9002e 0x22421f87131686 0x2f3c02485710ed2 0x1ec05480430076))) (q (q (w 0x17ca044c017106a 0x25e5a18dd102de 0x10c01d8bcf004e 0x1ec2b181110152) (w 0x1240448017106a 0x1c00b883500f6 0x1ee6d181de8087 0x77444c8a6b087e)) (q (w 0x79a044c017106a 0x2aec04480b91582 0x1d6c00b88351142 0x1a1436540898ae2) (w 0x9ac04cc24309ce 0x2dc2f98603089a 0x44442988a31686 0x229c132825d0ac6))))))) (q (q (q (q (q (q (w 0x29bc06787d68173 0x20d408c88af0b2e 0x2e445388ab002e 0xe401d8bcf0082) (w 0x14643c980890092 0x228400b88351132 0x1e42b740899156 0x1e60448017106a)) (q (w 0x26400c876f1b01 0x1a74088844d04d6 0x1c4c12e82650de2 0x2dc02082d70ac6) (w 0x229c42988a31686 0xe401d8bcf004e 0x226445080790092 0x1c0218017106a))) (q (q (w 0x2104037884c800f 0x20f442288491a4a 0x231201cc5e7002e 0x22f4460817500de) (w 0x2caa020c8b9116a 0x10e4b385eb1a02 0x288406e8141194d 0x1164589876a80f3)) (q (w 0x1ce40e7875e8113 0x1e429c8a931626 0x14643c985710ed2 0x29d203cc08905b6) (w 0x169459580b114fa 0x2fcc2a18a0f00f2 0x1e60038abb0bce 0x283c39c81490271)))) (q (q (q (w 0x98c57085670886 0x1e401d8bc51a7e 0x1da43858041012a 0xe42f3857105ae) (w 0xb440364041800e 0x792020cabb0082 0x21640a38b33014e 0x225c14b82390086)) (q (w 0x1b655d808b0d56 0x1ea203ccac11a0d 0x1e407540999956 0xe455d806d1a32) (w 0x10426f80070082 0x7f2020cabb000e 0x1a4a036c1e51626 0x277c196864f0c06))) (q (q (w 0x1674303864509fe 0x32a457085d101e2 0x21244268349144a 0x20bc41b883d108a) (w 0x1e4c2b887691082 0x147c52086950a32 0xea03cc5630222 0x10f40a1826300da)) (q (w 0x22f446088c50132 0x1c5c2978d6a80db 0x138434b8ca90b7e 0x1ce43af82491442) (w 0x2242b389bb043e 0x20401d80df0086 0x1a5416b869d00da 0x10402480790a3e))))) (q (q (q (q (w 0x1e43bc8017000e 0x5c00380410092 0x2c9404189b080db 0x22dc45a81750132) (w 0x15a40788c088113 0x23dc2d585d10ad6 0x23bc47588e911e6 0x23ea053c51f0d2a)) (q (w 0x2c941cb84850b86 0x2a54441808305f6 0x15c43a484bd04b2 0x1d7a05cc5190f26) (w 0x1e435580b900ea 0x46c36d40b9802e 0xf3c02180a70172 0x22404080950076))) (q (q (w 0x1a7438585710e92 0x5c024807905ae 0x1b6020800700da 0x23401d83270b09) (w 0x12400b883705a2 0x1c9c4dd81fc8113 0x37642ed40b9941e 0x16942f5865b0ace)) (q (w 0x181c265831e8197 0x16942f584ff0cb6 0x158c088851f1482 0x17b419b81c0819b) (w 0x12dc25f84970fb2 0x137455c85cf019a 0x1a542a180b90076 0x22e42b181110a3e)))) (q (q (q (w 0x1da436786ad117a 0x2cdc1f440b98ae2 0xf440e140cd864e 0x126c092863a819f) (w 0x2ae42e780cf096e 0x17fc066803b09ba 0x111c64685ed052e 0x1bc402480b9116e)) (q (w 0x44428f869505ae 0x22f445a80890ac6 0x33205cc8c50d5a 0xec12c83270352) (w 0x22405c8081012a 0xb5c34e870b0092 0x9c0368041000e 0x1b665587a08083))) (q (q (w 0x228c453806f115d 0x2de444f88ab0bce 0x13b2040c041000e 0x5c41a83cf03ba) (w 0x90a040c0410102 0xa541a182730032 0x3c421e83ed03ea 0x228c45785970ba2)) (q (w 0x1a54455803310a6 0x3f427f851f1482 0x17ac2b181110c0e 0x1244538b4316f2) (w 0x22600b88351132 0xfb4012834d0679 0x165c2e485c7063e 0x169406584ff0c0e)))))) (q (q (q (q (q (w 0xcc42988a30bd6 0x1b3c28f8a410d2a 0x229c45785710ed2 0x158c0888b430896) (w 0xf445134095913e 0x1f5c19b8aa502a6 0x2541e784b7097e 0x12444f87791ba2)) (q (w 0x2284223807a812b 0x2242b8875b012a 0x5c41a889f1132 0x1c02080810092) (w 0x88c02a4007804e 0x5c2b081a302c6 0x1ca020c4610152 0x2e7c3e7806b016a))) (q (q (w 0x1042b382ab06ae 0x1c00b85710ed2 0xb02020c0171092 0x15b44b784eb044a) (w 0x5c1e8880f0c2e 0x10400b883f000e 0x35406182c68083 0x1ae02080559576)) (q (w 0x1b2421f829718a5 0x2cb459781711b46 0x64a039c5710eb6 0x1cc036407b81b6) (w 0x86c2b8876900f6 0x1ac0038217043a 0x174460440418082 0x13fc2ba8845144a)))) (q (q (q (w 0x1f3c40783570e9e 0x210424a82250442 0x147c34a85710ed2 0x1ae00b884901e2) (w 0xb041ca8cb51089 0x2124426806b0fe2 0x1ae0038041002e 0x23043ec8cab0e9d)) (q (w 0x30c1b489f480e7 0x324c3118c3e8103 0x36e4040803b16d6 0xb5c37885ab0796) (w 0x158c088851f0d2a 0x25b42d240818152 0x145456c4089927e 0x1d7c1ca80bf1b72))) (q (q (w 0x20403a88091252 0xb5c38580490112 0x15c43b480730152 0x1ac10d821d0082) (w 0x1a6401d4081800e 0x368c25b87c7087e 0x2cbc596861702e2 0x1b62b8875b00da)) (q (w 0x15c43b4808100f6 0x87410d80410092 0x106003806b042e 0x1e402440398072) (w 0xe600b80410072 0x19542e2838715b1 0x14b427086470c92 0xdbc14384030f4a))))) (q (q (q (q (w 0x73c40684590a6e 0xd4597893f0886 0x250c1a486170aea 0x179c6538073165a) (w 0x1c2c2b887690e92 0x290428c879305ae 0x17ac27f85670a3e 0x86c59585a50a5e)) (q (w 0x1c01c821d042e 0x16ac49f40358082 0xd246678b2f031e 0x2645968ca71286) (w 0x290402482170436 0x17ac2b385a50a3e 0xe410e8b2b006a 0xd60138041000e))) (q (q (w 0xd2455d8cc90bf1 0xb5c34e80270c16 0xe601a8017106e 0x2cd401f81b101c1) (w 0xc9c1e58b8d0866 0xd41688abb1506 0xe60038039043a 0x9645a9865d15b1)) (q (w 0xec32283271106 0x20dc0468a250692 0x1a5416b870b108a 0xb44426851f1482) (w 0xe40248027002e 0xf9c052403f806a 0x1fec4628cab072a 0x27d2020c035000e)))) (q (q (q (w 0x185401d406b864e 0x2a415f806b00e7 0x35a035c34905a2 0x330a03cc3270186) (w 0x1e401d87c7011e 0xf041de858f096e 0x1bc4020806b00da 0x1242b882d70ed2)) (q (w 0xfc10b821d0436 0x9c01c8035000e 0x22d4655820c8083 0x1432035c7fb0fb2) (w 0xc422085750712 0x24fc59684ff053a 0x2442d28665075a 0x149c31c85ff096e))) (q (q (w 0x964137829315b2 0x5c19388830d6e 0x1c2c16882170092 0x158c08882d70d3a) (w 0xd242b887690cb2 0x86c10e803500d6 0x10401c8007007e 0x1ac1a4804900e6)) (q (w 0x1c01f821b043a 0xc601380410072 0xd245de812907d9 0x1a5416b870b144a) (w 0x26da01ac51f1482 0x63a01cc04510da 0xad401d403f8692 0x116060803a8083)))))))) (q (q (q (q (q (q (q (w 0x322024c0bd0075 0xbcc01d406b85b6 0x1ce17b803a80db 0xaf203cc3270075) (w 0xacc01d407b85b6 0x226058803a8103 0xea046c0c30075 0x1ebc01d408f85da)) (q (w 0x13e027803a8123 0xea04aca590075 0x2d1c01d409985e2 0x2c6503803a814b) (w 0x2a0a05acbbb0075 0xb6c06a40b985b6 0x3065f9803a817b 0xea061cc170075))) (q (q (w 0x11fc01d40c987fa 0x3364fa803a8197 0xea067c1dd0075 0x369c01d40d19b76) (w 0x35e13f803a81ab 0xea06dcd010075 0xdc01d40dd83b6 0x37e22b803a806f)) (q (w 0xea070ca910075 0x1b0401d40eb8a06 0x3be145803a81db 0xea07ac1ef0075) (w 0x34ec01d40fd82ae 0x12e025803a820b 0xea074c0e90075 0xac01d408b8116)))) (q (q (q (w 0x42e441803a8057 0xea08ccd730075 0x72401d411f8bae 0x45e08b803a824b) (w 0xea072c0e50075 0x3fc01d40f381e6 0x10e021803a81ff 0xea095cb950075)) (q (w 0x63401d40d981b2 0xe601c803a825b 0x2f2018c00b0061 0x5c41a80cf1576) (w 0x14e42d2403b8062 0x227c25f821b0ff2 0x1c10e87d70076 0xc400b8835007a))) (q (q (w 0xee01888a9115e 0x22842b6803d1b7d 0x85c40b803b0263 0xf4003821b0ff2) (w 0xee0188017106a 0xf2c2e78b770c71 0x1e9c45780970b32 0x12dc26388ab052a)) (q (w 0xef44ca85750ae6 0x33c4a584f1179e 0x1f5c10b88171146 0x1c10d87f9043a) (w 0x1d9400b8835007a 0x158c08885190f5a 0x4c4018803b0bce 0x86c3fc8217102e))))) (q (q (q (q (w 0x5c41a803d000e 0x252c106403b8062 0xec44f821b0ff2 0xf4003821d0fae) (w 0x1e0188017106a 0x146438d800b03e1 0x21340038839002f 0x1ba018c007002a)) (q (w 0x100c50e403b8016 0x1f6c0668da904c6 0x112425b84c905f6 0x17442fc85ff086e) (w 0x84c094867e812f 0xe02066c0370162 0x98c537867500be 0x5fc0be8115019a))) (q (q (w 0x25c14b86c902c6 0x147c3c9870b0d2a 0x232c1a4851905ae 0x22c442d88d111aa) (w 0x2aec0188007002a 0x234039405f892a 0xbec4d1825904c6 0xb5c41881bb0e16)) (q (w 0xb6018802d0692 0x4a44f681631335 0xe3c16b84fb0d3a 0x2c01640978692) (w 0xb6018805500be 0x1a8c12c82fb00e5 0x17e16b870b15b2 0x2a64039c21301e5)))) (q (q (q (w 0x182066c08d00be 0x1a942fc80a10bfe 0x2e1c00e8057052e 0x98c31489890702) (w 0x125406683071316 0x14643c9871b0692 0x2c16b870b0de2 0x24a448f801b105a)) (q (w 0x236443d89151206 0x5402a802d118a 0x6e55d8031000e 0x23542d3803b1191) (w 0x7600388cd11a2 0x23040ba803b1169 0x1f7a016c8b9117a 0x30c418985b700de))) (q (q (w 0x22411c8b2b00ea 0xbec02f806d0092 0x18cc41881bb0116 0x14643d6838f0bce) (w 0xb5c38589a304b2 0x7401680970692 0x6e00d80310bce 0x17c18980890fd9)) (q (w 0xaa4609401d8d46 0x24542f38633003a 0x2c16b869d1252 0x1c00d88c511b2) (w 0x6f440d401b8062 0xecc38a875b1b46 0x232c1a480b102c6 0x1c4588d75006e)))))) (q (q (q (q (q (w 0x2fac1e0401d809a 0x1cc6be8cab0596 0x7c4390876904aa 0xde0b180b0805b) (w 0xe411585510286 0x1c45b802d1666 0x1d5c026860b01b2 0xa5c00e81f10e36)) (q (w 0x22c4d6843f0c5e 0x6c55d80b90016 0x4a401b402d8062 0xb41a48bbd025a) (w 0xe3c0f8871b13ce 0xa5c00e808d0016 0x22c4d6843f0c5e 0xc400d8abb0172))) (q (q (w 0x31a40de882c803b 0x116448181e90162 0x134046801d118a 0xa5c4d6843f0116) (w 0x6c55d80b90c5e 0x23c0f5401d8062 0xb63648163015e 0x22c00388b11aea)) (q (w 0x137c05c862f052e 0x2c0d940379576 0xc400d801d006e 0x7400b80368073) (w 0xb200bc0310036 0x137c01c801708b2 0x18bc0458297003a 0xc455d801b0172)))) (q (q (q (w 0x1bbc06d87d8802f 0x32d400581451956 0x231446088bd0a32 0x6e00389c11162) (w 0x12ca00bc017004d 0x1354059801d8176 0xc612c8d46805b 0x11c408b813d1399)) (q (w 0x16dc2d88644806f 0xee0b181008073 0x11c43ec89d10249 0x22c466d84690422) (w 0x3fa024c1ed000e 0x864075404d801e 0x15e06e883880ab 0xda02fc19709a1))) (q (q (w 0x1ff401bc04b0426 0x32a430b85391036 0x23542d388c91196 0x13546d4404b91b2) (w 0x1c024818280c3 0x14bc2e880348093 0x20dc56a80e31092 0x1c00a884d108a)) (q (w 0x6c01ac00b002e 0x4a408d80b08037 0x2a40ae82590702 0xd2400b82d70e16) (w 0x14ac058406d811a 0xa5c0e286c902c6 0x5c046806d01c2 0x17ac2b3818e80db))))) (q (q (q (q (w 0x147c52085a70dda 0x23c40e7891880df 0x1e4c3b28921124a 0x290401f40738a32) (w 0x6ec48f403f8a3e 0xfc2b3804280eb 0x1bc03980750b56 0xd400d834900da)) (q (w 0xa4201fc007002e 0xe34481853b080a 0x2f9425e8c1b0cbe 0xe428c8765014e) (w 0x2904322864909fa 0x44430383490a3e 0x1be03a85ab0ac6 0x193c367801912e5))) (q (q (w 0x24a460988f30b3a 0x1d94021860700de 0x158c08886950a32 0x16ac322864909fa) (w 0xd2428f8a4100ea 0x1b401f804b00e6 0x6c01a8017000e 0x49c48d40198016)) (q (w 0x7c421586648037 0xb5c34e85190e36 0x1e8a01ac349002e 0xfe08786d50696) (w 0x1c458867d1181 0x10e00c85190e36 0x1e6c61f862316d5 0x234446a88d30dda)))) (q (q (q (w 0x12c62d89208097 0x158c08880190086 0xb5c378851f0d2a 0xd2430a8007002e) (w 0x9c00580190086 0x10e0f889288033 0x3252025c63311a9 0x3c02a810b1a1a)) (q (w 0x20e400c88b1002e 0x2c2007c007002a 0x6d202ac08d0122 0x14bc65c88d10dda) (w 0x15446484bf0b4a 0x2b645de82590252 0xb5c38588b10692 0x5c28f8a410d2a))) (q (q (w 0x322c051406d800e 0x169202bc00700ae 0x15c46484bf010e 0x5441c88d900da) (w 0x1c2c00787db1162 0x64168801705ae 0x1544644057800e 0x14e40948259041a)) (q (w 0x34343fe867f15b2 0x3c3ed8057006e 0x5c16882d70e16 0x6400a883911b2) (w 0x2c00388b10692 0x40c458400f804e 0x1c00b88d3001e 0x270460d800f804e))))))) (q (q (q (q (q (q (w 0xd200cc049000e 0x3c0058007002a 0x3a00cc0270032 0x40c013400f823a) (w 0x3c00c8925118a 0x1782007c00b002e 0x21405640178bba 0x20d200cc2d7130a)) (q (w 0x560038015001e 0xd600a800f019d 0x3c44d803d0c35 0x8f201bc035000e) (w 0xd405e80a900be 0x7625b801c8093 0x10fc2f885ff0bc9 0x34341d340559446))) (q (q (w 0x78c10a82130fae 0x3c003889b0372 0x5540db83c080af 0x31f41ef856d02e2) (w 0x1c6c2b887690d8a 0x745eb405f8a32 0x17c40b80570b2e 0x2264003889b006e)) (q (w 0xd445788a310a6 0x3c00a80491142 0x1c1c01d87f8803b 0x1c44d8aed0eb2) (w 0x1c6c00788af1132 0xd7a01dc0350a32 0x165c5eb84b710c6 0xec024c519115e)))) (q (q (q (w 0x5401b801d1152 0x7600780071136 0x1c6c00e80b30e0d 0x1c44d80150a32) (w 0x1c1a00ec035001e 0xb628c871b005a 0x104c296802f0969 0x1242d2852f1a12)) (q (w 0x15425b84cd017e 0x2e6c0168bcf1152 0x226c2b1801d0222 0xdc01a800f000e) (w 0x76007803d002a 0x31f4016c3990561 0x2284579881707be 0x17cc6468477087e))) (q (q (w 0x2d0c4548bcf16d6 0x15ec38d87990172 0x227c45388af0a32 0x1c44d889910a6) (w 0x7455d8037001e 0x9c0008015006a 0x1cca003c3a90003 0xa1400085df03f2)) (q (w 0x34408c80830016 0x40208abb0182 0x23545ab88d8801f 0x2d417d83bf002b) (w 0x10400780090bbe 0x455d80d10bfe 0x3c1df88d0801f 0x146416b8793130a))))) (q (q (q (q (w 0xefc000400f8002 0x1074331853a803b 0x52c0c285750ae6 0x277c4988ca915c2) (w 0x378c63b8d0d1892 0x1d943c9874707be 0xf6428c857b0e36 0xf1c21f84611912)) (q (w 0x2aec06885fd0bfe 0x400783d90082 0x229c0f8891e801f 0x12dc10485a4805f) (w 0x10fc2018067095a 0x4bc0fd80f10ba2 0x233446a88d10dda 0x14643c988d311b2))) (q (q (w 0x12542bd879912ea 0xde1e38000806b 0x10fc4b686190fcd 0xd5c25b84ad0256) (w 0xe4454e85670bd6 0x1d944ea8a190c3a 0x201dc0010a32 0x10c455403d876e)) (q (w 0x12628c871b0087 0xa5c01a803d0076 0x19ea01dc00f003a 0x1b3c570849d0d3e) (w 0x4bc464881b03f6 0x233446a88390dda 0x1d9446c889b10b6 0x25d416b89850a32)))) (q (q (q (w 0x2b840e540558af6 0x2dc2ff8a9d0ace 0x286401785190eca 0x1241db85190e36) (w 0xdc02a8001052e 0x7401d8073052e 0xdc644402f801e 0xbe00e802f0077)) (q (w 0x145439d80830d3d 0x84078843d0812 0x2344376881b03f6 0x226c42d88d51072) (w 0x25d416b898511a6 0xc202bcc890af6 0x22a43eb843d00c6 0x378c1c78145114e))) (q (q (w 0x146438d805707be 0x74644857b12ea 0xc600080fd092a 0x19ec16486e7054d) (w 0x17445708521086e 0x15440d805d01e2 0x20e446888c90b4e 0x1d9446c88cd11aa)) (q (w 0xb5c4c285190f26 0x1c644857b0e8e 0xc441cc8b9880ab 0x180c6098c1b03e2) (w 0x15e28c871b0b6a 0x9402b89df0395 0x174421e8a3b1266 0x15ec4ba85190f26)))))) (q (q (q (q (q (w 0xf0c5d340258b56 0x34f407287ed0132 0x23dc4268163033e 0x15e00083c501ea) (w 0x1c6c02b8025035d 0x10c16b89850a32 0x1cc02a85190e36 0x9600083c71912)) (q (w 0x268433d8853153d 0x1464078838f0732 0xf1c01880248087 0x4007801d005e) (w 0x2540018a4a801f 0x9600087d50772 0x2017c3c30001 0x68400040418082))) (q (q (w 0x17e0cf800080af 0x2033c19d0001 0x61c000406d8332 0x1d60ca800080df) (w 0x2042c18b0001 0x27400040878772 0x20604080008113 0x2045c3b50001)) (q (w 0x2804000408d878a 0x2464488000811f 0x204bc5230001 0x1c2054095812a) (w 0x27658f80008133 0x2050cb1d0001 0x1c49a40a3814a 0x29e05a8000814b)))) (q (q (q (w 0x2056ccdd0001 0x32c00040b1834a 0x2e606a8000816b 0x205dc0d70001) (w 0x33f400040bd8572 0x32e2ef80008183 0x2066c0ef0001 0x1f5400040cf81ea)) (q (w 0x35607e800081a3 0x206bc1050001 0xac00040d981d2 0x36e00385b88057) (w 0x1b8a000c0ab0001 0x1c1a740ab800e 0x1e003805a81bb 0x1922027c04f0191))) (q (q (w 0x4d407b80f91686 0x3e007802680b7 0x440608d7d1721 0x3c06b80d9005e) (w 0x115450c82608183 0x3040228123068e 0x2e442b040c1801e 0x37441c5846b1afa)) (q (w 0x3040408041005e 0x20601e800f01b2 0x2e2060cd7b123d 0x47a05cc00f1576) (w 0x13c2b280c30952 0x21c08680df0022 0x364065802501a2 0x304c0178b18804b))))) (q (q (q (q (w 0x35f403c82fb01b2 0x20405c8025014e 0x2022007c013001e 0x2cc468681f704ee) (w 0xb54297803301a6 0xc08386f50a5a 0x20c031833b0956 0x17f406880cb003a)) (q (w 0x2bdc0668001016a 0x39a000cabb0082 0x19403f84010912 0x18c5f380470a16) (w 0xf7c09083831a1a 0xdc01780490162 0x22416b8723012a 0xa5c00e80350116))) (q (q (w 0xe06b800f0002 0x960228dcd01d9 0x254012800b0005 0xd2001c00f0002) (w 0xbec14b801d1826 0x7401d80010006 0xc01b80308007 0x10c48140018002)) (q (w 0x2ec40c284bd15c2 0xf7c0248c4918ee 0xb5c39180370c4e 0x1d6c28c87930eca) (w 0x1e64039879d0ae2 0x7414b80038af6 0x404a8abb0146 0x292012c00b001e)))) (q (q (q (w 0x378c63b839900ba 0x189c1f083df0586 0xe4039800300aa 0xdc19d82711912) (w 0x21c065808d0022 0x7401280cf01a2 0x1c8c4c287491482 0x28c16b85710a3e)) (q (w 0x2aec00780950002 0x16409a86a88003 0xd5c4e285510b42 0x322c40d80211aee) (w 0x232c42d883911a2 0x1d9416b89851136 0xe2b8875b0a32 0x228440b809702d5))) (q (q (w 0x7c431388531146 0xb5c39180370006 0x4600e84950007 0x4446a8de30cf1) (w 0x15b40b54011803a 0x21ec48a8037105a 0x213446c89030043 0x4c007801d0022)) (q (w 0x7c404b88a08023 0xdc0018ae11916 0x14643b282d70e46 0x600080268007) (w 0x1c8c45581f111a9 0x227a001c2d70006 0x9645388a1191a 0x2aa018cac10145))))))))) (q (q (q (q (q (q (w 0x168409b805d00b6 0x22bc47b80c11206 0x1cc0018929109a 0x1d2416b898502c6) (w 0x29042bd87990ae2 0x4455d80310a3e 0x9c00e800f0002 0xdc40b40018026)) (q (w 0x4612880aa8007 0xa32018c0db1071 0xbc5da804f0bc6 0x364020862f0176) (w 0x1632019c00f0002 0x240c4658035871e 0x2f4401b8c8a8073 0x17fc35a85e5096e))) (q (q (w 0x234c09780b7087e 0xd614b803511a2 0xe401a802111b1 0x35dc07d804e8043) (w 0x36416b8985005e 0xe401080d5023a 0x12dc04b8bd08043 0x17fc21f86b50bca)) (q (w 0x15ec3cc85ef0be6 0x2941858c12806b 0x258c01a83df0732 0x1f5c00c82d70e46) (w 0x22bc4508b431136 0x13401088a31152 0xcc00e800f04a6 0x13403e80270002)))) (q (q (q (w 0x7446540198002 0xb1404c4021801e 0x32341a2809b04a2 0x234c376844717b6) (w 0x8444d88c911a2 0x15ec3cc82d7130a 0x860198019001e 0x4201ac0391141)) (q (w 0x111c1a2809b0182 0x163463b838f1516 0x15ec3cc82d7130a 0x2ec40014011806a) (w 0xd400888a9113e 0x15c43ad801d0042 0xe0198019001e 0xb143c5813f0265))) (q (q (w 0x111c34185ed0212 0x20f45128c8d0d9e 0x21144268847107e 0x1d943cc80031082) (w 0x187c00785190af6 0x9c01980190002 0x234a000c02b0026 0x9445440038f3a)) (q (w 0x17c02b8738801f 0x136c08986748023 0x186c00088d11136 0xa5c01b8c890002) (w 0x162440d4019803a 0x236442d88cd1196 0xdc644824f0c36 0x7400c80218002))))) (q (q (q (q (w 0x1ec05484da8033 0x2c14b808d0c36 0x7400080190042 0x8631984da8033) (w 0x10da003c00703ad 0x98c04185cb12aa 0x236444d86750ba2 0x14643c9861b11a2)) (q (w 0x17fc025857b12ea 0x1302010c0210bf2 0x17fc00a4007800e 0x226c00382df0bf2) (w 0x1a6c12785e711a2 0x8c428c87931b2a 0x455d80210c36 0x234a00ac019003a))) (q (q (w 0x234446c889b0a2e 0x12c2bd89750c36 0x2c00e8001002a 0xcfc1c2837a802b) (w 0x1c1c05784d68033 0x1464609871b05f6 0x740628abb0002 0x32e2010c001002a)) (q (w 0x4dc087833f0c9e 0x16b40d5807700b6 0x234c3cd82630bb2 0x236444d885b119a) (w 0x15ec4ba883911a2 0x2f82012c51f1482 0x428c871b03e2 0x268c1a5851a8057)))) (q (q (q (w 0x21bc49289090efa 0x6ac25a885e8067 0x1c4c20185b3087e 0xcc2d585ad0882) (w 0x19d44c48083013e 0x26fc00c857b13b6 0x16cc08740338a3e 0x16c09b83010882)) (q (w 0x1a6c2608629000e 0x26fc00c8a410ae2 0x304a003c2310a3e 0x1e019800705be) (w 0x4dc087851b05d1 0x9c41bf834b0efa 0x241c1c789a31062 0x21ac482891f1232))) (q (q (w 0xb440158019000e 0x147c4df857b13b6 0xb41ef402b8002 0x2dc38984771826) (w 0x1a2a016c5190e36 0x374322403385ba 0x1409d864f0df2 0x130402d8023021e)) (q (w 0x290428c871b05be 0x22a415188530a3e 0xcc2e485d90b9a 0x25d45a182d71146) (w 0xb434588a70af6 0x229c5a188af1152 0x416b802b10a6 0x840128253000b)))))) (q (q (q (q (q (w 0x560008015003a 0x19d413d829b002d 0x2c00a40178c52 0x10740294015805e) (w 0x15ec4ed82e48043 0xae01e862e804b 0x19f4468402d9576 0x18cc06240339236)) (q (w 0x4016801d006b 0x174c0294037802a 0x172201ccc930b5a 0x21cc00d8ab90042) (w 0x6e131857b12ea 0x217c64980210b59 0x214412402191e2 0x23ec39c85510ada))) (q (q (w 0x12c44a78011087e 0x7401984d50a4a 0x58c00088ef0fca 0xce0d585ac8023) (w 0x1e131800711a5 0x12cc02984d50fa1 0x324c2d68403083a 0x98c2bd8975000e)) (q (w 0x861318020800f 0xee118819b10b5 0x234a01cc2630071 0x6c01d803918b6) (w 0x4400e8021000e 0x31c0eb80830126 0x1c6c0b185a11b0e 0xb5c4c286f10a32)))) (q (q (q (w 0x147c34a85710eb6 0x9f401f40078002 0x7c16f88310d46 0x147c34a8c931482) (w 0x98c00c80330536 0x732008c2d70e16 0x268c1bf834b0046 0xc1c3be8017071e)) (q (w 0x1bc400c801105ce 0xcc15182d70e16 0x147c34a8c93083a 0xc4008c2630b5a) (w 0x20bc4208847144a 0x400a8007108a 0xbc0024007806e 0x444d8c5b1156))) (q (q (w 0x740038835006e 0x8e406540058026 0x2b403580a0800f 0xd4000400d801a) (w 0x1a402840138016 0x14065800700e2 0x5e2de8804802b 0x665e280290ffd)) (q (w 0x2ea41c68c8d100d 0x6400b826306fe 0x44416b870b001e 0x2f4003400f8ac6) (w 0x50c0074017800a 0x1a400181eb0252 0x40658007052e 0x158c0888017000a))))) (q (q (q (q (w 0x306c0624003802a 0x14001800d1a1a 0xc1469940038002 0x20c062802505d2) (w 0xa5c0a483ef03d6 0xb5c37880090196 0xe00180050002 0x7aa003cd0d1835)) (q (w 0x1c1c05980610a56 0x416b8723018a 0xe0098003000a 0x1d6c01589e30f21) (w 0x288411e89cb0ae2 0x1bc0368163011e 0x4a004c06700ea 0x1c1a006c003005a))) (q (q (w 0x1e7c469400f9646 0x4200ac8c91196 0x3c00340118b56 0x5400482d70e46) (w 0x19c03785710eb6 0x4c000800d02c6 0x1e42003c0050006 0x8b44838011005a)) (q (w 0x1c641228249048e 0x4c0008091013a 0x14001807500da 0x12d4016846c8003) (w 0x405f84130906 0x14001806700da 0x740058013000e 0x4e)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h48 h55 h59 h61 h91 h94 h95 h97 h107 h112 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u43 := (R u107 Z2170 107)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have good : Claims4 f s2522281 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3930,(R u1 Z8 1),(R u1 Z8 1)⟩,Z788,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2756⟩,⟨⟨(R Z298 u66 66),Z4018,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z997 82),(R u34 Z1922 34),Z3317⟩,⟨⟨(R u65 Z440 65),(R Z4130 u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1187,(R u34 Z2131 34),Z3572⟩,⟨Z643,(R (R Z1367 u31 31) u59 59),(R u126 Z2365 126),Z3801⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3953,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,(R u34 Z1811 34),Z2871⟩,⟨⟨Z322,(R Z4040 u91 91),Z322,Z322⟩,Z1038,(R Z1982 u55 55),Z3359⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,Z1214,(R u123 (R u107 Z2204 107) 123),Z3618⟩,⟨Z664,Z1437,(R u48 Z2458 48),Z3839⟩⟩,⟨⟨⟨Z172,Z3973,Z172,Z172⟩,(R u18 Z894 18),Z1854,Z2932⟩,⟨⟨Z345,Z4061,Z345,Z345⟩,Z1075,Z2021,Z3445⟩,⟨Z543,Z1241,(R (R Z2275 u112 112) u124 124),Z3665⟩,⟨Z704,(R u94 Z1532 94),Z2598,Z3882⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3994,(R u65 Z221 65),(R u65 Z221 65)⟩,Z934,Z1892,Z3089⟩,⟨⟨Z399,Z4093,Z399,Z399⟩,Z1135,Z2064,Z3521⟩,⟨Z617,(R u18 Z1303 18),(R (R Z2326 u111 111) u125 125),Z3749⟩,⟨(R Z771 u95 95),(R (R Z1630 u30 30) u31 31),Z2673,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u48 Z792 48),(R Z1768 u43 43),(R Z2779 u62 62)⟩,⟨⟨Z305,Z4024,Z305,Z305⟩,(R u82 Z1007 82),(R u98 Z1938 98),Z3321⟩,⟨⟨(R u65 Z447 65),Z4143,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1192,(R u34 Z2137 34),Z3578⟩,⟨Z648,Z1398,(R u63 (R u48 Z2385 48) 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3957,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z827 u112 112),(R u98 Z1826 98),(R Z2881 u55 55)⟩,⟨⟨Z330,(R Z4045 u91 91),Z330,Z330⟩,Z1046,Z1988,Z3385⟩,⟨⟨Z512,(R Z4163 u124 124),Z512,Z512⟩,Z1218,(R u123 (R u107 Z2212 107) 123),Z3633⟩,⟨Z671,Z1447,Z2488,Z3849⟩⟩,⟨⟨⟨Z185,Z3977,Z185,Z185⟩,(R u82 Z903 82),Z1867,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z349,Z4067,Z349,Z349⟩,(R u18 Z1089 18),(R u48 Z2031 48),Z3462⟩,⟨(R u107 Z556 107),Z1248,Z2285,Z3686⟩,⟨(R u94 Z713 94),(R u94 Z1538 94),(R (R Z2616 u55 55) u59 59),Z3886⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4004,(R u65 Z232 65),(R u65 Z232 65)⟩,Z938,(R Z1900 u97 97),(R Z3094 u59 59)⟩,⟨⟨Z403,Z4104,Z403,Z403⟩,(R (R Z1155 u31 31) u55 55),(R Z2086 u43 43),Z3536⟩,⟨Z621,(R u94 (R u82 Z1319 82) 94),(R u48 Z2330 48),Z3762⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z2710,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u48 Z797 48),(R u107 Z1781 107),(R u126 Z2787 126)⟩,⟨⟨Z310,Z4029,Z310,Z310⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z3327⟩,⟨⟨Z460,(R Z4147 u121 121),Z460,Z460⟩,Z1200,(R u98 Z2152 98),Z3593⟩,⟨Z653,Z1402,(R u63 Z2398 63),Z3823⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3962,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z2901⟩,⟨⟨Z334,Z4050,Z334,Z334⟩,Z1053,(R (R Z2008 u111 111) u119 119),Z3417⟩,⟨Z518,Z1225,(R u48 Z2235 48),Z3641⟩,⟨Z680,(R (R (R Z1471 u30 30) u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3861⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3982,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z910 82),Z1875,Z2981⟩,⟨⟨Z363,(R Z4073 u115 115),Z363,Z363⟩,(R u94 (R u82 Z1113 82) 94),Z2043,Z3488⟩,⟨Z590,Z1260,(R Z2300 u61 61),Z3703⟩,⟨Z724,(R u126 (R u94 Z1542 94) 126),Z2652,Z3898⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4008,(R u65 Z239 65),(R u65 Z239 65)⟩,Z970,Z1905,(R u63 Z3235 63)⟩,⟨⟨(R u1 Z411 1),Z4109,(R u1 Z411 1),(R u1 Z411 1)⟩,(R Z1176 u95 95),Z2097,Z3543⟩,⟨Z628,(R u94 (R u82 Z1332 82) 94),Z2338,Z3774⟩,⟨Z780,(R u34 (R u1 Z1669 1) 34),(R (R Z2724 u55 55) u61 61),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,(R u34 Z1800 34),Z2795⟩,⟨⟨Z317,(R Z4034 u91 91),Z317,Z317⟩,Z1025,Z1962,Z3335⟩,⟨⟨Z486,(R Z4153 u115 115),Z486,Z486⟩,Z1210,(R u98 Z2160 98),Z3613⟩,⟨Z658,Z1407,(R u48 Z2449 48),Z3830⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3966,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z341,Z4057,Z341,Z341⟩,Z1069,(R u48 Z2013 48),Z3432⟩,⟨(R Z534 u43 43),Z1234,(R u48 Z2242 48),Z3649⟩,⟨(R Z695 u30 30),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3986,(R u1 Z207 1),(R u1 Z207 1)⟩,Z917,Z1882,Z3084⟩,⟨⟨Z383,(R Z4077 u124 124),Z383,Z383⟩,(R u94 (R u82 Z1120 82) 94),Z2056,Z3495⟩,⟨Z613,Z1288,Z2311,Z3735⟩,⟨(R Z749 u31 31),Z1606,Z2656,Z3902⟩⟩,⟨⟨⟨Z277,(R Z4012 u121 121),Z277,Z277⟩,(R u18 Z981 18),(R u34 Z1912 34),(R u63 Z3271 63)⟩,⟨⟨(R u1 Z421 1),Z4126,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2119 34),Z3559⟩,⟨Z633,Z1355,(R u126 Z2361 126),Z3793⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),(R Z3923 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3933,(R u1 Z12 1),(R u1 Z12 1)⟩,Z789,Z1746,Z2757⟩,⟨⟨Z300,Z4019,Z300,Z300⟩,(R u82 Z998 82),(R u98 Z1932 98),Z3318⟩,⟨⟨(R u65 Z441 65),(R Z4131 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1188,(R u34 Z2132 34),Z3574⟩,⟨Z645,Z1394,(R u126 Z2374 126),Z3803⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3954,(R u1 Z103 1),(R u1 Z103 1)⟩,Z817,(R u34 Z1812 34),Z2872⟩,⟨⟨Z323,(R Z4042 u91 91),Z323,Z323⟩,Z1039,(R Z1983 u55 55),Z3372⟩,⟨⟨(R Z506 u66 66),(R Z4159 u121 121),(R Z506 u66 66),(R Z506 u66 66)⟩,Z1215,(R u107 Z2205 107),Z3619⟩,⟨Z665,(R (R Z1442 u91 91) u124 124),(R u48 Z2459 48),Z3841⟩⟩,⟨⟨⟨Z174,Z3974,Z174,Z174⟩,(R u18 (R Z900 u2 2) 18),Z1855,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z346,(R Z4062 u121 121),Z346,Z346⟩,(R u18 Z1077 18),(R u48 Z2025 48),Z3451⟩,⟨(R u107 Z545 107),Z1242,Z2276,Z3670⟩,⟨(R u94 Z705 94),(R u126 (R u94 Z1533 94) 126),Z2604,Z3883⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3998,(R u65 Z225 65),(R u65 Z225 65)⟩,Z935,Z1893,Z3091⟩,⟨⟨Z400,Z4095,Z400,Z400⟩,(R (R Z1151 u31 31) u55 55),Z2070,Z3522⟩,⟨Z618,(R u18 Z1308 18),(R Z2327 u125 125),Z3756⟩,⟨(R Z772 u111 111),(R Z1631 u31 31),Z2692,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3937 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u48 Z793 48),(R Z1770 u43 43),(R u126 Z2781 126)⟩,⟨⟨Z306,Z4026,Z306,Z306⟩,(R u82 Z1008 82),(R u98 Z1942 98),Z3323⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1196,(R u98 Z2145 98),Z3579⟩,⟨Z650,Z1399,(R u63 (R u48 Z2390 48) 63),Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3958 u121 121),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z829 u112 112),(R u98 Z1827 98),(R Z2883 u55 55)⟩,⟨⟨Z331,(R Z4046 u91 91),Z331,Z331⟩,Z1048,Z1997,Z3392⟩,⟨⟨Z513,(R (R Z4165 u121 121) u124 124),Z513,Z513⟩,Z1222,(R u123 (R u107 Z2216 107) 123),Z3635⟩,⟨Z672,Z1464,Z2499,Z3854⟩⟩,⟨⟨⟨Z186,(R Z3978 u121 121),Z186,Z186⟩,(R u82 Z906 82),Z1868,Z2965⟩,⟨⟨Z352,Z4069,Z352,Z352⟩,(R u82 Z1103 82),Z2034,Z3463⟩,⟨Z565,Z1251,Z2294,Z3688⟩,⟨Z715,(R u126 (R u94 Z1539 94) 126),(R (R Z2619 u55 55) u59 59),Z3895⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4005 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,Z949,(R Z1901 u97 97),(R Z3096 u59 59)⟩,⟨⟨Z404,Z4106,Z404,Z404⟩,Z1156,(R Z2088 u43 43),Z3538⟩,⟨Z622,(R u94 (R u82 Z1325 82) 94),(R u48 Z2331 48),Z3763⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2719,(R Z3915 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3942,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z804,(R u107 Z1790 107),(R u126 Z2788 126)⟩,⟨⟨Z314,Z4030,Z314,Z314⟩,(R u82 Z1012 82),Z1955,Z3328⟩,⟨⟨Z469,(R Z4148 u121 121),Z469,Z469⟩,Z1202,(R u98 Z2154 98),Z3594⟩,⟨Z654,Z1403,(R u63 Z2402 63),Z3826⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z335,Z4051,Z335,Z335⟩,Z1063,(R (R Z2009 u111 111) u119 119),Z3424⟩,⟨Z520,Z1226,(R u48 Z2236 48),Z3642⟩,⟨Z684,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3863⟩⟩,⟨⟨⟨Z194,(R Z3983 u91 91),Z194,Z194⟩,(R u82 Z912 82),Z1877,(R Z2990 u62 62)⟩,⟨⟨Z376,Z4074,Z376,Z376⟩,(R u82 Z1114 82),Z2044,Z3489⟩,⟨Z601,Z1267,(R Z2302 u61 61),Z3706⟩,⟨Z735,(R u126 (R u94 Z1545 94) 126),Z2653,Z3899⟩⟩,⟨⟨⟨Z244,Z4009,Z244,Z244⟩,(R u18 Z971 18),(R u34 Z1906 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z414 1),Z4110,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1177 u95 95) u119 119),(R u107 Z2103 107),Z3545⟩,⟨Z630,Z1343,(R u48 Z2342 48),Z3786⟩,⟨(R u48 Z781 48),(R u34 Z1719 34),(R (R Z2726 u55 55) u61 61),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3946,(R u1 Z92 1),(R u1 Z92 1)⟩,Z809,(R u34 Z1801 34),(R u126 Z2799 126)⟩,⟨⟨Z318,(R Z4035 u91 91),Z318,Z318⟩,Z1027,Z1965,Z3337⟩,⟨⟨Z489,(R Z4154 u115 115),Z489,Z489⟩,Z1211,(R u98 Z2161 98),Z3614⟩,⟨Z659,Z1412,(R u48 Z2450 48),Z3833⟩⟩,⟨⟨⟨Z139,Z3967,Z139,Z139⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1841 98),(R Z2911 u128 128)⟩,⟨⟨Z342,Z4058,Z342,Z342⟩,Z1070,(R u48 Z2016 48),Z3434⟩,⟨(R Z536 u43 43),Z1235,(R Z2247 u43 43),Z3651⟩,⟨(R Z697 u30 30),(R u94 Z1527 94),(R u98 (R u82 Z2583 82) 98),Z3875⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3987,(R u1 Z211 1),(R u1 Z211 1)⟩,Z922,Z1886,Z3085⟩,⟨⟨Z384,Z4079,Z384,Z384⟩,Z1129,(R Z2058 u112 112),Z3496⟩,⟨Z614,(R u18 Z1290 18),Z2320,Z3739⟩,⟨Z751,Z1623,Z2664,Z3903⟩⟩,⟨⟨⟨Z283,(R Z4013 u124 124),Z283,Z283⟩,(R u18 Z983 18),(R u34 Z1916 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u1 Z423 1),(R Z4127 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1182,(R u34 Z2122 34),Z3560⟩,⟨Z634,(R (R Z1363 u31 31) u59 59),Z2362,Z3794⟩,⟨Z785,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3934 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u48 Z790 48),Z1752,Z2763⟩,⟨⟨Z302,Z4020,Z302,Z302⟩,(R u82 Z999 82),(R u98 Z1936 98),Z3319⟩,⟨⟨(R u65 Z443 65),(R Z4141 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1190,(R u34 Z2134 34),Z3575⟩,⟨Z646,Z1395,(R u126 Z2375 126),Z3806⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3955 u115 115),(R u1 Z104 1),(R u1 Z104 1)⟩,Z820,(R u34 Z1813 34),Z2878⟩,⟨⟨Z328,(R Z4043 u91 91),Z328,Z328⟩,Z1043,(R Z1984 u55 55),Z3382⟩,⟨⟨(R Z510 u66 66),(R Z4160 u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1216,(R u123 (R u107 Z2210 107) 123),Z3620⟩,⟨Z666,(R (R Z1443 u91 91) u124 124),(R u48 Z2460 48),Z3847⟩⟩,⟨⟨⟨Z175,(R Z3975 u115 115),Z175,Z175⟩,(R u82 Z901 82),Z1862,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z347,(R Z4063 u124 124),Z347,Z347⟩,(R u18 Z1083 18),(R u48 Z2028 48),Z3456⟩,⟨(R u107 Z547 107),Z1245,Z2281,Z3680⟩,⟨Z706,(R u126 (R u94 Z1535 94) 126),Z2610,Z3884⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,Z936,Z1894,(R Z3092 u59 59)⟩,⟨⟨Z401,(R Z4097 u121 121),Z401,Z401⟩,(R (R Z1153 u31 31) u55 55),Z2074,Z3524⟩,⟨Z619,(R Z1311 u30 30),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨(R (R Z773 u95 95) u111 111),(R u94 Z1644 94),(R (R Z2697 u115 115) u124 124),(R Z3912 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3938 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u48 Z795 48),(R u107 Z1777 107),Z2782⟩,⟨⟨Z308,Z4027,Z308,Z308⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z3324⟩,⟨⟨(R u65 Z452 65),Z4145,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1197,(R u98 Z2148 98),Z3589⟩,⟨Z651,Z1400,(R u63 (R u48 Z2392 48) 63),Z3816⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3959 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z830,(R u98 Z1828 98),(R Z2884 u55 55)⟩,⟨⟨Z332,(R (R Z4047 u91 91) u121 121),Z332,Z332⟩,Z1051,(R (R Z2005 u111 111) u119 119),Z3397⟩,⟨Z515,Z1223,(R (R u107 Z2218 107) u111 111),Z3637⟩,⟨Z675,(R (R (R Z1469 u30 30) u31 31) u61 61),Z2511,Z3858⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3979 u124 124),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z907 82),Z1872,Z2968⟩,⟨⟨Z353,Z4071,Z353,Z353⟩,(R u94 (R u82 Z1107 82) 94),Z2040,Z3465⟩,⟨Z575,Z1254,(R Z2297 u61 61),Z3690⟩,⟨(R u94 Z716 94),(R u94 Z1540 94),(R (R Z2620 u55 55) u59 59),Z3896⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4006 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z965 u91 91) u115 115),(R Z1903 u97 97),(R u126 (R u94 Z3223 94) 126)⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,Z1158,(R u107 Z2091 107),Z3539⟩,⟨Z625,(R u82 Z1328 82),(R u48 Z2333 48),Z3764⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3916 u124 124)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z805,(R (R Z1795 u97 97) u115 115),(R u126 Z2793 126)⟩,⟨⟨Z315,(R Z4031 u121 121),Z315,Z315⟩,Z1021,Z1958,Z3331⟩,⟨⟨Z478,(R Z4149 u124 124),Z478,Z478⟩,Z1205,(R u98 Z2157 98),Z3595⟩,⟨Z656,Z1404,(R u48 Z2446 48),Z3828⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3964 u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z336,Z4053,Z336,Z336⟩,Z1064,(R (R Z2010 u111 111) u119 119),Z3427⟩,⟨Z524,Z1227,(R u48 Z2240 48),Z3644⟩,⟨(R Z692 u30 30),(R u94 Z1478 94),(R u34 (R u18 Z2560 18) 34),Z3864⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3984 u91 91),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z914 82),Z1880,(R Z2991 u62 62)⟩,⟨⟨Z377,Z4075,Z377,Z377⟩,(R u82 Z1115 82),Z2047,Z3491⟩,⟨Z606,(R (R Z1283 u91 91) u121 121),Z2307,Z3726⟩,⟨(R Z747 u31 31),(R u126 (R u94 Z1546 94) 126),Z2654,Z3900⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4010,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z972 18),(R u34 Z1910 34),(R u63 Z3269 63)⟩,⟨⟨(R u1 Z417 1),(R Z4111 u121 121),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2115 u97 97) u121 121),Z3546⟩,⟨Z631,Z1344,(R u48 Z2344 48),Z3787⟩,⟨Z782,(R u34 (R Z1729 u2 2) 34),Z2736,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3949,(R u1 Z99 1),(R u1 Z99 1)⟩,Z811,(R u34 Z1802 34),Z2802⟩,⟨⟨Z319,(R Z4036 u91 91),Z319,Z319⟩,Z1032,Z1971,Z3339⟩,⟨⟨Z492,(R (R Z4155 u115 115) u121 121),Z492,Z492⟩,Z1212,Z2166,Z3616⟩,⟨Z660,Z1413,(R u48 Z2453 48),Z3835⟩⟩,⟨⟨⟨Z141,Z3969,Z141,Z141⟩,(R u82 (R u65 Z866 65) 82),Z1850,Z2920⟩,⟨⟨Z343,(R Z4059 u115 115),Z343,Z343⟩,Z1072,(R u48 Z2019 48),Z3437⟩,⟨Z539,Z1236,(R u107 Z2253 107),Z3661⟩,⟨(R u94 Z700 94),(R u94 Z1528 94),(R u98 (R u82 Z2586 82) 98),Z3880⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3988,(R u1 Z212 1),(R u1 Z212 1)⟩,Z924,Z1887,Z3086⟩,⟨⟨Z387,Z4088,Z387,Z387⟩,Z1130,(R Z2059 u112 112),Z3500⟩,⟨Z615,(R u18 Z1297 18),(R (R Z2323 u111 111) u125 125),Z3745⟩,⟨Z752,(R (R Z1628 u30 30) u31 31),Z2665,Z3904⟩⟩,⟨⟨⟨Z287,(R Z4014 u124 124),Z287,Z287⟩,(R u18 Z985 18),(R u34 Z1917 34),(R u63 Z3273 63)⟩,⟨⟨(R u1 Z426 1),Z4128,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1184,(R u34 Z2125 34),Z3564⟩,⟨Z637,(R (R Z1364 u31 31) u59 59),(R u126 Z2363 126),Z3799⟩,⟨(R u48 Z786 48),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3935,(R u65 Z24 65),(R u65 Z24 65)⟩,Z791,Z1765,(R Z2778 u62 62)⟩,⟨⟨Z303,Z4022,Z303,Z303⟩,(R u82 Z1000 82),(R u98 Z1937 98),Z3320⟩,⟨⟨(R u65 Z446 65),(R Z4142 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1191,(R u34 Z2135 34),Z3577⟩,⟨Z647,Z1397,(R Z2377 u112 112),Z3809⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3956,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z826 u112 112),(R u34 Z1815 34),(R Z2880 u55 55)⟩,⟨⟨Z329,(R (R Z4044 u91 91) u115 115),Z329,Z329⟩,Z1044,Z1985,Z3384⟩,⟨⟨(R Z511 u66 66),(R Z4162 u121 121),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1217,(R u107 Z2211 107),Z3632⟩,⟨Z669,(R (R Z1445 u91 91) u124 124),(R u48 Z2461 48),Z3848⟩⟩,⟨⟨⟨Z184,Z3976,Z184,Z184⟩,(R u82 Z902 82),Z1866,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z348,Z4065,Z348,Z348⟩,(R u18 Z1088 18),(R u48 Z2029 48),Z3460⟩,⟨(R u107 Z551 107),Z1247,Z2283,Z3684⟩,⟨(R u94 Z707 94),(R u126 (R u94 Z1536 94) 126),(R (R Z2615 u55 55) u59 59),Z3885⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4003,(R u65 Z231 65),(R u65 Z231 65)⟩,Z937,Z1898,(R Z3093 u59 59)⟩,⟨⟨Z402,(R Z4099 u124 124),Z402,Z402⟩,(R (R Z1154 u31 31) u55 55),Z2083,Z3525⟩,⟨Z620,(R u82 Z1316 82),Z2329,Z3760⟩,⟨(R (R Z774 u95 95) u111 111),(R u94 Z1646 94),Z2700,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3940,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u48 Z796 48),Z1779,Z2783⟩,⟨⟨Z309,(R Z4028 u115 115),Z309,Z309⟩,(R u82 Z1010 82),(R u98 Z1944 98),Z3325⟩,⟨⟨Z455,Z4146,Z455,Z455⟩,Z1199,(R u98 Z2151 98),Z3591⟩,⟨Z652,Z1401,(R u63 Z2396 63),Z3817⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3961,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1829 98),Z2885⟩,⟨⟨Z333,(R (R Z4048 u91 91) u124 124),Z333,Z333⟩,Z1052,(R Z2006 u111 111),Z3412⟩,⟨Z517,Z1224,Z2223,Z3639⟩,⟨Z678,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3860⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3981,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z909 82),Z1874,Z2969⟩,⟨⟨Z356,Z4072,Z356,Z356⟩,(R u82 Z1109 82),Z2041,Z3467⟩,⟨Z588,Z1256,(R Z2299 u61 61),Z3697⟩,⟨Z719,(R u126 (R u94 Z1541 94) 126),Z2647,Z3897⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4007,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z967 u91 91) u115 115),(R Z1904 u97 97),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z406,(R Z4108 u115 115),Z406,Z406⟩,Z1161,(R u107 Z2094 107),Z3540⟩,⟨Z626,(R u94 (R u82 Z1331 82) 94),Z2336,Z3773⟩,⟨Z779,(R u34 (R u1 Z1668 1) 34),(R (R Z2722 u55 55) u61 61),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3944 u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,Z806,Z1799,(R u126 Z2794 126)⟩,⟨⟨Z316,(R Z4032 u124 124),Z316,Z316⟩,Z1023,Z1959,Z3333⟩,⟨⟨(R Z484 u2 2),(R Z4150 u124 124),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1208,(R u98 Z2158 98),Z3596⟩,⟨Z657,Z1406,(R u48 Z2448 48),Z3829⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3965,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z340,Z4055,Z340,Z340⟩,Z1065,Z2011,Z3428⟩,⟨Z529,Z1228,(R u48 Z2241 48),Z3647⟩,⟨(R Z694 u30 30),(R u94 Z1481 94),(R u34 (R u18 Z2561 18) 34),Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3985,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 (R Z916 u66 66) 82),Z1881,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨Z380,(R Z4076 u121 121),Z380,Z380⟩,(R u94 (R u82 Z1119 82) 94),Z2053,Z3493⟩,⟨Z612,(R (R Z1285 u91 91) u121 121),Z2309,Z3733⟩,⟨(R Z748 u31 31),(R u94 Z1547 94),Z2655,(R Z3901 u91 91)⟩⟩,⟨⟨⟨Z275,(R Z4011 u121 121),Z275,Z275⟩,(R u18 Z974 18),(R u34 Z1911 34),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨(R u1 Z420 1),(R Z4112 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1180 u95 95) u119 119),Z2117,Z3553⟩,⟨Z632,Z1349,(R Z2354 u62 62),Z3789⟩,⟨Z783,(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3951,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,(R u34 Z1810 34),Z2859⟩,⟨⟨Z320,(R Z4038 u91 91),Z320,Z320⟩,Z1037,(R Z1979 u55 55),Z3341⟩,⟨⟨Z497,(R (R Z4156 u115 115) u124 124),Z497,Z497⟩,Z1213,(R u123 (R u107 Z2199 107) 123),Z3617⟩,⟨Z663,Z1432,(R u48 Z2456 48),Z3837⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3971,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z890 18),Z1852,Z2922⟩,⟨⟨Z344,Z4060,Z344,Z344⟩,Z1074,(R u48 Z2020 48),Z3439⟩,⟨(R u107 Z542 107),Z1239,(R u107 Z2258 107),Z3663⟩,⟨Z701,(R u126 (R u94 Z1530 94) 126),(R u98 (R u82 Z2587 82) 98),Z3881⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3993,(R u1 Z213 1),(R u1 Z213 1)⟩,Z926,Z1888,Z3087⟩,⟨⟨Z388,(R Z4091 u115 115),Z388,Z388⟩,Z1132,(R Z2063 u112 112),Z3517⟩,⟨Z616,(R u18 Z1302 18),(R (R Z2325 u111 111) u125 125),Z3747⟩,⟨Z761,(R (R Z1629 u30 30) u31 31),Z2670,Z3906⟩⟩,⟨⟨⟨Z288,(R Z4017 u91 91),Z288,Z288⟩,(R u18 Z986 18),(R u34 Z1918 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u65 Z437 65),Z4129,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1185,(R u34 Z2128 34),Z3566⟩,⟨Z638,(R (R Z1366 u31 31) u59 59),Z2364,Z3800⟩,⟨(R u48 Z787 48),(R u98 Z1742 98),Z2753,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
