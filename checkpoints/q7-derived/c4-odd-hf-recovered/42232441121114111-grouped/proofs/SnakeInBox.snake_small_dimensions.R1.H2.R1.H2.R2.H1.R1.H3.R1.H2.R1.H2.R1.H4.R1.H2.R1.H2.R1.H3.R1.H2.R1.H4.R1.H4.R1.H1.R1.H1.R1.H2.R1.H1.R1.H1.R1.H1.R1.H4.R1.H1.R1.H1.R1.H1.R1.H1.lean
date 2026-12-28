import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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
private def s1831565 : Store4 := (node (node (node (node (node (lf 286739) (lf 1515673) (lf 1071986469458690250) (lf 286739)) (node (lf 6241361947) (lf 104466222612656) (lf 9372026984762097385646) (lf 6241361947)) (node (lf 10847144912193109418018) (lf 7449862223) (lf 3162383) (lf 10847144912193109418018)) (node (lf 62125695672361) (lf 69825498701903) (lf 3359079) (lf 62125695672361))) (node (node (lf 1695903) (lf 1548349) (lf 8389501005) (lf 1695903)) (node (lf 6375596055) (lf 13691822274) (lf 811091) (lf 6375596055)) (node (lf 128104984289445) (lf 131955422773452) (lf 3391779) (lf 128104984289445)) (node (lf 12282405043) (lf 1843297) (lf 3391859) (lf 12282405043))) (node (node (lf 1243008891927830546) (lf 12685058221) (lf 62129856929895) (lf 1243008891927830546)) (node (lf 53328528777241) (lf 58829979607107) (lf 208915598639164) (lf 53328528777241)) (node (lf 3020251173) (lf 51133398278171) (lf 3506485) (lf 3020251173)) (node (lf 103915996881045) (lf 7181492323) (lf 3441023) (lf 103915996881045))) (node (node (lf 10330428896601853558792) (lf 12819325111) (lf 132507192090799) (lf 10330428896601853558792)) (node (lf 3557072931) (lf 7315628109) (lf 3187075) (lf 3557072931)) (node (lf 3288719399) (lf 68725718605853) (lf 3490121) (lf 3288719399)) (node (lf 31339772813353) (lf 131407277777095) (lf 131953610063926) (lf 31339772813353)))) (node (node (node (lf 1597603) (lf 34638576115739) (lf 1071985919098699946) (lf 1597603)) (node (lf 10805813403) (lf 103366442483872) (lf 1657386792662171728) (lf 10805813403)) (node (lf 127005338427555) (lf 13893198023) (lf 3293455) (lf 127005338427555)) (node (lf 132503030849709) (lf 15101321435) (lf 3506535) (lf 132503030849709))) (node (node (lf 5570207763) (lf 68723570860077) (lf 132507057873101) (lf 5570207763)) (node (lf 10805829783) (lf 6912860231) (lf 1859763) (lf 10805829783)) (node (lf 8560118009301034107016) (lf 14967054535) (lf 3424553) (lf 8560118009301034107016)) (node (lf 12550856883) (lf 123709890961617) (lf 3449251) (lf 12550856883))) (node (node (lf 98966516727957) (lf 16980091037) (lf 62129856897071) (lf 98966516727957)) (node (lf 1008894837821505688) (lf 120410416439491) (lf 16980345020) (lf 1008894837821505688)) (node (lf 7315365933) (lf 12765570287405265141786) (lf 3424567) (lf 7315365933)) (node (lf 846776247694688404) (lf 15504007331) (lf 1245208) (lf 846776247694688404))) (node (node (lf 7969822190145161560200) (lf 12819292335) (lf 140203907735727) (lf 7969822190145161560200)) (node (lf 3557138469) (lf 15906480331) (lf 3416479) (lf 3557138469)) (node (lf 7449468967) (lf 123709890977997) (lf 3277149) (lf 7449468967)) (node (lf 12416639157) (lf 1071984270166769830) (lf 1884262) (lf 12416639157)))) (node (node (node (lf 1376393) (lf 103916399648923) (lf 8389501035) (lf 1376393)) (node (lf 10805813397) (lf 15235326147) (lf 132507192107185) (lf 10805813397)) (node (lf 1035923583082487970) (lf 16040845519) (lf 3277079) (lf 1035923583082487970)) (node (lf 16174686381) (lf 14967070927) (lf 3342701) (lf 16174686381))) (node (node (lf 12013707411) (lf 11658617006051033448476) (lf 139104396091597) (lf 12013707411)) (node (lf 12819095707) (lf 15503843527) (lf 1900728) (lf 12819095707)) (node (lf 102816082665643) (lf 14899937430) (lf 3309867) (lf 102816082665643)) (node (lf 12550824083) (lf 1013431976714764448) (lf 3391869) (lf 12550824083))) (node (node (lf 1252030385236402194) (lf 1564735) (lf 61030076833871) (lf 1252030385236402194)) (node (lf 11208532131) (lf 981897982156300482) (lf 210015244632158) (lf 11208532131)) (node (lf 15906218155) (lf 122060556427418) (lf 3522875) (lf 15906218155)) (node (lf 11437260579666835947542) (lf 195720318304324) (lf 100066832859176) (lf 11437260579666835947542))) (node (node (lf 10404368998033204142098) (lf 17114325151) (lf 140203773485263) (lf 10404368998033204142098)) (node (lf 98967590576290) (lf 15906480325) (lf 3547567) (lf 98967590576290)) (node (lf 12819243183) (lf 139103053766813) (lf 3440993) (lf 12819243183)) (node (lf 1515703) (lf 16175145129) (lf 2080894) (lf 1515703)))) (node (node (node (lf 1679533) (lf 855787295844221082) (lf 68726792478765) (lf 1679533)) (node (lf 14832345237) (lf 1017924579749298371) (lf 1085498367919587504) (lf 14832345237)) (node (lf 10920688686960707141640) (lf 7583965261) (lf 3195163) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 140202699612319) (lf 3441009) (lf 3959857203))) (node (node (lf 801725406134829203) (lf 16980091067) (lf 1080994218401956012) (lf 801725406134829203)) (node (lf 14966841503) (lf 5436383241) (lf 15571026104) (lf 14966841503)) (node (lf 129205167022243) (lf 1777817) (lf 3375413) (lf 129205167022243)) (node (lf 11363464596172608782372) (lf 843875) (lf 3506557) (lf 11363464596172608782372))) (node (node (lf 12282224791) (lf 69823216705567) (lf 69826438291503) (lf 12282224791)) (node (lf 15235080355) (lf 5436448837) (lf 17114710238) (lf 15235080355)) (node (lf 12684992677) (lf 1810525) (lf 3547567) (lf 12684992677)) (node (lf 855785096552530070) (lf 1612349146651181126) (lf 1490998) (lf 855785096552530070))) (node (node (lf 120409073868947) (lf 140200551866527) (lf 9372026984762366017742) (lf 120409073868947)) (node (lf 56628003282983) (lf 6376005711) (lf 3244301) (lf 56628003282983)) (node (lf 12819226791) (lf 1135028616763637916) (lf 3391845) (lf 12819226791)) (node (lf 12416622761) (lf 13355938164705535475786) (lf 12416622761) (lf 12416622761))))) (node (node (node (node (lf 141841429446674) (lf 12416524441) (lf 1071986469458690218) (lf 141841429446674)) (node (lf 4093911069) (lf 104466222612640) (lf 9372022478413690945710) (lf 4093911069)) (node (lf 100616656707747) (lf 14027448519) (lf 3211535) (lf 100616656707747)) (node (lf 1369121227842879528) (lf 69825498701855) (lf 3408231) (lf 1369121227842879528))) (node (node (lf 1695919) (lf 33539064504365) (lf 8389500973) (lf 1695919)) (node (lf 6375858207) (lf 1671365) (lf 811059) (lf 6375858207)) (node (lf 6789194545579406164104) (lf 131956429430990) (lf 3227943) (lf 6789194545579406164104)) (node (lf 12550840499) (lf 53332690051105) (lf 3424627) (lf 12550840499))) (node (node (lf 99516071190675) (lf 12685058205) (lf 69826572574827) (lf 99516071190675)) (node (lf 1297054836638056472) (lf 12175328513094859710530) (lf 139104127525053) (lf 1297054836638056472)) (node (lf 7315234859) (lf 52232909905995) (lf 3522869) (lf 7315234859)) (node (lf 846777897163571364) (lf 6913024067) (lf 3473791) (lf 846777897163571364))) (node (node (lf 10330428900450345598984) (lf 12819325103) (lf 132507192058063) (lf 10330428900450345598984)) (node (lf 29140078370853) (lf 14027432139) (lf 3195139) (lf 29140078370853)) (node (lf 4228259887) (lf 68725987057741) (lf 3195211) (lf 4228259887)) (node (lf 31339772813337) (lf 1071984270166999238) (lf 1523770) (lf 31339772813337)))) (node (node (node (lf 13020446866) (lf 11584834534455804051498) (lf 1941613) (lf 13020446866)) (node (lf 10537361557) (lf 97322144410151951708749891) (lf 1657386792662171696) (lf 10537361557)) (node (lf 127005875298467) (lf 16040714443) (lf 3195157) (lf 127005875298467)) (node (lf 11879702697) (lf 123710025195679) (lf 3359083) (lf 11879702697))) (node (node (lf 1812127763) (lf 68723570860061) (lf 132507057873069) (lf 1812127763)) (node (lf 12819112095) (lf 13893165251) (lf 1851570) (lf 12819112095)) (node (lf 58827831861283) (lf 14967054487) (lf 3522857) (lf 58827831861283)) (node (lf 12282388643) (lf 123709890961569) (lf 3187075) (lf 12282388643))) (node (node (lf 1237015) (lf 139100905971885) (lf 69826572574799) (lf 1237015)) (node (lf 2885984291) (lf 129206509461699) (lf 139104060407996) (lf 2885984291)) (node (lf 11879686315) (lf 122610379350171) (lf 3359035) (lf 11879686315)) (node (lf 846777897163456660) (lf 15772442819) (lf 119856968712216) (lf 846777897163456660))) (node (node (lf 50031738724379) (lf 12819292319) (lf 140203773485287) (lf 50031738724379)) (node (lf 99517413531813) (lf 14832771277) (lf 3449251) (lf 99517413531813)) (node (lf 7449600047) (lf 139103322218715) (lf 3318163) (lf 7449600047)) (node (lf 101717107974313) (lf 1071983720075411622) (lf 1917034) (lf 101717107974313)))) (node (node (node (lf 147339658756124) (lf 105015911276715) (lf 7315742797) (lf 147339658756124)) (node (lf 12684894365) (lf 13624729795) (lf 132507057856689) (lf 12684894365)) (node (lf 1035927981531652258) (lf 8781650092566125297862) (lf 3408153) (lf 1035927981531652258)) (node (lf 16174686377) (lf 17114587355) (lf 3285391) (lf 16174686377))) (node (node (lf 10403111059) (lf 12685107381) (lf 139104396091565) (lf 10403111059)) (node (lf 14966579355) (lf 126457663250626) (lf 1769656) (lf 14966579355)) (node (lf 102815948431523) (lf 14497136790) (lf 3178801) (lf 102815948431523)) (node (lf 1482805) (lf 1013431976714698912) (lf 3416479) (lf 1482805))) (node (node (lf 12282175639) (lf 34638576148511) (lf 61030076833839) (lf 12282175639)) (node (lf 11476967587) (lf 1053955576194228418) (lf 210015244632126) (lf 11476967587)) (node (lf 11879686309) (lf 999920078253801626) (lf 3277117) (lf 11879686309)) (node (lf 11437233557518980268054) (lf 195720318304292) (lf 1376296) (lf 11437233557518980268054))) (node (node (lf 102814874558611) (lf 105015911309487) (lf 140203773485231) (lf 102814874558611)) (node (lf 1368103) (lf 15906611405) (lf 3383707) (lf 1368103)) (node (lf 11745452199) (lf 139103322218701) (lf 3490145) (lf 11745452199)) (node (lf 12416639145) (lf 131957033582760) (lf 128658296356966) (lf 12416639145)))) (node (node (node (lf 13691617436) (lf 855787295844155546) (lf 8389533805) (lf 13691617436)) (node (lf 14832607389) (lf 565315) (lf 1085498367919390896) (lf 14832607389)) (node (lf 10920724715757726105608) (lf 7584096337) (lf 3277083) (lf 10920724715757726105608)) (node (lf 3557187619) (lf 17114587343) (lf 3457393) (lf 3557187619))) (node (node (lf 29138736029715) (lf 139100906021045) (lf 1135037413930401964) (lf 29138736029715)) (node (lf 8191210140627843104918) (lf 180325276237832) (lf 2072701) (lf 8191210140627843104918)) (node (lf 837765199746654370) (lf 15101272217) (lf 3391797) (lf 837765199746654370)) (node (lf 11363464596172608782356) (lf 876643) (lf 3359103) (lf 11363464596172608782356))) (node (node (lf 819742003801809042) (lf 69823216672815) (lf 132507192090855) (lf 819742003801809042)) (node (lf 15235113123) (lf 7315529805) (lf 17114710206) (lf 15235113123)) (node (lf 15906218149) (lf 68725987057755) (lf 3490115) (lf 15906218149)) (node (lf 828762948696850582) (lf 1612349146651181094) (lf 119858981978166) (lf 828762948696850582))) (node (node (lf 837756402579759250) (lf 9371806279240076607646) (lf 9372026984762366017710) (lf 837756402579759250)) (node (lf 56628540153895) (lf 7449747535) (lf 3260685) (lf 56628540153895)) (node (lf 16040452263) (lf 1135030266232406172) (lf 3424613) (lf 16040452263)) (node (lf 12416622745) (lf 131407546245323) (lf 12416622745) (lf 12416622745))))) (node (node (node (node (lf 1335443) (lf 1531963) (lf 1071986469458493610) (lf 1335443)) (node (lf 4093878293) (lf 104466222547104) (lf 1974385) (lf 4093878293)) (node (lf 100617059377319) (lf 14966989007) (lf 3244303) (lf 100617059377319)) (node (lf 1369155862660497452) (lf 69825364451407) (lf 3424615) (lf 1369155862660497452))) (node (node (lf 13825851550) (lf 33539064504349) (lf 110016824881924623630434348) (lf 13825851550)) (node (lf 86441664369572614550798358) (lf 1630279) (lf 679987) (lf 86441664369572614550798358)) (node (lf 8560118005452542083208) (lf 6107586627) (lf 3375401) (lf 8560118005452542083208)) (node (lf 12148170915) (lf 1585320401457348688) (lf 3473779) (lf 12148170915))) (node (node (lf 99516339626131) (lf 16980091061) (lf 69826572574823) (lf 99516339626131)) (node (lf 15100813471) (lf 120410282221763) (lf 16980476124) (lf 15100813471)) (node (lf 4094042157) (lf 12765570287955625001034) (lf 3359031) (lf 4094042157)) (node (lf 846777897163571348) (lf 15772475619) (lf 3506559) (lf 846777897163571348))) (node (node (lf 119307280490633) (lf 12819325087) (lf 132507192058031) (lf 119307280490633)) (node (lf 3020234789) (lf 13758980293) (lf 3219847) (lf 3020234789)) (node (lf 7449468971) (lf 68725987057693) (lf 3359067) (lf 7449468971)) (node (lf 31339772715033) (lf 1071984270166999206) (lf 1785946) (lf 31339772715033)))) (node (node (node (lf 2751668233) (lf 11584834534455804051482) (lf 7584194667) (lf 2751668233)) (node (lf 12684861595) (lf 13356277955) (lf 13577312605488510795824) (lf 12684861595)) (node (lf 127005875364007) (lf 14966972615) (lf 3227925) (lf 127005875364007)) (node (lf 16174686383) (lf 17114603743) (lf 3391851) (lf 16174686383))) (node (node (lf 10134659219) (lf 68723570810925) (lf 139104127639757) (lf 10134659219)) (node (lf 14966595743) (lf 127007486173379) (lf 15638143161) (lf 14966595743)) (node (lf 10994736874783114616866) (lf 14564253847) (lf 3162411) (lf 10994736874783114616866)) (node (lf 12282388627) (lf 123709622460577) (lf 3219847) (lf 12282388627))) (node (node (lf 30238247673875) (lf 139100905971869) (lf 69826572574767) (lf 30238247673875)) (node (lf 6644129827) (lf 129207314800843) (lf 2089087) (lf 6644129827)) (node (lf 11611234469) (lf 122610245001371) (lf 3391803) (lf 11611234469)) (node (lf 34638307581975) (lf 15772442787) (lf 123155503644696) (lf 34638307581975))) (node (node (lf 50031738740763) (lf 17114325175) (lf 131407411994831) (lf 50031738740763)) (node (lf 94569275629730) (lf 15906513101) (lf 3482023) (lf 94569275629730)) (node (lf 11879702699) (lf 123709890977949) (lf 3375457) (lf 11879702699)) (node (lf 12416639157) (lf 16175145191) (lf 1966192) (lf 12416639157)))) (node (node (node (lf 1417373) (lf 105015911276699) (lf 7315742765) (lf 1417373)) (node (lf 14832378013) (lf 15235342531) (lf 132507057660081) (lf 14832378013)) (node (lf 26940786663461) (lf 6510223439) (lf 3424537) (lf 26940786663461)) (node (lf 1080961229026328744) (lf 14967070879) (lf 3375473) (lf 1080961229026328744))) (node (node (lf 12013723795) (lf 12685107373) (lf 1135039063399416012) (lf 12013723795)) (node (lf 12819095703) (lf 5436399685) (lf 15571026104) (lf 12819095703)) (node (lf 129205167038635) (lf 14899789974) (lf 3211569) (lf 129205167038635)) (node (lf 33538661834789) (lf 1013431976446263456) (lf 3441021) (lf 33538661834789))) (node (node (lf 10671546515) (lf 69823216705591) (lf 69826438324303) (lf 10671546515)) (node (lf 15235063971) (lf 1053962173263995074) (lf 210015244501054) (lf 15235063971)) (node (lf 12685025453) (lf 120960977551514) (lf 3277119) (lf 12685025453)) (node (lf 105015642742935) (lf 195719646969892) (lf 131952670539816) (lf 105015642742935))) (node (node (lf 120409073885339) (lf 140200551866551) (lf 140203773452495) (lf 120409073885339)) (node (lf 30239321546787) (lf 8707854109071898132676) (lf 3178765) (lf 30239321546787)) (node (lf 12819226795) (lf 139103322218653) (lf 3514795) (lf 12819226795)) (node (lf 12416622761) (lf 1925227) (lf 131957099724906) (lf 12416622761)))) (node (node (node (lf 148439304618014) (lf 846779546229620890) (lf 68727060930637) (lf 148439304618014)) (node (lf 6375596059) (lf 630853) (lf 1085498367650955440) (lf 6375596059)) (node (lf 10920724719606218129416) (lf 132506252353741) (lf 3473695) (lf 10920724719606218129416)) (node (lf 3557187603) (lf 17114587295) (lf 3482023) (lf 3557187603))) (node (node (lf 29139004465171) (lf 139100906021037) (lf 1135039063399170220) (lf 29139004465171)) (node (lf 1318945) (lf 1663051) (lf 208915598770268) (lf 1318945)) (node (lf 1053937981860438178) (lf 1794139) (lf 3424565) (lf 1053937981860438178)) (node (lf 11363446580124630417428) (lf 811075) (lf 3383707) (lf 11363446580124630417428))) (node (node (lf 13745439023113) (lf 69823216672799) (lf 140203907735787) (lf 13745439023113)) (node (lf 1351717) (lf 6241755205) (lf 17114579134) (lf 1351717)) (node (lf 15906349229) (lf 53332555816989) (lf 3375433) (lf 15906349229)) (node (lf 855785096552431766) (lf 1612349146650951718) (lf 123157516910646) (lf 855785096552431766))) (node (node (lf 981871590655615122) (lf 12819308721) (lf 8855513644349823500462) (lf 981871590655615122)) (node (lf 56628540137507) (lf 7449731147) (lf 3293453) (lf 56628540137507)) (node (lf 16040583343) (lf 1826911) (lf 3457381) (lf 16040583343)) (node (lf 12416524441) (lf 131407546245291) (lf 12416524441) (lf 12416524441))))) (node (node (node (node (lf 1597587) (lf 34638710399003) (lf 1062978719843958954) (lf 1597587)) (node (lf 6241624093) (lf 104465954111648) (lf 62129856946225) (lf 6241624093)) (node (lf 127005875314855) (lf 16040730831) (lf 3260687) (lf 127005875314855)) (node (lf 11879702701) (lf 69825364451359) (lf 3457383) (lf 11879702701))) (node (node (lf 1812111379) (lf 68723570860085) (lf 139104396091627) (lf 1812111379)) (node (lf 10805829787) (lf 6912794691) (lf 203416228479026) (lf 10805829787)) (node (lf 8560118009301034123400) (lf 6107586579) (lf 3408169) (lf 8560118009301034123400)) (node (lf 12148170899) (lf 1585320401457348640) (lf 3252619) (lf 12148170899))) (node (node (lf 85772108734610) (lf 16980091053) (lf 62129856897103) (lf 85772108734610)) (node (lf 15100813465) (lf 129207314784459) (lf 16980476092) (lf 15100813465)) (node (lf 4094009381) (lf 12765570287955625000986) (lf 3408183) (lf 4094009381)) (node (lf 828761849185206420) (lf 15504007363) (lf 3539327) (lf 828761849185206420))) (node (node (lf 119309428007061) (lf 17114325179) (lf 140203907735759) (lf 119309428007061)) (node (lf 3557105701) (lf 14832738507) (lf 3227907) (lf 3557105701)) (node (lf 4228243495) (lf 12839366271999406604316) (lf 3391835) (lf 4228243495)) (node (lf 31339638497305) (lf 1044962122311188646) (lf 1835104) (lf 31339638497305)))) (node (node (node (lf 1245321) (lf 11584825526706189451290) (lf 68727060930667) (lf 1245321)) (node (lf 14832345243) (lf 13624713411) (lf 1657386792527724592) (lf 14832345243)) (node (lf 819750800968704162) (lf 16040714439) (lf 3277077) (lf 819750800968704162)) (node (lf 11879686313) (lf 15101321375) (lf 3506539) (lf 11879686313))) (node (node (lf 10403094675) (lf 68723570810909) (lf 139104127639725) (lf 10403094675)) (node (lf 10671579287) (lf 15503777987) (lf 1900760) (lf 10671579287)) (node (lf 10994736881380318609451) (lf 14899937478) (lf 3195179) (lf 10994736881380318609451)) (node (lf 12550824099) (lf 1013431976714764496) (lf 3375485) (lf 12550824099))) (node (node (lf 30238650343447) (lf 9298010295745849426076) (lf 69826438324327) (lf 30238650343447)) (node (lf 87650737709102135901454371) (lf 129207314768067) (lf 69826438225983) (lf 87650737709102135901454371)) (node (lf 12684992683) (lf 122060556427466) (lf 3440955) (lf 12684992683)) (node (lf 11437260579666835947558) (lf 1053968771877191842) (lf 131951596797976) (lf 11437260579666835947558))) (node (node (lf 50031738707987) (lf 17114325167) (lf 131407411994799) (lf 50031738707987)) (node (lf 98967322140834) (lf 14832738501) (lf 3514795) (lf 98967322140834)) (node (lf 11879702695) (lf 139103053766861) (lf 3408225) (lf 11879702695)) (node (lf 12416639145) (lf 15638257833) (lf 2064508) (lf 12416639145)))) (node (node (node (lf 1679517) (lf 855787295844221098) (lf 68726792478797) (lf 1679517)) (node (lf 12684861589) (lf 15235375299) (lf 1085498367919587536) (lf 12684861589)) (node (lf 10920724719606218145828) (lf 6510223437) (lf 3490073) (lf 10920724719606218145828)) (node (lf 3691421747) (lf 140202699612367) (lf 3408241) (lf 3691421747))) (node (node (lf 12013756563) (lf 12685107357) (lf 1135039063399415980) (lf 12013756563)) (node (lf 14966579351) (lf 4765294601) (lf 15571026104) (lf 14966579351)) (node (lf 129205167055019) (lf 1843417) (lf 3244337) (lf 129205167055019)) (node (lf 33538661720085) (lf 1859683) (lf 3473789) (lf 33538661720085))) (node (node (lf 12282159251) (lf 69823216705583) (lf 69826438291535) (lf 12282159251)) (node (lf 11476983971) (lf 1679437) (lf 1720444884026638398) (lf 11476983971)) (node (lf 15906250925) (lf 122060489179290) (lf 3350935) (lf 15906250925)) (node (lf 855785096552530086) (lf 195720318058532) (lf 1474612) (lf 855785096552530086))) (node (node (lf 120409073901723) (lf 140200551866543) (lf 140203773452463) (lf 120409073901723)) (node (lf 56627600613411) (lf 1695823) (lf 3195149) (lf 56627600613411)) (node (lf 16040452267) (lf 1008927827197264028) (lf 3375461) (lf 16040452267)) (node (lf 1515701) (lf 61030076801067) (lf 138554572243056) (lf 1515701)))) (node (node (node (lf 1433759) (lf 855786745484361882) (lf 68727060930605) (lf 1433759)) (node (lf 4228112407) (lf 1614018) (lf 1085497268139327664) (lf 4228112407)) (node (lf 128104984289447) (lf 123159329751244) (lf 3178785) (lf 128104984289447)) (node (lf 3959873587) (lf 9371954918371161129118) (lf 3359091) (lf 3959873587))) (node (node (lf 29139004497941) (lf 139100906021021) (lf 1957999) (lf 29139004497941)) (node (lf 53328528793625) (lf 58829979639883) (lf 208915598770236) (lf 53328528793625)) (node (lf 1417261) (lf 52233044189211) (lf 3473717) (lf 1417261)) (node (lf 11363464594523139899412) (lf 811043) (lf 3408255) (lf 11363464594523139899412))) (node (node (lf 10330428900450345598996) (lf 11732696719070832476190) (lf 132507192090831) (lf 10330428900450345598996)) (node (lf 29139809902627) (lf 7315497029) (lf 3162371) (lf 29139809902627)) (node (lf 8707709976289488486564) (lf 68725718605901) (lf 3408201) (lf 8707709976289488486564)) (node (lf 1515577) (lf 128108608643239) (lf 128655075131446) (lf 1515577))) (node (node (lf 1286173) (lf 12685090993) (lf 9372026984762365821102) (lf 1286173)) (node (lf 56628540203047) (lf 6375989319) (lf 3326221) (lf 56628540203047)) (node (lf 1450033) (lf 69825498701915) (lf 3539301) (lf 1450033)) (node (lf 1515689) (lf 130307900334251) (lf 1515689) (lf 1515689))))))
set_option maxRecDepth 65536 in
private def p1831565 : Prog := (q (q (q (q (q (q (q (q (q (w 0x722fcc4eb0b69 0x16b428145fb8a06 0x17f6001801d09c6 0xa622ffc0fd01fe) (w 0x95426946018592 0x10bc216801a8c07 0x18162de8544885b 0x13da26fc4df0005)) (q (w 0x1826009860789ca 0xba400d460b8a06 0x1836201840902ba 0x6a307c23f0859) (w 0xf14255461186de 0x185607d81ce8c27 0xd42276c4ed0af9 0x16742c3457d80f2))) (q (q (w 0x186623384d88c2f 0x9e613c82770049 0x149230dc2e90989 0xba41aa461d8b7a) (w 0x18860be80248c3f 0xfe2311c5bd0b15 0x1022312c3bb0822 0xc3c31046278272)) (q (w 0x138c1de80028c53 0xb9c30d44e389ca 0x186e1dc83d289cb 0x6e2315c5bd0b01) (w 0x131a316c199044e 0xfb4257462f848a 0x6840f681da8c63 0x18d60fb84b08c67)))) (q (q (q (w 0x158231bc5a90b81 0x7c425944ef89de 0x152e279854a8ac3 0x7c425846398416) (w 0x148e2d385228c77 0x16ea31ec3930669 0x13b429f463f8b7a 0x190e0ff84b08c83)) (q (w 0x7ae0d081eb03b5 0x49a322c2470035 0x150a323c1ff0326 0xe34198454389e2) (w 0x6840f481d88c93 0x192619b86488c97 0xfbc326c1f90961 0x13cc292811a8c9f))) (q (q (w 0x90c02346518a8a 0x12ba329c1c3038e 0x16cc2d84655866e 0x19661f786428caf) (w 0x196e1c882cd06ad 0xa0a32ec1a903b1 0x146232fc24503d2 0x1c428185198b5a)) (q (w 0x68c10c4661803a 0x135418084d28cc7 0x18de31b84d28603 0x6a28bc5750a2d) (w 0x16cc2bc46658866 0x199e1c483308af3 0x12ca334c5b30a75 0xbec268466b83ee))))) (q (q (q (q (w 0x19be0bc80248cdb 0x15b6268863f0ad9 0x13620f5c10703d5 0x19ce1cd867188ea) (w 0xf6a32ec2610cb9 0xf6233ac3b9088a 0x14f233bc4450772 0x10c433245f98bf2)) (q (w 0x19ee2fc84c08cf3 0x14a233ec63f0aed 0x115c26845298b52 0x13c6278852a8cff) (w 0x87a295c2450991 0x77c259468180f2 0x16042de855c8d07 0x68c11981c28abb))) (q (q (w 0x1a1e13880248d0b 0x12fa17cc2f90cd9 0x164c2aa466d8836 0x18ac2bb45558a0e) (w 0x1a2e2de85768d13 0x1362346c5b30a4d 0x18fc2d7468f88ba 0x1a4e0fd84b08d23)) (q (w 0xf8a34ac1fb0965 0xbcc332469788c6 0x1a3429d4665812a 0x1a3612281c48a77) (w 0x129a34cc26d09b9 0x162c2cf83f90686 0xdc4308458b89e6 0x2a405a82848c23)))) (q (q (q (w 0x131c12386108d37 0x924264469d898a 0x10c4308801b0d3f 0x1272350c69d0866) (w 0x119408746a388ca 0x2415783e307ce 0x118c02c80248d4b 0x1a941f1833508ca)) (q (w 0xdd421d4463855e 0x1a5a21dc2f30036 0x9c431446978562 0xf92352c4d909ba) (w 0x1912084c4650212 0x41c09346458492 0xd601a805a8d4f 0xa8614782e50541))) (q (q (w 0x137a172c4110979 0x13d400944df89c2 0x13d601f81ba89c3 0x1522305c60b0039) (w 0x12fa31bc1cf0c6e 0xa741e846a98822 0x1ab622783da8d57 0x122a357c31b0911)) (q (w 0x113c1ec4115822a 0x1ace2bb83d28d63 0x12aa35ac5bb09e6 0xb4c1ab46b7879e) (w 0x1aee1dd83d28d73 0x1af622186b509a1 0xf9a35fc36b0991 0x103435e46c18216)))))) (q (q (q (q (q (w 0x110c26846bd8776 0x1400383ce8d87 0x13cc2cf84a6879f 0xee407e83da8d8b) (w 0x1b262d485848d8f 0x16a42a446cb8b82 0xe92366c5c10a93 0x3ec1ed46cf8636)) (q (w 0x13ac2e084d08da3 0x1a2c2a244eb8b0a 0x1a2e073861a8a8b 0x131a369c3cf0955) (w 0xf3431346d58816 0x11041e083d88c4f 0x12f434884d08daf 0x1b6e2de85948db3))) (q (q (w 0x1b7e24486dd8b76 0x129c08d861d0b3d 0x13a42d884bc8b3f 0x13cc2d784bc89d3) (w 0x89c26044f38b02 0x19ee33d81b88c3b 0x1ae600380790d71 0x15ca370c40f0979)) (q (w 0x1b340e845738aea 0x16742c383d88dc7 0x1416282801c8b0f 0x166a372c40d0d75) (w 0x94426946e78b3a 0x1bae01b807a8dd3 0x19da376c083074d 0x170a279c41b09e6)))) (q (q (q (w 0x16a42bd45878b0e 0x1bc60d484aa8ddf 0x13a624484e90b2d 0xf42379c1990371) (w 0x6e2344c3d90d12 0x16ac28046418c82 0xee41dd85f28a03 0x39c320868a8be7)) (q (w 0x1bd61ce84dc8c83 0x132237bc02504f2 0x9bc01246f98472 0x136426d839b073a) (w 0x190e1f886428df7 0x119c234868709b9 0x1bfe1ce80248dfb 0x1bec23484670dfa))) (q (q (w 0xe741cd802488cf 0x1bf613784da8df7 0x136a380c39b0c31 0x129a13bc46904ee) (w 0xfc432645a18b42 0x1c0e176831e8c9b 0xc6c220840f0911 0xdcc1ba801a8e0b)) (q (w 0x1b061e486c086e7 0x130236fc6df0c05 0x16d42b883650dda 0x234272801a8ddb) (w 0x1c1e1a8834f02ba 0x1c2600b80150871 0x10da385c10703ad 0x183221ac4350032))))) (q (q (q (q (w 0x10de10f8217011a 0x122c25f86570b2d 0x1c3e1dc83da8e1b 0x92388c41b0bd9) (w 0x136c26e8311016e 0x111427586748e27 0xdf425b83f10bda 0x24c0644715865e)) (q (w 0x47c38bc2870502 0x160636d8580823f 0x1c5419b811f0961 0x9402b800b0556) (w 0x1c4c2f8810300b2 0x3cc08385e9020a 0x197402981a903ae 0x1dc05d411f83de))) (q (q (w 0x22406446db818a 0x113c2684713814e 0x8dc064471586fe 0x1bdc0c58281050e) (w 0x1374188839d071a 0x155412f418b89b6 0x97e2238449003a 0x8842d985b1097d)) (q (w 0x111e1ad84bc873b 0x131a224c40d0bd5 0x106c2f785558472 0x181c29a47198816) (w 0x60e0c185358026 0x17c422286590bd1 0x6a303c43f09b6 0x127411b823505da)))) (q (q (q (w 0xfc40c984990502 0x7fc21f86070bda 0x1b0c34886e08c0f 0x1c6e19c84b28dc3) (w 0x1c6a0c5c1ff0316 0x484140471d83fe 0x1c7e0ff82330d0a 0x6dc1d181cd00bd)) (q (w 0x12fc25e84d309a2 0x16c42dd83d30cea 0x16f42bd85150b0a 0x165c2ca85a90b66) (w 0xee420d84890b32 0x25400d41b783c6 0xa0c0ab82f3039b 0x8e426384c90502))) (q (q (w 0x6de18d81b68a2b 0x6dc2f383370965 0xfbc38f85e90bae 0x14542f7871d0b92) (w 0x181c0c585f103fe 0x7fc258811f0bb2 0x62e1f884b0823f 0x47e0ff811f0bda)) (q (w 0x17920dbc3ad093d 0x16c433643ad86b6 0x15ac27e45158b66 0x8bc0dd44fd8026) (w 0x5a40e745b1807e 0xd8c009416982d6 0x12fc25e822f045a 0xd9411784c08b77))))))) (q (q (q (q (q (q (w 0x1c760a8813c8c0f 0xc4a280c5010039 0x10b4263471f8562 0x10a4215801a8e43) (w 0x131c33284c88e47 0x17e01d805e8ccb 0x16ec20c84170025 0x7428185ad09ee)) (q (w 0xa0a20bc60708aa 0x16cc2c640898112 0x11562d4853c8833 0x19dc27bc2b50911) (w 0x15ec2c2859b07a2 0x17042e185a90b3a 0x17c4222825109a6 0x1c641dc811f04ce))) (q (q (w 0x127a08fc5e90bda 0x1272183c499060e 0x47a182c311060a 0x1994144411f8316) (w 0x19640ff811e8317 0x140e11c86be823f 0x42229ec1f70d09 0xdc36941098792)) (q (w 0x15ee1dc8688806f 0xa12fc44504bd 0x13ec009400389ce 0x13e627c801289cf) (w 0x72009c4ff0025 0x142400e44fb8a0e 0x29628e80a4803b 0xa2a067c521019d)))) (q (q (q (w 0x1694253428b8ab6 0x129e2d184a689ff 0x1542145c5750515 0x16f42b245078ab2) (w 0x14762d9854c8a13 0x33a290c5b30acd 0x16cc2d040cf8b66 0x129e2d484a68a9b)) (q (w 0x142a296c5ab0a59 0x16b4297450b8b5a 0x15462d685628a5f 0xa286c5a70a19) (w 0x164c27340038b4e 0x13ee2c984fa89cf 0x4a00ec56b0039 0xf1c23140138aae))) (q (q (w 0x396072861a88c7 0x155e20081510811 0x3b22acc2cf0531 0x156e0e381c502b2) (w 0x10f22b1c0e70c59 0x1ea2abc4010aae 0x17e425f4565802e 0x159e113841b0ac6)) (q (w 0x7622b5c14b0805 0x694076457580ae 0x12aa2c2c1c50396 0x694255458d8796) (w 0x95426a4593879a 0x1676059807a8b37 0x166c2f086c30bbd 0x168e1e086ac8b43))))) (q (q (q (q (w 0x10da056c0ad0191 0x67c0e744378272 0x81e10383468b4b 0xb0a2d3c3bf0bf9) (w 0x1b141a283bd0776 0x1bcc16b85390a12 0xa0c2a882210c8a 0xe9c17c80bd0bf6)) (q (w 0x95c12c8199074a 0x81c37945a989aa 0x15c42b784550a42 0x169a103c4d50b52) (w 0xee42f44521877a 0x1324124842c8b4f 0x8042594249898a 0x16ae0cc854c8b53))) (q (q (w 0x10b42d6c645098d 0x16ee05e82868b67 0x12c2286c50d09f1 0x14d40c245bd87da) (w 0x199608d811d02c2 0x19de12c82570c15 0x169225cc2010971 0x9540f080fb0d9a)) (q (w 0x15b436746858b36 0x1b0c2f6456d888a 0x1b42fe46898bd6 0x168a036c327064a) (w 0x38c0dc46ad81f6 0x14c0ec40e38446 0x1b4e18b83a48d9b 0x1c6607c80f70bf9)))) (q (q (q (w 0xcc2392c3250a99 0x110c244405380a6 0x4ac06747278636 0x109400985908257) (w 0x17ec16f86088027 0xc9c00142df87aa 0x16461f6863a884b 0x1a14394c3ed0bd1)) (q (w 0x7c435e85d90bda 0x1a1607384af0966 0x1bcc11282230cc9 0x79c332c4550a52) (w 0x3435e83d30826 0xeec34283390b92 0x104e07385c10dde 0x170437786d507a5))) (q (q (w 0xd6436785ec8d0b 0x17ac2f482490c62 0x18c61dc85c50ae6 0xc1d2831709f1) (w 0x1724124803b06b2 0xef431883390bd6 0x6f42e28573077e 0x1bcc11182250332)) (q (w 0x88434285c108aa 0x39c2e084550de6 0x12cc19c85c88447 0x88c18bc1df03ce) (w 0xce42d442238826 0x18c61bf85e48827 0x1ca434442238446 0x1992342c3f5089e)))))) (q (q (q (q (q (w 0xf4c08e829d090e 0x39c377852907aa 0x47429d86f2890f 0xa1c141817f0442) (w 0x121c2b883a7017a 0x134407382070942 0x9241ac84d504a2 0x79c00686850bd6)) (q (w 0x7c425983390b92 0x13442cd85d90c76 0x81e11186310bca 0x17ba111c1f10e35) (w 0x6640714207840e 0x17c410385d281c7 0x16ca103c5d70bce 0x121e124836f06e2))) (q (q (w 0x1a842f686bd0bd6 0x1aec2f5453b81ce 0x102c1b8842d0b67 0x1bcc11084c70992) (w 0x18c607386ef08aa 0x1324342c7070989 0x17640f882808d7b 0x110c269860304a2)) (q (w 0x19e40ab85eb0bda 0x17042d6815d085a 0x18441b8836f0c62 0x14ee29d837d0d7a) (w 0x14ea2d6c1650cc1 0x17bc2f885d3062e 0x39c1eb4207840e 0x1a2c22c82de87af)))) (q (q (q (w 0xfaa16fc0e70772 0x9c038453b855e 0x1464297812d041e 0x14be1b8869e8a33) (w 0xe92318c4130b9d 0xac4012466185f2 0x1ace36286b28d9f 0x14236ac0d70275)) (q (w 0xefc271402b8056 0x81e10385d680a3 0x30a271c3810cc1 0x55428f824f00fe) (w 0xbec14182870a02 0xe9c26883a5017a 0x2f622a856280ff 0x13fa061c61d0b6a))) (q (q (w 0xce402942fb8c2e 0x50c31c853880a7 0x2f42a7451f81c6 0x66411381650416) (w 0x158e05e85c082cb 0x1c230bc4230c11 0x6ec27380270a36 0x134231cc19901c6)) (q (w 0x14c41c0812d082e 0x182427e820f0bf6 0x1bcc071863901be 0x95c12c8199044e) (w 0x153c30e83630c0e 0xfdc10740df8b82 0x1040148027094e 0x13ec2fd850f0a32))))) (q (q (q (q (w 0x37e2da80de8053 0x185a1fbc4130b91 0xd8c11384bf0c0e 0xac02f44fd8c3a) (w 0x18240a1820f00e2 0x13ec2fd851b0a22 0x9640cc83810746 0xc7a015c25704aa)) (q (w 0x125c200805f85c6 0x17a42f683c507da 0x10fc17b867f0896 0x96427e85fa80e3) (w 0x1c42f5414384ae 0x95c12c84170286 0x134411384bf0816 0x12fc303833d0056))) (q (q (w 0xfdc30e8363044e 0x170406f85410a2e 0x2f419e854f0b6a 0x143c00080408057) (w 0xaa014c4fb0052 0x1b4a015c207062e 0xac2e9407186c6 0x37e28680408057)) (q (w 0x8320a1c1990a3d 0x16fc22a851d0c72 0x17ec0b284d30b82 0x12fc1b181430c12) (w 0xe0c0cc82270c3a 0xec2d641438702 0x6ec106820b09a6 0x16bc22a854b0c7e)))) (q (q (q (w 0x66411381430b6a 0x16c20a1c3810706 0xfdc0a186070bf2 0xcf40cc856309aa) (w 0x81c01585d3062e 0xd9c27385688057 0x17c401585e68287 0x17941ad80c28057)) (q (w 0x187434884d48187 0x81a0b2c35b06fe 0x174c2f3802b0186 0x176c11185ca8187) (w 0x83c1bf807e841f 0x16bc2dc863f0ae6 0x81425d83ad0c3a 0x81c12b825904a2))) (q (q (w 0x79c0f081df0056 0x88c2e6407f8186 0x78403f82e38bba 0x83a03fc0c303ce) (w 0x79c03f82e302ca 0x30c015820703c2 0x129a015c5f10ba6 0x1bc10482fd0a42)) (q (w 0x16bc2848347068a 0x108c25f407f8b6a 0xb6c30540c38452 0x12f41d284e30452) (w 0x135412b82590982 0x39621180e482cb 0x81e12c82570bf5 0x13d2015c02b0bad)))))))) (q (q (q (q (q (q (q (w 0x46a104c199044a 0x2cc1aa420f81ce 0xb0e1618348844b 0xd3a171c3cd0955) (w 0x16741aa4225844a 0xbf6113866c85ef 0x115c15485870cfd 0x135428a85be862f)) (q (w 0x186a1a2c227067b 0x45633a841b022a 0x8a6114841f097d 0x8ae1b2822b0981) (w 0x6121a3c0c50509 0xd2608e811b02c2 0x924390824706e5 0x95c22684d286cb))) (q (q (w 0xe0627684fe86cf 0xd921d1c67d0d85 0xf521b2c24906ea 0x39c1dd8665053a) (w 0x7c42d085c10dde 0x173c25981e7001a 0xd942fa8413066e 0xcdc2b043758bee)) (q (w 0x1b9220bc5a107ef 0xd942f5841f81ce 0x105c226c5c10dde 0xac1ba85ef06ca) (w 0xebc176864486eb 0x176c1b5869d0992 0x107c2c5857685db 0x177c22183bb081a)))) (q (q (q (w 0xbb61be82ed06ca 0x180c22183650bd5 0x11340cc856105da 0xdd42f785ed066e) (w 0x102176c5d30056 0xd9a020c06f00d6 0x182428385fb0b8e 0xcfc1af8361041a)) (q (w 0x89c0cc861d0452 0x1782035c387070a 0x18c2037c2550ac2 0x13542e080bd03ce) (w 0xae408c406f80de 0x4040148181091e 0x14140288523007a 0x6640df85290bf6))) (q (q (w 0xf4c1df83d708aa 0xb0a014c6ef01ce 0x154403f804105ba 0x1b9c2fd80290a16) (w 0x16bc284854b0b6e 0xf5c22a8199037e 0x39c1e983bd0942 0x89c20d85b50dde)) (q (w 0x79c12b825504b2 0x112c22286c30ace 0xbf42d7863f09a2 0x89c037833d00de) (w 0xf40284029866e 0xbe416c82070c12 0xf4c1eb81bf0912 0x1bbc22a86e70c7e))))) (q (q (q (q (w 0x16d42db85af0302 0x39c20d84bf0e1a 0xa426782270332 0x2040a1403d8bda) (w 0x8a4035820d083a 0x195c28e861d097e 0x17f2020c2270332 0x3341de809d004e)) (q (w 0xf4c0df820b041a 0x16bc37784550a96 0x39c20d84bf0b6a 0x1042df83670602) (w 0xf411381990742 0xbb401580290bda 0x9541fb85d0804f 0x32c0a0812c8053))) (q (q (w 0xf4341862c807b 0x83404e801d0a62 0x16bc22a854b0416 0xc0422182fd0b6a) (w 0x1042df836709a6 0x89c0cc83a1068a 0x9c2ea8029066e 0x16ca00ec02b05da)) (q (w 0xf92013c40b084e 0x31c034402988b6 0xec0ce81ba807b 0x41c0f981248083) (w 0xbfc05185fa80a3 0xf1c1e4800a80d3 0x1be057805a80d7 0x58c33a85810915)))) (q (q (q (w 0x1fe222841b02ce 0x1a404381450c11 0x134c25e84bf00fe 0x15dc276863f0b6e) (w 0x122c18c82b507a2 0x11141dc841b0912 0x1fc30480688103 0x134c0a3829d010e)) (q (w 0x186c1e884bd097e 0x165437786570c7e 0xee420d85990b2e 0xf42034c081088a) (w 0x170c37786e709ee 0x106c03484d10b82 0x60a034c4450772 0x51c16e8161010e))) (q (q (w 0x45425e84bf0916 0x1b9c30d83d10cea 0x170c37786c90cae 0xee420d85c10b7e) (w 0x7b40eb4081888a 0x138417c8500813b 0x12fc2448087028e 0x15e432b85990c36)) (q (w 0x13cc2c186c905ba 0x1fc03483d90af6 0x20426984d10146 0x1a620d83b9088a) (w 0x6e203fc38107a1 0x1154040c3d30946 0x5d438e40878dde 0x97a051c663043a)))))) (q (q (q (q (q (w 0xf6c0e981cf013e 0x3ec2bb862b0c0a 0x27e0cb83b90d16 0x2f610c814f043d) (w 0x6a065c54d0a8d 0xaea066c24b049a 0x3a435d41018aba 0x45613384dc81d3)) (q (w 0x12fa01ec33b0079 0xce425c41198b6a 0x4b619b866a824b 0x2ce05c80b30435) (w 0x100a0a0c2710de9 0x154c1184145826e 0x13c0e8414789ce 0xb7425e414f84ba))) (q (q (w 0x13520b0c42107ae 0x28612e81d10142 0x12da0b1c10f07d5 0x4dc2044167866e) (w 0x85c1ce85828303 0x4420c1c3b707b6 0xfbc028419d82f2 0xb3422f840080a3)) (q (w 0xa6c1de83d48377 0x73e22784d2837f 0x81e1e2846f0289 0x6f2105c3f1096d) (w 0x3b20cdc0e10336 0x8a60e281c903f2 0x13220c5c2450315 0x131c33c85850132)))) (q (q (q (w 0x9140c581930322 0x8c6047807c8317 0x62a126c0950191 0x10cc263418b83ee) (w 0x91404a84c884af 0x97e046807a84bb 0x86a04fc1e1013d 0x1bf215ac09b011e)) (q (w 0x9c426e42b988ee 0xc54041860a84e3 0x1c603883a5074e 0x19e2041c4210d55) (w 0xb0e26484c5047e 0x6a16cc3250849 0x762176c2f30136 0xfe20cec1db033a))) (q (q (w 0x68c25542f9881a 0x12603380488603 0xf4a033c4210979 0x1e410e43198822) (w 0xcfe05f83a6867b 0x1c2a1a2c2cf069d 0xa4c15941ef83de 0x88406e81c28567)) (q (w 0x10441dd86a907a6 0x2760d0809c81bb 0xd7e2b0841300b5 0x74a1b0c65103a5) (w 0x99c26d41d3832e 0x27a1bac45d06cf 0x19a4040409f8836 0x40c0eb40818af2))))) (q (q (q (q (w 0xe0609c84028207 0x12fa1c2c0d301d9 0xd6c1d24387844e 0x1ba40eb439d86fe) (w 0x1be019806e875f 0x1b52159c3090565 0xf0435843b782e6 0xbe61dd82f8877b)) (q (w 0x721ebc4cd0055 0x8c23d401d8366 0x6b42ba440d88f2 0x3a620a80e8882f) (w 0x721ebc1b307ad 0x5ec012401d899a 0x107605a8628882b 0x1362210c17d08f9))) (q (q (w 0x1bf21cdc39b08e2 0x2dc20a442588e6 0x41608281d6816f 0xdea17dc2fb0dad) (w 0xd5c1a7808f05de 0xeb42f344458542 0x137420e84d8875b 0x1ee019807a8897)) (q (w 0xb4a226c01506f5 0xaf431242d385ce 0x115619b832e857b 0x2a03dc0af00f5) (w 0x117e0d8845d835e 0xb46184829305a1 0x4ea105c1ff0415 0xc26203840102ee)))) (q (q (q (w 0x18cc0f6802d0ab5 0x43a239c1ad000a 0xc5415d447982f6 0x23c03d42bb8552) (w 0xd5c31e834f00f7 0x10741f2430b8616 0x72a18ac1db07ce 0xc8220ec15d02b6)) (q (w 0xec61d883b505d6 0x334263815b0391 0x5660ac80f0876b 0x8c218cc3bb0631) (w 0x8c610e82170162 0x6a0a3c149028d 0x6a11fc23f047a 0x136a11bc237046a))) (q (q (w 0x10c4066447b88ee 0x168a066c4c9098a 0x1a4a245c44f09d6 0xb1c00d44a787e6) (w 0x133e1a8834f00ea 0x90612182410035 0xa04141818f0399 0x109c09e41cd83fe)) (q (w 0x8640b681af032a 0x55c00d808f056a 0xdac03e424385e6 0x85c38980a70362) (w 0x80400d81510436 0x90c1428281012a 0x54c0ca40a785e6 0x134e32b84468487))))))) (q (q (q (q (q (q (w 0x194c023801501d9 0x434367833489c7 0x139e1678308821b 0x13ae13582690049) (w 0x1aa0f7c31503dd 0x98410c431580ae 0x9ac13486ce89e7 0x13de157800a89eb)) (q (w 0x95a27dc4a9038d 0xf0417d424b8496 0x5c00c824e84af 0xbee1c8834e849f) (w 0x70a27ec3c90955 0x90612084ff83d2 0xf6a282c48b0bd1 0x2c41a943db8782))) (q (q (w 0x98c01243538172 0xa8c00385648a0f 0xa8400f8355053e 0x142e01585e28a13) (w 0xa841a982fb0049 0xbee0d0868c8543 0xa8413185090541 0x58e1f781628543)) (q (w 0x71a1a9c3910049 0xce403741c78342 0x73a284c335065e 0xbbc15141cf8d96) (w 0x9ea150c2a10a1b 0x684120427b8046 0x9ee010827a8483 0x143e04c809b0391)))) (q (q (q (w 0x178c2f8801d0bad 0xdb61b6801a803b 0x70c0e581a7008d 0x5d40b8815e8397) (w 0x14560fb81c48a23 0x101a12ac2550bb1 0x2a200c40102ee 0x2340444407805a)) (q (w 0x23604686ea8113 0x2a0afc18702bd 0xe241a740338066 0x70c0fd8046830f) (w 0x3542ad41c98392 0x6840f681c70956 0x71e19d866a81ab 0xfaa0fdc139043d))) (q (q (w 0x12aa28bc30d0622 0x12aa28cc3c9035e 0x6bc0fd451b8362 0x147e087851683f7) (w 0x57e11a813102bd 0x175c290c0e70ba5 0x5cc0bb83ea8a47 0x92298c13d0a53)) (q (w 0xcca2a0c285031a 0x894146800706be 0xa0a112c29f051e 0x84425683390e26) (w 0xa841aa82250956 0xe2414f8291051e 0xa8c00b82f6844b 0xa7c003828f044a))))) (q (q (q (q (w 0x85c0b68280844b 0xa46188847e851b 0xa861c883950049 0xa7c1478225069d) (w 0xa3e11b821a844b 0xbde2e980fb0bb1 0x8921afc31b0bcd 0x1dc1ab42258a1a)) (q (w 0x64226450d804a 0x14042998184889b 0x14ce11684c08a03 0xdb22a5c2b30669) (w 0x11840a2436d86d2 0x26c173837a828b 0x2f410c835706da 0x6a2a7c0790afa))) (q (q (w 0xd441a78075058a 0xcf60d8833c8aa3 0x85610a82c906ad 0xe5c30c4553804a) (w 0x13ce0d484f2872f 0xec38c455d846e 0x76e02581da8ac7 0xb941ac82bd069d)) (q (w 0xc6215ec4190cae 0x115c16f441981ce 0x15e432b80dc85bf 0x5360a6838481bb) (w 0xf42033c36300cd 0x116438742e185c2 0xf2c2ac40f981f2 0xe16115867686c7)))) (q (q (q (w 0x10da22cc1b10a9d 0x9221bc3cd035e 0x196c10f8395026e 0x153e03c81b10a9e) (w 0x14322acc36d099d 0xf2c16781bb028a 0x7f40638288828b 0x241e584e68377)) (q (w 0x30e061838483fb 0x146a081c1ab0205 0x3ac0914385879e 0x98c14243cf83ea) (w 0x91c26544e7846e 0x5d410c45658866 0x15a60d7821c8433 0x17e24d805f0809))) (q (q (w 0x10162f680690bdd 0x24e04880930389 0x72a1d7c1a1075d 0x914308837101d6) (w 0x5e414041cb83ea 0x9040e181a50226 0x1844075818f079e 0x3ae0fa824506de)) (q (w 0x44e308818f0501 0x13620bcc1350679 0x152c1ab41f58726 0x2d61c980b50162) (w 0xe5c26e8469004a 0x9061c981f583ea 0xc2a1cbc2e706ad 0x7c23e430b861e)))))) (q (q (q (q (q (w 0xb7417043cf8042 0xd3c03d835685bb 0x1374185842080f7 0x113c2f842e189b2) (w 0xacc03d430b8bd6 0xcdc3338421865e 0x95612a85e2889f 0xeba234c00700b5)) (q (w 0x1ab42d185d901e6 0x7dc15e85830b7e 0x174c2f8830b0056 0x90422785e30bd6) (w 0x9062f485ef07e2 0x12ac0ce83cb080d 0x3562c981a101aa 0x11341bd809b0b09))) (q (q (w 0x1ec1a88407058e 0x111419a850906c6 0xbc27d407b8b26 0x3b40fe83090016) (w 0xd3c047844d0e46 0x35403d82b306ae 0xfc428581f70b26 0xcc203dc2410d1e)) (q (w 0x113c03d40d58842 0x3b620285f080f7 0xe6c31041fd80f6 0x137417084d9016a) (w 0x1ee0fe807b016b 0x10f2080c10107b1 0x6b400541fd85e6 0xacc28442418356)))) (q (q (q (w 0x17a215ec351069e 0xc4023407b80f6 0x92c30880cc8063 0x107401881c2819b) (w 0x14ac30884a702b6 0x1a740fb852f048a 0x33603d8031819a 0x184434a80650839)) (q (w 0x1a7429581cb01d6 0x1ec066806583f2 0x334227850a819b 0xa2413580c881d7) (w 0x7cc322818f0226 0x72e308837106de 0x3ac03d80530d7a 0x3342854053889e))) (q (q (w 0x9ec055866e819b 0x56c08981230512 0xdbc34e8645031e 0x12b419c800f0c22) (w 0x1ec06682bd01aa 0xdac342405380a6 0x14e03d80530d7e 0x1ea066c0570339)) (q (w 0x14a03dc3f30d42 0x14e03d83f1016a 0x12c203dc2eb093d 0xbcc03d405380a6) (w 0x3560ff850a80f7 0x12d2029c05303ee 0x22c02340eb8406 0x7d40294123805e))))) (q (q (q (q (w 0x17b42b385d283eb 0x7d405a41f98bae 0x56c0db405380a6 0x3440ac80f10512) (w 0x2d60c981270252 0x12e2029c44f00a5 0x102c24441278676 0x3ae19d80ea82b3)) (q (w 0xc7a0dbc17d0905 0x10e20fac49f060e 0x3fc1ed420385d2 0x574176424b88a6) (w 0x236108808c858f 0x28a0f4c1e905f5 0x641da40a38346 0x29e26180a68423))) (q (q (w 0x44a146c2630519 0x6b40664113858e 0x60e2548182819b 0x332053c0a70aa9) (w 0xdac0e540cd800a 0x72e22085ea835b 0xde1aa803704bd 0x97e24e87030931)) (q (w 0x2d60ff80b50415 0x10da018c0650061 0x13542688251087e 0x8fc33c84c680cb) (w 0xb86161836f06e2 0x1432176c44d03f9 0x3041d342fb859e 0x75e0d481d68183)))) (q (q (q (w 0x187a05ec0bd0279 0x17a20fec43d03fa 0xbdc24540ed81da 0xa24132824c860f) (w 0xa8e17882a28613 0xd5a0aec15d03f9 0x73c1de406f80de 0x6a41398104839f)) (q (w 0x17c40e785ea820b 0xb4c1a841cf8bd2 0xacc03741fd86ae 0xa82037c32f0662) (w 0xb8a139c1f3020a 0x14241ab42b3835e 0xb8e20885ea85a7 0xa5416942f1897e))) (q (q (w 0x11840c04295852e 0x6061e582cf0542 0x127a10cc2190439 0xd8c206819307e2) (w 0xbac17782f30626 0xd3c03a81ad06f6 0x2c16482ab06ae 0x9cc0828103004a)) (q (w 0x98420b81a90d9a 0x1660f8865d00b2 0xa1a081c0a70df1 0x5bc0b9821f0e26) (w 0x75c37880d90222 0x1640d481f10d9a 0x63c184405984c2 0x1be420986110226))))))))) (q (q (q (q (q (q (q (q (w 0x4160ff869d0472 0x1d41ab82cf0015 0x92088c37b00eb 0x1e413282630cb6) (w 0xb9c14741138a9e 0x7c03b850d027a 0x190c076416f8042 0x121c0e74105820a)) (q (w 0x6b6082810304a2 0x6b415283530669 0x121c1c2805b04c6 0x104c082810304ca) (w 0x44415e41ad80b2 0x9ce0d680ec8223 0x44421481450015 0x153a088c1130566))) (q (q (w 0x44e1ca83910a0e 0x60408982b30015 0x6b402c82730222 0xaac04685408223) (w 0x16c2a5833506ae 0x236005816f049a 0x23413282630aa5 0x104c00582950956)) (q (w 0xbdc2088182811b 0x17bc2f485eb0616 0xcd415281ce8227 0x44c128826500b6) (w 0x2340d784ab01b6 0x4440828413070a 0x6b402c82bd089a 0xc1c2f5408d84e6)))) (q (q (q (w 0x12206dc5f10bd2 0x9401c8219012e 0x36a01cc1b100f2 0x414088808d06fa) (w 0xc2c2f4404980b2 0x5c00a843c80b3 0x6341348716802f 0x3b2082c025011b)) (q (w 0x5d41434111890e 0x11439180ad00be 0x156c230818d0016 0xa8c20040458b1a) (w 0x69c00582cf06c6 0xca401280450952 0x142c0fb85930cd6 0xe4408886430826))) (q (q (w 0x1160248053072a 0x13241238203006d 0x55c06a8288806f 0x2b401b8611058e) (w 0x1a74018852f0826 0x124029839501da 0x7c40824031808a 0x12402983950722)) (q (w 0x190c06d80310826 0x124029837d0062 0x4540294031808a 0xbea018c0310726) (w 0x2a01bc01f0042 0xdc03b845903f6 0x1260488288808b 0x3c2029c36d0aa1))))) (q (q (q (q (w 0x3ac007405f82b6 0x1a02048c3f1016a 0xe2c02240ad8362 0x86419e845c816b) (w 0x36e06e859681ab 0x1ba06ec1230439 0xe2419b84130ac2 0xda4267406f8062)) (q (w 0x10541f140eb8032 0x110c2f5410587ce 0x44e23f81628223 0xf9c1f1817b08fd) (w 0x1141038024828b 0x6bc27b8508808b 0xad20adc4ab0de2 0xa64173837b0a62))) (q (q (w 0x5d6226800b09ee 0x1ba0c0c6590205 0xab4300418380d6 0xfec21b800a835b) (w 0x114176834f068a 0xd420e7c45900de 0x73c222817502b6 0x1bc0c084590306)) (q (w 0x16a0adc06f0a32 0xcbc19a83390de2 0x60c0ad80210562 0x56e037818108b2) (w 0x116402280750e45 0x414149800a808b 0x1d61a7835100ee 0x940c6846504bd)))) (q (q (q (w 0x11403a844d02de 0xb8422c806f07da 0x116403586970a32 0x1bc0ad83ed05c2) (w 0x19bc31483e4808b 0x994283415b820a 0x1ae20bac04502df 0x8540054183872e)) (q (w 0x1140ba851b0956 0x8fc099821c808b 0x4ce0d7836f0c22 0x1ba0e7c46d0c4d) (w 0x1140fdc1af09fa 0x73e16681ce808b 0x8fc19e871d0aa9 0x15f417383c50046))) (q (q (w 0xf1c005807906ae 0x5d4022806f0792 0x4f404d833c8407 0xb9c101844d06f6) (w 0x2c03c857d06ae 0x1141e383c9078a 0x11603781750046 0x26e03c81830af9)) (q (w 0xb3c012846f0aad 0x4f60ad84590016 0x3ac09e82650169 0x2d6022850300de) (w 0xde01b851b0015 0x4f600582cf0aad 0x5e401282c7040d 0xf8422a41758afa)))))) (q (q (q (q (q (w 0x156401b8175027a 0x2d4022850301d6 0xde037851900de 0x57c11b81cd01dd) (w 0x143400f815b086a 0x1d4149836906da 0x514180809b0016 0xdc022850300de)) (q (w 0x4c4288821a816b 0xd44149836d0226 0x3bc281843506ae 0x26c00583ef0602) (w 0x8d401280770aba 0x2c029801902be 0xfbc180809b01de 0xdc03780b5086a))) (q (q (w 0xde0fd80450a06 0x156409a842b0805 0xea425740b588b6 0x3ae1f681890d46) (w 0x94132869b0db5 0xda411b819101d6 0x26c005807500a6 0x11401b80b507da)) (q (w 0x1dc0fe405380de 0x14c0048109004a 0x1bc01b83ed016a 0xac422a4037808a) (w 0x1d608885ec80a7 0x1140378053006d 0x14e029806e806f 0xf14029809b00d5)))) (q (q (q (w 0xde022806f006e 0x1160b9817707c9 0x412029c0bd043d 0x57406a409b89ee) (w 0x4dc204834d059e 0xf8a05ac20708de 0x26a05ec30d0622 0x56c0128045015a)) (q (w 0x1bc04dc037017a 0xe2419182f4815b 0xd3411b8435053e 0x6bc10f82170696) (w 0x9402280ad0012 0x1bc01b80bd02b6 0xd34162828e8013 0x13dc13185290532))) (q (q (w 0x11600381ad004a 0xbc42d7863f0d11 0x9410c8221015b 0x117c00580790722) (w 0xdf42f885ef008a 0x1bc0048225006e 0x2f2004c06f0a32 0xa44099830d02c6)) (q (w 0x984131834b004a 0x1bc00481810df2 0x2d40124009806e 0x1bc40874045817a) (w 0x121c05a83ef0a2e 0x121c02280b5004a 0x11603780370012 0x2d402281cf0049))))) (q (q (q (q (w 0x24243803700de 0x26a004c037072a 0x116037800907da 0x2f402281090049) (w 0x1bc01b800907da 0x2c0d880528013 0xe540044045803e 0x2b42f74009806e)) (q (w 0x8640c082210be2 0x1ac03c802504c6 0x12a401b837d0722 0x14e0378009078a) (w 0x1ac1c8832b0071 0xdc31a84b1095e 0x1bc02983ed0012 0x1dc05c80448073))) (q (q (w 0xf1c1e483c50072 0x2603780370012 0xde00483930229 0x7ba01cc4e30ab5) (w 0x9c2022c10703e6 0xe4c26e40538732 0x6ac27e407784de 0x26e1af85ec80f3)) (q (w 0x43a056c3c90ab5 0x19c401240b581ae 0x1de03780770726 0x1da05cc50f0391) (w 0x7e42f1405380a6 0x35613a84dc80ef 0x35e215856b0931 0x1152075c44305f1)))) (q (q (q (w 0x50a077c6490896 0x8bc2a684f905b2 0xb9435482dd036a 0x38407486570776) (w 0xdda083c5790632 0x10c005410985e6 0x44625482988087 0x131c262823d06e5)) (q (w 0x4c61d685ee8227 0x6f2060c35d0181 0x150c0e9811b00ba 0x15dc2bf860509e2) (w 0xaa42fe405d832e 0x10bc1b94133854e 0x26426541358992 0xfb431a4047808e))) (q (q (w 0x156c0168038827b 0x21e0438118805b 0x46615f845107f1 0x1120a1c47907cd) (w 0xfbc0d081eb062a 0x192c085802c808b 0xb60d081f7013a 0x14ac31787090211)) (q (w 0x42e1f88646813b 0x5160f8826d03b9 0x4d6089860f0269 0x19fc22b82ff07b9) (w 0x57620d844682b7 0x10941cd81410049 0x26406982288283 0x8c40a8801b0172))))))) (q (q (q (q (q (q (w 0x131c26482f30346 0x26411440b98476 0xbc1084099802a 0x264390801b0146) (w 0x132417981a3000a 0x2e204cc23b098e 0x37204cc099006e 0x17b2051c1c5029a)) (q (w 0xd6c27440b98396 0x5ac26a40d38636 0x21406f40dd89a2 0x384000819b0372) (w 0x2160a581948003 0xa12014c3c50051 0x125a06fc23704ca 0x85a0a5c429063a))) (q (q (w 0xdfc2f3415184ca 0x2f605e810482bf 0x1c92082c51f0049 0x4e42b4416b8786) (w 0x24e04980c882eb 0x179c2f2809b0739 0xdfc36c41778be2 0x137423d86fe82f3)) (q (w 0x60e13381818ce6 0x32e0cf80cb0b49 0x18520c4c1a30439 0x7840cb868b0a8a) (w 0xa240b881948323 0x2fc2b1419b8506 0x1860f3806300c2 0x67e0d281a70015)))) (q (q (q (w 0x10cc24980490b09 0x11a024c2450cf2 0x42426340478382 0x50c1f141098992) (w 0x197c05480928287 0x232054c1a103b2 0x1a1c0c0408d803e 0x12c413f807a8303)) (q (w 0x1ee26284c70c8a 0x1a5c1f483c9021d 0x6b612f80230562 0xdfc1dd86b509ad) (w 0x17c42f285eb0a46 0x119c0d6843f0bce 0xb1c205828504a2 0x10cc30884270876))) (q (q (w 0x18d403d8679012a 0x18a424e41ad8c76 0xe1402d83350606 0x139c06f8025060a) (w 0x6dc12f40df850a 0x6bc06f827a835f 0x10c431d8201050a 0x19e404a843b058e)) (q (w 0x109c0d684b10866 0x6442e940df80f6 0x119c06f41918bd2 0x1ac1f140df8c86) (w 0x9405d832d00aa 0x15623182d50e3e 0x1ae2eb82550321 0xfa41f180d9021d))))) (q (q (q (q (w 0x17c403580550652 0x63413e81030bb2 0x12bc31a81f10c86 0x109c218840b0962) (w 0x25404784330c22 0x37c24a84910cf2 0x9f4258405580f6 0x37c248805509b6)) (q (w 0x119c2f8405580f6 0x19e402a869e80d7 0x9542f8405580f6 0x124023865280f7) (w 0x1592023c1e90342 0x25600c801506ee 0x18205dc15f0bc9 0x46c15d80f303b6))) (q (q (w 0x3428985270abe 0x3dc095406183ce 0x128400984f905b2 0xfc2aa85e3094a) (w 0x6f414e80270292 0x19a434583d50372 0x128424284bb0af2 0x79c1f685e9094a)) (q (w 0x1541f885d301ce 0x100a009c6a10bca 0x135c21f830b084e 0x1c642f1813b04b2) (w 0xaec25481a90356 0x157c2df80610236 0xc9c19280130a4e 0x39c2f285e70176)))) (q (q (q (w 0x11c2eb809503ce 0x7c419b80cd011a 0x17a423385f10ac2 0xfc42e9800d07da) (w 0x1a8411185c900aa 0x9c31785d6807f 0x46c29385790026 0x104c2e481e5001a)) (q (w 0xfc17b85d90ba6 0x1541f883ed0bd2 0x91402484c68027 0xfc4009852303ee) (w 0x65c2cf401380aa 0xbdc1dc81e7001a 0x17642e485d70a46 0xfb41f885d30bd2))) (q (q (w 0x1ea013c01300aa 0xee40f280cb08ce 0x17642e485e305ee 0x4c02a83f10ba6) (w 0xfb42f480270132 0xb0a013c41300aa 0x1541f88261014e 0xa7429a403f804e)) (q (w 0xf540718209030a 0x15dc29c811d01f2 0x16ac36285270b06 0x79c00681990772) (w 0x4c24285c900d6 0x175c1f685e90ba6 0x62c02a83f10a46 0x9c111803f0bc6)))))) (q (q (q (q (q (w 0x69c27b81428027 0x103c06940278342 0x3141c783b0807f 0x61c28540478042) (w 0x1324295864509ca 0x1bc02980090cb2 0x176403a86de8093 0x1562f685f10136)) (q (w 0x932030c33b0b51 0x1ae14482810156 0x196403581f70a15 0x2434e864502ae) (w 0xdac308806f00a6 0x26209804906de 0x11ca013c1a5004d 0x1e401c84ab07be))) (q (q (w 0x1ba01cc1ed0342 0xfbc0b340498c9e 0x1964037406b83fe 0x1a9c0a980f080eb) (w 0x7cc03c800f00a2 0x640fa405187de 0x43202fc05f01e2 0x9ac1f380bd03aa)) (q (w 0x39c359407989ea 0x784107407b832e 0x56c280408d81f6 0x16fc08b80a101f2) (w 0x3ec29385470b06 0x2861ad8178812b 0xa2414181710485 0x2f636e86ae814f)))) (q (q (q (w 0x16a022c04500a1 0x1403e4051800a 0x1e003807c800b 0x2a017c02f0015) (w 0x1cc005405780ae 0x16e1e081188017 0x34a02ec1e500b9 0xcfa039c40f0886)) (q (w 0x35c1db407d8706 0x2bc00340cb8052 0x2bc00240338066 0x1c0437b40338066) (w 0x9840eb40af84ee 0x34e1c680ee819b 0x70a06bc35b0a65 0xd42053c245014e))) (q (q (w 0x164403b402f805e 0x12ec09880370062 0x174c2e485d703ce 0x2b41c8802e80ef) (w 0x1e427586c1078e 0x684022802d09ea 0x1dc01c81ed0062 0xc41ac8339008a)) (q (w 0x442016c337075a 0x9c16782af044a 0x9e1e284ab033e 0x9c2f5840f00a9) (w 0xc4015813d0bda 0xae1d680370bc6 0xb401580750759 0x195c0ae402b866e))))) (q (q (q (q (w 0xb618d839d0ade 0x17a2017c40f0e4d 0x110c2f640318172 0xae437d40398be2) (w 0xc421f804589b2 0x24a018c5eb0072 0x68405480a704d6 0x34c004809c8073)) (q (w 0x2ac12e80c880ab 0x7dc12282810512 0x25c008803c80eb 0xa0c12781550036) (w 0x4610080c7050e 0x12aa002c0b10009 0x183c264401b88be 0x541bc403d898a))) (q (q (w 0x79c2e440158032 0x148c2e980110de6 0xac106820b04a2 0x6cc10281310682) (w 0x19a411384bb0332 0x195c2f6861d0a3a 0x1a41dc854d0bca 0x462f484cd0332)) (q (w 0x17b203bc1310c39 0x195c00882fd0b7a 0x1e6290862c8023 0x19a400881df03fe) (w 0x1e40f385d28023 0x32c20140798b92 0x17b41e2845b07da 0xe1c20582fd05e2)))) (q (q (q (w 0x1bc32b8227040a 0x1da008c0110127 0x24c32b84bb01a6 0x17a008c0110be2) (w 0x42c326812901a2 0x17e0ff819307e2 0x13fa019c0890065 0x17a03bc1a1048a)) (q (w 0xa3437d405f8122 0x22611981a3022a 0x24e14481570335 0x166a042c16d0109) (w 0x25e2ec85e30176 0x54204ec3190bdd 0xec00140a78466 0x19a40b081bd09f2))) (q (q (w 0xee07385790cae 0x80406381bb0125 0x5a407f86368153 0x35c260807104b6) (w 0x152432b8573029e 0x65c2e085bf0b8a 0x2f438a407183c6 0x90402b819c8157)) (q (w 0x1d4090803880af 0xe600981ed00ee 0x14602884690d6d 0x51203bc7090211) (w 0x136c37d832b02f6 0x2b613686990ac2 0xea058c40b0c5d 0xee0f384a3077e)))))))) (q (q (q (q (q (q (q (w 0x8cc29e81c70145 0x13ca051c1a303ee 0x7c432e82610066 0x19a421180948067) (w 0x65c0f081b90c82 0x7dc04440b981ce 0x1de03b84c68113 0x3aa05ac1730169)) (q (w 0x2f631186c50686 0xf4c2bb863f09ae 0x12cc12a81ff0a46 0x6641dd833707ee) (w 0x17b42eb85eb0892 0xd9401885f10bc6 0x34c00485e50026 0x1b8c26b40c7825a))) (q (q (w 0x1154199837d0096 0x12e19b80d30be2 0x12a063c0c70bdd 0x11c12882630d9e) (w 0x195419b83f30206 0x47c00981350062 0xa240c78092808f 0x8e437c83ab06e6)) (q (w 0x4c02381df0966 0x65c2eb40478226 0x11e04c85d9008e 0xce01b82390065) (w 0x11e2f780c7008e 0x33432e8311016d 0x12e1b381f101aa 0x9e0378049004d)))) (q (q (q (w 0x11423a84770301 0x1261e28300808b 0x13040b282db028d 0x170437683a5097a) (w 0xa049c5710b6a 0xe02001c4f901c2 0xf2c02b4099879a 0x2c10e40578566)) (q (w 0x1412005c3cb07fe 0x3cc37085ed0b7a 0x7c406681310176 0x17c42f5803707ee) (w 0xce02580330bde 0x7c4378861300ad 0xce019811f0352 0x1be2025c3a30831))) (q (q (w 0x183c2168175011e 0xce401a40578aaa 0xf8a01ac32f066a 0x12a400540b782c6) (w 0xabc15181108017 0x3261cf8034818f 0x84c0b782cb0811 0x183c005845f0206)) (q (w 0x32e216811f00ae 0x1202066c47104f1 0x31e1fd845f018e 0x84188830f0069) (w 0x86c0be80cd018e 0x4c01980cb07fa 0x10b401e808f0c1e 0x183c216800b0956))))) (q (q (q (q (w 0x10a005c55500ae 0x48c0458007000a 0x5340c48217014e 0x68c119853d0a2a) (w 0x412002c11f006e 0xabc06480350046 0xcc0a084ab0036 0x1e1e2811f006e)) (q (w 0x10fc22d87110141 0x17c400d853b0043 0x179c01b85e50282 0x43c1e2800b0bde) (w 0xcc08f8007003e 0x11ac1b340078bd2 0x102c26985be803f 0x84003809900ca))) (q (q (w 0x17c405d85e70bca 0x2c2f785e9003e 0xb442044007806e 0x1c406e401f816a) (w 0x137c0678001025e 0x19c19384e10a5a 0x195c334816b0a9a 0x2e4117822d012a)) (q (w 0x17b41ba85f10176 0x148c0cb81e1013e 0xbdc00283b90bae 0x179c08f85d3000e) (w 0x81400585ef0262 0x17941fa80330bb2 0xb7c3874001806e 0xd84292804f0c56)))) (q (q (q (w 0x8b4006805d011a 0x78405c85c9045e 0x175c0308523032e 0xcc17b85d90146) (w 0x34c2f880690ba6 0xf92002c001008e 0xfb40a583e3003e 0x175a003c3c508b6)) (q (w 0xec293400b8092 0x17408d81bf07a6 0x2a411785c9001a 0x2c0f080e7010e) (w 0xfac09f815701e6 0xba4168860d087a 0x4d42018409002e 0x17b420d83c50bb2))) (q (q (w 0xdc00285e9000e 0x402385d30066 0x84c1a380248017 0x88400d84ab055a) (w 0x175c29181e1010e 0x106c1e285d90602 0x4dc02385d30bda 0xdc0008007010a)) (q (w 0x4e409b80b70066 0x142f483c50016 0x5bc1a3400b8066 0x148c0f080870442) (w 0x176404283010bae 0x1c2f6841b078a 0x942e98033006e 0x17a4005846f08da)))))) (q (q (q (q (q (w 0x5e0008047000a 0x6400a83210765 0x3140598285032a 0x784043822102de) (w 0x4d42ec85d70a46 0xdc00385ed0836 0x402385d30066 0x11bc00b80a3004a)) (q (w 0x142f4800b08da 0x562000c11f0002 0x17bc2e185550dce 0x179405d807309a2) (w 0x401885eb006e 0x1604d85e70bda 0x12c1dd80bd0aed 0x4b42eb8197083e))) (q (q (w 0x17942f68005008e 0x174c00085eb006e 0x17640c185f1023e 0x14dc1a440058066) (w 0x6e416c822d000f 0x174278854301ea 0x148c03d84190afe 0xdc2f282e30776)) (q (w 0x17bc24280010bd6 0x175c0f081970026 0x172400685d9027a 0x174c00283ed024a) (w 0x175a002c033023e 0x17a42e98089013e 0x8142f785ed01da 0x47c00280330bb2)))) (q (q (q (w 0x8e402380768017 0x400584bb0012 0x4b408385d68017 0x28436885e70b06) (w 0x17942f585e90ba6 0x17cc2ec803700b2 0xcc05785f1023e 0x4c2f782e3000a)) (q (w 0x163a000c0010016 0x1602d82bb09de 0xb0414d828b0b11 0x4cc2ff86d7064a) (w 0x3fc1e0804d009e 0x4285400b81fa 0x5e0ff83d6802b 0x3dc21182d9000d))) (q (q (w 0x14e408d86410d8a 0x1e4291800d03ce 0x17b410585a70ba6 0x149c11381990bca) (w 0x178c02385d70022 0x3b2003c5c90002 0x11c25d80d3090a 0x6403080068033)) (q (w 0x1e2f385e9066e 0x17c40bb864307ad 0x178c008856f0742 0x82400140198002) (w 0x19a404080e90082 0x9442dd40038af2 0x2c0bf81d100c6 0x160c2cb83db091a))))) (q (q (q (q (w 0xa9c00185130a8e 0x178c0cc80050202 0x292002c1e30002 0x2c03680bf04a6) (w 0xf6c363824b0266 0xf442c1832709da 0xa9c15b800300fe 0x42f181990552)) (q (w 0xc2c1400b83c6 0x2c12b83d9064a 0x19042e981ff000a 0x88432281e305ae) (w 0x179405680770bb2 0x169c00085e30332 0x104c2e4809b0bd2 0x112401885eb0742))) (q (q (w 0x17c2001c0130bda 0xc422480030156 0x17b42f485e50bd6 0xd642b640038026) (w 0xc0a082490be2 0xe2f480130bda 0x175c2f78019000d 0x1c1423385ec800b)) (q (w 0x165c00281410bd6 0x178c00185ef0022 0x1c2eb85e90002 0xd402883348007) (w 0x2b426c8413079e 0x17c40a084670d4a 0x1c001837d06fe 0x178a001c06f0bca)))) (q (q (q (w 0x19ea002c001002e 0xac29185d303ce 0x66400785c900be 0x12dc00085e3044e) (w 0x175c2f8800507da 0x1600985ef0006 0x13b4014809d0bd5 0x1e408d853f01e6)) (q (w 0x178c00885270a46 0x342eb81e70002 0x49c2e480910ba6 0x4c2f7800307da) (w 0x8042338004800f 0x1600380030b7a 0x52003c0450005 0x1e00180070cb2))) (q (q (w 0x14001806b0039 0xe000800701a6 0x68406d4005825a 0x180c20785d90e4e) (w 0x178c01380310bd6 0x179c00181f70002 0x17aa003c0050bda 0x179c0018027005e)) (q (w 0x1c2e186e7000a 0xb42f240078bda 0x142f685e7000e 0x1b9c058848e800f) (w 0xe40bf80970b86 0x17bc004863500ea 0x17b40018001000e 0x17ba003c0050136))))))) (q (q (w 0xc42f5803f00aa 0x17c402985e50282 0x179c00185ed000e 0x262338007800a) (w 0x17ec2e2857300f9 0x8ac061860909aa 0x19da005c0010bc6 0x18fc2b984d50182)) (q (w 0x3e400585af0b72 0x1bbc364808301ca 0x17c405d83170126 0x17a41d685e50012) (w 0x17bc2d385d300de 0x1c009864d027a 0x42f185e70b92 0x104c00280030366))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1831565 : (runProg 5 (evenMask 217) (s1831565,get4 s1831565 0) p1831565).2 = 0 := by rfl
set_option maxRecDepth 65536 in
private def s1825501 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 855787295844155546) (lf 8389501035) (lf 1966192)) (node (lf 12684861595) (lf 15235342531) (lf 1859763) (lf 12684861595)) (node (lf 8560118005452542083208) (lf 1513262256791076940) (lf 3473717) (lf 8560118005452542083208)) (node (lf 3691405331) (lf 17114603743) (lf 3449251) (lf 3691405331))) (node (node (lf 1204243) (lf 139100906021037) (lf 1135039063399170220) (lf 138553901154406)) (node (lf 10671579287) (lf 1663051) (lf 16980345020) (lf 10671579287)) (node (lf 1053937981860438178) (lf 14899937478) (lf 3342663) (lf 1053937981860438178)) (node (lf 103915996881045) (lf 1013431976714764448) (lf 98966247473176) (lf 103915996881045))) (node (node (lf 85772108734610) (lf 11732412989545260630046) (lf 132507192090799) (lf 85772108734610)) (node (lf 15235063971) (lf 5436448837) (lf 3227907) (lf 15235063971)) (node (lf 3288719399) (lf 122060556427418) (lf 3440987) (lf 3288719399)) (node (lf 31339772813337) (lf 195720318304324) (lf 123156577386536) (lf 31339772813337))) (node (node (lf 50031738740763) (lf 12819341489) (lf 9372022478413690945710) (lf 50031738740763)) (node (lf 56628540153895) (lf 7449747535) (lf 3260687) (lf 56628540153895)) (node (lf 62125695688745) (lf 139103053766861) (lf 3391851) (lf 62125695688745)) (node (lf 1515689) (lf 16175145129) (lf 123157516910646) (lf 1515689)))) (node (node (node (lf 13020446866) (lf 33539064504365) (lf 8389501005) (lf 126458467762266)) (node (lf 14832378013) (lf 565315) (lf 1900728) (lf 14832378013)) (node (lf 58827831894059) (lf 745555) (lf 3408183) (lf 58827831894059)) (node (lf 12148170915) (lf 14967070879) (lf 3391869) (lf 12148170915))) (node (node (lf 10403094675) (lf 16980091061) (lf 69826572574823) (lf 138554572243056)) (node (lf 14966841503) (lf 12175256455500821782594) (lf 210015244632158) (lf 14966841503)) (node (lf 4094009381) (lf 1843417) (lf 3260747) (lf 4094009381)) (node (lf 846776247694688404) (lf 876643) (lf 119856968712216) (lf 846776247694688404))) (node (node (lf 10268893331) (lf 17114325179) (lf 140203907735727) (lf 10268893331)) (node (lf 1351717) (lf 14027432139) (lf 3449251) (lf 1351717)) (node (lf 7449600047) (lf 1810525) (lf 3490145) (lf 7449600047)) (node (lf 12416639157) (lf 1892455) (lf 139649252048936) (lf 12416639157))) (node (node (lf 102814874558611) (lf 104466222612656) (lf 132507192107185) (lf 102814874558611)) (node (lf 127005338443943) (lf 7449862223) (lf 3490073) (lf 127005338443943)) (node (lf 132503030849709) (lf 1135030266232520908) (lf 3375473) (lf 132503030849709)) (node (lf 34638710399003) (lf 13355938164705535475786) (lf 138550679928886) (lf 34638710399003)))) (node (node (node (lf 1679517) (lf 68723570860061) (lf 139104127639757) (lf 139652607492186)) (node (lf 4228112411) (lf 1671365) (lf 15571026104) (lf 4228112411)) (node (lf 102816082665643) (lf 186923151409220) (lf 3359035) (lf 102816082665643)) (node (lf 12282388627) (lf 17114587295) (lf 3506557) (lf 12282388627))) (node (node (lf 12013756563) (lf 139100905971869) (lf 69826572574767) (lf 12013756563)) (node (lf 15100813471) (lf 120410416439491) (lf 1720444884026638398) (lf 15100813471)) (node (lf 11879686309) (lf 52232909905995) (lf 3342673) (lf 11879686309)) (node (lf 11437260579666835947542) (lf 7181459523) (lf 131951596797976) (lf 11437260579666835947542))) (node (node (lf 12282159251) (lf 17114325167) (lf 140203773485231) (lf 12282159251)) (node (lf 29140078370853) (lf 14832771277) (lf 3383707) (lf 29140078370853)) (node (lf 16040468655) (lf 6241869853) (lf 3424613) (lf 16040468655)) (node (lf 12416639129) (lf 131407277777095) (lf 123157382692916) (lf 12416639129))) (node (node (lf 837756402579759250) (lf 103366442483872) (lf 1085498367919587536) (lf 837756402579759250)) (node (lf 127005875298467) (lf 13893198023) (lf 3178785) (lf 127005875298467)) (node (lf 16174686381) (lf 1826911) (lf 3482023) (lf 16174686381)) (node (lf 103916399648939) (lf 130307900334251) (lf 128655343566906) (lf 103916399648939)))) (node (node (node (lf 1433759) (lf 12685107373) (lf 1135039063399416012) (lf 138553498501216)) (node (lf 10805829787) (lf 127007486173379) (lf 208915598639164) (lf 10805829787)) (node (lf 102816082649251) (lf 14967054535) (lf 3277119) (lf 102816082649251)) (node (lf 11363464596172608782372) (lf 1585320401457348640) (lf 3441023) (lf 11363464596172608782372))) (node (node (lf 1946361877) (lf 69823216705583) (lf 110620845065368920025317422) (lf 1946361877)) (node (lf 6644080675) (lf 1053955576194228418) (lf 3162371) (lf 6644080675)) (node (lf 15906218149) (lf 122610379350219) (lf 3490133) (lf 15906218149)) (node (lf 855785096552431766) (lf 15772442819) (lf 100066832859176) (lf 855785096552431766))) (node (node (lf 119307280490633) (lf 140200551866527) (lf 9372026984762366017710) (lf 119307280490633)) (node (lf 99517413531813) (lf 15906611405) (lf 3326221) (lf 99517413531813)) (node (lf 12819226791) (lf 8389369885) (lf 3408231) (lf 12819226791)) (node (lf 12416622761) (lf 1071984270166769830) (lf 139650057355316) (lf 12416622761))) (node (node (lf 4093878299) (lf 13356277955) (lf 1085497268139327664) (lf 4093878299)) (node (lf 1035927981128999074) (lf 16040845519) (lf 3211569) (lf 1035927981128999074)) (node (lf 3691421747) (lf 69825498701855) (lf 3473779) (lf 3691421747)) (node (lf 105015911276699) (lf 1062978719843958954) (lf 1785946) (lf 105015911276699))))) (node (node (node (node (lf 1335443) (lf 846779546229620890) (lf 8389533805) (lf 2064508)) (node (lf 14832345243) (lf 15235375299) (lf 1851570) (lf 14832345243)) (node (lf 8560118009301034123400) (lf 123159329751244) (lf 3506485) (lf 8560118009301034123400)) (node (lf 3959840787) (lf 15101321375) (lf 3187075) (lf 3959840787))) (node (node (lf 1812111379) (lf 139100906021021) (lf 1957999) (lf 131957099724906)) (node (lf 12819095707) (lf 58829979623499) (lf 139104060407996) (lf 12819095707)) (node (lf 3288703019) (lf 14899937430) (lf 3162443) (lf 3288703019)) (node (lf 846777897163571364) (lf 1013431976446263456) (lf 100065759117336) (lf 846777897163571364))) (node (node (lf 98966516727957) (lf 12819325111) (lf 132507192058063) (lf 98966516727957)) (node (lf 11476983971) (lf 6241787981) (lf 3326211) (lf 11476983971)) (node (lf 4228259887) (lf 999920078253801626) (lf 3318163) (lf 4228259887)) (node (lf 31339772715033) (lf 195720318304292) (lf 128654135607336) (lf 31339772715033))) (node (node (lf 50031738707987) (lf 12819308721) (lf 1974385) (lf 50031738707987)) (node (lf 56628540137507) (lf 5302214727) (lf 3293455) (lf 56628540137507)) (node (lf 62125695672361) (lf 139103053766813) (lf 3457387) (lf 62125695672361)) (node (lf 1515673) (lf 131957033582760) (lf 126456051843126) (lf 1515673)))) (node (node (node (lf 1245321) (lf 33539064504349) (lf 139104396091627) (lf 128657491050586)) (node (lf 12684861589) (lf 630853) (lf 1769656) (lf 12684861589)) (node (lf 58827831861283) (lf 680003) (lf 3424567) (lf 58827831861283)) (node (lf 12148170899) (lf 140202699612367) (lf 3416479) (lf 12148170899))) (node (node (lf 12013707411) (lf 16980091053) (lf 62129856897103) (lf 139654083887216)) (node (lf 8191210140627843104918) (lf 12175328513094859710530) (lf 210015244632126) (lf 8191210140627843104918)) (node (lf 7315365933) (lf 1777817) (lf 3342667) (lf 7315365933)) (node (lf 846777897163456660) (lf 811075) (lf 123155503644696) (lf 846777897163456660))) (node (node (lf 10671562903) (lf 12819292335) (lf 131407411994831) (lf 10671562903)) (node (lf 29139809902627) (lf 13758980293) (lf 3482023) (lf 29139809902627)) (node (lf 11879702699) (lf 6510321755) (lf 3514795) (lf 11879702699)) (node (lf 101717107974313) (lf 1612349146651181126) (lf 100067638165556) (lf 101717107974313))) (node (node (lf 120409073885339) (lf 104466222612640) (lf 132507192074417) (lf 120409073885339)) (node (lf 127005875314855) (lf 14027448523) (lf 3162395) (lf 127005875314855)) (node (lf 11879702697) (lf 1008927827197264028) (lf 3408241) (lf 11879702697)) (node (lf 34638576115755) (lf 13355938164705535475754) (lf 1523770) (lf 34638576115755)))) (node (node (node (lf 1679533) (lf 68723570810909) (lf 139104127639725) (lf 126458870415456)) (node (lf 6375596059) (lf 1630279) (lf 2072701) (lf 6375596059)) (node (lf 102815948431523) (lf 186923151409172) (lf 3391803) (lf 102815948431523)) (node (lf 12550824099) (lf 1843297) (lf 3359103) (lf 12550824099))) (node (node (lf 801725406134829203) (lf 9298010295745849426076) (lf 69826438324327) (lf 801725406134829203)) (node (lf 1008894837821505688) (lf 129206509461699) (lf 17114710238) (lf 1008894837821505688)) (node (lf 12685025453) (lf 12765570287955625001034) (lf 3375445) (lf 12685025453)) (node (lf 855785096552530086) (lf 15772475619) (lf 138548666662936) (lf 855785096552530086))) (node (node (lf 12282224791) (lf 17114325151) (lf 140203773452495) (lf 12282224791)) (node (lf 3020234789) (lf 15906513101) (lf 3178765) (lf 3020234789)) (node (lf 11745452199) (lf 6510321741) (lf 3457381) (lf 11745452199)) (node (lf 1515703) (lf 1071984270166999238) (lf 126455917625396) (lf 1515703))) (node (node (lf 981871590655615122) (lf 4765294659) (lf 1085498367919587504) (lf 981871590655615122)) (node (lf 127005875364007) (lf 16040714443) (lf 3277089) (lf 127005875364007)) (node (lf 16174686377) (lf 69825498701915) (lf 3359091) (lf 16174686377)) (node (lf 103916399648923) (lf 1071986469458690250) (lf 131953878499386) (lf 103916399648923)))) (node (node (node (lf 1695903) (lf 12685107357) (lf 1135039063399415980) (lf 139653010145376)) (node (lf 10805829783) (lf 15503777987) (lf 139104127525053) (lf 10805829783)) (node (lf 129205167055019) (lf 14967054487) (lf 3350935) (lf 129205167055019)) (node (lf 11363464596172608782356) (lf 123709890961617) (lf 3473791) (lf 11363464596172608782356))) (node (node (lf 3556974613) (lf 69823216705567) (lf 132507192090855) (lf 3556974613)) (node (lf 3422871587) (lf 1053962173263995074) (lf 3187075) (lf 3422871587)) (node (lf 15906349229) (lf 122610379350171) (lf 3539285) (lf 15906349229)) (node (lf 855784546461073558) (lf 15772442787) (lf 102265856147496) (lf 855784546461073558))) (node (node (lf 119309428007061) (lf 140200551833775) (lf 8855513644349823500462) (lf 119309428007061)) (node (lf 94569275629730) (lf 8707854109071898132676) (lf 3162383) (lf 94569275629730)) (node (lf 16040452263) (lf 123709890977997) (lf 3424615) (lf 16040452263)) (node (lf 1515701) (lf 1071983720075411622) (lf 102266795671606) (lf 1515701))) (node (node (lf 6241361947) (lf 13624713411) (lf 811091) (lf 6241361947)) (node (lf 1035927981531652258) (lf 8781650092566125297862) (lf 3375413) (lf 1035927981531652258)) (node (lf 3959857203) (lf 69825364451359) (lf 3506547) (lf 3959857203)) (node (lf 102816351084699) (lf 1071985919098699946) (lf 1835104) (lf 102816351084699))))) (node (node (node (node (lf 1597587) (lf 855786745484361882) (lf 7584194637) (lf 2080894)) (node (lf 10805813397) (lf 1017924579749298371) (lf 15638143161) (lf 10805813397)) (node (lf 8560118009301034107016) (lf 131955422773452) (lf 3522869) (lf 8560118009301034107016)) (node (lf 12282405043) (lf 14967070927) (lf 3219847) (lf 12282405043))) (node (node (lf 3422773267) (lf 12685058221) (lf 62129856929895) (lf 138554169589866)) (node (lf 14966579355) (lf 58829979639883) (lf 2089087) (lf 14966579355)) (node (lf 3020251173) (lf 14497136790) (lf 3195211) (lf 3020251173)) (node (lf 846777897163571348) (lf 1859683) (lf 102264782405656) (lf 846777897163571348))) (node (node (lf 1237015) (lf 12819325103) (lf 132507192058031) (lf 1237015)) (node (lf 15235080355) (lf 6241755205) (lf 3350935) (lf 15235080355)) (node (lf 7449468971) (lf 120960977551514) (lf 3408225) (lf 7449468971)) (node (lf 31339638497305) (lf 195719646969892) (lf 131952670539816) (lf 31339638497305))) (node (node (lf 10404224882845128286226) (lf 12685090993) (lf 1657386792662171728) (lf 10404224882845128286226)) (node (lf 100616656707747) (lf 7449731147) (lf 3326223) (lf 100616656707747)) (node (lf 1369121227842879528) (lf 139103322218701) (lf 3285391) (lf 1369121227842879528)) (node (lf 12416524441) (lf 1925227) (lf 128655075131446) (lf 12416524441)))) (node (node (node (lf 147339658756124) (lf 68723570860085) (lf 132507057873101) (lf 131956025983066)) (node (lf 14832345237) (lf 1614018) (lf 15571026104) (lf 14832345237)) (node (lf 10994520702001000833058) (lf 679955) (lf 3522871) (lf 10994520702001000833058)) (node (lf 12550856883) (lf 140202699612319) (lf 3441021) (lf 12550856883))) (node (node (lf 10403111059) (lf 16980091037) (lf 62129856897071) (lf 139654889193596)) (node (lf 1318945) (lf 120410282221763) (lf 210015244501054) (lf 1318945)) (node (lf 12684992683) (lf 15101272217) (lf 3178833) (lf 12684992683)) (node (lf 1499191) (lf 811043) (lf 126454038577176) (lf 1499191))) (node (node (lf 12282175639) (lf 12819292319) (lf 131407411994799) (lf 12282175639)) (node (lf 2751766563) (lf 14832738507) (lf 3514795) (lf 2751766563)) (node (lf 11879702695) (lf 68725987057755) (lf 3375461) (lf 11879702695)) (node (lf 12416639157) (lf 1612349146651181094) (lf 102266661453876) (lf 12416639157))) (node (node (lf 120409073901723) (lf 104466222547104) (lf 132507057856689) (lf 120409073901723)) (node (lf 100617059360931) (lf 14027448519) (lf 3195163) (lf 100617059360931)) (node (lf 16174686383) (lf 1135030266232520860) (lf 3441009) (lf 16174686383)) (node (lf 11584834534455804051498) (lf 131407546245323) (lf 123157785346106) (lf 11584834534455804051498)))) (node (node (node (lf 13691617436) (lf 11658617006051033448476) (lf 139104396091597) (lf 128657893703776)) (node (lf 6375596055) (lf 179225630400578) (lf 208915598770268) (lf 6375596055)) (node (lf 129204227498147) (lf 1531274456344330260) (lf 3440955) (lf 129204227498147)) (node (lf 12550824083) (lf 53332690051153) (lf 3383707) (lf 12550824083))) (node (node (lf 1220629) (lf 1564735) (lf 69826438291535) (lf 1220629)) (node (lf 2885984291) (lf 129207314800843) (lf 17114710206) (lf 2885984291)) (node (lf 15906250925) (lf 12765570287955625000986) (lf 3391829) (lf 15906250925)) (node (lf 855785096552530070) (lf 15504007363) (lf 139648178307096) (lf 855785096552530070))) (node (node (lf 819742003801809042) (lf 105015911309487) (lf 140203773452463) (lf 819742003801809042)) (node (lf 3557105701) (lf 14832738501) (lf 3195149) (lf 3557105701)) (node (lf 12819226795) (lf 8389402717) (lf 3539301) (lf 12819226795)) (node (lf 12416639145) (lf 1071984270166999206) (lf 131953475846196) (lf 12416639145))) (node (node (lf 1286173) (lf 5033730115) (lf 1085498367919390896) (lf 1286173)) (node (lf 819750800968704162) (lf 14966972615) (lf 3244331) (lf 819750800968704162)) (node (lf 1080961229026328744) (lf 53332690034719) (lf 3391859) (lf 1080961229026328744)) (node (lf 103916399583387) (lf 1071986469458690218) (lf 138550948364346) (lf 103916399583387)))) (node (node (node (lf 1695919) (lf 16980091067) (lf 1080994218401956012) (lf 128658296356966)) (node (lf 12819112095) (lf 15503843527) (lf 16980476124) (lf 12819112095)) (node (lf 129205167022243) (lf 14564253847) (lf 3547567) (lf 129205167022243)) (node (lf 11363446580124630417428) (lf 123709622460577) (lf 3506559) (lf 11363446580124630417428))) (node (node (lf 3557007381) (lf 69823216672815) (lf 140203907735787) (lf 3557007381)) (node (lf 11208532131) (lf 5167996997) (lf 3195139) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 122610245001371) (lf 3359067) (lf 8707709976289488486564)) (node (lf 1515577) (lf 1053968771877191842) (lf 1376296) (lf 1515577))) (node (node (lf 1269787) (lf 140200551833759) (lf 9372026984762365821102) (lf 1269787)) (node (lf 98967322140834) (lf 5436465223) (lf 3211535) (lf 98967322140834)) (node (lf 16040583343) (lf 139103322218715) (lf 3457383) (lf 16040583343)) (node (lf 12416622761) (lf 16175145191) (lf 1490998) (lf 12416622761))) (node (node (lf 6241624093) (lf 15235326147) (lf 679987) (lf 6241624093)) (node (lf 26940786663461) (lf 62128917192783) (lf 3391797) (lf 26940786663461)) (node (lf 3959873587) (lf 15101321435) (lf 3539315) (lf 3959873587)) (node (lf 855787295844221098) (lf 1941613) (lf 1884262) (lf 855787295844221098))))) (node (node (node (node (lf 1597603) (lf 1548349) (lf 68727060930605) (lf 123159932829786)) (node (lf 12684894365) (lf 5167947843) (lf 1900760) (lf 12684894365)) (node (lf 58827831877675) (lf 131956429430990) (lf 3359031) (lf 58827831877675)) (node (lf 12550840499) (lf 17114587355) (lf 3375485) (lf 12550840499))) (node (node (lf 10134659219) (lf 12685058205) (lf 69826572574827) (lf 139653681234026)) (node (lf 12819095703) (lf 58829979607107) (lf 69826438225983) (lf 12819095703)) (node (lf 7315234859) (lf 14899789974) (lf 3244363) (lf 7315234859)) (node (lf 828761849185206420) (lf 843875) (lf 1245208) (lf 828761849185206420))) (node (node (lf 1252030385236402194) (lf 12819325087) (lf 140203907735759) (lf 1252030385236402194)) (node (lf 15235113123) (lf 7315497029) (lf 3416479) (lf 15235113123)) (node (lf 4228243495) (lf 122060489179290) (lf 3440993) (lf 4228243495)) (node (lf 1405154423445192728) (lf 195720318058532) (lf 138549740404776) (lf 1405154423445192728))) (node (node (lf 10404368998033204142098) (lf 855787295642878112) (lf 1657386792662171696) (lf 10404368998033204142098)) (node (lf 100617059377319) (lf 6375989319) (lf 3277079) (lf 100617059377319)) (node (lf 11879702701) (lf 139103322218653) (lf 3309935) (lf 11879702701)) (node (lf 1531963) (lf 61030076801099) (lf 131953610063926) (lf 1531963)))) (node (node (node (lf 1417373) (lf 68723570860077) (lf 132507057873069) (lf 138553095848026)) (node (lf 14832607389) (lf 13691822274) (lf 15571026104) (lf 14832607389)) (node (lf 10994736874783114616866) (lf 5570600981) (lf 3178809) (lf 10994736874783114616866)) (node (lf 12282388643) (lf 17114587343) (lf 3473789) (lf 12282388643))) (node (node (lf 12013723795) (lf 139100905971885) (lf 69826572574799) (lf 12013723795)) (node (lf 1297054836638056472) (lf 129207314784459) (lf 1720444884026638398) (lf 1297054836638056472)) (node (lf 15906218155) (lf 1794139) (lf 3211601) (lf 15906218155)) (node (lf 11437260579666835947558) (lf 7181492323) (lf 128653061865496) (lf 11437260579666835947558))) (node (node (lf 10671546515) (lf 17114325175) (lf 140203773485263) (lf 10671546515)) (node (lf 3557072931) (lf 15906480331) (lf 3547567) (lf 3557072931)) (node (lf 12819243183) (lf 8389369947) (lf 3391845) (lf 12819243183)) (node (lf 12416639145) (lf 1612345298024710182) (lf 1474612) (lf 12416639145))) (node (node (lf 120409073868947) (lf 104465954111648) (lf 132507057660081) (lf 120409073868947)) (node (lf 127005338427555) (lf 14966989007) (lf 3277083) (lf 127005338427555)) (node (lf 11879686313) (lf 1135030266232406172) (lf 3457393) (lf 11879686313)) (node (lf 11584834534455804051482) (lf 131407546245291) (lf 126456320278586) (lf 11584834534455804051482)))) (node (node (node (lf 148439304618014) (lf 12685107381) (lf 139104396091565) (lf 131956428636256)) (node (lf 6375858207) (lf 13893165251) (lf 208915598770236) (lf 6375858207)) (node (lf 129205167038635) (lf 186923151294484) (lf 3309885) (lf 129205167038635)) (node (lf 1482805) (lf 1585320401457348688) (lf 3408255) (lf 1482805))) (node (node (lf 3556941843) (lf 69823216705591) (lf 69826438291503) (lf 3556941843)) (node (lf 3422855203) (lf 129207314768067) (lf 17114579134) (lf 3422855203)) (node (lf 12684992677) (lf 12765570287405265141786) (lf 3424597) (lf 12684992677)) (node (lf 828762948696850582) (lf 15504007331) (lf 98967321215016) (lf 828762948696850582))) (node (node (lf 10330428900450345598996) (lf 140200551866543) (lf 9372026984762366017742) (lf 10330428900450345598996)) (node (lf 3557138469) (lf 15906480325) (lf 3293453) (lf 3557138469)) (node (lf 16040452267) (lf 8389369933) (lf 3359079) (lf 16040452267)) (node (lf 12416639129) (lf 1044962122311188646) (lf 138550545711156) (lf 12416639129))) (node (node (lf 1946378261) (lf 6644392003) (lf 1085498367650955440) (lf 1946378261)) (node (lf 1035923583082487970) (lf 16040714439) (lf 3309867) (lf 1035923583082487970)) (node (lf 1466419) (lf 69825498701903) (lf 3424627) (lf 1466419)) (node (lf 105015911276715) (lf 1071986469458493610) (lf 139650460008506) (lf 105015911276715)))) (node (node (node (lf 13825851550) (lf 139100906021045) (lf 1135037413930401964) (lf 131956831289446)) (node (lf 14966595743) (lf 126457663250626) (lf 16980476092) (lf 14966595743)) (node (lf 837765199746654370) (lf 14966907031) (lf 3211591) (lf 837765199746654370)) (node (lf 11363464594523139899412) (lf 1013431976714764496) (lf 92369177608216) (lf 11363464594523139899412))) (node (node (lf 99516339626131) (lf 69823216672799) (lf 132507192090831) (lf 99516339626131)) (node (lf 11476967587) (lf 7315497035) (lf 3219847) (lf 11476967587)) (node (lf 3288719403) (lf 122060556427466) (lf 3391835) (lf 3288719403)) (node (lf 31339772813353) (lf 7315677253) (lf 119858042454056) (lf 31339772813353))) (node (node (lf 50031738724379) (lf 9371806279240076607646) (lf 9372026984762097385646) (lf 50031738724379)) (node (lf 98967590576290) (lf 6376005711) (lf 3244303) (lf 98967590576290)) (node (lf 8781505959783715651750) (lf 123709890977949) (lf 3359083) (lf 8781505959783715651750)) (node (lf 12416622745) (lf 15638257833) (lf 119858981978166) (lf 12416622745))) (node (node (lf 10805813403) (lf 13624729795) (lf 203416228479026) (lf 10805813403)) (node (lf 6789194545579406164104) (lf 62128917192781) (lf 3424565) (lf 6789194545579406164104)) (node (lf 3691405347) (lf 123710025195679) (lf 3252619) (lf 3691405347)) (node (lf 855787295844221082) (lf 7584194667) (lf 1917034) (lf 855787295844221082))))))
set_option maxRecDepth 65536 in
private def p1825501 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1632317c04d0649 0x5a318c4950992 0x161426e463389ba 0x18d60008017097a) (w 0x12aa31bc2b10509 0x85c0ff4639846e 0x104400a4217830e 0x165428344118826)) (q (w 0x12e42c184d28a0f 0xfe231dc001001a 0x231ec3b9056e 0x10941e644b98972) (w 0x135625f84d48c7f 0x137626e8641801a 0xfec09d82cf0029 0x88c208464387ea))) (q (q (w 0x191e1b080148c8b 0x6ba324c4d10a65 0x132c2a941af81c2 0x154e03783408997) (w 0x1572325c0350625 0x111c259455d8ae2 0x96412b801e8c9b 0x966167849c84af)) (q (w 0x7a327c2cf0689 0x10041f4465182ba 0xffc1f546538752 0x4741fd46558752) (w 0x196617b86508caf 0x2086c13f0219 0x4fe25f84bd0756 0xf0a12cc2cd04b1)))) (q (q (q (w 0x16542ab44bf874e 0x5ec10681988cb7 0x197e114849e8cbb 0x122a330c1db0911) (w 0x1344288466383a6 0x1222332c1ed0a23 0xe1c193466783a6 0x19ae2ca85928cd3)) (q (w 0x14d2336c4cb0a01 0x78424445358b16 0x14e42a585028cdf 0x14e2339c19d0ce3) (w 0x72c0db44cd899a 0x8ac00a41cb830a 0x133e26785048a73 0x6d2282c3810645))) (q (q (w 0xc8a33ac1850392 0xca4282467786e2 0xf7c0ee84888a0b 0x69c11380408cf3) (w 0xca4243467b8346 0x19fe2c585888cfb 0xd1a340c3df0cdd 0x119a341c385056a)) (q (w 0x1a162c984d10ad2 0x12fa343c18d0369 0x161427646898806 0x1a2e0c381fe89db) (w 0xba625682e90955 0x13a2275c58309d5 0x105c00a44e98a96 0x153e2c5854e8d1b))))) (q (q (q (q (w 0x13f2347c37d0645 0x76c24544fd8b16 0x1a4e17084a88d23 0x7a2c9c6490b25) (w 0x3ac0e5464982b2 0x1a5622984b28397 0x90c3434697871e 0xe9c21483cc8d0f)) (q (w 0x1a6e1d383ca8d33 0x1054346469d8852 0x1a8621a84a88d3f 0x812351c2290941) (w 0x100c24a46a580de 0x1aa60de848a8d4f 0x131600b84c509c9 0x1a4a272c253003d))) (q (q (w 0x100c24b469385be 0x13842b285188d57 0x1532120c0170482 0x164c25445198cb6) (w 0x10f621e84b28b27 0x125432dc66b0b0d 0x1abe0ef84888d5b 0xf4a358c1df0915)) (q (w 0xb6434646b38886 0x8a40d2468d8112 0x1ade12784b68d6b 0x15cc1f4833108fd) (w 0x191a198c4d10abe 0x29c136455f86c6 0x8ac2af409b8136 0x1282323c49d093e)))) (q (q (q (w 0x157c00a86b9845a 0x1aee3238417082a 0x17ea35ec44508ed 0x111407a46bf8652) (w 0x1c14d83d307ae 0x110c029801e8d83 0x1b041e98327088a 0xd9c20f46c18536)) (q (w 0x1aca20fc2d9002a 0x3bc1ea46b3853a 0x8b429c46c3888a 0x1b1607581028a73) (w 0xa3a017c02f00a9 0x148a147c27b0596 0x7140ce42cb8b06 0xf0a291c03b01aa))) (q (q (w 0xa8c31d466d8cda 0xccc02f8063054e 0x1b1e083810b066a 0x10e427185430acd) (w 0x18c42a84439802e 0x100424a45678782 0x12e625d84b88c63 0x3225dc03b0625)) (q (w 0x137400b44d389a6 0x12f62c284bc89bb 0x1252364c401092d 0x10cc1e646cb86aa) (w 0x3f607e84668d9b 0xd1a367c4330795 0xea41e146d18572 0x1b561ae84a08da7)))))) (q (q (q (q (q (w 0x12a236bc2350959 0x81c24c46d9884e 0xc00283bc8db7 0x13442b9847e8dbb) (w 0xe9c07183cc8ae7 0x1b862c0855a8dbf 0x160428546e38b32 0x1b9607083cc8a17)) (q (w 0x12a2373c03b0339 0x13262ad84c90b32 0x1ac22adc4290951 0x35425f46e98656) (w 0x1bb636e84828dd7 0xcd2377c3fd093d 0xeec32b46f180ba 0x1bce32d84a88caf))) (q (q (w 0x196c24c46f5892a 0x1be622f83f28def 0x12522b4c5950ad1 0x1252263c4c70b12) (w 0x13462ab84d10b0e 0x1bee1f9848103fd 0x1b4237ec20d0931 0x1522368c00500de)) (q (w 0x137c00b45498a96 0x152e1ff86d289bf 0x1c22b7c5710add 0x147428646d38062) (w 0x100c268869c8a1b 0x147635481b089a3 0x120a2a8c5810aa1 0x131c2b546a9831a)))) (q (q (q (w 0x160429b44c788ca 0x1bfe0bd81988a6f 0x14661e585190781 0x187226dc58309b5) (w 0xc9a2c1c3a70752 0xe4425b4701814e 0x1c1610e84a08e07 0x7a383c2d108e9)) (q (w 0x5e42ed470984a2 0xe44384470b82f6 0x1c2625984b5071e 0x12da337c3e10cdd) (w 0x1396223844909ca 0x111c2728391003d 0x7a223c7090892 0x12d2272c391071e))) (q (q (w 0x15d423f470984a2 0x1c3616983028aeb 0xd961b283670029 0x4ec04082590029) (w 0x1072387c341067e 0x6ea388c011001e 0x3ac0d9471381e2 0x1064009841a8e2b)) (q (w 0x7f404086428833 0xe9c1e6441b840a 0x155e2b48556879b 0x15a6058806d0155) (w 0x190e04c807f0165 0x127a38bc34d0929 0x135427c4719843a 0x20b2c165001a))))) (q (q (q (q (w 0xcac24544bd897a 0x13e6194848a89ab 0x1aaa1cec39d08f1 0x135a2c4c58b0b12) (w 0x12b226bc00d0a86 0x48238dc23f06f2 0x136c00b471d825e 0x1c7e14e82fa89b7)) (q (w 0x52390c411093d 0x1282391c40d081e 0x9aa346c49f0d1a 0x162c2b0407f80fe) (w 0x13fe2c084fe8ac3 0x11da2b1c5710ac5 0x9c2177c2f905de 0x87436a45718d1a))) (q (q (w 0x436091810c8d1b 0x1c4a091c3b70d85 0xc437646c3831e 0x14661d385188063) (w 0x2260c4c10001 0x136400640018986 0x130e2708016801b 0x11fa00bc4e3002d)) (q (w 0x15dc23f44d98af2 0x138e2bd847e89c3 0x14f223fc57d08fd 0x162c289453d8b2a) (w 0x14fe2c5853e8a27 0x13822bac58b0ae9 0x161429244e18b02 0x13062bf84c08a4b)))) (q (q (q (w 0x130a294c5650a51 0x150c00b44c38aca 0x628d8000802f 0x1b02006c51b0019) (w 0x34c25f451b876a 0xfcc09783fa81a7 0x159615b82848a87 0x69c0d2813701b5)) (q (w 0x15e606a865c8aef 0x150e1f985430841 0x6d22bdc01100e1 0x62406d457d80a2) (w 0x120a2bfc1a50356 0x62424145818772 0x8dc25645858776 0x160c20083c08b17))) (q (q (w 0x1b0605280708b2b 0x162c2f386d90bc9 0x1b361d786cc8ddb 0x16962d2858b0b45) (w 0x2ca077c0ef07b5 0x16942da409f813e 0xbfc17e84dc8b4b 0xbfe08e841a85fb)) (q (w 0x106e00482810649 0x18ca26ec3ad0c69 0x13c405744ed89da 0x1dc01d84b900c2) (w 0xeb419a83990046 0x14fc2a483130756 0x165c2ce853709c2 0xa2c18840778b32))))))) (q (q (q (q (q (q (w 0x82425c84d306a6 0xeac1d6803d006e 0x13f42ba819d0dfe 0x13ca1a9c17b0a6a) (w 0xeae05782ab0a52 0x13ce2c585750b2d 0x1042294c18f01ed 0x8b624e84a1045a)) (q (w 0x122a032c4ed00c9 0x5ec2ba44ed83c6 0x104429c849e8b3b 0x1c9617683028e27) (w 0x1242393c5970951 0xd2c189449183c6 0x23c1b547298076 0xb2e16584d28e57))) (q (q (w 0x1b32396c1d30bb9 0x3440cc472f81c2 0x1340da40d18412 0x82602683228333) (w 0xf1431982c70c81 0xc4c01d859e8e63 0x1cca39ac32b0e67 0x1cce39a848b03c6)) (q (w 0x9dc11c82e509b9 0x12b4254806300c2 0x19ac2b983350666 0x5ec39985330a7a) (w 0x16fc1b9834b0612 0x154437783c280c3 0xd4c2cb40638b32 0x1bfc103806308f6)))) (q (q (q (w 0x18e06a859909fe 0x714245832b0b4d 0x13b226ec063037a 0xc3425c46ef8656) (w 0xdcc2fc44b98616 0xec33984ba8e67 0x198c0f185a48ce7 0x169624581bd0ce6)) (q (w 0x169c39ac1c50ce5 0x169606a85a50656 0x133c19a81e90335 0x12ec299853b0a7a) (w 0xc240bd81c50076 0xd2c2d241e98696 0x17e40bd81e70612 0x1da26ec4dd0e66))) (q (q (w 0xdcc1a5830902f6 0x13560e984d480ef 0x162c0f485e90b66 0x183c1b98077095a) (w 0xc3c1e2407789ba 0xc3e0ce81e988f6 0x182068c17b01a1 0x1bbc2da406180ee)) (q (w 0x5ec06a873500ef 0x18441a583090b92 0xcac2d5406180c2 0xf160de81c50916) (w 0xec26ec6ef0b55 0x3541e2817b033a 0xd2425d84dc8a77 0x13341d48615045a))))) (q (q (q (q (w 0x14ec27d85030ae6 0xc2430c85c102f6 0xf4a030c0610c0e 0x1842e744dd8876) (w 0xd841b1871280c3 0x1c3c24e45a5845a 0x9a2308c4a10c1f 0x3541e3470f83a6)) (q (w 0x1bac21b8730878f 0xf6a21bc0d5074e 0xf40cd46eb8536 0xfd2389c17b0416) (w 0x2420883bb022a 0xd1c178827f0572 0xc84025804900e2 0x1382025c32b0646))) (q (q (w 0xbf208ac30b0762 0x586233846502c2 0xbf61e1847b06a5 0x18e2de80630951) (w 0x16f21a9c3630d71 0x58431143b181aa 0xea41fe86bb0822 0x1c4c2cd856f0786)) (q (w 0x12842a8836301a2 0x1bfc103849f07fa 0x168a0b0c59909fe 0x157a398c1e303a6) (w 0x1cc439bc269026a 0x674103803b0942 0x11a39cc17b0dfe 0x15c261830d09ce)))) (q (q (q (w 0x1cc4056803b0e6a 0x157c09a826904da 0x191c30883490936 0x191c39c850309d2) (w 0x18e411a823902f6 0xddc1d881610956 0x16f4031837106f2 0x15e02585b0808f)) (q (w 0x16642cb855105f9 0x1c3c376406387fa 0xd4c2af8411026a 0x1aec24d84ad046a) (w 0x17fa031c64700c6 0x132c11683c30752 0x128410386ff0a02 0x18e32383fd00c6))) (q (q (w 0x157c208804b0b5d 0x108c02b842706c2 0x19b2025c55f06c2 0xec39a819d08f6) (w 0xff41a986bb0096 0x1741a0404b8692 0x1bfc27d851103de 0x79c02584a1040e)) (q (w 0xdc4253864702f6 0x16f402380d500c6 0x12e37785ae808f 0xf0c1d484110bfd) (w 0x35402bc3fd06a6 0x191c25485990aa2 0x184424d873680c7 0x153433584ab046a)))))) (q (q (q (q (q (w 0x18c1b880d500ae 0x16c202bc1bd0c8e 0x12c21380638dde 0x191c1a986bb0822) (w 0x11c2de8057038a 0x15e08a810e808f 0xc4208ac693072d 0x19b20b0c30b050e)) (q (w 0xec313819d0752 0x16d41fe841101aa 0x5ec1a986ef0c8e 0x71403b42878b92) (w 0x11c2e4828700ef 0x11433b404780c2 0x165c0d884ad050f 0xc3425e42fd8a12))) (q (q (w 0x11c30143b18616 0x1554267853a808f 0xff430a83a90786 0x170406a86470b4a) (w 0x11e03080470c32 0x12f2030c3ad027d 0x173a09fc4d302c2 0x4fc3194047808e)) (q (w 0xddc08a413f89b6 0x2ba09fc13f022b 0x4cc278823300ea 0xb84135826f09b6) (w 0xe642548397015a 0x2be27f857880eb 0xd54099c6fd0b1a 0x1840f484e082c3)))) (q (q (q (w 0x18cc06a819f006e 0x8ec0bd820d022a 0x163427f85510472 0x16442a485870cd6) (w 0x4fa0f4c3550dfa 0xdc33580cf01ae 0x5ec37f87130336 0xec206bc2390476)) (q (w 0xec25d819f019e 0x136c319850f038e 0x7a406b817b022a 0x14dc27f866b0a92) (w 0x1bf42c685870b22 0x8dc11d820d06aa 0x33e02385fb0472 0x35e18680370625))) (q (q (w 0x1c4c0cd803700cd 0xcac104411582f6 0x71e01e819e827f 0x67c18980b50761) (w 0x18cc2778067007a 0x14dc19780d70986 0x5140f7858d09fe 0x8340bd851103da)) (q (w 0x12b41bb83790956 0xd5437e85870cd6 0x144408a81ee807b 0x5ec2c6858709fe) (w 0x49c33284fa81af 0xd64269812781a2 0x35c37e849706ae 0x83426184db09de))))) (q (q (q (q (w 0x13ac26940d782f6 0x1bf40f78357022a 0x19fc289871301a2 0x4562cc859709fe) (w 0x5ec10680d705d2 0x7a601b819e81af 0x170419783c501ad 0x8ce057851481af)) (q (w 0x5ec106814503da 0xb8408a84aa85c3 0x35c1e2817b041a 0x7ba06bc5c1065e) (w 0x5ec10680930466 0x12b40578598822b 0x170406b83c5022a 0xf602380cf007a))) (q (q (w 0x186c2e4807702c1 0xf6023803d00ef 0x49a067c2c90605 0x9dc31a40d782f6) (w 0x196c256411585ca 0x49e1a683730dfa 0x4ca0b0c161008d 0x11c0b08607069e)) (q (w 0x2e408a4133807a 0xc2401b84e10666 0x19ac37f819b0952 0x16342c384ff0a7a) (w 0x49c37e823b0472 0x17042df834d06e6 0x5ec023820d0266 0x13542d440b9807a)))) (q (q (q (w 0xb041d541158bbe 0x17c1888399072e 0xcd417283e704ee 0x5ec18484e10666) (w 0x12a41b985370476 0x19ac2a4811506e6 0x16342c385910a7a 0xf402383550dfa)) (q (w 0x17e05c81c5037e 0x4ce2f084d50b55 0x2e40e281bf00be 0x4cc093811480bf) (w 0x11c0df81c500be 0x1d202fc0b9007a 0xdcc0de83090976 0x164429b866b0a92))) (q (q (w 0x8ec11c858d0b0e 0xd3409386fd046a 0x2e402f85c10b7e 0xf40f380470926) (w 0x18ca01ec04700ee 0x173a023c23b0472 0x13f417e403d807a 0x1d607681b280bf)) (q (w 0x120a03bc0a50689 0x1dc19f40a58776 0x2e6360834480ef 0x1aaa076c51f0529) (w 0x101c2334115841a 0x16242cb412782c6 0x1820b0c20d0267 0x12b20b1c0d503d2)))))))) (q (q (q (q (q (q (q (w 0x3f425f41338266 0x1d207ec6990806 0x10141e34075831e 0x82c0e341e78516) (w 0xebc2ba41c782f6 0x82e115836483d3 0x12aa119c22d0e42 0x136213bc2390862)) (q (w 0xea427042c18996 0x8b41b382328593 0x8ce1948662845b 0x3542a542e18dda) (w 0x3540df86e685fb 0x12e33185e50096 0xc0e116817b05fa 0xcb417e85230b5d))) (q (q (w 0x16642a884ff0606 0xb860bd822d05c2 0x122c0f1803b0b65 0x162c2cc84ff033a) (w 0x5ec33185e9037e 0x1804170832901aa 0x5ec37342e1807a 0x122c0f185b100be)) (q (w 0x198c2f3823702f6 0x198c2f381bf01aa 0xb4c29c43038652 0xd7432384a1073e) (w 0xcc42a642d38bbe 0x109c1d483ff05fa 0xdc4169822d0bca 0x12e116804a85a7)))) (q (q (q (w 0x141c0d880450645 0x18e4213804b09f6 0x198c169823706e2 0xbf4025433182f6) (w 0xcc42cc855109fe 0x198c16981bf02f6 0x12e181832902f6 0x8dc01d805f0339)) (q (w 0x122c2f485b3037a 0x3540bd86630dde 0xf4170804b0652 0x16fc18482c88097) (w 0x6f40d880450d1e 0x198c2dc82370916 0x1b642cc850b02f6 0x1714194822d0b86))) (q (q (w 0x142c143851c808b 0x109c11b84ab0b32 0x8b433185c30b72 0x1334271405f82f6) (w 0x114194805e833b 0xf402585c70b8a 0x161c29e8332808b 0x17e33185e68097)) (q (w 0x7140314287846e 0xa1c2568599015e 0x100c0b183c2815f 0x8e411d863301aa) (w 0x8342c684ff0aa2 0x19ac254842f02f6 0x4cc05781150b0e 0x2be194820d015e))))) (q (q (q (q (w 0x18ca099c329050d 0x12ac1748093028a 0x144433581ed03de 0x35c320857909f6) (w 0x1bf424b835706b2 0x15a06bc20d02f6 0x137c00b84c109ee 0x32c01b8093028a)) (q (w 0x7b40f784ab05d2 0x19ac32e819b01a2 0x16342c384ff0a22 0x15e106817b01ae) (w 0x17e02b81bf00bd 0xcb42d881c500ad 0x15e057813300be 0x1904349852f0601))) (q (q (w 0x71c0f3812708ca 0x15bc33580d50806 0x163c2c3855109fe 0x15c1c981150b1a) (w 0x18ca02fc0af094e 0x9dc174809302c6 0x144433583c303de 0x16342c3855109fe)) (q (w 0x5ec06a8403092e 0x2bc02b805f041a 0x16e202bc045007a 0x43a02fc2370466) (w 0x1382057c0b5024a 0xdc033830900c2 0x13dc057819f038e 0x130c00b863309de)))) (q (q (q (w 0x14440f681ef0126 0x4542c6858709fe 0x9dc25582e9084e 0x8340bd8161095a) (w 0x11402b85c500be 0xc2419a4017807a 0x11621d83d4806f 0x40202bc3af0c7d)) (q (w 0x18ca02fc0eb03aa 0x24e1738067812e 0x2be1da83b70011 0xc4a05ac0a100a9) (w 0x119a065c19b0ce2 0x51c0a186990aae 0x24a068c4290806 0x1f40b240938c82))) (q (q (w 0x119c09482c50282 0x1a6407e8495092e 0x19fc2b784bf0782 0x165c2cd85510dc2) (w 0x10a41d384030b32 0xb9c139829481af 0xb0c1ca830081fb 0xf04265858f092a)) (q (w 0x1314296852101fa 0xe9c201846509b6 0xb9c25580d1012e 0x25e21480d70952) (w 0x24a07ec1cd0365 0x125c162807d0252 0x19fc25f83c1092a 0x25c2b6856b0aa2)))))) (q (q (q (q (q (w 0x34425483a70806 0x24e21480d70956 0x1a4c1ca85310601 0x119403e8129001a) (w 0x19fc2b684bf092e 0x156437082c50a9e 0x24c1e5851909a2 0xe9c21480d70952)) (q (w 0xecc26e400d8806 0xea416082fc8127 0x80c0aa871c812f 0x4b410240d18d16) (w 0xc2439440d783fe 0x8bc11880148203 0x4562b98586821f 0x1242092c249096d))) (q (q (w 0xca434841278656 0x4ce1298702825b 0x6e20a1c11b07e9 0xaa20a2c0e70496) (w 0x254256414784ea 0xf6a04ac23f0362 0xa24260416181ea 0x59608d83fa82c7)) (q (w 0xc4a0cfc3550df9 0x12620d8c309069e 0xc342ba41c7869e 0x56407b41e78302) (w 0x744026868683db 0xcfc17c83f283a3 0x17e1ef805e83df 0x8e615a843f07e5)))) (q (q (q (w 0x6ea11dc4330955 0x11340a1423f80a6 0xf8424742738766 0x34c066863a84eb) (w 0x77406d40cd897e 0x19a069c1a50352 0x8a42b8406785be 0x15fc04684a084ef)) (q (w 0x5cc0b8849f0d3e 0x1ca13bc22904ee 0x22405942878106 0x9de0ed82768553) (w 0x1c2160c417093d 0x20c10042c38102 0x115438442c9811e 0x94e12984b685a7))) (q (q (w 0xb4c099c133003d 0x8c425042df8d2e 0x88c34f42318822 0x192170c4a1093a) (w 0xcdc199809100f6 0x1a7c110849e80cb 0x1ee170836706ca 0xb9e16c808f0029)) (q (w 0xba60c981950011 0x7b60db81ed0369 0x176c2fb872f0be1 0xc060c3848285fb) (w 0x159a181c34f0929 0x16c021430d8806 0x16e20083c28087 0x19ea198c06f0405))))) (q (q (q (q (w 0xcfa19bc1a7004e 0x73c38a4357856e 0x6d429481b886cf 0xde61ac8498836b) (w 0x3f21cac27f053d 0x1bbc02a40fd830a 0x3940d943978cc6 0xdde1bb86a081cb)) (q (w 0x66e01d81c10335 0x19ec19b800303d9 0xd40d24337830a 0xb405a439f840e) (w 0xbc61788394816b 0x3ba0a2c1cf0289 0xebc36740ef876e 0x5e0cb8016839f))) (q (q (w 0xda61b4801106d9 0xdb622b801d08b1 0x16521cac1910af9 0x129400b43ab87ca) (w 0xeb60ad801e802f 0x116a1d7c0a70cb1 0x113c25943b182ba 0x114438443c3871e)) (q (w 0x39e07381b2878b 0xcfc04182d506dd 0x12ca1e3c28f068e 0x1c21f2c4b7075e) (w 0x3c1b74071805a 0x45608a8494880b 0x172a15cc2cd0571 0x10e2203c5cd02fa)))) (q (q (q (w 0x12a4199814905ca 0x10c6335853d095a 0x12c221cc6f30c61 0xc82228c5750b2e) (w 0x342ea44578652 0xbae17580ce88b3 0x22038c0a100e1 0x1440dd445b8326)) (q (w 0x9d60f0827488f7 0x47a118c2310939 0xfcc1fb83bb02aa 0xfcc0ab811e891f) (w 0x1b8c1e6411f87f2 0x56c07a4491895e 0x1c60418070894f 0xbcc1a38669067e))) (q (q (w 0xf5c1d783d485e7 0x4e40d543af836e 0xb4418244af8276 0x184a182c3a10746) (w 0x6a21d0c5e101c2 0xe8e087849f0272 0x16a09bc13701bd 0x28c143405b8752)) (q (w 0x52143c20303fa 0x52111c2230442 0x43a10dc21b0432 0x43e250849d082a) (w 0x12fe21984c90d99 0x52261c3e30d5d 0xd0419f806b055e 0x89c1128014898b))))))) (q (q (q (q (q (q (w 0x5bc0448014844b 0x89e0f0826904d6 0x64c0ba840b0241 0x20c16481ff0296) (w 0x132616c8135002a 0x2640ca835d00e5 0x4bc10081fd0c86 0x9a404481e3002a)) (q (w 0x26616c84c904da 0x114e2298455003d 0x19ec020800f01b5 0x132e15b811e8993) (w 0x2ba1b3c3af06cd 0x90c0ff43af80a2 0x8fe12e823e899f 0x2bc12ec6eb0011))) (q (q (w 0x8fe11f847b08a6 0x11ea229c29b0011 0x11ee0c8801f01e6 0x6ec11f831f01dd) (w 0x63c12e40ef81e6 0x11ec07980ef0902 0x69a077c391071e 0x8bc16040f38902)) (q (w 0x8fe125826e8377 0x120a12ec385067d 0x12fc31142c1876e 0x12421c7c62b0c3e) (w 0x7240d1439181c2 0xe842e04225844a 0x11ee01e85f48743 0x17bc248c00d0be5)))) (q (q (q (w 0x11ee23d803d0bee 0xd0e05480a30685 0x15ea268c245003d 0xd141468291000a) (w 0x7a26dc28f0032 0x976147834304ba 0x972147c1850d69 0x15a1a1c24509b6)) (q (w 0xd0c12e405781c2 0x5861ef816084bb 0x69a1a1c385003d 0x1b8c0e741a7830a) (w 0x17bc17e85ba89b7 0xc8419580b485fb 0x1b8c11d44dd864e 0x139e16a82908477))) (q (q (w 0x7412f425d84ba 0x8960c2822484bf 0x6a212fc01b04bd 0x22274c08d011e) (w 0x52275c1890316 0x62c020435f86be 0x117a0d5c1a30356 0xce619c83f305f2)) (q (w 0x4f2277c2e90905 0x188a278c155029e 0x187227bc61f0866 0x13de27b8429084e) (w 0x17a227dc64304d9 0x101a280c5f5046e 0x342f344078e16 0x17cc37e85d48a07))))) (q (q (q (q (w 0x17bc2c585e28a0f 0x179c2c585f28a17 0xfe2287c50b0852 0x184a1fcc3f302ae) (w 0x9c004451186aa 0x1fe040807e8a27 0x4f2040c0810da5 0xad40f7413d82ce)) (q (w 0x7be28784a882cf 0xcfa016c02d0011 0x1dc369450f86fa 0x77c0204515868a) (w 0x18820d4c1a90346 0x15c2de41df8a22 0x3042bb40578bfe 0x6140e681a70906))) (q (q (w 0xfe40b386f88183 0xfcc1fc845e82cf 0x144608e8204834f 0x146617a82f907b5) (w 0x14761db81930905 0x148636c84270d09 0x12a2291c1950905 0x64c28844f789ee)) (q (w 0xe861d084be8a23 0x4f610c81110279 0x12fe0a9815707b5 0x5b400f45298242) (w 0xe5c192452d84da 0x9ec03b8279000a 0x190c1354077851a 0x120c0f984850656)))) (q (q (q (w 0x9ec12e834500ee 0x1de1be828d04fa 0x1dc14880110171 0x1de146800504f6) (w 0x2e60fe814b04d1 0x11720a5c3550c29 0xe2400f425d85f2 0x1dc19f4279870a)) (q (w 0x80203bc28d04f6 0x3841c7427b8436 0x9f62e2861f0bce 0xd1a03bc4e700ed) (w 0x10121c7c01f00da 0xbc419343978026 0xd7e1ad835e880b 0xdba0a1c4410285))) (q (q (w 0xd1c1af808f059a 0x1bc2a980d703fe 0x1ac156801489cf 0x12aa297c341067e) (w 0xbdc0d344ab8d5a 0x69e15b828507e6 0xd1a198c1950661 0x7c0fcc1f90562)) (q (w 0xe2e1c5864c8a63 0x86c267c18d099d 0x10de21a84368a77 0x1f417182cb028d) (w 0x1b2432982c50252 0x154421c805b0756 0x165c2b0867f0b32 0x10241e0407d8952)))))) (q (q (q (q (q (w 0x84c1bc41298516 0x84e1dc8564828f 0x139a162c2dd0795 0x64c17f42cb832a) (w 0x46c00f42dd8776 0x139c34182050712 0x33217fc06f032a 0x4a4318828906b2)) (q (w 0x153c33f81e70756 0x10041d3872f0ab2 0x4a61af84c4819b 0xadc11c8143071d) (w 0xee426541438772 0x63c07241e7800e 0x12a403e84da81cb 0x174203ec5ff0866))) (q (q (w 0x148a11cc5ed02f6 0x36407f43598dba 0xc3c2ba437983b2 0x9b2187c54f09fa) (w 0x7fa1d5c21b048a 0xc3c2ac41ff82aa 0xe9c06a81bf0e5e 0x64c101430f82f2)) (q (w 0x11d406783f68783 0xf2e0068616819f 0x157c1b180d90355 0x9a20d5c1d90452) (w 0x68c0c480fb02b2 0x3640b78379044a 0x76411483610abe 0x5662ce872681f7)))) (q (q (q (w 0x7662af816f04d1 0x119a112c1170661 0x15bc21683cd0282 0xe1c25941418aba) (w 0x28c202834686f3 0x12d2051c387014e 0x7a053c44904b6 0xe2c25b84490146)) (q (w 0xe2e1c3837986f2 0xd1a0a5c14b0c49 0x1a9c28343cd859a 0x187c0ef86a68813) (w 0xbce17b82f2885b 0x1c619f8071068d 0x12cc25b82f30761 0x17fc219860485e7))) (q (q (w 0xc8417880708763 0x10e6194868f0867 0x16a224c00500a9 0x154437783370192) (w 0xf42c685dd0e5a 0x17ac20086cb019a 0x16f42ff86050bf6 0x180c1f0838b0872)) (q (w 0xee4289405b8bfa 0x614060848303da 0x23c2bf40c18b0a 0x144c157839706de) (w 0x137410980710682 0x1c62c283c7064e 0x47c004802901e5 0xe5c39180db03ce))))) (q (q (q (q (w 0xbc41a3833f0106 0x76c2c280c100e2 0x30601e85ea80e3 0x16c21e83e100e2) (w 0x1c6219832280b7 0x17da02dc43900b5 0x3430240c98922 0x36e02d80cd8c02)) (q (w 0x12cc05183c30ca1 0x16c051c4b705e6 0x108202dc60301b6 0x10a431640db85b2) (w 0x33430140f38c52 0xcfc17884dc819b 0x7142d1411f8682 0x16c2fe41bf837e))) (q (q (w 0xae015804080b7 0x43e0dd855f021d 0x4e4257802b0345 0x8a4351855f0986) (w 0x43c32381db06a6 0x12ba087c05b0057 0x3ec2af86b100b2 0x77432386a30356)) (q (w 0x3ee02d810f00b3 0x43e07d84390181 0x764138824d0165 0xd840ea853902de) (w 0x18440d5c55f06c6 0x10e4087805b027e 0x3ee07d80c0821f 0x9c412f809d0c91)))) (q (q (q (w 0x5bc09c81d901fe 0x157c1b086470a72 0x1c4242832b0016 0x43c02d80fb023e) (w 0x1b541ae860e80e3 0x7b2038c05b00e2 0x1aec02d405180a2 0x28c038405b87c6)) (q (w 0x11e202dc05b07c2 0x16c244407185a2 0x1c616c807080b7 0x76c07dc1e10181) (w 0x192c0d2405b80b6 0x123207fc17708fa 0x78423d410f83ca 0xf2c30d413f83b6))) (q (q (w 0x16a0bbc6190c26 0x16e02d80a306f2 0x37c13881390739 0x40c08280bd026e) (w 0x10e402d40a382e6 0x416196810e80b7 0x1072087c15d08c1 0xa0c1de4137859e)) (q (w 0x6ee2c185748273 0x2020e2c13b05cd 0x724147408183e6 0x3460c380d08393) (w 0x2620eec0130745 0x115407740998936 0x2e612280b881df 0x1420ecc1c503b1))))))))) (q (q (q (q (q (q (q (q (w 0x26438c40518322 0x3be12d80ee8133 0x6aa028c00300a1 0x129423d41ab86ba) (w 0xd1401882c283cb 0x11dc38684728063 0x7ce201862a83db 0x28e0f080a304e9)) (q (w 0x19fc2ba86db01fd 0x16401540ff8a6a 0x1660be84f28057 0x114212dc5030bd1) (w 0x1a7c24f4275874e 0xb841b083630446 0xb0e1cb80da851f 0x6ca167c2b7071d))) (q (q (w 0x35c09041b3831a 0xfe419c83c681af 0x59e15b8167034e 0xb8621080db0c9d) (w 0x7d41a281390905 0x6040bf81628273 0x58e29b84e10622 0xaa20cec19d0975)) (q (w 0x2ca0fac271048e 0x21e1378269010e 0xa42059c649036d 0x4ec17041b785ae) (w 0x2d605a83468277 0x73a02bc0570bf9 0x954073423b8476 0x3342fe40e7831a)))) (q (q (q (w 0xd1c15c8340819b 0x15e02b827c84ab 0x2d213ec42d0c41 0x2d6190832305e2) (w 0xa460ea80e704f1 0xd1a052c1930149 0x10040a542b989ba 0xc9216bc499092e)) (q (w 0xae2024c0090092 0x592140c2830502 0xee415b82790882 0x7fe0ff820282cb) (w 0x662141c65b05ad 0x13602681d70166 0xdb40b983e108f1 0xb5416c82fb0426))) (q (q (w 0x1ac0d5836f05a2 0xac414b8347067e 0x39c072801f0012 0xe540c681990522) (w 0x74c34380530486 0x26604c87048167 0x54c102864304dd 0x1aa406280f7029a)) (q (w 0x6340e981990366 0x7d2059c2430166 0x1bbc2af81d902de 0x784323821d0e0a) (w 0xd1c15b800881cb 0x39e1b7806b80d6 0x7a0b7c281034d 0x1bc12382450d06))))) (q (q (q (q (w 0x5bc004818d85fe 0xf1c059811f0586 0x484166827a82df 0x6c00c806d071e) (w 0xd5437a86048333 0xfec1fe84230c06 0x241dc82b70c7a 0x7c122811b05fe)) (q (w 0x3320d3c0a502ee 0x17fa072c0e50cde 0x6ae30285fd0476 0x39404c82350b4a) (w 0xa4c1a183268367 0xd6402a82450366 0x39404c82470b4a 0x47a0d9c0b30dde))) (q (q (w 0x2940b740e781ce 0xe240d3416f8366 0x6cc0b78371070a 0x10340a1800882df) (w 0x39e0c680a501ce 0xe241c284d105fd 0x50c05280088287 0x2cc0b780e702ca)) (q (w 0x6cc06640a58366 0xa5c040852c81cf 0x1542028327068e 0x20600481990552) (w 0x20412382450a61 0x1bbc00482810906 0x73c07085c28103 0x17742c686e1079e)))) (q (q (q (w 0x17f42c1860505ae 0x81410384dd0526 0x6aa070c60303fa 0x91c02a83270526) (w 0x120c06380e1046a 0x1bbc1ac80810326 0x47c1cb80a501ca 0x20607381b30166)) (q (w 0x166437080570bb9 0x10a02bc60509ee 0x7c01981ff0116 0x12a2019c19500de) (w 0x81c021c6050506 0x3140af81fd0846 0x120c122816d0232 0x802045c193003e))) (q (q (w 0x55c021820709f6 0x2e2021c2450846 0x120c09c841b090a 0xbc419240b986b2) (w 0x7ec1348345090a 0x2e612280b903e2 0xaa41d582d90e0d 0x10c0af81ed0172)) (q (w 0x3e413c824502da 0x1541c286030116 0x15c377838906b2 0x6cc052808106e2) (w 0x1082021c0b301ca 0xb0c28a8011001e 0xee4008c2b702ce 0xe5403a80090b02)))))) (q (q (q (q (q (w 0x21a02bc01f0496 0x7c03ac16d0496 0x74c02b86ef0103 0x10c02d8389070a) (w 0xeec02440578b4a 0x1262c08483053e 0x161c33581ef0c09 0x9f437e80c8810f)) (q (w 0x5dc3018355010e 0x176422c85d68117 0xdc404580a58ba6 0x169402b804300b6) (w 0x120400884ea8117 0x16c1c2832b0092 0x12604585a50086 0x99c157815d091d))) (q (q (w 0xfc06c809f002a 0x81c1fe81a50346 0xd540438499092a 0xdc42c080090c06) (w 0x2ce0b5858502ee 0x12040c580110011 0x3cc28083908023 0x188431685c70bd2)) (q (w 0xf3c21a82948173 0x147c25c80e30dbe 0xc5c163864109a6 0x166418585370dc2) (w 0xd540f7825b00b2 0x324108820f03e6 0x21c13e8499092a 0x15dc01a80b906aa)))) (q (q (q (w 0x4424180b3074a 0x4fc04585850092 0xe141b8801f02ee 0x15c021805b0712) (w 0x55413740118b4a 0xfc391809f019e 0x15dc220816d0012 0x6dc1fc40358b02)) (q (w 0x62c00482b70426 0xc6400f80350902 0x3040ed85850d22 0xe14008866f0dde) (w 0x46021805b0712 0x128411581370061 0x4d407d82708063 0x27c018855f038a))) (q (q (w 0x191c01583530dde 0x10c02d8389019a 0x74c040402b8022 0x10c02d8389070a) (w 0x18c2018c02b0dde 0x1f430e850b0cb6 0x52c1aa83a0806b 0x180c302803503be)) (q (w 0xac35d866f0062 0x10c02d8371065e 0x49402d40118022 0xb3a008c011070e) (w 0x22015c0190036 0xac03682cb0a22 0x16b400685b08063 0xfe0bc819a806b))))) (q (q (q (q (w 0x14ba021c08504e1 0x414005404986be 0x1a9202bc3e10146 0xdfc018405b832a) (w 0x7fc198845a80fb 0xd601a85b28103 0xca437786630169 0x1312008c01106fa)) (q (w 0x17f2042c01306b6 0xeb41e940878762 0x11740b0408b87ae 0xf4c0ad845c813f) (w 0x9cc00f40a387ae 0x114c26e40318062 0x2ce24186a90326 0xb341b785290591))) (q (q (w 0xe5c0048453050a 0x2e63408098816b 0x18da063c0af0021 0xb7400440c98532) (w 0xb0c19f835707da 0x33616580110062 0xf1c05a80b30681 0x2e416580c7019a)) (q (w 0x2ce008851d0022 0xc9c19586a900a9 0x2cc00d829d0642 0x4405c82cb018e) (w 0xc403587228167 0x9fc00440318596 0xcfc1a0806d0116 0x5b422281ec80d7)))) (q (q (q (w 0x1ac1cb8199003e 0xb2c00883dd0062 0x2bc359851d051e 0x2cc1ee828f0596) (w 0x19641ea40318022 0x1342059c08b0c92 0x31e01880b5848e 0x22066c3cd0da1)) (q (w 0x31c291848303f2 0x44c10140318062 0x64c1b0855f0446 0x3662258656819f) (w 0x3860c982c10021 0xad406c40318062 0xcc438e871881b3 0xb341d9801d0446))) (q (q (w 0x2403783470aa6 0xc400883b7076a 0x23c19840e3818e 0x38c1cb836f0242) (w 0x1bc2a98347059a 0xed41db83b30012 0x44063801d0062 0x1bc06685528063)) (q (w 0x7c2268542811f 0x2cc1658009056e 0x31c123807c818f 0xc43468011010a) (w 0xac291800880fb 0x2415b85428057 0x7c0e28272818f 0x115a066c553044a))))))) (q (q (q (q (q (q (w 0xac06680c707a2 0xc434680850252 0x4428e801100fa 0x1f604b85bc8057) (w 0x4f410d822701b9 0xe3c00c80b30832 0x1ac13f835b06be 0x28c180808f0012)) (q (w 0xac018868d0022 0x4442788200810b 0xd0413f835f013e 0x3743468419068e) (w 0x23c00483df0602 0x86400f806d0a76 0x240248013027a 0xf7c180808f01ba))) (q (q (w 0xac00880850832 0x4e07080310d1a 0x4a408b840f07e9 0xe6c243402b8876) (w 0x2161ee81690d7a 0x7c123809b0ad1 0xd6c10d8171010a 0x23c004806b0092)) (q (w 0xc4009802b07ba 0x1b412a40498022 0x1240038123003e 0x4400983dd0056) (w 0xa7422b40138062 0xc400880130057 0xae01580108027 0xecc015808f015d)))) (q (q (q (w 0x4e01880110026 0xf52015c3dd0cf9 0xf52018c15302ae 0x812024c151029a) (w 0x114c045406b81ae 0xadc09d8080810b 0x113408d83fb067a 0xbe41e9408184e6)) (q (w 0x16c042408b85ea 0x22c059801f0062 0x216008805b8026 0xa341be830705b5) (w 0xcec19e821b0832 0x1c0c9820503fa 0x2cc00f8031010a 0x1e00880130116))) (q (q (w 0xa1419e82ad04f5 0x4a018c245097e 0x114c018408586fa 0xc600280c9003e) (w 0x19ac2ff86d90c01 0x81c047c2d70b0e 0x1bc1c2801f03fe 0x180c01882e90012)) (q (w 0x4c1b880850c0a 0x1474008800700ee 0x58404540078022 0x7c12e80cf05ea) (w 0x1c1412182450676 0x4c00880070172 0x22c040801e800f 0x146435480f48063))))) (q (q (q (q (w 0x7c2d2808107be 0x1c2d280310102 0x7a018c0110026 0x44040803101b2) (w 0xe2400385a50026 0x1bdc25440078026 0x1c1ee805a8063 0x48c00f405b8022)) (q (w 0x1c1ee808b00b6 0x1aa003c0110026 0x16e00c8009032a 0x1e0098389000d) (w 0x81c302808f0c05 0x7c12281ff0172 0xdc41c280af00de 0x1c1d984810026))) (q (q (w 0xca035c0850022 0x121c05783850636 0x1c00986610912 0xce008806b07ba) (w 0xcc03680a900b5 0x1c1da83b70766 0x492003c0110026 0x15da009c007070e)) (q (w 0x7541b340338992 0xe34129405b81d6 0x9441c384b680d7 0x1be2a8868880db) (w 0x79a040c18f0581 0x7a042c39701b6 0x4403683870d2a 0x22e27481a880db)))) (q (q (q (w 0x115a035c06b00d9 0x40a036c50507ca 0xdaa047c0e902d6 0x1204142409b85b2) (w 0x12741108364813f 0x104c1b240a3893e 0x12435e40b38942 0x10404684a28093)) (q (w 0x2e60d886028083 0xca063c3dd0cc1 0xf5a013c577004e 0xebc02d4033894e) (w 0x16e1ef81850396 0x3f433a80f1004d 0xc4a013c18503b6 0x1c4404d40398072))) (q (q (w 0x6e2064c6a30cbe 0x2ca066c1d3049e 0x17fa051c0a30c8a 0x8bc24f40b387fe) (w 0x35e2018716819f 0x3661e283c30265 0x22c04680bf01a5 0x61c143812f002a)) (q (w 0x87c24f84a105b2 0x3c04680d28117 0x34401481dc801f 0xc0078721002a) (w 0x127c25082d9030e 0x4c045400f843e 0xf7c00b400f801e 0x524256401587ba)))))) (q (q (q (q (q (w 0xa9c03240298952 0x1960bf81810982 0x7a022c3b30089 0x9b2045c4450886) (w 0x1c02046c21b048e 0x114c1ed86490152 0x3461b98604817f 0x12c38b40d38bf6)) (q (w 0x4741e040db869a 0x3861b986f481bb 0x10a40bc837304e9 0x16c42d085a30b6a) (w 0x9c40b985fd0dde 0x90c0f0836b0112 0x87411382350492 0x3c340871905b2))) (q (q (w 0x38e184801306d2 0x14dc072c1010b9d 0x1664256860481cf 0x89c11a824901ce) (w 0x3c38c82d9043a 0x344071801306d2 0xb6410e82270492 0x17ec00983690e32)) (q (w 0x17f2068c0130bf2 0x363008603001a 0x19fc05c839f038d 0x2e62a385450a6e) (w 0x148432a86c70219 0x13d429382ab07fe 0xccc01282e30982 0x165c29f8561006e)))) (q (q (q (w 0x1a7427084a90176 0x1b8418486990852 0x961d382890516 0xde21582c508c9) (w 0x7a025c04b0929 0x5d205dc43f0882 0x38e1358271029e 0x39e24e872b093d)) (q (w 0x105c23680430afd 0x102021c2290d3e 0x26c24f40418342 0xcc1e9409b8942) (w 0x3a60b6823e8067 0x11ca00cc01900e9 0x1c203ac15b029a 0x127c29c848904ca))) (q (q (w 0xedc07a4071893a 0x7414e86b307b2 0x19cc2d3401d83da 0xea40ce40d581aa) (w 0x173c06a85c30b3e 0x3ae18485f881ab 0x22c123840701aa 0xd24093826d003a)) (q (w 0x157c205841f038a 0x1c434f8089082e 0x199c3308489037a 0xbb432c8476803b) (w 0xbbc1ac8055064e 0x9b41d5808d003e 0x23608781ec8117 0x9b4046808b04bd))))) (q (q (q (q (w 0x71420a866703c6 0x105c34f8089083e 0x1c4205801d0912 0xf4a00ec66f088e) (w 0x2ac18e804f015e 0x146c15d871f003e 0x182418785be809f 0xc2406a408b8c16)) (q (w 0x22e20385cf0116 0xf641e980c501e9 0x1814045804f0632 0x5b413180990bba) (w 0x6f419581d30cde 0x105424484870cc2 0x105c2af840b0692 0x11a434f80890106))) (q (q (w 0x13e038801d08de 0x13c25a82630911 0x1ae4038801d08d2 0x19ea00ec0710d3e) (w 0x7240c280430082 0x10e35d80ea8083 0x127407382610e0d 0x15c2027c6bb093e)) (q (w 0x1c620a846d0a72 0x22e2d380e50bf1 0x12c411c85990a6e 0x1ccc11c408d88a2) (w 0x133404585fa8157 0x23405580af89c6 0x13c21180bb0b06 0x1c438c8235049a)))) (q (q (q (w 0x14402086050d76 0x111c1f081d307ba 0x10600e804309aa 0xaa417d846b04dd) (w 0xc6c029831d003e 0x9641688041036a 0xf8426a801901ce 0x127433186bb07ba)) (q (w 0x82c00e81d300e2 0x74038849f093a 0x1aec057401983a6 0x17f41d3804304ee) (w 0x173a00fc01d07ba 0x177400f804182f2 0x7e37782770032 0x177411b81af0b79))) (q (q (w 0x17f4194848b037a 0x14242ac82fd0c0a 0x1ec11684070376 0x111c00c8277003e) (w 0x10c00e83dd07c2 0x62c22980328033 0x1ca42e9401d830a 0x7e2d686090c26)) (q (w 0xc12019c0350b69 0xd600d80b10706 0x14e412c850f0181 0x1c34084a10d46) (w 0x13b2021c01100d6 0x274154404f865a 0x302028c27104d2 0x4d4340805103b6)))))))) (q (q (q (q (q (q (q (w 0x1ac00386470a72 0xd841ae855f0022 0x72003c6ef0086 0x19e4008401d8312) (w 0x1b1409880de8087 0x754040800b00be 0xc7c361405187be 0x64405f405388a6)) (q (w 0x2a40268659031e 0xcac317829d0412 0x14e1ca805280bf 0x2a402f84810099) (w 0x824317829d00a6 0x382026c1d70656 0x16c0284053869a 0x156001805480a3))) (q (q (w 0x1ca001c00300e5 0x840044005800a 0x2603480088043 0xc4201bc3a7006d) (w 0x962cc8537004a 0x1601680a10009 0xe00280a10005 0x17aa002c4010bfd)) (q (w 0x70c2e5402d8026 0x1b202fc1bf0b42 0xecc27740698702 0x18c08085d480db) (w 0xf401640638c1a 0xa6c03b809e805b 0x120c275801d056e 0x83401f401d8766)))) (q (q (q (w 0xc941c18448807f 0x17fa038c32908ae 0x1ce30085fd084a 0x1de30284270c01) (w 0x108c25982d309c9 0x1ce2ff807700e6 0x1be06b806f0b19 0x18203bc235004d)) (q (w 0x8e18683150046 0x8c15e82890555 0x10bc04886330a4a 0x14dc25484ad0052) (w 0x12542c3866b0b1a 0x1282011c3350806 0x167a03dc49d0c8a 0x65c02f85b90382))) (q (q (w 0xe03f80028103 0x1392038c29b00e1 0xcda03fc6b7014e 0x38a046c6e9039a) (w 0x8a04ec271026a 0x161c335853d0db2 0xc24201804b092a 0x2740674023869e)) (q (w 0x322025c22901c6 0x1424a409d80d6 0x29e11b85ea8143 0x332054c7110135) (w 0x12d4272831b02b6 0x2ae12786b70cc6 0x12c11880890135 0x12e00c81db0452))))) (q (q (q (q (w 0x1a1c1218003099d 0x2a424f400383a6 0xd5a04dc2070113 0x19bc01e4085810a) (w 0x2be05e80f68153 0x1b7c01b84bd01d9 0x2c62ac856b0d36 0x12f4258837b0c65)) (q (w 0x114205dc18303d6 0x11e023863306f6 0x11c32083510071 0x41c05d85730a66) (w 0xa9c15181090216 0x158c1f483eb054a 0x17f40f484d90b2e 0xea403e83090d02))) (q (q (w 0x173c2ff80b302f6 0x8b403986050c02 0x1c2fc83090032 0xe602785a700d2) (w 0x17aa023c1e109f1 0xe6301812d0072 0x16f40f086bf0915 0x6430085ff012e)) (q (w 0x3c2e780a30726 0x10400985f90612 0xa007c00f0bba 0x3c03ec013043a) (w 0x212007c6030072 0xf7c04784eb04f2 0x76c1d9801d0906 0x137a01cc0130022)))) (q (q (q (w 0x2c01c408582c6 0x2e00880c70dde 0x28400580a90811 0x124c1aa85970cfe) (w 0x2e00985eb0bf6 0x13fc01f81270b4d 0x17742fd819f0b1a 0x17ac2e78605002a)) (q (w 0x7200ac0110026 0x177201cc0110086 0x31c01c80730c72 0x4c2f5800b002a) (w 0x282005c6050022 0x180200ac0730de6 0xe62cb867f01ae 0x1742ee8217014d))) (q (q (w 0x35c2c3853d066a 0xe425682350c02 0xdcc1848355018e 0x8c300403f8c0a) (w 0xfda011c60506e6 0x1d417580f50186 0x19bc21d804508e2 0xf7424a80a107fa)) (q (w 0x3d432b80c08087 0xfcc20687250092 0x19bc21d8093008a 0x1382022c3dd0766) (w 0xb941f384df00ca 0x14c25680290862 0x142ee871b0b16 0x14f419982a1008a)))))) (q (q (q (q (q (w 0x10c2c685870cd6 0xf2401f802308c6 0x17e41b9830906aa 0x8e2fd86050016) (w 0x17f41d383770109 0x1c6c1b980290612 0xfe2fd83550c0a 0x1741fe82070df5)) (q (w 0xcd424a84990542 0xfc2a0858d0666 0x8d41848355010e 0x17ac2548423095a) (w 0x18142fd83730b16 0x1640bc8214807f 0x135c1d3851709c2 0xafc03c812b0bfa))) (q (q (w 0x125424c8333066a 0x16642cb867f0a7e 0xdcc1848355007e 0x8c2ee85fb0c0a) (w 0x402005c00b0bf2 0x173c2d384290b26 0x17e41b985fd0c02 0x181437780510022)) (q (w 0x1bc2011c00b0bf6 0x40429984cf0a7a 0xdcc052803303ca 0x2c00885f90612) (w 0xd542498499040e 0x1022019c5fb0c0a 0xd5405083b30d52 0x30201fc00b0bf6)))) (q (q (q (w 0xfc019804383a2 0x7a019c0230016 0xc241b980430ab6 0x181400885f900c6) (w 0x14dc011800b0bf6 0xcc2c3866b0b1a 0x173c01d85a6803f 0x134016808a8077)) (q (w 0xcc2c68537003e 0x7e00585fb0046 0x18141aa80770955 0x14039800b0bf6) (w 0x18141b985f9003a 0x13400f805b0bf6 0x7400a40238016 0x16c2fd860506aa))) (q (q (w 0x1b5c013401d8016 0x8c00e85f90072 0x17ec302805b009a 0x124c006800b003e) (w 0xb94120400d8c0a 0xa419983350122 0x161c335853d095a 0xc10381c70062)) (q (w 0x4c2fc8309035a 0x19bc04640038bd6 0x34005866707ba 0xc441df8494803b) (w 0x165c29b867f01fe 0x3f411a84ad0b32 0x2b4074801d015e 0xd540c280b90732))))) (q (q (q (q (w 0xc2433781d30926 0xf7400885f906e6 0x1814006800b0cce 0xf4001401d8bf6) (w 0x442fc8373003a 0xd54333866f07ba 0x3400585fb0c0a 0x139418d81448007)) (q (w 0xc33386b707c6 0x2e331800300fe 0x1392006c6b70005 0x2c001800d01de) (w 0x3616f80028017 0x10941ba82ab01b5 0xdc058852b0c66 0xa241458001097a))) (q (q (w 0x1b842b781410302 0x19fc08a830d016e 0x100c037858d0b1e 0x6184835501ae) (w 0x200ec4470005 0x17ec2ee85fd074e 0x2c001806b0bf2 0x743004001801a)) (q (w 0xac00840018002 0xe9c2fe40038002 0x36000800b8056 0x16f42fe84370dc9) (w 0x15342ae850d012a 0x15cc26c847f0b32 0x51c2ee817909c2 0x4ac006802b0b9e)))) (q (q (q (w 0x1a43028303038e 0x15c00185f90612 0x1042ee400d8002 0x1634005830909c2) (w 0xc2fc8001001a 0x17c04085b68007 0xe00080570006 0x154033802100c1)) (q (w 0x12ac08a8323047a 0x1cc263817906e2 0x1b400285dd002a 0xd430083e300e2) (w 0xc241a783290cfa 0x5c2f580130bf2 0x403486050b9e 0x13c00080470006))) (q (q (w 0x8cc00040038002 0x4b400040038006 0xe30180018006 0x24101400580fa) (w 0x1c12004c3b907e2 0x191420880dd0106 0xcac017400b8e32 0x22006c321064e)) (q (w 0x6dc04f40098902 0xacc1fd40118536 0xba404c81f7016a 0x34400586450012) (w 0x95a00ac41100f6 0x4422f4017889e 0x32008c3ed05d2 0x4400d82f905ee))))))) (q (q (q (w 0xfbc100815d002e 0x191400c8005002a 0x120c208807b0106 0x2c32284110012) (w 0x3a001c0030e32 0x222001c0030002 0x3c0098003043a 0xe00086030032)) (q (w 0x32a002c0ab0bb9 0x173c01d81c10136 0x17ec1a580eb0032 0x5f430180070bf2) (w 0x169c00185eb000a 0x364000800f0dde 0x6400780d9013a 0x12a2002c0010c06))) (q (q (w 0xd2c0758429004a 0x181400385f901a6 0x17ec00c8601000a 0x260008603001e) (w 0x17f41ef804b0111 0x3c33082290012 0x430180070032 0x14340803c8013)) (q (w 0x17ac0048001001e 0xe9c0ac400b8006 0x173c00585fd0852 0x1430280d30012) (w 0x1c30085f901d6 0x4301800f0032 0x30bd6 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1825501 : (runProg 5 (evenMask 217) (s1825501,get4 s1825501 0) p1825501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h100 h105 h106 h107 h114 h122 h123 h125 h128 h188 hgroup
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  rcases hgroup with h42 | ⟨h42,h36⟩
  · have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
    have u1 := Z1
    have u65 := Z2
    have u6 := Z247
    have u70 := Z248
    have u7 := Z281
    have u71 := Z282
    have u43 := (R u107 Z2170 107)
    have u57 := Z2912
    have u121 := Z2913
    have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
    have u5 := Z3893
    have u69 := Z3894
    have u2 := (R (R Z3917 u42 42) u106 106)
    have u66 := (R (R Z3918 u42 42) u106 106)
    have u3 := (R (R Z3957 u42 42) u106 106)
    have u67 := (R (R Z3958 u42 42) u106 106)
    have u8 := (R (R Z3993 u42 42) u106 106)
    have u72 := (R (R Z3994 u42 42) u106 106)
    have u36 := (R (R (R Z4102 u42 42) u100 100) u106 106)
    have u124 := (R (R (R Z4120 u42 42) u60 60) u106 106)
    have good : Claims4 f s1831565 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u124 (R u96 Z1420 96) 124),(R Z2747 u125 125),(R u1 Z15 1)⟩,⟨(R u6 Z642 6),(R (R u96 Z1635 96) u128 128),Z2857,(R u6 Z642 6)⟩,⟨(R Z924 u3 3),(R u7 Z1978 7),Z3382,(R Z924 u3 3)⟩,⟨Z1176,Z2390,Z3784,Z1176⟩⟩,⟨⟨(R u71 Z312 71),Z1481,(R u50 Z2770 50),(R u71 Z312 71)⟩,⟨(R u7 Z704 7),(R (R (R Z1744 u66 66) u106 106) u114 114),(R u57 Z2926 57),(R u7 Z704 7)⟩,⟨Z990,(R (R Z2060 u72 72) u100 100),Z3479,Z990⟩,⟨(R u121 Z1246 121),Z2435,Z3835,(R u121 Z1246 121)⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),(R u96 Z1518 96),Z2807,(R (R Z443 u2 2) u42 42)⟩,⟨Z752,Z1869,(R (R (R Z3181 u58 58) u61 61) u64 64),Z752⟩,⟨(R u6 Z1063 6),Z2283,Z3569,(R u6 Z1063 6)⟩,⟨Z1312,(R u57 Z2499 57),Z3883,Z1312⟩⟩,⟨⟨(R Z551 u44 44),(R u96 Z1561 96),Z2836,(R Z551 u44 44)⟩,⟨(R u50 Z854 50),(R u6 Z1925 6),Z3318,(R u50 Z854 50)⟩,⟨(R u7 Z1116 7),Z2339,Z3658,(R u7 Z1116 7)⟩,⟨Z1377,Z2626,Z4073,Z1377⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1440,(R Z2752 u125 125),(R u65 Z33 65)⟩,⟨(R u70 Z661 70),(R (R u96 Z1639 96) u128 128),(R (R Z2880 u52 52) u64 64),(R u70 Z661 70)⟩,⟨Z937,(R u71 Z1997 71),Z3388,Z937⟩,⟨Z1193,(R u107 Z2409 107),Z3791,Z1193⟩⟩,⟨⟨(R u1 Z377 1),Z1490,Z2782,(R u1 Z377 1)⟩,⟨(R u71 Z717 71),(R u36 Z1752 36),(R u121 Z2943 121),(R u71 Z717 71)⟩,⟨Z1003,(R u107 Z2201 107),Z3510,Z1003⟩,⟨(R u121 Z1255 121),Z2472,Z3861,(R u121 Z1255 121)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R u96 Z1523 96),Z2813,(R (R Z473 u66 66) u106 106)⟩,⟨(R Z787 u72 72),Z1889,(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z787 u72 72)⟩,⟨(R u6 Z1077 6),(R Z2302 u61 61),Z3575,(R u6 Z1077 6)⟩,⟨(R Z1320 u122 122),(R u121 Z2529 121),(R (R Z4021 u42 42) u106 106),(R Z1320 u122 122)⟩⟩,⟨⟨Z579,(R u96 Z1565 96),Z2841,Z579⟩,⟨(R u50 Z863 50),(R u70 Z1941 70),Z3331,(R u50 Z863 50)⟩,⟨(R u7 Z1129 7),Z2357,Z3746,(R u7 Z1129 7)⟩,⟨(R u96 Z1402 96),(R Z2645 u123 123),(R (R Z4117 u42 42) u106 106),(R u96 Z1402 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1460,(R u50 Z2758 50),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z670 70),(R u65 Z1676 65),Z2889,(R u70 Z670 70)⟩,⟨(R Z947 u67 67),(R u71 Z2004 71),Z3427,(R Z947 u67 67)⟩,⟨(R u96 Z1204 96),(R u107 Z2419 107),Z3817,(R u96 Z1204 96)⟩⟩,⟨⟨(R u65 Z402 65),(R Z1502 u32 32),Z2793,(R u65 Z402 65)⟩,⟨(R u71 Z726 71),(R u107 Z1789 107),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u71 Z726 71)⟩,⟨Z1032,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3524,Z1032⟩,⟨(R u121 Z1261 121),(R Z2484 u128 128),Z3874,(R u121 Z1261 121)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1534,Z2818,(R (R Z500 u3 3) u43 43)⟩,⟨(R u65 Z821 65),(R Z1900 u69 69),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z821 65)⟩,⟨(R u70 Z1093 70),(R (R Z2325 u105 105) u125 125),Z3596,(R u70 Z1093 70)⟩,⟨(R Z1345 u59 59),(R (R (R u50 Z2562 50) u52 52) u58 58),Z4033,(R Z1345 u59 59)⟩⟩,⟨⟨(R Z602 u5 5),(R u96 Z1570 96),Z2846,(R Z602 u5 5)⟩,⟨(R (R Z896 u66 66) u114 114),(R u70 Z1950 70),Z3339,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1144 71),Z2365,Z3760,(R u71 Z1144 71)⟩,⟨(R u124 (R u96 Z1408 96) 124),(R u124 Z2691 124),(R (R Z4122 u42 42) u106 106),(R u124 (R u96 Z1408 96) 124)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1477 u125 125),Z2762,(R u70 Z279 70)⟩,⟨(R u70 Z677 70),(R Z1687 u105 105),(R Z2907 u128 128),(R u70 Z677 70)⟩,⟨(R Z974 u52 52),(R u36 Z2023 36),Z3443,(R Z974 u52 52)⟩,⟨(R u57 Z1223 57),Z2424,Z3828,(R u57 Z1223 57)⟩⟩,⟨⟨(R Z417 u105 105),(R u96 Z1511 96),(R Z2802 u114 114),(R Z417 u105 105)⟩,⟨(R u71 Z732 71),(R u36 Z1812 36),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u71 Z732 71)⟩,⟨Z1048,(R u124 (R u107 Z2259 107) 124),Z3563,Z1048⟩,⟨(R Z1291 u58 58),(R u57 (R u50 Z2490 50) 57),Z3878,(R Z1291 u58 58)⟩⟩,⟨⟨(R u107 Z519 107),Z1550,Z2824,(R u107 Z519 107)⟩,⟨(R u65 Z834 65),(R u6 Z1918 6),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u65 Z834 65)⟩,⟨(R u70 Z1100 70),Z2329,Z3620,(R u70 Z1100 70)⟩,⟨(R Z1371 u123 123),(R (R Z2615 u52 52) u59 59),(R (R Z4066 u42 42) u106 106),(R Z1371 u123 123)⟩⟩,⟨⟨Z625,Z1576,Z2853,Z625⟩,⟨Z905,(R u7 Z1967 7),Z3375,Z905⟩,⟨(R u71 Z1153 71),(R Z2380 u106 106),Z3776,(R u71 Z1153 71)⟩,⟨(R u124 Z1416 124),(R Z2721 u61 61),(R u124 Z1416 124),(R u124 Z1416 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u124 Z1421 124),(R Z2748 u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z647 6),(R (R u96 Z1636 96) u128 128),Z2858,(R u6 Z647 6)⟩,⟨Z926,(R u71 Z1991 71),Z3384,Z926⟩,⟨(R (R Z1184 u8 8) u32 32),Z2392,Z3786,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R u71 Z313 71),Z1486,(R u50 Z2771 50),(R u71 Z313 71)⟩,⟨(R u7 Z706 7),(R (R (R (R Z1745 u66 66) u100 100) u106 106) u114 114),(R u57 Z2927 57),(R u7 Z706 7)⟩,⟨Z998,(R (R Z2062 u72 72) u100 100),Z3501,Z998⟩,⟨(R u121 Z1249 121),Z2439,Z3837,(R u121 Z1249 121)⟩⟩,⟨⟨Z450,(R u96 Z1519 96),Z2808,Z450⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1875 u5 5),Z3204,(R (R Z760 u8 8) u32 32)⟩,⟨(R u6 Z1067 6),Z2287,Z3570,(R u6 Z1067 6)⟩,⟨(R Z1317 u122 122),(R u57 Z2502 57),Z3884,(R Z1317 u122 122)⟩⟩,⟨⟨(R Z552 u44 44),(R u96 Z1562 96),Z2838,(R Z552 u44 44)⟩,⟨Z856,(R u70 Z1935 70),Z3319,Z856⟩,⟨(R u7 Z1118 7),Z2343,Z3663,(R u7 Z1118 7)⟩,⟨Z1378,(R Z2641 u123 123),(R (R Z4079 u42 42) u106 106),Z1378⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1450 u61 61),Z2753,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z664 70),Z1661,(R (R Z2881 u52 52) u64 64),(R u70 Z664 70)⟩,⟨Z939,(R u71 Z2000 71),Z3413,Z939⟩,⟨(R u96 Z1194 96),Z2412,Z3801,(R u96 Z1194 96)⟩⟩,⟨⟨(R u1 Z379 1),Z1491,Z2783,(R u1 Z379 1)⟩,⟨(R u71 Z720 71),(R u107 Z1783 107),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z720 71)⟩,⟨Z1022,(R u107 Z2203 107),Z3515,Z1022⟩,⟨(R u121 Z1257 121),Z2474,Z3866,(R u121 Z1257 121)⟩⟩,⟨⟨Z474,Z1525,Z2814,Z474⟩,⟨(R u1 Z798 1),Z1890,(R (R Z3208 u125 125) u128 128),(R u1 Z798 1)⟩,⟨(R u70 Z1086 70),Z2306,Z3589,(R u70 Z1086 70)⟩,⟨(R Z1321 u122 122),(R u121 Z2531 121),Z4023,(R Z1321 u122 122)⟩⟩,⟨⟨Z590,(R u96 Z1566 96),Z2843,Z590⟩,⟨Z882,(R u70 Z1946 70),Z3333,Z882⟩,⟨(R u7 Z1130 7),Z2358,Z3756,(R u7 Z1130 7)⟩,⟨Z1403,(R Z2646 u123 123),(R (R Z4118 u42 42) u106 106),Z1403⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1465,(R u50 Z2759 50),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z673 70),(R u65 Z1679 65),Z2898,(R u70 Z673 70)⟩,⟨(R Z950 u67 67),Z2005,Z3433,(R Z950 u67 67)⟩,⟨(R u96 Z1207 96),(R u107 Z2420 107),Z3823,(R u96 Z1207 96)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1508 96),Z2794,(R u65 Z405 65)⟩,⟨(R u71 Z727 71),(R (R Z1795 u67 67) u100 100),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u71 Z727 71)⟩,⟨Z1035,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3545,Z1035⟩,⟨Z1269,(R Z2485 u128 128),Z3875,Z1269⟩⟩,⟨⟨(R u107 Z510 107),Z1546,Z2819,(R u107 Z510 107)⟩,⟨(R u65 Z824 65),(R Z1901 u69 69),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z824 65)⟩,⟨(R u70 Z1095 70),(R Z2326 u125 125),Z3602,(R u70 Z1095 70)⟩,⟨(R Z1346 u59 59),(R (R (R u50 Z2563 50) u52 52) u58 58),(R (R Z4037 u42 42) u106 106),(R Z1346 u59 59)⟩⟩,⟨⟨Z612,Z1571,Z2847,Z612⟩,⟨Z898,(R u70 Z1951 70),Z3341,Z898⟩,⟨(R u71 Z1148 71),Z2369,Z3762,(R u71 Z1148 71)⟩,⟨(R u124 Z1410 124),(R (R Z2696 u100 100) u114 114),Z4153,(R u124 Z1410 124)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1478 u125 125),(R u50 Z2764 50),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z679 70),(R u50 (R u36 Z1696 36) 50),(R Z2909 u128 128),(R u70 Z679 70)⟩,⟨(R Z975 u52 52),(R u36 Z2028 36),Z3446,(R Z975 u52 52)⟩,⟨(R u57 Z1225 57),(R u107 Z2425 107),Z3829,(R u57 Z1225 57)⟩⟩,⟨⟨Z424,Z1514,(R Z2804 u114 114),Z424⟩,⟨Z735,(R (R (R u36 Z1824 36) u44 44) u52 52),Z3158,Z735⟩,⟨(R Z1051 u69 69),(R u124 Z2268 124),Z3564,(R Z1051 u69 69)⟩,⟨(R Z1292 u58 58),(R u57 (R u50 Z2493 50) 57),Z3880,(R Z1292 u58 58)⟩⟩,⟨⟨(R Z521 u67 67),Z1552,Z2833,(R Z521 u67 67)⟩,⟨(R u65 Z837 65),(R u6 Z1921 6),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u65 Z837 65)⟩,⟨(R u70 Z1102 70),Z2332,Z3629,(R u70 Z1102 70)⟩,⟨(R Z1372 u123 123),(R (R Z2616 u52 52) u59 59),Z4068,(R Z1372 u123 123)⟩⟩,⟨⟨(R Z627 u69 69),Z1586,Z2854,(R Z627 u69 69)⟩,⟨Z907,(R u7 Z1968 7),Z3376,Z907⟩,⟨(R u71 Z1155 71),(R Z2381 u106 106),Z3778,(R u71 Z1155 71)⟩,⟨(R u124 Z1417 124),Z2729,(R u124 Z1417 124),(R u124 Z1417 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1428,(R Z2750 u125 125),(R u65 Z31 65)⟩,⟨(R u6 Z650 6),(R (R u96 Z1637 96) u128 128),Z2859,(R u6 Z650 6)⟩,⟨Z929,(R u71 Z1993 71),Z3385,Z929⟩,⟨(R (R Z1187 u8 8) u32 32),Z2396,Z3787,(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1487,Z2777,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z709,Z1746,(R u57 Z2928 57),Z709⟩,⟨Z1001,(R u57 Z2081 57),Z3508,Z1001⟩,⟨(R u121 Z1251 121),(R (R Z2456 u44 44) u64 64),Z3839,(R u121 Z1251 121)⟩⟩,⟨⟨Z453,(R u96 Z1520 96),Z2811,Z453⟩,⟨(R u96 Z775 96),Z1883,(R (R (R Z3205 u122 122) u125 125) u128 128),(R u96 Z775 96)⟩,⟨(R u6 Z1071 6),(R Z2297 u61 61),Z3572,(R u6 Z1071 6)⟩,⟨(R Z1318 u122 122),(R u121 Z2525 121),Z3885,(R Z1318 u122 122)⟩⟩,⟨⟨Z568,(R u96 Z1563 96),Z2839,Z568⟩,⟨(R u50 Z858 50),(R u70 Z1938 70),Z3320,(R u50 Z858 50)⟩,⟨(R u7 Z1126 7),Z2345,Z3733,(R u7 Z1126 7)⟩,⟨Z1383,(R Z2642 u123 123),(R (R Z4114 u42 42) u106 106),Z1383⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1451 u61 61),(R u50 Z2754 50),(R u36 Z161 36)⟩,⟨(R u70 Z667 70),(R u65 Z1670 65),(R Z2882 u52 52),(R u70 Z667 70)⟩,⟨Z942,(R u71 Z2002 71),Z3415,Z942⟩,⟨(R u96 Z1198 96),(R u107 Z2414 107),Z3803,(R u96 Z1198 96)⟩⟩,⟨⟨(R u65 Z396 65),Z1499,Z2787,(R u65 Z396 65)⟩,⟨(R u71 Z721 71),Z1784,(R u124 Z3098 124),(R u71 Z721 71)⟩,⟨(R Z1027 u5 5),(R u107 Z2205 107),Z3517,(R Z1027 u5 5)⟩,⟨(R u121 Z1258 121),Z2479,Z3868,(R u121 Z1258 121)⟩⟩,⟨⟨Z477,Z1526,Z2815,Z477⟩,⟨(R u1 Z811 1),Z1892,Z3211,(R u1 Z811 1)⟩,⟨(R u70 Z1089 70),Z2317,Z3591,(R u70 Z1089 70)⟩,⟨Z1339,(R u121 Z2532 121),Z4024,Z1339⟩⟩,⟨⟨Z596,(R u96 Z1567 96),Z2844,Z596⟩,⟨(R (R Z894 u66 66) u114 114),(R u70 Z1947 70),Z3335,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1139 71),Z2359,Z3758,(R u71 Z1139 71)⟩,⟨(R u124 Z1405 124),(R u124 Z2678 124),(R (R Z4119 u42 42) u106 106),(R u124 Z1405 124)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1466,(R u50 Z2760 50),(R u70 Z277 70)⟩,⟨(R u70 Z674 70),(R u65 Z1682 65),Z2901,(R u70 Z674 70)⟩,⟨Z952,(R u36 Z2016 36),Z3434,Z952⟩,⟨(R Z1212 u72 72),(R u107 Z2421 107),Z3826,(R Z1212 u72 72)⟩⟩,⟨⟨(R u65 Z408 65),(R u96 Z1509 96),(R Z2800 u114 114),(R u65 Z408 65)⟩,⟨(R u71 Z729 71),(R u36 Z1800 36),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u71 Z729 71)⟩,⟨Z1039,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3546,Z1039⟩,⟨Z1274,(R Z2486 u128 128),Z3876,Z1274⟩⟩,⟨⟨(R u107 Z513 107),Z1547,Z2820,(R u107 Z513 107)⟩,⟨(R u65 Z828 65),(R Z1903 u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z828 65)⟩,⟨(R u70 Z1097 70),(R (R Z2327 u105 105) u125 125),Z3610,(R u70 Z1097 70)⟩,⟨Z1365,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4044,Z1365⟩⟩,⟨⟨Z616,Z1573,Z2849,Z616⟩,⟨Z900,Z1952,Z3372,Z900⟩,⟨(R u71 Z1150 71),Z2371,Z3763,(R u71 Z1150 71)⟩,⟨(R u96 Z1412 96),Z2700,Z4158,(R u96 Z1412 96)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1479 u125 125),Z2767,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z701 7),(R u50 (R u36 Z1705 36) 50),(R Z2910 u128 128),(R u7 Z701 7)⟩,⟨(R Z977 u52 52),Z2051,Z3464,(R Z977 u52 52)⟩,⟨(R u57 Z1226 57),(R u107 Z2427 107),Z3830,(R u57 Z1226 57)⟩⟩,⟨⟨Z427,Z1516,(R Z2805 u114 114),Z427⟩,⟨Z739,Z1852,(R (R (R Z3179 u58 58) u61 61) u64 64),Z739⟩,⟨(R Z1053 u69 69),Z2276,Z3566,(R Z1053 u69 69)⟩,⟨(R Z1293 u58 58),(R u57 (R u50 Z2496 50) 57),Z3881,(R Z1293 u58 58)⟩⟩,⟨⟨Z529,Z1553,Z2834,Z529⟩,⟨Z845,(R u6 Z1923 6),(R (R (R Z3260 u123 123) u125 125) u128 128),Z845⟩,⟨(R u70 Z1103 70),Z2333,Z3652,(R u70 Z1103 70)⟩,⟨(R Z1373 u123 123),(R (R Z2619 u52 52) u59 59),Z4069,(R Z1373 u123 123)⟩⟩,⟨⟨(R Z628 u69 69),(R u96 Z1618 96),Z2855,(R Z628 u69 69)⟩,⟨Z913,(R u7 Z1974 7),Z3378,Z913⟩,⟨(R u71 Z1156 71),Z2382,Z3780,(R u71 Z1156 71)⟩,⟨(R u96 Z1418 96),Z2730,(R u96 Z1418 96),(R u96 Z1418 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1431,(R Z2751 u125 125),(R u65 Z32 65)⟩,⟨(R u6 Z653 6),(R (R u96 Z1638 96) u128 128),Z2863,(R u6 Z653 6)⟩,⟨Z933,(R u71 Z1994 71),Z3386,Z933⟩,⟨(R u96 Z1191 96),Z2398,Z3789,(R u96 Z1191 96)⟩⟩,⟨⟨(R u1 Z373 1),Z1488,Z2781,(R u1 Z373 1)⟩,⟨(R u71 Z714 71),(R u36 Z1749 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u71 Z714 71)⟩,⟨Z1002,(R u57 Z2083 57),Z3509,Z1002⟩,⟨(R u121 Z1252 121),(R (R Z2458 u44 44) u64 64),Z3854,(R u121 Z1252 121)⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u96 Z1522 96),Z2812,(R (R Z469 u66 66) u106 106)⟩,⟨(R u96 Z784 96),Z1886,(R (R (R Z3206 u122 122) u125 125) u128 128),(R u96 Z784 96)⟩,⟨(R u6 Z1074 6),(R Z2299 u61 61),Z3574,(R u6 Z1074 6)⟩,⟨(R Z1319 u122 122),(R u121 Z2528 121),Z3886,(R Z1319 u122 122)⟩⟩,⟨⟨Z569,(R u96 Z1564 96),Z2840,Z569⟩,⟨(R u50 Z860 50),(R u70 Z1940 70),Z3321,(R u50 Z860 50)⟩,⟨(R u7 Z1127 7),(R Z2351 u42 42),Z3735,(R u7 Z1127 7)⟩,⟨Z1389,(R Z2644 u123 123),(R (R Z4115 u42 42) u106 106),Z1389⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R Z1453 u61 61),Z2755,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z668 70),(R u65 Z1673 65),(R (R Z2885 u52 52) u64 64),(R u70 Z668 70)⟩,⟨(R Z945 u67 67),(R u71 Z2003 71),Z3417,(R Z945 u67 67)⟩,⟨(R u96 Z1200 96),(R u107 Z2415 107),Z3808,(R u96 Z1200 96)⟩⟩,⟨⟨(R u65 Z399 65),Z1500,Z2788,(R u65 Z399 65)⟩,⟨(R u71 Z723 71),(R u107 Z1786 107),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u71 Z723 71)⟩,⟨(R Z1028 u5 5),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3519,(R Z1028 u5 5)⟩,⟨(R u121 Z1260 121),(R Z2482 u128 128),Z3873,(R u121 Z1260 121)⟩⟩,⟨⟨Z480,Z1532,Z2817,Z480⟩,⟨Z814,Z1895,Z3231,Z814⟩,⟨(R u70 Z1091 70),(R (R Z2323 u105 105) u125 125),Z3593,(R u70 Z1091 70)⟩,⟨(R Z1344 u59 59),(R Z2537 u114 114),Z4028,(R Z1344 u59 59)⟩⟩,⟨⟨Z599,(R u96 Z1569 96),Z2845,Z599⟩,⟨(R (R Z895 u66 66) u114 114),(R u70 Z1949 70),Z3337,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1142 71),Z2363,Z3759,(R u71 Z1142 71)⟩,⟨(R u96 Z1406 96),(R u124 Z2682 124),(R (R Z4121 u42 42) u106 106),(R u96 Z1406 96)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1476 u125 125),Z2761,(R u70 Z278 70)⟩,⟨(R u70 Z676 70),(R u65 Z1685 65),(R Z2906 u128 128),(R u70 Z676 70)⟩,⟨(R Z973 u52 52),(R u36 Z2022 36),Z3437,(R Z973 u52 52)⟩,⟨(R u57 Z1220 57),Z2422,Z3827,(R u57 Z1220 57)⟩⟩,⟨⟨(R u65 Z411 65),(R u96 Z1510 96),(R Z2801 u114 114),(R u65 Z411 65)⟩,⟨(R u71 Z730 71),(R u36 Z1803 36),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u71 Z730 71)⟩,⟨Z1045,(R u124 (R u107 Z2255 107) 124),Z3547,Z1045⟩,⟨Z1286,Z2488,Z3877,Z1286⟩⟩,⟨⟨(R u107 Z516 107),Z1549,Z2823,(R u107 Z516 107)⟩,⟨(R u65 Z830 65),Z1905,(R (R Z3237 u59 59) u61 61),(R u65 Z830 65)⟩,⟨(R u70 Z1099 70),(R (R Z2328 u105 105) u125 125),Z3613,(R u70 Z1099 70)⟩,⟨(R Z1370 u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z4052 u42 42) u106 106),(R Z1370 u123 123)⟩⟩,⟨⟨Z622,Z1575,Z2850,Z622⟩,⟨Z902,Z1958,Z3373,Z902⟩,⟨(R u71 Z1152 71),(R Z2377 u106 106),Z3775,(R u71 Z1152 71)⟩,⟨(R u124 (R u96 Z1414 96) 124),Z2713,Z4163,(R u124 (R u96 Z1414 96) 124)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z1480 u125 125),Z2768,(R u71 Z311 71)⟩,⟨(R u7 Z703 7),(R (R (R (R Z1743 u66 66) u100 100) u106 106) u114 114),(R Z2911 u128 128),(R u7 Z703 7)⟩,⟨Z984,(R (R Z2059 u72 72) u100 100),Z3469,Z984⟩,⟨(R u57 Z1229 57),Z2432,Z3833,(R u57 Z1229 57)⟩⟩,⟨⟨Z433,Z1517,Z2806,Z433⟩,⟨Z746,Z1866,(R (R (R Z3180 u58 58) u61 61) u64 64),Z746⟩,⟨Z1057,Z2280,Z3568,Z1057⟩,⟨(R Z1294 u58 58),(R u57 (R u50 Z2497 50) 57),Z3882,(R Z1294 u58 58)⟩⟩,⟨⟨(R Z550 u44 44),(R Z1558 u32 32),Z2835,(R Z550 u44 44)⟩,⟨Z847,(R u6 Z1924 6),Z3317,Z847⟩,⟨Z1105,Z2337,Z3653,Z1105⟩,⟨Z1375,Z2624,Z4072,Z1375⟩⟩,⟨⟨Z633,(R u96 Z1624 96),Z2856,Z633⟩,⟨Z916,(R u7 Z1976 7),Z3380,Z916⟩,⟨Z1163,Z2385,Z3783,Z1163⟩,⟨(R u124 (R u96 Z1419 96) 124),Z2733,(R u124 (R u96 Z1419 96) 124),(R u124 (R u96 Z1419 96) 124)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p1831565 ok1831565)
  · have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
    have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
    have u1 := Z1
    have u65 := Z2
    have u6 := Z247
    have u70 := Z248
    have u7 := Z281
    have u71 := Z282
    have u43 := (R u107 Z2170 107)
    have u57 := Z2912
    have u121 := Z2913
    have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
    have u5 := Z3893
    have u69 := Z3894
    have u2 := (R (R Z3915 u36 36) u100 100)
    have u66 := (R (R Z3916 u36 36) u100 100)
    have u3 := (R (R Z3955 u36 36) u100 100)
    have u67 := (R (R Z3956 u36 36) u100 100)
    have u8 := (R (R Z3991 u36 36) u100 100)
    have u72 := (R (R Z3992 u36 36) u100 100)
    have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
    have good : Claims4 f s1825501 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R Z1478 u125 125),(R u50 Z2758 50),(R (R Z4109 u36 36) u100 100)⟩,⟨(R u70 Z667 70),(R u65 Z1682 65),(R u121 Z2943 121),(R u70 Z667 70)⟩,⟨Z1001,(R (R Z2033 u8 8) u36 36),Z3568,Z1001⟩,⟨(R u57 Z1232 57),(R u107 Z2414 107),Z3861,(R u57 Z1232 57)⟩⟩,⟨⟨Z368,Z1516,(R Z2805 u114 114),Z4156⟩,⟨(R u71 Z723 71),Z1852,(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z723 71)⟩,⟨(R Z1053 u69 69),(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3651,(R Z1053 u69 69)⟩,⟨Z1312,(R Z2484 u128 128),Z4016,Z1312⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R Z1555 u32 32),Z2836,(R (R Z469 u66 66) u106 106)⟩,⟨(R u65 Z828 65),(R u6 Z1918 6),Z3321,(R u65 Z828 65)⟩,⟨(R u7 Z1116 7),(R (R Z2325 u105 105) u125 125),Z3737,(R u7 Z1116 7)⟩,⟨Z1378,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4040,Z1378⟩⟩,⟨⟨Z596,(R u96 Z1615 96),Z2858,Z596⟩,⟨Z907,(R u7 Z1968 7),Z3386,Z907⟩,⟨Z1170,Z2363,Z3803,Z1170⟩,⟨(R u124 (R u96 Z1419 96) 124),(R u124 Z2691 124),Z4069,(R u124 (R u96 Z1419 96) 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1486,(R u50 Z2770 50),Z4134⟩,⟨(R u70 Z674 70),(R u50 (R u42 Z1701 42) 50),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R u70 Z674 70)⟩,⟨Z1019,(R u57 (R u42 Z2070 42) 57),Z3574,Z1019⟩,⟨(R u121 Z1251 121),(R u107 Z2421 107),Z3874,(R u121 Z1251 121)⟩⟩,⟨⟨(R u65 Z399 65),(R u96 Z1520 96),Z2811,Z4163⟩,⟨(R u71 Z732 71),(R Z1874 u5 5),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z732 71)⟩,⟨(R u6 Z1074 6),(R u124 (R u107 Z2255 107) 124),Z3666,(R u6 Z1074 6)⟩,⟨(R Z1320 u122 122),(R u57 (R u50 Z2493 50) 57),Z4023,(R Z1320 u122 122)⟩⟩,⟨⟨(R u107 Z504 107),(R u96 Z1564 96),Z2841,(R u107 Z504 107)⟩,⟨Z845,(R u70 Z1935 70),Z3333,Z845⟩,⟨(R u7 Z1130 7),Z2329,Z3762,(R u7 Z1130 7)⟩,⟨(R u96 Z1402 96),Z2594,Z4047,(R u96 Z1402 96)⟩⟩,⟨⟨Z612,(R (R u96 Z1635 96) u128 128),Z2889,Z612⟩,⟨Z931,(R u7 Z1978 7),Z3437,Z931⟩,⟨Z1193,(R Z2376 u106 106),Z3826,Z1193⟩,⟨Z1431,(R Z2721 u61 61),Z4075,Z1431⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1491,Z2787,Z4139⟩,⟨(R u7 Z700 7),(R (R (R (R Z1745 u66 66) u100 100) u106 106) u114 114),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R u7 Z700 7)⟩,⟨Z1032,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3589,Z1032⟩,⟨(R u121 Z1258 121),(R u107 Z2427 107),Z3878,(R u121 Z1258 121)⟩⟩,⟨⟨(R u65 Z411 65),Z1526,Z2815,(R u65 Z411 65)⟩,⟨(R u96 Z775 96),Z1889,(R (R Z3237 u59 59) u61 61),(R u96 Z775 96)⟩,⟨(R u70 Z1095 70),Z2287,Z3696,(R u70 Z1095 70)⟩,⟨(R Z1345 u59 59),(R u57 Z2505 57),Z4028,(R Z1345 u59 59)⟩⟩,⟨⟨(R u107 Z516 107),(R u96 Z1569 96),Z2847,(R u107 Z516 107)⟩,⟨Z856,(R u70 Z1946 70),Z3341,Z856⟩,⟨(R u71 Z1146 71),(R u42 Z2336 42),Z3778,(R u71 Z1146 71)⟩,⟨(R u96 Z1407 96),Z2626,Z4055,(R u96 Z1407 96)⟩⟩,⟨⟨(R Z627 u69 69),(R (R u96 Z1639 96) u128 128),(R Z2906 u128 128),(R Z627 u69 69)⟩,⟨Z939,(R u71 Z1997 71),Z3469,Z939⟩,⟨(R u96 Z1204 96),Z2382,Z3830,(R u96 Z1204 96)⟩,⟨Z1459,Z2733,Z4085,Z1459⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u96 Z1509 96),(R Z2800 u114 114),Z4145⟩,⟨(R u71 Z714 71),Z1784,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z714 71)⟩,⟨Z1041,(R u107 Z2201 107),Z3610,Z1041⟩,⟨(R Z1291 u58 58),(R (R Z2458 u44 44) u64 64),Z3883,(R Z1291 u58 58)⟩⟩,⟨⟨(R u42 Z434 42),Z1549,Z2829,(R u42 Z434 42)⟩,⟨(R u1 Z802 1),(R Z1901 u69 69),Z3317,(R u1 Z802 1)⟩,⟨(R u70 Z1102 70),Z2304,Z3713,(R u70 Z1102 70)⟩,⟨(R Z1373 u123 123),(R u121 Z2531 121),Z4033,(R Z1373 u123 123)⟩⟩,⟨⟨Z568,Z1576,Z2854,Z568⟩,⟨Z882,(R u70 Z1951 70),Z3380,Z882⟩,⟨(R u71 Z1153 71),(R u42 Z2348 42),Z3786,(R u71 Z1153 71)⟩,⟨(R u96 Z1412 96),(R Z2645 u123 123),Z4062,(R u96 Z1412 96)⟩⟩,⟨⟨(R u6 Z641 6),(R u65 Z1670 65),(R Z2911 u128 128),(R u6 Z641 6)⟩,⟨(R Z948 u67 67),(R u71 Z2004 71),Z3546,(R Z948 u67 67)⟩,⟨(R u57 Z1220 57),Z2392,Z3839,(R u57 Z1220 57)⟩,⟨Z1466,(R Z2751 u125 125),(R (R Z4104 u36 36) u100 100),Z1466⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1479 u125 125),(R u50 Z2764 50),(R (R Z4111 u36 36) u100 100)⟩,⟨(R u70 Z668 70),(R u65 Z1685 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u70 Z668 70)⟩,⟨Z1002,(R (R Z2059 u72 72) u100 100),Z3569,Z1002⟩,⟨(R u57 Z1235 57),(R u107 Z2415 107),Z3866,(R u57 Z1235 57)⟩⟩,⟨⟨(R u1 Z373 1),Z1517,Z2806,Z4158⟩,⟨(R u71 Z726 71),Z1860,(R (R Z3208 u125 125) u128 128),(R u71 Z726 71)⟩,⟨(R u6 Z1060 6),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3661,(R u6 Z1060 6)⟩,⟨(R Z1317 u122 122),(R Z2486 u128 128),Z4017,(R Z1317 u122 122)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),(R u96 Z1561 96),Z2838,(R (R Z473 u66 66) u106 106)⟩,⟨(R u65 Z830 65),(R u6 Z1920 6),Z3327,(R u65 Z830 65)⟩,⟨(R u7 Z1118 7),(R Z2326 u125 125),Z3756,(R u7 Z1118 7)⟩,⟨Z1383,(R (R (R u50 Z2563 50) u52 52) u58 58),Z4043,Z1383⟩⟩,⟨⟨Z599,(R u96 Z1618 96),Z2859,Z599⟩,⟨Z913,(R u7 Z1971 7),Z3388,Z913⟩,⟨Z1176,Z2365,Z3806,Z1176⟩,⟨(R u124 (R u96 Z1420 96) 124),(R (R Z2696 u100 100) u114 114),Z4071,(R u124 (R u96 Z1420 96) 124)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1487,Z2781,Z4135⟩,⟨(R u70 Z676 70),(R u50 (R u42 Z1710 42) 50),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R u70 Z676 70)⟩,⟨Z1022,(R u57 (R u42 Z2072 42) 57),Z3575,Z1022⟩,⟨(R u121 Z1252 121),Z2422,Z3875,(R u121 Z1252 121)⟩⟩,⟨⟨(R u65 Z402 65),(R u96 Z1522 96),Z2812,Z4164⟩,⟨Z735,(R Z1875 u5 5),(R (R (R Z3233 u59 59) u61 61) u64 64),Z735⟩,⟨(R u6 Z1077 6),(R u124 (R u107 Z2259 107) 124),Z3670,(R u6 Z1077 6)⟩,⟨(R Z1321 u122 122),(R u57 (R u50 Z2496 50) 57),Z4024,(R Z1321 u122 122)⟩⟩,⟨⟨(R u107 Z507 107),(R u96 Z1565 96),Z2844,(R u107 Z507 107)⟩,⟨Z847,(R u70 Z1938 70),Z3335,Z847⟩,⟨(R u71 Z1139 71),(R u42 Z2330 42),Z3763,(R u71 Z1139 71)⟩,⟨Z1403,(R (R Z2615 u52 52) u59 59),Z4048,Z1403⟩⟩,⟨⟨Z616,(R (R u96 Z1636 96) u128 128),Z2892,Z616⟩,⟨Z933,(R u71 Z1988 71),Z3441,Z933⟩,⟨(R u96 Z1194 96),(R Z2377 u106 106),Z3827,(R u96 Z1194 96)⟩,⟨Z1439,(R Z2722 u61 61),(R (R Z4078 u36 36) u100 100),Z1439⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1500,Z2788,Z4141⟩,⟨(R u7 Z701 7),Z1746,Z3158,(R u7 Z701 7)⟩,⟨Z1035,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3591,Z1035⟩,⟨(R u121 Z1260 121),Z2435,Z3880,(R u121 Z1260 121)⟩⟩,⟨⟨(R Z417 u105 105),Z1532,Z2817,(R Z417 u105 105)⟩,⟨(R Z787 u72 72),Z1890,(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z787 u72 72)⟩,⟨(R u70 Z1097 70),(R Z2297 u61 61),Z3707,(R u70 Z1097 70)⟩,⟨(R Z1370 u123 123),(R u121 Z2525 121),Z4030,(R Z1370 u123 123)⟩⟩,⟨⟨(R u107 Z519 107),(R u96 Z1570 96),Z2849,(R u107 Z519 107)⟩,⟨(R u50 Z858 50),(R u70 Z1947 70),Z3372,(R u50 Z858 50)⟩,⟨(R u71 Z1148 71),(R u42 Z2340 42),Z3780,(R u71 Z1148 71)⟩,⟨(R u124 (R u96 Z1408 96) 124),(R Z2641 u123 123),Z4057,(R u124 (R u96 Z1408 96) 124)⟩⟩,⟨⟨(R Z628 u69 69),(R u1 Z1644 1),(R Z2907 u128 128),(R Z628 u69 69)⟩,⟨Z942,(R u71 Z2000 71),Z3472,Z942⟩,⟨(R u96 Z1207 96),Z2385,Z3833,(R u96 Z1207 96)⟩,⟨Z1460,(R Z2747 u125 125),Z4086,Z1460⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u96 Z1510 96),(R Z2801 u114 114),Z4146⟩,⟨(R u71 Z717 71),(R u107 Z1786 107),Z3204,(R u71 Z717 71)⟩,⟨Z1045,(R u107 Z2203 107),Z3613,Z1045⟩,⟨(R Z1292 u58 58),Z2472,Z3884,(R Z1292 u58 58)⟩⟩,⟨⟨(R u42 Z437 42),Z1550,Z2833,(R u42 Z437 42)⟩,⟨(R u1 Z806 1),(R Z1903 u69 69),Z3318,(R u1 Z806 1)⟩,⟨(R u70 Z1103 70),Z2306,Z3715,(R u70 Z1103 70)⟩,⟨(R Z1374 u123 123),(R u121 Z2532 121),Z4034,(R Z1374 u123 123)⟩⟩,⟨⟨Z569,Z1578,Z2855,Z569⟩,⟨(R (R Z894 u66 66) u114 114),Z1952,Z3382,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1155 71),Z2357,Z3787,(R u71 Z1155 71)⟩,⟨(R u124 (R u96 Z1414 96) 124),(R Z2646 u123 123),Z4063,(R u124 (R u96 Z1414 96) 124)⟩⟩,⟨⟨(R u6 Z642 6),(R u65 Z1673 65),(R u57 Z2926 57),(R u6 Z642 6)⟩,⟨(R Z950 u67 67),Z2005,Z3563,(R Z950 u67 67)⟩,⟨(R u57 Z1223 57),Z2398,Z3840,(R u57 Z1223 57)⟩,⟨Z1471,(R Z2752 u125 125),(R (R Z4105 u36 36) u100 100),Z1471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z1480 u125 125),(R u50 Z2765 50),(R (R Z4112 u36 36) u100 100)⟩,⟨(R u70 Z670 70),(R Z1687 u105 105),(R u124 Z3098 124),(R u70 Z670 70)⟩,⟨Z1003,(R (R Z2060 u72 72) u100 100),Z3570,Z1003⟩,⟨(R u121 Z1246 121),(R u107 Z2419 107),Z3868,(R u121 Z1246 121)⟩⟩,⟨⟨(R u1 Z385 1),(R u96 Z1518 96),Z2807,Z4160⟩,⟨(R u71 Z727 71),Z1866,Z3211,(R u71 Z727 71)⟩,⟨(R u6 Z1063 6),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3663,(R u6 Z1063 6)⟩,⟨(R Z1318 u122 122),Z2488,Z4018,(R Z1318 u122 122)⟩⟩,⟨⟨Z474,(R u96 Z1562 96),Z2839,Z474⟩,⟨(R u65 Z834 65),(R u6 Z1923 6),Z3328,(R u65 Z834 65)⟩,⟨(R u7 Z1126 7),(R (R Z2327 u105 105) u125 125),Z3759,(R u7 Z1126 7)⟩,⟨Z1389,(R (R (R u50 Z2565 50) u52 52) u58 58),Z4044,Z1389⟩⟩,⟨⟨(R Z601 u5 5),(R u96 Z1624 96),(R (R Z2880 u52 52) u64 64),(R Z601 u5 5)⟩,⟨Z926,(R u7 Z1974 7),Z3390,Z926⟩,⟨(R (R Z1184 u8 8) u32 32),Z2369,Z3823,(R (R Z1184 u8 8) u32 32)⟩,⟨(R u124 Z1421 124),Z2700,Z4072,(R u124 Z1421 124)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1488,Z2782,Z4136⟩,⟨(R u70 Z677 70),(R (R (R (R Z1743 u66 66) u100 100) u106 106) u114 114),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u70 Z677 70)⟩,⟨(R Z1025 u5 5),(R u57 (R u42 Z2074 42) 57),Z3579,(R Z1025 u5 5)⟩,⟨(R u121 Z1255 121),Z2424,Z3876,(R u121 Z1255 121)⟩⟩,⟨⟨(R u65 Z405 65),(R u96 Z1523 96),Z2813,Z4167⟩,⟨Z739,Z1883,(R (R (R Z3234 u59 59) u61 61) u64 64),Z739⟩,⟨(R u70 Z1091 70),(R u124 Z2268 124),Z3689,(R u70 Z1091 70)⟩,⟨Z1322,(R u57 (R u50 Z2497 50) 57),Z4026,Z1322⟩⟩,⟨⟨(R u107 Z510 107),(R u96 Z1566 96),Z2845,(R u107 Z510 107)⟩,⟨(R u50 Z849 50),(R u70 Z1940 70),Z3337,(R u50 Z849 50)⟩,⟨(R u71 Z1142 71),Z2332,Z3775,(R u71 Z1142 71)⟩,⟨(R u124 Z1405 124),(R (R Z2616 u52 52) u59 59),Z4049,(R u124 Z1405 124)⟩⟩,⟨⟨Z622,(R (R u96 Z1637 96) u128 128),Z2898,Z622⟩,⟨Z935,(R u71 Z1991 71),Z3443,Z935⟩,⟨(R u96 Z1198 96),(R Z2378 u106 106),Z3828,(R u96 Z1198 96)⟩,⟨(R Z1450 u61 61),Z2729,Z4082,(R Z1450 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1502 u32 32),Z2793,Z4142⟩,⟨(R u7 Z704 7),(R (R (R Z1768 u3 3) u36 36) u43 43),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u7 Z704 7)⟩,⟨Z1037,(R (R u42 Z2142 42) u58 58),Z3593,Z1037⟩,⟨(R u121 Z1261 121),Z2437,Z3881,(R u121 Z1261 121)⟩⟩,⟨⟨Z421,Z1534,Z2823,Z421⟩,⟨(R u1 Z798 1),Z1892,(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z798 1)⟩,⟨(R u70 Z1099 70),(R Z2299 u61 61),Z3708,(R u70 Z1099 70)⟩,⟨(R Z1371 u123 123),(R u121 Z2528 121),Z4031,(R Z1371 u123 123)⟩⟩,⟨⟨(R Z521 u67 67),Z1571,Z2850,(R Z521 u67 67)⟩,⟨(R u50 Z860 50),(R u70 Z1949 70),Z3373,(R u50 Z860 50)⟩,⟨(R u71 Z1150 71),(R u42 Z2341 42),Z3783,(R u71 Z1150 71)⟩,⟨(R u124 Z1410 124),(R Z2642 u123 123),Z4059,(R u124 Z1410 124)⟩⟩,⟨⟨Z633,(R u1 Z1647 1),(R Z2909 u128 128),Z633⟩,⟨(R Z945 u67 67),(R u71 Z2002 71),Z3521,(R Z945 u67 67)⟩,⟨(R Z1212 u72 72),Z2386,Z3835,(R Z1212 u72 72)⟩,⟨Z1462,(R Z2748 u125 125),Z4088,Z1462⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u96 Z1511 96),(R Z2802 u114 114),Z4153⟩,⟨(R u71 Z720 71),(R u107 Z1789 107),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z720 71)⟩,⟨Z1048,(R u107 Z2205 107),Z3620,Z1048⟩,⟨(R Z1293 u58 58),Z2479,Z3885,(R Z1293 u58 58)⟩⟩,⟨⟨(R u42 Z440 42),Z1552,Z2834,(R u42 Z440 42)⟩,⟨(R u65 Z821 65),(R u6 Z1912 6),Z3319,(R u65 Z821 65)⟩,⟨Z1105,Z2317,Z3733,Z1105⟩,⟨Z1375,(R Z2537 u114 114),(R (R Z4036 u36 36) u100 100),Z1375⟩⟩,⟨⟨Z580,Z1579,Z2856,Z580⟩,⟨(R (R Z895 u66 66) u114 114),(R u7 Z1965 7),Z3384,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1156 71),Z2358,Z3789,(R u71 Z1156 71)⟩,⟨(R u124 Z1416 124),(R u124 Z2678 124),(R (R Z4065 u36 36) u100 100),(R u124 Z1416 124)⟩⟩,⟨⟨(R u6 Z653 6),(R u65 Z1676 65),(R u57 Z2928 57),(R u6 Z653 6)⟩,⟨Z952,Z2019,Z3564,Z952⟩,⟨(R u57 Z1229 57),(R u107 Z2409 107),Z3841,(R u57 Z1229 57)⟩,⟨(R Z1476 u125 125),Z2753,(R (R Z4107 u36 36) u100 100),(R Z1476 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1481,Z2768,Z4132⟩,⟨(R u70 Z673 70),(R u42 Z1698 42),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R u70 Z673 70)⟩,⟨Z1013,(R (R Z2062 u72 72) u100 100),Z3572,Z1013⟩,⟨(R u121 Z1249 121),(R u107 Z2420 107),Z3873,(R u121 Z1249 121)⟩⟩,⟨⟨(R u65 Z396 65),(R u96 Z1519 96),Z2808,Z4161⟩,⟨(R u71 Z729 71),Z1869,Z3231,(R u71 Z729 71)⟩,⟨(R u6 Z1067 6),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3665,(R u6 Z1067 6)⟩,⟨(R Z1319 u122 122),(R u57 (R u50 Z2490 50) 57),(R (R Z4020 u36 36) u100 100),(R Z1319 u122 122)⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R u96 Z1563 96),Z2840,(R (R Z500 u3 3) u43 43)⟩,⟨(R u65 Z837 65),(R u6 Z1924 6),Z3331,(R u65 Z837 65)⟩,⟨(R u7 Z1127 7),(R (R Z2328 u105 105) u125 125),Z3760,(R u7 Z1127 7)⟩,⟨(R (R Z1400 u32 32) u60 60),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4046,(R (R Z1400 u32 32) u60 60)⟩⟩,⟨⟨(R Z602 u5 5),(R u96 Z1634 96),(R (R Z2881 u52 52) u64 64),(R Z602 u5 5)⟩,⟨Z929,(R u7 Z1976 7),Z3427,Z929⟩,⟨(R u96 Z1191 96),Z2371,Z3824,(R u96 Z1191 96)⟩,⟨Z1428,Z2712,Z4073,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1490,Z2783,Z4138⟩,⟨(R u70 Z679 70),(R (R (R Z1744 u66 66) u106 106) u114 114),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R u70 Z679 70)⟩,⟨(R Z1027 u5 5),(R u42 Z2126 42),Z3581,(R Z1027 u5 5)⟩,⟨(R u121 Z1257 121),(R u107 Z2425 107),Z3877,(R u121 Z1257 121)⟩⟩,⟨⟨(R u65 Z408 65),Z1525,Z2814,(R u65 Z408 65)⟩,⟨(R (R Z760 u8 8) u32 32),Z1886,(R (R Z3236 u59 59) u64 64),(R (R Z760 u8 8) u32 32)⟩,⟨(R u70 Z1093 70),Z2276,Z3690,(R u70 Z1093 70)⟩,⟨(R Z1344 u59 59),(R u57 Z2499 57),Z4027,(R Z1344 u59 59)⟩⟩,⟨⟨(R u107 Z513 107),(R u96 Z1567 96),Z2846,(R u107 Z513 107)⟩,⟨(R u50 Z854 50),(R u70 Z1941 70),Z3339,(R u50 Z854 50)⟩,⟨(R u71 Z1144 71),(R u42 Z2335 42),Z3776,(R u71 Z1144 71)⟩,⟨(R u96 Z1406 96),(R (R Z2618 u52 52) u59 59),(R (R Z4051 u36 36) u100 100),(R u96 Z1406 96)⟩⟩,⟨⟨Z625,(R (R u96 Z1638 96) u128 128),Z2901,Z625⟩,⟨Z937,(R u71 Z1993 71),Z3446,Z937⟩,⟨(R u96 Z1200 96),(R Z2381 u106 106),Z3829,(R u96 Z1200 96)⟩,⟨(R Z1451 u61 61),Z2730,Z4084,(R Z1451 u61 61)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u96 Z1508 96),Z2794,Z4143⟩,⟨(R u7 Z706 7),(R u107 Z1783 107),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u7 Z706 7)⟩,⟨Z1039,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3603,Z1039⟩,⟨Z1269,(R (R Z2456 u44 44) u64 64),Z3882,Z1269⟩⟩,⟨⟨(R u42 Z431 42),Z1547,Z2824,(R u42 Z431 42)⟩,⟨(R u1 Z800 1),Z1895,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u1 Z800 1)⟩,⟨(R u70 Z1100 70),(R Z2302 u61 61),Z3710,(R u70 Z1100 70)⟩,⟨(R Z1372 u123 123),(R u121 Z2529 121),Z4032,(R Z1372 u123 123)⟩⟩,⟨⟨(R Z550 u44 44),Z1575,Z2853,(R Z550 u44 44)⟩,⟨(R u50 Z863 50),(R u70 Z1950 70),Z3378,(R u50 Z863 50)⟩,⟨(R u71 Z1152 71),(R u42 Z2346 42),Z3784,(R u71 Z1152 71)⟩,⟨(R u124 Z1411 124),(R Z2644 u123 123),Z4061,(R u124 Z1411 124)⟩⟩,⟨⟨(R u6 Z638 6),(R u1 Z1659 1),(R Z2910 u128 128),(R u6 Z638 6)⟩,⟨(R Z947 u67 67),(R u71 Z2003 71),Z3524,(R Z947 u67 67)⟩,⟨Z1216,Z2390,Z3837,Z1216⟩,⟨Z1465,(R Z2750 u125 125),Z4089,Z1465⟩⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1514,(R Z2804 u114 114),Z4154⟩,⟨(R u71 Z721 71),(R (R Z1795 u67 67) u100 100),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z721 71)⟩,⟨(R Z1051 u69 69),(R u107 Z2214 107),Z3644,(R Z1051 u69 69)⟩,⟨(R Z1294 u58 58),(R Z2482 u128 128),Z4015,(R Z1294 u58 58)⟩⟩,⟨⟨Z453,Z1553,Z2835,Z453⟩,⟨(R u65 Z824 65),(R u6 Z1915 6),Z3320,(R u65 Z824 65)⟩,⟨(R u7 Z1113 7),(R (R Z2323 u105 105) u125 125),Z3735,(R u7 Z1113 7)⟩,⟨Z1377,(R u50 Z2547 50),Z4039,Z1377⟩⟩,⟨⟨Z590,Z1586,Z2857,Z590⟩,⟨(R (R Z896 u66 66) u114 114),(R u7 Z1967 7),Z3385,(R (R Z896 u66 66) u114 114)⟩,⟨Z1158,Z2359,Z3801,Z1158⟩,⟨(R u124 Z1417 124),(R u124 Z2682 124),Z4068,(R u124 Z1417 124)⟩⟩,⟨⟨(R u70 Z661 70),(R u65 Z1679 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 Z661 70)⟩,⟨Z998,Z2025,Z3566,Z998⟩,⟨(R u57 Z1231 57),Z2412,Z3854,(R u57 Z1231 57)⟩,⟨(R Z1477 u125 125),(R u50 Z2754 50),(R (R Z4108 u36 36) u100 100),(R Z1477 u125 125)⟩⟩⟩⟩⟩
    exact refute (finish_target 5 217 (init4 good) p1825501 ok1825501)
