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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3277113) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 140200551866543) (lf 23891558436)) (node (node (lf 927837191354318982) (lf 3408241) (lf 927837191354318982) (lf 927837191354318982)) (lf 15906349229) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 119309428007061) (lf 11274616839) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286613) (lf 22817767506) (lf 1085498367919587536)) (node (node (lf 8191210140627843104918) (lf 102265856147496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584825526706189451290) (lf 1135030266232406172) (lf 3260685))) (node (node (node (lf 303109) (lf 3375433) (lf 303109) (lf 303109)) (lf 128104447402149) (lf 104465954111648) (lf 1044962122311188646)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 15906513101) (lf 69826438324327)) (node (node (lf 120409073885339) (lf 16107044871) (lf 120409073885339) (lf 120409073885339)) (lf 11437233557518980268054) (lf 16711884953) (lf 136904768684216)) (node (node (lf 2886000675) (lf 16644472884) (lf 2886000675) (lf 2886000675)) (lf 33539064504365) (lf 14967070927) (lf 3490073))) (node (node (node (lf 684626317392527492) (lf 3490133) (lf 684626317392527492) (lf 684626317392527492)) (lf 10994520702001000833058) (lf 112163408068740) (lf 13355938164705535475786)) (node (node (lf 99516339658901) (lf 1187973) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 14027448523) (lf 140203773485287)) (node (node (lf 6241361941) (lf 12482723857) (lf 6241361941) (lf 6241361941)) (lf 1405154423445192728) (lf 122060556427466) (lf 69826438225983)) (node (node (lf 29140078370853) (lf 131953878499386) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 1585320401457250336) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3457381) (lf 918828892453732484) (lf 918828892453732484)) (lf 3020251173) (lf 58829174317131) (lf 68727060930667)) (node (node (lf 12282224791) (lf 15704342533) (lf 12282224791) (lf 12282224791)) (lf 12282405043) (lf 7583965261) (lf 62129856716849)) (node (node (lf 2080595991) (lf 17046683665) (lf 2080595991) (lf 2080595991)) (lf 136901614280857) (lf 6510321693) (lf 3227907)) (node (node (lf 56628003282983) (lf 139653010145376) (lf 56628003282983) (lf 56628003282983)) (lf 69823216672815) (lf 876643) (lf 3211569)))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1335429) (lf 1335429)) (lf 1384489) (lf 9371806279240076607646) (lf 61029808365607)) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (lf 4228259887) (lf 5436448843) (lf 1135039063399415980)) (node (node (lf 7969822190145161576584) (lf 12214255623) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363446580124630417428) (lf 22817767444) (lf 1085498367650955440)) (node (node (lf 53328528777241) (lf 128654135607336) (lf 53328528777241) (lf 53328528777241)) (lf 103916399648923) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 1613957) (lf 3490121) (lf 1613957) (lf 1613957)) (lf 128105521225897) (lf 5570650179) (lf 132506789404841)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 8707854109071898132676) (lf 69826438291535)) (node (node (lf 120409073868947) (lf 16912449543) (lf 120409073868947) (lf 120409073868947)) (lf 100617327796375) (lf 51133398278219) (lf 68726792364093)) (node (node (lf 11476967587) (lf 119858981978166) (lf 11476967587) (lf 11476967587)) (lf 68723570860061) (lf 140202699612319) (lf 3244315))) (node (node (node (lf 630801) (lf 3440987) (lf 630801) (lf 630801)) (lf 129204361732267) (lf 6912860231) (lf 131407546245323)) (node (node (lf 1237015) (lf 12080021509) (lf 1237015) (lf 1237015)) (lf 16174686381) (lf 13893198023) (lf 140203773485231)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 122060489179290) (lf 1720444884026638398)) (node (node (lf 88253503491431971867082756) (lf 123159932829786) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091061) (lf 123710025113761) (lf 3375401))) (node (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (lf 4094009381) (lf 12175256455500821782594) (lf 7315742765)) (node (node (lf 31337759301641) (lf 2031621) (lf 31337759301641) (lf 31337759301641)) (lf 12550856883) (lf 132506252353743) (lf 13577312605488510795824)) (node (node (lf 6375596055) (lf 100065759117336) (lf 6375596055) (lf 6375596055)) (lf 136901614182553) (lf 8389369885) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 138553901154406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12819325111) (lf 6913024067) (lf 3424565)))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (lf 26940786647049) (lf 12819308721) (lf 1612349146650951718)) (node (node (lf 1450129) (lf 3506547) (lf 1450129) (lf 1450129)) (lf 7449468971) (lf 7315628109) (lf 1957999)) (node (node (lf 50031738724379) (lf 14630469639) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571348) (lf 14966907031) (lf 679987)) (node (node (lf 15100813471) (lf 139649252048936) (lf 15100813471) (lf 15100813471)) (lf 105015911211163) (lf 15101321435) (lf 3326223))) (node (node (node (lf 319495) (lf 3457357) (lf 319495) (lf 319495)) (lf 8560118005452542083208) (lf 13624713411) (lf 131957033582760)) (node (node (lf 3556941843) (lf 3441023) (lf 3556941843) (lf 3556941843)) (lf 62125695688745) (lf 6376005711) (lf 140203907735787)) (node (node (lf 2214830107) (lf 10200743953) (lf 2214830107) (lf 2214830107)) (lf 828762948696850582) (lf 12765570287955625001034) (lf 1711436585126035516)) (node (node (lf 12013854883) (lf 131953610063926) (lf 12013854883) (lf 12013854883)) (lf 11658900734477227884572) (lf 1843297) (lf 3178785))) (node (node (node (lf 1417361) (lf 3375457) (lf 1417361) (lf 1417361)) (lf 102816082649251) (lf 15503777987) (lf 131407411962059)) (node (node (lf 10256632915856606773254) (lf 12482723845) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 3691421747) (lf 16040714439) (lf 9372026984762366017710)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 16711622839) (lf 53332555816989) (lf 17114579134)) (node (node (lf 99517413531813) (lf 16644784218) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 1013431976714764496) (lf 3506473))) (node (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 11611234469) (lf 129206509478091) (lf 68727060930637)) (node (node (lf 10330428896601853558792) (lf 17046683653) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12550824083) (lf 8855446076609906966672) (lf 132507192107217)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 139103053766861) (lf 3514795)) (node (node (lf 127004935774371) (lf 138554169589866) (lf 127004935774371) (lf 127004935774371)) (lf 12819292335) (lf 15504007363) (lf 3359031)))) (node (node (node (node (lf 873787397950718084) (lf 3359043) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920724715757726105608) (lf 855787295642878112) (lf 131407143526599)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (lf 11879702699) (lf 14832738507) (lf 62129856897103)) (node (node (lf 102815008792731) (lf 15435874311) (lf 102815008792731) (lf 102815008792731)) (lf 1499191) (lf 122060287819926) (lf 136904835801273)) (node (node (lf 8264866511433774596240) (lf 123157382692916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 855787295844155546) (lf 17114603743) (lf 3227927))) (node (node (node (lf 1368199) (lf 3375445) (lf 1368199) (lf 1368199)) (lf 32438613270563) (lf 15235375299) (lf 61030211084331)) (node (node (lf 3557007381) (lf 1089543) (lf 3557007381) (lf 3557007381)) (lf 11216124826914660876304) (lf 7449731147) (lf 132507192058063)) (node (node (lf 2214830101) (lf 12080021521) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 122610379350219) (lf 16980345020)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 53332555735073) (lf 3424547))) (node (node (node (lf 1679493) (lf 3514795) (lf 1679493) (lf 1679493)) (lf 837765199746654370) (lf 22012280840) (lf 1062978719843958954)) (node (node (lf 10671562903) (lf 15033171973) (lf 10671562903) (lf 10671562903)) (lf 3959873587) (lf 6510223439) (lf 9372022478413690945710)) (node (node (lf 14832607389) (lf 2031633) (lf 14832607389) (lf 14832607389)) (lf 12416622761) (lf 68725718605901) (lf 3162371)) (node (node (lf 1368103) (lf 128657893703776) (lf 1368103) (lf 1368103)) (lf 34638576148511) (lf 1013431976446263456) (lf 3244331))) (node (node (node (lf 1695879) (lf 3162479) (lf 1695879) (lf 1695879)) (lf 12685025453) (lf 120410416439491) (lf 139104396091627)) (node (node (lf 119307280507017) (lf 1105937) (lf 119307280507017) (lf 119307280507017)) (lf 31339638579221) (lf 679955) (lf 132507057856721)) (node (node (lf 14966579355) (lf 138548666662936) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 1135030266232520908) (lf 3293449)) (node (node (lf 100617059360931) (lf 139654083887216) (lf 100617059360931) (lf 100617059360931)) (lf 17114325151) (lf 1053968771877191842) (lf 3522871))))) (node (node (node (node (node (lf 548899) (lf 3309881) (lf 548899) (lf 548899)) (lf 8486285992611741450374) (lf 140200551866527) (lf 195720318304292)) (node (node (lf 1187857) (lf 3441009) (lf 1187857) (lf 1187857)) (lf 8707709976289488486564) (lf 1053955576194228418) (lf 139104396091597)) (node (node (lf 6789122479188201341064) (lf 11275395112) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 186923151409172) (lf 1085498367919587504)) (node (node (lf 1318945) (lf 119858042454056) (lf 1318945) (lf 1318945)) (lf 11584834533905444192282) (lf 1826911) (lf 3293453))) (node (node (node (lf 1122437) (lf 3408201) (lf 1122437) (lf 1122437)) (lf 128105521160359) (lf 103366442483872) (lf 1071984270166769830)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 12819226795) (lf 14832738501) (lf 61030076833871)) (node (node (lf 102815008776339) (lf 16107233392) (lf 102815008776339) (lf 102815008776339)) (lf 11437260579116744491030) (lf 136904298930329) (lf 136904768684216)) (node (node (lf 6644129827) (lf 138550545711156) (lf 6644129827) (lf 6644129827)) (lf 33539064504349) (lf 17114587355) (lf 3522841))) (node (node (node (lf 756683911430455428) (lf 3539285) (lf 756683911430455428) (lf 756683911430455428)) (lf 10994736874783114616866) (lf 13691822212) (lf 13355938164705535475754)) (node (node (lf 702645114753925252) (lf 10201636888) (lf 702645114753925252) (lf 702645114753925252)) (lf 16174686383) (lf 14027448519) (lf 131407411994831)) (node (node (lf 6241624093) (lf 12483436602) (lf 6241624093) (lf 6241624093)) (lf 1405154423310975000) (lf 122060556427418) (lf 210015244632158)) (node (node (lf 3020234789) (lf 16644522042) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 1585320401323032608) (lf 3211559))) (node (node (node (lf 253969) (lf 3506533) (lf 253969) (lf 253969)) (lf 7315234859) (lf 58829979623499) (lf 62129722712109)) (node (node (lf 6715326495144419672198) (lf 15704563818) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12550840499) (lf 62128917192781) (lf 1657386792662171728)) (node (node (lf 4228112411) (lf 17046839422) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 68725987057741) (lf 3260675)) (node (node (lf 56628540153895) (lf 128658296356966) (lf 56628540153895) (lf 56628540153895)) (lf 69823216672799) (lf 811075) (lf 3309873)))) (node (node (node (node (lf 1597573) (lf 3522875) (lf 1597573) (lf 1597573)) (lf 26940786663461) (lf 12819341497) (lf 1612349146651181126)) (node (node (lf 663569) (lf 3391859) (lf 663569) (lf 663569)) (lf 7449485359) (lf 6241755211) (lf 1080994218401956012)) (node (node (lf 7969822190145161560200) (lf 12214919222) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 14967054535) (lf 1085497268139327664)) (node (node (lf 10625473221738958618640) (lf 131952670539816) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399583387) (lf 69825364451407) (lf 3244303))) (node (node (node (lf 1105927) (lf 3162443) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 6644392003) (lf 136904835915945)) (node (node (lf 801725406134829203) (lf 3359103) (lf 801725406134829203) (lf 801725406134829203)) (lf 16040583343) (lf 1695823) (lf 69826438291503)) (node (node (lf 837756402579759250) (lf 16912539772) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 51133398278171) (lf 208915598770268)) (node (node (lf 12013838499) (lf 123157516910646) (lf 12013838499) (lf 12013838499)) (lf 68723570810925) (lf 17114587343) (lf 3277083))) (node (node (node (lf 368669) (lf 3490139) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 12027736546106338197510) (lf 131407546245291)) (node (node (lf 30238247673875) (lf 12080685108) (lf 30238247673875) (lf 30238247673875)) (lf 16174686377) (lf 14966972619) (lf 140203773452495)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 1810525) (lf 1720444884026638398)) (node (node (lf 95119098552483) (lf 126458467762266) (lf 95119098552483) (lf 95119098552483)) (lf 16980091053) (lf 123709890961617) (lf 3408169))) (node (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (lf 7315234853) (lf 12175328513094859710530) (lf 8389533805)) (node (node (lf 31338296188937) (lf 2031749) (lf 31338296188937) (lf 31338296188937)) (lf 12282388643) (lf 132506252353741) (lf 1657386792661942320)) (node (node (lf 6375858207) (lf 102264782405656) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 123709890977997) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 139653412798566) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12819325103) (lf 6913024035) (lf 3473717)))) (node (node (node (node (lf 1335443) (lf 3277119) (lf 1335443) (lf 1335443)) (lf 31338833158153) (lf 12685090993) (lf 131407277777123)) (node (node (lf 1712273) (lf 3539315) (lf 1712273) (lf 1712273)) (lf 4228243495) (lf 12249124504285802504266) (lf 62129856929895)) (node (node (lf 50031738740763) (lf 14630838362) (lf 50031738740763) (lf 50031738740763)) (lf 828761849185206420) (lf 14899937478) (lf 203416228479026)) (node (node (lf 10805813401) (lf 100067638165556) (lf 10805813401) (lf 10805813401)) (lf 102816351084699) (lf 123710025195727) (lf 3358995))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (lf 8560118009301034123400) (lf 15235326147) (lf 136355080093864)) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (lf 62125695672361) (lf 7449747535) (lf 132507192090831)) (node (node (lf 1946378261) (lf 10201735192) (lf 1946378261) (lf 1946378261)) (lf 855785096552431766) (lf 12765570287955625000986) (lf 139104127525053)) (node (node (lf 15235080355) (lf 16644489270) (lf 15235080355) (lf 15235080355)) (lf 12685107381) (lf 53332690051153) (lf 3211553))) (node (node (node (lf 1679505) (lf 3408225) (lf 1679505) (lf 1679505)) (lf 129204361715875) (lf 15503843527) (lf 1071986469458690250)) (node (node (lf 87421443301523) (lf 12483338298) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 16040845519) (lf 8855513644349823500462)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 101717107875993) (lf 6241869901) (lf 140203706269886)) (node (node (lf 774711505958748292) (lf 138553095848026) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298010295745849426076) (lf 8302034753247350751392) (lf 3522857))) (node (node (node (lf 1695889) (lf 3359083) (lf 1695889) (lf 1695889)) (lf 12684992683) (lf 120410282221763) (lf 68727060930605)) (node (node (lf 10330428900450345598984) (lf 17046741118) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 6863008549520194945170) (lf 1080987069898670224) (lf 132507192107185)) (node (node (lf 14966595743) (lf 128653061865496) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 139103053766813) (lf 3547567)) (node (node (lf 100617059377319) (lf 139653681234026) (lf 100617059377319) (lf 100617059377319)) (lf 12819292319) (lf 15504007331) (lf 3408183)))) (node (node (node (node (lf 1089541) (lf 3391811) (lf 1089541) (lf 1089541)) (lf 10920724719606218145800) (lf 104466222612656) (lf 131407143526567)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 11879702695) (lf 15906480331) (lf 62129856897071)) (node (node (lf 120407194837147) (lf 15436144742) (lf 120407194837147) (lf 120407194837147)) (lf 34638441930791) (lf 14899789974) (lf 16712007896)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 846779546229620890) (lf 15101321375) (lf 3277079))) (node (node (node (lf 1630343) (lf 3391829) (lf 1630343) (lf 1630343)) (lf 58827831877675) (lf 1017924579749298371) (lf 59930565173323)) (node (node (lf 83417800140907063963435012) (lf 1106053) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702701) (lf 6375989319) (lf 132507192058031)) (node (node (lf 4093911069) (lf 12080783412) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 29139809902627) (lf 123157785346106) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 1585320401457348688) (lf 3457315))) (node (node (node (lf 1417373) (lf 3375461) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 180325276237832) (lf 1071985919098699946)) (node (node (lf 12282175639) (lf 15033475168) (lf 12282175639) (lf 12282175639)) (lf 3691405331) (lf 7583965263) (lf 1974385)) (node (node (lf 1302559) (lf 2031761) (lf 1302559) (lf 1302559)) (lf 12416622745) (lf 68725718605853) (lf 3187075)) (node (node (lf 30239321546787) (lf 131956428636256) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705591) (lf 1013430876934635680) (lf 3260715))) (node (node (node (lf 1433759) (lf 3285391) (lf 1433759) (lf 1433759)) (lf 15906250925) (lf 129206509461699) (lf 132507057873101)) (node (node (lf 88520954912905) (lf 1187975) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 6107586627) (lf 132507057856689)) (node (node (lf 12819095703) (lf 139648178307096) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 1008927827197264028) (lf 3178765)) (node (node (lf 127005338427555) (lf 16913465468) (lf 127005338427555) (lf 127005338427555)) (lf 105015911309487) (lf 7315677221) (lf 3178809))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359035) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8486322021408760414342) (lf 140200551833775) (lf 23891640356)) (node (node (lf 139273) (lf 3457393) (lf 139273) (lf 139273)) (lf 3288719403) (lf 1053962173263995074) (lf 139104396091565)) (node (node (lf 7969822190145161576596) (lf 12080021511) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782372) (lf 22817685524) (lf 8892402629997261095088)) (node (node (lf 53328528793629) (lf 123156577386536) (lf 53328528793629) (lf 53328528793629)) (lf 105016045559979) (lf 69825498701915) (lf 3326221))) (node (node (node (lf 1220741) (lf 3424585) (lf 1220741) (lf 1220741)) (lf 97318121808009) (lf 1597507) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 16040452267) (lf 15906480325) (lf 69826438324303)) (node (node (lf 120407194820755) (lf 2031623) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091751) (lf 136354476007576) (lf 136904768684216)) (node (node (lf 87650737709102135901454371) (lf 139650057355316) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723570860085) (lf 14967070879) (lf 3162395))) (node (node (node (lf 237585) (lf 3359067) (lf 237585) (lf 237585)) (lf 10994736881380318609451) (lf 1630279) (lf 13355938164155175485482)) (node (node (lf 810733704834072708) (lf 11274616837) (lf 810733704834072708) (lf 810733704834072708)) (lf 11879686313) (lf 14966989007) (lf 131407411994799)) (node (node (lf 85837127663781805736280084) (lf 14630469649) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12416639157) (lf 999920078253801626) (lf 210015244632126)) (node (node (lf 3557105701) (lf 138550948364346) (lf 3557105701) (lf 3557105701)) (lf 12685058221) (lf 123710025212121) (lf 3227943))) (node (node (node (lf 385041) (lf 3539301) (lf 385041) (lf 385041)) (lf 4094042157) (lf 58829979639883) (lf 8389501035)) (node (node (lf 1253401) (lf 16107044869) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 7584096337) (lf 1657386792662171696)) (node (node (lf 6375596059) (lf 92369177608216) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 68725987057693) (lf 3293443)) (node (node (lf 56628540137507) (lf 131956831289446) (lf 56628540137507) (lf 56628540137507)) (lf 11732412989545260630046) (lf 811043) (lf 3375413)))) (node (node (node (node (lf 1204359) (lf 3178813) (lf 1204359) (lf 1204359)) (lf 31338833174537) (lf 12819341489) (lf 1612349146651181094)) (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (lf 3154468903) (lf 7315497035) (lf 1135037413930401964)) (node (node (lf 1269787) (lf 12482723847) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 14967054487) (lf 811091)) (node (node (lf 10625756950164884652048) (lf 16644374568) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 105015911276715) (lf 69825364451359) (lf 3260687))) (node (node (node (lf 73735) (lf 3244363) (lf 73735) (lf 73735)) (lf 8560118009301034123428) (lf 11880144581317376917571) (lf 136905372803241)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 5436465227) (lf 110620845065368920025317422)) (node (node (lf 981871590655615122) (lf 17046683655) (lf 981871590655615122) (lf 981871590655615122)) (lf 855785096552530086) (lf 52232909905995) (lf 208915598770236)) (node (node (lf 15235063971) (lf 126456051843126) (lf 15235063971) (lf 15235063971)) (lf 68723570810909) (lf 17114587295) (lf 3440925))) (node (node (node (lf 9887797121271134814212) (lf 3277151) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 129204227498147) (lf 13893165251) (lf 130307900334251)) (node (node (lf 30238650343447) (lf 12214255621) (lf 30238650343447) (lf 30238650343447)) (lf 8855234388183685070992) (lf 16040714443) (lf 140203773452463)) (node (node (lf 14832345243) (lf 15435874321) (lf 14832345243) (lf 14832345243)) (lf 12416639145) (lf 6510321755) (lf 17114710238)) (node (node (lf 99517145063587) (lf 128657491050586) (lf 99517145063587) (lf 99517145063587)) (lf 16980091037) (lf 123709890896033) (lf 3424553))) (node (node (node (lf 9961593105864873607174) (lf 3457383) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315365933) (lf 12175328519692063703115) (lf 7584194637)) (node (node (lf 10330320810210796666888) (lf 16912449541) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12282388627) (lf 1008921229322190992) (lf 1657386792527724592)) (node (node (lf 10805829787) (lf 119856968712216) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 139103322218715) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 131957099724906) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 12819325087) (lf 7181459523) (lf 3506485)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (lf 10920724719606218145828) (lf 12685090977) (lf 128108608643271)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 7449468967) (lf 14027432139) (lf 69826572574827)) (node (node (lf 50031738707987) (lf 15033171975) (lf 50031738707987) (lf 50031738707987)) (lf 846776247694688404) (lf 14899937430) (lf 1859763)) (node (node (lf 15100813469) (lf 102266661453876) (lf 15100813469) (lf 15100813469)) (lf 855787295844221098) (lf 123710025195679) (lf 3227925))) (node (node (node (lf 1122439) (lf 3244369) (lf 1122439) (lf 1122439)) (lf 8560118009301034107016) (lf 13624729795) (lf 136355549880488)) (node (node (lf 1946361877) (lf 3506559) (lf 1946361877) (lf 1946361877)) (lf 11215841098488869093392) (lf 5302214727) (lf 132507192090799)) (node (node (lf 4093878299) (lf 11274616849) (lf 4093878299) (lf 4093878299)) (lf 855784546461073558) (lf 12765570287955624935450) (lf 16980476124)) (node (node (lf 12013887651) (lf 138550679928886) (lf 12013887651) (lf 12013887651)) (lf 12685107373) (lf 53332690051105) (lf 3277089))) (node (node (node (lf 1286277) (lf 3440993) (lf 1286277) (lf 1286277)) (lf 129205167055019) (lf 1035941177349128326) (lf 1071986469458690218)) (node (node (lf 10268893331) (lf 14630469637) (lf 10268893331) (lf 10268893331)) (lf 3557187619) (lf 8781650092566125297862) (lf 9372026984762365821102)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 136901614297257) (lf 8389369947) (lf 140203706269886)) (node (node (lf 810740302977712260) (lf 139652607492186) (lf 810740302977712260) (lf 810740302977712260)) (lf 1564735) (lf 1013431976714764448) (lf 3162411))) (node (node (node (lf 1302663) (lf 3391851) (lf 1302663) (lf 1302663)) (lf 15906218155) (lf 129206375243971) (lf 8389501005)) (node (node (lf 10330428900450345582600) (lf 139271) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1482805) (lf 745555) (lf 132507192074449)) (node (node (lf 10671579287) (lf 131951596797976) (lf 10671579287) (lf 10671579287)) (lf 34638576115755) (lf 139103322218701) (lf 3383707)) (node (node (lf 127005338443943) (lf 16644964464) (lf 127005338443943) (lf 127005338443943)) (lf 17114325175) (lf 15772442819) (lf 3424567)))) (node (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (lf 10920724719606218129416) (lf 104466222612640) (lf 1071984270166999238)) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12819243183) (lf 14027432133) (lf 69826572574799)) (node (node (lf 102814874558611) (lf 15704342535) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579666835947558) (lf 16711950553) (lf 16712007864)) (node (node (lf 2885984291) (lf 128654940913716) (lf 2885984291) (lf 2885984291)) (lf 855786745484361882) (lf 140202833862863) (lf 3408153))) (node (node (node (lf 2751668233) (lf 3424597) (lf 2751668233) (lf 2751668233)) (lf 58827831894059) (lf 112163408068740) (lf 59930565173291)) (node (node (lf 99516071190675) (lf 1187845) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 7449731143) (lf 140203907735759)) (node (node (lf 6241394717) (lf 12214255633) (lf 6241394717) (lf 6241394717)) (lf 31339772715033) (lf 121510733373595) (lf 139104060407996)) (node (node (lf 2751766563) (lf 126456320278586) (lf 2751766563) (lf 2751766563)) (lf 103916399665309) (lf 1585320401457348640) (lf 3522851))) (node (node (node (lf 1679517) (lf 3391845) (lf 1679517) (lf 1679517)) (lf 1417261) (lf 22012362760) (lf 1941613)) (node (node (lf 10671546515) (lf 15435874309) (lf 10671546515) (lf 10671546515)) (lf 3959840803) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 4228128799) (lf 16912449553) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 6510321741) (lf 3195139)) (node (node (lf 56627600613411) (lf 16644833376) (lf 56627600613411) (lf 56627600613411)) (lf 69823216705583) (lf 1859683) (lf 3309867))) (node (node (node (lf 1695903) (lf 3309935) (lf 1695903) (lf 1695903)) (lf 12684992677) (lf 129207314800843) (lf 132507057873069)) (node (node (lf 119307817394325) (lf 10200743943) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 6107586579) (lf 132507057660081)) (node (node (lf 14966579351) (lf 98967321215016) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 1135030266232520860) (lf 3195149)) (node (node (lf 127005875298467) (lf 17047683198) (lf 127005875298467) (lf 127005875298467)) (lf 105015911309471) (lf 23891640418) (lf 3211577))))) (node (node (node (node (node (lf 1204357) (lf 3391803) (lf 1204357) (lf 1204357)) (lf 8486322024707295297670) (lf 140200551833759) (lf 1892455)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (lf 3288719399) (lf 1679437) (lf 1135039063399416012)) (node (node (lf 7969822186296669536392) (lf 12080701492) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782356) (lf 186923151409172) (lf 1085498367919390896)) (node (node (lf 53328528793625) (lf 126455112319016) (lf 53328528793625) (lf 53328528793625)) (lf 103916399648939) (lf 69825498701903) (lf 3162383))) (node (node (node (lf 1351813) (lf 3457353) (lf 1351813) (lf 1351813)) (lf 128104984289445) (lf 5033746499) (lf 136905372803303)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 15906611405) (lf 69826438324271)) (node (node (lf 120409073901723) (lf 2031751) (lf 120409073901723) (lf 120409073901723)) (lf 105015642841239) (lf 1794139) (lf 2072701)) (node (node (lf 11208532131) (lf 102266795671606) (lf 11208532131) (lf 11208532131)) (lf 68723570860077) (lf 140202699612367) (lf 3195163))) (node (node (node (lf 368657) (lf 3391835) (lf 368657) (lf 368657)) (lf 102816082665643) (lf 6912794691) (lf 131407546245347)) (node (node (lf 810733705035423876) (lf 11275378728) (lf 810733705035423876) (lf 810733705035423876)) (lf 132503030833321) (lf 16040730831) (lf 140203773485263)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 101717107974313) (lf 120960977551514) (lf 210015244501054)) (node (node (lf 3557138469) (lf 139650460008506) (lf 3557138469) (lf 3557138469)) (lf 12685058205) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 647185) (lf 3359079) (lf 647185) (lf 647185)) (lf 7315267629) (lf 58829979607107) (lf 7315742797)) (node (node (lf 18143619768341) (lf 16107217008) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 101553901350691461298487312) (lf 13577312605488510795824)) (node (node (lf 4228112407) (lf 98966247473176) (lf 4228112407) (lf 4228112407)) (lf 16711622809) (lf 8389369933) (lf 3326211)) (node (node (lf 56628540203047) (lf 16644882534) (lf 56628540203047) (lf 56628540203047)) (lf 11732696719070832476190) (lf 7181492323) (lf 3391797)))) (node (node (node (node (lf 1335431) (lf 3195197) (lf 1335431) (lf 1335431)) (lf 31339370061861) (lf 12819341473) (lf 1612345298024710182)) (node (node (lf 1319057) (lf 3473779) (lf 1319057) (lf 1319057)) (lf 4228243499) (lf 7315529805) (lf 1135039063399170220)) (node (node (lf 32437673631771) (lf 12483354682) (lf 32437673631771) (lf 32437673631771)) (lf 846777897163571364) (lf 14564253847) (lf 811059)) (node (node (lf 10805829785) (lf 138549740404776) (lf 10805829785) (lf 10805829785)) (lf 105015911276699) (lf 12913153249393756454942) (lf 3293455))) (node (node (node (lf 188423) (lf 3342667) (lf 188423) (lf 188423)) (lf 8560081976655523119240) (lf 13356277955) (lf 136355549880550)) (node (node (lf 1677893651) (lf 3408255) (lf 1677893651) (lf 1677893651)) (lf 1450033) (lf 5436465223) (lf 132507192090855)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 855785096552530070) (lf 52232909905947) (lf 208915598639164)) (node (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (lf 11658617006051033448476) (lf 9371954918371161129118) (lf 3522845))) (node (node (node (lf 1286289) (lf 3318163) (lf 1286289) (lf 1286289)) (lf 129205167038635) (lf 127007486173379) (lf 130307900137643)) (node (node (lf 10256524826167014998022) (lf 12214902838) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466419) (lf 14966972615) (lf 9372026984762366017742)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 12416639129) (lf 68725987057755) (lf 17114710206)) (node (node (lf 99517413499043) (lf 131956025983066) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 123709622460577) (lf 3457321))) (node (node (node (lf 1302673) (lf 3506535) (lf 1302673) (lf 1302673)) (lf 11879686315) (lf 120410416455883) (lf 7584194605)) (node (node (lf 10330428900450345598996) (lf 16912523388) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12550824099) (lf 1080978823360118928) (lf 132507192107241)) (node (node (lf 10805829783) (lf 123155503644696) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 123709890977949) (lf 3482023)) (node (node (lf 100616656707747) (lf 16644915306) (lf 100616656707747) (lf 100616656707747)) (lf 17114325179) (lf 15772475619) (lf 3522869)))) (node (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (lf 10920688686960707141640) (lf 12685025441) (lf 131407277777095)) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 13758980293) (lf 69826572574823)) (node (node (lf 10404368998033204142098) (lf 15033491552) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 14497136790) (lf 1851570)) (node (node (lf 15100813465) (lf 119858847760436) (lf 15100813465) (lf 15100813465)) (lf 855787295844221082) (lf 15101321423) (lf 3211543))) (node (node (node (lf 1237127) (lf 3342673) (lf 1237127) (lf 1237127)) (lf 1400875) (lf 15235342531) (lf 1925227)) (node (node (lf 3556974613) (lf 1105925) (lf 3556974613) (lf 3556974613)) (lf 11216124826914795126800) (lf 6375989323) (lf 140203907735783)) (node (node (lf 6241361947) (lf 11275477032) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 12765561280206010400794) (lf 16980476092)) (node (node (lf 15235113123) (lf 139650191573046) (lf 15235113123) (lf 15235113123)) (lf 12685107357) (lf 53332689952801) (lf 3359011))) (node (node (node (lf 1417349) (lf 3490145) (lf 1417349) (lf 1417349)) (lf 129205167022243) (lf 22012362822) (lf 1071986469458493610)) (node (node (lf 100615985504407) (lf 14630821978) (lf 100615985504407) (lf 100615985504407)) (lf 3557187603) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 136901614297241) (lf 6241869853) (lf 140203706269886)) (node (node (lf 810742502000967812) (lf 126458870415456) (lf 810742502000967812) (lf 810742502000967812)) (lf 34638576148527) (lf 1013431976714698912) (lf 3195179))) (node (node (node (lf 1433735) (lf 3457387) (lf 1433735) (lf 1433735)) (lf 11879686309) (lf 129207314784459) (lf 8389500973)) (node (node (lf 88520954929301) (lf 1187847) (lf 88520954929301) (lf 88520954929301)) (lf 31339638579237) (lf 680003) (lf 132507192074417)) (node (node (lf 12819095707) (lf 16644243480) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 139103322218653) (lf 3178761)) (node (node (lf 127005875314855) (lf 138554572243056) (lf 127005875314855) (lf 127005875314855)) (lf 17114325167) (lf 15772442787) (lf 3473719)))) (node (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (lf 97318121824421) (lf 104466222547104) (lf 1071984270166999206)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 14832771277) (lf 69826572574767)) (node (node (lf 120407060603027) (lf 15704580202) (lf 120407060603027) (lf 120407060603027)) (lf 11437260579666835947542) (lf 15101272217) (lf 16711876792)) (node (node (lf 6644080675) (lf 131953475846196) (lf 6644080675) (lf 6644080675)) (lf 1548349) (lf 140202833862815) (lf 3424537))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 58827831861283) (lf 13222035588) (lf 61030076801099)) (node (node (lf 99516339626131) (lf 1089553) (lf 99516339626131) (lf 99516339626131)) (lf 11879702697) (lf 7449862223) (lf 140203907735727)) (node (node (lf 4093878293) (lf 12215001142) (lf 4093878293) (lf 4093878293)) (lf 31339638497305) (lf 122610245001371) (lf 2089087)) (node (node (lf 3557072931) (lf 128655343566906) (lf 3557072931) (lf 3557072931)) (lf 139100906021045) (lf 12986944728738600452128) (lf 3178789))) (node (node (node (lf 1679533) (lf 3424613) (lf 1679533) (lf 1679533)) (lf 3288703019) (lf 1663051) (lf 7584194667)) (node (node (lf 12282159251) (lf 15436128358) (lf 12282159251) (lf 12282159251)) (lf 3959840787) (lf 6510223437) (lf 62129856946225)) (node (node (lf 6375612447) (lf 16912621692) (lf 6375612447) (lf 6375612447)) (lf 136901614280873) (lf 8389402717) (lf 3219847)) (node (node (lf 30239724216359) (lf 138553498501216) (lf 30239724216359) (lf 30239724216359)) (lf 69823216705567) (lf 843875) (lf 3178801))) (node (node (node (lf 1695919) (lf 3375473) (lf 1695919) (lf 1695919)) (lf 15906218149) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 119307280490633) (lf 10201653272) (lf 119307280490633) (lf 119307280490633)) (lf 33538930286629) (lf 6241804309) (lf 132506789224625)) (node (node (lf 14966841503) (lf 100066832859176) (lf 14966841503) (lf 14966841503)) (lf 11584834534455803985946) (lf 1135028616763637916) (lf 3244301)) (node (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866551) (lf 195720318304292) (lf 3227961))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2806095800700c1 0x145a501c1f70c41 0x1db44514a0581b6 0x1b2504c72b140f) (w 0x226c3c44a0b8f12 0x2836002806d0eba 0x10ea507c1e503ce 0xf6c3a24a1188f2)) (q (w 0x280e38a8a029427 0x285617183b3072d 0x285e340867f00c1 0x1dea50cc8ad0fe1) (w 0x286e02687591132 0x287e05c8a1d800a 0x28862fa85f70031 0x288e2fa847f0cb1))) (q (q (w 0x2c43acc7590009 0x1a4c3064a258eb6 0x1df63af877c944f 0x1e263c48a29809a) (w 0x196c140849b00c1 0xbc400c4a2b8caa 0xf0c50b4a2d85de 0x28c62b88060945f)) (q (w 0x286e00281c71435 0x1c5a519c7751071 0x78c18e4a358bde 0x28e63b78860946f) (w 0x4a42a14a3b8bfa 0x28fe0568502947b 0x1fdc520c88710d9 0x25bc05b89989487)))) (q (q (q (w 0x291e35e874c948b 0x292620184010101 0x151a525c49b0e69 0x1a4c4eb4a4d8936) (w 0x29462f98018949f 0x21ca529c2ab0101 0x19943204a55915a 0x1abc32d4a578bc2)) (q (w 0x178432f864294b3 0x297612b865a94b7 0x12529c4d114a5 0x1d7e3af875d0bc6) (w 0x1c4a525c4991495 0x177c2ff4a5f89ea 0x298e456886694c3 0xc243078a658fca))) (q (q (w 0x299e168833903c6 0x29a616983a50609 0x1cda3edc87b0fb5 0x189c38d4a6b8792) (w 0xb841a5833094db 0x29c61e4842294df 0x1c72539c6b70e11 0x225c4584a7586ba)) (q (w 0x29e6386860094ef 0x1dc44144a7b8a0a 0x29f61a8871e9053 0x29fe010801f0611) (w 0xdec402c7751009 0x2a0e1a8871c9503 0x623e2c8950f89 0x6c542c2ed05d6))))) (q (q (q (q (w 0x177c30048b7916e 0x2a26224860a950f 0x22aa545c5a30a35 0x28e43f54a8d915a) (w 0xc24548c601151f 0x2a561af87209527 0x11743a28a8d1041 0x20ea54bc4e50d2e)) (q (w 0x2a6e4118a999142 0x1fb254ec3650e39 0x2a864208a9f90b2 0x221c41f4aa38612) (w 0x2a9e2828aa590c2 0x1dc44204aa98c02 0xcc2555c5050ee3 0x182556c2e1068e))) (q (q (w 0x1afc0404aaf8796 0xb2c1194ab18b5a 0x1dcc3f74ab386ca 0x2ad623f85488fdf) (w 0x145255bc2cb0845 0xd141974ab98b32 0x160c28a4abb85c2 0x2ae628e8ab8957b)) (q (w 0x183455fc76b10d1 0xfbc50a4ac190ba 0x2b161af871c9587 0x1f2410c4ac78c56) (w 0x1c823e4c7f10eea 0x1f2c10c4ac986ca 0x30a565c7e70ed6 0x2b361878313078e)))) (q (q (q (w 0x227a567c51d0e35 0x1adc3a74ad19142 0x2b563158a9c95a7 0x152256bc55f0a11) (w 0x1f3a56cc5a108fa 0xd2c19747cf8ede 0x21fc3724adb85c2 0xcba56ec8ab0eea)) (q (w 0xb2c2104adf85d2 0xf241a2841c95c3 0xba41dc839695c7 0x1e9e44d87a695cb) (w 0x1ce2573c2e3072d 0x2bae2a58ae9873e 0x2bb63a384bf0e89 0x1d123d2c8990f49))) (q (q (w 0x21643d04aef94ee 0x2bc634280608f43 0x208c579c8a110b9 0x2bde2c8851495eb) (w 0x1c7a3f3c8a10fcd 0x20341d84af986ba 0x203625987428763 0x1d4257dc2a70101)) (q (w 0x2142558c74f1562 0x2ab257ec743151a 0x1b2c3a64aad83ee 0x1f2a580c5ab15ff) (w 0x7dc30f4b0395e6 0x2b7e1f48ade960b 0x2c1e2ef86970c19 0x1a5c584c5df0c15)))))) (q (q (q (q (q (w 0x2c3650387e89617 0x2a1a587c68315e1 0x2a3442d4b118042 0x1f3644b87cc9627) (w 0x1f4a58ac6a90e85 0xf2439c47738ee6 0x2c5e094839c8fa7 0x117258cc34b0e41)) (q (w 0x19ac3954b1b89ca 0x16e62dc845c963b 0x214a54bc01d152d 0x1c7a58fc83b1142) (w 0x2bd422e4b21866e 0x2c9638a86549647 0x219c593c8ad1041 0x2cae1d2837c9653))) (q (q (w 0x1da603687690f21 0x1e4617183b3061d 0x2ada596c01f15ad 0xfe40404ab786b2) (w 0x2036258880c965f 0x203a598c66b0e59 0x21ec409480f9136 0x1b41f288138f1a)) (q (w 0x2cce531885a87cb 0x1d3259ac8ad10b5 0x2a3444e4b378d62 0x1d2a59dc72b1673) (w 0x180259ec7751156 0x2cfe41f876f10c2 0x1c7a5a0c3610e39 0x19944704b4386c2)))) (q (q (q (w 0x2d1e0ec8624968b 0x209a5a4c6b90c39 0x7bc1984827910e 0x2d36165841a9697) (w 0x2bc60a984a715e1 0x1d425a7c3c90621 0x1afc3aa4b5187ea 0x14b4389475587ee)) (q (w 0x1dd443988890c82 0x133426087088a5b 0x28c62b98a3090e7 0x2d4e0b7817b083d) (w 0x146c05285730255 0x3d25aac5490a82 0x28c25abc33f007a 0x2d6639a87370796))) (q (q (w 0x1845adc3cd0e71 0x2d6434286831462 0xdc01d851a96bb 0x252c28e85d896bf) (w 0x1c225b0c08f0126 0x1aec1004b638d76 0x5c228861d0c42 0x1ae4070808096cb)) (q (w 0x2d9430e851b0d76 0x15dc3464b6588a2 0x2d225b3c4a700c2 0xfe45294b4988a6) (w 0x12025b4c74d0ea2 0x15dc2ea4b6b9496 0xd341964b6d832a 0x1aec0fd861e96df))))) (q (q (q (q (w 0x2abe1e68aae96e3 0x38a5b9c1f70465 0x22ac5094b75814e 0x2dde397889d0eea) (w 0x17844f386af13dd 0x125c2204b798bbe 0x226441544418862 0x71419f83089057)) (q (w 0x2a3c2ff4b7b816e 0x119c2318a1c96fb 0x14cc2988111022a 0x21f25bfc23b047e) (w 0x1b4356878f109e 0x2e0e55285009703 0x282442f4b858bfa 0xc1a5c4c5fd170f))) (q (q (w 0x1c2c4ab4b8b816e 0x2e3e332872a971b 0x17f23acc75b0eb1 0x15044a3475b954e) (w 0x2e4e05b85029723 0x2e425cac3ef083d 0x1325c8c5830b0a 0x197c2fe477b8ef6)) (q (w 0x24c0488a72972f 0x2e661fa874e94e7 0x254c5cdc5e10bf9 0x2cc1834b9d90ba) (w 0x1c2c316895a8167 0x24c0488b9d0cba 0x190c2468468973b 0x21742fe46458c8a)))) (q (q (q (w 0x17845ce89570cbe 0x1e240364b9d92a6 0x1d7644d875c8f13 0x1fd25cfc5e1172d) (w 0x2872577c31d15de 0x22f404180af016a 0x19943964ba191ee 0x197432f8b8c9747)) (q (w 0x2e825c6c0930122 0x152c284850109ee 0x1994333895f0e6a 0x148449985fd0cba) (w 0x217441d89530bc2 0x2e7449b81bd0386 0x13dc27c8a1c973b 0x256a5d3c561174b))) (q (q (w 0xf2418a4b9d973a 0x2eae2af872a9753 0x108a5d6c6650e61 0x1a843064baf868a) (w 0x107c1dc89429763 0x1bb25d9c3d507b6 0x13943714bb589ca 0xd2c170830e976f)) (q (w 0x281e503885e9773 0x18ac4ab8a27129d 0x8ac11a81d90c5a 0x1b925ddc091011a) (w 0x1a4c3068bbd8416 0x253c33289370bc2 0xfd40f1893e977f 0x1c1c34886d90c1a))))))) (q (q (q (q (q (q (w 0x1c44a78bbf12ae 0x1784049809100e6 0x1dac440886912a6 0x1b925dfc937173a) (w 0xb6418e820f841e 0xfd43a289629783 0xf545de8bc1127e 0x148c58d894a977b)) (q (w 0x2c6e109833d1266 0x2ed45e0c51d1295 0xb6458d831d0416 0x1a544b183f5127e) (w 0x2efc3138957177a 0xf544af868d0cca 0x14421184210792 0x1fcc048808f00a6))) (q (q (w 0x250c45788811046 0x24dc0e2893b0f22 0x1dac434895b1776 0x254c0dc85e1173a) (w 0x24ea58dc95b0e3a 0xd941ae8937038a 0x222258dc95b1636 0x13d452f85051466)) (q (w 0x2eee5038ba29467 0x228c3b6885f0bfd 0x2efe350860a977b 0x17fa5e1c6d90e11) (w 0x22ac3ba8bc590b6 0x2f262fc8716978f 0x17fa5e5c4830a91 0x2f1c3a14bcd8bc2)))) (q (q (q (w 0x15b439c4bcf8d2a 0x2f4e552850897a3 0x256a5eac1fd0c49 0xcc25ebc9330a42) (w 0xd4449f4bd986aa 0x2f761ea874697b7 0x2f3e2f0865f179d 0x1c5a5efc6950e85)) (q (w 0x19e43834be1835a 0x2f8e04980910d62 0x12025f2c40b0e3d 0x195c32a85390872) (w 0x1c5a5f3c07300a6 0x9640da8be9836e 0x1cdc39a8be7070a 0x1c4028874f0e9a))) (q (q (w 0x2f9e0e28308870b 0x2a1a5f5c35d1275 0xe7c3974bed838a 0x23042f88a5097df) (w 0x78c49b4a5191f6 0x4c00a85f897e3 0x1dd4444871297e7 0x18325fbc2d117eb)) (q (w 0x15fa5fcc5df03ca 0x14c02785810b22 0x2fee06d81088aff 0x18fc348865312a5) (w 0x1c4c3a1845f0bba 0x211444488ab0a62 0x2dc5e9860497fb 0xd9c49d8933038a))))) (q (q (q (q (w 0x1dc42804bff86ba 0x1f943ba8bfc9803 0xe7c57c893b060a 0x1c7c19b85fb0e6e) (w 0x2a441824bfd8cba 0x2be449d4c03838a 0xe7c19b8bfd1806 0x24dc5ff865d0e6e)) (q (w 0x13d438f871b0c56 0x2ff4167871697fb 0x2ffc32f89530bde 0x189c3158957126e) (w 0x21aa5fec71b0e3e 0x30164588bff912e 0x22c43fac8970fe9 0x183455f888a980f))) (q (q (w 0x18c255fc1e30e26 0xd5c4994c098db6 0x141c16880b7127e 0x1dbc444883f0e26) (w 0x180442d88610eea 0x1dbe4a785df038a 0x1dbc444c365126d 0x1c7c5fe8af91276)) (q (w 0x16444a384f512b6 0x15fc2c1854b0b8a 0x13942dd45c592c6 0x2ff60f1860c8edf) (w 0x17f2605c0b70611 0x20ec2804c0d8cba 0x30464298c0f8ed6 0x197432985ef129d)))) (q (q (q (w 0x1d0c2fe86910d2e 0x254a609c5010e1a 0x20ec42e8c1317be 0x214c3ba876b1156) (w 0x1d0a41dc76f10a2 0x1db6435876d1162 0x14e42a585831075 0x252c029804f0af6)) (q (w 0x180a2e2c9630b8a 0x18dc5c6871b173a 0x3034383483b8bc2 0x178441d86270db2) (w 0x24c048807300e2 0x1dac42d895b0c6e 0x20ee45588af0eea 0x244435c6270e11))) (q (q (w 0x2443844b9d8126 0x2e744ad4c0d8126 0x1d0c34886a1129e 0x20ee4a989631076) (w 0x19e404980910e15 0x30562908b429827 0x177c49d81c50c01 0x18b439b89370792)) (q (w 0x22ac3ba885b12b6 0x1a44357894f0e86 0x19e404980910e0e 0x17144ab883b1826) (w 0x15fe2bf858312c6 0x15fc2cc85a30af5 0x1fc22bfc053009e 0x71453045c5966a)))))) (q (q (q (q (q (w 0x20ee5f987168eeb 0x18341ea86910e9d 0x2cd63f88867063a 0x14ca609c2e90729) (w 0x17dc52e4c17821a 0x3066315893694bb 0x23406d83570211 0x2b444294c1b811e)) (q (w 0x307e1f48942983b 0x1cac610cb390e85 0x309659c872e9847 0x21fa613c6d70ca5) (w 0x1b8c455887f915a 0x22a43f783049853 0x1caa615c72f038a 0x1c1a3b5c76b113e))) (q (q (w 0xe5a616c9530d62 0x1cba617c6530e2a 0x23c2114c31874a 0xd442104c338122) (w 0x24404783f5186b 0x30ce1ae8c32986f 0x11fc51183930a91 0x30ee32f85fe9873)) (q (w 0x2f2a61ec1b50e2d 0x1caa61fc0150252 0x216442b4c418cc2 0x1d1c603831e90af) (w 0x1c5a603c3db05b2 0x1a443834c4385c2 0x21ec3da818a988b 0x182a623c06d0f1a)))) (q (q (q (w 0x15ea436c88710da 0x1b2624c04f00a6 0x286441c478b8f16 0x23c1ae8a709897) (w 0x197c5e64a718122 0x255c4a98b1b189b 0xc1a627c6b70d82 0x256a54fc841153e)) (q (w 0x31242d88c5196c2 0x28b412c4c498afe 0x2fc65f8860c98a7 0x1bac442c8871109) (w 0xf541964c559166 0x78c01e821898af 0x316e0f8861e98b3 0x199438286af12a5))) (q (q (w 0x317604980910cba 0x1c4c3a18a771119 0x2eca53bc5df0d2e 0x254a5d9c091011e) (w 0x2e7433c894f0d42 0x24c04886910e0e 0x2ecc5ed842098bf 0x2ece048808f07aa)) (q (w 0x254a5edc62d17e1 0x1a4435087070cf2 0x1c5a5f8c0930122 0x5400b843705e6) (w 0x1adc3a64c6188aa 0x31961ea874498c7 0x17f2633c4e508ad 0x31ae2ef8c698cd6))))) (q (q (q (q (w 0x1b52636c6c10e99 0xca419386250ea2 0xc9e03880730e2e 0xbac5aa847f0031) (w 0x31be28d80df05d2 0x13c17482ed0255 0x23ec5424c7180de 0x2a40954a859182)) (q (w 0x31d6037804f18e7 0x31de1ea857f0ea1 0x4a40db8a2104b5 0x250c1dc8397072a) (w 0xf5463b896307b6 0x1c402888c111f6 0x254a63bc7151892 0x1a5c34a894f0bde))) (q (q (w 0x31ee33586e298f3 0x2f2e00a80a51795 0x186630a86191819 0x1abc32a81b504b1) (w 0x31d42a484830cf2 0x114430c8717145a 0x230447d807300a6 0x31242bf807100a2)) (q (w 0x11fc0da8c528c33 0x303638b86530caa 0x16f23fcc8170ff1 0x225c4124c538276) (w 0x13c0298580904b 0x31f42d88b6098fb 0xc7a5b0c95b0afe 0x7145334c7d9642)))) (q (q (q (w 0x1c5c2ee85ef129e 0x2dd449b80b71796 0xd9c1b2893301c6 0x14c538871f1276) (w 0x24fc03788fb00e6 0x31fe21a854894cf 0x1452436c86d1165 0x2d84289844514ce)) (q (w 0x299e2bf8c4912b6 0x2a166388c7f1509 0x299a3cfc8970f3d 0x115a533c95b14fa) (w 0x258c50988ab164e 0x120c22286910d82 0x1cc21a845500a6 0x22ae4ab84e511f6))) (q (q (w 0x1ccc6368409083d 0x18644a188ab181a 0x10d42418455145a 0x230447d807300a6) (w 0x23c038806f00a2 0x24fc2b6894b0122 0x31245b08717150a 0x23c20f48ab8afe)) (q (w 0x31d41c783890122 0x15fc38b88ab0a92 0x2bd42fe48ab9892 0x254c272865f08ae) (w 0x115430c85ef12ae 0x111445585dd086e 0x15b44a588fb00e6 0xc4230ccc4916c2)))))))) (q (q (q (q (q (q (q (w 0x2dc49d834b077e 0x2184443883f0a12 0x22ae5aa8b1b0c02 0x2f2c24180e30186) (w 0x230447d807300a6 0x1484499806f009e 0x28b628d87150bba 0x24ec18f8337169d)) (q (w 0x142428080b70e22 0x22b444387f1107e 0x2d823f8c85b10c2 0x312c2844a859752) (w 0x2dc19d831f15eb 0x6e4542893b05a2 0x24fc63b87f10c02 0x152c51080df013e))) (q (q (w 0x148449988c111f6 0x1c542ee80c914ce 0x2d844ad86190a36 0x10e445547f18afe) (w 0x2f2c51680e30186 0x152c2ee87150fe2 0x230447d807300a6 0x24cc5b0806f009e)) (q (w 0x186428d8a670a42 0x1fc62bf895b1892 0x179c58d8bd30c01 0x230463789530a96) (w 0x2dd4170893b016e 0x15fc30c851b00de 0x24cc3f8871711f6 0x2d844ad8a670a42)))) (q (q (q (w 0x189c19348ab9892 0x31bc455894f0c42 0x1fc438b8b750652 0x299c29086190a36) (w 0x230447d895b16c2 0xc9e624857f00de 0x1c5a194c89710bd 0x2a942fe461985d2)) (q (w 0x1b8c3b588808fe3 0x217e504883c8ed7 0x225c41e48ab8a02 0x22ae33588aa907b) (w 0x115c504ca9b0a01 0x28b6521831c9443 0x1402521c3ff0669 0xb4c1824a67967e))) (q (q (w 0x21e644c8878950b 0x182c593cb330bf9 0x2cfe54783049667 0x1e1a51dca3b111d) (w 0x2c0c10c47879132 0x177c2f089e29607 0x5ec630851a96ab 0x5ec28d4b61880e)) (q (w 0x71459f87749797 0x25a40ec8b3497a7 0x25940208355045e 0x2dc0dc88ff1186) (w 0x221c3f58307060a 0x17f442d8861115a 0x1ac45aa839f1806 0xcdc379865d0d6e))))) (q (q (q (q (w 0x2cd639a86ef0e3a 0x101c606c5ad0ea1 0x243c4d380811893 0x2045248c0c9897) (w 0xe4521890a98c3 0x312e6258c61006e 0xc9c637c3b90e71 0x24dc62c893e98e3)) (q (w 0x2a1449d835f0696 0x228444387cb0fd6 0x24cc301885d10c2 0x1c6c19b85211636) (w 0x1adc377894f0e3a 0x217632e89530bc2 0x30dc5e98339127d 0x24dc538893b05a6))) (q (q (w 0x2e74384894f0c5a 0xe7c638894310ba 0x2f8c39a87390cba 0x21760488093064e) (w 0x1cd4430c49f0e0d 0x20445d8b0f00c2 0xfdc1e583cd081a 0x28ee51d8a5e97c7)) (q (w 0x316616982d1134d 0x1d3c2d585ad17c5 0x14025f1c85d0e9a 0x153405b8c71953e) (w 0x272c4eb897109ea 0x2cd635b839f166a 0xb3c16982d11895 0x31de3168a9c9897)))) (q (q (q (w 0x150c0bb814b1401 0x147459a85a30ea2 0x1c7438d83370a42 0x1cd414086830dde) (w 0x2f8c35e86bf1896 0xce46014a0190ba 0x246c48589030bbe 0x1d445a883f90102)) (q (w 0x1afc62586b7073e 0x299a59ac85d0d7a 0x179c27a8c7f838a 0x246c4898903123e) (w 0x2cd42d68c818102 0x1af435886b710ba 0x152c63b8be30d7e 0x10d42414b359402))) (q (q (w 0x5ec2a4851b1907 0x1d445af808102ee 0x280459a85a30ae2 0x1afc35e86b110ba) (w 0x13d42804a0197c6 0x16b41fb8c80966b 0x1d343a785a30b56 0x29b438d862d0dde)) (q (w 0x19e439c854b10ba 0x244a640ca010e6e 0x321e0408c859476 0x16b42d58b551896) (w 0x322e1fb874e9913 0xfe46434c8d8d7e 0x32243a88a471896 0x802643cb55191a)))))) (q (q (q (q (q (w 0x17cc01c82a7064a 0x142c38e861d0c46 0x1adc63186270e9e 0x19e432e885d190e) (w 0xc966408a010e6e 0x291a640cb551909 0x31dc1924c858b56 0x312c6408c60864b)) (q (w 0x1afc200874e990f 0x21741928c871913 0x21644484325990a 0x1404420c84114be) (w 0x31844898a5f89ea 0x152c5008c891896 0xc9432e87350e6e 0xc965aa8c8510ba))) (q (q (w 0x19e43588be30e6d 0x2bee01c8afa9403 0x1d3c2d6850b0c46 0x1adc6318a6d0c4e) (w 0xc925f1cc8510ba 0x202192cbe31402 0x2d7c52486bf16c2 0xc942d187510e9a)) (q (w 0x2f8c642885d05ea 0x146c2b88c82864b 0x5dc0bd85430a92 0x2cdc5af86bf0102) (w 0x21742d187510e9a 0x21745974a01990a 0x1c4a524c3f7190a 0x13d45c2488b9116)))) (q (q (q (w 0x21745248ab0965f 0x18b45624a49990a 0xc541678c809563 0x55c45d800f03a6) (w 0x197433c8685161e 0x2ac41e487390e6e 0x280452488bb120e 0xc9642e8be3064a)) (q (w 0x13b242ec5df1709 0x19843714a018942 0x182524c4e50d26 0x284a5afc5750aee) (w 0x314c3974b619852 0x2e1645188550aca 0xa040a58a4b00c1 0x1a2a5f1c5430a82))) (q (q (w 0xcd2614c05d00b6 0xf6c1be4c4b83fa 0x7dc1964c5385b2 0x318e10585fe98c3) (w 0x1a2240ec8991039 0x28aa343c68700be 0x1a261ce83950296 0x32060ec80c90665)) (q (w 0x320e3968ad11101 0x177c3064c878dca 0x219e43f8866991f 0x21fe0c881270301) (w 0x32460b681470331 0xe52649c5830a25 0x204c1f34c9584ae 0xf9e34c869b00da))))) (q (q (q (q (w 0x1caa409cb390e59 0x6bc1ca4c978a9e 0xee439b4c998362 0xa24143831c9937) (w 0x2c965928394993b 0xad4026877d0fc1 0x327e2a78c408efb 0x1d0a3aec75d0009)) (q (w 0x65420f4c939926 0x328e2ee87169943 0x1c7a641cc830dc5 0x329e1b28ca58a42) (w 0x1c22654c51d0e3d 0x1c2a655c7030942 0x198439645cf8b9e 0x228444f8b30995b))) (q (q (w 0x32be38685fc913f 0x1e0e026884f0f05 0xc1a658c66b1769 0x16243a34cb38282) (w 0xc7265bc3e3196b 0x1cba65cc297052a 0x32f62b28cbb875a 0x96a65fc5990ea1)) (q (w 0x1e1c0364cc184ea 0x330e22984d48f0f 0x1cda662c24f0729 0x19f40304cc7942e) (w 0x2bc439c4cc98cf6 0x13ac2eb4af18e6e 0x33360a3841c9997 0x1fa243ac8a110e9)))) (q (q (q (w 0x134428d47e9912e 0x21de4438876999f 0x11f42f786c30ca5 0x1c0c263870a99a3) (w 0x134c2628708898f 0x33560c9842299a7 0x335e1dc8af10845 0x189266cc6790e6d)) (q (w 0xee45e84cdb88a6 0x337e23e854099bb 0x1102670c2e918c1 0x23c64844418052) (w 0x75601381d49923 0x75a0e9c02703a5 0xa422141d7804e 0x10f6014843c8887))) (q (q (w 0x81a101c0390405 0xe410242078072 0x31e01280c6840b 0x38a100c0390401) (w 0xec52940e3806e 0x666047819894a7 0xb32020c0350081 0x9406242cd8122)) (q (w 0x30e01280c2818b 0x13c2277c09309dd 0x24c27644f18126 0x10e01a804289db) (w 0x1152014c029087d 0x24c279443f8076 0x13ce01b8b7488ab 0x28025bac5211835))))))) (q (q (q (q (q (q (w 0xd743c84a018126 0x2ee00f80ba9837 0xfa273c08b09cd 0xcc225401d803a) (w 0x7b601881ec807f 0x7aa0f4c03103d1 0xbc06841eb8062 0x72601081c881a3)) (q (w 0x63215ac0890569 0x21c0c5418d810e 0xae604482b88317 0xada225c5ef14b1) (w 0xbc06742b78112 0x29662f98b70819f 0x2da25b8c2eb1895 0x2a441d4b698076))) (q (q (w 0x20ee0478af08153 0x2d92507c031141d 0x177c5994af18022 0xf9e34b83e69667) (w 0x125b2c5e11475 0x1d8c00247618ec2 0x1d963b280048ec7 0x132002c7670009)) (q (w 0x1dfc02647678f02 0x1363c2804c8eff 0x1b23c0c78d00d9 0x1e4c04e406d8f1e) (w 0x1e163d68144813b 0x6920a2c7af0289 0x1ef40d2478d8f6e 0x1e4e3dc81a48f1f)))) (q (q (q (w 0x10b20d2c7bb0349 0x206c21647ad9032 0x124e4188492885b 0x1c4a3d7c88f0e25) (w 0x224438947b7911a 0x1c4e44987128f73 0x124a0d2c8870349 0x21644254493910e)) (q (w 0x1e8e40b87a28f77 0x5123dec8171015 0x205c3c74145902e 0x202e45688448f1f) (w 0x1e3204ec8ad0139 0x22b43d6478d915a 0x201e45088068f5b 0x10b240bc8a1108d))) (q (q (w 0x2284445442d9142 0x1e4e44b87929033 0x1f523dbc8970f6d 0x226c3eb47d59132) (w 0x1e5644a87948faf 0x1f023ccc8950f31 0x22543ff47c1912a 0x1d8644a87608fff)) (q (w 0x1d9a3b1c87b0ec5 0x21ec3c0476790f6 0x1de642787788f03 0x1b23b2c84f0ec9) (w 0x2054002406d909e 0x13640a804c800b 0x6201bc0370031 0xac00c407980f2))))) (q (q (q (q (w 0xd601a80188057 0x6201cc0390031 0x1d400c403b8076 0x1de03b801880eb) (w 0x6240ac8f90031 0x244c00c481b91f6 0x211648780189063 0x62423c9030031)) (q (w 0x23fc00c484b9236 0x21664838018909f 0x6243dc91f0031 0x249c00c4887925e) (w 0x223648b80189117 0x62447c92b0031 0x248c00c48919216 0x3600680808033))) (q (q (w 0x202007c00f0101 0x22ec04040118022 0x214016801c8103 0x1060118040803b) (w 0xaa021c0230085 0x8c01a402b9172 0x205645f8814806b 0x20240dc8c11035)) (q (w 0xfa457240819182 0x20c646b88309127 0x211a422c8d31089 0x237c4254847918e) (w 0x213e461884e9097 0x21ea42cc8cb10b1 0x23cc443487b91c6 0x222e475888a910f)))) (q (q (q (w 0x223a446c8db1119 0x233c448488f91de 0x6647380189123 0x2bc244ac3270e69) (w 0x70c53048978be2 0x26ec2a789b89133 0x194c13a865a9137 0x22b623f843a9143)) (q (w 0x74a44dc89b0e55 0x22ee189831104fa 0x1a3a477c1c514d1 0x189247cc6531142) (w 0xc5a47dc03b0072 0x4aa47fc027004a 0xe4199490380ba 0x1cb2483c2f3006e))) (q (q (w 0x19ac477890b961a 0x9bc32a490f874a 0x26642a789969227 0xcba48bc72d074a) (w 0x245c395491b81be 0x23bc4c9489b9136 0x270c48789a0922f 0x256c030491f931a)) (q (w 0x6943fb492391d6 0x24ae0468042924f 0xc4418b82e503a5 0x1c5c0d6830e925f) (w 0x293c4ec4ae585ca 0x2bc62f8861c949f 0x1c5a625c5f50e2d 0xc4a671c5f705ca)))))) (q (q (q (q (q (w 0x1d1a672c027004a 0x19944f64ce787b6 0x19942fe4ce98cd6 0x27ca676cb5519d7) (w 0x5e40954cef9736 0x33ce349864099e3 0x339c4d88bdf135d 0x33de33289f299eb)) (q (w 0x153c4e64cef99de 0x179c5d84cf993b2 0x25ac67389689763 0xec01b851699f7) (w 0x196c450825899fb 0x3406664865299ff 0x340e12b8cc90ca9 0x26cc4e18ce713f9))) (q (q (w 0x7ee0fd86249a0b 0x26ba683c1730331 0x33ec4bd4d098cca 0x138c26e878899f7) (w 0x1a2612b86889a17 0x343667e84370a2d 0x343e2d585ad0021 0x34464ee854f13a1)) (q (w 0xc72689c2490cad 0x17945064d1585b2 0x346641e88489a2f 0x4c409c85330a06) (w 0x20343c087b50316 0x13d42a685bb0b7a 0x44c3d8818a8273 0x25c09980b70eb2)))) (q (q (q (w 0x178c2f285330b7a 0x205c42b80978a06 0x22bc45a883d0f6e 0x4e44b64d1b9162) (w 0x347647e893112de 0x345a5f3c0b717cd 0x177c40c4d1f8bc6 0x2afe2ef8abe9a43)) (q (w 0x1dec691c55d0a01 0x2e405883a10eb2 0xc2454285e30bca 0xb4c54c87e71032) (w 0x62c3b387b49a4b 0x34a632e87349a4f 0x34ae6738819115d 0x86a696c2eb0405))) (q (q (w 0x1e643c54d2f83b2 0x1ce41e68a169a63 0xd9c38f4d338e6a 0x34de16988189a6b) (w 0x44006800f1061 0x2abc39b4d39928e 0x21c2e04d3b942e 0x139422d4d3d8116)) (q (w 0x35060c184209a7f 0x45450e4d43855e 0x267c313899a9a8b 0x351e3a18bdf0d42) (w 0x1c7a6a4c351065d 0x189c38e4d4b86ae 0x273c1a889cb1a9b 0x1d0c5ef89a90d42))))) (q (q (q (q (w 0xf743c44d4f99ce 0x130c2764d5187be 0x355645787429aa7 0x1c926abc3db063d) (w 0x1534281472586ce 0x5642bd4d59816e 0x339c54189929ab7 0x1a5c57e876e9abb)) (q (w 0x35860f18bb09abf 0x7061d081c10609 0x16ea6b1c0db065d 0x62c2e14d6589be) (w 0x35a627d88189acf 0x1c1a6b5c0db0a29 0x24643c44d6d8592 0x1a54371494d929a))) (q (q (w 0x13f43b04d6f89ca 0x35ce3138a829ae3 0x140c6bac0b712c9 0x35da6bcc5211aef) (w 0x35de6bc871f06ce 0xf7468bc4b91a2d 0x1d0c08a81130856 0x2fd429985310e8e)) (q (w 0x35dc41c880b151a 0x2404462893505a6 0x260c2c2854d09ea 0x35e606d81049aef) (w 0x14026bbcd771319 0x20f46bdc4f50a9a 0x25d26bfc8b11afb 0xca43004d818ede)))) (q (q (q (w 0x34d26c1c1c51162 0x361e4b68d858a42 0x2734699854b1726 0x20f46c1870d0bc2) (w 0x360e4a388d71162 0x1d626c4c55d1ac9 0x360a6c5c4f709f2 0x25c3db4d839afe)) (q (w 0x274427a854d0b0a 0xb4c6c188e9124a 0x22bc40b88b1107a 0x2e4a04bc8b510ae) (w 0x33ea551c0b71546 0xcdc5518a7d06ce 0xcfc5514cfb8e3e 0x360c6088d1c9b07))) (q (q (w 0x33ee0e28cfb0a42 0x1fbc299836f060d 0x2e4c41c88431016 0x13d4169833f016e) (w 0x153467d4d1d8a9a 0xf7c169836b09ea 0x4e267dc74707ba 0x13d42a68d1d1822)) (q (w 0xf7c67d892512b2 0x142209cc74707ba 0x2dc0e283091542 0x25b42a58c11867e) (w 0x1c7c4e685211a66 0x27444d483511a9e 0x339c09c88d7128e 0xcfc549413985a6))))))))) (q (q (q (q (q (q (q (q (w 0x2a3c1844947838a 0x1c7c19b8a9299f7 0x13fc4a3896d0a42 0x361a4a3c70d038a) (w 0x161416989471822 0x34943ce8b56928f 0x244446a833f016e 0x16d46c381c5128a)) (q (w 0x361a608c9470b0a 0x7144a38c111b06 0x284a4a3c58505a6 0x251c4e84c118d2e) (w 0x25e04b81390b0a 0x23b449482d31a35 0x4e62c2854d09ea 0x25e44a3c3511949))) (q (q (w 0x1d1c6738d1d136a 0x274c4fd85850272 0xb4c0e04097812e 0x15842ae8a288273) (w 0x25e04b8d768383 0x360c652cd8512f5 0x13d44c882d3038a 0x7146924d1b8a9a)) (q (w 0x275468d89fc9a3b 0x14844b74097812e 0x346e19b833f0e3e 0x2dc6a7cd8512dd) (w 0x71468d82d30612 0x252c46d8d329aef 0x152c5c98d4e9b1b 0x1dc42f089d91b1a)))) (q (q (q (w 0x35dc3f287ed17ea 0x284a6a7c98505a6 0x353c4ef4d8d8d2a 0x353e04b89c909ea) (w 0x27726c7c6af0c39 0x140204bc0971a9e 0x36464588d4f907a 0x178c68b4d9389ea)) (q (w 0x20e44058bf50a62 0x14844b380af0a02 0xf744c983510e3e 0x1d1c673874307be) (w 0x24e448288c91afe 0x345e2a684f50b0a 0x36562998d4f1091 0x345c6bf874706ee))) (q (q (w 0x345e2a684f50b0a 0x2fd441785e308d5 0xf741bb84890ed2 0x1d0c2dd81130972) (w 0x14c46ae8d470e8e 0x202c54688530a66 0x345c28188391532 0x13d42c28939120a)) (q (w 0x26844cc89970a9a 0x34ea04bc097134a 0x345e69985710ae6 0x2f8e39c8be30e69) (w 0x2a1269dc3510835 0x7143024d47838a 0x19b427186e29abb 0x366622886249b2f))))) (q (q (q (q (w 0xe26cdc03d08b9 0x107a6cec011001a 0x152c283417382e6 0x1d844c480b11a66) (w 0x362c3db85e30bc2 0x6fc6cb877b0efe 0x24dc49a8b5d1316 0x20f448088c7118a)) (q (w 0x22cc44288b105a6 0xe8c05c83069b3f 0x367c3a14da185a6 0x369668b89889b47) (w 0x368c5ae898b179e 0x262a6d1c8c7126e 0x368c2b08b5d0ede 0x22d442b88c7126e))) (q (q (w 0x19e44c54da38e86 0x97c11d86e51312 0x1ffc1a04da78cba 0xdec08b83db0f52) (w 0x2c405b8da70702 0x1cd40e38a850616 0x12c12e83a11462 0x24dc16985271b46)) (q (w 0x201c45887e9118e 0x1d0c4598885115e 0x8ec69989888fff 0x9741d08a3106f6) (w 0x201c3ff83df1b46 0x24dc1698743115e 0x1a546d247ff918e 0x231c49b8b5d1316)))) (q (q (q (w 0x367a3ffc7ff1b47 0xca43f485ff1b42 0x26242f0865d1162 0x15c455787370d02) (w 0x160c5f18a3104ba 0x367e46389370ffe 0x284c1ea8d3b12fd 0x1cdc13d8d9f0e8a)) (q (w 0x2f8c5188571155e 0x24dc46387ff0b06 0x17dc12686549b3f 0x120c67e8a171b4b) (w 0x4ac2a484c9086a 0x145428980d901aa 0x368c6cf4da78a42 0x1b8c442883e9b3f))) (q (q (w 0x1cdc272865d0a12 0x2d746d18aaf1316 0x1c7c2908965016e 0x152c2b88d9f066e) (w 0x231c3ff858317c6 0x17b43db47ff926e 0xac468545ed89ee 0x1812685c6e50dc6)) (q (w 0x19744588d9f8652 0x1d0c39b8da3838a 0xe7c6a34da98ffe 0x1d0c45887e91b52) (w 0x58418f4d478ffe 0x17fc3868d249b53 0x36b66c288c29b57 0xc1c5188daf816e)))))) (q (q (q (q (q (w 0x1cd41cf83cb064e 0x15cc5ad4db18e6e 0x1ec29081989b67 0x106c13d86fb059a) (w 0x36d66d98733083a 0x342a6dbc1c50ffd 0x285c4f6891d12a2 0x36aa6dcc65d16ba)) (q (w 0x17846dc88b9117e 0x22cc44288af0bfe 0xb4c09c8da114fe 0x1ce419383290ae6) (w 0x2a141cf87370cba 0x14226d5c8b10fd2 0x1c7c29088c3016e 0x28c43b888cf06a2))) (q (q (w 0x36c41e5854b0fda 0x25a26dcc7370e6a 0x230a6ddc36706a2 0x9ec51888cf128e) (w 0x2dc39c8dbb0836 0xb4c5428309073e 0x13e43cd80d09b7b 0x2dc6c180ef0f02)) (q (w 0x36ec0c18909127a 0x9ec20d841f06a2 0x2f8c2a587331462 0x2edc4734dbf9b72) (w 0x233c46f8a830c4e 0x22143d087751b7e 0x36f43f587ed1472 0x2ecc1698db90cba)))) (q (q (q (w 0x1d1450983d507ba 0x16242c38db71b56 0x351e3ff8d470b06 0x15e02b8da712e9) (w 0x1f945468ce71b71 0x1cd41cf8327150a 0x24726d5c2d30e6e 0x34f469288b9142e)) (q (w 0x29fc2ff870d0bc2 0x22d419487e910ae 0x36cc16988b1115e 0x35cc4674d258cba) (w 0x33d26b9cb5d11be 0x28c450b827b1a76 0x1ccc3a383d51b66 0x2a0c6da871e9a77))) (q (q (w 0x35cc69d88cf06a2 0x36f43f58a390eea 0x1d1c1ea8ce70cba 0x34963ff8dab1a4a) (w 0x2a143f58a390c09 0x19746928739073e 0x1fa45424d259b56 0x1ce43a3839f1162)) (q (w 0x349669283271766 0x76c3b084f71b05 0xc7c18e8099019e 0x1e043c5879b1b72) (w 0x22fc1be837b0522 0x2864402801b1172 0x152c19387e51462 0x1cd46d8839f0796))))) (q (q (q (q (w 0x25ca3cdc2d30e6e 0x15c45188a171b4e 0x15c434880570d2a 0x1c345be40579462) (w 0x34ee05b8d830612 0x19746d98b5d00ae 0x34ec4614d738a96 0x19742a58d731b0a)) (q (w 0xdf408685429a77 0xe7c54287e5100a 0xb4c1b58d3b0e72 0x150c63a87169a77) (w 0xc9c62f895718f2 0x161c3a0879b1a76 0x71469285830b12 0x1e6e3ff836b1a8e))) (q (q (w 0xc9c63acdad1461 0x349639b87350796 0x181269dcd8512e5 0x2dd44994d478cba) (w 0x368c3a14b75927e 0x106a6b9c33f1a4a 0x369e3998a3104f6 0x1d141ea8dad17c6)) (q (w 0x7146a3885b151a 0x34946b9858316ea 0x349619f8339066e 0x31d26a3c8530edd) (w 0x31d639b87350796 0x1a546b9cd8512e9 0x36b45ae8a171a76 0x2c42824dab9b66)))) (q (q (q (w 0xcfc6d58c749b63 0x1d1a63ac7ff1a4a 0xc9c5d987351b46 0x2f8a63ac7ff18ea) (w 0x36b45ae8b5900ae 0x349463a858316ea 0x1e6c19c833f1b66 0x90a02bc36b0ffe)) (q (w 0x20342dd479b8bda 0x32e469880ce8fff 0x13dc2804c75863e 0x282c0e085089a4b) (w 0x347653c8d1c9a63 0x23a445888af0652 0x27d26d1c959124a 0x1a9c34f89ef0cf2))) (q (q (w 0x7041cf8a0b0e76 0x24944748139150a 0x1e226d5c54b12b2 0xdf41c183a10522) (w 0x4346d587e5100a 0x152c2b0855d0a86 0x256449288e905a6 0x23a45798d1c9b57)) (q (w 0x85268ec959124a 0x282c14ac28b052a 0x111422b84df1452 0x31d44d980db0a36) (w 0x34743e587f31046 0xc2405880b712ee 0x23a41698da10272 0x140268ec959124a))))))) (q (q (q (q (q (q (w 0x1fb43b88db794f2 0x36ac68e87eb1472 0x1d142c185870b12 0x34760e28da30e8e) (w 0x64c491827b16b1 0x25dc1a7841d0836 0x1dec1cf80b7090e 0x368409c8a850612)) (q (w 0x256c47588e905a6 0x152c6db492392b2 0x36ae4ad88eb17c6 0x1fac3f68a390ee2) (w 0x160c2c387871246 0x36f64d98959124a 0x27ba491c9231365 0x2fd46998dbf8bc2))) (q (q (w 0x62c2de854b09fe 0x256c47580b9016e 0x1ab415982149b83 0x17842f285df03da) (w 0x8e41c041ed97ea 0x13dc27c81170ec2 0x34c402583a103da 0x1e2c47482d31b82)) (q (w 0x21f43e387870f62 0x249450587a700da 0x1dc442b880512b2 0x1fac3f287ed0f9e) (w 0x249429387871246 0x368c6de874312b2 0x2d744fa41ed838a 0x36f43a181ed0d3a)))) (q (q (q (w 0x256c47581c51b46 0xf541ef83db07ba 0x22410e41ed9a3a 0x7b44c64239810a) (w 0x369c5ac41ed80ae 0x256c475858317c6 0x27d458389e68f8f 0x7646ce8b5d03fe)) (q (w 0xccc2d285a105d6 0x23ac06d8dab065e 0x2ffc41e832912b6 0x26cc4bb81c510fb) (w 0x1a544f749239162 0x2d745ac89f5142e 0x34764ad88eb1b66 0xf543e389230e86))) (q (q (w 0x36dc2d984568f8f 0x16ce194883d104a 0x248e0fe84531b39 0x16cc4588d1d0e89) (w 0x160c06d851b088a 0x2b420781028b67 0x152c32e85050e76 0x18046db86050e1a)) (q (w 0xca406d887d1256 0x16cc3a388b1107a 0x1f1c4d98977038a 0xcdc02b8339067e) (w 0x15e02b898d03da 0x27cc18485e116f9 0x197450b81c5016e 0x36cc6c28b5912f6))))) (q (q (q (q (w 0x7b6169896311e6 0x27f22d9cbf51789 0x32920f6c99103da 0x26444fe81ed067e) (w 0x2af202bc09700ae 0xc7c3a381ed8192 0x27ea3e3c7f3115e 0x6bc12c487d9b0a)) (q (w 0x3ba5bec61f157b 0xabc0c182151902 0x26d41a8841b083a 0x108a5e2c3d507b6) (w 0x2d5c10e8183055e 0x320619f8351007a 0x1e2c3b081c11a49 0x32e406581db1416))) (q (q (w 0x32044da831f063a 0x1d1c3a285890b0e 0x23b44ae8929178a 0x1fac3e783a1073e) (w 0x1dc43f28a8d1432 0xb4c18487ed0f42 0x2f160e2833f016e 0xf46db85b916ad)) (q (w 0x1fac4138a39016e 0x16e63f687a10ee2 0xf45ab8d430439 0xf6c4da8351067e) (w 0x2640684c8187aa 0x45c27c8d8281a3 0x2d5c0b281890b6a 0xa442c38a0b0f4e)))) (q (q (q (w 0xdec3a3874502ca 0x25744948c8106fa 0x2a3440287eb0f9e 0xc1c3f687a10fca) (w 0xcfc29389fb178a 0x1d725e2c0b705a6 0x2f12640c4f709f2 0x27fc43e8979038a)) (q (w 0x15e04b8057131e 0x21f64ed869513b1 0x17fc43287ef1aed 0x345c32e89d90bc2) (w 0x236c0e289dd16b2 0x15c4ef89851296 0x2f344ce4057812e 0x232c5ac8d170cba))) (q (q (w 0x17943af4bc59276 0x3476692875c8ebf 0x36d45f14d25815e 0x232c49d8b590b06) (w 0xabc6a085bc9a87 0x215c68586e50ac2 0x22cc45a81c3110a 0x1a546a18743179e)) (q (w 0x1c7c32e899f133a 0x2a0c5ac8b5d1a2e 0xf7c1ed899306a2 0x232c4cc897d07aa) (w 0x24e4482893b1192 0x16dc05a80f49a83 0x1b8c68586e50422 0xca43cf8885178a)))))) (q (q (q (q (q (w 0x1a543a288b11166 0x19744cf899d12ce 0x2d645ae8d171b0a 0x162449c89051192) (w 0x160c5f18a3104ba 0x267a108c93b1196 0x26722dbc99d0d2a 0x345c32e8d439736)) (q (w 0x35de49d88cb16b2 0x35da6c1c5e11339 0x8443a388b10652 0x22141078bc48423) (w 0x1d1445888b30652 0x19744cf899d0d2a 0x232c5ac8b5d1a2e 0x26846a082111276))) (q (q (w 0x26944d1899912fa 0x282a02bc09700ae 0x161c3ff40979a3a 0x256404bc097041f) (w 0xc1c0dd80b1124a 0xb4c1d28a8514fe 0x1fa441e83dd07be 0x215c44e8a8d1146)) (q (w 0x8462af8c31114e 0x1114228861113cd 0xbac176890703b2 0x36c19783330a36) (w 0x23ac1ea85830e82 0xf4c097818a8fff 0x10843c382790f62 0x16ec0c184b3083a)))) (q (q (q (w 0x1ffc259c5bd0e86 0x24944ac89b312ee 0x215c1088337067e 0x22744538bff151a) (w 0xdac2af8c311146 0xf6c1ef83d50e4e 0x8464c689dd07ba 0x1ffe49888fd012d)) (q (w 0x228c483c7e911dd 0x2f162af8a7f9862 0x2c43af8a790f6d 0x23f450581c50616) (w 0x2cb41078d851262 0xf741ef82d3074a 0x228c3f4883d0652 0x229c42b889d151a))) (q (q (w 0x2f1419f855f1862 0x19dc33a8a1c9a3b 0x2a340df80969a83 0xb4c54283070162) (w 0x231449a83dd07be 0x6fc64040979202 0xd0405b8b930616 0x83c3c38a0b0ff6)) (q (w 0x2404462893505a6 0x2a3442b8d1d012e 0x2274453883d0fd2 0xe942af8c311146) (w 0x25e1ee83db07be 0x28a43d9818d16ad 0x1e844a488d90cee 0xe9416983070fda))))) (q (q (q (q (w 0x30c439685670ad2 0x2dc18387ef1152 0xb4c1d28d8512de 0x177c6014d1d930a) (w 0x261468d8d1c9aef 0x15c1ef8211012e 0x13e40588502812f 0x140c0dd8c808423)) (q (w 0x347608b80b90616 0x256450587a70422 0xb4c1d28b2d124a 0x30c445187e9107a) (w 0x2c408b4da38abe 0x369e1698da1060e 0x16244c685271b45 0x24243b04da38b0e))) (q (q (w 0x1f1c28a85ed01b6 0x1ffc3ed85210486 0x6ec05b87a90f56 0x2a1409c83071b4e) (w 0xa443f4852705a6 0x1d1c2c485830e8a 0x35aa3d4c83d0422 0x1eac68e47db8a42)) (q (w 0xc2a3ffc7811416 0x45c0e28d1d8172 0x242449e87810f56 0x36ae10885270fb6) (w 0x36ac49888fd0ffd 0xb4c3d48339067e 0x1d1414887e90a4e 0x1d1c2c385890b06)))) (q (q (q (w 0x32023d4c83d0422 0x2e41858503033a 0x1e0450587ab022e 0x8443d489351202) (w 0x20f45688527165a 0x229c42b88a30fd2 0x20141bd829106fa 0x16243a283a505a6)) (q (w 0x227454687470b0e 0xa446d1855f1862 0xdf41bd87450e8e 0x30c444e8805151a) (w 0x1ea616983a50abe 0x1fa44028da706f9 0x1ffe16988a3113a 0x98c540ca810fc9))) (q (q (w 0x15a43bd8b2d8272 0x1ffc618872d0ace 0xe943c087870f56 0x1e943bd47ff85a6) (w 0x30c41be85671b4e 0x2b444038da10272 0x368e45888af0fd2 0xb4c1d287ff15da)) (q (w 0x369e058830a8fff 0x24542938d1b0ffd 0x27744c2894911b2 0x36ae48388088fff) (w 0xb4c1d2829106f6 0x36d46d187449b6b 0x252446c82d3074a 0x261429387ff1a36)))))))) (q (q (q (q (q (q (q (w 0x36ac1be47ff93ba 0x368e16983a502ca 0x368c3a389071161 0x26144ee87ff1a36) (w 0x25e02b80970f52 0x2f1419f8ca513f9 0x25c3d4c9e11322 0x1eac08b409780ae)) (q (w 0x329635282428fff 0x13b268dc0db020d 0x11dc2764da3892a 0x18f631e82429b57) (w 0x20342b18d270b81 0x279a2e0c587041e 0x17045054db58d42 0x281c39645c19452))) (q (q (w 0x35962b18d649b7b 0x1f1a596c2d31659 0x3c4454dc18a42 0x371600788469b87) (w 0x2660b08099022d 0x58625c842b1419 0x20bc02688f50009 0x2ce43a3400588d6)) (q (w 0x23d62a785851862 0x29fa5e2cbc500ad 0x15c5e289c90aaa 0x67c0b04a7f812e) (w 0x13d405887b70a62 0x2a3454283070e86 0x228c44e87e91016 0x23d461883df07ba)))) (q (q (q (w 0x24044c1854f0b0a 0x29fc4c28935118a 0x25c1698057074a 0x62c24485be94ff) (w 0x1e0441787b508d6 0x18fc21581110ed2 0x14c429987430972 0x1edc4058a8d10ae)) (q (w 0x30c4451889d114e 0x24944ac84f50b0a 0xf7c16989d11a22 0x251c4b6463f87ba) (w 0x2cd23dac9a90ed3 0x228c3da8bc5907a 0x15c31f855f1862 0x29fc19f8339012e))) (q (q (w 0x27744a3896e8c7f 0xce431f87b59356 0x274231fca7f067e 0x1ed447a89a90ed2) (w 0x15c19c833f0c7e 0x12ca31fca7f012e 0x161419b84f51726 0x229c41e8a8d10ae)) (q (w 0xf7c1ee88a3113a 0x153c47a8c3107aa 0x261449a89011306 0x15c3938a7f0c7e) (w 0x15c3d4809706d6 0x282c33a8a28812f 0x6f45d285008967 0x359a31fcdb70cea))))) (q (q (q (q (w 0x1e1c2e087b1091e 0x2d246d545c1841e 0x2df23b4c6530e02 0x17bc32a82c90586) (w 0x266c4ce899f0c4e 0x2c5434886a50d3a 0x16f44288a8d0e86 0x19d45148a0b0b0e)) (q (w 0x197420e841b0306 0x1cac1cf83a70752 0x2414464836b0e5e 0xf7c1ea855f1272) (w 0xf6c4c9835107ba 0x1ec66c289668f53 0x34943af81bd0c05 0x1ed65058d31015e))) (q (q (w 0x157c4648a290cea 0x29fe48289391416 0x157c5bec1c31b6d 0x51406880ee9a4b) (w 0x3be1d480b50312 0xf6c2af8d2514fe 0xf7c49c878b0f32 0x1ec4107890507ba)) (q (w 0x20f43cf8a8d10ae 0x227445388a90652 0x157c4be87a91146 0x17bc31387689a63) (w 0x1a7c4cd899d133e 0x1da634886ab0d4e 0x24e448288c90c7d 0x1d144588329107a)))) (q (q (q (w 0x19d45148a0b0ed2 0xe9c49c89051192 0x1cac32e872f0752 0x26642c385890abe) (w 0x23243b484b29acf 0x162432e8939120a 0x359a259c9990b0e 0x26644be89a11a62)) (q (w 0x4400788588ed3 0x18fa6d5c93b001a 0x232449c855f120a 0x22c4194883d1b8f) (w 0xe9c1d487690e8e 0x34c42af872f0e56 0x1da64cc897d1342 0x14844c982d90f8d))) (q (q (w 0x35344cf4dc98fb6 0xd44355869f1336 0x241446487b51b97 0x157c4be84b31272) (w 0x3bc259c9990b12 0x372c3c5879916fa 0x24e4482897d0632 0x3be4cc85890abe)) (q (w 0x76c5058c810a01 0x264c16c8d151972 0x16246e4896701de 0x1d143a38aed0b06) (w 0x20f43cf87f5151a 0x22744548ad10652 0x268469887691146 0x24e448288c912fa)))))) (q (q (q (q (q (w 0x2682077c9990abe 0x359c3a347698f62 0x25f44cc89a10f52 0x84c10687928f53) (w 0x32041bc80d101da 0x140c0a2870d0e22 0x29fc1d480b50312 0xcf42af88c91a4a)) (q (w 0x282c3cf883d0652 0x24e41ee878b0f32 0x157c107890507be 0x12cc05a850881a3) (w 0x3443a2874716fa 0xca441e8857041e 0x1ea445188a71152 0xcf44c989990abe))) (q (q (w 0x26844be80ef0ed2 0xe9c1d48dc681a3 0x20f4568872f0e56 0x34445888af0652) (w 0x3464cc855f12fa 0xddc25c8d1f0f6d 0x202c2998531022a 0x83a076c8a3113a)) (q (w 0x14cc505880b10a2 0x19d41d4836f1452 0x3b444d872f04da 0x1d1c3a183df07ba) (w 0x24e448288c906d6 0x13d44cc85850abe 0x12b42dd40ed932e 0x20bc215863b08d6)))) (q (q (q (w 0xea41b9804d0f6e 0x14cc298826d091a 0x205c42b889b0e5e 0x22c445788b515a2) (w 0x265c2c284f501da 0x26641b5855f01a2 0x1cb2068c9391192 0x3be1d380ed8cee)) (q (w 0x83c1d3848f0f11 0xf7c397872b0b76 0x355a0a2c74707ba 0x19dc44c420d85b2) (w 0xf7c1ee8a0a8427 0x25c06889a486df 0xe8c059405780ae 0xe8c659409785a6))) (q (q (w 0x3462a689d08167 0xdce3c0884d0b1d 0x34fa059c2d30165 0x1f1a1bbc033005a) (w 0x7e419643798fce 0xc40e282188857 0x18d430e44b3805a 0x5e60bc85468b1f)) (q (w 0x14ca31dc03d08b1 0x17dc38b47698222 0x16ba3d8c2eb0f53 0x15443b447b5899e) (w 0x1da62728d9a8aa3 0x151a0bcc1790a81 0xe94598484d99e2 0x7c010830a9133))))) (q (q (q (q (w 0x11244368b149137 0x2c34183486d8d52 0x26c43ed897494ff 0x32ce19f8b8a96fb) (w 0x22ba586cb0d1861 0x347e1d2889f913e 0x34960e28da70ebd 0x18f244fc89f0e8d)) (q (w 0x30742df41a38346 0x17ac0ee860c9a63 0x315662a87448bd7 0xe9c69fc6730e59) (w 0x2e146b2877a9aaf 0xbac2154d6790aa 0x369e1d4872e8857 0xac462a4dc78aca))) (q (q (w 0x147c5fd4c558d3e 0x163a5fdc197069e 0x19b46ae458f8bde 0xc24512877a9b93) (w 0x289616981391b42 0x347616983a31a39 0x17526e5c04d106d 0xada6e6c56d0b22)) (q (w 0xa1e10e8219050e 0x4aa6e7c6950e89 0x15b46e685430322 0x235e5b6800711ae) (w 0x374604780930bb1 0x64409580a515ed 0x331c1e58b5e9ba7 0x374c2a14dd59a66)))) (q (q (q (w 0x2db65b6856d1b9a 0x28962f185e51449 0x23c049857f0bb5 0x20a43f6457f9ba2) (w 0x2dc222830908b2 0x25dc2c7833f007a 0x1a4434b8bfb13ce 0x15c1b587431a0a)) (q (w 0x26ca2c7c92b05a6 0xcfc19c897717f6 0x372451286009a0b 0x163c45883290fd2) (w 0x256449288e913de 0x15c4958d05038a 0x8e22c7c1c5179e 0x1a7c3a24239838a))) (q (q (w 0x1baa6e6c3dd179f 0x34ca6e8c08b0112 0x28e43d74dd38ada 0x2c46e4875f1baf) (w 0x4e46d083091452 0x8526ecc1c505a6 0x28e43e78d5d0dbe 0x7645058dd90fd6)) (q (w 0x1a7c4f385ef0c3e 0x23a434884bf0d2e 0x1b7e0e28959124a 0x65c28f84d70bb1) (w 0x282c1b7897718aa 0xb4c1848dd9016e 0x7144ac892511d2 0x44431e838098ab))))))) (q (q (q (q (q (q (w 0x282c6a887d70746 0x37343a285e50cde 0x2a345fa8dc91aba 0x1fac3f28a39100a) (w 0x13d436f858b18aa 0x160c6e989d10b1a 0x24944ad88eb11d2 0x1d1231ec2d312b2)) (q (w 0x29545468a5b06da 0x17843008c0310b6 0x71431e89ef0d2a 0x15c2c78d050c6a) (w 0x27d44fd892b05a6 0x163e2f087b686db 0x18f65cf8b1317bd 0x1b7e2cd85971b39))) (q (q (w 0x315669985771ba9 0x18021b6c36d1319 0x22c419481c50bc2 0x147438f835119ea) (w 0x255c4738c5513da 0x2a842824dd393ee 0x376628e8a7c9bab 0x339c5d98c55119e)) (q (w 0xce45124ddb8e8e 0x29f44678dc90c02 0x22e400d87e90652 0x302a512c1c5117e) (w 0x289429188c3067e 0x28963f482d3038a 0x148c1cf8cb31265 0x3154193857f0e72)))) (q (q (q (w 0x376c45887e9144a 0x376467a4a2585a6 0x31360e28c4c99eb 0x34ec0e283391815) (w 0x31346edca7d135e 0x25ca6eeca2505a6 0x37742918c4d16f6 0x33d445883290fd2)) (q (w 0x25e2512c2d3144a 0xc2438f8367016e 0xce467388b10fd2 0x7141698a7d136a) (w 0x15c6e98a250a3a 0x13142774a2586da 0x302a5bdc5d50bb6 0xd9c4ba837905a6))) (q (q (w 0x26c41ed82d30e3e 0x26c419c81c514fa 0x2aba67ac51d14fa 0x2d6439c85d10942) (w 0x15fc46789a90ada 0x3134296885a9ba7 0x26bc34a85e10cbe 0x160c4678dd318aa)) (q (w 0x36bc62a452d8afe 0x15fc0e28ddb0612 0xc7c06485149ba7 0x1a546e987e51432) (w 0x14b41ed85831426 0x374a6edc2d314fa 0x22c419487e9189a 0x14b419c82d31bb6))))) (q (q (q (q (w 0x1412296c2d314fa 0xca46264dd3816e 0x33d428e852c9bb7 0x2dc1bc83088a5b) (w 0x26d44bc833707b6 0xb4c53e8d850e3e 0x2894296851d038a 0x163a1bcc36d00ae)) (q (w 0x32457b898309ea 0xf6c38f8337063e 0x1fd41698a7d12fe 0x31544c48bdf1162) (w 0x262c28e88c7126e 0x1fd40f68c7c8a5b 0x1a541ed87451162 0x315453e898912fe))) (q (q (w 0x163e463893705a6 0x1414512c7710f71 0x14b428e858e98fb 0xdb41bc898f1316) (w 0xd3c6bc436d80ae 0x14b61b5891e86f3 0x34122c7c7bd1151 0x27d4296895b0086)) (q (w 0xde2021c36d00ae 0x29f44d84379832e 0x35ca48fc3db0a5b 0x1d1c4588907067e) (w 0x34942ff4907923e 0xf7c50581c50cd6 0x1fa444d832907ba 0x1a7416983a51146)))) (q (q (q (w 0x226444e8a8d0e86 0x226c6c288fc9137 0x226e483890f067e 0x22c044866b0dd9) (w 0x2294442889b19eb 0x241c44f89071132 0x247a44dc51d074a 0xa44505489f8a3a)) (q (w 0xdf43a28aed02ca 0x1f944028a8d06f6 0x15a45968a2911de 0xb4c618872d0ace) (w 0x1f743cd4907874a 0xa443c5806d0ec2 0x2bb40dd80b102ca 0x4e41bd837d0e8a))) (q (q (w 0x20145468a69060e 0x241c451889d0fd2 0x14b209cc3a505a6 0x239449081390672) (w 0xcfc09c41bb92aa 0x227c0dd852312ea 0x226c49088e512aa 0xca43358d5c8273)) (q (w 0x4e609c88991146 0x6ee3968d9f1145 0xdb402b81390085 0x25fc6ec898c8087) (w 0x984121413987b6 0x1d7c3db4261833a 0x3474058811709ea 0x1eac3ee82610616)))))) (q (w 0x5943c0806d1416 0x1fa4402837b06fa 0x1a5444c88a3113a 0x1d1c6e6874515da) (w 0x24d41d282d31a3e 0x262c09c8901118a 0x4e602b836d0086 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(14,145138219417609),(20,1614018),(21,106663500726279),(26,106663500726409),(27,873787398286360708),(28,873790147803627652),(29,896322989347455108),(31,1468229558850871362),(32,10201727113),(33,628946082147734598495022522409),(38,15089778950057228369924),(43,1144037462735388731),(54,14942214005766452543494),(58,873787398823231620),(59,873794545850138756),(60,932351786366419076),(64,113261375897733),(75,11363460092572981239833),(76,1270064574820999191),(78,124824616366432827151122451),(84,128658296758419),(89,11363613216609780801565),(93,10182836931263069331474),(97,85772108734610),(98,98966516703378),(99,98966516727957),(103,1252017190694215698),(104,136354072371293),(113,819742003801809042),(118,208915598377005),(119,208915598368813),(156,76775644793424633605349429),(162,34897589212001704645165698500718249831840373325828),(176,18445046585771379046158618107393916932),(185,1004407183126167711),(188,120960977551519),(197,1297054836638056472),(198,1297089471455674396),(204,1008894837821505688),(209,10994750414719189090347),(210,128451984121095870547787811),(221,68726724984868),(224,14499577742229806120964),(228,10773132750418941878306),(233,94569275629730),(234,98967322140834),(235,98967590576290),(244,10846928735012546469922),(245,10847144907794660253730),(246,14496292887),(253,8781690634857772081315),(256,819750800968704162),(257,1035923583082487970),(258,1035927981128999074),(259,1035927981531652258),(262,11437553315291949621270),(263,14094897809208430526543),(264,186923151171603),(265,1603350193733214249),(284,1333096279584350225),(304,1342130966160039973),(323,752757008528485587979675664392),(330,10920972421984172711972),(346,1369121227842879528),(347,1369155862660497452),(348,1369155862660481064),(358,1080961229026328744),(402,140204713124081),(403,1810577),(404,3449189),(439,118479416146543790858043398),(441,237713202851774099552966148102),(443,180327491051527),(444,1013428675696337044),(450,9408979019155319382161),(472,14315231881091403317276),(498,193137688850243785514731831302),(499,279808000370303285935342747654),(533,855785096552505507),(534,15385025955322191724611),(542,13691822274),(543,126457663250626),(544,1663173),(545,1671365),(549,1085496718316355754),(554,131956429430990),(585,15680218901995779104842),(601,1333096279584350215),(611,1085497268139319472),(627,12396716473473078771788),(630,123159329751244),(631,131955422773452),(632,1080987069898670284),(633,819753549076562071),(680,104575662488404121520398365),(703,15101264017),(711,3121467),(729,486442641329111076),(731,8855491096657959706676),(732,11400524715856167731225),(736,2341916595716227691487265408642707727887072849219209445380),(738,2924855),(743,72846488539943021856555169),(757,1612349146650714147),(758,231454378844210),(780,15168135351),(797,180324604911641),(798,69826572542046),(799,484618585220808330088384217954170685145092),(802,7343049350197241128486661276581930),(835,138554573168874),(836,4827795385798881102874204188049540),(879,68010305384897920793444484),(905,237501088940082),(914,136904768684185),(938,140203907596463),(940,14351864145614343290884),(941,59380205240340),(942,14499438098204019703812),(943,1769969080590188548),(944,14647012050793696116740),(945,14794586003383372529668),(946,14942159955973048942596),(947,14794631044877875544068),(948,1477242806694387737),(949,4612194985665668808784),(950,197370860912734),(951,1585329197751713884),(952,3514709),(953,3547433),(954,1603340847884443689),(956,3318025),(957,14315015698961427202052),(958,188181697009966716149051817988),(959,14610163604140780027908),(960,14794640053176776130566),(961,14942204997467551956996),(962,126940605530679197676290068),(963,14351918195407746891782),(964,1582216129875072045039775274549252),(965,14610172612439680614406),(966,124825206662251983023669283),(967,130869835760325128897200163),(968,102816686710948),(969,127243058301481241373081635),(970,3252501),(972,3252503),(975,3449113),(976,3514649),(977,3547417),(978,3186971),(979,3219739),(980,15772041379),(982,15237452002732515311683),(983,233103042428978),(984,15772082339),(986,9371954918371161071774),(987,231453774987314),(988,235302065684530),(989,3514715),(990,3547451),(992,3252517),(994,3252519),(995,125736254805352517990801458),(996,11474127037969012654088),(998,3449129),(999,3481897),(1001,16980345013),(1002,3186987),(1003,3219755),(1005,136904097325209),(1011,3416373),(1012,3449141),(1015,3547445),(1016,22885007458),(1018,3449143),(1020,3547447),(1023,14757800599428658323474),(1026,3383611),(1027,3416379),(1029,3383643),(1030,210015244394575),(1031,3219773),(1033,210564866211900),(1034,106663500726289),(1035,3416411),(1036,229254751731762),(1037,106663500726417),(1038,3187015),(1042,3449161),(1043,3481929),(1044,3514697),(1045,3187019),(1048,981891382267494490),(1053,1139543209493667972),(1054,3449173),(1056,187473309950002),(1058,873800593164091450),(1059,873790697559441448),(1061,1035934577795940454),(1062,67405731997307390244651154),(1063,873787398353469464),(1067,3514721),(1068,873797294629208116),(1070,59380540866642),(1071,187475122028636),(1072,8892402629996522873008),(1075,3023207),(1077,9187564047074940551344),(1078,572013784102322255),(1081,1085495067438309552),(1082,3416427),(1083,3481963),(1084,3187055),(1085,1053948976305422442),(1086,8855491120847215517792),(1087,68010268694084402667577494),(1090,3481969),(1091,1144020968852832382),(1092,136901613985832),(1093,136352462291090),(1094,1008912980031717472),(1095,1135013769598091388),(1096,873798394140835894),(1097,139100771770522),(1098,16980476049),(1099,72846340961485181808869520),(1100,1711436585461309493),(1104,1071985919098699949),(1109,68727060791378),(1110,8670987648569087393987),(1115,106664910282757),(1117,6789217068525479542932),(1131,76472860125376341613781082),(1143,11363757331797856657449),(1146,38388006895682099480059957),(1148,76171182144862937689981130),(1149,71939609680752668994322564),(1151,103366442524805),(1153,923340188796805266),(1157,169882935984188),(1159,4612194957624632320041),(1161,8781713157805590323373),(1163,762626076965977563893521104937),(1165,855785096552530067),(1169,571988448961663563937520681092),(1171,93997598262078939068661795),(1173,1376393),(1175,6936804533563573993620),(1187,16711606425),(1190,4665206772184756009858194104090628),(1280,130307161989326),(1281,8560329690579088072873),(1282,118760544854169),(1283,3121509),(1284,22079570002),(1285,14462598659850004201478),(1286,1582191371073917402547305542893572),(1287,2089281327771555914135819929124868),(1288,8338914723447854104771),(1289,1720444884026351671),(1290,104466155479194),(1291,9335119983611806351492),(1292,3383607),(1293,12629004730223369785420599748915675140),(1294,1541626551262151142884897198227460),(1295,12629004730225485405573400152579817476),(1296,50583038459974),(1297,1062978719374139562),(1298,187473309876274),(1299,13208377722364716924966),(1300,14499483139698522718212),(1301,589330491430522965431245996164),(1302,13245041498890372005926),(1303,76473302905766062459060356),(1304,9335047917222749143172),(1305,53882177077268),(1306,15772475570),(1307,93695551328666912121307177),(1308,3481957),(1309,59380205314098),(1310,999920078253678739),(1311,186926976696402),(1312,3481959),(1313,9408681751339450286230),(1314,1008905282778824725),(1315,140203907596495),(1316,13577366650333239763041),(1317,16980222155),(1318,1067474072664383642),(1319,8634112177563251892320),(1320,127008827916433),(1321,1076469725167599760),(1322,3383659),(1323,1630371791967707210),(1324,1085495069048692899),(1325,1630365194897940522),(1326,1071985917487964323),(1327,53882244522034),(1328,195720318345252),(1329,3383655),(1330,2941237),(1331,53882244448292),(1332,11363757331797856657444),(1333,16980476085),(1334,136905372786904),(1335,1121496924677259414),(1336,139104932503697),(1337,1148550411701772433),(1338,16712007861),(1339,4685981958111276711986),(1340,23891435556),(1341,195735887052820),(1342,16711876791),(1343,14056689230934203318292),(1344,11400367093718708535338),(1345,16712007863),(1346,11363464597822077575204),(1347,23891599396),(1348,1612349146651181135),(1349,140202431004822),(1350,3383679),(1351,2924853),(1352,20737441828),(1353,3615814069166618738708),(1354,1121523865061073065),(1355,4685981958111477874693),(1356,3416405),(1357,2793801),(1358,16712007849),(1359,12580949705037439189012),(1360,2793781),(1361,27808319369395278931329049),(1362,2924885),(1363,23958536212),(1364,53881572982804),(1365,28790374420),(1366,1040432131384615062),(1367,1139522868595523716),(1368,136905372377257),(1369,9187564043772244574344),(1370,1058467972921188506),(1371,1085470876437389472),(1372,140204444491926),(1373,104465887043734),(1374,837765199746654375),(1375,4058747612061388652585),(1376,1607845547023810598),(1377,140200283381914),(1378,136904768397481),(1379,136904701288617),(1380,136904768684201),(1381,11400340061674174447624),(1382,55617266225358528721338500),(1383,16712007905),(1384,3416445),(1385,140203907670206),(1386,16711999657),(1387,186925366124564),(1388,129207314800794),(1389,1121500773102297238),(1390,1724940787072729136),(1391,102816686727318),(1392,1085471976150343840),(1393,1139515171611779232),(1394,103366442524835),(1395,855787295844245658),(1396,16980344893),(1397,16979304509),(1398,210015244378174),(1399,38387453335714659312222246),(1400,1071984270166769859),(1401,3416421),(1402,20871610388),(1403,123709756735638),(1404,16711876789),(1405,927846537807249552),(1406,194072326029406),(1407,140203236507855),(1408,17114652879),(1409,13171227492750291402760),(1410,8781695141208057634985),(1411,1612358493171146790),(1412,196819964190790),(1413,1612358493171146822),(1414,1391681010508718133),(1415,9335137999109827461252),(1416,23891599365),(1417,3137893),(1418,1720444883556876367),(1419,8080529691030267969683),(1420,1121523865061089461),(1421,128657424261157),(1422,208915598811228),(1423,2892117),(1424,16711876665),(1425,23958519816),(1426,71939794188723605458084010),(1427,24092967010),(1428,2941257),(1429,94905288805022433649508378),(1431,59380205322331),(1432,208915598811196),(1433,60480388128838),(1434,22817767515),(1435,140203907703006),(1436,3137917),(1437,210564866211932),(1438,1860056472475123774),(1439,13171245515396144840740),(1440,136904768397465),(1441,136903694655641),(1442,128651249950725),(1443,1071983720075411495),(1444,1085495069049110735),(1445,6789226075724801400982),(1446,1085471976418902185),(1447,1139511872942653588),(1448,17114579127),(1449,103365905473687),(1450,15705358435),(1451,10330415394599735599124),(1452,1139540462794834052),(1453,16980344989),(1454,1139543211573903492),(1455,9335065932720770252932),(1456,38387564232380472663433271),(1457,8892375605649106927791),(1458,59380809293874),(1459,71637488901824698408632452),(1460,140202632339600),(1461,1139530566318252226),(1462,9335065933273680773306),(1463,855784546461098150),(1464,1040435979809480854),(1465,70126220762173494508462216),(1466,136898928885784),(1467,38388006954229444257472567),(1468,136355617038435),(1469,8855450586257519378592),(1470,9187559534671232942104),(1471,470968576149796767899684002923542193684484),(1472,2271904730338006148787891343589382),(1473,23958618194),(1474,1891580569482674205),(1475,196271215050844),(1476,68726725296220),(1477,11363464596172608782361),(1478,127553080500331),(1479,208915598762076),(1480,8117477199280048185439),(1481,1531274456344207385),(1482,1148521271623286944),(1483,195720653922402),(1484,17114710199),(1485,23891640427),(1486,1121528814340202641),(1487,23891681387),(1488,43826365163391278379114517),(1489,208915598762044),(1490,205521017735412419855581757444),(1491,1967624013489533972133850214612996),(1492,1139510223473770644),(1493,208915598770273),(1494,1711436585058926652),(1495,846777347407741088),(1496,1612358492768493606),(1497,1139547604654219327),(1498,1657386792527863856),(1499,1657386792662171745),(1500,1121499673590669476),(1501,196271215042620),(1502,209464213651492),(1503,13208440772759500111942),(1504,136903761469536),(1505,5152328797157180613623388487155886),(1506,28253585499),(1507,210563725279268),(1508,1053968769662468258),(1509,122059079803039),(1510,195720318378020),(1511,1720444884227702831),(1512,139103322202300),(1513,32644797429120939409686569),(1514,8781690634857772146851),(1515,14563811352),(1516,9187302805307043135638),(1517,7261719205093239598752198172622903),(1518,210019539738718),(1519,1720444884228071518),(1520,11946729635),(1521,9335052421375286444164),(1522,136903694737597),(1523,11363446580124630458393),(1524,11946778787),(1525,136901613985844),(1526,195719982391337),(1527,208919893876828),(1528,9335137948530346156135),(1529,128658297348243),(1530,227055728476210),(1531,1860040527677153333),(1532,1612349146650828835),(1533,123707340300424),(1534,13208364209366475661353),(1535,3449191),(1536,28790456402),(1537,3615832085214597103657),(1538,3137895),(1539,4685896365526550503446),(1540,128108541050993),(1541,11363446580124630417433),(1542,17114316959),(1543,27985150034),(1544,14093884491596093153335),(1545,855787295844262058),(1546,16711590041),(1547,12765845008632473411666),(1548,1121524415823224872),(1549,136901748498596),(1550,3121505),(1551,105015642562618),(1552,209465488818270),(1553,4686036005156035477596),(1554,210564866080828),(1555,5152326321881675633144491138433198),(1556,131957302050973),(1557,37782326334113491792052265),(1558,77077913394040010972471402),(1559,589330793994077820207731531930),(1560,1711436584052023349),(1561,136901815607441),(1562,1121500773102256288),(1563,140204444147857),(1564,71335294326897291684176051),(1565,1603343596932317220),(1566,15168004259),(1567,70730351788226115544768659),(1568,1711436585461702748),(1569,15168102581),(1570,1085497266528452719),(1571,193132549993065123368197554182),(1572,17114259615),(1573,15772180658),(1574,1603343596931948585),(1575,13135230329793323671697),(1576,14899355744),(1577,11585127268431583174682),(1578,1139539913441673348),(1579,828762948696850495),(1580,102266795630643),(1581,8781695141208057520291),(1582,8892375605644878651501),(1583,9335174030105131343983),(1584,8523251547150365376681),(1585,13134568223120315195431),(1586,210019539738734),(1587,180327491051590),(1588,195721459277922),(1589,195721459277927),(1590,140203505017054),(1591,16980345019),(1592,27808319387411326909693972),(1593,837767947586076827),(1594,3456766604104390090580079209756419800803966982),(1595,16712081577),(1596,1022396838529867887),(1597,1657393389933281360),(1598,53881573097492),(1599,441403346520547369),(1600,1769960285570908164),(1601,4612194985665668710460),(1602,17114734799),(1603,4612194985665668546608),(1604,140203907309743),(1605,17114710191),(1606,17114734767),(1607,196819964190758),(1608,123156108107928),(1609,1720493818199924846),(1610,8670825501939333480611),(1611,1711436585126076507),(1612,855787295844130979),(1613,16980476091),(1614,11437233557518980358191),(1615,14020088508102268952667),(1616,1013414382380908701),(1617,1458275),(1618,737850650904392402341978267682),(1619,16711491737),(1620,16711950520),(1621,1085498367650930864),(1622,1711436585461702716),(1623,23891640403),(1624,1657393389933174832),(1625,11363464594523139940377),(1626,1720444883153960991),(1627,1720444883153903647),(1628,11437481256048577101871),(1629,1711436584051974173),(1630,1711436584387518493),(1631,17114603710),(1632,1067481766225600674),(1633,8781690632659420176586),(1634,8670825501939333480621),(1635,9335110950574028357764),(1636,8892398125842777112708),(1637,8892344075504718553248),(1638,855787295642722459),(1639,131406539382934),(1640,1062978720179642575),(1641,1085495068512084144),(1642,846777896827855001),(1643,76473450263543120504422532),(1644,139104396075196),(1645,1071983720075485350),(1646,139103322202299),(1647,1058467972988494031),(1648,8523251548799699968169),(1649,15772065955),(1650,101167217918085),(1651,1720444882952609847),(1652,131957099831405),(1653,195721459228770),(1654,1603410125640409195),(1655,1603421121025130621),(1656,1004404981955256466),(1657,109411956125732189210689610),(1658,202318529044497),(1659,1144042956669296749),(1660,8634085152667758051421),(1661,13171227499348166475796),(1662,972884183012753540),(1663,71939757254709658328088738),(1664,596759038692808002157692452996),(1665,4888650044971483086125671260487812),(1667,1008928922883293336),(1668,1053942376752324662),(1669,4103490942438558604681512558470662736918396932),(1670,8375794676054157836420),(1671,1148540513613627536),(1672,1117015867520950365),(1673,8781713157803979694253),(1674,11437260581316170539046),(1675,1139539913039020164),(1676,2842965),(1677,7969822202789545279624),(1678,1387141124380196893),(1680,229255087276082),(1681,186923486953549),(1683,188180185373013794954013704196),(1684,16980344941),(1685,38387010757986372278476850),(1686,8486326531056171548839),(1687,10921224623563372568584),(1688,14056855885013754445856),(1689,1139539913106129028),(1690,16711876761),(1691,1878054926186668085),(1692,981897980142665818),(1693,136904902000664),(1694,193520556818449),(1695,1711436585461317677),(1696,2535571091333553544242414296809476),(1697,1603410122284826676),(1698,123875410563966681466545386598760192196612),(1699,1873559573903425628),(1700,1121500773102272662),(1701,136903694672025),(1702,136905372786872),(1703,28253585490),(1704,21103076649220553042591711637287256068),(1705,123159329734855),(1706,228706942304350),(1707,1711436585461309485),(1708,12544222869319632461849),(1709,1008927827197264061),(1710,195720317935657),(1711,4685981958111478136924),(1712,13208440772759499759657),(1713,855785096552530073),(1714,1585335794821480525),(1715,1039986903416344969216453115908),(1716,1878054926790713394),(1717,122060287697049),(1718,1085498367919390893),(1719,13577375657532561645665),(1720,119989245278008415965200388),(1721,136905304703000),(1722,756688303839051797),(1723,3800299525951692619817),(1725,22817808475),(1726,28253626459),(1727,25703489627),(1728,106394327247843223942168600),(1729,128654940856372),(1730,2039961),(1731,136903828127768),(1732,193520556818509),(1733,1751945887061426180),(1734,14093884491596361588791),(1735,8892389116999288766662),(1736,25703448658),(1737,25703448667),(1738,423388948615282714),(1739,1657386792662081613),(1740,1071983720075387046),(1741,180325276000281),(1742,62266099929281262238433412),(1743,28253716516),(1744,1387141124581662749),(1745,123159329751243),(1746,1071986469458256035),(1747,1711436584052023325),(1748,93694038668630720082337819),(1749,927840490963058740),(1750,16711196696),(1751,136898123571221),(1752,186922480082963),(1753,16980336797),(1754,1117019159948812395),(1755,195735887511588),(1756,5132066195198140416352096721739826),(1757,136901613240344),(1758,196271215050812),(1759,16644915299),(1760,1030041373962983077178614669362),(1761,74961001748459372992938128),(1762,510089935508051612032952303656),(1763,1711436584387567645),(1764,1603343594918682665),(1765,12433447803443052937220),(1766,1720444884227678255),(1767,1720444884228071486),(1768,202317723713553),(1769,186922480082969),(1770,20737310740),(1771,196269402898482),(1772,16711950519),(1773,1896077572711030825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ca1b6c59116d9 0x13ac2ed452d89ea 0x22c042845c8f37 0x227e357861e9137) (w 0xda462c1970215 0x33fa483c00f0022 0x179c513491f8e2a 0x7dc1aa8230944f)) (q (w 0xc7c1498320965b 0x33fe0b58a0a96db 0x17cc43d4d058976 0x5d40714d1f8be2) (w 0x35e61ad87909a4b 0x1b92550caa10a05 0xa4c1448b0710ce 0x28a2433c6970cd6))) (q (q (w 0x219c682814304ca 0x22943a2872b0e5a 0x17f442d8a39151a 0x19ac37186e509c2) (w 0x50e01986970bbe 0x220c433c3290bf9 0x37762ef866b1a0b 0x23a42a5851d0ba1)) (q (w 0x236451c88a50e56 0x50c26b84e51622 0x1a5c3358ddd0dc6 0x37746e841438b06) (w 0x22c20a1c6970286 0x19ac0a1874310ce 0xcb20a1c6970bbe 0x50c5994b118696)))) (q (q (q (w 0x20620a1c66b0d2e 0x3b26eec5e505aa 0x17bc6c740ed8756 0x1d140ec8c569b1f) (w 0x6fc50d4c57960e 0x3c006888c9437 0x375c2fe4ddf9296 0x378e38783049bc3)) (q (w 0x379619487e90bfe 0x375e2f08dd71899 0x33026f3caf31101 0x2b9e573839b0546) (w 0xf9a560c1e31581 0x1834190831d02ce 0x78c42d8a631432 0xf9e16885df0eea))) (q (q (w 0x9ce1cb82730739 0x228a6f4c8190fe5 0x13d46ac486790ce 0xf3c1e880609bd7) (w 0x2ca6594845a9bdb 0xbca5e6c1c71799 0x2400383c90772 0x63c06b810285e7)) (q (w 0x151a6f7c0250046 0x1b0c48f4df18996 0x37d65fa889c9be7 0x211a6fbc66b0031) (w 0x189c316884b1aee 0x37e60058009000e 0x1d3a6fdc3ef0ea1 0x148c4624dfd8d82))))) (q (q (q (q (w 0x3806451872c9bff 0x2ed2485c90b060d 0x1424335883f110a 0xabc165855f0032) (w 0x2b3c1b2823511b6 0x9c18481c5118e 0x8c0058009000e 0x14843924bb5859e)) (q (w 0x381605b88c31c07 0x179450e4bb5976a 0x1c342824e078bc6 0x29ee0e28a7a9c13) (w 0x150c28e8d250a29 0x157c41888db0b22 0xd54284854b0aaa 0x2c004800706d2))) (q (q (w 0x14242af88da9c17 0x231c70587210a3a 0x28e43b88e0514f6 0x29ee5da87eb0fda) (w 0x29ee53d83370e39 0xe946358a070e5d 0x18ac46980191096 0x224446382e90c5a)) (q (w 0x236c19d833f0abe 0x1c290851d109e 0x2ed653d800b0012 0x346e01280231a35) (w 0x212a590cbb51641 0x18b4315801918d6 0x1fbc18481c5118e 0x142441f88431472)))) (q (q (q (w 0x2ed60058009000e 0x16b42d583f70101 0x2dc2af8bb49c0b 0x148428e884f11b6) (w 0xb3c0058009000e 0x382a706cb2114f6 0x218c4278771016e 0x212c3188c6b06d2)) (q (w 0x24003801914f6 0x2cfc6ae4e0b8016 0x18ac42381c5167f 0x37e400c866b1c16) (w 0xb3c0058009000e 0x1812705cb2114f6 0x2ed40e2872919f6 0x36b41b280b7108e))) (q (q (w 0x24003871f1c16 0x2c8453d82cf0016 0x2bac28447299c1a 0x1dc43f7830714f7) (w 0x2bae167886310ca 0x211a54fca9f0a11 0x189c316884b17da 0x2c860058009000e)) (q (w 0x1804184870d1ba9 0xbcc18c8db8976b 0x197439a87370af6 0x1c7c2ef851d0bfa) (w 0x231c31583651096 0x1645758bb5038a 0x223c16788c100aa 0x1c004800b0e52)))))) (q (q (q (q (q (w 0x170a179cdad016e 0x209c429845d01d6 0x1394284883f1532 0x13e427b8a1a99f7) (w 0x1dc43f785050616 0xe7c2fe886310ca 0x157439a87390cba 0x177c67d854b0ac2)) (q (w 0x18ac46d80191096 0x1c7c463851d0c5a 0x2dc1798337067e 0x22fc45c801b1b5a) (w 0x2c394888f059e 0x2ed2179c0070012 0x286e167855d838a 0x2bac50d8365118d))) (q (q (w 0xcdc05b8729111e 0x24290884f0e3a 0xbcc38d800b000e 0x7142dc830885e7) (w 0x178c2f287588b73 0x372470386008e53 0x71445f88b90036 0xabc26b8c449437)) (q (w 0x86c22e860d0cba 0x1f3c4138a410bfa 0x34543f987f715e6 0xf43e7c5df03c6) (w 0xbcc1ae88ca8fef 0x362c3df81c895d7 0x1edc3008bf90f7f 0x22c4337832917fe)))) (q (q (q (w 0x31162728a1316c2 0x20c267dc51d15f1 0x160c2c2810d0a86 0xb844678ce718a6) (w 0x2a3402c80550b02 0x157c397889d100a 0x223c1cf8cfb11b6 0x2c57588ff0792)) (q (w 0xb8c46980070012 0x13ca6e4c2f31196 0x2da43a8851b07f2 0x23cc6c2876f0b06) (w 0x1cbc45388571b92 0x223c67d88db0abe 0x2400380190792 0xe7c17088c10016))) (q (q (w 0xbcc4658aeb11fe 0x213c19e87f691ff 0x189c29088471096 0x1c38e871f1562) (w 0xb8c469800b0012 0xbcc46582e1119e 0x2023fbc8ff15d6 0x1d4435f86bd0b5a)) (q (w 0xf541ed88f30e9e 0x234c46788ff0fee 0xbcc46582e305c2 0x1fde165823485e7) (w 0x222a47fc17b0205 0x2c004800705e6 0x8c01387f685e7 0x2bae1fc8c0c8fef))))) (q (q (q (q (w 0xcca606c2550ca9 0x2026e4c1f307e2 0x13d42814dd58d9a 0x1c2a5856d1062) (w 0x32d2703c00b0012 0x13d44184cb587be 0x2c00480070a92 0x38361d983949c17)) (q (w 0x197c707c5e71bc1 0x1d441f788d305b2 0x382c1f7812a9c23 0x233c02a8e110ea2) (w 0x1af400c84cd09a6 0x1b2c00580071096 0x20436388e30012 0x382e1ae831291c7))) (q (q (w 0xbcc01280271751 0x38461dc83949753 0x242fc82f30e2d 0x238c366800b0d92) (w 0x940138e0a91c7 0x167c3a84e0b85e6 0x2bac4714e1387f2 0x1d9c40883ae91c7)) (q (w 0x3856471874c9023 0x385470288e30e9d 0x1c705888a91c7 0x262702c00b0012) (w 0x382e183831f0266 0x382c70ac33b1b59 0xa4450587a711d6 0x32dc576837d06f6)))) (q (q (q (w 0x1fa43fa8a8d100a 0x30c45bb88a3113a 0x216447a83a50abe 0x2400388db1c0a) (w 0xb6445f88b90016 0x23cc46988cf07b6 0x37fc475429191c6 0x8c19b833b1186)) (q (w 0x8c4624b77804a 0xe946fc4025804a 0x10c5bb82d9159e 0x1c38f8365108e) (w 0xbd4479800b0012 0x24003888b0a3a 0x159c39548c58016 0x231470288ca9bf3))) (q (q (w 0x234c47188cf0522 0x14742c888d68523 0x2400384f51062 0xd9c01248c58016) (w 0xc245478bb4804b 0x237c56a8847038a 0x9442780b70bbe 0x1c0058ba910b2)) (q (w 0x381c39c48cb8012 0x1dc43f28307073e 0x2dc46587b917ea 0x21645bb8025109e) (w 0x24003800b1752 0x234c16c88c50a3a 0x1d2c0258ca4918b 0x1eac3ee85870132))))))) (q (q (q (q (q (q (w 0x32043b187651416 0xdf41bd81a1051a 0x13dc45f88b90036 0x1c5c2ee8bf514f6) (w 0xc7c18e80cd0196 0x2a3450c88050ee2 0xb6417987e50fda 0x118450547ed87b6)) (q (w 0x124c1c1828d04c2 0x142441c883f100a 0x1eac3ee84df0132 0x362c3b187650ef6) (w 0xc74066819b1902 0x22fc45c801b063e 0x2bd427c84f705b2 0xc1c1d083091b42))) (q (q (w 0x328c5fa428d85b2 0x19741468b931072 0xe7c39c87370a96 0xb6417987ed060e) (w 0x2c5d4885907b6 0x23cc6d68009000e 0x21644698daf11b6 0x233c47188c51752)) (q (w 0x240058291111e 0x2ea442c8e15000e 0x240058291111e 0x582146c8cf000e) (w 0x67c65c80cd0196 0x2fd43a5831f0a62 0x20e45468a191016 0x153427a8b931546)))) (q (q (q (w 0xb6445f88b90036 0x36b419d858507b6 0x216446288db051a 0x238c47988cf1752) (w 0x2c148888f11a6 0x1c44580070012 0xe5a065c00b0012 0x1d1c29983d5021a)) (q (w 0x33418f41618b0a 0x34fa146c3e3033f 0x5a43a342918756 0x1e1a0b4c3e3063e) (w 0x80431243a18d4a 0x124e34a8a5a88c3 0xd9426fc62d0fed 0x50c4738bed118e))) (q (q (w 0x1d9628e87228ec7 0x14223f6c55f11b6 0x232e45188c5907a 0x6433587ed0e56) (w 0x1c1b2862b0fee 0x1fb605b800b0012 0x237c3f6855d108d 0x23cc19d80b70ec6)) (q (w 0x306c42c82d111c6 0x2c01380cb11d6 0x1d8e4678009000e 0x178c05c80b11a81) (w 0x18042ae8d5d0bca 0x22e400d8339038a 0x923fbc2d1117e 0x157c46d80258a46))))) (q (q (q (q (w 0x19ac2fe870d1156 0x1fdc46384df0032 0x233c3b188c306ce 0x32c4758c1b10b2) (w 0x24003800b004e 0x236c01288c28ec7 0x1cac46f855f0fda 0x137c00c866b0286)) (q (w 0x2c004800706ca 0x17041f08dc08fdb 0x236c2af8cb70e56 0x2dc1d588c3004a) (w 0x71418483050172 0x22943f688470672 0x2bcc54688570fde 0x216c43188651472))) (q (q (w 0x22fc45c801b0ec6 0x238c47988cf05a2 0x32c4758c1b10b2 0x24003800b004e) (w 0x19743f885088037 0x2dc2dc45c18bba 0x2dc2e087168b73 0x306c42c82f31b5a)) (q (w 0x24003800b004e 0xee439c854b1936 0x2c00d888f11d6 0x6e06580070012) (w 0x32e3a38aed06e5 0x196a2e0c62b0e41 0x1b2c6ea476384aa 0x1fde2af8c308fdb)))) (q (q (q (w 0x140a45cc4e50dd5 0x1cba45fc4f50aaa 0x38242fe48cf8aaa 0x12be25784e691af) (w 0x237e16d84f91031 0xe7c1dc8a8511a5 0x239e154820291c7 0x1d5a53dc2a70405)) (q (w 0x36c56f4aed87fe 0x57c3a34af5869e 0x134c329415f82ba 0x18ac5964b778a82) (w 0x6c0118027165b 0x14242a587348047 0x197467288590606 0x31ac300888f0bfa))) (q (q (w 0xcdc179862d0032 0x212c2ef8a9915e6 0x2c00380090046 0x2ea61798ce4804f) (w 0x2ed619f80db1185 0x20604085ab0ea1 0xcb40f9832f01c2 0x328e00d833705e6)) (q (w 0x329623e86b30ca5 0x23ac19b80270e39 0x32e45da88469973 0x216400d82f3065e) (w 0x1c00583371752 0x9402b4bb58012 0x9c423833f1186 0xcdc5d488590e3a)))))) (q (q (q (q (q (w 0x1cfc00480070016 0x23ac00d83e911a6 0x7cc0404025976a 0xcdc17983f5065a) (w 0x1fb447340278036 0x37bc013874f0012 0xcdc17983f5065a 0x5f43a840818036)) (q (w 0x213c19f88c7004e 0x23cc1fa832f0102 0x216400d82f3004a 0x1c00583371752) (w 0x328c46340258012 0x2ea442c884f067e 0xfd400480070016 0xcbc06d801b066e))) (q (q (w 0xcdc00d82f307ea 0x6c2908d1a804f 0x1fb647583370103 0x212c00c869718ad) (w 0xcfc463802309be 0x9c47987ed109e 0x21640128869115e 0x2400388eb1752)) (q (w 0xcdc00d82f30016 0x9e2238458804b 0x1d12179c1d90461 0x20446147ed8d42) (w 0x2ea442c87110b72 0x230e00480070016 0x1802463c71d11d5 0x15760e2855d0e1e)))) (q (q (q (w 0x1c444478ae9060d 0x1424282854b0abe 0x1fbc040884f016e 0x216443188650ee2) (w 0x24003800b1752 0x1cd46dc857a8103 0x197464d88d305a6 0x20463585fd111e)) (q (w 0x137c42580190bbe 0x230402a80590046 0x2ea442c801b0632 0x236c00480070016) (w 0x2c43378a1a8047 0x15746ae80190172 0x2c00480071642 0x223c471873880ab))) (q (q (w 0x1fbc280854b0abe 0x15443188650ee2 0x8c42381c51186 0x1c0058ba910b2) (w 0x9465488db0012 0x24003888b118e 0xfd465f40238016 0x1560a18018804b)) (q (w 0x222a02cc0e10669 0x2c004800706a2 0x9a003c0230036 0x2bcc3004009807a) (w 0x6e21f851a8017 0x175a011caa70ab9 0x12bc22c40278de2 0x3032040c03d1b36))))) (q (q (q (q (w 0x29a226fc5ef0d8a 0x18b439146f1961a 0x230e05b80229183 0xc22463c34d0665) (w 0x2112469c1bf05aa 0xb4416988911486 0x1c01c8037059e 0xd341f48ce091b7)) (q (w 0x70c0de8a1c91c7 0x78414a860c91cf 0x23ae0038c54852b 0x107418882e30811) (w 0xd7439c815302ae 0xdc03b888b14de 0x1c1e880750072 0x23ce003881b142e))) (q (q (w 0xc4418a835f03a5 0x290e2ef8a3a9437 0xb8c48f86c11096 0x20c45b58a1b059e) (w 0x23cc39c8a3102ae 0x1a0432e807700f2 0x1c40d8a1707a2 0x1b0431248319116)) (q (w 0x12c467f48f38bde 0xf2441d84228963 0x55c39c491f800e 0x1cdc0038b0f125e) (w 0xf2448f82cb0592 0x534096491f9036 0x2a9e0a9819894d3 0x247c586c35d1115)))) (q (q (q (w 0x2c863428736923f 0x2dae1e481530e71 0xf245b58b0d0845 0x30c07e8cfc9753) (w 0x129c345827f062e 0x2ea4663891f0e6e 0xf2458684231036 0x3f61e48739000e)) (q (w 0x9ec586c4a70d15 0xf243e987371062 0x4aa07ec0fd123e 0xce41f348318296) (w 0x5640a6839887cf 0x28be0038a2e923f 0x28aa50bc007142d 0x1c0304a2b800e))) (q (q (w 0x28c60038a3080c3 0x2aba5aec00716b9 0x1c5874aaf800e 0x2d9e0038b66961f) (w 0x3322566c0071599 0x1c5af4ba9800e 0x2ed60038cd696bf 0x343241dc0071075)) (q (w 0x1c47d4c55800e 0xee003803a91f7 0xe262bc00719f9 0x1c03c4039800e) (w 0xde003803680f3 0x340203ac00700e9 0x1c03b4ca3800e 0x1a26003868880ef)))))))) (q (q (q (q (q (q (q (w 0x34ca65cc0071a05 0x1c6ce4cc9800e 0x248e003892299af 0x345a5acc00716b1) (w 0x1c5f14ce1800e 0x331e0038cc697c7 0x1b7a483c007120d 0x1c6f646df800e)) (q (w 0x8bc38c822a800f 0x1832672c091011a 0x19742ef8691164e 0x81c0d887a8964f) (w 0x18ac038874f07ea 0x18b402880530d16 0x764315894f164e 0x44006884e964f))) (q (q (w 0x150a67ec933001e 0x1a445a34cff9be2 0x2d1e1ed8a13063a 0x1c2a680c0210c09) (w 0x444484d038596 0x343649f800f001a 0x1d4268bc6cd1915 0x4ec3c44d1b87f2)) (q (w 0x35942dd85bd09b2 0x34fe33a85fc9a67 0x18a46a0c1f50c3d 0x1fa46f186009b3b) (w 0xf4439c4dad8652 0xf0c5874daf942e 0x1cda6dcc7390e6a 0x15dc5af8b0f0782)))) (q (q (q (w 0x13ec6b84dc19b72 0x129c0ac80609ae3 0x1eee3dd88b49bab 0x1dea6f1c5fb1031) (w 0x1cac39786710752 0x37be3158a949bdb 0x2242144c289179d 0x1825e7c2ef05e2)) (q (w 0x19626f8c3bb077a 0x540614e0584ae 0xcc453d832e9c0f 0x271c6b089be94f7) (w 0x197c3204e09934e 0x18b41aa871c9c17 0x385e1e68a169c2b 0x106270cc2cb0e05))) (q (q (w 0x6bc0a381d3043e 0xc5c1968395072e 0x386e02d83e9068a 0xfa470d81491429) (w 0x387617187169c37 0x314270fcc990401 0x31463a385830b0a 0x314445884f50f6d)) (q (w 0x34e44b1893f05a2 0x4a41ea83ef07d2 0xe944a183950736 0xe7c038806f00e6) (w 0x257a628c7150bba 0x29441cf8c510e72 0x17bc038825b064e 0x24fa528c0510be6))))) (q (q (q (q (w 0x307e16882d3183e 0x24dc1b2862d0465 0x24404681d903c6 0x388628e857e98a3) (w 0x1d3a711c33917a5 0x14c34586470816 0x1c7c39a80510db6 0x24da205c3270e72)) (q (w 0xd941b5893f07ce 0xd746d583d3186e 0x1d3c309894f0cd6 0x144027807317ca) (w 0x23dc041807100de 0x102c4af871f0e36 0x2440478b948c27 0x22244878b959286))) (q (q (w 0x102c4af871f066e 0x102e38f8beb0c26 0x24432e86651859 0x157c5c446138126) (w 0x2f962ee86131113 0x255c5f2832512bd 0x102e2bf894b0816 0x111442d8a8d1925)) (q (w 0x317c32e8b330bfa 0x253c19385dd0e6a 0x2f96205896314da 0x14245ba84471741) (w 0x1dc45ed85eb0c16 0x24dc42d886314c6 0x2faa5d0c55f0c5a 0x1a445d08601038a)))) (q (q (q (w 0x197433b86750e0e 0x24dc5f2895f1112 0x244536862d129e 0x1c6c38f85dd0126) (w 0x2e5a5edc57f1296 0x13945cbc6e31bce 0x50c4a785ef12a6 0x15fc4a585dd0cd6)) (q (w 0x258c5ed895718f2 0x34143714be58816 0x252c2ee8beb89ca 0x102c4b18c790afe) (w 0x2f944af87350cba 0x102e5ed8957064e 0x157c4408ad11881 0x2a2c4b1457f9492))) (q (q (w 0x7641038b0701be 0x17d440d81d719ca 0x102c03880510bee 0x1a2c39a481b929e) (w 0xc9c02880531036 0x2c6c185481b8db6 0x24dc40d85ef14a2 0x115c6cd895f088a)) (q (w 0x14744a584e50abe 0x142438884f51a72 0x1bc03980b70a0a 0x216c53182f500e2) (w 0x1fbc43188290ee2 0x24ca40dc40b10ca 0x206e205881b0a42 0x29264a98b1b1875)))))) (q (q (q (q (q (w 0x31ac32e873512bd 0x29242f7894f0bfa 0x102c19385dd1036 0x19ac538895e9037) (w 0x22243e9895e9493 0x24ec19385dd1492 0x102c28e894b1036 0x252c5c887429037)) (q (w 0x17fc42d851d151a 0x120c5c689630d22 0x254c58d8a73173a 0x14c2f785f10c4e) (w 0x102c19385dd00e6 0x2f0a524c81b12ae 0x2e34444895f064a 0x244038807312a6))) (q (q (w 0x206c4ab85dd0126 0x102c28e894b1492 0x244323870a94a3 0x191e40d89570126) (w 0x197433c888912bd 0x252c52886470e0a 0x177404980910a3a 0x191e40d89570816)) (q (w 0x142431f80b51265 0x2e84458883d0a42 0x157c33b86750e86 0x14744a588891722) (w 0x19444b1873512be 0x22f434886b10dde 0xc9c2ee88f70106 0x24dc2058a49129e)))) (q (q (q (w 0x206c4ab86470c5a 0x257c4448bc08107 0x20c383865d0cf2 0x102c2ee80930122) (w 0x2e42041c81b12ae 0x1a843a1864108be 0x1974346832512c6 0xc9c2ee805100a6)) (q (w 0x29244a7881b12ae 0x102c28e894b12a6 0x257c33288888c7f 0x29544a5863f112a) (w 0x180442d851d151a 0x177404189531636 0x155439540838816 0x18fe3358b888817))) (q (q (w 0x1caa063c101018d 0x19942ff41018cea 0x20e041895a8c8f 0xcba328c1290735) (w 0x10fa111c3350446 0x61c2de46ef886e 0xc4c04f8acc9037 0x22f605b875a912b)) (q (w 0x150247bce2112b5 0x1aac3a24a4988fe 0x29ce1a68c6094a3 0x19cc39682650dc9) (w 0x2e461f08744971b 0x1adc4354b9d8d3e 0xcca435c0930122 0x1c825d0c32f1a5a))))) (q (q (q (q (w 0x27c0624bc186ae 0x234027810b0212 0x15a4397404f811e 0x2f0e21a843e8217) (w 0x2f6e34b8bf112ad 0x74a5f2c66f0ef5 0x189c62e4bf1834e 0x2c42616c66b12ae)) (q (w 0x19744444b1185c2 0x2f6c4ab895f0e0e 0x24c04886910d2e 0x24e2ef88f71296) (w 0xe7c5edcc250e89 0x23c210842307aa 0x29946474c3b8122 0xb440e28c511816))) (q (q (w 0x36ac49f89371266 0xd741a8836506ce 0x157c4ab8c3b066e 0x1c403780730286) (w 0x299604988f71296 0x31441688a2d191d 0x28b619b8351127e 0x24dc601833f16e9)) (q (w 0xee420483191c2a 0x10842118c1f073e 0x1cfc048808f145a 0x36ac5d980930bbe) (w 0x1bc532895f14e2 0x2faa516c07300e2 0x24c2ef83271a52 0x23dc4a58a6512be)))) (q (q (q (w 0x16e2049ca2d12ae 0xd9c49f893305a2 0x23dc4a5833706a2 0xee409c8942945b) (w 0x2440478a2d0846 0x1bc5388dab0e7e 0x2b5449b807300e2 0x1c72532c093129e)) (q (w 0x24dc5328627145a 0x1cc5388ad51b56 0x24c4a7807100de 0x29966578500945b) (w 0x2dd64518329107a 0x257c616855f0e56 0x252c049894f145a 0x3614071409391ee))) (q (q (w 0x1f241904a2d94fa 0x24e049895a8f93 0x2ece3a28293191d 0xee439e4c1f8d56) (w 0x24dc56a895a9877 0x2ba44af4c51867a 0x2ba60e288ef150a 0x13942f0865f172d)) (q (w 0x1b044ab8953172f 0x23dc4a586910d6e 0x256a62ec09312c6 0x209422d803d1832) (w 0x317431284450c3e 0x252c27281d90106 0x318c3764c1991ee 0x2bcc4a985e10cbe))))))) (q (q (q (q (q (q (w 0x139401e845b1046 0x317e47b894b12ae 0x1394376820b0c09 0x18ac49b88f71296) (w 0x82e0ec80830c3e 0x1974616838512bd 0x317c105809312c6 0xf422d882315e6)) (q (w 0x111430f862b126e 0x7640418c5d0c4a 0x220c47b894b09ca 0x82e4ad89571832) (w 0x187c105862712b5 0x82e0ec808318ba 0x24c4b1886b12b5 0x33606680f2870b))) (q (q (w 0xf40e28acb15d1 0x29c456a8dab126e 0xc9c038806f00e6 0x30dc49f8c510416) (w 0x3ce049896312b6 0x21ae3f28a191a29 0x189458d8abd0ca9 0x116c49d844515f2)) (q (w 0x1c401e8ae90432 0x139410583270106 0x314447b894b12ae 0x258c4ad8c37127e) (w 0xe14029868f0126 0x313c4a180f300a2 0x228c19487cd104a 0x2be4211839f0e5a)))) (q (q (q (w 0x21ac574893b06ba 0xfbc4a180f312be 0xc9c048808f07aa 0x30dc49f8c510416) (w 0x2b5449b809312c6 0x2c0c626405192b6 0x254c1ae8dab038a 0x1bc0398dfd0842)) (q (w 0x258c048808f00e2 0x14e56a89370126 0x250c61680f312bd 0xf402983ef00a2) (w 0x24fc6288ad5126e 0x82c0498963186e 0x1464ad838512ae 0xc82029c55f0c7d))) (q (q (w 0x19ac532408385a2 0x69c566408f8abe 0x24fc19d8daa81e7 0x1bc0398c370792) (w 0x4c079420b80e2 0x1c74593822a81e7 0x17f2046c091011a 0x1444a780918bbe)) (q (w 0xc9c10cc7350cba 0xe14634895e870b 0xe16028894f0bbe 0x258c4af86130bf9) (w 0x1444a785df0126 0xc9c10c838512ae 0xe161f7874e8433 0x6e449b83650119))))) (q (q (q (q (w 0x250c62c8a8517a6 0xf241dc8c371b56 0x253c038806f00e6 0x86443287ef00a2) (w 0x1ce4105839f0cba 0x24c4b183270e6a 0x19ac1f3405192b6 0x19ac3098956811b)) (q (w 0x862105c09312c6 0x1444af820b1b7a 0x36ac1d28b948417 0x1cc105839f1866) (w 0x24c4b1807100de 0x146028895f12b6 0xcb2037c0130189 0x2bcc532407183de))) (q (q (w 0x95c32a40739532 0x82e05683168127 0x2a1210cc1a903a5 0xce40e28d5d151e) (w 0xf9e0288bd6864f 0x256c0288c151265 0x24cc1b3804e88b7 0x256c1f3845b00a2)) (q (w 0x1462ef8888809f 0x1cb21f3c1b10401 0x161c58a445b874a 0x2dc19d83068c27) (w 0x242e1d2890a91ef 0x2b3444a801314f5 0x2b2c605493385c2 0xd241984937807a)))) (q (q (q (w 0x16ea49dc2e101b6 0x34ca49fc5850a9e 0x1cbc2de826d02be 0xe7c05683109287) (w 0x253e1ed8d149297 0x210a4a9cc650659 0x3c66b49578f46 0x257e0278afa92b7)) (q (w 0x34008800f11f5 0x444254963809e 0x2996027800f001a 0x3492538c5ef1a3d) (w 0x13245e14a85814a 0x2af61508abc9597 0x37220d1c2630345 0x17dc7024263869a))) (q (q (w 0x7ee2f981fa95d3 0x3672258c08b0961 0x179c5df4afb8d76 0x2c9e2f08e0a9637) (w 0x311a46ec8dd1299 0x1cfc02b494d810e 0x4e617a8138972b 0x10a473c02111cd)) (q (w 0x177c5c440438e7e 0x15e402e857c9713 0x1b3c03f86d08af3 0x1b3e176891a8afb) (w 0x33b2368c6691799 0xbd45ca491b8c6e 0x4e639f8138972b 0x10a2dcc33f0b71)))))) (q (q (q (q (q (w 0xb645a340438412 0x256e027895a968f 0x5ec5294bbf8552 0x44006888e9787) (w 0x17625e6c04f001e 0xaac3694bd7832e 0x30b61b3841c9833 0xaac36383f91799)) (q (w 0x1d3a619c7510e9a 0x1b1c3a64c378d92 0x322a627c5ab188f 0x101461b4c518d92) (w 0x31760f9832c986f 0x15040a684a30b01 0x13c262fc4410a92 0x1602278c4c1092a))) (q (q (w 0x15242a0814d093e 0x6fc50f44f189e2 0x177c31f4a1f89ee 0x157c2aa89c898c7) (w 0x13c006890698d3 0x31ae63389e4920f 0x13c3a88bc30e99 0x322e052812a98f3)) (q (w 0x1602649c66b1381 0x5340954cd780b6 0x25fa672c5490a82 0x7144c04917922e) (w 0x269c486808c99db 0x27044c089bd1282 0x34166fa872a811b 0x264a68fc4990905)))) (q (q (q (w 0x33aa692c99505b2 0x12e45c04ceb8bc2 0x1d1c3a18531052e 0x187a5c0ca8d1016) (w 0x22bc3a54d298c4e 0x36761ed8d2d9032 0x22226dec51d0a25 0x190a444c6650bc2)) (q (w 0x197442e4dc9846e 0x38160f98b6e9beb 0x17240ca8ba90e0d 0x50c4cf4e0b809e) (w 0x389602b89949c43 0x1d2713c4ef0ba1 0x1c3445540d381a6 0xc8a715c63f1c53))) (q (q (w 0x284a716c3db05b2 0x13046d14e2f915e 0x38ce0bd80aa9c63 0x1cea71ac0dd00e9) (w 0xb242758b5f155e 0x38de02787030e02 0x1d442e3c5c7083d 0x38ee3ea877a9c73)) (q (w 0x1d5a645c1751915 0xbbc42c4e3d8d9a 0x37c19a4e3f85e2 0x390e08d85429c83) (w 0x391600b847b04b5 0x391e26484350901 0x1c7a460c3651181 0x55c1884e4986ca))))) (q (q (q (q (w 0x13c6d787349c97 0x17dc15182589b5f 0x2112726c6530cae 0x13c007800d0022) (w 0x194c15282589c9f 0x30146474e518cb2 0x80272ac7491ca7 0x1e1c1d84e578552)) (q (w 0x12f40b38265027e 0xa5410a83050612 0x323c307831d0642 0x298c50c87730fde) (w 0x714300885b10ca 0x99619c81e30bbe 0x322a14acb03150d 0x2a2c2a08321829a))) (q (q (w 0x187a1d8c4cd0a92 0x13c19886211786 0x13c0088dc4897b 0x13c50b86548ee7) (w 0x2f0e2af8b8e9607 0x3716060835b125d 0x3966140827f062d 0x13ba6f8c04f1be1)) (q (w 0x17662ea85d9093e 0x396e4d581e313ad 0x16ac0078d0f1115 0x2e22687c04f0b5a) (w 0x16ac0064e5d8cca 0x343e0278d0f0b5a 0x370e02780111b85 0x1cdc72fc27f0629)))) (q (q (q (w 0x358a730c04f000e 0x9f40eb4e6386a6 0x191e2f086469ccb 0x44007803b0c45) (w 0x399e027895b001a 0xe6c1ca817714d1 0x39a6136881094d3 0x285a517c04f145d)) (q (w 0x13c5154a17809e 0x18602780609457 0x102529c04f14a5 0x13c5184041809e) (w 0x2d760278b5c9463 0x2da2557c04f155d 0x13c5874b69809e 0x2d9e0278b66961f))) (q (q (w 0x2ea244bc04f112d 0x13c5af4ba9809e 0x2ed60278bb496bf 0x32008c04f0021) (w 0x13c007400d809e 0x328e0278ca2801f 0x32e2344c04f0d11 0x13c6644cb9809e)) (q (w 0x248e02789229993 0x33825acc04f16b1 0x13c5f14ce1809e 0x331e0278cc697c7) (w 0x1a36fc04f0dbd 0x13c4754007809e 0x36e60278db891d7 0x37526e0c04f1b81))))))))) (q (q (q (q (q (q (q (q (w 0x13c70b4dd5809e 0x34606889dc809f 0x385e35986b50019 0x182735c4630f11) (w 0x1821e1c3c30782 0x1d3a736c3b7076a 0x94c0074e6f8d9a 0x1edc1b8864284a7)) (q (w 0xdc645888af10ea 0x1ce439a8683000d 0x39ce0e6830e9ce3 0x1db6350876d1761) (w 0x2c363e9827f1619 0xb7c1d483a71439 0xdfe1c1837f05ba 0x331250eca8f11dd))) (q (q (w 0x18c45a04cc58782 0x48423b80609683 0x18273ac5430a82 0xcc21e2c3c7078a) (w 0x3041884e7783ee 0x39ee1fc874e9cf3 0xe8273ec6291a05 0x6dc12c43a18d4e)) (q (w 0x18273fc6570ca6 0x106c20e82c502a6 0x19e412d4e8186ca 0xe5c14c82ef059a) (w 0x9ec030814d123e 0x15b40964e83894e 0xe54648816d05e2 0xd9c03082750732)))) (q (q (q (w 0x3a0c20f841b02a6 0xa6c166416d894e 0x2bf657e85be9d07 0x3a1636586cd120d) (w 0x22a2743c2770599 0x16c0e948a98f46 0xda744cacd0186 0x3172745c5f30be2)) (q (w 0x1172746c2e1068e 0x30a257c459095e 0x248c28d4e8f82ae 0x3401d4e9183fe) (w 0x3182749c45108a6 0xe5274ac2e1068e 0x11fc7284dc99b92 0x1f063e0877e9d2f))) (q (q (w 0x3a6636286c3120d 0xcc274dc00f1d25 0xb841a283f1120e 0x146a74ec3f312be) (w 0x444434e9f81be 0xa743834ea1801a 0x3a9625e8a729d47 0x3a92753c0df1d15)) (q (w 0x3aa60fb834d0c52 0x3a6a755c3e9072d 0x3a6e22983f307e2 0x162756cbbf0c41) (w 0x366401b4059880e 0x390474284079d16 0xea02cc059066a 0x11fc3294e8588a2))))) (q (q (q (q (w 0x3ac60f983329d5f 0x32b2759c0410455 0x1afc3a74eb5874a 0x36c1a783329d6f) (w 0x116c2c7837c9d73 0x7fc7204ebb874a 0x7ea720c2ed001a 0x7fc19a80590a22)) (q (w 0xbac742862480b3 0x39040ff80590e2a 0x256a02cc5ad0b56 0x802720c5ad0b56) (w 0x4446a24ebd854e 0x3afe06a851a9a8b 0x146a760c1d1062d 0x1c541894ec381ba))) (q (q (w 0x3b1e16f8bf49d8b 0x39e603083c51cf1 0x1402590c3cf1641 0x18041088509143e) (w 0x287e1f884208423 0x3c7504ec9857e 0x3b2e1ac83169d43 0xf5e1eb83d91415)) (q (w 0xf6602e805f07a5 0x3b3632f85e11bc1 0x3b3e0bd81750739 0x1c5a768c5a10a81) (w 0xb141414ed38be6 0x27943b689ec9dab 0x78c72a4ed793f2 0x268c16882649db3)))) (q (q (q (w 0x25744f4898f136a 0xd7c18742659252 0x39ce1af8e729db7 0x27ba76ec1e30ed9) (w 0x2c4c48d4db59b6a 0x279c4fd87ed1dbf 0x33ac4fd4ee193de 0x7144c44ceb93de)) (q (w 0x2d54300891b133a 0x3b961a2830e9dc7 0x2abc39e4ee7878a 0x396e72d89849dd3) (w 0x312775c5e70c19 0x3160838109029e 0x2caa083c3a5064d 0x15c4e2432785a6))) (q (q (w 0x3bbe0a4812a9ddb 0x26f4778c1431381 0x3bb67768057138e 0x3bce0bf81770a89) (w 0x216c546874713f9 0x3bde02189a09deb 0x3be615582a30ca9 0x27da77dc3eb001d)) (q (w 0x3bf667489f10cbe 0x1c1a591c03d1645 0x544814eff893a 0x27d2780c0290886) (w 0x1444f04f038286 0x3c164ff89eb19ee 0x1c4a783cce90e59 0x3bba595cb2b0f7a)))))) (q (q (q (q (q (w 0x3c042a34eef8142 0x14a780c44100f6 0x27fc4fc89e10bc2 0xd1445d4f0993e6) (w 0x34481843c9e17 0x11042a3443d8022 0x240c768843c9207 0x2d3a21ec4411de6)) (q (w 0x3c0421e490385c2 0x33ae77a8cea887b 0x289a21ec3eb0879 0x346e14a2783c6) (w 0xa476880109b87 0x10f621e84411de6 0x1182220c8af0e8d 0x1a844f444618c56))) (q (q (w 0x3462b4ed193e2 0x2652779c5a10022 0xb841894ced99da 0x3c0674285169deb) (w 0xcc2786c6a10e95 0xdf244ac2e1112a 0x3c3e4e189a105a6 0x27644d58a271309)) (q (w 0x2692513c9db13ae 0x3ad64f989f91d6a 0x2692788cc8b0a89 0x3bdc4c645b78b6e) (w 0x258a77bc9c313fa 0x38244c04f138daa 0x3ad44ff4e09937a 0x14845424eb5938e)))) (q (q (q (w 0x3aea78ac51b0a26 0x15fc4f04ebb85a6 0x27cc4ff89f913d6 0x27a46b0898e8aff) (w 0x1fb278bc9f1136a 0x344c7264f19980a 0x3c0c4f34d138556 0x182781c9fd13f6)) (q (w 0x337c0064f1b9ada 0x3c76251844299bf 0x18945aa443d887a 0x1fc2044f1f8bba) (w 0x3c8e1a283109e43 0x3c2a751c2ab1d45 0xb847734f0b85c2 0x3c96155874c9dcf))) (q (q (w 0x3c82793c3471de9 0x56418a4f2180fa 0x1d144fe4f2982ae 0x315a795c89d151a) (w 0x182796c2e505ce 0xb9c0614f2f8ade 0x2682798c30f062e 0x1b5a799c9c31862)) (q (w 0x3cd629c865309a6 0x3bca79bc17b120d 0x4a44454ef3801e 0xbc41778c569e73) (w 0x93c32c4f3b8e2e 0xa8c14e82829e7b 0x279435089ec9e7f 0x1a5c34a89e29e83))))) (q (q (q (q (w 0x324420f4f419e82 0x3d1616187069e87 0x26d27a3c1c51345 0x33aa7a4c9c507b6) (w 0x27f44e189b307b6 0x339c5898b9a99d7 0x27bc4fd89b30cca 0x31646924b139386)) (q (w 0x1846d2807498b3 0x195208dc11b024a 0x34962fb825384a6 0x2a9a7a5c3a50701) (w 0x3d3620f841b06b6 0x267a092c12500e9 0x46a7a7c9c11862 0x96208dc07b0dae))) (q (q (w 0x3a827a8c65700fe 0x2f34532800f00aa 0x339c4d64055801a 0x339c4e04f53937a) (w 0x3d567a986971362 0x3d5e32982a50cb1 0xda7acc55f13ad 0x7ec47d4f5b813e)) (q (w 0xb644d941fb92c6 0x7263e081c89ebb 0x106c20f83631921 0x3d7e69e89488f83) (w 0x90a666c14b1999 0x90e1c0837d051e 0x99e37582670dc5 0x1f408d85a50a85)))) (q (q (q (w 0xe060a58c728237 0xc3a13cc27907a5 0x231a1a3c2e1068e 0xa0a7b0c0370072) (w 0x3d8e12482bb8576 0x107a5bbc47d16ed 0x1d0a114c41d0452 0x157c4dd4f559eaa)) (q (w 0x29401b4f65938a 0x26fc09c899c814b 0x3da633086e49ecf 0x241a7b5c5910a81) (w 0x341c5a840d781ae 0x5e46394f6d869e 0xd840614c738a8e 0x27a21b0c315061e))) (q (q (w 0x157c4ed4f599eb2 0x6b445d4f6f93ee 0xb841a58ef50e2e 0x41e33581069ee3) (w 0x2be2046c08d1329 0x3c4428a4f738a46 0x3d5c5bb8c269e23 0x27842ef8052984f)) (q (w 0x27fc4f58f7593f2 0x3de60ff832c9eef 0x1dc03c807500a9 0x194c7ab86d69ef7) (w 0x2eee5dd891a9efb 0x27fa7bfc2570739 0x3c4a7c0c9f70d2a 0x3e0e03b807900ea))))))) (q (q (q (q (q (q (w 0x3e0a7a3cf47131d 0x134c3124f8585de 0xbbc38b4f87899e 0x222a7c5c5f31f13) (w 0xbc438b4f8d947a 0x27bc5dd89fa9f1f 0x3e4e35f8f449f23 0x3e427cacf410e85)) (q (w 0xbbc7bf4f91873e 0x32561778c949eff 0x1db276ecedd1121 0x3d5c008476d9cb6) (w 0x1825bbc17916ee 0x3bfe12382a51dfe 0x3e5e26284d30e0d 0x168400882c10f81))) (q (q (w 0x2ddc7c88633087a 0x10c42a381790866 0x3e1a7c8c5910052 0x9bc1ca82e907ce) (w 0xa0a1f3c0111f2e 0x10cc1f382bd1dfe 0x441008f869f2f 0xa6c3124f99802e)) (q (w 0x18647cc86bb0e0e 0x10bc7cb8061093a 0x39b400b81d50866 0x151c0908629087a) (w 0x3e44014843102f2 0x3e5c24e8f449f2f 0x5e42d080110d76 0x12767c880290862)))) (q (q (q (w 0xf9e00b83e704b5 0xe541f382991dfd 0x127417183b30866 0x5e421e8f910c52) (w 0x10cc5bb85470242 0x26321f3c0290862 0x91c15d449d838a 0x16443e042bb876a)) (q (w 0x4421e8635057e 0xe2438b47c18b42 0x5e41f384330f82 0xf9e01484310a8e) (w 0x1f0615082a50c49 0x1a545f54eff84b6 0x30ec1f34f458bc2 0x10641a68cea87cf))) (q (q (w 0x42675c6330596 0x26827c8c41f0586 0x19941a28b9b143a 0x27ec4f7898d1626) (w 0x33ac31489fd1386 0x20c42c1841d066e 0x54678814702f2 0x10c42198b770a8e)) (q (w 0x287621e802907ce 0x51c41882290c69 0x10f450e801519e2 0x10c42a383e702f2) (w 0x1cf2114c5a30052 0x8a42a381791062 0xa4218801507ce 0xb2c1a684188453))))) (q (q (q (q (w 0x28762f089f087cf 0xa421882290a81 0x5451685168453 0xa42188179085e) (w 0x324420e41798452 0x1c5c1c487190a42 0x10c421e854702f2 0x164411480290866)) (q (w 0x110c02e884c82f3 0xa400a843102f2 0x8a6161841e82f3 0xa661ca82990835) (w 0x350c5cd8d5d1311 0xa6221ec329085f 0x213617183b306ba 0x276221ec43d1145))) (q (q (w 0x3d144ef4a2d8abe 0x157c4d54b1393e2 0x277c2dc897899d7 0x16540084cf1931e) (w 0x134c36a4d438b26 0x16842d280109e8b 0x3bf458989f69f2f 0x33c667889a29627)) (q (w 0xa421881790a81 0x10c642b876e82f3 0x3b5a7ccce6d0731 0x262c4f289b103c6) (w 0xec01b85189daf 0x3e762e6841e9f37 0x15220bccf1d02f1 0x28527cfc011024e)))) (q (q (q (w 0x78c49b4fa18252 0x26aa49bc33905a2 0x3e8e4c289d91ac2 0xada66bc05f19ad) (w 0x1e1a15bc7870fbe 0x250c5d547df8d56 0x23844f889d90abe 0x1d0c14b8f5f123a)) (q (w 0xeac39749438e8e 0x8a61f582289f4b 0x3e9e00889070035 0x2f5a7d4cacb0a35) (w 0x15ac7974bd78a3e 0x303635a8c0c9e5f 0x39e25e7c2e9179d 0x2b446564e7986b6))) (q (q (w 0x56424c85809f57 0x9cc1cb85491e5e 0x1827d6c129147a 0x150c2a0812108e6) (w 0x2cee59d87449f5f 0x10ec32984d11ef9 0xbc43284fb188fe 0x1af635e87068ca3)) (q (w 0x3ece1c784790a91 0x169c5234fb58022 0x291e1748eaa8b4f 0x121c0304eab9cda) (w 0xe94169837a9f6f 0x47e08f85429f73 0x3eee2b485670ef5 0x19027dec8771165)))))) (q (q (q (q (q (w 0x284c4d84fbf88be 0x3a741974fc19382 0x22bc1b88faa9f87 0x3eae0e2864686e3) (w 0x3f1617083450659 0x86276fcedf0e85 0x158c080421984e2 0x42e1d6810a8203)) (q (w 0x183a7e3c4770951 0x12a27e4c0330062 0x3f2e33d84770ad6 0x323a7e6c24f00c1) (w 0x22b20f0c1e10d56 0x5e47e548ad8bea 0x4847e64fcf8cf6 0x37c41718397072a))) (q (q (w 0xfac705841e9f9b 0x3c6a705c6b50586 0x15a46d34f1b9752 0x3f466e38d509b4f) (w 0x2eaa3b9c00d0ee5 0x19d469f8fd3940e 0x16046d28f8c9fab 0x282c514812f00c2)) (q (w 0x249447486910d56 0x36967e68c6512b2 0x3f4a574cae91e71 0x1b3a109c2130cee) (w 0x339c1ea89b3068a 0xbc47d64f398e8e 0x17dc17786889f1b 0x169412a800c8d13)))) (q (q (q (w 0xbc47d68ad9073a 0x17d47574fd38252 0x3b7a757c6891116 0x3b7e4f389ef0d42) (w 0xa0a7ebcf2f1ce9 0xeec163824f03a2 0x3f2e2758fca9fb3 0x37c40308195156d)) (q (w 0x3f6e0bc8fcb1fb2 0x11fc6528c0d1f3d 0x38cc0064c0d8bea 0x146a719c2f11f5a) (w 0x157c4464fad806e 0x3f7e0c88ab69fbb 0x3e6e7cd80d50a29 0xd8c7f0c1970845))) (q (q (w 0x173470b87069fc7 0x7422e4e178322 0xc5c66f80c29fcb 0xf147ef8fe31ec6) (w 0xb1c02d805f06b2 0x9341414cdf83a2 0x322c7d441cb8396 0x335c2a18541049b)) (q (w 0xc5c70b80c28507 0x385e1ac8ab71fc6 0x3a5a692c6b51a49 0x82a74bc0170bea) (w 0x3494007420b8372 0x3f7e2fb8ca51a4b 0x4d43ff4e439c86 0x1aac1c1837b0f02))))) (q (q (q (q (w 0x66c0ce8c8f0e82 0x1e0638884f90f7e 0x3cbc2eb81470a85 0x1cac22d8f64828f) (w 0x152c5f78e168fff 0x11dc574854897df 0x27742c385891b4a 0x2ba62c18c0d1fb6)) (q (w 0x111c3d684b708d9 0x20ac5fa82d70eb2 0x42c0df877b1b16 0x47c44544b78bbe) (w 0x47e7e580611c86 0x93c32881cb1115 0x1dec3ef87448f5b 0x161c2c48dc71fa2))) (q (q (w 0x222e33e8fd88fbf 0x6e4056839f0629 0x2b4430085090e5e 0x22c44578329107a) (w 0x157c028867715d2 0x177c7ed89dd1faa 0xb8c31989fb13ce 0x1447eb89dc95d3)) (q (w 0x160c4458ae90cba 0x2ba64fd863313ce 0x142428080b91749 0xb1c1da87ac9b4b) (w 0x8423d6cc0d0c66 0x2eca6e3caf31532 0x1aac6e38869115e 0x3b4085877b0f0e)))) (q (q (q (w 0x20f41084bb38bbe 0x2ecc33b88a30652 0x16247ea855f00a2 0x3f5a108c5df0b0e) (w 0x51c5d447ad8f5a 0x1eb40a3c6f90cfa 0x2ba44d0821113ba 0x256449288e90b06)) (q (w 0x337a3d6c9fb13ce 0x744163805b17de 0xdfc0b2878095d3 0x6746478741097e) (w 0xdfe3df84f70336 0x1edc2b482dd0391 0x34fc300837f0a02 0xca441e8bff100a))) (q (q (w 0x149c57488a3113a 0x249447485830412 0x18cc4f385df12b2 0xa0c12e82f51386) (w 0x1eb44fd858300b6 0x5e4797811e8393 0x18041bf8500823f 0x20f45ff880704bb)) (q (w 0x177c45888af0652 0x2ffc402825c8507 0x228c44e8329107a 0x14433b82830fbe) (w 0x9762ef8fd50abe 0x72408fce97023d 0xbd412e89dd0b06 0x279c4fd87ad1386)))))))) (q (q (q (q (q (q (q (w 0x824474892512b2 0x27740a385270c66 0x82429382f504ba 0x256449288e90b06) (w 0x270c4fd863313ce 0x36c408b41c98f5a 0x1edc404824302ca 0x12dc0df88391b16)) (q (w 0x18dc2ef89250a4e 0x1f543d282d3074a 0x256408588e90ef6 0x1fbc27f830a8507) (w 0x180442d886517ea 0x177c39785670506 0xa0e4e182d3074a 0x15a41bfc0b90a11))) (q (q (w 0x13dc0df87610efe 0x1edc69f860109f2 0xa0c4518329107a 0x25644e182d30bbe) (w 0x219a141c8e9124a 0xa0c25bc0ed0cee 0x177c3d681c91342 0x3caa0e4c9fb13ce)) (q (w 0x1dec6a887870d56 0x298c1498bb08507 0x12ec0b5885b06e6 0x1445998ee11236) (w 0x27ec3328959124a 0xa4e4f389ef0d42 0x1b463688a0701d9 0x72629381c90525)))) (q (q (q (w 0x106a149c4eb1f9d 0x1e061658359078a 0xbf428247ad8526 0xf547d08eae90cf) (w 0x2ece3a187470d22 0x39a25f7c5911fad 0x157c39785bd0276 0x22d442b8bef13ba)) (q (w 0x34fc2fe865d1766 0x25644748af315a2 0x222c1b582f50bbe 0x2ece7e98eae9117) (w 0x1a441ea8fcd0cf6 0x222c45787430e8e 0x2ba408f488b93f6 0x2b4765411f8b22))) (q (q (w 0x157c3978509073e 0x6e432e811f13ba 0x2a6456886010bfa 0x329208fc5df15e6) (w 0x1444ad85f50cba 0x3a3407081ef0072 0xb841118b6f13ba 0xf544d987ad1e72)) (q (w 0x47c457874719ce 0x47e4fd888b1386 0xb5c3b084470859 0x20ac6c5846d1032) (w 0x42c0df877b0efe 0x2b443008d3f01da 0x3aba111c5df15e6 0xf547e98591028e))))) (q (q (q (q (w 0x14432e8bb2828f 0xf544fd814713ba 0x8ac0f9895a828f 0x3c6c020827d09d2) (w 0x6540c8819700c2 0xb2c14984210836 0x20f41bf4293869a 0x30c433b88a30506)) (q (w 0x27747ea855f00a2 0x339c1ef89b30526 0x1a441ea81471386 0x88c45787430e8e) (w 0x177c436811f1342 0x24944ac89e713f6 0x724319852711d2 0xbac038411f8c6e))) (q (q (w 0x47c76f89fa80e3 0xd345a6411f8392 0x21c2e14147955e 0xb4c4cc41c98116) (w 0x1b3c7b042239376 0x2d7408f428380e2 0xf6c0a389b2823f 0x2e9c40c414787aa)) (q (w 0xa4e16981bf1b8e 0x8aa1bfcbf31f1d 0x30a216c35903a2 0x29e440c446d8026) (w 0xfac20f45c395e6 0x446ef47ad9cda 0x2ba652a885a9117 0xe5a5a6c2d317e9)))) (q (q (q (w 0x170c4344b6f8546 0x177c0e28d61174f 0x5fc0b94bb385a2 0x2fbe177839a82e7) (w 0x2fce6c58ec70eb1 0x9342a14ca58ef6 0x47c4fe424d98e6 0x108c0c98b0e823f)) (q (w 0x368c32b4cdf8e76 0x5441884da38e0e 0x1c47bd4db1829e 0x50c4ed4ddf8d9e) (w 0x390e17089529c2f 0x28c42b981d11e61 0x106a746c3590792 0xc3c1728207054e))) (q (q (w 0x744162842d1dce 0xd641e485711462 0x355669b8d549d5f 0x3b1e51882c50835) (w 0x18ba765c24f0ca1 0x35401b411f823e 0x3b862d1874c9dbf 0x30f62fb8c3d0ca9)) (q (w 0x2dde2fa847f16ed 0x152278dc1950bad 0x168c0bd81771f52 0x1afc202874e9e57) (w 0x1afc7958fa69e63 0x169e77085a70ea2 0x28b44f846bf8b46 0x47e35f811e9e73)))))) (q (q (q (q (q (w 0xdec099819d1949 0x19dc38884f706fa 0x180402885010a12 0x34fc44e8805107a) (w 0x157c39788a30652 0xe9471141338bbe 0x12642a44ca585b2 0x3e8658e8f4e9c47)) (q (w 0x2c72649cc930e55 0xc5a7e5c9e51eb2 0x37da7e6c359039a 0x1d5a6fbc00d001e) (w 0x179c6794fcf87ea 0x13441d84cf388be 0x1f403d86d28763 0x3f660e883469fa3))) (q (q (w 0x370a7edc14b00c1 0x18ba7f3c3f707f2 0xc842a4411f823e 0xec460c43218a82) (w 0x3fa619c89a09833 0x30663a68c190ea1 0x3fae2898acb0641 0x47c57bc51d15ee)) (q (w 0x3fbe00a80e29fdb 0x1226244883309cd 0x208a7f8cd9b17e6 0x764721400b8016) (w 0x16c66b824c9c87 0x26941ae892f0622 0x1cc4056839f074a 0x157c3b888a50a12)))) (q (q (q (w 0x33bc4f088631472 0x1afc31689c719ee 0x3fc44b7424d823e 0x6844c288d91376) (w 0x295c3218bab0a42 0x20a445285131762 0x11242238a6314aa 0x218c51c8033088a)) (q (w 0x1a8448d8b3310b6 0xcf43e74cef8cca 0x250a3e7c03d07b6 0x2a3442b88a50fbe) (w 0x180442d88631472 0x1f3c4d789330372 0x2be41ae85211a76 0x276402b82131faa))) (q (q (w 0x238448e89511312 0x93436d8cef137e 0x18b435f8fed16aa 0x390c5d8424d823e) (w 0x180442d8a8d14c6 0xd4402b89330372 0x25e23efc9ff1b0a 0x1f7c4da87cf1b0a)) (q (w 0x27c4768898f13fe 0x18b412689c513fe 0x3fb435f811f16aa 0x278c44489e8849b) (w 0x9367f6824d13ae 0x1c5c53d85f51eb5 0x1afe67182e11ee2 0x335c2c08159125d))))) (q (q (q (q (w 0xc842a18f5b08ee 0x317c28d8f15115a 0x28476247df99c6 0x74c74b8e510076) (w 0x15040a68cd71752 0x1afc3ef8acb0a92 0x25323efc35d19c6 0x1d1c5c285b902ba)) (q (w 0xca438885bd03c2 0x21b44298869115e 0x8446e3860114ce 0x57610985df1faa) (w 0x26ec7b2899519da 0x23444a08981121a 0x2cdc31687df00ae 0x1afa108c11f049a))) (q (q (w 0x3fac28a42138696 0x2b40dc8aa88d7f 0x14124a1c311061e 0x216c41c86010416) (w 0x82e4a182cf17ea 0x2fd4677c85b0c01 0x3b1619f8c029c87 0x8426a5c5231a95)) (q (w 0x18b43ef42119fda 0x15c3efc11f049a 0x27141268b370c5a 0x47c57b8211023e) (w 0xce43ed89b68423 0xe942dc8c0312f6 0x27843ef89a505a6 0x27fc4e3862d1322)))) (q (q (q (w 0x93459b82110bbe 0x84608f8af7023e 0x1f7e08f8af70fbd 0x18b43ef8af700ad) (w 0x47c1268b37137a 0x2b477a42118422 0x3bc44e3424d8372 0x3bc610886308fbf)) (q (w 0x1f41108eef1e4d 0x2b2c21f8a6f0a92 0x17d47bd8e9f01be 0x338c10882e10e2e) (w 0x39c1914eef823e 0x362c28485bd03ca 0x1dec41e87f510ae 0xea445888b50416))) (q (q (w 0x4cc33b8747073e 0xf6c16c8fd504ba 0x26c44ed89751712 0x239449089551ede) (w 0x39e2ef82f513f2 0x3bbc07381431eed 0x149c57b86bf0a42 0xd7c10482110fbe)) (q (w 0x276a073c11f1de2 0x9762bf814300a2 0x47c0738efd19f6 0xaac7d340e78422) (w 0x30643a68f2b189e 0x3cae1088ef58ea2 0xb6462240e781ce 0x3bbc57b89b513be))))))) (q (q (q (q (q (w 0x24a447689c505ea 0x27dc79589ff0d2e 0x47c10485df0422 0x11146de8b12988b) (w 0x3bc46228efd1666 0x39c4ff89f70d2e 0x39e108811f1e56 0x27ca594cb290c15)) (q (w 0x1a3a622cf410d26 0x333c7264eef894e 0xfc47d3847d0642 0x3bbc74b8ddf07e6) (w 0x47c1aa821119ae 0x333e08f8ef115ee 0x3cae17582ed1ef5 0x1334115829f0dad))) (q (q (w 0x6ac61e81b10cb2 0x29c7d441ab836a 0x1c5c0d58f7b1ca2 0x14840208eef1d2e) (w 0x3c8420e40a78d7e 0x53464886ef07a6 0x148419085490a36 0xafc21141ab8d7e)) (q (w 0x184553805502b2 0x11f456584991d86 0x3dec35f85210356 0x6ae7778e970bee) (w 0x146c37784d11ea1 0x29a0d8c5f70642 0x335c35f87190356 0x29e08f80e70422)))) (q (q (q (w 0x39e4fb869713fd 0x3bc46678fed014d 0x15fc12e8b128357 0x2bdc108825d9dfa) (w 0xda0d5c11f0356 0x2b2c2fb851b1d3e 0xc8652485410e2e 0x1bbe52482111e56)) (q (w 0x150c2a08acb1e29 0x232a667c11f187b 0x2df44cf8f4f016e 0x14c4f04e9f9ede) (w 0x1bba761c5df0286 0x2bdc108825d0356 0x29c66741ab823e 0x6ac778821104ba))) (q (q (w 0x84477a811f15ee 0xce419f8968814f 0xca441e808e8357 0x27a44f28fcb1146) (w 0x29c4eb8211011f 0x28c06140a79fda 0x2d4419c89ac8423 0x1bbe4cd8987121e)) (q (w 0x243e5908a311ce1 0x9fc72c8211061d 0x1f4c5188b410423 0x2d641ae8db30792) (w 0x47c053890f921e 0x333e5f589e09683 0x28c45a180ff1cb1 0x2d643e98e8d1d5e))))) (q (q (q (q (w 0x47c5a080ff86be 0x19745ac4b41814e 0x16e43888a669687 0x260467689bb12d6) (w 0x38962ef80571c4a 0x389272cca250a01 0x29c57b8be30a96 0x3a3608f87db1682)) (q (w 0x29c7468b5d13c9 0x28e45a185fc9d1b 0x2f8c2a58509107e 0xc640538b7d016e) (w 0x267c4f285df023e 0x2d0408f8e8d0c5a 0x2df602b89bc9687 0x6625a1cc091685))) (q (q (w 0xb14763842307e6 0x15cc2b88355155e 0x1f6c5f18c099462 0x2bdc08f8b43014e) (w 0x16e44bd47db823e 0x2df25a1c9a51322 0x152c2908e8d9c4a 0x1f6c5a08c3d0d7e)) (q (w 0x5c44af4b41823e 0x8ac757c4231e42 0x2abc162827f1d8e 0x104518857116b2) (w 0x30f435f87190a42 0x1f6c053811f1682 0x2abc52585408fb7 0x1f6c5a0cbd10ada)))) (q (q (q (w 0x37c53d47db814e 0x18c45ae80a697a3 0x3bc632f899c814f 0x29c3168ef50fb5) (w 0x127c38540a7823e 0x5640a984228fb7 0x3d46053871c9e57 0x16023edc4a70fb5)) (q (w 0x26aa795c7db1e56 0x26644c289d91766 0xd9c7464f5b93c2 0x152c7a8835d06ca) (w 0x3dde2ef8e589ee3 0x26d44c787cf12f1 0x1c861b487209fd7 0x5240614fed8a42))) (q (w 0x29c53a41498142 0x130434687009fe3 0xfc4483847d099a 0x322c02e805b199a) (w 0x30f4565851b01c2 0x3dc405385430a82 0x1917 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,139101912670389),(4,1477237307122982937),(5,22079619108),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1035949973911912598),(14,145138219417609),(17,369325959327064084),(18,17114603703),(19,72846599242925462586622112),(20,1614018),(21,106663500726279),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,1468229558850871362),(32,1245321),(33,8855247873136459685929),(38,15089778950057228369924),(39,139104127639741),(40,68726725337185),(41,68727060840545),(42,628949711139081997844359790750),(43,1144037462735388731),(44,77077802691065817855353007),(48,13691617436),(54,14942214005766452543494),(55,98966986522773),(56,855785096552456355),(57,27985281116),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,101561870416197144065417241),(65,11437233557519181594646),(70,594280738954618922648581677114),(71,9298240003519053348961),(72,23891640423),(73,8781713157805590405283),(75,11363460092572981239833),(76,1270064574820999191),(78,124824616366432827151122451),(82,106663500800151),(83,1049465171914481850),(84,128658296758419),(89,11363613216609780801565),(93,10182836931263069331474),(97,85772108734610),(98,65288783471741156182868104),(99,977382836045840533),(101,7748194934382456952470509958856710),(102,84626873656075871471214600),(103,1252017190694215698),(104,136354476015709),(105,873787398823288983),(107,927842140230459543),(113,819742003801809042),(115,9372081028500267327591),(118,208915598319661),(119,208915598368813),(121,6789217068525412442264),(126,1139517370500661394),(127,9335174024062783889577),(128,208915598680141),(131,4612194957624565211177),(133,208915598319645),(141,42207857228854686786692656955240497311),(143,136355080093915),(146,986394981894971547),(153,2535556245423290383498347410407428),(156,1080956278068961333),(161,69827377897575),(162,34897589212001704645165698500718249831840373325828),(163,626472622171467996877031989307),(164,10403119253),(174,172884213672599256100901230676213680357380),(175,210015244001311),(176,63477654977974575030106340879084773458),(180,115463853326510728799469599),(182,626472924255425520687281299624),(185,122608164405407),(188,129758010237125),(197,1297054836638056472),(198,1297089471455674396),(204,1008894837821505688),(207,93694038668630720082337817),(209,1342132618984276011),(210,128451984121095870547787811),(213,819738698890780713),(216,4787230567801868798350922930929836),(221,68726724984868),(224,14499577742229806120964),(228,193520556802065),(229,71335294173751263377039523),(233,94569275629730),(234,98967322140834),(235,98967590576290),(240,1612358492499599401),(244,10846928735012546469922),(245,10847144907794660253730),(246,14496292887),(253,589329282504779927391449628818),(256,819750800968704162),(257,1035923583082487970),(258,1035927981128999074),(259,1035927981531652258),(261,846777897162915922),(262,11437553315291949621270),(263,14094897809208430526543),(264,71635791616700342242345112),(265,9187537021075908370600),(268,11476992165),(273,1008908583192756275),(276,1085470876840091808),(284,1333096279584350225),(289,6369414459848786694579663816376346),(294,828762948897120277),(297,71939794188743397875146910),(302,76776087785534671074099303),(304,1342130966160039973),(305,100617059377302),(306,76170812957749643903467578),(307,1657386792661942317),(313,855786745484386458),(316,9298010295745849467036),(321,873802793664045225),(323,752757008528485587979675664392),(324,1720444884227596335),(326,93696436745360302324047897),(328,1711436585461260333),(329,567607273034655638550146718123665035149316),(330,3800281503305839181832),(332,7010609527556261953711),(346,1369121227842879528),(347,277322144661395775843974905862),(348,1369155862660481064),(349,1062952328142102692),(358,1080961229026328744),(377,8560118005452407636007),(400,71032878404553448661377202),(402,140204713124081),(403,11585118262331840045082),(404,3449189),(419,846777347407683748),(432,75262569062031781012930706),(438,1139534415481471162),(439,118479416146543790858043398),(440,7768472397364624291697602515845179),(441,237713202851774099552966148102),(443,180327491051527),(444,1013428675696337044),(447,128658297020563),(448,851282596168188059),(450,17114710203),(464,117572721930475793989894150),(472,9408915959963302092986),(481,139101912670395),(482,13691756725),(491,118477608298068373619736582),(492,1135019818724311220),(498,193137688850243785514731831302),(499,8892186430823579590816),(515,8781690601870007132306),(517,208915598770267),(533,855785096552505507),(534,6678514083336373452936),(535,1603410122285318252),(536,1932106369059242076),(542,1716000112969580652),(543,126457663250626),(544,228706942173246),(545,1671365),(549,1085496718316355754),(554,131956429430990),(557,1711436585125765173),(560,5050909321196418182810300444950690),(566,89620667891861),(580,14315177857138872139851),(585,1630372891680661546),(590,136350716567589),(599,12397689259789690437640),(600,14462675240287337824262),(601,1333096279584350215),(603,68726053838893),(606,574474002033287802400930152614),(611,1085497268139319472),(623,1062978720179380399),(627,12396716473473078771788),(630,123159329751244),(631,131955422773452),(632,9298240000220385206481),(633,819753549076562071),(662,1558297154291458074),(680,104575662488404121520398365),(686,1603312257226579988),(700,138553499295962),(702,1144046262788374758),(703,76776087785534671074099326),(711,3121467),(723,1148550411567481051),(729,486442641329111076),(731,9372026982009962094644),(732,436878304268853273),(736,1121523315305283753),(737,229254751469604),(738,2924855),(739,8302039257394988941488),(743,72846488539943021856555169),(748,8855450587357031022752),(757,1612349146650714147),(758,231454378844210),(777,1720444883556900943),(780,15168135351),(797,180324604911641),(798,69826572542046),(799,68727060840540),(802,7343049350197241128486661276581930),(803,195721459228708),(808,986391685037899923),(835,138554573168874),(836,1071985916682657955),(862,9408924974858400030896),(863,1035949974784508090),(871,104465954168979),(872,68726657818669),(879,1013432523383169186),(887,5172583968451271806184921768968251),(888,4612100382032457539620),(905,237501088940082),(912,1121523865060974745),(914,136904768684185),(916,1751954682080706564),(938,140203907596463),(940,14351864145614343290884),(941,59380205240340),(942,14499438098204019703812),(943,1769969080590188548),(944,14647012050793696116740),(945,8781708649256550097071),(946,136904768757944),(947,14794631044877875544068),(948,1477242806694387737),(949,4612194985665668808784),(950,4665508860989807518361399923048542),(951,1585329197751713884),(952,3514709),(953,927837192025522216),(954,1603340847884443689),(956,3318025),(957,14315015698961427202052),(958,188181697009966716149051817988),(959,14610163604140780027908),(960,1085479673134489769),(961,14942204997467551956996),(962,126940605530679197676290068),(963,14351918195407746891782),(964,1582216129875072045039775274549252),(965,14610172612439680614406),(966,124825206662251983023669283),(967,130869835760325128897200163),(968,102816686710948),(969,127243058301481241373081635),(970,3252501),(972,3252503),(973,8892344074404938490016),(975,3449113),(976,3514649),(977,3547417),(978,3186971),(979,3219739),(980,15772041379),(982,918837140133372064),(983,233103042428978),(984,15772082339),(986,9371954918371161071774),(987,231453774987314),(988,235302065684530),(989,3137883),(990,3547451),(991,205513764180521758627308027908),(992,1040455772025512107),(994,3252519),(995,125736254805352517990801458),(996,138665908974841367788668502024),(998,3449129),(999,72842466568679330905661465),(1001,16980345013),(1002,3186987),(1003,3219755),(1005,1085495068377850032),(1007,9372026955617991974970),(1011,3416373),(1012,3449141),(1014,1720444883825385534),(1015,3547445),(1016,22885007458),(1018,3449143),(1019,1711436584387567669),(1020,3547447),(1023,114857251031311500712968245),(1026,3383611),(1027,3416379),(1029,3383643),(1030,210015244394575),(1031,3219773),(1032,188185324230183448801647394820),(1033,210564866211900),(1034,106663500726289),(1035,3416411),(1036,229254751731762),(1037,12986944728738600050713),(1038,3187015),(1042,3449161),(1043,3481929),(1044,3514697),(1045,3187019),(1048,851282594758877330),(1053,139104395690145),(1054,3449173),(1056,187473309950002),(1058,873800593164091450),(1059,873790697559441448),(1061,1035934577795940454),(1062,1121500773370732719),(1063,873787398353469464),(1067,3514721),(1068,873797294629208116),(1070,59380540866642),(1071,187475122028636),(1072,8892402629996522873008),(1075,1531268956839895077),(1077,11400367093168751435814),(1078,572013784102322255),(1081,1085495067438309552),(1082,3416427),(1083,3481963),(1084,3187055),(1085,1053948976305422442),(1086,8855491120847215517792),(1087,68010268694084402667577494),(1090,3481969),(1091,1144020968852832382),(1092,8389484641),(1093,1008919577906888800),(1094,1008912980031717472),(1095,1135013769598091388),(1096,873798394140835894),(1097,139100771770522),(1098,6789226077373867524248),(1099,8892375605650046607528),(1100,1711436585461309493),(1101,2686993),(1103,8892389116999288766630),(1104,1071985919098699949),(1108,3121433),(1109,68727060791378),(1110,1058466322244468931),(1115,106664910282757),(1116,1657386792662081584),(1117,6789217068525479542932),(1118,486442641329135641),(1119,186925366075412),(1120,136905372663977),(1121,369325959327064089),(1122,28253585428),(1123,855784545857093782),(1125,25569230868),(1127,208915598630972),(1129,1387139475112747028),(1131,195735887642644),(1133,9408713264989821378611),(1134,569483248557709473859642834972),(1135,229254751510547),(1137,127006143865001),(1139,188186834760201105790816354310),(1141,16980467937),(1143,11363757331797856657449),(1145,1148547113099509926),(1146,38388006895682099480059957),(1147,11363464595622852968473),(1148,76171182144862937689981130),(1149,8781690634857503539346),(1151,57732997009081030029770888),(1153,1139511873076895892),(1155,113261375897751),(1157,37782916625420250870333460),(1159,9335174024062783889576),(1161,8781713157805590323373),(1163,762626076966171254961583095862),(1165,195728505806955),(1167,995399983804268701),(1169,8523292078996651827358),(1171,93997598262078939068661795),(1173,1376393),(1175,6936804533563573993620),(1177,69520023853918551547347096),(1179,3800277006303482904601),(1181,100617462005913),(1183,12987079853770187432016),(1185,6936804533563976073298),(1187,16711606425),(1189,828761849184362517),(1190,23575750731575332442406918),(1191,11437553315291949621286),(1193,115459204999272810784219246),(1195,2793753),(1197,113261375971486),(1199,113262516822174),(1201,8781690634858308944030),(1280,130307161989326),(1281,8560329690579088072873),(1282,118760544854169),(1283,3121509),(1284,22079570002),(1285,14462598659850004201478),(1286,1582191371073917402547305542893572),(1287,2089281327771555914135819929124868),(1288,8338914723447854104771),(1289,1720444884026351671),(1290,104466155479194),(1291,139104127639708),(1292,3383607),(1293,75262569062031781549850772),(1294,138554169589859),(1295,828762948562706592),(1296,50583038459974),(1297,1062978719374139562),(1298,187473309876274),(1299,886437612311621332146138185824),(1300,14499483139698522718212),(1301,8781708649255677542556),(1302,1053965466496483421),(1303,1139541013624758459),(1304,139103053766828),(1305,53882177077268),(1306,15772475570),(1307,93695551328666912121307177),(1308,3481957),(1309,59380205314098),(1310,999920078253678739),(1311,186926976696402),(1312,3481959),(1313,59380540858418),(1314,1008905282778824725),(1315,103366643867802),(1316,1058467972988494019),(1317,16980222155),(1318,1067474072664383642),(1319,8634112177563251892320),(1320,1720444883556614191),(1321,131404995747998),(1322,3383659),(1323,1630371791967707210),(1324,1085495069048692899),(1325,1630365194897940522),(1326,1071985917487964323),(1327,53882244522034),(1328,195720318345252),(1329,3383655),(1330,1035941175671111782),(1331,53882244448292),(1332,66801195160903945496641682),(1333,16980476085),(1334,136905372786904),(1335,1121496924677259414),(1336,127008827916394),(1337,1040435979809603753),(1338,16712007861),(1339,4685981958111276711986),(1340,23891435556),(1341,69520023853916902279889046),(1342,16711876791),(1343,14056689230934203318292),(1344,11400367093718708535338),(1345,16712007863),(1346,100065961246871),(1347,23891599396),(1348,1612349146651181135),(1349,140202431004822),(1350,3383679),(1351,2924853),(1352,20737441828),(1353,3615814069166618738708),(1354,1121523865061073065),(1355,4685981958111477874693),(1356,3416405),(1357,2793801),(1358,16712007849),(1359,3394471156330082484244),(1360,169880721178644),(1361,27808319369395278931329049),(1362,2924885),(1363,1008927823371681944),(1364,53881572982804),(1365,28790374420),(1366,1040432131384615062),(1367,16980213949),(1368,136905372377257),(1369,9187564043772244574344),(1370,1058467972921188506),(1371,1085470876437389472),(1372,140204444491926),(1373,104465887043734),(1374,102266125508775),(1375,4058747612061388652585),(1376,13171470721219056558121),(1377,140200283381914),(1378,136904768397481),(1379,136904701288617),(1380,136904768684201),(1381,15436701895),(1382,6789217068525211025554),(1383,16712007905),(1384,3416445),(1385,140203907670206),(1386,16711999657),(1387,186925366124564),(1388,129207314800794),(1389,1121500773102297238),(1390,1724940787072729136),(1391,102816686727318),(1392,1085471976150343840),(1393,1139515171611779232),(1394,103366442524835),(1395,586854307718535750471763902618),(1396,2974053),(1397,2089119),(1398,1148548761762881719),(1399,38387453335714659312222246),(1400,1071984270166769859),(1401,3416421),(1402,12550856857),(1403,9187514500331610005690),(1404,16711876789),(1405,1085494518957334697),(1406,38387453493361539474391072),(1407,140203236507855),(1408,17114652879),(1409,9335124487216131555484),(1410,8781695141208057634985),(1411,1612358493171146790),(1412,196819964190790),(1413,1612358493171146822),(1414,9335133495515434885285),(1415,139104396091548),(1416,1121500773102297254),(1417,9298240005718076809340),(1418,1720444883556876367),(1419,8080529691030267969683),(1420,1121523865061089461),(1421,1612358492768493638),(1422,208915598811228),(1423,2892117),(1424,139104395632813),(1425,196268194603033),(1426,71939794188723605458084010),(1427,1630365194897940554),(1428,4058747620859159560200),(1429,309514631529470910843974991898),(1430,9187518980837935972488),(1431,59380205322331),(1432,208915598811196),(1433,60480388128838),(1434,22817767515),(1435,140203907703006),(1436,3137917),(1437,4686036005156035461182),(1438,1860056472475123774),(1439,32643210991114552409923620),(1440,139103322226907),(1441,76773431130083796770889778),(1442,128651249950725),(1443,7748648061243099940566988172492855),(1444,1085495069049110735),(1445,6789226075724801400982),(1446,1860040527677186101),(1447,1139511872942653588),(1448,17114579127),(1449,103365905473687),(1450,15705358435),(1451,10330415394599735599124),(1452,16980476123),(1453,16980344989),(1454,16980517083),(1455,139103322218668),(1456,38387564232380472663433271),(1457,8892375605649106927791),(1458,59380809293874),(1459,1067481769648562348),(1460,17114579143),(1461,139100368937117),(1462,11437233557518980341782),(1463,6936818042713390014618),(1464,1040435979809480854),(1465,70126220762173494508462216),(1466,25569362012),(1467,1062978719441445059),(1468,136355617038435),(1469,8855450586257519378592),(1470,76775276056711442180931686),(1471,470968576149796767899684002923542193684484),(1472,4605276765550311644441555680910001317462802438),(1473,23958618194),(1474,1891580569482674205),(1475,196271215050844),(1476,68726725337180),(1477,11363464596172608782361),(1478,14021182889409192509485),(1479,208915598762076),(1480,1720444884026318895),(1481,1531274456344207385),(1482,1008898684031033397),(1483,62129789821025),(1484,17114710199),(1485,23891640427),(1486,1720444884227645487),(1487,23891681387),(1488,69520245219352135603650710),(1489,208915598762044),(1490,205521017735412419855581757444),(1491,197368914264100),(1492,132507057873052),(1493,208915598770273),(1494,1711436585058926652),(1495,846777347407741088),(1496,1612358492768493606),(1497,4685954936510895005737),(1498,1139543209426747568),(1499,1657386792662171745),(1500,1121499673590669476),(1501,126452226678844),(1502,209464213651492),(1503,131405465313438),(1504,1121523865061089433),(1505,208915598762081),(1506,28253585499),(1507,210563725279268),(1508,1053968769662468258),(1509,122059079803039),(1510,1135020367473262716),(1511,106665178718262),(1512,69520023853916902279889043),(1513,32644797429120939409686569),(1514,8781690634857772146851),(1515,123709957996697),(1516,9187302805307043135638),(1517,4686036005154961473596),(1518,210019539738718),(1519,1720444884228071518),(1520,11946729635),(1521,139103120883931),(1522,117269973957713831009583108),(1523,11363446580124630458393),(1524,11946778787),(1525,508967238280953953),(1526,195719982391337),(1527,846779545692692634),(1528,94569275646117),(1529,1022656044101540738214270124036),(1530,227055728476210),(1531,1860040527677153333),(1532,1612349146650828835),(1533,123707340300424),(1534,13208364209366475661353),(1535,3449191),(1536,28790456402),(1537,3615832085214597103657),(1538,3137895),(1539,4685896365526550503446),(1540,626472923775810190713415868568),(1541,11363446580124630417433),(1542,72846488553452171605598395),(1543,27985150034),(1544,14093884491596093153335),(1545,855787295844262058),(1546,16711590041),(1547,12765845008632473411666),(1548,77077876491556762014146746),(1549,136901748498596),(1550,3121505),(1551,1720571878760570927),(1552,209465488818270),(1553,4686036005156035477596),(1554,210564866080828),(1555,5152326321881675633144492078096586),(1556,131957302050973),(1557,37782326334113491792052265),(1558,1121500773437669529),(1559,589330793994077820207731531930),(1560,1711436584052023349),(1561,1148556459216978044),(1562,1121500773102256288),(1563,140203504623791),(1564,71335294326897291684176051),(1565,139104060407995),(1566,9187514498682208346294),(1567,70730351788226115544768659),(1568,1711436585461702748),(1569,15168102581),(1570,76775645036653097404719207),(1571,140203504943311),(1572,17114259615),(1573,15772180658),(1574,1603343596931948585),(1575,17114685647),(1576,17114685615),(1577,11585127268431583174682),(1578,1022435873541767314),(1579,118760276246674),(1580,102266796671027),(1581,8781695141208057520291),(1582,7010591510958326538409),(1583,1135030266299637957),(1584,8523251547150365376681),(1585,68727060881500),(1586,210019539738734),(1587,180327491051590),(1588,123159933067357),(1589,12102145102714717872198),(1590,140203505017054),(1591,16980345019),(1592,27808319387411326909693972),(1593,8117553791813754970268),(1594,3456766604104390090580079209756419800803966982),(1595,16712081577),(1596,140202632339607),(1597,1657393389933281360),(1598,53881573097492),(1599,441403346520547369),(1600,1769960285570908164),(1601,4612194985665668710460),(1602,17114734799),(1603,4612194985665668546608),(1604,140203907309743),(1605,42208100649958185016905069462178709688),(1606,17114734767),(1607,196819964190758),(1608,123156108107928),(1609,14020606462192798892090),(1610,1058450378654703779),(1611,1711436585126076507),(1612,855787295844130979),(1613,16980476091),(1614,11437233557518980358191),(1615,14020088508102268952667),(1616,1013414382380908701),(1617,8892402629447102578844),(1618,37782916823580283876319273),(1619,16711491737),(1620,16711950520),(1621,1085498367650930864),(1622,1711436585461702716),(1623,23891640403),(1624,1657393389933174832),(1625,11363464594523139940377),(1626,1720444883153936415),(1627,1720444883153903647),(1628,72846562340430663319314588),(1629,1711436584051974173),(1630,1711436584387518493),(1631,17114603710),(1632,1067481766225600674),(1633,8781690632659420176586),(1634,9335110951675620638893),(1635,139103993036956),(1636,16980467932),(1637,8892344075504718553248),(1638,104465953955995),(1639,76775054254389657311477858),(1640,1062978720179642575),(1641,1085495068512084144),(1642,846777896827855001),(1643,138553499295917),(1644,139104396075196),(1645,1071983720075485350),(1646,139103322202299),(1647,76473450412164107768037529),(1648,16980467931),(1649,15772065955),(1650,8191340768108593004690),(1651,1720444882952609847),(1652,131957099831405),(1653,1008906380478488630),(1654,837768498012176421),(1655,27649654820),(1656,76170591587806961990598706),(1657,13356357002219727183975),(1658,202318529044497),(1659,1144042956669296749),(1660,8634085152667758051421),(1661,16711950517),(1662,927837191354384408),(1663,120960977592474),(1664,23891640325),(1665,1085497268139327657),(1666,4612172461069388365874),(1667,1008928922883293336),(1668,1053942376752324662),(1669,4103490942438558604681512558470662736918396932),(1670,927841590474686518),(1671,140204377366702),(1672,1117015867520950365),(1673,8707921659766834151599),(1674,11437260581316170539046),(1675,17114652847),(1676,2842965),(1677,17114579103),(1678,1387141124380196893),(1679,1053963822665654466),(1680,229255087276082),(1681,186923486953549),(1682,8892393622246505341086),(1683,188180185373013794954013704196),(1684,9187564047074940698790),(1685,38387010757986372278476850),(1686,38387453497865138430525490),(1687,10921224623563372568584),(1688,14056855885013754445856),(1689,3925101312243646365336271363826062491662729220),(1690,16711876761),(1691,1878054926186668085),(1692,981897980142665818),(1693,136904902000664),(1694,193520556818449),(1695,195721459155021),(1696,8781695141208057569449),(1697,1013432526403297454),(1698,15121510078609214046209153087049875460),(1699,1873559573903425628),(1700,1121500773102272662),(1701,136904298651801),(1702,136905372786872),(1703,28253585490),(1704,21103076649220553042591711637287256068),(1705,123159329734855),(1706,38387453497865138430500917),(1707,1711436585461309485),(1708,12544222869319632461849),(1709,1008927827197264061),(1710,195720317935657),(1711,4685981958111478136924),(1712,13208440772759499759657),(1713,855785096552530073),(1714,1585335794821480525),(1715,1039986903416344969216453115908),(1716,1878054926790713394),(1717,122060287697049),(1718,1085498367919390893),(1719,13577375657532561645665),(1720,14647124667723489001476),(1721,136905304703000),(1722,756688303839051797),(1723,3800299525951692619817),(1724,102816485245081),(1725,22817808475),(1726,28253626459),(1727,25703489627),(1728,106394327247843223942168600),(1729,128654940856372),(1730,2039961),(1731,136903828127768),(1732,193520556818509),(1733,1751945887061426180),(1734,14093884491596361588791),(1735,1085496718383702214),(1736,25703448658),(1737,25703448667),(1738,423388948615282714),(1739,1657386792662081613),(1740,1071983720075387046),(1741,180325276000281),(1742,314470019054511214022663528498),(1743,28253716516),(1744,1387141124581662749),(1745,596759038729742034799741501610),(1746,6896247069180342579839490783756292),(1747,208915598368797),(1748,93694038668630720082337819),(1749,927840490963058740),(1750,1896048432230342692),(1751,139103993299125),(1752,828761849185181853),(1753,16980336797),(1754,1117021365884412015),(1755,195735887511588),(1756,139104395952315),(1757,136901613240344),(1758,136904298971334),(1759,16644915299),(1760,139104395993275),(1761,136353267695774),(1762,6936791017816621031577),(1763,8458007468778544496270529464942596),(1764,7342702750563246543845719276347490),(1765,12433447803443052937220),(1766,1720444884227678255),(1767,1720444884228071486),(1768,202317723713553),(1769,186922480082969),(1770,130306960498860),(1771,4169446090902021226537),(1772,16711950519),(1773,1896077572711030825),(1774,229253677752355),(1775,5152356033651359672295601525416105),(1776,59380205240370),(1777,1878060973500547109),(1778,15532644931812305838116),(1779,3023205),(1780,170980635459634),(1781,1531277205727256601),(1782,7870515798429806254981881165643780),(1783,1121523315305259177),(1784,112162871140533),(1785,581901641568073349944506171554),(1786,130299040858194),(1787,72543150109230114643353709),(1788,208915598770253),(1789,17114579131),(1790,140203505017022),(1791,9187491959788853690504),(1792,230905831325756),(1793,16712007833),(1794,855784546461147305),(1795,107212853936277),(1796,886441843551989962457528729658),(1797,72846451614928575588163759),(1798,855786745685754026),(1799,486447590540984370),(1800,1139515171880190122),(1801,17114603679),(1802,136905372393641),(1803,8855446031524493582432),(1804,1085498367919587497),(1805,6936818045462571794589),(1806,15168135349),(1807,57430913249739798144680103),(1808,8855247873140889280564),(1809,999920628009640090),(1810,628941246665871134604596666460),(1811,72543851211630997833105612),(1812,68727060848732),(1813,8389533788),(1814,11437553315291882373142),(1815,1873567271356948535),(1816,15034097867),(1817,5111716931693953180404876351537299),(1818,106663500832919),(1819,9335137999664952705249),(1820,9408852909016816779440),(1821,11031495253841127014404),(1822,1148544913472209071),(1823,873801144128135220),(1824,140202699243687),(1825,53881573097508),(1826,7637866384454172639403),(1827,119860459299015),(1828,16711876777),(1829,8154307658476785385629),(1830,71939794188730202729169068),(1831,927843789497942074),(1832,71335294344902343740719266),(1833,210563859537958),(1834,4685968447312394436646),(1835,1076460377775333538),(1836,53882244448306),(1837,8486511180289757937703),(1838,68726658228316),(1839,8744603467186022228116),(1840,9334971335138765807764),(1841,855784546461098137),(1842,103915929772194),(1843,8781695141206715383966),(1844,269893900405549592242462785540),(1845,145655974592827369775372087065332959723524),(1846,13691756731),(1847,140203236245679),(1848,139104395952309),(1849,9187325324955051434147),(1850,8670969634721742938284),(1851,8523224525002509721750),(1852,918833841732681881),(1853,17114710175),(1854,1085497268072218793),(1855,71939794188730202393526444),(1856,9187473956387943841961),(1857,1080961228892078247),(1858,127006948999314),(1859,1080961229026295973),(1860,455616644918155087181675405458),(1861,127008827957394),(1862,628943061456580134346192781404),(1863,121506236637330),(1864,8523395661787611512982),(1865,1040440927007817886),(1866,1040435979809628329),(1867,8707921669112951423148),(1868,1076489519061254295),(1869,127006949236919),(1870,113262516953269),(1871,41875732781495086156478573671932100662),(1872,1144027566728003710),(1873,1085497266528575663),(1874,574474002033256276653447127206),(1875,127008828219543),(1876,8892371099299022782633),(1877,112162736890010),(1878,72241878051680066983215262),(1879,628931273101673320604614656167),(1880,7010591510958125162646),(1881,6789194545579406164120),(1882,940911205944674543591455359102),(1883,140203907334319),(1884,104465886920857),(1885,4612172441275964235802),(1886,860287595661549730),(1887,122059079491731),(1888,6936804533563641110676),(1889,1144037459043950695),(1890,3615832083565128261657),(1891,76472712537898659538731177),(1892,828762948495548576),(1893,8670956106328527184019),(1894,62129588289586),(1895,842270998262964375),(1896,9298212981914779746415),(1897,15503605923),(1898,8707709974640019710116),(1899,628946084140262211876436181086),(1900,38387453520383135225143337),(1901,9187325324955051434148),(1902,3935238122249606656343818256498729),(1903,106663500783767),(1904,17114710235),(1905,13135135749249923612797),(1906,846777347407757476),(1907,112162468438180),(1908,139104060408012),(1909,1612349146919657510),(1910,628949711139082007739427618984),(1911,1135039063399309484),(1912,1053941276435390516),(1913,8228234263953935810718),(1914,9408920467961177399482),(1915,9372063014105919160488),(1916,1062978719843868847),(1917,927846539149467806),(1918,138554573144173),(1919,70730683861140239514165410),(1920,1040450272051249298),(1921,1144052860462170342),(1922,9372081025208846909566),(1923,1711499815500619836),(1924,9372081028507650228350),(1925,824258248886730900),(1926,14093884488297558556734),(1927,94909827262577441050689562),(1928,67103500542411430606356636),(1929,628946084140266739667870007454),(1930,1121518366294982811),(1931,886441239089080152942978261116),(1932,1616862092395864126),(1933,1013431976714698909),(1934,1810629),(1935,1071985367463542883),(1936,1144028117624897718),(1937,846777347407757460),(1938,140202632274095),(1939,824258248953856148),(1940,995395035397914781),(1941,76171219011323439695200432),(1942,118760276402355),(1943,123709890977964),(1944,140203907276975),(1945,14020642490993509113948),(1946,42207857228854686786719680753169031342),(1947,113262516879511),(1948,1135035763991068765),(1949,124259311042747),(1950,8707921672961711890605),(1951,8707723493685574607012),(1952,1080992568865448047),(1953,8264997132316984959128),(1954,9372026984762365960366),(1955,1135006073419169829),(1956,9297996782744386895935),(1957,94905288791508336031121434),(1958,67708000215087108846911646),(1959,114856808138313647308800092),(1960,9187514498682140967096),(1961,115460902113240587350884446),(1962,115461271246282647860666462),(1963,1062978719843958959),(1964,1135033564967780445),(1965,628944270382381734576857604192),(1966,136351656140851),(1967,193529079644177),(1968,7158192485145163088018),(1969,8707921652069178908836),(1970,1135030263882686522),(1971,72544183090872744565268586),(1972,13577366650333441122352),(1973,123709823869130),(1974,9408848385625510125724),(1975,1135039062526001245),(1977,136904298635417),(1978,9372026976508780191847),(1979,56631023517746),(1980,8523251547150365376687),(1981,76776087785532469634416786),(1982,628946084214071732561583390922),(1983,1058450378587398298),(1984,9372081028500267327595),(1985,628946084140266739667064602770),(1986,5152326321277065131352594903883922),(1987,1040455773703495846),(1988,15168135331),(1989,15503679651),(1990,9298158932676165722259),(1991,15168135315),(1992,72845381568646169670975646),(1993,1148550411970019503),(1994,14094393464882962882654),(1995,122610244935854),(1996,918838790138970266),(1997,999917877552496793),(1998,8302030243598664433840),(1999,67103463590368790980288686),(2000,14020606462196490149980),(2001,886435798553740825156054212704),(2002,1711436584051974189),(2003,1035949973911748766),(2004,126458737025174),(2005,1603350194001715241),(2006,999907981947846802),(2007,8191345281054673428652),(2008,5152326321881675633144492010799299),(2009,67103463594868542048526515),(2010,549711573326423222094430322846),(2011,11544002637),(2012,11585118262331840045098),(2013,14315236402282276978692),(2014,3137899),(2015,13356357000570459742306),(2016,115461271048122061541998702),(2017,7600887321317233541270),(2018,104465887043750),(2019,71335294317890093301997764),(2020,196819494387719),(2021,114857251103393290650624102),(2022,846776247090700436),(2023,140203706269879),(2024,1080995317913796767),(2025,9298217479471321538707),(2026,68726054199373),(2027,8670983146620136677548),(2028,846777347407716521),(2029,112162871017627),(2030,8265015132419829768285),(2031,8892393622247377756318),(2032,1013413282600845465),(2033,1013413282063917209),(2034,1477325818681425944),(2035,140204377227455),(2036,1116991667460038697),(2037,5111763962231480083218573231448123),(2038,136904768299161),(2039,878301993499820183),(2040,9187514498682140967093)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3164678855f1c49 0x23bc1ed886a99e3 0x26644c289ab1cb6 0x33c44ef89bb13c2) (w 0xd941a8836716fa 0x21ae7f88c8b066e 0x12642c083c51c95 0x3dec17387170362)) (q (w 0x21ac66b8eef1d2e 0xb8419041b199c6 0x21ac12e81b1187a 0xc647618e9e8363) (w 0x148435f432190d6 0xcec05b8a7e8d7f 0x26c44ba8f4f074a 0x50c645cc59133e))) (q (q (w 0x21ac3ef855f0642 0x21ac0d886bf1eea 0x22bc6328dde8643 0x152c66b8dc71d2e) (w 0x46c1f88bcc98cb 0x15047e38ddf08fa 0x19bc3368c651492 0x2fac62f84f10cba)) (q (w 0x257449488ed1626 0x46e43589f713fe 0x25c0e38d971749 0x1edc2e1888511a6) (w 0x22c445788b30fd2 0x46c4da833b1426 0xb4c35f8979016e 0x27dc07389a30bbe)))) (q (q (q (w 0x23b4494895d13fe 0x6c47768321138a 0x38a4029409790d6 0x25c435808e8237) (w 0xd741b28eec811f 0x275c70b89e0812f 0x21ac04781b193be 0x169c047c86b012e)) (q (w 0x25941d28b8a8643 0x245c68a81e312fa 0x228c3f487f50dde 0x23462c8c8b163a) (w 0x2664652898489e3 0x3d642af8ceb0cd6 0xd9c04684f11ede 0x3d4419b835d06ca))) (q (q (w 0x1d441ea8b510642 0x30cc60c408d811e 0x2360478321011a 0x173a047c1b905e5) (w 0x39940eb842304fe 0xb2c1198235034e 0xc8619f88c285e7 0x169e4c084f192d6)) (q (w 0x1c92046caf70119 0x148c5e045cf8a46 0x1bbe29187208d7f 0x8ca390c2ab0db1) (w 0x1e9408b486b977e 0x3bd45ae808c8f4b 0x1c2c26384ec9187 0x2bde7ad89d691db))))) (q (q (q (q (w 0x8b25d2c65f17d5 0x2abc1b28ec71d5e 0x2d6413d827f0ae2 0x16e44c54bc19462) (w 0x3a3260cc99f12ea 0x230c04680a71782 0x2b1448748c38a96 0x361404680a71186)) (q (w 0x230c5f1808c9187 0x2340538b411506 0x29e24d868a811b 0x2062461c4390bf1) (w 0x2e944f14b4196aa 0xa4a5e0c9d713ca 0x2094300889b06ee 0x2a5c45888af0652))) (q (q (w 0x2fac336866f0e8a 0x282a149c6970bbe 0xa046ea43778d32 0x2a5e1718e3e8d33) (w 0x39121c0c3890701 0xd14481438980fe 0x2f8e2fb8cb89207 0x386a491c1ff1245)) (q (w 0x147c1bc4c3385c2 0x31961a68ec886f3 0x39ca5eac5f317a9 0xb4c7a54c8b85ca) (w 0x32e63428d6c994b 0x10b2622c6071889 0xb4c485442d858a 0x21361f5884c9217)))) (q (q (q (w 0x10a678c0111bed 0xb8c573404385ea 0x35b602d8dc495cf 0x5b26e2c05f1cc1) (w 0x1b3402c416d8e66 0x156008805480b3 0x3e1214cc3eb0531 0x843df47338e2a)) (q (w 0xade04482b68f7f 0x2f426e3c6991d8d 0x4a47194bd185da 0x342e6e88d0a9bab) (w 0x512699cd3d1a65 0x126c72341459a7a 0x258c151865b1df2 0x39c269ec95f0c4a))) (q (q (w 0x34f26e8cb2116be 0x37f4580874d0b5a 0x34f63608ee10bde 0x31121dec3bd1865) (w 0xf1c6b64c338db6 0x5b60b68c9a878f 0x1cca02cc40500b1 0x4c5e8473385e2)) (q (w 0x30262b68c0897a3 0x3bb2622cd571bd9 0x19841b84d6d8e7e 0x19bc0e38a6086e3) (w 0x2e42b0850294c3 0x37b63168fec9bbf 0x20c26fbc6931749 0x1c0a054c5470152)))))) (q (q (q (q (q (w 0x27e2418c7091402 0xbcc4604a018cd6 0xd4c75842f386ca 0x307660e876e9c2f) (w 0x81a07fc0ff121d 0x243e11a82310536 0x1cda695c2d91a55 0x15c42b983c3161e)) (q (w 0x335c7774e1b9b72 0x38ce23f8f9e9c53 0x1d425ecc2e917b1 0xba41964e3f8806) (w 0x9ce139825a9c8b 0x3ec47ab8f3518bd 0x2932613c47f184e 0x1942526c68f1dde))) (q (q (w 0x392e10c81d304fa 0xe2c2a388c30e2d 0x230e740816c8717 0x250a72dc3d51ca9) (w 0x28945c94e618bbe 0x29fe53f872e944b 0x2e4e21183ed154d 0x106c739c1510331)) (q (w 0xe41984e9f8842 0x257c1984eaf806e 0x3b0e25284429d63 0x29325a5c0db1695) (w 0x2a142a44a4d8502 0x27e46fb89f29d8f 0x37de5aa89eb13c2 0x2c6a764cef1133d)))) (q (q (q (w 0xfec62e4ee19e32 0x16947794c5d85d2 0x256c5ec4eed8b42 0x2f662d085a50a1a) (w 0x1fb2778cb551781 0x3e5c2fc4ef387aa 0x9747a08bc08bf3 0x150a12ecb551e12)) (q (w 0x1dba5e0c5491a3e 0x347e76b8f170abe 0x3b5e537895f15b5 0x3bd64ed8b9f13b1) (w 0x3b1a78bcfcb13d1 0x3b1e28985151596 0x25ca78cc0b701e9 0x31745ec4f359cba))) (q (q (w 0xd5462e8eed06aa 0x243e0eb890e97b3 0x1423d4c2ef0f51 0x1522776c9ab1a12) (w 0x199479c4f4b9e2a 0x241a7a7c72f0e5a 0x19944ce4f5181c2 0x5760e2815c9eb7)) (q (w 0x3dc662b80d50a2d 0x16e27bac7110641 0x3e8c4eb4f8585a2 0x10e421b8f4a9f47) (w 0x3e5c35a8762886f 0xe6a21cc5f508fe 0x2ce47a7476396de 0x3f1e54389e896df))))) (q (q (q (q (w 0xb0616081f30465 0x36c1ab8eb11ac5 0xb2c316870a9d63 0x129c26a88ad0afa) (w 0x30242c0849f0946 0x11342a485410242 0x1c44ad8f6108f2 0xba46b18bd918ba)) (q (w 0x3841f486cf1c8a 0x31ba251c35115be 0x3244210416d82da 0x80c14d82a1073a) (w 0x358c72286190366 0xfa425182e906a2 0x371c1628b928947 0xee46378d851462))) (q (q (w 0x3ec22bec36516b2 0xdc61e84371c52 0x37b428a8c5f01aa 0x1ea42be84a30a42) (w 0x3ea423f80369727 0x2f662c081210a92 0x3e9a604c4371f61 0x4a41f683eb15b2)) (q (w 0x30247bd8ad99fa6 0x317c2518c3d1c52 0x3024316890e9813 0x335c3d48b930082) (w 0x15f42518365187a 0x96c24c8f98921f 0x1ec09380751f3e 0x18b47954b9380fa)))) (q (q (q (w 0x30f4487825d0596 0x243e1b2857d0946 0x27dc62ec5df17d5 0x27e42ef8cce9b8f) (w 0x333e6e3855f1846 0x27ac4f48f591845 0x196c32e8691199e 0x3dec2fa847f1446)) (q (w 0x1541f582551fa6 0x15f4667c7a90362 0x31dc2d285a10b06 0x3cae19d8c0a9b8f) (w 0x243c63b8dc704b9 0x371c604490f8afa 0xecc6458c7704ba 0x3bc22bec57d121e))) (q (q (w 0x33846fb8f411666 0x243e5ae8b590cba 0x36ac5328bb310f5 0x3c6868ea10ee6) (w 0x111428d85a11f2e 0x38c1f580ff121e 0x5b41f68ce106fe 0x243e2518d850afa)) (q (w 0x30225eccbd91879 0x333a604c90f0f52 0x30242c185a10b4a 0x303401d4c09921e) (w 0x2f6423b867b1e96 0x216256ccad90f52 0x2244446884f1f0a 0xfac0064bd9908e))))))) (q (q (q (q (q (q (w 0x30362d285a11fa6 0xf460d81b90529 0x213c5ec81e3067a 0x3614423884b1122) (w 0x14845ec42958f52 0x303414a47a998ae 0x128c6048ad90872 0x3eb214ac90f0afa)) (q (w 0xa5412e44398076 0xe047c8484f921e 0x3ea428d8549089a 0x10e45c98aa701c6) (w 0xfb41f58fb48703 0x10e421b87170702 0x78c4c443819b0a 0x228c5ff860f1636))) (q (q (w 0x2d547828f4f1dda 0x10dc5dd89e2886f 0xe741cf8f15088a 0x10de1b58265072a) (w 0x25444ce815d1311 0x3c1477088e1123a 0x3e144b8460f95ee 0x183c4c389ad1336)) (q (w 0x38c28d844515ee 0x99421b83d507da 0x1c5c0d681b71836 0x36141bf838105de) (w 0x152c14a857d06d6 0x243c2518c3d19ae 0x25443c441b7909e 0x289a1c0c8e1123a)))) (q (q (q (w 0x22d45ff88571a3e 0x10de2bf8f951162 0x211c43d8edd1095 0x554063457f910e) (w 0x4a400680ab0ec6 0x2dbc3a140c785e2 0x1a441cf860f9e0a 0x9440d982ad072a)) (q (w 0x3c38b83eb0586 0x3d0c1cc425185de 0x1a44152860f073e 0x1c6414c460f87d6) (w 0xdfc38b838b18aa 0x1c6456585168717 0xe1c1c9841b0a8e 0x21821c3c3eb0716))) (q (q (w 0xe1c55387ad094e 0xb0c30782ad1062 0x8142bf8f9707d6 0x16841b5826504a2) (w 0x36142d2837f01c6 0xa540db8583086e 0x816251857d121e 0x213438b8ae50bf1)) (q (w 0x81417183b306ba 0x1a3a0dbc295036e 0x38a4639805d00b6 0x17d4102c47f184e) (w 0x1b3c2158f7b1896 0x36aa128c05507e2 0x222c3b98cfd0b72 0xb0c1f88e9e84cb))))) (q (q (q (q (w 0x36ac1698264852b 0x361410982951c9e 0x16841a8825118ee 0x33840db808d0b4a) (w 0x10fc2fb8f708427 0xa4a128cc4b0e2e 0x27fc4e289f71e92 0x13944fc429393d2)) (q (w 0x2a3442b8f550b76 0x1f7a156c89d114e 0x157c1568f171862 0x268a149c1b10526) (w 0xe1e4cd89a51c42 0x6dc04685830526 0x3cb2149cce10426 0x14841288715040a))) (q (q (w 0x33840db808d0b42 0x1efc7e342518526 0x22c433781e50652 0x3d546958beb1caa) (w 0x26d44fb80e71e92 0x27a44ff89c51252 0x11dc1558e4c8717 0x74468380610832)) (q (w 0x1974188830f017e 0xab4397872b073e 0x3dec2ee838b0abe 0x6c42c18c4b0e2e) (w 0xafc1048ce305ea 0xb9c1028f7a8717 0x3d2476c42058e2a 0x27fc4c789b501ce)))) (q (q (q (w 0x2314458439393d2 0x28042af8f55086f 0xe4c2af82ad0e56 0x8141c588bb015a) (w 0x25c1498ce304a2 0x16842c180550362 0x84c0db808d0b4a 0x3d94712405599c2)) (q (w 0x271204bcb7d00ae 0x6c64f489ff1fd6 0x1dcc67e87cf14c9 0x8167278d0d1d42) (w 0x341c6d182a30841 0xb0c03b80bf1752 0x94662588bb0d6a 0x11fc4568ec31ead))) (q (q (w 0x94438a82e700ee 0x338c57c850b040a 0x31dc6c2809706ba 0x16942d0821300aa) (w 0x15667081b7011a 0x1ce41e580a70151 0x108c1b28e8c812f 0x152c518869904f6)) (q (w 0x36cc6c28d07012e 0x169412e8b5901fe 0x25e02a81b7011a 0x21640158fdd02b9) (w 0x3b5c19888b7102a 0x222c750877314ca 0x256c7cb800f179a 0x29f45e882950a1a)))))) (q (q (q (q (q (w 0x2342d285a106a2 0x2d746c28c77036e 0x1f3c4c4402b812e 0x3bb479a8e5d137e) (w 0x3d4c59c8b8e814f 0x1db2053c0a713c6 0x29c7ac8f390abe 0x361401581b11e0a)) (q (w 0x160c04b8b5d18ee 0xae02a81b7011a 0x1484418804110d5 0xd9446082cb0c5a) (w 0x168c6fd808c80ab 0x1f4719408d8056 0x3dfc03a409780f6 0x29e04b81271f1a))) (q (q (w 0x2a64b8814312e9 0x108a07fc2d111ed 0x3cbc7d7414f829e 0x6c613f81d682bb) (w 0x1020dbc8130e8d 0x84e31682f30dde 0x29a128c2f1162d 0xbbc03b425d8b2a)) (q (w 0x190a149c7630ca2 0x2a44bc42ad8bce 0xbce0a4839a8153 0x14746c28a7d1d8d) (w 0x39d21c5c08d0b22 0x1bba1c9c05f0ad6 0x134431044a38c5a 0x132430e457d8c3e)))) (q (q (q (w 0x2efc30e457f899a 0x285c61c45f98c42 0x223434a8ba48c1f 0x177453888870032) (w 0x2782347c5f30be2 0x1b5423046ef90fa 0x1db660c89da8e33 0x1efe1c58a3d0d1d)) (q (w 0x1b520fdcead03f5 0x1f7e310861d0552 0x44007803b03f5 0x7ee7c680a709be) (w 0x26944c8832112f5 0xbbc7428f149027 0x10e240ac7170c32 0x10e2423c5f10be6))) (q (q (w 0x137c425c011001e 0x247a053cf8d014e 0x10ec24c85811dfe 0x213666b8f831d0a) (w 0xe2a427cad502d9 0x113c50848598d1e 0x19243448438889f 0x29c71485411492)) (q (w 0x150a053cf8d0716 0x29c62f884d102a 0xe2c4278f8d10b2 0x38a053c38b1f16) (w 0x144c28d85210c32 0x2164053807d08a6 0x29e1c5884f1f1a 0x2ea447d81211569))))) (q (q (q (q (w 0x7ee7c681fb0d5e 0x49c2fc84350075 0x1882344c5410a86 0x20c240ac0390076) (w 0x2e4c00882c30d76 0x7ec40a868919ae 0x386c7c6838b0c4e 0x3e344238b491f16)) (q (w 0xe2c05386271c36 0x183c21a87de814f 0x1a241c785730a92 0x18920fdc8150e2e) (w 0x10d438c82ab054e 0xe3c2a48ce11f06 0x3e3c0fd87170c32 0x19047de874483f7))) (q (q (w 0xe3e34a865f0bc2 0x7ea307c2ab0da9 0x7ee053838b1f12 0x1efc2b88c3f0d1d) (w 0x7ee1c581fb0bde 0x17e44af8a530c3d 0x55c6ea8438909b 0x11fc71485811df2)) (q (w 0x29c2a485430932 0x38a4511486b83f6 0x4a41c884391492 0x3c4c0fd80a710d6) (w 0x29c1c583ed07d6 0x7ec1f68efa83f7 0x388c61f41fb814e 0x21643df81290723)))) (q (q (q (w 0x7ee1c581fb0bde 0x3e3c38b8fb300f1 0xe6a21cc0a703f6 0x28c41e187bf8496) (w 0x2f5242cc2ef0ae2 0x2972435c4cd0992 0x3b4c1c5487d8d86 0x10e621c888785de)) (q (w 0x326a43ec47d10f9 0x1fc1e186511982 0x152451e84990bde 0x17cc2f880790252) (w 0xf0e0fd84390716 0x160412d81590ca1 0x12641e18cd70ca3 0x1e40948a3d0a92))) (q (q (w 0x10e42f885f30bde 0x7ee1c581fb00fe 0xe2c31383ed1099 0x189c5a481fb014e) (w 0x28f2053c38b03f6 0x19421c8c1290722 0x152466b807f08de 0x211c0948a3d0722)) (q (w 0x386c05385f30bde 0x23e2053c38b03f6 0x205423f80110d8a 0x9720fdc84d1f1a) (w 0xe2c1c981fb07da 0x1d20fdc0a719ba 0x23e204bc0971f1e 0x137a12ec8fb08fe)))))))) (q (q (q (q (q (q (q (w 0x28f4765800d0d32 0x97430b8dbc8787 0xe4c7eb80970786 0xe2c0fd80a719ba) (w 0x75204bc38b1f16 0x1a1c15d8e6d1d02 0x3cbc7cf807b109a 0xec34484350ad6)) (q (w 0xe2c3ef8e1d0722 0x7ee04b80a719ba 0x1c641238f3f0731 0x15242a184351e5e) (w 0x38740ea8cdd0d0e 0x3aac1c88f830c56 0xaec1da8f13024e 0x7547c1815d00be))) (q (q (w 0x1a1c3158e1d0722 0x337404b838b03f6 0x195204bc887014e 0x1abc7eb824f0cfa) (w 0x2d8c2e5871a83ab 0x21fa0fdc627057a 0x7ec00883ed16a6 0x5742b58e6d0592)) (q (w 0x189c1c888150d12 0xe2c053809703aa 0x3c0938bc082bb 0x7540ae801714b2) (w 0x29c1c580970c4e 0x5762298dbc812f 0x25e053838b012e 0x7564ba83211315)))) (q (q (q (w 0x211a0fdc15d0715 0x25c2f781fb0722 0x2b3a04bc0a70716 0xa9430f40a78c4e) (w 0x3440a41fb8542 0xe7212ec5951a86 0x3a4c2fc427384e6 0xaf674285f88577)) (q (w 0x14fc23f8a4d0525 0x137c36282550cb6 0x133c269861c8527 0xe4e0fd82508723) (w 0x3c4c0fd82510579 0xe2c04b8391109a 0x164422a84a8857b 0x14fc73686870052))) (q (q (w 0xbbc1ce83950a76 0x3c4c0fd82bd002e 0xe2c04b8391109a 0x14fc2398f98857b) (w 0xf0e1f587c10876 0xf0a21cc591012d 0x5422780111d0a 0x10f621e8f4e8787)) (q (w 0x16847898763073e 0xf0c3998f830252 0x25c21c8f091626 0x1a1c0bc8efd0c56) (w 0x3e2c1c58e1d057a 0x11841c842bd8716 0x3c4c7a28859099e 0x31bc1f483eb0a76))))) (q (q (q (q (w 0x25c1c582bd109e 0x315c149800e857b 0x17e4228850b1fa6 0x8021e1c391109a) (w 0xa4c3158f870c32 0x13943b5444f99c2 0x1a442af8cf10032 0x258c5e68011001a)) (q (w 0xf0c149844f1116 0x25c15e8ce10b22 0x21f400743c38716 0x25c1c582930786) (w 0x96a149c2bd19c2 0x1694149426f84de 0x30943a14293812e 0x32ac2e487ac857b))) (q (q (w 0xf0e35d82c316c6 0xe441e1800f04b9 0xaec1c987a884bb 0x154228884d14ea) (w 0x974285872306a2 0x189c04b83910bf2 0x3a02ac38b0526 0xe4402a825d94b2)) (q (w 0xe2c04b82930c4e 0x1d4178827280ab 0x169402a429380f6 0x94403b4055812e) (w 0x94215dcf45054a 0x399c31180770542 0x183c31142518576 0x1c6a128c25112be)))) (q (q (q (w 0x25c2d082510a16 0x1542f785f30be2 0x10f458942518716 0x213c1cf8efd1e12) (w 0x392c1f587631836 0x16843478129001a 0x1c5404b82510c56 0xe2c02a85ef0be6)) (q (w 0x17c43d442518872 0x143406342bb8be6 0x1c7438d82bb0b42 0x25c21c8c7714ea) (w 0xe2c128862700aa 0xe2c12886271506 0x49c0bf8292818f 0x17c42f985ef018e))) (q (q (w 0x1561c5809700aa 0x37ea04bcde7173d 0x94602a80c78b46 0x1b5215dc6b71ccd) (w 0x1dc40a86230bde 0x22ea01cc03b0072 0x3b0c0bc43939d12 0x15fc21a85f882f3)) (q (w 0x7dc1aa8ea48787 0x10f63628d408873 0xaea227c5a91a35 0x168c3a842bb8c4e) (w 0xbac769446187ee 0x27bc33289fa8a77 0x15fe1fb8e3c8a7f 0x9e620e82790841)))))) (q (q (q (q (q (w 0xb1e16381d10469 0x16a636483f70ead 0xab22e4c4e518f5 0x1d409545cb90ea) (w 0x2f02095c05d08e6 0x8b2239c4c9086a 0x2c244f444c9840e 0x185e34c8e5e8c1f)) (q (w 0x194649c82391269 0x10140fc82eb0669 0x11ce239854883f3 0xf4a344c5e11699) (w 0x39b41e2828102a2 0x34820a8c41b0842 0x111463343d385a6 0x1b165cf89be8d1f))) (q (q (w 0xace33182b30dc9 0x22ea138c27104b5 0x78c10d46638be6 0x1b260d782008437) (w 0x1b566ab8fbb1889 0x2a2a38cc00d1095 0x11ce0bd817708e6 0x168c230844f0e31)) (q (w 0x335c7778e968e67 0x370c23987508eaf 0x1d32239c5a308c2 0x31c2d184730762) (w 0x31c6238732818f 0xcec53f40c78b46 0x3409584828763 0x3c0068bc119ca)))) (q (q (q (w 0x11842d18aff0022 0x4ae06382510716 0x4aa1b0cf2906c1 0x168c1c58c6d089e) (w 0x3c9465f40c7818e 0x113e3388df88257 0x44006800f10f5 0xab611b82ac88c3)) (q (w 0x11ce13d8281083d 0x120e33e89130e05 0x26822d1c695164d 0x264a399c9c31216) (w 0x36f23d4c9a708b6 0x1c623e0cab918f2 0x101a3efc51501b2 0x15d4003440781aa))) (q (q (w 0x212e27a89d4902b 0x213e1e28ec100c1 0x21660fa82bf0465 0x144a43dc42d00c1) (w 0x129c2bd487d8b56 0x3f605e80fc90ff 0x75a443c7150875 0x8c61198231058a)) (q (w 0x10e2119c24d0a09 0x1c72126c5ef0c56 0xf045af488d8c56 0x277a1e0c7370e6a) (w 0x224663489d30a9a 0x22b622384491419 0x22de39c868116bd 0x1efa47bc66d17c9))))) (q (q (q (q (w 0x16143b747bf85de 0x23ee0be851291f3 0x1cbc24681351cd1 0x18b454a448d8e56) (w 0x244e4ab80f4921f 0x24a62cd851d0a29 0x258e06181570e75 0x28064e986651399)) (q (w 0x26d2508ccf713fd 0x189c53a4a239a12 0x22ec04f8392944f 0x14cc0a2848c813f) (w 0x212445188b10a62 0x27fc2c289d29177 0x29366f28e00947b 0x29663958a071ab9))) (q (q (w 0x29764a280c712c1 0x1a8e23286a30c81 0x38aa538ce570c41 0x10e2545c9d31122) (w 0x18ac1708aad1d4e 0x13cc74288fa952b 0x2e7a47dc2e105ca 0x264255ac4e51646)) (q (w 0x209c4298d9b11f2 0x1394280883f1532 0x233a55cc54d09ea 0x7f404f4ad9873e) (w 0xb841ae8b111576 0x2a642c28d4695cb 0x305455c850112f6 0x140a55cc54d09ea)))) (q (q (q (w 0x2b1c55c4af7816a 0x29ac614887e9573 0x5f42fc4b178fa6 0x3afc423417d8a22) (w 0x97401b48478c3a 0x274a01bc0d901aa 0x157c4ff4b1b966a 0x16c1278b029647)) (q (w 0x2ce662a8620964f 0x8c28e871104c9 0x241c4ad86271672 0x4400680b70076) (w 0x1dcc6d58cfd001e 0x34e427a8bf49673 0x177c300838b10b6 0x189c3b98a65038a))) (q (q (w 0x3abc1678a8318ee 0x345378dab06a2 0x241c008800f12b6 0x13d41e987f296a7) (w 0xe2c0f18d39063a 0x1dcc19c82d114ca 0x2d4c6868ea107b6 0x1c741b38b3887a7)) (q (w 0xce417a83d30c4e 0x21145a98d0d0ee6 0xf4e0078011001a 0x33f41b385210189) (w 0xbd401a89070642 0x15469c84f50ee6 0x3c008800d07a6 0xf4e3168ab2818b))))))) (q (q (q (q (q (q (w 0x30541028a970725 0x3146d5835d144e 0x3401a83d316a6 0xd64ad8011001e) (w 0x6e46d58c1b1089 0x396453388db05b2 0xc945e684f50aaa 0x2d4c68680c71a72)) (q (w 0x44007800d0bbe 0xd601a82bb14ca 0x44006800f18ad 0xe43158264818b) (w 0x1c641fa85af0716 0xd447578333059e 0x3c008800d006a 0x29bc062851d0a42))) (q (q (w 0xcca01cc90712b6 0x2f62102c35107ea 0x3c008836506ba 0xe428e8521001a) (w 0xaee38e8265818a 0xe7c1e480ff1b55 0x210c44787ef0e6e 0x2174280865d19e2)) (q (w 0xe2c69c84f50a9a 0xd42908cfd14ca 0x222c007800d0022 0x31401c8d0d0a3a) (w 0x3a842c18ce68b5f 0x23cc38c8845151a 0x366c23082e31042 0x2f643b98ab50726)))) (q (q (q (w 0x99415d85af0c56 0x222c27280391a1a 0x314290851d19fa 0xd400c803b12b6) (w 0x36007800d0022 0x370a007ca2f116d 0x13d45514011801a 0x285c39e40198a9a)) (q (w 0xe65e78334806b 0x15a007c00f0781 0xfa401c403b9576 0x1aa425d86108073) (w 0xf3c39b40c5962a 0x4ae2cc812a84cb 0x3215dc66b192d 0x3144627839395d6))) (q (q (w 0x118658f8b34879f 0x16be2a684bb8ede 0x586546880b02c1 0xd840ab81a91435) (w 0xb8c534827500c2 0xefc39b8739094e 0x16c0ab8a1a84eb 0x2b9c0508dc486c3)) (q (w 0x4c1b08cc700c2 0x1cdc39c84a705c6 0x94413a4361877e 0x864179427586c2) (w 0xd2c18842f38622 0x1ce42bb8cc686c3 0x1c663188a748c23 0x1dce272854f0ed5))))) (q (q (q (q (w 0x1f5c3ae81150485 0x21161b18ae09043 0x222e313862b0271 0xa5e3a182970e8d) (w 0x223e2d685ab0021 0x83245bcabd0cb5 0xa5c69941ed83da 0xf5c0cf8a0a91b7)) (q (w 0x1b8c37284db193a 0xd246b1419f85b2 0x17c2528e508693 0x1021ebc433002e) (w 0xaf44fe40f981f2 0x17bc44f443393f6 0x1aec35c8010894b 0x13d42a68f76913f))) (q (q (w 0x27ac4f0802b13aa 0x1572015c9b705b2 0xce41688c0b151e 0x1292483c0b7038a) (w 0x107a4adc1f70c52 0x1c0250dce6d07da 0x194a532c67b09d6 0x17bc33d8705092a)) (q (w 0x192430e4a698d5e 0x1e403b801094df 0x3a7474a407580ea 0x18a4165822c80ef) (w 0x2a3e34a89f480f3 0x84661482110d15 0x17bc00883c31be5 0x2ace0bf8bca952f)))) (q (q (q (w 0x106411388fb061d 0xd64071817b02de 0xb94780417b8792 0xc3c0e68f0091f7) (w 0xf241ac817b11f6 0x23ee25387d282f7 0xc3c05f827f00c2 0xf241ac82e7169e)) (q (w 0x188410f8422817f 0x213c38a8e8502a6 0x3a3c18b83111f9a 0xf241ac87d3094e) (w 0x184447d8210843f 0x87c314817b0a4a 0x2b1c1e48359017e 0x1b0c7548c28817f))) (q (q (w 0x37c74580c30c4a 0x3a544818e9b00ee 0x2fc17081f7155a 0x17cc07e8b4e80ef) (w 0xc3a05fc7150be2 0x30e1ac83c9161a 0x63c790895f0859 0xb14211841b01f6)) (q (w 0x1f4c253884f00c2 0xd6461480c305c6 0x3f8a061c0770792 0x30a4030857b058a) (w 0xf2406387d3094e 0x12f4113842281f7 0x3a54481834701ee 0x30c17081f7155a)))))) (q (q (q (q (q (w 0x1dc05f83c901f6 0x2acc4af40bf86b2 0x337a061ce850c4a 0xb2c5878ab702a6) (w 0x2a5a07bc3c906b2 0xafc113822511fe 0xb9c03a8423083a 0x39e418b8fcd05c6)) (q (w 0x285c34081930182 0x1dc07b80bf0cfe 0x4203bc3590792 0xfb41ca40bf87da) (w 0x3ee54589ce81ef 0x10ea07ec62b1fd9 0x391c537417b88a2 0x23ca0c9c5ef0936))) (q (q (w 0x8462f786c1116e 0x74a10fc3910bf1 0x1a544b9422584fe 0x5f4289427f92f6) (w 0x114428985970a2e 0xfdc008417d8be2 0x17a46b4434787f2 0x126e12b8bee8723)) (q (w 0x3caa2fccdb10331 0x39b41cb467f85a2 0x23ce2c28c22916f 0x22d2461ce6d1185) (w 0x27942c287470862 0x10c64eb89cb13d6 0x197427a854b10b9 0x54c21182cb0862)))) (q (q (q (w 0xf541f783650af6 0x326c25383b91d02 0x9442a5857915aa 0x273c34b8c5c91f7) (w 0x10c447d89d51392 0xfbc0a984230596 0x3a0456a857b07aa 0xee464d865d094e)) (q (w 0x9442bc854b06ca 0x39bc2d680108863 0x1cda2bccb010ea2 0xb447bb48fb9852) (w 0x12ee25d89e491ff 0x233a537c58501f5 0x228c5c2872b1cd2 0x23944fb8b35107a))) (q (q (w 0x11843b78d891ebe 0x9441b58a6f01f6 0x233a537c43118de 0x20f456885051296) (w 0x82a4a5c85510a6 0x20543084a978792 0x15344ea46119b5e 0x2ab61a68ade902b)) (q (w 0x3224559c17f0021 0xbca570c74d0e9e 0xb8c60d83b306ba 0x2c363618cda95d7) (w 0x196632a84cd0cb1 0x2c5616c8de91a29 0x28da58fc2e30735 0xce416887750b8a))))) (q (q (q (q (w 0x1acc35a80108b8b 0x39dc75384bc8d6b 0x2ce60fb862918c2 0x42178c2f100e9) (w 0xa74166459f8b3e 0x167a5a9c41d0846 0xb9c03a459d8b3a 0x356c39b459f85ca)) (q (w 0x53c4974b638e6a 0xf2458786850df6 0xc361868962829f 0x2ff23ddc7bb0a65) (w 0x3124008492f980a 0x23ea4b1cc4f186e 0x21fc39b48fb87a2 0xf2439d487f8e72))) (q (q (w 0x29c6538861c96df 0x14125bec69516c1 0x20e43008b938606 0x287a5d2cbf510b6) (w 0x19944c44a1f8586 0x2b8c0b785f89777 0xa52571c2e1065e 0xfe4008429580f6)) (q (w 0x54c71345798af2 0x280a5e0c5d900ba 0xa6c3814a038c56 0x104c3ed4bcb8552) (w 0x1cd439b8aaf0e3a 0x2f361ed8f0c8fb7 0x2d2431185f30401 0x2f3e418807f08a6)))) (q (q (q (w 0x25fc4d585b91b75 0x2d0c4f04bd99326 0x25b45b289729687 0x2892551c1c51546) (w 0x2a8c4c489650bc2 0x26745b289969547 0x260a551caa317cb 0x2fbe4cb896d120e)) (q (w 0x31645ec8aa309ea 0x107c5e7889f07da 0x1a642a5865d1c06 0x1a14518867916ce) (w 0xcdc3ed8b0f02a6 0x26925e7ca750e3a 0x13c25fec9c705a6 0x2a0c5e744f185a6))) (q (q (w 0x130c5298708979f 0x334c1bf80e30a36 0x107c3d68a1b0022 0x1c86390883086ff) (w 0x107c390837f1e41 0x1a643418a8306ce 0x1a14587815316ce 0x1f6c33c8bcf0e3a)) (q (w 0xe5c0da825a86ff 0xdfa0dac14d123e 0x18721bfcc77064a 0x60428780dd1d16) (w 0x225c2428cc30022 0x272c5d9898281bb 0x13d45514485939a 0x121662c8be5090a))))))))) (q (q (q (q (q (q (q (q (w 0x188c30e81b30401 0x2d0c24280dd0a16 0x10440b68c5917b2 0x14841a88c770586) (w 0x1c7438d8a75066e 0x2d9c2a586830cba 0x5343428a310cf2 0x1bf43798b0f02a6)) (q (w 0x1c7206ec7db06fe 0x1bcc06e874f0822 0x1d4206ec7db06fe 0x104675b837f8b3a) (w 0xf0a055c0ab00e9 0xb4c4be43c38be2 0x71400c44859302 0x2c3c06e8b5a8033))) (q (q (w 0x13d44cb40dd8fb6 0x1c862a68e588de7 0x26e44d487cf1395 0x1eb64ea898312da) (w 0x25a23edcbef1351 0x20c64c9897f0642 0xb840a7830d1599 0x13d44b6430d9206)) (q (w 0x2a8e27a8982912f 0x1c4427a85b91391 0x14745e8830d0de6 0x2a8c3138a7d06a2) (w 0x251c44b80dd0c5a 0x53c39b489796ba 0x1eb20a7c35d0792 0x189c31687db04ea)))) (q (q (q (w 0x225c06e8b5d064a 0x25c244bcd8509ea 0x261e4cd89870642 0x1cd45b1840d10c1) (w 0x108a430cb5d0e6e 0x1a0c37d8aaf1076 0x2d9e6c8874a959b 0x88c2c284f1132d)) (q (w 0x2d545b38e59090a 0xfcc43086910d6a 0x326c39a854b07aa 0xc344098b5d159a) (w 0x18b41a8862717a2 0x37444b8947064a 0x135437b8420861b 0x3842878011154e))) (q (q (w 0x127c1868ba10a1a 0x251c14a8b631496 0x29f45ae86270c5a 0x3741a88acd0e6a) (w 0xc362ba8aae852b 0x2b3439b8735052a 0x14c214ac35101ba 0x18b40a744859a32)) (q (w 0x225c72c414f81ba 0x15346648fa289ab 0x206426a88690a96 0x204c14a8b5d0fb6) (w 0x53c4c385df064a 0x3743168627112e 0x326c2a58df489ab 0x261c26a8c5918de))))) (q (q (q (q (w 0x225c06e86270c5a 0x13566c2814f052a 0x25f4278cdd312c9 0xcdc41883db146e) (w 0x204c4c3851d0e3e 0x21a43b88e091b0a 0x2d545a087b90fe6 0x13546e088eb18b2)) (q (w 0x18b41928295029e 0x37644b80dd0c4e 0x39aa0a7c2d30f71 0x3a14538429588ca) (w 0x3d12173c2e105ce 0x35644cd43259c82 0x13564b889cb13ae 0x267a287c8411bd5))) (q (q (w 0x24dc4c147b9973e 0x25b44e589971352 0x268c190898e9083 0x2a6054897a90c3) (w 0x1f40c8859b0bb1 0x218643089788bb3 0x261244bc3db11e9 0x16142d748f58642)) (q (w 0x24de3358a588b5f 0x27fa4b8c5990e99 0x230a51bc9f91156 0x31bc64d83ef094e) (w 0x15fc201801094b3 0x2bc22bfc75115fe 0x375c4c84a7188a2 0x2b364f989a513f2)))) (q (q (q (w 0x26ec4e08ab51301 0x15c578c9bf12d6 0x2abc5258f6b15ff 0x15456a87390fa6) (w 0x2d8e06e838b018e 0x27844bd8ab51321 0x2d8a55ac9f313f2 0x148c69a4b639b0a)) (q (w 0x106c0b88aa696cf 0xd7457f4aa78846 0x2abc13d8ad5154e 0xe2c063805516b2) (w 0x15c42b68a3101ba 0xb9a02acd8516c6 0xb9e38a82e585ca 0x1702518cac70715))) (q (q (w 0x2b541c54aa786aa 0x2dcc13b81d695ff 0x14ec0208277965a 0x170229dc62b06aa) (w 0xd5413b45c186d2 0x17c47642778c56 0x236a0d8c1b103ae 0x16f446781870756)) (q (w 0x20f454688531146 0x16146f588391532 0x1ed20c3c92111ca 0x398c5028d6b07fa) (w 0xb3c16889c11362 0x27942ef8bf5029e 0x2cd441c877101fa 0x13d42a685210b62)))))) (q (q (q (q (q (w 0x27da07ecaff139e 0x19744e08c9b030e 0x13d43b8875b029e 0x177c4e78deb0a9a) (w 0x2dc31589e50716 0x27e407e8975153a 0x61e2a68b2e81fb 0x75e742851116e1)) (q (w 0x188410f832b1d21 0x30a195ce9b07e6 0x3ac452982eb05da 0x28142298d6b02fe) (w 0x1b3c0eb40c38a42 0x30c38a8eb083af 0x281422981d702fe 0x30e1ab85211ad6))) (q (q (w 0x16ca06ac0d51d15 0x273a0ebc2d1038a 0x27b402a85e10e42 0x14465528d5c86af) (w 0x16ce034806b0d59 0xada310c1130f11 0x8540b481e1018a 0x1f2c3f98869115e)) (q (w 0x153c47940c583c6 0x1ab63188722856f 0x1cda14ec29d1d0d 0x842367c3c900ee) (w 0x182108c5ef1142 0x107420d815304f6 0x31bc39b8721894e 0xbc23c4c3e90772)))) (q (q (q (w 0xac456e42ef85de 0x2dc48542f19b9a 0x25ec4c889a5067e 0x2c8c4f047b5938e) (w 0x108c14e841c9143 0x25bc2c2896c853b 0x1b1c1fc800c91e7 0xfe6628874d0ea2)) (q (w 0x242e4478e3f0019 0x3602529c19516f5 0x26e2479c96f11e6 0x25ea56ec4f50c32) (w 0x2a5429d48f391e6 0x38a591c0c30a77 0x4c09640e38026 0x5600a812c8027))) (q (q (w 0x1d204ac09500e9 0x28403a412d85da 0x28e05180748143 0x1d2094c12900e9) (w 0x37c03a40bd817a 0x48e091807481bf 0x4b203ac11d00e9 0x338402a411d85d6)) (q (w 0xbb61708348825b 0xa4a1a4c8c318dd 0xbac5a542938246 0xe618c80389187) (w 0x842351c5e70d45 0x3740a342118d82 0x29be2d88a6e828f 0x2cb64ef84e513ed))))) (q (q (q (q (w 0x275a489c9130a05 0x35aa597c9e900a6 0x163c7dc4b4b8a3e 0x5940b58f0e8b1f) (w 0x2d663af85fc82d7 0x2d8e38687110b85 0x106a40dc5891035 0x393a5b8c3f5069a)) (q (w 0x26ea2d5c5ab0b5a 0x2cdc4e3858519f6 0x20e4405852d0b06 0x39a409f81350a06) (w 0x1cac5c78675137e 0xbd446889410e5e 0x1b7a2d6c55509ea 0x1b7e49d8b4b03e6))) (q (q (w 0x2dee33781c30c09 0xa2e25f828b0f0d 0x12fe2ce83470ea1 0x270c5b4851d10f9) (w 0x108243ec59d097e 0x21f25b4c197069e 0x2d8c6ee412b8256 0x344c2d5487d837e)) (q (w 0x160c3a7853108be 0x26fc4058b370d62 0x140432e86651072 0x155427a89bd10ba) (w 0xe2c4dc80dd138a 0x197c1e789be8b57 0x26ea59bc4f510ba 0x270459b854d0256)))) (q (q (q (w 0xe2c4dc89bd0b56 0x22ec62c8a248257 0x21544518b850b5a 0x3d5406e8d4f138a) (w 0x23444a0890d1afe 0x16144de84f50bbe 0x16ae18c89bb0a9a 0x31f2281c8390a05)) (q (w 0x177c4ca8c59016e 0x33ec18c89bd09ea 0x271c6c2896b0b56 0x16ae1c589b90256) (w 0x16b62d58dd9134d 0x6e470a893319d9 0xd446af8a671382 0x36144de84f50bbe))) (q (q (w 0x16142a685ab134e 0x4ac4e385ad1376 0x26e2095c38b1372 0x16146af45ab825a) (w 0x2b3c4dd45ad8a9a 0x26e427a85a69177 0xdb628e836d1b0a 0x2f0427784951e21)) (q (w 0x26e42c8815d0ba2 0x14741b689c50aaa 0x18ac4ca89bb0a96 0x57609588bb0c4e) (w 0x5721b6c59f0e2d 0x3d920aec9bb19f6 0x5742d8854d0b56 0x16ae2d589c482bb))))))) (q (q (q (q (q (q (w 0x27122e8ca6d0255 0x57446248bb91d6 0x189c53a8995016e 0x57428448c58256) (w 0x260419f855c91a3 0x2f0c4df86af1c32 0x1974468883f1472 0x26ec06e89c50ffe)) (q (w 0x189c53a8995016e 0x25ac46288a30256 0x17462e885210a3a 0x26544838a9d1301) (w 0x1ffe701896b14ea 0x13946cd8d8512d5 0x20fc413862b1302 0x4ac3ff85d11382))) (q (q (w 0x26ec45588ba8fff 0x20fc51c86c50ffe 0x17444e0815d0a02 0x1ffe09689c48d8b) (w 0x1c3427a863f0b55 0x1b142e889c102ba 0x1b1627a8b828b57 0x209c6cd80c312d5)) (q (w 0x4ac2728501107e 0x27042d589a702ba 0x231638688bb8ba2 0x10e408e84511405) (w 0x4ac46289810c56 0x23162ee85ab134e 0xbac170804104ed 0x10e631584390d7e)))) (q (q (q (w 0x269c4ca8d4b0b4d 0x18444e245a78b56 0x140441e88a31926 0x1c342e8815d0b4e) (w 0x17742f089bf0872 0x26ec09585ab134e 0x14c3ff415d918a 0x2bc445d85ef15ba)) (q (w 0x269c061815d1302 0x27044dd85ab0256 0x269c061853b0ba2 0x269c6ec812b0b56) (w 0x223c3a8412b8b56 0x9140d2415d868e 0x169e0cb88448873 0x2af22d5c6291c31))) (q (q (w 0x2a22241c4a50906 0x4ac4e146a98d52 0xcb625e832c8d7f 0x1dec47b81c70c09) (w 0x1ffe2298512897b 0x22ee05281750029 0x5d645d81750025 0x18245dc6b70709)) (q (w 0x107420d81950592 0x19944b948c5878a 0x24365dd833d11a3 0x24344c7833d12f1) (w 0x73c04f8a7a921b 0x289c170805f1dce 0xb845f081d2839f 0x73e51381cf1266))))) (q (q (q (q (w 0x25e419f89a30a7e 0x288c19b8efd131e 0x73c77e496b921a 0xcfc7ad853f066e) (w 0x288c4b588d11776 0x3a7417641cf921a 0x25ae1708fc2921b 0x26061f883f30021)) (q (w 0x73e0e78d850a7d 0x26562e883b30415 0xe024d3c66513b1 0xda4ddc6650cee) (w 0x13b201bc45108a6 0x35410f44ed893e 0x35628b851301b2 0x37a0e6c1cd00f1))) (q (q (w 0x114422980e104ba 0x26f602b812a843f 0xe2c513825115fe 0x31dc67449bf818e) (w 0x278e33289e29407 0xbd42d880c700ad 0x153c6154a899406 0xe941698a891402)) (q (w 0x1c9c50181cf1776 0x1c0c26386d89407 0x16942d080108db3 0x188e4af86229513) (w 0x4ac17483fd1a91 0x2af619088d0953b 0x280c54e4add9776 0x289c7ad8929134e)))) (q (q (q (w 0x14fc674889f01c2 0xd4429f49298e4e 0x14fa54ec727065e 0x1c5430e8af18c4e) (w 0x33a44948727153a 0x14fc31387008c3b 0x146c30e8981098a 0x24a4674865d0e4e)) (q (w 0x37c5788a708c3b 0x2f5467487270c3a 0x166c008461d9252 0x3a6c30e49298b2e) (w 0x2cdc0708a9c966f 0x2a7630e8451023a 0x248c19a8af1043d 0x4746748727153a))) (q (q (w 0x87e59b861d08a2 0x14fa30ec59d0e99 0x2a766748727014e 0x189c5018a751eb5) (w 0x280e67487270a7e 0x15fe2bf84c515c1 0x269c2bf8a030ba1 0x189c32e8701153a)) (q (w 0x15fe67487270a7e 0x269a2e8ca271eb5 0x37aa501ca03153a 0x24fe49f8855107a) (w 0x14fc49f82511401 0x174446889a70e4e 0x1c9c5088ce90a7e 0x1c9c290853e8ba3)))))) (q (q (q (q (q (w 0x4ac54e85d10e4a 0x197438084d71406 0x15fc674853f0c4e 0x189c701457f8e4e) (w 0x1746393853f19d2 0x29d47ad80b7117d 0x1c9c29f8ce90c4e 0x42c4dd4725907a)) (q (w 0x1d0c3a2858b07c2 0x234439288a31162 0x280453a8f5b0ba2 0x1a4429f86270cea) (w 0x1adc508889f02b6 0x87c5118ce90afe 0x94409545d18e4e 0x1a4429f8a130e4b))) (q (q (w 0x33a42bf86b71422 0x1744393821f1446 0x73c5f38bba8aff 0x22c43f485d115fe) (w 0x29d47ad82d10afe 0x288c29f8ce90c4e 0x26fa0e7c727043e 0x17440e788d10b9e)) (q (w 0x1c9c674853f0c4e 0x32346428392839f 0x28e460a8ee2843f 0x37fc0568507107e) (w 0xd9c27a84a31256 0x128e27486bc8727 0x32ea2bfc1cf13c5 0xaac21045d18ab6)))) (q (q (q (w 0x1ade1658e190db2 0x1c9c674821f0a7d 0x84c1c98adc8d7b 0x13d44d38cfb1eb6) (w 0xe2c50085850aaa 0x14fc0e786bd1422 0x2af235ecce90e4e 0x73c1c58a0109ea)) (q (w 0x1b665dd87270a7e 0x28042aa839319d1 0x1c9c29f81cf0716 0xe4c10986d88727) (w 0x3d6c393853f19d2 0x1a4426b8afc8727 0x1adc70c870b0306 0x1cfc31683650596))) (q (q (w 0x135c63f8bba89af 0x33a432e8393134e 0x13d42aa86bd16aa 0x14fc0e7838b1402) (w 0x33a21c9cf5b0e4e 0x14fc1c98a11043e 0x14fc67d83938e4e 0x2423544d78e4e)) (q (w 0x16ec4158bbb09b2 0x214c6b38ab10a62 0x2a6441e880b104e 0x2cd469d8839107e) (w 0x33a42bf8b450cea 0x280427a85550d7a 0x14fc1c981cf0716 0x19dc26b89a70e4e))))) (q (q (q (q (w 0x1f220e7c66512a2 0x32144854393838a 0xfa472244d79912 0x15fe2f7861889b3) (w 0x1ca22c7c58f1861 0x2eac4cc46b7815e 0x1b663358dd90d7b 0xf6c38f83370f8d)) (q (w 0xdac53e8c591326 0x15a3e4c9a115a2 0x1cfc3e489a10a3a 0x1af628e86bc8f93) (w 0x17f436a86b711ad 0x19ac35e89a08d6f 0x2bcc54c86b68d7b 0x1c7c4b383370f8e))) (q (q (w 0x31643d483db1b0a 0x1f2435e89a10db2 0x24e448288c906d6 0xdfa35bc99f0cd6) (w 0x2dc4b6437f9cde 0x1b562aa8b348d7b 0x6ac4b3833d1325 0x1b661688b648357)) (q (w 0x177c0a7caab029d 0x1f023e4c0b70f53 0xaac79b47c18b32 0xdde34d837691a3) (w 0x1b7a34dc5ef1e75 0x11441b646df9186 0x28c38b46158c2a 0x269408389f88147)))) (q (q (q (w 0x267a083c9ff136e 0x230e4e78d731bd6 0x1c9246bc5551155 0x153c7d2472580ae) (w 0x1b8469786249217 0xb841b0493f8d22 0x269e0dc8a8686c3 0xa761e4829d061d)) (q (w 0x221a187c39f06c1 0xb9423f845102f2 0x5e62f787170b3e 0x31a2172c5ef06d9) (w 0x289c392836195fe 0xdb628e8c69011a 0x4ac046817900ad 0x14741b08c6904a2))) (q (q (w 0x67c6ab8a289377 0x1fd45688885067a 0x252446c8915130a 0x22c445788b312de) (w 0x284c2af85690ace 0x4ac39388a119d6 0x67e1b08c6904a2 0x22c44dfc3291de9)) (q (w 0x12ac1b949e38a3a 0x2b6c7bc80e10022 0x373c5ef83d507be 0x15c17882e113c6) (w 0x24544a4808d0a4e 0x4ac1b0898506a2 0x67c2af8c6904a2 0x28b433088a10d2a)))))))) (q (q (q (q (q (q (q (w 0x1c9c1b68f6f1376 0x228a0cfc5210a3a 0x14740cf872b137e 0xdb65e288a285e3) (w 0xcfc18343738e56 0x88c4cc8a45074a 0x234128812b02f2 0x25bc17883731392)) (q (w 0x228c3f489850a42 0x19ac28e819f0e56 0x236a046c51d13b6 0x16143b7892111ca) (w 0x1da44fc42f19036 0x1cac13682f11322 0x214c45188f30e5e 0x2a6441e8a8d104e))) (q (q (w 0x13d42808839107e 0x1da6056830e85e3 0x23246dcad10575 0x148428e819f05e2) (w 0x147439380fa811b 0x1bbc509408d811a 0x3fa479c9ab13c2 0x166c7f749bb874a)) (q (w 0x145e28e8dbd0a2e 0x41a073c0e713d1 0x944784812b19f6 0x31c57f899100aa) (w 0x26fe6ec8f08820f 0x27a44fb869313e1 0x28063488b9893c7 0x4ac16c8efd1475)))) (q (q (q (w 0x27b42f38691070a 0x3d044fc80c7139e 0x27e450089b113ca 0x1f045974a019e82) (w 0x293a501cb5513d6 0x280c61987c100a6 0x28044f18f4116aa 0x278e61989ea80a7)) (q (w 0x1402500cb9f13f1 0x218c3b8884b0aaa 0x102a500c9d51402 0x273c5cd8a39114a) (w 0x280677e8a010d2a 0x280e3a68d17111d 0x280650080530d22 0x3e043e0818713bd))) (q (q (w 0x3bf450089d3143a 0x1f0467c83729403 0x161460e4373939a 0x2762508c54f0e56) (w 0xdcc4f98a1119f6 0x24da1b9c9ed139a 0x27341b9899d0aaa 0x28044f8898913da)) (q (w 0xdce0298efd0c56 0x16c4516811b13d9 0x2be4217493793e2 0x111422c882315e6) (w 0xf428e85911b7a 0x24dc4ec8d3b1312 0x14c1b98efd0c56 0x36f42228458885f))))) (q (q (q (q (w 0x262c6b9803d0b22 0x10bc34a80530c56 0x3dbc395405386e6 0x28e441488a500a6) (w 0x31c7c08efd10c6 0x2e6c217869506e6 0x41a029c42f1dfa 0xdcc0638053137e)) (q (w 0x27540c386ee820f 0x178432f810700aa 0x204a1b9c9f313f2 0x212c6c2851d15f2) (w 0x18ac083805506e6 0x17e21b9c9f913c6 0xb84571829d07e6 0x1d341fb888e853b))) (q (q (w 0x10be34883f78e9e 0x15458b437386e6 0x36140ea49378f82 0x30a4291887e937f) (w 0xd9c64d83b90e3e 0xc844b9810700aa 0x18ac4df86951312 0x3d9a291c3731e82)) (q (w 0xdcc34a8f410c56 0x18ac17a89bf0a46 0x372a291c3731e82 0xd5c72c84af0aae) (w 0xf441186690cce 0x273c4c588191476 0x178447289551ae6 0x18ac08380550d2a)))) (q (q (q (w 0x2ee21abc3731e82 0x85c4d781b90792 0x3c7c49f81d9067a 0x1b742228a3b0bba) (w 0x208c22e84590dc2 0x27344f686910f96 0x25cc01e810700aa 0x3d0431589891b0a)) (q (w 0x154c3bf46dd86e6 0x2bc3b08501016a 0x2dec28285e30bca 0x1b745798a991032) (w 0x25444e6898912e6 0xd5c4f6891d11c2 0x15429185b71b0a 0x1cfc7a0862b020e))) (q (q (w 0xd2c54b40af86e6 0x4ac16c89af06af 0x41c19085b704ea 0x3d0431589890e1e) (w 0x180236ec3730e7e 0x8ce5798a990466 0x1c3c34a83571361 0x16dc13a812b05b2)) (q (w 0x2bc083873f0a46 0x1b744b9435786e6 0x2be0578d8506ae 0xd5e4e786951399) (w 0x41c02a837309ea 0x241c13f40af815e 0xd9c2db89af1312 0x1c7453a8a8315aa)))))) (q (q (q (q (q (w 0x1a547a0873f015e 0x2eac56789da820f 0x2bc2fe8a39114a 0x27b42f087271dfa) (w 0x2bc541427f820e 0xb6453a876c86e7 0x16da291cacf1b0a 0x148c4e08275137e)) (q (w 0xd5c27a83731362 0x9fc4fb80af00aa 0x16da13fc73f020e 0x1bbc13f80fd14ea) (w 0x41c39f80af159e 0x3f421789f881fb 0x9fe3488384820f 0x3f434883f713c5))) (q (q (w 0x142c3114107820e 0x1d343a78e7b1602 0x2bc38e43578e36 0x2694483899086e7) (w 0x3f43e0897b136e 0xd9c1a8836506ba 0xd5c55a438586e6 0x2bc1b280fd0d22)) (q (w 0xe14083837306ce 0x41e1688acc81fb 0xd5e063805513fd 0x27541288cfb1d69) (w 0x1984393872b0aaa 0x41a1b9c9f313f2 0x1c7c4d289b706ca 0x212c28e8cfb1bb2)))) (q (q (q (w 0x61a083c37306ae 0x27542f089f90cbe 0xd5e4f9810713c2 0x41c1ab80551e11) (w 0x5c45b5819880ab 0xd741e4841b0846 0x228c1948b9e820f 0x27cc4fc805506af)) (q (w 0xff41fd801080ab 0x24ac6ff4373872a 0xfde0c88a1a870b 0x94442588d713a9) (w 0x361467d87b4885f 0x27fa217c66b085e 0x1b6c02a842f11d6 0x142e187872e885f))) (q (q (w 0x216c6a58bf7136d 0x204c0e285df150e 0xe2c42589eb1322 0x14745368cfb134a) (w 0x2692217c42f13f2 0x142405680b70a16 0x152285ca9915a2 0x148e1c58179144e)) (q (w 0x27ac4998a39134d 0xbc42808d4d107e 0x278429189d51096 0xd4421788a113fe) (w 0x228c618812a85e3 0x1424064883d15be 0xd4419f80b701e2 0x3c417889a481e3))))) (q (q (q (q (w 0x25ec01e850b0f3a 0x10bc45089ff1322 0xbc67ba85b881e3 0x212c21788a1146d) (w 0x2652285c9a50a46 0x35344f5802b0bbe 0x148c425850b06ba 0xae078842f134a)) (q (w 0xac17a82d11685 0xae21780f1136e 0x139459a8a9b1b35 0x4b44fc89d5102a) (w 0x26444bd802b01ba 0xae6c2842f13c2 0x1c5a078c0f3013d 0xf54572442f85de))) (q (q (w 0x19d45c38d3e8a17 0x9f40aa80608a47 0x265c02189b884fb 0x4fc07a40439306) (w 0x35c197413f8276 0x28bc39c40d79ef2 0xb8477245b78e6a 0x188e314811e8b73)) (q (w 0x19860638aff0055 0x3f8421086991d45 0x24d236ec2c3032e 0x173a370c33f15fe) (w 0x71449a86ef8c56 0xc1c18586e11262 0x1b861c583a505a6 0x24d447783370709)))) (q (q (q (w 0x2dc49887e70dde 0x25641c586e1015a 0x157c2aa8949128a 0xe165688c310fce) (w 0x384c35a8c510c39 0x1b860a189608c3b 0x73a377cad11131 0x71453c470f8c6e)) (q (w 0x67c618471b95e6 0x273c38d8aa31182 0x50c2ef881909ea 0x1c6e39f8ad105a6) (w 0x35141218d1d1c75 0x34dc6ee85e30bf6 0x201c3f383a505a6 0x199433a8677070a))) (q (q (w 0x1c6c46789ca8e9b 0x30c238dcad1074a 0x1ed6393876d9122 0xc1c4c183371119) (w 0xb4c4b686bd1966 0x22644e746bd874a 0x2b4435e85cf0c4e 0x1d3439846bd8fce)) (q (w 0x13d447289210aaa 0x22646a68ad1074a 0x1af6568871b0d7a 0xb4c18388ef1ae9) (w 0xcdc1b2871b874a 0x1ed43f38d850d7a 0xd9c38d46bd95a2 0x262a38dc33706ca))))))) (q (q (q (q (w 0x189c3158d731966 0x1c6c44c87650e9b 0x1f9c56883a505a6 0x195238dc6bd0716) (w 0x3d3c32e86af0906 0xe94393836b08b6 0x2b4444c874d0e36 0xe943f386bd0716)) (q (w 0x3dbc618448385a6 0x17bc7a7474d8e4e 0xe2c1d287270906 0x1c6c44c874d0d7a) (w 0x1a408b448395a2 0x1c6e19d8c068d7b 0x6ac4bf833b12c9 0x120c330474d85ea))) (q (q (w 0x1c9c3e0876c8cc3 0x27523b6c66115a2 0x2b441d2876d119e 0x1cba241c6610906) (w 0x120c56883a51a22 0x6746524661818e 0x18823b6c52b1ae2 0x3ee4193823d0222)) (q (w 0x23a44928385100e 0x187433046218906 0x28323dac48313de 0x1ed2409c92511d2) (w 0x1c3e568845b0e1e 0x2b443878c511e0d 0x1c3c78347b5874a 0x12fa387c3a515a2)))) (q (q (q (w 0x1ed438788e1989e 0x1b044b846618cc2 0x16642d488e08e1f 0x9861308fb88b53) (w 0x201c169876d1bc5 0x2b441d2872f08b6 0xc9c35e81a28edb 0x206408b81631f72)) (q (w 0x201c16984ff0162 0x42c1d2872f08b6 0x1f74121855515a2 0x37743b387830f56) (w 0xe1440382d301da 0x50422d8491003e 0xc2c56883a50e5e 0x73c31b87e7074a))) (w 0x5061698ad108b6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,17613853160288775911932482322849480708),(3,139101912670389),(4,1477237307122982937),(5,22079619108),(6,136903023509662),(7,139103993340091),(8,13825851550),(9,981874339568910491),(10,981891931754954907),(12,29319808685306892171681817),(13,1035949973911912598),(14,145138219417609),(17,369325959327064084),(18,17114603703),(19,72846599242925462586622112),(20,1614018),(21,139654688211070),(26,1139539913106489500),(27,8892375605648502759575),(28,873801144329355414),(29,76775054542658520262819899),(31,1468229558850871362),(32,1245321),(33,72543592795062385859616858),(38,15089778950057228369924),(39,139104127639741),(40,68726725337185),(41,76171514195262914429968495),(42,1144051210657808510),(43,1144037462735388731),(44,1148544913539260591),(48,13691617436),(54,14942214005766452543494),(55,98966986522773),(56,855785096552456355),(57,27985281116),(58,873801142919995547),(59,1139541013356257449),(60,8892371076208338976932),(64,101561870416197144065417241),(65,11437233557519181594646),(70,76775977105061431850893437),(71,8560118005450527793189),(72,23891640423),(73,8781713157805590405283),(74,13020446739),(75,24764096619),(76,1270064574820999191),(78,124824616366432827151122451),(79,55617266225360728415731863),(80,106663500800149),(81,124257834385557),(82,106663500800151),(83,136905372786913),(84,9372081028507381202968),(85,7158138430403755819156),(87,1121528264315969647),(89,11363613216609780801565),(93,10182836931263069331474),(94,873797844385079445),(95,113262516986030),(97,136904701304985),(98,566250962322759596926608412179355490615302),(99,2089179),(101,7748194934382456952470509958856710),(102,84626873656075871471214600),(103,1252017190694215698),(104,136354476015709),(105,873787398823288983),(106,1044962121640099993),(107,69823066997088299727077529),(110,16980582641),(111,106664910143639),(113,819744752983539863),(115,9372081028507380973679),(118,208915598319661),(119,208915598368813),(120,55617266225360728751276183),(121,6789217068525412442264),(123,846779546229620895),(124,14563860617),(125,1135039062526869594),(126,136905305702511),(127,1387141674270367769),(128,208915598680141),(131,9335174020761698828440),(133,208915598319645),(141,68727060832348),(142,13020618931),(143,136355080093915),(145,873801142920011931),(146,986394981894971547),(148,986394983572717723),(149,16711630906),(150,16980582619),(153,2535556245423290383498347410407428),(156,1080956278068961333),(159,10330451431642890444808),(160,15385147552511123955748),(161,69827377897575),(162,4259959620605676836568078430263458231425744900),(163,76473450340096064543514683),(164,10403119253),(167,441397847418904596),(168,9298226478424239046832),(174,17114448046),(175,210015244001311),(176,8377100688286760867958216534483026),(180,115463853326510728799469599),(181,94909827262577443265282079),(182,1139547607674609832),(185,122608164405407),(186,119857237680279),(188,1058472920723398824),(189,1040455772294119619),(190,1044962122244227267),(195,59380205363291),(197,1297054836638056472),(198,1297089471455674396),(201,8744815164409612288203),(204,1008894837821505688),(207,1144051209113411677),(210,128451984121095870547787811),(213,819754098428944425),(216,72846340929936893397999778),(218,579422738547701204470283468957),(219,4686036004055584063548),(221,68726724984868),(224,14499577742229806120964),(228,193520556802065),(229,71335294173751263377039523),(230,72846303856305310170136739),(231,15704498285),(233,94569275629730),(234,8855193843688383594549),(235,3984938117768413618217),(240,1612358492499599401),(244,10846928735012546469922),(245,10847144907794660253730),(246,93699720585582987004280887),(252,1148518522038804630),(253,1044962122311000235),(256,819750800968704162),(257,1035923583082487970),(258,1148554806459416726),(259,1035927981531652258),(261,846777897162915922),(262,11437553315291949621270),(263,14094897809208430526543),(264,9408897950511454011578),(265,1121528813467369641),(268,11476992165),(269,89464310932993562019962888),(271,17114800369),(273,1008908583192756275),(274,130303403532450),(276,1085470876840091808),(280,70124486750208470048587912),(281,15385413320422663667794),(284,1333096279584350225),(289,6369414459848786694579663816376346),(294,9187537021625664159913),(296,16711901371),(297,71939794188743397875146910),(302,8892375605648972603550),(304,6369414465592881451719680963493925),(305,100617059377302),(306,139104060088493),(307,1657386792661942317),(311,1053939631262097570),(312,1053937981793280162),(313,70729171052474814881349786),(314,139104932552885),(315,75264155491030419136331912),(316,76169337236240345477677212),(318,112162870960277),(319,17114292335),(321,873802793664045225),(323,752757008528485587979675664392),(324,1720444884227596335),(325,117572131562575955409108998),(326,93696436745360302324047897),(328,1711436585461260333),(329,8633950029289935356063),(330,17780270328602092265278209970992627716),(331,210015244501039),(332,846779546632339631),(334,626470203692549404820216545432),(342,13356212885382383886439),(345,13577312605488443400233),(346,1369121227842879528),(347,4686036005156035502171),(348,1369155862660481064),(349,1711436585461620827),(350,4686036005155095937084),(352,72846340749794557503545480),(355,72846340749793457857699976),(358,1080961229026328744),(370,129208120000693),(371,1044962119291134120),(374,104465887043737),(375,13020651699),(376,53329871052825),(377,465521978842587035801467789464),(390,139103322218685),(391,1121496924677111869),(400,45083533844505),(402,8855513644349353476263),(404,3449189),(405,1044962122311131319),(406,70126220951325229083672742),(419,17114448063),(420,1139547608614158523),(427,25569402987),(432,1121519463859986525),(438,25569230939),(439,118479416146543790858043398),(440,948299853193923863182257569851),(441,7600905337914900496554),(443,118478899786350502980222982),(444,123707340300436),(447,140203236532414),(448,579387977797812130688010534940),(450,1878069768050090001),(451,9372081028507381432372),(452,932356736383549611),(453,16711991515),(455,572019282264277054),(456,1878057675569782834),(457,138665909085562366276973805576),(464,117572721930475793989894150),(472,309512817329053221160864653332),(478,102816619602077),(480,139104060448955),(481,1044962120767660190),(482,13691756725),(483,99517077889177),(487,17114800363),(489,1121528809709158536),(491,8670893063630996660410),(492,1135019818724311220),(498,193137688850243785514731831302),(499,8892186430823579590816),(507,1013422078895194271),(508,140204444573918),(515,8781690601870007148695),(517,208915598770267),(520,140203907621054),(533,855785096552505507),(534,815246651652620424),(535,15168192699),(536,1121519467350155433),(537,76776087821495289244254268),(539,25703448596),(540,578529539658616447770048764928558920663075),(542,8671014676765800259753),(543,126457663250626),(544,228706942173246),(545,1671365),(549,1085496718316355754),(551,208915598811213),(554,131956429430990),(557,1711436585125765173),(560,23690182747),(566,89620667891861),(569,130304879992992),(577,1878137942200246325),(578,12581102847218529484874),(580,14315177857138872139851),(582,7707625162205517230153575222607876),(585,1630372891680661546),(589,1058449279075770522),(590,136350716567589),(593,9408924974859540881584),(594,1085496718383702182),(599,12397689259789690437640),(600,14462675240287337824262),(601,1333096279584350215),(603,68726053838893),(605,72544035138572151490838619),(606,960749069052707258687245385732),(607,140202833723566),(611,1085497268139319472),(612,4706088536082561923127191480336546),(618,841868748213809656815843852370),(619,140204444623035),(620,102816686727334),(623,1062978720179380399),(627,12396716473473078771788),(630,123160135082190),(631,131955422773452),(632,12544542658428280414248),(633,819753549076562071),(641,226505570009108),(645,75264155491030968824954943),(647,3615998737642263298073),(648,187473980727337),(651,9187491967488253935768),(657,68726054158413),(662,1558297154291458074),(669,1121523313090568344),(671,138555110015085),(680,104575662488404121520398365),(686,1603312257226579988),(700,140203236376750),(702,1044962122311262374),(703,129208119943351),(711,4612100383681926307882),(718,140202833862830),(719,13020602547),(721,1630372891680661578),(723,1085491218006483097),(724,17114685665),(725,1085498367919579305),(726,572019281996030043),(727,69826572460123),(729,13503521126143666995231),(731,139103993299131),(732,103366375415972),(736,1121523315305160857),(737,229254751469604),(738,3984960624771434192937),(739,8302039257394988941488),(740,1657393389933281377),(741,15385080012813586194474),(743,136904768757913),(744,1711436583984865309),(748,131956496597151),(757,1612349146650714147),(758,231454378844210),(764,67706635115487758793293976),(775,13209003790334295916614),(776,139103993340085),(777,1720444883556900943),(778,128108608413877),(779,8744752085973725454484),(780,15168135351),(782,140203907703009),(784,69288544846435870681415931224851390508),(785,1117025214377189545),(797,180324604911641),(798,69826572542046),(799,68727060840540),(802,7343049350197241128486661276581930),(803,195721459228708),(808,1333164457022914577),(812,1062978719843999914),(816,1878141240735129653),(817,69823841733316148160954516),(831,1387138925356941337),(835,138554573168874),(836,1860045475479511093),(839,180333262544993),(844,15906611389),(845,1058472920522178747),(849,13355929156956256428111),(852,1612358492500017231),(854,9187559539076259840168),(858,132507192090782),(859,72542190761418850696650804),(863,1523770),(866,23958618203),(868,819750801170038951),(871,139103724544169),(872,68726657818669),(874,22818037851),(876,486447589735456821),(878,72846082662024456281907353),(879,8301863596118196428953),(880,1143983032412987409),(887,1878069771674017845),(888,4612100382032457539620),(889,119858847703092),(903,140203505017057),(905,237501088940082),(908,1121528264047108264),(909,38386863026392951834222614),(912,1067474620473901240),(914,9372067508911668101288),(916,1751954682080706564),(921,74960263815619088436625428),(934,819747501359177781),(938,140203907596463),(939,623994324019987178770394538170),(940,14351864145614343290884),(941,59380205240340),(942,14499438098204019703812),(943,1769969080590188548),(944,14647012050793696116740),(945,846779546229661850),(946,136904768757944),(947,14794631044877875544068),(948,1121496924676399125),(949,4612194985665668808784),(950,8458747766896228594844368094937092),(951,1585329197751713884),(952,3514709),(953,4612194985665668849755),(954,1603340847884443689),(956,3318025),(957,14315015698961427202052),(958,188181697009966716149051817988),(959,14610163604140780027908),(960,1085479673134489769),(961,14942204997467551956996),(962,126940605530679197676290068),(963,14351918195407746891782),(964,139100771778743),(965,14610172612439680614406),(966,124825206662251983023669283),(967,130869835760325128897200163),(968,102816686710948),(969,127243058301481241373081635),(970,3252501),(972,3252503),(973,8892344074404938490016),(975,3449113),(976,3514649),(977,3547417),(978,14351972229807048187922),(979,3219739),(980,463915845555757076),(982,5152328795947738087002015639208026),(983,233103042428978),(984,15772082339),(987,231453774987314),(988,1603413420819701812),(989,14130629349410131820570),(990,3547451),(991,846779545894019226),(992,17114800353),(994,3252519),(995,125736254805352517990801458),(996,463915845555757081),(998,3449129),(999,72842466568679330905661465),(1001,16980345013),(1002,3186987),(1003,3219755),(1005,8043600170236867969114),(1007,999917878357901465),(1011,3416373),(1012,3449141),(1014,1720444883825385534),(1015,3547445),(1016,22885007458),(1018,3449143),(1019,1711436584387567669),(1020,3547447),(1023,127008492945615),(1026,3383611),(1027,3416379),(1029,3383643),(1030,210015244394575),(1031,3219773),(1032,188185324230183448801647394820),(1033,614041835974208503625103327248),(1034,1144034160576045149),(1035,3416411),(1036,229254751731762),(1037,12987079838376688607257),(1038,3187015),(1040,4382523843778236952872167506971780680318500868),(1042,3449161),(1043,3481929),(1044,3514697),(1045,3187019),(1048,6715425583132381429814),(1053,139104395690145),(1054,3449173),(1056,569518311243869506876000124964),(1058,1085471975143637145),(1059,8781695141207789322393),(1061,139652607492179),(1062,8560329705973794463902),(1063,7527100343922078220436),(1067,3514721),(1068,8560329682881969725576),(1070,59380540866642),(1071,187475122028636),(1072,9297969753451719000146),(1075,1531268956839895077),(1077,1040445327000658083),(1078,572013784102322255),(1081,1085495067438309552),(1082,3416427),(1083,3481963),(1084,3187055),(1085,7527086826525925015688),(1086,27984830499),(1087,1139533865658319004),(1090,3481969),(1091,909835989534924979),(1092,8389484641),(1093,9187528014422650347573),(1094,136904701313193),(1095,17114587310),(1096,138553499271261),(1097,139100771770522),(1098,6789226077373867524248),(1099,38388006895682099278700597),(1100,1711436585461309493),(1101,2686993),(1103,132507192058014),(1104,1144052858850623581),(1108,3121433),(1109,68727060791378),(1110,2089263990565602016948735816286212),(1115,918838790139035802),(1116,1657386792662081584),(1117,140203907670203),(1118,486442641329135641),(1119,186925366075412),(1120,136905372663977),(1121,102767882226775956623589473),(1122,8892344065607100465333),(1123,855784545857093782),(1125,25569230868),(1127,208915598630972),(1128,131405465510039),(1129,1387139475112747028),(1131,68727060783186),(1133,1878069771674329179),(1134,569483248557709473859642834972),(1135,229254751510547),(1137,127006143865001),(1139,188186834760201105790816354310),(1141,16980467937),(1142,8892393620598446194864),(1145,945862965659067179826431131707),(1146,8264898002541338861593),(1147,14315182367881767813124),(1148,12987079847173117673563),(1149,1139542662825025693),(1151,463921344657416245),(1153,139100503318676),(1155,30240126869529),(1157,14020088499305101828141),(1158,113261980065945),(1159,1121528812863398057),(1161,27808319369383732381384712),(1163,762626076966171254961583095862),(1165,195728505806955),(1167,995399983804268701),(1169,1040440927611838622),(1171,93997598262078939068661795),(1172,15101321390),(1173,1376393),(1175,14130701413051953242153),(1177,69520023853918551547347096),(1179,9408979025202901762229),(1181,100617462005913),(1185,6936804533563976073298),(1187,16711606425),(1189,106694492798059547261100114),(1190,23575750731575332442406918),(1191,11437553315291949621286),(1193,115459204999272810784219246),(1195,2793753),(1197,1085496718316200105),(1199,113262516822174),(1201,17114685623),(1205,927842690590482582),(1208,17114710241),(1216,13825990839),(1219,8486313014208498548818),(1245,11363757331797789548569),(1246,9372067508909453508776),(1281,17114710247),(1282,118760544854169),(1283,3121509),(1284,22079570002),(1285,14462598659850004201478),(1287,2089281327771555914135819929124868),(1289,1720444884026351671),(1290,104466155479194),(1291,139104127639708),(1292,3383607),(1294,138554169589859),(1295,1085468677548400800),(1296,50583038459974),(1298,3615976214696324120601),(1299,136905372786869),(1300,14499483139698522718212),(1301,8781708649255677542556),(1303,1139541013624758459),(1304,136903895982249),(1305,53882177077268),(1306,15772475570),(1308,3481957),(1309,59380205314098),(1310,9372081016405639307359),(1311,186926976696402),(1312,3481959),(1313,59380540858418),(1314,1008905282778824725),(1315,103366643867802),(1316,1058467972988494019),(1317,16980222155),(1318,4612172440176251281444),(1320,1720444883556614191),(1321,8855450586257519378589),(1322,3383659),(1323,1630371791967707210),(1324,140204713124027),(1325,1630365194897940522),(1326,8456454161),(1327,53882244522034),(1328,1603343596663513133),(1329,3383655),(1330,8892402629447505420493),(1331,53882244448292),(1332,8892389116999288594608),(1333,16980476085),(1335,616566682013139716380142829620),(1336,130857454854339),(1337,1040435979809603753),(1338,16712007861),(1339,4685981958111276711986),(1340,23891435556),(1341,69520023853916902279889046),(1342,16711876791),(1343,37782326334113491792052244),(1344,11400367093718708535338),(1345,16712007863),(1346,100065961246871),(1347,23891599396),(1348,14967070894),(1349,1135030266030334042),(1350,3383679),(1351,1117024657506951275),(1352,20737441828),(1353,3615814069166618738708),(1354,1121523313090666665),(1356,3416405),(1359,3394471156330082484244),(1360,169880721178644),(1362,2924885),(1363,1121523315305275561),(1364,53881572982804),(1366,102816619503766),(1367,16980213949),(1368,136905372377257),(1369,122609372487854),(1371,1085470876437389472),(1372,76775977064508687259541595),(1373,104465887043734),(1375,4058747612061388652585),(1376,13171470721219056558121),(1377,140200283381914),(1378,136904768397481),(1379,136904701288617),(1380,136904768684201),(1381,15436701895),(1383,16712007905),(1384,3416445),(1385,140203907670206),(1386,16711999657),(1387,186925366124564),(1388,208919893876827),(1389,1121500773102297238),(1391,102816686727318),(1394,75264155522557266600722584),(1395,71637488735172821102379162),(1396,2974053),(1397,1121499123700531352),(1398,1148548761762881719),(1399,38387453335714659312222246),(1401,3416421),(1402,12550856857),(1403,1531274456344010777),(1404,16711876789),(1405,1085494518957334697),(1406,38387453493361539474391072),(1407,16711901353),(1408,17114652879),(1409,9335124487216131555484),(1410,8781695141208057634985),(1411,1612358493171146790),(1412,196819964190790),(1413,1612358493171146822),(1414,1058472921193373862),(1415,139104396091548),(1416,1121500773102297254),(1417,9298240005718076809340),(1418,29621708125842119395303462),(1419,9335133493865496658101),(1420,1121523865061089461),(1421,1531362426401816668),(1422,208915598811228),(1423,846779546430947482),(1424,139104395632813),(1425,136904701305001),(1426,71939794188723605458084010),(1427,9335124487216131694765),(1428,4058747620859159560200),(1429,309514631529470910843974991898),(1430,1135039062526099537),(1432,208915598811196),(1433,60480388128838),(1434,22817767515),(1436,8892371076209278599337),(1437,4686036005156035461182),(1438,1860056472475123774),(1439,32643210991114552409923620),(1440,1878129702909657138),(1443,7748648061243099940566988172492855),(1444,1085495069049110735),(1445,123709957791897),(1446,1860040527677186101),(1447,1139511872942653588),(1448,17114579127),(1449,8855283933277144285344),(1450,15705358435),(1451,10330415394599735599124),(1452,14500744182777887375364),(1453,16980344989),(1454,16980517083),(1455,139103322218668),(1456,38387564232380472663433271),(1458,59380809293874),(1459,16711950489),(1460,1013414382045364377),(1462,11437233557518980341782),(1463,139104060407989),(1464,1148521271354851497),(1465,70126220762173494508462216),(1466,25569362012),(1467,1062978719441445059),(1468,136355617038435),(1470,38387564223372723652878391),(1471,470968576149796767899684002923542193684484),(1472,4605276765550311644441555680910001317462802438),(1473,23958618194),(1474,1891580569482674205),(1476,68726725337180),(1477,11363464596172608782361),(1478,14021182889409192509485),(1479,208915598762076),(1480,1720444884026318895),(1481,1531268957108346917),(1482,1008898684031033397),(1483,62129789821025),(1484,17114710199),(1485,23891640427),(1486,1720444884227645487),(1487,23891681387),(1488,69520245219352135603650710),(1489,208915598762044),(1490,441397847284686898),(1491,197368914264100),(1492,132507057873052),(1493,208915598770273),(1494,1711436585058926652),(1495,846777347407741088),(1496,1612358492768493606),(1498,1139543209426747568),(1499,1657386792662171745),(1500,1121499673590669476),(1502,209464213651492),(1503,131405465313438),(1506,28253585499),(1507,210563725279268),(1508,1053968769662468258),(1509,1085497268139057319),(1510,115457101728133599696740407),(1513,32644797429120939409686569),(1514,1071983718196240547),(1515,123709957996697),(1517,4686036005154961473596),(1518,210019539738718),(1519,1720444884228071518),(1521,8892402629444485013660),(1524,11946778787),(1525,508967238280953953),(1526,195719982391337),(1527,8043591156439469211703),(1528,94569275646117),(1529,1022656044101540738214270124036),(1530,227055728476210),(1532,1612349146650828835),(1533,123707340300424),(1534,1144016572014116915),(1535,3449191),(1536,28790456402),(1537,3615832085214597103657),(1541,11363446580124630417433),(1543,27985150034),(1544,14093884491596093153335),(1545,855787295844262058),(1546,16711590041),(1547,12765845008632473411666),(1549,136901748498596),(1551,1720571878760570927),(1552,209465488818270),(1556,131957302050973),(1558,1121500773437669529),(1559,589330793994077820207731531930),(1560,1711436584052023349),(1562,1121500773102256288),(1563,140203504623791),(1565,139104060407995),(1568,1711436585461702748),(1569,15168102581),(1574,1603343596931948585),(1575,17114685647),(1576,17114685615),(1577,11585127268431583174682),(1580,102266796671027),(1581,8781695141208057520291),(1585,68727060881500),(1586,100617059377312),(1587,180327491051590),(1588,123159933067357),(1589,12102145102714717872198),(1590,140203505017054),(1591,16980345019),(1592,27808319387411326909693972),(1594,3456766604104390090580079209756419800803966982),(1595,16712081577),(1597,1657393389933281360),(1598,53881573097492),(1599,441403346520547369),(1600,1769960285570908164),(1601,4612194985665668710460),(1602,17114734799),(1603,4612194985665668546608),(1606,17114734767),(1607,196819964190758),(1608,123156108107928),(1610,1058450378654703779),(1612,855787295844130979),(1613,16980476091),(1615,14020088508102268952667),(1616,1013414382380908701),(1617,8892402629447102578844),(1619,16711491737),(1620,16711950520),(1622,1711436585461702716),(1623,23891640403),(1624,1657393389933174832),(1626,1720444883153936415),(1627,1720444883153903647),(1628,1139543212849496237),(1630,1711436584387518493),(1631,17114603710),(1632,1067481766225600674),(1634,9335110951675620638893),(1635,139103993036956),(1636,16980467932),(1637,8892344075504718553248),(1638,104465953955995),(1640,1062978720179642575),(1641,1085495068512084144),(1642,846777896827855001),(1643,138553499295917),(1644,139104396075196),(1651,1720444882952609847),(1655,27649654820),(1657,13356357002219727183975),(1658,202318529044497),(1661,16711950517),(1663,120960977592474),(1664,23891640325),(1665,1085497268139327657),(1666,4612172461069388365874),(1669,500914421684394360923036200985188322295812),(1671,140204377366702),(1672,1117015867520950365),(1674,11437260581316170539046),(1675,17114652847),(1677,17114579103),(1678,1387141124380196893),(1680,229255087276082),(1681,186923486953549),(1682,8892393622246505341086),(1683,188180185373013794954013704196),(1684,9187564047074940698790),(1685,4685914399168258334775),(1686,38387453497865138430525490),(1688,14056855885013754445856),(1691,1878054926186668085),(1694,17114685671),(1695,195721459155021),(1698,15121510078609214046209153087049875460),(1701,136904298651801),(1702,136905372786872),(1704,21103076649220553042591711637287256068),(1705,123159329734855),(1706,38387453497865138430500917),(1711,4685981958111478136924),(1712,13208440772759499759657),(1714,1585335794821480525),(1715,1039986903416344969216453115908),(1717,122060287697049),(1718,623994323835519718789228068991),(1719,13577375657532561645665),(1720,14647124667723489001476),(1721,136905304703000),(1723,3800299525951692619817),(1724,102816485245081),(1725,22817808475),(1726,28253626459),(1727,25703489627),(1729,128654940856372),(1730,2039961),(1731,136903828127768),(1732,193520556818509),(1733,1751945887061426180),(1734,14093884491596361588791),(1735,1085496718383702214),(1736,25703448658),(1737,25703448667),(1738,423388948615282714),(1739,1657386792662081613),(1740,1071983720075387046),(1741,180325276000281),(1742,314470019054511214022663528498),(1743,28253716516),(1744,1387141124581662749),(1746,6896247069180342579839490783756292),(1747,208915598368797),(1748,93694038668630720082337819),(1750,1896048432230342692),(1751,139103993299125),(1754,1117021365884412015),(1755,195735887511588),(1756,139104395952315),(1758,136904298971334),(1759,16644915299),(1760,139104395993275),(1764,7342702750563246543845719276347490),(1766,1720444884227678255),(1767,1720444884228071486),(1768,139104395993269),(1771,4169446090902021226537),(1772,16711950519),(1773,1896077572711030825),(1775,1531277205123276829),(1776,59380205240370),(1778,15532644931812305838116),(1779,3023205),(1781,1531277205727256601),(1782,136905372278937),(1783,1121523315305259177),(1784,112162871140533),(1790,140203505017022),(1793,16712007833),(1794,855784546461147305),(1795,107212853936277),(1797,72846451614928575588163759),(1798,855786745685754026),(1799,486447590540984370),(1800,1139515171880190122),(1803,7010587002960048496790),(1804,1085498367919587497),(1807,57430913249739798144680103),(1814,11437553315291882373142),(1815,1873567271356948535),(1816,15034097867),(1818,106663500832919),(1819,9335137999664952705249),(1820,9408852909016816779440),(1825,53881573097508),(1826,855786745887121574),(1828,16711876777),(1833,210563859537958),(1836,53882244448306),(1837,7047228253789777281062),(1838,68726658228316),(1840,6936804533563976114258),(1842,103915929772194),(1844,269893900405549592242462785540),(1846,13691756731),(1848,139104395952309),(1849,1008910231185637528),(1851,8523224525002509721750),(1854,1085497268072218793),(1855,71939794188730202393526444),(1857,1080961228892078247),(1859,1080961229026295973),(1864,8523395661787611512982),(1865,1040440927007817886),(1868,1076489519061254295),(1873,1085497266528575663),(1881,6789194545579406164120),(1884,104465886920857),(1885,4612172441275964235802),(1886,860287595661549730),(1889,1941701),(1890,3615832083565128261657),(1892,1080992565509857332),(1894,62129588289586),(1895,842270998262964375),(1896,9298212981914779746415),(1897,15503605923),(1898,8707709974640019710116),(1901,9187325324955051434148),(1903,106663500783767),(1906,846777347407757476),(1908,139104060408012),(1909,1612349146919657510),(1913,1720480069539684455),(1914,1603413424444538976),(1915,9372063014105919160488),(1918,138554573144173),(1921,1144052860462170342),(1923,1711499815500619836),(1925,824258248886730900),(1927,94909827262577441050689562),(1932,10330428911995687477256),(1933,1013431976714698909),(1934,1810629),(1936,1144028117624897718),(1937,846777347407757460),(1939,824258248953856148),(1940,995395035397914781),(1944,140203907276975),(1945,14020642490993509113948),(1949,124259311042747),(1950,8707921672961711890605),(1955,1135006073419169829),(1958,67708000215087108846911646),(1960,113261980008599),(1966,136351656140851),(1969,8707921652069178908836),(1972,13577366650333441122352),(1974,9408848385625510125724),(1977,136904298635417),(1978,29140481024025),(1979,56631023517746),(1980,8523251547150365376687),(1982,628946084214071732561583390922),(1993,1148550411970019503),(1994,14094393464882962882654),(1996,918838790138970266),(1997,999917877552496793),(1998,8302030243598664433840),(2000,14020606462196490149980),(2005,1603350194001715241),(2011,11544002637),(2012,11585118262331840045098),(2015,13356357000570459742306),(2016,115461271048122061541998702),(2018,104465887043750),(2019,1603420021245050916),(2020,196819494387719),(2023,140203706269879),(2024,1080995317913796767),(2026,68726054199373),(2028,846777347407716521),(2029,112162871017627),(2031,8892393622247377756318),(2032,1013413282600845465),(2033,1013413282063917209),(2034,1477325818681425944),(2035,140204377227455),(2036,1116991667460038697)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f7c00880df04c5 0x27440ad8b7719fe 0x152c086852b022e 0x5020d1c7670f56) (w 0xc2c568872f09fe 0x5063f382d3074a 0x1c246698699004d 0xb02185c4e9098e)) (q (w 0x10840c880110082 0x3f82160c2cb1302 0x73a185c1970616 0x116c32e87010d66) (w 0x73a193c4e915a2 0x47e32e811f19a2 0x71438382cb1319 0x354431089ef0d6a))) (q (q (w 0x9ac08f89d10ab6 0x116c397865d0922 0x841c28ad1074a 0x2494255807d0282) (w 0x47e27483270906 0x502193c6230939 0x156c5d6449d838a 0x35143ec877f0486)) (q (w 0x177c40c8d3f1ae2 0x279c0e381bf0722 0x274424e898d0c52 0xe941698925064e) (w 0xe144038ad115e6 0xe460a080210906 0x120c3f38b8b12ed 0xb0224ec3a505a6)))) (q (q (q (w 0xcec24e42c1869a 0x47c4c682c11366 0x71424189770722 0x5ac38d411f8282) (w 0x314c04d81170132 0x120c40382f506d6 0x9ac1c287670f56 0x116c1d2872f0922)) (q (w 0x5ae0a0802115a2 0x2ddc12180950345 0x7bc29f81bf1746 0x5ac4d9834d045a) (w 0x26342fd82cb1032 0x32f43c187dd038a 0x34444ee8527064e 0xe1440382d312ee))) (q (q (w 0x9ac32e80210372 0x1cbc248854b0282 0x1c9c08f845b074a 0x120c4fa8ad10906) (w 0x58c130411f8dde 0x90c04d811700d2 0x1eac40382d31746 0x843c187dd0ece)) (q (w 0xe943978491070a 0x504568845b04d6 0x65c1ea82788137 0x2cc4ee837d066e) (w 0xdac0978565026e 0xe9439382d305ea 0x2ce24188070fce 0xd0418384ff1031))))) (q (q (q (q (w 0xb4c1ed81c50bf6 0x1d9c40080e50fce 0x9ac1c2811f0166 0x116c1d2872f0922) (w 0x4be0a0802115a2 0x17ec3b6809b1031 0x1dfc241892505a6 0x5041358021070a)) (q (w 0x116c1d2872f0922 0x4bc7dc819d15a2 0x2b441d2872f0166 0x27f408f8141100e) (w 0x6c2010c4830cc2 0xf4c5588235034e 0x26e1b282cb0c5a 0xac04d811b13f1))) (q (q (w 0x10445089ff13c2 0x14dc3c280048167 0x351407580e9013a 0xe7c05b81bf060e) (w 0x29ac39b89a517fa 0x1974336866f08ba 0x209c3f789c714ce 0x288422384491016)) (q (w 0x20f421885df10ba 0x27ac41c883f1086 0x2cd427286371992 0x20544fc805515aa) (w 0x4b406e89d51096 0x24b44b0897b0166 0x14844f0802b11e2 0x276460802a800b)))) (q (q (q (w 0x160028e490055 0x27fa059cac90055 0x25ec45e88eb0cd6 0xac1af8369134a) (w 0x27e402a871f000a 0x177c425851d013a 0x15600289eb0716 0x154315851d0165)) (q (w 0xe6a002c0050056 0xd6c7f0402b849e 0x27635a870680ab 0x1322059c1910b9a) (w 0x3c8a074c1cb1ec6 0xa2415a40eb85c2 0xf24598895c823f 0x226c1cf882315a2))) (q (q (w 0x1ca097c62712aa 0x1cdc39c865d0a96 0x20944418cf512ba 0x189c4aa889b1046) (w 0x226a039c959025e 0x1cc32887d11052 0x209444d40738412 0x255433586ed1106)) (q (w 0x2564044808b0c4e 0x30c498412f92ba 0x4de19c833f127a 0x285c535414180e6) (w 0x82419e8931078e 0x5ac621893c82d7 0x1cc2f781411272 0x1292039c959025e)))))) (q (q (q (q (q (w 0xb4400c412f83b2 0x251449e89391262 0x29d419b83671292 0x1c74475812d1506) (w 0x129200cc07312b2 0x21410b414180e6 0x64a0b5c1c50112 0x112c32a8ba90242)) (q (w 0x1f2c1c289410736 0x17bc0a081d902d6 0x1abc49c801912ba 0x843e5414180e6) (w 0x764177816b1282 0x363c252844b086a 0x64e039801912ba 0xe144a083b71455))) (q (q (w 0x4bc0b541a38f96 0x17bc0c981410346 0x24e400c895d00e6 0x33340ba412f8d5e) (w 0xe142bf89408283 0x12940ec816b0f96 0x80400c895d00e6 0x82425281fb035e)) (q (w 0x4bc49c80730bde 0x15f44c08e44825f 0xcdc19c81d9127a 0xe1411c82171282) (w 0x21444188810f9a 0x71403985ef0112 0x1bb400c895d1272 0x22c09789550cd6)))) (q (q (q (w 0x6600c895d0112 0x640398a7512b1 0x3f404b86ea8033 0x2240458a2712aa) (w 0x19402280630702 0x256402380670092 0x197c37440738032 0x1b6c07e80890116)) (q (w 0x19402280630702 0x25e02380670092 0x22fc4a082511289 0x3d43ce8a99070a) (w 0x21c2e78931016e 0x220a097c627010a 0x3f4374816b9bb6 0x22c097819392aa))) (q (q (w 0xe0433281370112 0x19402280630032 0x4be02380670092 0xe04044808b0325) (w 0x124032804500c6 0x64e00c804700ce 0x157c07a88a90e55 0x189c7018931016e)) (q (w 0x4dc09789490326 0xe0404280870cca 0x124032804500c6 0x1cc49c804700ce) (w 0x5ac04b40f58032 0x19402280630702 0x24e402380670092 0x3744aa801900e6))))) (q (q (q (q (w 0x664ac80f512ba 0x3c2039c4510a2d 0x8245888adb05da 0x252a04bc2e106ba) (w 0x7244a280f189ea 0x33ec0cf89490716 0x25c1fa80f586ba 0x25e00c82e114fa)) (q (w 0x25141e781cf030d 0x2be44a4838b01ea 0x6446e85df19f6 0x11c03380450092) (w 0x24c207ac06300ca 0x250460a89610f9e 0x24f407a82e3043e 0x12400c88dd012e))) (q (q (w 0x1940238067008a 0xce410d409780c6 0x6446e8089010a 0x11c03380450092) (w 0x22fa07ac06300ca 0x2dc4a28b5712ae 0x24e46c289310716 0x25e00c8087012e)) (q (w 0x6446e85df18fd 0x11c03380450092 0x3c62097c06300ca 0x21c2908931067e) (w 0x2202042c79f010a 0x22c33586ed11b6 0x252439f8a5d0112 0x2374370809712aa)))) (q (q (q (w 0x19c02280490032 0x25540318065008e 0x1f043704087812e 0x12400c88dd010e) (w 0x1940238067008a 0x21e04b895500c6 0xb4407a8d210f95 0x11402488dd09ea)) (q (w 0x18c032804700ce 0x25e00c838b128a 0x25c49c835d0d59 0x641048a7d127a) (w 0x25e043895d01ba 0x25542d68cfb1291 0x2514043895d01ba 0x12400c88dd0716))) (q (q (w 0x1940238067008a 0x220c37540f580c6 0x25c07a8939010a 0x3744aa80890116) (w 0x4ba042c08712ba 0x1c644a489390a9a 0x13d406e82090f82 0x257400c838b128a)) (q (w 0x1a5c0424089810e 0x6446e808912c2 0x11c03380450092 0x3744aa806300ca) (w 0x3b9200cc08712ba 0x2562042c2e10792 0x1d403040198032 0x2262748010810f))))))) (q (q (q (q (q (q (w 0x6449a836512b1 0x24d44ac862b0e3a 0x16bc4a4408b8032 0x1c7c4aa89450a3a) (w 0x25641b280dd025a 0x237204bc019126a 0x114024808b0286 0x18c032804700ce)) (q (w 0x380c020809a81eb 0x256407a89550c5a 0x25c4ae8019126a 0x23040a1895481eb) (w 0x25c4ae80f50a3a 0x22c46e8019126a 0x11c03380450092 0x664ac806300ca))) (q (q (w 0x153427a8a091135 0x258452e87c11292 0x140200cc9590032 0x84c04d40458ace) (w 0x273c06e89d0808f 0x3e4c5258e7e8093 0x2abc1dc86790d62 0xdbc1be40638796)) (q (w 0x66c0e38d451042 0x182c3068601088e 0x21a442d87bd0d52 0x1a4469b8bf50e26) (w 0x2494031870713fa 0x279c2ef863711d2 0x26841698487073e 0x12427a867914d6)))) (q (q (q (w 0x270c36d8aaf16ba 0x18e00c80dd0772 0x177c27580d11cb1 0x29ac4d082d313ce) (w 0x2d7402484f50cf2 0xee44e186db155e 0x216c5f6406581ba 0x18c1658bf5131a)) (q (w 0xb4c02484f500ca 0x1b6c1dc89c316ba 0x177c33c8a6b1342 0x19e439b80dd13ce) (w 0x1bc06c810280c7 0xc8412c801112ee 0x13d41618413082e 0x11c424a80490e0e))) (q (q (w 0x2abc1e583cd16ba 0x29ac4d086db0772 0x24ac06e898d0caa 0x19e42f786530b56) (w 0x19633c87370d5e 0x18a033c2d31449 0x11d4030406380ca 0x95c12781230232)) (q (w 0x2d44798888e80cb 0x30541a5893280df 0xb401984588117 0x177c7e4886f1052) (w 0x240419c8392812f 0x242448282d10b82 0xbc0618521182a 0x25c48c8031005a))))) (q (q (q (q (w 0xc605b855c805f 0xcfc25987cb15e6 0xbc47e8af9120a 0x5e455c891081a3) (w 0x24845cf891d1a7a 0x24144118a2715e6 0x147448a82f108b2 0xb4019890101a2)) (q (w 0xbc47e80971232 0xb604b891915aa 0x2492017c7550021 0x16642ea402d805a) (w 0x108c13d8b528067 0xf245a98265012f 0xbe642802e81a3 0x41207ac3eb0731))) (q (q (w 0x2c5a081c18f01b2 0x3d744e14105818e 0x274c27a8a668233 0x191c50e8600825f) (w 0x5ae00c8a0e826f 0x64e016801916fd 0x28a20cdc0190ef5 0x643bf41a38032)) (q (w 0x13600c804c8363 0x1d9a0e4c0190f05 0x6403641ef8032 0xb43c3406d805a) (w 0x643c541fb8032 0x645054217805a 0xb43ac421b805a 0x90e01687608473)))) (q (q (q (w 0x31d212cc02d0eb9 0x512130c02d0032 0xb44a64145805a 0x640168d5084cb) (w 0xb400c836e84d7 0xb060168d0a84f3 0x702183c02d0ebd 0xb46c541c18032)) (q (w 0xda60168c80864f 0x12c21b7c0191acd 0x64473437d805a 0xb46b84381805a) (w 0xb400c8b80870b 0xe4e00c8e688723 0xe8601680190741 0x36921e3c02d0e51))) (q (q (w 0x4ca1e5c019005a 0x2042099c019005a 0xb45f9444b8032 0x11d600c877c88b3) (w 0x22b2246c0190919 0x23da248c02d0032 0x641f244958032 0xb406243e5805a)) (q (w 0x64016828a818b 0x12760168b588517 0xa5600c802d0529 0xdde016801906ed) (w 0xb601680190195 0x349a065c0190979 0x6440944b18032 0x12ce0fd819a8033)))))) (q (q (q (q (q (w 0x123225ec2390335 0x22c4299853119ce 0x244a246c8491146 0x25a09dc13b016a) (w 0x25e1b381971fc6 0x66a263c83b156d 0x3fa44d944c98f4a 0x154414a4517931a)) (q (w 0x14de08c8bf48a57 0xcc419781d91cb5 0x15f654789ee8abb 0x1d8a2ccc1cf0e55) (w 0x3f42be45ad9be2 0x1706222863a8afb 0x18862f786c30cb5 0x1ec21f8017040d))) (q (q (w 0x89c14e420780fa 0x3741a58085020e 0x89e5578ed4820f 0x7a610b87c503d1) (w 0xa760ab83d10621 0xf4608c85df1bc1 0x2b0c1e88d3d13cd 0x55c39b865d01d6)) (q (w 0x13d439c8cc7029a 0x842075c0c713a2 0xfbc7f384cb099e 0x242108cc6d1bfa) (w 0xd8c4bb43d190b6 0x26cc0eb8a25131a 0xb32265c9e70bbe 0x107c2658c37069a)))) (q (q (q (w 0x31c4e884f5083a 0x14dc1e842cd85a6 0x13d44e182cd07ea 0x279c2ef80c713a2) (w 0x247c325874e859b 0x268410882cd07de 0x331c340815301d6 0x1ce42a587370cba)) (q (w 0x3f440b9875281d7 0x2634560877482e7 0x26cc0b9819906c6 0x1a2c13d84731eda) (w 0x1a4c2f3865d1852 0x129c4f789f513ce 0xa7c7a641738e42 0x1d3c3a88fd1111e))) (q (q (w 0x5ce65f81731342 0x179c0638a3b13a1 0xfd408c89e713de 0x30a443f419987de) (w 0x19740cc81728423 0x3ae07587390e6e 0x2c046878fe70ea1 0x3832075c0eb1a2e)) (q (w 0xd9c5f7417385c6 0x1a04218815316a6 0x9d41dc80dd198e 0x129c1a483e91352) (w 0x35ba0cccc6f1936 0x27346e788b3110a 0x129c1a483d50332 0x326c63780050cba))))) (q (q (q (q (w 0x274402489c914b2 0x143415482048333 0x2d4453e874f111e 0x11347be420587ea) (w 0x2c744e7429f886a 0xb3641e88a318ee 0x6fc6e68a1303d1 0x180440d8697160e)) (q (w 0x4ac2ef80050892 0x6644e583cf18ce 0x8244758ad51392 0x209c41c8a63151a) (w 0x2e7c4e68a9910a6 0x20fc51c8c77139e 0x274a0f4c0b70a12 0x2dc28481e9059a))) (q (q (w 0x273c63189ca83d3 0x7a44cb890f1bde 0x1c9c28e8a8a859b 0x394c3a242cd859a) (w 0xb3463b89ce8693 0xf4632e8a6a859b 0x7a44cb83290122 0x12221ac2cd13a6)) (q (w 0x215416689d30ede 0x24da21ac9cb086a 0xb344e980dd07f2 0x7a44cb84350b06) (w 0x1a5c1e88bea87f3 0x272c2ef83f9000a 0x265c16689d30092 0x7a44cb8ac703d2)))) (q (q (q (w 0xb3465489c8859b 0x7a60f4899706be 0x7a60f48ca712d9 0x273c3168ac50425) (w 0x1f0400289d30286 0x1c8a0a1c1e91122 0x272c3158365033e 0x274c44887c10286)) (q (w 0x11d4373414383d2 0x8f411d84e50ac2 0x190452d89c90916 0x2bcc52a88810a3a) (w 0x2d545cf865f10b6 0x223409589cd015e 0x1c7c38e8c6f1992 0x152c10488d506ca))) (q (q (w 0x50c06e804903d2 0x260c1788d86815f 0x1c720a1c997015e 0x36141a585b1020e) (w 0x1da439741078286 0x28e43b888a50a12 0x24cc0dc8a8710c6 0x35344e582f1132e)) (q (w 0x2bc4c1835101f6 0x274c4a3896d1122 0x1f6a07dc5b1020e 0x41e05786271c06) (w 0x2fbc5138aeb0f59 0x3ec4d480af1b0a 0x3ec08d89ce81f7 0x3ee4e985b11122)))))))) (q (q (q (q (q (q (q (w 0x3742d881990085 0x50e00280fb015e 0x2e5a0ccc68f168d 0x12406e89cd01fa) (w 0x36bc0a9887e83d3 0x3741ae83c901a2 0x2bc0a181e902a7 0x86a07dc0fb0b62)) (q (w 0x19fc4b641438d3a 0xfa413d89a9012e 0x31bc1dc816d16be 0x71462688650fde) (w 0xf040078997139a 0x260c02480dd04ea 0x25e07d89c9015e 0x20ac120800308d1))) (q (q (w 0xac4256819b0faa 0x3da463d848b075a 0x296c2d18c41195a 0x2bcc52a88a51102) (w 0x3134368885b1472 0x2bc4c188d50d2a 0x25c4e9836b000a 0xcfc7ba8c0a8007)) (q (w 0x71431385cf12da 0x13620f4c0af1306 0x2ec44d481d906a2 0x140f489cb1ac2) (w 0x21943f7885b14c6 0x272400189cf1f56 0x274c057898301f6 0x265a001c9cd012e)))) (q (q (q (w 0x2724001827b99f6 0x3dcc179400381f6 0xb8c1ae83b31836 0xac607d89c9015e) (w 0x14743e38af30c09 0xce416880fb1392 0x144e7866b1352 0x265c0578983038a)) (q (w 0xb3604b89d30562 0x1f6a179c1971859 0xf5417982b1015e 0xb3607d89c9059a) (w 0x2b7c1f48141148d 0xb36166814186a2 0xbce31386af0e05 0x13a427583f70021))) (q (q (w 0x170c3e5435f8e0e 0x7142ef81e3042a 0x5044d4833905a2 0xac44cb80af1306) (w 0x85408389ca842b 0x3ec4e4835f055e 0x41e15882cd0282 0x272c20f82af0429)) (q (w 0x1ad435783ed0322 0x3ec4e482cd0006 0xfac12a8b2487ef 0x41e00183f7020e) (w 0x1bec10a84a51395 0x2bc70f841f055e 0x41c5d481950452 0xb3407d89c90006))))) (q (q (q (q (w 0x173c5f742158282 0xf542e289cb0c4e 0x26a4083865d042a 0x2bc4c182cd0282) (w 0xac44cb80fb1392 0x103435a835e820f 0x39b433d83ed07d6 0x10841b38840842b)) (q (w 0xbcc35a8191186a 0x260c4cb81c50e0e 0x8a633d84eb015e 0x312166c6f70ec9) (w 0xc145e987e70cee 0x3160e282d10672 0xb0c10184d91351 0x2f8c31389cb018a))) (q (q (w 0x8a420982cd14ca 0x2bc4c186db042a 0xc04b89d3000a 0x27241cf82b1132e) (w 0x41c1db8e6d01f6 0xfa47418b688007 0xce44b689a909b2 0x19ac5268337067e)) (q (w 0x27241da8003139e 0x71404b89d301f6 0x2bc4c182b1132e 0x2722001c107073e) (w 0x1b6c02180fb19f6 0x10e00180af000a 0x35dc19f8d4b12d9 0x272400280c51352)))) (q (q (q (w 0xb4c057898301f6 0x10c02489d3074a 0xc2001c0030256 0x1fac4b68a39067e) (w 0x272c31381e90b9e 0x272405789830006 0x9ec02189cf01f6 0x87c001c0fb1392)) (q (w 0x1f045cb89c88063 0x3f44e689cf0006 0x10e00183cf0062 0x2fea024c2110e6d) (w 0x1dc39e40979256 0x2e425e40af8792 0x52c0ba40c58162 0x7a63eb821a820f))) (q (q (w 0x15a108c7571491 0x2b544c7421598ee 0x2c6c41f88271b36 0x25e459680c71122) (w 0x8a64f48d850f82 0x224413dc4f510b9 0x10c11483cf1dfa 0x8a610f87c1018e)) (q (w 0x1b220d3c1a70405 0x21a430742b18542 0x224451e876e859b 0x241c4d142f393be) (w 0xa182caf9131e 0x27a41c585df1466 0x392418243678452 0x1a7c0ef8aee860b)))))) (q (q (q (q (q (w 0x26d4182897883bf 0x224423082f2860b 0xc166c2830485e7 0x31dc4fb43b58a42) (w 0xfde28e8304876f 0x26c179c2f313ed 0x1041fb8aff0006 0x27121dac229076a)) (q (w 0x3f1c3e781b90f22 0x366c5968a2713d2 0x2cd441f8a39104e 0x27fc001889106ba) (w 0x25e448389a30452 0xfde4da83b5131e 0xe2c0bc8a271625 0x268c11489ff07ee))) (q (q (w 0xed44c78979120e 0x1484182851d136a 0x9340bc4305860a 0x289c11489ff1626) (w 0x33ec18282e10716 0xed61148aff0e4a 0xed61da8dd90609 0x1dc46ec88911669)) (q (w 0xc182813710c6 0x4de11483b513e2 0x13d45138efd0eb5 0x287411483b50006) (w 0xd2c18980ad0116 0x4dc0dc8f4705c2 0xbca09bc3050412 0xed400186df1bda)))) (q (q (q (w 0xc4e18283550452 0x5542368e071791 0x5561708f271772 0x36f448785831f29) (w 0x2c2444884450a3a 0x6e443488af025e 0x3b4418981550466 0x13d44ff8a9513d2)) (q (w 0x8a41da8a1d0006 0xc1409b898f06aa 0x14ec05b836682ab 0xb32189c30512f2) (w 0x28147688b41088a 0xb4c18980c30a42 0xc144ff81551346 0x8a41da800309ea))) (q (q (w 0x391209bc137131e 0x23c7e342cd9de6 0x18b45318a39191e 0x141477e8839107e) (w 0x25e402080b7117a 0x28741da800309ea 0x5544d1830506aa 0x27a411489ff1da2)) (q (w 0x35ac2c1855c811f 0x3b44047852101b6 0xba411489ff13d2 0xc141aa8137138a) (w 0x3b4c07c8276811f 0x5540478aa71cee 0x4dc4e282e906aa 0x30c430408f860a))))) (q (q (q (q (w 0xc27a830502aa 0x3e60478229076a 0xc1409b8af51389 0xeec5f882cc82ab) (w 0x8cc7308933115e 0x27a40aa88610696 0x2714174808f01f2 0x27fc4f88a1d026e)) (q (w 0xed400184f5060a 0x3764448408f8452 0x177c49981b9025e 0xed44f483050696) (w 0x884073895281f3 0x224428e8b19121e 0x22bc17081b9025e 0xd2c27a85df0466))) (q (q (w 0xc4ff89e9060a 0x39e07c8229076a 0x22540ec8b07076d 0x8cc43480f901ce) (w 0x13d44ff89e90bbe 0xd2c11483b50006 0x376417940e7860a 0xc18280e7144e)) (q (w 0x9da073c229076a 0x136207cc24d05d6 0x11c4fb412f86aa 0x271409781d9160e) (w 0x298c07c89e90f52 0x218405b85051072 0x25e402080e71346 0xc27a830513fe)))) (q (q (q (w 0x36140478229076a 0x23e0918396808f 0x12f2073c4f51179 0xb7423384630476) (w 0x29545fa86410c86 0x1d2c2c6821a81f3 0x48e16f837504b2 0x9e410d858d1a59)) (q (w 0x68c2ab8af6825f 0x48c5fa8839025e 0x118c11e823f0476 0x1904321846508ce) (w 0xb7c05a80f88247 0x1ee45b2875b10b6 0x23244ce8d831d92 0x18c444580b589ea))) (q (q (w 0x23ac07e8005159e 0x1f04096800301ba 0x2d405b814e825f 0x3f40978ad516aa) (w 0xc27a80dd11d6 0x3b3205ac7c1025a 0x259c4b9897505a6 0x2d9c06e84f5016a)) (q (w 0x1f04096800311d6 0x4be1b28ca8816b 0x11c67d80b50255 0x2b541908988816b) (w 0x28ec5b28b5512e6 0xc1e0865d16ce 0x4de00787c104a2 0x9d409b8b651339))))))) (q (q (q (q (q (q (w 0xc1e0865d001e 0xc27a87c104a2 0x39a09bc7c104a2 0x26bc4c989690bc2) (w 0x218c2a58c00829f 0xb444ce87b918de 0x3740a781370e22 0x1974007827516ce)) (q (w 0x1f0412880030782 0x9441dc81408007 0x11c05a8003001f 0x2d627a88d68007) (w 0x272427a8c691155 0x2d40214137818e 0x26c47a41558716 0x26aa04dc04112de))) (q (q (w 0xe9459183610762 0x944002812b0272 0x13d402180c70716 0x8864b780b70e22) (w 0xf6c1468dcd0059 0x2c8c47a42298676 0x1fcc45782291356 0x94409582230906)) (q (w 0x1405a81550086 0x8844ed82f512de 0x26a09bc9db026e 0x31c021815589ea) (w 0x55409b4221826e 0x6343d387b282ab 0x26145ab81310132 0x76440283d318a6)))) (q (q (q (w 0x8341ed8d150fca 0x2dc19d80ff051a 0xc412882230256 0x1c34762409985ea) (w 0x26ac591809b130a 0x120c3ce87f30132 0x9440958223074a 0x140aa80310716)) (q (w 0x25bc17a81370442 0x116441940318082 0x306c25780090256 0x6e40de8675104e) (w 0x299c42e8839107e 0x177c01e84f50a02 0x275c4c2804318d2 0x1b6c5138c770716))) (q (q (w 0xc44cc896f11b2 0x26405a89da8133 0x23cc187872c8137 0x1d6c54688a5015a) (w 0x3bd42f0885b1472 0x31c018899913b2 0x26c02182510256 0x2d604c89db0cd6)) (q (w 0x2d41c5836102f1 0x276c01889991156 0x2d604d80430132 0x21642cf8a890421) (w 0x17bc0bc87170c56 0x4de128838b06ba 0x160c41485c10a25 0x18fc31e8863033e))))) (q (q (q (q (w 0x144ed896f1dea 0x26144ec870d018e 0x1c9c020813715fe 0x266404d8043016a) (w 0xc66c280990062 0x289c6c28041026d 0x8547d040998716 0x22bc56885990132)) (q (w 0x4ac01887270abe 0x31dc4cf409984a2 0xc42af811b00ae 0x94410a812a8137) (w 0x26ec08d8d72816b 0x1fdc45187e90abe 0x46c4d841378062 0xc42af80b5026e))) (q (q (w 0x26e128812b0136 0x2d61c58a3102f1 0x2d407e811b1f81 0x94404c809b144e) (w 0xc4002855f0716 0x3f461085988133 0x2d66be88a28137 0x26c441c8cb70721)) (q (w 0x18dc05a82bb1af6 0x13d42af8d7f0136 0x2d630380050b0a 0x38c410081af0cad) (w 0x1abc25287011796 0x1cac2cc865d18ee 0x157c05a836d0c4e 0x2d601880990086)))) (q (q (q (w 0x4de018855f1669 0x43432e839f185d 0x1cac2cc872f08be 0x202c45185310a66) (w 0x4ac09b8839107a 0x1d0c67383d50d22 0x161427a855f0e8e 0x157c6c98031000a)) (q (w 0x58c10d41378062 0x68c3a382970a66 0x19d433b8a8d1016 0x20e441e8b8510da) (w 0x26b459a85df1712 0x161405a8137119a 0x157c04c804309ea 0x230a04cc031000a))) (q (q (w 0xe2c05ac04311f2 0x228c41e80050a76 0x4de6c288a710ae 0x215441e8d5f09a9) (w 0x206c0fd41558ede 0x214c1b78613052e 0x20e454c883d151a 0x23944f28d731186)) (q (w 0x161427a855f02aa 0xc4002838b0086 0x1cbc1368d850a76 0xc42af81370e56) (w 0x202c60b41378132 0x35b46f58839148e 0x13d42c283870152 0xe7c04c838b0086)))))) (q (q (q (q (q (w 0x142af87270e5e 0x18647d040a98062 0xc42af85990bde 0x2bd44de41558132) (w 0x4dc04c81550152 0x1c9405a80048153 0x228c453883d10ae 0xc42af81370152)) (q (w 0x157c2858b3a8153 0x3f404c8031000a 0x161407d8179039e 0x2a454a8031000a) (w 0x26a05ac0990186 0xc4002855f02f2 0x2b9207dc099152a 0x3ec0218d7f17ba))) (q (q (w 0x1454a80c3016a 0x2d604c80a90062 0xe2c04686311631 0x66c33b8b88811b) (w 0x7ec4728d730312 0xf7c6af85bd1b12 0x184c3a380f107ba 0x29bc0958d7f0976)) (q (w 0xe2c0218585011a 0xbd4170834b016a 0xc4002855f0152 0x12e41f2408d8132) (w 0xa5c298853302c6 0x2274546880b0e8e 0x5041cf88cf057a 0x94402184f50632)))) (q (q (q (w 0x31dc04540a98256 0x23404c8a830c4e 0xf546c887468117 0x287c04581a71622) (w 0xb8407885bd0306 0x13d463b83510abe 0x189c1c580430b0a 0x1404680991506)) (q (w 0x15c054408b8062 0xe2c02185850116 0x157c5418c770c4e 0x23404c8031000a) (w 0x223c286826280af 0x15c5418b510c62 0x22e53e805700de 0x223a046cb5100ad))) (q (q (w 0x22c02b808d00b2 0x1b2c366857880b3 0x23602b808b9406 0x3dda04cc55f0235) (w 0x2644cf84d718b2 0x13d4018855f1336 0x16402b80c70086 0x87c02b40a9811a)) (q (w 0x34141e78b54816b 0x26b44f282d10cd6 0x10c27a80310abe 0x23402c8057018e) (w 0x14b2061c0a9016a 0x23fc4d840f19016 0x157c5e288a30576 0x10c01880c309ea))))) (q (q (q (q (w 0x2a402c8057018e 0x26401840a9816a 0xe7c76d8aea8187 0x228c09581b9119e) (w 0x20f416782d914ce 0x157c6bd8f770bbe 0x15c063804309ea 0x26c404689e50152)) (q (w 0x2d40188d8500b2 0x284c48b40318186 0x228c44e87e9151a 0xc4053838a80af) (w 0x1824694898680b3 0x245c4a785dd03b2 0x1fa43fa87b70d22 0x1f0400288a300ae))) (q (q (w 0x15e62c812b0062 0x1f8c2fd87cb050d 0xf40e48e59181e 0x25f41d483a70cea) (w 0x1cbc20588c912ce 0x4ac62c80571862 0x10c2aa84f50db6 0x29c2ef898680af)) (q (w 0x16402184f50426 0x2fb44c3408d8062 0x2fd442d883909e2 0x112a054c83105a2) (w 0x25f433a803d0276 0x29c05488c912ce 0x102c467826d011a 0xdac021855509ea)))) (q (q (q (w 0xc4109805900ae 0x228c41e86d480af 0x15e02c804300ae 0x15c0d5874d12f9) (w 0x4aa02bc0310426 0x10c02cc2510d6e 0x1f0400288ab0aaa 0x1bca046c99f0062)) (q (w 0x1f04002808d00b2 0x25418340598062 0xf8468080e306fa 0x2cec68283290a2a) (w 0x1dac16888a30b06 0x53c2cc809b00a6 0x18c4039869b039e 0x147456785d903aa))) (q (q (w 0x94402184f50aaa 0x1402c81390256 0x15c01887270f82 0xc45b38031025e) (w 0x14c6ec803080a7 0x15e550830880a7 0x44274859717ad 0x14c67d803080b3)) (q (w 0x17c405e86628063 0x90c41640538be6 0x2361658fe280e7 0x231204dccb916bd) (w 0xd1427584e91302 0x2a61b18cd4814f 0x2d623185530a61 0x2db2061c06d0fc5))))))))) (q (q (q (q (q (q (q (q (w 0x65c01940e385a2 0x257c43d40338a3e 0xf1455b8171032a 0x3ee27484eb0f02) (w 0x1cbc0a2848f0725 0x22c45c285bb0e56 0x12fa07ec8551146 0x46e4b886cb0d9a)) (q (w 0x2adc70c8171113d 0x1c12097c2cb0836 0x41c1ca41378d5e 0x4ee1658fe08273) (w 0x17fc0a0c2ff0e59 0x53e64883e6828b 0x10642fc816f12d5 0x5561a282e11302))) (q (q (w 0x12ca0b1c6750345 0xfac05f416f8ce2 0x11c41c48086817f 0x95412780650022) (w 0x1cec78d8b0e80cb 0x1bfc7ce40878136 0x5c62758e371dd2 0x5c458786fd1941)) (q (w 0x105c3834171810e 0x15d427586830bae 0x3ba20b8c171155e 0x134c00841799996) (w 0x27420c4c2ab02fe 0x41c1ce40438086 0x4a083c2e906e6 0xf2466c418d8296)))) (q (q (q (w 0x106407085f8833f 0xb841a282ed1576 0x6be1e484c68357 0x223a017cd1b005d) (w 0x284a017c02f191a 0xd640e941d58742 0xecc17183150622 0x8361f08a508403)) (q (w 0x5766278c5102b9 0x4740708e991b31 0x2c344c08a73118e 0x11a2108c5ef03ee) (w 0x3a4419a407380e6 0x17cc2f8829301be 0x84e1748619146a 0x29ea049c5f70125))) (q (q (w 0x3ce170833101e6 0x27f210acd970335 0xc4023421f800a 0xe6a007c00f0443) (w 0x1d62fa864d00ea 0x3620184010019 0x285c24d814d18dd 0x13ca111cc9b145e)) (q (w 0x8a6289851b0a42 0x221a03ac71500e9 0xe62119c4511d86 0x196a11dc2b11d7a) (w 0x5b41c680bf08f6 0x88c517807505de 0x5b650b85b70862 0x1b5a006c6c70019))))) (q (q (q (q (w 0x8ce32482ef0466 0x1f426984d10451 0xe64155800d0466 0x374007816d0c96) (w 0x285c2db814d145e 0x28bc50b80750e2e 0x361108c9b0446 0x34007c0310005)) (q (w 0x341dc8048801b 0x11c06e800304a2 0x7a4120400d8062 0x1d60d482708093) (w 0x2ca203ec58710d9 0x344de416d888a 0x14e38a80528353 0x45a0f4c0c70085))) (q (q (w 0x1f244cf406b80d6 0x214c3b789e51ae6 0x340958b351532 0xc402380dd09ea) (w 0x10c00285850a9a 0x2d5462c8e58822f 0x153427a800d040a 0x45c1e781170086)) (q (w 0x361452287a8822f 0x266402184f50256 0xc08b89d7001a 0x22c001c38b0062) (w 0x3456a81a8801b 0x54a001c00f0006 0x275c4ec800d95aa 0x45e096800f0006)))) (q (q (q (w 0xc4f2800d13d9 0x3609680dd001e 0x342a68ab90975 0x177c2f081170b0a) (w 0xf2406e835d0416 0x14096804309ea 0x160018031008e 0x37400283cf0209)) (q (w 0x3c0018031008e 0x195403286528007 0x36177808e800b 0x3b3c1ca818d0739) (w 0x96c02d8174801f 0x281c7d5403184e6 0x26344ee89a1193e 0x27d400189fb13de))) (q (q (w 0x2bb42ce88bb1e16 0x80c2f8861b0142 0x10c38b81b304e6 0xba41ff8335018e) (w 0x4e2023caad0006 0x3a018c2730062 0xffc023803117d2 0x2e62007c2e9018e)) (q (w 0x1fc1ff8107054a 0x52018c00f018e 0xe541ce8bc90296 0xcd40fc82a103fe) (w 0x31c007807b0062 0xea007c3ff05d2 0x102018c26307e2 0x18ca01dc22f06c6)))))) (q (q (q (q (q (w 0xc31a40478006 0x286001862e811f 0x25da063c00313cd 0xc4d040dd8006) (w 0x45e0018524820f 0x27d2095c00313f5 0xc4d9412d8006 0x52e00189ee8273)) (q (w 0x27720a9c00311d1 0xc4c641758006 0x6a60018b78831b 0x3cca0d9c0031ded) (w 0xc78741f98006 0x82e0018f02840b 0x1cca110c0030a7d 0xc21942238006))) (q (q (w 0x8be0018dbe8453 0x46200cc0030031 0xc07541198006 0x8ce001851681d7) (w 0x385a001c0031b69 0x130c21f424181b6 0x1c5459c424d8a36 0x10a128c629160a)) (q (w 0x62428d425b8a92 0x1c5408e84511b32 0x4760fb8e770666 0x10a0c4c5450085) (w 0x36c08e41f78a82 0x94644f8250823b 0x192136c45f0b45 0xd4c08e406584ae)))) (q (q (q (w 0x95e2f7843c823b 0xf5a138c359109d 0x17bc5864273892e 0x9de154832484eb) (w 0x366213cc34512d5 0xfc470242878be2 0x7e00f80c48543 0x2d2062c05f044d)) (q (w 0x5640da40b589ea 0x6d602e8a5282b3 0xa7a113cd010939 0xf840ef429f8bea) (w 0x4be1ac812e83bf 0x10a152c4770085 0x11bc02142a988fe 0xaee2d080428557))) (q (q (w 0x10a15ec47d0085 0x15b402142cd8ad6 0xb762b7804285b3 0x10a175c5910085) (w 0x165402142f38b26 0xc262d28042860b 0x10a187c5710085 0x4840214127824e)) (q (w 0xc4e29e80428243 0x10a192c5730085 0x14e4021433388f2 0x4a60948042866b) (w 0x10a092c1250085 0x151c021434b8a86 0xd4629384808087 0x4a00ac5270029))))) (q (q (q (q (w 0x149c2bd40138a4e 0x16049800486a7 0x141202dc05b02b1 0x114414f415989ea) (w 0x4be314812e853f 0x2d2a08fc11f0571 0xa9c17642b99252 0x7f419642a79276)) (q (w 0x17d432a41fd8be6 0x223c7e742ed86a2 0x10147e2432d8d82 0x7fe083832d03fe) (w 0x7fc1fa8ad31df9 0x7fc5698104865b 0x4b2082c32d020e 0x4120ffc14b0cbe))) (q (q (w 0x7fa082c3f506fe 0xe140d8432d805e 0xd762f98f3a86ab 0x41a1b0c1191b39) (w 0x14c21b2c2d314d6 0x21241ee83df0a56 0x13d42a687b71a5a 0xdec1cf873686cf)) (q (w 0x51c187873486d7 0x22bc403836a828f 0xdae11f81470e96 0x7742f5878f10e1) (w 0x8fc0df836b031a 0x2a4468e41dd8bc2 0x10dc3a5436b838a 0x15841b5818d028e)))) (q (q (q (w 0x77400f83270336 0xd9c333865d09ee 0x54c0ba85e10cd2 0x51c5f6818c83bb) (w 0x7745a68d2d10b6 0xd9c0638a6b020e 0x19740ff83650006 0x1784334832d043e)) (q (w 0x8840a9814b02ea 0x34742648382828f 0x22c445787e9100e 0x1a4444f874b02b6) (w 0x76c4938d1483bb 0x16ac09c818d0466 0x6fc69584f503ba 0x17840a98001047e))) (q (q (w 0x6083813907b6 0x8e41bd83a30335 0x22bc2f6880711be 0x36a41c141dd9162) (w 0x1edc38988090ff2 0x68c0cd821b064e 0xe8c5408d1c86d7 0x63411981c506d6)) (q (w 0x1a4435286a70b56 0x17840a981dd0e96 0x4083813907b6 0x7ac067832283bb) (w 0x314c07f8339021e 0x1fd440383a31b42 0x1e5c3e1819b0fd2 0xda419388b1115e))))))) (q (q (q (q (q (q (w 0x18e4696874b09f2 0x41c00081dd047a 0x197409c83db07a2 0x19a433385e102a6) (w 0xf2a000c607043e 0x22c40cd883d0ac2 0x54c696874b064e 0x20f428340ff82ea)) (q (w 0x31fc0c6410f8172 0xc3c55741dd823a 0x19740f5c7370e6a 0x5d40a9863906ce) (w 0xc8e10f86690bc2 0x13d408788490aa1 0xa5424243398a9a 0x77406e83391bd6))) (q (q (w 0xf7c0f584f50a9a 0x5d40a9865d07ba 0x20e214ac6690bc2 0x77406e8deb167a) (w 0x17840ba84f50a9a 0xd9e2f08d2c8673 0x1ac322436b843e 0x1340f7882f0f56)) (q (w 0x201c43a8d1d0706 0x6fc45888af0fd2 0x13e427b80ff0e96 0x54c14a833906d6) (w 0x87c33486670bc2 0x7aa035c3230002 0x1a2467740ff89ea 0x3fc2d5818d038a)))) (q (q (q (w 0x1ac34885e10cba 0x2fc449d846c80d7 0x55c1a9805f03a6 0x240c0f5812f0e76) (w 0x4202fc3c9010a 0x41a07fc3090576 0x51c000806b00be 0x8840ff832d06ca)) (q (w 0x7aa000c65d0296 0x17e0ba821f0b0a 0x3474035c1bf06d1 0x1fa40e081a3021e) (w 0x197402f8000821f 0x13b2000c32d0442 0x16ac73e873b0d72 0x326c35f405f8772))) (q (q (w 0x611080010cba 0x1d658f876300e9 0x9ba097c30f00c1 0x136414c841b1932) (w 0x20e20a3c3e9072a 0x1eec3a140f181e2 0x7da0abc7110b0a 0x161407e41c188be)) (q (w 0x1afc007813881fb 0xc94097400f85a2 0x1261478048825f 0xd2a0e9c23702e5) (w 0xec03c41ef81fe 0x9dc75c403b8596 0x9be5a883f51732 0x1edc45886391425))))) (q (q (q (q (w 0xa3e017821e84ef 0xd1c71c427784ee 0x1cec5af82c90946 0xa540ea821e852b) (w 0x4d4089839f0336 0x197413b838306f6 0x1ef4334866702a6 0x4d63db88b10e26)) (q (w 0xf541ed8411043d 0x75427a813483ab 0x52c32e822f03d6 0x7fc08c86bf0272) (w 0xcec18f41358002 0x75628f80c901ba 0x144a13bc33b01b9 0x2f5a0eac51b03aa))) (q (q (w 0x88214ac3c509d6 0x197464d4135826a 0x4d609a81cf0256 0xa6627482f30bad) (w 0xc7e09383050695 0x1cd2191c4cd03ed 0x1cea196caaf0aea 0xfc4161832d0b8e)) (q (w 0x4d432e82211252 0x26c11043398002 0x26e00084e90d72 0x2efa19dc30d0441) (w 0x399427a822b0646 0x10406380710f52 0x1c2c05b889f008e 0x105420b80dd02e2)))) (q (q (q (w 0x13ac0c88197081e 0x2abc0bc86bf020e 0x197411083b90792 0xcec09a83390002) (w 0xb7403040718002 0x2d342814171859a 0x37406380b70bce 0x41c1a786bf0136)) (q (w 0x2ebc21183e91302 0x152c038814b083e 0xb2416c84f5026a 0x26e000822116be) (w 0x41a033c4f500cd 0xfa435f80671ba2 0x31c2f3819701ba 0xe2033c191113e))) (q (q (w 0x541238203014a 0x1afc4498e110026 0x71402b82cf05a6 0xd140c68107016e) (w 0x19c20d8337069a 0x173406e8087113e 0xb2404d8191032e 0xb645af857709ea)) (q (w 0x4d40a5854b0442 0x603883390002 0x1974000873b0441 0x17c40bd400180e2) (w 0x3de47a8832e8073 0x19e27a81f680af 0x1c62ab81111b29 0x7fa043c2431069)))))) (q (q (q (q (q (w 0x484021409b8002 0x2c3c55780a8814b 0xb2c68180a98d06 0x5ee5af85da826b) (w 0x14520ffc18f113d 0x1fc42642038a3e 0x2acc0bc422180f6 0xc342758f211d46)) (q (w 0x2abc1e683b9161e 0x8ae15281f682f3 0x99c14480c3023d 0x16242c387410dd6) (w 0x5f628f817c848f 0xaf4144c2f303ed 0x7da197c1710647 0xaf432942ab8556))) (q (q (w 0xb141408fe28673 0xd1e25084ee8677 0x5ec0da84a100c1 0xcec28f81b596be) (w 0x12840bd434f832e 0x5120bdc33b0d16 0x1a1a0a2caf315a2 0x52a0bdc19702f6)) (q (w 0xb4432e8b6502ba 0xd960f48139020e 0x296c7f1804f0295 0x1b940ba82af050a) (w 0x22cc43a8885176e 0x197434f8b9d115e 0xa165c98604809f 0xd1a1b5caf31532)))) (q (q (q (w 0xbac28985d308a6 0x82c455854b0aaa 0x6d21b6c12d0256 0x147c0bd836d0d02) (w 0x19741b5417b832e 0x1ddc7f241b5820e 0x2edc65b869d03f6 0x6d44118881115e)) (q (w 0x39432e8209009e 0x87c0bd817509ca 0x4b4119813906ca 0x13c04c812a809f) (w 0x4b4119817b02ea 0x2640ba404f86ca 0x6d6095812d02f7 0x174c0fb84c1068d))) (q (q (w 0x13d431f82eb0a96 0x147c0cb870d025a 0x6d6027812b036a 0xfc00e881d0eed) (w 0x218c4148c6708ba 0x2fac2fe86970d3a 0xd3c0ba84e509ee 0x824027870d036a)) (q (w 0x4b4072865d0466 0x1ffa027c365043e 0x50430241b58b2e 0x22c4457832915a2) (w 0x4e413b81068283 0x2a616580a884ef 0x8841758a43018d 0x257c1168e65035a))))) (q (q (q (q (w 0x13a437c861d0812 0x176c3468e6d02fe 0x2a432e879b0baa 0x1a6419d85a7032e) (w 0xb4428f82cb1fc2 0x8cc0278139020e 0x180a0d6c277066e 0x1404284870d0606)) (q (w 0x2eac4518329107a 0x4ac083865d0abe 0x8cc13b804f0152 0x1f7a027c1ad02ea) (w 0xc1c3db41ad9252 0x86c01681150a5e 0xc6c3a2402d82ca 0xb145af41659dd6))) (q (q (w 0xce2110cfe30e76 0x211a181c5ef0d86 0xad4658431b898a 0x68c25887e100d2) (w 0xabc45c42b59aca 0xe7c4598423110a 0xabe34b82290e86 0x32dc3a1869d04c9)) (q (w 0x82415a433b973a 0x4b40ba815301ca 0x2b44442829110ae 0xcec45788b3116a) (w 0x5d4095812d01ca 0x19c433984b0856b 0x99434f83e11676 0xad42da85890b0e)))) (q (q (q (w 0x4ac096815301ca 0x47c658426582ea 0x2e742c3806d0fc6 0xa92036c12d151a) (w 0x194c736845f0a6a 0x31c1ea85ef083a 0xabc3a386910afa 0x314c35f806d0452)) (q (w 0x221454688051016 0x4f409888a5113a 0x12c1d68cbd030a 0x4b4104818304ca) (w 0x34c2036c1750256 0x5ba098ccbd0aca 0x2a34148872b196e 0x214434f869d15a2))) (q (q (w 0x4c42df8afd10a6 0x32dc0a18742827b 0x1a7c0a1416f973a 0x137c19c80108287) (w 0x50c063815b0bde 0x31ec348857d0d2e 0x22cc01088850d7e 0x1394095816f115e)) (q (w 0x7ba0b7c12d02ea 0x31c2f784df000a 0x1afc0a586910d2e 0x2a341ed8bdf0e86) (w 0xa44339889d036e 0x153c0b781a30756 0x4c409e854b0ac6 0x5d4272812b02a6)))))))) (q (q (q (q (q (q (w 0x3aec35f4131825a 0x68c08680050ce6 0x152c2b285630696 0xbbc45b413d82a6) (w 0x163c35f8005017e 0xaa41528237027a 0x17bc3298655057a 0x1a5c3a08143018e)) (q (w 0x160c09686910afa 0x3209ec5890b0a 0xa9405f80111cda 0x24c32982bd0552) (w 0x6020b7c4df0bde 0x2a341234183824e 0x2f6c452889d110a 0x19cc0d183ad197a))) (q (q (w 0x54c104876b0ce2 0x4c409e812d09ca 0x4e413b833700da 0x4ac10f81750466) (w 0x320a0c2c04f020e 0x158c0d183ab0ce6 0x13940a981850aca 0x1b4098813d025a)) (q (w 0x8cc09c8277066e 0x41c095821f02ea 0x17240964185809e 0x86c5ce88b3110a) (w 0x16242c3813d030a 0xcdc0ba806d0262 0x41c02782770466 0x87c095812d0272)))) (q (q (q (w 0x24a40be8f9a80db 0x71c0dd41318a3e 0x4f6095866b0756 0x1d1408f83e30185) (w 0x321c44e8a8d173a 0xdf43a240c38e5a 0x68c0a08b9d0e86 0x138409e80c3075a)) (q (w 0x4ac335815309b6 0xbfc6cf88828187 0x19ac0618c830dc6 0x4e408382330412) (w 0x30e10f812b025a 0x95c30f81f10261 0x137c0d6411f8bde 0xb445141318a3e))) (q (q (w 0x226475d88af036e 0x1afc1ed8021074a 0x19ac28f81b50262 0x1a5c34f869d018e) (w 0x1b42d880c30afa 0x54c0278277043e 0x4b409c810705a2 0x35ec0ba402d8256)) (q (w 0x228c41e81e90e1e 0x4ac096866b08b6 0x52a036c1070d7e 0xca4016806d1736) (w 0x4b4335845b1146 0x1b608386bf0256 0xca40368091018d 0x4b4335845b1146))))) (q (q (q (q (w 0x1b609581070d7e 0x90c2f484470c15 0x68c0d8837717f2 0x2460898111022a) (w 0x183430581e70921 0xfbc65f40c397f2 0x5d42a7863e8223 0x1b40f4822f0222)) (q (w 0x446095812d005a 0x4b40ba827f0ee5 0x4442d481e90256 0x4ac096806d0cd6) (w 0xc34019402d805a 0x13c13b82330442 0x4e447f81068067 0xcc0ba854d09ea))) (q (q (w 0x41a019c1e9005a 0x52c04d81390db2 0x31a036c1e91a7a 0xb2019c06d0066) (w 0x7aa036c04f0e6e 0x221462982670122 0x22bc4598bff100e 0x5d42728c111162)) (q (w 0x121c096869702a6 0x2abc1dc86bf065a 0x4e4027806d073e 0x31c019821f005a) (w 0x2462c480c280db 0xa9425482730051 0xc0c22a873d155e 0x2e5a014c5b11876)))) (q (q (q (w 0x4b4088c14b0afa 0x13c0148033043e 0x2a014c06d005a 0x11141b48457037e) (w 0x50c183851b1cb2 0x2540088cb501a6 0xaa419a82490d7e 0x1a443298655164e)) (q (w 0x1394168815304ee 0x72c18185ef0a96 0xc94030804f058a 0x16bc119830f155e) (w 0x3e62005c139020e 0x93c79e80bf0626 0xca453c8c0e812b 0x1a4450988b1115e))) (q (q (w 0x8cc0628b030372 0xdea062c139009e 0x20f440385090602 0x284a069c8b1115e) (w 0xc0c04a86bf0016 0xc3c19280610bde 0x34c02781390b5e 0x1afc1ed80c5046e)) (q (w 0x13c2f78303012a 0xc3c030854b05a2 0x4e408385af064a 0xb42d780290222) (w 0xcc10f812d00da 0x8cc19682208017 0x2c0ba8277009e 0x4a41cd400b805a)))))) (q (q (w 0x252014c7150bea 0x29da014c0290cb2 0x84717402d89ea 0x21a445781648067) (w 0x41c09c85e7028a 0x31c00580010296 0x4aa036c21f0006 0xb2c19b806d176a)) (q (w 0x2f32036c00b0466 0x216c5468a630122 0x54c6f08b9b09f2 0x409c810705a2) (w 0x31c2f3821f0006 0x1afc0ba800b0296 0x123 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16175153261),(1,128658296529007),(2,8781713157805590405275),(3,139101912670389),(4,1477237307122982937),(5,131953610620985),(6,7158192487895150117023),(7,9408974513344721887283),(8,13825851550),(9,734173611150237787),(10,878288799226093659),(12,2877989338365145890834),(13,1035949973911912598),(14,145138219417609),(15,2804202365919269502997),(16,229256563482677),(17,369325959327064084),(18,17114603703),(19,72846599242925462586622112),(20,39216992789143035910968403439920627802),(21,8670816494189718904986),(22,4685981958111276785714),(23,2089201),(24,9371954896378042433595),(25,4686036005152746823733),(26,1139539913106489500),(27,8892375605648502759575),(28,127007150604483),(29,8892375605646489600164),(31,1468229558850871362),(32,1245321),(33,120959836307546),(34,186925366001741),(35,15638249640),(36,23576378033471526839533598),(38,1842014031989407748),(39,130304343179321),(40,68726725337185),(41,8523418180336443785369),(42,1013413282399518873),(43,8523323608043005337778),(44,1085491216932651161),(45,8634071626479874457757),(47,76473450484245343990407337),(48,13691617436),(49,16980517099),(50,1058457525413044379),(51,122060556288083),(53,1769960286846230532),(54,76775423657686179511697465),(55,17114734775),(56,423388398255300637),(57,222852783929093840212819329028),(58,70729097265500169579045018),(59,1139541013356257449),(60,8892371076208338976932),(62,572013784102346831),(64,101561870416197144065417241),(65,11437233557519181594646),(66,139100503318692),(67,1517749360589422596),(68,1085491219281592478),(69,2089191),(70,1085491217872265369),(71,16108036264),(72,628944270603931817945196822585),(73,1071986469458370723),(74,4787230566592721545741567859728474),(75,123707340423321),(76,8389533793),(77,1917037),(78,8892393622246639665310),(79,55617266225360728415731863),(80,16108036326),(81,124257834385557),(82,990902981246558298),(83,1085491219281666229),(84,1139543212782067865),(85,7158138430403755819156),(87,1139537714083176617),(89,72846488553453821007102113),(90,1558304301251256397),(93,10182836931263069331474),(94,873797844385079445),(95,13825990843),(97,886398317388842341316310482948),(99,1884262),(101,117278939093348054038970372),(102,84626873656075871471214600),(103,1252017190694215698),(104,9335133466374819872928),(106,1044962121640099993),(107,69823066997088299727077529),(110,1245208),(111,106664910143639),(113,11437233557519181668374),(115,486442641933115417),(116,321265605151830628704753735488797964312740),(117,140204713050300),(118,208915598319661),(119,208915598368813),(120,1535779156154605594),(121,69520023853918551547248790),(122,846779546028294298),(123,846779546229620895),(124,562164749229097570219575013296928326828036),(125,8892344068355275432072),(126,1039908021006615113566446321668),(127,14966702170),(128,208915598680141),(129,972878685253345428),(130,1148544910854299700),(131,1474612),(133,208915598319645),(135,1042464293619077985091960799236),(139,15034163352),(140,12483739699),(141,17114652897),(142,127005875314841),(143,71939757281747201628119193),(144,102814874558554),(145,4259935082890376304497749189890511333337800708),(146,873787398823305306),(147,102815008776282),(148,873801142919979098),(149,2064508),(150,1966192),(151,139103053381722),(153,37782732329119598619615236),(154,9335137996364538257561),(155,72846488553457669969150128),(156,1490998),(157,8892344056810604667033),(159,10330451431642890444808),(161,1765480880501809182),(163,8633923006042702536882),(164,10403119253),(165,1917034),(167,596754805792061237091393298584),(168,9298226478424239046832),(169,5),(170,67707446803754949526552728),(171,38387453493360439895416858),(172,22817759252),(174,2089195),(175,210015244001311),(176,8377100688286760867958216534483026),(177,14499703851815465615364),(180,115463853326510728799469599),(181,255039224581488759049782706180),(182,7342299593926838452232),(183,8781713157805925949530),(184,123709890592858),(185,104466155479210),(186,1835104),(188,628950013407407863404263030944),(189,15033409649),(193,67102393593621030745849946),(195,59380205363291),(196,999920077112557658),(197,1297054836638056472),(198,1376296),(201,7017978670445036409790575547867140),(204,520005961291140127461987923537223378993207),(205,1747438439814627332),(207,139104396075189),(209,1769956437951479812),(210,128451984121095870547787811),(211,1035923583082487973),(212,16175194211),(213,8264997132317454934192),(215,139104395632809),(216,1783467236833591300),(217,1144046259231162536),(224,122060555370571),(228,1823999633479925764),(229,71335294173751263377039523),(230,72846303856305310170136739),(231,15704498285),(233,104466155479083),(234,767590834625535208870346399794),(235,3984938117768413618217),(238,69822218280180437767307317),(239,38387563989156953713926185),(240,1612358492499599401),(244,2089050),(245,16980475994),(246,93699720585582987004280887),(251,122060556288090),(252,1711470125062791260),(253,213860246470686),(254,8560329682882506670243),(255,1085498917339275417),(256,842272647664648340),(257,123709957546134),(258,11585393046780497068058),(259,1035937327917359263),(261,139654890127590),(262,1720444883556556847),(263,14094897809208430526543),(264,129208119910569),(265,1040453572465483959),(266,960752695830319249152429752324),(267,217708537167902),(268,11476992165),(269,215509513912350),(271,2080894),(272,9335115474516768530585),(273,6862999512079604842516),(274,130303403532450),(275,216077926498322),(276,9372080957029998100540),(277,1058467972988379226),(279,1917027),(280,70124486750208470048587912),(281,100067639099449),(284,1751936541212688388),(285,56826413423918640950165658),(288,855784546259771545),(289,1787965338231652356),(294,1035949974113239190),(296,8892371076209278525598),(297,71939794188743397875146910),(300,1769950939722170372),(301,122059347935322),(302,8892375605648972603550),(304,51509836377268881955445993092006739986),(305,100617059377302),(309,314460346836157933512206548996),(310,1630414674062090347),(311,1148549862079783065),(312,918833841128571028),(314,129208120107174),(315,100067638968377),(316,113261980065942),(317,59380540866651),(318,112162870960277),(321,873802793664045225),(322,13135613063733638012981),(323,130857387450534),(324,1013430876330606682),(325,1751961284318208030),(326,93696436745360302324047897),(327,1974398),(329,8633950029289935356063),(330,8892344075502637981849),(331,210015244501039),(332,8892344074404334141530),(334,9335047897981899915421),(335,9372026983113165430979),(336,100617260753065),(338,129206375243866),(339,100617462079641),(340,129206240960602),(341,999920077448519770),(342,13356212885382383886439),(344,100067035119783),(345,13577312605488443400233),(347,4686036005156035502171),(348,123707340472473),(349,14966972506),(350,129206509461594),(352,61146779990770796011112817503074746372),(355,72846340749793457857699976),(358,123709890863194),(364,139103322218586),(366,123709890469978),(370,129208120000693),(371,1044962119291134120),(373,15101321306),(374,589330793994095842303828901979),(375,13020651699),(376,53329871052825),(377,123710025097306),(385,1062978720179544154),(386,123710024704090),(388,14966579290),(389,72846340934455336969306265),(391,139103053652058),(397,71939646596767063907811481),(399,1013430874988077146),(400,45083533844505),(401,1058469622255837274),(402,139103053258842),(403,213860581916676),(404,3449189),(405,1044962122311131319),(407,1058469621383135322),(409,113813078171738),(420,572017632728301606),(421,122060555894874),(424,927853687049044059),(425,1008927826257346651),(426,27506124898046812728033284),(427,25569402987),(430,1040450274199036067),(431,72846562344933713190977710),(432,3772978834840964075139390450917431),(435,38387453538397535076859954),(439,126951526295940548000055300),(440,948299853193923863182257569851),(444,123707340300436),(448,2804202359321729925138),(450,1787979085415464964),(455,572019282264277054),(464,1751970081485447198),(478,102816619602077),(481,1044962120767660190),(482,13691756725),(483,213861655527428),(492,1135019818724311220),(515,8781690601870007148695),(517,208915598770267),(533,855785096552505507),(534,815246651652620424),(535,15168192699),(540,578529539658616447770048764928558920663075),(543,126457663250626),(544,228706942173246),(545,1671365),(549,22971841336692315527544836),(551,208915598811213),(556,124835942883488859645296644),(566,89620667891861),(570,22971398560786952654913540),(580,14315177857138872139851),(582,69787045954241170062310506688334430212),(585,1630372891680661546),(586,1747458785141817348),(594,1085496718383702182),(601,23576857594774246886965252),(603,68726053838893),(627,12396716473473078771788),(647,3615998737642263298073),(648,187473980727337),(657,68726054158413),(662,1558297154291458074),(680,104575662488404121520398365),(702,131957099847791),(703,129208119943351),(716,208922913775708),(719,13020602547),(721,1630372891680661578),(723,1085491218006483097),(724,17114685665),(725,1085498367919579305),(726,7527113854721564467354),(727,69826572460123),(729,13503521126143666995231),(732,103366375415972),(737,229254751469604),(741,15385080012813586194474),(744,1711436583984865309),(757,1612349146650714147),(758,231454378844210),(776,139103993340085),(778,128108608413877),(779,8744752085973725454484),(780,15168135351),(784,1058472919918264490),(797,180324604911641),(798,69826572542046),(799,68727060840540),(803,195721459228708),(812,1062978719843999914),(831,1387138925356941337),(845,1058472920522178747),(849,13355929156956256428111),(852,1612358492500017231),(858,132507192090782),(863,1523770),(866,23958618203),(871,139103724544169),(874,22818037851),(876,486447589735456821),(878,72846082662024456281907353),(888,4612100382032457539620),(903,140203505017057),(941,59380205240340),(945,846779546229661850),(952,3514709),(954,1603340847884443689),(956,3318025),(964,139100771778743),(966,124825206662251983023669283),(968,102816686710948),(969,127243058301481241373081635),(970,3252501),(972,3252503),(973,8892344074404938490016),(976,3514649),(977,3547417),(983,233103042428978),(984,15772082339),(987,231453774987314),(991,846779545894019226),(995,125736254805352517990801458),(999,72842466568679330905661465),(1001,16980345013),(1002,3186987),(1003,3219755),(1011,3416373),(1012,3449141),(1014,1720444883825385534),(1015,3547445),(1016,22885007458),(1018,3449143),(1029,3383643),(1030,210015244394575),(1031,3219773),(1035,3416411),(1036,229254751731762),(1037,12987079838376688607257),(1043,3481929),(1044,3514697),(1045,3187019),(1054,3449173),(1058,1085471975143637145),(1067,3514721),(1070,59380540866642),(1071,187475122028636),(1075,1531268956839895077),(1077,1040445327000658083),(1081,1085495067438309552),(1082,3416427),(1083,3481963),(1084,3187055),(1086,27984830499),(1090,3481969),(1092,8389484641),(1097,139100771770522),(1099,38388006895682099278700597),(1100,1711436585461309493),(1103,132507192058014),(1109,68727060791378),(1118,486442641329135641),(1122,8892344065607100465333),(1125,25569230868),(1128,131405465510039),(1129,1387139475112747028),(1135,229254751510547),(1137,127006143865001),(1141,16980467937),(1142,8892393620598446194864),(1149,1139542662825025693),(1155,30240126869529),(1157,14020088499305101828141),(1158,113261980065945),(1165,195728505806955),(1169,1040440927611838622),(1172,15101321390),(1173,1376393),(1175,14130701413051953242153),(1181,100617462005913),(1185,6936804533563976073298),(1191,11437553315291949621286),(1197,1085496718316200105),(1201,17114685623),(1216,13825990839),(1289,1720444884026351671),(1290,104466155479194),(1291,139104127639708),(1292,3383607),(1295,1085468677548400800),(1308,3481957),(1309,59380205314098),(1311,186926976696402),(1312,3481959),(1315,103366643867802),(1317,16980222155),(1322,3383659),(1323,1630371791967707210),(1325,1630365194897940522),(1327,53882244522034),(1328,1603343596663513133),(1329,3383655),(1331,53882244448292),(1332,8892389116999288594608),(1333,16980476085),(1336,130857454854339),(1343,37782326334113491792052244),(1346,100065961246871),(1350,3383679),(1353,3615814069166618738708),(1356,3416405),(1359,3394471156330082484244),(1362,2924885),(1364,53881572982804),(1371,1085470876437389472),(1373,104465887043734),(1375,4058747612061388652585),(1381,15436701895),(1384,3416445),(1387,186925366124564),(1388,208919893876827),(1395,71637488735172821102379162),(1396,2974053),(1399,38387453335714659312222246),(1401,3416421),(1402,12550856857),(1405,1085494518957334697),(1411,1612358493171146790),(1413,1612358493171146822),(1415,139104396091548),(1418,29621708125842119395303462),(1423,846779546430947482),(1424,139104395632813),(1429,309514631529470910843974991898),(1433,60480388128838),(1434,22817767515),(1437,4686036005156035461182),(1439,32643210991114552409923620),(1444,1085495069049110735),(1445,123709957791897),(1446,1860040527677186101),(1447,1139511872942653588),(1448,17114579127),(1450,15705358435),(1453,16980344989),(1455,139103322218668),(1456,38387564232380472663433271),(1458,59380809293874),(1463,139104060407989),(1464,1148521271354851497),(1465,70126220762173494508462216),(1466,25569362012),(1470,38387564223372723652878391),(1473,23958618194),(1476,68726725337180),(1478,14021182889409192509485),(1479,208915598762076),(1480,1720444884026318895),(1482,1008898684031033397),(1483,62129789821025),(1485,23891640427),(1486,1720444884227645487),(1487,23891681387),(1488,69520245219352135603650710),(1490,441397847284686898),(1491,197368914264100),(1492,132507057873052),(1493,208915598770273),(1495,846777347407741088),(1496,1612358492768493606),(1502,209464213651492),(1507,210563725279268),(1514,1071983718196240547),(1515,123709957996697),(1519,1720444884228071518),(1521,8892402629444485013660),(1525,508967238280953953),(1528,94569275646117),(1530,227055728476210),(1532,1612349146650828835),(1535,3449191),(1537,3615832085214597103657),(1543,27985150034),(1544,14093884491596093153335),(1545,855787295844262058),(1551,1720571878760570927),(1565,139104060407995),(1574,1603343596931948585),(1581,8781695141208057520291),(1585,68727060881500),(1586,100617059377312),(1589,12102145102714717872198),(1591,16980345019),(1592,27808319387411326909693972),(1597,1657393389933281360),(1598,53881573097492),(1610,1058450378654703779),(1617,8892402629447102578844),(1623,23891640403),(1627,1720444883153903647),(1630,1711436584387518493),(1632,1067481766225600674),(1634,9335110951675620638893),(1635,139103993036956),(1636,16980467932),(1643,138553499295917),(1655,27649654820),(1657,13356357002219727183975),(1666,4612172461069388365874),(1681,186923486953549),(1682,8892393622246505341086),(1695,195721459155021),(1705,123159329734855),(1706,38387453497865138430500917),(1712,13208440772759499759657),(1717,122060287697049),(1724,102816485245081),(1725,22817808475),(1734,14093884491596361588791),(1735,1085496718383702214),(1741,180325276000281),(1744,1387141124581662749),(1747,208915598368797),(1750,1896048432230342692),(1751,139103993299125),(1755,195735887511588),(1756,139104395952315),(1760,139104395993275),(1764,7342702750563246543845719276347490),(1767,1720444884228071486),(1768,139104395993269),(1771,4169446090902021226537),(1775,1531277205123276829),(1776,59380205240370),(1778,15532644931812305838116),(1779,3023205),(1781,1531277205727256601),(1797,72846451614928575588163759),(1799,486447590540984370),(1800,1139515171880190122),(1804,1085498367919587497),(1814,11437553315291882373142),(1816,15034097867),(1818,106663500832919),(1825,53881573097508),(1836,53882244448306),(1838,68726658228316),(1842,103915929772194),(1846,13691756731),(1848,139104395952309),(1849,1008910231185637528),(1855,71939794188730202393526444),(1859,1080961229026295973),(1865,1040440927007817886),(1881,6789194545579406164120),(1889,1941701),(1903,106663500783767),(1923,1711499815500619836),(1933,1013431976714698909),(1934,1810629),(1940,995395035397914781),(1960,113261980008599),(1972,13577366650333441122352),(1979,56631023517746),(1980,8523251547150365376687),(2005,1603350194001715241),(2011,11544002637),(2012,11585118262331840045098),(2015,13356357000570459742306),(2018,104465887043750),(2024,1080995317913796767),(2026,68726054199373),(2028,846777347407716521),(2029,112162871017627),(2032,1013413282600845465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2474881 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c11081790b4d 0x9dc119812b0122 0x1afc019800b009e 0x4e4083800300da) (w 0x166c101406d843e 0x3864185889f11a2 0x24631482cb0b4e 0x6242c284f506cd)) (q (w 0x38c424f817f02ee 0x23b44228691113e 0x41c16885ab0e16 0x5d4314814b0596) (w 0x13c005806d0122 0xf6c19b823304ee 0x7fc09c821f0d7e 0x13c005806d0b56))) (q (q (w 0x16aa062c23304ee 0x1e2069c18f113e 0x4420c8e6503ea 0x18a416580bf04ba) (w 0x446229831a80f3 0xa4c098c5f318b5 0x29c408880bf00f2 0x34c31482cb0e0a)) (q (w 0x13c005806d018a 0x1e619b823304ee 0x3641f680ff0305 0x1a4444f86bb056e) (w 0x17c09580d300f2 0x1b40488175018a 0x9dc11983370002 0x1b610f800b009e)))) (q (q (q (w 0x363c5348d53026d 0xb2c314809100f3 0xc242a782288123 0x3160ba812b0b06) (w 0x49c2a785850451 0x10641cf80c50302 0x63c06c86bf017e 0x1a4435a86b30066)) (q (w 0xce03181750256 0x19d43db8bf906a9 0x1d0c4588bff0bbe 0x1e4a062c585056e) (w 0x1aac12281bf03ca 0x6c406287dd070a 0x177c3db88970392 0x71c2ff40c585a2))) (q (q (w 0x3f5419480c50cee 0xa5c25940c58bbe 0x228c458890b196e 0x177c7ea807d018a) (w 0x1f5c12240c58b0a 0x86c0b581bf0f1a 0x13f427d8cb70032 0x227435587b7151a)) (q (w 0xeb42e882291146 0x161444b80c50096 0x4ac16881530a9e 0x1aa025c5df00fa) (w 0x1f410d860102a6 0x177c45187b70652 0x22745468cb705a2 0x2274546820d197a))))) (q (q (q (q (w 0x79c1a4406b997a 0x194a062c3e10d56 0x2b5a069c2a90bea 0x3b7c09480ab015a) (w 0x8435f809305de 0x9dc45888af107a 0x2c031812b020e 0x68a088c04f01a6)) (q (w 0x44465b821b096e 0x3f54025806b018a 0x5d401985df00fa 0xb2c08381530272) (w 0x18c0958637043e 0x2c0368091018e 0xcdc1198277009e 0x81c37a822c8067))) (q (q (w 0x14645eb83d904fa 0x23442cd83ed0206 0x4ec16586b50d66 0x2caa025c51f0b4e) (w 0x38b2035c4fd022a 0x10943cc816b019e 0x195c3558351042e 0x3ee408982370186)) (q (w 0x1aa43f98153040a 0x41c35f802110d2 0x38b43cc80ce8207 0x195a088c16b042e) (w 0x56c00882a305da 0x44627d80e50222 0x44403486ab0185 0x1ac08188090f6e)))) (q (q (q (w 0xf54168815301ca 0x8443486a90fe6 0x1a62ef81070d7e 0x34c175843f03a9) (w 0x1afc01087f300d2 0x1c1c27584e91cda 0x169c1cf83d50096 0x24406380330276)) (q (w 0x87c03680630256 0xb440278277066e 0x2c1658139020e 0x2e005802f0466) (w 0x127c0bf81770311 0xb2c38588ed108a 0x2f8c0944021831e 0x108a019c12101a6))) (q (q (w 0xf14164867d0166 0x562025c2cd02e2 0x2c7a027c55510be 0xc5418883590432) (w 0x7da034c3b305c6 0x292c7ed406b857a 0x1ce414081f70696 0x26c707406d8e6a)) (q (w 0x3efc03340b38c6e 0x2e6c42d82eb14aa 0x26c2f380b31476 0x1afa033c6a10c6e) (w 0x2dbc61d810705a6 0x30e6e086be8167 0x24a478d410385a6 0x4645d780a70586)))))) (q (q (q (q (q (w 0x654081810718de 0x19c0598b0f079a 0x152c13d82d880cf 0x31c31b809b00ce) (w 0x13d45c18b9a80cf 0x18dc04d854b05b2 0x4e41b086be8167 0x4462f580188207)) (q (w 0x44411f85cb10d1 0x44631b809b0032 0x3da09bc3330511 0x2b9c00a807b1982) (w 0x3dc0094015802e 0x1882009c24b0f7e 0x49c35a401790d6 0x3a4c28d40338066))) (q (q (w 0x17c41fd83fd01be 0x3b7a07bc6190426 0x144c28a845106ba 0x1abc538869a827b) (w 0x18642f980f68283 0x11b40a48ae681ef 0xbac16c81f6828b 0x56e182801082b3)) (q (w 0x2a6440c88670c01 0x2f40a2416595e6 0xb6430b8013002a 0x4e1df82e316be) (w 0x562c584b50a61 0x216a05ec0e701b9 0x17f416f855701f2 0x13d42f38b6510ba)))) (q (q (q (w 0x5ae1df873681f3 0xc941878007198d 0xc3c11540079b5e 0x39c4590812e82ef) (w 0x3ca40a6807482f3 0xefc171816b161e 0x33c071417d9ce2 0x38e12c87970436)) (q (w 0x5aa0c0c4250031 0x4e2bb88eb0026 0x2f7c2d185830381 0x61616c87d28307) (w 0x1b2009c01318dd 0x2c41e3406d85d6 0x2a1400d40cb8196 0x32e06585048037))) (q (q (w 0x193c17780bf1c21 0xd405282a9057a 0xa201ac3b90e7a 0x18412782c50396) (w 0xee4192830f142e 0xa7c21d4029806a 0x3c7438b859f0552 0x1de2f78077015e)) (q (w 0x285466281490401 0x2961dc8c9505c6 0x1a541ea81d314b5 0x15340b040af9b9e) (w 0x23c173416189ea 0x1820c4c5ef0e2e 0x30ec181830f012a 0x9c204aca170bde))))) (q (q (q (q (w 0x2c2c635418f815a 0x194c2698176835b 0x4450b80610bea 0x19409381210252) (w 0x32546628e1104aa 0xee41f4889305d2 0x146c22281ac80c3 0x19606d8a41104e)) (q (w 0x8920bbc3e91c21 0x17bc10c8659002e 0x5547bc8e86802f 0xd1417080171302) (w 0x5c4c080d682ab 0xa9c0d3893a802f 0x69e14d8e8681af 0xd601a83250129))) (q (q (w 0x55204ac98100ad 0x5e1a282e1002e 0xafc6328e7316e1 0x258c7e886d30482) (w 0xfd43a784d30116 0x377c065415596a2 0x2bcc54c88191a46 0x208c4578198835b)) (q (w 0x12542fe41998fe6 0x6b46d0870d064e 0x66457987e710fa 0x54c2d780290d7e) (w 0xb4410f8175025a 0x2c08385ef0272 0xb62c2802c8333 0x29846d083270429)))) (q (q (q (w 0xca43f487b7110a 0x2bbc45888b303ca 0xa435f83db1822 0x5d40a985df005a) (w 0x87c063869705a2 0x2c09c8199025a 0x4344494029820e 0xb46aa81570d7e)) (q (w 0x1a5c2c284f50a9a 0x2c1a016c5df025a 0x14240ec883914c6 0x33243d8854b0462) (w 0x4b40508041069a 0x87c0148211018e 0x55e08380dd016e 0x22cc6d0826b0e89))) (q (q (w 0x19b433780650fd6 0xc45f5807d01fe 0x1a5c0a9815701b6 0x18435f85df025a) (w 0x5d410880c7005a 0x19610f8029020e 0x1de428d801d02d9 0xc440184e501fe)) (q (w 0x55c07280db0682 0xb403086bf00ca 0x8240ba81070bbe 0x84406386970632) (w 0x76096821f0052 0x5d409685af0069 0xa610f801d0366 0x78c2ef8ba7160d))))))) (q (q (q (q (q (q (w 0x4e41688029018e 0x6340e2821f025a 0x37aa014c107003a 0x1840b080dd1072) (w 0x6cc1dc82e915ea 0x5d4014821f020e 0x2e5c0ba401d803a 0x87c00e857d0296)) (q (w 0x26c51d4029825a 0x41c0aa813905a2 0x5740a581e90bce 0xa6014808b018e) (w 0x26c0a586d90271 0x41c0f485a9004a 0x56452a8cf2804b 0xb65cf8b6510b6))) (q (q (w 0x41c096813905a2 0x31c014814b0136 0x1afc169802c8063 0x31c018834d0f12) (w 0x52c04d8107025a 0x2954136402d8052 0x28ec018c85b02b2 0x4b409c82d1173e)) (q (w 0x52c117809b020e 0xd60148025043e 0x3745cf80e70061 0x41c0968035023a) (w 0x26c0148025043e 0x23ac016822f0296 0x54c07c40298052 0x52c04d80130d7e)))) (q (q (q (w 0x3ac10f81850afa 0x1b3c30880c70792 0x16bc03b402d8052 0xf24075821f025a) (w 0xc601681750052 0x4bc16281d101d1 0xf2439e83590b5e 0x250c27a812e806b)) (q (w 0x1cf401a82e11fb2 0xd640508beb0cba 0xf24075821f0d2e 0xc406385df025a) (w 0xc6014802d02ea 0xb40ba8beb0259 0x3ac10f857d0136 0xc411780290792))) (q (q (w 0x1abc33c85aa8053 0xc60dc803a805b 0x2c5451c81d90c06 0x1b201ac6290f5e) (w 0x1afc1ed803509ea 0x2c09c82d11b72 0x52c0598001020e 0x22c10f8029005a)) (q (w 0x4740208b728077 0x8bc01d4061869a 0xb2c3148061005a 0x764018403b8052) (w 0x28643f7894f0cfe 0xc631488391086 0x1a14587812f16b5 0x374287806583d6))))) (q (q (q (q (w 0x18409c82d102ea 0x1b601482cb0c52 0xf6c01a84f50041 0x16ac71886bf113e) (w 0x1b4054813500be 0x4117813905a2 0xb40458107043e 0x18a4030800b0076)) (q (w 0x1082010c0290596 0x52a016c19107e6 0x8401488eb00ce 0x96012821e806b) (w 0x18c0144035806a 0x41c00080bc8077 0xec010802916aa 0x684245807280bf))) (q (q (w 0x2ec432186410a12 0x11245318a550ee2 0x216c43184f909ee 0x2e6c45e80b71666) (w 0x52c06e80c70006 0x2d540a981070002 0xa401d805f00cf 0xa4017821f0042)) (q (w 0x1dc46bd81ea8043 0xa40548b9b10c6 0xd4000814b02ea 0x6bc01d80210052) (w 0xf2407540218052 0x31345748a5a8053 0x8dc00e857d0296 0x41c0d982e902ee)))) (q (q (q (w 0x87c010818d025a 0x3cc3d8809e806b 0xd141e4801701ae 0xd41708021010a) (w 0x6ac0d38fc4802f 0x8bc5e3874507aa 0x6e400b857d0136 0x87c01a83c9010a)) (q (w 0x37ac06e40178042 0x17fc431877104de 0x7140ae809b045e 0x5c0f48029020e) (w 0x5e0ba8021031a 0xf7c088403580ca 0x78435184fd09f6 0x298c52a8bf50e96))) (q (q (w 0xc3ba885b151a 0xee169814b018e 0x13d428781dd01b9 0x634169803b0a9a) (w 0x161403180010042 0x37ac2a680f08003 0x224c57a810d01ba 0xd42c280010d7e)) (q (w 0x87a000c01702ea 0x41c117800100de 0xd4a000c01700c6 0x1f4c535829d094e) (w 0x4170834502f2 0x61c0324001802e 0x5e117809b02ea 0xacc46980b90581)))))) (q (q (q (q (q (w 0x22042c380190fde 0x1d0c27c84f710ca 0x31345e385c3196e 0x4b42be81df1bae) (w 0x714168817502a6 0x52c117809b031a 0x840058017043e 0x5e08380010272)) (q (w 0x5e00b80630039 0x63404d822f03ad 0x41c00081390042 0x5c0f484f502ba) (w 0x760cf817c802f 0x641c081db0349 0x14cc23381150226 0x2d42a881930a62))) (q (q (w 0x1ebc35386a51092 0x46435f81030f6e 0x742a684f50b0a 0x4e40a9801700ca) (w 0x5d4010818d0002 0x5d42c2863c803b 0x2ba01ac01d025a 0xee5e385ff15d2)) (q (w 0xc5447d814502d5 0xb8c01d81b91af2 0x6f4039403b8792 0x22bc5e385ed11be) (w 0xe3c26e84e31162 0x1afc1ed8b7d1b1a 0x4b401a803b0232 0x54c00b821f003a)))) (q (q (q (w 0x840c680010272 0x8bc0a5809b02ea 0x740178028803b 0xf54220401d802e) (w 0xd6c29680a5102e 0xb8c0348b4f021a 0x3ac10f85850a9a 0x20e451f83c900c6)) (q (w 0x5d42a684f502c2 0x18c1e480eb043e 0x1c00b82e3003a 0x622003c01d002e) (w 0x24bc60840358042 0x1c3401a80c70d2e 0x84096818d0272 0xf2403180eb043e))) (q (q (w 0x17e34b8abe8077 0xec02f8035018d 0x87c00381190d7e 0x74031812d01d6) (w 0x409c80170792 0x1072000c021031a 0x1e05f80110322 0x30c0e28b4d19dd)) (q (w 0x13d4010818d0002 0x23ac1178065020e 0x5dc35f40178002 0x75c5a682cf0272) (w 0x634626885b1bae 0x13d40ac401d8042 0x296c22f8237003a 0x26c000857d0b46))))) (q (q (q (q (w 0x52c626885b14aa 0x940968021031a 0x5c0838001045e 0x374400bc00111d6) (w 0x2954091401d8002 0x2f1c0cb885b01ba 0xd140dc80d10bfe 0x52c04d8153010a)) (q (w 0x87c2be8021045e 0xa400986bf0c22 0x5c0c284f5003a 0x4646f0401d8002) (w 0x26c00984f5003a 0x5c3088185045e 0xb412840018002 0xe2009c2cb069a))) (q (q (w 0x10bc76180178552 0xbac07b401d82de 0x4095804f0446 0x632010c107016e) (w 0x41c010833f0026 0x974094401381ba 0xd2c18f88730786 0x86165862903ee)) (q (w 0x842a588cb171d 0x52c027822305d6 0x241c0c680b70016 0x4c09c81070256) (w 0x4e00080dd0136 0xb4c1d2870d1805 0x63435f833f0642 0x41c095895b0afe)))) (q (q (q (w 0x10bc11140218002 0x18a42d58a710cba 0x2c09c8907031a 0x4c2f786af0042) (w 0x4ac08380dd016e 0xbac28a40138002 0x1abc314811e8043 0x19dc1d58b3e804b)) (q (w 0x14440224029838a 0x25a01ac01f0cea 0x178c01a4039823a 0x7140118e430bca) (w 0x4f435f40298052 0x13d460182eb074a 0x41c09580290e1a 0x297a01ac0010a3e))) (q (q (w 0xdc11780210aaa 0x63431480d5004a 0x428f812b006a 0xe4005813905a2) (w 0x1c1a009c1070026 0x3acc35a81f30112 0x86165834d005a 0x960908ba90065)) (q (w 0x8e4273844708ad 0xce026819b106e 0xd606d82630571 0xeb42b480b918e1) (w 0x15a405c8a7e806f 0x159c2914039875a 0x14245528d3e8077 0x3a027c3270336)))))))) (q (q (q (q (q (q (q (w 0xca007c00105a6 0x36b42b388a301da 0x2e417e82fb14ce 0x177c09581530b62) (w 0x416b82d50e22 0xfa42d3802080bf 0x63432e809b0372 0x17c011875b1552)) (q (w 0x4e416986bf0db6 0x21a4354882305a2 0x862ef871102ca 0x1c4417b82f91551) (w 0x8c010828e8047 0x6fc01940218bbe 0x19dc05886a90c02 0x208c434856710b6))) (q (q (w 0xdc5fa8de118fa 0xce2ef81651eee 0x20c18e8167019d 0x1e5c43e81e50fe6) (w 0x19dc33a81a3003e 0x2e2400fc0b70172 0x37428f8d6b0272 0x13dc27c80b709fe)) (q (w 0x87c01984f505d6 0x1b6c2d881530256 0x15a454f40378002 0x159c0d8405f875a) (w 0x90c02f81c7009e 0x13dc01b8a93037e 0x1b6c10f803309f2 0x177c09581530b62)))) (q (q (q (w 0x932019c001018e 0xbac38380d301be 0xcbc4c08150806f 0x1ad401b867d0cf6) (w 0x19c165802d0f62 0x2d2c06e833f031a 0x2c5d284f505d6 0xbc10f8033066e)) (q (w 0x31c2ef81070042 0x4e2009c0010026 0xb4c16886bf15ea 0x65c50f82b88043) (w 0xb2c31480608067 0x5d4444814a806f 0xa0a02fc0010256 0x83c40d8c1f0302))) (q (q (w 0x214c43488af07d2 0xb5416b81650d7e 0x4ac2af871105a6 0x186000834d0bbe) (w 0x1afc1f4814f148d 0x2dc53f839f074a 0x4ac0ba855f01ca 0x10e43f540638002)) (q (w 0x6fc46981e50faa 0x17c027819b0c6e 0x177c0a98fd5018a 0xeac1d28039043e) (w 0x5d42af82d114fe 0x372027c0010256 0x2e5417886bf15ea 0x19610f8175031a))))) (q (q (q (q (w 0x72033c107006e 0x17c27a85ef0d5e 0x6345ca80290d7e 0x409582d1043e) (w 0x29c421781f8803b 0x20f42ee81a91146 0x18a409585011cb2 0x5042cc40298002)) (q (w 0x20f401888a30d7e 0x37408b80b70a12 0x87c09581750abe 0x38a018c0010c52) (w 0x180c65b820f037e 0xca43fa8a8d10ae 0x1664451889d114e 0x409581530136))) (q (q (w 0x228c3fa894e80bf 0x1974217872b0d7e 0x12940488a7103b2 0xd8c02f85ef0d5e) (w 0x13e427b803101ca 0x7431480290e1a 0x41c033813905a2 0x87c0ba812b0abe)) (q (w 0x37200ec0010026 0x1afa010c02100c2 0xc9c57a81bf0de2 0x3ddc031819b01ba) (w 0x54c03280210072 0x177c10f8fd50abe 0x4ac0ba80510cee 0x7c02740218002)))) (q (q (q (w 0xb447bb84f909ee 0x31c02880210272 0x157c0838153003a 0x400981750256) (w 0x4c033401d805e 0x6200fc01d0016 0x307c300881b037e 0x2a345318a3910a6)) (q (w 0x142441c883f1532 0x1f4095855f016e 0x228a00cc0010bbe 0x1ff435f81f9021e) (w 0x6406e834115ea 0x13e427b80650412 0x8c5d286770cea 0x7c06385df00a2))) (q (q (w 0x157c0838153043e 0xc64095801302ea 0x1bc000801d0016 0x52a009c01d0016) (w 0x238c2bf818d1f56 0x59200cc0010256 0x2bcc6578a990196 0x2b44227866b0216)) (q (w 0x4c096810702a6 0x124a00ec0010256 0x216c0a5823714aa 0xba400c857f072a) (w 0x1cb435f839f07d2 0x4095866b1132 0x661948018803f 0x2b405b837901b9)))))) (q (q (q (q (q (w 0x7c45180190446 0x409581070cd6 0x50c4068c7a8033 0x113c0d140218436) (w 0x71c6f2402381da 0x13e402240298756 0x20f401481a3044e 0x8401188a30652)) (q (w 0xb440b48b9d0072 0x41c0a980190272 0x410f812b0cd6 0x743f98881115e) (w 0x2fd200cc013025a 0x13d4387822f001e 0x7a42aa872b113a 0x4c096866b0032))) (q (q (w 0x3e000812b020e 0xca441e8caf0509 0x19ac083801f1146 0x2c0958013025a) (w 0x3c08d8001043e 0x4ac009812d02f6 0x318c063400b8002 0x409581e90aaa)) (q (w 0x4c005820b025a 0xb0c008400b8002 0x4e7058928801f 0x19740e786af1c31) (w 0x1e40e740198c52 0x7b43a3401d8cba 0x7e50c8a8d07b6 0x1c0438184e9001d)))) (q (q (q (w 0x9a42ff400f8d6a 0x96a010c6770e5a 0x1d8c05f80ff057a 0x58a011c025072e) (w 0x42c040298cee 0xe6000812a8063 0x335a022c0010415 0x18a400e40018002)) (q (w 0x2fc006401d8596 0x189413a82871d26 0x362f78a470476 0x13e1d08b9103f5) (w 0x60a02fc3e91825 0x1acc1af406194aa 0x1264018406380fe 0x49c12d834b00b6))) (q (q (w 0x3fc5a480bf0022 0x349406f403195f6 0x2b2c154851b01c2 0x16e175832303ee) (w 0x1cac320854b0381 0x2e82032cad110ea 0x19e03d80e107fa 0x4618f83230021)) (q (w 0x3d2034c15f0199 0x2a006c00d04aa 0x153c07e406d85ea 0x16e025805a80df) (w 0xb432e809d039d 0xb600580a7068a 0x16e005834500b5 0xd6c28f804b0ba9))))) (q (q (q (q (w 0x1ce00582eb032e 0x6f400480870101 0x1be036806e8013 0x25a03bc1490695) (w 0xa644c04035806a 0x1740ca82dd118a 0x42202ec00b068a 0x2c0cb835b0a3e)) (q (w 0xb84181809480f3 0x2aa03dc00b068a 0x167c71a81250146 0x4c46c78a711d26) (w 0x1abc2f7862915f6 0xb9400540838016 0x37c3618a70810b 0x7f41958abb00ae))) (q (q (w 0x15e00585ef068a 0x2aec28d83f31245 0x2c1a282e10662 0x15c108808e810f) (w 0x9e202bc00b05c2 0x39fa044c00b1ea2 0x1ac000814d1752 0x1fc15d82bd04b6)) (q (w 0x7dc0a68ca28003 0x12c191406b84b6 0x1dc138407f8016 0x1de02e82ab0016) (w 0x152c166818f0a11 0x24a401a805d00ee 0x2c17082a10112 0x2c14a813a80ef)))) (q (q (q (w 0x13ac36e879a8117 0x22c0bf8409078a 0x147c0cb85a70276 0xbcc0ad408b8016) (w 0xf1416480548123 0x2442eb82cd02e2 0x2c0538197143e 0x2c170809480ab)) (q (w 0x2f5404f80868123 0x24435c84530b2e 0x2c1708033006e 0x2c0f881cc8067) (w 0x110c00b8084806f 0x5c166822a802f 0x152c09b401785d6 0x21c0fe859901be))) (q (q (w 0x165c170808f00ae 0x8a02bc00b0122 0x8e00583b305c6 0x16b2042c2eb03ed) (w 0x940218011054a 0x460b8800b05c6 0x2a021c35b0015 0xecc005408f86b2)) (q (w 0x25e1dd800a812b 0x2a04ec06d0175 0xc5c00540a185c6 0x29603683ae8147) (w 0x2a053c06d0685 0x30400540a985c2 0x2b61a2800a8157 0x2a057cab70015))))))) (q (q (q (q (q (q (w 0xef400540b18f22 0x2d61e2800a8167 0x112a05bc42d0015 0xb1c00540b980da) (w 0x27e04f800a8177 0x2a05ec59f0015 0x243400540bf84f2 0x30e2dc800a8183)) (q (w 0x2a065c6150015 0x1b424640cd82e6 0x34607d800a819f 0x2a036c06d0209) (w 0x12c005405380a6 0x2e03a800a8097 0x1d62c683e30e8d 0x3361f582550199))) (q (q (w 0x1c0ca8ba900c5 0x30a031c0af0596 0x17e04a805f0432 0x32061c0ad0065) (w 0x17bc04a80050126 0x940158010800b 0x23c031400d8142 0x2a012c0cd012a)) (q (w 0xdc2f880b10252 0x284314808f0062 0x25c006400b812a 0x1acc000400d8022) (w 0x2a415080890003 0x5d406380510136 0x10ac04f40118072 0x3040448981017e)))) (q (q (q (w 0x605680a90002 0x157c0008e5d0295 0xe4063801102ea 0x369c077819a8003) (w 0x404008c03902a6 0x206c04e402b8072 0x22d441e88570a12 0x86c3ca8cb71162)) (q (w 0x13e41d481a30362 0x3ddc09980c50cee 0x177c028807d1faa 0xe40a9855f07b6) (w 0x1afc00081390232 0x60ba80c7043e 0xf5443b82ad0729 0xc2cc87ed114a))) (q (q (w 0x284063814b0136 0xc604a80230072 0x22bc56880230b31 0x5d4000855f0062) (w 0x16a000c039043e 0x1da018c05d1752 0x122201bc5df0fe2 0x17ac52b8d9b08b2)) (q (w 0x218c5318a551052 0x2e6c224844710b6 0x3742d885df1666 0xdc0c6803902a6) (w 0xc40a5809b0006 0x87c36d80ad00aa 0xc635f8001018e 0x1fc1a582a90035))))) (q (q (q (q (w 0x12c04582eb010a 0x6e0188001011e 0x5c42348f1b1f6d 0x76412180b7105a) (w 0x29545d88bf90c82 0x111c27c885b14c6 0x3446f0891b0892 0x22c17580411666)) (q (w 0x4e400080c70bbe 0x52c04780310232 0x87c00d80030136 0x37200dc03902a6) (w 0x2e6a01bc0730f9e 0x26c6b0886915e6 0x63406380370296 0x1afc01881390036))) (q (q (w 0x51a00dc001043e 0x3404a80a1015a 0x2dc0b880848063 0x2ec432081d908be) (w 0x246c42d8a6314aa 0xe406385df0082 0x26c0a58095011a 0x246a001c00d0006)) (q (w 0x6346b0886915e6 0x52c01881390006 0x87c000801b001a 0x1ba000c039018e) (w 0xe40a98d7b107a 0x410f800382ea 0xb2c016885c801b 0x4647bb401b8072)))) (q (q (q (w 0xe427a85550036 0x6e000800d018e 0x19d4004c8270011 0x2cd442e82df107e) (w 0xd406e8f7714ce 0x15542d885df0db6 0x54c063818d09ea 0x24ac03c402d8072)) (q (w 0xcf471680dd0192 0x78c40c8b150fe6 0xb409c811907b6 0x3406385df043e) (w 0x63400084f50d7e 0x155413d401b8036 0xe406380250136 0x19c5d4800e804b))) (q (q (w 0x1a007c0ad0166 0x3340218bd709d2 0x20fa003c0950026 0x2cd433a82db0012) (w 0x37442e8f7714ce 0x1b6c0078139000e 0x31c0c685b10bbe 0x54c02384f50aaa)) (q (w 0x26c42e40098072 0x3400d80250012 0x427a8555018e 0x21dc6e440018072) (w 0x2eac59d88a507aa 0x2601c80a10abe 0xb0c5688ad90845 0x36471680590fe6)))))) (q (q (q (q (q (w 0x10c0cb80790192 0xbc000400d8072 0x1554362891a8003 0x2dd45d5400f8072) (w 0x22240a5807b0cba 0xe400081750abe 0x4e00080ad0066 0x13e43fd80a704c1)) (q (w 0x341465b820f0742 0x2a3442b83db1426 0x229c35f81190fea 0x8bc00588a3113a) (w 0x740418bab0296 0x4e410f80010412 0x5d42af81e90026 0x2fc4051400b8072))) (q (q (w 0x2ea433e80b50156 0xac432d8655054a 0x1abc02180530026 0x32c30f401b8002) (w 0x52c357801b0c4a 0x400580531112 0xe402180e502ea 0x8bc0dc8bbc8017)) (q (w 0x7404182351756 0x4314808f0596 0xe4005804102ea 0x13e40de82388037) (w 0x303c6db802b09ee 0x1f1c42d8839113a 0x1afc08c83db003e 0xcf4444814b0046)))) (q (q (q (w 0x4e410f801b031a 0x5d42af81e90026 0x54c005811701ba 0xb247f0400b8072) (w 0x17542758171016a 0x10c0cb851f17ae 0x644013401b85d6 0x1c2c3848171113e)) (q (w 0x23c16580d10176 0x6c02082eb0c52 0x2f438b401d8002 0x17bc357806b0552) (w 0x20ca00fc00105d6 0x366c040880d009e 0x2a343d0882900d2 0x2e6c01d885b10c6))) (q (q (w 0x7c0a5809b045e 0x16c40f4821f0db6 0xf40098139067a 0x6c06e801d031a) (w 0x18ea005c0390016 0x16cc235818b084e 0x1d2429885bd0f66 0xa4135882b10f2)) (q (w 0x2a34405882710a6 0x2a6441e807106de 0x35ec2c28839107e 0x140ba84ab0d7e) (w 0x181c36d80c30122 0x2b4005855509ea 0x19d433b86650cba 0x634036821f0d5e))))) (q (q (q (q (w 0x54c000809b12b6 0x1b5400540138072 0x1cac451883d0072 0xe4009800b0aaa) (w 0x87c001800a8027 0x94c2034003805e 0x3406c81d904ea 0x4c09c800b00f2)) (q (w 0x24ac017821f0bde 0x1abc32e80050d7e 0x26c00080030032 0xa2c008400d8072) (w 0x33c10e828d1426 0x1f2c3f988af1146 0x3964607883d0bf6 0x37419e803d166a))) (q (q (w 0x1435f8119001a 0x4e4005855509ea 0x4c017821f0cea 0x1abc32e8019031a) (w 0x54c01c80010136 0x34444f8708800b 0x4ec05780410322 0x4314808f0596)) (q (w 0x107406c8408801b 0x65c03c80070586 0x3449580431fc2 0x253c40780a4800f) (w 0x189401f81d9103e 0x18ec09f8445002a 0x1c06e833d007a 0x4e427a8607043e)))) (q (q (q (w 0x20e44058a190026 0x52c42187a3104e 0x177430281c31736 0x6342fe85e30352) (w 0x228c398839f001a 0x20fc51c8005107a 0x15540008003166a 0xc08d80390016)) (q (w 0xe09680018002 0x574002c0010089 0x1400781e8800f 0xe2002c0070296) (w 0x5d2003c0030cd6 0xc01c8099002e 0x22ac01c400b800a 0x3627a85550006))) (q (q (w 0x52c005c0390016 0x8f41048474801f 0x190c02b80ef1ed2 0x15a452a88a51102) (w 0x18fc42d8a3915e6 0x36c08b8b9f0076 0xaec22980870a26 0x8bc10f857d0122)) (q (w 0xc0078153015a 0x1c00080050072 0x102a008c6bf0016 0xe4001801106ae) (w 0x17a008c00f000e 0x16008800511c6 0x20bc23484ad16c1 0x3c1c07783a9009a))))))))) (q (q (q (w 0xe3c56884290916 0xf6c45783711676 0x4e410f857d1b1a 0x3c000822f000a) (w 0xe40a980070006 0x152c03040118016 0x2e7c31f88af10b6 0x240ba82eb00ca)) (q (w 0x25410f857d045e 0x3c00180110d7e 0x2c00080070072 0x2cec294838e8013) (w 0x15f46c683db06e2 0x240028139043e 0xe40078003045e 0x1e000800b000e))) (q (q (w 0x2e45c68de70041 0x2e3c783855b0ab2 0x8bc004821f0afa 0x54c0018039000e) (w 0x46007800b0002 0x67426d825f0091 0x3da452d80750e8a 0x21dc546864718f6)) (q (w 0x229444e8329110a 0x87c2be80111146 0x1c00480050272 0x401c800f0006) (w 0xe2000c1e90016 0x1001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h42 h44 h50 h52 h58 h59 h61 h64 h96 h100 h105 h106 h107 h114 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u34 := (R u50 (R u42 (R u36 Z1707 36) 42) 50)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3585,(R u1 Z15 1),(R u1 Z15 1)⟩,Z945,Z1575,(R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3827,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1103 70),(R Z1900 u69 69),Z2788⟩,⟨⟨Z569,Z3945,Z569,Z569⟩,Z1281,(R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58),(R Z2906 u128 128)⟩,⟨⟨Z735,Z4034,Z735,Z735⟩,(R Z1453 u61 61),(R Z2381 u106 106),Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3652,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z981,(R (R u96 Z1638 96) u128 128),(R Z2644 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1148 71),(R u70 Z1947 70),Z2817⟩,⟨⟨Z616,Z3971,Z616,Z616⟩,(R Z1346 u59 59),(R u107 Z2259 107),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u1 Z804 1),(R Z4060 u60 60),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1486,(R u107 Z2419 107),Z3437⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3713,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1025 u5 5),(R (R Z1744 u106 106) u114 114),(R Z2721 u61 61)⟩,⟨⟨Z459,Z3902,Z459,Z459⟩,Z1196,(R u71 Z1988 71),Z2843⟩,⟨⟨(R u6 Z651 6),Z3987,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1400 u32 32) u60 60),(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨⟨Z856,Z4086,Z856,Z856⟩,Z1516,(R (R Z2460 u44 44) u64 64),Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3780,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1063 6),Z1855,Z2755⟩,⟨⟨(R u107 Z519 107),Z3929,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u121 Z1246 121),(R u36 Z2023 36),Z2869⟩,⟨⟨(R u7 Z697 7),Z4013,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1417,(R u42 Z2342 42),Z3321⟩,⟨⟨Z905,Z4146,Z905,Z905⟩,Z1552,(R u57 (R u50 Z2493 50) 57),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R u65 Z22 65),(R u65 Z22 65)⟩,Z951,Z1586,Z2607⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3833,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1909 6),(R Z2801 u114 114)⟩,⟨⟨Z578,Z3949,Z578,Z578⟩,(R Z1293 u58 58),(R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58),(R Z2910 u128 128)⟩,⟨⟨Z752,Z4043,Z752,Z752⟩,Z1460,Z2392,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3658,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z995,(R u1 Z1658 1),Z2680⟩,⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1155 71),Z1952,Z2823⟩,⟨⟨Z625,Z3975,Z625,Z625⟩,Z1362,Z2281,Z3178⟩,⟨⟨(R u65 Z824 65),Z4068,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1491,Z2424,Z3445⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3737,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1034,(R u36 Z1752 36),Z2729⟩,⟨⟨Z474,Z3907,Z474,Z474⟩,(R u96 Z1204 96),(R u71 Z1997 71),Z2847⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,(R (R Z2328 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z866,Z4132,Z866,Z866⟩,(R u96 Z1520 96),Z2470,Z3508⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3786,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),(R Z1874 u5 5),(R u50 Z2760 50)⟩,⟨⟨Z535,(R Z3933 u60 60),Z535,Z535⟩,(R u121 Z1255 121),Z2045,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z704 7),Z4017,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1421,(R u42 Z2348 42),Z3328⟩,⟨⟨Z919,Z4156,Z919,Z919⟩,(R u96 Z1561 96),(R u57 Z2502 57),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,Z963,(R u96 Z1618 96),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3840,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1925 6),Z2806⟩,⟨⟨Z590,Z3961,Z590,Z590⟩,(R Z1318 u122 122),(R u107 Z2214 107),(R u57 Z2928 57)⟩,⟨⟨(R u96 Z775 96),Z4047,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1468,(R u107 Z2409 107),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3675,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1001,(R u65 Z1673 65),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u42 Z431 42),Z3883,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1170,(R u7 Z1967 7),Z2834⟩,⟨⟨(R u6 Z635 6),Z3979,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1372 u123 123),(R Z2297 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z832 65),Z4073,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1505 u32 32),Z2435,Z3469⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3758,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1041,(R u107 Z1786 107),Z2738⟩,⟨⟨(R Z500 u43 43),Z3911,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u57 Z1220 57),(R u71 Z2003 71),Z2854⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1408 96),Z2333,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z882,(R Z4137 u60 60),Z882,Z882⟩,Z1526,(R Z2482 u128 128),Z3514⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3792,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1089 70),Z1881,Z2767⟩,⟨⟨(R Z551 u44 44),Z3937,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 Z1261 121),Z2061,Z2888⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,Z2363,Z3337⟩,⟨⟨Z928,Z4160,Z928,Z928⟩,(R u96 Z1565 96),(R u121 Z2528 121),Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3621,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z975 u52 52),(R u96 Z1634 96),Z2632⟩,⟨⟨(R u1 Z379 1),Z3866,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1139 71),(R u70 Z1940 70),Z2812⟩,⟨⟨Z609,Z3967,Z609,Z609⟩,Z1322,(R (R u107 Z2221 107) u123 123),Z3098⟩,⟨⟨Z787,Z4055,Z787,Z787⟩,(R Z1478 u125 125),(R u107 Z2414 107),Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3707,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1009,(R u65 Z1685 65),Z2704⟩,⟨⟨(R u42 Z440 42),Z3897,(R u42 Z440 42),(R u42 Z440 42)⟩,(R Z1189 u32 32),(R u7 Z1974 7),Z2838⟩,⟨⟨(R u6 Z644 6),Z3983,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,Z2304,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,(R u96 Z1511 96),Z2450,Z3481⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3763,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1051 u69 69),(R (R (R u36 (R Z1823 u34 34) 36) u44 44) u52 52),(R Z2751 u125 125)⟩,⟨⟨(R u107 Z507 107),Z3923,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u57 Z1229 57),(R u36 Z2016 36),Z2858⟩,⟨⟨(R u70 Z679 70),(R Z4009 u60 60),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1412 96),Z2337,Z3317⟩,⟨⟨Z898,Z4142,Z898,Z898⟩,Z1546,(R Z2486 u128 128),Z3521⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3818,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1097 70),Z1889,Z2781⟩,⟨⟨Z562,Z3941,Z562,Z562⟩,Z1272,(R u57 (R u42 Z2074 42) 57),Z2897⟩,⟨⟨(R u71 Z727 71),Z4030,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,(R Z2376 u106 106),Z3357⟩,⟨⟨Z935,Z4164,Z935,Z935⟩,(R u96 Z1570 96),(R Z2537 u114 114),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3586,(R u1 Z17 1),(R u1 Z17 1)⟩,Z947,Z1576,(R (R u50 (R Z2566 u34 34) 50) u58 58)⟩,⟨⟨Z315,Z3828,Z315,Z315⟩,Z1105,(R Z1901 u69 69),Z2793⟩,⟨⟨Z574,Z3946,Z574,Z574⟩,Z1283,(R (R (R u42 Z2140 42) u44 44) u58 58),(R Z2907 u128 128)⟩,⟨⟨Z739,Z4039,Z739,Z739⟩,(R Z1454 u61 61),Z2382,Z3378⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3653,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z986,(R (R u96 Z1639 96) u128 128),(R Z2645 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1150 71),(R u70 Z1949 70),Z2818⟩,⟨⟨Z618,Z3972,Z618,Z618⟩,(R Z1348 u59 59),Z2268,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u1 Z811 1),Z4061,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1487,(R u107 Z2420 107),Z3439⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3715,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1027 u5 5),(R (R (R Z1745 u100 100) u106 106) u114 114),(R Z2722 u61 61)⟩,⟨⟨(R Z469 u106 106),Z3904,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u96 Z1198 96),(R u71 Z1991 71),Z2844⟩,⟨⟨(R u6 Z653 6),Z3988,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1401 u32 32) u60 60),(R (R Z2325 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z858 50),(R Z4087 u60 60),(R u50 Z858 50),(R u50 Z858 50)⟩,Z1517,(R (R Z2461 u44 44) u64 64),Z3500⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3782,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1067 6),Z1860,Z2757⟩,⟨⟨Z521,Z3930,Z521,Z521⟩,(R u121 Z1249 121),Z2025,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z4014,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1418 96),Z2343,Z3323⟩,⟨⟨Z907,Z4153,Z907,Z907⟩,Z1553,(R u57 (R u50 Z2496 50) 57),Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3596,(R u65 Z23 65),(R u65 Z23 65)⟩,Z952,(R u96 Z1614 96),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1120 7),(R u6 Z1914 6),(R Z2802 u114 114)⟩,⟨⟨Z579,Z3950,Z579,Z579⟩,(R Z1294 u58 58),(R u107 Z2201 107),(R Z2911 u128 128)⟩,⟨⟨(R Z760 u32 32),Z4044,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1462,Z2396,Z3385⟩⟩,⟨⟨⟨Z88,Z3661,Z88,Z88⟩,Z998,(R u1 Z1659 1),Z2682⟩,⟨⟨(R Z417 u105 105),Z3880,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1156 71),Z1958,Z2824⟩,⟨⟨(R Z627 u69 69),Z3976,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,Z2283,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4069,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1499,(R u107 Z2425 107),Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3739,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,(R Z1772 u43 43),Z2730⟩,⟨⟨Z477,Z3908,Z477,Z477⟩,(R u96 Z1207 96),(R u71 Z1999 71),Z2849⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,Z2329,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z872,Z4134,Z872,Z872⟩,(R u96 Z1522 96),Z2472,Z3509⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3787,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),(R Z1875 u5 5),(R u50 Z2764 50)⟩,⟨⟨Z544,(R Z3934 u60 60),Z544,Z544⟩,(R u121 Z1257 121),Z2051,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4018,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,Z2357,Z3331⟩,⟨⟨Z921,Z4157,Z921,Z921⟩,(R u96 Z1562 96),(R u57 Z2503 57),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3610,(R u65 Z31 65),(R u65 Z31 65)⟩,Z965,(R u96 Z1624 96),Z2621⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1127 7),(R Z1926 u34 34),Z2807⟩,⟨⟨Z596,Z3962,Z596,Z596⟩,(R Z1319 u122 122),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u96 Z777 96),Z4048,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1471,Z2410,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1002,(R u65 Z1676 65),(R (R Z2697 u100 100) u114 114)⟩,⟨⟨Z433,Z3884,Z433,Z433⟩,Z1176,(R u7 Z1968 7),Z2835⟩,⟨⟨(R u6 Z638 6),Z3980,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1373 u123 123),(R Z2299 u61 61),Z3204⟩,⟨⟨(R u65 Z834 65),(R Z4074 u60 60),(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1508 96),Z2437,Z3470⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3759,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1043,(R u107 Z1789 107),(R Z2747 u125 125)⟩,⟨⟨Z501,Z3912,Z501,Z501⟩,(R u57 Z1223 57),(R u71 Z2004 71),Z2855⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1409,(R u42 Z2334 42),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R Z894 u114 114),Z4138,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1532,Z2483,Z3515⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3801,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1091 70),Z1883,Z2768⟩,⟨⟨(R Z552 u44 44),Z3938,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1263,(R Z2062 u100 100),Z2889⟩,⟨⟨(R u71 Z721 71),Z4027,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2365,Z3339⟩,⟨⟨Z929,Z4161,Z929,Z929⟩,(R u96 Z1566 96),(R u121 Z2529 121),Z3574⟩⟩⟩,⟨⟨⟨⟨Z35,Z3623,Z35,Z35⟩,(R Z976 u52 52),(R (R u96 Z1635 96) u128 128),Z2633⟩,⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1142 71),(R u70 Z1941 70),Z2813⟩,⟨⟨Z610,Z3968,Z610,Z610⟩,Z1327,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1479 u125 125),(R u107 Z2415 107),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3708,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1013,(R Z1687 u105 105),Z2706⟩,⟨⟨Z442,Z3898,Z442,Z442⟩,(R u96 Z1191 96),(R u7 Z1976 7),Z2839⟩,⟨⟨(R u6 Z647 6),Z3984,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,Z2306,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z847,Z4082,Z847,Z847⟩,Z1512,(R (R Z2456 u44 44) u64 64),Z3483⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3775,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R (R (R u36 Z1824 36) u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨(R u107 Z510 107),Z3924,(R u107 Z510 107),(R u107 Z510 107)⟩,(R u57 Z1232 57),(R u36 Z2017 36),Z2859⟩,⟨⟨Z686,(R Z4010 u60 60),Z686,Z686⟩,(R u96 Z1413 96),Z2339,Z3318⟩,⟨⟨Z900,Z4143,Z900,Z900⟩,Z1547,(R Z2487 u128 128),Z3522⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3823,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1099 70),Z1890,Z2782⟩,⟨⟨Z564,Z3942,Z564,Z564⟩,Z1275,(R u57 Z2081 57),Z2898⟩,⟨⟨(R u71 Z729 71),Z4031,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R Z2377 u106 106),Z3372⟩,⟨⟨Z937,(R Z4165 u60 60),Z937,Z937⟩,Z1571,(R u50 Z2548 50),Z3581⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3589,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z948,Z1578,(R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3829,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1113 7),(R Z1903 u69 69),Z2794⟩,⟨⟨Z576,Z3947,Z576,Z576⟩,(R Z1291 u58 58),(R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58),Z2908⟩,⟨⟨Z743,Z4040,Z743,Z743⟩,Z1456,Z2385,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3654,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z989,Z1640,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1152 71),(R u70 Z1950 70),Z2820⟩,⟨⟨Z619,(R Z3973 u60 60),Z619,Z619⟩,Z1353,(R (R Z2275 u100 100) u106 106),(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z814,Z4062,Z814,Z814⟩,Z1488,(R u107 Z2421 107),Z3441⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3733,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1028 u5 5),Z1746,(R Z2726 u61 61)⟩,⟨⟨(R Z472 u106 106),Z3905,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u96 Z1200 96),(R u71 Z1993 71),Z2845⟩,⟨⟨Z656,Z3997,Z656,Z656⟩,(R u96 Z1402 96),(R Z2326 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z860 50),Z4088,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1518 96),Z2462,Z3501⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3783,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u6 Z1071 6),Z1866,(R u50 Z2758 50)⟩,⟨⟨Z527,Z3931,Z527,Z527⟩,(R u121 Z1251 121),(R u36 Z2028 36),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),Z4015,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1419 96),Z2345,Z3325⟩,⟨⟨Z913,Z4154,Z913,Z913⟩,(R Z1555 u32 32),(R u57 (R u50 Z2497 50) 57),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3598,(R u65 Z25 65),(R u65 Z25 65)⟩,Z959,(R u96 Z1615 96),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1122 7),(R u6 Z1915 6),(R Z2804 u114 114)⟩,⟨⟨Z580,Z3951,Z580,Z580⟩,Z1312,(R u107 Z2203 107),(R u57 Z2926 57)⟩,⟨⟨(R Z763 u32 32),(R Z4045 u60 60),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1465,Z2398,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3665,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z999,(R Z1661 u34 34),Z2691⟩,⟨⟨Z421,Z3881,Z421,Z421⟩,Z1158,(R u7 Z1962 7),Z2829⟩,⟨⟨(R Z628 u69 69),Z3977,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1370 u123 123),Z2287,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4071,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1500,(R u107 Z2427 107),Z3454⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3754,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1037,(R u107 Z1783 107),Z2733⟩,⟨⟨Z480,Z3909,Z480,Z480⟩,Z1212,(R u71 Z2000 71),Z2850⟩,⟨⟨(R u70 Z668 70),Z4003,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1406 96),(R u42 Z2330 42),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z873,Z4135,Z873,Z873⟩,(R u96 Z1523 96),Z2476,Z3510⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3789,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1077 6),(R Z1876 u5 5),(R u50 Z2765 50)⟩,⟨⟨(R Z549 u44 44),Z3935,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u121 Z1258 121),(R Z2059 u100 100),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z714 71),Z4023,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2358,Z3333⟩,⟨⟨Z924,Z4158,Z924,Z924⟩,(R u96 Z1563 96),(R u57 Z2505 57),Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z973 u52 52),(R u96 Z1625 96),Z2623⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,(R u7 Z1129 7),(R u70 Z1935 70),Z2808⟩,⟨⟨Z599,Z3963,Z599,Z599⟩,(R Z1320 u122 122),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u121 Z2943 121)⟩,⟨⟨(R u96 Z781 96),Z4049,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1476 u125 125),Z2412,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3691,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1003,(R u65 Z1679 65),(R (R Z2699 u100 100) u114 114)⟩,⟨⟨(R u42 Z434 42),Z3885,(R u42 Z434 42),(R u42 Z434 42)⟩,(R Z1184 u32 32),(R u7 Z1971 7),Z2836⟩,⟨⟨(R u6 Z641 6),Z3981,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1374 u123 123),(R Z2300 u61 61),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z835 65),Z4075,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1509 96),Z2439,Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3760,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1045,(R Z1795 u100 100),(R Z2748 u125 125)⟩,⟨⟨(R u107 Z504 107),Z3921,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u57 Z1225 57),Z2005,Z2856⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1410,(R u42 Z2335 42),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z895 u114 114),Z4139,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1534,(R Z2484 u128 128),Z3517⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3803,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u70 Z1093 70),Z1884,(R u50 Z2770 50)⟩,⟨⟨(R Z553 u44 44),Z3939,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1269,(R u57 (R u42 Z2070 42) 57),Z2891⟩,⟨⟨(R u71 Z723 71),Z4028,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1439,Z2369,Z3341⟩,⟨⟨Z931,(R Z4162 u60 60),Z931,Z931⟩,(R u96 Z1567 96),(R u121 Z2531 121),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z977 u52 52),(R (R u96 Z1636 96) u128 128),(R Z2641 u123 123)⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,(R u71 Z1144 71),(R u70 Z1944 70),Z2814⟩,⟨⟨Z612,Z3969,Z612,Z612⟩,(R Z1344 u59 59),(R u107 Z2255 107),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z798 1),Z4058,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1480 u125 125),Z2416,Z3433⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3710,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1019,(R (R Z1742 u100 100) u114 114),Z2707⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,Z1193,(R u7 Z1977 7),Z2840⟩,⟨⟨(R u6 Z648 6),Z3985,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1383,Z2311,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u50 Z849 50),Z4084,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1513,(R (R Z2458 u44 44) u64 64),Z3486⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3776,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1057,(R (R (R u36 (R Z1825 u34 34) 36) u44 44) u52 52),Z2753⟩,⟨⟨(R u107 Z513 107),Z3927,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u57 Z1234 57),Z2019,Z2862⟩,⟨⟨(R u7 Z694 7),Z4011,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1414 96),(R u42 Z2340 42),Z3319⟩,⟨⟨Z902,(R Z4144 u60 60),Z902,Z902⟩,Z1549,Z2488,Z3524⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3824,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1100 70),Z1892,Z2783⟩,⟨⟨Z566,Z3943,Z566,Z566⟩,Z1277,(R u57 Z2083 57),Z2901⟩,⟨⟨(R u71 Z730 71),Z4032,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R Z2378 u106 106),Z3373⟩,⟨⟨Z939,(R Z4166 u60 60),Z939,Z939⟩,Z1572,(R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58),Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R u65 Z21 65),(R u65 Z21 65)⟩,Z950,Z1579,Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1116 7),Z1905,(R Z2800 u114 114)⟩,⟨⟨Z577,Z3948,Z577,Z577⟩,(R Z1292 u58 58),(R (R u42 (R Z2142 u34 34) 42) u58 58),(R Z2909 u128 128)⟩,⟨⟨Z746,Z4042,Z746,Z746⟩,Z1459,Z2390,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3656,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z990,(R u1 Z1653 1),Z2678⟩,⟨⟨(R u65 Z408 65),Z3878,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R u70 Z1951 70),Z2821⟩,⟨⟨Z622,(R Z3974 u60 60),Z622,Z622⟩,Z1360,Z2276,Z3158⟩,⟨⟨(R u65 Z821 65),Z4063,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1490,Z2422,Z3443⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3735,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1032,(R u36 Z1749 36),Z2727⟩,⟨⟨(R Z473 u106 106),Z3906,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1202,(R u71 Z1994 71),Z2846⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1403,(R (R Z2327 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u50 Z863 50),Z4089,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1519 96),Z2465,Z3505⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3784,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u6 Z1073 6),Z1869,(R u50 Z2759 50)⟩,⟨⟨Z528,Z3932,Z528,Z528⟩,(R u121 Z1252 121),Z2035,(R Z2882 u52 52)⟩,⟨⟨(R u7 Z703 7),Z4016,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1420 96),(R u42 Z2346 42),Z3327⟩,⟨⟨Z916,(R Z4155 u60 60),Z916,Z916⟩,(R Z1558 u32 32),(R u57 Z2499 57),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3599,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u96 Z1616 96),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3839,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1124 7),(R u6 Z1921 6),(R Z2805 u114 114)⟩,⟨⟨Z583,Z3952,Z583,Z583⟩,(R Z1317 u122 122),(R u107 Z2205 107),(R u57 Z2927 57)⟩,⟨⟨(R u96 Z771 96),Z4046,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1466,(R Z2404 u43 43),Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3670,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1000,(R u65 Z1670 65),(R (R Z2694 u100 100) u114 114)⟩,⟨⟨(R u42 Z425 42),Z3882,(R u42 Z425 42),(R u42 Z425 42)⟩,Z1163,(R u7 Z1965 7),Z2833⟩,⟨⟨Z633,Z3978,Z633,Z633⟩,(R Z1371 u123 123),Z2289,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4072,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1502 u32 32),Z2432,Z3458⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3756,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1039,Z1784,Z2736⟩,⟨⟨(R Z496 u43 43),Z3910,(R Z496 u43 43),(R Z496 u43 43)⟩,Z1216,(R u71 Z2002 71),Z2853⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1407 96),Z2332,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z876,Z4136,Z876,Z876⟩,Z1525,Z2479,Z3512⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3791,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1086 70),Z1880,(R u50 Z2766 50)⟩,⟨⟨(R Z550 u44 44),Z3936,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u121 Z1260 121),(R Z2060 u100 100),Z2886⟩,⟨⟨(R u71 Z717 71),Z4024,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,Z2359,Z3335⟩,⟨⟨Z926,(R Z4159 u60 60),Z926,Z926⟩,(R u96 Z1564 96),(R u121 Z2525 121),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3620,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z974 u52 52),(R u96 Z1627 96),Z2626⟩,⟨⟨(R u1 Z373 1),Z3861,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1938 70),Z2811⟩,⟨⟨(R Z602 u5 5),Z3964,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u96 Z784 96),Z4054,(R u96 Z784 96),(R u96 Z784 96)⟩,(R Z1477 u125 125),(R u107 Z2413 107),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3696,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1004,(R u65 Z1682 65),Z2700⟩,⟨⟨(R u42 Z437 42),Z3896,(R u42 Z437 42),(R u42 Z437 42)⟩,(R Z1187 u32 32),(R u7 Z1973 7),Z2837⟩,⟨⟨(R u6 Z642 6),Z3982,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R Z2301 u61 61),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u65 Z837 65),Z4076,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1510 96),Z2444,Z3477⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3762,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1048,(R (R (R u36 (R Z1820 u34 34) 36) u44 44) u52 52),(R Z2750 u125 125)⟩,⟨⟨Z506,Z3922,Z506,Z506⟩,(R u57 Z1226 57),Z2011,Z2857⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1411,(R u42 Z2336 42),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z896 u114 114),Z4141,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1545,(R Z2485 u128 128),Z3519⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3806,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1095 70),Z1886,(R u50 Z2771 50)⟩,⟨⟨Z554,Z3940,Z554,Z554⟩,Z1271,(R u57 (R u42 Z2072 42) 57),Z2892⟩,⟨⟨(R u71 Z726 71),(R Z4029 u60 60),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2371,Z3351⟩,⟨⟨Z933,Z4163,Z933,Z933⟩,(R u96 Z1569 96),(R u121 Z2532 121),Z3577⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z978,(R (R u96 Z1637 96) u128 128),(R Z2642 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1146 71),(R u70 Z1946 70),Z2815⟩,⟨⟨Z613,Z3970,Z613,Z613⟩,(R Z1345 u59 59),(R u107 Z2256 107),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z802 1),Z4059,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1481,Z2418,Z3434⟩⟩,⟨⟨⟨Z162,Z3712,Z162,Z162⟩,Z1022,(R (R (R Z1743 u100 100) u106 106) u114 114),Z2712⟩,⟨⟨Z453,Z3901,Z453,Z453⟩,(R u96 Z1194 96),(R u7 Z1978 7),Z2841⟩,⟨⟨(R u6 Z650 6),Z3986,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1389,Z2317,Z3211⟩,⟨⟨(R u50 Z854 50),Z4085,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1514,(R Z2459 u64 64),Z3488⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3778,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1060 6),Z1852,(R u50 Z2754 50)⟩,⟨⟨(R u107 Z516 107),Z3928,(R u107 Z516 107),(R u107 Z516 107)⟩,(R u57 Z1235 57),(R u36 Z2022 36),Z2863⟩,⟨⟨(R u7 Z695 7),Z4012,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1416,(R u42 Z2341 42),Z3320⟩,⟨⟨Z903,Z4145,Z903,Z903⟩,Z1550,(R u57 (R u50 Z2490 50) 57),Z3545⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3826,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1102 70),Z1895,Z2787⟩,⟨⟨Z568,Z3944,Z568,Z568⟩,Z1280,(R u42 Z2124 42),Z2904⟩,⟨⟨(R u71 Z732 71),Z4033,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1452 u61 61),(R Z2380 u106 106),Z3375⟩,⟨⟨Z942,Z4167,Z942,Z942⟩,Z1573,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3583⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
