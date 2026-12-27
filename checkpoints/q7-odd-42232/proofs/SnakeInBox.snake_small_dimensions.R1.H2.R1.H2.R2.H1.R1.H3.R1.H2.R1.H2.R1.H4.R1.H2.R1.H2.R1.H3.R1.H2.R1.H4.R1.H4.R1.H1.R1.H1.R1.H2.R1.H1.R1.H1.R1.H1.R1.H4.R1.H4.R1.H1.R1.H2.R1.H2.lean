import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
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
private def s2456873 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123157516910646) (lf 155653) (lf 155653)) (lf 252224121671548936) (lf 128106595147913) (lf 7584186416)) (node (lf 647199) (lf 1450033) (lf 101553901283135817486237712) (lf 3260685)) (node (lf 13745439023113) (lf 12416622761) (lf 6510321741) (lf 1105925)) (node (lf 53328528793625) (lf 12819243169) (lf 136904835915977) (lf 11274616849))) (node (node (node (lf 1597603) (lf 119860189937736) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 129206375243971) (lf 811091)) (node (lf 663569) (lf 3557187619) (lf 14832836821) (lf 3178785)) (node (lf 50031738724379) (lf 855787295844155546) (lf 69825498701855) (lf 12483338298)) (node (lf 3615787041520735256611) (lf 5570617411) (lf 486447590205374506) (lf 15436226662))) (node (node (node (lf 1122439) (lf 136354072559706) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 7315628109) (lf 884796)) (node (lf 10403111059) (lf 1499191) (lf 15101272265) (lf 3277117)) (node (lf 6241361947) (lf 103916399665309) (lf 1013430876934635680) (lf 16644087928)) (node (lf 99517413531813) (lf 954875284611965060) (lf 7584194605) (lf 126454038577176))) (node (node (node (lf 1286289) (lf 139654620758136) (lf 1286289) (lf 1286289)) (lf 8707709976289488486564) (lf 6375989323) (lf 17249018097)) (node (lf 1237015) (lf 66524279136309) (lf 52233044189211) (lf 3178833)) (node (lf 1302559) (lf 12819325087) (lf 7248560196) (lf 1736839)) (node (lf 100616656707747) (lf 8486430125394151096454) (lf 17114734767) (lf 139649252048936)))) (node (node (node (node (lf 286727) (lf 136351656640566) (lf 286727) (lf 286727)) (lf 101716168335525) (lf 8560262142083443769540) (lf 16175177937)) (node (lf 1695889) (lf 11216124826914795126800) (lf 132506252353743) (lf 3211535)) (node (lf 88520954929301) (lf 16711622825) (lf 123709890977997) (lf 1187845)) (node (lf 10805829789) (lf 17248526497) (lf 136905372803241) (lf 12214255633))) (node (node (node (lf 172037) (lf 139651399532616) (lf 172037) (lf 172037)) (lf 10994736881380318609451) (lf 129207314768067) (lf 2040021)) (node (lf 1712273) (lf 3959840787) (lf 14832803989) (lf 3227941)) (node (lf 10404369013426501156891) (lf 33539064504365) (lf 1843297) (lf 1736837)) (node (lf 93469629776035) (lf 13624713411) (lf 15772246187) (lf 16107315312))) (node (node (node (lf 40134926082057) (lf 131956428636256) (lf 40134926082057) (lf 40134926082057)) (lf 4094042157) (lf 15906480331) (lf 1040478)) (node (lf 29139004497941) (lf 279253966913945622) (lf 14564270233) (lf 3350935)) (node (lf 6241361941) (lf 1564735) (lf 9445746396616225063072) (lf 1187847)) (node (lf 810742502202318980) (lf 56630151012419) (lf 132507057873069) (lf 139648178307096))) (node (node (lf 1417349) (lf 4228243499) (lf 1712335) (lf 3162371)) (node (lf 10256632915856606773254) (lf 66524279119913) (lf 423388948615217178) (lf 3227987)) (node (lf 4228112411) (lf 17114325175) (lf 1892455) (lf 15435874311)) (node (lf 127005875314855) (lf 44535120453641) (lf 17114685647) (lf 14228553780)))) (node (node (node (node (lf 1204357) (lf 119859250413626) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 8560262142083443769480) (lf 16174948529)) (node (lf 1433759) (lf 16174686383) (lf 132506252353737) (lf 3326223)) (node (lf 88520954912905) (lf 34638710399019) (lf 123709890928845) (lf 10201636888)) (node (lf 10805813401) (lf 1153025970829394080) (lf 1117024664621465768) (lf 13422362641))) (node (node (node (lf 1220741) (lf 15705210986) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 1679437) (lf 2039929)) (node (lf 3422724115) (lf 33538661720085) (lf 1769622) (lf 3195179)) (node (lf 102815008776339) (lf 4094124061) (lf 53332555735073) (lf 15033475168)) (node (lf 29140078370853) (lf 4899512387) (lf 7584194667) (lf 17046839422))) (node (node (node (lf 7379382255801213173892) (lf 131956831289446) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 14832738501) (lf 17181958334)) (node (lf 99516071190675) (lf 104465954168998) (lf 119311307448473) (lf 3293509)) (node (lf 12684861595) (lf 69823216705583) (lf 811043) (lf 11275395112)) (node (lf 56628003282983) (lf 127007083520195) (lf 16175161575) (lf 109962437656616))) (node (node (lf 1679533) (lf 12819243183) (lf 1712209) (lf 3227907)) (node (lf 100615985504407) (lf 12416639157) (lf 14765744282) (lf 3277149)) (node (lf 10805829787) (lf 105015911309471) (lf 6912786470) (lf 16107044871)) (node (lf 127005875364007) (lf 40136872591368) (lf 1144046262452797646) (lf 128654940913716)))) (node (node (node (node (lf 1335431) (lf 131953878499386) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 12175256455500821782594) (lf 141303419347121)) (node (lf 1187857) (lf 16174686377) (lf 8855446076609906933904) (lf 3277079)) (node (lf 7969822186296669536392) (lf 279255615845777434) (lf 995415378645057692) (lf 12080685108)) (node (lf 1335331) (lf 4765294659) (lf 1925227) (lf 14630469649))) (node (node (node (lf 73735) (lf 123159932829786) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 6241787981) (lf 141303956185305)) (node (lf 5570256915) (lf 270245118056103956) (lf 15101272277) (lf 3211569)) (node (lf 837756402579759250) (lf 12685107381) (lf 53332488618016) (lf 15704563818)) (node (lf 88253503491431971867082756) (lf 117111478853827) (lf 925805) (lf 102264782405656))) (node (node (node (lf 630801) (lf 136355146301546) (lf 630801) (lf 630801)) (lf 12685025453) (lf 1695823) (lf 141304358904033)) (node (lf 117110136316053) (lf 104465886920854) (lf 136903761928345) (lf 3342663)) (node (lf 12684861589) (lf 11732412989545260630046) (lf 7181459523) (lf 12482723847)) (node (lf 88858040197222780681601030) (lf 13893165251) (lf 17114734823) (lf 126455112319016))) (node (node (lf 647185) (lf 1433771) (lf 62127843418185) (lf 3227913)) (node (lf 12282159251) (lf 12416639129) (lf 1810525) (lf 3252619)) (node (lf 12819095707) (lf 140200551833775) (lf 127558852591782) (lf 17046683655)) (node (lf 8486322024707295297670) (lf 128106595147973) (lf 1144046262184165550) (lf 102266795671606))))) (node (node (node (node (node (lf 286725) (lf 126456051843126) (lf 286725) (lf 286725)) (lf 252227970163589128) (lf 128107132035269) (lf 7583957040)) (node (lf 9961593105864873607174) (lf 62125695688745) (lf 101553901350691461298487312) (lf 3293453)) (node (lf 252219172996694036) (lf 12416622745) (lf 6510321693) (lf 1089543)) (node (lf 53328528777241) (lf 17248542881) (lf 136904835915945) (lf 11275477032))) (node (node (node (lf 873787397950718084) (lf 126457259802696) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 129207314784459) (lf 811059)) (node (lf 1187977) (lf 3557187603) (lf 14564368581) (lf 3211553)) (node (lf 50031738740763) (lf 103366643761306) (lf 69825364451407) (lf 13422362629)) (node (lf 11208532131) (lf 5570650179) (lf 15906726091) (lf 15704342545))) (node (node (node (lf 1237127) (lf 139652607492186) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 14027432139) (lf 753724)) (node (lf 84672462880915) (lf 34638441930791) (lf 16711950553) (lf 3162431)) (node (lf 4093911069) (lf 12685058221) (lf 1153045214430691488) (lf 17046683653)) (node (lf 774711505958748292) (lf 1630279) (lf 893005) (lf 128653061865496))) (node (node (lf 1417361) (lf 1433647) (lf 6375989319) (lf 17249018081)) (node (lf 30238247673875) (lf 66524279136297) (lf 51133398278219) (lf 3211601)) (node (lf 4228128799) (lf 17114325179) (lf 7248560164) (lf 14630838362)) (node (lf 127004935774371) (lf 1646665) (lf 17114685671) (lf 100067638165556)))) (node (node (node (node (lf 286739) (lf 139650191573046) (lf 286739) (lf 286739)) (lf 101716705222823) (lf 7969930299079227113608) (lf 17248952553)) (node (lf 1302663) (lf 11879702701) (lf 123709085556937) (lf 3244303)) (node (lf 84122774184073) (lf 16711622809) (lf 123709890977949) (lf 1089553)) (node (lf 10805829785) (lf 855787295642878112) (lf 132506789159081) (lf 12215001142))) (node (node (node (lf 303109) (lf 14631469146) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 981897982156300482) (lf 2039989)) (node (lf 1204243) (lf 1482805) (lf 990910679573102740) (lf 3211559)) (node (lf 120407194837147) (lf 33539064504349) (lf 53332690051153) (lf 14630469637)) (node (lf 1351717) (lf 13624729795) (lf 129758144315562) (lf 16643981329))) (node (node (node (lf 79791760605864921497911300) (lf 136354475212896) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4094009381) (lf 14027432133) (lf 1040446)) (node (lf 10182728842672787832836) (lf 252231819058266134) (lf 16711884953) (lf 3178821)) (node (lf 6241624093) (lf 34638576148527) (lf 843875) (lf 1105937)) (node (lf 1368103) (lf 12027628456416746422278) (lf 131957302051020) (lf 98967321215016))) (node (node (lf 1679493) (lf 4228243495) (lf 13893198023) (lf 3187075)) (node (lf 87421443301523) (lf 66524279119897) (lf 423388398255423514) (lf 3277139)) (node (lf 4228112407) (lf 17114325167) (lf 6913015878) (lf 15436144742)) (node (lf 100617059360931) (lf 44535120437257) (lf 17114685615) (lf 119858847760436)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 8560262142083443753096) (lf 141303419347177)) (node (lf 1695903) (lf 11879686313) (lf 8265082710607389065360) (lf 3227925)) (node (lf 6789122479188201341064) (lf 279256166205636650) (lf 123709890928797) (lf 11274616837)) (node (lf 15100813469) (lf 1153025970560958624) (lf 1080992019110232232) (lf 13422960712))) (node (node (node (lf 1351813) (lf 16107864176) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 5167996997) (lf 17249018089)) (node (lf 5570207763) (lf 270246767524986916) (lf 14497136790) (lf 3244331)) (node (lf 120407194820755) (lf 4094074925) (lf 53332622934096) (lf 15435874309)) (node (lf 3020234789) (lf 5167980613) (lf 893035) (lf 92369177608216))) (node (node (node (lf 7379454313395251101828) (lf 136354877866086) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 15906480325) (lf 141304358969585)) (node (lf 117108257235091) (lf 104465954168982) (lf 136904298930377) (lf 3342661)) (node (lf 14832345243) (lf 69823216705567) (lf 7181492323) (lf 12080021511)) (node (lf 56628540153895) (lf 13893181639) (lf 17114734827) (lf 14228455464))) (node (node (lf 918828892453732484) (lf 1450159) (lf 53331750412361) (lf 3252619)) (node (lf 10671562903) (lf 101717107974313) (lf 120960977551514) (lf 3277151)) (node (lf 10805829783) (lf 140200551866551) (lf 15638257863) (lf 16107233392)) (node (lf 6715398561535624495238) (lf 43985364631560) (lf 1144046262452797614) (lf 131953475846196)))) (node (node (node (node (lf 1597575) (lf 136351925076026) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 12175328513094859710530) (lf 141303419314385)) (node (lf 139273) (lf 8855234388183685070992) (lf 6107586627) (lf 3162395)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 1008927826794610844) (lf 12214255621)) (node (lf 2617548835) (lf 5033730115) (lf 59380809351242) (lf 15033171985))) (node (node (node (lf 188423) (lf 126458467762266) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 7315529805) (lf 1153058409375531192)) (node (lf 3025491222364862709779) (lf 270246767524872212) (lf 14564368585) (lf 3309873)) (node (lf 981871590655615122) (lf 12685107373) (lf 123709622460577) (lf 16107044869)) (node (lf 95119098552483) (lf 117111747322053) (lf 7584194637) (lf 14228324376))) (node (node (node (lf 237573) (lf 139653681234026) (lf 237573) (lf 237573)) (lf 12684992677) (lf 5436465227) (lf 17249067249)) (node (lf 6641530511650192507012) (lf 1515577) (lf 9150593986187708924056) (lf 3162443)) (node (lf 14832345237) (lf 11732696719070832476190) (lf 7181459491) (lf 12483354682)) (node (lf 88859811084653856798556166) (lf 127007486173379) (lf 16175128783) (lf 128654135607336))) (node (node (lf 253959) (lf 12819226791) (lf 62128917192781) (lf 3178765)) (node (lf 12282224791) (lf 16711622839) (lf 6510321755) (lf 3187075)) (node (lf 12819095703) (lf 140200551833759) (lf 136905372803303) (lf 17046757502)) (node (lf 1384489) (lf 128107132035271) (lf 1144042963649282222) (lf 109963377180726))))) (node (node (node (node (node (lf 548869) (lf 128655075131446) (lf 548869) (lf 548869)) (lf 252227970163572744) (lf 128107668906181) (lf 62129655382064)) (node (lf 1302673) (lf 62125695672361) (lf 114912858317001) (lf 3326221)) (node (lf 252219172996694024) (lf 16711622837) (lf 12839366271999406604316) (lf 1106053)) (node (lf 10625473221738958618640) (lf 17248526521) (lf 128108608430249) (lf 12080021521))) (node (node (node (lf 1089541) (lf 128656283091016) (lf 1089541) (lf 1089541)) (lf 10994520702001000833058) (lf 120410416439491) (lf 679987)) (node (lf 1319057) (lf 3959873587) (lf 14832804037) (lf 3277089)) (node (lf 50031738707987) (lf 104466155389082) (lf 69825364451359) (lf 13422862408)) (node (lf 11476967587) (lf 3615931174303144902723) (lf 15906726059) (lf 15704662122))) (node (node (node (lf 1368199) (lf 126458870415456) (lf 1368199) (lf 1368199)) (lf 7315234859) (lf 13758980293) (lf 7248511036)) (node (lf 1220629) (lf 34638307680295) (lf 15101272217) (lf 3277119)) (node (lf 6241394717) (lf 12685058205) (lf 1153045214430625952) (lf 17046741118)) (node (lf 810740302977712260) (lf 56629748359235) (lf 892973) (lf 131951596797976))) (node (node (lf 1679505) (lf 3288719399) (lf 14027448523) (lf 17248952545)) (node (lf 30238650343447) (lf 66524279136281) (lf 51133398278171) (lf 3342673)) (node (lf 6375612447) (lf 12819292335) (lf 6577225764) (lf 15033171975)) (node (lf 100617059377319) (lf 44535120453701) (lf 15772475599) (lf 102266661453876)))) (node (node (node (node (lf 548899) (lf 109963645616186) (lf 548899) (lf 548899)) (lf 128105521160359) (lf 8560226109437932765320) (lf 16175145169)) (node (lf 1433735) (lf 11879702697) (lf 132505178579145) (lf 3260687)) (node (lf 88520954929289) (lf 136901614182553) (lf 121510733455565) (lf 1187973)) (node (lf 123705863954585) (lf 1153025970829459632) (lf 136904835670185) (lf 12482723857))) (node (node (node (lf 565253) (lf 15034122336) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 1053955576194228418) (lf 1745077)) (node (lf 1543675923) (lf 33538661834789) (lf 14564253847) (lf 3309863)) (node (lf 120407060603027) (lf 4094124085) (lf 53332690051105) (lf 14630821978)) (node (lf 29139809902627) (lf 111063963566275) (lf 1941613) (lf 16644186232))) (node (node (node (lf 110512261243017) (lf 139653010145376) (lf 110512261243017) (lf 110512261243017)) (lf 7315234853) (lf 14832771277) (lf 8523595838)) (node (lf 10182836931262867980292) (lf 279253966913847318) (lf 123709622493385) (lf 3195205)) (node (lf 10805813403) (lf 34638576148511) (lf 876643) (lf 10200743943)) (node (lf 56627600613411) (lf 12027736546106338197510) (lf 131957302050988) (lf 100066832859176))) (node (node (lf 1417373) (lf 11879702699) (lf 1695947) (lf 3195139)) (node (lf 100615582834835) (lf 66524279021593) (lf 121510733373595) (lf 3342675)) (node (lf 6375596055) (lf 17114325151) (lf 6913015846) (lf 15704342535)) (node (lf 127005338427555) (lf 43985364631620) (lf 17114652879) (lf 123157382692916)))) (node (node (node (node (lf 1597573) (lf 126456320278586) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 1663051) (lf 132507057856721)) (node (lf 1695919) (lf 132503030833321) (lf 8855378520966094717072) (lf 3277077)) (node (lf 7969714099905612644488) (lf 279256166205636634) (lf 8265136760400524181660) (lf 11275378728)) (node (lf 15100813465) (lf 1153024871049330848) (lf 1117020816129196200) (lf 1736721))) (node (node (node (lf 1613957) (lf 16644735096) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 6241755211) (lf 16712016089)) (node (lf 1812127763) (lf 270246767524986900) (lf 14497136790) (lf 3309867)) (node (lf 120409073901723) (lf 4094074909) (lf 53332622934048) (lf 15436128358)) (node (lf 3557105701) (lf 11953832472922519257092) (lf 7315742765) (lf 98966247473176))) (node (node (node (lf 237585) (lf 139653412798566) (lf 237585) (lf 237585)) (lf 12684992683) (lf 15906611405) (lf 141304358969569)) (node (lf 99516339658901) (lf 101167352037526) (lf 123709622395033) (lf 3162439)) (node (lf 12684894365) (lf 69823216672815) (lf 6913024067) (lf 12080701492)) (node (lf 56628540137507) (lf 127007486189767) (lf 16175161551) (lf 119858042454056))) (node (node (lf 253969) (lf 11745452199) (lf 62127843434569) (lf 3326211)) (node (lf 12282175639) (lf 101717107974297) (lf 120960977551514) (lf 3318163)) (node (lf 12819112095) (lf 140200551866543) (lf 15638257831) (lf 16643981319)) (node (lf 8486285992611741450374) (lf 43985364615176) (lf 1080992568866095278) (lf 136351522422836)))) (node (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 120410416455883) (lf 141303419314353)) (node (lf 270353) (lf 3691421747) (lf 6107586579) (lf 3195163)) (node (lf 7969822190145161560200) (lf 104466222637226) (lf 69825498701915) (lf 12214902838)) (node (lf 2885984291) (lf 5570601027) (lf 59380809351210) (lf 15033573472))) (node (node (node (lf 319495) (lf 128657491050586) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 6241755205) (lf 7315628093)) (node (lf 10134659219) (lf 12148056213) (lf 16711885013) (lf 3277113)) (node (lf 1286173) (lf 12685107357) (lf 141302345441441) (lf 16107217008)) (node (lf 99517145063587) (lf 918844288368394372) (lf 7584194605) (lf 119856968712216))) (node (node (node (lf 630829) (lf 136355548954736) (lf 630829) (lf 630829)) (lf 15906218149) (lf 5436465223) (lf 17249067233)) (node (lf 7822230220957683957892) (lf 31339772813353) (lf 1794139) (lf 3293515)) (node (lf 14832607389) (lf 12819325111) (lf 7315677221) (lf 13422362631)) (node (lf 88859811120685952352403462) (lf 15503777987) (lf 16175128751) (lf 131952670539816))) (node (node (lf 647175) (lf 1433767) (lf 62128917192777) (lf 3195149)) (node (lf 6715326495144419672198) (lf 101717107875993) (lf 6241869901) (lf 3219847)) (node (lf 855771900802187414) (lf 9371806279240076607646) (lf 132506789404873) (lf 10200743953)) (node (lf 26940786663461) (lf 128107668906183) (lf 1974385) (lf 14228570166))))) (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 128107132035209) (lf 17248952557)) (node (lf 1433745) (lf 11215841098488869093392) (lf 123709085573321) (lf 3162383)) (node (lf 252219172996677640) (lf 12416524441) (lf 123709890978005) (lf 139269)) (node (lf 10625756950164884652048) (lf 17248526513) (lf 136905372803273) (lf 12080783412))) (node (node (node (lf 73733) (lf 136352864600136) (lf 73733) (lf 73733)) (lf 10994736874783114616866) (lf 129207314800843) (lf 6577340466)) (node (lf 1450129) (lf 3691405347) (lf 121510330671253) (lf 3195173)) (node (lf 10404368998033204142098) (lf 1548349) (lf 12913153249393756454942) (lf 1736709)) (node (lf 11476983971) (lf 13356277955) (lf 130307900137643) (lf 16107044881))) (node (node (node (lf 1630343) (lf 128657893703776) (lf 1630343) (lf 1630343)) (lf 3288703013) (lf 14832738507) (lf 2089087)) (node (lf 29138736029715) (lf 279253966913945638) (lf 16711885001) (lf 3309887)) (node (lf 4093878293) (lf 851282596235411612) (lf 1153045214162190496) (lf 139271)) (node (lf 810742502000967812) (lf 56630151028807) (lf 132507057873101) (lf 136349643374616))) (node (node (lf 1286277) (lf 4228259887) (lf 14027448519) (lf 1157564758855909600)) (node (lf 30238650327059) (lf 31339638497305) (lf 423388948615282714) (lf 3162451)) (node (lf 2080595991) (lf 12819292319) (lf 7248314404) (lf 15033491552)) (node (lf 127005338443943) (lf 40136939708425) (lf 15772475567) (lf 109963242962996)))) (node (node (node (node (lf 9518817198302440767492) (lf 14228602938) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121808009) (lf 8560262138234951729288) (lf 16175145137)) (node (lf 1695879) (lf 132503030849705) (lf 132506252353741) (lf 3293455)) (node (lf 119307817394327) (lf 1531963) (lf 121510733455517) (lf 10200743941)) (node (lf 15100813471) (lf 1153025970829459616) (lf 1117024664621465800) (lf 12483436602))) (node (node (node (lf 1122437) (lf 15436775526) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 1053962173398221003) (lf 16644735156)) (node (lf 1812111379) (lf 33538930286629) (lf 1769670) (lf 3162411)) (node (lf 120409073885339) (lf 4094124077) (lf 53332689952801) (lf 15033171973)) (node (lf 3557072931) (lf 1613893) (lf 7584194667) (lf 17046683665))) (node (node (node (lf 6198790635083801870468) (lf 128658296356966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315365933) (lf 15906513101) (lf 17249067199)) (node (lf 86321931657363) (lf 105015642742935) (lf 123709622493337) (lf 3227973)) (node (lf 10537361557) (lf 69823216705591) (lf 811075) (lf 11274616839)) (node (lf 30239724216359) (lf 13490512067) (lf 131957301805228) (lf 102265856147496))) (node (node (lf 1679517) (lf 11879702695) (lf 1695943) (lf 3219847)) (node (lf 10268893331) (lf 11511308765289750265880) (lf 14765744330) (lf 3195229)) (node (lf 6375858207) (lf 105015911309487) (lf 56631426072614) (lf 15704580202)) (node (lf 127005875298467) (lf 360328107062231048) (lf 17114652847) (lf 126455917625396)))) (node (node (node (node (lf 1204359) (lf 128655343566906) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 50033081278531) (lf 141303419347153)) (node (lf 927837191354318982) (lf 16174686381) (lf 8855446076609906966672) (lf 3162391)) (node (lf 7969822190145161576596) (lf 270248416591036442) (lf 1008927827197264028) (lf 12080021509)) (node (lf 8264866511433774596240) (lf 1597507) (lf 1117024664621220008) (lf 1736849))) (node (node (node (lf 1105927) (lf 17047388286) (lf 1105927) (lf 1105927)) (lf 129204361715875) (lf 5436448837) (lf 16712016057)) (node (lf 5570224147) (lf 252230719546621972) (lf 1622166) (lf 3178801)) (node (lf 120409073868947) (lf 11658617006051033448476) (lf 53332622835744) (lf 15704342533)) (node (lf 3557138469) (lf 112713432342723) (lf 7315742797) (lf 100065759117336))) (node (node (node (lf 368657) (lf 131957099724906) (lf 368657) (lf 368657)) (lf 15906218155) (lf 8707854109071898132676) (lf 17249067257)) (node (lf 117108525703317) (lf 855785096552431766) (lf 136904298930329) (lf 3227975)) (node (lf 14832378013) (lf 69823216672799) (lf 6913024035) (lf 12214255623)) (node (lf 56628540203047) (lf 15503794375) (lf 16175161519) (lf 123156577386536))) (node (node (lf 385041) (lf 12819226795) (lf 62128917192783) (lf 3350935)) (node (lf 10671546515) (lf 12416639145) (lf 14698496154) (lf 3285391)) (node (lf 10671579287) (lf 140200551866527) (lf 15503777959) (lf 16644104312)) (node (lf 8486322024707362447494) (lf 114912455614661) (lf 1144046262452601006) (lf 139650057355316)))) (node (node (node (node (lf 1597587) (lf 14228717640) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 120410282221763) (lf 9445818463007429755056)) (node (lf 401425) (lf 3959857203) (lf 1522266157645053970) (lf 3277083)) (node (lf 1269787) (lf 104466222637210) (lf 69825498701903) (lf 12482723845)) (node (lf 2886000675) (lf 5033746499) (lf 59380809154602) (lf 15435874321))) (node (node (node (lf 581639) (lf 131956025983066) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 7315497029) (lf 884828)) (node (lf 10403094675) (lf 846777897163456660) (lf 14564368537) (lf 3195197)) (node (lf 4093878299) (lf 103916399665325) (lf 1153045214430691536) (lf 16643981317)) (node (lf 99517413499043) (lf 954875284410613892) (lf 7584194637) (lf 123155503644696))) (node (node (node (lf 9887797121271134814212) (lf 139654083887216) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 6376005711) (lf 141303956250849)) (node (lf 7822230220957885309060) (lf 31339772813337) (lf 52233044189259) (lf 3342667)) (node (lf 8117414157133615939732) (lf 12819325103) (lf 6644342821) (lf 1736711)) (node (lf 96218610196643) (lf 15503843527) (lf 17114734799) (lf 136350717116456))) (node (node (lf 385055) (lf 1564847) (lf 101553310987325458780586000) (lf 3244301)) (node (lf 1253401) (lf 136901614297257) (lf 6241869853) (lf 57349)) (node (lf 1318945) (lf 17248542909) (lf 132506789404841) (lf 10201735192)) (node (lf 252227970163589156) (lf 119310502125705) (lf 7584186448) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc431c6890105 0x19b437e868890cb 0x12ba336c00f0106 0xd3c325486787ae) (w 0x21ae19c831e90d3 0x1b82436c42709dd 0x19ea437c6870df6 0x3c02f86690df6)) (q (w 0x21ce21485aa90e3 0x19f2334c669001d 0x21d602f866f8cde 0x4dc27848778d12) (w 0x21ee1d783ac90f3 0x1094039822b012d 0x21f60978135083e 0x8d4039841d012d))) (q (q (w 0x4d443e8023045e 0x25a43ec12f026e 0x16cc2cd487f84fe 0x176c04b48818a9a) (w 0x78c2c185789107 0x15342d7859c910b 0x17bc2378096910f 0x21fe237887e9113)) (q (w 0x222e36d86fb0d95 0x17a446c4bd0961 0x158a447c5bf0b82 0xcb415948918a96) (w 0x11741fa4893853e 0x2256016802707e2 0x197444bc4c10a8d 0x226e25d84b29133)))) (q (q (q (w 0x15e244ec5530c4d 0xf341f8489f87ae 0x20c34586730dae 0xb401380050dfe) (w 0xf5c44d40058e0e 0xac01482b6879b 0x1592450c29f0ce7 0xb401588a38a96)) (q (w 0x229e1e3856a914b 0x87a454c4fb0c85 0x13c2455c3090532 0xfc439148ad8a0e) (w 0x22c621484f6915f 0xe52459c577096d 0x226c39148b58532 0xac01382009137))) (q (q (w 0x22e625c84b0916f 0x21aa45dc2f105a5 0x7a416a48bd86c6 0x23063148726917f) (w 0xe4a461c42709ed 0x16e444848c58532 0x1a7637e869c918f 0x12d234dc6fb0d35)) (q (w 0x147c32448c987ae 0x233613d80969197 0x233e0148027020d 0xb4a1f7c3ef0e45) (w 0x152c2b648d186ba 0x23562a5856e91a7 0x1cca46bc54b0ad5 0x11f41fa48d9914a))))) (q (q (q (q (w 0x237614e82b691b7 0xf8246fc5b90c7d 0xa7433948e1874e 0x2396196831491c7) (w 0x19de04186770d21 0x12dc25d83c307dd 0x9c29787270962 0xa641c543ef805a)) (q (w 0xf5c457452f8602 0x1a4601680270786 0x22be016802711b5 0x1c9a46dc4bb0961) (w 0x22d2473c72f1172 0x1a4444d48b58602 0x73c0024691915e 0x87a002c895116e))) (q (q (w 0xc0414c857f1166 0x1c8c00280510e26 0x1ccc348873b079a 0x22943848701004a) (w 0x239c17280ff0e4e 0x230439f871701ca 0x117c324400581c2 0x1a5c37d86a08d23)) (q (w 0x5b41f780e9030e 0x437f864d020e 0x16c3838029004e 0x22ec1b487430692) (w 0x1438d80e10e2e 0x1c4c0f488d88003 0xbc416a800105da 0x1438d80e10e2e)))) (q (q (q (w 0x238a000c8c10e7e 0x16460873f05d6 0xb6438981cb116d 0x1c7c468835d05ee) (w 0x1438d82eb1142 0x384460873f0002 0x162dc86408003 0x1b1202dc6fd0d7d)) (q (w 0x20c1ac868d0dee 0x1a5e2d9873687df 0x12d235fc1950235 0x9c1f846c587a6) (w 0x12cc39183c3005a 0x1c1e0ef821c8dff 0x132425983d711b1 0x1c8e000870f01c2))) (q (q (w 0x1bfe39180e10dfd 0x1c3c37f84bf0e4d 0x177444140018002 0x1c3e26a85468dff) (w 0x194235fc3070d7d 0x5ec1c8472386d2 0x124083488382e6 0xefa44dc2e7112b)) (q (w 0x17740f948a188a2 0x7ce01083dd0af2 0x17742ed80fb012d 0x7ce1ee81f3096e) (w 0x22be328836d10fd 0x87a45bc2f705a1 0xefa460c2f703d2 0x1b6a471c3a9088a)))))) (q (q (q (q (q (w 0x16c431f46db8df6 0x1e2c1b4839291cf 0x23ae2d9863e91d3 0x23b61a483270721) (w 0x19f2334c66b0cd1 0x12e43cb466b90ca 0x23be47587a490cb 0x1ec2478c3630721)) (q (w 0x23ce1a483630c96 0x88e18e82230b39 0xc9c196878f11e6 0x1e1c2a685b30c82) (w 0x23ce3d287970c5a 0x15b247ac67b00bd 0x38425b48f78396 0x29417088e891f3))) (q (q (w 0xa7416448fb814e 0x23fe193838a91fb 0x158243bc8770105 0x1902480c54d0b5e) (w 0x74c2b749038b66 0x241e2d98644920b 0x85a484c3b30ac1 0x242e05380a303d2)) (q (w 0x17fa486c47d0c09 0x10b427b490f88fa 0x244e2a685629223 0xada48ac1ef0af1) (w 0xf0c2054917836a 0x246e19386429233 0x29416d82e511d1 0x3d408d48e9814e)))) (q (q (q (w 0xb6c175877f123b 0x46a48fc0a50146 0x15b2490c0f505f2 0x6d4448492383a6) (w 0x249e24e8626924b 0x1642494c5530ad5 0xd743c7492b87ae 0x24be1968642925b)) (q (w 0x472498c4f911bd 0x1e1c3bf84bf01b2 0x28c16d82e105ca 0xd2447f4933814a) (w 0x24162a5890491ff 0x8fa49ac5ad0c7d 0x174c3d24937834e 0x24ee27c86429273))) (q (q (w 0x244249ec5b90ac1 0x193249fc01f026e 0x128428a4941869e 0x20a28ac06100ca) (w 0x16bc48949438d16 0x14564328514928b 0x2196499891f0f15 0x1e9248fc0490401)) (q (w 0x1ea2499c5b30ba2 0x151c4a3c6651262 0x19428b80a9014a 0x189a28ac51500c2) (w 0xf0c25745178a96 0x252e060831e9293 0xd24325494d81fa 0x2546183838a929f))))) (q (q (q (q (w 0x12da4a9c1cb116d 0x255600f83dd01fa 0x17fa476c8ed0c95 0x30448849578b72) (w 0x174c4774911803e 0x23be49887a909f2 0x14d24acc3c311f1 0x24cc31f495b8286)) (q (w 0x24c649887a909f2 0x13e44aec8ed0c85 0x23bc3d880a7014a 0x24ce49987a891df) (w 0x152c4afc3c30ad5 0x1e842508961895e 0x1944a3851b1262 0x219a032c8ef00c2))) (q (q (w 0x195c32848ef8976 0x251e2a5893c9263 0x10b24b1c29f0565 0x1bec34349658752) (w 0x152c2a6884e92cf 0xa7c14e87f892d3 0x233602288cc92d7 0x25b61b380f105a5)) (q (w 0x25be23e85b10bfd 0xdfe1c2837f05a1 0x256e281895b0c85 0xc524b8c1ef05b1) (w 0x22da4b9c2a5069e 0x7a4168497583d2 0x159c2a783b492ef 0x7f42b149798ac6)))) (q (q (q (w 0x20c42dc854d0c02 0x7f60e9882f0bc6 0xf2c35b86fb0da9 0xe6422e8247050e) (w 0x15842b585ff0c02 0x20bc2a585b90ac6 0x1d7c0fe87d30b0a 0x196c419881f0f2a)) (q (w 0x172c03885cc83fb 0x172e2dc8832848f 0x20bc2e6c1cb11a5 0x1ade17b82d103d2) (w 0x1236ac58d0c75 0xc9c320497b864e 0x63c09a817c92fb 0x5c40a6819692ff))) (q (q (w 0x260e26389609303 0x8624c2c4fb11bd 0xa0413281cb03fa 0x158c0d586010ada) (w 0xf8c32d88330b72 0x194435b87fd0a96 0x261e264896083fb 0x199c4c4c4c1095d)) (q (w 0x262e2fe88d70786 0xe260b983891299 0xb1415981ab0431 0x15b432587e90396) (w 0x1ff41c583270672 0xb162c582990d6e 0xb944c588330712 0x152c3b089870f76))))))) (q (q (q (q (q (q (w 0x260c41a81fd106e 0xe324a6c6b70ffa 0x18043208281064e 0x124430f498b8b72) (w 0xcf432081970b5a 0xb141c68173064e 0x262c41982990b16 0x25344c387bb05ca)) (q (w 0x260c41a81fd106e 0x1adc3fe87970a96 0xb160d582b283fb 0x253618f89810715) (w 0x260e32e879712fa 0x19224c3c23b0639 0xf0c25b498d8a3a 0x21bc041498f91ae))) (q (q (w 0x7f60fe898e90df 0xc7a4c7c4c70c75 0x16b430f49919302 0xcec039848d0c82) (w 0x21ba4c9c327067a 0x1a4423f816f06aa 0x199c29486490c96 0x21be41b87950ebe)) (q (w 0xf5c4cac4c9095d 0x26664be838a932f 0x265c4c1499b8712 0x20bc32d88330b72) (w 0x16e44cd498383fa 0x240c418499b8ec2 0x17444cfc327133b 0x20cc1c4838b1343)))) (q (q (q (w 0x20bc4cb86b71336 0x12ca4cdc76103fa 0x130425a49a3898e 0x20c24d2c5fd0cce) (w 0x26844a649a78ba2 0x268c4d288330cca 0x1e5c4c189971336 0x25360fe882f07ae)) (q (w 0x252c07e8177063d 0x1adc3b089951297 0xe1c0fe882f07ae 0x20bc1eb84b7129a) (w 0x26240cb438783fa 0xe4c4cb833d02e6 0x20ca0b9c3d7071a 0x20bc0b982991316))) (q (q (w 0x12dc1c3879703fa 0x5ce0fe882f07ae 0x18fa0fec8f90595 0x69c18e438789f6) (w 0x25360d281c691f3 0xb12366c6fd0d99 0xb161c68221064e 0x12da4c1c2390639)) (q (w 0x1d8446b83c31296 0x5cc35b8385060e 0xb1a1c2c585105e 0xa1c4a5c26704ca) (w 0x17c33e86fd0d72 0x17fc19a833308f6 0x20b42dc86410c02 0x7ec3ca87270cba))))) (q (q (q (q (w 0x1ff418087e9053a 0x21ba4cdc2db0d6e 0x16e42ff88df0872 0x79c2bc486f8bfa) (w 0x7f40e585789343 0x21ba0fec82f07ae 0x1adc3fe83e31336 0x1b3a437c1730612)) (q (w 0xed433f86cf8df2 0x14041ce899b80be 0x189c1d083ca9347 0x1b5c0fe854b0ad6) (w 0x147c041868b0df2 0x192c324835506ae 0x196c3328837105a 0x1e543af886f1066))) (q (q (w 0xc043f4829d07c6 0x5cc16d86b70ffa 0x19bc35c41fd870a 0x12d21c2c28700be) (w 0x15c2337c0e10786 0x1b422b8c2cb12b2 0x10dc35d83b50dea 0x10de30085ff050e)) (q (w 0x10da345c9910721 0x19042b083330732 0x1c9c2a588d70b72 0xa742b881d70f2a) (w 0x5cc16d83010fd2 0x7ec35b87fd07c6 0x1e5c3948992886f 0x1a2e3cb868a8ae3)))) (q (q (q (w 0x15c434584c112c1 0x1b5e1d0856a8da3 0x20cc14c858b0da1 0x5cc18381fd086e) (w 0x82e1058578886f 0xf5c10589890d15 0x25ec21b882f0b0a 0x82e0b9830703fa)) (q (w 0xe44345818f0dfd 0xa643b087970ae2 0x20bc2c2820b1066 0x5cc18381fd086e) (w 0x7f623e895682e7 0x198c419820b905a 0x10de0b9881f0cc2 0x7f441684c312c1))) (q (q (w 0x5cc40f8583105e 0x130c487882c8ae3 0x207c2dc85710c76 0x15c6184843702e6) (w 0x144192894d0441 0x132c315833b1302 0x18ec1c683930986 0x15c441985890532)) (q (w 0x1d843cb8729086e 0x187a21bc30902e6 0x13ec415453b8a76 0x5cc105881e8ae3) (w 0xe24258420b8cba 0x25ec1c5853d032a 0x17f433386b70ec2 0x1802105c4370416)))))) (q (q (q (q (q (w 0x82c1c4c2810b72 0x17c37a86828417 0x192c16188d28a7b 0x1a0e0a482b48587) (w 0x21da345c3350c86 0xc0431746d186aa 0x32419a82b48dff 0x10dc37f820a90df)) (q (w 0x19ae335888e8417 0x21ac18e887d09dd 0x18fc27c84fb1056 0x20b43b087970e52) (w 0x1484326487d8672 0x17a4a6c357111f 0x18fc19a83330a02 0xcd432149598c82))) (q (q (w 0x17a4c8c50312c3 0x20c24c9c5c30b8a 0x21f42d980970baa 0x21ac18e827902e2) (w 0x1d843cb83390a5e 0x17c12682b290fb 0x14e24d2c5010c7a 0xc9c21d838b02fe)) (q (w 0x2694321833300be 0xa74170899112b2 0x1bf433e887d0fd2 0xd5428f80830d12) (w 0x1c9c3af864b0c92 0x20b44a682990f2a 0x20cc32d88370cca 0x1ff421b88350416)))) (q (q (q (w 0x147c041487d8d6e 0x1a1c325864906aa 0x256433d86878df6 0x25343ca87270ebe) (w 0x1bf433e89928cf7 0xd5428f80830d12 0x1c9c3af864b0c92 0x19ec4c8894d0f2a)) (q (w 0x20b443e83010fd2 0x20cc32d8665106e 0x82e35b87fd0416 0x194233dc97d0719) (w 0x180a33ec8370416 0x82c19c838d0502 0x25344c8866a8d13 0xe4c0bf85370a3e))) (q (q (w 0x17fc30182811296 0x1a243f4829d05c2 0x1e54393875f08fa 0x5cc40f867d0416) (w 0x1adc3fe8437106a 0x1a264b380828cd7 0x264432588cb0da1 0x1904218824d129a)) (q (w 0x1cc14e82e10566 0xce419e833b0fd2 0x20cc14c838d064e 0x1d7c3cb87290cd6) (w 0x1adc3fe87950e4e 0x10dc41a867d0416 0x19f6105898a8cd7 0x20bc0e5855d0ad9))))) (q (q (q (q (w 0xb140d5857f042e 0xa7417086410566 0xce40ca87e900a2 0xa641c68393064e) (w 0x19ac416867d1066 0x5cc3b087970e52 0x1adc3fe8437106a 0x5ce21b86ff0416)) (q (w 0x82e2e385c900e5 0xe3a162c0c70205 0x13408e4437829a 0x19f64a788368cd7) (w 0x17fa0b9c17306c6 0x11a430f46b78872 0x1bfe0c883948da3 0x46a242c4850815))) (q (q (w 0xd4471487d809a 0x2566222896491c7 0x7124b2c0a51301 0xcc0e141c58066) (w 0x71e01981c68387 0xef21e0c0350781 0xd41df43bd806a 0x7d602281f4877f)) (q (w 0x7220fcc04503f1 0xc406f41c98066 0x7de02281f681bf 0x21fa07ec04301f9) (w 0x2940cb487f808e 0x1460208050832f 0xa6a027c041009d 0xc406e429b814e)))) (q (q (q (w 0x36e01880da81bb 0x125a24ac0a90929 0x2a424944978152 0x14e02080528927) (w 0x12621f0c04707c1 0xd445044998152 0x238602388e09143 0x1202025c0270095)) (q (w 0x28424144818142 0x11fe050847e8907 0xf2a1dac02d0769 0xf40ee43cb807e) (w 0x76601e81d883bb 0x3a20edc03d03b5 0xac0dc40e98076 0xa1e04f82868373))) (q (q (w 0x32a066c0290199 0x2740c340cb8052 0x61604e8184830f 0x2222144c09f0511) (w 0xb6c47d4889808e 0x259e17c896c91f7 0x2552457c047115d 0x6c0f949558036)) (q (w 0x19c6338800e83e7 0x17a007c675001d 0x19fc02f46758d02 0x17e342805e8cff) (w 0x20a340c68d0105 0x1ba424f40838d1e 0x1a36376849e8d0b 0x127a347c6e7093d)))))))) (q (q (q (q (q (q (q (w 0x1bec357449f8dd6 0x1b0e37d86c28d5f 0x1a9a347c6fb0d1d 0x1bf435846a78dfa) (w 0x1b9e37e86ee8d63 0x1a4a33cc6f90cf1 0x1be435446938df2 0x19c637c86708d53)) (q (w 0x19d2342c6f90d09 0x1bdc34046758dee 0x1b7637a86dc8d03 0x3a041c6f50105) (w 0x1b2402f400f8d92 0x10e021802280bf 0x8a047c08f0045 0xdc01146c98e02))) (q (q (w 0x1060208022806f 0x8a022c0450045 0x22c0114047808e 0x23604680228117) (w 0x8a374c74b0045 0x1d6c01146eb8ec6 0x1bbe3a880228ddb 0x8a37ac76b0045)) (q (w 0x1dbc01146f78eaa 0x1bee3bd80228df3 0x8a37ec7770045 0x1d8401147018ece) (w 0x8e3b980228e97 0x25a00bc017012d 0x6c04b40198032 0x25e38280968037)))) (q (q (q (w 0x12e04d80390095 0x13a028c02f00a1 0xbc029404f805e 0x1b2601286c880a7) (w 0x10201bc703006d 0x1c2c3744041805e 0x25e38680968dd3 0x1bb2375c72d0dd5)) (q (w 0x1c5437746ed8e42 0x1bd639a86f48ddf 0x1be237bc7190ded 0x1d1437d46f98e72) (w 0x1bf63a086fc8df7 0x1d2a380c7310e01 0x1cf401147058e52 0x1cb60d988908047))) (q (q (w 0x224a3a5c4290759 0xd42554751836a 0x13ec38047558062 0x3e4169475b8dd6) (w 0x206c3a887f48ec3 0x28c02947638fbe 0x2154482880a80a7 0x16cc42b47678fc2)) (q (w 0x15342b0476b8b72 0x25a42d985608edf 0x1dde3b7885a8ee7 0x1ddc3bdc5b310b5) (w 0x25b62a9856c8eef 0x260602380430965 0x262e13c827d0351 0x264e17680490409))))) (q (q (q (q (w 0x13d24d2c5b31009 0xb8c3d949a98752 0xbb43db49ab85ca 0x21da4d5c9ab0f9a) (w 0x210223bc47b08ee 0xb1a4d6c84b09f6 0xb843e649af854a 0xba43f149b18f96)) (q (w 0x1a924d8c9b105c6 0x20f24d9c1850cea 0x152c2a6883b0bc6 0x28404e8536936b) (w 0x26e623e83f2936f 0x21c24ddc6930cfd 0x38416949bd824a 0xd4c1a88876937f))) (q (q (w 0x270e1a782c89383 0x271642b847d1049 0xaca4e3c1d312d9 0xb4a0d8c3290362) (w 0x61429c432981ea 0x272624d8626830b 0x12fc4e5c0f50961 0x273e34788f4939b)) (q (w 0x27463cf876910ed 0xb4a24ec49d0ce1 0x6c24e9c0f505f2 0x6d42b341b1853e) (w 0x275e0da896293ab 0x11ee2dd847b0bfd 0x1121fac04907e9 0x11da2ddc01b002e)))) (q (q (q (w 0xa0e30085ff0506 0x202223bc6910a65 0x153442c49d99396 0x26c04f820493b7) (w 0x7bc1ef85ba93bb 0x232626488c893bf 0x3a24f0c4cb1395 0xf5c25b40e9816a)) (q (w 0x27962a687f093c7 0xc5a23bc51f08ed 0x161c31d49e7844e 0x275e17489d693d3) (w 0x127a4f5c5c511e9 0x49a4f6c00b001a 0xad433a80af0d3e 0x4620d8c29f0362))) (q (q (w 0x27843dd49ef81ea 0xb124f8c34f0ffa 0x91418b812701d2 0x233c34f869910ea) (w 0x147c296868110c6 0xd441a78353053e 0x14044d9853681d3 0x91628f84770d22)) (q (w 0xca2162c6290f29 0xba417387c705b6 0xba41a788090692 0x91443146998ea2) (w 0xb9c4f8424590ea 0x233e34c86290ea2 0x258c280824d0489 0xcb449789910c82)))))) (q (q (q (q (q (w 0x26ce3a787130f02 0x190428080e90c91 0xcb44d9892f1322 0x1d3c3c0835106a6) (w 0x26ce19487b281d3 0xbac1a783490f9a 0x3a626e80e905b6 0x1f4c07486290fbd)) (q (w 0x26ec06540e9919e 0x26ee00c86fc919f 0x1bc2074c0e90c95 0x212a378c5050cea) (w 0x20b43a882e90c52 0x6c2074c0e90fae 0x58c08241b182d2 0x18a441b49f182d6))) (q (q (w 0x27d6314886093e7 0x27de07487510fc1 0x2d60b380b5024d 0x20dc4fb82e913e9) (w 0x3a074c0e90fc2 0x106c36f805f0e8e 0x59e27d892e801f 0x18a441647479056)) (q (w 0xc54270864c93eb 0x1f5c0b387d493ef 0x27e6074875102cf 0xba407489ad125d) (w 0x3a43a3862913f2 0x27d64fa884a8e8f 0x59c4fc82e90e8e 0x170c43a40e981d2)))) (q (q (q (w 0x6120b3c35110c6 0x1a2412286a10876 0x6437b418588ee 0x1a863c380170036) (w 0xcbc3a3c5c50c81 0x59a4fdc87513f3 0x14843c287530e2e 0xcbc198864b0a3e)) (q (w 0x218a0b3c6430c7e 0x1d4c38b835113f6 0x1404281864b0f0a 0x59e290851f02ce) (w 0x11dc197843b10ed 0xd4c321863f0a66 0x1fda4fdc64d06a2 0x1fdc3f681670c92))) (q (q (w 0xa944e1416781d2 0x27f62e2872c9387 0x1a0a4a0c9410ff9 0x1bcc293432b8656) (w 0xa7c19545278d02 0xe44dc875c8657 0x2fc06d46f3807e 0x7ac16849b9829e)) (q (w 0x28060da820093ff 0xef2501c039007a 0x219a502c3a707f2 0x14044f54a07898e) (w 0xcb449789910c82 0x2826196800493d7 0x282e18b81ad044d 0xae2506c2e70ea1))))) (q (q (q (q (w 0x1802507c0290056 0x282a508c2850b82 0xcb414f88930362 0x21520d8c53d0d6a) (w 0xcb44eb48938a96 0x21d40d9897893af 0x11141de4a0b8d9a 0x74c4d74a138752)) (q (w 0x285e2e08640942b 0xcc43214a19865e 0x23d250ec5031437 0x287e50c8a1d08f6) (w 0x13044334a218d12 0xbe4262891c9447 0x63c1c8491d832a 0x289e02f86e4944b))) (q (q (w 0x81410082650511 0x27760da89dc9453 0x180a515c3510c95 0x2512516c0a1013e) (w 0x119c24a4a2f836a 0x151c31d844d07f6 0x198c0ca830b0a86 0x28c60ca854287f7)) (q (w 0x2702519c9d710b9 0x193251ac4fd09fe 0x13844f34a378d32 0x28b447a81b10d5e) (w 0xcac14f832d141e 0x16fc2d881ad0c96 0x190450c82b31456 0xcb414f82e9125e)))) (q (q (q (w 0x6c418787628363 0x27643e347639466 0x6c43b182e705ba 0x12e441a47639466) (w 0x28dc51987630362 0x18a441941b182ce 0x1f141fd84ae8ec7 0x1f121fdc75105ce)) (q (w 0x28241fd84d7141a 0x1f720d8c1670362 0x90c11343fb9412 0x6c41fd49d9833a) (w 0xfee05e80da8363 0x19224f3c48f0a91 0x65408e4a0d8a46 0x6400d8042941f))) (q (q (w 0x31c15182b49467 0xb2413582ca946f 0x28ee0b788629473 0x5dc07e4a3d88c6) (w 0x290632e8650947f 0x234a457c8af095d 0xf942b04a4384d6 0xf962a585b90bfe)) (q (w 0x28f2522c4b9095d 0x12f42574a3d90ea 0x118c1cc83ca948f 0x28b433b86d90ac2) (w 0x290c0b7854b0b72 0x118c1f2803f0c96 0xfc51e43cb8c92 0x152c1e5856a87cb))))))) (q (q (q (q (q (q (w 0x154415086268797 0x1d1e19987468db3 0x13dc0ae844700e5 0x10cc1da4a3d89e2) (w 0x292e1b9831c9493 0x1b8a526c6230565 0xc92505c47f1416 0x104a12ac31f04aa)) (q (w 0x6dc4894a4f8b0e 0x24c61b1893094a3 0x283a529c3cb0de9 0x294c0114a0f89ae) (w 0xc401789ee94a7 0x153c2a8866893df 0x295e0da856294ab 0x244a52cc1950725))) (q (q (w 0x60c29c4913836a 0xd541f288d694b7 0x174432586490dea 0x5400980250022) (w 0xd543254a5d8e16 0x1902530c86314bf 0xd8c5204a63865a 0x299e26484b094cb)) (q (w 0xa6a447c353111d 0x12fc07e4a6984e6 0x4438288af096e 0x193c38680150026) (w 0x1d6a386c09708de 0x4c00884f909de 0x197446f88af802a 0xce418e4a6b8ca2)))) (q (q (q (w 0x11b43868a6a94db 0x4c00885df0046 0x8a386c097002a 0x54008801314d6) (w 0x17ac0358095085a 0x1c342f0836b002a 0x29ae1b68a408e1b 0x239a537c5a90649)) (q (w 0x1ac39c842d115e 0x12ec1f048af802a 0x1c140bb8755096e 0x4c00884f909e2) (w 0x13da538c093002a 0x1bb4537c13514de 0x4c0088a71125e 0x1d6c46f4a71802a))) (q (q (w 0x8c45785e314e2 0x24c52086510cb6 0x4c008870d06da 0x1b0419b470d802a) (w 0x18b439446c18cea 0x1c34538c719115f 0x29ce1cd84188e1b 0x1d1439088690e39)) (q (w 0x18a438247218e1a 0x29de255870494eb 0x139c1a4811f063d 0x8a253cc51d0c9a) (w 0x7540d082c704d2 0x16cc52e86f894f7 0x18fc3a383350b86 0x5400980110c86))))) (q (q (q (q (w 0x4446f802294bb 0x1c7452e80150026 0x104a52ec70d0e8a 0xd401784910982) (w 0x29fe25d84aa94fb 0x5400980110e0a 0x2a0627c80350062 0xd5c541c0e50591)) (q (w 0x285e1998a16950b 0x54009801114ed 0x29de27c80350062 0x1ca2543ca3910c5) (w 0x29de52e8a770972 0x19a407180c70175 0x9431386d90a9e 0x1922544c29d0e06))) (q (q (w 0x1a3c07181030a5a 0xad431e85610762 0x14b631084fb053a 0xfc42398101150d) (w 0x19c41ce83a107da 0x1c0c012852d0166 0x1a32080c29d0e16 0x2a24080800b001a)) (q (w 0x23d443a84fb0e4a 0x14043a3805f0cfe 0x1c2c3988503004a 0x40425f87108203) (w 0x253447a869b0252 0x13ec38284ab0e8e 0x29dc39885010a06 0x4452e84f91502)))) (q (q (q (w 0xc400a8013004a 0x1c343a2870b006a 0x1c741708721061e 0x4a621e863e8203) (w 0x19321f8c5c313aa 0x11ce1ab82c902da 0x29c2296c3271275 0x19844f441018202)) (q (w 0x40453a87408d1b 0x4060098011002a 0x19c2347c4b90955 0x13e42a1469b8a9e) (w 0x1c76231856a8e1b 0x18fa390c2390649 0x3d4468474189f2 0x194252ec2f913d3))) (q (q (w 0x5943264a778c16 0x27bc080416382c6 0x18b437b82eb0e22 0x1c1431486fd05b6) (w 0x12fc00880150026 0x18b437b82eb0e22 0x4438286290dfa 0xe2a0b2c0150026)) (q (w 0x7c4388829b021e 0x19a43aa82d1018e 0x23d427c835d11a2 0xcb43a388df0dda) (w 0x1c2c3818069004a 0x18b437b80230202 0xc9c0098011002a 0x154415982b7028e)))))) (q (q (q (q (q (w 0xec41d987350c46 0x7ec2b388910ac6 0x1c1431686f7036a 0x54009801102ca) (w 0x2a061508668821f 0x2a1e1d8854f0ac9 0x4401185b9021d 0x1be2087c0150026)) (q (w 0x153439a8a898ba2 0x442b288a31517 0x2a360da80150026 0x25a4f7c4bf13dd) (w 0xd941b38a8f8baa 0xf9c1004a918202 0x2a4416881cb11aa 0x1c9408085d10dea))) (q (q (w 0x2a4600880150026 0x6d454885b30e71 0x224454585628e73 0x440da8a8d0e72) (w 0x43c0b280150026 0x1bd2087ca710e4a 0x8740f481cb11a6 0xcc08787150e4b)) (q (w 0xbc00a80130022 0x18a4394410f8202 0x196c2ba858e8e2b 0x9f404b47398ca2) (w 0x1be427c84ef084e 0x5419389030c86 0x402545c0110026 0x11bc04b49ef93de)))) (q (q (q (w 0xc9c18e8275095e 0x3ec3aa84f90c86 0x1bb41ae88d105a2 0x4043aa84f9125e) (w 0x4400a862d0dee 0x1ce416840978026 0x187433347398202 0x1d6a30ec38f0716)) (q (w 0x187419386431516 0x1ce400a80130022 0xb4c16880fb032e 0x12e44f7810100ce) (w 0x12842784739812e 0x1d14326851d0dd6 0xd741b383690272 0x12e439887390692))) (q (q (w 0x1c540808067012e 0x43c00a80130022 0x25e1b48a4080cf 0x13c2033c0670e51) (w 0xcc392410f8272 0xbc00a80130022 0x29f439846eb8202 0x5943a88a708e2b)) (q (w 0x1ca6133864a8e4b 0x7fc29e86bb0512 0x6d41f887471322 0xafa398c70b004a) (w 0x1ce601880330672 0x1ce437b87310e29 0x1bb41ae82d10396 0x5400980110e4a))))) (q (q (q (q (w 0x17f403381650202 0x1c9613e81f48e2b 0x1d44376835d05a2 0x1c542be88af0dee) (w 0x1bbc03381650202 0x1c5600a80130022 0x17c2a786d30769 0x1d1c1f88a5713aa)) (q (w 0xc9c0a582bf0dee 0x9401988df0c82 0x19c1f1870b0062 0x1bbc38a80230b72) (w 0xc600a80130022 0x294a019c3cb0045 0xc4375858b0b0a 0x19c00a80130022))) (q (q (w 0x152c47b82d08063 0x1d141b489770dea 0x4400981010062 0x195c4c746eb802a) (w 0x1c542c087248e2b 0x4c080836905a2 0x7c414d867a8e2b 0x1a42fe85b90b22)) (q (w 0x1a6080836905a2 0x1a439e857d0e49 0x19c375871505a2 0xc43a283690026) (w 0x15d42c840698202 0x1c5416880690cb6 0x1d141b480670dd6 0x1032034c1010062)))) (q (q (q (w 0x15dc2f6840d892e 0x15d601a802f00d6 0x235404a83c30819 0x19742ba86f503ea) (w 0x4c03580110cb6 0x72c01a802f002a 0xb4437580690ca2 0x19c018874506d2)) (q (w 0x174c37c402f8202 0x442dc85b30e7a 0x1922018c0150026 0x2a3c39e40358a42) (w 0x1be401887450796 0x1bbc2a58a570b66 0xbc17886f705ee 0x40400880150026))) (q (q (w 0x1a607d82d880cf 0xd742b481f500ce 0x1bbc0b287510dda 0xbc17886f705ee) (w 0x40400880150026 0x16cc39e86f90bae 0x295c01887450796 0x1bdc17b86ef0a96)) (q (w 0x4c017810105e2 0x1932018c011002a 0x13fc32140678a4a 0x10361f084b680d7) (w 0x16e42d98a890e79 0x1cd431185630aeb 0xbdc37781b50062 0x4c008802f0202))))))))) (q (q (q (q (q (q (q (q (w 0x4c2ba467b802a 0x21c22bac011002a 0x158c2a8854f07e2 0x1c2c38180250aea) (w 0x1bbc0da80310e6a 0x44017810105ee 0xa22012c0150026 0x264c10082650b72)) (q (w 0x1ae436783b50092 0x92018c8750cfe 0x19ec15b80c9018e 0x40417b86ef036a) (w 0x540098011005e 0x18242a2401182ca 0x463a380108027 0xbc00882f10e31))) (q (q (w 0xbe438840118202 0x46080802f0022 0xb5a00ac5890c75 0xa8415b402585ee) (w 0xd744bb402f835e 0x7442b6410185ee 0xb5e22f8a3a82cb 0x117e170829d0565)) (q (w 0x189c31f89911345 0x1ce00880728aeb 0x11a105c0110415 0x444c040478022) (w 0x11600880448cf7 0x10a047c011011d 0x4404540438022 0x236008808c8117)))) (q (q (q (w 0x277a2ddc0110b75 0x4451946eb8022 0x460088a3c8ddf 0x159a381c55d1499) (w 0x1522385c02d0056 0x1942388c4910cca 0x170c484471586da 0x1244266853e8e33)) (q (w 0x127624d849c8e63 0x1cd622a815d00e5 0x9fc1be80930bed 0x1cf62ae86268e73) (w 0x190c2df833111e9 0xd0403947458c7e 0x8ec2d54755867e 0x22be2d7859a8eb7))) (q (q (w 0x5340e182070715 0xb4418e831f034e 0x1b41ae82f1057e 0x24240a7886a9213) (w 0x188c15b490986ba 0x24b43c549818aca 0xd1a496c29d053e 0x23c24c7c39306c6)) (q (w 0x24e2478c0a7014a 0x289c24049398b66 0x277e11481a09347 0x23d433886af0542) (w 0x1d2404c87090cfe 0x1abc0e686708d5f 0x1c2404c867f0e92 0x27be2e1863e8d5f))))) (q (q (q (q (w 0xc8a513c5b30ac5 0xc0410b4a33826e 0x14d60c085349477 0x13ba025c04b020d) (w 0x285c43b4a3d8852 0x141c28a4a4d94be 0x7409c45158f2e 0x29425c854094a7)) (q (w 0x2a628a87970152 0x31415a80d90f0d 0x1e1e1d583e08a2b 0x88410f81a3038d) (w 0x29f627d88ea94e3 0x36a544c6290f2d 0x152c2b04a8b803e 0x2a3e3168796951b))) (q (q (w 0x38428a88ff0591 0x294051811b023a 0xd5c0c24515814e 0x28e416487470c7a) (w 0x4541d780e10ace 0xadc06281470956 0xc1c3c181b508be 0x21943c5829d0a2a)) (q (w 0x26438480651242 0x1e743a480a50146 0x1a8454487ad0152 0x2240438085151e) (w 0x1963cb84bf01fe 0x29417b835d0715 0x2a145304115814e 0xe443c5892d030b)))) (q (q (q (w 0x14041938875022a 0x16e446f86670c82 0x29404c87090bfa 0x26443238749014e) (w 0x2a43ce82eb0e8e 0x21c0428a8f0d42 0x145654487ad0112 0x1e2c0c2c29d0309)) (q (w 0xc9c280811510ea 0x26438486410c7e 0x1e744c882eb0e92 0x2640c248658152) (w 0x192a0c2c2eb0e92 0x6bc0ec48ff9486 0xfac1f485650ade 0x14dc326848113e2))) (q (q (w 0x23fc43181810a42 0x25dc19387a10e06 0x1e2c17b835d022a 0x21d437286ad030a) (w 0x21942e1805f0a7a 0x1d2404c87090a2a 0xbac3a3899103f6 0x2a43ce80650efe)) (q (w 0x21c0428a8f0d42 0x232c54487ad0112 0x456054879d0f1e 0x60605488cb0f39) (w 0x66451580c70cd9 0x71c3c982b7150e 0x230448585850356 0x264031870905ee)))))) (q (q (q (q (q (w 0xbac3a480a70146 0x1a8414f80650efe 0x2240438085151e 0x1eb408a8181111e) (w 0x28e054879d1512 0x1e8405188690f15 0x23fc34440a3822a 0x223c0c080a313d6)) (q (w 0x1d2404c8709022a 0x2a3c35080a90f3a 0x28e0448087010a 0x32406385b30d5d) (w 0xe7415982b7049e 0x2a432380e90c4a 0x1dfc175854b02ca 0x1eb4451843f00ca))) (q (q (w 0x1e0c49281b51512 0x21454786a10146 0x15aa074c089010e 0x23d415186690732) (w 0x26443a386d90c4e 0x1e743a480990e12 0x228c21f854b0152 0x28c3c18925036a)) (q (w 0x21c0428a8f0d42 0x1a6a074c0e90112 0x1d2415b8627018e 0xfc433f86d9036a) (w 0x1d1c4c880a30f06 0x1e74032877f05d6 0x21454786a10152 0x2a243d68089010e)))) (q (q (q (w 0x24ca08ac7090132 0x4543118a570b72 0x2a3c35080a30f06 0x1e840448087010a) (w 0x32401840e981d2 0xadc127843f073a 0x189452b85650566 0x1e0c0da80e90c42)) (q (w 0x1943bf82eb0146 0x2a243d680990e12 0x21c0428a8f0d42 0x178c3d240318112) (w 0x1ec42f188f280cb 0xda445b40a38062 0x15440cd856281d3 0x2a4487879c822b))) (q (q (w 0xa7416541818b72 0x15ac1cc83b4830b 0x264384805f0da6 0x1d1c2a585b90ac2) (w 0x1e7405187a11322 0xc9c47840998152 0x10f446f40a98f1e 0x152c2b081810132)) (q (w 0x1a8405187a10b72 0x18b40448087010a 0x196c47840998f2e 0x298c320878f064e) (w 0x66619c88f08303 0xd243c18a150f15 0xe541c888b505e2 0x29c0528641064e))))) (q (q (q (q (w 0x1e3c05187a11272 0x2643d4865b0332 0x1eb447480310f62 0x1ec432d87970c52) (w 0x28e04c87a90062 0x24e405181810d41 0x1ec404380850112 0x26604c87a90062)) (q (w 0x1ea2051c5b91249 0xc43d885b91272 0x6660f082d08303 0x1ec43a880a90c81) (w 0xe52054c1810062 0x2940318061131e 0x2a43c14061814e 0x2643bf8061060e))) (q (q (w 0x21c04286a111f6 0x18601887b10112 0xc0c031c97d0729 0x29c052818100c2) (w 0x1863d680990efe 0xc43d8865b0f51 0x298c3c7406180c2 0x2a3c35080610b72)) (q (w 0x2a60448087010a 0x29405483631331 0x16e401887b1014e 0x1943d040a580c2) (w 0x1e0c52b89250a9a 0x2a3c35080a5060e 0x21404480610b72 0x1dfc01887b1010e)))) (q (q (q (w 0x6940e140318132 0xc6544803080c3 0x14ca032c87505ad 0x26ba042c51d09f6) (w 0x642dd4087869e 0x26601888cc8113 0x2963ef81e910a5 0x6400b801b0de9)) (q (w 0x30451f40a78062 0x60623587868153 0xb5a0ecc39b1491 0x153445742d78142) (w 0xe6e39989d08733 0x6c221fc64702cd 0x28450541b18556 0x17c404a85f28a2b))) (q (q (w 0x17c62da8a508b77 0x10fa2f9c5990ee5 0x191c0d8443f8556 0x1a6e2b8863e8363) (w 0x12c2044c0310111 0x9f404446af81f6 0x1c26026821e8e07 0x21fa3a4c04d0441)) (q (w 0x12c4257877382f6 0x195432880310986 0x104422583be8cab 0x6542a3477f881e) (w 0x1e1e1e984ae8f07 0xb423c5c27f0be9 0x114428d478f83ca 0x238c27b84ef02a6))))))) (q (q (q (q (q (q (w 0x119422184968f27 0x54c226851a8f2f 0x1e5e3cb84f709de 0x1e7607780dd0239) (w 0x1bba2b8c5711059 0x19423d0c031002e 0x4e23d2c0310ee6 0x16e440c47a98182)) (q (w 0x1ec632b87a48f5b 0x4e2432c06d0a35 0x22be27b84ef02a6 0x2052460c1b50f9d) (w 0x233640c87cf0146 0x1f8a474c4470859 0x1a82478c7e5054a 0x2282479c5df06da))) (q (q (w 0x13c5278411074e 0x1a3429f830b0612 0xc42c3849109a6 0xe9e27787ea809f) (w 0x23ee31586290fd1 0x12ba485c4151101 0x4cc06149218986 0x78c10e492581ee)) (q (w 0x24ce2638180925b 0x1fca49cc1e5116d 0x59c3f2498f8796 0x27460bd80c29333) (w 0x1fc24f5c0f70115 0x162c30f49f18ede 0x23ce13f88f29417 0x166c27184f9074d)))) (q (q (q (w 0x154c2d8889d11ce 0x11b415287f10fde 0x1a843f285e90bda 0x1fcc13f836d06c6) (w 0xe9e1b487e311e6 0x1c22271c2e50fc5 0x253c3fb46a18b16 0x16c43f843a7874e)) (q (w 0x150c30b85408e13 0x1ea60bb87a88c2f 0x227a44ec0f905b1 0x4ac278489f8b0a) (w 0xc24330801491e7 0x5c00d86ec802b 0x8f250ac0310032 0x1ca11ec5ab04f2))) (q (q (w 0x28e601885110a26 0x28fe1ba82790639 0x13bc521c1530f51 0x292623684f7096e) (w 0xc416a87730af1 0x4e30380128ee7 0x12bc25b84c901f9 0x1d5601887548c0f)) (q (w 0x150c2a3844d0929 0x294638182d8949f 0x26ee018801b1375 0x289a530c25b038d) (w 0x14340394a278a9a 0xaca542c0310a1e 0x2a260db8891049e 0xc7c119812f00e5))))) (q (q (q (q (w 0x1b02547c031063a 0xc40394a91849e 0x21fe018887e80e7 0x2222028c03100a1) (w 0xc40f948898062 0x82e018820a83e7 0x5a00dc0310035 0xc400c40178062)) (q (w 0x1bae01886ea8033 0x42377c0310ddd 0xc439a40118062 0x17542eb80168063) (w 0xcf419d80728e6b 0x2a5630d85429527 0x21da11bc2370031 0x1a243a24a9789fe))) (q (q (w 0x28341a98a19146a 0x82a3a2ca2b0c96 0x108c03945138a26 0x13c4277812f146b) (w 0xd141a180729533 0xd1617c88d08687 0xe3c149815700e5 0xa6a54dc309071a)) (q (w 0x70c15f426f84de 0x2a7e029811a953b 0x2a862f685ef0f41 0x2a8e0f886eb096d) (w 0xf741ef8017008d 0xbce1798976954b 0x19fa553c4290479 0x17743d046a98d52)))) (q (q (q (w 0x645524aa98bb6 0xd943d082d49557 0x2ab61b3809905e2 0x1bea557c0f9096d) (w 0x25d2558c0170036 0xbdc2bf8ab38ee6 0xd7418f4ab583d2 0x2ae617b88be956f)) (q (w 0xf7c1b383651555 0x3ec1b382d89557 0x2af638185789577 0x2a82034c37b00d1) (w 0xf740234aa181f6 0x2b060f4889e957f 0x1e1a561c28d042d 0x2afc25b4ac58976))) (q (q (w 0x193e3278aa112e2 0x227655785771139 0x22741bc837b1549 0x1c8a1bcc01d155e) (w 0x26f21bcc3790c9e 0x3cc3d0437b8242 0x12bc25883df0c9f 0x26f60e082be913b)) (q (w 0x24b2387c4910e1d 0x110c1d6492d837a 0xa642bf821e9543 0x2b261b28392958f) (w 0x279a565c5b90ac5 0x6455849e78cca 0x2b3618082be9563 0x2b3e1a5834d10c5)))))) (q (q (q (q (q (w 0xd1a568c6650f05 0xc92569c06f00e2 0x1cc256ac17b02ee 0x1bc256bc5070cca) (w 0x238c2774ad98872 0x1f7448987f291c7 0x16cc52b4adb90ae 0x2b7e332853e95bb)) (q (w 0x17cc3f881b50fb5 0xfe42574ae18aca 0xa7c47243f9880a 0x2b8e3b5856091cb) (w 0x4e2572c1bd0351 0xf2c40c4ae7829e 0x2bae40e881515d3 0x2b7440b4aed82ce))) (q (q (w 0x62577c43f0f9e 0xddc00c4af186be 0x8d40d44af386ea 0x216c480885e95eb) (w 0x2be60df826095ef 0x100e201844b0781 0x190257dc3cb10b9 0x2b9c08e4afd8ed6)) (q (w 0x2b9a57fc0c10152 0x59c4074ae7817e 0x2c0e0e282609603 0x240a489c5b31225) (w 0xb843fb4b05865a 0x23043f24b079016 0x205c2d888189613 0x12bc26580a89617)))) (q (q (q (w 0x25bc4264b0d896e 0x2c3e42d882910be 0x2bee4308afb10a5 0x13dc0a981790271) (w 0x12d43d484f69623 0x2c5604a837c9627 0x2c523c1c65d0f05 0x239c3f84b158126)) (q (w 0x18fa473c92f0fe6 0x1ca473c8e71616 0x59c40e4b0b8a16 0x7c2148b10962f) (w 0x206c49787f49623 0x2c6e0bd87a09633 0x16ac213864b1561 0x24f649e885e963b))) (q (q (w 0x2c7e13b827104c1 0x13ba590c0170271 0x284c1de8b2388a2 0x20144d2876e964b) (w 0x2c961fc8b24964f 0x1e82594c34f0ff9 0xb4c168804303d6 0x23c64b588f09657)) (q (w 0xc5a4b5c2310b55 0x63c3884b2d865a 0x25662368958965f 0x201a598ca630fd9) (w 0x28243f74b338796 0x22a59ac81510a2 0x24bc3f94b378266 0x8c40d44b399032))))) (q (q (q (q (w 0x644a380229677 0x251e00b8023814e 0x201c3f982e10569 0x2340ef81a8967b) (w 0xcc5584b3f845a 0x24f2019c0a70032 0x5c01948939126 0x24f60c8866a8067)) (q (w 0x1ede17082eb0f6d 0x10a5a0c2790b55 0x1aa40dc40bd817a 0xe4418389648d53) (w 0x54421b4b43871a 0x19ce3398716886f 0x89a5a2c12b00e5 0x2d1e18b831504d2))) (q (q (w 0xd1a5a4c169024d 0x1140124b4b84b2 0x8dc0d440258086 0x2d3e1458260969b) (w 0x85630e82150721 0x5c4305860d0a89 0x5dc25b461d89e2 0x1c2638487f296a3)) (q (w 0x1fca5a9c0c10085 0x1fba5aac8190362 0x1e825abc81514c6 0x23343f24b5981e2) (w 0x6c443487e2919b 0x7c41684b5b919a 0x23c045803296bb 0x2bd400c4b5f811a)))) (q (q (q (w 0x2d8647f887695eb 0x234047808b128d 0x2d8e11d8324928f 0x2d96046808f0bed) (w 0x2bd657a81ed0031 0x13c4222812f00e5 0x2a4c1304b6789de 0x2dae128831c96d3)) (q (w 0x2d3a5b6c1b50fbd 0x1f4a5a7c33b0456 0x1ff25b7c7e9036a 0x16cc40b4b7185c6) (w 0x2a5654a854096e7 0x2dd614c82f70715 0xea659283a909dd 0xe32592c2910721))) (q (q (w 0x1f6a5bbc31d04da 0x27c64f8876f13aa 0xea2190ca930641 0xa5c5b44b79894a) (w 0x101450284ae96d3 0xea42288b790782 0x6c09a84f68753 0x8ac02383d9080b)) (q (w 0x8be27b8137045e 0x2192502c1951529 0x109400d486580e2 0xa840e681a096f3) (w 0xd7c59241a1835a 0x6c3d0840c835b 0x2c960c084b6881b 0x2c2a5bdc4c515a1)))))))) (q (q (q (q (q (q (q (w 0x9fc4c14b0b8a12 0x26ee00b89ba9307 0x2df612a8011063d 0x2c2c0ae84470a35) (w 0x95418f84f7150a 0x13ba5bfc13710f2 0x107c0394b81882a 0x107e27884ef025e)) (q (w 0x17e25c1c3cf0759 0x8ec0d4842704fa 0x2a1427845f98eb6 0xcec12b831c970b) (w 0x13d42d38322970f 0x2a4c55b44f59526 0x1f3c17187f89713 0xba417687b49717))) (q (q (w 0xcb414f8312971b 0x2e4609684f0971f 0x2e4e3f482e10ff9 0x1fee3f382e10ff5) (w 0xff625b83fd0961 0x201a076c0ed0085 0x1fc25cac81910d2 0x27142ff4b978b36)) (q (w 0x1ca4e2c857108e 0x2ab41694b99891e 0x2e76556838c9737 0x3e45cfc3cf008d) (w 0x2e8e07081049743 0x23ac27c890b09dd 0x2e9625d84ae9217 0x1fba5d3c35d0639)))) (q (q (q (w 0x20c256ec7d915ba 0xf0c5d24ba99216 0x17c03c8a729757 0x76436586d30db6) (w 0x220421e824b0296 0x289c45288eb1206 0x25a41f184dd15c2 0x15aa365c96915ba)) (q (w 0x1b2c42786d39756 0x1b2e4b485951752 0x2b7624884c10a7d 0x1994387c1950e1d) (w 0x2eae17882d095c3 0x92c21e814b07c9 0x240c49488ff0c96 0xf9651385f311d6))) (q (q (w 0x2b7a2f9c46114e5 0x20c256fc4c10922 0x1b2e48586cb0c5a 0x14da030c25300c1) (w 0x14044f74bad82c6 0x2ebe26a8ad093df 0x1e144eec2e913b9 0xf423185269763)) (q (w 0x23fc0b788d30ad6 0x1374294864b0a96 0xfc01e856e88c7 0x2ec65d884628adf) (w 0x4a62e181291519 0x171c211850908ad 0x183c2ea8b9c9767 0x1e2433282f10686))))) (q (q (q (q (w 0x27c04d820303a6 0xbb45d7877c973b 0x15825cec491173a 0x7444694baf8882) (w 0x2ecc5ce8462976b 0x124436583a91762 0x50c29c44638b2a 0x140c2408b9d8c86)) (q (w 0x218c34488750dc2 0xf8c416851f0a42 0x2ed42a5856f114a 0x22963ca89fd0252) (w 0x22925d8c0e10205 0x120429c48a58bfa 0x118c4528594976f 0x14b42a244638fa6))) (q (q (w 0x99c13581fe8a5b 0x118c41742678c96 0x28744e044638c92 0x117622e856a914b) (w 0x152c2ca86d308c5 0x2ee631681668da7 0x12341dd850d08ad 0x12c21ddc5c70846)) (q (w 0x17542eb80a71106 0xeec549860b0c1e 0x2ee440a40a78976 0x118c3698ad7014e) (w 0xaea053c5950d96 0x264443b43bb8292 0x1b2e5498a8e88c7 0x13d2369ca5d0fc9)))) (q (q (q (w 0x10a45c144f5825e 0x2be61188af8951f 0x26ea5ddca851531 0x2ef62ea835f06c2) (w 0x2efe31680a71069 0x1d6c4c384231525 0x175c0c789ba9783 0x124426085d50a8e)) (q (w 0x26ee2ca80a70cca 0x2f045478b7f0df9 0x26ec0b3881b177a 0x29c5df83a90b2a) (w 0x26ee48588588dfb 0x2b5e3168ad702cd 0x1bf605386fd1375 0x171c41a8a8509e9))) (q (q (w 0x29c37e85c90416 0x20d227ac0a71376 0x13d42ca881b15ae 0x70413040a7814e) (w 0xcfe19f82950466 0x6227ac48f1765 0x5cc05346fd8bae 0x2ece0dd8b6895af)) (q (w 0x10a42ea85d70809 0x2dfc4e88016977b 0x2efe02184b693a3 0x84c1c683491639) (w 0x13d4332833b16d2 0x23414a82330752 0x4d4283886d0dfa 0x141c45688791532)))))) (q (q (q (q (q (w 0x26445b04213977a 0x147c2908129163b 0x1bdc01b86c90dd2 0xcec51947018e02) (w 0x8cc1208bbd0e02 0x1c45d98bbb067e 0x1bd219fcbbb0466 0xc9c5b48a330376)) (q (w 0x1bf2380c0710c86 0x13bc37a8135084e 0x1c0427c887909e2 0x84c5dd8233067e) (w 0x84e5de80a715ae 0x2a6219fc4230eb5 0x17242d6863f09f2 0x11451d42138426))) (q (q (w 0x175459047018082 0x63c45a4a3b8266 0x109c00b8ad78cca 0x8b43808a3b09ee) (w 0x1b448d82610462 0x6a380c1c1052a 0x98411685d515ae 0x70414a891b0e02)) (q (w 0x1bda116c0a70426 0xe52376c6ed125e 0x1cd237bc307032a 0x19944ae4701831e) (w 0x1bf24aec29509f2 0x1c043768a3b8baa 0x1bb627c895d031e 0x2d041c8818f0035)))) (q (q (q (w 0x1bb42148b110baa 0xa543218665064e 0x29c27c822d09f2 0x1ea4592422d8426) (w 0x43a376c4f109de 0x162c37647018116 0x8b410980a700da 0x8b443286ec845b)) (q (w 0x1b410980a70b16 0x187439a8138845b 0x18760368507115a 0x1d643c68b1d1029) (w 0x24bc3f646ed8fca 0x1c7c376495d9026 0x1c5c3a98b608ddb 0x24bc19887ef0f0a))) (q (q (w 0x257428f85210dda 0x2576321863f0b86 0x187412084f90c5a 0x6a2116c213045a) (w 0x8c43058393041a 0x1c040bc81710376 0x28f414a806d0272 0x4cc39a413989e2)) (q (w 0x8b409cc4f10272 0x22d2106c213014e 0x13c40a8814d0cca 0xea427a80731616) (w 0x1ba43648b60845b 0x2d0a01bc6f5006e 0x183c32584f70692 0x183e03984230c16))))) (q (q (q (q (w 0x6f4307815b1599 0x20b428f8521006e 0xcc42e1824f064e 0x834116863f101e) (w 0x84c27c8643014e 0x183e0108aa6806f 0x12ba11ec01d0479 0x56c06180ef09b6)) (q (w 0x108c0c084ed00e6 0x8b43078037047a 0x29c2c58213041a 0x8b64798a3a806f) (w 0x5c421183430a5d 0x28ec27884ef02f2 0x28d211ec60f0e0a 0x14be27884ef025a))) (q (q (w 0x84c0538037047a 0x8b43824037841a 0x13d458580731722 0x2572116c60f0752) (w 0x8f6321863f049e 0x1a2427ac74711e9 0x1e5439387e911fe 0x2874280882f0ebe)) (q (w 0x28ec0b0882d0a3e 0x13e4407852f0e0a 0x183c01b822d047a 0x103201bc213041a) (w 0x4ac0968a3b011a 0x13bc211842700e6 0x2363078a85170a 0x84c053858b006e)))) (q (q (q (w 0x5342784037841a 0x2d82106cb0b0a8a 0x1404417875f0f2a 0xcbc416851f0a42) (w 0x1c2c40786410c7e 0x1bb2106c13d041a 0x147c29085010e8e 0x852116c8130fca)) (q (w 0x18fc1168a63074e 0x5440a685450c5a 0x29c1068a85170a 0x185430985ad0426) (w 0xde01b820b0b92 0xf920a6c5b31061 0x20bc41887950e4e 0x1cbc3cd83e4841b))) (q (q (w 0x832109c845108e 0x36c347420d806e 0x21e419d86650dee 0x36e14a806d0a0e) (w 0x84c28f852108c5 0x4a447f80db0427 0x1db439b884f0fe2 0x242c31682410f46)) (q (w 0x199425c853e81b7 0x1fc43a38213042b 0x4bc03984430c5a 0x36c5428b8509de) (w 0x1cdc427812911fe 0x36e48587a30eda 0xc543e1834914b1 0xcac0a082db05d6))))))) (q (q (q (q (q (q (w 0x14a410a86f10c36 0xcb409487370f46 0x84c49784f9053e 0x205c3f8812911fe) (w 0x1e8c3b68737109e 0x84e40b89f90532 0x192c2ce83110f19 0x16cc385890307ca)) (q (w 0x18b410985b316ae 0x25a41d484dd01b6 0x29e1068037014e 0x192405380371375) (w 0x19941a1838c806f 0x2292053c2990602 0x60425740db93f2 0x141c25c820d89de))) (q (q (w 0x158c12586408427 0x1d8401242158b8a 0x8f617b822d8332 0x90618081c1042d) (w 0xc7a14ac4cf1409 0x1dec31f427784ee 0xc8c0bc8a3a88c7 0x28f437d823b130e)) (q (w 0x25ac37d452f90f2 0x20da276c4ed026e 0x13b4191460f806e 0x1856316860e89db) (w 0x17241198bbd09d9 0x20dc54284630676 0xcfa231c03709f2 0x2a4c37d833f8b8e)))) (q (q (q (w 0x13b643c852f147a 0x118c276890b10b5 0x3143474463806e 0x141c17583a9056a) (w 0x1f22276c29f065a 0x18b43fb84ed052a 0x118c40e88610a0e 0x207214ac60f006e)) (q (w 0xa5430784631772 0x4e40464295806e 0x24bc2d6877b09f2 0x162c30a87f714c6) (w 0x118c40e860f052a 0x18b441b4037806e 0x4e605980ca811b 0xca14ac3cb1065))) (q (q (w 0x23f2231ca3d167e 0xdc14a44ed85c2 0x6ec0bb84628a5f 0x65402680730236) (w 0x26e42118b5f060e 0x13bc316814f017e 0x21b451e84ab115a 0x1e9c1f288570752)) (q (w 0x133428383cb0e76 0x163c2c8852f0c92 0x77c56140bf806e 0x1ca421c8064829f) (w 0x18042ff864b0492 0x1e7c31f86410296 0x21442dc87330ed2 0x19601b80bf0c92))))) (q (q (q (q (w 0xea446b87971231 0xf2c42440bf8992 0x18b405f882e87cb 0x140c52d40bf809a) (w 0x1a2437088f50902 0x1484094821511fe 0x21243e2854b0a3e 0x1e9c39d877110a2)) (q (w 0x237c29585fe88c7 0x14be1e588450b72 0x19241f180bf08c6 0x4a43a38b1c817f) (w 0x1cec3d3851f0a42 0x1fcc42886490ee2 0x14bc32444639092 0x163c2c880bf08c6))) (q (q (w 0x1bc2032c03700ca 0x18fc125814b087a 0x1d0c3d784dd0c82 0x231c44985290b72) (w 0x19442a803710be 0x19041568574817f 0x8ec47b81a888c7 0x231c0db84628a5f)) (q (w 0x1d0c3d783e31126 0x163c04687f70b72 0x21542a580bf109a 0xde032803710be) (w 0x230c1b0835f1561 0x2a3c37d813716fe 0x23624b840a80cb 0x7e205fcb810731)))) (q (q (q (w 0x1ee22e4c275034e 0x20c2307c7e505d6 0x1aea05fc833017e 0x99430046158dba) (w 0x3bc021426591a6 0x187618383928c37 0x2c92347c1930a89 0x5ec0bc84f707fa)) (q (w 0x29dc2f0840d0d93 0x178458d46e98bbe 0x1bb61fe85df14ee 0x240c2d983270445) (w 0xdc37686e88447 0x1bb622384f68dd3 0x1bd61bb8b7f0115 0x22b42668ae70955))) (q (q (w 0x15d440946fb8a0e 0x190453183330f1a 0xf4c5244575805a 0x982380c6e90b1e) (w 0x13e42d182931236 0x13dc5c282310376 0x3dc0bb867b09e2 0xfe454785eb0f42)) (q (w 0x18fa0ddc4bb07fa 0xa4c1c542318f5a 0x16440dd80368e6b 0x6ee38086e90b1e) (w 0x2e5a3a0c76b0e81 0x22dc4788ae30aea 0x1d0427784150c5a 0x16443c585f504fa)))))) (q (q (q (q (q (w 0x25a4380858f07c6 0x15d637481bb0ed6 0x1bec3cbc0910be9 0x163c0dd83a90aea) (w 0x2b920ddc7010dd2 0x16e44698b390396 0xc040de82be8753 0x16a41d4863e8aeb)) (q (w 0x3dc0bb808b09ee 0xff41fc8a8f0f42 0x1c121d4c4f90bd6 0x16a600b83f98032) (w 0x16a4278817707f9 0x164441783a9147a 0x1c040dd80370bd6 0x2fa1d4c6e90b1e))) (q (q (w 0x6ec3b5863f09f2 0xa1a05fc6e90752 0x5ec08d41bb8c2a 0x1dac31f43a982ea) (w 0x16a62a9859a8b1f 0x13c230ac86509e1 0x244427b86fb888e 0x11bc52440c18182)) (q (w 0x1c1604987968e03 0x11bc23683ad011d 0x224e2a587ee8f2f 0x10b2452c43d175d) (w 0x290c27b48b588da 0x1c043c548f389de 0x23f616e87f48f17 0x23ca3c5c78b0ca1)))) (q (q (q (w 0x12c425789118302 0x203a4aec4c31233 0x161c4ae496b9652 0x24445234987817e) (w 0x2fc2c3888d911a 0x18ac58049119752 0x24442e985891377 0x161c4468987017e)) (q (w 0x18ac05f4587817e 0xdb42f48a14911b 0x244632b865106d6 0x2c3a4c3cae91039) (w 0x1ec42574a05852a 0x10321fec4c707fa 0x1e2c36485e904fe 0x18e648c86390ca2))) (q (q (w 0x125623284430929 0x236023808f0119 0x23e446858715d9 0x1fdc5ad892f1039) (w 0x173a364c4f916b6 0x9ec0fc47b188aa 0x28ee5aa885e946b 0x202c3fb82dd0ea1)) (q (w 0x2c32521cb5b0fc2 0x291e27884ef0302 0x3ec37783651655 0x1e1c25883cf01f2) (w 0x23c26982fb1312 0x23e05f85870b26 0x161c0478a43130d 0x18d448c408f911a))))) (q (q (q (q (w 0x23e05f808f0b1a 0x23c1fe8639017d 0x18a44178587017e 0x243c426408f817e) (w 0xff6226861e817f 0x55e0ae81570729 0x146a1fec45507f9 0x26ea0abc3fd02ae)) (q (w 0x2c022c3c1570532 0x23c2c385938612 0x1e822c3c6610c56 0x10dc1b2863988da) (w 0x60425b80fb0f52 0x131c27884ef148e 0x161c04786610c76 0x20dc14a862b0b26))) (q (q (w 0xf944264587905e 0x111c08743e5908a 0x6c45788b500de 0x19441b6810f802e) (w 0x17842e986530bbe 0x2c9427b45938b0e 0x131c206817902f6 0x239408f84f708da)) (q (w 0x18ec328836b0692 0x161c32b808f11f6 0x194c488878a8ca7 0x161e2c386570b26) (w 0x23343f487510fa5 0x161c16d83050612 0x97429d43058b26 0x68c53081c7072a)))) (q (q (q (w 0x14ee14c821f0442 0xc1432f804f12b9 0x135c185863a8b0f 0xa5441b45938cc6) (w 0x2a436484f08ca7 0x18ac31d82fb0612 0x12c432a86630b26 0xc1404785870986)) (q (w 0xc36186863a860b 0x1b44249458789ae 0x2e8425744938c3e 0x12da364c4c70962) (w 0x189a377c4b11266 0x25bc411475192d2 0x1e2e4228851109e 0x1d22446c0af168d))) (q (w 0x97c0184749860e 0x23362198a728063 0x1baa219c4330be5 0xa7c59641f183e2) (w 0x6862ab81a08be7 0x592120c2930481 0x198402745578aa6 0x9f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,188421),(2,925756),(7,17613853160288775911932482322849480708),(8,120409208225946),(9,1085497817425477792),(10,136905372663977),(11,113261375897747),(12,113261375938718),(13,113262785314974),(17,594280739692542725493286387780),(18,7158192485145163088018),(23,30789882634260),(24,15906611389),(25,76775645018625510192038046),(26,8523620383),(27,1144050660432199899),(32,106663500726409),(33,106663500767378),(34,106663836401810),(35,109414427410578),(37,79791760677935711219032084),(39,1121528813467631817),(40,13423018121),(41,13423149193),(45,3219773),(47,15089778950057228369924),(48,11476992165),(49,1153022671489073260),(50,628944572429454774687344377982),(51,69825095778335),(52,140200014823583),(53,6107398173),(57,13691617436),(65,14942214005766452543494),(66,69825498669136),(67,571989592027619366),(68,113261375971486),(69,106663500832914),(70,39881383668150453765847730658735177864),(71,128108541468858),(75,17114603703),(76,113262516822174),(81,62129319616553),(82,9150409311109021220904),(83,8892344065607100440745),(84,100065961246871),(90,1270064574820999191),(94,106663500767381),(95,9371954865037799948361),(96,1053962723153600659),(101,1243008891927830546),(102,1243022086335799314),(109,2576106203608241178958317293191172),(110,954862087519248530),(111,954862087519273109),(116,140200014848166),(118,873798943896707223),(126,819742003801809042),(128,127006143865001),(135,8634062628076645630110),(138,7248076835),(148,843853),(156,1243039128766054421),(166,15705210989),(167,6789190041979644567688),(171,633898146455044660184154046640),(177,8523096095),(178,56631425884201),(179,1144037462735388731),(185,14228611241),(192,126457461932231),(194,252231819259592726),(195,1297089471455674396),(203,1008894837821505688),(204,855785096552456355),(208,463899901496205347),(214,9445818436616130519200),(216,1080956278068961333),(220,10773132750418941878306),(221,1490718417781882920),(225,94569275629730),(226,98967322140834),(227,98967590576290),(228,98967590600869),(236,178125917454405),(237,10847144907794660253730),(238,10847144912193109418018),(248,1040440927611838622),(249,1085495069048856744),(250,1035923583082487970),(251,1035927981531660455),(252,1035927981531652258),(254,7584096329),(261,132507057873052),(262,1035948875272880328),(265,1035951624051925192),(266,802861),(273,104466154872930),(278,873802793664045225),(279,8080583740823470186667),(280,131953878335546),(283,1058459173606678686),(286,106665380077737),(288,815246651652620424),(290,172879560826862665204785412960554242326532),(291,16108069098),(298,104466155413658),(306,62129655570479),(307,571987942156083236),(311,1080961228892078247),(315,846779546028302490),(321,18777536180872798403319732708191551492),(323,1369121227842879528),(324,1369155862660497452),(330,131955623452775),(333,1080961229026328744),(353,69825901043767),(354,2039825),(363,14462675240287337824262),(377,1040435979809628329),(386,1121522765751025850),(390,9445854489604351402137),(400,918838790138970266),(404,104465954168985),(405,418867204697006109),(415,8892389109850718036131),(417,13691756725),(418,102816619372694),(444,17114652855),(445,15121510078609214046209153087049875460),(447,141299929243814),(450,188181697009966716149051817988),(451,7248552027),(452,1450097),(460,7584178250),(461,569483248557709473859642834972),(467,12819267636),(468,7969853728537095381128),(474,1459208065542299714),(477,3431364644477501472797),(478,112163609419970),(479,116561924366530),(480,116561924391109),(485,8523751527),(486,127007888842902),(496,1035941177416278210),(498,1144046262184312928),(503,193137688850243785514731831302),(504,5167816745),(506,360328106927792153),(508,7822347335440394338450),(509,810733705035440277),(510,9445818460807668277424),(513,128107333427397),(514,8080601756871784095918),(518,1035941177416073374),(527,990912327632511148),(537,1486240109874995269),(539,1153025970560802971),(543,1008898684031033397),(558,56631426162767),(559,544968543952085028),(561,17946565859419652979909175943893221380),(569,571987942693027871),(571,69825498677327),(573,7584096333),(575,12396644407632502292552),(576,12396716465226540220488),(577,12396716473473078771788),(578,65289632134584929007206536),(585,633898146602654643219580125360),(586,131955422748872),(587,1080987069898670284),(588,1080987069898670280),(590,14647124667723489001476),(591,1801489334542024722),(625,6715425557287482589209),(630,544969643463712790),(634,14315015703909229527044),(649,8892398125847408255189),(650,2190737946165549080383980099043332),(651,6912884786),(659,237713202851774099552966148102),(662,1153045213625163936),(663,8670811977944700608610),(666,436900847075713049),(669,5192893615759762731686945428414600),(670,14942204997467551956996),(683,58830784684073),(695,6913015815),(696,123159933780061),(698,846776247090700436),(707,9445854489604955381913),(711,16108044380),(713,136904768757913),(724,59380809392202),(733,139654084772070),(740,126456052408487),(741,16107864173),(742,1368167),(760,7181082669),(761,32439150133274),(764,5152326321881675633140641572356259),(771,905332388967727250),(775,6862999526923884249145),(778,1008926727282729114),(779,8892398120349514530976),(781,106663500783767),(782,9445588746436856774809),(796,111612108456087),(807,113261375856791),(809,139654084591719),(810,17114800353),(820,14351864145614343290884),(821,65289410679062857581273236),(822,1582191371073917402547305542893572),(823,14496096279),(824,14647012050793696116740),(825,98959805005829),(826,14794631044877875544068),(827,15089787958356128956422),(828,3252489),(829,118760276246674),(830,17047388351),(831,14610163604140780027908),(832,14794640053176776130566),(833,3431364644477501587485),(834,1787978535659913234),(835,117572721867396811904385030),(836,14351918195407746891782),(837,30789882757149),(838,1121528812863561912),(839,1153045214430625949),(840,8523489359),(841,3252501),(843,15704367109),(844,9150157052351189786665),(845,119860995391585),(846,3219739),(848,72845197051658138817970329),(851,3219749),(852,1541591888941272553707278082113540),(855,14497013919),(856,3219755),(859,62129655488589),(863,8302007703607811686536),(864,188185324230183448801647394820),(865,3187007),(866,118761148981398),(868,136902688039074),(869,1058466322647072955),(870,3219781),(871,3252549),(872,9445818463007429746864),(873,824257698123431988),(874,9445854480807251869865),(875,56631426179139),(876,5503361059),(877,3187019),(878,3318091),(883,3219805),(884,1117025214377279707),(886,121510733389978),(887,136904634359958),(888,237712598388855283939478208516),(889,109958746873863),(890,9408825872575444041887),(891,9445746379021354344601),(892,1053948976305422442),(893,120410282221722),(894,1085496716638314654),(895,9445579743636118282393),(896,14698537146),(897,13825794206),(898,131957100691615),(899,70124486727690471777525896),(900,1080992565509857332),(901,884741),(902,1153045214161797213),(903,1153054010859135129),(904,8892344074404938457248),(906,17181958303),(908,6577299529),(910,56631426277455),(912,1058450378587496602),(913,17181958327),(914,126455112851618),(916,8523227183),(918,59380540481577),(920,9445818456959310536905),(922,7010609525906256240800),(924,9372026982010700906678),(926,59928887050277),(928,16108044509),(930,38387564146785137413111812),(931,434221),(932,8560194570494699405465),(933,1058466322244468931),(936,128658296160306),(938,112162871140533),(941,1062978718233223331),(944,104465954168979),(945,16712073328),(947,9371981917425580884038),(949,16108044397),(951,7248633924),(953,8560329686730864517286),(955,139653681233988),(957,139653681234029),(959,70125667485961969869537416),(961,1148541614534819993),(963,14497210569),(965,8855491124152260690022),(967,855785096552505513),(969,123160000889029),(971,113812608139410),(974,4381525416582647063610353536655496),(976,113261375897751),(978,140754602746007),(980,102265051635863),(982,131953878474810),(984,131957301944492),(987,819738703185780789),(1021,7379517383580169338937),(1073,14462598659850004201478),(1074,123160135106733),(1075,15503917257),(1076,8523309111),(1077,104466155479194),(1078,129207382008015),(1079,252230719546564633),(1080,1541626551262151142884897198227460),(1081,1062978719374139562),(1082,14499483139698522718212),(1083,1582216129875072045039775274549252),(1084,120960977428627),(1085,111063963557957),(1086,65289410679062857581273238),(1087,13356228766),(1088,876618),(1089,1153024870512320663),(1090,1121523314097201315),(1091,7584178218),(1092,140203236319390),(1093,2711877),(1094,6044420523312590522178867751460883),(1095,69825498406943),(1096,7248601124),(1097,126455917600820),(1098,2693476858882863341588),(1099,1153045213625262240),(1100,1148541613997891744),(1101,2693463348083981230100),(1102,127008089948313),(1103,127007083274406),(1104,121510263562434),(1105,6912770084),(1106,6577430605),(1107,56631426146377),(1108,6510305340),(1109,9187564043772244574344),(1110,123709756711066),(1111,986399381552087186),(1112,129207314702490),(1113,15503515798),(1114,128656552321218),(1115,104465886945446),(1116,15101239446),(1117,104465887043734),(1118,140200283381914),(1119,1040432681274646678),(1120,837761893560393765),(1121,129207314800794),(1122,9445818437715440771232),(1123,7584145444),(1124,127007083143318),(1125,8523620431),(1126,1486237360290619461),(1127,188180185188519328770460614660),(1128,102816686727318),(1129,843814),(1130,6912786470),(1131,843846),(1132,1884165),(1133,14295834774),(1134,252231819259576340),(1135,925788),(1136,1035941177416278213),(1137,120960977633477),(1138,34088820318234),(1139,1080992565913092188),(1140,1053963822665654466),(1141,876636),(1142,1153018272368549949),(1143,15503892681),(1144,102266796671027),(1145,120410080755863),(1146,14315015698961427202052),(1147,11208024162),(1148,855787295844130979),(1149,2039860),(1150,9150395774467387613225),(1151,8523669551),(1152,7584178244),(1153,876604),(1154,56629546901545),(1155,7181402172),(1156,846779546565255325),(1157,1794155),(1158,508966138030923824),(1159,62129655521353),(1161,7181082665),(1162,1044962120432017571),(1163,252230719546662932),(1164,1035948325315608762),(1165,1548380),(1166,123707340300424),(1167,2693476858883266084889),(1168,16711950534),(1169,56631425949737),(1170,120407194763411),(1171,53882177077267),(1172,7181492294),(1173,9150666052577101668520),(1174,70126220762172394527023240),(1175,6174498869),(1176,17114800315),(1178,1941596),(1179,1053937981860438183),(1180,104465886994601),(1181,1810492),(1182,65289410679062857379946644),(1183,8634062628077853696147),(1184,954863185084268603),(1185,14610172612439680614406),(1186,7584178212),(1187,8855473089958380716100),(1188,1769543),(1189,252231819058356271),(1190,69825498374175),(1191,1564799),(1192,7010609521507941220505),(1193,104465886945319),(1194,1040438728521400472),(1195,925776),(1196,15705137349),(1197,6510329885),(1199,13355507810),(1200,6174449693),(1201,270248416993779748),(1202,123156108107928),(1203,12282224793),(1204,15705358435),(1205,954865387798782015),(1206,7181492262),(1208,1040435979809480854),(1209,571990141984759834),(1210,127006345191593),(1211,1040435979876753577),(1212,11953976590309819449348),(1213,1548401),(1214,1548396),(1215,8302021225953847664790),(1216,306275564543836180),(1217,129205234262191),(1218,7584096347),(1219,1144046259230531642),(1220,15101141190),(1221,11745394851),(1222,8523620443),(1223,1080962875139088436),(1224,6509994013),(1225,4464440855001540362265),(1226,13490503833),(1227,15503794329),(1228,9371954898027645567028),(1229,188188649182078809048271159300),(1230,15705210940),(1231,15705211069),(1232,1044962120431952041),(1233,2271830445472209030954462866440196),(1234,128655075156022),(1235,132506655031402),(1236,990912327766794394),(1237,819747501359702073),(1238,1117015867520909405),(1239,279255616248537126),(1240,819754099503210553),(1241,7010591510957654343704),(1242,140202363084890),(1243,6510329873),(1244,98966449619093),(1246,6936804533563641110676),(1247,104465954168855),(1248,21103076649220553042591711637287256068),(1249,571989592027619350),(1250,8855491120852114440298),(1251,58830784749609),(1252,53882177216562),(1253,14497013913),(1254,14295687321),(1255,1825622385347197452350347825774596),(1256,66196289524728113816305811),(1257,12752183449),(1258,59378191736873),(1259,66524413337641),(1260,1342130966160039973),(1261,136355146301539),(1262,66524010586129),(1263,49515893021059882311932294552961187875),(1264,16711606425),(1265,15503794326),(1266,128654940856372),(1267,8892344074404938490016),(1268,102816686727321),(1269,106663500832919),(1270,219908366032931),(1271,794701),(1272,1053941280126369860),(1273,17047691390),(1274,15033368672),(1275,38386826277023841251713074),(1276,483373),(1277,2576106208444534735195751757955076),(1278,6912581673),(1279,855785096552505507),(1280,252230718942658568),(1281,30789882683399),(1282,76775645036649805514342503),(1283,16711999689),(1284,7583785013),(1285,77380144848943669944123561),(1286,8523571279),(1287,9187491959788853690504),(1288,7583670313),(1289,13624737989),(1290,927843789497942074),(1291,7583735853),(1292,7583785005),(1293,6174498845),(1294,6510043165),(1295,14315182361286778421252),(1296,2292152469156490527147413066530820),(1297,15503990985),(1298,9445746380121671336095),(1299,876580),(1300,91882494613610099357548552),(1301,8523309103),(1302,925713),(1303,62129588052009),(1304,1153045214430691481),(1305,986391685037899923),(1306,1035932929870848162),(1307,270246767524782099),(1308,123709890928812),(1309,9372026955621683495024),(1310,129207382008003),(1311,140200350539951),(1312,17114603710),(1314,15101239494),(1315,9187514497582629454006),(1317,1148521271623344298),(1318,172882219323493333971586247416082400854020),(1319,77380107905920325006196896),(1320,927845989125177494),(1321,837759151493054619),(1322,1751954682080706564),(1323,59380205002793),(1324,9445746380121402900633),(1326,12550856857),(1327,8523276335),(1328,103915929772194),(1329,7248240693),(1330,17114603707),(1331,13490135190),(1332,131953275011240),(1333,17114603679),(1334,104466155479210),(1335,1058466321707524255),(1336,70124486750212318741995656),(1338,136902218104978),(1340,56826413176181623748255826),(1341,405634195730033641538971163176512285605923),(1342,7181443163),(1343,990909029500354708),(1344,117570471166459235906142212),(1345,2287648496959042609177),(1347,4899495972),(1348,463901551501918253),(1349,878300893853974677),(1350,7248601156),(1352,269893900405549592242462785540),(1353,13691756731),(1354,8892380105951005048992),(1355,15454121343415196740905966772840087556),(1356,1058466873409495212),(1357,77380439929292655125037225),(1358,56826302738952798155849876),(1359,65289373785574160406356118),(1360,941365035351441603),(1361,1040432130445000854),(1362,1040440927007817886),(1364,132506654589079),(1365,127006949236919),(1366,113262516953269),(1367,13289054355),(1369,8560329682882506596518),(1370,132506654793897),(1371,103366643867802),(1372,127005875314838),(1373,12282282143),(1374,1044962120969011358),(1375,127006948999314),(1376,127007083389097),(1378,14295883977),(1379,8892371076208338976904),(1380,9445561728687853133984),(1381,7584104484),(1383,118477608298068373619736582),(1384,1085491219751633049),(1385,112712626946228),(1386,102815747006615),(1388,237712598388877801937615060996),(1389,8855491096660711178348),(1390,1153054010859290825),(1391,132506252443849),(1392,132506252288153),(1395,102265185853589),(1397,1144046262184001594),(1399,70730425426562726790709301),(1400,927846539149467806),(1401,1148531167496462499),(1402,8523323606392395554974),(1403,1144046262451945540),(1404,71335294173754012357468323),(1405,1144050660901961848),(1406,16108044348),(1407,4381461043700678010813453266247816),(1409,584364524697841972512619298978),(1410,7181131829),(1411,9371765743541136859193),(1412,837768498012176421),(1413,123709890977964),(1414,136902486704283),(1417,8080646792868259119260),(1418,1144028117624897718),(1419,9371954898027645567102),(1420,1116994974249844828),(1421,113262516879511),(1423,8707723493685574607012),(1424,7600896323567142273179),(1425,120410282213573),(1427,128655074820150),(1431,8892344074404938457247),(1432,1008905279826034747),(1433,1080963974650716214),(1434,1080990366889836646),(1435,986394981894971547),(1437,1058441031329284259),(1438,594266231623147861246057267220),(1442,986400480124199067),(1443,737844302162181460226912567322),(1444,10404369016175146000402),(1445,851282596235452572),(1446,8670897547437199876254),(1447,1062952328142102692),(1448,13288857755),(1449,106663500800151),(1452,927842140230459543),(1454,1040435979876753583),(1455,9372026979811878781074),(1456,21103583714416332946942206356913963012),(1457,1058450378587398298),(1458,9372026982010902036626),(1459,990912327766728876),(1461,855787295844212909),(1462,1116985074618114085),(1463,116560313516069),(1464,954863184681312297),(1465,128655343591482),(1466,8892186430823579590816),(1467,9445588753035134697647),(1468,986399931912011934),(1469,132506252345497),(1470,120409275457690),(1471,120409275457683),(1473,111064164892867),(1474,120410818838682),(1475,130304880107693),(1476,112162736890010),(1477,6863008542919232012345),(1478,810731503931039785),(1479,34088820318250),(1481,954863188641259577),(1482,1080966177365155952),(1484,1085491219281576092),(1485,927842690590482582),(1486,53332488618013),(1487,110514274582674),(1489,680074332206211080),(1490,14295834822),(1491,103366643867818),(1492,15705268436),(1493,104465887043750),(1494,572010485298888735),(1496,680074332206211092),(1498,6912598057),(1499,831929559901807478700528697376),(1502,1085496717510992059),(1503,108864671596690)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456873,get4 s2456873 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456873 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfa019c01b0065 0xd7c5bb46eb82ee 0x236020808c9223 0x2742499c70b12f1) (w 0x199429d495d826e 0xa0e51682828a77 0x27ea28ac70b0a29 0xd04484496f936e)) (q (w 0x118e01584628683 0x16f62de81b71121 0xfe600b801b07f1 0x136618584d90d19) (w 0x14ee184853b0029 0x1ec2346c3090da9 0x10a420246d590ca 0x4d45b180910dea))) (q (q (w 0x8fa484c3770deb 0x194c417425584aa 0x6457986f48ca7 0x3ac06146f58bd6) (w 0xcfc3aa497981a2 0x175400c81350646 0x26fa19fc23b0bae 0x114c1e0475586ba)) (q (w 0x260c12d81c888a7 0x2a427b45f98bf2 0x12bc25883ab1307 0x1e3e1b7878e936f) (w 0x13c23c5ca050f15 0x2a4474c4f711d2 0x12c40c089829377 0xf4c4dd4983895e)))) (q (q (q (w 0x26ee25784b1136e 0x1e824dfcb0d09ed 0x16cc3f849d181f6 0x9de13b832293f7) (w 0xa3e14781e5043d 0x198414c85890c3d 0x114422a874b0b76 0x13bc097851b089a)) (q (w 0x9421283d909ee 0xb443c781990112 0x234407d835d0ec2 0x1d6c392402585f6) (w 0x1c42118a9908aa 0x27fc00c41998d96 0x113626386c90f0e 0x1e2c330899f071d))) (q (q (w 0xb440cc8b7d12ca 0xca446880fb089a 0x96012835d05f6 0x13dc37784290085) (w 0x10320ccc51b025e 0x4dc1b0835f1186 0x111c190444d96fe 0x4d40458405047e)) (q (w 0x291a190c0930122 0x2ef402341998332 0x6660cc8423137e 0x2c340fb801104ed) (w 0x17540e483e10352 0x664010823b067e 0x194c5238865089a 0x25720ccc173004a))))) (q (q (q (q (w 0x19ec05e8b7f06be 0x2e1c0e4898a867f 0x18ac019835f0bf2 0xf3c19f823b15aa) (w 0x131c25784b107a6 0x3f2019c19902e6 0xcfc5be801d06c2 0x12c43c389b70152)) (q (w 0x664263803309b2 0x11c5df4033804a 0xcfe019878a8333 0xff431b899f1221) (w 0x146c1ec801b0522 0x2df40cc812f161a 0x291c4328b7f0642 0xcc012833f0cc2))) (q (q (w 0x4dc0088a32825f 0x2de41ec89be8023 0x103411f80110332 0xcc097836106be) (w 0x460128a4710ca 0x1cdc3b687a310ed 0x25a41118830825f 0x12ba19fc0330447)) (q (w 0x1bbc0c080fd0996 0x7dc0d4831b09ee 0x7419f836106be 0x219431581c90022) (w 0x460b98025148e 0xd7c11a897d0639 0x3043d0876b16be 0x136407983d3079e)))) (q (q (q (w 0x944dd84af0962 0x4600884c70066 0x96037806d0b9d 0xce3f7898f0fed) (w 0xc12008c0110609 0x4600880c19262 0x7de4058b331005 0xcfe3e083cb0f89)) (q (w 0x71a1fecb0b083d 0x161c028441f84ba 0x113632f85890a76 0x2a6222ac26d0639) (w 0x16ec36580710a12 0x4d40bd8b7c89b3 0x65423385468a77 0xd741af8983081a))) (q (q (w 0x2c2c549822f063a 0x14ec10681810a12 0xd7c26c422f8962 0x8bc3c3804f0f42) (w 0x2484258853b0cc6 0x30418280110986 0x8be23785788183 0x2682182c5e70031)) (q (w 0x9f42fb44678b06 0x11c55e44d98af2 0x29bc2f3801b0032 0x640cc453b96fe) (w 0x29bc2f385878036 0xc2410f45bb96fe 0x16ee2dd80c08bf3 0x2afc257863509b1)))))) (q (q (q (q (q (w 0x1b260608b7f0b76 0x8d418e832715f9 0x16ee2dd86c90bee 0xb440f787930f2d) (w 0x12dc26580fd05f6 0x16ec04983df095e 0x11a07ec0c116fe 0x13c409a8abd0756)) (q (w 0x11c2bc45bb89de 0x177400d4045808a 0x1142dd88650642 0x2dfc060857b0a76) (w 0x14ee09a8b7c8643 0x176c19085dd0032 0x2af207ec0c101fa 0x25740cc432190fe))) (q (q (w 0x10a428d827f02b6 0x3f427b84f1088e 0x28f436a88728d93 0x1b2409b831b0332) (w 0x3f41af85f701fa 0xc6c1b08af08637 0x1bb449f431b81fa 0x13dc1ef8b0c8d93)) (q (w 0xd7418d80c108da 0xd84190431b81fa 0x3f4060857b0d97 0x30418d85db0636) (w 0x4dc364887881fb 0x1142f3801a8637 0x29ba364c32116fe 0x1b2606086c906c2)))) (q (q (q (w 0x1b2407e85731241 0x29bc18245738182 0x3042b986cb0d93 0x293c0ba83048d97) (w 0x160436486330c6a 0x3f406085730d96 0x2a4c54d81c4860b 0xc841238663169e)) (q (w 0x142458584050122 0xc6c02385bb0756 0x3f406084d90c56 0x2d3c2fb4573860a) (w 0xc6c0e28b6507fa 0x15cc12385830c56 0x71607e83050182 0x87c31d83ff00a1))) (q (q (w 0x198c2c981c90612 0xc84139831d04b6 0x8d457a862b09b2 0x23a409a801903da) (w 0x96c48841ed8042 0x160c31986370392 0x4d400c8af503da 0xc14060862b11d2)) (q (w 0x7160e2802101fa 0x24411583210639 0x220c4bf41ed8af6 0xa5c0f6801b06c2) (w 0x16ec1fe85091526 0x197c2bd831b008a 0x30407e81c50ba2 0x6409a88e8808b))))) (q (q (q (q (w 0x174402280210bba 0x1f42022c0c1038a 0xf7c49041c5836a 0x3f4060804503db) (w 0x3f612a8324808b 0x3f2115c5dd0031 0x24c402242558122 0x11b41d58abc860b)) (q (w 0x7a417f8ab28637 0xeae1b5865085ff 0x10b4474806f0f51 0x2a4c18e43fd91e6) (w 0x13662d9885887ff 0x1be22b9c18b12a1 0x2cc4409457b9102 0x27142a6859a8b03))) (q (q (w 0x82413045bb8ed6 0x2222104c2930716 0x22e44568a4502ee 0x13bc20a85ba84c3) (w 0x23a2130c74104c2 0x176413046338266 0x2d2c1c942618bc6 0xdfc5254635871e)) (q (w 0x10542f085ba86ff 0x5dc31c45bb89de 0x13bc0c084f1096e 0x19422ddc5bb04c2) (w 0x18e61b186378cb6 0x19442ef836d0819 0x13e42c785e10cb6 0x28c22ddc2610b76)))) (q (q (q (w 0xdb431b46c9899e 0x84c2dd410f821e 0x2d2418b421384c2 0x18de2f582128b77) (w 0xd8c53785e90819 0x1b2e31b821304c2 0x28f427883e116a1 0x24642f4840d0942)) (q (w 0x18dc10982610d96 0x34c26884aa8427 0x76444588cc81a7 0x6c00c857a83b3) (w 0x25f451f42618bde 0x1dac23682610bea 0x13c443c8415026a 0x232130c74109de))) (q (q (w 0xc1c43e440d8036 0x17d647782128af7 0x17d43828ae714fd 0x1d0410984f104c2) (w 0x1294277895904c3 0x138c3da426184c2 0x118c54644e38f6e 0x18de0f280e88beb)) (q (w 0x35c37a87a90961 0x134406984ab011a 0x9842118a3d10da 0x23610984f109de) (w 0x13c404689b914fd 0x982046c62d0426 0x242420640d38bd6 0x98410985e90dea))))))) (q (q (q (q (q (q (w 0x134646b8b34881b 0x1b2e0498427115d 0x125c20483c309a1 0x84c206808f0d96) (w 0x178c25080d30a1a 0x5a047c261011a 0x12a404785e9124a 0x18b4130808d01a6)) (q (w 0x23e2f18260811b 0x12c2069cb451709 0x17ac278802302ee 0x23c2f484a50946) (w 0x2341dc83af04c2 0x17ac00b40238426 0x2b1425d84b101ee 0x8e01182610426))) (q (q (w 0x178c20786bf0b21 0x1e8400c8041008e 0x133425589b914d6 0x21b451e85eb0c52) (w 0x8c45682130a0e 0x178c4a3404184c2 0x19742a140478032 0xebc0238171011b)) (q (w 0x28f42f584cd0082 0x22b4109850710da 0x10631682610046 0x21e409985eb1641) (w 0x22b44368041025a 0x8e13080230a0e 0x15f437440418bc2 0x23e31c8022808f)))) (q (q (q (w 0x23c01185df021d 0x4143be40418082 0x3de47b821a811f 0x8e01185d30081) (w 0x211c3f68a2f0fad 0x97c0aa83468083 0xe341c98a930686 0x4b635381b8821f)) (q (w 0x181a099c2a50ea1 0x17bc4174155879e 0x242c42341718046 0x181c40f42138bd6) (w 0x15ac2ff83c308fa 0x2dfc2f789690ed6 0x8c2f581710122 0x215a0b8c21306ea))) (q (q (w 0x17ac0b882139216 0x1944381827906fe 0x17841ba8091012a 0xe7c22d841882e3) (w 0x17fc49486db0a02 0x16c450f863f0b52 0x1e54416882f1062 0x17bc40784dd0e4e)) (q (w 0x1784109802302e2 0x7c0aa41718bd6 0x84e0f1822e82ab 0x2ea2130c2250b41) (w 0xb843f943758046 0x68c0fc437f900e 0xa0c354439f8e92 0x16e4463811514c6))))) (q (q (q (q (w 0x584469847b1432 0x203c1fc8833143a 0x1c9c3ca875f105a 0xee600b85868507) (w 0x299a1fcc5e306e9 0xa0c417440d81e6 0xee448483f90ba6 0x5c61ba802302e2)) (q (w 0xd8c11142838bda 0x5c42f480230506 0x88e46f88328047 0x8e011870102e1) (w 0x8a0b8c18b0c39 0xdcc32842838cba 0x116e0938b4687f3 0x12dc27b84c10301))) (q (q (w 0xee40bd81790962 0x178c01186510756 0xdd42f483750506 0x98646682608047) (w 0x1bc2141c64f0961 0xcd4313867f093a 0x23ac48188a5055a 0x289c0d785f10a9a)) (q (w 0xa8c06382b686eb 0x26f403943ab85d6 0x64422584a18686 0x1343358411081e) (w 0x2641c544a3860e 0x254048828d043e 0xe2c16781f88133 0x190a04cc099043e)))) (q (q (q (w 0xa3410f44a58ae2 0x1cd403944a983ce 0x103c22584d18686 0x19ac1e880d50822) (w 0x3ac0bd818b0116 0xc1c026892d0992 0x11a4208408b8b0a 0x12a404587a107aa)) (q (w 0x1324183804d0b0a 0x1cc14980988117 0x26605e83b70686 0x1c1c00c83d30efd) (w 0x103a075c021037a 0x3ac05e8099079e 0x13406c80d50212 0x26604584c9060e))) (q (q (w 0x1d240de80ef173d 0x36626484a3051a 0x128c06c83d30f41 0x26607984c90132) (w 0x1e8201bc023006d 0x6f40a780d98f0e 0x13441db80bd01d7 0xc1c026866b01aa)) (q (w 0x53a05ec0f30992 0x12841db8043037a 0x4240c887870f42 0x1324183804d017a) (w 0x10a05ec0f301de 0x42426840eb81d6 0x12820bdc30701aa 0xc1c0bd866b0322)))))) (q (q (q (q (q (w 0xf3c2058aa10992 0xc1c02680bd01d6 0x2f607980ef0992 0xeb42218465085d) (w 0x35449e417b8806 0x2c7c0fc43d1860e 0xd0c03981c10482 0xf3c0bd840b076e)) (q (w 0x163401b804d0042 0x3d4316808b0132 0x91c07584c907a2 0x3bc2c58307009a) (w 0x2f4264809901e6 0x3661b580d881d7 0x1cc02183b70909 0xce419182330476))) (q (q (w 0x5ee3d0837d07a6 0x10c1db84211705 0x85c12081bd00e6 0x3640bd828d04f6) (w 0x4ec07a8307009a 0x163401b84c907a2 0x3cc077808b0132 0x62045c0bd01d6)) (q (w 0x1b1204cc1bd029e 0xf3c33d40bd8116 0x62c05e8099096a 0x13408c857b01a2) (w 0x87a045c08b060e 0x266183804d073e 0x71a045c4c90115 0xc1c563874903c6)))) (q (q (q (w 0x2f6026808b0532 0x96c10484c90751 0x62c05e825d04a6 0xa6456387490112) (w 0x22602683070952 0x87c10e8293038d 0x3662c182fe817b 0x19b2075c55b0c4d)) (q (w 0x20f208cc3c5078e 0x8c3d7414f8b66 0x174c41e417b8f32 0x1a320e0c023107e) (w 0x2aa2104c66309a6 0x906464821d81e6 0x3cc077822b0085 0x3be2c488aa8087))) (q (q (w 0x6400d801714e9 0x66264857a802f 0x190200dc5b70c7d 0xc1c462422b8666) (w 0xf40c2875684a7 0x51c467427b8076 0x6bc005802f0566 0x2b3c541886285ff)) (q (w 0x17fc30084751296 0xbd4194439f854a 0x946128829a8753 0x1f2a1dbcaef162d) (w 0xee21e8c7e3120a 0xe421eac5dd0bb6 0xeb2201ca9306c2 0x2ab41794421957e))))) (q (q (q (q (w 0x15fc14c8218885f 0x20f44a2883e8887 0x108621081988897 0xc82232c739071d) (w 0x17da0bac175162a 0xe341468207045e 0xee20bac46502ea 0x15d4210422f86c2)) (q (w 0x5e60bc89788843 0x1794232c5e70771 0xe2c2108179090b 0x12b408e41798602) (w 0x81c10785790226 0x22c22981790422 0x128422482bf0c5a 0x1212012c301004a))) (q (q (w 0xc72012c0250316 0x78c0d4417986c2 0x34415e83ad0332 0x22c22985a30b4a) (w 0xf74103c0250c5a 0x84607984b0841f 0x84426285710445 0x1ec427783df046e)) (q (w 0x6f40d482570b4e 0x81c107819903c6 0x96316802501a2 0xc7a0d4c51d1059) (w 0xee419c83610262 0x217a103cabf07be 0xf74257420f972a 0xdb41b583b8846f)))) (q (q (q (w 0xaf62aa89c884af 0xc8a210c6650d1d 0x171454b44498476 0x4a4320864311fe) (w 0x128e2908a2088a7 0x1c82254ca93063d 0xbdc46844ad86de 0x117622e85fe89a3)) (q (w 0x134e2ea85d70771 0x41408380ad0199 0xe54138829a815b 0x48418a40cd871e) (w 0x9c61488ac88243 0x65424484c50a91 0x6543888a9e8aab 0x15ee1a283468ab7))) (q (q (w 0x1354029811302b2 0xe3c1c982590ab6 0x15541dc836701e2 0x15ea089c19504e2) (w 0x1ecc0ca839304b2 0x192c3f0455582ba 0x44c2aa834906d2 0x24bc3e745558f66)) (q (w 0x1f2c2aa838f06ba 0x1ecc0ca811309f2 0x1f3a089c7b301ea 0xda41ae87e10362) (w 0x96413782d10aab 0x44c2aa8393071e 0x44e3d981950f96 0xe2c5b584550535)))))))) (q (q (q (q (q (q (q (w 0x19942aa89b284df 0xb6c4d882eb0226 0x16cc3ed41138f96 0x1f2c17589b28537) (w 0x11564d8835d05b6 0x1f3c0b3836913a5 0xbac3d989b108aa 0xe4a089c1130f96)) (q (w 0x19941ca436986d6 0x14942194455832a 0x89435a86dd0106 0xdb41c8408388c2) (w 0x30e0618198844b 0x20aa219c96b106d 0x24c4aa41a98352 0x78c44f45558bee))) (q (q (w 0x17a42f583b88ab7 0xdde1bb83b88af7 0x17dc13980510bf1 0x3042c1821303c6) (w 0x66444283d70046 0x7a42aa42138182 0x160c55f84670af2 0x30410980230042)) (q (w 0x5d653081748427 0x9ce00f80930c65 0xee4552846d137d 0x239a139c01d04e6) (w 0x11b458684f309f2 0x8c060804507be 0x30406c827288cf 0x71a139c28d0426)))) (q (q (q (w 0x2c3402882210c2a 0xf7c50381ed155e 0x7431580c10b06 0x7b613983090426) (w 0x14406c81750441 0xc242c186630412 0xc840cb838a82eb 0x71c03680df124a)) (q (w 0x18ac060858314c2 0x14206fc309003a 0x7b406f8221140e 0x114184827302ea) (w 0x18ac06085830046 0x13c206fc213003a 0x1440778577161a 0x160c26184c702ae))) (q (q (w 0xa643308309002a 0x37e06f80c101b2 0x12c423383dd07f9 0x18ac00a80d9095e) (w 0x30401180450996 0x124a022c62901be 0x37e20f81c700e2 0x55e428829d0a2d)) (q (w 0xd9c2bc82cf1545 0xd8c1c741759556 0x74c16e8a00832f 0x65426a8540838f) (w 0xf4c26484b483db 0x7600e813a8413 0x37209dc01f0275 0x2ac0cc401f803e))))) (q (q (q (q (w 0x37609b81988157 0x662068c0d10331 0x3e40cc40cf819e 0x4c6098819881f3) (w 0x95209bc0231369 0x8c41b41318262 0x84e2a5845c8333 0x3da032c02300c9)) (q (w 0x13144e540f78a96 0x9ce290853484ab 0x218c47f85d11029 0x70440e847704e6) (w 0x21d43d688170eb2 0x1d1c2e1871f1322 0x18fc47585b90f1a 0x204c407862d0fca))) (q (q (w 0x26342e9881c8383 0x18fc40b87ad0382 0x1ee20e0c81311d6 0x203c3fc81c1139a) (w 0x7ac0f287248383 0x28f45a680f883cb 0x1b401183b70392 0xb6417b84f10f52)) (q (w 0x25404881e505a2 0x72640a854b0fca 0x1d6422c803510c5 0x796011881d0f1a) (w 0x28540b088cb10c5 0x205447f81c903ca 0x1d1c43a881d0eb2 0x1c7c3f280231026)))) (q (q (q (w 0xf7459b41c98f1a 0x79607d84b712e2 0x13c40f2846d1429 0x242c40b41e589de) (w 0x18b40e481e50bce 0x8c4a7881c8393 0x140428188110392 0x203c0e084f909f6)) (q (w 0x203a0e0c8130ff2 0x79640d81c98c52 0x150a0f5c12916c1 0x29ac50a42738972) (w 0x95c32843218bda 0x65417c8392876f 0x107e4e587f887fb 0x1dca22ec1930f51))) (q (q (w 0x119e0f4897505ee 0x203a190c5ef0641 0x12ee43384938976 0x20641dbc65b076d) (w 0x204440984fb11be 0x131e24987870046 0x12bc258865d0f49 0x203a249c493098e)) (q (w 0x63c2a344c78c5a 0xdd440b84d30a2f 0x1d644c386650922 0x1304294871f0f1a) (w 0x205424984c70fca 0x199412945358976 0x131c3f24253832a 0x140c5ce44c78e8e)))))) (q (q (q (q (q (w 0x1b9424084c710ea 0x253446588630cee 0x1d641e5812911fe 0x204c0e0871f0f1a) (w 0xf8c249881d0a6a 0x1902249c4bb102a 0x152c31388c7055a 0x131e0b084d28977)) (q (w 0x12ac1d584cf0f71 0xebc33f80c50ce2 0x153c4ea8a17056e 0x6d452b86230aa2) (w 0x1c7c3c6875905d2 0x107a29ac1c91036 0x12ac06282b705c2 0x19c41d587b9099e))) (q (q (w 0xebc31185510cfe 0x2a1c2b38563142e 0x1eb438f878d0eb2 0x206c249880d1032) (w 0x107e31687e50392 0x11cc2ff84751499 0x203438f878d0eb2 0x11d631687e50926)) (q (w 0xd2432684e10175 0x1fe455c897501c2 0x2954190881d08ea 0x19fc47a849d0c4e) (w 0x6bc15782ad0562 0x1f3c20f8a170c82 0x1d6440c87ad0a6a 0x18b43f2871f0f1a)))) (q (q (q (w 0x204c27f84fd09f2 0x133c25540bb89f6 0xeac06287b9055b 0x188c52a83af056e) (w 0x1c7c3ac8a5713aa 0x2a02190c1c91036 0x18f415d82b30162 0x1f3c5848a870642)) (q (w 0x18b43f2871f0eb2 0x2c627c8493101a 0xdd440b85d10175 0x1f9438f878d0eb2) (w 0x2ee40784fb0c5a 0x25dc4b383651429 0x183c17087cf0ff2 0x72440d82db05d2))) (q (q (w 0xd9c50a42b38fca 0xcd41dd42bb86ca 0x2c41f888f50643 0x1c7c3c687cf1612) (w 0x2c631687e50e8e 0x159a15dc2bb12e9 0x52c31e86f1087a 0x17fc40c43bb88be)) (q (w 0x78c59d441f8bba 0x34c21484f1166e 0x10e420f8a1509de 0xacc05884310882) (w 0x107e31684f910da 0x107c37883350d05 0x1fe447883bb0356 0x1d1c15980b10576))))) (q (q (q (q (w 0x1d641ba881710da 0x18b43f2878d0e3e 0x204c40781c91036 0x2c627c80bb1022) (w 0x1a1a159c8cb0d11 0x23d4170829d08e6 0x14a44c885010382 0x8c40e87470162)) (q (w 0x1e343ac80bb1022 0x203c31687e50e3e 0x205a058c1c91036 0x2c447582310ba2) (w 0x23fc23982b28163 0x205c2e988188177 0x8c4088a7d130a 0x264447a80bb103a))) (q (q (w 0xb8414e87191512 0x1e343ac88130382 0x203431687e50e3e 0x152c0e4881b0926) (w 0x2ee40780b1102a 0x152c25c895f095d 0x2ec40780b1102a 0xa74170868a8163)) (q (w 0xb8414e84728177 0x61e0b181868383 0x1922118c77305a1 0x63c11242b38e3a) (w 0xaee1ef84ae844b 0x5dc09d43bb8972 0x5dc00e441f96a6 0x23444358177883e)))) (q (q (q (w 0xd061a082f106ba 0xe340c9829700e5 0x107e3328343071e 0x1362218c5b30f85) (w 0xa6c17382ed11f6 0x2ab41d4443d8862 0xd941b383b88753 0x124e2d9882488eb)) (q (w 0x136416e89e11349 0x10f414d89fb05d2 0x1e8c0f5884e887b 0x211a270c5b30b8a) (w 0x18b40a645358b66 0x1714097443d887a 0x3d445f45558b66 0xf741ef80428aef))) (q (q (w 0xbf617e85768087 0x3aa2bbc1bd0885 0x18a40a640eb854e 0x161e2d9884e8af3) (w 0x5322c6c6d10bf5 0x53c4c685350972 0x3ec4598aba8b43 0x13ba2d1c76b07aa)) (q (w 0x2254218446b88d6 0x169e0da82668b4b 0x32432181451135 0x17743b540c9866a) (w 0x16a6325877a828b 0x13a427383a3001d 0xcc40cf80e702da 0xc644d782c90c7a))))))) (q (q (q (q (q (q (w 0x48c04082a5062a 0x5841be8023029e 0x2dcc1a489a50b86 0x482007c5c50e6e) (w 0xee422c812f0662 0x170c011836d029e 0x73c2d485c50692 0xa942d9800f135e)) (q (w 0x5142d189a516e6 0x1dac2bf829b087a 0xd841ea400f8692 0x1daa007c76b001e) (w 0x17643bd40818bb6 0xe3c18185a481cf 0x190c1938143028e 0x155405d84ff13f6))) (q (q (w 0x14d4332818f14be 0x17643bd851d0a46 0x124c2d189a50b86 0x15fc14d843d0afa) (w 0x5840a7800f0ed6 0x19240a280810772 0x21aa040c76b01ce 0x14ec5b940bb826a)) (q (w 0x1dec007864b069e 0x168c4d280810046 0x1daa007c76b07aa 0x4d418f408187aa) (w 0x123c20140e786c2 0x4860c786650c22 0x187c14b8a390299 0x21a45b981210a8a)))) (q (q (q (w 0x63c3b586650b5a 0x20400785a3134a 0x3e3b585d90ef6 0x2ec2aa899113f5) (w 0x2dcc28f834906aa 0x53c43486490c96 0x26940b085c3131a 0x17643bd80810b46)) (q (w 0x3e00785350ed6 0x3c040c57909b1 0x2ee31484d8801f 0x892090ca390d91) (w 0xa5c2f083b91236 0x2b4424484f90242 0x1dac33286c9099e 0x9fc1c84123829a))) (q (q (w 0x1654321858d064e 0x3c318876b0b5a 0x51448d86f6828b 0x1b2414b84f90246) (w 0x6540a6870f0242 0x16a2090c76b0cca 0x21a45b941238692 0x1dec3b5848f1526)) (q (w 0x51449d8544828b 0xe4c19382f7134a 0xa6433281230722 0xcd42aa41458ed6) (w 0xc044d289fb06aa 0x190c193838d05ee 0x192c2d0853f09f2 0x19240a785230a4a))))) (q (q (q (q (w 0x170c2d6861f006e 0x1dec3328631001e 0x161a0b6c76b0532 0x13fc4b0419f801e) (w 0x2dcc17b878e839f 0x114c1ab8353134a 0xb263bd819f0d2e 0x6ac17b845f1349)) (q (w 0xa6413e821b043e 0x114c1648066843f 0x1dac10f8037029e 0xacc2b786310d2e) (w 0x3c4b4877b033e 0xbdc0e089a4843f 0xc9c19a838d09c2 0xacc2d987a3043e))) (q (q (w 0x1441dc89fb0ade 0x123c2488489014e 0x3c4b4869702da 0x1dec0908665033e) (w 0x5140c7876b0532 0x5162488a0a814f 0x107a053c123014d 0x155406489fb05e2)) (q (w 0x192c491816f134a 0x123c131827f0c92 0x170c2d6861f0b1a 0x67c159876b0cca) (w 0x10c400789690ef6 0xaa449340c98242 0x15408c852707de 0x192c2b5816f0aaa)))) (q (q (q (w 0x66c0e981d10c92 0x32414089930406 0x170c1f180490b2a 0x10c429486310d2e) (w 0xacc2b7829b0242 0x10f44b4877b033e 0x28e439840c9801e 0x15bc34b84e08247)) (q (w 0x5b60078969033e 0x5320cdc16f0c95 0x124c33281238246 0x87e3b580a70192) (w 0x15427f8a1b07dd 0x53c0cd81d102da 0x1924325856d1246 0x87c14b861f006e))) (q (q (w 0xacc06484930922 0x1dec053829b0ade 0x67c00789690b5a 0x29e3b586650c62) (w 0x32633282990289 0xee40c7852d0449 0x5162f086650bbe 0x12440a282970245)) (q (w 0x48e053876b0cca 0x80c0e987231349 0xa6414d843d0092 0x1dac05386650502) (w 0x48c09084310926 0x9cc0a64121833e 0x894193864309f2 0x4842ef83b9031e)))))) (q (q (q (q (q (w 0x1dac33280a70bc2 0x177c1db876a814f 0x268c29b41218ed6 0x1b845db412392b6) (w 0x14840f586890a06 0x48e47f88cb0246 0x7ac28181430c85 0x17143d1812302c6)) (q (w 0x170c3b585fd0b66 0x67c46583e30d2e 0x29c29a81210ef6 0x67c00789690ade) (w 0x3c4b488a68247 0xb940834145833e 0x15ac32583e907de 0x190c29c81470ade))) (q (q (w 0x13842818183143a 0x25a42b786970a42 0x16cc0a287a3001e 0x124c090877b11fe) (w 0x67c09180a70a6a 0x29e090877b0c92 0x534090c4bf095d 0x67c2b583c30862)) (q (w 0x2ec053800f12d2 0x1e9425740a7829a 0x2b1420683b88177 0x5161bb86508247) (w 0x2c6a0a6c35d05a1 0xc140e4414f84fe 0x2c446416d82ce 0x29c3b741838196)))) (q (q (q (w 0x80e2e888548337 0x7244198a0911f5 0x11210fc571060a 0x15c4008821f0ba2) (w 0x15c4315816d0023 0x212022c4c3097a 0xfdc255408588fa 0x1abc257820d15ce)) (q (w 0x5b645685070972 0xfdc10fc0d70955 0x22e410680a90f52 0x22b428384b9148a) (w 0x12e4283854102da 0x666314819882db 0x83614285c11219 0x215205fc0bf10bd))) (q (q (w 0xdbc1dc4225951a 0x10aa13fc31d06e2 0x14a14dc5ab08da 0x5642a48a0f080e) (w 0x2b4c12c807302ba 0xc2c0ca8393071e 0x11ac25b415d8b26 0x96617b82d308ea)) (q (w 0x96e12d815900e5 0x41a14dc0210535 0xb4a083c143028e 0x17d2154cb5d16b2) (w 0x215446385bd0a96 0x1fdc1f187af079a 0x14bc05e42c98b72 0x231c2a580370356))))) (q (q (q (q (w 0x23bc42a40bd8ad2 0x153423140bd817a 0xd5e42d8af7144e 0x3840c281cb017a) (w 0x202c58387470592 0x1ebc026830713d2 0xf8c1c3884310c2 0x16e43fb8a63103a)) (q (w 0x1ebc1ab40bd90be 0x12a164c85f0b72 0x19fc2ff86790a62 0x237c32085010562) (w 0x1d0c17587470b72 0x7ec3fb83e30f5e 0x21542ad80648097 0x12c2b38891075e))) (q (q (w 0x1f244c887470592 0xe1c4218861017a 0x1fdc531881d07c6 0x266a025c85f0b72) (w 0x153c28185010666 0x158c2b3863f0c82 0x6d402587e080cb 0xf8c3d7874300ca)) (q (w 0x213442f85b90fee 0x2fc414404b8c5a 0x20dc42f85b90096 0xde2bf80368097) (w 0x19640582e30fc1 0x2f6038806d0a31 0x1e2205fca6b09a5 0x13944b984b90d5e)))) (q (q (q (w 0xac40b687988563 0x63c1cd854b0c4e 0x2fc3d784d30ba2 0x16402a8057061e) (w 0x1e5403c807700ea 0x25cc12c8788817f 0x13c4036811f0f52 0x13bc211830f01a6)) (q (w 0x1e640bd84d3065a 0x1e0405f879b09f6 0x190c27c80a713ae 0x298c2dc87a7065a) (w 0x1eaa05fc29f0f2a 0x2fe3ca80bf0c52 0x5744b182e70f75 0x541a48b6f0fa6))) (q (q (w 0x15c42728045062a 0xcb414f82ab061e 0x56419892f0cc2 0xf2c2a586271056) (w 0x1164178647053e 0x269a069c571125d 0x5441986270a9a 0x191c415829f1412)) (q (w 0x17444194015808a 0x3041968a09133a 0x66400ac629002a 0x11432a80d2808b) (w 0x563148015106e 0x16e442488a9107d 0x29a022c32d14c6 0x1140aeca630ba6))))))))) (q (q (q (q (q (q (q (q (w 0x6742f940458046 0x43a0b6c4e5093a 0x22e2087c38d15a6 0x2bf205dc4b90176) (w 0x666196815d0bd6 0x576196815d15f9 0x17a4158ca6b0771 0x1140cc815d0593)) (q (w 0x5762f582c8808b 0x1cf20ccc9d9171d 0x190c531829f02da 0x1ad40c1416d865a) (w 0xb2633a853d0d2a 0x52405387470b32 0x298c32182eb0882 0x282400a80bf10ba))) (q (q (w 0xcb415c802912c6 0x1d1c1644357853e 0x110401480bf053e 0xcb4321814914c6) (w 0x29c2cc832d0572 0x13d2164c29f14c6 0xbac063877514aa 0x5405f86270592)) (q (w 0x298c220802912c6 0xcb415c86430292 0x1d1c33a42c9853e 0x298c22080bf0d2a) (w 0x21021b7c32d0c86 0x13e408f84e509e2 0x12e435784d286ef 0x273c26e89ad06fb)))) (q (q (q (w 0x1ad41bb8b47001a 0x20d440487470a7a 0xdbc06582eb05be 0x29c2cc82c90166) (w 0xa44b18015017e 0x524531844106ae 0xa7c19682b90c86 0xa6433283fc8197)) (q (w 0x200412987b68573 0xaac174811305c2 0x1b4401880128593 0xee4028828e8027) (w 0xe4c087818f0192 0x1152087c29908ea 0x29a147c1950026 0xe6a1abca630baa))) (q (q (w 0x15742b7874f0afe 0xd4c34c89c106a2 0xbac43786f113ee 0xac00a80bf053e) (w 0x93419686430882 0x19fa1a8c0cb14c6 0x2db21b7c4ff02da 0x6d406543a3806e)) (q (w 0x2d1c27f8906876f 0x12741bd86b30cfe 0xaf42a586270e32 0x209c42981b7035e) (w 0xedc3ef858b0afe 0xa7c3ba83a31082 0xac00a80bf065a 0x1f40b6437b8196))))) (q (q (q (q (w 0x21bc1a886f10cfe 0xac05f829f05d6 0x93419686430882 0xdba03ec0cb14c6) (w 0x190c220802b017e 0x32c531824d065a 0xd4401b87bc86a3 0x5403e874d0f66)) (q (w 0x1f6294837b13ae 0x13940048b05168d 0x1ad429486f106a2 0x1574313824d0a7a) (w 0xcb43218a630882 0xa7c05f80cb0056 0x1edc087811286df 0xdee33282ab05b6))) (q (q (w 0x275c1bd832b06dd 0xd5c196830f0c86 0x126c093437b80fa 0x157434f86710c4e) (w 0x170c01586750cfe 0x86c38181610747 0x6ac2d680c900a2 0xede3ef82990eea)) (q (w 0x47c27e88ad1081 0x67412183b70c8a 0x20244b9834f171e 0x1f1c4378a37106a) (w 0x32c1ab807d06f6 0xcb414f80bf002a 0x13942a78626823f 0x47c33f86f10ce2)))) (q (q (q (w 0x67412183b70c8a 0x20244b9834f171e 0x14a4065802b017e 0x21bc3ba807d06ae) (w 0x1f1c196829f146e 0x43a08fc37b002a 0x47a087c66505ee 0x1f7c087880905be)) (q (w 0x1f41ab82ab061e 0x6d400a837b0f8e 0xddc5a3407d8196 0x157431381af1206) (w 0x212c4c8853d0d6a 0x93401580bf053e 0xcb432184410196 0x43e00a807d14c6))) (q (q (w 0x6bc5a3888f024d 0x14f4378869f0d6a 0xa7c175886f0cea 0x32c126802b017e) (w 0x298c19686430882 0x78407c8258823f 0x32c0d582f70432 0x28f421f80370532)) (q (w 0xcb432184f9014e 0x78600a807d14c6 0x189c0c180b3023d 0x14f42ae86950d6a) (w 0x1edc15a832b0cea 0xac05f829f03c2 0x190c22080cb049a 0x166426e810f065a)))))) (q (q (q (q (q (w 0x47a0f0ca63014e 0x47e1758a371206 0xd421abc32d0f7a 0x7841ab88a90eca) (w 0x1f6196807d021e 0x1dc43e28351023d 0x54196807d10ba 0x3d412c407d9412)) (q (w 0x1ad44818183167a 0x264433a853d0d2a 0x3fc01580bf053e 0x13e4065824d00fa) (w 0x298c19686430882 0xc3c02282ab1476 0x28243b88351107e 0x5244e68b3c821f))) (q (q (w 0x2fc14f88330de2 0x1104065824d0056 0xaac531832d0c86 0x1dc41a8810f1412) (w 0x116a087c07d1412 0x243b288a91206 0x662003c00700f6 0x2e4093807f02d2)) (q (w 0x1a7c14f8903168e 0xac29e86b50cea 0xcb43218441017e 0x260658a63049a) (w 0xc4c18b8353024d 0xd44004800b033a 0xdbc2ae8627000e 0x19d429e869f0d6a)))) (q (q (q (w 0x93401580bf053e 0xcb432184410196 0xca4164400794c6 0xcac18a82db0692) (w 0x43c00385030282 0x1f4196829f0c86 0x6541a48634800f 0x212c18a82db0cca)) (q (w 0x4f428181410656 0xcb414f82ab061e 0x1ee00a8a0910ba 0xbbc15a81390c4d) (w 0xa7c1a781b50aba 0x19d435e869501fe 0x2fc03e800700f6 0xcb43218441049a))) (q (q (w 0x1fe065802b14c6 0x15740b680090c4d 0x19fc00a8775053e 0x32c126802b017e) (w 0x298c19686430882 0x1ec03f8b8f033a 0x1f4065832d0c86 0x13940044007800e)) (q (w 0x32c5c788e5033a 0x1f2203dc32d0c86 0xbac58383490572 0x504195884d062a) (w 0xa7c1558643143a 0x217c00a8861065a 0x1f60228a09000e 0x1fe283866504e5))))) (q (q (q (q (w 0x29a05cc4cd0e21 0x13e432280f70406 0x199414c805104e6 0x324018871081ef) (w 0x2e207bc4b901ee 0x3da05cc0c90062 0x1c6443840f78356 0x43e42a854b057a)) (q (w 0x2e441480f70afe 0xac1c8807f1086 0x28dc33282990ef2 0x1fe12987c9106e) (w 0x15fc421810f1051 0x1de401580370b16 0x3de08c88d48173 0x78c0f38aa50965))) (q (q (w 0x61407080f710aa 0x12e407bc1cb0ef2 0x86c17b880b069a 0x6ac41480510442) (w 0xd2412982990056 0xebc255410f831e 0x191442a84f9151a 0x32426685ad07aa)) (q (w 0x1fc0c780b9021e 0x94c3e48a37106e 0xd240ce82690486 0x32c05f83150be6) (w 0x2824003885f002a 0xad4062807d008a 0x89203fc32d053e 0x12ac59783af07aa)))) (q (q (q (w 0x191427c8837099a 0x43e06280c90b5a 0x3dc322818f0e19 0x3941a583a30972) (w 0x72c4058185058e 0x20dc110821b05ee 0x1de401580ff00a2 0x43c41486650532)) (q (w 0x2bc0db80b90356 0x6bc19682b500fe 0x1c504885f00fa 0x2fc00a80450196) (w 0xb1c40540e5853e 0x8641a484750396 0x1f241838253051e 0x6dc0d780b901ca))) (q (q (w 0x199414c807d017e 0xa7c15a807f015e 0x6ac00a8a0910be 0x114003832d0196) (w 0x210c09280b880ff 0x239401b819d0486 0x11d41a4828f171e 0xbac58387c90572)) (q (w 0xaac332807f05b6 0x218406580bf053e 0x217c14c807d002a 0xde0228a09000e) (w 0x24005819d0b75 0x157434f862700f6 0x190c12684410cea 0xa7c42688a914c6))))))) (q (q (q (q (q (q (w 0x32c01580bf065a 0xdc03e8045000e 0x244eb87e08013 0x54022800710c2) (w 0x8840d180de800f 0xa642c480ef0c56 0x134a004c3090cc2 0x1ca41434015831e)) (q (w 0xb144ee87aa806f 0x1ee3168794808b 0x5da022c0450f0a 0x29c31f407d886e) (w 0x23e070808e80ff 0x1e2405cc9cd0f29 0x1e14175877d05c2 0x1d5408240cb80f6))) (q (q (w 0x2e43be80bf0f1a 0x1e14065809b013a 0x1143c082f700f6 0xa6418386a080f7) (w 0x2e8c46d87948173 0x1df4065809b013a 0x2fe02287810172 0x28405f86030f4d)) (q (w 0x177c0a2409f813e 0x12da05fc6590bc2 0xf0c25784bf011e 0x27405083f30f2a) (w 0x27c3c880cb0136 0x26e28889e6811f 0x1e9a04ec8ed0c81 0xe6a04fca2d0ba2)))) (q (q (q (w 0x72c04f80a191a6 0x1dc03c8055011e 0x27e02b805900ea 0x1e5445c8a7d0f35) (w 0x21c165817b01c2 0x1e24065878d054a 0x4bc04781cb00f6 0x1d403b807900aa)) (q (w 0x28206fc05700b2 0x15404781cb0bb2 0x16403a807700f2 0x28b43d387af00ae) (w 0x137c20287988143 0x19244408131082a 0x37c47585db07aa 0x78c0f38a2d0f4e))) (q (q (w 0x4bc050896d0f3e 0x1dc03c8055013e 0x72c02b805900ea 0x28604780450f02) (w 0x3843c28207096d 0xd2416382cd053a 0x37c03d87890142 0x25b43cf81e303ce)) (q (w 0x1e402a809f025e 0x15c02c807500ee 0x1143c081cb0196 0xb143d54045811e) (w 0xe443b4045808a 0x27aa013c045004e 0x15625b80a91162 0x1540b980d30391))))) (q (q (q (q (w 0x17941dc84af0986 0x36447d85e7110a 0x21440f40558c52 0x18a43b1882d1056) (w 0x130c3318a4e80af 0x15e02b8059831e 0x24ba004c44d0011 0x72431488fb0022)) (q (w 0x2402b830500b2 0x14402a83df0772 0x18ac2f189f30bce 0x2272008ca070c52) (w 0x462f380110996 0x235202ac4c50f05 0x1dc201fc03d007e 0x1bcc3b240578cc2))) (q (q (w 0xfc3b488670cc6 0x12f43af405780ae 0x160c186405780ae 0x1d3c16e82ca80b3) (w 0x1d5c3a9829d00b2 0xec4f084cb0c56 0xfc3b48057007a 0x1d4c1738a028077)) (q (w 0x1d3c01d874d0c56 0x130c487876480b3 0x4431d8771033e 0x18ac2c183090012) (w 0xec028875d00b2 0xfc3b48057140e 0xe417482008013 0x460048775007a)))) (q (q (q (w 0xee201cc0a7070d 0x6d4008403b8bc2 0x1d5c4e6874c8023 0x243ba82e105d6) (w 0x40413d40098ebe 0x1d3c00480070eb2 0x2601f87690022 0x243a9862d0ebd)) (q (w 0x18b404587d28013 0xf605e80cc8023 0xb8c01fc62d0ff9 0x14242a040118022) (w 0x4fc05a40578916 0x65a02cc3130632 0x9b412840758672 0x740688a9c80ef))) (q (q (w 0xe340c582970276 0x22f41b18075086e 0x196c01183030672 0x18b41eb865280eb) (w 0x37203cc9950046 0xd7c13b831d046a 0xce41e783d30772 0x2160c5899500f7)) (q (w 0x132408888e3081d 0x186c4d4840e811f 0x6fc259810d0f52 0x146c039808f057e) (w 0x132431683030686 0x434259408f8322 0x1324047848d0822 0x1d9a047c047010a)))))) (q (q (q (q (q (w 0x22c04fc0b110d2 0xf0c0428023007e 0x18c403c808f07ae 0x205448287ce80f3) (w 0x10242228b22810b 0x8c264809f0786 0x23e2468631008e 0x1024050c3c3013d)) (q (w 0xfc045808e816b 0x11445b3408f8482 0xce4073807b0812 0x18c4023848d011e) (w 0x1bea023c0710992 0x1bc25a8b130f52 0x34430d8116811f 0xf0c1eb809e8197))) (q (q (w 0x199c0668339011e 0x22c1818071008e 0x18c401184c9007e 0x39c03d404780f2) (w 0x22c1e183d7013e 0x12bc03cc023007e 0x11e02383430992 0x2c7c1b586130ccd)) (q (w 0xa2c0df838b072a 0x3cc06a83b900e6 0x1004065811b023a 0x18c44ca83cf07a6) (w 0x265203dc4c90606 0xd7c050408f87a6 0xe3404783b9132a 0xc0c2be82970c16)))) (q (q (q (w 0x23e0c5803f0116 0x23c050c92b1329 0xea047c08b0c62 0x23c25780a107a6) (w 0x1ec0c8818b00e6 0x1ee264808b0c62 0x4341c5828b14d1 0xdac1df84970826)) (q (w 0x12c41e983b90bc2 0xc0c257840d02aa 0x23e264862d0116 0xe3c1c582910ccd) (w 0x12c407983b906be 0x2863188303013e 0x42430d81bf057d 0x2840c880730962))) (q (q (w 0xf0c1eb83cf07a6 0x132401f808b0606 0x1ee4ca807b011e 0x4ca01dc5df0075) (w 0x20ba042c0850bd6 0x21431087d31246 0xee4191809f0786 0x1e1c43383c3003a)) (q (w 0xfc04584af081a 0x1bc023862d0992 0x45a042c1a500f6 0x70a047c18b01e6) (w 0x1ec038808b010a 0x2164c583b880f7 0x2140c580f30235 0x21408584b0810b))))) (q (q (q (q (w 0x26541e783d301a2 0x1324181807b057e 0x1ec19384a480f7 0x2d2023c62d008e) (w 0x132404584510b22 0x65424588990c62 0x122c2a0803f008e 0x1ee02381950992)) (q (w 0x22c181803d1461 0xf60ca84c90c5a 0x2bac04f866f1385 0xd0c01e865d106e) (w 0xfc008808b00f6 0x46023862d0992 0xf432e862d0ca5 0x11c57080110672))) (q (q (w 0xd0c03c89888023 0x654264801100ae 0x83a008c997008e 0x18fa01ec63f0b72) (w 0xf2c3ee400f801e 0x11447a403f8fb2 0x15e0228874808f 0x17a03cc0450cfd)) (q (w 0x11429e405f808a 0x216022867480f7 0x27e00480450d01 0x28602280090d11) (w 0x2d600480451285 0x336004804510c5 0x19c2069c0090cd1 0x244b740d98012)))) (q (q (q (w 0x24022824481bf 0x39e02286f081cb 0x3be02280091381 0x127207bc00905ad) (w 0x11454841098012 0x11400487448217 0x43e0048a54821b 0x44602280090a4d)) (q (w 0x1b0208bc04508c5 0x2406d4119808a 0x1141c240db808a 0x49602286a8823f) (w 0x49e022800906e9 0x4c60228009073d 0x4ce00480450945 0x20a09ec04505fd))) (q (q (w 0x7aa041c009008a 0xfba09fc0450012 0x2b62004c009008a 0x23f44044045808a) (w 0x21520a0c9b10fbe 0xb84402414591a6 0x39a0a4c8590fe2 0x5a612581558296)) (q (w 0x12c20b6c7290c01 0x1b6c023417b9762 0xf8401081f88307 0x47a010c0930122) (w 0x18a441541979296 0x67648987d48333 0x23441ae807d156d 0xa6c581407d85f6)))))))) (q (q (q (q (q (q (w 0x1c603882970466 0x5c20cfc2e9122d 0x16e4424417186da 0x69627c807e8347) (w 0x15920e1c15102ed 0xcc407741e1876a 0x7ae32b83f883cf 0x5dc1928275126d)) (q (w 0xb4c168833b067a 0x7e617d835d00fa 0x5dc5b184ad03e9 0x1f416982d1067a) (w 0x2dea03ec2fb06ba 0x46a100c3b90912 0x2e62078c18d01e2 0x2a542a380bd02b6))) (q (q (w 0xc2c2c98195023a 0x2f626b80c100a6 0xe3a00dc5010035 0x1bda060c38b0c32) (w 0x11d420f418d8532 0x80e178848f0912 0x9ba103c3070dfd 0xce41ae838f0cca)) (q (w 0x232112c19505ea 0x42a046c4c5032a 0x18fc32180df0876 0x1ff206fc95b0a66) (w 0x17bc158410b8c52 0x196c1fc42338bda 0x9060e1831c846b 0x295c08f8719022d)))) (q (q (q (w 0x90c48681168487 0xccc19a872b04ca 0x152c2b1854b1072 0x18b434d88388487) (w 0xb1a121c2430fd6 0x210a08ac115054e 0xa6422a4245817e 0x9460038810849b)) (q (w 0xb843ff82db13d2 0x66442082eb0f7a 0x158c157864084b3 0x96612c87ea84db) (w 0x9be2a582b3027d 0x20aa139c96516e9 0x96612c82758c5a 0x9de12588a501cd))) (q (q (w 0x9ee12582491325 0xa1e14c83010719 0x1fc4818169144d 0x153438c872b107a) (w 0x8be1af822e82d3 0x10d423081830831 0x60e2ce859f0ab2 0x5b402b80f70bfd)) (q (w 0x1cac324864b0d6e 0x5a60b4883c82db 0x220c1c2690305 0x271c325864902de) (w 0x9a62ab85530566 0x192c0b7826b0221 0x15ac1e382450c92 0x14a4003881112da))))) (q (q (q (q (w 0x20f42a982750fd6 0x9162ec85d31076 0x152c47f82b30221 0x5a2145c64b02de) (w 0x1924145883b0ba2 0x5a629482451086 0x9160b48adf1041 0xcec31f8071014d)) (q (w 0x1c408882b1472 0x208406482750fd6 0x1c612284f902d2 0x17c40aa4169926a) (w 0x20f4320883b0252 0x10840c7820b07aa 0x18240b484f90a8a 0x1cac33280710b5a))) (q (q (w 0x1c613a87eb0a52 0x285c320833502d9 0x20fc13a87eb0c7e 0xbe4154416980e2) (w 0x20fc2dc816882db 0x8cc421416980e2 0x6ec466424582d2 0x166c300821304ca)) (q (w 0x16f451785af1202 0x6ec0ae883c8377 0x210c13a87eb026e 0x20fc122883b02d2) (w 0x70c192407180e2 0x1a20b4c27f026f 0x43c56540698396 0x1d1c0da80470756)))) (q (q (q (w 0x66e0cd883c8377 0x19020a8c1510039 0x70e2dc8a8d0486 0xee32d87150075) (w 0x20fa0e1c0710385 0x22109c1c30076 0x254c3ea400984d6 0x4141f4804911aa)) (q (w 0x14dc2408a5d0f7a 0x19343ff834902d6 0x14844a681630dc6 0x27bc3a3813f00ae) (w 0x84c42189911196 0x1fac41c872b0386 0x944038825904ea 0x25d2082c2750fd6))) (q (q (w 0x210a0b1c5e508ea 0x6ec3de416b8c92 0x1ffc0808a5d0faa 0x1cac02b80cd14be) (w 0x232c4c880071022 0x1fac0cc8841142e 0x20e4421852104ea 0x41441d807102d6)) (q (w 0x5ae038883908f6 0x178c0b585d1107d 0x3320b5c1051076 0x6720ccc6490a3e) (w 0x25340cec7ff0202 0x15c00388110332 0x1cac41e801b0be2 0x9d43f5816b1322)))))) (q (q (q (q (q (w 0x1c441c81051076 0x6ec52f819c8377 0x41441d80071022 0x5ac41e82750fd6) (w 0x66c2a68116833b 0x16c450b890f0896 0x67442185d9107e 0x41441d816b107a)) (q (w 0x1c441c82750fd6 0x41615180d880e3 0x7e208bc9f310c1 0x7ac329866100fa) (w 0x247a03ec173060a 0x281c3dd881f05ce 0xbec0a681cb13c2 0x23ec3e98b6f00fa))) (q (q (w 0x1f631481730c56 0x4de0d3813711f1 0x17440b5c5cb070d 0xc14038882d105e) (w 0x6a4324419b8c52 0x28c41985d313e6 0x1f4c0cd862b0fd2 0x28e314830502e6)) (q (w 0x207c3dd8049038d 0x18ac02787e9017a 0x1f4c03e85690216 0x27cc31482950cbe) (w 0x2892027c0a30caa 0x1dc3208327045e 0x5c2e888330b72 0x13c41785e70bca)))) (q (q (q (w 0x5e203ec6290146 0x20cc2dc8641064e 0x1f400b86290ba2 0x13c41785e50bce) (w 0x5cc05186630c52 0x244c41840178c52 0x1f4c31587e9002e 0x1c200bc62902e6)) (q (w 0x147c099404f8046 0x72400388fa80fb 0x33c0614017802e 0xc740a883248147) (w 0x8fc0368176817b 0xe4422406d81fa 0x90201cc9690ada 0x1fc2036c0fd00da))) (q (q (w 0x25a42ce87db14ae 0x3f613c8168819f 0x2541b9802314a2 0x13440fa40918122) (w 0x246048837305b2 0x2f438280bf0071 0x8c0388091034e 0xe61b982d90396)) (q (w 0x2b6c048c3870081 0x1dac01180710682 0xe41b982d903d2 0xe42ec83f90cba) (w 0xdcc04a80fc8073 0xd0205ec0230072 0x25c04840bf8046 0x2b6c011807101d2))))) (w 0x4dc11a876b01d2 0xdcc01c80bd00da 0x11c0bf0046 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,188421),(2,925756),(3,483381),(4,2877975834164675797022),(7,15705366620),(8,905323592807555193),(9,633898146455049156085656453280),(10,132506923573409),(11,249),(12,905316444572688534),(13,7181443149),(14,981874339568910491),(15,954870335467126933),(16,8486403103245489987743),(17,140203437547703),(18,594282856382804848253833912473),(19,23576857594774246886965257),(23,30789882634260),(24,15906611389),(25,1144046262183952436),(26,8523620383),(27,1369164108997689384),(29,2089201),(30,1144046259231178844),(31,1080990365681442856),(32,8634085131779922862176),(33,1085494517145215127),(34,29017651170517309806837764),(35,1747438439814627332),(37,1144050660901912702),(39,2089050),(40,13423018121),(41,13423149193),(42,140202833739929),(43,1769956437951479812),(44,85232590976020240381853719),(45,3219773),(47,1842014031989407748),(48,11476992165),(49,1153022671489073260),(50,9371765736944067092537),(51,69825095778335),(52,140200014766119),(53,6107398173),(56,1785946),(57,13691617436),(58,9408924947918552891545),(59,131953275003048),(60,1783467236833591300),(61,1823999633479925764),(62,38387564173826529272643588),(63,1917020),(64,15704457325),(65,2576101250941131395784070798860322),(66,1805985234970443780),(67,571989592027619366),(68,72846340961476386118508697),(69,110513066680473),(70,140202833838233),(71,972878685253345428),(75,17114603703),(76,574473698879455158262861996185),(77,8892344072205713907872),(78,1153018272368549996),(79,220457316237342),(80,213860246470686),(81,7158066370060938846358),(82,9150409311109021220904),(83,1917037),(84,100065961246871),(85,13020446739),(86,83417947822950443213070344),(88,1523770),(90,217708537167902),(92,1085478022457639065),(93,140754602959061),(96,8892398101105913299104),(97,873787398487720084),(100,1085497267669508265),(101,65289152424652422851592345),(102,215509513912350),(103,8634112153377687044138),(104,873797844385079445),(105,1751936541212688388),(108,1787965338231652356),(109,38386973792437332555030532),(110,986394983572717723),(111,4685909895569301995524),(114,2576106203002671378922245099552772),(115,29017651170514561027768324),(117,58829375463459),(118,873798943896707223),(119,314460346836157933512206548996),(120,68010047175525681025196168),(123,1765463286167887918),(124,106664910143639),(128,127006143865001),(130,14647012061241271402500),(131,274750365541539848),(132,1787979085415464964),(134,572019281190412292),(135,213861655527428),(136,3542202753600092225566),(137,810740300024061992),(138,486422848375021603),(139,17046683768),(140,22971841336692315527544836),(143,22971398560786952654913540),(144,14295810201),(145,117111478665369),(146,188182603630526434778720468996),(147,58830314971140),(148,843853),(150,14499375053308271304738),(151,579387977797812130688010534940),(152,970579146938967763928511602713),(156,1243039128766054421),(157,981891931754954907),(158,188183812888432482579298582532),(159,38387195153348622668759044),(160,1116992775226982457),(162,139653412798502),(164,9150639002940380889145),(166,102816686727334),(167,13825990807),(170,29017651170514562168750084),(171,8855473044873034522677),(174,17114685665),(177,129208119910569),(178,56631425884201),(179,1144037462735388731),(181,131955623207003),(182,1040444776372428953),(184,9445881480412635848857),(185,14228611241),(186,127558852534455),(189,972808307985293332),(192,126457461932231),(193,17946748396160673323162735914537680900),(194,252231819259592726),(195,1297106518113787932),(198,9445818456957162692761),(203,1541601795786501829619875588571140),(204,1765480879427534878),(207,544964695325745172),(208,463899901496205347),(209,131956428611680),(210,1917149),(214,9445818436616130519200),(216,1080956278068961333),(220,10773132750418941878306),(224,572023676820955167),(226,900812289283104805),(231,6107340829),(236,405366852450582597),(237,10847144907794660253730),(238,10847144912193109418018),(240,11953931554313545990180),(242,12483231802),(243,314460346836157934612724940804),(246,1013430876397707417),(248,1040440927611838622),(249,1085495069048856744),(250,1035923583082487970),(251,1144046262183968822),(254,7584096329),(256,1085491216932651161),(257,1085491219281666229),(259,9445579739237602009241),(260,113812943610006),(261,132507057873052),(262,508960089106128937),(263,1144046259231178864),(264,14496817305),(266,802861),(270,132506654548119),(271,8117540287062857719961),(273,16107864156),(274,8301877106917078532249),(277,7248191533),(278,873802793664045225),(279,13825990843),(280,1044962119492493478),(281,17114652897),(283,15503917251),(286,106665380077737),(291,16108069098),(294,8892344056810604667033),(297,1085491218006483097),(298,15100993689),(299,17114448063),(301,112162870960277),(304,3680028592285670980589248279334514784429506594),(307,571987942156083236),(308,572015983460827177),(310,59380205035573),(311,4685936889675114577924),(312,9445818434416838828192),(313,596754805792061237091393298584),(315,242665265351105040194449145860),(317,4464440862148634419225),(319,927844889882189994),(321,118761081651353),(323,9445818437715709305001),(324,1369155862660497452),(327,633898146455049156085320908953),(342,8302025742198462685332),(345,69825901379663),(349,15503917263),(353,69825901043767),(356,72844791214251076483489845),(377,1040435979809628329),(382,127005875314841),(397,1044962120767660190),(400,418865555228098589),(404,104465954168985),(415,1080990364607701016),(417,13691756725),(418,102816619372694),(436,9445881484811152253088),(444,17114652855),(446,1085496717913792695),(447,8855256909476933795897),(451,7248552027),(452,1450097),(460,7584178250),(461,569483248557709473859642834972),(467,12819267636),(468,113261980065945),(469,544964694386090003),(474,1459208065542299714),(476,13825851550),(477,127008694247631),(478,112163609419970),(480,116561924391109),(485,8523751527),(488,6715425583129092997172),(490,16175128734),(496,1035941177416278210),(498,1144046262184312928),(504,5167816745),(506,360328106927792153),(509,810733705035440277),(511,112162938249386),(513,9445651802879423676575),(527,8892344065607100465333),(535,1040444775902650537),(537,1144030866068389951),(542,128654135631929),(545,8892371076208338976932),(548,1058449279075770522),(554,8892344056810604724377),(558,1013412181545541783),(559,544968543952085028),(562,129208120098974),(563,127558852468905),(569,571987942693027871),(570,13825990839),(571,69825498677327),(575,12396644407632502292552),(577,12396716473473078771788),(578,15772475550),(586,131955422748872),(588,1080987069898670280),(591,1801489334542024722),(592,7527100343922078220436),(596,112162938249370),(598,1058448729051619482),(605,508966138433650741),(611,16175161375),(616,102816619503766),(617,16175161502),(625,819754098429468729),(630,544969643463712790),(649,8892398125847408255189),(650,267424065694036752976560070684),(651,1153045214162190495),(685,127007083274403),(697,7010609521507941212313),(698,846776247090700436),(699,72846303856305310170136739),(701,17114685598),(704,1008908583192854624),(711,16108044380),(723,571987942558785577),(740,126456052408487),(742,1368167),(775,6862999526923884249145),(779,8892398120349514530976),(781,106663500783767),(795,140200014897321),(809,139654084739284),(821,65289410679062857581273236),(825,98959805005829),(830,17047388351),(834,1787978535659913234),(837,30789882757149),(840,8523489359),(841,3252501),(846,3219739),(851,3219749),(855,14497013919),(856,3219755),(859,62129655488589),(865,3187007),(868,1153045214430666905),(870,3219781),(871,3252549),(872,9445818463007429746864),(873,824257698123431988),(875,56631426179139),(876,5503361059),(877,3187019),(883,3219805),(885,534846318811117921241675260040),(891,9445746379021354344601),(894,1085496716638314654),(897,13825794206),(900,1080992565509857332),(901,884741),(908,6577299529),(913,17181958327),(918,59380540481577),(920,9445818456959310536905),(922,7010609525906256240800),(931,434221),(932,8560194570494699405465),(947,9371981917425580884038),(949,16108044397),(951,7248633924),(955,139653681233988),(957,139653681234029),(961,1148541614534819993),(963,14497210569),(974,4381525416582647063610353536655496),(982,131953878474810),(984,131957301944492),(1021,7379517383580169338937),(1076,8523309111),(1079,252230719546564633),(1085,111063963557957),(1088,876618),(1089,1153024870512320663),(1091,7584178218),(1095,69825498406943),(1096,7248601124),(1097,126455917600820),(1099,1153045213625262240),(1104,121510263562434),(1105,6912770084),(1106,6577430605),(1107,56631426146377),(1114,128656552321218),(1115,104465886945446),(1117,104465887043734),(1118,140200283381914),(1120,837761893560393765),(1123,7584145444),(1125,8523620431),(1126,1486237360290619461),(1129,843814),(1131,843846),(1132,1884165),(1134,252231819259576340),(1135,925788),(1136,1035941177416278213),(1141,876636),(1143,15503892681),(1151,8523669551),(1152,7584178244),(1153,876604),(1159,62129655521353),(1161,7181082665),(1162,1044962120432017571),(1166,123707340300424),(1177,1459225657996804132),(1180,104465886994601),(1181,1810492),(1184,954863185084268603),(1188,1769543),(1190,69825498374175),(1191,1564799),(1195,925776),(1197,6510329885),(1204,15705358435),(1206,7181492262),(1213,1548401),(1214,1548396),(1216,306275564543836180),(1218,7584096347),(1221,11745394851),(1222,8523620443),(1224,6509994013),(1225,4464440855001540362265),(1227,15503794329),(1228,9371954898027645567028),(1230,15705210940),(1234,128655075156022),(1237,819747501359702073),(1249,571989592027619350),(1254,14295687321),(1256,113261980008599),(1258,59378191736873),(1261,136355146301539),(1263,49515893021059882311932294552961187875),(1265,15503794326),(1266,128654940856372),(1269,106663500832919),(1270,219908366032931),(1271,794701),(1272,1053941280126369860),(1274,15033368672),(1276,483373),(1278,6912581673),(1284,7583785013),(1286,8523571279),(1288,7583670313),(1289,13624737989),(1291,7583735853),(1292,7583785005),(1294,6510043165),(1297,15503990985),(1299,876580),(1300,91882494613610099357548552),(1301,8523309103),(1306,1035932929870848162),(1307,270246767524782099),(1308,123709890928812),(1309,9372026955621683495024),(1312,17114603710),(1314,15101239494),(1319,77380107905920325006196896),(1321,837759151493054619),(1323,59380205002793),(1324,9445746380121402900633),(1326,12550856857),(1327,8523276335),(1328,103915929772194),(1329,7248240693),(1330,17114603707),(1334,104466155479210),(1336,70124486750212318741995656),(1340,56826413176181623748255826),(1341,405634195730033641538971163176512285605923),(1347,4899495972),(1349,878300893853974677),(1350,7248601156),(1353,13691756731),(1354,8892380105951005048992),(1370,132506654793897),(1371,103366643867802),(1374,1044962120969011358),(1376,127007083389097),(1385,112712626946228),(1386,102815747006615),(1390,1153054010859290825),(1392,132506252288153),(1397,1144046262184001594),(1404,71335294173754012357468323),(1405,1144050660901961848),(1406,16108044348),(1411,9371765743541136859193),(1420,1116994974249844828),(1427,128655074820150),(1431,8892344074404938457247),(1433,1080963974650716214),(1435,986394981894971547),(1454,1040435979876753583),(1464,954863184681312297),(1466,8892186430823579590816),(1469,132506252345497),(1476,112162736890010),(1477,6863008542919232012345),(1478,810731503931039785),(1481,954863188641259577),(1485,927842690590482582),(1490,14295834822),(1491,103366643867818),(1493,104465887043750),(1494,572010485298888735),(1498,6912598057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456873 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14201cc4fb0fd9 0x165a036c21b060e 0x5c4294091802e 0x2fe00b87c6817b) (w 0x20d2074c0170fe9 0x5c26d40fd802e 0x4ce00b88268217 0x199a09bc0170c5d)) (q (w 0x5c42e4151802e 0x5de00b880882d3 0x1cfa0bcc01710b1 0x5c3ef419b802e) (w 0x29600b80a4833b 0x2bea0d3c0171631 0x5c4ed41a9802e 0x12e00b804a8377))) (q (q (w 0x5220a0c0170281 0x186c0514017802e 0x52627b80708147 0x1c20e1c4f300e1) (w 0x44c0ce41c789de 0x72658381168227 0x3f20f4cb8b03c9 0x1fec09941eb9726)) (q (w 0x84e30781e483f3 0x128210dc4c10f0d 0x196c39142358602 0x9061788b9a847f) (w 0x24e20b6c47502d9 0xac092424386ca 0x2262c28088824b 0x79a122c665051d)))) (q (q (q (w 0x27bc06d41e7865e 0xe001813c81b7 0x1c209ec42300e1 0x107403842518852) (w 0x996213807084b3 0x1c2135c50700e1 0x142c03842758a12 0x4d609a807084f3)) (q (w 0x1c2095c12b00e1 0x1434038428b8a1e 0xa562128070851f 0x1c206ec0dd00e1) (w 0x13c4038429b966e 0x4ee26e813a80e3 0xa00ec4dd0039 0x86c1dc40038542))) (q (q (w 0x8c60f782308437 0xa7e15580070425 0xa9616d8a5909c5 0x13a153c3a71481) (w 0x94c0a042a9930a 0xaa43f942af89c6 0xa9e01d82a70fda 0x1e2158c553114d)) (q (w 0xb9c05f42b58212 0xaf609a831e8573 0x7609d801d01a1 0x37a09dc415038d) (w 0x1b422140df8a3a 0x111c45a406d8532 0x2fa162c14900e2 0x123c5bd42cd85be))))) (q (q (q (q (w 0x12242a242d18686 0x9d413c807285af 0xb761ee83ac85b3 0xb4a06ec0dd00e1) (w 0x44a16fcb5d13a2 0x138a174c2ab05d2 0x2ccc0e442ef95c2 0x200c1e9825784ae)) (q (w 0x7c45042f5932e 0x7b4205815b094e 0x95a00fc4d5009a 0x200c17a801f090e) (w 0x1340ca811d132e 0x7e26a82db0282 0x200a0f6c78309c5 0x72412bcb33132e))) (q (q (w 0x138c17784d503da 0x5dc177825683db 0x564549834684af 0x1974152838f0526) (w 0x7c24582571016 0x135417781ed023a 0x1340bb82db032a 0x237c1bf401f8282)) (q (w 0x200402784fb02ee 0x7e0bb84e3003e 0x196c0b885df0e05 0x50400f82990172) (w 0x26200fc17709c6 0x162c14c809507aa 0x56600387f8823b 0x9f404c85db0111)))) (q (q (q (w 0x138c05c858b0532 0x7da0b8c14102ee 0x7c0bb84e3132e 0x141bf401f82e2) (w 0x7b626284b082e3 0x70c0fbc13509a5 0x13ec5498257827a 0x1c32187f909f2)) (q (w 0xc9c3f18903002e 0x4c1178158854b 0x200416481950cca 0x5dc3f184e3054a) (w 0x5dc0b881410532 0x131454a4013864e 0xa94400893b032a 0xc9c009897b100e))) (q (q (w 0xe2a009c17709c6 0x4c0a08299129e 0x4f40e3415985b6 0x5bc0c1835882e3) (w 0x192c3248017134a 0x11c361800709a6 0x1c6c3f187471322 0x115440084fb13de)) (q (w 0xb6c00981410532 0x134c03f817709c6 0x5640bb84e30316 0x56401d880a82b3) (w 0x1419687f882b3 0x65432e838f06c6 0x1f8c16d89851002 0x5641bf801309c6)))))) (q (q (q (q (q (w 0x2002002c04f02ee 0xdfc00f81f903fa 0x72200fc17702b2 0xa0a002c0050c96) (w 0xe241c541838776 0x7c0ca80050692 0xb6c009815906fe 0x8da002c17709c6)) (q (w 0x9940e34013898a 0xe2c54981e4803f 0x18a0acc349069e 0x14a40a886050502) (w 0x97c37b406388fa 0x4b42b3425f8526 0x1c641d986b90aa2 0x47e124811f006e))) (q (q (w 0x1ec432583490e69 0x2a4c39a412d8062 0x1f942a0844f0b9e 0x4b432588690692) (w 0x7e448787ed032a 0xb8415387f70b5a 0xb6c0a0837f000a 0x4b426781ea825b)) (q (w 0xdfc2d6890f0fda 0x4b60fc800505c2 0xa9c09689970065 0x6a2096c00505c2) (w 0x26140b442a5932e 0x27d2177c04f0593 0x4b412382ef02ba 0xbd600381e485df)))) (q (q (q (w 0x6a410882bb08c9 0x12fc07e4211848e 0xbbc0968211048f 0x138c16680e8825b) (w 0x16b41364211800a 0x88215dc1bb01d2 0x1342c58a7104ba 0x9764a7838c8443)) (q (w 0x10e25780430961 0xaec105828b038d 0x147402181210302 0x3f425f81c913ea) (w 0x84409682990442 0x1932090c2db0282 0xaee037819102b2 0x82c0ddc1bb04d9))) (q (q (w 0x16b40e481210576 0x4b400280e90532 0xec16d81410422 0x1ca090c211025a) (w 0x97c04d8031043e 0x19940ca8455099e 0xa641d780fd0242 0xb6c0a08211025a)) (q (w 0xc40ca86168243 0x4b4262829908aa 0xc610882db0282 0x5a10fc2470421) (w 0x48609085ad0ede 0xa2c0e38a130955 0x35c0ac864d0a3a 0x4842e3820b0322))))) (q (q (q (q (w 0xb6c14c8221000a 0xc40e4821f13ea 0x7ac0a08211025a 0xc6108812d0076) (w 0x159c2a8824b0249 0xe9c06040d78ac2 0x1a1407540c18322 0x92c09280790016)) (q (w 0x3041058017144e 0x140c19380d70762 0x263431f864113de 0x8840fc85ad03f6) (w 0x4b438b82db0532 0xb8415387f70422 0x2e0188141000a 0x2c3f6897d08a9))) (q (q (w 0x4b414c803105c2 0x140a082db0b5a 0x1714072400b8422 0x2534220850306aa) (w 0x3fc32086430c96 0x1fdc3f687170422 0xc600282e1054e 0xabc238895706fd)) (q (w 0x192c49d83490a82 0x1417082a70fee 0x84401884cf032a 0xb0c3fb403183d6) (w 0x1fbc00282e1054e 0x1fda060c00505c2 0x1417082a710d2 0x224049811c81af)))) (q (q (q (w 0x3044cb82108113 0x3fe1dd822e81d7 0x3fc1c5828d0305 0xb6c0ca81eb099e) (w 0xc419381410422 0xb8406b87e50182 0x18f429c40ff800a 0x11f41c7860502fe)) (q (w 0xa0414c837f02a2 0xa9c018832705b6 0xb8407f87ed0282 0x47607581f9000a) (w 0xe342b983d502a1 0xc9c10882db023a 0x50415380c10062 0xc600282e101fe))) (q (q (w 0xdfa08ec57f0da1 0xe0c1c0811d03fa 0x3fc3f681410016 0x8bc06080eb03f2) (w 0xb8406b87e50062 0x1794384400b800a 0x30416d837f00c6 0x7e407f87ed054e)) (q (w 0x1f94018822f01d6 0x2c00282e101ae 0x304018836107aa 0x1417080d70fca) (w 0xc653181e48017 0x192a031c13502f9 0x15c52f864901ee 0x11e450b8641066a))))))) (q (q (q (q (q (q (w 0x17fc2dc81330336 0x5a400280e90b72 0xa0a060c1c90016 0x179c14140d7898a) (w 0xbd407440eb898a 0x3a207fc00b01ef 0x2c0b485b90376 0x5a448789f4823b)) (q (w 0x16e408e815d0266 0x306060800b02d2 0x179411782bd0771 0x1e7400c411d8bce) (w 0x84200cc4c9009a 0x2c32380c1054a 0x660ad8018809b 0x45c02782c913e9))) (q (q (w 0xda2090c00b009a 0x65432e8123051a 0x8440a082db0242 0x2c02681170182) (w 0x19ac00c808c8243 0x27d200cc4d5032a 0x13c0908019130a 0x5a4060804d022e)) (q (w 0x2c108814105b6 0x298418e82f48033 0x1d242e481df146a 0x2242c580b90132) (w 0xa6400580e90422 0x9b2026c1410032 0x20400b80e90aa6 0x7b200bc00b017a)))) (q (q (q (w 0xa641298245029e 0x62c1ea40898afe 0x3cc1b080628133 0x3fc04c83d5070e) (w 0x20400b808913ea 0x2c108814105b6 0x6dc2b140178032 0x1d1c02b40638b8a)) (q (w 0x264452f894d019a 0x144fa88cb13de 0x2c0e480e90336 0x843068218800b) (w 0x12d45bd8ad304b6 0x17540a78361011e 0x94c126829909a6 0x5c2e88005098a))) (q (q (w 0x50400c821105b6 0x1600c803b009a 0x142005c3390239 0x5e10b82190b16) (w 0xd0c14b80150729 0x26a00cc27505b2 0x292010c195099e 0x71a026c1cb12da)) (q (w 0xa840824051852a 0x31c07181028113 0x2660b78110811f 0x2204dc13d08ad) (w 0x10b40e1400982de 0x24044668398814b 0xac4c087168173 0x158a014c02d0052))))) (q (q (q (q (w 0xae2a685b50366 0xe62016c1d513bd 0x10cc32540c18276 0x201c0ab87f281c7) (w 0x4165c6811281ff 0xee2088c181038d 0x47600f8071026a 0x27ac090c2510291)) (q (w 0x156c4f184850152 0x147448781d88247 0xe6448085af1196 0x4963eb87db0c92) (w 0xb7a096c3110c95 0xd9c1c9413b88ea 0xa6c1624141831e 0xf5c55e81f3122a))) (q (q (w 0x216a0a7c5db0afa 0xf520abc7e11226 0x199414c82f70282 0x5be12882dc82b3) (w 0x5f652f85a70f99 0x82c26981890139 0x199406482990b5a 0xbdc0a084d2813b)) (q (w 0xfb20c1c6650532 0x34c24183b1078a 0x62602f80470dca 0x13aa0d9c273156d) (w 0x67c20d80af0a4a 0x3343488956815f 0xa742398a5f036f 0x1a4c0c380ac8377)))) (q (q (q (w 0x2b602b80790d46 0x1fcc0e4c5d1014d 0x133459783d483b3 0x12413d80ac83bf) (w 0x1c5c27e891d0f6a 0x7ae3f3814b0a52 0x7b60a582770ac5 0x92c2af804507e9)) (q (w 0x3c41dc41f38296 0x654267827105ae 0x39a0fcc66505f2 0x159c4c983b30492) (w 0x7b40fc87b503e6 0x77c3f3805303d6 0x18fc32084f90296 0x1c5c09b852903b2))) (q (q (w 0x1fc20f5c7cb0fe6 0x46418f802b03ee 0x19041c38503064e 0x27bc1ae81c90c7e) (w 0x7ac0b387ed1332 0x1fcc3fb87170f96 0x14520f5c7f3156a 0x159c302820507d6)) (q (w 0x13f408c824b050a 0x52c506810d130a 0x7ce46f85b90c82 0x52c0fcc04512ad) (w 0x19042948a1111be 0x1c5c3e581f30b72 0x4d424287f083fb 0x7f44cc8ab70182)))))) (q (q (q (q (q (w 0x16e4320832709f2 0x7ac3e581f311be 0x1f920fec7170fee 0x81638b810d0202) (w 0x1814560811f0fcd 0x52c2dc8717008a 0x1f94515832f03f6 0x36c32640458202)) (q (w 0x28ac022807d1196 0x190438b81010fca 0x237c0fe82050b72 0x2b2022c7f703d6) (w 0x14744ad407d8092 0x47e4348118815b 0xac0f5c5d10fe1 0x13f427f811f0057))) (q (q (w 0x1c5c0ec863f0c82 0x1f2c02287e30fee 0x17444f2411f8fe6 0x1fcc38b852903da) (w 0x4620fec6410c7e 0x59c3f685010056 0x18fc320814b03fa 0x1fcc3e5871703b2)) (q (w 0x1644e1402b823e 0x1741138337069e 0x1ac402d86e70a0a 0x154423981b70d3a) (w 0x16e40f686230a9a 0x83449940598296 0x2d408c86cf0496 0x1404465894d02ce)))) (q (q (q (w 0x7cc52f80590a52 0x19040a587170fee 0xac46f87cb0b72 0x76a015c0450fc6) (w 0xd3c0438a5f022a 0x16e02b81190d56 0x16c1258a2703d5 0x13f427f864100bb)) (q (w 0x72438b85690c7e 0x7ec02287e30fee 0x172043c7f30056 0x52c0fe87ed0a02) (w 0x15a40ec863f0c82 0x7ec3f987e30e2e 0xac02287f7010e 0x16e4124860080bb))) (q (q (w 0x19040a584fd00b6 0x24ca043c8df0b72 0x16c0db824b0d9a 0x1644878501129a) (w 0x16e4320814b14be 0x7ec02e808711be 0x1fdc02287e30056 0x782015c5690e2e)) (q (w 0x3400185511326 0x99c14481ff03ba 0x17443ee4003836a 0x1aec3678003001b) (w 0x170c03d80790d5a 0xa40e780a70b8a 0x116160802b0ad2 0x70402eca0d0199))))) (q (q (q (q (w 0x1ab402b8003010f 0x1ec35d80790d9e 0x2d62e281cf0b86 0xa4053817d001a) (w 0x360158569008a 0x6d40018267010d 0x1ec35d86ad00ae 0x13f43a380790d9e)) (q (w 0x11631f84ff0e16 0x1143ee85d10fb5 0x18fc27d870b024e 0x36015800d0ad2) (w 0x244c42d85d110bd 0x31415640878fc2 0x3404341158f92 0x23bc09b400d8056))) (q (q (w 0x220c13183b8823f 0x148c29284b1019a 0x15c1dd84b90c92 0x18fc32084fd064e) (w 0x4dc14c86650392 0x17602b805c82fb 0x13f402e41b78b86 0x297c0e081b70c7e)) (q (w 0x5f440c8101100e 0x1d1c0e780070052 0x49c2e8884680bb 0xa40e4838702fb) (w 0x263442441b780ba 0xac006805d036e 0x1762948126801b 0xac2e8885b0e86)))) (q (q (q (w 0x6dc1c3884c836f 0x3442f85d1014e 0x6de2f3811c801b 0x28ec0ecc12710ae) (w 0x9ac294802b0e76 0x12aa0edc137001a 0x123c0c983bd07f6 0x14fc364854307ba)) (q (w 0x12e40eec4af0962 0x9ac0ed866503be 0x1f5a0edc137001a 0x4720efc9ef07e2) (w 0x71449941e18bae 0x232c20c8880838b 0x17444f887db0762 0x4743ed41eb836a))) (q (q (w 0x39413182670162 0x43c01a82b7018e 0x7ac2b18a270c46 0x39c36786df038a) (w 0x77c03c805f008e 0x190419a83330052 0x23bc0e4863f09f2 0x59c006802b026e)) (q (w 0x232c05041eb83b6 0x99c023803503fb 0x6d43a381df1322 0x7ac39d87dd1092) (w 0x2920edc02b03b6 0x10c29f80a9091e 0x12e42e882370962 0x9ac55a86650776)))))))) (q (q (q (q (q (q (q (w 0x76440c4043826e 0x9ac294873b000e 0x5f2021c043026e 0x23342cd40a58e5e) (w 0x2014593854d1196 0x1c6c02385d10db6 0x2a64c889ef0e8e 0x297c33981fd008d)) (q (w 0x2644054829d129a 0x29455a874713de 0x662052c0430392 0x404403894d14be) (w 0x27bc4c8881900ae 0x212439d80070e8e 0x340158043014a 0x174442d400d83b6))) (q (q (w 0x217c0158529024e 0x612021c00d0e86 0x1b406981cb016e 0x189c02381ab035e) (w 0x6c51383b1053a 0x216c3bb880b0a9a 0x21c2bf85d1156a 0x47c41487471322)) (q (w 0x217c3a18043109a 0x255a006c02b001a 0x13f402b86e308fe 0x28342dc88df0e16) (w 0x2b5200dca17039e 0xee425889eb0476 0x282021c2370bce 0x1884311810f015e)))) (q (q (q (w 0x6d452b8267150e 0x1802043c6db0e16 0x1ae404380a1806e 0x13f40938057008e) (w 0x16e446f801b0e16 0x285c0e78a0d0a52 0x16fc27e863e814b 0x34052802a8153)) (q (w 0x15c35c80a0814b 0x2be4c2801a8143 0x49c02380870fad 0x16e43858985015e) (w 0x283405481cf142e 0x4040dd8800815f 0x1cbc50b858100ae 0x237c05484fb09fe))) (q (q (w 0xac05280af0b72 0x1adc0aa40a5801a 0x16e446f870b0c82 0x340158529142e) (w 0x14845d640af814a 0x99c499812f08fa 0x285c09280b9036a 0x1b3c36f88cb1322)) (q (w 0x2644280807900be 0x1dac020807f0e16 0x3450b80a50bfa 0x2302020c0af0056) (w 0x77c1f18933036e 0x2e448781c48173 0x55419a80790d9e 0x77c385864109f2))))) (q (q (q (q (w 0x6c405285b911be 0xac0068a170bfa 0x255a020c041015e 0x285c0fc40af8872) (w 0x181429586488173 0x27bc03d86bb006e 0x285c32083350172 0x7ec2dc88df0e16)) (q (w 0xac00680a50082 0x67c1d58114806f 0x295c1d78623021e 0x1063a181b513aa) (w 0x202c14e81970c01 0x11c02087e10202 0x12c46f84f90b72 0x207450b87430bfa))) (q (q (w 0x190419a80af000e 0x3401b85b911be 0x215a006c1370056 0xa4093803b0bc6) (w 0xae294800d054e 0x212427d85e300fd 0xac006804f0076 0x8cc2f188468057)) (q (w 0xac0148985024e 0x3600682a7009e 0x1334248851707a9 0x5420184d28053) (w 0x28e42888297002b 0xc44041402b95ba 0x1cb432088810c96 0x33c0e881cd151a)))) (q (q (q (w 0x1fc43e588d30c92 0x29c00687f70fde 0x1c4c09387da806f 0xdc053896914ae) (w 0x4da01bc00d0a52 0x25241e8404186fa 0x12e400687ef0082 0xdc0068033026e)) (q (w 0x11605a80448083 0x114041c26b03c1 0x1f6440a81b504ce 0x1162fe88d9000e) (w 0x4fc2a181cf04d5 0x12e43a38161031e 0x1142a582b309a6 0x3409b88d90cca))) (q (q (w 0x2834043801a808b 0xfc419080e7008e 0x1f642dc88df036a 0x192200dc74710a2) (w 0x73c043c26f0a4a 0xffa052c74711b2 0x71c11c835f027a 0x296052826b023a)) (q (w 0x11400d800715d6 0xdc2cc804111b2 0x6e09b800d0a52 0x134c1f386af0ecd) (w 0x12e40158a291052 0x20c0e780570d72 0x20743a388d90cca 0x217c45183f1000e)))))) (q (q (q (q (q (w 0x21543f081b5118e 0xdc00681370036 0x2cbc269401b8082 0x144c064402b899a) (w 0x291201bc66515ba 0x213a020c26b0222 0x3439987ef00ba 0x1fdc093885a808b)) (q (w 0x92c0aa814b010e 0x236444888a50c82 0x25a429480450c7e 0x2a4a022c0a7001a) (w 0x86332818d0042 0xa7402ec1831005 0x12ac2888014810f 0xbc2b280c5075e))) (q (q (w 0x189c00ac109035e 0x1ccc14c8665010e 0x2054399871900f2 0xeac087402f800e) (w 0x21e2e1855d008e 0x43c0c3808f00b9 0x13f404280470d4a 0x12e401780870c7e)) (q (w 0x1ccc294809d1046 0x843e081cf0e8e 0x6c09b8007102a 0x3442a87ef008a) (w 0xbc0418814805f 0x3409b87ef000e 0x3bc033402f808a 0x152c1598129027e)))) (q (q (q (w 0xcc4035405d93f2 0x50c0bd406780ba 0x12e427f8643028e 0x20e263813e80d7) (w 0x1f9401087b500d6 0x1ae033854b0566 0xacc03581cf0105 0x2364020854b042a)) (q (w 0x6c0068137013a 0x52035c02f008a 0x105c1d240158cca 0x2240c483b1078a) (w 0x5436c86270546 0x152c2fe852900f2 0xa740c1880a802b 0x52041c7c910de))) (q (q (w 0x20a438c808300c6 0x207401084b9006e 0x1d0c2a58299000e 0xbc022801b026e) (w 0x10200ac06b0fee 0x11400a826b0056 0x28200ac00d026e 0x1d1c46c81fb0152)) (q (w 0x16e4320814b10aa 0x52c0fc885111be 0x21442dc88df0c82 0x8629488d90e8e) (w 0x2bac1e580a510ad 0x14a446c8127000e 0xad40aa402b8042 0x190445281af0296))))) (q (q (q (q (w 0x16e446f84bb118e 0x217a017c54b0e8e 0x2364010802f0056 0x4dc00d80150066) (w 0x2ea00ac529001a 0x5409b801b8cba 0x3fc2dc84ba802b 0xae09080aa8043)) (q (w 0x189c08780c701c9 0x99c46e8035053a 0x1aac02381b50006 0x1e436780570d72) (w 0xde4f787471322 0xe5c17b835d0459 0x1ccc14e80891006 0x297c5c488028083))) (q (q (w 0x147c0a4839b027a 0x25a40fb80350c92 0x1f644c680410c4e 0x1d1c40a8079006e) (w 0x17f400389ef1322 0x543f788450e66 0x18f423b4037801a 0x117c1338035004e)) (q (w 0x6d40018a2914ae 0x232c1cd40038c42 0xd43a389ef1322 0xc9c0bf8b74804f) (w 0x127c0598a370206 0x1f04268839701c2 0xbdc1ae8a5d045a 0x26340138a5f1006)))) (q (q (q (w 0x20542fe80030fb2 0x1ae43558085000e 0x264403c86cf00ae 0x211439989ef0e8e) (w 0xdc00680150fde 0x9ba001c00d10aa 0x152c10a8027806a 0x52201ac7ed0fee)) (q (w 0xc7c01bc22f04ca 0xc9c53c804183ee 0x140c3f2807f0c86 0x3446c8035143a) (w 0x543f687f70006 0xe8405b849e808b 0x1f2c1e881d30596 0x127a031c7e30c4a))) (q (q (w 0x6e42b2839d0056 0x18c35389ed03f6 0x1f8c23980cd013e 0x2b40fb8ab70892) (w 0x1f9403f8643064e 0x189401a8a1d0a06 0x1fb415988ff008a 0x85400688d90fee)) (q (w 0xae001854b002a 0x47201ac4c704dd 0x190c0fb84f9095a 0x200401a8335039e) (w 0x204c2a58215053a 0xe740694045800e 0x6d40d088a30756 0x114345803480c7))))))) (q (q (q (q (q (q (w 0x152c10a8127108e 0x12a41478256806b 0x2644013404583ee 0x152c10a8035004f) (w 0xd600a800d11b2 0x18940cf80630271 0x3341e488d680c7 0x1f840ab8165098e)) (q (w 0x15c0448397047a 0xd7446c854b00f2 0x134a035c29d1016 0x112041c4d101f6) (w 0xd6c16381d50212 0x1b5c06c4085898e 0xb1c27681d5016e 0x20c40580850692))) (q (q (w 0x166411480630fc2 0x152c3138693103a 0x6bc158826080c7 0x158c1c3839d076a) (w 0x18c3bd885b0eee 0x1e43678047000e 0x1b7c03d86c70d6a 0x8544c889ef00be)) (q (w 0x512023c54b0c4e 0x173445b405f83ae 0x1f8402f880b06ba 0x23640358047176a) (w 0x1c40e854b042a 0xd442689ef1322 0x3409b80030056 0x1d1c0134003802a)))) (q (q (q (w 0xcc02588d907ca 0x9e00a8003001a 0xe6c13f81c11005 0x47404a82630472) (w 0x13e419380c1109e 0x26144658aeb0c82 0x1d1c4c885b911be 0x9c42889ef000e)) (q (w 0xc02583e50066 0x211a001c015001a 0x9e0538387024e 0x234a015c03b0005) (w 0x29ea01ac57b00d2 0x201c3128109035e 0x1ec35a80350042 0x1c4f7898500f2))) (q (q (w 0x13c0e7854b042a 0x2122010c599054e 0x13c0138021005e 0xac46c8003054e) (w 0xb2010c00d002a 0x1ec08486b5035e 0x9e14e854b00f2 0x13ec46f803b10a1)) (q (w 0xc0278021108a 0x12aa001c00d002a 0x122447083e11516 0x14fc36487310326) (w 0x199425c8a450a86 0x7dc01b401584d6 0x263408b4021808a 0xae07b802113ea))))) (q (q (q (q (w 0x13e40e384150b35 0x5e41c3854b11d6 0xb64fa802b0102 0xae001802b026d) (w 0xbe001803101d1 0x71c06e81350635 0x23bc03681e300e2 0x6ac0da819d0afe)) (q (w 0x23ac1c384f9144e 0xbc00180e9026e 0x2f4015808102f2 0xc4fa8137005a) (w 0x134412189d08057 0xbe4878132805b 0x6a40b485b911de 0xc015813713ea))) (q (q (w 0xaa018c03b0057 0xc40b489f50552 0x1174258402b8006 0x9ac010854300e2) (w 0x189a018c6650972 0xa7452f8027804e 0x13fc003837d02ee 0x170c2e285990336)) (q (w 0x2f42a585b902d2 0xa742a58026806b 0x66c0e7802794be 0x5dc18780bd0b32) (w 0x3a401a81a706fa 0x5a401885c30b8a 0x4dc01580030b72 0xc2dc81690ba2)))) (q (q (q (w 0x13f427f8026806b 0x5dc31f85990336 0x298c11580bd06fa 0xc07480310ba2) (w 0x9e01a81370056 0x5a40748a0903c9 0xeec25c80428063 0x9c0d48031026e)) (q (w 0x9e0158003022e 0x772018c12702f1 0x4dc25c826b1446 0x9c01840358cca) (w 0xac29480e90336 0xd400a40278006 0xf6411e4015826e 0xc6522835d005a))) (q (q (w 0x25b201ac03b004d 0x2632586490012 0xde1ae8a5d0365 0x12dc07d86fd01f1) (w 0x7c0e3818104a2 0x1f4c1348830803f 0x199424888968087 0xdc41694045831e)) (q (w 0x13ec416404781f6 0xd44e6800480bf 0xa7c01080a680c7 0xbac3e0854b04da) (w 0x1a609b8063006a 0x1ae50e888f04dd 0x1f9400480210fe1 0x1fbc10a88cb00d6)))))) (q (q (q (q (q (w 0x1c5c3fb88930fda 0xd400282c100d2 0x134c3e14009826e 0x11c0a681cb12da) (w 0xb6c17587c1053e 0xd409b8063000a 0x1fb401c80de8043 0x2401087170fee)) (q (w 0xf4c23a823c8013 0xe65d28021879e 0xa54549828f038d 0xd740168037047a) (w 0x674002800703ca 0x3a401a80bf05ce 0x18e27d81a6806f 0x11c02684d302f1))) (q (q (w 0xb9c01b8063029a 0xb6c09b89cd017e 0x27d40748035000a 0xa7a004c009006f) (w 0x414023c1370062 0xd4004800504aa 0xc40338212809b 0x9540828137002a)) (q (w 0x1fdc38b8035000a 0x56004804d0fde 0xd40028255008d 0x3a405f82e7033a) (w 0x5401a800504aa 0x8fc00240098012 0x27c2004c009006a 0x174414a81c910f6)))) (q (q (q (w 0x7bc07683db131a 0x1fdc0b6814d068a 0x41416d81670fca 0x1455a82e90fda) (w 0xba415380350012 0x2401a8005156a 0x3c41ea4015806e 0x4dc01484cf00a6)) (q (w 0x540ac866505b6 0xa601a80050012 0xa45c682b901d1 0xd400281590226) (w 0x4da004c0150012 0x140014015939a 0xbac19f4015802a 0x2402580150006))) (q (q (w 0xc608280028053 0xa600480290065 0xa7c01185e90059 0xa400182a7002a) (w 0xa011c0150062 0x5600a802309c6 0x140038a5d1031 0x1fcc00182eb0f8a)) (q (w 0x16e413640238012 0xc01180298a96 0x8c15380328047 0x9543e040238012) (w 0xc00287ef05d6 0x192a00ac023002a 0x1404011c8cb03ce 0x18fc3858afd0b02))))) (q (q (q (q (w 0xbf40b182130ed6 0x5400180050202 0x412016c0090096 0xc00282e90da6) (w 0x32016c02d02ce 0xde4016400d800a 0x3600a800d002a 0x4ea016c3871059)) (q (w 0x34018c1370776 0xc16d8005002a 0x1c53281e48007 0xc01380e90056) (w 0x5a401480e8800f 0xc05e8009000e 0x27d408f802e801b 0x240b485b9001a))) (q (q (w 0xb6c01840038006 0x1c002800d0006 0xa002c2ab0007 0x1ac41640078c5a) (w 0x203c46c882f13f2 0x260038837000e 0xbc40538019003d 0x1902006c0030cca)) (q (w 0x152c10a863f02aa 0x3400c8adc802b 0xc05382f10cca 0x19c00a8653001b) (w 0x14a400381290162 0x29a004c8d90012 0x1994178814109a6 0x2441b40158006)))) (q (q (q (w 0x26003882f000e 0x20dc004800701c5 0x21a43fe4009800e 0x1c6c08688068033) (w 0x107c16b8474803f 0xbc4037819304f2 0x70a013c0030cca 0x46a014c09314a6)) (q (w 0xc0ca8303098a 0xbe10a81188057 0xec0044031800a 0x240b5804e8067) (w 0x1c01681a30066 0xd60198009009e 0xde016816b0345 0x237c32084ff0061))) (q (q (w 0x236440a87ad0a96 0xcc004804f0152 0x2400d8034808f 0x13601988330037) (w 0x13e429f84710bfd 0x13040ae876b00fe 0xd4004804d0cba 0x69404640638066)) (q (w 0x19e01a800902ba 0x1eec02b8131103d 0x1dac57e83310ffa 0x286446c804f0152) (w 0x25c026804700c6 0x2401980350036 0xd4004815d00ce 0x1542348a4e8013))))))))) (q (q (q (q (q (q (q (w 0x6e0ca865d098a 0x29c01685d1029d 0x203a019c5d11582 0xd641b80198032) (w 0xec00380090066 0x20ca019c0091446 0x2c43938837021a 0xbc42f2813a808f)) (q (w 0x156004804d8006 0x288c01980190095 0x66004800700aa 0x7c08680011385) (w 0x20c409688868003 0x15657e880f1066 0x640038a230096 0x16200cc0090066))) (q (q (w 0x8cc016403394be 0x13c2f18057814e 0x660048019000e 0x20da02cc9970245) (w 0xd2031c7fd10d2 0x240268007009e 0xa4c57c80d0806b 0xc1a18073046a)) (q (w 0x57c09583b8809b 0x81c0c880d5051a 0x126404d8343009a 0x3ac001804f02a2) (w 0x1bac01540678bca 0xc18184c5032a 0xf627c803c8057 0x20b2034c9f900f9)))) (q (q (q (w 0x1f4a035c837131a 0x207c41b880f00d2 0x1400c84ff09fa 0x1b62e8800880d3) (w 0xd41078001106d 0x1c40785e30003 0xd6004806d02c6 0xbc40ba85e505bd)) (q (w 0x4407406f8006 0xd4048806f000e 0x178c004806d0032 0x16e438540018012) (w 0x15344528030806b 0x1fc320814b102e 0x16a018c0a70e16 0x20dc40f876f0766))) (q (q (w 0x190438588310ffa 0xcc41978005014e 0x642b480310c82 0x7ec0038001014e) (w 0x242bf84670012 0x7b4452802280b7 0x1c2c41b88310a9a 0x18a011c0a70c82)) (q (w 0x29c011802d123a 0x3a031c00f00a6 0x400380310046 0x1a43dd40238012) (w 0x3c031802309f6 0x29c3858009000e 0x400c805b0062 0x12dc1b381f0801f))))) (q (q (q (q (w 0xc17882d51176 0x1c02a88368033 0x22007c00f0002 0x3c027800100ae) (w 0x12540e14001800e 0x654262802b0a82 0x3e077864a8013 0x8e03781630121)) (q (w 0x14041978727001d 0x287403f8641106e 0x264325400f814e 0x2114426864911fe) (w 0xee422c85d5001e 0x90c01c84b701f6 0x274412040218042 0x175403f402b8006))) (q (q (w 0xac010800700be 0x11bc25b40218486 0x90c01580f50063 0xb3c0de80168073) (w 0x12c41ec822d01f2 0x1c01c810b095e 0x90c015829905b6 0xc00080b10042)) (q (w 0x3d401883a8802f 0x9f45d540218006 0x1efa018c4750056 0x3a01cc7d705da) (w 0x1c01884590baa 0x401080390006 0x192a007c0170162 0x250400bc51f01b6)))) (q (q (q (w 0x3c46c80070162 0x1c4168007106e 0x1f5c1718800801f 0xc9c33e82868043) (w 0xa6400a86650c82 0x20ba018c003000e 0x18fc27f880f00ba 0xc4007403991b2)) (q (w 0xc168824c8063 0x1ff417287ba80b7 0xc402d805d800e 0xc6007800105b6) (w 0x2eac12c802903e9 0xa5c1c0802b00e6 0xc9c2a2825d0522 0xb6c31f864109f2))) (q (q (w 0x9c10186650002 0x1f22006c003001a 0xaa013c7e105da 0x10f400a82910baa) (w 0x954013800d0072 0xc40078001000e 0xa444a78392801b 0x5608d80f30402)) (q (w 0x44262819500a6 0xc400689ab00ca 0x3c332800105b6 0x176c09d400d8006) (w 0x3e006800105b6 0x344061802d0535 0xf7425b40298006 0x17741dc40298052)))))) (q (q (q (q (q (w 0xa60e485db0052 0xa400181e30aed 0x1c10e800105b6 0x3400082db00b6) (w 0x36000800f00ba 0x5e4a08727002d 0x8403281e9000e 0xa6000800f001a)) (q (w 0x19940ca84c50029 0x19400880530052 0x416d800d1356 0x194a006c003001e) (w 0x56006800f800e 0x34025894f05e5 0x152014c003002a 0x12c003804700b2))) (q (q (w 0xb60148015001a 0x56c0a985750145 0x940b78067009a 0x9600183430782) (w 0x154012803d02e1 0x1c014804b008e 0x174006802d002a 0x10bc1dd80290002)) (q (w 0xbca012c003002a 0x9400a80030cfa 0x1c41b800701c6 0xcfc176803e804b) (w 0x3d410483a88053 0xca2016c0030022 0x12c00082db129e 0x5c0104031801a)))) (q (q (q (w 0x12c01280010062 0x5e003800d101e 0x863dd82ed0fa5 0x940038001002e) (w 0x35a018c255002f 0xb641ef81bf1316 0xc2628009095e 0x24434801e8013)) (q (w 0x65426280130196 0x7a416d8015002e 0x44029800100ca 0xc00680250062) (w 0x3e427c80508013 0x8c00c823100fe 0x4e09d8a230122 0xa4009800d008d))) (q (q (w 0x5c00480271356 0x94006800105b6 0x2dc43e94009800e 0x25c02f858e801b) (w 0x17a411f8007009e 0x4e00486370056 0x13a00ac03b0011 0x6c00bc009006e)) (q (w 0x22c00a80070012 0x4c02e40198006 0x5a009c0010032 0x3200ac007002a) (w 0x40038015012e 0x102000c0130012 0x4004c0030672 0x431681728027))))) (q (q (q (q (w 0x52c01740158006 0x1fc4b48641114a 0x2364000830f014e 0x1c6408c4017800a) (w 0x52c418854d042a 0x1fc4ce870b103e 0x4a00cc005014e 0x4187801900d6)) (q (w 0xe3c1b082008027 0x4c0ca8665035a 0x18b41818339005a 0xc000801500ea) (w 0xe3403b8ba68027 0xc181833906ba 0x140c08c86408033 0x20cc10685b913de))) (q (q (w 0x1f4c40f882d0446 0x14000830f0e4e 0x18b40a880190022 0xc00980150002) (w 0x190400280328023 0x20cc3fe88df0b72 0x663938837001a 0x6200dc0350e75)) (q (w 0x44112862d0a52 0xc00980150002 0x20dc00681f28033 0x20cc00287270fa6) (w 0x18b400882250032 0xc00980150002 0x3540c5801c801b 0x18403b82bf0716)))) (q (q (q (w 0x13c45e836314da 0x3400183030672 0x360008013002a 0xc3c38588a5005d) (w 0x153431f814b0002 0xa008c831000a 0x2c001401394da 0x2e002807c8007)) (q (w 0x163e9800503e5 0x4e1af82390025 0x2b7440f89fd0015 0x20dc41787d30cca) (w 0x13fc39387bb0042 0x13e402f84fb09fa 0x2e0008009001a 0x28340248107027d))) (q (q (w 0x20bc3e9881f02c2 0x1eec2698021106e 0x6600a8007001a 0x93c00c80450435) (w 0x2c009863f0c86 0x54003800900d6 0x2600788d90002 0xc3c41b8043105d)) (q (w 0x5400480070002 0xda005c03b0013 0x1c007c04f02ba 0x2600b800b0012) (w 0x44320400b8ba2 0x2e003800b014e 0x600480030001 0x8441b80051065))))))) (q (q (w 0x1c00d80010007 0x600a800b001a 0x13e441880c11065 0x2c003800100fe) (w 0x1c00d80150006 0x3c000c00d0016 0x1c02b800b000e 0x60048001009e)) (w 0x800701f9 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h42 h44 h50 h52 h58 h59 h61 h62 h64 h96 h107 h111 h114 h119 h122 h123 h125 h126 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2456873 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4069,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z975 u52 52) u148 148),Z1835,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 Z296 7),Z1163,Z2034,Z3376⟩,⟨Z529,(R u96 Z1412 96),(R u62 Z2343 62),Z3896⟩,⟨Z746,(R u96 Z1621 96),Z2681,Z3981⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1884,(R u57 Z2926 57)⟩,⟨(R u7 (R u6 Z319 6) 7),(R u57 Z1225 57),(R u122 Z2155 122),Z3469⟩,⟨Z590,(R Z1478 u125 125),Z2392,Z3912⟩,⟨(R Z814 u145 145),(R u1 Z1655 1),(R (R Z2725 u61 61) u181 181),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4137,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,(R u6 Z1925 6),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z405 65),Z1322,(R u107 Z2254 107),Z3602⟩,⟨(R u6 Z642 6),Z1513,(R Z2483 u111 111),Z3934⟩,⟨Z882,(R Z1745 u114 114),(R u62 Z2768 62),Z4026⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4166,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1105,(R u7 Z1973 7),(R u96 Z3308 96)⟩,⟨Z474,Z1379,Z2280,Z3689⟩,⟨Z686,(R u96 Z1563 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),(R Z3958 u42 42)⟩,⟨Z926,Z1795,(R u119 Z2841 119),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4074,(R u1 Z10 1),(R u1 Z10 1)⟩,Z979,Z1846,(R u119 Z2888 119)⟩,⟨(R u71 Z303 71),(R Z1187 u32 32),Z2045,Z3384⟩,⟨Z554,(R u96 Z1419 96),Z2357,Z3900⟩,⟨(R u96 Z768 96),(R u96 Z1629 96),Z2691,Z3985⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4112,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1028 u5 5),Z1895,(R u122 (R u121 Z2975 121) 122)⟩,⟨(R u71 (R u70 Z345 70) 71),(R u57 Z1235 57),(R u122 Z2162 122),Z3491⟩,⟨(R Z604 u5 5),Z1486,Z2435,(R Z3918 u42 42)⟩,⟨(R (R Z840 u89 89) u113 113),(R u65 Z1673 65),(R u119 Z2742 119),Z4008⟩⟩,⟨⟨⟨Z161,Z4143,Z161,Z161⟩,(R u6 Z1071 6),(R u70 Z1941 70),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z433,(R (R Z1345 u59 59) u155 155),(R u107 Z2258 107),Z3613⟩,⟨(R u6 Z651 6),Z1534,Z2487,Z3940⟩,⟨(R Z897 u114 114),Z1758,Z2783,Z4031⟩⟩,⟨⟨(R u70 Z275 70),(R u7 Z1124 7),(R u119 (R u71 Z1994 71) 119),Z3317⟩,⟨(R Z500 u43 43),Z1390,(R (R Z2300 u61 61) u173 173),Z3701⟩,⟨(R u7 Z700 7),(R u96 Z1567 96),Z2594,Z3967⟩,⟨Z933,Z1806,(R u119 Z2846 119),(R Z4052 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4081,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1850,(R u119 Z2895 119)⟩,⟨(R u71 Z311 71),(R u96 Z1198 96),Z2054,Z3390⟩,⟨Z564,Z1430,Z2366,Z3904⟩,⟨(R u96 Z777 96),(R u96 Z1637 96),(R Z2695 u114 114),Z3991⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4118 u42 42),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,Z1905,Z3052⟩,⟨(R u1 Z376 1),Z1286,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),Z3519⟩,⟨Z618,(R u62 Z1491 62),Z2450,Z3924⟩,⟨Z856,(R u50 Z1696 50),(R u62 Z2755 62),Z4014⟩⟩,⟨⟨⟨Z189,Z4154,Z189,Z189⟩,(R u70 Z1086 70),(R u70 Z1949 70),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z450,(R (R Z1370 u89 89) u123 123),Z2264,Z3639⟩,⟨(R u70 Z667 70),Z1549,(R u57 (R u50 Z2497 50) 57),Z3946⟩,⟨Z905,Z1775,(R u119 Z2833 119),Z4036⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1144 71),Z2011,Z3321⟩,⟨Z506,(R u96 Z1402 96),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3746⟩,⟨(R u71 Z714 71),Z1572,(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z3971⟩,⟨Z942,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u119 Z2853 119),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4086,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R Z1874 u5 5),Z2900⟩,⟨Z315,(R u96 Z1207 96),Z2062,Z3427⟩,⟨Z577,(R (R Z1454 u61 61) u157 157),(R Z2380 u126 126),Z3908⟩,⟨Z792,(R u1 Z1644 1),Z2700,Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4132,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,(R u6 Z1920 6),Z3095⟩,⟨(R u1 Z386 1),(R (R Z1294 u58 58) u154 154),(R u107 Z2250 107),Z3546⟩,⟨(R Z627 u69 69),(R u96 Z1508 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3930⟩,⟨Z866,Z1721,(R u62 (R u50 Z2764 50) 62),Z4018⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4159,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),Z1958,Z3298⟩,⟨Z463,(R (R Z1374 u89 89) u123 123),Z2269,Z3651⟩,⟨(R u70 Z676 70),(R Z1555 u32 32),(R u57 Z2505 57),Z3951⟩,⟨Z919,(R u107 Z1783 107),(R u119 Z2837 119),Z4042⟩⟩,⟨⟨(R u7 Z287 7),(R u119 (R u71 Z1152 71) 119),Z2023,Z3353⟩,⟨(R u107 Z516 107),(R u96 Z1407 96),Z2329,Z3854⟩,⟨(R u71 Z726 71),Z1578,(R (R Z2644 u113 113) u123 123),Z3977⟩,⟨Z950,Z1828,(R u119 Z2857 119),Z4063⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z976 u52 52) u148 148),Z1837,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184)⟩,⟨(R u7 (R Z298 u5 5) 7),Z1170,Z2035,Z3378⟩,⟨(R (R Z550 u44 44) u140 140),(R u96 Z1413 96),(R u62 Z2345 62),Z3897⟩,⟨Z752,(R u96 Z1623 96),Z2682,Z3982⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4107,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1886,(R u57 Z2927 57)⟩,⟨(R u71 (R u70 Z342 70) 71),(R u57 Z1226 57),(R u122 Z2157 122),Z3470⟩,⟨Z596,(R (R Z1479 u89 89) u125 125),Z2396,Z3915⟩,⟨(R u65 Z821 65),(R u1 Z1658 1),(R u119 Z2729 119),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4139,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),(R u70 Z1935 70),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R (R Z417 u89 89) u105 105),Z1327,(R u107 Z2255 107),Z3606⟩,⟨(R u6 Z647 6),(R u96 Z1518 96),(R Z2484 u111 111),Z3937⟩,⟨(R Z894 u114 114),Z1746,(R u62 (R u50 Z2770 50) 62),Z4027⟩⟩,⟨⟨(R u70 Z272 70),Z1110,(R u7 Z1976 7),(R u96 Z3309 96)⟩,⟨Z477,Z1384,Z2281,Z3690⟩,⟨(R u7 Z694 7),(R u96 Z1564 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3962⟩,⟨Z928,Z1799,(R u119 Z2843 119),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4076,(R u1 Z15 1),(R u1 Z15 1)⟩,Z982,Z1847,(R u119 Z2890 119)⟩,⟨(R u71 Z308 71),(R u96 Z1191 96),Z2048,Z3385⟩,⟨Z555,(R u96 Z1420 96),Z2359,Z3901⟩,⟨(R u96 Z771 96),(R u96 Z1634 96),Z2692,Z3986⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4114 u42 42),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,(R Z1900 u69 69),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z368,Z1269,(R Z2165 u105 105),Z3500⟩,⟨Z610,Z1487,Z2437,Z3921⟩,⟨Z845,(R u65 Z1679 65),(R (R Z2751 u113 113) u125 125),Z4009⟩⟩,⟨⟨⟨Z164,Z4144,Z164,Z164⟩,(R u6 Z1074 6),(R u70 Z1944 70),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z443 u42 42),(R (R Z1346 u59 59) u155 155),(R u107 Z2259 107),Z3632⟩,⟨(R u6 Z653 6),Z1545,(R u57 (R u50 Z2490 50) 57),Z3941⟩,⟨Z898,(R Z1768 u43 43),(R (R Z2800 u114 114) u126 126),Z4032⟩⟩,⟨⟨(R u70 Z276 70),(R u7 Z1127 7),(R u71 Z1997 71),Z3318⟩,⟨Z501,Z1391,(R (R Z2302 u61 61) u173 173),Z3703⟩,⟨(R u7 Z703 7),(R u96 Z1569 96),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3968⟩,⟨Z935,Z1812,(R u119 Z2847 119),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1851,Z2896⟩,⟨(R u71 Z312 71),(R u96 Z1200 96),Z2059,Z3415⟩,⟨Z574,(R (R Z1450 u61 61) u157 157),Z2368,Z3905⟩,⟨(R u96 Z781 96),(R u96 Z1638 96),(R Z2696 u114 114),Z3992⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4119 u42 42),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R u6 Z1912 6),(R u122 Z3089 122)⟩,⟨(R u1 Z377 1),(R (R Z1291 u58 58) u154 154),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3521⟩,⟨Z619,(R u62 Z1499 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3927⟩,⟨(R u50 Z858 50),(R u50 Z1705 50),(R u62 (R u50 Z2758 50) 62),Z4015⟩⟩,⟨⟨⟨Z190,Z4155,Z190,Z190⟩,(R u70 Z1089 70),(R u70 Z1950 70),Z3295⟩,⟨Z451,(R (R Z1371 u89 89) u123 123),Z2266,Z3641⟩,⟨(R u70 Z668 70),Z1550,(R u57 Z2499 57),Z3947⟩,⟨Z907,(R u107 Z1777 107),(R u119 Z2834 119),(R Z4037 u42 42)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u119 (R u71 Z1146 71) 119),Z2016,Z3322⟩,⟨(R u107 Z507 107),Z1403,(R (R Z2326 u111 111) u125 125),Z3754⟩,⟨(R u71 Z717 71),Z1573,(R u119 Z2626 119),Z3972⟩,⟨Z945,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u119 Z2854 119),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4087,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,(R Z1875 u5 5),Z2902⟩,⟨(R u7 (R u6 Z316 6) 7),Z1212,(R u57 Z2081 57),Z3441⟩,⟨Z578,Z1468,(R Z2381 u126 126),Z3909⟩,⟨(R u1 Z795 1),(R u1 Z1647 1),(R (R (R Z2721 u55 55) u61 61) u181 181),Z3999⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,(R u6 Z1921 6),(R Z3103 u123 123)⟩,⟨(R Z391 u137 137),(R (R Z1295 u58 58) u154 154),(R u107 Z2251 107),Z3550⟩,⟨(R Z628 u69 69),(R u96 Z1509 96),Z2479,Z3931⟩,⟨Z872,Z1730,(R u50 Z2765 50),(R Z4021 u42 42)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4161,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1100 70),(R u7 Z1962 7),(R u96 Z3299 96)⟩,⟨Z468,Z1375,Z2275,Z3661⟩,⟨(R u70 Z677 70),(R Z1558 u32 32),(R u57 Z2506 57),Z3952⟩,⟨Z921,Z1784,(R u119 Z2838 119),Z4043⟩⟩,⟨⟨(R u7 Z292 7),(R u71 Z1153 71),Z2025,Z3372⟩,⟨(R u107 Z519 107),(R u96 Z1408 96),(R u62 Z2332 62),Z3866⟩,⟨(R u71 Z729 71),Z1579,Z2678,Z3978⟩,⟨Z951,Z1831,(R u119 Z2858 119),Z4065⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4072,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z977 u52 52) u148 148),Z1839,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u71 Z301 71),Z1176,Z2038,Z3380⟩,⟨(R (R Z552 u44 44) u140 140),(R u96 Z1414 96),(R Z2351 u42 42),Z3898⟩,⟨(R Z760 u32 32),(R u96 Z1626 96),Z2683,Z3983⟩⟩,⟨⟨⟨Z35,Z4108,Z35,Z35⟩,(R Z1025 u5 5),Z1889,(R u57 Z2928 57)⟩,⟨(R u71 (R u70 Z343 70) 71),(R u57 Z1229 57),(R u122 Z2160 122),Z3472⟩,⟨Z599,(R (R Z1480 u89 89) u125 125),Z2398,Z3916⟩,⟨(R u65 Z824 65),(R Z1661 u161 161),(R u119 Z2730 119),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1067 6),(R u70 Z1938 70),(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩,⟨Z421,Z1333,(R u107 Z2256 107),Z3610⟩,⟨(R u6 Z648 6),(R u96 Z1519 96),(R Z2485 u111 111),Z3938⟩,⟨(R Z895 u114 114),Z1749,(R u62 (R u50 Z2771 50) 62),Z4028⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1116 7),(R u71 Z1988 71),(R u96 Z3310 96)⟩,⟨Z480,Z1385,Z2283,Z3696⟩,⟨(R u7 Z695 7),(R u96 Z1565 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3963⟩,⟨Z929,Z1800,(R u119 Z2844 119),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4078,(R u1 Z17 1),(R u1 Z17 1)⟩,Z986,Z1848,(R u119 Z2891 119)⟩,⟨(R u71 Z309 71),(R u96 Z1194 96),Z2049,Z3386⟩,⟨Z558,Z1421,Z2360,Z3902⟩,⟨Z772,(R u96 Z1635 96),Z2693,Z3987⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4115 u42 42),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,(R Z1901 u69 69),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u1 Z370 1),Z1274,(R u107 Z2205 107),Z3505⟩,⟨Z613,(R u62 Z1488 62),Z2439,Z3922⟩,⟨Z847,(R (R Z1687 u105 105) u113 113),Z2753,Z4010⟩⟩,⟨⟨⟨Z187,Z4146,Z187,Z187⟩,(R u6 Z1076 6),(R u70 Z1946 70),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z446 u42 42),(R (R Z1347 u59 59) u155 155),Z2260,Z3633⟩,⟨(R u70 Z661 70),Z1546,(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨Z902,(R Z1772 u43 43),(R (R Z2801 u114 114) u126 126),Z4033⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1139 71),(R u119 (R u71 Z2000 71) 119),Z3319⟩,⟨Z503,Z1395,Z2311,Z3706⟩,⟨(R u7 Z704 7),(R u96 Z1570 96),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3969⟩,⟨Z937,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u119 Z2849 119),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4084,(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,Z1852,Z2897⟩,⟨(R u71 Z313 71),Z1202,Z2060,Z3417⟩,⟨Z575,(R (R Z1451 u61 61) u157 157),Z2377,Z3906⟩,⟨(R u96 Z784 96),(R u96 Z1639 96),(R Z2697 u114 114),(R Z3993 u42 42)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4120 u42 42),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,(R u6 Z1914 6),(R u122 Z3092 122)⟩,⟨(R u1 Z379 1),(R (R Z1292 u58 58) u154 154),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3524⟩,⟨Z622,(R u62 Z1500 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3928⟩,⟨(R u50 Z860 50),(R Z1715 u42 42),(R u50 Z2760 50),Z4016⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4157,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),(R u70 Z1951 70),Z3296⟩,⟨Z459,(R (R Z1372 u89 89) u123 123),Z2267,Z3642⟩,⟨(R u70 Z673 70),Z1552,(R u57 Z2502 57),Z3948⟩,⟨Z913,Z1778,(R u119 Z2835 119),Z4039⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1148 71),Z2017,Z3327⟩,⟨(R u107 Z510 107),Z1404,(R (R Z2327 u105 105) u125 125),Z3756⟩,⟨(R u71 Z720 71),Z1575,(R u119 Z2627 119),Z3973⟩,⟨Z947,(R (R (R Z1825 u44 44) u52 52) u164 164),(R u119 Z2855 119),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4089,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,Z1880,Z2903⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1220 57),(R u57 Z2083 57),Z3443⟩,⟨Z579,(R (R Z1476 u89 89) u125 125),Z2385,Z3910⟩,⟨(R u1 Z798 1),(R u1 Z1649 1),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),(R u6 Z1923 6),(R u62 Z3178 62)⟩,⟨(R u65 Z396 65),(R u122 Z1315 122),(R u107 Z2252 107),Z3585⟩,⟨Z633,(R u96 Z1510 96),Z2480,Z3932⟩,⟨Z873,(R Z1742 u114 114),(R u50 Z2766 50),Z4023⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4162,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),(R u7 Z1965 7),(R u96 Z3300 96)⟩,⟨Z472,Z1377,Z2276,Z3668⟩,⟨(R u70 Z679 70),(R u96 Z1561 96),(R u50 Z2548 50),Z3955⟩,⟨Z924,(R u107 Z1786 107),(R u119 Z2839 119),Z4044⟩⟩,⟨⟨(R u7 Z294 7),(R u119 (R u71 Z1155 71) 119),Z2028,Z3373⟩,⟨Z521,Z1409,(R u62 Z2337 62),Z3868⟩,⟨(R Z735 u111 111),Z1586,Z2679,Z3979⟩,⟨Z952,Z1833,Z2859,(R Z4066 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4073,(R u1 Z9 1),(R u1 Z9 1)⟩,Z978,Z1844,(R u119 Z2887 119)⟩,⟨(R u71 Z302 71),(R Z1184 u32 32),Z2042,Z3382⟩,⟨(R (R Z553 u44 44) u140 140),(R u96 Z1418 96),Z2356,Z3899⟩,⟨(R Z763 u32 32),(R u96 Z1628 96),Z2690,Z3984⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4110,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1027 u5 5),Z1892,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u71 (R u70 Z344 70) 71),(R u57 Z1231 57),Z2161,Z3489⟩,⟨(R Z602 u5 5),Z1481,(R Z2404 u43 43),(R Z3917 u42 42)⟩,⟨(R u65 Z830 65),(R u65 Z1670 65),Z2736,Z4007⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1069 6),(R u70 Z1940 70),Z3211⟩,⟨Z424,(R (R Z1344 u59 59) u155 155),(R u107 Z2257 107),Z3611⟩,⟨(R u6 Z650 6),(R Z1532 u126 126),(R Z2486 u111 111),Z3939⟩,⟨(R Z896 u114 114),Z1752,Z2782,Z4029⟩⟩,⟨⟨(R u70 Z274 70),(R u7 Z1118 7),(R u71 Z1991 71),(R Z3311 u126 126)⟩,⟨Z486,Z1389,(R (R Z2299 u61 61) u173 173),Z3697⟩,⟨(R u7 Z697 7),(R u96 Z1566 96),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3964⟩,⟨Z931,Z1803,(R u119 Z2845 119),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4079 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z989,Z1849,(R u119 Z2892 119)⟩,⟨(R u71 Z310 71),Z1196,Z2051,Z3388⟩,⟨Z560,Z1428,Z2362,Z3903⟩,⟨(R u96 Z775 96),(R u96 Z1636 96),(R Z2694 u114 114),Z3988⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4117 u42 42),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,(R Z1902 u69 69),(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩,⟨(R u1 Z373 1),Z1280,(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),Z3517⟩,⟨Z616,(R u62 Z1490 62),Z2444,Z3923⟩,⟨(R u50 Z854 50),Z1693,(R u50 Z2754 50),Z4013⟩⟩,⟨⟨⟨Z188,Z4153,Z188,Z188⟩,(R u6 Z1077 6),(R u70 Z1947 70),(R u119 Z3246 119)⟩,⟨Z448,Z1365,Z2262,Z3635⟩,⟨(R u70 Z664 70),Z1547,(R u57 (R u50 Z2496 50) 57),Z3945⟩,⟨Z903,(R u107 Z1774 107),(R (R Z2805 u114 114) u126 126),Z4034⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1142 71),(R u119 (R u71 Z2003 71) 119),Z3320⟩,⟨(R u107 Z504 107),(R Z1400 u32 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3743⟩,⟨(R u7 Z706 7),Z1571,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3970⟩,⟨Z939,(R (R Z1821 u44 44) u164 164),(R u119 Z2850 119),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4085,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,Z1863,Z2899⟩,⟨(R u71 (R Z314 u69 69) 71),(R u96 Z1204 96),Z2061,Z3422⟩,⟨Z576,(R (R Z1453 u61 61) u157 157),(R Z2379 u126 126),Z3907⟩,⟨Z787,Z1640,(R Z2699 u114 114),(R Z3994 u42 42)⟩⟩,⟨⟨⟨Z88,(R Z4122 u42 42),Z88,Z88⟩,Z1043,(R u6 Z1918 6),(R u122 Z3093 122)⟩,⟨(R u1 Z383 1),(R (R Z1293 u58 58) u154 154),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),Z3545⟩,⟨Z625,(R Z1502 u32 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3929⟩,⟨(R u50 Z863 50),Z1720,(R u62 Z2761 62),Z4017⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4158,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1952,(R u96 Z3297 96)⟩,⟨Z460,(R Z1373 u123 123),Z2268,Z3645⟩,⟨(R u70 Z674 70),Z1553,(R u57 Z2503 57),Z3949⟩,⟨Z916,(R u107 Z1780 107),(R u119 Z2836 119),Z4040⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1150 71),Z2019,Z3328⟩,⟨(R u107 Z513 107),(R u96 Z1406 96),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3823⟩,⟨(R u71 Z723 71),Z1576,(R u119 Z2639 119),Z3974⟩,⟨Z949,Z1826,(R u119 Z2856 119),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4102 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z1883,Z2911⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1223 57),(R (R Z2086 u42 42) u43 43),Z3446⟩,⟨Z580,(R (R Z1477 u89 89) u125 125),Z2390,Z3911⟩,⟨(R u1 Z804 1),(R u1 Z1653 1),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4003⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),(R u6 Z1924 6),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨(R u65 Z399 65),(R Z1316 u89 89),(R u107 Z2253 107),Z3599⟩,⟨(R u6 Z641 6),Z1512,(R Z2482 u111 111),Z3933⟩,⟨Z876,(R Z1744 u114 114),(R u62 Z2767 62),Z4024⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4164,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u7 Z1967 7),Z3307⟩,⟨Z473,Z1378,Z2278,Z3670⟩,⟨Z682,(R u96 Z1562 96),(R u50 Z2551 50),(R Z3957 u42 42)⟩,⟨Z925,(R u107 Z1789 107),(R u119 Z2840 119),Z4045⟩⟩,⟨⟨(R u7 Z295 7),(R u119 (R u71 Z1156 71) 119),Z2033,Z3375⟩,⟨Z527,Z1410,(R u62 Z2339 62),Z3895⟩,⟨Z739,(R u96 Z1617 96),Z2680,Z3980⟩,⟨(R (R Z973 u52 52) u148 148),Z1834,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184),Z4068⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
