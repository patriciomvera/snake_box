import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117659019165736) (lf 548883) (lf 548883)) (lf 16040452263) (lf 6107603027) (lf 17249050873)) (node (node (lf 46732801187861) (lf 17047404630) (lf 46732801187861) (lf 46732801187861)) (lf 136901614297269) (lf 121510733373595) (lf 3244331)) (node (lf 10805813397) (lf 105015911309471) (lf 136904835915945) (lf 3391835)) (node (lf 127005875364007) (lf 13490512009) (lf 140203773452463) (lf 14362001413))) (node (node (node (lf 368645) (lf 131953475846196) (lf 368645) (lf 368645)) (lf 3959857203) (lf 1531274456545771588) (lf 3482023)) (node (node (lf 47832447049751) (lf 138554572243056) (lf 47832447049751) (lf 47832447049751)) (lf 11584834534455804051498) (lf 12839492372788972978204) (lf 3424567)) (node (lf 10805829787) (lf 175926021586976) (lf 1630363545428901930) (lf 3408231)) (node (lf 8560118009301034123400) (lf 128657491869899) (lf 132507057856721) (lf 16643981319))) (node (node (node (lf 1302673) (lf 116560715481146) (lf 1302673) (lf 1302673)) (lf 1387141674136125460) (lf 118211594469526) (lf 3293455)) (node (lf 1261025489527668744) (lf 4094124077) (lf 1576312102422429726) (lf 3547567)) (node (lf 1400999) (lf 5704884293) (lf 139104396091565) (lf 3441009)) (node (lf 1417261) (lf 1695823) (lf 3080313) (lf 14362484822))) (node (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 34638307581975) (lf 2040009) (lf 3211553)) (node (lf 102265185861787) (lf 139100906021037) (lf 196819964190790) (lf 3211601)) (node (lf 30239724216359) (lf 127008023109831) (lf 13503516619794991923246) (lf 3539321)) (node (lf 8707709976289488486564) (lf 1071971074416656582) (lf 140754468700348) (lf 102264782405656)))) (node (node (node (node (lf 303109) (lf 131952670539816) (lf 303109) (lf 303109)) (lf 7583703087) (lf 5839151171) (lf 3162371)) (node (node (lf 117110136348821) (lf 138553095848026) (lf 117110136348821) (lf 117110136348821)) (lf 101716973658265) (lf 120960977551514) (lf 3440943)) (node (lf 14832607389) (lf 140200551833775) (lf 132506789159081) (lf 3162463)) (node (lf 26940786663433) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 16643981317))) (node (node (node (lf 9887797121271134814212) (lf 102266795671606) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959840787) (lf 121510330785941) (lf 3211529)) (node (node (lf 118209782210711) (lf 17047715964) (lf 118209782210711) (lf 118209782210711)) (lf 105016045559979) (lf 14832853149) (lf 3359035)) (node (lf 12819095703) (lf 5570601027) (lf 131407411962059) (lf 3539303)) (node (lf 58827831894059) (lf 5436448837) (lf 9445818464106941382832) (lf 11275477032))) (node (node (node (lf 1695903) (lf 128655343566906) (lf 1695903) (lf 1695903)) (lf 103915996995733) (lf 14430150809) (lf 3522835)) (node (lf 6789122479188201341064) (lf 68723570860085) (lf 1810593) (lf 3293509)) (node (lf 1017911383730471076) (lf 1630279) (lf 1135037413930401964) (lf 3391859)) (node (lf 4094009381) (lf 7449747535) (lf 17249018041) (lf 15704342545))) (node (node (node (lf 3422740499) (lf 126458065109076) (lf 3422740499) (lf 3422740499)) (lf 1396149973036613654) (lf 1117010369560772760) (lf 3227941)) (node (lf 1946378261) (lf 851282596235411612) (lf 1612349146650951718) (lf 3391829)) (node (lf 10846928735012546469894) (lf 126458200178887) (lf 132507192090799) (lf 3391869)) (node (lf 3154468903) (lf 62127843418185) (lf 17181958382) (lf 119856968712216)))) (node (node (node (node (lf 319495) (lf 100067638165556) (lf 319495) (lf 319495)) (lf 91882494582086001678942224) (lf 14430150867) (lf 3227907)) (node (node (lf 30238247673875) (lf 136354877866086) (lf 30238247673875) (lf 30238247673875)) (lf 833265998702641304) (lf 51133398294605) (lf 3375413)) (node (lf 4228128799) (lf 1144019321196298398) (lf 1080992019110232232) (lf 3514795)) (node (lf 1333091880732491784) (lf 58829979607107) (lf 1657386792661942320) (lf 12482723847))) (node (node (node (lf 1417373) (lf 119858981978166) (lf 1417373) (lf 1417373)) (lf 1482931) (lf 47834326425623) (lf 3244301)) (node (lf 117659959279767) (lf 105015911211163) (lf 16980353237) (lf 3277117)) (node (lf 2214830105) (lf 1613893) (lf 1062978719843958954) (lf 3457387)) (node (lf 12550774955) (lf 13758980293) (lf 1859795) (lf 12215001142))) (node (node (node (lf 139273) (lf 17047175226) (lf 139273) (lf 139273)) (lf 846777897163571364) (lf 16711868617) (lf 3277079)) (node (lf 50031738724379) (lf 8389107765) (lf 1892579) (lf 3408201)) (node (lf 3557138469) (lf 56630151028807) (lf 62129856929871) (lf 3539315)) (node (lf 12684992683) (lf 7449731143) (lf 25502392412) (lf 16643981329))) (node (node (node (lf 29138736029715) (lf 138552693194836) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 51133398212635) (lf 3211559)) (node (lf 6241394717) (lf 4228341815) (lf 1071984270166999206) (lf 3539285)) (node (lf 12282306727) (lf 44535120437257) (lf 140203907735759) (lf 3539325)) (node (lf 7449600047) (lf 14027448521) (lf 17114710206) (lf 136349643374616)))) (node (node (node (node (lf 79791760605864921497911300) (lf 117659824472116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080961229026328720) (lf 1744981) (lf 3326211)) (node (node (lf 47832447000599) (lf 136355146301546) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 68725718605853) (lf 3506485)) (node (lf 4228112407) (lf 4094042145) (lf 199018987479114) (lf 3457381)) (node (lf 128105521160357) (lf 129207314784459) (lf 141303419363565) (lf 14630469639))) (node (node (node (lf 385055) (lf 136351656640566) (lf 385055) (lf 385055)) (lf 1482805) (lf 1540278906820018198) (lf 3162383)) (node (lf 18143619768329) (lf 846779546229620890) (lf 139103053717661) (lf 3375425)) (node (lf 725166411895472272) (lf 5704818755) (lf 132507057873069) (lf 3309935)) (node (lf 15772016811) (lf 14832738501) (lf 2039929) (lf 13422960712))) (node (node (node (lf 1187977) (lf 126457259802696) (lf 1187977) (lf 1187977)) (lf 846777897163456660) (lf 1745049) (lf 3490073)) (node (lf 10404368998033204142098) (lf 95509714816837451367415836) (lf 23891312676) (lf 3244363)) (node (lf 12148121765) (lf 98530627489893313900199942) (lf 61030076833871) (lf 3424633)) (node (lf 15906250925) (lf 16040730831) (lf 208915598639164) (lf 2080785))) (node (node (node (lf 46732801122323) (lf 128657222615126) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 12765561280206010400794) (lf 3408169)) (node (lf 10805813403) (lf 4228309023) (lf 136905372803303) (lf 3473751)) (node (lf 127005875314855) (lf 1477224663142137864) (lf 131407411994799) (lf 12214255621)) (node (lf 16040468655) (lf 16174948553) (lf 141304358969585) (lf 100066832859176))))) (node (node (node (node (node (lf 1161964988953313284) (lf 119858042454056) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 16040583343) (lf 5704933443) (lf 17249050865)) (node (node (lf 83417800140907063963435012) (lf 126458467762266) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107875993) (lf 120410684874907) (lf 3260715)) (node (lf 12684894365) (lf 140200551866551) (lf 128108608430249) (lf 3490139)) (node (lf 1384489) (lf 15638012101) (lf 8855513644349823500462) (lf 14630469637))) (node (node (node (lf 368669) (lf 136351522422836) (lf 368669) (lf 368669)) (lf 3557187603) (lf 1531274456545771540) (lf 3514795)) (node (node (lf 84023517438318590189256710) (lf 17047617648) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11584834534455804051482) (lf 14832853205) (lf 3473719)) (node (lf 12819112095) (lf 175925887369248) (lf 131407546245323) (lf 3424615)) (node (lf 8560118009301034107016) (lf 1679437) (lf 9445818464107210014928) (lf 16912449543))) (node (node (node (lf 1433745) (lf 117660227125306) (lf 1433745) (lf 1433745)) (lf 1387137825643986964) (lf 1761493) (lf 3326223)) (node (lf 10805780629) (lf 4094124061) (lf 1576312102153994270) (lf 3490115)) (node (lf 1466535) (lf 97926090784102505085681668) (lf 1135039063399416012) (lf 3457393)) (node (lf 3288703019) (lf 5436465227) (lf 3080313) (lf 14630920282))) (node (node (node (lf 1812111379) (lf 17047289928) (lf 1812111379) (lf 1812111379)) (lf 1396149973036711974) (lf 1646745) (lf 3277089)) (node (lf 119857371906203) (lf 139100906021021) (lf 196819964190758) (lf 3244369)) (node (lf 56628003282983) (lf 117661570236615) (lf 132507192090855) (lf 3187075)) (node (lf 3288719403) (lf 1712209) (lf 1153060608667254972) (lf 109961363914776)))) (node (node (node (node (lf 565253) (lf 136350717116456) (lf 565253) (lf 565253)) (lf 3288703017) (lf 5839151123) (lf 3187075)) (node (node (lf 98966516727957) (lf 17047437402) (lf 98966516727957) (lf 98966516727957)) (lf 136901614280873) (lf 990912328639266970) (lf 3244337)) (node (lf 1302559) (lf 140200551833759) (lf 136904835670185) (lf 3277151)) (node (lf 26940786647049) (lf 1663051) (lf 1974385) (lf 16912449541))) (node (node (node (lf 1286289) (lf 109963377180726) (lf 1286289) (lf 1286289)) (lf 11289668611578937106450) (lf 14832803989) (lf 3227913)) (node (lf 100066162573463) (lf 105016045559963) (lf 139103053766869) (lf 3391803)) (node (lf 855771900802187414) (lf 5033746499) (lf 131407411765419) (lf 3359083)) (node (lf 1342104577880981547) (lf 6241787981) (lf 9445818463007429755056) (lf 12080021521))) (node (node (node (lf 1695919) (lf 131953878499386) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 1761481) (lf 3178773)) (node (lf 1269787) (lf 68723570860077) (lf 1712289) (lf 3162439)) (node (lf 1351717) (lf 47833655337027) (lf 1135039063399170220) (lf 3424627)) (node (lf 11068316686594672508964) (lf 5302214727) (lf 16712016057) (lf 15704662122))) (node (node (node (lf 5570256915) (lf 128657088397396) (lf 5570256915) (lf 5570256915)) (lf 11437260579116744491030) (lf 1794139) (lf 3309861)) (node (lf 6241361947) (lf 1135011022429847708) (lf 1612349146650951718) (lf 3424597)) (node (lf 10847144907794660253702) (lf 1646665) (lf 140203907735783) (lf 3416479)) (node (lf 7449468971) (lf 12396576851988690042896) (lf 140754603065534) (lf 126454038577176)))) (node (node (node (node (lf 581639) (lf 102266661453876) (lf 581639) (lf 581639)) (lf 132503030849705) (lf 14698586323) (lf 3260675)) (node (node (lf 47830433718291) (lf 138553901154406) (lf 47830433718291) (lf 47830433718291)) (lf 1116994424628740264) (lf 68725718605909) (lf 3391797)) (node (lf 6375612447) (lf 1144019320927797406) (lf 1117020816129196200) (lf 3375461)) (node (lf 101716705222823) (lf 12175256455500821782594) (lf 1657386792661942320) (lf 13422362631))) (node (node (node (lf 1679517) (lf 126456051843126) (lf 1679517) (lf 1679517)) (lf 12550856883) (lf 52232641372183) (lf 3260685)) (node (lf 1253401) (lf 855787295844221098) (lf 16980353229) (lf 3162431)) (node (lf 10625473221738958618640) (lf 46734143692867) (lf 1071985919098699946) (lf 3162479)) (node (lf 15772000427) (lf 14832738507) (lf 1859763) (lf 12482723857))) (node (node (node (lf 270353) (lf 116561655005256) (lf 270353) (lf 270353)) (lf 846777897163571348) (lf 14430052505) (lf 3375385)) (node (lf 50031738740763) (lf 8389107757) (lf 1925347) (lf 3457353)) (node (lf 10773132750418941878276) (lf 56630687899719) (lf 62129856929839) (lf 3252619)) (node (lf 15906218155) (lf 7449862223) (lf 25502392380) (lf 16644186232))) (node (node (node (lf 46730922074131) (lf 17047388244) (lf 46730922074131) (lf 46730922074131)) (lf 855785096552530086) (lf 50033349713947) (lf 3227943)) (node (lf 4093878293) (lf 4228341807) (lf 1044962122311188646) (lf 3359063)) (node (lf 15503532199) (lf 1477224663142154308) (lf 140203907735727) (lf 3383707)) (node (lf 91277957943850287122169894) (lf 16174948559) (lf 141304359002361) (lf 138548666662936)))) (node (node (node (node (lf 110512261243017) (lf 119858847760436) (lf 110512261243017) (lf 110512261243017)) (lf 1080961229026295952) (lf 51132995625029) (lf 3350935)) (node (node (lf 30238650327059) (lf 138554169589866) (lf 30238650327059) (lf 30238650327059)) (lf 33539064487979) (lf 68725718556749) (lf 3522869)) (node (lf 6375596055) (lf 1441185969645944864) (lf 199018987479082) (lf 3506533)) (node (lf 6789194545579406164104) (lf 129207314800843) (lf 132507192107217) (lf 15435874311))) (node (node (node (lf 647199) (lf 138550679928886) (lf 647199) (lf 647199)) (lf 33538661834789) (lf 1540282755446259734) (lf 3211535)) (node (lf 1261025489527685140) (lf 855786745484361882) (lf 9298154428528259072156) (lf 3408193)) (node (lf 1368229) (lf 46734412161093) (lf 139104127639757) (lf 3342703)) (node (lf 129205167055019) (lf 15906480325) (lf 3080313) (lf 14227767313))) (node (node (node (lf 1319057) (lf 128656283091016) (lf 1319057) (lf 1319057)) (lf 1499191) (lf 16711852233) (lf 3522841)) (node (lf 120407194837147) (lf 103916399665325) (lf 23891312676) (lf 3293515)) (node (lf 99517413531813) (lf 98531217785703672605851654) (lf 61030076833839) (lf 3449251)) (node (lf 12684992677) (lf 13893198023) (lf 141304224653501) (lf 2080913))) (node (node (node (lf 29139004497941) (lf 131955757547606) (lf 29139004497941) (lf 29139004497941)) (lf 855784546461073558) (lf 12765570287405265141786) (lf 3457321)) (node (lf 10537361557) (lf 34638576148511) (lf 132506789404873) (lf 3490135)) (node (lf 12282355879) (lf 110514274869385) (lf 140203773485263) (lf 12482723845)) (node (lf 12819226795) (lf 8855378520966094717072) (lf 17249067257) (lf 102265856147496))))) (node (node (node (node (node (lf 73733) (lf 126455112319016) (lf 73733) (lf 73733)) (lf 1450033) (lf 5704933395) (lf 17249018097)) (node (node (lf 83418980840616371454885892) (lf 131956025983066) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297257) (lf 120960977617098) (lf 3309867)) (node (lf 12684861589) (lf 140200551866543) (lf 136905372803273) (lf 3277149)) (node (lf 26940786663461) (lf 15638077641) (lf 9372026984762365821102) (lf 15704342533))) (node (node (node (lf 630813) (lf 138550545711156) (lf 630813) (lf 630813)) (lf 3959873587) (lf 1531270608053633044) (lf 3547567)) (node (node (lf 100615985504407) (lf 138555109113976) (lf 100615985504407) (lf 100615985504407)) (lf 11584834534455803985946) (lf 14832853197) (lf 3506487)) (node (lf 10671579287) (lf 4765294659) (lf 131407546245291) (lf 3457383)) (node (lf 1400875) (lf 5167996997) (lf 9445818464107210014896) (lf 2080775))) (node (node (node (lf 1695889) (lf 119859250413626) (lf 1695889) (lf 1695889)) (lf 1387141674136010772) (lf 14430150857) (lf 3358995)) (node (lf 12416393365) (lf 8389107771) (lf 1810641) (lf 3195205)) (node (lf 1859751) (lf 13691846853) (lf 1135039063399415980) (lf 3482023)) (node (lf 3020251173) (lf 5436465223) (lf 3080313) (lf 15435874321))) (node (node (node (lf 3422724115) (lf 117661971955796) (lf 3422724115) (lf 3422724115)) (lf 1396149973036711958) (lf 2039961) (lf 3178789)) (node (lf 119859250954395) (lf 139100905971885) (lf 1612349146650951718) (lf 3342673)) (node (lf 56628540153895) (lf 126457663258823) (lf 140203907735787) (lf 3219847)) (node (lf 3288719399) (lf 62127843434573) (lf 139104060407996) (lf 116558433779736)))) (node (node (node (node (lf 73735) (lf 138549740404776) (lf 73735) (lf 73735)) (lf 7583703085) (lf 6107586627) (lf 3195139)) (node (node (lf 116558702772373) (lf 128658296356966) (lf 116558702772373) (lf 116558702772373)) (lf 136901614280857) (lf 120410617757850) (lf 3260721)) (node (lf 2214846491) (lf 860289795624386718) (lf 1117024664621465800) (lf 3318163)) (node (lf 1333091880732508196) (lf 58829979623499) (lf 202317723713616) (lf 2080773))) (node (node (node (lf 1417361) (lf 116560447045686) (lf 1417361) (lf 1417361)) (lf 12282405043) (lf 990909030104334484) (lf 3178765)) (node (lf 117658348617879) (lf 103916399648923) (lf 139103053766861) (lf 3440955)) (node (lf 1318945) (lf 5570617411) (lf 1071986469458690250) (lf 3391851)) (node (lf 1342130966160048171) (lf 6241755205) (lf 679987) (lf 12080783412))) (node (node (node (lf 113261375897744) (lf 136351925076026) (lf 113261375897744) (lf 113261375897744)) (lf 103916265447573) (lf 2040023) (lf 3227925)) (node (lf 32437673631771) (lf 4094074925) (lf 140752254009504) (lf 3211591)) (node (lf 3020234789) (lf 56629748359235) (lf 1957999) (lf 3473779)) (node (lf 11879686315) (lf 7449731147) (lf 140754200363192) (lf 16107044881))) (node (node (node (lf 82814444134824463330082835) (lf 131955623329876) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 105015777091735) (lf 52233044189259) (lf 3326245)) (node (lf 2214830101) (lf 1135011022027194524) (lf 131407277777063) (lf 3473749)) (node (lf 10847144912193109417990) (lf 44535120453701) (lf 132507192058063) (lf 3441021)) (node (lf 4228243495) (lf 12396716465226540220432) (lf 17181958334) (lf 128653061865496)))) (node (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 14698602707) (lf 3293443)) (node (node (lf 30238650343447) (lf 17047535718) (lf 30238650343447) (lf 30238650343447)) (lf 1116994424628740248) (lf 51133398294557) (lf 3424565)) (node (lf 2080595991) (lf 4228358193) (lf 1117024664621220008) (lf 3391845)) (node (lf 128105521160359) (lf 12175328513094859710530) (lf 202317723467824) (lf 14227767303))) (node (node (node (lf 1679533) (lf 128655075131446) (lf 1679533) (lf 1679533)) (lf 1499315) (lf 1540282755446358086) (lf 3293453)) (node (lf 18143619768341) (lf 855787295844221082) (lf 16980353181) (lf 3309887)) (node (lf 10805829789) (lf 4899512387) (lf 139104396091627) (lf 3211631)) (node (lf 129205167038635) (lf 15906480331) (lf 1728691) (lf 12483436602))) (node (node (node (lf 401425) (lf 117661166649416) (lf 401425) (lf 401425)) (lf 828761849185206420) (lf 1745097) (lf 3408153)) (node (lf 50031738707987) (lf 8389107741) (lf 2916420) (lf 3490121)) (node (lf 11611218085) (lf 56630687883331) (lf 62129856897103) (lf 3375481)) (node (lf 11879686309) (lf 14027448523) (lf 208915598639164) (lf 16912449553))) (node (node (node (lf 29139004465171) (lf 119861129461846) (lf 29139004465171) (lf 29139004465171)) (lf 855785096552530070) (lf 12765570287955625001034) (lf 3309863)) (node (lf 6241361941) (lf 4228341791) (lf 1071984270166769830) (lf 3408215)) (node (lf 100617059377319) (lf 1477220814650114056) (lf 140203773485287) (lf 1187845)) (node (lf 11879702699) (lf 14027432137) (lf 141304359002353) (lf 17046896664)))) (node (node (node (node (lf 92369178460297) (lf 126455917625396) (lf 92369178460297) (lf 92369178460297)) (lf 1466419) (lf 51132995624981) (lf 3416479)) (node (node (lf 47830836371475) (lf 17047568490) (lf 47830836371475) (lf 47830836371475)) (lf 34638576115755) (lf 68725718556701) (lf 3359031)) (node (lf 6375858207) (lf 175926021685296) (lf 1630363545428901930) (lf 3539301)) (node (lf 8560081976655523119240) (lf 119860593524939) (lf 141303419363561) (lf 15704342535))) (node (node (node (lf 647215) (lf 17047142454) (lf 647215) (lf 647215)) (lf 29140480991253) (lf 12617996332616565440534) (lf 3244303)) (node (lf 1261021641035644936) (lf 1548349) (lf 52232909938767) (lf 3440961)) (node (lf 1400997) (lf 5167980613) (lf 139104127639725) (lf 3375473)) (node (lf 15772115115) (lf 15906611405) (lf 3080313) (lf 14228267092))) (node (node (node (lf 1450129) (lf 131954818023496) (lf 1450129) (lf 1450129)) (lf 34638307680295) (lf 14295834777) (lf 3277083)) (node (lf 120409073885339) (lf 103916399665309) (lf 23891312676) (lf 3342667)) (node (lf 98967590600869) (lf 118211393167559) (lf 13503521126143666798638) (lf 3473785)) (node (lf 15906218149) (lf 16040714443) (lf 140754468831452) (lf 98966247473176))) (node (node (node (lf 46731190542357) (lf 136353804124246) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974313) (lf 121510733439179) (lf 3522857)) (node (lf 12684861595) (lf 11732412989545260630046) (lf 132506789404841) (lf 3539287)) (node (lf 15503581351) (lf 114912455614601) (lf 140203773485231) (lf 13422362629)) (node (lf 16040452267) (lf 1728595) (lf 17249067249) (lf 109962437656616))))) (node (node (node (node (node (lf 172037) (lf 128654135607336) (lf 172037) (lf 172037)) (lf 3288719401) (lf 6107619411) (lf 1157564759124410608)) (node (node (lf 117110136316053) (lf 136354072559706) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297241) (lf 120960977617050) (lf 3457325)) (node (lf 14832345237) (lf 140200551866527) (lf 136905372803241) (lf 3342685)) (node (lf 22542605918217) (lf 128107132035209) (lf 9372026984762097385646) (lf 16107044869))) (node (node (node (lf 630829) (lf 17047126068) (lf 630829) (lf 630829)) (lf 3691405331) (lf 1531274456545656852) (lf 3383707)) (node (node (lf 118208171548823) (lf 17047683192) (lf 118208171548823) (lf 118208171548823)) (lf 11584825526706189451290) (lf 16980353243) (lf 3522871)) (node (lf 12819095707) (lf 5033730115) (lf 130307900137643) (lf 3506535)) (node (lf 58827831877675) (lf 6241755211) (lf 9445818464107209818288) (lf 10201735192))) (node (node (node (lf 1433759) (lf 126456320278586) (lf 1433759) (lf 1433759)) (lf 103916265447603) (lf 16711868629) (lf 3391763)) (node (lf 12416458905) (lf 33539064504349) (lf 2105565) (lf 3227973)) (node (lf 1859755) (lf 14228717765) (lf 1080994218401956012) (lf 3359091)) (node (lf 3288703013) (lf 6376005711) (lf 17249018089) (lf 15436226662))) (node (node (node (lf 1812127763) (lf 119860995244116) (lf 1812127763) (lf 1812127763)) (lf 1396146124410372118) (lf 16711753881) (lf 3195173)) (node (lf 1286173) (lf 139100905971869) (lf 196819494158374) (lf 3375445)) (node (lf 56628540203047) (lf 126458200129735) (lf 132507192090831) (lf 3375485)) (node (lf 7449485359) (lf 62127843434569) (lf 141304358887615) (lf 117657945423896)))) (node (node (node (node (lf 188423) (lf 17047027752) (lf 188423) (lf 188423)) (lf 7583703081) (lf 6107586579) (lf 3219847)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 1810525) (lf 3162419)) (node (lf 2214846487) (lf 1144019321196298414) (lf 1117024664621465768) (lf 3342687)) (node (lf 1333091880732508168) (lf 58829979639883) (lf 202317723713584) (lf 1187847))) (node (node (node (lf 1679505) (lf 117659958689846) (lf 1679505) (lf 1679505)) (lf 12550840499) (lf 1761367) (lf 3195149)) (node (lf 117659959230615) (lf 103916399583387) (lf 139103053766813) (lf 3522875)) (node (lf 2214846489) (lf 11880072519325024026691) (lf 1071986469458690218) (lf 3441003)) (node (lf 102816082665643) (lf 14027432139) (lf 24830951474) (lf 12214255633))) (node (node (node (lf 1187857) (lf 138550948364346) (lf 1187857) (lf 1187857)) (lf 103915996881045) (lf 1761433) (lf 3277077)) (node (lf 32437539397651) (lf 4094074909) (lf 15772475619) (lf 3342663)) (node (lf 3557105701) (lf 47834058006599) (lf 62129856929895) (lf 3506547)) (node (lf 11611234469) (lf 6375989319) (lf 2072701) (lf 16107315312))) (node (node (node (lf 1220629) (lf 136353669906516) (lf 1220629) (lf 1220629)) (lf 105015642841239) (lf 52233044189211) (lf 3162407)) (node (lf 4093911069) (lf 1564735) (lf 1071984270166999238) (lf 3490133)) (node (lf 11745435815) (lf 40136939708425) (lf 132507192058031) (lf 3473789)) (node (lf 7449468967) (lf 14027448525) (lf 140754603065534) (lf 131951596797976)))) (node (node (node (node (lf 40134926082057) (lf 116560312827956) (lf 40134926082057) (lf 40134926082057)) (lf 797232803100295312) (lf 119861130461395) (lf 3318163)) (node (node (lf 47830836387863) (lf 131957099724906) (lf 47830836387863) (lf 47830836387863)) (lf 1116994424628641944) (lf 68725718605901) (lf 3473717)) (node (lf 6375596059) (lf 4228259873) (lf 1925227) (lf 3424613)) (node (lf 101716705222821) (lf 120410416455883) (lf 132507192107241) (lf 14362001415))) (node (node (node (lf 112161730035856) (lf 131953610063926) (lf 112161730035856) (lf 112161730035856)) (lf 1532083) (lf 1540282755446358038) (lf 3326221)) (node (lf 13745439023113) (lf 855787295844155546) (lf 139103053717709) (lf 3350935)) (node (lf 10805813401) (lf 5167947843) (lf 132507057873101) (lf 3285391)) (node (lf 12550791339) (lf 15906513101) (lf 15168323762) (lf 13422362641))) (node (node (node (lf 663569) (lf 119860189937736) (lf 663569) (lf 663569)) (lf 846776247694688404) (lf 2040021) (lf 3424537)) (node (lf 10404224882845128286226) (lf 68723570810909) (lf 2916388) (lf 3162443)) (node (lf 12148088997) (lf 56630687948871) (lf 62129856897071) (lf 3408249)) (node (lf 12685025453) (lf 14027448519) (lf 208915598639164) (lf 16912621692))) (node (node (node (lf 46731190509587) (lf 126458199326806) (lf 46731190509587) (lf 46731190509587)) (lf 828762948696850582) (lf 12765570287955625000986) (lf 3326247)) (node (lf 6241624093) (lf 4228309039) (lf 1071983720075411622) (lf 3424599)) (node (lf 127005338443943) (lf 1477224663142154248) (lf 131407411994831) (lf 12080021509)) (node (lf 12819243183) (lf 16174948557) (lf 17249067261) (lf 98967321215016)))) (node (node (node (node (lf 109961364504713) (lf 128654940913716) (lf 109961364504713) (lf 109961364504713)) (lf 3691421747) (lf 51132995510293) (lf 3449251)) (node (node (lf 47832446984211) (lf 136355548954736) (lf 47832446984211) (lf 47832446984211)) (lf 94902964506261946789871642) (lf 12839352759550854397980) (lf 3408183)) (node (lf 86441664369572614550798358) (lf 175926021685280) (lf 199018785882154) (lf 3359079)) (node (lf 8560118005452542083208) (lf 128656686547147) (lf 132507192074449) (lf 16107044871))) (node (node (node (lf 9961593105864873607174) (lf 109963645616186) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387141674136125476) (lf 14430134423) (lf 3260687)) (node (lf 1261025489527685128) (lf 4094124085) (lf 52232909938719) (lf 3522881)) (node (lf 1859749) (lf 5704851525) (lf 139104396091597) (lf 3408241)) (node (lf 1053944579064430763) (lf 8707854109071898132676) (lf 3080313) (lf 14362001425))) (node (node (node (lf 1712273) (lf 136352864600136) (lf 1712273) (lf 1712273)) (lf 30239992635415) (lf 16711852185) (lf 3522847)) (node (lf 120409073901723) (lf 139100906021045) (lf 1892455) (lf 3178833)) (node (lf 1368103) (lf 127007486189767) (lf 13503521126143398363182) (lf 3506553)) (node (lf 15906349229) (lf 16040714439) (lf 140754468831420) (lf 100065759117336))) (node (node (node (lf 46732801155093) (lf 138552827412566) (lf 46732801155093) (lf 46732801155093)) (lf 101717107974297) (lf 121510733439131) (lf 3162411)) (node (lf 14832345243) (lf 105015911309487) (lf 136904835915977) (lf 3359067)) (node (lf 15503646887) (lf 15638012103) (lf 140203773452495) (lf 14227767301)) (node (lf 12819226791) (lf 5839167571) (lf 141304224751857) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d52455c17309e5 0x16bc2de87470ee6 0x22be30f876c915b 0x18ec01f48b18ba2) (w 0x18343b2863a9167 0x59c45ac003007e 0x22e616885d2916f 0xda45dc39b0909)) (q (w 0x1b7a45ec53d0a76 0x1d542dd48bf8ec6 0x1bcc461c6271183 0x22fe45f867e918b) (w 0x1a72463c14b09ad 0x232e3aa88c98ee6 0x1824466c7630c59 0xc468c029119f))) (q (q (w 0xa46ac08111a7 0x153c27148d78c12 0xa4307862e91b3 0x52246ec63b11b7) (w 0xed401b48df83fe 0x2386297853303be 0xda471c2e31179 0x54446848e5895a)) (q (w 0x1ba421148e78006 0x133c2db48e98c3a 0x1874349824091d7 0x23be0b2826291db) (w 0x1c62478c09904c9 0x23d626a88f38c42 0x1c9247bc34907c1 0x23ee35188f98e8a)))) (q (q (q (w 0x23f6050809f116d 0x1c5447fc76b0ead 0x15c42fa85e89203 0x6be0d782b69207) (w 0xab62da82ad090d 0xda482c3b50bb9 0x17a2483c3b503a6 0x80c02649098bf2)) (q (w 0x1cae3b9872a9217 0x1404279490d8ece 0x6f4299490f82e6 0x242e1ef890a9223) (w 0x2412489c1e30355 0x10042d749058766 0x245e19f84d8922b 0x1a0a48cc7730e3d))) (q (q (w 0x9da341c65d0e6e 0x1a4a48dc22d0502 0x24762e088ff91fe 0x10d248fc4010849) (w 0x248620384bd06ae 0x1382491c35306e9 0x24961ab843507a6 0x1b4c310875d0b89)) (q (w 0x1b5631186d4924f 0x90a494c71509b1 0x16ba495c009000e 0x189c354492d843a) (w 0x19ce3a986728d53 0x24be36987450eb9 0x1d02498c35109c1 0x1702499c7590eb6))))) (q (q (q (q (w 0x24d626c89019202 0x138449bc9190ea9 0x24ee47986969273 0x1a6249ec76b0dd1) (w 0x1d14376493f8e22 0x24a24a0c4250e32 0x188c37749298c3a 0x9da4a2c4251287)) (q (w 0xa824a3c22d04fa 0x1d5c2df4949857e 0x1ba44a6c61d1297 0x1a6e312869a929f) (w 0x254620984a3090d 0x1a424a9c61d0e41 0x24a433c49559192 0x2c003891e8cf3))) (q (q (w 0x24a63b58768923f 0x19ea4abc56b0bd5 0xb142ea49598c42 0x25761ff842492b7) (w 0xad24afc00b000e 0x1d642de4961845e 0x259635e89638c3e 0x259e3ac875b0d79)) (q (w 0x1ae24b4c61f0eb1 0x19624b5c69d0ee6 0x25be3af896d8e22 0x1c524b8c541006d) (w 0x1dac34949738ed6 0x25de0ff804c92eb 0x17a24a3c179128d 0xc0c15a49798afe)))) (q (q (q (w 0x5e4278497b8466 0x25fe1a984e692fb 0x25c24c0c8af0d29 0x2426c49718a7e) (w 0x250448b49838016 0x19f6312867c930b 0x2304313871f09cd 0x261e22687809183)) (q (w 0x1bb431087191305 0x115c4c4c77f12be 0x186c3214987930e 0x1d8c384461b807e) (w 0x1c261fe84408c87 0x13824c5c2c50ba5 0x1c544c1498d86a6 0x1e242df87570c3a))) (q (q (w 0xfbc1df4987930e 0x263e48c871287df 0x1bca4c8c20f0321 0x1d6c37b49938ee6) (w 0x26563b688b88def 0x13624cbc15f04ed 0x266637686210e32 0x13da4cdc28d0b99)) (q (w 0x249c1ba499d8692 0x267e3a286d2924f 0x13ba4d0c94f0849 0x12bc47249a386be) (w 0x269600b80c091cb 0x16a24d3c44d0f81 0x113442a49a98ade 0x12d42a449ab88c2)))))) (q (q (q (q (q (w 0x13c24d6c3bd006e 0x6824d7c56f02fa 0x12e44b849b182f2 0x121a4d9c5e10bbe) (w 0x1d8c36b49b58826 0x233e46780028daf 0x3541c8838d11a5 0x69c23b847501a2)) (q (w 0x26e64a68768936f 0x22c438b49bb8ba2 0xcfc4dfc4d5137b 0x270e03f82409383) (w 0x108a4e2c2d10ba9 0x10d24e3c75f1286 0x182c46b49c986a6 0x18743b488b891af))) (q (q (w 0x13524e5c5c10eae 0x7ac0d549cd9282 0x273e48084d483d7 0xcfc26a49d1867e) (w 0xffc03f842293a7 0x275e2dd87d293ab 0x13ba4ecc62d0051 0x17d43e749db8a06)) (q (w 0x27762a6854f0bd6 0x277e11082bf047d 0x17043e9845106d1 0x139438f86270eaa) (w 0xe242a6815f0692 0x11428485a9033a 0x137c02f805d00b2 0x1884351826693c3)))) (q (q (q (w 0x1eb4392821f0132 0xa1414584e50f62 0x68c1a9854d02be 0x1f043d385a9033a) (w 0x164223845f0a0e 0x22da272c05f00ba 0x1dd40278091012a 0x110c3e040918f1e)) (q (w 0x13844f2c35313c7 0xc031824093cf 0x183411082bf0546 0xbbc181860f0f6a) (w 0x5a42f587ad0ce2 0x1e3c3ba825b04fa 0x27a60c186ab0d26 0x99422488fd0f81))) (q (q (w 0x13c11c821f052a 0xa563d8878f0eea 0x8bc2f0842b04ad 0xc3414a87ad05be) (w 0xa56021804105de 0x27a414a89dd0fb5 0x15642ad854d0296 0xafc18f42958fb6)) (q (w 0x27764f284e68857 0x15342d38549052a 0x174017802d13ce 0x1c7c34e833500be) (w 0x1f4c2e087550c4e 0x1ee419f87bd09ca 0x1f2c0a5833113c2 0x66c0af89dc852b))))) (q (q (q (q (w 0x1d54313871f052a 0x1f4c02e80590b82 0x1ee419f87bd09ca 0xa560a5833113c2) (w 0x138c272c8c30e3d 0x1c5414a84d49187 0x257603f895c852b 0x1f6a4eec3030bd9)) (q (w 0x99214ac2950bfa 0xbe405089e1843e 0xfc0b4835913cb 0x13c31d86710d9a) (w 0x108a366c1e50f1e 0x1dc202824101ee 0xc01483430446 0x183c306862f0d8a))) (q (q (w 0xea41b683c50d9a 0x13842c6858f064a 0x1a7438f874109c6 0x1d543ac86270c3e) (w 0x1e3c3ba804f0b76 0x18be0c186e90d26 0x114428583690711 0xda602f8059008a)) (q (w 0x1b1619f84570f79 0x137c1b486cd8f72 0x1cc05e43698662 0x1b2400180190686) (w 0x185c04886090c52 0x1e9c3d8860b0c1e 0x9f433286670cd6 0x18bc3d681530512)))) (q (q (q (w 0xdb41e281c70336 0x163c0af83250752 0x196427184e10b1a 0x187c311871f0e82) (w 0x1d543ac875f0c4e 0x13541b487d30b76 0x1dd402e8059009e 0x60c38a814b0f1e)) (q (w 0x1f2c14a87cf0a9e 0x4c432580848123 0x2f414ac0bf0c16 0x10e4001836f0c12) (w 0x99c2d68227043e 0x1e9c3e083350132 0x115422c84430f72 0xda63de878f0eea))) (q (q (w 0xc9c28c81eb0a3d 0x182c304867f0006 0x89411381530cca 0x18be04c843883d7) (w 0x1e9c3e0834907fe 0x1ee4231844b0712 0x19641b4c369067e 0x189c311869d0de6)) (q (w 0x1ec42e287550ebe 0x13f40ce815f02f2 0xcc402f805d00b2 0x192e0a580910f8e) (w 0x1640ce815f06d1 0xcc40a5805f00ba 0x5ac30b867486d3 0x99400181ed0c2a))))))) (q (q (q (q (q (q (w 0x1e3c3ba85ad0816 0xa4466866e8c2f 0x71c0f380ed02d6 0x16542c680bd017e) (w 0x185c21c836d06de 0x2643c78775009e 0xdb40e385948c2f 0x16b410f843903d6)) (q (w 0x1f0404c861704ce 0x1ef422c84430f4e 0x1ee44e9833d066a 0x1e3c3ba83690a06) (w 0x1f1c0c1872d0e2a 0x1d5431386f30d3a 0x19643ac861f0e82 0x7ae2dd875f0c46))) (q (q (w 0xc721b4c3490871 0x199e0e48617838e 0x1832466c8dd007d 0xbbc13d47658eca) (w 0xb3c120831f043a 0x18b4014813100f6 0x24c00186090c16 0x1e3c3ba804f011e)) (q (w 0x4c403d80ba91bb 0x10e41b780bc80f7 0xc205807106df 0xa4316860b0c12) (w 0x110c3e088dd00f6 0x188c37986bd0cb2 0x5443de86270c3e 0xcd43aa87590ebe)))) (q (q (q (w 0x1eb43d389d3067a 0x9f414187b90b8a 0x5e40ce819b0a06 0x192c3e781eb0f62) (w 0x1dd402e8059009e 0x1a4c0a587cb0f1e 0x1c604887c70e2a 0x1c40f5c71509a9)) (q (w 0x1ee419f87bc80e3 0x2762223c451088e 0x1ee4305807b067a 0x189c22d86090ca6) (w 0x102c34e87bd0006 0x16bc133832907fe 0x7ac22387c10132 0x1eb43d38151043e))) (q (q (w 0x5e4145828f0f62 0x14040ce81a302be 0x2443e380710fa6 0x1dd402e8059009e) (w 0x1c63a4814b0f1e 0x1ed4048c2250b5d 0x1f446941eb85be 0x1e3c3ba804f00e6)) (q (w 0x172c1b48388888f 0x1ef41ff805f00b2 0x11843dc436988b6 0x1f5a22dc6c508a3) (w 0x1bc12a464b8ba6 0x194e1ff892d084a 0x116e38a845b09a9 0x62e191818b0181))))) (q (q (q (q (w 0x1352349c48f0999 0x232c13246c58682 0x274c22587b891bb 0x27a60b284e693cf) (w 0x1ef24f5c3310859 0x1c543e089e313ce 0x95c0f587b093cf 0x16ba0f5c0c504fe)) (q (w 0xaf42e949ed8452 0x118c046825713df 0x1ef401589d30f72 0xa4098818a93e3) (w 0xc304860b0c5a 0x1dd40278339083e 0x17720c5c14d0f1e 0x62c26a49f38c06))) (q (q (w 0x19643ac861f0d7a 0x1e9c2e0875f0c46 0x16bc11482bd03d6 0x27c43eb82df0f6a) (w 0x1ef41ff892d0d8a 0x116c3e989e70e92 0x1c43d4814f0f5a 0x62e0a587150ed2)) (q (w 0x13542118339088d 0x23412b49f58d8a 0x7ac3d389f50316 0x52c01589f10fae) (w 0x1c543de83ff125a 0x5340a787ad13ce 0x1d243b480710f52 0x118c046418b8dd2)))) (q (q (q (w 0x194c12a833f0f72 0x1ef41ff892d0316 0x1d24374814b0056 0x1c43d4814f0f5a) (w 0x4c4468418b93ce 0x5c19a80c10006 0x1dd402784550f72 0x10b2329c14d0f1e)) (q (w 0x27b2468c2550b6a 0x194c3d349ed8816 0xeb4468806f010e 0x53c3d6814b0662) (w 0x8b405848d1891e 0x10404382550192 0x1352058c05b00b2 0x188c32c89ed11a2))) (q (q (w 0xb7c3da85c10ebe 0x1da43a487150c96 0x279c0c5845b0fa6 0x1c43d4814f0f5a) (w 0xbc413248d1857a 0x1ec44fac09913e3 0x194a4fbc21d045a 0x5c1ba83770752)) (q (w 0x63c103803e8ca7 0x9dc307815f0c76 0xd2c1a780030c1a 0x43c04c87b10ca6) (w 0x1bc06080bd015a 0x1ee400b89f704aa 0xb7c3da89ed08aa 0x1e3c3ba804f0082)))))) (q (q (q (q (q (w 0x19ec3aa86270d3a 0x19643ae86210da6 0x1e9c2e0875f0c46 0x53c3d6842f0162) (w 0x175c3eb42078296 0x1d2415e88d1040e 0x1f4c03887a90ed2 0x81e0c589e708b6)) (q (w 0x26413381870179 0x874116806f0f62 0x1964103825104b2 0x1d7c31386230d3a) (w 0x2c43d385c10eaa 0x1ea40a787ad0296 0x1f4c4f3842f00e2 0x1ee2058c18b08b6))) (q (q (w 0x183600b820788aa 0xeb4014460f817a 0x18ee16a84d50ba2 0x1c43d4860d0315) (w 0xcd4467863a8c1b 0xdd231dc4d50ba6 0x1352329c3350696 0x18b4014867b867a)) (q (w 0x194c00186090c16 0x4c422a87b90c17 0x183c049860d0182 0x1e3c3ba804f00de) (w 0x1b4c0c5814d0e2a 0x188c32c875d0c42 0x1c43d485c10ebe 0x183622d87d313ce)))) (q (q (q (w 0x183c0c382950c11 0x102c04c82670006 0x8b449687b10812 0x1dd43068257043a) (w 0x1eb43a4814b0f1e 0x1a740c58419029e 0x188c32c87550c4e 0x1c43d485c10ebe)) (q (w 0xa5622d87d313ce 0x61c25589eb06e9 0x99413187d70862 0x101c178863b0f86) (w 0x8bc49687b50816 0x1ec43dc821d0b6a 0x21c13f845d04ae 0x1dd402782950f4e))) (q (q (w 0x1d2438a814b0f1e 0x53c3d6814d0ed2 0x1d54313869d0316 0x17043ae86210da6) (w 0x279c03887a90162 0xc720c3c45b0fa6 0x1ed41788263030a 0x52c0f582df0b5a)) (q (w 0x9fc3d88247057a 0x1a740a787ad0c96 0x187c35e87550c4e 0x7ae15e85c10eb2) (w 0x15342b584e30f8d 0x1f6c3e785f50bd6 0xc8c177820f030a 0x5c3054247863e))))) (q (q (q (q (w 0x13c09884550f72 0x27b4123878f0eea 0x174c3eb82df0f6a 0x189c38f814d0e2a) (w 0x1d6430f86bd0eaa 0x17043ae86210da6 0x1e9c0a787ad057a 0x62c058818703d6)) (q (w 0x1ea422d87d313ce 0x1c63a4876900e2 0x1c2058c54d09c5 0x8b41284187929a) (w 0x22bc38b418b8502 0x1f3c46c87c683d7 0x68c0af85070a02 0x68e02e80590336))) (q (q (w 0x1f6a123c22504c9 0x87c13182ef0bda 0xa140ce87b102be 0x17402c814f0f52) (w 0xa562e585c90296 0x61c218c44d0fa5 0x17260f585d288b7 0xb7c3eb860989aa)) (q (w 0x5c228460b857a 0xda43664451817a 0x1bc12b860b0662 0x116c3e0809908a2) (w 0x1bd432a814b045e 0xa043d8828b0f52 0xa543d6828d0f4e 0x1f4c038861d0d3e)))) (q (q (q (w 0x2644d34369830e 0x1ed4178822504ca 0xa343d887a706d2 0x1a7c14a87ad0502) (w 0x61c3e980710c3a 0x1e9c4fb89a6852b 0xbc4132808f0192 0x95410e822d0f62)) (q (w 0x3260a5805b00b2 0xac05984570119 0x27321b4c7b50192 0x1ee41ff845b867e) (w 0x1e9c22f84670f7a 0x1bc22687c106d2 0x53c3d687b50192 0x3260a581a30f52))) (q (q (w 0x1ec413a83030fb5 0x1e9c228808f0132 0x1bc22687c108ca 0x1eb4064822f04aa) (w 0xa540d187a9029e 0x1a7c39081870fa6 0x52c038861d0caa 0x1c5c26b40718f96)) (q (w 0x1c4c26b40c98c3e 0xa5631286be8347 0x17721b4c90109ad 0x151c2ef44518bea) (w 0x183625385e08c17 0x13da307c17f09e5 0xffc456461f82fe 0x188e1ff84228c43)))))))) (q (q (q (q (q (q (q (w 0x17a2312c28b0b99 0xffc210462d8a9a 0x192e19f84208c77 0x10da32cc20f0b1d) (w 0x26421b46bf918a 0x10401580e28d9b 0x22be47989d28da7 0x94c3d648cf8eba)) (q (w 0x188a468c06f00fe 0x264c3aa4901929e 0x253619f87b8925b 0x63a35fc3ff0d7d) (w 0x1d1c2d749e7841e 0xafc15146278c4e 0x271e4e385c093d7 0x53c11f893b122d))) (q (q (w 0x1c8e3ad872293ef 0x1d22350c75b0d41 0x594271495392a6 0x1874374864a93f3) (w 0x27ee0a784d68c97 0xa4e1498087052d 0xbbc2c7854d0bd5 0x27fe10f823e93fb)) (q (w 0x1382488c4d31221 0x53c11f4a018a9e 0x64633e81909407 0x1cf2502c2c50f69) (w 0x24643b3473d8ee6 0x18743b485d0940f 0x282620386cc8c3b 0x1f4a505c90d0a35)))) (q (q (q (w 0x8b42db4a0d9376 0x123c2e887d6941f 0x28463ab876b0ed2 0x6643e7820f0f51) (w 0x177c12b88d10b2e 0xbbc18f8321057a 0x1eb411685e90bda 0x2d403f83890f62)) (q (w 0x1643d384690d9a 0x1af42dc842f00be 0x10d41a487590eb6 0x1d543b986f3086e) (w 0x253202cc06f0f7a 0xcc402c88d188c6 0x12c43de86230842 0x1d5c3b586e91422))) (q (q (w 0x101c263848f0b7e 0x16ea02cc7db0f86 0xd4c21c49399272 0x28464dd87d6929b) (w 0xfa509c48f0962 0x23f41314a158c7a 0x23f42734a1784ca 0x1e9c23187b90666)) (q (w 0x13c3ba84330132 0x89c45b4a198f1e 0x10e4134826506aa 0x1e3c02787751432) (w 0x1cc45b84e29433 0xd543dc84630f4e 0x13c3ba843906a6 0x9842744a1b8f1e))))) (q (q (q (q (w 0x17bc2a68a1b0866 0x1e9a130ca1905de 0x182a219c09911a2 0x8943d687b505be) (w 0xb40178265043e 0x15ac2ba82ef0866 0x9843e385e90bda 0x1a7437986230842)) (q (w 0x1d143b986e90e4a 0x1d5c3ae87550ed6 0x12fc25e84070b7e 0x135a016c7c30fb6) (w 0xfa0c3c575030e 0xb0431e831d03ca 0x1e9c30884470ea6 0x138c3dc84630006))) (q (q (w 0xcfc1a0833913da 0x188c21081870f8e 0x1ba43a487250d7a 0x1dac3a2875b0e2a) (w 0x16fc3ab875d0eb2 0x15343c7804f0eea 0x192c3ab41878f6a 0xc0c0c342618b76)) (q (w 0x1ec42f485ed05de 0x284c3de84bb005a 0x16425e84bf0fb6 0x131c015802f091e) (w 0x135a015c7c3080e 0x1f1a016c57500e2 0x1534016c02d131a 0x1c7c38c87db0bd2)))) (q (q (q (w 0x1b9c37687730e8a 0x1ef43dc833f0842 0xac3e9845708c2 0x131c3e1848f080e) (w 0x1664a784208057 0x61e377893f0481 0x1ef43dc840104c1 0x269c221844b0fa6)) (q (w 0x1f0c247802b0f82 0x10ce3a287428057 0x26ea223c3490869 0x5cc27844bb891e) (w 0x18f62fd87da8c17 0x18f4506464b8fa6 0x1ba647c86f88d3b 0x17d4377c56b0bd1))) (q (q (w 0x1c66253802a8de7 0x274a392c48f1422 0x17a238ac76b0e2a 0x1b0435347438aea) (w 0x1db435082648d4f 0x1c944d387d28eb3 0x87c3ac89c48e4b 0x24fe107832091a3)) (q (w 0x1c5a32bc75b0cad 0x8cc2db47178eb6 0x163430e873e929f 0x108445886ea934f) (w 0xffc4f6c33f1163 0x28462fd8742941b 0x1bb2375c75b0dd5 0x284e19f8421115e)))))) (q (q (q (q (q (w 0x1ef41ff84610f72 0x165250cc725091e 0x128c50c4a1b841e 0x2664210402b8056) (w 0x2866110823e9333 0x1cca50ec2ef0be1 0x12ec3e947338ec6 0x287e38c87d70056)) (q (w 0x1352510c10512e1 0x288e270898f931e 0x1d32512c93b047d 0x1d8c31c48f591ea) (w 0x16bc4a984e08c73 0xe7c244495386a6 0x53c51289fa944f 0x28a618585ec944b))) (q (q (w 0x23d619f88f51229 0x2456110821f1051 0x28ae0a7833f1331 0x28b610985730b51) (w 0x2463b987470121 0x18923a3c7490b5d 0xbc413147498a0e 0x2122518c225145f)) (q (w 0x4140464a33858a 0xba251ac25504a2 0x10d251bc033006a 0x12d401b4a39878a) (w 0x12dc01b4a3b8966 0xc044854a3d8972 0x183e268860e947f 0xc3e1888047061d)))) (q (q (q (w 0x77c07e8905006d 0x12ac2f089b5090a 0xc42a343118826 0x5fc13d4a418066) (w 0x29160bc82729487 0x1512365c7630d95 0x23822a1c543006a 0x151615d82b301fa)) (q (w 0x163c2e989290e7d 0x29262038866948f 0x146a38fc73d0e3d 0x8bc159473d834a) (w 0x29360de82b29497 0x17c2527c54d0be1 0x1da42e94a518aea 0x2643f247698ed6))) (q (q (w 0x50c0a082b294a7 0x295e0dd82b294ab 0x1b22363c7530d8d 0x1d9400146c98e1a) (w 0x16941db85a88ecb 0x296e2da82b494b3 0x16f452ec7690ead 0x29864b1874094bf)) (q (w 0x18d2531c4070869 0x98a31ac0290e1a 0xfa532c1f103de 0x14e401b46398c72) (w 0x101c4324a678a6e 0x1cb63b5872c94d3 0x1cc234ac75b0d29 0xe6c1f047318e8a))))) (q (q (q (q (w 0x133c2bb852c94d7 0xf642d54a6d8736 0xd8427b4a6f8b4a 0x29ce01a82ec94e3) (w 0x135a53ac1cd0431 0xec41cf4a7782a6 0x86602e821894f3 0x4e20e1c1c31225)) (q (w 0x17410d413980b6 0x85e02e82168437 0x29d21fdc05f07f5 0x1c041405d80ba) (w 0x1600280188107 0x243a00cc05707d9 0x15c1f543ed89a2 0xd0e005834287d7))) (q (q (w 0xd621adc01306b5 0x440b643598026 0x5a6008816882db 0x54a0b5c01102d5) (w 0x1c04241538012 0x4ce0298132810b 0x28a108c0550421 0x13444d740a3801e)) (q (w 0x244e11a8a42921f 0x22da4d7c54f1319 0x3c47e48b78022 0x1846308800291fb) (w 0xa309c6130005 0x186400146158c2a 0x186631980288007 0xa2318c6310051)))) (q (q (q (w 0x18fc01f40298c6e 0xfe320803e8c67 0x1b231bc64500d9 0x191c036463f8c92) (w 0x47e32f811e80db 0x7ca0e5c6870395 0x1a3c11541f38d12 0xcbe361832e8457)) (q (w 0x16ba320c74d0b5d 0x1d3c2d746458e96 0x16be3a885ae8c8f 0x1bea0e5c7450395) (w 0x1c4438146498e22 0xcbe388832e8cbf 0x1aba32dc6c10cb5 0x1b0431f46878d82))) (q (q (w 0x47e360811e8c7f 0x18da344c7730dfd 0x1dac35546378ee6 0x1aae3b587008d1f) (w 0x1d1a036c76b00d9 0x1d6c32246af8ed6 0x19be3b1866e8c8b 0x1aca33fc7630cfd)) (q (w 0x1d8c11546b38ec6 0x18ae3a9862a8457 0x19a2326c7530c99 0x1d4c30846698ea6) (w 0x1a3639b868c8c23 0x1862309c7370c25 0x1cdc31946198e6e 0x1b0638686da8c67))))))) (q (q (q (q (q (q (w 0xfa30ac70d0c29 0x1adc33b403f8e1a 0x19b635b866c8cef 0xa2001c6b70005) (w 0x3400240298d6e 0x7d402e400580a2 0x7d610f8a7680bb 0xc7235bc14d09ad)) (q (w 0xbc40b2826312d6 0x74c29946c3844a 0xbc418e46db8a5a 0x1bfe1108a028df7) (w 0x1b6e29686db0a95 0x1452380c9810ba5 0x1c0e27884f706fe 0x1c363f480991061))) (q (q (w 0x1c4626982310b6d 0x225439bc54f0a31 0x14ba3a2c89d1146 0x13da3a3c1bd14ce) (w 0x8040a4474b82fa 0x26421d474d83fa 0x21dc2a7851a8e9f 0xa8a3a8c87910f6)) (q (w 0x6f42a2475385e2 0xbc4162831c8eb7 0x1dae11282628ec7 0x1b6237fc2bf0dfd) (w 0xd0421046d98c22 0xd6c00186ce8ee7 0x1bfa1adc0130796 0xf2e11085af0d36)))) (q (q (q (w 0x1a2439589b70a35 0x1b0e10786c28d9f 0x20f23e1c7c30099 0x35446947e985e2) (w 0x82c0d381ca92d7 0xd8a0e5c14d0582 0x83c18e498187be 0x280e1078592936f)) (q (w 0x103c20680d31169 0x5b60b6818e9487 0x22d253ac2bf0481 0x10343574a7782c6) (w 0x29f62a7865894f7 0x235a53fc40f0c21 0x1bfa540c403080a 0x158c277495592aa))) (q (q (w 0x1dce24887729507 0x1772542c33f1029 0x177a188c4ab0622 0x247450c4a87917a) (w 0x5c1bc4a89829e 0x2a2e00b818e86f3 0xb1c546c0810481 0xffc32242c78442)) (q (w 0x2a461ff8436951f 0x1a0e06c86830359 0x2a4e0f381ef0319 0x138254ac0cb090d) (w 0x189c0d14a978692 0x2a661ff88808347 0x30254dc33f06e9 0xf4421a4a9d80fa))))) (q (q (q (q (w 0x101403c842287a3 0x127c30c8704953f 0xb2e16585d2893f 0x1fc3ab897514e9) (w 0x232c3b547058b7e 0x22a465c1650b7a 0x5ec1394a7581f6 0x2a8e31986629543)) (q (w 0x11ea4cec15f1339 0x134c2db4aa5872a 0x2aa61f4858c954f 0x174a555c3ff0869) (w 0x102421a4aad8592 0x2a8e5518132955f 0x22d2558c34b155d 0xdca559c2f305ea))) (q (q (w 0x1adc46d4ab586a6 0x2ae61d88344956f 0xa8a55dc1650ed5 0x7bc0c74abd8452) (w 0x8d455041e783ce 0x34424888d29543 0x2afe23d847501aa 0x2b061f580290dc9)) (q (w 0x2b0e009800f0871 0x16c02f87250999 0x15c02a85928e4b 0x2b1e4798640958b) (w 0x2a6a564c3db06c5 0x77c1744a9b802e 0x2b36104831c9597 0x1dc2567c9430c8d)))) (q (q (q (w 0x1a2423a4ad18d0e 0x3ac24f4ad38ece 0x2b560e281ac81d7 0x16fc47fc8ff0481) (w 0x222256cc07f15af 0x178256dc4b10946 0x100423b4add8c06 0x2b7e2b184f088ef)) (q (w 0x2b860bc8285033d 0x2b8e204834b0871 0x2b9613281ed04cd 0x2b9e1e7811d1165) (w 0x17c2574c1250155 0x1c7c2c74aeb8afe 0x2b9e46d8ae695db 0x2b9a577c3a907d5))) (q (q (w 0xa041394ae78026 0x2a0e2678a8295e3 0xd0a579cac709a9 0xc0c1594af5874a) (w 0xb4c1d58ac095ef 0x2b062e985d105aa 0x99457282f90c71 0xb54098832295f3)) (q (w 0xfac55b86e095f7 0x2b1e56389fa956f 0x32257ec9730e7d 0x7a40d54aff829e) (w 0x2986530858c9603 0x2892361c2c50d85 0x74415d4b0385a2 0x23b434f4b05856a)))))) (q (q (q (q (q (w 0x1a7a583c26511db 0x101c3224b098d5e 0x1db438b84d49617 0x1fc0c38424961b) (w 0xeec2ee4b0f87fe 0x992588ca3d006e 0x2c42589c2f11612 0xda588c2e105c6)) (q (w 0x22d258ac2e505ce 0x9a258bc35506ae 0x1a9c0c780bf062e 0x1be437e89590cb6) (w 0x2641a980170c5e 0xc42a446fd82ca 0x21c1294b198066 0x135a58ec28d1637))) (q (q (w 0xb4c2ec4b1f82a2 0x4e409185ec9643 0x2c96093830c9647 0x234a593c6270ecd) (w 0x204594c3410672 0x2cb615f8b0e9657 0x83c06486bd0639 0x19243174b2f829e)) (q (w 0x83c37d4b318c8e 0x1c0638082408df7 0x2c3a599c5c70999 0x83c0c64b3585a2) (w 0x245e0a78916966f 0x1d8c59cc7690d75 0x54a3b1c2c5041e 0xc1c2f64b3b8cca)))) (q (q (q (w 0x2cfe0a78368967b 0x22b25a0c41b0d5d 0xb2452f4b43880e 0x824532858e968b) (w 0x2d262fb85ec968f 0x3cc3114b4b85de 0x3b43114b4d81ee 0x2d3e5a6831f01e2)) (q (w 0x2d461d483ab0c75 0xc725a9c5f70bd1 0x230a077c32101de 0xd4c3174b5582ca) (w 0x2d66353826696af 0xf345adc3270725 0x2d7624d85d0879b 0x10b2358c6190d61))) (q (q (w 0x24b421c4b5f8826 0xf6c27b4b618b7e 0x1fc0c389d496c7 0x2d962fd85ec830f) (w 0x1a644c9896d06dd 0xffc58782410d22 0x17dc2f5436f80fe 0x2b661688ad896cf)) (q (w 0xc7a215c2f10855 0x17a24b3c5bf12ce 0xb3c5464b698bfa 0x2dae1018312951b) (w 0x8fa5b6c0790c7d 0x108a30bc2cd0c2e 0x95a5b7c4010926 0x4b42664b7185be))))) (q (q (q (q (w 0x2fc24783e316e7 0x267c4b6863b06f2 0x1a7c35186a5127a 0x2ce418e46a3802e) (w 0x2dd62fe85ee9673 0x89c5bbc4050d5d 0x8a417a82a296f3 0x7b40f2831c96f7)) (q (w 0x2df6338816883db 0x1aea5bfc48f0ba1 0xb445234b819252 0xc0c2f84b83841e) (w 0x2e1e1998424970b 0x16762f8859d0bd9 0x17c25c4c1f70431 0xffc21c4b8b8af6))) (q (q (w 0x2b862808ae0971b 0x14b25c7c6050b99 0x17b25c8c39b0ace 0xd341ba4b938bea) (w 0x2e5619a84d8869b 0xafc512c2211449 0xd3600b834c972f 0x19625ccc4c7090d)) (q (w 0x2e6e2dd875d0866 0x135254dc3531535 0x6241904b9d8672 0x5340c64189817e) (w 0x12fc5484b9f8416 0x34c17a811e9743 0x2e8604b8ba0823f 0x91257fcaff0ed9)))) (q (q (q (w 0x245a5d1c2cd02a2 0x133248bc33f1282 0x49405649418b36 0x245e03f8916974b) (w 0x26405d4ba787fe 0x2eae0a688d29753 0x2ea5b9cb730175 0x2eb604b84370226)) (q (w 0x10da5d7c6b711a5 0xe221e7c439079e 0x239a1c4c3f909f6 0x17725d8c3410672) (w 0x17dc2f04bb38bee 0x133c2ba84f6976b 0x2ee607f80e2976f 0x3824f9c4b113e5))) (q (q (w 0x75c10c4bbb81fa 0x2efe1dd8344977b 0x1332272c4e5135d 0x2aba5e0c05f00b6) (w 0x8344664aaf864a 0x21dc55d88429787 0x59404c87ea9577 0x2f1655d826304ca)) (q (w 0x2b25e3c54f103d 0x9cc13b8bc98252 0x98a5e6c5b51797 0x2de43084bcf843e) (w 0x213c517883a97a3 0x5de0bb84f0945f 0xb9c2f04bd389fa 0x10044564bd5917a))))))))) (q (q (q (q (q (q (q (q (w 0x1774171897097af 0xb842ef4bd98bc2 0x2f6425a8a3b12e2 0x29fe2068a7e97b7) (w 0x2f761de8109006d 0x2f7e182857d0be1 0x148c0ee88df0a89 0x186c39d454589a6)) (q (w 0xb6c16e803691bf 0x2f8e0de853097c3 0x1732525c2df1495 0x20a25f2c507050a) (w 0x1a7c4784be7858a 0x18f45e04be98d5e 0xac5e0463d8056 0x2f0624985d08057))) (q (q (w 0x1f4c038c07106d1 0xcc426a4beb8c7a 0x2fbe24b85d097db 0xc7a5f5c4d317d5) (w 0x65413a4bf1825e 0x17dc3ed4bf384f6 0x1c6402f805b099a 0x13bc0ca85148e33)) (q (w 0x1fc22d4bf589ee 0x27f64fe831c97ef 0x2fe61e383d30b19 0x1ee25fdc2d30639) (w 0x1f042258bfd93a2 0x1f5a218c7c10862 0x264234ec7190d3a 0x23c43d847c1802e)))) (q (q (q (w 0x10c24c8c2ef0606 0xb1452f4bff8c42 0xf461e983d09803 0x1f1c50189470f51) (w 0x28123e3c357078a 0x7c42f8831d0606 0xfac10485930a9a 0x1e3c02786e11166)) (q (w 0x297a502c7190fae 0x24fc0024c0385a6 0x4bc21b80bf023a 0x236c3148a05012e) (w 0x1f3c234836b1806 0x13c3ba87db0bfa 0x12741ff842f0832 0x10cc2dc869d0936))) (q (q (w 0x25b43aa89930eba 0x16fc3b082950ebe 0x10c438c87d70f4e 0x9f41818274927f) (w 0x1fc16287ad0f6a 0x1d7c4b680c112ce 0x297c18a83190b7e 0x87410787a9000a)) (q (w 0xf1c21a47a986d6 0xb443d685910f8e 0x23c1e8875d0866 0x297c3aa8993079e) (w 0x11a446d86290f52 0x1f6c2fe87cf1806 0x2ffc49f83cf011e 0x10bc20c804f0eea))))) (q (q (q (q (w 0x1a7424d849d07fe 0x16fc3aa89930b72 0x10c438c87d70f4e 0x186c38784c08c53) (w 0x1c6452f87d68f53 0x4bc0c4816a8f5b 0x236c57388b304d2 0x1e3c3ba86350cea)) (q (w 0xe42604189809e 0x1c3c5e883550312 0x1eb416980290c62 0x2643668439079e) (w 0x25b414a86290f62 0x1d7c3b088c91326 0x1dd42df87570eaa 0xffc3d3878f009e))) (q (q (w 0x126c249849d0862 0x13e38c87d70d3a 0x192a0c4caff1171 0x2dfc266404f809e) (w 0x1d5c494805f00b6 0xf3e38c87d7009e 0xf3c4eb804f0055 0x17c02d86928057)) (q (w 0x1ee41ff8260809f 0xac23287d308c6 0x162027c04f0e4a 0x118c5fe43cf87fe) (w 0x13c01585fb0fa6 0x13e106858e8057 0x2f0a218c2090b1d 0xac3ed46298412)))) (q (q (q (w 0xb5424e85d48057 0x187630e86f48d27 0x133234ec119086d 0x16e02f805b143e) (w 0x244202fcbeb0b6d 0x1140178413073a 0xac4f187bc805f 0xbc11b805e873b)) (q (w 0x1c401587bd0a9a 0x17c202fc05b0c96 0x16dc10e8991005a 0x1d5c4b9805f17d6) (w 0x1d54464875d11f2 0x17ec3e9839d0b76 0x11643d3805b0fb6 0xad2016c02b0f7a))) (q (q (w 0x104c36985b513de 0x1c643eb802b0f7a 0x26ec236851880e3 0xbc3d887cb0d9a) (w 0x1f0c03885e70606 0x10402283fd0826 0x1cb4494805f0086 0x16ec3aa89930eae)) (q (w 0x1f4c1ce87190fae 0x1e9c02d87db0bf6 0xb401587bd08b2 0xbe078831e805b) (w 0xb1431e8a5f0fa5 0x1c643eb802d0f6a 0xae01587bd040e 0x2bc2016c5350bb9)))))) (q (q (q (q (q (w 0x87c4784041845a 0x1164b984d48087 0x1bd202dc14b06d1 0x237c2b0405f8d5e) (w 0x81e178824680e3 0x1102123c17104e5 0x21c12b439d882a 0x192e0de852e8c7b)) (q (w 0x179216cc6b105b1 0x3243b646b185be 0x1c665ac87288da7 0x952392c3631155) (w 0x1e3e04387758512 0x1c023d3c2c50df5 0x8b451a47018592 0x8cc18182728f5b))) (q (q (w 0x1ed609d84f28f63 0xc723dcc4110b6d 0x94c13982bd05de 0x89413347bd845a) (w 0x196e32d86f08f87 0x2242378c02b12ed 0x1323e3c80b02f2 0x1f2e4d1804d8056)) (q (w 0x2bda3e7c3db06c9 0xc9c57a47d38466 0x1f6e2698be28faf 0x2f4a3a5c4d10e95) (w 0xcac1ad48ab8ade 0x460088a768657 0x2ec21adc013162d 0x245d548df8012)))) (q (q (q (w 0x259e2008abe927f 0xda4bbc057156d 0x1324c8c02b01f6 0x2c0c40049a38402) (w 0x278e2fd85e893af 0x682502c1291215 0x23b44784a1f83ee 0x108c2478b7291db)) (q (w 0x1a7c352893d12da 0xffc04c807f11e2 0x119c3f946a5843e 0x80c2c14a7790c2) (w 0x2afe2be85ea956f 0x2afa573c57b0bd1 0x5d41394abf8612 0x2bd619c8a1695e3))) (q (q (w 0xefa201c40311a9 0x20721bdc37b06fa 0x3821bec821178e 0x2356246848501fe) (w 0xe7a57bcb270ba1 0x89440843b38766 0xffc5094aff9026 0x2c5e1a98a229607)) (q (w 0x24a44c54b59867e 0x2dfe19f8a2296e7 0x85a5d5c173033d 0x18ea5d8c5a5039a) (w 0x17a25e1c76d0dd6 0x18543354bc78ae2 0x19a40fa8b4697a7 0x2f8e4ec86310c72))))) (q (q (q (q (w 0x24a416a802f0bb1 0xbe3b082950eae 0x1766169820d0639 0x54c0b4866f0cc9) (w 0x10cc47c865909c6 0x163c28d81e9041a 0x10cc2a7836909c6 0x89445641e991f2)) (q (w 0x2ff611286ae97d7 0xae25ffc127090d 0x4940704c0581ba 0x30262c085f0980f) (w 0x1d9403b80cf0c7d 0x36c243407791b6 0xac1cc80370952 0x26bc374843a819f))) (q (q (w 0x2f542ee443b86a6 0x2c54543463f8056 0x1ba601584ad095e 0xd12605c2f1142d) (w 0x8fa606c42d08aa 0x1a6c131818d062a 0x1c4c38e88c90cfa 0x6360b2814f09b2)) (q (w 0xc1415981fd0be1 0x303e07f8c06847f 0x1054246839d090a 0x13c2609c3dd1823) (w 0xac13b84f3140a 0x16662cc894084ef 0x250601588bd0a5d 0x9660ef81dd04b1)))) (q (q (q (w 0x95a502c02b17c1 0xac58a85df03ba 0x30562fe85ec97c3 0x305e15d80fd01c5) (w 0x13d260cc2211159 0x49c5dc44f586be 0x238a5dcc2b90566 0xac45e48e38056)) (q (w 0x238601588e0917b 0x242a01bc02b006d 0xac00f490b8056 0x76015801c803f) (w 0x2392483c02b120d 0xac4b848e58056 0x26b601589ac92e3 0x28824d9c02b1365))) (q (q (w 0xac5334a218056 0x28ee0158a3a94cf 0x28f251fc02b147d 0xac3ad4a3d8056) (w 0x1d1e01587468eb7 0x2a1a188c02b0621 0xac58a4a878056 0x2c460158b10962b)) (q (w 0x2f6a5ecc02b17b1 0xac5ea4bdb8056 0x2f760158bdc97ab 0xaca015c02b0a89) (w 0xdc09382e10362 0x282c2e9454581c6 0x2f6e3018bda9417 0xa4e128829304ad))))))) (q (q (q (q (q (q (w 0x28f444082df1769 0x87c40c84110362 0x22042a68b85105e 0x16f43aa83fd0c4e) (w 0x17d45ec4c1b8822 0x1cb460d851a983b 0x21e40d285bd0eae 0x2be260dc411037a)) (q (w 0xc0c41782270136 0x235c085804d15d6 0x135c0e489d90c72 0x1e0443d87510aa6) (w 0x1cb44b987bf0f2e 0x21e43aa88c90eae 0x15341c7839116d2 0x146c28f8499092e))) (q (q (w 0x306c43f85d30ba2 0x6dc0de88791102 0x10442098875034a 0x16f43ab872d1252) (w 0x55c22c82968ea3 0x22e440c825704a6 0x1f4c09380e301f6 0x174c15e82b90566)) (q (w 0x16e420884130b6a 0x1d442de87571252 0x104c5dc8bb48b73 0x43c5f14c1b8b6a) (w 0x87c120826501da 0x2064107820d0746 0xb8418f831d006e 0x306c15e82e305be)))) (q (q (q (w 0xc14417804d0782 0x1e041778303060e 0x25d44b987bf0f2e 0x23243ae84330eae) (w 0x16f43b082950eaa 0x21ec3a885b910fe 0x16e443f8b490822 0xb8451e47518822)) (q (w 0x17d460dcc1d1366 0x16e443f8751183b 0xed42a545b98822 0x244429788e303be) (w 0x16e444047518b62 0xe3446645b98822 0xb8c1708036983f 0x16d404482569843))) (q (q (w 0xbbc2f688809847 0x309e0bf8876984b 0x210c614c3fd1831 0x2b72615c4110b72) (w 0x12e46158819162a 0x10444f9853f12e2 0x1bec3de882e9857 0x83c15e824b049e)) (q (w 0x22043b08295176a 0x21ec2dc88430b7a 0x56451e813b1856 0x92e20881571002) (w 0x92c40c891d13bd 0x10442dc88430296 0x9540438bcc8497 0x83c417880104fa))))) (q (q (q (q (w 0x2d2c150831d044a 0x16c42da8149034a 0x10a45da46fb8822 0x16d437d82bd04ae) (w 0x309a37dc4111086 0x189c112882f03d2 0x10a42f288bd10f2 0x16d41fe8c2304ae)) (q (w 0x1bec39687550eba 0x1d5c3478761052a 0x210c61488190b7a 0x1044615887b0496) (w 0x5c440041e98b72 0x27f43b5820f105e 0x21ec42185f7184a 0x1bec0f482bd02be))) (q (q (w 0x1a3c21988c9052a 0x1d5c3ae87550ec2 0x92c61488190b7a 0x16e44218c2b10f6) (w 0x7a620888810822 0x132125c4b11765 0x300443f41b98372 0x16e442181e90853)) (q (w 0x260427941e98822 0x14fc58a45b989e2 0x1bee2f085dd0a7f 0x2c523dec1d1037d) (w 0x24762ef85dd096e 0x2f3229fc9b30a7e 0x12c45da498182e2 0x30960a08532976b)))) (q (q (q (w 0x121406e8399006d 0x124c23c4c27890e 0x30a61ff8b6088f3 0x30ae2bf85810099) (w 0x6060c0830904e5 0x2f2616c3d706c5 0x25be00b85c512de 0x2bc6116827d15e1)) (q (w 0x6840cf81d50431 0xa8c2478a948433 0x15fc5384a9592b6 0x29c60bf84d1009a) (w 0x2912617c20f148d 0x18c2618c22d04fa 0x76410b4c338cd2 0x13261ac5a90b46))) (q (q (w 0x2a722b7c56d0ade 0xccc4b34a9d8262 0x30de0548c2a92cf 0x9e618580a504f1) (w 0x140c27ac57f09e9 0x9e614182789873 0x2ab4568cad10545 0xc2c0264c3b8592)) (q (w 0x17b461fc309187b 0xc2c5384c4192f2 0x30dc4894a718612 0x17c2538ca710be2) (w 0x1fc3ef4c378616 0x14fe2fa853e9887 0xbf24b5c0d112d5 0x8a431346b58d6a)))))) (q (q (q (q (q (w 0x311e1148610988b 0x21d25d5c1571755 0x312631d84210802 0x312e216806f15ad) (w 0x177a5b8c22f16e1 0x1082626c2e50a82 0x1b1454f84270806 0x100e19f8973127a)) (q (w 0x58c213c55b09c5 0x31463968720989f 0xffc1b986d50c8d 0x124c441437386a6) (w 0x7fc1894c539126 0x4a409282ba83ff 0x30165028c0498ab 0x8bc297853714ce))) (q (q (w 0x14b61de852c98af 0x179262cc8b704c5 0xe0c1a34c5b9842 0x95c144808c98bb) (w 0x16ec4534c5f84a2 0x16da630c8f30eba 0x318426a4c6389a2 0x223c1a9885c98c3)) (q (w 0x209410f818c98cb 0x636449880d1076 0x2102633c0e10911 0x21ea634c84307fe) (w 0x2052635c86d07fe 0x207440c881f135e 0x31be07d80e098db 0x1222638c3090099)))) (q (q (q (w 0xb145234c73824e 0x2274451820f0a9e 0x203c454889510a2 0x80c0fd852e98eb) (w 0x31e6183804c98ef 0x6dc0a44c7b860a 0x21fc27288a098fb 0x31fe430889b1126)) (q (w 0x1fc421dc0990875 0x217c44c883910fa 0x318a640c89f1122 0xd41754c83846e) (w 0x7ac4c54c858066 0x32264e98860990f 0x1dbc4c54c8b90e2 0x2bcc4798c69191b))) (q (q (w 0x24644d74c8f89aa 0x220444a88630e26 0x324644e88a309aa 0x94a649c16511b1) (w 0x273c4264c958512 0x32661688b2e992f 0x217c43e8ab51121 0x23cc36a875d0b82)) (q (w 0x8b412a4c9b8e36 0x3276025830c84ab 0x1c1641282210e09 0x27aa64fc2210c41) (w 0x10ec43649eb8442 0x20b442988690fca 0x1f8221dc86b10ca 0x2aec4004ca18dfa))))) (q (q (q (q (w 0x13944404abb905e 0x227443188a3112a 0x83c2a78aec9947 0x16f411088fe95db) (w 0x95a47fc851104e 0x49c0704ca5940a 0x89457940ff81fe 0x32a64df88a4994f)) (q (w 0x123207fc0ff0919 0x232c4064c07980e 0x213c41d8893114a 0x32ae13f82549197) (w 0x202c44f8b831045 0x32b610185e89707 0x21fc44989af1141 0x2082657c89b10c2))) (q (q (w 0x2643f04cb198da 0x42412b4cb39086 0x8845674cb5820e 0x21f441183ff0c76) (w 0xda567c86f109a 0x8bc6524cb78952 0x29ae2bd8a6a994b 0x121265cc1b50a61)) (q (w 0xee655c83450772 0x213c41d82f11195 0x2bfe48a8afe9197 0x32ee26981b30a61) (w 0x6e626981b90a5d 0x2bca65ec23118c5 0xa0c0564cbf87fe 0x5d60ba827304f6)))) (q (q (q (w 0x104c62e4cc1809a 0x211c556881c98bb 0x33160aa81489987 0xe0e62e83830771) (w 0x20e262ec74b0099 0x3d402c4cc7844a 0xbc441640599342 0x332e17888369993)) (q (w 0x20e2619cc3302a5 0x202c448889f0d86 0x16d43a646c3909a 0x5ee0bd827a8e9b) (w 0x333641589c91065 0x20ba495c92b0eed 0x20dc419883509ca 0x36c01b4ccf9056))) (q (q (w 0x6ce29581b30912 0x1fbc41b8c650c5d 0x21dc36687ea99a3 0x8b413e825099a7) (w 0x122409084cc99ab 0x2a6654c887299af 0x3366428898b1151 0x95a66dc7e910a1)) (q (w 0x24bc1bc4cdd80de 0x338611a85b699bf 0x28c2671c4150909 0xa340464ce582ca) (w 0x205a673c25704a2 0x2072674c7ff172e 0x209a675c8050dfe 0x20e2676c80f172e)))))))) (q (q (q (q (q (q (q (w 0x31f40264cef999e 0x33c606f848898fb 0x28d2679c14109ed 0x174a67ac5cb08ca) (w 0x6f415d4cf78ede 0x33ee666882e99f3 0xd1a67ec72d0a35 0x1bf43fa4cff89fe)) (q (w 0x203c4318881107a 0x6c40a44d01912a 0x31f40be804c9a07 0xaea682c23709a2) (w 0x34260268d0781be 0xda685c237037a 0x121424383b101ba 0x343e30488a49a1b))) (q (q (w 0x522688c331139d 0x6660b882730332 0x33e2689c6091151 0x8dc5264cf9846e) (w 0x34561ff89c8949b 0x344a68bca050565 0x344e42888a9058a 0x335a68cc6591019)) (q (w 0x33944154d1b8c0a 0x347641f87fd10b2 0x329411781cf1a2d 0x345e1f983e0839f) (w 0x347e502822f19cd 0x17b2680ca991a01 0x11fc5824d21898e 0x27e44174d238b6a)))) (q (q (q (w 0x208a692c80110ee 0x76c1764d2785a2 0x34ae30886809a53 0x1102696c67302d9) (w 0x129465b4d2f8f9e 0x295e63b8a56996f 0x253263bc5b50575 0xe142664d3187fe)) (q (w 0x123c1c58484870b 0x1b0636086849a67 0x34d618082ff0099 0x21fa2f7c5710bdd) (w 0xae269bc86106a6 0x309c24485b50a4e 0x34ee08e80109a73 0xdd41bb83a90031))) (q (q (w 0x110200cc61b0dca 0xb14617444186fe 0x34f60248a26985f 0x1fe641b89b70ff1) (w 0x27c408a8067116d 0x29d269fc22513d6 0x4e26a0cb5f08ba 0x35160908d4381f2)) (q (w 0x351e25386030df5 0x175624e8b4d0ba9 0xefa105c20b17f5 0x12941df4bfb8732) (w 0x352e29b83991a93 0x21c26a6c1b5006d 0x3746a64d4f8d8a 0x281411782b50566))))) (q (q (q (q (w 0x354658a85e49a9b 0xc826a9c3c509c1 0xd6a6aac05300aa 0x8dc3ad4d578452) (w 0x2c542f0475b89a6 0x352e1fb8d4a9ab3 0x32e62d8847d1971 0x30161178c05006d)) (q (w 0x356e60283990a61 0x13326aec3990fb5 0x32dc69c8d5f8206 0x15a40dc4d6181ba) (w 0x4de09b84688373 0x134c5c881b90099 0x2e4614487f08373 0x1443df835306ed))) (q (q (w 0x8d4123405180ae 0x210c1108818848f 0x358e15f831c86ef 0x26d26b2cb010a35) (w 0x26cc2ee897101fa 0x1bc3114d678956 0x1464628898c9ad3 0x1214221838b10fa)) (q (w 0x217c25184131122 0x35b611086269ad7 0x27fa0fdc1fb0569 0x25c249dc4d91276) (w 0xae26afc5a11abe 0x26ec4534d6f846e 0x258c4534d719152 0x37453381b89ae7)))) (q (q (q (w 0x8dc52682b9024e 0x15641c941b9837a 0xce40d5851b0a3e 0x22a424d889d18c2) (w 0x14244e888629aeb 0x313a6bbc873114e 0x16f46ba875d11f2 0x35dc44e88a7101e)) (q (w 0x126c4ec867f0dae 0x1e343ec846b10e6 0x35d66b888a90532 0xeb41d58c9b0cf5) (w 0x115424f88630886 0x10643c687d908d6 0xb4c39788951aea 0x1db445485d301ee))) (q (q (w 0x6e60dc8d711ae6 0x22a40dc898b10a1 0x22a20dccd730eda 0x8dc68149ef93de) (w 0x1db44f781b89937 0x180c30641b99ae6 0x2f6c0dc49ef8372 0x351e6a381b89a07)) (q (w 0x1f64357841d0805 0x214411087a50f1a 0x1d5c284886310e6 0x2c7c5af88270b7a) (w 0x1d5c037897317da 0x2a242de8ad7101e 0x229c6a388270442 0x340c2538851057a)))))) (q (q (q (q (q (w 0x356a0dcc1b913de 0x3572201c13f027a 0x311446b441d8a6e 0x2a264ec89ef9502) (w 0x12825f6c1bd0291 0x1362250c0290e0e 0x2d0424f4707847a 0x174416b823b075a)) (q (w 0x209c0a889290ba6 0x1a4c1698c329683 0x1b14622c9290ba6 0x143c0c1845510e6) (w 0x135c3c687d90a1a 0x22a40dc875712e6 0x135426b8b410472 0x1f64235875712e6))) (q (q (w 0x229c2dd88a90f1a 0x1ba6374863e9683 0x522681c3f517f5 0x3ec24484d30a4e) (w 0xb9c1288257032a 0x8c40cac0331aa2 0x351e45e85e48a4f 0x12b62568c210bbd)) (q (w 0x356e26b88df09a9 0x129c1c18d0318b5 0x35ce08781329ae3 0xb1c47f80791ab5) (w 0x1f646b88851057e 0x25cc22a88730f4a 0x209c2df875712ea 0x129c1c18d031aa2)))) (q (q (q (w 0x214415f88fe9a07 0xda40a5852691ff 0x340c45e84a70a1e 0x2d040dc850d114e) (w 0x356c1118b768a4f 0x1d5c4b9845510e6 0x39c29388270b7e 0x2d042868d03117a)) (q (w 0x6e445387a50fb2 0x14644b1872e8a4f 0xefc5bbc38b12c7 0x153c2538d5107ea) (w 0x27941ac43bf913a 0x19bc365863902d2 0xd661e283eb0dbe 0x23242c78a010412))) (q (q (w 0xd0419c843311f2 0x230c530875d0eaa 0xefc41385bf139e 0xdac1c1845510e6) (w 0x22742a787a50fb2 0xda40a58c5e877f 0xf1652082df045e 0x8a449286d90725)) (q (w 0x1abc47c89930e8a 0x1d5c3ae87550e5a 0x31842dd83410672 0x1e943c688811532) (w 0xe4e4398895114e 0x21441c98b7719c5 0x129c453846b078a 0x228c44a889d0a9e))))) (q (q (q (q (w 0xc941ac439388aa 0x23242c78a010412 0x1d541d4843311f2 0x273c4618a610eba) (w 0xefc1c988270b7e 0x60c293889d0a9e 0x2d04286836b0a1e 0x228c45387a50fb2)) (q (w 0x237a0dcc8950372 0x7942c7435980f2 0x23e4219855709c6 0xe4e2b28b6883cb) (w 0x17f40dc43bf8372 0x149e2b285e8878b 0x2d7a365c4a70059 0x1104697474598de))) (q (q (w 0x31bc093859c91bf 0x12325a0c9b516be 0x237e094812711be 0x17a42ce85731879) (w 0x15cc18485ea96ef 0x121455c8b408bd7 0x6e420984a308aa 0x31862b9804c9683)) (q (w 0x17b42f488df178e 0x49c0264d03882a 0x2f1c2f4859d0ae6 0x167461f8afe8ae7) (w 0x121c1fe8627178e 0x174424787550ae6 0x3822b9c7571252 0x167c09384cd026e)))) (q (q (q (w 0xa8a09bc5e90b3a 0x123c09b4d2f844a 0x16ec3ab89290ba2 0x6e41e28b411a06) (w 0x11a40618c94826f 0xe7c2cf8c85099a 0x12242da85e9178e 0x123c2b98137090e)) (q (w 0x24a428983bf0ba2 0xf1468185bb0eae 0x263209bcb410372 0x218443f84698c5a) (w 0x1d7447c81371126 0x6e41e28d030b76 0xcc07c8a26826f 0xe142318bc71646))) (q (q (w 0x232c5e38b768a27 0x1424289848f1376 0xf141df81b9026e 0x17a42cb8450826f) (w 0x21944c68852877f 0xffc6b6445190d2 0x144e4298855102a 0xf1409b84a7077d)) (q (w 0x102c45b41378372 0x189a2b9c6af0812 0x147a465c4e704be 0x69436b851b079a) (w 0x3dc0e482b313b2 0x135c00583ad057a 0xf362e884d50ba6 0xc1c5e38c610bd1))))))) (q (q (q (q (q (q (w 0x6e41e281370b3a 0x1b5e5e3804c826f 0x127a466c0a11199 0xeb40e480f7188a) (w 0x1f1402887b69683 0x13544c18b4080a3 0x24a44b985d309ae 0xc2c18486d696ef)) (q (w 0x32566728838988b 0x149c44c862d1ad5 0x6e42fe813708aa 0x19143b685d29ad7) (w 0xb146228839044a 0x35ac43783ff0b3a 0x6e42fe8d0310fa 0x35ae09b88a5109a))) (q (q (w 0x1e24567892515e9 0x1bd434f87d10f42 0x213411286af0e42 0x224443e886f07fe) (w 0xefc24788e5189a 0x20e41778d031ace 0x35ac0dc85f5188a 0x4de0dc859d026e)) (q (w 0xc1c02683c5178d 0x4de0dc8137060a 0x25cc494872d0799 0x6e409b859c877f) (w 0xf163a289b4826f 0x26d45af812718dd 0x13340908c6e879b 0x1d16251895116be)))) (q (q (q (w 0x38609080f901c1 0xd4c67288fb13d1 0x26d664a88908243 0xef601983bd18cd) (w 0x29ae1f8837f14d5 0x2b3e0dc81370a1a 0x2bd609b84550a19 0x21fc41d83ff0121)) (q (w 0x212a048c84f10e2 0x14642a78c959316 0x24a439685d31466 0x174c16288469ad7) (w 0x16ec3ab89291ad6 0x12ec2428d6b8716 0x28041c588f69ae3 0x1d7439688f90a32))) (q (q (w 0x226c2dd854f0eae 0xf8247bc8a11126 0x23dc6b583f106fe 0x4dc28683f1159e) (w 0x1ecc48a8b7686ff 0x146c0df829b0332 0x16d451980310d5e 0x174c63385b107fa)) (q (w 0x11ac25d8d710ba2 0x153402580490306 0x1cb449483dd0bce 0x6e41bf85bb0eae) (w 0xf8609b850f159e 0x2d6c0b486770db9 0x353c1f8c51904b6 0x24426a88d903ca))))) (q (q (q (q (w 0xf8445088931136 0x1d544b9872d11f2 0x15342dd87570eba 0x2b3c57a844b06fe) (w 0x60c286846b0782 0x17c21bfc1370a1e 0xe6429643e1824e 0x19de5fe88368a5b)) (q (w 0x2d0426a48f798d6 0x25cc3d984d70ba6 0x24a42e888b91252 0x25cc23589831316) (w 0xbaa567c7571252 0x2b3a0e8c8e103a2 0x8b45f94acf8306 0x211a5bbc04d014a))) (q (q (w 0x2b3c2dd4d6b9802 0x31c2567c1370a1e 0x2e7450b4d71986e 0xbbc6b8883b044a) (w 0x1f543d1878b0be2 0x9cc13e8704942f 0x1c1613c82350fe6 0x1325cec2251815)) (q (w 0x2092382c57d0e0a 0x1c142c18c1915e2 0xd540af8b9d1076 0x15342f384e109c6) (w 0x1f543d1878b142e 0x24941ff8893109e 0x264c225887f07fe 0x1d544b988f91192)))) (q (q (q (w 0x143c28687570eba 0x2bd4438813706fe 0x16ec56788930372 0x242c609804c86ff) (w 0x1c16101841511be 0x30f250bc39b0db5 0x2bd62f68af18406 0x304404881e507e1)) (q (w 0x15ec1ee889b09aa 0x138c450846b0782 0x23e42a684e10692 0x302e38285ec87e3) (w 0x1d5207cc0f918cd 0x2bd40484c118122 0x25cc3968d4f07e2 0x16ec3ab875d0eaa))) (q (q (w 0x2b3c44985e91816 0x14340c1837f08aa 0xdfe09b81b90a1e 0x304a1f8c38b0e6d) (w 0x33c2424acf87be 0x13944244c0b996e 0x211c425883f1086 0x2ae22780aa9827)) (q (w 0x353e02480470b05 0x2b26b8c3dd0b05 0xce45444d7584fe 0x35e61d684d49aef) (w 0x16cc2948c0717e5 0x78c0868682980f 0x662341c31d063e 0x179c51b804d0366)))))) (q (q (q (q (q (w 0x15f42bd85dd0bca 0x33042f385e09af7 0x148c24480db01fa 0x33062bd8d7b117a) (w 0x105413e8b771301 0x35ee2918bb296ef 0xe145a980e10912 0x6e428685f7094e)) (q (w 0x2802070c37f026e 0xc242f84d7d86ae 0x32760248c9c9aff 0x122246ec2f111b9) (w 0x17b45dd8ab707ba 0x129c5a98d4f0c1a 0x19fc3324d818bee 0x21e447887ec9b07))) (q (q (w 0x212c32c87fa9b0b 0xdfc0708d809b0f 0x291a070c1370372 0x20e21bfc2090aae) (w 0xbbc047826f11a2 0x6e42f884410b6e 0x2a3e547887c8883 0x21bc54784d30881)) (q (w 0x1434411822108aa 0x4dc24785d10eda 0x1ac6954441914a 0xa843228ad50652) (w 0x20e411282f10546 0x283c035c7a10f12 0x145c162837f09a6 0x227c38b84d7109a)))) (q (q (q (w 0x1aa422088a51122 0x1744654876d0ece 0x4dc452884d091e 0x31c42f8432981c2) (w 0xbc45684441986e 0x283e11282c51316 0x121c06584411072 0x21340dc83291176)) (q (w 0x1b6a194c0e1114a 0x14b62d8847d0a5a 0x1104568ccc70c89 0x262c535876d15ab) (w 0xca41fe884d114a 0x38409b850d0372 0xca45a981b88653 0x29ae35682a28653))) (q (q (w 0x2c1e04f8079160d 0xbd406682231875 0xa430d800302a6 0xf0c5ad86dd0cda) (w 0x163439b83a9064e 0x1c5c219873109ae 0x1dbc687837f041a 0x262c1628a470eda)) (q (w 0x1f443d08789114a 0x33644c88910a9e 0x143c0c1832916a6 0x384426846b113e) (w 0xd62194c1b9026e 0x301c67043598102 0xc2c60580310cdb 0x6e42be857b009a))))) (q (q (q (q (w 0x2a3c1108822980f 0x21bc603841516ee 0x1354035830b08aa 0xdfc38b86a909ae) (w 0x262c162876d0ece 0x143c426889f114a 0x145c44881370a1a 0x6e42be857b009a)) (q (w 0x2d22035c0e10652 0x1c1619481b90e0a 0x15ec026830b0cd9 0x2fca257c4af0afa) (w 0x246435c466d846a 0x8240b3831d09c6 0x25d416386308d73 0xce41a087210c22))) (q (q (w 0x2c1c1ad8a2309c2 0x350417886b910de 0xdc1c188390382 0x36c09283990cda) (w 0x1e24243848517fe 0x42c2a687d10f42 0x8842be857b009a 0x2f8a06dc823057e)) (q (w 0xd0441c82c7124a 0x1a6c35387210e26 0x2bcc3a084af0c92 0x191c2d786af0c4e) (w 0x21bc0e083ff151e 0x21f406d84ab11ca 0x1e2441182210e0a 0x213444f87d10f42)))) (q (q (q (w 0x4dc28781830a1a 0x15ec026810b1122 0x38419481b90afa 0x32ea06dc71100d6) (w 0x11f6472847d0a7a 0x25cc4ba82c71ab5 0x2c1c1ad84e10e42 0x330441c82f10d72)) (q (w 0x1e244118221057e 0x153442687d10f42 0x15f42bd804d0216 0x1a8447842c790fa) (w 0xa7c14486ad0fe2 0x6940a080cb0336 0x2fec2988489070e 0x2ef411282f10732))) (q (q (w 0x20e41c18d51057a 0x6545bb88bd18be 0xb1c37481570bce 0x1054437887d08fa) (w 0x36c2d885b50826 0x6e42bd857d00d6 0x143c426889f1122 0x38419481370a1a)) (w 0xd7 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008532686258180),(2,145140367032329),(8,2089281327771039405301756061679620),(12,54500619650197871383622213826284421126),(14,11275534473),(15,13423018121),(20,15089778950057228369924),(21,586854610503392974690875449514),(22,1153060609002922204),(23,207266330951709),(27,13691617436),(31,14942214005766452543494),(32,1121500773102297254),(33,11437373172956055117849),(34,3416132),(38,13825851550),(39,202317723713581),(40,1477307135977652241),(44,544982289659494429),(45,1351801),(46,16107577515),(47,23019012146),(53,9150643534580911136954),(54,126033542186047456325828627),(56,274854729019061305799199555590),(59,39556270272408702373036961315482949481552035233796),(61,1261037034668236822),(65,10182836931263069331474),(66,10182981059645553156114),(72,124830888998110492875997308),(81,10256777031044749778962),(85,118209715093655),(88,196828621234214),(100,3448868),(102,5111781309110352985674854135455784),(103,8670956118424228823199),(112,9150634525731650486393),(117,230284051237417362433620705284),(119,175926021586973),(124,66499000662538279508492443),(127,8154447284360294424762),(143,130869688371029469389119510),(144,3800421132487883153449),(153,1297054836638056472),(155,1117025214377279707),(156,88521290514584),(169,1315079681447624741),(180,1324087980348211239),(181,1324114368627277863),(182,732949363068065809792615391240),(186,64684541936387270565503134),(187,8781695141208057569449),(189,855784546461147286),(192,9408879910273146044591),(195,27808503967444253712728089),(196,8389042217),(197,1121499673590669476),(198,76170812957749643903467588),(200,1950085029682249736),(204,70428267776658012605071529),(209,5503336484),(215,7010609527555657932954),(217,72241988682601064914313375),(220,1144050660432199899),(225,163831125254187),(229,1914088669464338473),(231,7527127368819182772372),(232,76171108344370893684162716),(242,233653805047855),(243,1333126515751460872),(244,117112149319766),(245,3121509),(246,175925887361063),(249,126941269622481847776002086),(250,107605171091967062931996676),(253,6936818042713390014618),(255,1144019320927740062),(259,170428262178838),(261,1441220604396412969),(264,11216124826914795126824),(267,97318457409704),(268,72544109294885952004866184),(269,131953275027624),(277,14351828127814722674706),(287,1148521271623303343),(291,104465954169001),(293,140204713017557),(298,828762948898160788),(300,1067454278904684692),(304,544986138151632969),(315,574474002033287802400930152614),(316,9408663729243554046105),(329,614082641722238621718240624804),(330,3547457),(342,990912327229857971),(357,208915598368813),(364,2515206976177037316018260806860804),(391,139650796044470),(392,140754468692181),(405,3763473600595984793604),(407,15827675751098868072515),(417,11953868503918762827842),(422,99135717566478937183559705),(428,25692219556204164505796614),(429,255041944849009795357267329028),(436,991268),(439,215427259202817858582060670998),(441,31133049971395480401772594),(443,963872586918969395),(444,12101424440460393652249),(445,71334740848004541286244489),(446,8855491124149307170868),(447,563012082740985903),(449,15638159557),(450,1153049612477079712),(452,8892371085556134215816),(457,17114734827),(462,120410953269398),(473,128657693196491),(476,120410617741509),(478,8744743091970220966046),(479,1032499423640322837179370520592),(482,8117553797861740069022),(485,45083936596009),(486,8117553797861740110010),(487,544986138285875268),(488,1540292101295194191),(496,140203705753755),(501,1513254010252525640),(502,136904701427881),(503,8707854108522142318788),(504,1630414673122517095),(509,1080978823360118984),(513,71335294313368899676373157),(526,1085496717511073979),(531,1612347497383321638),(532,1135024761962414139),(533,1441184320042999840),(536,202317723713583),(537,3481969),(541,39881586526911834102938031823738617940),(544,140203706138807),(547,1540340480276619346),(552,108207347321670099442450516),(557,46734747705364),(564,13209021818475291271241),(571,12765570287955625025562),(572,104576695492558151838416922),(591,230284051237417362433687814148),(592,307037240588836579333829165060),(598,9445872506202220093627),(605,14832083065),(626,4464621031426389368905),(634,9408884439712907468966),(649,124829487036547094222012475),(659,140754603090155),(662,76171182144862937354559699),(671,1148557009375371445),(673,138554573168874),(674,76472601789878572932104347),(695,132507192058014),(697,69288098583903058915670312217259147268),(716,1085498917742411936),(718,140203907686590),(727,28991701042),(732,8560329705974331408550),(740,23958888508),(746,14021056788617881100317),(748,1441220607819104301),(757,1153061708514123951),(759,1153061708514320574),(772,8389165116),(773,1071984270166999209),(774,140754468692156),(775,127558852591799),(776,1787965337157812228),(777,1805979735667294212),(778,1823994134176776196),(779,11807303349947760787501),(780,14794631044877875544068),(781,15089787958356128956422),(782,23019364444),(783,1071983720075411639),(784,66526292647986),(785,1531274456680013844),(786,1153058409375244457),(787,27716632626),(788,2292105426830165765949484571869188),(789,3252489),(790,17181958255),(791,12617964804669589348377),(792,14610163604140780027908),(793,14794640053176776130566),(794,14942204997467551956996),(795,124824616366432827151122451),(796,14351918195407746891782),(797,1531274456680013892),(798,7859159751647963676825),(799,1153060608600146101),(800,28454830130),(801,3187039),(802,28253503538),(803,28723265586),(804,3514711),(805,1071986469458690235),(806,3252501),(809,1477228511432826888),(811,3449113),(812,202317723713577),(813,2793753),(815,3514715),(819,175926021562405),(820,3252517),(823,3186983),(825,3252519),(827,15385665521447409958971),(828,19931889700),(829,23891386441),(830,3547433),(831,3186987),(833,53171269989662569628597167924030169106),(835,3547451),(836,3383643),(838,3285297),(839,3416379),(841,208915598581789),(842,3449141),(845,3547445),(846,12617996332616565383199),(848,3449143),(849,6308463238333056468459217620246550),(850,633888167466850970347776679961),(851,3547447),(852,3383611),(853,3416411),(855,27985068082),(856,1139540462862295221),(857,3187007),(858,14905252970223303507998),(859,23891124265),(863,544987237797502998),(864,2711851),(865,614090803521065537604366082168),(866,23891451981),(867,3252549),(868,3318085),(869,1153060609002922203),(870,12617996332616565317657),(871,562164749208782972361513193563889130848260),(873,3121188),(874,3514697),(875,1153061708514050206),(876,1490727761751359492),(877,76171182144862937689981130),(885,3449173),(887,140754603090151),(888,113262516822174),(889,140204713058535),(891,3449175),(893,1153060609002799285),(894,31133049957880832020783129),(895,169328750534697),(896,562982392571510804),(897,74962256325246109491724454),(899,1603318854296428565),(900,118210788769875),(902,8043600154838470156311),(904,15772303541),(906,27985092681),(907,3449189),(908,1616822506151526422),(911,3023207),(913,3449191),(914,70126220951341723301773481),(917,3383659),(918,3416427),(920,3481963),(921,3187055),(923,1630365194696581194),(926,199023081144427),(929,140754603040999),(930,9445719371169633173690),(931,8892402629447102455964),(932,1153058409979224233),(933,130857387475119),(934,1076484569916891300),(935,12617996332615760011289),(936,72544330885518759822844074),(937,11584825526706525061146),(940,1715905546580017174),(941,130857655845051),(945,563012079788154921),(946,1769950938648330244),(948,27985420348),(949,1396149973305188390),(953,1531273906789957709),(954,6678523088336269287572),(967,7859128224800700661913),(979,11806479219253901189161),(980,28715308981086772334297094),(982,7822248250201748045976),(984,1148520721666203814),(986,1044962122311188645),(988,124259244089522),(990,1053946229137195179),(992,10920981438528873594905),(993,1396148323769171990),(995,9150409311109021220904),(997,71939646596776409353797790),(999,126457461932231),(1001,1148521271623344298),(1003,1459212463790161989),(1005,129758144315579),(1012,139650191056955),(1020,96722920826073209880674358),(1109,1085494518957334697),(1110,8120844338),(1111,28521963593),(1112,563000536661114948),(1113,14462598659850004201478),(1114,193138595101778536932424335364),(1115,2089281327771555914135819929124868),(1116,25502392373),(1117,1058466873409683663),(1118,139104127639708),(1119,2761003),(1120,66527366266918),(1121,66527836299302),(1122,2809977),(1123,2916517),(1124,3383607),(1125,124834799207883084621340695),(1126,118431225203044805401133884715480045895684),(1127,25300738121),(1128,4612100383681657872406),(1129,188186834870841032338734891012),(1130,986403780672569502),(1131,1751936540138848260),(1132,1612350796187099174),(1133,14499483139698522718212),(1134,1697889498803093526),(1135,70428415481232585808928927),(1136,8781708649255677542556),(1137,1139541013624758459),(1138,139103053766828),(1139,1541626553982344917482255098626052),(1140,1878051627853299732),(1141,129208120131762),(1142,215420307399717210549720915988),(1143,11437445230550093021225),(1144,11437373172956055093273),(1145,3481957),(1146,50033483915314),(1147,126039372095867352752455739),(1148,3481959),(1149,2941239),(1150,2089303614319446410256819423412228),(1151,9371783757939310239764),(1152,544986138285875220),(1153,140204713058511),(1154,140754468577483),(1155,130305752391836),(1156,140204444623086),(1157,131404995747998),(1158,3121515),(1159,132506722295983),(1160,130857655943355),(1161,127006345191574),(1162,102266795630643),(1163,3136315827835799674905),(1164,3383655),(1165,1121496924677259414),(1166,1153060608667197621),(1167,186923084324869),(1168,1540287703517159503),(1169,12101528030948740333576),(1170,13209409044479287640143),(1171,544975691784421384),(1172,3416445),(1173,169336870682629),(1174,3088727),(1175,3088713),(1176,1612349146651025481),(1177,3088753),(1178,8120729636),(1179,3088743),(1180,66527836299334),(1181,306277763701448740),(1182,3416405),(1183,188186834760201105790816354310),(1184,9335124487216131555484),(1185,3514709),(1186,1932090974889607188),(1187,1040432131384615062),(1188,11584834533905645584426),(1189,3407993),(1190,12618036865013211799574),(1191,124258908332215),(1192,14698586266),(1193,4058747614811979849778),(1194,170978017976361),(1195,1153061708514517182),(1196,3481897),(1197,208915598639163),(1198,12544177830023884349465),(1199,186922815889413),(1200,855787295844245658),(1201,66527836332106),(1202,2629753),(1203,3858156880637452716454861192648068120201707524),(1204,3449209),(1205,1845887460767726323996291728719876),(1206,3514649),(1207,4464440851152175808532),(1208,139104396091548),(1209,3416421),(1210,3416373),(1211,881437791597072340624504750084),(1212,140754603008207),(1213,1148521271623344282),(1214,8781695141208057634985),(1215,1612345297286537254),(1216,7896156824236415328408),(1217,2916357),(1218,3136315827836806266900),(1219,5),(1220,14227791877),(1221,25502392379),(1222,1612349146651091017),(1223,2940996),(1224,112161730027669),(1225,3383639),(1226,28186746933),(1227,828762948696719399),(1228,414377900465750052),(1229,1153058409375244441),(1230,1071983720074371111),(1231,3481929),(1232,544982289659494420),(1233,131405465313438),(1234,10330505466592283009044),(1235,563012083211010128),(1236,77380144830941916288123055),(1237,16710811720),(1238,130307833176236),(1239,13208377722364716834889),(1240,70126220762173494508462216),(1241,1153060609002741948),(1242,93700901641122298884218921),(1243,1441214007326769193),(1244,3121273),(1245,8389599324),(1246,23958888540),(1247,8389361732),(1248,68725651447881),(1249,11363577188362316300313),(1250,208915598639157),(1251,544986138151632916),(1252,12618036868861838114889),(1253,8389599285),(1254,46734747664404),(1255,991300),(1256,8120868937),(1257,23891451977),(1258,12544200349122673680409),(1259,7895963137010334867506),(1260,14315015698961427202052),(1261,8781690634857973596329),(1262,140754602647735),(1263,169328750534692),(1264,1396149973036736534),(1265,17114800366),(1266,1396163716932083743),(1267,1333127614860410888),(1268,1612345296145539113),(1269,1414164371814653978),(1270,563000536661114953),(1271,124835942824942064489250820),(1272,1396148323769270294),(1273,139104396083413),(1274,11437373171306787651609),(1275,3136275288292327833641),(1276,1612349146650828841),(1277,23891189801),(1278,111232982473814758109184048),(1279,1387141674270367780),(1280,1612350796187099206),(1281,1657386792661942313),(1282,112162871140533),(1283,3121511),(1284,12617996334815924117529),(1285,563010433741979690),(1286,563000536795357257),(1287,68723436609562),(1288,140204444573927),(1289,50583239802953),(1290,14610172612439680614406),(1291,623994324130717185557332091084),(1292,1387141674538803236),(1293,202317723467817),(1294,17114710079),(1295,70124745022643199228035208),(1296,1139543212782231701),(1298,32989308690473),(1299,8634067138824441004186),(1300,140754602614943),(1301,3394583760615760109609),(1302,77380661380308926557708457),(1303,93701049016916505224691750),(1304,170428262178854),(1305,1053944575775555645),(1306,7822248249102035091608),(1307,112712626946228),(1308,12617996332616565530703),(1309,16980353196),(1310,139103053717676),(1311,1076469725167837367),(1312,131957302050973),(1313,1845904795555053787171227095318532),(1314,8523251547150365376681),(1315,563012083210747952),(1316,981901272838471763),(1317,1139515171880214698),(1318,129205368488123),(1319,17114316911),(1320,140203505017022),(1321,7822104082230603603991),(1322,104466222637223),(1323,71335294344894647226482863),(1324,9445818464106941358256),(1325,950363987597811866),(1326,25301065788),(1327,8389599292),(1328,66528037683280),(1329,1540282755714834502),(1330,1396176911071592495),(1331,132507057873052),(1332,963886874597425235),(1333,15495544278082228994074),(1334,1062978720179642575),(1335,9445818463007429746864),(1336,140203236450487),(1337,1135019818724262044),(1338,98966449619093),(1339,1135044003617112088),(1340,128656686538949),(1341,229254281846834),(1342,1657386792460804137),(1343,1787979085415235588),(1344,1751946989861388292),(1345,1085496718383702214),(1346,900818887225417780),(1347,1153060608599883932),(1348,68623119475399427754960492644949606404),(1349,10920801280799883444249),(1350,1387155418031472669),(1351,15533275520426828275762),(1352,1540282755446382614),(1353,1333126515751460900),(1354,7708093141928742799308539774328882),(1355,196825936937063),(1356,139652339761235),(1357,99135717629538678218235929),(1358,1261054626854281224),(1359,1531274456545533971),(1360,104465954169007),(1361,193132549993065123368197554182),(1362,57495804275338517997267879484906291226),(1363,15772303538),(1364,1657386792661917769),(1365,1540282755446382662),(1366,208915598368821),(1367,1540282755446251587),(1368,1540282755446284355),(1369,193138595729098439827742834692),(1370,12101528030949210136644),(1371,8855513644349823500479),(1372,13624737989),(1373,767592345487607844760214749246),(1374,11584834534455803854867),(1375,1153061708111470767),(1376,114852564914242654587453444),(1377,188022327492615),(1378,202317723713553),(1379,45083533918249),(1380,117661368910023),(1381,1067457028019355804),(1382,1441214007326769199),(1383,1076480721894891706),(1384,15533275502834642206779),(1385,14056842373115293614154),(1386,1042422591249947654603953291323),(1387,544968543817842708),(1388,4612231000715101093913),(1389,121510330073178),(1390,139104395952316),(1391,8892389116999288766630),(1392,9187518980837935972488),(1393,1540278906216013846),(1394,1396146124410445846),(1395,140754603040975),(1396,100065961246871),(1397,140203236384958),(1398,1616854395814469673),(1399,1513254010252492869),(1400,1148549310444986551),(1401,5503483954),(1402,1153061708380094647),(1403,68725651423282),(1404,963211045192985788600021024774),(1405,1441220603456757785),(1406,3023205),(1407,102266796671027),(1408,1342104577746755623),(1409,50583374045257),(1410,855786745484386458),(1411,215427258796989490060163694611),(1412,20871528498),(1413,231453305266226),(1414,3121220),(1415,26297272829388478740840473),(1416,9445872493556225515707),(1417,369327608728797206),(1418,139101912670389),(1419,495452589698654276),(1420,138554371817629),(1421,7859159753297432559769),(1422,9187437918794227794073),(1423,23891189805),(1424,208915598639149),(1425,1153061703145193624),(1426,860289795624386715),(1427,25569148978),(1428,210470662272342588258800156676),(1429,1724175668055703886471264297074692),(1430,26297272829387928985026585),(1431,508940846780293161),(1432,3210102802481504731161),(1433,1121524415085543584),(1434,37782141979269342450565145),(1435,1333127614860410916),(1436,68723637977136),(1437,1747425245675192357),(1438,140754602647711),(1439,8120606761),(1440,567611759098046439570320810396601637011460),(1441,66526561099826),(1442,68727597391925),(1443,13578199816260813209647),(1444,17114833086),(1445,17114832959),(1446,1531271707766530077),(1447,12545227169837714227229),(1448,1531271707766693965),(1449,17114833134),(1450,544996034964021289),(1451,103366957998188231062380569),(1452,495452589698752585),(1453,12175256455500821782597),(1454,208915598581837),(1455,990912328840544404),(1456,544983389171138582),(1457,8781690634858376290470),(1458,17114800318),(1459,140204713033918),(1460,17114734830),(1461,1144045709810909342),(1462,1072081766720310875290756890643),(1463,1531292598890307604),(1464,1139513522209980564),(1465,27985420347),(1466,140203907727550),(1468,229253879095315),(1469,11584825526704914251795),(1470,1765440743830519847),(1471,495452589564436550),(1472,3121473),(1473,74962256064002689709572206),(1474,140203705983159),(1475,12544168821175697825812),(1476,131954214576300),(1477,140203504820414),(1478,1540278907021344790),(1479,136905372795064),(1480,9150418326008145838104),(1481,140204713058494),(1482,195717969240100),(1483,3959857193),(1484,141301942730906),(1485,66528037683241),(1486,51509674140279809521450803599419424772),(1487,162730741145638),(1488,12617982821817884336153),(1489,169328347815956),(1490,117658147291287),(1491,3210116314929519992857),(1492,10330568524683647590420),(1493,8560329682882372378760),(1494,103373488145590321424834580),(1495,7220726005734754831493117935403012),(1496,633898146676459638308960821416),(1497,140204713017564),(1498,140204712829116),(1499,1148547113099509926),(1500,8154442768665032409258),(1501,103916332368027),(1503,15906439365),(1504,208915598630997),(1505,1715922041402204228),(1506,6288116494234483329109414207963177),(1507,140754603090127),(1508,117660563210391),(1509,7896035226496384942232),(1510,7896156824236415303832),(1511,1396149973036736550),(1512,126045163792461872748347396),(1513,1319590975911280644),(1514,9445872506752915439797),(1515,66526561083442),(1516,1153060609002799291),(1517,16980517051),(1518,130306960498860),(1519,140203504656559),(1520,77380587426671405947003028),(1521,275402814367539343189804922771632165358313991653343236),(1522,1153058409979240617),(1523,837769594638147638),(1524,3210102798083458220057),(1525,66525956890679),(1526,8670987630975558926500),(1527,208915598630989),(1528,1441185969645805593),(1530,614090803816416128958354473145),(1531,382851053202612249),(1532,202317723590735),(1534,229253677801527),(1536,8389599291),(1537,8389599277),(1538,8080592741425252499626),(1540,140203236245679),(1541,1058466323049578655),(1542,990909030104400020),(1543,121508518387863),(1544,113950556621578830303641724),(1545,594281949503896141948596985914),(1546,17114734782),(1547,65893467783028445508092062),(1548,66525956890677),(1549,9445881522748665798843),(1550,1148557009375371451),(1551,145655974592827369775372087065332959723524),(1552,139101912670395),(1553,7859263338287885222045),(1554,1071985919098699943),(1555,8670960626972128403628),(1556,544983389372465174),(1557,140203773452446),(1558,117661771563207),(1559,563012083210739753),(1560,1040435979809628329),(1561,188182603630526434778317717508),(1562,77380144857964063808143528),(1563,140203705950367),(1564,9408879922918737649830),(1566,1148531167496429742),(1567,140201558532279),(1568,140754603008183),(1569,6715299436706505596949),(1570,1153061708514189495),(1571,14647012064539806056452),(1572,12544767872495180750916),(1573,544758000333977082968624504882),(1574,1153060609002479789),(1575,1612347497383321641),(1576,2974055),(1577,9298194960917522522197),(1578,842270998262964375),(1579,596759038692808011505621967018),(1580,421967250374600801396843684066801486004228),(1581,1139540462862434491),(1582,1071983718733234334),(1584,1148550412171329694),(1585,15503868082),(1586,8855473093253559672903),(1587,8117553791813754798236),(1588,963886880972759098),(1589,1080981572541087827),(1590,886435798775245886824387584052),(1591,102265185853589),(1593,990912328102305951),(1594,76776087785534671073788072),(1595,950363987530563738),(1596,1148531167496462510),(1597,140201558532283),(1598,68311909709055914700734622),(1599,623994323983120708371173310585),(1600,41210936227062727977212859578256916574),(1601,15503868091),(1602,138552223965370),(1603,23958888507),(1604,1603420019231785045),(1605,1603420020037714044),(1606,28455182395),(1607,7896161328931661185074),(1608,76775645036653104183443524),(1609,13208377722364716572713),(1610,1711499812279394416),(1611,136351924650042),(1612,563012079989465129),(1613,1017916331734122660),(1614,113812272791734),(1615,544983389372375093),(1616,3772904551184203412338590295187497),(1617,76775645036653104183443577),(1618,918837140468826260),(1619,45084540624951),(1621,824258248618221716),(1622,140754602680495),(1623,886441239310459122617369034876),(1624,886437612311621326649788104756),(1625,7896044216645155479575),(1626,995395035397914781),(1627,14832853164),(1628,71335294322393693130547373),(1630,15503868085),(1631,47834460618802),(1633,14020561426200216445030),(1634,8338730057169554972838),(1635,1116992771199557683),(1636,954863182198333499),(1637,1080963973643755579),(1638,846820507485345285507434299446),(1639,594281949503896141948328550454),(1640,6937178365188342412731275467743314),(1641,846820508001719015980996902967),(1642,846777347407683748),(1643,9445723878067795476639),(1644,208924256993466),(1645,139650460467263),(1646,846776247694688277),(1647,13909205359683929710617),(1649,120960977658058),(1650,1396172513293557801),(1651,75263454537274166670033052),(1652,954862088324022331),(1653,11364230276286700634171),(1654,139650057699387),(1655,614090803668837666171980791862),(1656,990912328102273183),(1657,1071983720075411627),(1658,9187528003980914737316),(1659,28455182396),(1660,129205368479898),(1661,846820508001935232743575797814),(1662,229255557242922),(1663,1121524415823773893),(1664,628943061087762357458369314968),(1665,77380661380309477790277847),(1666,1040444776170946718),(1667,8080529691030267969695),(1668,66196289538246061134823594),(1669,8670956116224333275310),(1670,8117553796212539744428),(1672,1613945),(1673,139654889685060),(1674,12618036868861838139465),(1675,1085498365973184710),(1676,13577938637723626512494),(1677,75264524592566522634387615),(1678,93700237423229859704143944),(1679,75263454609335059444170908),(1680,17114570942),(1681,8154447284909244899501),(1682,108207347321653604620550230),(1683,1116991672023973949),(1684,1135011022027137180),(1685,1346612573675503620),(1686,983013855466622432636825837576),(1687,11584834534455804092442),(1688,12618036865013413126166),(1689,120410616864843),(1690,113262516986039),(1691,9298122893429356421191),(1692,586854611130726393883439497370),(1693,17115737467781734501344177469438164996),(1694,8634067138824306417818),(1695,3501638963419682434022504760086342791531200516),(1697,88521290506392),(1698,10805797016),(1699,1139539913106489500),(1700,8707849605472270762180),(1701,1085496717511073988),(1702,8670956115124821647541),(1703,1080995317913796767),(1705,1612349146651041871),(1706,21475344401),(1707,2089303612203567953503636684931076),(1708,1153060607593382069),(1709,107597534130900701794140166),(1710,1062978719374221499),(1711,77380587593335382176661693),(1712,633896937639882984850596397213),(1713,1441185969578876976),(1714,109418781430046657979187239),(1715,1153060609002791125),(1716,1531305793096966229),(1717,1035930177266196582),(1718,227054654545973),(1719,103366643761306),(1720,8855513644349823475886),(1721,1297054836503805975),(1722,7896039730096213573783),(1723,68623119475400334449325203616830636036),(1724,23891517517),(1725,9408979019705007964363),(1726,13208377722364716834895),(1727,140203705950383),(1728,77078356133926475786838202),(1729,2449701),(1730,767593554413274295213503209522),(1731,13577884604426655481914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac0358d810199 0x384426889f0372 0x1ae09b850f0306 0x3362428c0f0919) (w 0x2ada06dc4c719c5 0x89465f40e1959e 0x21dc42c8833067e 0x167c3a2413790d2)) (q (w 0x3842f641958bd2 0x1dc45940e18bd2 0x138c1ab816711fa 0x23e41a0833909c2) (w 0xffc32085af15e6 0x4843ff4077844a 0x3472090c853105a 0x16bc47c86a7131a))) (q (q (w 0x484634419b8c82 0x263a0cdc19b07fe 0x21544328d25067e 0x4dc42341b98a9a) (w 0x8945ac882a826f 0x328441441218242 0x16b409087fb107e 0x11940dc81370336)) (q (w 0x30fc2a685070a0a 0x17a45e38d030bda 0xe0c0ca806b0bf2 0x262a09bc06b0bf2) (w 0xe5c6334195921a 0x66e0248033094a 0x218c439833f1a25 0x1ac09b85050373)))) (q (q (q (w 0x2f3209bc06b08ae 0x52c4c242898276 0xcfc129825100de 0xa2614487ac853f) (w 0x2f12163c2251661 0x21dc3f580990d46 0x952194c847044a 0xe0e0a5825580de)) (q (w 0x1ffa1c3cc8713a5 0x1c7c4fc447d985e 0x118428844af8cb2 0x144609b806b0a1f) (w 0x218a336c33f194d 0x1a8e4288873070e 0x1ae603585110a16 0x20dc31788f70de9))) (q (q (w 0x21ec6358c650fde 0x281c4c546e99096 0x291a228c84108a2 0x1dc1628705841a) (w 0x1e4c3db88551056 0x20fa38fc3870efa 0x1c7c3a2c84316b2 0xc3408586e908a2)) (q (w 0x15342be857b187a 0x2d942fd84650bd2 0x4dc288850b0d72 0x4dc63a86b980d6) (w 0x218c19f8c9091fb 0x23f4285898590e6 0x23f635c813700d6 0x32744c080ff0909))))) (q (q (q (q (w 0xf74287828b08ca 0x2d942fd85e9156e 0x1ae447e80ff80d6 0x118443046b9826e) (w 0x17ec2f4854d16b2 0x21c443f88a911fb 0x218a35cc06b0d72 0x1ae24c0c873067e)) (q (w 0x13235cc06b089a 0x17a446f8ae70406 0x237e2e385ed01c2 0x263e20a806b026e) (w 0x27e61ea83af07f5 0x281e03585c701c1 0x17a455f857b1879 0x1ae255bc5ed1447))) (q (q (w 0x227235cc06b08ae 0x8844134b318a9e 0x21845ac887e96ef 0x33b44284bbd90e2) (w 0x1ac28581b8978b 0x6e435c8bc48373 0x1c5c4e985128373 0x144e4c5876d0ece)) (q (w 0x275a5e2cce91081 0x2ada4ebc8190442 0x171e0358a070b8e 0x153422885130e89) (w 0x20823a2c54d177a 0x212c63588090796 0x8840c287f69013 0x1c8c32284d709c6)))) (q (q (q (w 0x262c523876d0e2e 0x275e4eb83ff058a 0x275c3fd8c991025 0x20262a68bc51012) (w 0x213c4068b971049 0x17a43a2850b1012 0x171c5b285fb05de 0x6e403586b9026e)) (q (w 0x275e2a689e28b8f 0x3a419a833d11cd 0x323c064870100c6 0x214c45c8a0f0eda) (w 0x1eec3ca8817105a 0x144e2898aff0efe 0x239e19f89d7162d 0x144c4218841107e))) (q (q (w 0x171c0dc806b0d72 0x2184473887e8a27 0x6e4035851310e2 0x17a417788088a27) (w 0x1ac28585fb0bda 0x5944aa8a2e9013 0x213c406883b104a 0x1ac289850b1012)) (q (w 0x171c57f81b9026e 0x237c03545138d72 0x4dc0dc8513082a 0x144e1788d3e8373) (w 0x6e42e3c45700d5 0x349447d8aba8373 0x20260dc88948d73 0x89404c87591315)))))) (q (q (q (q (q (w 0xbbc43b8ab71066 0x17ec23287eb01fe 0x211c09b898f16ca 0x1ac40481b91126) (w 0x4de19f860881ff 0x21a4288850b10b2 0x3fc40e82c900d6 0x171c0dc88471126)) (q (w 0x313447286fa81ff 0x23412c41b98bfe 0xedc66b83bc84b3 0x18342ee8b15076a) (w 0x1ac164c601094e 0x2a64515451181fe 0x171e4138863101e 0x13341cd838507f5))) (q (q (w 0x151c07e81030912 0x357c0ef8a3705d2 0x1804253860d0bba 0x1ae03580ff0a22) (w 0x289c24483d50999 0x205207fc0fd0206 0xe1640b88191606 0x1902288c0fb0119)) (q (w 0x12323acc3ff115e 0x2c9c45c480987fa 0xb2c07582a2915f 0x24a4347867b12b6) (w 0x894478869f12e6 0x20b44298865058a 0x1dfc3dd87e51992 0x1a4454c862681d7)))) (q (q (q (w 0xb143fa807f0482 0x237e0358b8e8cf7 0x1f9a33dc2210cf5 0xb1a472c7e30eb2) (w 0x22043fa883d06a6 0x2392163ca9910c6 0x3aa472c7df044a 0x28943ff40eb88d6)) (q (w 0x3ac1408285102e 0xb14230844d08ca 0x1d6441540eb9082 0xffc357869f11e2) (w 0x2bfc145812091cf 0x2424177854d11ce 0x119447282c716ca 0x144c271412188c2))) (q (q (w 0x246446486a91032 0x1c4c145832d06a2 0x135435c8b7f15e6 0x1efc3c089090a9a) (w 0x20bc1788225067e 0x119409089ab058e 0x48646f80eb08c2 0x207414583291009)) (q (w 0x21643f5833f161e 0x89443b846108ca 0x48441982c505e2 0x48646f80eb0c0a) (w 0xa2c49e895d1025 0x1bf431787fb0dea 0x20fa194c33f06a6 0x1f84194832d88c2))))) (q (q (q (q (w 0x20a42328843108e 0x237c075812118d2 0x18146228b648243 0xca433d88268653) (w 0x484140828701d6 0x245c196432991be 0x31a440987fb0fc2 0xa0414282870652)) (q (w 0x113446f80eb0242 0x48648b883e81d7 0x1142194c7fb0fc2 0x17ec2f4854d08c2) (w 0x1db44c5435190e6 0x8944fa44518c8a 0x1c7c085830c8a27 0x2d942f4854d0406))) (q (q (w 0x3ac23286e9058e 0x1a8a075c46106a2 0x118407582c78bf6 0x19ee14085cc81d7) (w 0x1ac33d87450bd1 0x118407582c70d46 0xb1e586898a81d7 0x1184075838710b1)) (q (w 0x2d6419640eb86a2 0x210c2fd85e90a9a 0xd44075884710a2 0x2d6443040eb889a) (w 0x224c47e8870865b 0x3ac43f88a901d6 0x32742f840eb889a 0xe1e14785cc86a3)))) (q (q (q (w 0x1222351c3330021 0x164a35cc4cd1a86 0x1fc476459387d6 0x1c7e52988648dd3) (w 0xafc6b686911385 0x9046b686908e8b 0x13341f98a2691bf 0x28dc4b8810301fa)) (q (w 0x17fc253860d0bba 0x17fc36580eb0372 0x3fc17441b981d6 0x18342ee81df146e) (w 0x3ac07fc4a70592 0x89458485128d97 0x1f94289882c91cb 0x334c41948e790ca))) (q (q (w 0x3ac30086ca91db 0x11841cd83fa8d97 0x3f40818489099a 0x18342ee8a37117a) (w 0x1b2c30084a70592 0x138a075c0eb0372 0x1b2e2ad81b982ce 0x138a47dc5551165)) (q (w 0x2f7247ec55703da 0xe945ad495583be 0x1d362d8874c874b 0x187a3a3c4d30e8d) (w 0x10145b6461f89a2 0x1c061108700880b 0x73a4adc23718f9 0x6f401541cf806a))))))) (q (q (q (q (q (q (w 0xd601a8be08057 0x5d23a8c1bd0ea1 0x8d40cc4175808e 0x7d64c181f48333) (w 0x3582072c54501c9 0x15c56045458062 0x1d4e1128752931f 0x2eba4bbc98312ed)) (q (w 0x260c5f149d79306 0x28404f8c5893c7 0x28ec37d49f584ca 0x1012503c603189a) (w 0x100423c44058446 0xae11b802a88f3 0x1ba2144c4150511 0x20421146e9843e))) (q (q (w 0x28ae17a89ea944b 0x1a444e184630fe1 0xffc3ac862710be 0x21f443782bf0442) (w 0x19023acc0eb109a 0x141c2d24a538e62 0x2b0628383869577 0x153c4354b0d8bfe)) (q (w 0x1fd4366883c962f 0x2aee1098aba964f 0xc1c5adc0df19f1 0x17725bfc04d16db) (w 0x31ec2f644ad895a 0x17e45cbcbc7171f 0x2ebe69581aa8bf3 0x9ca5dec35509c1)))) (q (q (q (w 0x83c4074bc58466 0x2f765ef8b7e979b 0x6ee2b481bb18ad 0x37c15c841d1409) (w 0x6ec62b8567009a 0x6ee11784d3037a 0x184220ecd191141 0xc0c1234be1844e)) (q (w 0x153c257880c97c7 0xefa5f9c89b1076 0x2cf40264bfb8606 0x4f41594bff978e) (w 0x303e0ef82ec980f 0x12320aec1db02b9 0xecc2434c3b95d2 0x27043f143b3891a))) (q (q (w 0x2a9e11b8aa69383 0x632626c0a90099 0x6364388861067e 0x85a4fbc21f13ed) (w 0x7e62d585a303f2 0x152a0fdc1fb0571 0x205a2a5c0330062 0x2282468c87111a2)) (q (w 0x119409c4bf397e6 0xedc48284cd19e2 0x183425682e31842 0xbb2256c601094e) (w 0x50469e80410066 0x2c1415a8cb7037a 0x37c11983010576 0xbb62968aa68083))))) (q (q (q (q (w 0x6f42da87510571 0x12b417680df090e 0x261402480470b0e 0xa04232828885db) (w 0x37424187db181e 0x218a296ccf9149a 0x161e44a888116b2 0xe6c2998c578a9a)) (q (w 0x16c40de852d1a6a 0x26142568873154e 0x315e62b875a8a5b 0x14cc3a8848303f5) (w 0x6f462b8b6b0626 0x21cc55385b10b6a 0x7ee176852d130a 0x270a176ccb7184d))) (q (q (w 0x314428c452d843e 0x309e37487f4930b 0x296a0fdc1fb01d5 0x351409c84870206) (w 0xed42d14a5b899a 0x13242658d1b1a7a 0x2d6c05785890256 0x1814283838717ca)) (q (w 0x209a265c0df0092 0x21cc440883d184e 0x16d415c8c27857a 0x16ac26284870366) (w 0xbbc06f86050b4a 0x2fb20d9c3471a96 0x64c60585b10b6a 0x17340d98215032e)))) (q (q (q (w 0x1814283838717ca 0x64e0fd84cb03f6 0x14e465b8c271a71 0x141c1c38be50326) (w 0x132c17780df0c0a 0x131469e419383f6 0x76465b419787ee 0x65c26685a30b52)) (q (w 0x132c09181930b12 0x141c302804901be 0x50c159419383f6 0x74c0ee8c0f033a) (w 0x12a465b821514de 0xc4c02683f314b6 0x7c5f28bdb0326 0x7ec3028507070e))) (q (q (w 0x50e0fd86050e92 0xacc0ce80dd1a51 0x12c0fe89a30576 0xab415b4193808e) (w 0x16ac0fe8193098a 0x84c28386051576 0x6dc63b84868327 0x32dc4aa81ae8367)) (q (w 0x21ca0c9c1930366 0x2aec0d7c54d0b0e 0xcfc1b941b38c0a 0x21cc44a888110c6) (w 0xf8c0db82b3043a 0x77465b42158b52 0x8544d18599033a 0x3746a281b3181e)))))) (q (q (q (q (q (w 0xe1c00f8bdb0326 0x11c02586050a0e 0x64e0fd81430426 0x20f4413833f1275) (w 0x34e415e887310c6 0x32dc01b854901ba 0x29640ce814b03ba 0x64c5b581ff1576)) (q (w 0xe1c00f8be517b6 0x84c02386050a0e 0x6820c9c1fb0286 0x84c0c9828b02de) (w 0x141c1c3801f0286 0x16220a1c1fb0c0a 0xaca0c9c04916b6 0x68610b81cd03ae))) (q (q (w 0x6ce438832d1125 0x2e9c3f941ff90fe 0x21c44308825101a 0x6bc61a421390fe) (w 0x1814020804d07e6 0x6be0fd8bdb0286 0x11940d782910b99 0x6be0a181fb0c0a)) (q (w 0x152458c81dd19cd 0x29642d28a051a9a 0x2340e74215845e 0x159c52d8b19196e) (w 0x64c02683f314de 0x50c5ed81a1042a 0x18140d7899b045e 0x34e42a441cf83f6)))) (q (q (q (w 0xae45d881d3196e 0x8bc61a83f7140a 0x6ee0dd8588842b 0xc4c02480df042a) (w 0x18140d7867b039e 0x6be0a181fb17b6 0x296c2d3895514a9 0x13405683f304f6)) (q (w 0x8cc23280410342 0x299a0e7cbdb0c0a 0xd9c68b42158a8a 0xade483804d055b) (w 0x27da196c46514b5 0x20f4413880f05a2 0x6360c6887310c6 0x7ec5ed8143039e))) (q (q (w 0x2b40a2827a839f 0x6341198465129e 0x64c1968cb71a46 0x6bc30281cf0b3e) (w 0x5160fd8bdb0286 0xae459984810559 0xadc60781938272 0x119411982151632)) (q (w 0xfcc5ed80410c0a 0xc40e68192839f 0x73c2d3821703ae 0x1194020804d07e6) (w 0x64e5ed86050466 0x121c0de85b10a5d 0x6320e7c0df1a7a 0x2f6c0a181af0326))))) (q (q (q (q (w 0x171c439419383f6 0x1341ee86b9091e 0x167c30284650082 0x2f6c0a181af0326) (w 0x32e4553404183f6 0x48c2c48b33196e 0x165c02083130092 0x6bc0a281930b3e)) (q (w 0x4fc4a7404183f6 0x119414082890f5a 0x32dc4838cf0827f 0x2c1415d85a705ba) (w 0x37c11781a112c2 0x32dc0ac8d1e828b 0x48c59984a50952 0x347a0a2c605028a))) (q (q (w 0x12942548cb703ba 0xc4c0d0832d0b4e 0x5161178605028a 0x12a40c9c13d19cd) (w 0x8bc06f81cf0572 0xfcc2d0804d140a 0x4fc0d7814507ee 0x5160fd81430082)) (q (w 0x347a0d0c0490375 0x12942548a05180e 0x167c0d08313065a 0x104117813f028a) (w 0x1060fd8605035e 0x8cc23280ad02f5 0x2f6c0c68041008e 0x6320a2c14303f6)))) (q (q (q (w 0x7ec5ed814505fe 0x64a020c0410286 0x8bc4b082b301ba 0x21cc09b8862828b) (w 0x25541da8488826f 0x35120bdca050556 0xa3414f418d88ca 0x21cc54c88631a02)) (q (w 0x8bc4548137057a 0x2f6c0208143027e 0x87c4a9404183f6 0x10602080ea827f) (w 0x1ba20a1c8b91039 0x20f441387f505a2 0x22a40c9c8731102 0x113423080408343))) (q (q (w 0x6be3028ac08083 0x52c4ff8c430489 0x6ee18e820503c2 0x73e416871f11a1) (w 0xbbc15882ab0375 0x108c03f89c08377 0x73c0dd848d07fa 0x1dc43758695052a)) (q (w 0xe1416889c50eda 0x1ae40ff848f196e 0x15ec1ee83d90a86 0x153418382ef18f6) (w 0x17420ddc3030bd2 0x52c06481cf8eda 0x123c25284a91a3e 0xf741ec86b903fe)))))))) (q (q (q (q (q (q (q (w 0x113423281bb18f6 0x17a42a68b65060e 0x10407584ad0bf6 0x118402080eb0bf2) (w 0x13c41ef84f28083 0xf741ed84ee8193 0x6ee1b183ec81d7 0x7ee27989a309dd)) (q (w 0x13dc62e81411a0d 0x5f40a08d0883ff 0x15e4026417d89e2 0x8042c242158eb6) (w 0x1fd210bc4f309de 0x218c413880f122e 0x80c2c2428990e6 0x1bc448584f0851b))) (q (q (w 0x6c415c41fb83f6 0xf741ed861e855b 0xe6c2bb8910856f 0xbfe0198a7285bb) (w 0xcb64518b2f101d 0xd9e11b8c630081 0x84a10acb5b0429 0x1040dd84650326)) (q (w 0x119c0d0419385de 0x84e19688268343 0x68617781a10325 0x6840bd8d5d1409) (w 0x7ec18080df0572 0x6f411b8367082a 0x68602084ad042a 0x5240bd82db0805)))) (q (q (q (w 0xae43a884ed0326 0x34d40de823701be 0x105427f84ad042a 0x5ee02081a11906) (w 0x5ec026857918b9 0x13fc641841506c6 0x13520bdc0410342 0x68638b81939302)) (q (w 0x85c10ac46106c5 0xd9c020841502f6 0xa3614682b2842f 0x52c45486d30ba5) (w 0xcb615e84ad0603 0x7fc1778cf50425 0xcb468280470b0a 0x5ec2808237057a))) (q (q (w 0x10410b84ff06c6 0x13da0ffc367082a 0x8dc09d813d051a 0x161467982b88427) (w 0x84c682804701be 0x85c27f836303fe 0x105411b817b0082 0x14e4297417b86ce)) (q (w 0x105410a41ff836a 0x158c54181ff05da 0x129450241ff89f2 0xaec0918291099a) (w 0x13cc30781410572 0x11940cb81bb06c6 0xecc20a85cd08c2 0x8dc487804d01be))))) (q (q (q (q (w 0x5ec27c860503fe 0x196440741238082 0xaf409b88a882f7 0xc4c52a8461026f) (w 0x12425680c902fe 0x65e02081230096 0xc4c0ed817f1935 0x11fc0d88d230572)) (q (w 0x29520ffc237196e 0xfbc01b4137826e 0xad40d880dd0906 0x13da0d8c2370566) (w 0xabc24483db07ba 0x4dc0d8815d0292 0x13fc28082370626 0xb740cb854319fe))) (q (q (w 0x12c1b381ff095a 0x4de02081230092 0x5760bf85cb1789 0x22a441386d31171) (w 0x57415881490296 0x4dc0bf82b70912 0x7fc0cb8237095a 0x48c024804b06ce)) (q (w 0xe5c1f741378082 0x94c0ac899082bb 0xadc140848904a2 0x57450281450626) (w 0x33fc2a181ff026e 0x12c02484ad032e 0x8dc020812305ba 0x10c3fa413786ce)))) (q (q (q (w 0x5164408827107a 0x32dc266818d0911 0x3ac2d485a303b2 0x13e4302856d07e6) (w 0x13440208123026e 0x274c43141238082 0x21ec6358434826f 0x57654c828882b3)) (q (w 0x17ec5b2897918f5 0x65e0918041031b 0x5f20d8c3051811 0x8dc0268c7b0b02) (w 0x16043a5417d89a2 0x20da0ecc04d06c6 0x3fa0ffc84b0ed6 0x9dc52240ff8c02))) (q (q (w 0x285a109c179050a 0x15e40bb42158aee 0x26438c89e882ef 0x211a10bc35302ca) (w 0x16b437e428d99d6 0x1da434f42af842e 0x1bc450f42dd858a 0x293a176cc9d061a)) (q (w 0x286c402432d85de 0x2e9413d4367911e 0xe1e15b88d486e7 0x204a1dac56b1211) (w 0xfbe4c583ed9172 0x17b2201c57f06a1 0x13440754467879a 0x254424280df02fa)))))) (q (q (q (q (q (w 0x2d8a0bec4130946 0x7660ec81730afe 0x254424280df09a2 0x115c28a84130946) (w 0x15ac5b4417d82fa 0xc420bec17d08ff 0xf342f844818bee 0x120e28c889a879b)) (q (w 0x120c2e985191465 0x1462241c9290e5a 0x2264452884d032a 0x153424187570b76) (w 0xe2c55c8481079a 0x115c0be8413090a 0x1344392417d8946 0xf3632c880a832b))) (q (q (w 0x49c1b186f1176d 0x128c4a888bb14a2 0x5f6221841302fa 0x12b64128b3f1019) (w 0x17821c3c3870805 0x290456544039622 0x13b660088928997 0x1340db8c7b0565)) (q (w 0x263443041b7846e 0x15cc460453990fe 0x15644f28353043e 0x218444d883b104a) (w 0x224c3c587d510fe 0x15163aa88c90eae 0x202a2a4c01f0339 0x20e44da85131722)))) (q (q (q (w 0x15345c285448ac7 0x16ec3ae88f9131a 0x5f4449886110fe 0x22e465845458902) (w 0x1d5c3ae892911f2 0x15162a2817d0b7a 0x128c26684591a89 0xe7a2b9c5fd12a2)) (q (w 0x12142b983f707e6 0x26ea2c3c4130946 0x297c16982d5093e 0x1d744cf898700a2) (w 0x11ac01b83a30b7a 0x31fc4a880dd0832 0x16260be84810b0e 0xc640ad8cdd0175))) (q (q (w 0x127c1f4859506ce 0x26ec2e9809901ee 0x1f1443b888f0fd6 0x21ea0adc9870382) (w 0x1cdc1d683ab156a 0x297c16a85d1093e 0x25b44c3815b00a2 0x24a43968433133e)) (q (w 0x16f43ab875d0ebe 0x35c20adc1c119de 0x56c18ccb85047e 0x1064235858905b6) (w 0x128c242838b08ae 0x116463f822f0826 0x5f424085870a8a 0x4c460188d282b7))))) (q (q (q (q (w 0x18bc5d48ae30816 0x33ba1b3c3530132 0x6dc12683671542 0xe5c63d804d00de) (w 0x343401b8b5f0746 0x115c20984a3090a 0x1e144a880dd01be 0x1fb443c87c90f3a)) (q (w 0x1d7c4b687551326 0x5f444684590b76 0xe5e17c88b686cf 0x102c2aa84e711e2) (w 0x18bc571898d0b5a 0x33ba2c4c3530132 0xd9c16d85890632 0x1d5447c88c91326))) (q (q (w 0x225c3f685bb0eba 0x22343c287c910f2 0x104c251848502b6 0x116463f822f08ae) (w 0x5f424085870a8a 0x216c2a7896282b7 0x161c0ad885910ba 0x128c242838b02fa)) (q (w 0x353c1f0415b8826 0x31fc6008c128633 0xf865198a5e86cf 0x15cc1f98a7908cd) (w 0x5f40ad83670bfa 0x104c25184850902 0x153c4c289ae82b7 0xd9c2c3889e86cf)))) (q (q (q (w 0x217c44c889110fa 0xe2c0be845702b6 0x110c20984a3090a 0x9d613f827482b7) (w 0xb2e1658b810bb1 0x211a1f9c15f09cd 0x2634421446789da 0xd94092839c89db)) (q (w 0xe6c4884545890e 0x2f7c5bf85738af6 0xee41e2458782b6 0xee620984a30b0e) (w 0x20fa1e2c5391125 0xf14661898b09da 0x2db409385f10a9a 0x1d7447c87571252))) (q (q (w 0x5f422184810b76 0xf160ad89510772 0x13b6430897f10fd 0x104c0ad87110789) (w 0x161c507884c878b 0x20e445289510196 0x128c45d84810882 0x115c1e2841302b6)) (q (w 0x323447c898c8a73 0x224442685390a9a 0x21f424088a510be 0x115c1e2817d0a8a) (w 0x161c25188bb0772 0x29820adc15b0826 0x5f645088930a9e 0xee628c890d0ba5))))))) (q (q (q (q (q (q (w 0xf1618380df1609 0x9ea240c3db0765 0x11540ad44a3846a 0x14e6270889282b7) (w 0x13d2240c4810919 0x158c42644f582f2 0x294426781fa8a8b 0x21a22b1c0470096)) (q (w 0x21944368853135e 0x178426585dc8b0f 0x165e19c893e8997 0x102c2d6839713e9) (w 0x167e0e482d8872f 0x16864378a5f10e1 0x275a2d1cc110b75 0x23dc42545a58672))) (q (q (w 0x133c28081768b4f 0x171e2ab84e28b53 0x2e722e5c2c111b5 0x1d5447c88c9177a) (w 0x9ea2fcc5c50eba 0x183e11682731aea 0x21c442082c50b41 0x2d8412f84e68b43)) (q (w 0x1ba64e9883e8da7 0x21c4378cc011081 0x1c7e1628a948e33 0x1c7a392c9290d1e) (w 0xcfc42f471f844a 0x1d4610f86208e97 0x1da626881730191 0x1e5a3e2c1ab0a3d)))) (q (q (q (w 0x21de009800f1852 0x35da468c1791871 0xda44e786c50cce 0x257c6aa89730eaa) (w 0x24f43b08295169e 0x1e5a47bc5bf0eae 0x3e009800f171a 0x29611680a504e9)) (q (w 0x163c2c68b510c51 0x2f4213acac512be 0x5a2275c4eb06aa 0x146c0d4829b136e) (w 0x2acc11487650ce2 0x163214dc6270452 0xc1c15a4671931e 0x30f42f6490781be))) (q (q (w 0x243e1fe86ae921b 0x342a49dcbeb109d 0x29424a8c3031716 0x155c0dc4961987a) (w 0x49c240839c8373 0xd424b1c4150252 0x10541c34351959e 0x192421c43878092)) (q (w 0x261665a8ce692ff 0x85223ec47d10e1 0xc2c1cd8a6d077a 0x8562678a5112c2) (w 0x1d5c162892907d9 0x22b21dec5bf14be 0x165c61943ed95fe 0x26ec6018c970936))))) (q (q (q (q (w 0x1ecc1b485c3005e 0x89c112877b0f22 0xfb411c893b115a 0x264660088288b2f) (w 0xffc2cb89b59076 0x10a621488428b2f 0x11422d0c5a10b2e 0x22941ff89c1844a)) (q (w 0x21bc43e8839109a 0x30246bf82ef0b42 0x56c2fb81b10b02 0x23e46be898e8b43) (w 0x1d5c3ae8a611252 0x21b42de84e50a9e 0x1dfc438886b10d2 0x27a618285f0938b))) (q (q (w 0x27d62e982bd047d 0x1b141f58bd10dc5 0x5f44e98bbd124a 0x25cc1ff889b1126) (w 0x1d544c9875d11f2 0x16ec3ab893d12be 0x27de10e862682fb 0x24a41ff817d13ea)) (q (w 0x5f62dd87570eaa 0x1ebc41a89f7077d 0x1d5c3aa817d1076 0xffc18285bb10ee) (w 0x56c2fe846b138a 0x27a42a685f70b42 0x22e4117881882fb 0x170c3ab892913ea)))) (q (q (q (w 0x5f62fb817d10fe 0x153c2c68925131d 0x1d5c49485a7135e 0x264c3ae88f90866) (w 0x257c1f085bb0eaa 0xffc2dd8757127a 0x10a44e285a308ce 0x56c2fb85fd02fa)) (q (w 0x2654411417d8b42 0xefe10e822f151e 0x129424281570e99 0x202c411838b140a) (w 0x1cc4649821f0a32 0x1db43b78723151e 0x27a41df89f5047e 0x229441c815b10de))) (q (q (w 0x17f444f854f0bee 0x16840be88911132 0x8fc4e0884c847f 0x21f441c88a507fe) (w 0x56c2fb817d10de 0x2a4469d89b682fb 0x10141ab835509c6 0x24e447c8993052a)) (q (w 0x16fc3ae87550ec2 0x224c4508825101a 0x21c43ea887f0f16 0x1d5c49489f4847f) (w 0x56c11f83bf8b7e 0x8fc5c188a4847f 0xaf404780cb02ea 0x1f4c13d82bb0c1e)))))) (q (q (q (q (q (w 0x17dc2fe80470466 0x7f42a683090b42 0x5d60be8d7f0402 0x80418480470c1d) (w 0x327c41242019afe 0xef4438887f109e 0x1d64411423f82b6 0x5f40ba8201047e)) (q (w 0x5d60ad85f70b42 0x2802055c0ab0739 0x22840bec5c3126e 0x50a100c89b1126) (w 0x8bc1df41439372 0x2ac1a482010286 0x17dc0d8804702ea 0x2ac1a4817d0bfa))) (q (q (w 0x223a0a1c04702ea 0x17c42a681431272 0x5d418280ab0692 0x50e2fe81b1008e) (w 0xd240a189391119 0x6c42f8854d0156 0x50e0ba8047060a 0x112c0bec9d110c1)) (q (w 0x8fe0ad88710403 0x25cc2e982c50dd1 0x1c7c41b43bf9252 0xefc3ab44059096) (w 0x56c22587190b7a 0x1a3c20243bf847e 0x252c4258ccb1252 0x50c1df4405882a)))) (q (q (q (w 0x8fa0a1c1750bee 0x7f43e982bd14be 0x17dc0ba81431afe 0x16ec241875683fb) (w 0x7f446a83bf8716 0x11c0a18d7f0a9a 0x50e0ba84150bee 0x27d42e9822f1a4d)) (q (w 0x10a620a8b9883fb 0xe2c233cd2119c5 0x1dbc2a687310a32 0x226418281fd0be2) (w 0x5d42fb8143114a 0x1cdc1c588d483fb 0x1cc41848c091122 0x262c507876f1072))) (q (q (w 0x10a406581fd109a 0x50c44c88a5113e 0x17f42fb8175082a 0x16042f44143808e) (w 0x1744699873682eb 0x17b20fec9290e5a 0x50e0a18483995a 0x80e5a982030bd9)) (q (w 0x32222c0c21f1159 0x1b142cf45a18a06 0x168440689b706d2 0x22843c587d50ea2) (w 0x2d3c4b982990bfa 0x24f43b0829505de 0x21fc41d85bf0eae 0x17dc2f8815b10e2))))) (q (q (q (q (w 0x13443e58c888b3f 0x16fc3ab89730b3e 0x17c4183815b10e2 0xc822cfc1430bee) (w 0x58610781611546 0x22b45bc8bd303e9 0x135419c87a30f16 0x153432c804f12e6)) (q (w 0x1d5c3ae84330b3e 0x17f4450883b0b7e 0x17dc438887f07fe 0x1cb428e459f82b6) (w 0x12242e0838b0eae 0xf1415d8cb7034a 0x15342bf804d01be 0x226c1818b850466))) (q (q (w 0xd8405543c58bee 0x167c21480df009a 0x20ea1e2c143078a 0x23da28ec3ff1276) (w 0x213c3d185f105de 0x167e0ad887110fe 0x56c438862110fd 0x30c45cd880c8b43)) (q (w 0x179c2d08221104a 0x21fc28e859f0a9a 0x17f4450815b10e2 0xf1410085f7109e) (w 0x8062fb815b10e2 0x1cb45e886811ac9 0x10721e2c4e306aa 0x353c13d80ad0506)))) (q (q (q (w 0xc0c5c282330f62 0x1e2c14c83c51076 0x21fc43889390f46 0x57c219804f0eae) (w 0x16ec3ae88f909c6 0x226c449854f02b6 0x17e414d43c59142 0xa5427183c5109e)) (q (w 0xd5c1aa872d11f2 0x1d5c3ae87550ec2 0x21fc2dd83ff1272 0x1e2c3ea815b10e2) (w 0x226c449854f0f46 0xf74233429b9142 0xa6a1e2c303170a 0x17f42fb8201047e))) (q (q (w 0x8fe4bc8b8e8403 0x49c63989051a79 0x289a233c5ed094e 0x18345dd8489120a) (w 0x119c2538979047e 0x1224155860c8b3f 0x17b42538b5307ba 0x119c0a1804d0557)) (q (w 0x3604481804c8b43 0x119c0a1859f0b42 0x2bd4183851c8b3f 0x25e42f485ed009a) (w 0x14760ad887f10e2 0x8042cf8bff0536 0x1b5c14d45a18286 0x14742d085a31452))))))))) (q (q (q (q (q (q (q (q (w 0x50c100859f02b6 0x113c1818ae88537 0xf74567839d091a 0x17a44b1804d1216) (w 0x80414d84150bda 0x16d424342018286 0x174415e848f120e 0x24a414dc0df0ba6)) (q (w 0x50c02685c30eae 0x35e424f451d8402 0x1d5c4b989290ba2 0x1eec2e1802f1806) (w 0xbbc0ad846b0efe 0x9a22cfc57f0be2 0x286a2d0cb61133a 0x13545a085a3931e))) (q (q (w 0x174c4b9836913a6 0x169e49488b90ba2 0xf042fcc46b1aaa 0x10cc2bf85f105de) (w 0x257c3b082950eba 0x167c2df8757127a 0xce4212460d8402 0x1934308860f8106)) (q (w 0x22e4169849b0c62 0x27c3e685d30ba2 0x20dc2d0802f0132 0x264c4af800f0c1a) (w 0x1d5449e89291192 0x2e142fe85bf0eae 0xffc2bf85f105de 0x147426882010b3e)))) (q (q (q (w 0x76415884888c1b 0x5cc0ab85030292 0x8dc2bf85f10ed2 0x169a0ecc04909a2) (w 0x170c3ab875d0866 0x1e043df82b190f6 0x804235859f0c1a 0x167e28e83c10bfa)) (q (w 0x1d7449484330ce1 0x1394306c5bb0eae 0x1dfc434886d0a9e 0x1d7421985f889cb) (w 0x24f44af8761052a 0x17f41e0859f09ca 0x8040ad85bf0eae 0xaca2fcca1d0a3a))) (q (q (w 0x17e42a685e70e7a 0x1d5c15e872d046e 0x179e10085bf14be 0x135c19c89d71681) (w 0x1e7c3e685d309aa 0x126c49489730f0e 0x24a4349846b1376 0x87c2df875716f2)) (q (w 0x8041e084e50c42 0x13022fcc5fd02b6 0x5645b084c18236 0x17e45fd883682b3) (w 0x16fc3108757043a 0x14741e084e508d6 0x179c3e6815b0402 0x2192272c59f0bfa))))) (q (q (q (q (w 0x13943c087bf0562 0xf042fe815b08d6 0x1b4a158c2010a3a 0x18c43108bd106aa) (w 0x1396494869307fe 0x9d468a811b1a61 0x1d74219893d0c1a 0x24a434987551326)) (q (w 0x34c22f3c5bb0eae 0x179a260cd150982 0x139441a8b850a9a 0x1e141e08c0316ba) (w 0x1d5c49487c90f3a 0x225c2dd875d11f2 0x56c43588790bfa 0x14742cf82b1111a))) (q (q (w 0x154c2c742b18402 0x167e31486390a3b 0x15445fc8a390b19 0x42c5ae89d90b3e) (w 0x31a449484331326 0x1dec3c887b3009a 0x1d5c3ae87551082 0x16fc60182d5058a)) (q (w 0x1bc22f3c15b14be 0x1ecc2d345f982b6 0x1d7416284330ef6 0x17e42df8a5f0eae) (w 0xac42f383c108d6 0x212a2d3c1430402 0x17f42d385e79802 0x210a2d3c2010562)))) (q (q (q (w 0x8042d3860d9802 0x80415883e10562 0x2bac18180aa8563 0x26ec100436186c2) (w 0x2ac1ed8ce3091e 0x10a406f804d078a 0x338a1edc2b10286 0x17c42a684c7077e)) (q (w 0x173c1c3804d12c6 0x17040fe8756877f 0x24a464a898b108e 0x17f41df85bb0eae) (w 0x8040a183db082a 0x233c42d43bf8562 0xf14055835d0b7a 0x21ac21480df009a))) (q (q (w 0xac41df83e102b6 0x132158c2010286 0xefe59e835d92f2 0x31c061825318d9) (w 0xf6435c84cd08c6 0xaf411b85e907ba 0x174445c85d3091e 0x1d5c3ae892911f2)) (q (w 0xefc02685bd167a 0x97c5b040c3967a 0xffc5e884eb06aa 0xb4c24d8630818f) (w 0x97e3498a5f0ba2 0x28430d855b018d 0xd540ac8b610e1e 0x20dc357825f17a2)))))) (q (q (q (q (q (w 0x1e1c43d8c6b111e 0x264c49487cd0f3e 0x1d5c3ae875511f2 0xf045e3886d0b86) (w 0x277459e846b009a 0x56c15880c3077e 0x1392061c1430402 0x1f243ce87850d8a)) (q (w 0x1d7447c875712e6 0x22340ad886b0b86 0x24a45ae84e4818f 0x170c3ae88f90eae) (w 0x300c063887882b3 0x25e44ee88350402 0xac40a18b3d009a 0x113c61d40c38186))) (q (q (w 0x242c1ee80c7873a 0x10542f685e9009a 0x50c59e89dd0186 0x173c2cb40c38562) (w 0x17e42f682ef187e 0x183410082b10186 0x204a12fc2010186 0x1321dfc7e10a5a)) (q (w 0x50c12f85ed12c6 0x3e4266425f8562 0xf641ee80490912 0x8042f484bb01f3) (w 0x30e06182b104be 0x217a07cc0f90bd1 0x87415d420193a6 0x153428d8645034a)))) (q (q (q (w 0x1db418380df0be2 0x226414d876f0e62 0x17dc4528143009a 0x21bc43e83ff0186) (w 0x2b4212fc15b0186 0x1db4437887d07fe 0x17dc452815b1316 0x8844e1429b8186)) (q (w 0x9e461887f11046 0x15341e6830b02f2 0x50c026829b0882 0x1db434a82c510de) (w 0x21344c5876f0866 0x17f444f815b04be 0x9e606185f7114a 0x1db413c858315a9))) (q (q (w 0xffc12f884d1316 0x56c437814310fa 0x30c2fb88a50bfa 0x283c489883884bf) (w 0xc6409280df109a 0x97c21489630196 0x1342fe85f7114a 0x229212fc1430186)) (q (w 0x20e4112846708a2 0x97c5148b3d109a 0x21f41ff8143009a 0x9e60ad80c310de) (w 0x97c13c89630bd9 0x208a12fc143009a 0x2bcc247821f03b2 0x140c3a5885f141a))))) (q (q (q (q (w 0x21f41ff85f7114a 0x17c464e815b10de 0x30c41c825f0afe 0x9945a388cc83b3) (w 0x1a7c24e849b0416 0x1abc57b86bd0e82 0x1e843c483ff0c8a 0x56c1e0886f0fa2)) (q (w 0x17dc45285fd113e 0x97c2bf85f105de 0x82e06188391016 0x25cc4c7873f0b29) (w 0xce428a84d506d6 0x1a4c16986310c22 0x1e843c485d316ba 0x17dc45283c10fa2))) (q (q (w 0x83c12f815b10de 0x30c2fe889f1016 0x1b142d284d484f3 0x1dc438b829501de) (w 0x82c11382790eda 0x1e840ec880b041e 0x21f42fe889f0fa2 0x17c4177815b10de)) (q (w 0x30c41c825f0afe 0x301450281e083b3 0x208c2a183471a92 0x4ec0a0820b043e) (w 0x13c4075821b07ae 0x13443b484ef0f96 0x56c64e883903b2 0x17f42fb80490286)))) (q (q (q (w 0x15fc2f880c310fa 0x2344100414384be 0x7644db880a83b3 0x1db43b88717052a) (w 0xc0c42682c51316 0x15fc2f882ef0286 0x227c0ad825f10de 0x30c2fb88a50bfa)) (q (w 0x276433f81c28287 0x262c4c782d30b22 0x126c4d7851b0ba6 0x1cfc397876d093a) (w 0x1abc3228af70e42 0x7662a783ff0782 0x1d0428d81c30b1d 0x280439087230e5a))) (q (q (w 0x19fc46b83550a9e 0x2d7434982d313b2 0x89c3d081e18ba6 0x50c44881d9044a) (w 0x227c2fb88a510fa 0x21bc44c825f0bfa 0x30c3c487d102b6 0x2ef436c83a48403)) (q (w 0x13c5d7420b89aa 0x1db43918bbd0d96 0x1dbc398851b0866 0x82c39b421b8a9e) (w 0x1dbc38b87230e62 0x11ac10082798eda 0x89c2a783c10f42 0x21f40a1889103b2))))))) (q (q (q (q (q (q (w 0x17f444f85f7114a 0x56c437889904be 0x80606187890fa2 0x208c426827d17c5) (w 0x17dc45288b91316 0x1b040d5429b8186 0x13540f2804f074a 0xf0423582990866)) (q (w 0x146c3b687370e2e 0x20e414d876f0e62 0x50c448854f0402 0x226412f85fd113e) (w 0x8a410542b18186 0x1cc439b82b1109a 0x1db43b787170e46 0xf043d0846b0536))) (q (q (w 0x50c44881d90a9e 0x227c2fb88a510fa 0x21bc44c825f0bfa 0x20e43c487d102b6) (w 0x1f4a105c0c30402 0x213415e872d0e7a 0x19646178a470e7e 0x20e4105880b041e)) (q (w 0x50c448854f0402 0x17dc45285fd113e 0x28020a1c0c31132 0xd2444881fd0e42) (w 0x1241a880ab06c2 0x22942fe889f04be 0x105406188990bee 0xfc467140ab8286)))) (q (q (q (w 0x22443b784c70e62 0xf1442683871316 0x227c45281430156 0x30c44c85fd0bee) (w 0xaac6c040ab84be 0x1e240f0414392f2 0x21f444887d10f42 0x21bc45289790532)) (q (w 0x162c0a180c31132 0x86c0ad825f0156 0x76411382990f42 0x22944bc887d1122) (w 0x97c055858b0286 0x1f440ad886f1132 0x3e20f0c0c30f12 0x21341128af7091e))) (q (q (w 0x162c0a188a503c2 0x21f41ff825f0156 0x20e40ad80c310de 0x8a413c40f98186) (w 0x277442681d91316 0x1e24235887d01f2 0xf0443787d10f42 0x56c4bc88910a9e)) (q (w 0x2ac2c58143114a 0x3e6061889904be 0xf741ef89dd018d 0x3e420a85e901c2) (w 0x97c05589790b16 0x31c5e3889e818f 0x2ae055825f0186 0x280a061cc0302b1))))) (q (q (q (q (w 0x20340b083d1078e 0xd241b184350a06 0x57c0508bb709e2 0x144c51789f1169e) (w 0x10cc4648993052a 0x1d743aa8761127a 0xffc11285bf0eae 0x21c43ea87a3109e)) (q (w 0x133c2ba883b10fe 0x2fe40b087fa818f 0xd241b184350a06 0x35545db802f09e2) (w 0x2840af8b731586 0xa542d0826311e2 0x1d8421988c91326 0x16fc3ab875d0eaa))) (q (q (w 0xbbc267857507fe 0x3862fc860d14a2 0x26446b864d0c1d 0x2d742d089d90c62) (w 0xbc49e89291192 0x16fc60187570eaa 0x1dec3c887b31086 0x89410f82271082)) (q (w 0x15d40ad80e10b5a 0x31c52882ef099e 0x17dc5ee8a5105de 0x31c4c8815b0156) (w 0x56c5ee8a5105de 0x21c2063c0ab0bee 0x17dc0ad80e182fa 0x274441f40f98896)))) (q (q (q (w 0x112c07c86f10287 0x2f7407c8c0102b6 0x2282063c0ab018e 0x2f74063884b1802) (w 0x31e05585fd0bee 0xd6c5558bf90f51 0x9940b380a1013e 0x10cc4648993145e)) (q (w 0xbc4112875d0eaa 0x1e2c3d1884f0b76 0x224c43f88710faa 0x30c42340f99076) (w 0x1dec3c887b31086 0x1a0a0acc6f10187 0xbc15082a300ce 0xb1417882cb13e2))) (q (q (w 0x23243ab868f02b2 0x16f43b082950eaa 0xbc11280c2805f 0x145c07c89910de2) (w 0xe742258364805f 0x16f411288dc8187 0x8c44094159909e 0x29c3f08ad9198a)) (q (w 0x14a4295804d019e 0x5942f887fb0afa 0x99413382ef02be 0x29e20a80cd011e) (w 0x974058c0b10be1 0x30cc26b40cd85de 0x33413485d902ca 0x29c10f8b5d0d26)))))) (q (q (q (q (q (w 0x24a447c88c9052a 0x1d743aa876112e6 0x1ecc42385bd0eae 0x23c0ac86f10ef6) (w 0x2f74235802f0186 0x1a7a053c15b0bee 0x89417889f10e4a 0x23c20a8159014e)) (q (w 0x17dc5ee802f0186 0x2f744da846b02b6 0x188443d40a78bee 0x21b441b8225080a) (w 0x31c053884b1142 0x17dc2fe80ab17ba 0x2f7c4a840a782b6 0x29441848960818f))) (q (q (w 0x8242608592819b 0x190c37082fd007a 0x1a4c4ec88db0d66 0x264c3ab892916ba) (w 0x1d74219804f0eaa 0x15f4026810b0b76 0x1dec17785f10a9a 0x15f46bf403d8f66)) (q (w 0x18a43708592819f 0x2d74492898d11b6 0x264c14a804f169e 0x24f4494843311f2) (w 0x1d5c3ae87550ec2 0x42c61b85bb0a9a 0x31a4423804d007a 0x1e443d9884f1086)))) (q (q (q (w 0x33412d88410ef6 0x23c251403d819e 0x138c3d4815f1522 0x42c1ff846b124a) (w 0x58661b854d0616 0x2034412827d048d 0xbcc10481631ac6 0x1e8c3ea84e302c2)) (q (w 0xc2c0ad85f710e2 0x264c14a8c370a9a 0x1d743aa876111f2 0x224c43f804d0b76) (w 0x31c01e80cf019a 0x3004235815b0bee 0x31c0ad846b007a 0x5f605580a70bee))) (q (q (w 0x33c0668c4d0185 0x2ac053817d03b3 0x138c0f6816082fb 0x1d8447c8993052a) (w 0x1342df875d0eaa 0x30fc16285f10a9a 0x21b43e6879f111e 0x5f443d884b1142)) (q (w 0x31c06680cf03b2 0x17dc2fe80ab014e 0x16c446a40a782b6 0x15ec02485fd142e) (w 0x17dc2b9819b0736 0x31ca053c0ab014e 0x31e2538b531af6 0x58610185ed009a))))) (q (q (q (q (w 0xe74246844b0f9d 0x120c0478b2502fb 0x3e40ac84150bda 0x56c2358ab71076) (w 0x300401e40f98e86 0x1d0c0ad846b005e 0xbe0b08bdd01f2 0x134094812702f9)) (q (w 0xf620a85ed0906 0x2ac0538743005e 0x20dc1128620805f 0x149c436887b1096) (w 0x1d0c5ee803d02b6 0x3e455f890c81f3 0x2b9c05580a7005e 0x2aa017c0ab014e))) (q (q (w 0x1d2c30440a797ba 0xb1443785630a06 0x2dcc35d87a71016 0x17f444f80ab02b6) (w 0x17dc053884d114a 0x248c42f40f9805e 0xbb400a801b0e96 0x144c41187f10a8a)) (q (w 0x2134437887d0eb2 0x27c200ac8911072 0x1ac00a80c3011e 0x1b443d3880b01f2) (w 0x17c45b9869f0d76 0x227c05580470afa 0x894452815b0bfa 0x17dc053884d1072)))) (q (q (q (w 0x5cc5db4015805e 0x182c055850306c6 0x1aec3d3880b099e 0x20e4055857516e6) (w 0x213445285fd113e 0x10a401785f7014e 0x29c0558a51164a 0x1e2403b401b802a)) (q (w 0x1c1444887d10f42 0x42c162889f0a9a 0x1de08281d080d7 0x16d40ab82510eea) (w 0x1fc426384870b62 0x2c9434f85130a8a 0x208c03585f116e6 0x21bc055887d0eb2))) (q (q (w 0x134426883902b6 0x229400d86c3002a 0x17f401785f7014e 0x23c34f89f0802b) (w 0x5420a80c30e4a 0x20e417882250036 0x17dc45280a7109a 0x355c5474015805e)) (q (w 0x174c47c876d09c2 0x1f443c4837f191a 0x21f444882c5113e 0x7642a6804d0216) (w 0x5422080cd019e 0x56c2fe886f0156 0x17dc053884d114a 0x1ac4524015805e)))))))) (q (q (q (q (q (w 0xc2c063884d1072 0x15f42b2804d060e 0x56c43785e90bda 0x2ac3a1803d10fa) (w 0x85200ac02f002a 0x17c4024830d0bfa 0x15ec5a9804b0bd2 0x6e05580150ae6)) (q (w 0x70415286850359 0x8a465b80cb0c2a 0x191445d848d0672 0x285c1bf85b109aa) (w 0x1c5c354801b1122 0x262c1ff876d0ece 0x36c44f887d058a 0x22942f482ef0bfa))) (q (q (w 0x2d4c2f8884d0336 0x542bd839b0ae6 0xbc3c487a110de 0x560ad80ab0a2e) (w 0x1a9c4e9851314ed 0xffc04885af0e26 0x20ec112887f10e2 0x284407f844d109e)) (q (w 0x540ad8041032e 0x361c57e86e88037 0x361a017c50109fe 0x1ba40ca89730e7e) (w 0xbc4bc844d08c2 0x17ec2f4854d1082 0x56c0208197076a 0x11f4436402f802a)))) (q (q (q (w 0x1ff438b89d2807b 0x1ae4c58c2f0eda 0xbc280803d09fe 0x17ec2f4854d0036) (w 0x28440cb80ff076a 0x2460ad80150082 0x31ac41b866d10b9 0x140427f803d0122)) (q (w 0x284407f83b5089a 0x10401785e90a9a 0x540ad81970bf6 0xe2c4048644807b) (w 0x262c11283b90eda 0x1534435882d058a 0x2c9400d802f0bd2 0x28445b285fb02ea))) (q (q (w 0x540ad8041032e 0x2c944bc83b28123 0x28445b285fb02ea 0x56c00a81970082) (w 0x1db435081fe814f 0x13cc0af898b00d6 0x16c4230819506c6 0xed42268091014e)) (q (w 0x17a42a682ef12f2 0x17ec020801b005e 0x545b2815b032e 0x1044bc8af5007a) (w 0x542fd85e902b6 0x6e3a5886e802b 0x992017c3c30a31 0x2c5201ec111021e))))) (q (q (q (q (w 0x177c2ee806b8966 0x100444540918c02 0x19407988d2814f 0x21cc4c089cc8157) (w 0x29fc24f40c39532 0x8ec16b86af0c62 0x24a42e885d31af2 0x31e4b984d7163e)) (q (w 0x3360ab8171033d 0x33e20083ff10e9 0x36e4398a990849 0x1092079c0eb073d) (w 0x140410940f98706 0x255448e4129899e 0x235c16789d882b3 0x17741708a3a82b7))) (q (q (w 0x5d630081618bbe 0x163c0e381851865 0x1a842c4417d89ae 0x28ea0cac7230dee) (w 0xab20cdc5e10a7a 0x1fa43b541d1846e 0x7860678a4883b3 0x318a0fec56d1869)) (q (w 0xbac09181ff882e 0x8c458c8ce703be 0x12d409a84cc8403 0x11342cd820112e2) (w 0x4d62b5860508ae 0x93404681070bc5 0x2c541fb81f8820f 0x41e083825705ca)))) (q (q (q (w 0x10940fcc33f10c1 0x1c3443a420196de 0x8c422681fe8407 0x404095420b88ae) (w 0x9a2080c511011a 0x4aa109c76b1966 0x213a095c4890992 0x24a43478d2f0ba6)) (q (w 0x336c41e82130d3e 0x3214079812b0196 0xc3c0808257057a 0x4d4083820b0246) (w 0x15ac2b689a302be 0x134405784ef09e6 0x19ec226899b0462 0x18142e684570c4a))) (w 0x57c4f91506 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008532686258180),(2,145140367032329),(7,188030850342919),(8,2089281327771039405301756061679620),(10,2089179),(12,54500619650197871383622213826284421126),(13,1117009269243183173),(14,11275534473),(15,13423018121),(20,15089778950057228369924),(21,8744815148463740543149),(22,1153060609002922204),(23,1630363545428959311),(26,9445872475962764271764),(27,13691617436),(30,1396146124410331167),(31,14942214005766452543494),(32,136904634491092),(33,11437373172956055117849),(34,3416132),(38,13825851550),(39,202317723713581),(40,1477307135977652241),(44,544982289659494429),(45,1351801),(46,16107577515),(47,23019012146),(53,139103053521077),(54,126033542186047456325828627),(56,274854729019061305799199555590),(59,76171108344370893684162709),(61,1261037034668236822),(65,10182836931263069331474),(66,10182981059645553156114),(72,139104932954293),(81,10256777031044749778962),(82,855784546662342809),(83,139652607156307),(85,1541626556400713137604820620853252),(87,9187564043224435040420),(88,1612428867082706982),(97,1144031967324995604),(99,126035128759175025682071556),(100,1044962122311262374),(102,8560118013150130151560),(103,119861129420883),(109,12544930002089819013140),(112,1135023667752697977),(114,9335034398177932574875),(117,1044962122311262411),(119,175926021586973),(124,841854844054084389118438572069),(127,1139547610627662010),(143,130869688371029469389119510),(144,495232233901080009805735993369),(145,1144051209248342203),(148,9187537021625664159913),(153,1297054836638056472),(155,195730117034069),(156,88521290514584),(159,33249260460539738929422389),(161,900822188176351290),(162,93701122929993593388204094),(169,1315079681447624741),(172,9445872497955345768629),(173,1541626556400786924579466191618052),(174,76774685706865584528228504),(176,140754468831419),(180,1324087980348211239),(181,1324114368627277863),(182,732949363068065809792615391240),(186,139104932954299),(187,8671014676765800259753),(189,1657464312124285038),(190,61151708623732727290920702250691198980),(192,9408879910273146044591),(195,27808503967444253712728089),(196,8389042217),(197,1121499673590669476),(198,140204444541115),(200,1950085029682249736),(201,195730117132488),(202,8539174248719281661762457749815300),(203,136903896236219),(204,8597200656330323738793),(205,1153060608734486716),(208,231464245035208),(209,5503336484),(215,136905372278937),(216,140203236221103),(217,76170813092868624887955543),(219,1148531167295135902),(220,1612350795918270511),(221,9187518997882849525929),(225,163831125254187),(229,1914088669464338473),(231,28186746972),(232,103366643785882),(236,11438125340064792109094),(240,981902380738732115),(242,233653805047855),(243,1333126515751460872),(244,117112149319766),(245,3121509),(246,175925887361063),(249,126941269622481847776002086),(250,13135396861812385611816),(252,1135017065582338117),(253,8560329705973794463902),(254,633898146455076178234384433320),(255,1040451375053045938),(256,102767992727026588422127636),(257,8043744286523381202967),(259,170428262178838),(264,11216124826914795126824),(265,93699647064350406463643686),(267,31133049917338539434254361),(268,72544109294885952004866184),(277,14351828127814722674706),(287,140754603008187),(291,104465954169001),(293,140204713017557),(298,828762948898160661),(300,71636677060415880300822680),(304,544986138151632969),(314,61151384105179069270170928944595042310),(315,574474002033287802400930152614),(324,76774611865835098239860818),(326,11364230279586041364582),(329,614082641722238621718240624804),(330,3547457),(335,56826302738956091120042057),(343,3800421132487614603289),(347,127007486206135),(355,8389165115),(356,1139547609620758709),(364,2515206976177037316018260806860804),(366,20871880763),(383,138552223965364),(384,139654889513020),(392,140754468692181),(396,9408920470160737034395),(404,495232236963554792860790767669),(405,3763473600595984793604),(406,17113669695),(407,15827675751098868072515),(417,11953868503918762827842),(422,99135717566478937183559705),(428,25692219556204164505796614),(429,255041944849009795357267329028),(430,1153061707842961566),(435,4169446102449175216201),(436,991268),(439,215427259202817858582060670998),(441,64684541936387269961408664),(443,963872586918969395),(444,12101424440460393652249),(445,71334740848004541286244489),(446,8855491124149307170868),(447,563012082740985903),(450,7896161336631933763636),(452,8892371085556134215816),(457,17114734827),(459,51509674140281321121478704853852225540),(478,102266662002809),(479,762627285891918790006554443831),(485,45083936596009),(487,544986138285875268),(488,1540292101295194191),(501,1513254010252525640),(502,837769598329626706),(503,208919693000829),(505,196823789396038),(509,1080978823360118984),(513,9445872497405590020283),(526,13577938677308997992558),(531,1612347497383321638),(533,1441184320042999840),(536,202317723713583),(537,3481969),(541,39881586526911834102938031823738617940),(547,1540340480276619346),(552,68724980146226),(557,46734747705364),(564,13209021818475291271241),(571,12765570287955625025562),(572,12765709898993914953754),(575,17114734823),(576,1053962723422429338),(577,17181958319),(591,230284051237417362433687814148),(592,307037240588836579333829165060),(598,1135006073419169913),(599,508967237945057321),(613,77380587588830132409155764),(630,108208158978402740492623910),(634,77077581330128137985908905),(647,1121528264248836264),(648,116558635663509),(649,1396163717200535577),(654,1657386792460353583),(668,13209003790334295916614),(671,1148557009375371445),(673,138554573168874),(676,70125077028004430244774040),(677,138554573168797),(695,132507192058014),(704,66525956857909),(707,886437612163975315366561538132),(716,1085498917742411936),(718,140203907686590),(719,529540509708963583237067816281327857090564),(721,940945655644488522878473805828),(724,1121525515335098537),(727,28991701042),(732,8560329705974331408550),(739,1612350795918204966),(740,23958888508),(741,118779765956988535008526340),(746,14021056788617881100317),(748,1441220607819104301),(755,1080966173539901552),(757,1153061708514123951),(759,1153061708514320574),(773,1071984270166999209),(776,1787965337157812228),(777,1805979735667294212),(778,1823994134176776196),(779,11807303349947760787501),(780,14794631044877875544068),(781,15089787958356128956422),(782,23019364444),(783,130857387475127),(784,66526292647986),(785,1531274456680013844),(786,1153058409375244457),(787,27716632626),(788,2292105426830165765949484571869188),(789,3252489),(790,17181958255),(791,12617964804669589348377),(792,14610163604140780027908),(793,14794640053176776130566),(794,14942204997467551956996),(795,124824616366432827151122451),(796,14351918195407746891782),(797,1531274456680013892),(798,7859159751647963676825),(799,1153060608600146101),(800,28454830130),(802,28253503538),(803,28723265586),(804,3514711),(805,1071986469458690235),(806,3252501),(809,1477228511432826888),(811,3449113),(812,202317723713577),(813,2793753),(815,3514715),(819,175926021562405),(820,3252517),(822,382851053202661431),(823,3186983),(825,3252519),(827,15385665521447409958971),(828,19931889700),(829,1153058409375260853),(830,3547433),(831,3186987),(833,53171269989662569628597167924030169106),(835,3547451),(836,3383643),(838,3285297),(839,3416379),(845,3547445),(846,12617996332616565383199),(848,3449143),(849,140210459801090570864109096823201651097604),(850,633888167466850970347776679961),(851,3547447),(852,3383611),(853,3416411),(855,27985068082),(856,1139540462862295221),(858,14905252970223303507998),(859,23891124265),(863,544987237797502998),(866,23891451981),(867,3252549),(868,3318085),(869,1612347497383387183),(870,12617996332616565317657),(871,562164749208782972361513193563889130848260),(874,3514697),(877,76171182144862937689981130),(884,1603391430989619258),(885,3449173),(887,140754603090151),(889,140204713058535),(891,3449175),(893,1153060609002799285),(894,31133049957880832020783129),(895,169328750534697),(896,68723436593172),(897,74962256325246109491724454),(899,1603318854296428565),(900,118210788769875),(904,15772303541),(906,27985092681),(907,3449189),(913,3449191),(917,3383659),(918,3416427),(920,3481963),(921,3187055),(923,1630365194696581194),(929,140754603040999),(930,3136315820139218354201),(931,1085498367852109980),(932,1153058409979224233),(935,12617996332615760011289),(936,544983389372342325),(937,1414163272303042586),(941,130857655845051),(945,563012079788154921),(946,1769950938648330244),(948,127558852665513),(949,1396149973305188390),(953,1531273906789957709),(967,7859128224800700661913),(979,11806479219253901189161),(980,28715308981086772334297094),(982,7822248250201748045976),(984,1148520721666203814),(986,1044962122311188645),(988,124259244089522),(990,1053946229137195179),(992,10920981438528873594905),(993,1396148323769171990),(994,109418781416517717155233836),(995,9150409311109021220904),(997,71939646596776409353797790),(1003,1459212463790161989),(1005,129758144315579),(1020,96722920826073209880674358),(1083,117655865040903),(1109,1085494518957334697),(1110,8120844338),(1111,68724980097074),(1112,563000536661114948),(1113,14462598659850004201478),(1114,193138595101778536932424335364),(1115,2089281327771555914135819929124868),(1116,25502392373),(1118,139104127639708),(1119,2761003),(1120,66527366266918),(1121,66527836299302),(1122,2809977),(1123,2916517),(1124,3383607),(1125,124834799207883084621340695),(1131,1751936540138848260),(1132,1612350796187099174),(1133,14499483139698522718212),(1135,3025536276505158893588),(1136,8781708649255677542556),(1137,1139541013624758459),(1138,391858251517845529),(1139,93699647181460495489728571),(1140,1878051627853299732),(1141,129208120131762),(1142,846820508001854151458145681490),(1143,11437445230550093021225),(1144,11437373172956055093273),(1145,3481957),(1146,50033483915314),(1148,3481959),(1149,970579147049783329211019296774),(1150,13209309970786117189679),(1151,9371783757939310239764),(1152,544986138285875220),(1153,140204713058511),(1156,140204444623086),(1159,27986124850),(1160,130857655943355),(1161,127006345191574),(1162,102266795630643),(1163,3136315827835799674905),(1164,3383655),(1165,1121496924677259414),(1167,186923084324869),(1168,1540287703517159503),(1170,13209409044479287640143),(1171,544975691784421384),(1172,3416445),(1173,169336870682629),(1174,3088727),(1175,3088713),(1176,1612349146651025481),(1177,3088753),(1178,8120729636),(1182,3416405),(1183,188186834760201105790816354310),(1184,9335124487216131555484),(1185,3514709),(1186,1932090974889607188),(1187,1040432131384615062),(1188,11584834533905645584426),(1190,12618036865013211799574),(1191,124258908332215),(1193,4058747614811979849778),(1194,15906611389),(1195,1153061708514517182),(1196,3481897),(1197,8338856165655434264734),(1198,12544177830023884349465),(1199,186922815889413),(1202,2629753),(1203,3858156880637452716454861192648068120201707524),(1204,3449209),(1205,1845887460767726323996291728719876),(1206,3514649),(1207,4464440851152175808532),(1208,139104396091548),(1209,3416421),(1210,3416373),(1211,107597386669564494705139740),(1213,1148521271623344282),(1214,8781695141208057634985),(1215,1932092074401251350),(1216,139652205445189),(1217,2916357),(1218,75263786686757732990992548),(1219,5),(1220,14227791877),(1221,25502392379),(1222,1612349146651091017),(1223,14020088490508136546308),(1225,3383639),(1227,828762948696719399),(1228,414377900465750052),(1231,3481929),(1232,544982289659494420),(1234,10330505466592283009044),(1235,563012083211010128),(1236,77380144830941916288123055),(1237,16710811720),(1238,130307833176236),(1239,13208377722364716834889),(1240,70126220762173494508462216),(1241,1153060609002741948),(1243,1441214007326769193),(1245,8389599324),(1246,23958888540),(1247,8389361732),(1249,11363577188362316300313),(1251,544986138151632916),(1252,12618036868861838114889),(1253,8389599285),(1254,46734747664404),(1255,991300),(1256,8120868937),(1257,23891451977),(1258,12544200349122673680409),(1260,14315015698961427202052),(1261,8781690634857973596329),(1262,140754602647735),(1263,169328750534692),(1264,1396149973036736534),(1265,33618507613225017479224233736771504560341063434246),(1266,1396163716932083743),(1267,1333127614860410888),(1269,1414164371814653978),(1270,563000536661114953),(1271,124835942824942064489250820),(1273,139104396083413),(1276,131955422748872),(1277,23891189801),(1278,111232982473814758109184048),(1279,1387141674270367780),(1280,1612350796187099206),(1282,112162871140533),(1283,16980517045),(1284,12617996334815924117529),(1285,563010433741979690),(1286,563000536795357257),(1287,68723436609562),(1288,140204444573927),(1289,50583239802953),(1290,14610172612439680614406),(1292,1387141674538803236),(1293,202317723467817),(1296,1139543212782231701),(1297,1153061708111536311),(1298,12544200348022960726045),(1301,1414162722144378906),(1302,77380661380308926557708457),(1304,170428262178854),(1306,7822248249102035091608),(1307,112712626946228),(1308,12617996332616565530703),(1309,16980353196),(1310,139103053717676),(1311,1076469725167837367),(1312,131957302050973),(1313,1845904795555053787171227095318532),(1314,8523251547150365376681),(1315,563012083210747952),(1317,1139515171880214698),(1318,129205368488123),(1319,17114316911),(1320,140203505017022),(1321,24361189426),(1322,104466222637223),(1323,71335294344894647226482863),(1326,25301065788),(1327,8389599292),(1328,66528037683280),(1329,1540282755714834502),(1330,1396176911071592495),(1332,963886874597425235),(1333,15495544278082228994074),(1336,140203236450487),(1338,98966449619093),(1341,229254281846834),(1342,1657386792460804137),(1343,1787979085415235588),(1344,1751946989861388292),(1346,900818887225417780),(1347,1153060608599883932),(1348,68623119475399427754960492644949606404),(1349,10920801280799883444249),(1350,1387155418031472669),(1351,15533275520426828275762),(1352,1540282755446382614),(1353,1333126515751460900),(1355,196825936937063),(1356,139652339761235),(1357,99135717629538678218235929),(1358,1261054626854281224),(1359,1531274456545533971),(1362,57495804275338517997267879484906291226),(1364,1657386792661917769),(1366,208915598368821),(1367,1540282755446251587),(1368,1540282755446284355),(1371,140754603040951),(1372,13624737989),(1374,11584834534455803854867),(1377,188022327492615),(1379,45083533918249),(1380,117661368910023),(1382,1441214007326769199),(1385,14056842373115293614154),(1387,544968543817842708),(1389,121510330073178),(1390,139104395952316),(1391,8892389116999288766630),(1392,9187518980837935972488),(1393,1540278906216013846),(1394,1396146124410445846),(1395,140754603040975),(1397,140203236384958),(1398,1616854395814469673),(1399,1513254010252492869),(1400,1148549310444986551),(1401,5503483954),(1403,68725651423282),(1404,963211045192985788600021024774),(1405,1441220603456757785),(1407,102266796671027),(1408,1342104577746755623),(1409,50583374045257),(1411,215427258796989490060163694611),(1412,20871528498),(1413,231453305266226),(1414,1139547611097014425),(1415,26297272829388478740840473),(1417,369327608728797206),(1418,139101912670389),(1419,8634031051746929598548),(1421,7859159753297432559769),(1422,9187437918794227794073),(1423,23891189805),(1424,208915598639149),(1425,1153061703145193624),(1427,103372529342778940263686226),(1428,210470662272342588258800156676),(1429,1724175668055703886471264297074692),(1430,26297272829387928985026585),(1432,1144042955796766823),(1433,1121524415085543584),(1434,37782141979269342450565145),(1435,1333127614860410916),(1436,68723637977136),(1437,1747425245675192357),(1439,8120606761),(1441,66526561099826),(1442,68727597391925),(1444,17114833086),(1445,17114832959),(1446,1531271707766530077),(1447,12545227169837714227229),(1448,1531271707766693965),(1449,17114833134),(1450,544996034964021289),(1451,103366957998188231062380569),(1452,495452589698752585),(1456,544983389171138582),(1458,17114800318),(1459,140204713033918),(1463,1531292598890307604),(1464,1139513522209980564),(1465,27985420347),(1466,140203907727550),(1467,139650056806451),(1468,229253879095315),(1469,11584825526704914251795),(1470,1765440743830519847),(1474,140203705983159),(1475,12544168821175697825812),(1476,131954214576300),(1481,140204713058494),(1482,195717969240100),(1483,140754603090107),(1485,66528037683241),(1487,162730741145638),(1488,12617982821817884336153),(1489,169328347815956),(1490,117658147291287),(1492,10330568524683647590420),(1493,8560329682882372378760),(1494,103373488145590321424834580),(1497,140204713017564),(1498,140204712829116),(1499,1148547113099509926),(1500,8154442768665032409258),(1502,1612349146651091011),(1503,15906439365),(1504,208915598630997),(1505,1715922041402204228),(1507,140754603090127),(1508,117660563210391),(1509,7896035226496384942232),(1510,139649251942449),(1511,1396149973036736550),(1512,126045163792461872748347396),(1514,9445872506752915439797),(1515,66526561083442),(1516,1153060609002799291),(1517,16980517051),(1520,14647012062340782800900),(1522,1153058409979240617),(1523,837769594638147638),(1524,3210102798083458220057),(1525,66525956890679),(1526,8670987630975558926500),(1527,208915598630989),(1528,1441185969645805593),(1529,76171182126819398229393511),(1530,614090803816416128958354473145),(1531,382851053202612249),(1532,202317723590735),(1534,229253677801527),(1536,8389599291),(1537,8389599277),(1542,990909030104400020),(1545,594281949503896141948596985914),(1546,17114734782),(1547,65893467783028445508092062),(1548,66525956890677),(1549,9445881522748665798843),(1550,1148557009375371451),(1551,145655974592827369775372087065332959723524),(1552,139101912670395),(1553,7859263338287885222045),(1554,1071985919098699943),(1556,544983389372465174),(1557,140203773452446),(1558,117661771563207),(1559,563012083210739753),(1560,1040435979809628329),(1561,188182603630526434778317717508),(1562,77380144857964063808143528),(1563,140203705950367),(1566,1148531167496429742),(1567,140201558532279),(1568,140754603008183),(1570,1153061708514189495),(1571,14647012064539806056452),(1572,12544767872495180750916),(1573,544758000333977082968624504882),(1575,1612347497383321641),(1577,9298194960917522522197),(1578,842270998262964375),(1581,1139540462862434491),(1584,1148550412171329694),(1585,15503868082),(1588,963886880972759098),(1591,102265185853589),(1596,1148531167496462510),(1597,140201558532283),(1600,41210936227062727977212859578256916574),(1605,1603420020037714044),(1610,1711499812279394416),(1611,136351924650042),(1613,1017916331734122660),(1614,113812272791734),(1617,76775645036653104183443577),(1618,918837140468826260),(1619,45084540624951),(1621,824258248618221716),(1623,886441239310459122617369034876),(1630,15503868085),(1634,8338730057169554972838),(1635,1116992771199557683),(1637,1080963973643755579),(1638,846820507485345285507434299446),(1639,594281949503896141948328550454),(1640,6937178365188342412731275467743314),(1642,846777347407683748),(1644,208924256993466),(1645,139650460467263),(1647,13909205359683929710617),(1650,1396172513293557801),(1659,28455182396),(1661,846820508001935232743575797814),(1662,229255557242922),(1672,1613945),(1683,1116991672023973949),(1686,983013855466622432636825837576),(1690,113262516986039),(1691,9298122893429356421191),(1698,10805797016),(1699,1139539913106489500),(1705,1612349146651041871),(1708,1153060607593382069),(1709,107597534130900701794140166),(1715,1153060609002791125),(1716,1531305793096966229),(1717,1035930177266196582),(1718,227054654545973),(1719,103366643761306),(1721,1297054836503805975),(1724,23891517517),(1729,2449701),(1730,767593554413274295213503209522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32e0f080cf10c9 0xd8c616804b03f9 0xbbc1598cda81e7 0x2bc26887b48203) (w 0x1184312844d01e6 0x20ea057c4f90c0a 0x5406540f397ce 0x65c44541079532)) (q (w 0x4d616185ca8257 0x7861c785590a31 0x25020fec4090d5d 0x2eca018c031036a) (w 0x77e5da84b103be 0x284a016c4b10059 0x87c02f420b8926 0x238c0cd42158c5e))) (q (q (w 0x7360e6819c8337 0x25320b0c19b02c1 0x1ac2ef419b918a 0x6210dc5f71766) (w 0x1a44b7424d802e 0x19642a8859e84bb 0x97e2e985d101ee 0x1f943ef866d0fc1)) (q (w 0x28f409e898484cf 0x17841178bb903a6 0x48a13cc2df0bbe 0x178413c80150956) (w 0x17b213cc60105be 0x2c5c436429b993a 0x178425a8a86854b 0x20ac28989aa8557)))) (q (q (q (w 0x1a5c47989d3107e 0x24544e186911192 0x180415582bd02c2 0x2b9c02642ad88c2) (w 0xb2e20389528563 0xc2418584f50099 0xb962008af685c3 0xbae4218225105d)) (q (w 0x211c41985130fd5 0xbf62678ade85db 0x222a187c3ab1435 0xd4643983478926) (w 0xbf60bc84fd05f9 0x21421b0c49310e5 0xb740ec43659802 0xb7624989ba83b3))) (q (q (w 0x1744454438390e6 0x290412c8546870f 0xe2e0b9814884b3 0x5560aa81cd1989) (w 0x35ba0e6c5fd178d 0x29042ef439d837a 0xacc0938312874b 0x12cc12c43138572)) (q (w 0x9e4472883e84b3 0x96459943b38fc6 0x15ec1ec8a411646 0x11945a985ed15e2) (w 0x141c14582598122 0x18fc03582aa876b 0x5f658f817c80d7 0x1c421dcc15f13cd))))) (q (q (q (q (w 0x2c243b543c38822 0x8bc15c43c5844a 0x1d9419b88da878f 0x15546a9858c866f) (w 0xf5e56985d0879b 0xf6e2b385690099 0x2fc06080610109 0x2fe2688276810b)) (q (w 0x5e427e827d1862 0x2fc52240c1846a 0x52205fc17909fa 0xa844ef81a50296) (w 0x191431386ad0d22 0xafc11083fd07c3 0x88417783e087e3 0x11cc28c43e1857e))) (q (q (w 0x1016240888a87ef 0x1cc435482a307ee 0xfde44e86970d22 0x6fc0aa8381003d) (w 0xfdc4ef814b0292 0x88415f83f107c2 0x153451f812710a2 0x13c406488ab03f6)) (q (w 0x13f417784d109e6 0xa0c41382fd02f2 0x30611a80c1017e 0x1012093c97f0c8d) (w 0x22045b083fd080e 0xd242b780a9024a 0x23c45384f309e2 0x304268823504f6)))) (q (q (q (w 0x5e411a80bf050a 0x19ea054c4fd05fa 0x255404840bf8a1e 0x2fa060c63f0556) (w 0xb9c1d24155876a 0x2e8c0ad8244837f 0x20544e9881682b7 0x75c26285aa83f7)) (q (w 0x177c08484b3006e 0x1522084c5ff0bba 0x29c43941d7835e 0x9165bb8850814f) (w 0xbf641f8a131081 0x4242a085351359 0x20a41df88408703 0xed62cc8908874b))) (q (q (w 0xed21dfcbbf0859 0x4244b885e10206 0x2a121dac5ff0702 0x2bca1f0c4db1432) (w 0x81418d80531652 0x9940af806703ae 0x16bc35386bd078a 0x19e32286ad0546)) (q (w 0x19c40889c30fbd 0x3c1f0814b038a 0x192447982a111ce 0x191c32086ad0d4e) (w 0x24ac1d286450b5e 0x1a42007ccdb15fe 0x118422b800f0c4e 0x2bfc15e80e7089a)))))) (q (q (q (q (q (w 0x2f941da8b0d0df6 0x17fc1c085e117b2 0x32a007c10912e2 0x14d4226845701fe) (w 0x17fc1c08bd90212 0x8843fb400f801e 0x17ac61e40678ff6 0xa2407fc9031726)) (q (w 0x17fc148844d020e 0x3c1c086fb08ca 0x118422b85ff0b9a 0x210409087fa801f) (w 0x359c02041099026 0x48600784f90bfe 0x205441f83cb0ff9 0x20641e5880083af))) (q (q (w 0xf2c40742059086 0x222a148c82710a2 0x20c218dc881080e 0x32a1c0c82f080e) (w 0x32e0908457089a 0x3c2838bdb0521 0x245c3f541218196 0x482148c81d100a)) (q (w 0x281c0eb4121940e 0x3c28280cb0a0e 0x254c14641d797b6 0x153431382050d22) (w 0x13e42838aff1212 0x32e22680cb001e 0x17ac2ce89031879 0x3e090800f0bfe)))) (q (q (q (w 0x2f6c0078a070195 0x2162007c12103ae 0x88432340cb8522 0x75e1c78c1e8243) (w 0x8162bd857d0099 0x2a7424a88e90ca9 0x32e0658868851b 0x22a2148c3291081)) (q (w 0xc42194c80f0312 0x93c17443118c02 0xb220edc10503b6 0x93e18880150246) (w 0x48c12786010995 0x48e0078311002a 0x894127c98115e5 0xb264288107107a))) (q (q (w 0x2eaa091c4a70245 0x11840dd4311803e 0x113402085010ed2 0xe962e484dc8377) (w 0x2b1a0ddc4570375 0x12e454343b5843e 0x231c0a443c58bc2 0x21e0438caa8797)) (q (w 0xf862e8841b09a9 0x5dc02685770f95 0x209c03f870082ef 0xfc642888730fea) (w 0xac21fbcc5310d1 0x17ec5b28307060a 0x272404c87e28563 0x10164768ccd086e))))) (q (q (q (q (w 0x105e25f80a11521 0x2aa20dc21f160d 0x10bc20240ab800e 0xa3603e828c880b) (w 0x5f21cbc409072d 0xcdc26a417d804e 0x5ae33a816a8853 0x90a220c5f7156d)) (q (w 0x132121c22300f2 0x1f44e344678ae2 0x11f623086e888e7 0x210c4ea86ed11e6) (w 0x2104232844d0fc2 0x24424784b11026 0x18ea048c5f70bba 0xcfc38d88431286))) (q (q (w 0x118441f86e9089a 0x120624784b11082 0xedc246cb230999 0x178458a8465093b) (w 0x24452084810996 0x2102048c00f0bee 0x50e048884d0286 0x71c107866503e9)) (q (w 0x89c19a89fd11ae 0x10cc14a882909aa 0x1d743b08c4112e6 0x22b42dd8c130eae) (w 0x1e44503884b06d2 0x211420385f70ef6 0x213441f8843002a 0x50c5da82bd0122)))) (q (q (q (w 0xa6c1fd84cc8903 0xfb214dcc131882 0x40c14d80ff81fe 0x77c2408a3705d2) (w 0x101c0a184b1176a 0x5442285f71086 0x2102081c091109a 0x40c2218c97067e)) (q (w 0x112c081c091107e 0xa6e2848a2c8287 0x21342fb8a0701fd 0x3fe00a8845080e) (w 0x163c1f588bf0385 0x1cb421981e10a36 0x29843ab875d0752 0x153c4268c970b7a))) (q (q (w 0xfee42388491096 0x13c4208b4f1865 0x10cc14a8455122a 0x1d841d4893d0d5e) (w 0x325c1b487570eba 0xbbc2e18b9b14c2 0x31042f485ed0a9a 0x101c2fb877b0f66)) (q (w 0x212c4268015108a 0xdac00a884507f6 0x40c0a1884301fe 0x100450940918122) (w 0x100424982fc81ff 0x3fc42041439082 0x2f54156881281ff 0x123c2ee80910882))))))) (q (q (q (q (q (q (w 0x17cc23287e101fe 0x210441f8143109e 0x21442308041108a 0x248404b801881ff) (w 0x101c36886f50872 0x56431f401986a6 0x115c07f4143878a 0x5665118b6481ff)) (q (w 0x124c422801510a1 0xaac0488850855b 0x2bfc04c836f057a 0x173408482851052) (w 0x1064156884f0c02 0x118441f83ff1026 0x210a084c4650fc2 0xa42084c109089a))) (q (q (w 0x13fc2268c6908ca 0x3fc40981090a02 0x196c05e41098832 0x24c0398291884a) (w 0xde41f4893e8557 0x25644cf87c10ca6 0x18fc09142ad802e 0x126c248884f108a)) (q (w 0x2b8c49f42fd891e 0xdbe42187b30f22 0x1be41b786790f81 0x1e4414880f5055a) (w 0xaac057884b0f66 0x3fc23287e1002e 0x210c20c8c69067e 0x246a148c10905fa)))) (q (q (q (w 0x23c04c882902fe 0x210c23287e10522 0xa4607f81090ff6 0x20fc14885fb10a1) (w 0x140423283108523 0x3fc08482910516 0x4a2084c461089a 0x64438e4129846a)) (q (w 0x42422b88408323 0x9cc5e4891a8213 0xa46140822d02fe 0xaae17c812f0641) (w 0x214407f8a110205 0x1c5c23e40ff88c2 0x210408485d10eda 0x3fe07f884f08ae))) (q (q (w 0x188c2108a9f1655 0x135c11d85d28207 0x4264b989290d5e 0x38a016c6030059) (w 0x9fc58d423b824a 0x139c0f784e0855b 0x12fc04b843685fb 0x14044be4311880e)) (q (w 0xcae195843c86df 0x175a1bcc4931605 0x20d21e2c33f1786 0xfee42d87ed16ae) (w 0xfdc249898d10e9 0x12064f6847d8b9e 0x2f0443a44a38876 0x1c9c4948649080a))))) (q (q (q (q (w 0x128e251843b0e42 0x215c20284930c39 0x10ee21d84a310aa 0xa545a785d91651) (w 0x1db43b882270dd6 0x124c2e888b115ee 0x1edc3c988571056 0x115c08380150efa)) (q (w 0x11345b2830305de 0x2d3c13a44a388c2 0x12fc3758433052a 0x220c3b6876f0ee2) (w 0x12ce4d785d10f36 0x11f4259898d1119 0x153421d83c10946 0x119408382ef0606))) (q (q (w 0x15c4158801508ae 0xc1402685fb0bd2 0x6342268b65060e 0x161c435447d88c2) (w 0x11f424088548947 0x115c08380150946 0x17a42b882b10a9a 0xc1c182804d0bf6)) (q (w 0x11840c6844d16ca 0x223c4c6885c88fb 0x1184226847d10f6 0x17a42b8854d031a) (w 0xc1c182804d0bf6 0x334443d447d96ca 0x173c1fb85d08903 0x80c23685d08967)))) (q (q (q (w 0x215a101c3530872 0x1cdc10188531782 0x1204259872d07f6 0x2f0443242039252) (w 0x24a4324820310ea 0x10ec23e87210e4e 0x41c2308465002a 0xc0c0c6844d08ae)) (q (w 0x17a42b8854d0562 0xc1c182804d0bf6 0x87c47a420396ca 0x20bc43f82791032) (w 0x115c42a887510ca 0x1faa1fdc44d08c2 0xcfc5ac89cd00fe 0x1f8c352882a8877))) (q (q (w 0x4fc416447d8876 0xe1423e886910a6 0x290459184cd091e 0xfec0d9827902ea) (w 0x41c2308465002a 0xc0c177844d08ae 0x17a42b8854d07b2 0xc1c182804d0bf6)) (q (w 0xac40c6820316ca 0x115c0838bfc827f 0x1bd409f80ff089a 0x20b44e9882a82eb) (w 0x118437a897302ea 0x2dc22d417588ae 0x10e438a86d106ea 0x20ac3ef833f06a6)))))) (q (q (q (q (q (w 0x1cc10040b7905a 0x250c1aa83b3116e 0x191c093826b102a 0x1f8c25f80990086) (w 0x11a43be885310ae 0x1b443908051124a 0x10145b282ef0d3e 0x41c0ba80b7044a)) (q (w 0x113422b846508c2 0x4fc07f80150bf6 0x5d405b82250d5e 0x115c083813f01fe) (w 0x10e226846508c2 0x894357869f05d9 0x41c23280431066 0x113409f80ff08ae))) (q (q (w 0xbf41bc87a88087 0x46c4c682a500a2 0x41c56183530872 0x28541aa8c46816f) (w 0x12fc2498a0115ee 0x214c42b885b06fe 0x2dc42e877d0f6e 0xb1408380151586)) (q (w 0x21a41fb83c4816f 0x32bc16280b710b2 0x5436886f50e42 0x25cc5b98c8a816f) (w 0x153c367412781fe 0x215c42c885b0926 0x14426a833f0f26 0x1d9c38b86eb12be)))) (q (q (q (w 0x146251898b0eda 0x14444789c910b9 0x1bd439080b7195e 0x545e381270da2) (w 0x11841e080ff020e 0x56409f844d08ae 0xc24185804d0bf6 0xb2a028cb650086)) (q (w 0x214c43388170442 0x1a8c4f340b790d2 0x206c00b83751742 0x1f7441087770f56) (w 0x19c36a86490cfa 0x1c9c39482210452 0x19e1a9898d12a6 0x119422681070195))) (q (q (w 0x10c028800f017e 0x32e22b84610bf6 0x1f8c40a82210e89 0x2fc05b80cb00ce) (w 0x41c2308465002a 0x4fc07f844d08ae 0x3c185804d0782 0x17ec02885e90a9a)) (q (w 0x19e5b280430612 0x205411082bf030d 0x10ec1c240bf8fc6 0x132c05b848f017e) (w 0x19c14285cd04b2 0x14400785e90a9a 0x17ec00a804302b2 0x115c083846108ca))))) (q (q (q (q (w 0x10e09f80ff089a 0x11bc23881a712cd 0x27ac1508423084a 0x1a6435486891286) (w 0x1fc15f89c30d22 0x1e043df881906ee 0x3c0aa40518f2e 0x56443c80510cf6)) (q (w 0x21d443284650fce 0x10c2308855002a 0x2d94177813f01fe 0x17ec2268457020e) (w 0x19c105887e80cf 0x21d42308855020e 0x10c22b8865002a 0x23d442a4067889a))) (q (q (w 0x219400a887508c2 0x4fc03382eb08ae 0x482021c44d0086 0x19e03f833f128a) (w 0x118423282670fc5 0x4fc2268457020e 0x21940288878816f 0x3fc5f4885510ea)) (q (w 0xcfc596405195fe 0x20bc416882b1022 0x118400a80b700a2 0xbbc2268457020e) (w 0x10c50880ff16ca 0xd72028c13f15fe 0x17ec02883090616 0x7fa028c04316ca)))) (q (q (q (w 0x115c22680150462 0x20b2021c04300a2 0x23ea028c8310926 0x2bb44d740b78aae) (w 0x20f43b1880e817f 0x124c4df40cb9152 0x22a44c0888b0243 0x32e06588a2824f)) (q (w 0x4fe118841118c5 0x2d4a0aac5f7047d 0x140c4be41598a9a 0x12f425f8a1482eb) (w 0x12c0b7895a830f 0x5be30081608097 0x48c0cb80cb01fd 0x63622b80150376))) (q (q (w 0x22541948291104d 0x33da0d9c8a31662 0x274c14f88f3057a 0x6ee4318873020e) (w 0xab404382bd0601 0xca4413822d0376 0x22a422681b3050e 0x2cc444a84ff0a02)) (q (w 0x153c44d41b39146 0x22520ddc8931142 0x13fc2a781ff8086 0x80e021889c8403) (w 0x10c45142018402 0x2cc2100c2010417 0x7fe10581ff0086 0x212105cb311129)))))))) (q (q (q (q (q (q (q (w 0x5c15586bd0cae 0x193c45987f5025e 0x186446d8873163a 0x174c24c8493057a) (w 0x1f643c687a50ba2 0x1fd211fc04310c6 0x117c440831b0c5e 0x286c439836d089a)) (q (w 0x1bdc21989d309aa 0x218c3b6876f0e2e 0x8fa12cc043107a 0x17442e9849705a6) (w 0x209c428822f04b2 0x222c065883d041e 0x154c0d9880f0652 0x80428082030aa2))) (q (q (w 0x10c45181ff0086 0x209a100c0431152 0x6cc0c64203876a 0x80a0c6c201002a) (w 0x29c41e82c904f2 0x63422b844d0246 0x82c27f8501101e 0x113414841b39146)) (q (w 0x119422b80a70512 0x82c28084ff0366 0x6360c681231146 0x63208fc097023d) (w 0x3e426c418d8086 0x2e2207cc973127a 0x26c42d9827303aa 0x2b841b78179050a)))) (q (q (q (w 0x5409188a88367 0x7561708c308247 0xc6c413821f049d 0x113423084570246) (w 0x9e416442018086 0x118422b844d0402 0x80612d80431152 0x20f433d81b30511)) (q (w 0x115c230801f0402 0x22a418d84650c02 0x7fc0c6854d0246 0x6820c6c44d0086) (w 0x1db423084570086 0x3364249812a8343 0x6ce23088628257 0x1db438b8461026d))) (q (q (w 0xe1a0ffc45710e6 0x21cc0d0812b8256 0x10c0c685cf08ae 0x173c20c812a831b) (w 0x1fc33d88268257 0x119423687f5164e 0x264c4a185191892 0x274c389871b0e56)) (q (w 0x63443189810186 0x180420c80a71116 0x11842268881113a 0xe4424a8a888187) (w 0x146421081a7074e 0x1c6c39589430a36 0x1e944e9833f0e26 0x9e407f87d90f1a))))) (q (q (q (q (w 0x56a0d0c89d0366 0x14641218391071a 0x1fd4395869b00fe 0x53c23287130e3a) (w 0x1e94285880f13f6 0x209c44e87d90f1a 0x1fd203fc18d0342 0x218c5fb815b88ca)) (q (w 0x6340d0882700fe 0x22a444580a70186 0x1fe20c812b0246 0x30e04b80931169) (w 0x7fc03f845710e5 0x48e69a82b280ff 0x4ae007816f00fd 0x6360de88e10739))) (q (q (w 0x21cc0cb83471419 0x21cc0cb81268343 0x65e2e7846108ae 0x52c0c580771955) (w 0x30bc41383a50a9a 0x3fc19480cb058a 0x10403f84cf1302 0x220450684931116)) (q (w 0x65c22b844d10e6 0x173c2308863101e 0x329c41e40778b16 0x10403b83f10522) (w 0x41c50684931116 0x21cc4c0844d1102 0x218c0cb80ff08ae 0x1f040ad407788c2)))) (q (q (q (w 0x53c37f869712b2 0x5bc06080ff104e 0x203c03b88a90c02 0x162c03f846110c6) (w 0x220437e883c80ef 0x32c2d682168197 0x572065c83d1102 0x113403b88a3015e)) (q (w 0x62057c46108ca 0x1b9c49e891905fa 0x5c3ec87a513aa 0x3c454849306a6) (w 0x52c4cc40199146 0x209c14087ad1302 0x32c44584930032 0x1fd405788950082))) (q (q (w 0x11342328881020e 0x22a42308863101e 0x21cc03b88a3001e 0x144c43d401988ae) (w 0x1b1203bc7ef106e 0x154c0d540af937a 0x184419385190a3e 0x32e31a86310d0a)) (q (w 0xbcc2a981a903e5 0xa544b4820903da 0x24cc2ca415b8ec2 0xa0c5d2415d8b76) (w 0x65e1d685d68317 0x6ce3e880430fb1 0x7ce3d087891169 0x17120ffc9291559)))))) (q (q (q (q (q (w 0x85441e420199be 0x6414782850fea 0x21cc30081268407 0x1fd2093c4570082) (w 0x1194428882700ce 0xde4454816f0182 0x29c445807f024e 0x218c22b88730082)) (q (w 0x24641f9819e80cf 0x25744cc86e70296 0x7c41384930406 0x141c3a488a90fea) (w 0x19c0078605035e 0x2604439801906a6 0x29c445889510c6 0x2202007c4570082))) (q (q (w 0x2142007c00f089a 0x22040af81a103b2 0x1404431844d0432 0x1fc094883d0b52) (w 0x7c00c800f0b16 0x106454845708ca 0x2202033c6010b99 0x113441e821f166a)) (q (w 0x1d2405487f5104e 0x1044518605035e 0x260443980671152 0x64007850108ae) (w 0x22a40958850801f 0x220458782d1057e 0x1fd4226883d043e 0xa2c1478285104e)))) (q (q (q (w 0x21cc00c8981001e 0x18d2007c46108ae 0x662e88499092e 0x1e3a020c3491851) (w 0x55c51a406782ae 0x9cc0c5827a80ff 0x2a66108bb4814f 0x15402b815d0f99)) (q (w 0xbbc60a87d880af 0x14e02a80530642 0x14a02ac5fd172d 0x16e2029c05712ca) (w 0xbbc5e740578b62 0x14e02981b28183 0x13ec4d481f712ad 0x17044968ac2824f))) (q (q (w 0x4ae11880668253 0x1e820b7c0430f49 0x10bc3ca816f10ee 0x1e4c19f89268317) (w 0x1e8400680130896 0x62c3cb879502de 0x4a43d0400d8886 0x343cb840702de)) (q (w 0x363d280150f32 0x5da009c2df1769 0x2132094c503099e 0x14c45b416f998e) (w 0x46029801082ef 0x236a0c5c05313b1 0x14c318419f80a6 0xa602980288343))))) (q (q (q (q (w 0x18620d7c0530c69 0x14c01f41b380a6 0x14c319403f801a 0x14c30d41d9801a) (w 0x3431c41f7801a 0x14c50a420380a6 0x14c4594215801a 0x3446b4217801a)) (q (w 0x8fe00686108433 0x90e00680531485 0x184a127c00d0ec9 0x340014259801a) (w 0x99e00686148007 0x2a02135c053093d 0x14c1ad4279801a 0x14c0068af88503))) (q (q (w 0x34029893e850b 0xa260068bd0850f 0xb62145c00d14fd 0x344f1428f80a6) (w 0x14c4b5429180a6 0x346ad429f801a 0x14c25042ad80a6 0x14c00683588563)) (q (w 0xb2e00689ee8593 0xb6600680530c51 0xe5a13ac00d04e9 0x14c61942e180a6) (w 0x656029819485d7 0x97e006805304bd 0x93600680530499 0x31e029800d018d)))) (q (q (q (w 0xbb600680531651 0x1c6029800d00e1 0x2ae00680530155 0xc06029800d066d) (w 0x5f209ac0530269 0x34214417d80a6 0x340eb430580a6 0x14c05b41d780a6)) (q (w 0x3408140b7801a 0x14c061410380a6 0x14c0c340c3801a 0x340654187801a) (w 0x14c0f940cb80a6 0x66029801883e7 0x62a006c00d17c1 0x8640c540538406))) (q (q (w 0xc6e46584388613 0x1d544c9875d11f2 0xca60b78626864f 0x2d242be857b18f1) (w 0x155c218433796a6 0x229c4618894868f 0xd6e07b826a86b3 0x15a04ec09d0431)) (q (w 0x19a02bc41102fe 0x15dc299435d8b6a 0xdd60af8a3086df 0x25ea1b7c4cf06dd) (w 0x2f2a1b9c30306e6 0x69c0eb4235846a 0x264c18d43778352 0x5a218dc5ad1232))))))) (q (q (q (q (q (q (w 0x2ce21bcc2150ce6 0x10c0074385841e 0xe5e3168658870f 0xe961c385bb110d) (w 0x13ec2b581271869 0x308407281d0824f 0x39625b8a3d0956 0xd4c273815f0795)) (q (w 0x73a0e8c5b50b62 0x6561b3819508da 0x19920b5c26702d5 0x3f411d41cf8432) (w 0x22442a78a0a86cf 0xe9e4528899113e 0x1b921d6c8f9152d 0x18ea1d9c3eb0052))) (q (q (w 0xc221dac3410922 0x146c1c8838d034e 0xf2e39583c58a32 0x35e03180e901ad) (w 0x9921f8c5110739 0x3ac1b143f380c2 0xd8e333836881d7 0x174c10182d30315)) (q (w 0x7bc54543f78792 0x24a4107813307ee 0x16f43ae89590eae 0xa240418b8687ef) (w 0x4bc01e85ad044e 0x684330864d07ee 0x124c3c185a3033e 0x23243ab8929127a)))) (q (q (q (w 0xc8407785d90eaa 0x286c1e483ab05a2 0xa54107831d0cb2 0x16f43ae84330ec2) (w 0x11ec1c885608107 0x9a42d6800d02ca 0x43c089810d007a 0x1ccc33083f70072)) (q (w 0x168c0c5819f0342 0xf24041877f10ce 0xc8432c8a1b0756 0x24a410785d901de) (w 0x1d7421987570d56 0x1d8414a87551192 0x293c1a840838b7a 0x1d74219865905de))) (q (q (w 0x2e1442241658b7a 0x2e1442042698926 0x19642a6835104d2 0xc7404182c500a2) (w 0x1d84219829502ca 0x1462de820f0eba 0x20e18e81110645 0x232417c803d063d)) (q (w 0xf63b082950eaa 0x4461c38a5f110d 0x5960b382f704c5 0x59e43784010d5d) (w 0x33ea021c0431079 0x17f400a83810e86 0xd4c17e824c84c7 0x98c25e87431066))))) (q (q (q (q (w 0x267c47c89930622 0x17143ae87550bfa 0x10c41c80151062 0x98e415882f0b16) (w 0x115413184590fbd 0x79406142638886 0x1c0a061c921129a 0x20cc2ba84cf0772)) (q (w 0xe0400b86530186 0x110c3ef882b105e 0x267c4c9845908aa 0x16ec3ae875512b2) (w 0x60c00a88310ef2 0x98c41b80431072 0x139c17e83788187 0x23e44c9892104c7))) (q (q (w 0x66c3ae8755012e 0x541c088310b7a 0x1f7c02188390186 0x20bc22a882b06a6) (w 0x2d4c41d40c38886 0x20a42ba881103fe 0x17dc2588bd484d3 0xa244c5883a8513)) (q (w 0x9a6494882904d2 0x294418380e30319 0x1542f485f70a96 0x133c2ba801504d2) (w 0x14bc0de882884d3 0x133c2ba82691316 0x1d0c2fb883b1252 0x30c41985c50eae)))) (q (q (q (w 0x30e22c80431072 0x14fc2fa8c1b15fd 0xb64073848c84d3 0x163455483e307ce) (w 0xa5418889fd02b2 0x1d543b084331326 0x20c43bc85c10eba 0x10c41c87df002a)) (q (w 0x2ed425882bd0bee 0x20ac221882f08b2 0x163c1f382d882b3 0xd463bc854d0b1a) (w 0xf0416c851d042d 0x6c4183819f009a 0xd4407985f11806 0x26ec24c84970ef2))) (q (q (w 0x1d7421980151062 0x16ec3ab89290ba6 0xc4402188391076 0x333c2dd87551326) (w 0x10c41c883702b2 0x20ac06188351062 0x110c41784590fbe 0x8a41e54043802a)) (q (w 0x24bc12640c38d5e 0xd4c27383790b8a 0x246401f87390abe 0x1ad2079c99307a2) (w 0x349c1d34159807e 0x9c613882768363 0x1afa13bc23717d9 0xd460508265023a)))))) (q (q (q (q (q (w 0xde644a80151105 0x541c38c01110d 0x57c05883788703 0xc0c13e8273148a) (w 0x28e45304273845e 0x1d7421983d117f2 0xd421bcc7551326 0x6bc148866b03ea)) (q (w 0x23e4139888a874f 0xe1c44385bb0eba 0x200c08882d11036 0x1d5c494898b108a) (w 0x4461c388870b76 0x106408880511375 0x189a088c387110e 0x30fa139c339001a))) (q (q (w 0x19421dccb931206 0x28e05182110d1a 0x3b46b982590cc5 0x81c2158513013e) (w 0x222c1dc883103fa 0xa543aa88c90f06 0xafc4ba82410ec2 0x1d5c0ff88890442)) (q (w 0xee441841fd908a 0x7fc14a88890856 0x221c2de87570ec2 0x2d144444259870e) (w 0xf8e1c388870772 0x61403080b50145 0x81c30b831d03da 0xa544ef82411462)))) (q (q (q (w 0x7f401e89751192 0xe943ab87550ec2 0x9641f1883105e2 0x221415f82210532) (w 0x1544530403d9116 0x19740d981d907ca 0x18c0f1868301b2 0x1e0c15089eb021a)) (q (w 0xf418e86170d1e 0x1d5c4ba824101da 0x1d8414a831f0442 0xafc1c38887074a) (w 0xbbc5a4888a807b 0x7fc444803d00c3 0x277201ec3a50eae 0x27945be40638bee))) (q (q (w 0x138c2708281049e 0x35e41ad40a3977a 0x60c1498050816b 0x135c6bc82eb0296) (w 0xaf43ab897304b6 0x297416982d505a2 0x206c11789bb0b86 0x30044228a5d05a2)) (q (w 0xe1c44385c30f06 0x36617c821680a3 0x1702086c0551115 0x102c3574185864e) (w 0x7f6503881a83c7 0x253a12cc3670575 0x290417442d1899e 0xfe42fe812685f3))))) (q (q (q (q (w 0xc9e2fb8c40824f 0x2f6c422803d03f9 0xadc69a819883fb 0x15c3ed81bd0a2a) (w 0x8cc29d84cf11d6 0xd6e4c588448333 0x16f43ab8929021a 0x281c1c388871112)) (q (w 0x174c16980b4821b 0x4c44480b59376 0xe1c443888b0f06 0xe943ab892912e6) (w 0x1164246401390ce 0x151c1738367876e 0x77c5da85f70512 0xe044448adb0496))) (q (q (w 0x222c0868013108a 0xb8c1b3401390ce 0x17dc01e88450152 0x222c258824b176a) (w 0xf6009881b10ce 0x206c1c389cb110d 0x4e01e88890026 0x221201ec0511061)) (q (w 0x2682028c88903fa 0x1541ad40a98e0e 0x1442df87571252 0x222c1c38887110a) (w 0x4365a8815c80a3 0x46608c811d1521 0x222401ec1110079 0x186028801300c2)))) (q (q (q (w 0xf6009803d00a1 0x16fc3ab83410089 0x4461c388870026 0x1e0c58f82b10205) (w 0x2d3c4b9803d019e 0x1d5c49e8761052a 0x4c03088750b7e 0x40e0888387110e)) (q (w 0x8540fec229047d 0xe9c33384d68513 0x1e0c0c1827d1062 0x10cc4b981031036) (w 0x2d3c3aa88c90eba 0xa540308757127a 0x16ec06783790ec2 0x221c009887500a2))) (q (q (w 0x199c1d9435b870e 0x286c1b3c4d713a6 0x1d7421989730f06 0x1843ab893d169e) (w 0x33c1bc8761052a 0x4c43a80510b76 0x20c21c0c387110e 0xac41d3862304aa)) (q (w 0xd6c26b814b0cce 0x2d3c1bc83811006 0x206c03080cf0f06 0x24f44b9803d0206) (w 0x23243ae84330eae 0x16ec3b082950eaa 0x221c009887500a2 0x221a01ec111070e))))))))) (q (q (q (q (q (q (q (q (w 0x215c009838713a2 0x2ea009c03d0896 0x28ea01ec12f012a 0x17dc1cb4051836a) (w 0x2ee25c80e480c3 0x1c2a067c1c914bd 0x23c38440e583b2 0x1d5c10f89e10d5e)) (q (w 0x8fa081c7551192 0x1941f941118446 0xa0411181e284ab 0xd6e269864a83c7) (w 0x48a1c0c5530861 0x14c4297831307ba 0xe34184431394ae 0x3c45343098722))) (q (q (w 0x3fe07f884c801f 0x884069864514d5 0x9de2698276871b 0x9660a0825914a9) (w 0x17e203805f086d 0x682192c3250019 0xddc28c4397801a 0x5400943778a36)) (q (w 0xe9e1128b12874b 0x226406a80d10611 0xf761c38789109a 0x1084211807d05d9) (w 0xbf418880f287c7 0x1d5447c8993131a 0x218469b85c10eba 0x3182079c87f080e)))) (q (q (q (w 0x20ec6228b750bde 0xfce1858c1487cb 0x119a1f2c83b07ca 0xfe41f985e90536) (w 0x17f4377889301e6 0x229412d858b0fe6 0x3ce1c380150026 0xa6e2ae81f70e75)) (q (w 0x31541f9cc170565 0xfe6181891287ef 0xfcc15d80550631 0x9ec00a83f90282) (w 0x29a15dc2330606 0x8cc00a8259087e 0x33f444d40a78606 0xc662de8a5f0eae))) (q (q (w 0xe1c4528a0b1131 0x69415e831907e7 0x1534119801507ee 0x25ea1fcc303170a) (w 0x207a053c3f9014e 0x1cb428d8807167e 0x22921fcc5bd0eae 0x15342b883f90362)) (q (w 0x2bac6528b85070e 0x8ec4ad803301f6 0x29c0d2813d024a 0x9641fb81470b6e) (w 0x8cc00a83030576 0x2e142a68318814f 0xad415e83f7034a 0x5418182bb014e))))) (q (q (q (q (w 0x15345c240fb8466 0x69407d83f3024b 0xaf415d801507ee 0x8cc18180a7056a) (w 0xe1c07088a4802b 0x3861a98184814f 0x20ea07dc0190e71 0x86459d414797d6)) (q (w 0x1abc53d88ef081e 0x6c62038af6830b 0x1ada075c0eb09dd 0x14520f5cb2103d6) (w 0xe1c286423b870e 0xaee1c3889084b3 0x208a18cc3870fe1 0xe1c43743f7870e))) (q (q (w 0xfee1c3887c87f3 0x2292202c38710bd 0xe1c44f4429870e 0x10ee1c388388857) (w 0x1e2221fc3871131 0xe1c405444d870e 0x117e1c3860688af 0x1c0a14bc387052d)) (q (w 0xe1c5fa4461870e 0x119e1c387c688cb 0x3202149c3870525 0xe1c6934469870e) (w 0x11c61c38a8e88df 0x7ca00dc3870035 0xe1c0b741f3870e 0xca61c3832882df)))) (q (q (q (w 0x6621acc38706b1 0xe1c0b34199870e 0xe1e244801282cf 0x2ea23ec4850025) (w 0x9f406640bb846e 0x12e023804a819b 0x752091c2330245 0x2417541d58a06)) (q (w 0xbae00582ec846f 0x9c2005c00b0601 0x273c007426f84de 0xbb6256842884e3) (w 0x47a180c3690851 0x8cc1b9411f897e 0x1206651800e86e7 0xa32182c9830609))) (q (q (w 0x51c214428d8802 0x86010817c828f 0x4a0bec4130025 0xe640094413882a) (w 0xe6e1cd80128733 0x4a20ac4a50025 0x12a40094485894e 0x37e06f80128913)) (q (w 0x4a06ec0dd0025 0x122c0094487890e 0xe8623583a08027 0x9ba071c46b01c5) (w 0x4bc08f426d84da 0x860118020823f 0x2062137c22111bd 0x101c40b846b8886)))))) (q (q (q (q (q (w 0x1564498448b8802 0x7b60f68426891b 0x109e1fb83bd1049 0x2bfa070c40701c1) (w 0x26c036449f8772 0xbd4207822704aa 0x8640b481ab01a6 0x1994337867f0406)) (q (w 0x78432c81530722 0x232401085190a36 0x25cc396843303ca 0xda43ab875d0eaa) (w 0x20841be85bd1186 0x207c1fb881d0eee 0x5a614c849e80db 0x1b40b480551025))) (q (q (w 0x16f43ab83a50d5e 0x1a2c108416987ee 0xa8418e828b034e 0x20440f682f119ca) (w 0x26cc1dc8813057a 0x16b42008817183a 0x23e4464829502d2 0x1d743aa87610d1e)) (q (w 0x20743bb85bd0eae 0x17d42c5881f07ee 0x109a0b4c3a500da 0xe94036816900aa) (w 0x5a62d1823680db 0x22b4034819b08d5 0x5a419a828b0432 0xf34169818b0342)))) (q (q (q (w 0x23e440b84d50ba6 0x12644b989290866 0x1d5c3ae8493092e 0xe942de89bb06d2) (w 0x20941fb881d0eee 0x7b603683931042 0x7b42fb816100d9 0x1abc24583a482c3)) (q (w 0x7b4220816115fe 0x1b41fb85bd0eae 0x586333818480db 0x5a20c2c5f70e85) (w 0xde450d84d506e2 0x20944dd830f0932 0x1d5c49489730eee 0xfdc2dd875d0866))) (q (q (w 0x1d742198061080e 0x63c1d283f70b76 0x25641078b9f166e 0x1861fb85bb0eba) (w 0xe41488b851021 0x1d74219875712e6 0x2a920c7c7551192 0x263c21b8ab1022a)) (q (w 0x158410b858d097e 0xa40cf86dd031e 0x126440983790e72 0x300c4c58019092e) (w 0x15d40c288251376 0x1b426f87770a2e 0x10cc3ab86ab1252 0x16ec3aa89930eba))))) (q (q (q (q (w 0x661d2840707ee 0x61c21b8aaf0139 0x101c33286690406 0xbbc2a68b668053) (w 0x33c333804f104a 0xde41c0802902a6 0x6440f89cf06d2 0x264c3ae84330eee)) (q (w 0x16ec3b082950eaa 0x661d2840707ee 0x16ec3ab89730d6d 0x3ec412402987ee) (w 0xe9428b81850ac2 0x27603684df0eee 0x5406582271021 0x26ec1f7898b0932))) (q (q (w 0x24a41fb87770b9e 0x33e1d2881f0e5a 0xea40678b531049 0x7bc04e84d5115a) (w 0x19641bc8a1b0a9a 0x10cc3ab892912e6 0x101c1fb85bb0eba 0x18400c8029074a)) (q (w 0x110c0fd40198032 0x20643ab89730896 0x661fb85bb0032 0xfdc3798c011049) (w 0x6441080551026 0x1ef40a4401980da 0x73461f8c148053 0x27609e83c680c3)))) (q (q (q (w 0x87c07f80150875 0x944288809c819f 0x121435840fb84a6 0x10542448036831f) (w 0x7b62258404839b 0x228a0fdcc3f1691 0x54427420b8416 0xe6423e42119076)) (q (w 0xc3e1cd847c84ab 0xdc1bec0dd090d 0xfbe06e839c8737 0x80c0f980750315) (w 0x27c0f94075889a 0x6c41fd409f8142 0x13740e482368363 0x109e268860a882b))) (q (q (w 0xb92235c0dd0e8d 0xe6429842e58926 0xb0c55e81f28913 0x11341bb838f07ba) (w 0x10fc28d81a90a32 0x2ae421643dd81fe 0x127e50984048917 0x3621e2c44d0789)) (q (w 0xec423e40d985ee 0x121a1d8c17d085a 0x12860be83b114ea 0x1a72251c13105b1) (w 0x61c223411d823a 0x228c10583810c3e 0xc2411f80e712e2 0x146c28f854d0722))))))) (q (q (q (q (q (q (w 0xff43c680bb0bca 0x5f428b800f03d2 0x111e45c88a88177 0x14842c284650415) (w 0xc245ed84550692 0x2b403d80490872 0x9ec141808f0fea 0x69405d82a9048e)) (q (w 0x16c43c6804b0292 0x10440f485b507fa 0x2c7c0be8517001e 0x20f411188c702e2) (w 0x12611c8245043e 0x111c0248b3f101d 0x1d74219872d1252 0x1d7c4b687551326))) (q (q (w 0x16f43ab86af12e6 0x22b2024c00f07fa 0x5c411a404b848a 0x16dc208835d00f7) (w 0x2ae423e40ad845a 0x94c0ab82968177 0x8c46a3808904ae 0x82e5da800e82e3)) (q (w 0x3c2fb849d0495 0x116410582e7162a 0x1dc425420b8962 0x5742a882d880ef) (w 0xf4098837114c2 0x2dc40378ba9017a 0x25b4103814b10a2 0x26419e83691192)))) (q (q (q (w 0x227444087550ebe 0x1e3443188a304e2 0x11642e2883d0fea 0xf6221820b140e) (w 0x8ec26880570b6d 0x120426b814b19aa 0x281c2e2875712e6 0x110c01e822d0416)) (q (w 0xcd41c08288807b 0x10cc4e788ad06f2 0x228c44e85c50eba 0x22044288311080e) (w 0x264c4c387f510c6 0xf202bc5c50eaa 0x11640b8403d976a 0x16c12b40bd807a))) (q (q (w 0x22410580bd045a 0xf6258803d1a8e 0x16e11884d10715 0x99a01ec4550079) (w 0x1f5c23a840f081a 0x13540a9866b0d92 0xadc1b740bd89ae 0x16c02387bc82e3)) (q (w 0xb7c0ed848718de 0x16e0be8b15096e 0xa2103c4b70761 0x84c637815f008e) (w 0x134402d87f9090e 0x5f410381db0492 0x1d84464829500ae 0xaf410585c50eaa))))) (q (q (q (q (w 0x2c5425b82df19b6 0x1202014c443007a 0x2202014c0290886 0xa2023c8510a26) (w 0x952014c455140e 0x16e58a84b702fa 0x11e3fa80471079 0xf0c2e287551192)) (q (w 0xf401482df0416 0x80c2a885188053 0x34c06881d70316 0xa8c6c281a70352) (w 0x1dc17882250542 0x1a3c39688c91306 0x17143ab875512e6 0x115404880430886))) (q (q (w 0xaf410585f70286 0xf458a83a305be 0xa6014853f074a 0x1202021cccb1095) (w 0x16e0be805b197a 0x22041a784bd14c5 0x17143aa899310c6 0xc7c09784a280ef)) (q (w 0x1fd403b8143863a 0xa544c3805b1146 0xaf410585c50ec2 0x6a601e8b150746) (w 0x98a02dc05b0079 0x163c03883530d6e 0x80c18b81310316 0x2e540fe82a683af)))) (q (q (q (w 0xb640a981ad01a2 0x75c191820d041e 0xfc10a86650d0a 0x220417a82f30406) (w 0x25cc03b885110c6 0x23e421987570d1e 0x17143b082950eba 0x145c4c388a30fea)) (q (w 0x110c0d4805b00ae 0xb7c15e820b0472 0x96c01e8b150746 0xa622a8a070052) (w 0xb9c2fb849d0435 0x2b201fcb15096e 0xfc014405b84fa 0x512014c459007a))) (q (q (w 0xf62de87551192 0xfa441e819f01b1 0xb3c2c785950aa2 0xf441388a3062a) (w 0x25cc4c1875d0866 0x312a01fc5bd0eae 0x209c080821d0176 0x7040be803f007a)) (q (w 0x2274250854703a6 0x110c25885e510c6 0x1284610403f8052 0x2ee02380ad8962) (w 0x16f43aa88c9007e 0x121a01fc0290886 0x5f41be40d182fa 0x12c46a380470203)))))) (q (q (q (q (q (w 0x110c2df87551192 0x29d4245403f807e 0x2ec01f404788fa 0x110c2df87551192) (w 0x87c5a1403f8052 0x110c413883d1102 0xfe007803f0052 0x3c66d80290079)) (q (w 0x115401f8bdb0886 0x290424e403d88b2 0x12c45d981df0a8e 0xfe22c803d0bee) (w 0x273c198890f0859 0x41457f85bd0eae 0x2ed401f88bd11c6 0x12c401e8bb30052))) (q (q (w 0x87c5a58be8807f 0xc641d284070032 0xa422c80bb87f6 0xfe01e803f0876) (w 0x16fc3ab890f077d 0x2ecc5da8a2104d2 0xf4221803f0962 0xfc05d843a807f)) (q (w 0xf4221802908b2 0x29d4606403d88aa 0x8cc01b81d30572 0x2ee045842c807f) (w 0x1fd201fc03f0776 0x2ea082c8a30286 0xa401f85db0806 0xfe520803d0962)))) (q (q (q (w 0x12641380491139 0x179417180290115 0xfc0228331085a 0x16ec3ab84b10092) (w 0x11c068403f8052 0x15c0be84b10052 0x4046a3403f807e 0x10b2022c4b1015a)) (q (w 0x238c1ce8a751a22 0x11e01f80290962 0xc4447e81590209 0x22043fa889500ee) (w 0x264c3ae88f91146 0x260c3b082950eaa 0x15e2dd875712e6 0x179415e8c210746))) (q (q (w 0x96c25882d1008e 0xfc0228299007a 0x74444a40478052 0x6f4091817110c6) (w 0xe8c0cc805680ef 0x7a403b82bd1842 0x96c14c8045008e 0x23e43ab8973007a)) (q (w 0xfc01485bb0eba 0x214415f8c4a808b 0x12c40148827048a 0x23fc4134047808a) (w 0x303202bc0450052 0x351c019805700de 0x11a019c03f0962 0x1140198a37068a))))) (q (q (q (q (w 0x9145a140338052 0xcc0be81e9007f 0x3c22c8029008a 0x27ca019c44308aa) (w 0x10b42588add1442 0xba2022c0330962 0x2b744f980fd0a82 0x2f6c25880290026)) (q (w 0x4c01f88808027 0xcc5ed80451572 0x122009c00f0052 0xcc01680130052) (w 0xbe2009c44308aa 0x18c0ef8bb30882 0xf400983b9176a 0xf6a009c0290962))) (q (q (w 0x1352014c46b01be 0x394261402d86e2 0xf612187528067 0x28aa01fc2f31599) (w 0x26044e7404581a6 0x34d415b8386808f 0x4c0234049856a 0x1de209847c80af)) (q (w 0x11ca02bc057001d 0x43c35f408b892a 0xda05dc4bf015b 0x24441cc8c2107de) (w 0x1652018c03101a3 0x1dca072c3eb05b2 0x148c62d40fd8802 0x13406f83870732)))) (q (q (q (w 0x133c01885790aee 0xdd42784031890a 0x1ac402883128203 0x392028c22f05be) (w 0x31404640e58dbe 0x52c062cb7104a2 0x290416f822f06d2 0x35a2082c00f0026)) (q (w 0x52c3ab8b71127a 0x21cc44083690b76 0x1ac4247800f0026 0x4645a74105820a) (w 0x88c08882eb042a 0xe0445681118672 0x24f42198993052a 0x1d543b0837902a2))) (q (q (w 0x16f41b487570eba 0x41c4408827139e 0x1e3444e88731146 0x4160098105001e) (w 0x416082844b00ad 0x57450d820d02a5 0xfac2a8802e8247 0xb2c33286df0246)) (q (w 0x10cc26a86c50672 0x1d743aa89730e5a 0x21442dd83690eae 0x1e3444e88731146) (w 0xdac0098239001e 0x12a017c10500ae 0x4c017800f020e 0xb2456b402f820a)))))))) (q (q (q (q (q (q (w 0x209c15f89cf06d2 0x112c017404b848a 0x14f4068402f80ae 0x3741e340d1831e) (w 0x63c0688d470a4a 0x67a068c2df090a 0x135a06ec2170d8a 0x2f3c14781058392)) (q (w 0xbdc0f7831d01de 0x105c07e80710412 0x145c2e784df0062 0x105c06841458532) (w 0x2de418d88270502 0x3c3c686210ea2 0x22542ab818f9326 0x24f44b9878d028a))) (q (q (w 0xc820a2c9931192 0xa3a05dc1190176 0x2d3c4db8b9f029e 0x1c40f881ef1526) (w 0x3f4407820f0176 0x137c267803102ea 0x3c3c685170b9e 0x335208cc54d0532)) (q (w 0x36a0a7c2df118e 0x1e3431081110e0e 0x264c3ab893d12e6 0x16ec3b082950eaa) (w 0x446007888110e6 0xf443ab8973163e 0x16ec3aa8993020e 0x6662ab800f1102)))) (q (q (q (w 0x80c0ac8b4f01c9 0x3f4407820f0176 0x66441380d1029e 0x20f408c88950aae) (w 0x1e341b583d1028a 0x1d5c49e8973020e 0x264c3ae89590866 0x16ec3b082950eaa)) (q (w 0xa64007888110e6 0x144040882681a3 0x39c24a88bd0c46 0xc4267801310e6) (w 0x39e1bc827480a3 0x24f4018841700a2 0x264c3ae84330eae 0x228c43985bb0eaa))) (q (q (w 0x63a08cc00f0026 0x41c08c88950372 0x1d543ae88f90eae 0x3c44088730b76) (w 0x15c01788a301a2 0x4a45e641198026 0x39c007810b0176 0x24f402b803100a2)) (q (w 0x264c3ae84330eae 0x16ec3b082950eaa 0x3c00988a310e6 0x209c21881108063) (w 0x41c492883d029e 0x843aa899311f2 0x1d74219875712e6 0x5ec00788810b76))))) (q (q (q (q (w 0x464018889506b2 0x41c017805701a2 0x22042dd875d0866 0x8600780131146) (w 0xd44532836301b9 0x336c41e8b4f044a 0xc6428800f0f1a 0xac414f82290c6d)) (q (w 0x2e419c834105d6 0x1bc3fa80db1202 0x52c128825704fe 0x2d3c1908b9f057a) (w 0x7bc0f3803f1526 0x1d54083878d05e6 0xa543ae8959127a 0x209c116820f0ec2))) (q (q (w 0x16ec3ab89750dfe 0x146007888110e6 0x20c39a810d0269 0x83c02880710ac2) (w 0x137c2678175101e 0x24f43c685170b9e 0x15343b082950eae 0x1d544c9810707a2)) (q (w 0x3c44088730b76 0x2a7423187f480a3 0x13541a080e50173 0x854101862b000a) (w 0x1d5c4b9878d06d6 0x1d7c4b6875d0866 0x1d544c9810707a2 0x3c44088730b76)))) (q (q (q (w 0x60c02888950aae 0x346165818a8177 0x3e419c80db8682 0x91431040e784fa) (w 0x2d3c1b180e7021b 0x41c3c680bb05ea 0xa543ab893d0eaa 0x220443985bb0ec2)) (q (w 0x39205dc851001e 0x9e10180dd004e 0xc8c07680f11201 0x44c05640e78586) (w 0x39c01382f50642 0x155c05d880f041e 0xf440188051112a 0x41c3c6805706d6))) (q (q (w 0x10cc3ab893d12e6 0x1d544c988c90eba 0x21cc2dd8761052a 0x3c00988a31102) (w 0xd4413a403190a2 0x336c41e8b4f044a 0x2e2028c851001e 0x83c10a862b000a)) (q (w 0x9d45a780e705e6 0x3e2002c00f06d6 0xd8c086827d01b6 0x203c0948895177a) (w 0x42c17a8b4f1736 0x1e3402b8051000a 0x10cc3ab893d020e 0x1d54464875d11f2)))))) (q (q (q (q (q (w 0x1d8414a875f12da 0x228c44088730b76 0xc4428800f0026 0x41c1bc802f0042) (w 0x4c45188810b76 0x153432c4005801e 0x15c22580048043 0xbe5a883b2800b)) (q (w 0x79a018cbdb0009 0x12545124051802e 0x2c7c0c540578802 0x12e0258850815b) (w 0xa7c24a818708ed 0x2e619c82eb047e 0xa1c1848355065d 0x1364212842101ea))) (q (q (w 0x1adc36284010172 0xc4503804a8177 0x160098873000a 0xc619d833301a1) (w 0x10841a683ab01a1 0x5c14680310402 0xf2c38940318802 0x284c26a8229092a)) (q (w 0x12e20088f5067e 0x2b2002c005001d 0x35c23b40ad8d8a 0x24d2068c6ab0846) (w 0x88c1758425047a 0x2c7c49e82790d5e 0x342056c973015a 0xa6a068c401127a)))) (q (q (q (w 0x8bc06240d787a6 0x5aa062c01305be 0x58420785e90042 0x89451888ad14f6) (w 0xe04062809105e2 0x1d8421988c9052a 0x52c3ab875d0eaa 0x21b441683690b76)) (q (w 0xe94009877f10d6 0x281c2fb81bf0472 0xc1c0714021800a 0x74c52583c7018b) (w 0xe9416f85e11476 0xda206dc21b0bee 0x10c107820d046e 0x1d8414a831f0646))) (q (q (w 0xaf4266812d0b7e 0x12446ac85e1076e 0x86c11c848f092a 0x281c2fb81bf01b6) (w 0x10e00283a50042 0x199436f83eb0245 0x19dc5fc83690596 0x10cc21080fd0672)) (q (w 0x1d743aa8007127a 0x9842df89c70eae 0x24411c80430802 0x281c2fb81bf01b6) (w 0x39e00283a50042 0x3940ae83c90b1d 0x34c14f8219041a 0x11dc19c80e901aa))))) (q (w 0x19dc219842101fa 0x1d74003893d0d56 0x9842df89c70eae 0x24407380430802) (w 0x281c2fb81bf01b6 0x1e00283a50042 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,224854557212676),(2,2081021),(3,1139539360800481401),(5,1769952589660782610),(6,1787965339641208836),(7,2080888),(8,255039224581425708654999519236),(9,2072789),(10,1148556459149582519),(12,17114234932),(13,116561655300165),(14,11275534473),(15,13423018121),(19,61151708623725171578425162954159915012),(20,1085496715363180634),(21,8744815148463740543149),(22,195718506160137),(23,6896234692501065990981065101246468),(24,37728802586758253845087706688759710757391511527428),(25,427889248835059742),(26,9445872475962764271764),(27,13691617436),(30,6368901945721863171656939536236548),(31,1441214007192543279),(32,896282852139376662),(34,1414180314733256735),(35,139652205445241),(36,571994796006742537070374502490),(37,33249408052508376382791684),(38,13825851550),(39,202317723713581),(40,10920972431330021548057),(41,23576857594774246886965252),(42,17114734779),(43,1531273906789720093),(44,544982289659494429),(45,1017930626056495273),(46,16107577515),(47,423388398590771222),(48,17114734775),(49,140204712616119),(51,959366238378991769),(53,140754468823221),(54,140203169054772),(56,4095654622004349616158),(58,2434082294056354751808310369042453),(59,120960709115994),(61,963871487609348248),(63,7822248249102035132568),(65,175925887369247),(66,693329840980653572514457526280),(67,959367338091905177),(69,4464521940138549551129),(72,1148557008905388090),(78,846779546430906522),(79,36270984673224759213146135),(81,59489240630730059022887711671664656388),(82,855784546662342809),(83,138552693817468),(84,107598862440618887127408691),(85,2804202370317785858069),(86,15385129539761479057412),(87,68725651447885),(88,1612428867082706982),(90,114861087508186732713115652),(91,1765473183786131486),(92,470965917551810995147875068118817579352068),(93,321048433906380497912857035063793865502991775481085956),(94,484619581513008380799995833984778473111556),(95,4169446102449175207977),(96,1396220891536728102),(97,8458787376444604343399796638449668),(98,9408699767935506538587),(99,1878069769727811588),(100,1044962122311262374),(101,60149858986494796431211147441253531652),(102,1044935731011985544),(103,77078319213354046896644147),(104,1032527225502692247679283970078),(107,4132570630350069678110),(108,215509514051639),(109,1148557005751230620),(110,881439000522756831870957355012),(111,102815008776282),(112,4464575986632948785207),(113,86871888846939),(114,7870486084240794602875788242157572),(117,71939646596776410226450632),(119,175926021586973),(121,631425591254474176301477593212),(125,64080005257621358587035800),(126,186923084324941),(127,12483231802),(128,93700532715274969096347703),(129,13909813414352698925109),(130,23891255341),(131,14363033683),(132,229256563671093),(142,1540278906819960863),(143,15975290243231277899801),(144,68725584339012),(146,140200283398255),(147,1148550411634417832),(148,1058472919515340958),(149,117110136447129),(153,1297054836638056472),(155,195730117034069),(156,88521290514584),(159,127008023158965),(161,792315780175081872368882360324),(163,1135007169977663547),(169,1315079681447624741),(170,140204712976571),(172,2877975834164675854366),(173,13909353997162793885743),(178,1396172513025081391),(179,1878117600899850290),(180,4237642504136405557876146087762578430339809284),(182,732949363068065809792615391240),(183,102266796179507),(184,1058472919918108842),(186,8781690634857973473449),(187,255039224581488759049782706180),(190,14295916634),(192,9408879910273146044591),(194,140204713009383),(195,1783477685348655150),(196,8389042217),(197,1747438439814627332),(198,8781708649255543210138),(200,1607811458002092040),(201,195730117132488),(202,170159960976382565622559508811757157294084),(203,1711436583045472316),(205,4464575984433589985302),(207,1769956437951479812),(208,1783467236833591300),(209,5503336484),(215,1823999633479925764),(216,7895769479477981831218),(217,1805985234970443780),(219,1148531167295135902),(220,1612350795918270511),(221,9298240005718479437935),(223,9445872508402115453085),(225,163831125254187),(229,1914088669464338473),(230,14832468058),(231,161082882801668),(234,9408879919618994905257),(236,220457316237342),(240,1630361895893164111),(241,1032473125813915479506268962820),(242,233653805047855),(243,1333126515751460872),(245,68725651120169),(246,14429388872),(249,4427569894748198256658),(250,13135396861812385611816),(251,224855362748446),(252,1135017065582338117),(253,140204712771767),(255,229256563482677),(257,213860246470686),(258,140203773485214),(264,9408974513349151113270),(266,217708537167902),(267,215509513912350),(268,213859440934916),(269,140204713017525),(277,14351828127814722674706),(283,2804139310576415580188),(285,131957033337000),(287,218257487446020),(289,27506124907062259125280772),(294,6652907672143294846633571762028569),(295,216058464190468),(298,1058466872805662810),(300,131957033582792),(302,36572699497683416791547923),(303,64641419521852573970057645351766310916),(305,108202661236107752769912862),(307,222655533957124),(309,28110846098317549125206020),(310,8560329705972787765399),(311,369328158753071124),(313,124836237972856040606588932),(314,7464768567526741854268912224682012),(315,129205166981284),(320,31133049908326391034822660),(322,14352963048115160891414),(323,2804202359321729925138),(325,218259165700100),(327,307032101584111000490510352388),(328,500954801041260622132185604226164587741212),(329,64382236690005368275009700),(330,3547457),(331,101717040758936),(335,27505866598602031528894468),(338,8855491114249071943764),(341,1441182120549802009),(342,1603328200145076242),(343,3800421132487614603289),(349,15436021862),(355,8389165115),(356,382843905034723349),(364,34155032438489284604035076),(366,68727597654101),(368,767553957406898157617884225540),(370,68725584338994),(373,382843904430669842),(374,138550546071676),(382,196819494158383),(383,138552223965364),(384,16912449572),(386,1770110369579368466),(388,32342123319906908749578244),(391,1058466872805679194),(392,1540281106178498585),(393,628944875251318074295981588650),(396,10201530392),(397,15237474523479162675251),(402,14647034588035769851908),(403,140204712976567),(404,1860088912900194386),(405,56826565858343750584852941956515512324),(406,17113669695),(411,140204713009339),(417,11953868503918762827842),(419,202317723656239),(429,130857723322555),(432,1144030861974020187),(433,175929981124653),(434,139650460000377),(435,7221330126217799704974524344926212),(436,991268),(441,77076917053675704140742808),(443,896301837850667813106811633668),(444,13909390029260159860815),(445,71334740848004541286244489),(447,563012082740985903),(448,202317723689007),(449,1144030861974249563),(450,563012079989522473),(452,8892371085556134215816),(454,27506087941517068296691743),(457,17114734827),(459,22972025790621703985135620),(461,8117513260516687315034),(462,129205234262170),(464,128656686538843),(466,2089050),(467,45083936612374),(470,233659576467559),(474,1531273906924200013),(476,140204713058487),(478,102266662002809),(482,896304860275969389310175838226),(486,1657521483037859919),(487,544986138285875268),(488,1540292101295194191),(491,4612109407376003186762),(494,492781044246897850263916228653181126934558),(496,1711563579859837011),(497,841827035144225535293424549892),(498,9445881522198909255734),(501,1513254010252525640),(502,837769598329626706),(504,8670924581131135418517),(505,9298212921440498843690),(507,12080578612),(508,14228062292),(509,14362280022),(514,13422755912),(521,14430134362),(522,107597202157079513656524828),(523,12617982821817884532767),(525,26297272802366881110859795),(526,13577938677308997992558),(531,130857454854313),(532,16912449656),(533,16107110512),(536,202317723713583),(537,3481969),(541,12214796342),(543,15704457322),(544,140204713009335),(550,983045),(552,68724980146226),(555,11275272232),(557,46734747705364),(559,141304291885296),(560,8855509139100659941542),(563,824250549083619368),(564,4868357730335917194840709566234718),(567,98964436090941),(568,1896133098920910898),(572,12765709898993914953754),(574,120960373571674),(575,17114734823),(577,17181958319),(579,120960373178458),(580,8707921672961913077850),(582,1612347497383583817),(591,900785902346477650),(599,508967237945057321),(630,108208158978402740492623910),(649,1396163717200535577),(668,13209003790334295916614),(673,138554573168874),(677,138554573168797),(704,66525956857909),(721,940945655644488522878473805828),(727,28991701042),(739,1612350795918204966),(746,14021056788617881100317),(755,1080966173539901552),(783,130857387475127),(784,66526292647986),(787,27716632626),(798,7859159751647963676825),(800,28454830130),(802,28253503538),(803,28723265586),(806,3252501),(812,202317723713577),(815,3514715),(819,175926021562405),(820,3252517),(831,3186987),(835,3547451),(836,3383643),(839,3416379),(848,3449143),(852,3383611),(853,3416411),(855,27985068082),(859,23891124265),(866,23891451981),(867,3252549),(869,1612347497383387183),(870,12617996332616565317657),(877,76171182144862937689981130),(885,3449173),(889,140204713058535),(891,3449175),(904,15772303541),(907,3449189),(913,3449191),(917,3383659),(918,3416427),(920,3481963),(935,12617996332615760011289),(941,130857655845051),(948,127558852665513),(949,1396149973305188390),(979,11806479219253901189161),(984,1148520721666203814),(988,124259244089522),(993,1396148323769171990),(994,109418781416517717155233836),(1110,8120844338),(1111,68724980097074),(1116,25502392373),(1120,66527366266918),(1123,2916517),(1124,3383607),(1132,1612350796187099174),(1144,11437373172956055093273),(1148,3481959),(1152,544986138285875220),(1160,130857655943355),(1161,127006345191574),(1167,186923084324869),(1168,1540287703517159503),(1170,13209409044479287640143),(1172,3416445),(1182,3416405),(1187,1040432131384615062),(1188,11584834533905645584426),(1194,15906611389),(1196,3481897),(1206,3514649),(1207,4464440851152175808532),(1209,3416421),(1211,107597386669564494705139740),(1217,2916357),(1219,5),(1220,14227791877),(1221,25502392379),(1225,3383639),(1227,828762948696719399),(1231,3481929),(1234,10330505466592283009044),(1235,563012083211010128),(1243,1441214007326769193),(1245,8389599324),(1247,8389361732),(1253,8389599285),(1255,991300),(1257,23891451977),(1261,8781690634857973596329),(1269,1414164371814653978),(1270,563000536661114953),(1276,131955422748872),(1277,23891189801),(1279,1387141674270367780),(1282,112162871140533),(1283,16980517045),(1284,12617996334815924117529),(1286,563000536795357257),(1287,68723436609562),(1292,1387141674538803236),(1293,202317723467817),(1309,16980353196),(1314,8523251547150365376681),(1315,563012083210747952),(1318,129205368488123),(1319,17114316911),(1320,140203505017022),(1321,24361189426),(1327,8389599292),(1328,66528037683280),(1330,1396176911071592495),(1332,963886874597425235),(1336,140203236450487),(1341,229254281846834),(1342,1657386792460804137),(1349,10920801280799883444249),(1350,1387155418031472669),(1357,99135717629538678218235929),(1380,117661368910023),(1394,1396146124410445846),(1399,1513254010252492869),(1401,5503483954),(1403,68725651423282),(1405,1441220603456757785),(1407,102266796671027),(1408,1342104577746755623),(1413,231453305266226),(1423,23891189805),(1425,1153061703145193624),(1441,66526561099826),(1444,17114833086),(1446,1531271707766530077),(1449,17114833134),(1450,544996034964021289),(1463,1531292598890307604),(1468,229253879095315),(1469,11584825526704914251795),(1474,140203705983159),(1483,140754603090107),(1488,12617982821817884336153),(1490,117658147291287),(1494,103373488145590321424834580),(1499,1148547113099509926),(1515,66526561083442),(1526,8670987630975558926500),(1527,208915598630989),(1528,1441185969645805593),(1529,76171182126819398229393511),(1531,382851053202612249),(1537,8389599277),(1548,66525956890677),(1553,7859263338287885222045),(1554,1071985919098699943),(1557,140203773452446),(1559,563012083210739753),(1560,1040435979809628329),(1563,140203705950367),(1575,1612347497383321641),(1597,140201558532283),(1610,1711499812279394416),(1613,1017916331734122660),(1621,824258248618221716),(1630,15503868085),(1642,846777347407683748),(1686,983013855466622432636825837576),(1690,113262516986039),(1691,9298122893429356421191),(1698,10805797016),(1708,1153060607593382069),(1717,1035930177266196582),(1718,227054654545973),(1719,103366643761306),(1724,23891517517),(1729,2449701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c1018b7b0431 0x54c11b829f0cca 0xe041d48391071e 0x135428c8659009e) (w 0x25cc347872d0866 0x29842dd87570eba 0x1dfc435886d06d2 0x32aa010c54d074a)) (q (w 0xda403787ef0296 0x1254114842307c6 0x225c06186af0046 0xe9449e891f0802) (w 0x8a419c81ce8087 0xda445684d502a6 0x100411c8659041a 0x10c2c783a5123e))) (q (q (w 0x1d544b9893d0866 0x842dd87570eba 0x1c5a9854d0472 0x4c0df80db0122) (w 0x1e0028a070bee 0x8626684631645 0x142fb806b000d 0x10e17b8366800f)) (q (w 0x165402189d3004d 0x100420b837905b2 0x1d74219875712e6 0x1d8414a87551326) (w 0x30e5bc82ea8087 0x392069c2730429 0x86410682c10106 0x20e26a833905d6)))) (q (q (q (w 0x21a43ff82a516a9 0x1ae2fb806a81ab 0x1a7c28984630631 0x101421d80ff0d5e) (w 0x5bc313871313a6 0x10042fb81bf01b6 0x140358a07074a 0x396003801307f2)) (q (w 0xfea073c19109ad 0x82072c00701ca 0x17dc0df8d5907ea 0x2d4c2a6804b080a) (w 0x10fc03180ff074a 0x4c22683f900d6 0x140728a07000e 0x94413f808c8043))) (q (q (w 0x28ec4aa81dd006a 0x86c03581bf0042 0x1400985f7140e 0xdda010c0e5045a) (w 0x116c389807d0e56 0x113c202831913a6 0x1134186810b0896 0xe9400983f90802)) (q (w 0x17a42a684831692 0x36c07f843f0042 0x1ac50385f7037e 0x127a01ac007000a) (w 0x4e4266844b091e 0x113c0fd830b07b2 0x17a403581bf006a 0x10042fb8a071692))))) (q (q (q (q (w 0x141d2801307f2 0x3ea003c0070042 0xf2010c22f052e 0x1d5c0ad83e70d1e) (w 0x21b42dd885314c2 0x17a4379844b0a9a 0x20b415f88ad020e 0xe94009877f10d6)) (q (w 0x1c57f80190bee 0x140c281550122 0xe9420083ec806b 0x1401a8155000e) (w 0xf62c0882c806b 0x189c025c2230559 0x25cc49e803d00ae 0x41c2e087570eaa))) (q (q (w 0x1400c83a50026 0x40c416403d800e 0x15c02586ae80d7 0x25cc49e806b0802) (w 0x31ec1ef85c10eae 0x1c00c83a50026 0x2d2417785f70bd2 0x1aa025c005007a)) (q (w 0x21a42de875d075a 0x15340258aff17ae 0xf45a485e905de 0x642fb83a50026) (w 0xd601a8007000a 0xf040f2824313d5 0x7ec434886d05de 0x1abc4c184011692)))) (q (q (q (w 0x1d5c3ae89730d1e 0xc9c1dc83a50026 0x110403180910442 0x140038019006a) (w 0xf4402940358b82 0x28641e2815114ca 0x1a44398808101fa 0x9bc34f86f50dce)) (q (w 0x1abc3138641071a 0x100422683fb0836 0x3fc21f843b043e 0x2fdc2278318807b) (w 0xf4025c44b080a 0x55417780ff057e 0xfe420080191692 0x1c00283a50026))) (q (q (w 0xb344ff403d806a 0xc2423d405382a2 0x80c08a809b0236 0x784029818b050a) (w 0x1cc40b2805701fa 0x1a7c37386910cbe 0x59c31386470c82 0x1004226803d0576)) (q (w 0x10ec10f801307f2 0xd421f80070032 0xab201ec005074a 0x1a441208a8d00f2) (w 0x3fc31382bf0e26 0x10ec10f803d066e 0xfe420080070032 0x141d28013006a)))))) (q (q (q (q (q (w 0x11402b8376807b 0x189c356872f0dce 0x884200844d08e2 0x1c025801880a7) (w 0xe9400983f90802 0x153421f8053000a 0x18c5a9844101fe 0x4c01a83f9007a)) (q (w 0x140038019074a 0x88c17580a8800b 0x24f402b8973115a 0x1e58f85bf0eae) (w 0x29a2009ca530a35 0x37c02640358802 0xf6209830f090e 0x1d5a025c0d51059))) (q (q (w 0x21c4029c5bf018e 0xb5c05640578efe 0x18e2df8a5f0eae 0x18a035c0051151) (w 0x18e413806b0f1a 0x33a03cc49b015d 0x34d2040c0050442 0x23652681bd02e2)) (q (w 0x16f43ab8973000d 0x18c00c83a50802 0x1c02b8816800f 0x2043134007800a) (w 0x101450683fa80af 0xe94249817514e2 0xfe2031c0050852 0x1421483a516de)))) (q (q (q (w 0x1c5c37584d70592 0xfdc4df85d10eda 0x10a41fc83a50926 0x1e003800f000a) (w 0x135c6bc81c904d5 0x125c4dd409181ee 0x209c4e588a88137 0x87c10840a9800a)) (q (w 0x1d5c3aa86af1ada 0x2be63d8a50815b 0x1400c89fb1019 0x2944060883a818f) (w 0x145db815f02f2 0x2b600280ac8183 0x2b4203844310fd 0x1aba067c005074a))) (q (q (w 0x21fc41d8407043e 0x133c1d2844502ea 0x252206ac0050aea 0x244442740db8442) (w 0x69452882ef01b6 0x1a3c00c8ac90a66 0x142ba84cf0eae 0x33c06080d50886)) (q (w 0x2a400c8007018e 0x1d5c4b987551192 0xc1c52840c18b7a 0xa0c1b940c78252) (w 0x302067c1790f62 0x30605480191396 0x62c184867f0f89 0x87c17086ae81ab))))) (q (q (q (q (w 0x1d5c0f188c104c6 0x1d54464875d11f2 0x4142e940db8b7a 0x144e5889281bf) (w 0x101c05685c481cb 0x141c983a510fe 0x2a400380190886 0x3a45cb83bc81d3)) (q (w 0x14a074c0a90bfa 0x17c2029c9731306 0x1417640ed840a 0xd5c21880da81e3) (w 0x293c10285390216 0x87c41d83030be2 0x306435780ad109e 0x10cc1d2887f080e))) (q (q (w 0x22844c1875d11f2 0x60c2de875712e6 0x3a40788443000a 0x304054801901ca) (w 0x16f43ab8053000e 0x1c20c80a90032 0x14e002884e8033 0x150a054c0051019)) (q (w 0x1443f40ad800a 0x36e00288608183 0x2282072c0051125 0x1443840e9800a) (w 0x3d600287f281e3 0x20ea07cc0050851 0x1444d40fb800a 0x436002845e8207)))) (q (q (q (w 0x1b6a088c0050f15 0x145f94113800a 0x466002841c822b 0xbfa08dc0050601) (w 0x1429c4123800a 0x4b600284ec8253 0x6ea09ac00503f1 0x1469b4139800a)) (q (w 0x53e002854a828b 0x3ca0aac00507c9 0x141f940f3800a 0x56002801482b7) (w 0x51a053c005014d 0x45c23a4005800a 0x51e00c800e822f 0x1a1c0a8804500e9))) (q (q (w 0xbf43b38197066a 0x2bcc13785af0346 0xfec203835300ae 0x1154202848d0886) (w 0x10fc04083a5000e 0x51c1c982bb08de 0x3e41fb81ff0e42 0x15407f40458032)) (q (w 0x640a3804500eb 0x62a022c14708fe 0x79c274408197de 0x546126801702c6) (w 0x7341cd841304a9 0xc4418c415d8826 0x110c003416187f6 0x1b4110845082c7))))))) (q (q (q (q (q (q (w 0xe941fd840701fe 0x6407c8163028e 0x88c2a680a282cb 0x1a7c39086450be2) (w 0x22e41bf81090eda 0x1b40b283030312 0x10ac07c846f089a 0xfec20382bb008a)) (q (w 0x51c1d2801902c6 0x146c36581aa8147 0x101c45741098a9e 0x3e41d2844307f6) (w 0x28c00c843b043e 0x1e003814700da 0x1b600c800f14e2 0x33c07f82210c89))) (q (q (w 0x5d456481130246 0x15c2678575176e 0xe9403683fb080e 0x6242338457001e) (w 0x1d9c3b6800709be 0x1141fb80f91172 0x2c2c1fd40078032 0x3e445c876d02c6)) (q (w 0x10ec10f800f074a 0x1e00c83f7000e 0x55c00340198472 0x15e1b2806a808b) (w 0x13843a7855901ad 0x2b9417d81770502 0x102c20488f10f86 0x1abc47c88c91326)))) (q (q (q (w 0x17043ab875d0eaa 0xba036c2250132 0xbd45f8402f86f2 0x33e6a284cc8147) (w 0x20a442180e1107d 0x110c030898b01af 0xe943ab892908aa 0x2ea070c5bd00ae)) (q (w 0xb7442040bb989e 0x17043ab89291316 0x384089c057074a 0xc440a840e19ad6) (w 0x5da091c3531242 0x8943b58265012a 0x11645eb80f0812b 0xe9403080fb044a))) (q (q (w 0x51e070805700a6 0x304079806d01f5 0x1b607a81110b16 0x2324207848d0129) (w 0x1d543578a7b11f2 0xbc42e087570eba 0x112c0aa80db044a 0x40c08883a500da)) (q (w 0x51c07a85fd0726 0x384072805700a6 0x2ec22a80f080db 0x25cc49e86ab11f2) (w 0x8a43ab875d0ebe 0x30420388ad0b8a 0x40c08883a50896 0x25607280a90726))))) (q (q (q (q (w 0x3040a2811f02a1 0x123401880f10886 0x25644cf88f90396 0x1d743aa8761127a) (w 0x25406d85c50eae 0x14c088858b074a 0x2a402b83930206 0x51c07a80e500da)) (q (w 0xb74436403181c2 0x135c06f816880db 0x644c18847079a 0x1c13e807a812b) (w 0x32544c5809480f7 0x25cc3ae88f90866 0x15c1d28499092e 0x1d5c49485d106d6))) (q (q (w 0x179a04ac0310b7a 0x4bc4d240bb8062 0x95c10187fb00de 0x52c15e818b19aa) (w 0x135c1a385d301be 0x211c3f0883f079a 0x262c003822d1306 0x23e421984590176)) (q (w 0x25cc3af896d0eba 0x24a42e88499092e 0x15c1d285bd0eae 0x110c06b40bb812a) (w 0x262c02b83a5108e 0x1d5c49480950176 0x135204ac1130b7a 0x16f43ab8973026a)))) (q (q (q (w 0x114c22480bb81e2 0xfc05c40d7812a 0x20c01182c300b2 0x101c1da86210452) (w 0x265a041c9931242 0x14096822d04fe 0xe94060840701ca 0x23c3ae88f9000e)) (q (w 0x118c06d819b0b8a 0xe9406b80c1080e 0x254072805300ae 0x112c22180ba800b) (w 0x442e340d7812a 0xc12008c3550502 0x9ec177836301de 0x139c04780b702be))) (q (q (w 0x83c00884390252 0x23e43ab89730222 0xa543aa89930eba 0x39411685c50ec2) (w 0x20c0784011800e 0x1aac219829508aa 0x1d543b08973127a 0xdac2e287570eba)) (q (w 0x3a407280530222 0x30402b83a50062 0x98a041c09501ae 0x248407d80e50022) (w 0x25c04c88f91326 0x66c3ae87550126 0x101c01880e90b8a 0x3d40608057074a)))))) (q (q (q (q (q (w 0x20c0a280db000a 0x1606b809501ca 0x29144a384d104d9 0x1c116827d0a06) (w 0xc622a81128023 0x1a02dc05b000d 0x25bc3f04083827e 0x87403280690c7a)) (q (w 0xcd4145823f115a 0xb4c26a814b0342 0x126441f87fb09ae 0xd941d289bb092e) (w 0x174c15e89731306 0xc42de87571252 0x1d5c494898b000e 0x300c11b40318b7a))) (q (q (w 0x125c52f80f709ae 0x25cc1b283a51376 0x1d5c08980310306 0x49a018c0190b7a) (w 0x273a032c00703aa 0xbcc0fb86e515de 0x1352049c3c905ea 0x24c07789770752)) (q (w 0x4641078a1b0792 0x10cc14a806501d2 0x1d5c3ae876112e6 0xdac0ea80a90b7a) (w 0xf442af4065800e 0x24e14e851b03e2 0x6841618131063d 0x1cd407a80930cce)))) (q (q (q (w 0x52c127823f010e 0xcf419a80f10452 0x13544e98b4309ae 0x137c2c583930206) (w 0x101c4c9872d0222 0x1d8414a8a710182 0x1d541d2875712e6 0x1c03280db0b7a)) (q (w 0x8540168d2c8127 0x2a4179820f1436 0x137c177811d1862 0x1d744ac843304b6) (w 0x3a41bc87551326 0x3041d284070126 0x16f43ab897314e2 0x256003806501b6))) (q (q (w 0x10e41a484d109ed 0x251c185808f1856 0xe9420381791862 0x2a2c099408f800e) (w 0x5b201cc03903de 0x198c33a8039005a 0xc841f481b3035e 0x83c50d82c30582)) (q (w 0x23c0548119136e 0x30404980e9012a 0x25644c9829514e2 0x1d543b089730866) (w 0x36c2de87570eba 0x44426f825b00ca 0x100422180f0805b 0x16f406087570d5e))))) (q (q (q (q (w 0x3ec11283a51686 0x14c0028057005a 0x1fc00340058062 0xc64c18090805b) (w 0x134c50285370911 0x1c01481bd073a 0xda406f82368073 0x3dc4b9803100f2)) (q (w 0x16ec3ab89290ba2 0x14e0c1801914be 0x72441583971159 0xf8426b833f0672) (w 0x126c52f80f7082a 0x30a02bc0310032 0x1964b984d50d6e 0x1d5c4b984590325))) (q (q (w 0x1203cc4630b7a 0x1e603c807f80aa 0x1a047c27f000d 0xb6c003409184fa) (w 0x25611780068127 0x1a04bc253000d 0x640a940c384ae 0x36e116800681af)) (q (w 0x1a044c089000d 0x6411540e18e22 0x44e00c828e81e7 0x1a08ecc31000d) (w 0xa4c00341279846 0x2960528006825b 0x21209fc019046d 0x8c400340858032)))) (q (q (q (w 0x21e0438006828f 0x1a066c0cd000d 0x4ac003406780ce 0x5460ea80068257) (w 0x1a0a9ccbd000d 0x6405e409d813a 0x6600c8414817b 0x1b2003c021000d)) (q (w 0x11641c1402180f2 0xc0c05280ec80db 0x118c02340a5802a 0xd6a023c459074a) (w 0x29403640ed8aea 0x2192036c047000a 0x556023844f05ba 0xb4c4b981f51159))) (q (q (w 0x170c3ab89290ba6 0x43c25f843682af 0xf2406c83210266 0x55c32c820f1436) (w 0x10cc22780350166 0xa543aa89930eba 0x684334819f0ec2 0x174c16981b30cc6)) (q (w 0x26c2e187571252 0x26ec24c89890042 0x55416e806d105a 0x19a010c04708b2) (w 0x1aa01ac005012a 0x1b60108005014a 0x105c059c2810635 0x189c113812b01e2)))))))) (q (q (q (q (q (q (q (w 0x3ec07481110372 0x1d544c9875d11f2 0x101c03c806d0b7a 0x43e02380210182) (w 0x19ac06c866701ad 0x2de419c8267049e 0x25cc1e684d709aa 0x112422980a681b3)) (q (w 0xe0406940a78042 0x3a4088810309aa 0x4d402c804281a7 0x105c1bc80d3018e) (w 0x1ac01a80f1076a 0x304087840701ca 0x4440028047014e 0x24f44b980fb01d2))) (q (q (w 0x264c3ae84330eae 0x8403685bd0eaa 0x3bc089403580f2 0x4440028299136e) (w 0x8403c80e9041e 0xbbc35b84d50752 0x1534010806b0be2 0x1d742198a1b0232)) (q (w 0xa5401a80a901d2 0x16f43ab89730ec2 0x12010c02100f2 0x57c05840358072) (w 0x1404887b10606 0x37c6bc813e8073 0x174c07b897309ae 0x1d5c0c180439252)))) (q (q (q (w 0x135a023c9bb0b7a 0x1d5a02cc0df027e 0x10e2de89bb0086 0x1b624c849700b1) (w 0x26ec3ab89731252 0x1b42e840798b7a 0x29e0be80e080db 0x1fd4440812310c5)) (q (w 0x256422a8021101e 0x264c3ae88f9133e 0x162c2de8755112a 0x29e2218047014e) (w 0x57404981b51add 0x29c1c180050052 0xa1c4b984d68053 0xce403e80730eae))) (q (q (w 0xf3c48085c50682 0x203c3fa88810926 0xd4010804710e6 0x1da014c0a70052) (w 0x123c189803d0056 0x24c0da89bb09a6 0xae002809502ba 0x260c49484190169)) (q (w 0xd62dd875712e6 0x1adc54d802f1435 0x175440788951146 0x260c01a887307fe) (w 0x24f44948433133e 0x16ec3ab875d12e6 0x1fd4023802b1102 0x67a015c0210052))))) (q (q (q (q (w 0x196404d80b715f6 0x2254451820f0d6e 0x110c4408311101e 0x10cc4c982951306) (w 0x1d743aa876112e6 0x1fd402385bd0eae 0xe0c01580210052 0x4dc01840298056)) (q (w 0x25cc4dd8a5f0896 0x85a015c5c10eae 0x107c492819f175a 0x41c440849b189e) (w 0x22543fa89cf113a 0x260c0158873101e 0x25cc47c899312da 0x1d743aa875f01ee))) (q (q (w 0x26ec52f82d30eae 0x11c01080350b82 0x25bc1a1402f8052 0x354456800100d2) (w 0x1fd444e8c4f0516 0x1b1c037880f112a 0x23e40d080c309aa 0x52c00489730e5a)) (q (w 0x125c24c82bd05a6 0x297c1b487570eba 0xa6420c85c11376 0x11c0108005012a) (w 0xbc1c1802f0052 0x26463812c8003 0x382014c07f0001 0xc0c526402f8822)))) (q (q (q (w 0x231c01ec095025a 0x25cc49485d3057a 0x402385bb0eae 0x4bc042406f800a) (w 0x168c1b882170c9a 0x286c0f2819f0342 0x1ffc16983cd09aa 0x124c43687e510d2)) (q (w 0x26ec2e984970932 0x10cc47c896d1306 0x1d743af89731252 0x8403785bd0eae) (w 0xa400083a5008e 0x25cc004804a80df 0x26ec15e87570926 0x1bc00a8a5f0b7a))) (q (q (w 0x11c00280950052 0xd2000c001074a 0x972004c18300f2 0xcd445682870156) (w 0x220426a840709ae 0xb4c40787f510c6 0xd424b84550886 0x25cc49485d301ee)) (q (w 0x242de89bb0eae 0x1a402040098042 0x22b419880f30712 0x220426a810700ca) (w 0xb4c0c5801d101e 0x3dc002829900a6 0x174452f80310936 0x1d5c4b989831252)))))) (q (q (q (q (q (w 0x8400080090b76 0x1d5c4b981930056 0x17441b080090b76 0x242dd87571252) (w 0x25cc0088192803b 0x400485bb0eae 0x260c22580568023 0x24a42e885d312e6)) (q (w 0x17441b085bb0eae 0x16ec3ab89290022 0x1ea008c1830012 0x5cc5f640298042) (w 0xae2678095008a 0x2eb41bc82d30521 0x1fd444088a3107a 0x126c1f08019083e))) (q (q (w 0x1d7421989730062 0x1d7c4b689931192 0x4401487550306 0x742e985d101ee) (w 0x842dd87571252 0x24a44b9818300da 0x232008c5bb0eae 0x140008a5f057a)) (q (w 0xaf41f880968033 0x25400c829714be 0x440108009000a 0xa608680ce8033) (w 0x112c03b89f9090e 0xc624780210826 0xa41d783d5073d 0x123c010848708fa)))) (q (q (q (w 0x10604a8048806b 0xa469a83d908c1 0x5fc0208ba51226 0x123c01080350b62) (w 0x140038031000a 0x742e982bd0022 0x1d5c49480190ba2 0x8400080090b76)) (q (w 0x1d5c49485d106c2 0x1fc003c0090b76 0x1d6c062818c8013 0x133c0768575029e) (w 0x3141594011874a 0x25c09e809d0112 0x10c0c18297025a 0x8404a8a5f057a))) (q (q (w 0x240088015074a 0x6600280070002 0x168a00ec02b0009 0x19641e4856100a2) (w 0x1cd400e87ff1436 0x24a42198959033e 0x297c16a82d30136 0x1f9443687570eba)) (q (w 0x145c16e85bb0efe 0x6400383a509be 0x600480210002 0x10c10782ab04bd) (w 0x21ac41682d30102 0x125c4c187e510da 0x24a421982950926 0x1d844dd80f712e6))))) (q (q (q (q (w 0x16f452f87570eba 0x640048001002a 0x840028007074a 0x154003c06b0003) (w 0x89c0594009800a 0xc4407d88ad0372 0xbc0608039080e 0x264c3ae88f90222)) (q (w 0x8407a85bd0eaa 0x1ac1d280e501d2 0x35a00cc0010012 0x146c26b8b011b06) (w 0x40c09c804f11b2 0x1414c81830032 0x10cc3ab872d12e6 0x3a42de875d11f2))) (q (q (w 0x66000800901ca 0x23e409484550289 0x407285bd0eba 0x341aa831a803b) (w 0x155c092821501f6 0xc4449088ad003a 0x1401780c1080e 0x16f43aa89930222)) (q (w 0x394074802101ea 0x4004806b074a 0x7400a8114803b 0x14072806b0032) (w 0x10e200cc0090002 0x2644568187064a 0x20c06084071412 0x5426a838101f6)))) (q (q (q (w 0x1c1d280110206 0x25cc21989930032 0x16f43ab875d0eaa 0x444002800901d2) (w 0x66000802101ea 0xc8a00ec0010176 0xf8a014c131169a 0x50c5bc811301ee)) (q (w 0x2e1417780fb06c6 0x42c01d82050be2 0x100400281110532 0x8407a893d01fa) (w 0x1254068402b874a 0x76401980dd0cba 0xdac013403192e6 0xa64018801d0046))) (q (q (w 0x25cc1d28111000a 0x79421787570866 0x6407885bb0eba 0x4003800901d2) (w 0x1d7447c8433079a 0x1d8414a80e50056 0x2407485bb0eae 0x400c80f1000e)) (q (w 0x8e200808a803b 0x274c13a8557004d 0x7401580c11242 0x10cc49e89730222) (w 0xa543aa89930eba 0x3941d280230ec2 0x3d407885bb0eae 0x1c00480e90042))))))) (q (q (q (q (q (q (w 0x36200ec0010032 0x40c00a80fb14fa 0x44400280e5003a 0x1d5c00480e9000e) (w 0xa543ae88f90866 0x6407885bb0ec2 0x414089401d8002 0xa6452882ef0286)) (q (w 0x1401080f50222 0x3f400e802312e6 0xa541d28757127a 0x8407a85bb0ec2) (w 0x3c4003800901d2 0x2ba013c0010032 0x1c00280270782 0x15441f5401d803a))) (q (q (w 0x1b8c0e3858f0b2a 0x3ec13982270196 0x46c26a89d3115a 0x8c00e8103002a) (w 0x100408880050532 0x25cc3aa800901d2 0x3f43ae84330e5a 0x3d42dd8757127a)) (q (w 0x400c80f10042 0x3e4000c007074a 0x3a003c2c7000b 0x18419440098002) (w 0xfe42e984010ece 0x3fc16283a50886 0x400485fd172e 0x1840044019800a)))) (q (q (q (w 0x2641d38074803b 0xfec20384590632 0x7421d83a50032 0x114200cc0010012) (w 0x14010c0ff02de 0xe9400740238002 0x15401040278002 0x9c200801d0012)) (q (w 0x14000801907f2 0x64000842a8033 0x114c222802c803b 0x1ea010c09101b6) (w 0xfe2010c02108c6 0x52c1d480870172 0x1a2426b86b71436 0xdfc11487170866))) (q (q (w 0x11443b6876f0ece 0x3fc4c582c5000e 0x8422b82bb014a 0xe9422583fb080e) (w 0x744c38001001e 0xaf4526402b800a 0x372016c0050ba6 0xa540148ba1124a)) (q (w 0x1bac37b872303ca 0x1db43b787710e2e 0xfe424985d103d6 0x101c015831908aa) (w 0x115c107844b07f6 0x3c1d282bb0042 0x40028987003a 0x19c00f80cc8043))))) (q (q (q (q (w 0x64010825901b6 0xfe400d8120803f 0x110c00dc001000a 0x400783a50042) (w 0x8a408f81f28053 0x1dc41bf83350aaa 0xb140038c2f08a2 0x415d84071316)) (q (w 0x582015c005003a 0x1db42aa81590dee 0xdfc2e98a47070a 0xac07f803d057a) (w 0xc6400b80e70296 0xfec05f843f08b2 0x7c22b820f0052 0xe9401084050036))) (q (q (w 0x412d82bb001e 0x90a00bc005003a 0xdfc3918433079a 0x283c228876d0ede) (w 0x3fc0b7898b058a 0xe9400b843b0576 0x1400e8987001e 0x38c0c6401f8002)) (q (w 0x1d6c1ad8307029e 0x8600c85b1074a 0x31ec39089290059 0x842a6857b09c6) (w 0x384022827702be 0x400f82bb001e 0x101415783188043 0x8422b845508b2)))) (q (q (q (w 0x5c21d802f07f6 0x11a2010c0010576 0xc6422a8405032a 0x115c22183fb00ce) (w 0x8421f854f095e 0xe9400b843b0576 0x1400f8095001e 0x640008987003a)) (q (w 0x100408b84788043 0x422014c0050926 0xa41ca854f009e 0x1a1436e83cd03e6) (w 0x10cc39881e50d12 0x1d9c13380030e46 0xce41a0876d0ede 0xb944df85d1044e))) (q (q (w 0xa6401083f90926 0xaec00783a5003e 0x1400e80170876 0x137c001c9870002) (w 0x5e4f68404801f 0x144c1fd81470f71 0xc644c5876d0d42 0x133c02d843b0256)) (q (w 0x7e00280010006 0x18c21d85030201 0x40048575099e 0x1db435080170006) (w 0xfe420084930ba2 0x241d280ff003e 0x2400880050002 0x187a008c0190006)))))) (q (q (q (q (q (w 0x23c0c0804d06be 0xc2ba8c3701b6 0x28c01f8070802f 0xf2421d80170632) (w 0x10cc14a8a1b0f4e 0xb14617876f0ee2 0x4422b85171316 0x7400780ff0012)) (q (w 0x309200bc0050002 0x1e9c21d8a7101d6 0x13c44c58771052a 0x133c07f80170476) (w 0x242ba801108ae 0x7400280010006 0x294400440178032 0x53c071401f8006))) (q (q (w 0x133c0a0852f1ade 0xaf41838575074a 0x7c1778017070a 0x64004801108ae) (w 0x1400e80030002 0x3241af823a8043 0x7c63d8021176e 0x442678009002e)) (q (w 0x10fa008c0030032 0x4b200bc0110002 0xd7c4ed84f70276 0x1344101810b036e) (w 0xb4c04a80150102 0x174c07f8499057a 0x15442a6898b0ba2 0x5c00480030aa6)))) (q (q (q (w 0x444c38005004e 0x67a00fc01d0002 0x286c10b8afb0752 0x115c08f86b7041e) (w 0x8c04381510632 0x101c2a9855101fe 0xa543b7843307f6 0x135c0a584d50ee2)) (q (w 0x111400f876d0e2e 0x5c00e8005130e 0x240018001004e 0x35e425f83d68043) (w 0xc2400580cb042e 0x135420385530aa2 0x5c4c38005004e 0x50c18c400b803a))) (q (q (w 0x261c01282d508ba 0x960028001003a 0x53422b8503084d 0xcb411380250016) (w 0x8414c80150876 0x1914398829509ae 0x1db43b787710e2e 0x11141fd8407003e)) (q (w 0x400185510a9a 0x9c00b80110012 0x20c001400b803a 0xcd4006805e803f) (w 0x9c1fd840509aa 0x32010c001130e 0x264c313843d0696 0x12fc05080210e26))))) (q (q (q (q (w 0x62c0d0843b0406 0x126424b82d3002a 0x262c2e885d301fe 0x101c20285530aa2) (w 0x261c005801f07f6 0x440048001004e 0x8600e8017000a 0x8a4043816103e5)) (q (w 0x154c2a880ff0046 0x401383fb080e 0x10da012c01d002e 0x10ec006809f030e) (w 0x52c19a8025002a 0x1bdc32284d709aa 0x101c010876d0e2e 0x2c202801f07f6))) (q (q (w 0x401385530aa2 0x5c0088009130e 0x274c0f6400b803a 0x124c2e8876d0e2e) (w 0x14000800b07f2 0x53422b401f804e 0x5bc11481510172 0x261c013800101fe)) (q (w 0xa2010c0090006 0x27c10a81870656 0x5421d8273044e 0xb9400f83fb0042) (w 0x1bdc20085530aa2 0x274c20287670d12 0x1db438b84d70d8a 0x124c4df83390ba2)))) (q (q (q (w 0x261c007800b07f2 0x440048001004e 0x2e00b801d000a 0xc22580830035) (w 0x544011400f804e 0x2c07f8c2f08ae 0xc00783fb080e 0x7400280010012)) (q (w 0x32c26a401f804e 0x291c38b872d05a6 0x196410787410e7e 0x10ec11382990016) (w 0x261c24b8499002a 0x9c002801d002e 0x8600480110002 0xaf41bd8127006d))) (q (q (w 0x69402e815b033a 0x5242798c9b0742 0x140c0b980450ed2 0x13440a9802108ae) (w 0x25400580ad091e 0x640088001003e 0x61a00cc003004e 0xe0405e80d70cd2)) (q (w 0x1a2426b8659009e 0x1dbc3b387170866 0x2c00c85d10eda 0x3c20c836b07f6) (w 0x5c00e8987004e 0x4fa00cc001000a 0x126424b80258cb2 0x2bdc0d181c50e82))))))))) (q (q (q (q (w 0x2c00c80130c8a 0x7400783fb080e 0x40138005002e 0x10ec13986808033) (w 0x7c14c80150386 0x10cc398858f0a36 0x17444df876f0ece 0x2c00c83f90926)) (q (w 0x261c00783fb080e 0x7400880090002 0x660138005002e 0x1aa408f82ef07b9) (w 0xcd408e81a70e62 0x56c3b787670ee2 0x262c003831908ae 0x2c22c8c2f058a))) (q (q (w 0x6c007840507f6 0x9c00880ff0032 0x1400180170002 0xfec2038023003a) (w 0xe0008027001e 0x264c28c846d0d99 0x5c01384070e56 0x1c4c3b38058800f)) (q (w 0x115c0338319000e 0x3c1fd800b0042 0x10ec04a80190036 0x125c24c8003002a) (w 0x440138001000a 0x1d0401240078012 0x4c32281a3038a 0x2c24c8497000e)))) (q (q (w 0x7400783fb080e 0x40138005002e 0x341c08186800f 0xcd437b8433086a) (w 0x6c43b6876f06da 0x1c2e889a7137e 0x101400180150876 0x3c1fd84070032)) (q (w 0x5c00e80270016 0x440008005130e 0x12 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h81 h108 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := negOk (f:=f) (i:=49) (fun eq => h49 ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4038,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1155 71),(R u57 Z2070 57),(R u112 Z3302 112)⟩,⟨⟨Z440,(R Z4131 u63 63),Z440,Z440⟩,Z1405,Z2311,Z3521⟩,⟨(R u70 Z670 70),Z1572,Z2682,Z3735⟩,⟨Z942,(R u108 Z1834 108),Z2850,Z3919⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4059,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨⟨Z493,Z4163,Z493,Z493⟩,(R Z1450 u61 61),(R Z2353 u48 48),Z3575⟩,⟨(R u71 Z714 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2726 u49 49) u61 61),Z3786⟩,⟨Z1002,(R (R Z1904 u69 69) u97 97),Z2897,Z3973⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4079,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1292 u28 28) u58 58),(R (R Z2222 u111 111) u123 123),Z3388⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1483 32),(R (R Z2406 u48 48) u63 63),Z3620⟩,⟨(R u81 (R u65 Z830 65) 81),(R u50 Z1710 50),Z2794,Z3828⟩,⟨Z1057,Z1958,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3996⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1339,(R u112 (R u108 Z2266 108) 112),Z3470⟩,⟨(R (R Z627 u69 69) u73 73),Z1516,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3690⟩,⟨Z903,Z1789,(R Z2832 u63 63),Z3864⟩,⟨Z1105,(R Z2005 u111 111),(R (R Z3207 u122 122) u125 125),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4044,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u32 Z1172 32),(R u57 Z2078 57),Z3317⟩,⟨⟨Z466,Z4138,Z466,Z466⟩,Z1415,(R (R Z2326 u111 111) u125 125),Z3539⟩,⟨(R u70 Z679 70),Z1578,Z2692,Z3750⟩,⟨Z957,Z1848,Z2858,Z3933⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4063,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1235 57),Z2150,Z3352⟩,⟨⟨Z519,(R Z4167 u63 63),Z519,Z519⟩,Z1456,(R u112 Z2359 112),Z3589⟩,⟨(R u71 Z729 71),(R u1 Z1649 1),Z2738,Z3792⟩,⟨Z1019,(R u6 Z1918 6),Z2910,Z3982⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4085,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1301,(R u108 Z2253 108),Z3410⟩,⟨Z574,Z1488,(R u112 (R u108 Z2474 108) 112),Z3639⟩,⟨(R u81 Z840 81),Z1746,(R Z2804 u114 114),Z3835⟩,⟨(R u6 Z1074 6),(R u7 Z1968 7),(R u108 Z3097 108),Z4005⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4117,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R Z1347 u28 28) u59 59),(R u108 Z2273 108),Z3491⟩,⟨(R u6 Z638 6),(R Z1528 u96 96),(R (R Z2619 u52 52) u59 59),Z3708⟩,⟨(R Z919 u17 17),(R (R Z1798 u67 67) u97 97),Z2836,Z3874⟩,⟨(R u7 Z1122 7),Z2023,(R (R (R Z3258 u111 111) u123 123) u125 125),Z4023⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1186,(R u121 Z2093 121),Z3321⟩,⟨⟨Z477,Z4155,Z477,Z477⟩,(R Z1422 u96 96),Z2334,Z3563⟩,⟨(R u7 Z694 7),(R Z1583 u96 96),(R Z2696 u114 114),Z3763⟩,⟨(R (R Z977 u28 28) u52 52),Z1869,(R (R Z2883 u54 54) u64 64),Z3951⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4068,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 (R u81 Z1251 81) 121),Z2185,Z3375⟩,⟨(R (R Z526 u67 67) u73 73),Z1468,(R u112 Z2367 112),Z3602⟩,⟨(R u32 Z751 32),Z1693,(R Z2751 u125 125),Z3806⟩,⟨(R u81 Z1035 81),(R u70 Z1938 70),(R u121 Z2942 121),Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4089 u63 63),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1317 u122 122),(R u108 Z2257 108),Z3427⟩,⟨Z590,(R u32 Z1494 32),(R u121 (R u81 Z2529 81) 121),Z3653⟩,⟨(R u50 Z863 50),Z1752,Z2809,Z3841⟩,⟨(R u70 Z1091 70),(R u7 Z1977 7),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z4009⟩⟩,⟨⟨⟨Z424,Z4121,Z424,Z424⟩,Z1365,Z2285,Z3500⟩,⟨(R u6 Z648 6),(R u32 Z1535 32),(R Z2642 u123 123),Z3715⟩,⟨(R u81 Z926 81),Z1812,Z2840,Z3879⟩,⟨(R u7 Z1130 7),(R u112 Z2042 112),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4029⟩⟩⟩,⟨⟨⟨⟨Z164,Z4053,Z164,Z164⟩,(R Z1213 u96 96),Z2117,Z3327⟩,⟨⟨Z484,Z4159,Z484,Z484⟩,Z1428,Z2339,Z3569⟩,⟨(R u7 Z703 7),(R u32 Z1601 32),(R (R (R Z2721 u49 49) u54 54) u61 61),Z3780⟩,⟨Z992,Z1886,Z2887,Z3961⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4074,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1269,(R (R Z2194 u44 44) u59 59),Z3382⟩,⟨Z532,(R Z1479 u125 125),Z2374,Z3614⟩,⟨(R Z786 u96 96),(R u50 Z1701 50),Z2783,Z3824⟩,⟨(R u81 Z1043 81),(R u70 Z1949 70),Z3052,Z3992⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4107,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1321 u122 122),(R u112 (R u108 Z2262 108) 112),Z3437⟩,⟨(R Z602 u5 5),Z1506,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3665⟩,⟨(R u81 Z876 81),Z1768,Z2818,Z3860⟩,⟨(R u70 Z1099 70),(R u71 Z1994 71),(R (R (R Z3184 u54 54) u58 58) u64 64),(R Z4013 u63 63)⟩⟩,⟨⟨⟨Z431,Z4127,Z431,Z431⟩,(R Z1373 u123 123),(R Z2301 u61 61),Z3509⟩,⟨(R u70 Z661 70),(R u32 Z1540 32),Z2678,Z3721⟩,⟨Z933,(R (R Z1825 u44 44) u52 52),Z2845,Z3909⟩,⟨(R u71 Z1146 71),(R u112 Z2054 112),Z3295,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4039,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u71 Z1156 71),(R u57 Z2072 57),(R u112 Z3304 112)⟩,⟨⟨Z442,Z4134,Z442,Z442⟩,Z1409,Z2320,Z3522⟩,⟨(R u70 Z673 70),Z1573,Z2683,Z3739⟩,⟨Z951,(R u108 Z1839 108),Z2855,Z3921⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4060,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1226 57),(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨⟨Z496,(R Z4164 u63 63),Z496,Z496⟩,(R Z1451 u61 61),(R u112 Z2356 112),Z3577⟩,⟨(R u71 Z720 71),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2729,Z3787⟩,⟨Z1003,Z1905,Z2906,Z3975⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4080,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1293 u28 28) u58 58),(R u112 (R u108 Z2250 108) 112),Z3390⟩,⟨(R u108 Z566 108),(R u32 Z1484 32),(R (R Z2407 u48 48) u63 63),Z3629⟩,⟨(R u81 (R u65 Z832 65) 81),Z1715,(R Z2800 u114 114),Z3829⟩,⟨(R u6 Z1060 6),(R u7 Z1962 7),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3998⟩⟩,⟨⟨⟨(R u1 Z373 1),(R Z4112 u63 63),(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1344 u28 28) u59 59),(R u112 (R u108 Z2267 108) 112),Z3472⟩,⟨(R (R Z628 u69 69) u73 73),Z1517,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3691⟩,⟨Z905,(R (R Z1794 u67 67) u97 97),Z2833,Z3866⟩,⟨(R u7 Z1113 7),Z2011,(R Z3208 u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4045,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1174 32),(R u57 Z2080 57),Z3318⟩,⟨⟨(R (R Z468 u66 66) u73 73),(R Z4139 u63 63),(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1416,(R Z2327 u125 125),Z3547⟩,⟨Z686,Z1579,Z2693,Z3754⟩,⟨Z963,Z1852,Z2859,Z3935⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4065,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1237 u17 17),(R u108 Z2156 108),Z3353⟩,⟨(R (R Z521 u67 67) u73 73),Z1457,Z2361,Z3591⟩,⟨(R Z735 u111 111),(R u1 Z1653 1),Z2742,Z3801⟩,⟨(R (R Z1025 u5 5) u17 17),(R u6 Z1920 6),Z2911,Z3983⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4086,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,(R u112 (R u108 Z2254 108) 112),Z3412⟩,⟨Z580,Z1490,(R u112 (R u108 Z2479 108) 112),Z3642⟩,⟨Z845,Z1748,(R Z2805 u114 114),Z3837⟩,⟨(R Z1079 u54 54),(R u7 Z1971 7),(R u108 Z3098 108),Z4006⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4118,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1348 u59 59),Z2276,Z3495⟩,⟨(R u6 Z642 6),(R Z1531 u96 96),(R (R Z2620 u49 49) u59 59),Z3710⟩,⟨(R Z921 u17 17),Z1799,Z2837,Z3875⟩,⟨(R u7 Z1126 7),(R Z2033 u48 48),(R (R Z3259 u123 123) u125 125),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1196,(R u121 Z2096 121),Z3323⟩,⟨⟨Z478,Z4156,Z478,Z478⟩,(R Z1423 u96 96),Z2335,Z3564⟩,⟨(R u7 Z695 7),(R Z1585 u96 96),(R Z2697 u114 114),Z3775⟩,⟨Z982,(R Z1874 u5 5),(R (R Z2884 u52 52) u64 64),Z3955⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4071,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1255 121),Z2188,Z3376⟩,⟨Z527,(R Z1476 u125 125),(R u112 Z2369 112),Z3606⟩,⟨(R Z761 u48 48),Z1695,(R Z2752 u125 125),Z3818⟩,⟨(R u81 Z1037 81),(R u70 Z1940 70),(R u121 Z2943 121),Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4102,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1318 u122 122),(R u108 Z2258 108),Z3432⟩,⟨Z596,(R u32 Z1496 32),(R u121 (R u81 Z2532 81) 121),Z3656⟩,⟨(R Z866 u17 17),Z1754,Z2810,Z3854⟩,⟨(R u70 Z1093 70),(R u7 Z1978 7),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4010⟩⟩,⟨⟨⟨Z425,(R Z4122 u63 63),Z425,Z425⟩,(R Z1370 u123 123),Z2294,Z3501⟩,⟨(R u6 Z650 6),(R u32 Z1536 32),(R Z2644 u123 123),Z3716⟩,⟨(R u81 Z928 81),(R (R Z1820 u44 44) u52 52),Z2841,Z3881⟩,⟨Z1132,(R u112 Z2045 112),Z3291,Z4030⟩⟩⟩,⟨⟨⟨⟨Z187,Z4054,Z187,Z187⟩,(R Z1214 u96 96),Z2122,Z3328⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1433,Z2346,Z3570⟩,⟨(R u7 Z704 7),(R u32 (R Z1608 u28 28) 32),(R (R (R Z2722 u49 49) u54 54) u61 61),Z3782⟩,⟨Z998,Z1892,Z2888,Z3967⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4075,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1274,(R (R Z2195 u44 44) u59 59),Z3384⟩,⟨(R (R Z550 u28 28) u44 44),(R Z1480 u125 125),Z2380,Z3615⟩,⟨(R u81 (R u65 Z821 65) 81),Z1704,Z2787,Z3825⟩,⟨Z1045,(R u70 Z1950 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3993⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4108,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1322,(R u108 Z2263 108),Z3439⟩,⟨Z610,Z1512,(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3668⟩,⟨Z882,Z1769,Z2819,Z3861⟩,⟨(R u70 Z1100 70),(R u71 Z1997 71),Z3199,(R Z4014 u63 63)⟩⟩,⟨⟨⟨Z433,Z4128,Z433,Z433⟩,(R Z1374 u123 123),(R Z2302 u61 61),Z3512⟩,⟨(R u70 Z664 70),Z1546,Z2679,Z3722⟩,⟨(R u81 Z935 81),Z1829,Z2846,Z3911⟩,⟨(R u71 Z1150 71),Z2060,(R u112 Z3296 112),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4042,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1163,(R u57 Z2074 57),(R u112 Z3307 112)⟩,⟨⟨Z446,Z4136,Z446,Z446⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3524⟩,⟨(R u70 Z676 70),Z1575,Z2690,Z3746⟩,⟨Z952,(R u108 Z1842 108),Z2856,Z3929⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4061,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1229 57),(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨⟨Z506,Z4165,Z506,Z506⟩,(R Z1452 u61 61),(R u112 Z2357 112),Z3578⟩,⟨(R u71 Z723 71),(R u1 Z1644 1),Z2730,Z3789⟩,⟨Z1004,(R u6 Z1912 6),Z2907,(R Z3977 u63 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4081,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1295 u28 28) u58 58),(R u108 Z2251 108),Z3401⟩,⟨(R u108 Z569 108),(R u32 Z1485 32),(R u112 (R u108 Z2472 108) 112),Z3633⟩,⟨(R u81 (R u65 Z834 65) 81),(R (R (R Z1742 u66 66) u97 97) u114 114),(R Z2801 u114 114),Z3830⟩,⟨(R u6 Z1063 6),(R u7 Z1965 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4003⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4113,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1345 u28 28) u59 59),(R u112 (R u108 Z2268 108) 112),Z3488⟩,⟨(R (R Z631 u69 69) u73 73),Z1525,(R (R Z2617 u49 49) u52 52),Z3696⟩,⟨Z907,(R (R Z1795 u67 67) u97 97),Z2834,Z3868⟩,⟨(R u7 Z1116 7),Z2014,(R (R Z3209 u122 122) u125 125),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u32 Z1178 32),(R u57 Z2081 57),Z3319⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z4153,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1417,(R (R Z2328 u111 111) u125 125),Z3548⟩,⟨(R u7 Z688 7),(R Z1581 u96 96),(R Z2694 u114 114),Z3756⟩,⟨(R (R Z973 u28 28) u52 52),Z1860,(R (R (R Z2880 u52 52) u54 54) u64 64),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4066,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 Z1246 121),(R Z2168 u122 122),Z3372⟩,⟨(R (R Z522 u67 67) u73 73),Z1460,Z2363,Z3593⟩,⟨Z739,(R u1 Z1655 1),(R Z2747 u125 125),Z3803⟩,⟨(R (R Z1027 u5 5) u17 17),(R u6 Z1923 6),(R u57 Z2928 57),Z3984⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4087,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1307,(R u112 (R u108 Z2255 108) 112),Z3415⟩,⟨Z583,(R u32 Z1492 32),(R u112 (R Z2485 u111 111) 112),Z3644⟩,⟨(R u50 Z858 50),Z1749,Z2806,Z3839⟩,⟨(R u70 Z1086 70),(R u7 Z1974 7),(R (R Z3100 u122 122) u123 123),Z4007⟩⟩,⟨⟨⟨Z391,Z4119,Z391,Z391⟩,Z1354,Z2278,Z3496⟩,⟨(R u6 Z644 6),(R Z1533 u96 96),Z2627,Z3712⟩,⟨(R Z924 u17 17),Z1800,Z2838,Z3876⟩,⟨(R u7 Z1127 7),(R Z2035 u48 48),(R (R (R Z3260 u111 111) u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨Z141,Z4051,Z141,Z141⟩,Z1202,(R u121 Z2102 121),Z3325⟩,⟨⟨Z480,(R Z4157 u63 63),Z480,Z480⟩,(R Z1424 u96 96),Z2336,Z3566⟩,⟨(R u7 Z697 7),(R u32 Z1589 32),(R Z2699 u114 114),Z3776⟩,⟨Z986,(R Z1875 u5 5),(R (R (R Z2885 u52 52) u54 54) u64 64),Z3957⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4072,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 (R u81 Z1257 81) 121),(R (R Z2191 u44 44) u59 59),Z3378⟩,⟨Z528,(R Z1477 u125 125),(R u112 Z2371 112),Z3611⟩,⟨(R u112 Z769 112),(R u50 Z1696 50),Z2781,Z3820⟩,⟨Z1039,(R u70 Z1941 70),(R u121 Z2944 121),Z3988⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4103,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1319 u122 122),(R u112 (R u108 Z2260 108) 112),Z3433⟩,⟨Z599,(R u32 Z1497 32),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3658⟩,⟨(R u81 Z872 81),Z1760,Z2812,Z3858⟩,⟨(R u70 Z1095 70),(R u71 Z1988 71),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4011⟩⟩,⟨⟨⟨Z427,Z4123,Z427,Z427⟩,(R Z1371 u123 123),(R Z2297 u61 61),Z3505⟩,⟨(R u6 Z651 6),(R u32 Z1537 32),(R Z2645 u123 123),Z3718⟩,⟨Z929,(R (R Z1823 u44 44) u52 52),Z2843,Z3900⟩,⟨(R u71 Z1139 71),(R u112 Z2048 112),Z3292,(R Z4031 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4057,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1216,Z2124,Z3331⟩,⟨⟨Z487,(R Z4161 u63 63),Z487,Z487⟩,Z1439,Z2348,Z3572⟩,⟨(R u7 Z706 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2723 u49 49) u54 54),Z3783⟩,⟨Z1000,(R (R Z1900 u69 69) u97 97),Z2890,Z3969⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4076 u63 63),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1277,(R Z2196 u59 59),Z3385⟩,⟨(R (R Z551 u28 28) u44 44),Z1481,Z2393,Z3616⟩,⟨(R u81 (R u65 Z824 65) 81),(R u50 Z1705 50),Z2788,Z3826⟩,⟨(R u81 Z1048 81),(R u70 Z1951 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3994⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4109,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1333,(R u108 Z2264 108),Z3446⟩,⟨Z616,Z1513,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3670⟩,⟨(R (R Z897 u66 66) u114 114),Z1777,(R Z2830 u63 63),Z3862⟩,⟨(R u70 Z1102 70),(R u71 Z2000 71),(R (R Z3205 u122 122) u125 125),Z4016⟩⟩,⟨⟨⟨Z434,Z4129,Z434,Z434⟩,Z1403,Z2307,Z3515⟩,⟨(R u70 Z667 70),(R Z1560 u63 63),Z2680,Z3724⟩,⟨(R u81 Z937 81),Z1832,Z2847,Z3915⟩,⟨(R u71 Z1152 71),Z2064,(R u112 Z3298 112),Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4043,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u32 Z1168 32),(R u57 Z2076 57),(R Z3312 u96 96)⟩,⟨⟨Z463,Z4137,Z463,Z463⟩,Z1411,(R (R Z2325 u111 111) u125 125),Z3531⟩,⟨(R u70 Z677 70),Z1576,Z2691,Z3749⟩,⟨Z954,Z1844,Z2857,Z3931⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4062 u63 63),(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1232 57),(R (R Z2143 u44 44) u58 58),Z3341⟩,⟨⟨Z507,(R Z4166 u63 63),Z507,Z507⟩,(R Z1453 u61 61),(R u112 Z2358 112),Z3579⟩,⟨(R u71 Z726 71),(R u1 Z1647 1),Z2736,Z3791⟩,⟨Z1013,(R u6 Z1914 6),Z2909,Z3980⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4084,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1296,(R u108 Z2252 108),Z3403⟩,⟨(R u108 Z572 108),Z1487,(R u112 (R u108 Z2473 108) 112),Z3635⟩,⟨(R u81 (R u65 Z837 65) 81),(R (R (R Z1743 u66 66) u97 97) u114 114),(R Z2802 u114 114),Z3833⟩,⟨(R u6 Z1069 6),(R u7 Z1967 7),(R u108 Z3095 108),Z4004⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4114,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1346 u28 28) u59 59),(R u108 Z2269 108),Z3489⟩,⟨Z633,Z1526,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3707⟩,⟨Z916,(R (R Z1796 u67 67) u97 97),Z2835,Z3873⟩,⟨(R u7 Z1120 7),Z2017,Z3246,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4047 u63 63),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1181 32),(R u57 Z2083 57),Z3320⟩,⟨⟨Z474,Z4154,Z474,Z474⟩,Z1421,Z2329,Z3553⟩,⟨(R u7 Z691 7),(R Z1582 u96 96),(R Z2695 u114 114),Z3757⟩,⟨(R (R Z976 u28 28) u52 52),Z1866,(R (R (R Z2881 u52 52) u54 54) u64 64),Z3940⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4067,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 Z1249 121),Z2170,Z3373⟩,⟨(R (R Z524 u67 67) u73 73),Z1462,Z2365,Z3596⟩,⟨(R u32 Z745 32),(R Z1661 u49 49),(R Z2748 u125 125),Z3805⟩,⟨Z1032,(R u70 Z1935 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3985⟩⟩,⟨⟨⟨Z315,Z4088,Z315,Z315⟩,Z1312,(R u112 (R u108 Z2256 108) 112),Z3417⟩,⟨Z586,(R u32 Z1493 32),(R u121 Z2525 121),Z3651⟩,⟨(R u50 Z860 50),Z1751,Z2807,Z3840⟩,⟨(R u70 Z1089 70),(R u7 Z1976 7),Z3158,Z4008⟩⟩,⟨⟨⟨Z421,Z4120,Z421,Z421⟩,Z1360,Z2280,Z3498⟩,⟨(R u6 Z647 6),Z1534,(R Z2641 u123 123),Z3713⟩,⟨(R u81 Z925 81),Z1803,Z2839,Z3877⟩,⟨(R u7 Z1129 7),(R u112 Z2039 112),(R (R Z3261 u111 111) u125 125),Z4028⟩⟩⟩,⟨⟨⟨⟨Z161,Z4052,Z161,Z161⟩,(R Z1210 u96 96),(R (R Z2112 u73 73) u97 97),Z3326⟩,⟨⟨Z481,Z4158,Z481,Z481⟩,(R Z1426 u96 96),Z2337,Z3568⟩,⟨(R u7 Z701 7),(R u32 Z1595 32),Z2700,Z3778⟩,⟨Z988,Z1880,Z2886,Z3959⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4073,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u121 (R u81 Z1260 81) 121),(R (R Z2193 u44 44) u59 59),Z3380⟩,⟨Z529,(R Z1478 u125 125),Z2372,Z3613⟩,⟨(R u112 Z778 112),(R u50 Z1699 50),Z2782,Z3823⟩,⟨(R u81 Z1041 81),(R u70 Z1947 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4104,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1320 u122 122),(R u112 (R u108 Z2261 108) 112),Z3434⟩,⟨(R Z601 u5 5),Z1500,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3661⟩,⟨(R u81 Z873 81),Z1763,Z2813,Z3859⟩,⟨(R u70 Z1097 70),(R u71 Z1991 71),(R (R (R Z3183 u54 54) u58 58) u61 61),Z4012⟩⟩,⟨⟨⟨Z428,Z4126,Z428,Z428⟩,(R Z1372 u123 123),(R Z2299 u61 61),Z3506⟩,⟨(R u6 Z653 6),(R u32 Z1539 32),(R Z2646 u123 123),Z3719⟩,⟨Z931,(R (R Z1824 u44 44) u52 52),Z2844,Z3907⟩,⟨(R u71 Z1144 71),(R u112 Z2051 112),(R u112 Z3293 112),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4058,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u57 Z1220 57),Z2135,Z3333⟩,⟨⟨Z490,Z4162,Z490,Z490⟩,Z1449,(R Z2351 u48 48),Z3574⟩,⟨Z709,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R Z2725 u49 49) u54 54) u61 61),Z3784⟩,⟨Z1001,(R (R Z1901 u69 69) u97 97),Z2891,Z3971⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4078,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R Z1291 u28 28) u58 58),(R u108 Z2200 108),Z3386⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1482 32),Z2395,Z3619⟩,⟨(R u81 (R u65 Z828 65) 81),(R u50 Z1707 50),Z2793,Z3827⟩,⟨(R Z1054 u69 69),Z1952,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3995⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4110,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1336,(R u108 Z2265 108),Z3467⟩,⟨Z622,Z1514,Z2594,Z3689⟩,⟨Z898,Z1778,(R Z2831 u63 63),Z3863⟩,⟨(R u70 Z1103 70),(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125),Z4017⟩⟩,⟨⟨⟨Z437,Z4130,Z437,Z437⟩,Z1404,Z2309,Z3517⟩,⟨(R u70 Z668 70),Z1571,Z2681,Z3733⟩,⟨(R u81 Z939 81),(R u108 Z1833 108),Z2849,Z3917⟩,⟨(R u71 Z1153 71),(R u57 Z2067 57),Z3301,Z4037⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
