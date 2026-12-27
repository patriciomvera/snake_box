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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 119856968712216) (lf 548883) (lf 548883)) (lf 7449600047) (lf 16040714443) (lf 139104060407996)) (node (node (lf 99516339658901) (lf 126458065109076) (lf 99516339658901) (lf 99516339658901)) (lf 855785096552530086) (lf 12765570287955625000986) (lf 3522847)) (node (lf 4093878293) (lf 4228341815) (lf 131407277777095) (lf 3162443)) (node (lf 10847144912193109417990) (lf 40136939708425) (lf 132507192058063) (lf 3424633))) (node (node (node (lf 109962438246537) (lf 131952670539816) (lf 109962438246537) (lf 109962438246537)) (lf 7583703081) (lf 8855378520966094717072) (lf 17249050873)) (node (node (lf 84023517438318590189256710) (lf 136354072559706) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1116994424628740264) (lf 68725718605901) (lf 3457321)) (node (lf 2214846487) (lf 4228358193) (lf 132506789159081) (lf 3424599)) (node (lf 1333091880732508168) (lf 936859236700815496) (lf 9372022478413690945710) (lf 1187845))) (node (node (node (lf 1433759) (lf 102266795671606) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 51132995624981) (lf 3514795)) (node (node (lf 101715094462613) (lf 17047683192) (lf 101715094462613) (lf 101715094462613)) (lf 105015911211163) (lf 16980353237) (lf 3506485)) (node (lf 2214846493) (lf 5167947843) (lf 131407411765419) (lf 3424613)) (node (lf 102816082665643) (lf 128656686547147) (lf 9445818464106941382832) (lf 12080021511))) (node (node (node (lf 3422740499) (lf 128655343566906) (lf 3422740499) (lf 3422740499)) (lf 846777897163571364) (lf 1761367) (lf 3326223)) (node (lf 50031738740763) (lf 8389107757) (lf 140752254009504) (lf 3408193)) (node (lf 3020234789) (lf 56630151028807) (lf 1135037413930401964) (lf 3309935)) (node (lf 11611234469) (lf 15906480325) (lf 17181909176) (lf 14227767313)))) (node (node (node (node (lf 303109) (lf 136349643374616) (lf 303109) (lf 303109)) (lf 16040468655) (lf 62127843434573) (lf 140754603065534)) (node (node (lf 98966516727957) (lf 138552693194836) (lf 98966516727957) (lf 98966516727957)) (lf 855784546461073558) (lf 121510733439131) (lf 3178789)) (node (lf 10805813403) (lf 4228309023) (lf 1071984270166999238) (lf 3178833)) (node (lf 100617059377319) (lf 1477224663142154248) (lf 140203773485287) (lf 3539321))) (node (node (node (lf 630829) (lf 100067638165556) (lf 630829) (lf 630829)) (lf 797232803100295312) (lf 5704933443) (lf 3162371)) (node (node (lf 118209782210711) (lf 131956831289446) (lf 118209782210711) (lf 118209782210711)) (lf 33539064487979) (lf 12839352759550854397980) (lf 3244331)) (node (lf 6375596059) (lf 175926021685296) (lf 1080992019110232232) (lf 3359067)) (node (lf 101716168319113) (lf 1044949476249731208) (lf 202317723713584) (lf 12214255621))) (node (node (node (lf 139273) (lf 119858981978166) (lf 139273) (lf 139273)) (lf 1532083) (lf 1531270608053633044) (lf 3227913)) (node (lf 101715631349909) (lf 855786745484361882) (lf 139103053717709) (lf 3424567)) (node (lf 10805829785) (lf 5704851525) (lf 1062978719843958954) (lf 3359079)) (node (lf 12550791339) (lf 6241755211) (lf 1859763) (lf 14227767303))) (node (node (node (lf 29138736029715) (lf 17047175226) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 1540278906820018198) (lf 3522835)) (node (lf 120407194837147) (lf 95509714816837451367415836) (lf 1892579) (lf 3424579)) (node (lf 11611218085) (lf 98530627489893313900199942) (lf 62129856929871) (lf 3441009)) (node (lf 12685025453) (lf 5436465227) (lf 25502392412) (lf 16107044881)))) (node (node (node (node (lf 319495) (lf 100066832859176) (lf 319495) (lf 319495)) (lf 16040452263) (lf 12396716465226540220432) (lf 17114710206)) (node (node (lf 47830433718291) (lf 128657222615126) (lf 47830433718291) (lf 47830433718291)) (lf 101717107875993) (lf 120960977617050) (lf 3326245)) (node (lf 10805813397) (lf 140200551866551) (lf 1071983720075411622) (lf 3375445)) (node (lf 15503581351) (lf 110514274869385) (lf 140203773485231) (lf 3391869))) (node (node (node (lf 1417373) (lf 117659824472116) (lf 1417373) (lf 1417373)) (lf 3691421747) (lf 5839151123) (lf 3227907)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 11584834534455804051482) (lf 16980353243) (lf 3440943)) (node (lf 86441664369572614550798358) (lf 4765294659) (lf 199018987479082) (lf 3342685)) (node (lf 8560118005452542083208) (lf 58829979607107) (lf 132507192107241) (lf 14362001413))) (node (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (lf 1387141674136125476) (lf 117112149942421) (lf 3260685)) (node (lf 828746454143238280) (lf 4094124061) (lf 52232909938719) (lf 3391803)) (node (lf 1400997) (lf 13691846853) (lf 132507057873069) (lf 3539303)) (node (lf 1053944579064430763) (lf 14027432139) (lf 3080313) (lf 15704342535))) (node (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579116744491030) (lf 14430126230) (lf 3277079)) (node (lf 119857371906203) (lf 139100906021037) (lf 23891312676) (lf 3162439)) (node (lf 98967590600869) (lf 127008023060679) (lf 61030076833871) (lf 3391859)) (node (lf 15906349229) (lf 5302214727) (lf 208915598639164) (lf 16912621692)))) (node (node (node (node (lf 79791760605864921497911300) (lf 117659019165736) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719401) (lf 16174948559) (lf 141304358969585)) (node (node (lf 30238650327059) (lf 17047404630) (lf 30238650327059) (lf 30238650327059)) (lf 136901614280873) (lf 1810525) (lf 3309863)) (node (lf 14832345237) (lf 140200551833759) (lf 136904835915945) (lf 3490133)) (node (lf 1384489) (lf 128107132035269) (lf 9372026984762366017710) (lf 3539325))) (node (node (node (lf 385055) (lf 131953475846196) (lf 385055) (lf 385055)) (lf 3691405331) (lf 14698586323) (lf 3350935)) (node (node (lf 1261021641035644936) (lf 136355548954736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 105016045559979) (lf 121510733455517) (lf 3375413)) (node (lf 10671579287) (lf 11880072519325024026691) (lf 131407546245323) (lf 3342687)) (node (lf 58827831877675) (lf 129206509478091) (lf 132507057856721) (lf 16643981317))) (node (node (node (lf 1543675923) (lf 116560715481146) (lf 1543675923) (lf 1543675923)) (lf 103915996995733) (lf 120960574963860) (lf 3211535)) (node (lf 32437673631771) (lf 68723570860077) (lf 17248690337) (lf 3162431)) (node (lf 1859751) (lf 1630279) (lf 139104396091565) (lf 3457387)) (node (lf 3288703013) (lf 14027432133) (lf 3080313) (lf 2080775))) (node (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 1794139) (lf 3490073)) (node (lf 1946378261) (lf 851282596235411612) (lf 196819964190758) (lf 3408201)) (node (lf 56628540153895) (lf 126458200129735) (lf 140203907735787) (lf 3539315)) (node (lf 7449485359) (lf 14027448523) (lf 141304224522429) (lf 100065759117336))))) (node (node (node (node (node (lf 1161964988953313284) (lf 126454038577176) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 91277957943850287122169894) (lf 16040714439) (lf 1153060608667254972)) (node (node (lf 117108525703317) (lf 128657088397396) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530070) (lf 12765561280206010400794) (lf 3178785)) (node (lf 6241361941) (lf 4228341807) (lf 131407277777063) (lf 3244363)) (node (lf 11745435815) (lf 44535120437257) (lf 132507192058031) (lf 3449251))) (node (node (node (lf 368645) (lf 136350717116456) (lf 368645) (lf 368645)) (lf 91882494582086001678942224) (lf 1728595) (lf 17249050865)) (node (node (lf 100615985504407) (lf 138553095848026) (lf 100615985504407) (lf 100615985504407)) (lf 1116994424628740248) (lf 68725718605853) (lf 3506473)) (node (lf 4228128799) (lf 4228259873) (lf 136904835670185) (lf 3473751)) (node (lf 1333091880732491784) (lf 8560226109437932765320) (lf 1974385) (lf 10200743941))) (node (node (node (lf 1695903) (lf 109963377180726) (lf 1695903) (lf 1695903)) (lf 1482931) (lf 51132995510293) (lf 3547567)) (node (node (lf 101715631349911) (lf 17047715964) (lf 101715631349911) (lf 101715631349911)) (lf 855787295844221098) (lf 14832803997) (lf 3522869)) (node (lf 2214846489) (lf 5704818755) (lf 1071986469458690250) (lf 3457381)) (node (lf 12550774955) (lf 128657491869899) (lf 679987) (lf 12214255623))) (node (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 846777897163571348) (lf 52232641470535) (lf 3358995)) (node (lf 50031738707987) (lf 8389107741) (lf 17181573280) (lf 3440961)) (node (lf 3557105701) (lf 56630687899719) (lf 1135039063399170220) (lf 3342703)) (node (lf 12684992683) (lf 15906611405) (lf 16712007864) (lf 14362001425)))) (node (node (node (node (lf 565253) (lf 138548666662936) (lf 565253) (lf 565253)) (lf 12819226795) (lf 62127843434569) (lf 17181958334)) (node (node (lf 116558702772373) (lf 17047388244) (lf 116558702772373) (lf 116558702772373)) (lf 101717107974313) (lf 121510733373595) (lf 3195173)) (node (lf 10537361557) (lf 11732412989545260630046) (lf 1071984270166999206) (lf 3211601)) (node (lf 127005338443943) (lf 1477224663142137864) (lf 131407411994831) (lf 3187075))) (node (node (node (lf 9887797121271134814212) (lf 102266661453876) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1080961229026328720) (lf 5704933395) (lf 3187075)) (node (node (lf 100066162573463) (lf 136354877866086) (lf 100066162573463) (lf 100066162573463)) (lf 34638576115755) (lf 12839492372788972978204) (lf 3260715)) (node (lf 4228112407) (lf 175926021685280) (lf 1117024664621220008) (lf 3391835)) (node (lf 128105521160357) (lf 1663051) (lf 1657386792661942320) (lf 12482723845))) (node (node (node (lf 270353) (lf 126456051843126) (lf 270353) (lf 270353)) (lf 1482805) (lf 12544200348022960848916) (lf 3178765)) (node (lf 101715631349897) (lf 1548349) (lf 139103053717661) (lf 3473719)) (node (lf 10805813401) (lf 5704884293) (lf 1071985919098699946) (lf 3408231)) (node (lf 15772016811) (lf 5436448837) (lf 1728691) (lf 14362001415))) (node (node (node (lf 46730922074131) (lf 116561655005256) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 1540282755446259734) (lf 3195157)) (node (lf 120409073885339) (lf 103916399665325) (lf 1925347) (lf 3178821)) (node (lf 12148088997) (lf 98531217785703672605851654) (lf 62129856929839) (lf 3457393)) (node (lf 15906250925) (lf 5436465223) (lf 25502392380) (lf 16643981329)))) (node (node (node (node (lf 581639) (lf 102265856147496) (lf 581639) (lf 581639)) (lf 16040583343) (lf 14027448525) (lf 141304359002361)) (node (node (lf 30238650343447) (lf 131955757547606) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297257) (lf 120960977551514) (lf 3162407)) (node (lf 12684894365) (lf 140200551866543) (lf 136905372803303) (lf 3391829)) (node (lf 15503646887) (lf 128107132035271) (lf 140203773452495) (lf 3416479))) (node (node (node (lf 1679517) (lf 119858847760436) (lf 1679517) (lf 1679517)) (lf 3959857203) (lf 6107586627) (lf 3260675)) (node (node (lf 18143619768341) (lf 136355146301546) (lf 18143619768341) (lf 18143619768341)) (lf 11584834534455803985946) (lf 14832853149) (lf 3244337)) (node (lf 10805829787) (lf 5033730115) (lf 1630363545428901930) (lf 3162463)) (node (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 141303419363561) (lf 14630469637))) (node (node (node (lf 1319057) (lf 138550679928886) (lf 1319057) (lf 1319057)) (lf 1387141674136125460) (lf 121510330671253) (lf 3293453)) (node (lf 828750302635278472) (lf 8389107771) (lf 1576312102422429726) (lf 3440955)) (node (lf 1859749) (lf 14228717765) (lf 139104127639757) (lf 3359083)) (node (lf 1417261) (lf 13758980293) (lf 3080313) (lf 16107044871))) (node (node (node (lf 29139004497941) (lf 128656283091016) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973036711974) (lf 118211594469526) (lf 3408153)) (node (lf 119859250954395) (lf 139100906021021) (lf 23891312676) (lf 3227975)) (node (lf 1368103) (lf 127008023109831) (lf 61030076833839) (lf 3424627)) (node (lf 8707709976289488486564) (lf 7449731147) (lf 208915598639164) (lf 2080785)))) (node (node (node (node (lf 110512261243017) (lf 119858042454056) (lf 110512261243017) (lf 110512261243017)) (lf 7583703087) (lf 14027432137) (lf 17249067257)) (node (node (lf 47830836371475) (lf 126458467762266) (lf 47830836371475) (lf 47830836371475)) (lf 136901614280857) (lf 51133398294605) (lf 3326247)) (node (lf 14832607389) (lf 860289795624386718) (lf 128108608430249) (lf 3539285)) (node (lf 26940786663461) (lf 128106595131529) (lf 8855513644349823500462) (lf 3383707))) (node (node (node (lf 647199) (lf 136351522422836) (lf 647199) (lf 647199)) (lf 3959840787) (lf 14698602707) (lf 3416479)) (node (node (lf 1261025489527685128) (lf 138554572243056) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105016045559963) (lf 139103053766861) (lf 3391797)) (node (lf 12819095707) (lf 1613893) (lf 131407546245291) (lf 3514795)) (node (lf 58827831894059) (lf 129207314784459) (lf 141303419314353) (lf 16912449541))) (node (node (node (lf 1812111379) (lf 117660227125306) (lf 1812111379) (lf 1812111379)) (lf 103916265447589) (lf 117112082825364) (lf 3244303)) (node (lf 50029859676187) (lf 4094074925) (lf 17181671632) (lf 3309887)) (node (lf 1859755) (lf 47833655337027) (lf 1135039063399416012) (lf 3162479)) (node (lf 4094009381) (lf 14832771277) (lf 141303956185273) (lf 12214255633))) (node (node (node (lf 83417800140907063963435012) (lf 17047289928) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 105015777091735) (lf 52233044189259) (lf 3522841)) (node (lf 2214830101) (lf 1135011022429847708) (lf 196819494158374) (lf 3424585)) (node (lf 56628540203047) (lf 126458200178887) (lf 132507192090831) (lf 3252619)) (node (lf 3154468903) (lf 14027448519) (lf 140754468831452) (lf 102264782405656))))) (node (node (node (node (node (lf 73733) (lf 128653061865496) (lf 73733) (lf 73733)) (lf 11879702699) (lf 1071971074416656582) (lf 141304358887615)) (node (node (lf 117110136316053) (lf 131955623329876) (lf 117110136316053) (lf 117110136316053)) (lf 828762948696850582) (lf 12765570287405265141786) (lf 3211553)) (node (lf 6241624093) (lf 4228341791) (lf 128108608413863) (lf 3293515)) (node (lf 12282306727) (lf 1477224663142154308) (lf 140203907735759) (lf 3473785))) (node (node (node (lf 368669) (lf 138549740404776) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 5839167571) (lf 17249018097)) (node (node (lf 118208171548823) (lf 17047437402) (lf 118208171548823) (lf 118208171548823)) (lf 1116994424628641944) (lf 68725718556749) (lf 3522857)) (node (lf 6375612447) (lf 4094042145) (lf 1117024664621465800) (lf 3490135)) (node (lf 128105521160359) (lf 1044945627757707400) (lf 62129856716849) (lf 11274616837))) (node (node (node (lf 1695919) (lf 116560447045686) (lf 1695919) (lf 1695919)) (lf 12550856883) (lf 1531274456545771588) (lf 3383707)) (node (lf 101715094462601) (lf 855787295844221082) (lf 16980353229) (lf 3359031)) (node (lf 2214830105) (lf 46734412161093) (lf 1071986469458690218) (lf 3506533)) (node (lf 15772000427) (lf 1679437) (lf 24830951474) (lf 12482723847))) (node (node (node (lf 82814444134824463330082835) (lf 136351925076026) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828761849185206420) (lf 1540282755446358086) (lf 3391763)) (node (lf 10404224882845128286226) (lf 68723570810925) (lf 140752254009504) (lf 3522881)) (node (lf 3557138469) (lf 56630687883331) (lf 1957999) (lf 3375473)) (node (lf 15906218155) (lf 8707854109071898132676) (lf 140754200363192) (lf 15435874321)))) (node (node (node (node (lf 73735) (lf 17046896664) (lf 73735) (lf 73735)) (lf 16040452267) (lf 62127843418185) (lf 140754603065534)) (node (node (lf 116560313417877) (lf 119861129461846) (lf 116560313417877) (lf 116560313417877)) (lf 101717107974297) (lf 120410684874907) (lf 3227941)) (node (lf 12684861595) (lf 105015911309487) (lf 1044962122311188646) (lf 3244369)) (node (lf 127005875314855) (lf 114912455614661) (lf 131407411994799) (lf 3219847))) (node (node (node (lf 1286289) (lf 109963242962996) (lf 1286289) (lf 1286289)) (lf 1080961229026295952) (lf 6107619411) (lf 3195139)) (node (node (lf 117658348617879) (lf 138553901154406) (lf 117658348617879) (lf 117658348617879)) (lf 94902964506261946789871642) (lf 14832853205) (lf 3309867)) (node (lf 6375596055) (lf 175926021586976) (lf 1925227) (lf 3490139)) (node (lf 6789194545579406164104) (lf 58829979623499) (lf 1657386792661942320) (lf 13422362629))) (node (node (node (lf 401425) (lf 128655075131446) (lf 401425) (lf 401425)) (lf 33538661834789) (lf 1531274456545656852) (lf 3195149)) (node (lf 720660063086346376) (lf 4094124085) (lf 9298154428528259072156) (lf 3522871)) (node (lf 725166411895472272) (lf 97926090784102505085681668) (lf 139104396091627) (lf 3424615)) (node (lf 129205167055019) (lf 6241787981) (lf 15168323762) (lf 14630469639))) (node (node (node (lf 29139004465171) (lf 117661166649416) (lf 29139004465171) (lf 29139004465171)) (lf 34638307680295) (lf 12617996332616565440534) (lf 3227925)) (node (lf 120409073901723) (lf 103916399665309) (lf 2916420) (lf 3227973)) (node (lf 12148121765) (lf 118211393167559) (lf 62129856897103) (lf 3482023)) (node (lf 12684992677) (lf 6376005711) (lf 208915598639164) (lf 16644186232)))) (node (node (node (node (lf 1122313) (lf 109962437656616) (lf 1122313) (lf 1122313)) (lf 8781505959783715651750) (lf 14027448521) (lf 141304359002353)) (node (node (lf 47830836387863) (lf 136353804124246) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297241) (lf 990912328639266970) (lf 3211559)) (node (lf 14832378013) (lf 140200551866527) (lf 132506789404873) (lf 3424597)) (node (lf 127005875364007) (lf 114912455614601) (lf 140203773452463) (lf 3441021))) (node (node (node (lf 1679533) (lf 126455917625396) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 6107586579) (lf 3293443)) (node (node (lf 18143619768329) (lf 138554169589866) (lf 18143619768329) (lf 18143619768329)) (lf 11584825526706189451290) (lf 121510733455565) (lf 3260721)) (node (lf 10805829783) (lf 5570601027) (lf 199018785882154) (lf 3277151)) (node (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 132507192074449) (lf 15704342533))) (node (node (node (lf 1450129) (lf 17047142454) (lf 1450129) (lf 1450129)) (lf 1387137825643986964) (lf 120960574963908) (lf 3326221)) (node (lf 828750302635262088) (lf 33539064504349) (lf 1576312102153994270) (lf 3522875)) (node (lf 1400999) (lf 14228750533) (lf 139104127639725) (lf 3391851)) (node (lf 3288703019) (lf 14832738507) (lf 3080313) (lf 16643981319))) (node (node (node (lf 46731190542357) (lf 131954818023496) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973036711958) (lf 14430027926) (lf 3424537)) (node (lf 1286173) (lf 139100905971885) (lf 1892455) (lf 3293511)) (node (lf 30239724216359) (lf 117661570236615) (lf 13503521126143398363182) (lf 3473779)) (node (lf 3288719403) (lf 7449731143) (lf 141304224653533) (lf 2080913)))) (node (node (node (node (lf 92369178460297) (lf 126455112319016) (lf 92369178460297) (lf 92369178460297)) (lf 3288703017) (lf 16174948557) (lf 17249067249)) (node (node (lf 47832446984211) (lf 128657491050586) (lf 47832446984211) (lf 47832446984211)) (lf 136901614182553) (lf 68725718605909) (lf 3408169)) (node (lf 1302559) (lf 1144019321196232862) (lf 136905372803273) (lf 3359063)) (node (lf 1333091880732508196) (lf 128107132035209) (lf 9372026984762365821102) (lf 57349))) (node (node (node (lf 647215) (lf 138550545711156) (lf 647215) (lf 647215)) (lf 11289668611578937106450) (lf 1744981) (lf 3449251)) (node (node (lf 1261025489527668744) (lf 17047617648) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103916399648923) (lf 139103053766813) (lf 3424565)) (node (lf 12819095703) (lf 46734143692867) (lf 130307900137643) (lf 3375461)) (node (lf 1342104577880981547) (lf 129207314800843) (lf 9445818464107210014928) (lf 2080773))) (node (node (node (lf 3422724115) (lf 119859250413626) (lf 3422724115) (lf 3422724115)) (lf 103916265447573) (lf 990909030104334484) (lf 3260687)) (node (lf 32437539397651) (lf 4094074909) (lf 14765654176) (lf 3350935)) (node (lf 1017911383730471076) (lf 56629748359235) (lf 1135039063399415980) (lf 3211631)) (node (lf 11068316686594672508964) (lf 15906513101) (lf 17181909224) (lf 12482723857))) (node (node (node (lf 83418980732527781374738436) (lf 117661971955796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 105015642841239) (lf 51133398278219) (lf 3277083)) (node (lf 4093911069) (lf 1135011022027194524) (lf 1612349146650951718) (lf 3457353)) (node (lf 10846928735012546469894) (lf 1646665) (lf 132507192090799) (lf 3375481)) (node (lf 4228243495) (lf 16040730831) (lf 140754468831420) (lf 109961363914776))))) (node (node (node (node (node (lf 172037) (lf 131951596797976) (lf 172037) (lf 172037)) (lf 12819243183) (lf 1712209) (lf 17181958382)) (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552431766) (lf 121510733439179) (lf 3277089)) (node (lf 85837127663781805736280084) (lf 4228309039) (lf 131407143297191) (lf 3342667)) (node (lf 15503532199) (lf 1477220814650114056) (lf 140203907735727) (lf 3506553))) (node (node (node (lf 630813) (lf 17047027752) (lf 630813) (lf 630813)) (lf 132503030833321) (lf 6107603027) (lf 1157564759124410608)) (node (node (lf 118209782161559) (lf 128658296356966) (lf 118209782161559) (lf 118209782161559)) (lf 1531963) (lf 68725718556701) (lf 3162411)) (node (lf 2080595991) (lf 1441185969645944864) (lf 1117024664621465768) (lf 3539287)) (node (lf 128104984289445) (lf 1044949476249747592) (lf 202317723713616) (lf 12080021509))) (node (node (node (lf 113261375897744) (lf 117659958689846) (lf 113261375897744) (lf 113261375897744)) (lf 1499315) (lf 1531274456545771540) (lf 3211529)) (node (lf 88520954912905) (lf 846779546229620890) (lf 16980353181) (lf 3408183)) (node (lf 10625473221738958618640) (lf 5167980613) (lf 1071986469458493610) (lf 3539301)) (node (lf 129205167038635) (lf 5167996997) (lf 1859795) (lf 13422362631))) (node (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 1540282755446358038) (lf 3424531)) (node (lf 10404368998033204142098) (lf 68723570810909) (lf 15772475619) (lf 3547567)) (node (lf 10773132750418941878276) (lf 56630687948871) (lf 62129856929895) (lf 3408241)) (node (lf 11879686309) (lf 1695823) (lf 2072701) (lf 15704342545)))) (node (node (node (node (lf 188423) (lf 98967321215016) (lf 188423) (lf 188423)) (lf 12819226791) (lf 12396576851988690042896) (lf 140754603065534)) (node (node (lf 1237015) (lf 126458199326806) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 120960977617098) (lf 3309861)) (node (lf 14832345243) (lf 105015911309471) (lf 1071984270166769830) (lf 3342673)) (node (lf 12282355879) (lf 128106595147973) (lf 140203773485263) (lf 3375485))) (node (node (node (lf 1679505) (lf 116560312827956) (lf 1679505) (lf 1679505)) (lf 1466419) (lf 5839151171) (lf 3219847)) (node (node (lf 117659959279767) (lf 17047535718) (lf 117659959279767) (lf 117659959279767)) (lf 11584834534455804051498) (lf 14832853197) (lf 3457325)) (node (lf 6375858207) (lf 175925887369248) (lf 199018987479114) (lf 3277149)) (node (lf 8560081976655523119240) (lf 58829979639883) (lf 202317723467824) (lf 14227767301))) (node (node (node (lf 663569) (lf 131953610063926) (lf 663569) (lf 663569)) (lf 29140480991253) (lf 121510330785941) (lf 3244301)) (node (lf 828750302635278484) (lf 4094124077) (lf 52232909938767) (lf 3359035)) (node (lf 1368229) (lf 117111747322053) (lf 132507057873101) (lf 3457383)) (node (lf 15772115115) (lf 6241755205) (lf 3080313) (lf 15435874311))) (node (node (node (lf 46731190509587) (lf 119860189937736) (lf 46731190509587) (lf 46731190509587)) (lf 30239992635415) (lf 14430126278) (lf 3277077)) (node (lf 102265185861787) (lf 139100906021045) (lf 2916388) (lf 3293509)) (node (lf 99517413531813) (lf 127007486189767) (lf 62129856897071) (lf 3359091)) (node (lf 15906218149) (lf 7449747535) (lf 208915598639164) (lf 16912449553)))) (node (node (node (node (lf 40134926082057) (lf 116559507521576) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 132505178595529) (lf 17249067261)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 101716973658265) (lf 120410617757850) (lf 3227943)) (node (lf 12684861589) (lf 140200551833775) (lf 136904835915977) (lf 3473749)) (node (lf 1035927981531660455) (lf 128106595147913) (lf 9372026984762366017742) (lf 3473789))) (node (node (node (lf 112161730035856) (lf 128654940913716) (lf 112161730035856) (lf 112161730035856)) (lf 3959873587) (lf 14430150867) (lf 3326211)) (node (node (lf 1261025489527685140) (lf 17047568490) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 11584834533905444192282) (lf 139103053766869) (lf 3162419)) (node (lf 12819112095) (lf 5033746499) (lf 1630363545428901930) (lf 3318163)) (node (lf 1400875) (lf 120410416455883) (lf 141303419347177) (lf 16107044869))) (node (node (node (lf 1712273) (lf 109963645616186) (lf 1712273) (lf 1712273)) (lf 1387141674136010772) (lf 990909030104334484) (lf 3162383)) (node (lf 1269787) (lf 68723570860085) (lf 17248788641) (lf 3277117)) (node (lf 1466535) (lf 116561924391109) (lf 139104396091597) (lf 3441003)) (node (lf 3020251173) (lf 15906480331) (lf 3080313) (lf 16912449543))) (node (node (node (lf 46732801155093) (lf 136352864600136) (lf 46732801155093) (lf 46732801155093)) (lf 1396146124410372118) (lf 118211594469526) (lf 3473689)) (node (lf 2214830107) (lf 139100905971869) (lf 196819964190790) (lf 3342663)) (node (lf 56628003282983) (lf 126457663258823) (lf 13503516619794991923246) (lf 3506547)) (node (lf 3288719399) (lf 7449862223) (lf 141304224653501) (lf 92369177608216)))) (node (node (node (node (lf 109961364504713) (lf 128654135607336) (lf 109961364504713) (lf 109961364504713)) (lf 7583703085) (lf 16174948553) (lf 141304224751857)) (node (node (lf 47832447049751) (lf 131956025983066) (lf 47832447049751) (lf 47832447049751)) (lf 833265998702641304) (lf 51133398294557) (lf 3424553)) (node (lf 2214846491) (lf 1144019320927797406) (lf 136905372803241) (lf 3408215)) (node (lf 1333088032240467976) (lf 1044949476249747652) (lf 9372026984762097385646) (lf 139269))) (node (node (node (lf 9961593105864873607174) (lf 17047126068) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 51132995625029) (lf 3482023)) (node (node (lf 88520954929301) (lf 138555109113976) (lf 88520954929301) (lf 88520954929301)) (lf 103916399583387) (lf 14832804045) (lf 3473717)) (node (lf 1318945) (lf 4899512387) (lf 131407411962059) (lf 3391845)) (node (lf 1342130966160048171) (lf 119860593524939) (lf 9445818464107209818288) (lf 11274616839))) (node (node (node (lf 1812127763) (lf 126456320278586) (lf 1812127763) (lf 1812127763)) (lf 103915996881045) (lf 120960574849172) (lf 3293455)) (node (lf 50031738724379) (lf 8389107765) (lf 17181671584) (lf 3375425)) (node (lf 1351717) (lf 47834058006599) (lf 1080994218401956012) (lf 3285391)) (node (lf 11879686315) (lf 14832738501) (lf 140754200363192) (lf 13422362641))) (node (node (node (lf 83418980840616371454885892) (lf 119860995244116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 105015642742935) (lf 12765570287955625001034) (lf 3522845)) (node (lf 6241394717) (lf 1564735) (lf 128108608643271) (lf 3490121)) (node (lf 10847144907794660253702) (lf 44535120453701) (lf 140203907735783) (lf 3408249)) (node (lf 7449468967) (lf 13893198023) (lf 140754468700348) (lf 116558433779736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df2462c1870a19 0x17142e8876f0f36 0x232631e8794918f 0x196401f48cb8bd2) (w 0x18b43c68658919b 0x5ec467c003007e 0x234e1b8846e91a3 0x123a46ac2df0bd5)) (q (w 0x154c01b48d7877a 0x1e2c38448d98aaa 0x23763be85ce91b7 0x238638e88df8c8a) (w 0x13ba46dc8db0d4d 0x1e6c36248e382be 0x18a2473c77d11cb 0x23a600187090f16))) (q (q (w 0xac314878b0c95 0x1e4476c00311d7 0x18a6314800291df 0x1932478c56709f1) (w 0x1964326c02b0c5e 0x23ce107815c8cb3 0x152c0f883d7006d 0xbcc46c48f58a8a)) (q (w 0x23e625d803691ef 0x23ae001816511d5 0x23ee31d8713088d 0x18bc038862d0005) (w 0x23f627385cc8c5f 0x23fe31d86bb04a5 0x9d2480c17904e5 0x18fc3a14903812e)))) (q (q (q (w 0x1012483c4ed120b 0xc54308490986b2 0x1d3e3b6874e9217 0x274468490d8d96) (w 0x1e4c3bf490f813e 0x181a489c73f1223 0x124248ac5850c2a 0x17ea15ec5cb057a)) (q (w 0x79401b491787ae 0x1864303491987ae 0x247610980469237 0x1e3c3a9c79b0ea5) (w 0x61c28c850c923f 0x248e0e7854a9243 0x24962ca8403008d 0x6f248ec4031239))) (q (q (w 0x10dc238492783ea 0x245e1ea89169253 0x1782495c4270b89 0xd24278492d8c36) (w 0x24c63cd8748925f 0x24ce11982d704a1 0x1aae33e875f0d55 0x24d61b3857109ed)) (q (w 0x24de1c383eb0715 0x144c49cc6250bb9 0x8fc14782849277 0x2c0028936927b) (w 0x244648886ba926f 0x109c224493f8baa 0x133c1b384649283 0xd8c1c34943885a))))) (q (q (q (q (w 0x1bce3bd86f2928b 0xd9c23283f709ed 0x18fc3c285d8928f 0x13c24a5c6fd1293) (w 0x2524350494d8e7e 0x1b3e32286ce9293 0x196c34bc77b0d2d 0x1e7c3ce803f0302)) (q (w 0x1bf43b687848f3b 0xd861b084f68f3f 0x253e3c087830ed1 0x13c4489c9130ba9) (w 0x254e498877c92a3 0x241435f495589ee 0x256612a84f112af 0x1c4a4adc2990bc5))) (q (q (w 0x1cec360495d8f26 0x1d0c3b6871692bf 0x18ec4a649618892 0x258e3208718929b) (w 0x259611f828b0509 0x174a4b3c2cd055d 0x25ae31d89698efe 0x190c361496d8e26)) (q (w 0x10e425684908d87 0x25c646f86c492df 0x1d2a4a4c949033d 0x239435c49738c76) (w 0x25de21b847292eb 0x25024a6c94d0d39 0xdda4a0c00b000e 0x11d41fd85dd0726)))) (q (q (q (w 0x1e424bcc61b09c6 0x15fc304497b8f26 0x25fe31f86a092fb 0x11224c0c2d30bd9) (w 0x260e0058007084a 0xb124c2c2ef0589 0x148c4ad49878482 0x18f43c085d09313)) (q (w 0x1e024c6c6e31317 0x1e6c36f47818c7a 0xd3c22a46c58d8a 0x26461b88474931f) (w 0x19e24c9c51d0bb9 0x26563c386798e76 0x1cfa4cbc559006d 0x266e37c89998f26))) (q (q (w 0x1aea4cec42308e1 0xa3c2f0499f8f26 0x268e28985dc9343 0x11a4d2c61b0f79) (w 0x6344b249a7841e 0x26a61b8850892cb 0x1a724d5c5930c0d 0x25340d149ad9332)) (q (w 0x14743d287b70442 0x142f085dd0526 0xb124d7c00b0012 0x142a4d8c2450622) (w 0xd8c27d49b3831a 0x26de46486bc936b 0x13c24cbc557132d 0x24ba4dcc00b0012)))))) (q (q (q (q (q (w 0x26dc2f649bb92c2 0x1a7e3c1869e937b 0x13ea352c6430d49 0x237646e86450e92) (w 0x25e24dfc28f0bc5 0x181c48e8501026e 0x1e8423a85dd0c16 0x26943d8808f0f7a)) (q (w 0x270621d84708f43 0x68c10c83630f39 0x1e9449b8387033e 0x17844d782930f5a) (w 0x1a843d4800b0012 0x2f433b863f0dfa 0x26e210cc005000e 0x1afc350c63f0e86))) (q (q (w 0x24003832504ae 0x130422687ae8f3b 0x101c3dd84e50932 0x1bfc12b838b05be) (w 0x18ec32086bb0e26 0x1e740d1869d0d46 0x26bc14987ad0f4a 0x2400380050bc2)) (q (w 0x4fc4d087a70016 0x1c5a10cc7a90432 0x19063d789830d42 0x25c04a89a50431) (w 0x18e433042198f42 0x1e2c3994639807e 0x1a8621184768cc3 0x13da351c2d30bd5)))) (q (q (q (w 0x1cfc4dc46bb86c6 0x1ee42e9877f0c76 0x104c1f242198432 0x1bfe498873c8827) (w 0x1782399c2210345 0x1e6c38e473f8536 0x1c863c187208e3b 0xa123cec79511a9)) (q (w 0x1d0c27847a182e6 0x144231fc7170c7e 0x64c142474386b2 0x1ea61b684748f4b) (w 0x1bf23d6c94b070d 0x25b422446fd8eda 0x252e0c28284926f 0x183a4d2c36f0a11))) (q (q (w 0x12f447c460f8b0e 0x26be00b80bc91f3 0x270e029805709c5 0xd524e2c5830b81) (w 0x131c2b049c787be 0x142a4e4c3e3006e 0x6ca4e5c5830322 0x132c4cb49cd831a)) (q (w 0x12424e7c5ff0bfa 0xf4c1aa49d18872 0x1c063c5870093a7 0x38c1d883ad11d9) (w 0x6e4240847f01be 0x25ae4b5879093ab 0x232c3a049d78bd2 0xd244edc4ed13b3))))) (q (q (q (q (w 0x277e03b825293bb 0x111a4f0c2df0bd9 0x11924f1c78712c6 0x18ac31449e586c6) (w 0x18ec3c888d48c53 0x13b2315c5d50efe 0x244c27649e792c2 0x13b24f5c34913d3)) (q (w 0x1dc22349ed8692 0x192c01549ef884a 0x27c628d85088c97 0x27ce11982cd04a1) (w 0x1d224fac2cd0655 0x27de27c88df91be 0x182a4fcc07304a5 0x8c413a49fb8622))) (q (q (w 0x27fe184809f13fb 0xca2500c09708d1 0x28160ed8a0383b2 0x18b232cc659007d) (w 0xc34a862d8f1a 0x51403980b6940f 0x282e11b85c49413 0x9d2506c34b09d9)) (q (w 0x5e427d4a0f91ce 0x180e31186029423 0x17ea509c2cb0bd5 0x22c1334a158c46) (w 0x28661808274942f 0xd6c1c34a1b812e 0xd1c2764a1d867e 0x28862b284f8943f)))) (q (q (q (w 0x288e147823f04c1 0x9d2464c8c90e81 0x23242f54a25846e 0x1c5a514c4ed144f) (w 0xd244f34a2b920e 0x18f43a084ee945b 0x28be39e84ee8c7b 0x13ba321c6430dc9)) (q (w 0x18542fd46e59226 0x28c625885fe9227 0x231a519c1930a21 0x10942234a35884a) (w 0x28e62b28606946f 0x13da51dc71d0d71 0x54c2e64a3d8aca 0x29062128444947f))) (q (q (w 0x16a2521c3490889 0x28ec1294a458442 0x291e47084669477 0x27b2524c09708cd) (w 0x29363c28a4b920a 0x1df2527c96d146d 0x10945234a518e3a 0x294e11081a0948f)) (q (w 0x1dc252ac16304ad 0x171252bc71f0f26 0x8c4322c6450ede 0x296e16682b094b3) (w 0x1dc4f1c9e30ba9 0x9444ab892e94bb 0x1e0c3a64a5f82c6 0x1b263c186c88e9b))))))) (q (q (q (q (q (q (w 0x13e44b9c9730ee1 0x13e2530c1790b8a 0x1c4c5214a6382f2 0x58c27747138c76) (w 0x299619d845a9487 0xa8615080850549 0xbfc533c5650c11 0xbfc53385a894d3)) (q (w 0x29960338a6494cf 0x94251ec3591479 0x13ac4914a6b8462 0x29b62b384f69247) (w 0x68a537c16304a1 0x21406a41a38d4a 0x29ce3cd876494e3 0x58c3cc86c304a1))) (q (q (w 0x24c43c74a758bda 0x18ec3c885e894ef 0x18ec3c889e094f3 0x29ee2168a488c77) (w 0x234a53ec91f0a61 0x8fc2e64a7f886e 0x25564aa85ce9503 0x1fc2541c36308d1)) (q (w 0x196c01f4a8593ae 0x9d448782728cb7 0x173c389877e950f 0x25b64b684448e27) (w 0x1c6638c895f04a5 0x138a4afc43708dd 0x185c2714a898c46 0x1dae3b6876a9517)))) (q (q (q (w 0x275a546c35908c9 0x1fc63f88a8f8932 0x1fd2548c1870a15 0x1fc43f68a938c36) (w 0x1fc602b805309c6 0x181a54ac74f0e45 0x1fc254bc6150afe 0x2a2c3fa47f18982)) (q (w 0xb401787f1099a 0x2a14258805700a6 0x1624303402d8932 0x133637386cc805f) (w 0x1b363ca86c904e9 0x1bea3f8c97104f1 0x2a4c4e146fb8f06 0x2782016c02d0fda))) (q (q (w 0x19d2366c2310d9a 0x1e0c3a046758f06 0x1fb612285cc8e83 0x1fd62d38a790ecd) (w 0x1114465c8cb0e29 0x29e621289c38692 0x1c52542c61b005d 0x292c38b47158f06)) (q (w 0x16ba549c349088a 0x184c3034a998442 0x18fe31f84449537 0x184254ec23304a1) (w 0x1e2c3ad4a9f85fe 0x171452b84648eb7 0x2a8608b899694af 0x1bfe27b86ff09d9))))) (q (q (q (q (w 0x1dd2551c95704a1 0x1e2c32b4907920e 0x17144b984f68caf 0xf04249497386c6) (w 0x58c5518a42954b 0x2a9e18c860a9547 0x181c30c85b10bb9 0x2aa630c802d1226)) (q (w 0x241e1a489071255 0x2102495c43708b1 0x18fa555c2330462 0x25e231fc1630692) (w 0x11c3058137027a 0x246c2c285870afe 0xe1a4bcc6191552 0x1dbc505499b9336))) (q (q (w 0x1dc42e2476f8f36 0x282e18082728ee3 0xb4c4304aa9846e 0x98408b808a955b) (w 0x18642ee4aaf84ca 0xcc01a82f89563 0x2ad61f584649567 0x2ade26284c7006d)) (q (w 0x2ae626584c9006d 0x7c40868917006d 0x12dc2ff89d1091e 0xc42af4abb8872) (w 0x64c1444abd8066 0x2b060c68280957f 0x1572378c78b0de1 0x23d22adc55b006a)))) (q (q (q (w 0x157616482c3021a 0x17ac561c97b0ecd 0x21fa563c5a9158b 0x29cc3a44ac9885a) (w 0x29ce0db85308e93 0xb0a565c43b0b99 0x73c1614acd8482 0x2b4620d84dc959f)) (q (w 0x1842569c5650c21 0x7841614ad58b12 0x1e4c3c885ea95af 0x2b6604b87fe8f23) (w 0xb0a56dc01b01a5 0x17920abc15702aa 0x7341614add8a46 0x1bb63bd86ec95bf))) (q (q (w 0xa377c7370ddd 0x2b142d3462d8c5a 0x2b862e582c4958b 0x1744571c7910efd) (w 0x2b9e4c5876895cb 0x194a574c42d08c9 0x1442329c02b0e6e 0x7fc1394aeb89ce)) (q (w 0x195c01f4aed8402 0x153c2a880368caf 0x2bbe216887c8aa3 0x1af23aac7930ea9) (w 0xdc41cf46bd8f06 0x1d663b6875895e3 0x1012579c43b08dd 0x162c2a14af5877a)))))) (q (q (q (q (q (w 0x144257bc3bd09ce 0xd417e4af986e6 0x2bf60ef822a95f7 0xf0257fc16709dd) (w 0x1541154b0187a6 0x7560ea89268457 0x8b20a6c0530299 0x154114422d80aa)) (q (w 0x108602b84208453 0x1ea02ac05515f9 0x1400c407b800e 0x104602784108033) (w 0x103a490c4e91241 0x2c1a6440f809e 0xdae009836a869b 0x6021b4c01306d1))) (q (q (w 0x440be41818022 0x5fe008817e82fb 0x1fa0b3c00902cd 0x1c03e407f800e) (w 0x51e025814680fb 0x282111c04d0445 0x13a44e540a1801e 0x26161208984924f)) (q (w 0x2afa4e5c29d15b5 0xa7456e4abf848e 0x2b762b386ba95b7 0x243a468c01111a1) (w 0x18c4001490f801e 0x18ce31980028c63 0xa31ac6350005 0x194401540038c6e)))) (q (q (q (w 0x193e327802a8c6f 0xfa015c6550055 0x197c01f46518cba 0x19563318064807f) (w 0x19232ec66900c9 0x1994032465f8cce 0x41e33f810680cb 0x772098c6810261)) (q (w 0x1ac410141dd8d5e 0x8f635b823c8407 0x171219cc6e90671 0x1dcc2e246638eea) (w 0x199e3bb85c48ccb 0x7722e2c7790b89 0x1cec39241dd8eda 0x19fe39d872c8cd3))) (q (q (w 0x1b5233dc6e70cf5 0x1b9c32e46818dce 0x41e37381068cbb 0x1ca2098c6e70261) (w 0x1e6c32a46af8f36 0x1ac63c986d08cab 0x19235bc7930e55 0x1e4c3b840658f26)) (q (w 0x197e3c1865e8da3 0x199219cc7830671 0x1e2c34946658f06 0x1a9e3c586a68d27) (w 0x8f236ac78b0db1 0x1e34335423d8f16 0x1a2e3c6868a8cd7 0x19b2324c77b0c91))))) (q (q (q (q (w 0x1dec346466d8ef6 0x18c63bd86308d1b 0x18ca35ac75f0d69 0x1d7c31b46338ebe) (w 0x19463af86508c6f 0x1c1236cc7370de9 0x1cdc31a46e78e6e 0xfe39b803e8c6b)) (q (w 0x1a4234dc6dd0d35 0x1b7400146918dba 0xae36e802a8007 0x66024800d0031) (w 0x2bfa02ac20500a9 0x58427742058462 0x9cc36283288dbb 0x1b1611b830102f2))) (q (q (w 0x1ba62a181e50a95 0x29ba37ac3010651 0x145c2f147058466 0x1ca60b189328e4b) (w 0x1cae2a186e90ac5 0x1152396c9b70bd5 0x8239bc45b0232 0x54c130402180a2)) (q (w 0xe82028c2430b9a 0x90c2e6473b869e 0x21523b6c4eb0ebf 0x1dc641388af1422) (w 0x22bc3b9c5670a5d 0x15123bac8b7117a 0x14423bbc1cf0aa2 0x8440ae47798322)))) (q (q (q (w 0x159c298477b841a 0x1e0e4488893111e 0x15723c5c3010561 0xb4c194478d839e) (w 0x8dc13947938602 0x1c1616687048f37 0x1112381c6310e05 0xc37b49b78696)) (q (w 0xfc600983f106d6 0x8cc2e286c30e09 0x29be0b981a08def 0x1abc3a989d50a61) (w 0x1b1611086c493ab 0x177257ec2950bc1 0xc0442a4aff8a2e 0x2c1607188ec9607))) (q (q (w 0xb3c10e81b903b9 0x100c1ba41dd82c2 0x2c261108328960f 0x233a585c2210b59) (w 0x2c3621a843301c2 0x682375c6f10dd5 0x29c14141818302 0x2c461668252961f)) (q (w 0x1b42589c177119d 0x29c2384b158866 0x95258cc437162f 0x26644cf84f114ca) (w 0x2c6e2b38a4494cb 0x18c258ec16314c9 0x10ac3144b1f886a 0x25d43824b218852)))))))) (q (q (q (q (q (q (q (w 0x2c9624d89b69647 0x2aee25b8abb0bf5 0x13ca593c8d90bf9 0x24fc54e4b2982c6) (w 0x5c1c54b2b82c6 0x2cb600b81a08717 0xb54597c07904a5 0x10943324b318466)) (q (w 0x2cd621284669667 0x6fa59bc4290cc9 0x672355c0e70d56 0x124259cc1f903fe) (w 0xd6427b4b3b81ae 0x28be3228a2e967b 0x226259fc719146d 0x10ac3164b41884a))) (q (q (w 0xd241c34b438852 0x2d1e03a80bc968b 0x111a1fac3f508c9 0x2c5a5a4c42b00e2) (w 0x86405c4b4b8876 0x1cba002c007000a 0x17aa10cc4a90c6e 0xb544fc42d985b2)) (q (w 0x267c58844a98466 0x1cbe2e980770efe 0x5e42e888e70f35 0x27e6085808891cf) (w 0x67a588c18f0501 0x1944343419f82c6 0x1d0e0b98742969b 0x17325a7c3b50909)))) (q (q (q (w 0x2d4e1238b5189d6 0xd425aac3ff0781 0x10942324b57871e 0x2d6e16b85ea96b3) (w 0x116a5aec42f08c9 0x2d340a34b5f8846 0x2d8621b8454969b 0x233a5b1c35b16b9)) (q (w 0xe125b2c303060a 0x1b74326438586c6 0x2da61e9835096cf 0xac25b5c1790f35) (w 0x7fc0d04b6d8476 0x91c58841f983f2 0x2dbe1dd84209623 0x2dc6207802b0e1d))) (q (q (w 0x2dce009800f08d1 0x16b25bac4c11255 0x198a5bbc04f009a 0x1c242074b79920a) (w 0x2df625f835096f7 0x11625bfc3ff06e9 0x2d125c0c439095a 0x7c417c4b45802e)) (q (w 0x188426084de9707 0x2e1e10d8328970b 0x1e625c4c9630ccd 0x1abc23f4b8b8d02) (w 0x2cdc3174b8d8f1e 0x2cde0eb81be8c5f 0x174c488c91104a5 0x17fa5c8c077171f))))) (q (q (q (q (w 0x109c2404b938c46 0x2e5e19d8454972b 0x94a5ccc34f16c1 0x11a25cdc069046a) (w 0x9da5cec42f06b6 0x2aa5cfc27503fa 0x164c3084ba18272 0x2e963a485a89747)) (q (w 0xa025d3c3cb081d 0xb942f54ba9851e 0x2eb65bc84ec9757 0xb0a5d7c3c70699) (w 0x44c5c24bb18622 0x2ece1ee84da970b 0x17fc0f88b85006e 0x2dc25c2c4c10bf6))) (q (q (w 0x17a417182e1079a 0xc2432b4b718bd6 0xcba5dac275173e 0x1c2a5dbc2e3028a) (w 0x290a5b3c40f16ce 0x26643b34b7996f2 0x18f25ddca451773 0x7ec0de4bbd82c6)) (q (w 0x2f0609984dc977f 0x1b12573cae70b4d 0xb7c55146c585a6 0xb225e2c2311787) (w 0x209a5e3c2c503c6 0x23fc3634bc982c6 0xb1a5e5c27511ff 0x1d2c27c4bcd83ca)))) (q (q (q (w 0x2f4636886c6979f 0x19925e9c4990be5 0x1d042764bd5885a 0x107c2724bd78f2a) (w 0x1dc38c844897b3 0xf842fd4bdb884a 0x9d25eecab9006e 0x2f725efc30117a2)) (q (w 0xda5eec2f105e6 0x233a5f0c2f505ee 0xdea5f1c36506ce 0xc8c13c4be587f6) (w 0x19ec26681a10176 0x2804391872712fe 0x5e404b8363002e 0xcc018856097cf))) (q (q (w 0x2fa604282628ac3 0x5942774beb8536 0x2fbe09b860a97db 0x4ec18d4bf1829a) (w 0x2fd6322878e97e7 0x2fde1a5834311d9 0x148c2f14bf980f2 0x18f4371832897f7)) (q (w 0x29225fec1630442 0x28ee21280771476 0x94a37ac2210de9 0x8840ce472d8e5a) (w 0x300614e85e097ff 0x1b82601c163125d 0x8843c987918f22 0x1a240b3479385a6)))))) (q (q (q (q (q (w 0x182a603cb21180b 0xc543054c0985fe 0x30360b186e49817 0x231a607c43f0da1) (w 0x7342a24c11885a 0x305616b8ae49827 0x305e10d8aed0b51 0xbfc60cc6170c15)) (q (w 0x4140808a369837 0x3fc07d8a36983b 0x290260fcc1d0656 0x181a610c3cb079a) (w 0x3f41944c238c2e 0x159c53040fd865a 0x30960bc89f694c3 0xeca613c4cd04ed))) (q (q (w 0xfce1f98c298666 0x295a615c4a50bd1 0x18dc36b4c2d86c6 0x30be21c845c8daf) (w 0x30c62e98a5108d1 0x2f3a619c3ff0a21 0x26f41294bcf82f2 0x1dc38c89ee937b)) (q (w 0x30d630d860a8e33 0x182261bc79513c1 0xb7c5c84c398c2e 0x30ee1a186309723) (w 0x2ba61ec5190bc5 0xc044fa4c3f826a 0x310630e860693eb 0xc7a597c2dd165d)))) (q (q (q (w 0x18ec3704c438426 0x3116038865c8c77 0x280e16d8a0304a1 0x311e213849d088d) (w 0x3022624c49d0bd9 0xbbc1334c098c36 0x313604b8b349897 0x18323c8c7910651)) (q (w 0x10ac3684c4f8c3a 0xac2629c23918a3 0xca262ac23b060a 0x5f262bc1fd03ee) (w 0x159c2d44c598d2a 0x317624c85e898b7 0x2b1a62fc97b0dc1 0x138a630c22105be))) (q (q (w 0xc443084c63829a 0x319e19e844898cb 0x31a630885b30c15 0x1842635c2070455) (w 0x10942344c6d8b1e 0x31c631085fa98df 0x31ce1de857b0a85 0xe1a63ac6150c15)) (q (w 0xcfc2784c7786ba 0xb9c039825698f3 0xb341198aa298f7 0x51403a81069547) (w 0x31de00b8c76820f 0x173c3c2876b1489 0x31fe4cc8a4298fb 0x13b25a2c3631689))))) (q (q (q (q (w 0x5840ce4c818686 0x134459a4c83843a 0x3841828130990b 0x321604a8c848263) (w 0x95a5decbbd0f29 0x1772643c2db02ca 0x25846014c898c42 0x4e405649618692)) (q (w 0x322e17085ea9807 0x2582646c0a90505 0x323e212896180ee 0x23b2648c097016d) (w 0x49405b4c9382c2 0x23b264ac09508ce 0x14541d14c978dba 0xd0c4754c99883e))) (q (q (w 0x185c2fd4c9b8696 0x327e30b85fe993b 0x328627385890a21 0x2852651c10f01e1) (w 0x4340774a158982 0x329e0f4822a994b 0x2b72654c3e106a1 0xcc45ae48df91be)) (q (w 0x32ae10f865896bb 0x2dae4478b6b10b5 0x9d40bc80971005 0x20da656cb6b04e6) (w 0x45c0444caf8ace 0xea45f283a49963 0x32ce09e80ac97cb 0x172c65ac281050a)))) (q (q (q (w 0x32e61188272996f 0x18c252bc23114ad 0x282c4294cbb98a6 0x62c2854a0b90ce) (w 0x32f620f84da8317 0x17fa65fc74109e1 0x231a660c8d905ee 0xbcc4cb4cc3884e)) (q (w 0x17f2662c5ff0bf6 0x131c55b899705e2 0x10cc58f4cc7998a 0xf8c08d8036963f) (w 0xa6414d801c9993 0x333628c895a9997 0xc4c667c5910c21 0x7bc479855c99a3))) (q (q (w 0x1d8a2aec4eb0a72 0x7c401b47638c72 0xbac176803691e7 0x3356120826119a7) (w 0x994130811711e5 0x335e0e7854891e7 0x2102566c2ef1599 0xdec1d34cd985a6)) (q (w 0x3376042845899b7 0x34a66fc2410b99 0xb426e4ce1815e 0x240a016c05700a6) (w 0x2352029c6d10d8e 0x13da02bc9050f2e 0x12742f44ce38e9a 0x339e19d84ec99cb))))))) (q (q (q (q (q (q (w 0xcaa674c4a10bd1 0x6941414ceb8286 0x6942954ced8512 0x28b2677c5110a12) (w 0x299c1944a2d80ee 0xfb41fb85a694cf 0x33ce170832899e3 0x1cca50bc5cb142d)) (q (w 0xb4c5724733802e 0xfd61fb83f499eb 0x134a1fbc2e115c9 0x235239cc6390e72) (w 0x10944b64cf7977a 0x33ee10f85a899f3 0x32aa67ec21b0b51 0xa542f14cab8436))) (q (q (w 0xb8c25385ec99ff 0x340e09584669a03 0x341616f823104a5 0x17ea683c0ff0655) (w 0x57c130454d8a9a 0x17ac2778d098596 0x2ea611f8ba89a17 0x1932686c2950159)) (q (w 0x26642764d0f85c2 0x344e0af86e49a23 0x5f268ac6d10e3d 0x1d8c2bb4a07940e) (w 0x345e11882768ec7 0x34663a386a517fd 0xa0268dc3011449 0x10ec23b4d1d830a)))) (q (q (q (w 0x99a68fc08f08ef 0x73c2a24d21810a 0xba636b82e89a47 0x2a7236bc2ef0c01) (w 0x2ca60b18b2912ae 0x1e52692c76b1531 0x2ef44f04d278c7a 0x1d466138750977b)) (q (w 0x214613c29704c9 0x34ae16986f49a53 0x2aba696c2d70e59 0xa341424d2f847e) (w 0xa02698c23f014e 0x1732699c2450622 0xb7c5354d35886e 0xb2c17f83289a6f))) (q (q (w 0x34e611f82630502 0x269a33dc67b0e35 0x634455471b805a 0xb402349a79046) (w 0xdda4d2c9a5008f 0x9145d84d3b87fe 0x2ebe1998bae9763 0x1de269ec4eb19ad)) (q (w 0xcdc1f8477989d2 0xfc60088b12866f 0x326a589c01317c5 0x246494be38012) (w 0x2d9e0278b669927 0x165e2cb80450b31 0x1666016810b006d 0x285a51dc2311475))))) (q (q (q (q (w 0x2a42384a17886e 0x34fe10880469937 0x181a5e1cbc31031 0x4f448e4d418c36) (w 0x351610381b29a87 0xe941d383d906a9 0x23fe47f8902874b 0x209443c8adb1015)) (q (w 0x3526109859a9a8f 0x181a6a5c5910c11 0xc5c6a54d4d8b1e 0x353e0aa82c89a97) (w 0x2a1a6a8c1890501 0x10a44774d538686 0xe441ca83e48853 0x20e465788348723))) (q (q (w 0x23be0b18a6a872b 0xb43058d430c0d 0x123c08780ee995f 0x4f418d4d55892e) (w 0x35660b188129aaf 0xf026adcbf50bd1 0x8dc41443d587aa 0x10945494d5d9056)) (q (w 0x35861b186fe9abf 0x25ec3514d638692 0x343e68788cc9acb 0x136a6b3c3490dfd) (w 0x16143034d698842 0x35b631a868e9ad7 0x195c3468205182d 0x17ca6b7c64b0c9e)))) (q (q (q (w 0x1dfc4bd82e31a0e 0xca22f9c7890c86 0x1a22683c2e1043e 0x13e40b3817d0d26) (w 0x87c3b5874f148a 0x13e42d4853103f6 0x1d3c3b585670dca 0x35c600d81ac83f7)) (q (w 0x1b426b9c237118d 0x4ec2484d75846e 0x35e61b6846e9aef 0x20aa6bdc0eb058d) (w 0x4440a64d7d85a6 0x360609c80ee9aff 0x19726c1c5950c21 0x1934316806f01ba))) (q (q (w 0x197628c850a81bb 0xdc25980e90921 0xefa6c2c02d0776 0x2a542354d8787fe) (w 0x17ea235c36315ba 0x2c9a54ac02d1982 0xb425d84bd17c2 0x362e1808a869b13)) (q (w 0xb425f84c3006d 0x67419082509b1b 0x239435286c304e6 0x58c278873d0e8e) (w 0x834308425182f2 0x22a6c7c3130586 0x36460558471086e 0x123c6c9c10f1b01)))))) (q (q (q (q (q (w 0x365621d849708ee 0x350c2854d978802 0xa1601682850a1a 0x350e01688d90a89) (w 0x9a2335c66b0d09 0xbea6ccc1f103de 0x36760f68d9b8236 0x334a6cfcbe904ca)) (q (w 0x18944c94cd3805a 0x247405584749b43 0xb43058607062a 0x11d41c984e29b47) (w 0x84c18d8d57026e 0x10821c9c60b0c0e 0xf6e26f84e307b6 0x99a6d2c9311421))) (q (q (w 0x2f842fe8da783de 0x18743054da9805a 0xb2408680f09b57 0x11c6c7820d1b5b) (w 0x2a4308846f0806 0x36be21b82451252 0x367e14680851b3d 0x11626d8c233118d)) (q (w 0x44c08a8be90b96 0x10dc22d4db3810a 0x12e425a80369b6b 0xdbc2874db7805a) (w 0x36e628a85810a1f 0xb1c161813b1945 0x23de01688f69947 0x23d246cc02d11b1)))) (q (q (q (w 0xb401b48f5805a 0x2476016891c806f 0x7200fc02d003d 0xb448c401d805a) (w 0x249601689249233 0x265a47cc02d11f1 0xb44e44997805a 0x273e01689ce9393)) (q (w 0x1542550c02d1541 0xb455b4551805a 0x2ae60168ab8956f 0x1dda3c6c02d0f19) (w 0xb455d4777805a 0x2e160168b849577 0x2f82593c02d164d 0xb45ee4be1805a))) (q (q (w 0x33160168cc497bb 0x3302663c02d198d 0xb466a4cc1805a 0x23ce01688f299ab) (w 0x3322665c02d1995 0xb42ae4cc9805a 0x15760e182c2805b 0x3c401b813b05e2)) (q (w 0x29f653e85ea9b77 0x99a663c623198d 0x327a150c2610542 0x70c55c889905de) (w 0x211c1188831086e 0x191444c856518ca 0x10dc2e8877d0846 0x36fe30a8cc49b7b))))) (q (q (q (q (w 0x1dfc3aa8dbd0a61 0x73c44881b70ba2 0x2645da4dbd886e 0x2e8c18888470472) (w 0x195c314811d008e 0x15ac27781db0c96 0x1f2c3d888930f06 0x1dfc3aa89990fc6)) (q (w 0x3104448877d11ca 0x12842b283af0762 0x17a429885350946 0x22646de88970bd6) (w 0x6dc0e481cf1122 0x25ec21b8439111a 0x1e0e2e8877f0eaa 0x57c279833b08bd))) (q (q (w 0x42c46a883104ce 0xb1c161813b01e2 0x17ac2f482cb0932 0x266421b84390b96) (w 0x1e0c2e8877f12f6 0x10e46518c9e9b7b 0x4846b74dc18b96 0x8c4129827501f6)) (q (w 0x20c4110821f078a 0xbc41958329006e 0x370416582f305de 0xc4c423804707ce) (w 0x1ec417f8311062a 0x267c4cc87e30f96 0x23943c2876b0efe 0x17443c486430efa)))) (q (q (q (w 0x224c3c18dbd112e 0x36f444b8c19086e 0xbc455c4783886e 0x36fe30a8dbf139e) (w 0x10dc6de88970f06 0x7c41eb85628f07 0x171c491854511ee 0x10dc3c188989b7b)) (q (w 0x37061d686588f07 0x370e17982f1006d 0x37162e5808704cd 0x371e17f860b1131) (w 0x172c0b682f504cd 0x372e0c9888e9b93 0x216c6e6c4231b61 0x2e4a6e7c4370f06))) (q (q (w 0x132c6e7883117c2 0x10dc50a8557132e 0x1bd469c88469b9f 0x884165825b04be) (w 0x22643c48643193e 0x224c3c1885b0ba2 0x5b455c814f1b9e 0x34e621b816b1032)) (q (w 0x34e4418893f13e5 0x10dc3c1885b02be 0x9940428cb6927f 0x88442388190516) (w 0x306c1578329046e 0x171c2e5815d036e 0x113c64f4c1b886e 0x172c60d82cb04ce))))))))) (q (q (q (q (q (q (q (q (w 0x372a60dc43710b6 0x191411b884703f6 0x113c30088d91122 0x172c2118dc504ce) (w 0x306c3aa877d0f0a 0x1dfc35887890c86 0x216c6e688310ba2 0x10dc6e78893127e)) (q (w 0x61440c41fb8f06 0x299c3cd8221108e 0x224c42d86171b8e 0x306c0fd82cb02e6) (w 0x1ac43b588e50c86 0x1dfc3c2877d0f12 0x24fc6e688310ba2 0x1e0c42d8dcf1126))) (q (q (w 0x6dc0ae41fb886e 0x10dc0fd8898927f 0x306e2608c9c83f7 0x225a0e5c1cb008d) (w 0x216c0fd8d3999ea 0xe820fdc4370f06 0x2c1c2864783803a 0x155c5f04b078a16)) (q (w 0x371e2ff85fb0aaf 0x360a6e5c16b04c1 0x78c0e84dcd862e 0x290c4ab87289b9f) (w 0x17ec2648be08e53 0x14745584dd18bfa 0x273c2ab8dd09ba7 0x37560c28cb68aaf)))) (q (q (q (w 0x375e29182930bc5 0x152a64fc4c1193d 0x7946514dd982aa 0x376e17885cb0bfa) (w 0x123c07583bb006d 0x377e21c89d11bbb 0x7ca6eecddd0921 0x7ca2ddc5bb0b6e)) (q (w 0xef42dd822d0ab6 0x114021803701e2 0x120e24e84828b77 0x11a6f0c4251861) (w 0xa026f1c5930b2a 0x26926f2c195062e 0x2e20cac50b032a 0x265600b85d9132a))) (q (q (w 0x354611f828b1aa1 0x6cc0d881e70455 0xac424c8b3a9bcf 0x164c57c4b3b9302) (w 0x37a60c984e9008e 0x2b026f5c221158d 0x193a6f6c23f0516 0x7ac1144def8d1a)) (q (w 0x11a6f8c5c10b7a 0x11a2c1c5810b06 0x2d1a6f9c58d0b16 0x81c2df4b47828a) (w 0x37de0548de29beb 0xa1e18c80a3050d 0x146c287c5930a1d 0xa1e14882869bf3))))) (q (q (q (q (w 0x1cde22d87370111 0x182c30383191239 0xac26fdc0a708ea 0xb5c5ad8b8b9716) (w 0x37fe18c80469bfb 0x26ac3058e01862e 0xc5c18c8de89c07 0x18446fb8abe9c0b)) (q (w 0x2eec5214e059c0a 0x381e18c86109777 0x2c123fcc0770ff1 0x2146da4b0581be) (w 0x1b6e36d830a9c13 0xdcc705c0a5008d 0x9a2706c46f08e2 0xf7c55c8be102de))) (q (q (w 0x9a6704808508b2 0x1912707c1fb19b9 0x90c1334e118476 0x312e1208c4a9c27) (w 0x385617a85590bf9 0x2d2422684290889 0xd244cc895d141a 0x11362b984f88853)) (q (w 0x1d543a54e1782ee 0x22b424e889a9c33 0x3876107831e9c37 0x387e09e81390591) (w 0x15446bdccd31af5 0x388612085450a9e 0x9ca711c3e30a85 0xf3410c4e2591a2)))) (q (q (q (w 0x165c1de8d3c9c4f 0x136c09b8605008e 0x2b1a714c21309ba 0x22e445f82df0ace) (w 0x27a441d88ab1166 0x13a40a981f3042e 0x13746bf8599010a 0x10e45c082c10b9a)) (q (w 0xef41fc89d313a2 0x924021833b076e 0xf641c784049c57 0x123c21c835506a6) (w 0x38ae3028e2b1c5b 0x1494717c39909b5 0x274a715ce2b1356 0x38ac15d849313a2))) (q (q (w 0x1416282815c9c57 0x1802718c4390b99 0x1802719c4930576 0x38cc1db8e359b86) (w 0x38b428b8e289c67 0xd544e9835307b2 0x38de7198e2b1c53 0xd4430385230b75)) (q (w 0x17341db840102a6 0xb0415d80eb091e 0x92471b89d10872 0x22a715ce331c56) (w 0x9841338e33852e 0x38e631384da9c6f 0x24143c285cf1181 0x38f627485cc9c77)))))) (q (q (q (q (q (w 0xcec71dce3b09d9 0x1012715ce2b1c7f 0x38aa720cd3d0b2e 0x65c0ae4e299c52) (w 0x11411681f29c87 0x20fc5e288549c8b 0x8c41284bc5904e 0x2094429883d04a3)) (q (w 0x28fc7224e47915a 0xedc1a880370a46 0xaec07582c1091e 0x38ac714843913a2) (w 0xa646e54e298492 0x209c606883e9b97 0x16147164e2b9182 0x16ce2d984da9c8b))) (q (q (w 0x274c1aa83d91c5a 0x173c4554e2d9c52 0x392e30e84da9c93 0x38aa722ce4507f2) (w 0x148426d85bb02da 0xedc1fc8351006e 0x3ac1608439091e 0x274415d86011c8a)) (q (w 0x123a2ddce291c5a 0x38ae1a883d30872 0x38b471485bb0a3a 0x38a607784928b77) (w 0xd544e98e2d8066 0x2162722c5bb0086 0x224a726c85b084a 0x232727c885084a)))) (q (q (q (w 0x44606880d30222 0x20c441b8add1059 0x42c22c4e51906a 0x10c729c9d101de) (w 0x16ee72284390b76 0x226445789b510f5 0x395608580ee9c8b 0x124a72bc317008d)) (q (w 0x25444604e598276 0x159c1698ac69cb7 0x21a445b88bd0442 0x397641388c3115e) (w 0xd544e98e591c59 0x84c10585449c5b 0x1cf449888f09cbf 0x22f442a84ed02f2))) (q (q (w 0x147441388af116e 0x1de40af8e5b0a46 0x84c189830d02ba 0xb042e380470e36) (w 0x924249848f01da 0x274c1a9838f1a7a 0x38b671685bb0676 0xc4c72dc315008d)) (q (w 0x398e0e4815c9cc3 0x38b4729c4391ca5 0x4ec4e84e658082 0x225c46f88ba9ccf) (w 0x39a643c88b5115a 0x2254404809708d5 0x22ac43b88b310a2 0x3994023446b9172))))) (q (q (q (q (w 0x39962dd8e2d1cce 0x38fa735c2491c79 0x16ec73380470626 0x142736ce651c5a) (w 0xf641a840518bb6 0x7ca737c51d0b7e 0x14a41a7803702da 0x38f40288e6f1b96)) (q (w 0x15e02b84ec9cdf 0x39b473788c3107e 0x81c10582130676 0x180421c80eb0492) (w 0x11c18989d10576 0x39942dd8e2d1cce 0xe3e1c783528b77 0x38b6019803505f5))) (q (q (w 0xd5e1cc83d906ad 0x21e2732c8c90d45 0x1e5c3514e6793da 0x2eb44828e4d1cdb) (w 0x24c456e4e6f89da 0x2264457887b0e7a 0x39c645b88bd09da 0x98a739c17911e1)) (q (w 0x27a44324e75852e 0x39e616f8bfc9cef 0x20ea73dcb01091d 0x39f643288bf16b6) (w 0x9926accd591055 0x2da42474e7f847e 0x3a0e022831a9d03 0x1cbe41e82330e5d)))) (q (q (q (w 0x296a742c2331469 0x143d14a5b8466 0x211c5b58818800b 0x22bc46f88988f47) (w 0x2dae45b887b117a 0x2e9611085671749 0x20fc2e882331221 0x334c133491190d2)) (q (w 0x3a2611b8bac9d0f 0x22fa745c9c70b75 0x360424b4e8d93b6 0x37d61098df49d1f) (w 0x16ee2dd84ad1d15 0x22b445f88e71049 0x39fa473c86710a6 0x318441d4e8b851a))) (q (q (w 0x181a748c8231172 0x394441c4e938426 0x216c04b87fa9ca3 0x46408d82669d2b) (w 0x29041198b888233 0x219444a883b084a 0x12cc01b411b910e 0x3a5e09e80469713)) (q (w 0x15142a483bd0b3d 0x3a6e72f81c71d33 0x2bd2743c2411d0d 0x24743034af58b1e) (w 0x9242e64e9d95e6 0x3a860e385489d3f 0x3a8e1ef84ad06a9 0x2da41a883df091d))))))) (q (q (q (q (q (q (w 0x214c18088e69d4b 0x58c41e48e790ce 0x3aa64ed88c29d4f 0x30fe06a8c3f01a1) (w 0x2f062498bc101dd 0x3aae140818f008d 0x214a6aecaab1ab9 0x7142a44ead8602)) (q (w 0x72c2a24eaf89d6 0x100458041cb89d6 0x3ace1218e3c9d63 0x123a75ac16f04c1) (w 0x2b2758c6111d62 0x62414082890522 0x23264648b5a9d6f 0x2f0275cceb7008d))) (q (q (w 0xd541ab89d30066 0x20d275dc439138e 0x167a75ec85f16b6 0x5a40ae4ebf8082) (w 0x3b060998e5282d3 0x12441cc89d309ba 0x3aec7518ea5091e 0x3aee3bc80469d47)) (q (w 0x25b2761c23710a1 0x213a4b6c9370206 0x37bc0b34ec58602 0x22e436288509bdf) (w 0x3b1e43288231156 0xa22764c5cb0ef5 0x3b362e58ecb831e 0x216c42383010f45)))) (q (q (q (w 0x213446f88468f47 0x3b3e421884f1096 0x71424980e9006d 0x3b3402341c58a82) (w 0x7c15181ac9da3 0x8fc14582609da7 0x3b5e04184589dab 0x3b66249813309c1)) (q (w 0x124a5a0cb411115 0x1a8c4614edb8272 0x2c0c4344edd90d2 0x3b7e6bf84de9607) (w 0xe2a770c06704cd 0x304144479f8f3e 0x91c2e64ee38502 0x3b9e21d848e9dcb))) (q (q (w 0x3ba616982df1055 0x17b416989e11055 0x3bb60bc8aa89dd7 0x22a777c37708e9) (w 0x3bc613382610536 0x3bce40b8aa3105d 0x8fc1478a3f1cfd 0x20743828834947f)) (q (w 0x3bde2ed84da9deb 0x22f441386c510a9 0x395277cc869115e 0x2a8c41f4efb8086) (w 0x3be44614efd904e 0x3b6e76d80ac9df3 0x11a767cecf10a1 0x124c6c18eff81da))))) (q (q (q (q (w 0x3b240234f019746 0x398c0234f039d76 0x22dc2b38dea9cc7 0x230c45788bd104e) (w 0x1e1427c8e489e0b 0x13b439e89051262 0x3b2411581ad02e6 0x5ac14b85650b8e)) (q (w 0x13740768611029a 0x124a115c48f0926 0x8ac71d4e4981da 0xcc1ab833b0a4e) (w 0xd4c1cd8355006a 0x8ae75185bb13a6 0x8ac1ab8e4b1c75 0x3c0471f422b8676))) (q (q (w 0x8ac75185bb13a6 0xe6e0aa85108457 0x72416182cb1e09 0x34f42cb8405008e) (w 0x1b5c1208c351c92 0x8ac28e85230a2e 0x274c1a98357071e 0x398a115cea30b76)) (q (w 0x8aa783c0470306 0x157401b422b938e 0x21c120834f19a6 0x10e4752843908b2) (w 0x3c262dd8ea30456 0x3a1a785c7970bd5 0x114c6db8cd315ae 0x9041158f0907be)))) (q (q (q (w 0xb22115cea30b76 0x171c7834453839e 0x1d542984ad78b96 0x3c2615f84929e0f) (w 0x172c2e3850302ba 0x101415f85049e1b 0x3c342e585c70926 0x3a8c2dd8f008a0b)) (q (w 0xd5c71c843913a6 0x38e621c83530a2a 0x39242e385051e05 0x146c0b88e390c02) (w 0xd5c1a98ea30456 0xd5401a838f13a6 0x15c41d45058872 0x15e19d89e9117e))) (q (q (w 0x7240c181a70429 0x3924202804715ae 0x8ac02b41a78b2e 0x2b5e753882480af) (w 0x16ec0d38c9d00ad 0x10e41c789d306ae 0x69e28285271d46 0x171c0d38f090a91)) (q (w 0x15c300843913a6 0x3a8c02b8cc71d46 0x69e28b835280af 0x171c0ab8e411cc5) (w 0x8c453045058b96 0x298645e882710aa 0x226442a8be71019 0x38e6457882710f6)))))) (q (q (q (q (q (w 0x390602b85bb1869 0xbf416280ed0a09 0xd5c2e58ea30b76 0x1474019838f13a6) (w 0x8ac1a9852302e2 0x69c7208355006a 0x21521abc43900ae 0xe3e413883f04a2)) (q (w 0x15e02b8c7106ad 0x11a1abc1c302b9 0x13a473185058322 0x3b41644c718492) (w 0x73c753c0471c83 0x3ac01b4f018492 0x3c0e247849107a6 0x3ac2784ca29117d))) (q (q (w 0x27a2758c0570b76 0x6ac0ae4f0d8676 0x38fa0d5c1850502 0x28a44614e3f9d62) (w 0x3c3e07582fc9d63 0x13ac3c6877b008d 0xb0a788c2bd03da 0xef42dd8f110492)) (q (w 0x71c24880ed091e 0x3c4675180571bba 0x9242294e3f9c7e 0x2b3e1248ace88a7) (w 0x16ec78182490ab9 0x390a2aec0571d46 0x28a47234e438fda 0x390c65881591dc6)))) (q (q (q (w 0x3a944e9852308b2 0x38f417881ed008a 0x3c0c15e8b01057e 0x1574165848f0922) (w 0x8ac2dd833b1e22 0x15e71f80571d46 0x3ac2115c42513c9 0xaf643488c305a6)) (q (w 0x3b6a2aeca451049 0x12b402b45bb852a 0x21c4776884293cb 0x3bb271fc857102a) (w 0x21a4739890d921a 0x22bc41388b710aa 0x3ab675688669d47 0x2112758c4190809))) (q (q (w 0x3bc276dc81702f2 0x38e2771ccd30482 0x12245e34f119682 0x4d41ed4f138b96) (w 0x20ea78bc0431e2b 0x27941aa4f1985be 0xbf202bc05707be 0x18c435449e583da)) (q (w 0x3c7634b81809e37 0x2e2278fc4ad08a9 0x397c56f4b89895e 0x304e2be8c1295bf) (w 0x123a72fc4251505 0x22ea790c4990756 0x1ab2791c8b514da 0x85477f46e78dce))))) (q (q (q (q (w 0x11a10ac2490592 0x183277fc30f061a 0xd8c44b4f258b0a 0x14f41634f2790f2) (w 0x37766ee84930b96 0x3ca621c84ad19b9 0x1042795c12f07e1 0x10461c383890796)) (q (w 0x3cb609681250175 0x104631c870f0821 0x63e0aa818f1d31 0x2c4a74cc2d31bd5) (w 0x10c5524f2f8122 0x213c58488109e63 0x3cd62568cbc9e67 0x4cc79bc1090299))) (q (q (w 0x26644bd8d0a9e73 0x12c43118dc69a17 0x129c60e85ec9e77 0x3cf604784748bdb) (w 0x33ca78fc4391e3d 0xeec1f2421d843a 0x3cfe25783e499e7 0x18027a0ca0d1111)) (q (w 0xfac27b4f4397c2 0x12c026832c9e8b 0x3d2611d8b129e8f 0x1e326dbcdb71bbd) (w 0x3c7a3c6c4eb0492 0x2f842ff4ddf80ae 0x171c2438ea09e97 0x15940b989f69d43)))) (q (q (q (w 0x9046bd80369e9b 0x35ec1dd85489af7 0x3d461dd8d3c9e9f 0x2e246ee811309c1) (w 0x15f40e54ddd81d6 0x31ce2758c73008e 0x11527a9c2971011 0xd8c1c44f558872)) (q (w 0x12602780490fc6 0x12b47738b691e3d 0x34761238d1c8713 0x14c27abc2cd0651) (w 0x4344e84f59977e 0x12dc4e785fb132e 0x3d7636382729eb7 0x1aea7afc067146d))) (q (q (w 0xeac44a852f1c32 0x10e4455848f0712 0x19127b0c877095a 0x82c1624f638466) (w 0x13c44ab8a6a8417 0x3d9612482c692af 0x3d9e46189d71181 0x3d9a7b4c98b1181)) (q (w 0x15446394f6b8932 0x2b3c163813b01d6 0xeca639c1cf0492 0x6f429885350ae2) (w 0x129445b8e3b0686 0x27ac43d4f6d9186 0x222c4608f6f8a42 0x1e143a78e169ee3)))))))) (q (q (q (q (q (q (q (w 0x230441385d11eda 0x1c047b88f6d916e 0x222c252864b0d4e 0xa9c3de87f308f2) (w 0x15c78f8f671186 0x4141708757115e 0x3da43ca88c30bd6 0x3dbc7b64f719ece)) (q (w 0x129432586a70e02 0xb8446087bd0fe6 0x3db646185eb020a 0x99c042814d09c1) (w 0x3b41eb803703de 0x222c21c89d1091e 0x16dc2dc85611eda 0x235441f82411ee2))) (q (q (w 0x11e41538c731ece 0x1e547b587571186 0x21a22dbc8af1ed2 0x1e5446185b70d46) (w 0x4dc27045b79ed2 0x284e50988c298e7 0x16da1abc24906ad 0x16de7b487951426)) (q (w 0x284e2db86231461 0x16da7b3ccc70b6d 0x11042144f3b9e76 0x1f643de87f30da2) (w 0x21ec44588690466 0x20fc2e8877f0a42 0x26646738bed185e 0x2e3c413877f00ce)))) (q (q (q (w 0x20fc1198b2b0ba2 0x21a416588c11e76 0x16dc5098f670962 0x54c0a88f4e8853) (w 0x16de2a78f508883 0x284e5908e110c51 0x2a842fd4b2b8c96 0x3cee20d84da9c23)) (q (w 0x3d9e3fd89811015 0x12b421c8e2f08a9 0x3dae275815c9ed3 0x12aa7b6c1cf02b9) (w 0x13c2255c02b0e62 0x303c10c4731849e 0x17a4173824d079e 0x20fc0b2897b0bd6))) (q (q (w 0x34041708dee981f 0x3cb27b7c97b0bd6 0x198432384d30032 0x3dba323c64b0c9a) (w 0x189c7b4888b141a 0x1fcc29285270332 0x1dfc4cc84ef0f7a 0x303c12588c30852)) (q (w 0x1dfc4cc84ed09de 0x230c3de87f308f2 0x36da607c8c10b9e 0x362454a4db78dd2) (w 0x3cb620d8cf29b13 0x124c275853d02b9 0x98413381a50216 0x6960198f4305ee))))) (q (q (q (q (w 0x2364300453d8486 0x7b40f481ac9ed3 0x3dce0c281ac9ee3 0x12ee25d8dc30bf9) (w 0x13b27bac9f913a1 0x17fa7bbc4ef17c6 0x3de646c84bd11ee 0x12c402b8f2d1c69)) (q (w 0x3df620d83a09ef7 0x3dda7bfc121028d 0xb34598891100e2 0x1f643f98f7b10d2) (w 0x267c4cc8f1f1116 0x3d0c41f85d30efe 0x3cb625880571e5a 0x244643482cd1221))) (q (q (w 0x149c372815f0a79 0x230479688d90962 0x14f660784290a4a 0x222c7bb823518a1) (w 0x1dfc4cc8ce71e3e 0x3d429e883f0ba6 0x303c2928f2d11b2 0x10a446087d90fe6)) (q (w 0x14bc4c587568a7b 0xf94628c3ab1317 0x159c2588f430836 0x27fc1b44f2d916e) (w 0x1a4c378865702fa 0xfae1f5840f0e12 0x23942d48a6d0436 0xd2c1a1876b0e9e)))) (q (q (q (w 0x27dc57387850efa 0x3cb441f85d313d2 0xdf402b8f1f1116 0x22dc2b387d90fe6) (w 0x1b940af8e368de3 0x3cb655e82ef0482 0x8ec4a387030765 0x1b443a7871d0eea)) (q (w 0x1dfc3c2877d0eaa 0x38ec2e7834b0686 0x1f643de88991682 0xece44588af1182) (w 0x21a41d98c511dcd 0x12c446084791e5a 0x22f445788b70ace 0xecc7868f1e8767))) (q (q (w 0xcc41f543b39182 0x23942d48a6d0436 0x1df41e5876b0e9e 0x27a44fb8ae70f0a) (w 0x1bc41d9883f0ba6 0x66429e88b70ace 0x303c292837d0a4e 0x22f446087d90fe6)) (q (w 0x2f8a1d9c8af0852 0x7dc2d443eb80e2 0x1d3c3b5856f09f2 0x10a62bc8c4083ef) (w 0x181a29ec61d0765 0x395461746f18af2 0x2f8e09e84708eeb 0x181c63485871bfd)))))) (q (q (q (q (q (w 0x161c18b8608981f 0x38ee2c3804698a3 0x182c3038be31ad6 0x16d47254f2d8876) (w 0x25ec2f484990c0e 0xecc29e85cf0efe 0x225c51c86ba9ef7 0x1d3c7bd88ad10f2)) (q (w 0x14f479685cf0f0a 0x107c7254f7b8766 0x239c6b58c0e9f03 0x14847c0849913ae) (w 0x303e29e83b31ef6 0x244e30385b11225 0x1142c2831b0c19 0x1aec4354f7b8086))) (q (q (w 0x3d8a7c0c88110fa 0x21ac436882d084a 0x303c25889129f07 0x2342607c3b30a7a) (w 0x3e16368842f0862 0x3e1e27d826f0c89 0x1c0429883f30a69 0x76c161864b036e)) (q (w 0x2c1e782cb020a 0x17a427685eb09de 0x35ac71d860687e7 0x14f46078c69062a) (w 0x35ac02347018766 0x196604f8658981f 0x76c0828f6f0431 0x1243ef4f6f879e)))) (q (q (q (w 0x26e47b740498fca 0x26642f584ef09da 0xc5c60747df92f6 0x3bb44284f898632) (w 0x22cc51c8f609f17 0x18743808f350de2 0x1e542f54f618766 0x214411b8f8d8cca)) (q (w 0x109463482d31f12 0x3cb444a8f61110e 0x22fc43283b30c3a 0x251c6a94f618e02) (w 0x1fac3ea87b90236 0x1b443a5871f0d8e 0x221c2128865046e 0x23e470a88ab112a))) (q (q (w 0x3cb47ad89130932 0x18547c4885105fe 0x31a43808f610766 0xef46db411b8766) (w 0x11c29e8d6a8e03 0xecc08d8313062a 0x14f667187948237 0x26644bd875507e5)) (q (w 0xecc08d8c6887e7 0x1dd63ba89d08237 0x2744617813b1ca9 0x274611f8d9e9227) (w 0x3ba671c1370635 0x22aa6a9c1330212 0x12b446b4d9f9f16 0x27bc41e4db78872))))) (q (q (q (q (w 0x3d9c2f48889112e 0x173c3bf895d12f6 0x163c27585429e5b 0x3cb22a1c3bd0766) (w 0x7c40f780cd04ce 0x12cc26b8d811caa 0x235c24b84991712 0xc6c12383bd0b8e)) (q (w 0x38a2796c0450086 0x3cb27b0c03307c6 0x105457a839706da 0x1cac3088db70a4a) (w 0x46c02185431ec2 0xe5e1d983bd0b1e 0x25bc22bce5508ad 0x10c2a1c439095a))) (q (q (w 0x46c1cb855b00ae 0x214c212876e95eb 0x1dbe4338889112e 0x218a6dbc43b1af1) (w 0x14bc2b38f2d8d46 0x25ec3aa85eb155a 0x17ac169885e9ecf 0x173c3bf897b1ece)) (q (w 0x2a3c2478f8b8756 0x29b41d589089f1f 0x1e143aa874f0a5e 0x22d42e785670efe) (w 0x1372484c8bb115a 0x10c2498e290212 0x2a3c7c58f91882a 0x149420a83971212)))) (q (q (q (w 0x2aac3ef49098236 0x74415481ab0fba 0x2ab401886d10a62 0x38a42e384230b96) (w 0x2a3c7c785e90bd6 0x114021819908f2 0x25ec20086050aca 0x24242e7877f0eaa)) (q (w 0x46c29383970766 0x5f434d870683a3 0x1a6e297826b1852 0x13b447881f71e82) (w 0x22ec45688b50ede 0x26643aa874f03a2 0x173c3bf87850efa 0x2bd46db89090aca))) (q (q (w 0x149423c83e7072e 0x74608d85270332 0x18421cbc4ad1ca5 0xe5e1cb87df8276) (w 0x12b424785391bbd 0x25bc1cb89098872 0x166c30843978766 0x25bc2a180410276)) (q (w 0xecc1cb855b00ae 0x388a1cbc1d10236 0x35d44274af58776 0x13b26dbce4f1aeb) (w 0x1f7427785eb1ede 0x17a446a897b1332 0x11e44dc86a312f6 0x388e3bf897b1332))))))) (q (q (q (q (q (q (w 0x394e09b813d01a5 0x3e2e47a81e305f5 0x33b2711c1991c45 0x3e3e02380a3047e) (w 0x173a7c9ccf510bd 0x388e08d85271c46 0x11c18b8a2510a5 0x159430882ff17c6)) (q (w 0x11c41ac808f09ee 0x1d3c456843b15e6 0x28963be88e50f0a 0x2a1a7cace071cad) (w 0x3e5442982371902 0x1f5c3dd861105fe 0xa2c3974a878fde 0xa1c123880b0502))) (q (q (w 0x320611b8d8a8e5f 0x1cbe2c8872f008d 0x166c6d88d511079 0x5cc64088530e5e) (w 0x181427b84f906ca 0x1f5c3dd8a870aca 0x109445688670fde 0x289444b8425128e)) (q (w 0x26643a788e50e3a 0x149c3bf87850efa 0x2224433811b03a2 0x388c45683b3072e) (w 0x365c02341d18b9e 0x84c21d8be3123a 0x1cbe1de872a872f 0x289630582131bfd)))) (q (q (q (w 0x36543b781f70d35 0x163c20088b509da 0x13e445d847907ce 0x1d3c2b284f706b2) (w 0x2a1e1cb860a8d37 0x38bc26f81330a85 0x38a2099c4ad12de 0x1dbc3be45438212)) (q (w 0x1a6c512876e97c7 0x1df44cc87551e82 0x2a1c2e7877f0f0a 0x4cc71188ad0c0e) (w 0x149c292819903a2 0x1ba2099c11b0766 0x361424741d1877a 0x2e247c8469b9712))) (q (q (w 0x7462c783bd03a2 0x215c42d88df10c1 0x166a374c85f10c6 0x166a543c0430082) (w 0x38b41e04d8b8802 0x365e14680ac9b2b 0x2caa711c16f1da9 0xf3c2764e2f8686)) (q (w 0x14fc7478cec9e83 0x47c35545c98b92 0x1aae194832b03ea 0x2acc02381c50355) (w 0x163c2fd86010c0a 0x18142ff41c58b22 0x124c074810d1d72 0x163c0e288d90a72))))) (q (q (q (q (w 0xa2c7c78dd4838b 0x14e464e4dd58876 0x308c6a984931d1f 0xecc30b84b109be) (w 0xd9c5364d538266 0x3e3e18b86109d73 0x283a741c0431d05 0x35243054a0f8602)) (q (w 0x352420084929f23 0x2a1c518860b194a 0x3e5630b84b11846 0x20827cbc6a70d11) (w 0x22a47ccc84f1dda 0x218c52288129f37 0x4cc6a98f949f3b 0x2b1a099c11b0766))) (q (q (w 0x21426a9c21b0ade 0xbfc047827d0d9a 0xecc30884710b9a 0x2cce59988949f3f) (w 0x221c59984eb1f3d 0xcec41d82331e3e 0x22fc24c85e90f2a 0xcd40318f1a9f3f)) (q (w 0xac41578665166e 0x1ee442882370602 0x13ac54080638faa 0x219429682d31aa6) (w 0x22ac45c874109de 0x1e3c3678f9f117e 0x12642f48e8d0f2a 0x4cc08d88bf10ca)))) (q (q (q (w 0x2a0672b8610866b 0xc045c54b379c0e 0x2e2e11b82d30d46 0x124406b8b3710a2) (w 0x21941d9833511ae 0x1caa19ac133117e 0x2bd62e3848715ea 0x2cdc72bcec30cc9)) (q (w 0x1a8c0e887951d1b 0x171c2118865117e 0x46c29283b3066a 0x308c1d941d18266) (w 0x1b4c15841d183a2 0x2740388bca866b 0x36411a8dfc9797 0x18e40018167060a))) (q (q (w 0x30a438386910056 0x1dcc1e5833307d2 0x1dac3ac84ef0b4e 0x3c246a9821f0e82) (w 0xb4c56387950f2e 0x1f543dc88bf0d46 0x22cc45585670fd6 0x37f63a987648d23)) (q (w 0x6640e88c230d21 0x219423c88b90a4e 0x7461d9811b0266 0x3b921f5c07907d5) (w 0x1a6c01885c98b92 0x16442c780470632 0x8cc41d469b8766 0x1a6c21d8dd51666)))))) (q (q (q (q (q (w 0x18c18c8909110e 0x1d0436784ef09da 0xb4c3ca878f1aa6 0x219445c88bf0d46) (w 0x14b4455811b0a4e 0xecc2c8858f008e 0x3062031c13303a2 0xe5e0e883b3072e)) (q (w 0x163c02383190b91 0x33b225ec4bd0b22 0x24c436f45c9848e 0x86c0bd832909f2) (w 0x267c598864e8d37 0xd0c1a5874b0c62 0x2f2c58986ff09ee 0x3d54180869b110e))) (q (q (w 0xdc02b885103a6 0x4e41dd85390b92 0x12442478d7701d2 0x15943f587d50f72) (w 0x16442c78047023a 0x3a641d82cd0466 0x214459889471add 0x13343a5873d0696)) (q (w 0x1da425e86690d86 0x17143688645175a 0x74c2128b330cce 0x3a425b88f9110e) (w 0x20ec1198397112a 0x22e43f587d50f72 0x46c293819910ca 0x163c023811d1156)))) (q (q (q (w 0x4cc0e883b30b22 0x3aba074c76d00c6 0xe5e47c84870aaa 0x26644cf8b311eed) (w 0x2f2c58984f70e96 0x71442883010d36 0x1ee441d8233059a 0x159443287eb0faa)) (q (w 0x16442c78047023a 0x1b2448141c5912a 0xab414b86d31012 0x6dc0aa80d7035a) (w 0x33cc2a48493073a 0x329c11b83010776 0x214402b8f430596 0x6946ea88d91c6e))) (q (q (w 0x7146c4816b0c0a 0x10ec4438895072e 0x3a42e385cb0872 0xecc2c7859100c6) (w 0x149c43288b91156 0x4cc0e8811b0a4a 0x18c7ca869080c7 0x219445c83b308f2)) (q (w 0x46c29381990266 0x3a604b827680c7 0xb4c5228ac30bdd 0x123c6c984968237) (w 0x23320d2c9c10267 0xd9c0bd890f01ba 0xd2c1a184f709f2 0x198c2e28bad0e9e))))) (q (q (q (q (w 0x138a0e2c237084a 0x186418d81d1826e 0x182c70085b50b0e 0x18c30c86071ad6) (w 0xe5e48f86a2855b 0xcc25783b71c51 0x34ec09943b38086 0x121e21d89c108de)) (q (w 0x21ec44583490579 0x18c156851d057b 0x11542dc8056855b 0xab421c84ad09b6) (w 0x32da156c0630c4a 0x57c4dd44bd829e 0xd24131826100ce 0x17be259808c8b93))) (q (q (w 0x297a25ec4bd1a5d 0x19a640c88310466 0x30fa348ca650e95 0x39fa34dc0850536) (w 0x1bfe0af86df80ce 0x2f3a47cce6513d9 0x2426410884f1b6e 0x2a641a188e9081d)) (q (w 0x1dac2768a0d0476 0x1e543cb87410cca 0x222c74c86a30ada 0x22f441387bd0fb2) (w 0xdf4434876d0846 0x205a474c2ad0a52 0x1fd4484490f9d32 0x29143a48a629213)))) (q (q (q (w 0x218c4098841123f 0x138c24c84071212 0x164418d813709be 0x186c4d086070aca) (w 0xab403188e9186a 0x24261a48e8891d3 0x21a444588f910f5 0x23e603188e90a46)) (q (w 0x21647c08a770d45 0x2b0e10f8ac694ef 0x2f3e42d8d6310ad 0x23a414c892d11f1) (w 0xab472e88e980c6 0x21ec1a48e7091f3 0x23e42918c3f9116 0x23e647482ad00c6))) (q (q (w 0x1e0e294873f0f05 0x1e0c653c2991259 0x2a1c6a4891d07fa 0x18c61a861b0c0e) (w 0x23a42ad805711f2 0x24345314783855a 0x20944d0885311d3 0x15946b188790a46)) (q (w 0x225c461861b0c0e 0x18c3c188671112 0x397421d876c8f07 0x21ea47cc783055a) (w 0x1e0a486c88b0692 0x18c47c8523090e 0x13ac6ca805091f3 0x4cc1b68caf0b9a)))))))))) (q (q (q (q (q (q (w 0x14a4238846f0486 0x14621d8063055a 0x18c0288523090d 0x1082028c78311f2) (w 0x1db23c1c3f907a2 0x156c6ef48f98872 0x163c6ff48f991f2 0x182c65bc6071a96)) (q (w 0x14415688f899db 0x23e62b388b680a3 0x225a679c233107d 0x35de44488791ac6) (w 0x21a26c4c0431d7d 0x148c15e4d939dfa 0x1e3c2f842bd80c6 0xaf40288d929b2b))) (q (q (w 0x222c6b3887a857b 0x3e0a6b3c8bd11f2 0x1e543c7874113da 0x3bcc42c4dd58d46) (w 0x20c41198bc29c53 0x176c18b8b109787 0x11bc1b68caf008e 0x10ec24384710152)) (q (w 0x37545e7448780c6 0x15946bb856514ee 0x208437b8838979f 0x203a6bbc8631c9e) (w 0x13bc27c82330336 0x1e543a0874d0cca 0x109416986a3158e 0x39e44154bc39786)))) (q (q (q (w 0x38a46bb8bc31026 0x2a8c41e4bc38aca 0x148c5e18867104a 0x186c17f8607179e) (w 0x1441568487186a 0x3502243c2bd00c6 0xd1c4754bcf8aca 0x34b402d80f9067e)) (q (w 0x2e2c3ca8e6f0c7a 0x20bc422886b11aa 0x35743d787e10f92 0x2f3c6b048eb9baa) (w 0x216442b8bcf8692 0x18c02888eb10b6 0x225a475c487057a 0x23ac4448879179e))) (q (q (w 0x2f0a475c2bd00c6 0x182c5e1c60705fe 0x2f3e03185230c36 0x20f40bc8b231415) (w 0x2f3c433882510a6 0xab403188eb0a46 0x1442438d5d057a 0x121e30d8cae80a3)) (q (w 0x23ae21d847108de 0x14603182bd00a2 0x10e42568e811e3d 0x25ba5e7c051057b) (w 0x3c7c1cc84dd1d82 0x1445e78399895a 0x3a625e7c8af00a3 0x207430d86070aca))))) (q (q (q (q (w 0x22a45e7806310be 0xab602888ad055a 0x2f3e0318bcf194e 0x21c4653c3491451) (w 0x18c44082ad0a46 0x22b45e7883505ae 0x38aa028c05110be 0x1442568f1f0732)) (q (w 0x29145dc84ee80a3 0xb5e31089a0855b 0x3d821ccc08b1b31 0x2f841eb83dd1db2) (w 0x18842588a310bf6 0x35de0288063179f 0x21ec4138b410c7d 0x44c26f463f907e))) (q (q (w 0x17ec0f882f91b33 0x35dc31084b11462 0x1382028c06300a2 0x44c552849307f2) (w 0xa3c6974063821a 0x3756522880e9aef 0x22a441c8b231f31 0x20b2591c82110c6)) (q (w 0x38a641788311abe 0x22a715c29d0bc5 0x292c3314e378216 0x286272ec4251497) (w 0x2f447764e658d92 0x2fd446a4e6f846e 0x39c602885dc97eb 0x4d40a64e798c4a)))) (q (q (q (w 0x1fec4b088569d03 0x101c1cf4eaf9026 0x13dc2d3833b06b2 0x1d043a6876b09da) (w 0x15943ca879714ee 0xb4c30d86070bd6 0x216444088851116 0x1a8a1cfce7900a2)) (q (w 0x357453bc6650f2a 0x256c77c4ebf884a 0x144738861b1d7e 0x17721cfc39f1cf2) (w 0xe7c44c8ebf8c36 0x2f0c61a439f80a2 0x17944d082931b26 0x364a5e1ce7900a2))) (q (q (w 0x364e2f18293051e 0x1441cf8bc30c36 0x286e11b8a1a873f 0x17944d082931de9) (w 0x179430d88ae8bcb 0x1af43648a1b1096 0x200c16985eb0f2a 0x1796028839f111e)) (q (w 0x212c6958e2b1039 0x33fc35187990c86 0x1442f2839f1152 0x2f5c351439f9cf2) (w 0x2f0e75f88688bcb 0x1e521cfc051073e 0x215435182371cca 0x144738861b1b26)))))) (q (q (q (q (w 0xe7c21d8471011e 0x2f5c243886897af 0xe7c21d846f08e2 0x121e6b18878873f) (w 0xe7c46180511d7d 0x2f5e7418610873f 0x124a6c9c29d0bbd 0x16b2732c4e11e6e)) (q (w 0x1dc47f45ad881e 0x2b6656c887c91ff 0x39e61298f630d71 0x7c4559806305f1) (w 0x12c45e78a310bf6 0x3b061eb855e80c7 0xe7e0288c89073d 0x15cc76cc17b09f1))) (q (q (w 0x3b962b688cc8ae7 0x3bce2b78c5709f1 0x30a2664c1f11991 0x171c76443c7878e) (w 0x1dde27587769853 0x35e2707c4611c1d 0x13a45194d79886e 0x372e1218dca9467)) (q (w 0x2862215c42b1889 0x8cc6964c458462 0x36be1888dae9a5b 0x398a134c43704d1) (w 0x73c0164e638492 0x36a601a8da8805b 0x3ada6dec1cf1b79 0x91c0d54eb78082)))) (q (w 0x301e0048c068357 0x3ca102c9b90409 0xc46ee40f39b76 0x2f067248bc09b77) (w 0x1e2a5b8c04f16e1 0x38f4721478b846e 0x2d9e4dc8b669bbb 0x64bc9b9192d)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1842008532686258180),(2,18791727109),(12,145140367032329),(14,11275534473),(15,13423018121),(16,13423149193),(21,15089778950057228369924),(22,71637525696214962730819757),(23,140754603040999),(27,13691617436),(31,14942214005766452543494),(35,13825851550),(36,1477307135977652241),(40,128108541468858),(41,3210102798083458220057),(42,16107577515),(43,129758010237125),(49,9445872513349918089402),(50,126033542186047456325828627),(61,10182836931263069331474),(62,10182981046451145187346),(63,10182981059645553156114),(80,10256777031044749778962),(110,39556270272408702373036961315482949481552035233796),(116,11437373169107428753433),(121,9335034398177932574875),(126,175926021586973),(131,130869614557032126341136409),(136,7822248248550601441416),(140,995395035397914781),(141,4612194985664594796585),(152,130869688371029469389119510),(153,986403780672569495),(163,1297054836638056472),(166,88521290514584),(171,104466222637223),(179,1315079681447624741),(180,8338730057169554972838),(190,1324087980348211239),(191,1324114368627277863),(192,732949363068065809792615391240),(197,8781695141208057569449),(199,5152326321881675633144492010692775),(202,71939646596776409353871518),(207,1333094629511577608),(209,1950085029682249736),(210,986406529988640954),(211,1121524415823773893),(213,8597200656330323738793),(226,149741357020438757873807484654788565581828),(229,1071986469458526366),(232,140751448563871),(234,163831125254187),(238,1914088669464338473),(251,233653805047855),(252,1333126515751460872),(253,117112149319766),(257,126941269622481847776002086),(258,13135396861812385611816),(261,6936818042713390014618),(266,589325654989379256912983703718),(268,230284051237417362433687814148),(270,1441220604396412969),(273,11216124826914795126824),(276,97318457409704),(277,12618036868861838139465),(278,131953275027624),(286,14351828127814722674706),(296,463908148705927209),(308,76472491149944878255120537),(322,574474002033287802400930152614),(323,9408663729243554046105),(336,614082641722238621718240624804),(342,62129789280292),(350,14698586312),(363,139104932520117),(364,208915598368813),(372,2515206976177037316018260806860804),(410,15495544278082228994074),(411,3763473600595984793604),(412,15532527845919515246659),(422,11953868503918762827842),(427,1017916331734122660),(432,1612349146651025481),(436,12027664488512367419458),(437,12027736546106405347394),(450,12101528030949210136644),(452,120410953392328),(453,12101424440460393652249),(455,9371765743543955284036),(456,71334740848004541286244489),(457,77380661344270783220236470),(458,8855491124149307170868),(459,24361541691),(460,71636677060415880300822680),(461,1071983720075411627),(463,1121522765751025850),(466,1044951675273003144),(473,120410416455866),(483,1486237360290619461),(490,128657693196491),(493,1153053459828244640),(501,25692219556204164505796614),(504,2089281327771039405301756061679620),(505,1032499423640322837179370520592),(506,1540292101295194191),(507,8389599277),(519,1513254010252525640),(520,54500619650197871383622213826284421126),(521,8707854108522142318788),(528,1080978823360118984),(532,17114734827),(533,130869356158494408572059667),(544,71335294313368899676373157),(550,1612347497383321638),(553,129205368479898),(555,66498779337643691248697499),(565,41210936227062727977212859578256916574),(571,120410953269398),(577,104576695492558151838416922),(579,76169705891857955673530453),(596,1387141124380139545),(597,307037240588836579333829165060),(605,9445872506202220093627),(606,64685353719230602424000664),(614,3547447),(642,127007418802334),(647,9408884439712907468966),(670,209464347910214),(673,66499000662538279508492443),(678,1153060609002922204),(680,132507057873052),(683,1153060609002741941),(685,138554573168874),(686,13577938637723626512494),(688,138554371817629),(697,1612347497383387183),(705,132507192058014),(715,1144046262788374758),(716,112161730027669),(726,911225422852347110679854514224),(729,1085498917473976528),(731,1085496717511073979),(733,616560638564835967172504641687),(738,28991701042),(740,56826302738956091120042057),(754,8389165115),(758,14021056788617881100317),(759,995415928400674965),(761,207266330951709),(769,1139543212715376828),(775,1153061708514181295),(788,1751936540138848260),(789,8389599285),(790,1769950938648330244),(791,1042464293176252539581551919108),(792,1787965337157812228),(793,1805979735667294212),(794,1823994134176776196),(795,14794631044877875544068),(796,15089787958356128956422),(797,176480005619765),(798,3448868),(799,628938225310642868455247413333),(800,14227791877),(801,3547457),(802,27716632626),(803,3122233650049114365149153300606994972699394052),(804,3252489),(805,14315015698961427202052),(806,14499483139698522718212),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,124824616366432827151122451),(811,14351918195407746891782),(812,118431225203044805401133884715480045895684),(813,14610172612439680614406),(814,9187550532427431878822),(815,127242468005662085500534803),(816,3187039),(817,28454830130),(818,28253503538),(819,28723265586),(820,529892744674518781038193770555),(821,2367765),(822,3252501),(826,3449113),(828,3514649),(829,2793753),(831,3514715),(832,3547451),(837,3219749),(838,3252517),(840,13245721627096366071844),(841,3186983),(843,3252519),(845,75263528436841002149552264),(847,3449129),(848,118210788769875),(849,25502392379),(850,3547433),(851,3186987),(853,53171269989662569628597167924030169106),(855,3383643),(856,3416379),(858,3285297),(859,3416411),(861,1612349146651091017),(862,3449141),(865,3547445),(866,4612194981814089474089),(868,3449143),(870,4612100383681657872406),(871,3383611),(872,27985068082),(874,3187007),(875,1139540462862295221),(876,3318087),(877,14905252970223303507998),(878,23891124265),(879,828762948898160661),(882,991268),(883,2711851),(884,594281949503896141948596985914),(885,2679109),(886,3252549),(887,3318085),(888,140754603090155),(889,3252551),(890,11806425146921314607145),(891,45083936596009),(893,3449161),(894,3481929),(895,828762948897120277),(896,71939757254719005989134523),(897,1490727761751359492),(898,169328750534697),(905,544986138151632969),(906,3449173),(908,27808503967444253712728089),(909,113262516822174),(910,3383639),(912,3449175),(914,136904701452472),(916,68723436593193),(917,76171182144862937689981130),(918,562982942327324692),(919,623994324130717185557332091084),(920,1603318854296428565),(921,10920981438528873594905),(923,959382182505644184),(924,28715308981086772334297094),(925,7859249836836194402440),(927,140754199945369),(928,3449189),(929,1071983720074371111),(932,3023207),(934,3449191),(935,3481959),(936,1616822506151526422),(937,3383659),(938,3416427),(940,3481963),(941,3187055),(943,15168323765),(945,274854729019061305799199555590),(949,3481969),(950,15772303541),(951,124830888998110492875997308),(952,13209012797537443446854),(953,1630365194696581194),(954,8117553797861740069022),(955,1085498367852109980),(956,130857387475119),(957,1076484567702298788),(960,3449209),(961,131955422748872),(965,1414163272303042586),(966,130857655845051),(968,68723637977136),(969,563012079788154921),(973,1396149973305188390),(974,28186746933),(975,13909205359683929710617),(976,828762948696719399),(977,93700237486280254487330902),(978,1040432681274720406),(980,118211393167510),(982,544975691784421384),(1007,140203705753755),(1014,124258908332215),(1016,544969643463589910),(1018,563012083211010128),(1020,6715299436706505596949),(1122,1044962122311188649),(1123,8120844338),(1124,196271214649397),(1125,22885146716),(1126,14462598659850004201478),(1127,193138595101778536932424335364),(1128,2089281327771555914135819929124868),(1129,127008023134409),(1130,25502392373),(1131,1058466873409683663),(1132,139104127639708),(1133,2761003),(1134,66527366266918),(1135,4464621031426389368905),(1136,2809977),(1137,2916517),(1138,3383607),(1139,76171477256712379035877500),(1140,495452587819458601),(1141,140204444442839),(1142,188186834870841032338734891012),(1143,1387141674270367785),(1144,1612350796187099174),(1145,8744675526429528965284),(1146,8781708649255677542556),(1147,1139541013624758459),(1148,1144042955796766823),(1149,1878051627853299732),(1150,129208120131762),(1151,215427258796989490060163694617),(1152,11437445230550093021225),(1153,11437373172956055093273),(1154,3481957),(1155,50033483915314),(1156,382851053202661431),(1157,140203705983135),(1158,139652205445189),(1159,64079267108596195879714875),(1160,9371783757939310239764),(1161,8117553797861740110010),(1162,140204713058511),(1163,140754468577483),(1164,130305752391836),(1165,140204444623086),(1166,131404995747998),(1167,508967237945057321),(1168,136904701427881),(1169,130857655943355),(1170,1148549312122773662),(1171,132506722295983),(1172,14430150806),(1173,120960709206164),(1174,17114800312),(1175,195718774595620),(1176,3383655),(1177,1387177408666705956),(1178,1612347497383649359),(1179,544982289659494420),(1180,16712081640),(1181,16712081639),(1182,1121496924677259414),(1183,1017911383462019115),(1184,186923084324869),(1185,1540287703517159503),(1186,12101528030948740333576),(1187,13209409044479287640143),(1188,544958097450631176),(1189,828762948696875158),(1190,19931889700),(1191,3088753),(1192,8120729636),(1193,3088743),(1194,66527836299334),(1195,306277763701448740),(1196,306273915075067924),(1197,136904768397481),(1198,3416405),(1199,14430150854),(1200,3136315827835799674905),(1201,3514709),(1202,1040432131384615062),(1203,11584834533905645584426),(1204,3407993),(1205,3121273),(1206,544982289659494429),(1207,14698586266),(1208,2547833),(1209,4058747614811979849778),(1210,2548021),(1211,118211795796118),(1212,1148557009912471767),(1213,3416445),(1214,1153061708514517182),(1215,3481897),(1216,208915598639163),(1217,186922815889413),(1218,1139515171880214682),(1219,855787295844245658),(1220,136902688022697),(1221,66527836332106),(1222,2629753),(1223,990909030104408265),(1224,127008023060630),(1225,140754200436937),(1226,4464440851152175808532),(1227,139104396091548),(1228,3416421),(1229,1607825203843858440),(1230,14429634643),(1231,3416373),(1232,140754199961781),(1233,140754200436967),(1234,71939646596776409353797790),(1235,9150409311109021220904),(1236,8781695141208057897161),(1237,140754603008207),(1238,2924841),(1239,10330505466592283009044),(1240,1148521271623344282),(1241,8781695141208057634985),(1242,1612345297286537254),(1243,1531274456545771597),(1244,2916357),(1245,3136315827836806266900),(1246,4612100382582012002324),(1247,136904768413877),(1248,14698602646),(1249,563000536661114953),(1250,77380144830941916288123055),(1251,14832795845),(1252,130307833176236),(1253,9187383865151929393302),(1254,70126220762173494508462216),(1255,1153060609002741948),(1256,76170481055971205122007193),(1257,14228742341),(1258,562164749208782972361513193563889130848260),(1259,8389599324),(1260,23958888540),(1261,8389361732),(1262,68725651447881),(1263,11363577188362316300313),(1264,208915598639157),(1265,544986138151632916),(1266,1135011022027137180),(1267,46734747664404),(1268,991300),(1269,8120868937),(1270,23891451977),(1271,12544200349122673680409),(1272,8781690634857973596329),(1273,169328750534692),(1274,1441184320042999840),(1275,66527836299302),(1276,98966449619093),(1277,140754602647735),(1278,1396149973036736534),(1279,1396163716932083743),(1280,12617964804669589348377),(1281,11807303349947760787501),(1282,175926021562405),(1283,163424407381515613988601249796),(1284,1261037034668236822),(1285,93701049016916505224691750),(1286,23891451981),(1287,1697889498803093526),(1288,1612345296145539113),(1289,124835942824942064489250820),(1290,139104396083413),(1291,64987548177061670326337688),(1292,1396148323769270294),(1293,1396163717200535577),(1294,1477228511432826888),(1295,23891386441),(1296,196828621234214),(1297,1121499673590669476),(1298,1153061708380094647),(1299,23958888508),(1300,8389165116),(1301,2793540),(1302,382851053202612249),(1303,5503336484),(1304,140754468692156),(1305,130857387475127),(1306,66526292647986),(1307,1531274456680013844),(1308,17181958255),(1309,28412966877251568434323481),(1310,196828622020711),(1311,1121511768218574996),(1312,1531274456680013892),(1313,23891189801),(1314,202317723713577),(1315,544987237797502998),(1316,12617996332616565317657),(1317,46734747705394),(1318,25300738121),(1319,544986138285875220),(1320,3088727),(1321,1333127614860410888),(1322,1387141674136051732),(1323,3468379744109651746869),(1324,227054654513205),(1325,1414164371814653978),(1326,4464526443738177118233),(1327,3136275288292327833641),(1328,628946082221521563797697478709),(1329,1612349146650828841),(1330,15385543939646674059300),(1331,111232982473814758109184048),(1332,140754602025023),(1333,1387141674270367780),(1334,1612350796187099206),(1335,1333157302144147464),(1336,7859141737248246145160),(1337,199023081144427),(1338,4612100382582012002345),(1339,68724980146226),(1340,563000536795357257),(1341,12617996334815924117529),(1342,563010433741979690),(1343,127008023158985),(1344,1148548760689107102),(1345,12618036865013211799574),(1346,140204444573927),(1347,1080995317913796767),(1348,139104395853984),(1349,140204712788128),(1350,1540340480276619346),(1351,14832083065),(1352,1071984270166999209),(1353,50583239802953),(1354,1153060608600146101),(1355,140204713058535),(1356,202317723467817),(1357,140204713124078),(1358,1387141674538803236),(1359,17114710079),(1360,1139543212782231701),(1361,3959857193),(1362,8634067138824441004186),(1363,140754602614943),(1364,170428262178854),(1365,102266795630643),(1366,1053944575775555645),(1367,7822248249102035091608),(1368,140204444623080),(1369,112712626946228),(1370,12617996332616565530703),(1371,16980353196),(1372,139103053717676),(1373,140754468692181),(1374,131957302050973),(1375,127006345191574),(1376,8523251547150365376681),(1377,563012083210747949),(1378,563012083210911804),(1379,563012083210747952),(1380,981901272838471763),(1381,124259512541362),(1382,1139515171880214698),(1383,129205368488123),(1384,120960038019232),(1385,17114316911),(1386,140203505017022),(1387,1135006073419169829),(1388,7896161310237211942935),(1389,1153058407294771353),(1390,13208377722364716834889),(1391,71335294344894647226482863),(1392,950363987597811866),(1393,25301065788),(1394,8389599292),(1395,66528037683280),(1396,1540282755714834502),(1397,1071985919434211494),(1398,1396176911071592495),(1399,963886874597425235),(1400,8560329699926614810820),(1401,14698602694),(1402,76171182144862937354559699),(1403,1062978720179642575),(1404,8781690634858913194150),(1405,1135019818724262044),(1406,140754199961753),(1407,140754200355017),(1408,128656686538949),(1409,139650460467263),(1410,1845887460767726323996291728719876),(1411,8560329705974331408550),(1412,1441214007326769193),(1413,1657386792661942313),(1414,1845904795555053787171227095318532),(1415,7932955736791659724953),(1416,104465954169007),(1417,255041944849009795357267329028),(1418,229254281846834),(1419,118211594346649),(1420,118211795673241),(1421,1657386792460804137),(1422,15385543939646674059305),(1423,1787979085415235588),(1424,1751946989861388292),(1425,72544035516921255206125680),(1426,1531273906789957709),(1427,1153060608599883932),(1428,306277763969884201),(1429,68623119475399427754960492644949606404),(1430,10920801280799883444249),(1431,1387155418031472669),(1432,1387155418434150429),(1433,15533275520426828275762),(1434,1540282755446382614),(1435,140203706138807),(1436,1333126515751460900),(1437,7708093141928742799308539774328882),(1438,196825936937063),(1439,27808503967444253712728084),(1440,139652339761235),(1441,1769961388370870276),(1442,99135717629538678218235929),(1443,1261054626854281224),(1444,1531274456545533971),(1445,120410953146521),(1446,193132549993065123368197554182),(1447,57495804275338517997267879484906291226),(1448,15772303538),(1449,15772303543),(1450,128656552321223),(1451,128106796474565),(1452,1540282755446382662),(1453,208915598368821),(1454,1540282755446251587),(1455,117111142907987),(1456,120960709206212),(1457,1540282755446284355),(1458,193138595729098439827742834692),(1459,107597386669564494705139740),(1460,13624737989),(1461,76775645036653104183443577),(1462,11584834534455803854867),(1463,72544220132995625156960456),(1464,14020088490508136546308),(1465,188022327492615),(1466,139102651064468),(1467,202317723713553),(1468,45083533918249),(1469,1747441190875791432),(1470,121510330695877),(1471,117661368910023),(1472,14698586260),(1473,1067457028019355804),(1474,140754468937941),(1475,1441214007326769199),(1476,14832853164),(1477,68723436609562),(1478,14056842373115293614154),(1479,544968543817842708),(1480,4612231000715101093913),(1481,139104395952316),(1482,12765570287955625025562),(1483,120960574963781),(1484,990910129817362633),(1485,1387141674135920659),(1486,1540278906216013846),(1487,1396146124410445846),(1488,100065961246871),(1489,140203236384958),(1490,1616854395814469673),(1491,1513254010252492869),(1492,1121500773102297254),(1493,208915598319661),(1494,5503483954),(1495,1459212463790161989),(1496,1148521271623344298),(1497,140753394958541),(1498,963211045192985788600021024774),(1499,1441220603456757785),(1500,3023205),(1501,62129789378601),(1502,68725651185705),(1503,1342104577746755623),(1504,8117553795113363431580),(1505,136904768438330),(1506,1144014372991205501),(1507,855786745484386458),(1508,139649251450917),(1509,215427258796989490060163694611),(1510,8744603470484557111450),(1511,1139547609620758709),(1512,20871528498),(1513,208922041360444),(1514,231453305266226),(1515,1148548760756240566),(1516,1153054010523590816),(1517,26297272829388478740840473),(1518,9445872493556225515707),(1519,369327608728797206),(1520,139101912670389),(1521,113950556621578830303641724),(1522,8560325195776761823368),(1523,31133049957880832020783129),(1524,7859159753297432559769),(1525,9187437918794227794073),(1526,23891189805),(1527,140754602434719),(1528,1153061703145193624),(1529,860289795624386715),(1530,68724980097074),(1531,210470662272342588258800156676),(1532,1724175668055703886471264297074692),(1533,136902688047273),(1534,508940846780293161),(1535,1333127614860410916),(1536,140754199847065),(1537,117658147291287),(1538,1747425245675192357),(1539,25692736060538478311809030),(1540,17114800191),(1541,140754602647711),(1542,8120606761),(1543,1153061708514050206),(1544,66526561099826),(1545,8892393622247847714991),(1546,68727597391925),(1547,13578199816260813209647),(1548,17114833086),(1549,140204713017557),(1550,1531271707766530077),(1551,12545227169837714227229),(1552,1531271707766693965),(1553,17114833134),(1554,544996034964021289),(1555,6678523088336269287572),(1556,131405800923300),(1557,208915598581837),(1558,3800452665383399792690),(1559,990912328840544404),(1560,544983389171138582),(1561,8781690634858376290470),(1562,17114800318),(1563,230905831194677),(1564,140204713033918),(1565,14647097638428069642244),(1566,136904701313193),(1567,76775645036653104183541960),(1568,17114734830),(1569,1144045709810909342),(1570,1396148323769294870),(1571,1531292598890307604),(1572,1711436583985127484),(1573,1139513522209980564),(1574,12617996332616766644249),(1575,140203907727550),(1576,1153061708514123951),(1577,229253879095315),(1578,11584825526704914251795),(1579,175925887361063),(1580,1765440743830519847),(1581,1657386792460804144),(1582,25503178877),(1583,3121473),(1584,563012083210690601),(1585,1153035864420614296),(1586,140203705983159),(1587,12544168821175697825812),(1588,140203907686590),(1589,131954214576300),(1590,140203504820414),(1591,1540278907021344790),(1592,1040444776170946718),(1593,1153042464846110879),(1594,140204713058494),(1595,99135717566478937183559705),(1596,195717969240100),(1597,11363757328497979400217),(1598,66528037683241),(1599,27984830505),(1600,51509674140279809521450803599419424772),(1601,162730741145638),(1602,12617982821817884336153),(1603,169328347815956),(1604,16980582632),(1605,25502392365),(1606,7932955736791659724959),(1607,3210116314929519992857),(1608,10330568524683647590420),(1609,188186834760201105790816354310),(1610,103373488145590321424834580),(1611,881436279996918314391249747974),(1612,8892371085556134215816),(1613,118211594346655),(1614,140204713017564),(1615,140204712829116),(1616,1148547113099509926),(1617,8154442768665032409258),(1618,103916332368027),(1619,68725181587516),(1620,15906439365),(1621,2292105426830165765949484571869188),(1622,6288116494234483329109414207963177),(1623,140754602746007),(1624,103915929665685),(1625,117660563210391),(1626,7896035226496384942232),(1627,1153061708111536311),(1628,1396149973036736550),(1629,126045163792461872748347396),(1630,140753663393993),(1631,28253388836),(1632,9445872506752915439797),(1633,66526561083442),(1634,1153060609002799291),(1635,16980517051),(1636,15906611389),(1637,136901614280841),(1638,136904701288617),(1639,140203504681135),(1640,140203504656559),(1641,112162871140533),(1642,918837140670292132),(1643,1062978719843958971),(1644,837769594638147638),(1645,70126184003807081819349128),(1646,990909030104211609),(1647,124258908332213),(1648,64684320570944889677881480),(1649,860289795624386721),(1650,208915598630997),(1651,2916549),(1652,208915598630989),(1653,1441185969645805593),(1654,140754603040951),(1655,614090803816416128958354473145),(1656,202317723590735),(1657,139650056806451),(1658,8389599291),(1659,8389042217),(1660,544986138285875268),(1661,202317723713581),(1662,202317723713583),(1663,136904768413849),(1664,208915598581789),(1665,12617996332616565383199),(1666,1387177408398270484),(1667,1441220607819104301),(1668,828761849184362533),(1669,1878102211831414909),(1670,9187442420744721776791),(1671,20770769650273719131777556246398287876),(1672,3416132),(1673,1351801),(1674,23019012146),(1675,1396146124611698710),(1676,1607847192130011172),(1677,170428262178838),(1678,104465954169001),(1679,120410953269271),(1680,7859159751647963676825),(1681,1071986469458690235),(1682,233653804859433),(1683,3121188),(1684,7859128224800700661913),(1685,11806479219253901189161),(1686,68723436593172),(1687,7822248250201748045976),(1688,968374537346662553),(1689,1148520721666203814),(1690,124259244089522),(1691,1387177408398270500),(1692,1135024761962414139),(1693,126457461932231),(1694,129758144315579),(1695,131405465313438),(1696,17114800366),(1697,9335124487216131555484),(1698,70124745022643199228035208),(1699,77380550735813898563551256),(1700,8855513644349823500479),(1701,1153061708111470767),(1702,140754603040975),(1703,855786745484337306),(1704,855784546662473897),(1705,563012082740985903),(1706,986403780672569502),(1707,860289795624386711),(1708,837768498012176421),(1709,68725651423282),(1710,102266796671027),(1711,50583374045257),(1712,495452589698654276),(1713,495452589698752585),(1714,27985420347),(1715,76775645036643207638474822),(1716,9445813950609964499144),(1717,140754603090127),(1718,1319590975911280644),(1719,275402814367539343189804922771632165358313991653343236),(1720,60755311630180695435149465),(1721,66525956890679),(1722,15385665521447409958971),(1723,9187433412445821239448),(1724,118211795869897),(1725,8080592741425252499626),(1726,837768495126519860),(1727,88521290481813),(1728,102265051635863),(1729,140203236245679),(1730,8670956118424228823199),(1731,119860459299015),(1732,1144046262788341919),(1733,8855513644349823475886),(1734,14832804012),(1735,1148521271623303343),(1736,7932919693699177447573),(1737,1153058409375146137),(1738,226507784683580),(1739,7896039730096213573783),(1740,140752253853853),(1741,1135028614817333420),(1742,1135028614817333413),(1743,93700901641122298884218921),(1744,16712081609),(1745,9445881501854320738456),(1746,1860043275650916393),(1747,8744603467186022228116),(1748,9445872475962764271764),(1749,17114734782),(1750,65893467783028445508092062),(1751,9408821380522433798327),(1752,66525956890677),(1753,7859141737248313286809),(1754,118211795779732),(1755,126039372095867352752455739),(1756,1085494517682479270),(1757,77379997270493528424145053),(1758,8855509141298676736187),(1759,1148557009375371451),(1760,145655974592827369775372087065332959723524),(1761,139101912670395),(1762,7859263338287885222045),(1763,1153060609002799285),(1764,1139526716349587604),(1765,136901815607465),(1766,140203236188335),(1767,1053946229137195179),(1768,1153060608667197621),(1769,140204444623049),(1770,13577614378549717614644),(1771,136902688039081),(1772,1071985919098699943),(1773,77380587503252942792122541),(1774,559612373262405672256041975972),(1775,129758010237141),(1776,544983389372465174),(1777,140203773452446),(1778,9408879910273146044591),(1779,72544109294885952004866184),(1780,9408879927315576242334),(1781,563012083210747945),(1782,1040435979809628329),(1783,188182603630526434778317717508),(1784,77380144857964063808143528),(1785,131407411994782),(1786,9445818463005819003055),(1787,9408915964910835785879),(1788,9408879922918737649830),(1789,1153061706769293465),(1790,3023211),(1791,1148531167496429742),(1792,140201558532279),(1793,140754603008183),(1794,140203236450487),(1795,140203705950367),(1796,968391031027835033),(1797,968387181260513431),(1798,1040449725516857497),(1799,8117535783462223683705),(1800,9445872508950931808405),(1801,103366241058964),(1802,1153060609002479789),(1803,1612347497383321641),(1804,2974055),(1805,9298194960917522522197),(1806,1144019320927740062),(1807,842270998262964375),(1808,596759038692808011505621967018),(1809,846777347407716521),(1810,421967250374600801396843684066801486004228),(1811,230284051237439880431824666628),(1812,7896161336631933763636),(1813,136904768299161),(1814,138552223965370),(1815,68623119475400334449325203616830636036),(1816,124259512524978),(1817,7822252752701058416789),(1818,1139540462862434491),(1819,116558635663509),(1820,628943061087708304366296563794),(1821,1148550412171329694),(1822,15503868082),(1823,93700237423229859704143944),(1824,8080529691030267969695),(1826,13209012797539591192614),(1827,76170812957749643903467588),(1828,990912328102273183),(1829,140203907580112),(1830,963886880972759098),(1831,1080981572541087827),(1832,886437612311621326649788104756),(1833,860288694569083016),(1834,102265185853589),(1835,15533275502834642206779),(1836,990912328102305951),(1837,1148531167496462510),(1838,47834460659762),(1839,12618036865013413126166),(1840,140201558532283),(1841,8338856165655434264734),(1842,77379370009131380544618648),(1843,1603420019231785045),(1844,623994323983120708371173310585),(1845,15503868091),(1846,28455182395),(1847,463915845555773481),(1848,1153058409241338042),(1849,13208377722364716572713),(1850,6936791021115222990996),(1851,136351924650042),(1852,3025536276505158893588),(1853,8634067138824709456069),(1854,14020660539477282160760),(1855,828762948898160788),(1856,88521156264087),(1857,113812272791734),(1858,544983389372375093),(1859,918837140468826260),(1860,45084540624951),(1861,824258248618221716),(1862,1042422591249947654603953291323),(1863,9408979019705007964363),(1864,74962256064002689709572206),(1865,140754602680495),(1866,7896044216645155479575),(1867,113262516879511),(1868,563012083210739753),(1869,42207857228854686786719678552132247725),(1870,9445881504055223115934),(1871,15168323771),(1872,71335294322393693130547373),(1873,76775423657685629755785329),(1874,120410617741509),(1875,66196289538246061134823594),(1876,139654888915012),(1877,7600914343464887795870),(1878,1135009372893577279),(1879,495232236963554792860790767669),(1880,1085498365973184710),(1881,15503868085),(1882,6936804533563976687785),(1883,7896062248094149238953),(1884,13208377722364716834895),(1885,1071983718733234334),(1886,14020561426200216445030),(1887,17114800360),(1888,1080994218401947820),(1889,1116992771199557683),(1890,1080963973643755579),(1891,614090803521065537604366082168),(1893,855784546461147286),(1894,950363987262169238),(1895,614090803668837666171980791862),(1896,7785453845094555959446),(1897,5030532812734094830307495147503768),(1898,846777347407683748),(1899,990909030104015001),(1900,1612349146650828847),(1901,7822239234750920949799),(1902,208924256993466),(1903,1153042461490348181),(1904,846776247694688277),(1905,75263454609335059444170908),(1906,970579147049783329211019296774),(1907,120960977658058),(1908,102266662002749),(1909,1711470125062791260),(1910,1396172513293557801),(1911,1035946125621264534),(1912,75263454537274166670033052),(1913,13209309970786117189679),(1914,11364230276286700634171),(1915,1121524415085543609),(1916,76776087785532469097709736),(1917,113811936993429),(1919,113262516986039),(1920,8670956116224333275310),(1921,8117553796212539744428),(1922,76776087785534671073640508),(1923,229255557242922),(1925,28455182396),(1926,1613945),(1927,76170407160909068781322395),(1928,628943061087762357458369314968),(1929,8154447284909244899501),(1930,9445813942912980082839),(1931,1153053459425255575),(1932,1116991672023973949),(1933,1346612573675503620),(1934,983013855466622432636825837576),(1935,14698586308),(1936,120410616864843),(1937,108208159095515022501929030),(1938,1153061708514320574),(1939,9298122893429356421191),(1940,120410818912409),(1941,17115737467781734501344177469438164996),(1942,1711499812279394416),(1943,2089303612203088243570582719954948),(1944,8634067138824306417818),(1945,96722920826073209880674358),(1946,1153054010456580297),(1948,10805797016),(1949,140752253984969),(1950,14430027799),(1951,8707849605472270762180),(1952,23891517517),(1954,1612349146651041871),(1955,21475344401),(1956,2089303612203567953503636684931076),(1957,1153060607593382069),(1958,131402847690855),(1959,584378731273516561667997401258),(1960,1062978719374221499),(1961,9150418326008145838104),(1963,1441185969578876976),(1964,109418781430046657979187239),(1965,1153060609002791125),(1966,1873531533537984550),(1967,1531305793096966229),(1968,8744743091970220966046),(1969,227054654545973),(1970,103366643761306),(1971,126039372185925047823425610),(1972,1139539913106489500),(1973,1058443780376805540),(1974,8670987630975558926500),(1975,567611759098046439570320810396601637011460),(1976,6973698017312745242760),(1977,6789226074625289781384),(1978,8117553797860666048661),(1979,107597534130900701794140166),(1980,9445872506752915431611),(1981,9445881516149314109622),(1982,923348437818704008),(1983,1297054836503805975),(1986,69288098583903058915670312217259147268),(1987,124834799207883084621340695),(1988,1153061708514189495),(1989,76171108344370893684162716),(1990,68724980154418),(1991,140203705950383),(1992,77380661375809176966316238),(1993,1035930177266196582),(1994,77078356133926475786838202),(1995,2449701),(1997,93700606493217122753052731),(1998,13577884604426655481914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35ba06ecb4301b9 0x2747124b439372 0x371a6b7c275013e 0x371e3118e15156e) (w 0x120a215c2350855 0xa5c1344483884e 0xb6124802c84d3 0x23fa25ec43b0979)) (q (w 0x18845c248ff8462 0x37761248ddc970b 0x3e3270ac079088d 0x221c44a84250466) (w 0x38961cf8865059a 0x22fa721c30514b5 0x21da712c39f1c4a 0x8cc3118e5d197a))) (q (q (w 0x3e544604e5d8962 0x52426f4ec98a5a 0x12ac7978a089dfb 0x3d045f684f71de6) (w 0x24143a786790dc2 0x1afc360899f167e 0x3bf4404807713be 0x16442c78047023a)) (q (w 0x230461186170aca 0x397445c8ec91166 0x22ac3f587b908f2 0xb341198895110e) (w 0x12c42f3839f10ca 0x1d643314b3f9c4a 0x380476685cc9c4b 0x19a272ec047048e)))) (q (q (q (w 0x220a334c86d059a 0x25d47764ec98ace 0x186430749758e0a 0x1b1440c460f862e) (w 0x9146a782888d8b 0x3b362918e2a9a9f 0xc54784c0ed08a5 0x17ea79bc0471e5f)) (q (w 0x398430544bb8976 0x18647aacd6b1e87 0x3c6e78d81bc8c33 0x13da7c0c2310cc9) (w 0x9141404f8386ca 0x3e6611088269f1b 0x23e473987491489 0x22f445b8855104e))) (q (q (w 0x3e7e6688f368e93 0x3e862be81cd1c41 0x3b416385b719a5 0x3e84710857b008e) (w 0x16de12084eb039e 0x22ba710c25f058d 0x157445d47498e92 0x3e8611c86308abb)) (q (w 0x20927d1c3111a39 0x22d44298567123e 0x3e9e18883f29f4b 0x199422282391875) (w 0x302c0234c3b8e2a 0x5441614fa99ad6 0x3de67bc84ba9f57 0xbf24a5c0a71295))))) (q (q (q (q (w 0x8240d94fad83e2 0x11bc69d848e9f5f 0x7b40b84fb18876 0x3ece5d0849682e3) (w 0xab441f815f1aed 0x22f441388f91776 0xf5424842ad915e 0xa6c2f143d5892e)) (q (w 0x3e6e7cd88629aef 0x11bc2388d3b1f65 0x27743fe4fb38876 0x27761248b508ffb) (w 0x391a5a8c0a9008d 0x3ed644488790692 0x388252fc23114bd 0x34bc51f81511c6e))) (q (q (w 0x10ec1208b4b051e 0x82e10582c6947f 0x214a710c51f1c55 0x3ede43388251dda) (w 0x62611281890365 0x89601980310ac5 0x1b3644486cd105d 0x370a7d2cfa51175)) (q (w 0x12c451884bb1766 0xbf27dcc6210977 0x5547988ba90066 0x2f1c1628b89039e) (w 0x3b4122830f0592 0x13741e88f309f77 0x26f611889bc9f7b 0x10c72c8b6f09b9)))) (q (q (q (w 0x2bd44ee4b6f826e 0x172c6de82c695eb 0x2bd40768491039e 0x10c020859f1f72) (w 0x3b47de8e4895eb 0x2bd657a8c3e9f7b 0x3aac76882951805 0x14a467f4eab8b96)) (q (w 0x2ea41478185097a 0x3ac2468d3d1f5a 0x21ea229c453159e 0x159445788991ac6) (w 0x3bfc1de854b1753 0x27742e381cf08a6 0x3e32229cfb91116 0xb240aa8d4f1a1a))) (q (q (w 0x114c61f4cff848a 0x2ea65d4878c88a7 0x152c6de848d0415 0x73c5d48c43063e) (w 0x222c4ee85c70b96 0x82e57a8453187e 0x20fa229c23113bd 0x14ba530c8b714c2)) (q (w 0x1ae45354af59c32 0x30fe3108f789753 0x3004686c5290bb9 0x82e105839e9ac7) (w 0x534248811315c1 0x1772570c4e11e72 0x82c70cc6250a3e 0x6bc07589e49da3)))))) (q (q (q (q (q (w 0x83469f82c90586 0x16824f2c041008a 0xb0a7bcc0431e12 0x3efe11481df03d2) (w 0x22b249cc9390415 0x121e44b8889090e 0x20f44128c8f1015 0x323e44b888910f2)) (q (w 0x55a2dbc5b70b41 0xa2457085bf1992 0x3efc02380ad0832 0x18941228afd1f76) (w 0x36ec2a84ae1998e 0xde61bc8eb09b77 0x297a758c919008e 0x20fc4138a5f85be))) (q (q (w 0x3ed4445887b10aa 0x331c7688ae11f6b 0x5641444ae18416 0x91457e87ed015a) (w 0x136c5c48f131f6a 0x189457085b51ef2 0x82c6638ed11272 0x1374245837895c3)) (q (w 0x3eb41bcc14d058e 0x9146dd85611d62 0x331c7dd862515fa 0x77c1bc448b8832) (w 0x16fc11481e90062 0x3eec02384190916 0x331c312824515fa 0x73c2e3854483bf)))) (q (q (q (w 0x8a60768f310922 0x331c76881df1f69 0x18fc44541df8416 0x11c2008e650932) (w 0x16d43128afd1f76 0x331c768893903be 0x3a844ee43798416 0x4dc2d084dd1712)) (q (w 0x16c41bc831f0086 0x24e457081df0b6a 0x54c3f641df8416 0x2bf414784bd1a5e) (w 0x2e2448c8e4882a7 0x2f1c16485bf05da 0x3b41208fbf130e 0x2e240b68ee286f3))) (q (q (w 0x4dc26e84af0966 0x3b8a1bcc62506f2 0x12cc5c4848b83de 0x3efc26d85bf095e) (w 0x9043128379063e 0x15860a88ef086f3 0x3b411482c70966 0x16e40238cd30482)) (q (w 0x24e41bc841d0832 0x189476881df02a6 0x10c2db42298416 0x334c7d58ee286f3) (w 0xc7c26d84af0966 0x54c11485b506f2 0x189449c81df0482 0x2b476541df8416))))) (q (q (q (q (w 0x104312824515fa 0x331c7da820b03be 0x3ed2114ced10416 0x82c6638229061a) (w 0x15820efc1df1da2 0x9044c382c301d6 0x222c653887a8453 0x122e018848a86f3)) (q (w 0xaec66483d70925 0xa6c2e4456199a6 0x222c5a0887b1e22 0x90446183790596) (w 0x77c768862502a6 0x54e1cf820b198e 0x3c120efc8d51069 0xb2c0758fad031e))) (q (q (w 0x3eec0ab8cff02b2 0x2bf414a86210502 0x37720c7cdd7048a 0xbf426e81591e26) (w 0x3ce40ab814f02aa 0x2b46a7828901d6 0x3ee47dd8047082a 0x63e6eb8245031e)) (q (w 0x370a105c2951621 0x188425885ff1e76 0xb2475589dc85fb 0x1040228245039a) (w 0x375c0c7820b055a 0x2f14461418f82a6 0x3ee42d0cecd0417 0x33822d8c18f02a6)))) (q (q (q (w 0x364c14e8cdb09b2 0x191a26cc5230036 0x1dac33c8bed19e2 0x129c35f86c1120a) (w 0x1c642298a3b0696 0x203416f823117b6 0x1fcc45e88c3107e 0x11e40cc88990f7a)) (q (w 0xbf442a888b06fa 0x82c0c781530b62 0x63e0a9818f05fa 0x22f441f8bbb104d) (w 0x16c61de89230aca 0x20fc41388f918c1 0x16c445788bd1186 0xc3c57e8621008e))) (q (q (w 0x54c6eb818f061a 0xc342d880468b6f 0x375c2db82ad061e 0x1362156c18f02a6) (w 0xa74729831f008a 0xb7c47f44d98036 0x226442a883f101a 0x4dc7de45b19116)) (q (w 0x16e62d888c28b6f 0x63c17f815305fa 0x3ee410542fd855a 0x63c15682fd09b2) (w 0x26240a9418f82a6 0x2fc26e420b831e 0x53c5578265017f 0x8a466984af0836))))))) (q (q (q (q (q (q (w 0xa3c12082810506 0x2fc49e426582a6 0xb1c131814f0912 0x34f40e7856104c2) (w 0x9043b683bd097a 0x342c3b340bf851e 0x22f441388f9148a 0x105405f88c3115e)) (q (w 0xb5c14782651dfe 0x82c0c7824102a6 0x247c2b2878c817f 0x215445788bd104e) (w 0x99605f820b0e92 0x13ac74d81cf1e9d 0x39246218922855b 0x158a17ec4af0776))) (q (q (w 0x30fc15682fd0916 0x82c05f82650e92 0xe7c0a98da1031e 0x54e21d89dc817f) (w 0x22ba0c7c0bf073e 0x11bc1ac818f1ace 0x3c3a0c7c0bf0876 0x85416182c903d2)) (q (w 0x168405541e98492 0x387c02381e9061a 0x9242e6815b02b2 0x63c1b681530b2e) (w 0x3ee421d847108de 0x138a0a9c0bf073e 0x2d2c1bb8f390832 0x368469d84970c4a)))) (q (q (q (w 0xdda0acc43b08de 0x3ecc06184e30832 0x18946d085e102b2 0x56621d847108de) (w 0x2e24669816d1de1 0x9047d884af0966 0x1db43a4418f873e 0x54c0c78989147e)) (q (w 0x2fc1cf843b02b2 0x54e1b18a56817f 0x95a0acc29b1259 0x7cc0af8a6b0ff2) (w 0x1b320c7c329042e 0x63a0f4c84515b2 0x63e17f82c10576 0x108c22380770ff9))) (q (q (w 0x190c0f4818f092e 0x1e543cc87150d7a 0x2e2471482df13c2 0x156c73284870932) (w 0x39842c7840107fa 0x181c2b2831505fe 0x1e542f4418f8622 0x3b8c0af863d03d3)) (q (w 0x121c24c84af0966 0x398420083fd1cca 0xc544758d63031e 0x186c3038565186a) (w 0x186405f839f1f72 0xe820c7c0bf073e 0x12cc02b814d0196 0x163c26d84e30ab6))))) (q (q (q (q (w 0x178428e8e61082a 0x24747dc818f0bba 0x30d418a861b0c0e 0x143205fc0bf073e) (w 0x14220c7c50b0806 0x2482105c40107fe 0x34fc284421586ea 0x55472042658a1a)) (q (w 0x3a9a156c5111d76 0x646285819102aa 0xbf63c6858d008d 0x143428482110b39) (w 0xa0420085ba873f 0x121e0c98a33157e 0x20fc41389611019 0x1672245c88b10f6))) (q (q (w 0x247428544bd8426 0xb1a132c2650e36 0xffc51944d98386 0x162c49145978802) (w 0xcc57d45a1877a 0x22f45fe88268b77 0x92471e80be8b7f 0xbf678482fc8c33)) (q (w 0x323a1c6c38d09b9 0x17bc06645b18b62 0x85401085b116de 0x4dc09e82ff017e) (w 0x16c64e585b8842b 0x16c42dcc5bf107d 0x4dc09e82ff042a 0x334a2d8c0bf04ca)))) (q (q (q (w 0xb2c2d885611ea2 0x99418780ed058e 0x73c12486190876 0x16c605f8fb905fa) (w 0x5742b082eb0881 0xb1c6de8503042a 0x3bfc0e7824901da 0x10ec28b8fb905fa)) (q (w 0x85605f85b11cd6 0x854023858d1d75 0x145c735843b06ea 0x13b210ac0bf0b62) (w 0x11063a082fd921a 0x1dec25e81a913c9 0x61c32e859d0412 0xbfc2dc41a98492))) (q (q (w 0x31c4020859d0322 0xb2c12481a902e2 0x2f0458083a88353 0x332c257841b18e2) (w 0x6a466982ed04b6 0xe7c1ba85e31f72 0x186405f843b042a 0x82625e82c28353)) (q (w 0x9240a781510a16 0xb1c0aa850a873f 0x31c402080ed0b3a 0x85405f81a9073e) (w 0x349c2f541a98492 0x3ee41cfc15f1186 0x12bc2db44bd8596 0xab417f85b919a6)))))) (q (q (q (q (q (w 0x12f463880410b3a 0x85428c82490596 0x2fc0d4851706ea 0x1442156c6190876) (w 0x9240a781510412 0x16741cd82c68413 0x824638804101da 0x6a428b8375055a)) (q (w 0x10ec1248215017e 0x6a605f893b0c32 0x22f4104ca45104d 0xab61b9846e842b) (w 0xe9426e80cb0039 0xe6e1b784150bc6 0xde616583791185 0xb240ab84890736))) (q (q (w 0x61c0c98155063e 0x1140218fb9031e 0x186412480bf0352 0x7b40c983568737) (w 0x70c78982c7063e 0x12261248b890912 0xda1bcc37902ad 0x70c075848d0826)) (q (w 0x123612482c3058a 0x124c1ff84010a21 0x12340b8815d057e 0x1464124831f06f2) (w 0xe6c2ad81a70a2e 0x18642448fb90b42 0x2fc0d48043008a 0x121c1fd8ef682e3)))) (q (q (q (w 0xafe0c982491f1a 0x230c41f8d2711a9 0xafc160815d02be 0x5c40c985970926) (w 0xe6c21d82491f72 0x10c02286190912 0x104a0b8c0bf0352 0x5b42cc42bf876e)) (q (w 0xa3c249826104c6 0x334c114831f0b2e 0x156c2448171057e 0x10c7dc839b034e) (w 0x2fc0d485a1008a 0x136a0b8c6190492 0x17042de81eb1712 0x144c31285810832))) (q (q (w 0x13a405f81a902e2 0x27b443d4171817e 0x6a64938046834f 0x11cc2f180c50039) (w 0x3162e38371074a 0x186c61a89ab1cc1 0x360a114c171017e 0x16540c842bf8626)) (q (w 0x13a412480471cc2 0xde614d87248323 0x11c1ba85950ef1 0x393452588568737) (w 0x188403143a590b2 0xa4c1428ac080c7 0x162c3974413831a 0x62e2c6818a88e7))))) (q (q (q (q (w 0x5e404b87511421 0x148c2ee448786c6 0x12b473d8f1e8913 0x3bd442f448d8872) (w 0x121c2e18be6897b 0x1004256848e8a07 0x123621c848d0c0e 0x15865b48ca90a8d)) (q (w 0x1236246843913b9 0x39c22c0c2931259 0x1c6c6a2448d891a 0x3eba2d0ce830636) (w 0x2b4a2d8c0471a7e 0x58c34845b785fe 0x20722dcc2311422 0x12322dfc8a91532))) (q (q (w 0x300c144448d8c36 0x18662cb8d548bdf 0x246a31ec2471c79 0x2354415463f8afe) (w 0x2f5a32ec6a30c8f 0x78416346918b26 0x7861208e8705d6 0x3602360c9130c15)) (q (w 0x4cc1e083d50066 0x123428b8ebe8d9b 0x13a4105448d857a 0x25bc24780ed0322) (w 0x30ca0c8c439095a 0xe6e1cd81870b26 0x25bc24780ed09d2 0x12342958439095a)))) (q (q (q (w 0x15fc62041918322 0x219a0c8c1910e33 0x185c55d474994b6 0x1de648986108ea3) (w 0x2ab23bdc52f1169 0x1d543bd85eb0a5e 0xe5c297477b92f6 0x173c45988bf10ca)) (q (w 0x1de42b2877b0efe 0x123c1d58b690ea2 0x12b424681910872 0xe5e52288228323) (w 0x4ec1ba871b1941 0x12b44b788d715aa 0x18420c8c4390322 0xdcc49286cd1cc2))) (q (q (w 0x27044b7895f0272 0x2092366c1910872 0x214a3bcc83d181a 0x186434847f993fa) (w 0x1c0448580468c33 0x1a462c484e7057e 0x27044b7813d08ad 0x1a4421c8ea5095a)) (q (w 0x646366819115aa 0x2e0a22bcbdd0bfd 0x33d44564691957a 0x72473082c28d9b) (w 0x21e20e4c249008e 0x2372380c8970d76 0x27fc1b182311f0a 0x22d4429883d0ae2)))))))) (q (q (q (q (q (q (q (w 0x1eec3f7889710f2 0x1df4472877f115a 0x89c0b781b48ffb 0x286c7a98822836b) (w 0x1ff2113c8511b3e 0x1d3c35d856518ca 0x21e444b85cf0f0a 0x1ff63a88191115a)) (q (w 0x25ec3a788d51ca1 0x6442e8877f0f0a 0x12b472547fd8ffa 0x107420c83c09227) (w 0x10e4256848f1226 0xb8c10c89d68783 0x140248ae505c2 0x1e143c386fd0cf2))) (q (q (w 0x11e401b83c50ba2 0x39a44b780eb087a 0x1d441e087fd1e52 0x3b8405b49198322) (w 0x16bc2df832502de 0x25c0828219081a 0x22a440189d70bd6 0x140e987e5111e)) (q (w 0xf341c28892864b 0x17a410c8773079e 0xc940248ae505c6 0x1dac37e8679000a) (w 0x1e143c3897b0eaa 0x74c76785d10efe 0x31946c78d8a8093 0x24641758049064b)))) (q (q (q (w 0xeac246843d08f2 0x90421c84ad091e 0xf043fe8f291cd2 0x23b2024c1910ea2) (w 0x2e74218814507ee 0xd8c04b8a011922 0xe145888ece870b 0x11c03381c904ba)) (q (w 0x30bc1e283b71cc2 0x12b42478f03006e 0x3ac076848d0872 0x1f9c3e887b512de) (w 0x1df438e88051122 0x3ca42e787870cf2 0x23421c2c191114e 0x13ec48183b78612))) (q (q (w 0x1aec2e184310ada 0xd8c04b8a01173a 0x16fc1928ece8b7f 0x239438e838505d6) (w 0x173c3c2877d0e9e 0x1f9c44888b1100a 0x123c02488a70f6a 0x9042468439095a)) (q (w 0xf043fe8f291cd2 0x262a024c1910ea2 0x21c443a88730ace 0xeac0c883c10092) (w 0x12621c84ad091e 0x1ba2192ca870fbd 0x2b921c2ce6919ea 0x2c0436047df955a))))) (q (q (q (q (w 0xe1430e89130832 0x123c3a881910092 0x2b72024c439095a 0x22e21c2c56715ea) (w 0x22ac44a83850782 0x123402488771166 0x12b424783ab0322 0x123c69d895f0872)) (q (w 0x1260c88439095a 0x341a141c28d0505 0x217a16cc2d918be 0x1aec42d43c18d9a) (w 0xddc09c84768d83 0xef449146cd8922 0x334479b87e58b1e 0x3a943ba47fd8092))) (q (q (w 0x1dd621c84ad0ffa 0x215a380c7011159 0x3af435186c18d82 0x4ec30885650e02) (w 0x1d3c3bf897b1e5e 0xe243a885cf0f0a 0x1244b787750322 0x21e44da88968713)) (q (w 0x1243b683888e03 0x2e2c43243898872 0x22fc4b780d70ffa 0x235c3a88b3710a2) (w 0xe2421c8049095a 0x1d3c35d4805891a 0x219440285651cda 0x1d4445f88771156)))) (q (q (q (w 0xe240c886cd112a 0x12b446b8775091a 0x12602484390ffa 0x22ec456856715cd) (w 0x149c00e83a28323 0xc540768bc68713 0xf561ff83d48747 0x2e02366c2470511)) (q (w 0xe9c084814d018e 0x10c20a83ff09ba 0x156c78f8b0100ae 0x12b44b78751091e) (w 0x72a02bc0490872 0x72e01980310ac6 0x3be0208cd101dd 0x17a23bac4f71159))) (q (q (w 0x369a29ec8ab0a7a 0x232427647fd9992 0x201641d8865117e 0x3ba464c9db10cd) (w 0x3be02085910396 0x3cbc24689e91009 0xcec023875100ae 0x12b446b80ef1e3e)) (q (w 0x15c4b787510872 0x15e02b84390eda 0x143a077c3d5092d 0x89c43241cb831a) (w 0x2b542738264844f 0x3cd2132c041008a 0x12602480570c3a 0x15e2ff86910bf5)))))) (q (q (q (q (q (w 0x35ba1eac3431925 0xede21885c3076e 0x20c2246c1db05d1 0x2b94444450f8cd2) (w 0x2f8c2e74669910e 0x1d461a18c968d23 0x2162402cdb710c5 0x15bc27c49138d46)) (q (w 0x2486167864c9233 0x1d3c4728f831901 0x24962ec87850efa 0x8fc1408d970511) (w 0x1a2e3458166924f 0x222442c82d30cd1 0x30c413784fa8cd3 0x24e64f6885684df))) (q (q (w 0x29b413a83591a3d 0x1e143be874f11ca 0x33d442c49618bb2 0x2cea4c3c88912df) (w 0x25ec358898b85a6 0x262e11b898a936b 0x28d24e5c34910ed 0x61c0c749e18462)) (q (w 0x6f429a49e589d2 0x3c6f087ca9477 0x6346fc4a3f8026 0x28345028e2e9497) (w 0x26643be86e513d2 0x190c60f89831e8e 0x174c3bf895d0f12 0x3c63787ca94af)))) (q (q (q (w 0x28c1414ad98026 0x37f42984283847e 0x2b862b581bb148a 0x16a42d38c211955) (w 0x1a3a57acb771306 0xa5c13046d98db2 0xaa4584817c95f7 0x18b434a85310376)) (q (w 0x191411d8b650476 0x2c465b885a68553 0x2cee07683150589 0x219a5a5cdff0c15) (w 0x31b47804b659ae6 0x37fc56a4b6f8622 0xade11982b696ef 0x11da5c1c56f1db1))) (q (q (w 0x10ec09e813b01de 0x10c21d861888ef 0x46608c8ef08c33 0x11ca487c90f1111) (w 0xc641de8af71ec2 0x11ce2738ad516ee 0x1dfc169897b0c8d 0x231a323c5d315ca)) (q (w 0xf546f74af79aba 0x275c1fb8e77094a 0x1f7437285d70be6 0x8e411b87ab0f8a) (w 0x2bdc1258b65118e 0x2eee67a884087ab 0x10941ea8bc190a6 0x2f1669c885a87ab))))) (q (q (q (q (w 0x29da334c66907aa 0x22fc2128bc7846e 0x221c44a885110ca 0x360c7c782ff0cd2) (w 0x12430b82bf0b2a 0x1d3c75c8b708cd3 0x1dfc3c28ae712f6 0x22142e888df0ace)) (q (w 0x1ebc44488831102 0x2f6e189861097af 0x2f762f582cb1b1d 0x28342078cbb0e19) (w 0x6444f68f83128e 0x266421288b5115a 0x1df438e87850e9e 0x173c3bf895d1306))) (q (q (w 0x2f8e11786448323 0x25ec212819117ba 0x6462e7877f0efa 0x1f6c4268be307e5) (w 0x1dfc3be819110a6 0x109418985cf147e 0x12430e847917ae 0x2f6c2b286170cd2)) (q (w 0x235412088308323 0x175c3bf897b17ba 0x64630b8191112e 0x159c2d3894716e1) (w 0x1dfc4bd880515ba 0x1c743c2874f0ed6 0x260c3ef85cf0efa 0x10942e7877f12ba)))) (q (q (q (w 0x2f145eb86910782 0x12430b861d0322 0x1e7441d41918cd2 0xfce11782411666) (w 0x12bc247816b1851 0x208c41d83ab19a6 0x1d6473982310a5e 0x1e543cb874d1666)) (q (w 0x2f6c1f98bdd1b1e 0x22fc4288049110e 0x187445c85670c2e 0x19a40c888ab1166) (w 0xfcc5e3886487e7 0x225442888bf084a 0x12430b8191110e 0x2cd47958b088323))) (q (q (w 0x10ac1b3836509f2 0x25543a7871d0c86 0x174c3c2877d0f12 0x22b445d883d104a) (w 0x22243f788970f76 0x1dfc4bd8bdc87e7 0x1241f9842b8ba6 0xfcc74888be87e7)) (q (w 0xb2c04780d71d6e 0x2ec414482c9124e 0x185c30e8041048a 0x8342b283170cd2) (w 0x8360c88f8f0422 0x84418b8041124d 0x3a1441e43f39f1e 0x191c444889710ce))))))) (q (q (q (q (q (q (w 0x2cfc41d47db8092 0x64410683f30fb6 0x64602486170cd2 0x8362eb895314d9) (w 0xfce45a88ad1176 0x10aa0efc96b03bd 0xd641f981df0482 0x185c15f819115e6)) (q (w 0x2bcc1ac820d0c3a 0x255445441df8322 0xd64308856503be 0xafc0c8831315e6) (w 0x255445341df8c3a 0x1594579835903be 0x64418982bf0c22 0x8364f5887883bf))) (q (q (w 0x22241f9c43b11a6 0x2584456442b8092 0x22ec11b83010856 0x10ae45a886710a6) (w 0x26642f582d31271 0x262c427466992f6 0x19a43bf47db90c6 0x12446989870ba2)) (q (w 0x3b9a334c42b0876 0x3d9c2f483ab0932 0xf061e0896912f6 0x3b144bd86b10fb5) (w 0x1f6e21d896910c6 0x77c21586690781 0xf060c886170c3a 0x22b44aa835908dd)))) (q (q (q (w 0x1dec3bf442b8876 0x77c6aa83ab0b9e 0x1041e08f8f0aca 0x77e0c8843b0c2e) (w 0x2f742f582411e31 0x10ec077846e8783 0x2bcc1ac853c81df 0x14bc1d58ee70932)) (q (w 0x18443cb85650eb2 0x22cc18982bf0782 0x64430b81df117e 0x1dcc1d58d548783) (w 0x1d6418b8d831156 0x1a8c5c5879710a2 0x3bc06b83c110ca 0x77c45988bf1172))) (q (q (w 0x187430b81910876 0x165430341918082 0x17a4790877283bf 0x182a1e0c97b0eaa) (w 0x6460c8853d9d26 0x19a661182130c15 0x399a3bdc231118d 0x283424648058a36)) (q (w 0x20144128b090dca 0x22ec3dd87ef13c2 0x307c4cc82a70c3a 0x25743c4864305fe) (w 0x225c42985d30efe 0x185c30880491112 0x13a44d28e66891b 0x174c3bf8999091a))))) (q (q (q (q (w 0x184418a80491112 0xcb2246c1910c2e 0x20161108175169a 0x231c6298d6d0409) (w 0x13b41a187d70f76 0x15945228cfb1332 0x1dfc3c2876b091a 0x187445d88530ba6)) (q (w 0x185c4448897084a 0x1d54299448d8092 0x124c2ea83ab0efe 0xe8c1648b89036e) (w 0x15942c9804701da 0x22d41888c65048a 0xdcc57943a38c2e 0x3bc07680470757))) (q (q (w 0xe8e0c883a3091a 0x12362128b6510a5 0x1f5c30882ff14ad 0x124444889710ce) (w 0x222451a88968a67 0x31f441249278092 0x249c119883d1bda 0x123429985650c0a)) (q (w 0x22ec0248889112e 0xfcc30b88670c3a 0x185c02488890746 0x32ec3548f588747) (w 0xfce27c83650eaa 0xa2405682910ab9 0x31941228d33150e 0xa9c1f988530622)))) (q (q (q (w 0x22244aa87d70f76 0x1dac67d877f112e 0x1e143a784f902e6 0x22b42b380490b9e) (w 0xaa21f9c8bb116a 0x13e41f98867124a 0xd943aa874f0c86 0x1e143be878906ce)) (q (w 0x173c21289550efe 0x1fbc0248889112e 0x22b42b387d70f76 0x10ac154c8bb116a) (w 0x22ec1d188ad0ace 0xe8e30e8617116a 0x3cc21f9c9ab1e85 0x12c409d8e59122e))) (q (q (w 0x245c552442b8c16 0xfcc5188ca50926 0x14ce21584b11356 0x100424982bb1461) (w 0xaee30584b11846 0x245e2158191008e 0x245c7ca8915008d 0x14ce21581910a66)) (q (w 0x11c51283150919 0x22244d586070c16 0xaa4246c049112e 0x6441d185331f52) (w 0x2a9c60782a8922f 0x12424689170d22 0xaa60c883a30a66 0xaa430584771d39)))))) (q (q (q (q (q (w 0x172c24842a98746 0x17a416584991676 0x25ec1d1c0ed0bd6 0x64402385d70efe) (w 0x3d0410c448d8552 0x1dfc4cc897b0bd2 0x1f842eb85f307ee 0xbfc02484790f5e)) (q (w 0x9e2299c5930c22 0x2a62348cc310e86 0x13b47b787e196e2 0x17ac4cc86e513da) (w 0x245e4bd88d50bd2 0xf9c493c4791e8e 0x1dac2c9861105fe 0x260c3c486430f0a))) (q (q (w 0x14cc2e9877f12ba 0xd0c22449538552 0x19b4318895580f6 0x235417084a50c9e) (w 0x2743f485eb0bd2 0x213c34885f3012e 0x1c744c18ad912a6 0x1df44ae897b11ca)) (q (w 0x319430e85d30efe 0x10942c9861105fe 0x123427482a90a66 0xe6c160849292a7) (w 0x61c0b5851b02ba 0x9242c9861113ca 0x245a160c04309d2 0x175c3bf87850ed6)))) (q (q (q (w 0x1ec43f1839b9126 0xaa423c853312a6 0x14ce24683e70c3a 0x1e144bd876b1621) (w 0x237c4a9c5cf0efe 0x1ebc44088850ace 0x1e143b5892691bf 0x25744c187890c86)) (q (w 0x18741f3853311be 0xaa402485d30efe 0xb0a493ca9f091a 0x249c2b2860514e6) (w 0x1dfc16587550492 0x181615485d315ca 0x13bc1a18c971edd 0x1f4c3f485eb09da))) (q (q (w 0x12944bd89990f6e 0x25ec680847913ae 0x8c42e9877f18a6 0xaa41f388df146a) (w 0x134a3dbc61d0092 0x3e9c42744d3825a 0x28d43bf822f0f6e 0xf9c46f84790ba6)) (q (w 0x1fa402482a9091a 0x1816299861d0c0a 0x1ec43f1839b10f9 0x187402484790c0a) (w 0xe6e154848d07ce 0x28d465d836504dd 0x25ec68084250c9e 0x8ac0968e5e84df))))) (q (q (q (q (w 0x1dac4ae895315ea 0x34043be871d0f0a 0x18162e7877f12f6 0x8ae11584d31cbd) (w 0x213463285650c09 0xf9c1fb8c2b04de 0x25ec3f387d10f6a 0x173c3c2874f0efe)) (q (w 0x220c448861d1162 0x14cc1cd88a70092 0x16a21cdc2a9091a 0x123665586570ad6) (w 0x15a46788ab50b4d 0x474615864b091a 0x39344bd876b0e3a 0x1eac3e287dd008e))) (q (q (w 0x1dfc3c2877d10b2 0x174c1fb82e305a6 0x25ba269c04915ca 0x1f7448b45338092) (w 0x1e14169876b0f56 0x14cc2e98ae50efe 0xe6c26983e708f2 0x218a269c1910552)) (q (w 0x1874269860599ea 0x216a269c2a90736 0xaa426987b199ea 0xaa41cd87df0736) (w 0x12644eb82a88737 0x11c57983ff1dce 0xe6c0c880ef01da 0x11c09c89c089a7)))) (q (q (q (w 0x1dfa30cc0ef0c32 0x1a8c42f85d50782 0x173c3bf897b1e5a 0x134c21d861d0c32) (w 0x134e1cd82a90322 0xdb42e88a4d10e5 0x3bc076804715e6 0x134c3ef80491106)) (q (w 0xe6e15481910736 0x126430383fd09b5 0x17443bf897b0bd2 0xaa41cd8c0b008e) (w 0x30ac13744d38322 0x1e143a7877f12f6 0x3a74305426f8bae 0x38042f383d48c33))) (q (q (w 0x134c299860b05fe 0x134c3d882a90736 0x11dc02343d58552 0xe6c0c883d50c16) (w 0x124c2a184e087ab 0x150e1fe84010086 0xf541548607151e 0x181a154c4d30736)) (q (w 0x27b443b439b8a86 0x6dc11782c887ab 0x18442b285310cca 0x1d643ca831501da) (w 0x11c45983a30f2e 0xaa430b88bf0322 0xaa44438895084a 0x109472b43a38092))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c3ca8887112a 0xaa430b88bf0092 0x20ec11989de89a7 0x6341438ded1012) (w 0x2cdc2b283970632 0x221c0c8804709a6 0x1dac3ca86bd05a6 0xe8c43286a30f2e)) (q (w 0x22fc30e88b90092 0x3a32143c2a90c2e 0x1a8c3ca82870b36 0x225421283a310ca) (w 0x187402488870322 0xa1e1548617117e 0x21945c58abf10a1 0x35c192813901da))) (q (q (w 0x22fc14380ef08ee 0xaa4023861d0c2e 0x29dc45f40ef8322 0x219442882370856) (w 0x11c0778aa71816 0x221c44a84250322 0x182a143c0490552 0x11c077828708ee)) (q (w 0xb0441d40ef8322 0x29e45d684990462 0x22fc28d89cb10ee 0x221c44a84250c2e) (w 0x164c3088e830092 0xa1e154885101de 0x87413a8c170cb1 0x1da436384a7094a)))) (q (q (q (w 0x19943688d5b0dc6 0x101c54c42c1884a 0x1f543dc82c0872f 0x1241f388870fd6) (w 0x185c45f861d1172 0x3bc2c9861105fe 0xb0615488511046 0x26645b887670b5d)) (q (w 0xd0c29584ed06fa 0x3404170864f0c62 0x1f543dc85eb1856 0x185c45f83e70fd6) (w 0x8840778049110e 0xaa430e88b91046 0x28343a884ec8747 0x1e643a0864301fa))) (q (q (w 0xb0411c83a30f2a 0x1f5414388230442 0x225430e88b90fd6 0x184417f8049110e) (w 0xaa442880ef0b26 0x35ec66981f2850f 0x20ec2ad83531e7e 0x53c0aa82c10462)) (q (w 0x142c105822d07f6 0x13a44f28509134a 0x1247418851050e 0x187430b80430322) (w 0x164c30882a9112a 0x292c1ea419181de 0x8b45848822845b 0x1e543cc87410c86))))) (q (q (q (q (w 0xc4443282d30d46 0x164c30882ff0322 0x22e402480ef110e 0xaa430b88bf0c3a) (w 0x192c35381d48323 0x1a8c5b882e10b56 0x129456e85310bd6 0x1d9c3ab8795094e)) (q (w 0x1b443328d5b0e96 0x8b62b3842507ce 0x1da429881d50b51 0x29b43a5874d0eaa) (w 0x1a9c31483650ace 0x30ac68082e10c96 0x8e43ea82878bd6 0x644455822d046e))) (q (q (w 0x22e430b88bf112a 0x221c45980ef0c3a 0xaa43dc87eb0092 0x3e0c38183c68583) (w 0x33ec78d43a389da 0x1e543a68f830ae6 0x1e5c3ac85310ed6 0xe8c3b943d58ace)) (q (w 0x1e5c3a0874d0eb2 0x11e4160842b8f2a 0x8e42b383e70faa 0x22540c888ab045a) (w 0x187445c8617117e 0x12444388b301de 0xb0615487b90fd6 0x20ec432828b1f45)))) (q (q (q (w 0x185c45f88d50d46 0x1b9c0de44778552 0x13b40fb8cfb078e 0xf9c23c82a70ed6) (w 0x14c43ca87730e82 0x214423b87970eb2 0x64445585670582 0x22cc077861d1172)) (q (w 0x8ec1d144d38552 0x1d643b984d310ca 0x1e543cb87410e9a 0xf9c3ea847908ee) (w 0x644455822d0ace 0x22e430b88bf112a 0x221c45980ef0c3a 0x21443dc87eb0092))) (q (q (w 0x2ec21d1c2a90582 0x2194165875514e6 0x291474c8ac70ece 0x21441d188230442) (w 0x64445585670582 0x185c45f861d1172 0x29b20c8c2a91166 0xd6445583c10e96)) (q (w 0x22e40778af30756 0x22cc30b88bf0c3a 0x6460c8843b0552 0xaee4d582bb1f29) (w 0x1fac3ea87b9050d 0x26ac15388951156 0xaa44598887117e 0x3bc0c885a30576)))))) (q (q (q (q (q (w 0xa9c3ea83d50092 0x2254455822d0472 0x168c15d88bf1356 0x221c45980ef0322) (w 0xaa43dc87eb0092 0x356c24c839a850f 0x22fc1438865046e 0x3bc0c885a30576)) (q (w 0xaa44438895084a 0xa1e15488510092 0x8b4351823b0855 0x225414389fb10ca) (w 0x1fac3ea87b908f2 0x22ac2b383e7110e 0xaec45f80491356 0x22cc07781910b46))) (q (q (w 0x64402186190552 0x1b447ae422d81de 0x8b46b588b8850f 0x3be0c880ef0552) (w 0x2c2a0c8c3f704dd 0x209440283f507da 0xd641ba84650a36 0x5cc04f8ca10a16)) (q (w 0x286c5058a19183e 0x1dac472871d0c86 0x1e143be878912ba 0x109411b85d30efe) (w 0x22243f787d710ce 0x139c2c48853112e 0x33c44028812845b 0xd641ba84650a36)))) (q (q (q (w 0x3d1c65085f30a16 0x27c0b98d6516e6 0x190c34882731206 0x1e243b588e50e3a) (w 0x174c3bf87850efa 0xbfc2738589084a 0x9be29987b115aa 0x25c314866d12a9)) (q (w 0x30ac348864b0c9e 0x17cc4ae897b11ca 0x174c1fb877f0efa 0x1eac3e287dd10b6) (w 0x8dc118823910b2 0x1624024826f0b86 0x8b456a82ff09ce 0x185c7cf8ad505fe))) (q (q (w 0x8b45dd804901de 0x1247cf8ad505fe 0x2222116c0ef0c2e 0x185c024820d841a) (w 0x215a137c43b11a6 0x9bc4b782a993d6 0x33d4024843b11a6 0x3bc1168f9f04de)) (q (w 0x218c67a88ba845b 0x187430b8f9f045a 0x33c439c422d81de 0x27c04e8b1316b2) (w 0x1c74505827502f6 0x1e143be876b11ca 0x219c2e78301046e 0x22243f787bb0fae))))) (q (q (q (q (w 0x9be42988ad112e 0x1f7442d819110bd 0x25bc15dc7ab0f8a 0xac402f86aa8583) (w 0xb6450c85f3055e 0x1ac416082d30602 0x190c3be88e50efe 0xaea02fc5d10f12)) (q (w 0x2eec4b7805f046e 0x283a02fc52d04de 0xaee43385d1046e 0x2e440b482431055) (w 0x11c6c280a50ff6 0x204c2c8853f0a82 0xbfc0b981790c22 0x4cc047827504ee))) (q (q (w 0x288430841338876 0x9b617f826d02d3 0x341c0bc8def09dd 0x30ac680826d04f2) (w 0x239432181330462 0x1e244cc897b0e9e 0x17443bf87850efa 0x25bc3d587dd10be)) (q (w 0x17c4e0808f0576 0x12430b8f9f08f2 0x28644da86c68267 0xaec09982370602) (w 0x17c4e0808f0876 0x11e402486171f3e 0x4ce30b8f9f1782 0x8dc3ed8a351125)))) (q (q (q (w 0x218c45d8885109e 0x3bc7cf822d0266 0x4ce02486170c3a 0x2dda116ccd116dd) (w 0x16b2136cad5062e 0xc2c01e821b0456 0x193436a86610e16 0x25ec6158d010c96)) (q (w 0x33ec3be871d0efe 0x4742e787850ed6 0x18442b28591008e 0xf63ee87ab05fe) (w 0x16b2115c5911f1d 0x1aec3268cab0e16 0x33ec60f8c2b128e 0x1dac3a7871d0c86))) (q (q (w 0x1df43c4895d12f6 0x173c2b2877f0f0a 0x11c01e811d1c0e 0x219c42d8e4d10be) (w 0x21643d587c50fba 0xf6115826d04d6 0x5cc59a808f0d99 0x11e44a384f90e72)) (q (w 0x159418c811d084a 0xa2c68e42c19c0e 0x5dc7ab8825107a 0x13e416083030436) (w 0x185c44487d70fde 0x381c2b283190092 0x1e243a7871d0c86 0x11c2e787850efa))))))) (q (q (q (q (q (q (w 0x8ac13688ad112e 0x12430b822d007a 0x11e401e8cf508f2 0x4cc30b822d0092) (w 0x2d444e042d981de 0x4cc16c830b8456 0x315c16042d981de 0x1d3c38e864309f2)) (q (w 0x174c3c2877d0f12 0xb4c3088565008e 0x1fa43e988a91c02 0x224c43188bb110a) (w 0x9b4115830b05b2 0x18740778133045a 0x3552099c0490c2e 0x10c30e872f0b8e))) (q (q (w 0x1f941d983bd0b1e 0x4ce07781330c2e 0x39620d2c43b0349 0x8b62588c231d1e) (w 0xb06334860b008e 0xaec16cc08f1381 0x11e4676885304de 0xf2137c02f0092)) (q (w 0x12423c805f19ea 0xb047cf826f005e 0x11c09e89c0807b 0xf402fc60b0a7a) (w 0x28d201ec0ef0266 0x224c431884f046e 0x17c02486f1110a 0x352c5a5426f9f3e)))) (q (q (q (w 0x3bc099803d04de 0xf607781331a9a 0x28a2099cf9f01dd 0x221c132851b1396) (w 0x1b84695882305a6 0x22e407780491aca 0x4cc43288bf0c3a 0x21da132c03d0c2e)) (q (w 0x5400d89cb128a 0x20ec40482270b42 0x221c44a8b3f1436 0x56455885110ca) (w 0x544e0808f1431 0x34ac411826500a2 0x359436386e10df2 0x3bc02085910c22))) (q (q (w 0x22fc024861d1172 0x4cc4328851046e 0x328200ac03d0c2e 0x3bc28d8375030e) (w 0x34ac41184e71522 0x3bc2c48d650dc2 0x22fc30e88b910a2 0xf430b813310ca)) (q (w 0x3bc56a8d571382 0x712028c0150266 0x22ac3f587d50f72 0xb4c45c85651586) (w 0x1c5451b41c5823a 0x2604067879500ce 0x225430b88bf0932 0x99608b8f8a819f))))) (q (q (q (q (w 0x172c0b58261184e 0x202406784910b8e 0x4dc3638a1b044e 0x18446b28bf31aae) (w 0x225459f883b038a 0x2144024888701de 0x3b1c00a804710ca 0x185c09988bf00a2)) (q (w 0x286200ac61d007a 0x27044da808f0d8e 0xc0411b80150876 0x22fc099886510a2) (w 0x2cca00ac03d0c2e 0x1d3c3ca84f71e92 0x1ee46a98e6d0bd6 0x22ac16988b90fd6))) (q (q (w 0x1594023811d112a 0x2cdc136822b0616 0x187444380ef002a 0x4cc43288bf0092) (w 0x22fa00ac03d0c2e 0x8b44328851038a 0x15e402383150632 0x221c303860b0b22)) (q (w 0xbc02f88950092 0x5601e801501de 0x10c18d861d08e5 0x308c02286070c22) (w 0x3bc00a87e50b1e 0xacc35681be80a3 0x2e2406b863503a6 0x235c24b83430476)))) (q (q (q (w 0x354c2e384ed0cca 0x1b3c02888ab0e5e 0x10943ca878f0e82 0x22e444a82d30d46) (w 0x181c17f861d034a 0x184443283b3117e 0x163c1de87e51846 0x1ee43ea8887002a)) (q (w 0x124077852d007a 0x291450d8d46802b 0x1cf43b284cd13da 0x109445d876f0b8a) (w 0x214c11b88971112 0x18c31f88eb10ce 0x8a43038565150a 0x5430d8049017e))) (q (q (w 0x3e745dc8938807b 0x21642ee85190a2e 0x18fc30d86070aca 0x5402480bf0452) (w 0x17e487888480a3 0x1e5440a874113d9 0x17c28b86a31d32 0x159401e80510a32)) (q (w 0x18c31f861b0c0e 0x5405f8a850452 0x242443a403d8092 0x17c01e8e4f109e) (w 0x18fc47585190a2e 0x181c2b28a8500c6 0x8a430d80bf00a2 0x5201ec0150092)))))) (q (q (q (q (q (w 0x26ac512803d1d7e 0x186c3038049017e 0x272c4434015802a 0x1261f4852e807b) (w 0x146091812104e9 0xdda02fc6231979 0x20ea031c58f0b12 0x3baa067c8651a5a)) (q (w 0x18ec19440d78496 0x11ba077c2df0442 0xda099c471195e 0x98c66a808703de) (w 0xb6462241a58482 0xb344ef86b911ca 0x2034445817110d2 0x71641f88550462))) (q (q (w 0x230c16f849d1379 0x203403b88a51912 0x222c1498855053a 0x2262113c299107e) (w 0x21a416688ff038a 0x2154445829d101a 0x5c45818299107e 0x2fa0e2c293044e)) (q (w 0x11c2113c1c5187a 0x13145f0422d9c16 0x18842fe85fb04db 0xaee21388a484df) (w 0x21c14d8db301a9 0x17408088ec81ab 0xb061fe84e28203 0x1b443278b1f0431)))) (q (q (q (w 0x17ac7a0824d05ce 0x13bc5f6897b0bd2 0x1a412a42d99332 0x6140d8430b846a) (w 0x1094446439b82d6 0x23c445943a3884e 0x11221d5c8b91156 0x11221d9c88b1682)) (q (w 0x146420943c18dfe 0xfa66648dd087ab 0xb7631482dd0c95 0x17f42fd82f1156d) (w 0x7640cd8dee87db 0xda2209c4ef0b52 0x375c5e443698662 0x114c03b885504ae))) (q (q (w 0x442215c6bd1116 0x1b242df4111814e 0x2ada229c74d0e42 0x1102239c5ff0aaa) (w 0x2f54452444186fa 0x125e21b873688ef 0x2ac021837712bd 0x146414984d39252)) (q (w 0x12242ee85e11802 0x14fe75a80368a67 0x2d8226cc24909b1 0x188429945418932) (w 0x215468288c28a67 0x10c0554543907e 0x2b222bcc92906ee 0xd2443c45ab8746))))) (q (q (q (q (w 0x17ce62384490b5b 0x18663cd8e9504f1 0x16ae2d583a310f9 0xb1c161813b1885) (w 0x18fe66c88528c77 0x19665a080150b55 0x2292330cdb9008d 0xb4449046698452)) (q (w 0xebc2b8852e8d23 0x1b5608a814c8d9b 0x94a373c4db09c6 0x12fc56846f18b86) (w 0x54402a81ac8dff 0x1c0e1ef892a835b 0x350a397c42f0da1 0x116239bc031038e))) (q (q (w 0x106c39d47398982 0x13040f88c9c8e77 0x10b45bc4751993e 0x25ec3b587e08ecb) (w 0x15323b7c6c70d96 0x109c322454d8982 0x1ec624e8a928ee7 0x1ed650082311a29)) (q (w 0xfb61f688f708e5 0x13e2239c8e11505 0x1ede0bc87850e9e 0x185c64e826d0bf9) (w 0x1f4e00b84108fa3 0x12323edc0611329 0x17a40828a450ad2 0x54408c448d8bd6)))) (q (q (q (w 0x90465181e51572 0x46617785fd0bfe 0x46400a84b702e1 0x166208cc2ef0bfe) (w 0x166622a845907c2 0xc7a08cc6210231 0x3a0c30547df808a 0x1f9676488848fc7)) (q (w 0x2c9a3f3c7051035 0x17823f7c5ff098e 0x2c41258805853e 0x21ba426c6210912) (w 0xa7c28c80bf0ee6 0x2c421e89ed0bc2 0x1afc482824b1912 0xfb455589df0d72))) (q (q (w 0x213431087ef0596 0x201c56d88208ee7 0x338c1ed484d90ea 0x19c19d895890e7) (w 0x58c260873908aa 0x22466a6804690eb 0x3c0088d170f85 0xc640e58046914f)) (q (w 0x109c6ad41cb862e 0x1b5636a84da91af 0x24a426180a918c5 0xa3458748df89b6) (w 0x212c50d880291c3 0xf3454c480390be 0x23fe24e88a491d7 0x127444549099116)))))))) (q (q (q (q (q (q (w 0x245e67a8868921f 0x222c490c49d13ad 0x25162f488c2924f 0xe6655e83990abd) (w 0x32824a9c18702b9 0x255627385891bb2 0x2a542fd83dd0abd 0x11624accab709b6)) (q (w 0x16c24b0c0870986 0x35aa2d8cde70082 0x73c7b249698c3a 0x209c776886892d7) (w 0x24324b7c8af10aa 0x31244ed87950856 0x229440682df093a 0x2af42fe4981817e))) (q (q (w 0xb0c09d831e8bfb 0x23c49e431f858e 0x9b43f7498382e6 0x3bcc0be4987952a) (w 0x104a4c5cdef0462 0x9344c5441397da 0x2fdc34b84f11bde 0x126c24f84130c9e)) (q (w 0x26d62918c889317 0x26f614d808501a1 0x370c30f84c91989 0xe0c0b98a529383) (w 0x16bc250850b16ce 0x13b42f485650ad2 0x13ba4e5c221148a 0x10dc3b649df9a32)))) (q (q (q (w 0x152a507ce371417 0x11c423a85c707fe 0x4ec5d080470b1e 0x73c16182c7063e) (w 0xb1a238c241051e 0x9841318151141e 0xefa238c24108e2 0x10ec2a2854b07ae)) (q (w 0x84c4ee8a0f8b8e 0x90402281cd0586 0x162c57c41cd88e2 0x286612082c688e3) (w 0xd0631683410c99 0x2a623efc0430fbd 0x168c10a882707de 0x15b47a285a69443))) (q (q (w 0x28a65c685e8944b 0x28c609b81350511 0x11a525c62115f9 0x16ca2bdc57b0afa) (w 0x16403f457d8b6a 0x22f203fc0bb017a 0x38aa05dc6250e66 0x247423a40bd8a32)) (q (w 0xc642f08c2304f6 0x21cc2d9c61b0c16 0x306429e83f31356 0xa341314a4d95fe) (w 0x332413740818102 0x17f252bca950fde 0x159447a45fd85ee 0x180e260860294db))))) (q (q (q (q (w 0xb7664382dd04ad 0xf6c01981151ad1 0x181c2808474822b 0x27b44174a838c36) (w 0xaec4454a9f905a 0x2a9667988688577 0x2a9e42b8a9310b1 0x2b0e4188aa31031)) (q (w 0x1772564c6450d71 0x31446ff4ad18c3e 0x273a56cc91518ea 0x1ce24e0c61f1382) (w 0x2bce4e784c11c22 0x144c30f8f5b017d 0x1bdc4174af995a2 0x2052588c859102e))) (q (q (w 0x205641688570dee 0x216c41886f71031 0x21a437b8826905b 0xb345944b37907e) (w 0x2ca61a48835103a 0x35745948c2d0a1d 0x16ac58888150b56 0x215c616885e8a1f)) (q (w 0x147c6ae850f10b6 0x16ac56885130a3a 0x198a287ccc715f2 0x2172588c74f1aba) (w 0x2c4421688330fce 0x54a3f3c74b133e 0x284440d880f085a 0x143c4e087e706c6)))) (q (q (q (w 0x54e568851f15f2 0x2104424842d0ded 0x147c0a988291022 0x143c4e08ad115f2) (w 0x12f42168ac882a7 0x2be428f81531136 0x27046ae8ad10a26 0x25d444741538a1e)) (q (w 0x216c41888471032 0x2b44289851f02a6 0x2f420a9c50f1382 0x21b44378e3f085a) (w 0x143c4e08d5d02a6 0x2b4428e85130a3e 0xe04278415395f2 0x5e45088163033e))) (q (q (w 0x1d3c4bf86c71332 0x147c413850f8d96 0x20423f3c97915a2 0x25e443d87e71486) (w 0x2b4428f851d02a6 0x25e441f86c71332 0x24341c747e782a6 0x25e428e896f1382)) (q (w 0x2b4428f851302a6 0x54c4bc88af0fce 0x22920a9cad10a26 0x226a1c7c899085a) (w 0x206c4008849090e 0x1f9e2e1842d10de 0x3bb428785571061 0x211c40c888f10b6)))))) (q (q (q (w 0x1f9c269850f90da 0x144c28f89c115f2 0x134e30f8ad10a3a 0x116422d84c916ad) (w 0x1784494895f0182 0x16e23f3cad10c3e 0x20cc424889b08c6 0x1a6c21681531036)) (q (w 0x187c26987e70a1e 0x147428f80210a26 0x27042118af915a2 0x206443a883082a7) (w 0x20ca231c5c30846 0x118c216881b10ea 0x108c57c8ad10a3e 0x118e30f85570b86))) (w 0x27044e78ab306a1 0x147457e89a1092e 0x54c231861f15a2 0x2a7)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1842008532686258180),(2,18791727109),(10,2089179),(12,145140367032329),(14,11275534473),(15,13423018121),(16,13423149193),(21,15089778950057228369924),(22,8744815148463740543149),(23,140754603040999),(27,13691617436),(30,1117009269243183173),(31,14942214005766452543494),(35,13825851550),(36,1630363545428959311),(40,1396146124410331167),(41,3210102798083458220057),(42,16107577515),(43,77380587588830132409155764),(47,139104395952329),(49,1148549312391217351),(50,126033542186047456325828627),(61,10182836931263069331474),(62,10182981046451145187346),(63,693329840980653572514457526280),(64,6936800029964349186201),(80,10256777031044749778962),(93,732938186112922788551350059033),(94,136904701190297),(95,136904634491092),(98,616564265785075222772851482792),(103,9150422829055064604692),(106,9187437914944326279304),(107,1711470121371533365),(110,4828646273487268707177574793848512929522040836),(116,11437373169107428753433),(119,4612194975766976831529),(121,9335034398177932574875),(126,175926021586973),(128,1541626556400713137604820620853252),(131,130869614557032126341136409),(136,64987585052536519821303944),(138,1153053459828244637),(140,139104932552885),(141,4612194985664594796585),(152,130869688371029469389119510),(153,140754602877138),(163,1297054836638056472),(166,88521290514584),(169,1139547611097374803),(171,104466222637223),(172,140204444131481),(179,1315079681447624741),(180,1612428867082706982),(184,1144051209248342203),(190,1324087980348211239),(191,1324114368627277863),(192,732949363068065809792615391240),(196,72846340749794557503545480),(197,8671014676765800259753),(199,1044962122311262374),(200,2535600813079015836401664679526404),(202,71939646596776409353871518),(207,1333094629511577608),(209,1950085029682249736),(210,71636714043979869497786549),(211,195730117034069),(212,1085495069048946846),(213,8597200656330323738793),(214,8855265911731607879816),(218,72846340749793457857699976),(226,9372067513309244891305),(228,1148531167295135902),(229,77077581330124838779936937),(230,75264303209102596143227032),(232,140751448563871),(234,163831125254187),(238,1914088669464338473),(239,140754603008175),(240,7527113854721228750996),(244,28186746972),(251,233653805047855),(252,1333126515751460872),(253,117112149319766),(257,126941269622481847776002086),(258,13135396861812385611816),(260,1657464312124285038),(261,1044962122311262411),(262,1135023667752697977),(266,1657464316956573806),(268,230284051237417362433687814148),(270,1441220604396412969),(273,11216124826914795126824),(274,138554573168797),(275,9372067513309714874537),(276,136903896236219),(277,140203504623791),(278,968389382431424665),(286,14351828127814722674706),(296,463908148705927209),(306,76171108344370893684162709),(308,9335020892327054221465),(310,139103053521077),(311,139104932954293),(321,855784546662342809),(322,574474002033287802400930152614),(323,369329257996238886),(336,614082641722238621718240624804),(340,900822188176351290),(342,127008023134415),(347,11584834533905645518874),(349,139652608196691),(350,14698586312),(351,140203236221103),(352,140753529069728),(363,139104932520117),(364,126035128759175025682071556),(366,51176819464273243414784537131453825028),(372,2515206976177037316018260806860804),(382,195730117132488),(389,1387137824704372755),(399,76773726363573865208463530),(402,9408920470160737034395),(410,15495544278082228994074),(411,3763473600595984793604),(412,15532527845919515246659),(416,973041726472136837596660678660),(422,11953868503918762827842),(427,1017916331734122660),(432,1612349146651025481),(436,12027664488512367419461),(437,12027736546106405347394),(444,1121523314298626201),(450,4169446102449175216201),(452,5030631862445380626379100524970136),(453,12101424440460393652249),(454,990902432296378528),(455,139652608213075),(456,71334740848004541286244489),(457,77380661344270783220236470),(458,8855491124149307170868),(459,202324166189097),(460,594282856345825800509789216920),(461,8560118013150130151560),(463,139654889513020),(465,119861129420883),(466,7896161336632336138290),(469,108208011521562439939194918),(473,12544930002089819013140),(475,51509674140281321121478704853852225540),(480,841854844054084389118438572069),(483,1486237360290619461),(490,9187519004478375608489),(493,1153053459828244640),(500,9445872497955345768629),(501,25692219556204164505796614),(502,140754468823227),(504,2089281327771039405301756061679620),(505,140754603008187),(506,1540292101295194191),(507,8389599277),(519,1513254010252525640),(520,54500619650197871383622213826284421126),(521,61151708623732727290889177053299605508),(528,1080978823360118984),(532,17114734827),(533,1042422289055269142750961246233),(544,231464245035081),(550,1612347497383321638),(553,8539174248719281661762457749815300),(555,9445872497405590020283),(565,41210936227062727977212859578256916574),(568,8671010170416655884454),(569,4464575984433589985302),(571,1896155095730151474),(577,12765709898993914953754),(579,31133049917338539434254361),(580,140754200109225),(581,76774611865835098239860818),(582,4338012231458949414606538594071917519848914948),(587,968391031027826840),(596,1387141124380139545),(597,307037240588836579333829165060),(605,140754468692155),(606,11364230279586041364582),(614,3547447),(620,103366643785882),(641,3800421132487614603289),(642,127007418802334),(665,1139547609352544425),(670,17181958319),(671,61662153604879651886669980),(672,118211795779677),(673,11364338402261116289044),(678,1153060609002922197),(680,132507057873052),(685,138554573168874),(686,13577938677308997992558),(688,1071985917353828522),(697,1612347497383387183),(700,69521167687169557801648280),(701,132507192090782),(702,132507192074460),(704,140204444147881),(705,132507192058014),(715,127007486206135),(716,8744747599968431603867),(720,574461911299320603914576052360),(725,119861130461267),(726,1135017065582338117),(728,594283460734921598935651106952),(729,1148557009912258743),(731,17113669695),(733,138552223965364),(735,487341180215430467547065320298431920603140),(738,28991701042),(740,56826302738956091120042057),(754,8389165115),(758,14021056788617881100317),(759,64684541936387269961408664),(761,102767992727026588422127636),(766,9445872508402115453085),(769,1139543212715319484),(770,1080966173539901552),(775,1148554810351870127),(780,93699647064350406463643686),(788,1751936540138848260),(789,8389599285),(790,1769950938648330244),(791,1042464293176252539581551919108),(792,1787965337157812228),(793,1805979735667294212),(794,1823994134176776196),(795,14794631044877875544068),(796,15089787958356128956422),(797,76775607935975732257636522),(798,15503868087),(799,1135009372893061174),(800,14227791877),(801,3547457),(802,27716632626),(803,102266662002809),(804,3252489),(805,14315015698961427202052),(806,14499483139698522718212),(807,14610163604140780027908),(808,14794640053176776130566),(809,14942204997467551956996),(810,124824616366432827151122451),(811,14351918195407746891782),(812,14363033683),(813,14610172612439680614406),(814,208919693000829),(815,127242468005662085500534803),(816,8892371085554523357342),(817,28454830130),(818,28253503538),(819,28723265586),(820,1144051208778375258),(821,2367765),(822,3252501),(826,3449113),(828,3514649),(829,2793753),(831,3514715),(832,3547451),(837,1769943243812044837),(838,3252517),(840,14499483149046451929092),(841,3186983),(843,3252519),(845,75263528436841002149552264),(847,3449129),(848,118210788769875),(849,25502392379),(850,3547433),(851,3186987),(853,53171269989662569628597167924030169106),(855,3383643),(856,3416379),(858,3285297),(859,3416411),(861,1612349146651091017),(862,3449141),(864,108206756962795046262595642),(865,3547445),(866,529889116310761553898064273463),(868,3449143),(870,1630361895893164111),(871,3383611),(872,27985068082),(874,1153035864621957272),(875,1139540462862295221),(876,2679077),(877,14905252970223303507998),(878,23891124265),(879,828762948898160661),(882,991268),(883,140751448293528),(884,594281949503896141948596985914),(885,2679109),(886,3252549),(887,3318085),(888,1387154318989631508),(889,3252551),(890,11806425146921314607145),(891,45083936596009),(893,3449161),(894,3481929),(895,117111747322016),(896,108208158978402740492623910),(897,968391031631945876),(898,169328750534697),(905,544986138151632969),(906,3449173),(908,17114734823),(909,113262516822174),(910,3383639),(912,3449175),(914,136904701452472),(916,68723436593193),(917,76171182144862937689981130),(918,562982942327324692),(919,229254013411378),(920,1603318854296428565),(921,10920981438528873594905),(923,9335124487216131694765),(924,139102516822164),(925,959379434062266504),(927,140754199945369),(928,3449189),(929,1071983720074371111),(932,94909974836499244401467418),(934,3449191),(935,3481959),(936,140204712829101),(937,3383659),(938,3416427),(940,3481963),(941,3187055),(943,15168323765),(945,274854729019061305799199555590),(946,409875398403702825),(949,3481969),(950,15772303541),(951,93998594670005489399832580),(952,13209012797537443446854),(953,76473745627619976351752217),(954,13209003790334295916614),(955,1085498367852109980),(956,1135006073419169913),(957,66525956857909),(960,3449209),(961,131955422748872),(965,1414163272303042586),(966,130857655845051),(968,68723637977136),(969,563012079788154921),(973,1396149973305188390),(974,28186746933),(975,13909205359683929710617),(976,828762948696719399),(977,93700237486280254487330902),(978,1040432681274720406),(980,118211393167510),(982,544975691784421384),(984,562999986905301065),(986,3210102802481504755737),(987,1697917539570868265),(1000,140204713017525),(1001,446469076174420962374633225212215601266694),(1005,36572699497683416791547923),(1007,139651869827254),(1008,940945655644488522878473805828),(1009,1153061706232447158),(1010,8855491114249071943764),(1014,124258908332215),(1015,140754468823228),(1016,544969643463589910),(1018,563012083211010128),(1020,93701048998870216717279254),(1022,8744752085973725454484),(1025,93700237360177263883894871),(1026,9445854462114144780440),(1034,7379535397981833019464),(1046,7896044232045700497490),(1062,77380440014810462590140440),(1081,633897843264250961808487530670),(1082,9335011883469941129257),(1096,1153061708111397022),(1107,170436516552711),(1122,1044962122311188649),(1123,8120844338),(1124,1135009366853320762),(1125,22885146716),(1126,14462598659850004201478),(1127,193138595101778536932424335364),(1128,2089281327771555914135819929124868),(1129,127008023134409),(1130,25502392373),(1131,563000537063792690),(1132,139104127639708),(1133,2761003),(1134,66527366266918),(1135,9445701356771123585176),(1136,7932955736241769693337),(1137,2916517),(1138,3383607),(1139,76171477256712379035877500),(1140,495452587819458601),(1141,1657386791521067049),(1142,188186834870841032338734891012),(1143,1387141674270367785),(1144,1612350796187099174),(1145,8744675526429528965284),(1146,8781708649255677542556),(1147,1139541013624758459),(1148,1144042955796766823),(1149,1878051627853299732),(1150,129208120131762),(1151,1144034160508903509),(1152,11437445230550093021225),(1153,11437373172956055093273),(1154,3481957),(1155,50033483915314),(1156,1144034166347636829),(1157,140203705983135),(1158,139652205445189),(1159,1144030861974020187),(1160,9371783757939310239764),(1161,1711484419116605524),(1162,140204713058511),(1163,139650460000377),(1164,1612350795918204966),(1165,140204444623086),(1166,131404995747998),(1167,508967237945057321),(1168,68727597654101),(1169,130857655943355),(1170,20106804756345199368739488912499589124),(1171,1144030861974249563),(1172,14430150806),(1173,120960709206164),(1174,17114800312),(1175,195718774595620),(1176,3383655),(1177,1387177408666705956),(1178,1612347497383649359),(1179,544982289659494420),(1180,1603391430989619258),(1181,16712081639),(1182,1121496924677259414),(1183,1017911383462019115),(1184,186923084324869),(1185,1540287703517159503),(1186,208924256993372),(1187,13209409044479287640143),(1188,544958097450631176),(1189,7932928714643804070041),(1190,19931889700),(1191,3088753),(1192,8120729636),(1193,8523413673437543342244),(1194,1148547113099542726),(1195,306277763701448740),(1196,1153060608935370924),(1197,136904768397481),(1198,3416405),(1199,14430150854),(1200,117112082702493),(1201,3514709),(1202,1040432131384615062),(1203,11584834533905645584426),(1204,17114734799),(1205,129205234262170),(1206,544982289659494429),(1208,2547833),(1209,4058747614811979849778),(1211,118211795796118),(1212,1148557009912471767),(1213,3416445),(1214,1153061708514517182),(1215,3481897),(1216,628948804075701310913549869109),(1217,1121496924676218903),(1218,1139515171880214682),(1219,140754468823221),(1220,136902688022697),(1221,151404399075434216276332814779799308473754273824535224200927952900),(1222,2629753),(1223,990909030104408265),(1224,127008023060630),(1225,140754200436937),(1226,4464440851152175808532),(1227,139104396091548),(1228,3416421),(1229,1607825203843858440),(1230,14429634643),(1231,3416373),(1232,140754199961781),(1233,140754200436967),(1234,71939646596776409353797790),(1235,9150409311109021220904),(1236,8781695141208057897161),(1237,140754603008207),(1238,2924841),(1239,10330505466592283009044),(1240,1148521271623344282),(1241,8781695141208057634985),(1242,139104932667561),(1243,1531274456545771597),(1244,2916357),(1245,3136315827836806266900),(1246,9187437914944057819272),(1247,136904768413877),(1249,563000536661114953),(1250,77380144830941916288123055),(1251,14832795845),(1252,130307833176236),(1253,34714767708336750579346995862575158112743128899612),(1254,70126220762173494508462216),(1255,1153060609002741948),(1256,76170481055971205122007193),(1257,14228742341),(1258,562164749208782972361513193563889130848260),(1259,8389599324),(1260,23958888540),(1261,8389361732),(1262,15772303547),(1263,62125158744100),(1264,544983389372342325),(1265,544986138151632916),(1266,127558852665513),(1267,46734747664404),(1268,991300),(1269,8120868937),(1270,23891451977),(1271,12544200349122673680409),(1272,8781690634857973596329),(1273,169328750534692),(1274,1441184320042999840),(1275,66527836299302),(1276,98966449619093),(1277,140754602647735),(1278,1396149973036736534),(1279,1396163716932083743),(1280,12617964804669589348377),(1281,11807303349947760787501),(1282,175926021562405),(1283,163424407381515613988601249796),(1284,1261037034668236822),(1285,129207046414517),(1286,23891451981),(1287,8781708643209840279722),(1288,1612345296145539113),(1289,124835942824942064489250820),(1290,139104396083413),(1291,64987548177061670326337688),(1292,846779546430947482),(1293,1396163717200535577),(1294,1477228511432826888),(1295,23891386441),(1296,1657464312124285007),(1297,1121499673590669476),(1298,1657521483037859919),(1299,23958888508),(1300,4612109407376003186762),(1301,2793540),(1302,382851053202612249),(1303,5503336484),(1304,824256599485063327),(1305,130857387475127),(1306,66526292647986),(1307,1531274456680013844),(1308,17181958255),(1309,109418781416517717155233836),(1310,196828622020711),(1311,117655865040903),(1312,1531274456680013892),(1313,23891189801),(1314,202317723713577),(1315,544987237797502998),(1316,12617996332616565317657),(1317,139104932520089),(1318,77380661434361470082932951),(1319,544986138285875220),(1320,3088727),(1321,1333127614860410888),(1322,1387141674136051732),(1323,1153060609539793077),(1324,227054654513205),(1325,1414164371814653978),(1326,4464526443738177118233),(1327,4612068864531580231721),(1328,628946084140046037994810695762),(1329,1612349146650828841),(1330,15385543939646674059300),(1331,111232982473814758109184048),(1332,140754602025023),(1333,1387141674270367780),(1334,8670987632074533601391),(1335,1333157302144147464),(1336,7859141737248246145160),(1337,199023081144427),(1338,4612100382582012002345),(1339,68724980146226),(1340,563000536795357257),(1341,12617996334815924117529),(1342,563010433741979690),(1343,127008023158985),(1344,1148548760689107102),(1345,9408961002007695122582),(1346,140204444573927),(1347,1080995317913796767),(1348,139104395853984),(1349,140204712788128),(1350,1540340480276619346),(1351,14832083065),(1352,1071984270166999209),(1353,50583239802953),(1354,1153060608600146101),(1355,140204713058535),(1356,202317723467817),(1357,140204713124078),(1358,1387141674538803236),(1359,1603398028999688244),(1360,1139543212782231701),(1361,3959857193),(1362,139650460450867),(1363,7822320309439080054842),(1364,170428262178854),(1365,102266795630643),(1366,1053944575775555645),(1367,7822248249102035091608),(1368,140204444623080),(1369,112712626946228),(1370,12617996332616565530703),(1371,16980353196),(1372,139103053717676),(1373,140754468692181),(1374,131957302050973),(1375,127006345191574),(1376,8523251547150365376681),(1377,963869287578779707),(1378,563012083210911804),(1379,563012083210747952),(1381,124259512541362),(1382,1139515171880214698),(1383,129205368488123),(1384,139104932995304),(1385,17114316911),(1386,140203505017022),(1387,1135006073419169829),(1388,1153061709319905463),(1389,1153058407294771353),(1390,13208377722364716834889),(1391,71335294344894647226482863),(1392,508965585724760105),(1393,25301065788),(1394,8389599292),(1395,66528037683280),(1396,1540282755714834502),(1397,1071985919434211494),(1398,1396176911071592495),(1399,963886874597425235),(1400,8560329699926614810820),(1401,1153060609002741970),(1402,61151384105179069270170928944595042310),(1403,837769598329626706),(1404,139104932995291),(1405,6936791021115223081113),(1406,140754199961753),(1407,140754200355017),(1408,128656686538949),(1409,139650460467263),(1410,1845887460767726323996291728719876),(1411,8560329705974331408550),(1412,1441214007326769193),(1413,1657386792661942313),(1414,1845904795555053787171227095318532),(1415,7932955736791659724953),(1417,255041944849009795357267329028),(1418,229254281846834),(1419,118211594346649),(1420,118211795673241),(1421,1657386792460804137),(1422,15385543939646674059305),(1423,1787979085415235588),(1424,1751946989861388292),(1425,72544035516921255206125680),(1426,1531273906789957709),(1427,1153060608599883932),(1429,68623119475399427754960492644949606404),(1430,10920801280799883444249),(1431,1387155418031472669),(1432,1387155418434150429),(1433,15533275520426828275762),(1434,1540282755446382614),(1435,1144016572014461010),(1436,1333126515751460900),(1438,196825936937063),(1441,33618507613225017479224233736771504560341063434246),(1442,99135717629538678218235929),(1443,1261054626854281224),(1444,1531274456545533971),(1447,57495804275338517997267879484906291226),(1449,15772303543),(1450,128656552321223),(1451,128106796474565),(1453,208915598368821),(1454,1540282755446251587),(1455,117111142907987),(1456,120960709206212),(1457,1540282755446284355),(1459,107597386669564494705139740),(1460,13624737989),(1461,76775645036653104183443577),(1462,11584834534455803854867),(1464,14020088490508136546308),(1465,188022327492615),(1466,139102651064468),(1468,45083533918249),(1469,1747441190875791432),(1470,121510330695877),(1471,117661368910023),(1472,14698586260),(1473,1612350795918270511),(1474,16980582613),(1475,1441214007326769199),(1477,68723436609562),(1479,544968543817842708),(1481,139104395952316),(1482,12765570287955625025562),(1483,120960574963781),(1484,990910129817362633),(1485,1387141674135920659),(1486,1540278906216013846),(1487,1396146124410445846),(1488,100065961246871),(1489,140203236384958),(1490,1616854395814469673),(1491,1513254010252492869),(1492,1855516035516899364),(1493,208915598319661),(1494,5503483954),(1495,1459212463790161989),(1497,140753394958541),(1498,963211045192985788600021024774),(1499,1441220603456757785),(1502,68725651185705),(1503,1342104577746755623),(1505,136904768438330),(1509,215427258796989490060163694611),(1510,8744603470484557111450),(1511,1139547609620758709),(1513,208922041360444),(1514,231453305266226),(1516,1153054010523590816),(1519,369327608728797206),(1520,139101912670389),(1522,8560325195776761823368),(1523,31133049957880832020783129),(1524,7859159753297432559769),(1525,9187437918794227794073),(1526,23891189805),(1527,140754602434719),(1528,1153061703145193624),(1530,68724980097074),(1531,210470662272342588258800156676),(1532,1724175668055703886471264297074692),(1533,136902688047273),(1535,1333127614860410916),(1536,140754199847065),(1538,1747425245675192357),(1539,25692736060538478311809030),(1540,17114800191),(1542,8120606761),(1544,66526561099826),(1545,8892393622247847714991),(1546,68727597391925),(1548,17114833086),(1549,140204713017557),(1550,1531271707766530077),(1551,12545227169837714227229),(1552,1531271707766693965),(1553,17114833134),(1554,544996034964021289),(1555,6678523088336269287572),(1557,208915598581837),(1562,17114800318),(1563,230905831194677),(1564,140204713033918),(1565,1042465502360470704025203949572),(1566,136904701313193),(1570,1396148323769294870),(1571,1531292598890307604),(1572,1711436583985127484),(1573,1139513522209980564),(1574,12617996332616766644249),(1575,140203907727550),(1576,1153061708514123951),(1577,229253879095315),(1578,11584825526704914251795),(1579,175925887361063),(1580,1765440743830519847),(1581,1657386792460804144),(1582,25503178877),(1586,140203705983159),(1587,12544168821175697825812),(1588,140203907686590),(1589,131954214576300),(1592,1040444776170946718),(1593,1153042464846110879),(1594,140204713058494),(1595,99135717566478937183559705),(1596,195717969240100),(1597,11363757328497979400217),(1598,66528037683241),(1599,27984830505),(1601,162730741145638),(1602,12617982821817884336153),(1604,16980582632),(1605,25502392365),(1606,7932955736791659724959),(1608,10330568524683647590420),(1609,188186834760201105790816354310),(1610,103373488145590321424834580),(1612,8892371085556134215816),(1613,118211594346655),(1614,140204713017564),(1615,140204712829116),(1616,1148547113099509926),(1620,15906439365),(1621,2292105426830165765949484571869188),(1622,6288116494234483329109414207963177),(1623,140754602746007),(1624,103915929665685),(1625,117660563210391),(1626,7896035226496384942232),(1627,1153061708111536311),(1628,1396149973036736550),(1629,126045163792461872748347396),(1630,140753663393993),(1631,28253388836),(1632,9445872506752915439797),(1633,66526561083442),(1635,16980517051),(1636,15906611389),(1637,136901614280841),(1638,136904701288617),(1639,140203504681135),(1641,112162871140533),(1643,1062978719843958971),(1645,70126184003807081819349128),(1646,990909030104211609),(1647,124258908332213),(1650,208915598630997),(1651,2916549),(1652,208915598630989),(1653,1441185969645805593),(1654,140754603040951),(1655,614090803816416128958354473145),(1656,202317723590735),(1658,8389599291),(1659,8389042217),(1660,544986138285875268),(1661,202317723713581),(1662,202317723713583),(1664,208915598581789),(1665,12617996332616565383199),(1667,1441220607819104301),(1668,828761849184362533),(1669,1878102211831414909),(1670,9445854494003337691304),(1671,20770769650273719131777556246398287876),(1672,3416132),(1673,1351801),(1674,23019012146),(1675,1396146124611698710),(1677,170428262178838),(1678,104465954169001),(1680,7859159751647963676825),(1681,1071986469458690235),(1682,233653804859433),(1684,7859128224800700661913),(1685,11806479219253901189161),(1686,68723436593172),(1687,7822248250201748045976),(1688,968374537346662553),(1689,1148520721666203814),(1690,124259244089522),(1691,1387177408398270500),(1694,129758144315579),(1695,131405465313438),(1696,17114800366),(1700,8855513644349823500479),(1702,140754603040975),(1704,855784546662473897),(1705,563012082740985903),(1707,860289795624386711),(1708,837768498012176421),(1709,68725651423282),(1710,102266796671027),(1711,50583374045257),(1712,495452589698654276),(1713,9445854494003337691289),(1720,60755311630180695435149465),(1721,66525956890679),(1722,15385665521447409958971),(1723,136904768397465),(1724,118211795869897),(1726,837768495126519860),(1727,88521290481813),(1729,140203236245679),(1731,119860459299015),(1732,1144046262788341919),(1734,14832804012),(1736,7932919693699177447573),(1738,226507784683580),(1740,140752253853853),(1741,1135028614817333420),(1742,1135028614817333413),(1744,16712081609),(1745,9445881501854320738456),(1746,1860043275650916393),(1748,9445872475962764271764),(1749,17114734782),(1750,65893467783028445508092062),(1751,9408821380522433798327),(1752,66525956890677),(1754,118211795779732),(1759,1148557009375371451),(1760,145655974592827369775372087065332959723524),(1761,139101912670395),(1762,7859263338287885222045),(1763,16980517045),(1764,1139526716349587604),(1765,136901815607465),(1766,140203236188335),(1767,1053946229137195179),(1769,140204444623049),(1770,13577614378549717614644),(1771,136902688039081),(1772,1071985919098699943),(1773,77380587503252942792122541),(1775,129758010237141),(1776,544983389372465174),(1777,140203773452446),(1778,9408879910273146044591),(1780,9408879927315576242334),(1781,563012083210747945),(1782,1040435979809628329),(1783,188182603630526434778317717508),(1784,77380144857964063808143528),(1785,131407411994782),(1786,9445818463005819003055),(1787,9408915964910835785879),(1789,1153061706769293465),(1791,1148531167496429742),(1792,140201558532279),(1793,140754603008183),(1794,140203236450487),(1795,140203705950367),(1796,968391031027835033),(1798,1040449725516857497),(1799,8117535783462223683705),(1801,103366241058964),(1802,12544200348022960726045),(1803,1612347497383321641),(1804,16712081577),(1805,9298194960917522522197),(1806,1144019320927740062),(1807,842270998262964375),(1808,136905372278937),(1809,846777347407716521),(1810,24361189426),(1811,230284051237439880431824666628),(1814,138552223965370),(1816,124259512524978),(1817,7822252752701058416789),(1818,1139540462862434491),(1819,116558635663509),(1820,628943061087708304366296563794),(1821,1148550412171329694),(1822,15503868082),(1825,1414162722144378906),(1826,13209012797539591192614),(1827,76170812957749643903467588),(1830,963886880972759098),(1833,860288694569083016),(1834,102265185853589),(1837,1148531167496462510),(1838,9408857404369636933782),(1840,140201558532283),(1841,8338856165655434264734),(1847,463915845555773481),(1850,6936791021115222990996),(1851,136351924650042),(1852,3025536276505158893588),(1854,14020660539477282160760),(1855,828762948898160788),(1856,88521156264087),(1857,113812272791734),(1859,918837140468826260),(1860,45084540624951),(1861,824258248618221716),(1866,7896044216645155479575),(1867,113262516879511),(1868,563012083210739753),(1871,15168323771),(1873,76775423657685629755785329),(1876,139654888915012),(1878,1135009372893577279),(1879,495232236963554792860790767669),(1881,15503868085),(1882,6936804533563976687785),(1887,17114800360),(1888,1080994218401947820),(1889,1116992771199557683),(1890,1080963973643755579),(1894,136902687924377),(1897,5030532812734094830307495147503768),(1898,846777347407683748),(1899,990909030104015001),(1901,7822239234750920949799),(1902,208924256993466),(1903,1153042461490348181),(1906,970579147049783329211019296774),(1908,102266662002749),(1910,1396172513293557801),(1911,1035946125621264534),(1913,13209309970786117189679),(1916,76776087785532469097709736),(1917,113811936993429),(1918,140752253608089),(1919,113262516986039),(1923,229255557242922),(1925,28455182396),(1926,1613945),(1930,9445813942912980082839),(1931,1153053459425255575),(1932,1116991672023973949),(1934,983013855466622432636825837576),(1935,14698586308),(1937,108208159095515022501929030),(1938,1153061708514320574),(1939,9298122893429356421191),(1942,1711499812279394416),(1945,96722920826073209880674358),(1948,10805797016),(1949,140752253984969),(1950,14430027799),(1952,23891517517),(1957,1153060607593382069),(1958,131402847690855),(1962,140754603090107),(1967,1531305793096966229),(1969,227054654545973),(1970,103366643761306),(1972,1139539913106489500),(1973,1058443780376805540),(1974,8670987630975558926500),(1976,6973698017312745242760),(1977,6789226074625289781384),(1978,8117553797860666048661),(1979,107597534130900701794140166),(1981,9445881516149314109622),(1982,923348437818704008),(1983,1297054836503805975),(1984,231452701024309),(1985,1612349146651091011),(1987,124834799207883084621340695),(1988,1153061708514189495),(1992,77380661375809176966316238),(1993,1035930177266196582),(1995,2449701),(1996,139649251942449),(1997,93700606493219322716291184),(1998,13577884604426655481914),(2000,14647012062340782800900),(2002,76171182126819398229393511),(2010,628949710770066048277535948968),(2011,93701049016916508178088039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54c2d589790575 0x331c59b415395f2 0x371c0a98ad10a3e 0x147c6e3881488c7) (w 0x331c568851d02a6 0x1ae44b984bc89a7 0x246c2b28645105a 0x2b44289851f1aba)) (q (w 0x37fa0a9c97902a6 0x187c6288c69122a 0x54a25ec46315a2 0x134c66384bd1b8e) (w 0xebc6e0415388c6 0x12f630983f288c7 0x380440285190bb9 0x134e61a861b1356))) (q (q (w 0x143e2c78591008d 0x144e23a827b0bc1 0x368c6ab8e831ddd 0x380420185128aaf) (w 0x186c29e86070aae 0x1b9a269c4d3186a 0x144e1bb83fb0086 0x4561ed81150299)) (q (w 0x10dc2f082930915 0x19ca2abc42309a6 0x16ae5a3849f11f6 0x134c21184370915) (w 0x20fc4c0888a8b73 0x21e42d689ba8c3f 0x57c40680770c3e 0x6b40ae888b107e)))) (q (q (q (w 0x18842dc8293030a 0x108c2e385570c4a 0x134c00f84370b96 0x172c2e383d4835b) (w 0x35f46f5880e87ab 0xf542dc45579072 0x4dc1ed41ad835a 0x1b5208ac11507ab)) (q (w 0x16e230fc2c107fa 0x71414f45b98a32 0x10dc2dc86738bc6 0x19ca2dcc1ad09a6) (w 0x19ce26981ad086e 0x222c41f89811185 0x2aa269c4d3086e 0x188428984751e2e))) (q (q (w 0x16e40d6851f09a6 0x189429444d38ce6 0x19cc269829f0bc2 0x21620d6c1ad0b72) (w 0x1f7c50744d39d5e 0x26ac06183da8b73 0x3afc30d892d1506 0x44236ac93b0ce7)) (q (w 0x22f2088c437052a 0x212a3efc8a90daa 0x220443888ad14be 0x3ba3f3c4371276) (w 0x22b470d88af1812 0x3be21b843b1102 0x1b54402ccf71185 0x4443f387df01de))))) (q (q (q (q (w 0x209a077c1ad0042 0x6b4077881d0daa 0x24ec339883e81df 0x3be0d680ef106a) (w 0x54c41a8a4d107d 0x376c55b46738c42 0xb2c16685ff10d2 0x1884486816312ae)) (q (w 0x19ce33984370876 0x32240a98a4d0a51 0x209c33986d58c42 0x8408888550daa) (w 0x3be07786d5035a 0x2f414e892d115d 0x1e72077c1ad01de 0x19ce461887b0882))) (q (q (w 0x1e76600861b107e 0x1e743efc805104d 0x20fc30d8437035a 0x1f7c41f47e78c36) (w 0x20560618474900b 0x18e6a6806307b6 0x352416084031029 0x2014305860700c6)) (q (w 0x10dc3ce87e70bc2 0x3bc2d184f5035a 0x6b43108d6280c7 0x18c2d180ef09ea) (w 0x54c525884e80c7 0x4444a5802087b7 0x4460d685cb052a 0xd240b18cbf186d)))) (q (q (q (w 0x10ec4248853093a 0x38844088437108a 0xf6c4218829109e 0xf6e0318111035a) (w 0xddc02380a508e9 0x3ed223ac9690a7a 0x10dc27a847509ea 0x44608881ad0c4a)) (q (w 0x186c30582ff050d 0x20841188179117a 0x18c21181111072 0x3432088c0ef07b6) (w 0x13d408881530c42 0x186c45e40ef81de 0x3bc7108c010223 0x65a031c1ad00c6))) (q (q (w 0x184c53440ef841e 0x1d2c45e890109f2 0x8c436881790d8e 0x6b60a988391042) (w 0xbe2143c6211575 0xf6e08b81ed04be 0xa1c00a8171179d 0x11d4310805688eb)) (q (w 0x54c143801502e2 0xa1e1498c3c82e3 0x8dc23ac90d1759 0x1e76434865910aa) (w 0x89a0b8c4b102e1 0x89e05f8519002a 0x1f9e5c084ad1ee9 0x13ca40ac415074d)))))) (q (q (q (q (q (w 0xa643f34819944e 0x377c11385e3053a 0x1f9e11381710ab6 0x29c58b85cb0f49) (w 0x135c53847a5852a 0x177226bc29b19ba 0x2a8c41c41118222 0x184c25e873f10c6)) (q (w 0x44428c8821117a 0x24cc1f98862897b 0x58c52187470d86 0x208445e873f1072) (w 0x12f445d81110a32 0x29d225ec8bd0c36 0x2de240ec2df0462 0x19145d4482d8462))) (q (q (w 0x20b2425c23102c6 0x21b625d889f085a 0x21c62ff84cb164d 0xbc447b8ab90bf5) (w 0x188439f42f190e2 0x213c4368b2291f7 0x188456d884d15fa 0x12f405888fb1072)) (q (w 0x25da426c8bb06fa 0x1d2c06084fb06b2 0x109c4428a651b6a 0xcec44f81ad0846) (w 0x5e40b182510976 0x17844278b230462 0x92c25e88a915fa 0x21344498ecd1042)))) (q (q (q (w 0x6b645d86211176 0x22ec0d688fb1071 0x22f40ac8b22835b 0xa544964251897a) (w 0x572128c8bd04a2 0x56445e44bb91c6 0x22f41888c34909b 0x267c477425184a2)) (q (w 0x20e416f8cb90d8e 0x9444278179109a 0x6b441084bd1152 0x6b676688bd1812) (w 0x2c720cfc179033d 0x21474542518462 0x4d470480ae9043 0x2be4de829b14e2))) (q (q (w 0x1a6c21b84d70e7d 0x12f429441358042 0xa7449641ad835a 0x44445e81ad097b) (w 0x6b66d2877c8223 0x10fe2f4843f09d9 0x62c023858b1349 0x20fc03b8d2c8317)) (q (w 0x135e434888b101a 0x224205dc0bb1019 0x186c61a83150626 0x223c362885a8627) (w 0x1a6e4498847112e 0x426089810912d5 0x1b16268809f1669 0x308a423cad31185))))) (q (q (q (q (w 0x2382426c6170c3e 0x546d7486d847e 0x17e260805e9123 0x252a040c23f0101) (w 0x8c45e548a9848e 0x406003810091c3 0x16aa477c1531499 0x10bc1db45ab80ea)) (q (w 0x104e0148412876f 0xfee21083fb12bd 0x13b2217c4ff06ed 0x1a640bf48fb8682) (w 0x24ce30b8cec9237 0x95611a807104a9 0x252e18c8585008d 0x26424b7c07513c5))) (q (q (w 0x45c46c4973814a 0x25d65ba87ef0bf6 0x3e444778aff0749 0x9ac11887e3074b) (w 0x185c2fd84c102a6 0x204a477c26f1056 0x241452189391bae 0x1fec42d89ef0e2e)) (q (w 0x21042d9cafd0b66 0x1304415885911de 0x185c2fd826f0932 0x126430b85b28e2f) (w 0xe922d9c4c110b2 0x92c2d987e31aba 0xe9626081530c2e 0x1d1442d89631481)))) (q (q (q (w 0x215c49c86d50692 0x16cc57f8f908b67 0x288c1cc87e30532 0x21641d2882b02b2) (w 0xf8c2608cc903de 0x54c30b84991392 0x2fc427043998e2e 0x2f840ac83a587ba)) (q (w 0x2af41cc80570bfe 0x2a6c0a986170e2e 0x219415488588733 0x1a2410242a98732) (w 0x299c31481d90442 0x21042768239067e 0x380c4cc876b0c86 0x1ba43bf87850f12))) (q (q (w 0x218c37288c70b9e 0x185c3d587c51b8e 0x216c00a885d085a 0xb2c1cc886510ae) (w 0x13821f1c2a9193e 0x1ba470187e30842 0x1ba656c8af68b67 0x2acc17c81130b66)) (q (w 0x130464f875107c6 0x185c42d842d0552 0xe64432801510ba 0x24a466188588553) (w 0x217456c8d5d1aae 0x185c29e8c19002a 0x16ce741887287c7 0x37ec18c884d1a91))))))) (q (q (q (q (q (q (w 0xf8c2d987179c06 0x185c303853d1832 0x39dc1a4885887c7 0x181c38b8c188b67) (w 0x24a42d947178c2e 0xf8c6e387171aae 0x215c1548c190a7a 0xaa61cc88650c2e)) (q (w 0x19c213849913c5 0xbd46d488590bfe 0x371c12189590ea2 0xf8e30b801510ba) (w 0x29745558dfb0ff5 0x185c02b84990da2 0x5442e8859084e 0xf8c41585d10efe))) (q (q (w 0x15a2d9c39910ca 0xf8c30b85b30982 0x2a2202bc39910ca 0x2b6420f831b026e) (w 0x185c60c853d00ae 0x371c37440578552 0x217421688650c2e 0x236c0ea43e3802a)) (q (w 0x1b3429885a9081e 0x1e141e587550ed6 0x39dc2e88ae70efe 0x2184431856710ca) (w 0x185c0ef85b390be 0xf8c00a885d06fa 0xe64154805710b6 0xc6c09b8a8a8dd3)))) (q (q (q (w 0x16cc30b8e030c16 0xf8c1be801510ba 0xe64154805710b6 0x159457345b38dd2) (w 0x219443186170c0e 0x216c1f185b3080e 0x216a02bc39900ae 0x1fec24b884108a6)) (q (w 0x186c4968d630526 0x1f7442b89ed10b2 0xcec434824b0f56 0x23543ca874109da) (w 0xe6642f886710c6 0xe641f1c61b0911 0x219c4348cf71026 0x10840218ede8733))) (q (q (w 0x12f625e88688843 0x215c2d9c4271525 0x21640a98867093a 0x358a374c0bf10ba) (w 0x1ba637487178c36 0x2164213849d154d 0x16ce2d9885890c3 0x24cc66087731055)) (q (w 0x16cc24c85fb00ae 0x219c30986e90ff6 0x217442c885710c2 0x9b454a45b3817e) (w 0xb2c409884b1056 0x17743f788410a46 0x9b630980571266 0x216405f885d084e))))) (q (q (q (q (w 0x8e464946138b66 0x21041c980fd195a 0x56414782ff09de 0x30d43a086c90c86) (w 0x1e64415834b0686 0x204c4ed82210f2a 0x148c43185e90732 0x1f1430d85dd1326)) (q (w 0x219c24e85b30fba 0x2fc42e88590c26 0x23b22d9c869125a 0x267c36e8c7b1736) (w 0x25420846139332 0x1be438f84691286 0x184a208c363085a 0x184e4cc8a1f18f2))) (q (q (w 0xfa643883e91529 0x255c24c8423172d 0x1ba6774881d1096 0x21d438b842304d9) (w 0x2104374886702a6 0x2bf44158d5d1ab2 0x21a430d881302b2 0x1dbc30c426d8b66)) (q (w 0x247c61a856d05fe 0x218c294837d0726 0x219c75f861b0f56 0x16cc434826d170a) (w 0x217c409884102f2 0x24a4657895e8dd3 0x21023b7c61b0df3 0x374c30788570a06)))) (q (q (q (w 0x1ba44d0882a8c1f 0x21a45c2861b0732 0x252c42046e98b66 0x215c281860b0c0e) (w 0x216c3748dd30c1e 0x204c2d9885f0ede 0x9b43fd88690c36 0x24b414c8d5c84db)) (q (w 0x159430482ff1206 0x1c9c3a784cd0d82 0x10b41b184690e46 0x5442e885b1d2a) (w 0x210425e87fb10be 0x21a4136848910ae 0x178414c882a8913 0x16cc24485330732))) (q (q (w 0xe66434861b04da 0x21a41cc851f1561 0x21a4136858104da 0xe6665b8c3484db) (w 0x219c244c6d510d1 0x12f6409882b19ee 0x9b45e185170a32 0x292c6ae8b78899b)) (q (w 0x39342698cf710ce 0x146428b8813099a 0x10f4136882b1786 0x112433d80b8899b) (w 0x147e048806b09a7 0x28741c5840d1925 0x5c4bf86fd0e66 0x217454a81708717)))))) (q (q (q (q (q (w 0x1264252849b10ce 0x1f145ce8c928a67 0x1cca2c0c85b0fba 0xe2c3918581129a) (w 0x1f743e284d30206 0x5c28f893b10c6 0xd24136873f0ff6 0x14cc42d843d1c9a)) (q (w 0x64c49e4103899a 0x40c04780971082 0x204c42d873f0ff6 0xe1a081c26d099a) (w 0x21a21c3c1a10e86 0x215c081838b8c36 0x40e13684cd199a 0x12261368ccd0911))) (q (q (w 0x11bc21782431595 0x127442e843b055a 0x40c5e1848910ce 0x2f0a081c26d099a) (w 0x40e13681030a2e 0x21720d1c1a30e8d 0x216c43480150eca 0x9b42ee85191026)) (q (w 0x2bfc25e8d5d1056 0x122613685dd0a32 0x136c1fdc3d907f5 0xf6426d44bd96c2) (w 0x101c69244cd86a2 0x19c05c84db0cee 0x12f474a84cd08be 0x122409a87fb002e)))) (q (q (q (w 0x177442b85191026 0x24ec431849915fe 0x2104136810310b2 0x33dc43344898716) (w 0x40c5c28858897b 0xa1c409882b097a 0x23f2081c26d0912 0xe2c4d044cd886e)) (q (w 0x24f2081c4890206 0xe2e0c982811966 0x1226147823f16c2 0x39fc2fc816d1b35) (w 0x113e11f844f04c6 0xa3c4d084890c7a 0x8fc1c544d384da 0x113c22d438b851e))) (q (q (w 0x134c57e808508be 0x1884716444f851e 0x840f680d5006e 0x2f457e882117d6) (w 0x3561478725047e 0x1c941c5870306a1 0x35422784d3851e 0x114431e451f84da)) (q (w 0x113e136844f0a3e 0xcb2228c92d10d1 0x183228fc3090286 0x159417f8b030c36) (w 0x40c1e589da8a67 0x23340ba8a528b03 0x16045b3864d002e 0xfbc28f8533043a))))) (q (q (q (q (w 0x190c7ce8a99176e 0x1e643a0869f0ed6 0x1f142f487950f2e 0x210408187ab0fba) (w 0x204c43182210ff6 0x114414c844f10ce 0x8765c2826d1276 0x87405e83790269)) (q (w 0x207210ec26d089e 0x2a1415443798206 0xde4433886904da 0x2f4409821d1056) (w 0x219a154c84104da 0x188457f4379903a 0xde413682a9089f 0x87441581031082))) (q (q (w 0xaa613680bd1026 0x20ac40986210979 0x9b405e82a915fa 0x113c42b40bd843a) (w 0x9b40a988630e66 0x2f635280bd0ff6 0x40c05e8bbd10cd 0x219a05ec21d1056)) (q (w 0x874415810301ae 0x204c05e8799170a 0x2f0a05ec21d1ab2 0x2f613680bd0a32) (w 0x40c54280571191 0x2f0c28b88570692 0x21a405e885904da 0x11145a48bf8817b)))) (q (q (q (w 0x9342f540d7946e 0x26644bd86d109de 0x87614282808207 0x3c2136c6230a99) (w 0x171c46242a98272 0x271c26d437988de 0x12f66c68cbc88a3 0x107620e83df09b5)) (q (w 0x13da299c28d17d1 0x8b22a6c4fb03fe 0x25423345819af2 0x15022d9c42d09a2) (w 0x25ec27685e90676 0xcdc23645419332 0x200403b887e866f 0x182611b89028bf3))) (q (q (w 0x256422785550b35 0x54c0ac8607022a 0x186c4d087e304de 0x1ca445141598232) (w 0x113e1ca855684df 0x1e3c27788d515ad 0x206a2abc6450e7a 0x9be2ab842d04de)) (q (w 0x9bc227c44f1079 0x204430487f684df 0x190c7cd83290442 0xb4c3ca87990d92) (w 0x30242f3869b0d46 0x10b40294557817a 0x11c5f784e280a7 0x161e2c385850b6a)))))))) (q (q (q (q (q (q (q (w 0x14a414c80630265 0x350475f85870bc2 0x3c54023459b8c36 0x166c2ca85931506) (w 0x186c6a08ebf0b0e 0x398470083928b0f 0x161c75f861b0c16 0xb0406186e68727)) (q (w 0xe4c02184150f52 0x350430d85e10b0e 0x1b9c06185e08727 0x186c02184150582) (w 0x84c74b40c39a82 0x9bc119844e8b0f 0x161c305426f9586 0x30e6a0861b0186))) (q (q (w 0x352413789a11d05 0x23a4412426f817a 0x2b12227c853115a 0x155c39f81111dd2) (w 0x4dc2718407089e 0x2f413783990636 0x84c1c98565002a 0x2bfc4c98d41186a)) (q (w 0x391a137c61b07c6 0x1cfc1d0833b13b6 0x136c37380cb0932 0xc5420a82c10806) (w 0x350413783111cc2 0x186c57f85e1186a 0xd541d0426f87c6 0xb0426d80cb098a)))) (q (q (q (w 0x352414f891d082a 0xc4c1888315170a 0x186c57f89930bc2 0x84c137815907c6) (w 0x2132065cc351a82 0x35245438e8315fa 0x23406642c18c36 0x138c26384c1073a)) (q (w 0xc6c14f81371dfa 0x56406582c10732 0x264c57f83e304de 0x30c30d8ebf0bc2) (w 0x2366a08c350426 0x30e424849d1089 0x1c5c08a80430c3d 0x32e30d808d1a82))) (q (q (w 0x16142da81d1008d 0x3afc30582130196 0xf52065cd410c36 0x30d402381158086) (w 0x32c2bf85950b26 0x2360468d410c36 0x2b72065c56f1dc9 0x33dc4134159974a)) (q (w 0x84e046880483a3 0x19c276833b1b69 0x1e5439687410882 0x230c43d82df11aa) (w 0x20fc58b88550462 0x2d82137c063011a 0x130406484e507f6 0x21a214fc62116ea))))) (q (q (q (q (w 0x1d1c36187051d3e 0x209c0b1888b125e 0x18c046887b107e 0x13a414f86211802) (w 0x9bc31085e11ac6 0x21543c9882680c7 0x14643d2826f9186 0x18846bb8111011a)) (q (w 0x44605e80630e7e 0x8dc43d89071149 0x2fc44588a910aa 0x23405e81110a52) (w 0x4460318d770536 0x229414fc49d13b5 0x222c160c8c3121a 0x18c39f8621011a))) (q (q (w 0x1e32088c1110452 0xc4e66f81cf0b72 0x382425f8b5712bd 0x35dc088843719ba) (w 0x3a0426e406380c6 0xf6421b89611252 0x4460318b57097e 0x10c21784370ebd)) (q (w 0xd5621b89611b22 0x8fc75a81851ee1 0xe4c31e85288727 0x116c22a8d8d06aa) (w 0x18c00f85db0222 0x9bc45e4111886e 0x90c21b8e3c86ab 0x4444df85790727)))) (q (q (q (w 0x44621b846f00c6 0x14a44af84ff0ebd 0x4442ee85e10532 0xcc0444111886e) (w 0x18c5b0892b06a2 0xd4422d43998222 0xe6425f84c30112 0xe6621b80630222)) (q (w 0x14421cec61707e5 0xf562b285a514de 0x8a21f1c15f09e1 0x146c4d943f39c62) (w 0x133c268865a885f 0x130e28d89cc889f 0x398a272c5cb08a9 0xfb2022c0450306))) (q (q (w 0x20c22f41838c42 0x8a41aa80bc89ff 0x377c00a87e702e2 0xe2a2abc1710ab6) (w 0x290c0af883f1042 0x24343a0839909de 0x230c2f48ea90f2a 0x22bc28c88270a2e)) (q (w 0x20fa2bcc8bd11f2 0x23e445787df0716 0x8a476e4593917a 0x127448288a50f2e) (w 0x230c1cc888b13da 0xb2c785459b90f6 0x19644f685c9120a 0xe7a2d2c87b1116)))))) (q (q (q (q (q (w 0x169429988210596 0xa543ef883f047e 0x230c2bc859b0b26 0x23e445785170a32) (w 0x159c45a4295917a 0x22ba1cfc8ad1176 0x145c2b38579811a 0x169604688b68b27)) (q (w 0x23445e45938b26 0x23e22c9c5930b6b 0x15e62da8579011a 0x1fa2dcc8f9115d) (w 0x193433788cd0286 0x13bc5db81610c6e 0x1e643a086750c86 0x17a41a383490f2a))) (q (q (w 0x172600b822113b6 0x147c371867500fd 0x23344068143002e 0x19344458beb0cde) (w 0x128c24e82cb0c6e 0x1ef43ec85e90bd6 0x1826046887b0fe6 0x22641c78a011019)) (q (w 0xcec1bf8399015e 0x27b42768a991116 0x1e5c3a087210ed6 0x23442a887b0f2a) (w 0x12841708608815f 0x90405785e90bd6 0x2154110883f10d2 0x209c3ef88a506aa)))) (q (q (q (w 0x842b4856b052a 0x2342c985190b4a 0x230c04688bd0af2 0x20b441f40af811a) (w 0x5414a85568b27 0xa565c280af815e 0x21543ce81190b25 0x384a2abc1710576)) (q (w 0x1bd4033815f0596 0x4644f380bd0e66 0x155c031880d0916 0x27b43a386a50c86) (w 0xa5444582bb121a 0x146441380af02e2 0x22f42dc851710f6 0x2684245429590aa))) (q (q (w 0x18845258b850576 0x16e428c8517052a 0x2be0578171117a 0x2ba098c0950261) (w 0xf0427840af811a 0xfca14ac99912ba 0x3144d443c189d2 0xfce0578c88818b)) (q (w 0x142428583730a09 0xa74109448b8b8e 0x84e0578c890536 0x15ac3ef859b0b91) (w 0x1fcc3de87d90ad2 0x714413887b1186 0x16941f98213101a 0x71406285b5015e))))) (q (q (q (q (w 0x31605785790aca 0x15e40628a7f0731 0x31605785e3011a 0x3a644c80e910a9) (w 0x5c600a81711185 0x17aa0e5c1cb1bd9 0x1b8c3ca851f1a1e 0xfce11884748427)) (q (w 0x2340578c891185 0x23414387de88eb 0x141604688550bce 0x155e76e849d0cd1) (w 0x2bc28289bf107d 0x23442a84750af2 0x1f64317888a8a0b 0x2e0423b45938f7a))) (q (q (w 0x27fc46685930b37 0x1e5439686c900ce 0x1f6446a82df0462 0x164e04688990fe6) (w 0x3a40b984e90a15 0x178c14d880d0d92 0xf0445245a5811a 0xf0605e8241011a)) (q (w 0x1b2c4cc897f1395 0x142c0b980e90d8e 0x34ac5db83c109d2 0x169437187690f2a) (w 0x256c413822104d6 0x20fc2f1829b101a 0x15a423a85050b26 0x15e406288b70ad6)))) (q (q (q (w 0x2342b280af0b6a 0x2334268846c81d3 0xb84109864d0e42 0x17a42f584a30942) (w 0x75c5ff4213812e 0xec419c85350682 0x2edc22788cd0c62 0x1d64321846d0a3e)) (q (w 0x1e5c3cc869f0e42 0xd640b982130f2a 0x1ef43ec85090a16 0x256c41382210fe6) (w 0x178c14d880d012e 0xf0411c85c31132 0x164c41f80e9046e 0x15ac2b484750a0a))) (q (q (w 0x16d4062808d116e 0x13a42bc8565015e 0x155c4a240af8af2 0x2caa062c5e7087a) (w 0x6e41e483b1093e 0x258c298852f088a 0xd2439e87450ea6 0x1fcc3de87d913da)) (q (w 0x3a8a074c119017a 0x21ec28b852305ae 0x3a645b811901d2 0x9541d883ad05b9) (w 0x1d4c36180770a5e 0x292c39e8747101a 0x209c5308a4302c6 0x1f6428b8523115e))))))) (q (q (q (q (q (q (w 0x20fc45b87f30f7a 0x46605788bd01d2 0x203452583f310a9 0x20fc08c887b145a) (w 0x10f445e80af01d2 0x230c45282bb1912 0x31621e80c502e2 0x3a60628b851115)) (q (w 0x3a446188d5107d 0x18a411c86648233 0x8641d8847d10aa 0x3d04297828f0c96) (w 0x1d9c3a087551a16 0x1f6405782150ed2 0x90406287f30f7a 0x17a408281191dba))) (q (q (w 0x230c45b85eb05c2 0x1d2c35d417181d2 0x44468588af1132 0x262414c8ccd10f6) (w 0x2bc76e824102e2 0x3a446180c51116 0x262443d40c58232 0x333444c88af15ba)) (q (w 0x31445e87950e9a 0xe6444540e9916e 0x3a45fd887b13da 0xa6406287950e82) (w 0x44652288bc81d3 0x1dac05780e90429 0x2152074c0c50f2e 0xb7c21541199f02)))) (q (q (q (w 0x5c6461883f101a 0x5c45218ecd104d 0x1e543a0844110f6 0x5c6074883f018a) (w 0x150c0338ce708b5 0x20fc21b87df1bae 0x1af43a081710732 0x5c607480c50f2a)) (q (w 0x215411887e708ed 0x2bc0888827050e 0x3a441f87970ed6 0x1e543a68add115e) (w 0x226445e88b7018a 0x19c2cd40af82e2 0x375c42a82310e5a 0x2bc43d82df0fbe))) (q (q (w 0x20fc46180c50f2a 0x2be0b8889901d2 0x5c62158ecd1019 0x3a441f88c305be) (w 0x1f7c05780c50f2a 0x84e43d80e9107e 0x84a10aca43104d 0x3143ca80af0882)) (q (w 0x1e545c28440815f 0x852109c0af018a 0x2bc109887b136a 0x1e543a080e9107e) (w 0x3bfc16140af818a 0x3a655d80be818b 0x18ec18f820f0a15 0xaec59b42138586))))) (q (q (q (q (w 0x2f41c786f6842b 0x188426082f112ea 0x23441380af0fbe 0x9566d0808d107e) (w 0x15142a48401077d 0x145c64487de850f 0xbb45368ac685af 0x9040e782130596)) (q (w 0x26fc1378221017a 0x230c05784e7107e 0x22f441385171912 0x852109c2d71b42) (w 0x1f7c074818304aa 0x147405782130496 0x23d44b540e98bba 0x4ec0784215839e))) (q (q (w 0x57209dc78d042a 0x13ac0e7878d01de 0x159477c80af0482 0x22f44ef815f123e) (w 0x22bc4d0885502f2 0x2bc52b8213104e 0x177428e80e9107e 0xc1406c82b281d3)) (q (w 0x1a9c32b864d037e 0xf2c20787090e16 0x1b3c36e84ed0b5e 0x1e3c2b687410ed6) (w 0x3a646a987950f2e 0x88405e82d30d46 0x504171832e81b3 0x1c2438586570c9a)))) (q (q (q (w 0x28842b783cb081e 0x1dac32181110b5e 0x1ef43ec87970f32 0x88446188af0fe6) (w 0x2f92088c827117a 0x176c14d8ccb039a 0x4442f582cb04c2 0x1b74276815f0676)) (q (w 0x14b406c824109de 0xdf446188bd015e 0x1f643de87f3104e 0x189431087df107e) (w 0x36610988af01d2 0x1e5c3b38a210fc1 0x1ef406c89051332 0x1884461882706fa))) (q (q (w 0x3660748625117a 0x1522074c6bb115d 0x358445784e71952 0xcec43d85610aca) (w 0x2bc1cc889916d2 0x168c05781cf01b2 0x2292088c0d906a6 0x222c11482bb0f62)) (q (w 0x5062d1887b0732 0x2b1c16580c50c75 0x20fc12081cf0442 0x168c057882703a2) (w 0x23fc53c41cd8aca 0x7320e8c88b0452 0x8a416041cd8b16 0x4d471c42139116)))))) (q (q (q (q (q (w 0xe3c40280d9137e 0x14a41098f1f0732 0x84e2f380d90b46 0xc40e78563050d) (w 0x179c78f813b0066 0x22640e881cd015e 0x44410984e70282 0x3642d1887b015e)) (q (w 0x361c0f185468063 0x12fc13088f307aa 0x12240af80171b1a 0x35405d8a99101a) (w 0x14a434f876b09ce 0x26843ca87970aca 0x20fc4df828f047e 0x1f7c1aa86a31d32))) (q (q (w 0x21ec41385e7015e 0xc405e80d90b46 0x23cc2a340bb9e3e 0x21c71682fb03c6) (w 0x57c06a84d304c2 0x8fc40c85650a52 0x3a6441f89bf051e 0x2da43ef835505a6)) (q (w 0x179c05780bb0676 0x2f406c85a3104e 0x139c1c340bb8062 0x1594294869f0df6) (w 0x1a8c74c89bf0f2a 0x135c00b83550442 0x2bc43d8827101a 0x243405e85e70b46)))) (q (q (q (w 0x168c06c806301b2 0x288c1328e8a81ab 0x20fc40c856502be 0x1f7c1aa82d31d32) (w 0x2bc273890d017a 0x29e424e88a5017e 0x2ec06a888b1132 0x36443d88270062)) (q (w 0x2152088c5a30bce 0x44426b838b1d12 0x29e424e88a5017e 0x243406a88990cb2) (w 0xc405e80bb1116 0xada018c0d910f6 0x3dfc0e980f7037e 0x45c34186ad05f2))) (q (q (w 0x4fc06686290c6a 0x5d4193808f013a 0x21545818899188a 0x6744068a4b00c6) (w 0x1b3c3708c790e66 0x267c482897f11ca 0x58c38286bf0d72 0x2f4165883f0442)) (q (w 0x18840c187ef14ae 0x1ef43ec80311186 0x36443d88270042 0xc62d180af0a5a) (w 0x18e44c8be710a9 0x226403185c3090d 0x1534208406390aa 0x364549887a815f))))) (q (q (q (q (w 0x2fc452849d0576 0xc445e81531186 0x296442a40bb9116 0x18944d180ba819b) (w 0x1dc205dc031117a 0x1a743a5819f0702 0x215416f825112ae 0x54c461862515fa)) (q (w 0x209c0b180d910f6 0xc445e893b115e 0xd4206ac0bb086e 0x36406a8497083a) (w 0xc445e80bb0c4a 0x266c27840d5907e 0x184c3a580ae81ef 0x3dc19d8f1f114a))) (q (q (w 0x1ef43ec801705be 0x58c0a988c30fe6 0x24ec457889906c6 0x267c69b40af917a) (w 0x2bf442a87710e96 0x22641b180af101a 0x189441f816301aa 0x24ec45781531186)) (q (w 0x209c01888bd0176 0x1d2a057c0d910f6 0x257c1ac87710a82 0x268409a880d00c6) (w 0x2ec49d88af015e 0x22f40a986251186 0x209c06c887b0062 0x39144c184688063)))) (q (q (q (w 0x22bc1b189310e3a 0x224a031c87b1132 0x2be403884f1436 0xda05dc9d91419) (w 0x6f206ac1ed022e 0xccc29785350ad6 0x194c32786ad0c62 0x15ac0dd820281b3)) (q (w 0x1e0410d8c570606 0xd3207bc7890c86 0x16ba088c36b0dd6 0x17c209ac5cf129e) (w 0x2343f9413b879e 0x1ee446741418fd6 0x25ec5ad41538faa 0x67e3cf85d88307))) (q (q (w 0xa4c46a80cd0f1d 0xc464485e31186 0x20343da8854819b 0x736018829d0526) (w 0x8c411a833f140d 0x13ec3a0847709da 0xb7c3a587951aa6 0x1884461810311aa)) (q (w 0xc40cc87bd0fb2 0x386401841d186c6 0xe3c1b181cc83c7 0x20fc1cc88af1132) (w 0x17842ee82990a32 0xaf40f1887b0062 0x114c0318854839b 0x1ef43f987950f1e))))))))) (q (q (q (q (q (q (q (q (w 0x146445781d1107e 0xaf445e81cd071e 0xc41cc889910f6 0xb2c6e5406383c6) (w 0x309a101c0310bd6 0x13bc117808502be 0x18c3a08477101a 0x74441f82030f2a)) (q (w 0xe644578899071e 0x22f443d80310a32 0x188446182bd03c6 0xe3c08c4063839a) (w 0x1e5415e81e30732 0x178c4ad883f0526 0x20fc46a803100c6 0x230c018806312b6))) (q (q (w 0xb02031c1cd0c42 0x18c05f888b0c42 0x20fc516880c8233 0x21ec0188299053a) (w 0x4642f080631116 0x2fe03180bf0576 0x2fa08cc0630ce5 0x20fa0e6c031199a)) (q (w 0x177a08cc1cd0232 0x2fc28c81190c42 0x2fc28c81c50062 0x20fa031c0630062) (w 0x2fe01880631312 0x13b4066833b16bd 0xb7c39680670a46 0x1d046eb88550462)))) (q (q (q (w 0x26d446188d50f2a 0x33605f803100c6 0x229462481710f29 0x2fc16f888b044e) (w 0x33401889b51186 0x36344c7403180c6 0x12843294063806e 0x37ca05fc5e90946)) (q (w 0xd646f040cd8152 0x5c60b58d288233 0x16620e2c16b155d 0x370c64f41cd83ca) (w 0x13c09a87e883a3 0x36ac3f9404f809a 0x134025832d05fe 0x13630e8f548097))) (q (q (w 0x12e027898d0095 0x32e2027c5c7160d 0x12c0a041e385fe 0x50625289b68097) (w 0x10402180c5063d 0x2714103897c8407 0x29445b942138a2a 0x90c0b842278baa)) (q (w 0x4400988dc8453 0x2343ec42518faa 0x22a2128c25104ab 0x28fc3ea42658522) (w 0x9be23087c904aa 0x3d2c02383dd18e5 0x30642fd81df1356 0x126424e87d70c2e))))) (q (q (q (q (w 0x543e682510f9e 0x146c1b8837883bf 0x1f1c1a487ac850f 0x1f3c0068013050e) (w 0x1f2412a87d504a2 0x1f52009c26f0f96 0x229a147c25512e2 0x9443e7828f1c0a)) (q (w 0x1f52149c26f0f96 0x1f3421382550e26 0x1f043e481df002a 0x2a46f442998526) (w 0x1f3c14dc9911b9a 0x1f2c14c87c704a2 0x275c3eb426f84de 0x19c11b87c51896))) (q (q (w 0x23940af844704ee 0x1dfc3be894912ba 0x44006800f0bb2 0x77c00a87cd084e) (w 0x9bc3e182930f82 0x9543ea80130f7e 0x652006c7d90f92 0x2a454040138b06)) (q (w 0x3449482ad1bee 0x6563ec82510f9e 0x10b412a82270fa9 0x543e681950f96) (w 0x108c11341958fb2 0x77e12a87d503f6 0x38f20cac00d032a 0x3c1478277045e)))) (q (q (q (w 0x1f0c12887cf0022 0x77c006400f832a 0xbbc64f400d801e 0x146c273818a801f) (w 0x62e76188648023 0x21944118e6f10a1 0x77e6c6892a832b 0x6b61b181ad0ba9)) (q (w 0x23420cac1951155 0x12c1f842278096 0x956025864a84a3 0x193a137c04b0c99) (w 0x12c015428f8096 0xa4e02586528057 0xfa14cc04b0c6d 0x194201fc00d0096))) (q (q (w 0x18e214ec00d0096 0x195a159c00d0096 0x196a15bc04b001a 0x233215dc00d0096) (w 0x18a215ec00d0096 0x3431842c1801a 0x340258b0c85af 0xbee006862c85bb)) (q (w 0xa193c00d0c65 0x3431a4003801a 0x86602582188667 0x2c4a19cc00d1641) (w 0x345da43538096 0x12c64943558096 0x3465d436b801a 0xe060068b1e86f3)))))) (q (q (q (q (q (w 0xe1e006804b13a9 0x2d0a174c04b05d1 0x3721c5c04b001a 0x2c1206ec00d0096) (w 0x301a1c7c00d0096 0x347bb4399801a 0x12c25543c18096 0x12c00683ea8793)) (q (w 0xf560068a12879f 0xfae006804b1955 0x16fa1f8c00d1875 0x340c843f38096) (w 0x3457a41918096 0x3402589248823 0xede02583b6883b 0x114a215c04b1bdd))) (q (q (w 0x12c24644418096 0x12c3e94453801a 0x3416c445b801a 0x12c5fb42d98096) (w 0x343b14475801a 0x12c08044778096 0x341a04101801a 0x12c4c543418096)) (q (w 0x12c348447d801a 0x104e0258412890f 0x1226025800d11f5 0x118e025800d08c5) (w 0x32e006804b0195 0x35e025800d01ad 0x113a246c04b1c4d 0x362227c00d0096)))) (q (q (q (w 0x54a06cc04b001a 0x12c05f41538096 0x360068fa08097 0x95205fc2b704a9) (w 0x200c44744978582 0x134e7c384688957 0x1df438e87850e9e 0x14160c5864489af)) (q (w 0x396a28bc1cf1ed5 0x308c60c85910b1e 0x14762b78cfc8a33 0x148e46089f7115d) (w 0xb02294c1050431 0x64c027409b8136 0x172c0b8404f886e 0x150e1c782b08a83))) (q (q (w 0x151e2fa8ed711b1 0x2aa22abc58b0a95 0x139c2ab456182e6 0xc442f789b08aaf) (w 0x14ce11f85328af3 0x118a2c1c2471969 0x180a231c1bb0372 0x1c7426945918ab2)) (q (w 0x5f2269c5c31262 0x16c22c9c2bb0d2e 0x8843c84599803e 0x23604680308b37) (w 0x22822d2ca391489 0x37c22d8c08d0b9e 0x16d628a857f0426 0x6c60d881e70365))))) (q (q (q (q (w 0x6ce1b78417074d 0x11620f3c15f12a1 0x3cc26c44178b8e 0x132455c84b71b86) (w 0x13ec0b984ba81e7 0x12de2e585c706c6 0xe14220847b03d1 0xe16199891a83d3)) (q (w 0xaa2220c2c10d11 0x159c53e44bb821a 0x22fc45988b91156 0x17263a78b3c8b7f) (w 0x1c3a2edcd8d08bd 0x145a2eec40f0056 0x126c5204517830a 0x6e424b45df8696))) (q (q (w 0x14bc29883b1075a 0x10822f1c7530bc3 0x1c221ecc4db07b2 0x3e4072442187aa) (w 0x8443c640e580b6 0x34a077c19701de 0x9d2051c1490146 0x82c1ba40d380b2)) (q (w 0x65e50286e48293 0x17ac15b82e104a9 0x7fc596420b87de 0x25ec11081470416) (w 0x17443c2897f0efe 0xde403d8c668417 0x50c02885c30472 0xa3c342866d0416)))) (q (q (q (w 0x12743d987e104de 0x23943bf897b12ba 0xcb407e8d070efa 0x2a641f783cd05be) (w 0x190c1108329148a 0x17443c2876b0f12 0x12141d8857680f7 0x9e42e1800d02f2)) (q (w 0x484092811f00a2 0x1d6c342820b0072 0x1f8412a826f051e 0xfbc03d87af10fe) (w 0xcb45228a99079a 0x25ec1108d0701fa 0x1e143b5877f0d6e 0x1e24321877d11ca))) (q (q (w 0x2b4c484407b8ba2 0x1e143b58a4505fe 0x319442e420b8ba2 0x319442c4211893a) (w 0x29142b289090422 0xca403d82d30186 0x1e243b586430416 0x1ee2e882210f0a)) (q (w 0x952061c1790fe1 0xc2c12b82c105ca 0x934368420b80ee 0x8445cd82c08423) (w 0x25ec4cf8bab04aa 0x257422384a7094a 0x1ecc224834300ee 0x84643f807712ba))))))) (q (q (q (q (q (q (w 0x1ecc10883430415 0x267c22384a7094a 0x21fc03b895d0892 0xca4091832e80ef) (w 0xc24028832a8247 0x1e24321877d11ca 0x23457288a080a3 0x5ec18382728417)) (q (w 0x206c00a882682f7 0x221c21386d08423 0x13ec2a68592849b 0xfd42b582bc84e7) (w 0x1b4411d85e285cb 0xdd601f86da8617 0x34fa1bccf190b7d 0x15242a28d890802))) (q (q (w 0x9fe13f82848b27 0x291a142c2491ed9 0x16fe04f8275025e 0x17be45780151135) (w 0x540468cf51141 0x5cc0b485ee8beb 0xc4414582811582 0x2ad457342818482)) (q (w 0x1e143b583f519e2 0x16fa2fdc77d0e3a 0xa4c1c5868f040a 0x1d3c14088a48c07) (w 0x23445085cf0f0a 0x206c10582df1066 0x1dfc4bd86a310ba 0x82e04688a10b9e)))) (q (q (q (w 0x10f4105807b13ad 0x1912105c08d1142 0x3802140c343001a 0x19c2304cc75122a) (w 0x28605082230d6a 0x3ec7bf83270d0d 0x346c4fa8a1b013a 0x229430488490e5e)) (q (w 0x190c3be88e50f66 0xb344cf82530f12 0x1dfc0c188a30466 0x1824424432790ba) (w 0x60c32188a313ea 0x22842e8877f0f12 0x3054451460b811a 0x183604688a10c12))) (q (q (w 0x66c02c80b30141 0x346c501832918ae 0x190c4f982531552 0xc9c028899f11ca) (w 0x16c43bf877d0f12 0x182c30688490602 0x227c1668233054e 0x15a45734051914a)) (q (w 0x19f414c829d0812 0x16c0fa86ab01ce 0x1ecc1578a5b023e 0x1441948a030d62) (w 0x1dfc4cf825301f6 0x1e24321832b0466 0xb3404688a10b62 0xbfc60c88a480a3))))) (q (q (q (q (w 0x60c451805100b3 0x27ea028c5b10efe 0x27fc62c405b8c2e 0x13e427b835305f6) (w 0x3d0429440a19f06 0x664150807a81cf 0x13bc7a0842b02be 0xb2c3bf899904d6)) (q (w 0x2b8c17082e305be 0x28ea08fc9d70bae 0x90408f419b878e 0x217457182df1066) (w 0x22842eb87b319ea 0xc2415e411f811a 0xf1e02688a4864f 0x1b42204c4d70ba9))) (q (q (w 0x371c41944318862 0x12ee25d82c889af 0x228a294c4e70fd9 0x2af417c460b823e) (w 0x107c30e85b48c1b 0x183e30b8e028b6b 0x184e30e8a8f1979 0x331c42e805109ad)) (q (w 0x20c1a8845e89af 0x3bfc0d5461b8066 0x34f40e7852b0b2e 0x154c27388fd009e) (w 0x1a8c42e41ab848a 0x1dfc4bd83c70c43 0x23445088a30ba2 0xb8407343c79b8e)))) (q (q (q (w 0x228c073c9d70bd6 0x228445287b3001e 0x1dfc4bd8999011a 0x2562007c87f0b62) (w 0x17d445187510c2e 0x22941e3800f10ba 0x2ecc0e8400f90fe 0x306c30b805110ba)) (q (w 0x20cc43f88a50982 0x18ac45041d1801e 0x228c0078833011a 0x47c424400f83a2) (w 0xf1e26b889e83a3 0x228a26bc41f0dcd 0x1cc449b43c7878e 0x25ec02686208beb))) (q (q (w 0x227c1e385d30efe 0xf1e452808d1142 0x2cd2310cc210269 0x742095c12b025e) (w 0x16445181d18416 0xf1a02cc3c7001e 0x34420e8c00f03a2 0x3c2e9877f0696)) (q (w 0x35a105c08d1142 0xe8c3d98bed0792 0x190c60f899903a2 0x174c3bf895d0f12) (w 0x22840078059111a 0xb5a06bc20b011a 0x18a615d86258476 0x21243018a0509dd)))))) (q (q (q (q (q (w 0x20cc3d981990516 0x1e143b5899901ae 0x257460f877d11ca 0x1e2432180590efe) (w 0xf1c2e783a30bf6 0x234450800f111a 0x27b450285dc8c5b 0x1ecc54c862f89de)) (q (w 0x307c3c2876b1332 0x190c02c877f12ba 0x173c1d185fb0f12 0x2284007888d078e) (w 0x1b7c4244631811a 0x28141e48603146e 0x206c31684ef02be 0x1ecc60f85fb0c62))) (q (q (w 0x35c41980590746 0x1dfc4ae899903a2 0x1df447287850ed6 0xf1c2e787890c86) (w 0x234450800f111a 0x27ac45040598416 0xa1c437800f011a 0x24c05b40d780b2)) (q (w 0x3d3469940b78286 0x2174452828b18ca 0x25ec08f86a31092 0xf1c45185d10efe) (w 0x35c44d808d1142 0x82e0e38ab683a3 0x13bc512868b0579 0x2dc4c282ff032e)))) (q (q (q (w 0xa5c5c188011c6e 0x3b5413080671092 0x19e432188e31896 0x1e244cc876b0e9e) (w 0x16c43bf87850f0e 0x3c21e824105de 0x92c04688a1078e 0x35c44d81d10332)) (q (w 0x28141cc86d081af 0x1b943bf87890c86 0x3c18085d7046e 0x664125808d1142) (w 0x34ba06bc0d710ba 0x21241328d130516 0x2284007843d01ae 0x226a06bc059011a))) (q (q (w 0x24cc307889d1636 0xf1c2e887850ed6 0x23445080d71036 0x73c23880c483a3) (w 0xe6611f84e70326 0x17a20e8c1d11149 0x1dfc4bd843d00f6 0x3c1e3881b0ba2)) (q (w 0x228c03dc08d1142 0xf1a0e8c0d703a2 0x169208fc849023e 0x1e143b583a38c2e) (w 0x35c40d83c70ba2 0x2124305808d1142 0x35e45281d1078e 0x20042fc86f100ed))))) (q (q (q (q (w 0x228c16f807b04ca 0x217402c843d00b6 0x17443bf899f00a2 0x228400780d71066) (w 0x27f2007c8a5011a 0x2a1c17f891d1e7a 0x182c28c8c191846 0x23942d1800f1092)) (q (w 0x229402c85d10efa 0x35c419805110ba 0x3e04688a1078e 0x3c08f839d1145) (w 0x20cc028885d114a 0x22940078e0501ae 0x17dc6e2400f80b2 0x132c079405191b2))) (q (q (w 0x8e404c827680b3 0x5e4508835d0582 0x1df447287850e9e 0x1ee0ed8ae480ef) (w 0x1a8206bc29d0e69 0x8c44fe86d1011e 0x3ce3be88e50efe 0xb5a08fc0fb04a5)) (q (w 0x21473a41d1846a 0xb7e0478d1a84ef 0x21b470080a70f51 0x2f84040853e86bb) (w 0x1740694081847e 0xd4c11a843081a7 0x10c62758d22878f 0x312238c56b19f9)))) (q (q (q (w 0x15242a2831f0802 0xeb424b440195be 0xc446043ad8762 0x2f605e88648063) (w 0x8cc07086650669 0x69666981a4866b 0x55a142c4eb0509 0x119a0abc1550976)) (q (w 0x137224bc42d1a2a 0xcc400643fd87fa 0x132e006828e8977 0x118e29884630a5d) (w 0x2f7a29fc015001d 0x189c1ec45a5846e 0x334c6ce43d9811a 0xf7c13b8d2904d2))) (q (q (w 0x37c1d642699c12 0x1ee443288b301c6 0x1d423a4277811a 0x38ea1efc445088e) (w 0x3e242d8cc4f1e4a 0xc646d545f990a6 0x34422fcc8530bf2 0x36b416146038676)) (q (w 0x2afa316ce1f0c17 0x13419246318622 0x18c40aa860b0592 0x9141888289002a) (w 0x43c1fe8e628593 0x56c0a881391e72 0x91400a81570c5a 0xc4468e829118ca)))))))) (q (q (q (q (q (q (w 0x1dfc78388b4821f 0x22ca192c5d115ca 0xff604688bf14fa 0x18b40db82cb064a) (w 0x31942b28245002a 0x43c154460b8622 0x43e00a860b1362 0x14c440f8c0d106d)) (q (w 0x182e2e8877f0eaa 0x16143058379117d 0x3a1c632808d0aca 0x398c019810b1746) (w 0x6dc0a881390552 0x55c316815b021e 0x91400a83110592 0x31942b283248067))) (q (q (w 0xb14165862d036e 0x5418882c90066 0x1594632410b848a 0x6dc08583fd021f) (w 0xb2c16480150c5a 0x9141888033058a 0x1e042e883aa802b 0x22fa019c08d0e9a)) (q (w 0x221a085c08d041a 0x23444a88771abe 0x55e1b184088273 0x214a0adc04b0ec1) (w 0x9a4707420d9ae6 0x10d41608c048553 0xb263688b151202 0x1422192c42d1ab5)))) (q (q (q (w 0x2340ca41498292 0x89c1838278832b 0xeae046852686f3 0x1492204c08d0a55) (w 0x2344554509811a 0x149e04688088a4b 0x221a295c08d1075 0x23444a4585811a)) (q (w 0x18b604688768c17 0x22e2318c08d117d 0x2344284633811a 0xa8e04682a28c6b) (w 0x1ee231bc08d1165 0x2344114639811a 0x189e04686268c7b 0x33ba152c08d0549))) (q (q (w 0x2344d3464b811a 0xa8604682a08c9b 0x11aa327c08d1da5 0x234473446b811a) (w 0x194e0468e7c8ca3 0x2cca32bc08d1e31 0x2341c4465b811a 0xf6046803c8713)) (q (w 0x54a067c08d019d 0x2340c54153811a 0x141604685048317 0x6aa291c08d0a45) (w 0x23412641ab811a 0x6c46358ac0811b 0x6c60c682470986 0x146c0d881890cc1))))) (q (q (q (q (w 0x6c6249800e8313 0x622126c48f001d 0x6c051818d0036 0x16612480588313) (w 0xe6a247c4c91731 0x10dc156439b8516 0x124e21b8580855b 0x312022c0410089)) (q (w 0x146c0e540c5848a 0x6ce28a81b28397 0x202261c2490a2d 0x17440184081851a) (w 0x16062e786308a2f 0x10aa01ac03503c1 0x2c23a41e18012 0x2e00583408857))) (q (q (w 0x9fa088c3310221 0x27a4018427d84fa 0xcc63bc863084ff 0x16121a0c6e50c61) (w 0x188c57944758bae 0x4c626881308c47 0xc22bcc2450af1 0x26e4244466196d6)) (q (w 0x16ae21385aa8913 0x104a106c20d0c61 0x10e400740238046 0x10e621d800e8827) (w 0x3a1ddc3bb001d 0x12b400743bd877a 0x12b6257800e8877 0x3a257c4b1001d)))) (q (q (q (w 0x3b400744b18966 0x3ae075800e81db 0x3a259c4b9001d 0x124400744b5896a) (w 0x3e24a800e8923 0xefa1e1c4790785 0x11e407843bf88f2 0x9f613d827c81e3)) (q (w 0x17ca098c1430261 0x37ec46f4479884e 0x12e66e38958892b 0x21b2011c0250045) (w 0x872107cd31041e 0x39e210ec4e90326 0x24a441845f38466 0x19a6213842d105e))) (q (q (w 0x11321b0c57106c1 0x191c41e444d98ae 0x10b40ab45718a56 0x19be3048d5c82af) (w 0x8e4069809900c9 0x6f40708305086a 0x1a9c15b82c102fa 0x59c1d886890d26)) (q (w 0x14bc29886cd148a 0x1dac0fb88e50046 0x1e143be89990eaa 0x17444fb86e50efe) (w 0x20d43d38839072a 0x19ba032c8370a56 0x134415417d854e 0x14fc368806502fa)))))) (q (q (q (q (q (w 0x5f629585d10efe 0xe040dc86b30445 0xc0477682af0652 0x20ac1658829089a) (w 0x20bc6df89cf0c12 0x190c0be85c3084e 0x1e24358874f11ca 0x17443bf87850efa)) (q (w 0x20dc29588350f4e 0x14fc03286150b46 0x5f4026857082fb 0x782032c53f00ca) (w 0x2244418417d8fc2 0x1dc030882908e6 0xe040f082c1118e 0xa3c15e817d067e))) (q (q (w 0x3ba4170826f04aa 0x20bc27685eb144a 0x25ec3b5874f03ee 0x127425084a31332) (w 0x275c372877f0f0a 0x20d43d3853f0ba2 0x10a441c883d0a56 0xfb4032407780ca)) (q (w 0x14fa111c0770c2e 0x346c04786d10cd2 0x20a4111882b1aba 0x23943bf80771266) (w 0x19429585d10efa 0x1de50282c880cb 0x5f2017c617005d 0x17ec54c84ed0706)))) (q (q (q (w 0x20f44eb88eb0946 0x1dfc4bd89990f4e 0x14ac2e787850ed6 0x1e143b583a3085a) (w 0x68429f852b0b9e 0x25fc1108c8317fe 0x88e29585cf0f0a 0xe41c58c651051)) (q (w 0x1e143b5877f1332 0x2d3a157c77d11ca 0x2dc42338b63024e 0x15dc15e85a709a2) (w 0xac1378707055e 0x128c41585fb0ec2 0xfdc351804b0942 0x1624017883d13ae))) (q (q (w 0x19427a87a70a5a 0x1dac3bf86b712f6 0x173c3be871d0f0a 0xabe29f842d0a56) (w 0x113c2338b5d0135 0x10b4344868d056e 0xbfc2b28c388137 0x1ec5028cfb107a)) (q (w 0x17ec238809b02ce 0xabc41b89e90dca 0x1c743c2876b0f4e 0x173c3c486430efa) (w 0x1ee29f842d0a56 0x173c3bf89990db9 0x56c41e42af8a56 0x14fc296802f0aee))))) (q (q (w 0x56e03284f50f4e 0x5406c82391051 0x275c32e86a30946 0x25ec29587a70bce) (w 0xb2629f88370eaa 0xf2c1648c231079 0x7fc0ad84ed118e 0x29142fd8a990aca)) (q (w 0x1dac3bf897b1332 0x10b429585cf0f0a 0x56e03d82af0a7e 0xe5648582bf008d) (w 0x56c650883106e6 0x1a8c415858902e6 0x25ec032802f107a 0xdce29585cf0efe)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,224854557212676),(2,18791727109),(5,1769952589660782610),(6,1787965339641208836),(7,990907380299677786),(8,1058472919515340958),(9,72846340961487381234901150),(10,1148556459149582519),(12,145140367032329),(14,11275534473),(15,13423018121),(16,13423149193),(17,13578406981847363199015),(21,1842014031989407748),(22,8744815148463740543149),(23,140204713009383),(24,2080888),(25,1896147400223670310),(26,842272647731691668),(27,13691617436),(30,116561655300165),(31,222656339492894),(34,1017916331868364964),(35,13825851550),(36,1630363545428959311),(37,14943574136288721600516),(38,17114734779),(39,8560329698827304501431),(40,636377653495591240556359360676),(41,3357699268671271485465),(42,16107577515),(43,1148557008905388090),(44,139103053717691),(45,140204712616119),(47,139104395894985),(49,959382182841122972),(50,140203169054772),(59,567644163431758773977285657463401581158404),(61,9408650187653043879976),(62,10182981046451145187346),(63,693329840980653572514457526280),(64,9334971336238478729369),(70,1878117600899850290),(77,846839544045186157086352195588),(80,59489240630730059022887711671664656388),(81,828762947421675656),(87,93700606421159527641382971),(91,1261038134314082324),(93,68725651447885),(94,12483231802),(95,23576857594774246886965252),(97,4464575970687882436630),(98,927844889882189994),(101,1765473183786131486),(102,8818602140153620652183),(103,837768495127003156),(105,1396149973036474387),(106,112162870960277),(107,192969525542942),(108,60149858986494796431211147441253531652),(110,71952436469305585431718450693018927108),(114,1270046982769172501),(115,114861087508186732713115652),(116,13209012797532610945097),(117,102814874558554),(118,102815008776282),(119,8671005645374336860327),(120,86871888846939),(121,13909813414352698925109),(123,13909353997162793885743),(126,175926021586973),(128,2804202370317785858069),(129,229256563671093),(131,130869614557032126341136409),(132,129205166940317),(133,138552693817468),(135,140200283398255),(136,30830707804499984368853061),(138,1153053459425517727),(140,896282852139376662),(141,4612194985664594796585),(143,11363464594523139874845),(145,175925887369247),(149,1540278907021287455),(152,15975290243231277899801),(153,140754602877138),(154,66528037437488),(156,963886881912586332),(157,1711436583045472316),(160,1531292598487629901),(163,1297054836638056472),(164,71939646596776410226450632),(166,88521290514584),(169,4427569894748198256658),(171,4464575986632948785207),(172,4169446102449175207977),(173,9408650187653043879975),(179,1315079681447624741),(180,1612428867082706982),(184,959366238378991769),(189,1396172513025081391),(190,4237642504136405557876146087762578430339809284),(191,1324114368627277863),(192,732949363068065809792615391240),(193,229256563482677),(196,8523301086746266378393),(197,102266796179507),(199,1044962122311262374),(200,37783396438941595500732420),(202,8486340043503918055506),(203,175929981124653),(205,60154260742281253800663759216609443884),(207,4464472393944639283225),(209,1607811458002092040),(210,8744716069821694279861),(211,195730117034069),(212,1085495069048946846),(213,5132043911975644857291557976891575),(214,4464575984432985858089),(216,120959836307546),(217,1085494517682479240),(218,72846340749793457857699976),(226,7822248249102035132568),(228,1148531167295135902),(229,9408879919618994905257),(230,8744747599968431595675),(232,1787965339506991108),(234,163831125254187),(238,1914088669464338473),(239,118211795583124),(240,2804139310576415580188),(241,1396220891536728102),(243,11073953860),(244,170159960976382565622559508811757157294084),(251,233653805047855),(252,1333126515751460872),(253,117112149319766),(257,9371792768990681841823),(258,13135396861812385611816),(260,1657464312124285038),(261,1139539913173590187),(262,1135007169977663547),(263,968374537346736281),(264,11275026472),(265,77380661380308376802107567),(266,8781708649255543210138),(268,28110846098317549125206020),(270,1044962119492493490),(273,77075662337253735464771622),(274,138554573168797),(275,255039224581488759049782706180),(276,117110136447129),(277,140203504623791),(278,968389382431424665),(286,14351828127814722674706),(294,120960373571674),(296,255039224581425708654999519236),(298,1747438439814627332),(306,118209782292633),(308,66801084593026195388702873),(310,139104396075221),(311,1769956437951479812),(313,108202661236107752769912862),(315,70729023176733214770561051),(318,8560329705972787765399),(319,2080836),(320,124836237972856040606588932),(321,855784546662342809),(322,129205166981284),(323,127008023060649),(327,1783467236833591300),(329,1823999633479925764),(330,126037305920902459894153284),(332,1805985234970443780),(333,1148544913002537143),(334,220457316237342),(335,68725584339012),(336,64382236690005368275009700),(337,101717040857240),(338,101717040758936),(340,64987621932511118841028729),(342,127008023158991),(343,98959536529449),(345,224855362748446),(347,213860246470686),(349,217708537167902),(350,215509513912350),(351,140203236221103),(352,213859440934916),(356,567633361913020544702092439578184687968300),(363,218257487446020),(364,1878069769727811588),(366,27506124907062259125280772),(367,170434436227127),(370,970648358126779305362058788894),(372,307032101584111000490510352388),(376,1153060608600088763),(381,216058464190468),(382,195730117132488),(389,8458787376444604343399796638449668),(393,628945479714227896453975949493),(399,76773726363573865208463530),(402,563000537063809074),(403,1765453939111026734),(408,138550546071676),(409,222655533957124),(410,27506087941517068296691743),(411,56826565858343750584852941956515512324),(412,213860716535812),(416,16912449572),(422,11953868503918762827842),(425,31133049908326391034822660),(426,14352963048115160891414),(427,1017916331734122660),(430,9408807862024956977305),(432,1612347497383583817),(436,12027664488512367419461),(437,2804202359321729925138),(441,9408897922467933618215),(442,2877975834164675854366),(444,51509674117993261630972688203079892996),(448,218259165700100),(450,30830043577578349324812292),(451,8376907545459016745709079408107524),(452,594280739766361240182206038168),(453,500954801041260622132185604226164587741212),(454,990902432296378528),(455,27505866598602031528894468),(456,71334740848004541286244489),(457,127008023158965),(458,1148548762367017147),(459,202324166189097),(460,71032915266498804355358901),(461,1044935731011985544),(462,140204712976571),(463,9298240005718479437935),(466,77380661362287930776977560),(469,131957033582760),(470,32342123319906908749578244),(473,12544930002089819013140),(475,767553957406898157617884225540),(477,129206375243866),(478,129206509461594),(479,113263389532251),(480,1603328200145076242),(481,128656686538843),(483,1032473125813915479506268962820),(484,37480131907816965250711556),(487,382843905034723349),(490,15238762551872810606596),(492,628949711139036958549752348821),(493,103916332425365),(495,841827035144225535293424549892),(497,23892107332),(500,1153060608600088757),(501,34155032438489284604035076),(504,127254089643612146487451652),(505,59489890163016414495491372106742177796),(506,1540292101295194191),(507,8389599277),(509,8855405546412485181637),(510,9298212921440498843690),(512,628944875251318074295981588650),(516,131957033337000),(519,1513254010252525640),(520,7464768567526741854268912224682012),(521,14295916634),(523,124809335447700),(526,299614738767522564064554704900),(528,15238528364692187340804),(532,17114734827),(533,382843904430669842),(535,8781690634857973473449),(536,130857723322555),(540,14430134362),(541,14832803930),(543,1711563579859837011),(544,161082882801668),(551,1783477685348655150),(552,140751717138629),(553,64641419521852573970057645351766310916),(555,9445872497405590020283),(557,6652907672143294846633571762028569),(561,896301837850667813106811633668),(565,4868357730335917194840709566234718),(568,202317723689007),(569,4464575984433589985302),(570,25234669652),(571,4095654622004349616158),(572,12544920987185862844436),(574,2256101356080684308355045538839687533285532501705515745284),(577,12765709898993914953754),(579,1769956439092584452),(580,1770110369579368466),(581,8781695141207319666846),(582,28110846098320297904275460),(583,1139528917520589001),(584,120960373178458),(585,968391031363322009),(586,9445881501856065781943),(587,423388398590771222),(596,1387141124380139545),(597,93700237486280254487199846),(598,14832738394),(599,16980353114),(600,14832345178),(601,121510330343514),(602,121510330736730),(603,108211995887642779113414729),(604,140754468380844),(605,14647034588035769851908),(606,1153054010053828780),(609,1058448729051570340),(613,22972025790621703985135620),(614,1058472920455225522),(617,15237474523479162675251),(619,1153054009248170136),(620,103366643785882),(626,120960574849203),(639,990909029164490905),(641,3800421132487614603289),(642,1860088912900194386),(644,131957033582792),(647,140203773485214),(649,1153047961867444376),(651,3080446),(652,140204713009339),(654,202317723656239),(655,1441182120549802009),(657,139653412667430),(658,15436021862),(659,10201530392),(660,1058472920119468215),(661,12080578612),(665,959370087005331609),(670,17181958319),(671,2089050),(672,959382731254735001),(673,52174044722018715848550963038495539204),(675,77682819030223540106969241),(678,196819494158383),(680,132507057873052),(683,1058472919918264490),(685,138554573168874),(686,13577938677308997992558),(688,170435509968951),(697,1612347497383387183),(700,77076917053675704140742808),(701,132507192090782),(702,132507192074460),(704,25234997372),(705,963871487609323672),(706,14228062292),(707,131405465510039),(712,1139543211171610797),(713,628946084214071732561583095975),(715,127007486206135),(716,4868370110340477810546694444859544),(717,563012079989522473),(720,574461911299320603914576052360),(722,45083936612374),(725,409874297281257480),(726,1135017065582338117),(728,1153061708514181278),(729,1540281106178498585),(730,1148550411634417832),(731,17113669695),(732,1144042963648520303),(733,138552223965364),(735,93696215524059499268030495),(738,28991701042),(740,233659576467559),(749,117111143104660),(750,24483625881584896529629188),(751,1531273906924200013),(752,896301837850667813106677334020),(753,1022571721857776601146388004868),(754,8389165115),(758,14021056788617881100317),(759,15435874394),(761,369328158753071124),(762,107598862440618887127408691),(764,9445881522198909255734),(765,13909390029260159860815),(766,9445872508402115453085),(769,3416261),(770,1080966173539901552),(772,140204713058487),(773,14362280022),(774,72544293987514917947080876),(775,140204712976567),(777,1148550409620529273),(780,93699647064350406463643686),(781,990909029432926361),(783,1153052910139195544),(784,102763159288263909915074608),(785,139104395894994),(786,1787965339909644292),(787,141304291885296),(788,23576488718443417216204804),(789,8389599285),(790,13422755912),(791,7221330126217799704974524344926212),(792,16912449656),(793,16107110512),(794,12214796342),(795,15704457322),(796,983045),(797,76775607935975732257636522),(798,11275272232),(799,1135009372893061174),(800,14227791877),(801,3547457),(802,27716632626),(803,102266662002809),(804,3252489),(805,72544330867512608388858041),(806,824250549083619368),(807,495231028480565168576828571800),(808,9298194943330705801340),(809,1711506409349611640),(810,124824616366432827151122451),(811,98964436090941),(812,14363033683),(813,1896133098920910898),(814,208919693000829),(815,127242468005662085500534803),(816,9372026982013318381768),(817,28454830130),(818,28253503538),(819,28723265586),(821,2367765),(822,3252501),(828,3514649),(831,3514715),(832,3547451),(838,3252517),(849,25502392379),(851,3186987),(855,3383643),(856,3416379),(859,3416411),(862,3449141),(866,12617982821817884532767),(868,3449143),(870,1630361895893164111),(871,3383611),(872,27985068082),(875,1139540462862295221),(876,2679077),(878,23891124265),(882,991268),(886,3252549),(887,3318085),(889,3252551),(892,140754602877141),(894,3481929),(895,117111747322016),(896,108208158978402740492623910),(898,169328750534697),(905,544986138151632969),(906,3449173),(908,17114734823),(909,113262516822174),(910,3383639),(912,3449175),(917,76171182144862937689981130),(918,562982942327324692),(920,1603318854296428565),(923,9335124487216131694765),(924,139102516822164),(925,959379434062266504),(928,3449189),(932,94909974836499244401467418),(934,3449191),(935,3481959),(936,140204712829101),(937,3383659),(938,3416427),(940,3481963),(949,3481969),(950,15772303541),(954,13209003790334295916614),(955,1085498367852109980),(957,66525956857909),(961,131955422748872),(965,1414163272303042586),(966,130857655845051),(973,1396149973305188390),(976,828762948696719399),(977,93700237486280254487330902),(980,118211393167510),(987,1697917539570868265),(1000,140204713017525),(1005,36572699497683416791547923),(1008,940945655644488522878473805828),(1009,1153061706232447158),(1010,8855491114249071943764),(1014,124258908332215),(1018,563012083211010128),(1020,93701048998870216717279254),(1022,8744752085973725454484),(1034,1044948926493933704),(1036,68724040630308),(1040,959367338091905177),(1059,138551216799855),(1078,968378385771700377),(1096,1148536116775182519),(1123,8120844338),(1125,22885146716),(1129,127008023134409),(1130,25502392373),(1131,563000537063792690),(1132,139104127639708),(1134,66527366266918),(1136,26297272802366881110859795),(1137,2916517),(1138,3383607),(1144,1612350796187099174),(1146,8781708649255677542556),(1147,1139541013624758459),(1155,50033483915314),(1157,140203705983135),(1158,139652205445189),(1159,1144030861974020187),(1160,9371783757939310239764),(1161,1711484419116605524),(1163,139650460000377),(1164,1612350795918204966),(1167,508967237945057321),(1168,68727597654101),(1169,130857655943355),(1171,1144030861974249563),(1172,14430150806),(1173,120960709206164),(1176,3383655),(1177,140204713009335),(1178,1612347497383649359),(1183,1017911383462019115),(1184,186923084324869),(1185,1540287703517159503),(1187,13209409044479287640143),(1192,8120729636),(1193,8523413673437543342244),(1194,1148547113099542726),(1198,3416405),(1199,14430150854),(1200,117112082702493),(1202,1040432131384615062),(1203,11584834533905645584426),(1204,17114734799),(1205,129205234262170),(1206,544982289659494429),(1207,4464526443738176921625),(1209,1040449724912754841),(1213,3416445),(1215,3481897),(1218,1139515171880214682),(1219,140754468823221),(1223,990909030104408265),(1224,127008023060630),(1226,4464440851152175808532),(1227,139104396091548),(1228,3416421),(1230,14429634643),(1231,3416373),(1238,2924841),(1239,10330505466592283009044),(1244,2916357),(1249,563000536661114953),(1252,130307833176236),(1256,76170481055971205122007193),(1257,14228742341),(1259,8389599324),(1261,8389361732),(1262,15772303547),(1264,544983389372342325),(1265,544986138151632916),(1266,127558852665513),(1268,991300),(1270,23891451977),(1272,8781690634857973596329),(1274,1441184320042999840),(1276,98966449619093),(1278,1396149973036736534),(1282,175926021562405),(1284,1261037034668236822),(1285,129207046414517),(1286,23891451981),(1290,139104396083413),(1291,64987548177061670326337688),(1292,846779546430947482),(1293,1396163717200535577),(1295,23891386441),(1298,1657521483037859919),(1300,4612109407376003186762),(1301,2793540),(1303,5503336484),(1304,824256599485063327),(1305,130857387475127),(1306,66526292647986),(1307,1531274456680013844),(1309,109418781416517717155233836),(1310,196828622020711),(1313,23891189801),(1314,202317723713577),(1315,544987237797502998),(1316,12617996332616565317657),(1319,544986138285875220),(1322,1387141674136051732),(1325,1414164371814653978),(1326,4464526443738177118233),(1329,1612349146650828841),(1333,1387141674270367780),(1337,199023081144427),(1339,68724980146226),(1340,563000536795357257),(1341,12617996334815924117529),(1343,127008023158985),(1347,1080995317913796767),(1349,140204712788128),(1350,1540340480276619346),(1351,14832083065),(1352,1071984270166999209),(1353,50583239802953),(1355,140204713058535),(1356,202317723467817),(1358,1387141674538803236),(1359,1603398028999688244),(1360,1139543212782231701),(1362,139650460450867),(1364,170428262178854),(1366,1053944575775555645),(1371,16980353196),(1372,139103053717676),(1374,131957302050973),(1375,127006345191574),(1376,8523251547150365376681),(1379,563012083210747952),(1382,1139515171880214698),(1383,129205368488123),(1385,17114316911),(1386,140203505017022),(1392,508965585724760105),(1394,8389599292),(1395,66528037683280),(1396,1540282755714834502),(1397,1071985919434211494),(1398,1396176911071592495),(1399,963886874597425235),(1400,8560329699926614810820),(1403,837769598329626706),(1405,6936791021115223081113),(1408,128656686538949),(1409,139650460467263),(1412,1441214007326769193),(1413,1657386792661942313),(1415,7932955736791659724953),(1418,229254281846834),(1419,118211594346649),(1420,118211795673241),(1421,1657386792460804137),(1426,1531273906789957709),(1430,10920801280799883444249),(1431,1387155418031472669),(1432,1387155418434150429),(1436,1333126515751460900),(1442,99135717629538678218235929),(1443,1261054626854281224),(1449,15772303543),(1450,128656552321223),(1456,120960709206212),(1459,107597386669564494705139740),(1460,13624737989),(1462,11584834534455803854867),(1464,14020088490508136546308),(1466,139102651064468),(1469,1747441190875791432),(1470,121510330695877),(1471,117661368910023),(1473,1612350795918270511),(1475,1441214007326769199),(1477,68723436609562),(1479,544968543817842708),(1481,139104395952316),(1482,12765570287955625025562),(1483,120960574963781),(1485,1387141674135920659),(1487,1396146124410445846),(1488,100065961246871),(1491,1513254010252492869),(1494,5503483954),(1495,1459212463790161989),(1497,140753394958541),(1499,1441220603456757785),(1503,1342104577746755623),(1510,8744603470484557111450),(1513,208922041360444),(1514,231453305266226),(1516,1153054010523590816),(1520,139101912670389),(1526,23891189805),(1530,68724980097074),(1535,1333127614860410916),(1542,8120606761),(1544,66526561099826),(1545,8892393622247847714991),(1548,17114833086),(1549,140204713017557),(1550,1531271707766530077),(1551,12545227169837714227229),(1552,1531271707766693965),(1553,17114833134),(1554,544996034964021289),(1557,208915598581837),(1570,1396148323769294870),(1571,1531292598890307604),(1573,1139513522209980564),(1574,12617996332616766644249),(1575,140203907727550),(1577,229253879095315),(1578,11584825526704914251795),(1581,1657386792460804144),(1582,25503178877),(1586,140203705983159),(1592,1040444776170946718),(1595,99135717566478937183559705),(1596,195717969240100),(1598,66528037683241),(1599,27984830505),(1601,162730741145638),(1602,12617982821817884336153),(1605,25502392365),(1606,7932955736791659724959),(1608,10330568524683647590420),(1610,103373488145590321424834580),(1612,8892371085556134215816),(1613,118211594346655),(1614,140204713017564),(1615,140204712829116),(1616,1148547113099509926),(1620,15906439365),(1624,103915929665685),(1628,1396149973036736550),(1633,66526561083442),(1635,16980517051),(1636,15906611389),(1639,140203504681135),(1641,112162871140533),(1643,1062978719843958971),(1645,70126184003807081819349128),(1646,990909030104211609),(1650,208915598630997),(1651,2916549),(1652,208915598630989),(1653,1441185969645805593),(1656,202317723590735),(1658,8389599291),(1659,8389042217),(1660,544986138285875268),(1661,202317723713581),(1662,202317723713583),(1664,208915598581789),(1665,12617996332616565383199),(1668,828761849184362533),(1672,3416132),(1673,1351801),(1675,1396146124611698710),(1677,170428262178838),(1678,104465954169001),(1680,7859159751647963676825),(1685,11806479219253901189161),(1688,968374537346662553),(1689,1148520721666203814),(1690,124259244089522),(1700,8855513644349823500479),(1704,855784546662473897),(1705,563012082740985903),(1709,68725651423282),(1710,102266796671027),(1720,60755311630180695435149465),(1722,15385665521447409958971),(1724,118211795869897),(1727,88521290481813),(1729,140203236245679),(1734,14832804012),(1736,7932919693699177447573),(1738,226507784683580),(1740,140752253853853),(1748,9445872475962764271764),(1749,17114734782),(1752,66525956890677),(1761,139101912670395),(1762,7859263338287885222045),(1763,16980517045),(1764,1139526716349587604),(1767,1053946229137195179),(1770,13577614378549717614644),(1772,1071985919098699943),(1777,140203773452446),(1778,9408879910273146044591),(1782,1040435979809628329),(1786,9445818463005819003055),(1787,9408915964910835785879),(1789,1153061706769293465),(1792,140201558532279),(1794,140203236450487),(1795,140203705950367),(1796,968391031027835033),(1798,1040449725516857497),(1799,8117535783462223683705),(1802,12544200348022960726045),(1803,1612347497383321641),(1806,1144019320927740062),(1809,846777347407716521),(1810,24361189426),(1814,138552223965370),(1817,7822252752701058416789),(1818,1139540462862434491),(1819,116558635663509),(1822,15503868082),(1825,1414162722144378906),(1833,860288694569083016),(1834,102265185853589),(1838,9408857404369636933782),(1840,140201558532283),(1847,463915845555773481),(1857,113812272791734),(1859,918837140468826260),(1861,824258248618221716),(1868,563012083210739753),(1878,1135009372893577279),(1881,15503868085),(1888,1080994218401947820),(1890,1080963973643755579),(1898,846777347407683748),(1901,7822239234750920949799),(1911,1035946125621264534),(1913,13209309970786117189679),(1917,113811936993429),(1919,113262516986039),(1926,1613945),(1934,983013855466622432636825837576),(1937,108208159095515022501929030),(1939,9298122893429356421191),(1942,1711499812279394416),(1945,96722920826073209880674358),(1948,10805797016),(1949,140752253984969),(1952,23891517517),(1957,1153060607593382069),(1962,140754603090107),(1967,1531305793096966229),(1969,227054654545973),(1970,103366643761306),(1972,1139539913106489500),(1974,8670987630975558926500),(1977,6789226074625289781384),(1981,9445881516149314109622),(1982,923348437818704008),(1983,1297054836503805975),(1985,1612349146651091011),(1993,1035930177266196582),(1995,2449701),(1996,139649251942449),(2002,76171182126819398229393511),(2011,93701049016916508178088039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea1cac2ad0729 0xdcc1ca88310446 0x1a8c24e882b105e 0x1624017883d13ae) (w 0x1dfc4bd80650a7e 0x88a1b9c52b0b9e 0x20f203dc07b02b6 0x19461183950cba)) (q (w 0x383410b864e82b7 0x16546fb85070b52 0x24a4237815b0aca 0x1941438a9f03f6) (w 0x1dfc4bd89990a56 0x88e41887850ed6 0x20bc3f082c9120d 0xf2c611815b107a))) (q (q (w 0xabc54c856507de 0x20c4111880f1baa 0x27a4372815f00f6 0x25ec3d3853f06e6) (w 0x173c3c2876b0efe 0x33d441e407b8a56 0x134415852b152e 0x1ee032807b1072)) (q (w 0x36aa0adcdcf02b9 0x1242111c9691c02 0x99a157cb011df6 0x2b344c28e3702a2) (w 0x54410142c985de 0xe8e0a88a1886e7 0x8c405e80150c69 0x98471b83a287db)))) (q (q (q (w 0x3542ed444d84c6 0x12bc36b40d583da 0xe9c2018cda8ae3 0x12b425880368b2b) (w 0x12c67008c18895b 0x219a2edc5b91179 0x93230ac853002a 0xef4126464f8776)) (q (w 0x19760758490877b 0x3ac4b54669806e 0x54c03682548cdf 0x54a036c639056e) (w 0x182a338c09f013a 0x76c0f04325864a 0x13a454844f389e6 0x19d607587768ce7))) (q (q (w 0x152233bc49d11ad 0x232c23c45498776 0x2db40a94479893a 0x118c1d7827705a2) (w 0x14c40dd852f0c72 0x11720ddc0bd0c6e 0x18e42f0427796d2 0x116408b86008bc3)) (q (w 0x45e2af80371572 0x1f2193c307064d 0xf4c126407d81a6 0x1242069c41308ba) (w 0x104c06983d393f2 0x1a0e0a283ea8cf7 0x340a345c1930b05 0x130c42a412f825e))))) (q (q (q (q (w 0x2a94118815f104e 0xc45c7825714aa 0x2a9436842578496 0x19c22f834f1b86) (w 0x92c21182cb04ae 0x113c5464257933e 0x22f42ed84711466 0xeb416b80f5132e)) (q (w 0x14c429a85650762 0x108c3de80590c02 0x104c296803103f6 0x14d646a88c280b3) (w 0x14dc2ce864b0bb5 0xeb466386ff06b2 0x28240218a3108d2 0xa44047880d015a))) (q (q (w 0x370c15c8d1d0512 0x1140ae81b700b2 0x172c21185c70f7a 0x14b4018843703f6) (w 0x238c0c28bed0826 0x2a941188855046a 0x303441340458496 0x1d544bd8535008a)) (q (w 0x1df438e87850ed6 0x1b444cc87870cf2 0xc421185d10efe 0x16655288c6808b) (w 0x15040c2c1850b05 0x8fc2e682b9886e 0x14de1a7845e8a6b 0x2f822cec43719b9)))) (q (q (q (w 0x306c64f86171766 0x192e01885cb8982 0x99c131816b0549 0x1a461218f69010e) (w 0x14da349c16b1da9 0x32a43004537810a 0x218a34bc43708aa 0x32a422f469b815e)) (q (w 0xfaa34fc0850d3b 0xe0c57381350ad2 0x324405c80b7028a 0x57c4348c4b00ce) (w 0x1b9447286791a36 0x1df43c38097068e 0x22f413f88b71132 0x215440687bd10f6))) (q (q (w 0x18046e3869f0bb2 0x173205cc6970c96 0x3b5420484e9009e 0x266433084ef02be) (w 0x192c6e385d90efe 0x2d82027c0b9047e 0x13e300804f1952 0x17ec19f84710c51)) (q (w 0x1e143b589e9118e 0x10b445e88b70bb2 0x21ec44c88690b66 0x1c7433c8005101a) (w 0x2e62ec877d0f0e 0x1a42027cc9f009d 0x173602786010d3e 0x173411f8d1304cd)))))) (q (q (q (q (q (w 0x13c7b480870c96 0x3c3422a404f8982 0x80c07884130b9b 0x18a612181c309b2) (w 0x25c2fd811108d1 0x9fc40688bd10aa 0x44621e877d0e3a 0x33ec348c09b02cd)) (q (w 0x176c3db84710dca 0x22dc13f88bd10aa 0x19e427a8943000a 0x1e1c088876b0e3a) (w 0x7ec2e887850efa 0x18c1e284230826 0xdf412586290abe 0x1b5c663804f010e))) (q (q (w 0x1372314c64b0982 0x31479c8697882a 0x2afa34fc1c309b2 0x11a41b7808f1dfe) (w 0x7ec1d483590756 0xf841ee873b0846 0x1c7434f855f00c6 0x1a4c00e85d90efa)) (q (w 0x192c36b8cc70c52 0x18a602784c1010e 0x104c12682af08a9 0x90c2748952855f) (w 0x21a44a1841c8d3f 0x12ac44c88550bb6 0x2664472871d1372 0x1a7c2ec877f0efa)))) (q (q (q (w 0xabc300816d03ca 0x5b4150864b0c52 0x10762c884c10486 0x176c3db8a050d21) (w 0x1b9427681f710aa 0x190c34d8943000a 0x2664472871d0cf2 0x1df43c3878909ea)) (q (w 0x1744088877f0f0a 0x371c1e2842303f6 0x92c20e803700c6 0xabc043837d0c96) (w 0x18a458184c1009e 0xadc1e58b7a8223 0x10b42fd8ae11532 0x22f441388690b66))) (q (q (w 0x22dc276880d1132 0x1df44cc876b0e3a 0x1a4c2ec877f0f0a 0x18a415781111b8e) (w 0x13c1be864b0982 0x136410180f08223 0x3c345b041c38386 0xabe32584c10407)) (q (w 0x157c30041118222 0x117c6e4834f1b8e 0x44420ec4c108b2 0x21420e4111809e) (w 0xcca027c04f0222 0x2ebc23f84350866 0x13b40b3868f0dde 0x327c027411189de))))) (q (q (q (q (w 0x10762cb8556809f 0x42608486970189 0x117c028833b03cd 0x18041f4864b0e72) (w 0x13040278f69010e 0x1a7c0208dce809f 0xbbc1ed84911caa 0x1462098be10992)) (q (w 0x56a069c4c901a5 0x186472a81730082 0x13a40288f330922 0x104c06983db04b2) (w 0x1e2447286430172 0xb2c32585d90efa 0x2f8426482ef1606 0x96471e4041809e))) (q (q (w 0x13c020843716ea 0x14619d827e8083 0x104330843708aa 0x1060278be10992) (w 0xf0c021814d0dfd 0x104c26d85f707ca 0xbd41a780630836 0x34e5f084c905ee)) (q (w 0x5364348a1b1131 0x13c0698dc70081 0x1324209864e8083 0x53442a415b97c2) (w 0x17643be88e5101a 0x104177864b1416 0x218a020c5cb009e 0x3acc330414d9d8a)))) (q (q (q (w 0x2ba20adc41302b6 0x21ec44c835f099e 0x9662ec877d0e3a 0xca419581430d05) (w 0x22f4406825906bf 0x19e4321800502b6 0x192c2ec87870f12 0x13c5f083c50596)) (q (w 0x56e0ad804e87b7 0x11dc1b186dd04e5 0xc8c0a282550b52 0x189415a4323856e) (w 0x59c0df80df18f2 0xcbc10f822107d6 0xaec34486ad0646 0xc1418182b7007e))) (q (q (w 0x964434887b1132 0x1dac3bf86b11332 0x1e2432187850e9e 0x1445e880d0bb2) (w 0x14b42ec87870cf2 0xabc1ed815b0172 0xbbc165864b0496 0x9ac0278be1078a)) (q (w 0x164a002cdc70082 0x9742c1819302aa 0x117c2e38dc70aa6 0x123c1a7806301a6) (w 0x132417b82f5000a 0x16020804f17c2 0xbdc30b83a50fa1 0x14d2020cbe10992))))))) (q (q (q (q (q (q (w 0x10400240d38516 0x3c3422f4005809e 0x192c0028041810a 0x160278be10992) (w 0x13e260867b1b85 0x19720adc4130921 0x27e413b41bf8826 0x8c4608425d849a)) (q (w 0x9de41f88551132 0x1ce2157c4370c45 0x9dc260841307a6 0x32c44b54277800a) (w 0x14422f42b593f2 0x2f343004051856a 0x9266e18249022e 0xc4260820304ed))) (q (q (w 0x9fc0228b968407 0x130413bc83f116e 0x2da466b42f5800a 0x2e3c033845f082e) (w 0x186c7b488d90596 0x19ac03e42f78982 0x27d45c780fb1efe 0x2c0c43489fd059a)) (q (w 0x20fc42a823105ee 0x1df43c488e50c86 0x2c4002843d0ba2 0x1f601882f50406) (w 0x38d217ac2cb171d 0xbc6178898f0a8e 0x19c04182f51ed1 0x13fa17ac4c10e72)))) (q (q (q (w 0x95c13f8f690676 0x17443bf82f504af 0x20fc42a823104ee 0x1f410180050982) (w 0x2ecc2af407d8062 0x185c2608c9d0ea2 0x80c6cc88d88407 0x185c2608c9d193e)) (q (w 0x1a7464e420380fa 0x327c1018aa10982 0x2f64260807d193a 0x185c10189970226) (w 0x130403e8c9f193a 0xb1c4fc845880fb 0x44e122803703ca 0xf84101c08908b9))) (q (q (w 0xd7c40641138226 0x115c1014277917a 0x130400281130bee 0x22da089cabd00fa) (w 0x80e41f8045808a 0x180417980050111 0x44c688833b08ba 0x173c3bf84c10406)) (q (w 0x9740ad4089800a 0x2e420984c1000a 0x6fc7b440898112 0x1172027c4c1009e) (w 0x23dc4b589f91e1a 0x2e604480050982 0x16cc779837504ed 0x226440688af04b2))))) (q (q (q (q (w 0x1c743c2874f117a 0x26e43c486430efa 0x44e2e7877f1332 0x18041658dc3078a) (w 0x9ac26085290172 0x22402782a700fa 0x12dc45740b9800a 0x73c062841d10f6)) (q (w 0xf140d5811282b7 0x7ec0ad82cb1b86 0x9ac153804f0172 0x1d3c3bf899900fa) (w 0x22400285cf0f0a 0x226488883e809f 0x44e02780b9800a 0x1304089806708b1))) (q (q (w 0x6fe5528c108227 0x13c089841303f6 0x734062404f800a 0x13a43f641138c02) (w 0x96626085cc839b 0x21ec0d5856501d1 0x56c30d8dc311ea 0x171c2608203039e)) (q (w 0x26643a7805903f6 0x108c2e7877f0f0a 0x1f4002804f04b2 0x27e4124404f8062) (w 0x3a622a834f056a 0x31c1d38f730755 0x93426e8b550192 0x70c0f781eb082a)))) (q (q (q (w 0x73412481170226 0x180407482f10106 0xd3c39c82471b86 0x222041c4c108aa) (w 0x13c041873900ce 0x226018800500fa 0x1441f80510089 0x112028c0890982)) (q (w 0x20fc2e8877f04ae 0x13c260800500a2 0x108c02c40458112 0xc40228089000a) (w 0x20c1fd84dc808b 0x13e260843708aa 0x13c03380b90061 0x2dd421b8c9b1afe))) (q (q (w 0x13e002807d008a 0x13a028c38d08dd 0x11603e80451632 0x13045c98aa11429) (w 0x13e02284c108ba 0x2854086855905f1 0x1304002800f1726 0x6fc44c400f998e)) (q (w 0x331c0278b69001e 0x3e0188005008a 0x9b400780050405 0x3e022805f008a) (w 0x3e00782af0089 0x1d4464e89330c19 0x3c3048c9f00b6 0x1600284c100fa)))))) (q (q (q (q (q (w 0x3e33a80ed0af5 0x148a022c38309d9 0x35c26a404f83fa 0x1f616e878a80bf) (w 0x390a041c303170d 0xb5408f408981c2 0x24344f440b98466 0x3bfc2cb81b0818f)) (q (w 0x21b416440d7858a 0x43600280c681d3 0x180455b84c70385 0x45e21c824c8227) (w 0x434018411f895e 0x56e24f896e821b 0x13440d5c121148d 0x3ac6e18f68837f))) (q (q (w 0x10e408f84910776 0x19bc01b41cd895e 0x7f649183bb1b86 0xfac2d742038e6e) (w 0x109c5924247881e 0xeec29c8e348493 0x162c02380ed0362 0x12bc27382030b1a)) (q (w 0x80e21c8b528363 0x18ea126c2ef0731 0xbbc1268313039e 0x142a126c4e70482) (w 0x82c20042578ac2 0x82e12082ef0dae 0x12ba123c709048d 0xbbc1208ab70386)))) (q (q (q (w 0x2a6420384dc8387 0x22c0648297104e 0x57c3b58c4b04c2 0x22f42e786e50f0a) (w 0x2af40e182ef0482 0x3d7a0e1c031000a 0x57c3bf8c4b12ba 0x222c44c86e50b9e)) (q (w 0x1b5c24c8031000a 0x38cc13041c38386 0x96617782411896 0x10ac15d812b183d) (w 0x7461a1823503a2 0x1c743218471118e 0x17ec0b2895d0ed6 0x1dfc3c2877d0f12))) (q (q (w 0x20fc4f485d10dca 0x222c45e86591132 0x70c01887bd116e 0x44c2b841c3800a) (w 0x3a2089c2ef0482 0x3c408f40e98482 0xe8c0f783731d82 0x44c55e82ef0482)) (q (w 0x25cc3d48c70823f 0x312c130808b0182 0x9040898abd023e 0x1bcc38640c185de) (w 0xda2089c369081e 0x13dc51281670db2 0x1dac3a78023148a 0x148c3bf87851332))))) (q (q (q (q (w 0xc42e886e513d2 0x47e45788bd0b72 0xdf4002824b0182 0x3060e18461021a) (w 0x169c27b8a250225 0x1dac3a785b9115e 0x209c3c2834b050e 0x20fc60685d113d2)) (q (w 0xc444588bd0182 0xdf400281c308c2 0x87c0b340c1821a 0x122089c1351532) (w 0x1c24089840f0ad2 0x28341a183d50d12 0x26643aa876b09da 0x1b943bf87850efa))) (q (q (w 0x222c45e88690b9e 0x92c01887bd116e 0x304086837d000a 0xc432c80588093) (w 0x12606080050092 0x1dac54c8421081d 0xd0c1a587850efa 0x22f43de89e90ba2)) (q (w 0x16e42b48287104e 0x16645e88b706fa 0x2bc4522851b104d 0xcec3c284070ed6) (w 0x27a408f85d115ce 0x92c45e846106fa 0x1b941e78b8e823f 0x2a9441f82cd13d2)))) (q (q (q (w 0x21a402c811f0387 0x10e446940599116 0x12402c8030823f 0x12608680050182) (w 0x1662b8855503f9 0x3da429d80eb1431 0xbbc257857100b2 0xaf4506826e80b3)) (q (w 0x3ae0ed84ee8183 0xca407e8cb905d2 0x11dc10d830703fe 0x13d40d886c50492) (w 0x7f6153852d0bce 0x20fc1a986c500b1 0x28d44f08c5309a6 0x86e38e80310f7a))) (q (q (w 0x1ef40fe88af0ade 0x1c74472895d1332 0x4ac0df832c83fb 0x320c0b182e88257) (w 0x7fc59c8c1f1612 0x88409584770402 0x6c42178249104e 0x14b42f384f509ce)) (q (w 0x159415380310f7a 0xbbc4718ed4837f 0x74439883b284bb 0x25744cc87bd146a) (w 0x190c3be871d0efe 0x226444585cf0f12 0x26645f681d18062 0x1c7432c83f50efe)))))))) (q (q (q (q (q (q (q (w 0xc444c85cf0efa 0x307c123426d8ade 0x88409582b706ea 0x16412e8249104e) (w 0x22bc2b7826d107e 0xfd40fe8855037e 0x266432c87bd06fa 0x25fc3b5877f12ba)) (q (w 0x190c3be871d0f0a 0x226444585cf0f12 0x20fa02cc2a70062 0x236451b820b00f2) (w 0x1444580f5093e 0x10420dfc1b109ce 0x1b140df81fd8bf6 0x1dac3bf895d0362))) (q (q (w 0x173c3be871d0f0a 0xc400288bd1116 0x22bc5c1821a8417 0x1d3c3bf86590416) (w 0x222c2e7877d0f0a 0x22f402c80311132 0x82e002810d0092 0x47409580111f31)) (q (w 0x6c40df81fd0062 0x1dac3bf895d021a 0x190c3be871d0f0a 0x22f444585cf0f12) (w 0x742095c031000a 0x215412e883f19fa 0x1c743a78659128e 0x1dfc4cc80230efa)))) (q (q (q (w 0x22642e787850ed6 0x22bc29182090062 0x43402c820b0256 0x1e143b586590092) (w 0x1445e88990b9e 0x65c06040598062 0x307c11b85bf15da 0xc43de8b0310aa)) (q (w 0x8ec32a412b90d2 0xd2c21583c9071e 0xecc52780b50686 0x99c1468067101a) (w 0x320c165815f04c2 0x20c59c8c1f065a 0x1ef418181ff03f2 0x25fc4ae877d0cb2))) (q (q (w 0x8843c486430f0a 0x267c382883f047e 0x226444585cf0efe 0x188424340b58062) (w 0x11dc2bb81230eba 0x10bc4138221016a 0x14b42f384f509ce 0x190c3bf895d0f7a)) (q (w 0x19641fa85650f12 0x222c2e7877d0e3a 0xdea05ac0311132 0x106c1f283a10772) (w 0x2034040801b098a 0x2cc45a388d9107e 0xcec1a5824701ea 0xadc324801909da))))) (q (q (q (q (w 0x26643de837d0576 0x1e143b5877f133e 0x19641fa87870cf2 0x222c2e7877d0e3a) (w 0x22bc2b780311132 0x9520d8c199016a 0x7461a581bf87aa 0x7f614582950686)) (q (w 0x7f4104caa51469 0x6c41828c1f032e 0x25743be86590f7a 0x173c3c486430efe) (w 0x21a401888991116 0x30401482468363 0x3fc5274029856e 0x3ee168832f01f6))) (q (q (w 0xc1419681250355 0x209c11080fb0052 0x2d4457856f0362 0x4341be83f50256) (w 0x25744cc86590f7a 0x23943c2876b0efe 0x1e24321877d0e3a 0x22f444c888b0b9e)) (q (w 0x2d64348031000a 0x307c11b85bf0821 0x21a40188b0310aa 0x20400d8f7c81ff) (w 0x2d1c27b880d06b2 0x19246f68019115e 0xc0c11082bb104e 0x3ec41f833b05fe)))) (q (q (q (w 0x1044598896d183e 0xa5200cc03106fa 0x65c104828b03a2 0x209c00888af1f06) (w 0x4741828c1f18fa 0x1ef408680ff0032 0x1dfc4cf895d0cb2 0x23943c2874f0ed6)) (q (w 0x190c3c386790efa 0x226444585cf0f12 0x21a40188005117a 0x17ec0248059016a) (w 0x22f444c85cf0cb2 0x28ca00cc031000a 0x274c1c4405986e2 0x29c13d8405038a))) (q (q (w 0x11c3d4841506da 0x914074830f061a 0x2d62b28a448103 0x58c5ff81730a22) (w 0x934143883f104e 0x1dac45e837109ce 0x642e8878512fe 0x112a07dc10d0092)) (q (w 0x127c1a1848101f2 0x32c02f802905f6 0x1dfc35b895d1332 0x15b421387850ed6) (w 0xa5c05b880c81ff 0x238c625826100ce 0x1e1c33c877f1332 0x48419640b785de)))))) (q (q (q (q (q (w 0x2dc41382210186 0x8c441f80ff0612 0x1dfc3688c53045e 0x109c3de87890c86) (w 0x17443c2874f1706 0x222c0e6846106fa 0x22f407d88af10aa 0x4340248019000a)) (q (w 0xbbc4718afa816f 0x11f41ef883f101a 0x1b44629822f0462 0x1e24321874f12ba) (w 0x266401184270f7a 0x209c3c2876b0efe 0x215405b852314c6 0x17443c2874f117a))) (q (q (w 0x640e680051116 0x2de07d88af0092 0x266452e849f0781 0x31fc41340c3884e) (w 0x8d4061880d04ca 0x109c2e8877f0da2 0x1594040883f024b 0x167a095c88b039a)) (q (w 0xc341d5801d102a 0x3a412e80811a62 0x1ea477f82888103 0x18ba074c245014e) (w 0x16a424f8b9b0642 0x30c1248a250b4e 0x20fc074880d14ba 0x13dc0b983590102)))) (q (q (q (w 0x22bc05b812b0a46 0x1ef4445842701f6 0x25744cc88bd039a 0x1d3c3b5877f133e) (w 0x17443c486430f0a 0x4340248019000a 0x16406689908103 0x2de1b88aea80b3)) (q (w 0x8dc3bf899d0da1 0x215468d808f10d2 0x1df4472808110d2 0x13ba061c0190ba2) (w 0xcac11082d103c2 0x50c1248197065a 0x190c3bf895d1332 0x33618285d10f12))) (q (q (w 0x2034436820f0639 0x8ec07f811d019a 0x118409286d1107e 0x21a43de85d10efe) (w 0xdf410184270ade 0x204002888b117a 0x640618059115e 0x11f2066c10d0092)) (q (w 0x34c440683df148a 0x109c3688aa50476 0x1ef43c4864312ba 0x2664011874f10d2) (w 0x5cc3c2876b0efe 0x8c21c846e8047 0x33429184f706b2 0x222c0618059115e))))) (q (q (q (q (w 0x1e143a788bd0102 0x12400c80050ba2 0x177200cc031021a 0x331c00c40239842) (w 0x16607684908093 0x7e2040cf390921 0x127c70a40c3802e 0x2fb412a40cd884e)) (q (w 0x3ee0e1886881d3 0xe3c24f844f1729 0x3fe1a1842b05ae 0x640248dc701f5) (w 0x6fa00cc0051116 0x6fa024c345067a 0x67c2228c77079a 0x109c00b85ab0092))) (q (q (w 0xdd4100804e8093 0x178c39e404f825e 0x2a4c276823b093e 0x3ee21389070692) (w 0x3a200cc0190061 0x3945ca40e9941a 0x2542072c6b7088e 0x8d42158449049e)) (q (w 0x2fb44ae83390da2 0x392074c99901d2 0x2a2a072c42712ba 0x22c0648a99080e) (w 0x9646258261102e 0x371c44282ef0482 0xe12064c0050032 0x1dc21a8607016a)))) (q (q (q (w 0x8dc55488c7162a 0x11c406480570602 0x1e243b588e50c86 0x57c3bf87850efa) (w 0x221442286e50b9e 0x14fc00287af1106 0x371c30b85fd0496 0xc5407840778032)) (q (w 0x7945668a19016b 0x14fc17785ff156e 0x1b92064c7d10c2e 0x534110821f03c2) (w 0x1e24321832b065e 0xb2c270813f0ba6 0x126c7a585ff07ba 0x1f441258499093e))) (q (q (w 0x371c30b85fd0192 0x43600c853f00ee 0x1a24384840f0225 0x35d467886e507aa) (w 0x1dac22282490686 0x1e143be800712ba 0x1c4c2e989e30efe 0x15c125810d084e)) (q (w 0x371c30b85fd0192 0x44e00c853f00ee 0x91c09a83ef0b51 0x3841c782c1043e) (w 0x2e541a180f901c6 0x35d43b584450492 0x1e14003895d0d6e 0x1c4c2e989e30efe))))))) (q (q (q (q (q (q (w 0x15c089810d084e 0x371c30b85fd0192 0x1e00c853f00ee 0xb4415b8c550581) (w 0x59c0f0838f0d12 0x11c41e583b1075e 0x13b42978a4519f6 0x266435887550ed6)) (q (w 0x2b9c2e7877f0f0a 0x1ebc44188850dca 0x3a2a03bc5650a7e 0x1b94033880702be) (w 0x127c11d844707be 0x22c418586d1004a 0x14fc4ae8941084e 0x8ec1a1844081c3))) (q (q (w 0x1b9446384ed02ce 0x109c1258a45043e 0x3842d4853f1282 0x1df44cc895d0ed6) (w 0x1dc2e7877f0f0a 0x1c61185650496 0x142fe80c900ae 0x261c00c8dc70c2e)) (q (w 0x18ba003c0190c2e 0x27b40144077860e 0x17ec1f585af00ee 0x1dfc4cc84270d8a) (w 0x1df438e87850ed6 0x10aa03bc7890c86 0xa0415d40e198a6 0xb3c091824681f3)))) (q (q (q (w 0xd0c21582c1043e 0x1682089c4ed021b 0x146c14b801b1ca6 0x35244b981148247) (w 0x7bc3f1831b142e 0x12e409980c903e2 0x3064303853d0bfa 0x6430b8dc70fa2)) (q (w 0x205c3f28c24824b 0x185c4c3412b9102 0x205c63e88848267 0x3240918c18827f) (w 0x4cc6e386170bfa 0x6e40b341238032 0x13b429884ef0136 0x14944a185730ace))) (q (q (w 0x18e412581990246 0x19943ab874b0e3e 0x1b443638a1b0a4e 0x27b43168635017a) (w 0x3240c586450e7a 0x14fc21386170bfa 0x4cc31b8dc70c66 0x1c00285850032)) (q (w 0x2eb404e80fe8137 0x1e6c2d2817503ba 0x19fc2ef809b0c7a 0x199c33186c70e22) (w 0x62c18086d10c8a 0x17f431b80c9017a 0x18e430b8dc70266 0x14fc0028585084e))))) (q (q (q (q (w 0x26e00386350032 0x182a04ec1a309dd 0x3d2a04dc0070136 0x3ec31686171e76) (w 0x2f429f8c230aca 0x1614099863700b6 0x26c00380050c72 0xa3404540078032)) (q (w 0x33240f78da904c2 0x4cc2fe8007156e 0x1430b8dc70fa2 0x1e04d823f0032) (w 0x22e00c8133024a 0x37ec25883190c3d 0x185c60c86070116 0x1132003c0070032))) (q (q (w 0xefa045c241054a 0x2a1c485409b9d06 0x102c358807c8193 0x21ac573877f01ee) (w 0x234c2b288850b9e 0x108c32c8607152e 0x220c42282cd118e 0x185c29f80050f5e)) (q (w 0x15c0038d5d00f6 0xbe00c802f073a 0x1c29f842715ed 0xbe00c802f073a) (w 0xf0203ec77b1089 0x33432280f7846a 0x1df44cc895d00fa 0x1432c85d50efe)))) (q (q (q (w 0x1c00c807b0a7e 0x3ce079884480fb 0x109c06680f70da1 0x1dfc4cc895d01e6) (w 0x1473084030baa 0x181c003807b0a7e 0x1f460c82ff0c2e 0x172407940f78032)) (q (w 0x330c44085d10f0a 0xbfc2b280f71aba 0x1403e8c190c0e 0x6403d86170a7e) (w 0x296a017c02f000e 0xbfc1f381f705ba 0x30642588881110a 0x1ac436889b9084e))) (q (q (w 0x143bf87851332 0x8cc30786090a7e 0xbc499805b00ae 0x175400c800700f6) (w 0x2bb41fa80be805f 0x92454e85e102ca 0x1c4435c875900f2 0xcd42f986c70e3e)) (q (w 0x238436886450cc6 0x8c421386390c16 0x15e05e86370c6a 0x161c18d89910229) (w 0x15c303853d152e 0x1f8c17f80bd059a 0x185c03d8c19073a 0x6429f80050b0a)))))) (q (q (q (q (q (w 0x29aa02bc02f000e 0x121203cc16505b6 0x49c04c812d075a 0x1e412a8355056e) (w 0x5ec06682490d9a 0x1c4435c867f0eb2 0x191433386630d8e 0x18e402b8525011a)) (q (w 0x8c40028585084e 0x18dc003807b0c6a 0x15e00c853f005e 0x94c59780710781) (w 0x1914166873d0d72 0x8c402b8519017a 0x109c003807b0c6a 0x14fc002802f0b0a))) (q (q (w 0x33423140578032 0x1b4c3ab87110112 0x109c31c865b0c8a 0x187c25840718466) (w 0x308c54386171bf6 0x64499860f0c12 0x2f42b2863700e2 0x15c02d8c231266)) (q (w 0x14fc002802f0b0a 0x1600c800700f6 0x231c11a842b0be9 0x1dfc4ae80cd1332) (w 0x18da003cbed0ba6 0x28ac124401998b6 0x3894298402f8696 0x16e2138aee80af)))) (q (q (q (w 0xef424880ed008d 0x4ac42240718872 0x174c16c877e80fb 0x2fe3d78889011b) (w 0x2b943bf82e701d1 0x1446140cd8ba6 0x7ac4e484da81d3 0x145420f85c10b7a)) (q (w 0x3b630e857f0852 0x20fc07487bd0199 0x107c04084dc819b 0x129405d40818872) (w 0x1411983ec8177 0x1dfc4cc800681e7 0x1ec29f84270ba2 0x2fc4174007819a))) (q (q (w 0x1912003c005000e 0x29e430540bf81e6 0x12742178e050c5a 0x33600286310a7e) (w 0x18c429f8c470b09 0x1c5427783cf000a 0x276c2f487950e82 0x161429f849d0a56)) (q (w 0x1c01880050c62 0x107c28a85bc800f 0x3d040ed821881ef 0x2a6207dc10509de) (w 0x17ac0828c8b091a 0x145420f83a8822b 0x49625089d68247 0x1441f862b1185))))) (q (q (q (q (w 0x3d8c1188614824f 0x4ae3bf877d0da2 0x2092099ce6115a9 0x536002807b1486) (w 0x63456a81e310a5 0x58e0028ca102e6 0x8b2095c0050255 0xac440582ff1b06)) (q (w 0x14fc1c782d50952 0x2e7c1c24175800a 0x219c00a88531a2e 0x21e450f828f02ea) (w 0xab44948a7f011e 0x10d42198381112e 0x4ac21185c3085a 0x266429f84f517da))) (q (q (w 0x23943bf86b1133e 0x5d600281990efa 0x214c21682310da1 0x14fc53f842f112e) (w 0x5ee002858909ce 0x219a0cfc23312cd 0x2b5417f819f1246 0x1ec5bf854b036e)) (q (w 0x1624273877f0d62 0x3ab43fc419f800a 0x24a41ca8e05011e 0x16240b1817b033e) (w 0x1ec003814d02ea 0x26e43be88e5024e 0x142e8877f1332 0x4418a8ad4829b)))) (q (q (q (w 0x34cc14885788023 0x18ac0a64163831a 0x28ea0a6c12700f6 0x5d612a83ad0d4e) (w 0x9cc11883b70da1 0x1d3c3bf83c711ba 0x17443be88e50f0a 0x67e07585ea82f7)) (q (w 0x68e002862b1159 0x225c216812b0bb1 0x1be400284290a7e 0x49c30e800700f6) (w 0x380420c84948357 0x6ac7aa86468363 0x2320d5c1270c3a 0x1842046c9991372))) (q (q (w 0x1419841bf8a1e 0xd9c67e817a8387 0x2b4c2878775023a 0x8c442983110c22) (w 0x36c4368812b10ce 0x1dac29f8897085a 0x22ec4dc87850e9e 0x6642e8877f1332)) (q (w 0xb746d8412b800a 0x214c44888670e92 0x211c2b682ff13fa 0x23c1ac84f70a9a) (w 0x4ac21b892908de 0x1ac429f88bb0386 0x1df447287850e9e 0x17443bf89991372))))))))) (q (q (q (q (q (q (q (q (w 0x49c03d81a30356 0x2340028007029a 0x49c03d85d10efe 0x219a03dc007087a) (w 0x14412408d800a 0x4ae002855a824f 0x225a0a6c0050ac5 0x1443c417b800a)) (q (w 0x6ae00288ac8347 0x22220e1c0051175 0x1440541cd800a 0x78e002863083a3) (w 0x22d20f2c00510a5 0x1431341ef800a 0x7f600287ba83e3 0x38b2101c0050e55))) (q (q (w 0x143284209800a 0x83e00286528417 0x274210cc0050b01 0x147d2421b800a) (w 0x8b60028fb6843f 0xd02122c0050ab9 0x142dd4247800a 0x93e0028774849b)) (q (w 0x3c8a129c0050e01 0x1431f4259800a 0x9b600285ac84bb 0x3c9a13bc005073d) (w 0x14112427b800a 0x9fe00283d8844b 0xff2148c0050bf1 0x1400a4295800a)))) (q (q (q (w 0x42e002810a802b 0x11e2106c0050419 0x4a423f4005800a 0xabe03d80308253) (w 0x10b424c80bf1b29 0x107c24a860b09b6 0x10a430e853f03c6 0xad630e86f88563)) (q (w 0x1a040b2808900d9 0x15343c7813b067e 0x2eb42f985c5145e 0x182c2168363017e) (w 0xac43168361056a 0x18dc079853f000e 0xabc21485250cae 0x78c29581830e96))) (q (q (w 0x2f4c22f406d80f6 0x17cc3c7833b00ce 0x182c21680bf175a 0x18d4622808f1252) (w 0x1c0c186c700da 0x10a429580f30a7e 0x1ec0f18657055e 0x3ce02680bc80db)) (q (w 0x1c6403d82af00da 0x33a412a406d855e 0x10c0548eee82cb 0x5dc0fc84fc8087) (w 0x32320bbc45b002e 0x10c2d841f9861e 0x138c09b8daa8087 0x193a158c41f09ae))))) (q (q (q (q (w 0x10e458b42c18872 0x12b41608668858b 0x16cc29342c18872 0xf1410142c78c16) (w 0xf9c1ff82ff06be 0x143c023861109d6 0x24a4054806d0456 0x1d642f0422b92be)) (q (w 0x159c3cb806900e6 0x8ac31b820f019e 0x2c640c185270dc2 0x19429f8891017a) (w 0x78c32b8639055e 0x1ec292806d0c66 0x8cc53b4069800e 0x182c21680bd00ca))) (q (q (w 0x78c03482af0a7e 0x1594050407380f6 0x1d2c3328611046a 0x354c08187950d8e) (w 0x1cc1888cf711aa 0x78c32b863900ca 0x10b4292806d0c66 0x14fc03d80690c16)) (q (w 0x15cc0de4069855e 0xc9a039c5670a62 0x10d42198a2505f6 0x1d34332876b13fa) (w 0x23c3ca87970d92 0x18e429f892911aa 0x1494036863303c6 0x1a403d86350462)))) (q (q (q (w 0x2fd2050c2af00ca 0x14fc050860b085a 0x1ec31a823103c6 0x1c157806500d2) (w 0x1ec0188e0500cb 0x2f4119866480d3 0x2dfc101824d02c6 0x139c2c48ca1085e)) (q (w 0x1a4305842d017e 0x193431e80310a7e 0x1e5403284f519ee 0x14ac0f188d50f1e) (w 0x9c2034c07b00da 0x1a540a3817f0166 0x19427a84890d0a 0x1d04118872d19ee))) (q (q (w 0x22418080790d92 0x195c041878f0d9e 0x1e6432189f50172 0x14ac46a87950d7a) (w 0x1a431a8b8b01c6 0x14fc0f1806d0c66 0x166203cc07b0062 0x29428085070546)) (q (w 0xab41ca8de308de 0x19421b892914fe 0x18f400380690062 0x14ac03681e319ee) (w 0x1e03d8079017a 0x1e540038bd50c15 0xc429f81e311aa 0x14ac03486350462)))))) (q (q (q (q (q (w 0x196125800780f6 0x3a2034c16b000d 0x17ec011406d922e 0x1e61828cea8047) (w 0x11ba03dc7a90e35 0x3372044cc4f147a 0x2860038541151e 0x29630e851312bd)) (q (w 0x210442d815710ad 0x184c05282230d46 0x28429f877f12f6 0x37d2050c5d100da) (w 0x124c0ef80890ffa 0x21430e84371c1e 0x2260038243083e 0x17ac0af82cb0541))) (q (q (w 0x1c4bd899909de 0x257c7bd8376814b 0x1b2059c2230c3a 0x8bc05240b98446) (w 0x14fc3d1842d0da2 0x1dfc3be88e500da 0x187437c80a10172 0x2162050c5d100da)) (q (w 0x25ec052c6a31242 0x14fc05cc5d50efe 0x187415840bf80da 0x3e4c05080be819f) (w 0x38e2d981768143 0x10e30e81b10085 0x38e1b1894301c5 0x1e6c13a8093044d)))) (q (q (q (w 0xd740034093846e 0x6d425e84508207 0x107c290801b0752 0x55e00382970c3a) (w 0x2cc0b1ccc30399 0x8dc0ab8c1102f6 0x23429f822303ca 0x24a0bfc0a100da)) (q (w 0x1d3c472843506c2 0x1e143be86d1162a 0x8dc18085d50efe 0x14fc06782910346) (w 0x187421481ef03fa 0x1b4046817f03a2 0x2ca049c0a10356 0x1d3c0e6817b0112))) (q (q (w 0x39bc3658427085a 0x14fc11181e5045a 0x24c093806d011a 0x5da044c0a10356) (w 0x10c0bd827b0262 0xd84024822d039a 0x1bf43a781dd11ca 0x1df43c4895d12fe)) (q (w 0x68c2ec877f0f0a 0x7f42d1853f019e 0x1b421481ef011a 0x7440d58093024e) (w 0x2212021c0a10112 0x67c0be40499242 0x26e442f8a2509de 0x35fc028408980ca))))) (q (q (q (q (w 0x10dc0548b611256 0xa2c0c240519252 0x1a8c0444093800e 0x1e143a7876b1e5a) (w 0x14fc25184a11332 0x25ec2f4837d00da 0x22602185d10efe 0x213c050c2df1251)) (q (w 0xd42054c863015e 0x214299845f0412 0x10c30240af800e 0x19c0a189ae8167) (w 0x3b5413382b71026 0x67c0af82cb04aa 0x2894277851d0bd6 0x26e442f87fb10ae))) (q (q (w 0x2cc3518007047e 0x1e143a7876b015e 0x12644cc87870cf2 0x25ec2f484a30942) (w 0x1b429f85d10efe 0x10400340b38112 0xcec0fd84548083 0x1fec42b89e907e6)) (q (w 0x1a8c02180a910be 0x2cc02085eb04ba 0x26e42f484990112 0x25ec3a788e50e3a) (w 0x1dfc3c2877d1332 0x127448940418ba2 0x10405f40898bd2 0x1c0b8820a8083)))) (q (q (q (w 0x79411b81630153 0x23429f81030486 0x2ce003806d0082 0x1c7048b7d0b39) (w 0x266413684ec819f 0x58e0e685d10efe 0x2ce02080b3019e 0x2664278833b01a9)) (q (w 0x14cc3bf815f0412 0x90c05485d11042 0x3fa054c0070082 0x94168896d0106) (w 0x177c51a823b0226 0x35638e8943085a 0x257435b876b0c86 0x1e143be87891332))) (q (q (w 0x2a40e682190efe 0x70c0fe853f06fa 0x10c03681ab011a 0x2a602080b302f6) (w 0x94c11f828d0f41 0x5ec21681ab041a 0x1e143a780070a7e 0x68c23985d9011e)) (q (w 0x2cc0bd842d0152 0x6ac046806d0a7e 0x38040f240a98082 0x239427b8d1b15a6) (w 0x17543c2877d0e9e 0x35e44af808f06b2 0xb4408340b39252 0x43206fc0df093e))))))) (q (q (q (q (q (q (w 0x1b442768a250476 0x109c0d581fd005e 0x190c06f89990a7e 0x1e143c4876b0e9e) (w 0x2cc0e685d50efe 0x6ac036853f06fa 0x74402181c3011a 0x962017c0410152)) (q (w 0x10dc4af83590eda 0x1d3c0b180070356 0x10c01785d90f0a 0x94448c402f8082) (w 0x1222059c36506a6 0xa2417f819701fa 0x13ec04780cb02e6 0x8840598469049e))) (q (q (w 0x1d3c3bf899903fa 0x190c3be871d0f0a 0x6ac11f85d90f12 0xb2c71140b3800e) (w 0xd4c4b080630106 0x49c139828b0572 0x7f4463823b0166 0x1e2432187850e9e)) (q (w 0x1c0f281ab0bb2 0x1df438e8943085a 0x14fc0d581c30bb2 0x286c29f87890262) (w 0x7442ec877d11ca 0x37c06a81cc81bf 0x257435b876b0c86 0x1e143be87891332)))) (q (q (q (w 0x7f41be85d90efe 0x10c0e181ab011a 0xbc0bd806d0a7e 0x9ca06ac0410152) (w 0x250c0f281ab0166 0x25404b874f0e3a 0x11cc3c2877d0122 0x10b402181c30bb2)) (q (w 0x7440bd806d0a7e 0x35413d81a30152 0xbe01780410356 0x64c0d48a3109b9) (w 0x1c11f841f0a2a 0x363429b80368083 0x272426f4043800e 0x313c0f5831b026e))) (q (q (w 0x84c07b85c10396 0x10a42bf861d0b6a 0xbc28a841f122e 0x16243394091800e) (w 0x13a413e40958a36 0xa2c28d8ac112ca 0x26a054c007047e 0x5542a28ad507ae)) (q (w 0xdc470280b712aa 0x26e2c484e70a7e 0x28cc056836f1cb9 0x1c2c484e70a66) (w 0x17ac1658e07014a 0x14fc2e8877f12f6 0xbc48b809b0b12 0x152c1eb814c8137))))) (q (q (q (q (w 0xa840a8816d0a8a 0x25ec12185eb0596 0x24404a85d10efe 0x245c017858909ce) (w 0x14fc05c80070136 0x10b42fd4095922e 0xdf442d88130fc2 0xbc29f829b0396)) (q (w 0x26644dc87850ed6 0x17443bf897b1e5a 0x1a8c0038091122e 0x2462e8877f12f6) (w 0x90c0ae856514e5 0x13a40c3816b0ce6 0x25ec3aa85eb155a 0xbc28d85d10efe))) (q (q (w 0xa8204ac007012a 0x13bc19d815f09ca 0xb2c24c899909da 0x174457289d70efe) (w 0x2fc0038091012a 0x24ac13f84548123 0x25600384370b3a 0x1a04dc0d3000d)) (q (w 0x26543fd40a58726 0x8bc02e80611a42 0xcfc1c082d7118e 0xb84276815f051e) (w 0x128c42b881309de 0x245c29f89d70942 0x17ac16589991372 0x2442e8877f12f6)))) (q (q (q (w 0x1dfc4bd86a3000e 0xfdc0f0405d8ba2 0x1284572810509de 0x266448b853f13ae) (w 0x1dfc05f805d0332 0x16d202ec0650ba2 0x27a2048c0070396 0xc0c159870f174e)) (q (w 0x13b2056c3ef060a 0x2b407e8b670796 0x9141108a9907de 0x1dac32180910386) (w 0x1dfc3c287891332 0xdf40e581270ba2 0xfd42ba4091800e 0x2b615585310402))) (q (q (w 0xa3c16881450655 0x1d740e880ad140a 0x57c17d82d71042 0xd1c19f81cd0476) (w 0x13b44f68c1109de 0x13d42d1842903de 0x10b438e875503fa 0x1e243218e0502f6)) (q (w 0x1df429f877f1332 0x1c04881a30ba2 0xaec0228f1c815b 0x49c18182211532) (w 0x13d417f812f1bda 0x1e144bf876b04d6 0x70c2fd877d0e3a 0x5ec29f842d015a)))))) (q (q (q (q (q (w 0x17443bf89991c0a 0x2ce00380910346 0x11a41ac84e90a21 0x259418c808f1bc6) (w 0x14fc216818d1bda 0x2cb40a3408f800e 0x60201cc03903fe 0x1a1c34c8039008a)) (q (w 0xcb420682990526 0x88454c82d1059e 0x23c09382451612 0x5ec05681c30166) (w 0x25fc38e86431c0a 0x1df43c489990ed6 0x68c2e8877f0f0a 0x7f427a826b0122))) (q (q (w 0x109c05081cc8073 0x1dfc3be86d111ca 0x14fc60885d102f6 0x1b401c81e5046e) (w 0xbe02e808d005e 0x3ea01cc1c5000d 0xaa400340459372 0x2b9468486e480bb)) (q (w 0x380468e406d800e 0x153c2a4408d9af2 0x73c4b584eb19a6 0x1c0b584c2811f) (w 0x1c007808e8123 0x1b940cf81e0811f 0x4144cc80450176 0x173c3bf897b0bd2)))) (q (q (q (w 0x2860cc806515ca 0x76c42184cb118d 0x10fc27783490686 0x1294572810509e6) (w 0x3a2056c04500ca 0x9040b889270142 0x2ce0748007005e 0x12d401b816d1d0d)) (q (w 0x2142098cdd0966 0xc3c14140b7800e 0x1c28a84e90026 0x13b470b819a8027) (w 0x1d5401782a7116e 0x266436e87850e9e 0x1ab404785cf0efe 0xac14989470e0e))) (q (q (w 0x22bc68081410dba 0x209c44586591132 0x25ec3a7871d1372 0x1e143be899912ba) (w 0xb1400985cf0efe 0x4e01780b70166 0x266427686dd01c1 0x222c42a8d010057)) (q (w 0x174c3bf897b104e 0x2cc01780b70026 0x29c0fc807a8027 0xa341208d31161e) (w 0xcec1f1407b800e 0x21429b845f1d0e 0x26644bd8c5d000e 0x249c01785d10efe))))) (q (q (q (q (w 0xcec40c40138026 0x7b41658d8d08be 0x214410853302be 0x104c66e40b3800e) (w 0x117a05bc0070876 0x26640428c5d19ce 0x1c2e8877f12f6 0x1dfc4cc82fd0173)) (q (w 0x4e07480130ba2 0x4c05dc04d005d 0x2fe14b80068027 0x1a069c28d000d) (w 0x5bc00340d58516 0x3860b6800681bf 0x1a07bc25b000d 0xbb400340fb84be))) (q (q (w 0x44e1758006820f 0x1a097c241000d 0x99c003413784c6 0x51603281668283) (w 0x1a0a6c261000d 0x2140034167847e 0x21e0438006810b 0x8f20b5c76d000d)) (q (w 0x334c003416d80ca 0x5de03282e882df 0x1a0becded000d 0x3714003417f9aa2) (w 0x60e15080068303 0x1a0c2ccdd000d 0xd4003418d8436 0x66e1418006806b)))) (q (q (q (w 0x1a0d1c06503c1 0x19403f41a5834a 0x6a64b0800680ff 0x1a0d8c243000d) (w 0xe6c00341b59042 0x76e2a08006838b 0x1a0b8c171000d 0x72c00341e18452)) (q (w 0x7ae75980068397 0x1a0f6c269000d 0x167400341f99a42 0x7fe1d1800683f7) (w 0x13ca088c0650221 0x22c003406580ca 0x22e51287e0800f 0x2160428a8f1255))) (q (q (w 0x37e05f80df1ae1 0x842070c0e10509 0x175c3bf80df0056 0x7041618e1d040e) (w 0xfe40b78037008e 0x136c0a5878307a2 0x129c08b805909be 0x10e4017812f0932)) (q (w 0x2154042888b03e2 0x275c00982c50a7e 0x19c002888a80b3 0x29c010831101a2) (w 0x34c132807b161e 0x164042802f025e 0x25ec0cf81a2800b 0x11d43bf86e51332)))))))) (q (q (q (q (q (w 0x8624e84a10946 0x2140cc807b93ae 0xe0c5b840a780b2 0x13b476d8a250342) (w 0x1dac4bf874f1532 0x2204110899912f6 0x1dfc3c287af110a 0x275c2e8849d0042)) (q (w 0x1640428013014e 0x1a40a64005800a 0x1dfc4bd85eb0596 0x2fc017812f0bae) (w 0x242c204848a814f 0xafc2b2837d1c1a 0x2a6452283ef16e2 0x222c40b897b0ed6))) (q (q (w 0x1dfc3c287af110a 0x29c4eb85d1093a 0xbc0428059000a 0x4c02440058026) (w 0x16600988bc8093 0x13c27781970345 0x109401782a70bf6 0x190c3be871d1332)) (q (w 0x2b944ae8c1d0f12 0x173c3bf897b1856 0x222c29f80051132 0xbc09781710332) (w 0x17ba027c53f00b2 0x226444586410322 0x5c4002853f009e 0x5c403d802f025e)))) (q (q (q (w 0x13e017812f0332 0x17bc10889ed0115 0x25ec3b5874f00b2 0x173c3bf87851332) (w 0x14fc44c888b0c82 0x1ee05c804f000a 0x21603d80b9124d 0x54188819b037d)) (q (w 0x15b40d68b668117 0x21144cc876b0b5e 0x88409f887d1102 0x128c24e877f0f0a) (w 0x275c2e880210942 0x1ec02480850116 0x13c0028013005e 0x62406340218172))) (q (q (w 0x8405f80b70a7e 0x16629f8058809f 0x1ee05b853f1115 0xe2c1a1800d0b7d) (w 0x1dac4728065051e 0x2b941fb85fb1332 0x1e143be84a5094e 0x19642e789d70efe)) (q (w 0x1ec42a88990f7a 0x2dc29f800500b2 0x452027c04f0332 0x1dfc3c2897b0ed6) (w 0x1ebc40b85d113ae 0x1ee02c804f016e 0x2dc41be84090439 0x1dfc09a85fb12f6))))) (q (w 0x1ef432c85170442 0x4bc02c82111132 0x2dc29f80050026 0xbc01080d3009e) (w 0x43 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,224854557212676),(2,118207768666233),(3,7822266266799347925144),(5,1769952589660782610),(6,1787965339641208836),(7,1085496715363180634),(8,9408897950511386812585),(9,16174489721),(10,140203437547703),(12,13577857546541316497456),(14,11275534473),(15,13423018121),(16,824242852837924954),(17,4204153274048900502449117835242149120745635844),(20,61151708623725171578425162954159915012),(21,1878047777549000732),(22,8744815148463740543149),(23,1523833),(24,2080888),(25,1896147400223670310),(26,102815948292244),(27,13691617436),(28,954864288019062936),(30,116561655300165),(31,222656339492894),(32,8892371096002031591607),(33,959377233092509849),(34,1603332600675074109),(35,13825851550),(36,7822108606723435397211),(37,14943574136288721600516),(38,17114734779),(39,761192458054738010),(40,8117535783463566106776),(41,3357699268671271485465),(42,16107577515),(43,495454788386177066),(45,117661971996755),(46,7933059316283614634105),(47,427889248835059742),(49,959382182841122972),(50,13134424091440370221084),(52,1384613),(54,101167016157305),(56,8670960624771561537626),(57,7343118731659176033138053482995756),(59,62642323752728157513721696852965031940),(60,1441184870067068953),(61,689119470585331796),(62,594281949503887124852529635412),(63,84634990354072692666343432),(64,8892321553657015500890),(65,1441214007192543279),(67,14295474325),(68,1711484419116605531),(69,140200283398297),(70,77076954059761538892751017),(71,132506923262042),(72,129205167120553),(73,117660026478744),(74,9372026974315730346184),(77,124259109626025),(78,26391030824968),(80,92917122146394),(81,828762947421675656),(82,15503909077),(84,127007083389097),(86,517288352422571461908703979827230578900996),(87,8117526769116479152281),(89,117110270533757),(90,9408699767935506538587),(92,117108257038457),(93,17114734713),(94,12483231802),(96,881439000522756831870957355012),(97,10920972431330021548057),(98,927844889882189994),(100,9408920470160737263775),(101,1765473183786131486),(102,631421359645224686820703273045),(103,118211795812505),(105,12416639129),(106,12416639145),(107,571994796006742537070374502490),(108,60149858986494796431211147441253531652),(110,71952436469305585431718450693018927108),(112,129205167038630),(113,487341180580966929187847308135758572101657),(114,1032527225502692247679283970078),(115,114861087508186732713115652),(116,2080892),(117,23891255341),(118,140203907670217),(119,8671005645374336860327),(120,86871888846939),(121,140203906760762),(123,12685090981),(124,8376845640900675704690958349352964),(125,12684927125),(126,175926021586973),(127,470965917551810995147875068118817579352068),(128,2804202370317785858069),(129,1148536115969843353),(131,12685107357),(132,581898316800645430985002139805),(133,14228717692),(134,4103772696736363097695670754151049687749246980),(135,140200283398255),(136,59157663758912155859374491452683124740),(137,12685107373),(139,120960709115994),(140,896282852139376662),(141,4612194985664594796585),(143,127008023060570),(145,1085494517279785096),(146,68727597654093),(147,11275305000),(148,104575478007447637203345435),(149,16108069098),(151,1532083),(152,15975290243231277899801),(153,1148547113099575483),(155,103366442500244),(156,963886881912586332),(157,1711436583045472316),(160,103366039732372),(162,160531650773029),(163,1297054836638056472),(164,71939646596776410226450632),(169,4427569894748198256658),(171,1148550409620889753),(172,4169446102449175207977),(173,4464521940138549551129),(177,116561655332985),(178,117279824591115033359122436),(179,1499315),(180,1612428867082706982),(181,1925330),(182,1751932144508624914),(183,13691756731),(184,117109935120537),(186,60149737252423092858174022143835258884),(187,37479504587904174327562244),(189,14362312790),(190,127006345191593),(191,104465886994601),(192,959382731724456093),(193,7859159752197719523492),(194,120960574963865),(197,102266796179507),(198,995412628120985753),(199,1044962122311262374),(202,8486340043503918055506),(203,175929981124653),(207,208931101057069),(209,342297763620626460),(210,1067470223366906040),(211,195730117034069),(212,14295908509),(213,15436054630),(216,179),(217,1085494517682479240),(218,117110270623897),(221,492781044246897850263916228653181126934558),(225,16107143280),(226,127555631128712),(228,1148531167295135902),(229,1148544912062865577),(230,14228095060),(232,10201563160),(234,163831125254187),(237,117112149713049),(238,1914088669464338473),(239,118211795583124),(240,14295572633),(241,1015928),(242,12214829110),(243,11073953860),(244,170159960976382565622559508811757157294084),(245,1892562),(246,8154429271609441591449),(247,15704490090),(248,17249059056),(251,233653805047855),(252,959370086669648025),(253,120960709206169),(254,1015813),(255,103366643720346),(258,13135396861812385611816),(264,11275026472),(266,8781708649255543210138),(271,8855491097760222904423),(273,17114734775),(274,16108069021),(290,1657456615542980718),(291,1015844),(292,186923084324941),(295,1612415118758232134),(298,1747438439814627332),(299,93700532715274969096347703),(310,109959484973125),(311,1769956437951479812),(315,1080992568865423471),(317,963880279742406727),(320,124836237972856040606588932),(322,129205166981284),(323,127008023060649),(327,1783467236833591300),(329,1823999633479925764),(330,1053908290884829226),(332,1805985234970443780),(333,1148544913002537143),(334,220457316237342),(335,68725584339012),(338,101717040758936),(346,140203907539157),(347,213860246470686),(349,217708537167902),(350,215509513912350),(352,1058464122482819162),(355,12618536800308528111647),(366,27506124907062259125280772),(370,970648358126779305362058788894),(381,216058464190468),(382,195730117132488),(399,76773726363573865208463530),(402,7895769479477981831218),(403,215509514051639),(409,222655533957124),(411,56826565858343750584852941956515512324),(422,11953868503918762827842),(425,31133049908326391034822660),(427,1017916331734122660),(431,792315780175081872368882360324),(437,2804202359321729925138),(442,2877975834164675854366),(444,51509674117993261630972688203079892996),(448,218259165700100),(451,8376907545459016745709079408107524),(453,500954801041260622132185604226164587741212),(456,71334740848004541286244489),(459,202324166189097),(469,131957033582760),(470,32342123319906908749578244),(481,128656686538843),(495,841827035144225535293424549892),(504,127254089643612146487451652),(512,628944875251318074295981588650),(516,131957033337000),(519,1513254010252525640),(520,7464768567526741854268912224682012),(521,14295916634),(526,1058472919918108842),(532,17114734827),(536,130857723322555),(543,1711563579859837011),(551,1783477685348655150),(553,64641419521852573970057645351766310916),(565,4868357730335917194840709566234718),(568,202317723689007),(571,4095654622004349616158),(577,12765709898993914953754),(587,423388398590771222),(605,14647034588035769851908),(614,1058472920455225522),(617,15237474523479162675251),(641,3800421132487614603289),(642,1860088912900194386),(644,131957033582792),(647,140203773485214),(655,1441182120549802009),(658,15436021862),(659,10201530392),(671,2089050),(673,52174044722018715848550963038495539204),(680,132507057873052),(697,1612347497383387183),(702,132507192074460),(706,14228062292),(714,72241878047169870420320392),(717,563012079989522473),(722,45083936612374),(729,1540281106178498585),(731,17113669695),(751,1531273906924200013),(754,8389165115),(758,14021056788617881100317),(765,13909390029260159860815),(769,3416261),(773,14362280022),(790,13422755912),(793,16107110512),(794,12214796342),(795,15704457322),(796,983045),(798,11275272232),(800,14227791877),(801,3547457),(802,27716632626),(812,14363033683),(815,127242468005662085500534803),(818,28253503538),(822,3252501),(824,36270984673224759213146135),(825,130857454854313),(827,68725584338994),(828,3514649),(837,1040449174016286872),(838,3252517),(849,25502392379),(855,3383643),(866,12617982821817884532767),(868,3449143),(871,3383611),(872,27985068082),(878,23891124265),(882,991268),(886,3252549),(894,3481929),(906,3449173),(910,3383639),(912,3449175),(928,3449189),(934,3449191),(935,3481959),(937,3383659),(938,3416427),(940,3481963),(949,3481969),(966,130857655845051),(1005,36572699497683416791547923),(1008,940945655644488522878473805828),(1018,563012083211010128),(1096,1148536116775182519),(1123,8120844338),(1137,2916517),(1138,3383607),(1144,1612350796187099174),(1159,1144030861974020187),(1167,508967237945057321),(1168,68727597654101),(1171,1144030861974249563),(1172,14430150806),(1173,120960709206164),(1176,3383655),(1178,1612347497383649359),(1183,1017911383462019115),(1185,1540287703517159503),(1187,13209409044479287640143),(1198,3416405),(1206,544982289659494429),(1213,3416445),(1215,3481897),(1226,4464440851152175808532),(1228,3416421),(1238,2924841),(1244,2916357),(1249,563000536661114953),(1259,8389599324),(1261,8389361732),(1262,15772303547),(1266,127558852665513),(1268,991300),(1270,23891451977),(1272,8781690634857973596329),(1282,175926021562405),(1286,23891451981),(1293,1396163717200535577),(1298,1657521483037859919),(1300,4612109407376003186762),(1303,5503336484),(1305,130857387475127),(1314,202317723713577),(1316,12617996332616565317657),(1319,544986138285875220),(1337,199023081144427),(1339,68724980146226),(1341,12617996334815924117529),(1343,127008023158985),(1356,202317723467817),(1379,563012083210747952),(1383,129205368488123),(1386,140203505017022),(1394,8389599292),(1412,1441214007326769193),(1413,1657386792661942313),(1421,1657386792460804137),(1442,99135717629538678218235929),(1449,15772303543),(1459,107597386669564494705139740),(1464,14020088490508136546308),(1473,1612350795918270511),(1477,68723436609562),(1488,100065961246871),(1494,5503483954),(1499,1441220603456757785),(1503,1342104577746755623),(1545,8892393622247847714991),(1574,12617996332616766644249),(1575,140203907727550),(1577,229253879095315),(1586,140203705983159),(1602,12617982821817884336153),(1610,103373488145590321424834580),(1612,8892371085556134215816),(1613,118211594346655),(1616,1148547113099509926),(1639,140203504681135),(1650,208915598630997),(1656,202317723590735),(1660,544986138285875268),(1661,202317723713581),(1685,11806479219253901189161),(1689,1148520721666203814),(1690,124259244089522),(1705,563012082740985903),(1709,68725651423282),(1724,118211795869897),(1736,7932919693699177447573),(1772,1071985919098699943),(1778,9408879910273146044591),(1792,140201558532279),(1794,140203236450487),(1795,140203705950367),(1803,1612347497383321641),(1840,140201558532283),(1868,563012083210739753),(1948,10805797016),(1952,23891517517),(1962,140754603090107),(1970,103366643761306),(1974,8670987630975558926500),(1985,1612349146651091011),(1995,2449701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2476098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x84442a84a70055 0x1dfc29f807b13ae 0x8602780210ba2 0x249a027c5890861) (w 0x84017808b0166 0x14490887c80b3 0x814463407b8042 0x25ec2f582e11332)) (q (w 0x119a042c5d70efe 0xcb40a3812109a2 0x88454c83ef064e 0x16c0588085148a) (w 0x1c743c2876b000a 0x9bc3c486430efa 0xa64343828f0d1a 0x1dfc4bd85eb05c2))) (q (q (w 0x190402481250bae 0x16442289d70946 0x8405c807b1242 0xbc0978170800b) (w 0x12604580e88043 0x166002853f01d1 0x1260028049005d 0x1b1402dc35309a5)) (q (w 0x191411c81e1039a 0x7940e181fd1706 0x1df438e87850e9e 0x10b400980490ba2) (w 0x1ee02c800502f6 0x1a3c1938a050289 0x314c1a1833305f6 0x266451284ef09da)))) (q (q (q (w 0x6ac143810a814f 0x4bc02e81cd014e 0x7940e181fd005e 0x1e143a7876b0efe) (w 0x1242e887890c86 0x1760cc8013000a 0x7bc276847101f1 0x1da058c1c303fa)) (q (w 0x2c4008826d12da 0x7342ef86c50bf6 0x10b40d580e90042 0x16402e817b00f6) (w 0x7940e181fd005e 0x1dac3bf895d1332 0x17443be871d0f0a 0x4600980050092))) (q (q (w 0xa9c58480fd02ed 0x70c11081fd005e 0x13b41e580050026 0x3a430882ff0dba) (w 0x2a641228565000a 0x49c0e187850ed6 0x26643c486430022 0x1400985d10efe)) (q (w 0x46047802e800b 0x34cc188817302d1 0x68a009c02f01aa 0x2664277819f1e82) (w 0x864bd85eb020a 0x12643bf860308a9 0x82024c9d70ba2 0x275c2e8877f0332))))) (q (q (q (q (w 0x12621b804880b3 0x176017841313b9 0x215203bc091005d 0xa3c3468077010a) (w 0x17421684a105c2 0x4143bf89991372 0x22644eb85d115ca 0x13ba02ec0490332)) (q (w 0x1dfa03bc19f0346 0x862e889d70042 0x1ee25184a100ed 0x275c3bf899912f6) (w 0x1ec2f440858ba2 0x23e21b8b5280f7 0x73c60980fb063d 0x126449584eb050a))) (q (q (w 0x154404780ef13ae 0x16409784370352 0x104c0b54091805e 0x10c42be85948163) (w 0x38c43d40b3883e 0x14413880d1132 0x15440b78108816f 0x2dc05981cf0a9e)) (q (w 0x1bf44bf801d0932 0x22bc38e87850e9e 0x168c00285d10efa 0xbc04880590162) (w 0x153c0d240b993ae 0x275c24c80b70166 0x2c445780b9054a 0x1bf43a7871d0122)))) (q (q (q (w 0x17443c2877d12fe 0xbc0028059003a 0x71c7b240918b46 0xbc00782c10226) (w 0x13ba007c091124e 0x1ac3bf836b1332 0x17641a5834300ea 0x226424e8cf9149e)) (q (w 0x1644458827101a 0x2440078011000a 0x1c40168116801f 0x275c27584990802) (w 0x4bc1608113038e 0x10f40734011805e 0x1dfc4cc89b912f6 0x8c54c402d8b9e))) (q (q (w 0x22bc45e86dd168a 0x222c21285ed104e 0x1dac37e89b9005a 0x1e144cc895d12f6) (w 0x4444c85cf0efe 0x14007880d00b2 0x25407080628023 0x23c07789d70932)) (q (w 0x16401784370352 0x2edc1374023801e 0x1b7452281250196 0x209c45788bd0442) (w 0x26e401188990b66 0x26643b5871d0c86 0x1dfc3c2877d0f12 0x3c40680590ba2)))))) (q (q (q (q (q (w 0x444938011000a 0x2040d38044801f 0x26644eb849915ca 0x4600285d50efe) (w 0x251c1378c950579 0x22642528e170886 0x20344f488b70cb2 0x444458827115e)) (q (w 0x1d3c38e86791372 0x1df43c381051332 0x2b94170877f0f0a 0x1401685d513ae) (w 0xd32011c00f00b2 0x231c0008061132a 0x22dc70b838102ea 0x19c41388af101a))) (q (q (w 0xa3c0a084ed0dda 0x244cc87550e9e 0x128c16582e102be 0x1b943bf87850942) (w 0x10f42ea89d715ca 0x14017812f054e 0x249c011800f00b2 0x2c6c45b40018046)) (q (w 0x1dac41388af117a 0x3c00085d10f0a 0x238c0c1400180b2 0x3e152806c8013) (w 0x5aa011c0bb0001 0xc445674067886e 0x238c035c12f0306 0x26644bd85eb0596)))) (q (q (q (w 0x402c85cf0efe 0x50c03f406d805e 0x1f841c182bd0cda 0x2a640fb826f051e) (w 0x205c1708a2509da 0x127444287ff1102 0x275c2f584a10946 0x1dac3a786791372)) (q (w 0x1e143c3899912f6 0x1403685d10efe 0x8c000853f00b2 0x2664004807c80db) (w 0x275c165877f093a 0x1b400a8ae50ba2 0x164017812f0046 0xb2000c0010a7e))) (q (q (w 0x60a004c199010a 0x6cc19d804103ce 0x4017812f0246 0xb2c4eb8499003a) (w 0x17443bf897b0bd6 0x1f6a011c0050012 0xcfc463836b0202 0x2264276842d09de)) (q (w 0xb84413880d10f6 0xb425080230092 0x26644bd85eb020a 0x242e889d70efe) (w 0x18408c4023800a 0x231c19d816d1932 0x226427686590056 0xb8412a801d104e))))) (q (q (q (q (w 0x41401782a70142 0x17a45728045094a 0x1dfc4cc89b912f6 0x1400080230b9e) (w 0x1dfc4cc82fd0022 0x17a448780230b9e 0x8c2e7877f12f6 0xa1407b80c48023)) (q (w 0x73c0c9868b083a 0xbc09784cd000a 0xbc097805d001e 0xb92007c001000a) (w 0x22f4522842d0b66 0x209c4068899116e 0x1c744dc82e104de 0x128c25089990ed6))) (q (q (w 0x2b943bf87850efa 0x4400285d113ae 0x124004802d001e 0x266405482fc8013) (w 0x400485cf0efe 0x26e408f80ac801f 0x25ec2f485eb1332 0x243c00085cf0efe)) (q (w 0x1dfc4bd800f0bd2 0x3e0cc80090b9e 0x3db2011c0050125 0x139c0978069030e) (w 0x17ec170838a8057 0x226445e8855192a 0x10fc0328443101a 0x1dac4cc8045094a)))) (q (q (q (w 0x19e438e88e50f0a 0x8c3be81990f0e 0x17ac2f48105001e 0x173c3bf897b0022) (w 0x26640cc807b000a 0x3e2e7877f12f6 0x137a011c12f01ad 0x140f880231e72)) (q (w 0xbc003802f0932 0x442f582cb001e 0x173c3bf897b0bd2 0x243c00280010012) (w 0x173c3bf897b0bd2 0x2605d80078012 0x8943c680b50429 0x14fc273804f0b12))) (q (q (w 0x21c05a82c2801f 0x60c09b815103fe 0xb2c0108199054a 0x14fc002812f15ca) (w 0x4004800f002a 0xba008c02f000e 0x30c3f040238056 0x2a6452283ef0aee)) (q (w 0x9bc3ae8023102e 0x4944bd876b12fe 0x1e1457282e305c2 0x1ebc3ff88850efe) (w 0x13d429689210b9e 0x400880070a7e 0x114a000c009000a 0x59401082210a3e))))))) (q (q (q (q (q (q (w 0x2214441884505c2 0x127425089b90ffe 0x26644bd876b0c86 0x1e143c489d7020a) (w 0x542e88ae50efe 0x14fc00880090002 0x6002802f000e 0xbc026800781d2)) (q (w 0x2e0c11c805a8013 0x10b42d981e5118e 0x7f4033817b0026 0x1df438e87850e9e) (w 0x70c00281d10ba2 0x24074853f0356 0x3e5c0a240118002 0x23c429884ef177e))) (q (q (w 0x440f7827719f6 0x266401782a70332 0x1d3c3b5877f0eaa 0x6ac0e185d10f0a) (w 0xe9a008c0010012 0x2c2c1ac827b080e 0x1e143a7876b049e 0x49c0d581c30ba2)) (q (w 0xeac002801d0002 0x134a009c0090022 0xaec0f2800d06ca 0x231c009856f021e) (w 0x5ec21685b31286 0x1c740fe802f00ce 0x140e885d10efa 0x3a429f81ab0386)))) (q (q (q (w 0x87a009c0010012 0x3a40088013002a 0x24000802f0356 0x113c25d84688023) (w 0x10b453d8097118e 0x11c40f280a502f6 0x3c0f7801509da 0x1c7400880070a7e)) (q (w 0x1e143be89990ed6 0x240e185d10efe 0x140e881fd005e 0x40b180118002) (w 0x5dc08283de8027 0x7940cb835f18a6 0x143c3088c6505fe 0x7f4153811d0076))) (q (q (w 0x25741248427005e 0x8629f800503a2 0x30433e849f01c9 0x8e4cc829d00be) (w 0x4c012837d0051 0x7f401782a70046 0x1dfc3b589990a7e 0x173c3c281f708c2)) (q (w 0x240e18011039a 0x1dac5128001000e 0x6ac01087850e9e 0x173c3bf87890c86) (w 0x73400380090386 0x56a009c0010022 0x15bc0144023884e 0x5ec4a189ed0822))))) (q (q (q (q (w 0x26640fe80130042 0x1c743c2876b12ba 0x8c3c486430efa 0x173c3bf81ab0a7e) (w 0x70c00281d1039a 0x400880070012 0x79458d80a68027 0x6ac00981ef002a)) (q (w 0x70c00381fd005e 0x1d3c3b5877f0012 0x173c3c486430f0a 0x4e0008011039a) (w 0xbfc1af80eb02ed 0x7440fe82a715aa 0x8c4cc802f000a 0x1dfc4ae82490026))) (q (q (w 0x173c3c486430a7e 0x240e1800503a2 0x400881cd000e 0x841f381328043) (w 0x4e0098007005e 0x16a42d78569081d 0x8e406c870d03b2 0x27b446381e50502)) (q (w 0x7bc00a824709da 0xbc15380230026 0x240e1842703fa 0x1dac3aa89990efa) (w 0x1dfc4ae82490f0a 0x73400281d10b9e 0x1c29f80010022 0x18e2002c1e30003)))) (q (q (q (w 0x179400240078002 0x460f681fa8013 0x29ca009c0010061 0x19dc2c240218eb2) (w 0xa606a808c8047 0x1412015c2b50025 0x17ac213878f0446 0xb4c29f802b0b0a)) (q (w 0x4c30e8f55017a 0x612015c0050002 0x76c16985f10932 0x14140ca80bd0f1e) (w 0x182c2168223009a 0x14009853f0056 0x88c009402d8002 0x25c2d280f2805f))) (q (q (w 0x182c216802d0a4e 0xbc31a853f0056 0x3fa016c0010026 0x13b45068e170476) (w 0x1d3433281dd0d5e 0x1e543cb878f0e82 0x127421682d30be2 0x1201dc005000e)) (q (w 0xc2413c40418bd2 0x8e41a1867106a6 0x13b42b9893509f6 0x1d04364874d0cca) (w 0x18d40bc80410f2a 0x18f401d80bd002a 0x127421685250c6e 0x4003853f0b0a)))))) (q (q (q (q (q (w 0x8c002403b800a 0x33942c240238002 0xde2020c001000a 0x32144a1844f0686) (w 0x1c841f88445189a 0x1043ca87150d92 0x18d404b80230472 0xec0ab8527005e)) (q (w 0xb42c2849d0272 0x182c21685250852 0x1c009853f0056 0x150a011c0050002) (w 0x1b4c3ca813b067e 0x28bc3328bad02c2 0x18f4067860b085a 0x18d40c5830103c2))) (q (q (w 0xb4c07682230c5a 0x4c29f8023017a 0x1340008005000e 0x4f4055402b8026) (w 0x14c3058929189e 0x13405e818b0602 0x14fc2bf802f0c6a 0x8c01585270026)) (q (w 0x62c53b40238002 0x4002802b817a 0x429f8030805b 0x4c026802a8077) (w 0x161401d8427005e 0x8e00280010046 0xae01180010c65 0xe2017c31702fd)))) (q (q (q (w 0x3540b381030052 0x3fc012810c8053 0x1dac357864307ce 0x11c6a9834b0476) (w 0x29dc3cb878f0f32 0x161405182d30012 0x5c400d80bd0112 0xdf429281670116)) (q (w 0x182c216802f01aa 0x1c018853f0052 0x24c00280010056 0x6e00080310052) (w 0x11c2b38ccf0c6d 0x326c70084990236 0x10dc6bc8051017a 0xc408185251122))) (q (q (w 0xac000801b0c7a 0xe5c1d44025800a 0xa63cb833b0ed6 0x161424e85e913b6) (w 0x14fc081801d004a 0x6c31e83ab0062 0x8c00080050056 0x6d407f8584804b)) (q (w 0x1b7454c815f0796 0x1d043b586af09de 0x1e5c3c78d530476 0xb4c0048a770f2a) (w 0x149404580bd0d46 0x182c216801b0c7a 0x4018853f004a 0x96002802b000e))))) (q (q (q (q (w 0xac35180290011 0xb2c5674029800a 0x2d9a017c0050bd6 0x289454c8bb70796) (w 0x1d343b5864309da 0x1e543cb87990e82 0x2f400a8311005e 0xdf429280310052)) (q (w 0x149c00e82210756 0x1400d863d004a 0x6e01180010056 0x59c0b8801f0389) (w 0x76011801b0a12 0x142c2803d053d 0x16dc2cd401f8002 0x224405e82d31d32))) (q (q (w 0x6c00f801d0c7a 0xac00080310a7e 0x6340574025800a 0x4c40a940298116) (w 0x354c19f856d0476 0x2474c8a770f32 0x149421686a305a6 0xe6002802b0002)) (q (w 0x15b41ba8721058d 0x17ac563859b0f2a 0x2f403582cb1aa6 0x5c04e815f0072) (w 0x56431b80290a4e 0x18f411080250c16 0x6c316801f003a 0x9ac29280310a7e)))) (q (q (q (w 0x5e002802b0002 0x1d343b58a2505b9 0x29dc3ca87971aa6 0x62c35182d31716) (w 0x5c31a8525017a 0xac00380310a7e 0x85200dc001000a 0x10c418a822501e2)) (q (w 0x8c2e3853f0f1a 0x1d2c4bd802e803b 0x15942c784f91cc2 0x1a41428173003a) (w 0x6c292803102d6 0x26b40ce40258002 0x140c293402f89de 0x12fc03181850c5a))) (q (q (w 0x60c0b78113020e 0x159400e802f02be 0x18f4110891f02f2 0x18d4033860b004a) (w 0x4bc2928031002e 0x7601580010036 0x36445d0803503bd 0x32400889290352)) (q (w 0xc400d812f086e 0x18dc2b3891f0c7a 0x5c31a8525003a 0x4601580010046) (w 0x2dc40f980210f2d 0x289400c85a7042e 0x159c095874b0ece 0x44c292801d0c6e)))))))) (q (q (q (q (q (q (q (w 0xac00280070036 0x1a3a00cc0230002 0x25ec36882050096 0x18c0e980191332) (w 0x182c21681a900d2 0x441be80310a7e 0x18dc2b3891f0c7a 0x5c31a8525003a)) (q (w 0xac0008005000e 0x344988f828033 0x68c2778a2f0e7a 0x128c25082e1051e) (w 0x159c48f85e90bd6 0x18d4292801d0c6e 0x44305842d002e 0x1400380310a7e))) (q (q (w 0x14c2010c02b0002 0xcc3ac8173127e 0x1a401087950f2e 0x159c48f863d0b8e) (w 0x18d4292801d0c6e 0x8c00b801b025e 0x11aa010c02b0002 0x8400c862d03d2)) (q (w 0x4430581710a4e 0x18dc2b3891f0c7a 0x5c31a8525003a 0x6c09780310a7e) (w 0x4003802b000a 0x4a424140118046 0x66002849d084e 0xed42b38cfb00e5)))) (q (q (q (w 0x1c1c51281530032 0x1d640fb86af0d5a 0xccc001874d0ed6 0xd2c3ca87970f1e) (w 0x276c2f482390686 0x442c2849d0cee 0xc429f801b054e 0xac00b86350a4a)) (q (w 0xe0038001000a 0x270c316401189ea 0x182c0d88d34802f 0x1a8c3ca86c91436) (w 0x26c31a81e10a4e 0x14000800309ce 0x18d428d82568037 0x4c2c484e7019a))) (q (q (w 0x1b2400b80030002 0x109c24e85e90f2a 0x14fc05e801b0b0a 0x3c00280010026) (w 0x3e01180030026 0x3794023836f1465 0x1624703816701a6 0x20c23b40178006)) (q (w 0x18d400b852700f2 0x190c54c8d2b07de 0x3a643cb87990ed6 0x18f429686a305a6) (w 0x4405e8013001e 0x5e00280010056 0x18d470281491bb1 0x1a8c3cc86431a56))))) (q (q (q (q (w 0x2f400b84090a16 0x1624007863d09ce 0x1400080030026 0x4a00bc0230056) (w 0x3c200dc00315aa 0x5542a28f65044a 0xc542c4853f09ce 0xbfc00b859b0596)) (q (w 0x4c007863d0036 0xac00180010046 0xdbc204401d800a 0x398400e8ca1031e) (w 0x139c00980170036 0x3e0018023001e 0x5e00780010c6d 0x60a00dca7f0005))) (q (q (w 0xdbc4f88511029e 0x13a415b811d0392 0xb84097801502ca 0x17ac05e84a30596) (w 0x15a42b286a30bd2 0x5c00980030ad6 0x3c00380050076 0x9ba00ec02b0002)) (q (w 0x2a6415e8bb70796 0x18f409886dd0442 0xb40da81cb0a4e 0x10b42b58569017a) (w 0x190c3cb876b0c16 0x13bc0af84ed0f32 0x6c00e87950e82 0x5c0158005000e)))) (q (q (q (w 0x4c00180010076 0x3d042688a288043 0xeb400580d9057a 0x13b4216856b0ad2) (w 0x5c00380050076 0x44c021400b8056 0xd7c293402583f2 0x9c07a82e3004a)) (q (w 0x14000802b000e 0x18f428d8672804b 0x8e4012800b02c2 0xa9c00a86350b6e) (w 0x13bc117815f0042 0x1d0433287590c86 0x743ca87970f32 0x159400d860b085a))) (q (q (w 0x4c00080030ad2 0xac01d8017001e 0x7605280028017 0x13b419f800d092d) (w 0x1c01d860b0c5a 0xd6c00640218002 0x1cf438e864508da 0xadc268809f0042)) (q (w 0x5412a828f0c6a 0x2f425184a105c2 0x15a435185e90bd6 0x182c216862d0ad6) (w 0xec003800b003a 0x1400780130002 0x54a010c02b002e 0xb411d81b5058e)))))) (q (q (q (q (q (w 0x10b42b58569017a 0x5c000803b0c16 0x113c23340258056 0x5431a800d0ce2) (w 0x13b40af833f004a 0x1d04390866509de 0x182c21680210f2a 0x15a4005862d003a)) (q (w 0x1c000803b0ad6 0xac00b800f0026 0xc14d818a8017 0x18f200ec0130002) (w 0x1c34143840f1532 0x7400a86350502 0x1dac3c784270ad2 0x28344f6862d0f2e))) (q (q (w 0x1e543a0867713b6 0x2c2c2849d0bd2 0x4c00180010056 0x1400b800f000e) (w 0x58431e401d8076 0x62c11d81cb01fe 0x1c01d8001017a 0x62010c0130006)) (q (w 0x19c415d844f066e 0x5431a82810472 0x19dc00e860b0042 0x1c84213856b0ad2) (w 0x27b4316878f0d5e 0x1e543a084ef141a 0x12744ed83430bd2 0x1c008800b0b0a)))) (q (q (q (w 0x3c00980010076 0x2e00b802b000a 0x4b414d818b01b9 0x33c4207805f0e16) (w 0xdf423080bd070e 0xf2c3cc878f084e 0x7d44ed83430fea 0x16a40ec87590a62)) (q (w 0x13bc00587970ed6 0x12742f487950e82 0x1c000801b0b0a 0xac00b80130006) (w 0x197a008c0050076 0xccc04c80db00de 0x1aa4006803f0526 0x540de86350d5a))) (q (q (w 0x76400883af054e 0x16a4298852f03ea 0x1d043b5875909de 0x1e543cb83cb0686) (w 0x12742f487f513b6 0x2c00d8585084e 0x4c00080070076 0x140158017001e)) (q (w 0x44052801e8023 0xb2008c03b0006 0x2f474c863d0396 0x44305842d0016) (w 0x1400080130006 0x13b200cc03b0056 0x1d043aa82e101b2 0x8843b48767158e))))) (q (q (q (q (w 0x8e4153800b148a 0x128425180150c6a 0x140158017000e 0x4c00780010076) (w 0xe440c080368037 0x15414a81af0596 0x14341ab83c3036e 0x61c03489e502ba)) (q (w 0x7ac00d863d0a36 0x2c095849909d2 0x3c0008019025e 0x76001803b0046) (w 0x4440a2868d089d 0x13bc5228cfb08e2 0x1e3c3a0876b0d5e 0x742f487950f2e))) (q (q (w 0x10f41be860b0016 0xac003803b0022 0x760008005002e 0x1284010ca450345) (w 0x28bc0eb87690946 0x7402b86651ab6 0x44305842d0016 0xec00280170056)) (q (w 0xa04354401d8002 0xa9c00a81d50c6a 0x1d642d485310032 0x276c3cb878f0ed6) (w 0x742c2849d0bd2 0x44305842d0016 0x3c0098001000e 0xec00280170056)))) (q (q (q (w 0x4c417f81ba8033 0x5f40dc87590d9e 0x1e5c3c78799067e 0x24293863d052a) (w 0xa474c82d30d46 0x44316860b0016 0x3c05e8019003e 0xc00b80010076)) (q (w 0xb4009802b000a 0xec008860b085a 0x11ec52440038002 0x10b43a9871d0a5e) (w 0x1da004c0170076 0x149c004873d0f1e 0x2c00d863d02e2 0x6400f80110c16))) (q (q (w 0xc00a8635025e 0x400284a10946 0x26009800f0076 0x28bc0eb87690041) (w 0x128400480570cca 0x182c216800b0946 0x1400b802b0022 0x113a004c0010076)) (q (w 0x1dac232800d08e2 0x1e5c1bf833f0e42 0x1fd44ed83250f2a 0x5431a80090bd2) (w 0x10b400c862d0006 0xec00580110c16 0x1400380170056 0x9800f0002))))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4023,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1130 7),(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z459,Z4117,Z459,Z459⟩,(R Z1370 u123 123),(R Z2299 u61 61),Z3467⟩,⟨(R u6 Z650 6),(R u32 Z1535 32),Z2626,Z3661⟩,⟨(R Z924 u17 17),Z1803,Z2838,Z3860⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4044,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u32 Z1181 32),Z2060,(R u112 Z3302 112)⟩,⟨⟨Z496,Z4137,Z496,Z496⟩,(R Z1423 u96 96),Z2337,Z3512⟩,⟨(R u7 Z691 7),(R u32 Z1589 32),Z2692,Z3719⟩,⟨(R (R Z976 u28 28) u52 52),(R Z1847 u108 108),Z2858,Z3900⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4063,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1249 121),Z2124,Z3337⟩,⟨⟨Z556,(R Z4166 u63 63),Z556,Z556⟩,Z1468,(R u112 Z2367 112),Z3569⟩,⟨(R u32 Z742 32),(R u50 Z1699 50),Z2742,Z3778⟩,⟨Z1032,(R (R Z1901 u69 69) u97 97),Z2910,Z3947⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4085,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1317 u122 122),Z2170,Z3390⟩,⟨Z596,(R u32 Z1496 32),(R u112 (R Z2485 u111 111) 112),Z3615⟩,⟨(R u50 Z858 50),Z1752,(R Z2804 u114 114),Z3824⟩,⟨(R u70 Z1089 70),(R u70 Z1950 70),(R (R (R Z3101 u108 108) u122 122) u123 123),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4029,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1146 71),Z2014,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z4121,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1374 u123 123),Z2309,Z3488⟩,⟨(R u70 Z661 70),(R u32 Z1540 32),(R Z2641 u123 123),Z3689⟩,⟨Z929,(R (R Z1824 u44 44) u52 52),Z2843,Z3864⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4048,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1210 u96 96),(R u57 Z2072 57),Z3317⟩,⟨⟨Z519,Z4154,Z519,Z519⟩,Z1433,(R Z2351 u48 48),Z3521⟩,⟨(R u7 Z701 7),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2696 u114 114),Z3733⟩,⟨Z991,(R Z1851 u108 108),(R (R (R Z2881 u52 52) u54 54) u64 64),Z3909⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4068,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 (R u81 Z1260 81) 121),(R (R Z2141 u44 44) u58 58),Z3353⟩,⟨Z565,(R Z1480 u125 125),Z2372,Z3575⟩,⟨(R u112 Z772 112),(R u50 Z1707 50),(R Z2751 u125 125),Z3784⟩,⟨(R u81 Z1041 81),(R u6 Z1914 6),(R u121 Z2943 121),Z3957⟩⟩,⟨⟨⟨Z424,(R Z4089 u63 63),Z424,Z424⟩,(R Z1321 u122 122),(R (R Z2194 u44 44) u59 59),Z3410⟩,⟨Z610,Z1506,(R u121 (R u81 Z2529 81) 121),Z3625⟩,⟨(R u81 Z872 81),Z1768,Z2809,Z3828⟩,⟨(R u70 Z1097 70),(R u7 Z1962 7),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4033,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R Z2035 u48 48),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,Z1409,(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨(R u70 Z670 70),Z1573,(R Z2646 u123 123),Z3707⟩,⟨(R u81 Z937 81),Z1829,Z2847,Z3874⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4053,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1220 57),(R u57 Z2080 57),Z3321⟩,⟨⟨Z527,Z4158,Z527,Z527⟩,(R Z1451 u61 61),(R u112 Z2358 112),Z3539⟩,⟨Z709,(R u1 Z1644 1),(R (R (R Z2722 u49 49) u54 54) u61 61),Z3749⟩,⟨Z1001,Z1869,Z2886,Z3919⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4074,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1291 u28 28) u58 58),Z2152,Z3376⟩,⟨(R Z577 u108 108),(R u32 Z1484 32),Z2395,Z3591⟩,⟨(R u81 (R u65 Z824 65) 81),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2783,Z3792⟩,⟨(R Z1054 u69 69),(R u70 Z1935 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3969⟩⟩,⟨⟨⟨Z431,Z4107,Z431,Z431⟩,(R Z1343 u28 28),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3427⟩,⟨(R (R Z628 u69 69) u73 73),Z1516,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3642⟩,⟨(R (R Z897 u66 66) u114 114),Z1780,Z2818,Z3835⟩,⟨(R u70 Z1103 70),(R u7 Z1971 7),(R (R (R Z3183 u54 54) u58 58) u61 61),Z4012⟩⟩⟩,⟨⟨⟨⟨Z164,Z4038,Z164,Z164⟩,(R u32 Z1168 32),(R u112 Z2045 112),Z3295⟩,⟨⟨Z486,(R Z4131 u63 63),Z486,Z486⟩,Z1416,Z2329,Z3505⟩,⟨(R u70 Z677 70),Z1579,Z2682,Z3713⟩,⟨Z951,Z1837,Z2854,Z3879⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4059,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1232 57),(R u121 Z2096 121),Z3328⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4162,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1456,Z2362,Z3563⟩,⟨(R u71 Z723 71),(R Z1661 u49 49),Z2729,Z3757⟩,⟨Z1013,Z1881,Z2897,Z3933⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4079,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1301,(R (R Z2166 u108 108) u122 122),Z3384⟩,⟨Z583,Z1490,(R u112 Z2481 112),Z3606⟩,⟨(R u81 (R u65 Z834 65) 81),Z1746,Z2794,Z3806⟩,⟨(R u6 Z1069 6),(R u70 Z1944 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3977 u63 63)⟩⟩,⟨⟨⟨Z440,Z4111,Z440,Z440⟩,(R (R Z1347 u28 28) u59 59),Z2276,Z3437⟩,⟨(R u6 Z638 6),(R Z1528 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3653⟩,⟨Z907,(R (R Z1796 u67 67) u97 97),Z2834,Z3841⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z3200,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4026,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z1132,(R u71 Z2003 71),(R Z3210 u122 122)⟩,⟨⟨Z460,Z4118,Z460,Z460⟩,(R Z1371 u123 123),(R Z2301 u61 61),Z3469⟩,⟨(R u6 Z651 6),(R u32 Z1536 32),Z2627,Z3665⟩,⟨(R u81 Z925 81),Z1812,Z2839,Z3861⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4045,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1186,Z2064,(R u112 Z3304 112)⟩,⟨⟨Z506,Z4138,Z506,Z506⟩,(R Z1424 u96 96),Z2339,Z3514⟩,⟨(R u7 Z694 7),(R u32 Z1595 32),Z2693,Z3721⟩,⟨(R (R Z977 u28 28) u52 52),Z1848,Z2859,Z3903⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4065,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 (R u81 Z1251 81) 121),Z2135,Z3339⟩,⟨⟨Z559,(R Z4167 u63 63),Z559,Z559⟩,(R Z1476 u125 125),(R u112 Z2368 112),Z3570⟩,⟨(R u32 Z745 32),(R u50 Z1701 50),(R Z2747 u125 125),Z3780⟩,⟨(R u81 Z1035 81),(R (R Z1904 u69 69) u97 97),(R u57 Z2928 57),Z3949⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4086,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1318 u122 122),Z2181,Z3401⟩,⟨Z599,(R u32 Z1497 32),(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3616⟩,⟨(R u50 Z860 50),Z1754,(R Z2805 u114 114),Z3825⟩,⟨(R u70 Z1091 70),(R u70 Z1951 70),(R (R (R Z3102 u108 108) u122 122) u123 123),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4030,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),Z2017,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4122 u63 63),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1403,Z2311,Z3489⟩,⟨(R u70 Z664 70),(R Z1560 u63 63),(R Z2642 u123 123),Z3690⟩,⟨Z931,(R (R Z1825 u44 44) u52 52),Z2844,Z3866⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4049,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1213 u96 96),(R u57 Z2074 57),Z3318⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z4155,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1439,(R Z2353 u48 48),Z3522⟩,⟨(R u7 Z703 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2699 u114 114),Z3735⟩,⟨Z992,Z1852,(R (R Z2883 u54 54) u64 64),Z3911⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4071,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1269,(R Z2142 u58 58),Z3372⟩,⟨Z570,Z1481,Z2374,Z3577⟩,⟨(R u112 Z778 112),(R u50 Z1710 50),(R Z2752 u125 125),Z3786⟩,⟨(R u81 Z1043 81),(R u6 Z1918 6),(R u121 Z2944 121),Z3959⟩⟩,⟨⟨⟨Z425,Z4102,Z425,Z425⟩,Z1322,(R (R Z2195 u44 44) u59 59),Z3413⟩,⟨Z616,Z1512,(R u121 (R u81 Z2532 81) 121),Z3632⟩,⟨(R u81 Z873 81),Z1769,Z2810,Z3829⟩,⟨(R u70 Z1099 70),(R u7 Z1965 7),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4034,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u112 Z2039 112),Z3291⟩,⟨⟨Z480,Z4128,Z480,Z480⟩,Z1410,(R (R Z2326 u111 111) u125 125),Z3498⟩,⟨(R u70 Z673 70),Z1575,Z2678,Z3708⟩,⟨(R u81 Z939 81),Z1831,Z2849,Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4054,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1223 57),(R u57 Z2081 57),Z3323⟩,⟨⟨Z528,Z4159,Z528,Z528⟩,(R Z1452 u61 61),(R u112 Z2359 112),Z3547⟩,⟨(R u71 Z714 71),(R u1 Z1647 1),(R (R Z2723 u49 49) u54 54),Z3750⟩,⟨Z1002,(R Z1874 u5 5),Z2890,Z3921⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4075,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R Z1292 u28 28) u58 58),Z2161,Z3378⟩,⟨(R Z578 u108 108),(R u32 Z1485 32),(R (R Z2406 u48 48) u63 63),Z3593⟩,⟨(R u81 (R u65 Z828 65) 81),(R (R (R Z1743 u66 66) u97 97) u114 114),Z2787,Z3801⟩,⟨Z1057,(R u70 Z1938 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3971⟩⟩,⟨⟨⟨Z433,Z4108,Z433,Z433⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2220 u108 108) u123 123),Z3433⟩,⟨(R (R Z631 u69 69) u73 73),Z1517,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3645⟩,⟨Z898,Z1789,Z2819,Z3837⟩,⟨Z1105,(R u7 Z1974 7),(R (R (R Z3184 u54 54) u58 58) u64 64),(R Z4013 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4039,Z187,Z187⟩,(R u32 Z1172 32),(R u112 Z2048 112),(R u112 Z3296 112)⟩,⟨⟨Z487,Z4134,Z487,Z487⟩,Z1417,Z2334,Z3506⟩,⟨(R u70 Z679 70),(R Z1581 u96 96),Z2683,Z3715⟩,⟨Z952,Z1841,Z2855,Z3881⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4060,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1235 57),(R u121 Z2102 121),Z3331⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4163,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1457,Z2363,Z3564⟩,⟨(R u71 Z726 71),Z1693,Z2730,Z3763⟩,⟨Z1019,Z1886,Z2903,Z3935⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4080,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1306,(R (R Z2167 u108 108) u122 122),Z3385⟩,⟨Z584,(R u32 Z1492 32),(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3611⟩,⟨(R u81 (R u65 Z837 65) 81),Z1748,(R Z2800 u114 114),Z3818⟩,⟨(R u6 Z1074 6),(R u70 Z1946 70),Z3096,Z3985⟩⟩,⟨⟨⟨Z442,(R Z4112 u63 63),Z442,Z442⟩,Z1354,Z2278,Z3439⟩,⟨(R u6 Z644 6),(R Z1531 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3654⟩,⟨Z916,(R (R Z1798 u67 67) u97 97),Z2835,Z3854⟩,⟨(R u7 Z1122 7),(R u71 Z1991 71),(R (R Z3205 u122 122) u125 125),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4027,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1139 71),(R Z2005 u111 111),Z3246⟩,⟨⟨Z463,Z4119,Z463,Z463⟩,(R Z1372 u123 123),(R Z2302 u61 61),Z3470⟩,⟨(R u6 Z653 6),(R u32 Z1537 32),Z2630,Z3668⟩,⟨(R u81 Z926 81),(R (R Z1820 u44 44) u52 52),Z2840,Z3862⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4046,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R u57 Z2067 57),(R u112 Z3307 112)⟩,⟨⟨Z507,(R Z4139 u63 63),Z507,Z507⟩,(R Z1426 u96 96),Z2346,Z3515⟩,⟨(R u7 Z695 7),(R u32 Z1601 32),(R Z2694 u114 114),Z3722⟩,⟨Z986,(R Z1849 u108 108),Z2869,Z3905⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4066,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1255 121),(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨Z561,(R Z1477 u125 125),(R u112 Z2369 112),Z3572⟩,⟨(R u32 Z751 32),Z1704,(R Z2748 u125 125),Z3782⟩,⟨(R u81 Z1037 81),Z1905,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3951⟩⟩,⟨⟨⟨Z391,Z4087,Z391,Z391⟩,(R Z1319 u122 122),(R (R Z2191 u44 44) u59 59),Z3403⟩,⟨(R Z601 u5 5),Z1499,(R u112 (R Z2487 u108 108) 112),Z3619⟩,⟨(R u50 Z863 50),Z1760,Z2806,Z3826⟩,⟨(R u70 Z1093 70),Z1952,(R (R Z3103 u108 108) u123 123),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4031 u63 63),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),Z2023,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4123,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1404,Z2320,Z3491⟩,⟨(R u70 Z667 70),Z1571,(R Z2644 u123 123),Z3691⟩,⟨Z933,Z1826,Z2845,Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4051,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1214 u96 96),(R u57 Z2076 57),Z3319⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z4156,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1449,(R u112 Z2356 112),Z3524⟩,⟨(R u7 Z704 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2700,Z3739⟩,⟨Z998,Z1860,(R (R Z2884 u52 52) u64 64),Z3915⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4072,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1274,(R (R Z2143 u44 44) u58 58),Z3373⟩,⟨(R Z575 u108 108),(R u32 Z1482 32),Z2380,Z3579⟩,⟨(R Z786 u96 96),Z1715,Z2781,Z3787⟩,⟨Z1045,(R u6 Z1920 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z3961⟩⟩,⟨⟨⟨Z427,Z4103,Z427,Z427⟩,Z1333,(R Z2196 u59 59),Z3415⟩,⟨Z622,Z1513,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3635⟩,⟨(R u81 Z876 81),Z1777,Z2812,Z3830⟩,⟨(R u70 Z1100 70),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨Z141,Z4036,Z141,Z141⟩,Z1158,(R u112 Z2042 112),Z3292⟩,⟨⟨Z481,Z4129,Z481,Z481⟩,Z1411,(R Z2327 u125 125),Z3500⟩,⟨(R u70 Z674 70),Z1576,Z2679,Z3710⟩,⟨Z942,Z1832,Z2850,Z3876⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4057,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z3325⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R Z1453 u61 61),Z2360,Z3548⟩,⟨(R u71 Z717 71),(R u1 Z1649 1),(R (R (R Z2725 u49 49) u54 54) u61 61),Z3754⟩,⟨Z1003,(R Z1875 u5 5),Z2891,Z3929⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4076 u63 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R Z1293 u28 28) u58 58),(R (R Z2164 u108 108) u122 122),Z3380⟩,⟨(R Z579 u108 108),Z1487,(R (R Z2407 u48 48) u63 63),Z3596⟩,⟨(R u81 (R u65 Z830 65) 81),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2788,Z3803⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3973⟩⟩,⟨⟨⟨Z434,Z4109,Z434,Z434⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3434⟩,⟨Z633,Z1525,Z2594,Z3649⟩,⟨Z903,(R (R Z1794 u67 67) u97 97),(R Z2831 u63 63),Z3839⟩,⟨(R u7 Z1113 7),(R u7 Z1977 7),Z3198,(R Z4014 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4042,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u32 Z1174 32),(R u112 Z2051 112),(R u112 Z3298 112)⟩,⟨⟨Z490,Z4135,Z490,Z490⟩,Z1421,Z2335,Z3509⟩,⟨Z686,(R Z1584 u96 96),Z2690,Z3716⟩,⟨(R (R Z973 u28 28) u52 52),Z1844,Z2856,Z3895⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4061,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1237 u17 17),Z2117,Z3333⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z4164 u63 63),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1460,Z2365,Z3566⟩,⟨(R u71 Z729 71),Z1695,Z2736,Z3775⟩,⟨(R (R Z1025 u5 5) u17 17),Z1892,Z2906,(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4081,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1307,(R Z2168 u122 122),Z3386⟩,⟨Z586,(R u32 Z1493 32),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3613⟩,⟨(R u81 Z840 81),Z1749,(R Z2801 u114 114),Z3820⟩,⟨(R Z1079 u54 54),(R u70 Z1947 70),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3987⟩⟩,⟨⟨⟨Z443,Z4113,Z443,Z443⟩,Z1360,Z2281,Z3446⟩,⟨(R u6 Z647 6),(R Z1533 u96 96),(R (R Z2619 u52 52) u59 59),Z3656⟩,⟨(R Z919 u17 17),Z1799,Z2836,Z3858⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),(R (R Z3206 u122 122) u125 125),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4028,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1144 71),Z2011,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z466,Z4120,Z466,Z466⟩,(R Z1373 u123 123),Z2307,Z3472⟩,⟨Z656,(R u32 Z1539 32),Z2639,Z3670⟩,⟨(R u81 Z928 81),(R (R Z1823 u44 44) u52 52),Z2841,Z3863⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z4047 u63 63),(R u6 Z262 6),(R u6 Z262 6)⟩,Z1202,(R u57 Z2070 57),(R Z3312 u96 96)⟩,⟨⟨Z510,Z4153,Z510,Z510⟩,Z1428,Z2348,Z3517⟩,⟨(R u7 Z697 7),(R u32 (R Z1608 u28 28) 32),(R Z2695 u114 114),Z3724⟩,⟨Z990,(R Z1850 u108 108),(R (R (R Z2880 u52 52) u54 54) u64 64),Z3907⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4067,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u121 (R u81 Z1257 81) 121),(R (R Z2140 u44 44) u58 58),Z3352⟩,⟨Z564,(R Z1479 u125 125),(R u112 Z2371 112),Z3574⟩,⟨(R Z761 u48 48),(R u50 Z1705 50),(R Z2750 u125 125),Z3783⟩,⟨Z1039,(R u6 Z1912 6),(R u121 Z2942 121),Z3955⟩⟩,⟨⟨⟨Z421,Z4088,Z421,Z421⟩,(R Z1320 u122 122),(R (R Z2193 u44 44) u59 59),Z3405⟩,⟨(R Z602 u5 5),Z1500,(R u121 Z2525 121),Z3620⟩,⟨(R Z866 u17 17),Z1763,Z2807,Z3827⟩,⟨(R u70 Z1095 70),Z1958,Z3158,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4032,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R Z2033 u48 48),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z474,Z4126,Z474,Z474⟩,Z1405,(R (R Z2323 u111 111) u125 125),Z3495⟩,⟨(R u70 Z668 70),Z1572,(R Z2645 u123 123),Z3696⟩,⟨(R u81 Z935 81),Z1828,Z2846,Z3873⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4052,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1216,(R u57 Z2078 57),Z3320⟩,⟨⟨(R (R Z526 u67 67) u73 73),(R Z4157 u63 63),(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1450 u61 61),(R u112 Z2357 112),Z3531⟩,⟨(R u7 Z706 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R Z2721 u49 49) u54 54) u61 61),Z3746⟩,⟨Z1000,Z1866,(R (R (R Z2885 u52 52) u54 54) u64 64),Z3917⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4073,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1277,Z2150,Z3375⟩,⟨(R Z576 u108 108),(R u32 Z1483 32),Z2393,Z3589⟩,⟨(R u81 (R u65 Z821 65) 81),Z1730,Z2782,Z3789⟩,⟨(R u81 Z1048 81),(R u6 Z1923 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3967⟩⟩,⟨⟨⟨Z428,Z4104,Z428,Z428⟩,Z1336,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3417⟩,⟨(R (R Z627 u69 69) u73 73),Z1514,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3639⟩,⟨Z882,Z1778,Z2813,Z3833⟩,⟨(R u70 Z1102 70),(R u7 Z1968 7),(R (R (R Z3182 u54 54) u61 61) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨Z161,Z4037,Z161,Z161⟩,Z1163,Z2043,(R u112 Z3293 112)⟩,⟨⟨Z484,Z4130,Z484,Z484⟩,Z1415,(R (R Z2328 u111 111) u125 125),Z3501⟩,⟨(R u70 Z676 70),Z1578,Z2681,Z3712⟩,⟨(R Z949 u67 67),Z1835,Z2853,Z3877⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4058,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u57 Z1229 57),(R u121 Z2093 121),Z3327⟩,⟨⟨(R (R Z550 u28 28) u44 44),(R Z4161 u63 63),(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1454 u61 61),Z2361,Z3553⟩,⟨(R u71 Z720 71),(R u1 Z1653 1),(R (R Z2726 u49 49) u61 61),Z3756⟩,⟨Z1004,Z1880,Z2896,Z3931⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4078,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1295 u28 28) u58 58),(R Z2165 u108 108),Z3382⟩,⟨Z580,Z1488,(R u112 Z2477 112),Z3602⟩,⟨(R u81 (R u65 Z832 65) 81),(R (R Z1745 u66 66) u114 114),Z2793,Z3805⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z437,Z4110,Z437,Z437⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2222 u111 111) u123 123),Z3436⟩,⟨(R u6 Z635 6),Z1526,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3651⟩,⟨Z905,(R (R Z1795 u67 67) u97 97),(R Z2832 u63 63),Z3840⟩,⟨(R u7 Z1116 7),(R u7 Z1978 7),Z3199,Z4015⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4043,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u32 Z1178 32),(R u112 Z2054 112),Z3301⟩,⟨⟨Z493,Z4136,Z493,Z493⟩,(R Z1422 u96 96),Z2336,Z3510⟩,⟨(R u7 Z688 7),(R Z1585 u96 96),Z2691,Z3718⟩,⟨(R (R Z975 u28 28) u52 52),(R Z1846 u108 108),Z2857,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4062 u63 63),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),Z2122,Z3335⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,Z1462,(R u112 Z2366 112),Z3568⟩,⟨Z739,(R u50 Z1696 50),Z2738,Z3776⟩,⟨(R (R Z1027 u5 5) u17 17),(R (R Z1900 u69 69) u97 97),Z2909,Z3945⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4084,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1312,(R (R Z2169 u108 108) u122 122),Z3388⟩,⟨Z590,(R u32 Z1494 32),(R u112 (R (R Z2484 u108 108) u111 111) 112),Z3614⟩,⟨Z845,Z1751,(R Z2802 u114 114),Z3823⟩,⟨(R u70 Z1086 70),(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123),Z3991⟩⟩,⟨⟨⟨Z446,Z4114,Z446,Z446⟩,Z1365,(R Z2297 u61 61),Z3458⟩,⟨(R u6 Z648 6),Z1534,Z2623,Z3658⟩,⟨(R Z921 u17 17),Z1800,Z2837,Z3859⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),(R (R Z3207 u122 122) u125 125),Z4021⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
