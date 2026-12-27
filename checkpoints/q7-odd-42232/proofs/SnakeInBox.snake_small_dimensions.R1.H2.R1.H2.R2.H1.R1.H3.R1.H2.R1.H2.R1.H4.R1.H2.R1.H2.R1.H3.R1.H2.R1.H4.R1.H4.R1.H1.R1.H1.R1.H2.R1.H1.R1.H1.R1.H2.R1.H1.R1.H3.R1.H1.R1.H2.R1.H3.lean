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
private def s2471401 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 855784546461073558) (lf 52232909938767) (lf 3473789)) (node (lf 30238650327059) (lf 140200551866543) (lf 140203907735759) (lf 15436415016)) (node (lf 10805829783) (lf 1679437) (lf 140754603065534) (lf 16913318012)) (node (lf 3288703013) (lf 188022327394326) (lf 3391797) (lf 3288703013))) (node (node (lf 1286289) (lf 1531963) (lf 128108608413863) (lf 1916933)) (node (lf 101715631349911) (lf 175925887369248) (lf 202317723713616) (lf 102266795671606)) (node (lf 1400999) (lf 5436465223) (lf 3227907) (lf 1400999)) (node (lf 3154468903) (lf 16711885013) (lf 3522881) (lf 3154468903))) (node (node (lf 663569) (lf 4094124061) (lf 136904835670185) (lf 12215001142)) (node (lf 102265185861787) (lf 127008023060679) (lf 2039929) (lf 131953878499386)) (node (lf 11745435815) (lf 12396576851988690042896) (lf 3326221) (lf 11745435815)) (node (lf 7583703081) (lf 120410684874907) (lf 3359067) (lf 7583703081))) (node (node (lf 46732801187861) (lf 139100906021037) (lf 139104396091597) (lf 16912621692)) (node (lf 12684894365) (lf 128107668906181) (lf 2072701) (lf 17047388244)) (node (lf 8560081976655523119240) (lf 186923151433748) (lf 3178785) (lf 8560081976655523119240)) (node (lf 103916265447589) (lf 14832853197) (lf 3457393) (lf 103916265447589)))) (node (node (node (lf 565253) (lf 101717107875993) (lf 17248788697) (lf 139269)) (node (lf 118208171548823) (lf 860289795624386718) (lf 131407411994799) (lf 17047027752)) (node (lf 12819095703) (lf 14027432139) (lf 141304358969585) (lf 16913350780)) (node (lf 11611234469) (lf 118761685827734) (lf 3522869) (lf 11611234469))) (node (node (lf 1679533) (lf 1414163272302936090) (lf 127558852591782) (lf 2080773)) (node (lf 7969714099905612644488) (lf 5704851525) (lf 141303419363565) (lf 15436529718)) (node (lf 3020234789) (lf 7449731143) (lf 3416479) (lf 3020234789)) (node (lf 11879702699) (lf 136903762026649) (lf 3424585) (lf 11879702699))) (node (node (lf 1712273) (lf 68723570860077) (lf 131407546245323) (lf 14228267092)) (node (lf 1946378261) (lf 126458200178887) (lf 3080313) (lf 15436677192)) (node (lf 127005875314855) (lf 16174948559) (lf 3260687) (lf 127005875314855)) (node (lf 12282405043) (lf 120410617757850) (lf 3162463) (lf 12282405043))) (node (node (lf 117108525703317) (lf 851282596235411612) (lf 1080994218401956012) (lf 102264782405656)) (node (lf 14832607389) (lf 8560262138234951729288) (lf 208915598639164) (lf 136353804124246)) (node (lf 1400875) (lf 121510330785941) (lf 3211559) (lf 1400875)) (node (lf 846777897163571348) (lf 139103053766869) (lf 3408249) (lf 846777897163571348)))) (node (node (node (lf 581639) (lf 136901614280873) (lf 140752254075040) (lf 12080021509)) (node (lf 117658348617879) (lf 1144019320927797406) (lf 140203773452463) (lf 117659824472116)) (node (lf 2214830105) (lf 14027432133) (lf 17249050873) (lf 17047617648)) (node (lf 12685025453) (lf 136903762043093) (lf 3359035) (lf 12685025453))) (node (node (lf 1433759) (lf 105015911211163) (lf 132506789404873) (lf 14362001415)) (node (lf 1269787) (lf 13691846853) (lf 132507057856721) (lf 138550679928886)) (node (lf 12148088997) (lf 16040730831) (lf 3547567) (lf 12148088997)) (node (lf 16040452267) (lf 136903761928345) (lf 3178833) (lf 16040452267))) (node (node (lf 1234000593027235859) (lf 8389107757) (lf 1071986469458493610) (lf 1884305)) (node (lf 4093878293) (lf 1477220814650114056) (lf 141303956185273) (lf 17047289928)) (node (lf 127005875364007) (lf 8855378520966094717072) (lf 3178773) (lf 127005875364007)) (node (lf 1499315) (lf 51133398294557) (lf 3424613) (lf 1499315))) (node (node (lf 116558702772373) (lf 4228341815) (lf 201218077605934) (lf 136349643374616)) (node (lf 4228128799) (lf 181424653697099) (lf 140754468831420) (lf 15705260122)) (node (lf 129205167038635) (lf 990910679573217428) (lf 3408169) (lf 129205167038635)) (node (lf 170428463505446) (lf 14832804045) (lf 3506553) (lf 170428463505446)))) (node (node (node (lf 92369178460297) (lf 1116994424628740264) (lf 565285) (lf 14227767301)) (node (lf 18143619768329) (lf 175926021685296) (lf 9372026984762365821102) (lf 131953475846196)) (node (lf 10805813401) (lf 15906480325) (lf 3162371) (lf 10805813401)) (node (lf 15906349229) (lf 14564384921) (lf 3277117) (lf 15906349229))) (node (node (lf 1187857) (lf 855786745484361882) (lf 128108608430249) (lf 16912449543)) (node (lf 10404224882845128286226) (lf 1630279) (lf 9445818464106941382832) (lf 117660227125306)) (node (lf 1368103) (lf 1071971074416656582) (lf 3178765) (lf 1368103)) (node (lf 3288719401) (lf 1558297154291458074) (lf 3424597) (lf 3288719401))) (node (node (lf 46732801122323) (lf 95509714816837451367415836) (lf 132507057873101) (lf 16107315312)) (node (lf 10537361557) (lf 110514274869385) (lf 140754200363192) (lf 15705210964)) (node (lf 1333091880732508168) (lf 119861130461395) (lf 3490073) (lf 1333091880732508168)) (node (lf 169328817643556) (lf 68725718556701) (lf 3285391) (lf 169328817643556))) (node (node (lf 47830433718291) (lf 4228309023) (lf 132507192090799) (lf 102265856147496)) (node (lf 4228112407) (lf 119860593524939) (lf 141304358887615) (lf 17047437402)) (node (lf 15772115115) (lf 1761367) (lf 3162411) (lf 15772115115)) (node (lf 105015777091735) (lf 16980353181) (lf 3375485) (lf 105015777091735))))) (node (node (node (node (lf 73733) (lf 101717107974313) (lf 52232909938719) (lf 3539325)) (node (lf 47832446984211) (lf 140200551866527) (lf 140203907735727) (lf 15704850472)) (node (lf 12819112095) (lf 5436448837) (lf 17114710206) (lf 2080998)) (node (lf 4094042157) (lf 119311441748167) (lf 3424565) (lf 4094042157))) (node (node (lf 1679505) (lf 11584834534455803985946) (lf 131407143297191) (lf 16107044869)) (node (lf 88520954912905) (lf 1613893) (lf 202317723713584) (lf 116560447045686)) (node (lf 1466535) (lf 6376005711) (lf 3260675) (lf 1466535)) (node (lf 4228243495) (lf 14564368537) (lf 3547567) (lf 4228243495))) (node (node (lf 1187977) (lf 8389107771) (lf 1117024664621465800) (lf 12482723857)) (node (lf 119857371906203) (lf 127008023109831) (lf 3080313) (lf 136351925076026)) (node (lf 12282306727) (lf 14027448525) (lf 3162383) (lf 12282306727)) (node (lf 132503030833321) (lf 120960977617098) (lf 3391835) (lf 132503030833321))) (node (node (lf 83417800140907063963435012) (lf 139100906021021) (lf 139104396091565) (lf 2080785)) (node (lf 14832378013) (lf 128107668971721) (lf 25502392412) (lf 15436791894)) (node (lf 8560118005452542083208) (lf 186922681532436) (lf 3211553) (lf 8560118005452542083208)) (node (lf 103916265447573) (lf 16980353243) (lf 3482023) (lf 103916265447573)))) (node (node (node (lf 73735) (lf 136901614297257) (lf 14832836769) (lf 1187845)) (node (lf 118209782161559) (lf 1144019321196298414) (lf 140203773485263) (lf 100067638165556)) (node (lf 855771900802187414) (lf 13758980293) (lf 17249067257) (lf 2081002)) (node (lf 12684992683) (lf 118211594469526) (lf 3359031) (lf 12684992683))) (node (node (lf 112161730035856) (lf 1414164371814563866) (lf 1071984270166769830) (lf 1187847)) (node (lf 7969822186296669536392) (lf 5704884293) (lf 132507192107217) (lf 15704965174)) (node (lf 3557105701) (lf 7449862223) (lf 3449251) (lf 3557105701)) (node (lf 12819243183) (lf 16711885001) (lf 3457353) (lf 12819243183))) (node (node (lf 1543675923) (lf 4094074925) (lf 131407546245291) (lf 14362001425)) (node (lf 2214830101) (lf 1646665) (lf 3080313) (lf 15705112648)) (node (lf 12282355879) (lf 14027432137) (lf 3293455) (lf 12282355879)) (node (lf 12550840499) (lf 1810525) (lf 3318163) (lf 12550840499))) (node (node (lf 117110136316053) (lf 1135011022429847708) (lf 1135037413930401964) (lf 116558433779736)) (node (lf 1302559) (lf 8560262142083443769480) (lf 141304224653533) (lf 138552827412566)) (node (lf 163830319906859) (lf 121510330671253) (lf 3227943) (lf 163830319906859)) (node (lf 828761849185206420) (lf 121510733455517) (lf 3424633) (lf 828761849185206420)))) (node (node (node (lf 40134926082057) (lf 136901614280857) (lf 140752254009504) (lf 12214255621)) (node (lf 117659959230615) (lf 4228358193) (lf 9372026984762366017742) (lf 119858847760436)) (node (lf 10625473221738958618640) (lf 14832771277) (lf 17249050865) (lf 138555109113976)) (node (lf 15906250925) (lf 119311441764505) (lf 3391803) (lf 15906250925))) (node (node (lf 1695903) (lf 855787295844221098) (lf 132506789404841) (lf 1884167)) (node (lf 50031738724379) (lf 14228717765) (lf 9445818464107210014928) (lf 17047142454)) (node (lf 12148121765) (lf 13893198023) (lf 3383707) (lf 12148121765)) (node (lf 12819226791) (lf 9150562459341049888920) (lf 3211601) (lf 12819226791))) (node (node (lf 1220629) (lf 8389107741) (lf 129758144315562) (lf 1916945)) (node (lf 6241361941) (lf 1477224663142154248) (lf 141303956054201) (lf 117661971955796)) (node (lf 1384489) (lf 14430150867) (lf 3195157) (lf 1384489)) (node (lf 1532083) (lf 68725718605901) (lf 3539301) (lf 1532083))) (node (node (lf 116560313417877) (lf 4228341807) (lf 132507192090855) (lf 138548666662936)) (node (lf 6375612447) (lf 120410416455883) (lf 140754468700348) (lf 131956025983066)) (node (lf 12550791339) (lf 972894631594852500) (lf 3424553) (lf 12550791339)) (node (lf 170428463505430) (lf 16980353237) (lf 3539321) (lf 170428463505430)))) (node (node (node (lf 109961364504713) (lf 1116994424628740248) (lf 23891312676) (lf 14362001413)) (node (lf 1261025489527685140) (lf 175926021685280) (lf 9372026984762097385646) (lf 136351522422836)) (node (lf 725166411895472272) (lf 15906611405) (lf 3187075) (lf 725166411895472272)) (node (lf 1433647) (lf 136903762043081) (lf 3350935) (lf 1433647))) (node (node (lf 139273) (lf 1548349) (lf 136905372803273) (lf 2080775)) (node (lf 10404368998033204142098) (lf 47834058006599) (lf 9445818463007429755056) (lf 119859250413626)) (node (lf 30239724216359) (lf 1712209) (lf 3195149) (lf 30239724216359)) (node (lf 7583703087) (lf 1558296054712582170) (lf 3490133) (lf 7583703087))) (node (node (lf 29139004497941) (lf 103916399665325) (lf 132507057873069) (lf 16643981329)) (node (lf 12684861595) (lf 128107132035271) (lf 140754200232120) (lf 131955623329876)) (node (lf 1333091880732491784) (lf 1744981) (lf 3522841) (lf 1333091880732491784)) (node (lf 169328817643540) (lf 12839352759550854397980) (lf 3342703) (lf 169328817643540))) (node (node (lf 30238650343447) (lf 105015911309487) (lf 140203907735783) (lf 116559507521576)) (node (lf 6375596055) (lf 128656686547147) (lf 17181958382) (lf 1917158)) (node (lf 1417261) (lf 52232641372183) (lf 3260715) (lf 1417261)) (node (lf 855785096552530086) (lf 139103053717709) (lf 3391869) (lf 855785096552530086))))) (node (node (node (node (lf 172037) (lf 101717107974297) (lf 1576312102422429726) (lf 3383707)) (node (lf 47832447049751) (lf 140200551833775) (lf 140203773485287) (lf 136350717116456)) (node (lf 10671579287) (lf 6241787981) (lf 141304359002353) (lf 16108044400)) (node (lf 4094009381) (lf 118761685926086) (lf 3473717) (lf 4094009381))) (node (node (lf 1417373) (lf 1414164371881812010) (lf 130857454854342) (lf 16643981317)) (node (lf 101715631349909) (lf 46734412161093) (lf 1657386792661942320) (lf 117659958689846)) (node (lf 97867944738980) (lf 7449747535) (lf 3293443) (lf 97867944738980)) (node (lf 7449468967) (lf 136903762026697) (lf 3195205) (lf 7449468967))) (node (node (lf 1319057) (lf 33539064504349) (lf 1080992019110232232) (lf 12483436602)) (node (lf 1286173) (lf 117661570236615) (lf 3080313) (lf 138550948364346)) (node (lf 15503532199) (lf 14027448521) (lf 3211535) (lf 15503532199)) (node (lf 797232803100295312) (lf 120960977617050) (lf 3277149) (lf 797232803100295312))) (node (node (lf 83418980732527781374738436) (lf 139100905971885) (lf 1135039063399416012) (lf 2080913)) (node (lf 12684861589) (lf 128107132035209) (lf 25502392380) (lf 15705227350)) (node (lf 8560118009301034123400) (lf 1531274456545656852) (lf 3277089) (lf 8560118009301034123400)) (node (lf 103915996881045) (lf 14832853149) (lf 3252619) (lf 103915996881045)))) (node (node (node (lf 188423) (lf 136901614297241) (lf 140752254075088) (lf 10200743941)) (node (lf 118209782210711) (lf 1144019321196298398) (lf 140203773485231) (lf 102266661453876)) (node (lf 1318945) (lf 14832738507) (lf 17249067249) (lf 136355548954736)) (node (lf 15906218155) (lf 14564384981) (lf 3408183) (lf 15906218155))) (node (node (lf 385055) (lf 105016045559963) (lf 130857387475110) (lf 12214255623)) (node (lf 7969822190145161576584) (lf 11953868503918762827780) (lf 141303419363561) (lf 131953610063926)) (node (lf 3557138469) (lf 14027448523) (lf 3482023) (lf 3557138469)) (node (lf 16040468655) (lf 14564270233) (lf 3490121) (lf 16040468655))) (node (node (lf 1812111379) (lf 4094074909) (lf 130857723322570) (lf 14362484822)) (node (lf 4093911069) (lf 44535120437257) (lf 3080313) (lf 136352864600136)) (node (lf 15503581351) (lf 16174948557) (lf 3326223) (lf 15503581351)) (node (lf 1482931) (lf 51133398294605) (lf 3514795) (lf 1482931))) (node (node (lf 117110136348821) (lf 1135011022027194524) (lf 1135039063399170220) (lf 15436283928)) (node (lf 2214846491) (lf 8560262142083443753096) (lf 141304224653501) (lf 17047404630)) (node (lf 102816082665643) (lf 990910679573217476) (lf 3309863) (lf 102816082665643)) (node (lf 846776247694688404) (lf 139103053766861) (lf 3449251) (lf 846776247694688404)))) (node (node (node (lf 79790579942186610048679940) (lf 136901614182553) (lf 140751985574048) (lf 12482723845)) (node (lf 1253401) (lf 4228259873) (lf 9372026984762366017710) (lf 15436513332)) (node (lf 10805829789) (lf 15906513101) (lf 17249018097) (lf 17047683192)) (node (lf 12684992677) (lf 14564384969) (lf 3440955) (lf 12684992677))) (node (node (lf 1695919) (lf 855787295844221082) (lf 136904835915977) (lf 1916935)) (node (lf 50031738740763) (lf 14228750533) (lf 8892402629997261095088) (lf 109963645616186)) (node (lf 99517413531813) (lf 16040714443) (lf 3211529) (lf 99517413531813)) (node (lf 16040452263) (lf 1794139) (lf 3342673) (lf 16040452263))) (node (node (lf 29138736029715) (lf 68723570810925) (lf 130857655943338) (lf 1917073)) (node (lf 6241624093) (lf 1477224663142137864) (lf 136904835801273) (lf 119860995244116)) (node (lf 1333091880732508196) (lf 14698586323) (lf 3277077) (lf 1333091880732508196)) (node (lf 1482805) (lf 68725718605853) (lf 3162479) (lf 1482805))) (node (node (lf 1237015) (lf 4228341791) (lf 140203907735787) (lf 17046896664)) (node (lf 2080595991) (lf 129207314784459) (lf 1153060608667254972) (lf 136354072559706)) (node (lf 15772016811) (lf 990909030104334484) (lf 3457321) (lf 15772016811)) (node (lf 170427993604118) (lf 14832803997) (lf 3187075) (lf 170427993604118)))) (node (node (node (lf 109962438246537) (lf 1116994424628641944) (lf 131407277777095) (lf 14630469637)) (node (lf 1261021641035644936) (lf 1441185969645944864) (lf 1974385) (lf 138550545711156)) (node (lf 1368229) (lf 8707854109071898132676) (lf 3195139) (lf 1368229)) (node (lf 3288719403) (lf 136903762043033) (lf 3408193) (lf 3288719403))) (node (node (lf 270353) (lf 4094124085) (lf 136905372803241) (lf 10201735192)) (node (lf 120409073885339) (lf 118211393167559) (lf 1728691) (lf 15436562490)) (node (lf 1324083581899038726) (lf 62127843434569) (lf 3244301) (lf 1324083581899038726)) (node (lf 3288703017) (lf 1558297154224209946) (lf 3539285) (lf 3288703017))) (node (node (lf 46731190542357) (lf 103916399665309) (lf 139104127639757) (lf 16644186232)) (node (lf 14832345243) (lf 128107668906183) (lf 136904768684216) (lf 136353669906516)) (node (lf 101716168319113) (lf 51132995510293) (lf 3244315) (lf 101716168319113)) (node (lf 169328347742228) (lf 12839492372788972978204) (lf 3408241) (lf 169328347742228))) (node (node (lf 47830836387863) (lf 105015911309471) (lf 132507192058063) (lf 117659019165736)) (node (lf 6375858207) (lf 128657491853515) (lf 140754603065534) (lf 16108011632)) (node (lf 3288703019) (lf 188022797295686) (lf 3309867) (lf 3288703019)) (node (lf 855785096552530070) (lf 139103053717661) (lf 3416479) (lf 855785096552530070))))) (node (node (node (node (lf 303109) (lf 136901614297269) (lf 14832836817) (lf 57349)) (node (lf 100615985504407) (lf 140200551833759) (lf 131407411994831) (lf 138549740404776)) (node (lf 12819095707) (lf 6241755205) (lf 17249067261) (lf 16644915320)) (node (lf 11879686315) (lf 118761685926038) (lf 3506485) (lf 11879686315))) (node (node (lf 1679517) (lf 1414164371881811994) (lf 130857454854310) (lf 16912449541)) (node (lf 101715631349897) (lf 5167980613) (lf 202317723467824) (lf 119858981978166)) (node (lf 1351717) (lf 6375989319) (lf 3350935) (lf 1351717)) (node (lf 7449600047) (lf 119311307448473) (lf 3227973) (lf 7449600047))) (node (node (lf 1450129) (lf 68723570860085) (lf 1117024664621220008) (lf 13422960712)) (node (lf 2214830107) (lf 126457663258823) (lf 3080313) (lf 17047175226)) (node (lf 127005338443943) (lf 132505178595529) (lf 3244303) (lf 127005338443943)) (node (lf 1080961229026328720) (lf 120960977551514) (lf 3342685) (lf 1080961229026328720))) (node (node (lf 99516339658901) (lf 139100905971869) (lf 1135039063399415980) (lf 92369177608216)) (node (lf 14832345237) (lf 7969930299079227113608) (lf 208915598639164) (lf 131955757547606)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 3227941) (lf 8560118009301034107016)) (node (lf 846777897163571364) (lf 121510733455565) (lf 3375481) (lf 846777897163571364)))) (node (node (node (lf 319495) (lf 101716973658265) (lf 120960776274080) (lf 11274616837)) (node (lf 100066162573463) (lf 1144019321196232862) (lf 140203773452495) (lf 116560312827956)) (node (lf 2214846489) (lf 15906480331) (lf 141304224751857) (lf 138554572243056)) (node (lf 11879686309) (lf 119311441764553) (lf 3424567) (lf 11879686309))) (node (node (lf 9961593105864873607174) (lf 103916399583387) (lf 136905372803303) (lf 12482723847)) (node (lf 7969822190145161560200) (lf 117111747322053) (lf 132507192074449) (lf 136351656640566)) (node (lf 10773132750418941878276) (lf 14027448519) (lf 3514795) (lf 10773132750418941878276)) (node (lf 12819226795) (lf 16711884953) (lf 3342667) (lf 12819226795))) (node (node (lf 1812127763) (lf 8389107765) (lf 130857723322538) (lf 1884177)) (node (lf 6241394717) (lf 1477224663142154308) (lf 141303956185305) (lf 138551887888456)) (node (lf 15503646887) (lf 16174948553) (lf 3358995) (lf 15503646887)) (node (lf 12550856883) (lf 68725718605909) (lf 3391845) (lf 12550856883))) (node (node (lf 98966516727957) (lf 1564735) (lf 1957999) (lf 15704719384)) (node (lf 2214846487) (lf 50033081294923) (lf 140754468831452) (lf 15436824666)) (node (lf 12550774955) (lf 8117540287063797563540) (lf 3326247) (lf 12550774955)) (node (lf 1396149973036613654) (lf 139103053766813) (lf 3473785) (lf 1396149973036613654)))) (node (node (node (lf 110512261243017) (lf 833265998702641304) (lf 1153042465383121056) (lf 13422362629)) (node (lf 18143619768341) (lf 1441185969645944864) (lf 8855513644349823500462) (lf 15704948788)) (node (lf 10805829785) (lf 14832738501) (lf 1157564759124410608) (lf 17047715964)) (node (lf 15906218149) (lf 16711885015) (lf 3522875) (lf 15906218149))) (node (node (lf 113261375897744) (lf 846779546229620890) (lf 136904835915945) (lf 16643981319)) (node (lf 50031738707987) (lf 116561924391109) (lf 9445818464107209818288) (lf 116560715481146)) (node (lf 98967590600869) (lf 16040714439) (lf 3227913) (lf 98967590600869)) (node (lf 16040583343) (lf 1558297154291458122) (lf 3391829) (lf 16040583343))) (node (node (lf 46730922074131) (lf 68723570810909) (lf 139104396091627) (lf 16107044881)) (node (lf 10805813403) (lf 128106595147973) (lf 140754200363224) (lf 15436775508)) (node (lf 1333088032240467976) (lf 14698602707) (lf 3473689) (lf 1333088032240467976)) (node (lf 33538661720085) (lf 68725718556749) (lf 3211631) (lf 33538661720085))) (node (node (lf 30238247673875) (lf 4228309039) (lf 132507192090831) (lf 100066832859176)) (node (lf 6375596059) (lf 129207314800843) (lf 139104060407996) (lf 138553095848026)) (node (lf 129205167055019) (lf 990910679573102740) (lf 3506473) (lf 129205167055019)) (node (lf 1396149973036613654) (lf 16980353229) (lf 3219847) (lf 1396149973036613654)))) (node (node (node (lf 9887797121271134814212) (lf 1116994424494424216) (lf 131407277777063) (lf 1884165)) (node (lf 1261025489527668744) (lf 175926021586976) (lf 62129856716849) (lf 17047126068)) (node (lf 1400997) (lf 1695823) (lf 3219847) (lf 1400997)) (node (lf 7449485359) (lf 14564368585) (lf 3440961) (lf 7449485359))) (node (node (lf 401425) (lf 4094124077) (lf 132506789159081) (lf 11275477032)) (node (lf 120409073901723) (lf 127007486189767) (lf 1720498) (lf 15704997946)) (node (lf 1324087980348203014) (lf 62127843418185) (lf 3260685) (lf 1324087980348203014)) (node (lf 7583703085) (lf 121510733439131) (lf 3359063) (lf 7583703085))) (node (node (lf 46732801155093) (lf 139100906021045) (lf 139104127639725) (lf 16912449553)) (node (lf 10805813397) (lf 128107132035269) (lf 1153058409375531192) (lf 138552693194836)) (node (lf 128105521160357) (lf 186923151433796) (lf 3277083) (lf 128105521160357)) (node (lf 1387141674136010772) (lf 14832853205) (lf 3441009) (lf 1387141674136010772))) (node (node (lf 47832447000599) (lf 140200551866551) (lf 132507192058031) (lf 119858042454056)) (node (lf 10805829787) (lf 128657491869899) (lf 17181958334) (lf 16644882552)) (node (lf 3020251173) (lf 188022797295638) (lf 3375413) (lf 3020251173)) (node (lf 828762948696850582) (lf 9298154428528259072156) (lf 3441021) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17fa38cc1450851 0x1c76271871b8a56 0x151238fc545005d 0x4017851d0bee) (w 0x1c8e16083848e43 0xf0a392c24f09c9 0x1174015472785ee 0x179c261472988be)) (q (w 0x1cb62df872b8a66 0x14e2397c6050b15 0x400f85190bea 0x1cce02c80610e63) (w 0x14ea28cc5190001 0x151429dc01f0a3e 0x664187802a8a8b 0x1ca239ac44f08aa))) (q (q (w 0xfb4015473784c6 0x14a42c081da8e73 0x1cf603f81f28e77 0xd8239fc2830a05) (w 0x17f42f4474180a6 0x13ea3a2c5cf0e87 0x13ba3a3c4810a0a 0x142427d4749861e)) (q (w 0x1d2e0db80368a13 0x1d360a284370851 0xda3a7c17908a9 0x1d2a3a8c491066e) (w 0x1474000474b866e 0xc343a4451d8a3e 0x1d261d784da8a3f 0x17642bd47538a16)))) (q (q (q (w 0xc8416a455f8abe 0x145426b457b85a2 0x81c0ff4755885e 0xc2bd47578392) (w 0x1d0c2c0457b8012 0x13323acc4c90e87 0x1d6e2ba852d0bde 0x15aa299c5330b21)) (q (w 0x4fc2a3856b8bca 0x4fe3048607005e 0x16462f585ed0bbd 0x16da303c21109b9) (w 0x17342c346098bfa 0x7fa3afc5bb0ebb 0x7723b0c1c90406 0x13242f485fd0b02))) (q (q (w 0x1d9611e82248ec7 0x1d9e29485e9098d 0x14c42c447698b6e 0xd541ef83c48b13) (w 0x162e395858a8ed7 0x1c001875b02ad 0xe341c3472b8c1e 0x141b1475b86a6)) (q (w 0xb6c163476d8012 0x10541c4832f09ae 0x17ea3b7c3970a16 0x11ec27e47718bfa) (w 0x1cae101872a8ee7 0x139a3bac52d0ae9 0x52430f47778486 0x14a42b881570c1e))))) (q (q (q (q (w 0xe8430c83630b6e 0xc3ab820709b6 0x1de60048007000a 0x181a3bdc1cb0469) (w 0x17ac262477d8882 0x1e062cf877f8a56 0xdb2295c52b0bd5 0xb041c445eb855e)) (q (w 0x17362e685588f07 0x173a3c2c4630055 0x17f42c045cf8bfa 0x1e2610384da8f0f) (w 0x18a23c5c42f09ad 0x6cc01b478d8a16 0x1d860a487608f1f 0x187a3c8c48f09f5))) (q (q (w 0x1de23c9c4d7086a 0x8d23bcc7570272 0x109a3cac1cf04fe 0x1c6c2c147978292) (w 0x1e1623087848f33 0x15ca3cdc79909cd 0x81c26e45738bda 0x1074081876e8f3b)) (q (w 0x135c27f84fb0e96 0x1d4314860b0712 0x186c1cb878d0c36 0x1e7e1ab83868edf) (w 0x55c0ad81b9027d 0x82c30b860f0af6 0x184c00384db0f26 0x155c29685ab0aea)))) (q (q (q (w 0x4fe0018005013e 0x704311842f0c3d 0xfcc1b3861882af 0xcec31384170796) (w 0x16b40ef82d5049e 0x14a429785810b6e 0x55c0ad85710aee 0x1e4c10586170c1e)) (q (w 0x1400184db09ae 0x1e243088009000e 0x4fe309813f021a 0x16ec297858703b9) (w 0x18643bc86110eda 0x4fc00380050742 0x184c03e80750f1a 0x186209fc76f00fe))) (q (q (w 0x6e63ad81578eda 0x77e01785270a99 0x1caa1b3c5f50b91 0x149e10081fd0272) (w 0x17a429485b70371 0x189430d8075098a 0x143b141b9827e 0x724293452d800e)) (q (w 0x153612184e48a4f 0x189a2abc5070c4e 0x104c1e583f30eee 0xdc2ab84fb0662) (w 0xa1c13f82850c2a 0x77430845578c16 0x186408685570a4e 0x17ec2ac876d013e)))))) (q (q (q (q (q (w 0x14a429785810b6e 0xc26385e90be2 0x1d43148007000a 0x1fc309813f0c4a) (w 0xd0c18e409f8372 0x6e60e0815a827f 0x16fa1a1c2130e91 0x17fc39245278c0a)) (q (w 0x155e23a85088a5f 0x136a2acc21309b1 0x4e421345718426 0x15de15c842c8aeb) (w 0xe222bdc14f03fd 0x178c2d542bd857a 0x161e3b483628b03 0x16ae30c87690ed9))) (q (q (w 0x1ce22d6c2bf0849 0xe5c20a43ef87de 0x16fe02280490c9a 0xad22e4c47f0971) (w 0xfe4235460f862e 0x109a309c31b0056 0x1e1230bc47f029a 0x188e27984f107fa)) (q (w 0xad2395c3550789 0x1d9c2fd47398616 0x17c0ed474989c6 0x1d9e12784e68ec7) (w 0x1c9228cc51b0a31 0x13242f485290bf6 0x1dbe261865c8a37 0x80229cc539003d)))) (q (q (q (w 0x8f40ec47778292 0x1e3611e829a8ef3 0x76a3c9c05f06c5 0x9fc27f47a180b6) (w 0x9e404281f28f47 0x6060c082988f4b 0x26a2a2c545005d 0x1cc202dc11100b6)) (q (w 0x182c01c805700ba 0xf2c209405d8c56 0x1ea628984ee8f4f 0x1fc3d5c27103e5) (w 0x81c0e481e68f5b 0x139438d85d08f5f 0x14c629885a08e37 0x10a22d0c3e309e5))) (q (q (w 0x53c21647b1829e 0x1ed610884d88f67 0x128a3dbc2a906bd 0x1cb41bf47b98382) (w 0x1eee03f837e8e5b 0x179a3dec76906c1 0xaa432347bf8a4e 0x1f0e11e82268f83)) (q (w 0x7722c7c5ed0b1d 0x16dc3db47c580be 0x1ac10e45b78a52 0x11bc27e42198432) (w 0x7623dbc26f0946 0x17ec27147c78256 0xe8426b47c98a52 0x14a42fd87668f97))))) (q (q (q (q (w 0x1f361a987228a53 0x19823e0c3ad0f81 0x151c01747cf8e92 0x1f4624286548a8f) (w 0x16dc2f447d38ca2 0x1f4c27d45b78986 0x1f5620487d38cca 0x76a3b4c76906bd)) (q (w 0x191a2ddc5bb0eba 0xd4c1c2475d8b6e 0x1f6628384148faf 0x1d222f0c5e30bc1) (w 0x1f6e33085e38796 0x19923eec145084d 0x1f8632e87df8a16 0x1f5402284150fb6))) (q (q (w 0x11ec27d47db8092 0xfcc3ed47e38a0a 0xffc3ec86648fcb 0x8401187d50fca) (w 0xf8c010c049008a 0x1f5615482ce8047 0x1f3e1e580230f9d 0x7ca3ecc48509f5)) (q (w 0x1f323f2c5ff0b1e 0x17b42d447cd871e 0x19743ef85be8b53 0x17b42e845bf8f9e) (w 0x19943e884fa8ba3 0x73c25f47cf8812 0x1f3c3ef84d68fcf 0xd7c38e85b88f9f)))) (q (q (q (w 0x19243f4c2a90e3b 0x191c011866107be 0x8601083cb086a 0x16e23f5c50b0fb1) (w 0x843e745b98bda 0x70425340218ca2 0x17562fa85d48f9f 0x1e123edc0230fb5)) (q (w 0x17d42a147ed81ca 0x1fbe17d83c68a87 0x1fc61a9839106e1 0x1ed23f9c39709ad) (w 0x9c40f847f5887a 0x1fe612186be8fef 0x7ac0f380e500e1 0x9c01482688ff7))) (q (q (w 0xc86190837c8ffb 0x1ffe1fb83f90055 0x20061fe83fb0055 0xa2e14680310515) (w 0x66406d851f0055 0xfa4279872b0786 0x94234428d86aa 0x53c1004803804e)) (q (w 0x201e0a481fa900b 0x119a156c2ad0835 0x1cd2232c4650052 0x119e11c823301b6) (w 0x177627287710bb9 0x116422648098946 0x20360e582329017 0x103a407c1790465))))))) (q (q (q (q (q (q (w 0x11bc28148118696 0x205624285029027 0x13920c4c1890465 0x2b22fdc5fd0bf6) (w 0x8ca40bc0170762 0x1692091c1230242 0x5dc11945a58bee 0x169e2f285a69033)) (q (w 0x17a22eec5dd0941 0x2076262881b8bf6 0x7c22efc77f0bbd 0xba40fc1a7034a) (w 0xb0c19c45438a86 0x116422d802a9043 0x160e2f685829047 0x11322f6c017015d))) (q (q (w 0x10b2412c2f7090e 0xa413648278586 0x20ae0c381c69053 0x71a416c30b05f5) (w 0x11408d41c7808e 0x71602381c48237 0x20aa1a8c04906a1 0x140314047808e)) (q (w 0x56001801480c7 0x4f21a0c0410681 0x1c097413d801e 0x1960028064825f) (w 0x205a089c03d0225 0x7444024817842a 0x14862908000900b 0x2291c5230001)))) (q (q (q (w 0x14fc00f40018a4a 0x14f629e801e8a4b 0xba00fc541003d 0x152c017453f8a92) (w 0x1462a78050805f 0x165a2a0c5a30ab5 0x18142e045498b46 0x14630280508a97)) (q (w 0x170a2a7c5fd0b25 0x17d42bc455b8bfa 0x154e2fb85528af3 0x159a29bc5e50a6d) (w 0x179429045678bca 0x148e2ec85228a43 0x14fa292c5d90a49 0x172c000453f8bb2))) (q (q (w 0xbe2e5802e8003 0x7a2b7c59b0add 0x2c00a401f8b36 0x6a4023400b8076) (w 0x11340c68454802b 0x11e13882988077 0x6a61d2843509b9 0x164e226803b08d9)) (q (w 0x111a2cbc79909c9 0xb76213842d05ba 0x12fa00ec0430039 0x208c2274043839a) (w 0x534216459b82f2 0x6c40da81248b47 0x119e0bc84668b83 0x170e13882430531))))) (q (q (q (q (w 0x1b8a2e5c23d0f8d 0xd7a2ecc6e5090a 0x4e40ac45e58556 0x1bbc24286f08beb) (w 0x17f621a84d68bef 0x1cc2302c2710d65 0x83426d4799816e 0x1a22417c3a91057)) (q (w 0x148c2aa48318b96 0x15563ac85ca8a47 0xa62419c3370589 0x70425248358382) (w 0x20e60458386906f 0x179241dc4730849 0xa3427743cd879a 0x1ca4278428d87d2))) (q (q (w 0x20fe095841a907b 0x2106095875903b1 0x76a421c01302b1 0x211e122884580c2) (w 0x2ee05d855f02d5 0x5522afc2a90835 0xdf2424c19f034a 0xe7441c484b8652)) (q (w 0xc04f809c909b 0x12c1bf4003800a 0xf6c29285c4813f 0x171612484e487b7) (w 0x1ba3d0c2450f41 0x544216484f81b2 0x14fe29f856490a3 0x15da429c01305a1)))) (q (q (q (w 0xbc41de48558272 0xef60e884be85e3 0x13921cdc39b0e45 0x14fc0894857848e) (w 0x21661c983708a7f 0xe3e1a9838f06d9 0x169429d81290559 0x216e18582b08b4b)) (q (w 0x67e0cf81a502b1 0xd42391c3950e45 0x7c2da485d85ea 0x341c0485f8682) (w 0x12420a48618022 0xd4c1b84863808a 0x1292433c3f310cb 0xd8a252c041007e))) (q (q (w 0xccc162475f8ebe 0xd541ef837090d3 0x14441f9841090d7 0x21be0dd829890db) (w 0x5aa2a4c5490c05 0x1d0c0ed487182fe 0xf7c37b4743898e 0x11cc213487387e6)) (q (w 0xe3e157838e90eb 0x76a43bc58303b1 0x68c0fa487980aa 0x123c28141a383e6) (w 0x21f61c6836c90f7 0x954272487f86a6 0x220e13f82329103 0x1032436c0e110d9)))))) (q (q (q (q (q (w 0x21b40158885862a 0xfcc27784f30332 0x944182885e90db 0x217e27284e304a6) (w 0x7cc0d182790a85 0xd042d285b2910f 0x93c09588768b4b 0x222607f840e8b67)) (q (w 0x8e22efc5df0941 0x1632445c2350316 0x16ec1b1473b8e76 0xc6427745bb80be) (w 0x98413188010056 0x994133802a911b 0x9c012846a911f 0x224603581e888d7))) (q (q (w 0xe3443248938426 0x225608184fe90cb 0x41c14448978236 0x226e15587309133) (w 0x167e43b859f0531 0x11a44ec12b0382 0x165c0ed40478382 0x104c267840e8b2f)) (q (w 0x227e12785ba899f 0x136a450c1c102a9 0x22961ce88a3842a 0x4ac154875f03b9) (w 0x229e2fd859c8ebf 0x170e12181c10b86 0x13fa454c26f09fd 0xd740ee48ab8506)))) (q (q (q (w 0x22be0bb844e915b 0x22c6096824b03b1 0x22ce0dd881f0945 0x9bc45ac50709fd) (w 0x3540688360916f 0x33c065836081a3 0xd7a45cc0d10536 0x13ea45dc303060a)) (q (w 0x33414c48bd8a0e 0xf5c27140cd853e 0x16662928598917f 0xe02460c35506e9) (w 0x2e23dfc4c70f7e 0xc1c27140b9809a 0xccc2164307907e 0x1e6e3cd81da9187))) (q (q (w 0x1372462c50b09fd 0x9c43c648c7886e 0x232628684fa8f1b 0xa42126c24d1089) (w 0x14a42ce4845836e 0x5fe0bf87308a53 0x606125818103b1 0x22a20ecc3cf09cd)) (q (w 0x229c14c424b8a16 0x14062868500914f 0x138a454c2a906c5 0x1dc42ce48cb8796) (w 0x233e13f8502919b 0x13ba468c48b0a05 0x141427f48d38a22 0x235e20483c491ab))))) (q (q (q (q (w 0x130c2f785e10f71 0x6f4094815491b3 0x16ce2d985fe837b 0x144446dc3ab09ad) (w 0x237e255841291bb 0x1392470c1050121 0x122445748e384a2 0x1d7e02f875e915f)) (q (w 0x236a472c3ab0bf9 0x4a439848db8876 0xdfc079809a91cf 0xc9c1bf409b80fa) (w 0x141c27743278702 0x23ae28384f291d3 0x30a476c4850859 0xfcc3d448ef81ba))) (q (q (w 0x23ce06d80c091e3 0x104a18cc3190561 0x151247ac049008a 0x39403748f7837e) (w 0x23ee084809091f3 0x12f447ec1fb03fe 0x24003841a91ff 0x1b143fb86b09203)) (q (w 0x24160a384269207 0x1032483c38d0fad 0x13ca484c34f073e 0x1e12485c72904ce) (w 0x243627984ef04c6 0x1ffc3c2826109e1 0xaa487c90d07f2 0xdb2488c31b01d2)))) (q (q (q (w 0x621c8c3530722 0x181a489c2110426 0x12342814915886e 0x77c2ed49178502) (w 0x24660cc802a83bf 0x246e12d825d0055 0x246248ec1cb03ce 0x24660f581e701ca)) (q (w 0x203248fc17908a5 0x82c26c480d84be 0xb241754921887a 0x248e03583708593) (w 0x103a492c1cb097d 0x1f6e02480450fb6 0x218a493c46f0945 0x23d2494c3970fbe))) (q (q (w 0x23d23efc0210fbe 0xf3c27140218042 0x24ae087829a91eb 0x11420985070cc9) (w 0xa62011c0230092 0xcac25047b78f6e 0xf5c02e492d8646 0x22a427284e304a2)) (q (w 0x18243b880230cc2 0xe5432384cd0bd2 0x19340248045081e 0x197202ec63d0b7e) (w 0x176326805d1252 0x19020dcc0130371 0x22a6137827f0e7a 0x195428184850ca1)))))))) (q (q (q (q (q (q (q (w 0x131c2f3872f1152 0x17602e863d0cab 0x1914454c2431039 0x1994011866100ba) (w 0xcae195884a80bb 0x60e27281830945 0x1c92425c2511039 0x1743f045b38b66)) (q (w 0x114465841280bb 0x1742f487710092 0x823f0c0230cc2 0x863f0876f00ba) (w 0x17602480450f4d 0xebc32e83ad0eb9 0x17602e802110c6 0x12402285bf081d))) (q (q (w 0x142c3b4865c8b7f 0xe642df475d80ba 0x1f043ae476f8c9a 0x128a3aec7db0042) (w 0x20dc00547a7837e 0xdec202833d05a6 0x6ec25142d381f6 0xdee31580390a86)) (q (w 0x5243e0c7d10859 0x190425181c10c7e 0xae415d837b010a 0xd9c29b82d306fa) (w 0x182c3d385390a7a 0xf5c1ec80950072 0x17bc2c085e1079e 0x191c26185e70a4e)))) (q (q (q (w 0xf2c024840f075a 0x143432c80450eba 0x843b7850b0cba 0x194402e80230cc2) (w 0x9fc2a68644808b 0x23da024c0850c82 0xe430582d38376 0x94414e437b8c56)) (q (w 0x182c2b085390226 0xa7601186610072 0x159429bc113053d 0x1241bd88e30a4a) (w 0x11bc195850304de 0x25401c860b008a 0x17a43b883d707b2 0x17cc29885e70a4e))) (q (q (w 0x143432c875d0986 0x843b7850b0cba 0xe602e80230cc2 0xd9c281826f0539) (w 0x1161bd8405124e 0x4e40a481f70c81 0xa7c0e0863f0f82 0xae402280fd01e6)) (q (w 0xe41bf8381064e 0x1cbc29385310ca2 0x17bc2f385f30bc2 0xf641e783d70986) (w 0x196432e876f0eba 0x198402e850d0a16 0x8601080950046 0x199201cc20d09b9))))) (q (q (q (q (w 0xa941af40218042 0xf64273404587ae 0x16fa02ec2530093 0x84324864d071a) (w 0xa760e984be81e7 0x142c32e865501e5 0xe8c31e87d30cca 0x8601086490fb6)) (q (w 0x1972079c0cf0535 0x191412187df103a 0x8601186610042 0x11c2011c45709dd) (w 0x50c0fd41df83be 0xd9e1ab838a854b 0x7d21bdc06b03d9 0x5e422744058106))) (q (q (w 0x9662cc82588b7f 0x1c622ccc25f09ed 0x83c0f5460b858a 0x90c023462b80d6) (w 0x18fe12385968c7b 0x724045820503fd 0x73c13f81fa8c83 0x191e08e84288c8b)) (q (w 0x12fa1c1c38309ad 0x9bc14c464986a6 0x7240f481fb0476 0x15062a085bc8c9b) (w 0x1bfa2dec0210f1d 0xda328c6850292 0x16b62d680378042 0x219a32ac1cf1105)))) (q (q (q (w 0x1c4734659871a 0x169602085a48cbb 0x124e24980350929 0x125601080d90055) (w 0x13ea330c1b5006d 0x4243a546658a16 0xbac18882b48ebb 0x1cec39e42e985d2)) (q (w 0x1dbe0db84968e77 0x13ea3c7c48d09f9 0xa143c747a78916 0x13fc3ae84fa8f1f) (w 0x42414447c18042 0x1f4e09586788fa3 0x15323edc30d05f5 0xe5c1c247df8ee2))) (q (q (w 0x218e0a281628fc3 0x10320c3c1870389 0x120427d486786a2 0xedc07b80b89107) (w 0x22cc2a140b98776 0xa9c16740f78a72 0x3cc27442a7867e 0x14c42f4877104a6)) (q (w 0x6fc14c40f38be6 0x148c03142cf84a2 0xeee05e8236876f 0x140a274c1050181) (w 0x10dc21345238922 0x23de19982f891cf 0x249e010890b09dd 0x841f883f50055)))))) (q (q (q (q (q (w 0xdd41cf82b09253 0xe5c1c3492f86e2 0x24ce06e84e89263 0x7fc214875d084d) (w 0x12a446f475d8042 0x84394844e8953 0x24d62a9856291bf 0xe2248dc0211235)) (q (w 0x13ec141874b011e 0x105249bc02109fe 0x1f44081838905b6 0x13fc27d81b70512) (w 0x1054189835085b7 0x65c0f643138822 0x24ee28684fe9273 0x24f611c80db0185))) (q (q (w 0x38c44884bd06e1 0xaa49fc06b01c2 0xf9e01083eb07ce 0x23ba1f5c2bf0855) (w 0x10ae11b8233020e 0x1ca239bc0210e6d 0x8439a47298042 0xae010802a8e6b)) (q (w 0x6a3a5c0210e95 0x8400c401b8042 0x1d4601087508033 0x1e121f7c02107dd) (w 0x8430947858042 0x188e01086228c27 0x208a3f6c0210fd9 0x843ff48238042)))) (q (q (q (w 0x200601088008fff 0x166a233c02108cd 0x84146459b8042 0x21b6010886c851b) (w 0x223a41ec0211079 0x84446488f8042 0x23be010890c911b 0x242a486c021121d)) (q (w 0x8448e490b8042 0x24660108918921f 0x2442489c0211225 0x5bc11940218042) (w 0x2436289890c9223 0x8660f3821903d9 0x1b9248ec50511dd 0xdda4a0c35302f2))) (q (q (w 0x87420d83a30546 0x7b40f481270262 0x30c06c87250d22 0x8dc1198655020e) (w 0x1394271823b0796 0x13041a98355097a 0x13142f487710b9e 0x10ac47544c19282)) (q (w 0x3da32ac4bd06aa 0x76c0f980cb01de 0xac34881bf0602 0x97c130829b0532) (w 0xc7c32a823b04c6 0xa0c14086a5006e 0x18c430d826f04fe 0x17842f487870c96))))) (q (q (q (q (w 0x14c42f3872f0bde 0x130437584c50be6 0x22d41a986e71282 0x186e1a984c10dd6) (w 0x247431182611001 0x1304375861b0a0a 0xc3c23644c186a6 0x1d3c22787370332)) (q (w 0xd4c26086ec8a0b 0x98c130802a8983 0x12f403681ec8c37 0x9bc27f86ec8c97) (w 0x19f40a286e28cab 0x115c372491d9082 0x1a92478c35311e2 0x7840f280470c9a))) (q (q (w 0x14c447581c10476 0x1ae426286ed0be6 0x47447886e70982 0x4c433e81331002) (w 0x1d643bc41e586a6 0x1ae409381e50d22 0xb120f2c3530982 0x21ec47684270872)) (q (w 0x9bc37186e50bb2 0x1dfc33e8595044a 0x247409281691082 0x8922cac4bd047a) (w 0x12f40928169116e 0x7b41b488ea8bb3 0x1ae425e85d90476 0x1ca437245d986a6)))) (q (q (q (w 0x192c0f6836909ee 0x1ae42ca8691097a 0xda6260835303ca 0x70435281430cf9) (w 0x141c32a87b703e2 0xda411d81390dce 0x178439785310bb2 0x17bc2f385f30a9e)) (q (w 0x165434884c50bd2 0x130435c88f103ca 0x7961a986ed06a6 0xda1b4c3f311d1) (w 0x22a4375417582ea 0xd4c26086b903ca 0x130600c82e683cb 0x165621388330851))) (q (q (w 0x13cc2778461111d 0x13bc1fd888e88c3 0x50c47f45d989e2 0xe9410584dc8c9b) (w 0xfcc47546558882 0x15c41d884448cfb 0x48422a43b18ab2 0x13c40c6842a8d4b)) (q (w 0xaa373c261097a 0x1ede1e180bd05ea 0xf12419c3550e56 0x124401b47b78f6e) (w 0xa140fd48b7891e 0xcbc16248eb82a2 0x58c0c781c691e3 0x123c413416382ca))))))) (q (q (q (q (q (q (w 0x20220e3c14f006e 0x80c40348ff8382 0x159c29e491d8392 0x12cc0c981c48acf) (w 0x11fc01b49418972 0x121c01b447f88fa 0x23445b49438912 0xfae24783ea928b)) (q (w 0xda2a4c549044d 0x25261428947850e 0x71a4a5c79109fe 0x20120e3c285050e) (w 0x71e0e38503128a 0x1e624a2c2870a05 0xe4c49147998166 0xf3c38e439383ca))) (q (q (w 0x218e09888628e3b 0x25361ba80530e85 0x253e132846309e1 0x254638083cf0ddd) (w 0x8e24a9c1b30521 0xeea4aac109020a 0xc141ed43bb9236 0x124c17b891e87b7)) (q (w 0x103408184f9006e 0xad24abc1b7081e 0xbcc0e984bf06aa 0x256e1aa84be92b3) (w 0xce24aec1d30e72 0xad4159831105ae 0x25744afc3c306aa 0xb8420644f989f2)))) (q (q (q (w 0x13e43c8844305be 0x1086210812489f3 0x255a4aec61b09ed 0xc444af82e1086a) (w 0x13e415a87390566 0x103227cc1d312b6 0x247c38549578a2e 0x13e64ac84f912b7)) (q (w 0x124e48f84930671 0xb844af84ad0819 0x1ce415a83110566 0x10c437d44ad89f2) (w 0xf0c17982f70562 0x12b627c84ad06aa 0xac418583550785 0x256606083c689f3))) (q (q (w 0xad439c895f804e 0x1ca4b0c4ad0066 0x2ae05580ad01be 0x2b615882e106e1) (w 0x1cac17980c101b2 0xd5425680330786 0x36406044ad92c2 0xcc01a828e92c3)) (q (w 0x259608383c692c7 0x257e15a873912be 0x6be0db81af089d 0xdc0db85a30df5) (w 0xb5c48f83c7017e 0x257c25687390566 0x259e141803692bf 0x5cc09249698502))))) (q (q (q (q (w 0x258401380ac82e7 0x2b61aa872b0182 0x1caa4b5c03112be 0x25ac01b496d820e) (w 0x25ae256895f12da 0x25b401b82810e15 0x6bc4b5895f095a 0x12b44af896d006e)) (q (w 0xb5e16b82b2895b 0x257e013802904d5 0xade16f8311056d 0x7aa3e9c7d30d19) (w 0x216c1e141eb8392 0x25be01a828892d7 0x7b2001c0030c19 0x41c060460d9236))) (q (q (w 0x183c25640dd81ba 0x37606e83c892e3 0x12b625683df12e1 0x13ea4b8c20503d5) (w 0x80c0f54973836e 0x39c07481ec83d7 0x25de1f2802a92eb 0x18324bcc109006d)) (q (w 0xf7c15a460d8396 0xc5c1e1497b862e 0x1a724bec85b0562 0xe343cf497f8256) (w 0xf1c44480c09303 0x260e13886b09113 0x8a20bac175089d 0x51c2164985848e)))) (q (q (q (w 0xb8444441478922 0xacc15b8739004e 0x261e1aa860f056a 0x262635e88570d29) (w 0x49224dc0310935 0x3fc05641418282 0xb8416f8739081e 0x25ec4be83c3078a)) (q (w 0x168c01b497b930e 0x161c0698768930f 0x4be2b3812e81a7 0x17022b3c05f0b0d) (w 0x52c100498b897a 0x27e04f80628297 0x104a4c6c06906e1 0xf1a4c7c3c701fe))) (q (q (w 0x18143634991820a 0x248e1d189229327 0x2656121824f0d19 0x1c2163c2c70711) (w 0x265e0f681e70426 0x1a524ccc1c9097d 0x10324cdc6810b96 0x5440fd44d189a2)) (q (w 0x26464c8809082a3 0xf1c29180bf006d 0x262c01b499d90f6 0x5cc01b498b930e) (w 0x267e48f86fa82e7 0x267a4d0c0bf078d 0x268e4bd899f8e72 0x26964bd8739123d)))))) (q (q (q (q (q (w 0x1ce44d2899d0e15 0x268e4d1897b095a 0x1fea4d2c1210859 0x268a3fdc4d5075e) (w 0x2444015460f8c1e 0x1b40e582af1236 0xd544be835506e2 0x2446256897b0c1e)) (q (w 0xd5448882e112f9 0x62430649118c1e 0xc5c1b583e71236 0x12b40e5860f1222) (w 0x5e411c418992f6 0x49411783c686d7 0x1082307c4bd083e 0x12f41e38339045e))) (q (q (w 0x12b44ce43398c1e 0x255c1aa873912f6 0xacc21882e1056e 0xce44c542e186aa) (w 0x4dc17084f71342 0xacc4bd81890872 0xa416b8739056e 0x267a170c355056a)) (q (w 0xb86170897b06aa 0xaca19cc97f0d0d 0x124c0b94421886a 0x2312249c4bd0246) (w 0x124a307c2e1095a 0x12b41368235017e 0x1ce415b84bd12f6 0x4dc21d802705ae)))) (q (q (q (w 0xa40c482b30882 0xb84210860f056a 0x62617088d306aa 0xda15bc16f0249) (w 0x74c0b982d7829a 0x62414e897a85c3 0x10ee05f82388313 0x74c0bc8493806e)) (q (w 0x7ec0af8124895b 0x74c1b5415f8286 0x183e0e9880e86d7 0x203e34b883f0d05) (w 0x2642469c7b90d0d 0xf7c0c44911841a 0x25ee4c186c492af 0x222e25e83bf1115))) (q (q (w 0x1a6a080c1010625 0x255c15a497f849e 0x9b20c4c189062e 0xf7c1b6426d832a) (w 0x25de1f0897692af 0x10420d7c1af1031 0xda171c41305c6 0x23fa13dc27d04f6)) (q (w 0xcc3f748198486 0x260e1ef890891ff 0x262e07f80d70235 0x3461ec80d109cd) (w 0x139e1aa839f12ad 0xa7a024c2570091 0x20ca4abc03d007e 0x74c23343e787ce))))) (q (q (q (q (w 0x20ce44784f288cf 0xeee0e583bb0055 0xeee1dd82f508a5 0x104a4c8c2f5123d) (w 0x2c16a499d81c2 0xca419287d48017 0xa960e882a485ab 0x2a194c23d0531)) (q (w 0x26743c2400b8a6a 0x74c11b44b18962 0x1dfe3bf87148a6b 0xeea15bc1d3056d) (w 0x1fb427743bb823e 0x26760bc81248fdb 0xf7600f85c707b9 0x17b201dc03b07cd))) (q (q (w 0xeb410780670232 0xf9e39484f680cf 0xfb61f6861b09e1 0x23222e3c0ef0225) (w 0x267e38185ed88ea 0x8a4d1c47509f5 0x258446049a787c6 0x120c14284fc9183)) (q (w 0x267e4cf86fa89fb 0x1caa01dc2f70075 0x40c144472b9182 0x3fc06b80c09183) (w 0x9c18d89589353 0xdbe4b0836e9357 0x1caa4b0c54d0d81 0x41c28140ad815a)))) (q (q (q (w 0x1cd40c5826a8e57 0x26be45486bc935b 0xbdc2c949b18e02 0x26d611e87429367) (w 0x26de27f81b7128d 0x23a4dcc5630225 0xc424b408f8732 0x3b405d49bb8066)) (q (w 0x2ee14c829b033a 0xf1c076c44911d1 0xf8c17188bd1352 0x267c38184430a0e) (w 0xcc4b7419d9362 0x1dbc19a83c68887 0x26ec2d084ff11e6 0x25be28383e3117a))) (q (q (w 0x26a6372873d0cdd 0x1c0c4d8819d12dd 0x9c42a4419d933e 0x1bfa2a4c2430a9a) (w 0x15e4438419d833a 0xf0c49983c88af3 0xf8417989589267 0x1ca4acc033004e)) (q (w 0xebc415499f87ca 0x1bec2ab87029057 0x13024dec19d1363 0xec622283b10756) (w 0x110c32680dd0785 0xcd41d882110ea6 0x26ec3b7874b0662 0x674462850b09f6))))))))) (q (q (q (q (q (q (q (q (w 0x63c0c881ec81bb 0x1b8415486d0831f 0x13061ab80428763 0x1936196830906a1) (w 0xd541ef83a106d9 0x1e3c2458946937f 0x270627f878f89f6 0x126a18dc31b08d9)) (q (w 0x142c3e0449b8066 0xf7c4b589be9387 0x3fc056496b86aa 0x139c16f84cf0ed6) (w 0x11bc40c40ad87be 0x1af4340850b09f6 0x26f437e8703033a 0x1f942a640ff8e02))) (q (q (w 0x1b8c4e086a900fe 0x62406e42df84de 0x1d4c33682df08ca 0x3fc10888c50a16) (w 0x1c0435e89bd0982 0x19b206ec19d0e06 0x40c18983af0b76 0x142c27d81b7006e)) (q (w 0x130624586fa85bf 0x110436482a905be 0x231428584fb01fe 0x1c0c0ce86d7137a) (w 0x1c0406e8695048e 0x2b427c40dd8d7a 0x3740ce83df137e 0x253c1f78460815b)))) (q (q (q (w 0x263c4d540dd8a1e 0x13bc447830f062a 0x3fe28883e30b42 0xd42123c0ad033a) (w 0xf1c20982f705c6 0x9a423480db01c2 0x13bc25881990ffa 0x91c28883e30b42)) (q (w 0x104a056c19d015a 0x3843f783c7065a 0x85426e419d81b6 0x1c216fc39d048f) (w 0x2b426b40d981b2 0xfbe2ab86fa85c7 0x266a258c50b09ad 0x133e26f87890416))) (q (q (w 0x133c26fc50b0e05 0x160c2c787ad0d52 0x19b412184e50bfe 0x13e61d580ad0dc6) (w 0x1aa431e82470d01 0x153430185310756 0xeac27c86fd0072 0x136227cc9b1015a)) (q (w 0x1340bf4557840e 0x90c1388549044a 0x5fe2a685f90a66 0xebc34a87930cd9) (w 0x1aa426f84cf0aae 0x160c2af836302fe 0xf5c2ff85d10b72 0xaa43f4854d07b2))))) (q (q (q (q (w 0x187c319864f0d92 0x1af436b80ad09f2 0x2b426f87f282ff 0x270c3f0417f82fe) (w 0x133e1ab8397070e 0x13620bfc17f0e01 0xebc01c44df842a 0x13e602f873a8073)) (q (w 0x36c20983490fdd 0x13bc3fe878501c2 0x37428783e30b42 0x5fc28789a702fe) (w 0x1ff40ce826881bb 0x3fc2d084ef0332 0x193e0bf819d87c6 0x193a39dc39d09b9))) (q (q (w 0xd42327c17f0a22 0xf1c20983ab05ee 0x1ca406d80e109ae 0x3fc2d084ef0ffa) (w 0x374327851107c6 0x82056c0ad02fe 0xde41c940218332 0x3fe0e9817281bb)) (q (w 0x57a0b9c1790a09 0xe84436415f83a2 0xab648082ac82ff 0xb6a1c9c9a11111) (w 0x10442f42db872a 0x169648085a48a0b 0x118207bc90101ed 0x193e289894f0ffe)))) (q (q (q (w 0x13420bfc51102fd 0x9d43e144d189aa 0xeb408b841089ab 0x7444a4814a8fcb) (w 0x10f426f414b806e 0x19d226fc50f087b 0x1104123485f8ec6 0xdae05f836a848f)) (q (w 0x222601b886d8506 0x13fa1f6c3ed09dd 0x220e441894f92d2 0x1a224c7c1cf03f5) (w 0x245c444499b8382 0x234e469870e9113 0x4da0b2c1ad02c9 0x1f6c1e24137832a))) (q (q (w 0x84c39d47db8792 0x269e04680368e77 0x12ec25981ad0389 0x18d432985449363) (w 0x9423645458c42 0xebc08d49bd804e 0x147c209840d1342 0xfb4131861b062a)) (q (w 0xfb628883e30b42 0x270e207830911fd 0xcc4b2885d081d 0x270c4d0485d8206) (w 0x25dc3db49a1817e 0x228c22284d68f6f 0x101c47f49c3875e 0x2f413649c5869a)))))) (q (q (q (q (q (w 0x198411c823302c2 0x6c601880350362 0x1a74343875f0ce5 0x265a136c6df0d9e) (w 0x1dec11980bd023e 0xc3c1e3477b8396 0x271e48d822d0042 0x13e24e4c3af1315)) (q (w 0x1acc34f8675049e 0x26824e5c6e10dda 0x272c38b49a18206 0x273e0818414939b) (w 0x1d4a21ec5150879 0x13044b449d18426 0x130628584fb118a 0x10a2056c703015a))) (q (q (w 0x10924e9c427066e 0x1d324eac3350666 0x198421249d7858a 0x48421d49d98852) (w 0x124a21dc42d130e 0x536213814d0242 0x124e2338489006d 0x10a421281b50931)) (q (w 0x7ec19a8910836b 0x24460a787b3100a 0x1a7c344875f0ce9 0x1b2a3afc6e10da2) (w 0x6dc24c49db8abe 0x16f43a5842693bb 0x20d434449d993b2 0xcd419987b293bf)))) (q (q (q (w 0xbdc243874e93c3 0x20a6013882893c7 0x2276388889d0d11 0x9b21b5c36b0925) (w 0x267c054426d9396 0x7413683af10ba 0x42413780ad13ae 0x205c4e6426d8206)) (q (w 0x205e44e869e8927 0x424137826d0926 0x124e05689d90206 0x124c4e389911235) (w 0x9f405f82370476 0x74c14e835713b2 0x2b41f6836b02f2 0x271c12d83ba84fb))) (q (q (w 0x5cc20f826d024a 0x5e40e980bf046e 0x10d41f6836b04f6 0x2b413e829d06ae) (w 0xdc244898682e7 0xa741ab82c502e6 0x5ce056827d086a 0x17fc2e883b1101d)) (q (w 0x17444ed86e084b7 0x5740d8426d8bfe 0x12640d685c113ba 0x5760e9814511ce) (w 0x12640a6826f102d 0x57409b82e10062 0xbb20aec23b03a6 0xd2c1708393105a))))) (q (q (q (q (w 0x9740f0891307c2 0x13741f6815d1236 0x5cc0da82c50756 0x57614e80ad06ae) (w 0x109c0d6c9dd0465 0x6c60e9811d023e 0x126411b8121084d 0x6c41708031017e)) (q (w 0x74c0b980ad02ba 0x1c5c13684e482bb 0x10d41f68173024e 0x6c611d80ad02ba) (w 0x246c3fd83e11341 0x126421d826f102e 0x8ec0d882e10062 0xb140b9843703a6))) (q (q (w 0xd5c056815d086a 0x6b421641b1853a 0x4760e9811d023e 0x2fc24c89a5046d) (w 0x6c408e82e10062 0x2b40ae8435058a 0xa741ab81d302e6 0x135c1d582c4823b)) (q (w 0x5c422d844e82bb 0x1edc1ab815c82e7 0x10bc239883b02e6 0xf8448d415d8a2a) (w 0x8e408182170826 0x10a43d88121046e 0xebc4e289d7058a 0xd5c26c84d70756)))) (q (q (q (w 0x185c01b80bf0fb6 0x10bc28a815d03a6 0x6208ec0ad023a 0x1374174840f014e) (w 0x5761d582bf068a 0x8ec38b825b09c9 0x6b409f891a835b 0xefc232815d0566)) (q (w 0x48414882390246 0x274c4ea8145029e 0x278c01a803307da 0xa740e980ad023a) (w 0x6540a782b682bb 0x5bc44582370522 0x6c60e98977077e 0xaa0d6c1ad0245))) (q (q (w 0x5bc05e83c1027e 0x5be0e98233046a 0xf1c19983350859 0x5bc09b8125045e) (w 0x10dc0e98291035a 0x5742328421086a 0xa740d883ed13c6 0x2b408e8033006a)) (q (w 0x244419784d0826f 0x5be0a781d3131e 0x1c5c34f826d0e49 0x5bc1188125024e) (w 0x4dc0a789e1078e 0xd5c0e989e307da 0xa740d8815d086a 0x2b408e8033006a))))))) (q (q (q (q (q (q (w 0x4fe179813e826f 0x79c0f481330929 0xa444f08207078e 0x4dc09f891b0ef6) (w 0x57421084650362 0x278c01a803307da 0xa740e980ad023a 0x1acc39e8674826f)) (q (w 0x27241e3413f8dda 0x64c4bb8413081a 0xd244ea84b90966 0x4dc217851508fa) (w 0x25a208ec0ad023a 0x4de28588c50f22 0x148a0aec11d015a 0x12440a6416f8502))) (q (q (w 0x5360e9803712d2 0xdc16284910b45 0x6c60f886ac835b 0x135a0cec5110339) (w 0x1d7440341b58a22 0x26ca117c1490416 0x12244824231890e 0x9b61d082e284b7)) (q (w 0x9b613683550539 0x9f612185fb0b19 0x59601b866102c9 0x9b2159c26f1025) (w 0x2384100426d8a16 0xb8623d8508856f 0xbec3ed802709d1 0x10d425842e39266)))) (q (q (q (w 0x9b64b583a504da 0xf0c05f89d50299 0x5361aa83df0ed6 0x6b40a2848f1185) (w 0xf7c3b583c3017e 0x534136844706aa 0x6b623d88c8829b 0x141c146414d829a)) (q (w 0x1c243fc84e4851b 0x130c38342e98ee2 0xa34174c2e90bd2 0x23b20a6c26d029a) (w 0x205408382c50b7a 0x5341ef876b0e4e 0x25a4281414d86aa 0xb0c3a882e30693))) (q (q (w 0x26043b58907020a 0x1ac2171c14d06aa 0x1cfc01b436b83e6 0xee242816f0076) (w 0x1dac1c6810906dd 0xd544be83df1302 0xb8c0a688150076 0x42644684f28077)) (q (w 0x4d60e1813502cd 0x536146803b0e01 0x17a43b887250d29 0x5360a6803b098a) (w 0x20720b3c9bb0e55 0x8140fe41c38ff2 0x171446682ce85c7 0x122c17b874e86df))))) (q (q (q (q (w 0xe964c487008727 0x5361aa80430299 0x9b40a6803b0dfd 0x53616c81608077) (w 0xea0b0c3330fb5 0x28c43542d989ce 0x103c17580d70236 0x62401983450666)) (q (w 0xf0c23282d9105a 0xf7c1cf876b051a 0x5d2051c03b06aa 0x35e013802508da) (w 0x30601889170181 0x3020bac0211271 0x306018848d01ae 0x13142f487710749))) (q (q (w 0x28c436826d0dfe 0xdc4b68815051a 0xd541ef87270182 0x10c051876b051a) (w 0x5841e440a386aa 0x35e0a483ea8183 0xc401a89d91029 0x28c286898282c3)) (q (w 0x10dc12d403b8076 0x62611f853a8147 0x8fc14c817d0445 0x88e45486b682fb) (w 0x161a136c2a90d99 0x1efc318428d8552 0x1aaa008c011001a 0xc9a16cc6bf04e2)))) (q (q (q (w 0xcce2a185190106 0xb8e0e4808705c5 0x128c25088bb05a5 0x8d21d2c4a50eda) (w 0x68a1ddc0bf0506 0x14e429083330106 0x234425641a38a7a 0x251c40a433384fe)) (q (w 0xf064ba8996877f 0xbdc41289ab0461 0x8c640a83bf050e 0xba21e4c8a90d41) (w 0xba637d850702de 0xd5c1b3808f0709 0x8ec40e8708811f 0x304204838486cf))) (q (q (w 0x13fa060c357078a 0xba617483eb92e6 0xfb645e81b709fd 0xa7a20fc57503e1) (w 0x10860e0813b0a7e 0x253a21dc5070e11 0x147c47f445b8f22 0x13fc1f1810712ca)) (q (w 0xf1c28f87ee88cb 0x1e4422d85a111e6 0x1682249c46507c6 0x22f419a83c7045a) (w 0xba401b84ff07c6 0x1d1c01b422d88ca 0xba4249822d12de 0x8b621d870908ca)))))) (q (q (q (q (q (w 0xf2c1dd84bd0789 0x2fc27284e30476 0xdc26585e90ee2 0x7da1ddc22d05d2) (w 0x14da0fbc7bf10aa 0x7dc042807f05a6 0x14143e7443b92ae 0x14ec2b1843a88cb)) (q (w 0x14c416785e70e5e 0xeda21dc4cb0be6 0x10ec1eb87bd0ece 0xc7c0fb807f0106) (w 0x22e42f3872f0ee2 0x140c13785f30a62 0x132c2f48609091e 0x194c38286ab0dca))) (q (q (w 0x8b436c86210c6a 0x123c467850d0076 0x1ae21dbc6fb0776 0xedc0e143bb9152) (w 0x9fc04743b7845a 0xdc37d82c310f6 0xedc0e180c1017e 0xda047c22d05d2)) (q (w 0x1e4437d40c18f22 0x23c17488ab006e 0x23e383822d0386 0x10841958323106d) (w 0xb141be84390d0e 0x21447684270572 0x240c3d588b90272 0x1cbc29385310f5a)))) (q (q (q (w 0x179c2f986090bc2 0x1b1426385e90bde 0x1bac36f865f0c72 0x19e2116c4850d62) (w 0xdf421c892d0842 0x3cc21382b9058a 0x1f7c430895711da 0x7c439e80850272)) (q (w 0x1cbc293853103ee 0x17bc2f385f30bc2 0x9bc24284c70bd2 0x9bc11683bb102a) (w 0x23c2838889102a 0x9bc11683c90076 0x141c01d8889102a 0xa9c39841f7811e))) (q (q (w 0x189c32f82270482 0x5f415c86c50c72 0x19cc1e280770162 0x23b43cf83990812) (w 0x240c3d5813900ea 0x153c2c0872f0a62 0x17a42f785e70be6 0x1ac436286cf0986)) (q (w 0x1c8c40a826f0a0e 0x114398417d86ae 0xe64334805d00ee 0x7cc16780750f3e) (w 0x18243b8872f0a62 0x132c2f485e70be6 0x185431786430d6a 0x5f4111881504de))))) (q (q (q (q (w 0x22a401d83570e46 0x5f41e4888902fa 0x176047888903ee 0x17436088a90e1d) (w 0x23c28685071112 0x89c02780ba80bb 0xdbc3d580f3044a 0x153c35e824304e2)) (q (w 0x14c42f3872f0bd2 0x1c041e484c50be6 0x141c44483b5009f 0x1434047805d0dfa) (w 0x1de48b833280bb 0x3ce40a8285077d 0x3cc380417d8d7a 0x1dc0be88a90a0e))) (q (q (w 0x26ca02ec08f00ba 0xe4c4ac848b0a1a 0x176047805d0a0e 0xf8c45e80ed12c9) (w 0x1de1f684ff006e 0x5f2076c7d90e01 0x1f641da804f1152 0x17403b888901da)) (q (w 0x268c37e404f811e 0x23c02e804f0fb2 0x13e047805d0f4e 0x202ec889011d) (w 0x21c41b2857d009a 0x14cc1e5841b044a 0x17e41e285d10b72 0x13941ab80b10bfe)))) (q (q (q (w 0x10e413682c50a92 0x18dc3128161028e 0x1a140cd82430dba 0x9c43ef859d0c7a) (w 0x1434386808f0076 0x141c02e86c30e26 0x13c35786ff009e 0xb140a288ec80ef)) (q (w 0x1a143ee808f0872 0x12143ef859d0c7a 0x143438686af011e 0x141c02e86c30e26) (w 0x235c3cf40ed809e 0x22643e880ed06ae 0x1dc02e808f102a 0x1de07289ac80bb))) (q (q (w 0x176027805d0dfd 0x23c02e80f30dfd 0x1f6437f405d809e 0x176027805d011e) (w 0xcc144850d0461 0x22f401a84fb0a06 0x23c02e83930916 0x1c22027c04f0dfe)) (q (w 0x2b40ae87eb033a 0x1afa02ec04f0076 0xec056815d0fd6 0x2064341408f809e) (w 0x174047843701db 0x1fac28584fb08de 0x1c1401d804f015a 0xec05687eb05c2)))))))) (q (q (q (q (q (q (q (w 0x163c0d840f3809e 0x4e42a680ed0bfe 0xeac30582c50852 0x1fac17084cf09ae) (w 0x13ec237826f0f22 0x142c056805d011e 0x3cc02788c50076 0xec0568791136e)) (q (w 0xee027850b09f6 0x13e07880ef03e5 0x93c0e085290531 0x24c43e087e080bb) (w 0x1b40cb802a811f 0x3b60e581e9121e 0x1cbc3d580750f3d 0x1b1c11e87630afe))) (q (q (w 0x1acc33a86e1023a 0xf3c3cd40f38d3e 0x1be40da8717049e 0x1b8410a867500be) (w 0x1bb20a3c2110d3e 0x1b1c11e84f901e6 0x1acc37082150cea 0x4744c982110d3e)) (q (w 0x2b2079c20b028e 0x223a0a3c0f3118e 0x13c4277816187ee 0x24fc057417d8a22) (w 0x2be03682130752 0x1b820cbc3310829 0x275417d419b86c6 0x6c621b822e833b)))) (q (q (q (w 0x1ffa0fbc0210bb1 0x84e27884ef04c2 0x88e2c187630dc1 0x217a055c08b0155) (w 0x75c2af422d8b06 0x75e2dc85d106c6 0x8be279845f0ffd 0x1b8416583b103ad)) (q (w 0x228c3e3868883af 0x75c11683af0a22 0xd8a0ebc6e10b06 0x11420d812d0e66) (w 0x18ec31481d70e2e 0x1b842dc85d10cc6 0x1163bf82cb0762 0x1fca084c3f30211))) (q (q (w 0x18140f841d78a2a 0x8c623e8940845b 0x474130c359097d 0x11ac4cb819904d6) (w 0x454209426d839a 0x12ac136878507f2 0x145426b83a103ae 0x13d208ac47b085e)) (q (w 0x39e0f1807101ce 0x994447834d1361 0x1b3a073c0e703da 0x75c130426d8552) (w 0x145426b83a1039a 0x37c08542e1885e 0x42a038c0d900e2 0x1b1206fc3c70816))))) (q (q (q (q (w 0x1dc42a7822709ca 0x264c35981f10b1a 0x257c0ce80df0162 0xa2c03881ed0476) (w 0x45407382e1023a 0x11ec23e86610272 0x73404984250852 0x1ed42ab81d70ab2)) (q (w 0x145426c84d70742 0x8c2038c42f1076 0x24e16288f1006a 0x8dc11981071089) (w 0x24c323807081bf 0x135c1d587b503ae 0x622038c42f0a2a 0x38c08d40938482))) (q (q (w 0x42e206841501cf 0x1e0a08ac3f11021 0xc5c3f84189872a 0x940b888de833b) (w 0x8c61f9837083af 0x19f41f9819911d1 0xa2e1f980228333 0x84e1098737045d)) (q (w 0x141c474816109e1 0x200408f83c0845f 0x13cc0e5842b031a 0x472170c25f09e2) (w 0x13cc170803b07d2 0xa4208ec51104be 0x110c27f4035806a 0x11441fb82f885c3)))) (q (q (q (w 0xf8c23a874711d2 0x1ffc22b84f10316 0xfe441e40238046 0xe5c0da42e989e6) (w 0xc5e460831285f7 0x18b2191c7a7006d 0x36006800f03ea 0xa1414380d7006d)) (q (w 0x35e1d18230801f 0x39c206433380d6 0x1aa43d6866c81cf 0x1fac336436f8d7a) (w 0xc143e743938cde 0x10441a783b2876f 0xf3c37c43b38826 0xebc3aa43bb8dc2))) (q (q (w 0x5242198874877f 0x10cc23987dc8783 0x11641a684b28793 0xfb61e786e087d3) (w 0x8b2204c8a90d8d 0xf3c3a4422d84fa 0x23b2205c6e104fb 0x11a2210c4850d4a)) (q (w 0x103449384ef062a 0xc40b2442b8ffe 0x5e429a403182c6 0x10ee40184f082cb) (w 0x8dc11981070521 0x249c0b082e88523 0x3ce26980f282c3 0x10a235c44111b9)))))) (q (q (q (q (q (w 0xc3c17c447586a6 0x11f61ab844f08aa 0x114a249c487104d 0x8da24ac44f066a) (w 0xcc01a42378396 0x1266288882a806b 0x11de23b8479006d 0x11e628a81b90e21)) (q (w 0xe22250c43705bd 0x136c45e81f90e96 0x142c27f8397050e 0xfac22d8791062e) (w 0xc5e47288b5072e 0x12c2252c39709b5 0x840be44ab872e 0x10ea010c92705d2))) (q (q (w 0x11bc39a443b84ce 0x9c0718866895b 0xaa438e40e38626 0x13ec20e8388899f) (w 0x101c25d44d18a16 0x135c1fb802b0322 0x143c27784f101d2 0x118c22b861281d3)) (q (w 0x12a4284419181d2 0x3a43c284f301c2 0x1b62203c50f0322 0x118e34b866f0ec6) (w 0x15fc355872f1351 0x8ec1cb83a108c6 0x115c26b84df08c2 0x23bc49084071326)))) (q (q (q (w 0x3a4287819109e6 0x101e28787ca81d3 0x1d1c46a84fd128d 0xebc28782170ebe) (w 0x1364074819108c2 0x236c203850f09ae 0x1fb411840e98a1e 0xac20c8c62307e6)) (q (w 0x10bc38144078ffa 0x10bc1f7446181d2 0x2142074c46101d2 0xe0c3a643ef858a) (w 0x85c2524383886e 0x142c3c889490706 0x123401b4383918a 0x7e426d442f8916))) (q (q (w 0x110c16341f98712 0x7e2163c9370fa2 0x13ec1638949066e 0x2314285839707d6) (w 0x38c08d41f98706 0xd4c3af40e38626 0x7e438142c783f2 0xb1c25e81b0866f)) (q (w 0x40c1894383866e 0x39a071c0e307d7 0xb1a073c1970662 0x3cc10b42c7886e) (w 0xd4c16384d709ba 0xcdc1c1839703f2 0xd601a847c81e7 0x13443c880a10625))))) (q (q (q (q (w 0x7e6258850b0ea6 0x2aa163c3bf073a 0x2ae1ce8353041a 0xc4e37e82c70e21) (w 0xefc38189a30df5 0x92c02e43378a2a 0x1b5c38089510e06 0x1c5a02ec35306ae)) (q (w 0x17416383838b66 0x17607983370626 0x17434082c70d11 0x7e434f405d81e6) (w 0xe7402e8695077e 0xc5c34f405d81e6 0x7e628880e90d2a 0x13cc36386e70ffd))) (q (q (w 0x1c2a163c23b047a 0xb1c2cf89930426 0xd5c28881c10256 0x7e4079801d0156) (w 0x3a418b84448157 0x2ac0fcc51105f6 0x7e438881f90d12 0x1c0a02ec05d01d2)) (q (w 0x17425082150ea6 0x114297405d81e6 0x2ae1c18688808b 0x2241c440f38d3e) (w 0x85446341f9806e 0x1c6c20d42c78752 0x213425e857a8627 0x1c12106c20d0116)))) (q (q (q (w 0x1c4428587110fb2 0x13cc1fe883c862f 0xc5e18b86fc866f 0x113205cc2ef0171) (w 0x25c2177c85b0632 0xe5415e438380d6 0xdc24385ac857b 0x17c31f425b84b6)) (q (w 0x1b1c37086750d3e 0xe564a886d68713 0xc8a1cec4790ce9 0x142c46282830502) (w 0x100c042837e8503 0x141c07388bc8647 0x1b240dc86fc8753 0x17da1dfc6810cda))) (q (q (w 0xec0a343fd8076 0x11861cc8838828f 0xcbe1a8832f0fad 0x27021a8c56d0279) (w 0x2240c444798a0e 0x128644b841288fb 0x142c4e144a5862a 0xcdc0fb89268953)) (q (w 0xcde3c788c483ef 0x1af435f87eb0d8d 0xd8c2a0809c8977 0xb4202bc07900ae) (w 0x6c203cc15910aa 0xc44197409d83a2 0x7ec47d875682b3 0x7241c881b1829e))))))) (q (q (q (q (q (q (w 0x7240d842d1840e 0x14444af41b1840e 0x740ca80af0056 0xb1c41783831126) (w 0x2be10381a90392 0x6a40d8819d0561 0xe843aa419d840e 0x6c628888e48353)) (q (w 0x2a163c4191159 0x2e182851d107e 0xa2a0fdc75d03f5 0x4b420d428b8a26) (w 0xb0c1c243118a72 0x414061432f871a 0x137e1e787c889a7 0x2422273c3cf0b6d))) (q (q (w 0x81444844e99252 0x13e63e0838489e3 0x1f6201807d06fd 0x11061d584410961) (w 0x4de14081370df5 0xf2c1ca89270d29 0x182437d835f0f26 0x16341b7435f8dae)) (q (w 0x1b5c33682a906be 0xebc285803b0d92 0xd7e09b83a10756 0xd7c28583370df5) (w 0x118a1afc3970dc6 0x163434b8787047a 0xe56355826f0e7a 0x12ea1c9c3af0725)))) (q (q (q (w 0xebc1c986e5072a 0x1fac46283970742 0x30209bc13706be 0x142c09b8285050e) (w 0x982060c35f118a 0xe841cb803b039a 0x117c24b40c18182 0x13ec071842b0362)) (q (w 0xb840be80e913a2 0x47428580c10f12 0x19dc39e866681d3 0x14c437e82990382) (w 0x90c2ff86030b1e 0x12ec12586e30a9a 0xdc44a8414823b 0x4de2418481095e))) (q (q (w 0x1114108805d011d 0x1994255813709b6 0xda047c50b0182 0x124424784d10202) (w 0x19942558137011e 0xb6a047c50b0182 0x142c27f89691292 0x42a080c08f0956)) (q (w 0xd1415e81970142 0x136c04781010066 0x23e33280c10a16 0x65c08580a109b5) (w 0x3042858033068a 0x6dc4bc40a18cca 0x199428580a109fe 0xc5c4ca85dc8143))))) (q (q (q (q (w 0xcec380811d0686 0xcdc1448103082a 0x6dc047846f0df6 0x17f446d8665118a) (w 0x130428580c10882 0x23e060850b0bfa 0x29c1fb82b505cd 0x1d2c1a28197081a)) (q (w 0xa0c0bf876f042e 0x236c26d828104fe 0x304220850b0bfa 0x19940db808f01d2) (w 0x20ac1d440a7918a 0x142c3b789bb0886 0x1cc05441018182 0x10541fc83f305ca))) (q (q (w 0xa2410b81030fca 0x3a40538101066e 0x236c2fe8441011e 0x30428584b109b6) (w 0x199446281b70142 0x1a9c1e786a280e7 0x38c01980e6811f 0x30403986650952)) (q (w 0x273c01b40a18a16 0x6dc0508481095e 0x30428584b109fe 0xcc1f540a18cca) (w 0x124424788c5006e 0x30428580a108f6 0x277a039c0730cca 0x26542a686030a62)))) (q (q (q (w 0xc5c25d89930e2e 0xbec01c82df053a 0x1a2201cc07300ba 0x1cc07940a18b66) (w 0x30621b8702814f 0xe601c8073014e 0x29420b81590721 0x14441cb865907e6)) (q (w 0x172c14e86c6814b 0x1b842af85d30b12 0x1b4434f86890256 0x1444452805d00e6) (w 0xe428884db014a 0x170c3444039872e 0x83402ec7170d66 0x1cec18b8073086e))) (q (q (w 0xe5c01c85710a22 0x29603987030976 0x119a053c0730e05 0xd64928179006a) (w 0x1224243841d03f1 0x1cec1cb8073006a 0x294053870b041a 0x1c4201cc03900e6)) (q (w 0x9c03740a580ba 0xe41c888650562 0xac41b940a788ea 0x29c1f883f500de) (w 0xd4c01c839708ea 0x29e283845a80df 0x11bc24f85f50859 0x39e21c879681c7)))))) (q (q (q (q (q (w 0x3a620084030a8d 0xdda079c5110425 0xb0c16b410180d2 0x2472085c425084e) (w 0x145446d400f801e 0x4de13d8232823b 0x37c14881b3084d 0xcd417c41598466)) (q (w 0x1c2a0bec44f08a6 0x6d4055417f81e6 0x20220cbc3ab086a 0x56411d825d095a) (w 0x70425d81cb02f2 0x1c2c34f879d00ba 0xeac21a81b50e2e 0x65c08e87110d12))) (q (q (w 0x1cd40b2405d8e06 0x41c061411d82f2 0x114a083c467023a 0x174385885b0632) (w 0x1be20cbc70b02f2 0x576370815d099e 0x202411d813701bd 0x1a7c0e581790382)) (q (w 0x11bc38586890142 0x11b40be40a1890e 0x41c013802502f2 0x28438584e1137e) (w 0x1c2c0cb870302ba 0x28602e849d0da2 0x38c47b818b08a1 0x24a41f881e71232)))) (q (q (q (w 0x19d416881270026 0x1784057839d0f9e 0x180423784450ae6 0x81c0e487890bfe) (w 0x153440c869f0f3a 0x138438580ab014a 0x17424e86d10d12 0x26fc1d080a10976)) (q (w 0x62c48c845081c7 0x79c036895f04d6 0x111409380af033a 0x81c0e4831308de) (w 0x90c40c869f0f3a 0xa8c42d80ab014a 0x138438583a101c6 0x12ec02e849d0d12))) (q (q (w 0x16a403c40af8142 0x17fc23784450ae6 0x7042a688190f3a 0x19d41c48013014a) (w 0x138424e86d10d12 0xe5c02e83b10976 0x1e624e805d0072 0x49c3d7807712e1)) (q (w 0x206434f831308de 0x12ec05580a50486 0x284057870b0762 0x1274270805d0d12) (w 0x14e4124831280ef 0x4c02b85190cba 0xf641eb80770cea 0xec403c86ed0fd2))))) (q (q (q (q (w 0x28425d80af0dc2 0x1a2433186290c76 0x8aa02bc05d0da2 0x171c0bd80c702d6) (w 0x3942b0857d04d2 0x43405485190002 0x4ec14b80750106 0x1acc4c986ed0f56)) (q (w 0x19d424c83af0072 0x14cc2ce81b902aa 0x15fc3c387750e5e 0x70409585cb0b0a) (w 0x8425d823b0d3e 0x1c5c28880f305d2 0x74314863b00ae 0x1c2c02e86d10d12))) (q (q (w 0x1c43af401d893a 0x1741d7801d0e22 0x1e2c38140218e06 0x7438885150042) (w 0xe60d487028043 0x7600e87110042 0x2012010c3530735 0x164425340578116)) (q (w 0x1cc331405d8986 0x189439040718cb6 0x13e43ad40778c6e 0x1dc442b4079871a) (w 0x2b421b81468117 0x7406084d68143 0x30400e40a58742 0x1fc09e81f48153)))) (q (q (q (w 0x147437688b30ad2 0x54c314863b00de 0x17842c780390e22 0x160c12788790c02) (w 0x1a7c10586b30bfe 0x137410a86750c0e 0x1c5c00e83a10152 0x1a7c39280a50a22)) (q (w 0xe8400e80a90c0e 0xe605285110e2e 0xebc48a80450d3d 0x7438180390da2) (w 0x57411686c6808b 0x10dc36881630272 0x1c2c04e86b30146 0x6c00e8703093a))) (q (q (w 0x11638b8039008a 0x1a7a037c51109b1 0x10f43fa8675113e 0x1c5c02287110a2a) (w 0xe41d886e100de 0x11600e8703086e 0x8f438b817f0d8d 0x1a7c33a85bb049e)) (q (w 0xec40228211042a 0xe601c86e1003a 0xe41d5877d0d3d 0x15a409e4045803a) (w 0x1fc13b81f50a3a 0x1c0c01086ed027e 0x165c2ff80550b1e 0x1acc12386750e4a)))))))))) (w 0x54c314863b0caa 0x1c5c022824f0756 0x8600e803908d6 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,18791727109),(5,484616590729698311493694998926720797556740),(6,20805238791),(7,77077581330124838243049641),(8,14362288135),(10,16107577515),(12,11275534473),(13,13423018121),(14,17047691432),(15,15089778950057228369924),(16,17047691477),(17,1153061709319905515),(21,13691617436),(23,14942214005766452543494),(24,594283460734921598935651106952),(26,76775571254172160823312565),(27,13825851550),(28,17047691464),(29,2089179),(33,1720501),(34,17047691316),(35,11806425146921314607145),(36,1711436583582212125),(39,170427993563167),(40,1860000941231734803),(43,1040449724174753945),(45,1261037034668236822),(46,66528037437488),(49,10182836931263069331474),(50,10182981046451145187346),(51,905323042246467737),(56,983057),(57,2089209),(59,74957828385990760839921680),(60,1153061706769539282),(62,1540281106178498585),(69,229256563482677),(71,8043735279322314547254),(73,14499483149046451929092),(77,12618834002143833432084),(79,846834406221133245058214199317),(80,1121516718235746473),(83,140204712976571),(92,7018411948854286435545383860142101),(93,6490593921116169915610224591593490),(102,175926021586973),(104,1711554783766814749),(105,66526158290973),(107,1139527817807208596),(108,116558635663509),(110,8117535783462223683705),(111,76775607935975732257636522),(115,1071983718397567145),(116,119687161433097691044380678),(118,71636714043979869497786549),(123,4103821730130007016506864469820734805083553798),(127,927844338716934302),(128,8117540287062857719961),(132,1153060607123562683),(133,1071984270166909086),(137,1297054836638056472),(138,972894631259349152),(141,88521290514584),(142,1071985916481077402),(145,104466222637223),(151,188182603630526434778317717508),(154,72846340749793457857699976),(155,7600905337914900496554),(158,161631296618535),(159,11438125357665233338430),(160,801736952349270180),(165,1148531166959354006),(166,574464934093543529900582158500),(168,8523251547150365376687),(171,22818750469),(172,628943666177753369741199032490),(175,1049443179064279209),(176,140754468823221),(178,129205234262170),(179,9408920470160737034395),(183,140203236221103),(185,1085498367852109997),(186,8744752085973725454484),(192,1441321209710420013),(193,14021182889409192509485),(195,97318457401512),(196,127008023060630),(199,815249400968618132),(200,9445872508950663569618),(204,140204712829101),(205,1531363525510332436),(207,1333126515751460872),(209,465557787297438302535991658478460955836420),(214,17114734823),(215,8707921652069984256175),(222,162730741145638),(225,128655343722617),(226,97318457409704),(227,140203236450487),(235,1139541563380555949),(236,1711436583985127484),(239,4095528490425236193286),(242,117112149319766),(245,824258248953856148),(251,1153060608600088757),(253,8560329682882506670246),(268,614082641722238621718240624804),(273,15533302540921054076953),(279,140204713017525),(280,1139529467276443796),(283,846779546430947482),(291,1121515067961319577),(294,169330495365149),(300,2515206976177037316018260806860804),(301,8671014676764122488990),(310,1135017065582338117),(317,113262516986039),(318,68727597654101),(325,139104396075221),(326,66526158331924),(328,76773726363573865208463530),(338,104465954169001),(339,1477242805352472646),(342,13135540992945058021412),(345,17113669695),(347,64684541936387269961408664),(355,1387159818225623093),(356,574473699433001613256558190728),(359,1441220607819104301),(361,2292105426830165765949484571869188),(362,1477241706377764937),(364,128655344189503),(366,74962256325246108887744678),(369,855784546662342809),(375,130857655926981),(376,104584258671142469903155226),(387,14021128846211247677481),(392,960749067687612168435719602180),(393,68724040630308),(396,15906439365),(397,1135039063399309484),(400,1540282755446349903),(401,1540281106178695199),(403,188022327468054),(404,1441185969578876976),(405,188023938146383),(407,1040449725718479055),(409,1139527817807437977),(412,1135006073419169829),(416,1513254010252525640),(420,140203706138811),(424,222104436146215),(435,138554170122361),(436,140204713017557),(437,11438116332869899501590),(439,11438017255881013657687),(445,7859159751647963676825),(449,959367338091905177),(455,990910129817362633),(466,7464768567526741845257861458001926),(472,139652205445189),(473,633900262407252360865181335704),(475,1657386791521067049),(477,1144034166347636829),(478,1720503),(479,89469366124575816246558756),(480,1085496718316200105),(484,132506923622569),(486,186923084324941),(493,230284051237439880431824666628),(494,307037240588836579333829165060),(499,1139539913106489500),(500,9445818464107142906061),(502,1144030861974020187),(503,71939609626716073086083247),(510,17114718298),(514,1396163716931960851),(515,900828240054534324),(516,139650460000377),(517,1144030861974249563),(527,11438053309970087657527),(528,1148547113099542726),(533,9445872508400907493548),(535,140203773485214),(541,9445872508402115453085),(545,113812272791734),(560,118211594346649),(562,940945655644488522878473805828),(563,130857655845051),(565,139104932667561),(570,14430150837),(571,132507192090782),(572,140204713009335),(574,1040449724912754841),(575,132507192058014),(585,1058472920455176358),(586,129758144356522),(589,1144046262788341919),(592,9445881504604508881048),(594,77380661362287930776977560),(605,16711630906),(617,119857237680279),(618,1414162722144378906),(623,229256563744853),(627,563016479982395465),(628,1153054010053828780),(632,7859159752747676745881),(640,140203907727550),(642,14020088490508136546308),(652,213856219611140),(653,8389599285),(654,216055242866692),(656,218254266122244),(658,14794631044877875544068),(659,3383639),(661,3449209),(662,8120606725),(664,3547457),(665,3383611),(666,103366643761306),(668,14315015698961427202052),(669,14499483139698522718212),(670,14610163604140780027908),(673,14351918195407746891782),(674,70725038481830168810995740),(675,14610172612439680614406),(676,68723436609562),(677,3383643),(678,25502392379),(679,3416379),(681,3219733),(682,66524413337641),(685,3416411),(687,195718774595620),(691,544982288719847449),(693,3252519),(695,3350823),(699,130857387212871),(700,213858098962469),(704,3481929),(705,3449141),(707,66526158290964),(709,2547833),(711,3449143),(713,9298240007917838893258),(714,1044962121505898662),(715,68723503702036),(716,1139540462862295221),(717,1085498367852109980),(722,881438698402126525439001567260),(723,3252549),(725,14228070405),(729,8389042217),(731,66526628192329),(732,3449173),(735,130857723322555),(739,1297054836503805975),(740,77380144830941916288123055),(741,169328750534697),(742,3514649),(743,3416421),(744,3449189),(746,3187055),(751,66528037683280),(752,3481969),(753,14832083065),(754,186923151433805),(757,8117540287063797637321),(758,17114734827),(772,3416405),(774,918837140468826260),(775,129205368488123),(777,130307833176236),(779,132506722295983),(781,139101912670395),(789,7859128224800700661913),(798,11806479219253901189161),(800,968374537346662553),(802,1148520721666203814),(804,14430150834),(805,7859263338287885222045),(806,131955422748872),(807,16980517045),(808,1116993324109987880),(812,139102651064468),(816,131405465313438),(830,140204712829116),(850,130857655943335),(908,127558852591785),(911,14462598659850004201478),(913,127008023134409),(914,25502392373),(916,139104127639708),(918,66526762426390),(919,3383607),(923,1139541013624758459),(924,14228742341),(927,140203705983135),(928,186926976696405),(929,66524480446484),(930,3088741),(931,140204713058511),(932,8389599324),(935,130857655943355),(940,2531449),(941,14430150806),(944,1040432131384615062),(946,1414164371814653994),(948,66526628192324),(952,3416445),(953,1153061708514517182),(954,3481897),(955,8523251546600273944726),(956,169328750534692),(960,2629753),(962,139104396091548),(963,3416373),(966,1441184320042999840),(969,1531270607113986073),(970,1148521271623344282),(972,225328058917425861911772184580),(973,563000534983155732),(976,1387141124380139545),(977,140754602647735),(978,170430141227039),(980,139104396083420),(981,170428262178838),(982,1396163717200535577),(985,130857387475127),(988,202317723713577),(989,1540282755446136857),(990,66526628192276),(993,1414164371814653978),(994,1387155418031357977),(998,127008023158985),(999,202317723467817),(1001,837768498012176421),(1002,1477227412391010374),(1004,140754603040999),(1006,130857454854313),(1009,140204713058535),(1011,14094393527),(1012,68725651447881),(1019,170428262178854),(1022,112712626946228),(1023,16980353196),(1025,131957302050973),(1026,127006345191574),(1027,8523251547150365376681),(1029,1085498367852257482),(1030,1139515171880214698),(1033,17114316911),(1034,140203505017022),(1036,563012083210739753),(1037,25301065788),(1038,8389599292),(1039,170431751839791),(1040,8781690628811129479370),(1041,132507057873052),(1044,138552223965364),(1048,1387248334481612853),(1049,1153060607593382069),(1050,1441214007326769193),(1051,1657386792661942313),(1055,195717633581097),(1056,66524480446505),(1057,10920801280799883444249),(1059,1387155418434150429),(1060,1333126515751460900),(1061,8389599277),(1063,98966449619093),(1065,12101392913613734617113),(1068,8117535783464169840788),(1069,13624737989),(1073,8560329682882372378760),(1076,117661368910023),(1079,1441214007326769199),(1081,121510330073178),(1082,1085496718383702182),(1083,231451224612900),(1084,1387141674135920659),(1085,140203236384958),(1086,990910129817403588),(1087,120960709206212),(1088,208915598319661),(1089,140754603090107),(1090,1153051811500458189),(1091,117579473290159396143366150),(1095,139101912670389),(1101,210470662272342588258800156676),(1104,1333127614860410916),(1107,68723637977136),(1108,8389599291),(1111,1062978720179380399),(1112,20669964333),(1113,1657495094758400047),(1114,17114833086),(1115,140203773452446),(1116,1531399800871174173),(1117,186922681638989),(1118,17114833134),(1119,208915598581837),(1125,25503178877),(1127,140203705983159),(1129,13577938677308997992558),(1130,140204713058494),(1132,66528037683241),(1136,117658147291287),(1137,25502392365),(1140,140204713017564),(1141,9408879910273146044591),(1142,1148547113099509926),(1146,208915598630997),(1148,103915929665685),(1150,7896035226496384942232),(1152,2916357),(1153,11438116335072815579174),(1157,9445872506752915439797),(1158,16980517051),(1165,112162871140533),(1166,1040435979809628329),(1167,129758144315579),(1169,990909030104211609),(1172,14832804012),(1173,1441185969645805593),(1174,202317723590735),(1175,990909030104400020),(1178,2367765),(1181,17114734782),(1182,65893467783028445508092062),(1184,77380144857964063808143528),(1185,131407411994782),(1186,140203705950367),(1188,140201558532279),(1189,140754603008183),(1190,66498779337643686885818421),(1193,1144019320927740062),(1194,842270998262964375),(1197,139653816074427),(1198,1139540462862434491),(1200,1711499812279394416),(1201,139651869827258),(1203,1148531167496462510),(1204,140201558532283),(1213,1135009372893577279),(1215,1116991672023973949),(1218,11585118260682169860122),(1221,10805797016),(1222,8117540287063797244057),(1225,139650460467263),(1228,14094360757),(1229,139649251942449),(1230,1058448728716001444),(1235,968387181864665239),(1236,11438035285670671925303),(1239,126456320467065),(1242,66524413337620),(1244,1765429197884588056),(1246,138554573168797),(1257,127558852665510),(1258,127558852665547),(1261,1603410123626815524),(1264,127007486206135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc11182470ce9 0x1b8405086f903b2 0x11ac38b8045049e 0xe41d58021003a) (w 0xac49485ea803b 0xe604689428043 0x19f2022c1310c55 0x17432b40558c36)) (q (w 0x198a020c03f0082 0xf414f826f1276 0x1434441403d807e 0x1043c0803c807f) (w 0x10613781f0807b 0x179201ec03d00e1 0x6dc1f7406f87ae 0x1dca038c963051e))) (q (q (w 0x27621885c90356 0x18ea050c1cd0089 0x4431b40a380e6 0x1c62008c3790146) (w 0x18da052c4390582 0x32051c0a30b16 0x18c431980a3038e 0x19f2006c63b0022)) (q (w 0x10e412d401184be 0x2a601e85388147 0x14f2055c03d0a75 0xf400f40ad807a) (w 0x2be01e8524803f 0xbe006803d005d 0x30601e800d0a85 0x31e006803d0a8d)))) (q (q (q (w 0x38e006803d0e3d 0x1482072c00d0a31 0x3400040f3801a 0x41e006851c8003) (w 0x51e01e800d110d 0x3da0aac03d04b1 0x1e6207bc03d001a 0xf720aec00d007a)) (q (w 0xf41694163807a 0x341d2417b801a 0x3401e81a282fb 0x4be01e812e82ff) (w 0x62e006803d1135 0x65e01e800d03bd 0xc42049c03d0125 0xf41ed419d807a))) (q (q (w 0x2e006800a8347 0x36006803d01d1 0x2a201ec03d00ed 0xdbc371407781ca) (w 0x31e07980c681d3 0x22d4246848b12cd 0xe9c1bb41a9917a 0x6c615c88528357)) (q (w 0x6ce1a9814f0b29 0xef20dac4bd0089 0x263439441b78366 0x121c22a41b989d6) (w 0x77e09c87f683b3 0x7d613f82b70f29 0x7aa0fcc1c909e1 0xd4c42c42078262))))) (q (q (q (q (w 0x7460e888fc8417 0x229a00dc01b0061 0x1cc00e40318382 0x83426186f4841b) (w 0x11ec04e89408423 0xd1c17542138862 0x1d1420d4215857e 0x88e0938217898a)) (q (w 0x1da000c00106a1 0x134a03bc05900c2 0x7c2da40db81b6 0x50c4ce422d8682) (w 0x92609587c4848f 0x61e2278187096d 0xb12125c04b03e5 0x944054425993aa))) (q (q (w 0x96e19284e50182 0x210a130c0ab1371 0x704089825b034a 0x17bc3ba85e90ee2) (w 0x2ac2b1804f098a 0xf3c30e826b88ca 0x179c39785e90ee2 0xc1414f80cd059e)) (q (w 0x7043dc87cf064a 0x17bc2f085f30a62 0x18641354281898a 0x1f3c18283250502) (w 0xb3c066829f0f72 0x17842f487710382 0x14c42f3872f0bde 0xeea135c4c50be6)))) (q (q (q (w 0x17843dc826f1026 0x1aea140c4c50bde 0x1ada142c3cf119e 0x11bc1dd8285119e) (w 0x9ac121808f0f72 0x178429882810532 0x13140e085ef0be6 0x9ae1638362811f)) (q (w 0x3c614c80f10541 0x1cbc13c804f0535 0xa062f985310bce 0xa16106881d0de9) (w 0x1a22147c3d70155 0x1aca14bc67f0076 0x22f4358407380e6 0x1a84242868b0116))) (q (q (w 0x141c1f9890a853b 0xadc2a686b0856f 0xa763b886a1053a 0x205414180c30239) (w 0xfc27d8507137a 0xa76242803b053a 0x153422781790d41 0x1ac43b88485053a)) (q (w 0x13342f487d90a0e 0x1aac03986af0d52 0x126c19a866080e7 0x267214ec453089e) (w 0x34c03142bd83a6 0x3f4396406386c6 0x1bba161c08503e6 0x1bd2163c7030076)))))) (q (q (q (q (q (w 0xb3e01d820d1152 0x9fc1018807058d 0xc842ef42d18396 0x17bc2f0832b125a) (w 0x1be2169c5e70a4e 0xa14127869305a2 0x1dc42a686bb0cfe 0x83437a84c30bd2)) (q (w 0x93c0478748849f 0x23e10686f506b6 0x93e46a87471291 0x1be428980230de1) (w 0x1f0c02680ba8047 0x32c0c0854f044a 0xa6c2f4878703b6 0x8f410885f30a62))) (q (q (w 0x9bc45a86f8809b 0x17a404586f7009a 0x141c3d1404d8422 0x7c41db813c8177) (w 0x176c13c80ab0ade 0x22cc23881970bae 0x179c39785ef0bc2 0x132c40d825104a6)) (q (w 0x83437a861d0e92 0x1ee43e783250303 0x1bd426585ef0bc2 0x96c2534211841a) (w 0x7c414982790946 0x2ac2b48211027a 0x17842f3872f1166 0x9443a480d50bde)))) (q (q (q (w 0x132c2f4877109ca 0x84630e820d0dea 0x6042c9831f05f1 0xc141fe85df0de2) (w 0x12743a482110602 0x83437a86f909c2 0x84613c80e28303 0x8e212dc03f0df1)) (q (w 0x200c13440db81b6 0xd3c286821284d3 0x9e6283894a8427 0x12c08981070ac5) (w 0xa6c0ed8281012e 0x17cc29885e90f0e 0x12e2f3872f03e6 0xe8c03482b106ed))) (q (q (w 0x9ec0af4281804e 0x247c0bc844713c2 0x73c22e84bf0366 0x6ce2a686ba82bf) (w 0x13142f4877104b6 0x193c10686f50dee 0x1a9c1fe88ce84b7 0x1be400886f70302)) (q (w 0x4636a825b0de6 0xc54142c3a30941 0xadc23482670856 0xda40cc867d0a0e) (w 0x1aec16786f710e6 0x1b5437c825b0022 0xc54142840c8023 0x13435d805504c6))))) (q (q (q (q (w 0xfcc1b4867d0a0e 0x4434986d50df2 0x83428d86f4809b 0x13437b80110d26) (w 0x1360c086a68023 0x8e37b80230de5 0x17a43b8803f0365 0x1bd43798023098e)) (q (w 0x172011c6f9041a 0x3f41bf40559176 0x23c02640f981f2 0x1bba008c0110046) (w 0x1be428386f10fb2 0x1ffa008c0110dee 0x124c09b402382e2 0x1360e4814f02f2))) (q (q (w 0x1da402c800b02c5 0x22c415485670b0e 0x16042f487870b9e 0x932005c4c50bde) (w 0x23e26285e90f0e 0x3f639484ed0c95 0x161a0b8c0cb03b5 0x21240cb41818832)) (q (w 0xa4419a81368367 0x6be0d78453089e 0x1b0a00ec01d0e29 0x246c076424d8976) (w 0x48406d812281db 0x48e22580de81b7 0x8ca12dc03b0021 0xa164aa8263927a)))) (q (q (q (w 0x59a148c27f1009 0x4841318239007e 0x9fc100803b0522 0x8343834167839e) (w 0x3fc43d86fa8403 0x36c142811f020a 0x73c01d827f02ce 0xec1b382348077)) (q (w 0xee10081cf04fe 0x10fc00b83ad0591 0x3fe12c842481b7 0x1c4c36285550d0d) (w 0x4c40a04105841a 0x59e10684468283 0x19c211cc20d0dfd 0x83434d4259841a))) (q (q (w 0xa1610686dc84c7 0x1b32148c20d0dd1 0x8343894293841a 0xade106870c8553) (w 0x86a164c20d0d5d 0x834312421b841a 0xb461068684859f 0x87a16bc20d0a2d)) (q (w 0x83410e421f841a 0xb6e10682dc843b 0x86216ec20d0ca1 0x8344bf4219841a) (w 0xb8610683b285bf 0x57a01ec20d0079 0xf1c008415f841a 0xb961e18010841b))))))) (q (q (q (q (q (q (w 0xe3a173c5ab059d 0x14b416742e987f6 0x4561cf811485d7 0x4da17dc353065d) (w 0x10e40074137839e 0x8562188214801f 0x720e9c1d3048d 0x1c0974247898a)) (q (w 0x26004818a800f 0x8203bc00500ed 0x144c0c84021873e 0x62e0e781f4825f) (w 0x420c8c901020d 0xd5c00841f586aa 0xbd617a8010860b 0x42179c2f30021))) (q (q (w 0xf7c00842f785ee 0xc5e1f080108623 0x42190c3e30021 0x2fc008432f87ca) (w 0x2f605e8010817f 0xbfa008c3c50021 0xed417c42ff876a 0xbf61da82fc85f3)) (q (w 0x30a19ac3b506b1 0xed41ff40c3876a 0x4643c284ee866f 0x7ee0a781fa8687) (w 0x1f621a2c24b01e5 0x233c34543478a0e 0x17a42e7802d01ee 0x179c39785ef0bc2)))) (q (q (q (w 0xdfc07a82f086a3 0x16bc1a880e30806 0x1a34169801f0156 0x212c2a683d307aa) (w 0x12141a3869d0e92 0x156c3b886950c22 0x130c2f385270bd2 0x3d634b825b04c6)) (q (w 0xbec39f816f006d 0x5bc07a869082df 0x15341e7868d0d1e 0x12141a3869d0e92) (w 0x17a43b8869504b6 0x3d634b82630986 0x98c3f188a90d39 0x3d434c803f0d1a))) (q (q (w 0x76c13140f58d2a 0x36408f823683b7 0xaa06cc1e903ce 0xcda178c317065e) (w 0x7f2012c029004a 0xb92014c151134e 0xbdc172415185ea 0xcbe05e801083fb)) (q (w 0xbdc22643378056 0xd4605e816485ef 0xf604280830079 0x1a1aac1450925) (w 0xbda1abc41b030a 0x2f42cd42f7890e 0xd7e17a845286b3 0x166c3a7802705f1))))) (q (q (q (q (w 0xbf618682fc86c7 0x192108c2770421 0xc2c17240658496 0x42185c1f506ea) (w 0x7d4185830d909e 0x446088817a8617 0x721b3c14f03a1 0x540a643698e86)) (q (w 0x51421c81250852 0x172c09386890e06 0xabc30d86c70ef2 0x8ec1b4805306ee) (w 0x109a00ac787097a 0x51421c81250896 0x20fc38181270d12 0x173c00a84f70836))) (q (q (w 0x7438584c50bd2 0x12741cf83f3097a 0x5360da8332824b 0x6d4199c14303a1) (w 0x72425f81b586a6 0x6ae15781aa86d3 0x7b40f481310439 0xdbe0e683e700da)) (q (w 0x8040fb85070039 0x6ae03581aa86e7 0xdd61b6831909ed 0x1ac1d1831906ed) (w 0xe2633e870a86f3 0xe2427b837906dd 0x59c0db83be86df 0x7b40f481270406)))) (q (q (q (w 0x17bc3ba836f0392 0x1b41b98379099a 0xe2427b845707ce 0x1cbc07441b787e6) (w 0x7664f081d881d3 0xddc07e82a30445 0x6dc1b9839f0462 0xf9c03684f703ee)) (q (w 0x452036c3f30712 0xc7417f80330236 0xd2c0fa840d09da 0x994157839f0042) (w 0x8644783fb04ce 0xce36387ad0dd9 0x223c1fd81f502a1 0x19d401986b281fb))) (q (q (w 0x13342f3872f0067 0x97c1b98475022b 0x9c44d4411b80da 0xe3426685e70e5e) (w 0xc5435f840d00e6 0xdcc283822f03ee 0x1b444783fb04be 0x3f438540738236)) (q (w 0xaec200837c81fb 0x179c29386d10dda 0x43c088411b899a 0x19d408d82990536) (w 0x14c400180fd0e22 0x13342f885f30b9a 0x223c180823b06e6 0x3f4036410f80da)))))) (q (q (q (q (q (w 0xa540cb84a281fb 0x5ac05982288223 0x44415081bf02f6 0x9d4139802f0afa) (w 0x17a42a7811b0d8e 0x17cc29885ef0bc2 0x17340018711099a 0x43c07e84cd0be2)) (q (w 0x97c11d837308ea 0x193c036888f0602 0x53c090829c805f 0x193c22e81e303a2) (w 0xabc1cf802106ee 0x223c1fd802f05d2 0x8ba010c07300da 0xfec1338507094a))) (q (q (w 0x80c1b4402f911e 0x1b4017802080e7 0x4842ca87028043 0x216c0b3870b08a6) (w 0x5341bc83770f52 0x3740d5806b0746 0x223c1fd83730042 0xde4117402f80da)) (q (w 0xfec01081ab005e 0x1962010c06d111e 0xbe0fa83f3061a 0xcc1f9830b0c35) (w 0xcc0fa832e80db 0x179c39783f307ce 0x1c2c010802f098e 0x131c2f3872f00da)))) (q (q (q (w 0x1d0a017c021005e 0x26d4363406d8476 0x65c19f85de8167 0x1f408d827701ee) (w 0x1acc376813f1162 0x1a7c33a86d10e22 0x17842f487870b9e 0x179c293872f0bde)) (q (w 0xfcc1f380c5098e 0x376010870b005e 0x30402d83010151 0x46c03f82770c36) (w 0xcc09f88b100fa 0x1a7c33a86b30dda 0x17a43c3802f01ba 0xc2f385270e5e))) (q (q (w 0x8426385f10b9a 0x23e41a983748007 0xc32c838d0042 0x4ba001c01d07e6) (w 0x72017c353071a 0xc486802f022a 0x213c47c81648007 0xddc1518124805f)) (q (w 0xcc017837100b7 0x179c397869f0e22 0xe7c01083f3098a 0x1a7a019c70b0006) (w 0x1c2c01780b38166 0x84019865900a6 0xd3c2064033803a 0xc1cf80330a26))))) (q (q (q (q (w 0x216c48f400387e6 0x8ec3a1805306ee 0xfcc14083e70e52 0x24d403240338746) (w 0x1e343a180cb0b8e 0x264c36381f3047a 0x14c434f86b30066 0x13142f385f30e5e)) (q (w 0xc04a802106b6 0x101c1f340338e16 0xce019801c80cb 0x14c034806d07cd) (w 0x402036c3f301ae 0x5409283e70546 0x13142f4806d002b 0xfcc34f87110e16))) (q (q (w 0xcc00183a30042 0xd0c20b406d803a 0xcc0368513069e 0xe1f980030746) (w 0x66423488030949 0xc28383f311d2 0x66444284688067 0xe8c28383f311d2)) (q (w 0x3a2019c0030066 0x131420885e70746 0xd1c394873701c2 0x23a4283867d0066) (w 0x8e2019c3f30006 0xcc036c201068e 0xd4c03c40338006 0xa2c3f186fa80f3)))) (q (q (q (w 0xc28380790066 0x4dc0ec87028007 0x57c381403382f2 0xc03cc0330c36) (w 0x8f44a640dd8e16 0xfcc010869f0d8e 0x8405940e181ba 0x24ba07ec0dd01d3)) (q (w 0xf9c01380fd00a6 0x382013c70b07e6 0x37401387fd0562 0x6ec02e40278042) (w 0x41c05480e3067e 0x1e8411e887901ca 0x1b1c458811b00fa 0x18a438886d10cea))) (q (q (w 0x9c0fa81e50d3e 0x179c3c3852701ba 0x9e01084c30bd2 0x42438581b9123d) (w 0x9c1d1836d10b6 0x19438540dd87e6 0x35c1b6806901ba 0x9c1d183f30042)) (q (w 0x1a603c870a80cb 0xa940ff808700e1 0x1a2410481430e06 0x1a7c363823d1082) (w 0x9c03284bd00d2 0x9e00e80030042 0xe7c11880530165 0x8400180270fce)))))))) (q (q (q (q (q (q (q (w 0xbc02d4065803a 0x8434f87110e16 0x1941f98027073e 0x17a400a870a805f) (w 0xbc34f8711098a 0x9c1cf83f30042 0x1064092401580ca 0x1a7c38886c70ef2)) (q (w 0x9c26285e90f0e 0x7400a80650042 0x9e1a987e6802b 0x9c02980e90039) (w 0x5600180150cb2 0x5600a828b0e15 0x664474847904d1 0x54127867d0176))) (q (q (w 0xe01083f30006 0x561ac80bf08ed 0x21ba010c8690e9d 0x2d426a402784e6) (w 0x16e1228170805f 0x8d413d89e10419 0x1a618282e480cb 0x3bc39640718642)) (q (w 0x13c07140798806 0x4ec14f833d0126 0x1fdc0e08837008e 0x186c1a8802a809f) (w 0x21e0eb874f05ea 0x2ce1a0817b094d 0x83417a844912b9 0x12242438037017e)))) (q (q (q (w 0xef205dc321010e 0x2343bb40d7860a 0xa401b8057043e 0xaa014c489090e) (w 0x1c400882f5017a 0x65a02bc7ff060a 0x2ec1918071903e 0x179c293872f011b)) (q (w 0x130c2f7858105aa 0x2f637086ed0e06 0x37640f85d508e1 0x1a7c1e6808f033a) (w 0x18a40eb803500ae 0x1acc23780030dc2 0x173c35980bd00af 0x179c39785e90c12))) (q (q (w 0x130c2f7858105aa 0x27a05ec0030dc2 0x1f42018553033a 0x11c40cb85d70baa) (w 0xce12f8032813f 0x22c43c98261053d 0xb40dd80330d3e 0x18a405d83cd013e)) (q (w 0x179c29387870b9e 0x160416a85f30a62 0x34c37680bd0bde 0x17a430483b10336) (w 0x1b4400186e10986 0x97c02640e18e06 0x67402c80e4809b 0x3f602680e98d3e))))) (q (q (q (q (w 0x21c1e6828d01a6 0x17a430485cf0c52 0xc37084c308de 0xec405e80e10e06) (w 0x65a05ec6d10006 0x3860d386ed01f2 0x17541e6808f0339 0x13423880870d3e)) (q (w 0xc370862900ae 0x69c070870308de 0x18242e782d5017a 0x1cbc2f785810bd2) (w 0x1b4426185e70a4e 0x15e00183b10dc2 0x178408d832302f9 0x18242f385270bde))) (q (q (w 0x3a2043c4c30bd2 0xf3404386b30066 0x66c06987030176 0x18242e786290dda) (w 0xec437084c30bd2 0xd2019c0570006 0x97c0e585990246 0x1a7c072819c810f)) (q (w 0x18a4359824b010e 0x179c39785e90b9e 0xf2c069828d0986 0x3f400186e10b6e) (w 0x2ec1e6828d01a6 0x17a430485cf0c52 0xcc00186e10986 0xce00183b10da2)))) (q (q (q (w 0x2ec047c11b02f9 0x182437680d301f2 0x149c2f785e10bd2 0xec437084c30bce) (w 0x15e01980570006 0x173c314808701d1 0x34c14684c30bd2 0xc37085b70796)) (q (w 0x1340148466810f 0x2ec1e68087039e 0x1c0c019826f00ae 0x130c2f486090e16) (w 0xec437087110da2 0xb0c0cb40298006 0x59c2ca4033903e 0x2c34f814f040e))) (q (q (w 0x15e368862909c2 0xca434f83351331 0x15c1e6809f0376 0x18a416a80330d66) (w 0x1cbc2f785810b9e 0x17cc29885e70a4e 0x14c06986ed0d8e 0x17a430483b10336)) (q (w 0x1b4437087110986 0x18c0728550810f 0x130c2f486090016 0x92c161808f01a6) (w 0x17842f486090f5a 0x130c2f3872f0bde 0x6fc003400b81a6 0x173c46c84a30abe)))))) (q (q (q (q (q (w 0xf3406985ef0bc2 0x1b8426185e90c12 0xbc08d817a80c7 0x15c1e680630652) (w 0x14c043800b0d66 0x1384376819b01a6 0x17a42a786090c52 0x1b4426185f30a62)) (q (w 0xc1d886e10e22 0x204083400b8d8e 0x207c23881970bae 0x109a040c2d50f56) (w 0x21e0a7820702ce 0x1a7c194802f02f5 0xa340698053010e 0x20435980d7079a))) (q (q (w 0x1824314846f05aa 0x17bc2c085e90a9e 0x17cc29885e70e5e 0x1b8438886d10986) (w 0x2c36380030762 0x1ec07140818052 0x19d404981a1067a 0x89c11587d5054e)) (q (w 0xe1c05882b90732 0xc8418280110716 0x16042f4854f0c52 0x1eac03a87f70bde) (w 0x1ee26185e70e5e 0xa3412588b30001 0x1fdc03d83cd009e 0x17842f486090c52)))) (q (q (q (w 0x14c42f3872f0bde 0x10a2027c4c30be6 0x59c34486750362 0x1b440a782070c82) (w 0x6ec2bc822480f7 0xca411e8779033a 0x34c029807b0d3e 0x1acc06b83cd051a)) (q (w 0x18a40058081009e 0x153c3c386090b9e 0x14c42f785810bd2 0x1c4436884c30be6) (w 0x1b1c00183b10dc2 0x382005c7030052 0x149c2f7858105aa 0x13e37084c30bce))) (q (q (w 0x18c0ce811b0181 0x14c02b83cd009e 0x173c314819b01a6 0x1b4426185e90c12) (w 0xc1d886e10e22 0x1b1c13982751326 0x14c03d80e8809f 0x35c1e6828d01a6)) (q (w 0x18242e78629009e 0x130c2f785810bd2 0xc1d886e10da2 0x1c0c014800b1326) (w 0xd40bc80de8017 0xa60e5825f009a 0x7201ac1df084d 0x8c0d7400b8016))))) (q (q (q (q (w 0x8e0e5825f0b32 0x1c8a026c5b10165 0x234381404f860a 0xa7a02bc5270e5e) (w 0x552031c0f900f2 0x22e441a81bd0256 0x65c0d381a51092 0xf3434481c100c6)) (q (w 0x18a427080bb01ce 0x1c0c2378221003a 0x182419580570d66 0x149c2f787750bd2) (w 0x130c2f985310bce 0x15e00e86ed0dc2 0xd8401180610d3d 0x1b8406283d10e52))) (q (q (w 0x5f2011c0bb0006 0x28c4cd407985a6 0x1e400e80eb00c6 0x182400580bb0046) (w 0x149c2f785e10bd2 0x130c2f985310bce 0x7400187110dc2 0x1c2c00580570e06)) (q (w 0x8e00187110dda 0xce00e80330d65 0x240b1815d00a1 0x66c3de80990556) (w 0x7b410280530cea 0x6f411d812703ce 0x9c42488b9053e 0x18a413981a5033e)))) (q (q (q (w 0x17bc3ba86090bce 0x7240e085f30a62 0x17a43c385cb0d3e 0x2600e86e10986) (w 0x3c42eb80550125 0x704004819708e2 0x18a427080e70d12 0x17cc29885e90c12)) (q (w 0x179c293832b08de 0x7437686e10986 0x32c06787bc8013 0x1c0a028c2410542) (w 0x2c19580330012 0x130c2f385270e5e 0x7400187110dda 0xb0c0be40098d8e))) (q (q (w 0x744c986b31172 0x1a2448e87028067 0x14434f826f0382 0x740be88471172) (w 0x1a24051870280a3 0xcc02880eb11b2 0x17a43c386090016 0x179c39785ef0bc2)) (q (w 0x1b8426185f30a62 0x7400187110dda 0x1c2c01180090d8e 0x1c4437684c305a6) (w 0xb043d94009803a 0x10b423787b88047 0x1a2409588a10272 0xb0401480a50d3e))))))) (q (q (q (q (q (q (w 0x17bc3ba85e10e22 0x2c3858009098a 0xe40c440298e06 0xb0421640238046) (w 0x1d40c487028067 0x179c39786b30f56 0x1b1c0058009098a 0x8c38140298052)) (q (w 0x2c38580090052 0x22ec1164009803a 0x8e05f80108017 0xd341f48433030d) (w 0x5cc3ff84f50c36 0x11cc22b8513115e 0x1b1c418869e8053 0x13142f487870792))) (q (q (w 0x24385864f0052 0x67a004c01d0e06 0xbac30840138026 0xe600186d88053) (w 0x8dc028c2830185 0x13cc3ff818d101a 0x8bc283825b04be 0x14c416c829a80a7)) (q (w 0x104c08684c70be6 0x20cc27983150476 0x10ec029822f0796 0x156004864f0a0e) (w 0x92c45980fb018d 0x24b435582d90f56 0x142f0872f0e0a 0x131c3de85ef0bce)))) (q (q (q (w 0x10ec02986bf00aa 0x2401c864f0a0e 0x17419284a280af 0x57407281bf009a) (w 0xee406480b7016a 0x156c38285e1079a 0x17a42f780050c12 0x1542db84c70f7a)) (q (w 0x10ec02986bf00ae 0x96c01c864f0a0e 0x2dc00040058012 0x60138047044e) (w 0x157c37d800f0d95 0x7ac1e88740808f 0x1a0c0238127000e 0xf340ea87b9037e))) (q (q (w 0x178438284a304b6 0x17a42f785cf0c12 0x22f423786d90986 0x243278003000a) (w 0xe004850702c2 0xc8c169807102f9 0x17bc2f085e90c12 0x162f385270e5e)) (q (w 0x24100850702c1 0x87406c40038006 0x110c17c40078396 0x241a38038808f) (w 0x1aac030804a8073 0x8f426180290e86 0xc45a826f01ea 0xe41a380a70d7e))))) (q (q (q (q (w 0x12e37d80398012 0x8f413880010fed 0x17a42a786a90d7a 0x17cc29885e70e5e) (w 0x6a4264861f0dfa 0x3d412d804b0bda 0xe01c80030012 0xc23c82790df5)) (q (w 0xe004806d0012 0x2603b818103b9 0x1e1c30483cd1162 0xda01cc4c70bd2) (w 0xc140fe8011017e 0xb4c03884a28097 0x179c39785ef0bc2 0x14e3ac8248809b))) (q (q (w 0x9aa02ac0030e11 0x17a43c3860900be 0x1dc4271866f098e 0x1b8402a84c70bd2) (w 0x14c34440578d3e 0x1a7c02b86750792 0x14e0d6801d0dc2 0x11f4218847f0215)) (q (w 0x15428d869e80af 0x10c40a7887480bf 0xbdc16287b280c7 0x1ce440582b480db) (w 0x1c5a038c01705da 0x1e940bf40778006 0x1acc14b830700f3 0x149c44080490dda)))) (q (q (q (w 0x179c2e787710e5e 0xa4263827d0bd2 0x10c4239807080f7 0x1ec1a78053075a) (w 0x1dc34f805f00c6 0x1ad43e9855e80c7 0x208c40e823b06a2 0x173c23984df00da)) (q (w 0x22c1e084c90bd2 0x18c02f84c90bd2 0x1e2031c69f00ee 0x12437686b300de) (w 0x1dc439785271102 0x131c2f485e70c12 0x18c03b869f0052 0xec441f86888053))) (q (q (w 0xf2426485e90b9e 0x14c014805700be 0x1032014c6e10d3e 0x12e425981930c26) (w 0x17b421883ad069e 0xa2024c50d08f6 0x14e00e8029835a 0x14c02bc5ed0401)) (q (w 0x14e38180298052 0x14c2f680290df5 0xf64030879a8053 0x1bc004405384ae) (w 0x18243c387711102 0x1a7c03b84c70bd2 0x3d401c825a8013 0x146c36f40098012)))))) (q (q (q (q (q (w 0x2600180090d1e 0xe612a812d10ed 0x644155805906c9 0x14e029828f0156) (w 0xa4a02fc0090039 0xf3c07380638fd2 0x1b600182a904b6 0x3cc108855d0171)) (q (w 0x3943fb81f10152 0x22cc0308059027a 0xb4403682c903b6 0x80424282df0b66) (w 0x174416780530ad2 0x17842c785830b72 0xe42fc854b0c02 0x96c1e784e30bfe))) (q (q (w 0xa415b828500be 0xc00482a904c6 0x12ca004c0090472 0x1692014c34f0862) (w 0x68c3e74053859a 0x16627280d511c6 0x1d2202fc0030209 0x146c38b406187a6)) (q (w 0x1c22037c0030d3e 0x1c3c038c0030bda 0x3d203cc00300de 0x1e603c806f0a36) (w 0x59c15f89691029 0x228409c88ed084e 0xce4384848500be 0xc24e80f50d0e)))) (q (q (q (w 0x205402086b080bf 0xc47681390292 0x1ac4137841e8083 0x121421c80e7102a) (w 0x1d3c362407b8006 0x5a440a826f0eca 0x153c07a886908aa 0x20600184850bd2)) (q (w 0x71c03a897b06d5 0x1ec040875b02de 0x17c02a84850082 0x17bc3ba806f0012) (w 0x1e426285e70e5e 0xa0c40a40418006 0x8240c5405f8146 0x10203cc1490c8a))) (q (q (w 0x10603780f50a36 0x1ee001851b0e01 0x3d2040c42f0a05 0x106020806f00f6) (w 0x1a1a037c0030d89 0xc236407b8006 0x22e00186ea810f 0x1c02046c0030d9d)) (q (w 0xc387408f8006 0x26600186de8127 0x1ac204fc0030551 0xc16b40a38006) (w 0x2c60018626814f 0x240a059c0030b25 0xc18d40b58006 0x2ee00188d28173))))) (q (q (q (q (w 0x9b205ec0031051 0xc4de40bf8006 0xee001803a8183 0x92062c00312f5) (w 0x10400e40038006 0x36a012c04100ae 0xc140a840c7869e 0x32e18284608193)) (q (w 0xc1417880c9066d 0x33e02082388193 0x35e020801d038e 0x1e4126815d1309) (w 0x115418080bd02d2 0x39c43480390166 0x35c100848511da 0xb4400e825b059e))) (q (q (w 0x17fc06785b305ba 0x27c39285f90a66 0xe6020802504c6 0x44c09e809703dd) (w 0x16cc0c885630ad2 0x9c42c785d10b2e 0x9c2fc8533005e 0x14c43c6805b05be)) (q (w 0x1c942ff85830c06 0xb242a480b704c6 0x27c01282b70072 0xbe020801d04b6) (w 0x1074211821b0035 0x5bc45b83850112 0x1d6c3e6838d05f6 0xe400e80cf06a6)))) (q (q (q (w 0x27c2d982d10012 0xbc1268263004a 0x6ec01e40098082 0x25a414c81f3063e) (w 0x804242850304de 0xbc12680090522 0x17fc301858f0a62 0xadc04f82df0e4a)) (q (w 0xb24067801d004a 0x2602082630072 0x4c4004401b83aa 0xbe2048076804b) (w 0x104a01cc2751255 0x9f435b403d9316 0x17a43b880418a9a 0x26bc047405b8992))) (q (q (w 0x22613e86da80f3 0x25e00482030665 0x7340c786170389 0x2ce004806b0862) (w 0x13942ff852b048d 0x24a420740b78476 0xdea05ec117073e 0x2f40048133016e)) (q (w 0x73405984b508fe 0x2ce004834f0862 0x2449481ab0055 0x83c00b8862816f) (w 0xb8205ec0090862 0x13a414481030c26 0x3c02485010326 0x27405280290972))))))))) (q (q (q (q (q (q (q (w 0x17b423d850d0426 0x1e4218834f0812 0x12143ee40298012 0xc3c02340498872) (w 0x1084090844f102a 0x96c16081c70066 0xafc0a54033890a 0x12140fc87b30122)) (q (w 0x251402080478012 0x17a43b884e50476 0xcc242825b098a 0x21a020c0790812) (w 0x4cc2278455061e 0x139411d8219023e 0x13142f48771039a 0x1e424280290092))) (q (q (w 0x16c00480410812 0xa60e1840904b6 0x1ada020c25b0811 0x1022024c6b509ce) (w 0xbbc43f405b8bda 0x1262a68048810f 0x138c1e58041010e 0xa426285e90ee2)) (q (w 0x21e2048079090a 0x3da039c0730011 0x212c16986a10646 0x1cbc2f785e10d72) (w 0xf4c1ea85e70a4e 0x2584043804109c6 0x13142f485cf0ee2 0x1dc4039854d00b6)))) (q (q (q (w 0x1a92048c4c50bd2 0x59c213809d81fe 0x121402d80290122 0x124043840900f2) (w 0x10426285e90ee2 0x84a014c1c30052 0x65a020c009001e 0xc9413a804984e6)) (q (w 0x1544a2804680b7 0x8ec11f800b0132 0xc9402d8299019a 0x2ec0e087cf08de) (w 0x14c40e380410126 0x17bc2f986090bc2 0x3c03d84c50bd2 0x2e00480b10596))) (q (q (w 0x3e448e80490175 0x149c2f785e104de 0x1c404982d30bce 0x2426281c70116) (w 0x22dc2bb8380801f 0x24743b0828700ea 0x44a020c0090292 0x11c401681a51086)) (q (w 0x2bc00f85650bb6 0x90411f829f067e 0x2ec41a81c10f9e 0xb4c007804100f6) (w 0x71c04580710126 0x17843ba85270a62 0x13142f785e70be6 0x2e058800b011a))))) (q (q (q (q (w 0x3e0148071005d 0x1e4017803300a9 0x9bc40a401f8052 0xb62428439083e) (w 0x1eac0e080850099 0x22c02a802d00f6 0xbc00580a3003e 0x179c397806f00f2)) (q (w 0xa40078093098a 0x2b41a2828c803f 0xae43ad82a70132 0x44768241047e) (w 0x153c12d80b100aa 0x14c42f785810bd2 0x1eac03a81390be6 0x24c26285e70e5e))) (q (q (w 0x2d4062800b0146 0x179c397806f0016 0x3c262801f011a 0x603c8029005e) (w 0xae4459800d06f9 0x4e404188ed01e6 0x22c02a80b50f56 0x178439785270002)) (q (w 0x24c26285ef0bce 0x1e400580a3001e 0x96c014806f0162 0xbcc1064001805e) (w 0x11641af400b862e 0x360bc81651236 0x3e004813103a5 0x3600480150019)))) (q (q (q (w 0x32400a800b018d 0x4d4033802b017a 0x2421f820f002e 0x2c05e86fa8017) (w 0xd740c0400b8002 0x207406a835713b6 0x5636c801b07ae 0x17a42e7877109c6)) (q (w 0x72c02281530986 0x2c0048001001a 0x72c022840b00ee 0x2e03b80090002) (w 0x5e000800d0e15 0x7e40ca825d016d 0x420580090706 0x47c0ac401f802e))) (q (q (w 0x72c0d5891b0c1a 0x2ca014c00900d6 0x10c4014892902ea 0x2c00f80010396) (w 0x102c381800900d6 0xa8c189400b802e 0x65411d892906ee 0xe8c1c181f9024e)) (q (w 0x248a00bc00900d6 0x7e004831103ea 0xddc42d831912b5 0x403583a31196) (w 0x2c26285e90ee2 0x9f4006400b8012 0x400586e10e16 0xfc000400b80ee)))))) (q (q (q (q (q (w 0x22005c00b0053 0x814004402d841e 0xce1018008805f 0x22020c1330011) (w 0x72c004404783c2 0x1360f380088093 0x2202dc1c90011 0x10c004406780d6)) (q (w 0x1ae48d80088087 0x22037c01b02a9 0xb8c00440718432 0x1e6076800880eb) (w 0x22041c1cd0011 0x2840044045808a 0x21e1bd8008810b 0x22046c1410011))) (q (q (w 0x6c1ab4091836a 0x1e00380088037 0x2602481f5097d 0x28603385e30415) (w 0x254c38580410579 0xac01b816d0466 0x464184832d00d6 0x1a40118411081a)) (q (w 0x41cc80490796 0x32c12d80a7060a 0x1b5a011c7490016 0x284015c749079e) (w 0x9402640418046 0x17a43b884e50476 0xb400080490996 0x1cfc0b3810a805b)))) (q (q (q (w 0xc94282846f0596 0x1dc42f087cf0f72 0x186436d86e10cf6 0x13141e785e90bde) (w 0x8c020802d0e92 0x8e00580010142 0x1c42016c00b0111 0xac16340418016)) (q (w 0x8ec1118086809b 0x17a4151877109ca 0x1d241e584c506ee 0xe8c03380010092) (w 0x9fc03a808080cf 0x19c026406b8076 0x96c007870a809b 0x96c02040758002))) (q (q (w 0x7c12d86e08083 0x1cbc16180f68103 0x212c16985cf0bc2 0x17bc2f383d707b2) (w 0x1bb426187490bd2 0x8c02080810d66 0x16203ac07504b6 0x17a42f787710bc2)) (q (w 0x186433d84c50e92 0x1660208075003e 0x1414165816703f5 0x17a402e82d30ee2) (w 0x1bb431482470382 0x2c0248041052e 0xbc03a825b0046 0x372026c001009a))))) (q (q (q (q (w 0x94446c80a90656 0xa5c35986ed07b2 0x1643a484e5117e 0x1cbc3b8825b0082) (w 0x18240ab85e70a4e 0x1d402684c50bd2 0x16fa00fc023003e 0x5c2054041890a)) (q (w 0x5e00f800100d6 0x7c011827d0da5 0x39409e84048047 0x1cbc2f785e11166) (w 0xdfa026c4cb0bce 0xa7c08980ef0806 0x7043e783250422 0x178404a804d0f72))) (q (q (w 0x14c42f385270bde 0x15ac05580a90be6 0x9440578565015a 0x132c2f4877109ca) (w 0xf54173802d00c2 0x9f400b86a30e92 0x5e00f80670046 0x7e00080490089)) (q (w 0x1da011c06b00ed 0x11600b802d84b6 0x8e00b80230001 0xd22026c01700ed) (w 0x23c02a848506aa 0x13600b8001009a 0x17c05f80d30009 0x1dc00f809900aa)))) (q (q (q (w 0x114026808b011e 0x131405180930002 0x1600580170046 0x88441a80cd00dd) (w 0x24c0e080b10002 0x125200fc0170016 0xc17e80b902f2 0x103c04782fb1042)) (q (w 0x9bc4b4829f021a 0xb403b83990a06 0x2c04981c10002 0x14a001c33b002e) (w 0x49c10b815b0606 0x1dd4024835b010e 0xacc41a823b019a 0x7042e780770002))) (q (q (w 0x178405d87cf064a 0x17cc29885e90bde 0x24c002807b098a 0x6ca016c00b002e) (w 0xf34191801f0252 0x96c159802d0132 0xc94001808b00ee 0x1ec05d87cf08de)) (q (w 0x1dd42938531000a 0x179c2f986090bc2 0x24c26285e90bde 0x5c01180a30016) (w 0x1600680008007 0x2e00d82a310f9 0x3602581770119 0x5e1e580010092))))))) (q (q (q (q (q (q (w 0x54c00b83d30015 0x139406a85cf06a6 0xf2c26285e90ee2 0x2005c6fb0e92) (w 0x3c00040098012 0x1f4425817e802f 0x1cbc371866d0d52 0xf541e985e70a4e)) (q (w 0x131430f825b0e92 0x2c000800f0006 0x32005c6fb0e06 0x402484e30796) (w 0x23d426285e90ee2 0x1b8426285e90ee2 0x2a2007c00b001b 0xc9c40e8251028e))) (q (q (w 0xf5c00b86b300fe 0x1bb437080d10e92 0x1cbc293861f0cea 0x17a42f386090ee2) (w 0x2c001800f0986 0x2c36b400f8df6 0x2e007825b04fa 0x1e2007c1f50085)) (q (w 0xa4381401788b2 0x1c413f860e803f 0xb2c1df40238092 0x94405685a7055a) (w 0x8ec01181270006 0x1d2427283d307aa 0x173c3b887750c3e 0xd6c26185e90bde)))) (q (q (q (w 0x4381825b0016 0x1c0c12d802b003e 0x7e1e4800b8df6 0x11cc1cf821506c5) (w 0x192401087b28047 0x16fc00040218092 0x8c010821d002e 0xc007801f0032)) (q (w 0x3e000800b08e6 0x1c2c007840b0009 0xcc04887e6800b 0xb4c03e80f6801f) (w 0x94433a86ed0d66 0xf541e984e50e22 0x1dc42f0872f0a4e 0x17bc2f387490b9e))) (q (q (w 0xc00784c50bd2 0x40248649000a 0x11c09b400f8012 0x53c1b381d9057a) (w 0x124324800302f2 0x6cc0c140178002 0xb4c03e817f030a 0x1dd43978527103a)) (q (w 0xf541e987710bc2 0x1acc2f485ef0bce 0x18a433a86ed0e22 0x5c26287490d12) (w 0x1243248009001e 0x1400580030002 0x3600680098e16 0x138c2e7804f0029))))) (q (q (q (q (w 0x2426185e90ee2 0x3427183ed0016 0x2426185e90ee2 0xc04b400d82a6) (w 0x940a2899c801f 0x400580158092 0xb4c12880f6802f 0x1bb438886b30136)) (q (w 0xf5c00d835d0cea 0x17bc2f085cf0db2 0x17c42e685270e5e 0x3400785e702a6) (w 0x5c27284e301aa 0x130c2f48771000a 0x1b62006c0030012 0x29c01e400f879e))) (q (q (w 0x1a43268011002f 0xf2c0018305009e 0x6602480648023 0x104413d833105b5) (w 0x23844c58805002e 0xc053814f0032 0x1c00880010796 0x139411d800d0002)) (q (w 0x17a43b884e3000a 0xc00580090986 0x17a43b884e307da 0xa4002c0090986) (w 0x119c028811c800f 0x96c02084850182 0x22cc20185448013 0x1aac3dd82d304a2)))) (q (q (q (w 0x178437287050cde 0x179c293872f0bde 0xf4c40e80d5098a 0xc3a4864904b6) (w 0x1400380090076 0x3600080490016 0x1192008c0150001 0x1ee419284710026)) (q (w 0x175c008867b0f9e 0x1dc42f087750156 0x2074129825100c2 0x19ac36d85e90bde) (w 0x96c13e84c30c32 0xc005800d000a 0x3c3a44003800e 0x1412d800d0006))) (q (q (w 0xfc002c0770007 0xc04740078002 0x1400480548017 0xc00080070016) (w 0x72001c09f0003 0x411c40058002 0x402b8004800f 0x2c00082b68017)) (q (w 0xa440418648801b 0x15342ff858f0f5a 0x1cc164808504b2 0xd2007c0030002) (w 0x121403682c90872 0x18c0038001000a 0xf3c27185ff0b1e 0x96c126800f050a)))))) (q (q (q (w 0x240018001000a 0x260058007000a 0x23ac01b82bf0f65 0x12144a2805b005e) (w 0x9c0cb400f800e 0xb2400782590072 0x14c43e7863d064a 0x206430086030bc2)) (q (w 0x24168854d0486 0x4006824d000a 0x71c04e400f8006 0x180c298863d0592) (w 0x3c0b384270a9a 0x121400482d1049a 0xc0008007000a 0x12007c00b001a))) (q (q (w 0x30a008c007102a 0x48422785350182 0x8ec141848504b6 0x44137800f0062) (w 0x2c002800905a2 0xc00680070002 0x274c15f81668007 0x444b4800311da)) (q (w 0x2c0048005001e 0x41004003800e 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  intro h28 h32 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h81 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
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
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1374 u123 123),Z2393,Z3877⟩,⟨Z486,Z1575,Z2840,(R Z4042 u51 51)⟩,⟨(R u71 Z717 71),Z1905,(R (R Z3261 u111 111) u125 125),(R Z4156 u51 51)⟩,⟨(R u6 Z1069 6),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3564,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 Z271 70),Z1428,Z2630,(R Z3929 u53 53)⟩,⟨Z559,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R (R Z2880 u52 52) u54 54) u64 64),Z4063⟩,⟨(R u81 (R u65 Z830 65) 81),(R u7 Z1965 7),Z3321,(R u81 (R u65 Z830 65) 81)⟩,⟨(R u7 Z1122 7),(R u112 Z2261 112),Z3619,(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1484 32),Z2693,Z3986⟩,⟨(R (R Z627 u69 69) u73 73),Z1780,Z3052,Z4086⟩,⟨(R u81 Z925 81),(R Z2033 u48 48),Z3380,(R u81 Z925 81)⟩,⟨(R u32 Z1181 32),Z2320,Z3733,(R u32 Z1181 32)⟩⟩,⟨⟨Z440,Z1516,Z2793,Z4012⟩,⟨(R u70 Z673 70),Z1839,Z3158,(R Z4122 u63 63)⟩,⟨Z1000,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3469,Z1000⟩,⟨Z1306,(R u112 Z2357 112),Z3829,Z1306⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1409,(R u112 Z2473 112),Z3899⟩,⟨Z507,(R Z1581 u96 96),Z2845,(R Z4047 u63 63)⟩,⟨(R u71 Z729 71),(R u70 Z1935 70),Z3295,(R Z4160 u53 53)⟩,⟨(R u70 Z1089 70),(R (R Z2221 u111 111) u123 123),Z3570,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1453 u25 25) u61 61),(R (R Z2644 u113 113) u123 123),(R Z3937 u63 63)⟩,⟨Z575,(R u50 Z1707 50),Z2887,(R Z4071 u51 51)⟩,⟨(R u50 Z858 50),(R u7 Z1977 7),Z3331,(R u50 Z858 50)⟩,⟨(R u71 Z1139 71),Z2265,Z3654,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1490,Z2729,Z3994⟩,⟨(R u6 Z638 6),(R (R Z1798 u67 67) u97 97),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4107 u51 51)⟩,⟨Z933,(R u112 Z2045 112),Z3386,Z933⟩,⟨(R u121 Z1246 121),(R (R Z2328 u111 111) u125 125),Z3750,(R u121 Z1246 121)⟩⟩,⟨⟨Z460,(R Z1528 u96 96),(R Z2802 u114 114),Z4018⟩,⟨(R u70 Z679 70),Z1849,(R (R (R Z3184 u54 54) u58 58) u64 64),Z4129⟩,⟨Z1004,Z2150,Z3500,Z1004⟩,⟨(R Z1318 u122 122),Z2361,Z3859,(R Z1318 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1416,(R u112 (R Z2484 u111 111) 112),Z3907⟩,⟨(R (R Z522 u67 67) u73 73),(R Z1585 u96 96),Z2850,Z4053⟩,⟨(R u32 Z751 32),(R u70 Z1944 70),(R u112 Z3302 112),(R Z4164 u63 63)⟩,⟨(R u70 Z1097 70),Z2252,Z3589,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 Z311 71),Z1468,Z2679,Z3959⟩,⟨Z580,(R (R (R Z1742 u66 66) u97 97) u114 114),Z2897,Z4075⟩,⟨(R u81 Z873 81),(R u71 Z1994 71),Z3339,(R u81 Z873 81)⟩,⟨(R u71 Z1152 71),Z2269,Z3689,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R u32 Z1496 32),(R Z2750 u125 125),(R Z4004 u51 51)⟩,⟨(R u6 Z650 6),(R (R Z1823 u44 44) u52 52),Z3096,(R Z4112 u63 63)⟩,⟨Z942,Z2060,Z3412,Z942⟩,⟨(R u121 (R u81 Z1257 81) 121),Z2336,Z3778,(R u121 (R u81 Z1257 81) 121)⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R u32 Z1535 32),(R (R (R Z2832 u51 51) u53 53) u63 63),Z4029⟩,⟨(R u7 Z694 7),(R (R (R Z1875 u5 5) u33 33) u53 53),(R (R Z3206 u122 122) u125 125),(R Z4135 u53 53)⟩,⟨Z1039,(R Z2166 u122 122),Z3509,Z1039⟩,⟨(R (R (R Z1344 u25 25) u28 28) u59 59),(R u112 Z2366 112),Z3863,(R (R (R Z1344 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z1423 u96 96),(R u50 (R u49 Z2551 49) 50),Z3917⟩,⟨Z532,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2856,Z4059⟩,⟨(R u112 Z778 112),(R u70 Z1950 70),Z3317,(R u112 Z778 112)⟩,⟨(R u70 Z1103 70),(R u112 Z2256 112),Z3602,(R u70 Z1103 70)⟩⟩,⟨⟨Z315,(R Z1480 u125 125),Z2683,Z3975⟩,⟨(R Z601 u5 5),Z1746,Z2910,Z4080⟩,⟨Z898,(R Z2005 u111 111),Z3372,Z898⟩,⟨(R u32 Z1168 32),(R (R Z2299 u41 41) u61 61),Z3710,(R u32 Z1168 32)⟩⟩,⟨⟨Z431,Z1506,Z2782,Z4008⟩,⟨(R u70 Z664 70),Z1829,(R (R Z3100 u122 122) u123 123),(R Z4118 u53 53)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2112 u73 73) u97 97),Z3437,(R (R Z976 u28 28) u52 52)⟩,⟨(R (R (R Z1291 u25 25) u28 28) u58 58),Z2348,Z3823,(R (R (R Z1291 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z478,(R u32 Z1540 32),Z2836,Z4034⟩,⟨(R u7 Z703 7),(R (R Z1900 u69 69) u97 97),Z3246,(R Z4139 u63 63)⟩,⟨(R u81 Z1048 81),Z2170,Z3517,(R u81 Z1048 81)⟩,⟨Z1354,(R u112 Z2371 112),Z3873,Z1354⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1403,Z2395,Z3879⟩,⟨Z490,Z1576,Z2841,(R Z4043 u53 53)⟩,⟨(R u71 Z720 71),(R u6 Z1918 6),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z4157 u51 51) u63 63)⟩,⟨(R u6 Z1071 6),Z2198,Z3566,(R u6 Z1071 6)⟩⟩,⟨⟨(R u70 Z273 70),(R Z1449 u25 25),Z2639,Z3931⟩,⟨Z564,Z1693,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4066⟩,⟨(R u81 (R u65 Z832 65) 81),(R u7 Z1967 7),Z3323,(R u81 (R u65 Z832 65) 81)⟩,⟨(R u7 Z1127 7),(R u112 Z2262 112),Z3620,(R u7 Z1127 7)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1485 32),(R Z2694 u114 114),Z3987⟩,⟨(R (R Z628 u69 69) u73 73),Z1789,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4087⟩,⟨(R u81 Z926 81),(R u112 Z2039 112),Z3382,(R u81 Z926 81)⟩,⟨Z1202,(R (R Z2323 u111 111) u125 125),Z3735,Z1202⟩⟩,⟨⟨Z442,Z1517,Z2794,(R Z4013 u63 63)⟩,⟨(R u70 Z674 70),Z1842,(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),(R Z4126 u51 51)⟩,⟨Z1001,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3470,Z1001⟩,⟨Z1307,(R u112 Z2358 112),Z3830,Z1307⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1410,(R u112 Z2474 112),Z3900⟩,⟨Z510,(R Z1582 u96 96),Z2846,Z4048⟩,⟨(R Z735 u111 111),(R u70 Z1938 70),(R u112 Z3296 112),(R (R Z4161 u53 53) u63 63)⟩,⟨(R u70 Z1091 70),(R (R Z2222 u111 111) u123 123),Z3572,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R Z1454 u25 25) u61 61),(R Z2645 u123 123),Z3940⟩,⟨Z577,(R u50 Z1710 50),Z2888,(R Z4072 u53 53)⟩,⟨(R u50 Z860 50),(R u7 Z1978 7),Z3333,(R u50 Z860 50)⟩,⟨(R u71 Z1144 71),(R u112 Z2266 112),Z3656,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z370 1),(R u32 Z1492 32),Z2730,Z3995⟩,⟨(R u6 Z644 6),Z1799,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),(R Z4108 u53 53)⟩,⟨(R u81 Z935 81),(R u112 Z2048 112),Z3388,(R u81 Z935 81)⟩,⟨(R u121 Z1249 121),Z2329,Z3756,(R u121 Z1249 121)⟩⟩,⟨⟨Z463,(R Z1531 u96 96),(R Z2804 u114 114),Z4021⟩,⟨Z686,Z1850,Z3198,Z4130⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),Z2161,Z3501,(R (R (R Z1027 u5 5) u17 17) u53 53)⟩,⟨(R Z1319 u122 122),Z2362,Z3860,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨Z161,Z1417,(R u112 (R Z2485 u111 111) 112),Z3909⟩,⟨(R (R Z524 u67 67) u73 73),(R u32 Z1589 32),Z2853,Z4054⟩,⟨(R Z761 u48 48),(R u70 Z1946 70),(R u112 Z3304 112),Z4165⟩,⟨(R u70 Z1099 70),Z2253,Z3591,(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1476 u125 125),Z2680,(R Z3967 u51 51)⟩,⟨Z590,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2906,(R Z4076 u63 63)⟩,⟨(R u81 Z876 81),(R u71 Z1997 71),Z3341,(R u81 Z876 81)⟩,⟨(R u71 Z1153 71),Z2273,Z3690,(R u71 Z1153 71)⟩⟩,⟨⟨Z421,(R u32 Z1497 32),(R (R Z2751 u113 113) u125 125),(R Z4005 u53 53)⟩,⟨(R u6 Z651 6),(R (R Z1824 u44 44) u52 52),Z3097,Z4113⟩,⟨Z951,(R u121 Z2093 121),Z3413,Z951⟩,⟨(R u121 (R u81 Z1260 81) 121),Z2337,Z3783,(R u121 (R u81 Z1260 81) 121)⟩⟩,⟨⟨(R (R Z472 u66 66) u73 73),(R u32 Z1536 32),Z2833,Z4030⟩,⟨(R u7 Z695 7),Z1880,(R (R Z3207 u122 122) u125 125),Z4136⟩,⟨(R u81 Z1041 81),(R Z2167 u122 122),Z3510,(R u81 Z1041 81)⟩,⟨(R (R (R Z1345 u25 25) u28 28) u59 59),(R u112 Z2367 112),Z3864,(R (R (R Z1345 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z1424 u96 96),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3919⟩,⟨(R (R Z550 u28 28) u44 44),(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2857,Z4060⟩,⟨(R Z786 u96 96),(R u70 Z1951 70),Z3318,(R Z786 u96 96)⟩,⟨Z1110,Z2257,Z3613,Z1110⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1481,Z2690,(R Z3977 u63 63)⟩,⟨(R Z602 u5 5),Z1751,Z2911,Z4081⟩,⟨Z903,Z2011,Z3373,Z903⟩,⟨(R u32 Z1172 32),(R (R Z2301 u41 41) u61 61),Z3713,(R u32 Z1172 32)⟩⟩,⟨⟨Z433,Z1512,Z2783,Z4009⟩,⟨(R u70 Z667 70),Z1831,(R (R Z3101 u122 122) u123 123),Z4119⟩,⟨(R (R Z977 u28 28) u52 52),Z2117,Z3439,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R (R Z1292 u25 25) u28 28) u58 58),(R Z2351 u48 48),Z3825,(R (R (R Z1292 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z480,Z1571,Z2837,Z4037⟩,⟨(R u7 Z704 7),(R (R Z1901 u69 69) u97 97),(R (R (R Z3258 u111 111) u123 123) u125 125),(R (R Z4153 u51 51) u53 53)⟩,⟨Z1057,Z2188,Z3522,Z1057⟩,⟨(R Z1370 u123 123),Z2372,Z3874,(R Z1370 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1404,(R (R Z2406 u48 48) u63 63),Z3881⟩,⟨Z493,Z1578,Z2843,Z4045⟩,⟨(R u71 Z723 71),(R u6 Z1920 6),Z3292,(R Z4158 u53 53)⟩,⟨(R u6 Z1074 6),(R (R Z2217 u111 111) u123 123),Z3568,(R u6 Z1074 6)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1450 u25 25) u61 61),(R (R Z2641 u113 113) u123 123),Z3933⟩,⟨Z565,Z1704,(R (R Z2884 u52 52) u64 64),Z4067⟩,⟨(R (R u81 Z840 81) u113 113),(R u7 Z1968 7),Z3325,(R (R u81 Z840 81) u113 113)⟩,⟨(R u7 Z1129 7),Z2263,Z3633,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1487,(R Z2696 u114 114),Z3988⟩,⟨Z633,(R (R Z1794 u67 67) u97 97),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4088⟩,⟨(R u81 Z928 81),(R u112 Z2042 112),Z3384,(R u81 Z928 81)⟩,⟨(R Z1210 u96 96),(R (R Z2325 u111 111) u125 125),Z3746,(R Z1210 u96 96)⟩⟩,⟨⟨Z443,Z1525,(R Z2800 u114 114),(R Z4014 u63 63)⟩,⟨(R u70 Z676 70),Z1844,(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),(R Z4127 u53 53)⟩,⟨Z1002,(R (R Z2142 u41 41) u58 58),Z3472,Z1002⟩,⟨Z1312,(R u112 Z2359 112),Z3854,Z1312⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1411,(R u112 (R Z2482 u111 111) 112),Z3903⟩,⟨Z519,(R Z1583 u96 96),Z2847,Z4049⟩,⟨Z739,(R u70 Z1940 70),(R u112 Z3298 112),Z4162⟩,⟨(R u70 Z1093 70),(R u112 Z2250 112),Z3574,(R u70 Z1093 70)⟩⟩,⟨⟨(R u7 Z295 7),Z1457,(R (R Z2646 u113 113) u123 123),Z3949⟩,⟨Z578,(R Z1715 u33 33),Z2890,Z4073⟩,⟨(R u50 Z863 50),(R u71 Z1988 71),Z3335,(R u50 Z863 50)⟩,⟨(R u71 Z1146 71),(R u112 Z2267 112),Z3658,(R u71 Z1146 71)⟩⟩,⟨⟨(R u1 Z373 1),(R u32 Z1493 32),(R (R Z2747 u113 113) u125 125),Z3996⟩,⟨(R u6 Z647 6),Z1812,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4110⟩,⟨(R u81 Z937 81),(R u112 Z2051 112),Z3390,(R u81 Z937 81)⟩,⟨(R u121 (R u81 Z1251 81) 121),Z2334,Z3763,(R u121 (R u81 Z1251 81) 121)⟩⟩,⟨⟨Z466,(R Z1533 u96 96),(R Z2805 u114 114),(R Z4026 u51 51)⟩,⟨(R u7 Z688 7),Z1851,Z3199,(R Z4131 u63 63)⟩,⟨Z1032,(R Z2164 u122 122),Z3505,Z1032⟩,⟨(R Z1320 u122 122),Z2363,Z3861,(R Z1320 u122 122)⟩⟩⟩,⟨⟨⟨Z162,Z1421,(R u112 (R Z2486 u111 111) 112),Z3911⟩,⟨Z527,(R u32 Z1595 32),Z2854,(R Z4057 u51 51)⟩,⟨(R u112 Z769 112),(R u70 Z1947 70),(R u112 Z3307 112),(R Z4166 u63 63)⟩,⟨(R u70 Z1100 70),(R u112 Z2254 112),Z3593,(R u70 Z1100 70)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1477 u125 125),Z2681,(R Z3969 u53 53)⟩,⟨Z596,(R (R (R Z1744 u66 66) u97 97) u114 114),Z2908,Z4078⟩,⟨Z882,(R u71 Z2000 71),Z3352,Z882⟩,⟨(R u71 Z1155 71),Z2276,Z3696,(R u71 Z1155 71)⟩⟩,⟨⟨Z424,Z1499,(R (R Z2752 u113 113) u125 125),(R Z4006 u53 53)⟩,⟨(R u6 Z653 6),(R (R Z1825 u44 44) u52 52),Z3098,Z4114⟩,⟨(R (R Z973 u28 28) u52 52),(R u121 Z2096 121),Z3417,(R (R Z973 u28 28) u52 52)⟩,⟨Z1269,Z2339,Z3818,Z1269⟩⟩,⟨⟨Z474,(R u32 Z1537 32),Z2834,(R Z4031 u63 63)⟩,⟨(R u7 Z697 7),Z1886,(R Z3208 u125 125),Z4137⟩,⟨(R u81 Z1043 81),(R Z2168 u122 122),Z3512,(R u81 Z1043 81)⟩,⟨(R (R (R Z1346 u25 25) u28 28) u59 59),(R u112 Z2368 112),Z3866,(R (R (R Z1346 u25 25) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z1426 u96 96),Z2626,Z3921⟩,⟨(R (R Z551 u28 28) u44 44),(R (R u32 Z1611 32) u64 64),Z2859,Z4061⟩,⟨(R u81 (R u65 Z821 65) 81),Z1952,Z3319,(R u81 (R u65 Z821 65) 81)⟩,⟨(R u7 Z1113 7),Z2259,Z3615,(R u7 Z1113 7)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1482 32),Z2691,Z3980⟩,⟨Z616,Z1777,(R u121 Z2944 121),(R Z4084 u51 51)⟩,⟨(R (R Z921 u17 17) u51 51),Z2017,Z3375,(R (R Z921 u17 17) u51 51)⟩,⟨(R u32 Z1174 32),(R (R Z2302 u41 41) u61 61),Z3715,(R u32 Z1174 32)⟩⟩,⟨⟨Z434,Z1513,Z2787,Z4010⟩,⟨(R u70 Z668 70),Z1833,(R (R Z3102 u122 122) u123 123),Z4120⟩,⟨Z991,Z2135,Z3445,Z991⟩,⟨(R (R (R Z1293 u25 25) u28 28) u58 58),(R Z2353 u48 48),Z3827,(R (R (R Z1293 u25 25) u28 28) u58 58)⟩⟩,⟨⟨Z481,Z1572,Z2838,Z4038⟩,⟨(R u7 Z706 7),(R (R Z1903 u69 69) u97 97),(R (R Z3259 u123 123) u125 125),(R Z4154 u51 51)⟩,⟨(R u6 Z1060 6),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524,(R u6 Z1060 6)⟩,⟨(R Z1371 u123 123),Z2374,Z3875,(R Z1371 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1405,(R u112 Z2472 112),Z3895⟩,⟨Z506,Z1579,Z2844,Z4046⟩,⟨(R u71 Z726 71),(R u6 Z1923 6),(R u112 Z3293 112),(R Z4159 u53 53)⟩,⟨(R u70 Z1086 70),(R (R Z2219 u111 111) u123 123),Z3569,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z278 70),(R (R Z1451 u25 25) u61 61),(R (R Z2642 u113 113) u123 123),Z3935⟩,⟨Z570,(R u50 Z1705 50),(R (R (R Z2885 u52 52) u54 54) u64 64),Z4068⟩,⟨Z845,(R u7 Z1976 7),Z3328,Z845⟩,⟨(R u7 Z1130 7),Z2264,Z3635,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1488,(R Z2699 u114 114),Z3992⟩,⟨(R u6 Z635 6),(R (R Z1795 u67 67) u97 97),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4089 u63 63)⟩,⟨Z931,Z2043,Z3385,Z931⟩,⟨(R Z1213 u96 96),(R (R Z2326 u111 111) u125 125),Z3749,(R Z1213 u96 96)⟩⟩,⟨⟨Z459,Z1526,(R Z2801 u114 114),Z4015⟩,⟨(R u70 Z677 70),Z1847,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4128⟩,⟨Z1003,(R (R Z2143 u44 44) u58 58),Z3491,Z1003⟩,⟨(R Z1317 u122 122),Z2360,Z3858,(R Z1317 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1415,(R u112 (R Z2483 u111 111) 112),Z3905⟩,⟨(R (R Z521 u67 67) u73 73),(R Z1584 u96 96),Z2849,Z4052⟩,⟨(R u32 Z745 32),(R u70 Z1941 70),Z3301,Z4163⟩,⟨(R u70 Z1095 70),Z2251,Z3575,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1462,Z2678,Z3951⟩,⟨Z579,Z1730,Z2891,Z4074⟩,⟨(R Z866 u17 17),(R u71 Z1991 71),Z3337,(R Z866 u17 17)⟩,⟨(R u71 Z1150 71),(R u112 Z2268 112),Z3670,(R u71 Z1150 71)⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1494 32),(R (R Z2748 u113 113) u125 125),(R Z4003 u51 51)⟩,⟨(R u6 Z648 6),(R (R Z1820 u44 44) u52 52),Z3095,Z4111⟩,⟨(R u81 Z939 81),(R u112 Z2054 112),Z3401,(R u81 Z939 81)⟩,⟨(R u121 Z1255 121),Z2335,Z3776,(R u121 Z1255 121)⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z1534,Z2806,(R Z4027 u53 53)⟩,⟨(R u7 Z691 7),Z1854,(R (R Z3205 u122 122) u125 125),(R Z4134 u51 51)⟩,⟨(R u81 Z1035 81),Z2165,Z3506,(R u81 Z1035 81)⟩,⟨(R (R Z1343 u25 25) u28 28),Z2365,Z3862,(R (R Z1343 u25 25) u28 28)⟩⟩⟩,⟨⟨⟨Z187,(R Z1422 u96 96),(R u112 Z2487 112),Z3915⟩,⟨Z528,(R u32 (R Z1608 u28 28) 32),Z2855,(R Z4058 u53 53)⟩,⟨(R u112 Z772 112),(R u70 Z1949 70),(R Z3312 u96 96),(R Z4167 u63 63)⟩,⟨(R u70 Z1102 70),(R u112 Z2255 112),Z3596,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z1479 u125 125),Z2682,Z3973⟩,⟨Z599,(R (R Z1745 u66 66) u114 114),Z2909,Z4079⟩,⟨(R (R Z897 u66 66) u114 114),(R u71 Z2003 71),Z3353,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1156 71),(R (R Z2297 u41 41) u61 61),Z3708,(R u71 Z1156 71)⟩⟩,⟨⟨Z425,Z1500,Z2781,Z4007⟩,⟨(R u70 Z661 70),Z1828,(R (R Z3099 u122 122) u123 123),(R Z4117 u51 51)⟩,⟨(R (R Z975 u28 28) u52 52),(R u121 Z2102 121),Z3436,(R (R Z975 u28 28) u52 52)⟩,⟨Z1286,Z2346,Z3820,Z1286⟩⟩,⟨⟨Z477,(R u32 Z1539 32),Z2835,Z4033⟩,⟨(R u7 Z701 7),Z1892,(R (R Z3209 u122 122) u125 125),Z4138⟩,⟨Z1045,(R Z2169 u122 122),Z3514,Z1045⟩,⟨(R (R Z1347 u28 28) u59 59),(R u112 Z2369 112),Z3868,(R (R Z1347 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1427 u96 96),Z2627,(R Z3927 u51 51)⟩,⟨(R (R Z553 u28 28) u44 44),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2869,(R Z4062 u63 63)⟩,⟨(R u81 (R u65 Z824 65) 81),Z1958,Z3320,(R u81 (R u65 Z824 65) 81)⟩,⟨(R u7 Z1120 7),(R u112 Z2260 112),Z3616,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1483 32),Z2692,Z3982⟩,⟨Z622,Z1778,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R Z4085 u53 53)⟩,⟨(R (R Z924 u17 17) u51 51),Z2023,Z3376,(R (R Z924 u17 17) u51 51)⟩,⟨(R u32 Z1178 32),Z2309,Z3716,(R u32 Z1178 32)⟩⟩,⟨⟨Z437,Z1514,Z2788,Z4011⟩,⟨(R u70 Z670 70),Z1837,(R Z3103 u123 123),Z4121⟩,⟨Z992,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3446,Z992⟩,⟨(R (R Z1295 u28 28) u58 58),(R u112 Z2356 112),Z3828,(R (R Z1295 u28 28) u58 58)⟩⟩,⟨⟨Z484,Z1573,Z2839,Z4039⟩,⟨(R u71 Z714 71),(R (R Z1904 u69 69) u97 97),(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z4155 u51 51)⟩,⟨(R u6 Z1063 6),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3563,(R u6 Z1063 6)⟩,⟨(R Z1372 u123 123),Z2380,Z3876,(R Z1372 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
