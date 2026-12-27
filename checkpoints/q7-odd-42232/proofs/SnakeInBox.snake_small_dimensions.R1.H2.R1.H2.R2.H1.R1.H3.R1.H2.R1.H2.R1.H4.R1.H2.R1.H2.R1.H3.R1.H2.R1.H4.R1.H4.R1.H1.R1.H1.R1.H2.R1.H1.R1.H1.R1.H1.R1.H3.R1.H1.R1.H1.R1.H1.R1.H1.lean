import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2438119 : Store4 := (node (node (node (node (node (lf 286739) (lf 12282380438) (lf 139103322218709) (lf 3506485)) (node (lf 100066162573463) (lf 5704851525) (lf 1612349146651181094) (lf 3441009)) (node (lf 12013854883) (lf 6241755205) (lf 69826572574823) (lf 126455917625396)) (node (lf 4094009381) (lf 121510330671253) (lf 2072701) (lf 128658296356966))) (node (node (lf 1679517) (lf 34638710399027) (lf 69825364451359) (lf 3211591)) (node (lf 102815008792731) (lf 1468229558850871362) (lf 136904835915977) (lf 3219847)) (node (lf 94569275629730) (lf 7449731147) (lf 132507192090831) (lf 139650191573046)) (node (lf 16040452263) (lf 1117015867454554312) (lf 2089198) (lf 16040452263))) (node (node (lf 10403094675) (lf 68723570860077) (lf 1585320401457348688) (lf 3490133)) (node (lf 10537361557) (lf 128106595147973) (lf 1630363545429098538) (lf 100065759117336)) (node (lf 127005875298467) (lf 12396644407632502292552) (lf 9372026984762365821102) (lf 128656283091016)) (node (lf 3691405331) (lf 122610245001371) (lf 3211529) (lf 3691405331))) (node (node (lf 10182981059645553156114) (lf 5570617411) (lf 7181492323) (lf 3539301)) (node (lf 1302685) (lf 113813212455107) (lf 132507057873101) (lf 116559507521576)) (node (lf 58827831877675) (lf 6107586627) (lf 1859795) (lf 1884262)) (node (lf 11363464596172608782372) (lf 68725987057749) (lf 3490073) (lf 11363464596172608782372)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 139103053717661) (lf 3424567)) (node (lf 1261038683667218440) (lf 117111478853827) (lf 131407277777095) (lf 3391859)) (node (lf 1351717) (lf 14027432133) (lf 69826572574767) (lf 138550545711156)) (node (lf 1417381) (lf 990909030104334484) (lf 208915598639164) (lf 139653412798566))) (node (node (lf 647199) (lf 11584834534455804051498) (lf 123710025195679) (lf 3457353)) (node (lf 102815008776339) (lf 127007486173379) (lf 136905372803241) (lf 3441021)) (node (lf 56627600613411) (lf 14966989007) (lf 132507192058031) (lf 123157785346106)) (node (lf 1974447) (lf 1794139) (lf 3187075) (lf 1974447))) (node (node (lf 12013756563) (lf 11658617006051033448476) (lf 123710025212113) (lf 3277151)) (node (lf 14832345237) (lf 128106595131529) (lf 131407546245323) (lf 1245208)) (node (lf 1035927981531652258) (lf 123709085573325) (lf 24696987758) (lf 139651399532616)) (node (lf 12550840499) (lf 999920078253801626) (lf 3260685) (lf 12550840499))) (node (node (lf 117110136283283) (lf 13624729795) (lf 15504007363) (lf 3457383)) (node (lf 1843357) (lf 129206375243971) (lf 139104396091597) (lf 126455112319016)) (node (lf 102816082665643) (lf 14295916691) (lf 2039929) (lf 2064508)) (node (lf 11363464596172608667668) (lf 68725718556701) (lf 3227941) (lf 11363464596172608667668)))) (node (node (node (lf 145138219417609) (lf 66524279136281) (lf 9298167940976811278492) (lf 3359035)) (node (lf 14563877013) (lf 112163609419970) (lf 1071984270166999238) (lf 3252619)) (node (lf 29140078370853) (lf 15906480325) (lf 69826438324303) (lf 116560447045686)) (node (lf 4228243495) (lf 123709622493337) (lf 16980476124) (lf 139653681234026))) (node (node (lf 1695919) (lf 12550815914) (lf 140202699612319) (lf 3342667)) (node (lf 837756402579759250) (lf 126457663250626) (lf 1117024664621465768) (lf 3359103)) (node (lf 10847144907794660253730) (lf 16040714443) (lf 131407411994799) (lf 136351925076026)) (node (lf 131953073684648) (lf 12765570287955625000986) (lf 3326211) (lf 131953073684648))) (node (node (lf 29138736029715) (lf 69823216705583) (lf 15101305049) (lf 3440993)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 131407411765419) (lf 128653061865496)) (node (lf 10920724715757726105608) (lf 132505178579145) (lf 16175194345) (lf 126458065109076)) (node (lf 12282388643) (lf 53332555817045) (lf 3211535) (lf 12282388643))) (node (node (lf 810733705035423890) (lf 8338874188302428700867) (lf 1053968771877191842) (lf 3441003)) (node (lf 2617548835) (lf 129207314800843) (lf 1080994218401956012) (lf 138549740404776)) (node (lf 129205167038635) (lf 51132995625029) (lf 25233924152) (lf 138553095848026)) (node (lf 99517749035156) (lf 139103322218715) (lf 3408169) (lf 99517749035156)))) (node (node (node (lf 13423149193) (lf 66524279021593) (lf 53332690034719) (lf 3309887)) (node (lf 50031738740763) (lf 1630279) (lf 1071983720075411622) (lf 3449251)) (node (lf 10773132750418941878306) (lf 5436465223) (lf 110620845065368920025317422) (lf 128655075131446)) (node (lf 1433767) (lf 136904298930377) (lf 210015244632126) (lf 138555109113976))) (node (node (lf 1812111379) (lf 102816283967642) (lf 1144037465621381278) (lf 3375445)) (node (lf 4093878293) (lf 1477220814650114056) (lf 1925227) (lf 3473791)) (node (lf 127005338443943) (lf 8781650092566125297862) (lf 140203773452463) (lf 1638472)) (node (lf 3557187619) (lf 122610379350171) (lf 3482023) (lf 3557187619))) (node (node (lf 46731190542357) (lf 11732412989545260630046) (lf 843875) (lf 3375461)) (node (lf 1826975) (lf 58829979639883) (lf 1071986469458493610) (lf 98967321215016)) (node (lf 128104447402149) (lf 1728595) (lf 811091) (lf 138552693194836)) (node (lf 1482805) (lf 51133398294557) (lf 3326223) (lf 1482805))) (node (node (lf 100615582834835) (lf 46734412128323) (lf 195719646969892) (lf 3285391)) (node (lf 11208532131) (lf 1679437) (lf 62129856929895) (lf 109963242962996)) (node (lf 129205167022243) (lf 1531270608053633044) (lf 2040024) (lf 131956428636256)) (node (lf 11437260579666835947558) (lf 121510733455517) (lf 3195179) (lf 11437260579666835947558))))) (node (node (node (node (lf 548899) (lf 100617260679318) (lf 123709890928797) (lf 3522869)) (node (lf 100066162565266) (lf 5704884293) (lf 1612345298024710182) (lf 3457393)) (node (lf 15235080355) (lf 13758980293) (lf 62129856897103) (lf 128654940913716)) (node (lf 1417387) (lf 990910679573217476) (lf 25502392412) (lf 131956831289446))) (node (node (lf 1679533) (lf 34638710399019) (lf 12913153249393756454942) (lf 3227975)) (node (lf 120407194837147) (lf 113812943986883) (lf 136904835915945) (lf 3375485)) (node (lf 98967590576290) (lf 6375989319) (lf 132507192090799) (lf 109963645616186)) (node (lf 11745468585) (lf 1008925627771322520) (lf 2089182) (lf 11745468585))) (node (node (lf 12013707411) (lf 68723570860061) (lf 193520556818524) (lf 3359067)) (node (lf 14832345243) (lf 128107668906183) (lf 1630363545428901930) (lf 102264782405656)) (node (lf 127005875364007) (lf 12396716465226540220488) (lf 9372026984762097385646) (lf 131954818023496)) (node (lf 3959840803) (lf 120410684874907) (lf 3178765) (lf 3959840803))) (node (node (lf 99516071190675) (lf 13356277955) (lf 6913024067) (lf 3359079)) (node (lf 1302681) (lf 120410416455883) (lf 132507057873069) (lf 1376296)) (node (lf 58827831894059) (lf 6107586579) (lf 1859763) (lf 1917034)) (node (lf 11363464596172608782356) (lf 68725987057741) (lf 3195163) (lf 11363464596172608782356)))) (node (node (node (lf 1597603) (lf 66524279136309) (lf 9298167940976811344076) (lf 3473719)) (node (lf 1261038683667202056) (lf 117111747289283) (lf 131407277777063) (lf 3424627)) (node (lf 29139809902627) (lf 14832771277) (lf 69826438324327) (lf 139650057355316)) (node (lf 1941677) (lf 990910679573102740) (lf 16980476124) (lf 131957099724906))) (node (node (lf 148439304618014) (lf 11584834534455804051482) (lf 140202833862863) (lf 3490121)) (node (lf 120407194820755) (lf 113263121064130) (lf 132506789159081) (lf 3473789)) (node (lf 56628003282983) (lf 16040730831) (lf 140203907735727) (lf 126456320278586)) (node (lf 1417385) (lf 51133398278219) (lf 3195139) (lf 1417385))) (node (node (lf 14161240211) (lf 34638576148527) (lf 123710025179345) (lf 3318163)) (node (lf 4228112411) (lf 7969930299079227113608) (lf 131407546245291) (lf 119856968712216)) (node (lf 1384489) (lf 132505178595529) (lf 202317723713616) (lf 1736788)) (node (lf 12148170915) (lf 990912328639266970) (lf 3293453) (lf 12148170915))) (node (node (lf 99516339658901) (lf 14161600707) (lf 15504007331) (lf 3539303)) (node (lf 1843353) (lf 129207314784459) (lf 139104396091565) (lf 128654135607336)) (node (lf 129204361732267) (lf 14698569923) (lf 3080313) (lf 2080894)) (node (lf 99517816152213) (lf 105180088500219139439820828) (lf 3211559) (lf 99517816152213)))) (node (node (node (lf 110512261243017) (lf 31339638497305) (lf 9298167940976408625308) (lf 3391803)) (node (lf 972861642219094152) (lf 116561655931074) (lf 1071984270166999206) (lf 3375481)) (node (lf 3020234789) (lf 15906611405) (lf 69826438324271) (lf 1490998)) (node (lf 7449468967) (lf 136903762026697) (lf 2089087) (lf 136355548954736))) (node (node (lf 13825851550) (lf 12550815898) (lf 1144037465621479630) (lf 3178833)) (node (lf 981871590655615122) (lf 1646665) (lf 1080992019110232232) (lf 3383707)) (node (lf 10847144912193109418018) (lf 14966972615) (lf 140203773485263) (lf 138550948364346)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3350935) (lf 1466419))) (node (node (lf 46730922074131) (lf 69823216705567) (lf 15101305041) (lf 3473761)) (node (lf 10551960982613777399830) (lf 8560262142083443753096) (lf 129207851638955) (lf 131951596797976)) (node (lf 1333096278779019272) (lf 132506252353741) (lf 16175177961) (lf 128657088397396)) (node (lf 12282388627) (lf 68725987057755) (lf 3244303) (lf 12282388627))) (node (node (lf 954848893111279762) (lf 1613893) (lf 6644342821) (lf 3457387)) (node (lf 2885984291) (lf 129207314768067) (lf 1135037413930401964) (lf 139649252048936)) (node (lf 102816082649251) (lf 46734814781461) (lf 25233924152) (lf 139652607492186)) (node (lf 99517749035156) (lf 123709890977949) (lf 3424553) (lf 99517749035156)))) (node (node (node (lf 630829) (lf 11511025036863824265240) (lf 69825498701903) (lf 3350935)) (node (lf 50031738707987) (lf 56629748359235) (lf 136905372803303) (lf 3473785)) (node (lf 99517145063587) (lf 6376005711) (lf 110621361574202983892762670) (lf 131953610063926)) (node (lf 1958063) (lf 123709622395033) (lf 210015244501054) (lf 139654620758136))) (node (node (lf 5570207763) (lf 33539064504365) (lf 1144036915530023070) (lf 3391829)) (node (lf 6241361941) (lf 1477224663142154248) (lf 61030076801099) (lf 3506559)) (node (lf 127005875314855) (lf 1712209) (lf 9372026984762366017742) (lf 119860189937736)) (node (lf 3557187603) (lf 121510733439131) (lf 3514795) (lf 3557187603))) (node (node (lf 46732801155093) (lf 4765294659) (lf 876643) (lf 3391845)) (node (lf 10671579287) (lf 58829979607107) (lf 1062978719843958954) (lf 100066832859176)) (node (lf 15637749927) (lf 6107603027) (lf 811059) (lf 139652204838996)) (node (lf 33538661834789) (lf 68725718605901) (lf 3195157) (lf 33538661834789))) (node (node (lf 100615985504407) (lf 5704818755) (lf 23891312676) (lf 3309935)) (node (lf 11476967587) (lf 5167996997) (lf 69826572574827) (lf 116560312827956)) (node (lf 837765199746654370) (lf 12544200348022960848916) (lf 16712007896) (lf 136354475212896)) (node (lf 11437260579666835947542) (lf 139103053766861) (lf 3391797) (lf 11437260579666835947542))))) (node (node (node (node (lf 141841429446674) (lf 12282282134) (lf 139103322218653) (lf 3359031)) (node (lf 1253401) (lf 11953868503918762827842) (lf 131407277777123) (lf 3482023)) (node (lf 15235113123) (lf 14832738507) (lf 62129856897071) (lf 131953475846196)) (node (lf 11611234469) (lf 990910679573217428) (lf 25502392380) (lf 136354877866086))) (node (node (lf 13691617436) (lf 34638576115755) (lf 123710025195727) (lf 3342663)) (node (lf 102814874558611) (lf 127007083520195) (lf 128108608430249) (lf 3391869)) (node (lf 98967590600869) (lf 7449862223) (lf 140203907735783) (lf 116560715481146)) (node (lf 1433773) (lf 1117012018828214424) (lf 17114710238) (lf 1433773))) (node (node (lf 10403111059) (lf 68723570810925) (lf 193520556818512) (lf 3391835)) (node (lf 1286293) (lf 128107132035269) (lf 1630361895557480490) (lf 109961363914776)) (node (lf 819750800968704162) (lf 12396716473473078771788) (lf 1974385) (lf 136352864600136)) (node (lf 3959840787) (lf 999920078253867210) (lf 3195149) (lf 3959840787))) (node (node (lf 99516339626131) (lf 13624713411) (lf 7181459523) (lf 3408231)) (node (lf 1843359) (lf 129206509478091) (lf 139104127639757) (lf 119858042454056)) (node (lf 58827831861283) (lf 14698586323) (lf 1728691) (lf 1966192)) (node (lf 11363446580124630417428) (lf 68725987057693) (lf 3277083) (lf 11363446580124630417428)))) (node (node (node (lf 13020446866) (lf 31339772715033) (lf 8265136760400524181660) (lf 3178809)) (node (lf 10268893333) (lf 117111747322053) (lf 128108608413863) (lf 3473779)) (node (lf 2751766563) (lf 15906513101) (lf 61030076833871) (lf 102266795671606)) (node (lf 15906218149) (lf 123709622493385) (lf 2072812) (lf 136355146301546))) (node (node (lf 1433759) (lf 11584825526706189451290) (lf 140202833862815) (lf 3162443)) (node (lf 120409073901723) (lf 126457260597442) (lf 136904835670185) (lf 3506557)) (node (lf 56628540153895) (lf 13893198023) (lf 140203773485287) (lf 128655343566906)) (node (lf 1974445) (lf 52232909905995) (lf 3219847) (lf 1974445))) (node (node (lf 7748434236364146507923) (lf 34638576148511) (lf 15101321433) (lf 3375457)) (node (lf 6375596059) (lf 8560226109437932765320) (lf 130307900137643) (lf 123155503644696)) (node (lf 1333096278779019300) (lf 132506252353743) (lf 24696987728) (lf 119860995244116)) (node (lf 12148170899) (lf 999919527894007962) (lf 3326221) (lf 12148170899))) (node (node (lf 117110136316053) (lf 15235342531) (lf 15772442819) (lf 3359083)) (node (lf 123155906789528) (lf 120410416439491) (lf 1135039063399416012) (lf 131952670539816)) (node (lf 102815948431523) (lf 14698569875) (lf 25233924152) (lf 123159932829786)) (node (lf 12148162724) (lf 123709890978005) (lf 3227943) (lf 12148162724)))) (node (node (node (lf 11275534473) (lf 66524279119913) (lf 1826911) (lf 3277117)) (node (lf 1269787) (lf 116561924366530) (lf 1044962122311188646) (lf 3408249)) (node (lf 3557105701) (lf 8707854109071898132676) (lf 69826438291535) (lf 123157516910646)) (node (lf 7449600047) (lf 119311307448473) (lf 69826438225983) (lf 138554572243056))) (node (node (lf 1204243) (lf 12550750362) (lf 1008928926708908190) (lf 3211601)) (node (lf 1286173) (lf 44535120453701) (lf 1117020816129196200) (lf 3408255)) (node (lf 127004935774371) (lf 16040714439) (lf 140203773485231) (lf 139650460008506)) (node (lf 3691421747) (lf 122610379350227) (lf 3416479) (lf 3691421747))) (node (node (lf 29139004465171) (lf 69823216672815) (lf 1013431976714764496) (lf 3490145)) (node (lf 1302683) (lf 1663051) (lf 1071986469458690250) (lf 138548666662936)) (node (lf 1333096278779002888) (lf 132506252353737) (lf 16175177937) (lf 131955623329876)) (node (lf 12550824099) (lf 53332555816989) (lf 3260687) (lf 12550824099))) (node (node (lf 1237015) (lf 46734143692867) (lf 23891558468) (lf 3506539)) (node (lf 3422855203) (lf 981897982156300482) (lf 1135039063399170220) (lf 100067638165556)) (node (lf 129204361715875) (lf 1531274456545771588) (lf 16712007896) (lf 126458870415456)) (node (lf 12148048020) (lf 121510733455565) (lf 3457321) (lf 12148048020)))) (node (node (node (lf 147339658756124) (lf 11511308765289750265880) (lf 69825498701855) (lf 3195205)) (node (lf 10404224882845128286226) (lf 56630151028807) (lf 132506789404873) (lf 3506553)) (node (lf 99517413499043) (lf 7449747535) (lf 132507192090855) (lf 136351656640566)) (node (lf 11745452199) (lf 136904298930329) (lf 1720444884026638398) (lf 139654889193596))) (node (node (lf 1812127763) (lf 33539064504349) (lf 1843297) (lf 3424597)) (node (lf 6241624093) (lf 1477224663142137864) (lf 61030076801067) (lf 92369177608216)) (node (lf 100617059360931) (lf 53331750412361) (lf 9372026984762366017710) (lf 123158724870216)) (node (lf 3959873587) (lf 121510733373595) (lf 3547567) (lf 3959873587))) (node (node (lf 46732801187861) (lf 5033730115) (lf 811075) (lf 3424613)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 1071985919098699946) (lf 102265856147496)) (node (lf 1044928033423917192) (lf 5704933443) (lf 679987) (lf 1785946)) (node (lf 29140480991253) (lf 68725718605853) (lf 3227925) (lf 29140480991253))) (node (node (lf 100615985488019) (lf 46734412161093) (lf 1892455) (lf 3375473)) (node (lf 15235063971) (lf 6241755211) (lf 62129856929871) (lf 1474612)) (node (lf 1053937981860438178) (lf 121510599237829) (lf 16712007896) (lf 138553498501216)) (node (lf 11437233557518980268054) (lf 139103053766813) (lf 3424565) (lf 11437233557518980268054))))) (node (node (node (node (lf 1335443) (lf 31339772813353) (lf 139103053717709) (lf 3408183)) (node (lf 10330428896601853558792) (lf 112713432342723) (lf 128108608643239) (lf 3359091)) (node (lf 8338730055520019054755) (lf 15906480331) (lf 69826572574799) (lf 136351522422836)) (node (lf 15906218155) (lf 972894631594852500) (lf 208915598639164) (lf 138553901154406))) (node (node (lf 385055) (lf 34638576115739) (lf 140202833862875) (lf 3424585)) (node (lf 120409073885339) (lf 127007486189767) (lf 136905372803273) (lf 3416479)) (node (lf 1368103) (lf 14027448519) (lf 132507192058063) (lf 1523770)) (node (lf 1433769) (lf 1117015867454455960) (lf 3162371) (lf 1433769))) (node (node (lf 14161207443) (lf 68723570810909) (lf 193520556802128) (lf 3277149)) (node (lf 1810589) (lf 128107668906181) (lf 13355938164155175485482) (lf 116558433779736)) (node (lf 1035923583082487970) (lf 114912858317001) (lf 202317723713616) (lf 138551887888456)) (node (lf 12282405043) (lf 999920078253867162) (lf 3244301) (lf 12282405043))) (node (node (lf 117108525670547) (lf 15235326147) (lf 15772475619) (lf 3424615)) (node (lf 1286297) (lf 120410282221763) (lf 139104127639725) (lf 123156577386536)) (node (lf 10994736874783114616866) (lf 14295916739) (lf 15168323762) (lf 2031736)) (node (lf 11363464594523139899412) (lf 68725718556749) (lf 3440927) (lf 11363464594523139899412)))) (node (node (node (lf 40134926082057) (lf 66524279136297) (lf 9298167940976811344028) (lf 3309881)) (node (lf 14563877015) (lf 954875284611965122) (lf 131407143297191) (lf 3506547)) (node (lf 3557072931) (lf 14832738501) (lf 61030076833839) (lf 109963377180726)) (node (lf 7449468971) (lf 136904298930389) (lf 2072796) (lf 138554169589866))) (node (node (lf 1695903) (lf 102816351084699) (lf 140202699612367) (lf 3195211)) (node (lf 120409073868947) (lf 126457663258823) (lf 1117024664621465800) (lf 3539325)) (node (lf 56628540137507) (lf 14966972619) (lf 131407411994831) (lf 131953878499386)) (node (lf 1974441) (lf 12765570287955625001034) (lf 3227907) (lf 1974441))) (node (node (lf 1220629) (lf 69823216705591) (lf 15101321425) (lf 3408225)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 131407411962027) (lf 126454038577176)) (node (lf 1333088032240467976) (lf 123709085556937) (lf 132507192107241) (lf 123159530176596)) (node (lf 12550856883) (lf 1810525) (lf 3162383) (lf 12550856883))) (node (node (lf 117110136348821) (lf 14161633475) (lf 15772442787) (lf 3391851)) (node (lf 1335331) (lf 129206509461699) (lf 1135039063399415980) (lf 136350717116456)) (node (lf 129204227498147) (lf 1744981) (lf 25233924152) (lf 136354072559706)) (node (lf 12148162708) (lf 123709890977997) (lf 3309863) (lf 12148162708)))) (node (node (node (lf 13423018121) (lf 66524279119897) (lf 69825498701915) (lf 3277119)) (node (lf 50031738724379) (lf 116561924391109) (lf 1071984270166769830) (lf 3424633)) (node (lf 3557138469) (lf 1695823) (lf 69826438291503) (lf 126456051843126)) (node (lf 1433771) (lf 136903762026649) (lf 210015244632158) (lf 139654083887216))) (node (node (lf 1543675923) (lf 102816283967642) (lf 1144037465621479582) (lf 3342673)) (node (lf 6241361947) (lf 44535120437257) (lf 1117024664621220008) (lf 3441023)) (node (lf 100617059377319) (lf 16040845519) (lf 140203773452495) (lf 116561655005256)) (node (lf 3959857203) (lf 122610379350219) (lf 3449251) (lf 3959857203))) (node (node (lf 46732801122323) (lf 69823216672799) (lf 1859683) (lf 3514795)) (node (lf 1302679) (lf 58829979623499) (lf 1071986469458690218) (lf 139648178307096)) (node (lf 11342766245) (lf 1080987069898670284) (lf 1085498367919587536) (lf 136353669906516)) (node (lf 12550824083) (lf 68725718605909) (lf 3293455) (lf 12550824083))) (node (node (lf 30238650343447) (lf 4899512387) (lf 23891558436) (lf 3162479)) (node (lf 6644129827) (lf 1053955576194228418) (lf 1957999) (lf 102266661453876)) (node (lf 129205167055019) (lf 1531274456545771540) (lf 2040040) (lf 128657893703776)) (node (lf 1499191) (lf 139103053766869) (lf 3522857) (lf 1499191)))) (node (node (node (lf 1417373) (lf 1531963) (lf 69825364451407) (lf 3227973)) (node (lf 10404368998033204142098) (lf 1468216364308684866) (lf 132506789404841) (lf 3187075)) (node (lf 99517413531813) (lf 6375989323) (lf 140203907735787) (lf 138550679928886)) (node (lf 16040452267) (lf 136903761928345) (lf 17114710238) (lf 16040452267))) (node (node (lf 10134659219) (lf 68723570860085) (lf 53332690051153) (lf 3473749)) (node (lf 1286299) (lf 114912455614661) (lf 1630363545429098570) (lf 98966247473176)) (node (lf 127005338427555) (lf 62128917192777) (lf 8855513644349823500462) (lf 126457259802696)) (node (lf 3691405347) (lf 122610245066907) (lf 3383707) (lf 3691405347))) (node (node (lf 10182981046451145187346) (lf 5033746499) (lf 811043) (lf 3457381)) (node (lf 14966579351) (lf 12175328513094859710530) (lf 139104396091627) (lf 109962437656616)) (node (lf 1400875) (lf 5704933395) (lf 203416228479026) (lf 1835104)) (node (lf 33538930286629) (lf 53332555767885) (lf 3277077) (lf 33538930286629))) (node (node (lf 86871620378770) (lf 5167980613) (lf 1612349146651181126) (lf 3408241)) (node (lf 11476983971) (lf 6241787981) (lf 62129856929839) (lf 123157382692916)) (node (lf 1417261) (lf 119311307415701) (lf 16712007896) (lf 139653010145376)) (node (lf 12282380454) (lf 123709890928845) (lf 3473717) (lf 12282380454))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7c23cfc06d070d 0x4ec24a47a18236 0x99c13284d48f47 0x1a1c35986928f4b) (w 0x1aa23d3c55f0ada 0x1eae2c187a98b6e 0x17423d6c5d10055 0x1401585ab0d42)) (q (w 0x1ec617682708f5f 0x16623d9c2810e79 0x158c3d147b5849e 0x1ede0e482328f47) (w 0x139627384e50049 0x1ee62df86930ad5 0x170a302c6b30c09 0x1400e85a70d3e))) (q (q (w 0x1ef602b805d0f77 0x1efe23682f309b5 0x15c2d3c5a70009 0x13e424047c18b52) (w 0x742d685c48f87 0x322e8c5d10b8b 0x1f1e0ea87c583ae 0x321fdc3fb0049)) (q (w 0x1f2e1b687c986d6 0x1d3a3e6c4670acd 0x4b40fc47b38f66 0x1f462dc865e8f9f) (w 0x2bc1e347d388ea 0x1f5e02781e48fab 0x1a523ecc6850cd1 0x162a3edc65b0d4e)))) (q (q (q (w 0x61c01247dd860e 0x116c26347df860e 0x1f860bc800c898f 0x12fa336c6b30cd9) (w 0x149c01947e388b6 0x1f9e22d84c08fcb 0x123f4c17909b9 0x16b62d685ab08ba)) (q (w 0x157a3eec3050fb9 0x116423b47eb86b6 0x1fbe14084788fdb 0x7823f8c6b30cc5) (w 0x15d23f9c1b7047e 0x1a4431147f58936 0x15ca3fbc5d30c47 0x1fee2dc87f98d36))) (q (q (w 0x17d2315c5bb0c55 0x16fc30847fb8ff6 0x17b634885ec8c23 0x16d432d845908f1) (w 0x1a023fec5710d2a 0x15c23ffc6970d32 0x1acc35848018fb6 0x17fa402c6931007)) (q (w 0x1a9c31d48078fa2 0x190432b86009013 0x197c342863e8c03 0x1902405c3790cbf) (w 0x20361bc85bb8b76 0x180a407c8050add 0xfb41e346038b7a 0x204e17983cc9023))))) (q (q (q (q (w 0x542408c3651021 0x71c10041518ff6 0x205620b859a8ff7 0x1a5440bc6a70d49) (w 0x206e2b985871033 0x15da292c5250b41 0xa2c1c1481d8946 0x17d62dc85f4903f)) (q (w 0x8ca410c1cf0401 0x1a842f14823839e 0x166c19285988bc7 0x20962db8696864b) (w 0x1782413c4a70ae9 0x20a634e85e18cae 0x196a415c4eb0049 0x203c2cb482d8d4e))) (q (q (w 0x17ee35385fa901f 0x1114417c31d0b2d 0x1ee435848318836 0x14de29b859e8f73) (w 0x1202419c13b0925 0x120a41ac4590a02 0x116423f483788b2 0x18f241dc5011073)) (q (w 0x1ea42fe483d8f52 0x13a6274882a8f53 0x1962415c80b0fdd 0x1a642f9483f9006) (w 0x210628a85968be7 0x8e22dec5bd0bed 0x6d40f245f7815e 0x211635485829087)))) (q (q (q (w 0x1762423c56309ad 0x7b22d9c02b0b66 0xc6c41745d98392 0xd261a483148637) (w 0x9642ea86790c2d 0x1fc432c46178056 0x212628f859e905f 0x160c425c8030d45)) (q (w 0x80e0938202909b 0x1262427c8090d29 0x1a143144851824e 0x214e3dc859a8c53) (w 0x16d442ac6950ad5 0x21661bc863b10af 0x1f6c2b5485b86b2 0x1f9629487e490bb))) (q (q (w 0x124242fc5590fdd 0xff41fd4861854e 0x1634275858f07f7 0x218e187829489d7) (w 0x124a147c30f051d 0x13a2294c529027e 0x21962c7858d0812 0x7c2433c365078d)) (q (w 0xc0c14a486981f2 0x1a7c316486b84ca 0x175c325867a8c5b 0xdd2436c02b0a32) (w 0x21be23a865f8cbe 0x215c35248718502 0x1972439c58310af 0x21de23a88758f56)))))) (q (q (q (q (q (w 0x16ec1bb48798502 0x16a42d345bb8d3a 0x16a640584748b4f 0x11d243dc85d08e9) (w 0x16c1bb487d8502 0x1a5e3d5869690ff 0xaa440c5c30039 0x1a842d545d18ba2)) (q (w 0x220e22d84748b57 0x116c442c28308e9 0x22260968482910f 0x11d2445c3e10b05) (w 0x142c240488d84fe 0x224619f854c911f 0x7b2449c33f0a8d 0x197423b4895838e))) (q (q (w 0x142c23f48978b6e 0x21f4140880a9133 0x227617b83cc9137 0x11da44fc45b08ed) (w 0x15bc34a85b50cb6 0xfc61f8858e8cb7 0x11da450c1410931 0x18b42e148a390ba)) (q (w 0x165a2e1c01d05ba 0xa041ba48a589f6 0x22a608a81e4914f 0x9b613682670599) (w 0x22ae003800908e1 0x1a1e2df86870abd 0x22b622c812f0901 0x15c2457c46709a9)))) (q (q (q (w 0x201c3f745bb8b76 0x199a403c11503c2 0x1a6430448b18d32 0x22ce19f84408c13) (w 0x79245ac12d0901 0x1fdc01548b780b6 0x16d431d88a68fef 0x16dc35b85968c77)) (q (w 0x1ee42cb45b78cce 0x133e26782388ccf 0x159a45cc1150fd9 0x194c22048bb9156) (w 0x8c22dcc6830b72 0x11bc3f448bd839e 0x22fe40b864e8fd3 0x165a460c6970ad9))) (q (q (w 0x19f2461c5831096 0x151c35888c58d66 0x222622c88888d63 0x16d62da86a50b05) (w 0x198c2df86a30b05 0x231e11f85868b7f 0x2272464c27308e9 0x195244ec009015e)) (q (w 0x142c33346558cae 0x1a14334847e9197 0x174e2e9802a8cd3 0x18ee2b5863b0d29) (w 0x213e2b5884f06e9 0x124a341c6850d05 0xf3c43948cd826a 0x167e296859e919f))))) (q (q (q (q (w 0x8e2468c0490161 0x1a40f748d389a6 0x189e34c862691ab 0x1ae22dfc5bf1075) (w 0x1a6432e46698cd2 0x235e0e785668cbb 0x151c46cc5b50cfd 0x1eae3d5863c91b7)) (q (w 0x18f246ec28106ea 0x71c0f7463d8d32 0x238608487ec91bf 0x19da471c1b703c1) (w 0x20bc23a46778d3e 0x99417b482f88fe 0x1f4e3e9868c85ef 0x1e022e7c69f0b9d))) (q (q (w 0x1faa34fc45908b6 0x15da3e9c2810fa6 0xd6c45348e58952 0x14ae29585a0914f) (w 0x19043f586570d1d 0x1906140835b06ea 0x157a32bc2810e75 0xd6c43746898d12)) (q (w 0x116443847eb8502 0x21c603d820090df 0x239e19f84f90a8d 0x101e20484070049) (w 0x110a358c6b10f69 0x13c2474c65107ca 0x8aa475c021003e 0x7fa476c1bd049e)))) (q (q (q (w 0x117414248ef8276 0x22ea478c47708f6 0x8c277404b8096 0x205c33f44ed89da) (w 0x1202277c5490b0a 0x12b42be48bb88b2 0x198e462866291e7 0x231606a80bf01d9)) (q (w 0x8c247ac3d31181 0x5e411848f78392 0x23ee0c2823091f3 0x1a9635386a50b09) (w 0x8c247ec3d30b05 0x153247fc10101fe 0xe7c2be431d863a 0x1a8430e4901895a))) (q (q (w 0x187e348861e8c3b 0x12423c8470461 0xf8c2c145ab8b56 0x241606380249207) (w 0x163c0c589078626 0xf4c3a649098b1a 0x7432585ca9217 0x243620e859a8b97)) (q (w 0x64c0fc490f84ae 0x91c2c34911832a 0x245621385a29227 0xaa48bc18702f9) (w 0x2ec2c345cf8b9e 0x246e0b882309233 0x247627084e30049 0x148e29185210065))))))) (q (q (q (q (q (q (w 0x19ba48fc6a50d29 0x1a642fe466f8d4e 0x248648f856e8bfb 0xce2339c6850ce5) (w 0x14bc26a468585e2 0x151a491c2f108ce 0x3ac1d242b5856a 0x73c47743a588aa)) (q (w 0xbde18182f6924b 0x21a2294c46b0a51 0xdb444e486983a2 0x12e024804a913b) (w 0x1f4a417c459105d 0x16bc00247d388b6 0x162d880048b5f 0x722d8c5c90039))) (q (q (w 0x173400e45c78b8e 0x17262ea802a803b 0x34a015c5d70055 0x1a342af40d38bce) (w 0x1756345855e8b9b 0x190a2afc68f0abd 0x1a9c30945d78d66 0x184e35386448bcf)) (q (w 0x1752321c6a70d11 0x1a842ed45d58d32 0x17e635085f88bb7 0x1772317c6a10c5d) (w 0x1a442f445dd8d22 0x16be34885ae8bd3 0x17222d8c6790b61 0x192c01545c98cf2)))) (q (q (q (w 0x1630d80048057 0x1fb200ec61b0039 0x61c26e461b8226 0x12842bd464589aa) (w 0x1fca33cc3930c97 0x191427a4689822a 0x1ea42c2468b89aa 0x2352346c23f0d12)) (q (w 0xa2c345468f839a 0x60c26b469184ca 0x7341b485668d33 0xe1c06483828d43) (w 0x1a9c20883828d4f 0x7d40e581208d4f 0xa2416546b383de 0x1fce14682ca8f53))) (q (q (w 0x159a493c0df00fd 0x10ca494c36708da 0x159a219c437005e 0x10e221bc46f0396) (w 0xcdc2a1892b805a 0x1e244448720925b 0x93c2cd48898de6 0x24c634f8474925f)) (q (w 0x2c2499c8830f21 0x229438c493581ba 0x223a49bc92f0e36 0xccc158488f88c2) (w 0x20606f80808563 0x24e6199832f04e1 0x24ee26e864502f5 0x135249ec031065e))))) (q (q (q (q (w 0x247426b493f923a 0x4fc24c494182f2 0x67c0d081069287 0x251e06c80ec928b) (w 0x1dce3bf83d30ee5 0x252610c800f02a9 0x252e108820f0d79 0x252c36d82190d81)) (q (w 0x253603781ee9297 0x253e194833305a1 0x7e24a8c16b09b1 0x105c3ae4953837a) (w 0x1b6a4aac76b0ebe 0x1bd24abc6d90416 0x15b44ab820f042a 0x20c41ef85d092af))) (q (q (w 0x8ec3a5875f0886 0x195408a81e1047a 0x166c12882530d3a 0x17ec0db86931006) (w 0x1eba1efc56f0d2a 0xf7c371495988be 0x85437e43df8dfa 0x1eb21efc3df0dc6)) (q (w 0xf7c393495b8bc6 0x25761e8844287bf 0x25621efc3df0ecd 0x25541ef495988ba) (w 0x1d821efc5a30ed6 0x11643a8495f88b2 0xa0c1ba49618c86 0x2596250857692c7)))) (q (q (q (w 0x116414087610e72 0x6dc404864306ea 0x259c327895c92cf 0x25761ad875f07a2) (w 0x25724b3c0050c49 0x190c35a495d92aa 0x7440a34969925e 0x1d2c4ae875c92d7)) (q (w 0x256c04e495d8dfa 0x168c4ae8726813b 0x6dc32143df87be 0x2576272858c92b7) (w 0xeca204c58f0812 0x17742e3403d807a 0x25be1cb857892db 0x1d844b8c49b0aed))) (q (q (w 0x2294285876512e7 0x45423b49758b2e 0x1adc32e897788b6 0x1bf4204876312ea) (w 0x25543b587690dc6 0x25e622d864292eb 0x17424bdc2150ad9 0x1d8a4bec25304a2)) (q (w 0x20b4204897f913e 0x1bf44bd81150d2a 0x25d43b487670dc6 0xf7e219821f07be) (w 0x165a4bac3350555 0xf441bb49818d6a 0x4b4447498380b6 0x8ec08881e0930b)))))) (q (q (q (q (q (w 0x4ac09487ae8223 0x261e1b086428477 0x262619f84fb0a8d 0x20162b68805125d) (w 0x1b4a4c5c3630b5d 0xd7c2d3498d9166 0xdcc23c498f86ba 0x26460f283738ab2)) (q (w 0x1ed2088c1b70221 0x1474248499389f6 0x265e1fb858e932b 0x25724ccc32f05ed) (w 0x11ea4cdc58f07fa 0x4fc019499d822a 0x268600782bc933f 0x59c1168039013d))) (q (q (w 0x78a0b3c5e30bf2 0x8f60db823d00ba 0x5be237816f09ad 0x163a2f1c39f0c95) (w 0x49c44745f987fa 0x163c0c583fa8c97 0x269622d87629347 0x11ea4d1c9a30b19)) (q (w 0x119c26b49a78502 0x26ae27d87629353 0xc6c22049ad8eca 0xd7413c8374935f) (w 0x64e0c9814c84f3 0x217e140885f06e9 0xde204ac095078d 0x8543b349b18502)))) (q (q (q (w 0x7440e9800c9367 0xf7e4d183de936b 0x16aa4dbc0ff02f5 0x1da24dcc35d06be) (w 0x13ec3bb43df87be 0x117c2d649bb8ef2 0x220413c85aa8b5b 0x26f622d870284f3)) (q (w 0x9e62e782790f59 0x9e44d7c41b135d 0x78c085805704f3 0x8fc471823d0222) (w 0x18f41288253036e 0x1a8c40186a90bfa 0xf8446386ad0caa 0x8fc48f410b9366))) (q (q (w 0x42c3bd82150ada 0xf8442b88c68217 0x42e08586e70dde 0x1eb42d683730ba9) (w 0x79c02b86a90cba 0x94412981b7022a 0x19544d786a90bfa 0x8fc35188030d5a)) (q (w 0x9e248fc3e1118e 0x15c401810f022e 0x6dc471823d03c6 0x26e20f1c25104a6) (w 0x16c43f81e7021e 0x173c3d6860d043a 0x78c2b481b7135e 0x17f44018655123e))))) (q (q (q (q (w 0x1aa435186ad0c7a 0x94c11f83e1118e 0x42c3af8251049e 0x15c1bb410b87be) (w 0x3cc4dc41e386be 0x27c02e81e706ee 0x78c2e487ad0bca 0x1aa42fe863d0752)) (q (w 0x1844114818f0456 0x10742cc823f036e 0x1a8c401859b0836 0x79a02ec3e1118e) (w 0x1743af405780ae 0x1763b583df0216 0xe42ea84bd0459 0x177c0b3805f0076))) (q (q (w 0x161201dc5c90f5a 0xe5c364409f847e 0xf7c4d9868c8217 0x177c000805e82cf) (w 0x1eb201dc5c90076 0x15e20c7c5c51062 0x1d2c109810b8216 0x1741ef868d02ce)) (q (w 0x25b402f405d8dc6 0x78e085876682cf 0x8761f585b10c8d 0x166a116c96f0d99) (w 0x105c13cc8c71096 0xf4c3ae43eb87a6 0x180c35788c7097b 0x1d7c02e83df0d12)))) (q (q (q (w 0xf8448545df8dc6 0x180e4aa84428bcb 0x179446386ad0caa 0x84c1ef805d03c6) (w 0x1b2a0f1c5df042a 0x26c4ac460d92de 0xebc1d885970642 0x1a8c2ea85d71006)) (q (w 0xf5c1ad88c70d52 0x1b344b789550e9e 0x9440f1876d0ef6 0x1740db83df04a6) (w 0x78e2ef8213042a 0x9e2323c84b118d 0x1dbc30689550bca 0xf5c323427987d6))) (q (q (w 0x25bc4aa874f0b36 0x9e43b6877b0d9a 0xf7c10a821303c6 0x78e37185df00ba) (w 0x1ab432a86030efd 0x1740f18773118e 0x25642ea405d87be 0xebc04d82270642)) (q (w 0x1aa435185d70762 0x89e120858483c7 0x1eb202ec05d0df9 0x22a213cc25304a2) (w 0x17ec45443df809e 0x192421143eb8d2a 0xfac4bd44238b92 0x1726060838887d7)))))))) (q (q (q (q (q (q (q (w 0x177e060804100e1 0x32301c0dd0795 0xb7c1d9460d85e6 0x192604b83b08c8f) (w 0x744344c46f0acd 0x1dce3dc87668d5f 0x159a324c3d50c91 0x1b8a0e9c36d03a6)) (q (w 0x180c1e24831842a 0x98c16082908c07 0x19362eb864c90ff 0x22a646388bf0881) (w 0x145414e86691081 0x238e1f0874a8cd3 0x16b2485c6a50d69 0x166a02bc11500ae))) (q (q (w 0xfdc1c2490b9216 0x11643c4491f86ca 0xf1c2ef838892b3 0x171408988f092db) (w 0xc0c148497b8c3a 0x4b44a949b384ca 0x110445f85829373 0x270630f85c6937f)) (q (w 0xf944e1c2430b0d 0x271e141899c938b 0x8f40f287c11101 0x18da088c1b70222) (w 0x1184321423d803a 0x272627d85988f83 0x1d2c200c4010b1d 0x117422f81109397)))) (q (q (q (w 0x271c0f283730c86 0x20b402e89cb022a 0x15b434a85fb036e 0x4463b38769042a) (w 0x16621b9c2811105 0x17324e3c2510a12 0x10144ae49cb8fa2 0x44437149cd8b1e)) (q (w 0x180630083788223 0x273e134832d0555 0x25da4d8c05b1361 0x7943b185ff0fa2) (w 0x454109805b139a 0xe741c786c90e96 0x1743b481b70af2 0x17a088c6e30222))) (q (q (w 0xeba02fc09b012e 0x25f204bc6a30bae 0x53a04dc3db07ba 0x6c142854d056e) (w 0x17b402a81330076 0x1eb42e9861d0b5a 0x17f40db81e70be6 0x11dc22e845f133a)) (q (w 0x191a00dc65d022a 0x18bc0f1805f0602 0x1a0c3d6801b0bb6 0x1a8c2eb86110d56) (w 0x26742fe81b703ce 0x45423b845d0ab2 0x94c11f86a90cba 0x1a341098251049e))))) (q (q (q (q (w 0x165c2838501114a 0x11da00dc6a31006 0x94c3d6811500ae 0x1aa42fe865d04a2) (w 0x165c28381b7047e 0x27c00d86a31006 0x6e11f890b0eca 0x13ba01dc3d70e95)) (q (w 0x1d9400d8595047e 0x15e11f86a480ab 0x117406680390f5d 0x79c114822b01ee) (w 0x19742fe861108ee 0x4542c286a90d46 0x15c35a89c7064a 0x1d9402a823f036e))) (q (q (w 0x1b8c00dc1110036 0x17e228858e80ab 0x1d2a07bc41f0b2d 0x15e2088c579071e) (w 0xe3c2bc405f80be 0x17e02f8768829f 0x1f0a0f1c5631275 0x4ec0ae41e788c2)) (q (w 0xc8c06887ac8453 0x11a4235800c88a3 0x20d4331854889df 0x15222edc5010322) (w 0x171422845f38a02 0x9fc05e85db08a3 0x160c2c285990302 0x205c40187ed08ea)))) (q (q (q (w 0x1a0433f867d0cba 0x17fe2f9850108b2 0x197434182b508e9 0x17fc2cb86b70d72) (w 0x152215ac50108b2 0x17fe28086b90d06 0x1876191825b053d 0x160c17f843f0681)) (q (w 0x187423a87d10d56 0x173c2d986330c4a 0x176c06884590a8e 0x165c19182b50b32) (w 0x114215ac5010bfe 0x114618080bd0302 0x1fb423a85830b0a 0x1a0433f865d102e))) (q (q (w 0x176c2cb8459056a 0xad628085ff0b32 0x604440831b0b9d 0x1fb42c28547017a) (w 0xc0441688170d02 0x20bc2df86651162 0x3442ed82b508fe 0x14042ff85990b2e)) (q (w 0x6e432142b588b2 0x9142c245b388be 0x16fe2338994848b 0x18d22edc9cb08e9) (w 0x25da2ffc34112f6 0x19fa30ec45b1396 0x1ffc2b64625905a 0x199424046478a8e)))))) (q (q (q (q (q (w 0x19f632186068cc7 0x13ca352c35b1305 0x7ba279c021003e 0x45c44f47af80da) (w 0x1f0e19783ca822f 0x1eea485c6870d45 0x168249dc28304f6 0x1564300497b8a5a)) (q (w 0x45414087ef03ca 0x117422f85a68c03 0x181c41684749307 0x265622c812d12a6) (w 0x196a4e5c1150cb5 0x274610a811508b6 0x16624e9c17709ad 0x16124eac2551222))) (q (q (w 0x106c2cb49d790ae 0x94c48649d98a0e 0x276e0cd81b0921b 0x168a4eec6870d25) (w 0x185412449df885a 0xf8443942498b62 0x185622d87a68b63 0x160a12ec25d05b9)) (q (w 0x38c04142dd87ce 0xe224f0c0930107 0xc042c149e386ca 0x166a4f3c99d13cb) (w 0x33e12b81fb019e 0xd020fdc3210765 0x14442e742578636 0x27ae0a2849893d3)))) (q (q (q (w 0x108a4f6c4fb0fcd 0x16ba4f7c59b064a 0x128c2bd49f184f6 0x27d60bb823893e7) (w 0xdda4fbc32308fd 0x1eea4fcc35b07ae 0xc641a2427584ea 0x27ee0dd8642868b)) (q (w 0x27f6299842f0b49 0xf144ffc33709a9 0x8a625182289403 0x280e178852109a9) (w 0x80a502c34d0aad 0xadc2a6407580ea 0x9dc22e84788407 0x281e285859884ef))) (q (q (w 0x454300855b0fdd 0x28261eb884e8c03 0x166a505c1a10b41 0xf742c34a0d8842) (w 0xa044058600941f 0x284606d807e8c03 0x274e233853113a5 0x792300c05b0c01)) (q (w 0x1eea509c10f0372 0x285e0898a15821a 0x28563f6861b1429 0x28661aa849d0599) (w 0x5ea50dc12103d9 0x27742b54a1d830a 0xa4250fc45b13bb 0x30c11a4a218622))))) (q (q (q (q (w 0x1d844dc87269447 0x28962b281fe9373 0x1f0e1b287c310cd 0x1ed40fc84f710a1) (w 0x1f6c4414851849e 0x127c27a4a278ada 0x124424c81451453 0x7240f1830704d2)) (q (w 0x119c0e5800d038e 0x14e42d04a2b839a 0x28be09c8492945b 0x28c61aa838d08a9) (w 0xebc06580b70139 0x13a42c6409d8766 0x1eba05bc58f080a 0xd844c544058392))) (q (q (w 0x13a60bc84da86c3 0xa3c4c5c00900e5 0x2614396428f8192 0x159a519c70d0e6a) (w 0x23fc0a24a358392 0x28861338a20946f 0x21e251cc2670521 0x189423a4a3b87c2)) (q (w 0x28f619f82810a8e 0x236647383e111b1 0xa5251fc0af0795 0xf5c2c14a4184ce) (w 0x291643a89309487 0x7a2523c5630401 0x17ec40b82471232 0x15ac3ed84789233)))) (q (q (q (w 0x292e02d889a9493 0x1f52526c2f30789 0x9542cc47d586da 0xdac2b342558a12) (w 0x8044b58204949f 0xf9c13e837492d7 0x29461f4858684fb 0x1712529c0070161)) (q (w 0x159a52ac3dd07b6 0x4240f64a57845e 0x296e22d847714b3 0x1c252ec1c703fd) (w 0x64445d40718012 0x11da52fc5170b32 0xaaa078c45f01e2 0x147c2d04a6184d2))) (q (q (w 0x29960bc84d694c7 0x482533c04f03e9 0x116451d4a6981f6 0x406080814494d7) (w 0x2102536c06d03e1 0x240584a6f8836 0x105c1e9844094e3 0x29ce02781ee8883)) (q (w 0x284253ac24f12a5 0x21840194a11808a 0x287607d8a1c90c3 0x13a24dbc19d136d) (w 0x11ac4a144e988de 0x226623088989287 0x1a4249ec3371279 0x8544e5469184ce))))))) (q (q (q (q (q (q (w 0x29de2c9805c9397 0x6a02ac1d900a9 0x116443c401b8b26 0x102c010840e90f3) (w 0x14ec018853c8817 0x14ee0608024881f 0x15229ec4b91261 0x52c00d40558b26)) (q (w 0x21460de88508037 0xca53cc5e50b05 0x14d42d04a7b8342 0x8e407f814694fb) (w 0x30c187841294ff 0x2a0643583cd078a 0x17943a783d70ed9 0x2a0e22c88768bcb))) (q (q (w 0x2c2542c45908e9 0x7c2094a87808a 0x2a2e08a86dc9513 0x209a546c90b0b05) (w 0xc844364a8f8732 0x166c2cb83af032a 0x1f8a548c8030bae 0x1ad42ce4a9385aa)) (q (w 0xa044174a958c86 0x2a5e09a815c905f 0x1c1209bc13703fd 0x156446e4705856a) (w 0x4b409781189533 0x287e0de8a1e825f 0x1692543c0db150d 0x2403f45398a72)))) (q (q (q (w 0x16960ea800c80ff 0x5f254dc4a30925 0x5ea54ec00b05de 0x2a7e26d84d5033e) (w 0x92550c3f50795 0x5121ffc3ff0806 0x16f40a644038342 0x116408a84790cc2)) (q (w 0xaea330c207025a 0x2a1a19ec29d067a 0x1ac3594aa38186 0x2a960c681f480d7) (w 0x2a9e18883130711 0x2aa621784310065 0x2aae1fc83f50049 0x127429382a7092d))) (q (q (w 0x2abe0538024955b 0x2ac6118823302e2 0x2ace3bd83d10edd 0x21b255ac16d0461) (w 0x1302436c599064a 0x3740194ab782be 0x5d60ba80329573 0xca55dc8f50ebd)) (q (w 0xad43b049df93be 0x1eb452a8582957b 0x89c2cd83250842 0x200c4e38695102e) (w 0x26c2c14a558d26 0x141c07b409b844e 0x205c4018a550136 0x125204dc6950d26))))) (q (q (q (q (w 0x7b207bc49312ea 0x16dc44749758236 0xe4c2bd45b78a16 0xe7c2594a55895a) (w 0x3255fc5770af2 0xbac0124ac186da 0x219c561c3c5014e 0x2b0c1e34ac586ca)) (q (w 0x144e28989e89587 0x5f24f4c1ab1209 0x65c0ea81b109be 0x940618a230466) (w 0x32061c3130316 0x2b1e0e684df8396 0xe12564c12103e9 0x21821c8c39107fe))) (q (q (w 0x542430c4930286 0x21a0a8c219001e 0x86400785731052 0x1cc00f8120810f) (w 0xd1415e482983da 0x32403942b98572 0xce41848270857b 0x71c47742e185c2)) (q (w 0x2b2e1798a9e868b 0xca566c5e90b8d 0x812567c5310a5e 0xa943d14ad180f6) (w 0x47c0fa47a3894a 0x2b560e2868695a7 0x1d7254bc11b152d 0x2b661ba8ad786b6)))) (q (q (q (w 0xd943e182f70795 0x4ac287848095b7 0x1304337866495bb 0x92c12687ac95bf) (w 0x29361b58a4c8497 0x24fa570c45b0bb5 0x28c2571c02505d6 0xbfc10e4ae587da)) (q (w 0x2ba60e485de95cf 0x2bae34a856b0ecd 0x20b4576c8830ec5 0x2bbe2748aeb95d6) (w 0xce2578c46b0acd 0x213a207c4e9081e 0x1984384484f87c2 0x19863c386f10e3e))) (q (q (w 0x1e24499862511cd 0x239e3bf87490f22 0x1dfa579c56b0f09 0x1e6c3ce875b109e) (w 0x15ac3ed8932909f 0x20fc29e47db8f36 0x20fe3c68785140e 0x14f438181150dd5)) (q (w 0x2bd632e869f08f2 0x1d4257bc6b70b35 0x120257cc7530b6e 0x220c3c7448188c2) (w 0x2bf6163838495f7 0x2c257fc05d0e65 0xad43974b018182 0x2c0e02e87350e56)))))) (q (q (q (q (q (w 0x20fc3cd4b0595fe 0x6e00d8706907f 0x1cc2383c5010ec1 0x79a583c05d12ae) (w 0x24cc09686590fe2 0x1e243c887970e42 0x5cc08341e78de6 0x2c260748024820f)) (q (w 0x2c2e16082630525 0x2c361628309052d 0x1dfa587c2b50f25 0x1d243ce878914d6) (w 0x2af43b24b118eb6 0x1045804abd8ed2 0x1dfc22d8a3a9627 0x1d6c3c887490f3a))) (q (q (w 0x2c5e057800c962b 0x128c4f54b198796 0x2b065608b1893d7 0x1cc436e89d10ded) (w 0xaaa4e8c05d0e5a 0x2c6e1608b1984c6 0x1e5a545ca8b0ded 0xc421c48e791ce)) (q (w 0x2c7e132800c963b 0x2c8639380550df9 0x26e638989b90dc5 0x1cc43cd801b0ddd) (w 0x1cac51986dc8037 0x28ce1b68a3e8ddf 0x28fe3ea8b1f0789 0x1e6c3cc8b0f0f09)))) (q (q (q (w 0x26cc5898afc961f 0x2c8e1b283c5078e 0x32592c1ad0049 0x2ca65268b278faa) (w 0x1da22edc1bd0bb5 0x21dc3cc4a45948a 0x7d408e800c9657 0x136026800c965b)) (q (w 0x1da2597c05d0e4d 0x116459546978d2e 0x10bc01947858f0a 0x1d8446c87649657) (w 0x236639c875f0ec6 0x1cd2598c3f30049 0x7340064b3380ba 0x150a59ac567086e))) (q (q (w 0x2cde1db84d5066e 0x1a1259cc1c903e5 0x8da342c42f0a66 0x12ac1484b3b962e) (w 0x2cfe0b884da967b 0x19fc2a485830f29 0x11d43e8882d0d56 0x2d0e1398aea9683)) (q (w 0xce25a2c4a70521 0x142c3c54b47884a 0x152c3b247838f06 0x152e2cc86b90d06) (w 0x1e0c28084fb0f01 0xbda2a5c54b0f07 0x2d261e28b23005e 0x218a5a5c3ed10c5))))) (q (q (q (q (w 0x4543844b4d87ee 0x2aa62958aa8969f 0x93c41f4b518b46 0xf1238ec7310e3a) (w 0x20fe4d98291061e 0x1cb25a9c8830e31 0x93c4dc4b559106 0x1f6430286ef16a6)) (q (w 0x1a5434d8693105a 0x1152377c94b0ad6 0x1fe222ac2c7058a 0x24cc36b87d10422) (w 0x7ba3cdc79b0e42 0x26d44e88b490702 0x21d449947f99502 0x1bbc38e48758f3a))) (q (q (w 0x278634789e08ddf 0xe0443a89d10dde 0x2a043fc8b49079e 0x20fc16482c704e6) (w 0x1bbc5a584548ddf 0x2d4441f849d0956 0x2d4c1278b548ddf 0x1ccc127871e8ff3)) (q (w 0x1a5441689308e67 0x166a5aac7670ad6 0x1a4c41688030ff2 0x1c742b587f98d2a) (w 0x1fe44a5856c96af 0x1f6a38ec79b0e3a 0x1a3c4e8479b96ae 0x2d5c24f8b5496af)))) (q (q (q (w 0xa4c0108aa1126a 0x2d5613989b30522 0x10e401881470409 0x24d454380dd000e) (w 0xa5443583cb0042 0x24d456d4b5790c6 0x3e40f8838100de 0x1a3c0068927040a)) (q (w 0x2742493c9b513a2 0x2d5c49389b50f5e 0x2a1c0208092924f 0x21ac01083cb126a) (w 0x105438e8863052a 0x1a3c26f4b5784e6 0x1f6c3fc8b070f5e 0x12ac493871d16ae))) (q (q (w 0x2d5416382c9093a 0x1bbc20a8b5104e6 0x137e0d480328593 0xb2438ec429084a) (w 0x2d2443542c98dde 0x219414946ef878a 0x37458947f98592 0x247e56d891f124f)) (q (w 0x127445580490acd 0x21ac1e58021126a 0x1fe4163891f052a 0x1261648b4d0dde) (w 0xf24164c0d50161 0x2be402785a88ddf 0x27440ff812710d2 0x16a620a869f001a))))))))) (q (q (q (q (q (q (q (q (w 0x7fc006813d0065 0x1f6c2d48429084a 0x8437784150f36 0xa4c435849d0956) (w 0xd941b68863052a 0x2d4402483590aca 0x5bc006404984e6 0xf1c29d8041027b)) (q (w 0x1e6e53180488b53 0x26cc25a851d115d 0xf1449383ca8fb7 0x94033800c8ff3) (w 0x4f609e802490d3 0x5ea051c0a30156 0x135426c846f0352 0x2ae14a886b0046))) (q (q (w 0x22ae237817509ad 0x10e4457c1ad1611 0x2c8c1c287f905e2 0xb1c3cd80ab051a) (w 0x12429180490fb6 0x136458e817a8157 0x2ae0d780aa8fb7 0x1bdc39582150ff9)) (q (w 0x17439886dd1516 0x1bc034813c8e63 0x219c1c284290e62 0x21ac3cd82730146) (w 0x127416382eb167a 0x12405586031366 0x6b455540ab8aa2 0x2ae0558863027b)))) (q (q (q (w 0x1152398c1ed0e61 0x3ec0ba87310852 0x136c54f851f0a42 0x8c24e84ab09aa) (w 0x218c14a829310d6 0x2ac2b0856506ca 0x1bfa024c04904e6 0x47c0f640ab813e)) (q (w 0x180c0ba8a9e88ab 0xa54435802309b6 0x147e233892310c6 0x1bdc23d82151001) (w 0x17400d86dd1516 0x6c2338b348037 0x9cc258897b0962 0x2ae200dcb430092))) (q (q (w 0x20fc26a8aa10a62 0x119c28f89b30522 0x150a28fc4a51246 0xe1459185a9005a) (w 0x1da22d4c3c505e2 0xf3c587873190e6 0x2a0414682c70b52 0x6c28f85a3095e)) (q (w 0x1e123cdc0491686 0x1e643bd875707c2 0x1c54f845710f6 0x8401183cb126a) (w 0x9cc431829510d6 0x14d4455800c8f0b 0xca033c0670066 0xe1403380250346))))) (q (q (q (q (w 0x1e6c2188785051a 0xb1c16082c50d0a 0x2d0c00d851f095e 0x14d44a840678092) (w 0x19c55583b70066 0xb1434287850862 0x147c257879b0582 0x19e0248b430036)) (q (w 0x5ea0d1c5350065 0x1f6a160c4d90062 0x180c49a8007125a 0x21ac01080230796) (w 0x11d2162c863052a 0x200c2cb868592b2 0x1e1634a8693105a 0x1f6e395892f0e2d))) (q (q (w 0x140438d892f0e5d 0x20b440186850fb6 0x1a1634a86930f0a 0x2c3c3b488cf0709) (w 0x1e141c087f88f0b 0x19c162843905e2 0x147c25782c70f36 0x6e0248b430036)) (q (w 0x6a033c6850ad5 0x2c8a00dc79b01b2 0xf141e3886b01aa 0x21aa162cb4b084e) (w 0x6c5a583c51646 0x135c0ce84988a3f 0x2c6c01984670a62 0x2d0c00d851f084a)))) (q (q (q (w 0x13540cf84da8d0b 0x135c0b588688f0b 0x66c3c282eb1156 0x1e144358033070a) (w 0x19a0b5c0331696 0x158c20a8273026e 0x2c3c01982c702d6 0x109434284af0962)) (q (w 0x2d0c00d82c50a3e 0x3541e340678092 0x6c5a580670852 0x5d419b83c88037) (w 0x60411e40678162 0x161421f8257017a 0x1ccc439854708f6 0x200c2cb85990eca))) (q (q (w 0x1a4c41688170d06 0x1d9c2b586950d36 0xd642968a25109e 0x4de27b82b306ca) (w 0x150c21880d50791 0x1bba09bc02f026e 0x3fc03381370852 0x135426d8785153e)) (q (w 0x21ac010802305f2 0xdb443182950526 0x2d0c00d856106ca 0x162a00dc04904e6) (w 0xfc0064049969a 0x6e024801a80cf 0x4de01989430019 0x1d7a08ccacd0231)))))) (q (q (q (q (q (w 0x1c9c463816b91c6 0x95e17889fe847b 0x2342162c2f11401 0x229439744af817e) (w 0x116022800c8963 0x12c649b84b10e59 0x234228fc07b0065 0x1a162b283cb0c06)) (q (w 0x1bbe3ca83e10ef1 0x16823cdc16b0ed1 0x8c25384ad13b6 0x1ff600d82950526) (w 0x24d40198a7d0095 0x845508431085e 0xd944d98291107e 0x20fe16385789003))) (q (q (w 0x1ff600d87fd1002 0x1a142b384850b41 0xa4c010830f06ca 0x1ff425089b30522) (w 0xe742bc44858036 0xbdc0178b128d0b 0xbde1b287f915b6 0x1ff600d883f0525)) (q (w 0x7fa400c01b029e 0x24b40b741438286 0x200424285a9001a 0xe14037802500d2) (w 0x1ff414682c706ca 0x1ff41b2838505ee 0x2cb4555416f858e 0x1ff4347816f0702)))) (q (q (q (w 0x121400d84ad160a 0x1fe41c2416f9002 0x5ec26c42f786ca 0x1c160804a8b53) (w 0x180c49689350872 0xb061b283c50796 0xb0241fcabd11cd 0xa440108023061e)) (q (w 0x1ff4242816f1366 0xc4495416f9002 0xc429085a88583 0x24d421c80070096) (w 0xc3c1e283cb0c06 0x2d144d980210046 0xd94242816f094e 0x12e400801b0ffa))) (q (q (w 0xe5c0d8802d01d9 0x84011830f05ee 0x126c25189b30522 0x1ff4400804b0942) (w 0x150a00dc0490036 0x32024c4d50f0a 0x41c019404b89d2 0x5be52f85d0820f)) (q (w 0x32242c9d30065 0xf843a944e995de 0x8c407d81ec8a43 0x21ac519800d0392) (w 0x322a1c8630036 0x3f42ec45a98f42 0x6c2a18365146a 0xd941c28069001a))))) (q (q (q (q (w 0x3f400647a18a86 0x26cc0f885671466 0x7243d082c706fe 0x3f62a183650036) (w 0xe0455588fb1671 0x6c0e4854301fa 0x150e0bc823881fb 0x13a2377c6ef0ea9)) (q (w 0x21ac1b6801b04e6 0x2d3c37844e986ca 0x1ff625082928f43 0x168421789450a7d) (w 0x103c08348018b46 0x158411988ff077e 0x2004006440f8aca 0x4941b685650ac2))) (q (q (w 0xa5401187fd01fa 0xd9414984ad094e 0x2b4207480189d2 0x159400d800d0466) (w 0x2c2c4358b0d06da 0xa4c2568125094e 0x200414a802301fa 0x12c1b284e90ffa)) (q (w 0x6c1b2836d10d6 0x11ac4cf81068097 0xcdc24c40fd83aa 0x7542b341078666) (w 0x75c2b3412588d6 0x2b411c440f801a 0x2aba400c03309d3 0xc0e1e283c70606)))) (q (q (q (w 0x150a427c7830b2d 0x1f14119454383aa 0x23e2431c3c10f8b 0xf04469486983aa) (w 0x295c26d487b8ac6 0x21a44318ac09157 0x1f1c11948638036 0x21a44318b26919f)) (q (w 0x4142b348638036 0x266456081d50462 0x23460ea8ab4820b 0x6c0828a3f0606) (w 0xca025c8630096 0xdac30182c50f0a 0xb160cc8498820b 0x99413381051685))) (q (q (w 0x45437043038096 0x67c24c48638df6 0x13ec51e48d3833a 0x11342bc48e388b6) (w 0x14ac01948f98606 0xa2c592491f885e 0xdac13283cb014e 0x222c3ba49238096)) (q (w 0x165c3a587630a16 0x24ae57a86a90d6e 0x198449bc1cf03fd 0x10e401881471256) (w 0x9cc2ec8b11082a 0x2c14b80230242 0xdac301891f0952 0x99413381051246))))))) (q (q (q (q (q (q (w 0xc0c24d84a70096 0x24d22c5c58b11f2 0x162c330c3cb017e 0x12c004836b04ca) (w 0x247e0d280248b17 0x248e441899d0dd5 0xb16259819b0589 0x248e49188830e05)) (q (w 0x27ac41f492b8cba 0x24c632e8930926b 0x9cc4a1c84f0d6e 0x2c13989eb03ce) (w 0x1aa20f3c26704c6 0x235c0f3492b9256 0x128c41f494584ce 0xcc19b8945095a))) (q (q (w 0x251620a836b04e6 0x1df2290c5210eed 0x1e3c3a3875911c6 0xc0c58e894492a3) (w 0x180c2c58267020a 0x23e4025826506d6 0x23164b788c4928b 0x247e2598287123d)) (q (w 0x12b43a588d90ed1 0xcc51688c5123e 0x4141818945085e 0x29c301858b04ce) (w 0x12c132836b0796 0x235c49a410591f2 0x98c00582730512 0x10a4019430384ce)))) (q (q (q (w 0xcdc2a0458b884a 0x23e65908b32918b 0x9941b580090cc1 0x8c0e38a1a8cc3) (w 0x2c0a48fc29711f2 0x247c250814714ba 0x79e3b4800b03ce 0x12a48fc9510f29)) (q (w 0x16441e281050cc2 0x12e025836b04ca 0x4160ea816d0471 0xee455586618f8a) (w 0x12c00d830f052a 0x1dac3b98596926b 0x13dc0198431082a 0xedc3d282570f0a))) (q (q (w 0x95e49a82670096 0x12c1e787310ecd 0x95e12b8b428e63 0xc3c253813d052d) (w 0x6a3b9c04b04ae 0x250c43a49358cc2 0x162c14b87850942 0x9cc5a583ed04ce)) (q (w 0xedc20a830f079e 0x21d63b982570096 0x1e9426c81710035 0x24d21dbc04b076e) (w 0x230a49ac04b0772 0xedc3b488e70f06 0x10541e78273125a 0x2aac49a82890ee6))))) (q (q (q (q (w 0x1efa1dbc8750096 0x12c55589350306 0xc0c46f88f891cf 0x128c47388c513d6) (w 0x24d40058267076e 0x95c1da83811556 0x12c187887f0ee6 0x79a181c8750582)) (q (w 0x24b459b817d1446 0x2c25684a1003e 0xa5452082970826 0xc3c43a82c10606) (w 0x1dcc12b804b082a 0x15e412b41e78b1a 0x104a12bc04b06fa 0x12c1878257018e))) (q (q (w 0x79e2c681e7122a 0x198212bc4a1052d 0x4f40254303877a 0x8cc0eb8b1e876b) (w 0x2cfa082c3cd020a 0x2c5c11943038606 0x2aac181856308de 0x2ce40e488fa8607)) (q (w 0xc0c0b887be876f 0x234400643039556 0x20fc0828289015e 0x2aac1b282730606) (w 0x12c1f683b507ee 0x124522410583ce 0x99c1e680b1005e 0x41400d800904ca)))) (q (q (q (w 0xfe41b283cf04e6 0x79c02583b507ee 0x2d1a024c1e70b46 0xeec11940b1869a) (w 0x4b424041058aca 0x1b8c3b087630e26 0x9cc59f8a4484cf 0x944358a41079e)) (q (w 0xdac0f38a8107e6 0x12c1878049052a 0x21ac1e680090592 0xdac0f38a8107e6) (w 0x12c1878049052a 0x2cfc57540498b1a 0xc3c139886b1482 0x12c39883f707f6))) (q (q (w 0xb2600482c8852b 0xdac0f38265079a 0x1cc414a801b07fa 0x2b41e6401b8096) (w 0x2d0214ac36b0066 0x24ac2c1878f08b6 0xb141db89eb09ee 0xf3c13988ab11ae)) (q (w 0xe0443f84a30936 0xa4400583f71556 0x28e44d981e7079a 0xc3c12b83650942) (w 0xb16024801b0096 0xf3416282c90521 0xfe41b289b303ce 0x1284025830f04ae)))))) (q (q (q (q (q (w 0x2a2200dc0490036 0xbb401940498046 0xe2403683a68097 0x142c3b141e78706) (w 0xa461f6838284af 0x8ca162c3ef1661 0xb541e242c9815e 0xb9c0124303879e)) (q (w 0xdac1e383c5014e 0xed65558388874f 0x17da1dbc84d0b31 0xf8439e43bd83ae) (w 0x2aac43343f78e6e 0x17de0c3823087fb 0x15941b587e1046d 0x1692330ca330796))) (q (q (w 0x16961798237077a 0xed2266c661099a 0x1e7a1dac36500de 0x1e4006466186ca) (w 0x19861ca86608e63 0x1b423b9c06913c5 0x2a4c1e2479f8432 0x19bc40b8583079e)) (q (w 0x8ec12f84c68fc3 0xa7a11dc1c5044a 0x190a12fc32304c2 0x188c12c825f0476) (w 0x4ac01585d30c32 0x344191866f025a 0x296a11dca070a16 0x8ec44c425f905a)))) (q (q (q (w 0x1a4c3ec8803111e 0x1a7c159856b0d36 0x281a11dc8cb10aa 0x161444c8a5f08a2) (w 0x200c44f853d0b06 0x1a4c41688170fb2 0x1f82130c6950d36 0x15aa228c25f0aca)) (q (w 0x199c27586f104c2 0x1d8425a850b0476 0x4a414f84828477 0x8ec3b141298006) (w 0x9860c28a688477 0xa461b2838d0521 0x7431b83430889 0x131e1238a508907))) (q (q (w 0x4a44c789fb0b5d 0x22042e3827b0c42 0x45426384790b8a 0x186c34d87d9102e) (w 0x116434a882d110a 0x20b44f28a848253 0xfbc18a4621902e 0x32311c4e105d6)) (q (w 0x188c45746378f7e 0x22ea41fc3550ccf 0x20fa095c12b0a2e 0x8ec34a882d1192) (w 0x20fe2b584b508b2 0x173c3198343088d 0x106c20e83e10687 0x1a7432a82b30ebe))))) (q (q (q (q (w 0x1f6409586950c42 0x15143a587690d36 0x111e2b5883f096a 0x1a5441688c90ccd) (w 0x18ce2b5835508b2 0x199e34a88171115 0x1bc431985b10dcd 0x8ec25a84470dc2)) (q (w 0x138400d8622888f 0x16640c8814c8c47 0x111c3b041918326 0x724558419389d6) (w 0xd5431188ae888f 0x20fe11d84b50c67 0x25f4435c3e91385 0x222c37f84470e52))) (q (q (w 0x205c310861b0252 0x200c2cd8695105a 0x21fe3b488758d26 0x15b440785150476) (w 0x12d41598193107e 0x3402081f29133 0x205c094888b0dfe 0x15b434a880f0a2a)) (q (w 0x1040f78afe8253 0x484094800d0592 0x158c237846d079a 0x8c1758ae30ac2) (w 0x13dc11d88990042 0xacc0c9883f101e 0xacc43f4129896a 0x2266121897c90ff)))) (q (q (q (w 0x161c44582330e52 0x1a5441688170c36 0x161e34988030b36 0xee42c384430ef9) (w 0x2b8c18a8563079e 0xbe427082eb06a2 0x4a443f80210046 0x145441686551192)) (q (w 0x203c34a869d09ee 0x64c11d84b50ada 0x21d2094c83f08b2 0x1a4c40188410566) (w 0x20fc11d84b50ed2 0x7b437f43b98326 0x1e43fd45879116 0x1c7c38486d5001a))) (q (q (w 0x11bc23681210b0e 0x840118ae30ac6 0x200c2cb84f70772 0x8ec34a8693102e) (w 0x854107883f0326 0x1e62b581290432 0x120a094c9c512f9 0x1954474861b1082)) (q (w 0x209441686211006 0xee634a86930d3a 0x1e43ac874f0ad6 0x64c25a82b30a8a) (w 0x11fa03cc6e3107e 0x13ac03c41938632 0x15ac333877480f3 0x13ac3c387510c66)))))))) (q (q (q (q (q (q (q (w 0x1e611d84b500f2 0x1dcc4f180a31601 0x2b12051c867149a 0x10542c3c13d035a) (w 0x1d7c20e83428c67 0x1da419282b30c42 0x195420a80a3079e 0x1f6409586950d3a)) (q (w 0xd0e2cc84f70d36 0xd0c02e88b90ded 0x108a1a1c695105a 0xac30c82590252) (w 0x186c310832301a2 0x165423f88b50ed2 0x1f6409586330686 0x1a5434d882d102e))) (q (q (w 0x105457285450752 0x116425a823b00f2 0x1b8c3dc856b0036 0x116446489e28057) (w 0x2aac1fe853b10ba 0x1e420a802b09c6 0xfd418a402b8476 0x13841758351051a)) (q (w 0x344015876081a3 0xae25a823b00f2 0x96600d82910969 0x1a3c0c2811d0c6d) (w 0x1c5405a8895004a 0x111c394892f12fa 0x20b4310861b0772 0x200c2cd88410d2a)))) (q (q (q (w 0x238444a40b58d26 0x111c05a8733023b 0x1a4c41688030b36 0x2d6159856b0d2a) (w 0x4f40d987d713c5 0x1ca408a82151562 0x183426a413d8dfe 0x2ac4434856303ae)) (q (w 0xee457f418581a2 0x165c27b813d030a 0x1a5434985fb1006 0x1742a280d10566) (w 0x6c12c80b50ad6 0x8ec03c80d10056 0x9205ac545096a 0x2104241817f076a))) (q (q (w 0x23a431088030caa 0x1a54349869d104a 0x61209ec2b30ad6 0x2ac20c2c59709ee) (w 0x20944ab828d839e 0x17436e81850d6e 0x2d437886e7027a 0x344015801b04b2)) (q (w 0x151425a823b00f2 0x25344a380a2816b 0x1f6c2c181c7079e 0x1a4c27b8803088e) (w 0x1b3c10c856d101e 0x6c42a8661102e 0x200c0c240a38f0e 0x1cac10a856d0d26))))) (q (q (q (q (w 0x1ba4051805d0e02 0x1e40688259016a 0xae01584b50476 0xd941da806f15f9) (w 0x29c26640a39556 0x1bdc4e586dc816b 0x1745558459016a 0x1caa068c4b50146)) (q (w 0x28c02e80d1016a 0x138c48e8aab01d2 0x12d411d80790056 0x2b12015c07910ca) (w 0xac3b340799556 0x28e0938a5c8057 0x3205ac1d70591 0x29c1e640d18a86))) (q (q (w 0x61605a800c827b 0x8ee005846d1595 0x160a12cc10914cd 0x72c0f64291879e) (w 0xc8e00682c98236 0x170431a80110571 0xd4c31140118b8a 0xae0d7802a8573)) (q (w 0xde2094c2270251 0x156413e434383ba 0x77442c4351911a 0xed6003807283bb) (w 0x20b42fd89910c85 0xc542a783388773 0x6dc343444785c6 0x13361dc86648907)))) (q (q (q (w 0x116408a8207130a 0xac3b5453b836a 0x263c56a85a68057 0x1d9415a87688a9f) (w 0x1d5415a87588b83 0x186606281ee8c1b 0x191a311c2b50ef1 0x6ac1fd4633887e)) (q (w 0x13c60d584f08c6f 0x17ca015c02b0ec9 0xac2b5869b0d06 0x256c4c0402b8ec2) (w 0xae01587668be7 0xa7a323c1710779 0xac3b5429f92ce 0x1a0c28285488057))) (q (q (w 0x1986031800c8a0b 0x1e3a333c8690019 0x2474501468f8a42 0x1cce10787128def) (w 0xc141e647738dc6 0x1ee606a8b128f1f 0x7d23ebc79b0b05 0x168c01547db8236)) (q (w 0x2176178868a907f 0x1bf2322c2f10c89 0xb429f423d847a 0xc0423a4867805e) (w 0x1d8427c876490eb 0xf1455183cc90ff 0x95e12b876a9157 0x20441c787b90709)))))) (q (q (q (q (q (w 0x22aa3dcc36507da 0x49c10281ff0aca 0x1f8c133888f05aa 0x24c432c86710fe2) (w 0x1d2c12b82810a7a 0x1dac3b087390ec6 0x20fc25484a70f72 0x1aa43eb42578b46)) (q (w 0x1d2c39c82811262 0x93c106899485ab 0x223c09381fe8a7b 0x142c0e384510cca) (w 0x19c433282668ce3 0x1c9c285805d08a2 0x20fc25485a304ae 0x114433242578ec6))) (q (q (w 0x168c12b876a8ce3 0x19a12bc7610ed2 0x237c2b3820108da 0x17423ebc437038e) (w 0x174223fc47f0a2a 0x1164095847f053a 0x1d2a14ec90d0dc6 0x129c39c875f14d6)) (q (w 0x3e4006447f907e 0x22541b6836b144a 0x20aa408c7d70ba3 0x7bc0f6804f0212) (w 0x9641bc482b8502 0x1a1c32c86390fde 0x966140882b0366 0x1c4c36482810a79)))) (q (q (q (w 0x3ac39c86e30e96 0x84c40348119022 0x1bf40db823f100f 0x3ac371874b0d92) (w 0x204439c84590952 0x1c9c41f84a70952 0xa7223fc25708fe 0x1f6435b861b138a)) (q (w 0x182c304882d102e 0x83413f89b90c0e 0x1c4c364824f0a7a 0x1f5c4b7875f0dc6) (w 0xd9442484a900ba 0x20fc12b847f0f72 0x20fc25387390e4e 0x1b41cb89e0853b))) (q (q (w 0x1dac14e876888ff 0x17043b082571092 0xa762d1876a84af 0x22c4133425784ae) (w 0xe642bc42678d52 0x176e14085da8a7b 0x181e3b282b50ed5 0x182e3ad82810e91)) (q (w 0xe0a3dcc84b1115 0x20461b283ed071e 0x71c016814703fd 0x2126034800c9057) (w 0x212e3c184f90f21 0x1daa455c3930af1 0xc4c27a48b58b82 0x231635185889177))))) (q (q (q (q (w 0x1b02464c01b0705 0x1d82465c2070426 0x10c039425784ae 0x2afc0c68aa503da) (w 0x16342fc858f07f6 0x20fc12b804389d6 0x17e631b858e87f7 0xfee597825707f6)) (q (w 0x116439c8a3d0ebd 0x15144cd884b0e96 0x1a7c3c18a3c8c6f 0x1cfc3c1c5451336) (w 0x1e263a887890eea 0x1d943c486370ec9 0x20fc1fd84ad0952 0x168c12b83f104ae))) (q (q (w 0x95e2bb8257132e 0x1ce02080c100e5 0x1dfa1fdca991475 0x12a63be87750c46) (w 0x1802311c8070dc5 0xe742bf46018426 0x1836306875a8aff 0x18de3c28a1d09b5)) (q (w 0x12ba3c4c2810e45 0xe0414744af81aa 0x97617d825c851f 0x2502403c0311539) (w 0x11ac450483f88de 0x22862308adc9097 0x1632035c01f00d5 0x95c3b340c38186)))) (q (q (q (w 0xd5e186835691a3 0x172470c4ad0aed 0x239e0ec8aa9035e 0x1c9a474c39f104d) (w 0x66c2d048e791ce 0x23e621784310066 0x151c0788319053d 0x1da43c188351076)) (q (w 0x22c440b8683047a 0x1ae41af835d0cba 0x165c2f986b70d6a 0x1d2c3af87650a02) (w 0x239c47c87270ed6 0x1d84468841503b2 0x1d8c53e8032847b 0x8f64af823c8633))) (q (q (w 0x2a3c39c81af0c45 0x3ac11f81b70d92 0x1da421386070e96 0x8f41f888d1047a) (w 0x8f64af87610e4e 0x22fc459435d8ece 0x1406554825686bf 0x17ce52e8a0b0065)) (q (w 0x23642c188e104cd 0x1da43cd84b909f2 0x17cc3a583190eca 0x10e2fc804284cf) (w 0x10bc218850104cd 0x1bda133c04304ae 0x95a18cc7d70ac2 0x1ee4497450181b2))))))) (q (q (q (q (q (q (w 0x1d7c3b485f38e26 0x1d2c02184150ed6 0x1da22fcc25704ce 0xe8c035831905aa) (w 0x15dc2bc88e5094e 0x95c28084390bf2 0xb5639382670086 0xb54021c0431169)) (q (w 0xd743b086fd04ce 0x5740cc814884cf 0x99e13387668293 0x95a16ac1bd12d1) (w 0x10c3b043198e3a 0x10e12b84270632 0x4f6178813d0ded 0x22ea18cc46d149d))) (q (q (w 0x6d4485435d8092 0x140617984dc884f 0x14d40bb866708da 0x181e17982948bf3) (w 0x150c0168431030a 0x2bc4fa4623815a 0x168a0ebc5f903ae 0x188c01944318862)) (q (w 0x1d420ebc1d713fa 0xe9c00645f98c1a 0x188e12f86b48c1b 0xdd40e081bf13e1) (w 0x30a37bc63d0baa 0x129c2bb471d93d2 0x1d844d185c08ea3 0x1d4439c47838ed6)))) (q (q (q (w 0x1da43b0874b14d6 0x1ee63af878309d6 0x10bc0eb819b0a7d 0x1ee45a885a30b42) (w 0xa5a0ebc56904ce 0xdcc3bb42678622 0x754344442f8e7a 0x30e061858e8a7f)) (q (w 0xb4056817d0469 0x1a2610488b682fb 0x81c08a81b50999 0x133637987211112) (w 0x86010801f09e9 0x1c0438587050e11 0xb401786068e03 0x2b405a80d08c0f))) (q (q (w 0xb1456140d18c0e 0x1b3c15a86d28e0b 0x1cf655e876a8e17 0x1bf23dcc1d707e2) (w 0x1832021c23d0086 0x8f63ea817302d2 0x2c2306c2c5074d 0x1f7c0058033055a)) (q (w 0x142c41747df922e 0x7fc5088a7e905f 0x20d60e786851042 0x162c09e80d10065) (w 0xae455885630aca 0x3a42238024827b 0x6c16283a7055a 0x1b7a15cc34d035a))))) (q (q (q (q (w 0x1cfc38787410a76 0x1d844178762869b 0xa643a584cd069a 0x3402580b10dfa) (w 0x13cc3ef823103aa 0x2d407280330572 0x20d409e869f0b16 0x75c05b81af0aee)) (q (w 0x15442bb40b18f72 0x1ee40d487b90162 0x1edc07580728163 0x75c05881c903de) (w 0x10e0eb85690086 0x1ee2058c4f7076d 0x10e0eb8043151e 0x2de01183ef1585))) (q (q (w 0x10e021891503ad 0x4f624983350929 0xa66198832d0921 0xae624a8a7b0921) (w 0x126409b80ff09d1 0x4fc07f8800826f 0x26ec3bf413f8926 0xede2a089ea869b)) (q (w 0x111e02187d509dd 0x4dc2a0823d0461 0x8f602187c7001a 0x125424881a10a81) (w 0x3460688484899b 0x12163ea8a4d0ccd 0xbc1b5804b0789 0x269c3a0404b8062)))) (q (q (q (w 0xe9e0d283a689d3 0xe9c29dc7c70acd 0xe9e1e380ad0066 0xe9c3ea88690f91) (w 0x1f54155823c8aa3 0x8f62a883a706d6 0x162e2a0819f0461 0x3411e84a1027e)) (q (w 0xe9c2b2836b0aa2 0x126211ec7d50086 0xcb442584a3146e 0xe9e01883310532) (w 0x1d2a2a8c8ff0279 0x199e49587390502 0xc5419583270931 0x23fc118816d004a))) (q (q (w 0x163c27687c70526 0xa4c25085508527 0x341d383c9014e 0x111c11e84850096) (w 0x30a025c0430faa 0xd74068423d903a 0xa4e0258043047a 0x24ac44f828110c5)) (q (w 0x1ce4354865d034e 0x2c543b1891f0b06 0x160a193c4cd054a 0x128458a891f0cce) (w 0xcc51a83270946 0xf3c006817d06d6 0x8f405a804b0092 0x2bc2193c2930086)))))) (q (q (q (q (q (w 0x15040cf82390776 0x4fe0ea8043027e 0x1284155858b026d 0xc9c00581d5027e) (w 0x12c02180b50526 0x67e2778042827f 0x2a04149c2a90f61 0x67c02187cb001a)) (q (w 0x8cc1dd8566864f 0x12c09f832703aa 0x10c11e80b5033e 0x29c3e588128097) (w 0x2d4068891d001a 0xae4134800c81a3 0x4fe1e283c7015a 0x4fc024817d09bd))) (q (q (w 0x126c068800d06d6 0x34627580b50086 0x14a401980ad0465 0x10c24d80d103aa) (w 0x5f6140873881a3 0x124415488ff0019 0x13bc0688527027a 0x12c05a80430936)) (q (w 0x2d63c7889c8097 0x346198832d1095 0x67e178852f0fd1 0x2d605780b50fa9) (w 0xbcc01985310d15 0x181c20742b9801a 0xc9c32382b8864f 0x12c1f880b70e0a)))) (q (q (q (w 0x2de43487cb0086 0xa5215cc61d0dbd 0x4fc13482c5034a 0x1f2c26680b5001a) (w 0x4fe05b804b0086 0xb141db81690469 0x341e683c704d2 0xcc0568823016a)) (q (w 0x2d4006860d034a 0x12c05b8043027e 0x227c274413f8f96 0x754578804282d3) (w 0x75407d8230864f 0x15d41cc82aa81f7 0x4da1d3c4cd065b 0x2c003802d0a82))) (q (q (w 0x3ec07e413783aa 0xe9c25082ab026e 0x10c05b813f0016 0x138c26b40b78096) (w 0x183419640fb82e2 0x126c28e85bf01f6 0x340d6860c826f 0x2dc09b87cb016a)) (q (w 0x8da05ac0430096 0xaac24a813781fe 0xcc05685750732 0x2d400581d50a52) (w 0x12c02180b70936 0x1f2c16283c4816b 0x67c178852f0c8a 0x4fe08a86de816f))))) (q (q (q (q (w 0xe6416888f30029 0x124419582970afe 0x2bc00682a904e2 0xa641e283cd07de) (w 0x61211bc7cb0086 0x8dc276801b0526 0x2d405b83f10f96 0xc9c11bc0430096)) (q (w 0xf0c1a48024864f 0x8c4119816d014e 0x1ff4276810503aa 0x8dc00583270aee) (w 0x12c05a80b707e2 0x12e02189710086 0x2d623584690309 0x124a025c0430096))) (q (q (w 0x169205bc19b0332 0x14c40bb84dd0782 0xcc0b98238820b 0xccc19b849082db) (w 0x5cc05b803282e7 0x8d205bc0430096 0x61646982710782 0x29c012844f0629)) (q (w 0x6c0c282690796 0x109401980b709da 0x61616280430096 0x3415588d30779) (w 0x109401981a5030a 0x10c05b84a10096 0x66e1498438830b 0xb0408388230289)))) (q (q (q (w 0x66c00680af0872 0x6c251804b030a 0x49402180b709da 0x4dc08340af8086) (w 0xdb41df800d02da 0x10c057856506d6 0x2be021823d0096 0x10c21281050065)) (q (w 0x4de0b98438816f 0x128c08388d70289 0x4dc0828033020a 0x10c02580af016e) (w 0x2dc0cf8032816f 0x2bc0258043020a 0x10940b687ca816f 0x10e2082c3bf0aca))) (q (q (w 0xdb4082800d033e 0x10c05780b706d6 0x13ec3b240af8096 0x4163b188c3016f) (w 0x25c402580d9015d 0x2d4021404b8086 0x28b4595404b8096 0x10c402580430b46)) (q (w 0x14c426e404b8096 0x2d641481ee815f 0x151a083c531145d 0x4de19f89770c4a) (w 0xca0b6c4b30aed 0x288426e4173834e 0x6164d984d91366 0x66e1c189b305ed)))))))))) (q (q (q (q (w 0x1be20cfc65d0fd9 0x74457841a59166 0x8de234856683ab 0x224a055c0ab0e51) (w 0xd944b642398d06 0xa4e2628762847b 0x7fa155c2a504e1 0x7ba160c1cf0342)) (q (w 0x67411842c5839a 0xc9e217874e85ef 0xcae13d8a17113d 0x168a196c8cd0f95) (w 0x82c37e434991f2 0x3fc0a2436d8e26 0x12445d823a81ff 0xe9e43987588477))) (q (q (w 0xcae443832b1105 0x1daa1dbc4e30d31 0x13ec3f143bb8692 0x18dc22b8478877b) (w 0xd8410e43bf8212 0x76c12386430b8e 0x116c2c1858510ea 0x227c0878117102e)) (q (w 0x1440f24117905a 0x20a028c2170376 0x20e0f781cd038e 0x1dc21e0cad30049) (w 0x1d9a1e1c5e507a2 0xfc63b485e510e6 0xa9c207c3470599 0x1df42f28872885f)))) (q (w 0xf0c1bb44318ef6 0x111e3a583c395ae 0x1d9c2b586951012 0xd24015444f8862) (w 0x20e04680828057 0x1642046c3130819 0x12ac1a383570616 0xb3e14382cf0596))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(8,54500619694764619603040166026785554456),(13,129758010237125),(14,224855228514332),(16,138554573168797),(21,136355080093915),(29,116556621914203),(30,104575551794423932041486355),(33,136904634491092),(34,106663500800151),(36,1135030266232471725),(37,136903896236219),(38,63475763668198435427893396),(40,11363739314099469885459),(42,1080956278068961333),(43,229256563482677),(46,1144037462735388731),(47,16711950460),(51,106663500767381),(53,99517077889177),(56,878300893853974677),(57,116558635663509),(58,100617259638807),(60,8670969634171584471212),(63,107212988154007),(64,122607761555607),(65,12147957911),(67,4464440851152175808532),(70,8744765618765524795548),(74,999920078253867035),(75,14056842373115293614154),(77,13909417057456738754619),(78,57491017589530227767376192838092308498),(79,208915598368821),(81,12282404903),(85,14020534404602452222048),(87,8671010170415783207082),(88,1076430138319274046),(90,64079746962663132638675090),(91,131949919068267),(97,16980074664),(103,115463853326510728799469599),(104,1040445327000658083),(105,15495688394367937232918),(120,23891075107),(123,8560329705973391835302),(125,8892402629447102455981),(126,8523323606392395554974),(127,819750801170038951),(128,819753550150434983),(130,8855491067520767213660),(131,8671014676765800259753),(133,16711852056),(136,16711950420),(139,15385147566257502584885),(140,22971509232241996432949276),(142,195725352149095),(146,127007687401635),(148,940872817863784683876928446523),(149,1612358492499599401),(151,88255385108873683681992741),(155,34156213169747981628776489),(158,1044962122311262374),(159,900812289283104805),(161,127005875388591),(164,70126183859670450447859848),(167,16711950549),(168,4464440851153048338457),(179,25390246315180194898550802),(180,1603410123626815524),(181,123159530414173),(182,1121528264047263912),(183,7748766872050261587590893558546460),(185,13825810590),(186,1058459173606678686),(190,13422469189),(194,1071985917353828522),(199,7748752016769568793075018325278748),(200,115463336817676664395079716),(201,13208364209366475874383),(205,66499000725603520987332794),(207,28253675556),(209,1148549312391266462),(210,871570240589225271613673144372),(233,124259512279187),(234,127007687368867),(235,1121522766086627540),(238,36573142359167619555549221),(241,71939757146614470708412578),(243,614085967448973810198726082741),(253,104576178997238185388007450),(257,1657386790178824201),(270,29017651170518961221894172),(275,208915598368813),(276,9187518980837935972488),(278,1121519466812538904),(283,127007687467186),(284,1914091971422199881),(285,5111761502371734968487073197613242),(286,67103500542409780936212632),(290,208915598319661),(292,2804179850670448672796),(293,1765453939111059511),(298,1720444884227645487),(299,1121522765952409786),(300,815205414328746057),(302,1486237360290619461),(303,229260322553963),(304,11476992165),(307,130306356609221),(310,8560311681679344820360),(314,210472778962622732014591377426),(315,195717969240100),(316,1765480878152605755),(318,12544348966810664149065),(326,1058466322647048375),(327,995405482033348757),(328,25503178877),(329,1630431714545844266),(330,67103463590368790980288686),(332,1044962122311262411),(334,1818750),(335,2878016373708952977426),(341,69823804956933137469309123),(344,126458804101314),(346,69827377897575),(348,60452489568670470082306098),(350,995412076083191954),(352,131404190376111),(354,12147916947),(356,12148088995),(359,5132004292151030797214395573543048),(362,4685914399168258334775),(366,208915598581837),(368,589327771199949475862355165379),(379,102816284008615),(385,999919527893114955),(396,129207314702514),(397,210015244394575),(398,202317723721807),(401,106664775983250),(402,210015244378174),(403,13135135745953536475232),(405,13134563712373325266962),(406,71939646596776410562060457),(414,12101528036446701166600),(417,102761830983068566870712357),(418,127005875413161),(420,2089179),(422,9372026982012914884704),(424,13135613073079688339529),(430,9298240007367345021140),(431,14056927944257194131529),(432,218259165700130),(438,100067638714425),(441,195720251088969),(456,8301994215350193037460),(466,74961702850860255914098888),(467,1135023662450835540),(474,954852741670437013),(475,1085498367852429485),(476,126034132639500296744484900),(477,1794174),(478,1630372891680661578),(479,107603105867361763047284804),(480,918833841128571028),(481,841875397305817554864799653908),(495,11363865416539444756521),(501,4464364296557258154004),(504,1135043460573380820),(507,8265096218102433816648),(509,563003285909971017),(510,999919528095088794),(511,123709890928812),(512,16980386005),(513,1076460377775333538),(514,117110539198617),(515,139103053717676),(516,16980467925),(517,1135030266232520916),(519,70125335413043445706031240),(529,3542202753600092225566),(531,1715925339601297461),(535,70126220865768382243831944),(536,9298276029017135677536),(537,139653010940122),(539,129206710608035),(544,12987079853770187432016),(547,102767992835182806990331924),(551,9298276029017135677460),(552,126038708035581651089997931),(554,99517749108905),(575,9187437915495692705928),(576,1612349146919657510),(577,1860040527677186101),(596,9372081028507381792864),(599,12483715227),(600,115461271264297046370148446),(606,119855156830301),(611,1711436583582212125),(614,628946084140271246017618886854),(615,8818602137952718307482),(623,16174923934),(626,139104127639708),(629,16980517083),(630,138554573168874),(631,15504007314),(632,1080994218401956009),(633,138554371817629),(640,8781708649257691013290),(642,233653805047855),(649,1751970081485447198),(655,927842140230459543),(656,8634085149369223168093),(657,132507192090782),(658,17114734823),(661,17114734767),(667,140203236507855),(668,140203236507823),(669,124258908389563),(670,16711950537),(671,129206710657187),(673,129205166956698),(677,8855491124145750147134),(679,124835942883499305475727394),(687,235302065684530),(707,8892389111500925214907),(719,140203505017054),(723,213859441066002),(724,7158151949999737569426),(725,216058464321554),(726,26374594578),(727,218257487577106),(728,68727597703253),(729,229253677752355),(730,27985420380),(731,572015983461122086),(732,1661881595122647120),(733,4464526443738177142804),(734,3547433),(735,1085496718383702214),(736,138554572267623),(737,27203708975719462916685852),(738,216059135492124),(739,217708402933788),(740,8117526774614708166811),(741,222656205258780),(742,233103042428978),(743,213860246470686),(744,120410684711093),(745,217708537167902),(746,231453774987314),(747,3383643),(748,12550840484),(749,3615944689500274778167),(750,3252501),(751,98966449619093),(752,3514649),(753,136904701452441),(754,1008926177526521949),(755,3416379),(756,3252517),(758,3252519),(761,55010810828463635719430203),(762,3481897),(763,130304678707373),(764,9372081028507381694548),(765,3416373),(766,3449141),(767,7220775528777968399707712914792476),(768,3136315827835799674905),(769,990912328639266975),(770,3383607),(772,3449143),(773,1144030867007455301),(776,3383611),(777,3416411),(778,544994384287301682),(779,2877975834164675854366),(780,12148162717),(781,195719982325801),(783,3252549),(784,229256563843149),(785,210568624881771),(787,3449161),(788,3481929),(789,3514697),(790,3187019),(791,3219787),(793,36574175502952482594332728),(795,8707921672961711882405),(797,544986138151632969),(798,3449173),(800,3615976219646274117682),(801,229254751731762),(804,104575662488404121520398365),(805,1612380484343259239),(806,2892123),(810,3514721),(811,981894675970039877),(813,66527030607908),(814,3449189),(815,1607835650211070020),(816,873797844385079445),(817,1873557925038669862),(820,4685936919366223913033),(822,3383659),(823,3416427),(824,108509283651169528056758379),(825,3481963),(827,3187055),(828,136904701550793),(830,170980635459634),(833,3481969),(834,16711950489),(835,227055728476210),(836,93090424304546096995401753),(837,76171182144862937689981130),(838,562982392772861993),(839,9298212978621948969053),(840,76171182144862936817508547),(843,25302106204),(847,15705358435),(848,124259109609619),(850,12544222869319833788441),(851,623989487689483388551901577412),(855,129206710624419),(856,4685981961958627696695),(857,99517346414740),(887,9298240000219713241181),(891,127254089670637592743919671),(896,9372081028507381432372),(899,126452360945775),(901,8855473066866287550488),(910,139103053643963),(920,873798943896707223),(921,100063678767145),(926,139654890127590),(936,16712081609),(953,100066833408057),(961,139654084739291),(962,1062978719843958959),(964,900822185760301114),(973,138553499222109),(975,8633760840166997958697),(976,1135006073419169829),(977,8523301092793580413097),(978,1071986469458452675),(979,544989436484976690),(980,65289853509024612403929224),(981,22885146716),(982,215509513912350),(983,117110136520857),(985,1008922878186094661),(986,1720444884026351671),(987,12550840474),(989,2804202360970796040210),(990,25692477869176789232009237),(991,1062978719374139562),(992,1878059875398467634),(993,990912328840634522),(994,106665178579098),(995,13020651699),(997,14698569890),(998,129208120131762),(999,93695551328666912121307177),(1000,3481957),(1001,481935193612558386),(1003,129206710624437),(1004,3481959),(1005,99517145047188),(1006,16980222155),(1008,126038708035597594008600683),(1010,132507192058014),(1011,199018987479082),(1013,441403347124789321),(1014,23891599396),(1015,1603335349118509092),(1016,3383655),(1017,65289853509026811628535944),(1018,136905372786904),(1019,179775386009630),(1020,8117553796212875280533),(1021,12282405014),(1023,3088753),(1025,3383679),(1026,4686017981958144327735),(1027,932356736383549611),(1028,3416405),(1029,1607831801718931476),(1030,1932090974889607188),(1031,572023680512278584),(1032,1121520016971964612),(1033,8670969634171383210138),(1034,1720444883154198590),(1035,3416445),(1036,3121529),(1037,563016480049299512),(1038,16711999657),(1039,8117540287063797637315),(1040,12550856854),(1041,12550856858),(1042,3449209),(1043,136905372664009),(1045,8486326532155280474271),(1046,3416421),(1048,92367097372725),(1049,8781695141208057634985),(1051,196819494158374),(1052,196819964190790),(1054,3121493),(1055,8892402629444485013660),(1056,1720444883556876367),(1057,11363446581224343371796),(1058,28186746972),(1059,1071986469458370730),(1060,959373385405841557),(1062,25703719004),(1063,14094393464882962882654),(1064,7748648061243099940566988172492855),(1065,69827109306430),(1066,3407993),(1067,3121273),(1068,544982289659494420),(1069,950326047533465620),(1070,623994324130717185557332091084),(1071,13135613054937746448420),(1072,71939646596776409353871518),(1074,16980517077),(1075,1080995317913796767),(1076,15772115107),(1077,1711436583582261277),(1078,945824577541351404649922805790),(1079,463921344858964041),(1080,100617260621977),(1081,8389599324),(1082,195719647174733),(1083,68726054158404),(1084,563006584444854345),(1085,8670992154369147363515),(1086,195719647109193),(1087,131956831281259),(1088,213310356422684),(1089,23891632196),(1090,195719647109197),(1093,208915598680149),(1094,195719647043657),(1095,1612358492768493606),(1096,202317723607113),(1097,1657386792662081609),(1098,12282405028),(1099,28253634596),(1100,314474551788383930695167729708),(1101,441399498230013972),(1103,23891632164),(1104,1612347497383321641),(1105,8120975396),(1106,1720444884228071518),(1107,1531274456948449353),(1108,37782510954696409239478325),(1109,16711852233),(1110,1612349146650828835),(1111,16175079628),(1112,3449191),(1113,12987016787982040137801),(1116,195719982391337),(1117,1135039063399309484),(1118,12550856874),(1120,68727597662264),(1121,572025879535534172),(1122,226507784683580),(1123,1711436584052023349),(1124,71335220530913799000727762),(1125,819738698890780713),(1127,13020651674),(1129,1040455772025512107),(1130,117110136520851),(1131,124258908332215),(1133,563012083211010128),(1134,563000536661114953),(1135,12282405012),(1136,16711753897),(1137,4685981960310501318729),(1138,16712081577),(1140,136905372541081),(1141,131957302050973),(1142,11585127268431583174682),(1143,127005875388585),(1144,13135540992945058021412),(1146,563016480385097784),(1147,12550840490),(1150,208915598680155),(1151,12550725795),(1152,136902687924377),(1153,208915598680141),(1154,14832730284),(1155,15906611372),(1156,253),(1158,1720444883153936415),(1159,1720444883153903647),(1160,11437481256048577101871),(1161,1711436584051974173),(1164,15385147538217070002205),(1165,129205167079597),(1166,132507057873052),(1168,68727597400120),(1169,1603410122285318212),(1170,127006143865001),(1171,122608030015637),(1172,129206912049330),(1175,1720444882952609847),(1177,1603421121025130564),(1179,12550856870),(1180,8338932739496235008195),(1181,3136257265096450080786),(1182,8670987650768714547362),(1183,8892402629447102578844),(1187,123160268865688),(1188,10921017467325892558873),(1189,819747501359702073),(1190,117110136520861),(1191,8560293671679284551816),(1193,11437260581316170539046),(1194,139653010899039),(1198,16980467868),(1199,1884259),(1200,15385620501941931622450),(1201,1531274456545771597),(1202,16711999689),(1205,1035928531287474326),(1207,16711852185),(1208,16712081639),(1209,16712081510),(1210,99517749076131),(1211,195720250826793),(1212,229255355711538),(1213,17114685671),(1214,38386272807148185243189276),(1215,23892672548),(1217,26106159122),(1218,13208440772759499759657),(1219,1878054926790713394),(1220,13577375657532494454857),(1221,954870333856481429),(1222,871582328814331690534245572632),(1223,213860716535842),(1225,14093884491596361588791),(1228,128657827389637),(1229,16980467931),(1230,195717633581097),(1232,12101424440460393652249),(1233,2072795),(1234,1917027),(1235,195718774595620),(1236,1071986469458731178),(1237,128651384201327),(1238,131957099847791),(1239,14094897809208430526543),(1240,12544168821175697711129),(1241,13624737989),(1242,13020618931),(1243,102266125508775),(1246,128654940856372),(1247,563003286044246096),(1248,178675740147740),(1250,1711436584387567645),(1251,1720444884227678255),(1252,1720444884228071486),(1253,66527030583337),(1254,16980467937),(1255,13624737991),(1257,1062978720179380399),(1258,115463853326510728799469615),(1259,8389599292),(1260,1720444884227989583),(1262,66527030820914),(1263,140202833723566),(1265,990912328840544404),(1267,14021128846211247677481),(1268,14832730281),(1270,1630372891680661546),(1271,115457101678586854822494238),(1273,136904701575337),(1275,13208364209366475989071),(1276,1531292598890307604),(1282,8892402629997261234383),(1284,4612231004015783723076),(1286,1720444882751307807),(1287,1711436583984922653),(1288,10403119255),(1289,1387139475112747028),(1290,107598198317291039032049682),(1292,72846304040963891955007624),(1295,544994384287326263),(1297,121508585619613),(1299,66527634686008),(1300,76171071441878296795906217),(1301,5111756551216446610158013136617644),(1302,17114652847),(1304,8892344075504718618825),(1306,124258908332213),(1309,563003836001329225),(1311,67103500542408131735937186),(1313,208915598630997),(1315,15235211414),(1316,66527030706212),(1317,3615944689500274728985),(1318,1058467972988494019),(1321,837759151493054619),(1322,136903493492905),(1324,12148162597),(1325,195725217906795),(1326,12282405030),(1328,113263322398919),(1329,17114734827),(1330,8781713157805590405283),(1334,959366238378950809),(1335,1720444883556900943),(1336,878304192523108507),(1337,12148162581),(1338,11437553315291949621286),(1339,1008905283852820539),(1340,1711487719396319329),(1342,17114685615),(1345,68726389702724),(1346,23891599428),(1347,102265051635863),(1350,563003835665760306),(1352,68623971425746554798507030023783464990),(1354,38387453497865138430525490),(1355,8560329681232299581576),(1357,9187550532427431878822),(1359,71335294344902343740719266),(1362,130304276013204),(1363,1067470223769706644),(1365,121510733455532),(1366,1085494517682479270),(1369,9150593986731289845845),(1371,1630397080735146082),(1373,1008875044128645176),(1374,138554573111423),(1375,1121528264047001753),(1376,8117553791814291906722),(1379,13020602547),(1380,815246101829664916),(1383,131407411994782),(1384,100616455315609),(1385,99517413531796),(1387,14630428755),(1388,1531343726248108100),(1391,1616852746546987050),(1392,58829375569970),(1395,29017651170518961557438492),(1396,842271547012087957),(1398,23892672580),(1400,127007687327907),(1401,206724830904422),(1403,230905965428798),(1405,1603420021513486404),(1412,15101165740),(1415,9372081032906099441784),(1417,102265185853589),(1419,986394983572717723),(1420,113263121064133),(1424,1080966177231274111),(1426,16174907548),(1428,8670969634721742938274),(1431,1144037463138140328),(1437,8080547705428777451682),(1439,8707921672961711890605),(1449,1603410122418716726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2438119,get4 s2438119 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2438119 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3c1abc1ab0049 0x39c164800d01d6 0x4c041809300c6 0xb3c1518172859f) (w 0x18c164800d01c6 0xb3e00980830126 0x103621a83490871 0x1d6221ac0e301d6)) (q (w 0x19541e184430bca 0xf0e34a869d1012 0x1d5c3cc8ab31505 0x10c41e1856b15e6) (w 0x12b401582cb04e6 0x253c1998329094a 0x13c0758415086a 0x20c009809300da))) (q (q (w 0x3ac1f843c3859e 0x20c009809300da 0xd5a218c901059e 0x129415382d1068e) (w 0x17e221ac0e70026 0xc3c1e28b0f10b6 0xd1c17182d304e6 0xac0d781ab004a)) (q (w 0x3ac218834903ae 0x24c036804f01ce 0xf0c16780130106 0x38c0b94083886a) (w 0xd2439e40838106 0xe7c0d7844f059f 0xb4e04183950736 0xa1c01982a3081d)))) (q (q (q (w 0x46c0d382a3801a 0x39c1e0801303ea 0xd1e169804f01c6 0xe6c1a3802b07e1) (w 0xb140418395073e 0x1642015c2d3009e 0xa8a169c30b061a 0x1f6c0e682a381c6)) (q (w 0x5221a3c01303de 0x9ac2b381c703d6 0xb4c143826d059a 0xd1c03182c9001a) (w 0x4c0d581a7004a 0x9c20a4c02b01ce 0x1f74136c5630aca 0x7bc3ed81cd001a))) (q (q (w 0x2441e042c98122 0x52416382c30592 0xae07380830056 0x129454b81a70545) (w 0x6ac012802b0026 0x18c162401381ce 0x37c20640138026 0x1df41e887588057)) (q (w 0x110a041c5e50ee2 0x1154012414987aa 0xb0e14087468547 0x1c9a162c9f906f2) (w 0x2b5c3a542c792a6 0xb363b583490593 0x1c4c39c89a50bb5 0x7bc01f80b485a7))))) (q (q (q (q (w 0x1d7c25e8768807f 0xd1e0e58af0816b 0xde616c850d097d 0xfa1cdc4030929) (w 0x71c52e87fb0282 0xdde02c83768787 0x163c2c688eb0119 0x1d6c1f0879c87ab)) (q (w 0xd3e1a787f287e3 0x251a201c393104d 0x12ca207c5a3018e 0x163c55f840f0732) (w 0x9ac24a440f8af2 0x3240f740f781ee 0x7241188187004a 0x61e2c6858f0626))) (q (q (w 0x1b12218c06f09c9 0x103c2bb44358502 0xcfc1e988da881f 0x165c0ca859a8873) (w 0x78405c8166832b 0x608780011426 0x7042d782db0139 0x6f4389409d837e)) (q (w 0x2ba41e540b98e4e 0x60c0d841678ff2 0x7861a4875c8363 0x113e3ab83d70edd) (w 0x115627083530aad 0x12161b483670019 0xd9c2d444ab8236 0xe243508565097b)))) (q (q (q (w 0x119c45d84f50622 0x1386204849f154a 0xe2413181570929 0x1f6c2b281cd001a) (w 0x119c20381ef03ea 0x28aa0abc4e1154a 0x2a940f784f50a3a 0x15941b484bc89d3)) (q (w 0x55c55384e886d3 0x119c2708369020e 0x123c00b815c82af 0xc1c51582710556) (w 0x119c08385650046 0x5761888356820f 0x340ae810706ad 0x1bc272806d00d2))) (q (q (w 0x41e0ab81eb0396 0x13c40ab806f06ad 0x69c515415d893e 0xd5e24f84ed0912) (w 0x163c1ab826d0019 0x57401183070626 0x28a20aec1cd0396 0x55a0d5c3110356)) (q (w 0xa3c2c741578862 0x55c47583c100da 0x12940ae83110356 0xc4c2c74157893e) (w 0x21940d5c4f102bb 0x13b20e5c157020e 0x72c0ab8107035e 0x55e4a682a2820f)))))) (q (q (q (q (q (w 0x340838367046d 0x7bc0f680690236 0x13ec3c94069820e 0x1c6c10886d2820f) (w 0x1b5c10887208397 0x6340ae8024846f 0x7340f781ed00ca 0x1a415e858e82bb)) (q (w 0xc4c06383c0839b 0x5760ae81cd0b1e 0x11a4235866103dd 0x39c27241cd8ac6) (w 0x5760ae81af0356 0x6ae22788dd0e89 0x56624881590931 0xc42978a2b03dd))) (q (q (w 0x38c0ae8aa502e6 0x14c40718032851f 0x1d6416188588547 0xf5c32b42bd8f32) (w 0x6ac2b588590d2e 0x12620d5c2c9057a 0x119c151849102b6 0xbbc13681ec857b)) (q (w 0x56424c8135001a 0x99c23382bd0a5e 0xa3c03180690026 0x180c0d5874a826b) (w 0x7b40e481e282b3 0x4d4134800b0272 0x69c0ac80328017 0x2c54d868b0626)))) (q (q (q (w 0x574009846700d2 0x9a4135828f009e 0xaa415181350552 0x7ac3e6400b826a) (w 0x4d4147826b0016 0x2e14780630646 0x482031c56503d9 0x118c4c34135831a)) (q (w 0xf4c04b88fc8273 0x145c128859882b3 0x6361b5881282bb 0x9f402c805304e9) (w 0x69e1ad89f906ea 0x27e2076c61901d9 0x1d7a0d5ca43107a 0x1a220f1c63d088e))) (q (q (w 0x105c4614251836a 0x163418989e884cf 0x1d0a134c04b0816 0x29cc162426b914e) (w 0x1cea13ac6510c7a 0xd6c3b687711476 0xc1c17a427d8ab2 0x136a147c4d709ba)) (q (w 0x254a151c4d70662 0x4c215ec1bd0cfa 0x151a17ac45908be 0x160a0c9c5030326) (w 0xdc0304097812e 0xca01bc0890116 0x23843594061885a 0xcdc20640898192))))) (q (q (q (q (w 0x168c2d088670117 0x18621580608193 0x222032c0650019 0x163c2c6895d09ce) (w 0x163c046858c8113 0xc1e1cd8490811b 0x1b1a191c4fb0d61 0x1842d14331886a)) (q (w 0xd9e1e9887286af 0x3b21b4c52b06ad 0x35e0e3820101ae 0x1bea1b5c8970d01) (w 0x321cdc6f906e6 0x182457b407d80fa 0x10ae1b085c68817 0x1c4436086010e1d))) (q (q (w 0x1d8a216c6f50db6 0x1632218c7610b6e 0x1af221ac5770aa6 0x6dc2af44479362) (w 0x68e29981a2889f 0x1c72231c56511dd 0x12262c7858d0626 0x1d7c3b188e30ec9)) (q (w 0x2074021448f8e72 0x8a40c48122893f 0x8a61cb89f28247 0x13ba24bc7e5092d) (w 0xb3a25ec56311aa 0x1faa167c9a3103a 0xf4c2da44e187a2 0x9c014851889cf)))) (q (q (q (w 0xa61e98266804f 0x11fa133c3970af5 0xdc423a447f8032 0xd5a1b8c5590b06) (w 0x320ccc1ff0332 0x2ba0e9c1d30d5e 0xfc43bf435791a6 0x1b3420b86ca89d3)) (q (w 0x1a84494800c89df 0x168429a806089e3 0x13bc4c645038b46 0x150a277c6c50d9a) (w 0x13bc36b450d817e 0x1b2402d81aa89df 0x2ca28bc6fd0eba 0x240594007800e))) (q (q (w 0xd601a800c8013 0x32023c0470019 0x2a400640418082 0x36052800c8153) (w 0x28fa052c7a31369 0x2a43e240b38f96 0xde623083788a33 0x3220b3c56502cd)) (q (w 0x11640c94529886a 0x14ae24285668327 0xee62ac855d0771 0x5ba298c41d0885) (w 0x14dc4ef416f8c42 0xee42d9453580c2 0xe5c03843b9821e 0x10de21b88488a6f))))))) (q (q (q (q (q (q (w 0x71c2a0c14103fd 0x155e1c785748aa3 0x1fd20e9c46703a5 0xe642be455f871e) (w 0x15fe1eb88728afb 0x161229aca2d0a69 0x205c32187ed03b6 0x33a2c5c459105a)) (q (w 0x131a105c20b036a 0x27da2d2c56b1032 0x2c6228ac8410a2a 0xafe2248383057e) (w 0x2602280db0011 0x1e00480db000d 0x1f94004ca0509bd 0x36e4b88042808b))) (q (q (w 0x18ea224c3d70b69 0x28222d4c3d706b6 0xf7448945af8502 0x1994051888e8b67) (w 0x24da051c1c704be 0x1c9c32c87f10c96 0x28c37e805d12ee 0x53c472876b0ec2)) (q (w 0x28e38985770936 0xcde2d083370055 0x126c0d4896b0b46 0x16d405187628b6b) (w 0x1c4c0a7857711ca 0x21ba051c8e50dc6 0x1d742c982cd07ae 0x1ce41c7874b0692)))) (q (q (q (w 0x2e434345b78732 0x6841b98a5d0cb2 0x16dc3b481870b42 0x164c166876108c2) (w 0xe3c3a583990e72 0x68651685030ec6 0x1840d08a4b0df9 0x1ce42c982cd0b46)) (q (w 0x1b241c7874b0732 0x14d43b08461073a 0x69a0d0c5030ec6 0x83437a41a787ae) (w 0x113a1b9c8cb0d7e 0x6842bc4399901a 0xe7656385668343 0x1d6043807502a1))) (q (q (w 0x21e283841f101d 0x54602583650acd 0x1102227c1430065 0x13c46f45b7867e) (w 0x1dfc1a687b48bb7 0x21ec1e5434d8e2a 0x235c3578b29162e 0x17960e7831906ca)) (q (w 0xa362f283f50519 0x17963b184a110fd 0x1d8a303c87f0f15 0x181e303876109f2) (w 0x1daa306c4190fed 0x18341504619816e 0xaec4d088b304b6 0x1aa435686270caa))))) (q (q (q (q (w 0x3c19f83d30b06 0x1d740d0847d0ebe 0x96e3b284fd09fe 0x1b2c51d896f0e99) (w 0x1d2a150c1a10eda 0xa8615084e10216 0x1ecc193827d0cbd 0x1b344b780830e9e)) (q (w 0x181c2f2825b0542 0x179439c86190342 0x1a0c2a6425b88b6 0x1b9c47e833f0d56) (w 0x96c37686e50dbe 0x128c2f286190342 0x1e4212dc7690c0e 0x96c3b1427d9356))) (q (q (w 0xd2413e878a84b7 0x96c1dd80b704b6 0x16340c58406816f 0x13843a5825b8b1e) (w 0x1ce43ae89a50ebe 0x1dac25081a11346 0xf4413540b7816e 0x268c12d83d484d7)) (q (w 0x2dc303427d8342 0x14e205bc577135a 0xb6018802d081a 0x67e47e819f0d51) (w 0xf52150c7cb0acd 0x1284021873d0112 0xe42d640898aee 0xb7a15dc87706f6)))) (q (q (q (w 0x18bc15d82fb04f6 0x65428380cb0f5a 0x1aa431e85970b36 0xec42c186a31006) (w 0x22629e80888197 0xaee0a1851f0401 0x153217dc1c30d0d 0xf12193c56b0ffe)) (q (w 0x23ba1bdc603081a 0x17443e643b1814a 0x26641e543bb838e 0x2122203c7cb0166) (w 0xf7440d44e19252 0x84e109822c89fb 0xdcc36d82090d79 0x14cc015420983b2))) (q (q (w 0xafa116c5a112d6 0x1f0c20642bf8896 0x112e02b8854881b 0xefe1c48273077d) (w 0x1a27fc289070d 0xa241c14007817e 0x9d61ad8274817f 0x1b4536811f0721)) (q (w 0x12ae2558a6c823f 0x34012411f823e 0x3de2b080f68a3f 0x1a2a299c3e712c5) (w 0x119c248885d14c2 0x28417480248a73 0x17460bc81710152 0x21c42f2c7e510c1)))))) (q (q (q (q (q (w 0x183600986e28c0f 0x2b1c2b2806d09fd 0x1836399860c89ff 0x200c2eb88a50195) (w 0xd6c04b85830d46 0x13fc3d7409787ae 0x93c06789ee8197 0x18661eb88c089ff)) (q (w 0x1db2065c3950195 0x1da4221874f0892 0x15bc34a869d0caa 0x232041c9550106) (w 0x2424041406b80d6 0x20e075860d0196 0x25e21cac5bb0e95 0xe5402781ef0366))) (q (q (w 0xe56306856d0d2a 0x264c3938ab711ed 0x16ee2ac876509f6 0x1d7c27d86331149) (w 0x1dac2dd83950eca 0x200c34a866f0e26 0x13ac075856d0d26 0x266c3b1860d0106)) (q (w 0x1a5c2b740838106 0x3ac30680830f36 0x29e43af40838196 0x1a5440b83490ed2) (w 0x65c0d843958ade 0x32c0758394832f 0x1aa0d8c60d0106 0xd2406581b101d6)))) (q (q (q (w 0x22a035c0130106 0xad4376408381ba 0x41c3c641b18dd2 0xff40c18234820f) (w 0x87206cc0ad01b2 0x46c2ec4183817a 0x26a405b8106872b 0x2c5c203410789ee)) (q (w 0x101e2b284aa87fb 0x5a155c4690555 0x4f2255c12314aa 0xc601885670202) (w 0x40619f85b91125 0x119c275c52f09b9 0x16ee42483848b73 0x7ba306c1c70f5d))) (q (q (w 0x20ac03f461d8392 0x7440ff46259092 0x10541e4895483a3 0x192432681488c4f) (w 0x191610687ce8c67 0x14a2136c26d0f8d 0x68411645298342 0x754255422d94fa)) (q (w 0x75409144ab88c6 0x224590412388c6 0x191e28387ac83ab 0x1e41080071045) (w 0x1682324c4150b45 0x6843db85a30106 0xe4c4bd84b28107 0xb42259c5770af2))))) (q (q (q (q (w 0x782168c2a70696 0xd2e3b4873d11fa 0xfaa2b0c5610709 0x289c3c84215842a) (w 0x1954221875e87d7 0x6cc3e6464b8d76 0x26dc08341b38456 0x6ca024c35d0092)) (q (w 0x164c4aa8415012a 0x10c1b287d6812b 0x1524228867e820f 0x1d9420a8763016e) (w 0x2b1c257818c8367 0x8ae11d8a4c831b 0xa8407c808901ed 0x8ac56381ed0ace))) (q (q (w 0xd244b8804b08ce 0x26243af40f783ae 0x22439c84510cfe 0x1d9420a8763016e) (w 0x269a07cc3490ed6 0xd643a582811016 0x159c39c804f0212 0x2b1c25081ef03da)) (q (w 0x3e4233822b01ee 0x1d842c084150096 0xd243b58765056a 0x20740d9805c81ef) (w 0xad43b0859312aa 0x12f451a40f98eca 0xef418185828367 0x19643e8866d0d56)))) (q (q (q (w 0xd940d986fd12ee 0x1b8c07c87270096 0x255420a8763103a 0x1d9415a87610b26) (w 0x13ac057829481f3 0x6ce233853b05e6 0x1d8415a85870ec9 0x1e41b281710366)) (q (w 0x164c4aa84150096 0x8ee472805c8367 0x164c4aa841504ad 0xa5653b872684af) (w 0x25427b83f50a71 0x12ac389824f0f6a 0xa5411484a30cf2 0x27c35a86a30c22))) (q (q (w 0x160437e8057047e 0xd9412b89710e4e 0x8a62c989550366 0xfd412780b10d15) (w 0xbcc5268713079e 0x25c41148ac7038e 0xd9412b84670ace 0x164c4aa8581082a)) (q (w 0x2552058c1b30e4e 0x3de20a85a301ee 0x1ed404a84f70659 0x1ad411f8467049e) (w 0x1dac025872700ae 0x168c4aa81d70946 0x118c0e94095882a 0x13dc02484928367)))))))) (q (q (q (q (q (q (q (w 0x6cc38987b5012a 0x27c25186a30c22 0x15a42c0822b052a 0x15c35a81d708ce) (w 0x12c39380f70dfa 0x10542d1876b12aa 0x168c4aa81d712e2 0x168c3b580b1082a)) (q (w 0x25c407c4049882a 0xbdc0a340958092 0x73c49b8103012a 0xd243b5836511ae) (w 0x11843f08662812b 0x10543b0850b025a 0x1241b2876b0ec6 0x17439380950e26))) (q (q (w 0x8f204ac6e30692 0x1aac2c183cf0166 0x4944b789770fa2 0x1b8c02e8727012a) (w 0x1bf40248763082a 0xb3a04ac34906ca 0x255204ac09511ca 0x25620a80950b46)) (q (w 0x2dc3af84390e71 0xe4c3ae80490eca 0x3e204fc3490af2 0x27c3b580b18092) (w 0x26143388954813f 0xa7420a85930a16 0x25c437187610146 0x105404a809f11ca)))) (q (q (q (w 0x1daa04ac0490ec6 0x36c4aa409f8c92 0x25604a809f0b26 0x105404a80b10539) (w 0x27e0d080c8812b 0x27e04f822d0b45 0xa7a058c19d01fd 0x19fc41c88ad0326)) (q (w 0xa1423c40f78cca 0x12c24f81d481f3 0x1a1c1d683bc81ff 0x5843dd41478cda) (w 0x13040e182db05ae 0x6763368687097e 0x16ac2ce84210f59 0x2a520d9c1c5044a))) (q (q (w 0x74e13c87ad0842 0x74c2e283d906ed 0x5840d986870c72 0xb6c16b816302ca) (w 0x58625f84c105b2 0x19640e280590339 0x26f41cd87d31136 0x1baa0b2c35b0e06)) (q (w 0x5940db86010fa6 0x10d44e680b706b6 0xe620cec9a30eba 0x207434f816500b6) (w 0x273405b8281033a 0x268c3ae835b086a 0x1ad4339816082cb 0x207439f87c10b9a))))) (q (q (q (q (w 0x6dc22d82b906b6 0x1dac0b286f90e82 0xd6c21a89cd016e 0x5860d089a30eba) (w 0x1b4419881b715c1 0x1a141ad81610d7e 0x1d2c4d1875d139a 0x1d2a0b0c4010e4e)) (q (w 0xb2439c89a504b2 0x268c4e68161029e 0x59622386de82c3 0x27ca0cec0c51315) (w 0x76c2c441b38746 0x1a1c3e886a90fda 0x116431c863f0c7a 0x75627386b483a7))) (q (q (w 0x4163af83e10209 0x119c18388ff0929 0x12c0ea875c83af 0x23844b88089052a) (w 0x7561b7875f0ed6 0x124c14781770289 0x7542cb886909ee 0x12c0eb82a7054a)) (q (w 0x4140448467052a 0x1dac1b7809512e2 0x1d92082c4a111c2 0x10c3ae8417012e) (w 0x174a0eac76b06de 0x1d440ea41d78dee 0x17ca082c1050ebe 0x1c9c3af876b012a)))) (q (q (q (w 0x230a0eac36f0096 0x25c13541db816e 0x1dac20b86a90c7a 0x229c387409791fa) (w 0x174c04e85d4844b 0x65454883210976 0x243c49780290b36 0x200c2eb83af044a)) (q (w 0x160c35486a30c7a 0xf8423e80970a8a 0x1d7420b835b020a 0x25e3af876b03aa) (w 0x1cfc22c8a6f03ad 0x105c0ca835b114e 0x1d7c1f0876b121e 0x1eac3af83e1108a))) (q (q (w 0xf84426875f07c2 0x21e438b409d8ebe 0x1d7404b809d0e1e 0x4143af83e103aa) (w 0x105c35281a4812f 0x1dac3ae876509de 0x1be402d86c4813b 0x6962c0873c820b)) (q (w 0x78a0eac7070b2d 0x25c2c086b70bb6 0x1d920ebc36f0086 0x2543b581d703aa) (w 0xfe01f87fa83ab 0xce419d82750881 0x1d7421982ef0552 0x119c0a082a10e62)))))) (q (q (q (q (q (w 0x26b43fd8a5d0576 0x1dac1e1859709ee 0x25c0e380950ebe 0xdbc2c0808903aa) (w 0x20743af83e1109a 0x1ec0b941d583aa 0x158c052813d0366 0x4ec25181ff040a)) (q (w 0x1c9c047882080f7 0x1ec2bd83a300ba 0x23e04b836f03aa 0x23c2f180ff0a2d) (w 0x23e1b7876b03aa 0x18f432a82bb0139 0xc3435486ad0672 0x9bc34584d511fa))) (q (q (w 0x73c25088d7008e 0x208402584330eba 0x1234243848b0282 0x75403d8b21126e) (w 0xdbc3af83e10ed6 0x123c04780970b02 0x6943b5808f0942 0x1ee0258006808f)) (q (w 0x110a047c36f0e4e 0x16041f081c704ea 0x10c3ae8417094e 0x11c04b85770936) (w 0x2763af876b06de 0x239404e805d011d 0x27a023c047012e 0x23e2bb88e1094e)))) (q (q (q (w 0x18f404bc6a911f9 0x1d743af83e1114e 0x27639c80470692 0xe8a04fc579073e) (w 0xdbc2bc809f011e 0x25941d1408f808e 0x23c04fc36f0af2 0x3fe2d18046814b)) (q (w 0x22c2bb848b15a1 0x23c05280ff0b42 0x178c04e408f808e 0x74c3b0409d813e) (w 0x1a941f0835b013a 0xd243ae86c90ebe 0x1ce204fc6fd008e 0x1a1c4748639114e))) (q (q (w 0x1c4c37e895f036a 0xd6c3af83e10eca 0x27402383490eba 0x109a04fc09f011e) (w 0x1c4c37e834b12be 0x1d7c2c0809f0a8a 0x11c1a4875d06b6 0x56204fc09d011e)) (q (w 0x1eb427c841905be 0x16ac0c980f70c62 0x70413d8283000a 0x3d445886830a0a) (w 0x1aac40b8a8d10ee 0x23f41fd819f0d52 0x11a002c35b07c2 0x20c04f40a594c6))))) (q (q (q (q (w 0xd6c169409f808e 0x3dc04f872681ef 0x11c1a4875d014a 0x1204fc751011e) (w 0x1d94389876112be 0x1d74047809d013e 0x16023875f0692 0x1b8c389811504a1)) (q (w 0xf5c42285fd0d92 0x14f400240478eba 0x2760678422811f 0x1d7204fc36f01b5) (w 0x69a052c09f1486 0x1b643f780db8226 0x6d40df86f90d7e 0x19741b785d5085a))) (q (q (w 0x217a07bc35b0c7a 0x1afc36c845f01b6 0x1b2206dc3d70df2 0x10b40b2811504a2) (w 0x3dc06d835b06de 0x1aa432e863d0bfa 0x1d7404781af014a 0x12c02340a5813e)) (q (w 0x1dac37e80550e4e 0x294002836f0342 0x11c40e8abc808f 0x6843b58581014a) (w 0x11e0028685000a 0x1c9a052c6850009 0x18f435488c7000e 0xd6c1eb805b058a)))) (q (q (q (w 0x48c3ae870b0e02 0x1dac1b78581093e 0x5c02380050342 0x237200bc08f014a) (w 0x11e3ae83d706b6 0x1d7402381050355 0x2c82023c08f014a 0xdbc00b80470096)) (q (w 0x27c00281a10ed6 0x285439f4017808e 0xa0402980590dbe 0xdd4198827b0506) (w 0x6ac354865d0c7a 0xf5c1ad836f1486 0x1d7434288e5011e 0xdbc00289710086))) (q (q (w 0x1ed41e18712808f 0x1a140d0876b0d6e 0x5c0028043103a 0x14e1b7804b0e4e) (w 0x7d40f6819d158d 0x14c32e81690212 0x5c0028685011e 0xed4150405386de)) (q (w 0x3a4226818d03de 0x16602585790d0a 0x164029c9ad00a5 0x140d0876b06de) (w 0x2b6200bc047002e 0x290c354863d02fa 0x5c3ae805987ae 0x11c0d24017811e))))))) (q (q (q (q (q (q (w 0x16202dc0050342 0x14a02cc3a9011e 0x119c0d0876b008e 0x5c02d80590eba) (w 0xa645304005800a 0x11e1a988ae802f 0x1a74029c6550a61 0x16e0e387cc80b3)) (q (w 0x24f413183570065 0xbcc2338a4d13c6 0xe8c2bc408f82ce 0x1644d78616813f) (w 0x16ea02cc69d0caa 0x143b440a5890a 0x3c40df81f881b7 0x3de0ef858481e3))) (q (q (w 0x14540b740ff88ee 0x207c052410588b2 0x2b4c1c84123890a 0x47e036811f0aca) (w 0x119417e831f0b85 0x147a09dc4c10986 0x174401982e5100e 0xaea09ec17702e2)) (q (w 0x2fc0524159839e 0xcdc10240a5890a 0x5961208920817f 0x9e20e80270b2d) (w 0x59e2ac847310b1 0xe220b9c46f14c9 0x1d2a0bec3830a6e 0x6763b4818d800a)))) (q (q (q (w 0x67e3b480050bf1 0x1dac1e9841703b5 0x11c44b7807e834b 0x36452389370206) (w 0x73c03d83650ace 0x2c5c411407f800e 0x159c03f846b08d2 0x1c0e7807b06ca)) (q (w 0x1e03d8007051a 0x61203dc0290951 0x12141c283890726 0x1a441c3407f90d2) (w 0x211c1c787c7123a 0x121420484110462 0x40e03f8a2310d2 0x40c189830509b1))) (q (q (w 0x25bc2ef407f80fe 0x1fc11882350392 0x40e4948b3a80ff 0x40c2b185010f8d) (w 0xc6203fc86900fe 0xcbc3e18ac1045e 0x36403c8aab0066 0x10ca03cc17702e2)) (q (w 0x40e15683390b42 0xe241c783930612 0xcc26980790ac2 0x3401281770152) (w 0x24a4020807f02e2 0x21a42958467090a 0xe1c1c98102830b 0x6141ff830f0616))))) (q (q (q (q (w 0x10405480250066 0x1e40bb8171001a 0x119c26984851252 0x8cc03f88690a56) (w 0x1a442a987a4801b 0xe3c1ff85570706 0x154c2ba40418812 0x40e20486910f4a)) (q (w 0x1a9c189830509a9 0x40e20481030706 0x38401985550671 0x99413187a5004a) (w 0x10240bb828b0d22 0x1f1c02085a10866 0x1fc0b88079001a 0x241a0c2c869090a))) (q (q (w 0x6141c4807f02e2 0x24120d3c869090a 0xe240d384d505d2 0x1fc0b887c7030a) (w 0x342b18869090a 0x6140628070830b 0x12140208103072e 0x158c434807902e2)) (q (w 0x1fc00687c70392 0x1f1c1328b3e801b 0x133c29d40418ac6 0x14bc39e407f8f8e) (w 0x164407085230066 0x1fc2368785018e 0x3840d14103801a 0xe22070c00d0206)))) (q (q (q (w 0x38413284d11446 0x386062800d00fe 0x1c203cc0790f7d 0x24a40e4807192de) (w 0x40e006807f01c2 0x14b43b5864b0b2d 0xba41368335055e 0x13dc1e7837d0822)) (q (w 0x1da40248929001a 0x92024c39300f2 0x122020c28b0082 0xe1c1c48409071e) (w 0x14fc07081030082 0x106006807f1252 0x3402084cb0469 0x148c20484f48083))) (q (q (w 0x34020801f0142 0x1260c58024803f 0x14da00fc28b003e 0x7c1c483830182) (w 0x7e49481c90082 0x7c51183130091 0x7e0208929045e 0x7241c78071070d)) (q (w 0x11b400f84db04ca 0x1260208929045e 0x1240be84090821 0xba429f80790392) (w 0x11b400f84db04ca 0x1260208929045e 0x9940248a230b91 0x11b4117801f09b6)))))) (q (q (q (q (q (w 0x1cf200fc0411252 0x68c23385230812 0x10429d800d0152 0x1212006c53f003e) (w 0x1392006c00d10d2 0x7e2c6858f018e 0x1da4002800d0e95 0x63402f400d803e)) (q (w 0x1060a38658803f 0x17c025800d07a9 0x1d2c0028769086a 0x188c4aa85968093) (w 0x5443ae80290eee 0x1dac4b884bd016e 0x1240e4800d0106 0x1240a781870ed2))) (q (q (w 0x98c00d84cc8053 0xff4276842508d2 0xfb440881250166 0x10040d0800d06ca) (w 0xe2a025c0490abe 0x45c13986eb07be 0x205c2c183cf1246 0x1adc35a865d0bfa)) (q (w 0x25da038c1b506de 0x1d8c37187650082 0x6d40388597134a 0x824020c6fd0eba) (w 0x1e64b7804880e3 0x2074003871300e2 0x17c1c7843d0052 0x157c05b81a10ed6)))) (q (q (q (w 0x1c6025800d0092 0x1c436c83730081 0x17c1c7843d0e26 0x157c05b81a10ed6) (w 0xa403c804b001a 0x1060038049103a 0x12e3b284390ebd 0xd941cb88c904cd)) (q (w 0x11a4018837a80e3 0x6e1fe89b30036 0xe2411e85df0819 0x36409280710036) (w 0x124006800706ca 0x1d7a00dc029103a 0xf3c00d875d034a 0x34276876b03b6))) (q (q (w 0x6e0208769012a 0xd243ae804b0e71 0x3405b80410036 0x122402486790ed2) (w 0x1ec3b5401b92e2 0x3405b87690036 0x6c00680c88053 0x10604880ec8063)) (q (w 0x126018801b0e79 0xa601482cf0eb9 0x12e02481870df9 0x98411a80d50081) (w 0x7242ec857903de 0x10602586fd11ca 0x12e02f80050221 0xc401440418082))))) (q (q (q (q (w 0xa6025825b11ca 0x9a43a5858f01b5 0x30c014c04b0052 0x12602580490063) (w 0x54a038c04b0ebd 0x13dc240866b0b7a 0x3c218876b0b42 0x4b410387390d92)) (q (w 0x1d8c371840312de 0x254024874b0ec2 0xa40188769000a 0x3400d80410096) (w 0x54a003c0070e26 0x17c44b786c9001e 0x1c3938057040e 0x4341b0400d825a))) (q (q (w 0x17c441687c1113e 0x1c39381bd02a6 0x18ac33a401b825a 0x174a014c379067a) (w 0x1824069401b8036 0x1dc126809903fa 0x2b7c4504031837a 0xc400d81630a1e)) (q (w 0x1b24106800f0052 0x118400686fd08fe 0x1c9c0fb87630e72 0x1d74096814b000e) (w 0x360d0875f0692 0x343b48435081d 0x205c1a5400d8296 0x1d94459864f0037)))) (q (q (q (w 0x1ce405a8a630ebe 0x341a481a10812 0x10e43b4400d8c92 0x1d7c1a4875d04fa) (w 0x23943b280b70342 0xa600687390dc6 0x2d41a5841506bd 0xd243b284090b46)) (q (w 0xa40d0875f0e72 0x3600686e311ca 0x802014c007165d 0xc60e381ef0c4a) (w 0xbcc1b28603011d 0x1260f584e08083 0x172025c00d0ec1 0x22ac39c407780be))) (q (q (w 0x1ee3a8808880f3 0x129c0cf858100ed 0x259403d80070e4e 0x1dc2be805c80ef) (w 0x238403d80070e4e 0x103c0ce407780f2 0x15dc25684a1094e 0x1de39c807700f2)) (q (w 0x1dc3ae83d10c81 0x1c39381b712be 0x1402f875f0dfa 0x1e63af8111000b) (w 0x1d9419f88a90df9 0x1dc003872700f7 0x1e43ae83d3082e 0x1c39387690476))))))))) (q (q (q (q (q (q (q (q (w 0x1fe2c98079087a 0x1ae434188930ec9 0x2dc3ae8417109e 0x1dc03c84350812) (w 0x12c389407f80fe 0x1fc3b580770566 0x15dc47285b48107 0x1c393808300f6)) (q (w 0x25403b807f0ed6 0x1e43b483d3087a 0x102429440798eba 0x1d2c03f876b00f2) (w 0xd243c14005800a 0x1c0cd4079800a 0x10c1b280770566 0xe3c02e407b800a))) (q (q (w 0x23941a480070e4e 0x1fe002804300f2 0x1fc03d83ed00b9 0x10c47280070e4e) (w 0x16002834900f2 0x1c9c3b4868d0df9 0x4dc3b14043800e 0x58405b875f0dfa)) (q (w 0xacc00380430812 0x224a021c6e300ee 0x122c05f405d86d6 0x1e62bb85a30b42) (w 0xd243ae83d3137d 0x1da414a80950ed6 0x8e4329407b800e 0x255422280b700ee)))) (q (q (q (w 0x25bc371837300f2 0xcfc03d89a30812 0x1e60218077000a 0x1e437f82130dcd) (w 0x10e3b2814f0086 0x207402189710009 0x38c0454043800a 0xacc2bc83a30b42)) (q (w 0x1e62d1804300ee 0x1403c881d0051 0x17c021818c800b 0x14c35d4005800a) (w 0x4a42e2859b0f5a 0xa60038727138a 0x19542cd814912f9 0xa435186ad1006))) (q (q (w 0x22c4446861b0256 0xa633488450cba 0x7c03b82b3013d 0x7c073808c8087) (w 0x7e0ce89a30086 0x16d438989710095 0xacc0a7857711ca 0x20da021c01f00ee)) (q (w 0x220409385a70536 0x22340e181c503a2 0x22c42ea80310c36 0x211431987130cba) (w 0x2d4371895f05aa 0x239400387270ebe 0x1da404a807712de 0x1dac3ae814f086a))))) (q (q (q (q (w 0x7c00289710086 0x1b8a018c9710ec2 0x1d843af80b50052 0x10c3b580310ab2) (w 0x1dc00387270eba 0x1da404a897111ca 0xa600f814f086a 0x7c38981070145)) (q (w 0xc6014800512e2 0x1da404a840b0c89 0xc4127814f086a 0x7c3b580070e4e) (w 0x1b242ae80290692 0x2394371801f12de 0x8344af82bc8087 0x1dac393824f12e2))) (q (q (w 0x10c0148349000e 0xa60188973025a 0x1b8a018c10b003d 0xa647280310052) (w 0x1400f814f01ad 0x53c04a87688063 0x268c4aa4043803e 0x10e00f814f0086)) (q (w 0x1d7c127833f0a95 0x102401887130eca 0x53c03b80070e4e 0x1cf2018c029003e) (w 0x11f43b580310052 0x56c52e4031810a 0x15dc00687130dc6 0x7c03b82b30062)))) (q (q (q (w 0x7c085847d000a 0x340a5816c801b 0xa403b82b308fa 0x10542d18042801b) (w 0x3600687608063 0x17438981091129 0x1c9c27d845b0646 0x141a4876b000e)) (q (w 0x32021c077067e 0x1d8a025c0050776 0xfd434540438086 0x1ac402082f309ee) (w 0x159c1a38713158e 0x1c9c02184670096 0xd94003800d12de 0x1400f83490ed6))) (q (q (w 0x1dc19f89a30052 0x53c3af80290eca 0x96c00f4041803e 0xf4c08087648087) (w 0x1d7401880430ed2 0x1c401480b70082 0x1544295404380ee 0x342338005038e)) (q (w 0x1d92002c01f0086 0x1d7403b875f0b6e 0x1aec32a87690082 0x1c393824f0b36) (w 0x10c204814f0062 0x143898029003e 0x1dac40e84b2800b 0xa40068043000a)))))) (q (q (q (q (q (w 0x4f426a4005803e 0x143b3400789ae 0x37c030808a801b 0x7e41085a10b46) (w 0x7e00f82c10b41 0x1242014c4e70d29 0x1425a4017802e 0x10600284b68063)) (q (w 0x1e62021c0050ead 0x141d0404b800a 0x17600283a480a7 0x7ba002c00503cd) (w 0x1d7202fc02500ca 0xf243ae4061879a 0x1c61e2875c80cb 0x2ba03bc36d0019))) (q (q (w 0xe341a7407988ce 0x1fe24e82d080f7 0x10a025c56b0095 0xca415f4043874e) (w 0x22624e86068107 0x17a045c2411131 0x71c0cc405f958e 0x23e1b2875c811b)) (q (w 0x1d72048c7cb0eb9 0xbcc3ae409585d6 0x27e171875c8133 0x1d72050c2f10eb9) (w 0xfbc3ae40a387da 0x2be1f9875c8153 0x1d72059c4250eb9 0xb9c3ae40b58852)))) (q (q (q (w 0x2b6056875c816f 0x1d72053c0a70eb9 0xfd43ae40bf87f2 0x30e176875c8183) (w 0x1d72063cb170eb9 0xf2c3ae40c9878e 0x3561d4843a81a7 0xb12003c173000d)) (q (w 0x6e400040d786b6 0x3661e8863a8003 0x36e038892701a5 0x1eb2070c5130b31) (w 0x57c47b40e3864a 0x2a4057802481db 0x2be17d854e8153 0x284080c0b300e1))) (q (q (w 0x41e05084d48207 0x3fa085c33f064d 0x1e207fc82d102e 0x11ea03cc03302ea) (w 0x3de416881701ee 0x11ec22f81810231 0x14bc083411188ea 0x191c2cb410788ce)) (q (w 0x191a092c255121e 0x146401941278a12 0x5cc26a80a10132 0x1e2094c9d308ce) (w 0x2a7c069807101ba 0x135203cc107012a 0x31a06ec09908da 0x37605380dd107e))))) (q (q (q (q (w 0x274c01980ad0f6d 0x1c3db412b820e 0x15944ba8484800f 0x18dc06d81f4825b) (w 0x2b1c4ba8848826f 0x51e286883e827b 0xaaa050c0a100e1 0x289c3bb41498512)) (q (w 0x5460a081d0829f 0x54e494843703e5 0x16e2080c0c30201 0x287c3bb415b81a2) (w 0x148a0afc7290e2a 0x52206ec0dd015a 0x182c1f541618132 0x5b60bc851882c7))) (q (q (w 0x3220b8c0b50065 0x1d4a0b9c0ad016a 0x2754436417588b6 0x24ec1a1847882fb) (w 0x9741de41858376 0x61e337882d1106 0x62e22d811308ed 0x59e3de816703c9)) (q (w 0x200c3b189930e25 0x1d94393856b0d26 0x10544e78070831b 0x13fa0ccc80510a2) (w 0x1a4c40189c70c0a 0xd6c3a5419b8ade 0x67e1a68728833b 0x1320b0c08f02c1)))) (q (q (q (w 0x2b4019404d8102 0x182040c0a10192 0xf3c06440a18132 0x13ec07687e68343) (w 0x68e11189c881db 0x4d20d2c27315d9 0x119c13082a302b6 0x1444407415b8576)) (q (w 0x24243b441a78836 0x11541db8b088357 0x6ce28e8467093a 0x23120dbc1af1061) (w 0x29220dcc23f0906 0x27740dd893b03ba 0x16944428881131e 0x1a5440b8245105a))) (q (q (w 0x15cc34a83b90ad6 0x29c48e80dc8377 0x3760dc86c2814f 0x190c12284c70309) (w 0x20b440488170772 0x11742998166830b 0x6120b3c55908be 0x15bc34a855b0aba)) (q (w 0x6140b381ba830b 0x20242fd8817048a 0x1bf40d5856f0d2a 0x59c0db86fc82cf) (w 0x20c20c2c00d0e96 0x1bf40b380770762 0x15c3c480f6836f 0x24942b586950356))))))) (q (q (q (q (q (q (w 0x1bf40b380771062 0x24240c2873d036e 0x7820b3c53501ef 0x6de07b81ab0c32) (w 0x6ac1eb80eb01b9 0x85c281801f0d3e 0x1bf40b381b700ee 0x37607b81e106b6)) (q (w 0xb7c01c84210765 0x3743a540f7842a 0x1c242d886fe81bb 0x112c39341679212) (w 0x6dc03b8831124a 0x1d2c06e81670356 0x6e00d869482cf 0x3740b3877d0096))) (q (q (w 0x1cf2025c909030a 0x15fc0f041b79212 0x59c02581b70373 0xf4c021404b830a) (w 0x1d3c3ac85f903c2 0x61406e81670096 0xc6c2a3404b9212 0x95406ec7ad024e)) (q (w 0x320b3c1b5019e 0x1fc26f404b8096 0xe3407580e5002a 0x21d40c0821c80ff) (w 0x17fa0c2c0bd08ee 0x11ec2a68155056e 0x1a0c34a882d0302 0x9242b6869b0bea)))) (q (q (q (w 0x21c04d88fd07b6 0x1a5440b8585017a 0x5f20aac8c10ada 0x4c20bec24f019e) (w 0x93c53a89d501e2 0x171412485eb037a 0x18144018695105a 0xf2078c56d0d26)) (q (w 0xbd40fc81fd0b2a 0x18bc2d685ed05be 0x117406780dd0ba6 0x196c2a485590ab6) (w 0x184c4168181113e 0x181434d86830d2a 0x15b4349880304aa 0xf6c07888c107b6))) (q (q (w 0x205c2c280bd010e 0xf6460856d0d2a 0x2ee05d80bd03d1 0x16640a819500b1) (w 0x422f894901f1 0x6440a681330006 0x7ec4074001822a 0x210c3d68039083e)) (q (w 0x6442ac89830416 0x17ec08a89cb0002 0x200c34d85f50c26 0x22042e286930c0a) (w 0x171c30f85cb0bde 0x20b41ed8817048a 0x23041ee856d0d2a 0x6ac23e836f0dc6))))) (q (q (q (q (w 0x63b586fd0096 0x1d7a001c1af0ec9 0xc00040398052 0x3ac4a486d48003) (w 0x1fc37887a10e8e 0x24242b6869b0bea 0x246410e8582819f 0x20b436f811513ce)) (q (w 0x15b434a8817048a 0x147407d8b0881bb 0x9fc4f389230dba 0x6140c1845705f2) (w 0x20b421e80dd1242 0x1a5440b824500ae 0x205c06785830ada 0xdbc03f856d0d2a))) (q (q (w 0x2d404040cf8096 0x20609489d3159e 0x279c2c180bb0439 0x20b440b85fb048a) (w 0x1bb42b681150d2a 0x10f437e836f0f2a 0x33c484804b0002 0x23c205dc0010dfa)) (q (w 0x1b8c08a89e71382 0x160c05e8245105a 0x15bc34a88170b0a 0x240c4f386e6819f) (w 0x644013818e81bb 0x19dc371811512ee 0x2f406e81831102 0x6ac12285830b0a)))) (q (q (q (w 0x205c2fa88030caa 0x1a6c349869d105a 0x12c1b7856f0d2a 0x2ec00086fd08fa) (w 0x9e09f88f08003 0x63b580030001 0x171431a83410a99 0x1a0c04388c107b6)) (q (w 0x205c12285b30d36 0x173a001c56d0d2a 0x15642ad898301ee 0x4544e5819104ee) (w 0x200c34d85f50c26 0x15b434a882d0d26 0x220437180bb8c5a 0x230400183db022e))) (q (q (w 0x16cc043843d06de 0x15b434a8817048a 0x3de1ed88c081e3 0x437e80f10095) (w 0x249438c40f18356 0x249438940f98e5a 0x1524093820b0e4e 0x200c34d86830b8a)) (q (w 0x16cc02b86930c0a 0x15b434a8817048a 0x40d580f70dfa 0x23f400140f181e2) (w 0x220405d86e68007 0x91447e8003022e 0x3dc34a88170b66 0x1c52001c56d010e)))))) (q (q (q (q (q (w 0x2ac2e2892502ce 0x1a0c4018605048a 0x1a5434d8693102e 0x15b407b83d307ba) (w 0x3c40d580031182 0x437e804b06de 0x60c18089228007 0x12c1b785850b06)) (q (w 0x1a5440b8245105a 0x17dc27a40878ada 0x279c36e80810f8e 0x23042c2818305f2) (w 0x914416854500aa 0x10f42b68695102e 0x5dc53840559212 0xcc26a84dd0042))) (q (q (w 0x1c406980b5159e 0x119c02a80990202 0xdbc21e80a3010e 0x23c00085450dfa) (w 0x24240d5804b0006 0xdbc15980ce80ab 0x42c01340818096 0x91c2e3861f0102)) (q (w 0x230406e85850306 0x20b4001804b06de 0x15b434a8817048a 0x15437e80010356) (w 0x60c17f854c804f 0x205c34182450b0a 0x23042b686950d36 0x1bf4025836f00ab)))) (q (q (q (w 0x10f40d580030002 0x21e573854c8103 0x153421f812501f1 0x742e28631030e) (w 0x1a0c401824513b2 0x1a4c1f2881700ae 0x1541f186950d36 0x761b788c10ada)) (q (w 0x13dc09288330e25 0x17142a68549087e 0x119c252875f1206 0x1562c28247048a) (w 0x492051c245010d 0x2494387854d087e 0x240c08585c50e46 0x161412380550146))) (q (q (w 0x15c3418803048a 0x1a5434d8693102e 0x741b788c10ada 0xc0d580270102) (w 0x602586fd0002 0x19ec488831d0a35 0xe0da85490b96 0x1d92000c0010ed5)) (q (w 0x51200ec0010a4a 0x1b342498159005a 0x14401a89390082 0x23c44c182730566) (w 0x1b9c08a89cb133a 0x24940018714804f 0x14b44348485004e 0x2ac3bb859f08ce))))) (q (q (q (q (w 0x171c440861f0a6a 0x91447e85b3022e 0x1a0c30281ab01ee 0x1a4c41688170bf6) (w 0x15142b686950d36 0x11f4025836f003a 0x437e81e10b26 0x20b445c87608003)) (q (w 0xe371856d0d2a 0xa004c5230011 0x2832001c6fd0002 0x1454310816f12fa) (w 0x7640b822708b2 0x1a5400e824309f9 0x1a4c401869b0fb2 0x60423b40278ada))) (q (q (w 0x6bc001402d8b0a 0xd648485c08007 0x43c05e842b0305 0x162c3f6858510ea) (w 0x205c122882d1182 0x14622c856d0d2a 0x1560008003036d 0x1a5408b85030f01)) (q (w 0x10f41b787870ada 0xdbc02840819212 0x437e8081087a 0x2060d580550096) (w 0x78200dc01b0ad9 0x12c1b7805111ea 0x6a025c0550dfa 0x12c040877d0002)))) (q (q (q (w 0x1dd2001c9090006 0x784001878711ea 0x2424000808100aa 0xe48486f08003) (w 0x104a00dc90909d9 0x24243a3404b9212 0x156484879c80a3 0x1e1a040c9090ef9)) (q (w 0x242436a40a39212 0x2ee484871e8157 0x2bea067c90909e5 0x242437740d39212) (w 0x3c6484868e81bb 0xfc2021c9090085 0x242416140f99212 0x35e48480d681f7))) (q (q (w 0xd2a080c90909d1 0x2424010410f9212 0x5403d8b248043 0x28c407582b101d2) (w 0x5406a83330f52 0xd5407280eb1462 0xf4c02c407b871a 0x1663498803082e)) (q (w 0x29c0308099119d 0x1c4c3da872681ab 0x27144868104822b 0x90c5074105902e) (w 0x164394401d803a 0x5cc081803280b3 0x116407f88548207 0x6ac3b086fd0002)))))))) (q (q (q (q (q (q (w 0x1eb448185c481ff 0x15c393411793b2 0x1dc41889250d2a 0x1bf42b580ff0002) (w 0x160c1eb874e8003 0x40d5405791fa 0x16140c089488003 0x3fe1298a0c80ef)) (q (w 0x764000c0010019 0x16602c8734824b 0x1abc494884911bd 0x2ba093c001038e) (w 0x60c13d888106e2 0x23042c28a850486 0x116440b802d0d26 0x2be2b68695105a))) (q (q (w 0x24bc4ea83250139 0x93c0de88030c0a 0x1f6408280ae813b 0x116440b802d0d36) (w 0x9c31086931006 0x1c9c2b68695105a 0x36c1df81f0804f 0x404780c1012a)) (q (w 0x71c4a6891d115e 0x9c3b540958002 0xe3405240278ec2 0x27438940a58002) (w 0x9e01381aa813b 0x2be2cc816512f9 0xbc0598a5300c9 0x404c8136805f)))) (q (q (q (w 0x20b452d87768133 0x15b4460869507a6 0x298c0f081c706d2 0xb412441058002) (w 0x1fb2098c1250253 0x4ce38982c7025e 0xeac2628a150dd5 0x88c321813906c6)) (q (w 0x4de337882d0442 0x4ca097c12f058d 0x9042e385e9026e 0x205c30285850262) (w 0x1a4c1ed83dd105a 0x6bc2b688c10d2a 0x298c34f81e1020a 0x4163b08125004e))) (q (q (w 0x15c434a881700ad 0x41608281aa8267 0x1d7c34a8817021d 0x4e6082856d026f) (w 0x1dd209fc60d0001 0x43e000810f023a 0x4c208ec08d0001 0x1164460858507ba)) (q (w 0x1a5441688170e56 0x9c0f080f70ada 0xd8405c87a6828b 0xf3c2e380a501de) (w 0x1a7c49085830486 0x89c0f080f70a06 0x15b434a8817028a 0x3be0138139023a))))) (q (q (q (q (w 0x17a4389824b025d 0x64c1ee85c50b8e 0x1f6434188c10fda 0x1a4c302869b024a) (w 0x89c0f080f7105a 0x15b434a8817028a 0x4e4082811d0eca 0x80c088412f804e)) (q (w 0x171c2ee8037001e 0x1cfc460858507ba 0x89c075812f0d9e 0x3bc3b280f7028a) (w 0x20b440b86830bc2 0x15b434a869b0d3a 0x41409c836f03c2 0x2582007c125004e))) (q (q (w 0x186401bc711037a 0x15c434a8145059a 0x9c0f08593023a 0x3e0d5800f0272) (w 0x40e381cd0111 0x22540c48120804f 0x40e38541068a 0x27542e280e28113)) (q (w 0x243448189c5049e 0x1d7c38980b9044e 0x200c34a88170ed6 0x1c9c2b786930c0a) (w 0x22600780890173 0x38e366888b0d8d 0x1794152807d0ff5 0x71c2a084670b7e)))) (q (q (q (w 0x2077c001093a 0x2aec0f04105868a 0x9c01f40898112 0x1fc00081c70a82) (w 0xfe044800f035e 0x10ba03fc1af00fd 0x6b401280330622 0x127402280cf0352)) (q (w 0x33e2898114808b 0x6bc00a80e50089 0x22401f806b0366 0x201fc001001e) (w 0x3ac0b540898196 0x1d52044c0891182 0x32e393875b0136 0x15b4460811587ae))) (q (q (w 0x49e0478126823b 0x16404d80970ef1 0xb2a02cc8250ed6 0x21241c082a508a6) (w 0xe340a880a511be 0xfc2b6812700b2 0x3c1d8801503ee 0x37c05040598002)) (q (w 0x504019809100fa 0x1fec52e81431422 0x28600081c7020e 0x164050803f0239) (w 0x1e202cc00f0112 0x23c23380230182 0x1e60b0839c8047 0x4048811b00c5)))))) (q (q (q (q (q (w 0x1c9c04e876a80c7 0x164044c0b9087a 0x1c9a02cc56f0d26 0x1dac3b280df8136) (w 0x47601f811b8ada 0x26c3bc405980b2 0x20943b580970e52 0x121425e8566825f)) (q (w 0x4e600081c702a2 0x3c09c818d0ed5 0x27b209cc059007e 0x1c9c06e85210346) (w 0x4ea06ec5830b0a 0x13ec45289c90446 0x200c34a866f0ec6 0x90405e856f0d26))) (q (q (w 0xcac0e286148277 0x1bcc3c882cd0eb6 0x41439387650276 0x20b42c18585017a) (w 0x4e42b78695102e 0x166007803f00b2 0x5162b780890d25 0x290c065405980b2)) (q (w 0x1a5440b8059029b 0x16601f81390ade 0x23c00d846700f1 0x402c803f001e) (w 0x71c0ad81ec80f3 0x19c3fd41398002 0x54409a81f51316 0x3c03c83b10272)))) (q (q (q (w 0x401f80590042 0x16401f801b028a 0x14d455d4021823a 0x86007802103c2) (w 0x201fc5350265 0x41c15d405980b6 0x16e00081c70142 0x1262033c1bd02f9)) (q (w 0x135c02d89cf0162 0x6bc28e846709aa 0x2b2203cc021001e 0x138c48e8151018a) (w 0x19c39340a18002 0x200c007847d0e26 0x151434980c58c0a 0x1e4050876b0ae2))) (q (q (w 0x78425c800f035e 0x404c8ac680f3 0x41e033871a8133 0x22208ec1bd0335) (w 0x15b4349800f00b6 0xa04088413383c2 0x2f4391872505ba 0x51609285830b0a)) (q (w 0x1d6c30582dd0221 0x2e421e8145013a 0x3c0a58069020a 0x161405e882d0d26) (w 0x1a5440b81330b06 0x4940f080210ada 0x132400b40b98002 0x24409a81f501b6))))) (q (q (q (q (w 0x423381c70a82 0xf3c05c80410112 0x205c00781330b06 0x842b686930d2a) (w 0x1b5a00bc1e100f2 0x1063a486f300ea 0x9442482e909b1 0x6a40d688df02f6)) (q (w 0x71c4a6851d02a2 0x22600780798002 0x15b434980c50ed5 0x2e653185450972) (w 0x16bc39c40898112 0x84044819d0e96 0x237c05c4089802e 0x4044891d00de))) (q (q (w 0x205c521874a8113 0x5c04485710d2a 0x1e5c083872e8113 0x1c3205cc00f08fa) (w 0x494007847d007a 0x2e43b5856d0136 0x181440180170972 0x52c044856d0d26)) (q (w 0x3c4bd800f020a 0x92404d8040818b 0x7b4084812102fe 0x3dc460858507ba) (w 0x237c027806d0eca 0x205c00b81c70a82 0x314007856d0d2a 0x409280890042)))) (q (q (q (w 0x1dac06f856c8083 0x5c25c80410172 0x15b434986051006 0x106007897b0112) (w 0x1a5440b814d002d 0x25ec02080890ada 0x16a43924017801e 0x21d409840418e46)) (q (w 0x161405e872d08b6 0x1d437540898b06 0x40e387410da2 0x237c084804f113e) (w 0x1c6203ac001112a 0x144c057406780ce 0x21d448681a71102 0x2f422d80af830a))) (w 0x1a4c4018695105a 0x11f403382410ada 0x1a4c3028803001e 0x5cc0170ada)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,180),(1,11275305000),(2,67707963425193848760467637),(3,8781713157805590405301),(4,8892393622248250679454),(5,72544293992041606983000217),(6,120),(7,126456320434232),(8,54500619694764619603040166026785554456),(9,110513066680473),(11,1058448175403049016),(13,16108069098),(14,8458710705773921901488453418967099),(15,17114292407),(16,905325788072452152),(17,71335294367426390466707546),(19,1085494517279678617),(20,207266331238491),(21,123160269275287),(22,1711563579859943469),(23,557139516236361804215219355738),(24,128108541313192),(26,16107167847),(27,126039003151962180055351355),(28,207272975245403),(29,116556621914203),(30,21104030033901641366162719680990969896),(31,77077544351026512300564536),(32,64080447974943088368640058),(33,14227832916),(34,72846414748463126317088904),(35,16175079633),(36,8670929080880995778709),(37,1008927826794610844),(38,4523497335070440032137844368801940),(40,13422788680),(41,123159866671304),(42,17046683772),(43,1711491017931202651),(44,129208120131767),(45,1062978720179347546),(46,8302034753247082315976),(47,918840988759589026),(48,999914579554418778),(49,14161354842),(50,999920077112557658),(51,63476924925117814145316101217977851960),(52,1067480119575486633),(53,905323592807555193),(56,999920077649821786),(57,116558635663509),(58,107603031922749034682581113),(59,940923894979771485599757049881),(60,72846488553457119005196471),(61,5152328795947996494558479548481627),(62,873798943896756375),(63,1085494518890537161),(64,15033401440),(65,8302039252998284779719),(67,911158024610637742001180999708),(68,14021128906141946847290),(69,38388006810105460289937467),(70,140202833535157),(71,14295916634),(72,14161297498),(74,881486154422805678806072221786),(75,230905831235675),(76,584378731273521077912344092762),(77,13909417057456738754619),(78,124828306062063227839668280),(79,113813212455002),(80,8892398125847810597032),(81,15436054630),(82,1013430876733251746),(83,1085496715363180634),(84,123709890592858),(85,10201563160),(86,102815008776282),(87,2341919588871580961511657158799860412159978875871289507868),(88,100067035119783),(89,123710025097306),(90,123710024704090),(91,112713566543962),(92,2074217050130496429265561938732442438177611832),(93,12214829110),(95,121510330343514),(96,121510330736730),(97,113813078171738),(99,873801142919979098),(100,999920077649428570),(101,933483565266114276991091564628),(103,117582130107764596110352414),(104,1040445327000658083),(105,195728774234180),(106,8892389111500321022042),(107,1531333830576349204),(108,4464548965035050418249),(110,63478345010720253191795233234640429181),(112,14353287334229856206878),(113,14020534418894224334872),(118,13356284982010359717995),(119,1085496718316347575),(120,1053965472334954589),(124,1144030862041161821),(125,109959484973125),(126,8523323606392395554974),(127,1720444882751283231),(128,1144037464882528349),(129,71032693928100012605423706),(130,15503646889),(133,66528037576777),(135,14021128909443435331767),(136,107597202157079513656524828),(138,933483565266114276991091581019),(139,63478344428853673645668469183896338460),(140,22971509232241996432949276),(141,76775644820422591467184184),(142,314473344153926488061481779255),(143,1013427026294808729),(145,8117540287063461896354),(146,53),(147,129206911950938),(148,7708197100478153718958403124363292),(149,8707921675709484277850),(150,117112149811369),(151,113950630525655312522780763),(152,940942028866962123896289443868),(155,207274049847520),(156,1058472918307373209),(157,38882495052250037041351653977250816056),(158,959373385405898901),(159,14295687321),(161,127005875388591),(162,940942032077155020361177710632),(163,1085498367852109987),(164,8523355144236721316035),(167,8634085099339497635896),(168,15503646883),(169,8670929096824988254372),(170,2576175541247758906286965925511209),(171,959378882964111529),(174,1720444883556589615),(175,70730425426570422969434194),(177,76775423576628529286029368),(180,1603410123626815524),(181,123159530414173),(182,1058452577610719391),(184,1013432525530710106),(186,128657088340052),(193,29017651170518961222033452),(194,107598013939937141179711549),(197,195720250761257),(199,7748752016769568793075018325278748),(203,16107528360),(204,34896808521239541607178085601845539101796335026231),(206,14227824723),(207,945862965659067179826700271712),(208,999914576332693594),(210,23892672709),(213,124),(216,8855473075662380572712),(219,17047617766),(220,140196122140757),(229,8855256894083771007033),(230,127008828203161),(240,2089050),(275,208915598368813),(283,9371765728147974070329),(292,2804179850670448672796),(303,229260322553963),(304,11476992165),(316,1765480878152605755),(328,25503178877),(329,1630431714545844266),(349,1040444775902625945),(366,208915598581837),(368,589327771199949475862355165379),(402,210015244378174),(403,8121098320),(408,954873082366435352),(418,127005875413161),(424,13135613073079688339529),(432,218259165700130),(435,68727597703259),(458,102816485286051),(480,918833841128571028),(501,9371999901034610196536),(507,8265096218102433816648),(514,117110539198617),(515,959382731254735001),(539,8670929096825860694165),(548,229256563744853),(551,1040444775902625950),(554,8892402629447505420493),(578,14295916706),(587,8892375605648435757214),(600,115461271264297046370148446),(606,127008828465333),(632,8670987645269411512482),(641,17114685665),(656,8634085149369223168093),(657,132507192090782),(666,17114652897),(673,129205166956698),(703,68727597654101),(738,216059135492124),(739,217708402933788),(741,222656205258780),(748,12550840484),(755,3416379),(762,3481897),(770,3383607),(773,1144030867007455301),(774,117110270763161),(782,12550840468),(787,9371954916720819519583),(788,3481929),(810,3514721),(816,873797844385079445),(823,3416427),(833,3481969),(835,227055728476210),(847,15705358435),(901,8855473066866287550488),(920,873798943896707223),(953,100066833408057),(975,8633760840166997958697),(980,65289853509024612403929224),(987,12550840474),(1004,3481959),(1021,12282405014),(1025,3383679),(1028,3416405),(1035,3416445),(1041,12550856858),(1042,3449209),(1046,3416421),(1060,959373385405841557),(1065,69827109306430),(1067,3121273),(1076,15772115107),(1077,1711436583582261277),(1080,100617260621977),(1081,8389599324),(1082,195719647174733),(1086,195719647109193),(1088,213310356422684),(1089,23891632196),(1093,208915598680149),(1094,195719647043657),(1096,202317723607113),(1098,12282405028),(1103,23891632164),(1105,8120975396),(1111,16175079628),(1118,12550856874),(1120,68727597662264),(1135,12282405012),(1142,11585127268431583174682),(1143,127005875388585),(1147,12550840490),(1150,208915598680155),(1153,208915598680141),(1158,1720444883153936415),(1165,129205167079597),(1166,132507057873052),(1168,68727597400120),(1172,129206912049330),(1175,1720444882952609847),(1177,1603421121025130564),(1183,8892402629447102578844),(1189,819747501359702073),(1190,117110136520861),(1214,38386272807148185243189276),(1215,23892672548),(1234,1917027),(1235,195718774595620),(1239,14094897809208430526543),(1250,1711436584387567645),(1251,1720444884227678255),(1259,8389599292),(1271,115457101678586854822494238),(1288,10403119255),(1292,72846304040963891955007624),(1321,837759151493054619),(1324,12148162597),(1326,12282405030),(1347,102265051635863),(1366,1085494517682479270),(1373,1008875044128645176),(1380,815246101829664916),(1395,29017651170518961557438492),(1417,102265185853589),(1449,1603410122418716726)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2438119 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x316000860d00e9 0x3143b580b91181 0x205c1b789210112 0x5c2b88695105a) (w 0x15140d780b98042 0x3fc067806681b7 0x90406288810ed6 0x200c30280890b0a)) (q (w 0xf741ed882d102e 0x15b446086950d26 0x151400b800f08fa 0x19e01081af01b6) (w 0x3c422d887d015d 0x1a4c401810107ee 0x16141208243105a 0x2be2b68695102e))) (q (q (w 0x113a067c60b1265 0x11c02e80b50166 0x274023c001038e 0x23041e780af087a) (w 0x205c0448693001e 0x15b434a882d019e 0xec0338021002e 0x1201dc0671182)) (q (w 0x220c0c28273087a 0xf3c047836f08b6 0x42c3bb405d8002 0x12033c78b0e82) (w 0x5c46083cf034a 0x842b68695105a 0x2d4a04ec001011e 0x55c25e81c70332)))) (q (q (q (w 0x1a5441688c1079e 0x15b434986051006 0x2d4a057c001011e 0x2bc06280b9023a) (w 0x60c17c830107d6 0x2304007809d087a 0x20b440b80890482 0x84490856d0d2a)) (q (w 0x46a04ec36f002e 0x1d9204ec09d0076 0x20b404488c10276 0x1a5440b81631242) (w 0x5c04e80210ada 0x15b404e81150076 0x53a01dc03b1182 0xf4c096800504e6))) (q (q (w 0x14d400088c1079e 0xec0f08017001e 0xd840af409d8042 0x89c44f85c7021a) (w 0x1ca43738777018a 0xf4c1ed882d102e 0x15b446080bd0d2a 0xec0f080171242)) (q (w 0x3c29a809d0042 0xfc00740178076 0x3e00b803b03c2 0x1c8c36e80770491) (w 0x3c0d54017824a 0x22044be80e0801f 0xee04780588043 0xf8c120890d0041))))) (q (q (q (q (w 0x160c2c280f90a42 0x864366403f938a 0x84436640598dce 0x83c38a40778e2a) (w 0x89c0c7409d8dce 0x27140ae890d1206 0x195434a88170e4e 0x1a4c40187610d3a)) (q (w 0x1b0c108870c815f 0x15ac057875e816b 0x84436340af8ed6 0x86436b40b98e22) (w 0x15fc3a540c58de6 0x1f64401801c819f 0x1a5434d8693102e 0x5c200ec7270ad6))) (q (q (w 0x1cc56440b38166 0xcc04f8065005e 0x2cc054802501ca 0x3ac07481a9035a) (w 0x6142c240258002 0x10f404a869f0b06 0x20b440b802506de 0x6bc057856b0d2a)) (q (w 0x94075894a804b 0x960d780af001e 0x1d82017c0eb015d 0x3c0628025003a) (w 0x760d5802f035e 0x97c093879f0dd5 0x15ac34a81c70052 0x86405540258002)))) (q (q (q (w 0x9402c40038006 0x6ac082813f004b 0x1612017c01d001e 0xa5c17c87270116) (w 0x205c18b80c304e2 0x25c3a740338552 0x24401940658892 0x29743fd81410e62)) (q (w 0x40e382bb039a 0xb8402586268067 0x198458982a90186 0x182025c001082a) (w 0x24c3988a870186 0x21c415d81cd0096 0x420a80e7038e 0x294c14886268097))) (q (q (w 0x149c438804b01a2 0x14c07381c70576 0x40d780270032 0x34449f87628033) (w 0x214c00c809104be 0x209440b80650066 0x149c073856b0d2a 0x71c01381cd0576)) (q (w 0x66000802f003a 0x26bc508802b0341 0x24413c87fb062e 0x28402d402b8002) (w 0x17140158325007e 0x19544e28903044e 0x1c9c01488171006 0x15ac34a86930d3a)))))) (q (q (q (q (q (w 0x3c00c815100b2 0x6ac017801d035e 0x247403c40198ed6 0x15ac34a882d00ea) (w 0x71c03f80eb129a 0x400e8019035e 0xae07580188053 0x1f414382a51431)) (q (w 0x3bc02287fb115e 0xa44023402f8002 0x15ac34a8817019e 0x54400a8003005e) (w 0x3c00c81af0056 0x15a00cc029003a 0x844055401d90ae 0x84438940298176))) (q (q (w 0xc24002402b8d92 0x1c3a002c0010616 0x1dcc007402f8422 0x6dc00cc1af0032) (w 0xfe00083450067 0x243420d802100cd 0x22425889c5044e 0x8600c876b1206)) (q (w 0x1ac015c02b001d 0x262023c001007e 0x8c0ab83c1017e 0x8e000806908ce) (w 0x8600c8021033d 0x403684070045 0x6ac0b588728047 0xcc09780228097)))) (q (q (q (w 0x205c34988030042 0x642b58695105a 0xfc023804b0356 0x2010c03f0056) (w 0x2d40074023823e 0x90404d80868067 0x21cc4eb86830486 0xcc0e5856b0d36)) (q (w 0xdbc01182370052 0x8421e8019001e 0x21ac0084047807e 0x1d541408351044e) (w 0x2b9c19340118e86 0x89c02189d70486 0x15ac04d8695102e 0xa0408888ec8087))) (q (q (w 0x24bc4f78739019a 0x172c307821b049e 0x26c02182dd10d6 0x20b40088227138e) (w 0x1a6c31485e7102e 0x1a5440486931006 0x5143b581250ad6 0x15ac34a882d102e)) (q (w 0x4c0d58019001e 0x8421e814b010a 0xcc2008c001008e 0x20b40888281005e) (w 0x1a544eb83e907ce 0x2e4014856b10e6 0x141c1a0402f824a 0x17142a483270c6a))))) (q (q (q (q (w 0xfa41f386830482 0x21cc34d82b313ae 0xcc0e5856b005e 0x4411b80290172) (w 0x8421e803f008e 0x4600c800f0296 0x45a010c8df0001 0x24343b289c7044e)) (q (w 0x84393809d138a 0x1a5440b876b00da 0x3c2b586931006 0x6ac00080190022) (w 0x8640d8402181d6 0xa017c0030e16 0x1ea2012c94b004a 0xe3405282a508a6))) (q (q (w 0x26c00b86c28067 0x21cc4eb83dd07b6 0x17d403a803b0eca 0x1a5434d882d102e) (w 0x237c42480330ad6 0x64017802502a2 0x252c0018015018a 0x4008800f0042)) (q (w 0x1dac09c80dc802f 0x200c34a866f102e 0x15ac3b981b70d26 0x3c00b80190022) (w 0x86437040218356 0x1a5440b80e31116 0x8400180590ad6 0x860088017001e)))) (q (q (q (w 0x15fc065402581d6 0x322019c0190ad6 0x1fec0a18a110166 0x5440488873079e) (w 0x252c01781c70066 0x8401280c50006 0x5c0088019001e 0x83c38740118002)) (q (w 0x86436340178dbe 0x205c08740198dc2 0x2342b58695105a 0x40e388ef035e) (w 0xe42b540218022 0x6ac008802303c2 0x452c88a2804b 0x8c09b856a805f))) (q (q (w 0xd9c03b4023835e 0x3c014801103c2 0x84011802a8067 0x9429a80328047) (w 0x8e01080110046 0x96008801d03c1 0x67434a857f006d 0x440f080410ad6)) (q (w 0x400980230042 0xac29a80248057 0x202015c0230022 0x6aa019c35b01b2) (w 0x15fc05c402b8056 0x8401580290046 0x8600881e1001e 0x3c0f083670139))))))) (q (q (q (q (q (q (w 0x3ac0108011027e 0x8e0d580eb004a 0xc0f0836700b1 0x3c01080230022) (w 0x3c011894b011a 0xe00080110042 0x400180a70f6d 0x21d405e8128801f)) (q (w 0x160c34f89210023 0x20b440b8003043e 0x86092856d0d2a 0x116c016888d0491) (w 0x16141fb80bd0a42 0x3a011c1250b06 0xc10f802300ca 0x1a544128817105a))) (q (q (w 0x444eb40238ad6 0x208c05385830d3e 0x2094416881700ca 0x9c075856b0d2a) (w 0xc202821f00d6 0x8a008c001024a 0xc202801101d6 0x4aa008c1ab0002)) (q (w 0x6dc005c0010016 0x5a2011c0110006 0xfa41f382490302 0x205c01185830b0a) (w 0x87c2b58695105a 0x4c00184050e96 0x1d2c2bf8001024a 0x6e40008003080a)))) (q (q (q (w 0x400184050e96 0x2c01a80a28047 0x4244d3400b80aa 0x2c06b804f03ea) (w 0x1a54416880901a6 0x14407d80110ad6 0x10143a580130046 0xca005c0010006)) (q (w 0x14400581e101d6 0x1014009874b0046 0x22f2005c0010006 0x22443aa4013832e) (w 0x1a6c34187370e9e 0xfdc46040238ad6 0x44c3734017802e 0x160c4d380bd0492))) (q (q (w 0x87c1a889d71116 0x8c00b81250006 0x1a544168809102e 0x1014009806b0ad6) (w 0x4008800b0006 0x150a005c1ab01d6 0x5d40c24011814e 0x87c43a81288027)) (q (w 0x116c2c180bd0006 0x160c2908017824a 0x8e34a882d102e 0x2012c1c90001) (w 0x1bc00040278f6e 0xae09282488053 0x2019c1250231 0x12f4000403582ae))))) (q (q (q (q (w 0xe647b8000806f 0x201dc8950001 0xe54000403f8bb2 0x10e30e80008083) (w 0x2023c4370001 0x124000404b8246 0x13e27880008093 0x2028c05f0001)) (q (w 0x1c0004053827a 0x1560a98000800f 0x202bc12d0001 0x49401e400181da) (w 0x1660928154807b 0x16e012808f0acd 0x10a02fc0590dc1 0xc020803f0092))) (q (q (w 0xc012802e807f 0xa4a017c03f0d3e 0x3d407986870756 0xf6c23b802d0066) (w 0x5dc01c403387ba 0x15fc00781b6807f 0x4c2024c02f0e96 0x205c2c183e907ce)) (q (w 0x15ac4eb8695105a 0x12434f8003043e 0x1d2a024c02f0e96 0xbe01780490372) (w 0xee45e82610075 0x132024c0970dcd 0x29c00880d5008e 0x94494800b011e)))) (q (q (q (w 0x5b401c40118006 0x11542718050808f 0x1ec0188009028e 0x441e783d30ebe) (w 0xec49480470a46 0x252c4608003004a 0x2c01780030076 0x3e067800e8013)) (q (w 0x82004c1b70012 0x2c008c03b1296 0x260018009005e 0xbc00580110005) (w 0x121409080548023 0xc01288691236 0x140c00e4021805e 0x44004802103c2))) (q (q (w 0x247401480428013 0x24233851d000e 0x62c01540078006 0xf6c02487770023) (w 0xa94063402191fa 0x1274556849701fa 0x1743b14029815a 0x9840588029005f)) (q (w 0x20b44eb80270072 0x15ac34a88170b06 0xc00481af0076 0x160c05e8021000e) (w 0x1a54412882d102e 0xc10f856b13ae 0xba010c007035e 0x9e2b58695105a)))))) (q (q (q (q (q (w 0xf6c015818112fd 0x20b440b8583017a 0xc10f856b0d2a 0x205c2c1802713ae) (w 0x1fc2b589d70d2a 0x1e00480070042 0x8c2b5400f801e 0x86003800f13ae)) (q (w 0xac0c0804502d1 0x10f4072801307ce 0x20b4001821f0042 0x1a5440b8583017a) (w 0x5400489d70ad6 0x2c003800f035e 0x1d4c00886e08027 0x6bc009857f07b6))) (q (q (w 0x3c2c189d7017a 0x15ac34a882d102e 0x1e001821f000e 0x24001846700b5) (w 0x94020804e801f 0x46001800908ce 0x252c02c803d0db5 0x2423e87650016)) (q (w 0x5e445e4013800e 0xc0128467009e 0x54009876a802b 0xdbc004800f0022) (w 0x1c40418004801f 0x2dc18a82710292 0x304025805306fe 0x10401a8043006e)))) (q (q (q (w 0x6c001808f004a 0x16004800f000e 0x1d8a008c03b0005 0x1a5440b882d002e) (w 0x444a589210ada 0x16007800b000a 0x19bc2c189a50065 0x1a54349882d102e)) (q (w 0x3c0a580050ad6 0x20b440b802c802b 0xf741ed845b0056 0x230449087910d2a) (w 0x444a580130ada 0xdbc0078005002a 0x160058003043e 0x160c1e7810302d5))) (q (q (w 0xb2007c003007e 0x205c4168011934a 0xaa009c56b0d2a 0x160c05e83e70022) (w 0x15fc031800f0b0a 0x205c001821f0e96 0x142b58695105a 0x3c43480908023)) (q (w 0x142b58695102e 0x17c3aa400f8006 0x3c2bf80190eb6 0x44003800b000a) (w 0xf9c009802a801f 0x161405e8003043e 0x1a5400788170b06 0x43aa40118ad6))))) (q (q (w 0x1c008875b0ea6 0x142b586950cde 0x159a000c003001e 0x160128057006e) (w 0x14d4002894b1575 0x2400f81e10016 0x72001c0030002 0x40f080030a6a)) (q (w 0x681ab0012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h32 h43 h44 h50 h52 h54 h58 h59 h61 h64 h92 h94 h95 h96 h107 h114 h122 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u88 := (R (R u96 (R (R (R Z1635 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1636 u92 92) u94 94) u95 95) 96) u128 128)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u16 := (R u80 Z739 80)
  have u24 := (R u88 Z1163 88)
  have good : Claims4 f s2438119 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1371 u92 92) u95 95) u123 123),Z2367,Z3569⟩,⟨(R (R Z525 u67 67) u107 107),(R u50 Z1707 50),(R (R Z2616 u52 52) u59 59),Z3828⟩,⟨(R u65 Z832 65),(R u6 Z1923 6),Z2811,Z4057⟩,⟨(R u6 Z1074 6),Z2161,Z3158,Z4153⟩⟩,⟨⟨(R u70 Z278 70),Z1429,Z2398,Z3644⟩,⟨Z609,(R (R Z1772 u3 3) u43 43),Z2681,Z3868⟩,⟨(R (R Z894 u66 66) u114 114),(R u7 Z1974 7),Z2835,Z4076⟩,⟨(R u71 Z1155 71),(R Z2270 u107 107),(R (R (R (R Z3259 u95 95) u123 123) u125 125) u128 128),(R u71 Z1155 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1490,(R (R Z2456 u44 44) u64 64),Z3713⟩,⟨(R u70 Z664 70),Z1828,(R (R Z2722 u54 54) u61 61),Z4017⟩,⟨Z939,(R Z2033 u8 8),Z2856,Z4108⟩,⟨(R u57 Z1232 57),Z2317,Z3352,(R u57 Z1232 57)⟩⟩,⟨⟨(R Z446 u2 2),(R u1 Z1655 1),(R u57 Z2499 57),Z3783⟩,⟨(R u96 (R u80 Z768 80) 96),Z1879,Z2782,Z4037⟩,⟨Z1013,(R u57 Z2081 57),(R u121 Z2942 121),(R (R Z4126 u43 43) u107 107)⟩,⟨(R Z1291 u58 58),Z2341,Z3437,(R Z1291 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1378,Z2374,Z3575⟩,⟨(R (R Z552 u16 16) u44 44),Z1721,Z2626,Z3835⟩,⟨Z845,(R u70 Z1944 70),Z2815,Z4061⟩,⟨(R u88 (R u70 Z1095 70) 88),(R Z2168 u122 122),(R (R (R Z3183 u54 54) u58 58) u61 61),Z4157⟩⟩,⟨⟨(R u7 Z296 7),(R Z1450 u61 61),Z2412,Z3656⟩,⟨Z618,Z1784,Z2691,Z3876⟩,⟨Z902,(R u71 Z1993 71),Z2839,Z4082⟩,⟨(R u96 (R u88 Z1198 88) 96),Z2276,Z3318,(R u96 (R u88 Z1198 88) 96)⟩⟩,⟨⟨(R u65 Z411 65),(R Z1502 u32 32),Z2463,Z3754⟩,⟨(R u70 Z677 70),Z1841,Z2729,(R (R Z4022 u43 43) u107 107)⟩,⟨(R Z950 u67 67),Z2039,(R (R (R (R Z2881 u24 24) u52 52) u54 54) u64 64),Z4112⟩,⟨(R u121 Z1249 121),(R Z2326 u125 125),Z3376,(R u121 Z1249 121)⟩⟩,⟨⟨Z457,(R u65 Z1679 65),(R u121 Z2528 121),Z3789⟩,⟨(R u96 (R u80 Z781 80) 96),Z1884,Z2793,Z4042⟩,⟨Z1032,(R u121 Z2100 121),Z3052,(R (R Z4130 u43 43) u107 107)⟩,⟨(R Z1295 u58 58),Z2348,Z3491,(R Z1295 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z1385,Z2379,Z3589⟩,⟨(R u80 Z566 80),(R (R Z1742 u66 66) u114 114),(R Z2641 u123 123),Z3854⟩,⟨Z856,(R u70 Z1950 70),Z2820,Z4066⟩,⟨(R u7 Z1127 7),Z2262,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4161⟩⟩,⟨⟨(R u71 Z313 71),(R (R (R Z1476 u94 94) u95 95) u125 125),Z2424,Z3670⟩,⟨(R Z627 u69 69),(R (R Z1798 u67 67) u107 107),(R Z2695 u114 114),Z3880⟩,⟨(R Z921 u3 3),(R u71 Z2000 71),Z2845,Z4087⟩,⟨(R u88 (R Z1212 u72 72) 88),(R Z2299 u61 61),Z3327,(R u88 (R Z1212 u72 72) 88)⟩⟩,⟨⟨Z424,Z1549,(R u80 Z2474 80),Z3760⟩,⟨(R u7 Z706 7),Z1850,Z2742,Z4027⟩,⟨(R Z975 u52 52),Z2049,(R u88 Z2892 88),Z4117⟩,⟨(R u121 Z1257 121),Z2330,Z3384,(R u121 Z1257 121)⟩⟩,⟨⟨(R Z468 u66 66),Z1687,(R Z2537 u114 114),Z3805⟩,⟨(R u1 Z795 1),Z1892,(R Z2802 u114 114),Z4046⟩,⟨Z1039,Z2122,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4138⟩,⟨(R (R Z1319 u92 92) u122 122),Z2358,Z3509,(R (R Z1319 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1395,Z2386,Z3611⟩,⟨Z596,Z1746,(R Z2646 u123 123),Z3861⟩,⟨(R Z866 u2 2),(R u7 Z1965 7),Z2829,Z4072⟩,⟨(R u88 (R u71 Z1142 71) 88),Z2266,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4165⟩⟩,⟨⟨(R u1 Z373 1),(R (R Z1480 u95 95) u125 125),(R Z2433 u107 107),Z3707⟩,⟨(R u6 Z650 6),(R (R Z1823 u44 44) u52 52),Z2700,Z3884⟩,⟨Z931,Z2005,Z2850,(R (R Z4103 u43 43) u107 107)⟩,⟨(R u57 Z1225 57),Z2306,Z3335,(R u57 Z1225 57)⟩⟩,⟨⟨Z434,(R Z1555 u32 32),(R u57 (R u50 Z2490 50) 57),Z3775⟩,⟨(R u80 (R u71 Z721 71) 80),Z1866,(R Z2750 u125 125),Z4032⟩,⟨Z981,Z2064,(R u57 Z2926 57),Z4121⟩,⟨Z1269,Z2336,Z3390,Z1269⟩⟩,⟨⟨Z503,Z1698,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3823⟩,⟨(R u65 Z821 65),Z1905,Z2807,Z4051⟩,⟨Z1048,(R (R Z2141 u44 44) u58 58),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z4143⟩,⟨(R Z1344 u59 59),Z2362,Z3519,(R Z1344 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z1372 u92 92) u123 123),Z2368,Z3570⟩,⟨(R (R Z526 u67 67) u107 107),(R u50 Z1710 50),(R (R Z2618 u52 52) u59 59),Z3829⟩,⟨(R u65 Z834 65),(R u70 Z1938 70),Z2812,Z4058⟩,⟨(R u88 (R u70 Z1086 70) 88),(R Z2164 u122 122),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),Z4154⟩⟩,⟨⟨(R u70 Z279 70),Z1430,(R Z2404 u43 43),Z3645⟩,⟨Z610,Z1773,Z2682,Z3873⟩,⟨(R (R Z896 u66 66) u114 114),(R u7 Z1976 7),Z2836,Z4078⟩,⟨(R u88 Z1190 88),(R Z2271 u107 107),(R (R (R (R Z3260 u95 95) u123 123) u125 125) u128 128),(R u88 Z1190 88)⟩⟩,⟨⟨(R u65 Z402 65),Z1491,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3733⟩,⟨(R u70 Z668 70),Z1833,(R (R Z2724 u54 54) u61 61),Z4018⟩,⟨Z942,(R Z2034 u8 8),Z2857,Z4109⟩,⟨(R u57 Z1234 57),Z2320,Z3372,(R u57 Z1234 57)⟩⟩,⟨⟨Z450,(R u65 Z1670 65),(R u57 Z2502 57),Z3784⟩,⟨(R u96 (R u80 Z771 80) 96),Z1880,Z2783,(R (R Z4038 u43 43) u107 107)⟩,⟨Z1019,(R u57 Z2083 57),(R u121 Z2943 121),(R (R Z4127 u43 43) u107 107)⟩,⟨(R Z1292 u58 58),Z2343,Z3443,(R Z1292 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1379,Z2376,Z3577⟩,⟨(R (R Z553 u16 16) u44 44),Z1724,Z2627,Z3837⟩,⟨Z847,(R u70 Z1946 70),Z2817,Z4062⟩,⟨(R u88 (R u70 Z1099 70) 88),(R Z2169 u122 122),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4158⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1451 u61 61),Z2416,Z3658⟩,⟨Z619,(R (R Z1794 u67 67) u107 107),Z2692,Z3877⟩,⟨Z905,(R u71 Z1994 71),Z2841,Z4084⟩,⟨(R u96 (R u88 Z1200 88) 96),Z2281,Z3319,(R u96 (R u88 Z1200 88) 96)⟩⟩,⟨⟨(R u65 Z412 65),Z1545,Z2466,Z3756⟩,⟨(R u7 Z700 7),Z1847,Z2730,Z4023⟩,⟨Z951,Z2043,(R (R (R Z2884 u24 24) u52 52) u64 64),(R (R Z4113 u43 43) u107 107)⟩,⟨(R u121 Z1251 121),(R Z2327 u125 125),Z3378,(R u121 Z1251 121)⟩⟩,⟨⟨Z459,(R u65 Z1681 65),(R u121 Z2529 121),Z3792⟩,⟨(R u96 (R u80 Z784 80) 96),Z1886,Z2794,Z4043⟩,⟨Z1034,(R u121 Z2107 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R Z4131 u43 43) u107 107)⟩,⟨Z1303,Z2351,Z3500,Z1303⟩⟩⟩,⟨⟨⟨Z187,Z1389,Z2381,Z3591⟩,⟨(R Z577 u92 92),(R (R Z1743 u66 66) u114 114),(R Z2642 u123 123),Z3858⟩,⟨(R u50 Z858 50),(R u70 Z1951 70),Z2821,(R (R Z4067 u43 43) u107 107)⟩,⟨(R u7 Z1129 7),Z2263,Z3211,Z4162⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z1477 u94 94) u95 95) u125 125),(R Z2429 u107 107),Z3689⟩,⟨(R Z628 u69 69),Z1799,(R Z2696 u114 114),Z3881⟩,⟨(R Z924 u3 3),(R u71 Z2002 71),Z2846,Z4088⟩,⟨Z1216,(R Z2302 u61 61),Z3328,Z1216⟩⟩,⟨⟨Z425,Z1550,(R u80 Z2476 80),Z3761⟩,⟨(R Z709 u16 16),Z1851,Z2745,Z4028⟩,⟨(R (R Z976 u24 24) u52 52),Z2051,(R u88 Z2898 88),Z4118⟩,⟨(R u121 Z1258 121),Z2332,Z3385,(R u121 Z1258 121)⟩⟩,⟨⟨(R Z469 u66 66),Z1693,(R u50 Z2551 50),Z3806⟩,⟨(R u1 Z798 1),Z1895,(R Z2804 u114 114),Z4047⟩,⟨Z1041,Z2126,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4139⟩,⟨(R (R Z1320 u94 94) u122 122),Z2359,Z3510,(R (R Z1320 u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z1396 u32 32),Z2390,Z3613⟩,⟨Z599,Z1749,Z2678,Z3862⟩,⟨Z873,(R u7 Z1967 7),Z2832,Z4073⟩,⟨(R u88 (R u71 Z1146 71) 88),Z2267,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4166⟩⟩,⟨⟨(R u1 Z377 1),Z1486,(R Z2434 u107 107),Z3708⟩,⟨(R u6 Z651 6),(R (R Z1824 u44 44) u52 52),Z2712,Z3885⟩,⟨Z933,Z2011,Z2853,Z4104⟩,⟨(R u57 Z1226 57),Z2309,Z3337,(R u57 Z1226 57)⟩⟩,⟨⟨Z437,(R u1 Z1644 1),(R u57 (R u50 Z2493 50) 57),Z3776⟩,⟨(R u71 Z723 71),Z1869,(R Z2751 u125 125),Z4033⟩,⟨(R u88 Z984 88),(R u57 Z2070 57),(R u57 Z2927 57),Z4122⟩,⟨Z1274,Z2337,Z3413,Z1274⟩⟩,⟨⟨Z506,(R u50 Z1701 50),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3824⟩,⟨(R u65 Z824 65),(R u6 Z1912 6),Z2808,Z4052⟩,⟨(R Z1051 u69 69),(R Z2142 u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4144⟩,⟨(R Z1345 u59 59),Z2363,Z3564,(R Z1345 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z1373 u92 92) u95 95) u123 123),Z2371,Z3572⟩,⟨Z527,(R Z1715 u2 2),Z2621,Z3830⟩,⟨(R u65 Z837 65),(R u70 Z1940 70),Z2813,Z4059⟩,⟨(R u70 Z1089 70),(R Z2166 u122 122),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4155⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1439,Z2410,Z3651⟩,⟨Z612,Z1775,Z2683,Z3874⟩,⟨(R (R Z897 u66 66) u114 114),(R u7 Z1978 7),Z2837,Z4079⟩,⟨(R u96 (R u88 Z1191 88) 96),(R Z2273 u107 107),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u96 (R u88 Z1191 88) 96)⟩⟩,⟨⟨(R u65 Z405 65),Z1499,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3735⟩,⟨(R u80 (R u70 Z670 70) 80),Z1837,(R (R Z2725 u54 54) u61 61),Z4020⟩,⟨(R Z945 u67 67),(R Z2035 u8 8),Z2859,Z4110⟩,⟨(R u57 Z1235 57),(R Z2323 u125 125),Z3373,(R u57 Z1235 57)⟩⟩,⟨⟨Z453,(R u65 Z1673 65),(R u57 Z2505 57),Z3786⟩,⟨(R u96 (R u80 Z775 80) 96),Z1881,Z2787,Z4039⟩,⟨Z1022,(R u121 Z2096 121),(R u121 Z2944 121),(R (R Z4128 u43 43) u107 107)⟩,⟨(R Z1293 u58 58),Z2345,Z3446,(R Z1293 u58 58)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1383,Z2377,Z3581⟩,⟨(R u80 Z554 80),Z1730,Z2630,Z3839⟩,⟨(R u50 Z849 50),(R u70 Z1947 70),Z2818,Z4063⟩,⟨(R u70 Z1102 70),Z2260,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4159⟩⟩,⟨⟨(R u71 Z311 71),(R Z1453 u61 61),Z2418,Z3661⟩,⟨Z622,(R (R Z1796 u67 67) u107 107),Z2693,Z3878⟩,⟨Z907,(R u71 Z1997 71),Z2843,Z4085⟩,⟨(R u96 (R u88 Z1204 88) 96),Z2287,Z3320,(R u96 (R u88 Z1204 88) 96)⟩⟩,⟨⟨Z417,Z1546,(R u80 Z2468 80),Z3758⟩,⟨(R u7 Z701 7),Z1848,Z2736,Z4024⟩,⟨(R (R Z973 u24 24) u52 52),Z2045,(R (R (R (R Z2885 u24 24) u52 52) u54 54) u64 64),Z4114⟩,⟨(R u121 Z1252 121),(R Z2328 u125 125),Z3380,(R u121 Z1252 121)⟩⟩,⟨⟨Z463,(R u65 Z1682 65),(R u121 Z2531 121),Z3801⟩,⟨(R u80 (R Z787 u72 72) 80),Z1889,(R Z2800 u114 114),Z4044⟩,⟨Z1035,(R u121 Z2109 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4132⟩,⟨(R (R (R Z1317 u92 92) u94 94) u122 122),Z2356,Z3501,(R (R (R Z1317 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1390,Z2382,Z3602⟩,⟨Z580,(R (R Z1744 u66 66) u114 114),(R Z2644 u123 123),Z3859⟩,⟨(R u50 Z860 50),Z1952,Z2823,Z4069⟩,⟨(R u7 Z1130 7),Z2264,Z3231,Z4163⟩⟩,⟨⟨Z368,(R (R (R Z1478 u94 94) u95 95) u125 125),(R Z2430 u107 107),Z3690⟩,⟨Z633,Z1800,(R Z2697 u114 114),Z3882⟩,⟨Z928,(R u71 Z2003 71),Z2847,Z4089⟩,⟨(R u57 Z1220 57),Z2303,Z3331,(R u57 Z1220 57)⟩⟩,⟨⟨Z427,Z1552,(R Z2482 u128 128),Z3762⟩,⟨(R u80 (R u71 Z714 71) 80),Z1852,(R Z2747 u125 125),Z4030⟩,⟨(R (R Z977 u24 24) u52 52),Z2054,(R u88 Z2901 88),Z4119⟩,⟨(R u121 Z1260 121),Z2333,Z3386,(R u121 Z1260 121)⟩⟩,⟨⟨Z474,Z1695,(R (R (R (R u50 Z2562 50) u52 52) u54 54) u58 58),Z3808⟩,⟨(R u1 Z800 1),(R Z1900 u69 69),(R Z2805 u114 114),Z4048⟩,⟨Z1043,(R (R Z2138 u44 44) u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128),Z4141⟩,⟨(R (R (R Z1321 u92 92) u94 94) u122 122),Z2360,Z3512,(R (R (R Z1321 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R Z1400 u32 32),Z2392,Z3633⟩,⟨(R Z601 u5 5),Z1752,Z2679,Z3863⟩,⟨Z876,(R u7 Z1968 7),Z2833,Z4074⟩,⟨(R u71 Z1148 71),Z2268,(R (R Z3237 u59 59) u61 61),Z4167⟩⟩,⟨⟨(R u1 Z379 1),Z1487,Z2435,Z3710⟩,⟨(R u6 Z653 6),(R (R Z1825 u44 44) u52 52),Z2713,Z4015⟩,⟨Z935,Z2016,Z2854,Z4105⟩,⟨(R u57 Z1229 57),Z2311,Z3339,(R u57 Z1229 57)⟩⟩,⟨⟨Z440,(R u1 Z1647 1),(R u57 (R u50 Z2496 50) 57),Z3778⟩,⟨(R u71 Z727 71),(R Z1874 u5 5),(R Z2752 u125 125),Z4034⟩,⟨(R Z1001 u92 92),(R u57 Z2072 57),(R u57 Z2928 57),(R (R Z4123 u43 43) u107 107)⟩,⟨Z1277,Z2339,Z3415,Z1277⟩⟩,⟨⟨Z512,Z1704,Z2594,Z3826⟩,⟨(R u65 Z828 65),(R u6 Z1914 6),Z2809,(R (R Z4053 u43 43) u107 107)⟩,⟨(R Z1053 u69 69),Z2154,(R (R (R Z3103 u92 92) u123 123) u128 128),Z4145⟩,⟨(R Z1346 u59 59),Z2365,Z3566,(R Z1346 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1377,Z2372,Z3574⟩,⟨(R Z551 u44 44),Z1720,Z2624,Z3833⟩,⟨Z840,(R u70 Z1941 70),Z2814,Z4060⟩,⟨(R u70 Z1093 70),(R Z2167 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4156⟩⟩,⟨⟨(R u7 Z295 7),Z1440,Z2411,Z3654⟩,⟨Z616,Z1778,Z2690,Z3875⟩,⟨Z898,(R u71 Z1991 71),Z2838,(R (R Z4080 u43 43) u107 107)⟩,⟨(R u96 (R u88 Z1194 88) 96),(R Z2274 u107 107),Z3317,(R u96 (R u88 Z1194 88) 96)⟩⟩,⟨⟨(R u65 Z409 65),Z1500,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3746⟩,⟨(R u80 (R u70 Z674 70) 80),Z1839,(R Z2726 u61 61),Z4021⟩,⟨(R Z947 u67 67),Z2038,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4111⟩,⟨(R u121 Z1246 121),(R Z2325 u125 125),Z3375,(R u121 Z1246 121)⟩⟩,⟨⟨Z454,(R u65 Z1676 65),(R u121 Z2525 121),Z3787⟩,⟨(R u96 (R u80 Z777 80) 96),Z1883,Z2788,Z4040⟩,⟨(R Z1027 u5 5),(R u121 Z2098 121),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z4129 u43 43) u107 107)⟩,⟨(R Z1294 u58 58),Z2346,Z3463,(R Z1294 u58 58)⟩⟩⟩,⟨⟨⟨Z161,Z1384,Z2378,Z3586⟩,⟨(R u80 Z560 80),(R Z1741 u66 66),Z2639,Z3840⟩,⟨(R u50 Z854 50),(R u70 Z1949 70),Z2819,Z4065⟩,⟨(R u7 Z1126 7),Z2261,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4160⟩⟩,⟨⟨(R u71 Z312 71),Z1471,Z2422,Z3663⟩,⟨Z625,(R (R Z1797 u67 67) u107 107),(R Z2694 u114 114),Z3879⟩,⟨Z913,(R u71 Z1999 71),Z2844,Z4086⟩,⟨(R u96 (R u88 Z1207 88) 96),(R Z2297 u61 61),Z3321,(R u96 (R u88 Z1207 88) 96)⟩⟩,⟨⟨Z421,Z1547,(R u80 Z2470 80),Z3759⟩,⟨(R u7 Z704 7),Z1849,Z2739,Z4026⟩,⟨(R (R Z974 u24 24) u52 52),Z2048,Z2886,Z4115⟩,⟨(R u121 Z1255 121),Z2329,Z3382,(R u121 Z1255 121)⟩⟩,⟨⟨Z466,(R u65 Z1684 65),(R u121 Z2532 121),Z3803⟩,⟨Z792,Z1890,(R Z2801 u114 114),Z4045⟩,⟨Z1037,Z2117,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4137⟩,⟨(R (R (R Z1318 u92 92) u94 94) u122 122),Z2357,Z3505,(R (R (R Z1318 u92 92) u94 94) u122 122)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1391,Z2385,Z3610⟩,⟨Z590,(R (R Z1745 u66 66) u114 114),(R Z2645 u123 123),Z3860⟩,⟨(R u50 Z863 50),Z1958,Z2824,Z4071⟩,⟨(R u88 (R u71 Z1139 71) 88),Z2265,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4164⟩⟩,⟨⟨(R u1 Z370 1),(R (R Z1479 u94 94) u125 125),(R Z2431 u107 107),Z3696⟩,⟨(R u6 Z642 6),Z1812,(R Z2699 u114 114),Z3883⟩,⟨Z929,(R u71 Z2004 71),Z2849,Z4102⟩,⟨(R u57 Z1223 57),Z2304,Z3333,(R u57 Z1223 57)⟩⟩,⟨⟨Z431,Z1553,Z2488,Z3763⟩,⟨(R u80 (R u71 Z717 71) 80),Z1860,(R Z2748 u125 125),Z4031⟩,⟨(R u88 Z978 88),(R Z2061 u72 72),(R Z2906 u128 128),Z4120⟩,⟨(R u121 Z1261 121),Z2335,Z3388,(R u121 Z1261 121)⟩⟩,⟨⟨Z480,(R u50 Z1696 50),(R (R (R (R u50 Z2563 50) u52 52) u54 54) u58 58),Z3818⟩,⟨(R u1 Z811 1),(R Z1901 u69 69),Z2806,Z4049⟩,⟨Z1045,(R (R Z2140 u44 44) u58 58),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z4142⟩,⟨Z1322,Z2361,Z3515,Z1322⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1428,Z2396,Z3635⟩,⟨(R Z602 u5 5),(R (R Z1768 u3 3) u43 43),Z2680,Z3866⟩,⟨Z882,(R u7 Z1973 7),Z2834,Z4075⟩,⟨(R u71 Z1152 71),Z2269,(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 Z1152 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1488,Z2437,Z3712⟩,⟨(R u80 (R u70 Z661 70) 80),Z1826,(R (R Z2721 u54 54) u61 61),Z4016⟩,⟨Z937,Z2028,Z2855,Z4107⟩,⟨(R u57 Z1231 57),Z2315,Z3341,(R u57 Z1231 57)⟩⟩,⟨⟨(R Z443 u2 2),(R u1 Z1653 1),(R u57 (R u50 Z2497 50) 57),Z3780⟩,⟨(R u71 Z730 71),(R Z1875 u5 5),Z2781,Z4036⟩,⟨Z1004,(R u57 Z2074 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4124 u43 43) u107 107)⟩,⟨Z1280,Z2340,Z3417,Z1280⟩⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u50 Z1705 50),(R (R Z2615 u52 52) u59 59),Z3827⟩,⟨(R u65 Z830 65),(R u6 Z1920 6),Z2810,Z4055⟩,⟨Z1057,Z2158,(R (R (R Z3104 u92 92) u122 122) u128 128),Z4146⟩,⟨(R (R (R Z1370 u92 92) u95 95) u123 123),Z2366,Z3568,(R (R (R Z1370 u92 92) u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
