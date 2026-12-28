import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2476098 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12482723847) (lf 286725) (lf 286725)) (lf 3288703013) (lf 129207314768067) (lf 679987)) (node (node (lf 663569) (lf 131952670539816) (lf 663569) (lf 663569)) (lf 1387141674136010772) (lf 121510330671253) (lf 3178765)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (lf 68723570860077) (lf 139103053766813) (lf 3309887)) (node (lf 10625473221738958618640) (lf 5167980613) (lf 199018785882154) (lf 3375481))) (node (node (node (lf 1220741) (lf 16912539772) (lf 1220741) (lf 1220741)) (lf 7449468971) (lf 14832738501) (lf 140754200363192)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 118761685926038) (lf 3277079)) (node (node (lf 102814874558611) (lf 17047715964) (lf 102814874558611) (lf 102814874558611)) (lf 1135011022429847708) (lf 140752254075088) (lf 3342667)) (node (lf 99517413531813) (lf 56630687948871) (lf 139104396091565) (lf 3383707))) (node (node (node (lf 7379454313395251101828) (lf 15435874321) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7583703087) (lf 16040714443) (lf 140754603065534)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 14564368537) (lf 3211559)) (node (lf 4093878293) (lf 140200551833759) (lf 196819964190758) (lf 3391845)) (node (lf 127005875364007) (lf 40136939708425) (lf 13503516619794991923246) (lf 12214902838))) (node (node (node (lf 385055) (lf 117657945423896) (lf 385055) (lf 385055)) (lf 3691405347) (lf 5839151171) (lf 3162371)) (node (node (lf 118209782145171) (lf 15436775526) (lf 118209782145171) (lf 118209782145171)) (lf 105016045559963) (lf 120960977551514) (lf 3375413)) (node (lf 4228128799) (lf 5033730115) (lf 132506789404841) (lf 3285391)) (node (lf 8560118009301034107016) (lf 8560226109437932765320) (lf 62129856716849) (lf 16643981317)))) (node (node (node (node (lf 1204357) (lf 1736839) (lf 1204357) (lf 1204357)) (lf 15906218155) (lf 1679437) (lf 1728691)) (node (node (lf 1712273) (lf 100067638165556) (lf 1712273) (lf 1712273)) (lf 846777897163571364) (lf 972894631594852500) (lf 3293453)) (node (node (lf 6789122479188201341064) (lf 136354877866086) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 16980353229) (lf 3440961)) (node (lf 2617548835) (lf 117111747322053) (lf 129207851638955) (lf 3473785))) (node (node (node (lf 73735) (lf 11275477032) (lf 73735) (lf 73735)) (lf 91277957943850287122169894) (lf 1695823) (lf 2072701)) (node (node (lf 29139004497941) (lf 119858981978166) (lf 29139004497941) (lf 29139004497941)) (lf 105015642742935) (lf 14564384981) (lf 3490073)) (node (lf 120409073901723) (lf 4228341807) (lf 140751985574048) (lf 3359063)) (node (lf 30239321546787) (lf 127007486189767) (lf 1135037413930401964) (lf 1106053))) (node (node (node (lf 630829) (lf 16107044881) (lf 630829) (lf 630829)) (lf 91882494582086001678942224) (lf 62127843434573) (lf 17114710206)) (node (node (lf 47832447000599) (lf 17047175226) (lf 47832447000599) (lf 47832447000599)) (lf 833265998702641304) (lf 16711885001) (lf 3408169)) (node (lf 12684861595) (lf 1144019320927797406) (lf 131407277777123) (lf 3539301)) (node (lf 1035927981531652230) (lf 1477224663142154248) (lf 140203907735783) (lf 13422862408))) (node (node (node (lf 1695889) (lf 131951596797976) (lf 1695889) (lf 1695889)) (lf 12282405043) (lf 14430150867) (lf 3227907)) (node (node (lf 7896026205551422750854) (lf 16913170556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015911211163) (lf 68725718605901) (lf 3522869)) (node (lf 6375858207) (lf 13624713411) (lf 136905372803273) (lf 3408241)) (node (lf 58827831861283) (lf 1663051) (lf 202317723467824) (lf 2080773)))) (node (node (node (node (lf 1597587) (lf 14630838362) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 6241755205) (lf 3080313)) (node (node (lf 3422740499) (lf 117659824472116) (lf 3422740499) (lf 3422740499)) (lf 846777897163456660) (lf 52232641470535) (lf 3244303)) (node (node (lf 7969822190145161576584) (lf 136355146301546) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916399665325) (lf 9298154428528259072156) (lf 3424579)) (node (lf 3422871587) (lf 954875284611965060) (lf 1062978719843958954) (lf 3219847))) (node (node (node (lf 1122439) (lf 12483436602) (lf 1122439) (lf 1122439)) (lf 12819226795) (lf 7449747535) (lf 208915598639164)) (node (node (lf 117108525670547) (lf 136351656640566) (lf 117108525670547) (lf 117108525670547)) (lf 855785096552431766) (lf 14564384969) (lf 3178785)) (node (lf 981886983952621714) (lf 34638576148511) (lf 15772442819) (lf 3490135)) (node (lf 56628540153895) (lf 127008023044291) (lf 62129856929871) (lf 1187973))) (node (node (node (lf 1679505) (lf 16912449553) (lf 1679505) (lf 1679505)) (lf 1080961229026328720) (lf 12396716465226540220432) (lf 141304358969585)) (node (node (lf 47832447049751) (lf 126457259802696) (lf 47832447049751) (lf 47832447049751)) (lf 1116994424494424216) (lf 9150562459341049888920) (lf 3522857)) (node (lf 14832378013) (lf 1441185969645944864) (lf 131407143297191) (lf 3457383)) (node (lf 1333091880732508196) (lf 128107668906183) (lf 140203773485287) (lf 14362386518))) (node (node (node (lf 1433759) (lf 98967321215016) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 14698602707) (lf 3326211)) (node (node (lf 1261021641035644936) (lf 128657222615126) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 855786745484361882) (lf 14832853205) (lf 3473719)) (node (lf 12819112095) (lf 14161600707) (lf 1117024664621465800) (lf 3506545)) (node (lf 129204361732267) (lf 12175256455500821782594) (lf 141303419347177) (lf 1187975)))) (node (node (node (node (lf 172037) (lf 16107044871) (lf 172037) (lf 172037)) (lf 3288719403) (lf 15906480331) (lf 141303956185305)) (node (node (lf 12013707411) (lf 131953475846196) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 1540278906820018198) (lf 3391763)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 17248788697) (lf 3211591)) (node (lf 3020234789) (lf 47834058006599) (lf 132507057873069) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 1736849) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 14027448523) (lf 140754468831420)) (node (node (lf 117110136348821) (lf 14228602938) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297269) (lf 119311441666201) (lf 3227941)) (node (lf 6241361947) (lf 140200551866551) (lf 23891312676) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 8486466157489772093574) (lf 61030076833871) (lf 11275378728))) (node (node (node (lf 1417373) (lf 92369177608216) (lf 1417373) (lf 1417373)) (lf 3959857203) (lf 16174948553) (lf 17249050873)) (node (node (lf 118208171548823) (lf 138551887888456) (lf 118208171548823) (lf 118208171548823)) (lf 11584834534455804051482) (lf 12765570287955625001034) (lf 3440943)) (node (lf 8117414157133615939732) (lf 175926021586976) (lf 1071984270166769830) (lf 3391851)) (node (lf 6789194545579406164104) (lf 128107668971721) (lf 140203773452463) (lf 15704342533))) (node (node (node (lf 1187857) (lf 14228455464) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 14698569875) (lf 3482023)) (node (node (lf 101715631349911) (lf 17047404630) (lf 101715631349911) (lf 101715631349911)) (lf 4094124061) (lf 121510733455565) (lf 3391803)) (node (lf 1318945) (lf 8338874188302428700867) (lf 1117024664621220008) (lf 3473779)) (node (lf 128654538801323) (lf 129207314784459) (lf 9445818464107210014928) (lf 12080021511))))) (node (node (node (node (node (lf 548883) (lf 12483354682) (lf 548883) (lf 548883)) (lf 4094009381) (lf 981897982156300482) (lf 24830951474)) (node (node (lf 1187977) (lf 136350717116456) (lf 1187977) (lf 1187977)) (lf 103916265447603) (lf 990910679573217476) (lf 3195149)) (node (node (lf 119309428007061) (lf 17047437402) (lf 119309428007061) (lf 119309428007061)) (lf 4094074925) (lf 14832804045) (lf 3350935)) (node (lf 10805829785) (lf 11953832472922519257092) (lf 131407546245323) (lf 3408249))) (node (node (node (lf 1351813) (lf 2080775) (lf 1351813) (lf 1351813)) (lf 4228243495) (lf 15906480325) (lf 140754200232120)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (lf 101717107957927) (lf 972895731106496662) (lf 3375385)) (node (lf 120409073885339) (lf 1135011022027194524) (lf 120960776274080) (lf 3178833)) (node (lf 94569275629700) (lf 98530627489893313900199942) (lf 1135039063399416012) (lf 57349))) (node (node (node (lf 368645) (lf 15436226662) (lf 368645) (lf 368645)) (lf 3288703017) (lf 16040714439) (lf 17181958334)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280873) (lf 136903762026697) (lf 3227943)) (node (lf 6241624093) (lf 860289795624386718) (lf 1612349146650951718) (lf 3424613)) (node (lf 819750800968704134) (lf 44535120437257) (lf 140203907735787) (lf 12482723845))) (node (node (node (lf 9961593105864873607174) (lf 119856968712216) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3691405331) (lf 5839151123) (lf 3187075)) (node (node (lf 118209782210711) (lf 15705210986) (lf 118209782210711) (lf 118209782210711)) (lf 103916399648923) (lf 990912328639266970) (lf 3391797)) (node (lf 2080595991) (lf 5570601027) (lf 136904835915977) (lf 3309935)) (node (lf 1400875) (lf 8560262138234951729288) (lf 202317723713616) (lf 16644087928)))) (node (node (node (node (lf 1597573) (lf 14362001415) (lf 1597573) (lf 1597573)) (lf 11879686309) (lf 5167996997) (lf 15168323762)) (node (node (lf 1543675923) (lf 102266661453876) (lf 1543675923) (lf 1543675923)) (lf 846777897163571348) (lf 990909030104334484) (lf 3326221)) (node (node (lf 7969714099905612644488) (lf 138553901154406) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107741) (lf 16980353181) (lf 3506497)) (node (lf 2885984291) (lf 918844288368394372) (lf 1071986469458690250) (lf 3506553))) (node (node (node (lf 188423) (lf 12080783412) (lf 188423) (lf 188423)) (lf 12819243183) (lf 5436465227) (lf 25502392412)) (node (node (lf 10182836931262867980292) (lf 126456051843126) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 855785096552530086) (lf 119311441764553) (lf 3522841)) (node (lf 120409073868947) (lf 4228341791) (lf 1153042465383121056) (lf 3408215)) (node (lf 56627600613411) (lf 127008023060679) (lf 1135039063399170220) (lf 139269))) (node (node (node (lf 9887797121271134814212) (lf 16107315312) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 62127843434569) (lf 141304359002361)) (node (node (lf 30238650327059) (lf 14228717640) (lf 30238650327059) (lf 30238650327059)) (lf 1116994424628740264) (lf 14564270233) (lf 3424553)) (node (lf 14832345243) (lf 4228358193) (lf 128108608643271) (lf 3359079)) (node (lf 1384489) (lf 1477224663142137864) (lf 132507192058031) (lf 1736709))) (node (node (node (lf 1302663) (lf 136349643374616) (lf 1302663) (lf 1302663)) (lf 12550840499) (lf 14698586323) (lf 3260675)) (node (node (lf 1253401) (lf 2080980) (lf 1253401) (lf 1253401)) (lf 855787295844221098) (lf 68725718605853) (lf 3359031)) (node (lf 86441664369572614550798358) (lf 14161584323) (lf 136905372803241) (lf 3441009)) (node (lf 10994520702001000833058) (lf 58829979623499) (lf 132507192107241) (lf 2080901)))) (node (node (node (node (lf 106662426886276) (lf 15435874311) (lf 106662426886276) (lf 106662426886276)) (lf 15906218149) (lf 14027432139) (lf 3080313)) (node (node (lf 82814444134824463330082835) (lf 119858847760436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 47834326425623) (lf 3260687)) (node (node (lf 7969822190145161560200) (lf 138554169589866) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916399665309) (lf 52232909938767) (lf 3195205)) (node (lf 1351717) (lf 1630279) (lf 1071985919098699946) (lf 3375485))) (node (node (node (lf 1237127) (lf 13422362641) (lf 1237127) (lf 1237127)) (lf 16040452267) (lf 6375989319) (lf 208915598639164)) (node (node (lf 117110136283283) (lf 138550679928886) (lf 117110136283283) (lf 117110136283283)) (lf 855784546461073558) (lf 16711885015) (lf 3211553)) (node (lf 1286173) (lf 11732412989545260630046) (lf 128658297348290) (lf 3539287)) (node (lf 56628540137507) (lf 127008023109831) (lf 62129856929839) (lf 10200743941))) (node (node (node (lf 1286277) (lf 16912621692) (lf 1286277) (lf 1286277)) (lf 1080961228892078224) (lf 14027448521) (lf 17249067257)) (node (node (lf 84023517438318590189256710) (lf 128656283091016) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1531963) (lf 1794139) (lf 3162411)) (node (lf 12684861589) (lf 175926021685296) (lf 1071984270166999238) (lf 3506535)) (node (lf 1333088032240467976) (lf 128107132035269) (lf 140203773485263) (lf 14630469637))) (node (node (node (lf 1695903) (lf 100066832859176) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 14430134467) (lf 3350935)) (node (node (lf 1261025489527685128) (lf 131955757547606) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1548349) (lf 14832853197) (lf 3506487)) (node (lf 10671579287) (lf 15235342531) (lf 1117024664621465768) (lf 3359091)) (node (lf 129205167038635) (lf 12175328513094859710530) (lf 132507057856721) (lf 10201653272)))) (node (node (node (node (lf 303109) (lf 16107233392) (lf 303109) (lf 303109)) (lf 3288719399) (lf 14027432133) (lf 141303956185273)) (node (node (lf 10403111059) (lf 136351522422836) (lf 10403111059) (lf 10403111059)) (lf 1396149973036711974) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 50031738740763) (lf 17047617648) (lf 50031738740763) (lf 50031738740763)) (lf 139100905971885) (lf 17248788641) (lf 3408201)) (node (lf 3557105701) (lf 56630151028807) (lf 139104127639757) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 14362001425) (lf 110512261243017) (lf 110512261243017)) (lf 8781505959783715651750) (lf 14027448519) (lf 140754468700348)) (node (node (lf 6641530511650192507012) (lf 117660227125306) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101717107875993) (lf 136903762043033) (lf 3309861)) (node (lf 2214830101) (lf 140200551866543) (lf 23891312676) (lf 3318163)) (node (lf 88859811120685952352403462) (lf 8486466157489704943750) (lf 61030076833839) (lf 12080021509))) (node (node (node (lf 1679517) (lf 100065759117336) (lf 1679517) (lf 1679517)) (lf 3557187619) (lf 8855378520966094717072) (lf 17249050865)) (node (node (lf 118209782161559) (lf 17047289928) (lf 118209782161559) (lf 118209782161559)) (lf 11584834534455803985946) (lf 12765570287405265141786) (lf 3211569)) (node (lf 1302559) (lf 175925887369248) (lf 1071983720075411622) (lf 3441003)) (node (lf 8560081976655523119240) (lf 128107132035209) (lf 8855513644349823500462) (lf 15704563818))) (node (node (node (lf 139273) (lf 117659019165736) (lf 139273) (lf 139273)) (lf 1387141674136125476) (lf 117112149942421) (lf 3514795)) (node (node (lf 119307817394327) (lf 126458467762266) (lf 119307817394327) (lf 119307817394327)) (lf 8389107771) (lf 139103053766869) (lf 3440955)) (node (lf 2214846493) (lf 1613893) (lf 1925227) (lf 3506547)) (node (lf 1417261) (lf 120410416439491) (lf 9445818464107209818288) (lf 12080701492))))) (node (node (node (node (node (lf 548899) (lf 13422878792) (lf 548899) (lf 548899)) (lf 11611234469) (lf 1053955576194228418) (lf 1859795)) (node (node (lf 1319057) (lf 138549740404776) (lf 1319057) (lf 1319057)) (lf 103915996995733) (lf 8117540287063797563540) (lf 3244301)) (node (node (lf 101715631349897) (lf 128658296356966) (lf 101715631349897) (lf 101715631349897)) (lf 4094074909) (lf 16980353237) (lf 3375425)) (node (lf 10805813401) (lf 117111478853827) (lf 130307900334251) (lf 3424633))) (node (node (node (lf 1613957) (lf 2080903) (lf 1613957) (lf 1613957)) (lf 7449468967) (lf 15906611405) (lf 136904768684216)) (node (node (lf 29138736029715) (lf 14228570166) (lf 29138736029715) (lf 29138736029715)) (lf 101717107957911) (lf 118761685827734) (lf 3424537)) (node (lf 102815008776339) (lf 1564735) (lf 140752254075040) (lf 3211601)) (node (lf 98967590576260) (lf 118210990497987) (lf 1135039063399415980) (lf 1105925))) (node (node (node (lf 368669) (lf 15704342545) (lf 368669) (lf 368669)) (lf 7583703085) (lf 1071971074416656582) (lf 140754603065534)) (node (node (lf 30238650343447) (lf 136351925076026) (lf 30238650343447) (lf 30238650343447)) (lf 136901614280857) (lf 119311307448473) (lf 3309863)) (node (lf 10805813403) (lf 1144019321196298414) (lf 196819494158374) (lf 3457381)) (node (lf 1035923583082487942) (lf 1477224663142154308) (lf 132507192090831) (lf 12483338298))) (node (node (node (lf 1302673) (lf 126454038577176) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 6107586627) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 16107864176) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015911276715) (lf 120410617757850) (lf 3424565)) (node (lf 4228112407) (lf 11880072519325024026691) (lf 136904835915945) (lf 3342703)) (node (lf 58827831877675) (lf 8560262142083443769480) (lf 202317723713584) (lf 16912449541)))) (node (node (node (node (lf 1204359) (lf 14362402902) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 5436448837) (lf 3080313)) (node (node (lf 1812111379) (lf 109963242962996) (lf 1812111379) (lf 1812111379)) (lf 828761849185206420) (lf 990910679573102740) (lf 3162383)) (node (node (lf 7969822190145161576596) (lf 17047535718) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723570810909) (lf 139103053717709) (lf 3522881)) (node (lf 3422855203) (lf 954873085387358340) (lf 1071986469458690218) (lf 3539321))) (node (node (node (lf 319495) (lf 12215001142) (lf 319495) (lf 319495)) (lf 16040468655) (lf 5436465223) (lf 25502392380)) (node (node (lf 99516071190675) (lf 128655075131446) (lf 99516071190675) (lf 99516071190675)) (lf 855785096552530070) (lf 136903762043093) (lf 3277083)) (node (lf 837756402579759250) (lf 4228309039) (lf 15772475619) (lf 3424599)) (node (lf 30239724216359) (lf 118211393151171) (lf 1957999) (lf 1187845))) (node (node (node (lf 1286289) (lf 16643981329) (lf 1286289) (lf 1286289)) (lf 132503030833321) (lf 62127843418185) (lf 141304359002353)) (node (node (lf 47830836371475) (lf 117661166649416) (lf 47830836371475) (lf 47830836371475)) (lf 1116994424628740248) (lf 16711884953) (lf 3457321)) (node (lf 10805813397) (lf 4228259873) (lf 131407277777095) (lf 3408231)) (node (lf 26940786663461) (lf 128106595147973) (lf 140203907735759) (lf 1736837))) (node (node (node (lf 1433735) (lf 138548666662936) (lf 1433735) (lf 1433735)) (lf 12148170899) (lf 14295916739) (lf 3293443)) (node (node (lf 18143619768341) (lf 119861129461846) (lf 18143619768341) (lf 18143619768341)) (lf 855787295844221082) (lf 1567303803656044572) (lf 3408183)) (node (lf 10805829787) (lf 15235326147) (lf 132506789159081) (lf 3457393)) (node (lf 10994736874783114616866) (lf 58829979639883) (lf 141303419363561) (lf 1187847)))) (node (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (lf 15906349229) (lf 13758980293) (lf 3080313)) (node (node (lf 10134659219) (lf 126455917625396) (lf 10134659219) (lf 10134659219)) (lf 34638307680295) (lf 1540282755446358086) (lf 3293455)) (node (node (lf 1269787) (lf 17047568490) (lf 1269787) (lf 1269787)) (lf 139100906021045) (lf 52232909938719) (lf 3227973)) (node (lf 2751766563) (lf 47833655337027) (lf 139104396091627) (lf 3391869))) (node (node (node (lf 1368199) (lf 13422960712) (lf 1368199) (lf 1368199)) (lf 12819226791) (lf 7449731143) (lf 141304224653501)) (node (node (lf 117108525703317) (lf 17047142454) (lf 117108525703317) (lf 117108525703317)) (lf 101717107974313) (lf 14564384921) (lf 3277089)) (node (lf 2214830107) (lf 105015911309487) (lf 2916420) (lf 3359067)) (node (lf 56628540203047) (lf 7896134315035445444742) (lf 62129856897103) (lf 10201636888))) (node (node (node (lf 1417349) (lf 2080785) (lf 1417349) (lf 1417349)) (lf 1466419) (lf 16174948559) (lf 17249067249)) (node (node (lf 118207768879251) (lf 131954818023496) (lf 118207768879251) (lf 118207768879251)) (lf 34638576115755) (lf 52233044189259) (lf 3260715)) (node (lf 14832345237) (lf 175926021685280) (lf 1071984270166999206) (lf 3539303)) (node (lf 1333091880732508168) (lf 128107668906181) (lf 140203773485231) (lf 14630821978))) (node (node (node (lf 1695919) (lf 102265856147496) (lf 1695919) (lf 1695919)) (lf 837769598330101906) (lf 14430134419) (lf 3416479)) (node (node (lf 1261025489527668744) (lf 136353804124246) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 4094124085) (lf 16980353243) (lf 3522871)) (node (lf 12819095707) (lf 14161633475) (lf 1080992019110232232) (lf 3391859)) (node (lf 129205167055019) (lf 120410416455883) (lf 141303419314353) (lf 11274616839)))) (node (node (node (node (lf 565253) (lf 16643981319) (lf 565253) (lf 565253)) (lf 7449485359) (lf 14832771277) (lf 141303956054201)) (node (node (lf 12013756563) (lf 138550545711156) (lf 12013756563) (lf 12013756563)) (lf 1396149973036711958) (lf 12617996332616565440534) (lf 3227925)) (node (node (lf 50031738707987) (lf 138555109113976) (lf 50031738707987) (lf 50031738707987)) (lf 139100905971869) (lf 17248755921) (lf 3457353)) (node (lf 3557138469) (lf 56630687899719) (lf 139104127639725) (lf 3506557))) (node (node (node (lf 6198790635083801870468) (lf 14362484822) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1450033) (lf 16040730831) (lf 139104060407996)) (node (node (lf 7822122132367603810436) (lf 119859250413626) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614297257) (lf 14564368585) (lf 3326245)) (node (lf 4093911069) (lf 140200551866527) (lf 1892455) (lf 3514795)) (node (lf 100617059377319) (lf 1646665) (lf 13503521126143666798638) (lf 12080685108))) (node (node (node (lf 1679533) (lf 102264782405656) (lf 1679533) (lf 1679533)) (lf 3557187603) (lf 1728595) (lf 17249018097)) (node (node (lf 100615985488019) (lf 14363033686) (lf 100615985488019) (lf 100615985488019)) (lf 11584825526706189451290) (lf 120960977617098) (lf 3244337)) (node (lf 2214846491) (lf 1597507) (lf 136905372803303) (lf 3457387)) (node (lf 8560118005452542083208) (lf 8560262142083443769540) (lf 9372026984762097385646) (lf 16107044869))) (node (node (node (lf 270353) (lf 119858042454056) (lf 270353) (lf 270353)) (lf 1387141674136125460) (lf 121510599237781) (lf 3547567)) (node (node (lf 88520954912905) (lf 131956025983066) (lf 88520954912905) (lf 88520954912905)) (lf 33539064504349) (lf 121510733455517) (lf 3522875)) (node (lf 2214846489) (lf 4899512387) (lf 199018987479114) (lf 3539315)) (node (lf 3288703019) (lf 129206509461699) (lf 9445818464106941382832) (lf 12214255623))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1736711) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992683) (lf 1053962173398212802) (lf 1859763)) (node (node (lf 1450129) (lf 17047027752) (lf 1450129) (lf 1450129)) (lf 103916265447573) (lf 990910679573217428) (lf 3260685)) (node (node (lf 119309428072601) (lf 131956831289446) (lf 119309428072601) (lf 119309428072601)) (lf 8389107765) (lf 14832803997) (lf 3408193)) (node (lf 725166411895472272) (lf 117111747289283) (lf 131407411962059) (lf 3449251))) (node (node (node (lf 1105927) (lf 10201735192) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 8707854109071898132676) (lf 1153058409375531192)) (node (node (lf 29139004465171) (lf 117659958689846) (lf 29139004465171) (lf 29139004465171)) (lf 105015777091735) (lf 118211594469526) (lf 3473689)) (node (lf 120407194820755) (lf 4228341815) (lf 140752254009504) (lf 3342673)) (node (lf 1368103) (lf 118211393167559) (lf 1080994218401956012) (lf 1089543))) (node (node (node (lf 630813) (lf 15704662122) (lf 630813) (lf 630813)) (lf 7583703081) (lf 1712209) (lf 140754603065534)) (node (node (lf 47830836387863) (lf 138550948364346) (lf 47830836387863) (lf 47830836387863)) (lf 136901614182553) (lf 136903762026649) (lf 3375401)) (node (lf 10537361557) (lf 1144019321196298398) (lf 1612349146650951718) (lf 3506533)) (node (lf 1035927981128999046) (lf 1477220814650114056) (lf 132507192090799) (lf 13422362629))) (node (node (node (lf 1433745) (lf 128653061865496) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 6107586579) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 16644735096) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911276699) (lf 1810525) (lf 3473717)) (node (lf 6375596055) (lf 13356277955) (lf 128108608430249) (lf 3375473)) (node (lf 58827831894059) (lf 8560262142083443753096) (lf 1657386792661942320) (lf 16912523388)))) (node (node (node (node (lf 1597575) (lf 14630469639) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 6241787981) (lf 3080313)) (node (node (lf 3422724115) (lf 14228553780) (lf 3422724115) (lf 3422724115)) (lf 846776247694688404) (lf 1761367) (lf 3211535)) (node (node (lf 7969822186296669536392) (lf 131957099724906) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 95509714816837451367415836) (lf 139103053717661) (lf 3547567)) (node (lf 2886000675) (lf 954875284410613892) (lf 1071986469458493610) (lf 3187075))) (node (node (node (lf 581639) (lf 12482723857) (lf 581639) (lf 581639)) (lf 11745452199) (lf 6376005711) (lf 208915598639164)) (node (node (lf 117108257235091) (lf 131953610063926) (lf 117108257235091) (lf 117108257235091)) (lf 828762948696850582) (lf 119311441764505) (lf 3522847)) (node (lf 981871590655615122) (lf 4228309023) (lf 15504007363) (lf 3473751)) (node (lf 56628003282983) (lf 127007486173379) (lf 62129856929895) (lf 1089553))) (node (node (node (lf 1417361) (lf 16644186232) (lf 1417361) (lf 1417361)) (lf 797232803100295312) (lf 12396576851988690042896) (lf 17249067261)) (node (node (lf 47832446984211) (lf 119860189937736) (lf 47832446984211) (lf 47832446984211)) (lf 1116994424628641944) (lf 136903761928345) (lf 3506473)) (node (lf 12684894365) (lf 4094042145) (lf 131407143526567) (lf 3424615)) (node (lf 22542605918217) (lf 128107132035271) (lf 140203907735727) (lf 14362001413))) (node (node (node (lf 1695879) (lf 17046896664) (lf 1695879) (lf 1695879)) (lf 12550856883) (lf 14295916691) (lf 3318163)) (node (node (lf 1261025489527685140) (lf 126458199326806) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 846779546229620890) (lf 1567320846287601692) (lf 3424567)) (node (lf 10805829783) (lf 13624729795) (lf 136904835670185) (lf 3482023)) (node (lf 102816082665643) (lf 58829979607107) (lf 132507192074449) (lf 1105937)))) (node (node (node (node (lf 73733) (lf 15704580202) (lf 73733) (lf 73733)) (lf 8707709976289488486564) (lf 14832738507) (lf 3080313)) (node (node (lf 10403094675) (lf 128654940913716) (lf 10403094675) (lf 10403094675)) (lf 30239992635415) (lf 1540282755446358038) (lf 3326223)) (node (node (lf 32437673631771) (lf 136355548954736) (lf 32437673631771) (lf 32437673631771)) (lf 139100906021037) (lf 14832836817) (lf 3293509)) (node (lf 3557072931) (lf 56629748359235) (lf 132507057873101) (lf 3416479))) (node (node (node (lf 1630343) (lf 1736721) (lf 1630343) (lf 1630343)) (lf 16040452263) (lf 7449862223) (lf 140754468831452)) (node (node (lf 117110136316053) (lf 109963645616186) (lf 117110136316053) (lf 117110136316053)) (lf 101717107974297) (lf 136903762043081) (lf 3178789)) (node (lf 1946378261) (lf 105015911309471) (lf 2916388) (lf 3391835)) (node (lf 88858040197222780681601030) (lf 8486430125394151096454) (lf 62129856897071) (lf 11274616837))) (node (node (node (lf 1679493) (lf 2080913) (lf 1679493) (lf 1679493)) (lf 3691421747) (lf 16174948557) (lf 141304224751857)) (node (node (lf 100615985504407) (lf 136352864600136) (lf 100615985504407) (lf 100615985504407)) (lf 11584834534455804051498) (lf 51133398278219) (lf 3309867)) (node (lf 14832607389) (lf 1441185969645944864) (lf 1044962122311188646) (lf 3359083)) (node (lf 1333091880732491784) (lf 128106595131529) (lf 140203773452495) (lf 15436128358))) (node (node (node (lf 927837191354318982) (lf 109962437656616) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 14698569923) (lf 3449251)) (node (node (lf 101715094462613) (lf 138552827412566) (lf 101715094462613) (lf 101715094462613)) (lf 4094124077) (lf 14832853149) (lf 3359035)) (node (lf 12819095703) (lf 15235375299) (lf 1117020816129196200) (lf 3424627)) (node (lf 102266259734699) (lf 120410282221763) (lf 132506789224625) (lf 11275395112)))) (node (node (node (node (lf 1122437) (lf 16644104312) (lf 1122437) (lf 1122437)) (lf 3154468903) (lf 15906513101) (lf 140754200363224)) (node (node (lf 14161240211) (lf 17047126068) (lf 14161240211) (lf 14161240211)) (lf 1396146124410372118) (lf 118761685926086) (lf 3277077)) (node (node (lf 10404368998033204142098) (lf 17047683192) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 851282596235411612) (lf 17248755873) (lf 3490121)) (node (lf 88253503491431971867082756) (lf 56630687883331) (lf 139104396091597) (lf 3539325))) (node (node (node (lf 7379382255801213173892) (lf 14630920282) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719401) (lf 13893198023) (lf 17181958382)) (node (node (lf 7822230220957683957892) (lf 126456320278586) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614297241) (lf 16711885013) (lf 3162407)) (node (lf 6241394717) (lf 140200551833775) (lf 196819964190790) (lf 3375461)) (node (lf 127005875314855) (lf 44535120453701) (lf 13503521126143398363182) (lf 12214255621))) (node (node (node (lf 918828892453732484) (lf 14228324376) (lf 918828892453732484) (lf 918828892453732484)) (lf 3959873587) (lf 6107619411) (lf 1157564759124410608)) (node (node (lf 118208171532435) (lf 14631469146) (lf 118208171532435) (lf 118208171532435)) (lf 11584834533905444192282) (lf 120960977617050) (lf 3260721)) (node (lf 2214846487) (lf 4765294659) (lf 132506789404873) (lf 3211631)) (node (lf 8560118009301034123400) (lf 7969930299079227113608) (lf 1974385) (lf 16107217008))) (node (node (node (lf 401425) (lf 126455112319016) (lf 401425) (lf 401425)) (lf 1387137825643986964) (lf 119311307415701) (lf 3383707)) (node (node (lf 101715631349909) (lf 136354072559706) (lf 101715631349909) (lf 101715631349909)) (lf 68723570860085) (lf 139103053766861) (lf 3277117)) (node (lf 2214830105) (lf 5167947843) (lf 199018987479082) (lf 3252619)) (node (lf 3020251173) (lf 129207314800843) (lf 9445818463007429755056) (lf 12214919222))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248e1b683690b15 0x183c3b987a10f01 0x19dc3cc49258c06 0x18a494c62b124f) (w 0x1e44347492b8d1e 0x24b600380630cca 0x127a497c1b3036a 0xc1c31643ab8756)) (q (w 0x24ce1ff84dc9263 0x166e2ce859b00bd 0x183249ac78f0e45 0x24e633f89378f02) (w 0x24d4369493b8e52 0x24f60c98536926b 0x1e0449fc7a10dd5 0x250e309829b1283))) (q (q (w 0x19844a2c78f0d01 0x1c4a4c04b128f 0x253633080069297 0x1a0a4a7c5af0a81) (w 0x1a3c341c04b0cce 0x254e18c859a92a3 0x25224aac4ff00bd 0x182a4abc007033a)) (q (w 0x6c414d49598a5a 0x2576064829c92b7 0x11124afc6790e89 0x4ac26f49618726) (w 0x259619e864892c7 0x1bc44b3c76f0ea1 0x25ae14d854112d3 0x25b606880cf125d)))) (q (q (q (w 0x1d044b7c7970f05 0x1734326863e92e3 0x182417184de92e7 0x25d620c863685c7) (w 0x1da4bbc6510c7d 0x1e843ab49798472 0x25e24bdc7930eaf 0x8640f549798886)) (q (w 0x11a425684a092fb 0x25d620b897492ff 0x194c4c0c4cd0c45 0x26163d0874a9307) (w 0x261e12c82ff04f5 0x1b5635687610da9 0x26261e3842d0795 0x15744c5c65d0c3d))) (q (q (w 0x9a415c82ae931b 0x7400b8988931f 0x25be4b786e29313 0xe8424a49918c26) (w 0x14fa4c9c45f0a26 0x26561d08495086e 0x14e24cbc67b0e3d 0x17242ac49998e82)) (q (w 0x954301499b8abe 0x1bde33f86f6933b 0x1a44361c77f0d85 0x43d180630376) (w 0x1dbc3c440018f56 0x14fa3d5c71d0f47 0x1e1c3b5439b8736 0x25c4309499f8f0a))))) (q (q (q (q (w 0x26864c2878092e3 0x257c37349a38a7e 0x269e13f8539134b 0x26624d4c2c30c49) (w 0xad415749998cea 0xbd416b49ab84d2 0x19d43c18610935b 0x1ba633e86e8935f)) (q (w 0x9ea4d8c4f109bd 0x11ac4d849919322 0x26ce49c86ea9363 0x12823d1c7a30d99) (w 0x1d324dac4690952 0x24fc37049b78cea 0x26ee23484a29373 0x266436449bd895a))) (q (q (w 0x187c1e783b69333 0x128425284730876 0x26fe25986530a52 0x19024e0c7970f29) (w 0xe1c24149c38b92 0x271e1ff84e4938b 0x18ba4e4c6790d99 0xae415649cb85f6)) (q (w 0xc5417649cd84d2 0x274613582ec939f 0x183a4e9c56f1351 0x1c244eac6770f0a) (w 0x276633b878493af 0x1c1637587a10e09 0x1aa24edc3890905 0x277e3c589dd8e7a)))) (q (q (q (w 0x1d024f0c5a100bd 0x279638d89e38f2e 0x188a4f3c7970dc5 0x157430f49e98572) (w 0x27b632987e893d7 0x26aa4f7c23500ed 0x175c31f49f1837e 0x27d64f186c893e7)) (q (w 0x1f74123899903ad 0x187c15e85690f6e 0x7400d80170c46 0x9bc19c82ec8fbb) (w 0x27de0df85549333 0x1b924fcc39d0a89 0x167c4f049fb924e 0x7400d853893c3))) (q (q (w 0x27fe4fd862e93fb 0x1b42365c7870d95 0x1d2c2a246d18cfa 0x189249bc9370cfe) (w 0xd9c1db4a018572 0x15340b889be9407 0x187c321863f12f2 0x1fa43d687a5094a)) (q (w 0x12cc4f687cf0182 0x11c425047cf8f9e 0x281e303858c940b 0x75c11f839d0001) (w 0x1edc4c483c703a6 0x188c3ee82bd0f8e 0x1b343df801d0036 0x3d435386790e3a)))))) (q (q (q (q (q (w 0x27f2000c0170032 0xa0437386790e8a 0x1d1600d8019069e 0x1f9429585050f95) (w 0xa041e58307088e 0x19d433d86e30e3e 0x1d140eb86c90d9e 0x1f7415e87c70f6e)) (q (w 0x6c00c80170c46 0x5e44f487bb003a 0x1f2a000c7bf0002 0x31c4f68001097e) (w 0xb62000c7cf0192 0x19cc34b471f85fe 0x1174253467380c6 0x1d1617d862c8d2f))) (q (q (w 0x27f23dbc39d0a7d 0x18443c186750e82 0x1cfa000c0010fc2 0x91c0eb47c7930a) (w 0x1f7616289808f9f 0x1cb24c0c7a10e51 0x1e64498472d8f0e 0x27b62e189769313)) (q (w 0x1882504c1a7055d 0xb143114a0b858a 0x283e1c9855a941b 0x26ea508c76f0e39) (w 0x173c32349bb895e 0x255628089548c8f 0x14a2509c03901e9 0x214044883d0966)))) (q (q (q (w 0x172e2e585fc942b 0x16a250bc421071d 0x2866212805f0a16 0x278250dc1bf03bd) (w 0x287631d86390a1e 0xe3a50fc46b09bd 0x1a510c369082a 0x26bc3ca4947928e)) (q (w 0x1d0a512c62b1447 0x18ba494c5351252 0xe7424a4a27860e 0x2536331894c9453) (w 0x1e0c33a87951261 0x8840f54a2b8c26 0x28b64b885348443 0x212a517c6810095))) (q (q (w 0x16b42d786410c9a 0x96417a827a9463 0x213c15e81c89467 0x1d2c33f87810c26) (w 0x16b40d383930a86 0x17f40ed83e103c2 0x20c03387f10ada 0xf8629e8089010e)) (q (w 0x32433c86f1053d 0x20b4415875104ae 0x69c15e82c30a86 0x76c0f0839d0b5a) (w 0x15ac41e88270bfa 0x21c04184ad098e 0x30425345438112 0x28d6254883c8ea3))))) (q (q (q (q (w 0x28e629f8a37873a 0xb64003808d04f9 0x20c4332825905ea 0x1b0419283390cce) (w 0xad40db86411056 0x1b8c3f687ad0526 0x20f251dc1cb0df2 0xb3414e84af12da)) (q (w 0x1eb403c827704ae 0xa3a51ec82d0fda 0xc54135863b08fa 0xc941a18a3d1056) (w 0x215a23ec06700ca 0x62451d847d1462 0x16e42dd85ad0326 0xbd41aa447d90ae))) (q (q (w 0x28de51b85449463 0x16b42fd85a908fa 0x21c028804f1472 0x1d2c375837d0112) (w 0x213c30987810cfe 0xf8441a88390a86 0x13e423819306f6 0x13c0ec81a7146d)) (q (w 0x184c3c0867f0e96 0x150c42780870106 0xdec1f088351072 0x24e43a5404f8326) (w 0x14d223ec54107c3 0x9f2027c741009e 0xce432145438152 0x28de32a88569273)))) (q (q (q (w 0x95c14e404f809e 0x28ee19780d11473 0x1c6403181b70746 0x1fb403c868f0d82) (w 0x1c4c1c143a38436 0xefc21683a30cce 0x178c2f2835f081a 0x1d2c3b585410a7e)) (q (w 0x1e1433f86770dd6 0x72c3d6860d0f02 0x1c4e25f88388747 0x1aec33787170705) (w 0xefc10083a3033e 0x17940c4835f081a 0x1dac2a0853f0bc6 0x1e1433f86770e96))) (q (q (w 0x1c4c427860d0f02 0x72c3a087ad0a6a 0x211c027884b0b5e 0x5fc34d80aa809f) (w 0x3c41d1c0f30cc6 0x126400383c10cc2 0x18040c6826304ae 0x20f41be80c9053e)) (q (w 0x13042548835104e 0x20e43f687ad097a 0x15f411085808d37 0x1984369800706c2) (w 0x98c0cf86b70cc6 0x1262110c18d04be 0x1aa434d47198192 0x19fc33d86eb0e52))))))) (q (q (q (q (q (q (w 0x20b430b87810f16 0x15840ed81a7037e 0x13c42180870106 0x69c34d4a3d8326) (w 0x64c043808303b6 0x6e433786c48d37 0xa7400382230cda 0x1fb43d6860108c6)) (q (w 0x12c4a286be8cdf 0x80410e813b0372 0x17a42f180f101e6 0x19bc24c83bf0782) (w 0x1fb43d680790312 0x8042f4466f8192 0x95c24c8221077e 0x324337829f0c02))) (q (q (w 0x13042548827107a 0x20d41c0837d1072 0x1fb43d6869b0ace 0x1bac42181cb0eb2) (w 0x1dac3c0867f0e52 0x19ec35487850cee 0xd4a110c60d0f16 0x1a6e101866f8402)) (q (w 0x19924a2c95100c5 0x1c36087918f22 0x95419282b292a3 0x2a4182827d06aa) (w 0x198c340804b02fe 0x30406180070cc2 0x28fe3f687ad00f2 0x29060bf80a901dd)))) (q (q (q (w 0x29424c83c101e1 0x198c330800708c6 0x28fc520804b0d02 0x1c2435484a9107a) (w 0x19fc33b867b0e52 0x1e2c0cb819d1072 0xe041be87810f0a 0x20d430b882b104e)) (q (w 0x7642b382b50576 0x88441681bf03b6 0x20c03c8a3d1096 0x211c3f687ad010e) (w 0x13c42186e30326 0x1b8e3a085348443 0x12b441c42218442 0x29041c08a2e8e53))) (q (q (w 0x198435188350cc6 0x20e4003867f0986 0xa7c1b184630dd6 0x1ca441e80c90c06) (w 0x65c0ce82570dc6 0xb1c416882b104e 0x7840d381bf0586 0x884427856503b6)) (q (w 0x20c03c804f1086 0x64c3f687ad010e 0x97c301404f8eea 0x214a110c3151062) (w 0x250414e43638c5a 0x6c42a246a38c26 0x211e1bd848a8dc7 0x20b251aca351071))))) (q (q (q (q (w 0x40c15b828f0442 0x88613386028207 0xa3c51ec2f30c59 0x290632d8636947f) (w 0x3d4003817f1291 0x12f441a803906fa 0x6643f687ad00f2 0x18242454949832a)) (q (w 0x118c1104a43851a 0x2dc4a488268443 0xdec2088a430146 0x139c0cd882b0326) (w 0x9b413480e89487 0x1fc405b828d0212 0x426042808300ca 0x1aa41108a430a69))) (q (q (w 0x20c4309878b0cf6 0x1dd43a08363062a 0x20e4389884f0f2a 0x20a40cd882b146a) (w 0xa72521c2f3009e 0x291e0648a45864e 0x292612a8269105a 0xf1c1e4840d1291)) (q (w 0x8fc03149498072 0x199c0d3868f03aa 0xe640038665055e 0x3244168949072a) (w 0x3d407880e702be 0x292414680a30166 0x88425e88350072 0x1943f883151062)))) (q (q (q (w 0x6543f687ad00f2 0x1b343c0867f0dd6 0x1aa43c486790e3a 0x209c309878b0cf6) (w 0x66c415848f0212 0x18c442946658326 0x1dd41798a430cca 0x213c02788290f2a)) (q (w 0x199641c8a350e26 0x32414f81cf01e1 0x95413480a3105a 0x1aa433282890522) (w 0x1e2c33f867b0dd6 0x42441386130f02 0x20a40cd882b0326 0x213c51a848f009e))) (q (q (w 0x20d2084c8390e26 0x199e01c8665897a 0x1044025468f81e2 0x1b3618585350c56) (w 0x13c41486671071 0xdf44a386cc8ccf 0xf1a366c5350c5a 0x14d24a3c37d072a)) (q (w 0x1a0402589498702 0x251c00386610cc6 0x5fc25e88350cc7 0x1a3c061866701ea) (w 0x1fb43d680790146 0x20e40ca81990e82 0x1aa43c486790e3a 0x20a4309878b0cf6)))))) (q (q (q (q (q (w 0x1c4c4278a35009e 0x73c1d186608ccf 0x32414f80070d1e 0x2674416846108c6) (w 0x199c147825504d2 0x1dd40c987ed0f5a 0x20e40cd882b032a 0x1aa43c0867f0dd6)) (q (w 0x20a4309878b0cf6 0x1c4c4278a35009e 0x13ec42383c68747 0xa6c4298493039e) (w 0xc9c366883f053a 0x2674418846308be 0x20d412a860904d6 0xadc262828f105a))) (q (q (w 0x1e41d18827016e 0x1d040c987ed0f5a 0x6540cc87950eea 0x1bac41c819b1056) (w 0x19e438e87810cfe 0x20a408486130f12 0x1c4c4278a35009e 0xa6c0e68352839f)) (q (w 0xc543008831064e 0xa0c17981930206 0x20ac1b182b7105a 0x1e0433f86eb0336) (w 0x184c3c286770e12 0x1504421410385e6 0x193432085ad0b92 0x91c0e688571096)))) (q (q (q (w 0xa0e1aa835b064a 0x12f441a80390cc5 0x1fb43d6807902fe 0xc5441882210506) (w 0x6643a0862d10a6 0x1e0433f874b032a 0x1c743c286770e12 0xbcc30987890cf2)) (q (w 0x40c413819b1056 0x28d441c8109039e 0x13c4148713109e 0x1502027c7750f2a) (w 0x26bc02740798b5a 0x40e4938742809f 0x18b2084c25f0539 0x73e29a81038206))) (q (q (w 0x13c110c713109d 0xa0e19c8856809f 0xd8e33b87430a6d 0x1c321d1c73f0a6d) (w 0x14cc30546618cfa 0x199e4b885368cc7 0x18ea33bc64d0c6d 0xb0c310467989ea)) (q (w 0x19f62d6863e8cf7 0x14fa340c4790259 0x91c2f2468f8b5a 0x1b3606484968d53) (w 0x752375c9810f01 0x1e5c3ba470d848e 0x4429947138e56 0x19fc3b986028e3b))))) (q (q (q (q (w 0xb623a0c2570cff 0x6cc2a0477385ea 0x1eb6296858a8f0b 0x1bba3a7c7870e9d) (w 0x26dc3ba46ef8f0e 0x20a60d885408fdb 0x14da423c4bb1419 0x1c74305484b8336)) (q (w 0x25c61bd8488924f 0xb2e16580b7059d 0x19024cec0b3051d 0x26de19289af8b5a) (w 0x26be19289af0bc9 0x1a3a4b8c0a312e1 0x95c13d468f8726 0x290e2d7853e946b))) (q (q (w 0x75a524c19b04f5 0x2dc0894a4b8da2 0x1d9e3d08766949b 0x66c3cf86e904f5) (w 0x26143c94a4f8c5e 0x19d43ca862a94a3 0x294e25f861e8ceb 0x289a52ac45f0d99)) (q (w 0x25ec2bf4a579446 0x296e23483aa94b3 0x1e54273862b10a5 0x20e252ec7830f2e) (w 0x184452e8a5f8a0a 0x268e4d1860c94bb 0x18a530c39d0931 0x25b414d46918d22)))) (q (q (q (w 0x13c29b496d853a 0x1edc4214a638ba2 0x29741104a6394c6 0x2996234849e8443) (w 0x14a2533c64f0a51 0x1dbc3b64a698cb2 0x29ae2738a248edb 0x194c42b4a6d90a6)) (q (w 0x29b4538c84f14df 0x22411080850a52 0x29ce13a860a94db 0x18fa53ac9670e5d) (w 0x29e63268a778b92 0x215a536c50514d9 0x884536851114ce 0x224042804d00a2))) (q (q (w 0x8862e8863e809b 0xa72288c70f0de9 0x296a37ac7990dde 0x29bc50a4a5b8956) (w 0x289a50aca5d109e 0x139237ac2570dea 0x1c1414e4a5d8b12 0x1e1c3524a6d86aa)) (q (w 0x1d0e3c387428d4b 0x1da253dc26f0c15 0x88233ac5e30cea 0x91c2f44a7d8ca6) (w 0x134278883894ff 0x2a0619c82b2809b 0x2a0e01080250915 0x1c4e30187130929)))))))) (q (q (q (q (q (q (q (w 0x2a16010815313c1 0x1f1e29f87c70a69 0x9ea543c3690809 0x1e3c3464a89934a) (w 0x180c3f6853e8d1b 0x27d40e947ed873a 0x13841ba84049517 0x44539437589be)) (q (w 0x2a3e0bb84a6951b 0x2a260cd8a891095 0x19442f587290c3d 0x123c50a86770c7e) (w 0x95c45047298ca2 0x26f44044a9184b2 0x26fa4dec033006e 0x1dc321817102ee))) (q (q (w 0x17342e785c9137a 0x1ca6328872912ee 0x26f601080250911 0x92e12585cf0bf9) (w 0x26fe2e7833b0c81 0xf1a4f7c03513dd 0x1dd430149e593ca 0x2a4e2b5867a8eeb)) (q (w 0x2a5612f83270535 0x187a54bc2fb1181 0x17418f4a998ca2 0x10b424a4a9b80b6) (w 0x1424285805e953b 0x143c286805e953f 0xd1c03883449543 0x5244ba805e868b)))) (q (q (q (w 0x18ec50f84dd042a 0x169a1a3c46b09f6 0xaaa551c05b00b2 0x27c4934aa5837e) (w 0x168c02e85a4924f 0x18b44e087688b47 0x237a553c5e50b4b 0x1d9c3a54aa988be)) (q (w 0x1d9e0f1857e8e97 0xbaa555c3a5093d 0x16b43244aad84d6 0x2ac62e88648955f) (w 0x1e563cb87950c59 0xbaa559c0c910bd 0x133c3134ab583f2 0x1dfc38a46278ade))) (q (q (w 0x281e50382ea8e2b 0x1c5a55bc4e709b9 0x1e4400347178e76 0x1d463a8829e8f23) (w 0x1e0a2d2c5a50bc5 0x1daa55cc60f0f2a 0x117c24a4abb93aa 0x12c39d8688957b)) (q (w 0x2a4186827c8d13 0x89c112829a957f 0x2b0e10481f89583 0x17a346c68d00c5) (w 0x23722ccc5970b32 0x1e5c3ac4ac588be 0x1b963c386e48eb3 0x127a3aec76f0eb9))))) (q (q (q (q (w 0x174191476f88e2 0x9840cf8536958f 0x28860128a209593 0x68a543c415150d) (w 0x8c0d241a38046 0xe460128390834b 0xe3a1c5c0250715 0xd40e2438f804a)) (q (w 0x72601a81c8838b 0x9420e3c035038d 0xcc0744251810e 0x70e01a81c281d3) (w 0x392073c03301cd 0xdc4bc40e58066 0x7f60fe897c92f3 0xf201fc031007d))) (q (q (w 0x2140c3403d8062 0x94e0438252830f 0x2fa043c087049d 0x8405e40bf8042) (w 0x2ee01080ba817b 0x102127c08908b5 0x941c640418062 0xede01b83b6871b)) (q (w 0xed21dcc0370771 0xdc1dd43b5806e 0x116e0128a168777 0x11424bec0371405) (w 0x20422744518102 0xe0e00e8382889f 0x6da0ddc02d0375 0xb40dc41b7805a)))) (q (q (q (w 0x67e00d819e8373 0x602055c0190155 0x1fc124418180fa 0x34e01580d28493) (w 0x189a4e7c26b139d 0x16bc3db4627858e 0x27604e89269407 0x1a493c02d125d)) (q (w 0x19ac00346698cd2 0x19b633680068cd7 0x12a003c671000d 0x1a1402546718d0e) (w 0x12e345804a8d0b 0x18a343c69300c5 0x1a6404940638d2a 0x5ae357816a8127))) (q (q (w 0xd92114c6d90451 0x1de430143658e22 0x1a4e3bb86028d17 0x180a34ac77b0c05) (w 0x1cf439846038efa 0x1aae38786aa8d33 0x5aa357c70f0df9 0x1e8439a416b8e1e)) (q (w 0x1be63cb86f88db3 0x24a37ec7970e6d 0x1e5c3ba40938f2e 0xd963c383648e1f) (w 0x1afa349c7870d25 0x1e3c36946bf8f1e 0x1a763bf869c8da7 0x19a235cc77f0d71)))))) (q (q (q (q (q (w 0x1d8436f46698efe 0x19ae3b0866a8dbf 0x1a1a338c7610ce1 0x1cec33646878ec2) (w 0x18e39d80628cdb 0x1a35ec7030d79 0x1c0c02540078e06 0xce01980128097)) (q (w 0x4a037c06f0025 0x9c00947038f4a 0xc60188012804f 0x4a01ac0350025) (w 0x1ac0094037806e 0x1b6036801280d7 0x4a388c7ef0025 0x204400947318fe2))) (q (q (w 0x1cde40180128e6b 0x4a39dc7f70025 0x1fcc009473d902a 0x1dd63fd80128ec3) (w 0x4a3bbc8050025 0x20940094779902e 0x1df640f80128ef7 0x4a3bfc8210025)) (q (w 0x202400947878ffe 0x1e5e40680128f1f 0x1da009c81b0025 0x3c03b400d801a) (w 0x1de3d48076801f 0xf201fc01f007d 0x7c020403d803e 0x1c0e00a87028083)))) (q (q (q (w 0xc2013c7a7004d 0x1ebc3884031803e 0x1cc63d887308e23 0x1cd203bc7b100ed) (w 0x1f1439b47358faa 0x1cee3dc873a8e6f 0x1d8239ec7d70e79 0x1ef43ba47618f6a)) (q (w 0x1dde3e487768eeb 0x1dea3bcc7db0ef1 0x1f8c3be477b8fd6 0x1dfe3f3877e8efb) (w 0x1e3a3c3c7c10f0d 0x1f443cb478f8f9a 0x4e3ef80128f2f 0x14da3d0c2571591))) (q (q (w 0x1c141a947a58332 0x97c19381b10536 0x162c10485928e0b 0x1f5620083788f53) (w 0x29223edc32706a5 0x158c31247e784b2 0x68a3f8c4c30fdf 0xa3414587f38422)) (q (w 0x261a3fdc0b30fef 0x1ea42d547ff8336 0x124c14f48038b16 0x156a249c70f0a8a) (w 0x4b2402c037006a 0x27ec316480980b6 0x204617f87ff101b 0x15542ad83d10af1))))) (q (q (q (q (w 0x1fee13687fa902b 0x205e1b483871005 0x206e136846f0c15 0x207e24481550905) (w 0x208643180c91151 0x154a020c0830081 0x14c430540838a5e 0x84146482588da)) (q (w 0x1b8c45a492f8046 0x15f24fdc887121a 0xcc2514a178b5e 0x1ea40fb4ac9806e) (w 0xe40eb4acb8b26 0x2b3e064849a959b 0xb62568cab90ef9 0xbec1a94ad3864e))) (q (q (w 0x7c42c74ad5864e 0x2b5e12f829a83e3 0x125a3f3c2f50fcd 0x1ba43f34ad988be) (w 0x2b7612c8adb8c06 0x1c1256fc1a703a9 0x3439a4705848e 0x188a41fc83f001e)) (q (w 0x187a570c2bf099e 0x2b962618ae38ac6 0x252a573c3271169 0xafc3114ae9823a) (w 0xd4a576c4c715d7 0x91c2f34aef848e 0x119408d892c95e3 0x6240dd4af388ce)))) (q (q (q (w 0xab20ddc1d703aa 0x6ac49641d781b6 0x119438741ab835e 0x2bde06d84a095eb) (w 0x9fa57cc469095e 0x278c4f3853912e2 0x25c62d786a884ff 0x187a57dc19b04fd)) (q (w 0x119c3344afd895a 0x2c064dc87e695ff 0xd1a581ca110d4d 0x13ec31b846b1506) (w 0x2c162cd8638868f 0x7521e5c0390795 0x3401a4b078072 0x1b540f64b09801e))) (q (q (w 0xe4c29f46d5823e 0xe8e33f83a29617 0x3c221ac4350929 0x600c80170002) (w 0x5e27686710e71 0x20ac006800f0ee9 0x20ae0d8894289db 0x150a180c3010c59)) (q (w 0x2b5a2a1c25905fa 0x250e0d8860f1282 0x2c360a380970175 0x283a0e9c19b03a5) (w 0xfcc26d4a0f834e 0x136e22685e287e7 0xe2a351c0c10d45 0x1fba587c367079a))))))) (q (q (q (q (q (q (w 0xbfc31647ef899e 0x2c4e23084949623 0x121a58ac45d0911 0x12ac2414b17895e) (w 0x28c2454b1988d2 0x2c761ca8b129637 0x1a0a58fc39d0789 0x10541c54b218f4a)) (q (w 0x99c16c4b2386d2 0x87411281d4964b 0xeae25883aa843b 0x2c9e227804b0e4d) (w 0x2ca6017802b0931 0x1414595c469090d 0x1f34282848c965b 0x1a2a597c021004a))) (q (q (w 0x111c2944b3192be 0x2cd6281838a9667 0x2cde1b7843f0769 0x121a1e5cb030795) (w 0xe2a581c46b09e2 0x85418f4b3986ce 0x196428285249677 0x2cfe1208352967b)) (q (w 0x13625a0c6af0f3d 0x5a5a1c7930db2 0x25bc13e41398272 0x24025a2c61112df) (w 0x18ea5a3c50509e2 0x25405d4b498cb6 0x2d361bd84829697 0x2d3e01080250919)))) (q (q (q (w 0x2b2a5a8c00f0065 0x97413e4acb8c0e 0xaf40ee4b53814a 0xe5424c4b55837e) (w 0x88c14f4b5788c2 0x5a44954b59853a 0x5cc07244338866 0x2d762eb864896b7)) (q (w 0x120a5afc74b0bc9 0x2d8e2348b618952 0x1c3a5b2c40d089d 0x65c4ab4b6784b6) (w 0x2da612d869292af 0xe0a5b5cb310a69 0xce4175440b8816 0x2cf60a78b3c96db))) (q (q (w 0x17c5b7c41f0a41 0x18dc31d8215167a 0x103c5934b3d8a0a 0x18b4315830b0612) (w 0xc2c0bf835a96e3 0x113c590872496e7 0x2cc6598884a9643 0x2dd635489e30ed1)) (q (w 0x18145bbcb4d0a69 0x2dee0cd836296f3 0x274417782311585 0x87c0c781ea9587) (w 0x2df60b68522843f 0x1c1255dcabb0bc5 0xc1c544470585f6 0x81c1784b7f84ae))))) (q (q (q (q (w 0x8241774b8185da 0x2e1638786ec9707 0x1a4a5c3c4e70c65 0x1d0c29a4b8988be) (w 0x11642954b8b8f32 0x2e3e22c83e4971b 0x2a8402f84230c6d 0x2e4e5c2829c9723)) (q (w 0xc645c84b95864e 0xc7402f4b91862e 0xe844964b978636 0x10ec1dd4b99873e) (w 0xd341504b9b86e2 0x1aac28881d501e6 0x1c6439787331392 0x6c4064839d0072))) (q (q (w 0x126453a85448d57 0x16c02c85a8973b 0x2e7e05b828a8b53 0x67429b4ba1858a) (w 0x2cae2548b2a9747 0x2e960c381710c85 0x1f325c9c0c91725 0x5d41a14ba7897e)) (q (w 0x2eae33f87929753 0x1cea5d6c56f0c49 0x190c3f54baf8336 0x12fc4de4bb1864a) (w 0x1f6a5dac6091767 0x194c3f547db848e 0x2ed65da87cc976f 0x148a406c80d04f9)))) (q (q (q (w 0x1cea5dcc5270c32 0x91c0e84bbb96f6 0x2efe1638622977b 0x2b543cac7950e0d) (w 0x29b25e0c2fb048e 0x44c08781790182 0x190a536c021003e 0xcf43214bc3864a)) (q (w 0x2f1e0cd8666978b 0x24925e4c60d0ef9 0xc0c13d4bcb88be 0x28943bf4bcd833a) (w 0x8424584e70a0a 0x2ed43be8609004a 0x2ae25dac00b0012 0x2b042f24bcf85fe))) (q (q (w 0x193c3214ac18482 0x12825e9c32517a3 0x2ed43e64bd58972 0x2f5e327863e976b) (w 0x4f61ac813d06a5 0x25aa5ecc64f0fd5 0x6c423e496b8362 0x2f761ce871897b7)) (q (w 0x2f7e25384ab076d 0xa7a5f0c93f053d 0xd841f84be38a22 0x1e3c25f8b2e87e3) (w 0x26f25f2c00b0012 0x130459749bd88d2 0x2cbe004800b0f1e 0x122a37fc6710dfd)))))) (q (q (q (q (q (w 0x8427d8be788d6 0x103c1e24be9804a 0x70c2ad43c58702 0x2fb64de87cc97d7) (w 0x12343e64bef8966 0x190a5f8c0250042 0xc943f58bf38ca6 0x2fc427386f517eb)) (q (w 0x1f045f787d10192 0x2e9c004800b0efe 0x12b44de4bef97ca 0x2fe621e807697ef) (w 0x190c293833b067a 0x18ec31f831f174a 0x15402985050c9e 0x2ff6327864097f7))) (q (q (w 0x9dc5fd8a570efd 0x2c5f7877d01d6 0x2ffe3e687eb0012 0x1b340c487910865) (w 0x2d6414f849916ae 0x26045a9827b053a 0x1e0c3c089e7127e 0x1f4430887c90192)) (q (w 0x2a0c59584bd08ba 0x54004878f169e 0x1ebc3d380210016 0x2f6431d4a8384ae) (w 0x2ffc2738a8305e6 0x2c3e08bef0efa 0x11a42424a838012 0x2f6601280210952)))) (q (q (q (w 0x24ac34283990789 0x6745ab87910cd2 0x5424284bd0f92 0x1ebc3d380250042) (w 0xf162738bd90fa2 0x10cc3e48b570f21 0x2d3c24c86cd097a 0xcbc0c483c508ba)) (q (w 0x2afc14e8b59053e 0x24fc4c08b5304f6 0x1e243c089e71422 0x1e9c00a86110f06) (w 0x1f4406483070f5e 0x2a0c3bf878f17b2 0x2c12b8bef0efa 0x1f045ff84e70012))) (q (q (w 0x10ce2b28624878b 0x44c541c16f01d1 0x8400f8009021e 0x9ec1638bae957f) (w 0x2452b87e313fe 0xc1c3e082570016 0x123c55f8b4f09ce 0x2cbc3bf83c50f6a)) (q (w 0x1ed400580090982 0x174c0fc49ff878a 0x28c252bc23300ee 0x195431f4a31864e) (w 0x27fe4ff87cc957f 0x29a25d7c1f905dd 0x2b8c03b824f0306 0x25ac3eb89eb0bae))))) (q (q (q (q (w 0x18fc32185ad0472 0x15e266865300ae 0x25ae0fa833b05e1 0x260c16380570e75) (w 0x43a02bc00b0012 0x95c010801f0d46 0x2c4ff8797096a 0x1f041e287b50012)) (q (w 0x12940c189788d47 0x1ec4010801f0216 0x2fe429447b1896a 0x1a8c3d880f901b2) (w 0x2f0c11c80570efa 0x95c327863f0c86 0x27fc3cb84b50f82 0xf143da80090016))) (q (q (w 0x26d43e640578fd6 0x1ec63298bc88d47 0x1444273878d0a4a 0x30407c829d0dea) (w 0x12d453687eb0d46 0xf143da89ff0f2e 0x2c02b877f060e 0x1a8e3e082570012)) (q (w 0x7c0c180d90215 0x1922534c4b50042 0xc9c39b82eb14ae 0x1540058009064a) (w 0x29a435187c1176a 0x27fc3cb83c50f6a 0xc8c3f580090016 0x154029827700ae)))) (q (q (q (w 0xc8e513877e80af 0xf16181866f04f5 0x1f7a337c33b05d5 0x6c412387d7131a) (w 0xb0c179873b06a6 0x24011828d051e 0x1f045da80210016 0x1c3a351c0570f7a)) (q (w 0x2fb43cb49ff88ba 0x42c52bc7610192 0xa3c179835502f2 0x7c00580090046) (w 0x15c3de8bb50042 0x29a63e0829d0182 0x8c14682c514ad 0x2ed4010800b0012))) (q (q (w 0x1f0414e80570f7a 0x29a438489d91792 0x1dda52bc00b0012 0x1f441ce861f0ad2) (w 0x244f5873d17ee 0x1cf42a2878f0016 0x1f7c351865d13d6 0xbcc39d8353048e)) (q (w 0x1f8c146828f0586 0x259c384878d0c1e 0x295c37886ef0a22 0x8400580090046) (w 0x295e02b87bd176a 0x295a534c6531785 0x8c51f4a6d9762 0x15c3de8bb50042))))))))) (q (q (q (q (q (q (q (q (w 0x28fe30787831382 0x2c0048bf50efa 0xd2c55785e49763 0x1dfa5e4c7eb064a) (w 0x2c536864f1762 0x295e52b87eb0012 0xa82536c2f3051d 0xb1435187610192)) (q (w 0x198430787e317ea 0x1e643cf86ef13b2 0xa3c3e882f30c5e 0x8c3c789bd051a) (w 0x2ed4010800b0012 0x1a8e02b87bd0f82 0x8c5d8c315051d 0x2fc25f6cbb50042))) (q (q (w 0x2fb43bf86a309ce 0x1ef43e0825f0e6e 0x295c004800b00ae 0x27ae32889ea8d47) (w 0xd4a52bcba70d45 0x2ae43bf47958f2a 0xc9c5d3c73717da 0x1df43e080570f7a)) (q (w 0x2fbe005800914ae 0x2f0a5f8c6550c89 0x4a5fac7eb0caa 0x1db45f78bf51792) (w 0x295c3be86150f12 0x1f325e4c00b0012 0x1d8406487970952 0xd4c12387b90582)))) (q (q (q (w 0x1e3449f8661053a 0x185c179825f0f02 0x2fb4146828f0f8a 0x1ef45da80210046) (w 0x2f243e086a300ae 0x2c0048a570efa 0x1ee451f877e8f73 0x2c0048a570efa)) (q (w 0x840118a6c8f73 0x15c51fc7bd176a 0x5fc26087b497df 0x13041674bf58d46) (w 0x1a8c10d82490396 0x1ef414687b914ae 0x2ed4010802300ae 0x545fa86830db6))) (q (q (w 0x2b5c5d346a38f5e 0x24fc5e480570f7a 0x295c3be86110f02 0x15e3e0800b0012) (w 0x15c1aa86a30f99 0x1e343308bef06a6 0x2452b877d0c22 0x14da351cbc90016)) (q (w 0xd4c3c189e30402 0x2f24308878d0cc2 0x2452b877d17de 0x252435146db8016) (w 0x18443c189e30db6 0x2c0048a570efa 0x8c2b681da8d47 0x73429b46db803e))))) (q (q (q (q (w 0x15c0d386db0e76 0x1e0c4f187b90fbe 0x19845f78353047a 0x295c3be86110f1a) (w 0x2435187771792 0xcac16c40578016 0x86c1a946a384ce 0x6440c4827a8db7)) (q (w 0x88e11186da8f73 0x179236dc6c1036d 0x25cc03b47c18b5e 0xce419f83410642) (w 0x14e02b805500a6 0x71202ac9c10e0d 0x61c2944077846a 0x295e19c86488fbf))) (q (q (w 0x17b632485ed0c85 0x19225d3c22b04a1 0x15945aa4bc98ba6 0x15c00f802316ab) (w 0x2fd632e862097df 0x1ee2497cbb5125d 0x2cbc1914bf7860e 0x2cbe2608b4f09ce)) (q (w 0x1dd430687831382 0x2fe6004800b125e 0x1faa5ffc64d0c85 0x24bc5fc8c0197f6) (w 0x2fe600580090efa 0x1df44978a2b0ee9 0x2fe43bf800b0012 0x188a497c00b0012)))) (q (q (q (w 0x188a5fcc4bf0ca6 0x24be4978bb7097e 0x1f325dbcbef1775 0xdf429c492f925e) (w 0xc3405482809777 0x2fbe07182b28503 0xbd4544c2591511 0x26f625489bc9807)) (q (w 0xf7c1f184590ae5 0x28fe17a8a3e980b 0x30124dec9bd0f99 0x74200fc025003e) (w 0x1dd2602c2430332 0xafc15b877d178e 0x2439d892f00ae 0xcac0b54c078016))) (q (q (w 0x18bc3bf416b8236 0x122c17984e70a0a 0x940108023051e 0x960058009176a) (w 0x943ba8b2f05a1 0x1df430687831382 0x2c004878f1766 0x12f43e64025925e)) (q (w 0xe4c1ce8777003e 0x26f43e8853d003f 0xaca597c00b0012 0x24dc24c81a70182) (w 0x15c1aa8325165e 0x260422e89bd0fa2 0x18343c686610f02 0xbcc00580090efa)))))) (q (q (q (q (q (w 0x24bc07582d1051e 0x945da80210046 0x1a0c1bf8538965f 0xc941a98243039a) (w 0x30c49582b30356 0x12640d381af0182 0x1ebc3d38015126e 0x1e0c4f18057176a)) (q (w 0x26044ca878d0cc2 0x18343c489670f02 0x2439d89bd0fa2 0x7c012845d0016) (w 0xbcc597817d02fe 0x8c07582d1051e 0x14f44978bb50042 0x243be89bd0fa2))) (q (q (w 0x2460387610016 0x2dec3cc401f8016 0x139c168ca27004b 0x12fc5f28b4f0efe) (w 0x7c15c87750f1e 0x15c00580090e76 0x1414191401f925e 0xc8e005800909ce)) (q (w 0x1b0c3bf8bf7036d 0x14543f5869117f6 0x1e9c22f89931452 0x1dd402b82930f5e) (w 0x18a4dec0090016 0x2d5c4ca8a2902ce 0x1b04362879108c2 0xc1c5a987b9036e)))) (q (q (q (w 0x26f439a8be90efe 0xe7449b853f044a 0x2d3c3e884bd0f92 0x1e9c00a832317b2) (w 0x1d840e582930f5e 0x270415a87750576 0x1e244b3878313ce 0x1df430687811302)) (q (w 0x15c497801f057a 0x129a00ac00b0012 0x543e6401f876e 0x59e4f18534802b) (w 0x1964191c4c90c3d 0x185c5db87e28f4f 0x1f5c005800913b2 0x39a3d7c989002a))) (q (q (w 0x9dc60047b982e6 0x1e3c07587af0efe 0x2b423d7c0090016 0x15c3d787bd0572) (w 0x2c004877f125e 0x2ed4010802314da 0x19023e4c7af0f7a 0x1f5c2e480530c9a)) (q (w 0x84011828f002a 0x1f243d787bd176a 0x1aa44db8352802b 0x543278013048e) (w 0x1e3433087890eda 0x1df415a873b0c2e 0x28fc00580090572 0x1ef43e48bed0f8a))))) (q (q (q (q (w 0x1fac49780570f5e 0xafc5e3877c802b 0xadc3ba82bb0e76 0x15c49780150f6a) (w 0xab2004c0090016 0x1324571400b81c6 0x862b48322802b 0x1cda011c0c901dd)) (q (w 0x95c12c87871502 0x2401a803304aa 0x6640ca894a80a7 0x1ebe327863680af) (w 0xa2c14782c30345 0x1ef6327863a8f6b 0x24398859b063a 0x24398859d153e))) (q (q (w 0x14b42e8855a8f8b 0x1f163e2877a8f93 0x4ba3e6c2571321 0x141452047d18296) (w 0x1f8e0a4812c8faf 0x9423f5c7af0ef5 0x14143f5492f841a 0x131414280ba8fd7)) (q (w 0x2a8c1c484830916 0xa1610a86090b4e 0x28b24c4c37b0a69 0x2656241899186f6) (w 0x122a4dec2551249 0x166c0a38a3f9322 0x137c26e8419080a 0x1cc44de845f0e6a)))) (q (q (q (w 0x1e5c28287eb00de 0xcc3048037094e 0x19643be87358012 0x141424381530c76) (w 0x28b43be49bd8c12 0xa1431d86591483 0xe2c4de89e10b36 0x1cc4241837b0846)) (q (w 0x2428287eb0c12 0x1fae211838a850b 0x1df21f0c3e11405 0xa161428735097e) (w 0x1cd604480850a4d 0x166a4a9c00912a5 0x2402f459b8012 0x2556004895480bf))) (q (q (w 0x28624dec00913c1 0x2450e49e18012 0x166600485989433 0x2a8250ec009153d) (w 0x244024a6d8012 0xde0048036900b 0xd254fc0091591 0x2403740358012)) (q (w 0xce004803280df 0x1b2035c00900d5 0x24584406d8012 0x2b260048b3c9543) (w 0x2d42568c0091609 0x245cb4b058012 0x260048b909613 0x2512589c35f1625))))))) (q (q (q (q (q (q (w 0x16bc44b4b2f848a 0xf9c5cd83e2967b 0xabc0bb80e6969f 0xa6a5a8c6090556) (w 0x95c3894b7b84ae 0x3c00687608e27 0x2e40974b91904e 0x15842d54b978166)) (q (w 0xdbc2a9855b0386 0x9a41358acb0832 0x1586136852d100a 0x20b4006800f0f0d) (w 0x2e6e2548a649597 0x2ece22c84bd0a41 0x2ed62cd831d0c75 0x18ec31b83191379))) (q (q (w 0x26f418b8638976f 0x2f665db850b143a 0x17a57fc46515fd 0x120a5f2c42502ae) (w 0xf25f4c469095a 0x26a25f6c2c3058a 0x9cc3c34bf78aca 0x3006339876497f7)) (q (w 0x17a603c21500bd 0x301a604c3110626 0x301e146828902a6 0xab2605c0110179) (w 0x2ab203bc2af00ee 0xaf43104aad862a 0xbec4504c0d8ad6 0x304605b8486981f)))) (q (q (q (w 0x148a609c26b0c15 0x30560448085009a 0xe2a60bc36d0fd5 0xdb41c74c1986da) (w 0x13453787349837 0x29be3a7853e8e6b 0x213c027c04f0ccd 0x2cc41c4c1d8e6a)) (q (w 0x122c25e8c18983f 0x18140288c1f1072 0x14660e85310e62 0x213a60fc9e31311) (w 0x1992610c7351322 0xa0c1594665873a 0x20b43328545034e 0x181c22f870f04ae))) (q (q (w 0x14b43028bde8507 0x13a431546658a62 0x964141883097bf 0x199441e845f0e1e) (w 0x25c04a8a1f107e 0x14c439886050916 0x18343c1878912ce 0x1cd4427852d1086)) (q (w 0x1442768c1d1842 0x20e4034806700ca 0x14604280890a46 0x142141c12b05dd) (w 0x14639a884f14d6 0x215a332c17d06a9 0x22404285270c9e 0x144429884394be))))) (q (q (q (q (w 0xeee1b983ba80a3 0xd4a1b9c373076d 0x100426e49af935e 0x10bc21b85e294bf) (w 0x30761848352885f 0x20b23e7c0390f9d 0x20b6192833912ba 0x258a610c2fb1571)) (q (w 0x10dc21a496388f2 0x308e1848ab8886b 0x148a012c0251261 0x28560448085142a) (w 0x1792612c2450bc9 0x9045974c278482 0x30a615f8624965f 0x149a0b2c165092d))) (q (q (w 0x30ae0448085009a 0xc1c40b8b1b04f9 0x9ac13984ed0e62 0x194034860904aa) (w 0x13441c805100ce 0x182a032c84310a6 0x11b4398406780a2 0x12a450a406988de)) (q (w 0x192398c839107a 0x1834033878313ce 0x30ac42b8653109e 0x28dc41c85ad00d2) (w 0x29c460a804f1856 0x95c13e404f9856 0x298c3244065860e 0x1443058255105a)))) (q (q (q (w 0x259c3c189e3009e 0x18343c0893f0f12 0x215c329884f0e62 0x305426088271856) (w 0x1a441c404f9072 0x4fc1aa404f809e 0x1cd455c884e80a3 0x214c027883105f6)) (q (w 0x12f4291404f9086 0x22441c804f106a 0x18da026c085009a 0xdbc1db404f8b2a) (w 0xbcc0c9828880cf 0x1a0a034c62d0a6e 0x4405d40858612 0x4fe12b895c8113))) (q (q (w 0x6da398c70f0e55 0x30042e0473592a2 0x20b60c48536904f 0x2ef2418c257053d) (w 0x42241ac7490da2 0x11c42534109864e 0x20f605b828e9073 0x18f2187c6ff061d)) (q (w 0x1db453f46ff862a 0x213e1b187989087 0xa323aacbe30ea9 0x215e05b88538582) (w 0x20323edc2fb0fb5 0xce4155495185fe 0x11a43054a1584de 0x298e1838a34946f)))))) (q (q (q (q (q (w 0x27ba538c25f053d 0x6fc48449ef809a 0x3c4024b1b9106 0x1ee25f1c04d001a) (w 0x3c39e47b98136 0xf9a39ec04d001a 0x2d6a600c3e30876 0x10fc0334b5b8136)) (q (w 0x305611781f680cf 0x102a5b6c26f16d9 0x12a4596440b86c2 0x205e1b68816965b) (w 0x2e620d5c02d0355 0x6c02b4b99805e 0x2c860408b2080af 0x1282550c04d1541))) (q (q (w 0x8dc5504c2b81c6 0x30be329863e985b 0x1dfa618c17712f1 0x30ce026800f001a) (w 0x190261ac2390bb5 0x174c31f4c378baa 0x30de19f8c369873 0x225261dc1bd0555)) (q (w 0x28d259ec899167a 0x345824c3d8336 0x30c431f4b05809a 0x4b2618c04d0c86) (w 0x52c0964c3f8136 0xd0a620c4e509ba 0x66c43a4c4382ee 0x311e5d5862a988b)))) (q (q (q (w 0x222220bc4170809 0x1f1a624c88b04be 0x27043a247c7873a 0x216042892a9897) (w 0x1482626c4b3093d 0x173431f4c4f849e 0x1ae43d08ac098a3 0x2b0651786850d1a)) (q (w 0x270418580510c65 0x1463c686610f06 0x18ce184824506a5 0x314e1a0833f09d9) (w 0x127a62ac25f1249 0xbec4454c57874e 0x316e0a6818698b3 0x192261fc173187d))) (q (q (w 0x9cc3ba4c5d8bb2 0x318607082b298bf 0x318e21f836f0805 0xe745018a750935) (w 0x1345da86368937 0x319611881f694eb 0x3c39b4c678b1e 0x7da634c04d001a)) (q (w 0x31ae2c8858b0466 0x134006800f0f89 0x140c283805e98db 0x12f41c54c6f809a) (w 0x1282638c4870916 0x8dc0e14c738966 0x20e30385570106 0xa6c0e8834b04f5))))) (q (q (q (q (w 0x1d2449f86d10dd2 0x6c40cd85390e7e 0x2a2e545853898eb 0xcec17582330c91) (w 0x31e604a80e498ef 0x128423484750179 0x52c61f4c7b98f2 0x139441c84dd187f)) (q (w 0x1cea63ec44108e2 0x1d1263fc04d001e 0x84c148405580aa 0x55c1904c81842a) (w 0x2e7c1468c838422 0x30260268c08990b 0x5c425283cf0a51 0x18fc11c83431886))) (q (q (w 0x107412743cf8c86 0xaca20ec5250a52 0x1df2643c641185a 0xa3a644c04d001e) (w 0x2c2431c8c8b8426 0x14bc3be4c8d809a 0x323e32a86428efb 0x8cc1788149025d)) (q (w 0x127c2218b0518ee 0x12a407080e30c92 0x3246234826f136a 0x32120d2c2110349) (w 0x2492642c2b7016e 0x18242434c9384b2 0x2dc0a78151173e 0x11a42578488992b)))) (q (q (q (w 0x13f427c805e992f 0xdc2ac44fd809a 0x134550800d001e 0x326e1d485589933) (w 0xbbc17581750fa1 0x254e02689528fa3 0x17a2cdc04d0b35 0x1344bc405f809a)) (q (w 0xfe026803e92f3 0x255201ec04d0079 0x1344de4955809a 0x278602689e0937b) (w 0x2a1250cc04d1431 0x1342cc4a85809a 0x28760268a1c8b33 0x3a536c04d14d9))) (q (q (w 0x134006400f809a 0xd1e0268346801b 0x2b42564c04d1591 0x1345844ad1809a) (w 0x2602680089613 0x2f625dbc04d176d 0x1345da4bd9809a 0x301e0268c06976b)) (q (w 0x2f925f6c04d17d9 0x2964316404d809a 0x2f6632d8bd894b3 0xb2e14482cb051d) (w 0x1e5a5f2c64d176d 0x3276234846f08da 0x2f9450c831714d9 0x2512650c64d193f)))))))) (q (q (q (q (q (q (q (w 0xc5c02f494587d6 0x17643204ca38632 0x329e28287ae994b 0xf7a654cc2111ed) (w 0x167c5844cab807a 0x32be31d8637195b 0x18e431b850d1611 0x130c2b48a989963)) (q (w 0x28646568cb09967 0x2d4601a8b50996b 0x15bc26182bd0c49 0x1ef628287bc996f) (w 0x15d265cc4ad14c9 0x282e5058a0d099e 0x32ee2c987a91829 0x27c1774cbd8c0a))) (q (q (w 0x182431c82090fa2 0xfe402f4cbf862e 0x287c660c4dd0246 0x330426f4cc388d6) (w 0x17d42f882169983 0x19042e68b048beb 0x9b43bd4cc5937e 0x332623984a6998f)) (q (w 0x332e2eb85d91609 0x33360e0833f0555 0x333e2608c6f090d 0xe430b89df01e1) (w 0x9a415a8c3a93bf 0x77410582509877 0x343cb41dd83be 0x53c0c34251801e)))) (q (q (q (w 0xecc006803699a3 0x91c5534cd38762 0x9a415a8aa499ab 0x129c23a806a954b) (w 0x332607185511992 0x21a66bc6b90d09 0x21e2fe85f9041e 0x1dea2fcc17901e5)) (q (w 0x17ea2fec00d001e 0xd045f745fb8456 0x33660718cca97df 0x326a66dc3b1006d) (w 0x207c05d4c9b8bae 0xd0400740bb8912 0x12ac62b481f867e 0x18fc1a089788957))) (q (q (w 0x36c25a84a50c86 0x2d065a082d898af 0x212a17fc2ff1622 0xd043244b7596ea) (w 0x337e3268cb499bb 0x1562574c11915d1 0x2dc64b45598af2 0xcce380833299c3)) (q (w 0x12841d980d91609 0x6841484701893e 0x10845368b090523 0x12bc67080b7090e) (w 0x32742578c1099c7 0x33961368cda895f 0x2d12673c6070519 0xa3a674c48b0146))))) (q (q (q (q (w 0x9ac5d84cc7998e 0xc6c2d086389763 0x33ae2dd85408637 0x1d643a64ced835e) (w 0x297e23b8a5e99df 0x148a678c9270535 0x12f422c8b0318b6 0x95c4154cf389e2)) (q (w 0x33d6235860a9057 0x235267bc2e10c79 0x31d267cc907073a 0x22cc44e8c7584ae) (w 0x148267dc90b110a 0x11ac26e4cfd8caa 0xf541e6849e99ff 0x4440a680be879b))) (q (q (w 0x280c44640bf821e 0x44644a8891112e 0x121a0a6c2590e3d 0x27e446d471f87aa) (w 0x4b2680c8f9121a 0x5d42704d03828e 0x16bc17d8aa69a0b 0x232448a891b048e)) (q (w 0x341e4438921121a 0xe2a684ca2109b9 0xf8448c4d0b8e3e 0x2364489890b11ee) (w 0x126e064849a9a1b 0x244445888f510d6 0x343e48b890911ae 0x344602d805d0641)))) (q (q (q (w 0xe461e9841b0721 0x344e23b847900d9 0x22e468ac79b0e89 0x340a68bc53512be) (w 0x344c26e4d03812e 0x20241c74d139442 0x1ba404c00f001a 0x137468cc47708f2)) (q (w 0x346c40484e09a37 0x344c5108d051442 0x347e0d8894e9a3b 0x15bc0098c7f0e7a) (w 0x183464485690ac6 0x1cfc4af89850f12 0x341c687790a6a 0xce468d8acb001e))) (q (q (w 0x34865108d0506f6 0x1dea691c2e70c15 0x258c26e8d2588ee 0x11e43bd4d279442) (w 0x34ae00680129a53 0x349a5f5c56517d5 0x344e6898d1d1a42 0x137420a83691a15)) (q (w 0x287c0ba8d0308d6 0xa2a68ecd131a17 0x28b44624d218582 0x23d458f89089a4f) (w 0x265c3c4861311ae 0x13723a3c74712be 0xeb401b4997950e 0x12845328b0501c2)))))) (q (q (q (q (q (w 0x2474588889a9a5b 0x12a46964d2f918a 0x3116622888a9a63 0x1372699c2690519) (w 0xda40374d359646 0x287c09584dd150e 0x344e689846b1a3a 0x1dca68ec0750685)) (q (w 0x126c472477384b2 0x229446588e110be 0x1eca24dc8e311ba 0x9b44ce40018002) (w 0x24341f088f88f67 0x267648a88db1236 0x2d7e12385af16bd 0x319e11c81f118cd))) (q (q (w 0xe3c302805d18d5 0x2884404800f09c6 0x28846828c671a36 0x183c12c896e9013) (w 0x1c7a4b7c8c9113e 0x137426f8b231a06 0x342c404471f88d6 0xba42c848099a26)) (q (w 0x319e26e84e10c0a 0x17762b485630bb9 0x20246898a2118cd 0x257c3c487b098cf) (w 0x33d42c3863f16f2 0xf54173846b09ba 0x20244b18a5f143e 0x1374591877b1a26)))) (q (q (q (w 0x20246898a5f12c6 0xa3a173cc6708d6 0x5d409647b19812 0x11dc27248098296) (w 0x288422d80111012 0x18344734b7985ce 0x2472633c95f0f12 0x20242724c6b9252)) (q (w 0x17ea38ec71d1013 0x13c45bc45fb8472 0x250c4424b7985ce 0x231c459890b123a) (w 0x342e15b8d329287 0x2262689c2390c7d 0x32442e41118222 0xad46994d379176))) (q (q (w 0x5540ab828e9a73 0x34f61368a9e9a77 0x202269fc4f700bd 0x202623b80110802) (w 0xb9a6a0c1771609 0x9ac3d84d4388b6 0xb9c2788d428f63 0x22cc09f886c85cf)) (q (w 0x18fa6a1c8f7113a 0x13926a2c76f12f2 0x319c29a4d239a46 0xda423b8d2298cf) (w 0xb9e5bc82e706da 0xdb619a826f175d 0x2de621084f1071d 0x2c8c1c5842109b9))))) (q (q (q (q (w 0x348e0398a86975f 0x231c45983271285 0x351e006812c9287 0x33ca6a4c19b1139) (w 0x33ce60884dd1a46 0x2482691c4a91409 0x2a0c0874d4b9252 0x4b23fdc1130ff6)) (q (w 0x3122541c4e116fa 0xc9c4594a919522 0x49e093806a96fb 0xa22624c441150d) (w 0x312426e4d4d8342 0x11e45414c498c92 0xe44510805b07aa 0x11ac22d838f071a))) (q (q (w 0x148c0b6871e871b 0x137c1ea83d31442 0xe345bc8baf09ba 0xe3e04a8032871b) (w 0x22921c8c25f1161 0x335c0cf43d5864e 0x228c51488aa9443 0x22b41f088a69453)) (q (w 0x2a0e45188af1156 0x21a44578cf90e31 0xfc16681d896f3 0x9a415a828899af) (w 0x13840b6852699f3 0x23243a289209a9f 0x2b9e57388c89aa3 0x14926a9c09b0065)))) (q (q (q (w 0x28c1474d5598b6 0x35662608c109aaf 0x222a6adc47109b9 0x222a6aec2fb060e) (w 0x18be31782fb144e 0x2f2513c1b11529 0x357e1478289058a 0x358643c8c03111d)) (q (w 0x358e13482b90fed 0x359643f87e71129 0x22d26b3c5870c15 0x243448d88870e0a) (w 0x300c44f4d699192 0x35a44904d6b910e 0x35b654188b09ad3 0x229a6b7c12909c1))) (q (q (w 0x35244424a299452 0x35c61bd8a409a93 0x1aac4374d7388f2 0x221c46d88f9116a) (w 0xb9c5f94d75921a 0x3424694cd291ae6 0x4ac624877a9a13 0xe341738d09143e)) (q (w 0xc5c31e4c499a52 0x73e0e7891c9a13 0xe341bd89631481 0x2fcc2ee8b229483) (w 0x1b403781f3140e 0xb9c4b184dd1982 0x17765208d29071a 0xb8c3bd8d670c91))))))) (q (q (q (q (q (q (w 0xb9c2ee896309ba 0xb8e6248d29071a 0x149a1c6cc0905d5 0x177610b85f50bee) (w 0x13722fac6a91109 0xb8e171847706d2 0x289c45145f789e2 0x290645b887711a2)) (q (w 0x2dd643c8b75111d 0x1642624c969144d 0xcc2524d29840e 0x2df44634d67806e) (w 0x9ac102838c96fb 0x684146438d8f62 0x21e40d888a4851b 0x30241358d5e9ae7))) (q (q (w 0x190c28c876e9abf 0x35de183889a8edf 0xb8c273837b1a95 0x17dc1bd8c669a97) (w 0x17dc5f98d4a8bef 0xb8e17184f505ce 0x11dc007812909c9 0x17de1fd800e85cf)) (q (w 0x6ea633c3fb00dd 0x13c42414d4b8d86 0x3c582801e9af3 0x35ee03384a6803f) (w 0x2fea69fc4f31a7d 0x346444bfb84de 0x149c1ec85249afb 0x258c5c08d3e87b3)))) (q (q (q (w 0x290c48c4d7f8256 0xfdc02f4d819226 0x11dc26f84dd0246 0xde61d283789b07) (w 0xa0a6c2c4fd0915 0x1734322428384e6 0x23641ce88f69b0f 0x31fc41584ec9b13)) (q (w 0x20ae565873d1912 0x3562633cc671a35 0x1142644c46b09e2 0x1c9c1e383c9081a) (w 0x2e46c244518ce6 0xf442504d8588d6 0xbec66a4d8b894e 0x363e03983749b1b))) (q (q (w 0x2eca6c8c0b317cd 0x5140c34d9389e2 0x120a6cbc16d1b2b 0x27040344cf399e6) (w 0x196c657406993c6 0x13c46794d9989ea 0x68a679c46b097a 0x12f46bc4d9b840a)) (q (w 0x90c60e4d7988d6 0x1f5629887d48487 0x31fa216c42d0a7d 0x10041bc4c1d801a) (w 0x13f466143798a62 0x330e1398d7e98ff 0x149a6bfc2e31af1 0x272c39b4d9d829e))))) (q (q (q (q (w 0x14c420087a89b3f 0x6160c284d09b43 0xa226d1c06f0809 0x369618881a104d6) (w 0x1ec41d839d0791 0x11ac5b0407b8102 0x356c59183c989e2 0x52450f483b89e2)) (q (w 0x13ec50c8637137a 0x137434084e09b4f 0x15f467787b68d03 0x137441d83e911ea) (w 0x235c278846b1212 0x36ae12c867e9b53 0x28d2118c23105d9 0x26f24d2c539134a))) (q (q (w 0x247a6cec5f31b3a 0x247a6d6c921144a 0x139c6d64daf93aa 0x258c52f877a9b63) (w 0x103c3a389489b67 0x5c46d83c90822 0x1fa442a84d319e6 0x24c444f82e311d6)) (q (w 0x248431681430612 0xf266d68daf0f32 0xa3c05b81870a4d 0x4a420c805f0426) (w 0x23ac2358a1f09ba 0xf242f885f30b52 0x36cc498889f04d6 0x36bc3cc8db11242)))) (q (q (q (w 0xf243a288c88793 0xf266d787991242 0x1e641e48a3d1241 0x17c45db43c99b5e) (w 0x196c33c45a98dfe 0x2f641e445f18792 0x33ce6cc83c88e8f 0x278c4c48be711d5)) (q (w 0x183c5a287830146 0x247c679889f04b2 0x1d1c27a88c905e6 0x18da1e4c3c90be2) (w 0x2aac69e45f1950a 0x11dc23c8b508e8f 0x2d163d48c7e9557 0x7625a8c59b0c79))) (q (q (w 0x1ba679c211041a 0x328c31c4d3d8256 0x2c3450f44ff89fe 0x14044a9863a9b33) (w 0x57c0c045018b36 0x36be6bc88ea9b5b 0x25be46482f512dd 0x1e0c4f189891b5d)) (q (w 0xf2448f85710c22 0x15f44ea875a8793 0x150410d85e48eb7 0x86e4b3876d0b6e) (w 0xf244eac5c3157d 0x35606a80329b5f 0x3c6d8c00d0f1d 0x1f526dac33d1b67)))))) (q (q (q (q (q (w 0x1646c247d588ee 0x36de32a83c89b0b 0x18140958a5d0505 0x170e2e1863e8507) (w 0x2f9a027c4f5009d 0x362c6bd4a5d9a06 0x340c0ba85ec9af7 0x13926dcca1f17ce)) (q (w 0x35ee0bb81751af6 0x17b42e783411865 0xcfc3204dbb8c7e 0x2c8c6dc4dbd8b9e) (w 0x11ac2788d9309ba 0x7a6dcc3c91b6e 0x351462885cf0962 0x11c4321863f1af6))) (q (q (w 0x13b40a68c689a8b 0x17b42e7832502ea 0x1be408a8c510c7e 0x2a440298c52829b) (w 0x11e433f8c510bda 0x53426f845d08ee 0x270431584e70f02 0x614096414d8f06)) (q (w 0x5d467e8527001a 0x18fc2f685ef0b9e 0x270431584e718a2 0x36e46a2860d0f06) (w 0x34820c2c3c91b6e 0x33f429384d10202 0x314420285ef1a22 0x138430484770c7e)))) (q (q (q (w 0x139c0a6818509be 0x27042bb8daf0c56 0x36dc6a2860d0f06 0x1eda080cdb90792) (w 0x236447b814d8cfa 0x1e244b381011216 0xf246db8d450c1a 0x16c0a283748203)) (q (w 0x33f42658c51174a 0x36ea0c2c45907b2 0x139c512894318a2 0xf24080856d030a) (w 0x19da080cdb71b5e 0x29ca268c63f0bd6 0x1912539c01106ee 0x1cc03a85cd0686))) (q (q (w 0x23743db88ca98a7 0x1edc3bb4db991c2 0x1cf4006800f04a2 0x13426ddc5ad0b9e) (w 0xf246db810109ea 0x118423189268203 0x18ac47444d18e1e 0x151414b867e9b7f)) (q (w 0x31446dd863e9b83 0x1e244b385ed067a 0x36dc6a281010c1a 0x344154dbb8792) (w 0xcec19c833d18a2 0x15b41e485ed064a 0x20ae0808db71b76 0x321e19c8cc5190d))))) (q (q (q (q (w 0x17c17481a10bb9 0x17bc20986451812 0x15dc0c385270be6 0x356426e81290246) (w 0x11ac27889b11b26 0x20ac6db81010792 0xc6c4aa85a88827 0x80c0a180168b53)) (q (w 0x1ec41945dd8822 0x27f42ee407b9082 0x278c31685370a6a 0x284403d88e91382) (w 0x1e0c4e08dbf0f12 0x3514269856d0c1a 0x36dc41585a90826 0x36fa419c3c90202))) (q (q (w 0x139c30687831382 0x20cc2bb8185198b 0x20ac2d484131b5e 0x4061e481011b6e) (w 0x1e0c0d8825f0925 0x1e0449f878912ce 0x104e1378c86830b 0x35f2249c33f1af9)) (q (w 0x15de1a0833f18a2 0x170c488867d1b51 0xf2432a81011b26 0x2d12080c10111ce) (w 0x29bc3cc45a987fe 0x20ae52e8a1e8b87 0x287c5f381751a05 0x287e1348c849067)))) (q (q (q (w 0x340a52ec1710685 0x26c45f3852702da 0x5146a34a6f89e2 0x330c0354b4582da) (w 0x25a43714be7867a 0x24ca642c39d144e 0x24ca643c46b09e2 0x162c662c605198a)) (q (w 0x321c1ff83c90ba6 0x16c21286809a8f 0x200c6438cc49b53 0x4040398d471b52) (w 0x321e1e483ff0ba6 0x26c425e8d030909 0x15c4242c46b09e2 0x321c2d182e300e6))) (q (q (w 0x1d144614cc58202 0x2a5c2be85af1a07 0x351e4e087590c5a 0x351c31682fb117d) (w 0xfa430687831382 0x290c1f489609a8f 0x1e243ac89670afa 0x244c30685af0f06)) (q (w 0x148a4b0c9191216 0x138434083d1028a 0xf462298073088a 0x321c4b08a6b1a8e) (w 0x2586080857108a6 0x25842208a6b1a35 0x20aa4b0ccc511d2 0x321e278871f8e3e)))))))))) (q (q (q (q (q (w 0x321c662c1750c91 0x13742c18d7e990f 0x321c68dc46b09e2 0x4042b883c91362) (w 0x5d42ed8648990f 0xb8c4d8848500e2 0x15c41e48c870b46 0x14d2242c9610202)) (q (w 0x20bc29b862d0bba 0x270431589c113c6 0x278c26989fd0e8a 0x22fa4b0c7831382) (w 0x25843064c879842 0x258424288e892c3 0x25861ff8802890b 0x31f26a3c3ff0f51))) (q (q (w 0x34fc1e84c7d8886 0xf462e983ff1a8e 0x22dc45d83e11181 0x3926a3c8bf1186) (w 0x1c42ed4d7f896a 0x11042ed4daf80e6 0x39e15b80e69b6f 0x2b2a6ddc1a119f1)) (q (w 0x104429a4dbf864e 0xde40198d8a9b87 0x8640ae86d486f3 0x2c1236ac35306aa) (w 0x37e6c5837901be 0x13841bcc5830f5d 0x2f5c2e985d5168a 0x15c432784f507b2)))) (q (q (q (w 0x160e24281010792 0x441fd812d09c9 0xe84521412d80e6 0x371e19f86489b8b) (w 0x190a68ec0731a39 0x372626e8441186a 0x37226e5c44109c1 0x37265eb84f50c9e)) (q (w 0x190c3f18dcb1869 0x36bc6e484790cf2 0x372632784f517ae 0x219a6e5c6d30d6d) (w 0x22026e6c8f112ba 0x241c6e7c8af144e 0x374e22084049ba3 0x375646186a910e9))) (q (q (w 0xf2424285831b91 0x16dc55344858202 0x35e447345838482 0x31ac080837b0ae2) (w 0x1922635c48509ce 0x2d02249ccdd0926 0x97c17d8745064e 0x45424988b11683)) (q (w 0xf24635893309be 0x31ae242891d118a 0x1e6424983910d25 0x231448e874507a2) (w 0xf24635860508ba 0xf4624281010ae2 0xf461e88bd70791 0xcac08b825d05fd))))) (q (q (w 0x12c3398007033e 0x10ac1f887210d7a 0x178c50b840d06c2 0x1db43ae81e90a6e) (w 0x29642c182450e86 0x2a9c3cc879b039e 0x1f8448e874505f6 0x24242d7884d103a)) (w 0xf445eb80079222 0x134c48b85730396 0xf240808485118a 0x39f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(3,5111781309110352985674854135455784),(4,9445872493556225515707),(5,7932955736791659724959),(6,113261375897747),(7,113262785314974),(9,131954415648880),(10,140754200355017),(11,28110846062271158846357508),(15,69521167673662057521463454),(16,140754200436937),(17,10330568524683647590420),(18,8389042217),(19,13020315655),(24,13020315785),(25,13020356754),(26,13020487826),(27,13356253330),(30,11275534473),(31,13423018121),(32,13423149193),(37,15089778950057228369924),(38,130306960498860),(39,1153060609002922203),(40,207266330951709),(41,1148524567405699123),(42,21542969403),(43,188186834760201105790816354310),(47,13691617436),(49,14942214005766452543494),(50,1387177408398270484),(51,126457461932231),(52,1878102211831414909),(53,13020422290),(54,13020553362),(55,13893124242),(59,8486331036855090610326),(60,196828621234214),(61,1477307135977652241),(65,70126220825230486764150952),(66,20770769650273719131777556246398287876),(67,77380144857964063808143528),(68,878300893853974677),(73,126033542186047456325828627),(78,128658296758419),(85,1243022086335799314),(93,65289853518029061671288978),(94,954848893111279762),(95,534854176828936405283429826696),(105,10256777031044749778962),(106,118210520359063),(111,4766943203113071206557534402412718),(114,819742003801809042),(115,64684357468948181596430482),(116,963870386419851410),(128,1117025214377279707),(129,23958888508),(132,170428262178838),(136,886437612311621326649788104756),(147,120409543663771),(150,8080619774019072639132),(156,28110846062271158779248644),(158,175926021586973),(159,11437373172956055117849),(166,13209021818475291271241),(178,12617996332616565383199),(179,3416132),(181,130869688371029469389119510),(192,1297054836638056472),(194,13909308950171336761385),(195,88521290514584),(207,10773132750418941878306),(209,11544101029),(210,12685050021),(213,2089281327771039405301756061679620),(219,10846928735012546469922),(220,10847144907794660253730),(221,732949363068065809792615391240),(225,100067236446375),(226,126455515512999),(227,126456052383911),(228,126456052433063),(231,9150657045379793248442),(233,1333094629511577608),(235,7932955736791659724953),(238,72544109294885952004866184),(248,8781713157803979694253),(254,1342104578082299938),(269,233653805047855),(270,1333126515751460872),(271,1342104577746755623),(272,140754603040999),(273,175925887361063),(276,126941269622481847776002086),(280,6936818042713390014618),(289,1441220604396412969),(292,11216124826914795126824),(293,77380661380308926557708457),(295,1080978823360118984),(296,963883581633183830),(297,131953275011240),(319,126038486647647106897428516),(320,11363757328497979400217),(321,8670992152168043602067),(322,1139527816733679762),(326,6789217068525815144596),(328,6936804533563641110676),(357,614082641722238621718240624804),(360,68725651185705),(369,129758010237125),(371,8080601756871784095918),(384,208915598368813),(391,2515206976177037316018260806860804),(397,1153060609002479789),(401,140754200363209),(409,14905252970223303507998),(418,139650796044470),(419,140754468692181),(433,3448868),(434,15532527845919515246659),(438,70729207950471510334210202),(441,1035952722691031239),(442,8634067138824441004186),(444,9408979019705007964363),(449,1459208065542299714),(453,112163609419970),(454,7527127368819182772372),(455,13020356757),(456,1116992771199557683),(461,1612349146651025481),(465,5503336484),(469,127008023134409),(474,963883583378350274),(475,1035941177416278210),(476,1035945575865450695),(477,1035952723227951303),(482,11807303349947760787501),(484,1144050660432199899),(485,10367430497531695800345),(486,1049456924771819717),(487,633902377732270767437392593078),(490,116560446873659),(492,1153049612477079712),(496,4464621031426389368905),(505,57495804275338517997267879484906291226),(517,178125917454405),(521,77380661380294631497326750),(523,1053963822665654466),(526,9445813948410941210784),(534,1612349146651041871),(535,202317723590735),(537,1121523315305283753),(538,1540292101295194191),(551,1513254010252525640),(552,54500619650197871383622213826284421126),(557,121510263562434),(574,66527836299302),(578,9150634525731650486393),(585,9408956501155168837752),(589,4868357730335917248893802712858718),(597,968391031967572169),(599,8117535783462223683670),(616,69288098583903058915670312217259147268),(621,1657386792661917769),(630,927840490963058740),(638,121510733455532),(639,9445872506202220093627),(640,9445872506752915431611),(648,3547447),(673,1387141124380139545),(684,614090803816416114664568848550),(688,5111756551216446610158013136617644),(699,77380661411839070610841720),(705,563012082740985903),(716,132507057873052),(717,139104127639708),(721,138554573168874),(722,563012083210911804),(724,71939757254719005989134523),(737,209464347910214),(741,77380144830941916288123055),(750,28110846030755307907579908),(758,140203907686590),(760,9445872508950931808405),(762,13577938637723626512494),(763,986399931912011934),(764,1261096408027676680),(765,9445818463005819003055),(766,139651802579102),(769,28991701042),(787,1153058407294771353),(791,1711470125062791260),(793,1441220607819104301),(803,1153061708514181295),(816,3547457),(817,1053968770736341170),(818,1441185969645805593),(819,991268),(820,14647012050793696116740),(821,14794586003383372529668),(822,14942159955973048942596),(823,9408686257138100986026),(824,14794631044877875544068),(825,15089787958356128956422),(826,563012083211010128),(827,1148557009375559900),(828,140754468692156),(829,1153058409375244457),(830,17181958255),(831,27716632626),(832,8117553791813754798236),(833,14499483139698522718212),(834,14610163604140780027908),(835,14794640053176776130566),(836,14942204997467551956996),(837,28454830130),(838,14351918195407746891782),(839,196828622020711),(840,14610172612439680614406),(841,28253503538),(842,28723265586),(843,118210788769875),(844,3514711),(845,175926021562405),(846,3252501),(849,11584825526704914251795),(850,3449113),(852,202317723713577),(853,31133049957880832020783129),(855,3547451),(860,3252517),(863,3186983),(865,3252519),(869,3449129),(870,12617996332616565317657),(872,3547433),(873,3186987),(874,435579043755315770397467999636953747382290),(876,3383643),(877,14462490573459618586658),(879,3285297),(881,1612345296145539113),(882,3449141),(884,3547445),(885,3088727),(887,3449143),(890,4612100383681657872406),(891,3383611),(892,3416379),(894,3416411),(895,1139540462862295221),(896,8523368657784919146649),(897,13020315653),(898,4612194981814089474089),(902,1333127614860410888),(903,27985068082),(904,13020315665),(905,3468379744109651746869),(906,3252549),(907,3318085),(908,12617964804669589348377),(910,4746653368287256864544676357071034),(911,8597173650677491515550),(916,1148557009912471767),(918,3449175),(920,23019012146),(922,1338772745269375909803418336673796),(923,106665111339066),(925,106663903379496),(926,1035941175671111782),(928,227054654513205),(929,3449189),(930,25502392379),(931,7969961829224622235827),(933,3023207),(935,3449191),(936,93699684065950233237274662),(938,1616822506151526422),(939,3383659),(940,3416427),(941,66527836332106),(942,3481963),(944,106662829637656),(947,199023081144427),(950,3481969),(951,9408834893520473473214),(953,1414164371814653978),(954,106664708685876),(955,109964183093320),(956,128655880765546),(957,17047240850),(958,1117019716415799416),(959,138551485415548),(962,1612349146650828835),(963,106664842903606),(967,14228668562),(968,14499438098204019703812),(970,68723637977136),(971,117660764487766),(976,107605171091967062931996676),(977,3088681),(978,23891124265),(979,139104932921545),(980,1071985919098699949),(981,3088713),(982,1071986469458731210),(983,140204713017564),(984,918837140468826260),(985,959370086870974611),(986,9187325324955051458708),(987,1612349146651091017),(988,117658147291287),(990,140204712829116),(992,1657386792460804144),(994,9335119983614356791442),(995,495452589698654276),(996,1148547113099509926),(998,544968543952085028),(999,10920981438528873594905),(1000,66801195160903945496641682),(1002,1058466322244468931),(1003,139104396083413),(1005,11806479219253901189161),(1006,140754199945369),(1007,9445705857618616221848),(1009,851282594758877330),(1011,169328750534697),(1013,130305551278274),(1014,4058747614811979849778),(1015,1121523314298650777),(1016,1121523315104096440),(1017,12684951717),(1019,828761849185239188),(1021,35893496849265984064577872120484364424),(1023,1387177408666705961),(1025,76171182144862937689981130),(1026,1071983720075378834),(1028,8670965130570749173946),(1030,562982942327324692),(1032,68723436593193),(1034,614090803816416128959495078054),(1035,76171182144862936817508547),(1037,124259109609619),(1039,1148531167764930743),(1040,8043600154838470156311),(1042,129206912049330),(1043,274854729019061305799199555590),(1044,1612349146650828841),(1045,8117553797861740069022),(1046,23891075107),(1048,1396146124611698710),(1049,8117553797861740110010),(1050,1607847192130011172),(1052,120410953269398),(1053,120410953392328),(1054,7859159751647963676825),(1055,981897980142665818),(1057,233653804859433),(1059,1153058408234393753),(1061,23891189801),(1063,3121188),(1065,6678523088336269287572),(1067,7859128224800700661913),(1169,1071986469458452675),(1170,8120844338),(1171,2089281327771555914135819929124868),(1172,8389361732),(1173,14462598659850004201478),(1174,1582191371073917402547305542893572),(1175,131954080358574),(1176,25502392373),(1177,1058466873409683663),(1178,2761003),(1179,66527366266918),(1180,140754602647735),(1181,2809977),(1182,2916517),(1183,3383607),(1184,3088695),(1185,76171477256712379035877500),(1186,145655974592827369775372087065332959723524),(1187,1477228511432826888),(1188,23891386441),(1189,1541626551262151142884897198227460),(1190,14351864145614343290884),(1191,1612350796187099174),(1192,562982392571510804),(1193,1139541013624758459),(1194,139103053766828),(1195,1541626553982344917482255098626052),(1196,129208120131762),(1197,11437445230550093021225),(1198,11437373172956055093273),(1199,3481957),(1200,623994324130717185557332091084),(1201,120960977428627),(1202,140203705983135),(1203,3481959),(1204,2941239),(1205,9408897926320587399322),(1206,421967250557172199599835663569578553819140),(1207,9371783757939310239764),(1208,1657386792460804137),(1209,140204713058511),(1210,140754468577483),(1211,140204444623086),(1212,131404995747998),(1213,3121515),(1214,1035941177416278213),(1215,136903627808918),(1216,3383639),(1217,140204444156057),(1218,3383655),(1219,1387177408666705956),(1220,2916549),(1221,136905372795096),(1222,136905372786904),(1223,1121496924677259414),(1224,1613945),(1225,1540287703517159503),(1226,990910679573217401),(1227,8634067138824709456069),(1228,1148521271623344282),(1229,9408924972109151125670),(1230,76775645036653104183443577),(1231,3088753),(1232,3088743),(1233,66527836299334),(1234,306277763701448740),(1235,306273915075067924),(1236,1121523865061073065),(1237,824258248953872534),(1238,11584834533905645584426),(1239,111232982473814758109184048),(1240,14698586266),(1241,2547833),(1242,14430150806),(1243,140754602025023),(1244,2548021),(1245,968391031161823382),(1246,139104396091548),(1247,1153061708514156719),(1248,3416445),(1249,1153061708514517182),(1250,8117540287063797637315),(1251,1058466323049865370),(1252,3481897),(1253,208915598639163),(1254,1121500773102297238),(1255,1139515171880214682),(1256,855787295844245658),(1257,1121515067961417897),(1258,17114734827),(1259,2629753),(1260,3449209),(1261,8117540287063797637321),(1262,3514649),(1263,4464440851152175808532),(1264,130307833176236),(1265,3416421),(1266,1607825203843858440),(1267,3416373),(1268,1153058408301519029),(1269,1148554810352263384),(1270,140204444623083),(1271,113262516822174),(1272,1040432131384615062),(1273,140754603008207),(1274,2924841),(1275,8781695141208057634985),(1276,1612345297286537254),(1277,13209012797537443446854),(1278,2916357),(1279,27986124850),(1280,1121523865061089461),(1281,13208377722364716834889),(1282,120411020517526),(1283,71939794188723605458084010),(1284,828762948696719399),(1285,77380440014875341092094105),(1286,1153058408301502617),(1287,1071983720074371111),(1288,3481929),(1289,10330505466592283009044),(1290,1148520721666203814),(1291,1630365194696581194),(1292,1153060609002741948),(1293,70126220762173494508462216),(1294,16980353196),(1295,76170481055971205122007193),(1296,1541591888941272553707278082113540),(1297,3121273),(1298,8389599324),(1299,1396172513293557801),(1300,846820508001935232743575797814),(1301,8389599285),(1302,991300),(1303,14315015698961427202052),(1304,1441184320042999840),(1305,169328750534692),(1306,1387141674270367780),(1307,124259244089522),(1308,1396149973036736534),(1309,1396163716932083743),(1310,25502916733),(1311,990909030103941241),(1312,93700237423229859704143944),(1313,1612350796187099206),(1314,1396148323769270294),(1315,11437373171306787651609),(1316,1387141674136125481),(1317,1950085029682249736),(1318,65289853400927223680278664),(1319,4612100382582012002345),(1320,3121511),(1321,140754200363221),(1322,12617996334815924117529),(1323,140203705983159),(1324,563010433741979690),(1325,127008023158985),(1326,860289795624386721),(1327,129207382008003),(1328,12618036865013211799574),(1329,1387177408398270500),(1330,118761685950662),(1331,1148557007697608864),(1332,17114800191),(1333,14832083065),(1334,139103053717676),(1335,9445719371169633173690),(1336,1396148323769171990),(1337,7748546848897235337396),(1338,1153060608600146101),(1339,140754603090151),(1340,140204713058535),(1341,124258908332215),(1342,140204444573927),(1343,202317723467817),(1344,9408681751339450286230),(1345,594281949503896141948328550454),(1346,1139543212782231701),(1347,128656686538949),(1348,32989308690473),(1349,306267317199994888),(1350,8338874184453332582580),(1351,968389381894693023),(1352,102266796671027),(1353,1153058409979224233),(1354,170428262178854),(1355,1053944575775555645),(1356,1148554810352271576),(1357,112712626946228),(1358,12617996332616565530703),(1359,972895731106463890),(1360,113261375971486),(1361,131957302050973),(1362,1040435979809628329),(1363,563012083210747952),(1364,119860995219539),(1365,8080637790615867154584),(1366,1139515171880214698),(1367,17114316911),(1368,140203505017022),(1369,954846689725177879),(1370,70729171056983362579579052),(1371,120410617757789),(1372,8389599292),(1373,66528037683280),(1374,1540282755714834502),(1375,17114734830),(1376,275402814367539343189804922771632165358313991653343236),(1377,71637488735172821102510234),(1378,117661971996755),(1379,1135019818724262044),(1380,1153060609539637461),(1381,927841590474686518),(1382,10920801280799883427865),(1383,12617996332615760011289),(1384,1153060608599883932),(1385,11584825526706525061146),(1386,1441220604195168304),(1387,1396149973305188390),(1388,1540282755714834454),(1389,369327608594579497),(1390,45083936596009),(1391,1333157302144147464),(1392,1153058407294886041),(1393,1153058409308422345),(1394,1153058409308397769),(1395,139650460467263),(1396,15121510078609214046209153087049875460),(1397,1153058408301519001),(1398,1153058408100192409),(1399,1441214007326769193),(1400,1657386792661942313),(1401,15121652085187000624538223610226065412),(1402,229254281846834),(1403,972895731106373785),(1404,118211795673241),(1405,126038486647647106897428521),(1406,1153058409375523029),(1407,14647124667723489001476),(1408,170978017976361),(1409,120411020501140),(1410,113261375897751),(1411,10920801280799883444249),(1412,139101912670389),(1413,196825936937063),(1414,98966449619093),(1415,128106796474565),(1416,208915598368821),(1417,1540282755446251587),(1418,972894630654935123),(1419,8117535783464169840788),(1420,990910129817329860),(1421,9150409311109021220904),(1422,1540282755446284355),(1423,12101528030949210136644),(1424,881437791597072340624504750084),(1425,13624737989),(1426,11584834534455803854867),(1427,200569863221943472370722406404),(1428,188022327492615),(1429,120960709206164),(1430,139102651064468),(1431,2292105426830165765949484571869188),(1432,45083533918249),(1433,140751985180753),(1434,995412629060624578),(1435,117661368910023),(1436,112163609436357),(1437,1067457028019355804),(1438,8855491124149307170868),(1439,1441214007326769199),(1440,68723436609562),(1441,14056842373115293614154),(1442,927843789497966747),(1443,121510330073178),(1444,139104395952316),(1445,810733705035440277),(1446,990910679573217349),(1447,574473699433001614905490047112),(1448,1139539913106489500),(1449,1387141674135920659),(1450,9187518980837935972488),(1451,1540278906216013846),(1452,1396146124410445846),(1453,100065961246871),(1454,140203236384958),(1455,1616854395814469673),(1456,990910129817403588),(1457,120960709206212),(1458,1513254010252492869),(1459,229253677752355),(1460,231452701007907),(1461,5503483954),(1462,1148521271623344298),(1463,1153051811500458189),(1464,114852564914242654587453444),(1465,1441220603456757785),(1466,954862088324259950),(1467,1603402428120211666),(1468,6937178365188342412731275467743314),(1469,1396149973036736550),(1470,1135009372893577279),(1471,68723168157737),(1472,855786745484386458),(1473,8744603470484557111450),(1474,20871528498),(1475,208922041360444),(1476,231453305266226),(1477,3121220),(1478,9445818454210262933664),(1479,8892375597402300137608),(1480,927837191354384408),(1481,3210102798083458220057),(1482,369327608728797206),(1483,8043739782374401204373),(1484,2089303612203088261587729672962052),(1485,14430150854),(1486,3800421137436423536662),(1487,7859159753297432559769),(1488,9187437918794227794073),(1489,23891189805),(1490,1153061703145193624),(1491,131954214576300),(1492,860289795624386715),(1493,25569148978),(1494,1121515067961442473),(1495,986403780538441922),(1496,1139513522209980564),(1497,1153054010523689161),(1498,9445872506752915439797),(1499,1153060609002799291),(1500,1121524415085543584),(1501,195717969240100),(1502,1333127614860410916),(1503,1153058408301404313),(1504,563012079788154921),(1505,17181958207),(1506,140754602647711),(1507,8120606761),(1508,140203504820414),(1509,66526561099826),(1510,169328347856941),(1511,68727597391925),(1512,17114833086),(1513,17114832959),(1514,968389382095708310),(1515,17114833134),(1516,16980517051),(1517,544996034964021289),(1518,103366957998188231062380569),(1519,208915598630989),(1520,1860016886029533206),(1521,8781690634858308944030),(1522,1148557009375428795),(1523,1148538314523369631),(1524,1121517267924459716),(1525,616566079247609641456335503534),(1526,136901614280841),(1527,9408807852129016660127),(1528,140203907727550),(1529,17114800318),(1530,136905372795064),(1531,1121523315305259177),(1532,140204444393656),(1533,106665178718262),(1534,140204713033918),(1535,140204713058494),(1536,8560262141533687939208),(1537,3959857193),(1538,162730741145638),(1539,8744675526429528965284),(1540,112162871140533),(1541,954870333856481429),(1542,1153058409979240617),(1543,837769594638147638),(1544,8117540287063797440665),(1545,124258908332213),(1546,102266125508775),(1547,130307363242181),(1548,124808261599429),(1549,124808798503109),(1550,927837192025522216),(1551,3416261),(1552,8389599291),(1553,8389599277),(1554,202317723713581),(1555,202317723713583),(1556,1121523865061089433),(1557,972895731106373791),(1558,131405465313438),(1559,17114800366),(1560,140754602746007),(1561,1135020367473262716),(1562,8855513644349823500479),(1563,1153061708111470767),(1564,140754603040975),(1565,855784546662473897),(1566,1387141674270367785),(1567,121508518387863),(1568,8080619771269689360530),(1569,860289795624386711),(1570,837768498012176421),(1571,68725651423282),(1572,1616848895034712105),(1573,27985420347),(1574,136903627784390),(1575,77380107883402326869377224),(1576,140754603090127),(1577,9445881516149314109622),(1578,66525956890679),(1579,1153061706769293465),(1580,837768495126519860),(1581,88521290481813),(1582,140203236245679),(1583,873801144128135220),(1584,7932955736241568268435),(1585,119860459299015),(1586,105015844110507),(1587,120960977592466),(1588,927843789497942074),(1590,76473302905775407905489054),(1591,14832804012),(1592,8117526774615245340820),(1593,136903627784342),(1594,463908148705927209),(1595,1148521271623303343),(1596,819742003801809045),(1597,65289927178883674611581077),(1598,1076480721894891706),(1599,1058466323251028140),(1600,1067454278904684692),(1601,1135028614817333413),(1602,3800421132487883153449),(1603,1035930177266196582),(1604,120410818912409),(1605,8744603467186022228116),(1606,77380587426671405947003028),(1607,17114734782),(1608,77077064749239777877254327),(1609,66525956890677),(1610,65289853400927223747420313),(1611,968391031027605652),(1612,8781695141206715383966),(1613,9408884439712907468966),(1614,14295916630),(1615,9445881522748665798843),(1616,1148557009375371451),(1617,139101912670395),(1618,1153061707843092655),(1619,140204713017557),(1620,1135024761962414139),(1621,65289669010057028514939032),(1622,1139543212782231733),(1623,1153060609002799285),(1624,1153060608667197621),(1625,1148554810352115913),(1626,1153060609002741941),(1627,1121513418693992617),(1628,136903627808966),(1629,8781708649256550088871),(1630,8781708641010212880551),(1631,77380587503252942792122541),(1632,8670960626972128403628),(1633,120409275457683),(1634,140203705753755),(1635,9371819791138403156116),(1636,8818584116956870533279),(1637,1148549312122437783),(1638,9408879910273146044591),(1639,959382180894810260),(1640,103914654646424),(1641,1040449724778659998),(1642,563012083210747945),(1643,5030532812734094830307495147503768),(1644,9408915964910835785879),(1645,127008023044242),(1646,140203705950367),(1647,1148557009375371445),(1648,968391031027835033),(1649,626462647500465537906331951257),(1650,1040449724778717363),(1651,1022418282630906004),(1652,544758000333977082968624504882),(1653,1612347497383321638),(1654,1612347497383321641),(1655,2974055),(1656,421967250374600801396843684066801486004228),(1657,6973698017312745242760),(1658,124259512524978),(1659,9335115471768190935195),(1660,846777347407683748),(1661,76170812957749643903467588),(1662,1148550410896343248),(1663,120960977641674),(1664,13209012797539591192614),(1665,1711499812279394416),(1666,990912328102305951),(1667,76776087785534671073788072),(1668,1139540462862295213),(1669,824258248618221716),(1670,623994323983120708371173310585),(1671,41210936227062727977212859578256916574),(1672,138552223965370),(1673,140754602680495),(1674,28455182395),(1675,116560715817028),(1676,14698569935),(1677,8818602141253400961225),(1678,113812272791734),(1679,13208377722364716572713),(1680,6936791021115222990996),(1681,120410953392278),(1682,139652675297426),(1683,136351924650042),(1684,8707921672961711906989),(1685,8855365003568129228912),(1686,65289927318523852174508190),(1687,14020660539477282160760),(1688,7933059333876740374686),(1689,828762948898160788),(1690,990912328639250629),(1691,7896044216645155479575),(1692,824258248953856148),(1693,995395035397914781),(1694,986402130868265115),(1695,14832853164),(1696,113262516879511),(1697,767598994579597709721581092926),(1698,77380661380309477790277847),(1699,594281949503896141948596985914),(1700,1135006073419169829),(1701,983013855466622432636825837576),(1702,6936804533563976687785),(1703,9445723878067795476639),(1704,208924256993466),(1705,13020389527),(1706,9445723876415172182165),(1707,846776247694688277),(1708,990909030104211609),(1709,120960977658058),(1710,102266662002749),(1711,616558220159672806966648078482),(1712,116560313516091),(1713,1121496924677275796),(1714,11364230276286700634171),(1715,118761685794962),(1716,76776087785532469097709736),(1717,139650057699387),(1718,614090803668837666171980791862),(1719,990912328102273183),(1720,136352663879826),(1721,954863187835805735),(1722,628943061087708304366296563794),(1723,1116991672023973949),(1724,120410819076292),(1725,70428415481232585808928927),(1726,1117005968963780728),(1727,8006855301975992623250),(1728,108208159095515022501929030),(1729,990912327632511148),(1730,986405429537317021),(1731,1153061708514320574),(1732,9298122893429356421191),(1733,1049456924771819670),(1734,563012083210739753),(1735,8634067138824306417818),(1736,8117553797861740028051),(1737,1153054010456580297),(1738,88521290506392),(1739,10805797016),(1740,8117553797860666048661),(1741,11476992165),(1742,77380587593335382176661693),(1743,14020399296611349405788),(1744,1071985918628880557),(1745,1053954476615418002),(1746,842274297536159913),(1747,1153060609002791125),(1748,8744743091970220966046),(1749,227054654545973),(1750,1297054836503805975),(1751,1080995317913796767),(1752,954876383720751262),(1753,116562058395806),(1754,9408794353975390855342),(1755,8855513644349823475886),(1756,13208904702352307060846),(1757,846777347407716521),(1758,1153061708514123951),(1759,7600878309168632029243),(1760,124834799207883084621340695),(1761,23891517517),(1762,13208377722364716834895),(1763,140203705950383),(1764,77078356133926475786838202),(1765,2449701),(1766,767593554413274295213503209522),(1767,93700606277036640299704379),(1768,93700606493217122753052731),(1769,1076488967493869762),(1770,13577884604426655481914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2476098,get4 s2476098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2476098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4042b88d1b11cd 0x1a0e7c485039e 0xf2426981cf1b92 0x72c24288c5122e) (w 0xa7a003c1010ae6 0x30fc27241018192 0x31f461a41cf89ba 0x18fc2f78a6e85ff)) (q (w 0x18fc17f86428793 0x2294642887885ff 0x237447088b91196 0x36c21e8c56b0ad2) (w 0xf441f8c341103e 0x173c6288d450c86 0xf2400386510c7e 0x194431f85eb05c6))) (q (q (w 0x25ec3a243c9800e 0x13cc1fa868087a3 0x73a1fac07300b6 0x281424f842b80ce) (w 0x17ae259848588e2 0x23aa340c01101c9 0x17cc17143c98792 0x13c425f85210906)) (q (w 0xf2600383c908d6 0x11ac4bf842b1971 0x1c32e83c88857 0x1dc298838e8793) (w 0xae41348d630c16 0x17ce2668aea80ef 0x1fea35ec27f0e99 0x1fee05b82c5098e)))) (q (q (q (w 0x35a403b84791a49 0x21e24bdc0070792 0x19d44724a059b1a 0x1aa43a5882894df) (w 0x139c2238a6e95d7 0xd0c0b883d90a52 0x27a431f85ad0baa 0x13244bd8bf30ca6)) (q (w 0x25ee1e480070aea 0xd046168b05131d 0x36e4528874494df 0x30fe2d68a519172) (w 0x15bc47586530c7e 0x32aa4bdc00712f6 0x282e2ba8a0b0992 0x2aac305871d09b9))) (q (q (w 0xb0c4c18d1d04d2 0x25e421e84411416 0x194c31f8daf186a 0x27a238ec00717e6) (w 0x1c744754a0b8992 0xf244bd85a305c6 0x20a662488288e3b 0xa3a38ec71d11d1)) (q (w 0x8ec129820b041a 0xe3c2c38589068a 0x182c0e780df038e 0x1d1c6c583cd00ee) (w 0x12dc24f83a5074e 0x341c2ba8471000e 0x1c7206fc71d0792 0x1c06f856f0bd6))))) (q (q (q (q (w 0x186c1c787f681bf 0x127c3a383a51862 0xf242ba84b71b16 0x7a0e3c471000e) (w 0x18fc6bd8c390472 0x121430c864305fe 0x1c1e481c70ade 0x1c7406f81c788e2)) (q (w 0x121430c82fe81bf 0x684699423b800e 0x1dec6c880b309fa 0x1dc412856f175e) (w 0x94e13482b908d6 0x11ac27884bf0905 0x168c1a2c2e305ff 0x29ba129c253079b))) (q (q (w 0x190c31f8c370ba6 0xe3c01a898e8b0f 0x161c30c84890166 0x1dc412856f175e) (w 0x27322c3c26908d6 0x4b41bb881f039e 0x361429982690c16 0x182c2c385a305c6)) (q (w 0x37c23583c904a6 0x1a0e7c269000e 0x1ecc3bd425385fe 0xe142d582150426) (w 0x15d412982e30712 0x16bc48a42538792 0x94e12980de86ef 0x97c0d88be10e7d)))) (q (q (q (w 0x1cdc3c385350192 0x1ecc3cb873b0ec2 0x16ac10a82130ff6 0xb8c1c4838507ae) (w 0x94c0e382ff06f6 0x37c00383c90aea 0x4b41dc41c7839e 0xa3427e41cf8faa)) (q (w 0x1dec6c8826d0166 0xb0c2358d85039e 0x73e003856f0856 0xe1c2d584811901) (w 0x2c8c5d782e309ba 0x15bc23583c9039e 0xf241e680070586 0x73e00381c701be))) (q (q (w 0x73c00382c317f1 0x227a06fc0df038e 0x35ac46441c784b2 0x94e3c98630839f) (w 0x7a146cd611171 0x190c61b8c390682 0x1c11d84850c32 0xe946b3423b88e2)) (q (w 0x362c25b80e1093e 0x8ee00384710476 0xa321d2cc3f11d1 0x18fc1d2828d8ade) (w 0x37c1e4823b0ca6 0x255a11dc8eb000e 0x23409b837d0702 0x1e6468b836312a2)))))) (q (q (q (q (q (w 0x229446589311682 0x1f2c41b8807111e 0x8ec06f88b91522 0xa34003413791d2) (w 0x30c206fc0df026e 0x34d417f41378ca6 0x1eda11dc46b09e2 0x1a146c13f12d2)) (q (w 0x1c7a1d2c0df0476 0xf4c5dc89b102da 0xe940b6c4f11af2 0x2f206fc00701be) (w 0x37c47040998132 0x5b45918cfe81bf 0x37c00384f105fe 0x5b6656863a81bf))) (q (q (w 0x195c18d8955195d 0xee632c8a0a874b 0x84c64080990511 0x107c6a78da88133) (w 0x19e431b8b090832 0x1c1e4c65909ea 0xf6412743cd81be 0x53c270852707fe)) (q (w 0x2a6c18f85a70292 0x19e431b8d9d042a 0x37c1e6865909ea 0x10e42934007800e) (w 0x5240a7837509c2 0x11e46e984e481bf 0x1aa443843cd8022 0x27604e83cc87a7)))) (q (q (q (w 0x241c44c8b011b9d 0x18921e6c8811186 0xf6625d83d7858e 0x2f604b81470179) (w 0x289a215c6ef1489 0x24c221cc25f170a 0x4e416c44819756 0x1be44a489cb0602)) (q (w 0x257437689e31382 0x232c46e82fb04be 0x20dc42f83d5114a 0x1c5fa41398f96) (w 0x4e626981388603 0xaf44478a8910f1 0x12cc26681390572 0x187a09cc2fb0992))) (q (q (w 0x4e432e83d5800e 0x14c38741399172 0x4e609c8300890b 0xf72180c16f030d) (w 0x178c1bd8393088e 0x1db426485350a7e 0x1e6c52887430e9e 0x18fc31685ad0f32)) (q (w 0x239447582fb0ca6 0x4e400388b911c2 0x1a4c3cc87448273 0x13f6329861e87bb) (w 0x189415e82b9039d 0x14ce12f8a46839f 0x1d122c3c2b90c41 0x13f446445899716))))) (q (q (q (q (w 0x4e425983d48b57 0x97c21587988bd7 0x194c0e788b50e8a 0x128406080070bd6) (w 0x73e09c84710966 0x3132215c1371191 0x11c425984a1026e 0x12840e7842a826f)) (q (w 0x4e42388c4d0966 0x3474324413991d2 0x10ae1638620839f 0x17ae2938d9509c1) (w 0x237230cc4cd1851 0x36ac370471d9566 0x11541ba471f84fa 0x26f40a781490a4e))) (q (q (w 0x13d433c86371536 0x13c09c83a50cae 0xc7a027c1390cae 0x18dc10a8a9b01be) (w 0x37e27a83c90cf2 0x12ec31243a58272 0x217c29988a48ec3 0x19641d2477b91ba)) (q (w 0xffc12743a58272 0x187c27085270992 0x2a6c2cd8149029e 0x13d41e486790c6e) (w 0x4e402783a50cb2 0xd046344007800e 0x4e60da8540809f 0x16d449541b58b76)))) (q (q (q (w 0x16dc1118540874b 0x13610a804c8793 0x12ba2ddc26b18bd 0x11a4255448f891e) (w 0x12be4048a5e8957 0x29123a3c6090e8d 0x9644a847b384ae 0x202619c8c908fab)) (q (w 0xe3241bc46919c5 0x8e4537438d80ba 0x255e1358ac292a3 0x34c24b4c05d1919) (w 0x11a4696497b88d2 0x1e864fe87a09397 0xf3a4e6c4bf1591 0x2045b843cf8962))) (q (q (w 0x291612f8ad29417 0x2b02523c9fd1641 0x33c6784a5193fa 0x32ba537c29d01a2) (w 0x2a2632d831b143a 0x20da555c27118c1 0x19644e648378582 0x2ace1958772939b)) (q (w 0x14922bbc5770c85 0x1a2a0c1c4cb0306 0x15ac2154ac18eba 0x16bc471442b8cae) (w 0x3400787769587 0x1f9c4dc8a268eef 0xcfc32886469373 0x1c16382887a8c8f))))))) (q (q (q (q (q (q (w 0xc6c4aa816d0ced 0x2d3c305416d8c9a 0x255619d8db48637 0x1b429884010b25) (w 0xb9a564c5d503ea 0x15bc1eb4ad38802 0x2b4c5f343d7899e 0x4ac4b54b0180e2)) (q (w 0x30ca4b5cac904e6 0x13fc31b4ac99602 0x31444aa864289ff 0x95c3494b218ca2) (w 0x2dc61968b98969f 0x7e25c5c39f0a7d 0x2fec5404b819702 0x2a840078b051596))) (q (q (w 0x2f24580873c9503 0x1d2c3544bab92d6 0x22d444383771a3e 0x30223a5c91b122a) (w 0x181414184e507f2 0x1d2c48642838256 0x17d62fa89188e97 0x1de25f0c2630cd1)) (q (w 0x22125fac9631b06 0x244c45985af15d6 0x2a4e3288a9297f7 0xd60198035055d) (w 0x77a157c50109fd 0x109c65141df845a 0x2dd4472422d8c7a 0x139420b84de884f)))) (q (q (q (w 0x140615e8bac882f 0xf625bacaa103b9 0xb143b043d98ade 0x30a66e888c28ec3) (w 0xda118c23105dd 0x11c4135860b0506 0x221451388b28507 0x12dc5d64c3f918e)) (q (w 0xdc01984a6975b 0x317e11b85929893 0x1bd647486f5111d 0x61a5fdcbfb1231) (w 0x149c2908d6f099a 0xc64651841f12ea 0x13fe27a867909fe 0x34fc6604c618cb2))) (q (q (w 0x31f6677857c98d7 0x187a640c6e11469 0x32162668bbf0aea 0x258c0f78d8300d9) (w 0x262e2b5898a83df 0x2252646c2570fd9 0x13244e94c919262 0x32b60b885289957)) (q (w 0x260a389c39d0e25 0x1c7437a4cc1858a 0x10f42f584e7114a 0xcf419289550882) (w 0x18aa37ac3390c7e 0x64c1b1871d8f32 0x13cc27b809d1abe 0x10f42f588e909ce))))) (q (q (q (q (w 0x1bd44aa85d30882 0x2fcc19e8137190a 0x1c63086530c7e 0x23ac0038b2111d6) (w 0x30745758012813b 0x3c006873d09e7 0x17ae19e833b1502 0xb8c0c3810507bd)) (q (w 0x148429485a309ee 0x15a42f584530ba6 0x132430f86230ade 0x25e42d68c61013a) (w 0x2fcc19e86530c7e 0x155a003c8eb000e 0x154a04ec5550886 0x312227bc441087e))) (q (q (w 0x16c56346f5801e 0x246c3548886958f 0x22d409f886e9643 0xbc209fc8f9113e) (w 0x27cc4aa4b819702 0x23ac003865317e6 0x175c1d785529893 0x338e19d8c5c98c3)) (q (w 0x32623f7c2c50fdd 0x52c0964cef8b92 0x37a096c4e509ba 0x196430f40df8cb2) (w 0x33be2ae8cee99e3 0x6c406487550dc5 0x15bc30f4755873a 0x265c17f4cff8986)))) (q (q (q (w 0x22fa4cbc46b09e2 0x29cc20b4d079aca 0x29ce1a1817509ca 0x345e3aa86010d55) (w 0x2efa68dc2c31b49 0x13c426e4bbf898e 0x11ac4cb863f0882 0x2c8c60b8592932f)) (q (w 0x27b64f689969a3f 0x347e5918d1f0b1d 0x17aa1eac4bf07a9 0x349631f85ad0ba6) (w 0x16b4540800d09e5 0x34943208bc91756 0x2f144f6826b104a 0x13ce4cb83d512d6))) (q (q (w 0x265c1ea89ed1a49 0x30745bf84ec93db 0x27b45e48a811866 0x2f14157896b09e6) (w 0x1e5a157c99707aa 0x3c00f84ed051a 0x1cf40068b910eee 0x16b42e98d1b1502)) (q (w 0x33fc192863f18fe 0x25ac5e282af177e 0x7e5f9899708d6 0xf52146c2bd17f1) (w 0x130c4e9401f803e 0xf560578488855f 0x77e5ba8c2d03bd 0x2aba279cdbf18d1)))))) (q (q (q (q (q (w 0x4ac4e34797864a 0x25ac5f3877509da 0x1b8c0cd86bc8eeb 0x3c01846bd84ae) (w 0x14c469e4997801a 0x174c1ff85a909ca 0xcbc5cc8b9c8b53 0x27b62738486938f)) (q (w 0x21fa2d4c46b0b51 0x2eba43fc90714fe 0x194c00f4b7586ce 0x1ee63dc82b2803f) (w 0x2eba5d5c33f1949 0x11ac00f8a7b0a5e 0xa8c30d8556978b 0x4b440f860b0c86))) (q (q (w 0x2c8c5ba8baf0a5e 0x7c23582ff178a 0x17244bb412d97f2 0x2f16498888a8547) (w 0x175c0e74bc98e8a 0xc4410282ee839f 0x190a102c26b0f62 0xd1c2d14be79066)) (q (w 0xb9a616c61b05c6 0x338c5d7852f18c2 0x2fe400f846b185a 0x12fc4f582ff1646) (w 0xb0c13a42e7803e 0x44297860b0106 0x11ac6168b75175e 0xbfc5fc812d003e)))) (q (q (q (w 0x20e00f82a305ce 0x9cc2d48ad31009 0x25642e8852d12d6 0xb9e00f827588d6) (w 0x1f242a9823517d5 0x2ac40e784af076a 0x20c17385d10a5a 0x20e09b801f025a)) (q (w 0x130c00f856309f9 0x1d6c6be401f8106 0x32643bc80838b5a 0x4a41f485f718ce) (w 0x13c44d884dd12c6 0x4b6671801f08d6 0x33da09bc96318cd 0x15246d186490832))) (q (q (w 0x20120e7c2850c16 0xfa463387790106 0x177451640838bee 0x1dfc51286671572) (w 0x20c3be87110e06 0x258c09485f7039e 0x134c27889b109ba 0x4b400f8ce308d6)) (q (w 0x4b62e48abe8107 0xd1a041c2750105 0x20cc32441cf8c9e 0x9d62be8912846b) (w 0x9d4316857d152d 0x15f213ac9c10eb2 0x244448e88c507a2 0x16b413a87830c1a))))) (q (q (q (q (w 0xfa459181cf046a 0x7c041846b09ba 0x27bc3e4408389e2 0x297c5588175076a) (w 0x20c27889b11266 0x26c66d408388d6 0x20c69189b11736 0x22745e388848107)) (q (w 0x8d651c88b28137 0x2cea142c0090c75 0x134449b42e79546 0x16e451d839d04ae) (w 0x236448988b3113a 0x242c3f2885111ee 0xf463c0893f0f06 0x78612681a103c1))) (q (q (w 0x1edc2d68a5707a1 0x23dc306878912ce 0x73c041890b11b2 0x259c4988110849b) (w 0x183c3c187891382 0x365a088c24d0106 0x13c467e85270982 0x17da126c6551362)) (q (w 0x115c22a8405137e 0x13c426e8655049a 0xf464d8812908d6 0xc2418580171449) (w 0x2774000807b1572 0x183c3c4878b1422 0x48c269805f0812 0x4446448d0d1362)))) (q (q (q (w 0x101604181cf07a2 0xd3c0d08d5701dd 0x5c22685e910fe 0x289431680c90286) (w 0x2104477890710ca 0x23ca1a7c00103f6 0x285c208840f163e 0x2ae4185862b002e)) (q (w 0x2774000834f00f6 0x27043ac876d1422 0x183c3c187890f16 0x36da03dc1fb1ada) (w 0x1ec1a7ca5718ee 0x7c26984050622 0x11ac27884dd07d2 0x4446448d0d04d6))) (q (q (w 0x1ee04181cf07a2 0x249a202c4f117e9 0x15144ae84af865e 0x1edc30084630b6a) (w 0xe74064871916ae 0x130c1a78d6c8987 0x24fc4c084050622 0x18343c4878112ce)) (q (w 0x2114478890f10ce 0x137403d89050fb2 0x9ac00f846b09e2 0x20c1e881111912) (w 0x234c2d7875a80f7 0xf4403d88d111aa 0x13c426e83e90106 0x36bc662407b88d6)))))))) (q (q (q (q (q (q (q (w 0x34346108d468223 0x11545438be6869f 0x1ec1a78655049a 0x13c426e81cf0106) (w 0x31f4501407b88d6 0x1304435434f8b5e 0x2d1437785250a66 0x18fc16c85cf0df6)) (q (w 0x22c417d825f064e 0xf442bb8455118a 0xd3c48b8655049a 0x2444484891d11ea) (w 0x20c00f807b11ae 0xfa44d88115039e 0x2e6c23584f109ba 0x11ac27884dd00ce))) (q (q (w 0xadc15640678106 0x13ec2ce8d0880f7 0xf463db88ba849b 0x137c1db81731071) (w 0x934564440594be 0x19c63f896b0b52 0x297c5d7882a849b 0x29ba2a4c46b09a3)) (q (w 0x16b42da8a07064a 0x1edc106820f06fa 0x259c49f81db0a6a 0x1e0460e819313c6) (w 0x2dfc33387830f12 0x1c0c00980530c1a 0x1ddc4cb82510e22 0x2a040f98aa10e7a)))) (q (q (q (w 0x25ac12689630eea 0x297c235893318fe 0x15c441d806709e2 0x19a0edc01f0106) (w 0x11ac27881db09a2 0x24fc4c084c283b7 0x4c388870312ce 0x1cf43bb82511722)) (q (w 0x25ac54087890f02 0x32246c885490c1a 0x20c41d893303b6 0x19c2788a5f175e) (w 0xf4445b41db88d6 0x23644fc88f6841f 0x26c409381da849b 0x275403384f114be))) (q (q (w 0x2c046be412780ce 0x19c00f896b0b52 0x2d0446241db824e 0x24744d8811503b6) (w 0x24cc0e784931162 0x49c235806709e2 0x35f42ea83d1803e 0x13c4499801f024e)) (q (w 0x1eda249c06708d6 0xf442d68d1512ce 0x247446b8909118a 0x20c20288f5039e) (w 0x24cc249801f024e 0x19c23581db09e2 0x20e2c088f080cf 0x105a093c1ef0cdd))))) (q (q (q (q (w 0x19a0edc43f06de 0x3f458141ef9af2 0x148c1f28145030e 0xb8c0398453087e) (w 0x13742d181ef150e 0x13c425e89b1039e 0x242a07ec06708d6 0x170c31541458a7e)) (q (w 0x13464541cf9212 0x297c6b88d7883df 0x3f4278801f00ce 0x7c04b8b02803f) (w 0x7e03389b1097a 0x139207ec1f916d9 0x6fc64d41db83b6 0x7c32a8d9285c7))) (q (q (w 0x280c470401f80ce 0x19e46e88e51196 0xb9e31d82e70c6d 0x118c30084af14dd) (w 0x239c55c88e887a3 0x124e3a288b8880b 0x3072257c5b70a81 0xaca268c4ed1356)) (q (w 0x39e13482ab01ce 0x23a445c82fb0809 0x152661088b8880b 0x7ac2c0457791d2) (w 0x9a406b807a8b53 0x4a419e82ec80f7 0x27cc1f8864281af 0x207c006803487e3)))) (q (q (q (w 0x96416f40358682 0x4e62db813885bf 0x1bd22e1ca231b3d 0x3645ea45dd801a) (w 0x19be6648bee8bef 0xed237ac6990931 0x1db42fa436f86de 0x1bee50288e8876b)) (q (w 0x1e0c17d89c11789 0x24923adc6111572 0x32a445d47759522 0x193c67184048efb) (w 0x37145054405803e 0x1e2455d89c112ce 0x183c1f085af0f06 0x23a447188e111ca))) (q (q (w 0xbcc09343e18f96 0x49e315862d09ce 0x101400f865507c1 0x9ac44847d98c9e) (w 0x1e0c4e081271262 0x193c3ec88f70c2a 0x1f641f0877c8fb3 0x101400f864f0caa)) (q (w 0x49a1f0c01f11ce 0x101630887831382 0x11c441c8d7f093d 0x18544d08a428efb) (w 0x244c48589190fb3 0x207e5118c90900b 0x201440f826b0809 0xcec661877d0726)))))) (q (q (q (q (q (w 0x193c671807107c2 0x1df41c987d90caa 0x1c41f0833b1986 0x10144d18906880b) (w 0x1df41c986490b5a 0x1c41f0833b1986 0x2412202c65519c6 0x1df41c984051346)) (q (w 0x338c66186490b5a 0x10161f080710676 0x15da3bec01f11d1 0x193c2028577803e) (w 0xbcc55c877c880b 0x10146e3823316da 0x9d43c147d98c9e 0x1f6462083e90c1a))) (q (q (w 0x371c2d682371556 0x193c0388405067e 0x35da13ac3e108e2 0x49e093862d04d6) (w 0x137c0ed8519093d 0xe4c0e7440588e2 0xfa46ad84e70ede 0x1e6c2d6875d0afa)) (q (w 0xcec67181270c92 0x193c13a891d1222 0xfa4620412787c2 0x8dc4848aab142e) (w 0x1d7419f8dc718ba 0x1d145a0879b1162 0x101408a8127118a 0x9d4488891d122e)))) (q (q (q (w 0x195432783e108e2 0x176431f411580e2 0x73e6898642824f 0x8e43214115822a) (w 0x95c492423797ae 0xf86327877c84eb 0x27cc321801f12a9 0x34144ba8d8e87d3)) (q (w 0x101632184f502ea 0x1f8c270897506e9 0x27cc1f4800d0cf2 0xdd620284f5022a) (w 0x110427082e10cf1 0xb8632184f517ae 0xe841cf893f12d9 0x13b44d1878104ae))) (q (q (w 0x1c4438180270c1a 0x9440078a8102da 0x258c170873d0bb6 0x2f5c2d684f5022a) (w 0xdd42028643064a 0x37244b98db282db 0x45400f837502da 0x1104582416d880a)) (q (w 0x25e40b688391ab6 0x2f5c27a8643080a 0x5b61f0877d022a 0x137a170c01f1b65) (w 0xbcc27380d70c12 0x2704094862d0c56 0x45417086150f06 0x282c53f40d782da))))) (q (q (q (q (w 0x29ac09b80d6822b 0x16cc2f240d782da 0xb86597868d026f 0x35c1bac01f0a91) (w 0x308446140d782da 0x3c006877882db 0x35c00f88e687d3 0x25ac5808db281af)) (q (w 0xdd44744405803e 0x7c06b864f080a 0x1e603c864886eb 0x1342220c5d51b8d) (w 0x34aa268cb051542 0x368469e44e1801e 0x174c68c8c6b09ca 0x2adc51244e587fe))) (q (q (w 0xfd41ff89610c0a 0x195432783e10ba6 0xdd606b837509ca 0x13d45eb83791a09) (w 0x7c11b86431b66 0x8dc2028576846f 0xdd461c80d706ea 0x35e00f88e701ae)) (q (w 0x7c06b8c491171 0x11dc23c806a846f 0x159437d88e486eb 0x16b453e80df0546) (w 0x194c00382370c7e 0x8de06b801f1892 0x155c0e1867b14e5 0x27cc20b81db0a5e)))) (q (q (q (w 0x2fcc32981271752 0x31240038a7d046e 0xd0c1ba801f01ae 0x31243298007024e) (w 0xfc406b8bf3003e 0x194c00f8007024e 0x57c14e401f81ae 0x196c5d940d782c2)) (q (w 0x23143ea889a82c3 0x8de13b862e83b7 0xdd66398c311899 0xde625080d90bb9) (w 0x18dc1f0c5091611 0x44a1fac6590c72 0x2e416284c7192a 0x1c641df85e88227))) (q (q (w 0x278c4c0876b0a76 0x2b3436486c70d96 0x5044a543ff848e 0x10f42944141811e) (w 0x1a1457f8016880b 0x370c13c830d0e1e 0x2e8c4e0862b0c5a 0xc364f18537032e)) (q (w 0x188220bcc1518bd 0x13465844778aca 0x18dc18b8a1c88f3 0x73451044e58c72) (w 0x14dc2f2882d0402 0x155e25f8cf089eb 0x1d3c39686ef0985 0x18ec2ce8a1c8aef))))))) (q (q (q (q (q (q (w 0x18be5c489028bbb 0xf56263846f07a9 0x122405d809512fd 0x14341c5409588d2) (w 0x31e407284870022 0x1cc4be8cb88177 0x25fc25684690176 0xb0c15e80bb812a)) (q (w 0x2bf43118bbf0aca 0x2fa2072c4ad19fe 0x12b405d467989ce 0x39632c80e48177) (w 0x227c45a80651241 0x25f40398c7880cb 0x2084476467b92fe 0x2b5c69b82a08d8f))) (q (q (w 0x1dbe55488dc8df7 0x187c3bcc4bf11d5 0xa8e151855d0cba 0x1df619282eb15cd) (w 0x1dba3eacc0f1165 0x2c0a3ecc8eb003e 0x34a402f47e3897e 0x55c298842106d2)) (q (w 0x16e42be4369809a 0x5440c3480587da 0x20862908529103f 0x1c3a02ac05515a9) (w 0x1414243482b88c2 0x141410a87ae9067 0x15a45c748398f7a 0x210622f8b309077)))) (q (q (q (w 0x1bc44e0876d0229 0x11a454f48458dda 0x21fe33f86e090a3 0x20ee3bb84c91075) (w 0x2b6a428c4ad10a1 0x14c41f873708be 0x3c006801f0826 0x19746068c1d0bfa)) (q (w 0x346d9885104a2 0x2a844c784ed001e 0x14c2764413960a 0x1d343fd88d18e1e) (w 0x72c68b86e31722 0x117c2098acb0062 0x9441ce801f107e 0x340078db310a2))) (q (q (w 0x1cc2476ccef0e7a 0x13b4478c71904ae 0x1cec5df8a931722 0x104c3288acb11da) (w 0x2144128839d08be 0x1cf4006800f1b66 0x17f400f883f19de 0x3401b80311076)) (q (w 0x2c142524413801e 0x12cc007800d006e 0x7c420883e8ca3 0x20ee12b865104a2) (w 0x263c39b8c0309d9 0x2a8458287871502 0x1072428c00f001a 0x1bcc2fcc9dd0bf2))))) (q (q (q (q (w 0x14aa476c0c90a66 0x30cc62d862b09ce 0x111c17989cd051e 0x1c2c53f89af0f1e) (w 0x16ec2fc879d0ee2 0xffc0c988ed0e6e 0x2e443bb80c90072 0x20ec2768cc115c6)) (q (w 0x20fc22f865310a2 0x91c3288251003e 0x3400784130026 0x98c19689c687ff) (w 0x74414f82a1031a 0x17e60d886cf0de6 0xa84131826116e1 0x5e459946cf853e))) (q (q (w 0xc942d683590bce 0x1db438486430c7e 0x145436786f10dde 0x17e434c8499092e) (w 0x117c32987110e06 0x944123801f107e 0x3c20980130ca2 0xffc39e81b1001a)) (q (w 0x27240cd81d08bcf 0x2dea2fcc1b10de2 0x283427685f91786 0x6c42f380c91722) (w 0x194412882470ca6 0x104c00983ff0e7a 0x13b21ffc00d001e 0x2a044c7873715ba)))) (q (q (q (w 0x2c1455083ff0f0e 0x20fc22f800d001e 0xffe3288251003e 0x14443db89b71471) (w 0x1264397873312ce 0x1ddc39e80c9073a 0xaf42b785651596 0x20fc22f86230c3e)) (q (w 0x104e3288251003e 0x2e441638bbf017d 0xc458282770826 0x188a05fc00f001a) (w 0x1cec05f84ed0586 0x194c007800d07fe 0x2fc25f878e817f 0x2fe2fe800f001a))) (q (q (w 0xf921ffc9530bb9 0x35f2209c4590ada 0x28ba2eec0bf1572 0x1774184830b17be) (w 0x1f2439e89930d1a 0x1c4438180271542 0x20fc007800d006e 0x26043c189c1003e)) (q (w 0x35f42fe860d0f02 0xc4c55a45dd817e 0x16ec5c0812f00b2 0x16ee007800d09da) (w 0xcb419785dd1262 0x17f400f83251502 0x35f430687831382 0x121426845dd817e)))))) (q (q (q (q (q (w 0x18343c185dd09e6 0x2fc6be800f001a 0x7c41f845f0396 0x2f2c41f44858bfa) (w 0x14c05f8d7d003e 0x17762fe800f001a 0x1bfa1ffc3ff09c9 0x273c3e2812f0296)) (q (w 0x13b4007800d0b76 0x52c26884f28297 0x34242877f0bba 0x17f400f81cb001e) (w 0x2c144da414b864a 0x343c7814b04a2 0x1174649414b801e 0x2fc6be800f18e2))) (q (q (w 0x19dc39b8a9b150a 0x32d42768a1917ca 0x3c006878f0c9a 0x343c785050bfa) (w 0x14143c74485801e 0x1e3a268c00d001e 0x3400785fd0f7a 0x144c1f684d88bbb)) (q (w 0x94427783e908be 0x193c4da873914ea 0x5fc0be8671165e 0x2c141a98355048a) (w 0x20fc3888703004e 0x1e3c0a585fd003e 0x13be314800f001a 0xb0405b84c1021d)))) (q (q (q (w 0x2c2420484ef1722 0x2c1427685dd05e6 0x1e0c37e878f0062 0x4c306878d0cc2) (w 0x35f4006800f090a 0x42a277c4d1017e 0x1e3c0188b050982 0x17760bc800f001a)) (q (w 0x117c24c8b990e79 0x26d417382510f92 0x5f41498a810c9e 0x2e441668b5301da) (w 0x28c12081970bba 0xd4c1aa827b03b2 0xbcc0d2892f04fa 0xc43818b051542))) (q (q (w 0x7c41f80370e22 0x1e0c4f3878f0296 0x1e3433087811302 0x134424280130c1a) (w 0x14c05f8d7d04ee 0x17f4007800d09de 0x343c785fd0f7a 0x1e843874031801e)) (q (w 0x1cdc54089e30396 0x13a434286b90e8a 0x52c02887110c56 0x117c3818ab90612) (w 0x1e0c4e089b504a2 0x30cc05f8d7d0c1a 0x3c006878f0062 0x17f400f883f160a))))) (q (q (q (q (w 0x14649d8a608063 0x2c140c289b504a1 0x35f43068031183a 0x3c0068737017e) (w 0x2fc2e18d7c8297 0x13b20c2c00f001a 0x1a320d2c9c11262 0x8fc5178b9102fa)) (q (w 0xd4c1aa8243056e 0x39c1348325006a 0x13a427582fb034a 0x26d41288993030a) (w 0x2a8439b814b0f0e 0x1c443818027160a 0xc460e800f001a 0x26043c1801f107e))) (q (q (w 0x18343c686610f02 0x18e201ac0bf1afa 0x39e32787af07c2 0x19346578d3b1379) (w 0x1c3c12a897109c2 0x31b429b83e90326 0x183c3c4876d01ce 0x2fc6be8031183a)) (q (w 0x3c00688d113c6 0xd654080348297 0xd41498a3d0595 0xc44e081930f1e) (w 0x1c3c02984ed04aa 0x3405f814b1866 0xd64f18537001e 0x117c12889b50f1d)))) (q (q (q (w 0x343098783006a 0x20fc05f8d7d001e 0x17f401acb05003e 0x61601c84508297) (w 0x2e440d2c09113bd 0x2bfc6ac80a30e1e 0x1e3c1be828f129a 0x14d41798a2f0d0a)) (q (w 0x50c0c98199032a 0x252431684ed09ce 0x9c425862b0a6e 0x7c41f87110e06) (w 0x278c5f186070c0a 0x172430987831382 0x52c39e899b0eee 0x17f4007800d006e))) (q (q (w 0x35f40188c1d1542 0xbcc50c4027817e 0x14c0cd827b0f1e 0x32d43c740538c9a) (w 0x1dfc326805309da 0x184c3c189e7004e 0xc460e80bf1afa 0x9e2fe800f001a)) (q (w 0xc9415985bb09e5 0x17f43e4801f160a 0xdc0a5873d1542 0x2c9a029c00f001a) (w 0x181c1de8053027a 0x16c42068be30ab2 0x91c3548a7f0b5a 0x1e243b687110e06))))))))) (q (q (q (q (q (q (q (q (w 0x212c29a878d0cc2 0x1e0c4f185370332 0x4c05f8d7d0c26 0x17f43e483e9004e) (w 0xdc0a5873d1542 0xc460e800f001a 0x1aa42d882e0801b 0x3e316862b0286)) (q (w 0x17c009c1550f69 0x109413587d10412 0x9e18a86390c76 0x25a2009c0590025) (w 0x2b4402f8957012e 0x18ec212826b0026 0x23aa009c3150c72 0x4c013801f09f6))) (q (q (w 0x4e32c83150c76 0x9e25084b706e5 0x2392018cd1d0c85 0x1f9c43e40379586) (w 0x18ec2858ad080a7 0x52e1a0800c817f 0x22020aac4b319e1 0x66646a88690c4e)) (q (w 0x269a11fca5d0839 0x20cc24180a306f6 0x32128c19b0a0a 0x117c3f642e19872) (w 0xb441887fc87d3 0xb8c00644258056 0x15fa171c33f0682 0x1d644a785af031e)))) (q (q (q (w 0x63e3c489670f06 0x121605b84c11065 0x104a25bc81f0a41 0x1f7a209c4cb0076) (w 0x14844da850701c6 0x75e15b81d689a3 0x138645d825f114d 0x22fc455853310c9)) (q (w 0x103e2078a7e89db 0x32277cc211191 0x1ae035806f00da 0x1b655180990b4d) (w 0x169a037c2130345 0x148453a8637083e 0x141c2434099943a 0xec424f42138172))) (q (q (w 0x77403881de89e7 0x142e32a8c5083bf 0x22d44438a271191 0x2c40354559921a) (w 0xcf419d800c8163 0x170e4f986430b77 0xd222eecaa30c71 0x179e17782eb02ea)) (q (w 0x1b21b6c36d05d9 0x2e945dc804d0a12 0x25442e9843d1546 0xfd42668bd70c86) (w 0x69c060898e80db 0x29d41f080be8bf3 0x13d65d184f48bfb 0x43a328c56f0f4d))))) (q (q (q (q (w 0x43e26382c5016e 0x328c32b850d176d 0x2d40ab84868cef 0x121c2108488816b) (w 0xa1e3028c09050e 0xf0c367c1a70e19 0x17a42748555148e 0x14d431585ad0b62)) (q (w 0x14da379c2470d52 0x11cc03546ff906a 0x1dc63d447588ea 0x51c05e8469095a) (w 0x181421f859280ef 0x30e430e84a1094a 0x5d45ad800d0ba6 0x10fe17582ef0bce))) (q (q (w 0xd2461c861d0941 0x9c547434980e6 0x25c1768349001a 0x182c298806b071e) (w 0x10fc6cd828f08ea 0x1da013c26b0572 0x366c17582ef02ea 0x9ac01382890516)) (q (w 0x2d6c4bf80bc804f 0x8c40fa82eb066a 0x100c0f8407784d6 0x1bc298828300ba) (w 0x9ac30584a30346 0x106420140bd80ea 0x11cc238858d0b26 0x312420141758c0a)))) (q (q (q (w 0x14c4256805d03e2 0x182c05e81a300de 0x2d6c03b828f02ea 0x8c417583350472) (w 0x1be135807503ea 0x9c29684750c15 0xbba013c26b00de 0xdfc341406f84d6)) (q (w 0x10c453f40778f22 0x2f62ef8b21110e 0x5d62da842d0bc5 0x17ca0f8cb430c55) (w 0x171c00641f58cb2 0x22c05542318b8a 0x246a055c0f301ea 0x1a52079c65d0f9e))) (q (q (w 0x9cc03540f58dea 0xa9c4bc84a484e7 0x12cc1a0862317ae 0x15d2141c6530c86) (w 0x8fa153c5870772 0x73c2e189f30506 0x8fe00a8bd10966 0x1aa141cbab07e1)) (q (w 0x1341fa426d84da 0x1772026ca75017e 0x6442a242ed863a 0x54462743498e1e) (w 0x17fa0a8c41d00b6 0x142402f820d0a2e 0x18dc31c81570c3e 0x292443941578cae)))))) (q (q (q (q (q (w 0x9f4438420d9112 0x2a44683820d12b6 0xdfe161828a841b 0x2322019c0dd0065) (w 0x300c43d40dd838e 0x16544f041c79122 0x2a321dcc1570b42 0xfc624587eb1832)) (q (w 0x22e430185110ef5 0x32bc25984bf1522 0x2edc606861f0856 0x1dba201c6570772) (w 0x165425984bf01be 0x187c1dc8bb702ae 0x1aa06fc4030cae 0x195c52940a18142))) (q (q (w 0x2ffc6de814a82af 0xb24475840392e6 0xee465784cd0cae 0x195c30f862101be) (w 0x19dc50c40df82ae 0x17c441941578cae 0x1a1dcca190a0a 0x37c2ae86571b4e)) (q (w 0x21e456e888e8833 0x2b7443b442b9172 0x21ea216c88d116e 0x10fe45d889115ba) (w 0x227c4648add110d 0x15ac3b7842a88e3 0x10ae5ec841901be 0x12864b38a910d15)))) (q (q (q (w 0x117c44980531179 0x14e3a689e70942 0x21f4438845f0e25 0x55c029839d0dc6) (w 0x37c2b584190856 0x22a422f8adc80a7 0x14c44488731142 0x55c06f84190ad6)) (q (w 0x117c43f40538856 0x15ac02988fb1a0e 0x2a4406f855d0832 0x23ba029c42b02ae) (w 0x2244453887b1372 0x15742b580531176 0x14e215815701be 0x233c520845f1709))) (q (q (w 0x55c5488053119a 0x15a42ae856b0856 0x14e2029c41901be 0x1b8c0cd81d30782) (w 0x272437689e30362 0x221c215c6f112ce 0x128639480df0ad6 0x236c250884b10e5)) (q (w 0x15ac2b480530e52 0x227c37689e301be 0x23aa250c0530e52 0x14c394855902ae) (w 0x128406f856b0aba 0x15740298729121a 0x117c481405381be 0x117c45444a191f2))))) (q (q (q (q (w 0x1d5447d44a3914e 0x233c43e88631152 0x224228bc60108be 0x22ec513842b196a) (w 0x2334453887b11de 0x10ac65a80ba8857 0x15ac0ab84190a2e 0x195c06f85690aba)) (q (w 0x12242868b0e8177 0x25fc53280f7090e 0x131c06f86570c46 0x23ec24886bc8a2f) (w 0x14c43e88931152 0x145c21587fb08be 0x157432b80bb098e 0x37c2b4856b0082))) (q (q (w 0x14e0ab845d0832 0x117443d82511121 0x94444940bb8c02 0x15ac05d845f10fa) (w 0x180422e841901be 0x2ee32b8cb5097e 0x28643058a9b1831 0x55c311897f054a)) (q (w 0x15a457689e9012a 0x12b422e865701be 0x23aa029c0530176 0x1064029876f0e52) (w 0x15ac5ec847080a7 0x2ee544805301be 0x14c2b58a890859 0x55e5ec80df0ad2)))) (q (q (q (w 0x10fc37087ed1a0d 0x2a444bb85ad0cfe 0x14c06f855d0ad6 0x25cc0a540538e52) (w 0x37c32b8dbd0bda 0x2a2402940df8176 0x2ec0ab8bd901be 0x2ee07d82b080a7)) (q (w 0x170a06fc3ed1289 0x175400640fb8c96 0x1cc41041578ba6 0x61a152c3b70876) (w 0x21c20a8c41d02a2 0x61e44c8c5919aa 0x544158c1710839 0x101421e84b682a3))) (q (q (w 0x107601289208833 0x554029823f0ae9 0x107444341558cb2 0x22ba20ec89f047f) (w 0x246a215c05303ea 0x192c4db442d8ca6 0x1d3448d895b0a82 0x95c38781b10dda)) (q (w 0x10f602988991102 0x11da21fc33d0019 0x19641a34471858e 0x124600f88ea88ef) (w 0xaf4219447788ee 0x131c1638432896f 0x1f8c2788d988867 0x2484427862c8a2f))))))) (q (q (q (q (q (q (w 0x40e081853a8ab3 0x14ee24884bf0c49 0x14ec16382c30a2d 0x11dc2d183450922) (w 0x2d3c45744918922 0x304428d8a4c8a2f 0x187a28dc2c50976 0x14ee25d842d885a)) (q (w 0x28344618c031131 0x12ec48d864b01f6 0x3ee29d85651102 0x1ba44c385c31185) (w 0x22640cd884b0e92 0x220448d84bb141a 0x3ec48c853b0aca 0x293a07dc91b0ca6))) (q (q (w 0x145a25dc30704ae 0x226449887990be6 0x23cc22f84cd141a 0x7c47e865301f6) (w 0x14ee12b8b308a2f 0x22bc29d8cc11131 0x23cc00f88fd08be 0x3ec32984711102)) (q (w 0x3ec149842a81f7 0x320207dc5171232 0x10ae12b819b0cfe 0x13fc47e845f0a75) (w 0x3ee07d891a88e3 0x13fe31d850f15a1 0xc5c4a98a6d0c6d 0x133c506450f89fe)))) (q (q (q (w 0x11c41e645178cb2 0x189c0cc8ae1115e 0x3ac28b88990cb2 0x66648c83bd01f6) (w 0x3dc2a283931375 0x239413f8c970e9a 0x31d41bd843d08ba 0x22bc12b81b10336)) (q (w 0x3ec4838ae10c46 0xf644408277099e 0x196448c819911e6 0x196442340f79232) (w 0x66447980f71132 0x33041e640f79232 0x260a0ccc0fb1236 0x66648d8199057e))) (q (q (w 0x2fca13fccc11235 0x6660cc891b0672 0x2dec37689e71879 0x6c413f8899060e) (w 0x3ec4838199115e 0x246c53480f71102 0x6c40e940f787ae 0x74e12b8afa8333)) (q (w 0x2c8c40b87eb0b15 0xafe05b8d0a84ff 0x5bc1ea8ce101d1 0x43c16284c7149a) (w 0x11a428d884681d3 0x15d2087c0410ff6 0x260a07bc0f701f6 0x246c07b80fb858e))))) (q (q (q (q (w 0x21ba07bc4cd085a 0x132460040f381e6 0x206c412806a82df 0xcf419d82e0879b) (w 0x22ea1eac65317e6 0x229c47b88ef0e0a 0xd0417043d791e6 0x2abc49042e1986e)) (q (w 0x193c20c8bd687b3 0xe9c25c84a4885b 0x4c60088130887b 0x1aa008c011025d) (w 0x25c035412f84e2 0x9c6237806a812f 0x1aa04fc09f00d5 0x2b4035412b8256))) (q (q (w 0x2be057806a815b 0x1aa070c0e100d5 0x4840354125824a 0x1ae059806a8243) (w 0x1eb2059c46d04e1 0x9a40eb42718ba2 0x11be00f880883af 0x13ca0b0c50502c1)) (q (w 0x640a0447188e6 0x50623083d08033 0x2bda024c04909e9 0x10ec53243d1896a) (w 0x152c1b9443b849e 0x11ce297838e86e7 0x14dc29a819700ed 0x131e36281b88973)))) (q (q (q (w 0x133e54c84bf1171 0x13ce32782e10c85 0x13d61a085cd18d1 0x166a28bc47507a1) (w 0x2cb405f863702a6 0x14ee28288b88a37 0x149a2aec64f0c6e 0x165620f858d974a)) (q (w 0xb9c31d8b091982 0x193c2ae8aa30a76 0x13c32142e780a6 0x1e82027cbab13e6) (w 0x253410082470d6e 0x14d4131837d135e 0x278c3b686611142 0x1e0c3c4878d009e))) (q (q (w 0x24943068d47031a 0x200454488c30cce 0x22f422f864f0f86 0x231445b88bb003e) (w 0x22e43de82f305ce 0xc412785268403 0x1dd229dcd47009e 0x53c29d855d8806)) (q (w 0x20e41008a9b063e 0x117c45c85050f7a 0x7c45e864f1176 0x22e2100c2e7118a) (w 0x100c29dcc43136a 0x100e32781cf17a2 0x30d421684a91171 0x14ec0278c570682)))))) (q (q (q (q (q (w 0x18fc0e78bd10806 0x80610081cf8c9e 0x1572125c56d0495 0x117c462864f1512) (w 0x7f2201c01f117a 0x15fc2f2844f126a 0x10343ac876d100a 0x2aec3c18789031e)) (q (w 0x16bc4628d270c1e 0x63e45f88c11186 0x22f41de864f024e 0x73c45d8403003e) (w 0x22e2093c2e70402 0xd0c0b88a67097a 0x63c327804f0c86 0x100c1de801f117a))) (q (q (w 0xb9c10081cf1176 0x16b455d404f824e 0x2314461864f0c7e 0x22ec201804f088e) (w 0x22ea027c2e7039e 0x217404a88a10aee 0x12fc5fc8c85057a 0x20bc45b88b90ca6)) (q (w 0xdec46482770f86 0x24c43cc87430a6a 0x49e45f88c71186 0x49c3298cff1171) (w 0x231c464802510ea 0x93c0398d54824f 0x3ee07d88c8831f 0x29d20e7c6531909)))) (q (q (q (w 0x21d4215888b07c2 0x2fc450856f05e6 0x132402784f30c3e 0x2d4c4a541fd8c96) (w 0x278c4f387a50502 0x264c06384508503 0x117c38d872b0932 0x2eec14042e7873a)) (q (w 0x29d2140c9e31292 0x2d321f0c4ff08f2 0x10ac4d284e708ba 0x7f2201cd5d0976) (w 0x14c12881cf08ba 0x31144508403118e 0x3304576888b1522 0x232432984bf10ea))) (q (q (w 0x211437d41fd9172 0x2bac5f985b5064a 0x230c2ba83bd079e 0x12fc27e86530f86) (w 0x23240fe89cd118e 0x21d445081b11172 0x30c465c4251917e 0x22821e7c653136a)) (q (w 0x32cc32388b71a2e 0x9444f4888a8807 0x273432984bf024e 0x2282128c8b91192) (w 0x345c321863f09ea 0x9446598403116e 0x22e445f83cf1176 0x2174464865310ea))))) (q (q (q (q (w 0xb0c54841fd83fa 0x1904192895d17f2 0x259c288820f0b5a 0xe7424c872f0e66) (w 0x22f445d8d3708be 0x3ec42e88bf003e 0x7f467f88b71142 0x222a07dc8b91192)) (q (w 0x12b409386230586 0x7f445c80fb01ca 0x133a072c8c90ca6 0x7f446480e50ad6) (w 0x22e446481fd051a 0x3ee1708bf281cb 0x9446381551191 0xf1a093c8751116))) (q (q (w 0x23220aac1d5141e 0x9b430541fd8ca6 0x9465258748841f 0x232400f88411179) (w 0x187c2b288751176 0x222c07288b9097e 0x159400a81271522 0x39445c84bf0c3e)) (q (w 0xa3620d843a824f 0xb8625f8be90a42 0x28c22383cb01e1 0xf1e01c84870a42) (w 0x11b41c5841b0a41 0x210a1e3c37b078e 0x3c429086a7088e 0x34dc1e3848d0146)))) (q (q (q (w 0x43c42e803905c2 0x22dc2b28875024e 0x230c27380150c3e 0x39445c84bf131a) (w 0x231a093c1fd1142 0x273445c42e1804a 0x12dc43a888b05c2 0x39445c84bf024e)) (q (w 0xf1c0fe89e8878f 0x49e45c84bf024e 0x1aa0fec0b30905 0xf2e30583c78a5e) (w 0x2cc24483cf84d2 0x3442201c4bf01ca 0x844089805f0cb2 0x2bb415f8ba10082))) (q (q (w 0xae43f882690866 0x8445fb81a28227 0xae469982690516 0x2a945d38a1a8347) (w 0x34cc10887f30aca 0xfc15182690516 0x39415c87f10226 0xa2c23d83ce8517)) (q (w 0x2322145c0e50806 0x5f41ac440397f2 0x194c322442b865e 0x10ee2d6832515ce) (w 0x1146093840d1251 0xe449581ad0e19 0x90c2288a470d06 0x2dcc218842b0876)))))))) (q (q (q (q (q (q (w 0x1db43308dd514fe 0x1e6c3cf87430d96 0x20bc400862b0f32 0x217445081270f86) (w 0x231c43a88c3048e 0xa8c20182c30516 0x43a121c9cd01ca 0xa2c12184330fde)) (q (w 0x49c25d424381ca 0x39453e82008517 0x222c14588c71192 0x39421988750486) (w 0x12ec46342019142 0xa8e32c8ae48517 0x228414580e50402 0x21d4121888b024e))) (q (q (w 0xb82100c0e50866 0x2bb444588750cb2 0x90c07284330402 0x1f3c15188b68403) (w 0x217407280531186 0x231a100c6d10402 0x222c093820105a2 0x8dc46342018486)) (q (w 0x2734121888b024e 0x311443a82010f3e 0x12fc2d541278486 0x39607281270aca) (w 0x22e2093c4bf1319 0x196400a40e581ca 0x14dc13c862c802b 0x8064f189c10e1e)))) (q (q (q (w 0xe2a11bc4c10919 0xecc24f42438842 0x5cc00842798952 0xec409741739aa6) (w 0xa8e23a849e8517 0x156a168c45b0a41 0x129c07082a90a5e 0xb866378bb281c3)) (q (w 0x100e22b84210a41 0x127a219c2b7173d 0x89429f443b9862 0x17dc00644518a8a) (w 0x31c24b44578956 0x19e222dc45f0a2a 0x270429a862b06f6 0x10fc321447993c6))) (q (q (w 0x11ee2b289f6887f 0x12b6264856f09f9 0x22b225dc6530b85 0x133e469886717ba) (w 0x238a27ac09f0cc5 0xf5425f806780ce 0x34329863f0b9a 0x12cc5f9833d0676)) (q (w 0x23ca288c4c90976 0x1354315453b96f2 0x232c1ce84990d8e 0x23843ac84cf142e) (w 0x1a6446e89c10a76 0x126c288874d0ea6 0x1f6426484cd003e 0xce425d84b3097e))))) (q (q (q (q (w 0x194c31f85cd07aa 0x2fcc19e833b001a 0x133e25f88dc8937 0x323445245118966) (w 0x4c44788e11196 0x1f64264851111d2 0x16b419c84b3097e 0x126c5f986530c7e)) (q (w 0x534465449b8976 0x194c25f84c90e9a 0x394452825f0e1e 0x12cc25f87d90936) (w 0x1c3c37684ec829b 0x13340a688ab04be 0x126c07284bf0fb2 0x312c474414d8966))) (q (q (w 0x1d3403344bb81ca 0x12fc2648c510976 0x194c07d849b0966 0x53419f8341001a) (w 0x9641f4406797e6 0x238446588df111e 0x132400f82a707d3 0x14c24d80e5097e)) (q (w 0x194c033863f0b5a 0x1b41f442a7829a 0x16b415382bd0c42 0x53403380530c7e) (w 0x12fc2648653003e 0x12cc267849b01ca 0x1b612f895c80cf 0x217c452825f1725)))) (q (q (q (w 0x19c3ec828311ba 0x2fcc192849b01ca 0x194c25984bf099a 0x542ce85da80cf) (w 0x330431f81510132 0x27a401883f500a6 0x4e009865300ce 0x61a00ac8111201)) (q (w 0x24c46a44031967a 0x19fc39f87930a6e 0x117c00a887c829b 0xc444e4015829a) (w 0x216200ac0150063 0xd4c123887300da 0x1e7c37786611852 0xf5c3a282fb0f32))) (q (q (w 0x1b60728a690c52 0xdd20a6c45f1725 0x188a0c3c65308ea 0x114c202882101f2) (w 0x30bc033865300e6 0xa0e11c8d4081f3 0x71c00a82590061 0x3e41418642802b)) (q (w 0x3472018cc2f0ca6 0x39461a801513d2 0x242c4148884802b 0x35742d240f99166) (w 0x3e403687dd01ee 0xd0c0b88529088e 0x7c072801501f6 0x2fcc11c81870b5a)))))) (q (q (q (q (q (w 0x12b45718021185e 0x33ea00ac65300ce 0x1f741ef837b1252 0x1484410810509ce) (w 0xcf422984050886 0x16b400a83390bd6 0x843118bf3185e 0x19c256865315c6)) (q (w 0x182c12a8b6a802b 0xf7c65f8c1b06f6 0x14840828a1d0a12 0x25e43ec8453080a) (w 0xcf44e68c350592 0x61c00f83d50672 0x194c57180210c46 0x540098067095a))) (q (q (w 0x1b65f98c2f0472 0x36bc68e85f30859 0x3de0338653186a 0x19fc37686e10419) (w 0x42c0518a910e1e 0x14a428283db0fb2 0xb2417981710306 0x3dc07d80bf0686)) (q (w 0x12b400a801300da 0x13f4311802115c6 0xc40c380670ca6 0x30bc5f98239064a) (w 0x54403984188027 0x19c0098c2f039e 0x32b400640158ca6 0x8e400a85cd0bde)))) (q (q (q (w 0x19c32984fd0c86 0x1cc1584015985e 0x17642eb8bf3001a 0x19c32980150b92) (w 0xe92009c013185e 0x2d7c50140158b6e 0x19e01288868063 0x28c29a837b192d)) (q (w 0x1e64406874311d6 0x95c49083071262 0x4c44f83d1116a 0xa345f4406d88ea) (w 0x2cb428280ff0a56 0x23aa07bc6590966 0x188c07b80f98026 0x1b6259806d0cb2))) (q (q (w 0x248445a8bc1110d 0x140c5878cb881ef 0x3e42348c1119c2 0x1b6259806d0ec2) (w 0x84c4bf83011771 0x140c20d84b308d2 0x83a07dc06d161e 0x41623480ff8762)) (q (w 0x8f445a80551241 0x68407281c903b2 0xdcc08285751a36 0xfc63d807300e2) (w 0x31bc32c80130c36 0x15625984690426 0x353467981bd12f5 0xf3c2ba410584d2))))) (q (q (q (q (w 0x31bc02a8c2b020a 0x186c07d84890906 0x12cc234806d007e 0x3ee07b891a80ab) (w 0x140c1c5806b0911 0x416259847108d2 0x11c4082806b1655 0x19ec59541058966)) (q (w 0x26a43a5415197d2 0x60e00984b31402 0x35a40c18c09004d 0x26a408281510a06) (w 0x1b400980551402 0x11a462686590966 0x32e42a580fe80ab 0x2bf431182c30aea))) (q (q (w 0x15623484b300aa 0x32e41b3838f12fd 0x122207fcbe91656 0x25fc65c8b4b1672) (w 0x15407f85030a0e 0x3fe234806d0966 0x2f5a082c64f0b85 0x2b7c2ad41518b5a)) (q (w 0x31220c1c5ad0bc2 0x159c4fb418799ea 0x144c28a8690837b 0x7263048482838f) (w 0x3920e7c65907fd 0x124423b8c4901f6 0x11dc2d18345003e 0x34cc05983ce83b3)))) (w 0x212c0c9889f0572 0x1e6447587430a6e 0x159444389210c56 0x83648d8377121a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(3,136904634491092),(4,9445872493556225515707),(5,7932955736791659724959),(6,13825851550),(7,4338012231458949414606538594071917519848914948),(8,981891931754954907),(9,2089209),(10,118478899786350502980222982),(11,28110846062271158846357508),(12,1541626556400713137611967782060038),(15,2089179),(16,140754200436937),(17,10330568524683647590420),(18,8389042217),(19,616565171888968467605315977368),(24,4169446102449175207977),(25,106664910119063),(26,1148531166355374183),(27,1080992567657357415),(30,11275534473),(31,13423018121),(32,13423149193),(36,7464808181607998797261232524099588),(37,15089778950057228369924),(38,1153060609539793077),(39,1148557008905388090),(40,4464575984433589985302),(41,16980582641),(42,9187559530829721436341),(43,188186834760201105790816354310),(47,13691617436),(49,14942214005766452543494),(50,11364338402261116289044),(51,139649252040757),(52,1878102211831414909),(53,117111008960661),(54,1121528263040630937),(55,846779546430947482),(59,7971157823259966379557825250639876),(60,1612428867082706982),(61,855784546662342809),(65,13356496669332036206634),(66,20770769650273719131777556246398287876),(67,77380144857964063808143528),(68,878300893853974677),(73,126033542186047456325828627),(74,75263602232841539679584408),(75,13020389525),(76,9445872508400907493548),(77,1135006073419169913),(78,1044962122311262374),(79,14161559707),(80,7748506307152592421012),(85,84634990209957504590487560),(86,106664775852181),(87,117111008731285),(88,117111008764053),(89,1745107),(90,7969952822024561991833),(93,65591236305604590248927385),(94,1657464312124285007),(95,140754468823228),(105,10256777031044749778962),(106,118210520359063),(107,1396146124410331167),(110,139650460450867),(111,17780270328602092265278209970992627716),(112,71939609631221871602557111),(114,16711630906),(115,140204713017525),(116,75263491466791661065150600),(121,732938186112922831984206880804),(122,391858252256002070),(123,9372080996617382928443),(124,2040020),(125,9372081028504160108603),(126,77077654923438652522873004),(127,1121528263040737480),(128,11437373169107428753433),(129,68724040630308),(130,140204712976571),(132,170428262178838),(135,75263491484806059574755481),(136,9408920470160737034395),(137,75264155626141707432009881),(138,940945655644488522878473805828),(144,106665178538139),(146,106665178554523),(147,136905372786901),(149,120409543893147),(150,17114734823),(151,13020618931),(152,981891933634019483),(155,1657386792460353583),(156,1612350795918270511),(158,175926021586973),(159,93701122929993593388204094),(160,6287802019077309707205707575721988),(162,13209003790334295916614),(165,1148531167496429742),(166,3357699268671271485465),(168,17114833007),(170,54504352009753514187682455020829483016),(171,140203773485214),(176,139104395894985),(178,12617996332616565383199),(179,3416132),(181,130869688371029469389119510),(182,1080966173539901552),(183,9187523497633850622088),(185,119857237680279),(186,1657521483037859919),(192,1297054836638056472),(193,6004165239290658519022913353752584),(194,446469076174420962374633225212215601266694),(195,1121520566727565490),(199,5192891136252574624671380773470357),(204,10920936392637800587272),(207,10773132750418941878306),(209,9187518998980817494164),(210,36572699497683416791547923),(213,2089281327771039405301756061679620),(218,1612347497383387183),(219,10846928735012546469922),(220,10847144907794660253730),(221,732949363068065809792615391240),(222,8781690634857973473449),(225,100067236446375),(226,126455515512999),(227,119687161433097691044380678),(228,990910679573102771),(231,139104932946107),(233,126038486647647107031670825),(235,968378385771700377),(236,9187559541276424233142),(237,9150422829055064604692),(238,72544109294885952004866184),(239,594283460734921598935651106952),(240,72846340749793457857699976),(247,8744752085973725454484),(248,4612109407376003186762),(250,139104932520089),(254,120960776315076),(256,229256563671093),(258,7527113854721228750996),(262,5152356036371811881477615886655580),(265,972894631594729629),(269,233653805047855),(270,1333126515751460872),(271,1342104577746755623),(272,140754603040999),(273,175925887361063),(276,126941269622481847776002086),(278,76473265944734366996922555),(280,132507192090782),(282,93701048998870216717279254),(283,990909029164458132),(285,136903896244424),(287,139654889537589),(289,121509458256066),(292,11216124826914795126824),(293,77380661380295731948413097),(294,108208158978402740492623910),(295,1080978823360118984),(296,1607811458002092040),(297,226507784683580),(310,13020602547),(312,1148547663124029642),(313,13020651699),(314,66525956857909),(316,1040449725718479055),(319,623994324130717185556929380549),(320,4649875527207517931589542369843644045973307396),(322,9445872497405590020283),(323,68614510215940685220487349),(325,1040449724778733747),(326,72543519138708624909074629),(328,6936804533563641110676),(337,14497276102),(338,77379738930497657605996696),(343,1121513418693976233),(351,959367338091905177),(357,614082641722238621718240624804),(360,9445705859820995256514),(367,11584834533905645518874),(368,1153054010053828780),(369,77077581330124838779936937),(371,566248469837696112585378001374178724347910),(374,9445872508402115453085),(383,136903896244420),(390,15385147536565319286788),(391,2515206976177037316018260806860804),(397,4706088548777537578829441123369096),(401,140754200363209),(409,14905252970223303507998),(419,140754468692181),(420,15386196902770717016099),(423,4169446102449175216201),(433,3448868),(434,15532527845919515246659),(436,1058467421688979645),(438,70729097265501269090730138),(439,963883583579685063),(443,1144042955796766823),(444,7969961829224957722777),(447,9187325324955051434132),(449,1459208065542299714),(453,112163609419970),(454,855786745685713044),(456,1116992771199557683),(461,1612349146651025481),(465,5503336484),(469,127008023134409),(474,15680867501711886876782),(475,1035941177416278210),(476,9445872508950663569618),(477,1035952723227951303),(482,11807303349947760787501),(483,1040456322788008085),(484,13209309970786117189679),(485,8523355144235311841429),(486,1058470171541676210),(489,13577614378549717614644),(492,138551216799855),(494,68724980146226),(496,1153060608600088757),(504,39382842032666868970542721960554954900),(505,57495804275338517997267879484906291226),(511,140754468823227),(513,1153054010255188165),(517,178125917454405),(519,1657386791521067049),(521,1085478024403820697),(523,71032730740510171787002023),(526,139654889636008),(530,170436516552711),(531,1080980470882435182),(533,1441182120549802009),(535,202317723590735),(537,7859159752747676745881),(538,1540292101295194191),(540,463915845555773481),(541,9445881502405955829911),(542,968387732828266646),(543,1153061706165346478),(544,140203504623791),(551,1513254010252525640),(552,196819494158383),(555,7933059333877948334233),(557,1540281106178498585),(567,1148536116775182519),(569,127008827957397),(570,1761491),(572,1878137948241305725),(573,9187550532427431993513),(574,66527836299302),(576,68724980097074),(578,1139527817807437977),(583,990910129817165977),(584,1121528264315855017),(585,208921437880445),(592,139652608213075),(593,981902378725433398),(597,118211795869897),(599,1612350795918204966),(603,1121523315305275561),(604,7971868403562968216850007182065668),(609,487341180215430467547065320298431920603140),(611,14905428604010761609250),(616,77379222417167141540651160),(621,1657386792661917769),(624,963872587053187123),(626,140754468831419),(631,139650460000377),(633,140204713009335),(634,1053968769662468251),(635,1044962122311262411),(639,1153060608600088764),(640,1121515067961434281),(645,17114734799),(647,1153060608600088763),(651,14429905049),(653,9445872505652397138133),(665,1396163717200535577),(673,1387141124380139545),(676,116560715817081),(683,139104932921557),(684,139654888652836),(688,5111756551216446610158013136617644),(699,8539174248719281661762457749815300),(705,563012082740985903),(707,1153058409375260853),(708,8389165115),(710,9445881504604508881048),(714,77380661362287930776977560),(716,132507057873052),(717,139104127639708),(721,138554573168874),(724,896358657364113138935675584546),(733,140201558532283),(741,77380144830941916288123055),(755,76773726363573865208463530),(761,140754199961753),(762,13577938677308997992558),(764,1121496924676218903),(765,9445818463005819003055),(766,140754468823221),(769,28991701042),(780,136904768413849),(791,1896155095730151474),(793,1441220607819104301),(808,139104932667561),(816,3547457),(818,1441185969645805593),(819,991268),(820,14647012050793696116740),(821,14794586003383372529668),(822,14942159955973048942596),(823,77077839584549566758142111),(824,14794631044877875544068),(825,15089787958356128956422),(826,563012083211010128),(830,17181958255),(831,27716632626),(832,878301993499820183),(833,14499483139698522718212),(834,14610163604140780027908),(835,14794640053176776130566),(836,14942204997467551956996),(838,14351918195407746891782),(839,196828622020711),(840,14610172612439680614406),(841,28253503538),(843,118210788769875),(845,175926021562405),(846,3252501),(849,11584825526704914251795),(850,3449113),(852,202317723713577),(853,31133049957880832020783129),(855,3547451),(860,3252517),(863,3186983),(865,3252519),(869,3449129),(870,12617996332616565317657),(871,1333157306506223624),(873,3186987),(874,435579043755315770397467999636953747382290),(876,3383643),(877,14462490573459618586658),(879,3285297),(881,1612345296145539113),(882,3449141),(884,3547445),(885,3088727),(887,3449143),(889,34714767708336750579346995862575158112743128899612),(891,3383611),(892,3416379),(893,93699647064350406463643686),(894,3416411),(895,62125158744100),(896,8523368657784919146649),(902,1333127614860410888),(903,27985068082),(906,3252549),(907,3318085),(908,12617964804669589348377),(910,28186746972),(911,3025536276505158893588),(918,3449175),(920,23019012146),(922,1338772745269375909803418336673796),(928,227054654513205),(929,3449189),(930,25502392379),(931,972895730502377651),(935,3449191),(936,93699684065950233237274662),(938,31133049917338539434254361),(939,3383659),(940,3416427),(941,102266662002809),(942,3481963),(947,199023081144427),(950,3481969),(953,1414164371814653978),(956,17047691481),(958,9371792766241902772287),(962,1612349146650828835),(968,14499438098204019703812),(970,68723637977136),(971,17113669695),(976,13135396861812385611816),(977,3088681),(978,23891124265),(980,1071985919098699949),(981,3088713),(983,140204713017564),(984,918837140468826260),(985,1396148323769294870),(987,1612349146651091017),(988,64684541936387269961408664),(990,140204712829116),(992,1657386792460804144),(995,495452589698654276),(996,1148547113099509926),(998,544968543952085028),(999,10920981438528873594905),(1002,1135009372893061174),(1003,139104396083413),(1004,14363033683),(1005,11806479219253901189161),(1009,136903896244372),(1011,169328750534697),(1013,130305551278274),(1019,828761849185239188),(1023,1387177408666705961),(1025,76171182144862937689981130),(1026,1630361895893164111),(1030,562982942327324692),(1034,614090803816416128959495078054),(1035,76171182144862936817508547),(1040,1153040265822584984),(1042,129206912049330),(1043,274854729019061305799199555590),(1045,229254013411378),(1046,23891075107),(1048,1396146124611698710),(1049,1139529467276443796),(1051,9335020892327054221465),(1052,140204712829101),(1054,7859159751647963676825),(1061,23891189801),(1065,6678523088336269287572),(1067,7859128224800700661913),(1144,3210102802481504755737),(1169,1071986469458452675),(1170,8120844338),(1171,2089281327771555914135819929124868),(1172,8389361732),(1173,14462598659850004201478),(1174,1582191371073917402547305542893572),(1176,25502392373),(1179,66527366266918),(1180,140754602647735),(1182,2916517),(1183,3383607),(1184,3088695),(1185,76171477256712379035877500),(1187,1477228511432826888),(1188,23891386441),(1190,14351864145614343290884),(1191,1612350796187099174),(1193,1139541013624758459),(1196,129208120131762),(1198,11437373172956055093273),(1199,3481957),(1202,140203705983135),(1203,3481959),(1207,9371783757939310239764),(1209,140204713058511),(1213,968391030155362462),(1214,1035941177416278213),(1216,3383639),(1218,3383655),(1220,2916549),(1221,136905372663977),(1224,1613945),(1225,1540287703517159503),(1226,990910679573217401),(1228,1148521271623344282),(1230,76775645036653104183443577),(1231,3088753),(1234,306277763701448740),(1236,1121523865061073065),(1238,11584834533905645584426),(1239,111232982473814758109184048),(1241,2547833),(1242,14430150806),(1246,139104396091548),(1247,1153061708514156719),(1248,3416445),(1249,1153061708514517182),(1250,8117540287063797637315),(1252,3481897),(1253,7969961830872681660574),(1254,16980582613),(1256,855787295844245658),(1257,1121515067961417897),(1258,17114734827),(1259,2629753),(1260,3449209),(1261,8117540287063797637321),(1262,3514649),(1263,4464440851152175808532),(1265,3416421),(1266,1607825203843858440),(1267,3416373),(1268,1153058408301519029),(1270,972894631594459229),(1272,1040432131384615062),(1273,140754603008207),(1274,2924841),(1277,13209012797537443446854),(1278,2916357),(1279,27986124850),(1280,1121523865061089461),(1281,13208377722364716834889),(1284,828762948696719399),(1285,14020088490508136546308),(1288,3481929),(1289,10330505466592283009044),(1290,1148520721666203814),(1292,1153060609002741948),(1293,70126220762173494508462216),(1294,16980353196),(1295,76170481055971205122007193),(1296,1541591888941272553707278082113540),(1298,8389599324),(1299,1396172513293557801),(1300,846820508001935232743575797814),(1301,8389599285),(1302,991300),(1303,14315015698961427202052),(1304,1441184320042999840),(1305,169328750534692),(1306,1387141674270367780),(1307,124259244089522),(1308,1396149973036736534),(1309,1396163716932083743),(1311,990909030103941241),(1314,1414163272303042586),(1315,107597386669564494705139740),(1320,33618507613225017479224233736771504560341063434246),(1322,12617996334815924117529),(1323,140203705983159),(1324,563010433741979690),(1325,127008023158985),(1328,12618036865013211799574),(1329,1387177408398270500),(1330,118761685950662),(1333,14832083065),(1334,139103053717676),(1336,1396148323769171990),(1339,140754603090151),(1340,140204713058535),(1341,124258908332215),(1343,202317723467817),(1345,594281949503896141948328550454),(1346,1139543212782231701),(1348,16980517045),(1349,306267317199994888),(1352,102266796671027),(1354,170428262178854),(1355,1053944575775555645),(1357,112712626946228),(1358,12617996332616565530703),(1361,131957302050973),(1362,1040435979809628329),(1363,563012083210747952),(1366,1139515171880214698),(1367,17114316911),(1368,140203505017022),(1369,1414162722144378906),(1372,8389599292),(1373,66528037683280),(1374,1540282755714834502),(1375,17114734830),(1376,24361189426),(1378,117661971996755),(1379,138552223965364),(1383,12617996332615760011289),(1387,1396149973305188390),(1388,1540282755714834454),(1390,45083936596009),(1395,139650460467263),(1396,15121510078609214046209153087049875460),(1397,508967237945057321),(1399,1441214007326769193),(1400,1657386792661942313),(1401,15121652085187000624538223610226065412),(1402,229254281846834),(1404,118211795673241),(1407,14647124667723489001476),(1411,10920801280799883444249),(1412,139101912670389),(1413,196825936937063),(1414,98966449619093),(1416,208915598368821),(1417,1540282755446251587),(1418,972894630654935123),(1419,8117535783464169840788),(1420,990910129817329860),(1421,9150409311109021220904),(1422,1540282755446284355),(1424,1657464316956573806),(1425,13624737989),(1426,11584834534455803854867),(1428,188022327492615),(1429,120960709206164),(1430,139102651064468),(1431,2292105426830165765949484571869188),(1434,995412629060624578),(1435,117661368910023),(1438,8855491124149307170868),(1439,1441214007326769199),(1440,68723436609562),(1443,121510330073178),(1444,139104395952316),(1446,990910679573217349),(1447,231452701024309),(1448,1139539913106489500),(1449,1387141674135920659),(1450,9187518980837935972488),(1452,1396146124410445846),(1453,100065961246871),(1454,140203236384958),(1456,990910129817403588),(1457,120960709206212),(1458,1513254010252492869),(1459,229253677752355),(1460,231452701007907),(1461,5503483954),(1463,1153051811500458189),(1465,1441220603456757785),(1467,1603402428120211666),(1469,1396149973036736550),(1470,1135009372893577279),(1472,8633932013241554550938),(1473,8744603470484557111450),(1475,208922041360444),(1476,231453305266226),(1477,1612349146651091011),(1478,9445818454210262933664),(1481,3210102798083458220057),(1482,369327608728797206),(1483,8043739782374401204373),(1484,2089303612203088261587729672962052),(1485,14430150854),(1486,3800421137436423536662),(1488,9187437918794227794073),(1489,23891189805),(1491,131954214576300),(1494,1121514518205628585),(1496,1139513522209980564),(1497,1153054010523689161),(1498,9445872506752915439797),(1501,195717969240100),(1502,1333127614860410916),(1508,208919693000829),(1509,66526561099826),(1510,169328347856941),(1511,68727597391925),(1512,17114833086),(1513,17114832959),(1515,17114833134),(1516,16980517051),(1517,544996034964021289),(1519,208915598630989),(1520,119988322814695694584037380),(1526,136901614280841),(1527,9408807852129016660127),(1528,140203907727550),(1531,1121523315305259177),(1533,76171182126819398229393511),(1534,140204713033918),(1535,140204713058494),(1538,162730741145638),(1539,8744675526429528965284),(1540,112162871140533),(1541,954870333856481429),(1544,8117540287063797440665),(1545,124258908332213),(1546,102266125508775),(1547,130307363242181),(1548,124808261599429),(1551,3416261),(1552,8389599291),(1553,8389599277),(1554,202317723713581),(1555,202317723713583),(1557,972895731106373791),(1565,855784546662473897),(1567,93701049016916508178088039),(1571,68725651423282),(1576,140754603090127),(1577,9445881516149314109622),(1578,66525956890679),(1579,1153061706769293465),(1581,88521290481813),(1582,140203236245679),(1585,119860459299015),(1586,105015844110507),(1591,14832804012),(1592,8117526774615245340820),(1597,65289927178883674611581077),(1601,1135028614817333413),(1603,1035930177266196582),(1607,17114734782),(1609,66525956890677),(1614,14295916630),(1615,9445881522748665798843),(1616,1148557009375371451),(1617,139101912670395),(1619,140204713017557),(1621,136902688022697),(1627,1121513418693992617),(1628,136903627808966),(1629,8781708649256550088871),(1630,8781708641010212880551),(1635,9371819791138403156116),(1636,8818584116956870533279),(1637,1148549312122437783),(1638,9408879910273146044591),(1639,959382180894810260),(1640,103914654646424),(1641,1040449724778659998),(1643,5030532812734094830307495147503768),(1644,9408915964910835785879),(1646,140203705950367),(1647,1148557009375371445),(1648,968391031027835033),(1649,140203236221103),(1650,1040449724778717363),(1651,1022418282630906004),(1652,544758000333977082968624504882),(1653,1612347497383321638),(1654,1612347497383321641),(1656,139104932921560),(1660,846777347407683748),(1664,13209012797539591192614),(1665,1711499812279394416),(1671,41210936227062727977212859578256916574),(1672,138552223965370),(1675,3800421132487614603289),(1679,1071985917353828522),(1680,6936791021115222990996),(1687,14020660539477282160760),(1692,824258248953856148),(1697,767598994579597709721581092926),(1701,983013855466622432636825837576),(1702,6936804533563976687785),(1704,208924256993466),(1708,990909030104211609),(1710,102266662002749),(1716,76776087785532469097709736),(1721,954863187835805735),(1722,628943061087708304366296563794),(1723,1116991672023973949),(1728,108208159095515022501929030),(1731,1153061708514320574),(1732,9298122893429356421191),(1734,563012083210739753),(1741,11476992165),(1746,842274297536159913),(1749,227054654545973),(1750,1297054836503805975),(1751,1080995317913796767),(1757,846777347407716521),(1760,124834799207883084621340695),(1761,23891517517),(1763,140203705950383),(1765,2449701),(1766,767593554413274295213503209522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2476098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3064364871b02a9 0x1fdc035837b070e 0x9a415c81fd00d2 0x12fc11f8247113e) (w 0xddc48689210b5a 0x236c44380391236 0x23aa0aac8eb10de 0x64c2ac420f81fe)) (q (w 0x23ac21982bf05e6 0x55411f889f04d2 0x158c2b2820d09ce 0x83648d8377121a) (w 0x242c48c85af1225 0xa0e009890c8473 0x2452153c5630b5e 0xa9e15382b18026))) (q (q (w 0xa9c164c0131235 0xa0c0098376854f 0x1a9405542838592 0x5f401c842b0e12) (w 0x2e8434f892b10de 0xbcc338868311d6 0x208c315862d09d6 0x4c46d88550fd2)) (q (w 0x128438c886e8603 0xefc07f80e911f2 0x14d453f88eb06f6 0x1e6c3a1872d0eda) (w 0x4c45a88db0f32 0x13a4184830081d3 0x9ac074862b0c5a 0x22d4123889f1192)))) (q (q (q (w 0x221c11f890301f6 0x1042d885b3041a 0x4c15385650562 0x2484009891b0506) (w 0x8340ec40e98026 0x23ac4e680e9003e 0x7664e688ea81d3 0x3a20b5c0c702d5)) (q (w 0xf1c3f140e98026 0x296c07f4187830e 0x1222106c28311d6 0x4c10642438486) (w 0x14bc03587f6841b 0x40445a42a78c0e 0x82c5d3410191f2 0xaf450d86070556))) (q (q (w 0x82e5aa847b037e 0x18b2155c2e31549 0x1c243cc842b010a 0x24842ab88ea810b) (w 0x8fa158c01301d2 0x4c07c84bf096e 0x3e600988b50c52 0x146401f820b02a9)) (q (w 0x18642c38a010992 0x3a42d680f9113e 0x22d415886290506 0x1f6434940f98026) (w 0x82e3f1862e82ab 0x1e6440680a302aa 0x23e4498830704ae 0x1ac10541558026))))) (q (q (q (q (w 0x4040d385550a5e 0xb1443788f90dde 0xb8e00984bf0c4a 0x9ac00981871205) (w 0x27b4315418781ca 0xc06302852f00d6 0x1bc44f189c90de5 0x15540d381010dda)) (q (w 0x1f6c5b981870602 0xb8c384876b0f32 0x26a444382470526 0x12fc31282c510de) (w 0xac407c8155113e 0xb24141820d122a 0x40600985ad01d2 0x1cb449585150939))) (q (q (w 0x13a418480850d06 0x324315862d09d6 0x1dc0ff8bbc810b 0x19a41f783650b02) (w 0x10ac5b981c71256 0x1cb43ae8661093a 0x1e643cd879f0d96 0x15541c981a7010a)) (q (w 0x21543f488230aa6 0x3244d48887048e 0x12fc31282c510de 0x984131860111f2) (w 0x227c080825f030e 0x16c415880f902aa 0x83400989150b66 0xa0c2d680e90592)))) (q (q (q (w 0x1e640c98362810b 0xa1c180806b198e 0x97c07280850a5e 0x227c25f86250202) (w 0x83415880f902aa 0x23ac00980e90506 0x30c49640858026 0x24c444f40e9818e)) (q (w 0x1a4a07cc1d91242 0x135c45a894d04c6 0x654517801707de 0x14dc6e1857d0572) (w 0x1da43a1875900d2 0x2144438b210ed6 0x9ac42a87e91046 0x18ac0a180f91aa2))) (q (q (w 0x248448a862d0612 0x1d343db410183b2 0x154034890d11f2 0xabc1618bf711b6) (w 0x2146a8826b0202 0x76449088eb097e 0x32ac46d405581f2 0x1a647c890d1406)) (q (w 0x1d3c034877917ed 0x245402a891b0f32 0x1a45d6820e80d3 0x1aa448d40698586) (w 0x2140348b2081f3 0x1a602a879b0eda 0x1222080cb4f1169 0x140403280a31312)))))) (q (q (q (q (q (w 0x227c23484b3047e 0x1b943a188eb01fe 0x19603480550f32 0x22d412b84910c5d) (w 0x21407c8887096e 0x1a444f879b0eda 0x1d3c501890d097e 0x246c48a80550f32)) (q (w 0x82a042c06511f2 0x22d412b880d0146 0x236c183823f0a02 0x1543cc84bf010a) (w 0x23e4034889f1242 0x1560ec88eb00ca 0x32010c65d0041 0x1961758337066a))) (q (q (w 0x2b72003c347000d 0x143c28d80e50942 0x15411f86590a0a 0x4c44f8013110e) (w 0x33c411f40698042 0x23aa042c4c90ac6 0x3dc072826b079a 0x154296889f1402)) (q (w 0x246c264856319e2 0x23aa010c0850042 0x9dc11f800700d2 0x9ac1e640078042) (w 0x216035828e80d3 0x20941e6826b050e 0x15431188eb04d6 0x246c37f81931ad2)))) (q (q (q (w 0x24344f488b50362 0x13401084c9110e 0x15a4003889f00aa 0x45c16d40078646) (w 0x1a3434181ed0656 0x113c39187250da6 0x14d42f48195081a 0x1db437b85370f4a)) (q (w 0x1e6c3c985b50e86 0x1d146c685830f32 0x3de12380e505f6 0x1a0c0bd830b06b5) (w 0x113c39187250d1a 0x17a405e85b7081a 0x1e7c3b6866101f2 0x21543f488230f36))) (q (q (w 0x246c1238921121a 0xeec18d40f9910e 0x2fb40b783e3004e 0xbcc144861b058a) (w 0x64c1bd80f90c5a 0x132429b87a50a6a 0x1542bd80f704d6 0x221c1de89211236)) (q (w 0x227c41187e910aa 0x1c32e8659047e 0x452010c021121a 0x278c3cd8769017a) (w 0xef43f4802112be 0x246c32c8921110e 0x1072003c0070cba 0x1fac23680219826))))) (q (q (q (q (w 0x1f1c486852d0b22 0xdec46d8d1f0b5a 0x15407f88f91646 0x14b40104027800e) (w 0x1072010c0550166 0x1f1c2d6881700d6 0x2cc2438021121a 0x23e401381f318de)) (q (w 0x236c31484bf01fe 0xdec2ef8055000e 0x1a444f402191d6 0x35d2013c05500ce) (w 0x12fc0038a01021e 0xbfc07f84a1083a 0x1c2ef857511d6 0x9c47540678c52))) (q (q (w 0x15401080670a5a 0x81c2c740218bbe 0xa24603818318c6 0x64c01c8c6f0a06) (w 0x3cc53f886f03fa 0x1b2c3b6852d0226 0x1e643cd85ad0aea 0x280415c826913d2)) (q (w 0x3ec3a28d8d113e 0x221c3148055047e 0x39400385df11b6 0x9e17f84bf0042) (w 0xc841038c070b1d 0x68c14480b91a22 0x40c2d685750326 0x227c50082b904d2)))) (q (q (q (w 0x8fc07d82fb1b1a 0x12fc013837b1646 0x177c443862900aa 0x23ac01080e5000e) (w 0x4d40f682de8043 0x1b5c18f8dad03f6 0x253433681530d62 0x30406781790216)) (q (w 0x1ecc0d481ad06a2 0x1b445a8ae711f2 0x74443781f5099a 0x1bdc3838bbb0f9e) (w 0x279c4af89c9127e 0x66c3f386e70dc2 0x394179889f048e 0x19640e780bf009a))) (q (q (w 0x1fa441180211242 0x1c46d88870082 0x862ef80550af6 0x9e47c86ab1169) (w 0x23e401386010ea9 0x11441734027916a 0x1363a088b48083 0x1d340cc83c113f5)) (q (w 0xc1c0e989a50d92 0x248432e85f3116a 0x1c46d84bf00a6 0x49c48688870336) (w 0x23ac23480211236 0x39460c8a7a80cf 0x22d437487ff0806 0x2a2c29c81b10e92))))))) (q (q (q (q (q (q (w 0x21bc04a803906f6 0x1c46d846900ce 0x49c48684bf0cba 0x23ac0cd80531242) (w 0x221c44f80211236 0x1a64f2853880cf 0x1b9c4f389670081 0x1d34020406d873a)) (q (w 0x1b413d825b0502 0x1a41bd82ff1206 0x1fa44118039060e 0x66c029892110aa) (w 0x49c48688f9073a 0x279c53140419236 0x17cc45a89fb0e9a 0x23e41ce804110de))) (q (q (w 0x197444f819b00ce 0x49c48680531242 0x221c010891b11d6 0x1d32020c00711b6) (w 0x32e41c989fb08f2 0x27a4087886f004e 0x49c25f890d0082 0x14c32e892111d6)) (q (w 0x1c46d80211236 0x17e424c4007910e 0xe744c289811a02 0x8646d88f9121a) (w 0x21a4457853311e5 0x8440a9805e804f 0x16042d981ea8083 0x1b5c33483610afa)))) (q (q (q (w 0x8a2029c6890d0a 0x88c19485b303ce 0x1e3433089d90482 0x1a6132867e80cf) (w 0x1b6306899f0bd1 0x215204ac4110c61 0x24b205ec84d0026 0x26d205fc81d0fc2)) (q (w 0x2c42079c4a90876 0x1343c940f79382 0x189449082bd1262 0x13625f80070aae) (w 0xaf443788f11169 0x1cd207cc007058e 0x14d412b825d06fa 0x15143a1862f16d2))) (q (q (w 0xc1c3a687990b06 0x196449082011262 0x1c0e587e91046 0x262c00340fb873a) (w 0xe7407c410b897e 0x3fc48688f90942 0x187c1618565113e 0x12fc46d80070c46)) (q (w 0x22d207cc23b0216 0x1e643c985770042 0x3ec44f87e910aa 0x3e42508565121a) (w 0x23e446d823b1236 0x86085800701fe 0x9ac412806b06fd 0x18b43a282f31192))))) (q (q (q (q (w 0x1560858055000e 0x95405b819310a5 0x1d0c317886f0a6e 0x227c02a87990042) (w 0x243447c84a101f6 0x236c003856501fe 0x248411d810b1236 0x402010c0f90cb2)) (q (w 0x8ec08580ff0942 0x26a444f82bd0f32 0x1c25f80210c4a 0x844d4889f1262) (w 0x196449084bf000e 0x227a010c8eb01f2 0x1c01084c913a6 0x1341bd8b1480ab))) (q (q (w 0x28c2b784c90a6a 0x22d412b8307101a 0x24c43cc8743196e 0x1c01086511242) (w 0x276a003c8eb00aa 0x1a22010c05f18de 0x13631584eb09d2 0x120a02ac3850911)) (q (w 0x68466740f9870a 0x3ee05980b710ae 0x1ef207fc3a70545 0x1b442441019946) (w 0x2152040c07f0102 0x1f41ac8325191e 0x173421f407d80fe 0x195403fcabf137e)))) (q (q (q (w 0x2044eb807c8217 0x20622a800c80fb 0x2f2087c32516f5 0x1942f3407d80fa) (w 0x270a05ec07100e6 0x44e2af85cb0456 0x2ca208bc26117c1 0x208a093c6130dd6)) (q (w 0xbc49b4135803e 0x208a017c81d005a 0xbe01781558026 0x10920b7c4750755) (w 0x20720bdc6131282 0x320c1c1551366 0x9e466c80e31b8e 0xbc4098807136a))) (q (q (w 0x49c40e41879046 0x61c405845f02aa 0x61e411801f101e 0x120c05a8009063d) (w 0x20e428287bd090a 0x49a004c4c10c9e 0x55440e8c9d08ba 0x49e4038187016b)) (q (w 0x2e5a0bdc17b0ff1 0x182c4e8852f024a 0x9544008c090f62 0xa8414f8109064a) (w 0x140c63781a10306 0xbc409802d0056 0x201c26981270ffa 0x14bc0358a3e824b)))))) (q (q (q (q (q (w 0xac14f82550c16 0x1ff40178813005a 0x201c0aa881d024e 0x55440e81251366) (w 0x2d605a8806805f 0x1fd405a802f02f5 0xbe0aa881d024e 0xbe0178135101d)) (q (w 0x1c3205ac3150f79 0x1e8c017802d0052 0xa60aa881d0c1e 0x424400810b1045) (w 0x206409387fd0056 0x55440e89b30052 0x131405b80548053 0x2312015c26d0c12))) (q (q (w 0x31bc595402d8722 0x1562e78bf0805f 0x6aa092c07d124d 0x1f4517412780fa) (w 0x55603e8682826b 0x12a0bdc07d0d09 0x1f4344404b80fa 0x61e03e86708307)) (q (w 0x18e014807d00c5 0x666014807d0d0d 0x66e014807d0ce5 0x68e03e80290d19) (w 0x6a6014807d0d21 0x6ae014807d1255 0x19a20d6c0291299 0x1f457941cf8052)))) (q (q (q (w 0xa43c841d38052 0x7d6014866a83b3 0x5a0fec0290cd9 0x1f45cc401780fa) (w 0xa403e80568417 0x8360148afe80af 0x2942107c07d061d 0x2ba2114c07d0052)) (q (w 0x2cba115c02900fa 0x130a11dc02900fa 0x1f40a0423f80fa 0x90603e8a208283) (w 0x3a12dc07d0aed 0x612007c02900fa 0xc320c2c02900fa 0x209a140c07d0052))) (q (q (w 0x62141c07d0052 0x1da00cc02900fa 0x12203bc07d0052 0xa425c404980fa) (w 0xa406f428780fa 0x1f400a40df80fa 0x1f407440158052 0x1f40e340e98052)) (q (w 0xa402941c78052 0x1f405f405380fa 0x13603e804c817f 0x4d2014c029022d) (w 0x370424c407d835a 0x26043c48967022f 0xb433f42898f02 0xa8e2db8c268543))))) (q (q (q (q (w 0x5a157c3371701 0xabc00642b18286 0x131424642af84de 0x33606681ac8573) (w 0x134215ec3b50f11 0xcfc0a542c38952 0xb1603584868297 0xb1e19c87b91331)) (q (w 0x10ca148c2c10521 0x11a458b42c984d2 0x79c0f280de85b7 0x26144c0811685bf) (w 0x1b0c0db41178c02 0xfc0ef42e38352 0xb9e123879483bf 0x1aa217fc013000d))) (q (q (w 0x183447f43018cfa 0x44c043430785fe 0x17a043c55f0b92 0x14140a9821516de) (w 0x135438e41138c6a 0x131a10ac34f04b6 0x52c321430d83fa 0xc6e0a48172861f)) (q (w 0x245c48485af14b1 0x2c2a190c91d1222 0x31bc246432392ce 0xcde60b860a866b) (w 0xfbc1f581e500f9 0x148420d818e8687 0xecc23a80e0831f 0x129a1a2c14b01c3)))) (q (q (q (w 0x332423a8bef0516 0x175c2ec8cd9001a 0xa2c1a286488517 0xd16045829c8517) (w 0x199a1a3c4f706dd 0x35c1aa434f8d36 0x19843c0893f065e 0x14b460940d78f1a)) (q (w 0x4e00988b486a3 0x7c25182211451 0x11440c243618caa 0x144c11088ab073a) (w 0x259c4c0845b06c2 0x1e243c086551422 0x22c400f88a90c2e 0x228c45385df0026))) (q (q (w 0xd84260885a86c3 0x3a21b0c4a9097a 0x264c530821b0692 0x2052074c967073a) (w 0x22ac2e8852d0d9e 0x128c01c894701d2 0x12a442d88a3114e 0x28444c084c1097a)) (q (w 0x1e0c3c487811392 0x7c45487bf0c1a 0x22bc00988b10396 0x114417140e986c2) (w 0xd244c983618a8a 0x1e0406389671302 0x183c02887830f12 0x3a400f84a31152)))))))) (q (q (q (q (q (q (q (w 0xe7442d80131162 0x12a445384bd1146 0x193c2828bb481d3 0x24c41a8888886cb) (w 0x27043a288a10166 0x1e0c110864f1166 0x22c407488ab0c2e 0x2a42074c4c10026)) (q (w 0xd4666f864d193e 0x112c11d81330b19 0x5442f184db088e 0x2604330845b135e) (w 0x1e243c0878d0eda 0x7c45487bf0c26 0x193c00988b110b6 0x13043de850505e6))) (q (q (w 0x54645184a9114e 0x178c2f2844b0475 0x6aa1b7c7bf0b5a 0x34214823b026e) (w 0x308c671833d02aa 0x1efc1b787d50c92 0x22a451284eb09d2 0x18b43c4876d003e)) (q (w 0x22cc30687831382 0x260422d80131162 0x544541860d0f02 0x22a400988b1115e) (w 0x216c45180e9115a 0x7c25488a70982 0x1edc09688aa81d3 0x228c25488a7130a)))) (q (q (q (w 0x183c458413781d2 0x4e09b87810026 0xb8c30b87ab0309 0xe742a2867f0322) (w 0x261403187630b7e 0x4a09bc981086a 0x4e07486550cfa 0x4a0a8c0630665)) (q (w 0x2cc1624013897a 0xe24058805e8323 0x2c60598483090e 0x7c17f8c2111fd) (w 0x10bc54e8aba858b 0x26043c4876d086a 0x25cc0a542e38f02 0x1b7c350433397fe))) (q (q (w 0x1ad2069c0d30492 0x33c09d8dad03ea 0x42451885330312 0xccc454882b152a) (w 0x1e0449f87d31206 0x9f4519878d0cc2 0x240412c82f513ce 0x7d645e878301ee)) (q (w 0x240451883331151 0x1e0c3c680f70cc2 0xdbe17f88ff0c1e 0x23fc1998bcf1201) (w 0x3b4069437385fe 0xd4c11181cd0116 0x9f454a8109078a 0x279c49f86611466))))) (q (q (q (q (w 0x1e043c681f501ae 0x22a419383070f06 0x964169836f06e6 0x22e48188fd05ea) (w 0x66422485b11575 0x1b5408f86ad030e 0x62c0ae808d0432 0x1be43e982d70ee6)) (q (w 0x22c1a983c51466 0x1e0c4f3827d0276 0x1e34330835504b2 0xbd417f88ff060e) (w 0xc945e889028117 0x1e0c07b89010116 0x193c49c408b860e 0x34e18d82ea811b))) (q (q (w 0x82c0ec8a3b0db5 0x2e2c2a0853f0312 0x47e6e182b081af 0xa6a0aec82d0371) (w 0x6aa0ccc82d04c2 0x42c48141b9865e 0x2cc4e28190839b 0x866144861283eb)) (q (w 0xbc2144c4630e1d 0xa6e13780650636 0x642158c52d14f5 0xc7a18dc0b301f2) (w 0x1954043432f9546 0x27cc187408788b2 0x3e4058430f8c9e 0x29ac5d940b18166)))) (q (q (q (w 0x1d1445e40f98caa 0x183c3c189c1039a 0x2a2417f88ff1202 0x18b4184811e839b) (w 0x1f4c05a8901144a 0x278c17f88ff1206 0x237c18387831382 0xc1e260858c823f)) (q (w 0x169c18e8099083e 0x20e43de864f06ca 0xb144808b47194e 0x240c0e6811f117a) (w 0xc1c290409991be 0x22f40808319083e 0x329c3de864f0116 0x224c46f89030a0a))) (q (q (w 0x28ac47f408b8132 0x240404c889305fe 0x12c4410408b8116 0x99c0e7409988b2) (w 0x127a08fc1a90203 0x31407741cd99ca 0x193c18040ef82fa 0xc0623a8700858b)) (q (w 0x6b413180cb053d 0x259c0d886e3072e 0xc1e3c0893f0f12 0x1a5a1b2c2031571) (w 0x95c51c870f0182 0xdbe3c0893f0f06 0x348209dc13b04f9 0x304084427d816e)))))) (q (q (q (q (q (w 0x52c06d843c86e7 0x23c1a240db83ae 0x82c12e828883af 0xd162d98c268513) (w 0x1f2058ca6d0161 0x247a03ec3ef07d6 0x3944624007800e 0x161409082ee81cb)) (q (w 0x1c415741218a62 0x52407e42af80e6 0x1cc424b40fd80b2 0x181c090437588be) (w 0xd7e1af80288243 0xb7e2bf82df0af9 0x2e521bbc01f0115 0x197c0c7437f84be))) (q (q (w 0x3024641418f85fe 0x108413e8857106e 0x46403e427d99c2 0x1f844628911023a) (w 0x116c09b438785fe 0x259c4c087b708a2 0x362430987890f02 0x4de47b845f11b2)) (q (w 0x2fc46c385cf0019 0xe3c628814a871f 0xd0464743919166 0xe464598391072f) (w 0x18fc12585cd0069 0x242c09b8459072e 0x177c436865514ee 0x7c045891d0526)))) (q (q (q (w 0x66c3b2403585fe 0x1640b941378b7a 0x239a0b9cb8103f2 0x302c1c6424b85fe) (w 0x17242138059056e 0x9bc1568a570b5a 0x2ae415e438d8672 0x16b42e4824b0c1e)) (q (w 0x7e417582f314ae 0x2e04059809f071a 0xacc0e2826f0672 0x192204fc26f0672) (w 0x27c30581c50a9e 0x27e13783390566 0x44427a80fd0021 0x27c0df8b810216))) (q (q (w 0xce4137801f0566 0x2e040b980d2813f 0x247452c891081a7 0x34c04f40fd85fe) (w 0x27e137801f0672 0x295a069c5ad14ad 0xce400f829b0466 0x42088c09f00ea)) (q (w 0xbac17884f50292 0x444159822f0382 0x9bc00f809f00e2 0x298445b401f8672) (w 0x1bec270825f052e 0x27e49f89810cfe 0xb447a8b9310d5 0xbfc04f87810c1e))))) (q (q (q (q (w 0x4461ce8218813f 0x22ca0b9c04d0ec5 0x9f424741c198aa 0x486090860a838b) (w 0x154a0fcc45f188d 0x90c0c84219868e 0x15ca0c8c0b300d6 0xbfc2bc422f85fe)) (q (w 0x90e17f85708467 0x21aa13ec2ff1211 0xbfc44d429785fe 0xaf617f88f48537) (w 0x2472175c2ff11ad 0xbfc48b42f185fe 0xe3617f88b0868f 0x2442166c2ff0599))) (q (q (w 0xbfc3f0439785fe 0xe9e17f8882874b 0x2c6a167c2ff059d 0xbfc16543b385fe) (w 0xed617f8cd68597 0x250a1ddc2ff1a1d 0xbfc69743c185fe 0xf3e17f8d76878b)) (q (w 0x2fa0edc2ff03b5 0xbfc01640bf85fe 0xc8617f8320805b 0x22a150c2ff0541) (w 0x11a413c42ff89ba 0xf46234845684f3 0xaaa032c26f00c9 0x17410242ab8ace)))) (q (q (q (w 0x90600d8240840b 0x8203bc01d00ed 0x28b40034021897a 0x26e04d82f087ab) (w 0x92a1ebc66705e1 0x196c1dc43db8c2a 0x5ae28a816a8773 0x1a163c26f058d)) (q (w 0x27f414343df933a 0x44e08987bc850f 0x1220e0c1c105e1 0x11ac04540438086) (w 0xf8e1fc808a8093 0x22a1f4c4010115 0xfdc04543eb89e2 0xfde27d808a87eb))) (q (q (w 0x22a094c1290115 0x13e404541238246 0xfee1fd808a87f3 0x22a095c12b0115) (w 0x138c045440189be 0x100e26984068117 0x42098c4d30261 0x5f40b5401189a6)) (q (w 0xb0e62b82c282d7 0x10a089c113194d 0x3fc0064043808a 0x96438f40458962) (w 0x223c4da889081ff 0x16e41cd440588be 0x88e1118cea8737 0x101e14d875b1139))))))) (q (q (q (q (q (q (w 0x2a42088c45f0221 0x32c04944118666 0xcac233826303ae 0x6b40db81eb0236) (w 0x1adc35f86d30346 0x2014354819f07de 0x24fc021857d0afe 0x278c3ac876d0436)) (q (w 0x1e0c3c487810312 0x2cf4307847d0cce 0xa6c44a87bb1132 0xb4c2084043912e) (w 0x24c085888a8127 0x1e0c1bb870f0086 0x922049c29b0c1e 0xd4c10681e50dba))) (q (q (w 0x289c54a81b305ae 0xbcc4448223064e 0x328450c83331116 0x19840498601111e) (w 0x1e3437c8967127e 0x183c3c187890f02 0x225c14d88950f76 0xddc021864d0bbe)) (q (w 0x24c08584068127 0x902021c3770086 0x1c5408a8383000a 0x2e6c448400582f6) (w 0x63449b8bcb0726 0x1e0c4f1888f105a 0x225433383770c1e 0x11bc44840938536)))) (q (q (q (w 0xc1c048888900a2 0x83412081ad124a 0x6ac002837d0126 0xc240aa813502f6) (w 0x14d431681751aba 0x1db44b3821b111e 0x13a427589e31382 0x289433387830f12)) (q (w 0x22543dd83770c1e 0x275444c889d0536 0xffc02140938086 0xdda065c0930c9e) (w 0x424060870f080a 0x2224065888b1522 0x24fc3c1809309e6 0x10c14d860f0f02))) (q (q (w 0x24e32782208087 0x29fc29a83c30009 0x289420784eb05c6 0x27044f187bb113a) (w 0x18343c4876d0f06 0xddc162845f0536 0xa6c30687890eda 0x91c6028bbd03aa)) (q (w 0xa6c30687891392 0x8a452b8888800b 0x1db43c189e300c2 0x32e3c0893f0f12) (w 0x125c58e816307e5 0x6ac2f185151416 0x55439080cb0b82 0x222c17187630096))))) (q (q (q (q (w 0x1d1402684e909d6 0x24c44e8a251846 0x14f43dd857b0ba2 0x1e0c37e89c10086) (w 0x1e044c087890eda 0xddc22f829b0c1a 0x125c58980cc8097 0x1adc35c81a3038e)) (q (w 0x16b45fe40cb88be 0x1a6c612889d064a 0x634065819f06ca 0x199c49282e3068a) (w 0x1eec0258897145a 0x1e044c087890eda 0xa6c306878d0cc2 0x1e92025c37708be))) (q (q (w 0xa6c306878313c6 0x17040b9889c8197 0x1eec1bb857b0126 0x2222066c0430a7a) (w 0x13ac00f805304c6 0x18a45128bc90e8a 0x1d644e0829b0f76 0x22720b1c377112e)) (q (w 0x2494206816317ae 0x16b411280cd0a6a 0x1aa41718a7f105a 0x1db43c189c113c6) (w 0x117c14d860d0f12 0x32e02580cb06ee 0x9e44b28ce30019 0x12c0658004819b)))) (q (q (q (w 0x3345e4889c800b 0xed2025c04317ae 0x15442f28701047a 0x12c2d685d919b2) (w 0x32744da84a9093e 0x2704021816f111e 0x22443c4876d0f06 0x16b4025888e8197)) (q (w 0x1444880cb07a6 0x1e0c4e086670326 0xa6c30687890eda 0x29e4610889c800b) (w 0x2264085888b0536 0x32002c043000a 0x2d743248c5d0cde 0x52c2eb80e08097))) (q (q (w 0x142c0a58c8e8197 0x39400f838c81c3 0x32c025416384ae 0x84402083348097) (w 0x25e00880968083 0xeda02ac14b00a9 0x2ea0b9c4a506e2 0x149c2908cd1020e)) (q (w 0x41e0a58bd08177 0x626459801f118d 0x4d20dbc1230801 0xe940d180bf014e) (w 0x34406780be814f 0x75e0fc82bc819f 0xde2050c0af0141 0x14c42c541f9896a)))))) (q (q (q (q (q (w 0x2fa095c12b07d2 0xfb41c382f9164a 0x79c2be83a505be 0x88607283970afe) (w 0x51c111cb230915 0x51e1fb804916a2 0xe942be83430afd 0x121c0a9863c8493)) (q (w 0xb162d3805f14da 0xbfa0dcc32d0371 0xb7e024848b082a 0xb7c183cb0d0801) (w 0x5fc11d432d8092 0x5960b48164866b 0x9a40b4c0b30c15 0xae61c482b88687))) (q (q (w 0x1484254814d0579 0x8da1b2c327052e 0x108c20f8365016e 0x193c0278b09005a) (w 0x141465387bd016a 0x2d61c6800706ee 0x862042c8250109 0xbfa11bc2710ba2)) (q (w 0x12a40fa42719646 0xf84327800686cb 0xdac3f540b5816a 0xde60fa805e86e3) (w 0x1a1c3c7bd000d 0x165465343b581ce 0xc7458480070c9e 0x108c1da4387870e)))) (q (q (q (w 0xb242608b09091a 0x141405a8387016e 0xae605b82b8816b 0x18f43f5836714c9) (w 0xe1e23484a90906 0x12321dac0271185 0x1304242837186e2 0x16c411d43b7816e)) (q (w 0x5fc1e18abb00da 0x28c01180f101de 0x4240c988c91762 0xe04333893f13ba) (w 0x23e43c0878b0192 0x236c48d83d5122a 0x185c45a886f0fd2 0x2d431e8a89076e))) (q (q (w 0xfec17f4023870e 0xa3c1e3816880db 0x278c1ef85370326 0x2d454486170f06) (w 0x2d8a077c02304d2 0x18f40778469066e 0x47a011c02304d2 0x1a4171837d068a)) (q (w 0x1db43c08a2d124a 0x246c48a86170f12 0x23e4464845b08be 0x2774000886f11b6) (w 0x185c3c0878b1302 0x8e3de802281df 0x2e405a80b3147d 0x2992011c02316a2))))) (q (q (q (q (w 0x141401140b98762 0x3c625e831a8047 0x2c62011c0230a0a 0x11940fe411f9322) (w 0x1c5c20584d908ce 0x14dc29a819f0d76 0xbfc1fa806a83fb 0xcdc28682de866f)) (q (w 0x12f40fa42df8092 0x23e219bcb090a1a 0x21bc45a88c90a66 0x185c3c0893f070f) (w 0x143418a80b506ca 0x15f21b2c0231612 0x37c09a81a30b62 0x7940f3811b0232))) (q (q (w 0x97c16b82d91b9a 0x24fc4fe83b5064e 0x1e044f186f90eb2 0x3a425486170f06) (w 0x107c19b804f0a42 0x2d432780e707c2 0x1434204831505e6 0x337c1bb80231612)) (q (w 0x143416f40df86ca 0x144c55e40e99612 0x260446d88f90732 0xcd20f3c6170f02) (w 0xb7e1a9835502fa 0x3a448d886f03ce 0x1e344ee86610002 0xbcc05a86170f16)))) (q (q (q (w 0xcd60118b090812 0xd4e23484a91329 0x8c584850d016a 0x3a6074802286cb) (w 0xa0c1ce87a506c1 0xd340bf81350bca 0x40416e434d8346 0x67c0f681191776)) (q (w 0xd6c12282470476 0x1a435b86d7069a 0x117c0d180630352 0x236c47c832b0652) (w 0x278c3c081e71192 0x259c3b687830df2 0x185c3c686610f12 0x2774000891b10de))) (q (q (w 0x3bc2bd86170f16 0x9dc1b2833501d2 0x102418a82f3016a 0x37c14980231612) (w 0x601183371512 0xc74327859501cd 0x8c0008b090a1a 0x426081f48003)) (q (w 0x60118b090a1a 0x183c3c0893f027d 0x22d40aa81b88047 0x17942f485b1089a) (w 0x227c48d834b060a 0x27f43c4876d0046 0x18e307878313c6 0x1df412a827119d1))))))))) (q (q (q (q (q (q (q (q (w 0x1240318023113e 0xcb42d3820903f6 0x2cb2031c8db122a 0x2d60248505060e) (w 0x2d428280630c79 0xcb465140638002 0x3a61c380df8a0a 0x183c3c0893f00c6)) (q (w 0x1002031c001016a 0x1240db41018092 0x14145a883870233 0x2d43088781127e) (w 0x88a031c0630002 0x18a09fc2ff161a 0x18443c0893f01d2 0x2f2a031c001016a))) (q (q (w 0x227c45a88f904ae 0x11a42548b76816b 0x183c3c189e3016a 0x18e03180010a0a) (w 0x1a074c44d1575 0x4011406380c6 0x12a41dc402395ce 0x8c00341b788d2)) (q (w 0x8e0318bd9036e 0x141402483071065 0x8c25e8001016a 0x2d4402c80b080c7) (w 0x2d418b80b0816b 0xb145c1863c8163 0x18a05acca304e6 0x1c0118505023e)))) (q (q (q (w 0x18e0598b4c8047 0x30642c8411f87aa 0x141408f41ed9646 0x1652011c0230982) (w 0x1ebc41c85a71546 0x47e011864f0a0a 0x1ebc41c8b6f0b4d 0x88e260864f0a0a)) (q (w 0x122a08fc023023e 0x1e0c516837b13fe 0x254c0a98a910c1e 0x43de811f0b36) (w 0x47e28280230f5e 0x1412b8bd31725 0xaf414b837708be 0x88e0008223048b))) (q (q (w 0x149419384c1013d 0x254c13e814f01ca 0x117c11180930b36 0xddc08f838d057a) (w 0x193c28287af0f7a 0x53c292409f8046 0x44c246838900be 0x20e43de809f097a)) (q (w 0x27e011864f0a0a 0xfc2079c46901e5 0xd44308878313fe 0x1ebc3de8a850b3e) (w 0x27c5ec80010a0a 0x44e011864f01e6 0x1ebc26083710011 0x9141c640098a0a))))) (q (q (q (q (w 0x2a1400080090226 0x1ef432780f3013e 0x2628280230f5e 0x53c00484bd1719) (w 0x193c079809f137a 0x141401187bd0f5e 0x31c4008806c8013 0xbbc03280bd161a)) (q (w 0x46137805f0412 0x108c2458b0d06d9 0x46137801100ba 0x8e48d82df10dd) (w 0x1d42148b81064a 0xabc62d852680bb 0xa1420f848b161a 0x400886351946))) (q (q (w 0x4655180090a0a 0x224116805d0805 0xbcc0008b0d08fe 0x18f465184090632) (w 0x59c00e837b0916 0x139431e851d01be 0x141413780b30022 0x1e3433087830012)) (q (w 0x402008c0010c1a 0x1242828001027e 0x59a008c01101de 0x1e0c282801100c6) (w 0x4645a840118c1a 0x48200ec50501be 0x242cd895304de 0x544011405d8022)))) (q (q (q (w 0x24340f3845b0792 0x259c48d88f910de 0x19843c089810f12 0x1e0c4f189fd0f1a) (w 0xbcc65184090c1a 0x1414158805d0c7a 0x7416980090526 0x7605980010022)) (q (w 0x141417f81470801 0x122c591808a8047 0x122a02ec1530292 0x166c10381ed060e) (w 0x8c02e8a9b063e 0x33a2011c5050002 0x227c06e88c905ea 0x17600e85050002))) (q (q (w 0x4031c96f113d 0x8ea036c01d00cb 0x79c55d85e5089a 0x347c2d6891b11b6) (w 0x4c4038815b03ee 0x121c638851f02b2 0x27f403680a30916 0x2d4402d813300b2)) (q (w 0x1e0c4f1850509fe 0x8c30687890eda 0x172011c011003a 0x2a6c0a980890716) (w 0x166000801d0046 0x1d4038824f0175 0x305463281f70c6a 0x2c8c68f89230f52)))))) (q (q (q (q (q (w 0x3a40bd405b9832 0x2d4c0cb8543039e 0x374464827b179a 0x1fa448d88db10de) (w 0xd7402d85ad113e 0x2a6c02c848b18e2 0x24282802305e6 0x4306878313ce)) (q (w 0x2f2a008c01d0022 0x12464e802381ba 0x46000801d0022 0x4426085051329) (w 0x2d2008c0070166 0xe141c480b1161a 0xe1441980af0906 0x7628284bd0906))) (q (q (w 0x12f441980a300c5 0x1c0008011003a 0xa3429140118166 0x12a42348483003a) (w 0x194003401d8a0a 0x30ac62d801d0146 0x4459684a908d2 0x4457c80010012)) (q (w 0x2a143eb40118012 0x141424585051692 0x168418f401d8022 0x22c5a487d70292) (w 0x1665ec85050002 0x2c8c02c802311f1 0x40088bd9003a 0x440b080b3000e)))) (q (q (q (w 0x740db8010803b 0x1ebc279832e8023 0xccc3de808d1072 0x428280090022) (w 0x4ac09482308003 0x461f1808b0013 0x129a00ec3c30a69 0x4bc32483b119b2)) (q (w 0x8e234804b0196 0x2cfa025c1d31489 0x46c55940598652 0x96417e813a80b7) (w 0x18e30481cc80bb 0x872032c2030a6d 0x4475406d8072 0x1d621b813680e3))) (q (q (w 0x2ab4037833d012d 0x18ec50e820903de 0x193c1bb831504d6 0x1a8c0d6408981ce) (w 0x8ac35b82f90346 0xfb40f4819f0482 0x30941a2840d07de 0x14d42be857f0d52)) (q (w 0x278c37c87590eda 0x2aec30687830f12 0x1f2c47188e50cce 0x2f5c13b85ad06ee) (w 0x41768089009e 0x17f40388a890c9e 0x2f6a044c0710c9e 0xde4708879006e))))) (q (q (q (q (w 0x22604480010495 0x2592045c2510a6d 0x1be402540979b5e 0x1e0c033844b032e) (w 0x18344658abb0f9a 0x29e41d585ad11ca 0x249422e87d90c7e 0x1f2c47188a505ea)) (q (w 0x1432783770002 0x41402780891522 0x2292025c0710126 0x1400087d904ea) (w 0x2292033c08900e2 0x183c3c4832306de 0x18fc19285ad11c2 0x193c000806717a2))) (q (q (w 0x12c0448071000a 0x20b40e987728097 0xc94214821b0a82 0x2f4408388e111ca) (w 0x1be4387896713fa 0x43c1878913c6 0x2f5c2d6833306ee 0x2340278259061e)) (q (w 0x224002804b09e6 0x28d2025c61300e2 0x92a027c19d0606 0xe5a000c0010096) (w 0x2b042bf404b8f82 0x1c623483ca80cf 0x1e0a01bc0371149 0x23a4044c6110502)))) (q (q (q (w 0x4490408d8f96 0x48c2cc80088127 0x412c81628013 0x4046888e813f) (w 0x2be04f867e811b 0x5a046c08d0495 0x50c29b8dc30406 0x2c626b8580802f)) (q (w 0x248205ac4e91449 0x2ee000889f1456 0x1c3c6d582570311 0x221205ec7830f02) (w 0x32e00080051096 0x6fc558810f1165 0x37600087c9034e 0x7e205ec0010179))) (q (q (w 0xb64436832518ba 0xddc11582fd0a86 0x2d6418640df8002 0x231c00f88b31062) (w 0x23644a4817b01be 0x9e44da8a5b0182 0x119c232820d11ee 0x2f422e860108be)) (q (w 0x14f429b8ba3032e 0x1be44f389e306ee 0x72c3c0893f0f06 0x95c38740df8002) (w 0x6f447b88b308be 0x1744296837714b6 0x9644d640e78002 0xebc05980a081d3))))))) (q (q (q (q (q (q (w 0x16ec17282e91a86 0xc9407488c714ae 0x12640f180c11562 0x23dc59b845f0b26) (w 0x1e0c37c800506ee 0x14b43c08981127e 0x28600083930ba2 0x8c0608b7d0469)) (q (w 0x39c05089b5019a 0x32c06f85d101ba 0x24fc05d8005011a 0x1e0c4f189fd0f02) (w 0x1d42011c0010c1e 0xb1a050c7c9034e 0x32e0df8a150576 0x2ec0028a2b0045))) (q (q (w 0x1f436985a88047 0x50438740dd826a 0xa2449b836104ae 0x24fc3c489670f06) (w 0x18b206fc60f0f02 0x28ac485406580ca 0x2f430b40e78002 0x27541bb88f708be)) (q (w 0x23400280f30002 0xb0a074c0bb0caa 0x1d6a077c14b08aa 0x2ec32a80e900fe) (w 0x278c4fe808880ff 0x3a60ab86488113 0x37a04dc0010135 0x5140ad83a1184e)))) (q (q (q (w 0xce43248aaf02ae 0x2d9c46382571166 0x117c649870f017a 0x259c3b6837711ee) (w 0x278c48c89fd0f12 0x40e5860f0f06 0x22cc22089ca817b 0xf6419281771472)) (q (w 0x3041c98d810a7e 0x11a425489b5093e 0x1e244b3809b017a 0x1fc3078781127e) (w 0x8c05d800501ce 0x1e0c0448001011a 0x1605d80050c1e 0x461fc85970021))) (q (q (w 0x2212011c001118d 0x42d1407f8002 0x26e00088f68113 0x242a05dc00111b1) (w 0x448c40bd8002 0x39e00088e881bf 0xbc2080c00110d9 0x445941058002)) (q (w 0x43e0008912820f 0x200a089c0010fc9 0x42b041198002 0x47e0008d108237) (w 0xf12090c0010781 0x450f41238002 0x4ae0008bfa8253 0x17d2097c001187d))))) (q (q (q (q (w 0x41eb41318002 0x4ee0008ac6826f 0x93209fc0010289 0x46c041418002) (w 0x51e00087d4828b 0x8e20a4c00104fd 0x46c4414f8002 0x566000832082a7)) (q (w 0xe420b0c001031d 0x401a41638002 0x3f600080fc806b 0x70200fc001003d) (w 0x20441040018002 0x59e00280068103 0x117c27380af04a5 0x12f416182bd0a42))) (q (q (w 0x19541bb810508b2 0x1954079418993aa 0x65c02d80a681e7 0x2541be86af033a) (w 0x180c1d184510f26 0xe740578b6b01fe 0xe6c07982bd08be 0xddc046818905d6)) (q (w 0x9f41e78397013e 0x3dc3a6816713aa 0x25600281050536 0xdec0518b870919) (w 0x2dac07f84c10f26 0x53422f8297015e 0xc9c06089b5057a 0x1bb404a838d0f66)))) (q (q (q (w 0x27c1bb808d01ee 0xf3c0b389d50536 0x39204ac005020a 0x59c04a809f8216) (w 0x2560b3812d000a 0x14a2053cbdf0269 0x38c0b940f78962 0x151a039c0731856)) (q (w 0x61401c81af043a 0xe3c254807281ff 0x3dc0b88c8e825b 0x5204cc4590132) (w 0x6cc3c2829f018a 0x14540688ad881ef 0xaf422d8296829b 0x12a461589ca82e3))) (q (q (w 0x38c220897a82e7 0x1d7412440e3936a 0x7a43cd80a50152 0x56409181db0b5e) (w 0x2be414b80e3072e 0x10c1bb846f01ca 0xd1c08283cf02ce 0x234002827d012a)) (q (w 0x10c12c83dc814b 0xddc15e845f01ca 0x1408280a502ce 0x9742d680d68153) (w 0x1d3434983630c92 0x160c10087990dda 0x2a419c80251262 0x4141e783a50086)))))) (q (q (q (q (q (w 0x117c13e8095068e 0xddc00280a5057a 0x1e140f540a582ce 0x2a62d7857f036a) (w 0x11940ba81d90371 0x1db451c819708ce 0x1bbc3a783630d26 0x24c406087990f36)) (q (w 0x4141d28377136a 0x95c13e8095068e 0x10c0528005071a 0x117c24040d782ce) (w 0x4141bb80d7057a 0x294002838d04ae 0x10e04681670086 0x29600280070516))) (q (q (w 0x32c07282590d25 0x6f459b81190276 0x2bc29685d10f92 0xddc05282bd08be) (w 0x941d983a7000e 0x1e4c3cc80430a7a 0x25414d81051262 0x3b414c40a5800a)) (q (w 0x1acc360818102ba 0x94021853d050e 0x1bbc3a18257101a 0x1bdc02d8327009e) (w 0x1741e780590f26 0x1b943cf86611462 0x47414d89310f32 0xd1c052838d1682)))) (q (q (q (w 0x1c1bb8105012a 0xb340ef404f800a 0x127c06c854d0aa2 0x12a413c80cd1996) (w 0x10c23489b514b6 0xe9c04680a5000e 0xa6c04a8105004a 0x96002804f01ca)) (q (w 0x1e640128b890579 0x1c1bb81051262 0xa6c052838d04ae 0x9613b8005800a) (w 0x140d08c6f06f1 0x13e27780928087 0x1d202dc0f10009 0x82c29f8acf0b72))) (q (q (w 0x2d6419881b3024a 0x118c230895d14e2 0x1c3c4b3893f1302 0x184c3c187890f02) (w 0x199202ec25f0192 0x1a3c24f40758656 0x3042046c4a917e2 0x1426080b314d6)) (q (w 0x1a0402a8080812b 0x2341528177075a 0x11a425489b514ca 0x44445b40558caa) (w 0x1d14040c8a11176 0x259c07c805501c2 0xddc3c187891382 0x156307804f012a))))) (q (q (q (q (w 0xbc04681ef0bf5 0x1954234848f07a2 0x140158459016e 0x2994629897c811b) (w 0x384260865519c2 0x195404c40a5800a 0x321c02a85488133 0x2be22d80fe80ab)) (q (w 0x33632a80ef0259 0x2be1ce8993015d 0x2b5c14e80c50249 0x36c00240c584be) (w 0x78417082d081af 0x104c01d83e706ce 0x195422c856d0996 0x39a01dc0050582))) (q (q (w 0xec5e5809b014a 0xddc070810704be 0xee02a804f0046 0x26c01a805d020d) (w 0xd608081130bbe 0x24fc233839b0189 0x1e043878af512ce 0xc9c30987830f12)) (q (w 0x2640b180bb04be 0x43c0898377006a 0xec080865513aa 0x15405e804f0046) (w 0x26c04680a4806b 0x1bc422f896701ce 0x384083812f0872 0x1fc027802306ee)))) (q (q (q (w 0xee02a80bd006a 0x30415983411041 0x151424c84bd034e 0x5ac676820b01ce) (w 0x1e043c689671302 0x95413282670f12 0x1744928617020e 0x116404c809b08be)) (q (w 0x43c08985df06ee 0x2f403f865513aa 0x5ac07f405d8202 0x39c066809b02a6) (w 0x259c49f839b025e 0x1e043c689c91422 0x17405d86170f12 0x43c01185df06ee))) (q (q (w 0xd403f804f13aa 0x15401d8101017a 0xee273805a806b 0x1e0c4e080558c56) (w 0xdcc4da405d8c1e 0x230c01388af011b 0x47c1b5838a804f 0x2dc1648d59091a)) (q (w 0x5b204cc0050982 0x5f450940a5806a 0xa3c0d188750146 0x64c179813519f2) (w 0x14dc151862d00ca 0x22fc42e88b702ea 0x1d14002826913fa 0x259c3b68099014a)))))))) (q (q (q (q (q (q (w 0x278c3c589dd0f12 0x18ac27584e909ce 0xddc30787831382 0x1232052c05d009e) (w 0x1426080b71322 0xdec64e8b60818b 0x22dc516823f0102 0x9c1bb88bf10ba)) (q (w 0x51c3a2804f006a 0x17405280c50c5a 0x26044fe862b09ce 0x278c4e08967127e) (w 0x183c3c187890f02 0x3ec09040278a92 0x1d1c0738081800a 0x12d4027802701ae))) (q (q (w 0xd9c59a40a5800a 0x12d4670848f14ca 0x9c05280e7000a 0x14e41bd8040814b) (w 0x1e0c0c9811f13c6 0x20430782bf0592 0x1426580270056 0x2822015c02701ce)) (q (w 0x40a08269056e 0xddc04d845f017a 0x3043c48967000a 0xac05d80510c2e) (w 0xddc052809b08be 0x9c05e8023009e 0x2abc0a581068003 0x259c49f853f0212)))) (q (q (q (w 0xe4c30987890f02 0x26d42558a650182 0x2f402780e70962 0x25ea015c0270046) (w 0x514083844100e6 0x299406083930212 0x39c05e84a9136a 0x1e243c08967127e)) (q (w 0x8c027802b0c2e 0x12ba015c027006a 0x1061cf820b024e 0xd3c09e80770a69) (w 0x540d382b3064a 0x126409f85450182 0x278c08982470082 0x26043c489670f06))) (q (q (w 0x185c3c686610f02 0x10600280bd04d2 0x8402c82f31b75 0xd84059820b0426) (w 0x2494133804100fe 0x259c3c0811300d2 0x185c3c686610f12 0x1425e8107017a)) (q (w 0x1e044c0899308be 0xddc05e80df0c2e 0x14cc1bb878d02d6 0x40430b8781127e) (w 0x13c01a802301ce 0x9c000802b0136 0x2f4020836080e7 0x26044c98349020e))))) (q (q (q (q (w 0x30c06380c912ce 0x1443c187890f02 0x117c01a80df0c2e 0x40404d804f06ee) (w 0x1cc0a980bb0002 0x60158027017a 0x17a013cc6f00b5 0xae0028c6f0572)) (q (w 0x13ba01ac05d0a91 0x2754277404186ee 0x2cac0b0848280a3 0x1423484a9091e) (w 0x12a40e48a3680e7 0x139c29684930292 0x183c3c189c10c56 0x42e88051006a))) (q (q (w 0xd0c002408189de 0x22840a68228814b 0x22ec611845f05c6 0x260449f87890eda) (w 0x18ac27484eb0f02 0x270468180810082 0x144307878313c6 0x14b40e580a50e8a)) (q (w 0x430787831382 0x105c08d89588083 0x86411b8cbd0f52 0xd402082330aaa) (w 0x42e880510a5a 0x124c002808109de 0x10630787831382 0x1425480b90321)))) (q (q (q (w 0x20f44ef885c80a3 0x249412a808f0122 0x5ec1be820d039e 0xc2429a8193032a) (w 0x13ac45b88750a6e 0x13bc1bb8a2509d2 0x18b417989e313fa 0xd430787831382)) (q (w 0x1e0c4e08745000a 0x2c449240358c1e 0x9040c680818316 0x2a5c0a185371846) (w 0xddc51284e91572 0x72c3ac89e309de 0x183c3c18549006a 0x21a01ac0250082))) (q (q (w 0x28b2020c0050556 0xca40cd872716ca 0x14d2043c4310656 0x21c09e8a47081a) (w 0x4c41238a7f0862 0x1db4330804101be 0x1e0c3c4878d13c6 0xef4155807f0c1e)) (q (w 0x10d42df4041800a 0x21e16a857f044e 0x5ec17c817f06a9 0x1d7c08080870d36) (w 0x64c0ec81cf057e 0xe041be80e704ce 0x43c29a8bcb0a6e 0x44c29e85df13aa)))))) (q (q (q (w 0x117c03489810eb2 0x1e34330828b0136 0x1e041bb878313c6 0x1402080bb0c1e) (w 0x6a400e8d4a80d3 0x1fc194824714fe 0x14f41928165154a 0x1e244e4876d0526)) (q (w 0x37c17187811302 0x26c1bb845f00d2 0x183c3c189e30516 0x21e00280410176) (w 0x11cc09b819319cd 0x332c24c83930ab6 0x2a944f883410182 0xddc22f82b5037e))) (w 0x8f800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15436562553),(2,180),(3,2080888),(4,1085496715363180634),(5,7932955736791659724959),(6,13825851550),(7,64641419521852573970057645351766310916),(8,72846451560878234374987866),(9,1148537216286769206),(10,1765473183786131486),(11,1603332600674885636),(12,22972025817643301749407765),(14,195718506160137),(15,140203437547703),(16,959382182841122972),(17,12483264570),(18,53),(19,14295834796),(20,1787965339641208836),(21,959377233092509849),(22,102266796179507),(23,118211795583124),(24,4169446102449175207977),(25,106664910119063),(26,12483272825),(27,72544183289048721295474809),(29,14295834717),(30,11275534473),(31,13423018121),(32,77077544301518802438266939),(33,972894628843135132),(34,118210990293150),(36,14295916634),(37,13577857546541316497456),(38,14943574136288721600516),(39,17047175289),(40,127008023158984),(41,492747644817365372364481719842048137379844),(42,208921505112189),(43,2804202359321729925138),(44,1441214007192543279),(45,14765695177),(46,117111478263929),(47,13691617436),(49,1040450275608273075),(50,208931101057069),(51,495454788386177066),(52,77077913371508265450414139),(53,117111008960661),(54,10920972431330021548057),(55,846779546430947482),(56,8523364153083834024085),(57,9372026974315730346184),(58,1441184870067068953),(59,14499451614501533876242),(60,1612428867082706982),(61,855784546662342809),(62,264946674236677399775751061508),(63,11275305000),(64,896305162396680778129825112099),(65,13356496669332036206634),(66,8670929084730360348836),(67,77077544220421573350776891),(68,16108069098),(69,26391030824968),(70,1396234096279511095),(71,103372566456960516887642199),(73,2080892),(74,117108257038457),(75,9408920470160737263775),(76,8117526769116479152281),(77,14362312790),(78,1044962122311262374),(79,140203906760762),(80,6288178397584968641874746172432434),(82,15168348343),(83,117279824591115033359122436),(84,7343118731659176033138053482995756),(85,84634990209957504590487560),(86,106664775852181),(87,487341180580966929187847308135758572101657),(89,1745107),(90,68727597654093),(93,13422788680),(94,15436054630),(95,36270652577777240387076114),(101,77077544360068350601519273),(103,297131906443057227474093228055),(105,140200283398255),(106,118210520359063),(110,492746647571849976694161589405597646864388),(111,16107143280),(112,17114734775),(114,12483231802),(115,1736828),(116,140203504681118),(121,140203907539157),(122,391858252256002070),(123,7951591023395503586659571220111385),(125,959366238378991769),(126,1053908290884829226),(128,10201563160),(129,68724040630308),(130,1015928),(131,12214829110),(133,17114734779),(135,15704490090),(137,1015813),(138,940945655644488522878473805828),(139,15237474523479162675251),(148,8154420249567115518105),(149,8855491097760222904423),(152,1657456615542980718),(154,1747438439814627332),(156,1612350795918270511),(158,175926021586973),(159,1612415118758232134),(167,1080992568865423471),(168,2877975834164675854366),(169,963880279742406727),(170,1769956437951479812),(171,140203773485214),(180,15168348338),(181,15975290243231277899801),(183,15503909065),(184,12618536800308528111647),(185,968391031967375534),(186,1657521483037859919),(189,1783467236833591300),(192,1297054836638056472),(193,1823999633479925764),(195,1805985234970443780),(204,1603451895807402019),(207,10773132750418941878306),(209,213860246470686),(210,36572699497683416791547923),(212,217708537167902),(213,215509513912350),(220,215509514051639),(221,732949363068065809792615391240),(225,100067236446375),(226,7933059317933486186649),(227,1783477685348655150),(233,225330175238654026754770034692),(235,7895769479477981831218),(238,72544109294885952004866184),(246,8707921660866949849258),(248,4612109407376003186762),(250,990910679573176501),(254,484619581513008380799553022050618581467140),(258,842272647731691668),(261,255041944849009797557095907332),(262,1787979085415464964),(263,307032101584111000490510352388),(265,972894631594729629),(266,170159960976382565622559508811757157294084),(268,71939646596776410226450632),(269,233653805047855),(271,1342104577746755623),(272,4036862314470587189362001745126859791847931934),(279,131957033582760),(281,131957033337000),(288,22971509232241996432949276),(289,131957033582792),(293,1736824),(301,1042379669033115437226862518276),(310,13020602547),(318,15436021862),(321,4095654622004349616158),(325,140203236450487),(328,6936791018366443921556),(331,10201530392),(336,1860088912900194386),(339,8523418196279563821224),(341,9408879919618994905257),(350,14362280022),(351,959367338091905177),(356,959370087005331609),(357,64382236690005368275009700),(359,101717040758936),(365,990910129816936596),(367,792315780175081872368882360324),(371,563012079989522473),(373,13422755912),(384,1040450275608215705),(397,990910679573143733),(418,202317723689007),(419,16107110512),(425,120960709206137),(431,14647034588035769851908),(436,1058467421688979645),(442,423388398590771222),(443,2089050),(447,45083936612374),(449,1459208065542299714),(454,12214796342),(459,15704457322),(465,5503336484),(466,983045),(467,11275272232),(477,4868357730335917194840709566234718),(486,1058470171541676210),(493,3080404),(494,68724980146226),(501,14832803930),(533,1441182120549802009),(557,1540281106178498585),(567,1148536116775182519),(570,1761491),(651,14429905049),(665,1396163717200535577),(705,563012082740985903),(708,8389165115),(716,132507057873052),(733,140201558532283),(793,1441220607819104301),(816,3547457),(819,991268),(826,563012083211010128),(831,27716632626),(841,28253503538),(846,3252501),(852,202317723713577),(860,3252517),(870,12617996332616565317657),(876,3383643),(887,3449143),(891,3383611),(903,27985068082),(906,3252549),(918,3449175),(929,3449189),(930,25502392379),(935,3449191),(939,3383659),(940,3416427),(942,3481963),(947,199023081144427),(950,3481969),(971,17113669695),(976,13135396861812385611816),(978,23891124265),(996,1148547113099509926),(1005,11806479219253901189161),(1042,129206912049330),(1054,7859159751647963676825),(1170,8120844338),(1172,8389361732),(1182,2916517),(1183,3383607),(1191,1612350796187099174),(1202,140203705983135),(1203,3481959),(1216,3383639),(1225,1540287703517159503),(1242,14430150806),(1248,3416445),(1252,3481897),(1258,17114734827),(1262,3514649),(1263,4464440851152175808532),(1265,3416421),(1274,2924841),(1278,2916357),(1285,14020088490508136546308),(1288,3481929),(1290,1148520721666203814),(1298,8389599324),(1307,124259244089522),(1315,107597386669564494705139740),(1322,12617996334815924117529),(1323,140203705983159),(1325,127008023158985),(1333,14832083065),(1343,202317723467817),(1362,1040435979809628329),(1363,563012083210747952),(1368,140203505017022),(1372,8389599292),(1378,117661971996755),(1397,508967237945057321),(1399,1441214007326769193),(1400,1657386792661942313),(1411,10920801280799883444249),(1429,120960709206164),(1440,68723436609562),(1453,100065961246871),(1465,1441220603456757785),(1486,3800421137436423536662),(1509,66526561099826),(1540,112162871140533),(1551,3416261),(1554,202317723713581),(1565,855784546662473897),(1571,68725651423282),(1591,14832804012),(1597,65289927178883674611581077),(1629,8781708649256550088871),(1638,9408879910273146044591),(1639,959382180894810260),(1641,1040449724778659998),(1646,140203705950367),(1649,140203236221103),(1654,1612347497383321641),(1675,3800421132487614603289),(1692,824258248953856148),(1702,6936804533563976687785),(1708,990909030104211609),(1721,954863187835805735),(1734,563012083210739753),(1741,11476992165),(1746,842274297536159913),(1761,23891517517),(1765,2449701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2476098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1841128b070301 0x18400e81ba80c3 0x61c0c186b50d8a 0xbe417b8359089a) (w 0x4c4577824714fe 0x37c043808f00fe 0x1984145809b00d2 0x278c3b689c91302)) (q (w 0x1e0c3c487810f1a 0xa4c02080bb0c1e 0x39a00ec1130a7a 0x26c3c0893f011a) (w 0x97c1bb8bcb0c1e 0x4027801d020e 0x5a000c0350046 0x714002401d93fa))) (q (q (w 0x18ac4f1801c8047 0x2ae430687831382 0x12341bd8102803b 0x64c10882f318de) (w 0x2dc26082bf0592 0x1246ac4035800a 0x23aa020c00507d6 0x2027c093012a)) (q (w 0x13e02780618216 0x12034c2b70009 0xc4c0024087856a 0x23e1888004811b) (w 0x12058c26b0009 0x940cf40b9851e 0x30e13480048177 0x1205bc0b70009)))) (q (q (q (w 0x9410740c59812 0x3365528004818f 0x1206bcc3b0009 0x356400240d98596) (w 0x38e69c800481b7 0x12076cd4d0009 0x4a400240ef9b4a 0x3e6102800481e3)) (q (w 0x90203dc07b0009 0x1bc00240ff804a 0x2ae01280aa80df 0x12081c2130009) (w 0x2b4002410984da 0x44615f8004815b 0x12035c06b0009 0x3ec0024119854e))) (q (q (w 0x46e155800481f7 0x1208ec2910009 0x7d4002411f8636 0x48e41e80048243) (w 0x12092c3cd0009 0x18c0024085810a 0x9601281fc80c7 0xb6a002c0710009)) (q (w 0x23ac038c0b714d6 0x6e40cc412786ee 0x1940ba815501fe 0x27043b68967127e) (w 0x1e243c0866713c6 0x22941ed88e10f06 0x13a427587cb11ca 0x72c5128129809e))))) (q (q (q (q (w 0x4b628b812700e2 0x5d40ea83c31415 0x259c53f85351ae6 0x278c4e0876d1392) (w 0x1f2c47288e1048e 0x183c09487830f12 0x1c4027812d144a 0xc02093c517024e)) (q (w 0x12d400088eb19c6 0x2392038c071024e 0xddc4754127809e 0xce403d80e88253) (w 0x104094407b803e 0x2c429681248083 0x1ec01a88ea81d3 0x1c446e40358002))) (q (q (w 0x278c3d08924824b 0x1e0c4e0862d0612 0x145424b41298c2a 0x6e41ac818102be) (w 0x1aa41238a7f0862 0x1c456280eb0252 0x1e044c087890eda 0x1ae40aa878d0cc2)) (q (w 0xc240c386b502f6 0x18543c189c10c5a 0x13ac3e58127016a 0x49401a88a5144a) (w 0x3ea01ac041012a 0x45a020c0010162 0x10407340718416 0x4f40634041806a)))) (q (q (q (w 0x44c00082d315de 0xd402780df048e 0xc943d28535081a 0x16b401a80930c92) (w 0x1e243b68a7f0262 0x1984020807f01be 0x183c3c189e30f1a 0x3e201ac035009e)) (q (w 0xbc4da804196b6 0x1e2027c53100d6 0x21c50a8339034e 0x307c24140798002) (w 0x289430784e70f06 0x28942738352812b 0x5c22f88f8818f 0x14dc07f818d0cfe))) (q (q (w 0x18b40a18dc300ca 0x1e044f189c113fa 0x72c3078a250f06 0xcc0ab4017818e) (w 0xce429882ad0c92 0xce0588087014a 0x218447980f711dd 0x19fc04a845f0026)) (q (w 0x3fc0aa818d0166 0x24fc01a853700ca 0xddc51284eb09d2 0x1e043c489671382) (w 0x183c3c189e313fa 0x72c00089d50066 0x20a009c017018e 0x62c33f845f09ae)))))) (q (q (q (q (q (w 0x14dc03280ff031a 0x27043ac84eb09d2 0xce3c1878113c6 0x72c009860f144a) (w 0x4e00b8377018e 0x295c452408391d6 0x6340ad80f702ae 0x4d40aa80ff0346)) (q (w 0x86c49f806502ea 0x278c4e0876d12ce 0x1e0c3c4878109d6 0x184c05a8a250cce) (w 0x1f2c42f88e511c2 0xddc0e580350002 0x256009808313aa 0x2a2075c0610105))) (q (q (w 0x229418481830dae 0x1f2c47288e111c6 0x1e24274875912ce 0x183c51281430f06) (w 0x25400f80eb1572 0xb4c009808306ee 0x7cc0f640138002 0x120c090811f00be)) (q (w 0x40c2cc8a2509ce 0x17e00084690952 0x3140378d9b0109 0x2c402480110012) (w 0x23e405788da8013 0x16c01a888710de 0x259c50889c909ce 0x1e0448689810f12)))) (q (q (q (w 0x4c00485df0c1e 0x23ac512800100be 0x139c02d80728013 0x552008c009144a) (w 0x1aa405a801516e6 0x243448d82470f4a 0x4447c845b110e 0x1db44c0866113fa)) (q (w 0x1e243c0878d13c6 0x21bc009860f0f06 0x23ac00e80350012 0x2444ef83828013) (w 0x83406e89250006 0x21bc48a819519da 0x1c540518887121a 0x259c0bd80b90a6a))) (q (q (w 0x64c00d89e30eb2 0x13a427582f30612 0x2ae433387830f12 0x2c41698613144a) (w 0x2400980350002 0x24f406c4003803a 0x4603080028013 0x28dc595853100d5)) (q (w 0x2c404240158162 0x18b4179893d0037 0x18343c189e31382 0x5f405540498002) (w 0x4541e181ab0d3a 0x29fc10d815502f6 0x21e418481750a6a 0x13ac472885f11c2))))) (q (q (q (q (w 0x27f4512862d09d2 0x27043b6896713ba 0x1e0c3c4878b13c6 0x4c01a80490c1e) (w 0x126008800306ee 0x1e0c4f18009006d 0x7c55c860f05e6 0x405880110092)) (q (w 0x692001c0030026 0x24940ca80570032 0x14d422f853706fa 0x221c43788db11f2) (w 0x13a402e80c70612 0x27043168143003a 0x183c512878313c6 0x264758035002e))) (q (q (w 0x22002c0051655 0xcc307401180c2 0x2894273800506ee 0x2c4001800901d2) (w 0x4640b440058002 0x2c400281cb059e 0xc074801f006a 0x282002c0010012)) (q (w 0x338c4528cd30f42 0x17444b28a5708ea 0x2292009c0010396 0x4c56280cb0252) (w 0x1ae417980010396 0xddc05a830902f6 0x4e55c830b0f96 0x10c42e0806d0229)))) (q (q (q (w 0x4c43c8a7f0d52 0x272449f81550ebe 0x2d44f189c10eda 0x1e0455c830b0612) (w 0x217c47287830f12 0x14f42bd860d0f96 0xc002800906ee 0x2ea001c011006a)) (q (w 0x22943ac87a10102 0x13435d88e30cce 0x1e0c4e089e313fa 0x7c51283090c1e) (w 0x2400083771572 0x3a009c003000a 0x29c00982470856 0x239447188a50612))) (q (q (w 0x198427489fd10be 0x50c4f189c10eda 0x1e0c3c4878d144a 0xc00f860f1572) (w 0x241bb80050022 0x24c001c0350002 0x26000810b000b 0x2c451b846f009d)) (q (w 0x1c2007c001006a 0x249409c826104c6 0x1e422f845b020e 0x259c089800f0136) (w 0x183c3c089810f12 0x2f406f80350202 0xc004809306ee 0x87c6e580ba8023))))))) (q (q (q (q (q (q (w 0x15fc29b81070366 0x53c00f8c25129e 0xb4c0e58011021e 0x1e0c3ac89e30002) (w 0x183c3c489670eda 0x2404980bd01be 0x12f41f240118006 0x2bc41c98153088e)) (q (w 0x1e244b3876d027e 0x1fc05e80df0c1e 0x8bc01a803d0006 0x45a009c0090022) (w 0x6a40838029073e 0x249400985b701a6 0x26c22f845b1326 0x26040898001001e))) (q (q (w 0xd4080860f0f02 0x24c1bb80bd01be 0x4aa007c0030012 0x24c008800f003e) (w 0x240018001017a 0x4652d8050801f 0x24940e3835f0931 0x26c22f8a550192)) (q (w 0x14d41a281070022 0xddc074810f003e 0x1db44c0800f000a 0x1e0c3c4878113c6) (w 0x400480df0c1e 0xc01a81010226 0x414000c00301ce 0x1600083a48007)))) (q (q (q (w 0x42424483690239 0x3ec26080db199e 0xa004c0b70166 0x4003400f8b12) (w 0x4e3ae87668023 0x412580f30021 0x18c427380da802f 0x3943c980b305f6)) (q (w 0x117c070810b0542 0x441bb8017057a 0x4200cc0010006 0xdfc04f401d81c2) (w 0x117c00c82970192 0xe341bb8017057a 0x5e0008011003a 0xc072802d07b9))) (q (q (w 0xddc00340198002 0x5c125401d8002 0x41a340178002 0xcfc06b4033802e) (w 0x1141a0800a806b 0x2e01a80870186 0x406180fb0495 0x1db40ba80be806f)) (q (w 0x160c0b5835d0e9e 0x1e6c3cf826704ca 0xbcc072806b0f32 0x3bc071862b188e) (w 0x8402184e701da 0x12f4059810300b6 0x117c043827d0186 0xdc14b8377057a))))) (q (q (q (q (w 0x401980070016 0x2e000824b0006 0x14dc0c981110495 0x3943a287990e86) (w 0xc000800700f6 0xf602a8002806f 0x29fc5b9840d148d 0x1db4330853502ea)) (q (w 0x1e6c3cf87430e9e 0xef413e803d0f32 0xe9c01b8297048e 0x401980030016) (w 0x392005c0010496 0xab44e083390e8a 0x2e742a280c10e9a 0x5cc15e845f073a))) (q (q (w 0x2cc01f81dd034e 0xddc13e80c301f6 0x21c005824305d6 0xc0008007006a) (w 0x41254035802e 0x36343cb82e6806f 0xe9c23780e505f6 0x40038037006a)) (q (w 0x26201fc0030066 0x2fa022c07b01e2 0xdf42da826702d6 0x36341ee879f0b06) (w 0x117c3a282fb001e 0x91c01c808b032a 0xc019800104fa 0x54439681708093)))) (q (q (q (w 0x2a9c17387990b6a 0x6c17985830c5a 0x22c0c9804901ca 0xe5c02282970072) (w 0x91c01f82bd0062 0xbac01b8035074e 0x9f400383770016 0xc01980010526)) (q (w 0xb5c0c581d28017 0x1db437b853702ea 0x1e4c2c187430e9e 0x2d041ee87990f36) (w 0xb43a282fb064e 0x2c1c6827d01ca 0xcc002800706ee 0x10200dc0010006))) (q (q (w 0x26d4637806b01aa 0x2c40058015104a 0x23c04240158036 0x2c408180210086) (w 0xb600d80b3097a 0x13439f86bb0f41 0x1e6408b82950c66 0x96c07a8b9d0e12)) (q (w 0x32401682eb073a 0xe340e58009052e 0xaf422f827d0016 0x140038377002a) (w 0xb600080330006 0xc629b89f503a1 0x36c1758d17052d 0x23c04685030042)))))) (q (q (q (q (q (w 0xc40c980d9018a 0xe9c12381b10166 0xe3400a82bd005a 0x6c058827d0016) (w 0xba00ac0330002 0x40c63d8b5b01f2 0x25c01184a9136a 0x1c00d80b108d2)) (q (w 0xe5c2d78aeb074e 0x2c1c6827d002a 0x8e0198001002e 0x282c10b80130f35) (w 0x5d402585e3047a 0x16bc044874d0ed2 0x23c13e8015072e 0xcc00180050036))) (q (q (w 0x1aea009c0170002 0x270438787a1009a 0x840fd801313c6 0xaf422f81030086) (w 0x12f41de800706ee 0x16bc57583a70046 0xe3413e8015072e 0x400180050016)) (q (w 0x8541dd40138066 0xa5c059801305d6 0xe9c01182bd01f6 0x541cb85af15d6) (w 0xddc005838d04fa 0xc00d80b1000e 0x5c00080050066 0x14f4003c0010496)))) (q (q (q (w 0x28dc25480628017 0x1e643778533057a 0xe3400482970e8a 0x4003852d014a) (w 0x4072824b0006 0x24074824a8013 0x432004c001000e 0x1f240bc82a9015a)) (q (w 0xea422283fd06ae 0x3334558800d064a 0xe9c12384cb00d2 0x174466e80c30012) (w 0x360198001000e 0xa5c03a80590505 0x111c218838d001a 0x1db43308a7f0fb6))) (q (q (w 0xbec6c6879b0f3e 0x241d3857b0e8a 0xcc00580e50022 0x32ea005c0030002) (w 0x1f6c1c6828b0432 0x15543a2879f0cc2 0x14b4072800b0466 0x442e88009074e)) (q (w 0xcc0018001000e 0x2ac4008400b802e 0xcec0e1400d800e 0x24006800b0672) (w 0xea411940138022 0x16ec00987c9013a 0x14b4008800b001a 0x2600380170012))))) (q (q (q (q (w 0x2e0048001072d 0x552006ca5b000d 0x29fc0d58b73081a 0xe9c0b587a5048e) (w 0x64088811b052e 0x117c2d985b101ca 0x19843cd876d057a 0x14dc0c985350f3e)) (q (w 0x3401e87990e86 0x2c0198003000a 0x440038001003a 0x370c28a81f08027) (w 0x1f403b80530356 0x14d422f85b30b62 0x2c0028003003a 0x23c01540158066))) (q (q (w 0xb7c14b40178246 0x11c099830b002e 0xc0008033000a 0x540fd8026802f) (w 0xe343cb8263002e 0x63400982d3003e 0x198429b82550326 0x1e7c3a186930eba)) (q (w 0x117c01e87990f36 0x42d8800d057a 0x7400580090022 0x144003400d8066) (w 0xdf401483748027 0x7415e82eb0a6a 0xa200ac001000a 0x260433f849d072a)))) (q (q (q (w 0x145406880150e7e 0x4d40bd838d0346 0x13ac2748309003e 0x1d14315862d01ca) (w 0x117c17585b30b62 0x140068013057a 0x240088001003a 0x56019800b0006)) (q (w 0x99c0888171017d 0x16cc2d880e50032 0x400e82bd08be 0x125a00bc0330016) (w 0xe3401480cf038e 0x6341be8017003e 0x1a4c29b85350326 0x543cc87430e5a))) (q (q (w 0xbac00982bd08be 0x742d985b1001a 0x2400880050002 0x1a006c0330016) (w 0x34125401382de 0x14401b400d8002 0x62009c0070026 0x3946c683a70236)) (q (w 0x4c15e845f001a 0xc0008011000e 0x14d200ac01d0066 0x1d0c3ac830900a6) (w 0x91c3b58769154e 0x984169800d0d52 0x13ac00f838d04c6 0xcc005800509d2)))))))) (q (q (q (q (w 0x24000801d0006 0x1ae40e340178022 0x30941a280250176 0x1db436c85370d52) (w 0x1e643cd87930e86 0x34130803b0c56 0x7c1c683bd057a 0x1400e8013002a)) (q (w 0x24001800b0066 0x3fa00ac0110002 0x13a400dc18b0d52 0xe8c0ff876b09d6) (w 0x540338693188e 0x4c15e845f001a 0x74001800b0066 0x56000824b0002))) (q (q (w 0x1bdc0b583250441 0x3340f281e90eba 0x1e6c3c9879f06fa 0x3c14b83a701fa) (w 0x1146c682fb0e8a 0x4c17582bd001a 0x240728015006e 0x1c0058001003a)) (q (w 0x6400880330006 0x7400982bd08be 0x135436640078002 0x117c3ab89810afa) (w 0x14da007c00b003a 0x1cfc3c9806501fe 0xe9c07d8297001e 0xaf40068261002e)))) (q (q (q (w 0xe3405880370026 0x13a42758007003e 0x2400e80010006 0x1dac00d400f8022) (w 0x19c34983a303fe 0x3427584e9001e 0xcc00982bd08be 0x400e80030016)) (q (w 0xa41a281c6801f 0xdf4396876d092a 0x75c3cc879b077e 0x3c31586751252) (w 0xbac003801f071a 0x4c15e845f002a 0x2c019801d001a 0x240008003000a))) (w 0x22 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  intro h28 h32 h42 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h81 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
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
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476098 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3951,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1069 6),Z1895,(R u57 Z2928 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4044,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R Z1295 u28 28) u58 58),Z2161,Z3372⟩,⟨⟨Z566,Z4138,Z566,Z566⟩,Z1490,Z2365,Z3611⟩,⟨(R Z761 u48 48),(R u50 Z1705 50),(R (R (R Z2725 u49 49) u54 54) u61 61),Z3858⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3976,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z417,Z4063,Z417,Z417⟩,(R (R Z1347 u28 28) u59 59),(R (R Z2219 u111 111) u123 123),Z3427⟩,⟨⟨Z612,(R Z4167 u63 63),Z612,Z612⟩,(R Z1531 u96 96),(R u112 (R Z2482 u111 111) 112),Z3670⟩,⟨Z882,Z1763,Z2794,Z3881⟩⟩,⟨⟨⟨Z190,Z4003,Z190,Z190⟩,(R u32 Z1172 32),(R u71 Z2000 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,Z1415,(R u112 Z2262 112),Z3500⟩,⟨(R u6 Z650 6),Z1579,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3776⟩,⟨Z942,Z1803,(R Z2832 u63 63),Z3910⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4022,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1231 57),(R u57 Z2078 57),Z3317⟩,⟨⟨Z516,(R Z4117 u42 42),Z516,Z516⟩,Z1457,(R (R Z2326 u111 111) u125 125),Z3563⟩,⟨(R u7 Z694 7),(R u1 Z1647 1),Z2680,Z3823⟩,⟨Z1003,Z1848,Z2869,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3958 u42 42),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u70 Z1093 70),Z1905,(R u121 Z2944 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4048,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1317 u122 122),(R Z2167 u122 122),Z3378⟩,⟨⟨Z574,Z4155,Z574,Z574⟩,(R u32 Z1496 32),(R u112 Z2369 112),Z3616⟩,⟨(R u1 Z795 1),Z1730,Z2745,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1132,Z1958,Z3158⟩,⟨⟨Z433,Z4068,Z433,Z433⟩,Z1365,(R u112 Z2250 112),Z3437⟩,⟨Z622,(R u32 Z1536 32),(R u112 (R Z2486 u111 111) 112),Z3716⟩,⟨Z900,Z1778,(R Z2804 u114 114),Z3898⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4007,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1186,Z2014,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z484,(R Z4089 u63 63),Z484,Z484⟩,(R Z1422 u96 96),(R u112 Z2266 112),Z3509⟩,⟨(R u70 Z667 70),(R Z1585 u96 96),Z2621,Z3783⟩,⟨(R Z950 u81 81),(R (R Z1824 u44 44) u52 52),Z2837,Z3916⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4028,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1246 121),(R u121 Z2093 121),Z3321⟩,⟨⟨Z526,(R Z4121 u42 42),Z526,Z526⟩,Z1468,Z2337,Z3570⟩,⟨(R u7 Z706 7),(R u65 Z1673 65),Z2690,Z3827⟩,⟨Z1022,Z1852,(R (R (R Z2885 u52 52) u54 54) u64 64),(R Z3937 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3962,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),(R u6 Z1923 6),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z382 1),Z4053,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1321 u122 122),Z2181,Z3385⟩,⟨⟨Z578,Z4159,Z578,Z578⟩,Z1512,Z2380,Z3625⟩,⟨(R u1 Z806 1),(R Z1745 u114 114),(R Z2751 u125 125),Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1150 71),(R u7 Z1968 7),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨Z454,Z4074,Z454,Z454⟩,(R Z1373 u123 123),(R u112 Z2254 112),Z3469⟩,⟨(R Z632 u69 69),Z1546,(R u121 Z2531 121),Z3722⟩,⟨Z907,Z1786,Z2809,Z3902⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4011,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1213 u96 96),(R Z2035 u48 48),Z3295⟩,⟨⟨Z493,Z4107,Z493,Z493⟩,(R Z1427 u96 96),Z2273,Z3515⟩,⟨(R u70 Z674 70),(R u32 (R Z1608 u28 28) 32),Z2639,Z3789⟩,⟨(R (R Z973 u28 28) u52 52),Z1833,Z2843,Z3920⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4032,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1258 121),(R u121 Z2102 121),Z3327⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4127,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R Z1480 u125 125),(R u112 Z2356 112),Z3577⟩,⟨(R u71 Z720 71),(R u65 Z1681 65),(R Z2694 u114 114),Z3831⟩,⟨Z1034,(R Z1874 u5 5),Z2896,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3971,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z3095⟩,⟨⟨(R u65 Z402 65),Z4059,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1343 u28 28),(R (R Z2194 u44 44) u59 59),Z3403⟩,⟨⟨Z590,Z4163,Z590,Z590⟩,Z1517,(R u112 Z2473 112),Z3644⟩,⟨(R u50 Z858 50),Z1751,Z2783,Z3876⟩⟩,⟨⟨⟨Z161,(R Z3994 u42 42),Z161,Z161⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z466,(R Z4079 u42 42),Z466,Z466⟩,Z1405,Z2258,Z3491⟩,⟨(R u6 Z642 6),Z1573,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3746⟩,⟨Z921,Z1797,Z2818,Z3906⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4015,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1223 57),(R u112 Z2054 112),(R u112 Z3302 112)⟩,⟨⟨Z507,Z4111,Z507,Z507⟩,(R Z1451 u61 61),(R Z2297 u61 61),Z3539⟩,⟨Z682,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2645 u123 123),Z3803⟩,⟨Z998,Z1842,Z2850,Z3929⟩⟩,⟨⟨⟨Z315,(R Z4037 u42 42),Z315,Z315⟩,Z1274,(R u121 Z2109 121),Z3335⟩,⟨⟨Z559,(R Z4131 u63 63),Z559,Z559⟩,(R u32 Z1484 32),Z2360,Z3591⟩,⟨Z739,Z1687,(R Z2699 u114 114),Z3839⟩,⟨(R (R Z1053 u69 69) u81 81),Z1886,Z2906,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3952,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1074 6),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4045,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1296,(R Z2164 u122 122),Z3373⟩,⟨⟨Z569,(R Z4139 u63 63),Z569,Z569⟩,(R u32 Z1492 32),(R u112 Z2366 112),Z3613⟩,⟨(R u112 Z772 112),(R Z1715 u42 42),Z2729,Z3859⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3977 u63 63),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z421,Z4065,Z421,Z421⟩,Z1350,(R Z2220 u123 123),Z3432⟩,⟨Z616,(R Z1533 u96 96),(R u112 (R Z2483 u111 111) 112),Z3689⟩,⟨(R (R Z894 u81 81) u114 114),Z1768,(R Z2800 u114 114),Z3895⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4004,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1174 32),(R u71 Z2003 71),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,Z1416,Z2263,Z3501⟩,⟨(R u6 Z653 6),(R Z1581 u96 96),(R (R Z2617 u49 49) u52 52),Z3778⟩,⟨(R Z945 u81 81),Z1812,Z2834,Z3911⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4023,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u57 Z1232 57),(R u57 Z2080 57),Z3318⟩,⟨⟨Z519,(R Z4118 u42 42),Z519,Z519⟩,Z1460,(R Z2327 u125 125),Z3564⟩,⟨(R u7 Z697 7),(R u1 Z1649 1),Z2681,Z3824⟩,⟨Z1004,Z1849,(R (R (R Z2880 u52 52) u54 54) u64 64),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3959,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z370 1),Z4049,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1318 u122 122),(R Z2168 u122 122),Z3380⟩,⟨⟨Z575,Z4156,Z575,Z575⟩,(R u32 Z1497 32),(R u112 Z2371 112),Z3618⟩,⟨(R u1 Z798 1),(R Z1742 u114 114),(R Z2747 u125 125),Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3984,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1144 71),(R u7 Z1962 7),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z446 u42 42),Z4071,(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1370 u123 123),Z2251,Z3439⟩,⟨Z625,(R u32 Z1537 32),(R u112 Z2487 112),Z3718⟩,⟨Z902,Z1780,(R Z2805 u114 114),Z3899⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4008,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,Z2017,Z3291⟩,⟨⟨Z486,(R Z4102 u42 42),Z486,Z486⟩,(R Z1423 u96 96),(R u112 Z2267 112),Z3510⟩,⟨(R u70 Z668 70),(R u32 Z1589 32),Z2623,Z3784⟩,⟨Z951,(R (R Z1825 u44 44) u52 52),Z2839,(R Z3917 u42 42)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4029,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1249 121),(R u121 Z2096 121),Z3323⟩,⟨⟨Z527,(R (R Z4122 u42 42) u63 63),Z527,Z527⟩,(R Z1476 u125 125),Z2339,Z3572⟩,⟨Z709,(R u65 Z1675 65),Z2691,Z3828⟩,⟨(R Z1025 u5 5),Z1860,Z2886,(R Z3938 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3967,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u70 Z1102 70),(R u70 Z1935 70),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z391,Z4054,Z391,Z391⟩,Z1322,Z2185,Z3386⟩,⟨⟨Z579,Z4160,Z579,Z579⟩,Z1513,Z2393,Z3633⟩,⟨Z845,Z1746,(R Z2752 u125 125),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3991,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1152 71),(R u7 Z1976 7),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z457,Z4075,Z457,Z457⟩,(R Z1374 u123 123),(R u112 Z2255 112),Z3470⟩,⟨Z633,(R Z1560 u63 63),(R (R Z2537 u81 81) u114 114),Z3724⟩,⟨Z913,Z1789,Z2810,Z3903⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4012,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1215 u96 96),(R u112 Z2042 112),(R u112 Z3296 112)⟩,⟨⟨Z496,Z4108,Z496,Z496⟩,Z1428,Z2276,Z3517⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2641 u123 123),Z3791⟩,⟨(R (R Z975 u28 28) u52 52),Z1837,Z2846,Z3921⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4033,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),(R u121 Z2104 121),Z3328⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4128,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1481,(R u112 Z2357 112),Z3578⟩,⟨(R u71 Z723 71),(R u65 Z1682 65),(R Z2695 u114 114),Z3833⟩,⟨Z1039,(R Z1875 u5 5),Z2897,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3972,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z3096⟩,⟨⟨(R u65 Z405 65),Z4060,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨⟨Z596,(R Z4164 u63 63),Z596,Z596⟩,Z1525,(R u112 Z2477 112),Z3653⟩,⟨(R u50 Z860 50),Z1752,Z2787,Z3877⟩⟩,⟨⟨⟨Z187,Z3995,Z187,Z187⟩,Z1158,(R u71 Z1991 71),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z468,Z4080,Z468,Z468⟩,Z1409,Z2259,Z3495⟩,⟨(R u6 Z644 6),Z1575,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3756⟩,⟨Z924,Z1798,Z2819,Z3907⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4017,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1225 57),Z2060,(R u112 Z3304 112)⟩,⟨⟨Z510,(R Z4112 u63 63),Z510,Z510⟩,(R Z1452 u61 61),(R Z2302 u61 61),Z3546⟩,⟨Z686,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2646 u123 123),Z3805⟩,⟨Z1000,Z1844,Z2855,Z3930⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4038,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R Z1291 u28 28) u58 58),Z2152,Z3337⟩,⟨⟨Z560,Z4134,Z560,Z560⟩,(R u32 Z1485 32),Z2361,Z3593⟩,⟨(R u32 Z742 32),Z1693,Z2700,Z3840⟩,⟨Z1057,Z1889,Z2909,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3956,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u70 Z1089 70),(R Z1901 u69 69),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4046,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1301,Z2165,Z3375⟩,⟨⟨Z570,Z4153,Z570,Z570⟩,(R u32 Z1493 32),(R u112 Z2367 112),Z3614⟩,⟨(R u112 Z778 112),Z1721,Z2733,Z3860⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3978 u63 63),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z424,(R Z4066 u42 42),Z424,Z424⟩,Z1351,(R (R Z2221 u111 111) u123 123),Z3434⟩,⟨Z618,Z1534,(R u112 (R Z2484 u111 111) 112),Z3690⟩,⟨(R (R Z896 u81 81) u114 114),Z1774,(R Z2801 u114 114),Z3896⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4005,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u32 Z1178 32),(R Z2005 u111 111),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z480,Z4087,Z480,Z480⟩,Z1417,Z2264,Z3505⟩,⟨(R u70 Z661 70),(R Z1582 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3780⟩,⟨(R Z947 u81 81),(R (R Z1820 u44 44) u52 52),Z2835,Z3912⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4026,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u57 Z1234 57),(R u57 Z2081 57),Z3319⟩,⟨⟨Z521,(R Z4119 u42 42),Z521,Z521⟩,Z1465,(R (R Z2328 u111 111) u125 125),Z3566⟩,⟨(R u7 Z703 7),(R Z1661 u49 49),Z2682,Z3825⟩,⟨Z1013,Z1850,(R (R (R Z2881 u52 52) u54 54) u64 64),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3960,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1097 70),(R u6 Z1918 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z373 1),Z4051,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1319 u122 122),(R Z2169 u122 122),Z3382⟩,⟨⟨Z576,(R Z4157 u63 63),Z576,Z576⟩,Z1500,Z2372,Z3619⟩,⟨(R u1 Z800 1),(R Z1743 u114 114),(R Z2748 u125 125),Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3986,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z450,Z4072,Z450,Z450⟩,(R Z1371 u123 123),Z2252,Z3446⟩,⟨(R Z627 u69 69),(R u32 Z1539 32),(R u121 Z2525 121),Z3719⟩,⟨Z903,Z1783,Z2806,Z3900⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4009,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1202,Z2023,Z3292⟩,⟨⟨Z487,Z4103,Z487,Z487⟩,(R Z1424 u96 96),(R u112 Z2268 112),Z3512⟩,⟨(R u70 Z670 70),(R u32 Z1595 32),Z2626,Z3786⟩,⟨Z952,Z1828,Z2840,(R Z3918 u42 42)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4030,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1252 121),(R u121 Z2098 121),Z3325⟩,⟨⟨Z528,Z4123,Z528,Z528⟩,(R Z1477 u125 125),(R (R Z2351 u42 42) u48 48),Z3574⟩,⟨(R u71 Z714 71),(R u65 Z1676 65),Z2692,Z3829⟩,⟨(R Z1027 u5 5),Z1866,Z2890,Z3940⟩⟩⟩,⟨⟨⟨⟨Z35,Z3968,Z35,Z35⟩,(R u70 Z1103 70),(R u70 Z1938 70),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),Z4057,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1333,(R (R Z2191 u44 44) u59 59),Z3388⟩,⟨⟨Z580,(R Z4161 u63 63),Z580,Z580⟩,Z1514,Z2395,Z3635⟩,⟨(R u50 Z849 50),Z1748,Z2781,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3992,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1153 71),(R u7 Z1977 7),Z3199⟩,⟨⟨Z460,(R Z4076 u63 63),Z460,Z460⟩,Z1403,(R u112 Z2256 112),Z3472⟩,⟨(R u6 Z635 6),Z1571,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3733⟩,⟨Z916,Z1794,Z2812,Z3904⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4013 u63 63),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1216,(R u112 Z2045 112),(R u112 Z3298 112)⟩,⟨⟨Z504,Z4109,Z504,Z504⟩,Z1439,Z2278,Z3522⟩,⟨(R u70 Z677 70),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2642 u123 123),Z3792⟩,⟨(R (R Z976 u28 28) u52 52),Z1839,Z2847,Z3922⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4034,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1263 u81 81),(R u121 Z2106 121),Z3331⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4129,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u32 Z1482 32),(R u112 Z2358 112),Z3579⟩,⟨(R u71 Z726 71),(R u65 Z1684 65),(R Z2696 u114 114),Z3835⟩,⟨Z1045,Z1880,Z2903,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3973,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z3097⟩,⟨⟨(R u65 Z411 65),Z4061,(R u65 Z411 65),(R u65 Z411 65)⟩,(R (R Z1345 u28 28) u59 59),(R Z2196 u59 59),Z3415⟩,⟨⟨Z599,Z4165,Z599,Z599⟩,Z1526,(R u112 Z2478 112),Z3656⟩,⟨(R u50 Z863 50),Z1754,Z2788,Z3878⟩⟩,⟨⟨⟨Z188,Z3996,Z188,Z188⟩,Z1163,(R u71 Z1994 71),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,Z1410,(R u112 Z2260 112),Z3496⟩,⟨(R u6 Z647 6),Z1576,Z2594,Z3763⟩,⟨Z929,Z1799,(R Z2830 u63 63),Z3908⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4018,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1226 57),Z2064,(R u112 Z3307 112)⟩,⟨⟨Z512,(R Z4113 u42 42),Z512,Z512⟩,(R Z1453 u61 61),(R (R Z2323 u111 111) u125 125),Z3547⟩,⟨(R u7 Z688 7),Z1640,Z2678,Z3806⟩,⟨Z1001,Z1846,Z2857,Z3931⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4039,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R Z1292 u28 28) u58 58),Z2156,Z3339⟩,⟨⟨Z564,Z4136,Z564,Z564⟩,Z1487,Z2362,Z3596⟩,⟨(R u32 Z745 32),(R u50 Z1696 50),(R (R (R Z2721 u49 49) u54 54) u61 61),Z3841⟩,⟨(R u6 Z1060 6),Z1890,Z2910,Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3957 u42 42),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u70 Z1091 70),(R Z1904 u69 69),(R u121 Z2943 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4047 u63 63),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1307,(R Z2166 u122 122),Z3376⟩,⟨⟨Z572,Z4154,Z572,Z572⟩,(R u32 Z1494 32),(R u112 Z2368 112),Z3615⟩,⟨(R Z786 u96 96),Z1724,Z2738,Z3861⟩⟩,⟨⟨⟨Z88,Z3980,Z88,Z88⟩,(R u7 Z1130 7),Z1952,(R Z3103 u123 123)⟩,⟨⟨Z427,Z4067,Z427,Z427⟩,Z1354,(R (R Z2222 u111 111) u123 123),Z3436⟩,⟨Z619,(R u32 Z1535 32),(R u112 (R Z2485 u111 111) 112),Z3696⟩,⟨Z898,Z1777,(R Z2802 u114 114),Z3897⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4006,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u32 Z1181 32),Z2011,(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z481,Z4088,Z481,Z481⟩,Z1421,Z2265,Z3508⟩,⟨(R u70 Z664 70),(R Z1583 u96 96),(R (R Z2619 u52 52) u59 59),Z3782⟩,⟨(R Z948 u81 81),(R (R Z1823 u44 44) u52 52),Z2836,Z3915⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4027,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u57 Z1235 57),(R u57 Z2083 57),Z3320⟩,⟨⟨Z522,(R Z4120 u42 42),Z522,Z522⟩,Z1466,Z2329,Z3568⟩,⟨(R u7 Z704 7),(R u65 Z1670 65),Z2683,Z3826⟩,⟨Z1019,Z1851,(R (R Z2884 u52 52) u64 64),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3961,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R u6 Z1920 6),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z376 1),(R Z4052 u42 42),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1320 u122 122),Z2170,Z3384⟩,⟨⟨Z577,Z4158,Z577,Z577⟩,Z1506,Z2374,Z3620⟩,⟨(R u1 Z804 1),(R Z1744 u114 114),(R Z2750 u125 125),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3987,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1148 71),(R u7 Z1967 7),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z451,Z4073,Z451,Z451⟩,(R Z1372 u123 123),Z2253,Z3467⟩,⟨(R Z628 u69 69),(R u32 Z1540 32),(R u121 Z2528 121),Z3721⟩,⟨Z905,Z1784,Z2807,Z3901⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4010,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1210 u96 96),(R Z2033 u48 48),(R u112 Z3293 112)⟩,⟨⟨Z490,Z4104,Z490,Z490⟩,(R Z1426 u96 96),Z2269,Z3514⟩,⟨(R u70 Z673 70),(R u32 Z1601 32),Z2633,Z3787⟩,⟨Z954,Z1831,Z2841,Z3919⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4031 u63 63),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1255 121),(R u121 Z2100 121),Z3326⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4126,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1479 u125 125),(R (R Z2355 u42 42) u48 48),Z3575⟩,⟨(R u71 Z717 71),(R u65 Z1679 65),Z2693,Z3830⟩,⟨Z1032,Z1869,Z2891,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3970,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1105,(R u70 Z1940 70),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z399 65),Z4058,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1336,(R (R Z2193 u44 44) u59 59),Z3390⟩,⟨⟨Z583,Z4162,Z583,Z583⟩,Z1516,(R u112 Z2472 112),Z3639⟩,⟨(R u50 Z854 50),Z1749,Z2782,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3993 u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1155 71),(R u7 Z1978 7),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z463,Z4078,Z463,Z463⟩,Z1404,Z2257,Z3488⟩,⟨(R u6 Z638 6),Z1572,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3735⟩,⟨Z919,Z1795,Z2813,Z3905⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4014 u63 63),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u57 Z1220 57),(R u112 Z2051 112),Z3301⟩,⟨⟨Z506,Z4110,Z506,Z506⟩,(R Z1450 u61 61),Z2281,Z3524⟩,⟨(R u70 Z679 70),(R (R u32 Z1611 32) u64 64),(R Z2644 u123 123),Z3801⟩,⟨(R (R Z977 u28 28) u52 52),Z1841,Z2849,Z3928⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4036,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,(R u121 Z2107 121),Z3333⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,(R u32 Z1483 32),(R u112 Z2359 112),Z3589⟩,⟨(R u71 Z729 71),(R u65 Z1685 65),(R Z2697 u114 114),Z3837⟩,⟨(R (R Z1051 u69 69) u81 81),Z1883,Z2904,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3974,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u65 Z412 65),(R Z4062 u63 63),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2217 u111 111) u123 123),Z3417⟩,⟨⟨(R Z602 u5 5),(R Z4166 u63 63),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1528 u96 96),(R u112 Z2480 112),Z3658⟩,⟨Z866,Z1760,Z2793,Z3879⟩⟩,⟨⟨⟨Z189,Z3998,Z189,Z189⟩,(R u32 Z1168 32),(R u71 Z1997 71),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z472,Z4084,Z472,Z472⟩,Z1411,(R u112 Z2261 112),Z3498⟩,⟨(R u6 Z648 6),Z1578,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3775⟩,⟨Z933,Z1800,(R Z2831 u63 63),Z3909⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4021 u42 42),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1229 57),(R u57 Z2076 57),(R Z3312 u96 96)⟩,⟨⟨Z513,(R Z4114 u42 42),Z513,Z513⟩,(R Z1454 u61 61),(R (R Z2325 u111 111) u125 125),Z3548⟩,⟨(R u7 Z691 7),(R u1 Z1644 1),Z2679,Z3820⟩,⟨Z1002,Z1847,Z2859,Z3932⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4042,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R Z1293 u28 28) u58 58),Z2158,Z3341⟩,⟨⟨Z565,Z4137,Z565,Z565⟩,Z1488,Z2363,Z3602⟩,⟨(R u32 Z751 32),(R u50 Z1699 50),(R (R (R Z2722 u49 49) u54 54) u61 61),Z3854⟩,⟨(R u6 Z1063 6),Z1892,Z2911,Z3950⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
