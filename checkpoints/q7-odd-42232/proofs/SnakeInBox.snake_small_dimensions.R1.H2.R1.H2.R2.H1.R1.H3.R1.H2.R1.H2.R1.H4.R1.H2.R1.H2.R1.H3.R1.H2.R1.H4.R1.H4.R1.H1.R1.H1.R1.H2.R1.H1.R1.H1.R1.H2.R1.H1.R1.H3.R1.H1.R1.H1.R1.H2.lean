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
private def s2475943 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457383) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333091880732508168) (lf 118211393167559) (lf 139104127639757)) (node (node (lf 401425) (lf 16912523388) (lf 401425) (lf 401425)) (lf 3288703017) (lf 14832771277) (lf 2039929)) (node (node (lf 18143619768341) (lf 138548666662936) (lf 18143619768341) (lf 18143619768341)) (lf 828762948696850582) (lf 1540282755446358086) (lf 3178765)) (node (node (lf 6375858207) (lf 128658296356966) (lf 6375858207) (lf 6375858207)) (lf 4228309023) (lf 17248690337) (lf 3506487))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (lf 58827831861283) (lf 1477224663142154308) (lf 61030076833839)) (node (node (lf 12013707411) (lf 14362402902) (lf 12013707411) (lf 12013707411)) (lf 3691405347) (lf 14027448523) (lf 2072701)) (node (node (lf 7969822190145161576596) (lf 117659824472116) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1531963) (lf 14564270233) (lf 3277077)) (node (lf 2617548835) (lf 4228259873) (lf 196819964190790) (lf 3211591))) (node (node (node (lf 7379454313395251101828) (lf 3375485) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 8560262138234951729288) (lf 140203773452495)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125476) (lf 14027432137) (lf 17181958334)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 855786745484361882) (lf 120960977617098) (lf 3227941)) (node (lf 88253503491431971867082756) (lf 15235326147) (lf 136905372803303) (lf 3342673))) (node (node (node (lf 647199) (lf 12080685108) (lf 647199) (lf 647199)) (lf 4228243495) (lf 129207314800843) (lf 132507192074449)) (node (node (lf 84023517438318590189256710) (lf 16644186232) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 34638307680295) (lf 14430134419) (lf 3195139)) (node (node (lf 14832345243) (lf 136352864600136) (lf 14832345243) (lf 14832345243)) (lf 95509714816837451367415836) (lf 14832853149) (lf 3260715)) (node (lf 88859811084653856798556166) (lf 918844288368394372) (lf 199018987479114) (lf 3277149)))) (node (node (node (node (lf 1597575) (lf 3391851) (lf 1597575) (lf 1597575)) (lf 101716705222821) (lf 127007486173379) (lf 1135039063399416012)) (node (node (lf 1450129) (lf 1105937) (lf 1450129) (lf 1450129)) (lf 132503030849709) (lf 8707854109071898132676) (lf 3080313)) (node (node (lf 1261021641035644936) (lf 102265856147496) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974297) (lf 118761685926086) (lf 3293453)) (node (node (lf 10671579287) (lf 17047535718) (lf 10671579287) (lf 10671579287)) (lf 140200551866551) (lf 140752254009504) (lf 3440955))) (node (node (node (lf 581639) (lf 3506547) (lf 581639) (lf 581639)) (lf 129204361732267) (lf 128106595147973) (lf 132507192090831)) (node (node (lf 12013756563) (lf 15704580202) (lf 12013756563) (lf 12013756563)) (lf 92484965266054652776169490) (lf 16040714443) (lf 208915598639164)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (lf 11584834534455803985946) (lf 1794139) (lf 3522841)) (node (lf 3422871587) (lf 175926021685280) (lf 1612349146650951718) (lf 3375433))) (node (node (node (lf 9887797121271134814212) (lf 3473789) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12685025453) (lf 58829979623499) (lf 9372026984762097385646)) (node (node (lf 810733704834072708) (lf 12483436602) (lf 810733704834072708) (lf 810733704834072708)) (lf 103916265447603) (lf 1728595) (lf 141304359002353)) (node (node (lf 2214830107) (lf 119859250413626) (lf 2214830107) (lf 2214830107)) (lf 4094124061) (lf 120410617757850) (lf 3211559)) (node (lf 98967590576260) (lf 14161633475) (lf 136904835915945) (lf 3473749))) (node (node (node (lf 1433745) (lf 13422362629) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 1053962173398221003) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 2080913) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036711958) (lf 6241804357) (lf 3293443)) (node (node (lf 12684861589) (lf 126458199326806) (lf 12684861589) (lf 12684861589)) (lf 139100906021037) (lf 16980353181) (lf 3260721)) (node (lf 127005875364007) (lf 1630279) (lf 131407546245323) (lf 3318163)))) (node (node (node (node (lf 73733) (lf 3285391) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 8486430125394151096454) (lf 1135039063399170220)) (node (node (lf 1812111379) (lf 12080701492) (lf 1812111379) (lf 1812111379)) (lf 1080961229026328720) (lf 6376005711) (lf 141303956185273)) (node (node (lf 101715631349911) (lf 126455112319016) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297241) (lf 118211594469526) (lf 3244303)) (node (node (lf 1318945) (lf 17047568490) (lf 1318945) (lf 1318945)) (lf 140200551833759) (lf 15772442819) (lf 3309887))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (lf 128654538801323) (lf 128106595147913) (lf 132507192058031)) (node (node (lf 29138736029715) (lf 16644104312) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 62127843434573) (lf 140754468831452)) (node (node (lf 50031738740763) (lf 102266795671606) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648923) (lf 50033349713947) (lf 3277083)) (node (lf 2751766563) (lf 4765294659) (lf 131407277777063) (lf 3490121))) (node (node (node (lf 1286277) (lf 1089543) (lf 1286277) (lf 1286277)) (lf 15906349229) (lf 12175328513094859710530) (lf 202317723713584)) (node (node (lf 47830433718291) (lf 14362484822) (lf 47830433718291) (lf 47830433718291)) (lf 103915996881045) (lf 679955) (lf 17249067249)) (node (node (lf 6241394717) (lf 136351925076026) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 6241869853) (lf 3375401)) (node (lf 30239724216359) (lf 4899512387) (lf 132506789159081) (lf 3408215))) (node (node (node (lf 1695879) (lf 14630469637) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 5436448837) (lf 9445818464106941382832)) (node (node (lf 118208171532435) (lf 102264782405656) (lf 118208171532435) (lf 118208171532435)) (lf 105015777091763) (lf 186923151409220) (lf 3449251)) (node (node (lf 2214846491) (lf 138552827412566) (lf 2214846491) (lf 2214846491)) (lf 851282596235411612) (lf 1576312102422429726) (lf 3424565)) (node (lf 1035927981531652230) (lf 56630687899719) (lf 1071986469458690250) (lf 3391845)))) (node (node (node (node (lf 1122437) (lf 3408241) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 1646665) (lf 62129856929839)) (node (node (lf 5570256915) (lf 12483354682) (lf 5570256915) (lf 5570256915)) (lf 3959857203) (lf 7449731147) (lf 140754200363192)) (node (node (lf 119309428007061) (lf 17047027752) (lf 119309428007061) (lf 119309428007061)) (lf 136901614182553) (lf 136903762043081) (lf 3358995)) (node (node (lf 10625473221738958618640) (lf 138555109113976) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1144019321196232862) (lf 23891312676) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 3506553) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288703013) (lf 128107132035209) (lf 131407411994831)) (node (node (lf 1946361877) (lf 2080903) (lf 1946361877) (lf 1946361877)) (lf 1482805) (lf 12396716465226540220432) (lf 139104060407996)) (node (node (lf 120407194837147) (lf 126456051843126) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221098) (lf 12765570287405265141786) (lf 3244321)) (node (lf 29140078370853) (lf 5570617411) (lf 1071984270166999206) (lf 3342667))) (node (node (node (lf 1679517) (lf 1187973) (lf 1679517) (lf 1679517)) (lf 3288719399) (lf 129206375243971) (lf 132507192107241)) (node (node (lf 30238650327059) (lf 15704662122) (lf 30238650327059) (lf 30238650327059)) (lf 828761849185206420) (lf 6107586627) (lf 17249018097)) (node (node (lf 85837127663781805736280084) (lf 119860189937736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8389107757) (lf 8389369885) (lf 3506473)) (node (lf 56628003266595) (lf 5167980613) (lf 1080992019110232232) (lf 3539287))) (node (node (node (lf 927837191354318982) (lf 16107217008) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 13758980293) (lf 1859795)) (node (node (lf 7895918115861830975622) (lf 126454038577176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015642841239) (lf 186923151294484) (lf 3383707)) (node (node (lf 2080595991) (lf 131956025983066) (lf 2080595991) (lf 2080595991)) (lf 4228341815) (lf 14832836769) (lf 3359031)) (node (lf 26940786663433) (lf 98531217785703672605851654) (lf 1071985919098699946) (lf 3539301))))) (node (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (lf 1333091880732491784) (lf 127007486189767) (lf 139104127639725)) (node (node (lf 663569) (lf 2080773) (lf 663569) (lf 663569)) (lf 7583703085) (lf 15906513101) (lf 3080313)) (node (node (lf 13745439023113) (lf 17046896664) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 1540282755446358038) (lf 3195149)) (node (node (lf 10805829787) (lf 131956831289446) (lf 10805829787) (lf 10805829787)) (lf 11732412989545260630046) (lf 140752254075088) (lf 3522871))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (lf 10994520702001000833058) (lf 1477220814650114056) (lf 13503516619794991923246)) (node (node (lf 14161191059) (lf 14630838362) (lf 14161191059) (lf 14161191059)) (lf 3691405331) (lf 14027448519) (lf 25502392412)) (node (node (lf 7969822186296669536392) (lf 119858847760436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33539064487979) (lf 16711884953) (lf 3277079)) (node (lf 2885984291) (lf 4094042145) (lf 196819964190758) (lf 3227975))) (node (node (node (lf 368645) (lf 3391869) (lf 368645) (lf 368645)) (lf 12684992683) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 12214255633) (lf 99516339626131) (lf 99516339626131)) (lf 1387141674136125460) (lf 16174948557) (lf 140754603065534)) (node (node (lf 837756402579759250) (lf 17047142454) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 120960977617050) (lf 3309861)) (node (lf 99517413531813) (lf 13624729795) (lf 132506789404873) (lf 3375445))) (node (node (node (lf 647215) (lf 12214902838) (lf 647215) (lf 647215)) (lf 7449468967) (lf 129207314768067) (lf 141303419347177)) (node (node (lf 87421443301523) (lf 16912449553) (lf 87421443301523) (lf 87421443301523)) (lf 30239992635415) (lf 14698569923) (lf 3219847)) (node (node (lf 10805813397) (lf 138551887888456) (lf 10805813397) (lf 10805813397)) (lf 103916399665325) (lf 139103053766861) (lf 3309867)) (node (lf 100617059377319) (lf 109964384813188) (lf 199018987479082) (lf 3342685)))) (node (node (node (node (lf 1597587) (lf 3441003) (lf 1597587) (lf 1597587)) (lf 128105521160357) (lf 127008023044291) (lf 1135039063399415980)) (node (node (lf 1712273) (lf 1187975) (lf 1712273) (lf 1712273)) (lf 132503030849705) (lf 1695823) (lf 3080313)) (node (node (lf 1261025489527685128) (lf 109962437656616) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136901614297269) (lf 118761685926038) (lf 3326221)) (node (node (lf 12819095707) (lf 131957099724906) (lf 12819095707) (lf 12819095707)) (lf 140200551866543) (lf 140751985574048) (lf 3522875))) (node (node (node (lf 1122439) (lf 3539315) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 128107132035271) (lf 132507192090799)) (node (node (lf 14161240211) (lf 16107044871) (lf 14161240211) (lf 14161240211)) (lf 12282405043) (lf 16040714439) (lf 208915598639164)) (node (node (lf 32437673631771) (lf 136351522422836) (lf 32437673631771) (lf 32437673631771)) (lf 11584834533905444192282) (lf 52233044189259) (lf 3162395)) (node (lf 3422904355) (lf 1441185969645944864) (lf 1612349146650951718) (lf 3408201))) (node (node (node (lf 1286289) (lf 3539325) (lf 1286289) (lf 1286289)) (lf 15906250925) (lf 58829979639883) (lf 9372022478413690945710)) (node (node (lf 810733705035423876) (lf 13422362641) (lf 810733705035423876) (lf 810733705035423876)) (lf 101716973740197) (lf 712787) (lf 17249067261)) (node (node (lf 1946378261) (lf 126456320278586) (lf 1946378261) (lf 1946378261)) (lf 8389107771) (lf 1810525) (lf 3227943)) (node (lf 1368103) (lf 15235375299) (lf 128108608430249) (lf 3490133))) (node (node (node (lf 1695889) (lf 13422862408) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 1679437) (lf 9445818464107210014896)) (node (node (lf 118208171548823) (lf 92369177608216) (lf 118208171548823) (lf 118208171548823)) (lf 1396146124410372118) (lf 6241804309) (lf 3326211)) (node (node (lf 14832345237) (lf 128657222615126) (lf 14832345237) (lf 14832345237)) (lf 139100906021021) (lf 1135028616763637916) (lf 3162419)) (node (lf 819750800968704134) (lf 47833655337027) (lf 130307900137643) (lf 3342687)))) (node (node (node (node (lf 172037) (lf 3309935) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 8486466154191170060422) (lf 1957999)) (node (node (lf 3422724115) (lf 12214255623) (lf 3422724115) (lf 3422724115)) (lf 1080961228892078224) (lf 7449747535) (lf 141303956054201)) (node (node (lf 101715094462601) (lf 131952670539816) (lf 101715094462601) (lf 101715094462601)) (lf 101716973658265) (lf 14564384969) (lf 3260687)) (node (node (lf 2214846493) (lf 136355548954736) (lf 2214846493) (lf 2214846493)) (lf 860289795624386718) (lf 128658297348290) (lf 3350935))) (node (node (node (lf 1122313) (lf 3424633) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 128107132035269) (lf 140203907735759)) (node (node (lf 1677893651) (lf 16912449543) (lf 1677893651) (lf 1677893651)) (lf 12282388627) (lf 62127843434569) (lf 140754468831420)) (node (node (lf 50031738707987) (lf 109963377180726) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276699) (lf 12765570287955625001034) (lf 3522845)) (node (lf 29140078338083) (lf 5033730115) (lf 131407143526567) (lf 3162443))) (node (node (node (lf 1417349) (lf 1106053) (lf 1417349) (lf 1417349)) (lf 8707709976289488486564) (lf 120410416455883) (lf 1657386792661942320)) (node (node (lf 30238650343447) (lf 14630920282) (lf 30238650343447) (lf 30238650343447)) (lf 6936804533563976614036) (lf 6107619411) (lf 141304224751857)) (node (node (lf 4093878293) (lf 138550948364346) (lf 4093878293) (lf 4093878293)) (lf 4094074925) (lf 68725718605901) (lf 3408169)) (node (lf 56628003282983) (lf 4899512387) (lf 136904835670185) (lf 3424599))) (node (node (node (lf 1433759) (lf 14630821978) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 6241787981) (lf 9445818463007429755056)) (node (node (lf 118209782145171) (lf 109961363914776) (lf 118209782145171) (lf 118209782145171)) (lf 101717107957911) (lf 186923151409172) (lf 3482023)) (node (node (lf 2214846487) (lf 17047404630) (lf 2214846487) (lf 2214846487)) (lf 1135011022429847708) (lf 1576312102153994270) (lf 3473717)) (node (lf 1384489) (lf 56630687883331) (lf 1071986469458690218) (lf 3424613)))) (node (node (node (node (lf 1220741) (lf 3441009) (lf 1220741) (lf 1220741)) (lf 1400875) (lf 44535120453701) (lf 62129856897103)) (node (node (lf 82814444134824463330082835) (lf 13422362631) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 6375989319) (lf 140754200232120)) (node (node (lf 101715631349897) (lf 100067638165556) (lf 101715631349897) (lf 101715631349897)) (lf 833265998702641304) (lf 119311441666201) (lf 3391763)) (node (node (lf 10805829785) (lf 17047683192) (lf 10805829785) (lf 10805829785)) (lf 1144019320927797406) (lf 23891312676) (lf 3522881))) (node (node (node (lf 110512261243017) (lf 3539321) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 8560262142083443769540) (lf 131407411994799)) (node (node (lf 3556974613) (lf 10201735192) (lf 3556974613) (lf 3556974613)) (lf 33538661834789) (lf 14027448521) (lf 141304358887615)) (node (node (lf 120409073885339) (lf 128655075131446) (lf 120409073885339) (lf 120409073885339)) (lf 855787295844221082) (lf 121510733439179) (lf 3277089)) (node (lf 3020234789) (lf 13356277955) (lf 1044962122311188646) (lf 3178833))) (node (node (node (lf 1679533) (lf 10201636888) (lf 1679533) (lf 1679533)) (lf 4228259887) (lf 129207314784459) (lf 141303419363565)) (node (node (lf 47830836371475) (lf 16107044881) (lf 47830836371475) (lf 47830836371475)) (lf 846776247694688404) (lf 6107586579) (lf 1157564759124410608)) (node (node (lf 10805813403) (lf 126457259802696) (lf 10805813403) (lf 10805813403)) (lf 8389107741) (lf 12839492372788972978204) (lf 3522857)) (node (lf 56628540137507) (lf 5167980613) (lf 1117020816129196200) (lf 3359067))) (node (node (node (lf 1187857) (lf 16643981317) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 14832738507) (lf 1859763)) (node (node (lf 7896026202252887867526) (lf 128653061865496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 105015642742935) (lf 1761367) (lf 3178761)) (node (node (lf 6375596059) (lf 136354072559706) (lf 6375596059) (lf 6375596059)) (lf 4228341807) (lf 17248788689) (lf 3408183)) (node (lf 26940786647049) (lf 113812943986883) (lf 139104396091627) (lf 3359079))))) (node (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (lf 101716168335497) (lf 127008023060679) (lf 139104396091597)) (node (node (lf 1187977) (lf 2080901) (lf 1187977) (lf 1187977)) (lf 7583703081) (lf 14832738501) (lf 3080313)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (lf 855784546461073558) (lf 1540278906820018198) (lf 3244301)) (node (node (lf 10805829783) (lf 136354877866086) (lf 10805829783) (lf 10805829783)) (lf 105015911309487) (lf 120960776274080) (lf 3359035))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (lf 10994736874783114616866) (lf 1477224663142154248) (lf 132507192090855)) (node (node (lf 10403111059) (lf 15435874311) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 16040730831) (lf 25502392380)) (node (node (lf 7969822190145161576584) (lf 126455917625396) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11584834534455804051498) (lf 136903761928345) (lf 3408153)) (node (lf 3422855203) (lf 1441185969645944864) (lf 1612349146650951718) (lf 3293511))) (node (node (node (lf 368669) (lf 3416479) (lf 368669) (lf 368669)) (lf 15906218155) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 99516339658901) (lf 12215001142) (lf 99516339658901) (lf 99516339658901)) (lf 1387137825643986964) (lf 16174948553) (lf 17114710206)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094124085) (lf 120960977551514) (lf 3326245)) (node (lf 94569275629700) (lf 14161600707) (lf 132506789404841) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449600047) (lf 981897982156300482) (lf 132507057856721)) (node (node (lf 100615582834835) (lf 16912621692) (lf 100615582834835) (lf 100615582834835)) (lf 34638307581975) (lf 14698569875) (lf 3227907)) (node (node (lf 12684894365) (lf 17047289928) (lf 12684894365) (lf 12684894365)) (lf 103916399665309) (lf 139103053766813) (lf 3457325)) (node (lf 127005338443943) (lf 112163408068740) (lf 1630363545428901930) (lf 3162463)))) (node (node (node (node (lf 106662426886276) (lf 3457387) (lf 106662426886276) (lf 106662426886276)) (lf 101716705222793) (lf 127008023109831) (lf 1080994218401956012)) (node (node (lf 1204243) (lf 10201653272) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 5436465227) (lf 3080313)) (node (node (lf 1261025489527668744) (lf 117659019165736) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107875993) (lf 972895731106496662) (lf 3162383)) (node (node (lf 12819095703) (lf 136355146301546) (lf 12819095703) (lf 12819095703)) (lf 140200551866527) (lf 15772475619) (lf 3277117))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (lf 129205167055019) (lf 114912455614601) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 16107233392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550840499) (lf 1071971074416656582) (lf 141304224653533)) (node (node (lf 32437539397651) (lf 138550545711156) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559987) (lf 52233044189211) (lf 3195163)) (node (lf 1351717) (lf 175926021586976) (lf 128108608643271) (lf 3424585))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (lf 12684992677) (lf 58829979607107) (lf 1974385)) (node (node (lf 1237015) (lf 13422960712) (lf 1237015) (lf 1237015)) (lf 103916265447589) (lf 745555) (lf 141304358969585)) (node (node (lf 2214830101) (lf 128655343566906) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 6241869901) (lf 3309863)) (node (lf 30239321546787) (lf 8338874188302428700867) (lf 136905372803273) (lf 3539285))) (node (node (node (lf 1302663) (lf 14362001413) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 5167996997) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (lf 1396149973036613654) (lf 5570600981) (lf 3350935)) (node (node (lf 14832607389) (lf 131955757547606) (lf 14832607389) (lf 14832607389)) (lf 139100905971885) (lf 52232909938767) (lf 3375413)) (node (lf 1035923583082487942) (lf 47834058006599) (lf 131407411962059) (lf 3514795)))) (node (node (node (node (lf 303109) (lf 3342703) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 8486466157489772093574) (lf 62129856929895)) (node (node (lf 1812127763) (lf 12214919222) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 5302214727) (lf 136904835801273)) (node (node (lf 101715631349909) (lf 136350717116456) (lf 101715631349909) (lf 101715631349909)) (lf 136901614280873) (lf 16711885015) (lf 3293455)) (node (node (lf 2214846489) (lf 138554572243056) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298414) (lf 2916420) (lf 3375425))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 128107668906181) (lf 140203907735727)) (node (node (lf 1946329107) (lf 16912539772) (lf 1946329107) (lf 1946329107)) (lf 12550824083) (lf 62127843418185) (lf 140754468700348)) (node (node (lf 10404224882845128286226) (lf 117659958689846) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911211163) (lf 12765570287955625000986) (lf 3178785)) (node (lf 3020202019) (lf 5570601027) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 1679493) (lf 1187845) (lf 1679493) (lf 1679493)) (lf 1433647) (lf 129206509478091) (lf 1657386792661942320)) (node (node (lf 47830836387863) (lf 15435874321) (lf 47830836387863) (lf 47830836387863)) (lf 846777897163571364) (lf 5839151171) (lf 17249050873)) (node (node (lf 6241361941) (lf 17047175226) (lf 6241361941) (lf 6241361941)) (lf 4094074909) (lf 68725718605853) (lf 3424553)) (node (lf 56628540153895) (lf 5167947843) (lf 1117024664621465800) (lf 3473751))) (node (node (node (lf 1695903) (lf 15436128358) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 6241755205) (lf 679987)) (node (node (lf 118209782210711) (lf 117657945423896) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 186922480205844) (lf 3514795)) (node (node (lf 4228128799) (lf 126458467762266) (lf 4228128799) (lf 4228128799)) (lf 1135011022027194524) (lf 14832836817) (lf 3506485)) (node (lf 26940786663461) (lf 56630687948871) (lf 1071986469458493610) (lf 3457381)))) (node (node (node (node (lf 1351813) (lf 3457393) (lf 1351813) (lf 1351813)) (lf 58827831877675) (lf 40136939708425) (lf 62129856897071)) (node (node (lf 10134659219) (lf 13422878792) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 7449731143) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 102266661453876) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1116994424628740264) (lf 136903762043033) (lf 3522835)) (node (node (lf 10805813401) (lf 17047715964) (lf 10805813401) (lf 10805813401)) (lf 4228358193) (lf 23891312676) (lf 3547567))) (node (node (node (lf 6198790635083801870468) (lf 3187075) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11068316686594672508964) (lf 7969930299079227113608) (lf 140203773485263)) (node (node (lf 3557007381) (lf 11275477032) (lf 3557007381) (lf 3557007381)) (lf 29140480991253) (lf 132505178595529) (lf 17181958382)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 121510733439131) (lf 3178789)) (node (lf 3557105701) (lf 13624713411) (lf 1071984270166769830) (lf 3211601))) (node (node (node (lf 918828892453732484) (lf 11275378728) (lf 918828892453732484) (lf 918828892453732484)) (lf 7449485359) (lf 120410416439491) (lf 132507192107217)) (node (node (lf 47832446984211) (lf 16107315312) (lf 47832446984211) (lf 47832446984211)) (lf 846777897163456660) (lf 14698602707) (lf 3162371)) (node (node (lf 10537361557) (lf 128656283091016) (lf 10537361557) (lf 10537361557)) (lf 68723570810925) (lf 14832853197) (lf 3162411)) (node (lf 56628540203047) (lf 598085) (lf 1117024664621220008) (lf 3391835))) (node (node (node (lf 139273) (lf 16644087928) (lf 139273) (lf 139273)) (lf 3288719401) (lf 15906480331) (lf 1728691)) (node (node (lf 7896026205551422750854) (lf 131951596797976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855785096552530086) (lf 47834326425623) (lf 3211529)) (node (node (lf 4228112407) (lf 138553095848026) (lf 4228112407) (lf 4228112407)) (lf 4228341791) (lf 17248788641) (lf 3424567)) (node (lf 1333091880732508196) (lf 118210990497987) (lf 132507057873101) (lf 3408231))))) (node (node (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (lf 128105521160359) (lf 118211393151171) (lf 139104396091565)) (node (node (lf 1319057) (lf 1187847) (lf 1319057) (lf 1319057)) (lf 91882494582086001678942224) (lf 15906611405) (lf 3080313)) (node (node (lf 1261025489527685140) (lf 100066832859176) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 101717107974313) (lf 12617996332616565440534) (lf 3260685)) (node (node (lf 12819112095) (lf 138553901154406) (lf 12819112095) (lf 12819112095)) (lf 105015911309471) (lf 140752254075040) (lf 3391803))) (node (node (node (lf 319495) (lf 3473779) (lf 319495) (lf 319495)) (lf 102816082665643) (lf 1477224663142137864) (lf 140203907735787)) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 13893198023) (lf 208915598639164)) (node (node (lf 7969822190145161560200) (lf 128654940913716) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11584834534455804051482) (lf 1117012018962432152) (lf 3490073)) (node (lf 2886000675) (lf 175926021685296) (lf 196819494158374) (lf 3342663))) (node (node (node (lf 630829) (lf 3441021) (lf 630829) (lf 630829)) (lf 11879686309) (lf 1663051) (lf 9372026984762365821102)) (node (node (lf 702645114753925252) (lf 12482723857) (lf 702645114753925252) (lf 702645114753925252)) (lf 1387141674136010772) (lf 8855378520966094717072) (lf 141304359002361)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 4094124077) (lf 990912328639266970) (lf 3162407)) (node (lf 98967322140804) (lf 15235342531) (lf 136904835915977) (lf 3424597))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 1053955576194228418) (lf 132506789224625)) (node (node (lf 118207768879251) (lf 2080785) (lf 118207768879251) (lf 118207768879251)) (lf 1396149973036711974) (lf 981902380672499858) (lf 3260675)) (node (node (lf 14832378013) (lf 119861129461846) (lf 14832378013) (lf 14832378013)) (lf 139100906021045) (lf 16980353229) (lf 3211569)) (node (lf 127005875314855) (lf 112163609419908) (lf 199018785882154) (lf 3277151)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 7896134315035445444742) (lf 1135037413930401964)) (node (node (lf 1543675923) (lf 11275395112) (lf 1543675923) (lf 1543675923)) (lf 797232803100295312) (lf 5436465223) (lf 141303956185305)) (node (node (lf 88520954929301) (lf 119858042454056) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297257) (lf 118761685827734) (lf 3211535)) (node (node (lf 855771900802187414) (lf 138554169589866) (lf 855771900802187414) (lf 855771900802187414)) (lf 140200551833775) (lf 15504007363) (lf 3162431))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (lf 102266259734699) (lf 128107668906183) (lf 132507192058063)) (node (node (lf 1220629) (lf 16643981319) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 1712209) (lf 141304224522429)) (node (node (lf 50031738724379) (lf 17047126068) (lf 50031738724379) (lf 50031738724379)) (lf 105016045559963) (lf 51133398212635) (lf 3244315)) (node (lf 29139809902627) (lf 175925887369248) (lf 128108608643239) (lf 3457353))) (node (node (node (lf 1679505) (lf 1105925) (lf 1679505) (lf 1679505)) (lf 15906218149) (lf 12175256455500821782594) (lf 202317723713616)) (node (node (lf 30238247673875) (lf 14362001425) (lf 30238247673875) (lf 30238247673875)) (lf 101716973625493) (lf 680003) (lf 17249067257)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 8389369947) (lf 3326247)) (node (lf 56627600613411) (lf 1613893) (lf 136905372803241) (lf 3359063))) (node (node (node (lf 1433735) (lf 14362386518) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 6241755211) (lf 9445818464107209818288)) (node (node (lf 100615985488019) (lf 100065759117336) (lf 100615985488019) (lf 100615985488019)) (lf 11437260579116744491030) (lf 6241689621) (lf 3416479)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 139100905971869) (lf 52232909938719) (lf 3391797)) (node (lf 1035927981128999046) (lf 56630151028807) (lf 129207851638955) (lf 3375461)))) (node (node (node (node (lf 565253) (lf 3375473) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 8486466157489704943750) (lf 62129856929871)) (node (node (lf 3422740499) (lf 12482723847) (lf 3422740499) (lf 3422740499)) (lf 3691421747) (lf 6375989323) (lf 140754200363224)) (node (node (lf 119307817394325) (lf 138549740404776) (lf 119307817394325) (lf 119307817394325)) (lf 136901614280857) (lf 14564384921) (lf 3326223)) (node (node (lf 2214830105) (lf 17047617648) (lf 2214830105) (lf 2214830105)) (lf 1144019321196298398) (lf 2916388) (lf 3408193))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020251173) (lf 128107668971721) (lf 140203773485287)) (node (node (lf 3556941843) (lf 2080775) (lf 3556941843) (lf 3556941843)) (lf 837769598330101906) (lf 12396576851988690042896) (lf 1153060608667254972)) (node (node (lf 10404368998033204142098) (lf 119858981978166) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 102816351084699) (lf 12765561280206010400794) (lf 3211553)) (node (lf 3557072931) (lf 5033746499) (lf 1071984270166999238) (lf 3293515))) (node (node (node (lf 1417373) (lf 1089553) (lf 1417373) (lf 1417373)) (lf 3288719403) (lf 120410282221763) (lf 202317723467824)) (node (node (lf 47832447000599) (lf 15436226662) (lf 47832447000599) (lf 47832447000599)) (lf 846777897163571348) (lf 5839151123) (lf 17249050865)) (node (node (lf 6241624093) (lf 117661166649416) (lf 6241624093) (lf 6241624093)) (lf 8389107765) (lf 8389369933) (lf 3457321)) (node (lf 30239724199971) (lf 565315) (lf 1117024664621465768) (lf 3490135))) (node (node (node (lf 1695919) (lf 15704563818) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 14027432139) (lf 24830951474)) (node (node (lf 6715326495144419672198) (lf 119856968712216) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 1531274456344330260) (lf 3547567)) (node (node (lf 6375612447) (lf 128657491050586) (lf 6375612447) (lf 6375612447)) (lf 1564735) (lf 17248788697) (lf 3522869)) (node (lf 22542605918217) (lf 98530627489893313900199942) (lf 1062978719843958954) (lf 3506533)))) (node (node (node (node (lf 1613957) (lf 3482023) (lf 1613957) (lf 1613957)) (lf 58827831894059) (lf 44535120437257) (lf 61030076833871)) (node (node (lf 10403094675) (lf 14362001415) (lf 10403094675) (lf 10403094675)) (lf 3959873587) (lf 7449862223) (lf 1153058409375531192)) (node (node (lf 7969714099905612644488) (lf 109963242962996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1116994424494424216) (lf 16711885001) (lf 3227925)) (node (lf 725166411895472272) (lf 4228358177) (lf 1892455) (lf 3162439))) (node (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 8560226109437932765320) (lf 140203773485231)) (node (node (lf 83417800140907063963435012) (lf 12080021521) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 33538661720085) (lf 16174948559) (lf 140754603065534)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 846779546229620890) (lf 121510733373595) (lf 3195173)) (node (lf 3557138469) (lf 14161584323) (lf 1071983720075411622) (lf 3244369))) (node (node (node (lf 385055) (lf 12080021509) (lf 385055) (lf 385055)) (lf 3154468903) (lf 129206509461699) (lf 141303419363561)) (node (node (lf 47832447049751) (lf 16643981329) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 14430134467) (lf 3187075)) (node (node (lf 12684861595) (lf 131954818023496) (lf 12684861595) (lf 12684861595)) (lf 68723570810909) (lf 16980353243) (lf 3244331)) (node (lf 88858040197222780681601030) (lf 630853) (lf 1925227) (lf 3490139))) (node (node (node (lf 270353) (lf 16912449541) (lf 270353) (lf 270353)) (lf 7583703087) (lf 14027432133) (lf 15168323762)) (node (node (lf 1253401) (lf 136349643374616) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 52232641372183) (lf 3227913)) (node (node (lf 6375596055) (lf 17047437402) (lf 6375596055) (lf 6375596055)) (lf 4228309039) (lf 14564335777) (lf 3473719)) (node (lf 1333088032240467976) (lf 127007083520195) (lf 132507057873069) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ba4cfc1e70b75 0x19dc3428821109a 0x268e37888469343 0x1c3c03249a58d46) (w 0x1b8441f870e934f 0x7744d4c00100ca 0x11741e649ab83b6 0x26be2028508935b)) (q (w 0x267a4d8c3570d49 0x11842a0499f8cf6 0x180c300805c9367 0x26d641e87ba8c03) (w 0x1be44dbc82f0d05 0x1d724ddc7cf1373 0x6b42cb49b5936a 0x26fe4268778937b))) (q (q (w 0x1a2417389c1905e 0x1b7441e87009387 0x271e00089c58092 0x118c2fb49c9817a) (w 0x1b7400049cb8b22 0x273e30a85a2939b 0x274602486e30e05 0x11f402e49d38e1e)) (q (w 0x27562f985f904a2 0x1724ebc36b0c01 0x6fc4e249d98ac6 0x163433f49c58002) (w 0x1bbc3b782c293b7 0x277e0ea82e693bb 0x1fd24f0c0d705d1 0x27962ca89e38de6)))) (q (q (q (w 0x150a4f3c3e90959 0x207c40049e98282 0x168c4f6c77f13d7 0x3744d549ef85ce) (w 0x211441849f181be 0x1af24fac7f113e7 0x1e24fbc6330d92 0xcf24fcc38d0716)) (q (w 0xcc42a149fb844e 0x11f435849fd8cfa 0x11f4122805c93ff 0x280e36686bc9403) (w 0x201a502c27700f1 0x281e4208807909a 0x166405781ad05b5 0x28263e287f109ea))) (q (q (w 0x282e32184ab00f1 0x88a502c4ab1409 0x11ec4ff4a0d84ae 0x283e266867693ff) (w 0x1b3c508c5230d35 0x28561ee85989427 0x1db450bc84d0ff5 0x7541628a198b4e)) (q (w 0xd3c1604a1b852e 0x20443b04a1d8532 0x1b6434b47618e62 0xc02510c5c1143f) (w 0x1dba511c2ab0616 0x289634489f393e6 0x1402513c4cd09e9 0x28a6269856d07ea))))) (q (q (q (q (w 0x1e8a515c3f10845 0x127c2d047a3905a 0x1a32516c3f50a02 0x1ebc3798a2f906e) (w 0x1ec637a87b09463 0xb12519c7f10b31 0x16f251ac0150026 0x19da51bc5c30c5a)) (q (w 0x1be43c24a39852a 0x1d2e416874a8f0b 0x28ee41988351035 0x16644fac9f50d11) (w 0x28fe50b882e947b 0x278c3b94a418b42 0x291618a869c9487 0x1dd2523c8450f89))) (q (q (w 0x207c3e44a498fda 0x293627a8a4b8fea 0x1a6a527c3e90a19 0x1bbc5194a518daa) (w 0x294e37a87ca9467 0xc1c1804a5589ea 0x20c43434a578556 0x1f1452dc6ef14b3)) (q (w 0x1dde37b877694bb 0x1de252fc6130b71 0x1bbc3fe4a619372 0x29964df876c94c7) (w 0x289a519ca330ea5 0x1042513c0170026 0x137c25186970856 0x1b3c2c5850b0a1e)))) (q (q (q (w 0x21144214a678a2a 0x29ae31686be94d3 0x1a9a3abc6f30ead 0xc2c17f4a6d8696) (w 0x132c27a4a6f8556 0x29ce00b801314e3 0x7b253ac3670675 0x20fc3964a778b82)) (q (w 0x29e6156833a8e5b 0x29ee2a583430d69 0x1a1253ec5d31489 0x1e6453fc6f11066) (w 0x20cc41a87989503 0x1cae41e872a9507 0x1e52542c6f11065 0x143a3cac779109a))) (q (q (w 0x173434b4a87880a 0x2a2e3f687269513 0x1fc2546c60700b9 0x13242854a8f908a) (w 0x2a4e422876e9523 0x1a5a54ac30b0d35 0x9cc03c4a978b82 0x2a6e0f38a569533)) (q (w 0x1af254ec4050b6d 0x79c2dc4a9f8c82 0x2a8e1f885a69543 0x2a32552c9a30ee1) (w 0x542cc4a8d8c0a 0x293450a4aa7802e 0x2aae55286a69553 0x1d6a3aac8350ea9)))))) (q (q (q (q (q (w 0x1fec2d3475b8dee 0x1a72556c9b70df2 0x61c5334aaf8616 0x2ace1a1833a9563) (w 0x2a9a55ac4dd0a15 0x29cc3e486f30fea 0x2ae61a78326956f 0x1bb603286ed0e2d)) (q (w 0x1a9238bc83d0fc9 0xfc42d047e58696 0x2af650b87ee9577 0x284255fc2850405) (w 0x21343e74a11862e 0x1f4e41a87d29583 0x280a561c8471361 0x72c1804ac58c4e))) (q (q (w 0x1bcc3fa8598958f 0xc5c34c46f38f92 0x2b2e18b869a9593 0x108a566c3e90b7d) (w 0x207c3d74a319462 0x2b3e52e84f48f5f 0x162a568c4030b6d 0x15944ec4ad38a42)) (q (w 0xc428888a093b3 0x14542c54ad5805a 0x2b5e043808b11a2 0xf9256cc6310ce1) (w 0x14544ab4adb890a 0x15a43074add8a3e 0x85a56fc48700ba 0x29c07b4ae183ce)))) (q (q (q (w 0xef423c83e4814f 0x1ece41e87b288f3 0x4cc2268449138d 0x88429a8533025e) (w 0x292c2784ae3843a 0x296c4214a4b8b2a 0x1fca573c6a315cb 0x2bae2ca8ae9934a)) (q (w 0x2ec1614aed87ba 0x2bc61ab86a695df 0x2bce41c8a5309e5 0x273257ac3f10a01) (w 0x210c4d849cd8dbe 0x1a2457bc8310dde 0x2bee526859495f3 0x27d42ca4afd8176))) (q (q (w 0x1652580c3dd15ff 0x2ec2794b0387ba 0x1a0c4704b058996 0x2c263808048960f) (w 0xb02585c1e70609 0x7c2586c299068a 0x1a244708b0f861e 0x16943fd86f9105e)) (q (w 0x86430981cb07d2 0x17443388213087e 0x22404280691116 0x26aa2d2c59f0116) (w 0x215403d80cf01a6 0xd141d440cf910e 0x2c4e1ee88cc9623 0x16960d683cf0b4a))))) (q (q (q (q (w 0x26e62d189b90ff5 0x16963f885a50b29 0x1b02538c0bb14e1 0x23144648b158712) (w 0x23a258bc2970532 0xba22d2c5a50da2 0xe0406f8b19852e 0x1940ef83f71637)) (q (w 0x1ec38787490f42 0x13ca387c259110e 0x2d426882c302ae 0x1c0c0008049053a) (w 0x123c38786e30dc2 0x19441d884710836 0x206c2d185a10c9e 0x1be437887790ff6))) (q (q (w 0x1ec341882f1066 0x1f143b7888710aa 0x2c3c10c470383e6 0x1a444585d30426) (w 0x167c5898089010a 0xe405981088e1f 0x33c36e86fd0002 0x22ec46286df0dc6)) (q (w 0xc4c183873d0e7e 0x83c38188c10382 0xec420d848f0472 0x193c32881cb0342) (w 0x206c39385a30b42 0x1be437886f50ff6 0x1a0c41788331072 0x1ec2ca870f11c2)))) (q (q (q (w 0x221c42a8089010a 0x18540f987f1035a 0x33e46c85a511ba 0x132c2d2c0d70a09) (w 0x10fc45d88d107d2 0xf7446685210a26 0x1b8e1e7808b010a 0x1c0e2e58b031199)) (q (w 0x1f3c46b87f10dc6 0x1b8e341882f0df2 0xe9a387c3e90a09 0x1e8611d876f8472) (w 0x1b824e9c9d300c9 0x107408446e1907e 0x1c0c109441d8a0a 0x21437188c503ce))) (q (q (w 0x235c3f881ad0112 0x1fc42ca46e3819e 0x2c4a371c6e30e07 0x132c33b4b0f8a32) (w 0xa5c3818b0f11a2 0x79c18a88c51182 0x23842e482130432 0x21406788d70dc6)) (q (w 0x33e41181ad0112 0x2324371c29f0ced 0x2e44e3470386ce 0x221c42a807b0166) (w 0x1a54387843e963b 0x2c7e265808b010a 0xf74590c51f1199 0x13d405782d89647))))))) (q (q (q (q (q (q (w 0x1652592c4cb1472 0x432591c7f11646 0x1622593c3af03f6 0xf7c2ca4b298a96) (w 0x2cb64e082e89657 0x144c4664b2f8d12 0x7542d34b319606 0x1fc459888d09667)) (q (w 0xb6c38188c49663 0x19da381c1190612 0xd0c3524b35854e 0x31c59cc2db166f) (w 0x1b7c36e8001011a 0x13cc2ac80490e02 0x233429088bb163a 0x21642ca8b0307ae))) (q (q (w 0x221c42a807b0096 0x2c9a59dcb2b0996 0x1b7c3808049032e 0xf5c27780010dba) (w 0x6ec443885500f6 0x1e642ca8b278362 0x1bd439388330de2 0x1c0c45d86891072)) (q (w 0x232433b82a70686 0x2cac59d88e506ce 0x2cc441184cb1472 0x6f44608b2311c2) (w 0x33c45e81bb0362 0x6b43e287f11086 0x13cc1eb8b1c967b 0x234a59fcb2b0b2a)))) (q (q (q (w 0x1c0402485510a8e 0x423386dd0dbe 0x2c04680a3013e 0xb6c50480c707ae) (w 0x22ec59f854b167a 0x216459d88e50e06 0x1ec035804f0096 0x28e40d6888710aa)) (q (w 0x2cc43f88b2b0996 0x6ec0d881bd1182 0x208c42180cf117a 0x1c9c593406b8f8a) (w 0x20e437886f50f32 0x31c04686891066 0x233427985211176 0xb541ee80af0686))) (q (q (w 0x28e40358b2505b2 0x12c42c84cb1656 0x208c3f887c5035a 0x33c45e81bd1182) (w 0x1ae59188e11662 0xba2067c4d71669 0x1b7606b84d786f2 0x1b7e14a82ab118a)) (q (w 0x1bd61e983eb0845 0x168a1edc3db0b29 0x296c03547018c26 0xc2c15582d48e07) (w 0x268e4d187f28e4f 0x172446e89cf11ad 0x83c10c81cb0b9e 0xba2504c089010a))))) (q (q (q (q (w 0x1b044744a39853e 0x72c14b82e706ee 0x22f41878213118a 0x6b40448085037a) (w 0x238252dc6950d26 0x1a92591c7030a2a 0x2c9e2ca8b259346 0x2cc61a1836711ca)) (q (w 0x2c8608480351641 0x2cc41e78b1f1625 0x35c59080af05b6 0x6b41568b2311a2) (w 0xc5445e87d10e4a 0xc5c45d830b118a 0x1bbc3bd8a5b1182 0x2c7e38188e100d6))) (q (q (w 0x35c591c51511a1 0x23241bc829f05d2 0xc5c46288bb163e 0x1dec52d88c10616) (w 0x1c0c470806b0dde 0x22ec36f8b2294b7 0xde417480cd023a 0xb6414a82ab118a)) (q (w 0x2c7e0d68087010a 0x2c8e08681fb0749 0x8041428a7711b9 0x1b1c34c8b23020a) (w 0xbfc0e583770732 0x23141a183731446 0x1b7c06680d705aa 0x222c026804b1642)))) (q (q (q (w 0x23440d6806900ce 0x232458f80af0a2a 0x27943e44067917a 0x1b7e1ee8afa80d3) (w 0x22ec29288cd0996 0x2bc28a88d100ce 0x6f446088c9163e 0x19e0d68a09117a)) (q (w 0x231417f838911d1 0x22ec59080cd01ae 0x2bc28a88d10a46 0x230403382ad05b2) (w 0x296c50488bd037a 0x1e5c3fe870311c2 0x1bbc39287530ef6 0x19e46c81ad00d6))) (q (q (w 0x1ae37887f30b2d 0x19fa37bc6f70f35 0x27d42cb47258b26 0x236636486b08f37) (w 0x15224fac6c90d65 0x18343594a0988ce 0x29de2af86b494b7 0x13ca58fc4cb1341)) (q (w 0xc5434c4b218996 0x2cc630986bc9647 0x1db259ac4e50285 0x132c2784b3b9582) (w 0x2cfe1ee84f0967b 0x19ba5a0c2850ca1 0x22c04486270bf6 0x2cee59d82c29687)))))) (q (q (q (q (q (w 0x140a5a2c9bb0a05 0x278c5814b4781ae 0x23025a5c8371693 0x2d3605780bb05ae) (w 0x20ba5a7ca5d1641 0x132c5a24b519582 0x2d4e1428200968b 0x2afa5aac1bd0b31)) (q (w 0x164a5abc035037a 0x208433b4b598016 0xd1419346f98df2 0x2d760ed85a296b7) (w 0x2ec579caf30d11 0xb045218a1496bf 0x20d43ff4b61837a 0x1df641a877c8fff))) (q (q (w 0x168c531ca631045 0x168a5b1c1d50cee 0x2ec1624b6583aa 0x1bbc3e28b3e96cf) (w 0x2dae28e8aca96d3 0x19fa5b6c1bd0b2d 0x184c35f4b6f96b2 0xa5c1604b7186ee)) (q (w 0x293e0668a4e96e7 0xb025bac6150b41 0xd2c4644b77837a 0x2dee426881696f3) (w 0x2df637788430d45 0x1bbe377884315e1 0x1bc6378877116ed 0x28225bfca070bc5)))) (q (q (q (w 0x23825c0c00b0282 0xaac33f4b8395ce 0x152c35188e4970b 0x2e1e41888451086) (w 0x82c46e82851179 0x1acc16d8b4d0cb2 0xddc1d483ad0686 0x230415586bd0d82)) (q (w 0x40405d843f118a 0x21445d8527168e 0x1e6434084fb0116 0x14041f48833106a) (w 0x20bc42687cf0a06 0x1484589420b815e 0x13c41e7820b1627 0x21143e28b871642))) (q (q (w 0x15dc2a586871062 0x82e47488d309a6 0x1412520ca410d05 0x2b9c4724b4d87e2) (w 0x2e263888064970f 0x2e2e17489f105cd 0x23341e889f10b4d 0x13fc06b88bb0a42)) (q (w 0x2e36443807b10aa 0xba41f982a31355 0x21545c6850505da 0x168a5c6c88700f6) (w 0x148445d80b31356 0x14141f883f3119a 0x2e3e443807b10aa 0x2e3c27f82e50b51))))) (q (q (q (q (w 0x2e341bb86c30c26 0x35c58988ba85cb 0x23241b38a5a89ff 0xba414b829f1182) (w 0xddc27f804d009e 0x1af4360862d0c6e 0x2c8427882e511ae 0x1f1440087790f9e)) (q (w 0x20bc422881f109a 0x134c3438831106e 0x234c474856f0ada 0x18dc3818596809b) (w 0xe9c12c806485cb 0x2c7441683470e22 0x148400088bb0dca 0x33c2d188cd054a))) (q (q (w 0xf741ef83d70cee 0x2c8427882e511ae 0x1f1441188010f32 0x211440f88350fe2) (w 0x1a1c41888371066 0x184c443807b10aa 0x2da441840cf9192 0xe2406742e58d06)) (q (w 0x231435e86c106ee 0x15bc474856b009a 0x13c2a5820b0ada 0x234c26985770096) (w 0x18dc0338596809b 0x33c55d88d6819f 0x1fd447486bd0c26 0x1f24426881f0ff6)))) (q (q (q (w 0x23341ee84f10f86 0x134c02688e10a3e 0x1362bb88d30a96 0xb0a067ca5d09e1) (w 0xb92105c7cb1492 0x144c47088cd099a 0x15dc02688d115ae 0x162a026c8d30a96)) (q (w 0x1b2c2c544ff8dae 0x1c0e36a858a8b53 0x7fa388c81f1039 0x2b9a3e2c1d5006a) (w 0x1b3c47447cb8a96 0x2e0a40ec8e11003 0xd9c1c948339002 0x296e15b867e9493))) (q (q (w 0x1af252ec9eb0fa9 0x2da63648b1d8c5a 0x1342b585a911d1 0x22c043804b009e) (w 0xf74210404b8abe 0x13e1ee84f8809b 0x15ae2a5804b170d 0x16a642287f11605)) (q (w 0x14425c1c6370d79 0x2e1e005840b01ee 0x28225c6c0a90285 0x1e0a504c00b014a) (w 0x1df417447838f3a 0x29841764b8f908e 0x1eb641a87ac94c3 0x15ac470880115ad)))))))) (q (q (q (q (q (q (q (w 0xa5c5c78af08ad7 0x2e4614283ac95af 0xba25c9c5ef0a91 0x1fca5cac3a90f2a) (w 0xac433f47f3906a 0x193c5be8818972f 0x13c44d287c69733 0x132c5cdc3dd134b)) (q (w 0x2e7e3678b82973b 0x1f223e3c8350f8d 0xf742788b499692 0x162c28f88cd1743) (w 0x21c2a584cb1002 0x195a5d1c56b0116 0x1b1c35e4ba5850a 0x2ea64f682e6974f))) (q (q (w 0x13c25d5c3890609 0xa6416046f38de6 0x2e8c3e588e0975b 0x16525d7c04b11ca) (w 0x2ec62d08abd957a 0x209a5d9ca430581 0x20f438649e593ca 0x19dc53185a08e1b)) (q (w 0xf242334a6387e2 0x14421e4c5430a8a 0x2ecc5b64bb5831a 0xe443604bb7837a) (w 0x226449880791773 0x27e64fc86c09777 0xb40178bab1129 0x2c5c4fccbbb13f2)))) (q (q (q (w 0xa6414a86330c6a 0xa5c5db4b17852e 0xe242e788c5117a 0x22436686bf0ce2) (w 0x1ddc1614bbb8116 0x166c05d8b170ff2 0x147458780671176 0x23045dd86590d2e)) (q (w 0xd0c46c8b4306ce 0x1b3427d856b0d6a 0x22f43e288c4962f 0x2eb446083150616) (w 0x211440f87530ee6 0x23342cd87f10fea 0x146458780671176 0x235c34c86970a3a))) (q (q (w 0x1af4366862d0cb2 0x1ad41a18b171192 0x13ec2b58b4311b2 0x279450740678d9a) (w 0xa5c49847c587ba 0xa5c4fc47f18532 0x1a5a3fac2950532 0x1b342e789e58a2a)) (q (w 0x6f41ee86f293f3 0x22745b0888e941f 0x61c0c68a66961f 0xd0c58780790d82) (w 0x18cc31a87f50c5a 0x27e436680671406 0x27e61e184668feb 0x2cfa533c5191511))))) (q (q (q (q (w 0x196435e4b0f899a 0x299c3fa89f50d2e 0x1f1445147f58d9a 0x14543fa4b17913a) (w 0x18d41c586be8feb 0x2a660178a98967f 0x1524288856313f1 0x1e40c5818d0a86)) (q (w 0x1af45628ad50c6a 0x1b3427d84dd0d82 0x16824fcc9f700ce 0x1b8a562c1d51752) (w 0x2ac2371c84d1042 0x19c03c818d16d2 0x208c33b482193ee 0x208431a86bc9047))) (q (q (w 0x208636686c10d9a 0x1b02558c5cf1645 0xde41734ad58d9a 0x2c5a5d4c29f1687) (w 0x214c0e282db052a 0x27d43038a8d02d6 0x2ac456a8a490d6a 0x1bc42988911446)) (q (w 0x2084016802f00da 0x19c53387f513f2 0xd2c4a640678d9a 0xb540b480c68feb) (w 0x1b3434b482185b2 0x16402d837093eb 0x2926247850093f3 0x2b562b3856900b9)))) (q (q (q (w 0xe5258bc3871409 0x18321cac39700e6 0xbf21cbc05900ae 0x20f43cf4bbb83ce) (w 0x2dbe0558b6e8f3f 0x1826304805b0c15 0x182e3528a691031 0x2dec3fd4bbd8ca2)) (q (w 0x2dee26e867e8ff7 0xce25dfc3fd0a11 0x9b41a04bc1855a 0x2f1630986c49787) (w 0x1a925e3c6370d89 0xce2421c8451086 0xec08e4bc98462 0x174c292869e9797))) (q (q (w 0x2f3e1168338979b 0x96e12d825905cd 0x25e8c54b0a81 0x182c32746e18dc2) (w 0x19ac24186708c17 0x2f5633e833a97a7 0x1a145ebc8431061 0x2f6e53f881a97b3)) (q (w 0x1c2602487e90e11 0x2f76132826305cd 0x1925efc2450461 0x17fc02e470d8e1a) (w 0x21144044be18bfa 0x1dc641a87709013 0x10ea5f1c5130a11 0x20325f2c4050a26)))))) (q (q (q (q (q (w 0x1374284480d903e 0x2fa623084ac97cf 0x11842c686390be1 0x19ac252867297d7) (w 0xa840e0859697db 0x19d438785bc97df 0x1f3c17682e90396 0x1a1c417884d0ef2)) (q (w 0x7c23c470f81ae 0x71e00e81c688f3 0x7220e2c01d0389 0x7c1f341c9803a) (w 0xf8600f83e087cf 0x7b21f2c01f07c9 0xbc0f841ed805e 0x7be01781ee83e3))) (q (q (w 0x32a148c0890521 0xb407e40cb8036 0x7ae01781ea81fb 0x3e207dc02d01f5) (w 0xb407b40f9805a 0x1de60188a0481ef 0xfa11ac2351419 0xac01e403f8056)) (q (w 0x67e043819e807b 0xa3a149c0890525 0x6c06440898112 0x31e00d80c68193) (w 0x102147c08b098d 0x7c1f140418056 0x1046018841087c7 0x104a20ac0310829)))) (q (q (q (w 0xc420744138062 0x105e0188416881f 0x2b6a053c02d014d 0x4c05f44c7803e) (w 0xe60088038817f 0xda25cc0830971 0x20c25b40118022 0xfe601483f8806f)) (q (w 0x77a1fbc02907ed 0x9c0f041df804e 0x70600a81c083c3 0xa1a0ccc07f0331) (w 0x9407042878102 0x12de0188a0a81c3 0x2c5a3e7c2ad14e9 0xc645e64a058062))) (q (q (w 0x283630a8aba9417 0x2e1a53ac4e51701 0x13945044adb8012 0x2a60548b6e9413) (w 0x27c24d5c0271355 0x1b9400049f1804a 0x1b9e37380008dcb 0x2374c6e90001)) (q (w 0x1c1c02440018dd6 0x1c1638280488dd7 0x192024c70b0091 0x1c5403247078e26) (w 0x1c2e38c809a80cb 0x26a389c71d0135 0x1ccc0ac409b8e36 0x8f63b2823c82b3))))) (q (q (q (q (w 0x19da154c76b0551 0x209433b4715904e 0x1c6e41486768e33 0x8f233bc82b0ced) (w 0x1fb43eb423d903e 0x1cce3f687de8e3b 0x1e2a394c79d0e51 0x1e7438947658f3a)) (q (w 0x5663ce81588e27 0x1c2a3b5c84d0fb5 0x21143c3470b909a 0x1e2e42287dc8f0f) (w 0x208a04dc8450135 0x20d438c479d908a 0x1d1e41e87468e33 0x1e3a3aec83d0eb9))) (q (q (w 0x20f4154478f907a 0x1cfe41f873e8553 0x1c7a37fc82d0dfd 0x20b43a0471f905a) (w 0x1b9641686e48e83 0x1b9a3b4c8110ed1 0x204437546e79022 0x1c1e40887068dd7)) (q (w 0x1eda3d2c7e90f49 0x1fa437447b78fd2 0x1963f480648dd3 0x1d123a7c7930e9d) (w 0x1e4c00047458f26 0x1263c980488003 0x32016c02d0019 0x213c006407180e2)))) (q (q (q (w 0x86010800c8f27 0x32015c02b0019 0xc4006402f805e 0x1b6036800c8063) (w 0x32037c06f0019 0x222c00647d79112 0x1f76451800c8fb7 0x323efc8990019)) (q (w 0x229c00647e9911e 0x2046446800c8fdb 0x3240fc8910019 0x22a40064823913a) (w 0x209e45c800c904b 0x32414c8b10019 0x2254006482b916a 0x20d6450800c905b))) (q (q (w 0x1e2006c8ad0019 0x2403c4007800e 0x1e642980788013 0x4201cc0230071) (w 0x1f401c40118046 0x4603e80108073 0xf201fc019007d 0x64020403d8032)) (q (w 0x1e4e00787928083 0xaa010c8510041 0x215c3eb402b8032 0x1f6e42c87da8faf) (w 0x1f7203cc85900f1 0x219c3ef47dd90e6 0x1fa642e87e88fbf 0x20423f6c8750fd9))))))) (q (q (q (q (q (q (w 0x218440f481190b6 0x208e4358822903f 0x209a412c8771049 0x21f44144827910a) (w 0x20ae440882a9053 0x20d2416c8631059 0x21e4006483590de 0x20f626f8ada801b)) (q (w 0x165a41fc29717dd 0x1e541d348458376 0xde40ea82e70f2b 0x9142fc484d853e) (w 0x118c1e6484f8be2 0x21ce1bc83a690a7 0x1a72440c29916ed 0x9340e248898b8e))) (q (q (w 0x2872445c2d905ae 0x213c308488d837a 0x13f4175488f8be2 0x13f60ea879d0b4e) (w 0x2246018802f0b7d 0x225600e801b05b9 0x1a9244cc0590285 0xd3c446889d954a)) (q (w 0x23dc06b8936911b 0x228e00182b69143 0x16da020c0850081 0x6c16c40858b1e) (w 0x18542f048a7803a 0x26444cb89891153 0xc4016850c915b 0x80e01a82029163)))) (q (q (q (w 0xe9a45acbd91051 0x143245cc3790696 0x17d2552c8b1078e 0xa7c17342298452) (w 0x22061a2888095b7 0x13c23dac6e50f69 0x43d34b1787be 0xfe6014849507f2)) (q (w 0xa6433b87771101 0x201c57185e2892b 0xa1442647a78ed6 0x2400387dc909b) (w 0x149434d48d391a6 0x171c34b4ae38622 0x2e061bc894296df 0x1a6a5c3c133138d))) (q (q (w 0x87411e4bcd8622 0x8f60dd83470502 0x19525f7c285074d 0x4c44d44bf1850a) (w 0xbfa26cc4db09b2 0xd141614bf381da 0x74c0e789a897eb 0x2fe6076850a97ef)) (q (w 0x27325fdc6151681 0x22025fec4cf09a2 0x13b42cc4a6594ca 0x16da5ffc2c509db) (w 0x153458b4c018c4a 0x30161ee891e9807 0x2eb2603c6010d65 0x109a512c1bd144a))))) (q (q (q (q (w 0xd41004c09806a 0x24003802e9817 0x303e05e82c2981b 0x1c621a6c299069a) (w 0x132c2814c118996 0x4dc3b082249827 0x30561b886b48ec3 0xf5626783d509e1)) (q (w 0x13e45fe83df1611 0x1a1c4188a4715e6 0x97413181fc982f 0x306e09485429833) (w 0x25ca60ec2b3104d 0xf543704c1f8996 0xf742114c219612 0x309605c810c9847))) (q (q (w 0x269a613c3df13a5 0x1402610c70d1842 0x2dc2794c29893a 0x14745fc4c2b89a2) (w 0x207a617c4dd185b 0x30c646080070012 0x270a213c3d9084d 0xd4435249c383aa)) (q (w 0x20c45498bf486a3 0x2b6a5fac6870176 0x27060ea86851382 0x2b32619c7070e75) (w 0x114429c4acd8396 0x2cbe0668b2e986b 0xf861dd842907c1 0x222261bc34517dd)))) (q (q (q (w 0x132c28048898a4a 0x30ee1a786a49873 0x14023d4cac10f51 0x30cc0cc4c3d89aa) (w 0x30fe1f58c3c9867 0x26a2620c4cd09e1 0x1082621c37b06fa 0x21144e84c4587e2)) (q (w 0x31260ea8ada988f 0x97612e82630401 0x271a4d7c513135d 0x14cc099812f0a9a) (w 0x1243e04c4b8a72 0x942824c4d806e 0x22c2c54c4f8052 0x15ac2c44c51810e))) (q (q (w 0x1952629c0870116 0x1c5262ac0830102 0x12bc2c54c5793c6 0x316e05784f498b3) (w 0x31763b989e316d9 0xdc262fc0351845 0x9fc1d34c6184a2 0x3196529871a98c7)) (q (w 0x14123b2c7651095 0x8dc1124c678fa6 0x27cc1614c698346 0x2ec635c68713e7) (w 0x31be266853498db 0xb2638c6250b71 0xa741614c738012 0xc3c10a4c758162)))))) (q (q (q (q (q (w 0xfac2824c7783ce 0x9841754c7989aa 0x6044d34c7b85d2 0x62407b4c7d8936) (w 0x320632086c498ff 0xda63ec9d118f9 0xa463e4c8388e2 0x321614d879c98fb)) (q (w 0x3002643c35d0d49 0xe4407c4c018b1a 0x169c0e582fd0602 0x6dc4e24c8989f6) (w 0x322e62b8594938b 0x3132646c3890671 0x1a8c1ad835908e6 0xe043864c8f8d4a))) (q (q (w 0xeba648c2e918f6 0x1ef2649c35b032e 0x2db2623c037188e 0x2a3c40c4c5798ae) (w 0x1aa64bcb41192b 0x9bc5ef4c99837a 0x88a64dca79067e 0x193a12fc25f034e)) (q (w 0xd2c4264bdb97b6 0x32761ab8bb6909b 0x90c1a04c9f852e 0x6f448c4ca18676) (w 0x27764ee877a9947 0x1ff42d14ca585d2 0x32a63ce877a994f 0x32ae42387f30b29)))) (q (q (q (w 0x110a656c3bb082d 0x82c27a4caf898a 0xba2658c4cb0176 0x32d61bc8cb39952) (w 0x1ca4174839f020d 0xe7e3e187cd137e 0x32de1b6836f00b9 0x32e61f983f51351)) (q (w 0x32ee1e284a3082d 0xbb265ec5cd0889 0x1e0c100810b0742 0x1f543ec87570e52) (w 0x35c1f880350b4a 0x29742d343a183aa 0x15c3074a5d8a0a 0x6fc2cb4cbf80b2))) (q (q (w 0x330e1ac86aa9983 0x33160cf81870d81 0x132c659c0d71965 0x1a6c14a851510de) (w 0x218c43383790d8e 0x1e0438e8c12998f 0x1f7a664c0d705d2 0xe4a665c861055a)) (q (w 0xac41b84ccd8316 0x2102668c2ab199f 0x2bc440f4cd38df2 0xc53687df055a) (w 0xf5c4e34cd5800a 0x336605e8cd787be 0xab418b83731129 0x21aa66dc05300a2))))) (q (q (q (q (w 0x173c2e687e916c2 0x1a7266ec0050006 0x18f43064cdf8ba6 0xcb403c86b30c66) (w 0x9dc0298055071a 0xcb636386c1174e 0x2c1441682ab10c1 0x1c6c3e88a53168e)) (q (w 0xa5400280030f3a 0xd146584ce18996 0x331c155881f19c7 0xf74442832d10ce) (w 0x21ac14a80050006 0x1a6c291851f1022 0x21bc00180050daa 0x339e35e888499cb))) (q (q (w 0x132c5d04ce98c26 0x33b62a5886f19d7 0xbc44318ca91715 0x15b444286c106ee) (w 0xa5442b8851001e 0x332418b885a99df 0x1b0419683771146 0x228e4428863052a)) (q (w 0x228c1888ce11021 0x132c002800319de 0x228c1eb8a4a9147 0x208c28f8b6f0fda) (w 0x1f742658ce519da 0x14001854b0abe 0x2212451c6d510de 0xb2415bc2b7065a)))) (q (q (q (w 0xc36a88a30d6a 0x14c0288cce865b 0x228c35a832d0592 0x1e641d3432d8daa) (w 0x292e0de828500d6 0x132c05d8b3b168d 0xc15c82b69677 0x331c44242b785be)) (q (w 0xb7c15b8861055a 0x331e1ee8cb0856f 0x204415b8cd11059 0x1ad4196869b0a46) (w 0x1400186d51146 0x169215bc05300a2 0x2212196c71b0e3a 0x33261bb88a38d82))) (q (q (w 0x132c667c3dd1915 0x1e0c265867699a3 0xab4433837905d2 0x21bc155886301ae) (w 0xa144394ce1852a 0x3396367888490e7 0xadc6708cdb10b5 0x3386509888499b7)) (q (w 0xebc378c6f10f31 0xc643f48295050a 0x207c15b882b06ae 0x3384001800519b6) (w 0x3f40c688a299db 0x346768191023e 0xd5c672869719ba 0x642918ce10622))))))))) (q (q (q (q (q (q (q (q (w 0xadc41582950036 0xc0028cdb103e 0x336c1ab881e9147 0xc00282b71056) (w 0x227644e82c299c3 0xadc415829519c2 0x207c45188110176 0xade001800519b6)) (q (w 0x228e2c4868f0b09 0xb0a66dc3571961 0x2dda670c29506ae 0x1a7418c87e906ae) (w 0x338405d885b0a3a 0xadc14a80050006 0x33b65aa87e899c3 0x216c28e869d0632))) (q (q (w 0xf7400280030176 0x33843b989e3056e 0xf745aa4cef90d6 0x142a679c86b19e3) (w 0x1f742a1851518fe 0xc3c27c854b0a9e 0x19f400280030632 0x145434e4cf5856e)) (q (w 0x33cc42e8cf519ef 0x1dd44f18a5319de 0x21ac1ee8ce10ee6 0x31fc55a4ce1856e) (w 0x152c2a787dd0a86 0xb0c3b8884719aa 0xc18c830f06ae 0xadc14a867d000a)))) (q (q (q (w 0x20b4179850a99ab 0x33543f481bd1436 0xadc33e80050006 0x75450c82c085e7) (w 0x1fa443181bd06ae 0x2ec42d83190622 0xfa420287ed05e6 0x338428c84410d3a)) (q (w 0x7c00c80050006 0xada179c2b7052a 0x1d42084a198a2a 0x29e2858509014e) (w 0x204452980bb19e9 0x176458183190fee 0xc1ee841905e6 0x2ecc5aa4a1b800a))) (q (q (w 0x286c2e487e9037a 0xa54002800319ba 0x1a6c1ab83dd05e6 0x1fa250ccce51432) (w 0x286441185d3193a 0xa54002800305e6 0xa140ea81fc85e7 0x2ec42d831110c6)) (q (w 0xa543ad8777058a 0x28643fc8b6c9433 0x1fa43f6800d037a 0x174c2e385cd0d36) (w 0xc00282b70a32 0x157c62087dc9433 0xb041a186b50a96 0x1fdc3fc8a530eee))))) (q (q (q (q (w 0xa543f481bd19e2 0xc00282f31056 0x286e50c886b07ba 0x14745d9c3190d35) (w 0xb0c53d84f89883 0x1fdc3fc8a530eee 0x204405d8595052a 0xbcc4158a1b1882)) (q (w 0xadc1ee8003000a 0x33b250cca1910d6 0x286e00280030b9e 0x286615b8a1913c9) (w 0x85410c82670521 0x29ee0298019003a 0xbcc41586d51431 0x1a5a179c003000a))) (q (q (w 0x210c3cb4a1999ca 0xd2c14288b919ab 0x299c2e080a69173 0xaac15b867d000a) (w 0x168a053c2f310c2 0xb9c3bf89eb19d2 0x219c1bc829503aa 0x1a441558863055a)) (q (w 0xc18a87e91432 0x33761798861000a 0x1ebc1748a4f0845 0x13c43e187c9137e) (w 0x152c2af87dd099a 0xf7445c882b0d6a 0x21d42e3886b006a 0x19f4053800d19ba)))) (q (q (q (w 0x204416482b7052a 0xc18a87e9062e 0xab44338379000a 0xbcc43082ab10c6) (w 0x7aa053ca190d22 0xb262db85bb0c62 0x29e15b8515014d 0x28665fe873d0381)) (q (w 0x1441b9851514a1 0x225415682b700a6 0x29e1798861014e 0xade31a863300f1) (w 0x88410f81331971 0x1c7419283270a0a 0xba43bd87810f0e 0x1f7440884d301ae))) (q (q (w 0x6340c58549023a 0x21dc233816f030e 0x18cc31387ed00f2 0x1b0435e862d0c6a) (w 0x64007805510de 0x19f442b88510036 0xd0c1568867052a 0xc1558863112a)) (q (w 0x1fa2179ccc9000a 0x10442178215158a 0x634285851107d2 0x18cc3f681f100f2) (w 0x1af4309862d0c6a 0x19f400c801d0d82 0x218c0028003052a 0xbce1798cc90556)))))) (q (q (q (q (q (w 0x48c0c880cd1729 0xbcc4424877824e 0x6c00c887685e7 0x22561bb86c090ef) (w 0x218a527c1910752 0x1b041bb82f905d2 0x1bdc527811d019a 0x1a1c417883b137e)) (q (w 0x20a414a801b0032 0x22140028003014e 0x293c6368810949f 0x207c0538829052a) (w 0x293e001800505e6 0x1e4528c38d0d81 0x1e6a562cb3f13ee 0x2b144424b95837a))) (q (q (w 0xd5c1a2882b0fbe 0xc179881f149e 0x1a0c41442f3800a 0x1400180a7149f) (w 0x3376274879c958b 0xba443780dd1971 0x218c2888b5d03ba 0x1b041bb82f1031a)) (q (w 0x26fc2d185a107d2 0x1a1441b882f13d6 0x18cc3f6807902de 0x2144007862d0c6a) (w 0x20a414a867d10ae 0xbcc0028003014e 0x1b4467388850c26 0xbce11685f285e3)))) (q (q (q (w 0x142a178c2f11109 0x20d442d8ce18a2e 0x339e1a78bd899cb 0x1f944238a851589) (w 0x207c57b8ac499d3 0x20ac67487df055a 0x194257bc003000a 0x332a674c27f17ba)) (q (w 0x14001834706a6 0x33b636586c09997 0x221457b8cef86ee 0xa0c66583a699eb) (w 0x20ec37b82f1001a 0x33d40028003158a 0x37c0698ce49997 0x33433e80050006))) (q (q (w 0x338633e8ce099cb 0x33e60ab81531641 0xea40a8814d1641 0x11cc59e4cfb99f2) (w 0x12445244cfd88e2 0x33ec67e8b090e1a 0x215c428800f0996 0x1bdc5608831148e)) (q (w 0xba46728ccb1076 0x2b1441789bf19ea 0x107c27c4cff852a 0x2e41d4810d02ae) (w 0x12cc4d389d1032e 0x144c408886b096a 0x33fc41a850b19c2 0x19f442b8851001e))))) (q (q (q (q (w 0x20c452382f1001a 0x20ec37b88391516 0xba46728ccb019a 0x2b1441789bf19ea) (w 0x33a414a80050006 0x20dc38882f1001a 0x2b1441789bf052a 0x1af220fc0050006)) (q (w 0x184c44284b38d96 0x20a420f8bdb15ee 0xc178800d014e 0x53c1d340a7800a) (w 0x1334279414f875a 0xc2a5855f0fba 0xa543ce42f1800a 0x1f742668ac51062))) (q (q (w 0xc0028af70abe 0x2b163658884883f 0x14420f8c1515ee 0x2bdc15882ab00a6) (w 0xc00280a7105a 0x107e30a8b62814f 0x16924f7c1d513dd 0xe40844af787e2)) (q (w 0x1542f4846696c7 0x1e0c1754c15800a 0x33861d9844e9997 0x155c35144998932) (w 0x2044663886a99cb 0x1454291851f10de 0x1e72663c0050006 0x1bac3c64cf5899a)))) (q (q (q (w 0x131428984448f1b 0x141267fc01f0032 0x4d2680c68716a2 0x6e44e84d038122) (w 0x34160f585be8373 0x13e2653c1d5194d 0x174c43583dd00d2 0x1a6c34b80bb0636)) (q (w 0x145407f82b90daa 0x3426581886a9a0f 0x1a6c34b831b0ba6 0x2aae55582c29a17) (w 0xd5c43182970176 0xc0028d071056 0x3fc36a8d0a9a0f 0x20aa685c77313c6))) (q (q (w 0x1dc44238d0b1362 0x145415c80050006 0x20ac36a86b49a17 0x14001834306ae) (w 0x343468582c29a1b 0x152c05d8863052e 0x1b3c2c34d079a0e 0x2a2c0838191110a)) (q (w 0xa5c05d82c30eea 0x218c683886f01ae 0x82c5824d0b86ae 0x1b3c360420b8176) (w 0x34461bb88851a1f 0x35c685854b15ae 0x20ac4318d0710de 0x1072685c003000a))))))) (q (q (q (q (q (q (w 0x1db43ba8ac11516 0x2ec2658cb10586 0x342c28f886b083b 0x14001882b06ae) (w 0x341c43780d7052e 0xe7c1784d0b90c6 0x218c06b82971a1a 0x341c4378d0b0176)) (q (w 0x41c0c8858685e3 0x1dd44118a8b0a3e 0x82c161841d0a96 0x342c36a80bb05e2) (w 0xc683886f01ae 0xbc64318297000a 0x1afa1cfc4a500f1 0xd5c6364d078d96))) (q (q (w 0x208c2898ab49a17 0x20d42a18c7f009e 0x20c426484cb148e 0x2ec07f868915e6) (w 0x20a4685882b0abe 0x14431829705e2 0x1334579404f8006 0x20a405d804f0fba)) (q (w 0x13e002800305e2 0x1ad2686c29718d9 0x152c6868343158a 0x218c1788829009e) (w 0x21aa027c003000a 0x144428983e91846 0x342c4154ac5956a 0xa5c1788829009e)))) (q (q (q (w 0x13e4318003000a 0x3f2178c5c90d39 0xc0918127030a 0x1e2611c01b0032) (w 0x9c42be82311366 0xce40a286c50d82 0xde43ef88850676 0x6440cd83a906ee)) (q (w 0x14c02880050006 0x13c42d8863014e 0xde419d87de9a1b 0x3f40c482e9031a) (w 0x29c0028003019a 0x344e43184fb052e 0xd5c6898d0d023d 0x14001882b06ea))) (q (q (w 0x14c028801b0032 0x26fc027885b0572 0x1a1c41d86f7105e 0x5143658a769a1b) (w 0xc1bb833b110a 0x1fb268ac0a700a2 0x122c4ed8c2103b6 0xcfc1c580790462)) (q (w 0x29dc2a581450676 0x3c00186cb0d6a 0x21440298051000a 0x96c44280a710ae) (w 0xeb41a980dd01be 0xea417482e719f6 0x64443182971a2a 0x276e027885b0336))))) (q (q (q (q (w 0x160c36184a51829 0x1b2c2af86b10a82 0x1e431e8230982b 0xd043618c2184e2) (w 0x22143658c15028a 0x276c1a183a906ee 0x29c02980510006 0x13c42d819b0322)) (q (w 0x2c461bc8b1093b7 0x64458889db0fbd 0x276e43180050006 0x6843a58cb903c1) (w 0xb0c1608b89016e 0x14140b783430936 0x344c63d82eb0a06 0x276c08f80cd01fa))) (q (q (w 0x26fc56086f71a1a 0x20bc41d8a471526 0x3c00186871062 0x215c428801b0032) (w 0x13ec027885b052e 0x20a40f984cb10c6 0x308c18e80050006 0xae4027885b09f6)) (q (w 0xd5c53b882a863b 0x47c0c883a90686 0x26fc37b82e9019a 0xc343882f1076) (w 0xa5c00d8019000a 0x276e431804f10b6 0xea46898191023d 0x20ec1ab89bf0dee)))) (q (q (q (w 0x1a1c4158375105e 0x1400189db0d96 0x14c028801b0032 0x276e027885b0572) (w 0xcec19c813f1841 0x1b143ef86cb06ea 0x276c1bb83790d82 0x14c02880050006)) (q (w 0x221415c8863014e 0x20a427d831d09ce 0x109a18ec0050006 0xea2213c9d119fa) (w 0x42273c6871506 0x108421184730372 0x3c1e883eb167a 0x4421341b990ae))) (q (q (w 0x6e437081af0366 0x2dc42b8851001e 0x2a4c3d782c30582 0x463448831106e) (w 0x16720d7c6d10d79 0xf6427a81b9857e 0x3c008835313a2 0x291c54784cb10ae)) (q (w 0x303a008c6891062 0x6cc16042bf86aa 0xf4438286e106a6 0x124406e842107b2) (w 0x1c341f685010a0a 0x3c00886fb0dfe 0x21ac265885710a2 0x20bc56088370f5e)))))) (q (q (q (q (q (w 0x1a244188a93057e 0x13c42d831d0a42 0xa5c00280031052 0x124402641b390c6) (w 0x6cc4d383ed0a02 0x21ac265885710a2 0x20bc56088370f5e 0x216c18e85210d12)) (q (w 0x140018829009e 0x1ce437f8010809b 0x96c1d681990e6e 0xafc58d804d06fe) (w 0x20ec54989bf0dee 0x21ac3448831105e 0xc414831d0a42 0x13c42d8297000a))) (q (q (w 0xd5c378401190c6 0x2b5c2a58586809b 0xea40c8811f019a 0xa5c00d8019009a) (w 0x308c18c87e910c6 0x13c42d84fb0a46 0x221436780050006 0x20ac44a83570022)) (q (w 0x221436780050006 0x66c381404d8022 0x19045b78079051e 0x9dc4f78875152e) (w 0x15435e86c10c26 0xd0202ac5230d9e 0x1520d9c22d0716 0x2214367804d112a)))) (q (q (q (w 0x148c61183190fd2 0x1400184fb0022 0x13c42d8863052e 0xc6402a87e88023) (w 0x13600280031426 0x6c00c8b2f0245 0x4441a8517052e 0x13c42d8003000a)) (q (w 0x66c3bc405590c6 0x6c00c811f0a1e 0x162a18ec51710b2 0xc7408880eb073e) (w 0x9dc026882900aa 0x1b2c35e86c1112a 0x20d428b8863052e 0x216c00180050022))) (q (q (w 0x9dc1cd404d809e 0x136026888480ab 0xea42a786ef0f2d 0x47c55a81910fba) (w 0x6c00c80050006 0x293a18ec3570a2e 0x152c41d85870d9e 0x4441748ad70f06)) (q (w 0x21dc442831d019a 0x216c00888350a2e 0x1344158357009e 0x218c14b8003000a) (w 0x66c075811e863b 0xe7e28b801b0032 0x1f7c19c8c210d89 0x14001837706f2))))) (q (q (q (q (w 0xc7443180a700a6 0x20d4027885b073e 0x221400180050022 0x14415c804d06ea) (w 0x8b41a0401180a6 0x13e05b8712809b 0xc761a9876f0581 0x21e21cfc38b0671)) (q (w 0x75414288751442 0xc541a187e9074e 0xc00e82d905b6 0x218c053801b000a) (w 0x13ca1f5c01110c2 0x1f721f6c4cd0a9e 0x1441a83ed156a 0x33d43ee44278006))) (q (q (w 0x20c40028003156a 0x1a3440880d7106a 0xd0c1d48191023e 0x14001801d05b6) (w 0x2184053801b0032 0x218c17480cd0022 0x1bbc1f5887c8ddf 0x1e5a377c86305ce)) (q (w 0x1a9a378c4cd0f3a 0x1bc43ee47038a9e 0x204406b8835156a 0xc00e82d9062e) (w 0x2184053801b000a 0x218c17480cd0022 0x1e645428a4f0dde 0x1bbe00280030dde)))) (q (q (q (w 0x12744d38b2b13a1 0x214400785a70b46 0x2a5c3f6849d90ae 0x65c43c83eb0db2) (w 0x9f41428281032a 0x1fa440883a9074e 0xb6c18a83170686 0x20ec342887d05b2)) (q (w 0x1e0c54789eb0f32 0x1bbc3bd877f0efa 0x6c0028003003a 0x1bbe0088861014e) (w 0x1bba378c6cf1129 0x7459c47399992 0x4443080a70036 0x1a144188a690edf))) (q (q (w 0xc688882910b3 0x2f143284877800a 0x276e4428377073a 0x1ce436588771055) (w 0x1bbc4428003000a 0x35c08084268ddf 0x204417683a9019a 0xb6c56583eb0686)) (q (w 0x1a1443e86cf1a22 0x1f1c3be8a850dee 0xc00e88471096 0x218c053801b000a) (w 0xb6a1f5c01110c2 0xd9c16d44278686 0x29c00d801d0e73 0x20ac1f5876e90ef)))))))) (q (q (q (q (q (q (q (w 0x218c14f87df10ee 0xc002801110c2 0x16221f5c8850dde 0x152c25786ef8322) (w 0x2a2c59e8c090216 0x1dfc3c08a470f5e 0x2c723b7c0350ef6 0x7416c83eb0d26)) (q (w 0x4443080a70036 0x2a0e26583a093df 0xfac431851f10d6 0xc5c40883150fd2) (w 0x29c00d801d05b2 0x27bc3f6801110c2 0x20d24f7c0050006 0xfac4f78a858a2a))) (q (q (w 0x27be44280050006 0x21dc4158cd5074d 0xd0c431829f0fbe 0x27bc006828505b6) (w 0x7416c83150fd2 0x4443080a70036 0xba258ec0050006 0x218c06b8b1d0f2a)) (q (w 0xc5c40882db0686 0x1fa44f7800d050a 0x6c00e82d9062a 0xc0088861014e) (w 0xc1f58a85000a 0x20aa3cacd11000a 0x27be3ef887717b2 0x218c008886106f2)))) (q (q (q (w 0x1400187951052 0x22143688894950b 0x2c744ed800c963b 0x1a2c41b8711150a) (w 0x1400187951052 0x20d42898d0893b7 0x2174189881101ae 0x1bdc17483a7050a)) (q (w 0x20bc41d8a8f137e 0x1a341a1829f1062 0x21dc16c82db10ce 0x2184053801b003a) (w 0x276c43183eb0022 0x1400187951052 0xfac42c882a87d7 0x1400187951052))) (q (q (w 0x6c00e842687d7 0x2a164308859814e 0x6843724b1d8022 0x133c276870505ce) (w 0x13c40a6867509a2 0x214400783dd09f2 0x20c45238a8f10ae 0x2c741d4882f137e)) (q (w 0x218c343883b0dee 0xc3ca882913b6 0x2b6c4f744ed800a 0x26fc4ed801110c2) (w 0x1e544148687105e 0x4643180050006 0x1d9c14381f51429 0x3c276815113a2))))) (q (q (q (q (w 0x20c454783eb10ae 0xe9c00882590752 0x1a1c41d86f7163a 0x1400187951052) (w 0x8e42cb44ed93b6 0x1bdc1d38831151e 0x2c744ed86871076 0x1400187951052)) (q (w 0x1d9c1ed84ec8ecf 0x20a43438831151e 0xf6e00280030f2a 0x6400e85d10425) (w 0x1fa40fa859689db 0x21e400881cb09da 0x9ec4188a8f07d6 0x20ec37b8b1d074e))) (q (q (w 0x276c3ca88290d0e 0x1400183db1046 0xf6e268879c8023 0x9641d343eb8546) (w 0x6a40d082c089db 0x13b613084ec8ecf 0xc7a3cac54b0d45 0x29c17e830501da)) (q (w 0x7b418248638022 0xdcc4fb807893b7 0x1441c4838f0722 0x1e5a4f7c01100a6) (w 0xd5c5de4b1d94d2 0x9cc0f64b2f850a 0x303e0cf858a9673 0x30561c7839100f1)))) (q (q (q (w 0x13d2610c3890d89 0x197c3604c2387a2 0x9a4148465f8d8a 0x332631e86c498f7) (w 0x83a66ac2d910c1 0x34360f38bbb18f6 0x31da688c4cb0a09 0x6400e8c778b92)) (q (w 0x1b6434c4d138022 0x229e05388a69a2b 0x345e23086290be1 0x1b0268cc5d31045) (w 0xe243ef4d1b8d92 0x347e367869a9a3b 0x3462690cb150021 0x217442387f31606))) (q (q (w 0x331c34f888d1362 0x1b3c69088670532 0x14453881f06ae 0x2212663c8850006) (w 0x344c3f683f11912 0x286c0068b5710ba 0x1f2450b89e30eae 0xf7426584f50f86)) (q (w 0x2044435886f0176 0x1a64291851f0a2a 0x331c41586d50d36 0x1400188a7103e) (w 0x343250dc011014e 0x29c0298019003a 0x6445e54b578022 0xd1463683a910b6)))))) (q (q (q (q (q (w 0x22141c488670532 0xddc63d820f05f6 0x14c00d8019003a 0x193441d86f70022) (w 0x184c36288849797 0x2f2c17e81cb0b46 0x29c5ab87ed0baa 0x1a3441b89eb0022)) (q (w 0x140018a1b1052 0x2db43f44b578c9a 0x20c45478b571797 0xc50d88290d1a) (w 0x17446844b57800a 0x2d5c43c8b6d10ba 0x20a43468831151e 0x2d5e00280031436))) (q (q (w 0x3352644c0e900f1 0x29c00d801d16ae 0x14416c837496af 0x29c00d801d00a6) (w 0x331e1f48aac80a7 0x14c44283891a35 0xf7462240538022 0x311625784c510d6)) (q (w 0x141455680cd158d 0x10fa66ac011014e 0x342600f8019098a 0x7a4201838700f1) (w 0x33443a82ff0602 0x34241f4850519aa 0x132c5ab8011014e 0x20a4343882f1582)))) (q (q (q (w 0x1e600280031436 0x79c3f683f119a9 0x21ac678885d042a 0x20bc5478ac100f2) (w 0x6426586871062 0x2d5c50d88290022 0x29c00d82d3103e 0x14c0018005003a)) (q (w 0x286c580882880a7 0x208a03cc0050006 0x14c41a807919fe 0x14e5ab80050006) (w 0x132c3438b5119a9 0x1004201886f0fda 0x6425e843f07d2 0xc50d8829003e))) (q (q (w 0x42169cb57000a 0x9ec1d344bd982a 0x20ec42e86f70432 0x741bb8687144a) (w 0x2d5c50d88290032 0x14453881f068a 0x216a5a8c8670006 0x217405d81e31912)) (q (w 0x20c454988810586 0x2d4434682ff05fa 0x29c03c882305a6 0xa6450d88290022) (w 0x14453881f068a 0x14e02988670006 0x1fb417e81cb1559 0xfa42008405097a))))) (q (q (q (q (w 0x4405380050006 0x229e289844085a7 0xb4e00f801905a6 0x10fc5a8c4af0cad) (w 0x34142801f0032 0x12f260ac0050006 0x33443a82ff0806 0x30541f4850519aa)) (q (w 0x2214169886f0996 0x20bc5608011014e 0x1fa434688370e22 0x20a45ab805314f6) (w 0x14e00280031436 0x14e029807910d5 0x3c14e829b1399 0xf4c2cc407990a2))) (q (q (w 0x3540688cb885a7 0x12f607a830487a7 0x29c03980f513b5 0x2f0c0f64a1b8022) (w 0x218e2cf80a710c6 0x29ee1eb80791611 0x204405d8ab3058d 0xae40de88630622)) (q (w 0x1fa40298011014e 0x1fa462e80050006 0x29e2431c0050006 0x20a44158bd90686) (w 0x218c430830b10ee 0x440288a1b028a 0xc002859f00a6 0x218c1c4888490c7)))) (q (q (q (w 0xa645db48638022 0x2e40ac4ab3868a 0x15440978159832e 0x1be415386e50e0a) (w 0x3c26683df07ae 0xc24408885710a2 0x20a4341883b105e 0xc02980110616)) (q (w 0x16540d88859000a 0x20c45478597108a 0x218418588290d06 0x4400280031566) (w 0x1f74431886700a6 0x216600280030fd2 0x1682431c3451509 0x142c1f482f7178a))) (q (q (w 0x2a1626e80110a12 0x14c3b989eb110a 0x218c5b088230a32 0x21f400280030532) (w 0x220454988310d1a 0x15dc2a1487d90ce 0x3d4360814316af 0x21ac01a8ac505ee)) (q (w 0x13740288a850a26 0x1a0c41b89eb0f5e 0xc2c41483091022 0x1fa442c887d10c2) (w 0x1400180530022 0x1c445a04859910a 0x20a4435c683106e 0x3400280030d9e))))))) (q (q (q (q (q (w 0x1b043628613056e 0x1fa42cf83891436 0x216400880050006 0x21665478b6c856f) (w 0x32f215bc2b71109 0x21f600f8019188a 0x1a4420b8075181d 0x640028445087a)) (q (w 0xa145a88051003e 0x21bc2cf887d001a 0x1eac029831f056e 0x1fa440f88591032) (w 0x317a028c0050006 0x147c028487d87e2 0x21643d5887d1046 0x1fa4029881f063e))) (q (q (w 0xc40882b710de 0x9f424e4051800a 0x2fdc0ff82010376 0x43406a80d1032e) (w 0x215c428800f0212 0x7fe26584f507ae 0x2fdc42cc3d70b29 0x141455680d501a2)) (q (w 0x2a3c42b8851001e 0x20bc5608a2d1062 0x1fa4341883713d6 0x21bc26580050006) (w 0x3c1e94a1b856e 0x165a1e9c85710a2 0x32e405981ff03ee 0x73c42b8851001e)))) (q (q (q (w 0x7e41d641f783a6 0x6540c081f98216 0x73c1e98c1303ee 0x20c45238a8f03a6) (w 0x1bdc41c8a8b0eae 0x20bc5608a2d1076 0x1fa4341883713d6 0x21bc26580050006)) (q (w 0x34720e7ca1b056e 0x22141d486c510c6 0x1400181950302 0x309c2ce41f78022) (w 0x3c140827d03f6 0x32e20fdc85710a2 0xeb40fe82650362 0x42c05c80b303f6))) (q (q (w 0x215c428800f020e 0x21bc00280030fd2 0x6ec0fe41fb856e 0x6bc43c41ff8502) (w 0x127413ec61d110a 0x304c0fb81fb032e 0x20e45458831151e 0x2b04516883b0dee)) (q (w 0x184c50d84cb105e 0xadc43789eb0b46 0x1d5c40881cf03fe 0xc2c4148683106e) (w 0x1fa4029801100a2 0x9f20fbc0050006 0x6c42cb41fb8c26 0x168c0fb81fb07a6))))) (q (q (q (q (w 0x2a3c4f58a1b039e 0x20a43418831106e 0x4440880510616 0x1400187e900a6) (w 0x207a028c2b710de 0xc441848829172a 0x1fa4029801100a2 0x304a028c0050006)) (q (w 0x211a0e7c0d50ade 0x104428841f79932 0xd4c0df82c683f7 0x1bf40688b6284fb) (w 0x3c58489d1139a 0x43215bc85710a2 0x1bec5848039032e 0xf7c1ee83d700f2))) (q (q (w 0x215c007867509ea 0x33d42ad43d38176 0x3c1ef86eb0fc2 0x6dc60b859510ae) (w 0x2a3c42b8851001e 0x9f41e982bf1a16 0x20e45458a930176 0x7cc3418831148e)) (q (w 0xc3c414830d1022 0x14c0288307103e 0xb1400180050022 0x2a2c05d827d07a6) (w 0x20c441c8a471526 0x20a4408881f0d06 0x7cc187830d060e 0x44002800300a2)))) (w 0x5180a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(3,927837191354343568),(4,927848737300267152),(6,131954415648880),(8,1491077),(16,13020315655),(21,13020315785),(22,106662762528900),(23,106663836270724),(24,109414427279492),(27,1513254010252525640),(28,145140367032329),(30,92369178460297),(31,109961364504713),(32,13423149193),(36,15089778950057228369924),(37,16980353169),(38,8670825501388973662362),(39,130869245478029966314749971),(40,1089639),(41,1507461),(42,1144045709810909342),(50,14942214005766452543494),(51,1148557009912471767),(52,2793540),(53,3448868),(54,106663299399812),(55,106664373141636),(56,113812473790596),(60,1751973376999989299),(66,1071984270166769859),(68,97318457409704),(77,126033542186047456325828627),(83,1466501),(84,128658296758419),(95,10182836931263069331474),(99,85772108734610),(100,98966516703378),(101,98966516727957),(103,66526628167748),(112,10256777031044749778962),(123,819742003801809042),(124,963857191877664914),(125,963870386017198226),(126,963870386419851410),(167,175926021586973),(172,15975294731985484988441),(204,1297054836638056472),(207,88521290514584),(215,17114734830),(217,9408897926320587399322),(220,1603318854833315861),(224,10773132750418941878306),(226,11544101029),(227,12080971941),(228,12081004709),(231,1540281106178498585),(239,10846928735012546469922),(240,10847144907794660253730),(245,100067236446375),(246,126455515512999),(247,126456052383911),(248,126456052433063),(251,25568911401),(252,792366252237597334144999956502),(253,69521167673662057521627286),(255,162730741145638),(257,10920801280799883427865),(261,3394592755719044743193),(276,8781713157803979694253),(282,1342104578082299938),(286,1914088669464338473),(301,1396146124410462255),(302,1333126515751460872),(303,1342104577746755623),(318,169328347815956),(323,11216124826914795126824),(327,1080978823360118984),(328,131953275027628),(329,131953275011240),(340,117570176023058208151322642),(347,3122285372470385274651715274855088215141064724),(351,169328347856925),(356,72846340961487381033566376),(361,195717969240100),(370,66526628167753),(376,1121523315305283753),(377,8781713157805590405295),(398,11807303349947760787501),(406,3210102802481504731161),(422,169328750534685),(424,208915598368813),(458,139650796044470),(459,131957302050973),(463,9408686257138100986026),(464,31133049957880832020783129),(484,8634067138824441004186),(489,841883856428504253401124896793),(490,186923151368259),(493,27984805907),(496,128106796474565),(497,13423386818),(498,13691822274),(499,13691846853),(501,27984846867),(502,186925366075412),(507,12027664488512367419458),(508,252562438029986288850331385860),(519,963883583378350274),(520,1035941177416278210),(521,1035945575462789314),(522,1035945575865450695),(523,1035945575865442498),(526,26296830071498064200409110),(527,34156102471260893316792361),(531,815249400095998013),(572,1663173),(586,45083936596009),(588,12175351037690066329669),(601,17114833134),(603,9408915964909761839248),(604,1513271052884099148),(606,7932955736241568268447),(611,14832672962),(619,1396148323769270294),(620,15121652085187000624538223610226065412),(627,66524614721568),(630,175925887361063),(638,1032550203062307902870994173993),(639,1139543211373101216),(693,14832246870),(722,12617964804669589348377),(724,3416137),(768,9335119983611806351492),(772,138554573168874),(773,563012083210911804),(815,140203907686590),(827,28991701042),(878,11437373171306787651609),(879,5503524884),(880,14499438098204019703812),(881,227054654545975),(882,14647012050793696116740),(883,14794586003383372529668),(884,14942159955973048942596),(885,14794631044877875544068),(886,15089787958356128956422),(887,140752254009377),(888,17114800191),(889,50583038361636),(890,1477228511432826888),(891,3547457),(892,27716632626),(895,3252489),(896,196828621234214),(897,208915598630972),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(901,124824616366432827151122451),(902,14351918195407746891782),(903,589329584920319404785757773849),(904,3481969),(905,130869245464505973024653331),(906,28454830130),(907,3187039),(908,28253503538),(909,28723265586),(910,3514711),(911,3252501),(914,1053968770736341170),(915,1121499673590669476),(916,3547417),(917,3186971),(918,3219739),(921,3514715),(924,9334894773945100435604),(927,3219749),(928,3252517),(930,3350821),(931,3186983),(933,3252519),(935,3350823),(938,3449129),(939,3481897),(941,3547433),(942,3186987),(944,17614096474918247351157474233877225490),(946,3121467),(947,1387141674136035363),(948,3285297),(949,3383643),(951,770076078898024136238843502614),(952,3449141),(955,3547445),(956,1076469725167599760),(958,3449143),(961,3547447),(962,3383611),(963,3416379),(965,3416411),(966,11695578040494670872580),(967,3187007),(969,13020315653),(970,25503178877),(973,991268),(974,27985068082),(975,3187015),(976,175926021562405),(977,3252551),(978,3318087),(979,562164749208782972361513193563889130848260),(980,2810185),(982,3449161),(983,3481929),(984,3514697),(985,3187019),(986,12212041833064035303428),(987,3318091),(994,6107504690),(995,3449173),(997,14832083065),(999,1139515171880214682),(1001,3449175),(1003,13020315665),(1005,13020315793),(1006,119859787743322),(1007,106665111339066),(1010,25502392379),(1012,106663903379496),(1014,126456857509990),(1016,102266795630643),(1017,3449189),(1018,1053944575775555645),(1021,3023207),(1023,3449191),(1024,17249018001),(1027,3383659),(1028,3416427),(1030,3481963),(1032,106662829637656),(1038,17248166008),(1039,106664708685876),(1040,55617266225358528721338500),(1041,109964183093320),(1042,128655880765546),(1043,17047240850),(1044,136352462159992),(1045,138551485415548),(1046,106664842903606),(1049,141296975978588),(1050,117660764487766),(1054,8523364143188296319128),(1055,107605171091967062931996676),(1057,27985420348),(1058,23891124265),(1062,4612194981814089474089),(1063,1071985919098699949),(1065,71032730817084561135534275),(1068,2916419),(1073,8925978683),(1077,66528037683241),(1081,11806425146921314607145),(1083,139100771754117),(1086,12101528030948740112409),(1088,169328750534697),(1092,1121523314298650777),(1093,828761849185239188),(1094,68723436593193),(1095,76171182144862937689981130),(1096,8781690634857503408260),(1098,17181958207),(1100,923340188796805266),(1102,562982942327324692),(1104,8043600154838470156311),(1105,1121524415085543584),(1107,8560257634635324358792),(1108,1630365194696581194),(1110,13356586755628168167498),(1112,7969961829224152187012),(1114,1116999370014695484),(1116,563012079788154921),(1129,981897980142665818),(1132,1148557009375559900),(1231,8560329690579088072873),(1232,8120844338),(1233,3121509),(1234,68725651423300),(1235,14462598659850004201478),(1236,1582191371073917402547305542893572),(1237,2089281327771555914135819929124868),(1238,68312389428000567644946627),(1239,127008023134409),(1240,25502392373),(1241,1058466873409683663),(1242,2761003),(1243,3375225),(1244,66527836299302),(1245,2809977),(1246,2916517),(1247,3383607),(1248,4464575970688150986793),(1249,4464575970687882510377),(1250,1541626553982344917482255098626052),(1251,1541626551262151142884897198227460),(1252,12629004730225485405573400152579817476),(1253,1062978719374139562),(1254,14351864145614343290884),(1255,1612350796187099174),(1256,14499483139698522718212),(1257,1582216129875072045039775274549252),(1258,589330491430522965431245996164),(1259,76473302905766062459060356),(1260,9335047917222749143172),(1261,69520245214845787197210774),(1262,1400652473018236948),(1263,11437445230550093021225),(1264,11437373172956055093273),(1265,3481957),(1266,140754200363223),(1267,1071971074416656455),(1268,990912328639144083),(1269,3481959),(1270,2941239),(1271,1148550408949964933),(1272,2089303614319446410256819423412228),(1273,1697890048424689684),(1274,1148554810352271576),(1275,140204713058511),(1276,112712626946228),(1277,7010609527555657932954),(1278,990912327229857971),(1279,140754468577483),(1280,8744671015681398014084),(1281,140204444623086),(1282,8818439988574923710608),(1283,3121515),(1284,8634062628077853401235),(1285,1153058407294771353),(1286,13208377722364716834889),(1287,414376250594205737),(1288,140754199945369),(1289,140204444156057),(1290,23891353636),(1291,3383655),(1292,205513764180521758627308027908),(1294,1387177408666705956),(1295,136905372795096),(1296,136905372786904),(1297,1121496924677259414),(1298,544968544220520489),(1299,22817759237),(1300,1540287703517159503),(1301,12101528030948740333576),(1302,13209409044479287640143),(1303,3473529),(1304,544975691784421384),(1305,19931889700),(1306,169328347856901),(1307,9408924972109151125670),(1308,1396149973305188374),(1309,3088753),(1310,8120729636),(1311,3088743),(1312,66527836299334),(1313,2924853),(1314,1121523865061073065),(1315,3416405),(1316,12617996332616565530703),(1317,508940846780293161),(1318,196268329041940),(1319,206724830609554),(1320,140754602647711),(1321,3514709),(1322,235850747641876),(1323,824258248953872534),(1324,3407993),(1325,8338874179505261805714),(1326,3800421137436423536662),(1327,1044962122310926447),(1328,544969643463589910),(1329,4058747614811979849778),(1330,170978017976361),(1331,1153058409979502793),(1332,3416445),(1333,1153061708514517182),(1334,208915598639163),(1335,1121500773102297238),(1336,1531271706625613849),(1337,22817726469),(1338,8634062628077853696147),(1339,140754468692156),(1340,855787295844245658),(1341,2697748665027569517118707694960644),(1342,1121515067961417897),(1343,3448953),(1344,2629753),(1345,3800421132487614603289),(1347,1040450275608436886),(1348,1153058409979510985),(1349,3514649),(1350,9335137999109827461252),(1351,3416421),(1352,118761685434451),(1353,3416373),(1354,1153058408301519029),(1355,1153058409979633880),(1356,927846537807249552),(1357,1040432131384615062),(1358,8781695141208057897161),(1359,140754603008207),(1360,8781695141208057634985),(1361,1612345297286537254),(1362,68614510224959426863972484),(1363,2916357),(1364,369335306182492180),(1365,4612100382582012002324),(1366,66527366266918),(1367,1121523865061089461),(1368,1153058409979224233),(1369,3959857193),(1370,120411020517526),(1371,712709),(1372,94905288805022433649508378),(1373,1612349146651091017),(1374,2940996),(1375,1333127614860394504),(1376,3383639),(1377,28186746933),(1379,828762948696719399),(1380,1153058409375244441),(1381,1153058408301502617),(1382,1071983720074371111),(1383,66525956964372),(1384,8781695141208057831625),(1385,1153035867306328217),(1386,1139532213303509124),(1387,4612100383681657872406),(1388,77380144830941916288123055),(1389,1396149973305188390),(1390,136903760986184),(1391,8744810654758710935684),(1392,70126220762173494508462216),(1393,1153058407294886041),(1394,3121273),(1395,8389599324),(1396,23958888540),(1397,8389361732),(1398,8389361737),(1399,1387141674136125465),(1400,208915598639157),(1401,66526628167700),(1402,12618036868861838114889),(1403,103366957998188231062380569),(1404,8389599285),(1405,5503483924),(1406,45084540575769),(1407,991300),(1408,991305),(1409,2916425),(1410,1531274456679751705),(1411,25234964625),(1412,14315015698961427202052),(1413,8523251546600273944726),(1414,169328750534692),(1415,186923151482953),(1416,1441184320042999840),(1417,119307280457797),(1418,140754602647735),(1419,186923151409229),(1420,1396149973036736534),(1421,1396163716932083743),(1422,3121473),(1423,8120885298),(1424,186923151450132),(1425,1153058409375244457),(1426,23958888508),(1427,8389165116),(1428,140751448309853),(1429,2916429),(1430,1697891148070535190),(1431,563012083210690601),(1432,17181958255),(1433,1612345296145539113),(1434,8080624266071344644251),(1435,25502916733),(1436,126456656363687),(1437,28412966764658828836749337),(1438,186923151450180),(1439,1153061708514156719),(1440,202317723713577),(1441,1396148323769270310),(1442,66526762426390),(1443,12617996332616565317657),(1444,2793545),(1445,3088457),(1446,12618036865013211799574),(1447,66526628208660),(1449,1333127614860410888),(1450,195717633581097),(1451,1157545515321802906),(1452,128658297348243),(1453,11584834533905645584410),(1454,1612349146650828835),(1455,544986137950068761),(1456,328795761704058921),(1458,1612349146650828841),(1459,1387137825643986969),(1460,140204713058535),(1461,1153058408234393753),(1462,23891189801),(1463,1153058409308422345),(1464,140754602025023),(1465,1387141674270367780),(1466,1612350796187099206),(1467,1387141674136125481),(1468,102264313192509),(1469,124259512541362),(1470,27985420380),(1471,209464347942954),(1472,139650191056955),(1473,140754603040999),(1474,124258908299445),(1475,123875410563966681466545386598760192196612),(1476,14610172612439680614406),(1477,421967250557172199599835663569578553819140),(1478,837767947586076827),(1479,1715905546580017174),(1480,1441214007326613536),(1481,8670992152169519866010),(1482,8120606761),(1483,124258908332215),(1484,563012083211010128),(1485,68725651423305),(1486,68725651464265),(1487,140204444573927),(1488,6174687305),(1489,16711917713),(1490,202317723467817),(1491,140204713124078),(1492,170428262178854),(1493,9408681751339450286230),(1494,1387141674538803236),(1495,1810577),(1496,60480052314180),(1497,1153058408301404313),(1498,968389381894693023),(1500,140754602614943),(1501,8523251547150365376681),(1502,563012083210747952),(1503,972895731106521283),(1504,855787295844245674),(1506,17114316911),(1507,140203505017022),(1508,70729171056983362579579052),(1509,1603388131247276085),(1510,1153058408301519001),(1511,8670825501939333480623),(1512,120410617757789),(1513,9445818464106941358256),(1514,950363987597811866),(1515,25301065788),(1516,8389599292),(1517,66528037683280),(1518,1396176911071592495),(1519,130307832791211),(1520,8892398125842777112708),(1521,118211594494150),(1522,8560329699926614810820),(1523,120411020517574),(1524,8781708645408662216902),(1525,1062978720179642575),(1526,9445818463007429746864),(1527,1441214007326769193),(1528,1657386792661942313),(1529,7932955736791659724953),(1530,544967994062028825),(1531,17115392637100354808231985657279463428),(1532,972895731106373785),(1533,1657386792460804137),(1534,1751945887061426180),(1535,13135468934799720595492),(1536,1085496718383702214),(1537,186923084300365),(1538,109963242938420),(1539,77380587566286841209553028),(1540,12101424440460393652249),(1541,10920801280799883444249),(1542,7600842276523323031684),(1544,28253544498),(1545,188022797295638),(1548,1333126515751460900),(1549,120960977616923),(1550,139650997346483),(1551,17047404627),(1552,140203705983159),(1553,1531268958182203412),(1554,1261025489796145160),(1556,12618072897658857078863),(1557,186923151171603),(1558,1121514518809600153),(1559,1121516718168400025),(1560,927840490963058740),(1561,193132549993065123368197554182),(1562,57495804275338517997267879484906291226),(1563,11806425148020826218537),(1564,188022797295686),(1565,208915598368821),(1566,1540282755446259779),(1567,1540282755446284355),(1568,1153058408234295449),(1569,1582191376212774491127563522457604),(1571,7220738388763216614395942912786436),(1572,11437445230550361497641),(1573,3858156880637391869223934248450029711232385028),(1574,200569863221943472370722406404),(1575,188022327492615),(1576,17181638801),(1577,17181057110),(1578,202317723713553),(1579,45083533918249),(1580,140751985180753),(1581,186926976614468),(1582,20737073193),(1584,1067457028019355804),(1585,1441214007326769199),(1586,22884794418),(1587,1896063277382287382),(1588,1342130966160039973),(1589,544968543817842708),(1590,544968543817842713),(1591,1558297154291458074),(1592,8892389116999288766630),(1593,62266099888742817472839812),(1594,1387141674135920659),(1595,9187518980837935972488),(1596,1540278906216013846),(1597,131954214576300),(1598,1927017100693637863179502787624964),(1599,819740354534367378),(1600,140203236384958),(1601,1513254010252492869),(1602,229253677752355),(1603,208915598319661),(1605,5503483954),(1606,9408686257138436554922),(1607,114852564914242654587453444),(1608,963211045192985788600021024774),(1609,1441220603456757785),(1610,3023205),(1611,196270409760809),(1613,71637488735172821102510234),(1614,68723033915433),(1615,68723168157737),(1616,855786745484386458),(1617,139649251450917),(1618,18740564061042717273276436),(1619,1873557925038317609),(1620,20871528498),(1621,3121220),(1622,1035945575865442501),(1623,8892375597402300137608),(1624,3210039746589029187609),(1625,3210102798083458220057),(1626,369327608728797206),(1627,9334971339537013407876),(1628,17115575191167699038926681480905146372),(1629,1035945576201068743),(1630,75264524574546076341141640),(1631,138554371817629),(1632,23891189805),(1633,208915598639149),(1634,1153061703145193624),(1635,109409527980070),(1636,140203504820414),(1637,1950088878576943126),(1638,860289795624386715),(1639,5503524914),(1640,5839069234),(1641,25569148978),(1643,170849024859902946555495235588),(1644,1399617497595567998504921670402052),(1645,4612077868981921660953),(1646,229254416080946),(1647,1121515067961442473),(1648,12175256455500821782597),(1649,3210039746039273373721),(1650,25502392397),(1651,68727597391925),(1652,13578199816260813209647),(1653,6174728265),(1654,17114833086),(1655,17114832959),(1656,195717969125417),(1657,1603391427432587305),(1658,27985141810),(1659,136904768676024),(1660,186922815692829),(1661,1531399801005391901),(1662,186922815856717),(1664,544983389171138582),(1665,10404224882845128286229),(1666,71939609680754869359984808),(1667,140204713033918),(1669,563016477431971865),(1671,17114800318),(1672,188022327394326),(1674,136905372795064),(1675,8892393622247847977167),(1677,140204713058494),(1679,140204444418232)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475943,get4 s2475943 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475943 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x229a24eca8f0b29 0xadc2e58835080a 0xf7c1ee83d71046 0xb1415f81b7093a) (w 0xc5238a9307a6 0x2ec00f8019000a 0xc3c52742b790ba 0x14001801100a6)) (q (w 0x20e454582b687a7 0x21d442e83d31062 0xf7c53d42b780a2 0x214628f86968fc3) (w 0x1564415885d8daa 0x19d403c84f31612 0x215c002800f0006 0x101428c844080f3))) (q (q (w 0x662e3801f0032 0x171c03c8c5d0589 0x1400183dd1046 0x7cc18f83df07ae) (w 0x21d402982b901fe 0x2ec15b81bd00a2 0x644f18cf2803f 0x132c16288350ee6)) (q (w 0x6f400280030cea 0xf745268cf08033 0x6400f84f480f3 0xae407f81f3063e) (w 0x21d405d82b700a6 0x1f842cc401980a2 0x1ddc16282c706aa 0x643e487cd13c6)))) (q (q (q (w 0x215c00782b7037a 0xf4c5e5400f8176 0x1dcc54989e31062 0x14001800f04fa) (w 0x19742c4400f8176 0x7e0c480f88033 0x3c430830b1169 0xc41580530022)) (q (w 0x6c00e8427000a 0xade0078861014e 0x18b44f786c90d7d 0x7416d805110ea) (w 0x3c43080a70036 0x2dc41d3401b856e 0x1b2c00682851682 0x1bdc41b87110036))) (q (q (w 0xc1c3f4868d1076 0x14001830b1052 0xadc43b886710c6 0x14c008800f10c2) (w 0x2e54414400f910a 0x207c18687e90622 0x14c007885b0612 0xe00180050022)) (q (w 0x162c6863b05e5 0x1e2007c0f505fd 0x6e26580118176 0x214200ec51f16dd) (w 0xa6c16240518b9a 0x2eac3ef4053836e 0xa5414b8299105a 0x29e001802f005a))))) (q (q (q (q (w 0x6ec15bc1b1138d 0xf4e3778106863f 0x3542818177020d 0x165c42282b6884f) (w 0x141424d8502856f 0x13142e1843e8937 0xf7c1eb89c48cbb 0x1f8636586b08ddf)) (q (w 0xb5c16d83150389 0xdbc36586b490af 0x2b5400187db0c02 0x1f6e00187db0c06) (w 0x216e2c686370b7d 0x5123edc7db104d 0x904117486182c2 0x219e0af814290c7))) (q (q (w 0x20a2437c3cf0b29 0x21c2c4487595fe 0xc4eb48778116 0x1806001860090f3) (w 0x172442c00313a9 0xc500405d8006 0x22d600189d8914f 0x2b7a4e2c0031519)) (q (w 0xc41049d58006 0x275e0018be09043 0x2a924ecc00315a9 0xc44849ef8006) (w 0xc600180309123 0xba458c0031161 0xc038402f8006 0xb6001802c80e3)))) (q (q (q (w 0x1ba036c00300d9 0xc606406f8006 0x286e0018c069403 0x32da526c00318e5) (w 0xec461e40038006 0x29ee14189d2949f 0x2a1616c80a31041 0x2a364b48c49128d)) (q (w 0xba40ea80d711f1 0x249a552ca8d05ce 0x32ec2204ac58c2a 0x63407c4ad5888a) (w 0x2b7e33e82fd0602 0x20425a8c29705cd 0x204645d8009000e 0x2d8e1f582a10dc9))) (q (q (w 0x2e564a98b431281 0x231400380091059 0x2f0e0f285b8976f 0xdbc35a4bcb8b8a) (w 0x13344d04be18c02 0x1ac41b589c4980f 0xda43594c0d8d6a 0x30342b489d9138a)) (q (w 0x121c0b6805c981f 0xc5418b803c982b 0x309e2e48a44982f 0x205261ec2b51059) (w 0xd9402e4c458dda 0x2c0634c4986c6 0xc0459c82fe98bb 0x2f061b38bc09673)))))) (q (q (q (q (q (w 0x317e2e7830f0d31 0x31ce2218cad0889 0x3f2644c2ad0cfd 0x49e0938125013a) (w 0x22c0438baf0b09 0x32660a08546975f 0x314265bc3c107c9 0x21da400c5151002)) (q (w 0x1ffc2d048779746 0x32ee2a786a29747 0xea266ac141067d 0x81c17f4cf1832a) (w 0x1b2c4744207860a 0x12c04580870b12 0x33ce1e384168097 0x208267fc3c70821))) (q (q (w 0x1b7a684c2d9013a 0x118c2a04d0d8176 0x124424f864e9a27 0x34761ac83a69a33) (w 0x19f427080c705b5 0x348e58088cc9a43 0x22c04385850a26 0x2382692c56b11a2)) (q (w 0x20064688d251002 0x20ce025883311c9 0x200255fc035157d 0xd2c5ec4d25963e) (w 0x27a627289e89a4f 0x22f224fc49f1851 0x123c46b8bf11536 0xe245bc48d787ea)))) (q (q (q (w 0x184c13286c5074e 0x269c01b827f0caa 0x2394443807b0f7a 0xd645ec4b798096) (w 0x6045c880389853 0x3540ca85030216 0x30a44e886fd16f2 0x23742c285270832)) (q (w 0x1ec42a88e90da2 0x132c27d808b010e 0x20cc2ab85590a96 0x2b0441b87110d02) (w 0x1bdc41c8a8b105e 0x239445d86871076 0xbfa5bcc8010096 0x230446483070712))) (q (q (w 0x43427380bb0696 0xe8c34388391516 0x22f401c8bd9073a 0x43620c8295050a) (w 0x194c46b84910a01 0x20dc38883571182 0x2b0424d80cd093e 0x1bf40868bd9105e)) (q (w 0x1614614852713a2 0x33447486d111ba 0x21546928b790936 0x13ec045808700f6) (w 0x155c2ac854b0996 0x20bc56086811066 0x12c47288bb0d0e 0x1fac2b8410d9002))))) (q (q (q (q (w 0x2f6447243a38dda 0x7e40f044e78096 0x31f44d382ed032a 0xa84384874d13a2) (w 0x221c42a8b091922 0x17c2b841f980f6 0x32445b183f303f2 0x12458487050fd6)) (q (w 0x141424d84e706b2 0x43446280d7168e 0x26fc5608a8b0dee 0x20c441788391076) (w 0x221c03d88550d0e 0x156440084cb1176 0x239441985570a9e 0x7dc4d8407b8096))) (q (q (w 0x7de271867e821b 0x162203dc07b1039 0x29a404580870f2a 0x12c472807b1062) (w 0x2c1c03d88768097 0x21c594404b8096 0x132c172407b8116 0x148c4708521119a)) (q (w 0x1ec629804b18a2 0x21c2b5858480f7 0x132c06741f98116 0x1ec36788e10937) (w 0x234428b81f889cf 0x7e458984e683f3 0x348a0fccbaf0096 0x152c04585850a42)))) (q (q (q (w 0x1b3c470808703f2 0x1942025c07b0096 0x9fc328407b8506 0x22e13f8a7a810f) (w 0x23a20fcc3110d39 0x1564353404b8096 0x2df43e844e786b6 0x194e0be85028ad7)) (q (w 0x1ac2340c1510751 0xf0c208474d8bf6 0xd0c0d682d48fd7 0x2e5a400c6a50b2e) (w 0x32b4221481d89ba 0xa5c4f04833997a 0x21de0d6879a90ab 0x188a443c79d0fa1))) (q (q (w 0x6842cb48bb988a 0x23061bc8a38917b 0x334462c4dd0a21 0xd863c683609193) (w 0x20123c6c3670d71 0xd2c43948cd9996 0x22761a7889c91a3 0x235e1558d091671)) (q (w 0xaac07683090601 0xac41c482fc91bb 0x1ca639487cc91c3 0x22423e6c04b1531) (w 0x239602580070012 0x239200fc0a5003d 0x243f648e995a2 0x11123f6c04b000e))))))) (q (q (q (q (q (q (w 0x31fa53dc4410946 0x129c3f54a99814a 0x2b46136822e8fd7 0x2f2a583c2b11919) (w 0x19e44f74b138c62 0xede1db83f893df 0x32e21fcc02717ed 0x543774b298052)) (q (w 0xc7e00a831e8ddf 0x311a5bcc4cd1895 0xa5c59d4b7d8106 0x28060258a009677) (w 0x32744864b9184ea 0x2f2e36786bc975f 0x85a5fbc18d0ef1 0x11fc1f24c4584d2))) (q (q (w 0x20aa623c4410886 0x312e0258009000e 0xf4a4eec9dd13c1 0x291c54584f30a96) (w 0x2ec4f0877b0f02 0xf4e14b84cb01ae 0x245c4b18a0b1201 0x314e13b864498a3)) (q (w 0x1af263ec63f0d7d 0xe3c63e4c7f8c7a 0x323618781ec98fb 0x2e2a64ec1e305f9) (w 0x6dc4e44cad87ae 0x2b1449244cf899e 0x6f45b949c99252 0x12c0038a4c958b)))) (q (q (q (w 0x332e581891e9973 0x12c3608bf70d79 0x349605281429a47 0x15242a081610285) (w 0x34ae0c683929a53 0x119a669ccd30d45 0xa7c48d4d2d88f6 0xfc45d84d2f923a)) (q (w 0x1f92699c3dd1a63 0x6ac1124d3594d2 0x2ec61ee8bb09a6f 0x22269cc5150a11) (w 0x160a69dc66b047e 0x83401e4d3d851e 0x2b2106c8330096 0x1f1c59e4833831a))) (q (q (w 0x18cc35e4d3f908e 0x14cc0bd8d029a83 0x1ba43a14d038a6e 0x33a26a2c1c11a87) (w 0x1c143868741107e 0x1a043554d479612 0x1bdc4188a6906b6 0xa0c1d346819076)) (q (w 0xe3c6184d4986b2 0xec1074d4b8722 0x353614f89a0841f 0x24726a7c29f0f39) (w 0x6246924d518696 0x354e32186c49a4b 0xc1240fc2b5103d 0x4b43894d5581e6))))) (q (q (q (q (w 0x2d64e886e1016a 0x150a096c5c90b71 0x116c02e85610272 0x2f8435841398096) (w 0xc50d47138096 0x355e02585630aca 0x2e2a6acc26f045d 0x35642fa4d5b86f2)) (q (w 0x1c00487de9abb 0x9c41174d5f8096 0x1f6a6b0c5f70be2 0x358e02580070012) (w 0x288c185809d1115 0x14542854d658566 0x35a613a81ea9acf 0xb9c0fe839d0581))) (q (q (w 0x1fe44df875b0eee 0x7540de85990fde 0xce413886c49ad7 0x5846924d6d8716) (w 0x152446285411adf 0x35ce2548d7189ba 0xc042dd8bf70b71 0x243f44bf78096)) (q (w 0x196c00c4d758096 0x22d422d85448033 0xdac1b4832f00ba 0x93c16e465b8096) (w 0x12c62442dd84a2 0x35de36c8a669893 0x142428784e101ed 0x1b0435e838d0ef2)))) (q (q (q (w 0x10ac2c54d798096 0xe4c69581870a1e 0x10ae36086bd04ee 0x161c2c58481051d) (w 0x1afc5c883048903 0x12c00488289af7 0x35fe12782da9afb 0x360602580030d66)) (q (w 0x26826c1c6d10d81 0xc42de4d858532 0x12c50080070012 0x362620185bc9b0f) (w 0x21826c5c5c30c5e 0x218619f83390316 0x180243cc04b10f1 0x12c44246018096))) (q (q (w 0x176025805c910b 0xfa3bcc04b0ef1 0x12c01e403f8096 0x229e02588a6807b) (w 0x22d225bc04b096d 0x12c4e248b58096 0x275602589d4938b 0x27624ebc04b13ad)) (q (w 0x12c50249d98096 0x260258008940b 0x286a003c04b000d 0x12c5264a1b8096) (w 0xe0258002949b 0x303a606c04b1819 0x12c5f04c0f8096 0x305e0258c1697c3)))))) (q (q (q (q (q (w 0x3562025c04b1829 0x2dfc3524c15866a 0x303e36b8c0e96ff 0x1726acc44913a5) (w 0x1afa6c6c36b06d2 0x6441d44d8f8c86 0x364e69389709b23 0xa6cac03d0879)) (q (w 0x1ad435886058c0a 0x2b7e0178ade9b2f 0x2b2456585250bb1 0x17e44278ad09b33) (w 0x2184055833e95a3 0xda433e86b3048a 0x4ec22d805c9b37 0x14da6cec5430a82))) (q (q (w 0x79c1804d9f8a9e 0x1afc3198cb89b43 0x132c6804da3967e 0x369e15788269b4b) (w 0x1442235c46b063d 0x190c65c4da989be 0xe3c17e4dab8c82 0x128c2074dad83d2)) (q (w 0x16e40f488e88947 0x36c602b81c49b5f 0xb2410c821018e 0xc1c64e4db38b1e) (w 0x91c1484c9d8556 0x306a148c217042a 0x306e53683270a96 0x23942d686790a21)))) (q (q (q (w 0x1c41a4db59b0e 0x1c01848358012 0x2ef26dbc40b081a 0xc1c5dd4db9850a) (w 0x13840364dbb8556 0x3d42da8da90a22 0x36fe3a087049b7b 0x19c4334824b0111)) (q (w 0x18bc3188cb89b83 0x37160c8810a9b87 0x371e07984e10a21 0x209a612c1971849) (w 0x11a26e4c0070012 0xf445bc4dcb88f6 0x12f61c884bc96f3 0xc26d5c0f51b55))) (q (q (w 0x3a41814dcd8816 0x19046c44dcf8722 0xe4407783049b13 0xe3c0f18d549ba3) (w 0x101c6d44dd38566 0x172c6c44dd58012 0x373e1868dce9baf 0x267e2e583ff133d)) (q (w 0x37661c783910011 0x1b0435e83910ef1 0x376e07685170a1e 0x30ec3b2c765064d) (w 0x2a0461b4ddd869e 0x357c00387e9001a 0xe241c783911a96 0x2a7c3608dd906ee))))) (q (q (q (q (w 0x29365268db4986f 0x163c6ea82fb0b7d 0x1aec6db8a4d00e2 0xc12526c38f0722) (w 0x36a46dac67d005e 0x1b146d58dcd0a22 0x16d46aa4a4d949a 0x16d66e382b30d8a)) (q (w 0x16d41c783911b6d 0x18b461b45b59b8e 0x16d62da8a4d0d7a 0x1b12526cc9716d9) (w 0x2ec4774c378722 0x2e1e0978b86992f 0xe0a6d4c5dd0b79 0x3ac65c47918f22))) (q (q (w 0x36de284850b081a 0x1b926eac2a70df1 0x13145694ddf854e 0x13c4266896695a7) (w 0x369c16d4de1967a 0x1ce615687389b4f 0x378e1b686070d65 0x30ac27c84cf09e1)) (q (w 0x2a3c5238b2b142a 0x18842d144cf87ba 0x138c68941d383a6 0x10843d8871a89f3) (w 0x25d2210c3f10996 0x3f2689c9870a9e 0xe6a07ec189014a 0xa5c4e14de584e6)))) (q (q (q (w 0x379e6c686b89387 0xb5416d8313018d 0x20dc341899a9bd3 0x257a6f5c59513c6) (w 0x250a6f6c98307e2 0x327e48c892f193e 0x24b46b5c2971ad5 0x37be4c389171282)) (q (w 0x14226f8c6d10b05 0x251a214c4350852 0x132c4b644358996 0x4940b180c89be7) (w 0xa6455c41238246 0x2ae60ae814282c7 0x2ef26fac18b0a89 0x265c14286150696))) (q (q (w 0x26744c489551322 0x9bc2f94df79232 0x11e42a04df984ee 0x16402d83729bf7) (w 0x10cc23f83e69bfb 0xf9c00588988867 0x268c3f2447f87c6 0x380658189629bff)) (q (w 0x380e27184e500dd 0x2ae2702c8490fc9 0x380c2a04ab9813e 0x22641f24e0388f2) (w 0x1c244cc009000e 0x1504703c4e309ca 0x382444c85449c13 0x380c23c8df508f2)))))))) (q (q (q (q (q (q (q (w 0x1fbc50b8a0c9c17 0x16544b9898912ca 0x273a706c991132e 0x35d43f68e0f83aa) (w 0x17342e385d3001a 0x285c41b86831afa 0x20942ca87ef13c6 0x2edc004800707c6)) (q (w 0x37d41e783891c12 0xccc33f4e1188f2 0x384e27188268667 0x385623c89e90a82) (w 0x3270bc4e5104d 0x17246824e19800e 0x382c7088e149a0b 0xc4c16b4e039c06))) (q (q (w 0x384657f89509c17 0x3e2525c3571495 0xaac16c4e15814a 0x387603b83929c37) (w 0x2fd6496829917e9 0x2d6a70fc299163d 0xe844784b5b8532 0xaac68483009c43)) (q (w 0x24d4546890c9c47 0x389632388e4951b 0x1444284851d1531 0x32662728c989c4f) (w 0x357613b82291ab9 0xf9433c805b1ac1 0x11e444c80090a8e 0x11e46fa8d5d1c12)))) (q (q (q (w 0x1a1414c89f287cb 0x380a44cc955125e 0x13942a143e587ca 0x17da4f9c18b00da) (w 0x15042a28679066a 0xf961f28e0308f2 0x50a6aecc4905b5 0x15226b0c1610316)) (q (w 0x380e0058d6109c6 0x38a64b8849b1331 0x11e623c8e03098d 0xf92701c29f1915) (w 0x2cf44b7447988f2 0x278c52988370d06 0x2bac4cc4e2b8fee 0x35866b085489c5b))) (q (q (w 0xacc0384e2f96b2 0x38ce69285489c63 0x261c4cc89c1122d 0x2b24e0c9531282) (w 0x6340c5806d0566 0x38de1848e1a9c6b 0x24544c98b2f1255 0x38ee13b86bc9c73)) (q (w 0x25c44c38a0d1329 0xb6a71ec98f12c6 0x319271fc16b02da 0x24ac2658b3d0532) (w 0x22c2632c95112de 0x132c4b84e41855e 0x39162b0805c9c87 0x358600584631ac1))))) (q (q (q (q (w 0x391e33f82af00d9 0x32e26b0c4e31ac1 0x11843244e49831a 0x37e411585f30bee) (w 0xf9626383e48c93 0x2fa26aec2ad1ab9 0x1de435e4be98c7a 0xad44584e4b97ce)) (q (w 0x8ac2fb48b18cfe 0xcce19985489c9b 0xcca715ce2b0b29 0xf941e083bd09c6) (w 0x9a4129433388f2 0xab40e343e584de 0x25041bc89c088f3 0x1c0a149c192a6))) (q (q (w 0x39460de892c9c9f 0x34ba729caeb1339 0x4f40364d2f8fe2 0x395e2658c8a9cab) (w 0x385272cc1c305a9 0x78c17e8305061a 0x396e159806c9c2b 0x24fa72ec09d0059)) (q (w 0x5540674e5f853e 0xde449e4acf959e 0x36fe6df81c09cc3 0x398e4998af51271) (w 0x169251aca3510bd 0x399647e893d1bda 0x399e4b48b4711f1 0xb525c6c15f1719)))) (q (q (q (w 0x1622734c2ab060e 0x2672735c5450306 0x2552736c9550fca 0x2940164e6f9702) (w 0x36d62728db49ce3 0x39ce5008cb90605 0x247273ac4dd0a81 0x2ea273bc34b06ae)) (q (w 0xc5c0634e7983aa 0x222a73dc2db05aa 0x249273ec2ab0616 0x250a73fc9111102) (w 0x26244cb8919109a 0x2acc4974e8192aa 0x3a044ce4e839232 0x264430a8db89d03))) (q (q (w 0x26744c489971232 0x3a1e09f85449d0b 0x3892742c3431d09 0x3a26037807100da) (w 0x21d2728ce51122d 0x107a43ac4e5079e 0x265c48c8943052e 0x250c1d08902883f)) (q (w 0x262448c896512e6 0x21d41998d0e9d17 0x19fa43acdfb1c2e 0x2c9c4cc4dfb856a) (w 0x3a3e593899c9d1b 0x16fa748c6cd167d 0x132c57a4e9384ce 0x3a5e62483389d2b)))))) (q (q (q (q (q (w 0x3a3a74cc35716c1 0x3a3e4aa899d0696 0x11e6198847904a5 0x222a749c26b1d25) (w 0x2d0448b4e9b818e 0x3a7e36c8e6a9d3b 0x21d427183bd0a81 0x256c73c8932877b)) (q (w 0x39e243ac9451216 0x25547078ea193da 0x262448c89911286 0x3a9624283e69d47) (w 0x3a9e018802d0a1d 0x357415682411d2d 0x3aae25f84ac9d53 0x3ab662482ad1cf5))) (q (q (w 0x2f9a745cc1f1d15 0x24d2757c6c10aee 0x3ac6486896916ca 0x394a759c3571255) (w 0x3ad61de854b079e 0x3abc2a583cf1c55 0xef424283e11d6a 0x343c75a43e18666)) (q (w 0xef42af833307c2 0x2409f85488667 0xc420383bd89c6 0x13742a48141044e) (w 0x101e126837487c3 0x8c2242c6e50ebd 0x312453c833f04de 0x22715c54908f6)))) (q (q (q (w 0x11740384eb588ba 0x2465c81fa88bb 0x3ade3f5851083f7 0x2f3a722c55d1c89) (w 0x18ac1794bcf9bf2 0x30f61588c3c85e7 0x2d3275cc67d0681 0x1c6be4ebb8996)) (q (w 0x162421b85869d7b 0x27a46508e449d7f 0x111c2a04ec18282 0x115c02e4ec38a96) (w 0x3b162a185410276 0x3b0c2f04ec789c6 0x3b2e1fe83cc9d93 0xab40a08e2b13d1))) (q (q (w 0x1ede3db87629c57 0x30c266ac2b519a9 0x1fb46be8d751386 0x117470449c3976e) (w 0x19f42f5833e88bb 0xfe22f5cd9d0a8a 0x11c425c4d7d8302 0x42a25cc423084a)) (q (w 0xa641924ecd82ee 0x5fc7664ecf869e 0x1bb43e084b89d9b 0x1444217850a8973) (w 0x3b4e072802c9da3 0xf2276ac34b1b71 0x2544d54ed780ea 0xa7c5ad84d702f2))))) (q (q (q (q (w 0x3b2676486a29db3 0x67a76dc80914d2 0x3b7e0c18edd82b6 0x20065478a691001) (w 0x3b862af86d71b2d 0x3b8e2ac8cf90d4d 0x712772c0cd0a1d 0xa0468e4ee78482)) (q (w 0x347622d84888503 0x17f422d855d0911 0x3bae115805c9dd3 0x3baa429c59110a5) (w 0xab419d83390276 0xc35c4eeb9892 0x3bbe24785a09ddb 0xeb26bac0071ae9))) (q (q (w 0x2ca2778c07f0102 0x118c7654ef3854e 0x72c17e4ecb8b22 0xad47604ef58b46) (w 0x3be600186b49def 0x3932774c4c31dd1 0x26e229dc6790a76 0xef2726c6130396)) (q (w 0x16442318d1705e6 0x3b04419800685e7 0x5942c44833856a 0x4ec72285eb1a2f) (w 0x1644231884e9d83 0x3bf60ce85269df7 0x3ba277fc07108cd 0x23fa2fec5fd0666)))) (q (q (q (w 0xfc42124f018626 0x1f6041807d119e 0x10964a382991241 0x37ea12fc25f0bc5) (w 0x2ffc3ce4f0396b2 0x2c825ffca8f1526 0x2cd42a24f05815e 0xa6437c4b358a82)) (q (w 0x3c26137833a9e0f 0x290e2cc8a4316e5 0x345e3328d171389 0x3c2e4ce8ae71335) (w 0x3c2a786ca7f1335 0x13e44134f0f8a96 0x187c2274f1193d2 0x69411185e30bce))) (q (q (w 0xf5c274879d0f36 0x266c3428deb1062 0x3c4e4ce85571322 0x174478acb0112c9) (w 0x27ac0e94f179336 0x24643428f13106e 0x1ecc78b89911336 0x14a42ab8b090eba)) (q (w 0x2674190888311ce 0xd6440589891e16 0x211c4ce86a502ae 0x3c3c7888f0b1e1a) (w 0x3c2c3f289549e17 0x3c2e7868847133a 0x198e3c686631819 0x3c3678586d714ed))))))) (q (q (q (q (q (q (w 0x3c2a787cc0f1e15 0x13ac2674ee19dc2 0x22dc44188e70f3a 0x17444b289550532) (w 0x330449786851062 0x31ac48c8831151e 0x24bc14c8a250d0a 0x25541a1899b1dc2)) (q (w 0x2732267cf0d1e1e 0x2c24275cbfd1baa 0x37562608582944b 0x27a44134ee18aba) (w 0x3b160e18e451d8a 0x3c2e4788a6d1201 0x37a25dfcbbf1c81 0x150c770813b1892))) (q (q (w 0xab426e85131d8a 0x139456f4e4193d2 0x1f8c2ad4adf89c6 0xaf42cc455b8092) (w 0x25543ca8e408fc7 0x29a42eb86db0fca 0x1e5626785d5133a 0x1a9435182bb19b9)) (q (w 0x1e5466ec92f14d2 0x2a3c4ce85970b2a 0x1d040e047959062 0x1e741ac8705034a) (w 0x390653486a509ce 0x1bf42b880391d99 0x1bf658489d10e2e 0x7cc60f8b2b1c81)))) (q (q (q (w 0x165c44188e70bae 0x26742678831151e 0x165c66e82b90f2a 0x26744188a8f0b2a) (w 0x1c4a3cac99b0d06 0x130468e4cdd9aae 0xb6c06187da9a3b 0x13e402c8eed06de)) (q (w 0x30c15787da8187 0x30e02c8eed09f2 0x1f6e6f481411935 0x1c235cc6010d71) (w 0x36343594d578282 0x8ac66a45638ac6 0x165c37785949bd3 0x159443c86b49d8b))) (q (q (w 0x34746f34ecd8c02 0x10f26f3c55f0666 0x5cc0cc4ee18982 0x226405b8ec49e1b) (w 0x379c4aa8345069a 0x2a4c54788b711ce 0x3bb449786871062 0x22662af83331a3a)) (q (w 0x157c3cd81ad0185 0x17544cd88990c02 0xf6a061c795099e 0x20c45478ec5053a) (w 0x51c061892f0d0e 0x1e542ea88990c02 0x133c4cd88b711ce 0x178453f880a8187))))) (q (q (q (q (w 0x130424483db888e 0x264430a855f1dda 0x77c58d83f69133 0x1eec3a3879f0e1a) (w 0x2dd413f848f006e 0x1c444f589bf0ca2 0x20bc0db83df07ae 0x2bfc4dc8bdb106e)) (q (w 0x123e49786870f36 0x239c20c83331132 0x1e7e4c88615116e 0xab43cd81ad0fb5) (w 0x113a3edc39706ce 0x6941538a2d0f6a 0x1e744f58ac1115a 0x20dc417879b1012))) (q (q (w 0x1a0c1ef83d71062 0x220c4b98c1f1bd6 0x113e4c4899b116e 0x255422783db1ce9) (w 0x157c4cd85290fb6 0x265c4c489910c2a 0x264430a879f091e 0x10642eb81f30186)) (q (w 0x22dc47387950baa 0x262426789971336 0xf6e05b86ee8187 0x18742d182590ca1) (w 0x6ba12cc9eb0e22 0x1522227c0c30c4e 0x138c429448f982a 0x1e5636880c2899f)))) (q (q (q (w 0x19e40a08b9319a9 0x1f6e31386bc8f3f 0x3ada3a6c55f0e99 0x6340c585491da2) (w 0x22661c88c4a90a7 0x22b635e865f0c6a 0x1afe31a838f0d7d 0x350431a851303f5)) (q (w 0x1b0435e88531c96 0x58c6af4a7f89ba 0x18d41bb818b1862 0x4a46a086bd0cbe) (w 0x29c6a541638f0e 0x1be46a0865f1a5e 0x150c26484e309ca 0x1a8c2a5882f02c6))) (q (q (w 0x50a0b1c83114d2 0x37c42c480071dfa 0x197c33086350316 0x1a8c2a58d410d7a) (w 0x29fc341883114d2 0x382a58dc0c30f2a 0x37c42c48527022e 0x350423386611bfa)) (q (w 0x151433e84e30d7a 0x152c0b18b1b0a86 0x29a42ed844f0d46 0x1e5453f86831062) (w 0x2cc455d41178186 0x261c4b1897102c7 0x1a0c41b89eb022e 0x45e061879514fe)))))) (q (q (q (q (q (w 0x331402c815b0791 0x3afc6f885211a82 0x35044564527898a 0x149c2a58ae71382) (w 0x113c06181170ba2 0x196446c41178f2a 0xf2c52d48ad8d7a 0x2aec41149c18016)) (q (w 0x1c004883514b7 0x2c6e30986350fda 0x247c5c9c4cb1e0d 0x157c4564c1592ae) (w 0x45e0618795022e 0x1a8c4b183dd1c51 0x169c17186f899ab 0x178c24c85e69a3b))) (q (q (w 0xce4584821b0f66 0x11d41a181570476 0x16543528597002e 0x2c6c35e44998d46) (w 0x27ac32f838d1a82 0x29fc08b8683106e 0x270a58dc0c30f2a 0xe241c68d41000e)) (q (w 0x30c32f83770716 0x45c3ca8b1b0ba2 0x2c6e1c4865e9387 0x35ee1c48da31af5) (w 0x198a4e9c0df13a5 0x3902331cde3116a 0x232a6d1c47509d2 0x368a03ec8d500fa)))) (q (q (q (w 0x2a3c2cb8595154e 0x1ebc547807d1c02 0x20c45348cd5106e 0x29fc0f985d10d06) (w 0x1e544e186630572 0x1c122e8c0c3022e 0x13f41bb8b6319f6 0x2d941eb86130d86)) (q (w 0x245c59589411c52 0x22cc471898712e2 0x26fc37b86a310fe 0x2a3c5238a6913d6) (w 0x20c441b882f1076 0x152c72282330d06 0x113c2e885db0a4e 0x1e544e1866314fe))) (q (q (w 0x45e06181171636 0x2892227c2b11af5 0xe3c75e44fd854a 0xe3c6a08ebc8a4f) (w 0x39e449f45d18722 0x1c6442386a48bb7 0x174449f829f0cc7 0x25bc265865f0696)) (q (w 0x254406186d114fe 0x1f6a46ac1171332 0x28b465649c38d92 0x237c457887b18ca) (w 0x1e743fe87d10ef6 0x25bc2658951053e 0x152c45a8de3130a 0x24fc1bb8a7f115a))))) (q (q (q (q (w 0x235406186c90ba2 0x1746061865f022e 0xe3475e87951a81 0x45c06185d10716) (w 0x17465d18846822f 0x2a3c53488090931 0x30c08b865e8933 0x243098a5a822f)) (q (w 0x1af441a80070fda 0x11ec2a447959a82 0x2356229805c915b 0x1e561c8838f0f29) (w 0x393a52dc1870725 0x1b20c1c18302b6 0x2e8e1c68b1b9dee 0x319673c89ed1665))) (q (q (w 0x24b22edc5db1309 0x3c2c3518971160a 0x1a0c4188a4714d2 0xb6c218811f195b) (w 0x12b42bb857d1da2 0x152c2bd8d251572 0x90c4d9854900ae 0x19e433d8863045e)) (q (w 0x1d42ea85f10bea 0x1184061863d00ee 0xb6c656422f822e 0x2ae4128824f023e) (w 0x39142b0857d1a4a 0x19e44d985490a96 0x1d41c98e3108c2 0x121c59a45f580ee)))) (q (q (q (w 0xfec2fa486380b2 0x2fa421784310802 0x223c36285d50976 0x45c03a822f10c6) (w 0x8be06184610c7a 0x25c44a084cb0dc5 0x10045f143fb92a6 0x1f944a745f589ba)) (q (w 0x1fd42f086150dc7 0x2ae653488090d4a 0x2ae4352834b1295 0x111c341883114d2) (w 0x2dd422389e697c7 0x20dc40489eb0bc2 0x263c34186151062 0x16124f3c995130e))) (q (q (w 0x151459a842f02b6 0x32b625d8075095a 0x8bc4f387cb17c6 0x279e08b85d50976) (w 0x279c25487cb1c11 0x33563a787b897c7 0xb7c67081a703be 0x178c12c8b2b0bc2)) (q (w 0x263c1fd8595139e 0x27ac5f18995130e 0x20dc4178a8f1012 0x279c30986831062) (w 0x14a4245822f0bea 0x45c2eb81f30baa 0x279e0c586c4845f 0x37cc5f1cd4f1279))))))))) (q (q (q (q (q (q (q (q (w 0x165c6d185949af7 0x1a8c4d88a8f118e 0x2a3c55387e514d2 0x4926f3c83114d2) (w 0xdca6f5c187031a 0x379a121c8850486 0xaac103437383e6 0x1a0a442ce7301d2)) (q (w 0xdce08b85d706e6 0x312c1c78a391281 0x184c362837710a6 0x142c1f480cd0b42) (w 0x261c26e851317ce 0x20bc4df883713d6 0x30dc1c78c4a9bcf 0xa7c42c8b8a9be3))) (q (q (w 0x1b141bb8df11282 0x216647188b310fe 0x240417e830717e9 0x356a5facdcf1cb6) (w 0x2fd46254d5b853e 0x24b25fac63f099e 0x2fd43228d85193a 0xfcc0e58d5b1282)) (q (w 0x1aec2d085a307d2 0x22cc43f88590c26 0x132c4c3895311c6 0x379c4b884cb145a) (w 0x27ac4df8ac110de 0x20c441b882f151e 0x45c11785d70baa 0xdcc4c380c312a6)))) (q (q (q (w 0x35cc65c422f8d06 0x13744298ed10ef2 0xfcc4f8485984ee 0x3616230888e97eb) (w 0x226636082771131 0xb7c0ef8cd519c1 0xfec12c88bd0bc2 0x12a44c785951ae2)) (q (w 0x2654294848b0c7a 0x184c2d083e90b46 0x21643604cd593d6 0x56e0ad8b349bcf) (w 0xfea6f8c3fb105d 0x20245958cd51132 0x20c441b882f151e 0x261c35e8de70d06))) (q (q (w 0x17540f9822f06e6 0x8be08b80c30bae 0x2f9a1b9c461109d 0x111c454484f8802) (w 0x152423d854297cf 0x35ca052c0a51412 0x4e42a0447b8956 0x15dc55a41399c8a)) (q (w 0x335672a85489413 0x11841b98e451959 0x145c07b4cad8c7a 0x1d4039864481ef) (w 0x12a41e680709ae7 0xc2407c4de78956 0x1abc0e18e689c13 0xf5c27e46af916a))))) (q (q (q (q (w 0x382e1bc8bb689fb 0x81a714c4750b29 0x81e33d85ed1c66 0x38c6765802d1da1) (w 0xea412b81710ec1 0x3c465c4761874e 0x3352718ced11c62 0x2b7a66ace470bda)) (q (w 0x221626e8307110a 0x15142f4c5e90fc1 0x12cc31e863f0306 0x1754365855f1d7e) (w 0x38ce11781170186 0x39066188b0d1abd 0x936126815f00b9 0x1b12723c8530d89))) (q (q (w 0x1d470e4e4f871e 0x2cb61bc8b2c9c3b 0x12a475bcc530d81 0x12a42a24eed8a82) (w 0x157c3658eec9dfb 0x3bf46294eed8966 0x139453b86c110ce 0x157c2598d731dda)) (q (w 0x39e44894eed8d96 0x3bf64c18e79927a 0x2422785c4a908cd 0x3c464a78f0f9682) (w 0x30c1178e331dd9 0x1d7c634422f822e 0xddc0468ecf0dca 0x21ec2c886c51052)))) (q (q (q (w 0x2ef2719c5df115e 0x24fa767c27f0c3a 0xddc06682f915ae 0x30c3628ed10cfe) (w 0x2b5e608896e85f3 0x3af412a8e3305f1 0xf5c56b85f51c8e 0x30c4958299036e)) (q (w 0x165c42087850baa 0x152c35188470fe6 0x24fa12ac999022e 0x38c46e980cd1472) (w 0x20a406185f51da2 0x2b5c1528d4485f3 0x391411983d705f2 0x1b144148377011a))) (q (q (w 0x22bc43d80c30b22 0x25442eb81f30baa 0x1fcc2cb877d079e 0x26424242f98572) (w 0x1c640d18c69076a 0xa7c1bc8327064a 0x266457887b127e 0xd2c76782f9170a)) (q (w 0x1fcc2cb89510bbe 0x9544cc89851326 0x38b442388410f0a 0x26644a8854b0d46) (w 0x1b1212ac22f022e 0x1d9217ccc370a4e 0xa7c1a587e506f2 0x4a417c893f076b)))))) (q (q (q (q (q (w 0x30c12a89b30a86 0x956117899912a2 0xbe4293ce5f0e31 0x1f9465688470beb) (w 0x19e426489511332 0x45c2ea80c304aa 0x12cc0614255845e 0x1e24193425584aa)) (q (w 0x37405b8ca48ecb 0x4ac14e8ddc9473 0x1bb400081c106fa 0x33843dc87450092) (w 0x22a423883b3091a 0x203411085970c9e 0x3b3c14187f30e22 0x211c4248e8d16fe))) (q (q (w 0x26643f2834b177a 0x185446f88af10f6 0x12cc3a2c98d130a 0x264c2eb81f304aa) (w 0x45c11789510a52 0x2f41ed42558186 0x2b5c7658e5a87b7 0x304649582990cfe)) (q (w 0x304418382ab1de9 0x254409c8057040e 0x1fcc43787ff0c26 0x18f475e8391130a) (w 0x24aa09cc0c30c7e 0x13744428ad70532 0x165404c83910272 0x3b3c3f987850b2e)))) (q (q (q (w 0x1f941a588471082 0x175c4a889931332 0x177c4c281170baa 0x30c31f863d1d7a) (w 0x33b204cc22f04aa 0x45c2ea80c310b2 0x291c582413984aa 0x168408f87fd11fe)) (q (w 0x10bc2188d250306 0x118c267854907d2 0x19fc1598e5b0192 0x3af43098391040e) (w 0x152c495863f0c7a 0x39542a141838aca 0x18f475e820789f2 0x28b46a3442f8c7e))) (q (q (w 0x1fbc1ef893f069a 0x1c743bb87830ffa 0x1be4645881b0306 0xccc38d86770f3a) (w 0x8cc30184cb15ae 0x4e44b7842f116a 0x22bc43d892b0532 0x17544a8899311be)) (q (w 0x261408b85d703e6 0x18fc31e8ebd02de 0x26411782550186 0x4a43c4832a8273) (w 0xde42a48ad70436 0x118c76589cb053e 0x1abc66a8333127e 0x4e466e82070d5a))))) (q (q (q (q (w 0x45c2ea85d712a2 0x30c31f863d1d7a 0x26604c822f04aa 0x26427184e51051) (w 0x3bb43a24099845e 0x264c06185290132 0x175c0f9822f12a2 0x35bc2a44099822e)) (q (w 0x39d450480c38a82 0x4e623d8c52822f 0x24e41ee829f1cad 0x1b020c1c96912b6) (w 0x269a09cc6bd0272 0xfd40ee89f1016a 0xf5c2d085a316ba 0x19dc64589eb07be))) (q (q (w 0x2d614f84cb0e2a 0x21d2117cd331045 0x19dc4f587831576 0x2af212ac4cb0e2a) (w 0x184c4ab8eb107ba 0x60e0c1894a885f 0x10c614f8d331265 0x24244a28e211261)) (q (w 0x60c12a86750862 0x61c2c58523085e 0x1b342e785cd0726 0x95633086350c26) (w 0x1fb441a8007045d 0x173412a83911bb2 0x184c6a08a7f0d82 0x26436686bd0c6a)))) (q (q (q (w 0x15742298b34845f 0x30a12ac07500b2 0x137455a85090fd6 0x3a3a2b2c515085f) (w 0x2d822eac96507ba 0x17342ea46ad868a 0x3972117c099045e 0x39f433f8b390b22)) (q (w 0x2aa2357c30b0556 0xb5c16a80af035a 0x148c56f474587ba 0x216654a830b0d5e) (w 0x316a196c29f0659 0x148c5e6486f948e 0x248414c8b60910b 0x1dbc55249cb921a))) (q (q (w 0xa7c4b488f901ae 0x2bc70d476f9296 0x2c0a504c1ad13e3 0x35ec6534a7f9bfe) (w 0x384a554c913127a 0x3a043578abd89ca 0x2aa259ac099045e 0x1fec5b24aa99732)) (q (w 0x24244988b399682 0x152c2578aa9129e 0xe4c0c38ebf0b16 0x2a5435e86130c7e) (w 0x147c59a8d0f0d9e 0x2aa611780990bb2 0x259259ac3dd1c05 0x174c5ccc95514fe))))))) (q (q (q (q (q (q (w 0x288a5e6c0991552 0x30461c88b911972 0x24f42d28d7b0fa1 0x25b46f98ded11fa) (w 0xa0c5de4c5b929e 0x24cc05a834b18d3 0x21a444d88cb12ae 0x34cc4a24ca594fe)) (q (w 0x316c6528ca7928e 0x18f4608839302de 0x284c35e86130c7e 0xc545e68d0f0d9e) (w 0x2641178aa90ba6 0x2f361178df71553 0x32b64b283dd1c19 0x8bc04c8bcd0ba6))) (q (q (w 0x147c6ca4bcd9552 0x150266ac5d91b32 0xaac56f867f1c5e 0x335418a8a131c3a) (w 0x314c3bc84a50952 0x343c36786bd1ae6 0x147c54a4cd58132 0xccc66a8bcc9a4b)) (q (w 0x2aa61178aa90c12 0x25045e6cea116c9 0x174c28f8917152a 0x1af43098d3312c6) (w 0x254c4b8899d0d9e 0xb6a554c0991552 0xa4c6a2c2470492 0x17b42f7839504f2)))) (q (q (q (w 0x30c71881ef1cba 0x3b4421486af0cfe 0x14241fe8401177e 0x176426e80990a32) (w 0xa4e554822f1bee 0x2aa21cac3dd12c9 0x26414985d30aca 0x1a4472e888a8527)) (q (w 0x14245df83fd1a46 0x8bc2ec85191da2 0x7ea214c4dd0132 0x1af44298c7f04ee) (w 0x10bc34786c10272 0x8bc21485d30bdb 0xa4c214c4dd0132 0x11dc14742939552))) (q (q (w 0x1a3c09c45ef8942 0x3042429c099085e 0x1b0435e8c7d0c7a 0x35be30a89909553) (w 0x240a6cac299125d 0x25c26e9c9730416 0x1a6a6eec9631a66 0x15f629181210afa)) (q (w 0x17526f6ce8312a9 0x37b22eac0990ba6 0x25922eac5d50526 0x265c6b78df79762) (w 0x1fcc5818c149bff 0x30563f288471082 0x2ebe4908299175d 0x31f463f839103f5))))) (q (q (q (q (w 0x214c217868f0d82 0x3a9a0fdc4dd0132 0x1464079850907fa 0x26426e81fb1da2) (w 0x184c60a8ca683f7 0x24a2347c6131bba 0x253c6f98913092a 0xa640fa890490a7)) (q (w 0x1ffc38c85970b46 0x1f945de88470fe6 0x2ebe5d784cb0696 0x2ebc4848a4b1239) (w 0x24b2429c61310a6 0x214c4a989171566 0xddc35e868f0ba6 0x8bc0fd8d0f0d9e))) (q (q (w 0x7ee2ea80990526 0xf7469886131795 0x30544a389451497 0x2ef62ea80990526) (w 0x2ef44b18a4b12e1 0x214a525c5d50132 0x1b04429c6bd06ee 0x2ef604c85d30d9e)) (q (w 0x24b40ea8a651729 0x2ef44a989171282 0x8bc04c8a4b0ba6 0xa4c0fd8d2f0baa) (w 0x13742f6809883f7 0x17b63678d228527 0xa4c76885190a12 0x2642ea81fb09ba)))) (q (q (q (w 0xde476c41fb845e 0x1af431e88988527 0x3ac44f68a8c8bab 0x292e0fd898893db) (w 0x1b3c35e86131da9 0x292c04c894b1222 0x7ec4c3822f1306 0x35c5c787e4951b)) (q (w 0x25a45548939053e 0xccc66a4aa986ee 0x284c47c8aa90c12 0x2a3418a8d0f0d9e) (w 0x261c4a5822f0852 0x8be04c8a4b03f6 0x2c9a050c0a1018d 0x174c4ad842987ba))) (q (q (w 0x24941a78099151a 0x7ec4a58987045e 0x8be30286b483f7 0x1b4c6f188b51b2d) (w 0x2d0464a85968c0b 0x2a3636a8d249497 0x93c16e80a105a9 0x120c73588628143)) (q (w 0x29dc358800308fa 0x26416ec6d50abe 0x307c5074aa983f6 0x283e49789651232) (w 0x16242308ebf051d 0x18340af81650a8a 0x345c12889f906e2 0x1b542af8a770d62)))))) (q (q (q (q (q (w 0x26604c81fb1552 0xf242a284a10b11 0x235a0fdc15f02ca 0x3c2c2a44aa98616) (w 0x2a6054800b09ca 0x260c4948a651cf1 0x247a532c913129e 0x1a725c7c92119d6)) (q (w 0x305628e8bbd8632 0x57604f815d018d 0xb5c16c8dfd0499 0x1df426b424d82ba) (w 0x1db460f86f8994f 0xd2c48180bb0586 0x345604c8d1499ab 0x23d266ac29919a9))) (q (q (w 0xcb268bc8f319a2 0x25cc481894307e2 0x345a196cc1f12ca 0x1a5a68bc8ef053e) (w 0x33444994d258132 0x132c3ce877b13c2 0x280c1bb86130862 0x148c68b832d1a1e)) (q (w 0xa4c2d144318a3e 0x285c4df87851242 0x1fbc18a83b907de 0x16544f68bb11916) (w 0x233c4368a030c26 0x24d41bc829f07ba 0x10c456e832d0527 0xee668a851f0a46)))) (q (q (q (w 0x19cc33885ff0c95 0x67c03a8073041a 0x162c2c181671c8a 0xcb4106c6d9098a) (w 0x131a1f7c09913ea 0x46c65e84430776 0x1b642628ad30b06 0xeec66888748777)) (q (w 0xc64697879d0ef6 0x26426583ef062e 0x61c31a883487df 0x162c6878a031a82) (w 0x10c636c84c5041a 0x10c44ab829312e5 0x272c4ab42938132 0xa4c18b83190776))) (q (q (w 0x2641dc83ef0696 0x1dbc48842939a2a 0xf746588925062a 0x147c291895b11f2) (w 0xeec0c143b992d2 0xee465489e111f2 0xd2c1bc829f0996 0x264149893912d2)) (q (w 0x24720c1cd150db2 0x1f4418a8a4714e2 0xfc41d085a51212 0x18d46af429387ba) (w 0x343c5018d41030e 0x147c262820d0b16 0x2644788293128a 0x8364a3894b0db2))))) (q (q (q (q (w 0x34bc4848e991289 0xc5c18c83bb123a 0x10d4498820d0a46 0x60e68a80990306) (w 0x1ff4106c0a70f39 0x1e546ec8d4b000e 0x343c6a0838f0722 0x335449742938db2)) (q (w 0xc2c18884cb0526 0xa4e68a81830a3e 0xc3c14989cb15b9 0x34540c1830b0696) (w 0xa4e36c80990d2e 0x23c400888511289 0xa4c21a891d1212 0x60c185830f0622))) (q (q (w 0x60e68a86d90132 0x160c0b38185033d 0x159426283bb0b16 0x60c26e85150a16) (w 0x60e68a86d90132 0x23c40c2c0111289 0x211c3f242939212 0x132c69783b98e32)) (q (w 0xeec5228e808777 0x60c04c8d250d9e 0x1b3c34b43bb8a3e 0x2641dd897307df) (w 0x214c68743bb8a3e 0x1a7c54a830f1bda 0x37b2218c1830132 0x131e34e830f0616)))) (q (q (q (w 0x2641dd84310d9e 0xa7c36e43bb8a3e 0x2a541878e7e8863 0x1b3c4c445658d3e) (w 0x1df421889390aca 0xd2c35288470ee2 0x2641dd896911f2 0x184c5d745658a3e)) (q (w 0xc5c5328ded0d7a 0x244231ac69f0632 0x147c49c88d1177a 0x7e43f2884b0dee) (w 0x147c2b283bb1306 0xe4a1ddc1830132 0x184c13b8ca502de 0x316c1968d0f0d7a))) (q (q (w 0xcb42918634865b 0x60e1dd81830132 0x60c196c6cf1731 0xc2c34c41838776) (w 0x159434786bc8acb 0x60c1968b990132 0x32ac3f241838776 0x60c53f895a865b)) (q (w 0xfbc4aa41838776 0x34cc4a283bb8a3e 0x251c36786bd0c26 0x2640c1894b12aa) (w 0xa7c1a78cb08307 0x60c28a8d24869f 0xa7c65388468c6b 0x1b3c26389430fca)))))))) (q (q (q (q (q (q (q (w 0x142c06680990c6a 0x131e0c184dd0a2a 0x34e231ac5ed12a9 0x137428a850b0bda) (w 0x142c26386348bdb 0x60c26e8d390a2a 0x131e69989628307 0x1af430986970a3e)) (q (w 0x60c4c380990d9e 0x18d60c18971133a 0x60c31a85ed1339 0x18d670e86c48307) (w 0xfe2347c3190d31 0x3b742a243d187a2 0x148c0fc43f98b12 0x1b7601b865483f3))) (q (q (w 0x2bba3b7c0bb13b9 0x1e561a28f070eda 0x214e1618f070ed9 0x57c2c484bf0791) (w 0x1ac44fc89c502ca 0x1814369855f14ee 0x60c369874d0306 0x1d366e9892e8c0b)) (q (w 0x9444fc81fb06e1 0x157c16e8a770d62 0x1a7243ac18303f7 0x32a421849cb8a3a) (w 0x399c49c49dd853e 0x60c36a887493db 0x147c230828e90eb 0x59434b85450b12)))) (q (q (q (w 0x1ac44fc860102be 0x1b542af82dd14ee 0x2640c1860510ea 0xa3e1c88d5e8307) (w 0x1884302c1dd0b45 0x21d630d89a68c43 0x27d630e84ed0b45 0x273430e81d90b45)) (q (w 0x7664e88b09134e 0x207a025c2510095 0xcc45c6481f855a 0x27e62368ce08663) (w 0x2efa522cd6109f1 0x13440274a7f8cfa 0x134614b84d6809f 0x36d244ec2991139))) (q (q (w 0x16c7544ad389c6 0x2e6613b8c10971b 0x36025d7c2ad1935 0x1cc70a4bb180b6) (w 0x304633d8e88977f 0x20fa50cc0151431 0x15c760483f954e 0x20ce0a0883298b7)) (q (w 0x323a215c5130855 0x2a9c5be4c8f8106 0xade55382b696fb 0x365a64dcaa71a8d) (w 0x329636b8de313b2 0x3742653c2b31aa9 0xa740274cab8566 0x32f62668d9e809f))))) (q (q (q (q (w 0x2b7a608c2b51821 0xa5c3b74adf89ba 0x335605e84f28edf 0x25bc26582990cc5) (w 0x198e0c18951068a 0x2662670c37d16b5 0x23fa331c1830cc6 0x131457785830a42)) (q (w 0x334437c89610eda 0xd1414c84cb0dae 0x3bb44cd4d158abe 0x13941034d178bbe) (w 0x18f475e84f91052 0x26344cd84b30c7e 0x25444b78d151a2e 0x81e331855f0306))) (q (q (w 0x1a3a331c5cf0cd5 0x345e3698d158b9e 0x34964088c7d11f5 0x34c600380091045) (w 0x2d1e4818b471285 0x240a331c28b0cc5 0x21344864d4795de 0x352e057888a909b)) (q (w 0x378c45a822f11b1 0x2b5433f422f8d92 0x2366231806c916b 0x7da160c3db0581) (w 0x323418241f78b22 0x17e256ac2b105fe 0x8b4037859108c6 0x118c1de4c8d8c7e)))) (q (q (q (w 0x2ef62e98bbc9aab 0x35545d14d618a4a 0x5040d94ba380e6 0x1ac20d9cc8d056a) (w 0x121411145638ac6 0x323614b8718890b 0x16826c0c37f1651 0xa1448c4d9f87e6)) (q (w 0x374665082309b6b 0x123e2fc8e07091d 0x32e45db8c3d1755 0x312a5d5ca010012) (w 0x1fec5a04c3d9a82 0x250c48c8d6f1c1e 0x31223fdc9971322 0x38c0564dd388b6))) (q (q (w 0x374c2a440e38182 0x374e0a086790f3e 0x2622168c2d1067d 0x3a744ca47fb8ff6) (w 0x378e15186e49bbb 0x1b346a08a511069 0x3b9c19c4ded9d22 0xb401783009bfb)) (q (w 0x383676685628603 0x1502707c25106e9 0x384e26e85090fd6 0x38561c283871b91) (w 0x311a70dca990a91 0x2aa21e0c4410782 0x2934525892f035a 0x26244cb89191ade)))))) (q (q (q (q (q (w 0x265452689169497 0x34b42a14a4d925a 0xc3c66f4aa98a92 0x288c3e68a6e9a5b) (w 0x38862e98c1494df 0x253a4e5c3171395 0x1fac70d4e2d9dfa 0x38be26e85090a16)) (q (w 0x1522718caed11e5 0x37ba713c4dd1c4e 0x1432719c96307ba 0xa5c5b04e4781ce) (w 0x3b9c0ae82d096c3 0x30bc18588d71cfa 0xf1c71342d1855a 0x9ac0444e278796))) (q (q (w 0xcfa72ac6730cd2 0x78c10b4e579e12 0xe6473941e38516 0x337e28c8cde9ccf) (w 0xb6018802d0a21 0x222c33f8b591041 0x3a1c291819e9043 0x120c4ff85890b06)) (q (w 0x29dc2b1836b1b1a 0x158e36a836b8abe 0x3bdc7228ec700d9 0x4fc15883871942) (w 0x1cc03a8d5496b3 0x2aaa58dcb1b1aab 0x1fcc6658aab852e 0x3852735c6a7108e)))) (q (q (q (w 0x50477b854908c2 0x39ce15881f7104e 0x26244b98d3312c9 0x7dc70b8e729cf3) (w 0x105270bccad0562 0xf9c44784cf1bce 0x164423184f90aba 0x2c646654de7904e)) (q (w 0x1a9c42387f30efa 0x39ac05780ad019a 0x152c3cf8dd30686 0x3bdc4f4867f06ee) (w 0x26746f382b50282 0x385c6568943157a 0x39146ce479f8ac6 0x379e14b8aee995b))) (q (q (w 0x107e4c8841f125d 0x240a70bc76d16e5 0x1b547064e6b8ede 0x2ecc2ec86969c1b) (w 0x1e7c0c14bb38a46 0x20445418d748f3f 0x20d469887ed176e 0x89c763806e9507)) (q (w 0x5945ea4e7d93d2 0x162476f819f0a86 0x3b5c23e866897ab 0x1a5c2bc857f1d3e) (w 0x2c6c07d864b031e 0x173c3478c5f1dee 0x15fe09f80750db2 0x25cc4a18e6b125d))))) (q (q (q (q (w 0x15d44f94e6b8686 0x3a066aa86d90ce6 0x3a041468e4513e5 0x1e7c36c85cf0d2e) (w 0x3a063cf857f1aaa 0x17fc7228e6b0bd5 0x173c3478c5f1d02 0x15fc1bb813f0db2)) (q (w 0x173c50f4e6b8f3e 0x130c2ba8ed6943f 0x19c41258e449d03 0x287c74085890cd2) (w 0x15fc0c38e6b0c96 0x173c36c8075027e 0x7c4109457f8f3e 0x39141468bed049e))) (q (q (w 0xe6c6e484bf17aa 0x1a3c01f8c5f0afe 0x2ac43cf86d90b9e 0x101a0f8c79f0db2) (w 0xd0419c82130276 0x1cc03b82711722 0x15d44fe833c880f 0x198c3398271080e)) (q (w 0x101e14585cf0db2 0x15fe73e8eb90a85 0x15fc722804b13f5 0x184c73c4407880e) (w 0x27ee36c86630aff 0x25cc4b283dd0841 0x39f419c82951312 0x108633884af0aea)))) (q (q (q (w 0x64109824f1c89 0x27ec70784211722 0x1a5c203813b1dbe 0x173c347803f181e) (w 0xa2c03980770db2 0x290a203c79f03e2 0x25944a1892f07ba 0x183c09d85eb0686)) (q (w 0x6b41278e4500ba 0x37943318bd30426 0x317c607840700aa 0x1b642e7868f007e) (w 0x1e7c0f8828b00e6 0x10867228ec6880f 0x70c77b866380de 0xc5410b82191bca))) (q (q (w 0x7c4039828b080e 0x173c347803f18be 0x7220f8c79f0db2 0x2c6c3254407849e) (w 0x92419c49fb80ea 0x1a5a50fc089047e 0x290e3cf86d90a46 0x20d4698801b1861)) (q (w 0x261a735c8111aea 0x39e64b884c7898e 0x24b448b801b1201 0x370200dc97112c6) (w 0x2d6473584bf0afe 0x1e7c0f88a430db2 0x15fc18d86988aff 0x7c43cf86d91486))))))) (q (q (q (q (q (q (w 0x32fc1278e7a8aff 0x19ac6248eeb0c1e 0x2e32521c2ad17a6 0x2f5465f8e45018e) (w 0x2a0c25f8bed0c52 0x3bdc50f8a4313f6 0x159415681f1181e 0x1e7c36c857f1592)) (q (w 0x39142f5860e818f 0x312419f8d3b048a 0x17ae1568dc10986 0x3ba47228c491bd1) (w 0x35541f189f300da 0x1d409f85eb0c96 0x15fc2b280c70736 0x7c43cf8c0f0db2))) (q (q (w 0x2d6407c89da818f 0x3bdc36c82b1110a 0x15fe62d89d687c7 0x17ae5ea85230b05) (w 0x24bc48c835716c1 0x183e71989651286 0x1e7c60781f107c6 0x2e5c1e3841287c7)) (q (w 0x228c29f853d1d56 0x383c209c19f067e 0xac42bf8cbf17be 0x303c5ac86d9110a) (w 0x8fc209453d897e 0x19bc044824900ae 0x2d6473584bf0a7a 0x8fe36c82b1110a)))) (q (q (q (w 0x27a474388d91dad 0x8fc3074413827e 0x1e7c60781f1018e 0xfe42a58a0e847f) (w 0x22145ac8e6b0952 0x31c11f86610db2 0x1b229ec79f03e2 0x148c065853b1066)) (q (w 0x162c6aa85611c8a 0x1d40c3864b1146 0x198432c853d0736 0x31c36c83e3047e) (w 0x2b7c41040cb8f3e 0xab444288590616 0x2246f4806c847f 0x3bac33782f30736))) (q (q (w 0x2262fe857f1892 0xd9472288a71d0d 0x29e465083410cde 0xbce09f82ad143e) (w 0x148c34a8a751d35 0x228c2c5855d0ac2 0x1b6403a82f3030e 0x93c75642f3855a)) (q (w 0x15742b08e4507c7 0x3bdc50f85eb0cde 0x1b6404482f30736 0x29d473d4089855a) (w 0x15847228ee70456 0xab409f8413067e 0x130c25f8dc91892 0x32c11f80c70112))))) (q (q (q (q (w 0x2263cf86d903e2 0x31240368de91c89 0x61c2fe84cf1146 0x1d44fd84150c96) (w 0xbce32c83330cc2 0x15846248dfd1d59 0xe6c77b85eb0aba 0x8fc044866105e6)) (q (w 0x1b6406380cb055a 0x383a044c1f10f3e 0xce41a0866b0276 0x3e4182826d04ce) (w 0xac444283851dee 0x31e0398c0f0db2 0x1a5a065c4cf00dd 0x31c30742f38aea))) (q (q (w 0x2240f8879f181e 0xce415881ee818f 0xa2433782790096 0x1b642f58e45044e) (w 0x1fcc58141ef80e6 0x1a9c209c84704f3 0xd0c2a5853b92ca 0x164c1e583390a82)) (q (w 0x2b4c1828b9704da 0xac4442801b01f2 0x22403981f10db2 0x183c3cf8c0f1dee) (w 0x3bdc0f784330196 0x10540f8879f181e 0x6e063808900ee 0x303c00d83850c1d)))) (q (q (q (w 0x6e04481f10f3e 0x2214182801f0681 0x9dc13a860f0562 0x303c36c801b04e2) (w 0x6e04481f10f3e 0x4ec0a08ee71cf5 0x7e1568a790672 0x3b7a044c42912c9)) (q (w 0xc5c3a240c78a46 0xd0c60f89651d16 0x8fc156899d0112 0x303c00d81f10db2) (w 0x249200dc1830f3e 0x7b417e40899362 0x147c69682b10622 0x3bdc07c8ad48197))) (q (q (w 0x3a12065c0cb16b2 0x394413833903ee 0x1b5417e82ff04da 0x7be15888850622) (w 0x157c35a8dd51b19 0x1ba0f8c51f0daa 0x8b40fb83410282 0x32c0f78a4b0562)) (q (w 0x32e00d851f1a5a 0x35840f7cc9f1339 0x8fe065801b0ac6 0xc646398581024d) (w 0x147c2e9803b0d1e 0x330468c86fc824f 0x1dd44f187111516 0x2cec1ef85590ee6)))))) (q (w 0xa5c658820b1bce 0x2674497890306ae 0x25cc44188e7132e 0x250c20c852903e6) (w 0x32c00d823f03e2 0x6c06581f103de 0x197 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139101912670389),(2,1062978720179380399),(3,113261375897747),(4,113262785314974),(6,131954415648880),(7,7932955736791659724959),(8,369335305175900185),(12,1085498917742411936),(13,9372067512210203263176),(14,140754200355017),(15,75263712800702246753312936),(16,13020315655),(21,13020315785),(22,118211594436754),(23,13020487826),(24,13356253330),(27,1513254010252525640),(28,145140367032329),(30,11275534473),(31,13423018121),(32,13423149193),(36,15089778950057228369924),(37,15906611389),(38,8670825501388973662362),(39,1950087777454571539),(40,140754200436937),(41,169328347734036),(42,1144045709810909342),(46,13691617436),(50,14942214005766452543494),(51,1148557009912471767),(52,2793540),(53,3448868),(54,13020422290),(55,13020553362),(56,13893124242),(60,369335305175900180),(61,202317723713581),(62,1477307135977652241),(66,1071984270166769859),(67,202317723713583),(68,1711494314318602342),(69,2292105426830165765949484571869188),(76,128108541468858),(77,126033542186047456325828627),(80,71635791616700342242345112),(82,8634062630277010874515),(83,1148524567405699123),(84,8818597636004506075283),(90,18278974245651169895316520243914915844),(95,10182836931263069331474),(97,986403780672569495),(99,136903761600667),(100,98966516703378),(101,5152348606011124072617137357152436),(103,66526628167748),(112,10256777031044749778962),(113,63475284052850869712134291),(123,8006855301975992623250),(124,963857191877664914),(125,963870386017198226),(126,117659959255191),(134,8389042217),(139,9482612860416698171578),(145,65288783471741156182868104),(147,5050889508412469523753940351697049),(150,9187550532427431878822),(156,633902377990606257510164390074),(167,175926021586973),(172,15975294731985484988441),(173,66499000662538279508492443),(174,10403119253),(177,13209021818475291271241),(193,136904634491066),(194,60453153538853937527201817),(204,1297054836638056472),(207,88521290514584),(215,17114734830),(217,1148547112294113455),(220,1603318854833315861),(224,10773132750418941878306),(226,11544101029),(227,12080971941),(228,12081004709),(231,1540281106178498585),(233,1612347497383321641),(236,32702359267591966461027046038783956510260336836612),(239,10846928735012546469922),(240,10847144907794660253730),(241,72846340749794557503545480),(245,100067236446375),(246,126455515512999),(247,1144052856032493736),(248,1139547609620881595),(251,129207314702514),(252,136904768413849),(253,9445872513349918089402),(255,162730741145638),(257,10920801280799883427865),(259,8486488679885015285813),(261,3394592755719044743193),(262,15385733082041171984437),(263,60755311630180695435149465),(276,8781713157803979694253),(279,1148557009375420597),(282,1342104578082299938),(286,1914088669464338473),(289,76171108344370893684162716),(294,76169189653278907144822936),(298,120410416455866),(300,233653805047855),(301,1396146124410462255),(302,1333126515751460872),(303,109418781430046657979187239),(316,3448905),(318,169328347815956),(320,1441220604396412969),(323,11216124826914795126824),(327,77076621919280773914279994),(328,72544109294885952004866184),(329,60453153926215184473866293),(340,117570176023058208151322642),(347,881436279996918314391249747974),(351,169328347856925),(352,762591920384030608805721145350),(356,72846340961487381033566376),(360,616563660879389499098597335208),(361,195717969240100),(366,1139547609620758709),(370,66526628167753),(376,1121523315305283753),(377,1153058409375572177),(380,9408956501155168837752),(384,873799495062012050),(398,11807303349947760787501),(399,188186834760201105790816354310),(406,8389165115),(408,103915862605979),(409,129758010237125),(422,169328750534685),(423,37782141902703201117184025),(424,208915598368813),(432,2515206976177037316018260806860804),(437,1153060609539662011),(441,8781708649257691111597),(458,17047289925),(459,131957302050973),(463,9408686257138100986026),(464,31133049957880832020783129),(465,28715308981086772334297094),(474,68723436609562),(475,30830375736082308503060484),(476,68724980146226),(477,1121523864054480954),(478,8080601756871784095918),(480,8560311686077391356040),(484,8634067138824441004186),(488,17115392654439977912792127198778753028),(489,77378926692718186487783449),(490,186923151368259),(493,2545889393294543290374),(496,66196621633689181108936875),(497,616565775946045398399593971858),(498,8707723493685574607012),(499,13691846853),(501,27984846867),(502,186925366075412),(503,140204444549336),(507,12027664488512367419458),(508,77379370009131380544618648),(509,15238145629650414911612),(515,15906275493),(519,963883583378350274),(520,1035941177416278210),(521,3121225),(523,1035945575865442498),(526,26296830071498064200409110),(527,628946084140046037994810695762),(528,120409611002028),(530,963872586918969395),(531,103373488145590321424834580),(532,8389206076),(533,77380661344270783220236470),(535,8486488680986473726138),(536,1396163717200535577),(537,15638077637),(538,117660227100730),(551,77380661380294631497326750),(558,120960977592466),(565,507575364895829216714790404102),(572,584364222429493580707906519195),(573,1076480721894891706),(575,900828239852978331),(576,9445813948410941210784),(578,1338782648789837784812605715562500),(583,589330491430658093764119617708),(586,45083936596009),(588,1032499423640322837179370520592),(589,66526628208708),(590,3416132),(591,1540292101295194191),(593,963885232645791938),(601,17114833134),(603,1148549312122773662),(604,54500619650197871383622213826284421126),(606,9408807852129016660127),(611,9298194951023394406487),(615,1058466322244468931),(616,1396148323769294870),(619,1396148323769270294),(620,15121652085187000624538223610226065412),(627,25502392349),(629,124835942739369821600792580),(630,175925887361063),(636,129207382008003),(638,68622936916379718424599122490691731460),(639,1139543211373101216),(659,15533275502834642206779),(669,1144024264904245308),(685,307037240588836579333829165060),(689,139104932815035),(690,1153058409375260853),(693,23019364444),(702,9187473945390344224916),(722,12617964804669589348377),(724,3416137),(730,77077544364569200979935353),(744,209464347910214),(746,9445881522198507085948),(749,93700901641122298884218921),(756,9408979019705007964363),(758,140204444442839),(759,131955422748872),(762,1042422591249947654603953291323),(768,139104127639708),(770,1612349146650828847),(772,138554573168874),(773,563012083210911804),(784,1612347497383387183),(794,1148548760756240566),(804,42207857228854686786719678552132247725),(809,12617996332616565383199),(813,9335110967618807767227),(814,8892371085556134215816),(815,140203907686590),(817,986391134476796050),(827,28991701042),(832,207266330951709),(854,328795211948245033),(855,75264303276668684913254568),(860,1139539913106489500),(863,1153061708514123951),(878,911225422852347110679854514224),(879,5503524884),(880,14499438098204019703812),(881,1711499812279394416),(882,14647012050793696116740),(883,14794586003383372529668),(884,14942159955973048942596),(885,14794631044877875544068),(886,15089787958356128956422),(887,20855925909872747059740678),(888,17114800191),(889,50583038361636),(890,1477228511432826888),(891,3547457),(892,27716632626),(895,3252489),(896,196828621234214),(897,208915598630972),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(901,124824616366432827151122451),(902,14351918195407746891782),(903,589329584920319404785757773849),(904,3481969),(905,1153060608600146101),(906,28454830130),(907,3187039),(908,28253503538),(909,28723265586),(910,3514711),(911,3252501),(914,1053968770736341170),(915,1121499673590669476),(916,2793753),(917,3186971),(918,3219739),(921,3514715),(924,1139513522209980564),(927,3219749),(928,3252517),(931,3186983),(933,3252519),(934,76774685562724002266841138),(935,3350823),(938,3449129),(939,3481897),(941,3547433),(942,3186987),(944,435579043755315770397467999636953747382290),(946,15495544278082228994074),(947,1387141674136035363),(948,3285297),(949,3383643),(951,3210012724991399206937),(952,3449141),(955,3547445),(956,131404995747998),(958,3449143),(961,3547447),(962,3383611),(963,3416379),(965,3416411),(966,1139540462862295221),(967,3187007),(968,14905252970223303507998),(969,13020315653),(970,369327608594579481),(973,991268),(974,27985068082),(976,175926021562405),(977,3252551),(978,3318087),(979,562164749208782972361513193563889130848260),(980,2810185),(982,3449161),(983,3481929),(984,3514697),(985,3187019),(986,12212041833064035303428),(987,2711851),(994,6107504690),(995,3449173),(997,14832083065),(998,113262516822174),(999,1139515171880214682),(1001,3449175),(1003,13020315665),(1005,140754603090155),(1006,119859787743322),(1007,106665111339066),(1008,140204713017564),(1009,1603318854296428565),(1010,25502392379),(1012,106663903379496),(1013,126457461932231),(1014,1035941175671111782),(1016,102266795630643),(1017,3449189),(1018,1053944575775555645),(1021,9372026982013318119592),(1023,3449191),(1024,1878102211831414909),(1027,3383659),(1028,3416427),(1030,3481963),(1032,927837191354384408),(1038,1017933926738911415),(1039,106665178718260),(1041,109964183093320),(1042,128655880765546),(1043,17047240850),(1044,136352462159992),(1045,138551485415548),(1046,106664842903606),(1049,66196437184256244580515987),(1050,963883581633183830),(1054,8523364143188296319128),(1055,13135396861812385611816),(1057,27985420348),(1058,23891124265),(1062,529889116310761553898064273463),(1063,986407080080040137),(1064,140754200363209),(1065,3025536276505158893588),(1066,11437373172956055117849),(1067,9187325324955051458708),(1069,1148547113099509926),(1070,139104932921545),(1072,66801195160903945496641682),(1073,8744743091970220966046),(1075,851282594758877330),(1077,66528037683241),(1079,229258174283844),(1081,11806425146921314607145),(1082,970579147049783329211019296774),(1083,1351801),(1084,1139541013624758459),(1086,12101528030948740112409),(1088,169328750534697),(1090,140754199961753),(1091,23019012146),(1092,1121523314298650777),(1093,828761849185239188),(1094,68723436593193),(1095,76171182144862937689981130),(1096,1071983720075378834),(1098,17181958207),(1100,77380661429852370615328892),(1102,68723436593172),(1104,8043600154838470156311),(1105,1121524415085543584),(1108,1630365194696581194),(1110,995415928266662042),(1112,8338901217047823794363),(1114,4706088548777537578829441123369096),(1116,563012079788154921),(1117,274854729019061305799199555590),(1118,23891075107),(1120,170428262178838),(1122,120410953269398),(1124,120410953269271),(1126,1616822506151526422),(1128,11806479219253901189161),(1129,981897980142665818),(1130,986402131472122012),(1131,69520023853918551547347096),(1132,1058466322579710098),(1134,968374537346662553),(1136,1148520721666203814),(1138,8781690634858308944030),(1140,71939646596776409353797790),(1231,8523301092793580413097),(1232,8120844338),(1233,3121509),(1234,68725651423300),(1235,14462598659850004201478),(1236,1582191371073917402547305542893572),(1237,2089281327771555914135819929124868),(1238,68312389428000567644946627),(1239,127008023134409),(1240,25502392373),(1241,1058466873409683663),(1242,2761003),(1243,3375225),(1244,66527836299302),(1245,2809977),(1246,2916517),(1247,3383607),(1248,7748546848897235337396),(1249,140204713058539),(1250,139104396091548),(1251,1541626551262151142884897198227460),(1252,8855491124149307170868),(1253,1121523864993964185),(1254,14351864145614343290884),(1255,1612350796187099174),(1256,14499483139698522718212),(1257,118431225203044805401133884715480045895684),(1258,130307833176236),(1259,132507057873052),(1260,16980353196),(1262,391858251517845529),(1263,11437445230550093021225),(1264,11437373172956055093273),(1265,3481957),(1266,140754200363223),(1267,140203705753755),(1268,120960977428627),(1269,3481959),(1270,846820508001854151458145681490),(1271,1022435877098537106),(1272,828762948898160661),(1273,990912327565435039),(1274,13209309970786117189679),(1275,140204713058511),(1276,1486237360290619461),(1278,990912327229857971),(1279,140754468577483),(1280,113261375971486),(1281,140204444623086),(1282,1076469725167837367),(1283,3121515),(1284,828762948897120277),(1285,1153058407294771353),(1286,13208377722364716834889),(1288,140754199945369),(1289,140204444156057),(1290,23891353636),(1291,3383655),(1292,25087129416567597488685062),(1293,1153060608599883932),(1294,1387177408666705956),(1296,136905372786904),(1297,1121496924677259414),(1298,68622936908952077930587387813089558532),(1299,22817759237),(1300,1540287703517159503),(1301,12101528030948740333576),(1302,13209409044479287640143),(1303,3473529),(1304,544975691784421384),(1305,19931889700),(1306,169336870682629),(1307,9408924972109151125670),(1308,26296424243129542303432723),(1309,3088753),(1310,8120729636),(1311,3088743),(1312,66527836299334),(1314,1058466322043101370),(1315,3416405),(1316,12617996332616565530703),(1317,628948804444735314464389529752),(1318,9298239976027504738414),(1319,1540282755446251587),(1320,140754602647711),(1321,3514709),(1322,235850747641876),(1323,824258248953872534),(1324,3407993),(1325,860289795624386721),(1326,3800421137436423536662),(1327,1044962122310926447),(1328,544969643463589910),(1329,4058747614811979849778),(1330,72544035516921255206125680),(1331,1153058409979502793),(1332,3416445),(1333,1153061708514517182),(1334,208915598639163),(1335,9187406390848056967318),(1336,1531271706625613849),(1337,22817726469),(1338,8634062628077853696147),(1339,140754468692156),(1341,8560262141533687939208),(1342,1121515067961417897),(1343,972895730502377651),(1344,2629753),(1346,7785354760954615988376),(1347,1040450275608436886),(1348,1153058409979510985),(1349,3514649),(1350,1139547608412774581),(1351,3416421),(1352,118761685434451),(1353,3416373),(1354,1153058408301519029),(1355,1153058409979633880),(1356,100065961246871),(1357,1040432131384615062),(1358,8781695141208057897161),(1359,140754603008207),(1360,8781695141208057634985),(1361,1612345297286537254),(1362,6288116494234483329109414207963177),(1363,2916357),(1364,8634062630277011226778),(1365,4612100382582146244628),(1366,66527366266918),(1367,1121523865061089461),(1368,1153058409979224233),(1369,3959857193),(1370,120411020517526),(1371,712709),(1372,126039372185925047823425610),(1373,1612349146651091017),(1374,17047445715),(1375,10920981438528873594905),(1376,3383639),(1377,28186746933),(1378,1387141674270367785),(1379,828762948696719399),(1380,1153058409375244441),(1381,1153058408301502617),(1382,1071983720074371111),(1383,66525956964381),(1384,8781708649256550088871),(1387,1896151796927103026),(1388,77380144830941916288123055),(1389,1396149973305188390),(1390,136903760986184),(1392,70126220762173494508462216),(1393,1153058407294886041),(1394,3121273),(1395,8389599324),(1396,23958888540),(1397,8389361732),(1398,8389361737),(1399,1387141674136125465),(1400,208915598639157),(1401,66526628167700),(1402,12618036868861838114889),(1403,103366957998188231062380569),(1404,8389599285),(1405,5503483924),(1406,45084540575769),(1407,991300),(1408,991305),(1409,2916425),(1410,1531274456679751705),(1411,1148521271623344298),(1412,14315015698961427202052),(1413,8523251546600273944726),(1414,169328750534692),(1415,186923151482953),(1416,1441184320042999840),(1417,1085494518957334697),(1418,140754602647735),(1419,186923151409229),(1420,1396149973036736534),(1421,1058466321707524255),(1422,3121473),(1423,8120885298),(1424,186923151450132),(1425,1153058409375244457),(1426,23958888508),(1427,8389165116),(1428,2089303612203088261587729672962052),(1429,2916429),(1430,1697889498803093526),(1431,563012083210690601),(1432,17181958255),(1433,1612345296145539113),(1434,45084876169271),(1435,25502916733),(1436,508967237945057321),(1438,186923151450180),(1439,1153061708514156719),(1440,202317723713577),(1441,1396148323769270310),(1442,66526762426390),(1443,103372529342778940263686226),(1444,2793545),(1445,3088457),(1446,12618036865013211799574),(1447,66526628208660),(1448,1396149973036736550),(1449,1333127614860410888),(1450,195717633581097),(1451,1157545515321802906),(1453,1414164371814653978),(1454,1612349146650828835),(1455,544986137950068761),(1457,126045163706887432245919748),(1458,1612349146650828841),(1459,1387137825643986969),(1460,140204713058535),(1461,1153058408234393753),(1462,23891189801),(1463,1153058409308422345),(1464,140754602025023),(1465,1387141674270367780),(1466,1612350796187099206),(1467,1387141674136125481),(1468,3858156880637229607472131650880588555304878084),(1469,124259512541362),(1470,107597386669564494705139740),(1471,563010433741979690),(1472,139650191056955),(1473,140754603040999),(1474,124258908299445),(1475,15121510078609214046209153087049875460),(1476,14610172612439680614406),(1477,421967250557172199599835663569578553819140),(1478,855786745685713044),(1479,963880283500412980),(1480,131405465313438),(1481,227054990090293),(1482,93701049016916505224691750),(1484,77078208555454890702725301),(1485,68725651423305),(1486,68725651464265),(1487,140204444573927),(1488,6174687305),(1489,9408897943914652590239),(1490,202317723467817),(1491,140204713124078),(1492,170428262178854),(1493,9408767321931125080118),(1494,1387141674538803236),(1495,8744810636617776013466),(1496,9445872475962764271764),(1497,9445854494003337691289),(1498,968389381894693023),(1499,927841590474686518),(1500,140754602614943),(1501,8523251547150365376681),(1502,1121515067961319577),(1503,64684541936387270565503131),(1504,1139515171880214698),(1505,8781695141208057569449),(1506,17114316911),(1507,140203505017022),(1508,70729171056983362579579052),(1509,17114800366),(1510,495452587819458601),(1511,71335294344894647226482863),(1512,120410617757789),(1513,9445818464106941358256),(1515,25301065788),(1516,8389599292),(1517,66528037683280),(1518,1396176911071592495),(1519,130307832791211),(1520,9445872506752915439797),(1521,15385665521447409958971),(1522,8560329699926614810820),(1523,1630414673122517095),(1524,9408897943914786971846),(1525,1062978720179642575),(1527,1441214007326769193),(1528,1657386792661942313),(1529,7932955736791659724953),(1530,2089303614319630877697556518928388),(1531,574474002033287802400930152614),(1532,972895731106373785),(1533,1657386792460804137),(1534,1751945887061426180),(1535,229251731570724),(1536,1085496718383702214),(1537,186923084300365),(1538,109963242938420),(1539,8120918066),(1540,12101424440460393652249),(1541,10920801280799883444249),(1542,1153060609002799291),(1543,16980517051),(1544,76775645036653652596973747),(1545,188022797295638),(1546,1121523864993865881),(1547,136901614280841),(1548,1333126515751460900),(1549,7708093141928742799308539774328882),(1550,139650997346483),(1551,17047404627),(1552,140203705983159),(1553,1531268958182203412),(1554,153933574250504),(1555,1121523315305259177),(1556,8389599277),(1557,186923151171603),(1558,1121514518809600153),(1559,1121516718168400025),(1560,927840490963058740),(1561,193132549993065123368197554182),(1562,57495804275338517997267879484906291226),(1563,140203705950367),(1564,188022797295686),(1565,208915598368821),(1566,77380661429853467979268220),(1567,1540282755446284355),(1568,1153058408234295449),(1569,1582191376212774491127563522457604),(1570,70124745022643199228035208),(1571,8560262138234951712904),(1572,112162871140533),(1573,1135020367473262716),(1574,200569863221943472370722406404),(1575,188022327492615),(1576,77380550735813898563551256),(1577,8855513644349823500479),(1578,202317723713553),(1579,45083533918249),(1580,140751985180753),(1582,107212853936277),(1583,1153058409979240617),(1584,1067457028019355804),(1585,1441214007326769199),(1586,463909248486006825),(1587,1896063277382287382),(1588,563012083210747949),(1589,544968543817842708),(1590,544968543817842713),(1591,1558297154291458074),(1592,8892389116999288766630),(1594,1387141674135920659),(1595,9187518980837935972488),(1596,1540278906216013846),(1597,131954214576300),(1598,1153061708111470767),(1599,140754603040975),(1600,140203236384958),(1601,1513254010252492869),(1602,229253677752355),(1603,208915598319661),(1604,124258908332213),(1605,5503483954),(1606,231452701024309),(1607,14020088490508136546308),(1608,963211045192985788600021024774),(1609,1441220603456757785),(1610,3023205),(1611,819738698689454101),(1612,990912328102273171),(1613,33618507613225017479224233736771504560341063434246),(1614,855784546662473897),(1615,1144014372991205501),(1616,855786745484386458),(1617,139649251450917),(1618,16980517045),(1619,968378385771577491),(1620,20871528498),(1621,1148518521434792083),(1622,1058466323049701548),(1623,8892375597402300137608),(1624,3210039746589029187609),(1625,3210102798083458220057),(1626,369327608728797206),(1627,15235383493),(1628,113261375897751),(1629,25502392411),(1630,1558314196654440474),(1632,23891189805),(1633,208915598639149),(1634,1153061703145193624),(1635,109409527980070),(1636,140203504820414),(1637,195726492991540),(1638,860289795624386715),(1639,5503524914),(1640,5839069234),(1641,68725651423282),(1642,1531274456344207389),(1643,170849024859902946555495235588),(1644,1399617497595567998504921670402052),(1645,4612077868981921660953),(1646,1153060608600137909),(1647,1121514518205628585),(1648,1414162722144378906),(1649,3210039746039273373721),(1650,25502392397),(1651,68727597391925),(1652,13578199816260813209647),(1653,6174728265),(1654,17114833086),(1655,17114832959),(1656,1441185969645805593),(1657,1035952723227951303),(1658,27985141810),(1659,136904768676024),(1660,186922815692829),(1661,1531399801005391901),(1662,186922815856717),(1663,1035952722691031239),(1664,544983389171138582),(1665,7018411948854286449054533474811925),(1666,616566079247609641456335503534),(1667,140204713033918),(1668,6789217068525211025559),(1669,563016477431971865),(1670,45084876120089),(1671,17114800318),(1672,188022327394326),(1673,1135033564565127261),(1674,1153058409979125913),(1675,1139547611097014425),(1676,202317723590735),(1677,140204713058494),(1678,124834799207883084621340695),(1679,140204444418232),(1680,64987548177061670326337688),(1681,140754602746007),(1682,633902376735997937330003197976),(1683,8389599291),(1684,8080619771269689360530),(1685,860289795624386711),(1686,1121515067961434281),(1687,102266796671027),(1688,927851486079336520),(1689,60480052453449),(1690,27985420347),(1691,10994736877532027912235),(1692,136903627784390),(1694,77380107883402326869377224),(1695,209463139819588),(1696,140754603090127),(1697,10810089283462109380612),(1698,815249400968618132),(1699,11364338347277346578482),(1700,1441220607819104301),(1701,828761849185239061),(1702,66525956890679),(1703,229253677801527),(1704,837768495126519860),(1705,140203236245679),(1706,1058466322043068575),(1707,986402130868265115),(1708,145655974592827369775372087065332959723524),(1709,51509674140279809521450803599419424772),(1710,918837140468826260),(1711,927843789497942074),(1712,136902687924377),(1713,76473302905775407905489054),(1714,9187302806956243468435),(1715,136903627784342),(1716,131403854708903),(1717,463908148705927209),(1718,1148521271623303343),(1719,1144042955796766823),(1720,986406529451737274),(1721,1080995317913796767),(1722,927837192025522216),(1723,136905372655817),(1724,77380661267709588615381144),(1725,15385665539044293869627),(1726,17115737467781734501344177469438164996),(1727,8744603467186022228116),(1728,17115575191172837748441315746412363780),(1729,17114734782),(1730,623994324130717185557332091084),(1731,8781695141206715383966),(1732,9408884439712907468966),(1733,1085494517682479270),(1734,139101912670395),(1735,1153061707843092655),(1736,175932665479228),(1737,1135024761962414139),(1738,139650056806451),(1739,1153060609002799285),(1740,77380440014875341092094105),(1741,77380587503252942792122541),(1742,8670960626972128403628),(1743,1612349146651091011),(1744,8523224525002509721750),(1745,8458074317842639102786202136346628),(1746,66526292525078),(1747,9371819791138403156116),(1748,614090803816416114664568848550),(1749,9408915964910835785879),(1750,9408879910273146044591),(1751,71939646596776409353871518),(1752,11275640989),(1753,127008827957394),(1754,139649251942449),(1755,8523368657784919146649),(1756,563012083210747945),(1757,1040435979809628329),(1758,8818584116956870533279),(1759,1541591888941272553707278082113540),(1760,77380144857964063808143528),(1761,1085498917339250839),(1762,1261096408027676680),(1763,118210789040275),(1764,139651802579102),(1765,1053963823470985419),(1766,127008023044242),(1767,9408663729243554046105),(1768,70729171052474814881423514),(1769,8670992152167976444051),(1771,9408879922918737649830),(1772,1148531167764930743),(1773,1153061706769293465),(1774,13577938677308997992558),(1775,119988322832710093093519364),(1776,1531343734435446852),(1777,119988322814695694584037380),(1778,1144019320927740062),(1779,1387141674270367769),(1780,8670956106328527184019),(1781,7969853728537095381128),(1782,9408961006404600553558),(1783,76170812957749643903467588),(1784,13909980056343327195260),(1785,131955757547603),(1786,990912328102305951),(1787,1144024263897702470),(1788,1062978719843868847),(1789,124258908332179),(1791,9372026982011304206406),(1792,195729982816380),(1793,45084540624951),(1794,28455182395),(1795,14698569935),(1796,64684357468948181596430482),(1797,7600878309168632029243),(1798,1139547610694770875),(1800,136351924650042),(1801,8486493186235435770056),(1802,1144027567869092023),(1803,1855516035516899364),(1804,8855365003568129228912),(1805,8080619771269420875927),(1806,113812272791734),(1807,66526292434997),(1808,1121514518205505689),(1809,6789226077373867524248),(1810,628946084140266739667870007454),(1811,9187500986233723052214),(1812,23891517517),(1813,70730241067218829737033875),(1814,93700606493219322716291184),(1815,69521315274641192764489880),(1816,900803496747171864),(1818,7748506314301364232340),(1819,824258248618221716),(1820,74962256064002689709572206),(1821,140754602680495),(1822,886441239310459122617369034876),(1823,995395035397914781),(1824,93094889006653313203290148),(1825,138552827412563),(1826,14832853164),(1827,7969961829224420679827),(1828,113262516879511),(1829,77380661281220939132428446),(1830,131402847690855),(1831,140203705950383),(1832,1135006073419169829),(1833,139654888915012),(1834,77380144848956864553386152),(1835,846779546229661850),(1836,6936804533563976687785),(1837,106664910282911),(1838,13020356757),(1839,1116992771199557683),(1840,1080963973643755579),(1841,846820507485345285507434299446),(1842,6937178365188342412731275467743314),(1843,76774390441858018972123294),(1844,846777347407683748),(1845,529900603873361284144857071768),(1846,208924256993466),(1847,139650460467263),(1848,13020389527),(1849,9372004455767501922487),(1850,120960977658058),(1851,102266662002749),(1852,9298194958725076189294),(1854,990912327095541931),(1855,11364230276286700634171),(1859,990912328102273183),(1860,76775645036653654744514706),(1864,1148554810351902895),(1865,1040455772025528495),(1866,1540287703718486089),(1867,7527127368819182813354),(1873,76775423657685629755785329),(1874,14832697541),(1878,75263159384865386750247058),(1879,9408834893520473473214),(1881,1116991672023973949),(1882,986399931912011934),(1883,77380661375809176966316238),(1885,1540287703248609302),(1886,1117005968963780728),(1889,120410616864843),(1890,13134320486655822266374),(1891,990912327632511148),(1892,114861309292502912817021035),(1894,9445872506752915431611),(1895,563012082740985903),(1897,106664910069911),(1898,563012083210739753),(1899,8634067138824306417818),(1901,15385570961249270612075),(1903,10805797016),(1904,7969916788280345002120),(1905,1711554783766831133),(1906,118761685827607),(1907,11476992165),(1910,77078356133926475786838202),(1911,1612349146651041871),(1912,21475344401),(1913,17115575191171628675101793922918252548),(1915,120409275457683),(1916,1153060607593382069),(1917,1071985918628880557),(1919,1053954476615418002),(1920,9150418326008145838104),(1921,1053968770736283795),(1922,186926976696407),(1923,227054654545973),(1925,1076488967493869762),(1926,1297054836503805975),(1927,13577641400147481837626),(1928,13577884604426655481914),(1930,17047289977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475943 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cba11fce071ce5 0x267449789191ade 0x372411f8989132e 0xe141c388850daa) (w 0x6c28f8d2d0196 0xe1411f8dc88797 0x34b41e58a4b070e 0x8fe065801b0a3e)) (q (w 0x37ac1cd8077024d 0x49e28f803b0632 0x240c1e5c3570edd 0x10564b98943125e) (w 0xddc00d81f1133a 0x7ba0f8c23f0196 0x8fc0f881270ac6 0x32b2065c01b0196))) (q (q (w 0x147c53e41278c92 0x7c6065801b03df 0x342416c810f1145 0xd8c2ae84c1038a) (w 0xab417f801f1892 0x6c28f830b0d3a 0x8fe70386ae821f 0x35bc5a088011031)) (q (w 0x26744c489971232 0xc2c0878e15047e 0x32c156801b151a 0x7dc413410f83e2) (w 0x1fec2ae845b1932 0x32c156801f1892 0x3a1a00fc10f03e2 0xe6c72284e511b2)))) (q (q (q (w 0x49e6fc8649024e 0x16440fbcdd3104d 0x16442fc4127824e 0x1541cd826f104e) (w 0x157422d8e871932 0x15c6f483e2847f 0x49c11f8c490c22 0x43c00f87fb1c1a)) (q (w 0x162a00fc0cb03e2 0x1b6454440cb830e 0x60c00d851f003e 0x184c6fb89888037) (w 0x39cc4138e270bf2 0x384c72283e107d2 0x1fac2a481410a2a 0x6c0c184dd1a72))) (q (q (w 0x7c6ff8988803f 0x6c26e8d3907d2 0x1dec5498d46803f 0xddc72b82e90686) (w 0x5040738833052e 0x39744a18ef7056a 0x33426e8e73104e 0x39c781803081cf)) (q (w 0x24bc00f840107fa 0x137428a850b1a72 0x162a00fc01b0306 0x30bc67f8edf097e) (w 0x152436c8515103a 0x137469c8d770fd6 0x33fc23c867e81cf 0x162c25f86650cce))))) (q (q (q (q (w 0xf840738e2f0222 0x1fac2e78e450a92 0x35dc34b869b1c26 0x14542858d390db2) (w 0x50401840e789ba 0x137469c87eb0a92 0x7dc33f410f8306 0x29f416887fb055a)) (q (w 0xab433f83c7021e 0x145469c80e7003e 0x6e00d818309ba 0x7e02d855d1b39) (w 0x2042073c6d91a29 0x2eac62588350796 0xe341c583771862 0x49e18b8a12821f))) (q (q (w 0x6b45b98c97058d 0xcbc1d3827b04a6 0x38c20f8c377066a 0x152426484f30176) (w 0x1f1c3b886f703e2 0xd5c57888471096 0x39e42a58e45171e 0x12a4252860907f2)) (q (w 0x184c1c6810f0c7a 0x20d20f8c3890d7a 0xe2c69887ed1a66 0x211c35141f7871a) (w 0x2a475681ad00d6 0x39e42a5855d0ac2 0x18f425484a507f2 0x17b45d981f103ee)))) (q (q (q (w 0x1af43098d0f071a 0x6c0c185630d9e 0x34c469987ec80d7 0x17b40358d411bda) (w 0x184c687838d0716 0x6c0c186cf0d7a 0x35d459c800c80d7 0x2eac00480070fda)) (q (w 0x10f2054c38d0716 0x1584199819f0236 0x18f42c1858b0c12 0x174c2e680a90976) (w 0x1ac28f86970d36 0x1af43bc86130ac6 0x60c687838d0d9e 0x12ac2dd401b8036))) (q (q (w 0x129c2db406b8b72 0x2e442db41838952 0x191c68241f18b76 0x17240f285ba83ef) (w 0x16dc13a8646847f 0x44481426f8b76 0xad64b2892f1232 0x26b2168c0090059)) (q (w 0xf0c01842d98812 0x15042a1813f03e2 0xbc01885ba866b 0x1f343bc85b8805f) (w 0x139401743c783e2 0x139474443cb89c6 0x22b453a43e189c6 0x1b21f1c14113d2)))))) (q (q (q (q (q (w 0xf2c1fccd551bf6 0x18ec44743fd8036 0x3bdc01784630012 0xf2c00f83fd078e) (w 0x223a1fec5630036 0x3223cc89108c6 0x312c0048d75165e 0x11e4309863b1862)) (q (w 0x1c025800488f3 0xfe423c89e91bd2 0x158c00f8cad1912 0x2af400d83fd0b92) (w 0x7e1ca8594800b 0x94c198c3310cfd 0x99c0f28609038e 0x79611380731912))) (q (q (w 0x15f2198c0730661 0xd5c66543f98632 0x267435188470fe6 0x71c07e83f90e9a) (w 0xce412982950562 0x152c1e58c890662 0x16e41358e45044e 0x7942b186090036)) (q (w 0x15240648073078e 0xffc2b08e45077a 0x373401883350786 0xf2c1378c8907c6) (w 0x32600285630036 0x211c07ec7f3003d 0x152c29d899c83cb 0x171c1a1867f13fa)))) (q (q (q (w 0xcf2135c5630036 0x39140fb822707ca 0x18242a485430786 0x172464481c70ac6) (w 0x3a4a0fbc3e31d12 0x3b1c2a082530786 0x152c0f286a284a7 0x4fc19b8e2504a6)) (q (w 0x19fc158899d03ee 0x71c30485c704d6 0x3a2406485c91912 0x158c00d800507c6) (w 0x71e6e68d388193 0x1400d83e10191 0x1a5c28f840e800b 0x8ac2ff85f28193))) (q (q (w 0x108426e80c883ef 0x189460081f7195a 0x1052064c6d90b82 0x267407d818f06ee) (w 0x7ac34b80e70af2 0x18c409f867f0562 0x1b642db81f10b76 0xcd40e385631912)) (q (w 0x17041e580c907c6 0x2b6207dc01b000a 0x1b642e0828905e6 0xef41e180fa838f) (w 0xbc2108335038e 0x170406483cb07c6 0x1502002c01b000a 0x18e41b98e071c8a))))) (q (q (q (q (w 0x2d0448c40c988c2 0x1a720e3c99701f7 0x7de28f8443040a 0x2bac526420587ce) (w 0xf3c30984a5040a 0x1c420483cd0b6e 0x15242a5855d0282 0x322403581830a82)) (q (w 0x158c00d80051c0e 0xf740de890a840b 0x211c3f985950b2e 0x19fa129c99d0d46) (w 0x182419982d91822 0x381c0648563040a 0x34e2064c01b000a 0x31c2a24205881a))) (q (q (w 0x92c72285890b06 0x12fc0c186710cd2 0x3242e086d90c5e 0x1a72002c01b000a) (w 0x16f417a86990aee 0x3594129892e818f 0x31c2e485c70b5e 0xe6c2a584a9094e)) (q (w 0x50477b89e90a92 0x19e403a807700e2 0x158c00d80050b1e 0x3265a08d74818f) (w 0x19e406383e3104d 0x6c002858d0b1e 0x31e6e88340800b 0xcfa125cc1f0569)))) (q (q (q (w 0xe6c06342539dce 0x1a74089803c84d7 0x101428c83c10a1a 0xc5406441138cf2) (w 0x148c76d810f1032 0xbc33c86990d2e 0x209435e86130bda 0x312c0048b9f000e)) (q (w 0x1b3c54f838b0ac6 0x3260028d0f0036 0x34c45a08c951605 0x3242e485c71aea) (w 0x184c0048007001a 0x343c35e8a9f0716 0x326002801b0d9e 0x43e32084090b6d))) (q (q (w 0x2222137c38b1aa5 0x18b46c34289862e 0x17043668e911a82 0x326002801b0192) (w 0x14064838d1a1d 0x10d466789448193 0xf0c061830285e7 0xbc1e585bb0ef2)) (q (w 0x17240f3830f025a 0x60c1e181f0805f 0x7c636a81fa825b 0x1ac20184bb03ed) (w 0x7ee36a869683ef 0x79c1878bf71775 0xc0e31c8d8485eb 0x1522198c63b1785))))))) (q (q (q (q (q (q (w 0x233459943338306 0xcd61f881d501ae 0x252a19bc5d30d2d 0x2704554433d9cfe) (w 0xef61c9818b0a92 0xf061a588430ef5 0x38741c987cd1889 0xf8e7058d5e87c3)) (q (w 0xf9600380090055 0xf9e1c08b2914b9 0xfe66948eb51dfd 0x280a1fec38f1b1d) (w 0x26c448e44098c5a 0x10863208634882b 0xcfa221c3c30109 0xab46ae83630482))) (q (q (w 0x43e2c7810e8483 0x263a22ec9e908b9 0x17843fa44798bc2 0x29a440484790d4a) (w 0x12fe2c7806c88f3 0xfe2286cb411229 0x1dc20684211b8e 0x10861cb8c6087f3)) (q (w 0x19b229dcd27130d 0xa361468219049e 0x245229ec03f0425 0x24fc2ed84311e02) (w 0x158e6b989e68a7f 0xbfa2bcc7f517b1 0x2c746a4457d8612 0x72c2d3435186a2)))) (q (q (q (w 0x14ee29d894a8aff 0x16064b18aa312e1 0x8422d7cba31d79 0x163c03742118b96) (w 0x261c30a8bda8bb7 0x281c35245eb932a 0x4fc65045fd8bc2 0x39f41cf45ff871a)) (q (w 0x115c0368142873f 0xf0c554414380b2 0x396c1824609894e 0x18462d089868c1f) (w 0x17464c285d10d45 0x254a312c04b1afd 0x8c4583463b95d6 0x182630485488c93))) (q (q (w 0x2542325c1e71b11 0x16341e3453f8a7e 0x19660398077178e 0x108635a84210d61) (w 0x273a332c3d7063d 0xd82333ca2d17ea 0x37c434146698476 0x19c61eb82b68cdf)) (q (w 0x2502347cd7b129d 0xcc2333c9870cce 0x10fa353c58d0b92 0x295c6ba46af8b96) (w 0xd1c4e846fd9862 0x26fc6cf8d5a8e8b 0x1a3441b882f13d6 0xbf470483048e9b))))) (q (q (q (q (w 0x1394052479f8556 0x1fd6155879f060a 0x169a39fc73f0381 0x25123fdcd0105c6) (w 0xfa446448019606 0x27ac4df8b7505d2 0x20763468837105e 0x1e1c410c34b1835)) (q (w 0xa7c410482794d2 0x20ce1ee89609043 0xf3c6ba84af0d5d 0x3457f886b17b6) (w 0x3af425b800907ca 0x2c7a25bc6410c26 0x88c2f346af852e 0x357c5c98c309087))) (q (q (w 0x369444f4859906a 0x375a444c029004a 0x1e8427e488f83ce 0x1e6c57f8b2b163e) (w 0x29cc7788a8f105e 0x291c41d86f719f6 0x227a27ec6871062 0x9601480251a22)) (q (w 0x15f615580e90af9 0x229e1c88dd91c31 0x19443278cfd0115 0x1d0a456cc5514e6) (w 0xfcc5b147a58f4a 0xb522d5c5ab05ce 0x2fbc0ef48c98626 0x1d242f1821f0646)))) (q (q (q (w 0x310c15382a50dc2 0xc8e37c82a7054a 0xcea3a4c13b11a9 0x254a466c13f071a) (w 0xdcc24748d59a9a 0x16341c688e508c2 0x2eaa1b9cbc70c6e 0xb7c1c48cc91636)) (q (w 0x152c1e780ce891f 0x2392067c4f9099e 0x2f1c31b858d0722 0xcae14c832a899f) (w 0x13c2302c61d0c09 0xb065238a930582 0x2312168c00705a1 0x13740c6818b0c12))) (q (q (w 0x18d623d863491b3 0x10341fc84531ae1 0x14121fcc07509ba 0x50c23344538e3a) (w 0x1c5548d29000e 0xf0e1e1840e8287 0x211a4d6c7111bb9 0x172459149c198ce)) (q (w 0x2fac431830293b7 0x2f1c267839108c2 0x29a420a43038b1a 0x1a1c5ec88310696) (w 0x218e69789a0882b 0x38442ab86651b7d 0x1a2c3408ae71852 0x219444b88c70f36)))))) (q (q (q (q (q (w 0x2684151829f0542 0x199643182b911aa 0x25044f3cd271261 0x1996265866513f7) (w 0x19944fecd93128d 0x283e14f83b8940f 0x24fc4a889990996 0x393c1bb8a0712de)) (q (w 0x1b2c13786431aa6 0x287e1c586c4940f 0x1a942a58343073d 0x2d8c648439f8d46) (w 0x199c01b87bb0f7e 0x2c0c6cf8a2d1656 0x261c4ca85eb0c22 0x2a3c26588e3131e))) (q (q (w 0x2b044df883713d6 0x20c45238a73105e 0xa5437c45eb8d06 0x184459b8d6c8c23) (w 0x20bc53484cb0bd6 0x12622f5c6831062 0x2504461893b0c22 0x2224418882f0bd6)) (q (w 0x14a4265838b0d06 0x184c3658a070da2 0xab44904499943e 0x20c4534839f1362) (w 0x1b2c24c89710d16 0x193c5168c8e8933 0x29a43478a0d0c2a 0x20dc4f587111062)))) (q (q (q (w 0x15e4341882f1582 0x1a0c4188a4714e6 0x27f4337853b0996 0x281c36586d10932) (w 0x2b5c561892a8933 0x198a2f5c295055a 0x2b5c14b892b06c6 0x17ac1cf8d6d108e)) (q (w 0x266449f838b1dee 0x25422f5c4990d96 0x266426585eb141e 0x1b2c24c896f127e) (w 0x304c6be8bee8933 0x13c1fa83f30b46 0x29044f58ac10dee 0x1a1c41b882f1076))) (q (q (w 0x261c4ca892d122e 0x13e471897110fe 0x1a1c4188a69073d 0x2662027c04f0bd7) (w 0x4a45df804f1c72 0xd043cf8343019a 0xac477b8b07060a 0x281c36586d100e6)) (q (w 0x9d41388613071e 0x1fd2027c4991c9e 0x9d41c7807300ee 0x387c49646119c9e) (w 0x198e20a897112a6 0x184433182071255 0x1b2c5038499009e 0x231407b8508809f))))) (q (q (q (q (w 0x28fc5ba40f789ba 0x261c4ca84998d16 0x2b940444611931e 0x22415685ea8113) (w 0x3bdc07b83e90c22 0x9bc039804f0716 0xfa424c86d10d96 0x13c1c58ef701ee)) (q (w 0x29044c1408980e6 0xfa436286130112 0x13c1c58ef701ee 0x226368826f00e6) (w 0xfa40448a411301 0x3bdc362861301ee 0x13c039838b04de 0x126658089628113))) (q (q (w 0x261a2f5c4dd135e 0xa7c1bc85eb103a 0x263c4a98941132a 0x1a941a588008c23) (w 0x24f2331ca69151e 0x20c2333c94f1042 0x13744d786850cc6 0x39d2347c6110cc7)) (q (w 0x2ae435184470a96 0x14ee29d8a5914d2 0x398453487870ccd 0x199e26e8a59129e) (w 0x224308868f0a75 0x22602786cb0da2 0xfa428485131c01 0x1a144188a41151e)))) (q (q (q (w 0x2f6429dc4dd130e 0x184c1388b070686 0x2241c78d531c9e 0x20c2308c6cb009e) (w 0x11e6223868308f2 0x9d465386111a52 0x2241c78e4f0c26 0x13c26e86cb00e6)) (q (w 0x1a941568eb28113 0x15dc284439f873e 0x184626e85430c12 0x152c75783e90ba1) (w 0x20342f084471cea 0xe7c36288490c26 0x26644c6838b04de 0xe7e02786cb0112))) (q (q (w 0x329c45484471a51 0x393c6a98275130a 0x212449f880d071e 0xe7c4a887e5076a) (w 0x26644c986110252 0x13c26e8089131a 0x13e03986d10d96 0x22a2044c6430d79)) (q (w 0x29a440486a31d86 0xe7e71d86c084eb 0x9dc360404f809e 0x172c70045d18966) (w 0x1e6c59586688d1f 0x1abc347891717de 0x1b444ca887f11c6 0xddc67d8a8f0642)))))))) (q (q (q (q (q (q (q (w 0x20c4523883b0dee 0x1b144b889410d0e 0x157412046698d96 0x11740a080c11c56) (w 0x24b40878e0700e2 0x1c3c480879d052e 0x1a1c41884cb0cd2 0x312c1bb89711282)) (q (w 0x13c36586c5071a 0x74461983ac8483 0xa846a14669850a 0x21fc4d083eb107e) (w 0x2a3c2ca83d71166 0x9043098b4100f6 0x1a1c41888370e22 0x132c36889951282))) (q (q (w 0x1792120c6cb12e2 0x1a2422388311012 0xd04722821b0a8a 0x1904625813f0bfe) (w 0xe2461082b10c26 0x3da2f2c6cb131e 0x4fc0a08c4b081a 0x13c2f282410c22)) (q (w 0x23544a042418d96 0xddc27e45e58996 0x25c44a988b30d8a 0x17fe58f897089fb) (w 0x24b46dd886b122d 0x184c35d85ff0532 0x26544b885e509fa 0x17ac36589530da2)))) (q (q (q (w 0x97a120c6cb0482 0x20243ce8b630ebe 0x97e2d183f30996 0xc1407c830d1bb9) (w 0xac44708ef71ae6 0x97c4a083891842 0x2904459887f0642 0x1c4403d883112e2)) (q (w 0x20dc4f585a30396 0x263c4c386150d06 0x1d3419140f9932a 0x1bdc2d180f912a6) (w 0xfd41f9880913d6 0x20c441b882f1076 0x25c434184cb1482 0x1854459887f11c6))) (q (q (w 0x3e64ca898f130e 0x12a42558eaf1ce9 0x3e212fc3891842 0x9044c386150a76) (w 0x1b44365898f132a 0x12dc58088228483 0x13c52889e90012 0x2da454f855f0966)) (q (w 0x37d44ff8ed68647 0x12de360855f0316 0x219c2a289ff0791 0x2a7c191800714ee) (w 0xc8e25b855f009e 0x12a42a2832f14ed 0xcbe360855f0966 0xfd41f989bf1715))))) (q (q (q (q (w 0x30c4520882f052e 0x1f5c3c980210d06 0x20d40048bab045e 0x27a419787ed0c8a) (w 0x12cc309855f009e 0xc8c25b86c106ee 0x8bc42c89b68793 0xc8c1e48eed13ee)) (q (w 0x32e2117c4b7009e 0x8bc4628e750952 0x157c36084b70ef2 0x1792117c04f0966) (w 0x1b046258899071a 0xc8e4b88a9f0d7a 0x1d242a143c981f2 0x30f21face450a82))) (q (q (w 0x90411783c914a2 0x30f407c43c9809e 0xc8c1e4866f1772 0x3e60278241045e) (w 0x152428b83891531 0x12a4725847b118a 0x1af446c82d10ef2 0x90407c84dd0d82)) (q (w 0x19c441f40f9809e 0x8458f83eb0b2a 0x15643828741151e 0x2400387d70f26) (w 0x20c46148ae70aae 0x8be41a8bab0d16 0x152c466867d0a85 0x4fc35286a30686)))) (q (q (q (w 0x1a2c4188a690483 0x8be07c804f045e 0xc8e6808acd05d9 0x368c1e4cc8f1749) (w 0x2a3c3cd8b030b2a 0x11ee53489b10d46 0x13f605f83d709e9 0x3e43e5845d045d)) (q (w 0x14ee0bf8570845f 0x2c7c5b183f30ff5 0x29a427384cb0e0a 0x3a5429d8eba8ae3) (w 0x1c3430c86508a77 0x292432745e58116 0x2c242f286171a32 0x1c44560816f19ca))) (q (q (w 0x231c6af843514d2 0x20dc4178865112e 0x30a41ad834b1062 0x11ea2f2cbd90d0e) (w 0xd2c3888865118e 0x1a1c5ec8831106e 0x3e411785e50916 0x349c4a7447b809e)) (q (w 0x3e411786d108f6 0x17ae693894688f7 0x11ee11780f908f6 0x17fe00480071049) (w 0x3e4117847b0af1 0x32041c480f688f7 0x2b9c07c466f881a 0x3dc2538e750a96)))))) (q (q (q (q (q (w 0x4fc168814104be 0x11ec02784dd0c22 0x15dc23c8e748d1f 0x6243628ab50c26) (w 0x1a841fc82d111b2 0x20c223cc61109ba 0x1abe4a5868904ea 0x1aba217c84f085d)) (q (w 0x20c453486e30fca 0x137436884790d06 0x11ec07c804f0d1e 0x1a145a5895c88f3) (w 0xb4412f80f70802 0x184426e8141027e 0x13c23d84790af2 0xb8c680447981f2))) (q (q (w 0x132c5b185ab07e6 0xd642ab870485c7 0x11ee2738bd90d46 0x20c45348ce50ae1) (w 0x15c6345883713d6 0x16ae46285171c35 0xb443bc8e4b0952 0x8bc26e86c10d7a)) (q (w 0x11e40278a51162a 0x19963508664845f 0x18b433285e5114d 0x8bc36083770d7a) (w 0x17ac02780f908f2 0x252a2f2c0f9045e 0xb8c3ce46659a9e 0x313c778847b0cca)))) (q (q (q (w 0x26fc56086f714e6 0x20ec5238a6913d6 0x1a2c4188837105e 0x184c1bb89e70996) (w 0x209a171c6c10d7a 0xde452c879d0992 0xb8c4a38935053e 0x2ee46938d5e85c7)) (q (w 0x11e402785e505c6 0x50a171c0f9045e 0x379c48e41438012 0xb8c2bc447b91e2) (w 0xb42171c0f9045e 0xb8c26e86c111b2 0x1622171c479009e 0x12a403a854502b6))) (q (q (w 0x1af43e5815b894a 0x8bc23c82e301f2 0x56e0ad86bc81f3 0xd02117cb0312c1) (w 0x178c38c821b052a 0xe3409f86c50c26 0x904424880d108e 0x26640278ebd131a)) (q (w 0x25bc26580f90d96 0x132c293421b81f2 0x26643f2884712de 0x2bba120c0f90d96) (w 0x36ec47f892b0532 0x14341c881e71b9e 0x3af412082f90c26 0x211c3b8834b009e))))) (q (q (q (q (w 0x25443f288490e22 0x266436889930436 0x17d2120c0f90d96 0x1f9442382410c8a) (w 0x25bc265821b12a2 0x1b2c4cc86d1009e 0x3734462421b81f2 0x18442b18189027a)) (q (w 0x3e475e86d10436 0xee44cc413d809e 0x254449f829f096e 0x3af409e8bb914a2) (w 0x3e44b784cb009e 0x86c46c86c08437 0x3e40278ebd027a 0x2e742a5845c809f))) (q (q (w 0x1b2c4cc85cb12c2 0x19043628e1d12de 0x274a09ec0f9009e 0x155c14082e919d2) (w 0x1e6440d877b0ab2 0x132c38c879d19a6 0x9062578ba48437 0x237c457887b0435)) (q (w 0x266436889930916 0x190436283770d96 0x3e449f8915009e 0x323c40c86568437) (w 0x17742ca8419151e 0xd6438286e507ae 0x21ec3528ce509ce 0x266424588df115e)))) (q (q (q (w 0x2454142804f0d96 0xa0607c86d11326 0xb8e59586710b29 0x212c3f986f7029e) (w 0xa8c1508281108e 0x4f448a82850436 0x1b444c988df115e 0x1904362837712de)) (q (w 0x4f607c893f009e 0x211c21d87f3045d 0x182419986a3196e 0x16c2a585770af6) (w 0x20a41fa845d0282 0x3e436589991c0e 0x43c32086c51c3a 0x8ba087c13d009e))) (q (q (w 0x2fbc48a413d911e 0x212c3f986f7027a 0x25441a587e5108e 0x1b141bb810f0712) (w 0x1b444c9804f0c82 0x43e07c86cb1332 0x202c4238e071d91 0x4f630a84cb0e32)) (q (w 0x206c2f182350ca1 0x2dd43fe87ff1012 0x1d744e683f30c2a 0x339427383591612) (w 0x1ed44fc421b8d4a 0x1212117c5951b3e 0x1ffc6cf862100f6 0x20342f18711108e))))))) (q (q (q (q (q (q (w 0x22a2140c6151092 0x1fcc3ff880d045e 0x2542199c8471092 0x1a8c3f2854b08ba) (w 0x3e43658999009e 0x27e43db822287eb 0x1c442ca825900f6 0x1fcc24585290642)) (q (w 0x178c0d588471152 0x18541fa8849101a 0x25bc0878985027a 0x1b444c986cb1332) (w 0x10ee07c898d009e 0x10ec4a882a7045d 0x203445485e30356 0x211c42487f30ffe))) (q (q (w 0x122c457852907ea 0x43c4c2813d0c2a 0x264c365899912de 0x21ec4c6804f0da2) (w 0x1ff45ba410f81f2 0x19bc1f4898504ea 0x1d431a814101ee 0x26643688993009e)) (q (w 0x137407c898d0d96 0x39d207bc10f0c22 0x21242bb880d17ce 0xfe43f28985085e) (w 0x43c07b825f12a2 0x1b4436589931332 0x3de02780f9131a 0x43e54f832f1dd9)))) (q (q (q (w 0x237c457887b0435 0x2a7c190896f130a 0x43c07c898d1332 0xa0402780f70c9a) (w 0xa841518321115e 0x2a7c4b78985027a 0x3dc326810f1332 0x3e443d898d009e)) (q (w 0x334c2a5815a8357 0x26640d58951053e 0x13c07b864d021e 0x24fc07c896f0996) (w 0xa94199415b81f2 0x254409e87e5054e 0x14a44b7815b162a 0x185424588af10f6))) (q (q (w 0x43c4cc8a9f130a 0x263402780f70c9a 0x2c542d5410f81f2 0x4e472584a90956) (w 0x43c26e86c10d7a 0x3dc54f80750c9a 0x35044c9410f809e 0x3dc02780f9021e)) (q (w 0x3de6148570809f 0x8401888c5106a 0x1fb45db87d70f26 0x312c0048cb9000e) (w 0x3e60d983731746 0x19a424f849117e1 0x103c28085cb122e 0x37c42d85b907d2))))) (q (q (q (q (w 0x2e5426b8cfb0396 0x26fc56086f70862 0x20bc41d8a470e22 0xa7c3438831106e) (w 0x238c45989530996 0x163431b894112e2 0x34643348908821f 0xfa420785010b96)) (q (w 0x3bc442d86810b72 0x37c0e58d35189e 0x1bdc19182e713c2 0x20ec38889bf1582) (w 0x1a1c4188837105e 0xddc2c686370996 0x4e62f58bc7148a 0x35c4e6871f09f9))) (q (q (w 0x33941918b090e0a 0x1a045238a69137e 0x1a1c6148831105e 0x219444b88c7128e) (w 0xa7c14b82a30542 0x163431b81390cea 0x29140878bc706ee 0x1b2c07c8bc706ee)) (q (w 0xddc08789e7009e 0x1b2c07c8bc7148a 0x1b2c24c410f809e 0x251209cc4dd135e) (w 0x198c09c413d9602 0x13c08786cb01f2 0x253c6938994821f 0x1b2c07c810f0273)))) (q (q (q (w 0xe8a087c04f0da2 0x3745948c391a32 0xba40ee81db01be 0x1c444df8ac1172a) (w 0xde414f8837105e 0x21fc45989530d06 0x25044c3897111c6 0x251c07b894a82b7)) (q (w 0x6ae4328897118e 0xc9c0d380950ec1 0x2d0c26b8681064a 0x6ac1a5837906a2) (w 0x20bc4df88310f0e 0x86e342883b0dee 0x279c10d829f0355 0x10420d5c5df02b6))) (q (q (w 0x2314289857709f2 0xa7c596421b956a 0xb2117c9530d0a 0x1b1431f8d5f01e2) (w 0x118c06682e906ee 0x1b12016c4dd0186 0xddc17080c38e02 0x7546df859681e3)) (q (w 0x139c07882ed1a92 0xb414b82a119ca 0x29a44f589bf0dee 0x20dc417883b151e) (w 0x231c4a586851062 0x86c066822f10ca 0x1b2c07c85290356 0x135c413877a805b)))))) (q (q (q (q (q (w 0x8bc016829f06f2 0x6ac10d80cd09ba 0x27ec29486cb01f2 0x25b2016c6cb01f2) (w 0x24f414f8667163e 0x43c016894f132a 0x1b2c368804f01f2 0x3c60d9848e805b)) (q (w 0x43e5e3838f099d 0x18c13f853b0db9 0x1e3c38b87bd0706 0x33942738b0913a2) (w 0x20bc560883114d2 0x1a0c41b871100f6 0x184c31f8d5f02de 0x231c43283770d8a))) (q (q (w 0x97e31f8e4e80c7 0x274404587bd0db9 0x33ec6728a2d1576 0x27ac56086f700f6) (w 0x20ec5238a690e22 0x184c4188837105e 0x18c0b78c370d06 0x251c21a894b1abe)) (q (w 0x219444b88c712a6 0x18e12f810f05be 0x304c06780cd0c1d 0x29041d181cb07d2) (w 0x132c2948a2d0b46 0x30dc309839102de 0x32ac067882a84eb 0x168c52081cb07d2)))) (q (q (q (w 0x30dc30986cb0996 0x312c341883713d6 0x97c087898712e2 0x280437e40cf8d96) (w 0x349c06742819972 0x1b2c078852900c6 0xb42067c04f005a 0x43c26e821b01ea)) (q (w 0xb406782e184be 0x2470c40cf809e 0x168c27682748647 0x20ec4f58ac10dee) (w 0xc8c3438837105e 0x229c1a586c50c26 0x265446d88ab1306 0xb84067896d129e))) (q (q (w 0xb4078810f04be 0xb636586d1009e 0x32b42a48efb1aad 0x33e230863d1c0e) (w 0x3c606780770605 0x7646d2817f1871 0x2fa41ef83d707d2 0x39142bd849b0466)) (q (w 0x34a42a0808d0a96 0x1d43688d850cf2 0x954230863d0916 0x22cc43f88e3019e) (w 0x25c41bb8cfb0d96 0x20dc4f58831148e 0x20ec37b882f1582 0xe4c07889870d06))))) (q (q (q (q (w 0x1dc06780751992 0x39d20ecc6cb0da2 0x3c40ec842f0aee 0xe4c23086cb0da2) (w 0x1dc06780751992 0x19e45e88ae681e3 0x18f412a84611b0a 0x33c36886cb01e2)) (q (w 0x45a078c04f005a 0x3c409c411789ba 0x1b44365802d019e 0x196c35b402d809e) (w 0x17a46fa40f19d9a 0x86209cc55f0966 0x6b46ba827b061a 0x34947208bef074e))) (q (q (w 0x20ec6368a930dee 0x29c34383451062 0x1c618839307ca 0x3c404c81391abe) (w 0x18dc27c86c106ee 0x12cc2af8cdd0ba2 0x1b0409c83230bbe 0x3e2078c9c30ba2)) (q (w 0x3e607881b3091e 0x23142a485130fd5 0x33466681d9956a 0x8bc26e86c1073e) (w 0x14a42ea894102b6 0x349c031415b9706 0x56c5c185290356 0x762031c0f101f2)))) (q (q (q (w 0xe7c168818d0316 0x18c078c4dd0d82 0x18e027802d1706 0x253c49e829f163d) (w 0x3e407887db12da 0x189c19140f99706 0x3e463e8bb90d7a 0x31fc027802d00c6)) (q (w 0x16ba016c04f005a 0x18e016804f0366 0x19642e58833164d 0x1e5c46889150696) (w 0x1b444c9804f1a6a 0x1b2c03189511332 0x28ac4b040f9805a 0xf84019803b1066))) (q (q (w 0x10c449588ff0a7e 0x24fc4a8896f040e 0x33426b415b930a 0x3e404c815b0436) (w 0x1e5c3d588d1122a 0x18fc3628d350ef6 0x1b444c9804f00e6 0x254449f829f1332)) (q (w 0x26601686cb00c6 0x25845ce854b13e5 0x2f1c52289990b96 0x25bc02786cb00c6) (w 0xabc07140f9805a 0x2d441e588911256 0x23fc07c85b90396 0x163475e896f0862))))))))) (q (q (q (q (q (q (q (q (w 0x2645e38ccd148a 0x1e5c46889150ef6 0x13c1bc86371a6a 0x26643688993127e) (w 0xb4365806312a2 0x13745ab8ab481c7 0x2f1c6668d2b01c6 0x38e04c8063009e)) (q (w 0x237c457887b0169 0x264c3098c69130a 0x2c8205ac16f0696 0x48442380af0f8e) (w 0x26642a5857714da 0x90a07cc96f0d96 0x3e44f9415b82d2 0x1dec218853f11fe))) (q (q (w 0x34d45228d2b030e 0x81c49580b50d8a 0x254449f804f12de 0x266407180991d7a) (w 0x1b4401686cb00c6 0x3343bd84d68133 0x26426e821b104e 0x24fc1bc829f01c6)) (q (w 0x26640318951009e 0x3bca04cc02d0d96 0x165c2d08ad7034a 0x1a944f189eb108e) (w 0x237c43d8ecf1c0a 0x25bc4c2834b1326 0xb843098ebd02de 0x26417c810f04be)))) (q (q (q (w 0x25444cc86d1009e 0x18e01686cb00c6 0x254449f80b51331 0x3af41c683910272) (w 0x1af4360863f0c4e 0x13c5c180f112de 0xc0a031c02d00c6 0x1b1403a83930da2)) (q (w 0x18f425980770d7a 0x2660278063019e 0x8cc19487631a6d 0xa9c72281290dd2) (w 0x6944d9854907ae 0x165c33c85950e32 0x2644c28d851d9e 0x211c42087f30f0a))) (q (q (w 0x25bc1a587e50996 0xddc36881171326 0x254412a89990d7a 0x118406784b30d8a) (w 0x21ec45780630c7a 0xb602785df005a 0x2c0c5a0843118a1 0x19dc3f788170f06)) (q (w 0x25c4265899507f6 0x17b44a98941053e 0x184c5cf81f10812 0x1b3c00d80c90d7a) (w 0x3254400404f805a 0x18e2e485c71e22 0x3c3c2fe8b231ced 0x3b6c2a48819088e))))) (q (q (q (q (w 0x2e7c4a6894f00c6 0x1af400d84090c26 0x18e01680c90d9e 0x26627184e500d9) (w 0x9e4485406380c6 0x2d63f28ed5108e 0x18c2e480cf8b8e 0x2241c98ccd009e)) (q (w 0x1b3c35e86131a1e 0x38e016801b0192 0x37cc49e8b3512bd 0x10242f685c701c6) (w 0xe4c666804f00c6 0x324367801b0112 0xef2027c02d1a1e 0x163c2dd81eb1646))) (q (q (w 0x333454f8aa90c12 0x13c68786cf0112 0xb4064801b173e 0x6c04483930132) (w 0xb468780c90d9e 0x16ec01780ce809f 0x357c00387790cf2 0x226445381431722)) (q (w 0x7c4687804f1772 0x22420480c9173e 0x1af4309801b153e 0x1782016c02d0d9e) (w 0x5cc174404f891a 0x348c69c406382ea 0x33455a40999ace 0x2bbc3b689bf09a2)))) (q (q (q (w 0x240c0028955068a 0x33e4978943052e 0x26741ab854f1555 0x240c05d897f03f6) (w 0x24bc18789430632 0x33c4b940e3862a 0x240c4aa83450ede 0xc5449789430632)) (q (w 0xc3c07180051cde 0x33c178801a819f 0x3c62b3800281c7 0x3e636a86b30d62) (w 0x195a087c4cd12fd 0x206c2ce85a50836 0x1d443aa8a8f1582 0x45e14282030ea6))) (q (q (w 0x4a60498153138d 0x2bea09cc4a50b15 0xb120a1cc1f072a 0x259a058c29d0162) (w 0x11a20d5c4cd0996 0x10cc1e684770942 0x76660f84f48367 0x13d2101c18308cd)) (q (w 0x172417a42079412 0x172434c42198b1a 0x27341aa8b088437 0x1ac41b489d8845f) (w 0x95636a82438d66 0x22f411c81f51b7d 0xfda12fc5970ca2 0x147c69642758762)))))) (q (q (q (q (q (w 0x250c1638ca305a3 0xb863b88de70176 0xbe635a860313b1 0x2512181ce5900b9) (w 0x2792197c91f113a 0x2e0456d43338db2 0xd563178dc086a3 0x35741b184c31ca9)) (q (w 0x1b7c4ac436985b6 0xf744b143738356 0xec61f684f50707 0x25021dec8a112cd) (w 0x25521f2c9330852 0xfd61ca8c1f1c06 0x1a5c28f856507ca 0xf962e083330db2))) (q (q (w 0xfde4a284350dbd 0xfdc1fcc34b1339 0xf941a182db015e 0x19ec34b851f0666) (w 0x1b642b28b230592 0xfde65284090b82 0x18b474881eb0b79 0x2f4c74b43fb8b82)) (q (w 0x7ac133827304da 0x12c00c44098b7a 0x57476f82db06d2 0x2b4057814286d3) (w 0x31c135818d00da 0xfec204863106d2 0xb2433c867b07ee 0x15941998ac91802)))) (q (q (q (w 0x1b6434b851f1646 0x1dc1aa426b8b82 0x19aa1aac40f0946 0x7ac0e28267049e) (w 0x62c02a42678b7a 0x252202ac33f0672 0x254c1ee86f30a9e 0x1541f283f9128a)) (q (w 0x32942ba85410356 0x93c33c8f0b0ce6 0x714164805b1a8a 0xb3477381ad1802) (w 0x18b434c82cf0596 0x147c1aa826b04ce 0x159459183330d2e 0x108a02ac5c10db2))) (q (q (w 0xe0c01a85a50f52 0x240448b894112e2 0xb40d5426792c6 0x9cc361426b983e) (w 0x170431685b903d6 0x32241fa42cb8db2 0xf1434b851f1286 0x1542c782cb0592)) (q (w 0xccc36c85651646 0x58412940558b82 0xd9c35989c51c7e 0x58615686d3181a) (w 0x361a129c6790795 0xb2625f85db00e2 0x25fa165cd8b1971 0xd243a242cd8192))))) (q (q (q (q (w 0x112c30f85e0859f 0xda60b3819e86ab 0x38d21e5c5830b16 0xa641f2c2c3015e) (w 0xb0a1faca93068a 0x35a42dd43f78cea 0x311c1df89ae87f3 0x144c54343fb880a)) (q (w 0x103e26a879c8813 0x32ba208c9ef0b75 0x134c62b441b8b9a 0xc041588e668853) (w 0x284c180c009000e 0x1be43b6442f8622 0x1f7c26687948867 0x1b3422780a711a6))) (q (q (w 0x20440048007005a 0x28045118c31085e 0x147c20d443b9972 0x39aa223cd310837) (w 0xc401584fb0836 0x10bc65c8a011446 0x1c21d8301061e 0x1454208441b8012)) (q (w 0xc465c8a010b82 0x34c2208c009000e 0x28045118c3100f2 0x234c2668d751972) (w 0x20d4208801b14ce 0x10bc40880bb0836 0x32e45008a231862 0x1b6421d8301061e)))) (q (q (q (w 0xc0626686f880f3 0x302430984af1b81 0x1fb440881d50b46 0x1e45db80551592) (w 0x1f0c50b8d7507ba 0x30c2208c7c90f5e 0x1f244f1841116aa 0x35d41ee854f09e2)) (q (w 0xa7c3564411899a 0x30c220dc079176e 0x1f7c20d842f994a 0x35d4208882b181e) (w 0x1ab2208c009000e 0x1543ef8c311a5e 0x1f74016801b000a 0x1c03c8d750822))) (q (q (w 0xccc41a44118012 0x1e45db829719a2 0x106c5588c308837 0x30c2208c6d90822) (w 0x31943ef8d6b02c2 0x20ac033883507e2 0x35d41ee8079176e 0x10442e087ed0b9e)) (q (w 0x1e66e48009000e 0x1e40b0c54f1741 0x170400d88d3099a 0x29c61840798822) (w 0xa5c44344118f3a 0x1e4223441b8b4a 0x2400380310056 0xc465c850e80f3))))))) (q (q (q (q (q (q (w 0x10ee28a8009000e 0x20d4016842911a5 0x234a214c2970876 0x30c2223c02d0f8a) (w 0x2eac51187df1566 0x1c5008cb9105a 0x3714240444f8012 0x1fdc581445d9516)) (q (w 0x34c406b803508ba 0x30c40938b6f1022 0x20d4367844f0852 0xf9a214c0790876) (w 0xbb40d282a306fe 0x1d643c081fd05d6 0xa846c043e783aa 0xbae17582ed0546))) (q (q (w 0xeb432a819118b1 0x1b0435e83770c26 0x1dfc3be87110f32 0x1414281856f05d6) (w 0x1f5c3c983e70e3a 0xb446984d30d9e 0x3421d8835050a 0x754003800900f2)) (q (w 0x7f2175c4290fda 0x7543bf8757037a 0xbb444a8b5085db 0x35c4088acb1862) (w 0xa1436781d505d6 0x10a43f6843b106a 0x1c0048079001a 0x1f7c24a8c3085d7)))) (q (q (q (w 0xbac4168bab1446 0x1c0048cb91402 0x20d401688d309a6 0x2dc458c42eb8876) (w 0x1f644f587831576 0x35c1f885050faa 0x17245db8d310fda 0x1a6c34b830f0ba6)) (q (w 0x20d401688d309a6 0xc6409142ed8876 0x32e415c82ed1022 0x48e00480070056) (w 0x48c61883150d35 0x2400382eb0fd2 0x12743e841238d9e 0x1fb41f883dd0b4a))) (q (q (w 0x32e45378bb713b6 0x11aa175c43b106a 0x2b043ef8d5d18f2 0xa8c0d680af0172) (w 0x45c57d87ef053e 0x35d458187c507ba 0x29bc5db80d705d6 0x1f5c0108cb91862)) (q (w 0x134c3678079001a 0x10ec41a802d11a6 0x148c4088009000e 0x1e6091851f1a62) (w 0x34c403c80a7088d 0x2400381230a3e 0x21e417c40799b92 0x32e4289850e822f))))) (q (q (q (q (w 0x48e00480070062 0x51402b83651791 0x1c618881f018e 0x45c12142eb8012) (w 0x90e6778dc8822f 0x1a0c4188a691975 0x3af41218c4b05db 0x372401688d300f2)) (q (w 0x1e45738ebc8487 0x1e4c106836085f3 0x54c34388310fae 0x75c173420d95e6) (w 0x1cb437289a716c6 0x340c048817b0e5e 0x1e2c1ea846d0a6e 0x75e2668a4709e2))) (q (q (w 0x8cc36589d90d69 0x20d21b2c3431b92 0x34c42b683d58246 0x8410683d903ae) (w 0x2400387d70f26 0x20bc4df82f90486 0x1a1c4188a4709e2 0x1e475e8af302a6)) (q (w 0x372401688d3099a 0x1c17c882b06ca 0x34c20a9c3210012 0x1cc409186eb07b2) (w 0x15b424b88351a06 0x2400387d70f26 0x372401688d3099a 0x96c1d98b628247)))) (q (q (q (w 0x1c14395870d1a06 0x8409181d71612 0x2400387d70f26 0x291c278878b0486) (w 0x372401688d3099a 0x2dcc21783228247 0x5dc09187a10506 0x54c1d483a7029a)) (q (w 0xbe441582430642 0x13345798009000e 0x2a4c6e4802d11a6 0x1bdc41789bf1062) (w 0x1e475e86871076 0x48c1c98cec8247 0xbe44158dc905be 0x472091c009000e))) (q (q (w 0x20ec18686f71b22 0x2bcc3438811015e 0xa04053834518da 0x48c4168bab0fbe) (w 0x24003802b1972 0x1e475e824303e6 0x372401688d3099a 0xb460388d28057)) (q (w 0x4766e480791d7a 0xe40ca81790215 0x1c8437d8135017e 0x2d8c37389cd0e5e) (w 0x14cc0a583b307ba 0x1e2c54584f10a6a 0x1a1c4188839148e 0x29c15182a115e6)))))) (q (q (q (q (q (w 0x1e4c0108321023a 0x13340f98009000e 0xac6e4802d11a6 0x472015c0791d7a) (w 0x1c01587df053e 0xb04418402b8012 0x29c1a28af30d0e 0x20b45d587df0502)) (q (w 0x1c3eb80210056 0x1e475e81f30012 0x372401688d3099a 0xa0405389a08057) (w 0x7cc0048007105a 0x234c26680791d7a 0xea2085cdc9005a 0x2ec2778f0d0372))) (q (q (w 0x20bc4df8b19151e 0x29c18e89d10e6e 0x20c4549883b0dee 0x1e475e810b0d0e) (w 0x1e4c3eb854d0486 0xac2a88009000e 0x4766e4802d11a6 0xf7406e83d51a61)) (q (w 0x47416284f50dde 0x1f5c01080a71632 0x13341218009000e 0xb4469802b0aa2) (w 0x20c45498a471b92 0x42c343882f137e 0x1f7a08ec0791d7a 0x30c435a83671a9a)))) (q (q (q (w 0x1e475e810b023a 0x20ac365854b099a 0xb4469802b0a9e 0xae6e48009000e) (w 0x1aca085c9bb1699 0x47636587e101e2 0x1b246cb8e3f1389 0x1e7414a8bfb0646)) (q (w 0x358c2cb85ff035a 0x1a1441b8711023a 0x1e475e802b1aea 0x240038411151e) (w 0xf5c09486a88247 0x153c1f68b2b09e2 0x1f5c3c980210362 0x35d44228a69148e))) (q (q (w 0x312c3ce8a8f0056 0x1c01688d30246 0x133454785970012 0x1e475e86891062) (w 0x866e4802d11a6 0x29a40168cbb11a5 0x3af46e486891062 0x29c603412380f2)) (q (w 0x365c2a58b0e814f 0x20ac36480a71862 0x1a244188a470246 0x1e475e8a371a62) (w 0xc401087ed1402 0xb44698009000e 0xbac1f140a79b92 0xb465c8377060a))))) (q (q (q (q (w 0x1fb45008dc910b6 0x2400380310042 0x48c0a78c4c8247 0x23946d4867b0832) (w 0x2e94309861708e2 0x1f5c3c982851682 0x20ec37b88370e22 0x165c0dd8b6d0b2a)) (q (w 0x3af43448831151e 0x17fc053800d00f2 0x1fb45008dc910b6 0x2400380310042) (w 0x23c2003c02b1aea 0x215a004c8ef166a 0x91402e800d82d6 0x1ad424382ad10c2))) (q (q (w 0x32010c3670d66 0x27c5d8400d80ae 0x3450d805d175e 0x1acc35a8487055a) (w 0x324010400d86ce 0x33fa006c6d5001a 0x1b02010c50b0a32 0x15a450d402b9c3a)) (q (w 0xe4400340318d6a 0xae418d869a80f3 0x1b5428f833701fe 0x6c1808958814f) (w 0x2b7434d831b0b92 0x3fc58189330862 0x14540fd4123937e 0x10c456e81fa8253)))) (q (q (q (w 0x2c0c4a289330246 0x26fc3b989e30572 0x45c3f88aef0eda 0x29c36a80310686) (w 0x23f45058912814f 0x296c240412392be 0x5ae63f800682a7 0xe3c1c8864b000d)) (q (w 0x18540d385e28373 0x27ac4188809139e 0x133466941a7906e 0x8361b4858283af) (w 0x24d2121c30917e5 0x23e212dc947053e 0xa064a589390862 0x2e92160c58d18e1))) (q (q (w 0x18bc00342eb88e6 0x153c4bd42f98c62 0xc8e2a7897e8603 0xb060f385c50581) (w 0xd4219bcd2712a9 0x1a8c4ce43518782 0x1c4037800686cb 0x284306406d80da)) (q (w 0x138c036406f872e 0x19f4542407189ca 0xda612781c48143 0x1c4c35884830c19) (w 0x14221e0c9d90b06 0x1b446a043d58816 0xe341c5800687b3 0xf9e54f86c107c7)))))))) (q (q (q (q (q (w 0xe6a208c3970d65 0x10a619f83390316 0x2512217c56700dd 0x10ee479800d13ba) (w 0x3314451804b085d 0x2e6431e84a5072e 0x3e429184b30d82 0x111e2e78315085f)) (q (w 0x113e38980f10061 0x36fc14b89f503bd 0x330412f445d8352 0x36fc15d845c84bf) (w 0x1c1466b874b0b32 0x6a42a6855104be 0x11762e9885c8353 0x1b2026c3850099))) (q (q (w 0x17e2234c4e109be 0x142c2878679094e 0x1c31e8c7f0d26 0xcfc214818b1532) (w 0x1a4c285446b8672 0xe6e03a839b18fe 0xe6c00380211769 0x1b472e809f0676)) (q (w 0xb6c234867f0b22 0xab4185846b1dce 0x3b9c0ae833e8043 0xab401082d505ae) (w 0xab40ae8e568043 0x17e423e84648677 0x19e426f84dd0be6 0x8a406484648737)))) (q (q (q (w 0x7141b4859100b6 0xcec16d839b0cfe 0x1dc116833904ee 0x11a433f405b855a) (w 0xab402d80210b1a 0xa7c6548ada8043 0x716156833e80b7 0x71c48c84931749)) (q (w 0x3bbc32742298c9a 0x147c34e422d8c36 0x221219dc5cb061e 0x18ac003433f8daa) (w 0x1b6462f43698c52 0xc140c480c68737 0x3c1a232c2b1140a 0x20bc232895504d6))) (q (q (w 0xb041cd899b0d12 0x102c2dc82f91626 0x17140f3858f0b76 0x2fdc6dd439b925e) (w 0x163c1cd83070556 0x26721cdc1e70b8a 0xb5c1a18ca517b2 0x2fdc4cd8db3013a)) (q (w 0xc1c54d8dbb00aa 0xe6c60e81e70b8a 0x10b4203866c813b 0x1c14581e30422) (w 0x79c2e285bd1b16 0xa340e482148423 0x39410884a3007e 0x370c6d985bd01e6))))) (q (q (q (w 0x2eec6d0818d17ee 0x19aa072c1e70b8a 0x171420382090dae 0xa2c6078398831b) (w 0x171417c818d0426 0x2be44ce803f03ce 0x394186830f1336 0x274497839b183a)) (q (w 0xe1c1fa8954831b 0x24bc3448831031a 0x274072830f1336 0x63633c839b183a) (w 0xb0c3b684cd1e0d 0x2aa414c834512fe 0xe1c0c580af12aa 0x339c4ce42099c6a))) (q (w 0x25542628ad90dae 0x824003828b070a 0x171433c818d1b16 0x266c49782c103ce) (w 0x307404e80e5061e 0x18d8736 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15089733908562725355524),(1,139101912670389),(2,139654688628923),(3,13825851550),(4,6863008534120521867288),(6,139104932552885),(7,7932955736791659724959),(8,369335305175900185),(12,1085498917742411936),(13,16711991515),(14,140754200355017),(15,23892836552),(16,616565171888968467605315977368),(18,22952984583),(21,1153061706232447158),(22,2089179),(23,5050891987919805101150849467662482),(24,140754468823228),(27,1513254010252525640),(28,145140367032329),(30,11275534473),(31,13423018121),(32,13423149193),(36,15089778950057228369924),(37,15906611389),(38,8670811988391068295322),(39,1630363545428959311),(40,140754200436937),(41,169328347734036),(42,136905372786869),(45,369329258264715302),(46,13691617436),(49,1396146124410331167),(50,14942214005766452543494),(51,1148557009912471767),(52,2793540),(53,1044962122311262374),(54,1589394),(55,594282856345789762916677230744),(56,1794259),(60,1148531167496429742),(61,202317723713581),(62,1477307135977652241),(66,1071984270166769859),(67,202317723713583),(68,140754603008175),(69,2292105426830165765949484571869188),(76,1153061709051257042),(77,126033542186047456325828627),(78,9372031483960523923625),(80,950360688592978072),(82,8634062630277010874515),(83,9335174026809078882329),(84,631421964071150938394578976878),(88,1387137824704372755),(90,7379454302948279828539),(95,10182836931263069331474),(97,1612428867082706982),(99,8633932013241554550938),(100,16711901371),(101,1153040265822855327),(103,9372067513309513326761),(112,10256777031044749778962),(113,9372067513309714907305),(114,596756921559801500884354351273),(115,136905372278937),(120,139103053521077),(123,309521583627809533846708338692),(124,139104932954293),(125,1657464312124285038),(126,28254912712),(133,4464575984433589985302),(134,8389042217),(135,17047437395),(137,75264192600717190279798952),(139,140754468823227),(142,140204713017525),(145,77380440014810462590140440),(147,140204444131481),(148,139104932921559),(150,8560329705973593170078),(156,1153052910743576736),(158,109963646017594),(161,139652339662868),(167,175926021586973),(169,5192891135043279829635732996538542),(172,15975294731985484988441),(173,76171108344370893684162709),(174,10403119253),(176,68725584314441),(177,13209021818475291271241),(181,1153061708111397022),(193,1044962122311262411),(194,60453153538853937527201817),(198,76775681916628801909350569),(204,1297054836638056472),(207,88521290514584),(211,1697919189107138595),(212,18481982309012965854044533054174720262398806954362470756564996),(213,14631485523),(215,17114734830),(217,579426366653460742300449161411),(220,77077581330124838779936937),(224,10773132750418941878306),(226,846779546430947482),(227,1657464316956573806),(228,12081004709),(231,1540281106178498585),(233,1612347497383321641),(235,68725651497010),(236,1531363525644550164),(239,10846928735012546469922),(240,10847144907794660253730),(241,72846340749794557503545480),(242,25570558152),(245,100067236446375),(246,126455515512999),(247,136902688022697),(248,1139547610627662010),(251,75264192600716639987114153),(252,136904768413849),(253,139104932921560),(255,162730741145638),(257,70730720777161780380655810),(258,1121523315238387919),(259,102765483893320848079618085),(261,3394592755719044743193),(262,9445705857618817564824),(263,60755311630180695435149465),(268,9187537021625664159913),(269,1153058409308160169),(276,1657464312124285007),(278,1657521483037859919),(279,12629004750035246486227045735955742724),(282,1342104578082299938),(286,1914088669464338473),(287,9187519004479382216873),(288,202324166189097),(289,7932955736241769693337),(293,9371909869727953256600),(294,76169189653278907144822936),(297,127558852763859),(298,139104932954299),(300,233653805047855),(301,963872587053187123),(302,1333126515751460872),(303,61151708623732727290889177053299605508),(307,5111697118910041441854961765466182),(309,1753171),(311,140203236221103),(314,12027664488512367419461),(316,3448905),(318,169328347815956),(320,93700237360177263883894871),(323,11216124826914795126824),(324,1121523314298626201),(327,77076621919280773914279994),(328,72544109294885952004866184),(329,60453153926215184473866293),(340,117570176023058208151322642),(346,9371846808337248354386),(347,881436279996918314391249747974),(351,169328347856925),(352,1085496718316200105),(356,8781695141208124833938),(357,72846303932862655343345815),(358,139654688366682),(359,14499483149046451929092),(360,136902688039081),(361,195717969240100),(364,69823804997469932564807875),(366,1139547609620758709),(368,127248814581935977250856985),(369,13134266443460293820422),(370,66526628167753),(373,1657386791521067049),(374,8389599323),(376,1121523315305283753),(377,963880283902787634),(378,75264192600716638376313001),(380,132507192058014),(384,1117012562744901725),(385,61662153604879651886669980),(398,11807303349947760787501),(399,188186834760201105790816354310),(401,139652607483997),(405,11584834533905645518874),(406,8389165115),(407,7379535397978947256340),(408,8671014676765800259753),(409,136905372795095),(410,31133049917338539434254361),(411,139650460000377),(413,1121523314298642601),(414,11364230279586041364582),(415,139104932520089),(422,169328750534685),(423,37782141902703201117184025),(424,9371765713300070260774),(426,1630361895893164111),(432,2515206976177037316018260806860804),(434,208924256993372),(436,132507192090782),(437,1153060609539662011),(441,981902379933450260),(449,138551887888453),(458,17047289925),(459,131957302050973),(461,9372031483961329246377),(463,17181958319),(464,31133049957880832020783129),(465,28715308981086772334297094),(472,12544920987185862819860),(474,68723436609562),(475,30830375736082308503060484),(476,68724980146226),(477,1121523864054480954),(478,8043744286523381202967),(480,9445872508400907493548),(481,963883583579685063),(483,8560329705973794463902),(484,940945655644488522878473805828),(485,1153040265822584984),(488,17115392654439977912792127198778753028),(489,77378926692718186487783449),(490,1040450275608510659),(492,17114734799),(493,2545889393294543290374),(496,574461911299320603914576052360),(497,140201558532283),(498,6247502151381164082083030060408882),(499,140754603008187),(501,27984846867),(502,186925366075412),(503,140204444549336),(507,1387154318989631508),(508,72241878051680066446213288),(509,70126220906306276448313480),(510,1153061707843035311),(516,127008023060630),(519,229254013411378),(520,9445872508402115510429),(521,3121225),(522,102266662002809),(523,1035945575865442498),(525,3210102802481504755737),(526,26296830071498064200409110),(527,628946084140046037994810695762),(528,77380587588830132409155764),(530,963872586918969395),(531,103373488145590321424834580),(532,76773726363573865208463530),(533,77380661344270783220236470),(535,42540468506039163475039975646254522549),(536,1396163717200535577),(537,20737310770),(538,117660227100730),(541,5132066184316406123316673551859767),(545,1071984270166810819),(547,5192928284428608791102720010789033),(551,140754468823221),(553,1932092074401251350),(558,139104932667561),(564,1761491),(573,93094151109853366242983991),(575,900828239852978331),(576,9445813948410941210784),(586,45083936596009),(588,138551887888505),(589,66526628208708),(590,3416132),(591,1540292101295194191),(601,17114833134),(604,54500619650197871383622213826284421126),(606,9408807852129016660127),(611,9298194951023394406487),(616,1396148323769294870),(620,15121652085187000624538223610226065412),(627,25502392349),(629,124835942739369821600792580),(630,175925887361063),(636,129207382008003),(639,1139543211373101216),(670,70125077028004430244774040),(685,307037240588836579333829165060),(689,9408920470160737034395),(690,1153058409375260853),(693,23019364444),(702,855784546662342809),(703,196823789396038),(704,108208158978402740492623910),(724,3416137),(730,77077544364569200979935353),(749,127008828154002),(759,131955422748872),(768,139104127639708),(770,1612350795918270511),(772,1053962723422429338),(773,563012083210911804),(784,1612347497383387183),(786,8744752085973725454484),(797,1135009366853320762),(804,77077654923438652522873004),(809,12617996332616565383199),(814,8892371085556134215816),(815,140203907686590),(827,28991701042),(851,1121525515335098537),(860,1139539913106489500),(863,1153061708514123951),(879,5503524884),(880,14499438098204019703812),(882,14647012050793696116740),(883,14794586003383372529668),(884,14942159955973048942596),(885,14794631044877875544068),(886,15089787958356128956422),(888,17114800191),(889,50583038361636),(890,1477228511432826888),(891,3547457),(892,27716632626),(895,3252489),(897,208915598630972),(898,14610163604140780027908),(899,14794640053176776130566),(900,14942204997467551956996),(901,124824616366432827151122451),(902,14351918195407746891782),(904,3481969),(905,1153060608600146101),(906,28454830130),(908,28253503538),(909,28723265586),(910,3514711),(911,3252501),(914,1053968770736341170),(915,1121499673590669476),(916,2793753),(921,3514715),(924,1139513522209980564),(927,14499375053308271304738),(928,3252517),(931,3186983),(935,3350823),(938,3449129),(939,3481897),(941,3547433),(942,3186987),(944,435579043755315770397467999636953747382290),(946,15495544278082228994074),(947,1387141674136035363),(948,3285297),(949,3383643),(952,3449141),(955,3547445),(956,131404995747998),(958,3449143),(961,3547447),(962,3383611),(963,3416379),(965,3416411),(966,1139540462862295221),(968,14905252970223303507998),(970,369327608594579481),(973,991268),(974,27985068082),(976,175926021562405),(977,3252551),(978,2679077),(979,562164749208782972361513193563889130848260),(982,3449161),(983,3481929),(984,3514697),(985,3187019),(994,6107504690),(995,3449173),(998,113262516822174),(999,1139515171880214682),(1001,3449175),(1009,1603318854296428565),(1010,25502392379),(1016,102266795630643),(1017,3449189),(1023,3449191),(1024,195726493040698),(1027,3383659),(1028,3416427),(1030,3481963),(1049,136352864600133),(1054,8523364143188296319128),(1055,13135396861812385611816),(1057,896358657364113138935675584546),(1058,23891124265),(1062,529889116310761553898064273463),(1064,140754200363209),(1065,3025536276505158893588),(1066,11437373172956055117849),(1069,1148547113099509926),(1070,139104932921545),(1073,837769598329626706),(1077,66528037683241),(1079,229258174283844),(1081,11806425146921314607145),(1082,970579147049783329211019296774),(1083,1351801),(1086,12101528030948740112409),(1088,169328750534697),(1090,140754199961753),(1092,14362288135),(1093,828761849185239188),(1094,68723436593193),(1102,68723436593172),(1108,1630365194696581194),(1110,7464768567526741854265060712742918),(1112,8338901217047823794363),(1114,4706088548777537578829441123369096),(1116,563012079788154921),(1117,274854729019061305799199555590),(1118,23891075107),(1120,170428262178838),(1124,6936791021115223081113),(1128,11806479219253901189161),(1131,69520023853918551547347096),(1134,968374537346662553),(1136,1148520721666203814),(1140,71939646596776409353797790),(1231,8523301092793580413097),(1232,8120844338),(1233,3121509),(1234,68725651423300),(1235,14462598659850004201478),(1236,1582191371073917402547305542893572),(1237,2089281327771555914135819929124868),(1238,15680867501711886876782),(1239,127008023134409),(1240,25502392373),(1242,2761003),(1244,66527836299302),(1246,2916517),(1247,3383607),(1248,1715919292287467542),(1250,139104396091548),(1252,8855491124149307170868),(1253,1121523864993964185),(1254,14351864145614343290884),(1256,14499483139698522718212),(1258,130307833176236),(1259,132507057873052),(1260,16980353196),(1261,1153058409308135593),(1263,11437445230550093021225),(1264,11437373172956055093273),(1265,3481957),(1269,3481959),(1270,846820508001854151458145681490),(1272,828762948898160661),(1275,140204713058511),(1276,1486237360290619461),(1281,140204444623086),(1282,1076469725167837367),(1285,1153058407294771353),(1286,13208377722364716834889),(1288,140754199945369),(1289,140204444156057),(1290,23891353636),(1291,3383655),(1292,25087129416567597488685062),(1294,1387177408666705956),(1296,136905372786904),(1297,1121496924677259414),(1298,68622936908952077930587387813089558532),(1299,22817759237),(1300,1540287703517159503),(1302,13209409044479287640143),(1303,3473529),(1304,544975691784421384),(1305,19931889700),(1306,169336870682629),(1308,26296424243129542303432723),(1309,3088753),(1310,8120729636),(1315,3416405),(1316,12617996332616565530703),(1318,9298239976027504738414),(1319,1540282755446251587),(1321,3514709),(1322,235850747641876),(1327,1044962122310926447),(1328,544969643463589910),(1329,4058747614811979849778),(1330,72544035516921255206125680),(1332,3416445),(1333,1153061708514517182),(1334,208915598639163),(1336,1531271706625613849),(1337,22817726469),(1341,8560262141533687939208),(1342,1121515067961417897),(1343,972895730502377651),(1344,2629753),(1349,3514649),(1350,1139547608412774581),(1351,3416421),(1352,118761685434451),(1353,3416373),(1354,1153058408301519029),(1355,1153058409979633880),(1358,8781695141208057897161),(1359,140754603008207),(1360,8781695141208057634985),(1362,6288116494234483329109414207963177),(1363,2916357),(1366,66527366266918),(1367,1121523865061089461),(1368,1153058409979224233),(1369,3959857193),(1370,120411020517526),(1371,712709),(1373,1612349146651091017),(1375,10920981438528873594905),(1376,3383639),(1377,28186746933),(1378,1387141674270367785),(1379,828762948696719399),(1381,1153058408301502617),(1382,1071983720074371111),(1383,66525956964381),(1384,8781708649256550088871),(1387,1896151796927103026),(1388,77380144830941916288123055),(1389,1396149973305188390),(1392,70126220762173494508462216),(1393,1153058407294886041),(1395,8389599324),(1396,23958888540),(1397,8389361732),(1398,8389361737),(1399,1387141674136125465),(1401,66526628167700),(1402,12618036868861838114889),(1403,103366957998188231062380569),(1405,5503483924),(1406,45084540575769),(1407,991300),(1408,991305),(1409,2916425),(1410,1531274456679751705),(1412,14315015698961427202052),(1413,8523251546600273944726),(1414,169328750534692),(1416,1441184320042999840),(1418,140754602647735),(1419,186923151409229),(1420,1396149973036736534),(1423,8120885298),(1424,186923151450132),(1425,1153058409375244457),(1426,23958888508),(1428,2089303612203088261587729672962052),(1429,2916429),(1432,17181958255),(1438,186923151450180),(1439,1153061708514156719),(1440,202317723713577),(1442,66526762426390),(1443,103372529342778940263686226),(1444,2793545),(1447,66526628208660),(1448,1396149973036736550),(1449,1333127614860410888),(1453,1414164371814653978),(1454,1612349146650828835),(1455,544986137950068761),(1457,126045163706887432245919748),(1458,1612349146650828841),(1459,1387137825643986969),(1460,140204713058535),(1461,1153058408234393753),(1462,23891189801),(1463,1153058409308422345),(1464,140754602025023),(1465,1387141674270367780),(1466,1612350796187099206),(1467,1387141674136125481),(1468,3858156880637229607472131650880588555304878084),(1469,124259512541362),(1470,107597386669564494705139740),(1471,563010433741979690),(1473,140754603040999),(1474,124258908299445),(1475,15121510078609214046209153087049875460),(1476,14610172612439680614406),(1478,855786745685713044),(1479,963880283500412980),(1485,68725651423305),(1486,68725651464265),(1487,140204444573927),(1488,6174687305),(1490,202317723467817),(1491,140204713124078),(1492,170428262178854),(1494,1387141674538803236),(1495,8744810636617776013466),(1496,9445872475962764271764),(1497,9445854494003337691289),(1501,8523251547150365376681),(1502,1121515067961319577),(1504,1139515171880214698),(1506,17114316911),(1507,140203505017022),(1509,17114800366),(1510,495452587819458601),(1511,71335294344894647226482863),(1515,25301065788),(1516,8389599292),(1517,66528037683280),(1518,1396176911071592495),(1519,130307832791211),(1520,9445872506752915439797),(1521,15385665521447409958971),(1522,8560329699926614810820),(1527,1441214007326769193),(1532,972895731106373785),(1533,1657386792460804137),(1534,1751945887061426180),(1535,229251731570724),(1537,186923084300365),(1538,109963242938420),(1539,8120918066),(1540,12101424440460393652249),(1541,10920801280799883444249),(1542,1153060609002799291),(1543,16980517051),(1545,188022797295638),(1546,1121523864993865881),(1547,136901614280841),(1548,1333126515751460900),(1550,139650997346483),(1552,140203705983159),(1553,1531268958182203412),(1554,153933574250504),(1555,1121523315305259177),(1556,8389599277),(1557,186923151171603),(1558,1121514518809600153),(1562,57495804275338517997267879484906291226),(1563,140203705950367),(1565,208915598368821),(1567,1540282755446284355),(1568,1153058408234295449),(1572,112162871140533),(1575,188022327492615),(1577,8855513644349823500479),(1579,45083533918249),(1582,107212853936277),(1583,1153058409979240617),(1585,1441214007326769199),(1589,544968543817842708),(1591,1558297154291458074),(1594,1387141674135920659),(1595,9187518980837935972488),(1596,1540278906216013846),(1597,131954214576300),(1598,1153061708111470767),(1601,1513254010252492869),(1602,229253677752355),(1603,208915598319661),(1604,124258908332213),(1605,5503483954),(1606,231452701024309),(1607,14020088490508136546308),(1608,963211045192985788600021024774),(1609,1441220603456757785),(1613,33618507613225017479224233736771504560341063434246),(1614,855784546662473897),(1615,1144014372991205501),(1618,16980517045),(1624,3210039746589029187609),(1625,3210102798083458220057),(1626,369327608728797206),(1627,15235383493),(1629,25502392411),(1630,1558314196654440474),(1632,23891189805),(1633,208915598639149),(1634,1153061703145193624),(1635,109409527980070),(1637,195726492991540),(1638,860289795624386715),(1641,68725651423282),(1642,1531274456344207389),(1643,170849024859902946555495235588),(1644,1399617497595567998504921670402052),(1645,4612077868981921660953),(1647,1121514518205628585),(1648,1414162722144378906),(1649,3210039746039273373721),(1650,25502392397),(1651,68727597391925),(1652,13578199816260813209647),(1653,6174728265),(1654,17114833086),(1656,1441185969645805593),(1657,1035952723227951303),(1658,27985141810),(1659,136904768676024),(1660,186922815692829),(1661,1531399801005391901),(1662,186922815856717),(1663,1035952722691031239),(1664,544983389171138582),(1667,140204713033918),(1668,6789217068525211025559),(1669,563016477431971865),(1670,45084876120089),(1671,17114800318),(1673,1135033564565127261),(1675,1139547611097014425),(1676,202317723590735),(1677,140204713058494),(1678,124834799207883084621340695),(1679,140204444418232),(1680,64987548177061670326337688),(1681,140754602746007),(1683,8389599291),(1685,860289795624386711),(1687,102266796671027),(1689,60480052453449),(1690,27985420347),(1692,136903627784390),(1694,77380107883402326869377224),(1695,209463139819588),(1696,140754603090127),(1699,11364338347277346578482),(1700,1441220607819104301),(1701,828761849185239061),(1702,66525956890679),(1703,229253677801527),(1704,837768495126519860),(1708,145655974592827369775372087065332959723524),(1712,136902687924377),(1719,1144042955796766823),(1721,1080995317913796767),(1724,77380661267709588615381144),(1729,17114734782),(1734,139101912670395),(1738,139650056806451),(1739,1153060609002799285),(1740,77380440014875341092094105),(1741,77380587503252942792122541),(1743,1612349146651091011),(1744,8523224525002509721750),(1746,66526292525078),(1747,9371819791138403156116),(1749,9408915964910835785879),(1750,9408879910273146044591),(1751,71939646596776409353871518),(1752,11275640989),(1753,127008827957394),(1754,139649251942449),(1755,8523368657784919146649),(1756,563012083210747945),(1757,1040435979809628329),(1758,8818584116956870533279),(1759,1541591888941272553707278082113540),(1760,77380144857964063808143528),(1761,1085498917339250839),(1765,1053963823470985419),(1766,127008023044242),(1773,1153061706769293465),(1774,13577938677308997992558),(1775,119988322832710093093519364),(1776,1531343734435446852),(1777,119988322814695694584037380),(1778,1144019320927740062),(1781,7969853728537095381128),(1783,76170812957749643903467588),(1792,195729982816380),(1793,45084540624951),(1800,136351924650042),(1803,1855516035516899364),(1806,113812272791734),(1808,1121514518205505689),(1809,6789226077373867524248),(1812,23891517517),(1814,93700606493219322716291184),(1819,824258248618221716),(1820,74962256064002689709572206),(1822,886441239310459122617369034876),(1825,138552827412563),(1827,7969961829224420679827),(1828,113262516879511),(1830,131402847690855),(1832,1135006073419169829),(1833,139654888915012),(1835,846779546229661850),(1839,1116992771199557683),(1840,1080963973643755579),(1841,846820507485345285507434299446),(1842,6937178365188342412731275467743314),(1844,846777347407683748),(1846,208924256993466),(1847,139650460467263),(1848,13020389527),(1851,102266662002749),(1873,76775423657685629755785329),(1874,14832697541),(1883,77380661375809176966316238),(1890,13134320486655822266374),(1895,563012082740985903),(1897,106664910069911),(1898,563012083210739753),(1903,10805797016),(1904,7969916788280345002120),(1905,1711554783766831133),(1906,118761685827607),(1907,11476992165),(1916,1153060607593382069),(1922,186926976696407),(1925,1076488967493869762),(1926,1297054836503805975),(1930,17047289977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475943 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132437c876d1a8d 0xf92104c3450532 0xd1414c86f90eda 0x84e29885e08423) (w 0x84c145c60912fd 0x1db44068785064e 0x8441f289910ee6 0x255414c83450412)) (q (w 0xf1c3098a050316 0x6342dd85b900d6 0xb040f385c506ee 0x274072830d125e) (w 0x1c6a0c5c39b183a 0x134c145418d88a6 0x6244b98d010992 0x16e41f482f901ea))) (q (q (w 0xc14066899b0b76 0x9ac68040f5983a 0x266c0798973019a 0x3bc6e185bd07d2) (w 0x39418780f51b66 0x62c18282c1013a 0x79c2e2839b183a 0xbdc3bc850e813b)) (q (w 0x14541c8869b0966 0x1762072c6cf0d82 0x54a077c565151a 0xe7c1f38a9f01ca) (w 0x3d600e8ced0a2a 0x316062830905ad 0xfba0a9c2af00d9 0x12c07c418b8a2a)))) (q (q (q (w 0x3ba104c7130062 0xdbc2084211888e 0xa2e1fc85b68427 0x14c13e822f058d) (w 0x1640b38d3c80a7 0x58448b40598902 0x19ca0b3c90b121e 0x159c02e82490aea)) (q (w 0x1ac4359816d0d2e 0x2ddc483416d8da6 0xb0c482422f9236 0x34bc19e822f13be) (w 0x926073853c845f 0x243213ecd9512a9 0x2752146c9211566 0xb060b686070bf6))) (q (q (w 0x280a17bc47b1261 0x271435a81650032 0x6636982c102da 0x5962cd8bad1809) (w 0xe9403f8cd71915 0x72c04a824904f6 0x1e0c3cc805b05d2 0x1c643c483270cee)) (q (w 0x246c57788ee812b 0x6b40d18237012a 0x278c192802502ca 0x1c6c38a87890e3a) (w 0x34bc51a82f70e32 0x145402884331cde 0x365c6978343028e 0x317c00c86971a2e))))) (q (q (q (q (w 0x1b4c16086b5181a 0x6aa00cc16d138a 0x5b42fd851503e2 0x1b4c34b82c1181a) (w 0x2b403640198032 0x2562c7812c804b 0x2b648482991209 0x27dc68d86bf00f1)) (q (w 0x145413582b502cb 0x365c29186d30636 0x1a5c34c80190582 0x6636980510da6) (w 0x5b648e81851211 0x61600c85c10035 0x247c4a284951215 0x248424a890c83e3))) (q (q (w 0x125448c4237928e 0x25fa124c92f12aa 0x43a13dc97309a6 0x6160c281ab00ce) (w 0x642e78c0f0491 0x4447c42c1830a 0xb02008c9251222 0x32940f842c1994a)) (q (w 0x642e681850b9e 0x298c19e41f1981e 0x184c37c82370eda 0x17042e78d2f1406) (w 0x19e03381850032 0x1afc32f89f700f1 0x6616080190da6 0x303c00c8ca500cd)))) (q (q (q (w 0x256a00cc2c103e2 0xa6438d40118022 0x6162258d5880cf 0x7c632380751079) (w 0x256211bc6c707cd 0x18fc00342c19606 0x1640cf430d8c7a 0x36e448240598902)) (q (w 0x1202193c9291aa2 0x16602c833d830e 0x83609c84a50419 0x17621b7c10d1339) (w 0x1b54094801901ea 0xf9613c8ac28737 0x24621fac99d12ca 0xcfc49e436f86de))) (q (q (w 0x1b3c4cb43f98032 0x168c3638b70880f 0x1dec3fe899713be 0x244c14b879d03aa) (w 0x1a208c0191252 0xc6410d442d871a 0x1cc2ed812c8437 0x4b625486471e16)) (q (w 0x80a219c40b0109 0x4b609684430592 0x80e016800505b9 0x1082164c58f00d9) (w 0xb400282030daa 0xe5464542038032 0x9ac4a1829f05bb 0x157c101444392aa)))))) (q (q (q (q (q (w 0x15dc12685428407 0x1410184e5055e 0x309c2e48b23005a 0x4b2126c3150036) (w 0x1504096c02d08ae 0x1542bb825300da 0x6c61385c91646 0x147c071424d849a)) (q (w 0x16ec0f381f084a7 0x17246e68433047e 0x1cc32341f18592 0x140178aa100ea) (w 0x6c16485c9005a 0x3a9423f8544805f 0x191c03a82d903ee 0x138c164802d000a))) (q (q (w 0x4b600d85c9025a 0x8fc0fbc3ff0885 0xbc00282c9025a 0xb400d806d03e2) (w 0x4b40fb8084825b 0x1b40f8802f0b92 0xbe01680050036 0x145455a82050149)) (q (w 0xbe01784e50036 0x390c496838315f9 0x132c57d40859202 0x22744a340a58176) (w 0xcbc1ee80bb014a 0x21449789030176 0x80c126802d000a 0x17240168253005e)))) (q (q (q (w 0x147c510402f8036 0x250a042c02f0036 0x26741ca8973069e 0x29649789551206) (w 0x31dc57082470391 0xfc052812d861e 0xb40028203010a 0x16126801b0b92)) (q (w 0x1401785c90665 0x148c17840058036 0x1600283190036 0x1672017c5c90259) (w 0x323449e4085964a 0x4b62348c2c814b 0x72616485ad1c8d 0x14740f8c4070d2d))) (q (q (w 0x253c559892883ef 0x265c36382371596 0x7dc2e489130a3a 0x28741f3894e846f) (w 0x6f45b687f90eee 0x265c28e8acb1252 0x26540fb85c91226 0x7de4cb86cf046e)) (q (w 0x26c442388850149 0x134c2918acb1252 0x25e436781f712da 0xa5c62b40a5805a) (w 0x8dc0938928846f 0xb44bc84d3127a 0x1b3c10d891312da 0xb7c1fc41f783ee))))) (q (q (q (q (w 0x296052899503ee 0xa5c0de86f91c2d 0x25e4269823683ef 0x2944cb421b86d6) (w 0x1b542928aca814b 0x24f410d8a64847f 0x1b54505812315c6 0x29407f823f1252)) (q (w 0x1042091c9950832 0x29941b58979099a 0x2944c18ae3127a 0x48c4b68e210572) (w 0x86e4ca86d5132a 0x86c49486d516d5 0x48e4ca812312da 0x2944cb812714c9))) (q (q (w 0x86c1888a128437 0x49c4cb421b932e 0x265c1c48d0e847f 0x2a4c562421b8436) (w 0x24a41ab8b510ef6 0x86c49e81d5047e 0x48c48980a51306 0x48e6b089970de2)) (q (w 0x29609180a50bb1 0x265c05283191425 0x1652052c52303e2 0x23a2091c6a309d2) (w 0x7c619880070c72 0x240c49780bb1139 0x147c53d421b92aa 0xe341c5816a847f)))) (q (q (q (w 0x251a126c6cf1a1e 0x24d44b88969109a 0xe440b5425392da 0x35c479416b98fa) (w 0x27b4731850315ea 0x15bc06f8c12855f 0x1b2c10684b28593 0x100428d850e85b3)) (q (w 0x2e005814485e3 0x1b2046c08d00d9 0x27c03641458566 0x28e051806c813f) (w 0x1b2055c0ab00d9 0x30403641418282 0x1b6079806c8183 0x90a079c99f0289))) (q (q (w 0xac402642438556 0x31615580c4809b 0x28e2071c02d01c5 0x11a428842b3852e) (w 0x3d600c80f48623 0x99a157c4fb055d 0x11c12f42679c86 0xcbe28b8bf884bf)) (q (w 0x1b02198c5ad19fd 0x2ffa199c6cb02d6 0x2dc162434f8cea 0x2e457942c5853a) (w 0x3ae075840886d7 0x171c20283fb0881 0xfe628c8a7d007a 0xbca1fdc469065d))))))) (q (q (q (q (q (q (w 0x3d675b80f5003a 0x6416f82970056 0xbce07c891d0d96 0x2db440082d11211) (w 0x251c58287c913c6 0x39644280e511e2 0x152c48e82f31262 0xb4636586b101f2)) (q (w 0x3962a586cb01c9 0x3940158d2f01e9 0x39600c86cb0572 0x1fdc4a38a531679) (w 0x2514400839b07ba 0x3d400e8eb681eb 0x1c9c037802b062a 0x93c072891d024e))) (q (q (w 0x152c4ea84870096 0x1be16880190d96 0x49c2418cc50b11 0x1bc21086b50006) (w 0x6436582d1072e 0xa3c360406f974e 0x2542072c3fd153e 0x218a07ac06f027a)) (q (w 0x152c579413d82ca 0x2ec435a80af099a 0x329453f83c106da 0x1b2c289802d1292) (w 0x1fc46ed88f0851f 0x10842a5879d16be 0xb44a484cd0d96 0xa3c48e86851062)))) (q (q (q (w 0xa3e037895101ea 0x13141c9818709fd 0xe7c289828f02ca 0x59607a86cb19da) (w 0x25443658ca50279 0x4f6016894909a6 0x194401b89b50469 0x202438883550bc6)) (q (w 0x20c441b81a708e2 0x2544708868517b6 0x252c4a6894f0c2a 0x1ec67d8dbe834f) (w 0x1c4437b87f10542 0x20ec2388a470f3a 0x38443cd8831106e 0xddc345886b17b6))) (q (q (w 0x1af436089310c26 0x1b2c43288c701ca 0x2544016894909a6 0xb44a481a7129e) (w 0x5944a3813d0832 0x3212037c06f01ea 0x2002072c1b7069e 0x254c4d888470fe6)) (q (w 0x282c18782f6827b 0x174c367851f0d3e 0x211c4848771027a 0x25541ab89b1021a) (w 0x2e8209ec2b912a6 0x153c4a28165899a 0x252400c8953034f 0x1b3c5d9428f8036))))) (q (q (q (q (w 0x2472147c28f05a3 0x1bc1998be1014e 0x23c40b2854b0d62 0x69c4a986c7051e) (w 0x29e00d8949128a 0x7dc48e80f10e25 0x24c42e983431212 0x1bc19986970062)) (q (w 0x252426686c70a3e 0xc7a078c0a70036 0x10ac0a78aa50546 0xc2c1bb85971262) (w 0x1fcc3be86f7024e 0x24741ef83d71a1e 0x2bac14288471096 0x253c351813d1212))) (q (q (w 0x1b3c34b80510ba6 0x29c46388970a3e 0x252407889530a9e 0x147c68f40f18036) (w 0x29e4aa80a701e2 0x141451480d50971 0xfc426987ab0fa2 0x3c60b58d0e81ab)) (q (w 0x153c4a4802d12a9 0x5960fd8953027b 0x1bc4aa416b8a3e 0x35c20e83430062) (w 0x5b418789311a5e 0x4f44a986d50d32 0x5ac4a284cb123a 0x4f60b2852311e2)))) (q (q (q (w 0x251c0b2c18b12a9 0xe6c4aa413d827a 0x2474086895302d7 0x4f42e385c91212) (w 0x34bc62b416d814e 0xa4c0868953067e 0x171c484816d086a 0x29c48e813d0b92)) (q (w 0x13d43948108821b 0x34606880b30213 0x1bd460484b5063d 0xd43ab87af157e) (w 0x25243898202827b 0x152c2ab854d12a6 0x225c63c831e82db 0x2afa0c5c947118e))) (q (q (w 0x4f43ea818b1466 0x231c44b810902aa 0xd40688055129e 0xf740538a1111e2) (w 0x4340b68947086a 0x222c437875281a3 0xaac51181cb0402 0x33406b89310616)) (q (w 0x2844478803501a2 0x24241428947086a 0x29c0868055129e 0x2b3421140d187ba) (w 0x1b3c4aa41098402 0x19fa068c94501a2 0x1c42c684f902a6 0x254c2a78949000a)))))) (q (q (q (q (q (w 0x152c06889db0daa 0x5aa002c0a7021a 0x3460538515184e 0x102c198815316f5) (w 0x252426e82050a12 0x59406889530a9e 0x29c08680050a2a 0x142e383ba800b)) (q (w 0x3cc10c4005814e 0x29c5cf80f481a3 0x148c0fd40f592aa 0x7ec28f80f4821b) (w 0x1fcc00e880081eb 0x255436786a3108e 0x3d44a98005014e 0x2e7c037863a81eb))) (q (q (w 0x171c4a283dd000a 0x164aa80a701ea 0x7e4155803f005d 0xbe2e482f501a2) (w 0x336200ec6d50039 0x29e59084f11856 0x34673881890015 0x142207ac40b0289)) (q (w 0xa843ce413d88d2 0xbec2c785be828b 0x14220aac51100da 0x98c2d041659a46) (w 0x10b4360416b8b4e 0x6262e48aa082db 0xfba0c5c3b70a0d 0xf9a0d3c51f0ba6)))) (q (q (q (w 0x2d246f041f78d9e 0x153c675420187ba 0x86605d88f6840b 0xa3e1ee8d3f0d51) (w 0x25e42a7820112bd 0x23ec57b893a8403 0x2ac392429392ba 0x153c55d896685e7)) (q (w 0x2e6c17ac6a11a26 0xcc665d896685ef 0x200c534871d055e 0x15aa1a7c2f70ffa) (w 0x255c4ac82af0a9e 0x352466b434f869e 0xa843e386f719f6 0x334c423884b0546))) (q (q (w 0x24cc2a786a3134a 0x21a4465889b12b2 0xe241bb826b005a 0xdb628f85151a1e) (w 0x1c4437b8cfb1159 0x2124425856f0f8e 0x1a8c4528975108e 0x2aec4c0439b941a)) (q (w 0x122c1b682f50736 0xddc1c48613069e 0x934016852304d6 0xe2c00386cf0d7a) (w 0x7dc28a8d0f071a 0xbdc4ab42f58a3e 0x184c135802d05ea 0x7dc28a86cf0d7a))))) (q (q (q (q (w 0x2aec4af42f58a3e 0x145417a896d1306 0x18cc30981f70a3e 0xe2c00386cf0d7a) (w 0x25b217acd0f071a 0x344c35142f79cca 0x14ac351436d8d42 0xe6e1f88505077a)) (q (w 0x22a41cd8cbb12b1 0xbdc1b688090526 0x29a438e833114d2 0xd3c17a87fd1006) (w 0x9ac28f8523005a 0x9341c481f70a2a 0x1b3c35e86330c26 0x343c1c6838b000e))) (q (q (w 0x248414b87c48527 0x259c49a8971001a 0xbd628a851f12ae 0x34cc57d80bb11f1) (w 0xf4c49942f787ba 0x152c5c782f711e6 0x9541cb8cc50b12 0xb417a84c7001a)) (q (w 0x1454135851f0a46 0x184c252838906ee 0x1c36786bd0c66 0xa4c687838d0716) (w 0x353a0fbc24d03ee 0x7dc002851504d6 0x2c0c49942558fa2 0x147c3e88a8f04aa)))) (q (q (q (w 0x108c08186de84ab 0xfc428285a90f56 0x40e49988ef07ba 0x10ec4d580b30761) (w 0xbbc48f8a5307e6 0x35c42a871b031a 0x21a44ac88f30ade 0x1ff403e8a2d02c6)) (q (w 0x343c1bb877b0f56 0x954081829f055e 0x1454291851f04d6 0x7dc002802d0d9e) (w 0x954081829f0f3a 0x147c13581f7000a 0xa02081c5150a46 0x24e414f879d0ef6))) (q (q (w 0x1413585230206 0x29b2081c51503ee 0x8141d141638a9e 0x14140bf807d02d6) (w 0x6361358c4f07e2 0x2e241f982211bbd 0x2dd430a8b7f19a6 0x2574767856f0a9e)) (q (w 0x257c43488cb12b2 0x9ac0168c4f031a 0x344c147418d8696 0x38f41a5818d12b6) (w 0xb43d587d10ffa 0x2a3c69a8e00831b 0x18543d34255800a 0x25644ad895d0a9e)))))))) (q (q (q (q (q (q (q (w 0x1f42ca83dd1136 0x21043f987c714e6 0x257a03ec7e5108e 0x38f403e898315ea) (w 0x1eac3e887fd031a 0x9ac0168d4104aa 0x145428f848b000a 0x1c36780f103ee)) (q (w 0x343c081838f0722 0x73c1e88b5280fb 0x22fc49180350846 0x1d6c476892910be) (w 0xa9c05687b10e3a 0x298c40188050532 0x42056c3f11576 0x3bc291851504d6))) (q (q (w 0x1b3c081807d0032 0xa643ca40118a3e 0x4405688f3123e 0x147c291802d01de) (w 0x7dc002851504d6 0x641c880070916 0x1b3c03e86bd0c26 0x466878103071e)) (q (w 0x247c14c83450415 0xbdc5c740ad91e6 0x10bc210854b015a 0x184c008830f0d32) (w 0x3c403e80190d7a 0x147c29186cf0206 0x7dc002851504d6 0x8741108b788023)))) (q (q (q (w 0x13cc27a852d0a5e 0x1dac5298b5b064a 0x2bbc3b687750f0a 0x248421280bb068a) (w 0x1f644f886d119e 0x1f42b280190421 0x148c47a80f112d6 0x147c4ab802d12ce)) (q (w 0xddc0fb80050022 0x1b3c28a826b1a1e 0x2b40b08970815b 0x259c28f895704d6) (w 0x2b628a8011005a 0x259c28f87c512ad 0x7dc056825b005a 0x19a008c5150022))) (q (q (w 0x19e05d83dd14aa 0x147c291800911e5 0x260fb851504d6 0x255c4b3807d12d5) (w 0x1f669780051966 0x24cc48d83dd19c5 0xb4004807d126a 0xddc28a826b0a3e)) (q (w 0x445cf80051a1e 0x1a03ec1f71a5e 0x1f41c78391153e 0x1f60088d0f0d9e) (w 0x8040f58a5f0169 0xa2c00283e904ce 0x387401683c700e6 0x28c6d88c5c815b))))) (q (q (q (q (w 0x28633f888b0142 0x16247528dcb0799 0x28433e81530366 0x2e7c28f8523005a) (w 0x44367807d13b6 0x3be68781870d2a 0x34d40b3879717dd 0x14133834b0402)) (q (w 0x1f3432185be8207 0x2b40778e1d0726 0x276c08183e91c3a 0x7dc008807d00aa) (w 0x147c1358d0f06ee 0xb436785150a46 0xe0c05a895e815b 0x278205acafb0dbe))) (q (q (w 0x2bc05a40ef853e 0x184c6668d2b004a 0x19ec2c786bd0112 0x145413580ad0cf2) (w 0x276c0fb80051a1e 0x1f402a851f0d9e 0x58c00240258022 0x1f1c4f188471c02)) (q (w 0x2bc1b983b10f92 0x9418582ab1116 0x7dc28a826b005a 0x1f428f86cf13b6) (w 0xa7c65940258022 0x153418f8abe8113 0x1ec43ad8de10dea 0x1fe405c80b314a6)))) (q (q (q (w 0x2c0c01a8afb0fee 0x224c49e890707ba 0x22449989371186 0xd0c4394089805a) (w 0x1bdc6f0854b0d6a 0x2c0c3fb87f914a6 0x24d4486896d07ba 0x24016808912ae)) (q (w 0x9402a826b0a3e 0x14008807d13b6 0x1454687837703ee 0xc2c21740098d9e) (w 0x1f402a86cf0aca 0x2600480250022 0xf0400e86030c89 0x6409386bd00b2))) (q (q (w 0x2454a802b01f2 0x25f2008c00d0d9e 0x27241934025911a 0x165c4d88e5080fb) (w 0x22637c87ef1082 0x2242698025121d 0x1f603e892c804b 0x3bc4754025804a)) (q (w 0x38b41d38285120e 0x211c425877d0dee 0x1a8412987e50696 0x262044c0050de2) (w 0x1a6a04cc6cf08d2 0x12ec09c83cb0222 0x2f2c00486cf00ea 0x2d613b8e48815b)))))) (q (q (q (q (q (w 0xa34012829900f9 0x2b405a86c0804b 0x387203ecbcb0d9e 0x146298025152a) (w 0x261c5e68916804b 0x39dc30540ad9282 0x2b40448a11014a 0xe4c0c3858b095e)) (q (w 0xb4002802501e2 0x343c13b80990c26 0x69c5b780511796 0x37ba012c6cf0012) (w 0x284421e83cf15d6 0x160c1e5811b0a96 0xe3425d81390956 0x184c01283890152))) (q (q (w 0x14434d8d0f1796 0x240d386cf16de 0x19fc14a8c8a804b 0x10f46cd8cb7079e) (w 0x160c08d89d90ace 0x1de413584bb0272 0xe241c68c530636 0x1a6c04c802d049a)) (q (w 0x69c3678b6f00a2 0x9dc01280110012 0xb62044cd0f1796 0x314c6b98e1d110a) (w 0x8ba054c0090d9e 0x1e7437c877b0eda 0x9ac08f80af1a5e 0xd0c0c3858b0872)))) (q (q (q (w 0x3c401883930636 0x9400880890152 0x1a6c0288b6f034e 0x26400486cf07de) (w 0x343c13b837700fa 0x153c49b40119796 0x16403a820c804b 0x240088bcb05a2)) (q (w 0x32c00340598d9e 0x9dc02c86330cc2 0x2436783ef0d82 0x1d419e40599796) (w 0x1904687800700fb 0x1b3c02c862d0c86 0x260088bcb0012 0x327a008c61d10e9))) (q (q (w 0x267400481f9182a 0x24ba02cc0090252 0x266004808987ea 0x22044aa83d51161) (w 0x6f450a87f90eee 0x244b2892f1232 0x145436a8c4108d2 0x26436a8bb30392)) (q (w 0x16628a846900b2 0x26744a188b91231 0x242e4812d0133 0x2b2c36a89cb014a) (w 0x296002851500b2 0xa7c4b287c512fd 0x29400d83fb1286 0x2baa052c009000a))))) (q (q (q (q (w 0xe544bf80a98a9e 0x1b5400480ad933a 0x32402c85151596 0x2644cb4059814a) (w 0x32e36583e6814b 0x2a82077c39d0d49 0x15bc5c440f18b96 0x172c57040f98ada)) (q (w 0x44626f8d388207 0x394a08dc6d5022d 0x35bc4c485c7072a 0xc2c6a54127932e) (w 0x4b612581430556 0x25fc42480c91cd9 0x2674581854f13c6 0x171c093813992ca))) (q (q (w 0x49e4cb8d6f1312 0x18540a9c0091311 0x244c841618b8e 0x244cb416182c2) (w 0x35ba0b0c16102c7 0x54e0b181530012 0x7920b3cd6f1311 0x5844bf8cbb0012)) (q (w 0x586004899d0012 0x49a0c3c237125d 0x61a093c161005a 0x43c4a18443001a) (w 0x4446d341618406 0xfa405781ad0686 0x2bec0028abf10e6 0xad401a800d0846)))) (q (q (q (w 0x1bdc0b080591206 0x1fdc3fc87b10eb6 0x80c08783951606 0x25942e48919024e) (w 0x250c4cb81670b8e 0xaac6a58afa8223 0x43c1ca82b50616 0x17242e38111067e)) (q (w 0x49c101899702ce 0x81c2cc41118012 0x2a72093ca8f148e 0x44409441138226) (w 0x267409c8aec82c3 0x33c089816112ca 0x4440a985150c26 0x44e0888cf70012))) (q (q (w 0x19ec17e824718f5 0x6240f3830f15c2 0x80c4ce413998ee 0x6e46dd4161805a) (w 0x62614b82dc830f 0x740b0827b125e 0x240898153133a 0x6340068442831b)) (q (w 0x26740a9801d0226 0xad20c6c2df0012 0x6344a185650272 0x43436a801d007e) (w 0x184c0b0899d04f6 0x44c00481530222 0x3f600480fc803b 0x211c07e833b06dd))))))) (q (q (q (q (q (q (w 0x244a186a11362 0x39b42a782cc81fb 0xfc09c812c831b 0x24bc0fc8aaf0a3e) (w 0x54c088861301fa 0x244a1801d0226 0x211c135871881fb 0x240a096c9b1052e)) (q (w 0x259417182891926 0x22dc2c7808d173a 0x4b4497897311ce 0x211c3f981530226) (w 0x3244bf854f050a 0x212c37b88d1000a 0x2400e80fd02c6 0x12bc0198444811b))) (q (q (w 0x195c5a983cf0a3e 0x245ce8aeb12ca 0x212438888470eaa 0x2342dc81cb050a) (w 0x14064897f0a9e 0x7407e897311a2 0x184c088816302a6 0x212c37b80090226)) (q (w 0x309c28f801e8067 0x1fcc0198919011b 0x3f4096892f108e 0x240a98113003a) (w 0x3f60c683648067 0x2400e86a10066 0xce35080fc803b 0x2d1c05d8565125d)))) (q (q (q (w 0x3784086852b1206 0x201c5608a530bc2 0x50c58187ef0fee 0x25fc00e8965072a) (w 0x25cc4c886d5021e 0x289207ec85d0252 0x884237844d0aa2 0x178c2f084f1043a)) (q (w 0x1fbc3fb880714a6 0x220c45b8b0307ba 0x436006800511ce 0x171c2e98a8d1d45) (w 0x2644006810d12ca 0x11342248052801b 0x1ddc05d85e1058a 0x1fbc3fc8903100e))) (q (q (w 0x107c5b681bd067e 0x171c2e989891232 0x26444738883116e 0x744cb800d125e) (w 0xcfc0c4894280a7 0x14c4b28d0d1206 0x265c00e800d125e 0x26744bf810f01fa)) (q (w 0x2592006c03302c2 0x25cc4c48a0d03de 0x211c3ff87f3011a 0xce4c8800d132e) (w 0x1fcc0198cdf003d 0xce18a800d108e 0x71a029cb41132d 0x2124388801d0066))))) (q (q (q (q (w 0x3584481401d801a 0x24bc4ce835705c2 0xdbc0068847003a 0xce4b2801d125e) (w 0xca046cb6d1231 0xce006884704f2 0x23207ec4130019 0xcc07e896508ba)) (q (w 0x211c3f9801d125e 0x1b64028400d801a 0xe1c1c28006803b 0x43c12440338672) (w 0x6408d800c80a3 0x171c0fd836e811b 0xfa44e040fd8a3e 0x26742a7828b06ca))) (q (q (w 0x13244a1897301ae 0x1464480c912fe 0xfe455789030132 0x342c6892f0512) (w 0x265c28f85c703f6 0x14200ec0fd003a 0xae41b7801b0236 0x21442e6800d003a)) (q (w 0x1bdc64982b680a3 0xf7c1eb82a30fe6 0x2bac66988471096 0x25fc087854f06ca) (w 0xa144ce88e7116e 0x265c6cc89030036 0x147c48c8a951286 0x24bc0068209003a)))) (q (q (q (w 0x14642885cd00a2 0x8941be812b0651 0x1ef43ae870d13a2 0x6c423880370f76) (w 0x165c42285950cae 0x186c3f987110f0a 0x3b3c42388491082 0x141a587e51daa)) (q (w 0xd6c1d74099850a 0x1ef438689d10326 0x187423880370f76 0x1bdc02986570452) (w 0x22dc424884b0e22 0x26744c488e71106 0x14e48c8997050a 0x11040108cf31169))) (q (q (w 0x1a4418b8c17047e 0x14c352834305aa 0x21142ca81ad079e 0x264156851f0b2e) (w 0x26744cb800d0bbe 0x220c47389190832 0x1b541b7892f116e 0x744c480510db2)) (q (w 0x206411483c8803b 0x744f18a8f1092 0x267448c84191106 0x14436c89970daa) (w 0x1a8406480ac803b 0xc8c5ce4021803a 0x163408440518192 0x184c2ec87550f5a)))))) (q (q (q (q (q (w 0x1f9476a8aaf108e 0x86c01a80a5050a 0x344b289191206 0xe5400286a10c9a) (w 0x7402c8515003a 0x56c71b40538c9a 0x21430981ad0e4e 0x2941a58ed5125e)) (q (w 0x16341ca800506de 0x153c4bf801b001a 0x840298973173a 0x1a8400e89651232) (w 0xaac05040858c9a 0x380c4a140998616 0x1634042821b0132 0x2e742a7897f0036))) (q (q (w 0xe54029897304d6 0x25940068021000a 0xcaa010c01d0c9a 0x3c341198149044a) (w 0x5a439a876306e2 0x64408f89cd0dd2 0x7441d280cd01ba 0x39bc4b984d1039a)) (q (w 0xcfc29180591286 0xb4c55f81fd1206 0x1d5c4df87850f2e 0x1dcc3b68a9313c6) (w 0x24bc14281bd1102 0xc410480050686 0x844ce86d50236 0x24640208883116e)))) (q (q (q (w 0x342ef801d12ca 0xe844a140218c9a 0x19d419a403192e6 0xc64a189730062) (w 0x844cb80550495 0x10600e85230a2a 0x291c50b816b01a9 0x239c45b8b050f86)) (q (w 0x26742a783f1006a 0x1bca01ac9970032 0xc2c46b8395035a 0x25fc2a78035125e) (w 0x1044c4801b0062 0x148c4b9826b1206 0x744b289190a2a 0x844cb8019133a))) (q (q (w 0x745d089648063 0x6c4bf854f021e 0x844cb8019133a 0x265c36c8031152e) (w 0x153c4bb401d8042 0xc65748b2a8043 0x17842f386190445 0x1c143b186e50766)) (q (w 0xa9437c40358e12 0x1a0c51d86568083 0xbe2c6802e80a7 0x15646f800911cd) (w 0x1662e780cf0d3d 0x216457887b1351 0x38a04cca691875 0x250a050c01b0b92))))) (q (q (q (q (w 0xc6418789030836 0x1b5405640a5803a 0x19c48140ad8036 0x8245d98955125e) (w 0x2b4102899d0236 0x6c087897f001a 0x15fc10a406792ca 0x1bcc3e181ad142e)) (q (w 0x24bc2a780a514e2 0x2ac44ce8903007e 0x6436c80e70b9e 0xe5400e83f100ce) (w 0x43c4bf898912ca 0x1b6402c40198036 0x34344814059803a 0x7418a8319125e))) (q (q (w 0x1454056869b12ca 0x6c087801912e6 0x309c1f2892e8033 0x7400c89650a46) (w 0x1441a889548037 0x145414889730396 0x1a9c2e48965184e 0x1934006802f1286)) (q (w 0x6c01f801d0032 0x1a62006c089133a 0x336c4b9401b8daa 0x24bc28a8943052e) (w 0x2ac402c809d1206 0x344cb86d901ce 0x17241ca801b133a 0x2552006c01d0032)))) (q (q (q (w 0xd5c1a2899d011a 0x250c14b89731962 0xc3c49789030a2a 0x3418a8319019e) (w 0x741ca80190b92 0x147c53e892e801b 0x240a00cc01d001a 0x1c0c42382e1177a)) (q (w 0x641ab80a112fe 0x147c00e845d133a 0x154c384400d801a 0x369200cc6a30aaa) (w 0x100409e401b87d2 0x20c02988da803b 0x360c473402f8102 0x20403f83ad06ee))) (q (q (w 0x2cfc319816c807f 0xfa028c6d1035e 0xbe02a802f1502 0x10a201fc557162d) (w 0x15603980750066 0x170c56c826914d5 0x19e1508de280b3 0x22bc01380291559)) (q (w 0x1d600488b6804f 0x22244574027804e 0x4f203fc4fb00ea 0x26ba040c4050a36) (w 0xf74518408388d2 0x8c01480831136 0x1d44578027114a 0x36ba011c07f113e))))))))) (q (q (q (q (q (q (q (q (w 0x16340f8402785f2 0x397c4a840298b96 0x1fe0178b0880eb 0x1c12044c02f13a1) (w 0xbc024408d805e 0x27601787088093 0x192050c02f0dd5 0x1c1a032c023005e)) (q (w 0x1bb2052c023005e 0x1c32056c023005e 0x2e22064c02f0046 0x269a067c023005e) (w 0x273206ac023005e 0x8c37240d78046 0x8c01784d881c7 0x3f601186e081cf))) (q (q (w 0x2084c0230dcd 0x8c37440018046 0x43e0118bfc821b 0x3242088c02f1651) (w 0xc7a089c02f0046 0x2d8a08dc023005e 0xbc1b0411f8046 0xbc0118c9a8253)) (q (w 0x8c0178b868257 0x4e60118a18825b 0x4f601780231d89 0xf6a0a1c02f0ab5) (w 0x13aa0a4c02f0046 0xbc04541538046 0x8c07b408b8046 0x8c45640f7805e)))) (q (q (q (w 0x5860178dbe82b7 0x58e011802f19ad 0x5a601780231175 0x5ae011802f0351) (w 0x97a0b6c02f059d 0x8c0c24189805e 0xbc0084185805e 0x8c05340118046)) (q (w 0xbc07c40a7805e 0x8c01a40f98046 0xbc0424035805e 0x660178018810b) (w 0x1fa011c02300cd 0x35c03f402f8192 0x63668e850480cf 0x33b431f863d0859))) (q (q (w 0x26e44c441938966 0x312472b41a79336 0x36e06d80d68353 0x1e20d7c9ad106d) (w 0x72c5d44079871e 0x87c10e81848367 0x285c560818c830b 0x24006418d8cea)) (q (w 0x6e65988b408013 0x71e004868312f5 0x170c31680591b81 0x854123821680b3) (w 0x79603c86c08393 0x3420f7c0d70e79 0x1243e041f182be 0x153459e41f7806e))))) (q (q (q (q (w 0x87403341f987be 0xa940fdc44d0892 0x201c37c85e10bc6 0x2440a5813483fb) (w 0x10342348154826b 0x3d4288415580f2 0x1c6de8469097a 0x3d632086431b56)) (q (w 0x3d607a81550d89 0x4960cd80e90249 0x222a0aac08f05d1 0xf0a100c58f0182) (w 0x1e843cd41838306 0x3241ac807e8407 0x302a102c4930d4a 0xa140cc820504c6))) (q (q (w 0x20dc3ab883114d2 0x2fc61141998d0a 0x18c33a82a3023e 0x1cdc38f8199032a) (w 0x21c41e48089011a 0x20c45348a470a9e 0x53c6a4882f137e 0x124c2398357075a)) (q (w 0xa141d38b41174a 0x20dc388883b0dee 0x2f1c010408d8d0a 0x186c30b8d130646) (w 0x2f1419140218d42 0x20dc3888b4106ee 0x30844a440bf8d0a 0x2d0430983230a9e)))) (q (q (q (w 0xe9c046834b004a 0x20ec38886f7017e 0x963428285106e 0x1fa046c1d514c1) (w 0xb1c14d80d706ba 0x2c605d8b670162 0x35a05fc2bb0f39 0x2fc1618c75034a)) (q (w 0x29a45498c8700fe 0x291c27985590aae 0x21c427a83d70176 0x2c205fc0bb148e) (w 0x155c43880bf07ae 0x13d454984f30ab2 0xeba058c0bb148e 0xea205dc3a702ea))) (q (q (w 0x20bc4df838100c6 0x25ea031c83b0dee 0xb9a05fc00917b2 0x246208fc1dd06fe) (w 0x7f20bac90f005a 0x1e420ccc79d054e 0x6045a2406580ca 0x25d20eac0df05d2)) (q (w 0x30c0eec989005a 0xc1c17e8bbb0396 0x2f6a061c2ad0712 0x1c4424f8d191492) (w 0x8164178ac1106e 0x4ac3a1883f03a9 0x30c4bf4207813a 0x25ec341883713d6)))))) (q (q (q (q (q (w 0x2fc1ab89230012 0x29a43f28949121e 0x244bd86831062 0x8260128ae68187) (w 0x30e004897b0186 0x8e1eb80230df1 0x82e68d89f700f1 0x38414387690e45)) (q (w 0x3c34084873a81c3 0x10c40d080dd029a 0x103c5d488c11622 0x21c44bf820b126e) (w 0x20ec37b882f137e 0xd1454982c3161a 0x20c404c897d0532 0x82c49b41099292))) (q (q (w 0x26437b897d1622 0x25ec34288311076 0x339c4be420d8012 0x846004897b0416) (w 0x7d4047810101c1 0x230418e83a709da 0x1bdc58682c31752 0x4240318a93137e)) (q (w 0x71c418882f1076 0x834108893706f2 0x25e41a282990642 0x185c5ed406392fe) (w 0x1cc405080a50962 0x24412b8761026e 0xc945ad81a302e2 0xc74586878710e2)))) (q (q (q (w 0xb0c0a68063074e 0xea414c88311526 0x25ec0e3883b0dee 0x25fa031c3450012) (w 0x18c047c37719da 0x71c418809912fa 0x2463658b1480c7 0x78204cc1f10671)) (q (w 0x1d3c17382eb117a 0x203c40a83810112 0x286674862302d2 0x38a4012c02502c1) (w 0x2a3c05082a10b2e 0x26fc41b87111062 0xd641ad8357105e 0x286573868b17ae))) (q (q (w 0x27e42f381a30445 0x11d403f875d0f66 0x1a8c2cb85950c32 0x22f415082e681c3) (w 0xd6407080a08203 0x21c46938bd706b6 0x20c44048a69151e 0x286004897b0d16)) (q (w 0x55c54780250b2d 0x26c4352835915ce 0x25ec345883114d2 0x38a4012c8710012) (w 0x1a2c4188a8f15ce 0x1aaa070c00912f6 0x4041bb839d0042 0x284249865701c2))))) (q (q (q (q (w 0x1c444188a69151e 0x1a2c41789bf106e 0x402010c00912f6 0x20c45348a8f01de) (w 0x25ec345882f137e 0x11cc01240a18012 0x1944050864f15ce 0x1a2c41b87110042)) (q (w 0x352010c00912f6 0x28bc4bd40258702 0x11c432b40a18012 0x2fc1ad839d0112) (w 0x6d417383810022 0x16542cb8b5d137e 0x27ac0ed82a1105e 0x38434289e30e22))) (q (q (w 0x25ec43880a10042 0x329449140218012 0xcc0f883408143 0x844be40bf8562) (w 0x1314368805881c3 0x1b2c54f81e480b3 0x252403180a081df 0x1f944a440a1981e)) (q (w 0x4de01089368213 0x2864be80a112f1 0x20c453480510211 0x25ec4bc80a10d0e) (w 0x14a050c97f0012 0x604609410999fa 0x30c09b417182fa 0x284047897d0187)))) (q (q (q (w 0x30e06180a0811f 0x1a1c41883df0939 0x29a09bc00912f6 0x21c46608143190a) (w 0x33ec54780c30356 0x20c4523883b0dee 0x25ec04789670d0e 0x165a053c1370012)) (q (w 0xc1c49b82070f42 0x29c491887103e6 0x26fc41b8711151e 0x20c45238cfb105e) (w 0x81441d86f7011e 0x259c05086830356 0x7da0bec00912f6 0x6d62cb8b030f42))) (q (q (w 0x1c445478871174a 0x20c45238cfb106e 0x81441d86f7011e 0x259c05086830356) (w 0x24da0f0c00912f6 0x50c1038b2113e2 0x5f42cb81ad0f42 0x33ec10281e1121e)) (q (w 0x248c04781ab10e2 0x291c54780c3014e 0x26fc41b87111062 0x1a0c41d86f7105e) (w 0x244bd89670142 0x2c044bd408f826e 0x23c04189590012 0x6540698106814f))))))) (q (q (q (q (q (q (w 0x308472688e08187 0x24dc4a4897f060e 0x20c453480210fca 0x25ec050897d0d0a) (w 0x8605389750012 0x352069c22b13b1 0x165c11681010e7e 0x30c3e783770406)) (q (w 0xc4c30288f702ba 0x39a416a80af126e 0x2a2c37b89bd0e72 0x2a3c38889eb137e) (w 0x20dc41788391076 0xab41b381c71062 0xae4004897b0142 0x29c4ba802103e6))) (q (q (w 0x1e8409c879c8043 0x2a3c4df86f70202 0x1e6c418882f1076 0x25ec1bc868b053e) (w 0x25240f982b90012 0x331c18840218042 0xaac7118d090396 0x24dc1fd8877060e)) (q (w 0x23c004897b0042 0x25d2010c0a712ea 0xccc077897717f6 0x28434288370e22) (w 0x244bd8021121e 0x82448740a792fe 0x25f4004897b0142 0x6e2053c021014e)))) (q (q (q (w 0x20dc38881018d96 0x8448780a10d0a 0x24dc070800912f6 0x864bf80a70142) (w 0x23dc10c83f70161 0x2444be835707f6 0x2a4c0318949011e 0x8449186851062)) (q (w 0x29e4bf800912f6 0x1b2c6bc85130581 0x2a3c07f8d0b12fa 0x25fc04786851062) (w 0x244bd80631292 0x844918937052e 0x1de47728b188163 0x33b42598d7306ee))) (q (q (w 0x23dc28b80e10326 0x193405389370162 0x23c342882f137e 0x248c031894912fe) (w 0x244bd80a10042 0x145c2348db68143 0x9bc04780b111ee 0x18c4a4897f0142)) (q (w 0x2c2a053c0211246 0x30841c485b51b56 0x25fc05080a70562 0x8449180631292) (w 0x86004897b011e 0x1f9a031c23b17b1 0xa74071408f814a 0x1e407682f08143))))) (q (q (q (q (w 0x31418140a78486 0x552001c2ab0006 0x186404340938126 0x10a425480328163) (w 0xce5e785f70be6 0x19e226844900cd 0x2542006c00d1335 0x1c643b24005800a)) (q (w 0x1922062c2990262 0x802070c05702be 0x6142f040ed8cf6 0xb401040ff8bc6) (w 0x4de14f8cb4820f 0x13c427980b902c5 0x8c402b80d08273 0x2471c40d1818e))) (q (q (w 0x2418089a482ab 0x556176815482fb 0x15c1848c5d1719 0x15c0aa8a4c80af) (w 0x8461086130c5a 0xe2415882ff005a 0x556260843e80af 0x244cc883302f9)) (q (w 0x1a145ec81ae82fb 0xc2401e815502fa 0x184c31685b106ea 0xd0c0af805d1842) (w 0xf1402b82310672 0xb406380ab077e 0xac41c482ff060a 0xe2418281ed0992)))) (q (q (q (w 0x16cc36240578562 0xc1402b867f03da 0x2a02bc2b10712 0x1442b182f301c2) (w 0xc1402b81e7018e 0x15e1c482b1005a 0x15c06380d10131 0x15e158802d0712)) (q (w 0xb405f82711841 0x1de02b80770712 0xd04179815f0015 0xc1413681e90672) (w 0xb402b807300ee 0x2662016c3890562 0x250202bc0090932 0x60c2db40779a9a))) (q (q (w 0x330c4d188448133 0x2fe00485d68157 0x2612063c0090bb9 0x2447f40d18012) (w 0x556004892a81c3 0x25820afc00912dd 0x244cc417d8012 0x61600489928307)) (q (w 0x26320d5c009127d 0x2443d41af8012 0x71e00489148373 0x2b5a0f0c0090db5) (w 0x2441941e58012 0x216004808483d3 0x69a03ac00900e9 0x31ec5dd40098012)))))) (q (q (q (q (q (w 0x79c07981030392 0x69e2a480208207 0x368408181e30595 0x82079c0f30b96) (w 0xec07941038a82 0xec290812503ce 0x61e2e5818681e7 0x32001c3090005)) (q (w 0x1a0c0c141c98d0a 0x5600a816083c7 0x60a00bc01702c5 0x1dc0c141618f36) (w 0x10e021818880ef 0x820b1c4dd0041 0x116c010407180e2 0x79e23180208313))) (q (q (w 0x820f6c4610041 0x157c01041f18aba 0x8062b0802083eb 0x8209fc13f0041) (w 0x504010413b8276 0x8262a180208283 0x2a010c5470041 0x32941e0400b8a52)) (q (w 0x10e0228042841b 0x84646e82730485 0x76289801d000d 0x16a10ac29910a5) (w 0x57c0d5800509a6 0x55420a892c80b7 0x8661058d2e842f 0xa8c04980d90135)))) (q (q (q (w 0x88c098837d09b6 0x1d7406480d703be 0x704226873d0e8e 0x17842f183551682) (w 0x1c4412c89bf0086 0x20bc0d08a8f1012 0x26e43cd8831106e 0x217c49489c90d0a)) (q (w 0x24e4938155124a 0x247204dc3210431 0x1e74049809b00a2 0x5543428831020e) (w 0x85a04dc107099a 0x41c049809b00a2 0x26e17681068127 0x24a0efc92d02aa))) (q (q (w 0x45e0ef86cb022e 0x34bc3ce84cd020d 0x20c40ef8333022e 0x24e04981550d0a) (w 0x24b208bc6cb1705 0x41c080815505da 0x55434188370e22 0x4ac610891a8203)) (q (w 0x1c444188a8f00be 0x17e41789bf106e 0x140c61f81791869 0x354327856f191e) (w 0x2243dc805f0c46 0x247410288130092 0x1f9400c85530aaa 0x45c4968ae71852))))) (q (q (q (q (w 0x167c42f85df0c6e 0x20c43c58a690126 0x20bc56088370e22 0x41c26981550d06) (w 0x140c52780da8033 0x1cf43a080c901f2 0x184c683405f89a6 0x1e8403d892d06ee)) (q (w 0x69402f81c100c6 0x1e6c4d082050162 0x217c00c892715fe 0x20bc56088370e22) (w 0x554341883b0dee 0x66080810709a6 0x2a3c04980831995 0x1a0c00c89211062))) (q (q (w 0x349c496401982aa 0x14448e815516d2 0x6604980191252 0xc247698da101d9) (w 0x360a031c58f0556 0x3b9a049c3d900f2 0x57416b82db060e 0x36e1b38bc10f9e)) (q (w 0x27a076c0710205 0x80402e409f8016 0x1040a9410183e2 0x4ae0a08208822f) (w 0x33b20efc51302f9 0x7d4076407980f2 0x7c60c4810281db 0x822100c1ed0205)))) (q (q (q (w 0x21210bc05d0276 0x17c206fc0df01ba 0x5060a081e70b22 0x5f20ebc54f03ad) (w 0x7ec2f142199742 0x920fdc1b90bc2 0x65c045402586fe 0x6060c086528437)) (q (w 0x142a10fc27d1341 0x2f7c02a416582ca 0x2e5d7800b00e6 0x86a02ace61129d) (w 0x1ce1d383a9032a 0xda20c7c387031d 0x17c20a0c141027e 0x2210dc59108b2))) (q (q (w 0x23c2b9422184c2 0x8961bd8c62811f 0x282114c13119c1 0x1c409540a18536) (w 0x5760ae8bae8257 0x40a06dc24301b5 0x8c60fa822f82c6 0xdaa119cf150019)) (q (w 0x5cc5a242378aa2 0x1ae2123c56f047f 0x8240c4813b1b1a 0x9260fa81630462) (w 0x3b4095c1e70255 0x22c32b40ed83ea 0x1334601424b806e 0x94e1fd8902849b)))))))) (q (q (q (q (q (q (w 0xca0d9c1b30b71 0xab41b3878d01a6 0x34e3dd824a8067 0x189400580c102b9) (w 0xd9c15689d903ea 0x2e9425785848017 0x45408c83131232 0x1c4439c82d502ba)) (q (w 0x1a0c3cd8837035a 0x2c1b382ad132e 0x3c12005c00d072e 0x6b44188739148e) (w 0x344b9879b0d06 0x2e005878d0a96 0x5c067817119f5 0x2861eb829d0142))) (q (q (w 0x2b0437b80b11342 0x6fc0db8a470e22 0x20dc417883b040a 0x2bfc342879b1062) (w 0x265c1358973125e 0x2c00688831322 0x36e15680da8017 0x9d401b87a30f7d)) (q (w 0x7043d28274822b 0x10c5a085a1045a 0x684547871113d6 0x2bfc0048831106e) (w 0x59c00686850f36 0x45208cc989132e 0x262432785a1045a 0x20c38889eb02ce)))) (q (q (q (w 0x1a1457f883707be 0x2c27d800d132e 0x702005c2330832 0x4560298ba50506) (w 0x45401b8617009d 0xf5c0a9873d0f76 0x202438885951656 0x20dc41782a5151e)) (q (w 0x1a0c3cd89a11062 0x26444cb826b12aa 0x106415c800d1106 0x87a027c00b0466) (w 0x2c027800d04d6 0x265c0418166809f 0x2d042e5891882a7 0x20dc257871117ca))) (q (q (w 0x4643428bdb079e 0x265c27d841915fe 0x52463541198572 0x24bc1a28aff0f36) (w 0x54c08c815d84fa 0x58c4d7411992aa 0x13c08c800c82a7 0x222005c2330016)) (q (w 0x165a027c0d51656 0x2d4409481198476 0xdfc13183a7029e 0xb24126816904fe) (w 0x177c350859f01da 0xb2407641678642 0xfac150818d0222 0x2b040068883163e))))) (q (q (q (q (w 0x59c4c4861d0343 0x26fc5238a8f1106 0x91c1d641679582 0x6f4094417182e2) (w 0x306467d8bef03fe 0x5c40b4826504c6 0x3c41268919050a 0x1a842cf858d01da)) (q (w 0xc8400688830bbe 0x26f473441b78c26 0x1f8c0ec41bd86ce 0x220c58f8c850142) (w 0x20c45238a8f04d6 0x20ec37b882f1582 0x28600689730d06 0x127c4188a8f1982))) (q (q (w 0x1a0c4178ac104d6 0x7d630e800d12e6 0x3240328cfb01a5 0x93448c828502e2) (w 0x7d449780ed037a 0x250c0db89890c3a 0x220c20c849f02ce 0x20c45238a8f04d6)) (q (w 0x2b0441b87570e22 0x1a0c41d86f7105e 0x59e190800d12e6 0x2c8401980bd125d) (w 0x16340a385510c02 0x8140ad403381da 0x3b41648033036f 0x20dc3888831148e)))) (q (q (q (w 0x265c341882f1582 0x18140d041f5801a 0x20c413581f51312 0x1a0c417883713d6) (w 0x265c0b3800d12e6 0x36d20d0c2330016 0x340b781710052 0x8cc0768033036e)) (q (w 0x20dc3888831148e 0x20ec37b882f1582 0xce00689970d06 0x6f449780870141) (w 0x27ac1358a2d1286 0x2a3c021882f1582 0x1a0c41b87111062 0x2407d800d12e6))) (q (q (w 0x59c0d080331312 0x1c44135800b0466 0x265c4b98683106e 0x80c0274033801a) (w 0x33ec14f81d517ba 0x344418e6f1286 0xa9c385408792aa 0xf7c00b8143025a)) (q (w 0x7645a7810507ae 0xb6c18480af1206 0xd0c0d681b105aa 0x306467d83ad03fe) (w 0xdec131825d044a 0x291c417826b1106 0x20ec37b88370eae 0x220449782ab050a)))))) (q (q (q (w 0x25cc34188311526 0x4240b640a1801a 0x5a431180bb101e 0x3c448c82850142) (w 0x177c350859f0b1a 0x1bdc4188a471106 0x9ac24f86131076 0x25cc341882f1582)) (q (w 0x115420b40a1801a 0x130410d8489087a 0x1484001803b0ace 0x3094300892f1206) (w 0xf7c0698147069a 0x1bfc01c8595079e 0x220c20c80cf0192 0x1c444188a93151e))) (q (w 0x184c41c8a8b106e 0x20bc560826b093e 0x187400689730d06 0x3b60f980a11312) (w 0x3ee1ef811700fd 0x416183812707ae 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1842008533760098308),(1,9334971336238478729369),(2,12483231802),(3,13825851550),(4,139653412667430),(5,139654957236458),(6,2080888),(7,7932955736791659724959),(8,1765473183786131486),(10,22971509232241996432949276),(11,310772565826306066),(12,17114234932),(13,109409527848982),(14,118210990293150),(15,23892836552),(16,990907380299677786),(17,15238798579020763422724),(18,215509514051639),(19,72846340961487381234901150),(20,1058472919515340958),(21,1153061706232447158),(22,1148556459149582519),(23,23576857594774246886965252),(24,8389361741),(25,1144053409680900283),(26,492747644817365372364481719842048137379844),(27,1513254010252525640),(28,145140367032329),(30,11275534473),(31,186925366001741),(32,227054654545955),(33,13578406981847363199015),(36,1842014031989407748),(37,15906611389),(38,1058448729051619482),(39,107597275844967269367250948),(40,17114734779),(41,66528037437488),(42,1080966177365033023),(43,16913072252),(44,1148550411634417832),(45,64684394357899189786492966),(46,13691617436),(47,6937309544818164998851397186502660),(49,1040456320774742169),(50,2877975834164675854366),(51,264946674236677399775751061508),(52,2793540),(53,1044962122311262374),(54,118210520604823),(55,1148557008905388090),(56,1728602),(57,792315780175081872368882360324),(58,102266796179507),(59,1135007169977663547),(60,140204712771767),(61,202317723713581),(62,9445813948410538483871),(63,1747438439814627332),(64,127008023060633),(65,15503909065),(66,36270652577777240387076114),(67,59157542624069324177610824982542868558),(68,1769956437951479812),(69,34155032438489284604035076),(70,4464575970687882436630),(71,427889248835059742),(72,140204712616119),(73,17114734775),(74,1044962120767660190),(76,71939646596776410226450632),(77,17113784441),(78,1823999633479925764),(79,711654513434599515),(80,42208120897702444663636394541591683131),(81,14161559701),(82,220457316237342),(83,9408807862024956977305),(84,8389353540),(85,68725651120169),(86,224855362748446),(88,202317723689007),(90,131405465510039),(93,175925887369247),(95,131957033582760),(96,106664775852181),(97,1261038134314082324),(98,27506087941517068296691743),(99,131957033337000),(100,213860246470686),(101,140204712976571),(103,217708537167902),(104,15436021862),(105,7870486084240794602875788242157572),(106,215509513912350),(107,1751936541212688388),(109,9335020879683073269941),(111,297131906443057227474093228055),(112,10201530392),(113,1787965338231652356),(114,27984830499),(115,225330175238654026754770034692),(117,1040449724912754841),(118,345768926393936332793500581570779353145374),(119,140204712976567),(120,8781690634857973473449),(121,8523301086746266378393),(122,140203236450487),(123,4612231010612987486212),(124,1783477685348655150),(125,1022563257974974159150628700164),(126,1769950939722170372),(127,896301837850667813106811633668),(128,14832468058),(129,120960373571674),(130,69294386368595812522151600336947871748),(131,2089050),(133,4464575984433589985302),(134,1823994135250616324),(135,213860581916676),(136,255041944849009797557095907332),(137,14352963048115160891414),(138,911212124963492766835068411938),(139,15238762550223543164932),(140,23891255341),(141,2804202359321729925138),(142,140204713017525),(143,1396172513025081391),(145,208931101057107),(146,7969822202789947973768),(147,15385413320422663536708),(148,307032101584111000490510352388),(149,1058466872335753306),(150,225328059175747842285173432324),(154,1270046982769172501),(155,45083936612374),(156,841827035033373928567769022468),(157,102814874558554),(158,195716626743314),(159,102815008776282),(160,8892393622245230207066),(162,229253677768739),(164,37936708231189),(167,175926021586973),(169,127008023060570),(170,12080578612),(172,15975294731985484988441),(173,911226631778166730256965419036),(174,1144016572014075963),(175,14362280022),(176,16912449572),(177,14430134362),(178,1153061706836664530),(180,4095654622004349616158),(181,275402997568442908734746769877891544437390669500268548),(186,11275026472),(190,13422755912),(192,1540278906819960863),(193,16912449656),(194,16107110512),(195,9408879919618994905257),(196,129206375243866),(197,465523227511552004791115300514372415275012),(198,15237474523479162675251),(199,6899906530270782898326),(201,140204713009339),(204,8458787376444604343399796638449668),(207,88521290514584),(211,115462278168666),(212,7527113854721564467354),(213,12214796342),(215,15704457322),(217,93700532715274969096347703),(218,881510025025483788559638036484),(220,983045),(224,10773132750418941878306),(226,846779546430947482),(227,11275272232),(228,3080446),(231,1540281106178498585),(233,1612347497383321641),(234,11437526309087281037343),(235,8389353522),(238,15435874394),(239,119311441002568),(240,141304291885296),(241,25234997372),(242,231461559926834),(243,129206240960602),(244,13422755909),(245,100067236446375),(246,129206509461594),(247,1319590976985120772),(248,1058466872805662810),(251,24483625881584896529629188),(252,186923084341325),(253,7342529415380741237228960869482514),(254,8376907545458906020191045066833924),(256,1058466872805679194),(257,175929981124653),(258,13909390029260159860815),(259,33618507613226347417131596413821273538129882742788),(260,120960373178458),(261,140204713058487),(262,1153060607324758188),(263,60755311630180695435149465),(264,968374537346736281),(265,9445872508402115453085),(266,369328158753071124),(267,8117513260516687315034),(268,109959216595026),(272,1144040756571791407),(274,1441214007192543279),(276,1414180314733256735),(278,1657521483037859919),(279,120960709115994),(280,139102650974298),(281,2080968),(282,1342104578082299938),(283,544985588194058265),(286,1914088669464338473),(287,544987237797077023),(288,202324166189097),(289,968378385771700377),(292,1139539912770936922),(294,22817759309),(297,139652406632472),(300,233653805047855),(309,1753171),(318,139650460450867),(340,117570176023058208151322642),(345,3210012724991399206931),(351,169328347856925),(356,1540281106178695199),(370,66526628167753),(374,8389599323),(390,140203773485214),(406,8389165115),(407,118211594346649),(409,140204713009335),(411,139650460000377),(422,169328750534685),(426,1630361895893164111),(449,138551887888453),(463,17181958319),(474,68723436609562),(476,68724980146226),(484,940945655644488522878473805828),(485,1153040265822584984),(496,574461911299320603914576052360),(497,140201558532283),(501,27984846867),(502,186925366075412),(516,127008023060630),(531,103373488145590321424834580),(536,1396163717200535577),(551,140754468823221),(589,66526628208708),(591,1540292101295194191),(601,17114833134),(627,25502392349),(702,855784546662342809),(704,108208158978402740492623910),(759,131955422748872),(770,1612350795918270511),(784,1612347497383387183),(786,8744752085973725454484),(814,8892371085556134215816),(879,5503524884),(891,3547457),(892,27716632626),(895,3252489),(904,3481969),(906,28454830130),(908,28253503538),(909,28723265586),(921,3514715),(924,1139513522209980564),(947,1387141674136035363),(949,3383643),(958,3449143),(962,3383611),(965,3416411),(973,991268),(974,27985068082),(976,175926021562405),(983,3481929),(994,6107504690),(995,3449173),(1001,3449175),(1010,25502392379),(1017,3449189),(1023,3449191),(1027,3383659),(1028,3416427),(1030,3481963),(1057,896358657364113138935675584546),(1058,23891124265),(1069,1148547113099509926),(1077,66528037683241),(1086,12101528030948740112409),(1120,170428262178838),(1124,6936791021115223081113),(1128,11806479219253901189161),(1134,968374537346662553),(1232,8120844338),(1246,2916517),(1247,3383607),(1259,132507057873052),(1260,16980353196),(1269,3481959),(1276,1486237360290619461),(1299,22817759237),(1300,1540287703517159503),(1302,13209409044479287640143),(1310,8120729636),(1315,3416405),(1332,3416445),(1349,3514649),(1351,3416421),(1352,118761685434451),(1353,3416373),(1363,2916357),(1371,712709),(1376,3383639),(1379,828762948696719399),(1383,66525956964381),(1384,8781708649256550088871),(1389,1396149973305188390),(1395,8389599324),(1397,8389361732),(1401,66526628167700),(1407,991300),(1409,2916425),(1423,8120885298),(1424,186923151450132),(1429,2916429),(1440,202317723713577),(1447,66526628208660),(1454,1612349146650828835),(1455,544986137950068761),(1458,1612349146650828841),(1460,140204713058535),(1465,1387141674270367780),(1470,107597386669564494705139740),(1474,124258908299445),(1485,68725651423305),(1486,68725651464265),(1488,6174687305),(1490,202317723467817),(1494,1387141674538803236),(1496,9445872475962764271764),(1504,1139515171880214698),(1507,140203505017022),(1516,8389599292),(1518,1396176911071592495),(1521,15385665521447409958971),(1527,1441214007326769193),(1533,1657386792460804137),(1539,8120918066),(1543,16980517051),(1552,140203705983159),(1554,153933574250504),(1556,8389599277),(1563,140203705950367),(1572,112162871140533),(1577,8855513644349823500479),(1582,107212853936277),(1591,1558297154291458074),(1601,1513254010252492869),(1605,5503483954),(1607,14020088490508136546308),(1614,855784546662473897),(1618,16980517045),(1629,25502392411),(1630,1558314196654440474),(1632,23891189805),(1634,1153061703145193624),(1642,1531274456344207389),(1650,25502392397),(1654,17114833086),(1656,1441185969645805593),(1658,27985141810),(1660,186922815692829),(1661,1531399801005391901),(1662,186922815856717),(1670,45084876120089),(1676,202317723590735),(1680,64987548177061670326337688),(1685,860289795624386711),(1721,1080995317913796767),(1743,1612349146651091011),(1750,9408879910273146044591),(1757,1040435979809628329),(1773,1153061706769293465),(1774,13577938677308997992558),(1778,1144019320927740062),(1781,7969853728537095381128),(1819,824258248618221716),(1847,139650460467263),(1895,563012082740985903),(1898,563012083210739753),(1903,10805797016),(1904,7969916788280345002120),(1905,1711554783766831133),(1916,1153060607593382069),(1930,17047289977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2475943 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x414084c27d163d 0x3b41be8cfb0406 0x291c417826b1106 0x1a0c41d86f71062) (w 0x3b64aa800d12e6 0x324027804701a5 0x5340a88b4e808f 0x8fa082c349075e)) (q (w 0x11c1be83ad02ee 0x3b448c8285020a 0x21c05089890c3a 0x220c1198419093e) (w 0x20c45238a8f04d6 0x2b044df88370e22 0x1a0c41d86f7105e 0x2554006899712e6))) (q (q (w 0xa7c0ea815a810f 0x34737894319f6 0xec77040a192aa 0x240c1f485210006) (w 0xe44c48c250b42 0x33c48c86ff1b76 0xf3c1bb837b050a 0x2b3c67d8105125e)) (q (w 0x3420c815b069a 0xc1c07d81268007 0x26246cf82030212 0x33ec43589190052) (w 0x284001816f06fa 0x291c13588830466 0x27ac38888311526 0x2a2c41789bf106e)))) (q (q (q (w 0x1a0c41d86f71072 0x2554006899712e6 0x8140058033010e 0x265c4b9868304d6) (w 0xe1400e4003801a 0xa019c0db070e 0x13da01cc2330106 0x15441eb85350296)) (q (w 0x44047804701fa 0x20c43c58a47151e 0x186c26688370e22 0xc4c06189028023) (w 0x26f439c82d5015e 0x20e45458831151e 0x5cc1d6408786ce 0x21c48c8285011a))) (q (q (w 0xa8449780110702 0x1e741f58295052e 0x220c41d86f71062 0x20dc4f58605099a) (w 0x92427d84190d0a 0x265c01c89891286 0x21e119800b0006 0x240c1b389bd1191)) (q (w 0xa5c0b58139125e 0x291c3ce83eb052a 0x220c41d86f713d6 0x20c45478043099a) (w 0x2d7448c88370e22 0x250c043800916ca 0x1a1441b89eb132e 0x262400580030492))))) (q (q (q (q (w 0x154409e40398072 0x94c2668a8f16be 0x1a14418879d053a 0xcc4978087899a) (w 0x2c00180390492 0x2a443ce40338466 0x3344aa829f1062 0x25544a188c10a26)) (q (w 0x1a1441789bf0066 0x1b201cc2330006 0x58c118850b03ce 0xd2400a859680db) (w 0x80c1d683a9050a 0x291c5478195049a 0x1a1441d86f71062 0x8441cc408d86fa))) (q (q (w 0x5bc04689030486 0x1e7449782a70022 0x20c427d80870082 0x25544418685105e) (w 0x106403684cd0c3a 0x262401989970a26 0x2c00180390106 0x2d040b5400b8466)) (q (w 0xa9c46e89030272 0x1334020879d04fa 0x20ec37b8a47105e 0x10c4f589551106) (w 0x20dc3888831151e 0x58c28440118396 0x242d083e90022 0xe404189890016)))) (q (q (q (w 0x27ac4cb85130066 0x8cc0018685106e 0x33f40fb4003801a 0x2e60780028013) (w 0x822008c13f0411 0x154466a40339dbe 0x330403f4039899a 0x1b60ae89548087)) (q (w 0x4b42a880f918dd 0x21e1eb801701c6 0xc0058ca500d9 0x19413282208007) (w 0x7f43f7400b8302 0x2e842ca82a70aa2 0x19626687c507ba 0x10a001c0030019))) (q (q (w 0x4d463740439656 0x28f2036c78b09e6 0xa7400b84f5057a 0x291c072810f0f3a) (w 0x10e54780431982 0x1b62668a4700d9 0x2f040e2838d013d 0x1ad44ec82450c4a)) (q (w 0x1b2c0838367055a 0x543cd408d823a 0xebc02a82850506 0x20ec02086f70752) (w 0x16240c88687105e 0x3be435a84830686 0xae42a585510a9a 0x84c046806f023a)))))) (q (q (q (q (q (w 0x41c2668ca50d96 0xdc08a40558006 0x1e6c08b873d0f76 0xf5c5f18d190082) (w 0x291c38884f1049a 0x20c441b882f0026 0x1334172868715e6 0x23403782b900aa)) (q (w 0x41c65286cb0426 0x124c328409f8006 0x35c14180d300a6 0x52c0998131025a) (w 0x13c41268c6f07ae 0x1e2c5f187110082 0x20dc4178013148e 0xb943438af31062))) (q (q (w 0x1bc04f8055099a 0x32943658213011a 0x38da009c003020e 0x1e6c05788fd035a) (w 0x154415384f30272 0x262c0cc879d008a 0x291c51384cd0082 0xf5c0f74055820e)) (q (w 0x26842ca81c1054e 0xae45a082830f36 0x19440838a27099a 0x291c388804100aa) (w 0x20c441b882f151e 0x184c08384cd0d06 0x23403780130966 0xc65286cb0426)))) (q (q (q (w 0x16242908cc48027 0x113c00940558b06 0x6d2009c0030d96 0x2c0c023406f86fe) (w 0x814045865700de 0x20c454784cd0592 0x20bc56088370e22 0x5a037c83b0dee)) (q (w 0x8c067408b87d6 0xd1c05d80d2813f 0xf5c00b80d70506 0xf82050c595002f) (w 0x172c189803b1bd6 0x314c075807c815f 0x93c01583931a42 0x8340b2808d04a2))) (q (q (w 0x33b435e839f0426 0xc3658ca5023a 0x30e365844e8177 0x84c04680af19d9) (w 0xc0618ca50d96 0x8740e040af8a42 0x16542f1859700be 0x28a4310861516ba)) (q (w 0xae40f980af01a2 0x202c3fe87d10372 0x1dec21880e10e32 0x5f40d580050f3a) (w 0x1d437c87ef1606 0x13343658213011a 0x6bc6528185020e 0x17e00980030186))))) (q (q (q (q (w 0x8f464580dd010d 0x2b6c09b81cd03a2 0x1ccc0fc805f038e 0x1c6c38a877b0f86) (w 0x1d41bc879d0df2 0x84c0d7808d000a 0x6e43658ca50186 0x6ac0018107099a)) (q (w 0x17e009815f0026 0x84c77c84c100a9 0x184c032817d0d96 0x24400281070966) (w 0x4c0dc80c3035e 0x156001805f194a 0x31742c980a31709 0x93c5d882d50612))) (q (q (w 0x84c02a89d90096 0x329408e80c301de 0x17c15580030d96 0x2e440380fe8097) (w 0x38458186df0fde 0x5bc204851702fa 0xe4c69580bb18a6 0x41c26681b90056)) (q (w 0x1af4309839f19da 0x23400281af0096 0x30c65286cb0426 0x86202ac0130006) (w 0xf2c2c485130a96 0x1e41c884a5033e 0x30c10980551bb6 0x1b2c6528ced0d7a)))) (q (q (q (w 0x12c0018107099a 0xa7409e40138026 0x291c26680390f3a 0x41c3448831151e) (w 0xc009804b8032 0x2f7424f802e80ab 0x2eb43b381fb037e 0x1db440680bd049a)) (q (w 0x8543bd87d10f86 0x1e7437c8715018a 0x6e40af805b0566 0x6bc0d58297099a) (w 0x145c070402f800a 0x10240be807d1a1a 0xe7c5b480b50726 0x141a2802f0d7a))) (q (q (w 0x33b4065802b06ee 0x41c26686cb0032 0xae02a80130006 0xbe0df835316e5) (w 0xb9c29c81db00cd 0x940bc80d902fe 0x1fc04481130192 0xe41268355005e)) (q (w 0x1db4399880d023e 0x1c6c38a877b0f86 0xac0688cf50df2 0x6ac14b84cd0372) (w 0x1540d780130032 0x4f2015c003020e 0x1db416182bf016e 0x1437c83450fde))))))) (q (q (q (q (q (q (w 0x6ac14b802b0326 0x15426680130032 0x3fa015c003020e 0x202c3e182290072) (w 0x6e40f286f90f12 0xf2a017c299099a 0x3842528d0d03be 0x4c00c8ddb00f2)) (q (w 0x35cc08384cd0d96 0xccc077820b0966 0x184c0d7802f0006 0x2442598333000a) (w 0x6408380550056 0x932001c0030026 0x1a009c3df00d2 0x661008209027e))) (q (q (w 0x2f64418835f0085 0x4ac081402b8d0e 0xe6001899c805f 0x24bc01c88830055) (w 0x131401985848057 0x502019c1630a26 0xc2021c13b13ae 0x12c01540318aae)) (q (w 0x5f45ce815e8057 0x41c2a780f101ea 0x41a025c0030306 0x524001818307da) (w 0x211c3f987c70b2e 0x153c0aa8aeb0d46 0x340018183020e 0xf8c5e3402b8056)))) (q (q (q (w 0xa41c68bc680ab 0x16e08c86a48053 0x69a02fc30d0d89 0xc4a9406583da) (w 0x1a6001891680cf 0x258a03cc00312e1 0xc4c3407d8006 0x2460018994811b)) (q (w 0x60a051c0031201 0xc4a040af8006 0x2de001898e816b 0x21fa05dc00303c1) (w 0xc0f140bd8006 0x3160018ddc8187 0x1602064c00302c1 0xc1c140cb8006))) (q (q (w 0xb6001802c81a7 0x1da02bc00300ad 0x5ec29940038006 0x66c074818e80ef) (w 0x7c2026c04d000e 0x58c19740d782c6 0x40406b821681b3 0x2d7411140d782c6)) (q (w 0x36e30a85e30c42 0xe206ec2b90055 0x81400440e3866e 0x3961be8cf08013) (w 0x38a074cedf0b11 0x29c01540eb8136 0x2d414f8c06814f 0x19c083809301db))))) (q (q (q (q (w 0x3b2077c0eb01c6 0x3ac0338107014e 0x34c2ca40ed81c6 0x3c63428831151e) (w 0x21a076c0eb01da 0x1141a48acf044a 0x10458f82a70142 0x2b0451484d303f2)) (q (w 0x291c3c587110dee 0x20dc417883b151e 0x41c20c80c31062 0x2340338091017a) (w 0x3b403c80ef01c6 0xc2456340a181d6 0x23400180cb0556 0xac083807909a6))) (q (q (w 0x1a34066883713d6 0x134c050807d0216 0x38c08380ed00f2 0xe075808d00ce) (w 0x4bc2a8834902b1 0x8b4153801680fb 0x4c020879d0b2a 0x41c266808d017a)) (q (w 0x27ac37b807d151e 0x20dc417883b0e22 0x41c20c86891062 0x3bc048806701c6) (w 0x3c407580030146 0x61c02c400381d6 0x320c57f40138056 0xdf41bd80ad0f82)))) (q (q (q (w 0x11c42ca40418926 0x124c020814f16fa 0x2440628285174a 0x2a3c38886f70026) (w 0x1a1441888371076 0xac20c818700d2 0x301c083401381e2 0x38c00980b5053e)) (q (w 0xe07580670006 0x48c00a81a50f39 0x2a3c018879b00b6 0x20c453486a302ae) (w 0x7cc06e8bd90d06 0x640c481a88027 0xe200cc0710042 0xe1c2be40218026))) (q (q (w 0xac2e18063004e 0x660218018804f 0x74c4fc81b11085 0xc844c885950f36) (w 0x20dc4f588090006 0x1a0c4188a8f108a 0x13403880648063 0x1ee43b180310086)) (q (w 0x2114024809d145a 0x25cc4c484e7007e 0x2b04553891904d6 0x2a3c5238a6913d6) (w 0x1a0c4188837105e 0xc01080d9004e 0xac1568018804f 0x21140a2808a8033)))))) (q (q (q (q (q (w 0x29a454785950246 0x24644a184e70063 0x9c343883114d2 0xe478a82ed0042) (w 0x8402880028043 0x9e189802a8043 0xaa01fc3090055 0x70c0154041860e)) (q (w 0x1361b1802a8093 0x70202cc2ad0055 0xaac015405b81ba 0x19606e82a880c7) (w 0x4a2033cc490055 0x3274015407d81ba 0x2762be802a8117 0xaa00ac0dd0029))) (q (q (w 0x30401540a1838a 0xae0c3802a815b 0x83a060c22d0791 0x5d2024c0270092) (w 0x1a2c41880490062 0x89c19c8de504d2 0x1284033805d000e 0x160c0ce85ef08ee)) (q (w 0x156411780110b0e 0xc28b80590a96 0x41c4a180bb02c6 0xbb4573802101b2) (w 0x16601089968093 0x2c7c00ac1a50029 0x81400585970406 0x2a3c26580030642)))) (q (q (q (w 0x20ec37b882f1582 0x33945ec8a4719f2 0x25cc341883114d2 0x1640f981070092) (w 0x3dc0ee400b820e 0x41c0058973156e 0x302005c2ed0092 0x1640ee81751606)) (q (w 0x2a3c534871113d6 0x2adc3418831106e 0x2c024810712e6 0x27402f400b85da) (w 0x3c5202ec02d0712 0x2c013810701e6 0x9e08380588017 0x2a3c38889bf040d))) (q (q (w 0x155c2ac8c29040a 0x2b9c4188837105e 0x25cc441826b0d06 0x41c02480271286) (w 0x323a005c00b03e6 0x8145478a691606 0x724142883100a6 0x5d44b9888304d6)) (q (w 0x2c0838049004e 0x17401c400b85da 0x2c0838038804f 0x2c01380028093) (w 0xb24088818c804f 0x181437c82a10546 0x27ac05a8091017a 0x1a144178ac1106e))))) (q (q (q (q (w 0x1e42698021004e 0x16a029c0490016 0x3f43a180250f42 0xfac1eb82a1021a) (w 0x8b42cb85950df2 0x20402b4025951e 0x2f42668025011a 0x20bc41880b50122)) (q (w 0x1bdc41b89eb0e22 0x2c01386851076 0x15e02481f30042 0x2dc2ca80b1013d) (w 0x1ba02cc091017a 0x16401480d3159e 0xe40fc82c9040a 0x1e402984d3011a))) (q (q (w 0x2f4001804900ae 0x291c54780b50122 0x2b0441b87111062 0x2c0138685105e) (w 0x53c03e40278042 0x2f4001832117de 0x2c0108091050a 0xddc422859508e2)) (q (w 0x184c00580390d8a 0x20dc3888ba5018a 0x1bdc01380690122 0x1a144188a8f1076) (w 0xba005c00b0042 0x58c35180218a96 0x1a144188a690006 0xc0388020804f)))) (q (q (q (w 0x2682010cae70a9e 0x56135879b002a 0xbe026822b0141 0xbb4001804301ae) (w 0x6401781008093 0x165a00cc0030086 0x2cc418811b151e 0x1a341ef83d70172)) (q (w 0x25cc2a7849b169e 0x2c00989191206 0x2e9200cc0490032 0x265c422887d0012) (w 0x132c77189191312 0x29a438887af154e 0x20c441b8a8f148e 0x4c01389730d06))) (q (q (w 0xbb400580191206 0x152c019801e8013 0x1a244188a8f15ce 0x109c06a40198016) (w 0x74c2778a2d0112 0x264413589730aae 0x24644c4890315fe 0x2b045458aa70032)) (q (w 0x20e40ab8a8f13d6 0xd644188837105e 0x2c3448ae717b2 0x9e17680090026) (w 0x26244cb8bfb1321 0x1a1441b87111232 0x26c0098009004e 0x54c1ac80148013)))))))) (q (q (q (q (q (q (w 0x2f640f9855702ae 0x1a0c4188a690d46 0x20c4547801f0012 0x25c00d40138d06) (w 0xf3c0d280650cba 0x9ac01889a10b2e 0xf448c89730b2a 0xc84009835900fe)) (q (w 0x2f642ab81570006 0x2a3c5538a690d46 0x2c00486831062 0x20c4547801f0032) (w 0x29a4351854f0d06 0x3a2009c6831062 0x25423340158176 0x17bc23b84a1086e))) (q (q (w 0x2ec08180150b0e 0x2c00882091dbe 0x4c03880030a96 0x20c453480210d46) (w 0x1a8c2a780090d06 0x26c341883114d2 0x144008c0390013 0x2407840138006)) (q (w 0x65c67c83ae802b 0x1f40ab81388033 0x80c03983eb0542 0x1b146108377016a) (w 0xc840b78061061a 0x9342668003017a 0x41c00580a3148e 0x1cc42a8806c8037)))) (q (q (q (w 0x2a3c052808f009e 0x11420c8046803f 0xc190801f002a 0x1c445478107017a) (w 0x20dc12c84fb1062 0x4400980910d06 0x27ac388822d0012 0x13344d0801b106e)) (q (w 0x20ec37b808d020e 0x4c04886831062 0x8da00ac0090022 0x1874023401f899a) (w 0x1e45148b0302b6 0x2a3c05e80150036 0x2b0441b8711148e 0x7c41d86f7105e))) (q (q (w 0x23408384cd1342 0x2c05186831062 0x2400880130122 0x2d45fd8024802b) (w 0x23400a80b7005a 0x41c26680bd0006 0x20c400980910022 0x20dc4f58711105e)) (q (w 0x24341883b0dee 0x1cc08c807c802b 0x2f41908bc706ee 0x2a3c001800b0146) (w 0x291c1268015003e 0x20ec37b81071062 0x24400580a30d06 0x6e00480110026))))) (q (q (q (q (w 0xc00d848b00a9 0xda00ac0150022 0x8e432886570c2e 0x8c15180350f7e) (w 0x2c0c4d080b5034a 0x2dc01680c90b2a 0xc190801f002a 0x4c04884cd017a)) (q (w 0x1c444048a8f105e 0x20c4523824d106e 0x2400580a30d06 0x2bc001c011020e) (w 0x2e00181b88013 0x32008c32d0011 0x5604980138006 0x6e00280750771))) (q (q (w 0x3200fc0030012 0x6a010c003020e 0x133400a801300a2 0x5600480030042) (w 0x6e00a80030309 0x3a012c38f0115 0x104031801d0722 0x11400b400f804a)) (q (w 0x1dac37b848b010e 0xf7c15382a50e22 0x210442580071d9e 0xd2c00883b91092) (w 0x14840028cbb024a 0x1064068805d0076 0x57c26980250082 0x2c0068107001e)))) (q (q (q (w 0x5e00480030036 0x28b40d280b30109 0x9642cb8b21039e 0x1fcc3e387d30ffe) (w 0x2bac423884907ae 0x3842a781d70d46 0x3c0af84d3002e 0xc006810701a2)) (q (w 0x1112007c0090036 0x21241e787110482 0xf42a786a315d6 0x3408380a70a26) (w 0x6c00781c7017e 0x5e00a80030012 0x21145d28471010d 0xa943f987110ed6))) (q (q (w 0x21244208ecf054e 0xd2c00883b9108e 0x34402e80050fca 0x57c269800f038e) (w 0xc0068107002e 0x46004801b0016 0x640e78a2d009d 0x1f4c3ff82590dee)) (q (w 0x212442587f30f8e 0x153c35180ab108e 0x57c269801101c2 0x3c0e38285002e) (w 0x6c006810701a2 0x3e00180090016 0xc00481e90151 0x34083800f0023)))))) (q (q (q (q (q (w 0x68c073400f8006 0x1e142cb822d064a 0x3b3c3f987ff0e22 0xee442388491082) (w 0x1f941a58379076a 0x6ac068800500ea 0x2c0068107001e 0x5e00180090036)) (q (w 0x153c26680771979 0x1ec06d40198012 0x21400c84510c2a 0x1dac3b187b9045a) (w 0x1ffc388880d04b2 0x2124420810d0002 0xa841eb83df108e 0x75c57586a30546))) (q (q (w 0x41c00b83210a9e 0x3c0d580d1001a 0x2c00180090036 0x5f2006c59f0003) (w 0x172c0d9400f9736 0x18dc2c6804b0356 0x3c00080030026 0x153c35188470efa)) (q (w 0x4c0838005099a 0x4c01480090006 0x13342a7800f0002 0x240018013020e) (w 0xbec0568120801f 0x117c1d5885b0322 0x1c1bb8403095a 0x148401f8dad178e)))) (q (q (q (w 0x18c00781c7050a 0xc0008637186e 0x8940b440078036 0x6ac00380e101ca) (w 0x2e9446884af0926 0x212442587110dee 0x177c3f2834b1daa 0x14009800f038e)) (q (w 0x24001801b001a 0x3d404c8ad0800f 0x212c37b88d10356 0x1c06385b90fca) (w 0x3c0e3858d000a 0xc00080130c6e 0x1e00a801b0012 0x5e0008bc70025))) (q (q (w 0x1c1c4838b03d5 0x76009800f002e 0x216c0358403018d 0x1c00b83e3003a) (w 0x54007858d0026 0xc0d740078002 0x20c000400f800e 0x211c3f98b0302fa)) (q (w 0x24001854f0d46 0x6ec0e340158042 0x1d4153802b010e 0x8400181a5000a) (w 0x5e00980010016 0x33c07c818b0031 0x6ac01182a301be 0x540af8017005a))))) (q (q (q (w 0x186430b81d7034a 0x21043b587d3099a 0x165c5958b0302fa 0xf5c35188470fe6) (w 0x2c006854f15d6 0x1c00980030042 0x36007801b0012 0x3b540e3802b003d)) (q (w 0x57c269800d000a 0xc0098001002a 0x6010801b0012 0x8d40d580230ebd) (w 0x68c0008321005a 0x20342cb86510bc6 0x212442087f30e22 0x153c3518aeb108e))) (q (w 0x540af84d3001a 0x1c00980030016 0x84004800f0036 0x210022) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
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
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h32 h42 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h81 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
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
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2475943 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3789,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z976 u28 28) u52 52),Z1777,Z2787⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3936,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1174 32),(R u70 Z1946 70),Z3052⟩,⟨⟨Z528,Z4030,Z528,Z528⟩,(R Z1372 u123 123),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨⟨(R u7 Z706 7),Z4153,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1540 32),(R u112 Z2481 112),Z3578⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,Z1022,(R (R Z1820 u44 44) u52 52),Z2819⟩,⟨⟨(R u65 Z402 65),Z3960,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u57 Z1231 57),(R u71 Z1988 71),Z3158⟩,⟨⟨Z576,Z4053,Z576,Z576⟩,Z1428,(R u112 Z2267 112),Z3417⟩,⟨(R u1 Z795 1),(R u32 Z1595 32),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨Z190,Z3873,Z190,Z190⟩,(R u70 Z1089 70),Z1849,Z2849⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,(R (R Z1291 u28 28) u58 58),(R u112 Z2048 112),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R Z1480 u125 125),(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨Z866,(R u65 Z1676 65),Z2678,Z3696⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3908,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u7 Z1127 7),Z1892,Z2891⟩,⟨⟨Z496,Z4010,Z496,Z496⟩,Z1333,(R u121 Z2106 121),Z3319⟩,⟨⟨(R u70 Z668 70),Z4110,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1506,(R u112 Z2359 112),Z3522⟩,⟨Z921,(R Z1742 u114 114),(R (R (R Z2721 u49 49) u54 54) u61 61),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3803,(R u65 Z27 65),(R u65 Z27 65)⟩,Z988,Z1784,(R Z2800 u114 114)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3941,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1193,Z1952,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z4034,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1404,(R (R Z2217 u111 111) u123 123),Z3378⟩,⟨⟨(R u71 Z723 71),(R Z4157 u63 63),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1573,(R u112 (R Z2485 u111 111) 112),Z3593⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1034,Z1828,Z2835⟩,⟨⟨(R u65 Z411 65),Z3970,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1237,(R u71 Z2000 71),(R (R (R Z3183 u54 54) u58 58) u61 61)⟩,⟨⟨Z580,Z4059,Z580,Z580⟩,(R Z1452 u61 61),Z2276,Z3439⟩,⟨(R u1 Z806 1),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2619 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3877,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1097 70),Z1860,Z2857⟩,⟨⟨(R Z472 u106 106),Z3988,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1296,Z2064,Z3292⟩,⟨⟨(R u6 Z635 6),Z4081,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1484 32),(R (R Z2328 u111 111) u125 125),Z3500⟩,⟨(R (R Z896 u81 81) u114 114),(R u65 Z1684 65),Z2682,Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3915,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R Z1902 u69 69),Z2906⟩,⟨⟨Z506,(R Z4014 u63 63),Z506,Z506⟩,(R (R Z1345 u28 28) u59 59),(R u42 Z2122 42),Z3325⟩,⟨⟨(R u70 Z676 70),Z4126,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1516,(R u112 Z2371 112),Z3548⟩,⟨Z942,Z1746,Z2729,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3823,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,Z1795,(R Z2805 u114 114)⟩,⟨⟨(R u1 Z373 1),Z3948,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1213 u96 96),(R u7 Z1967 7),Z3096⟩,⟨⟨Z559,Z4042,Z559,Z559⟩,Z1411,(R (R Z2222 u111 111) u123 123),Z3385⟩,⟨⟨Z739,(R Z4161 u63 63),Z739,Z739⟩,Z1579,(R u121 Z2531 121),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1053 u69 69) u81 81),Z1835,Z2839⟩,⟨⟨Z424,Z3974,Z424,Z424⟩,(R u121 Z1255 121),Z2014,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z596,Z4063,Z596,Z596⟩,Z1460,Z2294,Z3446⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),Z2627,Z3658⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3897,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1103 70),(R Z1875 u5 5),(R (R (R Z2881 u52 52) u54 54) u64 64)⟩,⟨⟨Z478,Z3996,Z478,Z478⟩,Z1312,(R u57 (R u42 Z2074 42) 57),(R u112 Z3298 112)⟩,⟨⟨(R u6 Z648 6),Z4087,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,(R u42 Z2336 42),Z3508⟩,⟨Z903,(R u42 Z1695 42),Z2692,Z3718⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3921,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u6 Z1918 6),Z2910⟩,⟨⟨Z513,Z4018,Z513,Z513⟩,Z1349,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3333⟩,⟨⟨(R u7 Z688 7),Z4130,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1528 u96 96),(R (R Z2406 u48 48) u63 63),Z3566⟩,⟨(R Z950 u81 81),Z1754,(R Z2747 u125 125),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3827,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,Z1799,Z2810⟩,⟨⟨(R u1 Z386 1),Z3952,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u57 Z1223 57),(R u7 Z1974 7),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z569,(R Z4047 u63 63),Z569,Z569⟩,Z1421,Z2257,Z3401⟩,⟨⟨(R Z761 u48 48),Z4165,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1584 u96 96),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨Z164,Z3863,Z164,Z164⟩,(R u6 Z1069 6),Z1844,Z2844⟩,⟨⟨(R u42 Z434 42),(R Z3978 u63 63),(R u42 Z434 42),(R u42 Z434 42)⟩,Z1269,(R Z2035 u48 48),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z610,Z4071,Z610,Z610⟩,(R Z1476 u125 125),(R Z2302 u61 61),Z3471⟩,⟨Z856,(R u1 Z1655 1),(R Z2642 u123 123),Z3670⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3902,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1116 7),Z1884,Z2886⟩,⟨⟨Z486,Z4006,Z486,Z486⟩,(R Z1319 u122 122),(R u57 Z2081 57),(R u112 Z3307 112)⟩,⟨⟨Z656,Z4104,Z656,Z656⟩,(R u32 Z1496 32),(R u42 Z2348 42),Z3514⟩,⟨Z911,(R u42 Z1704 42),(R Z2696 u114 114),Z3724⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3932,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u70 Z1938 70),(R u121 Z2942 121)⟩,⟨⟨Z522,Z4026,Z522,Z522⟩,Z1360,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3341⟩,⟨⟨(R u7 Z697 7),Z4136,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1535 32),(R u112 Z2474 112),Z3572⟩,⟨Z957,Z1769,(R Z2752 u125 125),Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z977 u28 28) u52 52),Z1778,Z2788⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3937 u63 63),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1178 32),(R u70 Z1947 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z529,(R Z4031 u63 63),Z529,Z529⟩,(R Z1373 u123 123),(R (R Z2193 u44 44) u59 59),Z3373⟩,⟨⟨(R u71 Z714 71),Z4154,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1560 u63 63),(R u112 (R Z2482 u111 111) 112),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1025 u5 5),(R (R Z1823 u44 44) u52 52),(R Z2832 u63 63)⟩,⟨⟨(R u65 Z403 65),Z3962,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u57 Z1232 57),(R u71 Z1991 71),(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z577,Z4054,Z577,Z577⟩,Z1433,(R u112 Z2268 112),Z3427⟩,⟨(R u1 Z798 1),(R u32 Z1601 32),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3874,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1091 70),Z1850,Z2850⟩,⟨⟨Z453,Z3985,Z453,Z453⟩,(R (R Z1292 u28 28) u58 58),(R u112 Z2051 112),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R Z627 u69 69),(R Z4076 u63 63),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨Z882,(R u65 Z1679 65),Z2679,Z3707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3910,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1129 7),Z1895,Z2896⟩,⟨⟨Z501,Z4011,Z501,Z501⟩,Z1336,(R u121 Z2107 121),Z3320⟩,⟨⟨(R u70 Z670 70),Z4111,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1512,Z2363,Z3524⟩,⟨Z929,(R (R Z1743 u106 106) u114 114),(R (R (R Z2722 u49 49) u54 54) u61 61),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3805,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,Z1786,(R Z2801 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3942,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1196,Z1958,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z4036,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1405,(R (R Z2219 u111 111) u123 123),Z3380⟩,⟨⟨(R u71 Z726 71),Z4158,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1575,(R u112 (R Z2486 u111 111) 112),Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1039,Z1831,Z2836⟩,⟨⟨(R u65 Z412 65),Z3971,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u121 Z1246 121),(R u71 Z2003 71),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z583,Z4060,Z583,Z583⟩,(R Z1454 u61 61),Z2278,Z3441⟩,⟨(R u1 Z809 1),(R (R u32 Z1611 32) u64 64),(R (R Z2620 u49 49) u59 59),Z3653⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3879,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1099 70),Z1866,Z2858⟩,⟨⟨(R Z473 u106 106),Z3991,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1297,(R u57 (R u42 Z2067 42) 57),(R u112 Z3293 112)⟩,⟨⟨(R u6 Z638 6),Z4084,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u32 Z1485 32),Z2329,Z3501⟩,⟨Z898,(R u65 Z1685 65),Z2683,Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3916,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),Z1905,Z2907⟩,⟨⟨Z507,Z4015,Z507,Z507⟩,(R (R Z1346 u28 28) u59 59),(R u42 Z2124 42),Z3327⟩,⟨⟨(R u70 Z677 70),Z4127,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1517,(R Z2380 u106 106),Z3553⟩,⟨(R Z945 u81 81),Z1748,Z2736,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3824,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1796,Z2806⟩,⟨⟨(R u1 Z376 1),Z3949,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1215 u96 96),(R u7 Z1968 7),Z3097⟩,⟨⟨Z561,Z4044,Z561,Z561⟩,Z1415,(R u112 Z2254 112),Z3386⟩,⟨⟨(R u32 Z742 32),Z4162,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1581 u96 96),(R (R Z2537 u81 81) u114 114),Z3613⟩⟩,⟨⟨⟨Z141,Z3860,Z141,Z141⟩,Z1057,Z1837,Z2840⟩,⟨⟨(R u42 Z425 42),Z3975,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u121 Z1258 121),Z2017,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z599,Z4065,Z599,Z599⟩,Z1466,(R Z2297 u61 61),Z3458⟩,⟨Z850,(R u1 Z1647 1),Z2633,Z3661⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3898,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1105,Z1880,(R (R Z2883 u54 54) u64 64)⟩,⟨⟨Z480,Z3998,Z480,Z480⟩,Z1316,(R u57 Z2076 57),Z3301⟩,⟨⟨(R u6 Z650 6),Z4088,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1492 32),Z2337,Z3509⟩,⟨Z905,(R u50 Z1696 50),Z2693,Z3719⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3922,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u6 Z1920 6),Z2911⟩,⟨⟨Z516,Z4020,Z516,Z516⟩,Z1351,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3335⟩,⟨⟨(R u7 Z691 7),(R Z4131 u63 63),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1531 u96 96),(R (R Z2407 u48 48) u63 63),Z3568⟩,⟨Z951,Z1760,(R Z2748 u125 125),Z3778⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3828,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1004,Z1800,Z2812⟩,⟨⟨Z391,Z3955,Z391,Z391⟩,(R u57 Z1225 57),(R u7 Z1976 7),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z570,Z4048,Z570,Z570⟩,(R Z1422 u96 96),Z2258,Z3403⟩,⟨⟨(R u112 Z772 112),(R Z4166 u63 63),(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1585 u96 96),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3619⟩⟩,⟨⟨⟨Z187,Z3864,Z187,Z187⟩,(R u6 Z1074 6),Z1846,Z2845⟩,⟨⟨(R u42 Z437 42),Z3980,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1274,(R u112 Z2042 112),Z3246⟩,⟨⟨Z616,Z4072,Z616,Z616⟩,(R Z1477 u125 125),Z2307,Z3472⟩,⟨(R u50 Z858 50),(R u65 Z1670 65),(R Z2644 u123 123),Z3689⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3904,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1118 7),Z1886,Z2887⟩,⟨⟨Z487,Z4007,Z487,Z487⟩,(R Z1320 u122 122),(R u57 Z2083 57),(R Z3312 u96 96)⟩,⟨⟨(R u70 Z661 70),Z4107,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u32 Z1497 32),(R Z2353 u48 48),Z3515⟩,⟨Z913,(R u50 Z1705 50),(R Z2697 u114 114),Z3733⟩⟩,⟨⟨⟨Z315,Z3933,Z315,Z315⟩,Z1163,(R u70 Z1940 70),(R u121 Z2943 121)⟩,⟨⟨Z524,Z4027,Z524,Z524⟩,Z1365,Z2170,Z3351⟩,⟨⟨(R u7 Z701 7),Z4137,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1536 32),(R u112 Z2475 112),Z3574⟩,⟨Z963,Z1773,Z2781,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,Z1780,Z2793⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3938 u63 63),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1181 32),(R u70 Z1949 70),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z532,Z4032,Z532,Z532⟩,(R Z1374 u123 123),(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨⟨(R u71 Z717 71),Z4155,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1571,(R u112 (R Z2483 u111 111) 112),Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1027 u5 5),(R (R Z1824 u44 44) u52 52),Z2833⟩,⟨⟨(R u65 Z405 65),Z3967,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1234 57),(R u71 Z1994 71),(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64)⟩,⟨⟨Z578,Z4057,Z578,Z578⟩,(R Z1450 u61 61),Z2269,Z3433⟩,⟨(R u1 Z800 1),(R u32 (R Z1608 u28 28) 32),(R (R Z2617 u49 49) u52 52),Z3649⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3875,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1093 70),Z1851,Z2855⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,(R (R Z1293 u28 28) u58 58),(R u112 Z2054 112),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u32 Z1482 32),(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨(R (R Z894 u81 81) u114 114),(R u65 Z1681 65),Z2680,Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1130 7),(R Z1900 u69 69),Z2897⟩,⟨⟨Z503,Z4012,Z503,Z503⟩,Z1339,(R u121 Z2109 121),Z3321⟩,⟨⟨(R u70 Z673 70),(R Z4112 u63 63),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1513,Z2365,Z3531⟩,⟨Z931,(R (R Z1744 u106 106) u114 114),(R (R Z2723 u49 49) u54 54),Z3750⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3806,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z994,Z1789,(R Z2802 u114 114)⟩,⟨⟨Z368,Z3944,Z368,Z368⟩,Z1202,(R u7 Z1962 7),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z4038,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1409,(R Z2220 u123 123),Z3382⟩,⟨⟨(R u71 Z729 71),Z4159,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1576,(R u121 Z2525 121),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1045,Z1832,Z2837⟩,⟨⟨Z417,Z3972,Z417,Z417⟩,(R u121 Z1249 121),(R Z2005 u111 111),Z3198⟩,⟨⟨Z586,Z4061,Z586,Z586⟩,Z1455,Z2280,Z3443⟩,⟨Z845,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2623,Z3654⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3881,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1100 70),Z1869,Z2859⟩,⟨⟨Z474,Z3992,Z474,Z474⟩,Z1306,(R u57 (R u42 Z2070 42) 57),Z3295⟩,⟨⟨(R u6 Z644 6),Z4085,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,(R u42 Z2334 42),Z3505⟩,⟨Z900,Z1687,Z2690,Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3919,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u6 Z1912 6),Z2908⟩,⟨⟨Z510,Z4016,Z510,Z510⟩,(R (R Z1347 u28 28) u59 59),(R u42 Z2126 42),Z3328⟩,⟨⟨(R u70 Z679 70),Z4128,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1525,Z2393,Z3563⟩,⟨(R Z947 u81 81),Z1751,Z2738,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3825,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1797,Z2807⟩,⟨⟨(R u1 Z379 1),Z3950,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1216,(R u7 Z1971 7),Z3098⟩,⟨⟨Z565,Z4045,Z565,Z565⟩,Z1416,(R u112 Z2255 112),Z3388⟩,⟨⟨(R u32 Z745 32),Z4163,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1582 u96 96),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3614⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,(R u6 Z1060 6),Z1839,Z2841⟩,⟨⟨(R u42 Z428 42),Z3976,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u121 Z1261 121),Z2023,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z601 u5 5),Z4067,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1468,(R Z2299 u61 61),Z3469⟩,⟨(R u50 Z852 50),(R u1 Z1649 1),Z2639,Z3665⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3900,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1110,Z1881,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,(R Z1317 u122 122),(R u57 Z2078 57),(R u112 Z3302 112)⟩,⟨⟨(R u6 Z651 6),(R Z4089 u63 63),(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1493 32),Z2339,Z3510⟩,⟨Z907,(R u42 Z1698 42),(R Z2694 u114 114),Z3721⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3928,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u6 Z1923 6),(R u57 Z2928 57)⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,Z1353,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3337⟩,⟨⟨(R u7 Z694 7),Z4134,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1533 u96 96),(R u112 Z2472 112),Z3569⟩,⟨Z952,Z1763,(R Z2750 u125 125),Z3780⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3829,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1013,Z1803,Z2813⟩,⟨⟨(R u65 Z396 65),Z3956,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1226 57),(R u7 Z1977 7),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z574,Z4049,Z574,Z574⟩,(R Z1423 u96 96),Z2259,Z3410⟩,⟨⟨(R u112 Z778 112),(R Z4167 u63 63),(R u112 Z778 112),(R u112 Z778 112)⟩,(R u32 Z1589 32),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3620⟩⟩,⟨⟨⟨Z188,Z3866,Z188,Z188⟩,(R Z1079 u54 54),Z1847,Z2846⟩,⟨⟨(R u42 Z440 42),Z3982,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1277,Z2043,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,(R Z1478 u125 125),Z2309,Z3488⟩,⟨(R u50 Z860 50),(R u65 Z1673 65),(R Z2645 u123 123),Z3690⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3906,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1120 7),Z1889,Z2888⟩,⟨⟨Z490,Z4008,Z490,Z490⟩,(R Z1321 u122 122),(R u121 Z2102 121),Z3317⟩,⟨⟨(R u70 Z664 70),Z4108,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1499,(R u112 Z2357 112),Z3517⟩,⟨Z916,(R u50 (R u42 Z1707 42) 50),(R Z2699 u114 114),Z3735⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3934,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1168 32),(R u70 Z1941 70),(R u121 Z2944 121)⟩,⟨⟨Z526,Z4028,Z526,Z526⟩,(R Z1370 u123 123),Z2185,Z3352⟩,⟨⟨(R u7 Z703 7),Z4138,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1537 32),(R u112 Z2477 112),Z3575⟩,⟨(R (R Z973 u28 28) u52 52),Z1774,Z2782,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,Z986,Z1783,Z2794⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3940,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1186,(R u70 Z1951 70),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z4033,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1403,(R Z2196 u59 59),Z3376⟩,⟨⟨(R u71 Z720 71),Z4156,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1572,(R u112 (R Z2484 u111 111) 112),Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1032,(R (R Z1825 u44 44) u52 52),Z2834⟩,⟨⟨(R u65 Z408 65),Z3968,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 Z1235 57),(R u71 Z1997 71),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z579,Z4058,Z579,Z579⟩,(R Z1451 u61 61),(R Z2273 u106 106),Z3437⟩,⟨(R u1 Z804 1),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3876,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1095 70),Z1852,Z2856⟩,⟨⟨(R Z469 u106 106),Z3987,(R Z469 u106 106),(R Z469 u106 106)⟩,(R (R Z1295 u28 28) u58 58),Z2060,Z3291⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,(R u32 Z1483 32),(R Z2327 u125 125),Z3498⟩,⟨(R (R Z895 u81 81) u114 114),(R u65 Z1682 65),Z2681,Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2904⟩,⟨⟨Z504,(R Z4013 u63 63),Z504,Z504⟩,(R (R Z1344 u28 28) u59 59),(R Z2112 u106 106),Z3323⟩,⟨⟨(R u70 Z674 70),Z4123,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1514,(R u112 Z2369 112),Z3546⟩,⟨Z933,(R (R Z1745 u106 106) u114 114),(R (R (R Z2725 u49 49) u54 54) u61 61),Z3754⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z998,Z1794,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z370 1),Z3946,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1210 u96 96),(R u7 Z1965 7),Z3095⟩,⟨⟨Z554,Z4039,Z554,Z554⟩,Z1410,(R (R Z2221 u111 111) u123 123),Z3384⟩,⟨⟨(R Z735 u111 111),Z4160,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1578,(R u121 Z2528 121),Z3606⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1051 u69 69) u81 81),Z1833,Z2838⟩,⟨⟨Z421,Z3973,Z421,Z421⟩,(R u121 Z1252 121),Z2011,Z3200⟩,⟨⟨Z590,(R Z4062 u63 63),Z590,Z590⟩,Z1457,Z2285,Z3445⟩,⟨Z847,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2624,Z3656⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3896,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1102 70),(R Z1874 u5 5),(R (R (R Z2880 u52 52) u54 54) u64 64)⟩,⟨⟨Z477,Z3995,Z477,Z477⟩,Z1309,(R u57 (R u42 Z2072 42) 57),(R u112 Z3296 112)⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,(R u42 Z2335 42),Z3506⟩,⟨Z902,Z1693,Z2691,Z3716⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3920,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u6 Z1914 6),Z2909⟩,⟨⟨Z512,Z4017,Z512,Z512⟩,(R Z1348 u59 59),(R u42 Z2135 42),Z3331⟩,⟨⟨Z686,Z4129,Z686,Z686⟩,Z1526,Z2395,Z3564⟩,⟨(R Z948 u81 81),Z1752,Z2745,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3826,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,Z1798,Z2809⟩,⟨⟨(R u1 Z382 1),Z3951,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1220 57),(R u7 Z1973 7),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z566,Z4046,Z566,Z566⟩,Z1417,(R u112 Z2256 112),Z3390⟩,⟨⟨(R u32 Z751 32),(R Z4164 u63 63),(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1583 u96 96),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3615⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,(R u6 Z1063 6),Z1842,Z2843⟩,⟨⟨(R u42 Z431 42),(R Z3977 u63 63),(R u42 Z431 42),(R u42 Z431 42)⟩,(R Z1263 u81 81),(R Z2033 u48 48),(R Z3208 u125 125)⟩,⟨⟨(R Z602 u5 5),Z4068,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1471,(R Z2301 u61 61),Z3470⟩,⟨(R u50 Z854 50),(R u1 Z1653 1),(R Z2641 u123 123),Z3668⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3901,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1113 7),Z1883,(R (R (R Z2885 u52 52) u54 54) u64 64)⟩,⟨⟨Z484,Z4004,Z484,Z484⟩,(R Z1318 u122 122),(R u57 Z2080 57),(R u112 Z3304 112)⟩,⟨⟨(R u6 Z653 6),Z4103,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 Z1494 32),(R u42 Z2346 42),Z3512⟩,⟨Z909,(R u50 (R u42 Z1701 42) 50),(R Z2695 u114 114),Z3722⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3930,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),(R u70 Z1935 70),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z521,Z4023,Z521,Z521⟩,Z1354,(R (R u42 Z2142 42) u58 58),Z3339⟩,⟨⟨(R u7 Z695 7),Z4135,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1534,(R u112 Z2473 112),Z3570⟩,⟨Z954,Z1768,(R Z2751 u125 125),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3830,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1019,Z1812,Z2818⟩,⟨⟨(R u65 Z399 65),Z3959,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1229 57),(R u7 Z1978 7),(R Z3103 u123 123)⟩,⟨⟨Z575,Z4051,Z575,Z575⟩,(R Z1427 u96 96),(R u112 Z2266 112),Z3415⟩,⟨(R Z786 u96 96),(R u32 Z1590 32),Z2594,Z3642⟩⟩,⟨⟨⟨Z189,Z3868,Z189,Z189⟩,(R u70 Z1086 70),Z1848,Z2847⟩,⟨⟨Z442,Z3983,Z442,Z442⟩,Z1286,(R u112 Z2045 112),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R Z1479 u125 125),Z2311,Z3489⟩,⟨(R u50 Z863 50),(R u65 Z1675 65),(R Z2646 u123 123),Z3691⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3907,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1122 7),Z1890,Z2890⟩,⟨⟨Z493,Z4009,Z493,Z493⟩,Z1322,(R u121 Z2104 121),Z3318⟩,⟨⟨(R u70 Z667 70),Z4109,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1500,(R u112 Z2358 112),Z3521⟩,⟨Z919,(R u50 (R u42 Z1710 42) 50),Z2700,Z3739⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3935,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1172 32),(R u70 Z1944 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z527,Z4029,Z527,Z527⟩,(R Z1371 u123 123),Z2188,Z3353⟩,⟨⟨(R u7 Z704 7),(R Z4139 u63 63),(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1539 32),(R u112 Z2479 112),Z3577⟩,⟨(R (R Z975 u28 28) u52 52),Z1775,Z2783,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
