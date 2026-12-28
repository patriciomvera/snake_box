import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2474881 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10200743953) (lf 286725) (lf 286725)) (lf 7315234859) (lf 14832738507) (lf 141303419363565)) (node (node (lf 1319057) (lf 131953878499386) (lf 1319057) (lf 1319057)) (lf 12550824099) (lf 1794139) (lf 3260685)) (node (lf 981871590655615122) (lf 103916399583387) (lf 6913024067) (lf 3162439)) (node (lf 3557138469) (lf 5570601027) (lf 7315742765) (lf 3408255))) (node (node (node (lf 1220741) (lf 15704342545) (lf 1220741) (lf 1220741)) (lf 15906349229) (lf 7449731143) (lf 1851570)) (node (node (lf 801725406134829203) (lf 136353669906516) (lf 801725406134829203) (lf 801725406134829203)) (lf 846776247694688404) (lf 122060489179290) (lf 3162395)) (node (lf 12684861589) (lf 68723570860085) (lf 1612349146651181094) (lf 3408225)) (node (lf 127004935774371) (lf 5704851525) (lf 62129856929895) (lf 12483338298))) (node (node (node (lf 368657) (lf 126454038577176) (lf 368657) (lf 368657)) (lf 11745452199) (lf 6107603027) (lf 2089087)) (node (node (lf 7822122132367603810436) (lf 15704490090) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 466969) (lf 121510666338460) (lf 3195179)) (node (lf 14966579355) (lf 1564735) (lf 136355549880550) (lf 3342701)) (node (lf 128104447402121) (lf 1035941177349128326) (lf 110620845065368920025317422) (lf 1089660))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 132503030849705) (lf 120960574849172) (lf 3162371)) (node (lf 828750302635278472) (lf 101716906541208) (lf 17114587295) (lf 3522871)) (node (lf 11208532131) (lf 140200551866543) (lf 130307900137643) (lf 3408249)) (node (lf 10994736881380318609451) (lf 120410416439491) (lf 140203773452495) (lf 14227767303)))) (node (node (node (node (lf 1204359) (lf 12080021521) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 15906513101) (lf 141303419314385)) (node (node (lf 1543675923) (lf 14227767368) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 12765570287955625000986) (lf 3211535)) (node (lf 4093878299) (lf 102816351084699) (lf 15504007331) (lf 3162443)) (node (lf 99517413531813) (lf 13356277955) (lf 68727060930637) (lf 1105925))) (node (node (node (lf 73735) (lf 16643981329) (lf 73735) (lf 73735)) (lf 3288719399) (lf 14966989007) (lf 17181909224)) (node (node (lf 29139004497941) (lf 128657491050586) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579666500304918) (lf 8389369947) (lf 3359011)) (node (lf 2214846491) (lf 4094074909) (lf 131407277777095) (lf 3391845)) (node (lf 1035923583015338118) (lf 112163408068740) (lf 69826572574823) (lf 14228168788))) (node (node (node (lf 1286289) (lf 10201563160) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 6107586579) (lf 1720444884026638398)) (node (node (lf 10256524826167014998022) (lf 139654083887216) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3825639465) (lf 6376087631) (lf 3178801)) (node (lf 270367) (lf 516143) (lf 1925227) (lf 3375473)) (node (lf 128104984289417) (lf 5436416071) (lf 132507192090831) (lf 1105937))) (node (node (node (lf 1433735) (lf 119858847760436) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 1622166) (lf 3227907)) (node (lf 50031738740763) (lf 1531963) (lf 6376103969) (lf 3522875)) (node (lf 12013854883) (lf 139650796044446) (lf 129207851638955) (lf 3539321)) (node (lf 129204227498147) (lf 981897982156300482) (lf 8855513644349823500462) (lf 15435874311)))) (node (node (node (node (lf 1597587) (lf 589841) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 8707854109071898132676) (lf 8892402629997261095088)) (node (node (lf 1812127763) (lf 16107044936) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608667668) (lf 122610379350219) (lf 3326223)) (node (lf 6241361941) (lf 846779546229620890) (lf 7315677221) (lf 3277139)) (node (lf 810742502202318980) (lf 15235342531) (lf 110016824881924623630434348) (lf 1187973))) (node (node (node (lf 1122439) (lf 17046683665) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 14966972615) (lf 140754200363192)) (node (node (lf 99516071190675) (lf 139652607492186) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103722518) (lf 68725718605853) (lf 3309861)) (node (lf 2080595991) (lf 68723570810925) (lf 1071984270166999206) (lf 3359079)) (node (lf 10920724719606218145828) (lf 1630279) (lf 69826572574767) (lf 15436128358))) (node (node (node (lf 1679517) (lf 11274879016) (lf 1679517) (lf 1679517)) (lf 3288719401) (lf 51132995624981) (lf 140754603065566)) (node (lf 711652314142883974) (lf 66524279119913) (lf 8523603999) (lf 3391797)) (node (lf 88521290514576) (lf 8523341855) (lf 61030076604459) (lf 3482023)) (node (lf 8560118009301034123400) (lf 58829979607107) (lf 132507192058031) (lf 11274616839))) (node (node (node (lf 1695919) (lf 136351522422836) (lf 1695919) (lf 1695919)) (lf 483379) (lf 696345) (lf 3416479)) (node (lf 87421711769747) (lf 11584834534455804051482) (lf 6241787937) (lf 3440961)) (node (lf 8338730055520019054755) (lf 11806195463340117327904) (lf 1062978719843958954) (lf 3391869)) (node (lf 129205167055019) (lf 6241755211) (lf 62129856716849) (lf 16107044871)))) (node (node (node (node (lf 172037) (lf 14630469649) (lf 172037) (lf 172037)) (lf 12685025453) (lf 6376005711) (lf 811059)) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 999920078253801626) (lf 3277077)) (node (lf 14832345243) (lf 4094124077) (lf 195719646969892) (lf 3391835)) (node (lf 6912548903) (lf 4899512387) (lf 131957302050988) (lf 11275378728))) (node (node (node (lf 40134926082057) (lf 102264782405656) (lf 40134926082057) (lf 40134926082057)) (lf 11879702699) (lf 7583965263) (lf 208915598639164)) (node (node (lf 117108525703317) (lf 15436054630) (lf 117108525703317) (lf 117108525703317)) (lf 3825639465) (lf 68725718556701) (lf 3424553)) (node (lf 6375858207) (lf 103916332548268) (lf 136905372803303) (lf 3539303)) (node (lf 10920724719606218129416) (lf 13893165251) (lf 69826438324303) (lf 16107217008))) (node (node (node (lf 385041) (lf 128654135607336) (lf 385041) (lf 385041)) (lf 7583703081) (lf 120960574849172) (lf 141304358969585)) (node (lf 101715094462613) (lf 101716973658265) (lf 14967070879) (lf 3359031)) (node (lf 3422855203) (lf 69823216705583) (lf 131407546245347) (lf 3391859)) (node (lf 58827831894059) (lf 129206509478091) (lf 131407411994831) (lf 12482723847))) (node (node (node (lf 270353) (lf 116560715481146) (lf 270353) (lf 270353)) (lf 3959840787) (lf 598041) (lf 3383707)) (node (lf 120407194820755) (lf 105016045559987) (lf 876643) (lf 3178821)) (node (lf 3557072931) (lf 1441184869865881632) (lf 68727060930667) (lf 3506557)) (node (lf 1417261) (lf 7315628109) (lf 13577312605488510795824) (lf 1015815))))) (node (node (node (node (node (lf 286739) (lf 10201735192) (lf 286739) (lf 286739)) (lf 3288703013) (lf 15906480331) (lf 141303419363561)) (node (node (lf 1450129) (lf 136351925076026) (lf 1450129) (lf 1450129)) (lf 12550824083) (lf 51133398278171) (lf 3293453)) (node (lf 1286173) (lf 105015911276715) (lf 7181459523) (lf 3211591)) (node (lf 88253503491431971867082756) (lf 5570617411) (lf 8389533805) (lf 3441023))) (node (node (node (lf 1351813) (lf 15704662122) (lf 1351813) (lf 1351813)) (lf 8707709976289488486564) (lf 7449862223) (lf 2039929)) (node (node (lf 1220629) (lf 14228095060) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 1810525) (lf 3195163)) (node (lf 14832345237) (lf 68723570860077) (lf 1612345298024710182) (lf 3490145)) (node (lf 127005338443943) (lf 5704884293) (lf 69826572574827) (lf 589829))) (node (node (node (lf 630801) (lf 128653061865496) (lf 630801) (lf 630801)) (lf 12819226795) (lf 5704933443) (lf 210015244632158)) (node (node (lf 7822230220957683957892) (lf 139653681234026) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 991289) (lf 121510666272924) (lf 3244331)) (node (lf 12819095703) (lf 516155) (lf 131957033582760) (lf 3285391)) (node (lf 101716705222821) (lf 44535120453701) (lf 110621361578709332567638062) (lf 17046683653))) (node (node (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (lf 132503030833321) (lf 14966907031) (lf 3187075)) (node (lf 828750302635262088) (lf 136351858458792) (lf 1144036915530023070) (lf 3359035)) (node (lf 11476967587) (lf 140200551866527) (lf 131407411962059) (lf 3424633)) (node (lf 102816082665643) (lf 129206509461699) (lf 140203773452463) (lf 14228185172)))) (node (node (node (node (lf 1335431) (lf 12080783412) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 14832738501) (lf 141303419314353)) (node (node (lf 1812111379) (lf 14630469704) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 12765570287955624935450) (lf 3244303)) (node (lf 4093911069) (lf 855787295844221098) (lf 15772442819) (lf 3293515)) (node (lf 774711505958748292) (lf 13624713411) (lf 68727060930605) (lf 1089543))) (node (node (node (lf 188423) (lf 16644186232) (lf 188423) (lf 188423)) (lf 4228259887) (lf 13893198023) (lf 140754200363192)) (node (node (lf 46732801155093) (lf 131956025983066) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973103820838) (lf 6241869853) (lf 3391779)) (node (lf 2214846487) (lf 8389107765) (lf 131407277777063) (lf 3424613)) (node (lf 1384489) (lf 116561454579844) (lf 62129856897103) (lf 14630469637))) (node (node (node (lf 1417361) (lf 139648178307096) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 12470404363979179180050) (lf 141304358887647)) (node (node (lf 10268893331) (lf 16644014200) (lf 10268893331) (lf 10268893331)) (lf 3825639449) (lf 8523604059) (lf 3244337)) (node (lf 2214830105) (lf 516127) (lf 61030211084331) (lf 3408241)) (node (lf 6789194545579406164104) (lf 1663051) (lf 132507192090799) (lf 1187975))) (node (node (node (lf 1695879) (lf 126455917625396) (lf 1695879) (lf 1695879)) (lf 434227) (lf 14899789974) (lf 3260675)) (node (lf 50031738707987) (lf 33539064487979) (lf 778321) (lf 3350935)) (node (lf 15235080355) (lf 139650795946142) (lf 1071986469458690250) (lf 3187075)) (node (lf 129205167038635) (lf 1053955576194228418) (lf 9372026984762365821102) (lf 15436144742)))) (node (node (node (node (lf 1597603) (lf 1187912) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 1695823) (lf 9445818464107209818288)) (node (node (lf 5570224147) (lf 16643981384) (lf 5570224147) (lf 5570224147)) (lf 101716973740181) (lf 122610379350171) (lf 3178773)) (node (lf 6241624093) (lf 855786745484361882) (lf 7315431461) (lf 3342675)) (node (lf 1368103) (lf 1017924579749298371) (lf 132507057873101) (lf 10200743941))) (node (node (node (lf 1237127) (lf 17046839422) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 16040714439) (lf 68726792364093)) (node (node (lf 117108257235091) (lf 128658296356966) (lf 117108257235091) (lf 117108257235091)) (lf 1396149972701069334) (lf 8389369941) (lf 3227943)) (node (lf 4228112411) (lf 68723570810909) (lf 1044962122311188646) (lf 3408231)) (node (lf 10920688686960707141640) (lf 56629748359235) (lf 69826438324327) (lf 15704342533))) (node (node (node (lf 1679533) (lf 116559507521576) (lf 1679533) (lf 1679533)) (lf 7583703087) (lf 6241820741) (lf 140754603065534)) (node (lf 18143619768341) (lf 66524279119897) (lf 69825364451359) (lf 3424565)) (node (lf 1335331) (lf 4228341807) (lf 13355938164705535475786) (lf 3506545)) (node (lf 8560118009301034107016) (lf 12175256455500821782594) (lf 140203907735759) (lf 11275395112))) (node (node (node (lf 927837191354318982) (lf 12080611380) (lf 927837191354318982) (lf 927837191354318982)) (lf 417827) (lf 8120868937) (lf 3449251)) (node (lf 120407194837147) (lf 11584834534455803985946) (lf 1585318752055590944) (lf 3473729)) (node (lf 1351717) (lf 1441185969646010416) (lf 1071985919098699946) (lf 3416479)) (node (lf 129205167022243) (lf 7315497035) (lf 1657386792662171728) (lf 16107233392)))) (node (node (node (node (lf 303109) (lf 14630920282) (lf 303109) (lf 303109)) (lf 15906250925) (lf 5302214727) (lf 679987)) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 122060556427418) (lf 3211543)) (node (lf 10805813397) (lf 8389107771) (lf 195720318058532) (lf 3440987)) (node (lf 6912532515) (lf 5167947843) (lf 130307833036972) (lf 12080021509))) (node (node (node (lf 684626317392527492) (lf 10201137176) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879702695) (lf 7583965261) (lf 1711436585126035516)) (node (node (lf 117110136316053) (lf 139653412798566) (lf 117110136316053) (lf 117110136316053)) (lf 3825639449) (lf 121510733455565) (lf 3457321)) (node (lf 14966595743) (lf 103916332548252) (lf 132506789404841) (lf 3359083)) (node (lf 97318121824421) (lf 127007486173379) (lf 69826438324271) (lf 16643981317))) (node (node (node (lf 647185) (lf 131952670539816) (lf 647185) (lf 647185)) (lf 91882494582086001678942224) (lf 14765695124) (lf 17249059064)) (node (lf 720660063086346376) (lf 136901614280873) (lf 140202699612367) (lf 3408183)) (node (lf 6644080675) (lf 69823216705567) (lf 131407546245323) (lf 3424627)) (node (lf 58827831861283) (lf 120410282221763) (lf 131407411994799) (lf 12483354682))) (node (node (node (lf 401425) (lf 119859250413626) (lf 401425) (lf 401425)) (lf 12550840499) (lf 991257) (lf 3178765)) (node (lf 120409073901723) (lf 105016045559979) (lf 811075) (lf 3195205)) (node (lf 29140078370853) (lf 1597507) (lf 62129722712141) (lf 3539325)) (node (lf 3288703019) (lf 100344827939109294114947140) (lf 1657386792661942320) (lf 1106044))))) (node (node (node (node (node (lf 548899) (lf 11274616849) (lf 548899) (lf 548899)) (lf 4094042157) (lf 14027432133) (lf 141303419363505)) (node (node (lf 1712273) (lf 12483264570) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 52232909905947) (lf 3326221)) (node (lf 2214830107) (lf 105015911276699) (lf 15772475619) (lf 3227975)) (node (lf 95119098552483) (lf 5570650179) (lf 7584194637) (lf 3473791))) (node (node (node (lf 1613957) (lf 16107044881) (lf 1613957) (lf 1613957)) (lf 1433647) (lf 14027448523) (lf 25233924152)) (node (node (lf 29138736029715) (lf 139652204838996) (lf 29138736029715) (lf 29138736029715)) (lf 4228276263) (lf 6241869909) (lf 3244315)) (node (lf 14832607389) (lf 68723570860061) (lf 13208364209366475784230) (lf 3514795)) (node (lf 127005338427555) (lf 97926090784102505085681668) (lf 62129856929871) (lf 1089608))) (node (node (node (lf 368669) (lf 131951596797976) (lf 368669) (lf 368669)) (lf 16040452267) (lf 5704933395) (lf 210015244632126)) (node (node (lf 1237015) (lf 136355548954736) (lf 1237015) (lf 1237015)) (lf 3825541145) (lf 121510263619740) (lf 3260715)) (node (lf 14966579351) (lf 4228341791) (lf 136355080093864) (lf 3309935)) (node (lf 128105521160357) (lf 4899528773) (lf 132507192090855) (lf 17046741118))) (node (node (node (lf 1695889) (lf 12080185396) (lf 1695889) (lf 1695889)) (lf 797232803100295312) (lf 1818822) (lf 3195139)) (node (lf 1269787) (lf 136351858458776) (lf 778333) (lf 3391803)) (node (lf 15235063971) (lf 105015844126878) (lf 131407411962027) (lf 3449251)) (node (lf 129204361732267) (lf 129207314800843) (lf 9372026984762366017742) (lf 14630469639)))) (node (node (node (node (lf 1597575) (lf 12482723857) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 15906480325) (lf 9445818464107210014928)) (node (node (lf 3422724115) (lf 15435874376) (lf 3422724115) (lf 3422724115)) (lf 11363446580124630417428) (lf 12765561280206010400794) (lf 3260687)) (node (lf 6241394717) (lf 855787295844221082) (lf 15772442787) (lf 3342667)) (node (lf 810740302977712260) (lf 15235326147) (lf 8389501005) (lf 1187845))) (node (node (node (lf 319495) (lf 1015825) (lf 319495) (lf 319495)) (lf 7449485359) (lf 14966972619) (lf 17181909176)) (node (node (lf 46732801187861) (lf 136354072559706) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973103820822) (lf 68725718605909) (lf 3178789)) (node (lf 4228128799) (lf 8389107757) (lf 127008828350631) (lf 3457381)) (node (lf 26940786663461) (lf 954875284410613892) (lf 62129856897071) (lf 14630821978))) (node (node (node (lf 1679505) (lf 98967321215016) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 1744981) (lf 141304358887615)) (node (node (lf 10671562903) (lf 139654620758136) (lf 10671562903) (lf 10671562903)) (lf 8120639541) (lf 6376087583) (lf 3309873)) (node (lf 270365) (lf 1040447) (lf 59930565173291) (lf 3441009)) (node (lf 8560081976655523119240) (lf 58829979623499) (lf 140203907735783) (lf 10200743943))) (node (node (node (lf 1433759) (lf 128654940913716) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 696393) (lf 3326211)) (node (lf 10404224882845128286226) (lf 94902964506261946789871642) (lf 778273) (lf 3375425)) (node (lf 12013887651) (lf 4228358193) (lf 1071986469458690218) (lf 3219847)) (node (lf 102816082649251) (lf 1679437) (lf 9372026984762097385646) (lf 15704342535)))) (node (node (node (node (lf 873787397950718084) (lf 14227767313) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906218155) (lf 5436465227) (lf 9445818464106941382832)) (node (node (lf 5570256915) (lf 1015880) (lf 5570256915) (lf 5570256915)) (lf 99517816152213) (lf 122610245001371) (lf 3195157)) (node (lf 10537361557) (lf 1548349) (lf 195720318304324) (lf 3211609)) (node (lf 2751782947) (lf 1613893) (lf 132507057873069) (lf 10201636888))) (node (node (node (lf 1368199) (lf 92369177608216) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 16040845519) (lf 208915598770268)) (node (node (lf 99516339626131) (lf 131956831289446) (lf 99516339626131) (lf 99516339626131)) (lf 1515577) (lf 8389369933) (lf 3375401)) (node (lf 6375596059) (lf 103916399665325) (lf 1071984270166769830) (lf 3424615)) (node (lf 10920724715757726105608) (lf 56630151028807) (lf 61030076833871) (lf 15704563818))) (node (node (node (lf 918828892453732484) (lf 119858042454056) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703017) (lf 121510330671253) (lf 140754602934462)) (node (lf 3825410069) (lf 3825541145) (lf 14967070927) (lf 3473717)) (node (lf 2617548835) (lf 4228341791) (lf 13355938164705535475754) (lf 3539313)) (node (lf 1400875) (lf 12175328513094859710530) (lf 140203907735727) (lf 12080021511))) (node (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 417811) (lf 5704851481) (lf 3482023)) (node (lf 102814874558611) (lf 11584825526706189451290) (lf 1859683) (lf 3522881)) (node (lf 29139809902627) (lf 1441185969646010400) (lf 1941613) (lf 3441021)) (node (lf 837765199746654370) (lf 6241755205) (lf 1657386792662171696) (lf 16643981319)))) (node (node (node (node (lf 565253) (lf 15435874321) (lf 565253) (lf 565253)) (lf 12684992677) (lf 6375989323) (lf 203416228479026)) (node (node (lf 12013723795) (lf 128657088397396) (lf 12013723795) (lf 12013723795)) (lf 846777897163571348) (lf 999920078253801626) (lf 3227927)) (node (lf 12684894365) (lf 33539064504365) (lf 1892455) (lf 3490139)) (node (lf 6912598055) (lf 5704818755) (lf 131957301805228) (lf 12080685108))) (node (node (node (lf 756683911430455428) (lf 116558433779736) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 7583965257) (lf 1711436585126035516)) (node (node (lf 117110136348821) (lf 131957099724906) (lf 117110136348821) (lf 117110136348821)) (lf 8120639541) (lf 121510733455517) (lf 3522857)) (node (lf 10671579287) (lf 103916332482716) (lf 136904835915945) (lf 3391851)) (node (lf 128104447402149) (lf 15503777987) (lf 69826438291535) (lf 16644087928))) (node (node (node (lf 385055) (lf 136350717116456) (lf 385055) (lf 385055)) (lf 97318524526761) (lf 14295793812) (lf 17249059056)) (node (lf 828750302635278484) (lf 136901614280857) (lf 140202699612319) (lf 3424567)) (node (lf 6644129827) (lf 8523341871) (lf 131407546245291) (lf 3252619)) (node (lf 10994520702001000833058) (lf 129206375243971) (lf 140203773485263) (lf 589831))) (node (node (node (lf 663569) (lf 126456320278586) (lf 663569) (lf 663569)) (lf 12148170915) (lf 8120770585) (lf 3195149)) (node (lf 120409073868947) (lf 105016045559963) (lf 811043) (lf 3227973)) (node (lf 3020234789) (lf 4765294659) (lf 8389501035) (lf 3359103)) (node (lf 3020251173) (lf 14027432139) (lf 1657386792527724592) (lf 17046683655))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11275477032) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7315267629) (lf 14832771277) (lf 141303419347177)) (node (node (lf 1204243) (lf 139650460008506) (lf 1204243) (lf 1204243)) (lf 33538661834789) (lf 12765570287955625001034) (lf 3162383)) (node (lf 1946378261) (lf 105015911211163) (lf 15504007363) (lf 3342663)) (node (lf 99517145063587) (lf 6644392003) (lf 7584194605) (lf 3539327))) (node (node (node (lf 1105927) (lf 16107315312) (lf 1105927) (lf 1105927)) (lf 3288719403) (lf 14027448519) (lf 141303956185273)) (node (node (lf 46732801122323) (lf 126458467762266) (lf 46732801122323) (lf 46732801122323)) (lf 4228177943) (lf 6241869901) (lf 3277083)) (node (lf 1302559) (lf 4094074925) (lf 128108608643271) (lf 3375461)) (node (lf 783718705347707014) (lf 117111747289283) (lf 62129856929839) (lf 14227767301))) (node (node (node (lf 9887797121271134814212) (lf 136349643374616) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 6107586627) (lf 210015244501054)) (node (node (lf 2080579607) (lf 16107143280) (lf 2080579607) (lf 2080579607)) (lf 8120639529) (lf 1826911) (lf 3309867)) (node (lf 14966841503) (lf 8523341883) (lf 136355549880488) (lf 3342703)) (node (lf 128104447385737) (lf 40136939708425) (lf 140203907735787) (lf 1187847))) (node (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (lf 1080961229026328720) (lf 1818774) (lf 3219847)) (node (lf 50031738724379) (lf 136351858360472) (lf 6376104017) (lf 3440955)) (node (lf 11476983971) (lf 139650796044462) (lf 131407411765419) (lf 3473785)) (node (lf 102815948431523) (lf 129207314768067) (lf 9372026984762366017710) (lf 14630838362)))) (node (node (node (node (lf 1335443) (lf 12483436602) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 15906611405) (lf 9445818464107210014896)) (node (node (lf 5570207763) (lf 15704342600) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 12765570287405265141786) (lf 3293455)) (node (lf 4093878293) (lf 855787295844155546) (lf 1053968771877191842) (lf 3457357)) (node (lf 810742502000967812) (lf 13624729795) (lf 8389500973) (lf 1089553))) (node (node (node (lf 581639) (lf 1187964) (lf 581639) (lf 581639)) (lf 4228243499) (lf 16040714443) (lf 16712007864)) (node (node (lf 83418980732527781374738436) (lf 14630748250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1396146674166186006) (lf 68725718605901) (lf 3227941)) (node (lf 6375612447) (lf 8389107741) (lf 1071984270166999238) (lf 3539301)) (node (lf 31338833174565) (lf 116561924366468) (lf 69826572574799) (lf 15435874309))) (node (node (node (lf 1417373) (lf 102265856147496) (lf 1417373) (lf 1417373)) (lf 1450033) (lf 5704933397) (lf 141304358756543)) (node (node (lf 10671546515) (lf 17046683772) (lf 10671546515) (lf 10671546515)) (lf 31339638497305) (lf 8523604047) (lf 3375413)) (node (lf 270361) (lf 8523341871) (lf 61030076801067) (lf 3457393)) (node (lf 8560118005452542083208) (lf 58829979639883) (lf 132507192058063) (lf 10201653272))) (node (node (node (lf 1695903) (lf 131953475846196) (lf 1695903) (lf 1695903)) (lf 3557187619) (lf 991317) (lf 3350935)) (node (lf 10404368998033204142098) (lf 11584834534455804051498) (lf 761889) (lf 3408193)) (node (lf 15235113123) (lf 4228259873) (lf 1071986469458493610) (lf 3375485)) (node (lf 129204361715875) (lf 5167996997) (lf 1974385) (lf 15704580202)))) (node (node (node (node (lf 1089541) (lf 14228267092) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 5436465223) (lf 811091)) (node (node (lf 10134659219) (lf 17046683720) (lf 10134659219) (lf 10134659219)) (lf 103916265447573) (lf 122060556427466) (lf 3227925)) (node (lf 12684861595) (lf 4094124085) (lf 195720318304292) (lf 3359067)) (node (lf 56628003282983) (lf 42336097181763) (lf 131957302051020) (lf 11274616837))) (node (node (node (lf 1630343) (lf 98966247473176) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 1712209) (lf 208915598770236)) (node (node (lf 117110136283283) (lf 136354877866086) (lf 117110136283283) (lf 117110136283283)) (lf 466997) (lf 8389369885) (lf 3408169)) (node (lf 6375596055) (lf 103916399665309) (lf 1071983720075411622) (lf 3457383)) (node (lf 10920724719606218145800) (lf 12027628456416746422278) (lf 61030076833839) (lf 16107044869))) (node (node (node (lf 253969) (lf 126455112319016) (lf 253969) (lf 253969)) (lf 7583703085) (lf 14765695172) (lf 140203706269886)) (node (lf 84626873552489231146975240) (lf 8120639529) (lf 17114587355) (lf 3522869)) (node (lf 2885984291) (lf 8523341883) (lf 13355929156955920744490) (lf 3359091)) (node (lf 58827831877675) (lf 120410416455883) (lf 140203773485287) (lf 12080701492))) (node (node (node (lf 139273) (lf 12482838586) (lf 139273) (lf 139273)) (lf 3959840803) (lf 991305) (lf 3547567)) (node (lf 120409073885339) (lf 11584834533905444192282) (lf 843875) (lf 3547567)) (node (lf 2751766563) (lf 1441185969377509408) (lf 7584194667) (lf 3473789)) (node (lf 1053937981860438178) (lf 7315497029) (lf 13577312605488510795824) (lf 16644104312)))) (node (node (node (node (lf 1122437) (lf 15436226662) (lf 1122437) (lf 1122437)) (lf 15906218149) (lf 6375989319) (lf 1859763)) (node (node (lf 12013756563) (lf 131955623329876) (lf 12013756563) (lf 12013756563)) (lf 828761849185206420) (lf 120960977551514) (lf 3424537)) (node (lf 14832378013) (lf 33539064504349) (lf 1612349146651181126) (lf 3318163)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 1957999) (lf 12482723845))) (node (node (node (lf 237585) (lf 119856968712216) (lf 237585) (lf 237585)) (lf 16040468655) (lf 114912791199888) (lf 1711436585126035516)) (node (node (lf 6641530511650192507012) (lf 136355146301546) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 466985) (lf 121510666338508) (lf 3162411)) (node (lf 12819095707) (lf 103915929829532) (lf 136905372803241) (lf 3457387)) (node (lf 101716705222823) (lf 15503843527) (lf 69826438291503) (lf 1015813))) (node (node (node (lf 9961593105864873607174) (lf 11275305000) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132503030849709) (lf 120960574849172) (lf 17249009904)) (node (lf 828746454143238280) (lf 136901614182553) (lf 17114587343) (lf 3473719)) (node (lf 87650737709102135901454371) (lf 8523341855) (lf 130307900334251) (lf 3375481)) (node (lf 10994736874783114616866) (lf 129207314784459) (lf 140203773485231) (lf 1105992))) (node (node (node (lf 1187977) (lf 128655343566906) (lf 1187977) (lf 1187977)) (lf 12148170899) (lf 1549304248150851608) (lf 3244301)) (node (lf 837756402579759250) (lf 103916399648923) (lf 7181492323) (lf 3342661)) (node (lf 3557105701) (lf 5033730115) (lf 7315742797) (lf 3383707)) (node (lf 4094009387) (lf 13758980293) (lf 132507192107241) (lf 17046757502))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa7a468c0bb08b9 0x2dc22e48d3830e 0xe341c5856a91ab 0x2366339877491af) (w 0x1a2402f48db8c6a 0x1a2246fc66711bb 0x1c02f86650eda 0x238e0cd819d11c3)) (q (w 0x18da1f0c3e10725 0x239e2c188e58656 0x125a474c3570c89 0x23b61f288eb89b6) (w 0x1d7c477c77f0db1 0x19ea479c2ab11e3 0x1c02386610ed6 0x142c286801491eb))) (q (q (w 0x142c1f3857091ef 0x1986330800691f3 0x23ee02386670cf9 0xf7c02a48fd8d12) (w 0x884201805491ff 0x52480c56d0ae6 0x1882481c2810506 0x66415549058a0a)) (q (w 0x1cb633a872c920f 0xa32484c0fd0935 0x138432b490b8146 0x1d4439b490d86c6) (w 0x1d82488c6df121f 0x245639489138ee6 0x5248bc403093d 0x196432849198a12)))) (q (q (q (w 0x247612580729237 0x1dbc39dc77f0e75 0x15f44728553123f 0x15f42a9492189f2) (w 0x17142b9492389f2 0x13e42bb8554924b 0x24a60f98572924f 0x24ae2f1843300e5)) (q (w 0x1be248ec4331239 0x772496c7090ed6 0x34c156492f844e 0x1bb436e828b06ea) (w 0x1e0c33c86730d9e 0x1a069c26b0efa 0x199e333866509f6 0x16262c4858b008d))) (q (q (w 0x1462498c4f70a2d 0x1dfc39849338742 0xa3429186cf126b 0x24de13582b90332) (w 0x24e613683210511 0x1a9c362c7430d89 0x24f622087a69277 0x1c12489c9130da1)) (q (w 0x1d943c147058eba 0x25061d88468927f 0xbbc371c6790dc5 0x1ace3ae86b29287) (w 0x14624a2c7510ecd 0x12a431c494789ee 0x252e26b846a9293 0x1df24a6c9350ebd))))) (q (q (q (q (w 0x1cb436a494f8efe 0x254e16d862e92a3 0x128236bc6770dad 0x1364235495587ce) (w 0x25164a286ba92af 0x1b3a4acc4cb0c8d 0x1ad40da495b91de 0x191a35ac6d90cf2)) (q (w 0x1dc431c495d898e 0x1dc24afc4a90ce2 0xf9425049618ee6 0x1dfc3ab496389aa) (w 0x1aea4b2c61d0d9e 0xc6c31c46758cea 0x19e43be86468d77 0x160c49849678d9e))) (q (q (w 0x1a8e3b686a292d3 0x1a2602f80ef0d12 0x25ae32384230c89 0x25b633987630c49) (w 0x25be3b187650de1 0x19e44b8c75f0c49 0x1dac35049738efa 0x1d8a4bac6c90d43)) (q (w 0x1dfc37649778ce6 0x24fc32246d98db2 0x25e63b98728927f 0x1b424bdc9730c85) (w 0x25f637786d18ee6 0xdd24bfc5390c51 0x91c03949818dde 0x26162f086509307)))) (q (q (q (w 0x16a4290498789be 0x13dc291498989ee 0x263627b851e9317 0x2364369498f8b52) (w 0x7400d89469323 0x26564c886389327 0x1ae24cbc94f0e4d 0x16f432146b98eca)) (q (w 0x1af633b86bc9333 0x25c433c87311315 0x266e07e831292e3 0x18d24cec26b0519) (w 0xe241e0499f8b06 0x268e4c987ae9343 0xbc24d2c61f0ad9 0x19bc34849a78642))) (q (q (w 0xc6c178466f80be 0x26a62c186368d23 0x14fc32e49ab8636 0x26be49a8726935b) (w 0x18b24d8c2dd0c5d 0xd3432349b385ba 0x26de1958948936b 0x1dba4dcc5c71235)) (q (w 0xad431749bb929e 0x26fe4dd8634937b 0x18aa4e0c2b50c59 0x1d8431249c385ba) (w 0x271e1a68644938b 0x14ba4e4c57d0f65 0x131c4da49cb8b9e 0x14cc2e881a6939b)))))) (q (q (q (q (q (w 0x273e00983bd0a5e 0x14c24e5c3bf1395 0x3424e8c5d1034a 0x13c19c49d3813a) (w 0xffc1d643398676 0x1dac384433b8716 0xf441e688f48e13 0x122424380e701d6)) (q (w 0x1caa4eac1d703b6 0xe844ebc51511b6 0x276e055828a93b3 0x18d24eec32b0c71) (w 0x198c33049df8afa 0x198e46f867c8cc3 0x1d8a33ec3a10a29 0x19ec023476391b6))) (q (q (w 0x9b418b82888cf7 0xdd246fc2cd11b7 0xd2c1bb49e1862e 0x9ac15649e38292) (w 0x23f647e805e93cb 0x1db433249e7829a 0x27a62bb85148ccb 0x24fc36e49eb89f2)) (q (w 0x15f431b49ed8556 0x9f413f801493df 0x27ce0cc852293e3 0xab24fac4b30c69) (w 0xe7c28a49f78686 0x27ee2d9852093f3 0x17ca4fec43d0bf9 0x236439549ff887a)))) (q (q (q (w 0x28060d685f491b3 0x145a501c8d913dd 0x1dd4502c6730e56 0x28262d9851e940f) (w 0x1df433c87270a2d 0x19de33b86f49417 0xd1c4ac46f586ea 0x28361f584a092b3)) (q (w 0x145a507c3eb092d 0x1ca428b4a1189f2 0x18aa394c7610ce2 0x168c3214a1385b6) (w 0x285e2cf851e942b 0x188250cc2590be9 0x38a0b7c16d02de 0x9640db4a1b85ba))) (q (q (w 0x287e18a8638943b 0x1f2c3c885071231 0x28860cc88069233 0x143e00780110a1d) (w 0x1d5e33c87570c39 0x1482511c31705e1 0x1312512c4f70336 0x15aa513c04d0092)) (q (w 0x207c4118a298a0a 0x24ca515c5a90b46 0x28b60bf828912a2 0x1e0c517c7650e69) (w 0x1b763b286dc9463 0x26d41558a338f06 0x6642904a35869a 0x28e6055828c946f))))) (q (q (q (q (w 0x190a51dc5750a29 0x28f639a86730f06 0x204a51fc5650625 0xe441e04a4188ee) (w 0x29160bf89309487 0x1172287c50f0c41 0x2ec1734a47872a 0x290441542e385c6)) (q (w 0x13426b84c285cf 0x2dc1504a498092 0x293623c88129497 0x285a523c0a3148d) (w 0x9ac1444a178762 0x25060628940949f 0x4404b83a908b9 0x1f2c026879101a2))) (q (q (w 0x14344944a5180c2 0x168427f851e9253 0x29560bf828894a7 0x1dd2390c9610e41) (w 0x295e31c896d92da 0x184a52cc7630c49 0x26ec3214a5b8cb6 0x18e252fc63514bb)) (q (w 0x2ec0714a619376 0x299613d830c94c7 0xcac18d880b101e 0x19e43b78639062a) (w 0x1841b589b50efa 0x15aa533c83300c6 0x299c4174a698bda 0x29ae3bf874894cf)))) (q (q (q (w 0x29be2f98a6d8efa 0x184271849314cd 0x292426384a300ca 0x1dec36b82889493) (w 0x29c631c817f14cf 0x1f2c06c809701a1 0x24d43b74a7380c2 0x29de27b89f294eb)) (q (w 0x1d8e31285830ec5 0x29e633887710c69 0x29ee41185c70c25 0x1cc433c876f0c69) (w 0x19c43b889dc8cf3 0x267e251899e94fb 0x18e253fc2cd0c49 0x26541444a818642))) (q (q (w 0x1fc16e8a62932b 0x15940fb4a638102 0xb0c2518a569507 0x2a1641783151056) (w 0x1e4448c88f70bd1 0x2a1e03280630f96 0x1284189856707d5 0x1884543801101fa)) (q (w 0x130c54286590cae 0x2924032804d0092 0x159c13d833e8acf 0x1d8a2b3c04b0092) (w 0x202c15e88270946 0x1282542c82f04f6 0x2a261f388f90612 0x2772542ca851055))))))) (q (q (q (q (q (q (w 0x2a1c3104a8b92da 0x2a0c3104a8781fa 0xc345438101001e 0x12432b8a850616) (w 0x292403180610096 0x247c2aa4a838ace 0x12c0b781f6923f 0xb0c545416f80c6)) (q (w 0x5bc185827b1016 0x171c32b416f8946 0x2a0c417816f150b 0x5be2b38a491056) (w 0x15743108a891205 0x2a0e3e587910aca 0xc2c481859d1511 0x13402587911506))) (q (q (w 0x1452541ca490f96 0x28c27c845d072a 0x19cc369872b0516 0xadc195863f0eea) (w 0x1884134827b1016 0x2a2641185790946 0x2a2430f8a870619 0x195c26184c51506)) (q (w 0x5bc32c882f104e 0x292402680490ace 0x17cc21e881282df 0x18d43b886710e96) (w 0x207c41185a10af2 0x3f450645679232 0x1342b38a838022 0x159e52484a300ca)))) (q (q (q (w 0x19c4160814f1301 0x18fc53187711006 0x15a41888315067e 0x23dc07e84a10b06) (w 0x1e44413865f0ace 0x292425187cb0096 0x12402684c5105e 0x287c18845678c3e)) (q (w 0x23dc07e84a10ad2 0x292425187cb0f22 0x19c43b8861f105e 0x277c41148f78ec2) (w 0x1d84338877111ee 0xb0c312882f0946 0x29242b3891b1056 0x159e0b7864d0682))) (q (q (w 0x1b4c14580a308b9 0xe2c31c87750ce6 0x202c250832b056e 0x9a4481827b060a) (w 0x1e4426285670c42 0x128c3e5804d0092 0x159e417816f1492 0x130a338c5790c69)) (q (w 0x159e02680490ace 0x1f2c05d80b701a1 0x1c94391467380c2 0x1d4439b851e8e47) (w 0x1a2e345805e8e6f 0x148247bc5771421 0x1d443a749819442 0x287e0d085308e9f))))) (q (q (q (q (w 0x2886024804d0985 0x191a515c59f1455 0x26d2543c98f1462 0x119a3bec77f0efa) (w 0x2a2e1568a89818a 0x1bca4c0c53f1301 0x160c33e4a8d8e9e 0x27c07f467d89ee)) (q (w 0x29240b78654813f 0x2a3e2c185f282df 0x2836008809b1419 0xab2370c6f70dc1) (w 0x263a548c7750dba 0x2a4233cc5830cf2 0x2a4613589dd056e 0x1884549c5690941))) (q (q (w 0xab254aca830626 0xc6c13883750db2 0x53c1608a95101e 0x184032804d06d6) (w 0x314417864100c6 0x203a54bc4670136 0x2a5c1a08357152a 0x119c04d8065009a)) (q (w 0x19442b38364952b 0x283425085630cae 0x26c54a88330c42 0x298c40180d113a6) (w 0x1843e58065009a 0x20ac524846700c6 0x158e5108a271482 0x290a2b3ca5108cd)))) (q (q (q (w 0x159c06586211232 0x289c23287cb00ca 0x2a422b3ca4908ce 0x5bc4198919869a) (w 0x240c1c784a1060a 0x31423287910f96 0x128c5108a4908ce 0x203c1a18a9082df)) (q (w 0x158c405856702de 0x29242518467018a 0x1cdc3c2416f905e 0x159e3b2869e8ac7) (w 0x18d234fc7650e55 0x29e43a5472b940e 0x1f2c4f847378be6 0x9642fe49038f22))) (q (q (w 0x281e136828893e3 0x1452506c65f0ca1 0xfaa4d7c51f135e 0x25441444a218716) (w 0x1a1e3b58686944f 0x290627b84f91165 0x289e0bf8a271489 0x21da521c14308cd)) (q (w 0x292643c8a4588da 0x2946010802508b9 0x298e2ea83610ca5 0x25fa4c1c0351305) (w 0x1d6430e497f8cb2 0x29e632c86288eb3 0xafc13883430555 0x1026204843e952b)))))) (q (q (q (q (q (w 0x17ca54bc31b10fd 0x2a6621e85a10af2 0x1cd2489c9130511 0x29bc474493f927e) (w 0xda4036836694df 0xda60a3846686cf 0xd5c1784a9b8286 0x1cd42904a9d84e2)) (q (w 0x13ec1d247358eca 0x1c0254fc5170a36 0x14c2cc47018ed6 0x45c48045978b2e) (w 0x1d2a08bc3130616 0x2a8631b859992c2 0x13dc2904aa38bea 0x2a9e1f18392954b))) (q (q (w 0x1cc2554c47b1079 0x160c551473194d6 0x2aae26b865694d7 0x1192556c4a90ec5) (w 0x15e444e4aaf898e 0x2ace13d830a9563 0x190a55ac1f30615 0x8441854ab78b66)) (q (w 0x2aee4dd86369573 0x63a55ec4a90c69 0x4540614abf82c6 0x15dc44e4ac18132) (w 0x1bee3b686fa9587 0xc2a562c0a30515 0x8a41554ac783e2 0x1d7437e4ac98456)))) (q (q (q (w 0x26964d2830a8dfb 0x18c2332c665000d 0x26ec3384acb8a7a 0x2a842f94acd942a) (w 0x2b3e25488989543 0x18da568c4771111 0x1dc44d44ad38af2 0x1c7c34147718ee6)) (q (w 0x198c2c44683808e 0x2b5626886468b13 0x8d41554ad786be 0x12d40234235846e) (w 0x18dc31a83330662 0x2b6e199863895b3 0x2b5c2c48add896e 0x1a1e343805e8b13))) (q (q (w 0x162456b866315b1 0x1522c4c5af0b62 0xc32331c5930b2a 0x1dcc39e4ad98282) (w 0x1b4e3b286d28e7b 0x158424f4adf8512 0x1cfe3a8873e8ac3 0x15aa570c53d0c5d)) (q (w 0x2b8e1f285050bb2 0x19121e1c3c30be5 0x14c19f4a6d94da 0x2b9e09284c515cb) (w 0x2ba60a782cb06e9 0x288219dc0250675 0x845604a2187fe 0x636011818c9583))))) (q (q (q (q (w 0x63a0c5c0230315 0x941d7418f8046 0xea601283a8875f 0x6a21d6c0250759) (w 0x2040a841a9806a 0x646011819082a3 0x69a133c08304cd 0xcc06841a7806a)) (q (w 0x247601b891c81a3 0xea0fdc1fb125d 0x20c132403b8062 0x30e01080c284cb) (w 0x2fa060c0210181 0x21421f40218042 0xf6018803c817f 0xf02012c0250755))) (q (q (w 0xcc4e943ab806e 0x10fe01b89a08783 0x2afa204c0850811 0x741d2492f8422) (w 0xede01783b6874b 0x60a0cfc02d033d 0x6405741838036 0x96e03d825a815f)) (q (w 0x322492c5051249 0xdc49540c98056 0x268628489d09257 0x273a471c02d11c5) (w 0x13dc4d749cf801a 0x1cae2c1872a935f 0x1a069c2bb01a5 0x19ac00342bb8cd2)))) (q (q (q (w 0x1e33680068cd3 0x11a335c681008d 0x1a14023466d8cfe 0x19fe346805e808f) (w 0x57a02fc68f00bd 0x1aac0af46818d52 0xfee38783fa82bf 0x112a342c7130895)) (q (w 0x1d6c30e444b8e22 0xfee3a883fa8c3b 0x1ba2346c7250e39 0x1dfc38b468f8dee) (w 0x1a063bf86808d53 0x1c62355c7730dc9 0x1dcc0af46e58ee6 0x1ba63b9875882bf))) (q (q (w 0x1afa30ec7650c39 0x1db434a46bf8ed6 0x1b063b686c08d2b 0x1a7234bc75d0d2d) (w 0x1d74357469d8eba 0xaee3ae82ba8d5f 0x19aa334c7430cd1 0x1d0c33f466b8e86)) (q (w 0x1bde38f870a8cff 0x1a02fc71f00bd 0x1bac02340078dd6 0xce0198014808f) (w 0x52035c06b0029 0x9c00a46eb8f12 0xc60188014804f 0x5201ac0350029)))))))) (q (q (q (q (q (q (q (w 0x19c00a4037806e 0x1a6034801480cf 0x52385c7c90029 0x1f9c00a470f8f96) (w 0x1c4e3ed80148e23 0x5238bc7d30029 0x1f3c00a47198fd6 0x1c7e3eb80148e3b)) (q (w 0x52392c7df0029 0x1ffc00a47438fde 0x1d663fb80148ea3 0x523adc7fb0029) (w 0x1fcc00a475d8fc6 0x260048072802b 0x1ca005c00b00e5 0x7c01d400d801a))) (q (q (w 0xf600f803c8077 0x1baa011c023125d 0x1e2c0134017802e 0x7e00f8030804f) (w 0x1c3a018c78f0e15 0x1eb438840738f22 0x1c2e3d087128dd7 0x1c62387c7990e2d)) (q (w 0x1e5438e47118f62 0x1c5e3ce871e8e27 0x1d0a38cc7a50e49 0x1f143a8471d8f6a) (w 0x1c963de87588e3f 0x1d723a1c7c10eb5 0x1ee400a47518f52 0x1d6628389ce802b)))) (q (q (q (w 0x15ca3adc17d1261 0xe4a10ac56b042a 0xafc1b9475d87ce 0xb2452a47658686) (w 0xea422b476b84da 0xf9c1ef84910edb 0xa7410e818a8ee7 0x103c230477f853e)) (q (w 0x5fc49c4461881a 0x15ac10a859c8f13 0xdc01a85368f17 0x1e4602880fe8f1f) (w 0x1e243cac9910c6d 0x1e2a3d0c3210b06 0x18823d6c38b074e 0x48c22b47b184fe))) (q (q (w 0x130c22b47b588ba 0x143400a47b98f6a 0xb0441a47bd8a16 0x1fc01e47c1857e) (w 0x18840b2829a807b 0x141c297416584fa 0x211c23c88928f93 0x11dc23d883a8f97)) (q (w 0x142c31047cb8f96 0x143413e86208f9f 0x218453b88ba8fa7 0x1f6e23c88968faf) (w 0xd5c32347df9096 0x160c2be88bc8fc7 0x1fae27c85148fcf 0xc6c4f747ef8e3a))))) (q (q (q (q (w 0x14523fbc8c30fe7 0x1ffe52087fb8afa 0x3fa497c7eb1185 0x16842a949cf8282) (w 0x274e2be88c293a3 0x344234492f925e 0x29de25488a894ab 0x13ca4fdc4ff13f5)) (q (w 0x2a6441d4abf829e 0x11a2575c8451082 0x7d2576c0370066 0x10b4577c573042a) (w 0x198c2b54af180e2 0x7cc331856c95e7 0x2bde0d2853695eb 0x2142458c4a91161))) (q (q (w 0x10e447e4af988ee 0x7cc08b4afb8876 0xd0c18d837295fb 0x137c270800c95ff) (w 0x2c0e25488ac9603 0x2c1622e838908d1 0xaaa583c1e50add 0xc5c3b54b0984e2)) (q (w 0xb1c15e884c8ed7 0x2372586c6251617 0x259c3b54b0f8d46 0x13dc3744967868e) (w 0x2c4e27b889a9623 0x2c563f186e90f01 0x1ba258bc69d0d15 0x2c3754b1984da)))) (q (q (q (w 0x1bae40d800d0012 0x18aa40dc6970cd9 0x19a434c462b8a72 0xd6447e4b1b815e) (w 0xd5c156435986b6 0x2bc34b86a4963b 0x22c0948b1f81de 0xbc45748375020a)) (q (w 0xb241b94b218516 0x94447e4b2384b2 0x2c9e33b8786964b 0x1b9c38d89d505dd) (w 0x1c26384867a93ab 0x2ca645e843d111d 0x112422380e911c1 0x2cae0cc89fa91c3))) (q (q (w 0xa22380c7010df1 0xdca18ec31d02f6 0x16cc4bd4b2d84b2 0x2cc622386e8965f) (w 0x291c14645038a06 0x2cce4bc86d10a32 0x2cca59ac4791095 0x1fa447e4b3782fe)) (q (w 0x168c2f94b39903a 0x11e44244b3b887a 0x1d0259fc895167b 0xaea2c8c591008e) (w 0x131c54447418892 0x20f423c88889683 0x110c22286609687 0xc76136831c968b)))))) (q (q (q (q (q (w 0x23a25a3c68f0f0d 0x17142974b498b46 0x2d3623688649697 0x2c7a5a7c42d1441) (w 0x1a5c3454b1f8116 0x22c0828251015e 0xbc41b98ae906ea 0x8c434441058516)) (q (w 0xd1c18b8b208d13 0x1aac3c186d304da 0x2c863c386770f02 0xa2c5a8c0a308b5) (w 0x5fc28d4b538da6 0xd1c18b810496ab 0x10ec2f9410584da 0x41c17845858b0a))) (q (q (w 0x2401a4b578516 0x89c5874b59801a 0xa2c1b9808b01de 0xd1c18b82f105de) (w 0x1aac3c186d304da 0x2c3e3c386770f02 0x9b418f80ad0515 0xc5c0a48374863f)) (q (w 0x14340f4856c96b7 0x2d7e4be828a96bb 0x77a5b0c0ab15d2 0xdd249dc0ef1276) (w 0x2c5c06444ed89da 0x22fa58bc2ad046a 0x1ec0dc4b6389f2 0xc5c5b041b980ee)))) (q (q (q (w 0xab45a0864696c3 0x1b445b2c6db0f02 0x9b41a3876b16cf 0x27044654b6990be) (w 0x2da642f8b6905a2 0x19925b5c16703e9 0x2122221c443088a 0x2da44674b6d88e2)) (q (w 0x2d4e5a9878296d3 0x21ba333c4fd0ccd 0x21ca5b7c86d0b46 0x1b4c3c44b6996d2) (w 0x2a045b9c77516e3 0x110a5bbc4b316eb 0x13dc5164b7982f2 0xa2c05380ee945b))) (q (q (w 0xa3a5bdc26d063e 0x153c0ef40ad815a 0x1a9c30e86c516fb 0xa2c5bd8175089e) (w 0x1b4c1368a07063a 0x120419082c90462 0x134423688510eea 0xbc417786450c8e)) (q (w 0x2a043b786e3129e 0x113e13683210966 0xc7410089430d9d 0x3bc053828e8d8b) (w 0x153c0ef804502f6 0x1b8c17882ef02ba 0x1dd43b786d30c3a 0x2dc4373404584da))))) (q (q (q (q (w 0x9b4190823105de 0x2da41a3844e82f7 0x21841648b76889f 0x3ba227cb69089e) (w 0xa2c335808b0d4e 0x2fa2a7c26d063a 0x15340ef46e787be 0x250e2d988b68a9b)) (q (w 0x2d460bf8b51051d 0x2ba5b8c8d90c6d 0x9b4362481b9036 0x1aac2a782f08d8b) (w 0x19143c187810da6 0x1b1447d88dd02f6 0xc845408637096a 0x5ee26784d104da))) (q (q (w 0x5ec362c96116c9 0x20543d3848104da 0x12d42a74b778fc2 0xab454082f10262) (w 0x1b4c36e89610d56 0x2ddc32387830f02 0x1e9c240826d0642 0x1b8c5ab454f902a)) (q (w 0x2b743ba876f0da6 0x9b4190854f16af 0x1394540454f8592 0x9b41908b5696ef) (w 0x1b6c35582f096af 0x2ddc5a9864696ff 0x9b41908a810946 0x2dce2a78b7316a7)))) (q (q (q (w 0x2dca5c0c00b0e49 0x22c3444b738572 0xa2c17882ef0c8a 0x1dbc36986e3129e) (w 0x13442678b770eea 0x1f44402826d0642 0x1740ef4b7796ae 0x1b1c35380ef13de)) (q (w 0x22c25a86830cd6 0xbc417781fd02ae 0x1aac503828b1502 0x1e0c3c086d312c2) (w 0xc845ab8b770c8e 0x2dde3cb880504da 0x1c3a5c1c62d10b9 0x2c2c5c14b858016))) (q (q (w 0xd1c5b98b77056a 0x113e227848116d2 0x4c6098809101dd 0x12d433586a7055a) (w 0xbbc54086370402 0x23bc371877b05e2 0x2d5c3c486cf0dae 0x9b45b483210686)) (q (w 0x218441887c30902 0x113c43082c9089e 0x2a044dd8646889f 0x191a585c4a90996) (w 0x1b5c4a7877b02f6 0x1f9440c87890d9e 0xd1c5ab8b0b0f56 0x2c2a0bdc44f16d2))))))) (q (q (q (q (q (q (w 0x5ec5b9c855068e 0x2b3a0bdc44f16d2 0xae40bd4acf8966 0x5ee2278b6916e6) (w 0xb2443088b116e9 0x2da4227817b10c2 0x23742c688fa82f7 0x18344e586e6889f)) (q (w 0x21bc28285390ad6 0x16ec2d8886b10da 0x1e6c227859f0b7e 0x13442ba88090faa) (w 0x2c38b444f899e 0x1b9e4058009001a 0xdd25b9c27116c9 0x2fa5bac31b029e))) (q (q (w 0xc942274b7787fa 0x113e31c86350646 0x18925c1c95910d1 0x18da479c19911e6) (w 0x2e261918b878b1e 0x1aec5c5c4e50fc5 0x1dd44bb8b0c971b 0x2da443a8871171a)) (q (w 0x2c344384b8d82f6 0x5ec5c6878312ee 0x25844e08b72971b 0xd5c3f188e9089e) (w 0x27061a38b74889f 0x1d6a58ec2711639 0x2e2c227475b8b1e 0x5ec5b48875171a)))) (q (q (q (w 0x2e2e4b086ba889f 0xad415681310d21 0x19ec350862d04e2 0x12dc25a88090f36) (w 0x804177413186ae 0xd5c09883230c6e 0x25843558b8b04e2 0x113c3c187810dba)) (q (w 0x2da443a8481171a 0x2e2c3c0413182f6 0x4c443484a91706 0x4c65b4817b10ea) (w 0x2d820bdc1d50ad9 0xfe447d444f84da 0x29c09a86888d23 0x9b414582f105de))) (q (q (w 0x18944788b088d13 0x11dc44a46a18332 0x45404c802091e3 0x2da60a0849e96c3) (w 0x116a5c1c0e70911 0x14343104b8b96c2 0x2e3e1648b20971b 0xd1c5c8c31715d1)) (q (w 0x2e0e2558b829727 0x4c25cac697015d 0x2da424b4b978cb6 0x2e2e5c5849e96d3) (w 0x2e6622d8b610935 0x127a5cdc3890751 0x1bb40824b9d939e 0x2d945b388ef0d56))))) (q (q (q (q (w 0x119c06282b9055a 0x191c4b584c709a2 0x20b43fc844d04da 0x11342408347171e) (w 0x198428181de820b 0x2e3e05786930d7e 0x2c8a5cfc4f70c39 0x9445c74b23862e)) (q (w 0xdcc0ba80e701d6 0xc7417782f11726 0x1aac33b8a070516 0x1e0c3c087870da6) (w 0xd1c18b82c90c8e 0x1fe43df88af0996 0x416136844d020a 0x2252128c703076d))) (q (q (w 0x1aac344431d88da 0xc7c58788e916ca 0x132c26884cf16ce 0xd1c18b82c912ce) (w 0x4143fc882d1146 0x113a082c85f04da 0x11e4448431f8596 0x1a26251845a889f)) (q (w 0xc844d447038146 0x26a603e8afa92cf 0xa3a57dc4a91501 0x2662587c0190036) (w 0xed62de83b50ac6 0x258454084a316a1 0x191c3c187810da6 0x158e190826d068e)))) (q (q (q (w 0xb3c3bd867716e9 0xbc2167c2cf16a6 0x1b4c371828b163e 0x2d5c5a987750ede) (w 0x13441a382cf0592 0x9b422685630996 0xa2a167c1050642 0x264454045639322)) (q (w 0x3bc0ba80ac9323 0x1a9c02284450886 0x17c33f88dd0d8e 0xbc43ba86d3161e) (w 0x1dbc37182ef0462 0xb4159404584da 0x153c44c40ad8056 0x1ec3b241759616))) (q (q (w 0x191409a80ad008a 0x19dc178864712d6 0x1dec36e86e3129e 0x12cc54087750ede) (w 0xb3c1a38b0b02ea 0x116082832104da 0x2b619087710f01 0x16240bac9610db5)) (q (w 0x1c3c0a9819f0566 0x1acc2828621013a 0x216442b83bd018a 0x16a423284670d16) (w 0x131c26885b10b46 0x2b4323896b0c8a 0x1f443cb880504da 0x1541ff849e815b)))))) (q (q (q (q (q (w 0x182c14781730446 0x115c31780a30172 0x15d407281d508b6 0xbc417788350946) (w 0xad41658a810c6e 0x2c8436989610d56 0xc8413687830f02 0x21542268799100e)) (q (w 0x13a4376837482a7 0xadc1568a9111de 0x191c2638467018a 0x2b442d833902a6) (w 0x4c417483471616 0x4141908b9704da 0xadc5bd40ad808a 0x4d411888dd0d46))) (q (q (w 0xbbc323896b0c8a 0x253c1a38b0b05e2 0x1dd43b786d30dc6 0x2b442984b31502) (w 0xc8402288050fa2 0xa2a022c26d020a 0x5742a640ad8da6 0x4d60b9890a820b)) (q (w 0x23340a9c477112d 0x8c623788a482bb 0x233a159c14f015d 0x5b43c742cf808a) (w 0x141431088d70ada 0xe544a388bb0b8a 0x1f1434484570166 0x1f7c25988a50946)))) (q (q (q (w 0x2a0431b87f70aea 0x1b5436b872d0ef6 0x1e840bf87891192 0x13ca221c8610642) (w 0xb24221454d8e42 0xb3e0228861059e 0xe2c221c3ff0751 0xb540a783768a9f)) (q (w 0x19fe16788728b13 0x24c2390c47710c9 0x1dc64c485831402 0x1e6625b83250c71) (w 0xdca098c65d0261 0x251c29081ad035e 0x27020d7c86b09ee 0x13bc1ba47a185aa))) (q (q (w 0x14e431747c5856a 0x15ac0f488fe8fef 0x235c38b850d0ada 0x1fdc43585b310da) (w 0x202c3ce859f0f8a 0x2e40598457068e 0x1e7641b84a308b6 0x1e743e287f7035d)) (q (w 0x21a43d08457072a 0x12cc254857510ce 0x19dc35d86370946 0x1e1c34f8a2f12c2) (w 0x213432387830f02 0x2dca0d7c3470636 0x10ac21f479d857e 0x36407f87f70932))))) (q (q (q (q (w 0x25c5cc80cd0172 0x116c233845708ca 0x126625184b310ce 0x126435d89610f39) (w 0x6bc26384cb10d2 0x19fc5cb8131068e 0xba41678875109a 0x6be18b8b2c8263)) (q (w 0x6e2167c5a30c89 0xe844f5449982fe 0x1e762d886448cff 0x1f1603e807b0bf5) (w 0x27ac47fc9971429 0x28542d488b29217 0x5fc47b4a018c86 0x276e16589da91ef))) (q (q (w 0x121a347c68f0ef5 0x17f2585c76f0d52 0x1f403d8b0f8b06 0x55c0fe81de963f) (w 0x2cb622084889643 0x10fa5a8c39508ad 0x14c25a9c4690862 0x340194b578b8a)) (q (w 0x187c5774b678016 0x163c1cc88f495df 0x9bc28b85190b1a 0xa2405480a50c32) (w 0xb2c369869f0522 0x8cc1574b7b8656 0x4e446e4b8f855a 0x142438e4b93883e)))) (q (q (q (w 0x4f40684b978a0e 0x262439885f49733 0x16a42c182330456 0x2e8e25184569743) (w 0x19f431a8395102a 0x1d2c34f89610a2a 0x13dc2c187c50e9a 0x2e8447d8b92974b)) (q (w 0x1914104839f0226 0x14544c986350c6e 0x1a7c4b0894f1262 0x160c3a6874b0e92) (w 0x2e4e01785a909ee 0x160c5c983c90be5 0xf262d48ba50b52 0x1a7c3a783c30a29))) (q (q (w 0xf2432187830f0a 0xf0e2d484f70b06 0x1a0c35888e50305 0x8240aa83f50226) (w 0x1dc431a86370f8a 0x24c428a89931312 0x1a7c51789610e9e 0x160c3c187810f0a)) (q (w 0xeda1e4c5a909ee 0x1dc620f86b186fa 0x1cb43bb84e70c69 0x19bc38387710a2a) (w 0x13dc2c187c50be6 0xbc3228ba10272 0xf24321841f0786 0x114c1d241398b52))))))))) (q (q (q (q (q (q (q (q (w 0xdf412883f50df6 0x1a7c4b085150c6a 0x107c09c874d0e96 0x190c27b85830786) (w 0x17ca09cc5a90792 0x19e4517874d09ce 0xf2432181390a3e 0x4e62c184f70b52)) (q (w 0xf0e27e826f0dd1 0x2d2a1e4c331170d 0xfbc1d244538a0a 0x19e630c828889cf) (w 0x1bee34f86d30a2e 0x1c1e197814b06f1 0x14523b8c9790e95 0x5fc37d499396a2))) (q (q (w 0x289a5a5c32b0592 0xc4a513c26b0656 0x1b6a5a8c30d0426 0x3dc24f4b878dd2) (w 0x2e8605d829c9727 0x542508c1811421 0x10b424f413b8276 0x2e9e3ab876e974b)) (q (w 0x1d925d4c5830029 0x1dd431b476584b2 0x1e563ca828a9757 0x1e94528846d0f51) (w 0x1ea62598a808f4b 0x18b2528c2590361 0x13f43304bad85be 0x1ab40c14baf89f6)))) (q (q (q (w 0x50418746ad968a 0x1ca43124b45828e 0xaaa5d8c17f0e53 0x7c42b64bb3869a) (w 0xd7411a8644976b 0x16bc2678642846b 0xddc085837286bb 0x2b561ad8ad48217)) (q (w 0xf4a1a2c34516b5 0xfd431a4b5b86fe 0xab409b8646976f 0x16e4343413786be) (w 0x2ee60d3853686bf 0x27725ddc53f05c1 0xa2c3698bbd8eea 0xcac05584b3177f))) (q (q (w 0xadc1a189e08157 0x2f06195837293c3 0x19dc14482ab035a 0x1e0c3c386d30dba) (w 0xcac1a6826b056e 0x7c41b083129787 0x2f1e125836a978b 0x1bba5e4c6b3033d)) (q (w 0x107c28f4a7d94fa 0x2f3629d85309797 0xdca5e7c4b313b9 0xc9c14482038406) (w 0x2f4e21e85fa97a3 0x1ba25eac4ad0c71 0xdca222c275088a 0x1bba5ebc2330452))))) (q (q (q (q (w 0x2f6e31b8bd992c2 0xcac5514bdd86e6 0x180c32a4bdf84b2 0x4bc3234be18cae) (w 0x136c32b412f825a 0x10d42b54be38bba 0x13ec28c4be5892e 0x16cc32244fb8732)) (q (w 0x2fa609c801497cf 0x11aa5f5c4d30c8d 0x1dd44724bed8756 0x163c196863697df) (w 0x2fce2eb865297e3 0x2fd628285db1769 0xa3249cc9911271 0x23d24c8c17904de))) (q (q (w 0x18fa0bbc17d02ee 0x141429b463f8656 0x2bb63d28aec97ef 0xa7415082db0315) (w 0x9ac489862497f3 0xdc2354913857a 0x7325fdc7a50066 0xffc1f44bfd849e)) (q (w 0x300620683a897ff 0xc3a513c2b9144d 0x2402601c1250232 0x1e9402a49018f4a) (w 0x198e3d2866280ab 0x1e3a08bc7a5022d 0x1e9401b478f8f4a 0xd63d28034806f)))) (q (q (q (w 0xca035c7a500d5 0x1e9403340338f4a 0x2bce3d28af280cf 0x2bf2034c7a500d1) (w 0x1e9457a4afd8f4a 0x2d663d28b5895eb 0x23f23d2c7a516cd 0x16844364b6784ae)) (q (w 0x301e15b82aa980b 0x2e9424d4c0984d6 0x2dc05e8100974b 0x189448a89ea9817) (w 0x7400d851a981b 0x69c29d859c803b 0x100c1c7852f0a6e 0x9f43c7827b15de))) (q (q (w 0x237228dc27f0a0a 0x19144b5812f045a 0x9f413f8aec95df 0x1dec33b84ec981f) (w 0x13b4272863889db 0x13b62c689f889cb 0x14ec4fcc1a30a61 0x1b4c33c85189823)) (q (w 0x9ec5d04c138d3e 0x1d062238740982b 0x305e207812500a9 0x306626c80f90935) (w 0x1e7260dc53d12a5 0x177c32b479d8456 0xcdc02a4c1d86c2 0x7cc2b84c1f866a)))))) (q (q (q (q (q (w 0x308e46b84429843 0x15aa612c5770aa5 0x2ec22d4c27871e 0x30ae1c68c009853) (w 0x29ea616c38d0751 0x21404185750afa 0x30be25989d894f7 0x30b422b846d102d)) (q (w 0x30c60b7804d1026 0x14524c0c93f1301 0x10f41d085f30ee2 0x1d2c4b086709867) (w 0x127a61aca990966 0xe341d64c3781fa 0x30ee5ec83749873 0x30f6396877711cd))) (q (q (w 0x275a61fca2f0a3d 0xcac14549d78b06 0x310e2c686349883 0xc42622c57d0a2d) (w 0x245428c4c4781fa 0x31261038372922b 0x125a1c8c3910755 0x108c2f94c4b87ce)) (q (w 0xcb41b944198832 0x313e18d8636989b 0x31464728b4b0ee9 0x95e2c582570be9) (w 0x30a2c5c25316cd 0x12407180e1012e 0x26d25b3c08100fe 0x12e431c4c539786)))) (q (q (q (w 0x188262ac32f0973 0x9ac1454c5784f6 0xdd262dc32b18b3 0x6a40e54c5d821a) (w 0x18bc0c78c5f8a7a 0xe242348a730ce6 0x115c22d83a90026 0x1fc031804b009a)) (q (w 0x205a339c16f0106 0x26ca539c67308e2 0x200c16f8b670cba 0x17bc320867314e6) (w 0x28e4401467385ce 0x7340e8817305be 0xadc1358c090326 0x1b74369808300fe))) (q (q (w 0x29ce29f89529473 0x205c0e6813508b5 0x9ac6048a390326 0x5bc041807f056e) (w 0x202a09ac6dd0da6 0xd343c1813512a6 0x191433988270a7e 0x25cc4e34a39869a)) (q (w 0x25ce51c882b0586 0x64c5d982690c41 0x28e6618853b0a62 0x26d25b3c38f0755) (w 0x3f40fa4c618996 0x1ce031804b00e6 0x1cc00781f301fd 0x126a039c0610092))))) (q (q (q (q (w 0xcbc33d49cd939a 0x26d434384e5065a 0x204c41784ed15ae 0x207c27b85bd0b7e) (w 0x1f1c03a878d1472 0x23bc3b08979069a 0xb0c312875f129e 0x19cc41389730b3e)) (q (w 0x74c0b081d089cb 0x2fba0b0c08300fe 0x318209ac34d026a 0x188251cc4a9137e) (w 0x7440b081a90a36 0x20bc09a880b05b6 0x14fc30885750b36 0x25cc2cf84e51056))) (q (q (w 0x12c0268673104e 0x214041807f00c6 0x240c31041359862 0x1882272cc3102c3) (w 0x127c4e786738612 0x441f384970ae6 0x1260b78c310092 0x1cd2272c60109ca)) (q (w 0x207c3c184f70332 0x18062cf85c50c8a 0x15d451c84e50dd5 0x1396030806300ca) (w 0x1db239aca6711c9 0x13dc61788170092 0x185429c881f1026 0x20c026816f09ca)))) (q (q (q (w 0x19451c86eb010a 0xd34300806100c6 0x201c2ba8c511016 0x2c941bb4049826a) (w 0x44c25a84e9065a 0x18dc56b89b512d6 0x25844a786770c6a 0x18943b0875f0ed2)) (q (w 0x16742cd80491056 0x12c3c6804d0aea 0xafc1a687c700ea 0x1264178135100e) (w 0x18042b583e702c1 0x202c024834d1862 0x1bac09a880718a2 0x18c032882f1472))) (q (q (w 0x29b450c404d80c2 0x27c4278837682c3 0x25843a786770c6a 0x9643c087850f0e) (w 0x15b41f38073139a 0x5bc0b0859f1456 0xd34618804d104e 0x12409a8807057e)) (q (w 0x1944178a390dd6 0x582026c06100c6 0x14e432d40738b46 0x16cc3088613103e) (w 0x190404280830b3e 0x754559880e82c3 0x18dc2aa83150636 0x19143c089610e7a))))))) (q (q (q (q (q (q (w 0x13e4039882702c2 0x3144405804d1046 0x18c320806106d6 0x20bc09a8807069a) (w 0x260440f404d8092 0x31c34541618a72 0xecc07082bb1006 0x148c1398275018a)) (q (w 0x1b745178bb30562 0x20403f80750f1a 0x119203ac34d0f8e 0x1bac263849716ce) (w 0x1d43c18c61136a 0x6640b085bd0b7e 0x189c40f881309ee 0x184c32d816f0a72))) (q (q (w 0x209c41186010c22 0x12402685830afa 0x18c0308065105e 0xd3432080850106) (w 0x12609a8807057e 0x13dc0cc893f0a41 0xb5c312404d869a 0x216618862080eb)) (q (w 0x191209ac20504b5 0x28c4324416194c2 0x816008802082df 0x2a92272c6b5055d) (w 0x8ce2df86450466 0x55627e81550a2d 0x13a61d084b313ad 0x18b2278c26b055d)))) (q (q (q (w 0x8ac12d44fd85b6 0x289a115c37506f2 0x29ec41346018b06 0x1ad602488330b06) (w 0x206040807f01c5 0x62a375c1f30ad9 0x5a40d4416382c6 0xb7c0e981cb0a7a)) (q (w 0x1dac144880702e6 0x18c62787750da6 0x2934401808300fe 0xcac15b826905ce) (w 0xb7c62f81d28edb 0x200c041807f00c6 0x1cd203fc2e7149a 0x63c03f880702fe))) (q (q (w 0xcac3b6880f0502 0x1b9c134804b056e 0x12e032806300c2 0x12a030c82f0d6a) (w 0x18432c88270b06 0xb9c0248833105e 0x12c16e80808097 0x186526880305ce)) (q (w 0x313c031cbd90ec9 0x196441788270636 0xb9c52688031366 0x9ec40780491066) (w 0x18414a807f100e 0x209a025c04b04fa 0x20bc2c186b50cb2 0xb9c02488330096))))) (q (q (q (q (w 0x13dc6174049810a 0x1860b481a68097 0x18da032c34d1811 0xcac533407f8642) (w 0x2ec16c829e8103 0x21626789988107 0x5a61a680d31369 0x1e520e9c31b0ec9)) (q (w 0x5244f342958642 0x1ad615b8a4e85cf 0xd5c58447358656 0x1e360058b588edb) (w 0x1e3a3e3c0491305 0x124004800d0016 0x2400687109007 0x2e5a403c0490016))) (q (q (w 0x26c5cc480b8a0a 0x204e2158b66901f 0x41240bc24116d5 0xdfc27341058402) (w 0xdfe2eb8bf68403 0x2bda273c50d1841 0x1744608481f8a12 0x209e27f8a089047)) (q (w 0x2aa415c43515e1 0x13e461240ab8596 0x20ce3d78b38905f 0x2ec23d6c38d0f59) (w 0x1904022490385a2 0x5de00d8176808b 0x27624b9c6410261 0x144260498189ee)))) (q (q (q (w 0x1c42f344bf897e 0x45402a44c18bca 0x160450845e58092 0x1ffe2a487fe8bcf) (w 0x25ca022c2850089 0x2b3c31a49738356 0x1e36024878c9307 0x2ac41a49cd8492)) (q (w 0x279e0a1891c93b3 0x28262ba856b0fcd 0x2c00680090e85 0x17743284a118092) (w 0x25f40d74a2b89be 0x48419f41af8ed6 0x46420584c492fb 0x293619d84a1092e))) (q (q (w 0x21aa527c46d1119 0x2112533c86f180a 0x11c44204a6d88e2 0x2ace27b851494f7) (w 0x1e9602480090f49 0x2bc6160834316e9 0x194257bc83710c6 0x279e024865513ce)) (q (w 0x2202592c09b01fd 0x160c4374b398b06 0x2d9e02784c496b3 0x128424b811901fd) (w 0x2e5e0a1836496d7 0x21f25ccc17f109d 0x2ec6440884f0c02 0x27da5f7cba70c69)))))) (q (q (q (q (q (w 0x10041f549f7856e 0x3016138886297ef 0x1323fdc4f90ff5 0x26ec3f14c118b66) (w 0x248a612cc4f1843 0x29744ef4c2f8796 0x23a44dd8c4e9863 0x318e107826498bf)) (q (w 0x26d2632c13910dd 0x31a631a8c679376 0x23a2635c13110c5 0x10945bb4c6d8f02) (w 0x31be0a180a0884b 0x2a92067c0cf00cd 0x174c3284c718326 0x31d62d9886c98e7))) (q (q (w 0x237263bc0f70621 0x44c10488fb09a2 0x277c2dd851709da 0x31e627c89ef0afa) (w 0x2c9263dc57910d9 0x178c32b4b25827a 0xa0c140871698fb 0x320629e853098ff)) (q (w 0x320e215838f07d1 0x3216286824303e9 0x15ba643c6950d35 0x1c2a642c56b190a) (w 0x1240058009001a 0x15ac12281f49913 0x12ec24f41f58ae2 0x16a40b789889917)))) (q (q (q (w 0x19245188aa482df 0x323612481a69313 0xaac0d8836d0511 0x1cbc47786bd0dae) (w 0x13dc0bf85190e4e 0x2b620d8c2b90332 0x25c068436d828e 0x2c92397c4670daf)) (q (w 0x252c24b8ad98232 0x2e12647c42f0942 0x313a5c2c049001a 0x324e4e08c9197b2) (w 0x3256110821f0545 0x325e10e81250679 0xab260fc049183d 0xaba64cca531222))) (q (q (w 0x24d447789f30c32 0x326e1a688c8926b 0x2e024c0c57d1301 0x31125c0c049001a) (w 0x47c22d4c4589f2 0x15264fc0bb193b 0x328602484bd0976 0x3400580370a69)) (q (w 0x1e36024878d0012 0x604498820d0511 0x240602489009947 0x247202ac04900a9) (w 0x12401d491d8092 0x24ae024892a8077 0x45a331c0490cc5 0x12458041178092))))) (q (q (q (q (w 0x36024800c9603 0x2a004c0490011 0x124579400b8092 0x2bf60248afc95e7) (w 0x305a57ac04915e9 0x79c18540498092 0x9cc0ca8bb2982f 0x8241014195857e)) (q (w 0x8361068c488407 0x13e44f7857d123d 0xa6c17182a0923f 0x31261e688fc85c7) (w 0x29fa652c5e30ca5 0x2a653c78312ee 0x160c55e41ef83de 0x187417585549953))) (q (q (w 0xbae3c187810e7a 0x16220c3c1870535 0x28f44fd4cab84b2 0xc8c47a4a3d8b66) (w 0xbcc13b8279064a 0x434348427785ee 0x23944ee820715de 0x1dd43c18bc106ea)) (q (w 0x152103c32b0de2 0x126c24b80f707be 0x484206805484f3 0x88a179c45b08ae) (w 0xd7a191c60b0c0e 0x258455e435f8b76 0x142428380328c17 0x2dd44af86ee8d23)))) (q (q (q (w 0x149c23548f58636 0xda4afc78d1006 0x32b61de83bf0012 0x19b2551c2591545) (w 0x86c13246af8d5e 0x1e9210dc6150c1a 0x1c7a2ecc5db0bb2 0x184a657c009001a)) (q (w 0xef429b4cb1847a 0x32d64e685329967 0xda65bc32b06e9 0xf9c2b54cb9877a) (w 0x2f362e68bcc9977 0x32f622e87b50041 0x1fc65fc68f05e1 0x32e429b4cc18642))) (q (q (w 0x33165ec8b229987 0x11aa663c247034d 0x3343d2446b8196 0x119423383bf1993) (w 0x333630f829e9997 0x239a667c5d70cad 0x126a668c2cd12da 0x172c3d24cd381f6)) (q (w 0x288424f4cd58b92 0x2c6574cd7974a 0x16de2db8520995f 0xd4e1a9835511b9) (w 0xd56552894d0c49 0x25360bf82c90369 0x198c63bcc1f18ed 0x336613d856d0b26)))))))) (q (q (q (q (q (q (q (w 0x336e02a83df15e5 0x21b4606c2c31819 0x23ca66ec87110de 0xcec24b48f384d6) (w 0x2274485889e99bf 0x242c4604ce1914a 0x125a671c8c7119e 0x265c28a4ce589aa)) (q (w 0x1882674c64719cf 0x12542324ceb8a12 0x33965d28ce50856 0x210a676c2810c41) (w 0x180443a4cef95d6 0x6c2678c8611176 0x22e442f887304d6 0x24bc3b88a988363))) (q (q (w 0x33ce44b88c31176 0x61a67ac2db0535 0x66451e418785b6 0x250e4a188be99ef) (w 0x1ffa48ac9150c49 0x22dc4658be7132e 0x14246764cf9917e 0x22fc3fd88ca99f7)) (q (w 0x21b40bf885899fb 0x290467fc5190ffe 0x1e0c3234d018d3e 0xc7c4224d019a02) (w 0x30a681c88110de 0x30e06f80e10236 0x269a06fc9eb1181 0x1f9c28a40e184da)))) (q (q (q (w 0x37e06f88c6934f 0x45422d49a7934e 0x45407f49eb81fe 0x341e09c88809a0b) (w 0x12760a3813f0939 0x2332684c6771955 0x253c3b386470c4a 0x15b2685c7270e5a)) (q (w 0x2322686c24b0486 0x303646688c3181a 0x1f9c4608577118d 0x1e0c34f89a69a1f) (w 0x4c01249a78c8e 0xd841b1800a9a23 0x34560f681709a27 0x344400789eb19ad))) (q (q (w 0x143468649eb80da 0x1e824f5c9eb1a23 0x11ec4254b27964e 0x346632e862c9a2f) (w 0x346e0a3813f0935 0x339468d89eb0015 0x296a68eccfb13d7 0x34742a083a9080a)) (q (w 0xd8411e824b0026 0x27ac6728d1b0016 0x3476313816494b7 0x347e30984050751) (w 0x347468f81870a85 0x289a68ecceb0026 0x21d443088bb13a6 0x24ba513c1b11a02))))) (q (q (q (q (w 0x30f643a88c9187a 0x339a674c7e719d2 0x230446386470aee 0x289c29f8ce9119e) (w 0x33ac68e8a279482 0x92c1a0839514b6 0x125c2638281047a 0xd8466b82fd1442)) (q (w 0x27ac6728d1b0016 0x339468d800b1a22 0x144029833c93d7 0x3396202861294b7) (w 0x228a497c92f119d 0x4e44624ce788de 0x22ec4e9804a99d3 0x34064528897119e))) (q (q (w 0x231a688c7e70c6d 0x34024f4c8c113d2 0x18824d3ca41134e 0x135c1b34d1d871a) (w 0x341268fc33b092e 0x13e42744d218132 0x230c44b88cf1192 0x1e441d64d23914a)) (q (w 0x21e23c8c00d0012 0x189467e4d2588de 0x24bc323878312ee 0x1b744f24cfd9a16) (w 0xc1468e80689a17 0xcec4f5849f01fa 0x340124d1d9a3e 0xcec24e8cdf09aa)))) (q (q (q (w 0x347e182862099bf 0x5266fcd1d19bd 0x14f45dc4d1d8012 0x34a607e8aec9a4f) (w 0x13540064d2b893e 0x34be690845a9a5b 0x337e66f8cd7027e 0xa72698c405017d)) (q (w 0x16cc45c4d3385b2 0x2c9c3f14d359182 0x223c23c8842964f 0x220414a886e9a6f) (w 0x340048aec9a73 0x21d269ec4d51a77 0x31d44354d3f857a 0x2e665cc886298eb))) (q (q (w 0x33ce4678cf31191 0x3506510838b00d5 0x350e310838d15d9 0x351632d86130a81) (w 0x335c07e83051a85 0xd9266fccdf13d6 0x30d4433436580e2 0x21bc435886510da)) (q (w 0x288e1368a229a87 0x351e43f85791101 0x217a6a4ca31104d 0x2dbc43a497392e6) (w 0x25ce4b9888496df 0x33026a5c5eb1005 0x30d445d4cc184da 0x233c45288971192)))))) (q (q (q (q (q (w 0x9fc5254c359186 0x233469f86249497 0x242168c369a7f 0x24246a084969a9b) (w 0x353e23b87249a83 0x35461258b071909 0x1e4619d8791093d 0x10d461c80531909)) (q (w 0x35443c884971056 0x22da19dc33b093a 0x127646688cb19d2 0x337c1258c231aa1) (w 0x20ae697849a8f23 0x1e444f58d1b1a79 0x337c19d8d1b1056 0x246a7433b93d6))) (q (q (w 0x15bc183849e8f23 0x30e616186249847 0x312c642c90917f5 0xcec66f89eb19d3) (w 0x33c667888c89a5f 0x337c125854f1845 0x345764d4f8676 0x35342a78c23086a)) (q (w 0x353c66f89eb1a36 0xa8219dc33b1a5e 0x4fc07f49eb983e 0x18d44f44c238232) (w 0x128266fc97912c2 0x102c1d74c239846 0x28842504d2f8676 0x337a6a7c06f027e)))) (q (q (q (w 0x102c1d44cdf9a1e 0x308a6aac33b1aa7 0xcec6aa80110716 0x92c6584d5789ae) (w 0xd9e6ab83669963 0x355e2058b9b08c9 0x22e446586a110bd 0x1a3c17746a1910a)) (q (w 0x10d4006468f9502 0x21bc338886c9ab3 0x13540054d5b9502 0x356c6a386349abb) (w 0x3412585369a8f 0x356e0a384d50f8e 0x357e45284711095 0x20f26b0c131110d))) (q (q (w 0xf9c6114d6388f2 0xc6c3474c238022 0x359636c8caa8d1f 0x12442b584350bd9) (w 0xc0c17c82229acf 0x27ae13d89ea85f3 0x19426b4c4d708c9 0x35ae26b8d69123a)) (q (w 0x135469ec00b1a79 0xa040c64d6d88ca 0x1c46988cb09adf 0xa0c1408aec9ae3) (w 0x353a6bac6211ae7 0x7ac2b84d4f828e 0x196c6b8836a9aef 0x35541c48d4f1ad2))))) (q (q (q (q (w 0x347e68f84a09ae3 0x34bc6508d771ae1 0xe341c583670676 0x136c0064d719aaa) (w 0x356c2324d7986c2 0x12840a38d589ab7 0x15c468688d7060e 0x15026acc38d0716)) (q (w 0xe341c48d711ab6 0x8f41114d5b9aaa 0x9ec6b74d718486 0x347e6bc8d1e9adf) (w 0x8f43108d6f05f1 0x353c1c48d6d0a7e 0x356c6aa838d1ab2 0xcec6978ca106ce))) (q (q (w 0xbf426384a085f3 0xd044f58d71144e 0x289c0e2862c944f 0x91c29b865d0a86) (w 0xbe468f8d6d0496 0xe5469784551942 0xe2c6ad833b0816 0x35646a7838d0712)) (q (w 0x22f217cc3671aaa 0x22ca19dc8b50b66 0xcee19d85a90b46 0x22144398b911091) (w 0x18e44ef8a9686cf 0x20ac0378a20944f 0xd0c3504d1f892e 0x2214465885f058e)))) (q (q (q (w 0x34be0bf88728d43 0x22126a7c34710fd 0x102c24b4d55868e 0x14626acc54f0752) (w 0x356e43f8b9909f2 0x277a3fdc7fb10fd 0x230c467892f11b2 0x1fee1ab87fa925f)) (q (w 0x22826b8c47710ed 0x1fea6bcc84708e2 0x18946aa876112f2 0x265c3f547fb99fa) (w 0x22fc465857d0fc6 0x50469049979106 0x30161358c049af7 0x127a6becb5d00cd))) (q (q (w 0x1526bfc4971af6 0x3e607980f91afa 0x946becd7f08b5 0x36066a983a907fe) (w 0x7be28681ef0ad9 0xbd26c1c09715d9 0x10bc5104d858642 0x335c6bd845a9443)) (q (w 0x9f46754d1f9a3e 0xa740e282a09af7 0x337615b8cdc838b 0x288632b8a21092d) (w 0x5c26c3c06d0bd9 0x11ec4244171830a 0x2c5f48cae9b13 0x2fa60048a11100e))))))) (q (q (q (q (q (q (w 0x22026c5c7e310f9 0x36366c585a90fc6 0x363e2b582450ae1 0x1e3a6c8c50d1b05) (w 0x60a40fc803103e 0x8bc0ef41838d5e 0x72a357c2f505e2 0x3ba172c03b05ca)) (q (w 0xf945f24d938266 0x365605c845a97cb 0x21f26c6cd8d0c85 0x12cc43c4d97868e) (w 0xd0c4434d99910a 0x31ee63d886e9b37 0x21ba04dc09b0065 0x17d2022c881008a))) (q (q (w 0x10c41d54d9d8af2 0x353c2d98d969b3f 0x11bc44d4d4f8c8e 0x368e1a388769b43) (w 0x369618d832b10c5 0x35a455584330755 0xc6c4ee88629b4f 0x66454a4da98c72)) (q (w 0x36ae2d488e8952b 0x36b635d89bb11d1 0x22e26d7cc210d75 0x5d435d4db18966) (w 0x215c3b5886a82eb 0x2ec65d888629b67 0x29a66c78be514d1 0x1a4035806717d1)))) (q (q (q (w 0x36d62a78d7c97d3 0x36de2b58d8f0bd9 0x33e268acd150015 0x304444e4cf9869a) (w 0x23f2608c89b10a6 0x280c3ff4db98466 0x36ee259889c9407 0x1c7a0e5c2670395)) (q (w 0x11e4389426792f6 0x203c23447138e32 0x356464584d50756 0x94614854f0752) (w 0x36f467587129b7b 0x9ec22d8c29016e 0x27aa389cd81004a 0x11546508c1f1572))) (q (q (w 0x9ec01287130816 0xc4a389cd8105f2 0xcac5694ab983e6 0x36fe39e85549b7b) (w 0x1a403580671a95 0x34be697885e9a97 0x352a6e0c1bd0499 0x242c38f4dc38502)) (q (w 0x2a6e2c0150e3a 0xa042848d15034a 0x28826e4c4d51b8f 0x131c6e24a2189ae) (w 0x14da6e2c3951a82 0x37126e5c431086a 0x335c07e8a2119f6 0x2452510cd8105f2))))) (q (q (q (q (w 0x1c3c27c817f05a2 0xe5439287170e3a 0x14c0c88dc885a3 0x14ec61b82d10752) (w 0x35642a78b690e26 0x2e12168cd811442 0x1b9c6578a1118a6 0x2aaa48ac4c71a9a)) (q (w 0x1882510c2f90bae 0x36045768caf8506 0xc4a6e2c2d10a0a 0x7cc0058dc981f6) (w 0x2b8c5fa8dc50502 0xb466c082f905a2 0x126c1ff80f700a9 0x135c6a04ae3892e))) (q (q (w 0x2cbc38f4dc59b02 0x1c4438e82bd1b8a 0x2d3c61b87250e2e 0x36043898d41098e) (w 0x280c4654b2f85a2 0xcec3214dc5917e 0xc2c0f68d5c9b9b 0x230c50188ce83db)) (q (w 0x127c07b833e9abb 0x1c4c6c08d59169e 0xbe40f683a900a6 0x2d3c5b48b2f0502) (w 0x2162597cd811ab2 0x125a6e7c8570b66 0x2f146a644438886 0x353626e828301fa)))) (q (q (q (w 0x15c255cc2811571 0x2ad26e8c49f0602 0x2b7433d4ab58502 0x8cc09b8dd38d0e) (w 0xc400b8027076a 0x1c7a00bc26b09ee 0x14542c7801709ae 0x2584487894f11de)) (q (w 0x1d843b3875f12f2 0x1d0c15e84f70c4a 0x1c9438b87110e32 0xea41f683ff186e) (w 0x1c4c17c8395156a 0x131c59782d11b02 0x125455c40178886 0x171c133402789ce))) (q (q (w 0xc0415e856f0b3e 0x30dc24f87250e2e 0x1c4c00b83a907fe 0x2cbc2218027098e) (w 0xb442a082f91b02 0x35645b48914802f 0x14fc389806b00d2 0x5c6c0854f186e)) (q (w 0x19642e386528063 0x2ad400b803104cf 0x15c2168c2f91b02 0x2fa428283ed8ce6) (w 0x2ad42a78c37093e 0x110e16882f91b02 0x1c3a339c3090ae1 0x194c30086270396)))))) (q (q (q (q (q (w 0xc2c01181eb0aca 0x153c24f83ed0c3e 0xd4034801f0e86 0x353438880150e2e) (w 0x5c38984431442 0xb4417c8d81156a 0x360417c8ab5190a 0x15bc2e38030803f)) (q (w 0x36042a7849f0602 0x14145f44023803e 0x9c2a78c371ba2 0x1452018c2f91b02) (w 0x1d0c27b858316e2 0x28846a68711002a 0x7c18a83950062 0xbe46c080270046))) (q (q (w 0x7c2a78496803f 0x1c4467b870e803f 0x14fc61b871d0e3e 0xa040f640238a72) (w 0x2da426380230063 0x1d2c59d4023969e 0x15e43f789790e32 0x1c743a180150e3e)) (q (w 0xc45a78c37072a 0x135c5a78b690046 0x2b8c1408c168047 0x360417c80231a82) (w 0xea200bc01f002e 0x2d3c24f80f715ca 0x7c6c08713002e 0x258468889e8802f)))) (q (q (q (w 0x190c3c187810d3e 0x7e5208d5d0676 0x3562011c65914c5 0x363c0064017802e) (w 0x25ea018cb6917ca 0x72e2cf8cf90586 0x1520dec1bd049a 0x7b60f1824519ca)) (q (w 0x3714161834d19f9 0x10d430942d19aba 0x6f411143018852 0x98c180800d03c6) (w 0x72c30941bd898e 0x101426a800d04c2 0x131c17c81bd00aa 0xe540ae854501ee))) (q (q (w 0xc541ca82d0837b 0xe3401884c7037a 0x5c1c5849f16d2 0xc2c0308dca837b) (w 0x72e0068301041e 0x72c12f81ed0445 0x69c6e543ed871a 0x1806009800d0887)) (q (w 0x184c387c23b0a6d 0x101430087118ba2 0xe341c483ed00aa 0x184a0c6c013031a) (w 0x174402a82191a62 0xbe40c684d5001a 0x2da424f80f70a76 0x2b940de80170716))))) (q (q (q (q (w 0x2da407b82f9031a 0x14ec00b838b093e 0x72c0fb418d837a 0x8e40f641cb8026) (w 0x72e1c6830b0396 0x1c4400682650601 0x72c60f8335080a 0x6f429d818d04f6)) (q (w 0x3dc5b4838905f2 0xe2c1c68031093e 0x3704111418d802e 0x280c43641bd83c6) (w 0x196c0c641cb90e6 0x33720f6c541031b 0xc2c2cf897b04f6 0x68c0f1825d049a))) (q (q (w 0xc0626384d5001a 0x22fc46288ff0fd5 0x3034263830107db 0x151c1ca8d0f05f2) (w 0xc0607b83a700aa 0x307c31b8c671879 0x338c6878301062a 0xc061d38395098e)) (q (w 0x3384606846f07d9 0x6340f68d0f0602 0x127c5b484c7072a 0x5c1c5838d0062) (w 0x11b4450418d89ae 0x214a180c89303db 0x14da1f6c86702fe 0x10160fb8241048a)))) (q (q (q (w 0x180627c85a31865 0xeba389cd4f0c85 0x444e780511a3e 0xe2c1c68031093e) (w 0x63600b818d0fdf 0x3247fc46f15a1 0x135426c8d310e22 0x125a388c38d0712)) (q (w 0x63600b838b031a 0x88a48ac4f91181 0x97c0f182ff1ade 0x3212fcd6d0c42) (w 0x97a4bdc4db0046 0x6345b4853f0712 0x3dc1d38055071a 0x97e00b838b093e))) (q (q (w 0x6c467f877d0e4d 0xe546808c571482 0xc429c853f098e 0xe2c5b4897b071a) (w 0x97e0c6825f002e 0x1c9e1d780511739 0xe34018825f1a3d 0x324bdc0170716)) (q (w 0x136c26e86530baa 0x1e0c34f8d5a939f 0x1c9a389c7130262 0xe2c12f801112f6) (w 0x2d5442c425f802e 0x8fc38747278fd6 0x188417f8d6f0446 0x7a11fc1e30a86)))))))))) (q (q (q (q (q (w 0x97426081bd062a 0xe9c02a823f0a7a 0x7e1c68389072a 0x1a7c39387eb10d9) (w 0x227a0decd0f0f06 0x228a11fc89108da 0x97646088950c02 0x13061c58b691a59)) (q (w 0x9ec0dec1bd1369 0xe341ca8d230c42 0xd344d34601898e 0x7c300853d1a46) (w 0x63417c83950982 0x97c263838d0062 0x5c1c5849f01ee 0x6365b688a2803f))) (q (q (w 0x35b200fc4d7003d 0x1364006425f89b2 0x97446344c189aa 0x1fbc00b425d9a1e) (w 0x5c1c58497003e 0xa040f38312802f 0x79e1418aec803f 0x124c650801f16a2)) (q (w 0xbe46c0840b075a 0x363c26043ad802e 0xeb41c680170922 0xb4432d8710871b) (w 0x13040f1830f062a 0xe2426383951ad2 0x124c65083ad071a 0x338a168c2f9002e)))) (q (q (q (w 0x343c6b4815d18d2 0x131c251839505a2 0x5c1d6838d0712 0x265c16187fa85a3) (w 0x131c1ca8d6902ba 0xb441d6838d0712 0xb4600b840b075e 0x21dc4288a951119)) (q (w 0xeb632c89ce871b 0x216415c817f1825 0x18e450181cb0eea 0x9ec0d8830f062a) (w 0x1c4c49741cb83c6 0x34409d8a1a83c7 0x18846c781cb03c6 0xeb426c8d6d160a))) (q (q (w 0x4425e84551942 0x2e6c61683af007a 0xe5429f85390752 0x131c20584a305f2) (w 0xb4400b84930922 0x373466f87808277 0x72e6798a41098e 0x34416e81bd125d)) (q (w 0x72c29e865d0c5a 0x97c23480111b1e 0xe545cd83a9185a 0x1244263840b0946) (w 0xb4426c84d70276 0x244454a413b802e 0x72e1098570837b 0x355a0f1c477111d))))) (q (q (q (q (w 0x235a00bc0170276 0xd0c442413b8b8e 0xb464b08da884bf 0x214a17cc9dd10d9) (w 0x10f444443ad8332 0x180619588708ae3 0x3ec250470f9b8a 0x209c45f4711801a)) (q (w 0xb1c4794713916e 0xc4412181f6858f 0x14c5b3472794ca 0x1fee5a88ca08fdf) (w 0x15aa479c4bb13d5 0x2fb2497c3e50b92 0x2ed24bdc00d0f4a 0x245c049978b96))) (q (q (w 0x273e4b08ad2934f 0x328409284010989 0x24245a8830d0942 0xf2c24b4a1b81fa) (w 0xec45294a218946 0x2ad6650845e94cb 0x36da4dfc9bf0c89 0xf9c1c9856b0866)) (q (w 0x34340a389a695a3 0x2b8e1418c4695a7 0x2cac13589111765 0x136c63949118332) (w 0x2e1416386e6965f 0xd841b188071702 0xfac61b42c78682 0xd8400482c6900f)))) (q (q (q (w 0x328424d42c786c6 0x2d3e1a688cc9677 0x21322b0c5610621 0x9b41774b2b9656) (w 0x2f455a4b558642 0x2d9e08c84a0956b 0x209a342c0070d09 0x106420f874d145e)) (q (w 0x107e18d8aa28833 0x17ca551c73f0f09 0x21e2594c8bd1652 0x2dc22f4b6d91d2) (w 0x1e0417589ce96e3 0x128c617849685d7 0x273e39e896113be 0x2aba5cec17f1889))) (q (q (w 0x5c22b4aaf8762 0xdd25f2c607176b 0x1c245ad4bed8652 0xfd410481130836) (w 0x31143ff89ef1246 0x25843c1869f1862 0x44e32187810e7a 0x1d220dc41d16b5)) (q (w 0x8440b1470992ee 0xe5451d801682c7 0x28ee25a8c429247 0x12e2606c47b1085) (w 0x4b98666 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,129758010237125),(14,23891640325),(15,855786745148760218),(16,810733705035423890),(17,1148554810351902895),(18,14228693186),(19,71335294331400890976002211),(24,71335294344912241560207555),(25,106663500767378),(26,106663836401810),(27,109414427410578),(29,1245321),(30,1376393),(34,8855274923878597517424),(35,15089778950057228369924),(36,130306960498860),(37,563009333962121289),(38,69826371182633),(42,13691617436),(47,14942214005766452543494),(48,98417969004711),(49,1715933584462143529),(50,170432825565222),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,4685981960860928032809),(58,25233924137),(63,1711436585125765173),(64,14056981964909982400548),(65,7859128224800700661913),(66,210015244574799),(77,106663500800151),(79,837767947586076827),(85,562996686222671897),(86,15532428756830967447572),(87,10182981046451145187346),(95,14027440332),(96,954848893111279762),(97,64079857652126527008161928),(100,1252017190694215698),(103,106663500832919),(104,86871620378770),(105,1724912746170327065),(111,1603413424443719748),(112,11585118262331840045082),(124,589330793994154389098380648603),(130,1342132618984276011),(133,1441185969377509405),(137,38217881054354254337539384932663689220),(139,71939757254703061325463722),(151,210015244001311),(152,139650057699387),(154,11216124833512066236456),(155,14094708658021329158175),(156,69827377897575),(157,9408924974860211888323),(168,10805821596),(169,17046683769),(170,195720317820963),(174,17047683198),(175,126034132481866612198375459),(176,4686036005154961473596),(177,11476992165),(178,103366442524835),(180,572008833749524505),(183,4685981958111276548134),(184,68310876628332994337489059),(186,170982447480891),(187,188186834760201105790816354310),(189,1071986469458690091),(193,1541591888941272553707278082113540),(195,9187325324955051434147),(197,94569275629730),(198,14228324476),(199,98967590576290),(200,98967590600869),(202,170432825466915),(207,10847144907794660253730),(211,95668787273890),(212,126455515504802),(215,4169243416274607185961),(216,1035926881617018948),(220,1333096278779002897),(222,197369249882153),(226,8597029514596345782420),(229,8707921672961711906989),(233,1441220607819079721),(241,15704465514),(243,106665178718370),(246,136353669906505),(247,8781713157804248031390),(250,71335294344902343740719266),(253,1342104578082299938),(256,1459212463790161989),(257,1441185969377484837),(258,878300893853974677),(259,8518926508084899576100688876322820),(262,1441211808303480877),(266,1071985919098699949),(269,77380144857964063808143528),(277,792373507637275007030577659936),(280,139652204839033),(281,1720571878760570927),(282,14094708658021329158191),(287,16107864176),(296,1765453939715137602),(299,1657393389933281325),(301,11216124826914795126824),(302,1080992567657488508),(303,12483264575),(306,97318457409704),(307,1148554810352296126),(315,427415423581759406123752360328824545656836),(316,8670969634721742938284),(330,37782916625420250870333460),(345,10182981049200192692242),(349,14647012050793696116740),(355,631424381922790167652928487592),(359,1720444884228071486),(360,1878103311275499612),(369,74961259975858656795492516),(370,74960042436699998561534104),(371,193141617416390632146481496068),(373,7768472397364624291697602515845179),(377,1067474072261599404),(380,14020579437296499900508),(384,16644735096),(398,1015893),(399,382840057146810393),(401,77682376290325531360313508),(412,12685099188),(413,1080992568865448047),(418,1441184320110108703),(425,14462598669197799194630),(426,544996034964029478),(428,21103076649220553042591711637287256068),(430,210015244656719),(431,117572721930475793989894150),(434,113812272791710),(435,11806753975671052009534),(436,12819095702),(438,1004406083547447455),(447,1148547113099509926),(454,1396242340805673032),(456,126459072594119),(466,11953868503918762827842),(468,13691822274),(469,126457663250626),(470,954855486892179495),(471,14228750533),(474,4685936919366223913033),(475,1468216364308684866),(480,98416895131799),(481,229253677752355),(484,208915598319661),(496,8338914723447854104771),(502,954862088324022309),(509,128452353245149422426865732),(514,70730683861140239514165410),(516,15906513102),(524,38387564223372725196677199),(525,12175278980096028401733),(527,4612194985665668538409),(530,1712331),(543,126457663250629),(545,69823805015482679592026274),(546,229254751756307),(549,14757800629119163580434),(551,16107044889),(553,1085496718383702214),(560,130306423758996),(565,122059079491731),(588,1333096279584350225),(590,1144050660901961848),(604,1711436583582212125),(607,14832845012),(608,122610244935854),(626,16926806333680657260265480),(627,1062978718233223331),(628,563012082405646409),(630,1603350193397932105),(632,1396146674367512598),(637,195717969240100),(638,140754199945385),(641,1878059874593038386),(647,128658296946835),(653,589331096225663323305812541612),(678,1715923141249335328),(679,1663173),(688,586854611130726393883439546522),(689,14056689230934203318292),(691,3449113),(696,116555816534097),(706,202317723713613),(708,1441185968840581145),(709,2292105426830165765949484571869188),(712,2515296122368746694291070814126084),(715,16108069098),(716,3121521),(731,13208350698567593484326),(748,1076489519061254295),(754,112161730027669),(755,195720250826797),(768,1116991672023973949),(773,229256563884123),(782,231453774987314),(789,1153058409979633848),(799,1711436585126035509),(816,14351864145614343290884),(817,132507057873052),(818,14499438098204019703812),(819,1769969080590188548),(820,14794586003383372529668),(821,14794631044877875544068),(822,14610163604140780027908),(823,15089787958356128956422),(824,1711436585461702748),(825,71335294344902343807885467),(826,3481897),(827,3547457),(828,11363640238757300838436),(829,14315015698961427202052),(830,13134644792563941941321),(831,1603343596932210761),(832,124825206662251983023669283),(833,14942204997467551956996),(834,222854597576037129198608891908),(835,14351918195407746891782),(836,14295400541),(837,14610172612439680614406),(838,3514715),(839,37782326343122340314234922),(840,127008827957394),(842,3219733),(843,3252501),(846,3252503),(847,3449189),(848,1117019163908702332),(849,3219739),(852,3383643),(853,3416379),(854,1724210330074572507794143667339268),(855,6369414459848786694579663816376346),(856,1468216364308684869),(857,3252519),(858,169328817643556),(860,3449129),(861,208915598639163),(862,3547433),(863,3186987),(864,3219755),(866,1715941281177731122),(872,3416373),(873,3449141),(875,86871620378773),(876,2629943),(878,3449143),(880,3547447),(881,3383611),(882,3416411),(883,927840490963058740),(884,229254751731762),(885,8781713157805590405283),(890,1950092727538876448),(891,3318091),(893,15532644931812305838116),(894,3252549),(896,2679109),(897,14294949909),(898,3252551),(899,11806479187917081387033),(900,28253823017),(901,873800593164091450),(903,74962034928260383633244228),(904,67103463590368790980288686),(905,108208011494538636239503430),(907,873797294629208116),(908,106663500726344),(910,1053948976305422442),(911,1144020968852832382),(912,12080586804),(913,3514721),(914,1116999371088609400),(915,579412764798977389192006615194),(916,544994935116857380),(917,563012082405703716),(918,3481957),(919,122056395128981),(920,3023207),(922,169333179719716),(923,4612194985665668808784),(925,3383659),(926,3416427),(927,3481963),(928,14647124667723489001476),(929,106663500726396),(935,3481969),(936,954869784503271508),(939,227055728476210),(940,1085495069048856744),(941,1603350193733214249),(942,8670987648569087393987),(945,563016481458847800),(946,1441214007192543273),(949,169328750534697),(950,1396185707433099302),(952,3023205),(953,1058468522677149899),(958,27717001310),(959,6789217068525479542932),(964,11363757331797856657449),(965,8855509141299683492042),(966,8781695141206715383966),(967,8781690634857503539346),(968,74961001748459373261471817),(970,37782916629923850497703956),(972,208915598368797),(974,1720444884227596335),(976,11806488233050225582105),(978,113261375897751),(980,1711436583582261301),(982,8855509141298811019459),(984,15168086163),(986,14295793821),(988,119861063286980),(990,1080993118420090992),(992,11275534393),(994,202317723713553),(995,113262516822174),(996,1071984270166769859),(997,2031768),(999,15772180658),(1001,15772065955),(1003,13209012797536503578694),(1005,17046683673),(1007,17046896766),(1009,210015244501051),(1011,131957099831405),(1013,195720318378052),(1015,14832795821),(1017,208915598762043),(1019,136905372786872),(1021,66801232166983733471494298),(1023,1603407919570575428),(1025,8781690634858308944030),(1027,579422437386238531228627591315),(1029,127008827916394),(1031,10403119255),(1033,15436701895),(1035,102266125508775),(1037,1703910586891928834940339568640004),(1039,589329282504779927391449628818),(1041,1085494518957334697),(1043,1612358492768493638),(1045,8191345281055881379998),(1047,1630365194897940554),(1049,569483248557709473859642834972),(1112,1144034160576274525),(1128,117111143178393),(1129,6789217068525546659988),(1130,117111143178387),(1131,1071986469458452675),(1132,3121509),(1133,1387141124581662756),(1134,14462598659850004201478),(1135,1387175209643450404),(1136,15121652085187000624538223610226065412),(1137,255039224581416696507137130500),(1138,208915598770229),(1139,208915598811189),(1140,210015244632123),(1141,1148538865957069002),(1142,1148547112361484495),(1143,3383607),(1144,1015929),(1145,66801232166982083801284756),(1146,4612095880082298961945),(1147,1603343596931948585),(1148,1062978719374139562),(1149,14499483139698522718212),(1150,1582216129875072045039775274549252),(1151,1736825),(1152,8781708649255677542556),(1153,544994935116832809),(1154,15772475570),(1155,11437445230550160130089),(1156,999920078253678739),(1157,572019282264440900),(1158,140203705983135),(1159,3481959),(1160,4685954936510962114601),(1161,66524480446500),(1162,15704490083),(1163,1067474072664383642),(1164,572025878327238678),(1165,1148554810352320734),(1166,131404995747998),(1167,563010433741979690),(1168,563010433742094389),(1169,1603409575146987618),(1170,1085496718316355754),(1171,1630365194897940522),(1172,1071985917487964323),(1173,1148549312122773662),(1174,2711877),(1175,8892393622247847977167),(1176,195720318345252),(1177,1603335349118509092),(1178,124825391219772409449332758),(1179,31133455732196262046629908),(1180,4612100382032457539620),(1181,17614096474918247351157474233877225490),(1182,116554340130821),(1183,197370860912702),(1184,581655),(1185,9150639029325103300719),(1186,3088681),(1187,195719982514212),(1188,208915598630972),(1189,140202431004822),(1190,1333094629511577608),(1191,3383679),(1192,2924853),(1193,136904768397481),(1194,1058467972921188506),(1195,120409812099222),(1196,210015244476475),(1197,2548021),(1198,210021687222334),(1199,71939609662744868360011926),(1200,3416445),(1201,129207314800794),(1202,169881123831858),(1203,1711436585461309493),(1204,1603350194404778020),(1205,210015244378174),(1206,25569468472),(1207,3088705),(1208,544992184458739750),(1209,837768498012741756),(1210,2498843),(1211,3449209),(1212,3416421),(1213,1035949973911748766),(1214,103915929829525),(1215,140204444623079),(1216,4612167960218540089417),(1217,1711487719396319340),(1218,1153061707843354831),(1219,140754603008207),(1220,4685968447312394436646),(1221,196819494158374),(1222,196819964190790),(1223,1612358493171146822),(1224,1387139475112747028),(1225,1603402427918024802),(1226,37782326334113491792052260),(1227,8892393622247847714991),(1228,1720444883556876367),(1229,8080529691030267969683),(1230,1387139475112755220),(1231,208922041360497),(1232,1085495069048692899),(1233,23892639749),(1234,71939794188723605458084010),(1235,1117005968963780728),(1236,279798931323641768027426439172),(1237,208915598811195),(1238,1157564758922961065),(1239,495455339551440964),(1240,136904768397465),(1241,140754199945369),(1242,25636626526),(1243,208915598630965),(1244,1148554810352296158),(1245,3137917),(1246,16712007737),(1247,4686036005156035461182),(1248,11806488233050225704985),(1249,1153058409375244441),(1250,27918278712),(1251,25636626542),(1252,128651249950725),(1253,1085495069049110735),(1254,131405465313438),(1255,15385584476995955048555),(1256,109411956125732189210689610),(1257,1144042956669296749),(1258,38365611197765780921311502653806152128594427559940),(1259,563012082405703748),(1260,50780492797009519264022568),(1261,11363577188362316300313),(1262,208915598639157),(1263,208915598762076),(1264,175925820301344),(1265,175925618933791),(1266,1396149973103845398),(1267,1153061707239186583),(1268,13135162773042952421444),(1269,918837140468826260),(1270,4685968424769855832102),(1271,208915598762044),(1272,1657386792527724585),(1273,1612345298024710185),(1274,208915598770261),(1275,1396148323635052566),(1276,8781695141208057569449),(1277,1612358492768493606),(1278,1657386792527667248),(1279,1657386792662171721),(1280,14094366441079263076446),(1281,1035896640953155644),(1282,231454446207012),(1283,11363464597822077575204),(1284,8855509136350269907053),(1285,210563725279268),(1286,1148554260529397982),(1287,70730351792736862132076738),(1288,113261375897724),(1289,1153058409375244457),(1290,1720444884228071518),(1291,1612420071593664610),(1292,1657386792662171689),(1293,8191340761511590510739),(1294,10920981429183024775176),(1295,8781695141208057520291),(1296,122060488286283),(1297,1414164371814653978),(1298,196819964190755),(1299,1711496513744511068),(1300,1071986469458731210),(1301,140754603040975),(1302,255041340459950029028301619241),(1303,3449191),(1304,3137895),(1305,3137847),(1306,572008833481064486),(1307,1612349146651181097),(1308,69827377856603),(1309,25502392397),(1310,572015983461122086),(1311,72241988714110318246510746),(1312,15705358435),(1313,14899732639),(1314,12482945082),(1315,14294753301),(1316,14228602938),(1317,959370086870974611),(1318,122060489261253),(1319,15435874389),(1320,10920981429183024775204),(1321,1612350796187099206),(1322,108862255595666),(1323,563016480049299512),(1324,563016481123303480),(1325,13758865594),(1326,209465488818270),(1327,4686036005156035477596),(1328,210564866080828),(1329,1153061708514156719),(1330,1612398075589779559),(1331,8855491124149307170868),(1332,5152326321881675633144492078096586),(1333,563012083210747952),(1334,131951596798037),(1335,4685981961960506916923),(1336,37782326334113491792052265),(1337,136905372377257),(1338,3121511),(1339,1053962167961600093),(1340,140204444623080),(1341,126454038577237),(1342,176480005619765),(1343,25233924149),(1344,1711436584052023349),(1345,70730351788226115544768659),(1346,1148550411903025342),(1347,4685981958111276613694),(1348,1818647),(1349,1396237934436745266),(1350,3023169),(1351,1657393389933281360),(1352,563000535117373462),(1353,8670992153819391287450),(1354,170431215001641),(1355,1053944575775555645),(1356,13577366650333239763017),(1357,1564831),(1358,1414200106009714714),(1359,881511234947454604767563907076),(1360,4612194985665668710460),(1361,3137899),(1362,196819964190758),(1363,8670987641972017627331),(1364,116558434082900),(1365,140203706245310),(1366,563016481458839608),(1367,778311),(1368,8634031058344133632084),(1369,195720318345284),(1370,8080633278769701159069),(1371,1720444883825385566),(1372,1058450378587398298),(1373,210564866211900),(1374,208915598770267),(1375,1585318752055590937),(1376,116560313409685),(1377,1053958868621434964),(1378,11363865418738669363250),(1379,8670825501939333480623),(1380,1396146674166276143),(1381,1153058409308160169),(1382,4686036006805235810396),(1383,119860995530845),(1384,5152326321881675633144492010799299),(1385,614089594779893530239920758904),(1386,210015244214303),(1387,25636626463),(1388,121508518387863),(1389,1711436584051974173),(1390,208915598319645),(1391,15532428756830967447588),(1392,136904701313193),(1393,986391685037899923),(1394,112712626897052),(1395,121510263496884),(1396,1441185969645985817),(1397,111230030877612750226153496),(1398,13020446866),(1399,970660447901263577446470516742),(1400,175930249535513),(1401,8892402629447102578844),(1402,72846562340430663319314588),(1403,11806753975671052017716),(1404,11275280424),(1405,1711436583984914485),(1406,71939757254703061325463715),(1407,1441220604195176496),(1408,140202699415726),(1409,1117012562744901725),(1410,117111075815572),(1411,8781713157803979694253),(1412,1396149973305196582),(1413,14056842373115293614154),(1414,206720266993785),(1415,1657393389933035568),(1416,229255087276082),(1417,126458065084500),(1418,4685914399168258334770),(1419,421968579602586680978829017893690633486342),(1420,1878054926186668085),(1421,1703885825068828578298268649308164),(1422,1396185707433099286),(1423,202318529044497),(1424,1342130966160039973),(1425,11806425148020826218537),(1426,102265051635863),(1427,4686035996356653686809),(1428,13577884630811042218090),(1429,108205502440050410142883892),(1430,12765570287955625025562),(1431,1153061708514418895),(1432,1878054926790713394),(1433,126038375449184045097173028),(1434,139648178307145),(1435,126038375449184045097173033),(1436,1080966173539803194),(1437,999919528095088794),(1438,10201563209),(1439,1245308),(1440,778263),(1441,14228324436),(1442,1004406083547381919),(1443,3137851),(1444,1720444884228071483),(1445,1896084169847906345),(1446,12080291892),(1447,139654620708927),(1448,855786745484386458),(1449,126458804084886),(1450,11585118262331840045098),(1451,8892389116999288766630),(1452,1080962875004919860),(1453,12175256455500821782597),(1454,1071986469458256035),(1455,11843079942089057124372),(1456,98966449619093),(1457,136355146301539),(1458,1873567268135698482),(1459,999920628009615517),(1460,120960977551519),(1461,8191340768108593004690),(1462,14094267337698205089876),(1463,9372026982009962094644),(1464,990909029164687507),(1465,1873567268135723064),(1466,11806479191216354689049),(1467,14027440331),(1468,118780098097457755651620868),(1469,8539203950212026318532644777803780),(1470,90069069184355891866329122),(1471,11474154070013546741786),(1472,9150512897751291936888),(1473,12765570287405265018909),(1474,7600842277073078861864),(1475,170980635459634),(1476,208915598368813),(1477,8117553797862142673048),(1478,15772041379),(1479,1396146674166259734),(1480,1441185969578876953),(1481,990912328102273181),(1482,14647093112288856678418),(1483,105015844126871),(1484,837768498012176421),(1485,13691838661),(1486,1603350194001715241),(1487,231454110531634),(1488,7859159753297432559769),(1489,14295793757),(1490,120960977592474),(1491,209463542431794),(1492,8855310942778535420013),(1493,230905831325756),(1494,140754199847065),(1495,1751954682080706564),(1496,72544035516920154888839226),(1497,1396185707231723558),(1498,1062977619929817301),(1499,1711436585125912645),(1500,71939609680754868823064738),(1501,9187564044323074244760),(1502,230905831194677),(1503,37782326334113491792052244),(1504,11806479191216153337904),(1505,1724948484660305961),(1506,9408897926320587399322),(1507,139654017310878),(1508,14647174186978827886626),(1509,13208364209366475989071),(1510,9408924972110828609702),(1511,208915598581813),(1512,96725429042773705840017453),(1513,1657386792661884976),(1514,1711436583985127484),(1515,1441184869865873447),(1516,3121473),(1517,176480005750844),(1518,4612172441276031369264),(1519,4612194985665668489257),(1520,1148550411768807614),(1521,1148547112294277310),(1522,9482711949504776200405),(1523,1720444883825385534),(1524,9372026979811878781074),(1525,1720444882751307807),(1526,11806195461140892614685),(1527,4612172461069388365874),(1528,25502392365),(1529,1153061708111863998),(1530,1062978720179380399),(1531,1053963822665654466),(1532,75262569062031781549850772),(1533,122058811130002),(1534,8560050449808729636913),(1535,981897982089142466),(1536,15906414786),(1537,995399983804268701),(1538,12483723315),(1539,1396149972902494246),(1540,170428463489062),(1541,8043739782374401204373),(1542,128653061988458),(1543,13020602547),(1544,8634112170969873244244),(1546,7859159754946901352601),(1548,120960977199251),(1549,136904701288617),(1550,1148547112495440047),(1551,112162871140533),(1552,209465488687163),(1553,71032583252144118314819770),(1554,572025879401316411),(1555,8781713157805590503619),(1556,120960574726297),(1557,15906660549),(1558,15235383493),(1561,4169459615997574684745),(1562,9372026982013318365310),(1563,990912328102273171),(1564,3080313),(1565,1715905546915610656),(1567,1896075923175522374),(1568,11363757330148387864596),(1570,195721459228708),(1572,145655974592827369775372087065332959723524),(1573,1058467972988494019),(1574,11806479191216153296941),(1575,208915598770235),(1576,68726724927529),(1577,572025878461456425),(1578,208915598581789),(1579,15168135349),(1580,1387141674337476628),(1581,1387177408465379348),(1582,11806335076028345942045),(1583,572025879535648827),(1584,25636626523),(1585,97318457401512),(1586,8855247873140889280564),(1587,25569517662),(1588,572025879401316444),(1589,1144016572014460980),(1590,228706942304315),(1591,7047457964312231051411),(1592,196823789453415),(1593,1153061708514443471),(1594,8634112153374935605300),(1595,66196215737755668879589533),(1596,4237626170915343822404785250656909279457492996),(1597,8855491096657825472564),(1598,1148544913472209071),(1599,873801144128135220),(1600,9187550532427431878822),(1601,119860459299015),(1603,2285845),(1604,927843789497942074),(1605,986405430141468826),(1606,131402915176610),(1607,77077839544019370745839802),(1608,176480005750843),(1609,4686036004053235204121),(1610,1067454278904684692),(1611,121508719968421),(1612,279806791444515198704327999510),(1613,139654083772479),(1614,117108794171540),(1615,959366237238042777),(1616,121510733455532),(1617,107605761603952953134563373),(1618,1153061707843092655),(1619,25703686197),(1620,208915598811227),(1621,1441214007326613529),(1622,1040440927007817886),(1623,15168135315),(1624,9445818463005819003055),(1625,1071983720075387046),(1626,72241878051680066983215262),(1627,11806479191216153337888),(1628,127006948999314),(1629,8781713157805590667459),(1630,959374484850278546),(1631,14056698240332883968026),(1632,4612172441275964235802),(1633,8781690634855624491154),(1634,14056927925013391515689),(1635,105014636109986),(1636,113261375856791),(1637,127008492601497),(1638,1022418282630906004),(1639,1148547113099706558),(1640,68727597834293),(1641,999920078253678751),(1642,1085498917607686295),(1643,1053963273782206618),(1644,596759038692808011505621967018),(1645,72846562340430665466871964),(1651,14228095097),(1652,8670969634721742938274),(1653,15503605923),(1654,15168135331),(1655,111230030895670031501205528),(1656,76775645018611214795653245),(1658,9187325324955051434148),(1661,15503679651),(1664,1144042963649331326),(1665,72542412176404673762861118),(1666,837756402512601234),(1667,8855274894738653503546),(1668,1950120765219479577),(1669,1896049531741970454),(1670,1062978719843868847),(1671,16108044397),(1672,1711499815500619836),(1673,1148531167496462499),(1674,559611164336586053228418064542),(1675,139648178307193),(1676,139654688800952),(1677,120960977461407),(1678,72543150109230114912059504),(1680,102265185853589),(1681,1144046262452650110),(1682,116560715784250),(1683,616566079247609641456335437986),(1684,986394983572717723),(1685,8117553791814291906722),(1687,98967321804837),(1689,6936791021115222990996),(1690,1053968765165731951),(1691,15704719466),(1692,4868238872977289136348878684438548),(1693,113261375930526),(1694,1004423127252713630),(1695,1693493114512507006),(1697,72544183289048721160904756),(1698,628948502139502443363934273712),(1699,114856808354489731648561244),(1700,1724948483452756038),(1701,628946084140266739667064602770),(1704,8707921659766834151599),(1705,14832672962),(1706,102263105224767),(1708,122060489138370),(1711,139652205052030),(1712,1144016572014461054),(1713,116558433779785),(1714,1400681610680279065),(1715,42207857228854686786719680753169031342),(1716,17114554566),(1717,1153061707037794462),(1718,120409812222110),(1720,12483239994),(1721,13020651699),(1722,15168192699),(1723,8707921672961711890605),(1724,136353670168696),(1725,15503630499),(1726,990912328840593594),(1727,990912328102264981),(1729,106663500767381),(1730,94905288791508336031121434),(1731,9372026984762097385631),(1732,10201563257),(1733,14094348402491497693278),(1734,14094393462680986837086),(1735,1062978719843958959),(1736,1058470720022175893),(1737,10404369016175146000402),(1738,120960574529689),(1739,1035930177400258623),(1740,116560715554874),(1741,139650460008511),(1742,13577366650333441122352),(1743,126458804101314),(1744,126458065264742),(1745,102263104798783),(1746,102266662002749),(1747,1148544363515101374),(1748,1711470125062791260),(1749,1720444884228038715),(1750,572025879535517755),(1751,572025878461775931),(1752,126450683060309),(1753,11364230276286700634171),(1754,990912328840552634),(1756,4259929638372363518329334689455885696635027460),(1757,1053958869426716765),(1758,1711436585461702709),(1759,15385080012813586153514),(1761,5152326321277065131352594903883922),(1763,8523323606392395554974),(1764,8080529691030267969695),(1765,1040455773703495846),(1766,14094393464882962882654),(1767,8634112146777865838632),(1769,517249968489476735765609604674770025103364)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2474881,get4 s2474881 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2474881 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104212ac2551899 0xb42914c1387be 0x2edc5594523805e 0x2ede4b089790b1a) (w 0x25841978c5d0c71 0x305e3b486770ec2 0x1452617c1eb00a9 0x16fc5524c3187f2)) (q (w 0xcbc31c4197832e 0x134446e88fb096e 0x142c3ae4c3d899e 0xc2c07b8c2e8ebb) (w 0x30be60f827b061a 0x147a1acc79906b1 0x245c24417882e 0x117c07c8d04970b))) (q (q (w 0x310e24d8c4b16e2 0x311e03c807b06ed 0x2002626c47b1071 0x1f3c5764c5d88f6) (w 0x337655a8054990b 0x9e266fc0bd08b5 0x23645f842799942 0x3f43924ce18eb6)) (q (w 0xa0c50d4ce389ce 0x14341408afc99cb 0x13640f8800895fb 0xa0c50d89630626) (w 0x142c65d4cf381fa 0x1c4a65dcafd0e4a 0x1eec08986431462 0x22dc45f85b31052)))) (q (q (q (w 0x9ec60f85608e27 0x7ac0c482228ac3 0xd52518c33504c6 0xd562cf81930586) (w 0x2d740b8859f18e1 0x9ec63b805498e3 0x24bc4cb871098ef 0x2267bc50b07ce)) (q (w 0x31be1418a1b18de 0x1c6267ccadd1b71 0x6a41724cfd88ee 0x2fc6588c6f0166) (w 0x128410e83e50cb6 0x3f41418a1b15c6 0x7ac0298cf719fa 0x131c13c8a3104c6))) (q (q (w 0x2d741aa81708353 0x7ac0d4850d0502 0x22320b8c4c704f2 0x23fc0b881a988ee) (w 0xf7c27341718a8a 0x165413c88fe85cb 0x21da0b8c4c702e2 0x1aec43e43558d76)) (q (w 0x142c1f382149437 0x6140f4822299fb 0x33fe46887ca830b 0x33e443e4d05802e) (w 0x1e7c43187d9101a 0x1e6c3ea8db899f3 0x2a04192886b1012 0x163426784d119f2))))) (q (q (q (q (w 0x243c4a786390c6a 0x1d843b3875f12c2 0x7e42518d051872 0x5c22b817111fe) (w 0x285c579417191fe 0x33e628583e70726 0x7ba0b8c17111e1 0x1434497800b0b96)) (q (w 0x34b61e4867a9a3f 0x125c1ef85e508b1 0x131c47f8ca11676 0x117a0b8c171002e) (w 0x2cec24b81150a9e 0x165426388ff1942 0x155a0b8c1710cc6 0x30342be89df1442))) (q (q (w 0x27ac11180bb03aa 0x258426383350312 0x88e02987610e7a 0x155e26784d11ba5) (w 0x22cc4368bb70466 0x258441087ed0f66 0x253c3b3890f0ec2 0x2232510c1f90ebe)) (q (w 0x16e440e87e918f2 0x15f44e7801d0b66 0x31e64b08979098e 0x31e413182231441) (w 0x2ec60642238ec2 0xf242ab4d3188be 0x88c6508d3110da 0x1ecc4598bb70466)))) (q (q (q (w 0x258463c88210fda 0x253c3b3890f0ec2 0x1e6447e42238ebe 0x2edc11984cf09a2) (w 0x1fb43d988b310fe 0x243c3b089611042 0x155e3af894f0ece 0x34c60fc876118f2)) (q (w 0x258443f8b890aad 0x88c3b08c790ec2 0x88e3b089791246 0x27ac05d8c791819) (w 0x155e02987611a62 0x5cc2ab8c791441 0x1d842ba89790a2e 0x166c20184968aaf))) (q (q (w 0x15d431a84a30aae 0x131c3b089610446 0x9ec14d42239482 0x30e22abc3350312) (w 0x23fc0b885450446 0x338c250417191e2 0x2b8c0c287248447 0x1654518418583d6)) (q (w 0x28c60b883009443 0x303651885951a09 0x125c6ac83df19b9 0x131c6068ca11896) (w 0x2a246854a319462 0x131c5a782b7040e 0x232c41487f50f76 0x28c60b88a3110e2)))))) (q (q (q (q (q (w 0x31e43c08b4f0c89 0x2a2645b85b31196 0x30362f388d90791 0x5c45188a89117d) (w 0xd665c4835882e3 0xc02518c1790d5d 0x158400b4a8991fe 0x31dc02a8307156a)) (q (w 0x2ed22b0cca1185e 0x288465085610b26 0x16fc1a88686976b 0x1f744cc86430c8e) (w 0x31de3d188110cf6 0x31da53fca7f10c9 0x2edc4a783c915ba 0x29fc3b0875f12c2))) (q (q (w 0x2a240b88bb510ca 0x29fe2a28895111a 0x2ed634f892319fd 0x1e0c63bcda30c8d) (w 0x2ed644684f7176a 0x2ed44328ca718ed 0x29fe544817114fe 0x198a2b0ca210ac1)) (q (w 0x115c00b854f1726 0x11dc53f4a219942 0x3dc25e849e94ff 0x34525dac3e719f2) (w 0x24c426c81730f8e 0xf94027857504f2 0x24a41408af50ada 0x347a63bc50d03e6)))) (q (q (q (w 0x17fe55c85ff01f6 0x198c1f38ca11725 0x2bf465d87250b2a 0xa0c5a88a209727) (w 0x167c1a08b9301fa 0x2a240b886430c8e 0xc540c24a2194fe 0x328431c859504c6)) (q (w 0x15d447241858946 0x9842b08d4510e2 0x258c3c883df017e 0x1c9407e8c19186e) (w 0x2ed40c2889318ee 0x1e0c517869f1246 0x1e044b088b709ee 0x2a2453f88cb1442))) (q (q (w 0x51c66945618a8a 0x15842e485cb134e 0x1a7c4918bb5030a 0x22dc27b8783145e) (w 0x232c510878112c2 0x6162a28a8914fe 0x33cc39285ff1725 0x1a7c4918bb5030a)) (q (w 0x13dc5108783145e 0x6165448a7f116e 0x158644184a31b5d 0x25e44b084ed06b1) (w 0x1c942868ad286b3 0x33e41ef83e51886 0x2dc405e8d7f0cc6 0x140ef45ff88be))))) (q (q (q (q (w 0x254077844b00ba 0x9b40708b550c3a 0x346c5c040058d4e 0x2dc42ff85c90b96) (w 0x143413e8c7083bf 0x154331872503d2 0x2f46bf8cf907be 0x14438845f16e2)) (q (w 0x1e64341866b0d8e 0xd6449184ed1712 0x1a7c51789610d56 0x15843f187830f02) (w 0x2a2422685490902 0xed441487f50f76 0x5c446588b709ee 0x61444185451126))) (q (q (w 0x16cc0f1400594fe 0x44c6a441858c86 0x204444785b30c86 0x43411541138f46) (w 0x1ffc1e28826821b 0x1e0c34f8a2f03c6 0x5c40028113030a 0x44e47881a90902)) (q (w 0x1408987131195 0x1462002c48102e2 0x44e4bc86e916f2 0x5c633185cb160d) (w 0x1ad20c2c2430619 0x184a0f4c51912a2 0x7c457142398472 0xb962c982e486b3)))) (q (q (q (w 0x11621e2cc291a2d 0x15ba225c9dd0946 0x2ba22cc61316ee 0x140ae4561811e) (w 0x227c09c88a2800b 0x20e46d588448bff 0x46c08e829c8e27 0x160028540823b)) (q (w 0x32823c8c2bd13c9 0x85413c4951992a 0x288607e806a842b 0x17d2237c46f1551) (w 0x1d3c2d68aa50452 0x32c0194a7f921e 0xd561aa88949513 0x1942385c6bb0e15))) (q (q (w 0x1c2c3a14aa989ae 0xa4e14987ce8e17 0x23fa55ac04f1569 0x12f466f4ad39a0a) (w 0x2b4e47f8ad30cc6 0x2a4e07e8a9315c5 0xf9c0184b778c42 0xd8c4bd40318a16)) (q (w 0x7ac2b78a8507ca 0x135c2e38279183a 0x117a542c00511fe 0xc8a5bcc0f91a42) (w 0x236c43941e583ca 0x5cc16182d1110a 0x1d84368833903ca 0x128c5428ad31872))))))) (q (q (q (q (q (q (w 0x1c2a0f2c8ff1942 0x117246dc009001a 0x236c1f284a11a42 0x236e61c876112c2) (w 0xb4661c82d10ec1 0x2e065698a850946 0x534077897504b5 0xdcc1ba82ed1592)) (q (w 0x23bc3b086ab0682 0x49c3b486770ebe 0xc8c04381d517c2 0x237c67c81730e16) (w 0x13dc18b82cd04da 0x2e0445c888510e6 0x7e45ae81e511b6 0x120425184bd1942))) (q (q (w 0x23fc00b85c70bde 0x25842a281ab0672 0x1d9c48787610da2 0x2a1456980051872) (w 0x126c6098b78810f 0x142e380871896 0x2a1430488ff002e 0x171c554800509ae)) (q (w 0x171c5544087800a 0xd8457e8068824f 0x21c303812683cb 0x11dc1aa4087800a) (w 0x2f82093c9610946 0x126c22f8d21027e 0x21b43d4889c859b 0x289c6cc8c4f0afa)))) (q (q (q (w 0x258409382cd19ce 0x5c0438c390ec2 0x3412093c0050c0e 0x36ea093c1270c0e) (w 0xb365138d990fe6 0x30e43b0896119ce 0x1426b8087024e 0xbb626b8a42824f)) (q (w 0x119a191cbe11ad6 0xce66b484d713ce 0xb9a093c127000a 0x32dc2768c09033a) (w 0x20843f687b3111e 0x290445988c110da 0x21cc1358a8a85cf 0x23bc33b82e713be))) (q (q (w 0x1d7c3b4897912c2 0x7e416186250ec2 0x27aa173c97b0826 0xb9c46881890e5e) (w 0x2434555834106c2 0x32842518545000a 0x180c09380870976 0x21e47f8607002e)) (q (w 0x1192093cdbb1181 0xd5624b82e79026 0x5c043845711fd 0x124c3fd40878c0e) (w 0x1426b80868c13 0xc8e26b8322810f 0x21e00280870671 0x258435d84a317c9))))) (q (q (q (q (w 0x27da19cc8831196 0x1b6c1368467018a 0x33340c4877e8e17 0x1ec413f80b7056a) (w 0x3284423872516ea 0x2ad40ef88d119f2 0xbb468f870b10e2 0x22dc27b8aab0682)) (q (w 0x142e380871106 0xce439986ef002e 0x21c46588bf0c0e 0x120efc00509ae) (w 0x15d40bd43398646 0x25843558c4f05de 0x77c19c417b8636 0x211c1608b7483bf))) (q (q (w 0x220c385887111a2 0x1432783411196 0x19dc4b08a03072a 0x220c18d89ef0ef6) (w 0x2aac0ef80871196 0x1419180050c06 0x24ba0efc0870602 0x33dc11143398cc6)) (q (w 0x4ac471422387ca 0x30241ba828b0112 0x21c430082b71522 0x1cba301c8290f76) (w 0x180a385c9eb11a2 0xe64385887104d6 0x19dc62287ff02e6 0x1dec34f86d30dba)))) (q (q (q (w 0x128c25d89df0eea 0x104c45b889306aa 0xd044658223117e 0x77c1b08363134e) (w 0x181c00b8005010e 0x15f402588928827 0x104c4508223117e 0x269c46588b70c0e)) (q (w 0x21c0ef836106c6 0xf9410a4223800a 0xce45b388ec842b 0x88c597433987ca) (w 0x77c1b08363134e 0x1dd2043c087000a 0x21c5f041df987e 0x1600284d7000a))) (q (q (w 0x126c22f813f1a41 0x21e41d68b08810f 0x104e20084a08447 0x180e44d8db11435) (w 0x1c2e1b18ce500cd 0x2aca392ca95116d 0x195a397c7750d3e 0x2c5d447f3827e)) (q (w 0x332423347fb8012 0x18e418d8b3891b7 0x84c19e48ed8c6a 0x323c3d242139202) (w 0x92c1768467123a 0x2742176c6550ca2 0x1b42f4433d89fe 0xc5c437492f80de)))))) (q (q (q (q (q (w 0x1506002854092eb 0x30c24d3c4f710d5 0x4a449d43f587ea 0x89e1b98375044e) (w 0x216a1b2c06f06c9 0x2c8249dc8b5152a 0x16b453549d18d86 0xd0c65f4a6b84a6)) (q (w 0x2a16138831b189e 0x128239dc73b0e91 0x225a545c49715b2 0x21d255ac88f0b66) (w 0x204c5454ac998ea 0xd5c43c4ad388ca 0x2d7600880d095b3 0x119a5b3c31d1145))) (q (q (w 0x2dec3ba4ad395a6 0x28ce51982b096f3 0x225a36cc6d91529 0x11b44524b8188da) (w 0x341c4434b93912e 0x2ed620f88529753 0x1cc650c8731146d 0x22420dec1bd146d)) (q (w 0x30d409c85ff0096 0x2f962b88a6e97c3 0x230a609c00b1a39 0x167260cc33b0b42) (w 0x355418f4c1d881e 0x228c467884910e6 0x1bc6c3431f910a 0x231c2d488ce9863)))) (q (q (q (w 0x30d45f0825c986f 0x11b4448425d9a1e 0x30fe0bc868497c3 0x30e3d280090185) (w 0x226a558cab11769 0x15dc0394bb5949e 0x310e2bb8a1880e7 0x227a638c13110f9)) (q (w 0x2ac4254c759a06 0x2ae13680aa98ef 0x30263cc2df0c5d 0x1e02060c099022a) (w 0x31dc43a4b199632 0x323e15b8b6498ef 0x30fa056c0ad040d 0x19f441d43818702))) (q (q (w 0x30fe34f8471108a 0x229264ac6d91955 0xd9432b45ff8bfe 0xadc160883686cb) (w 0x252e1d5894a994f 0x233c44380ab1095 0x2702055c8a510ea 0x30ca4e0c6bb17b2)) (q (w 0xadc1114cbb8aee 0xd1c63a4cbf90ce 0x23a45a38a2298eb 0x32ec4464b47868e) (w 0x226c664c8b51166 0x31d663a888099a7 0x192266ec08b0d5d 0x2372324c34f0b7e))))) (q (q (q (q (w 0x1ec1bc4cdf8b56 0x8840244ce380f2 0x2ffe1c58bfe8093 0x2d6a63fc27b18fd) (w 0xfbc20d4b5b87de 0x2bd62868af48837 0x61a179c22105e5 0x308c625418784fa)) (q (w 0x33e61368d849847 0x79260cc51d1831 0x13c0b841e58bbe 0x33fe25e8d9482e3) (w 0xa524fbc26b13ed 0x136c19c429584da 0x1fee00687fa8673 0x257a49ac1991269))) (q (q (w 0x9ec393495f8f4a 0x340e30f8dc28e4f 0x2442356c01b0d59 0x9b434749118592) (w 0x2a7e00e8a9e8d1f 0x31ba577c07b15dd 0x100c6414c6f81fa 0x200c12185731a1a)) (q (w 0x194427087c70a6e 0x2aa42828bf3130e 0x1241794bf38bae 0x30662f78c1885e7) (w 0xbaa681c2831a05 0x60449842eb8af2 0x168444e4d058b0e 0xa2c0bc8b1a9a0f)))) (q (q (q (w 0x1d4258dc2b70d6a 0x2c38c4d0b8016 0x32ea68ac009001a 0x11441454d178b42) (w 0x2c6658c87e29a37 0x342e004800d1a15 0x183a5d4cba91109 0x2c52204c6150812)) (q (w 0x7cc033460f84e2 0x4c0fb4b1587ce 0x48c6378b1507d6 0x2b9c3f784c50622) (w 0x3ec24d84a10802 0x25f40504b1580da 0xdb6141836d16a2 0x15ba68ec7ef1839))) (q (q (w 0x12843f78c1d060e 0x2f8c1f285dd11d6 0xf9c2b948eb89b6 0x7c40f2850b17c7) (w 0xf9c38841e58bbe 0x1b426e870b1a3f 0x348607d8ab90e17 0x79414180fd1789)) (q (w 0x34c61b18d2083cb 0x19526a0c2530be9 0x352626e8d4586c6 0x94e1a4825306ed) (w 0x7da5e7cbcf119d 0x359c5264d4d96a2 0xf9c5348ad11b1e 0x167460e891694d3)))))))) (q (q (q (q (q (q (q (w 0x2b461ef8c1e922f 0x2b8a2ffc5ff1135 0x8760b1818b043a 0x353e2e581f119b1) (w 0x12826abc53f0c5d 0x2b4607e8a9315a2 0x3ec18882e5183d 0x353c66c85c90016)) (q (w 0xb9613d850d03e6 0x31a266cc2750575 0xcbc37a4d4f8afa 0x30f447d877b029a) (w 0xd3456b89b511ba 0xebe20683ae8deb 0x17b4125802708c9 0x139c2b683e51026))) (q (q (w 0x319c4fa402783e6 0x17b632e8bac89cf 0x2b8c4fac221122d 0x13643d281f11a1a) (w 0x258c1d5846508d2 0x356e5f48cf301fa 0x31da6aec221067d 0x3574185826909ce)) (q (w 0x3dc0f885730496 0x312c24f84c70982 0xf9c53485751a3a 0x13641d58a548983) (w 0x9c68e835509aa 0x17b42608d5b001e 0x29844da43ab863a 0x2f3c61f87748983)))) (q (q (q (w 0xc5426088751176 0x13643d281f115c6 0x2eb42328469098e 0xe4407e89630966) (w 0x14345f480fd12c6 0xc7432e83ab0a16 0x139e26384e68757 0x15d468e8c4b19e2)) (q (w 0x17b61d5831d14d2 0x139e67884e706a9 0x139a52ac21f0321 0x356c01385751a3a) (w 0x9e1d5831d0bda 0x1304004831506b1 0x3f44b184c709b2 0x2a4c573890886b3))) (q (q (w 0x14345f48cf106b2 0x12cc1d580270a16 0x15ba013c5ff063a 0x307c19a83df122e) (w 0x245e381f115c6 0x3f4568896309b2 0x18843e78be919e6 0x9e013827b0fa6)) (q (w 0x279218ec80f0941 0x345c4324359856e 0xafc42643ab90de 0x310c42b44c1856e) (w 0x11b444744e7916a 0x135426c8d3c8bdb 0x290428f8cd2922f 0x29ec4c78a6c92c7))))) (q (q (q (q (w 0x226c4c7889e93cb 0x37343c18a2f13ca 0x290466949e59abe 0x97419d8cc894c3) (w 0x9c2ff8a411a46 0x12845fb849a804f 0x17fe0fb830e84bb 0x21cc45c891110bd)) (q (w 0x11e441c4a699182 0x18ba53dc87714db 0x80c1134a938a86 0x289415b814d0122) (w 0xbbc4f089f70d6a 0xd1c2d48317168e 0x28bc3558677169a 0x1e043c386d30dba))) (q (q (w 0x301452287e30f06 0xd145eb88dc844f 0x44c36e86771812 0xed43c187810f0e) (w 0x1f8c27b82b70742 0x1fc43db889110de 0x22041a18975104a 0x44e5278c05044e)) (q (w 0x2a1c1c180950d09 0x16a458c819b168e 0x219c43c84f702de 0x1e9c3f08ad9113e) (w 0x2e4c089c1131136 0xcc491875c844f 0x2a1c1d884690196 0xd1c3c1869f09ee)))) (q (q (q (w 0xe0e5f08a450fc6 0x11a43ae80cb0ea1 0x15d454380170762 0x15c443c85a914de) (w 0x2ed41c18ad9113e 0x1a7c35685188707 0x1e0c0cd85870c1e 0x10f44c48a6f09ee)) (q (w 0xe0c5c943b58742 0x12042a482270fa6 0xd341ac83aa8707 0x161e1ac88668757) (w 0x290408983ab15b2 0x1e0c36e833b14c2 0x1ab437441139b9a 0x15dc493893103ae))) (q (q (w 0x291413885ed0e7a 0x2904291869f0f02 0x37343c18a2f144a 0x160435643ab8676) (w 0xe8449986e90fd6 0x220444888bd04e2 0x148c34f87810756 0x1e0c5178a251482)) (q (w 0x2f921d5c33b1b9a 0x227c44e88790aee 0x31408982850756 0x28bc4b183b108d2) (w 0x373419d878314c2 0xb7c3178383186a 0x2b4c0d584c70902 0xd0c1da4113804e)))))) (q (q (q (q (q (w 0x20e438987cd1076 0x2f8414284710b52 0x89c6af8b43149e 0x2b4c0d584c70902) (w 0x89e01385490226 0x11a406883c10a1d 0x131c11389e50762 0x44c0138ad309b2)) (q (w 0x89e160883c8227 0x32fa1c1c34d0559 0x251a1d5c89b15b2 0xe840988c711732) (w 0x1b741c6869f0756 0x150c4d88d8d0f06 0x44c0138ad3098e 0x358416e8a928757))) (q (q (w 0xeae08980270756 0x5be56c83ad02dd 0x21021d6c93b1101 0xed66cb88571956) (w 0xed40b7846d0719 0x1e1c36e8677075a 0x2b4c2638d8d0f06 0x5be08983ab004e)) (q (w 0x23244308c951095 0x5bc4438d9b1176 0x9e01381130756 0x119423388130639) (w 0x5be2368d628227 0xc7644484711075 0x2604421416f82de 0x15f417c43ab9076)))) (q (q (q (w 0xa045c643ad8c6a 0x31fc5bb8716876b 0x31e40b743c1876a 0x346c31c450f8a7e) (w 0x2d944b086d10dd2 0x9ac195834d056e 0x143e28780268bdb 0x18e431b857d024d)) (q (w 0x183e2be886c824f 0x228c44a83a10361 0x142c07b8cda8363 0x33466a80330942) (w 0x119c3f788130196 0x5da342c35508ca 0x11144f989330766 0x21344d388650b1a))) (q (q (w 0x315462387d510d6 0x28bc4b0867713ba 0x1e0c3c087870d3e 0x12cc1a689b518d2) (w 0x111606584688767 0x265c47c839115da 0x18b4061860703e2 0x219a061c3b50c5e)) (q (w 0xad41d9885318a6 0x131c26a84d90186 0x143c01e81b10d0a 0x20ea061c027076a) (w 0xcac4ec8841145a 0x33da0d8c26b08e2 0x21941e0804b0aea 0x2b9c3e081b110d6))))) (q (q (q (q (w 0x1f041d984c706aa 0x2dec10341b1831a 0x219c1f68227069a 0x20543f0883d1112) (w 0x30c0c681b10f4e 0x2132013c50f004e 0x17b43b7886b126a 0x38c15a8a41075a)) (q (w 0x128407b8ac102a2 0xec440980c5019a 0x12cc01e846508ce 0x30e287802714d2) (w 0xbe44ee8b2b10d5 0x1e0c3c08a2f12c2 0x12cc06184c7136a 0x30e287802714d2))) (q (q (w 0x2274429891110cd 0x9c28780c31136 0x11c41d588408187 0x2de20c6c18d0966) (w 0x20543d3812702fe 0x219c451832b0fc2 0x63441e88531112 0x9e06180270a1e)) (q (w 0xb24452826b1459 0x233c19588bb112e 0x143c013886110ea 0x2c60588aec804f) (w 0x9ec1da87cf0efe 0x2ad402688508187 0x3404608846d111a 0x143c01382dd0186)))) (q (q (q (w 0x614188402782de 0x2405082970187 0x3f456884d908c6 0x9ec31083b5006e) (w 0x61629f8c78824f 0x6364428a9510bd 0x2b6442982bf0445 0x26d43c186dd08da)) (q (w 0x6c430188b88363 0x1e0436e8961071a 0x143c5c989b50f06 0x9e0138ad3098e) (w 0x231c44a84f71865 0x1fb441088fc8363 0x13c2ce42238f66 0x319443942f980a2))) (q (q (w 0x2a221c6c86b10ea 0x35a408984670772 0x1bc58a43ab89ae 0xd8c690892e875b) (w 0x228a1d9c06f121a 0x1d3459489cf0362 0xec428f8733145e 0x29042cf8a6108ca)) (q (w 0xd840f28aab1a1e 0x135c56983b312f6 0x345c46041b1804e 0x32621e0c8c7112a) (w 0x9ac448888f056e 0xf061e08d430096 0x143e4518a9110cd 0xf044358a911171))))))) (q (q (q (q (q (q (w 0x3146d383410a1e 0x35a423383b10772 0xbf46d343c189ae 0xee416e81650942) (w 0x44c1d583c11026 0x343c1aa84a31ad2 0x2b4c0d888eb1482 0x18a20b2c02709ae)) (q (w 0x59432c81b18646 0x1bc68f4027804e 0x2ae4033416580da 0xc8e0b280fb19ca) (w 0xeae13582b7177d 0x21f21e0c26b13b5 0x2aec323450f9752 0x9360ea824c8a3f))) (q (q (w 0x1a22f6c2831335 0x180e0618ae30502 0x231c42f80731181 0x13fc2aa4685919e) (w 0x14c421985328d5b 0x10bc215852e8867 0x14cc4e6852e885f 0x1c642d18cba8e27)) (q (w 0x202c38f80150ea2 0x1c5e284850709ea 0x6940b38dc90f19 0x168c44e41a58a62) (w 0x1dfe2f58d268e33 0x1f8601389090e2d 0x17aa40fccb5103d 0x926299852f0492)))) (q (q (q (w 0x340058037103d 0x23ae672832317ea 0x119247ec65d0c51 0x188414089119972) (w 0x141c2848bfa9267 0x24ce4848933126b 0x2fea49dc3bf08c9 0xc8c5fa800d0016)) (q (w 0x1014601432399ca 0x32e41c98401098a 0xc8c67687ef1a96 0x24d452689331a3a) (w 0x9c49d802719ca 0x101638b80268647 0xc3a1f0c3bb07c1 0x7dc07d8c5715ce))) (q (q (w 0x14cc29785d1139a 0x24ce3f780270a72 0x198c3c780f712a9 0x23ae67288eb0b8a) (w 0x3ec389838f006d 0x14ca4aac4970936 0x184201ac035006e 0x131411d840f080e)) (q (w 0x12842e880f70a62 0x2554499838f0e22 0x9c29c88eb006a 0x24d44e58cfb19ca) (w 0x9c191853919ca 0xc8e12385368477 0x101e2a98aa30c89 0x23ae2d1857709f2))))) (q (q (q (q (w 0x31ba2f5c24b0bd5 0xd409182830186 0x2b9c20083e7098a 0x9c62b849b0942) (w 0x1f1c48e85309267 0x3ec49949638e26 0x12841c78d029267 0x3ec0138c57075a)) (q (w 0x9c4b189330492 0x31bc5fd42498476 0x34742628d0d0246 0x128424d840107ce) (w 0x347447c43ad8476 0x3f41838bfb1896 0x1dfa1d6c23b075a 0x10041f5838f0646))) (q (q (w 0xeb42f584a10936 0x926013823b0492 0x3ec07e87c71985 0xeb411d85eb0492) (w 0x315c58a4249804e 0x371c52a8bf48647 0x9c62b83230016 0x23f429e82490502)) (q (w 0x1fbc50743ad804e 0xc8c6e3819100a6 0xa04009802718ae 0x23f429e8249075a) (w 0x104c5414191804e 0x10143f080fd0493 0x64601381910a0a 0x6460c8893b004d)))) (q (q (q (w 0x13140fb812515c5 0x255a1d6c7ef03ef 0x12841418067071e 0x258c0a180fb0646) (w 0x64411d80270a72 0x12841dd8a20880b 0x10142e7842f0a5e 0x101601381910a72)) (q (w 0x126a209c05115c9 0xc8c4b1442f95ce 0x14e420282810476 0x14e44e580270322) (w 0x24220c8c0270322 0x7da11dc0fd0492 0x12843f7807107ae 0x24d407e89090476))) (q (q (w 0x9c0c885090a0a 0x233c1a686848323 0x7ac2ca856c83ef 0xc8e38c889e8493) (w 0x14bc29e80610c41 0x1c46e58431086a 0x14c2202c191004e 0x225a122c241048a)) (q (w 0x229446488c30cfe 0x1dbc34f894f136a 0x353418944c58eea 0x5140a3836c8b9f) (w 0x17ae65c871286db 0x1a160fb84c50c6d 0x7dc2628d0f11c9 0x21341a68072898b)))))) (q (q (q (q (q (w 0x1314437887510da 0x167c3fd8bde80e7 0x200c5088b85002a 0x27d430144c58dce) (w 0x7c42b9849507ce 0x1ca24acbf50bb6 0x14f462b8191098e 0x1312039c02711fa)) (q (w 0x1d72262c009001a 0x34742b580170a52 0xdb403383e716d2 0x1cc24a84c501f6) (w 0x10140c888fd0a7a 0x9c67d802718ae 0x10c421a852e80e7 0xdb400885ea86db))) (q (q (w 0x9142f644058a72 0x258c20280350012 0x1cc26c853906da 0x2a01ac0270322) (w 0xdb401a89a109b2 0x64401380730a72 0x1ce0b18310806b 0x173a202c9a10015)) (q (w 0x125603680670506 0x173a262c2410bd9 0x343c34245eb86d6 0xd6636e83588bdb) (w 0x14140c884c70bd9 0xc5401380350a7a 0x142430f85eb0186 0xd438b80fd0a0a)))) (q (q (q (w 0x353a2f6c02711fa 0x1c7c3a887430966 0x1a1628485071016 0x1b9e2098ae7100d) (w 0x118c05082970c5d 0x14d43e384c4852f 0x174406186e7052e 0x1a1407e85eb00e2)) (q (w 0x141c30f8191098e 0x14e401a85050a12 0x125214bc5ed004e 0x141414b80fb028e) (w 0x64401a85070a12 0x1dc433f4035804e 0x17841dd852e8323 0xeee2cc89f0852f))) (q (q (w 0xeb224ac36118f9 0x2425083e507ae 0x125400780fd1212 0xf8207ec027006a) (w 0xeb6013806b149a 0x1c741ebc4f91975 0x345400a859f0bae 0xeb400688031a16)) (q (w 0x3f40138035092a 0x3f601380fd126a 0x27c208ec11d02a1 0x33ec07e43ad8e96) (w 0x178c0d240fd804e 0x1424140800b1a26 0xd426b80fc834b 0x2cbc2e6878c81fb))))) (q (q (q (q (w 0x3f429c86590046 0x17fa07ec035004e 0x9ec24d842f0fde 0xd8c26e806d0b9e) (w 0xd8c6678cfb01f6 0x9c01a80fd09ba 0xa062ed857281fb 0x27e21d7c3af002d)) (q (w 0x135c32a442f8bb6 0x11e444644c58496 0x131455445cf9082 0x6c42f48aa8898b) (w 0xb6c2ab41b1898a 0x194448e8d6c898b 0x1bc03884db0caa 0x30ac2b941b18362))) (q (q (w 0x155e2a7856f0a9e 0x2bda176c4d705d9 0x17744bd45db9882 0x7946a484d70ca2) (w 0x18ba0d8c2ed0362 0x254416e88d1002e 0xbb661480bb05ba 0x2b4a2f4c0b308b9)) (q (w 0x168455045ed89ae 0x280c52387948bff 0xcac45e82b704d6 0x1b9e2b1863e8d0b) (w 0x3272385c06f0e15 0x288208dc1510236 0xf9410a84a10a16 0x25a20a8c4db0bba)))) (q (q (q (w 0x1a1443742158d3e 0x1c5e1c48d588d0b 0x21b44e7874b1531 0x158a38cca6710ca) (w 0xcac31f826b056e 0xcac1d545638e32 0x1a142b1886b0e33 0x5443d245639a1e)) (q (w 0x158a342c1e5076a 0x119438b845d0146 0x44c1aa82ed0946 0x6c432c83b30d0a) (w 0xece2f684d708ce 0xed438581511421 0x343c2f9456383ca 0x10f45298a2f0e9a))) (q (q (w 0x22e446085a1112a 0x135c23283b1118e 0x19642f683b30ac6 0x137400641b18362) (w 0x11e443243b389b6 0x6bc43944db906e 0x1b9a0d7c85f110a 0x246a26ec26b0656)) (q (w 0x196431545638b9a 0xd962f083648bdb 0x4c283838f1a4d 0x195c09f825d0942) (w 0xe3c3e4462b80da 0x195c09f825d0942 0xcd410883108d0b 0x2192108c27b13d6))))))))) (q (q (q (q (q (q (q (q (w 0x5341ba433589ba 0x1c2e2cb80168dcf 0xa5e28382970e21 0x5443c783b31a3d) (w 0x14141da81e50506 0x6c40f2c9050bae 0xa0c11d8aec8507 0x11941de83bf19f6)) (q (w 0x2c92141c1b109ae 0x2a2c1f5825d00a2 0x10f40bd83ac8767 0x137419a8863109a) (w 0x130469c417b8982 0x13040d7417b82f6 0x128c051817b118e 0x20ac2ba803d01c6))) (q (q (w 0x46c0688c810c4e 0x2a6c3e3896303de 0x303c04e8aed0682 0x175c4828ccf04d2) (w 0x196414183b30a0a 0x11941df83bd13ce 0x2760d884d708ce 0x20e20bdccd708ad)) (q (w 0x15f446541af8686 0x153c14b41b1917e 0x2192141c4951ab2 0xf84006429793fa) (w 0x1d9442843358a0e 0x231c41788c0875b 0x13762f18a0c87c3 0x4c283838f1771)))) (q (q (q (w 0x1bc09f825d0942 0x141c28480668e23 0x1c7e03786848e2f 0x175c328809d0cbd) (w 0x14a629484648e87 0x2aa23a8c93b12bd 0x14a43b2c09d0cbe 0x3ec0d2452989ae)) (q (w 0x207a0d2c49b12aa 0xcd62f083351256 0xd8c07d801f1221 0x24d40d28ca1066a) (w 0xa0c3b285e10476 0x7e29484d7092a 0x1c7c04e84dd12bd 0x14a426b893b09ae))) (q (q (w 0x8ee1d98466834b 0x17842328283877a 0x7e00f81a509ae 0x696439890310bd) (w 0x135c24a890d0ea1 0x14da19ac01f0b9a 0x2aac3e384d70506 0xd9626b83648507)) (q (w 0xd9414185070475 0x135c19a801f0b9a 0x1c7c29d87108507 0x1734555828300da) (w 0x17ca00fc4d7003e 0x135c3a142838e76 0x21c6674335803e 0x3434521895e810f))))) (q (q (q (q (w 0x356404384bd0cc6 0x333c0f28c230bae 0xcd4282833909ae 0x135c1aa401f803e) (w 0x25b44ef4087803e 0x23c416181e583c6 0x44a043c0870946 0x17ca089cc2d11a2)) (q (w 0xd5219ac43d0b42 0x23c1c04339803e 0xeac1448bef0ffe 0xadc34f86d304d6) (w 0x21c430089dd0eea 0x22dc27f87f50f76 0x44c31043559196 0x12ec0d8835504f6))) (q (q (w 0x113424083390946 0x21c00f88bf09ae 0x135c00f8ad3013a 0x44e49787f2810f) (w 0x1d9217acd9305e9 0x252a19cc0870bbe 0x177469887a5001a 0x21c19c801f0eca)) (q (w 0xce626b801f15a6 0x17741f2892902a1 0x135c00f8ad282a3 0xe0651b885a86ab) (w 0x98c32b82e3058d 0x184430f8219042e 0x14c2ca8249017e 0x135c2e3827902a2)))) (q (q (q (w 0x7c04e8005010e 0x3cc33180f8800b 0x312c24b849b07be 0xce40028354803f) (w 0x141c2848068800b 0x8044968b5a80d3 0x27634f8992810f 0x1441ed806701fd)) (q (w 0x10ac1c7825c80cf 0x231c19e88b881f3 0x3e423240ff9182 0xadc161887082a3) (w 0x86653a898a842f 0x160c27b81df0c69 0x202424c880483bf 0xb1e38788ca8493))) (q (q (w 0x258a07cc0f90941 0x1b40388ccf0a0a 0xce62b8889e85c7 0x10ba1aac77113f9) (w 0x18a1d5c5050a7a 0xe3c5b540638636 0xece00885070a6e 0x162c47d831906e5)) (q (w 0x1447f4319988e 0xf6c002830087b7 0x5460a884a087b7 0x8ea217ca85118d) (w 0x31f412383b300e2 0x9c03685e301fa 0x8ee1ed84d7000a 0x119c24d804f1649)))))) (q (q (q (q (q (w 0x15cc68e84030b3a 0x246c11d85051a1a 0x3f463e85e30486 0x135c00283db004e) (w 0x1c741eb80148477 0x342c006800b1a2a 0x91e1a1887e802b 0x2a9218cc10b0631)) (q (w 0xf5c44a43b3833a 0x13760b381a68933 0x21da1d9c5ad0765 0xf5e43f888107ae) (w 0x97218cc31911b9 0x2400a452981f6 0xce4141882e802b 0x52141c89d113e))) (q (q (w 0x195c32c859f0bc2 0x9c11d84d70caa 0xfaa00ac3db000a 0x9745b5800900ce) (w 0x2614006800b0012 0x3f4013823b09ae 0x257a004c3db000a 0x54004864d06ca)) (q (w 0x3f4013823b09ae 0x1a12004c00507b6 0x1bc00280270c56 0x227c19c8736802b) (w 0x126446040679146 0x343c2178d0f150a 0x3941e5828304bb 0x128c6cc849b16d2)))) (q (q (q (w 0xd9655888a28507 0x5421f5c53d1425 0x19c1eb825d01ca 0x1734687859f01fa) (w 0x9c26b8009002a 0x3f4141800507b6 0x542e68d0f0b3e 0xf6c01384d70012)) (q (w 0x2f6431d4009800a 0x214c00ac31b03a6 0x19e4518879113e 0x3f411d8b9708cd) (w 0x140138009199e 0x1942002c3db09ae 0x3460940098bc6 0x5461608846801b))) (q (q (w 0x22420e9c365113d 0x4ac156423b88ee 0x168c417412b825a 0x220c14a8870825b) (w 0x21ec03f886884bb 0xd966da84568507 0xdca1ebc6dd040d 0xf6e195825914fa)) (q (w 0x36a2217c9e708c9 0x357a24cc9b51376 0x2b8401344d785be 0x327c07144d789ae) (w 0x18e205ec0bd05ba 0x137c2324571959e 0xe4e30f83928b3b 0x228a056c32b0159))))) (q (q (q (q (w 0x129656788af094a 0x17860bf85830df5 0x5fc35a832b119d 0x178e36982df10c2) (w 0x18ae3ae8a1719f9 0xa240bf8d5710c1 0x1b4c2f182b70656 0x25dc69f826b119e)) (q (w 0x367c23445e3850a 0x32f404b801108ce 0x10fc232468588ba 0x119a387c06f028a) (w 0x51436b471196a6 0x1c7e061836a8e3b 0x278239dcc050705 0x1cea3a1c31716be))) (q (q (w 0x2d041c147518dba 0x253c37886dd136a 0x30142ed43838dda 0x176c6aa83668bb7) (w 0xe0c4da87830da6 0x316c4674367980a 0x1df4376475d90ea 0x28c37886d30eba)) (q (w 0x7340c98a348ecb 0xa341bb8173049e 0x21240a7826b069a 0x136c01d8c590656) (w 0xad405187650eba 0x26d43ef41cd8c5e 0x7360e686cf129e 0x841c480510751)))) (q (q (q (w 0x11942338097197a 0x1192010c1cd098e 0xe2458280d1028a 0x117420583a90022) (w 0x86010809788b6 0x28c22d84a30931 0x1d443ba40d186ce 0x1cec4ad85da839b)) (q (w 0x128c22d80a30706 0x119c06281cd1b52 0x34660280d1098e 0x26d41a683590f05) (w 0x2d444be830c839b 0xd9e135874286b3 0x1c4421f806f0dad 0x126618d863a887f))) (q (q (w 0x176e457857d1151 0x366a31dc9d3119d 0x167c4e3473b869a 0x1ce08c80728e87) (w 0x14143e987b1006d 0x5ba01bc53908a6 0x2bb23a8c5391362 0x303c22d80b719d6)) (q (w 0x128c3a885390eb2 0x1d964a78c608ebb 0x1d7629c89530eb9 0x1e323b8c8b1119d) (w 0x142438b806900d6 0x233c26588ae80d3 0x1c5e0ec82ee80d7 0x2dca3bec4cb1b5d))))))) (q (q (q (q (q (q (w 0x1dfe320873b12c2 0x14142e28c27006d 0x18d4513857508a6 0x29ea01bc75d0a72) (w 0xb7415a80370efe 0x23cc5b840378fee 0x356403480b7043a 0x191c32284c70b3e)) (q (w 0x9ec675834d0a0e 0x874525406998ae 0x8744ef880a843b 0x1e044b08639062a) (w 0x9ec62b8ceb00d2 0x8762be8a3880d3 0x277c3bfc479111d 0x1e36630878112c2))) (q (q (w 0x1e343c7c4791115 0x20fc10e88428f1b 0x141462b421d8f1a 0x1a416e821d0f1b) (w 0x1fdc16d8751006e 0x130a01bc5390eba 0x25fc4254069809e 0x8763fb82dd006e)) (q (w 0xdc10e897f0fb5 0x87637d8baa806f 0x30a43d2c40b0985 0x1f1e05e82ed11a2) (w 0xde23edc4d908c9 0x20c2084c14d0212 0x1523f0c819000a 0x142c205838b0396)))) (q (q (q (w 0x154a0e5c049024a 0x14ca2a9c3cf0b6a 0x324457f4533991a 0x118c0a287128b6b) (w 0x14bc23589348fdf 0x32c202803288d7 0x102c22d4033819a 0x26b4317440588ba)) (q (w 0x1fee16f8bad0fe7 0x34ea3f9c7f30c59 0x9ac056400b8016 0xa6a401c34d056e) (w 0x30b4310480782c6 0x116c20685e49017 0x1c41b545e588ae 0x207e683889e9033))) (q (q (w 0x20ae21e84a90e6d 0x20be32182370c8d 0x13c6015802d09e1 0x22c627084df0015) (w 0x206a479c6a90edd 0xc4c88289021e 0x494261410f82f2 0x2d0458e481b8816)) (q (w 0x14ec0d349098fc6 0x24462828b56834f 0x343c6a384a90505 0x3ce079849e8507) (w 0x115a48ec55b0a5d 0x2312206c40d081e 0x132c610492b8b46 0x100c641891c925b))))) (q (q (q (q (w 0xdb4389491d8a0a 0x24be10f818a8e27 0x35e2221c4430015 0x168c421446f88de) (w 0x1fbc23249339096 0x235457647ef88d2 0x36b444148d58752 0x2cc249ac8cb119a)) (q (w 0x2c2c55e45018a02 0x132c52f493b8952 0x25462ef88b09297 0x195465284e10015) (w 0xd8400544e1930e 0x261c270895586c6 0x255e16f8ae089c3 0xc44185813f06d5))) (q (q (w 0x257e236888a92b7 0x224444a81391119 0xefc1b6846492eb 0x2e4092845a86db) (w 0x25ee205845c8173 0x194c53181470015 0x137c233497d8ca2 0x4fc407800b1303)) (q (w 0x261e185831112b6 0x2606037898106d5 0xc344c083690015 0x142c5768d830132) (w 0x58c0f982a10c42 0x2bb21b4c27b130e 0x30c04c87cf076a 0xfa4583498184f6)))) (q (q (q (w 0x24bc285812700a6 0xed431084690316 0xfa2093c07104f6 0x100e2b685730806) (w 0x260415081270539 0x30c185824b101e 0x49e1b4827b03e2 0x92e1388b871611)) (q (w 0x23ea1b4c27b0621 0x20621cdc6650736 0x105c2f9481980de 0x172c00544178b56) (w 0x5b40f345c98b92 0x2bb20b6c6030186 0x99430840b5816a 0x278c2bd831883cf))) (q (q (w 0x1b743a786f113fa 0x14ba132c3430dbe 0x15f442c43198a66 0x15ee502874c8a67) (w 0x1bdc02f84d30835 0x106e20e81dd0d8e 0x2bb214bc259052d 0xf1c4a340a18142)) (q (w 0x6644f9817f129a 0x19d436d897909ee 0x210220ec6df121e 0x110444445cb88f2) (w 0x132c44c46039116 0x24be098884e8def 0xc621e7c3cf1891 0x2a13fc27f1972)))))) (q (q (q (q (q (w 0x20aa18cc5dd0bbe 0x137c63949478af2 0x18a45dd862c9303 0xcac2f08774930f) (w 0x23da2f0c2c911ce 0xd5612c857706aa 0x2447bc3630015 0x2b2a004c655130a)) (q (w 0xef43e4498585be 0x234e16d88d28f93 0x2626283850915d9 0x264646481cd10dd) (w 0x135a4c9cc751191 0x9f413f44d7800a 0x9a4cbc61f04ff 0x11c4499499b9836))) (q (q (w 0xc7421e85f30646 0xc7c16687770e9e 0x1401a89930156 0x18c218ec99b1a1e) (w 0x6ec2848c810c0a 0x9c4cd853d031e 0x2bda0c7c31d04c6 0x1dec36e8677180e)) (q (w 0x64c18f82cd0eea 0x14f40c781cf063b 0x9c4cd873b180a 0xc720c7c005006a) (w 0xd44cd873b180a 0x1b1416641cf800a 0x1cec60280ab063e 0x74415a8005006a)))) (q (q (q (w 0x73c4cd80270a7a 0x2f0457b40ab8076 0xc7c166877b0cee 0x2ac127818f056a) (w 0xd44cd873b0076 0x255c0134035800a 0x140104035806a 0xd460d89570a7a)) (q (w 0x63e1a688748157 0x3fc2f9843d010d 0x28bc39e874d010f 0xec44c789af0e66) (w 0x1204263841908ca 0x233c69a88c1089a 0x3fe46388b9000a 0x1cf43a78417010d))) (q (q (w 0x1e0c3c08785145e 0x34d44608a011216 0x120407f88c71172 0x21e00288cf089a) (w 0x3fe1a6832b0a3d 0x21e6878a41010d 0x209a0e7c00511f9 0x27fc45a8ab7155e)) (q (w 0x343c19d89751652 0x22ec19a889683a3 0x253c0e888c31192 0x1ddc3b78a2f0e9e) (w 0x115c25186350eea 0x5c0028d0f010e 0x2ac01a8597039e 0x6145398684806b))))) (q (q (q (q (w 0x73e1768b34810f 0x2e0a0e8c0350a85 0x11c0fd84cd0892 0x1bfc35f86870cc2) (w 0x2044ee41fb8df2 0xc761de87ee8103 0x81e103832b15bd 0x11a426380c51321)) (q (w 0x81c463431f88ca 0x1edc16f885b02fe 0x9ac46488250fe2 0xc8e43782b71936) (w 0xcd64c485270889 0xcd46578cb9063d 0x255c317804519f6 0x8fa022c3231192))) (q (q (w 0x11460d803d0f8e 0xc7e0658690808b 0xcac4ca817f10b5 0x1445582b70952) (w 0x21bc13588c7008a 0x202191cc791362 0x315c134886f02fe 0x1f1c43740818c42)) (q (w 0x1b4c5f0876b113e 0x20444088ed0eea 0xf446382bf0952 0xc8c29e833510b6) (w 0x11602280051156 0x206195826b14e1 0x81a191cb9d10b5 0x81e15f826b02fe)))) (q (q (q (w 0x20219ac3d71811 0x1b2c1154081857e 0xf5e0cc894c8677 0x9ac27b82b9166d) (w 0x1eb4600856a8833 0x147e254894a888b 0x32e06587110bd1 0x216a222c54f0889)) (q (w 0x232432e804d175a 0x32293c045116a 0x167c29385dd0bbe 0x1ef438880cd088a) (w 0x1c62006c0450196 0x21bc25180cb8146 0x34468845708ba 0xf43e3400d918e))) (q (q (w 0x30a420588d48a4f 0x17a600780110bd2 0x2bb41d380b900a9 0x20c5d088d30312) (w 0x152302c0bb05ba 0x2f60c481c7017a 0x72c4638a031179 0x102c05e82a3062a)) (q (w 0x9f4614895315da 0xb7402283950c0a 0x117429385e90176 0x1c6443740bd8176) (w 0x28c25188c7017a 0x22f20c4c45708ba 0x231c1958a03001a 0xe5405e886f008a)))))))) (q (q (q (q (q (q (q (w 0x3212006c23f0312 0xeb443b40458f62 0xd0c47a88aa817b 0x6264638881108a) (w 0x212211fc34311e9 0x16644fe427d829e 0x22c46a2800a875b 0x181658084648bd3)) (q (w 0x2112318c34d119d 0x2f6457b4691801a 0x21e440f81d28d7f 0x3c08041d39136) (w 0x460088100801f 0x2bb204cc09915d9 0x3c457640b38166 0x3d607a8aec81e3))) (q (q (w 0x28a205bc0b715d9 0x13fc2a941018bae 0x7460e885408aa7 0xd9a089c1410225) (w 0xb241ed4367856e 0xf161e288cc87b7 0x1cc22a0c44d02dd 0x13dc20b46ff89ee)) (q (w 0xcd615b8334882f 0x226a398c43d118d 0x1ec644688b909d2 0x1762078c0f10141) (w 0xd4c38b45d9828a 0x9c415d86650d16 0x14540bc839a8e2f 0x1912333c6670a2e)))) (q (q (q (w 0x36e23dbc5b1069e 0x32c22e47bd976e 0x221443d84a90197 0xe5443b867d10f2) (w 0x239c3ba869f1566 0x21f44428b391102 0xb7c00287f28cfb 0x11b446888788fdf)) (q (w 0x218c5598877072a 0x21f434f8b390cfa 0x32a233ec7ef110a 0x21ec442867d0eea) (w 0x19f60c288810fde 0x3465398ca701a1 0x1fbe44288870fde 0x1dcc6be81711941))) (q (q (w 0x13646448a3d10fe 0x66456984c709aa 0x221c43e87ef109e 0x28ca0b8ca490a1e) (w 0x221c39d89b5057e 0x26d23b9c87d0332 0xec44c5890f0f0a 0x221c3b980c508d2)) (q (w 0x221c265887d0332 0x3420b8c17110f6 0x5c442740d1830a 0x22144438a4901a2) (w 0x149c53d41718a1e 0x1dce52488851762 0x29ec4d9808110c5 0x1dcc32c88850952))))) (q (q (q (q (w 0x213c0b8800510f6 0x21dc33e8a6c82e3 0x303c310417182e2 0x1cec26083768cfb) (w 0x213c01e87c704b2 0x5c453d84ef12ae 0x13be3208a4510f2 0x1f1c60284c10705)) (q (w 0x29b44ab803d09de 0x21dc522887902e2 0x21ec254888489df 0x14f447e4773800a) (w 0x1dcc27788868fdf 0x1dce1c5845689df 0x1f6422d80a31005 0x218c251879f101a))) (q (q (w 0x291443c81710eba 0x12a443d8005110e 0x13be2778881110a 0x149a3aec7d3016d) (w 0x200e0b88a7b12ae 0x218c27780811109 0x5c44ab884f1006 0x11c443c480394f6)) (q (w 0x255c42748279006 0x20e444284ef0102 0x218a277c171104e 0x22140b884ef006e) (w 0x13be4018a4882e3 0x1ba44b482870c6d 0xa1e27b897912c2 0xaf615e826b026d)))) (q (q (q (w 0x200e4cc85bd1795 0x42159c08f0565 0x3a413c09b027a 0x210a09ec827027a) (w 0xafc29948278afa 0x20e415f885e9073 0x211623b81b09073 0x2272424c57d111d)) (q (w 0xefc01948638afa 0xc7c3894033877a 0xc7e2348465019a 0x4c2389c13109dd) (w 0x6143f3487b8cb2 0x21fc23c882690ff 0x15f4459487f9092 0xa1400281309103))) (q (q (w 0x12a453848d390fe 0xc8413688d30bb6 0x21fe43f88390a66 0x11d64318475104d) (w 0xdda469c4771091 0xad411f48d584b6 0x24214897c9217 0x242c41340098cb2)) (q (w 0x21fc30785ed1386 0x176c306800902e2 0x14e42ba80050cb2 0x21fe3f388d30362) (w 0x3e2485c0370c1d 0x1f242328cfb1a52 0x318432385db098e 0x183c0988bc309de)))))) (q (q (q (q (q (w 0x255c317853305ba 0x21fc31d834d0a72 0x191e46981b10fce 0x18bc055803705c1) (w 0x234c0d885390c8e 0x277448546478fce 0x12a4630878112c2 0x21fc31d86470bb6)) (q (w 0x191e46981b10fce 0x1f9c46980370361 0x14cc4ab882690ff 0x183c1958bc301a6) (w 0x6c41a6864510fe 0x173431d859f11a6 0xf02069c7e70c8e 0x22021e0c26b12ca))) (q (q (w 0x12c456d464781a6 0x2206236886290ff 0x1392469c4190db5 0x61401044e582fe) (w 0xac2010c53f14e6 0x20e40cc89f31282 0x191c0698a410a66 0x18ec1a68a2f0dba)) (q (w 0x143f38021000a 0x1e0c41cc0d3004e 0x16fc10686f49217 0x191437887ed1042) (w 0xad41a6883917ce 0x27242c680170c5e 0x18ec323890b010a 0x30f237ac575000a)))) (q (q (q (w 0x1dd43f688210b7e 0x20e44da8be70c8a 0x191c4e4858d069a 0x7e448580050c76) (w 0x9c37a84571942 0x61429941f981a6 0x29043f381e902fe 0xf5a37ac32b01a6)) (q (w 0x28c33a8937078e 0x21c22e86d50a66 0xe8428988630e6a 0x29043f386f5072a) (w 0x2202043c64701a6 0x21c3078a730a4e 0x11d623a80878fce 0x196401189810bd1))) (q (q (w 0x5c4123824a8a27 0x31c51989b48497 0x16fc2de822309a6 0x144c31d804d069a) (w 0x1f9c2be858f0496 0x176c0698a410b1a 0x21c41382c103f2 0x31e32385330332)) (q (w 0x208433a81770369 0x2ecc2be86df0fda 0x191c29981990b1a 0x144c11f817082ef) (w 0x111c22481770c76 0x7e42ed87e70c36 0x209c29980390582 0x1c742324039810e))))) (q (q (q (q (w 0x116c22b843f0e22 0x34c0dac4a302ef 0x16f661d863889a7 0x92c289863b069a) (w 0x31c2be832f0296 0xb040698a410fce 0x191c2998199104e 0x31e043847509a6)) (q (w 0x52e1a686c50c71 0x2a541a180e716fd 0x52c31d851302e2 0x31c30d8039065e) (w 0x29cc299847509a6 0x7e42ed86470fce 0xe604388270582 0x218c3ba84d313b9))) (q (q (w 0x34c52083c10c3a 0x183c135832b104e 0x52c32c863a818f 0x110443184d3130e) (w 0x183c195826b018e 0x21c41382c10072 0xe63f381f90bb6 0x2112043c40b1859)) (q (w 0x295a01cc8490072 0x184a063c32f096e 0x2192069c379049e 0x2e8a0a5c85118a2) (w 0x258428a8635072a 0x33146de417192f2 0x217c27b81bc83f3 0x16b466f41bd9172)))) (q (q (q (w 0x93e2828d748497 0x9ac1a686c511c9 0x11d62f088608783 0x1172269c1710f01) (w 0x14ce36b8b5d0752 0x11d646784751191 0x178442c45ad90ea 0x1b1623886908c1f)) (q (w 0x194432983611161 0x127c0188d288dab 0xb941ef85930976 0xc66e4031985e) (w 0x17142b646df815e 0xef41d783928deb 0x1884607827f07ce 0x7c005427f8a0a))) (q (q (w 0xeac2e289cb122e 0x32a200fc53d0a0a 0xe843f543af92c2 0x1ebc1a682068743) (w 0x33a238ec7e9103a 0xc4172834112ba 0x1f9e0028d2285cb 0x1cac0bf81cf16dd)) (q (w 0x218446784a30fce 0x225c46184f9006a 0x1f9a0e7c0051192 0x73c2cb801708ae) (w 0x231c2d088c0839f 0x113c34847e79172 0x22342d0888e889f 0x28c38c8a66903b))))))) (q (q (q (q (q (w 0x20861ca845d11a2 0x21043d884a913ae 0x207423c8a41114e 0x208440f47b18fce) (w 0x210c53b84e913ae 0x1f9c23c87b10b42 0x113c0e88a41103a 0x1ec660c88ba83a3)) (q (w 0xafc4f181091351 0x1f744f884eb0912 0x31140be825913fa 0x744fe888b0c06) (w 0x1a7c3a786a90cee 0x1dd43bb876f0ef6 0x96401e87c71306 0x32a421e83ba8213))) (q (q (w 0x13ae41f883b0777 0x1c1c0be834b1351 0x19dc62289f11956 0x1ddc3bd869f0e9e) (w 0x222c3d18ca90eea 0x13ac16a84790fba 0x20fa084c2590212 0x13ae445817d88f2)) (q (w 0x42456784a90f8e 0x1f1c59f4109807a 0x42444a846d1146 0x20d2084cd0f007a) (w 0x13a442987c708f2 0x42442f885109f2 0x74429e85a7007a 0x52c1d686708213)))) (q (q (q (w 0x22541aa8872875b 0xeb612c83ad0c07 0x52c254835510d1 0x180e1d686030e0f) (w 0x275c42983950195 0x213425484f909d2 0x180c42f885510a2 0x14f422781090197)) (q (w 0x22a2084c1d11a1e 0x230444788590776 0x343c29e8109117a 0x168c227410983a2) (w 0x13a6236889c8777 0x1cac30c82b90519 0x21b422e817f0146 0x1dd4369885905da))) (q (q (w 0x22f4236889d0c6a 0x168c23c89328b47 0x36ea2d1c8bd000a 0x343c2d184a308ae) (w 0x14f44478597002e 0xeec08481d11182 0x36a00bc109039e 0x224206dc11b0166)) (q (w 0x5c3144109903a 0x2da08dc6410cba 0x18ba0e7c5070a12 0x131c27941d1802e) (w 0xde41a085f10cae 0x167c195814f196e 0x1de43bd87230cee 0xad422786710777))))) (q (w 0x165e43280170c5e 0xad443683bb13b9 0x5c23c862f0b2e 0xb2c1dd4597889e) (w 0x1ddc86d13ba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(3,15089733908562725355524),(4,77078208564479684828078267),(5,13825851550),(6,136905305038960),(7,981874339568910491),(8,981891931754954907),(10,4612194984565083168809),(11,1121528264315969647),(14,23891640325),(15,75264524660127114920157353),(16,1144051210724745385),(17,1148554810351902895),(18,14228693186),(19,136904634491092),(24,72846451587901480400019637),(25,8892375605648502759575),(26,1121528264315855017),(27,1121528813870030973),(28,15704498285),(29,1245321),(30,1376393),(34,1058470169394167970),(35,15089778950057228369924),(36,15906611389),(37,563009333962121289),(38,69826371182633),(42,13691617436),(47,14942214005766452543494),(48,98417969004711),(49,1715940185088679977),(50,170432825565222),(51,72543371434126900248412244),(52,121510666272941),(53,139652607475807),(57,66800088351750974822719645),(58,25233924137),(63,1711436585125765173),(64,68725651185705),(65,7859128224800700661913),(66,210015244574799),(67,15235522757),(75,14295433364),(76,106663500800149),(77,106663500800151),(78,1896136403697107042),(79,837767947586076827),(80,7158138430403755819156),(85,1121524965579645097),(86,21104029887807487729592752175069577220),(87,10182981046451145187346),(88,873797844385079445),(89,959373384130699413),(90,873797844385112213),(91,959373385405841557),(92,117110673219737),(94,11806753969071364571196),(95,14027440332),(96,116558635663509),(97,846779546229661850),(99,68727597367325),(100,1252017190694215698),(101,8043591156436852113515),(103,106663500832919),(104,75264524561023180683075709),(105,6491004971315210995288227581460512),(109,64382457960849614180630664),(111,1603413424443719748),(112,11585118262331840045082),(120,58639470021870316919373972),(121,990912328102043805),(122,873801142919995547),(124,1053964373293850778),(126,136903896236219),(127,572025879401316405),(128,1148547663124029642),(130,1342132618984276011),(132,1080992568865316936),(133,1441185969377509405),(134,6491123774565774360724352868352029),(135,419241834482153723785581903619685368332292),(137,9408920470160737034395),(139,71939757254703061325463722),(141,1121528264315101295),(142,828761849185181854),(147,8670816494189920190616),(149,1396146674166145055),(150,1630372891680661578),(151,210015244001311),(152,139650057699387),(154,11216124833512066236456),(155,14094708658021329158175),(156,69827377897575),(157,9408924974860211888323),(158,119857237680279),(165,810740300292915272),(168,136349643374649),(169,17046683769),(170,195720317820963),(174,17047683198),(175,126034132481866612198375459),(176,4686036005154961473596),(177,11476992165),(178,8670969634170376511647),(180,572008833749524505),(182,8080547705979137286298),(183,1736856),(184,1878118150991347810),(186,170982447480891),(187,126458602889368),(189,1053963273782337690),(190,119856968712265),(193,1541591888941272553707278082113540),(194,136905372278937),(195,1121499673456353443),(196,8855419042364134391864),(197,94569275629730),(198,1396218150341541991),(199,139650056839220),(200,1661890392088027209),(202,170432825466915),(203,1612358492499599401),(207,10847144907794660253730),(210,6641584539450678804578),(211,8892380109246452523170),(212,15436030054),(215,102264782446616),(216,136355146301549),(218,126458132627549),(220,1333096278779002897),(222,1035920281594347579),(226,8597029514596345782420),(229,1058467421688979645),(230,69825297031190),(231,1040456322788008085),(232,1121528264315568239),(233,72544183289048721563910228),(239,4612194985665333264454),(241,15704465514),(242,1053911040402358328),(243,596759038729728515202618851496),(244,441390150904619044),(246,136353669906505),(247,8781713157804248031390),(250,71335294344902343740719266),(251,1144046262452289660),(252,37783101309037069017194537),(253,258937625823242484991772593896565196514078413247528964),(256,1459212463790161989),(257,1441185969377484837),(258,878300893853974677),(259,314474551197984525447384317956),(262,1441211808303480877),(264,7527113854721228750996),(265,8781708649255677673628),(266,1896084170183860260),(267,16644472889),(268,209463877877798),(269,77380144857964063808143528),(270,4612172440176251281444),(273,579387977797812130688010534940),(275,116558433779769),(277,792373507637275007030577659936),(280,139652204839033),(281,1720571878760570927),(282,14094708658021329158191),(284,77380144857966262831407275),(285,16107118704),(287,562999985160257561),(290,1044962122311000235),(291,128655343566911),(292,1333164457022914577),(293,118478899786350502980222982),(294,8781505959783715618859),(295,129208120000699),(296,1765453939715137602),(297,1441214006924009504),(298,11806479191216153272361),(299,1657393389933281325),(301,11216124826914795126824),(302,614074481177551579073395228692),(303,12483264575),(306,3467919703781366815023703724857236933285298180),(307,1148554810352296126),(315,427415423581759406123752360328824545656836),(316,8670969634171584471212),(318,10201563169),(319,8671010166568163647656),(320,8671010170415783207082),(321,114856808354507324237709437),(323,126035128889809657284673589),(329,1058453127232397461),(330,4612172439626495467540),(331,13577614348312811831337),(345,10182981076688318988309),(349,14647012050793696116740),(350,14094708658025691258911),(355,9150639029328660070468),(358,1711496515489841277),(359,1720444884228071486),(360,837768495127011420),(369,9408897951063156179119),(370,7748477226726383111397676519170175),(371,15436857547),(373,948299853193923863182257569851),(374,1121516718034165913),(377,15906545853),(378,52177918696914427649436388845980712978),(380,16108069021),(384,16644735096),(396,140203773485214),(398,1044962122311254211),(399,127558852591769),(401,107603253139530841525674037),(410,314474551197984523798116876292),(412,131955623100497),(413,980545229311931267331943366688),(414,13355951675504417628234),(418,1441184320110108703),(425,14462598669197799194630),(426,508965586664333353),(428,7010605020107941036181),(430,210015244656719),(431,117572721930475793989894150),(434,120960977641658),(435,32439150051348),(436,846779546430947482),(438,127558852821199),(447,1148547113099509926),(448,108207716049331009153196130),(449,176480139542578),(454,1144046262183952436),(456,126459072594119),(457,909835989534924979),(461,7971157823259966379557825250639876),(464,1603340848153141321),(466,11953868503918762827842),(468,13691822274),(469,1121525515335098537),(470,54407860497633217973289001),(471,229256563925083),(473,196820165517359),(474,15772115107),(475,1468216364308684866),(477,5172593859275835593719730020253721),(480,572025879401005109),(481,229253677752355),(482,9372063003112614830206),(484,208915598319661),(487,17780270328602092265278209970992627716),(491,1333122118107602952),(493,4612194975766976831529),(496,13356523701927467139146),(501,1153058409308135593),(502,954862088324022309),(506,195719647174733),(509,128452353245149422426865732),(513,71939757254718455763452074),(514,14295867540),(515,38387453542908282603651134),(516,9445818464106941366448),(518,15906545869),(521,13758865588),(523,13578415989046484197455),(524,1878118149514502185),(525,172879228499638258845803380607088704225286),(526,1400676113860436009),(527,4612194985665668538409),(530,1712331),(535,140754602934423),(537,1044962122311262374),(543,1035937328923869333),(545,69823805015464537247465630),(546,8855509141299683565765),(549,14020484870501961801781),(551,16712073328),(553,1085496718383702214),(556,633898146676459639960375787690),(560,130306423758996),(565,8781695141207789322393),(567,16644735128),(570,1144046258022760501),(586,1148544913472184495),(588,1711436585126035515),(590,1144050660901961848),(594,14631469149),(604,1711436583582212125),(607,14832845012),(608,12080971833),(610,1121499123700572329),(617,1724995763660750946),(619,1121516717966958718),(621,12080840756),(622,95668988608679),(624,140754603008187),(626,16926917054679145565569032),(627,111230030877621545312542822),(628,128657088397385),(629,14630977626),(630,1603350193397932105),(631,16711630906),(632,170428060835847),(637,195717969240100),(638,140754199945385),(640,1878057675569782834),(641,1878059874593038386),(647,1144046262184001594),(649,140204444623035),(653,589331096225663323305812541612),(655,572025879535648859),(657,196819494387719),(659,1121513417351692441),(660,70730351788226114873680031),(665,959378881420394647),(672,1245269),(678,1715923141249335328),(679,1663173),(681,13355929156956256428111),(683,130857655902378),(688,10182981076687983411221),(689,1148554810352263390),(691,3449113),(696,1711487719396319292),(701,202867143884836),(706,202317723713613),(707,11437936187782608699414),(708,1441185968840581145),(709,2292105426830165765949484571869188),(712,2515296122368746694291070814126084),(715,5172631015614923141304355247587353),(716,3121521),(718,17114456262),(726,1144046258828411006),(730,563009331009093680),(731,13208350698567593484326),(734,4612100383681993441312),(740,132507192090782),(741,126454038577225),(743,15436284006),(748,1076489519061786775),(749,128657491075162),(752,68727060471849),(753,15533302556870214402101),(754,1067474072261460123),(755,195720250826797),(756,1153061706165346478),(757,628944269017304655424904216730),(758,1148554810352263352),(767,37783101313565410609201212),(768,1116991672023973949),(770,140201021694126),(772,67405768890801585246396594),(773,229256563884123),(775,8633832899960529305653),(782,231453774987314),(789,886436100600791353317529542754),(792,17046667327),(797,139653681234029),(799,1711436585126035509),(803,128651249950822),(804,1720444883556876335),(816,14351864145614343290884),(817,132507057873052),(818,14499438098204019703812),(819,65305546098163960627262069445190795268),(820,14794586003383372529668),(821,14794631044877875544068),(822,14610163604140780027908),(823,15089787958356128956422),(825,71335294344902343807885467),(826,3481897),(827,3547457),(828,11363640238757300838436),(829,14315015698961427202052),(830,15168192693),(831,1603343596932210761),(832,124825206662251983023669283),(833,14942204997467551956996),(834,1035945025438384280),(835,14351918195407746891782),(836,14295400541),(837,14610172612439680614406),(838,3514715),(839,4612100383681926307882),(840,136905304703000),(842,3219733),(843,3252501),(846,3252503),(847,3449189),(848,1117019163908702332),(849,3219739),(852,3383643),(853,3416379),(854,13355938164705535516714),(855,6369414459848786694579663816376346),(856,1468216364308684869),(857,3252519),(858,169328817643556),(860,3449129),(861,208915598639163),(862,3547433),(863,14057256752663617314868),(864,3219755),(866,136905304703061),(872,3416373),(873,3449141),(874,140754603065531),(875,86871620378773),(876,176478528954409),(878,3449143),(879,3501622658611193589859203467763243903359320085),(880,3547447),(881,3383611),(882,3416411),(883,1441185969646010397),(884,229254751731762),(885,8781713157805590405283),(890,8892393622248183578794),(891,981901275522916436),(893,15532644931812305838116),(894,3252549),(895,508967238280994857),(896,2679109),(897,14294949909),(898,3252551),(899,4422011002789703508118455892811817),(900,28253823017),(901,1080992569067528389),(903,126457058943127),(904,15436652694),(905,1144051207033487528),(907,3501362649983661741390878488796536575522553860),(908,68725651185684),(910,8486074299785392070697),(911,76773837048544655872082074),(912,12080586804),(913,3514721),(914,11438098344859400626217),(915,70729097265500169176367258),(916,544994935116857380),(917,563012082405703716),(918,3481957),(919,209464213692484),(920,131949717495881),(922,169333179719716),(923,4612194985665668808784),(925,17047175231),(926,3416427),(927,3481963),(928,14647124667723489001476),(929,25637544063),(935,3481969),(936,1121528813870284981),(939,227055728476210),(940,1085495069048856744),(941,1603350193733214249),(942,1058463023441027221),(945,563016481458847800),(946,27717001307),(949,169328750534697),(950,1396185707433099302),(952,139652607492189),(953,120960574906563),(958,572025878327550011),(959,15704342553),(964,11363757331797856657449),(965,8855509141299683492042),(966,129208119943349),(967,14630469657),(968,1396182409099517974),(970,37782916629923850497703956),(972,208915598368797),(974,1720444884227596335),(976,11806488233050225582105),(978,121510666215580),(980,1711436583582261301),(982,8855509141298811019459),(984,9371999958209550753903),(986,14295793821),(987,210015244656687),(988,119861063286980),(990,38094646352575030115476774174121510233378448785412),(992,11275534393),(994,202317723713553),(995,1121513417351569544),(996,130857454854339),(997,2031768),(999,15772180658),(1001,15772065955),(1003,13209012797536503578694),(1005,14698463391),(1007,17046896766),(1008,8456454161),(1009,210015244501051),(1011,1080992568865423471),(1013,195720318378052),(1015,1144051210657783977),(1017,139654688342185),(1019,136905372786872),(1021,139654688219289),(1023,1603407919570575428),(1025,14094924830806597451855),(1027,6936804533563976671400),(1029,13691822258),(1031,10403119255),(1033,15436701895),(1035,102266125508775),(1036,17047347391),(1037,121510666215613),(1041,1085494518957334697),(1045,4612194985665668800585),(1047,210015244501039),(1049,569483248557709473859642834972),(1085,9482747982697156902971),(1087,1711436583984865309),(1112,17114587310),(1128,117111143178393),(1129,1400736589013229609),(1130,6491123774564630644571886808530976),(1131,1071986469458452675),(1132,3121509),(1133,122059616534681),(1134,14462598659850004201478),(1135,1387175209643450404),(1136,15121652085187000624538223610226065412),(1137,255039224581416696507137130500),(1138,208915598770229),(1139,208915598811189),(1140,210015244632123),(1141,572019282264277054),(1142,1711499812279394396),(1143,3383607),(1144,1015929),(1145,3121499),(1146,4612095880082298961945),(1147,1148531167496462510),(1148,1062978719374139562),(1149,14499483139698522718212),(1150,139654688801000),(1151,1736825),(1152,8781708649255677542556),(1153,544994935116832809),(1154,15772475570),(1155,11437445230550160130089),(1156,1720545490481143864),(1158,140203705983135),(1159,3481959),(1160,1085496718383702182),(1161,66524480446500),(1162,15704490083),(1163,14967070894),(1164,572025878327238678),(1165,1148554810352320734),(1166,8744815164409612288203),(1167,563010433741979690),(1168,563010433742094389),(1169,1603409575146987618),(1170,1085496718316355754),(1171,1630365194897940522),(1172,1071985917487964323),(1173,9150665994297548857451),(1174,209465488662587),(1175,1144016572014460968),(1176,195720318345252),(1178,9372062984414675451996),(1180,4612100382032457539620),(1181,4612172458870298001482),(1182,116554340130821),(1183,197370860912702),(1185,9150639029325103300719),(1186,3088681),(1187,4612194985665601691721),(1188,208915598630972),(1190,1333094629511577608),(1191,3383679),(1192,140203773485279),(1193,136904768397481),(1194,140201558532283),(1195,136904701190297),(1196,210015244476475),(1197,9371792768990681874602),(1199,14630469717),(1200,3416445),(1201,8560329705973794463902),(1203,1711436585461309493),(1204,1603350194404778020),(1205,210015244378174),(1206,25569468472),(1207,3088705),(1208,544992184458739750),(1209,837768498012741756),(1210,131956831412296),(1211,3449209),(1212,3416421),(1213,121510330736788),(1214,9445881516151394648251),(1215,140204444623079),(1216,140754603090127),(1218,1153058409308037273),(1221,196819494158374),(1222,196819964190790),(1226,37782326334113491792052260),(1227,1044962119291134120),(1230,1387139475112755220),(1231,208922041360497),(1233,23892639749),(1234,71939794188723605458084010),(1235,126455917600820),(1237,208915598811195),(1240,136904768397465),(1241,140754199945369),(1242,25636626526),(1243,208915598630965),(1244,1148554810352296158),(1246,16712007737),(1247,4686036005156035461182),(1248,4686035995257142181913),(1250,27918278712),(1251,25636626542),(1253,1085495069049110735),(1255,15385584476995955048555),(1256,1783483729642348581),(1258,38365611197765780921311502653806152128594427559940),(1259,563012082405703748),(1261,11363577188362316300313),(1262,208915598639157),(1265,175925618933791),(1268,13135162773042952421444),(1269,918837140468826260),(1270,4685968424769855832102),(1271,208915598762044),(1272,1657386792527724585),(1277,1612358492768493606),(1278,1657386792527667248),(1279,1657386792662171721),(1281,1035896640953155644),(1283,11363464597822077575204),(1284,8855509136350269907053),(1285,210563725279268),(1290,1720444884228071518),(1292,1657386792662171689),(1293,14020561426196525269084),(1294,10920981429183024775176),(1295,8781695141208057520291),(1297,1414164371814653978),(1298,196819964190755),(1301,140754603040975),(1303,3449191),(1304,52178243255081260602010120081843200026),(1307,1612349146651181097),(1308,69827377856603),(1309,25502392397),(1311,72241988714110318246510746),(1312,15705358435),(1313,14899732639),(1316,14228602938),(1319,15435874389),(1320,10920981429183024775204),(1323,563016480049299512),(1324,563016481123303480),(1325,13758865594),(1326,209465488818270),(1329,1153061708514156719),(1330,1612398075589779559),(1331,8855491124149307170868),(1333,563012082740985903),(1335,4685981961960506916923),(1337,136905372377257),(1339,1053962167961600093),(1340,140204444623080),(1343,1914091971288031279),(1344,1711436584052023349),(1346,68726724976666),(1348,106663500783767),(1350,3023169),(1351,1657393389933281360),(1354,170431215001641),(1355,1053944575775555645),(1356,13577366650333239763017),(1357,1564831),(1358,1414200106009714714),(1359,107606351922296704683540516),(1363,8670987641972017627331),(1366,563016481458839608),(1369,195720318345284),(1371,1720444883825385566),(1372,1058450378587398298),(1374,208915598770267),(1375,1585318752055590937),(1377,1053958868621434964),(1378,11363865418738669363250),(1379,8670825501939333480623),(1380,9371999958213174616116),(1382,4686036006805235810396),(1383,119860995530845),(1385,126458737156282),(1386,210015244214303),(1387,25636626463),(1390,208915598319645),(1396,1441185969645985817),(1397,111230030877612750226153496),(1399,118488824206697214043758598),(1400,175930249535513),(1401,8892402629447102578844),(1402,8892402629444485013660),(1403,11806753975671052017716),(1404,11275280424),(1405,1711436583984914485),(1406,1071985916682657955),(1409,1117012562744901725),(1411,8781713157803979694253),(1413,14056842373115293614154),(1414,206720266993785),(1415,1657393389933035568),(1416,229255087276082),(1417,126458065084500),(1419,421968579602586680978829017893690633486342),(1421,419241834279339531269379410358770293850116),(1422,1396185707433099286),(1423,202318529044497),(1424,1342130966160039973),(1425,11806425148020826218537),(1427,4686035996356653686809),(1428,13577884630811042218090),(1430,12765570287955625025562),(1433,126038375449184045097173028),(1437,999919528095088794),(1438,10201563209),(1439,1245308),(1440,778263),(1442,1004406083547381919),(1444,1720444884228071483),(1445,1896084169847906345),(1446,12080291892),(1447,139654620708927),(1448,855786745484386458),(1450,11585118262331840045098),(1452,1080962875004919860),(1456,98966449619093),(1457,136355146301539),(1458,1873567268135698482),(1459,1736828),(1460,120960977551519),(1462,14094267337698205089876),(1466,11806479191216354689049),(1470,90069069184355891866329122),(1472,17046683733),(1476,208915598368813),(1477,8117553797862142673048),(1479,1396146674166259734),(1480,1441185969578876953),(1482,14647093112288856678418),(1485,13691838661),(1486,1603350194001715241),(1487,231454110531634),(1488,7859159753297432559769),(1490,120960977592474),(1491,209463542431794),(1494,140754199847065),(1495,1751954682080706564),(1497,1396185707231723558),(1498,15436775526),(1499,229256563843149),(1502,230905831194677),(1503,37782326334113491792052244),(1504,11806479191216153337904),(1506,9408897926320587399322),(1507,139654017310878),(1508,14647174186978827886626),(1510,9408924972110828609702),(1512,96725429042773705840017453),(1513,1657386792661884976),(1514,1711436583985127484),(1515,1441184869865873447),(1517,176480005750844),(1518,4612172441276031369264),(1520,16107044949),(1521,8781708649257691013290),(1525,1720444882751307807),(1526,11806195461140892614685),(1527,4612172461069388365874),(1528,25502392365),(1529,140754603040999),(1530,1062978720179380399),(1532,75262569062031781549850772),(1534,8560050449808729636913),(1535,119860593516741),(1537,995399983804268701),(1538,12483723315),(1541,8043739782374401204373),(1542,68726657818669),(1543,13020602547),(1546,7859159754946901352601),(1547,1697925783156621341),(1549,136904701288617),(1550,131957301944492),(1551,112162871140533),(1554,572025879401316411),(1556,120960574726297),(1558,15235383493),(1560,1144046262788341919),(1563,1144046255069847655),(1564,3080313),(1566,63140905975316892338747881808950509572),(1570,195721459228708),(1571,175926021652497),(1574,102264782921786),(1575,208915598770235),(1576,68726724927529),(1579,15168135349),(1580,1387141674337476628),(1582,10201538577),(1583,572025879535648827),(1584,25636626523),(1585,97318457401512),(1587,25569517662),(1588,572025879401316444),(1589,1144016572014460980),(1590,228706942304315),(1596,136904768299161),(1597,8855491096657825472564),(1601,119860459299015),(1603,2285845),(1605,986405430141468826),(1607,1873567268135673906),(1609,4686036004053235204121),(1611,121508719968421),(1616,121510733455532),(1617,107605761603952953134563373),(1619,12080840761),(1620,208915598811227),(1622,1040440927007817886),(1624,9445818463005819003055),(1625,1071983720075387046),(1632,4612172441275964235802),(1635,105014636109986),(1637,127008492601497),(1638,1022418282630906004),(1639,1148547113099706558),(1640,68727597834293),(1644,14647012060140618694660),(1648,68726389317673),(1649,175925887434769),(1651,14228095097),(1653,15503605923),(1655,111230030895670031501205528),(1658,9187325324955051434148),(1660,11585118260682169860122),(1661,15503679651),(1662,1071985918628880557),(1663,120410818715801),(1666,1603343596663513133),(1668,1950120765219479577),(1670,1062978719843868847),(1671,16108044397),(1672,1711499815500619836),(1676,139654688800952),(1682,116560715784250),(1684,986394983572717723),(1685,8117553791814291906722),(1686,960756323050346804231322861572),(1687,98967321804837),(1689,6936791021115222990996),(1691,15704719466),(1696,1657386792662171695),(1704,8707921659766834151599),(1705,14832672962),(1706,102263105224767),(1712,1144016572014461054),(1714,1400681610680279065),(1720,12483239994),(1721,13020651699),(1722,15168192699),(1723,8707921672961711890605),(1725,15503630499),(1729,106663500767381),(1732,10201563257),(1733,14094348402491497693278),(1735,1062978719843958959),(1736,1058470720022175893),(1742,13577366650333441122352),(1744,126458065264742),(1746,102266662002749),(1751,572025878461775931),(1753,11364230276286700634171),(1758,1711436585461702709),(1759,15385080012813586153514),(1767,8634112146777865838632)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2474881 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21322cbc4a90b2d 0x21b463d8957075a 0x12a42278a67106e 0x1f246ba45a38b2e) (w 0x186600b859f0c07 0x1cac4fe817317f9 0xee41d803b05c2 0x52c06d80cb09d1)) (q (w 0x343c01d8957007a 0x13d4284852d0c5e 0x2c24a84630c32 0x165c002844f077e) (w 0x12a44ee87770e9e 0x5c48687c90b46 0x26c234403b8b3e 0x35cc1b082410626))) (q (q (w 0x32e45884648137 0x14d4297816b0136 0x167c00b87c90076 0x12a42d088a68077) (w 0x11e4084409b94ee 0x36e22785a11082 0x42642b85e1089d 0x5ae00b89b114cd)) (q (w 0x5ac08482df03a1 0x1dfa06dc8b301b6 0x210a084c44f0b42 0x168400b81091362) (w 0xb7c3074109889e 0x299c1dd88430c5e 0x1404d80170212 0x113c2d0811b0f62)))) (q (q (q (w 0xf6a04dc7e701b6 0x230453b803b048e 0xb7c16e885910da 0x230c00288a91a6e) (w 0x36e04d844f0236 0xeb2084c34309dd 0x26c01d88550e0e 0x15e400282dd05be)) (q (w 0xa5a01dc0db089e 0x9640fc8373151a 0xe5c1fd416b8af2 0x39c2c586e30e2e) (w 0x15440ed812901d6 0x16f42da87770ede 0x10f46de868f1982 0x2154428884d0952))) (q (q (w 0x5ac3cb88050fa2 0xec2778da50212 0xb7416f85a5056a 0x36c2278579000a) (w 0x21cc1aa885e8077 0x36c227803b112a 0x46c2d682df05ba 0x1f7c01dc2dd05be)) (q (w 0x354c22e41098236 0x5c2cf87c908b6 0x994154411b8136 0x20d41a1827104b2) (w 0x20043c987cd1076 0x9c46b282a88253 0x11e4428416b8686 0x360c0d0812902d6))))) (q (q (q (q (w 0x169c15a80c50236 0xec22780db0b4a 0x35d427785310326 0x26c00b859f0f92) (w 0x68c60782e081b7 0x36c23388b10c42 0x26c2cf87c90a62 0x36e00b81090076)) (q (w 0x21e22d808708b9 0x343c14a86bf0505 0x9f41b388728237 0x193c1ac84ef0236) (w 0x2646c180b708ce 0x187c28480870146 0x167c3e4862901b6 0xec15a809b002e))) (q (q (w 0x5ba00bc109000a 0x258a00bc0170076 0xefc23386570286 0x5c0e8403b8a5e) (w 0x26e059845a802f 0x119423481450a65 0x426540887481b7 0x7a208dc0d90e21)) (q (w 0xf5c3eb832b078e 0x13dc20c86b70e66 0x218444b88bb02fe 0x2e0445287c710ea) (w 0x230a094c03d0fbe 0x1dd43ac89ef049e 0xcac23a85e30a72 0x2e0445287c710ea)))) (q (q (q (w 0x3584094803d0fbe 0x1f7c5c088a50f8e 0x1e2a094c8cf007a 0x128c25d87370b3e) (w 0x32a410a877482d7 0x33e06780f08343 0x229a078c4cb1155 0x3c4265806b0272)) (q (w 0x16fc1a7893e80d7 0x319c47640f1832e 0x4260848886832f 0x2820d1c0b308b9) (w 0x49409080f307ce 0x1dc431c88ce81e7 0x11740e583a88243 0x1c041d241cb88b6))) (q (q (w 0x7a618d8a5683a3 0x7e600284d70251 0x135c00280210251 0x4a210ac0050252) (w 0x91e00282150fde 0x1fcc5cd82db0d09 0x12ec123812901b6 0x68a123c00503f2)) (q (w 0x27fc2cf8cfd0aae 0x4240f583b5112e 0xd4251874d0eea 0xbb446785831942) (w 0x232409481f9048e 0x5aa084c005042a 0x225c569843d0922 0x18ac0d1850d076a)))))) (q (q (q (q (q (w 0xe5451784f71942 0x160c084869f1566 0x23244ab88bb119e 0x85401a81f9048e) (w 0x1ea2084c0050252 0x1a2431c416b92c2 0x85609d83a883f3 0x1aba123c4830dd1)) (q (w 0x4e4418424f8d86 0xa0e4b0896684cb 0x128c22d80a306cd 0x205403c896113ba) (w 0x239c348429582d6 0x1b44381828b0596 0x25844ee826d0642 0x227c4ed8690852f))) (q (q (w 0x1b44190829711ce 0x1bd214bc96104da 0xba406842a98a0a 0xad456240d1852e) (w 0x24ba165c62f08b6 0x190414282e901a2 0x2262068c6d10ed6 0x226c01384f7048e)) (q (w 0xe40b582a901a2 0x2d5407081d5052e 0x23941a389dd0aea 0x346355896104da) (w 0x5ae4b084a51501 0x22aa123c05d01dd 0x248c165429795f6 0x22ec01384f708ae)))) (q (q (q (w 0x1b444bc832104da 0xaa606880050212 0x1b44190826d0595 0x4a4154853d0212) (w 0x4a426b80d1000a 0x5ac084c0d1000a 0x2584190812082d7 0x115a090c10901a2)) (q (w 0xd045aa81d50aae 0xaa632c85c70ca6 0x128c1548583052d 0x1aac0b583210c72) (w 0x258403f80390212 0x2c845aa41098242 0x38412381048243 0x1ba4077813316aa))) (q (q (w 0x1aac1368451014e 0x12e4190863900fe 0x1b7c35784ad12c2 0x1a0c35386990d8e) (w 0x9b41e483c30cd6 0xfe400c82950d56 0xc8431c811100fe 0x1b44190828f12c2)) (q (w 0x258403f80390a92 0x2ebc69640a784da 0x29c16980a50fea 0x281c08482950dd2) (w 0x44403f83f90032 0xc8414789610c72 0x19aa053c6d104da 0xfe414a86990792))))) (q (q (q (q (w 0x2584190863900fe 0x41406a80ae820b 0x281c0538451011e 0x258431c81110032) (w 0x1b441368321051e 0x1740998120811f 0x27bc357809501de 0x19ac35386ab04da)) (q (w 0xa5400d86830d8e 0x82c190863907f2 0x176047896100fe 0x2d5407081570906) (w 0xc8431c808f0d56 0x25843cc40a792c2 0xc0ab82f481ab 0x1a9c37480a700ba))) (q (q (w 0x82c1fc866b0a22 0x9b44a4807f0c72 0xa5435589610642 0x6e06a808f0036) (w 0x1763a8865d07d5 0x1e9203fc7fb1095 0x30a4176845d0172 0x23e16f80bb1742)) (q (w 0x4a444b847900fd 0xcbc2c6868280ff 0x1a0a053c6390c6a 0x29e05384b1095e) (w 0x35640a80bb1001 0x14dc23285d908d1 0x303c077c505077a 0x18944b78ce2820b)))) (q (q (q (w 0x64c08289048213 0x1ec03b8249036e 0x18943b386750356 0x1d3458f882c820b) (w 0x14e441282490d72 0x4460d581051052 0x11e440a87c71001 0x204401e811108da)) (q (w 0xafc0d581051052 0x4460c98910820b 0x18943b38675036e 0x18944a281b88243) (w 0x4ce08289108253 0x5fc03d80770365 0x198c07b891c82d7 0x203418889250ada))) (q (q (w 0x64c0b586b7052a 0x202441685050266 0x1ada099c1050b8a 0x35cc0b5880d0036) (w 0x2444492838f0326 0x6ce082882d08a6 0x45c1a082c906e1 0x19d414a86f3101a)) (q (w 0xc5403d80790d6e 0x45c088816a822f 0x41428281b30266 0x4462e28809105a) (w 0x6ac488824509b9 0x44608881050a0a 0x20942c18b4b0e99 0x17f441688090222))))))) (q (q (q (q (q (q (w 0x1f408888250b06 0x2032088c82d00f6 0x1d2c4b089ab18ae 0xdc41285830bfa) (w 0x20b4282807b00fa 0x41409041118222 0x44441482d700ee 0x2c3c412410580f6)) (q (w 0x1d43b3874f020a 0x20a4416807b00fa 0xc5408441058222 0x11f406a41098542) (w 0xb5c084881108e6 0x5c0c885fa81ab 0x1fdc4088815104a 0x1ec03e82dd0176))) (q (q (w 0x16401f80570446 0x20a4020805b0086 0x17e2084c10501aa 0x5c03d807d0aee) (w 0xfc02b82230bde 0x10402d804300b2 0x209401b882c8223 0x311c15381b6822f)) (q (w 0x1dc03c82d501ae 0x1d3435c856700f6 0x209408887550cee 0x2004082882d006e) (w 0x35441480a30212 0xdc088882481af 0x338c379882d0e9e 0xa7c15082b5062a)))) (q (q (q (w 0x41406a882901ae 0xb245ed8ce281ab 0x88c06bc57d0656 0x10c02c803f00ae) (w 0x354404804100b6 0x17da06ac82d020a 0x209400b85770af6 0x1ec03e89bd0a72)) (q (w 0x88c27c80d502e6 0x16401f8057020a 0x426020805b0086 0x1adc4bc8c451059) (w 0xfc02b82230372 0x10402d804300b2 0x41406a81730212 0x5cc16b81288213))) (q (q (w 0x356084882901aa 0xd0c4008d090ea9 0x17dc06a827b101a 0x1f42f780170aee) (w 0x15c082822300f6 0x16c0218059007e 0x20a2084c1170082 0x1bc2084c10918ba)) (q (w 0x1e41a183770e12 0x9ec40682bf00f6 0x2a341bb411181aa 0x1ec03c83430f8a) (w 0xb743fb8825002e 0x203408481111052 0xafc06a810504f6 0x202406b882c80f3))))) (q (q (q (q (w 0x104082822300f2 0x16402b8043007e 0x6640db407980b6 0x20cc03d807701ab) (w 0x16c01f804300f2 0x1ae402b80590082 0x144c41840d78de2 0x311c18d880d069a)) (q (w 0x35e15f80d719c6 0x1d2a082c32b19c5 0x1f42c185fd075e 0x209432087e100f6) (w 0x1e4419826501ae 0x10402d803f0086 0x35c412805700b2 0x1d9c03a407d905a))) (q (q (w 0x35403e88290cea 0x20cc03d807705ae 0x16c01f804300f2 0x20a402b80590082) (w 0x142c62b403f80fa 0x10e2bc85fe8083 0x2af202bc4771021 0x160c3f089fd0b32)) (q (w 0x1fcc40888250c82 0x1ec317853f105a 0x15c414803f100a 0x28c0fc881480b3) (w 0x1b4c4b0828b13b6 0xcac08286f10dde 0x9ac16f8801056a 0x20a402c82db1012)))) (q (q (q (w 0x20b401f880500ae 0x15e4588cca807f 0x14142eb88b10075 0x256a01dc53d0756) (w 0x9cc66c405980da 0x24040f9821280b7 0x1fc410c8ca880eb 0x1432c87e50ff2)) (q (w 0x1fe203bc02d005e 0x1e603b87fd0272 0x9c4e780310fd9 0xd0426384cb0fca) (w 0x23a4322864309de 0x1494399890f0f0a 0x13dc28e802d005e 0x84465040318ff2))) (q (q (w 0xb9469480b70976 0x31843f2407b804e 0xed4310850b00f6 0x1f9203dc27b0a3a) (w 0x1f8c4ac84c715a6 0x243c3c2807b0fb2 0x1fb44c587fd0a3a 0x1e43f880310b66)) (q (w 0x1ff4016802f0faa 0x1b84032403180ee 0xb4017898b0e72 0xc601880770ffa) (w 0xbc4b882c30fe9 0xbe01887f5005a 0xc63fa84770fb9 0xd343f885130ff9)))))) (q (q (q (q (q (w 0xac413884ef143a 0xa401582c5055e 0x1f3437086bd005a 0x1f4401780311366) (w 0x13f43ea85230e72 0x1de018802f0faa 0xbe018802f0c59 0x1b8401782b509e1)) (q (w 0xbe03b85230e72 0x194c3288d0d1161 0xbe27b802e80ef 0x1ddc3a789fd0fb9) (w 0x197400287e5157a 0x1fe42c185ef04b2 0x1ee002865c80f3 0x20ac00b803b11f9))) (q (q (w 0x1fa429e85830bde 0x1f943ee87f9005e 0x17bc03c87d100f6 0xac26581cc80f3) (w 0x141430184ee80f7 0x1adc32380d10b8a 0xb4014894d18a2 0x1fa401b87d50a72)) (q (w 0x1f632c87fd005e 0x2ac00f84a31231 0x1ec3f2807d0fa2 0x196401b87fd0faa) (w 0x1fa401580790fe2 0x1f3200fc7f9005e 0x139203cc7dd08f2 0x9ac4c287d10572)))) (q (q (q (w 0xa401589b30faa 0xbc3f4801f005a 0x2df200fc03100f2 0x1ba454e82f703fe) (w 0x17c04980910d8e 0x8d409b8423162e 0x23a43f18357163a 0xfc00f86ab04e2)) (q (w 0x2c454480dc8053 0xb609e84688057 0xbe2b9842d0805 0x220a018cd8b1175) (w 0xb0c0f4407984e2 0x215c38e88b880f7 0xfc471407d90d6 0x2ae01f867a8123))) (q (q (w 0x19b2068c03f11f5 0xfc02340d5807e 0x35e01f8682808f 0x17a06ec03f0cd5) (w 0x19ba02fc01f007e 0x1a1a082c01f007e 0x1a2a084c03f003e 0x2372088c01f007e)) (q (w 0x198208bc01f007e 0x7c15d4121803e 0x7c01f88e08253 0xfc00f89d48267) (w 0x5ae00f8664827b 0x1a0c8c01f0cd1 0xfc58b4007803e 0x7c57741b3803e))))) (q (q (q (q (w 0x6e600f8740836f 0x73600f803f06bd 0x7e601f801f06a5 0x82e01f801f04ed) (w 0x84e01f801f1879 0x86600f803f0b15 0x2c6a111c03f0b21 0xfc0c14247803e)) (q (w 0x7c01f80ac8307 0x43e01f810e815b 0x92601f801f0735 0x99600f803f0835) (w 0x9de00f803f0669 0x81e01f801f040d 0xa3e01f801f0f79 0xa5601f801f0ccd))) (q (q (w 0xa5e01f801f079d 0x7ee00f803f03f5 0x92e00f803f0495 0x16a01fc03f014d) (w 0x424055401f803e 0x29e09080aa80b7 0x15b2153c3290dcd 0x12ac06a42bb900e)) (q (w 0xb16247848b0372 0x1d5a165cdbf0e95 0x177447b42d380f2 0x3cc02a42d78bbe) (w 0xc345a883df1572 0x27bc46540f381f6 0xbd649588be85cb 0x51c30480fb02f5)))) (q (q (q (w 0x1be6b9806f0a52 0x51430480f316d1 0x1be0378d73028e 0x2cec6b98a9b16a1) (w 0x18d2037c0fb00de 0x8845a240f38072 0x2da465081eb1aee 0x1bc0b283e70a16)) (q (w 0x245c07c87da80df 0x1be03780fb00da 0x1f0c3d785b30f65 0x51e00b82f481f3) (w 0x243c2fa822913f5 0x36720b2c5a90e9e 0xb3c3ce822f0596 0x13fc2d481650f0a))) (q (q (w 0x4e009818a82cb 0x10ca0bdc1490431 0x886038862100c2 0x79a034c05300d1) (w 0xa5a0f3c0710ba6 0x119a114c14d0292 0x99c03f422f885e 0x6644838bb30682)) (q (w 0x102c5cd80da84cf 0xb3e38787108597 0x3a40ec81d7052d 0xe4c6b940e981ce) (w 0x130c09282a2852f 0x2ec61481c70816 0x11e441f87c711a2 0x226416d888b0c5e)))))))) (q (q (q (q (q (q (q (w 0x142c0d142f592be 0x3074200856b0a1a 0x20fc22b87b900d2 0x27fc23c88a90b3e) (w 0x222c45585831532 0x1a7c3a78ab3072a 0x226431f87750eee 0x160c17a886912be)) (q (w 0x255c27542f79156 0xbde45782f7114e 0x31e441f834d15d1 0xcac4ee877b0cee) (w 0x14fc32c88af00fe 0xbd617a886905ee 0xbd617a8bad09d5 0x1c4422287ad1b21))) (q (q (w 0x5c17bc45708b6 0xbd44ab84a30b3e 0x1e3c41f8c790a7e 0x27fc04e874c866b) (w 0x128c4578583066a 0x229c27b888b05ea 0x31e429f88ab12ae 0x226204ec78f107e)) (q (w 0x27604e82f592be 0x22640bec52702f9 0xcd6445809d12be 0x1784434817d1115) (w 0x1eac1a6820682fb 0x31421a7c09d10aa 0xd3c43443538bb6 0xcd603f88af066a)))) (q (q (q (w 0xd3e25a84b700b5 0x45400780110161 0x58c1b480590182 0x3e13d829d0536) (w 0x1662c1825917b9 0x2bc2060c037115d 0x26cc41f41638db2 0xd9e289833486bf)) (q (w 0x27442a816306bd 0x229c45783350cb2 0x3061b384ef0182 0x128c56786e30551) (w 0x5fc3c489390d9e 0x23bc13341638592 0x1cd429c86cf114e 0x25f4214821b04d6))) (q (q (w 0x26e40b184ef14c6 0x22bc19a86590b8e 0x30443482c902fe 0x21a41a9809d10aa) (w 0x27442a88af0182 0x3040be88aa8183 0x1d204ec09d10aa 0x27417a40758a1a)) (q (w 0x7ec100409d915e 0xcf435685850bea 0xe5422540c18b42 0xa4433c80a30a32) (w 0x35c36641638656 0x7ee1dc8aa682fb 0x2142100c479108d 0x1872133ca1913fe))))) (q (q (q (q (w 0x313c5428775090a 0x2641b180108523 0x1c9c14e830b022a 0x1d2c133401184f6) (w 0x107c42641158506 0x11b44514115822a 0x22146598d748507 0x1b4c528876b0326)) (q (w 0x1414164874d0d72 0xaa646383551182 0x1420087b50985 0x27c42ba810108ae) (w 0x14142eb84450552 0x21cc69783551182 0x255c42f803d0f8e 0x231c44a873116ce))) (q (q (w 0x177445888da8553 0x100460e856b1b1e 0x143dc845700a6 0x111416783188593) (w 0x143405942c98592 0xb2616480870a16 0x299423242f58552 0x13cc1128228866b)) (q (w 0x128c19a84c71162 0x24c41ca81fd08ae 0x1c8c1f0892713d2 0x1d4c34f8a2f0e7a) (w 0x343c2f9874d0e96 0x231c002809d0f7e 0x1cc446084ff002e 0xaa445c82f5112a)))) (q (q (q (w 0x11120fec8950506 0x2da114c7b9185a 0x11742b587d30a16 0x8a420584010d0a) (w 0x343c2ba800505ee 0x1f4c62b81f48453 0x1a14409839100d2 0x22c4167846508ae)) (q (w 0x8a42ee85df0016 0x8a600285751a1e 0x7f644a81fd1679 0x107443989b31679) (w 0x102429f885f031a 0x194c36a88b1047a 0x196444a891b1302 0x6360fe897f1172))) (q (q (w 0x6f2141ca7903f9 0xd8c27782830a7e 0x175400588b10caa 0x25fc0c6859f0ba6) (w 0xaa0c6c1fd0cb2 0x90426e402b8082 0x105c0b582508083 0x1ccc3a5898d144a)) (q (w 0x7f6261845a837b 0x94613588d3120d 0x22146ba836d0639 0x1b44599876b09ea) (w 0x9ac12888b916ca 0xad416e88731a5e 0x634467862f0c62 0x22c244425190be)))))) (q (q (q (q (q (w 0x1eb429580ee8507 0x1b4414680a308ba 0x64c077428d8a72 0x35d414686b714a2) (w 0x233c0fb89730a0a 0x14e44638d2f031a 0x9ac42f82b904a2 0x2252077c52710e6)) (q (w 0x233c4398065083a 0x217c45c8199031a 0x1fea032c0ef0a4e 0x2d9c59f8065031a) (w 0x3e16e800e80cb 0x11c4432883b030a 0xc5423689750656 0x1e044b084810c72))) (q (q (w 0x1d4422684b300fe 0xcac6d7886509de 0x132c2368ca91122 0x1fc3c089610c72) (w 0x23b2077c44d0966 0x9c07e8da50ea2 0x2720c6c44d0c72 0x1e044b0818d01de)) (q (w 0x318403f40ef8966 0x2192077c0ef03ef 0xafc15b885100ba 0x9c03f827116ca) (w 0x11b407e873b09de 0x3bc4af818d12c2 0x3ca02ec44d0966 0x2f82077c01714ba)))) (q (q (q (w 0x41c076418d9952 0x27745ac408b8116 0xe41334251957a 0xe400b8114851b) (w 0x342778bf31366 0x25fc4c2805d09c2 0x1664146411580ba 0x14f4146c01701e6)) (q (w 0x15d413d82ba8553 0x18d44768251062a 0x15a128c4b317aa 0x11b405e4057892a) (w 0x19dc02b84ef0636 0xaa428282510ef6 0x274259853d0c4e 0x34327864d000a))) (q (q (w 0x15e02e81150cb2 0x14c4663806119d5 0x52a030c50505c6 0x2f64d880391056) (w 0x193425980610519 0x45432c800d0c9e 0x15c63c805700ba 0x1405e809c80af)) (q (w 0x31e42f7801700ba 0x22c4122802e80c3 0x175c2828ccf0f92 0x17402b800500c2) (w 0x52c62b84ee80c3 0xf2c4288a09002a 0x1dbc354848708da 0x14146678251098e))))) (q (q (q (q (w 0x14f431382a90bae 0x1104259811500c2 0x15c02e8005013a 0x25fc00640158bde) (w 0x562a0805d002a 0x168426683d51275 0x105c0de870d022e 0xe741d1800702d6)) (q (w 0x28bc3a78a7f04ea 0x25845f789d702b2 0x160c0d087750eee 0x11042598ca908da) (w 0x12cc30e8bbc800f 0x174002809d0882 0x18f41e58b0a80af 0x90c6d285750ae6))) (q (q (w 0x22c436a80770ca6 0x29044dc85c7098e 0x1964002809d09ea 0x184135805680c3) (w 0x1404e84410966 0x15e5a6801500ba 0x186220826b0c39 0x13dc03087750319)) (q (w 0x45c0648b8e80c3 0x1de34d84c9099a 0x2745a6805700c1 0x54527805d000a) (w 0x18611f883480af 0x15c32c89b30a81 0x13dc003405780ba 0x11b444687a3000f)))) (q (q (q (w 0x5402e8005013a 0x323a00ac0570d8a 0x184a02bc26b069a 0xab202ec56d18c6) (w 0xd3413b40bd8112 0x117440d80c2822b 0x119c36b880f08b6 0x5a20a5c00b09c6)) (q (w 0x566013883d0dee 0x27720b4c9b500fd 0x5a43c08961036a 0x54195807f02b2) (w 0x5dc1c48d5282d3 0x5a426384650d0a 0xcac142801502b2 0x204435415980fe))) (q (q (w 0x18b45d682dd10ae 0x3540448b9482d3 0x23bc5e8879115d2 0xa2c3b486770ebe) (w 0xb0c13587610da2 0x6741a482aa8113 0x67649e81b8831b 0x6d64c08a630bd1)) (q (w 0x30209ec61d0279 0x30619e855307a2 0x1120dec1cf0c41 0x11dc4454245981e) (w 0x67a04ec09d115a 0x9cc155419f82aa 0x2f24088415582aa 0x13dc401828e84a3))))))) (q (q (q (q (q (q (w 0xa3614c845a84ef 0x313a14cc58d01a1 0x5fc0b142a98072 0x10d461884e282c7) (w 0xae605d8d32855b 0x9c401480030365 0x23405e400392d6 0x23604981b28053)) (q (w 0x3502049c50d0dd5 0xf3405340bd8b4e 0x1fc46640a787a2 0xb3e27788828577) (w 0xde4129832700b5 0xdd2129c219056e 0xc42171c14906a2 0xbd6285855f01ea))) (q (q (w 0x1fc25484cb01dd 0xbde092833e81df 0x124583849105cd 0x33f46ba816d0a0a) (w 0x14140bb40499942 0x127c1f38d750136 0x141b58bc70092 0x117a024c3b500de)) (q (w 0xda460f840107fe 0xc645e342e78ad2 0x15bc2308c1e8633 0xbec5fc431d86d2) (w 0xb9c18c831d03d6 0x315c3ae80a10286 0xb9e13d87cf076a 0x19404e84a902c1)))) (q (q (q (w 0xc441b1831500fe 0xd042cf85650632 0x5866ba8d730092 0x1a40a182f70e3d) (w 0x35cc059809b0142 0x28454d814a8143 0x20646b982e70092 0x2840b086d48143)) (q (w 0x21c6c184668167 0x35d405080b30c9e 0x11944aa84e2810f 0xc642b9838f07c6) (w 0x1f3c28583031536 0x1261da8049010e 0x21e40c842d1235 0xfa45ff840108bd))) (q (q (w 0x198c2b780870143 0xe3403580fe810f 0x118402a821f0542 0x1fc050856f0aea) (w 0x188428282fd12aa 0x4fc18c808700ca 0xed4694809901ea 0x12418383050f9e)) (q (w 0xf64230856e80d7 0x3d4694806b0986 0x26409f831908b6 0xc1c1da83050f9e) (w 0x300c0fe40498092 0x15ba035c04908b6 0x1ac043c40f0802 0x21c261406b88b6))))) (q (q (q (q (w 0x15ca043c0491806 0x21c30f8d730ee6 0x1f3c04c8312810f 0x2bf403580870167) (w 0x34a4189406b8092 0x2f8c6b940878f9e 0x2bf403580870c3e 0xc243e7406b8092)) (q (w 0x2c2168ba51a56 0x7ac03782791942 0x26422d40ff83e2 0x25ec0248afd0f9e) (w 0x7ac07a809900aa 0x1ac0248afd0f9e 0x1f3c3ae8358827f 0x102c22e8049027e))) (q (q (w 0x1ac0f5812500aa 0x496024813f061a 0x1414092809b02ed 0x12457e87cf0c42) (w 0x103c200856a8137 0x152092c4570f72 0x15ac46b83dd0f6a 0x110c397807c827f)) (q (w 0x1942228185157a 0x36c0a2807f072a 0xe2423484650c0a 0x15d420680550f6a) (w 0x187c13d8d73027e 0x7c407f809d0136 0x12457e806b03d6 0x13c60185e480d7)))) (q (q (q (w 0x3644a88d188137 0xe245b0846908ca 0x1a206cc45708b6 0x3fe1c484650926) (w 0x2d8416487190719 0xa5c22e83bd0146 0x19406c84a301fe 0xc3c04d80550cc6)) (q (w 0xbcc3108c571aea 0x1564206855d0ab6 0xb204dc06b0092 0x35cc6bb88f9071e) (w 0x7ac185830f0c3e 0xbfc04384c2805b 0xb40f58053076a 0x130a016c0490136))) (q (q (w 0xb45a88d7311f2 0x12404d81eb00a6 0x35cc1c58d76805b 0x115c22d80b30c3e) (w 0xed402481eb005a 0xf74339402d8136 0x21e04c87cf0a16 0x1e0c517898d00f9)) (q (w 0x1fc1568643030a 0x33423384c712a2 0x8141d883bd0016 0xa5c0fd8d8f1916) (w 0x142c1d383dd04f6 0x21c035859f0f9e 0x26c0168055080a 0x28fc6ba40b3876a)))))) (q (q (q (q (q (w 0x21c05980d99ae6 0x1240168055080a 0xb604d83b500d6 0x1814066843509c5) (w 0x363c234846519fe 0x142c1c5838901b6 0x362028c7b500a2 0x26c016805101ea)) (q (w 0xb60358049076a 0x116c22e83a70985 0x14630f82f48093 0x254432a406b8c42) (w 0x227a043c6d505ae 0x26e03280151952 0xb407e800f024d 0x18e418a809b14e6))) (q (q (w 0x1e044b089dd10ce 0x27403f86f7136a 0x5401680fd094a 0xec1f6400f80ca) (w 0x4ac1a585bc8077 0x2bc64380c88137 0x161c153802915d2 0x2f4a059c867056e)) (q (w 0x10e423f84f306de 0x1a5408487150496 0x24429040cd8d26 0x10e42f88617088e) (w 0x41c27983790912 0x33405740d9829a 0x10ec21c8252819b 0x3640668abf029e)))) (q (q (q (w 0x112414140cd856e 0x11245cf40cd819a 0xe1c09440d984d6 0x36e30e848d02b6) (w 0x36406d8a250339 0x45c2cf86a30116 0x131c26486570222 0x26c0598341019a)) (q (w 0x19dc01d889b031a 0x28bc3a786a90e46 0x1de43bd89950dba 0x1c643ba87770ede) (w 0x9ac4ee832b056e 0x1294174862310ce 0x227c3d380fd013a 0x19400a800f0a26))) (q (q (w 0x11e4064403b805a 0x1c144c582af076e 0x112408880910d3a 0x160c30e8417088e) (w 0x1e9c0c6809b09ee 0x1b740078513113e 0x1ddc3a78775145e 0x19400a84a50c72)) (q (w 0x22e01680fd013a 0x45a048c78d0075 0x5240a6809b8492 0x1dec33b85bd0406) (w 0xdf400f40c98c72 0xd2c15281111316 0x22c13982750192 0x2acc0d083b30f4e))))) (q (q (q (q (w 0x28bc2c184170d3e 0x1d3c289889f0eea 0x27425286390eee 0x3c048889b01fa) (w 0x22e0328015005a 0x243403a811d0055 0xcdc44489ff0b3e 0x22c15a82270536)) (q (w 0x226c2c181a102e6 0x18e43bb874f0122 0x227c07e809d094a 0x19400a800f0a26) (w 0xae01d827b005a 0xa6c67a82dd024d 0x3f404e81a102e6 0x540078513113e))) (q (q (w 0xec13d802d00ca 0x226a007c02b062a 0xb401d800f0f1a 0xa02007c065002a) (w 0x14140f88bf5123a 0x1d444ee88668057 0x2b343c0889f12c2 0x1fc25286f718c2)) (q (w 0x3c44e80fd013a 0x10c40df8534805b 0x2410d85ed0c2a 0x158c32c802312fa) (w 0x2222004c5390b9a 0x227c2bc80239056 0x2740168009002e 0x194007889d01fa)))) (q (q (q (w 0xee00a8064805b 0x12a438c402d805a 0x27426d80970146 0xb40328957000a) (w 0x18a4010865c80eb 0x306c03a802d0a7a 0x18840e7809680eb 0x1d4016852704f6)) (q (w 0x24601c860a8117 0x21ba064c0ef00c9 0x3361338b290646 0x1dd43bb869f0e9e) (w 0x22c03a8065157a 0x115a06cc00f002e 0x1c2c4b0800d133e 0x18b4314874b05c2))) (q (q (w 0x1d4016865d019a 0x3c0458065002e 0x33606c809d000a 0xb843a582670019) (w 0x1974066862d12f2 0x1d406c809d000a 0x33600780170116 0x7da06cc4a900c9)) (q (w 0x18d43b7894f12fe 0x366066806501b2 0x187c2838d290bd5 0x30b206dc0710442) (w 0x5b40d186210826 0x36c0058d731a52 0x3c29c800919f6 0x22c170802d00de))))))))) (q (q (q (q (q (q (q (q (w 0x33429c875900ea 0x27429c862f00ea 0x192004c0cd01b2 0x2600780090072) (w 0x3c1e08ac90a3d 0x28e2016c00900fe 0x144c032807f0072 0x20ac032406f801e)) (q (w 0x5c07e809d1112 0x1bc007889f1586 0x1be01d80fd013a 0x1554325864f0499) (w 0x119430281c10392 0xb7c1c480e31652 0x25c1d48c79175a 0x117422d84c3023e))) (q (q (w 0x1d3c39f80a3080a 0xcac3bb802d0f2a 0xe45208abd056e 0x19413582850012) (w 0xd404e801700de 0x144c0ac4075801e 0x1940048075030a 0x128c1e58b8a80eb)) (q (w 0xb44df8407013a 0x21b4564807f031e 0x6145398513194e 0x3c03280391482) (w 0xb603a800900de 0x42045c00f0191 0x4616d800f030e 0xd0418981131815)))) (q (q (q (w 0x53c008831506ea 0x155457581d50582 0x9ec26280971652 0x22c00b80391482) (w 0x3c01a809d00ca 0x1d3c0378009005a 0x1dec33b87770e7e 0x95c51280c08023)) (q (w 0x21bc1d98ab31532 0x443cd886d10d6 0x28bc3a7873f0d52 0x1dd43bb876f0d3e) (w 0xe42268009157a 0xd404e801700ea 0x1bc032802d001e 0x219413d808e8023))) (q (q (w 0xe4008800d1056 0x274032801700ea 0x1bc016800f006a 0x214c56186fe8023) (w 0x2401d889f1136 0xb600780170022 0x99c594838109cd 0x1ccc00b80391482)) (q (w 0x4401c81710e96 0x3c0048a41005a 0x134c322402d80ca 0x144c03f8a41069a) (w 0x1bc00780390012 0x26d201dc02d00ca 0x1b6c3c082b11682 0x6641a68171057e))))) (q (q (q (q (w 0x1bc03280391482 0x1fc004803b1b9e 0x44007802d0a26 0x42c097809a80eb) (w 0x145c28a81ad06ee 0x115c614843e8117 0x1ddc31a84a308b6 0x314158808b0e5a)) (q (w 0x9d4263846708ca 0x2d940ca8255136a 0x5c436d86ef0f02 0x19403780391482) (w 0x16ec1a6807d01f2 0x1d415f88b30b72 0x1fc004803b1b9e 0x44007802d0a26))) (q (q (w 0x2a5404886da8013 0x242778005013a 0x1ed4331400f80ca 0x90c11e855708b2) (w 0x171c51586531162 0x1d72008c9b90cb2 0xb2404b82e10526 0x3c00885430c5e)) (q (w 0x1b4c123400f8356 0x5341cc8095109a 0x2a14293813d0eea 0x1aec2de82911406) (w 0xc6c11f80610952 0x21643cb88510686 0x290401c853f056a 0x196453c80650c5a)))) (q (q (q (w 0x1404e8271089a 0x1a42016c00909de 0x1d3c33b89ff15e2 0x13bc24c87770ef6) (w 0x19400b8d0f0012 0x1404e80650952 0x46c0bb403b805a 0x1a12037c45b08ae)) (q (w 0x2eb416d806f0596 0x3a417840758c5a 0x1cfc371833d0d5a 0xc6c24c87770ede) (w 0x19425485790686 0xec44787a31122 0x274138802d002e 0x3c00484ef000a))) (q (q (w 0x1d7428581f4801f 0x130c34284010fa6 0x25c60e812308aa 0x44164817700d2) (w 0x3c008c0050012 0x2435d84ee801f 0x25840bb84a300ca 0x13bc138835716ca)) (q (w 0x149c098402d8012 0x13bc03f802d0077 0xec3e0402d8012 0xb600484ef005a) (w 0xaec007865902d1 0xb8403789090946 0x1e0436d8623056a 0x2427780650036)))))) (q (q (q (q (q (w 0xec43d862c8077 0x31aa01dc00909de 0x2401d886b001e 0x173c007802c8077) (w 0xb601e803b0f8e 0x1aec3ba86dd1529 0x9c44d803b959e 0x24277802d10a6)) (q (w 0xea016c065002a 0x242778853004e 0x26c4420403b802a 0x13bc591858910d6) (w 0x172a034c2590012 0x1bc43698db31362 0x13bc1a1854300d2 0xb445a88570012))) (q (q (w 0x2e9c4d54069911a 0x24389406f89ee 0xde01b806480fb 0x22e002823f0139) (w 0x62403080630d75 0x12a43e0800909de 0x1404e806180ca 0x254c4d8803711fa)) (q (w 0x14f401b806080c7 0x186002809d00c6 0x1f1c006858300cd 0x1404e84a900c2) (w 0xdc03280150012 0x186031853d007a 0x27425484cb032d 0x2422033c07f0012)))) (q (q (q (w 0x1dd43b786dd129e 0x25e00484ef012b 0xb3204dc00906c9 0x23b4251809b04fe) (w 0x26cc3e08067012e 0x194030807f0cba 0x18c29e80370012 0xb14253848a806f)) (q (w 0x18e016854280c3 0x1fca033c0371362 0x5ea033c06705ba 0x2c841054097829a) (w 0x8641a086c101ce 0x131c2668657022e 0x27f41cc809709e6 0x275c276859f0b56))) (q (q (w 0x25a45358a8f0b06 0x14fc00683391626 0x1b8c39189b10076 0x1dbc3bc869f0e9e) (w 0xc6c35d87750eee 0x5444d87a71112 0x27401b8065094a 0x152400484ef000a)) (q (w 0x296c0e5403b80ce 0x2ec01e81c70546 0xb7401d87c70c5e 0xdc008403b8012) (w 0xdc16d802c8023 0x19c3f9802c80cf 0x4601b80110cba 0x18b431482db00c5))))) (q (q (q (q (w 0x5ba008c011006e 0x74a008c0110076 0x2400a8011001e 0xdc2e78065006e) (w 0x18e01b80688077 0xe0c0cc8af11069 0xad439d827113da 0x1fc32e80630c5a)) (q (w 0x2427780170076 0xdc01680650022 0x18e002809c8077 0x2aca033ca730075) (w 0x11e444688910182 0x15540eb81db03b2 0x1aa400e8cef1652 0x1dbc34f874f0e7e))) (q (q (w 0x12a424c87750eee 0x5bc22680650452 0x290401a809d0fe6 0xec16d8067002e) (w 0x4401b800909de 0x303c05c8048806b 0xf40e3808f0546 0x1f1c31780bb05da)) (q (w 0x8a01dc03505ba 0x5c0328d0f002a 0xec01b8027013a 0x360088035001a) (w 0xd400681850059 0x14fc016400d806e 0x3403e401194f2 0xe0c0ac8af6802f)))) (q (q (q (w 0xb40c28c05194e 0x194006801100fe 0x6c02b40118012 0x13bc006802110ce) (w 0x1fc03280150012 0x24277800d0262 0x4c2008c01112fe 0xf6c4294021801a)) (q (w 0x54254889f10ce 0x13bc1a18011001a 0xdec12340238012 0x117407083a901d6) (w 0x28c36986e3080a 0x1c643ba876f0032 0x1404e84a91292 0x2d945ba82a70576))) (q (q (w 0x188c032801b0dde 0xd0c226800d180a 0xadc00484ef062e 0x346d280588033) (w 0x19400484ef0686 0x4443784c1109a 0x22c41b402d801a 0x255c03288fd194e)) (q (w 0x64435802d0a7a 0x44006800909de 0x147400780208033 0x8600484ef0032) (w 0x3c010865d00e9 0x3e00880190a3a 0x46007895702dd 0x1404e802300c9))))))) (q (q (q (q (q (q (w 0x4400b8011001e 0x2ca008c00f176a 0x1c6436e8677068a 0x219c3ba877b056e) (w 0x546d285710686 0x9c0068065094a 0x13bc00780110a3a 0x360ae80098012)) (q (w 0xae40418c1f192d 0x1d1a007c8d10816 0x12945964011820a 0x56002809d1146) (w 0x2af200bc009058d 0x2c0c31c40198072 0x86004800512c2 0x8e00482c302a1))) (q (q (w 0x2b1a013c00f1851 0x15ca016c8b10c9e 0x12341e5892900a2 0x11201ac31101ca) (w 0x307c01a81f30abe 0x2fbc134826b10e2 0x2c0c2c986630b8e 0x15d455e876f0d52)) (q (w 0x244658005013a 0x53c0dc833a806b 0x1cd412381790302 0xde43882170102) (w 0x186c3dd8315183e 0x2422384490882 0x1eec30080368077 0x111c22484410c36)))) (q (q (q (w 0x1f4c03540378012 0x27401d803704f6 0x2a01dc103000a 0x181c015c02b1396) (w 0x22dc27a890d036a 0x19dc01d803509ee 0x2af43ba86d30ef6 0x14581809d0aea)) (q (w 0x171c33185931196 0x122a01ac0090bde 0xfbc4f1807701da 0x35412d84a708f6) (w 0x6e40b586a50d96 0x1ba4280818d0892 0x9ac48181790302 0x19dc3af88ef0dca))) (q (q (w 0x2acc27b85170ed2 0xb0c312876112f2 0xae282802a8077 0x15cc1c5812511fd) (w 0x2c32b81f1005e 0x171c486800512aa 0xee44948a88805f 0x119423387cb1026)) (q (w 0xc4a01ec00909be 0x7c430f850b01ea 0x2554005802f15fa 0x6d4303802b007a) (w 0x171c0028035121a 0x23d4423402f8cc6 0xd600488cb1106 0xd46c4896d1579))))) (q (q (q (q (w 0x2bc444140358046 0x97c305847b0dde 0x1404e8035035e 0x243e540358012) (w 0x1164bb8c38807b 0x2744788abd0eea 0x7542ab4049800a 0xbbc450805191a2)) (q (w 0xb4c1a18441006e 0x1b4c371867700f2 0x13dc3ba876f0ef6 0x22dc5818abd0636) (w 0xf402488cb1106 0x171c002809d0bde 0xbc33181030aea 0x205c49240498012))) (q (q (w 0x2fcc303891d1222 0x142ca802f0092 0x1f2c46888fe805f 0x2522024c009161a) (w 0x1d844b0867d1b4a 0x1404e88f10092 0x1dac33e88708093 0x217435d87750da6)) (q (w 0x12446588831606 0xdfc5e6854f071e 0xbc0808505000a 0x69c22940498012) (w 0x9040b380531906 0x15b40028049102e 0xbc08085c70a0a 0xac0d3837e8093)))) (q (q (q (w 0x24c5fa890d195a 0xbc2e380050092 0x184410781e68057 0x10ac21385450ade) (w 0x24015802f0b8e 0x124521800a8093 0x171c45886570196 0x115c544846e8093)) (q (w 0xff4658864f08ce 0x142c5ff83e90802 0x141b08d0d1aa2 0xbc2e3806d03de) (w 0x15e004804900e2 0x1c9202cc07b1ae1 0x24441885d02ea 0x2435084a900b2))) (q (q (w 0x166002809d0056 0x1de431286391195 0x122c38d868d12ee 0x28466684a5056a) (w 0x104c07280990316 0xf2c1f48bc500a6 0x15bc18a861f0a16 0x1640f889a50ada)) (q (w 0x7bc02b8657098e 0x274024807100da 0x2401785c7000a 0xf2c479848a8093) (w 0xc542b780e50c72 0x22c401681f1178a 0x3052016c005013a 0x2284041800f051a)))))) (q (q (q (q (q (w 0x211c16c889308da 0x2413d85bd029e 0x2415c87ca80af 0x2c0c02b83150602) (w 0x166004827b000a 0x122032c0090601 0xb432b834100b2 0x1458181b504f6)) (q (w 0x242e3802f1196 0x11b401388a080b3 0x164011889300cf 0x166004827b0092) (w 0x9ec02b80670045 0xae410040578012 0xd0402b831504f6 0x171c02c84c70cae))) (q (q (w 0x232c00280491606 0x224c00481ed0012 0x14442340578012 0x1e41a18af105de) (w 0x19dc449846d1142 0xc6c3b7877b0dc6 0x171c02b88830d76 0x2400288cb1606)) (q (w 0x6e40a6833a80a3 0x18740bc8181006e 0x1eec10b826b0d6a 0x1b4c43888b709ee) (w 0x2430086390eea 0x14430080210dde 0x2742f788cb1606 0x1240d5802b000a)))) (q (q (q (w 0x12a450d40218012 0x102c10a40379172 0x1460178c2911a2 0x258425486bb189a) (w 0x1404e8c390ec2 0x12a435d8d250042 0x27461c876112c2 0x235202bc021000a)) (q (w 0x14401a827d041a 0x11040dc88a30d96 0xaac374818d0336 0x221412f82710586) (w 0x19dc3af88ef0356 0xdc4d184f70ed2 0x30e43b0897912c2 0x842f78005013a))) (q (q (w 0xd602b802b0092 0x1404e84a905a1 0xbbc0c689d0806f 0x1aac37488ef0372) (w 0x244c3b0875f02f2 0x21cc18b84f70c4a 0x1efc44288b904be 0xd46028217006e)) (q (w 0xac002809d0a92 0x91a01ac0090042 0x1b2c115814d029e 0x9ac48981790372) (w 0x3b201bc4490882 0x1dc12d806113c6 0x6e40b586a50d96 0xfcc1fb851902f2))))) (q (q (q (q (w 0xca401d822308f6 0x328c224818d006e 0x1ba428088ef0cee 0x1da44bc86d10dca) (w 0x9ac31287610ebe 0x1efc45c887309ee 0x170a02bc009042e 0x66c51289710842)) (q (w 0x243c374818d0372 0x18943af88ef0ece 0x60c27d886480b3 0x1d1402c8273003e) (w 0x269c2c6803f01aa 0xcac197832d0f36 0x1404e86410a92 0x2af44a4896112f2))) (q (q (w 0x7e002809d12c2 0x258400f89b710d5 0x2410b8005013a 0x17bc10b8057138a) (w 0xac002809d0a92 0xba401080490356 0x184200fc009006a 0x27ac14e81c50386)) (q (w 0x942088c1f04f6 0x1674233842b1b06 0x1425f84df0126 0xbc01a801f0092) (w 0x109c23240258b8e 0x1c6a012c4df004a 0x3940168015008a 0x2c32b8bc5098e)))) (q (q (q (w 0x129413d890d12aa 0x4ec0fd4005800a 0x8400280250a16 0x171c0178035036a) (w 0x1443e54005803e 0x16004801f000a 0x5656b882f0211 0x22da00fc0090a8d)) (q (w 0x2442340218012 0xae0048870804b 0x224a016c0091141 0x2432f402f8012) (w 0xfe00488ca806b 0x2312022c0090cb5 0x2445f40498012 0x15e00487ba80a3))) (q (q (w 0x127202cc00910b9 0x2430040678012 0x1ae0048b4e80d3 0x6c2036c0090e49) (w 0x2412e40718012 0x1de00483c480eb 0x2d8a03dc0091269 0x2403c407d8012)) (q (w 0x1fe00482e480f3 0x250a040c009042d 0x128404e40098012 0x22e23b80568107) (w 0x142047caf900b1 0x141c659409383c6 0x14e0298210812f 0x1df204cc1a5007d)))))))) (q (q (q (q (q (w 0x7414a409b8952 0x6000810e8143 0x10c0ff834f0e6d 0x1344042808b0d5a) (w 0x5943a4894f0c86 0x1cf44a38063001a 0x168421e85f30e96 0xf7c04e40438af2)) (q (w 0x28e1f3809c8117 0x272059c4d50139 0x136404e40b987ca 0x32607d809c818b) (w 0x272065c0f70139 0x12ec04e40cd897a 0x36e694809c81b3 0x272070c49b0139))) (q (q (w 0x127c04e40e3892e 0x3a624084c2813b 0x62000c26f0001 0x16200cc063000a) (w 0x16da075c2c3057e 0xaa076c4ff17ae 0x258400c40ef8e42 0x7a200cc6250ec2)) (q (w 0xadc01540f5895a 0x5340a4805a81ef 0xac0408c5881f3 0x314059800a81f7) (w 0x2b5c0e686448167 0x2ac07b8bec818b 0x25ac06285bb01f2 0x31601580570c8a)))) (q (q (q (w 0x3de56b896b022d 0x119a07ec3cb01c5 0x11aa019c31f0066 0x12dc2a640ff8852) (w 0x6c636410195ba 0x3fe1df80fe8207 0x13b2082c509143d 0x15aa085ca3b11b2)) (q (w 0x36a087c0a30a16 0x44e065810f15ea 0x2740718141013d 0x2e605c80e2813f) (w 0x2ba08dc4cd022d 0x239446740af8052 0xe543f5411d8c76 0x48e614803c823f))) (q (q (w 0x49622f854f0139 0x44e08980c90b91 0x302045c08b013a 0x53415940c182f2) (w 0x64434c8560824f 0x1124073815708f6 0x237c1458a2305de 0x1b4435585010dd2)) (q (w 0x1022073c31704da 0x442e0412984c2 0x43e2cf810e8023 0x4ae1bb813506e9) (w 0x1912098c53b00b9 0x1b34095413580d6 0x133c268805f01f2 0x46e264811a8277))))) (q (q (q (q (w 0x285409684c701f9 0x22d41358b1081fb 0x324005412d90de 0x2e605980b901c2) (w 0x182064c43d0749 0x5ac09980a70236 0x81a030c4470892 0xaec01f805700d6)) (q (w 0x32c3318112814f 0x44e47f80648197 0x1bea025c04b005d 0x1d5a09ec3310302) (w 0x26da09fc07d04d6 0x506312876112c2 0x58a0a1c39f1129 0x1d844b089790da2))) (q (q (w 0x1d943af41458c4a 0x10942b541498c4a 0x5240a9414b8c1a 0x11dc37e8a9e8293) (w 0xccc04780d502fe 0x741e486371476 0x18943b0897912c2 0x554128401d889a)) (q (w 0x23e1ab876d12d6 0x15ac212823900b9 0xe428285c50ada 0x23c400e805d8aea) (w 0x760898721008a 0x74463814510b5 0x4a200ec7210226 0xcc1df80b30ba2)))) (q (q (q (w 0x11429d803d063e 0x7611d801d0292 0x23c2019caad11e1 0x76390801d19a2) (w 0x1d5c2b0847d0749 0x1bf4135899d0a06 0x113406e80d50d32 0x15fc3df80630226)) (q (w 0x1d7c46080990b02 0x1d844bc85190da2 0x1448a8d2f0c4a 0x244a04cc0ef118e) (w 0x3bc69780990652 0x11ec0004099803a 0xdc19480d50372 0x19dc13585030dd2))) (q (q (w 0x18943b087690da2 0x15fc0d587bf00c6 0x231c00288c10b02 0x50c06a4001889a) (w 0x1ba40dc80370652 0x179c0bc826b0a06 0x1b4433b85150a2e 0x18943b0876912f2)) (w 0x1446087bf00c6 0x600081ab118e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5172541862469602746349152845103157),(1,69293757928318546660377865760626950168),(2,17114734827),(3,4612194981816237203460),(4,1053968765165699183),(5,13825851550),(6,2080894),(7,8154420246818000806041),(8,33854018603831621241389086),(9,107213927809189),(10,1752110270291624014),(11,1053968768722468932),(12,1148550404520222776),(13,229256563482677),(14,1144041311025700920),(15,16108036264),(16,15436021862),(17,1245241),(18,10201530392),(19,959366238378991769),(20,1396149973103583251),(21,12080578612),(22,14228062292),(23,983112),(24,14094456513075769819230),(25,66528037527608),(26,2105584),(28,15704498285),(29,2454448893255449615212822179053572),(30,152),(31,1015928),(32,11476992167),(33,563012083009773641),(34,2105598),(35,1842014031989407748),(36,16107110512),(37,563015931367579733),(38,69826371182633),(40,15704457322),(41,842272647731691668),(42,13691617436),(43,983045),(44,11275272232),(45,23576857594774246886965252),(46,9445818460254355038317),(47,222656339492894),(48,470968576088927252238164332285572606558212),(49,2089050),(50,1736824),(51,139654084739192),(52,98964436090941),(53,17046634559),(54,1396242336375595049),(55,4612194981815633010738),(56,15704457325),(57,66800088351750974822719645),(58,56221692002962723429613588),(59,1144035265926832254),(60,12483231795),(61,1144016567987454044),(62,15704457315),(63,208915263217724),(64,1474617),(65,122059347935322),(66,210015244574799),(67,140754603040955),(68,7646768027456433208117221646368772),(69,72846488553451071154380890),(70,51509836389653118272943686841838796823),(71,520010613588867847475137468712588472025118),(72,229263878889563),(73,1917034),(74,209465488400440),(75,130857387450534),(76,69822107667284285518118968),(77,69827377717307),(78,120959836307546),(79,8117477221823526699098),(80,118790096345335697382801426),(81,129206240960602),(83,139646030225449),(85,1747438439814627332),(86,314474551197998042845618012164),(87,767606243337821438198818209813),(88,873797844385079445),(89,14966702170),(90,873797844385112213),(91,959373385405841557),(92,1058466871261904986),(94,1657386792527945775),(95,14027440332),(96,18482006821439823091943128905249836891894329896100292519567364),(97,846779546229661850),(98,7748672804626428641467604775977004),(99,68727597367325),(100,97927160731292525530751042),(101,1085496715363180634),(102,121510330343514),(103,7158138430404091420820),(104,1769956437951479812),(105,6491004971315210995288227581460512),(106,1783467236833591300),(107,1823999633479925764),(108,121510330736730),(109,873801142919979098),(110,1805985234970443780),(111,1603413424443719748),(112,122060555894874),(113,122060556288090),(115,567611094686892456839470231971236405485572),(116,121509726355547),(117,1376313),(118,108210667253658274253701167),(119,1474612),(120,69825900961833),(121,208922913775708),(122,4612231004015783534648),(123,1765621069173473326),(124,2878034374362090708996),(125,1387207649330167828),(126,115465772206768196493860954),(127,8781695141206916980889),(128,4612109400776382873629),(129,572025879535247413),(130,1071984270166532259),(132,213860246470686),(133,68726054035529),(134,6491123774565774360724352868352029),(135,1062978717762838618),(136,217708537167902),(137,212),(138,572025875709870084),(139,215509513912350),(141,215510655131694),(142,1711507512082022453),(143,195726291075179),(144,1751936541212688388),(145,14765695157),(146,990909026345844826),(147,1243039682212929557),(149,792373507637284014229966618656),(150,15385665547840252674130),(151,210015244001311),(152,42540184515162581979711451555249651886),(153,225330175238654026754770034692),(154,1720514704156065902),(155,14094708658021329158175),(156,69827377897575),(157,435582533425099425960931376354033395892228),(158,15532721519394250203181),(159,1860115297018200117),(160,563016479982157877),(163,1080992561953177711),(165,77380144857966264643813602),(175,126034132481866612198375459),(181,1769950939722170372),(186,170982447480891),(190,1373639670742876164),(198,1396172513092190255),(207,107605245117662175701565479),(212,15436030054),(217,6287821823397080316824153332318226),(219,14463967798669093511201),(220,1787979085415464964),(222,1040448624059105429),(232,12064548968361020137538),(239,4612194985665333264454),(242,1053911040402358328),(244,563016480049291320),(252,215509514051643),(262,1441211808303480877),(265,940872817863775675576148656132),(270,4612172440176251281444),(277,792373507637275007030577659936),(279,17181958366),(280,139652204839033),(281,1720571878760570927),(282,14094708658021329158191),(290,1058470170266607778),(295,8032611661429480801512135193804826),(301,11216124826914795126824),(303,12483264575),(306,2576101250941131395784070798860322),(315,69293758047160790948467845551450456068),(323,126035128889809657284673589),(327,567654465922341199449848743887566182514692),(332,14499703851815465615364),(340,208922913775675),(349,17046683768),(350,14094708658025691258911),(359,12483231802),(369,1441221703773913119),(373,948299853193923863182257569851),(380,16108069021),(430,210015244656719),(436,846779546430947482),(454,1144046262183952436),(464,1603340848153141321),(468,13691822274),(484,208915598319661),(506,195719647174733),(516,9445818464106941366448),(523,13578415989046484197455),(530,1712331),(546,8855509141299683565765),(647,1144046262184001594),(653,589331096225663323305812541612),(655,572025879535648859),(679,1663173),(681,13355929156956256428111),(688,10182981076687983411221),(734,4612100383681993441312),(752,68727060471849),(755,195720250826797),(782,231453774987314),(792,17046667327),(804,1720444883556876335),(817,132507057873052),(827,3547457),(831,1603343596932210761),(832,124825206662251983023669283),(843,3252501),(847,3449189),(856,1468216364308684869),(857,3252519),(861,208915598639163),(872,3416373),(873,3449141),(874,140754603065531),(878,3449143),(881,3383611),(882,3416411),(884,229254751731762),(893,15532644931812305838116),(913,3514721),(916,544994935116857380),(923,4612194985665668808784),(925,17047175231),(926,3416427),(929,25637544063),(935,3481969),(941,1603350193733214249),(945,563016481458847800),(966,129208119943349),(968,1396182409099517974),(970,37782916629923850497703956),(972,208915598368797),(976,11806488233050225582105),(987,210015244656687),(996,130857454854339),(1001,15772065955),(1003,13209012797536503578694),(1009,210015244501051),(1013,195720318378052),(1023,1603407919570575428),(1025,14094924830806597451855),(1029,13691822258),(1041,1085494518957334697),(1049,569483248557709473859642834972),(1087,1711436583984865309),(1128,117111143178393),(1135,1387175209643450404),(1138,208915598770229),(1139,208915598811189),(1140,210015244632123),(1141,572019282264277054),(1142,1711499812279394396),(1143,3383607),(1144,1015929),(1151,1736825),(1154,15772475570),(1155,11437445230550160130089),(1159,3481959),(1160,1085496718383702182),(1162,15704490083),(1167,563010433741979690),(1168,563010433742094389),(1170,1085496718316355754),(1171,1630365194897940522),(1174,209465488662587),(1176,195720318345252),(1188,208915598630972),(1191,3383679),(1192,140203773485279),(1197,9371792768990681874602),(1200,3416445),(1212,3416421),(1226,37782326334113491792052260),(1227,1044962119291134120),(1233,23892639749),(1237,208915598811195),(1247,4686036005156035461182),(1248,4686035995257142181913),(1250,27918278712),(1251,25636626542),(1253,1085495069049110735),(1259,563012082405703748),(1262,208915598639157),(1269,918837140468826260),(1279,1657386792662171721),(1285,210563725279268),(1298,196819964190755),(1303,3449191),(1304,52178243255081260602010120081843200026),(1307,1612349146651181097),(1309,25502392397),(1316,14228602938),(1323,563016480049299512),(1324,563016481123303480),(1325,13758865594),(1333,563012082740985903),(1335,4685981961960506916923),(1343,1914091971288031279),(1346,68726724976666),(1355,1053944575775555645),(1371,1720444883825385566),(1374,208915598770267),(1386,210015244214303),(1387,25636626463),(1390,208915598319645),(1396,1441185969645985817),(1400,175930249535513),(1401,8892402629447102578844),(1424,1342130966160039973),(1427,4686035996356653686809),(1444,1720444884228071483),(1448,855786745484386458),(1462,14094267337698205089876),(1476,208915598368813),(1480,1441185969578876953),(1486,1603350194001715241),(1499,229256563843149),(1503,37782326334113491792052244),(1504,11806479191216153337904),(1525,1720444882751307807),(1527,4612172461069388365874),(1528,25502392365),(1529,140754603040999),(1530,1062978720179380399),(1542,68726657818669),(1543,13020602547),(1547,1697925783156621341),(1551,112162871140533),(1554,572025879401316411),(1556,120960574726297),(1563,1144046255069847655),(1575,208915598770235),(1576,68726724927529),(1583,572025879535648827),(1588,572025879401316444),(1609,4686036004053235204121),(1620,208915598811227),(1648,68726389317673),(1651,14228095097),(1660,11585118260682169860122),(1666,1603343596663513133),(1671,16108044397),(1672,1711499815500619836),(1689,6936791021115222990996),(1706,102263105224767),(1721,13020651699),(1725,15503630499),(1744,126458065264742),(1751,572025878461775931)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2474881 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1d8401bc26b0dd1 0x245400080988253 0x3bc08988c7000a 0x5040314001803a) (w 0xcc000801d01de 0x1b2a000c01d00c6 0x82428b401d8372 0x295a019c58f0c6e)) (q (w 0x17c19786cd021a 0x13dc401823304ee 0x305c0be812a8133 0x19dc04c812f06a2) (w 0x25e44b080330ed2 0x8cc3b08bb709ee 0x1d7c4a78767121e 0x160c14340998c4a))) (q (q (w 0x164c045410d825a 0x12d452c408b81b2 0x2343c8412b8b1a 0xdc30d834d0c8a) (w 0x13dc40188ef0ec2 0x1d7c4a78767121e 0x253c56b847b0c4a 0x9da01bc6250ebe)) (q (w 0xcc046cad7018e 0x25e427b803710e6 0x1d9c487876112c2 0xde312875f129e) (w 0x7c418983410111 0x233c00d88870656 0x28c6b980b30ec2 0x12a4065809d01c2)))) (q (q (q (w 0x277408e88870946 0x21d400d8add0256 0x25844d18037119e 0x1134312876112f2) (w 0x40d480010226 0xf2456e828e806f 0x18c4322408992c2 0x200c56b8089186e)) (q (w 0x243c1c6800d09ee 0x268c3af894f0ece 0xdc312876112f2 0xaf441940898002) (w 0x3f445980b9044a 0x32a41ae850f0946 0x6c1e48add0ec6 0x22445c88b50256))) (q (q (w 0x258439e894f11de 0xe3431287610ebe 0xde0008037001a 0x6e42a9857f01a9) (w 0x237c076817900c2 0x152c3404061862e 0x6e40bc819b144a 0x18401d857f01aa)) (q (w 0x1b94368875f0bde 0x19dc3b3890f0e7a 0x25e446085e70ed2 0x14094861b0ec2) (w 0xee031862509ee 0x5fc0bc801d04b5 0x534076828906f2 0x179c30d803b0652))))) (q (q (q (q (w 0x268c04888c10252 0x25e4368890f0cee 0x18943b087670ed2 0x13dc07780630002) (w 0x7601b80050bde 0xaac0af823703c1 0x6e40bc819b144a 0x35c363810d0c36)) (q (w 0x1d9c487812b01aa 0xcc00d875f11de 0x258443f84f712f2 0x3bc03186250ec2) (w 0xdc03180910a92 0x18943b089791346 0x302019c001003a 0x230453f872908ee))) (q (q (w 0x1b9427b8d0f01be 0x268c3b3874f0e7a 0x1d844bc88c71a0a 0x97c073403b8c4a) (w 0x8bc4a886d5110a 0xec01a8063089a 0x1d844bc89a30066 0x113427b801d0c4a)) (q (w 0x3bc03180010226 0x140f2401d806e 0x22e42548763116a 0x401b8063003a) (w 0x12dc0548bbe8003 0xa6200ec32104da 0x1a7c05040338b1e 0x8743ba80a50302)))) (q (q (q (w 0x74019863700ea 0xac167832100ae 0x41c518401d807e 0x1dbc5df89950dc6) (w 0x163c0198add096e 0x1582019c32104da 0x18743718cf9020e 0x8743ba876f1642)) (q (w 0x74019863700ea 0x17c08b86970d8e 0x200c1198ad50222 0x6c19087330f02) (w 0xfc02b82cf04da 0x40a00ec4f70056 0xfc167801d0b66 0x2b74068401d8056))) (q (q (w 0x34a019c3c91476 0x4043bd84370cee 0x45c2cf80ab0066 0x1924321801501f2) (w 0x163c2ba8ad7010a 0x29c09d40158b1a 0x28bc33b83410466 0x35cc3ba877b16a2)) (q (w 0x33405189dd00aa 0x32c07080830946 0x5426384cb0116 0xfc02b858f0b1a) (w 0x2f0200ac5ef0576 0x424364825b00d6 0x60451786770466 0x239410e87750ef6)))))) (q (q (q (q (q (w 0x21456b801518a2 0x562f782bb007e 0x1ac07d8ae9015d 0x28ec56e80dd0d32) (w 0x1b744b086770792 0x1e0c3c087870da6 0xac02b844d002a 0x2ada00ac03f00d2)) (q (w 0x28bc4a7823304ca 0x247c3ba876f02f2 0x239410e8c0d1242 0x1c40288009002e) (w 0x8400e82e9002a 0xaec0158113089a 0x56000803f00d2 0x2e4405680290365))) (q (q (w 0x1f8c36d86ef0846 0x9b400d88e9068e 0x5e56b803f00ae 0x15ac0a584250261) (w 0x762e2850517ea 0x14ec48881930229 0x742ba8c5100b2 0x312014c03f00ae)) (q (w 0x19dc017810b00d6 0x1f44728c0d0ef6 0xb3c014807100a2 0xaec015803f002e) (w 0x5e0008045002a 0x1fc167802900a1 0x6e01f89610036 0x5400d8781002d)))) (q (q (q (w 0xfc03482bb0056 0x1c200ac0450002 0x45200bc575003a 0x16bc08886b3033e) (w 0x4e402b802f13fe 0x1ddc3a7869f0bc2 0x1edc3bd867705c6 0x239c3ba876f129e)) (q (w 0x12401f82bb0b06 0x5401f80690056 0x49c11540158002 0x1b2c34980690f2a) (w 0x2e740bc81b90242 0x15c226813d0a2e 0x111c22480510bde 0x1c4015826b17de))) (q (q (w 0x18c01f84a9000a 0x1dd43bd86770d3e 0x44c002807d01e6 0xfc00a80630952) (w 0x4cc127401b8002 0x761368bef0372 0x105c00e8087059d 0x12a402b84f714d6)) (q (w 0x1d3c3ba8a2f0b06 0x32a43b786e30eee 0x762a48063007e 0x12400e8bf30041) (w 0x10ec064401d806a 0x1be408d812709e6 0x111c090816b0d26 0x1fac05e87950892))))) (q (q (q (q (w 0x74028826b027e 0x4f403486fb02f2 0xac02b8113089a 0x1a7c3b785830952) (w 0x1c8c3bb874f0eea 0x6c0248ca90ef2 0x400a8063007e 0x5609b808e8003)) (q (w 0x6e06680d900a9 0x9da00ec0cd00a9 0xa64b0879915aa 0x2faa000c0810001) (w 0xd4043402b86b6 0x221c2f780988067 0xd6287887d0f3e 0x253c3b3890f0051))) (q (q (w 0x1d844b08b890ebe 0x6dc03b40378c4a 0xdd410683f901a2 0x19dc4d18c4f06e6) (w 0x128c4bc8961129e 0x1d843af8769182e 0xc6c39d862503d2 0xd60d580350002)) (q (w 0x191456a847b0005 0x1d843af894f11de 0x22144678d550c4a 0x213c3ad808c8007) (w 0x1d9c487887d110e 0x25e44d1875f129e 0xa201dc6250ec2 0x16a014c9611712)))) (q (q (q (w 0x2b541388235099e 0xa4018812b0f32 0x1d9c48789611712 0x268c3af88ef129e) (w 0xa6312876112f2 0x241c068842103f1 0x4ac3cc875b146e 0x21843eb84f704e2)) (q (w 0x258401d80291176 0x1d7c4778767121e 0x18943b089791346 0x3682001c003006a) (w 0x1d844bc89a3006e 0x8c40018a490c4a 0xe0018ce70006 0xe8443b40198032))) (q (q (w 0x64478402990f2 0x258425488ec8033 0x18c018c6250ec2 0xe47880190006) (w 0x28c29d80411249 0x1f4c12280970f92 0x6600085c50a0a 0x43c4e340358006)) (q (w 0x14146bd800d048a 0x253c001800100c6 0x27a006c6250ebe 0x35ec31082450146) (w 0xbe425180010a0a 0x1d844b088ed001a 0x3600180350c4a 0x15b41228041012d))))))) (q (q (q (q (q (q (w 0xd600085051af6 0x146c00580b5019d 0x208c4e581050f92 0x198c2e285050a76) (w 0xa7a005c0010b2a 0x303c05b81bf0376 0x4143e480450812 0x141429d89cb1222)) (q (w 0xde00080050b8a 0x171455e85750069 0x1d844b08003006e 0x4201ac00d0c4a) (w 0x1f8c1b98423045a 0x12b43198b6d068e 0xc28e86bb0056 0x1d7c4a785ef0a92))) (q (q (w 0x292462787690cee 0x18943b08961006a 0x3d44524003801a 0x3401a8a490006) (w 0xc40064003800a 0x128c09140038006 0x4001803914b2 0x2a5c18d8028801b)) (q (w 0xe44bc89610c6e 0x23c4001800d138a 0x38c08c8af28007 0x9c000400d8106) (w 0xe16180028023 0x166a013c0ff017d 0x185430682630016 0x34ca005c53b004e)))) (q (q (q (w 0x303c058800b14b6 0x429d87c9020a 0xc13d80108017 0x202a013c8ff0002) (w 0x9ec22d845d01b2 0x405d80010006 0x13c009402991fe 0x102c07489eb0752)) (q (w 0x2ec001845b11a2 0x23fc01480270002 0x4e13d80008007 0x2013c0bb0001) (w 0x23440004029983e 0xc64f580008057 0x201acc290001 0xda4000403780a6))) (q (q (w 0xee60780008073 0x2020c9970001 0x1e34000404f9af6 0x3e007800080a7) (w 0x1882000c1bd0001 0x6c09240558026 0x14019401b806e 0x2e40f5801c8067)) (q (w 0x32c01480c30072 0x6a00ec0130116 0x4027850701b6 0xf2000c01300aa) (w 0x6e01f80038006 0x3201bc00300ad 0x36bc30f859f098e 0x128c007854f00f6))))) (q (q (q (q (w 0xb3c15d80350056 0xaec04d80030036 0x36001801b059e 0x253c068818d01ed) (w 0xfe42c784b70dba 0x324c4e086f10dda 0xd1c03c802315e2 0x6c01b8025059e)) (q (w 0xc15d800d0006 0x1c40048c5e801b 0xe6001801b0576 0xd403684a302e9) (w 0xb3c001801b00b2 0xfd4109403f8006 0x1bbc2de869f12c2 0x2c9c0a782d50de2))) (q (q (w 0x3c401f80250f42 0x194006805919c2 0xd1c18d802109ee 0x6c16780390576) (w 0x192006c003006e 0xc00680130022 0x74004804c8073 0x19400180590042)) (q (w 0xc00682bb0072 0x3a403980308013 0xac008840b0052 0x240328027006a) (w 0xf4001800d0026 0x36015803c8013 0x1dd434f87ff072a 0x14403884a90c6a)))) (q (q (q (w 0xc0048063000a 0x12c016401d8036 0x140388021003a 0x26001801b0012) (w 0x11400487430015 0x62005c0030576 0x1e044b082a91292 0x24167831b0016)) (q (w 0x42005c0030036 0x313a005c00b0026 0x114004805d012a 0x2c07582bb059e) (w 0x22005c01b0006 0x31a2000c00b0002 0x425484cb002e 0xaec00480450016))) (q (q (w 0xaa000c01b0006 0x2af43ba869f023e 0x14038805100c6 0xf400d80030002) (w 0x122000c00300ca 0x742002c0010006 0x10e421d86b106fa 0x1c39b81df13ae)) (q (w 0xdc00d80050952 0xbbc0ab8132800f 0x1d3c3718931082e 0x1dbc535869f145e) (w 0x2a1403787750eee 0x1e44d5831b0686 0x18c2c18021059e 0x6c002803700ce)))))) (q (q (q (q (w 0x19c01980010006 0x1a004c0030002 0x18c27b85830086 0x1401085a100ce) (w 0x14400080030036 0x1474003c0030012 0x142c1801a8013 0x8c01d800e8017)) (q (w 0x38404180150146 0x39434f86dd129e 0x1dd43b785b1098e 0x26ac62f8c25150a) (w 0x1e4167800b0356 0x6c00280090006 0x14c00182bb0226 0x24b46544009800e))) (q (q (w 0x2415d80050036 0x1c0298003059e 0x1414222800c8013 0x1c00080090bae) (w 0x2412004c00300ca 0x7c00380090082 0x24c003c0010012 0xf4c20a8a6e8013)) (q (w 0x2e2419280470e1a 0x25841c283f11a22 0x1e0417589bf11d6 0xaec0a38b4906ae) (w 0xc004800100fa 0x6c01b800b000a 0x55c505400d800e 0x256c363822503ba)))) (q (q (q (w 0xc5419781d501ae 0x1cf45f88d11124e 0x23ac3c083f112c2 0x4c0358135137e) (w 0x51c03e800d059e 0x2400580050576 0x1c000801b006e 0xaec0a3851f0006)) (q (w 0xc000801b0016 0x92000c063000e 0x275c1ca84790056 0x14001807d0952) (w 0xbc00380010036 0x19fc017400b8006 0x12b407987750d3e 0xc002800b005a))) (q (w 0x400d8009000e 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h44 h48 h50 h52 h58 h59 h61 h64 h91 h96 h100 h105 h107 h112 h114 h122 h123 h125 h126
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474881 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3979,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u6 Z1067 6),(R u70 Z1940 70),Z2887⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4086,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1260 121),Z2276,Z3376⟩,⟨(R Z628 u69 69),Z1462,(R u57 Z2502 57),Z3642⟩,⟨(R u50 Z863 50),(R u1 Z1649 1),(R u50 Z2760 50),Z3882⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4005,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1103 70),(R u7 Z1977 7),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z417 u105 105),Z4120,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1320 u122 122),(R (R Z2328 u105 105) u125 125),Z3441⟩,⟨(R u70 Z676 70),Z1488,(R (R Z2616 u52 52) u59 59),Z3759⟩,⟨Z928,(R u50 Z1707 50),Z2807,Z3912⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4026,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1148 71),(R u57 Z2070 57),Z3211⟩,⟨⟨Z469,(R Z4160 u126 126),Z469,Z469⟩,(R u32 (R u27 Z1381 27) 32),(R (R Z2378 u112 112) u126 126),Z3519⟩,⟨(R u71 Z727 71),Z1534,(R (R Z2694 u100 100) u114 114),Z3817⟩,⟨Z987,(R Z1795 u100 100),Z2829,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4047,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1196,(R (R Z2169 u108 108) u122 122),Z3317⟩,⟨(R Z578 u108 108),(R (R Z1422 u91 91) u96 96),(R u107 Z2427 107),Z3579⟩,⟨(R u65 Z821 65),Z1575,Z2736,Z3859⟩,⟨(R Z1028 u5 5),Z1889,Z2849,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3983,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1074 6),(R u70 Z1947 70),Z2902⟩,⟨⟨(R u1 Z370 1),(R Z4102 u100 100),(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1291 u58 58),(R Z2299 u61 61),Z3384⟩,⟨(R u6 Z641 6),Z1471,(R u121 Z2529 121),Z3661⟩,⟨Z882,(R u65 Z1670 65),Z2767,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4009,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1116 7),(R u71 Z1993 71),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z433,Z4135,Z433,Z433⟩,(R u27 Z1343 27),(R u48 Z2332 48),Z3477⟩,⟨(R u7 Z688 7),(R u32 Z1493 32),Z2626,Z3776⟩,⟨(R Z950 u91 91),(R (R Z1742 u100 100) u114 114),Z2811,Z3918⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4030 u126 126),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),(R u57 Z2083 57),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z496 u43 43),Z4164,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u32 Z1386 32),(R u48 Z2384 48),Z3545⟩,⟨(R u48 (R u32 Z749 32) 48),(R u32 (R u27 Z1539 27) 32),Z2700,Z3826⟩,⟨Z996,(R u44 Z1804 44),Z2835,Z3941⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4054,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1216,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123),Z3321⟩,⟨Z596,Z1428,(R u48 Z2439 48),Z3596⟩,⟨(R u65 Z832 65),(R (R Z1583 u91 91) u96 96),Z2745,Z3864⟩,⟨Z1037,(R Z1900 u69 69),Z2855,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3991 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),Z1952,Z2908⟩,⟨⟨(R u1 Z379 1),(R Z4109 u100 100),(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1295 u58 58),Z2304,Z3390⟩,⟨(R u6 Z651 6),(R Z1479 u125 125),(R u50 Z2548 50),Z3703⟩,⟨(R Z897 u114 114),(R u65 Z1682 65),Z2777,Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4013,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),(R u71 Z2002 71),(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z450,Z4139,Z450,Z450⟩,(R (R u27 Z1347 27) u59 59),Z2339,Z3495⟩,⟨(R u7 Z697 7),Z1499,(R Z2642 u123 123),Z3784⟩,⟨(R Z973 u52 52),Z1746,Z2815,Z3928⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4036 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u32 Z1168 32),Z2124,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z521 u91 91),Z1390,(R u48 Z2392 48),Z3564⟩,⟨(R (R Z789 u96 96) u112 112),(R u32 Z1544 32),Z2716,Z3830⟩,⟨Z1002,Z1869,Z2839,Z3945⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4060,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 (R u27 Z1229 27) 57),(R u48 (R u44 Z2236 44) 48),Z3331⟩,⟨Z607,(R Z1451 u61 61),(R u48 Z2450 48),Z3616⟩,⟨Z840,(R u32 Z1608 32),(R Z2751 u125 125),Z3874⟩,⟨Z1045,(R u6 Z1914 6),Z2869,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3997,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1097 70),(R u7 Z1967 7),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z399 65),Z4114,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R Z2324 u105 105),Z3417⟩,⟨(R u70 Z668 70),(R u32 Z1483 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3735⟩,⟨(R u27 Z907 27),(R u50 Z1696 50),(R (R Z2801 u114 114) u126 126),Z3906⟩⟩,⟨⟨⟨Z161,Z4018,Z161,Z161⟩,(R u71 Z1139 71),(R u48 Z2019 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z460,(R Z4156 u126 126),Z460,Z460⟩,(R u27 Z1377 27),Z2348,Z3510⟩,⟨(R u7 Z706 7),(R (R Z1529 u96 96) u126 126),Z2678,Z3792⟩,⟨(R Z977 u52 52),(R u107 Z1783 107),Z2820,Z3932⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4043,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1181 32),(R (R Z2165 u105 105) u108 108),Z3295⟩,⟨Z556,Z1415,(R u107 Z2421 107),Z3572⟩,⟨(R u1 Z800 1),Z1549,Z2727,Z3835⟩,⟨Z1019,Z1881,Z2844,Z3951⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4079,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1235 57),(R u48 (R u44 Z2241 44) 48),Z3341⟩,⟨Z619,Z1455,(R u57 (R u50 Z2493 50) 57),Z3632⟩,⟨(R u50 Z854 50),(R (R u32 Z1613 32) u64 64),Z2755,Z3878⟩,⟨Z1057,(R u6 Z1925 6),(R Z2883 u64 64),(R Z3975 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3980,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),(R u70 Z1941 70),Z2890⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4087,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1261 121),Z2283,Z3378⟩,⟨Z633,Z1465,(R u57 Z2505 57),Z3644⟩,⟨Z866,(R u1 Z1655 1),(R u50 Z2764 50),Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4006,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1105,(R u7 Z1978 7),Z3052⟩,⟨⟨Z421,(R Z4121 u126 126),Z421,Z421⟩,(R Z1321 u122 122),Z2329,Z3443⟩,⟨(R u70 Z677 70),Z1490,(R (R Z2618 u52 52) u59 59),Z3762⟩,⟨Z931,(R u50 Z1710 50),Z2808,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4027,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1150 71),(R u57 Z2072 57),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z472,Z4161,Z472,Z472⟩,(R u32 (R u27 Z1382 27) 32),(R (R Z2379 u112 112) u126 126),Z3521⟩,⟨(R u71 Z729 71),(R u32 (R u27 Z1535 27) 32),(R (R Z2696 u100 100) u114 114),Z3823⟩,⟨Z988,Z1800,Z2830,Z3937⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4049,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1202,(R u107 Z2214 107),Z3318⟩,⟨(R Z579 u108 108),(R (R Z1423 u91 91) u96 96),(R Z2432 u112 112),Z3589⟩,⟨(R u65 Z824 65),Z1576,Z2738,Z3860⟩,⟨Z1032,Z1890,Z2850,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1076 6),(R u70 Z1949 70),Z2903⟩,⟨⟨(R u1 Z373 1),(R Z4104 u100 100),(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),(R Z2300 u61 61),Z3385⟩,⟨(R u6 Z647 6),(R Z1476 u125 125),(R u121 Z2531 121),Z3668⟩,⟨(R Z894 u114 114),(R u65 Z1673 65),Z2768,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4010,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1118 7),(R u71 Z1997 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z437,Z4136,Z437,Z437⟩,(R (R u27 Z1344 27) u59 59),(R u48 Z2333 48),Z3479⟩,⟨(R u7 Z691 7),(R u32 Z1494 32),Z2627,Z3778⟩,⟨Z951,(R (R Z1743 u100 100) u114 114),Z2812,Z3921⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4031,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),(R Z2086 u43 43),Z3245⟩,⟨⟨(R u107 Z504 107),(R Z4165 u126 126),(R u107 Z504 107),(R u107 Z504 107)⟩,(R u32 Z1387 32),(R u48 Z2385 48),Z3547⟩,⟨(R u32 Z751 32),(R u32 (R u27 Z1540 27) 32),Z2704,Z3827⟩,⟨Z998,Z1852,Z2836,Z3942⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4057,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 (R u27 Z1220 27) 57),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3323⟩,⟨Z599,Z1433,(R u48 (R u44 Z2440 44) 48),Z3613⟩,⟨(R u65 Z834 65),(R (R Z1585 u91 91) u96 96),(R Z2747 u125 125),Z3866⟩,⟨Z1039,(R Z1901 u69 69),Z2856,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3992 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),Z1958,Z2909⟩,⟨⟨(R u1 Z383 1),(R Z4110 u100 100),(R u1 Z383 1),(R u1 Z383 1)⟩,Z1298,Z2306,Z3412⟩,⟨(R u6 Z653 6),(R Z1480 u125 125),(R u50 Z2560 50),Z3706⟩,⟨Z898,(R Z1687 u105 105),Z2782,Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4014,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z3178⟩,⟨⟨Z451,Z4153,Z451,Z451⟩,(R (R u27 Z1348 27) u59 59),(R u48 Z2341 48),Z3501⟩,⟨(R u7 Z700 7),Z1500,(R Z2644 u123 123),Z3786⟩,⟨(R Z974 u52 52),Z1749,Z2817,Z3929⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4037,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1172 32),(R u44 Z2128 44),(R (R Z3259 u123 123) u125 125)⟩,⟨Z528,Z1391,Z2398,Z3566⟩,⟨Z792,(R u27 Z1545 27),(R Z2721 u61 61),Z3831⟩,⟨Z1003,(R Z1874 u5 5),Z2840,Z3946⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4061 u126 126),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 (R u27 Z1231 27) 57),(R u44 Z2237 44),Z3333⟩,⟨Z610,(R Z1452 u61 61),(R (R u48 Z2459 48) u64 64),Z3617⟩,⟨Z845,(R (R u32 Z1609 32) u64 64),(R Z2752 u125 125),Z3875⟩,⟨Z1048,(R u6 Z1915 6),(R (R Z2880 u52 52) u64 64),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3998,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1099 70),(R u7 Z1971 7),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z405 65),Z4117,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R (R Z2325 u105 105) u125 125),Z3424⟩,⟨(R u70 Z670 70),(R u32 Z1485 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3737⟩,⟨(R u27 Z913 27),(R u50 Z1699 50),(R (R Z2804 u114 114) u126 126),Z3907⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4020 u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,(R u71 Z1142 71),(R u48 Z2025 48),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z463,Z4157,Z463,Z463⟩,(R u27 Z1378 27),Z2360,Z3512⟩,⟨(R u71 Z721 71),(R (R Z1530 u96 96) u126 126),Z2680,Z3801⟩,⟨Z978,Z1784,Z2821,Z3933⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4044,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1186,(R (R (R Z2166 u105 105) u108 108) u122 122),(R (R (R Z3313 u96 96) u112 112) u126 126)⟩,⟨(R Z575 u108 108),Z1416,Z2422,Z3574⟩,⟨(R u1 Z802 1),Z1550,Z2729,Z3837⟩,⟨Z1022,Z1883,Z2845,Z3952⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4081,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1249 121),(R u48 (R u44 Z2242 44) 48),Z3372⟩,⟨Z622,Z1456,(R u57 (R u50 Z2496 50) 57),Z3633⟩,⟨Z856,Z1640,Z2756,Z3879⟩,⟨(R u6 Z1060 6),Z1926,(R (R Z2884 u52 52) u64 64),(R Z3976 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3981,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1071 6),(R u70 Z1944 70),Z2894⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4088 u126 126),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z2289,Z3380⟩,⟨(R u6 Z635 6),Z1466,(R u121 Z2525 121),Z3645⟩,⟨Z872,(R u1 Z1658 1),(R u50 Z2765 50),Z3884⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4007,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1110,(R u71 Z1988 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z424,Z4122,Z424,Z424⟩,(R u27 Z1333 27),(R u48 Z2330 48),Z3445⟩,⟨(R u70 Z679 70),Z1491,(R Z2620 u59 59),Z3763⟩,⟨Z937,Z1715,Z2809,(R Z3916 u100 100)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4028,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1152 71),(R u57 Z2074 57),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z474,Z4162,Z474,Z474⟩,(R u27 Z1383 27),(R (R Z2381 u112 112) u126 126),Z3522⟩,⟨(R u71 Z730 71),(R u32 Z1537 32),(R (R Z2697 u100 100) u114 114),Z3824⟩,⟨Z992,(R u44 Z1801 44),Z2833,Z3938⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4051 u100 100),(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1210 u96 96),(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123),Z3319⟩,⟨Z580,(R (R Z1424 u91 91) u96 96),(R u48 (R u44 Z2436 44) 48),Z3591⟩,⟨(R u65 Z828 65),(R (R Z1581 u91 91) u96 96),Z2739,Z3861⟩,⟨Z1034,Z1892,Z2853,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3987,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1077 6),(R u70 Z1950 70),Z2906⟩,⟨⟨(R u1 Z376 1),(R Z4107 u100 100),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1293 u58 58),(R Z2301 u61 61),Z3386⟩,⟨(R u6 Z648 6),(R Z1477 u125 125),(R u121 Z2532 121),Z3670⟩,⟨(R Z895 u114 114),(R u65 Z1676 65),(R u50 Z2770 50),Z3900⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4011 u126 126),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1120 7),(R u71 Z1999 71),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z440,Z4137,Z440,Z440⟩,(R (R u27 Z1345 27) u59 59),Z2335,Z3488⟩,⟨(R u7 Z694 7),(R u32 Z1496 32),Z2636,Z3780⟩,⟨Z952,(R Z1744 u114 114),Z2813,Z3922⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4032,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,Z2117,Z3246⟩,⟨⟨(R u107 Z507 107),Z4166,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u32 Z1388 32),(R u48 Z2386 48),Z3550⟩,⟨(R u48 (R u32 Z755 32) 48),(R u32 (R u27 Z1541 27) 32),Z2707,Z3828⟩,⟨Z1000,Z1860,Z2837,Z3943⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4058,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),(R u48 (R u44 Z2234 44) 48),Z3327⟩,⟨(R Z601 u5 5),Z1449,(R u48 (R u44 Z2442 44) 48),Z3614⟩,⟨(R u65 Z835 65),(R u32 Z1589 32),(R Z2748 u125 125),Z3868⟩,⟨Z1041,Z1905,Z2857,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3993,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1093 70),(R u7 Z1962 7),Z2910⟩,⟨⟨(R u1 Z386 1),(R (R Z4111 u100 100) u126 126),(R u1 Z386 1),(R u1 Z386 1)⟩,Z1303,Z2317,Z3413⟩,⟨(R u70 Z664 70),Z1481,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3726⟩,⟨(R u27 Z900 27),Z1693,Z2783,Z3904⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4015,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),(R u71 Z2004 71),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z453,Z4154,Z453,Z453⟩,Z1375,(R u48 Z2343 48),Z3508⟩,⟨(R u7 Z701 7),Z1512,(R Z2645 u123 123),Z3787⟩,⟨(R Z975 u52 52),Z1752,Z2818,Z3930⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4039,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1174 32),Z2161,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u44 Z543 44),(R u32 Z1392 32),(R u107 Z2419 107),Z3568⟩,⟨(R u1 Z795 1),(R u27 Z1546 27),(R Z2722 u61 61),Z3832⟩,⟨Z1004,(R Z1875 u5 5),Z2841,Z3947⟩⟩,⟨⟨⟨Z315,Z4062,Z315,Z315⟩,(R u57 (R u27 Z1232 27) 57),(R u44 Z2238 44),Z3335⟩,⟨Z612,(R Z1453 u61 61),Z2488,Z3619⟩,⟨Z847,(R (R u32 Z1610 32) u64 64),Z2753,Z3876⟩,⟨(R Z1051 u69 69),(R u6 Z1923 6),(R (R Z2881 u52 52) u64 64),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4003,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u7 Z1973 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z408 65),Z4118,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1318 u122 122),(R Z2326 u125 125),Z3425⟩,⟨(R u70 Z673 70),Z1486,Z2594,Z3739⟩,⟨(R u27 Z916 27),(R u50 Z1701 50),(R (R Z2805 u114 114) u126 126),Z3908⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4021,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u71 Z1144 71),(R u48 Z2028 48),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z466,Z4158,Z466,Z466⟩,(R u27 Z1379 27),Z2362,Z3515⟩,⟨(R u71 Z723 71),(R (R Z1531 u96 96) u126 126),Z2682,Z3803⟩,⟨Z981,(R u107 Z1786 107),Z2823,Z3934⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4045,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1190,(R (R (R Z2167 u105 105) u108 108) u122 122),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R Z576 u108 108),Z1417,Z2424,Z3575⟩,⟨(R u1 Z811 1),(R u27 Z1552 27),Z2730,Z3854⟩,⟨(R Z1025 u5 5),Z1884,Z2846,(R Z3955 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4084,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1251 121),(R u44 Z2243 44),Z3373⟩,⟨Z625,Z1457,(R u57 (R u50 Z2497 50) 57),Z3635⟩,⟨(R u50 Z858 50),(R u1 Z1644 1),(R u50 Z2758 50),Z3880⟩,⟨(R u6 Z1063 6),(R u70 Z1935 70),(R (R Z2885 u52 52) u64 64),Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3982,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1073 6),(R u70 Z1946 70),Z2896⟩,⟨⟨Z368,Z4089,Z368,Z368⟩,Z1274,(R Z2297 u61 61),Z3382⟩,⟨(R u6 Z638 6),Z1468,(R u121 Z2528 121),Z3651⟩,⟨Z873,(R u1 Z1659 1),(R u50 Z2766 50),Z3886⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,(R u7 Z1113 7),(R u71 Z1991 71),Z3096⟩,⟨⟨Z431,Z4134,Z431,Z431⟩,(R u27 Z1339 27),(R u48 Z2331 48),Z3446⟩,⟨Z686,(R u32 Z1492 32),Z2623,Z3775⟩,⟨(R Z945 u91 91),Z1724,Z2810,Z3917⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4029,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),(R u57 Z2081 57),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u27 Z480 27),(R Z4163 u126 126),(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1384 27),Z2382,Z3524⟩,⟨(R u71 Z732 71),(R u32 Z1538 32),(R (R Z2699 u100 100) u114 114),Z3825⟩,⟨Z993,Z1803,Z2834,Z3940⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4052,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1213 u96 96),(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123),Z3320⟩,⟨Z590,(R (R Z1426 u91 91) u96 96),(R u48 Z2437 48),Z3593⟩,⟨(R u65 Z830 65),(R (R Z1582 u91 91) u96 96),Z2742,Z3862⟩,⟨Z1035,Z1895,Z2854,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3988,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u70 Z1951 70),Z2907⟩,⟨⟨(R u1 Z377 1),(R Z4108 u100 100),(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1294 u58 58),(R Z2302 u61 61),Z3388⟩,⟨(R u6 Z650 6),(R Z1478 u125 125),(R Z2537 u114 114),Z3675⟩,⟨(R Z896 u114 114),(R u65 Z1679 65),(R u50 Z2771 50),Z3901⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4012 u126 126),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),(R u71 Z2000 71),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩,⟨⟨Z443,(R Z4138 u126 126),Z443,Z443⟩,(R (R u27 Z1346 27) u59 59),Z2337,Z3491⟩,⟨(R u7 Z695 7),(R u32 Z1497 32),(R Z2641 u123 123),Z3783⟩,⟨Z953,(R (R Z1745 u100 100) u114 114),Z2814,Z3927⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4034,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1163,(R u44 Z2121 44),Z3247⟩,⟨⟨(R u107 Z513 107),(R Z4167 u126 126),(R u107 Z513 107),(R u107 Z513 107)⟩,Z1389,(R u48 Z2390 48),Z3563⟩,⟨(R u48 (R u32 Z758 32) 48),(R u32 Z1543 32),Z2713,Z3829⟩,⟨Z1001,Z1866,Z2838,Z3944⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4059,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1225 57),(R u48 (R u44 Z2235 44) 48),Z3328⟩,⟨(R Z602 u5 5),(R Z1450 u61 61),(R u48 (R u44 Z2448 44) 48),Z3615⟩,⟨(R u65 Z837 65),(R u32 Z1595 32),(R Z2750 u125 125),Z3873⟩,⟨Z1043,(R u6 Z1912 6),Z2859,Z3970⟩⟩⟩,⟨⟨⟨⟨Z35,Z3994,Z35,Z35⟩,(R u70 Z1095 70),(R u7 Z1965 7),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z396 65),(R Z4112 u100 100),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1307,(R (R Z2323 u105 105) u125 125),Z3415⟩,⟨(R u70 Z667 70),(R u32 Z1482 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3733⟩,⟨Z905,Z1694,(R (R Z2800 u114 114) u126 126),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4016,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),Z2011,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z457,Z4155,Z457,Z457⟩,(R u32 (R u27 Z1376 27) 32),(R u48 Z2345 48),Z3509⟩,⟨(R u7 Z704 7),Z1513,(R Z2646 u123 123),Z3789⟩,⟨(R Z976 u52 52),(R Z1768 u43 43),Z2819,Z3931⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4042,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1178 32),(R (R (R Z2164 u105 105) u108 108) u122 122),(R (R Z3263 u123 123) u125 125)⟩,⟨Z548,(R u32 Z1393 32),(R u107 Z2420 107),Z3570⟩,⟨(R u1 Z798 1),(R u27 Z1547 27),(R Z2725 u61 61),Z3833⟩,⟨Z1013,Z1880,Z2843,Z3948⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4078 u100 100),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1234 57),(R u48 (R u44 Z2240 44) 48),Z3339⟩,⟨Z616,(R Z1454 u61 61),(R u57 (R u50 Z2490 50) 57),Z3620⟩,⟨(R u50 Z849 50),(R (R u32 Z1612 32) u64 64),(R u50 Z2754 50),Z3877⟩,⟨(R Z1053 u69 69),(R u6 Z1924 6),(R Z2882 u52 52),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4004,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1102 70),(R u7 Z1976 7),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z411 65),Z4119,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1319 u122 122),(R (R Z2327 u105 105) u125 125),Z3434⟩,⟨(R u70 Z674 70),Z1487,(R (R Z2615 u52 52) u59 59),Z3756⟩,⟨Z921,(R u50 Z1705 50),Z2806,Z3911⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4023,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1146 71),(R (R Z2059 u100 100) u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z468,Z4159,Z468,Z468⟩,(R u32 (R u27 Z1380 27) 32),(R (R Z2376 u112 112) u126 126),Z3517⟩,⟨(R u71 Z726 71),(R (R Z1533 u96 96) u126 126),Z2691,Z3806⟩,⟨Z982,(R u107 Z1789 107),Z2824,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4046 u126 126),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1193,(R (R Z2168 u105 105) u122 122),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R Z577 u108 108),Z1421,(R u107 Z2425 107),Z3577⟩,⟨Z814,(R u27 Z1553 27),Z2733,Z3858⟩,⟨(R Z1027 u5 5),Z1886,Z2847,(R Z3956 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4085,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1252 121),(R u44 (R Z2247 u43 43) 44),Z3375⟩,⟨(R Z627 u69 69),Z1460,(R u57 Z2499 57),Z3641⟩,⟨(R u50 Z860 50),(R u1 Z1647 1),(R u50 Z2759 50),Z3881⟩,⟨(R u6 Z1065 6),(R u70 Z1938 70),Z2886,Z3978⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
