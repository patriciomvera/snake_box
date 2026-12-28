import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s2475635 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14362312790) (lf 286739) (lf 286739)) (lf 0xea05702b01560a2) (lf 0x6e83641aa0c5) (lf 3162383)) (node (lf 401425) (lf 12416508055) (lf 2883664) (lf 3359063)) (node (lf 50031738724379) (lf 4228358177) (lf 8389500973) (lf 3408255)) (node (lf 3422871587) (lf 0x75833c19a0cb) (lf 0x2000f107703b01a00b0) (lf 11274616849))) (node (node (node (lf 303109) (lf 0x7c03c00f0070) (lf 303109) (lf 303109)) (lf 12685025453) (lf 0x6c835c18e097) (lf 3162395)) (node (lf 10403111059) (lf 16711622825) (lf 0xb201b0088024) (lf 3539297)) (node (lf 0xda05d027813809b) (lf 13624729795) (lf 69826572574799) (lf 14227767301)) (node (lf 1368103) (lf 13758980293) (lf 0x8003e41b00b8) (lf 16644186232))) (node (node (lf 11342651529) (lf 11745452199) (lf 16711884953) (lf 3359035)) (node (lf 47830433718291) (lf 0x5f82ec15609b) (lf 0x7c83a41ce0a9) (lf 3285391)) (node (lf 14832345237) (lf 13893165251) (lf 0x7f83c41de0cf) (lf 17046683653)) (node (lf 31339370061861) (lf 14027448523) (lf 0x8083fc1be0bf) (lf 0x5d02a0074028))) (node (node (lf 647185) (lf 0x7882c415a0a9) (lf 0x6e836c1aa0cd) (lf 3227975)) (node (lf 18143619768341) (lf 1564735) (lf 16040943787) (lf 3424633)) (node (lf 12819095703) (lf 15638077637) (lf 0x17003881b80d8050) (lf 14630469639)) (node (lf 0x1d00b805802a414c088) (lf 16174948559) (lf 3326211) (lf 0x7c02e80f003a)))) (node (node (node (node (lf 1335429) (lf 0x7803680e005a) (lf 1335429) (lf 1335429)) (lf 3288703013) (lf 0x6e03601aa094) (lf 3293455)) (node (lf 1450129) (lf 12349390998) (lf 23622975520) (lf 3490135)) (node (lf 0x23405a00f0070036012) (lf 0x28003e01e00e0060020) (lf 0x7803b41d40cc) (lf 3539327)) (node (lf 1351843) (lf 0x75836c19e0cb) (lf 24830951474) (lf 14227767313))) (node (node (node (lf 1351813) (lf 0x7f03e00fc078) (lf 1351813) (lf 1351813)) (lf 15906349229) (lf 0x6c035c18c096) (lf 3326245)) (node (lf 46731190509587) (lf 16711622809) (lf 0xb3019c08c026) (lf 3457381)) (node (lf 4093878299) (lf 46734412128323) (lf 61030076833839) (lf 14630469637)) (node (lf 0x24c02e014009c044006) (lf 14832771277) (lf 0xbe01f40d803c) (lf 17046839422))) (node (node (lf 630801) (lf 16040452263) (lf 0xad016c0a401a) (lf 3350935)) (node (lf 87421443301523) (lf 0x5e02ec15409a) (lf 16175145129) (lf 3408241)) (node (lf 2214846491) (lf 15503909063) (lf 0x7f83bc1d60af) (lf 1105937)) (node (lf 0x25003801800a404c008) (lf 13893198023) (lf 0x8003fc1bc0be) (lf 0x7302a00cc028))) (node (node (lf 1433745) (lf 3959840803) (lf 0x6e836819809c) (lf 3244363)) (node (lf 0x23003800c8058028008) (lf 8523341871) (lf 7584194667) (lf 3539321)) (node (lf 2214846493) (lf 0xd80680318188088) (lf 0x17003881b00a0030) (lf 15704342535)) (node (lf 58827831894059) (lf 6107603027) (lf 3482023) (lf 0x6d03500b4054)))) (node (node (node (node (lf 1597575) (lf 0x7803980e0066) (lf 1597575) (lf 1597575)) (lf 7315234853) (lf 1761367) (lf 3277077)) (node (lf 1812111379) (lf 3825541145) (lf 1925315) (lf 3490139)) (node (lf 0x6d8274136093) (lf 0x14001f00e0060020) (lf 1957999) (lf 1089553)) (node (lf 1351717) (lf 1679437) (lf 25233924152) (lf 14630920282))) (node (node (lf 188423) (lf 3288719399) (lf 0x7c83641ae0d5) (lf 3457321)) (node (lf 10537312403) (lf 33539064487963) (lf 16040911047) (lf 3424615)) (node (lf 0x23803c0100074034014) (lf 14295802051) (lf 0x5b80fc07003781a809c02e) (lf 15704342533)) (node (lf 15503532199) (lf 0x1d80dc06803341940c4) (lf 0xbe01f40d803c) (lf 0x6b02600ac018))) (node (node (lf 1417361) (lf 3288719401) (lf 0x6f83741b609b) (lf 3506497)) (node (lf 0x6b827c132097) (lf 4094124061) (lf 61030211084363) (lf 3539313)) (node (lf 4228112411) (lf 14027382981) (lf 0x1fc0f007783a81cc0ae) (lf 11274616839)) (node (lf 0x5c82c41520a5) (lf 16040714439) (lf 17249059056) (lf 11275305000))) (node (node (lf 1695879) (lf 12684927125) (lf 0x6f836c1ae09f) (lf 3211601)) (node (lf 0x5c826412e089) (lf 12819325087) (lf 7315742765) (lf 3391869)) (node (lf 270365) (lf 0xe806c0340188088) (lf 0x8083c41da0e9) (lf 16643981319)) (node (lf 0x5d82bc15a0ab) (lf 5839151171) (lf 3211529) (lf 0x7c03500f0054)))) (node (node (node (node (lf 0xc2051024810c084) (lf 0x7803a80e006a) (lf 0xc2051024810c084) (lf 0xc2051024810c084)) (lf 11611234469) (lf 0xab015c08c016) (lf 3375385)) (node (lf 5570224147) (lf 1515689) (lf 23891640388) (lf 3440993)) (node (lf 0x6d82ec13e09b) (lf 5033746499) (lf 62129856929839) (lf 11274616837)) (node (lf 11342749859) (lf 5436448837) (lf 0x8083e41b20b9) (lf 15704662122))) (node (node (lf 1237127) (lf 7449600047) (lf 0x7c83641ae099) (lf 3457327)) (node (lf 14295441557) (lf 0x27403e01e00ec05401a) (lf 0xee074039c18c0a6) (lf 3441003)) (node (lf 10805813397) (lf 56630687883331) (lf 0x7883bc1d60af) (lf 16643981317)) (node (lf 0x1cc0ae054029c144086) (lf 7449747535) (lf 25636626494) (lf 0x7802600e0018))) (node (node (lf 1679533) (lf 7583703081) (lf 0x6f03701b609a) (lf 3227973)) (node (lf 14429642899) (lf 0x27807c01e80e805801c) (lf 0x16a03701ac09402a) (lf 3506547)) (node (lf 14966595743) (lf 14027382921) (lf 0x1fc0ef075039819c0ae) (lf 14227767303)) (node (lf 0x7482e41620a9) (lf 7583965263) (lf 3195139) (lf 0x6d02e80b403a))) (node (node (lf 0xce0570278120086) (lf 12617810068) (lf 0x7f837c1ae09f) (lf 3391829)) (node (lf 0x1b00b804c8258128088) (lf 17114325167) (lf 7584194637) (lf 3506557)) (node (lf 1335331) (lf 58829979607107) (lf 0x8083c41d20d1) (lf 17046683655)) (node (lf 0x5d82bc1560a3) (lf 0xaa01540a4014) (lf 3244301) (lf 0x7303580cc056))))) (node (node (node (node (node (lf 548899) (lf 0x7f03580fc056) (lf 548899) (lf 548899)) (lf 1417261) (lf 0x6e83641aa095) (lf 3211535)) (node (lf 663569) (lf 12819161239) (lf 2883616) (lf 3408215)) (node (lf 50031738740763) (lf 4228325409) (lf 0x5b00f807003681a809802c) (lf 3441023)) (node (lf 3422904355) (lf 0x6d83341960c3) (lf 0x2000f107703a01a00b0) (lf 11275477032))) (node (node (node (lf 565253) (lf 16107143280) (lf 565253) (lf 565253)) (lf 15906250925) (lf 0x6f835c18e097) (lf 3277083)) (node (lf 84672462880915) (lf 16711622809) (lf 1892455) (lf 3375461)) (node (lf 1286173) (lf 1630403) (lf 69826572574767) (lf 14228168788)) (node (lf 56627600613411) (lf 14832738507) (lf 0x7c83a01b00b8) (lf 1015825))) (node (node (lf 0x150098048022410c084) (lf 12819226795) (lf 0xf806c83581a8098) (lf 3391803)) (node (lf 47830836387863) (lf 0x5f02f01760aa) (lf 15638257833) (lf 3309935)) (node (lf 14832607389) (lf 14430036163) (lf 0x7f83c41de0af) (lf 17046741118)) (node (lf 26940786647049) (lf 14027448519) (lf 0x7f83bc1be0bf) (lf 0x6a02a00a8028))) (node (node (lf 647199) (lf 0xb105702b0150090) (lf 0x6e836c1aa09d) (lf 3342663)) (node (lf 31337759301653) (lf 4228341807) (lf 15772246187) (lf 3449251)) (node (lf 14966579351) (lf 15638143173) (lf 0x17003881b80d8030) (lf 14630838362)) (node (lf 0x1d00b805802a4148088) (lf 16174948557) (lf 3350935) (lf 12483264570)))) (node (node (node (node (lf 1597573) (lf 0x7c03680f005a) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 0x6c0354188094) (lf 3326223)) (node (lf 1712273) (lf 0x5f02e014c096) (lf 1925351) (lf 3359067)) (node (lf 87421711769747) (lf 0x14001f00f0070030) (lf 0x7803b41d40ac) (lf 1105925)) (node (lf 11476983971) (lf 0x75836c1960c3) (lf 2039929) (lf 14228267092))) (node (node (node (lf 1613957) (lf 17046683772) (lf 1613957) (lf 1613957)) (lf 0x1d80bc05802b41540a4) (lf 0xde06c035c18c096) (lf 3211559)) (node (lf 46731190542357) (lf 0x7c82e4152099) (lf 0x166037019c08c026) (lf 3539301)) (node (lf 2214830101) (lf 5704818755) (lf 69826438291535) (lf 14630821978)) (node (lf 11342766243) (lf 14832738501) (lf 25502392380) (lf 92369177608216))) (node (node (lf 630829) (lf 16040583343) (lf 0xad016c09401a) (lf 3408193)) (node (lf 10268893331) (lf 0x5f02ec15409a) (lf 16712016041) (lf 3441009)) (node (lf 2214846487) (lf 0x6b833c18e0c3) (lf 0x7f83bc1ce0cf) (lf 1187975)) (node (lf 0x25003801800a4048008) (lf 14966972619) (lf 0x7f83b81bc0be) (lf 0x7502a00d4028))) (node (node (lf 1695889) (lf 3959840787) (lf 0x6e835019809c) (lf 3293515)) (node (lf 0x230038010006402c008) (lf 8523341855) (lf 68727060930667) (lf 3187075)) (node (lf 2214846489) (lf 0xe80680318188088) (lf 0x8083c41de0ed) (lf 15704580202)) (node (lf 58827831861283) (lf 5704933443) (lf 3514795) (lf 0x7303500cc054)))) (node (node (node (node (lf 1335443) (lf 0x7c03980f0066) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 0xab015c0a4046) (lf 3227927)) (node (lf 3422724115) (lf 8120639529) (lf 1925283) (lf 3318163)) (node (lf 0x6d82ec13a09b) (lf 0x14001e00e0060020) (lf 62129856929895) (lf 1187973)) (node (lf 2751766563) (lf 5436448843) (lf 25233924152) (lf 15435874321))) (node (node (lf 319495) (lf 7449485359) (lf 0x6c835c1aa099) (lf 3195179)) (node (lf 0x6a827412a093) (lf 34638576115755) (lf 16040911015) (lf 3457383)) (node (lf 10537361557) (lf 14295867589) (lf 0x7883bc1d60e7) (lf 15704563818)) (node (lf 11745419427) (lf 1695823) (lf 2089087) (lf 0x6d02600b4018))) (node (node (lf 1679505) (lf 7583703087) (lf 0x6e836c19609b) (lf 3522881)) (node (lf 14429659287) (lf 8389107771) (lf 0x16a03701b00d604a) (lf 3359091)) (node (lf 4228112407) (lf 14564253893) (lf 0x1e00ef075039819c0ae) (lf 11275395112)) (node (lf 97318121808009) (lf 16040845519) (lf 17249009904) (lf 0x7f02a00fc028))) (node (node (lf 1433759) (lf 12617973924) (lf 0x7f837c1b60cf) (lf 3260753)) (node (lf 0x1700a004c8258128088) (lf 17114325179) (lf 68726792478797) (lf 3416479)) (node (lf 270361) (lf 1663051) (lf 0x7883b41d20d1) (lf 16644104312)) (node (lf 0x7582bc15a0ab) (lf 5839151123) (lf 3227913) (lf 14228095060)))) (node (node (node (node (lf 1089541) (lf 0x7c03a80f006a) (lf 1089541) (lf 1089541)) (lf 12684992683) (lf 0x15602b814808c016) (lf 3408153)) (node (lf 3422773267) (lf 1515673) (lf 23891640356) (lf 3473761)) (node (lf 0x6d82ec136093) (lf 13356277955) (lf 69826572574823) (lf 11275378728)) (node (lf 11611185315) (lf 7315529805) (lf 0x7c83a41b20b9) (lf 16107044881))) (node (node (lf 1368199) (lf 0x4b80dc03e01800bc054026) (lf 16711885013) (lf 3309873)) (node (lf 14295474325) (lf 0x27403c01d80c805401a) (lf 0x7c83c41d20e7) (lf 3457387)) (node (lf 12684894365) (lf 56630687948871) (lf 0x7f83c41de0e7) (lf 16644087928)) (node (lf 1384489) (lf 5302214727) (lf 0xbf01fc0dc03e) (lf 0x7c02600f0018))) (node (node (lf 0xcc0560270120084) (lf 0x4c00e003101700b0050010) (lf 0xde06e036c19409a) (lf 3342661)) (node (lf 14429708439) (lf 12685107373) (lf 15906726091) (lf 3252619)) (node (lf 10671579287) (lf 15638143175) (lf 1974385) (lf 14228185172)) (node (lf 0x1700b00548298148088) (lf 7583965261) (lf 3219847) (lf 0x7302e80cc03a))) (node (node (lf 1187857) (lf 0x5e02e0148094) (lf 0xdf06d035819c09e) (lf 3424597)) (node (lf 0x1b00b8050026412c088) (lf 17114325151) (lf 7584194605) (lf 3539325)) (node (lf 2617548835) (lf 0x29405a0270130096042) (lf 0x8083c41d20b1) (lf 17046757502)) (node (lf 0x7582ec15e0ab) (lf 0x15402a8148088014) (lf 3260685) (lf 0x7503580d4056))))) (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7303680cc05a) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 3288703019) (lf 0x6e835418a095) (lf 3244303)) (node (lf 1187977) (lf 12752191654) (lf 23622975520) (lf 3424599)) (node (lf 50031738707987) (lf 4094107681) (lf 0x7883b41d60cd) (lf 3473791)) (node (lf 11208532131) (lf 0x75836c19a0cb) (lf 0x2000f107603a01a00b0) (lf 12482723857))) (node (node (node (lf 1122437) (lf 0x7f03c00fc070) (lf 1122437) (lf 1122437)) (lf 12684992677) (lf 0x6f03601ae0c6) (lf 3440925)) (node (lf 1220629) (lf 12416524441) (lf 0xb301b80ce046) (lf 3391845)) (node (lf 2214830107) (lf 1663171) (lf 69826438324327) (lf 14362001413)) (node (lf 56628003282983) (lf 15906480331) (lf 0x10007c83a01b00b8) (lf 1187964))) (node (node (lf 237585) (lf 16040452267) (lf 1794139) (lf 3277117)) (node (lf 0x22c01e00c005c024006) (lf 0x5f02f017609a) (lf 16712081641) (lf 3342703)) (node (lf 0x1b80bc0500274134094) (lf 14430101703) (lf 0x7f83bc1d60e7) (lf 139271)) (node (lf 0x25003801800a404c024) (lf 14966989007) (lf 0x8003fc1dc0de) (lf 0x6b02a00ac028))) (node (node (lf 0x21c04e0170078020006) (lf 0xf005882b8158090) (lf 0x6e83681a80cc) (lf 3162443)) (node (lf 0x46007002000c8058028008) (lf 4228341791) (lf 0xee07603ac1940aa) (lf 3473785)) (node (lf 14966841503) (lf 15637979273) (lf 0x2e007103701b00a0030) (lf 15435874311)) (node (lf 1400875) (lf 0xf00688338198090) (lf 3416479) (lf 0x7f02e80fc03a)))) (node (node (node (node (lf 1204359) (lf 14630748250) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 0x6e0354188094) (lf 3178773)) (node (lf 1204243) (lf 12752044182) (lf 1892547) (lf 3391835)) (node (lf 0x6d827c13a09b) (lf 0x14001f00f0070020) (lf 0x7683a81980ac) (lf 1089543)) (node (lf 1368227) (lf 0xda06703301960c2) (lf 3080313) (lf 14362484822))) (node (node (lf 1105927) (lf 1433647) (lf 0x6f035c18c096) (lf 3408169)) (node (lf 0x22801c00c0054024004) (lf 1531963) (lf 15638257863) (lf 3359079)) (node (lf 4093911069) (lf 5704884293) (lf 69826438291503) (lf 15435874309)) (node (lf 11745435815) (lf 15906480325) (lf 0xbe01f40d803c) (lf 0x5d0260074018))) (node (node (lf 0x21804c0160070020004) (lf 0x1dc0be05802bc1540a6) (lf 0x15a02d814809401a) (lf 3440961)) (node (lf 0x6b826412e093) (lf 1548349) (lf 0xf807803a41cc0a8) (lf 3457393)) (node (lf 4228128799) (lf 0x73835c19e0c7) (lf 0x7f83bc1ce0af) (lf 10200743943)) (node (lf 97318121824421) (lf 16040714443) (lf 0x8083fc1f20f1) (lf 0x7802a00e0028))) (node (node (lf 1302663) (lf 0x13201d00cc044012) (lf 0x6f836c1ae0cf) (lf 3342667)) (node (lf 0x2300380100064028008) (lf 0x27c07e01f80e805c01e) (lf 8389501035) (lf 3219847)) (node (lf 270367) (lf 0xe806c0318188088) (lf 0x8083c41de0e9) (lf 16107044871)) (node (lf 0x25403a01700b0056022) (lf 5704933395) (lf 3547567) (lf 0x7503500d4054)))) (node (node (node (node (lf 1597587) (lf 15436054630) (lf 1597587) (lf 1597587)) (lf 0x4b00d803c01800b4054024) (lf 0xab015c0a4016) (lf 3277079)) (node (lf 1812127763) (lf 8120639513) (lf 0x7503981840a2) (lf 3375457)) (node (lf 0x5d827c136093) (lf 4765294659) (lf 69826572574827) (lf 10200743941)) (node (lf 3020234789) (lf 5167996997) (lf 25233924152) (lf 15436226662))) (node (node (lf 581639) (lf 4228243495) (lf 16711885015) (lf 3244331)) (node (lf 14295408787) (lf 0x27403e01e00ec06402a) (lf 15503777959) (lf 3359083)) (node (lf 12684861595) (lf 0xd40660314184084) (lf 0x7f83c41de0eb) (lf 16107044869)) (node (lf 15503515811) (lf 5436465227) (lf 25636626542) (lf 0x7302600cc018))) (node (node (lf 1417373) (lf 3288703017) (lf 0x6f836c19609b) (lf 3178821)) (node (lf 10671546515) (lf 8389107757) (lf 0x16a03701b00d602a) (lf 3391859)) (node (lf 10805829783) (lf 15637995717) (lf 0x1fc0f007783a819c0ae) (lf 12482723847)) (node (lf 0x7482e41520a5) (lf 0x1dc0de068033c1940c6) (lf 3162371) (lf 0x6a02e80a803a))) (node (node (lf 1695903) (lf 12617973908) (lf 0x7f837c1b609f) (lf 3342673)) (node (lf 0x1b00a004c8258128088) (lf 0x7f82fc1760af) (lf 68726792478765) (lf 3441021)) (node (lf 88521290514576) (lf 58829979623499) (lf 0x8083c41da0d1) (lf 1015815)) (node (lf 0x5d82b41560a3) (lf 1744981) (lf 3178765) (lf 0x7f03500fc054)))) (node (node (node (node (lf 73733) (lf 15704490090) (lf 73733) (lf 73733)) (lf 15906218155) (lf 0x6f83641ae0c7) (lf 3424537)) (node (lf 10134659219) (lf 2039993) (lf 23891312676) (lf 3490145)) (node (lf 0xba04f0270136092) (lf 13624713411) (lf 62129856897103) (lf 12482723845)) (node (lf 11611218085) (lf 7315497029) (lf 0x8003e41d00d8) (lf 16107315312))) (node (node (lf 1630343) (lf 11879702699) (lf 14564368537) (lf 3227955)) (node (lf 0x1a809c04c0254124084) (lf 0x5f82f41760ab) (lf 16175145191) (lf 3342701)) (node (lf 14832378013) (lf 0x28c056027011c084006) (lf 0x7883bc1ce0cf) (lf 1015813)) (node (lf 26940786663461) (lf 7449731147) (lf 0x8083fc1de0df) (lf 10201563160))) (node (node (lf 253969) (lf 0x7882c415e0ad) (lf 0x6e036c19409a) (lf 3162439)) (node (lf 0x1ac09e04c025c124086) (lf 12685107357) (lf 15906726059) (lf 3375481)) (node (lf 12819095707) (lf 15637995657) (lf 62129856946257) (lf 14362001415)) (node (lf 0x1d00b805802a414c0a4) (lf 0x2a00700288138098010) (lf 3227907) (lf 0x7502e80d403a))) (node (node (lf 139273) (lf 12819308711) (lf 0xfe06f836819c09e) (lf 3473749)) (node (lf 0x1b00b80500264128088) (lf 0xfe05f82e815c09e) (lf 68727060930605) (lf 3359103)) (node (lf 2885984291) (lf 0x29406a0270130096042) (lf 0x2000f107703b01d00d0) (lf 10200743953)) (node (lf 0x7582ec1560a3) (lf 0x15402a8148088014) (lf 3293453) (lf 0x7803580e0056))))) (node (node (node (node (node (lf 1204357) (lf 0x7503680d405a) (lf 1204357) (lf 1204357)) (lf 3020251173) (lf 0x6e03601aa0c4) (lf 3260687)) (node (lf 1319057) (lf 12752191638) (lf 23622975520) (lf 3473751)) (node (lf 0x23403a00f0070036012) (lf 4094042145) (lf 0x7883b41d60ad) (lf 3506559)) (node (lf 11476967587) (lf 0x6d833c1960c3) (lf 679987) (lf 12483436602))) (node (node (node (lf 1220741) (lf 16644014200) (lf 1220741) (lf 1220741)) (lf 15906218149) (lf 0x6f03601ae096) (lf 3309861)) (node (lf 46730922074131) (lf 16711622825) (lf 0xb301b80ce026) (lf 3424613)) (node (lf 1946378261) (lf 1613893) (lf 61030076833871) (lf 14362386518)) (node (lf 56628003266595) (lf 14027432133) (lf 25502392428) (lf 17046683665))) (node (node (lf 368657) (lf 12819226791) (lf 0xad016c0a404a) (lf 3277119)) (node (lf 0x22c05600f005c024006) (lf 0xbe05e02ec15409a) (lf 0x7c83c41d20a9) (lf 3375473)) (node (lf 1302559) (lf 15503843527) (lf 0x7f83bc1d60cf) (lf 1187847)) (node (lf 0x2500380148098048008) (lf 16040730831) (lf 0x8003fc1dc0be) (lf 0x6d02a00b4028))) (node (node (lf 1302673) (lf 0xf005882b8150090) (lf 0x6e83681a809c) (lf 3195211)) (node (lf 0x230038010006402c014) (lf 8523341883) (lf 1941613) (lf 3506553)) (node (lf 1318945) (lf 0xe806c034018c0c4) (lf 0x17003881b80a0030) (lf 15436144742)) (node (lf 58827831877675) (lf 5839167571) (lf 3449251) (lf 0x6b03500ac054)))) (node (node (node (node (lf 1335431) (lf 0x7503980d4066) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 0xdc06c0354188094) (lf 3227925)) (node (lf 1543675923) (lf 1515577) (lf 1892515) (lf 3440987)) (node (lf 0x5d8274136093) (lf 0x14001f00f0060020) (lf 0x7803b41980ac) (lf 1187845)) (node (lf 1400995) (lf 0xea06703301960c2) (lf 25233924152) (lf 14630469649))) (node (node (lf 73735) (lf 3288719403) (lf 14564384981) (lf 3424553)) (node (lf 10268876947) (lf 33539064487979) (lf 15638257831) (lf 3408231)) (node (lf 4093878293) (lf 0x2880540260114084004) (lf 0x5b80e006f035019809c02e) (lf 15436128358)) (node (lf 0x7382bc1520a7) (lf 15906611405) (lf 0xbe01f40d803c) (lf 0x6a02600a8018))) (node (node (lf 1286289) (lf 1450033) (lf 0x6f83741b60cb) (lf 3473729)) (node (lf 10671562903) (lf 4094124077) (lf 1925227) (lf 3482023)) (node (lf 2080595991) (lf 0x1cc0d6067031c184086) (lf 0x1fc0f007783a81cc0ce) (lf 10201653272)) (node (lf 0x7482e41520a7) (lf 14966972615) (lf 17249059064) (lf 0x7c02a00f0028))) (node (node (lf 1433735) (lf 12685090965) (lf 0x7f837c1b60d7) (lf 3178833)) (node (lf 0x6c826412e095) (lf 12819325103) (lf 7315742797) (lf 3375485)) (node (lf 2214830105) (lf 0xe806c034018c088) (lf 0x8083c41de0d1) (lf 16107233392)) (node (lf 96218878664867) (lf 6107619411) (lf 3383707) (lf 0x7803500e0054)))) (node (node (node (node (lf 1597603) (lf 0x7f03980fc066) (lf 1597603) (lf 1597603)) (lf 11879686315) (lf 0x15602b814808c016) (lf 3326231)) (node (lf 3422740499) (lf 66524279021593) (lf 7315431461) (lf 3408225)) (node (lf 0x6d827c136093) (lf 5033730115) (lf 62129856929871) (lf 10201636888)) (node (lf 0x24802c0140094044004) (lf 7315497035) (lf 0x8083e41d20b9) (lf 15704342545))) (node (node (lf 1122439) (lf 7449468967) (lf 14564384921) (lf 3457325)) (node (lf 10537345173) (lf 0x27403e01e00ec06401a) (lf 0x77839c18e0a7) (lf 3391851)) (node (lf 14832345243) (lf 1630279) (lf 0x7883bc1d60cf) (lf 16107217008)) (node (lf 15503581351) (lf 5436465223) (lf 0xbf01fc0dc03e) (lf 0x7502600d4018))) (node (node (lf 1679517) (lf 7583703085) (lf 0x6f03701b60ca) (lf 3195205)) (node (lf 0x6b827c12e093) (lf 8389107741) (lf 0x2d406e03601ac09402a) (lf 3424627)) (node (lf 12819112095) (lf 14564335815) (lf 0x1fc0f0077839819c0ae) (lf 12483354682)) (node (lf 0x5c82c4152089) (lf 1712209) (lf 3187075) (lf 0x6b02e80ac03a))) (node (node (lf 1695919) (lf 12349374612) (lf 0x7f837c1ae0cf) (lf 3375445)) (node (lf 0x1b00b8050026412c094) (lf 0x7f82fc17609f) (lf 8389533805) (lf 3473789)) (node (lf 88521290481808) (lf 58829979639883) (lf 0x8083c41da0b1) (lf 1106044)) (node (lf 0x7582ec15a0ab) (lf 0xaa01540a4044) (lf 3195149) (lf 0x6d03580b4056)))) (node (node (node (node (lf 172037) (lf 0x7f03a80fc06a) (lf 172037) (lf 172037)) (lf 11879686309) (lf 0x6f83641ae097) (lf 3490073)) (node (lf 10403094675) (lf 12416524441) (lf 0xb201b0088024) (lf 3514795)) (node (lf 0xda04f0270136092) (lf 1614019) (lf 62129856897071) (lf 12483338298)) (node (lf 0xac0540294144084) (lf 14027432139) (lf 0x8003e41d00b8) (lf 16643981329))) (node (node (lf 0x210018008002400c004) (lf 12819243183) (lf 0x7c83641aa099) (lf 3277107)) (node (lf 1237015) (lf 0x5f82f417609b) (lf 16712016103) (lf 3162479)) (node (lf 12684861589) (lf 0x28c066027011c084006) (lf 0x7883bc1ce0af) (lf 1089660)) (node (lf 31338833174565) (lf 7449731143) (lf 0x8083fc1de0bf) (lf 0x7f02600fc018))) (node (node (lf 385041) (lf 0x7882c415e0a9) (lf 0x6f036c19409a) (lf 3211591)) (node (lf 1253401) (lf 0x5e82e815809c) (lf 16040943819) (lf 3408249)) (node (lf 14966579355) (lf 14564335813) (lf 62129856716849) (lf 14362402902)) (node (lf 0x1d00b80548298148088) (lf 14027448525) (lf 3260675) (lf 0x7802e80e003a))) (node (node (lf 270353) (lf 12819308695) (lf 0xfe06f835819c09e) (lf 3490133)) (node (lf 1269787) (lf 4228358201) (lf 8389501005) (lf 3383707)) (node (lf 3422855203) (lf 0x6d833c19a0cb) (lf 0x1e20ee07603a01a00b0) (lf 10201735192)) (node (lf 0xba05702b01560a2) (lf 0xaa0154088014) (lf 3326221) (lf 0x7c03580f0056))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12a2416c0b90815 0x1bfc36e482f866e 0x20c62c4858f0da6 0x169c419c5e70de9) (w 0x20de3018064906b 0x1942ec86ed0c05 0xd242124839800a 0x20f623984569077)) (q (w 0x1bac337483f8712 0x17bc36e858c9083 0x210642086009087 0x17d2422c1910935) (w 0x1402685d50dd6 0x12442498018908f 0x17562ea80049093 0x17da425c513094d))) (q (q (w 0x180c2edc04d0bb6 0x180e2f786768bef 0x10541fc884d8d02 0x21462f486a8909f) (w 0x172a429c11b08b1 0xfe242ac2f708f2 0x1b3c3594857814a 0x1a9437986de90b3)) (q (w 0x2176247801890b7 0x1e242fc5cd0b89 0x1bfc35a48618496 0x134a431c6ef0d6b) (w 0x13a426a486589da 0x15341e8807890cf 0x21861e8886090d3 0x21ae33286eb0ca9)))) (q (q (q (w 0x109a0f6c22f03d9 0x2d4204486d8862 0x21c637f86ac90df 0x10a2439c29d0511) (w 0xfa41fd4875885e 0x21e619d841290ef 0x1b6c330487b87de 0x21f637187028cc3)) (q (w 0xd2443a487f8d0a 0x12f429d84b89103 0x17bc36e85949107 0x19062f78640910b) (w 0x1272443c6cf0dc9 0x222636f85e50d4a 0x222e01180210b26 0x1b72446c46f0859))) (q (q (w 0x2246252888f90e2 0x1b74449c6ff0df9 0x225e15385a2912b 0x19f244cc6f30cf1) (w 0x19fa354c6a90d9e 0xa64144489b8bd6 0x227e44a8590913b 0x1794450c6df0b21)) (q (w 0x221c31846798cf2 0x8c00f8876910f 0x228e37986f090ef 0x16542d588a58dbe) (w 0x22a629d85c6914f 0x22ae236838908bd 0x16aa2f4c5e90c61 0xa74143463185a6))))) (q (q (q (q (w 0x7c1f383fa915b 0x1b1c2b148af8046 0x16d2458c6fd0bde 0x16e21dfc413077e) (w 0x126a44ac591112a 0x132c44b48b389ee 0x1b84371864c916b 0x18863758620916f)) (q (w 0x16da45cc5e70dc1 0x1a7c30f48bb90fa 0x164407686e7117b 0x230637986a4917f) (w 0x164244fc89f0b69 0x187c461c5eb0dce 0x23161dc85b48c3f 0x1292463c29d0b41))) (q (q (w 0x12ec2ce48c9866e 0x180e30186fc9197 0x19fc2d585eb0df1 0x19fe2f386988bd7) (w 0x1e2466c435118d 0x224c34a48cf848e 0x234e0d8889c91a3 0x22fe00f801d117d)) (q (w 0x16dc421c8430df9 0x5cc14a88be91ab 0x235e2a585c4917f 0x129a46cc2f30589) (w 0x146c25248db8a36 0x237e419867a91bb 0x1c822f5c5eb115d 0x17ae2f588e18876)))) (q (q (q (w 0x1272471c4cb0b3d 0x1a8a472c0230042 0x1b8c31748e79126 0x14ae29585b48c5f) (w 0x168a474c11b0595 0x13dc2d348eb853a 0x179c34c848291db 0x5cc076861d11df)) (q (w 0x1e2478c01f003a 0x10a421383cf02ca 0x1c644568873035a 0x10d4387870b0522) (w 0x23c639280bf11e2 0x1c72479c11b08bd 0x1d04179873d05a6 0x22b4170830d0b72))) (q (q (w 0x193430c85ef0dfa 0x7c076861d0bce 0x112247ac173003a 0x2fc47a48f787de) (w 0x22d4148871891eb 0x19dc45788e091f3 0x1d042dc86fd0bde 0x17aa470c2e105e6)) (q (w 0x1cf4470871d05a6 0x16e22f5c8f9115a 0x17ac47a48e185c2 0x121a2f5c8f1017e) (w 0x182a2afc3110abe 0x109a2f1c0650bc6 0x7c1ff460b885e 0x22fc39c48f18046)))))) (q (q (q (q (q (w 0x1b0432345eb8bd6 0x11042d146478c0e 0x11042d048bf8552 0x1a0637f868091eb) (w 0x1a12426c84d0825 0x21fc20946858dc6 0x23ee29a885e91f3 0x1bba47ec4390b45)) (q (w 0x24062d388ff9126 0x1682481c8af0e49 0x226436f49058552 0x24262768730920f) (w 0x16e2485c8b90b19 0x1b7c2c6490d9086 0x1632488c5e5121f 0xd24214491390b6))) (q (q (w 0x109c1ab842c922b 0x246629f8582922f 0x78248dc3ab0669 0xe8419a491d8362) (w 0x1bac332491f863a 0xde41ba88468ccb 0x11242238101020a 0x1b0a490c1e703d6)) (q (w 0x19429786090d26 0x248e48886f08c13 0x249e27589258b4e 0x1264494c8350d4d) (w 0x226e44d83f89257 0x226c373492d8df2 0x24be27685a69137 0x1b7c498c5e50de2)))) (q (q (q (w 0x175c2ea49338b1a 0x175e48984988bab 0x13249ac8350dc1 0x5cc07349378bea) (w 0x24ee0d084a69273 0x1e64378892f0f49 0x13541cb837a927b 0x17dc032493f89b2)) (q (w 0xc4a4a0c1710bef 0x1bb42ec494382e6 0x2516170828c8bb3 0x9ca4a3c4e90931) (w 0x13b42d44949859a 0x253605282769297 0x12624a7c4ed0f49 0x16524a8c4ef065a))) (q (q (w 0x5bc2414953851e 0x255e14d827692ab 0x16524acc3f10ba9 0x1494253495b852e) (w 0x2446488893c92bb 0x1a9a4afc29d04e5 0x212c3ca48339066 0x68426384c10f3a)) (q (w 0x22404281db03c6 0x258e419894a92c3 0x2596488829d0f41 0x3b24b3c19104ed) (w 0x70c18449698522 0xb840b9829101da 0x2fc13982cd050e 0x2940c882911272))))) (q (q (q (q (w 0x1dfa184c78312ce 0x6444b083090882 0x16be46f85ae8613 0x24443d089650611) (w 0x179430d864b0d5e 0xfe2184c799127a 0x1ea22d7c3e70b5e 0x1a9c24d461b8b6a)) (q (w 0x16d246fc6f50bce 0x17b432949398a2a 0x4c00a84948bdb 0x24f614a85928ca7) (w 0x16e24b0c1730619 0xe3c22f496585ce 0x164447786e092cf 0xa544b5c17311df))) (q (q (w 0x25be4a7879892db 0x1b7c2f286a50935 0xf9c41846a58b22 0x25ce489849a92e3) (w 0x224042828f1239 0x25de0b5848692eb 0x1e944bcc9290935 0xf9c1fc497b8612)) (q (w 0x25fe153859e92fb 0x24724b7c96f12f5 0x25ee04480850542 0xfda4c0c5110949) (w 0x14442bf498387ce 0x14c02885b50a1a 0x158a4c2c08b0112 0x230c344498784b2)))) (q (q (q (w 0x213a4c4c4151187 0x3f2427c0a507ce 0x19c3a580dd0536 0x120a4c5c087010a) (w 0x263e34b898d82e6 0x25f24c8c2590391 0xb342d5484d909a 0x19fe33f86e09327)) (q (w 0xa3c14a80fb0efd 0x21724cac087010a 0x21763a58713091a 0x1c4c1a7833506d5) (w 0x214035874b00a6 0xa742cf49978116 0x17bc36985889333 0x14c027846a8da7))) (q (q (w 0x267606980fa9337 0x1ac22c9c89b0b25 0x267e381889b8dc6 0x16324d0c4350b45) (w 0x139c24c467f8cfe 0x179c38185b49347 0x146c2da45e78d62 0x269e1628786934b)) (q (w 0x26a626284350b39 0x120a4d5c8430b69 0x2e407e49ad8602 0x3ea4d8c77f135f) (w 0xa543bf80d30866 0x26ce0438085051e 0x26024dac0b504f1 0x25b43bf4981866e))))))) (q (q (q (q (q (q (w 0x12642ae8480936f 0x26ee28984a49373 0x13c029846f08d1 0x26fe15180fa937b) (w 0x27062f286f111d9 0x16ac4e1c8a30d2d 0x22b24e3c483138b 0x272e17089c9817e)) (q (w 0x168c2d084c50ba1 0x273e218829d139b 0x26aa4e8c9bd1336 0x26cc2c749d38a36) (w 0x23b437885e50dbe 0x1e944e887a11336 0x275e49a858e93ab 0x139c4ecc5cf0b01))) (q (q (w 0x1bc42da85a70a22 0x1b7c2f785e50dfa 0x22c04489db8dba 0x26f43d289d10f52) (w 0x16d24dec9d50f3a 0x23fc2d549d591fe 0x1e844de858c93bb 0xb4c4d349bd93a2)) (q (w 0x23b24d3c5ab059a 0x274637e85ef0dde 0x24d2438c8710ddd 0x27862c789df89ee) (w 0x26f4035806708fd 0x179437885a693c7 0x1e6429a858093cb 0x27a621d859c93cf)))) (q (q (q (w 0x27ae29a89330f31 0x24d62c684e71269 0x27ac04580890b02 0x13144f449eb8f4a) (w 0x278c4cd89eb0f42 0x2e44c9827493d3 0x163436f85e50de2 0xa6c3d2896d0efe)) (q (w 0x1e844b6877f1336 0x27a64f189e90b9a 0x269e2f286f1134d 0x1e944f488ed0f39) (w 0x32c05c898a93d7 0x262e14a89950efe 0x2656029804f08d1 0x16443bf843d1315))) (q (q (w 0x1b7c4de899b12da 0x262e4f586f10bca 0x5cc3bf843b1209 0x1bc42f286970906) (w 0x23b44c587a11336 0x24163d289e90f3a 0x1dfc21d82a9135d 0x21c042848302e6)) (q (w 0x26bc4d38696935f 0x170423d84510f4a 0x26f40358067120a 0x266c4c587a113c6) (w 0x262e2708200920b 0x138442480a10595 0xa7414284b30aa6 0x1d2c38985cd115a))))) (q (q (q (q (w 0xa124d3c06b00d2 0x1b7c4a987951276 0x1bc42f785e50d5a 0x174c29d85ab0dde) (w 0x172c28889a70f42 0x17963d282cd120a 0x1c4c42e88490aa5 0x17be03580690e96)) (q (w 0x16c249dc4f70931 0x46c2f748a5914a 0x47c009898a8bdf 0x172c16182c50bde) (w 0x1a40338051009e 0x13522f7c5e5120a 0x63c100495390c6 0x262e161806900a2))) (q (q (w 0x262c4d3c5350b95 0x17962f289050bde 0x17be00a811b12cd 0x17924c5c92f0f31) (w 0x13ac2d345e585e6 0x1a7634f869c937b 0xa5e14b89750f05 0x120a4bac5251355)) (q (w 0xc0c2ca48d191a2 0x12224d5c4830b72 0x1acc25249e382e6 0x27a620986870d9e) (w 0x1632448c8910b19 0x181403249df93be 0x163448383f68c0b 0x1b3636786cc920f)))) (q (q (q (w 0x16da4f5c2e10509 0x12fc2d149ed8a22 0x27c625f859c93df 0x9643bf82ab0f05) (w 0xa3c186830b02e6 0x16d443e86d693e7 0x1b34327487d8b12 0x1ab644286ac93eb)) (q (w 0xdbc1b88331069d 0x22c042874b00d6 0x27de42c8686910b 0x212425285130f31) (w 0x1d2c06c83490f2a 0x109421383370e26 0x163437286cf0d66 0x36442e49f9920a))) (q (q (w 0x27ee4828349085a 0xa3c17081730abd 0x10dc144828d0efe 0x108425484a50342) (w 0x2442210c795066e 0x108421680d91092 0x193434c87130e96 0x1b3c35986e10dc6)) (q (w 0x27e44fd858d0dca 0x122c3cc4421920a 0x138e27182ca8d67 0x244631885e50f0d) (w 0x1b7c37986f10b8a 0x24143d289f98b1a 0x27ec29a898a93f7 0x163436f86f30de2)))))) (q (q (q (q (q (w 0x262e3d284210f3a 0x120a4fdc58b0b9d 0x13b43cc49fd825a 0x22427385810a66) (w 0x138416145338116 0x16dc17086310f0e 0xb342c085590a22 0x169c2d584e70a66)) (q (w 0x1bcc37186f10e06 0x1ac2c886df0dc2 0x1e74045808900d2 0x262c3d487a50842) (w 0x11aa210c98b13f6 0x108402780531366 0x14ce217883a8843 0x273a210c4210f19))) (q (q (w 0xc8c4b3483b8b66 0x231c2f2811d1092 0x1c4c3a5806b00a6 0x1e842128067009e) (w 0x26543c689050842 0x21b406c883b0f52 0x13c029846b0862 0x1e3421087a1120a)) (q (w 0x1876371861c8843 0x25e241dc6e30d4d 0x253e3cc894f0612 0x13ac3d489011271) (w 0x250a4bcc7a50f3a 0xa8c3c1877f04b2 0x1bc4379864b12f6 0x17943c382d30b5a)))) (q (q (q (w 0x13ac2d1828f12f2 0x1e644b787a50f3a 0x17344c287a892f3 0x1bfc34a89ae92f7) (w 0x25e4235897b0dfa 0x25bc02780530b3a 0x1bf63548498809f 0x1b22027c4bf009d)) (q (w 0x25ee2b0897993ca 0xfdc41ac8350cf5 0x19ee371867a930b 0x1ea2027c48b009d) (w 0x262e288851b0b8a 0x1e924cac43b1335 0xc9c49d49af91da 0x21419b83689367))) (q (q (w 0x1bc44d749cf8116 0x1e5425286af0de6 0xc9c49549af809e 0x265427b89af139e) (w 0x24443d449af8f4a 0x1e544d7898b0a36 0x27ee3d28905009e 0x12a24ffc2590ad1)) (q (w 0x27414489cf0342 0x27cc4d988490816 0x1bcc35386b10c96 0x27ec37a86f10dc6) (w 0x172c3c382e105a6 0x262c3cc87a90bca 0x26bc28885130a36 0x2414389874b132a))))) (q (q (q (q (w 0x266c3d2804f0f2a 0x104426288848bcb 0x1e744cd804f0842 0x13e4cd843b0bca) (w 0xa32210c0e112f9 0x1b0430a45e585e6 0x1a9e03280c50c0e 0x14bc2fa86eb0d7d)) (q (w 0x13fc4628239009a 0x4b410984f709da 0x120424185b50b72 0x1a6438185ab0b4e) (w 0x1b8437986e30de2 0x1ec387858d0dbe 0x17d63d2804f0f42 0x1e84482853b13f1))) (q (q (w 0x17d43d487a5009e 0x174c2e245f58f2a 0x1e9449287a08d7f 0x17d43ce86e189ee) (w 0xe3a2fac7a5009e 0x1bac30046f1863a 0x1e1e3b980788c03 0x212617d84790b91)) (q (w 0x22162a182f50b8d 0x25fa467c03b119d 0x1b542c44905898e 0x262e16987dc8dab) (w 0x9dc139813f0179 0x16762e6859c827f 0x109a4cac16505f9 0x266e09c817502b2)))) (q (q (q (w 0x3ec1aec35d0851 0x3ee15180d31336 0x1ac24cdc2450401 0x27f42d546b19176) (w 0xa1245dc6f50d32 0x1bac32e49af8362 0x142402c850a8cbb 0x142e45186c88a13)) (q (w 0x1fa2375c5630b52 0x13dc37549b387de 0x27ce23785ca939f 0xb0a4fcc4eb0fd9) (w 0x210403249fb83fa 0x14942da484187ba 0x280e2a285ca9403 0xb0a502c2190585))) (q (q (w 0x1040794a078316 0x132c22085a481e7 0x195e37686568b4b 0x1962504c1fb0585) (w 0x176400246598db6 0x191e32380648bb3 0x282e49c88ff1379 0x104a506c4eb0b51)) (q (w 0x1a4c2fe4a0f87de 0x87410045fd809a 0x180630080649423 0x284e282850700b5) (w 0xb1250ac3ef0fcd 0x1bcc35b4a1782be 0x286602080fc8d6f 0x1aea452c8a50b21)))))))) (q (q (q (q (q (q (q (w 0xe241ea46bb8d9e 0x28761c484569437 0x1bc248fc02b123d 0xa40cf43a18742) (w 0xcd60158334833f 0x5d20dcc03b0371 0x2241324175810e 0x37601c80dc84cb)) (q (w 0x7b2378c03d10c1 0xdc02141ed840a 0x5de04381768087 0x98a133c08904cd) (w 0x9c05e42638112 0xf9604583e4817b 0x246a1a7c03d069d 0x7c056402b8056))) (q (q (w 0xf7604183dc815b 0xcba01fc01d007d 0xd419f432f8046 0xcf601a833c867f) (w 0x3120d4c0330351 0xc406340c58062 0x65e0108196818f 0x21a212dc08104b5)) (q (w 0xaac2d24861807a 0x16962ee80048557 0x122eec5df0009 0x17ec02640058bc2) (w 0x17862fc804c8bbf 0x192026c5ff0099 0x189409840658c0e 0x85631b82148263)))) (q (q (q (w 0x9b211dc6390475 0x18fc13645f98c7a 0x17ee36b858884db 0x8522c4c6d90b11) (w 0x1b3c11d42158d9e 0x17fe34f86888477 0x1a2a303c69f0d21 0x1bcc32146258dfe)) (q (w 0x18e6379868c8c6f 0x17ea31ec6f30da9 0x1bb431945fb8dc6 0x18fe37686668c67) (w 0x183a2f9c6db0be5 0x1b6c309460f8db6 0x169636d85a48c27 0x19ca2fcc6db0bf1))) (q (q (w 0x1b042ee46438d82 0x177e36085de8bbb 0x19aa032c6c100c9 0x192430b46678d26) (w 0x18a632486288c2f 0x132002c6490009 0xe400c404d8c92 0x1c603880188073)) (q (w 0x62324c70b0031 0xdc00c402d805a 0xee01d8018806f 0x6201ec03d0031) (w 0x1bc00c406d80da 0x19ae3a4801880df 0x62339c74b0031 0x1d5c00c46898ec6))))) (q (q (q (q (w 0x1a363a980188d17 0x62348c7670031 0x1dac00c46938e9e 0x1b063bd80188d3f) (w 0x62367c7730031 0x1d6c00c46d58eee 0x1b663af80188daf 0x1e200cc76f0031)) (q (w 0x3c03c400d801a 0x460088078801f 0xfe03e802f007d 0x1922021c0250085) (w 0x1c34016401b8036 0x960128036805b 0x19ca01bc7110cd5 0x1cac34440798e26))) (q (q (w 0x19ae38f868a8c93 0x1a42339c71b0d19 0x1c5c34946898e5e 0x1a36399869e8d17) (w 0x1b3a348c7430d81 0x1cfc36a46938e76 0x1b0639186d68d3f 0x62367c7270db1)) (q (w 0x65424d40198e6e 0x5cc14883128dab 0x1b6621d89ee8daf 0x9d436dc225033d) (w 0x1bb605a86e384ee 0x1bb2379c0570239 0x36414346ed8026 0x102c0a084068dff)))) (q (q (q (w 0x1c2c23484068e17 0x1c4608e845c8e1b 0x372389c18904e5 0x1b423f471782c6) (w 0x9c13b471b80e2 0x1cc23f40278052 0x1c7e1e985570053 0x1c8e27b84ed1031)) (q (w 0x472393c4ed0931 0x144c269472b82be 0x1cce276881e8e5f 0xf3c1a747378932) (w 0xf401c84288e77 0x1ac033847c8e7f 0xd7c1b1857e8e87 0xf6c1ec85f68e93))) (q (q (w 0xf141e7836e8e97 0x7ce0f984e48e9f 0x19a23a9c3ef0829 0xcb41fb47578b4a) (w 0xcfc00286628eb7 0x1b523afc0350776 0x13c410a476389e2 0x2540928106842b)) (q (w 0x248426a47678296 0x19223b5c6250d6a 0x1e44008800d001e 0x1dbe15188f48c93) (w 0x1dce041807f090d 0x211a3bbc43b13e1 0x2fc143477b820a 0x9540f382148f23)))))) (q (q (q (q (q (w 0x167a10ac195059e 0x38424148698976 0x21f6292887c91eb 0x120248dc5ed0e11) (w 0x96436b49f18d3a 0x288632e8654943f 0xc2a511c0d3050d 0x180432a4a2584b2)) (q (w 0x68c41c4a2782d6 0x34c2134a29834a 0x28b628989869457 0x140e281804d0d79) (w 0x1af617382931129 0x28be1f583ed0ba9 0xe82518c3b506f9 0xf6c2b04a338796))) (q (q (w 0x3401d4a3589f2 0x5c42414a378022 0x28ee0b6830c9473 0x120251ec3e70829) (w 0xca41fb4a3f918a 0x8dc0e2432987d6 0x2040e542338466 0x145440d4a4180fa)) (q (w 0x34c21b89149487 0x29161f38802922b 0x18142d28329126d 0xfb42ec43298c02) (w 0x2a42ec4a4787d6 0xfdc196832b126e 0x180441b8a470b26 0x23e647c852a8153)))) (q (q (q (w 0x120a524c4391455 0x25420a4a4b829a 0x17ac0744a4d87e6 0x204a00ec01f003a) (w 0xfcc20a40e98a4a 0x1a7424145eb811e 0x3c3494a4f8df2 0x294e007867294a3)) (q (w 0x19b402687450009 0x4f407e474586fa 0x2586169896094ab 0x51252bc8a30c61) (w 0xb9c4b040b38166 0x296e28086d494b3 0x117252ec1b30509 0x4042244a5f82be))) (q (q (w 0x297e52f845694c3 0x26fa531c6250d29 0x27ba4dfc0d30872 0xf9c20949ef8882) (w 0x1d2e041874a94cb 0x1022533c3f10825 0x10bc2034a698866 0xb8c172883894d7)) (q (w 0x29be0d184a694db 0x29c614881730621 0x1a744be88f51479 0x1c0c383867b0d0a) (w 0x19ec2108a3c94e7 0x70418744218d0a 0x6fc18541c1861a 0x29de1488a5894eb))))) (q (q (q (q (w 0x19d253cc4bb0b45 0x14542db4a7b809a 0xd4018841694fb 0x2a0629185b694ff) (w 0x2a0e04180810acd 0x24e2542c6cd0ac1 0x111a543c94711ce 0x2622544c6ef0c4a)) (q (w 0xfa4224498987ce 0x2a3619384069517 0x2a3e00780110071 0x2a46246848f0d19) (w 0x1092549c4f712f1 0x189c0cb4a958862 0x27442da4a978bfa 0xa7414249d18a36))) (q (q (w 0x2a6e17d80dc9533 0xb0a54ec395065d 0x2a3424c4a9f85e6 0xb1410d82ca951b) (w 0x2a8e18d834e9543 0x2a9619c833b1071 0x12a2553c4c506e1 0x9e24fbc41713ee)) (q (w 0x1542864aa9859a 0x2e413a4aab80ae 0x140416a85b0955b 0x2ac61e5845c955f) (w 0x62559c6d30ddd 0xcac4234ab589ee 0x132c2d14ab7865a 0x2aee34e898c9573)))) (q (q (q (w 0x5540ba4abd8df2 0x24f20aac0fd01f2 0x5cc186864d1172 0x2b0616985a8957f) (w 0x109a561c16d0905 0x4bc4be4ac5886e 0xc34095897c958f 0xe644c14ac9958e)) (q (w 0xc44096830a9597 0x2b3e36986dc959b 0xb12568c4750b91 0x248c2d54ad39326) (w 0xdea56bc2cd15ab 0x13b44524ad9862e 0x2b6e27f85a6914b 0xb22322c5df0c89))) (q (q (w 0xbd41654add8402 0x7ec1654adf83f6 0x2b8e29a85d295c3 0xb0a0d7c1af0971) (w 0xfa41fc4ae585ea 0x2aa655485aa95cf 0x192a574c2990509 0x91c0dc4aeb9146)) (q (w 0x2bbe17985ca95db 0x2bc62e5856d0b91 0x16e2132c23f04c9 0x11cc2e54af3829a) (w 0xf9c20b4af58a8e 0x2bde17585f6882f 0xdaa57cc2f30b8d 0xf5c1b54afb897e))))))) (q (q (q (q (q (q (w 0x2bfe29285b695fb 0x62580c6851479 0x36c1464b0393a2 0x2b4e4518ad2960b) (w 0x1a4a583c2d70b55 0x25b43454b098d7a 0xa74349829b1617 0x2c0048007004e)) (q (w 0x9540ca81c4800f 0x2e0618a3c8013 0x372013c64705d9 0x36c143425582b6) (w 0x191e0c9884685db 0x8cc2534b0d832a 0x8342ed4233834a 0x7165148837038a))) (q (q (w 0x191e24d86d50c8d 0x2c3432382330389 0x8ce1f28368838b 0x9d413c82a7033d) (w 0x2c3e538868a9453 0x472588c21903fd 0xa5455f4b13826a 0x1c218873e957f)) (q (w 0x2c5e21e80f4962b 0x1022567cacf0b19 0x2a143724b198176 0x50c09b82c6950b) (w 0x230e4618412858f 0x4fa02dc00700b5 0x1c509413f800e 0xf6003803c9427)))) (q (q (q (w 0xea39fc0070e7d 0x1c038403b800e 0xe6003803880e3 0x1c6a036c00700d9) (w 0x1c037471b800e 0x28de0038a3680df 0xc4a003c007151d 0xc545334a8f859a)) (q (w 0x2c6e12b85f694cf 0x3c008800d0d15 0x2ac422c4b1d8efe 0x8c01084a09563) (w 0x41c134863c963f 0x19430286230b4a 0x54404881270472 0x111c54585b9077a))) (q (q (w 0x50c02d40658c72 0x10c42034151875e 0xb6c16e805a8863 0xa1a591c2731643) (w 0x134a592c28915da 0xc8c1a74b2789d2 0x2cae05c84089653 0x13fc2968a4b0bed)) (q (w 0x16d429585b90a02 0x224c34e88bb0b4e 0x1b7437388b91146 0x1ec387858d0dbe) (w 0xf742434a4b8e8e 0x19d4596c83715e6 0x1e92597c04d0bb6 0xa5c4d84b319496))))) (q (q (q (q (w 0x21e0438085051e 0x17643ce8521106d 0x127427381930afe 0xa340d887830932) (w 0x1444170823902a6 0xfc405f85b50b72 0x1a04209841907e6 0x1b7c36e88c11126)) (q (w 0xc9c19a80870b22 0xdbc1b883370636 0x21403d870f00a6 0x1e543a3808b0112) (w 0x24e435940879662 0x1e5425e879d0f2a 0x21c2c686dd1126 0x139c2bf40879662))) (q (q (w 0x9b62ee826c852f 0x1a0a18dc4a30be9 0x13b44f345f59182 0x1ace045808909ce) (w 0x26c636488a31379 0x1e924f3c11b08b9 0xc7c19a4b3189ee 0x2cd60c889489667)) (q (w 0x2304451849b0b62 0x2bc50f877e966f 0xcac32386e305ae 0x1d1c03d870f0932) (w 0x16c259cc08d0f06 0x2ce442886f71292 0x1e642498079033e 0x12944ff851307b6)))) (q (q (q (w 0x2cdc32586af0d92 0xc8c3c187950f4a 0x165c26584ad066e 0x214028837106d2) (w 0xfd459988c70116 0x1e72256cb3100a6 0xfd459984ad154e 0x12b6045808500a6)) (q (w 0x124c28685590afd 0x14403580b500f2 0x1024045808900d2 0xc7c26288c70b9a) (w 0x13c256878b080e 0x2d442e464b80a6 0x1e2c204864b10bb 0x1e0a325c04f095a))) (q (q (w 0x23043648987116a 0x13a428987a50e4e 0x1e2c20383270f32 0x1e743ca804f095a) (w 0x2d403c464b8c96 0x102432589498926 0x12b43c58407063e 0x1e2c204885d009e)) (q (w 0x10d4027c04f095a 0x13c245896e895b 0x166c59b898e8c97 0x166e02784410efe) (w 0x1dfe4cb832306d5 0x14c21d8b330b36 0x13dc027808b010a 0x12b6256864b0f4a)))))) (q (q (q (q (q (w 0x2ccc21a84c50efd 0x13c045808500a6 0x10ec32584ad0f3a 0x226c252404f809e) (w 0x166e2758984895b 0x2242bf85bd0b09 0x13dc2eb45bd8116 0x192e02787a1064e)) (q (w 0x126427689490f31 0x163436f88c10eff 0x1e742de83630812 0x1e840298b330c96) (w 0x192e18f8327009e 0x103242ec4f71255 0x13c370492b816a 0x252633883dc8dc3))) (q (q (w 0x111c1ce85db076a 0xfa42d388bb120e 0x228c45c807b0e1e 0x1a7424086df0c72) (w 0x13c3d0858d0dce 0x261653d83dc92df 0x25f456588790256 0x1924237878d07ce)) (q (w 0x296c240848312de 0x230444c86810d3a 0x163436f86dd0dce 0x1a4033870f00d6) (w 0x4ae02787a100f6 0x1e2c203843d136d 0x1e5426487830256 0x1b843ce85bd097a)))) (q (q (q (w 0x4ae02787a10c96 0x4ac02789350f41 0x296c0a683288257 0x16e4241852d0346) (w 0x129425487830a56 0x2164449869d1176 0xcdc26488c11132 0x1b9436e86e71172)) (q (w 0x16341b483710dbe 0x1c3c029878b1666 0x1d1c045808500f6 0x1e4046804f0f42) (w 0x27443ce84910926 0x15fa03dc48b0f2a 0x21d426d84df06aa 0x102404f809d08ba))) (q (q (w 0x2243a1807b080e 0x1e84043878d0116 0x12442498079009e 0x4ac3d489d10f3a) (w 0x1e8203dc48b0f2a 0x1ec3cc804f1266 0x16344ed879c80f7 0x22c044879513a2)) (q (w 0x13c3d0812b0f52 0xc242768972810f 0x1ec043848b0f32 0x192203dc04f0f42) (w 0x2d422c878b15ce 0x19c03580a5013e 0x15fa033c07b00d2 0x139c264836b1302))))) (q (q (q (q (w 0x21445989730f3a 0x1b7c460808b0112 0x1e842c686e510b2 0x6445544069809e) (w 0x226403388a300d2 0x13c3d0858d0dbe 0x1a40cf8aa880d3 0x228c02880531666)) (q (w 0x163436f889900ce 0x13c3d0848b0f2a 0x146248849300f2 0x15fc28885350c35) (w 0xd8c27384f70f3a 0x14420683270932 0x1e4045808900ce 0x226446084910926))) (q (q (w 0x163436e88930dbe 0x14e02787a1129e 0x1e62033c60f0159 0x1a62d384ed00a2) (w 0x228402984091146 0x126a035c04f0f42 0x1e6441d807989da 0x6442d580510dea)) (q (w 0xa3c13a8277059a 0x146029840900d6 0xfd448586f500d1 0x142034c04f0f42) (w 0x101c18f83270efe 0x244c02980690f16 0x1aca028c04f0f42 0x14427b879d1222)))) (q (q (q (w 0x1a608d82c880a7 0x1b7c45180530b4d 0x1e84525858d0f52 0x14418d8795009e) (w 0x146444858c809f 0x14e14681cf050d 0xc2a027c04f0f49 0x364216406b841a)) (q (w 0x9dc04e813e80f7 0x21e2748972810b 0x16da044c38b08ad 0xefa045c2e90a5a) (w 0x1052095c6811126 0xf9c48341a38186 0x13f412b8562839f 0xc261298b1a841b))) (q (q (w 0x16e418dc1530829 0xefe21d88b48653 0x13f62658435112d 0x24da2decb010e05) (w 0xa4c2c7461b89f6 0x192e0c2819e8c93 0x13b44a58b350935 0x1b8617585b88d67)) (q (w 0x96a387c29b050d 0xb542ed420b8416 0x1d0e1cd848884b7 0x25ca3a3c9dd0b6d) (w 0x8d4253477f8322 0x2a6211ac52d0b6e 0xb3413a478385c2 0x5ee0bd849a8f17))))))))) (q (q (q (q (q (q (q (q (w 0x238a3c6c2cd11b1 0x13142ce4795854e 0x1e760d582848f33 0x67a16cc64505b1) (w 0x4c5924645830e 0xa223d0c13f010a 0x16e23d2c0d30536 0xbcc14247a990fe)) (q (w 0x225e44c89829113 0x2002450c16d1281 0x28da471c7f3147a 0x13c4674911801e) (w 0x9560508254919f 0x3c00680110d11 0xf0c1b84935809e 0x122c54843c386da))) (q (q (w 0x253e0c38b109283 0x1d7a4b7c3171539 0xd4552475f8632 0x265e0108b0c9303) (w 0x1196232805708cd 0x119e2a780770aa1 0x153e027813300b5 0x24422a8c29312d5)) (q (w 0x36c2134911809e 0x26de124891092d7 0xcd24edc1610de1 0x27761b6836f074e) (w 0x3c008800d0d3d 0x15242e34a37809e 0x11dc2a385c49497 0x292e17c8a4a94f7)))) (q (q (q (w 0xa84165818b0371 0x4e402080f89523 0xa1207cc17502ee 0xeac2354a9d835a) (w 0x247c22f8457026e 0xf041cf83e4954b 0x4dc1d4846a954f 0x2aa6553845f08ae)) (q (w 0x2c060d0824f03b9 0x1e027800d000d 0x13c2e489db0b89 0x2c36050811c93b7) (w 0x11aa588c4f70fbd 0x4dc08e4b1b80aa 0x169a598c45f08ae 0x2cd61f38ab39566))) (q (q (w 0x182259bc3a3071d 0x16d42238239077a 0xef644986250b72 0xdea304c8ff12c9) (w 0x18fc52381ed14c2 0x8bc3a588370c66 0xcac0be820707b2 0x254424d85610ac6)) (q (w 0x1bd441d84ed10ba 0x219437786250d9a 0x24bc37b86bb10ce 0x8be12d8836840f) (w 0x144412dc9d5125d 0x1d1609387448c67 0x23fe02781d70085 0x4bc19d85011309))))) (q (q (q (q (w 0x169c2d58481065a 0x1a744c1897d0826 0x1c1c33d86851146 0x291e1f387030e02) (w 0x28a530cabd0b4d 0x35c0364b3982c2 0x2cf62a085c49677 0x1d5a52bca570dbd)) (q (w 0x57422c475783d6 0x2d061a28424967f 0x2c325a1c165167d 0x15342e54b0d82b6) (w 0x2d1e00a80dc968b 0xe325a4c0d90519 0x9d25a5c3c90642 0x90c0ff4b4d8282))) (q (q (w 0x171c5a8c493169f 0x13925a9c53509ca 0x443354b5196a2 0x2d56027800f001a) (w 0x1ac628d86b111b5 0x16ee2dd899f094d 0x2c3250bc165142d 0x223422b8b57826e)) (q (w 0x2d6e1e68b5988be 0x294e027801114a5 0xdac1b384410085 0x26125aec04f097e) (w 0x2b025afc4811472 0x9ea52cca5915d6 0xb7a5b0c229044e 0x2d961128b638286)))) (q (q (q (w 0x2c825b3caad04ee 0x295c2c74b21809e 0x171c4db828c96d3 0x11cc23a878696d7) (w 0x445284787809e 0x89c13c4a51809e 0x123c246869296db 0xa6c05c8b6696df)) (q (w 0x4f609e840896cf 0x10cc2054b718172 0x118c230805a96e7 0xa7c4ce4b75809e) (w 0x3c01e84b8933b 0x13c488800d0022 0x2de61a384b896ef 0x16a5bdc4bd0a7a))) (q (q (w 0x13c378405b809e 0x10e02780428de3 0x284a430c04f10c1 0x13c07d4a13809e) (w 0x46027801081f7 0x3a006c04f0019 0x13c591400f809e 0x13e02781509647)) (q (w 0x54629b85390019 0x1aa5a7c2c1169d 0x13b44a9406b8426 0x23b43fe4b7d9296) (w 0x2e061ba85f696ff 0x29c25c1c54d0b8d 0x23442dc4b8584b2 0x2e1e21d879891a3)))))) (q (q (q (q (q (w 0x115c089838500b5 0x15c41154b8988b2 0x14241154b8b8af6 0x47c1c48b8b04ce) (w 0x2e3603b807500b6 0x22e4449869d1355 0x26ae37a86ef0df2 0xbfe17f830511a1)) (q (w 0x224c34e89ad0b71 0xbfc2c886dd0dce 0xa2217fc9ab0b56 0x150400348d18362) (w 0x15fa4d5c8850b8e 0xa125c7c53904be 0x67a5c8c1b705f2 0x4fc5c9c0bd00aa))) (q (q (w 0x123c2468038827f 0x2e5e14c8a9c972b 0x1c17c89b70b95 0x2e662e985c8936f) (w 0x31a5cdc2d10e95 0x3c367408f811e 0x1baa063c011001a 0xa644d74b9d84b2)) (q (w 0x36c25b842c973f 0x88c13144b788f2 0x1a42111c5830afa 0x2e522c1c00d0022) (w 0x22064408ba181b2 0x2c12330c6610bc1 0x2d245ca4b0585f6 0x11dc0064ba3851a)))) (q (q (q (w 0x152c5bc4ba580f6 0xbec06a828c96f3 0x1ec23c8ba4974f 0x2ea62618b78974b) (w 0x3be20680ef080d 0x2eae17c82fb0021 0x2d025d6c1ad0519 0x18840834b41885e)) (q (w 0x2ec601d828c975f 0x2d225d9c2f916d5 0x2e8a5a4c00d036e 0x86c1004ba3836e) (w 0x285e0af82cb142e 0x4825dac91f06d5 0xa4c5124bb7826a 0x1dee080877a944b))) (q (q (w 0x2caa5b9c0b916e5 0x4143af44338866 0x2ee613586d28ebf 0x260c1fb83e90fed) (w 0x14dc29c80069777 0x2ac41d0845c977b 0x2f0627b8972977f 0x129a2c1c00f0b05)) (q (w 0x129a5e1c1a50a52 0x56c16546ad8d5a 0xf342e24bc582c2 0x2f1e2e9847308ae) (w 0x1aae5c285ed0d55 0x6242e284cb1719 0x44c22b837f079a 0x4c55882c1057e))))) (q (q (q (q (w 0x1fea5c6c473178e 0x1cda5e3c7fd128e 0x19f444988510b72 0x2a1c40e467d8cee) (w 0x2f2543c8231056 0x4c1398279054a 0xafc24784cd0312 0xcd448f805708ba)) (q (w 0x29f44144bc9802e 0x224c372858d1036 0x126253ec6a310a2 0x20945e5c5b911ce) (w 0x16345218562979b 0x1c0c38288b90d9a 0x93c53e87370b72 0x29f42504a438456))) (q (q (w 0x1c8c1708a430322 0x2a1c1708723179a 0xc9c249833300b6 0xafc08982c1171a) (w 0xf52250cbc91562 0x1fc2233c49308ce 0x1fd22cdc81b0b36 0x166c4104a439306)) (q (w 0x2f2c52188028b37 0x2a1c39182e10cfa 0xd5425f846708da 0xcd448f83a70926) (w 0x12845c68017064e 0x1dc133822a88cf 0xa9c139467d8312 0xccc33e805a9487)))) (q (q (q (w 0xafc08982c10996 0x119e25084671562 0x20a2250c26313b1 0x3a440d467d80a2) (w 0x216e42d873681d3 0x29f6414882b0b1a 0x209c57f88e70e4d 0x209a473c81b1026)) (q (w 0x1634543c81b0e4e 0x22e41938493171b 0xb842dc87031076 0x124c19382f314fa) (w 0x116a233c467098a 0x15c08e82fd08e6 0x5c0098335123e 0x2f26233807700ea))) (q (q (w 0x2f2e3eb83e70fa9 0x2f363f783e70ff9 0x12625e7c9471039 0x2f3c4114bd18e46) (w 0x2f464608bd1179f 0x4cc5e9c3630811 0x4c5588bd5823a 0x119e5e4846700ea)) (q (w 0xbf2558c1330239 0x2f5e03a8bc980ee 0x2f6617d82f9001d 0x116a388c0130e21) (w 0x1c4422dc16502ba 0x16e42c788288e23 0x1a8c42888930dca 0x239e47388288d47))))))) (q (q (q (q (q (q (w 0x96428982d3139d 0x205c3f2881f104a 0x1c425edc7d31056 0x5c19a891f00ae) (w 0x2f7632487d28e23 0x208a42dc82b10b6 0x2f7e391881d09d2 0x5945f0c2ef001d)) (q (w 0x1c44233891f08ae 0xbd417b800e8e23 0x4c5ea8bbe97c7 0x2f5624980730e22) (w 0x276611f824b13b1 0x168248dc91b14ed 0x3a53bc27f0ba2 0x2f562338b4317aa))) (q (q (w 0x1c4a5f2c3631655 0x66c11547138b2e 0x8fc121833300b6 0x3c5df82bf0226) (w 0x2f5423387111686 0x16416f44678926 0x1cdc415471180ae 0x2f564e888208e6f)) (q (w 0x1dc53b841f08fd 0x1c8c2d4441f80e6 0x13142e085ce97cf 0x8fc12583610b02) (w 0x1ffc1f3859a97d3 0x1b7a2cdc7f1104e 0x166c5f5c58d17a2 0x2b025f6c3270b37)))) (q (q (q (w 0xc7c0374bef8dee 0x2fb425f865317e3 0xc7c01c4bed88de 0x11741aa84290142) (w 0x115c23f8363123e 0x2fb40398077123e 0x2ac25f6c91f08ae 0x2fa45f64bf3813e)) (q (w 0x2fa648f846708ae 0x206c5f6c92f104d 0x1c0445c88a30b1a 0x2fd653e85b90e06) (w 0x4400686f30669 0x247c41e86f388ba 0x2fa448f845b05fa 0x22e42c78a8697d3))) (q (q (w 0x1a8c39b85b90e06 0xb841938bf48d47 0x1602543c2f30e6f 0x12fc24a4bf584c6) (w 0x2fa42338a87063e 0x2fa65f98bd2950f 0x2fde5438bbf02ba 0x20525fcc2a504e9)) (q (w 0x25925fdc81d0a4a 0x364037491b9236 0x21d61aa833110ea 0x21cc59580b501b9) (w 0xc740384bfd8812 0x2c5438d4bff8742 0x115c1798737063e 0x119c5df811b17fe))))) (q (q (q (q (w 0x3f2543ca8717ee 0x1c5258ac0f504fe 0x13ac3fd401d803a 0x1f6c28d87de97ef) (w 0x2f341f38bf69803 0x341e589e6979b 0x214c5ff84568797 0x1a4c486869097ef)) (q (w 0x92c0f98b509807 0x1bce48f86f2980b 0xf4c599805916a1 0x116c60286f308ae) (w 0x2f544094c07923e 0x21ba5eac829104e 0x301c18f806f06c6 0x1162437c467150e))) (q (q (w 0x2cac5874be997d2 0x1604264824f0ce6 0x17b424c84f70032 0x163436f86e91182) (w 0x1a4a587c011001a 0xd841b18b0f17fa 0xc9c5f485c30b82 0xf4003888d05c2)) (q (w 0x20fc008800d119e 0x2a1c6038b4310de 0x2d0c41f8a3708ce 0x29425fec86f150e) (w 0x2ff417e4c07921a 0x32437c86f1686 0xb0422e4a1d943a 0x12fc2ab4bfd89ca)))) (q (q (q (w 0x1c46018557898a 0x2ff42e183d30022 0x116c4f3845717e2 0x2a1c23382e1123e) (w 0x2e2c00c445b90de 0x2a3424e84f70322 0x2e2e179886e951b 0x14442ab88d514a1)) (q (w 0x1a44037807105c2 0x2f944ad868a91ab 0x2c3c54688510dca 0x13142648a510ce6) (w 0x122c49a89d10032 0x28dc5c5869111aa 0x7dc15f836306c2 0x2e2422c806f00e2))) (q (q (w 0xb84193808910a6 0x2d0c4378a8708ce 0xbbc437468b88b6 0x1a440388c0691ab) (w 0x644e8893492b7 0x1a7c4ad84c5097e 0xb8419880710d22 0x1a2c46a83cb08ce)) (q (w 0x2e2c22d8b4310de 0x119e590827888b7 0x1a2e09b815d0239 0x1fcc40081cf104d) (w 0x1a2e345845e90df 0x235648f802b002a 0x2cca4adcbc908fd 0x2082543c45b0756)))))) (q (q (q (q (q (w 0x174a546c82710ba 0x171432984bf097a 0x92c1d0845f023a 0x2a1c231807700e6) (w 0xe8422f4b0f88b6 0x1a2a599c07502ba 0x2d0e59983a1001a 0x228c2d58abf0f79)) (q (w 0x1c9a55fc58d0dbe 0x209c2768bef10a2 0xb3455f87e11036 0x63c0c4857b0456) (w 0x12f42a084950b8a 0xf34329868a957f 0x2c5455f86bf0a96 0x2a3255fc2e102ea))) (q (q (w 0x3744394b8997d6 0x2c5424a8653031a 0x2d0c55f84bf02ea 0xd941aa8425161e) (w 0x10042028463064e 0x2a1c599845b16ea 0x5418e868a957f 0x2e2218ec45b157e)) (q (w 0x2c3e11f8abf8b02 0x3434684ed0bad 0x1e1c58ac011001e 0x5945878b43946e) (w 0x170e23985c30b82 0x1314587c85d0031 0x440068a37001e 0x11cc1b085c305f2)))) (q (q (q (w 0xc76193831d02ca 0x8fc12585cf157d 0x231e2e888c68b87 0xc7419385c3098a) (w 0x116c54383610802 0x20ec45c8b8c8b87 0x2afe28885b70e06 0x87e10f822104f1)) (q (w 0x2afe55f8b8b8b02 0x170c18e8b3305f9 0x27664ec82fc8b87 0x131439bc31d0e6d) (w 0x11b42148007083e 0xc74543840106aa 0x1cdc2e1816508b6 0xc742e1816512b6))) (q (q (w 0xb4c14988a6863b 0x2d545288a53083f 0xbec17c8a37001a 0x14d442f84c90b87) (w 0xd841aa85351436 0x345874737863a 0x286c249895b946e 0x151c5ec895a950f)) (q (w 0x2a1e17d82f9150e 0x1b2587c0a300d9 0x114c0514b8d8926 0x2f964ef80189793) (w 0x124c51b800d0d26 0x1cdc5434bef9436 0xcc41b08355064e 0x1cde22d831d11aa))))) (q (q (q (q (w 0x124c0b0815d161d 0x276626289d9150f 0x64433e890d1519 0x1334051827f03b6) (w 0x3014037848b08a6 0x124c5f788cf047e 0x1a7a0edc2e11436 0xbf233ec69317ca)) (q (w 0x2f220edc1db0496 0xbf4602806f14ee 0x276454381db0926 0x235420283310e6e) (w 0xc9c1b1836506c2 0x76e18e845b06aa 0x132417e84730b85 0x256a2e1c165098a))) (q (q (w 0x170c17e816508e6 0x30140b28493064e 0xc7422d81db089e 0x19e44c141db863e) (w 0xc7614c827685fb 0x170e0a0814304f1 0x9e4139829b0179 0x1fcc1f388008cf3)) (q (w 0x541c5868a8e6f 0x23560b080068d17 0x10924adc02b08b5 0x151c50d49d988de) (w 0x1bc42e24a1b88e6 0x1a4a378c46f13b2 0x66c164811b00a2 0x2c8423381910432)))) (q (q (q (w 0xe242724a7796ea 0x2c3a543c007177a 0xc9c53b4a8d8926 0xeac4ad840503b6) (w 0x594599495b88b6 0x256e18f895a94ef 0x2b72587c19d0455 0x66c24a4add85de)) (q (w 0x10145ba84bf08ce 0xeac4ad81db066a 0x1aac58e4b3388b6 0x6458b84f70932) (w 0x340038a3714a6 0xbdc50d81750926 0x1c2355c2e105ea 0x92c2ab83d311e6))) (q (q (w 0x2c84164455789ca 0x1aac249855708a6 0xd941b084cb03ee 0xcd4231840516ea) (w 0x13140ed832706aa 0x2ccc22d83ab12b6 0x149440c41db863e 0x145440744539022)) (q (w 0x262a229c4530a36 0x93222dc5ab125e 0x6342a185c70af6 0x155e24a818f001e) (w 0x12f4578847508e6 0x1d41d0457b83b6 0x472355c45717d2 0x11d45a148f3801a)))))))) (q (q (q (q (q (q (q (w 0xb9c3ee495b88e6 0x1f8417388e6962f 0x2cce17387e291cf 0x2afc36f88a308b6) (w 0x1aac2028b750b1a 0x173c1938a7d11ce 0x12f455283610af6 0x14943938814957f)) (q (w 0x128258bc5b5162e 0x2ef623f807707a6 0x164586815f0852 0xcd448f845d00ae) (w 0xc9c53e4bc98056 0x23044498b1694fb 0x1a8c2c786df0dba 0x297439f46a3851e))) (q (q (w 0x11c421486ff000e 0x1cac5df46ff88da 0x61413b84050176 0x1bb438d87170516) (w 0x1a8c473428b8dfe 0xa2c5b38b2a8d47 0xc9c5e48a7d0d46 0xd541b084bd0992)) (q (w 0x2afc2bd81db06c6 0x15ee0db828c8517 0x2fca351c85b1051 0x156425046ed82be) (w 0x1a2acc07500e6 0xa1c14280390366 0x15c58c83348dff 0x904586828c8e7f)))) (q (q (q (w 0x247c37984e508ba 0x2d438b8bb08de7 0x1cfc37984091656 0xd544ec883f0926) (w 0x2bc423a853506c6 0x9e2379c1db0516 0x1c4422e819f17e6 0x1cfe19a891f00b2)) (q (w 0x11645f4809f1719 0x239e0ed8af090b7 0x86453ec21b04f1 0x1014473844f09ca) (w 0x1bcc29a802b16ea 0x1bb422e46f38516 0x124c01c4abf88ae 0x2c662148b1781b2))) (q (q (w 0x1a443398b090cd5 0x2c2620480b50926 0xd8c58484930e7d 0x128239fc28b0de6) (w 0x2c24039833500b2 0xa2c1b083630de6 0x137c52f4b098e7e 0x1cfe145873f1612)) (q (w 0x1cfa584c1171719 0x107c349473f8992 0x3c34f86730cd6 0x2e2c29c81510a6e) (w 0x173c5c5441f8b9e 0x117c0b180a296cf 0x137c249806d022e 0x13241b0841f16ce))))) (q (q (q (q (w 0x1cfc015840516ea 0x171a145c6f30516 0xf341d0441f8ba6 0x2efc376840889bf) (w 0xc9c5c446ab8d56 0x75413c46ed8516 0x67413941d584ea 0x172c26f84568de7)) (q (w 0xa2c24584cc8e7f 0x45c0364b678dda 0x216e42d84089717 0x2dd45d8c19d0639) (w 0x2a941b1885b080a 0x6242dc6ed16ce 0x3451b800f1276 0x2f262a481f29277))) (q (q (w 0x107a5f4c9131275 0x2fa43c34bef8a92 0x286c23a8bef17e3 0xd841aa81db064e) (w 0x2fbe42d828b0dda 0x11fc272807703fd 0x1cac00984290e3e 0x16422e8a5f161a)) (q (w 0xac19a891f00ae 0x3c58185828e57 0x2c0e0068a37126a 0xd54395849310e9) (w 0x130c2368b0306c6 0x1bb45b3885b17de 0x101455f48758516 0x253c0ff821b04f2)))) (q (q (q (w 0x1dc1c484e50926 0x1cac43a871f08fe 0xd8c1aa885b17de 0xa2c3768b670986) (w 0x86c0b180528437 0x14e0ed8b6710b6 0x1bfa10dc09d0071 0x241c360428b8532)) (q (w 0x239a376ca51001e 0x43402d46ff88ea 0x1ebc50f87c28e3f 0x216e14c82728e57) (w 0xe243aca450fe9 0x13ac2b140a18142 0x2916453881c91cf 0x1f7a0a9c153106d))) (q (q (w 0x169c4c584eb0c62 0x295c2c6498b8b56 0x1826304863094af 0x9e413982a90179) (w 0x9e40c48a2896cf 0x247c3888059157e 0x28a6029802b066a 0x1024249821b1159)) (q (w 0x1b8a355c3630d56 0x2fbe14e82770312 0x28a426586ab080a 0x2fca029c1db00a6) (w 0x2afc5df83a100ea 0x1c40368b028d57 0x2afc2044a2980de 0xa603b80289607)))))) (q (q (q (q (q (w 0x17da5fec293113d 0x19243e54c03846a 0x1b45f44c059036 0x2fa6349806f00e2) (w 0x115c52f846d0515 0x13345f484930b36 0x76c48f89e7064e 0x4bc2d5428b80a6)) (q (w 0x2264451899707fe 0x1b7c02883eb07da 0x1c4036858d0dda 0x1bc01680370d3e) (w 0xb634986c10ce6 0x124c41e86ff0aad 0xe4414584c9005a 0x247c19389e7066a))) (q (q (w 0x115a1f5c1db00a6 0x1642498559177a 0x279c19a8391005a 0xa4c5224559864e) (w 0x2ff22cdc81b0f96 0x209c3e888150a4a 0x1bb64b187268ce7 0xb34351859b0ce6)) (q (w 0x11b400781f90586 0xfac2ac845714be 0xa2c264802d0926 0x76c48f89e7064e) (w 0xcd41c8805306c2 0x12f4247867c805b 0x14c48f89e7005a 0x13dc37e8982805b)))) (q (q (q (w 0x1b0400c869f0d9e 0xb0c0c38b668517 0x208c516881c830f 0x1b245f387d1102a) (w 0x126442888c10dee 0x124c0c382cd17be 0x28a44ec828a830f 0x131426584bf030e)) (q (w 0xcd41aa8057005a 0x76c48f89e7064e 0xb6015836300a6 0x1a4c34f80711629) (w 0x7d40fb81f10232 0x2c8402d82c3058a 0x2ec05a83270666 0x14c01681db0812))) (q (q (w 0x7dc24a418786c6 0x2c8402d82c303ea 0x14c0ed80bb0666 0x61c25f802d0812) (w 0x2814233418786c6 0xeac2028b751642 0x14c0ed802d030e 0x14e0fe82ca805b)) (q (w 0x61e27589531419 0x22c20edc45313a9 0x209a145c9390a2a 0x21f21aac81b0dda) (w 0x1154271436187ce 0xfae2e6888486c7 0xb0a271c1ad0499 0x15522acc1f11642))))) (q (q (q (q (w 0x6e454c459b87a6 0x19f64c387d08ce7 0x2dd2016c31f0059 0x1ef2351c4511542) (w 0x228c22d86cf92da 0x1f9237ec58d0dbe 0x119a37fc5ab05a6 0x249c34647278322)) (q (w 0x46422f48518032 0x2b7416248b18022 0x247e22f83a31642 0x4249cc0591635) (w 0x345284953870e 0x50c1d1846a92c7 0x2a84162845f16ea 0x208a4eac11b10a6))) (q (q (w 0x16a4ecc81d1376 0x116422b81130706 0x46c48f8852940b 0x28365ba840c923f) (w 0x2f82480c9010b6d 0x11445784a2985e2 0x11cc59e4451858a 0xf2e1e58852948b)) (q (w 0x2a8416d811b0cf1 0x2dd422c467980aa 0x283605d8a0c94a3 0x297e216835b084d) (w 0x20b258ac0cb0071 0xb4c5ce4b1b887a 0x2e76060898096cf 0x2ef614982950f55)))) (q (q (q (w 0x2f8606c83430079 0xcba5f3c0bf0511 0x149444f4be98cb6 0x230445186b297fb) (w 0x243c4988814980f 0x13fc24c497592ea 0x2b1c2d54c09865a 0x1ae03586d4958f)) (q (w 0x191236acb0715ed 0x28ec41b46458432 0xb251dc5db05b2 0x2cba4d1c3271346) (w 0x1a7452d88bb15b6 0x1b9c45c88c11146 0x1cc43b487970dbe 0x203c2da852d0a56))) (q (q (w 0x301436e8893103a 0x25d62ad89750f96 0x2bde01a80330951 0x2c1a605c8a315b5) (w 0x16a606c6df1146 0xcb44374c0f83ee 0x23040354c118fe6 0x1ae37485ed0dbe)) (q (w 0x7dc0cf854f04f1 0x2c8416189fb058a 0x129a4fdc2e11666 0x12620d2c1a50a5a) (w 0x5cc3a184890732 0x1b9c34e86df1182 0x228c60586d48e87 0x14ac2dc89fb1827))))))) (q (q (q (q (q (q (w 0x230447286dd1126 0x21640d28af70dbe 0x44c6074c158dca 0x2c84607c2c50586) (w 0x305452d89fa982f 0x230436e88930b72 0x8f427249fb8dbe 0xf8c250c4a10b02)) (q (w 0x144402c8505070a 0x1924149889f13f6 0x1b9c34e87730b9e 0xf722c0c9750c92) (w 0x1404597489f8cde 0x1a742d382350a56 0x228c60588591126 0x1b7437388b91176))) (q (q (w 0x1f442c686df0dca 0x160438c87510f02 0xf8c1d845818ab6 0xedc2524719870a) (w 0x294e0068a5293f7 0x224c2dc82e1182d 0x192435e86dd0fb6 0x140411c8b2e8d7b)) (q (w 0x169c2da85b9147e 0x22ec45188930d3a 0x1b7c36e86e71172 0x205435e83910b1a) (w 0x1cb43b287930ab6 0x16064ba85810f92 0x24ac2068b091561 0xc4235ec4590112)))) (q (q (q (w 0xec24bac07f0102 0xe141f1833308c2 0x2ec5e94ab18a0a 0x284c597cb75141a) (w 0x20cc5574bd38a0e 0x24a4604483394b6 0x5b4242492989fe 0x258a60ac83707ba)) (q (w 0x30541d982f105de 0x2c1c02685db0cea 0x226c451869d034a 0x16e438187010e0e) (w 0x1e7c3b8873905c2 0x12862e784a09833 0x258c380811915a5 0x144429b85390b6a))) (q (q (w 0x1641c283e30942 0x156c4948c19182e 0x12863e788271066 0x209c25086090fc1) (w 0xf7424044a18fe2 0x160425088128a6f 0x2b4e4c687ba8943 0x1c1c34e8c199636)) (q (w 0x2ac460b82e10b72 0x20dc1ee89769837 0x19d602685db0cea 0x1eec60d891b0fc1) (w 0xb43e784a11636 0x1b52250c581104e 0x2ac07346d585d2 0x206c292825a81cf))))) (q (q (q (q (w 0x209c250891b9026 0x19c460a44a18b02 0x12042ed83b712ef 0x2cb260eca391837) (w 0x1a7433881a50a56 0x1be42ed889b1126 0x24a441986f50dde 0x1dc439c87f10b4e)) (q (w 0x209c09184e70f3e 0x284c59788130f9e 0x1604250855b0a0e 0x12862c088271236) (w 0xb6c13081f7161d 0x275459c800c8b03 0x2c3e318866a9237 0xe3a596c6310fb5))) (q (q (w 0xb6c3794b3980e2 0x160628385808de7 0x259260fcaf30905 0x83c2d448439086) (w 0x1282610c50112e6 0x14e40f944a18992 0x7c416141f39426 0x90e12182c48a73)) (q (w 0x308e250890b1051 0xad415d82e50211 0x4134817d0213 0xaee0d086ac856b) (w 0x1ab62938c1d0949 0x67a4bbc5db12ed 0x2ee42ea4c258312 0x2d840164bb9945e)))) (q (q (q (w 0x30a621e8b2a984f 0x19c41ee83b913f5 0x302451c84810bb6 0xee63a087a70fea) (w 0xee44b68b1b0f7d 0x230442c89a314b6 0x2f7434c86df0dca 0x205c414855b1846)) (q (w 0xee625087d31056 0xee2250c3ed0159 0x274440043b98992 0x27443f94c238ffa) (w 0x18c43de4c2b8fde 0x4ec13a4c2d8f5a 0x30846094c2f8272 0x146c296879b1046))) (q (q (w 0x239445185b50b72 0x1b74449852b1182 0x27443b6858d0dbe 0x16dc1708ae89827) (w 0x236c0d088230a36 0x1b9436e88591126 0x16de60988230b1a 0x16dc40889df1029)) (q (w 0x16de1dc84cd17aa 0x2052379c6f316e9 0x309c5ba49d393a6 0x2ba661480b91636) (w 0x2f52609cb6116e9 0x20ac1dc882513be 0x11c446743b98b6e 0x28ac3d28a2308da)))))) (q (q (q (q (q (w 0x216e0ce885a8b6f 0x65c56c86670c4d 0x199e08d80708c4f 0x158a35cc90b0d71) (w 0x1b3428f84a70462 0x2d3c22f423190b2 0x21e45af4b4f8b82 0x222e3b9888b14b6)) (q (w 0x11d416685ab146d 0x2d3c57a8af108a2 0x124c1c284e503f6 0xee429a85c308d6) (w 0x228c2648939184a 0xf8c4428bf488a3 0x170c49c853508d6 0x24e4612845117eb))) (q (q (w 0xee4264858d0dbe 0x7fc057806e88a3 0xe140cf84e504f2 0x14d423582df0926) (w 0x170a0ffc9390922 0x7fc2e1c493033e 0x13241dc84511272 0x1146221836883ff)) (q (w 0x2d3c57889f30e76 0x124c248838509ca 0xb41dc853508d6 0x15e426480431272) (w 0x4dc0a188d8969f 0xee46128bf5169e 0x2d4a5fac4c91272 0xee42358b4f070a)))) (q (q (q (w 0x7fc5fa85c31272 0xe20ffc9390992 0x3436040cd819a 0x2d3e17b8be30022) (w 0xee40fb82db153d 0x7fc016871900b6 0xb7408988d88e33 0xb761dc87190227)) (q (w 0x1a7c335ca570cd5 0x2d4e3b98b5e8e33 0x1c64057829b0dc5 0x2c3c34f47198922) (w 0x124c16e871896bf 0x9dc0578b5e8e33 0x124c0ce82a50922 0xe1455f8bf897eb))) (q (q (w 0x228c5fa805b05be 0x7fc38c858d0dbe 0x11d459f471985ba 0x1cec2bc8450967f) (w 0xee457885c713e6 0x2d7c17c800c88a3 0x11462288b3f1146 0x7fc0168491107e)) (q (w 0x124c2c686df05ba 0x132402183b90a6a 0x2dc4ab47198e32 0x1b7a39dc055033e) (w 0x1cec2c6804308a2 0x124c41f84c90772 0x7fc01683b90a6a 0x7fe16e87190922))))) (q (q (q (q (w 0xb7640086310fad 0x28a089c1131425 0x228c5af81110196 0x1712065c0b70dbe) (w 0x1244065445188de 0xda441f834e8197 0x10c2218491066a 0x124c228858d0196)) (q (w 0x284c2b981130b86 0x7fc2b885050a0e 0x32e26483b90a6a 0x32089c2f3182d) (w 0x2e9c17c835b1436 0x1a2c5af80b50816 0x7fe1dc85c115da 0x12445e4800d16bd))) (q (q (w 0x2bc419ac475089e 0x124c01681ff15ea 0x2c2a0ffc5790772 0x10344958abf0716) (w 0x291419a45739636 0x44c2b981ff0b8a 0x228c55885350926 0x32c016858d0dbe)) (q (w 0x2cbc02d41138772 0x32c558811303ff 0xcd602a8a0c8227 0x32c5e984c90225) (w 0x44e1b18af08197 0x102a1b1c5350b89 0xe241ad845f013e 0x10321adc02d1436)))) (q (q (q (w 0x445af457397e6 0x124c03745c3801a 0xb458d86fc8e33 0x25da37ec0cb0ae2) (w 0x1ef4356817301ce 0x34c149806b1786 0x132452f87d1017e 0x21642ad8af105c2)) (q (w 0x1b9c34e88bd0dca 0x20543d187750e7a 0x207446087f312a2 0x163436f88a308b6) (w 0x1ae06583b90dfa 0x1f443378bc31829 0x9ac2648bb90bb2 0xcac369887904d2))) (q (q (w 0x1ac400886f07ce 0x1f8c40e87f312a2 0x1cf43ba87a3102a 0x2164340869d08b6) (w 0x1b7437388c11146 0x1bf42c686df0dca 0x1782035c0cb0ab6 0xce43e885a5042a)) (q (w 0x104c264826904d6 0xf9c6088a390da6 0x20543f1881d0fe6 0xb743b9873d0eea) (w 0x228c340869d08b6 0x1b7c37286dd0dce 0x1ac23786fd0b1a 0x297a035c0cb0772)))))))))) (q (q (q (q (w 0x1bc2073c46f02c2 0x11bc57880e7085e 0x1b7c451845a8cdf 0x32c378c58d0d5b) (w 0x1cee17d8a368dfb 0x21be2e28af10a86 0x11d438b8bb3146d 0x291458d865310de)) (q (w 0x163436f88c11346 0x32c1dc866f0dfa 0x39c51b466f80d6 0x11445788a450a86) (w 0xbe42e340e788de 0x2a40a38a370a86 0x2f0c10a8293148a 0x1b4c43c87d104d2))) (q (q (w 0x39c16e83e70992 0x20543f1881d0fe6 0x116c39e87750f46 0x226445188590d02) (w 0x163436f86e50dba 0x32c03583b90cde 0x23cc008896680d7 0x2bc42a188d48153)) (q (w 0x39e2288a5f148a 0x1b8c13b819b16e9 0x24e448f4451881a 0x2bbc035466f90a6) (w 0x7fa37ec3b90ada 0x4435183b10ab2 0xb42bc8557064a 0x170423a84730ae2)))) (q (w 0xa4c44545578772 0x1f2c3fd8c0907ce 0x2304407881d0fda 0x1a7436e86810dbe) (w 0x2acc58d0dce 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,0x332042011004800c004),(3,0x6702b813c097),(4,0x12801c00b4052026),(5,0x15602b815403e019),(6,0x6702b813c093),(7,0x6702b814609e),(8,0x67030c15c09e),(12,0xf00610288124070),(13,0x610288124005),(14,0x8c0260070005),(18,0x610288124089),(19,0x3f013807e03a0170078020006),(20,0x7f037c1ac0af),(21,0x6e835018a0c2),(22,0x7603a41b60c5),(27,0x610288124011),(28,0x61028812e092),(29,0x61029c144092),(30,0x638308144092),(31,17716936713),(33,11275534473),(38,0x33204c0160070020004),(39,0x76837417a0ac),(40,8120729636),(41,0xeb05f02ec14609a),(45,13691617436),(50,0xd085f80fe06f02d81540a404200a804000c004),(51,0x18d00e006002a012),(52,0xdb05e02ec154093),(53,0x3e01e20e9073036c174079),(54,0x61028813e092),(55,0x6102bc144092),(56,0x678308144092),(60,0xb201f40d6024),(61,0x6f035c18c093),(66,0xd405c0290130097),(67,66528037658660),(68,0xeb06f03701b60c3),(69,0xbf01fc0ce02f),(71,0x11602b007802e015),(80,0x610288136097),(84,0xea06f036c19c0cc05d02b813c09c),(86,0x11400e006002a012),(89,0x3701aa0bc0500274134093),(94,0xd404e026012a092),(98,0x11600f006002e012),(99,0xd606702b813c056),(101,0x3e01e20eb07483981b6079),(102,0xd70610288132097),(110,0xd604f026012e092),(115,0x4001fe0f107483781b60d7),(116,0x1f00ea07301fc0f006f),(119,0xdc06a8310132097),(121,0x1700a9050026412c094),(124,0x1b00b8054828413c096),(125,0x1f20e906c035c132095),(132,0x13a08d016807803b01900a8038012),(137,0x7f83c41d60e906d832c17c0bb),(149,0x19d03f815c0a404f),(152,0x34803c0100074034014),(158,0xd806a828413a094),(159,0x3501700a8051026012a092),(168,0xf107783ac13c093),(169,0x62009c03f017005c020006),(170,0x1b00b804e0264128088),(186,10805821596),(187,10805821592),(189,0xb201b004e023),(195,0xfa07103701ac07802a),(203,0x12401600a004a022),(207,94569275629730),(209,0x15602b814803e019),(210,0x16603f819c05e029),(212,0x12601700a004e022),(215,0x1dc0e8073831815e0a9),(220,0xe605702a014e0a2),(224,0x28003e01e00a404a020),(226,0x5982c8128033813809804201c00a403c01c009004000c004),(231,66526292648004),(234,0x7482f0152094),(237,0x17d07803a81cc07f),(246,0x12a01d00c4056022),(249,0x1e20eb06502bc15a09c),(255,0xe906d83541980ac),(259,0x7d03881b80d605500f004000c004),(261,0x26007001e80c405c028),(262,0x17003e81c40dc02d),(266,0x1a903580ec05a029),(269,0x61028812e095),(271,11879686292),(273,0x4001e20ee074034015c0a8),(279,0xfa04e02600f405c01e00e004000c004),(280,0x1a903881b00ce02f),(281,0x3c01b00ce0660318188088),(282,0x17e0b301fc0ce02f),(285,0x6a40dc03e01800bc054026),(289,0xbc05d82bc15609a),(298,0x6b026c130097),(301,69827377873003),(305,97318457409704),(306,0x7802fc1620ac),(307,0x7802c415c0a8),(310,0x108074033011004800c004),(325,0x7f03881b00d6030),(331,0x1e20ee074034016006d),(341,0x8003e4152099),(346,0x9d04680b403c01d809404601c),(349,0xa703c81b80ce038),(355,0xdd05f02ec15409d),(364,0x3e013007a03a0160070020004),(366,0xbe0358174056),(374,0x6b82f817009f),(382,0x7902b8154088038),(383,8523849849),(388,0x71027013006201e00e004000c004),(397,0x15602b814807e01f),(398,11342741652),(404,0x2fc15603f815c0a401f),(407,0x14402a013008a042),(410,0x6d835418809d),(414,0x14602b013808e042),(415,0x146033013808e042),(423,0xe606b033818e0c2),(426,0xf807501e008803c),(429,0x1fe0ec07583a41bc0db06a834019e093),(430,0xe906c035c12c089),(432,0xfe06b033815c0aa032),(433,0x10007f83c41d60de),(464,0x7503381960c5),(476,0xfe07c03a41cc0db),(478,0x33a07f03801a80cc05b0290078020006),(479,16711852201),(481,0xe806c033c188088),(485,0x1b80db05d82b813c093),(494,0x150038014409c04c),(498,0x78034419c0cc),(501,0xff07c83c41760af),(523,0x15602b815408c016),(527,0xff07c03c01dc0be),(528,0x1a502b8154042019),(536,0xf906e035c1aa0c4),(537,0x6e035c1aa099),(552,0x1b60d506202e0150094),(553,0xf007503980fe06f),(557,0xbe03a817407d),(562,14832845012),(563,0x6602ec148094),(592,0x2280550298070030015),(598,0xd281b80ce046),(603,0x1fe0ef073835c14e09f),(623,0x7783a81960c5),(625,0x1dc0be05802bc1540a9),(638,16711868585),(641,0x7c03801b40d404c0160070020004),(644,16108069098),(645,3121521),(661,0xbf01fc0ce04f),(665,0x7383781ae0d5),(667,0x1600a801c009c04c),(668,0xbe05e02ec15e0ad),(679,0x6602b0136095),(680,8120508441),(683,0x2020f807883a81d20e606f836c1aa0bb),(684,0x7503981ac0d405401e40e006a),(687,0x58028007103780f8070020),(697,0x1b80d506202e813c09b),(701,0x7382f815e096),(704,0xf107582ec15a0a9),(705,0xfe06702b813c07e),(708,28723265586),(713,0x7902a8148070014),(717,0x1fc0f007783a81be0ae),(718,0xff07c83c41d00d8),(722,0x31a042011004800c004),(727,0xfa06c02b8154078014),(731,0xdb06c035c170099),(733,0x7f037019c07c026),(734,0xbf815c0aa016),(737,0x2f80ce05d02b814409e),(746,0x30a042011004800c004),(747,8121057348),(748,0x312042011004800c004),(749,0x31204c0160070020004),(750,0x322042011004800c004),(751,0x32204c0160070020004),(752,0x31804c0160070020004),(753,0x33204e0170078020006),(754,0x7f82ec14c096),(755,24093122670),(756,3481897),(757,0xab015c02a013),(758,3547457),(759,0x3a81bc0db0670330176093),(761,3252489),(762,2924887),(763,0x4e02600b805801e00e004000c004),(764,0x18d01d00cc044012),(765,28253503538),(766,0x32a04c0160070020004),(767,3514711),(768,0x30a04e0170078020006),(769,3137877),(770,0x31804e0170078020006),(771,3514715),(772,8523849787),(773,0x6f035c1aa096),(775,3252501),(777,3252503),(779,3350807),(781,0x6100e206d0260070020004),(782,3449113),(783,18858582072),(784,3186971),(786,3383643),(787,0x5a027013009604501600a004a022),(788,3350821),(791,3449129),(792,25502392379),(793,0x7781fc0fa06b),(795,3416379),(796,3416411),(798,27985068082),(799,3219787),(800,3383611),(801,3285329),(802,11476992165),(803,0x2c806c026010805201c009004000c004),(804,25233924137),(805,94569275646117),(809,15705358483),(811,3219781),(812,3252549),(814,3187015),(816,0x28e04c0160070020004),(818,3187019),(819,0x1b60cf06102ec14409b),(821,0x1840ba05102480fa079),(823,0x3a81bc0db06a02ec144093),(825,0x1f20e605f02b81500a2),(826,0x5800e004e02600b805801c00c804000c004),(828,0x1b60d405f02ec15a0a4),(829,3449173),(830,0x2e00a803e01c40dc06c),(831,2891897),(832,3383639),(834,3449175),(836,0xe60610288124066),(837,0x3ac1bc0dd06d830c17e0ba),(838,0xea061028812406a),(840,0xfe061028812407e),(841,0xf80610288124078),(846,3514721),(847,0x61028812407c),(849,0x1be0dd06d835417c0bb),(850,66527701696548),(851,0x2700b803c01800b8048020006),(852,2924885),(853,0x1d40dc06d8314174095),(854,0xbc83a817407d),(856,0x7f038819c07c026),(857,0x17c0b202e00fa06b),(858,3383659),(859,3416427),(860,2973817),(861,3481963),(862,0x3ac1bc0dc06d83541880ba),(863,0xff07c03c01dc0de),(864,0xd40610288124054),(870,3481969),(871,10201563257),(873,27716632626),(874,0x2f807f03e813809803f016004000c004),(875,0x14001e00c0052019),(876,0x7c839c1aa0b8),(877,0x5e82a014a0a2),(880,25636626463),(881,0x5c02a0144094),(885,0xfa07103701b0078030),(886,68726657941564),(888,0x7502e80fa079),(889,0x1ba0db06a82ec1700a9),(894,0x8083e01e20e907303781b6079),(895,0x17c07f02e80fc07d),(901,0x6c035418809d),(902,0xda06c03541980c4),(903,12751937686),(904,13758865594),(905,0x10107c83a41780a3),(907,0xdf06b026012e092),(908,0x75830815e092),(909,0x1fc0df06b0308144092),(911,0xdb06602b013e09b),(913,0x7803a80fa06d),(915,0x6602ec128025),(917,0x5001a80a804c01c40a803c),(919,0x2d407103601ac0ce04a),(921,0xfe07501f80fa06d),(923,0x6b03500f8053),(925,0xff06702fc15c07c),(927,0x3fc1d40de06e036c18a0be),(929,25300672537),(930,0x1a809c04c025810805802200d8054024004),(931,0x7f03e81b807c03c),(932,0x1e20ee076036418a0b0),(933,0x38814405c02c00f007000c004),(935,0xe806f836019e088),(937,0xab016c0ae016),(939,0xa581ac08403b015804800c004),(941,0xaa01540a404d),(943,0x33016c09604701d8088036004),(945,0xb201ac05a029),(947,0x11a01d0084036017),(949,0x33a06e03601ac0b605201d804000c004),(951,17181909145),(953,2883601),(955,0x8003e41ce0d5),(957,0xb604c02100ec05802200d804000c004),(959,11073953900),(961,16711467071),(963,0x1fe0f806f836c15c078),(965,12349243453),(966,0x7f82ec13403d),(968,12752191511),(970,17181909161),(972,0x7f83e41e20d8),(974,0x5f02e01520a3),(976,0x1cc0d405c02a0148098),(978,14429765785),(980,23019380798),(1046,0x6c0354188099),(1047,0xb3031c0ce026),(1048,66525956866098),(1049,8388976681),(1050,22885146732),(1051,0x31004e0170078020006),(1052,0x4e02100b804401e009004000c004),(1053,3449189),(1054,0xff06e036c19e0ca),(1055,0xff07583701b60cf),(1056,0x38014409c04c0170078020006),(1057,8523817019),(1058,23892107372),(1059,0x4c02100b004401c009004000c004),(1060,0x8003fc1ae09f),(1061,0x16603881ac0ce026),(1062,0x5702a814808c014),(1063,81919455436822),(1064,0x3c01d40c205102480fa079),(1065,0xde06e036c176093),(1066,0xff077035c17609f),(1067,0xaa02540aa052),(1068,3481959),(1069,12617883817),(1070,8389533764),(1071,0xff07c83c41dc0de),(1072,0xff077839c18e09e),(1073,3121515),(1074,0x16a03e81b80d604a),(1075,0x16a03881b80d602a),(1076,0x10007c83c41ce0b8),(1077,2711877),(1078,0xf906f035c1aa096),(1080,3121511),(1081,16711467158),(1082,0xfe06b03500fc053),(1083,0xaa016c0aa005),(1084,0x156033815c0a404f),(1085,0x156033816c0ae04f),(1086,0x7f035819c0a4032),(1087,3137879),(1088,15503909077),(1089,0xff078839c18c0a6),(1090,0x10007f83c41760af),(1091,3088681),(1092,0x7f82ec1700a6),(1094,0xff06d835c18c096),(1095,3088743),(1096,66527836299334),(1097,3383679),(1098,69827109044280),(1099,0xd0815c0aa044),(1100,3416405),(1101,3449191),(1102,11342758038),(1103,0x184038014409c04c),(1104,0x27013005c02c010804000c004),(1105,3416445),(1106,0x7d03c81ac078038),(1107,68727597400120),(1108,0x10007f83c41ce0be),(1109,0xeb06d835c19e09a),(1110,16711663766),(1111,0xaa015c0aa005),(1112,0x3781b60ce065030c1760ae),(1113,0xb201f40e2024),(1114,16711876777),(1115,3088705),(1116,3449209),(1117,28186746909),(1118,3514649),(1119,16712007833),(1120,3416421),(1121,0x7902b814808c038),(1122,0xbf01fc0a204f),(1123,0x7f03e41e00d8),(1124,0xb3031c0dc067),(1125,0x10007c83c41ce0d8),(1126,17181909207),(1127,0x6702fc14e09e),(1128,0x7382e0152096),(1129,15503532182),(1131,0x10007f839c1bc0cf),(1132,0x7f82f017609a),(1133,0x16603f81c40ce026),(1134,0x16603f81c40ce046),(1135,25569361956),(1136,25637150847),(1137,0x15606b03500f8016),(1138,2916357),(1139,0x2e007d03881b80d6030),(1140,0xdb05f02ec154093),(1141,16712007896),(1142,25502392433),(1143,8120631328),(1144,22817710085),(1145,0x19c0ba057027813809b),(1146,0xb0006402e015),(1147,0xad016c0ae01a),(1148,0xfe06702b814809e046),(1149,0xff07c83c41d60de),(1150,0xf9074035c170099),(1151,0x5c82c4130089),(1152,0x7f03e81b80d803e),(1153,0xaa03580aa005),(1154,0x8003e41e20a9),(1155,66526158405700),(1156,0x7501f40da005),(1157,3448953),(1158,8523817022),(1159,3407993),(1160,0x6702b814e09e),(1161,2924665),(1162,15503909017),(1163,0x6f035c1a2096),(1164,0x4001e20e807383401600af),(1165,0x6f036c19c0bb0570268128093),(1166,0x1d00e705c02c0152088),(1168,0x15a035816c0a403b015804000c004),(1169,3121273),(1170,8389599340),(1171,68727597834347),(1172,8389304397),(1173,0x6e0354188093),(1174,0xbe81540a4014),(1175,25502392427),(1176,27985420395),(1177,8389599339),(1178,0xe606702b813c066),(1179,0x30804c0160070020004),(1180,14832795821),(1181,0x5901e00ce06102b813c044),(1182,25233924121),(1183,0xb505280dc06b02d013808402a),(1184,15503343722),(1185,0x14001e00e0060019),(1186,11141300287),(1187,0xb201c40d6044),(1188,0x188038014409c04c),(1189,0xbe01f40d603c),(1190,12349374485),(1191,0x5d02b81560a5),(1192,0xb201ac0aa04d),(1193,0xdb065830c15c09e),(1194,23622557721),(1195,11007107220),(1196,0x6140ae053011004800c004),(1197,0x3fc1f00ea06f836c15c044),(1198,0x16603f81ac0ce026),(1199,16711647396),(1200,0x28007d01f00ec070019),(1201,0xf806702b813c078),(1202,25636626491),(1204,0x2300290100064028008),(1205,0x6f03601ae09f),(1206,991257),(1207,0xa20150096045),(1208,0x7902b8154070032),(1209,8121057316),(1210,0xa000f8070011),(1211,0x2c0070027013005c02c00e004000c004),(1212,24764194924),(1213,0x7d03881b80d8050),(1214,0xaa015c0aa014),(1215,0x8003e41d00a9),(1216,0x6702b811c05c02200f0048020004),(1217,0xaa015c0aa044),(1218,0x38014409c04c0160070020004),(1219,0x17003881b80d8029),(1220,0x7902b8154070016),(1221,0x17c07803a817407d),(1222,2883609),(1223,3407897),(1224,0x25007101c00a404c008),(1225,25502916733),(1226,0xfe06f82fc1740ae),(1227,0x26010805202500e0048020006),(1228,17181909224),(1229,0xef07502b01560a2),(1230,0x1b00d70548280132088),(1231,3137895),(1232,0x7c83a01ae0b8),(1234,0xbf01fc0e2067),(1235,0xff07883ac1bc0be),(1236,0x8003e41e20d7),(1237,0x4001fe0f105f02ec13c097),(1238,23622836285),(1239,0x7382f81700a9),(1240,0xb881f40e206b),(1241,0xda06a015c0a8053),(1242,0x6a82f0148093),(1243,0x1fe0de067029c13c097),(1244,0x1640b001c40de044),(1245,0x16603881ac0ce046),(1246,0xbe01f40e206b),(1247,0xf906b8280132088),(1248,27985420401),(1249,3121505),(1250,23690453052),(1251,8389099552),(1252,16711663639),(1253,16710623255),(1254,0x7f03e41b00b8),(1255,0x7d03881b8078030),(1256,69827377897575),(1257,0xe603f81f00f2071),(1258,0xde06d82f8176093),(1259,68727597793336),(1260,0x2cc0f007501f00ce046),(1261,0x10007f837818e097),(1262,0x1d00d806a0318184088),(1263,8389599345),(1264,68727597834296),(1265,23622975513),(1266,27985420396),(1267,0xdc06d8328176093),(1268,0x6e033815c0a4046),(1269,12349390911),(1270,0xbf03bc0fe03e),(1271,0x7c839c170099),(1272,3514448),(1273,0xff077036c1ae0be),(1274,3023169),(1275,0xce057029011804c016),(1276,0x1d40d403e81c40da054),(1277,0x166037019c0a204f),(1278,23622819869),(1279,0x17003881b00a0029),(1280,0xbf01fc0d6067),(1281,0xff075839c1bc0be),(1282,0x1bc0dc06d830c1760ac),(1283,0xbe05e02ec14e0a3),(1284,0xeb05f02f01760af),(1285,69827377897579),(1287,0xab016c0ae046),(1288,0xed07502b81560a2),(1289,0x7883b41d609c),(1290,0xd606a016c0a8053),(1291,0x3a81be0be05d82b814409f),(1292,0x1b00b80548280132094),(1294,0x3ac1bc0dc06d82b813c093),(1295,0x14003880f0052019),(1296,2679109),(1297,0x6b82f8170099),(1298,0x28007903880f8078029),(1299,0x51409c02e0108064020006),(1300,0x6702fc1760a3),(1301,0x6f03601ae099),(1302,0x2e007103601ac0ce029),(1303,0x30a055029808800c004),(1304,0x29406a0288130096042),(1305,0x75037c1960c5),(1306,0xb801c40dc04d),(1307,0x6702b813c07c),(1308,2883613),(1309,0x14003e013809803e01d00e005c02c00e004000c004),(1310,0xab015c0aa016),(1311,0xbf05800fe04f),(1312,0x12801c00a4048011),(1313,0x7c82f01520a4),(1314,0x10007f83c41b60cf),(1315,0xbf81f40e006702b8154020004),(1316,0x7c83781ae099),(1317,0x8003fc1d60af),(1318,0xab015c036013),(1319,3121184),(1320,0xde06d835415809a),(1321,0xce05702a013c028),(1322,0x3741b00b804e8264128088),(1323,8389599291),(1324,0xfe07d03600ec070019),(1325,0xb201f405a029),(1326,0x5f02e015e0a3),(1327,0x7483781ae096),(1328,8389492761),(1329,2892123),(1330,0xab015c0aa046),(1331,0xab015c08a043),(1332,0xdc06b8354132094),(1333,0x6e035c1aa0c4),(1334,0x4e02100fc076022009004000c004),(1335,0x166037019c052023),(1336,0x14001f00c0052019),(1337,0xbf815c0aa019),(1338,0x50007c03c01800a404e025),(1339,0xea06d831417e09f),(1340,0xf9078839c1b00b8),(1341,0x10007f83ac1ae0cf),(1342,95119232762004),(1343,0xab015c0a4007),(1344,0x17e03f81c407c02f),(1345,0xb801c40dc011),(1346,0x17903881b80d8050),(1347,0x7883b01d60db05702a813c097),(1348,0xbe816c0a404a),(1349,0xad016c0aa01a),(1350,0x1d60c204f826812c094),(1351,0x14005e80e0060020),(1352,0x7c839817c0bb05c82b814e09a),(1353,24764194929),(1354,0xf906f035c1aa0c6),(1355,0x2600b00500250110070020004),(1356,16711663782),(1357,0x1fe0d605f826012e092),(1358,0x5f02e015e0a9),(1359,0x7f82f01760aa),(1360,0x5f02ec15a09a),(1361,0xe606b033818e0c5),(1362,0x6f036c1a80c5),(1363,16107839691),(1364,0xf006f036c1a80d1),(1365,15906717853),(1366,0x6a82f0170099),(1367,25502392365),(1368,0xf1075836c1aa0cd),(1369,68726725165106),(1370,0x1e00c205102480fa06d),(1371,0x5502280b004401c009004000c004),(1372,0x7c83601700a9),(1373,3514393),(1374,3121177),(1375,0xdc06d8328174095),(1376,0xbe01f40d803b),(1377,2883615),(1378,0x6f035c132096),(1379,0x2f815403e815c0aa01d),(1380,0x55028005702a80f807001d),(1381,0x15402b81540a204d),(1382,0x14001f00e006001d),(1383,8120844338),(1384,0x10007f836c17c09f),(1385,0xb003e0130078),(1386,8389599292),(1387,12684599417),(1388,0x29405a0270130096045),(1389,25502392397),(1390,0x3a817e0bc05d82b014409a),(1391,0xff07582ec15e09a),(1392,0xeb05f02ec15e09a),(1393,0x10107f83e01de0eb),(1394,0xff05e02ec15e0aa),(1395,0xaa016c0aa014),(1396,0xe906d8354170099),(1397,3121473),(1398,0xe605f82a014e0a2),(1399,0x7f83b81bc0bb),(1400,0xff07883a41bc0be),(1401,0xbf01fc04201f),(1402,0xff075836c19e0be),(1403,24025817095),(1404,0x8003fc1dc0bb),(1405,0x1f20e70680318188088),(1406,0xe80630310110051),(1407,0x17e03f81ac0ce03e),(1408,0x1d00b80548290062027),(1409,0x1b80db06c03541940ba),(1410,0x7f835c14c09f),(1411,25502392349),(1412,0xeb06d830813e09b),(1414,0x5d0270136097),(1415,0x2f80c205d028812407d),(1416,0xf005d01f40da03a),(1417,0xbd05d0278136092),(1418,0x610288132097),(1419,0x75835c184097),(1420,0xeb06c035c18c0c2),(1421,14295793817),(1422,0xce0570278130018),(1423,23891640325),(1424,13691756731),(1425,0x6602ec1700a4),(1426,0xe605c02a0144096),(1427,0x16a03881b80d604a),(1428,0x73035819c0c7),(1429,0x6e03601aa099),(1430,0x17c07302e80fa066),(1432,0x1bc0db06502e813c092),(1433,0x5d01fc0f803f),(1434,0x7d036015c0aa032),(1435,0xea06e83381960c2),(1436,0x1d40cc0658308144092),(1437,0xd7061028813e097),(1438,0x10007f83c41bc0cf),(1440,0x6f035c1aa0cf),(1441,0xff07c03a81be0db06702b813c044),(1442,0xff073837817c0af),(1443,0xd60618278130097),(1444,0x1ce0d706702f813c093),(1445,0x6d03301960c7),(1446,0x6e82f017009d),(1447,0x3fc1a80ce05f82ec15c054),(1448,0x3b81d80eb06502fc1740ac),(1449,0x2c00700270130058004),(1450,0xce05d02b813c03a),(1451,0x6e82e8136097),(1452,0x3fc1bc0db06b832818c0ba),(1453,0x7f83bc1bc0db06b833c18c0ba),(1454,0x1f20e706803181880a8),(1456,0x7682e015a094),(1457,0x6e82f41740ac),(1458,0x6e82f41740a5),(1459,0xfa07103701b0076029),(1460,68727597391928),(1461,0x2000ff06702f813c096),(1462,0x7682f015a094),(1463,0x7c039c124078),(1464,0xd806a828413a099),(1465,0x6b8354188099),(1466,0x6e836c1aa0ac),(1467,0x1dc0e8073833815c09e),(1468,0xff074039c19e0a6),(1469,0x78839c19e0a6),(1470,0x7d03701ac07802a),(1471,0x17c07803580fa056),(1472,0x1ac0b604e02580b805801e00e004000c004),(1473,0x10007f839c17c0af),(1474,0x14003880f8052019),(1475,0x7f83e41e20d5),(1476,0x7c03c01d4044),(1477,0xdb061028813e09b),(1478,0x75830813e092),(1479,0x3c41d80eb074034015e0a9),(1480,0x7f839c1700af),(1481,0x3501500a5051026012a092),(1482,15503384722),(1483,12752117929),(1484,0xff07c03c01bc0be),(1485,0x7102880f407602e016007800c004),(1486,0xce05702380b804401e00c805c020004),(1487,15503704233),(1488,15503909015),(1489,0x73835c17c0af),(1490,0xff06b831815c093),(1492,0xff073833c1520a6),(1493,0x7f83381860bf),(1494,0x5f02bc152096),(1495,0x30a03a00f0070036012),(1496,11611218068),(1498,0x1d00d4068032c18c088),(1499,0xda05e82e813c09b),(1500,0xce86140aa04201d808800c004),(1501,0x15406d03580aa044),(1502,92369178271801),(1503,0xea06e036c18a09a),(1504,68727597834276),(1505,0x166035819c05e029),(1506,0x5d82a813e097),(1507,0x2c80f007503580ac044),(1508,0x1fe0ec075832815e0ad),(1509,0xd606a02e80a603a),(1510,0x7803a81ac0d403e81b40aa053),(1511,0x16407803a80f8044),(1512,0xd083c01d4044),(1514,0xfe07c03c01cc078),(1515,0x7f033c17e0ba),(1516,0x7f833817e0a3),(1517,0x3f81e00ea07302e815007e),(1518,0x17807f02a00fc079),(1519,16108044397),(1520,0x6b831c144097),(1521,0xff06702fc1760a3),(1522,0x1e00c205102480fa079),(1523,12349390871),(1524,0x19802a013008a042),(1525,0x7803a80f2044),(1526,0xbe03e00f006b),(1527,16711483540),(1528,0x1fe0f8078037c1b60ce06102b813c044),(1529,0x5d0278136095),(1531,0x3a81bc0dc06d83141760a2),(1532,0x5e02a4132094),(1533,0xea07301fc0f806f),(1534,0x7f03c81ac0ce038),(1535,0xea0658314144092),(1536,0x1e00e605d01fc0de03a),(1537,0xbf05980fe067027013005801e00e004000c004),(1538,0x17807c03a815006a),(1539,0xd082e00fa06b),(1540,0xb201f40aa04d),(1541,27985420365),(1542,25301065757),(1543,0x1d60db06602f81780bb),(1544,0xf806b03500f804d),(1545,0x1da0dd06d8354170094),(1547,0xeb06d833017c0bb),(1548,0x16007c0354188078),(1549,0x2c0070026011c05c02c00e004000c004),(1550,0x160038013008e02e016004000c004),(1551,0xbf05800fe01f),(1553,0xf006b01fc0ce056),(1556,14765695129),(1557,0xf006a01fc0ce054),(1558,0xbe02e8130018),(1559,12349350045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475635,get4 s2475635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d8c2ed81531475 0x28f41498bc310f2 0x30443e88a3907ce 0x1dd440a87f31002) (w 0x13242ac892f0e7a 0x1a0434e85ed0ee6 0x1ba446088a310b2 0x1b7c37286dd0dce)) (q (w 0x1bf423785570b1a 0xab4065855b0772 0x11bc07340cb80d6 0x54e1798af081cf) (w 0x2daa2acc3b900d6 0x11d437ec2f31356 0x32c035855908e6 0x24bc400406b8772))) (q (q (w 0xbec17c89628197 0x1a2c249869306b6 0xee401685790d7a 0x269c035881b0ae2) (w 0xd6e1dc806b1036 0x2f24037844f1255 0x124c55881ff0922 0x15c4016835b0f0e)) (q (w 0x7fe1dc806b1036 0x1ac1dc82f90f0d 0x14d40ff83630b8e 0x7fe03583b91036) (w 0x1a7437683271831 0x1f84169894b0df2 0x7fe0ff806b104e 0x115a1adc5430b8d)))) (q (q (q (w 0xd8e1c48b511272 0x1e44bb81710381 0xecc1b18c051786 0x296c17d82f912c6) (w 0xb842e084c90f9e 0x1e7c3b887390ab6 0x1be434e88b91136 0x20ec60486fb0bda)) (q (w 0x1f8416985ab0dea 0x15b42b888270fe2 0x176433885368383 0x1b4c43c809304d2) (w 0x260c1f3897d0656 0x7044f983638ffe 0x1dc439c855b0ada 0x1a74342867b0dde))) (q (q (w 0x1bd441d8c090df2 0x1fc43f082d30b56 0x39c1b141c1904e 0x1a1434e8c090382) (w 0x1bbc37c883b0cf6 0x7fc3f885ab0dea 0x1dc439c855b0772 0x1f8441382d31026)) (q (w 0xee40a980e780d6 0x70625686f482a7 0x150c17a811309c9 0x15c4442411383f6) (w 0x64c3e741138226 0x20ec264898100f2 0x2acc37a80970296 0x24bc51e84130906))))) (q (q (q (q (w 0x1e7c39c87f107ce 0x1a5c34184ed0ffe 0x7fc2ab86fc83ff 0x11cc41388131262) (w 0x206c116846f08ea 0x39c0a987870226 0x1162035c06b0772 0x5745f940e78ae6)) (q (w 0x117a089c459081a 0x4d416f41538746 0xbdc4ea806c83ff 0xd8e1d7845685bf) (w 0x172a256c06b0ba5 0x3c55a453782ba 0xb4c5884557801a 0x228c2acc5a70b56))) (q (q (w 0x155c560456d8dbe 0x15b42c6455796aa 0xee22bcc06b0ae7 0x1d5a338c4ad0b8a) (w 0x135451a8ad9062e 0x1b9435b86cd09a6 0x16340468b890dbe 0x117c22b8137023a)) (q (w 0x151c1e68bdf103a 0x208c22280750766 0x14443f187750e7a 0x1724125873a8d7b) (w 0xee433886bd0ddb 0x12b62bc806b095a 0x2d6a2bcc2fb1731 0x1cc2a943d187a2)))) (q (q (q (w 0x1c441c746bd80ea 0x89409a805a8e77 0xe1c08e845e8eaf 0x172a437c075002a) (w 0x144c3fe488b85f2 0x5cc3db48d58ff2 0xf361e6838e923f 0x1f7c4b3c9870f81)) (q (w 0x65e314819692ef 0xed431346298cda 0x22cc2b0872f0732 0x20ec36686bb03d6) (w 0x1bdc1aa818704ae 0x2b0416989cf0dea 0x13a44098513104e 0x1ad436341879036))) (q (q (w 0x1ac2bc43558ac6 0xee42a4854712c6 0x11622bcc4ad0ce2 0x61a313c0891716) (w 0x20843f084cd0376 0x1ac2bc8445095a 0x115c5ab845e830f 0x1fb429287f4895b)) (q (w 0x200c29287fa8af3 0x268e52487a08ce3 0x257457f81a10f05 0x24c43c1c6af0e02) (w 0x2c94248821a92bb 0x269e14e849317de 0x20624d5c4c5030d 0x25324e7c9d112ba)))))) (q (q (q (q (q (w 0x19ec459897d0322 0x25362ac86f51076 0x132c506c9a7030d 0x16bc3f74a1b830e) (w 0x144c5b34a3b8ffa 0x2d9a55ac7ed0f86 0x25343e287fb11aa 0x2941668a3b156a)) (q (w 0x64414e827704e6 0x1bd441d849b129b 0x61c50d8bdf08b6 0x28ee0c384cb1356) (w 0x1a7420a814b0905 0x169c37a86f90d0a 0x2f2c3aa8513040e 0x1f7c3ee87d70faa))) (q (q (w 0x2f7c51d871d0f0a 0x2b32103c9ab1436 0xcac0df86470566 0x126c253826b09aa) (w 0x1adc2f68bcf12a2 0x1b4441d889b0bf6 0x9644c386cb0d92 0x2f7c3d187750e7a)) (q (w 0x2834411881d0a26 0x20041f384cb0fa2 0x61c10387e30fe6 0x2d9c3e141bf9356) (w 0x26ac4e78bda840f 0x61c2658a0d030e 0x273e10d86e28567 0x273c249873b0e25)))) (q (q (q (w 0xd141a189db0b2e 0x10d452f8425095a 0x1c4e0c384cb030e 0x268a159c1bf0566) (w 0x230424d8191053a 0x109419b84a50d5e 0x61c506843517be 0x6fc389882b0a36)) (q (w 0x132c15989ab1046 0x10ec46341bf830e 0x1cee01d88728567 0x22b2463c4cb134d) (w 0x21bc1928bab095a 0xbec05c80dc9347 0x6244398a9904ee 0xcd44d18495031a))) (q (q (w 0x231c2848653005a 0x6fc4d582b30e26 0x207a0dfc187053a 0x8ca4edc4530a26) (w 0x2a2119c03d00e2 0x2836036807100de 0x20aa1d7c3af0a1d 0x81a51dc8230a36)) (q (w 0x2d9c3e4420793f2 0x286c407845309d6 0x26ac4088817102a 0x61c26581bf0fb6) (w 0xa744ab87a093f3 0x269c40780790322 0x20ec33d83f9014a 0x13dc0c385a70dea))))) (q (q (q (q (w 0xf9c40a89ab1022 0x1fac4fc87130ff2 0x1c4e0c384cb037e 0xb845c28ae90f69) (w 0x17142e585ed0b2e 0x2d9c56085110df6 0x132c40884f70f92 0x61c38989f90fb6)) (q (w 0x61e0df88151356 0x2c920dfc4e9130d 0x18243fa471381b2 0x9d24d5c7d50fe6) (w 0x268242bc58710ae 0x4cc05e49a1853a 0x6740ff40bd813e 0x2f413b827517de))) (q (q (w 0x1c443ab41ff88b2 0x2f605e827504ee 0xe8c5b18b4d08d5 0x7fc05e845f1272) (w 0xa740c385a30882 0xcdc1eb8366817b 0x1d5e61587f483ff 0x5da4fcc2a90b45)) (q (w 0x25620a2c14502ae 0x2f84212495987e6 0x77a50dc435084e 0xcdc57e4acd833a) (w 0x23f615488fc95d3 0x20da2ffc5ff0825 0x69c2534af18a3a 0x20418941a78a3e)))) (q (q (q (w 0x69c2ea4afd80fe 0x69e2ed8937106e 0x2b62027c229009d 0x1a2c0444ad9872a) (w 0x276e25189da8d17 0x16da0f9c05503e5 0x11bc5ac45b78536 0x2c2e1fa8bcc95ff)) (q (w 0x285a355c4050d55 0xcec47c4a1780e6 0x8ce012823291f3 0x246a07dc44101f5) (w 0x4449d491b8236 0x191e58f86469277 0x19233ac7730ce9 0x1dcc60e4065803e))) (q (q (w 0x276e2ad89da963f 0x285a546c4911519 0xbe45d14a1782ca 0x1c4e0098712965f) (w 0x2d4a4dbc0db136d 0xfa40324b3f803e 0x2c7e01a8b1e80cb 0x16725a6c6091005)) (q (w 0x1fb22cec4c50882 0x3c3604b538a26 0xd6e2e6835a8d83 0x1b0600680110d81) (w 0xd6a5abc4f71049 0x132c5804b5985f2 0x144c47384a7054e 0x22d2473c7ed156a))))))) (q (q (q (q (q (q (w 0x2e5c4d34ab58882 0x64447382f91603 0x20ec44d86cd1166 0x13dc2d486f50dee) (w 0x2f423a84730d82 0x1b045ac87ef05a6 0x1fcc05e847508e6 0x1ac40d08a9891cf)) (q (w 0x239c4d542e785ce 0x1c48888728d63 0x11d42398b5911cf 0x73414b49ab817a) (w 0x61445181b91582 0x110420a80850d06 0xf9c05f84c50b46 0x22b454c829d169a))) (q (q (w 0x2ccc3d488e2810b 0xf141e980851056 0x22b405f8163000e 0x2f44d58029132a) (w 0xa5e55e8630810b 0x17540b9860d0159 0x9ac1348a390906 0x260c4be8a7f14ce)) (q (w 0x1a142fd869d115e 0x18c437a86f90cf6 0x264c42b47a987ce 0x264e44c88a30c7a) (w 0x253445949ab8d06 0x2e5c41d8b0109ee 0x1ff416e82f90dea 0x11cc23a87a9018e)))) (q (q (q (w 0x20724a6c0bd010a 0x1a1c42c884b134e 0x22b40d080bf082a 0xf9c17c8b971532) (w 0x25344008a371046 0x2f423a8473010a 0x25943d4882a929b 0xf9c20a86850e06)) (q (w 0xa44ca88ad017e 0x1ff25a6c94d017a 0x26545a6880305ce 0x1ac4042894d0052) (w 0x2d645aa4085817a 0x28f2173c47308ea 0x265445680bf1356 0x2f2c3f182e70052))) (q (q (w 0xb9e14e87d70faa 0x1f8c45189a71315 0x22b405f84150d06 0x11d45aa82f9172e) (w 0x236a358c0bd08e6 0x2fc51e868710b2 0x265454c88ad0342 0x1f7c35880290fca)) (q (w 0x1f5c5e587d505ce 0x2052042c0bd010a 0x1f6c3fc87eb0f52 0x1ea43ff4085810a) (w 0x2f604287f10fc2 0x273a173c4930c4d 0x2e5c1438a5d0922 0x21405e88268c4f))))) (q (q (q (q (w 0x2f624986e2810b 0x6c01b8a4711c1 0x4400780c7051a 0x24d43608911000e) (w 0x168a00dca37001a 0xa3201bc441098a 0x1c2343c2871522 0xcba358c4910926)) (q (w 0x23862528a350672 0x139249ac2f5169d 0x117c49c83af0582 0x2bd41c48547107a) (w 0x124438c42c188e6 0x20f61c588b0875f 0x22c6039847505be 0x2b7a4a6c11900a6))) (q (q (w 0x25321d7c3af0236 0xcc4fb499585ee 0x158a4d5c0350062 0x13ec3a5425384a6) (w 0x24d456886c093ef 0x24d61f585cd148a 0x27d62b189f50625 0x297623a82f70b91)) (q (w 0x802548c3390949 0x1c2f24ad19542 0x11d416f45e59222 0x1d5e3ab87ea85bf) (w 0x2d362e88795134d 0xebc0078be31299 0x253445885e4929b 0x2145a683af0582)))) (q (q (q (w 0x3240514b4d8b16 0xf9c42640c9815e 0x1bc036801a909b 0x6e2ad86b10d22) (w 0x1ac617880d51159 0x15fc15e81cd1531 0x9c402780a3150e 0xf141e58151098e)) (q (w 0x3408d838908be 0x73443942718d62 0x9d426e821b0afe 0xa9c248827100d2) (w 0x117c1e28151098e 0x1ac4006811b0712 0x139415e88ac839b 0x290c13b804f0436))) (q (q (w 0x341e58389039a 0x1ac40a882a70922 0x5441778b0082a3 0x12442c580850036) (w 0x5464d38b4d0037 0x23ec52284750bc9 0x124c0a883af0b9a 0x5462c58085169a)) (q (w 0x208a0e6c5d10f29 0x1b342d382718cfa 0x16d438087051146 0x261a15ecbdf08a6) (w 0x276c263c92f0a16 0x2094415881f0fa6 0x2f7c0e682bd102e 0x2ad412a41cd82a2)))))) (q (q (q (q (q (w 0x21417988ad0596 0x86433c42bd8b16 0xbcc5cb82bd0402 0x1a3215ec58b010a) (w 0x732285c853140a 0x1e7215ec151057a 0xa9c15e867985e6 0xaf60e6858b010a)) (q (w 0xa7415e884f0dc5 0x73417988ad017e 0x22240c6858b010a 0x162c04281cd053a) (w 0x19f657586d6839b 0x1fcc3e18513098d 0x7343f587ef0fda 0x7360a88bdf057a))) (q (q (w 0x17e43328183127d 0x25c19c85e1126e 0x1a7451e84131472 0x1c0438386850d6e) (w 0x21f427884ef0e06 0x20745fd88f90b6a 0xf9c39e882b0f46 0x22c58f8412857b)) (q (w 0x264c52386830d2e 0x13fc28087310f2e 0xf9c15e873309da 0xce40c1826c857b) (w 0x28f420984d5012e 0x1c0c38086850d6e 0x20745fd887d1402 0xf9c39e882b0eea)))) (q (q (q (w 0x2944228276898f 0x1bd441d867b12fa 0x173415e84c70b4e 0x7342ad82a7120a) (w 0x162c04282ad02a2 0x272c2dc45f9888a 0x1a0c3808a3d0d63 0x211640b88151326)) (q (w 0xa9c48285cd0bf2 0x24122fcc3e7039a 0x96c3f9484f8b9a 0x1fac3fa85790fda) (w 0x7340a8884f0bf2 0x1b8c0bc826c8bf3 0x25f419580a50126 0x19ec53f88af1306))) (q (q (w 0x169c4c986f50d06 0xf9c15e84c7166a 0xa74422829d088a 0x156c2c58085055a) (w 0x7340a883e70bf2 0x291452e85e4857b 0x21415e83eb0b9a 0x1fd215ec1cd0b16)) (q (w 0x1fb43f9893512ba 0x5440e682bd0fd6 0x269a0a8c58b010a 0x1fe461184930036) (w 0x200200dc1511006 0x6c3fd867104b6 0x6e0a887f91006 0x17345228a5d018d))))) (q (q (q (q (w 0x22c406341cd87d6 0x7341d782c1129a 0xdec0be8628857b 0x261c106872f10ce) (w 0x1b3435d832b1166 0x21741ed83d91076 0x32c4bd86f50dee 0x1fec5ef88d51002)) (q (w 0x6c0e687fd057a 0x11140a887e70ff2 0x280200dc58b010a 0x180c4be40cb8b7a) (w 0xb842dd41518b72 0x13dc41a897c82fb 0x7363ab8811102a 0x83601c803b0511))) (q (q (w 0x277215ec2ef1539 0xa32160c36d063e 0x2cdc22c44c7831a 0x13f400d45bb88be) (w 0x16de21a85b68b7b 0x1c4c5f781891725 0x16f42db829d0f42 0x1744466401b8036)) (q (w 0xdb41d383e48b6f 0x131447543a786de 0x90e12182c88b7b 0x20522fcc98d1859) (w 0x6b40f04603965a 0x10d455c41e184be 0xf401c842c8c53 0x1da43cb85f68ce3)))) (q (q (q (w 0x15e43f545f78e62 0x76e0ed85a68af3 0x1c4e03980751079 0x4644ea805300d9) (w 0x27443dc40538e26 0x308c3fc47138f6a 0x7c4502806e8e63 0xb0a3cbc85303f2)) (q (w 0x20d613182170442 0x1ef241ec3830761 0xf241b347138e26 0xaf615082bc908b) (w 0x16c65ef88df0b61 0x21f617b82f50bc9 0xdaa458c2a1135d 0x2fdc01e8025154e))) (q (q (w 0x2d7246fc85308ae 0x115c5fb803d154e 0x122c247848d10a6 0x9457d49058036) (w 0x123c5528aa9007a 0x3c3384935891a 0x130446f46718022 0x1234247848b120a)) (q (w 0x24d400d49058036 0x25ee1a38b5c926b 0xf434f86330971 0x123c4a086910076) (w 0x92c2aa4633891a 0x54e0a985ee8497 0x122c49a89050236 0x50c03445558036)))))))) (q (q (q (q (q (q (q (w 0x1a649c846b0402 0x46c429845f0746 0x1234247848b00e2 0x155600d855500ee) (w 0x54e08d815310a5 0x123c245866f0c65 0x155600d85550976 0x1cc2f7cad10595)) (q (w 0x914474806e8cdf 0x904474459b8b36 0x166c5bb84b900de 0x233c12584b88b37) (w 0x17442cf424b8b36 0x12e408d85ef04fa 0x92c03b83d300e2 0x122c247848d0aaa))) (q (q (w 0x9bc2d1424b8036 0x108c20e82430146 0xf45bb847f0236 0x155412584b1079e) (w 0x12fc00d848f091a 0x12fc00d424b8036 0x168c0788042883b 0xd2421a82c10852)) (q (w 0xb060db84b881e3 0x98c56e804f0afd 0x12e42f789390362 0xf141e9811b0796) (w 0x11fc014871b079e 0x12345ca873a8053 0xbbc5a443cb891e 0xa423683cb001a)))) (q (q (q (w 0x122c247848d0aaa 0xa6125801b0976 0xa408c81650cdd 0x6c2aa848f0916) (w 0xdac1d483e48053 0x9403888df0056 0x6c246848b007a 0xf639587ee8057)) (q (w 0xae015848f0035 0x1a2125c2f51689 0x3422f838906fe 0x92c009811b10a6) (w 0x5d2034c01b0052 0x107401543cb985e 0x1234037402b80d2 0x11cc00d85e5079f))) (q (q (w 0x27ba015c0290056 0xa745c8441d8552 0x1a423985e50847 0xa400d848f0056) (w 0x1a629d8b768057 0x12ec2e683eb148a 0xae014801b0056 0xfae08c82f70cdd)) (q (w 0x11d417b8a03091e 0xa600d80290056 0x117c22b813710dd 0x12c61c58b308057) (w 0x1a209fc13f0dc5 0x24ac03740698976 0xb42d145558922 0x304c21f82a9105a))))) (q (q (q (q (w 0x10fc59580b90552 0x5d409c813c805b 0x3400880248273 0x117c2488666804b) (w 0xa1209ec4730712 0x5d614e88731536 0x2bb459287170b95 0x42124c1b90492)) (q (w 0x115a2cdc47308ea 0xcd42cd89a30de6 0xc9412481ad063e 0x194c0ba818d0076) (w 0xe9a016c02d053a 0x269c016403b9546 0x26dc54c402d877e 0x21b45a08a1b17b2))) (q (q (w 0x2ce2016c02d08de 0x5d65988953091e 0x15ea0d6c2f91705 0x14ec42f424985f2) (w 0x1a462e688688ccf 0x119c16d82190591 0x16ec02b8b0c8433 0x23aa34fc4ad071e)) (q (w 0x1ba379c43b097e 0x1bcc016471b891e 0x206c2768826805b 0x1cee4288a368e57) (w 0x258c51b86b910c9 0x20b605a82188d73 0x21462748a850b19 0x2072429c1130b95)))) (q (q (q (w 0x1afa434c823164e 0x123c036486d8a9a 0x14ec2e948cf891a 0xb42e948df8b92) (w 0x5d22a2c5450b8a 0x11bc03b834d00f6 0x89c11489b480f7 0x8a6561860082eb)) (q (w 0x1504482c1190bc9 0x24d65778aa10a86 0x676130819d03c5 0x14da0f1c2f31269) (w 0x85c2bf42618d7a 0x169c40a453789ca 0x4f6249813c926b 0x139405a894f14f9))) (q (q (w 0x1dc1c4802b00e2 0xbd420f402b8926 0x1c6e246871a929f 0x268e266804306d5) (w 0x12024dbc2f9083d 0xc9c5f549cb8732 0x21642d389d893ab 0x276636f86e51146)) (q (w 0x26da4eec00f0e75 0x344ee4a03805a 0x11d42398a030b36 0x120c19d8a2693bb) (w 0x208c40087bd11c2 0x169c5e889d915ee 0x216434e8773126a 0x1b9437388a30d9a)))))) (q (q (q (q (q (w 0xfd458d858d0dbe 0x8b45ef851108de 0x24d64ea89dd0a9a 0x21ae4b7886b15b1) (w 0x214435c895b07b2 0x3400780190d1a 0x277428889350b36 0x11cc01683f5088a)) (q (w 0x217441346b988ea 0x16c41e8692926b 0x2c820f8c1f103f2 0xb2c16184550762) (w 0x1b242b083d703e2 0xbd441385091262 0x24ac19a84e90f0e 0x206c41088130a26))) (q (q (w 0x2b0441341f1805a 0xdcc39786bb0dee 0x204c0f887e1157e 0x13a4495840d16de) (w 0x1ae4016881b1042 0x5bc0b5874a83e3 0x1be434e84810906 0x2dd41018827125e)) (q (w 0x1ce458d87bb03e2 0x8b4410881b0ee2 0x5ae01686b90f0e 0x5ac0b7c3271269) (w 0x5ae01686b91042 0x7c617b81191541 0xdcc4de886310c9 0x152c4b1811908be)))) (q (q (q (w 0x208412586bf0a22 0x21920fcc02d104e 0x217437b86bb10d6 0x441194203937a) (w 0x250449380188467 0xb7c2a58153146e 0x92c247848d0d7e 0x1cbc00c42df805a)) (q (w 0x1156502850b0d12 0xdfc22a8be31731 0x24ac5ef802d0a9e 0x116422b8373081a) (w 0x142e3cb8ae488ab 0x254c2a7c3cd0d7d 0x115402c82db0a16 0x4642c686df0d6e))) (q (q (w 0x5ac16f845708b2 0xbd429c4455805a 0x14e6008873a8a17 0x1afc1e3885b1345) (w 0x2c6c29c80710646 0x7c4016816b05be 0x11545ba82db0a16 0x100c0ec83c285bf)) (q (w 0x2c8c233826711fe 0x7d40cd800f0456 0x20b20ecc2db0a16 0x7c40ec82df0236) (w 0x142422a8b7508c2 0x153c22b41d99636 0x7c61998331005a 0x7c4202877f08cd))))) (q (q (q (q (w 0x5ac0ec833317be 0x15841ec820283b3 0x204c28989310d92 0xfd4222882703f2) (w 0x206c41084e902d6 0x4720ecc02d03b2 0x15e02b838300da 0x7c61e483210b75)) (q (w 0x5ac22c826101cd 0x57447941f583b2 0x12cc2dd869f051a 0x1afc436854b091a) (w 0xc941e641f9805a 0x194c35e84611662 0xcd435f81f903ea 0x5ae0ec816b005a))) (q (q (w 0x5aa0ecc117119d 0x5bc0b541f593aa 0x5ae01681f51042 0x11cc0b583af0bc9) (w 0x122c0b5416f88ea 0x7e617c8bac83eb 0x163436f88a30aad 0xb438c8787146e)) (q (w 0x80e23a847302d6 0x24ac2068abf0716 0x80a115c16f02d6 0x13c1138491136a) (w 0x5ac2278b751792 0x166c0068202844f 0x11d40b7822b044e 0xebc08e416f88e6)))) (q (q (q (w 0x2e34073420380e6 0xcd44958203120a 0x5ac41f808908b2 0x152435f408982de) (w 0x265411940e7805a 0x80e0b5813d129a 0x89e03a83891661 0x3c51b801117c9)) (q (w 0x2654006422b92c6 0x21c42544233827a 0x643938bc084cf 0x444b18a370806) (w 0x4f44a689950406 0x11840b5802d075e 0x1cc25887188033 0xb6e2488b8c8407))) (q (q (w 0x169a16fc4a51029 0x70640984f70382 0x89c10182db0455 0x5bc044802d0032) (w 0x4f448d401982d6 0x13c5b64203875e 0xb6e05a8bb08457 0xc861f2834f1345)) (q (w 0xb6c19085470055 0x102c21782030456 0x2c6c00c8015016a 0x2245ba84610a8a) (w 0x660b5802d02de 0x89a044c71f14a1 0x250c3da413d827a 0x80e4a187ac82df))))))) (q (q (q (q (q (q (w 0x1c62119c3af0465 0x5ac00c83218662 0xcc4193802d17e2 0xc8e23a84730032) (w 0x3419ac549136d 0xb423984750646 0xc840b5432382d6 0x258c489893a8643)) (q (w 0x4f4193802d171a 0xc8c190816b0662 0x5d4287413d8032 0x5ac19180e68643) (w 0x151c0158b7481cf 0x10a015c00d143a 0x100406b803b05b6 0x22422c80c90146))) (q (q (w 0x39c0158075022e 0x2d411981870642 0xccc19181f5027a 0x138a00cc16b0032) (w 0x1040f0402b84be 0x6cc146403b853e 0x6cc126408985f2 0x90416140c985f2)) (q (w 0xbd4143828d04de 0x224192806e81af 0x11bc38b80d7157e 0x1a8a06bc40d1636) (w 0x27c437340e785ea 0x12044e1845a822f 0xf5c08b8591104e 0x2ca4147804306d6)))) (q (q (q (w 0x39c17c828703f2 0x6406b871b00d6 0x11bc38b802d08e6 0x24cc3c340d79636) (w 0x11cc23a8a37005a 0x35c2cd800f0d1a 0x22206bc47508e6 0x1bc2378c290e2e)) (q (w 0x7bc06440e78662 0x1bc0738b7504ba 0x35c19880190a86 0xb406b83271686) (w 0x15fa064c47508e6 0x12f40db888306ae 0x102c115825d0ca6 0x150c49580b516ea))) (q (q (w 0x11cc23a80c9001a 0x12f403540d78032 0xd4410e857e81cf 0x194c0db84b9049a) (w 0x2dd412e854305f2 0x5d43a441178032 0x2c0c088805b04ba 0x45c1998bbf13ce)) (q (w 0x3406b85431466 0x39c064847308ea 0x2112064c02d0032 0x80454f40d787c2) (w 0x4f60f8845e822f 0x25aa0b5c1b116f1 0x3245774175885e 0x12520d9c0c910a6))))) (q (q (q (q (w 0x44c1468325031a 0x14ec2a18541120a 0x6453582550366 0x30a4064845908ae) (w 0x44c26f8aee8227 0x1b8a0d9c0c908ae 0x234c5bc873f04fa 0xe845a08255091e)) (q (w 0x1aac22c8c2908ae 0x2c4c0c4827883df 0x1aac0f7865317fe 0x44c1d080750366) (w 0x64073845708b2 0x62089c0c9005a 0x2dd4064818983c6 0xc7402141b38226))) (q (q (w 0x35c0cd836b0806 0x2cc408e8a0d03e2 0xf8458d846116ea 0x114206bc46310de) (w 0x2d45bc816b04fa 0xbec05480d70ca6 0x118c00c888b0b96 0x2ec402140d788c2)) (q (w 0x78e1b3836b0806 0x15bc0f181751651 0x150405482fb0b92 0x39c06b853b0a86) (w 0x118c064802d0032 0x2c6c089846116ea 0xf8405440d78366 0x222c2e5857f14ee)))) (q (q (q (w 0x2f6426340a98032 0x137c2a08495095a 0x8ac10f80a90a76 0x35c19884050312) (w 0x44c2318b7508c2 0x324016801901ce 0x2ce08880b28153 0x7ca064c3390bfd)) (q (w 0x155206bcb75089e 0x9743a441138926 0x1f420baca1300b6 0x3220d9c7bd0dae) (w 0x5cc2d287b107e2 0x22f400e8313056a 0x13fc49b85e10c42 0x22f400e80510422))) (q (q (w 0x5bc57b84990366 0x1a742f687730406 0x1ba4460863710b2 0x164436f86e50dce) (w 0x1b5c55d86508193 0xa3c06487bb0f9e 0x2e3c3a48627049e 0x444166845d09b6)) (q (w 0xd7c0ba81230166 0x23405a848b0812 0x44c193833100de 0x14d422285c10926) (w 0xebc00c80e71562 0x5dc016846f0152 0x2a452584751852 0x2ce054801901ae)))))) (q (q (q (q (q (w 0x2e421e813901e9 0x3c012896d163a 0xb40598787000e 0x222a059c47508e6) (w 0x2cc00c80a90a6a 0x20fc48284588193 0x170c05480b30192 0xa542c886df1146)) (q (w 0x2c74007802d12c6 0xb9c064883f1852 0x14da06bc0a90166 0x62207ac3e10712) (w 0x44e06b8b750166 0xa3c149819d14a5 0x18c437a88b90b22 0x258c51b802516aa))) (q (q (w 0x284c07a84930192 0x39c06b8b7508c6 0x640548535005a 0x5842e5402d8226) (w 0x1b458480b50146 0x124c24880b3005a 0x6600c80a90a6a 0x6ba016c32b132d)) (q (w 0x68414640a98986 0x1abc51e884b017e 0x15344a740b38d06 0x35e05f857a8193) (w 0x7ac28b83bb09ad 0x105420c8959067e 0x1b7434086df0d6e 0xbe406b40f58cba)))) (q (q (q (w 0xcbc32a80f501af 0x13a44a389cb14ce 0x1a0436f88c10946 0x1634373869d0dba) (w 0x1f9c3ea87590e42 0x28f207ac01908de 0x1b7434080d781ae 0x44e06480f50b1a)) (q (w 0x1f1438d808d132d 0x254419582f9173e 0x1b7c4608bc7010e 0x44c51c875d0b1a) (w 0x1b9c34e877301ea 0x326064846f0b1a 0x3243f780d70ff9 0x11bc2c686dd0d02))) (q (q (w 0x35c3fd40c98032 0x1b7434080c90fda 0x32600c846f0b1a 0x126c24c8a390059) (w 0x1a14460869912a2 0x1f3c04684150d06 0x9245cb871b017e 0xf9c3cf877105f2)) (q (w 0x208427487f10ffe 0x64064846f1036 0x196c12b8196805b 0x23844c3856302f6) (w 0x21c4a385131096 0x1fb43f787eb09d2 0x216436686df1182 0xe9a043c58d0dca))))) (q (q (q (q (w 0xa6c26684430086 0x2fc17c8287172e 0x21c5328a3d066e 0x163436e868108e6) (w 0x21e00c802d08de 0x158c19e82570cc1 0x28d4274832b07b2 0x2f1c51c89bb10a2)) (q (w 0x1f9c3fd87fd11aa 0x1dcc04387f90e4a 0x230436688590d3a 0x163436f86e50dce) (w 0x21e237802d0032 0xbd405988a317d9 0x1fc4410881b010a 0x204c00c846f0ffe))) (q (q (w 0x6a016c02d010e 0x6401680878846 0x1fb445287f2805b 0xe944f340b38fe2) (w 0x2c841f1857f009e 0x46c47482c5047a 0x2e42027c54305ea 0x1fcc16980b3051e)) (q (w 0x299416e40b38faa 0x1b7c36e88a30d02 0xa3c19b85910193 0x35e0db8b911106) (w 0x1ffc41387a90fc1 0xf3c02780b301ae 0x11bc01680e7091e 0x24cc3f9404f8032)))) (q (q (q (w 0x248c16e40b38fda 0x3d619c85d481af 0x68400486750f79 0xa343e8828f0536) (w 0xcec4a881f9050e 0x8b440e88151472 0x2abc60d4113817e 0x1dcc0898a391812)) (q (w 0x22bc5328a3d14fe 0x228c2f486810d3a 0x1b7437388c11132 0xf9c11686df0dca) (w 0x156c2c682f50166 0x2ce00c802d009e 0x2cc3fd89331001 0xcec42040b388de))) (q (q (w 0x1d6c53284811586 0x1be433d86850d3a 0x209c1f3892f0dea 0x206c3ff88130fe2) (w 0x8b405987710f3e 0x13c01680190ab6 0x7ac08440b388de 0x18842c383f312b2)) (q (w 0x9ac13480f48213 0x24dc084863d0826 0x22ec56084f509e6 0x22e445186370d02) (w 0x3d616986df0dba 0xa543e1803b0f5d 0x1fcc07a85910526 0x1d643f687eb0faa))))))))) (q (q (q (q (q (q (q (q (w 0x1ef207ac7210f12 0x260414380c30536 0x8b43f1826905f2 0x8ba061c097017e) (w 0x252c4e58a391586 0x8b431e80c31306 0x22bc01a88a307ce 0x2072061c33b1132)) (q (w 0x1dcc06187dd0f52 0x1a0434e8603147a 0x1b7437380c91146 0xec3e440c38dbe) (w 0x42649e82930f6a 0x111407a80c30b19 0x2cc042802d00d6 0x30e027846f0032))) (q (q (w 0x1644149803b0f89 0x25b437a87b11172 0x2cc04280c305ba 0x11bc00c804f00d6) (w 0xd5c48c404f805a 0x91c11f88cb0972 0x6c1ad85cd0976 0x640168543009e)) (q (w 0x1a9a027c48b005b 0x124403740b38bd6 0x295c3f940c3811a 0x6401683af0faa) (w 0x11bc01683af010a 0x4242c840f58032 0x42630186f51172 0x25f451e8ac30165)))) (q (q (q (w 0x2264340869d0676 0x1b7c36e86e70192 0x16344b687850eaa 0x2428186468167) (w 0xa3414981a10eb6 0x2fc2678b970fa2 0xbe40618a390c62 0x2243b988af07ce)) (q (w 0xd419c8a3d017e 0x228c2f486810d3a 0x1b9c06488c11132 0x156c36f86e50dba) (w 0x1ac07a81090166 0xebc0278085066a 0x64237822d005a 0xb41d780850b1a))) (q (q (w 0x35c00c846f009e 0x13c01683af010a 0x6a004c01908de 0xb400480190916) (w 0xb601886a68013 0x2d52027c89d14a5 0x1b0451b85e50f52 0x2423780c70032)) (q (w 0x2ed2004c47508e6 0x150c2e9406b954e 0x2417c85c90b96 0x2ea2043c019010e) (w 0x105c3ae40b38362 0x1c3a061c0350062 0x1aa44a840c7819e 0x2b2c18440c98eb6))))) (q (q (q (q (w 0x2a0c45785630ac2 0xabc51281a8819f 0x18ac336893f03d2 0x9ac13485d9000a) (w 0x1b4c135826914da 0x46417b82c481af 0x46400b85ba81eb 0x15042f2801787d6)) (q (w 0x2bbc17985c90ba6 0x1fca084c0870012 0x44e08480190de2 0x174c35f88d70dd9) (w 0x24dc10a87d08273 0x2b241958bb90166 0x22642f6875b1306 0x1b9436e86e904d2))) (q (q (w 0xf9c2c889710dbe 0x1f8c3ba873d0f46 0x234c2478b1482df 0xa5414987bd0fa2) (w 0xb840b7881c82eb 0xbec51b848d02ea 0x21c004853b0b96 0x44c08480090272)) (q (w 0x5be24786e28273 0x4e608486f10271 0x42409c86f11001 0x129c54880d68273) (w 0x1ba435b88590bda 0xecc36f86e50dba 0x1afc2a9858d0a26 0x1dd439e87a31046)))) (q (q (q (w 0x35e40e881507ce 0x5d640a88c906cd 0x110c0ba83271305 0x1b9444c8859018e) (w 0x15bc28881870dbe 0x28dc17d85c90b96 0x200408487e301ae 0x21c00c81130272)) (q (w 0x1ef206bc4450012 0xbec06b893d018e 0x136206bc087146e 0x20dc56c81e90a52) (w 0xcac00285d90cda 0x1cf43d189831586 0x1a7413582690eea 0x1b9c44c86b70c7a))) (q (q (w 0x207440a83e70dbe 0x4243f180d70766 0x111408981391002 0x42435640058b1a) (w 0x341064005800a 0x163206bc2fb1756 0x237c2e54005800a 0x44e00482f30213)) (q (w 0x2dea059c0b302dd 0x152c35f80b304fa 0x25f405282fb12c6 0x1f8431886f50cf6) (w 0x209c3f881090226 0x21c00c80050ffe 0x1cac26a40b38012 0x1bdc2e586bb0a22)))))) (q (q (q (q (q (w 0xb2c16681e51296 0x258c08c82f701ea 0x209c40d80870012 0xbcc2e485d30a82) (w 0x14059808515de 0x1792002c0090032 0x14e1798af500a6 0x2ce00280870012)) (q (w 0x172207ac06b1661 0x19aa089c5cb15c6 0x2f6417d8a37001a 0x1405981130d16) (w 0x2d4209cc009010e 0x117c49c81111426 0x151c00c8227107e 0x17142e981758712))) (q (q (w 0x2409c854715ea 0x21209cc0b3000a 0x1405981390916 0x5c33840058032) (w 0x14043800902a6 0x2160068670802f 0x5840ae813d1119 0x21c04281090167)) (q (w 0x180a084c009000a 0x164436f88911146 0x144400b8287051e 0xcdc05989f30212) (w 0x21c04280db111a 0x2b1209cc0050012 0x58454640d181a2 0xe14235814102ba)))) (q (q (q (w 0x640ae845908be 0x21c04281390226 0x2cc2042c0050012 0x15042e941398ca6) (w 0xbcc57785c9027b 0x1fba0a9c0850012 0xdfc57f417793be 0x62603a834d00f6)) (q (w 0x62403a83c90271 0xf444f986bf02ea 0x15fc0e9827a8273 0x2c4c08e8aab032f) (w 0x65a08ec04317e6 0x2d8c235850d0282 0x10c08e84591272 0x9fc1bf83c106d6))) (q (q (w 0x223457f8ba501a6 0x1d40438aa50272 0x5d40c481870032 0x2141e889f30d7e) (w 0x2160a98009000a 0x5a08ec4b71609 0x4f4004808700a6 0x241798aef0b92)) (q (w 0xe441da8840802f 0x4340b9805b0912 0x115c22f87bb1272 0x21940f4837301a2) (w 0x1dc4002800916fa 0x1aec16981470f3e 0x18c437c869d0dee 0x21441380170fc2))))) (q (q (q (q (w 0x4242a9855b0032 0x258c05989f30a22 0x206c00280870012 0x141a28053810a) (w 0xdfc03a807a8167 0x14c00b80b315fe 0x6640ee407b800a 0xc3c148824f0f9e)) (q (w 0x1eec2f6817312c2 0x9fc14186fb0d26 0x18c41698ba501a6 0x2bfc1c3807b030e) (w 0x27cc17080b3111a 0x21c004805307a2 0x209c00b87e1000a 0xd240024053810a))) (q (q (w 0x14440e0882080f7 0x21441380090d7e 0x27cc29a807b066e 0x258c002805305f6) (w 0x2d4203dc085010e 0x44449c846b06c6 0xe24455883f044e 0x2ce00c8af50a8e)) (q (w 0x1ec44681610225 0x21400b80b312c6 0x140048053010e 0x9425f80f4800b) (w 0x152c430800d001e 0x242e485cb0b9a 0x64014801b010e 0x15c1c74017800a)))) (q (q (q (w 0x342dd8b31001a 0x2a94554897a804b 0x16fc25f8b7702d6 0x6c04380090b9a) (w 0x5e00b80050032 0x235c008800f0049 0xa400d80870012 0x5e00b80050032)) (q (w 0x16ea012c2070fe5 0x1d400d848d03b2 0x140048019002e 0x5e0da8a988013) (w 0x1400d848b0011 0xbcc2e440058032 0x1b341eb89fe8013 0x1c488804e8033))) (q (q (w 0x9601287ee809f 0xaa421f8b7101f9 0x4bc42340538176 0xc9c57440578126) (w 0x1a744c18a0f0902 0x1b7437388990d02 0xb8c53840758dbe 0x6ac0ef407b84a2)) (q (w 0x1cc440140858332 0xd1c1ef836a810f 0xfa41f387f68167 0xee207ec3f901eb) (w 0x11dc2124109800a 0x11ec002847e821b 0x163444784a88223 0x4f652785a68273))))))) (q (q (q (q (q (q (w 0x2cc29e83ad0afd 0x3f43f840b387c6 0x1dec04d826c8283 0x11240c98395062e) (w 0x126c24c8a5b088e 0x1bd4377883b0c4a 0x2ad43e685a71566 0xfbc39a876d0f36)) (q (w 0x51e41184cf17be 0x54e55a841d134d 0x167a0a3c1471032 0x6f454b41758982) (w 0x126c2b1817b0412 0x61e27c861a82f7 0x6264158a3b0b69 0x26ca0cbc98d0f61))) (q (q (w 0x13b4403419981ea 0x1ccc415419d901a 0x66407a87e68353 0x66643a800501eb) (w 0x6ae2dc887f14c9 0x4fa0d7c92f0fd9 0x1b6a04ec6e3013a 0x9dc13a88d3091e)) (q (w 0x25f447180a5017e 0x120c34c867b0d0a 0x10443de87f302e6 0x22b40c2809c827f) (w 0xb8413989af1532 0x228c2d585b9059a 0x6ce34a88930d2e 0x6cc497848b103d)))) (q (q (q (w 0x1b6434886971146 0x29417081508367 0x54604e86e3115a 0xaf41788b7b000d) (w 0x5445cf81b111a2 0x1ebc30487ad091e 0x6cc24181730f7e 0x4fe34886d9027e)) (q (w 0x4fa0a8c8970d05 0x10d4400413f883a 0x6d621a8a788367 0x65a0dec6090fad) (w 0x9d420e82cd138a 0x6f401480fd014a 0x1b6409f81b3036a 0x2bc31941b594f2))) (q (q (w 0x6f644c8697032e 0x23f4245892f123d 0x16ac1668275037a 0x4fc0d9867b0dea) (w 0x120c25d8a790d22 0x6ce0da88990d2e 0x4fc0d984351005 0x6ba0d9ca790d22)) (q (w 0x120c34b88a30916 0x1f9c47e87af02e6 0x12ec09f81b30fe6 0x154234413f8db2) (w 0x6ce14e813e835f 0x18f20dac0911515 0x177c30880ad0126 0xfdc109812f073a))))) (q (q (q (q (w 0x22641f485ab0b4e 0x149c269412f9146 0x2e8446941bd86ee 0x288c0ab83ca8383) (w 0x16d20abc2a9137e 0x74e195806580ca 0x4fa0ecc0ab07f1 0x170414341dd854e)) (q (w 0x12e20efc2a30ede 0x6ec02741e393da 0x3c0068b0e809f 0x163436f88a30022) (w 0x28dc2f288e712c6 0x3444a8582801b 0x258c0278a530526 0x272c1fb400d91ce))) (q (q (w 0x24444a2800c801f 0x1d3c1d34007800e 0x55c069835c801b 0x9d2008c43911fa) (w 0x2d4c3f7404f853a 0x79617d800682af 0x16e20f7c5c71051 0x3e20f8c5b50472)) (q (w 0x28ac069899d02b2 0x189437740f98082 0xbec0b5800682b3 0xfa4559416b85f2) (w 0x7d614d8a2283e7 0x11e41a480a9000d 0x4f441141f988ee 0x1a09ec17317be)))) (q (q (q (w 0x20aa101c53f0a7a 0x1bc00342078b4e 0x2082036c06d00e2 0xb84486406f8a2a) (w 0x82654485a680e3 0x19ca0fec1fd0591 0xa74592807302c2 0x6260c48814841b)) (q (w 0x5ea10ac479000d 0x24840f6417b89f6 0xdf4274828b10ce 0xeec2d286350cd2) (w 0x2a2c2238a830136 0x1c1431c86b70d9a 0x2bdc2da81810e02 0x236c28d88dd0bf6))) (q (q (w 0xcb4011889b07d2 0xbbc57041ed8656 0x87e24589a6843b 0x89e28e89fb0ac1) (w 0x1af4115c3d30221 0x1b2116c5c90b8e 0x98c2bf40b18162 0x8ce0068424845f)) (q (w 0x1a11cc0b714a9 0x8f653d8a4b1092 0xb8c17282cf1735 0x93e27687ca8493) (w 0xe2128c2a704e9 0x150c42f403981aa 0x1b206ac0070222 0x2f6406b40a38146)))))) (q (q (q (q (q (w 0x95e1bb8b8081af 0x9762a38549000d 0x1efa12fc4771679 0xbdc003426d8e26) (w 0xa0e2e8897e84df 0x27320eec1dd0982 0x2e40aa428b8876 0x16cc22089cc856b)) (q (w 0x77c52442cf8552 0x20240a387fd01a6 0x51e1678825000a 0x255a0efc43f0b45) (w 0x63459242cf8172 0xf9c46142db8512 0x1f9c49685a685bb 0x5cc3de42e79002))) (q (q (w 0x51e0a387b885ef 0xc762da89651801 0xc861f48399120d 0xc8e1a284370855) (w 0x1fac3ea81570049 0x37600980dc804b 0x47a009c013023d 0x2340364015802a)) (q (w 0x27e04f806c811b 0x1b208dc11b00d9 0x36403640af815e 0x45608a806c81b3) (w 0x1b2085c10b00d9 0x2d4036410f821e 0x2d608a866e80db 0x15a08fc15f04c1)))) (q (q (q (w 0x27445234057803e 0x98607a82e682af 0x69a025c04b02f5 0x123c10d417b95ee) (w 0x10dc07c41a7891a 0x4bc57340f9853e 0x302c601412f9132 0xbf41ce85a68437)) (q (w 0xb9e2c886df1146 0x188a17ec0ab0b25 0x41c1da83dd0c86 0x2440938ac30902) (w 0xfdc1968449088e 0x19ec312869d15ce 0x156c37a86ef0df2 0xdf2192c7d507d2))) (q (q (w 0x111c0da810700c6 0x1f92031c3e90892 0x17e459f859d0a56 0x18c31c86970e02) (w 0x2abc49b86210cca 0xcac192892f160e 0x156c38e87850eb6 0xfa41fb8ae707ea)) (q (w 0x84c4c241b58fc6 0x16ac2d38397076a 0x1bd445d84470902 0x226433d86250d2e) (w 0x6cc3ed81b50cee 0x1f8c2ad871d0f0a 0xd2411941b587d2 0x10d445a8043097e))))) (q (q (q (q (w 0x6ec25189a68467 0x9a192c5130fba 0x9645128313029a 0x26343d640278526) (w 0x644139829b029b 0x9c16686e70d3a 0x16cc32486e90bda 0x121219ac7550f0a)) (q (w 0x13ec2ae82d9025a 0x23b419a86a509f2 0x1b7c45182930e3a 0x17b401386e70d3a) (w 0x16cc3f086490dd2 0xc943aa87850fbe 0x9e3ef851d0a3e 0x19240c8895f0fc1))) (q (q (w 0xb3441d88b91166 0x2c444b386eb0d96 0x6ec12c80270fc6 0x2af42ac40278fbe) (w 0x167c22084c50f5a 0x11040a6412d8b42 0x1f041928976829b 0x1b3434e814d116a)) (q (w 0x2c442ac86f70df2 0xa7409685cd0fbe 0x27da096c7e30fb6 0x25dc2b38ac31472) (w 0x226c366869d034a 0x96438187050e0e 0x1f043ef831d0a36 0x110415188b5006e)))) (q (q (q (w 0x1f943ed871d0eaa 0x7b41fb41a5825a 0xfa44d287030cf6 0x224c0da831c85b3) (w 0x1eb40b984830d2a 0x1f6409687e5034a 0xa2a096c7d50036 0x6d609681a5853a)) (q (w 0x9e3ed87c1004e 0x6d40138b870259 0x9c1df812c804f 0x4b6249806c804f) (w 0x6d6247848d00d9 0x168a192c1b3004d 0x1be434e829d029a 0xc943f18b110b4e))) (q (q (w 0x283a013c027097e 0xe6c450414d866e 0x52192c4810906 0x4a19ac0a102b6) (w 0x15f20adc33502b6 0x1eda19ac4bd07c2 0xa443de433d89da 0xa4419e434f8fa2)) (q (w 0x5521a7c34f049e 0x14e05c843f00a6 0x55614980370e55 0x93c1a7828f17be) (w 0xd440aa87d086a3 0x5561a7828f17be 0x1fea1a7c4ed0fd9 0x14042fb435189da)))))))) (q (q (q (q (q (q (w 0x123406c435789da 0xd760d9801a86b7 0x15f417d83c500d1 0x6b429d86671152) (w 0x229a034c4bb0b9a 0x13b440741ad82aa 0x2a41ac857e86bf 0x1c101823f03c2)) (q (w 0x12f44d788d102c2 0xa64054c1b116f6 0x1caa0f0c4e70e46 0xcf4214843512da) (w 0x123c1ad8349122a 0x69c140816e847f 0x12f40f082030972 0x123401c42818e46))) (q (q (w 0x106201cc48f0502 0x2fc2ca86dd0d02 0xa040d9872a8503 0x5543918039066e) (w 0xe611f835103c2 0x142140c1b30e45 0x13fc4cb804d17d2 0xc404c83f10a02)) (q (w 0x22ec20c84130ee6 0x22f434e801d05ba 0x1b7437388b90d02 0x93c140872b0b2a) (w 0x8fc1a881e102aa 0xb84387401d866e 0x67400281a90b72 0x1b744498681141e)))) (q (q (q (w 0x55420e872b0b22 0xe411f835103c2 0x6a200ec337003a 0xa1c17082fb112a) (w 0x1cac01c81e102aa 0x6a201cc7230366 0xb8417d827d03c6 0x26405a86ac8133)) (q (w 0xe42ca86dd1126 0x7840aa81b30e56 0xe639184bd091e 0xe410182c1000d) (w 0x123439184bd003a 0xe62d985ce803b 0x85c1108a9f08b5 0x228c01c81a904c6))) (q (q (w 0x1cac0aa85910dbe 0xcd41f0857f0502 0x78400e80770a7a 0x7639184e7097a) (w 0xd7a01cc1550b1d 0xac45d74099803a 0x11240a58097126e 0x27f424187730c7a)) (q (w 0x52e31c83ef082a 0x52a0f0c4770429 0x1a0434e85ab0426 0x1b7c36e86e71146) (w 0x78e1f489928297 0x2ab2101c14b0b19 0x8dc25242158536 0x2c1c1ab42218952))))) (q (q (q (q (w 0x8fe16b88a6846f 0x13fc29586e1046d 0x224c04586df1146 0x26604c858d0dba) (w 0xad211bc2d715a9 0x1d42c6424f854a 0x10f421b834f06a2 0xcf402087230992)) (q (w 0x6a4002819d12da 0xd041b742638132 0x1c14383e1162a 0x132401d8085018e) (w 0xcf439182a50082 0xd42042c26312da 0x1a1419b8345141e 0x116c1f086f506de))) (q (q (w 0x132401d82f301ae 0xcf415280410e46 0x6a4002819d12da 0xee04282630132) (w 0x7845a080d1000d 0xeac09b8468810b 0x2142198b730486 0x6b422d8351059a)) (q (w 0x67448484ff0296 0x228c04c81a9000a 0x21601d80390dbe 0x17402f806106ad) (w 0x2141a740d189fe 0x674484833d025e 0x1b7c04c81a9000a 0x8dc068803b0072)))) (q (q (q (w 0xee1f781a28073 0x264a01cc96d0071 0x5cc2418697053a 0xfd400d819d07d2) (w 0x7601c872b003a 0x741a7843b0b79 0x7601c872b0e46 0x27e2042c43b11d5)) (q (w 0xcf42208723098a 0x7601c872b003a 0x1e0a01cc26f0b91 0x147c5784099980e) (w 0x35e099815a81a3 0x782099c491015d 0x6762e285c705ea 0x236a0d4c8f50ea5))) (q (q (w 0x24720d6c9a5133e 0x2c405142378986 0x9be166804e84c7 0x9ba140c5d11331) (w 0x270434b42b1814a 0xb0651d8814856b 0x205441185131039 0x25bc114865485bb)) (q (w 0x1e4c1f785af0412 0xb3400288050eca 0xa7413b80a512be 0x1b5c07d87b48453) (w 0xb3411487f904b2 0x1f2414e895f04ee 0x17b437c869d0996 0x64425f88ed0df6)))))) (q (q (q (q (q (w 0x217437a883b00f2 0x145c28c881711da 0x12fc16e84530a26 0x3ec3fd422997be) (w 0x1edc16787ed0b5e 0x132c3e582590dae 0x9dc052895f059a 0x17b424d8191053a)) (q (w 0x23b437a86fb1076 0x2f7c25f82dd0452 0xb844e480e48453 0xb3436b830d0386) (w 0x64413b8273014a 0x18742f6829d00f2 0xa4437a86fb1076 0x51c5ef85a702e6))) (q (q (w 0xb7426587cd1032 0x205a114c229097e 0xaa4029433593b6 0x16cc114828080a7) (w 0x1b8443f81a2867b 0xd064c681468347 0x1f7a1a7c2291341 0x3fc56085ad0f1a)) (q (w 0x18e4223844909a2 0xfbc24186971146 0x51c0b9834f0ffa 0x1440488191046) (w 0x14ca0a3c33d104a 0x8a445f41f983f2 0xb3407f88d886a3 0x2b042d684490fb6)))) (q (q (q (w 0x120c34b88a30c72 0xd3c0b987f907de 0x201427583510f6a 0xcf419a8005101e) (w 0xad40a34335828e 0x22fc3db4351931a 0x51c289822906a2 0x77a19ac2dd066a)) (q (w 0x54453243518546 0xd5e19e882a82a3 0x1f441acc16b173d 0x29402782cd143e) (w 0x1a8433d85ed12fa 0x1ef43f984830d32 0xbdc379835b883a 0x51c1148357083a))) (q (q (w 0x16640064357866a 0x361468287096a 0x172c00681a717dd 0x8a420e80430b8e) (w 0xf52006c3350a22 0x1ac2e086f70032 0x9f436c859f08b6 0x1c1a38b7917be)) (q (w 0x3417982f905f6 0x8a4288841d0086 0xa041ab8147066a 0x444125400d8452) (w 0x120a00cc07700e6 0x10743d58173056a 0xd5c19a8147001a 0x1ae0b588b0801b))))) (w 0xa0c1148335001a 0x6c229001a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089179),(3,13825851550),(4,0x8003fc1bc0bb),(5,0x15602b815403e019),(6,0xf907803a80de057),(7,0x1600aa01540a404d),(8,16711868569),(9,0xda051827813809b),(10,0xda061827813809b),(11,0x7c839c17c0a3),(12,0xff07383581760af),(13,0x7c83981b60d4),(14,15704498285),(18,0x3c01d40e606a02e8150054),(19,16711630906),(20,0x7c836c1a80bb),(21,0x1e20ee05f02bc1540a9),(22,0x13805c01e00c005c024010),(27,0x7c83c4170099),(28,0x2000ff06f03381760ae),(29,0x15602d815c03e019),(30,0x5001e00d405402600a803c),(31,17716936713),(33,11275534473),(37,0x1700b201c40dc02d0138070020004),(38,0x33204c0160070020004),(39,16711647380),(40,8120729636),(41,0x7c8354132088),(43,0x4c02100f406602c0110054020006),(45,13691617436),(49,0x56829411a035016c0aa04c02100e8038015),(50,0x1a10bf01fc0b60550210054020006),(51,0x18d00e006002a012),(52,0xff07c83c41d80e7),(53,0xff07c83a01ce0a9),(54,0x6a8308144095),(55,0x1f00f003f81e00de06b),(56,12818833529),(58,0x2f20e8044016c0ae055),(60,0xb201f40d6024),(61,0x14001d80bc052019),(66,16712007893),(67,0xfe07803981ac056),(68,0x7f82bc146096),(69,0xbf01fc0ce02f),(70,13020446739),(71,0x11602b007802e015),(76,0x1f20b803f81f40d6067),(78,0x1a80b80540288130097),(79,0x610288136095),(80,0x610288136097),(81,0xc2051026812c094),(84,0xf1076039c1700a9),(86,0x11400e006002a012),(87,0x610288132095),(88,0x61028813a095),(89,0x3c41d00e70678334160088),(90,0x1d40c205f02ec14409f),(94,0x7582e0150094),(97,0xab03580aa007),(98,0x11600f006002e012),(99,12751986841),(100,58829577011277),(101,0xfe06b033815c0aa016),(102,0xd70610288132097),(103,0x5c02a807103701b00ae0550270078038006),(104,0x6200e206f0338078020006),(106,0x1fe0f9078835819c09e),(107,0x6d026c12e095),(108,0x6b8308144097),(110,0xd60518278130097),(115,0x7c03c41d20db),(116,0x1f00ea07301fc0f006f),(119,0xdc06a8310132097),(120,0x1f20e8073835c1a80a8),(121,0x1700a9050026412c094),(122,0x6d03581a8053),(124,14429790361),(125,0xf9074835c132095),(126,0x15406d03580aa014),(132,0x7c03a41cc0db),(133,0xc2051027c13a09b),(134,0xff06c035c19e0c6),(135,0xc205d828813a09b),(136,0x6f835819c09e),(137,0xff07c03ac1bc0be),(138,0xc205d828813e09b),(139,0x3fc1d40bc05d82b81580a2),(141,0xdb06102ec14409b),(142,0xff077839c1ae09f),(143,0x1fe0f0075039813e09b),(149,0x19d03f815c0a404f),(150,0x758354184095),(151,0x6840fa05b02a8060020004),(152,0x34803c0100074034014),(153,0x758288132095),(156,66527366266918),(158,0x7803a80e0019),(159,0x7c83c41ce0b8),(160,0x5501f00da06b03500f0014),(162,0x37017e0bc04e8268130094),(163,0xf907803a80e006f),(165,0x5e40fa06d02d815c098004),(166,0xab031c0b6057),(168,47834460635204),(169,16712032409),(170,0x7502a00da039),(171,0xbf81fc0fa06702b8154020004),(172,3121499),(173,0x6d0270136097),(183,0x7382e0150094),(186,0x10007c839c1700a9),(187,0xf006a01f40f2054),(189,0xb301c40ce04e026010805801e00e0048020004),(190,0xbf03f81b80ce026),(195,0x3080710368070020004),(196,0x17e07f03c01cc07c),(203,0xb00358130056),(204,0x6b03500fc053),(206,0x10007f83b81ae0bb),(207,94569275629730),(209,0x7f02b814803e019),(210,17047691477),(211,15503384725),(212,0x2c015602d815c032015),(213,0x7f02b815408c03e),(214,69826572509222),(215,0x6e83681980ad),(217,16712081639),(218,15503892629),(220,0xe605702a014e0a2),(222,0x2d406c035819c0b604f),(223,0x17003881b80d6029),(224,15503909033),(226,0x5982c8128033813809804201c00a403c01c009004000c004),(230,0x3f81e00e606a01980ae014),(231,66526292648004),(233,0x1a10bf01fc0b60550228054020006),(234,0x7482f0152094),(236,0x15402a814803a019),(237,0x1e00ea07301fc0fa06c),(238,0x7f03e41ce0a9),(239,0xf90740354170099),(240,0x7f837c1ae0ae),(241,0x1a105c01f40b6055),(242,0x7f833817e0ae),(246,0x6940fe071033816c0aa045),(247,0x2000f807702f80fc078),(248,25636626479),(249,0x7d036016c0aa032),(250,14429962393),(252,0x1fe0ee073835c1aa0a9),(254,0xeb05e02ec14609a),(255,0xe806c03100a2047),(257,0x1f40f206d02d815c098004),(259,0xbe03f80fc06c),(260,0x7d036016c0a404a),(261,0x26007001e80c405c028),(262,0xf907302a014409f),(266,14295728281),(268,0xcc05d82b4134094),(269,0x1a10bf05980fe07d033813805801e00e004000c004),(270,0x7582ec15e09a),(271,16712032424),(272,0xb3019c08c02f),(273,0x4001e20ee074034015c0a8),(275,0x2e016603881b00ce04f),(276,0xf907803a81d206f),(277,0x77837c1ac09e),(278,0x4001fe0f007503981ac0be),(279,0x7883b81d80e806802b81580a8),(280,0x1a903881b00ce02f),(281,0xf9078039c1ae098),(282,0x17e0b301fc0ce02f),(283,0xe705c02c0152088),(284,0x1ba0d805c0274132088),(285,0x6a40dc03e01800bc054026),(286,0x8003fc1d60d7),(287,68727597367325),(289,0x5e02ec15e09a),(292,0x1c40a203f01e80ec00c004),(295,0x1b00d50548270132088),(296,0x7c82f0152094),(297,0x17003881b80d802f),(298,0x6b026c130097),(299,0xd605b02580b805801e00e004000c004),(301,69827377873003),(302,0x7f83bc1d609e),(303,0x10007f83c41ae0cf),(304,0x1b40d606a01b00ac014),(305,0xc20510274134096),(306,0x7802fc1620ac),(307,0xbe819c08c026),(310,0xfe0780398130018),(311,16711319613),(312,0x2e00f005401f00dc06c),(320,0x7f03e41e00e8),(325,0x7f03e41aa0b8),(331,8389091353),(341,0x8003e4152099),(344,16710606869),(345,0x7f03e41e00d5),(349,0xa703c81b80ce038),(350,0x7c82ec15e0a9),(352,0xfe07803980f806f),(355,0xdd05f02ec15409d),(359,14295531673),(364,0x7f038819c0b6055),(365,0x7302e0150096),(366,0xf007503980f806f),(367,0x16607301f00dc046),(371,0xfa07902b815409a038),(374,0x6b82f817009f),(379,10201563169),(382,0xf205502900e003a019),(383,8523849849),(388,0x71027013006201e00e004000c004),(397,0x15602b814807e01f),(398,0x17e078039817407f),(400,0x7902d81540a204d),(401,0xde06b833c132096),(402,0xb001b409c02e016004000c004),(404,0x2fc15603f815c0a401f),(407,0x14402a013008a042),(410,0xf907803a81cc06f),(414,0xf907803a80fe06f),(415,0x146033013808e042),(416,0xb003e41e0070),(423,0xf907803a81ae06f),(424,0x7c83a01aa099),(426,0x16b03881b80d8030),(428,0x7f83a01ce0a9),(429,0xff07c83a01ce0d403e01c40ae020),(430,0x7c83c41b60d4),(432,0xfe06b033815c0aa032),(478,0x33a07f03801a80cc05b0290078020006),(479,16711852201),(498,0x78034419c0cc),(526,16711999641),(527,0xff07c03c01dc0be),(528,0x1a502b8154042019),(536,0xf906e035c1aa0c4),(562,14832845012),(563,0x6602ec148094),(592,0x2280550298070030015),(638,16711868585),(644,16108069098),(661,0xbf01fc0ce04f),(665,0x7383781ae0d5),(680,8120508441),(684,0xbe03c017407d),(687,0x58028007103780f8070020),(694,0xbc83c017407d),(697,0x7802e80fa079),(700,0x1fc0ea07303500de054),(704,0xf107582ec15a0a9),(708,28723265586),(713,0x7902a8148070014),(722,0x31a042011004800c004),(728,0xf007501f4078024),(731,0x7f03e41e00d7),(734,16712081624),(746,0x30a042011004800c004),(747,8121057348),(748,0x312042011004800c004),(749,0x31204c0160070020004),(750,0x322042011004800c004),(751,0x32204c0160070020004),(752,0x31804c0160070020004),(753,0x33204e0170078020006),(755,24093122670),(756,3481897),(757,0xab015c02a013),(758,3547457),(759,0x1d40be05d82b814409a),(761,3252489),(762,2924887),(763,0x7501a809c04c01700b003c01c),(765,28253503538),(766,0x32a04c0160070020004),(768,0x30a04e0170078020006),(770,0x31804e0170078020006),(771,3514715),(772,8523849787),(773,0x6f035c1aa096),(775,3252501),(777,3252503),(779,3350807),(782,3449113),(783,18858582072),(784,3186971),(786,3383643),(788,0x7c835c1700a9),(791,3449129),(792,25502392379),(796,3416411),(798,27985068082),(799,3219787),(800,3383611),(802,11476992165),(804,25233924137),(805,94569275646117),(811,3219781),(812,3252549),(818,3187019),(828,0xff05d82e01520a3),(829,3449173),(830,0x17d01e00c0052019),(831,2891897),(832,3383639),(834,3449175),(835,0x3e41cc0be05d82b8134096),(840,0xff07c83c41ce0b8),(846,3514721),(856,0xbf03e40fe017),(857,0x17c0b202e00fa06b),(858,3383659),(859,3416427),(861,3481963),(870,3481969),(871,10201563257),(873,27716632626),(874,0x2f807f03e813809803f016004000c004),(875,0x14001e00c0052019),(876,0x7c839c1aa0b8),(880,25636626463),(881,0x5c02a0144094),(888,0x7502e80fa079),(889,16711999701),(894,0x2000ff078833817609e),(895,0x17c07f02e80fc07d),(901,0x6c035418809d),(902,0xda06c03541980c4),(904,13758865594),(917,0x7c03a80f006d),(923,0x6b03500f8053),(929,25300672537),(930,0x1a809c04c025810805802200d8054024004),(931,0x7f03e81b807c03c),(937,0xab016c0ae016),(939,0xfe07803981a8054),(941,0xaa01540a404d),(943,0x33016c09604701d8088036004),(945,0xb201ac05a029),(947,0x11a01d0084036017),(949,0x33a06e03601ac0b605201d804000c004),(951,17181909145),(953,2883601),(955,0x8003e41ce0d5),(957,0xb604c02100ec05802200d804000c004),(965,12349243453),(968,12752191511),(970,17181909161),(972,0x7f83e41e20d8),(974,0x5f02e01520a3),(976,0x1cc0d405c02a0148098),(978,14429765785),(980,68725315903547),(1047,0xb3031c0ce026),(1048,66525956866098),(1049,8388976681),(1050,0xbe05d82c415c0a8),(1051,0x31004e0170078020006),(1052,0x4e02100b804401e009004000c004),(1053,3449189),(1057,8523817019),(1061,0x16603881ac0ce026),(1062,47834460635156),(1063,0x7f83e41e20a9),(1066,0xff077035c17609f),(1067,0x15405e02e00aa033),(1068,3481959),(1070,8389533764),(1076,0x2d40f007501f00dc04a),(1081,16711467158),(1083,0xaa016c0aa005),(1084,0x156033815c0a404f),(1085,0x156033816c0ae04f),(1086,0x7f833817e0bb),(1088,15503909077),(1090,0x10007f83c41760af),(1091,3088681),(1092,0x7f82ec1700a6),(1097,3383679),(1100,3416405),(1101,3449191),(1103,0x184038014409c04c),(1105,3416445),(1107,68727597400120),(1108,0x10007f83c41ce0be),(1110,16711663766),(1112,0x7c839c17c0a9),(1113,0xb201f40e2024),(1114,16711876777),(1115,3088705),(1116,3449209),(1118,3514649),(1119,16712007833),(1120,3416421),(1122,0xbf01fc0a204f),(1123,0x7c83ac1d20e6),(1126,17181909207),(1128,0x7382e0152096),(1129,15503532182),(1132,0x7f82f017609a),(1137,0x15606b03500f8016),(1138,2916357),(1141,16712007896),(1142,25502392433),(1143,8120631328),(1144,22817710085),(1147,0xad016c0ae01a),(1148,0x7f033815c0a404f),(1149,0xff07c83c41d60de),(1152,0x7f03e81b80d803e),(1153,0xaa03580aa005),(1155,66526158405700),(1157,3448953),(1158,8523817022),(1159,3407993),(1162,15503909017),(1163,0x6f035c1a2096),(1169,3121273),(1170,8389599340),(1172,8389304397),(1179,0x30804c0160070020004),(1188,0x188038014409c04c),(1192,0xb201ac0aa04d),(1194,23622557721),(1198,0xf903f81f40d6067),(1199,16711647396),(1202,25636626491),(1204,0x2300290100064028008),(1206,991257),(1207,0xa20150096045),(1209,8121057316),(1210,0xa000f8070011),(1212,24764194924),(1214,0xaa015c0aa014),(1217,0xaa015c0aa044),(1219,0x17003881b80d8029),(1220,0x7902b8154070016),(1221,0x17c07803a817407d),(1222,2883609),(1223,3407897),(1224,0x25007101c00a404c008),(1225,0x1a105c01f40aa052),(1227,0x26010805202500e0048020006),(1228,17181909224),(1229,0xef07502b01560a2),(1232,16712007895),(1234,0xbf01fc0e2067),(1235,0x7c83ac1cc0a8),(1236,0x8003e41e20d7),(1237,56630687973383),(1238,23622836285),(1239,0x7382f81700a9),(1240,0xb881f40e206b),(1244,0x1640b001c40de044),(1246,0xbe01f40e206b),(1251,8389099552),(1253,23622950981),(1254,0x7f03e41b00b8),(1255,0xc205c02a0144097),(1256,69827377897575),(1257,0xe603f81f00f2071),(1259,68727597793336),(1263,8389599345),(1264,68727597834296),(1265,23622975513),(1266,27985420396),(1268,0x6e033815c0a4046),(1269,12349390911),(1271,0x7c839c170099),(1272,3514448),(1274,0x1c40dc06c01e00e0060020),(1279,0x17003881b00a0029),(1280,0xbf01fc0d6067),(1283,0xbe05e02ec14e0a3),(1284,0xeb05f02f01760af),(1285,69827377897579),(1287,0xab016c0ae046),(1288,0xed07502b81560a2),(1289,0x7883b41d609c),(1290,0xd606a016c0a8053),(1291,0xea06f82ec14409f),(1292,0x1b00b80548280132094),(1295,0x14003880f0052019),(1296,2679109),(1297,0x6b82f8170099),(1300,0x6702fc1760a3),(1302,0x2e007103601ac0ce029),(1303,0x30a055029808800c004),(1304,0x29406a0288130096042),(1305,0x75037c1960c5),(1306,0xb801c40dc04d),(1308,2883613),(1309,0xfe07801f00de067),(1310,0xab015c0aa016),(1311,0xbf05800fe04f),(1312,0x12801c00a4048011),(1318,0xab015c036013),(1319,3121184),(1323,8389599291),(1324,0xfe07d03600ec070019),(1327,0x7483781ae096),(1328,8389492761),(1329,2892123),(1330,0xab015c0aa046),(1331,0xab015c08a043),(1332,0xdc06b8354132094),(1333,0x6e035c1aa0c4),(1335,0x166037019c052023),(1337,0xbf815c0aa019),(1338,0x50007c03c01800a404e025),(1341,0x10007f83ac1ae0cf),(1344,0x17e03f81c407c02f),(1349,0xad016c0aa01a),(1351,0x14005e80e0060020),(1352,0x166037019c0ae043),(1353,24764194929),(1354,0xf906f035c1aa0c6),(1355,0x2600b00500250110070020004),(1356,16711663782),(1359,0x7f82f01760aa),(1360,0x5f02ec15a09a),(1366,0x6a82f0170099),(1367,25502392365),(1370,16711491737),(1371,0x5502280b004401c009004000c004),(1377,2883615),(1379,0x2f815403e815c0aa01d),(1382,0x1d00b805682a414c088),(1383,8120844338),(1385,0xb003e0130078),(1386,8389599292),(1387,12684599417),(1389,25502392397),(1391,0xff07582ec15e09a),(1395,0xaa016c0aa014),(1399,0x7f83b81bc0bb),(1401,0xbf01fc04201f),(1404,0x8003fc1dc0bb),(1406,0xa000f0070011),(1411,25502392349),(1413,0x3c01d40d603e81b40aa053),(1418,0x610288132097),(1419,0x75835c184097),(1420,0xeb06c035c18c0c2),(1424,13691756731),(1426,0xe605c02a0144096),(1430,0x17c07302e80fa066),(1431,0x7f839c1ae0af),(1433,0x5d01fc0f803f),(1437,0xd7061028813e097),(1440,0x6f035c1aa0cf),(1443,0xd60618278130097),(1445,0x6d03301960c7),(1448,0x3b81d80eb06502fc1740ac),(1451,0xfe07801f80fa06d),(1452,0x7f83e41e20af),(1454,0x1f20e706803181880a8),(1456,0x7682e015a094),(1457,0x6e82f41740ac),(1458,0x6e82f41740a5),(1459,0xfa07103701b0076029),(1460,68727597391928),(1465,0x6b8354188099),(1467,0x1dc0e8073833815c09e),(1469,0x78839c19e0a6),(1471,0x17c07803580fa056),(1475,0x7f83e41e20d5),(1483,12752117929),(1486,0xce05702380b804401e00c805c020004),(1487,15503704233),(1488,15503909015),(1499,0xda05e82e813c09b),(1500,0xce86140aa04201d808800c004),(1501,0x15406d03580aa044),(1502,92369178271801),(1505,0x166035819c05e029),(1506,0x5d82a813e097),(1514,0xfe07c03c01cc078),(1515,0x7f033c17e0ba),(1518,0x17807f02a00fc079),(1519,16108044397),(1523,12349390871),(1532,0x5e02a4132094),(1534,0x7f03c81ac0ce038),(1541,27985420365),(1542,25301065757),(1543,0x1d60db06602f81780bb),(1547,0xeb06d833017c0bb),(1551,0xbf05800fe01f),(1556,14765695129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b402782cd143d 0x169c13086fb014a 0x1ec43e2829d0db2 0x8a4275841d00d6) (w 0x143fd8335028e 0x341a7833d1006 0x361a7800d1002 0xb0c17882ef000d)) (q (w 0x5ae13785aa828f 0x8a60b9829101d5 0x92e14e84351399 0xec3a9807b1739) (w 0x1a8434285ed141e 0x263c3df42618d32 0x1fd40cc84411326 0x92c415828b139a))) (q (q (w 0x7fc532424b853a 0x7fe4c183270902 0x9be3f78a0b0fd9 0x208c40682d91029) (w 0x6c5ef875703b6 0xfe447687f283b7 0x1c0445187030cf6 0x21c0e689a501ea)) (q (w 0xeec0498744839b 0x111c51a81950632 0xb7c53783fd0892 0x7b431c86cd093a) (w 0x20ec33d889b0bf6 0xfa438187010e0a 0x203440a82c10312 0x62639e87d11046)))) (q (q (q (w 0x92c12d821f1031 0x269c19e41ed9046 0xa020f6c24b03da 0x62213ec01b097e) (w 0x133c0528a4f02d6 0x76c0f681cd02e6 0x1dbc25f826d0eae 0x9f42e8824b0502)) (q (w 0x111a0b5c5d1119a 0x6262f085a5062e 0xcba0e6c2690da5 0x20aa0edc33f1442) (w 0x7b6414882513be 0xda41b883490211 0xf642404281886e 0xad6248806c8507))) (q (q (w 0xb663b887391071 0x17f216fc327081d 0x16ac2d382d709fe 0x2034507880085f7) (w 0x163c45b8afc8633 0x290219ac279059a 0x275a1a3c58f110e 0xa4c19a434f803a)) (q (w 0xd5e1668afc866b 0x1df41ab829b04e5 0x1ba445e85ed01da 0x1f403f858d0dce) (w 0xcd61498335014a 0xd5e19a841d0f3d 0x20404184e90ac9 0x1b2c30e896886bf))))) (q (q (q (q (w 0x1df4052807d00fe 0x341af435786ae 0x11402e85f70ab6 0x11c030804900be) (w 0xd7c0d9879a86bf 0x1e7c245835706bf 0x1b341af4357866a 0xa3c1668afd0c9e)) (q (w 0x1e7c1ab827704f2 0x1df21abc48b066a 0xd7e14789ef0522 0x18b446080790f45) (w 0x11402e85f71482 0x11c030804900be 0x122c1ab819106be 0x6441498346808b))) (q (q (w 0x116022879f06ae 0x1df2023c331080d 0x2940728049806e 0xa744398277017e) (w 0x29040e481910342 0x1874040807d00fe 0x51a02ec64d0c5e 0x6140dc80770482)) (q (w 0xb843c2895f1532 0x2bf44ba82cd05a6 0x11602281bb00ba 0x11414782910091) (w 0x13dc5498568808b 0x1263cd80810106 0x1e7a022c7a3008a 0x29040c88045066a)))) (q (q (q (w 0x176022879f0526 0x1e7c2f486e50c91 0x1dca022c05d008a 0x187c075405d8cfe) (w 0x114153878080bf 0x122030c05d0f3e 0x1743cf80610d22 0x1e7a024c7a30f4e)) (q (w 0x1143c0805d03ba 0x1e02024c0490b66 0x1743cf80450c52 0x1e7c0228781054e) (w 0xac407e406180ba 0x228c1df87890b56 0x121434c86970cf6 0x1e0403f8083088a))) (q (q (w 0x18402e879f008a 0xefc3c040618f46 0x1843c7801b008a 0x11602e879f0092) (w 0x2c92024c66d06f9 0xfbc4d5405d813a 0x162c08480618ec2 0x26943bc407d8946)) (q (w 0x26ac1f78761000a 0xcc25488590e0a 0x13143b6407f806a 0x1f603e877100fe) (w 0x1fe01880350831 0x1a641a8898d0e99 0x6c03e807f0d0a 0xd409c407d8946)))))) (q (q (q (q (q (w 0x1f4040c7710066 0x99c476406180c2 0xd42e687750eda 0x179c255407d8066) (w 0x22b2041c033006a 0x12442dc82e101b2 0x1c14030875d0926 0x1da4254877910b2)) (q (w 0xcc01a80830a4a 0x1dc201ac07d0ef2 0xd4040407d8b1a 0xc40b9805e806b) (w 0x23343ae405f805e 0xd6040803500c2 0x264414889150e99 0xbc2d386f50c5e))) (q (q (w 0x13dc01a87650066 0x13f43a840618eea 0x6cc3b6406180c2 0x18601a876500c2) (w 0x8a43a8806b03b9 0xbc018841d0e9a 0x186401a8765097e 0x18403f875c8063)) (q (w 0x1f4018c0310d02 0x1a0448a80c280c3 0x1d6401a87650dba 0xa5402f406180c2) (w 0x1dc4030807d8e9a 0x17c3a640618062 0x1b74340807e80bf 0x1dc4069875d0b1a)))) (q (q (q (w 0xc43b8807d0062 0xd601a876511a6 0x17a40e38191059d 0xcc017858f0dca) (w 0xa4c03080310ee2 0xc43b880350ea2 0xd43a8829300be 0x3da017c0310ee2)) (q (w 0x8aa018c0af019a 0xce2e382cb02be 0x1b5201ac83b0939 0x111c28086070df2) (w 0xce4494837d0412 0x1a0a02fc045005e 0x2134532815103a6 0x1b842f1866d00be))) (q (q (w 0x23e42dc8a0103e2 0x24da02fc045005e 0x1142ed4061808a 0x1fe02285e080fb) (w 0x17f2026c0450099 0x1142ef4081808a 0xbc02285e28107 0x1140178600813b)) (q (w 0xbc02286048187 0xbc0228836819b 0x3ae01785d481cb 0x176207bc02f0b49) (w 0xbc2ee4109805e 0x5460178a2e8273 0x716022802f0389 0x71e0178045132d))))) (q (q (q (q (w 0x72601780450ed5 0x74e01780450779 0x1dea0abc04502ad 0x1b520eec02f008a) (w 0x2ee2115c02f008a 0x1141844267805e 0x1140bd42b1805e 0xb6022802c82f7)) (q (w 0x2a5a067c02f019d 0x11455b4309808a 0x1140324335805e 0x11402b4065805e) (w 0x1140c34057805e 0x9260178248830f 0x4ba025c0450095 0xbc10d412f808a))) (q (q (w 0xbc12b421b808a 0x1140684257808a 0x11419240d1805e 0x1141304325805e) (w 0xbc022818884c3 0x62602282d8805f 0x182022c04505f5 0x3ac03042d98186)) (q (w 0xd1e07b80cc85f7 0x7fa024c04d0091 0x147c12941ff8d3a 0xa1c0d0817c84a7) (w 0x1bc40d417d8512 0xd4600e85a680df 0xc4a037c00d00dd 0x92615883110492)))) (q (q (q (w 0x3920f2c2f903c9 0xac44fa43138c7e 0xd7e036840886af 0x2d020d7c059035d) (w 0xc4c1be436388ee 0x1b41068b468627 0xd9e06c8b24841b 0x7a60f481e704ad)) (q (w 0xa44114808f01d9 0x60c11d408f82e6 0x1cc08840ed8302 0x57c343418180ee) (w 0xf4c5ac86fd02c6 0x263a0b1c2f30b8e 0xfd407a82a71326 0x8a640688b5086a))) (q (q (w 0x8a61148ab50f65 0x8a611483bf0fd1 0x12fc2cf81b30ba1 0x269c403423b853a) (w 0x20340ab8a0104af 0x8a4394823b100a 0x7fa153c7f70496 0x201a0ffc67b0d0a)) (q (w 0x8a44028099043e 0x4fc2db4099853a 0x2034125829d0132 0x17443bb4099854e) (w 0x156c40689d1100a 0x26604c87e90496 0x6cc402895d04ad 0x26440688090452))))))) (q (q (q (q (q (q (w 0x17344cc40998496 0x261a09fc4c50132 0x8a43e3800d12f2 0x8a609f880909ee) (w 0x4ca12bc67d0b51 0x64411482770926 0x1bd441d82a91166 0x4fc40484f70b4e)) (q (w 0x1be434e898d0f66 0x4fc40484f70b4e 0x2dfc4004133901a 0x206040863a827f) (w 0x1041528239049d 0x8e6260806a8453 0xbcc46c80d71159 0xb4c027802701af))) (q (q (w 0x35c027424f859a 0xa9e09a815a81af 0x11a21b7c1810b95 0x7ec16384e50746) (w 0x22a2163c00505ea 0x73413042f58b9a 0x1f4439e84830d2a 0x4cc1f782f70996)) (q (w 0x205440087bd000a 0xca130c4bf0ede 0x242e3822d09c2 0x131413087e305e6) (w 0x231a019c8cd097e 0x3ec3de422d897e 0x257c13b82cd143e 0x20ec2f6849b0322)))) (q (q (q (w 0x2f7c51686cb0da2 0x208c26587d1103a 0x165c26284bf102a 0x6e207dc22d0066) (w 0xabc53a4261830a 0x1b4c24d82e1004e 0x13540d08a991112 0x226c35b85ed1096)) (q (w 0x1b2436386d11076 0x345ef8a2d0d96 0x20041f7822d103a 0x964019859701f6) (w 0x132c3e880050266 0x12fc40a84c51046 0x208a07dc9990067 0x8cc40082f706b6))) (q (q (w 0x21401980fb0b9a 0x22fa07dc41d0066 0xcc475422d8066 0x345ef83568467) (w 0x4f405580e3059a 0x2c43d88570b9a 0xa7407e875b147a 0x19ec34285fb1332)) (q (w 0x66417b898d0d32 0x10d421d88010fe6 0x1cf411687bd0466 0xcc00281330b66) (w 0x33a09ec0fb102a 0x1b3407e800b0156 0x1a6434d867b0d0a 0x1fcc3de833b131a))))) (q (q (q (q (w 0x1421d844113d2 0x66407d88151002 0x16cc11984350876 0x268440040cf9046) (w 0xcc002813307de 0x8ce01989a0845b 0x2c05580a702f5 0x19ec342889b01fa)) (q (w 0xcec19c898d0d32 0x200439e87f313d2 0x8cc45f87bd010a 0x33c27d84f9045a) (w 0x20544118033000a 0x2a3c12840cf81f6 0x29405582b101c6 0x1d6c51e800b134e))) (q (q (w 0x19ec34285ed01fa 0x1fcc24186990d42 0x208c067851d0e7a 0x4cc1f7813d05ee) (w 0x1ef44008815000a 0x21401980fb117e 0x2e01989a10066 0x3541f0884f0445)) (q (w 0x14d42e3818102ca 0x2c2e689a911f6 0xacc005c033027a 0x2314061889e8067) (w 0x10ec2de8032810b 0x33e17b84828067 0x35637081f101c9 0x3ee4158a3b02f9)))) (q (q (q (w 0xa8c07d841d1029 0x38418840fb8016 0x3b419a83fb01c6 0x39429182e90bf6) (w 0x19ec0d180c10562 0x38407d87bc81c3 0x1cdc41187f30e7a 0x1c242f687050066)) (q (w 0x1c0c3428753017e 0x200400580991056 0xfe4093844881c3 0x1c0431c87030cf6) (w 0x396196898281c7 0x1cf451d804b0359 0x1262025c8231056 0x13ec025833f0656))) (q (q (w 0x20ec411865f01c2 0x1a1418c87050d9a 0x19ec072873701c6 0x200400580990e06) (w 0x32070c0330fe6 0xaac17b40fb8916 0x261c3e884830ba2 0x13ec025881501f6)) (q (w 0x208c39e80e100fa 0x1a7438286cd1076 0x39439b80e30e0e 0x2c04c87030cf6) (w 0x12e01987f31002 0xeec40a848b10d1 0xc6402585210676 0x1c0c38086850d6e)))))) (q (q (q (q (q (w 0x2004411800b1056 0x16d407d82c08097 0x12e025800b1056 0x38638181ff0e0d) (w 0x260c1fc832b00c9 0x1a0c34288990e06 0x110421087bc80cb 0xcc3f980e10906)) (q (w 0x386383869d0e06 0xcc025800b04f9 0xcc005816b09fa 0x38e21a85bd0097) (w 0x19407086b111c5 0x131441580e31002 0x6c04c83e90096 0x6cc01987f30016))) (q (q (w 0x79c17d400b8096 0x1354134837906ea 0xce35a86d309a6 0x21dc2418173025d) (w 0x1c04383867b0d3a 0x214242404b8e06 0x24409381068133 0x2fc0328a3c81c3)) (q (w 0x92c2dc82e1115a 0xfd400d80f50266 0x2ad41368a73010e 0xfd40b585b7010e) (w 0x16d4245833c80cb 0x2c2a071c0650496 0x13c05283f90916 0x228c2d385ab059a)))) (q (q (q (w 0x38c38187010cf6 0xd72027c0650b6e 0x2b2027c04f07ea 0x11244c68a390122) (w 0x19ec312869d07f2 0xfa437a86ef0df2 0x3342d5860f00cb 0x1a5c2418a3f0602)) (q (w 0x16e40f886e103c6 0x13c099829d0096 0x58c004404f8496 0x269c2d840a58b9a) (w 0x1e840c8824f01c7 0x141fa88b5053a 0x1e6402784350022 0x13a008c04f086a))) (q (q (w 0xb8c07640fb8f32 0x3ac070837d0a32 0x183431086650186 0x52418b80650562) (w 0xfdc14189cb024a 0x1bdc4e388f107f2 0x1be434e86f50cf6 0x1894224809b088e)) (q (w 0x1b4c1f485ab0dde 0x4cc1f485ab0dde 0x1a741a0804f000a 0x26e07d85ab0df2) (w 0x13c070c005049d 0x38a04dc4410136 0x13143d080e10322 0x26c1fa87950b3e))))) (q (q (q (q (w 0x35a071c29d009e 0x142ac85ab059a 0x3b6071804f0b9a 0xb43da84f70461) (w 0x2440a48421147a 0x120c0cb83410506 0x189434e83f90892 0x1bbc37c867b0d0a)) (q (w 0x173407686f50dee 0xfa4008809b01c6 0x4602780050266 0xcdc25f806b16b9) (w 0xfdc193868514ca 0x1409983e90cf6 0xf5c02786f50022 0x1be434e81970902))) (q (q (w 0x169c273806880d7 0x35c245898a80d3 0x1ac2d582cd00d2 0x1a6008804f000a) (w 0x7941a68ba10859 0x153408e800680d7 0x1ac2e540918a96 0x44034806b8122)) (q (w 0x2cbc0f04091809e 0x13c03480910137 0x46008841d0022 0x221412f81e10071) (w 0x5ba027c5cd0073 0x1a6247848d015e 0x271a048c0f70cd1 0x224c60f40d782e2)))) (q (q (q (w 0x38e373869d0dba 0x1f9a076c54903c1 0x52c2d340f783ea 0xd4207dc6df1146) (w 0x9ac019411d9246 0x3ec2c640338c7a 0x4ac17382d8824b 0xfda093c5910dba)) (q (w 0x164436f889902a2 0x184099880b092e 0xb0a09ec7290422 0x8a46144149854e) (w 0x14ac10d4163887a 0x16ac182848282cb 0x1b7c37388a30d3a 0x5ae099880b0b1a))) (q (q (w 0x1f20b7c34507a9 0xa9c165417b89fe 0xd7a0a3c14702fb 0x4d40094047808e) (w 0x246048837a8347 0x2fe20d6c9cb065d 0xc1c0e541e78172 0x4f201fc483007e)) (q (w 0x1b942f4803f0326 0x5ac2c886e70d3a 0x1fc2f981331016 0xb5439482d709fe) (w 0x18f402b8592827b 0x228c2d384ff02a2 0xc41a1836c80af 0x405680fd086e)))))))) (q (q (q (q (q (q (q (w 0x13240b3805702f2 0xc9c19584830082 0x1b9c34e88991012 0x13fc03f860f00c2) (w 0xa9416a872905ae 0x228c2d3813d0f8e 0x202c4f085910dbe 0x606f816b0266)) (q (w 0x41fb84a107fd 0x169c27f807f0c1e 0xb5c36f88991146 0x1ca40b5859105aa) (w 0x37c099880b0fd2 0x83c109849e8003 0xfb405686110106 0x226446083f707fe))) (q (q (w 0x15e417842c8063 0x79406984770645 0x224c4b240fd83ea 0x16aa09ec5910dba) (w 0x58c000c80d0002 0x5ac2c886df1146 0x5ae099880b101a 0x1acc3718493100d)) (q (w 0xa6c40680010172 0x192436f88a31182 0x5ac3e381331016 0x202c14a88ee8003) (w 0x43d981730266 0x4ce03e89488003 0xbea0b5c645153d 0x5e6226837906ea)))) (q (q (q (w 0x1f820e5c24b1051 0x70407841ff804e 0x1d4c3f340f1897e 0x129c2888aef03c2) (w 0x68415e80290002 0x2fc45887eb1112 0x4415082f3050e 0x5d43ab41c18016)) (q (w 0x1a1444d81c10ba2 0x13dc15085a70dea 0x5d600580110fde 0x1ebc05f875301ed) (w 0x120c1708173050e 0x1a14449869d0b72 0x3de37a86ef0df2 0x1eba06ac52b01a9))) (q (q (w 0x1a742418173006e 0xb5c03e80d50e0e 0x3dc56d85ab155e 0xa8405287eb0496) (w 0x5d401487210002 0x5d40d9800b0022 0x3de248836681ab 0x124426e810f0591)) (q (w 0x6cc2bc825a82eb 0x4412587ed04de 0x3c43f541c18016 0x26f437b86cd145a) (w 0x1f0c02787ef09d6 0x13e00887ed01aa 0x3fc00c848f0bdd 0x189451684490fd6))))) (q (q (q (q (w 0x26f437b86ef0d9a 0x443f6800109d6 0x29200cc02901ea 0x643f7802985ea) (w 0x1f0c0e082f3009e 0x6606a800b0022 0x2c52014c2f30051 0x124c06a8b250922)) (q (w 0x6424582a30032 0x2962458018809f 0x124c06a829d00b9 0x66052804f0032) (w 0x1a1434e8753032d 0x17615f80a2809f 0x2c5a052c1a50031 0xbcc00b40d58922))) (q (q (w 0x5f45034017814a 0xbcc54c80f18316 0x47c00940f5814a 0x2245038687026a) (w 0xbcc00b80f5051a 0x22b2009c0a50052 0xdba00bc0a505e6 0xb2c55085ef1336)) (q (w 0x95418f80ee8053 0x10c2014c0290142 0x5c01480d9063e 0x29417980190026) (w 0x3c44564013843e 0x5e05282f31532 0x9040dc848b0401 0x236409b815b051a)))) (q (q (q (w 0x17ba014c2f3153e 0xb2c12081b90916 0x50c54c88ad02b6 0x29417981af0052) (w 0x1be2009c0170026 0xb342d586f5009e 0x3540508b1511b2 0xa1c05f86790922)) (q (w 0x29417980130542 0x45a00bc0010016 0x17bc0ad8055026a 0xaf433c8287002e) (w 0x29417980130542 0x64002828a8027 0x2c92009c29d0026 0xf200bc6e3041a))) (q (q (w 0x17b420e823b0472 0x6cc16986310df6 0x9c379800b0022 0x7a426940198026) (w 0x2d94207402989aa 0x4c1b28aad04ee 0x10fc15481df00a6 0xefc10f403d8172)) (q (w 0x1a744c687ae809f 0x4c01386310df2 0x54c029c00b0022 0xefc029404f809e) (w 0x2a5406e80168143 0x2a645eb816108fa 0x12940d0833710e6 0xc74381889b094e)))))) (q (q (q (q (q (w 0x111400c80130496 0x36027800d053a 0xc9c4af87110e19 0x20ec24d84990322) (w 0x2f7c07085ad0dea 0x23ac262800d0016 0x111405080530876 0x6a006c04f0026)) (q (w 0x5e00c8005034a 0x200dc0110015 0x2042006c017001a 0x1fac12c828b170e) (w 0x4400e82d304ae 0x4c01387c90016 0x28414e8019009e 0x2e00c800d0f6a))) (q (q (w 0x92006c0050001 0x2c55a804f0026 0x2c01e801b0032 0x2e00582a9006e) (w 0x7b2008c09b00d5 0x28a414640138016 0x11f43054017831a 0x5c051811b022a)) (q (w 0x2c3678826802f 0x6e14a87be8033 0x107a012c09d0d89 0xa3c15d40278016) (w 0x14444138287051a 0x68c16540378016 0x2a2c3f9403d8586 0xf2027c0050002)))) (q (q (q (w 0x1540ad4053978a 0x15fa035c5ef0402 0x2ddc1e28027106a 0x123425980b515de) (w 0xa340c681b9095e 0x10c059409b85e6 0x784088829b1642 0x2bbc2b88577142e)) (q (w 0x284429d88a90586 0xbcc143828d0372 0x2204ec09b0a12 0xb2c0af8aef0ad6) (w 0x142404e818b007a 0xbcc14680050136 0xde01b88148013 0x241798299050d))) (q (q (w 0x17bc03581488013 0xf40c78052807b 0x261798009000a 0x51c122818115dd) (w 0x24002807705e6 0x1cac53087ba807b 0x2c01e80d3104e 0x14c1a786ce80a7)) (q (w 0x2224147803d01a6 0xbcc00281470482 0x5201ec00900ee 0xb0c1658495026a) (w 0xa340448241036e 0x140048073007a 0x2c2e9400985e6 0x1ffc1f78446802b))))) (q (q (q (q (w 0xf600580050002 0x52a029c2210a61 0x4cc240406b89fe 0x7842e08a0880e7) (w 0x2c8424981748113 0x28a04dca130a0a 0x192c0588279026a 0xbe406c802b049a)) (q (w 0x124c2838a130a6a 0x1c2bb84dd0922 0x2cec08582628057 0xac23b816e813b) (w 0x124404e84db0aea 0x8f429a8a130926 0x2760058ad28057 0x1f44079813b04f5))) (q (q (w 0x2fc0e3829b016e 0x9ac3a98a671396 0x2b3c340869d0322 0xfbc36e86e712e6) (w 0x1f8c400858d0bae 0x1852050c9250246 0x1d4c06283390272 0x1a0c0b6826b141e)) (q (w 0x1bd437785fb039a 0xb4c1f789e5138e 0x1f8440987ff0b4e 0x37c0508739104e) (w 0x139c04d802b1426 0xae00580050002 0x209c3f082970f75 0x2494052c00b0143)))) (q (q (q (w 0x139c01580a50d9e 0x3da015c48b0136 0x122c216827f0926 0x26e0f085350b96) (w 0x2d4410b89170afd 0x172c43e802b09ca 0xe7c11740a58a6a 0x140528b4b00b2)) (q (w 0xd1400381610056 0x14d40f085cb0136 0xd14003816114be 0x14d40f085cb0136) (w 0x1eb2052c2f90137 0x25b45de87bd16d2 0x2940fa80a10167 0x16ac41340a18016))) (q (q (w 0x181c45c86f90b1e 0x9dc147844b0d1e 0x16407f809f033e 0x12441b9838d15be) (w 0x7ec16184e5059a 0x1dc24980a50142 0x14d400280010136 0x112a03bc00b0056)) (q (w 0x3fc2d5837302b2 0x7ec56f82cd09ca 0x1400081e10112 0x209c01c8aef0113) (w 0x26e00585350056 0x1be434e80f915a5 0x27e00587e10c62 0x209a050c2b504e9))))))) (q (q (q (q (q (q (w 0x2eda04fc00b013e 0x28c143827502ba 0xa6424880d9025a 0x27a052c493000a) (w 0x33a04dc0770136 0x163437380f90d3a 0x18c40f187d4813f 0x27c14c890f1146)) (q (w 0x26c0028001014a 0xb1c00340a580ee 0x124c2178363008e 0x29429a802b10aa) (w 0xec41a983d4808f 0x7442bf40b58702 0x2c84233827503aa 0x124c05a805b0162))) (q (q (w 0x2942c085350056 0x11dc002846500ee 0x1dc1a2810c80ef 0x242c347407787c2) (w 0x2b7c07f8089009e 0x215443e80070b96 0x22424880768113 0xac05280390136)) (q (w 0x79a01cc0470a6a 0x11e005881315ae 0xa4c324806b13ad 0x25b43da80470f92) (w 0x204c39688150ff2 0x5ac13c40478016 0x854059849300da 0x71203bcad5059a)))) (q (q (q (w 0x112419c80950726 0x12041498171088e 0x283c43c87531586 0x20043e8848307de) (w 0x14000804700ee 0x1b9442c85e90c72 0x1b9c34e86dd0d02 0x163436f88c111ca)) (q (w 0xce40298a9080ef 0x1624303844880a7 0x1d4c1f78097149a 0xcbc01a86988113) (w 0x1fc09986590902 0xe4c2404035838e 0x13fc4f282090d2e 0x26e16b80d6812b))) (q (q (w 0xd424e85f510f5 0x1fc32c81c7065e 0x11245618106806b 0x228c31c86990c62) (w 0xce450786830d0a 0x26c0308621006a 0xd61f780951066 0x1ce401a84930119)) (q (w 0x209c3ff87cf0016 0x402383f500ee 0x1e2a01ac00b000a 0x124c4e3806d0532) (w 0x209c0b187bb02e6 0x25407d40478016 0x25b438a80778b1a 0x25b43d840a587de))))) (q (q (q (q (w 0x11c052c6cf014a 0xe4245855b006a 0xd40b180050002 0x124424580390ab6) (w 0x9e405780a4806b 0x139424984910c8a 0x18e40cc844706e6 0x2b54166858d0dbe)) (q (w 0xa4c19c81c4808f 0x21ec0728a39149a 0x13c3e88ac3141e 0x11c40088150fe6) (w 0x2164340869d11ca 0x230444c86390bd2 0x1b7c37286dd0dce 0x1400085b30b1a))) (q (q (w 0x26345318062808f 0x5045dd80ad0656 0x1ca027c00b0fe2 0x2264340869710f2) (w 0x124c046804f0cee 0x1ea431086650c1e 0x26c419806100fe 0x12443f887cf012a)) (q (w 0x1ce441388130ffe 0x1400084cf008e 0x11e00585b30332 0x21ec2408aaf0265) (w 0x19ec34086970dea 0xdaa027c6771132 0x4bc0208683029a 0x12044c683d70f76)))) (q (q (q (w 0xf2039c00b0e72 0x18e443d8aaf0092 0x1a6434b86851146 0x13c5dd832b00e6) (w 0x1fc404a809b0992 0x1ce441388130ffe 0x66400280010ab6 0x28c2024c00b0b66)) (q (w 0x111c33289cb062e 0x19ec312860d1776 0x16ac37a86ef00ca 0x120c2408591060a) (w 0x25b409786970dbe 0x1ce09989e280cb 0x19603280770fcd 0x8c39081cf0e49))) (q (q (w 0x1324020807480ef 0x20043f980190b1a 0x14000807700ca 0x260a032c5b30332) (w 0x26c04a8327009e 0x204c3ff87f10092 0x11c0328739104e 0x122c01c80350332)) (q (w 0x1400085350056 0x2c267855b0b66 0xf9c39c805e800b 0x2c00281cb0096) (w 0x1a544d685aa8057 0x16e401581d30dde 0x133c2ad804b0dc2 0xae1f380050396)))))) (q (q (q (q (q (w 0x272c24083b70265 0x1c1c33d869d1306 0xb842dc81ab0e06 0x2c39c82d5182e) (w 0x17ac0f8802c806b 0x224c09583f9082a 0x5cc0b6867b0d0a 0x16ac4e386f50dde)) (q (w 0x7c4061403987ce 0x23e40ab80478dc2 0xe44030848b1026 0x401c82d5006a) (w 0x26c30481ff0056 0x1ce42ad87ff07ce 0x209c3f880050396 0x75c50c402b8016))) (q (q (w 0xa043e78585015e 0xfc0738491086e 0xc42f88497064e 0xf5c1cd849300fa) (w 0xb543dd8167060a 0x2634241848109ce 0x1a7400085a70b56 0x1c1c025862f1146)) (q (w 0x26c39c87030e02 0x204a018c00b0fe2 0xd6005852b0916 0x271c0b981f50f75) (w 0x1ce403082d50073 0x2c2dc82e10136 0xe600580388093 0x303c00083e90129)))) (q (q (q (w 0x1241c88039059a 0x16e41708035008e 0x72c30481ff0062 0xac00587f1000a) (w 0x2c00285cf104e 0xc600588128057 0x1fc201ac00b0f75 0x2c3ff40398016)) (q (w 0x12e00588268093 0x206a027c00b1041 0x2c39c405f8016 0x1f600587ce80cb) (w 0x1caa046c00b17a9 0x2c08940a58016 0x2be00581ee815b 0x3a2058c00b0311))) (q (q (w 0x274c025400b8016 0x9944d740b59046 0x2de0d88237159a 0x205fc45f0001) (w 0x130c05b40cf88ae 0x130c1ac40b78082 0x3765ee81ca81af 0x862070c58d0095)) (q (w 0x84184405980b2 0x39618a81da8043 0xba03bc07700c9 0xe14000401f803e) (w 0x39e2368000805f 0x2074c3890001 0x46400040ef88e2 0x3ce231800081e3))))) (q (q (q (q (w 0x207ac4610001 0x116400040f78236 0x622e800081ff 0x11a2083c4450241) (w 0x91c0fa410b888a 0x141a8410d8f4a 0x2a45b0850c8223 0xbbc38882990916)) (q (w 0x69c00389cf04ea 0xa145bd8161091a 0x1a054c48f0512 0x36c06c84250696) (w 0x5a40bc411383c2 0x8140f5858704d6 0xae415b830b061a 0x44208ac2e50206))) (q (q (w 0x4462c786df1146 0x34432b81ad1371 0xcac5618346822f 0x31452684488233) (w 0xfbc19f86630c2e 0x234403440c5876e 0x123c246829b162a 0x1a400e801880d3)) (q (w 0x36c01b411b8916 0x7840f280070b96 0x1f445e18118806f 0x21640e6869d04d6) (w 0x1b9c567809f120e 0xecc07086e50dba 0x243f1873d103a 0x1fcc1f48815000a)))) (q (q (q (w 0x2e5c059409f801a 0x79401b80b383ea 0x27e0028009013e 0x29400482f90165) (w 0x2d0401b40b3800a 0x29404f80b303c2 0xde08d8005003a 0xdc5ef80150479)) (q (w 0x27e00e86ce806f 0x18f4545826903b9 0x10f416f40b38c72 0x8940c88b6300a2) (w 0x36e10a82cf0172 0x73c36f832b0165 0x13bc39e83ef0b1a 0x243f1881d09e2))) (q (q (w 0x36c3f9800d003a 0x200400e809f0012 0x5b416c409f803a 0x57c08340b382e2) (w 0x3bc073800681b7 0x224c095804681cf 0x3be1b08048808f 0xda41d483c507c9)) (q (w 0x2dcc1a485330086 0x3da021c42f14d6 0x282083c4910926 0x3a406740a18926) (w 0x46614987d2819f 0x46e14988430f81 0x47e248812d04f1 0x5c05180db084d))))))))) (q (q (q (q (q (q (q (w 0x4b458c80d9068a 0x1f4a00bc42f0922 0x3fa06cc7bf0aa2 0x8206dc0011466) (w 0x36c206402182fe 0x2de14f80b681b7 0x601781070001 0x1d0c4aa8133090d)) (q (w 0xbe373869d02e6 0x45c18d816d0abd 0x1b9c34e86df1182 0x104c19c86e90bda) (w 0x45e2c886dd0d02 0x1d6a012c0250a5d 0x61c2b1412187d2 0xe744c141238562))) (q (q (w 0xc44105830c826b 0xcac0ee8a8a8273 0x50602380608277 0x1e9406981a100ad) (w 0xb40b9809880af 0x1d6c370863d012e 0x15c08680e68287 0xce40c1809080af)) (q (w 0x1d6c53284d509a6 0x1c0433d86850d6e 0x280447c80970e06 0x19402480ef0196) (w 0x32e34e809c8123 0x7c429583170625 0x1a7400783f7088e 0x226431c889303a6)))) (q (q (q (w 0x1b7c36e86e701c6 0x6a4062400f87d2 0x1fe450787530902 0x34451c8122818b) (w 0x99c31e826b0212 0x1a0431c8ac3018a 0xcac1fc88770242 0x734141889907ee)) (q (w 0xac41aa40c587d2 0x19ec09840298052 0xfa408081d90156 0x2b0c14180288157) (w 0x1a5c01986948053 0xd2014c3e90052 0x5c416880ab01fa 0x17c28980c90052))) (q (q (w 0xc41f4804f00ca 0xfa450a4029801a 0x3fc07880068067 0x1e92055c0e7019e) (w 0x1632064c10d04c2 0x4bc36f400f801e 0x224c1948126819f 0x3462c886dd0d02)) (q (w 0x14424c82110041 0x146067858c8043 0x7c401240cf80ee 0xfbc2da812b0652) (w 0x72012c6811126 0x83c24d40e38916 0x592077c5010b52 0x20409c40f1847e))))) (q (q (q (q (w 0x3c457982eb181a 0x228c07786e90bda 0x8d436f8c0b1182 0x1b7444986e510b2) (w 0x3be0dd80818b1e 0x3c640a8a011039 0x2fe07380e9017d 0x275a000c0f50001)) (q (w 0x14040bd40e789fe 0x21f407680ac81d3 0x16a056ca7b033a 0x50c47140ed81e6) (w 0x3fe29588990e6e 0x120a080c2f105d9 0x42647b87530ece 0xb3a056c0150159))) (q (q (w 0x2da43f240c98192 0x14ac19285a6821b 0x224c3728859046a 0x1404373869d0dba) (w 0x1b7c45185a70243 0x228c4728b2d021a 0x4362c786df1182 0x49e3f1813d1055)) (q (w 0x240c390410d821a 0x20ac5fe800e825f 0x444086400f8fe6 0x4c602887ae8223) (w 0x1fcc03a80f91001 0x10626481630082 0x444086800d0b1e 0x1c2c388810a80eb)))) (q (q (q (w 0xa64217827314d6 0x44403a80188273 0x272c04b81c68033 0x175c4b9883114ce) (w 0x27c1f787531472 0x1f44002800d1002 0x1b9c34e86dd0d02 0x43407e80758b1e)) (q (w 0xba04bc0190222 0x1d43b18037037a 0x230439e855b001a 0x1440e86df0d6e) (w 0x1ef407087d1102a 0x4440868019012e 0x642b6858e8033 0x6145f38752805f))) (q (q (w 0x3f416786e31002 0x3405c81630536 0x1fcc07e80c480eb 0x1a043f1800d00ea) (w 0x1b9c366869d00eb 0x163c36f86e50dba 0xbc00c8823021a 0x64409c8270812f)) (q (w 0x126424d82dd064e 0x540068037047a 0x45c0758122806f 0xce401d81cd0182) (w 0x1d4c5078a3910f6 0x1cf401b880107de 0x1b9436686df1182 0x1b9c34e86dd0d02)))))) (q (q (q (q (q (w 0x1654006874307ea 0x25c3de88151046 0xbc08680190fc6 0x12241908248806f) (w 0xfa456181d90506 0x17b417b80370fe6 0x1b9c37488990d3a 0x208c3de85950dbe)) (q (w 0x25c017873d0fc6 0x6600c810d001a 0xbe0d882990151 0xde1a7848b0031) (w 0x49a01dc3e701a1 0x1d7c2234097806e 0x7341f78a0f0892 0x1a04008880107de))) (q (q (w 0x163c36f86dd0c72 0x25c006873d0946 0x4601b87e30032 0xa543df88430f59) (w 0xde00881630033 0x3e414a8a570f59 0x4bc09040978022 0x1b7c45185a71132)) (q (w 0x228c59686ff0b1a 0xdc04b858d0dbe 0x20ac599890c806f 0x46c0084037806e) (w 0x4401b80978232 0x2a614987d0806f 0xbc05482ff0231 0xda060c011006e)))) (q (q (q (w 0x9b201bc0c1016e 0xdc00c40b7852a 0x6600880970022 0xde483802300a1) (w 0x3f4002809f1249 0x10407040518032 0x10600c800d00a2 0x1a742ac80751045)) (q (w 0x1b7437388a30d9a 0x1042c686df0dca 0x2a2020c01901ae 0x640028155124a) (w 0x2a2028c0110082 0x10402880110ae6 0x2e5c08982868083 0x1461b181e50f3a))) (q (q (w 0x6600c80050de1 0x10400882950f79 0x4400c85728023 0xbac17480988023) (w 0x302c449869d0606 0x1b7c36e86e7121a 0x1fd43f5858d0102 0xb12020c7210033)) (q (w 0x1d6008810700e2 0x1b7c4518ad706a2 0x24c03340978b1a 0x18f44be875b00fe) (w 0x6641038ac70a02 0x228c47280971006 0x163436f88c11132 0x3e4017804101be))))) (q (q (q (q (w 0x19e0b181bb0ab6 0x3fa03acad700e9 0xba444986810d3a 0x243436f86dd0dce) (w 0x1a407c88150b1a 0x58c3f9882b0ab6 0x102033c0670127 0x37c03480f9019e)) (q (w 0x19c0b181bb0ab6 0xde1f480368083 0x24a033cad70429 0x3dc02c40418082) (w 0xcc402d84670336 0x30a420580f301ea 0x592049c0b9087a 0x1fac37088330136))) (q (q (w 0x224c37288590f86 0x1b7c46088e50dba 0x1a406f80370b1a 0x7f40cf403780ce) (w 0x42c2338055026e 0x2dcc19983511642 0x59202ac0b914d2 0xdc04b409985ae)) (q (w 0x54448340378082 0x17c401f84970326 0x229c58380e900c2 0x1d043fa8207155e) (w 0xed4099403f81ce 0x12041f78a39088e 0x24c02a8803155e 0x18e42f4869d007e)))) (q (q (q (w 0x1b9437380e71146 0x1f4c06e81190dbe 0x37c00880370e82 0x26201bc0410ab6) (w 0x3c201fc7eb0dc2 0x20ac14d8069017a 0x2a42c786dd1126 0x15605c80370082)) (q (w 0x1b8c0c289eb0b71 0x224c415829b059e 0x2e4054858f0dba 0x15c04580fe8127) (w 0x156c0348815001e 0x1b9442c86df1056 0x1a7436e86811126 0x104054858f0dce))) (q (q (w 0x3e01b80550fe6 0x3c01bc0050011 0x3e416d400f8022 0x20a020c29b01a6) (w 0x188c1098447072e 0x4242d583ef0252 0xab409f85a711ee 0x4a02ac00f0022)) (q (w 0x15e006800f05fe 0x18e4340869d00a9 0x1b7c36e86e71146 0x15c020858d00ee) (w 0x2434009404180ce 0x4451182e105e6 0x2f7a009c29b001e 0x1b7c45185a70916))))))) (q (q (q (q (q (q (w 0x106020800f0b1a 0x15640885010435 0xbcc063825d004d 0x1c45cf40278012) (w 0x3c013882b016a 0x24a02bc0410022 0x3c013804102c6 0x1e444c440678022)) (q (w 0x15c48680a905c2 0x4c40080670fe6 0x3c00880271056 0x512007c29b0082) (w 0x16c16280bb01e6 0x160400081071642 0x202009c011001e 0x20445ab80b70e6a))) (q (q (w 0x740dd800f0026 0xa1c096805c8027 0x124c06a84910142 0x74013c0110532) (w 0x8432c832e8083 0x1b0c0298c0d00fe 0x13fc022887b0da6 0x3bc40183ef0a02)) (q (w 0x7426783f50376 0x1b7c46088e51146 0x216436e86810082 0x86009858f0dca) (w 0x843fc8025102d 0x133c2c786dd0082 0x1ec2010c013003a 0x13fc14a87150406)))) (q (q (q (w 0x740078021004e 0x1405640138026 0x4943fe40218022 0x1439a84ff0042) (w 0x13dc00e8013001a 0xa640504013924a 0x87405f8006804b 0x4408382990202)) (q (w 0x3c4b68130800f 0x163436f88c111ca 0x1ca003c0070026 0xbf4557875b10f2) (w 0x205c3df88030036 0x228c44c80750332 0x1b9c34e86dd0d02 0x2304472855b0032))) (q (q (w 0x3c003858d0dbe 0x18a00dc1bb0026 0x20c001866d0c46 0x29c1ce801f009a) (w 0x2c1c16a83f70b4e 0xcc57385ab0262 0x228c44c8011055a 0x1b7c46088e50c72)) (q (w 0x6400d800f0b1a 0x239426781bb0ab6 0x1c2c686df1182 0x2a0402a40038026) (w 0x1b84095822b0076 0x2b545ab81350426 0x224c37288590b4e 0xf9c46088e50dba))))) (q (q (q (q (w 0x1b7c4518899158e 0x21c05b87570b1a 0x4c00780070006 0x140bb4003823a) (w 0x18a003c0130006 0x19b43118447062e 0x169c1ce804d0106 0x2264451863915ce)) (q (w 0x1b7c16b82d50046 0xab42c68ad5120e 0x1c009c3e90022 0x474001800d099e) (w 0x2ac0fb80ec8007 0x41c59082430592 0x43c00b40078002 0x354248806d0146))) (q (q (w 0x4400380178926 0xb24322811e8033 0x6e00081071642 0x1a744eb806b032d) (w 0x1b7c46088e50dce 0xc0078bbd0b1e 0x4400180190036 0x3c03a80d88033)) (q (w 0xfc3fa401f8006 0x275c45382130026 0x216444988e5003e 0x1b7c37286dd1182) (w 0xc0078bbd0b1e 0x275a009c019099e 0x74001800f177a 0xdc00840138026)))) (q (q (q (w 0x3ec3fe40198026 0x6400684ff09ee 0x163436f88c111ca 0x2ef44eb80130042) (w 0x440048003001e 0x3dc06d40038026 0x4624781b5091a 0x228c1a8848b0005)) (q (w 0x1b3a001c58d0dbe 0x12c001c003001e 0x4e0018064801f 0x72c02f800b04b5) (w 0x72a00cc003001e 0xc00781ff0c12 0x64003802a803b 0x72003c003003a))) (q (q (w 0x1c00c802b002e 0x2c8401240078006 0x600e80190002 0x74000801b0031) (w 0x5e001802a8003 0x12401c83e70121 0x17c052800b0006 0x72c0038001002e)) (q (w 0x1a52000c0030062 0x14041928061008e 0x1202005c00f0026 0x1a5c3808ac3010a) (w 0x23e404a800b13ca 0x27c2005c00f07de 0x1d1c38382d50266 0x2c174852d0116)))))) (q (q (q (q (q (w 0xfbc04a88f90136 0xc00780130092 0xc400181cb0ab6 0x600180070002) (w 0x1e14c842f00a1 0x184c047400b8002 0x1b5c08a80cd0386 0x1e401a829100f6)) (q (w 0x1044005807d0192 0x190437a861d1076 0x1bec2f686ef0c4a 0x169c37b86bb037a) (w 0x294006803100be 0x1400481ff05a6 0xc00780130002 0x41429480b08017))) (q (q (w 0x7241bc81cd0206 0x12401e83ef11ee 0x189400481ff0016 0x1bdc35d81bd0dde) (w 0x34018805f0b4e 0xc0008005014a 0x1be2005c00f0026 0x1405285a70196)) (q (w 0xc0078001002f 0x3f43d480488033 0xe400481ff0032 0x3c00080050016) (w 0xc04e40018006 0x2e0348000800b 0x296200cc02f0001 0x6403e829101c6)))) (q (q (q (w 0x72c00580350002 0x66001800f03fe 0x16a00dc8810001 0x3d407980f700b2) (w 0x123c00881b5091a 0xb540a040118916 0x144e380950d2a 0x12404d801107de)) (q (w 0xd400081730036 0x4c00c81cb0016 0x5a008c003001e 0xc00780110016) (w 0x2c01580a48017 0x1a4002400b8006 0x169c37c869d0002 0x13a000c00b001e))) (q (q (w 0x7fa005c0010006 0x8f401c80090052 0x5427b808d000e 0x3c00580010006) (w 0x22406f802c800f 0x1411387531586 0x1a7412980070092 0x1be4342889b0d9a)) (q (w 0x13dc47686f50dee 0x2c046800d0062 0x16000800f0006 0xb840ff82d3061d) (w 0xf6c0578af90166 0x94c4ff85110a3a 0x1bec36685ed130e 0x5447688330dee))))) (q (q (q (q (w 0x23401889d109ee 0x4c001800f04b2 0x1403e80010016 0x1e25180058006) (w 0x4600584f7001d 0x17a00ac48b0009 0x6fa00bc0150006 0xc0e5806f1362)) (q (w 0x54005800f002e 0xb8448040198002 0x1bc00c807d173e 0x14001800f0396) (w 0x6600080150022 0x7e4021400d801a 0x600c80050002 0x3c000832710b9))) (q (q (w 0x53c06140018016 0x39432a88f70836 0x1a0c1ba896f0c4a 0x279410486ef10ba) (w 0xfbc28c8517137a 0x5c003800d0092 0xc008800f0016 0x61fa85110002)) (q (w 0x35c09d819500f9 0x34001817f03fe 0x2400c80050026 0x2544377862503e6) (w 0xd4437a883b00f2 0x34000803910ba 0x3c00a80190006 0x600b800b0022)))) (q (w 0x7fc5b380d700f9 0xc00c80050002 0x24008800b001e 0x19002a) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

set_option maxRecDepth 65536 in
private def yy_s2102980 : Store4 := (node (node (node (node (node (node (lf 0x204042011004800c004) (lf 0x7803a80e006a) (lf 0x204042011004800c004) (lf 0x204042011004800c004)) (lf 7315267629) (lf 0x6f83641ae097) (lf 3326229)) (node (lf 401425) (lf 1515673) (lf 0x7503981840a2) (lf 3490133)) (node (lf 50029859659795) (lf 5033730115) (lf 69826572574827) (lf 3408255)) (node (lf 11476983971) (lf 14027432133) (lf 0x8003e41d00b8) (lf 14227767313))) (node (node (lf 1122437) (lf 3288719399) (lf 0x7c83641aa099) (lf 3359007)) (node (lf 84672462880915) (lf 32439015923739) (lf 0x77839c18e0a7) (lf 3514795)) (node (lf 1286173) (lf 0xd40660314184084) (lf 0x7f83c41de0eb) (lf 14227767301)) (node (lf 0x24c02e014009c044006) (lf 14966989007) (lf 0xbf01fc0dc03e) (lf 0x5d0260074018))) (node (node (lf 237585) (lf 1450033) (lf 0x6e036c19409a) (lf 3277107)) (node (lf 47830836387863) (lf 12685107373) (lf 0x16a03701b00d604a) (lf 3506539)) (node (lf 2214846487) (lf 14564253833) (lf 0x1fc0ef075039819c0ae) (lf 139271)) (node (lf 0x25003801800a404c008) (lf 0xf00688338198090) (lf 3187075) (lf 0x7c02a00f0028))) (node (node (lf 385041) (lf 12617810068) (lf 0x7f837c1ae09f) (lf 3162439)) (node (lf 0x23003800c8058028008) (lf 17114325179) (lf 62129722712109) (lf 3424627)) (node (lf 2214830105) (lf 0x75836c19a0cb) (lf 0x2000f107703b01a00b0) (lf 15435874311)) (node (lf 58827831861283) (lf 0xaa0154088014) (lf 3227913) (lf 0x7f03500fc054)))) (node (node (node (node (lf 1204359) (lf 0x7f03c00fc070) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 0x6f03601ae096) (lf 3326231)) (node (lf 1450129) (lf 16711622809) (lf 0xb201b0088024) (lf 3473751)) (node (lf 0x23405a00f0070036012) (lf 1614019) (lf 62129856897103) (lf 3539327)) (node (lf 2751766563) (lf 15906480325) (lf 17248919741) (lf 14630920282))) (node (node (lf 1105927) (lf 7449468967) (lf 50033349713947) (lf 3309861)) (node (lf 46731190542357) (lf 0x5f82f41760ab) (lf 0x7883a41ce0a9) (lf 3424613)) (node (lf 4093911069) (lf 56630687948871) (lf 0x7883bc1ce0cf) (lf 14630469637)) (node (lf 0x7382bc1520a7) (lf 14966972615) (lf 0x8083fc1be0bf) (lf 0x7302600cc018))) (node (node (lf 368669) (lf 7583703085) (lf 0x6e836c1aa09d) (lf 3309887)) (node (lf 0x6b826412e093) (lf 12685107357) (lf 0x16a03701ac09402a) (lf 3285391)) (node (lf 4228112407) (lf 0xe80680318188088) (lf 0x17003881b80d8050) (lf 10200743943)) (node (lf 0x7482e41520a7) (lf 5704933395) (lf 3260675) (lf 0x6d02e80b403a))) (node (node (lf 1433745) (lf 12819161239) (lf 0xfe06f836819c09e) (lf 3162443)) (node (lf 0x5c826412e095) (lf 17114325151) (lf 7584194605) (lf 3375481)) (node (lf 88521290481808) (lf 0xda06703301960c2) (lf 24830951474) (lf 16107044871)) (node (lf 0x5d82b41560a3) (lf 0x6e835418a095) (lf 3260685) (lf 0x7803580e0056)))) (node (node (node (lf 1597587) (lf 12685025453) (lf 14564384981) (lf 3473689)) (node (lf 1812111379) (lf 0x7c82e4152099) (lf 0xb301b80ce026) (lf 3440987)) (node (lf 0x6d827c136093) (lf 1613893) (lf 61030076833871) (lf 1089553)) (node (lf 11342749859) (lf 5436465227) (lf 17181802684) (lf 15704662122))) (node (node (lf 581639) (lf 16040468655) (lf 0x15a02d814809401a) (lf 3408169)) (node (lf 10537312403) (lf 0x5f02f017609a) (lf 16712081641) (lf 3359079)) (node (lf 12684861595) (lf 14430101703) (lf 0x7f83bc1d60e7) (lf 15704342533)) (node (lf 15503581351) (lf 1712209) (lf 0x8003fc1bc0be) (lf 0x7f02600fc018))) (node (node (lf 1286289) (lf 0xf005882b0150090) (lf 14832803997) (lf 3440961)) (node (lf 14429642899) (lf 4228341807) (lf 15906726059) (lf 3408241)) (node (lf 12819095707) (lf 1663051) (lf 0x17003881b00a0030) (lf 12482723847)) (node (lf 0x1d00b80548298148088) (lf 6107586627) (lf 3416479) (lf 0x7c02e80f003a))) (node (node (lf 1695879) (lf 0x5f02e014c096) (lf 23622975520) (lf 3342667)) (node (lf 0x6c82e4132095) (lf 4228259873) (lf 0x7883b41d60ad) (lf 3473785)) (node (lf 2885984291) (lf 5167996997) (lf 25233924152) (lf 17046683655)) (node (lf 0x7582ec1560a3) (lf 0x6e0354188094) (lf 3211535) (lf 0x7503680d405a)))) (node (node (node (lf 73733) (lf 15906349229) (lf 14564384921) (lf 3244315)) (node (lf 3422773267) (lf 33539064487979) (lf 15638257863) (lf 3408225)) (node (lf 0xda04f0270136092) (lf 0x2880540260114084004) (lf 69826438291535) (lf 11274616837)) (node (lf 1368103) (lf 7449731147) (lf 25636626542) (lf 16644186232))) (node (node (lf 1630343) (lf 12819226791) (lf 0x6f836c19609b) (lf 3244331)) (node (lf 14295474325) (lf 1548349) (lf 0xf807803a41cc0a8) (lf 3359083)) (node (lf 14832345237) (lf 0x73835c19e0c7) (lf 0x7f83bc1ce0af) (lf 16643981317)) (node (lf 26940786647049) (lf 0x2a00700288138098010) (lf 0x8083fc1f20f1) (lf 0x6d02a00b4028))) (node (node (lf 1679517) (lf 12685090965) (lf 0x6f836c1ae09f) (lf 3547567)) (node (lf 18143619768341) (lf 8523341855) (lf 15772246187) (lf 3506545)) (node (lf 14966841503) (lf 0x29405a0270130096042) (lf 0x8083c41da0d1) (lf 14362001415)) (node (lf 32438747504683) (lf 0xaa01540a4044) (lf 3547567) (lf 0x7303500cc054))) (node (node (lf 0xce0570278120086) (lf 8120639529) (lf 1892547) (lf 3375445)) (node (lf 0x1b00b8050026412c088) (lf 0x14001f00f0060020) (lf 16175177901) (lf 3219847)) (node (lf 3422904355) (lf 14027432139) (lf 0x8083e41d20b9) (lf 11274616849)) (node (lf 1417261) (lf 0xab015c0a4016) (lf 3326223) (lf 0x7503980d4066))))) (node (node (node (node (node (lf 1204357) (lf 0x7c03a80f006a) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 0x6c835c18e097) (lf 3162391)) (node (lf 663569) (lf 2039993) (lf 23891640388) (lf 3359063)) (node (lf 50031738740763) (lf 5033746499) (lf 62129856929871) (lf 3441023)) (node (lf 1368227) (lf 14832771277) (lf 0x8003e41b00b8) (lf 14228267092))) (node (node (lf 1220741) (lf 7449485359) (lf 16711884953) (lf 3522847)) (node (lf 1220629) (lf 0x27403e01e00ec06401a) (lf 0xee074039c18c0a6) (lf 3539297)) (node (lf 1946378261) (lf 1630279) (lf 0x7883bc1d60cf) (lf 14228168788)) (node (lf 0x24c066017009c044006) (lf 13893198023) (lf 0xbf01fc0dc03e) (lf 0x6a02600a8018))) (node (node (lf 368657) (lf 3288719401) (lf 0x6f036c19409a) (lf 3391803)) (node (lf 0x22c01e00c005c024006) (lf 12685107357) (lf 0x16a03701b00d602a) (lf 3309933)) (node (lf 4228128799) (lf 15638143173) (lf 1974385) (lf 1187847)) (node (lf 0x25003801800a4048008) (lf 5839167571) (lf 3195139) (lf 0x7f02a00fc028))) (node (node (lf 647185) (lf 0x5e02e0148094) (lf 0xfe06f83681ac0ce) (lf 3211591)) (node (lf 0x230038010006402c008) (lf 0x7f82fc1760af) (lf 7315742797) (lf 3473779)) (node (lf 270365) (lf 0x6d833c1960c3) (lf 0x2000f107703a01a00b0) (lf 15436144742)) (node (lf 0x25403a01700b0056022) (lf 0x6e83641aa0c5) (lf 3178765) (lf 0x6d03580b4056)))) (node (node (node (node (lf 1335431) (lf 0x7f03e00fc078) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 0x6c035c18c096) (lf 3375385)) (node (lf 1712273) (lf 12416524441) (lf 0xb201b0088024) (lf 3490135)) (node (lf 0x6d8274136093) (lf 13624729795) (lf 62129856897071) (lf 1105925)) (node (lf 3020234789) (lf 15906611405) (lf 17248788669) (lf 15435874321))) (node (node (lf 73735) (lf 7449600047) (lf 0xad016c0a404a) (lf 3326245)) (node (lf 0x22801c00c0054024004) (lf 0x5f82f417609b) (lf 16712016103) (lf 3457381)) (node (lf 4093878293) (lf 0x28c056027011c084006) (lf 0x7883bc1ce0af) (lf 14630821978)) (node (lf 15503532199) (lf 16040714439) (lf 0x7f83bc1be0bf) (lf 0x7502600d4018))) (node (node (lf 630813) (lf 7583703081) (lf 14832853197) (lf 3350935)) (node (lf 10671562903) (lf 1548461) (lf 16040960235) (lf 3309935)) (node (lf 0x23c03e010007c034016) (lf 0xe806c0318188088) (lf 0x17003881b80d8030) (lf 10201653272)) (node (lf 0x1700b00548298148088) (lf 6107619411) (lf 3293443) (lf 0x7302e80cc03a))) (node (node (lf 1695889) (lf 12752191654) (lf 0xfe06f835819c09e) (lf 3195211)) (node (lf 0x6c826412e095) (lf 0xfe05f82e815c09e) (lf 0x2d807003681a809802c) (lf 3408249)) (node (lf 88521156264080) (lf 0xea06703301960c2) (lf 2039929) (lf 16107233392)) (node (lf 0x7582ec15a0ab) (lf 0x6e03601aa0c4) (lf 3293453) (lf 0x7c03580f0056)))) (node (node (node (lf 1597603) (lf 15906250925) (lf 0x7c83641ae0d5) (lf 3490073)) (node (lf 3422724115) (lf 1531963) (lf 0x166037019c08c026) (lf 3490139)) (node (lf 0x6d82ec13e09b) (lf 46734412128323) (lf 61030076833839) (lf 1187973)) (node (lf 11611185315) (lf 5436465223) (lf 17181671612) (lf 16107044881))) (node (node (lf 1122439) (lf 11745452199) (lf 0x15a02d814809401a) (lf 3424553)) (node (lf 14295408787) (lf 0xbe05e02ec15409a) (lf 0x7c83c41d20a9) (lf 3408231)) (node (lf 14832345243) (lf 15503843527) (lf 0x7f83bc1d60cf) (lf 15704563818)) (node (lf 0x1cc0ae054029c144086) (lf 5436465229) (lf 0x7f83b81bc0be) (lf 0x5d02a0074028))) (node (node (lf 1417361) (lf 3959840803) (lf 0xdd06d035019809c) (lf 3473729)) (node (lf 14429708439) (lf 4228341791) (lf 0x7683ac1960ab) (lf 3441009)) (node (lf 14966579355) (lf 58829979623499) (lf 0x8083c41de0ed) (lf 12483354682)) (node (lf 0x1d00b805802a414c088) (lf 6107586579) (lf 3449251) (lf 0x7f02e80fc03a))) (node (node (lf 1433759) (lf 12752044182) (lf 23622975520) (lf 3178833)) (node (lf 0x1700a004c8258128088) (lf 0x28003e01e00e0060020) (lf 15906726093) (lf 3506553)) (node (lf 3422855203) (lf 7315497035) (lf 25233924152) (lf 17046757502)) (node (lf 0xba05702b01560a2) (lf 0xdc06c0354188094) (lf 3244303) (lf 0x7803680e005a)))) (node (node (node (lf 172037) (lf 0x1d80bc05802b41540a4) (lf 0x7c83641ae099) (lf 3277083)) (node (lf 10134659219) (lf 33539064487963) (lf 15638257831) (lf 3440993)) (node (lf 0xda05d027813809b) (lf 14295802051) (lf 69826438291503) (lf 11275378728)) (node (lf 56627600613411) (lf 7449731143) (lf 0xbf01fc0dc03e) (lf 17046683665))) (node (node (lf 0x210018008002400c004) (lf 16040452263) (lf 0x6f03701b60ca) (lf 3457325)) (node (lf 0x1a809c04c0254124084) (lf 4094124077) (lf 1925227) (lf 3391851)) (node (lf 14832607389) (lf 0x1cc0d6067031c184086) (lf 0x1e00ef075039819c0ae) (lf 16644087928)) (node (lf 0x25003801800a404c024) (lf 14027448525) (lf 17249018097) (lf 0x7302a00cc028))) (node (node (lf 1679533) (lf 12617973924) (lf 0x7f837c1b60cf) (lf 3178821)) (node (lf 18143619768329) (lf 0x27c07e01f80e805c01e) (lf 0xee07603ac1940aa) (lf 3539313)) (node (lf 1318945) (lf 0x29406a0270130096042) (lf 0x8083c41d20d1) (lf 14362402902)) (node (lf 58827026571307) (lf 0xaa01540a4014) (lf 3383707) (lf 0x7503500d4054))) (node (node (lf 1187857) (lf 8120639513) (lf 1892515) (lf 3391829)) (node (lf 0x1b00b80500264128088) (lf 0x14001f00e0060020) (lf 0xf007683a81980ac) (lf 3416479)) (node (lf 11208532131) (lf 13758980293) (lf 0x8083e41b20b9) (lf 11275477032)) (node (lf 3288703019) (lf 0x15602b814808c016) (lf 3178773) (lf 0x7803980e0066))))) (node (node (node (node (node (lf 1335429) (lf 0x7f03a80fc06a) (lf 1335429) (lf 1335429)) (lf 7315365933) (lf 0x6f835c18e097) (lf 3211543)) (node (lf 1187977) (lf 12416524441) (lf 23891640356) (lf 3408215)) (node (lf 50031738707987) (lf 13356277955) (lf 62129856929839) (lf 3473791)) (node (lf 1400995) (lf 15906513101) (lf 0x7c83a01b00b8) (lf 14362001425))) (node (node (lf 1351813) (lf 3154468903) (lf 0xf806c83581a8098) (lf 3178789)) (node (lf 46730922074131) (lf 0x27403e01e00ec05401a) (lf 0x7c83c41d20e7) (lf 3375461)) (node (lf 4093878299) (lf 56630151012419) (lf 0x7883bc1d60af) (lf 14362001413)) (node (lf 11342766243) (lf 14966972619) (lf 0x8083fc1de0df) (lf 0x6b02600ac018))) (node (node (lf 630801) (lf 7583703087) (lf 0x6e836c1aa0cd) (lf 3277117)) (node (lf 0x22c05600f005c024006) (lf 1548475) (lf 0x2d406e03601ac09402a) (lf 3342701)) (node (lf 2080595991) (lf 0xe806c034018c0c4) (lf 62129856946257) (lf 1105937)) (node (lf 92919941079177) (lf 6107603027) (lf 3219847) (lf 0x6a02e80a803a))) (node (node (lf 0x21c04e0170078020006) (lf 12819308711) (lf 0xdf06d035819c09e) (lf 3227975)) (node (lf 0x2300380100064028008) (lf 0x7f82fc17609f) (lf 7315742765) (lf 3506547)) (node (lf 270361) (lf 0x75836c19e0cb) (lf 0x2000f107603a01a00b0) (lf 15704342535)) (node (lf 0x5d82bc15a0ab) (lf 0x6e83641aa095) (lf 3195149) (lf 0x7303580cc056)))) (node (node (node (lf 1597575) (lf 15906218155) (lf 0xde06c035c18c096) (lf 3408153)) (node (lf 1204243) (lf 16711622825) (lf 1892455) (lf 3359067)) (node (lf 0x6d82ec13a09b) (lf 1630403) (lf 69826572574799) (lf 1089543)) (node (lf 0x24802c0140094044004) (lf 0x1d80dc06803341940c4) (lf 15906611389) (lf 15436226662))) (node (node (lf 188423) (lf 0x4b80dc03e01800bc054026) (lf 0xad016c0a401a) (lf 3211559)) (node (lf 10268876947) (lf 0x5e82ec15609b) (lf 0x7c83a41ce0a9) (lf 3506533)) (node (lf 0x23803c0100074034014) (lf 0x28c066027011c084006) (lf 0x7f83c41de0cf) (lf 15435874309)) (node (lf 11745419427) (lf 16040845519) (lf 0x8003fc1dc0de) (lf 0x7802600e0018))) (node (node (lf 630829) (lf 0xb105702b0150090) (lf 14832853149) (lf 3375425)) (node (lf 14429659287) (lf 1548445) (lf 0x7783b41d60cb) (lf 3342703)) (node (lf 14966595743) (lf 0xe806c034018c088) (lf 0x2e007103701b00a0030) (lf 11274616839)) (node (lf 0x1d00b805802a414c0a4) (lf 5839151171) (lf 3326211) (lf 0x7502e80d403a))) (node (node (lf 1302663) (lf 12752191638) (lf 2883664) (lf 3244363)) (node (lf 0x5c826412e089) (lf 4228358177) (lf 16175177963) (lf 3424633)) (node (lf 1335331) (lf 0xea06d03301960c2) (lf 3080313) (lf 16643981319)) (node (lf 0x5d82bc1560a3) (lf 0x6e03601aa094) (lf 3326221) (lf 0x7f03580fc056)))) (node (node (node (lf 0xc2051024810c084) (lf 12684992677) (lf 0x6c835c1aa099) (lf 3162395)) (node (lf 1812127763) (lf 34638710399019) (lf 0xb3019c08c026) (lf 3318163)) (node (lf 0x6d82ec136093) (lf 5704818755) (lf 69826438324303) (lf 10200743941)) (node (lf 11611218085) (lf 7449747535) (lf 15839494332) (lf 16107315312))) (node (node (lf 1237127) (lf 12819226795) (lf 0x6f83741b60cb) (lf 3457321)) (node (lf 10537345173) (lf 0x5e02ec15409a) (lf 16175145129) (lf 3424615)) (node (lf 10805813397) (lf 15503909063) (lf 0x7f83bc1d60af) (lf 16107044869)) (node (lf 1384489) (lf 7583965263) (lf 17249067257) (lf 0x6a02a00a8028))) (node (node (lf 1679505) (lf 3959840787) (lf 0x6f836c1ae0cf) (lf 3506497)) (node (lf 0x1ac09e04c025c124086) (lf 8523341883) (lf 16040943819) (lf 3457393)) (node (lf 12819095703) (lf 58829979639883) (lf 0x8083c41de0e9) (lf 14227767303)) (node (lf 0x1d00b805802a4148088) (lf 1744981) (lf 3482023) (lf 0x6b03500ac054))) (node (node (lf 1695903) (lf 1515577) (lf 23622975520) (lf 3211601)) (node (lf 0x1b00a004c8258128088) (lf 0x14001f00f0070030) (lf 15906726061) (lf 3539321)) (node (lf 2886000675) (lf 5436448837) (lf 25233924152) (lf 10200743953)) (node (lf 0xea05702b01560a2) (lf 1761367) (lf 3260687) (lf 0x7c03680f005a)))) (node (node (node (lf 303109) (lf 1433647) (lf 16711885013) (lf 3440925)) (node (lf 10403094675) (lf 34638576115755) (lf 16040911047) (lf 3473761)) (node (lf 0xda05d0270136092) (lf 0x6a833418a0c3) (lf 0x5b80e006f035019809c02e) (lf 12482723845)) (node (lf 56628003282983) (lf 14027448523) (lf 25636626494) (lf 17046839422))) (node (node (lf 11342651529) (lf 16040583343) (lf 0x6f03701b609a) (lf 3440943)) (node (lf 1237015) (lf 4094124061) (lf 61030211084363) (lf 3441003)) (node (lf 0x1b80bc0500274134094) (lf 15637995717) (lf 0x1fc0f007783a819c0ae) (lf 17046683653)) (node (lf 0x2500300148098048008) (lf 16174948559) (lf 0x8083f81f00f0) (lf 0x7502a00d4028))) (node (node (lf 0xcc0560270120084) (lf 12617973908) (lf 0x7f837c1b609f) (lf 3293509)) (node (lf 31338296188951) (lf 12819325103) (lf 1941613) (lf 3359091)) (node (lf 2214846489) (lf 0x6d833c19a0cb) (lf 0x2000f107703b01d00d0) (lf 14630469639)) (node (lf 58827831877675) (lf 0x15402a8148088014) (lf 3178761) (lf 0x7803500e0054))) (node (node (lf 139273) (lf 66524279021593) (lf 1925315) (lf 3424597)) (node (lf 1269787) (lf 0x14001e00e0060020) (lf 1957999) (lf 3359103)) (node (lf 11476967587) (lf 14832738507) (lf 0x7c83a41b20b9) (lf 12482723857)) (node (lf 3288703013) (lf 0xab015c08c016) (lf 3195157) (lf 0x7c03980f0066))))) (node (node (node (node (node (lf 1597573) (lf 0x7c03c00f0070) (lf 1597573) (lf 1597573)) (lf 0x4b00d803c01800b4054024) (lf 0x6f03601ae0c6) (lf 3277079)) (node (lf 1319057) (lf 16711622825) (lf 23891312676) (lf 3424599)) (node (lf 0x23403a00f0070036012) (lf 13624713411) (lf 69826572574823) (lf 3506559)) (node (lf 1351717) (lf 14832738501) (lf 17248919773) (lf 14362484822))) (node (node (lf 1613957) (lf 4228243495) (lf 1794139) (lf 3195173)) (node (lf 46731190509587) (lf 0x27403e01d80c805401a) (lf 16175145191) (lf 3391845)) (node (lf 2214830101) (lf 56630687883331) (lf 0x7f83c41de0e7) (lf 14362386518)) (node (lf 11745435815) (lf 16040714443) (lf 0x8083fc1de0bf) (lf 0x6d02600b4018))) (node (node (lf 368645) (lf 3288703017) (lf 14832853205) (lf 3277119)) (node (lf 10268893331) (lf 12685107373) (lf 0x16a03601ac09402a) (lf 3244399)) (node (lf 4228112411) (lf 0xd80680318188088) (lf 62129856716849) (lf 1187975)) (node (lf 0x7482a414e0a5) (lf 5704933443) (lf 3227907) (lf 0x6b02e80ac03a))) (node (node (lf 1302673) (lf 12819308695) (lf 0xfe06f83681ac09e) (lf 3342663)) (node (lf 84122774184073) (lf 17114325167) (lf 7584194637) (lf 3252619)) (node (lf 88521290514576) (lf 0x75836c1960c3) (lf 679987) (lf 15704580202)) (node (lf 0x7582bc15a0ab) (lf 0x6c835418a095) (lf 3244301) (lf 0x7503580d4056)))) (node (node (node (lf 1335443) (lf 11879686309) (lf 0x6f035c18c096) (lf 3424537)) (node (lf 1543675923) (lf 16711622809) (lf 0xb301b80ce046) (lf 3391835)) (node (lf 0x5d827c136093) (lf 1663171) (lf 69826438324327) (lf 1187845)) (node (lf 95119098552483) (lf 1695823) (lf 17181802716) (lf 15704342545))) (node (node (lf 319495) (lf 12819243183) (lf 0xad016c09401a) (lf 3227943)) (node (lf 0x6a826412a093) (lf 0x5f02f01760aa) (lf 15638257833) (lf 3539301)) (node (lf 10537361557) (lf 14430036163) (lf 0x7f83c41de0af) (lf 15436128358)) (node (lf 15503515811) (lf 0x1dc0de068033c1940c6) (lf 0x8003fc1dc0be) (lf 0x7c02600f0018))) (node (node (lf 0x21804c0160070020004) (lf 0xf005882b8158090) (lf 14832804045) (lf 3408193)) (node (lf 10671546515) (lf 1564735) (lf 15906726091) (lf 3375473)) (node (lf 10671579287) (lf 0xe806c0340188088) (lf 0x17003881b80a0030) (lf 11275395112)) (node (lf 0x1d00b00548298148088) (lf 5839151123) (lf 3350935) (lf 0x7802e80e003a))) (node (node (lf 1433735) (lf 12349390998) (lf 2883616) (lf 3260747)) (node (lf 0x5c826412a089) (lf 4228325409) (lf 0x7883b41d60cd) (lf 3449251)) (node (lf 2617548835) (lf 1679437) (lf 25233924152) (lf 16644104312)) (node (lf 0x7582ec15e0ab) (lf 0x6c0354188094) (lf 3162383) (lf 0x7303680cc05a)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 16711885015) (lf 3195163)) (node (lf 3422740499) (lf 34638710399003) (lf 0x166037019c08c026) (lf 3375457)) (node (lf 0xba04f0270136092) (lf 5704884293) (lf 69826438324271) (lf 10201636888)) (node (lf 0xac0540294144084) (lf 5302214727) (lf 2089087) (lf 16643981329))) (node (node (lf 1368199) (lf 16040452267) (lf 0x6f83741b609b) (lf 3162411)) (node (lf 14295441557) (lf 0x5f02ec15409a) (lf 16712016041) (lf 3457383)) (node (lf 12684861589) (lf 0x73835c18e0c3) (lf 0x7f83bc1ce0cf) (lf 16107217008)) (node (lf 26940786663461) (lf 7583965261) (lf 17249067249) (lf 0x6b02a00ac028))) (node (node (lf 1417373) (lf 0x13201d00cc044012) (lf 0x7f837c1b60d7) (lf 3522881)) (node (lf 1253401) (lf 8523341871) (lf 16040943787) (lf 3482023)) (node (lf 14966579351) (lf 58829979607107) (lf 0x8083c41da0e9) (lf 14228185172)) (node (lf 1400875) (lf 46734814781461) (lf 3514795) (lf 0x6d03500b4054))) (node (node (lf 1695919) (lf 3825541145) (lf 1925351) (lf 3342673)) (node (lf 0x1b00b804c8258128088) (lf 0x14001f00f0070020) (lf 16175177933) (lf 3187075)) (node (lf 3422871587) (lf 7315529805) (lf 0x8083e41d20d9) (lf 10201735192)) (node (lf 0xea05d02b01560a2) (lf 0xab015c0a4046) (lf 3293455) (lf 0x7f03680fc05a)))) (node (node (node (lf 565253) (lf 3288719403) (lf 14564368537) (lf 3490077)) (node (lf 10403111059) (lf 34638576115739) (lf 15503777959) (lf 3490145)) (node (lf 0xda05d0278136092) (lf 14295867589) (lf 0x5b80fc070037819809c02e) (lf 12483338298)) (node (lf 56628003266595) (lf 14027448519) (lf 0xbf01fc0dc03e) (lf 92369177608216))) (node (node (lf 0x150098048022410c084) (lf 0x1dc0be05802bc1540a6) (lf 0xde06e036c19409a) (lf 3227955)) (node (lf 47830433718291) (lf 0x13c01e80e805801c) (lf 59930564976683) (lf 3457387)) (node (lf 1302559) (lf 15638143175) (lf 0x1fc0f0077839819c0ae) (lf 17046741118)) (node (lf 0x2500380148098048008) (lf 16174948557) (lf 3162371) (lf 0x7802a00e0028))) (node (node (lf 253969) (lf 12349374612) (lf 0x7f837c1ae0cf) (lf 3342661)) (node (lf 0x230038010006402c014) (lf 12819325087) (lf 7584194667) (lf 3391859)) (node (lf 270367) (lf 0x6d83341960c3) (lf 0x1e20ee07603a01a00b0) (lf 14630838362)) (node (lf 58827831894059) (lf 0x15402a8148088014) (lf 3211529) (lf 0x7c03500f0054))) (node (node (lf 270353) (lf 1515689) (lf 1925283) (lf 3473749)) (node (lf 50031738724379) (lf 4765294659) (lf 62129856929895) (lf 3383707)) (node (lf 1351843) (lf 15906480331) (lf 0x8003e41d00d8) (lf 12483436602)) (node (lf 4094042157) (lf 0x6f83641ae0c7) (lf 3277077) (lf 0x7f03980fc066))))))
set_option maxRecDepth 65536 in
private def yy_prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc08b806700b9 0xfba406c023013a 0x334205480f816e 0x204e19184949023) (w 0x15bc36e86ff0dd1 0x17c403248158ad2 0x170c37c85f0902f 0x101a40cc00100ca)) (q (w 0x116c21d481b866a 0x17240fc365103b 0x19ca410c4f509e6 0x1ba42b648238dee) (w 0x209e34188258bb6 0x1212411c8230bdd 0x1bdc2f14829830e 0x20ae000804f0b7e))) (q (q (w 0x20b623e847f0029 0x1242417c5bf0001 0x17142f2483189fe 0x17962f885c5809e) (w 0x1722f8c2c91041 0x176c33c48338896 0x174433d83da906b 0xf6c41a8682906f)) (q (w 0x1754355483587f2 0x20ee37884831073 0x10f241ec323075d 0x28c1ed483f822a) (w 0x210e36b86b69083 0x211635386fb0dd5 0x14b4423c5b70b59 0xace0f282b29093)))) (q (q (q (w 0x172425c37f0b1d 0x52426c37f041a 0x1bfc35c484f88f6 0x214626f84c28d73) (w 0x214e29c83ab00f1 0x102210fc21f03c5 0xdf442548558826 0x215e05983ec9097)) (q (w 0x9ba42cc6ff0d61 0x149c2b1485b8506 0x217e208840a90bb 0xfda430c3c507b9) (w 0x21961e588638652 0x1c0a332c6e70cc9 0x21a634388678dde 0x128a435c33510bd))) (q (q (w 0x15d2436c4a70a4e 0x18ba437c5db0dd2 0x1b5c378462f8dce 0x1744353848690e3) (w 0x21d62b988738dd6 0x103a43bc01f003a 0x1bbc369487988ae 0x2164374487b8dda)) (q (w 0x1bf243fc48f10fb 0x220e37488818dfe 0x19ea442c28d0b09 0x1b5c33f48878df6) (w 0x175c34048898d56 0x222e13f826e8d03 0x15c2446c8830ae1 0x223e33d85d10dd6))))) (q (q (q (q (w 0x2182438c8710c69 0x16ba430c01f0036 0x6fc38c48918a4e 0xc7618e83ea9127) (w 0x9b244ac5d50c69 0xf0c1ee48978506 0x152a44cc01f0036 0x226e37e85db0d9e)) (q (w 0x167244ec2c50561 0x22862ed889f8dfa 0x228e1fb839b0b31 0x22962b888830b39) (w 0x221230bc6f90c2d 0x1bb42b748a7896e 0x1942454c6510ba6 0x1852455c6ed0dde))) (q (q (w 0x174c37646158dee 0x22be258857e915b 0x229a458c8670b35 0x1a8430948b38826) (w 0x15c407286f3116b 0x22e627c805c916f 0x166245dc6fb0d4d 0x1bcc2b8488d911a)) (q (w 0x22fe30988bd8bae 0x7400c84b71125 0x23061ca85989127 0x123a461c2830b05) (w 0x174c34d48c58646 0x232620b88c2918f 0x1a5a465c23900f1 0x233e2cc88cd9102)))) (q (q (q (w 0x22da468c1ab1115 0x1bf245bc01b0032 0x9ec45b4825904a 0x14dc2d648b782ca) (w 0x18c645d863091a7 0x160246ac2e10561 0x216c14181991126 0x2366283849091af)) (q (w 0x1c8246dc507091d 0x12dc2c048dd883a 0x9d413b871911bf 0x22e627b88b891c3) (w 0x238e00f801d090d 0x15b437585d10d4e 0x239e11c82ea91cb 0x220435248e982b2))) (q (q (w 0x18ce377863291d7 0xada476c5190b31 0x18c447148ef822a 0x23c60b280e48c63) (w 0xf82479c2830b09 0x11ba47ac5d10cf6 0x23e62e988f78d36 0x640b280e50c1e)) (q (w 0x56403c48fb8036 0x69c20584090752 0x9dc38c889710b6 0x1a6247ec70f0e16) (w 0x23f247fc67b0df6 0x9d42c148fd882e 0x2f447e88fa9203 0x16d439e48fb8e4a)))))) (q (q (q (q (q (w 0x1bf444b82cf0b3a 0x6c072860b0bb6 0x10b247ec1650032 0x18d446b49038796) (w 0x6407286110baa 0x2f447e81650036 0x229c13b87188c23 0x19e444c88dc8c6b)) (q (w 0x1cf42ce86fd0bb6 0x18d444b82cf0b6a 0x23ec05e861111c2 0xbec2a384728c23) (w 0x1942e785f88c6b 0x17e620884088b9f 0x184630888b70e71 0x191e2fa86c90c8d))) (q (q (w 0x1a92449c6311125 0x66444948b790b2 0x108c2c2489390b6 0x184438a88d7851e) (w 0x224e05e889311bb 0x1a0a470c4230b05 0x1bbc34348fb8dfe 0x241643483f691fb)) (q (w 0x6f2449c8930e71 0x229a0dec24b0c62 0x6f438c46318aee 0x66425887350c62) (w 0x2f400e801910b6 0xfda0dec73911ba 0x108c48046318d06 0x9ba38cc6110e2a)))) (q (q (q (w 0x226439248dd8332 0x224c0de87189203 0xa3c2c141bd8e72 0x224e44386ea8e33) (w 0x23d62b888f50dd5 0x15b2483c8250b39 0x6f2484c5d10dd6 0x69413741bd91ca)) (q (w 0x242e422856c91cb 0x20ca486c3350815 0x113408b4833889a 0x110c21d840f013e) (w 0x24462958562921f 0x74a489c3870641 0x114445c49158356 0xc8248bc5930b22))) (q (q (w 0x19a248cc30706f6 0xb542cf46698dee 0xd5c1a9882a8b3f 0x10b421580ff020a) (w 0x1b2a48dc1dd03c2 0x19428e85f70d2a 0x247634083da8d97 0x1bca48fc5650f29)) (q (w 0x1704417491d923a 0xc8c1888348905f 0x248e1fb83dd1243 0x1dea492c90b0905) (w 0x13a493c4af04fa 0x16dc42e49298bc6 0x37a42ec08b0112 0x664248492b82ca))))) (q (q (q (q (w 0xa1c3cc492d89fa 0x1ac42ed86e90ae6 0x66419182750926 0x73c1a481d509fa) (w 0x22404284b50ac6 0x61c24183110116 0x12d42b241cf8d4e 0x22c04481cf09ba)) (q (w 0x143c2db879c839f 0x1ba42ed86b10922 0x6642bb87990ada 0x22404281cb03aa) (w 0xd62249c79104fe 0xdce26484c306e6 0x73e0c38493039d 0x21425b828703a9))) (q (q (w 0x9fc0e544938112 0x1ac42488199125f 0x1e642b686e90bb6 0x61c04480850926) (w 0x24ce22384649263 0x73c3ca84ff1261 0x7f417e41cf8f22 0x7f417a49318406)) (q (w 0x179403249358406 0xd2249bc1630bcb 0x22c04284af066a 0x170e37c85c29273) (w 0x24ba49dc2cf04e5 0x61c04480850356 0x120a0e7c1cf0f1a 0x16d42c7492f89be)))) (q (q (q (w 0x24fe15c825a927b 0x21724a0c5bb0b1d 0xc3c1b54943894a 0x294054882a928b) (w 0x251e3a1870f00f6 0xc5c18a83c307b6 0x107421187830eee 0x62c33d84170f0e)) (q (w 0x25260e7877b0312 0x22426e84df123d 0x15f4241891f8116 0x97a4a5c7910af6) (w 0xf0c1ee894d8146 0x25041f2825e929f 0x120c26e84df0f2a 0x16ec2c049518f22))) (q (q (w 0x25443c14953894a 0xf1c4a3494f929e 0x120c27183e107b2 0x104c3bb878312a3) (w 0x252c4a787870836 0x19ec0c387911292 0x1dec0c4818b0d4e 0x6e40724949839e)) (q (w 0x175c328861305fa 0x15d437686f30ba6 0x120a4a5c27d02ca 0x252a4a7c4e3062e) (w 0x25564a6894b8572 0x25243cc818704b6 0x1dda4abc1cf0ef6 0x15d24abc9570832))))))) (q (q (q (q (q (q (w 0xc441f8495984ea 0x2576208878692b7 0x170407186030189 0xbf42f182d30372) (w 0x1dfc0b2804f05ee 0x252c16280a50152 0x194430982610572 0x1bb437985d30bae)) (q (w 0x1d0c387807b12b2 0x1e0c4a7877704ea 0x62c3c3895712ba 0x1e640e7877b030e) (w 0x3163c886a71292 0x13c0b0c16108dd 0x42df85c10bc6 0x174c34d8951062a))) (q (q (w 0x1c3c03d89590dda 0x2ec046894f0e86 0x1e440288713018a 0x1e0c3bb87990cf6) (w 0x25243c3895712ba 0x73c3bd818b0312 0x3163c384190d4e 0x28c2dfc28104bd)) (q (w 0x61c21283db0b83 0x19ec3c183c307ea 0x97a062c949018a 0x25543cc45e3816e) (w 0x3142f187771292 0x96c0c381cf0ef6 0x9d449545e3830e 0x252e1e6882e8c07)))) (q (q (q (w 0x174c34d80db08dd 0x184c05186030dda 0x9d42b986f30bae 0x23c42f189490f32) (w 0x1bcc2eb86130146 0x1e642f182750ae6 0x36e0c382611292 0x31406d841f0eed)) (q (w 0x149c248878c818b 0x1e542db85af09fa 0xb5412581b70f3a 0x59417b82fd059e) (w 0x176c35882c50efe 0x1bb42e986510dd2 0x1ddc15c82750ae6 0x1e642f180c50502))) (q (q (w 0x3160e7877b1292 0x31206dc50f0921 0xa0c12d41cf9212 0x1e54418878c8bc7) (w 0x7540cc84b3095a 0x75604480850396 0x1e62301c1b70a95 0xa0c3cc4613882e)) (q (w 0x5943bb48f1839e 0x25260c3825e9213 0xbca4a8c27701c9 0x59413b80e50372) (w 0x96c15c826d059e 0x61c13b892b017a 0x6e63bd89490146 0x7540dc84230eed))))) (q (q (q (q (w 0x73c3cc88f1030e 0x1744306864f0d66 0x1212062c791018a 0x16620dcc5d30d52) (w 0x1e543ce81d58a02 0x123a179c5bb0b6a 0x9642c0460d8a1e 0x26c0d9826e91e3)) (q (w 0x12dc25580bb001e 0x1d1c0288713083a 0x23c6478857d00d2 0x1bf42ed86a50909) (w 0x1e4447882f31293 0x195a179c0d7018a 0x1c2417b85d98bb2 0x3c00884808caf))) (q (q (w 0x12941f280bb11e3 0x1e542dd85651282 0x1c4c17984dd09be 0x1e44045808900a2) (w 0x9ec2b942f381ae 0x1a9c2e886eb1283 0x1e640628955890a 0x16dc2c7495785e6)) (q (w 0x25760b282f692b3 0x258613d895f85aa 0xc8c3c388790f11 0x26c24783c3078a) (w 0x1e0c05d878d07b6 0x15841f284fd0a4e 0x25843ce85b712b2 0x174c358867b0ca2)))) (q (q (q (w 0x1bac37685db0ba2 0xb143bf89410dd2 0x255c26e84df0f2a 0x1c4c15c82f30f32) (w 0x1e44045808900a2 0x1642179c0d70146 0x13742c849578b6e 0xb542ce496185e6)) (q (w 0x25961b5844292c7 0x15c447cc8f90dd9 0x9ec4b4c16512cf 0x16ec4b6c79912d7) (w 0x1e4426f879512c2 0x2584062848492c3 0x23342cf496f9216 0x7d415a877f08de))) (q (q (w 0xf9405d800f013a 0x13ec280859502ca 0x25bc3cc85bb0f2a 0x15402980510e26) (w 0x1e7417980d700d2 0x1a9c24249718f22 0x25ce2b886eb0ba2 0x114a4aac9550f31)) (q (w 0x25242cc497587ca 0x184a4bbc5011293 0xdac221846b12de 0xf9405d8011013a) (w 0x15402887130b26 0xbcc4b8806b00ce 0x1444ba461381ae 0xbcc309859300aa)))))) (q (q (q (q (q (w 0x250c240461392e2 0xf9405d800f0022 0x16d42c8859309f6 0x15402980510e26) (w 0x20561e188149287 0x314309894312a9 0xbce4b082f301ae 0x2452309c90b0909)) (q (w 0x2456044808504ea 0xf6a0aec15d08e5 0xa342c049438786 0x174433d894292ab) (w 0x28c3c1856d0dd6 0x1e641798777016e 0x258420c878692c3 0x1ddc21182f30eee))) (q (q (w 0x16ec48f42f385e6 0x25be26f897692c3 0x248a4b8c3230691 0x176c2e986790d0e) (w 0x22c04286fd0e06 0x250c3c149238786 0x24842444975883a 0x175434186ab07ee)) (q (w 0x25d433c867f0bb6 0x1e44045808512c2 0x10743c183c3018a 0x24840ea87949243) (w 0x1e0c3c8879d1246 0x19fc4a14921883a 0x175624286ab0baa 0x1e0c0628791123e)))) (q (q (q (w 0x247e49085b5083a 0x12c43ca84df0ba9 0x1e4420e8783123e 0x5fc0cb45d5818a) (w 0x14c38984b704be 0xf6248fc57d05e6 0x13f42af49218786 0x158c27e85989247)) (q (w 0x1a942ed86fd0b76 0x25bc3ca8961090a 0x247c062808b0112 0x152a4bac79d0f22) (w 0x25843ca49778496 0xc24190496189be 0xc8c20e834912f3 0x158c3c684fd091e))) (q (q (w 0x15438985b910ba 0x25d40458089010a 0x121435285db0d62 0x1e44062891f12c2) (w 0x1484276856092f7 0x1a2a4bec08b0112 0x25fe1fc88bd917a 0x250a4c0c0a304b9)) (q (w 0x23ec374488f911e 0x20d61e188349307 0x2f43c389858146 0x35414080fa930f) (w 0x21c04280670e8e 0xcec49385729313 0x1ac3a3834f068e 0x31c3bb808b010a))))) (q (q (q (q (w 0xf6418889890022 0x1a0c2ed86790dd2 0x2f43c383c307f2 0x249c4618798924f) (w 0x28c4934987930e 0x20d63c380bd106a 0x20d43cc85b5130d 0x1e0c035806708d6)) (q (w 0x249e0b2846e906b 0x261e33d85d10d32 0x1a0c2ed869708dd 0x230a4c4c16507f2) (w 0x19c235898b8b6a 0x92c0e0498d80d6 0x231e46386ec931f 0x3d413a80a3111d))) (q (q (w 0x2144b5877701f2 0x26343cc8835010e 0x213a41ac7830f0e 0x213e3a3871308f2) (w 0x2f4051828101e5 0x1a0c33d83f91286 0x1ba437585db0ba2 0x15b41e18087010a)) (q (w 0x1e0c3c3856b084a 0xcec1908348911f 0x1ac3a380550e26 0xd224c6c08b010a) (w 0x26344c8c30d0612 0x26024c9c08b010a 0x250c17e89958572 0x17442eb867b0caa)))) (q (q (q (w 0x92c23786990d3e 0x5943bd879504ee 0x1ddc2be84b70962 0x1e0c3c384231326) (w 0x264e14185808baf 0x16d42eb8477123e 0x1b7a2ebc88f0f32 0x15a2447c6850df6)) (q (w 0x265e2ed86dd8dba 0x19c23585d71069 0x34405d45d780d6 0x20d60288713019a) (w 0x15ca4ccc0cd01f1 0x13b42a0499b923a 0x267e37786b4933b 0x249c3bb49a18e06))) (q (q (w 0x105c1a649a3851e 0x22c04283350956 0x15b24d3c78d134b 0x137424148c7918e) (w 0x214462834c9353 0x180c4b748c58116 0x12dc248877b09be 0x174c36786b5118a)) (q (w 0x166437e87030bb6 0x1c0c2cc46038a0e 0x123c462c6b50ba6 0x11f419083470646) (w 0x1e3428386030f22 0x1543898417134a 0x180e3ce808b010a 0x1e344b7c5070b31)))))))) (q (q (q (q (q (q (q (w 0x1dfa4d2c4770f3a 0x26943c849ab8562 0x1ba42ed86fd03aa 0x175c30187990ada) (w 0x105c2bf46038f3a 0x15b43cc85bb0962 0x269637e85db0dd2 0x2242dd84a50ac5)) (q (w 0x161c2af49ad8116 0x26be04580890ac6 0x13f4287878d094e 0x1e443ce89a50b32) (w 0x26c64128598934b 0x13f42b285bb0f32 0x13b40458089135e 0x176c167889e9367))) (q (q (w 0x15b40f986e90562 0x16ec26d8799030a 0x1a4029858b0aaa 0x1c6244fc9b309da) (w 0x5943bb89b38836 0x1ba42b6879908de 0x135c15b49b58d2e 0x168416782d50efe)) (q (w 0x13f44da85db0dfa 0x22404584ed0ac2 0x180c3ca89a5113e 0x1e742298435086e) (w 0x180e2eb805500a2 0x175c301845708a5 0x22ba2ebc05500a2 0x180e2db85d70826)))) (q (q (q (w 0x25ac44fc0b70eed 0x1a9c241831107de 0x13742b786eb0ba2 0x180c2eb82750f32) (w 0x26d60628612915f 0x26de3bb80b701f5 0x21c04288af12d6 0x13743018799136a)) (q (w 0x180e2eb85b712fa 0x1ac424783231021 0x1ddc2b686e90bb6 0x25ac3bb841512d6) (w 0x22bc2588798915f 0x158427e85270f1a 0x2242db86030aca 0x3e2301c5d70116))) (q (q (w 0x9ec3bb80cd082a 0x22be043808504ea 0x3d24dac4131315 0x25ac3bb49b9816e) (w 0x120c2a2846c9377 0x1ac4353869b091e 0x1bb42ed85d10ba6 0x1e342b786e90dd6)) (q (w 0xd341888323066a 0x22c0428411069e 0x1e542eb89b50f32 0xa144dd45d18c06) (w 0x176e27f848e8ba7 0x12e24dec3350971 0x26f442f80d1109e 0x1e6413a85d10ba6))))) (q (q (q (q (w 0x17462eb8603136a 0x10142e9c3e9068d 0x21c04280f901f6 0x26ec2eb84110116) (w 0x175c4da87990ba2 0x19c22384688ba3 0x1e32301c5d700d6 0x141c4dac79108ee)) (q (w 0x174430149bd83aa 0x180e457856e8ba3 0x26fe37e86ff0d9d 0x175c03580671265) (w 0x2f41fc45d18ba2 0x174e2e980f48baf 0x24ce008811512c9 0x174e05e83230ba5))) (q (q (w 0x1dea4e0c6a10d3d 0x26c248ac27d122a 0x233423749c38a1e 0x26261e58988938b) (w 0x249a4e3c2ef0ae9 0x1bb437789c98d36 0x27360b284749397 0x1b5c4e7c6b7091d)) (q (w 0x274e1fb868913a3 0x107c4dd841d0f31 0x14402a845313ab 0x21fe43f856c93af) (w 0x12122f9c5f300c9 0x73e3c884df039e 0x224e2b6889307b1 0xfda4ecc6d70da9)))) (q (q (q (w 0xa7c4d549db8646 0x10b42ce80fd059e 0x27c20446dd8dba 0xb543bf82b10232) (w 0x2776167806700a2 0x1bfc34787030db9 0x1bb437486fb0dde 0x1b762b683cb0dd6)) (q (w 0x26ae16782d51355 0x1bbc35a88db134d 0x101c191859d0e06 0x12ac2c249a793ba) (w 0x236a4f0c27513bf 0x27843c68507118a 0x9dc3bb49e18646 0xfa425b80fb0ef6))) (q (q (w 0x21c0428347069a 0x275c4f082750116 0x16d43ce85bb0f2a 0x26f64de859893c3) (w 0xbec2bc80fb1211 0xfa425b877b0496 0x21c0428347069a 0x3f44d589db0116)) (q (w 0x1a1c347864d085a 0x1bf437786fb0dfe 0xf2c4de87030e02 0x16ec3ca858b13ae) (w 0x27843c485b50f3a 0x15e44d387868af3 0x16d42dd879d0f2a 0x15e64eb85d10b16)))))) (q (q (q (q (q (w 0xd32484c4ab0afd 0x1dea4d3c77b096e 0x59412587770522 0x26ae13a82f705ea) (w 0x15a42cc88670dc1 0x15924f0c50710cf 0x1a403589af133a 0x194a4cec08b0112)) (q (w 0x15e446149e393b2 0x272c3bb457993ae 0x15e43cc856f0502 0x13b43c849e584ea) (w 0x22427e850f0ac2 0x3ea4f3c9b10116 0x272c3bb834707d2 0x1b5c35b848f0646))) (q (q (w 0x21c042856d0de2 0x15e43cc89d70116 0x279c3ce85ad09fa 0x1e643c685d113ca) (w 0x22bc45249e58af2 0x1b743c349dd93ba 0x162c2db879d13ba 0x1e644eb87890ba2)) (q (w 0x1ac236ec9e50af2 0xc6c19d486f90de 0x1d1c035834d069e 0x1a224eec08b010a) (w 0x149c2d646899086 0x2f44dc49e58b6e 0x2724341877707f2 0x1bb437486ef0dfe)))) (q (q (q (w 0x21c04283cb0ada 0x15e43cc878913ae 0x26e440d87869373 0x1b764eb85d10dba) (w 0x13fc3c880d11059 0x1bc436b86b7091e 0x22bc38987470ade 0x1e5420383230812)) (q (w 0x275c2bc87990dba 0x206c3c646dd8ba2 0x1b762e889d70dba 0x1a0c1fb85d307f1) (w 0x272c37487770dfe 0x1b743c383cb0ada 0x21c04285790f32 0x114c4eb87890116))) (q (q (w 0x1e422bcc05100aa 0x1e34416848f09fe 0x1c4c3a380d1066a 0x1adc20384090646) (w 0x17442b686f10dae 0x1b76167859a8ba7 0x213c457c8db0f19 0x103c068884e9373)) (q (w 0xbea4e4c5d1066a 0x59431a45478a8e 0x9cc3bb8275059e 0x123c0cc841904de) (w 0x1e341918403092a 0x34441681ce8807 0x1c4c3a38403081e 0x1bb437786510d36))))) (q (q (q (q (w 0x1a9c37886d70d6e 0x27242b686eb0df6 0x7d2201c5d10ba6 0x1e422e9c185105a) (w 0x14044da463588ee 0x136415b49b58a0e 0x4404f896489b3 0xb844a2890e9393)) (q (w 0x1b5c35b848f0646 0x1e3427e856d0de2 0x25f44f285b10b5a 0x19c03580550b6e) (w 0x100c3ca85790ba2 0x1c4c3a3882c8d6f 0x1e544d280d1121f 0x1ade3c386b70806))) (q (q (w 0x26bc36b84fd139d 0x1ddc4a0833f0de2 0x100c3ca878d0646 0x12744d749458832) (w 0x103c20489450932 0x100c3ca85d10d6e 0x1d1c2e944038f0e 0x174e03480530e26)) (q (w 0x259235bc4111035 0x1c1240dc82d061a 0xabc08b482d93a2 0x1ac02a85d31036) (w 0x19c02887130e8e 0x174e377860e80a3 0x162c028826704b9 0x3442038447106a)))) (q (q (q (w 0x1e1c2e885790812 0x105c20187991186 0x1463c384030f32 0x1a2c35087070b31) (w 0x183e37786a88807 0x264c2c5857b1301 0x15ee028891f0baa 0x1a1c1fb83230699)) (q (w 0x14042cc87030dde 0x16d42dd879d0f2a 0x111c3c1857f0786 0x1442bc808b010a) (w 0x12ac2bd87910bab 0x206e377867c8af7 0x1e722bdc4770af5 0x20d627e85070b5a))) (q (q (w 0x22c0428323068d 0x25161258550923f 0x17524b2c1990929 0x26722eac7910962) (w 0x26062dd857b0962 0x26044be897b0ba9 0x16d42d645d58b76 0x2f4079877692f7)) (q (w 0x11bc4d180a301b2 0x1a1c34b83db07f2 0x1bf437786ff0cfa 0xf0c04380850e06) (w 0x17543ca85070b32 0x15e422387830f3a 0x19f6028857b0f1a 0x160413b84b70ef5))))))) (q (q (q (q (q (q (w 0x1a1e0b289ab05ee 0x1a1a37ec4e90909 0xd243bb857d132a 0xf6c19183110846) (w 0x214328848f07b2 0x25f62da83c30116 0x20a6141882904b5 0x1a1c15c859109ba)) (q (w 0x11bc34f86a10caa 0x1aa4211877702ca 0x111c3c1897d0dde 0x15ec3c6883500a2) (w 0x16d42e885b1059e 0x17543ca85790cfa 0x92c249877a8d3f 0x1374242854b030e))) (q (q (w 0x1ddc34382b90b22 0x1b4435584938846 0x19fc37d86d70c9e 0x1e3441a869f0cf6) (w 0x17442d882cf0af6 0x17543ca867d0b6a 0x19fe0c3825a8c9f 0x1a9c367864d0925)) (q (w 0x1acc35886fb0dfe 0x17543ca88350c9e 0x16c4167857b0f1a 0x124e33e85b50ba2) (w 0x141c4e98979123d 0x1c4c02a898b0f3a 0x15e422387830786 0x15ec3c6849300a2)))) (q (q (q (w 0x18c2249c5d50f2a 0x1ba418886ff123e 0x15ee1e1856d1126 0x1e0a2e8c2e104e5) (w 0x17f4055457b8af6 0xee433a85d58df2 0x17f603d870f0a86 0x3cc2fe82850971)) (q (w 0x11bc05e808f02c6 0x21c04283f908da 0x1a6c19480d7091a 0x1e642b686ed0dde) (w 0xb3c2d945fd8146 0x19ec2fe83da8c9f 0xc4418b86fb0692 0x2142b688930dd6))) (q (q (w 0x10943c183c30116 0x124c1fa87990af6 0x1441918579088e 0x15ee2498799104e) (w 0x30c2fa86c90c0d 0x1bfc31845f580ca 0x1e642bd856d0dd2 0x111c3c183c30926)) (q (w 0x198a2bdc0510af2 0xe4c093832d0baa 0xfe4236846f011e 0x35c3a1870f07ee) (w 0x19ec34d868307b6 0xc5437d86ef0dfe 0x224c37586ed0dd2 0xf0c24987990ada))))) (q (q (q (q (w 0x1442bc84470f06 0xd1c34189da811f 0x1ba418884250dfe 0x2142b68893011e) (w 0x1e0c1e183f50116 0x1e642bc8051088e 0xfc2028c57b0926 0xfda047c023004e)) (q (w 0x22e22bcc569111e 0x120a2bdc023026e 0xdaa2eac48f116e 0x1bdc2f745fd860e) (w 0x18c63b780788bdf 0x19ee17484610b61 0x16ba33ec2c50b25 0x232a341c52f05c6))) (q (q (w 0x12cc4aa4687806e 0x1a7e36f85688967 0x97c12d81370175 0x15fe2dc857e8d4f) (w 0xfda354c15905d5 0x172355c4730726 0x1ad2358c451089e 0x20b42cd46b59162)) (q (w 0x4c4425805c8dbf 0x1bb621e843b0432 0x13ea413c4470b26 0x9ca416c05900ae) (w 0x6ac1354835835e 0x198637b8660911f 0x1f5a458c3b10699 0x115c2d948b78796)))) (q (q (q (w 0x7c60f882ae9197 0x208e1dc882300c9 0x16ca4bcc50f0b31 0x824157497d8a62) (w 0xf421180f89303 0x26560c082ae9317 0x1f6a4cec03d01e5 0x22c423949a389be)) (q (w 0x197634a865c9163 0x1922e1c5c30001 0x1b5c34e46478c8e 0xf2c1fb46d58daa) (w 0x13c34a85ea934b 0x26ae10681f48bd7 0xaba2f7c5ef00c9 0x13c402e49af83d6))) (q (q (w 0x54c15849cf89de 0x1aee37d86ba93a3 0x3ea269c4d30881 0x1b5c35f40fb807a) (w 0x275e46684728d7f 0x166a4f3c365075d 0x6540fa49e9937e 0x9c48c49eb8322)) (q (w 0x17f61bd85fc9233 0xc820cbc025032d 0xdc0d94321804e 0x59e04381668367) (w 0x352127c089049d 0x7ec10f40d5806a 0x5ae043816a843f 0x5a201fc033007d)))))) (q (q (q (q (q (w 0x2241284169810e 0x936044824c84a3 0xf0205dc0230175 0xe419d43c18116) (w 0x9e01389128677 0xee2055c01b0155 0x6401d43b98106 0xc6600f83188077)) (q (w 0xcaa196c0310659 0xbc0d1432b8062 0x68601781a08347 0x632061c02d0185) (w 0xe4429418d803a 0x244e148898a90a7 0x22e3c5c70001 0x172c00045c98b92))) (q (q (w 0x62e680008b97 0x13a2e6c5e9009d 0x17b402745e78bce 0x1962fb8064809f) (w 0x4b22f4c61d0259 0x18840a5412d8c3e 0x52e311814a8bdb 0x8b2103c63b040d)) (q (w 0x18fc12b422d8c7a 0x95e32082568bef 0x15a230ec6e30ad1 0x1b942b4461f8dc2) (w 0x81e36b82068ad3 0x1a4a310c6a10d15 0x1a8409646238d42 0x52e32c814a825b)))) (q (q (q (w 0x17b231dc6ff0d19 0x1bec32145ed8dfe 0x18fe37d868e8c7b 0x187a320c6fb0d3d) (w 0x1bdc31b461f8dde 0x189e37c86268c6f 0x1782321c6f90cd5 0x1b9c2e345e18dce)) (q (w 0x17de37385f68b8f 0x172232cc6c90cdd 0x1b242e645c98d92 0x172e34a85ca8b9b) (w 0x1802032c69500c9 0x192c30446018c96 0x18ae325862a8c13 0x13a000c64b0001))) (q (q (w 0xd400a404f8c96 0x1c60388014806b 0x52325c70b0029 0xcc00a40298052) (w 0xde01b80148067 0x5201cc0390029 0x1bc00a406d80da 0x19ae3a2801480df)) (q (w 0x52337c7470029 0x1d4c00a468b8ebe 0x1a3e3a780148d1b 0x52349c7630029) (w 0x1d9c00a46958e96 0x1a863b980148d3f 0x52364c76f0029 0x1d6c00a46d78eae))))) (q (q (q (q (w 0x563b580148dc3 0x1e2004c00900f1 0x3403c400b8016 0x1f4015803a801b) (w 0xfe010803e8077 0xa200bc0170c95 0x8401940298e1a 0xce388866a8043)) (q (w 0x1a2a03cc7130cdd 0x1c7c346464b8e56 0x19be38d868e8cd7 0x1a52345c72f0d25) (w 0x1ccc34f468d8e2e 0x1a4e39f86a08d1f 0x1b5a34ac73b0d91 0x1c9c370469f8e46))) (q (q (w 0x5639b80148d43 0x1b2623886d50aa1 0xbf236ac18b0909 0x65a36bc16504ee) (w 0x1b8612f825d042a 0x1102371c059022d 0x2e42fe86e5822e 0x96a373c3ed07d6)) (q (w 0x55c06a46ef82fe 0x119c03a84628def 0x94011825e88c7 0x96039846a8047) (w 0x45a233c3ad0a7e 0x13fc260453f82a6 0x201440487ff0df3 0x1bfe1d4833a8df7)))) (q (q (q (w 0x1c2e3d689450f3d 0x1c361db83b50bc9 0x1c461d083a90699 0xfe20f3c1e709b5) (w 0xc5c1ec47138796 0x1c6e38089628e2f 0x81a38fc4e50da9 0x246c261420789ca)) (q (w 0x192a391c63b0d72 0x1e2400680090016 0x1c9e14488e08c97 0x1cae041807f08e5) (w 0x30a397c41d1211 0x2022302c5c30c0a 0x41441547338496 0x91c0ee82068e6f))) (q (q (w 0x11ba103c18b0576 0x143c43340d981b2 0x1cee12185e4848f 0x114a39fc5d90e11) (w 0x270423647458276 0x1d2e125854e8e8f 0x196a3a7c24b0dad 0x5bc0d147538cc2)) (q (w 0x9b20d1c1c30382 0x92c17a41c1819a 0x1d6e2f7865a8eaf 0x20623afc3b108d9) (w 0x10223b1c19d0336 0x13fc4bb4767819a 0x1e2c3b085e48ed7 0x13ac02786c48edf))))))))) (q (q (q (q (q (q (q (q (w 0x1dce13c88a48d8b 0xf4c2e3478985aa 0xf1c1e4882e8f17 0x111c20e83ec90cf) (w 0x110404e853e91c3 0x238409b805d1096 0x163c10c808f104e 0x17f2047c4470b26)) (q (w 0x20842c84827874a 0x164c376858e9213 0x139c1db85488ddb 0x3400480369317) (w 0x27be0b1846e93db 0xfe24f8c3c30c3d 0x230423649f38786 0xf1c18983d893eb))) (q (q (w 0x24a418b83e08627 0x8a40dd49f78bde 0x2040e149f98446 0x106448649fb80fa) (w 0x1fb24fec0cd121b 0xc4c49449ff8786 0xc4e2f785f30b8e 0x28061e383c90b85)) (q (w 0x170a501c643102d 0xc5c18a8929014e 0x205c500899b07b2 0x24144764a058bde) (w 0x282620d8766940f 0x282e1e7809507f1 0x6c00c861101c1 0x6e28787fc8033)))) (q (q (q (w 0x19ba070c00b0d29 0x2540844a0d8016 0x1d040004095828a 0x5161ad8671009e) (w 0x1d063ec85070fb9 0x1102507c1ad04d5 0x3fc2164a1182a6 0x2846508843a9427)) (q (w 0xf0250ac4e90a95 0x18ec34b439f873e 0x28662c3843a942f 0xfda4efc42313bd) (w 0x20c3864a1b8786 0x28761e683f68e1b 0xfb250fc37b0881 0x10441f54a21888e))) (q (q (w 0xb4416988189447 0x289e0cd8490944b 0xbea514c4190ecd 0xfea515c27702ca) (w 0x153a516c031005a 0x1522517c0830102 0x23ac0ea454993b2 0x1a042b448eb925e)) (q (w 0x25fe1e1897e9463 0xfaa519c3c50859 0x3401a4a358622 0xc7c5114a378016) (w 0x117c29b85b29447 0x104e20984069473 0x28ee2f586290319 0x35251ec28304d5))))) (q (q (q (q (w 0xdc418c4a3f85d2 0x290e17082ae9483 0x9ac04d82df01a9 0x25da522c28310b6) (w 0x1b424dfc59f137e 0x8d44d54a479176 0x78a524c2b1056a 0xada0f1c22502ea)) (q (w 0xd2a112c2b10416 0x1acc2484a4b8646 0x293e182833a949b 0x294616582cd00b9) (w 0x294e19383291031 0x125252ac4b1069d 0x295e1fd86898d12 0xa3c52cc0b704b9))) (q (q (w 0x29760a6816694b7 0x20aa52fc3a50881 0x1612530c317062a 0x3043b14a63896e) (w 0x23fc2374a65892a 0xd2c1cf834e91ff 0x219c312818c873f 0x1944456894094cf)) (q (w 0xfc24a0c16505ee 0x57c2374a69888e 0x29b6095894294d7 0x29b417b81271285) (w 0xbec09482f4824f 0x29c613a81ca94df 0xd62539c9970dd1 0x17343224a758602)))) (q (q (q (w 0xb3c07e82b08c8b 0xfea53bc59d085a 0x14542f749839306 0x15c445582f694f3) (w 0x29f60fa82b494f7 0x29fe0f782e3056d 0x128a0f7c1ef056d 0xf141ed41a98352)) (q (w 0x2a0e16282609503 0xbd2542c2b912b9 0x6ca543c2270442 0xb842d94a898472) (w 0x2a36117824e9517 0x16ca547c1430b39 0xfea548c53308b6 0x16dc2d843fb8786))) (q (q (w 0x2f4167826c9527 0x237605e88dc952b 0x157a54bc3b10691 0x166a54cc3b10482) (w 0x23f44f94a9b8a1e 0x2a7e0698272953b 0x1a54140896b0d19 0x1400180230506)) (q (w 0x191c16d4003800e 0x1e0a780d4800b 0x20aa011c5b70b5d 0x2a860c586478312) (w 0x27e60ce89f90921 0x205c0dd82010b89 0x1b5432347638ec6 0x27e43b14647890a)))))) (q (q (q (q (q (w 0x16823b1caa10c8e 0xa340cb49f985b2 0x216a551c25d04c2 0x2a960018037006a) (w 0x9ec12e80b50d19 0x28ac3464aa784ea 0x19bc16782810496 0xd4445827304de)) (q (w 0x13b400a8003006e 0x2a9c2ba86f50bb2 0x1a5403c8821059a 0x462553c003154a) (w 0x8240f94aa98266 0x2ab609881169557 0x93a4a0c27b1281 0x29cc2b64aaf8422))) (q (q (w 0x2ac605c83ec94e7 0xfda2a4c5490de1 0xc2f848bd917a 0x208600188208be3) (w 0x213202ec00300b9 0xc419484d8006 0x22e600188b89067 0x1a9a48bc003122d)) (q (w 0xc4e746a78006 0x1ac600186b0939f 0xda01cc0030071 0xc03840378006) (w 0xd6001803480e3 0x1ba036c00300d9 0xc4f6406f8006 0x1bb600186ec93db)))) (q (q (q (w 0x28da484c0031211 0xc5284a378006 0x287617f8a1c8007 0x11b2528c2490bc9) (w 0x243464ab3876e 0x1a363bb800b001a 0x19661ad86590c35 0x46252fca5f0879)) (q (w 0x24ba55ac0b30172 0x122a55bc56f108a 0x164a245c01f003a 0x22e255cc821059a) (w 0x2aee2c9858f0592 0x11b40a3822b1045 0xc5c519859d13ea 0x224c31f88811382))) (q (q (w 0x1bac37486f31362 0x94c3204abd8ada 0x1e2e1e8878a957f 0x2b061c5813b00b9) (w 0x92c2b7887b0a95 0x2b0e311870690f7 0x2b16146828f007d 0x2992563c859091d)) (q (w 0xff428c83cd079e 0x216447d8ac707ee 0x2b1e10c805c94cb 0xb0e16082c300b9) (w 0x4dc5634ac984b6 0x2ea563c25f04b6 0x2a241364acb8022 0x137c2604acd84de))))) (q (q (q (q (w 0x2b4616282ae959f 0xfb2569c30d0675 0xc441ec4ad5816e 0x1e0c1e183f7123e) (w 0x2fc0b98a52923f 0x19041fb822b0182 0xf2c2ce87131362 0x1bac3a1807b0e1e)) (q (w 0x15b437488fb1102 0x10f4162880c95af 0x192c02980550b2a 0x120c24384dd15ae) (w 0x22ec034806700d6 0xfb451a856d0dd6 0x19c035846b123e 0x1bac443859707ea))) (q (q (w 0x20362b686e911f6 0x20343bb8ad5123d 0x1ba447d86eb110e 0x26da406c0510ada) (w 0x21c0428275122a 0x1e542868816922b 0x13740c4855f0b86 0x6ac3bd8483090e)) (q (w 0xb3c115814904e6 0x2f42cc859d09fa 0xfdc1fe83cf079a 0x1ba445d888111f6) (w 0xc8448a85710dd6 0xd3c19183050622 0x1ec3878055069a 0x1d0c0458089010a)))) (q (q (q (w 0x18d2182c80d0f1a 0x129c3ca878d03aa 0x15b437488810f1a 0x95a182c80d060a) (w 0x159c1ed42578b92 0x143608a8440879b 0xd1c24c8323115d 0x18d60458085069e)) (q (w 0x26f2406c3090641 0x18d631a88430e0a 0x18d4457c5b50f39 0x1541ea880d1186) (w 0x247e0b289c48c6b 0x203431a8a550f29 0x22c042805507aa 0x26de2dd88c28c6b))) (q (q (w 0x269a51ac0b3109d 0x27644dc89770646 0x7543818705133e 0x13fc26f808b010a) (w 0x23c445789b70f2a 0x22be3c688c30f22 0x269e23f80b300f1 0xfac18483ed115e)) (q (w 0x28d424986350f06 0x124c31a878307da 0x25d2457c4170c6b 0x15423b84fb127a) (w 0x150c31a849300a6 0x10744068348927b 0x1c0c4cf88db0646 0x15dc2da879d137a))))))) (q (q (q (q (q (q (w 0x18d4045808500aa 0x74a4bac93d0f1a 0x6643bd84b7051a 0x267c4ec88d912ee) (w 0x26d42cf87030e0a 0x24f43c68089010a 0xb143bf858f09ba 0x26d624989750b26)) (q (w 0x110404f84b71599 0x25ec14184650b02 0x11f455389b50f3a 0x13ec26784cb08fe) (w 0x1ac02a89750b1e 0x150c249806700a6 0xd22249c93d115e 0x243a265c98d061a))) (q (q (w 0x22be1f882f30166 0x25843ce84fd1291 0x1e44062885d135a 0x1e5431a8477094a) (w 0x12c4265490f8926 0x21402a880d082e 0x124c3ca86350116 0x124e31a841d121e)) (q (w 0xee2265c0b307e1 0x22bc1f546358cea 0x243e08a82b4915f 0x15b2457c051115d) (w 0x2adc3ca487390e6 0xc444ee885d122a 0xc143ce83f5115e 0x2176249879913aa)))) (q (q (q (w 0x1bac3ca88bb125d 0x22bc188856d094e 0x245642e84930f32 0x1e5425c8a71156d) (w 0x124c3cc8089010a 0x256426e8924927b 0x12040bf8183127a 0xc143ce885d122a)) (q (w 0xc44249879900a2 0x1e444ea88af0612 0x11a416286e6860b 0x120c26e859512b2) (w 0xc44028806700d6 0x227a373c9d5115e 0x20e4378856f04fa 0x24f425a877b0dce))) (q (q (w 0x213c03c817f0306 0xcf442f84070136 0xc2418884930f32 0x1444ea83ed115e) (w 0x1b9e18287870f22 0x1e7427e85b70ac5 0x22c044860d091e 0x210c378860290bb)) (q (w 0xcd43c6832310ba 0x27540458085069a 0x1752301c4930f32 0x180c3ca84ff09be) (w 0xd3419183350f1a 0x21418287870dce 0x275445783110116 0x27541f689a70f22))))) (q (q (q (q (w 0xc1602888af0612 0x1e0c2eac0a31285 0x71c0e4825f060a 0x123403481830366) (w 0x1e642b686eb110e 0xa2c21241c78926 0x2140e583050926 0x49c55040898112)) (q (w 0x1c3c16780890ef6 0xc5c3c3874300f6 0x61c1828783062a 0x11fc23e8079011a) (w 0x120c2428273018a 0x176437588871176 0x124c3cc856d0dea 0x72610082f48113))) (q (q (w 0x171a301c0ad01e5 0x1ec38785e7157e 0x15b437583c30e86 0x1dfc24987990f0e) (w 0x14426e8595058a 0xc143c18315062e 0x1ec12a864080f7 0x1bac44381270786)) (q (w 0x1dfc49d82f50402 0x15b437a85d9058a 0x1e6418287830f0e 0x13742ca82b90926) (w 0x71c490808900a2 0x1e1c2b686eb110e 0x124c3cc83050f06 0x9ec301877680f7)))) (q (q (q (w 0x1e540e7847d00f2 0x9b40c18a89096a 0x21403d827504de 0x1bac45d848d010e) (w 0x1ee24987990ada 0x1ea044c09f0879 0x2141a483470bae 0xf0c02a880d0116)) (q (w 0x1e1c2b686e911f6 0x124c3cc83050f06 0x1ee035848d15a6 0x25b20e3c0d1081d) (w 0x1ea301c7770926 0x682301c6030ece 0x12e42e181b50c5a 0x120403c84ed011a))) (q (q (w 0x8a424687430e1e 0x12140b78483062a 0x15b437588bb09ba 0x124c3cc83050f06) (w 0x192c4a38a808dcf 0x1e743bd84570316 0x1e4427d850f096a 0x1ac02a86e708fe)) (q (w 0x1ec034806700a6 0x120c18a8317110e 0x22ec26e848502de 0xc143c1856d0dd6) (w 0x164a033c4930f32 0x11fc27d82590aae 0x14e028805300aa 0x3d402980ad00f1)))))) (q (q (q (q (q (w 0x21c033877701f2 0x1ec202830d069e 0xc8c24a848f0c06 0x20340458085068e) (w 0x15b4378884300aa 0x14e2498799060a 0x21407c825901e9 0x24ec17b4067810e)) (q (w 0x1ddc15c827502ca 0x14c2ca806704de 0xc8c20284950332 0x1440458085068e) (w 0x180c03d8055101a 0x1bd42ec86f11086 0x124c3cc83050ada 0x97c04d86a680a3))) (q (q (w 0x1ec20c89ba80a7 0x146249879900a2 0x1e542ba8845039d 0xd243bd84a704fa) (w 0x35c21283351272 0x124c3cc808b010a 0x11dc02a8305101a 0x184a033c0510f1a)) (q (w 0x124c3cc806989be 0x1e3423b80c50f22 0x31c079406b80a2 0x213c043808504ea) (w 0x1e1a03cc0510f1a 0x1e6405e80c912fe 0x213c18287830926 0xfda03dc0510f1a)))) (q (q (q (w 0x1e1c1e184a712e2 0x20343c1808b010a 0x1ba447d8055060a 0x1ac3ca80790ae2) (w 0x11dc17980670eee 0x124c3cc80510f1a 0xbcc03c807b121a 0x1ddc028878d08ee)) (q (w 0x12641a3406780ce 0x20340458085069e 0x1443c68055060a 0x92c17e405180ce) (w 0x19e1b3843a80ab 0x1ae16b851b0b35 0x1e647d88811145 0x224a03dc0c107f1))) (q (q (w 0x91452840858786 0x22e0a483f8810f 0x2212062c41d114d 0x229a07ac4b7082e) (w 0x13b42c740f98836 0x14044f48976839f 0xbce54e870284fb 0x15ba182c4e91251)) (q (w 0x5ec0cb441b84f2 0x126616c859c8927 0x11d2301c28104d9 0x81417e464b86ee) (w 0xc5c44942018402 0x1c3e45d84828dcf 0x12123a1c1870c25 0x189c0c6477782de))))) (q (q (q (q (w 0x3c0bd86a68c4f 0x1dfe14688de8ef7 0x3ea2bfc4b10afd 0x3ee145841f016e) (w 0x9823c1c1a504d5 0x107c1f64787816e 0xafe32282be8f1b 0x65a322c2c50b29)) (q (w 0x27644a2479182fa 0x14c0078acc8f2b 0xa0413747998d4e 0x221c490479d819a) (w 0x21760af8936909f 0x1a1a44fc00b13d9 0x27c003468780a2 0x24006868a800f))) (q (q (w 0x2aaa345c0510016 0xc0452048a382fa 0x1dbe396876e915f 0x2a8246fc03114a5) (w 0x4bc02e4915803a 0x9e44b4492580a2 0x227e028889e926f 0xe0419049398476)) (q (w 0x14ea49ec34b069a 0x14d42d74947847a 0x117c29985ac9293 0x2526173894892c3) (w 0x5a409a803d01ed 0x69c13540f782ce 0xe741bc83c0826b 0x1440048a3682cf)))) (q (q (q (w 0x25a604f811686f3 0x110c21d8133022d 0x25d61be836a92db 0x10ac11583990d95) (w 0x220431d859d0b32 0x190438085a28d97 0x269e0af870c931b 0x10f24d6c52d0b59)) (q (w 0xcc420349b582a2 0x26e608682b4936f 0x25a24dac1591369 0x141c55e4969829e) (w 0x16ca4ddc9b1078a 0x4406a49bd8a72 0x2776068827293ab 0x27a60288ab90b1d))) (q (q (w 0x112c22680031211 0x8d40f949ed80a2 0x19aa51ac4db08fe 0x1440058009001a) (w 0x28561248a148cd7 0x144004800d154d 0x16844d08490946f 0xa0c04d86e09483)) (q (w 0x2742528c00f10b6 0x4cc4b449d182b2 0x110c43c843b14a7 0x2832538c3a714ab) (w 0xfa506c051001a 0x12ac1a483450846 0x85c1314a8180a2 0x14416142638432)))))))) (q (q (q (q (q (q (q (w 0x116c22e86308587 0x34070463180a2 0x85c13040e180a2 0x1440018591153b) (w 0x11ec23c86949543 0x2ae620a83ee9557 0x144224844500b9 0x2af627684da8893)) (q (w 0x128a4ccc2851331 0x24006800b0072 0x128a55fc051113e 0x54455443338666) (w 0x17c2554c2b5055e 0x14441045f180a2 0x176028805c9043 0x213201fc051007d))) (q (q (w 0x144429484d80a2 0x20ce028883290a7 0x245a45cc0511171 0x1442bd491780a2) (w 0x273e02889ce8af7 0x32358c0510d61 0x144004400d80a2 0x2e028800a8013)) (q (w 0x1bb2047c051011d 0x14448446ed80a2 0xe02880029213 0x2b2255dc0511575) (w 0x1445634ac980a2 0x2b160288ac4958f 0x1e32028c0511581 0x7a415740af815e)))) (q (q (q (w 0x46402e8151058e 0x72610281c88f1b 0x1f643dd80fb0f51 0x2aec2ab864481f7) (w 0x2b5e1a985e49583 0x2b6615a81510231 0x163c56dc4f70005 0x64412d4add8b26)) (q (w 0x2b861258a2a95bf 0x1672571c4df0fcd 0x231406d4ae5938a 0xb9c4de4ae78a1e) (w 0x163c227800295d3 0x10742bf4aeb8b22 0x245c56d8aea8aff 0x2bbe13d87aa95db))) (q (q (w 0x1724d7c2c7135d 0x10f421d810d06c2 0x2bce1e2899a95e3 0x22e257ac1ab04dd) (w 0x191457bc25d016a 0x163457b4af9858a 0xf0c4c1856c8b1b 0x29e628b8a789307)) (q (w 0x2bde26d818503e5 0x2bee29b853906f1 0x2bf60d882e704d5 0x2bfe05d8057032d) (w 0x11e401a46a78d4e 0x9fc09a4b0188f6 0x744107824e826b 0x24e42d941d183a6))))) (q (q (q (q (w 0x2b82127c37905ce 0xaf438648a99152 0x2400586a09607 0x9fc44746a1801a) (w 0x34c250840e960b 0x84c12644a188c2 0x1a4a2b1c5630aba 0x1ec2583c009001a)) (q (w 0x23fc1ed4b0992d6 0x2c2e117856091ff 0x179a586c0d11601 0xba454f4b0f8cca) (w 0x9cc4ee8b00953f 0x71c22f80089623 0x2bee0698afa9627 0xcca19bc3370071))) (q (q (w 0x33c13943338a6e 0x11845894b1585d2 0x6144d541c7838e 0xb9c174800c830b) (w 0x26de20889b69627 0x2c4258bc52f0045 0x82c0fa4b118362 0x82e0a982b713a2)) (q (w 0x2bb24e8c45f113d 0x2c0443c4b198b6e 0x274623089d09637 0x1d5a58ec9190691) (w 0x3fc39b4b1f84f2 0x2c864d382fa8e6f 0xb6a55cc0b71571 0x9544cb42db8c92)))) (q (q (q (w 0x297c2fe84408c93 0xb2c27c85909647 0x2c1e0058b06964b 0x674593c5130921) (w 0x21be43784909653 0x16524dcc2c31371 0x17643574b2b8556 0x1fa449787e68d5f)) (q (w 0x2cbe2de858e965b 0x752598cb2b14bd 0x2002441c56d1106 0x2cce40487fb15ce) (w 0x96a59ac73f15c1 0x15b43fe4b37851a 0x6e00d88029673 0x45c175845b087d))) (q (q (w 0x3c190891900b2 0x2cc403b80750026 0x1f1c1e187c49677 0x1f741e187e8967b) (w 0x2d061a183ec967f 0x297c5a1c117025e 0x2cec5988075001e 0x2cc6097811694bf)) (q (w 0x2cee03a807705d5 0x2d1617482e70015 0x10fa372c00f0dc9 0x1b945a3c15902a2) (w 0x2d262ec8ae08dcb 0xc8448c80590dc9 0xaac22046e58026 0xb740054b4b8b2a)))))) (q (q (q (q (q (w 0x246421d8159169b 0x2a372c6e514be 0x2c8a5a7c2e305ca 0x1cc372800f1686) (w 0x297c4da800b08fe 0x1740c9821a9687 0x4341178235063e 0x26d40058b230556)) (q (w 0x11fc5a18a5f0dca 0x1b96205846a8437 0x163a52fc09d1661 0x4c42ca4b318b52) (w 0x2d0e235840b12d2 0x2d46402892f1011 0xd0c03b833d1685 0x2464220843b1662))) (q (q (w 0x1b8c1904b3180e6 0x1104371c00d0012 0xbac48c881d1687 0x2cc65988919168e) (w 0x2d2a5a9c0090029 0x2d02598cb311232 0x2c8c0a88b4b94be 0xa2c12e4b319662)) (q (w 0x1f4455b87ce96ab 0xd0c5104b578f9a 0x17f4183807096b3 0x2cc45958b22860f) (w 0x6600c87149657 0x1f3a38ac87d1061 0x1432598c7cb0a0e 0x10ea5adc009074a)))) (q (q (q (w 0x2a6a183c83f060e 0x79c51a4b5d9342 0x24645a141e7847a 0x203402d8a349687) (w 0x79c5a1843b075a 0x215a5a3c919168e 0x2d1c184806f0686 0x10f210dc21b1656)) (q (w 0x16a417548579696 0x26d410d858f10ae 0x17210dcb2b168e 0xb1c16482ab143e) (w 0x98210dc21b0b2a 0x54408b42ab8586 0x1faa164c4430266 0x1bc42b687df1242))) (q (q (w 0x1a0635688390d02 0x1ab610d83871019 0x1d40a885fd0885 0x20e64788116901b) (w 0x86e10d84470d59 0x83e107821104c1 0x1b2108c23d1615 0x11fc03646ad8142)) (q (w 0x22a613d88a8943f 0x982585c27f04bd 0x2ea09dc1390276 0x2cae130825b0502) (w 0xb2600883670591 0x279a41dc83b0add 0x1ab24f3c45b0a66 0x56440646ad88fe))))) (q (q (q (q (w 0x200c4978806901b 0x2163408b2d010a 0x2143ee892f0fb5 0xb7453e40858d02) (w 0x1fec28788008d03 0x141c28087f894fb 0x126c11f4a7d94fa 0x16441c41f783ee)) (q (w 0x1d42fe48398882 0x9a42bc43b10ae 0xb543e64b47888e 0x2d7e0d882729697) (w 0x215e21d88571231 0x11045b0c8f10a7d 0x2d960a98a5e96c7 0x23c2510cb231442))) (q (q (w 0x110402c853f094e 0xd0c51083211232 0x16725b3cb4710ae 0x25a41394b699696) (w 0x2d0c26d84410466 0x2d942204b6b9232 0x11fc01a4b6d8876 0x287a5b7c40b01a2)) (q (w 0x14840114b718222 0x27c03b86e48047 0x11045088af70a7e 0x246402c805b0876) (w 0xa372cb470642 0x15543728b73863e 0x2d1c01181cf0b2a 0x2d9c19e83430436)))) (q (q (q (w 0x15560ca825a8047 0x7ca372c11100d9 0x119c23584db00ee 0x25a429f800f0816) (w 0x16402d84411422 0x7ce01383211232 0x14e4128847b03ed 0xc84371805b095e)) (q (w 0x17f42208b6d16b2 0x215c011821b08b6 0x8c59741f7968e 0x20e20fbc1f7168e) (w 0xd0c51083211232 0x7de5a3885703ee 0x14d45b5425188ee 0x10ec0f9845b1686))) (q (q (w 0x2d1c190891900b2 0x1b8e04d803488cf 0xcf42338b730b29 0x8c10d82510686) (w 0x1652011c1f7168e 0x17f41b081f78006 0x2d1c0118a1100ea 0x94613f825a8047)) (q (w 0x1f2a233c9ff0fc1 0x27c01a483985aa 0x27fe287883890af 0x284644f837904e1) (w 0x27fe2ce89ff1695 0x2ea510c5070b3d 0x2cbe130825b051e 0x97c5a1c17f0dc1))))))) (q (q (q (q (q (q (w 0x9c2c74b598506 0x2d9e01185b5011e 0x17f45b5c07514bd 0x2d825bacb6d1646) (w 0x2d9c21d844103e6 0x16419e8919004e 0x12ac25883430642 0x2db41f641f38046)) (q (w 0x9603b80248643 0x7ca19ec9f30fc9 0x1654001837b0642 0x8c5a3858f0aee) (w 0x200c20d87bc8047 0xc86322802283e7 0xd0e13080f104b5 0xaaa5b0c0270641))) (q (q (w 0x11244c0c2c31302 0x2d84190838707d2 0x1ef2011c0230436 0x226a02ac80100aa) (w 0x166210dc1d50a02 0xf0c123432194fa 0x10e621c84d8870f 0x86a26cc5b90d05)) (q (w 0xeb42b0468389be 0x27fc2cc489b8742 0x2d861d6853c93ff 0x8a5b3c1b31479) (w 0xb1c15940238612 0x2dde1618b2e8567 0x200a1a1c0030685 0xac25bcc7fd0c1a)))) (q (q (q (w 0x4ec59546818d02 0x2df61b1800c96f7 0x3825bfc36300e1 0xd7c02e40e18012) (w 0x2e0621e843b021a 0x2d325c1c44907e1 0x116c4d64b4d85be 0x2dfe5bf881c935b)) (q (w 0x166a5adcb5b107d 0x11f434a4b8594fa 0x2e0e05c8b82970f 0xcfe207833f0811) (w 0x203a5c4c0c70069 0x2fc46f4b8b883e 0x1afe35f8704971b 0x2e3e13c827b0f3d))) (q (q (w 0x36e3fd80db1001 0x2e46068832f0071 0x2dea5c9c65f0631 0x191441984470412) (w 0x227408a810d1172 0xb3c41c82c515a2 0x270c3dd87731073 0x1e4610487908ee7)) (q (w 0x227408681151656 0x241c16282cf15a2 0x1ba444089630f9a 0x26a40114b958ada) (w 0x19143e649a98622 0x111c576855712c6 0x2e540f986e91102 0xd841c641f38ee6))))) (q (q (q (q (w 0x2bb64198af08ee7 0x2bc6018802f0929 0x12425cac1eb00b9 0x120a5cbc19d0a36) (w 0x594325847506ea 0x1bcc4e086eb1176 0xabc0868b948c97 0xee25cac2c30562)) (q (w 0x6240e14b998ce6 0x7e4178803b140a 0x9e4419846f126e 0xe322eec5ef0bba) (w 0x7dc1b08a05877e 0x23b427682d90bba 0xddc24145dd8b3a 0x17bc33983b9062e))) (q (q (w 0x2a3e237846d151e 0xd841df844b0719 0x1cac2ee4b9b89da 0x22044e088e315e2) (w 0x22ec44388951086 0x1bc437486f30a36 0x9e420d888d0dd6 0x16741678b948bbb)) (q (w 0x1e2437487c51102 0x17765cd85dd0836 0x17725cec39308d9 0x2a3a2eec4ed0046) (w 0x1d342cc88ed0a36 0x245064a8f8ef2 0x22044e08a8e941b 0x1bac37486f31176)))) (q (q (q (w 0x150c2ee87b50ada 0x20e42ce45dd83e6 0x17742b686e91102 0x1fc04082fa8bbb) (w 0xc7c222838c9073 0x11162778361077e 0x2e543c4896b0f41 0x1ba4440859d059e)) (q (w 0x1e7a277cb8b0ada 0x13be277896b1716 0x13ba0e1c03b0385 0x7cc2ee84450046) (w 0x2e0c05c8b40888b 0x111427889cf0892 0x1a520f9c1f30bba 0x57c2384445921e))) (q (q (w 0x13c640b83b909df 0x1eba2eec3b908d9 0xee40ae4789924e 0xca4247415d902e) (w 0x19dc0ae45198a32 0x11120aec04f0b8a 0x20cc0f5847f08fa 0x8c5cd800303ee)) (q (w 0x2b45c3444583e6 0x11fc3c4828104ba 0x258c38380031382 0x8c5cd84450fa2) (w 0x19d4278444583e6 0x11b42e2839309e3 0x20cc0fc867593de 0x1e5c3b687390c8a)))))) (q (q (q (q (q (w 0x2de43ef894f0a86 0x1c1c307899f1382 0x2b9c2cc819d0e06 0x1114401850f0f82) (w 0x19124e7c1f30ffa 0x2aa4e7c9cf088e 0xc5419283dd02ba 0x17fc12382550b8e)) (q (w 0x24a42e685e710ce 0x1ce42a1820713de 0x206c38287970eda 0x166438389c10e06) (w 0x1f7c4a787df0a1e 0x2b9c0cd819d0fa2 0x267c5bc860f0f82 0x1ff428785990e06))) (q (q (w 0x9dc4af43259006 0xfac15c841f0f5e 0x176419284470b2a 0x273c3e885990e12) (w 0x8c22288030a1e 0x7ce0f987c10ffa 0x13dc41980030b25 0x7ce0f9855709f2)) (q (w 0x982192c9b900b9 0xb042aa4445830e 0x273e41289629373 0xad2547c1650155) (w 0x163a5a0c2c703d6 0x7dc1b0838d0ab6 0x224a2adc4ed0046 0x12d40f94b79862a)))) (q (q (q (w 0x2e1e00780ba83e7 0x15ec0988b2307e1 0x245c0e7858f1172 0x8d41584b9b888e) (w 0x11fc4878692973f 0x184a5d0c1eb08fa 0x11fc3494445888a 0x20ca349c83f00ce)) (q (w 0xafa349c6931742 0x2e8639e879b13de 0x19d62888675091d 0x2602278c5c509e1) (w 0x4b417b80a3059e 0x2ca433a84f102c6 0x150c25a87c304f2 0x7e43b8873d0f36))) (q (q (w 0x1bcc4e086f11086 0x3f42b686f50bb2 0x270445d894f1742 0x202c2b686eb0de6) (w 0x1ffc14987e103f2 0xa043d8412d83e6 0x2b2413a82f702ca 0xac415a82cf0412)) (q (w 0x7e41498ba1025a 0x1bd42ec86f31382 0x15b437588bb129e 0x20cc0f987e11016) (w 0x7cc40284470896 0x155e2ab8594825b 0x7cc349812d1581 0x24540468b7a8d27))))) (q (q (q (q (w 0x1c3c2428315030e 0x22ec2f586c309d6 0x17ae169882289d7 0x1702275c9ef09d5) (w 0x21cc1f087b1030e 0x1f0c27583170c96 0x1cf43cd8543096a 0x270437588870ee2)) (q (w 0x7e43f0856d0de6 0x17ac17b44eb9016 0x13c40b182bd08ea 0x1f0c13c8b290cea) (w 0x1cf43cd8543096a 0x270437888430ee2 0x15b437a85d90de6 0x22ec275894f09e3))) (q (q (w 0x1f840fc856d0dd6 0x1ffc40584471066 0x164a275c1f30fa6 0x1a4c27585578aae) (w 0xa2f5c2c50b83 0xb4c40b46758896 0x1f0c10384f08d27 0x13c62b686f1096a)) (q (w 0x156c40287d31016 0x1ffc2f5867506de 0x17062e0800303e6 0x20ba2f5c17f032d) (w 0x24a4324c8670c92 0x208e20f8ad48d87 0x4b25bdc3c90155 0x2b0441984371682)))) (q (q (w 0x13aa096c5c1058a 0x253c27844eb8cea 0x1f4c275855b100a 0x1bac45d87e1025a) (w 0x202c3e182790ade 0xc62096c1f30ffe 0x249c3d844eb8eb6 0x4b422383eb083e)) (w 0x1bcc45d89c11352 0x1f0c13c856f0dd6 0x4b625a81f31016 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta0 : List (Nat × Nat) := [(0,0x332042011004800c004),(1,1671357),(2,0x3f013807e03a0170078020006),(3,0x6b026c130097),(4,0x6702b813c093),(5,0x6702b814609e),(6,0x67030c15c09e),(10,0xf00610288124070),(11,0x610288124005),(12,0x8c0260070005),(13,0x1f00ea07301fc0f006f),(16,0x610288124089),(17,0x7603a41b60c5),(18,0x7f037c1ac0af),(19,0x6e835018a0c2),(20,0x610288124007),(25,0x610288124011),(26,0x61028812e092),(27,0x61029c144092),(28,0x638308144092),(29,17716936713),(31,11275534473),(39,0x33204c0160070020004),(40,0x76837417a0ac),(41,0xd405c0290130097),(42,0xa003c01d40a803500f0070020),(46,13691617436),(50,0x32a04e0170078020006),(51,0xeb06f03701b60c3),(52,66528037658660),(53,0xbf01fc0ce02f),(54,0x61028813e092),(55,0x6102bc144092),(56,0x678308144092),(60,0x19d03f815c0a404f),(61,0x15602b814803e019),(66,0x1f00f007503581a8044),(67,0x71027013006201e00e004000c004),(68,0xde06e036c12e093),(69,0x15602b814807e01f),(71,0x10007c836c1aa0ba),(74,0x11a02d0070036017),(85,0x11400e006002a012),(87,0x6e0354132093),(93,0xd404e026012a092),(97,0x11600f006002e012),(98,16711852201),(106,0xd604f026012e092),(108,0xb0006402e015),(109,0x5981e00ea07301fc0e0026),(112,0xf806702b813c078),(122,16711868585),(123,0x1b00b8054828413c096),(124,0x7c835c152099),(125,0x1cc0a00330150050018),(147,0x55028005702a80f807001d),(150,0x1fc0f807883a41cc0db),(154,12752117929),(157,14832402589),(162,0xd404e026012c08402c0110070024004),(165,0x36203e010007c034016),(174,0x5800e004e02600b805801c00c804000c004),(176,23622557721),(179,16107839691),(180,10805821592),(181,10805805208),(194,0x7683a815c0ab),(198,0x12401600a004a022),(203,94569275629730),(208,0x12601700a004e022),(209,0x9404980cc03801800b8052008),(212,0x1dc0e8073831815e0a9),(217,0xe605702a014e0a2),(220,28253716516),(222,188421),(224,0x6b82f8170099),(225,0x4a021003801800a4048018),(227,0xff06b831815c093),(228,0x14003680f807002d),(231,0x8003c41d60dc),(232,0x3c01d00b805702a414c088),(234,0xbf01fc0e206b),(241,0x12a01d00b0056027),(243,0x1d80eb06502fc1740af),(247,0xeb05f02ec15e09a),(248,0xeb05f02f01760a3),(251,15839494348),(256,0x14003680e005a020),(259,0x1a903580ec05a029),(261,0x3a81be0be05d82b814409f),(263,11879686292),(264,0x2000f1076034017e0af),(269,0x7f03881b00d6030),(271,0x12a01d00c4056022),(274,0x5f02ec15a09a),(278,0x6900dc03e01800bc054026),(291,0x7f035819c0a4032),(294,97318457409704),(295,0x1fe0de067029c13c097),(296,12617851044),(299,0x108074033011004800c004),(305,0x7682e015a094),(318,0xfe07103601ac07c029),(341,0x6602ec148094),(345,0xbe05d82bc15a09a),(351,0x13007a03a0160070020004),(353,13691756731),(356,0x3ac1bc0dd06d830c17e0ba),(365,0x32807e01f80e805c01e),(377,0xbf815c0aa016),(386,0x6100e206d0260070020004),(387,0x3a81bc0dc06d83141760a2),(393,0xaa015409c02e016008803c01c009004000c004),(396,0x14402a013008a042),(398,0xdc06c035419a0c3),(400,0x17e07803a81cc07f),(402,0xdb06602ec1580aa),(405,0x14602b013808e042),(406,0x146033013808e042),(409,0xff074039c19e0a6),(411,0xe706b831c144092),(413,0xe606b033818e0c2),(414,0x2ac0e606b01980aa016),(415,0x7483781ae096),(417,0x6c8330148099),(441,0xb505280dc06b02d013808402a),(444,0x6702b813c097),(451,0xfe06b033815c0aa032),(463,0x1e00e806c0330188088),(476,0x150038014409c04c),(480,0x78034419c0cc),(486,0xaa0154066014),(509,0x15602b815408c016),(513,23019380846),(521,0xf906f035c1aa0c6),(525,25233924137),(540,0x1d60df06d832c17c0bb),(546,0x5e02500f206c),(548,0x6e836c1aa0ac),(561,0x7f037c1b40d6),(563,0xfe06b03500fc053),(581,23891640325),(585,94569275646117),(588,25636626463),(592,0x1fe0ef073835c14e09f),(601,0x8003e41e20a9),(613,0x6e0354188093),(617,0x1da0eb06e036c15609a),(620,0xff07c83c41760af),(629,0x54027013008a0420170078020006),(631,23622975519),(646,0xdc06d8328176093),(652,0x16603f819c0ae04f),(671,0xdf05d0270136092),(675,0x5000e206f02880f8070020),(676,0x17903881b80d8050),(682,0x5e02e015a0a9),(683,0x7883a41b80bc),(689,0x4001e20ee074034015c0a8),(692,28723265586),(700,47834259308594),(701,0x7883b417a095),(703,0x7f83e41e20d5),(710,0xf10768374170099),(719,0xbf01fc0dc03b),(735,11007107220),(737,0x312042011004800c004),(738,0x31204c0160070020004),(739,0x31a042011004800c004),(740,0x322042011004800c004),(741,0x32a042011004800c004),(742,0x32204c0160070020004),(743,0x33204e0170078020006),(744,0x7f82ec14c096),(745,3449113),(746,0xaa02540ae055),(747,0xab025c0ae052),(748,3547457),(749,0x16603881ac0ce046),(750,0x1600a801c009c04c),(752,3252489),(753,16711647396),(754,0x4e02600b805801e00e004000c004),(755,0x31804c0160070020004),(756,0x34803c0100074034014),(757,11544101029),(758,0x33a03e010007c034016),(759,0x30a04e0170078020006),(760,0x7683ac17a0bb),(761,0x31804e0170078020006),(762,0x2700b803c01800b8048020006),(763,0x18d01d00cc044012),(764,0x6f035c1aa096),(766,0x7503381960c5),(768,3350805),(769,12751937686),(770,0x21008803c01800b804800c004),(772,3350807),(774,0x16603f81ac0ce046),(775,3449189),(776,1677910021),(777,8121057316),(778,3186971),(779,3219739),(782,28454830130),(783,28253503538),(784,3514711),(785,3514715),(787,0x18901600a004a022),(789,3350821),(791,3252519),(792,0x1fe0f806f836c15c078),(793,3449129),(794,0x188038014409c04c),(795,3186987),(797,3383643),(798,3416379),(799,3416411),(800,27985068082),(801,3219787),(802,15839494331),(803,0x2c806c026010805201c009004000c004),(804,0xce86140aa04201d808800c004),(805,25300672537),(807,0x7f83b81bc03f),(811,0x17f01f00f0070020),(812,0x23606a0270130096042),(814,3318085),(816,3187015),(818,3252551),(820,3187019),(821,0xce05d02b813c03a),(823,0xc20540288124028),(829,0x8003fc1ae09f),(830,17181671611),(831,12617973797),(832,0x1d40bc05d82b014409a),(833,69826572542000),(835,0x6702fc14e09e),(836,0xab819c08c026),(837,0xe606702b813c066),(838,0xce0570278130018),(839,0xea061028812406a),(841,0x62009c03f01d80b8020006),(842,0xf80610288124078),(847,0xd40610288124054),(848,0xd606702b813c056),(851,0x3501700a8051026012a092),(852,0xfe06f82fc1740ae),(853,0x2c015602b814809e020),(854,0x1d60c204f826812c094),(855,2924865),(856,14832804012),(858,0xb381fc0dc03e),(859,0x7383781ae0d5),(860,3383659),(861,3416427),(863,3137899),(865,0x6740aa04c02100ec05802200e004000c004),(866,0x3801b40d404c0160070020004),(868,0x710360140060020),(869,0x33a07f03801a80cc05b0290078020006),(874,0xb201b005a029),(875,0x14001e00c0052019),(878,0xbf02fc0fe06e),(879,0x7f037019c08c03e),(880,0x5c02a0144094),(881,0x61028812e095),(882,0xdb061028813e09b),(883,66526158405709),(886,0x8003781b80db),(887,12617973923),(891,0xdf06b026012e092),(892,0x2d407103601ac0ce04a),(893,0xb503f81e00ea07301f80d804a),(894,0xb201c405a024),(895,0xe606f835818e0c2),(901,0x5c01e00a804c01b00a0018),(902,0x38814405c02c00f007000c004),(903,27985281092),(904,0xe806f836019e088),(905,0xab016c0ae016),(906,0x17903881ac0ce026),(907,0xaa01540a404d),(908,0x8003e41b0099),(909,27918327867),(911,0xb201ac05a029),(913,0x33a06e03601ac0b605201d804000c004),(915,17181909145),(917,2883601),(919,0x8003e41ce0d5),(921,0xfe07801f8062029),(923,0xb604c02100ec05802200d804000c004),(925,0x9c04c01880b005201e00e004000c004),(927,3137857),(928,0x1e00e606a01fc0de054),(929,11073953900),(930,0xdd06d03501980bd),(931,3514448),(933,0x17003881b80a0029),(935,0x14003880f0052019),(937,2679109),(939,0x28007101f00f0070029),(943,2883793),(945,0x5982c8128033813809804201c00a403c01c009004000c004),(947,0x6f03601ae099),(949,0x2e007103601ac0ce029),(951,0x73019809c04c01700b003c01c),(953,0x3b01d60dc06d834019a0c4),(955,0xb201b004e023),(957,0xd405c029c146098),(959,17181909161),(961,0x5f02e01520a3),(963,0x6a82f0148099),(964,0xb003e0130078),(965,0x31a05b029808800c004),(966,0x3681980bb0518270136092),(968,11476992165),(970,0x1a903881b00a0029),(972,0x1cc0d405c02a0148098),(974,14429765785),(1030,0xea06d831417e09f),(1031,0x6c0354188099),(1032,0x6c035c18c099),(1033,0xb3031c0ce026),(1034,0x7902b8154070032),(1035,0x31004e0170078020006),(1036,0x4e02100b804401e009004000c004),(1037,3449173),(1038,0xff06e036c19e0ca),(1039,0xff07583701b60cf),(1040,15906726044),(1041,14765695129),(1042,3137657),(1043,0x75037c1960c5),(1044,0xb203e417806c),(1045,0x4c02100b004401c009004000c004),(1046,0x7803b41d409d),(1047,0x30a042011004800c004),(1048,0x16603881ac0ce026),(1049,14832853164),(1050,0x7382f8146096),(1051,0xd081540a4014),(1052,0xa000f8070011),(1053,66527701794872),(1054,0x1dc0de068033c194047),(1055,0xde06e036c176093),(1056,0xaa02540aa052),(1057,3481959),(1058,3088741),(1059,0x7f83c41dc0de),(1060,0x7f83c41bc0cf),(1061,17181548747),(1062,0x76832c15609c),(1063,0xd0815c0aa044),(1064,0x16a03881b80d602a),(1065,0xff077839c18e09e),(1066,0xf906f035c1aa096),(1067,0x610288136097),(1068,3383655),(1069,16711467158),(1070,0x27013005c02c010804000c004),(1071,0x6b835418c096),(1072,0xaa016c0aa005),(1073,0x156033815c0a404f),(1074,0x156033816c0ae04f),(1075,0x30a055029808800c004),(1076,3137879),(1077,0x73835c1aa096),(1078,0xff078839c18c0a6),(1079,0x79037019c070026),(1080,3088681),(1081,8120729636),(1082,66525017341988),(1083,8120631301),(1084,0xff06d835c18c096),(1085,0xf207103701b0070029),(1086,3088743),(1087,66527836299334),(1088,3383679),(1089,69827109462123),(1090,0x7c83a01b00a9),(1091,3416405),(1092,2924885),(1093,11342758038),(1094,69827109437496),(1095,0x7382f81700a9),(1096,0x10007f83c41ce0be),(1097,66526158405700),(1098,3481897),(1099,16711663766),(1100,0xaa015c0aa005),(1101,0x2000f1076037c19e0b0),(1102,12752216218),(1103,0x6702b814e09e),(1104,27717001278),(1105,0x5d02b81560a5),(1106,69827109044280),(1107,16711876777),(1108,0x7903880f8052019),(1109,3088705),(1110,3449209),(1111,0xa20150096045),(1112,0x2c00e806c0318110020),(1113,0x7c835c1aa0a9),(1114,3514649),(1115,0xda06a015c0a8053),(1116,16175177884),(1117,3416421),(1118,0x7902b814808c038),(1119,18858582072),(1120,0xbf01fc0a204f),(1121,17181909208),(1122,24093122670),(1123,2891897),(1124,17181909207),(1125,0xff077036c1ae0be),(1126,3137889),(1127,23690469486),(1128,15503532182),(1129,0x10007f839c1bc0cf),(1130,0x7f82f017609a),(1131,16712007833),(1132,0x16603f81c40ce026),(1133,0x16603f81c40ce046),(1134,12348350487),(1135,0x6702b811c05c02200f0048020004),(1136,0x7c836c1aa094),(1137,2916357),(1138,0x5c02a4146096),(1139,0xfe05f82e814e09e),(1140,0xfe06f82fc1740a7),(1141,69826572542020),(1142,0xbf01fc0ce04f),(1143,0xdb05f02ec154093),(1144,15705358483),(1145,16712007896),(1146,0x7902a8110070014),(1147,3440672),(1148,3088416),(1149,3383639),(1150,3449175),(1151,46734747369492),(1152,0xaa03580aa005),(1153,0xad016c0ae01a),(1154,0xbf815c0a4046),(1155,8523817022),(1156,0x8003ac17809c),(1157,2924665),(1158,0x73835c132096),(1159,0xdb05e02ec154093),(1160,0x4001e20e807383401600af),(1161,0xf90548280132096),(1162,0x26010805202500e0048020006),(1163,0x8003c41aa0bc),(1164,14228742341),(1165,0x15a035816c0a403b015804000c004),(1166,0xbc81540a4014),(1167,3137561),(1168,0xaa015c0aa044),(1169,0x1e20ec074034016006f),(1170,0x6602b0136095),(1171,2883609),(1172,0x30804c0160070020004),(1173,0x11801c006402c014),(1174,0xb303bc14e067),(1175,0xb201c40d6044),(1176,0x14001c00b404a020),(1177,0x3a81bc0db0670330176093),(1178,0x14001f00e005a025),(1179,8120508441),(1180,0x77833814e09e),(1181,11141300287),(1182,0x1d00d806a0318184088),(1183,12349374525),(1184,66524614721561),(1185,0xaa015c0aa014),(1186,0x17003881b00a0029),(1187,0x1e00ef075039819c0bf),(1188,0x8003fc1d60af),(1189,0x6140ae053011004800c004),(1190,12349374485),(1191,0xb201ac0aa04d),(1192,0x2300290100064028008),(1193,0x7c83c41ce0b8),(1194,0x8003e41d00a9),(1195,0x7f83c41d80bc),(1196,0x7f83c41d80dc),(1197,0x6e0354128045),(1198,0x14001f00f0070019),(1199,0x28007f01e00ec070019),(1200,0x10007f83ac1ae0cf),(1201,25636626491),(1202,0xb3029c0ce046),(1203,8120631328),(1204,0x5d0270136097),(1205,991257),(1206,0x1bc0db06502e813c092),(1207,0xbf01fc0e2067),(1208,0xe80680310110047),(1209,66527701696548),(1210,0xea06e83381960c2),(1211,0x17003881b80d8029),(1212,0xbf01fc0d6067),(1213,0x7f83e41dc0de),(1214,0xff075839c1bc0be),(1215,0x7902b8154070016),(1216,0xcc05f02ec15a094),(1217,0x7902b815408c016),(1218,81919455436822),(1219,2793497),(1220,50033617739798),(1221,0xb801c40dc04d),(1222,0x7f037014807c032),(1223,0x25007101c00a404c008),(1224,0x740340186088),(1225,17181909224),(1226,0xbe05e02ec14e0a3),(1227,27716632626),(1228,0x1b00d70548280132088),(1229,0x7902a8148070014),(1230,0x1700a9050026412c094),(1231,3449191),(1232,3137895),(1233,0xea06a01c40da054),(1234,0xab016c0ae046),(1235,0x38814405c02c010807000c004),(1237,0xed07502b81560a2),(1238,0x10007f83c41b60cf),(1239,0x7582f81760ad),(1240,8523817070),(1241,0x8003e41ae099),(1242,0x6e036c17e09f),(1243,0x6f035c1aa0cf),(1244,0x5d82e015a0a9),(1245,0x1fc0f206702d8154020006),(1246,0xff073837817c0af),(1247,0xfe07103701b0076029),(1248,3514721),(1249,69827109412967),(1250,3137568),(1251,0xbc01e407e021),(1252,0x3a81bc0db067033012e093),(1253,3088409),(1254,23622975513),(1255,8523817019),(1256,0xff06f835c15c0a7),(1257,0x6e033815c0a4046),(1258,0xd60618278130097),(1259,25703350304),(1260,3481969),(1261,0xab031c0ae052),(1262,0x6b82f814c093),(1263,0x7c839c170099),(1264,0x7f038819c0a4032),(1265,3023169),(1266,0x7f83c41ce0de),(1267,0x1fe0eb06d834019e0c6),(1268,17181794524),(1269,0xea05702ac1520a5),(1270,0x8003ac1ba0db),(1271,2883613),(1272,0xd2815c0aa032),(1273,0xab015c0aa016),(1274,0xbf05800fe04f),(1275,0x5500aa04e01700b003c01c00a004000c004),(1276,0xbf01fc0dc01f),(1277,0x12801c00a4048011),(1278,15503909017),(1279,0x17e075039817407f),(1280,0x312055029808800c004),(1281,0x29604e0170078020006),(1282,0x1e20ec06e03341940c4),(1283,0xfe06702b814809e046),(1284,0x7c83781ae099),(1285,0xab015c036013),(1286,0xce05702a013c028),(1287,0x5f02e015e0a3),(1288,0xce05f02e015c09e),(1289,0x15a02d814807601d),(1290,0xb801c40dc02d),(1291,2892123),(1292,0x10107683781b60ca),(1293,0xab015c0aa046),(1294,0xab015c08a043),(1295,0x75830813e092),(1296,0x17e03f81c40ce03b),(1297,0x6e035c1aa0cd),(1298,0x4e02100fc076022009004000c004),(1299,0x166037019c052023),(1300,14899929241),(1301,0x14001f00c0052019),(1302,0xab015c0a4007),(1303,0xb801c40dc011),(1304,22884794418),(1305,0xad016c0aa01a),(1306,0x3b81d80eb06502fc1740ac),(1307,0x1da0eb06702b814409e),(1308,0xff073835c19e0be),(1309,0x2600b00500250110070020004),(1310,16711663782),(1311,0x1fe0d605f826012e092),(1312,0x7f037019c07c026),(1313,0x7f82f01760aa),(1314,0x1f20d605d8298130095),(1315,3023205),(1316,0x1da0ea05e02ec14409a),(1317,0xe806c0310110047),(1318,0xd001b80ce026),(1319,0xe606b033818e0c5),(1320,0x7c82a014c093),(1321,0x6e82e8136097),(1322,0x3fc1bc0db06b832818c0ba),(1323,0xce057029011804c016),(1324,0x6a82f0170099),(1325,0x7c8354178099),(1326,14966595740),(1327,0x5d0278136095),(1328,0x5502280b004401c009004000c004),(1329,0x7c83601700a9),(1330,0x33a07f033815c08c02900c804000c004),(1331,0x2a814c058028012808800c004),(1332,0x6d8354188094),(1333,2883615),(1334,0x15402b815407a01d),(1335,0x14001f00e006001d),(1336,0x7f83bc1bc0db06b833c18c0ba),(1337,8120844338),(1338,0x29405a0270130096045),(1339,0x5f82b40bc05d81fc0b6052),(1340,0x6140fe06f0358078020006),(1341,0x7901f00f0070020),(1342,0xf007503980fe06f),(1343,0xff07582ec15e09a),(1344,0x1f20e706803181880a8),(1345,12550701204),(1346,0x14005e80f8070019),(1347,0x14001e00e005e027),(1348,0xe605f82a014e0a2),(1349,0x7f83b81bc0bb),(1350,0x7802fc1620ac),(1351,0x114010807002a012),(1352,0xff075836c19e0be),(1353,0x7f83c41bc0be),(1354,12348547095),(1355,0xe80630310110051),(1356,0x1e20ee07603a00a2031),(1357,0x17e03f81ac0ce03e),(1358,0x7682f015a094),(1359,0x7f835c14c09f),(1360,0x80033015a094),(1361,0xf905e02b0144094),(1362,0x7c8308144092),(1363,0xed0758308144092),(1364,0x1ba0da05e02ec154092),(1365,0x7c039c124078),(1366,0xbd05d0278136092),(1367,0x7802f41620ae),(1368,0x6e03601aa09d),(1369,23623245901),(1370,0xda06a8278136095),(1371,0x7903881ac088038),(1372,0x6b8354188099),(1373,0x8003c41b80bb),(1374,0xf107703ac1940aa),(1375,0x1dc0e8073833815c09e),(1377,3137883),(1378,16711622793),(1379,0x7683301700a4),(1380,0x6602ec1700a4),(1381,0xd40618270130095),(1382,0xe605c02a0144096),(1383,0x16a03881b80d604a),(1384,12752216234),(1385,0x73035819c0c7),(1386,0x6e03601aa099),(1387,0x1ac0b604e02580b805801e00e004000c004),(1388,0x36817e0bc05d82a8138092),(1389,16175177917),(1390,17181843676),(1391,0x5e02e01520a3),(1392,0x14003880f8052019),(1393,0xea06b01c40da056),(1394,8523333664),(1395,69826169856038),(1396,0x7f839c1bc0af),(1397,17181802709),(1398,0xeb06f036c1760ac),(1399,0xea04c01e40d4039),(1400,24025817095),(1401,0x7902d8154070014),(1402,0x7382e0152096),(1403,0x3b81d80eb06502e815c0ac),(1404,0xf106e02ec170099),(1405,0xff077839c1ae097),(1406,0x7f839c1700af),(1407,0x3501500a5051026012a092),(1408,15503384722),(1409,0x7102880f407602e016007800c004),(1410,15503704233),(1411,0xfe06702b813c07e),(1412,0x7f02600fc079),(1413,11342741652),(1414,15503909015),(1415,0x28e04c0160070020004),(1416,0x73835c17c0af),(1417,0x7f83381860bf),(1418,0x7f829813e093),(1419,0x7f83c417c0af),(1420,17114734805),(1421,0x1fe0e706d835c18c092),(1422,0x1d00d4068032c18c088),(1423,0x28007903880f8078029),(1424,0x5000e205101f00e006002e016007000c004),(1425,0xea06e036c18a09a),(1426,17181843629),(1427,0x166035819c05e026),(1428,0x166035819c05e029),(1429,0xd405e0290138092),(1430,0x2c80f007503580ac044),(1431,0x1f20d405e0290138092),(1432,0x1e00e605d01fc0de03a),(1433,0x1fc0f007503980e0026),(1434,0x17f03880f8052019),(1435,0x7c82f01520a4),(1436,0xbc03e01cc066),(1437,0x7f033c17e0ba),(1438,0xd606a02e80a603a),(1439,0xf006b03500e0053),(1441,0x5c02a014a094),(1442,0x7f833817e0a3),(1443,0x6e836c18a0c2),(1444,0x1b103880f8052019),(1445,0xea05d01fc0d403f),(1446,0x6702fc1760a3),(1447,0xff06702fc1760a3),(1448,0x2c80fe07803a80fc044),(1449,0x3c019c0c2057028813c070),(1450,0x5e02a4132094),(1451,0x3e01e00ea05d0110074038),(1452,16711483540),(1453,0x1b80db05d82b813c093),(1454,0x16703f81ac0ce03e),(1455,0x7382f815e096),(1456,0x1fc0f007783a81be0ae),(1457,0x7503981be0dc06d832817409c),(1458,0x6f82e8136095),(1459,0x1f20e605f02b81500a2),(1460,0x17e07502e80fe06a),(1461,0x6782e8136095),(1462,0xdc06d8328174095),(1463,0xeb06c035c18c0c2),(1464,0xeb06d830813e09b),(1465,14295802045),(1466,0x1d40dc06d8314174095),(1467,0x3e41a80cc05d8290138092),(1468,66526158405699),(1469,0x2280550298070030015),(1470,0xdb065830c15c09e),(1471,0x1fe0dc06d833c144092),(1472,0x1bc0dc06d830c1760ac),(1473,0xdb06a831015809d),(1474,0x2fc0f007503980fe03e),(1475,0xd40518270130095),(1476,0x610288132097),(1477,14295793817),(1478,0xce05702380b804401e00c805c020004),(1479,92369178271801),(1480,0x6b831c144097),(1481,0x19802a013008a042),(1482,0xeb06d833017c0bb),(1483,0x16603f819c05e029),(1484,0x184038014409c04c),(1485,0x8003c41b60d5),(1486,23622967367),(1487,0xbc05d82bc15609a)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready0 : fits4 (runProg 6 (evenMask 217) (yy_s2102980,get4 yy_s2102980 0) yy_prog0).1 yy_delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank0 : Store4 := carry4 6 yy_s2102980 yy_delta0
set_option maxRecDepth 65536 in
private def yy_prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11220f9c9b90891 0x65402e426384c6 0x13c64f689e88893 0x70422a84590d0d) (w 0x9422adc7670f3a 0x20cc00185c1832a 0x212c5b146758896 0x164c41682c50006)) (q (w 0x13c433a86ed0b1e 0x4b609685bd0972 0xc9608684d30649 0x2b3a269c5bd0b25) (w 0xb0c2c846ed8d76 0x7ac487475b8896 0x11342f885929353 0x195c54d49ed9042))) (q (q (w 0xdfc5b683f08caf 0x163c16280030712 0x152a560c4470b26 0x276428584910442) (w 0x32401a42219086 0x2d0602b8b828193 0xfc25b1c5210b59 0x11fc0374b8394be)) (q (w 0x2e8e4b587aa9743 0x16ba5d2c5b70259 0x2ea62978ba785ce 0x155a5d5cb251065) (w 0x2e945d5895915b6 0x94c3614557825a 0xb9c4d680e0974b 0x16dc5b14bab85d2)))) (q (q (q (w 0x2af421a81ce96c7 0xd7421d41cf846a 0x10d65c1843c846b 0x16ca5c1c1510b65) (w 0xdf421e4bad8a76 0x272604f89c90886 0x110a538c3ab14e1 0x1cc29d4b7196e2)) (q (w 0xa0406a4baf80ea 0x20043a587bc9763 0x20cc2c585c09767 0x2e9618a8ba4976b) (w 0xba434383791115 0x2ed42d9881f05ce 0x13c25dbc12d09e2 0x13340fb4bb9976a))) (q (q (w 0x2edc5dc843b06c2 0x2ede1b0843a899b 0x13362ab84cd0971 0x441b181170885) (w 0xba42d9436380ea 0x2eee17385b29773 0x45c5dec82d0b29 0x2efe5dc88f1155a)) (q (w 0x12e25e0c2cb0b81 0x1fa233ac5570cea 0x1eb25e1c7e509fe 0x2efc21e4bc59282) (w 0x155c266812d0cea 0x2f1e03487ce977f 0xe9c4a381350a75 0x2efc25c86750876))))) (q (q (q (q (w 0x10d2266c557099a 0x5943d54557888e 0x1f3c4bb87b28ceb 0x27c64f887ea977f) (w 0x1b3a315c62b0319 0x2f2e2a58bc98d72 0x1b9603386e50879 0x294e21d8a530885)) (q (w 0x16b42d88a71128d 0x1f6c28787e094e3 0x1fb428787e6979b 0x2f465048798979f) (w 0x2d64566847d0dc5 0x25325e9c28308fe 0x2f4c266494d830e 0x2f5e37186e097ab))) (q (q (w 0x20c25e8c28317a1 0x225c0cc82cf16ba 0x2c5a94b5d90b6 0x2c4c529889697b3) (w 0x20121b1c363061e 0x1e625edca7d09fe 0x164a5eec2830b7e 0x20cc56e4adb95b6)) (q (w 0x1fa25efc5bb164a 0x101a5f0c0bd13e6 0xc8c42d8be1082e 0x267c06d860d0332) (w 0x29f42cf870311fa 0x1f3c40487dd1002 0x36e2668bd517be 0x137c4bb8a470909)))) (q (q (q (w 0x137c13e460d900a 0x1f34125868284fb 0x1f9a341c7d30f66 0x25da523c7db13e6) (w 0x27cc3db4be189be 0x2f45238be10f6a 0x2764248819910b6 0x1c0c38288fd133e)) (q (w 0x206c4a14be38b3e 0x2f7436980a317cb 0x183426f818712ee 0x1fb43e187e1100a) (w 0x2f7c5ed868317c6 0x5fc1878bd68c1b 0xa0c5e8833f14a6 0x183406d433f899a))) (q (q (w 0x36e5ea84cd067e 0x7da19fc21704b5 0x12dc06d460d8ee6 0x137c4df40db899a) (w 0x1eec5e987f914fa 0x13345ef87fb0f96 0x133425b80db0ffe 0x1a0e0688acc81b7)) (q (w 0x20cc00182170b21 0xa0c3cc47738896 0xe9c21d87730e4e 0x13c44bd85b1128e) (w 0x133406d85b517be 0x112c3b9800304a2 0x13c44a383a70876 0x16d42d8897b17be)))))) (q (q (q (q (q (w 0x2dd206dc0db099a 0xfac09780231042 0x111c2bb83ed087a 0x23e26680db011e) (w 0x210412e44cd9326 0x2ea4a3c5671083 0x1a825e8c09d025e 0x1cfc2ce4bd585d2)) (q (w 0xf3e1e7894a97bb 0x264a084c6150211 0x2e4420346158b6a 0x2ea4a5c4170812) (w 0x1134141825d11e2 0x23c46b84cd0b16 0x2e461bf84fa899b 0xc3c240817f04bd))) (q (q (w 0xa0c21e843b17a2 0xc8c54b44cd899a 0x23c46b84cc952f 0x2464267860c899b) (w 0x2f4c5da843b02ce 0x133626684f117be 0x18362db8bab1525 0x124246bc509102d)) (q (w 0x7420cfc50b033e 0x1e0e3c181a505ce 0x2eae03f808105f9 0x29ee169815f14f5) (w 0x24a440b819f105d 0x8640284be38b8a 0x8661b88a7480a3 0x19a1b8c44707d5)))) (q (q (q (w 0x12345ed42c98592 0x156e140855a94eb 0x28da52ac45714a9 0xfa45ba4a378016) (w 0x260602d898096eb 0x82a550c05b1541 0x74533420b80e6 0x281e1948a06803b)) (q (w 0x17208ec78d0239 0x122c3234325864a 0x576395815c8c8f 0x1ab23c6c54314e9) (w 0x56410546ad88fa 0x299e1738b108417 0x21ea341c00f0d05 0x3c08e487b84f2))) (q (q (w 0x93e069824e823b 0x1a7a53ac3850781 0x534489469f8016 0x12dc388846b02ae) (w 0x1a7a489c423007a 0x2ab234fc009001a 0x42c09e4bdb91e2 0x73e0e78b1697cf)) (q (w 0x2c5e567894f06b1 0x216a5f4c423114d 0x2aa5f5c379113e 0x27bc48a4bed8bf6) (w 0x27044a7848504aa 0x1b4c36c860f0c3e 0xf0c4e98977064e 0x1dfa5f7c4df09fe))))) (q (q (q (q (w 0x4dc05d4bf18b6a 0x1dcc5ac859311e2 0x13c414187270f32 0xbca5f9c5b517e2) (w 0x1c2204bf5817a 0xe943bf8913176a 0x225c0ab802506f2 0x2fcc26680250d52)) (q (w 0x28f40c181b297ef 0x2fcc01286a917ee 0x16d42d744cd899a 0x25625fbc23b17e7) (w 0x16dc592883315b6 0x27cc46e883092b3 0x15a430e86211086 0x2a3c237461d8786))) (q (q (w 0x27044a188dd93de 0x2b3c35e86c11036 0x17ec33680850432 0x954129882f0b8e) (w 0xca4193827f0c3a 0x13fc5f789d30f82 0x1db440383c31006 0x1f7c3f587390f2e)) (q (w 0x227c3af89e68c3b 0x9bc136823905d2 0x270419189f3017a 0xf0c2b485790c42) (w 0xc9c0b286048c43 0x27cc1fb8a6b08de 0x19e444388fb0d32 0x162c5db46058786)))) (q (q (q (w 0x1f7c30289470006 0x954278876d0e72 0x65a35ec7d104a6 0x1af431046c188fe) (w 0xc8c45846218fbe 0x15e62b485791382 0xc4447e89db0695 0x181423789210d36)) (q (w 0x15e412a82530786 0x1ebc212803f02ca 0x36c310828104fe 0x1ce43b6861d0786) (w 0x1f443ef89590fd6 0x36e21384cd0ffa 0x9b4507847d17ad 0x2b4c49e4579826a))) (q (q (w 0xa04212803f08fa 0x15e609a84b90af2 0x36c2d4845b0c62 0x1ff4213861d09e2) (w 0x36e26687d112b2 0x76417c815f11bd 0xaec04a82a503f6 0x20bc2e389290c32)) (q (w 0x1c5c320825504a6 0xf0c3b687970e72 0x109c193863d0fbe 0x27bc38485d91036) (w 0xfdc4f987071382 0x258c380870311fa 0x1ff43ef83c305aa 0x1f4406d87eb1016))))))) (q (q (q (q (q (q (w 0x12c42c24095899a 0x22e42c840db8846 0x2aec225844d0586 0x285449441d98b76) (w 0x2acc03589f90bde 0xca434d86d30e06 0xc620fdc3c313a6 0xa96247898b064e)) (q (w 0x29fa266c47d1741 0x163a266c4cd022a 0xbc52b46058eb6 0x152a30ec031005a) (w 0x1cac0fd4621848a 0x13a438641fb8d36 0x152c4f182fc8d7b 0x117417285b08eb7))) (q (q (w 0x22c6193848e8ebf 0x17424edc22503e9 0xd222e8c89f06f2 0x13cc19249e7877e) (w 0x2a92192c8330c8a 0xc9616283251352 0x1e440cb8215121d 0x11f423f83249353)) (q (w 0x13c24fcc56b012a 0x5943d84a0f8b6a 0xb7c0678896942b 0x15c3c88b76819f) (w 0x295e34082b500b6 0x1a045c0891317a1 0x2cdc12e81951066 0x15ac04a82c5051a)))) (q (q (q (w 0x2e12489c9f90902 0x9f43da4a7f9102 0x2a3e3ee87e10fb6 0x2b345ac80bd1309) (w 0x2b441678a8f0506 0x295c0868b2f0f22 0x15ac04a88f1058a 0x1bba489c9f91226)) (q (w 0x15ac04a82c50506 0x243c59749139226 0x20b44198773041a 0xb142da85910b26) (w 0x295e33a8054930b 0x244a547c9c114d5 0x27e42b58095130a 0x75c568491397be))) (q (q (w 0x1ae453f8851059e 0x96c0c384850d4a 0x1fa426f82c50506 0x1fb42b5809517be) (w 0x1f944fc87e7179e 0x1d7c35046a59226 0x1d7e26c85b9135a 0x1a943af8a0f1309)) (q (w 0x1a962b580951226 0x29023afc2f312f1 0x27ac3c84913859e 0xd401b826e930b) (w 0x18164f6860493d7 0x27b623988cd12f1 0x27e63fd8be10f75 0x24f61a583091279))))) (q (q (q (q (w 0x10f2520c9f90ff1 0x225a4bac44312ea 0x3d43524a7f8d0e 0x29fe53f885a81eb) (w 0x2bfa2adc4170ab5 0x1e643418b5902fe 0x1a9407a855b0506 0x156e4e2896281eb)) (q (w 0xf02341c91f12c5 0xe061a6834b0702 0x15942ae82310499 0x15965cf82b48463) (w 0x103a352c41714c5 0x179201ac039006a 0x179639887650f1e 0xad2531cbcd0fb1))) (q (q (w 0xa1c4474aa597a2 0x16141a081d2850f 0x840b3834883a7 0x20fc21d83070072) (w 0xe401083488683 0x112c5a383c11266 0x11e423d84770682 0x2a02447c0f5095a)) (q (w 0x10ec183803902ce 0x11dc23d8479107e 0xe4540430781ea 0x112c5a383c11266) (w 0x11e423d8477060e 0x10ea183c0f5111e 0x223e03b807516fa 0x45441f82251065)))) (q (q (q (w 0xc1c23c847b00e2 0x2c01a422581ea 0x7641124933801a 0x14f611e853c844b) (w 0xad23abc7570f85 0x99412d41e983d2 0x126c5284ab38946 0x82455984ad0937)) (q (w 0x89441982c3121e 0xe8c1d3883f06fa 0x11e403881150886 0x76418380f508f6) (w 0x20244bb87c2844b 0xade4ed82b6860f 0x23bc03749db80e6 0x23ba56dcb61046e))) (q (q (w 0x2afc251806f0466 0x14f425148ef95b6 0x2aca29ec8ef0d0e 0x9944d485810b16) (w 0x4545ad82b70356 0x1dc1d680710946 0x11ec23c82250a7a 0x161229ec0f508ee)) (q (w 0xffc2b280a104b2 0x2afc2358115080a 0x14f424e83a90072 0x3d423d8479044a) (w 0x3d21ffc0f50956 0x3b401f44058956 0x105c49e840b0b0a 0x7641ff40ed866a)))))) (q (q (q (q (q (w 0x44c0ac89da83b3 0x89423d847703b2 0xe0c1e041d981ea 0xd040138349044b) (w 0x11dc01c802100e2 0x3d2013c0f508f2 0x9e013834188f6 0x25ea1ffc2e31379)) (q (w 0x7641ff80090a6e 0x1014013449d81ea 0x11e40374027893a 0x9c22d80f50ba2) (w 0xa340e9402783b2 0x101614789de83a7 0x174429ec28315f9 0x11ec013849d08b6))) (q (q (w 0x2afa013c1d901ea 0x16e426c89ad0a4e 0x76407a8027094a 0x44c17289da804f) (w 0x1174172897d08f6 0x9e07a81d9004e 0x234a24ec6a70dc1 0x8c2c244a588b6)) (q (w 0x98c210828f101e 0x108456a80b7051e 0x2400680208047 0x216c51f826a8043) (w 0x1bdc2d942638506 0x6cc11d8a89159a 0x116c22e800c8477 0xd8c0f9843a89b3)))) (q (q (q (w 0x69c1848b4109b2 0x60c01b830f0476 0x8c14188f104c6 0x7ce00382728047) (w 0x8a11dca4f0701 0x28f2011c0c517a6 0x26dc4a58b45049e 0x8e011845710aa)) (q (w 0xad2127c2e716bd 0x98e15582c10412 0xdac4ba805912d1 0x12ac479436394a6) (w 0x11ec037436b883a 0x8e1b580228d4f 0x152626f85490ad9 0x1b2407c5b71735))) (q (q (w 0x14fa42ac47908f6 0x14fe4788aad177a 0x2c0f68b4f055d 0xab4426859483db) (w 0x23be08985d0909b 0x2b42491c3b11245 0x10f4086884d05c2 0x2e0a426c4470876)) (q (w 0xab42ca494b975e 0x10e427984db0882 0x16942d48447172a 0x4460888442855b) (w 0x1c21cc23304e5 0x115c4118ad1113a 0x11e435349a985c6 0x116c4d485d08d4f))))) (q (q (q (q (w 0xfc1a449a988ba 0xdd423649ad8972 0x1bfe18586fe86eb 0x9cc0d6830f006d) (w 0x115c37b83f116da 0x2b042d488231352 0x1bc23d853e806f 0x117401b831b1646)) (q (w 0xc54e40379352 0x42c02e853f83ee 0x132c059831f1646 0xcb41fb4037806e) (w 0x1be40f08503079e 0x2db41a884c70982 0xc6432d866107e2 0x120c1888a1d06ea))) (q (q (w 0x22ec35d88fb1382 0x15b437586e90de6 0x1a3c00b802909be 0x2c350866b002a) (w 0x26a401b84d90012 0x117422d845707aa 0xb0c0f64037888e 0x117422d850d0d2a)) (q (w 0xb8c21c8ad08217 0x132c37b80230c62 0x4d221cc4571716 0x8c3188ac10b52) (w 0x2db40b386ff135a 0x132c1f88aab0872 0x2e2c01b802308ae 0x14fc27d4439888e)))) (q (q (q (w 0x42c5ba869583ee 0xc7c18d8023006e 0x8e2238439104e 0xc2c4ba4037909a) (w 0x21542ab410b8746 0x155c4a584470996 0xdc0118447087a 0x2dd422386948047)) (q (w 0x8e0118037063e 0x7da01bc2ad0c09 0x2db41b08b411042 0x8c2238a69006e) (w 0x1cc2668116806f 0x23bc50f8434822f 0x10f45a084cb022e 0xdc011881f00ce))) (q (q (w 0x19e0288a9c806f 0x2a9a01bc447006d 0x8c22381f708fe 0x45e01b831f0636) (w 0x2bc0b48be71041 0x2cc22381f70006 0x8c22e8117015f 0x2ba156c037063e)) (q (w 0x45c00784470dca 0x8c01b831f055a 0xb9c0d682728047 0x8e4078022806f) (w 0xcca057c10b0885 0x10dc159410b8356 0xc5448a41179066 0x6a625781a8835b)))))))) (q (q (q (q (q (q (q (w 0x20c405e819904e5 0xab634286b313e6 0xb8c44e81150d4d 0xcce05e8b5e8567) (w 0x78428183970989 0xfe41fe83cf065a 0x1ba447d86eb0d76 0xb9c19943cf8cc2)) (q (w 0xc6432d83cf0667 0x137c4978375143a 0x23ec37588bb091a 0x15b437989c10dd2) (w 0x1f543e287550e42 0x27ca1e7c02308ae 0x1ba447d83338666 0x10d615983cf0ada))) (q (q (w 0x1edc353808d1229 0x253c18a82e7160a 0x1bac45d8b2d00d2 0x10d44f787590ada) (w 0x1bcc4e0872b079e 0xace15984570ada 0xacc3ee83330fd1 0x115c2b686e911f6)) (q (w 0xccc3f342b38046 0x1ba447d82b30fb6 0xace01184570ada 0x121424189ef0359) (w 0x23f445d869b129e 0x1f0404683f90d0a 0x93c09a86a7017a 0xf0c3cb876d05ce)))) (q (q (q (w 0x201c26f87df0fd6 0x8c15984571006 0x197c124862a835b 0xa944bb854b0eee) (w 0x1a449784ff1062 0x1f6c3ee87d909be 0x210c4ec86eb1176 0xd1a127c56d0de2)) (q (w 0x2ec07880ef14ea 0x23c412d8595021a 0xb1444e81171506 0x61c171845b0046) (w 0x109401f838081e3 0x9b409a82810972 0x27cc19180bd05ce 0x23ec22d824f1436))) (q (q (w 0x6b422b856d0dd2 0x92458741178046 0xc541da854b0656 0x176c2a4898b09be) (w 0x1fa45e18b2d13de 0x1f9439287d50fce 0x210c4e0872b022e 0x1bc437988bb13b2)) (q (w 0x6b4011856d0dd6 0xc44078411788ae 0x22ec26f8483090a 0xc8c04a82e3055a) (w 0x201c40184ff13a6 0x115c3f587df0786 0x6b408b87fd0046 0x45e29e80f481e3))))) (q (q (q (q (w 0x3c64ac802301e2 0x16dc0e741ad88ee 0xb9c2bc41cf8a6a 0x115c01181ad08b6) (w 0xfc49e41ad81e2 0x3c40e781ac854b 0x17d2078c0f1141e 0x24d441541ad805a)) (q (w 0x176412a825313de 0x205418b83151382 0x1a455b86f30dea 0x9bc2b682cf04ea) (w 0x5c014837904e6 0x1a7c22b86a10066 0x1a3c2e8866b0046 0x24005889f08ee))) (q (q (w 0x73e26c845d08b6 0x73c156c9590029 0x117422d80090016 0x73e078863109b2) (w 0x2fbc159c88b1419 0x9ca199c379113e 0xccc34784f10b52 0xde444f84570d42)) (q (w 0x136400480330052 0x1a7c2e8866b0016 0x1a2c011845b08ba 0x3c40e7845b08ba) (w 0x2c26c8009055a 0x73e078845b08ba 0x116c22e80f117d5 0x73e57480f1839e)))) (q (q (q (w 0xbd2156c2bb0b89 0x20e404385c50576 0x70a1a3c1270667 0x59c58e41c3830e) (w 0x10d629a8bba879f 0x16ca21cc52f108d 0x2b4222bc2e301e2 0x8de1718457046e)) (q (w 0x115e1358bb104e5 0x2eec478893905ce 0xfd4039807701e2 0xd1c40b41cf839e) (w 0x10d40e743479132 0x272413941cf81e2 0x20c40cc82e708ae 0x1f942b686f11086))) (q (q (w 0x3c43f387e915d2 0x116e0e7807300ee 0x11e41b1833510f1 0x116c11b807701e2) (w 0x13f437686ea88bb 0x24e44ee896d06a2 0x8dc22d82e71776 0x131603b807301e2)) (q (w 0x21e406681351359 0x13f4173848f0646 0x210c3fc84cd9776 0x11742b686f1098a) (w 0x27744b685fd02ce 0x116c1738bbb1272 0x1dc03980f1046e 0x210c26687fa898b)))))) (q (q (q (q (q (w 0x17f4262856d0de2 0x24e44ee896d02ce 0x116c22e8bbb05ce 0x8dc039807701e2) (w 0x11762678a1888b7 0x1dc1b1803700dd 0x3c421c845a806f 0xfa1b1c0f1086a)) (q (w 0x21e40668349026a 0xdc0b385fd0616 0x24e404789dd12da 0x2eec17385350a72) (w 0x73c3f5807300ee 0xd8c11b80f10872 0x227201bc023022e 0x14dc2e841178226))) (q (q (w 0x24d43094117822e 0x2a2c1708116839f 0x152208bc0f1006e 0x260c3ac42378a06) (w 0x1b0a185c031005a 0xc54167836394de 0x1c5c12582070312 0x19bc0348ab708ae)) (q (w 0x28b444580330d1e 0x2c33583c31132 0x227c0048379001a 0x221c378869f0d42) (w 0x176437488fb0dd6 0x286a019c5710dea 0x13c3338439865a 0x1c5c0938315126a)))) (q (q (q (w 0x1f1c3e68b57178e 0x221c3e28b3d0e3a 0x20e437488fb0dd6 0x116e2b886f50bb2) (w 0x14c0738aaf0395 0x6ac585825104fe 0x14144d340e791a2 0x21ec4a282fb14de)) (q (w 0x24d407387b50496 0x1f6c26f8069030e 0x1bc44ec87210eaa 0x72e2b886f50bb2) (w 0x223c0c8808900e1 0x8c4688bb501ce 0x2e92044c4a513ca 0x2adc4a78815126a))) (q (q (w 0x20e445d86e900d2 0x1bd42ec81271132 0x39e2b886eb110e 0x92c103818906c5) (w 0x1edc034894f062a 0x1bc40738725165a 0x20e437588bb0dd2 0xc2c2b886f50bb2)) (q (w 0x17840e1825a81cf 0xaec3d585e70502 0xf0c09387170572 0x1f9c1258b1f1152) (w 0x22407387bd0e62 0xb3c41c845b0396 0xdc1c785370b66 0x45c07889e5091a))))) (q (q (q (q (w 0x1bc444a86eb110e 0x8c2b886f50bb2 0x137c5828bbe81cf 0xed427541c38f9a) (w 0x2b3c2a4898b0602 0x1f6c0e58ab705a2 0x1bac35d87810eaa 0x72e2b886f113b2)) (q (w 0x1aec428829d1029 0x1d621b1c5710dd6 0xfee018802d07f6 0x2c141b18be10f6d) (w 0x16cc27e86f113b2 0x29b402a43638ae2 0x21ec274870d02c6 0x1f9c58287bd1766))) (q (q (w 0x221c16883630e62 0x176437889d90dd6 0x16cc27e813f0dea 0x1ba447d83fb05d2) (w 0x77c50140558ae2 0x2b3c42883b50432 0x1bac35d8ab70a92 0x1ba447d83fb027e)) (q (w 0x15c437a85d91072 0x116e065860286c7 0x2c143de88a90f56 0x70c0e5805506c6) (w 0x4fc17485b309fa 0x1bc44ec80e70066 0x279401b84270ae2 0xce011811701e2)))) (q (q (q (w 0x2c1413680cb0f3d 0x9d42d985371422 0x2344044837880ab 0xd741dd838c8113) (w 0xc2c585890622 0x61c45d825b125e 0x15b425280690dd6 0x32e13a8089141a)) (q (w 0xba406580890f79 0xcc13d827900aa 0x11ca019c03701e2 0x1ba447d89f30282) (w 0x22202ac6f31382 0x1952044cb0505d2 0x32e0af82fb151e 0x39e38b8889129d))) (q (q (w 0x1ebc57082950dad 0x1aec2ec885108b6 0x13f44bb86d10db6 0x92c26f82e90b66) (w 0x70e53783328283 0x171401d80a91285 0x206c31982070346 0x18bc0e186510ca6)) (q (w 0x39c40b85f30bc2 0x32e12580cb0786 0x77c4bb8bc910a1 0x2aaa0d1c4df0a0a) (w 0x8d20e1c25d015a 0x1ebc0e180030b16 0x68c065827504ee 0xe3c29b84a50c9e))))))) (q (q (q (q (q (q (w 0x2243e0814101c2 0x1ce4078848d006e 0x1f7c3e887970eda 0xcc3f588030046) (w 0x2c4c5a94033822e 0x115a065c2e9168a 0x224a0a0c009113e 0x205c26486430432)) (q (w 0x28aa0e1c2d1053a 0x1aac0e181270e76 0x4fc22d87ad02ca 0x32c2d984fd0282) (w 0x205439a87690f26 0x221c07387e904f2 0x1bc410386eb0d76 0x1bcc4e086e911f6))) (q (q (w 0x4fe20d86f50bb2 0x20ba0a0c2b91281 0xb3c093892916f2 0x176409f85370b66) (w 0x9541298887040e 0x1bac37886f501ce 0x1efc13c841b102a 0x1f3c4008b3f0112)) (q (w 0x1da439a87e9100e 0x45c01987dd0f26 0x27940118037084e 0x13842a5403381e2) (w 0xca450d40898492 0x4fe4ac87fa822f 0x2cac0c0820903e9 0x2274086811508ae)))) (q (q (q (w 0x2ebc0c0c2c515a2 0x8c54581c385c2 0x150c019803701e2 0x14ec5dc868a8397) (w 0x170c331843883eb 0x24bc12a8253062a 0xf0c3b0872d0c82 0x15211ac8bb0ff2)) (q (w 0x1bd42ec815f0a8e 0x17643758887068e 0x23ec11a429d8dea 0x1f2c2b686eb0dd2) (w 0x7d41c780230fb2 0x7d60788543006e 0xe044f582810849 0x2c4c00480210072))) (q (q (w 0x14ec2d982e9168a 0x2c7c0d042358a86 0x19c41b981df0532 0x94c2e180010c5a) (w 0x150c127433384aa 0xcca127c0230066 0x265c12a8253144a 0xb3407580ba8667)) (q (w 0x944585888b068a 0x61c5df83110762 0x23c426f892f0a92 0xccc2a18023178e) (w 0x28bc45883230332 0x23c27f85db1062 0x1ba418583c301e2 0x210c4ec86bb1176))))) (q (q (q (q (w 0x226437a85d90de2 0xe3c2b686eb110e 0x24b422b40eb884e 0x1e0c5bf43458b66) (w 0x2bbc3de803d176a 0x16b414e827504f2 0xe3c2a184fd0a16 0x1bca14ec78f0ada)) (q (w 0x28c5aa4363951e 0x19d44a182b90f7a 0xd1c17d82f5033a 0x17640938363010e) (w 0x1c5c3c788990dea 0x15b41e186eb110e 0x1ef401e81d0868f 0xd1c13a827915de))) (q (q (w 0xb3c14e84910332 0x150c4788717068a 0x221c18583c300ea 0x15b437888430dd6) (w 0xe3c12780eb0f9a 0x23c0fa8037046a 0x8c07880330396 0x14ec5dc86a081d7)) (q (w 0x1ddc00e833283eb 0x137c034831512ee 0x1e143928543165a 0x763f380890eb2) (w 0x7211aca6f1641 0x176441881f5071e 0x22ec35d89d91086 0x1bac37886e90dea)))) (q (q (q (w 0x2f0c3f287c70ada 0x72c07587d50fce 0xdc07884270a86 0x1a7a00ec0330046) (w 0x1f74549884905d2 0x25640658bac81d7 0x602065c0f1006e 0x1d4011803705c2)) (q (w 0x60600e80330196 0x1bc442188f10689 0x3c403a80330ada 0x94455781cc8397) (w 0x2ed45bf8191034a 0xee402a41cd84fe 0x154594831280ab 0x81c093804f0cee))) (q (q (w 0x1bc4421888704f2 0x94c12a86f50bb2 0x22ec4a783c30c82 0x25b202ac56d0dd6) (w 0x1efc0e685ad074e 0xe3c03a88f100aa 0x23c39a87690f26 0x8c07588490f9e)) (q (w 0x32c0c081cb059e 0x7409f80f1006e 0x2434740558066 0x21241748b451626) (w 0x2f52065c8011526 0x1543f48a931092 0xdc078801d0196 0x2a2c30681c2803b)))))) (q (q (q (q (q (w 0xdc019809501e2 0x2e2200ec01d0046 0x11ec370403388f6 0x161c0f584da80ab) (w 0x32e1b2881d15da 0x20cc1b08113087d 0x2a444d78b950ba2 0x32c2d640eb85c2)) (q (w 0x3c407540cb8a66 0xf3a075c01d006e 0x24089c96d0042 0xb245a282e90676) (w 0x23c5b180230b66 0x4fe078803708ee 0x1a2c23e84d516e1 0x606078803708ee))) (q (q (w 0x44a0e1c3cf12d9 0x3c401180090016 0x2c5450f4113806e 0x44c27e84910332) (w 0x23c0c0847d0676 0x1bc442180eb027e 0x3c45b184770ada 0x228c1304113803a)) (q (w 0x110c26d858b14be 0x16b403a845d103e 0x44c09fc53306ca 0x3c401b801d01d6) (w 0x606051899c8227 0x3ac08984770129 0xd200ec023003a 0x2561728b4f001a)))) (q (q (q (w 0x11f404a81f10069 0x2bb40f582c7121e 0x3ae0048932812b 0x21e441a89dd066d) (w 0x2a4c29d8afb0942 0xdc00e80eb1196 0x2bc43c411381e2 0x3ac089815502a2)) (q (w 0x44e078801d006e 0x11fc26a81110069 0xdc075832f006b 0x44c078801d1196) (w 0x29541b380348223 0xdc04a80eb0222 0x44c078801d1196 0x3c401b80eb05d2))) (q (q (w 0x71c58d4035803a 0xd400e80370672 0x33405d8980812b 0x21e40e38833089a) (w 0x2a2c1d383ab0876 0x74011803705c2 0x25b2075c0f1006a 0x7344d6411191e2)) (q (w 0x246443c81c7019a 0x29c408883a3073a 0xdc04a80eb011e 0x74078884900ea) (w 0x4fa00ec023006a 0x3c401b801d0196 0x128454f401d806a 0x214c0a880ae806b))))) (q (q (q (q (w 0x16c407a897b0a62 0x8c00e80f10b6a 0x8425581c2811f 0x9c01b80090016) (w 0x3c42da88d313ca 0x23c011801d01ea 0x59c3bf8a808043 0x14c44f2880d0886)) (q (w 0x23c01180f512f6 0x16d42d8802102a2 0x2a8a00ec0f1003a 0x4ec59740218272) (w 0xde25689548047 0x34004800b0d1d 0xde444f82b2811f 0x2be0068bd8812b))) (q (q (w 0x32e48b85530b29 0x2b2405c821700b9 0xf143fb40eb84ba 0x11b41888a9681e3) (w 0x23ec4e08921134a 0x1bac37486f3110e 0x90c1688a2a8223 0xf141e187e28227)) (q (w 0x4b600e812c827f 0x201c3fe88311005 0x71e1c584528387 0x72e232801d08d5) (w 0x7362b6887d0929 0xf720fac1570395 0x4040a5424f929a 0x2f42f785c702be)))) (q (q (q (w 0x9bc28c88b1059e 0x66c0ce899f04d6 0x1fec38187090332 0x1e4c1908a7d1666) (w 0x101440487350ed2 0x1e4c25d89290bce 0x96a080c2830e6a 0xb142b282b5130a)) (q (w 0x284c21687cf01fa 0x1c642da81010297 0x13941e5863f0846 0xa7614184bb09c6) (w 0x225a0a5c3cb0295 0xf2c2ce82cf0bae 0x1c9a159c7010d0a 0xace15988090b6a))) (q (q (w 0x96c080836f0005 0x12ec0a581870316 0x1c6414485b50c7e 0xa7424282b30846) (w 0x1efa080c2b31176 0xfca080c10117d2 0x162c001814b863e 0x2f4a14eca5b016e)) (q (w 0x2004159cbe9080a 0x14457541018202 0x7f40db8a3a8593 0x6de242854b0eee) (w 0xc120fec2ff0655 0x155402e42ff89ce 0x1f3c46d87ca860b 0xc4e49387a48617))))))))) (q (q (q (q (q (q (q (q (w 0x1f52199c13f116d 0x7409fc333027e 0x21a450d433388ce 0xe940fa43378b3a) (w 0x2bd421e84410802 0x2f5c00886f68677 0x1aa451e8897035e 0x1272012c283004a)) (q (w 0x1a121a2c6e10136 0xaf41564347909e 0xd8e33a846e855b 0x1c1a1b3c28312a5) (w 0x49417e439d8e8e 0x1444260412582c6 0x13440c243a786aa 0xaac49282b50aca))) (q (q (w 0x2a41ed41858586 0xf7620187128557 0x100e5f5856d01c1 0x167221cc8210b29) (w 0x22041bc889f1276 0xd6a201c4030dd2 0xf2c21583f70606 0x2560da8094887f)) (q (w 0xb3c14088a90d19 0x2c44f8273159a 0x28345f580e106f2 0x2a144ab4457812a) (w 0x283413c8457015e 0x9cc1678beb01c2 0x2b34140868d113e 0x1234005809506f2)))) (q (q (q (w 0x38420d86f50bb2 0x115e04a8a0d17d6 0x16dc56e813b1171 0x23c0c3876b015e) (w 0x115c26e8a37090a 0x283420d86f113b2 0x22ec5f580e1012a 0x2fac13c80e0815f)) (q (w 0x1baa22bc095141a 0x38422b8573015e 0x229458340af97d6 0x2545068279015e) (w 0xf62057cbeb01c2 0x24ec057445d86ea 0x21b2057c379113e 0xe4057868b113e))) (q (q (w 0x2c1c005800d0012 0xde449d40398806 0x25142828235113e 0x5c014824b12ee) (w 0x1bd42ec86f113b2 0x1bac45d84850316 0x2fac07084570ae6 0x23c01c801509be)) (q (w 0x24057868b08ee 0x254506800b001a 0x2e16585908013 0x36440863b14ed) (w 0x2b4200ac7110701 0x250c3f1401795b2 0xb1400b40298fae 0x5c5f48790802f))))) (q (q (q (q (w 0x2d452c802704b6 0xb14147825d015a 0x4e40be8aa2804f 0x834358805d0046) (w 0x16442c9838b1552 0x15c0104039858a 0x292404e8aa08043 0x3c010890900ba)) (q (w 0xb142c885930716 0x25622381d8811f 0x164c0478039003a 0x2ec5514039858a) (w 0x8c0be82090042 0x1ac410485e28047 0xb1404a8aa90046 0x8e01c85b5004e))) (q (q (w 0xb1402d828301d5 0xdc2047c0230c8a 0x2ac441040af883a 0x13ec1c483ea81c3) (w 0xe432285bb01c2 0x23e0478023083a 0x612070c2170bd5 0x384597805900ae)) (q (w 0x8c32282c5051a 0x134415a4185811e 0x97405d8bd1105a 0x8c322808f030a) (w 0xe42dd8027058a 0x1864332832c8047 0x10ac1c981070606 0x27bc2368a6b085a)))) (q (q (q (w 0x23f431f89c107ee 0x167438187010e0e 0x9743c88aa4811f 0xa0c13488d104b6) (w 0x4fc149808f0fde 0x92c13b81ba811f 0x2cc141825c8177 0x9740478a44830b)) (q (w 0x23e04681850506 0x227404e89811545 0xdc6011800f058a 0x14342658325104d) (w 0x16d40ec8095107e 0x8c008800f0072 0xa0c40d8840812b 0x6143f0846f0d36))) (q (q (w 0x1fdc3d883cb02ca 0xb141b882cf011e 0x16d404a8023004e 0x228434b408f8072) (w 0x1eda192c7ed0626 0xc9213ec7e704fa 0x9c0478371059e 0x2d62047c0390b6a)) (q (w 0xde601180b31166 0x16c02b84530a7d 0x8c00782c51546 0x114c3224381812a) (w 0x23fa1c4c05b041a 0x1fbc201c165078a 0x1a0423b87a90fb2 0x2f4405882b50712)))))) (q (q (q (q (q (w 0xb141bc83810146 0x8c04a800f004e 0x15c1c4408f811e 0xde616282b50d02) (w 0xebc191868907ed 0x33c42d8a7f0332 0x33e231813f064a 0xc9614186a517a5)) (q (w 0xe0c24684d7019e 0xad41c4805d06fa 0xde405888210c8a 0xe0404d800f17a2) (w 0x2540478371059e 0x9c01c85b50046 0xb140118185058a 0xe60b4813c8047))) (q (q (w 0x1672047c2e90011 0x3da058c5990456 0x1d9c0668999029a 0x42c00440cf807a) (w 0x191207bc2e705d2 0x42e13f89b90d62 0x1c4a09ec9050b39 0x10aa0a6c59d10d2)) (q (w 0xa040e0416986ae 0x12e4112834e830b 0x14ac2948008844b 0x1c4037800886e3) (w 0x1a43f9406d80da 0xf2c09e40698fe2 0x1c6280880680df 0x65a09ec335081d)))) (q (q (q (w 0x5545b34379842e 0xe061418acd00e6 0x16421c4c4610011 0xe4432c43f7905a) (w 0x118646681d488af 0x6da19fc33f0015 0x246c10f41b789d2 0xd6c26f821b10a2)) (q (w 0xe5c2e386390cda 0x28cc2158a2f0132 0x1c1431f86bb13b2 0x2bc42cc81770e02) (w 0x236428388db0c3e 0xc5c00f899f078a 0x1bf42f34465862a 0x1ec412f80a9030e))) (q (q (w 0x7c30788a70846 0xf6c051879b062e 0x1f4a233c81b078a 0x24c2e382530046) (w 0x7c23387710c3e 0x206c1e283db062a 0x119e2da8465051a 0x9b40b282cf15c9)) (q (w 0x27cc5f480bd0f5a 0xa3440486a50fd2 0x23f42dd85b508ce 0x8f40e984a288cf) (w 0x5540ca82eb151a 0x234458281ab00a6 0x14e4a98405096e 0x119c1ec41d38046))))) (q (q (q (q (w 0x594237869b1036 0x1ffc3fb8be90f62 0xf0c1ea81d301ea 0x74e14686a50fda) (w 0x1dfc0e980c50fc1 0x3b625580ec83a7 0x2b8211ec3d503a6 0x176451986d7052e)) (q (w 0x11bc34c86a30c7e 0xa5e12581650fee 0x2f444ba8b3b112d 0x11e423b8025068a) (w 0xa0c14b847b16b2 0x1f4c3d883d5047a 0x7ba11ec7c30046 0x6644c741ef85ba))) (q (q (w 0x119e23b8bd2852f 0xc1c3e183951289 0x23a450443078a86 0x70614481c10f3a) (w 0x11ae29185250011 0x26c3d8814104b9 0xb3c4058b01018e 0x9fc4688b0512a6)) (q (w 0x31e1d681ca8137 0x9720a0c01d08a5 0x128605a83ad8502 0x12962c787450b21) (w 0x101a262cac30859 0xbcc0ea4015802a 0x252433d800885e7 0xe744b144cb92c2)))) (q (q (q (w 0x133605e8b5c873b 0x16421fbc2cd07ed 0x28aa0e3c593038e 0x133e16a89630e7e) (w 0xb4416982bb1605 0xcbc20c88108577 0x274097801689a3 0x13561628a83056a)) (q (w 0x16c1c184b30461 0x163c2c880030b76 0x5fc01042318b76 0x3c43f040218276) (w 0x14401088b881e3 0x5642d640218462 0x28403640518b5e 0x8c616a87c88143))) (q (q (w 0x862dd802115b9 0xe0e3f783c50fb1 0x2b5a010c4b10041 0x14d400444b386aa) (w 0x2dd447044d78a66 0x1b204ac0af012a 0x2541a040af88f6 0xd0423c806c8683)) (q (w 0x2ba1a0c09501ea 0x26d447340af88f2 0x136600e889710b6 0x27c256833b1109) (w 0x76414184d9068a 0x3d41a0800f003a 0x3b407a409f812a 0x101407a40ed812a))))))) (q (q (q (q (q (q (w 0x27e04f833b812a 0x110a1a0c1650f59 0x29445e8849f079e 0x3b40578b59004a) (w 0x8407a801d03b2 0x9619d803f012a 0xa0c23d849b0939 0x15f42bb833e815f)) (q (w 0x12ac01240ed8596 0x2cda012c09501ea 0x20cc1658025032a 0xf4c5094025813e) (w 0x18dc417804f043e 0x2422027c65b0cbe 0x163a04ac59308a2 0x25416385f10d62))) (q (q (w 0x3d408087f2813f 0x108c2028727053a 0x9c2da81c08203 0x9e08087e91366) (w 0x16fa080c4210b09 0x60c56641d9816e 0x82400b421f84de 0x4e435884470166)) (q (w 0xb1e1e18078802f 0x133a19dc3c31179 0x9c3d6433f8496 0x16644b18b308887) (w 0x1cc0e584348937 0x1064206443580ee 0x3c06a440d8662 0x47e007811e81ab)))) (q (q (q (w 0x462007c00f0231 0x23403640118022 0x27604e806c811b 0x1b208ac11500d9) (w 0x34403640ad815a 0x43e087806c81a3 0x252a036c0b300d9 0x31402940b382a6)) (q (w 0x13602681b680a7 0xfc208ccaf117c5 0x11ec37141b780da 0x1064067449d88f2) (w 0xcd400a40cf850a 0x105c453803f0956 0x6d42468bd2802b 0x1220cc4ff0f9a))) (q (q (w 0x92c58f82fd0286 0x249c3d0400584f2 0x61c12d8281093f 0x1415c86f31382) (w 0x165c20d86f50bb2 0x11c2267c7510efa 0x13a42a282bf0252 0x1c74267897309ce)) (q (w 0x1437989c104f2 0x1f4420d86f50bb2 0x1d443be87cf0b2e 0x1f3c284850b0832) (w 0x2f406f87a08253 0x9ac139812b0502 0x1416782ed057e 0x262c27483b5046a))))) (q (q (q (q (w 0x22d42ec8bbf0a9e 0x1bd40cc819d13b2 0x9e443786f10de6 0x1d442da87d10836) (w 0x6d42cb871d0efa 0x1609487cf0496 0xd2c11d807703a1 0xa4401e8423096e)) (q (w 0x2364191819901f2 0x1c0c4cf87cf0616 0x1f2c3e980210936 0x13a40cd8a6081f3) (w 0xc5448a86470176 0xf6c1ec80a9014a 0x183c40d86330e2e 0x1ecc3d0816511ee))) (q (q (w 0x1df43a8877f0e4e 0x843e785b50e3a 0x3d43e487cb078a 0x108c24f40bb8f8a) (w 0x29ac4f786bc8253 0x27045cb8bbf0a9e 0x1c14383899f13b2 0x126c283824b0e06)) (q (w 0x229c06d87b30f9e 0x1c743a884230512 0x74605d87d30f96 0x1c0c40d846507b1) (w 0x126a11dc3c512de 0x11bc34b88810042 0x1f4c0e887a102ca 0x2e5c38640bb8176)))) (q (q (q (w 0x3e42a587b309d2 0x57c1da87a1010e 0x11bc236816502c6 0x262c38e877d0ea2) (w 0x27043e587d30a0e 0x267c38289d90e0e 0x1f4c28385990e06 0x3e601087cf0f96)) (q (w 0x25604a82c913d1 0x2ec0e8c41d1185 0x1f2c3d980f9000a 0x142bf80ba800b) (w 0x31405d400581f2 0x271424d4005800a 0x3e623f806c8177 0x216c148c15501a9))) (q (q (w 0x11e403642c984d6 0x6bc16442ed88f6 0xd9c00242c98506 0x4a423087cc8617) (w 0x16042da84770fa6 0xc2c3e782830b0a 0x2172002c0050956 0x4a6236846f06ee)) (q (w 0x42185c19304c1 0x3a1a5c857029e 0x21ca1a5c34b029e 0x115400443778622) (w 0x6ac251441988b2 0x117c1c444238952 0x11861408a588713 0x8a624a8229091d)))))) (q (q (q (q (q (w 0x235a24fc3cb00f5 0xecc23644a98a16 0x36606c87128767 0x236225bc35b0855) (w 0x1662267c96f1342 0x134a26cc49914f2 0x742a1856b0572 0x2434206822489a7)) (q (w 0xd0c14580ef01d2 0x250c21b8bd10fda 0x1bac05182b5110e 0x2a843b98ac7041a) (w 0x112c2de800b0ada 0xae43e984d31066 0xf5418885430ad6 0x33410f40e9803a))) (q (q (w 0x1e3425587fe81df 0x1e343ff42259012 0x124c06a885a8687 0x10740768799032e) (w 0x14425582831186 0x25ec2da8ba70712 0x1c9c2da877f09fa 0x29f2028c2250b6a)) (q (w 0x121a028c0510956 0x3b645d8887049e 0x110c01186830009 0x22040118b68844b) (w 0x140433a846f0d2e 0x1ea127ca7d080a 0x892269c49910d2 0x249c2214225849e)))) (q (q (q (w 0x110e0288614849f 0xd0a270c2251012 0x110e11284e10886 0x11ec23c806d00a9) (w 0x406144810089d7 0x2413283a90945 0x16d417381590b02 0x1a720acc97b17e6)) (q (w 0xd1c50d42898f2a 0x14061b58442868f 0x1014280823d0fc1 0x89422184e103a6) (w 0x8f607b8b04844b 0x14427e81590449 0x3dc14340518886 0x25dc39186ce82b3))) (q (q (w 0x137c3cd873d0ee2 0x1f0c07887f71012 0x20140288023000a 0x89601283d503a6) (w 0xa1e06080bf1031 0x1b4c15c860f1051 0x59426f854b0eb6 0x1f0c402805104ee)) (q (w 0x74c3e187331012 0xa7446144438f62 0x1f84221829d8842 0xb740044225844a) (w 0x38a157c2af05be 0x89216ec16504ee 0x2e32210c02117a6 0x269424f87130226))))) (q (q (q (q (w 0x1a6c35188fd0bb2 0xd9c23b82248887 0xb5c35a42258842 0x164a210cb970a36) (w 0xae407487e1088e 0x17643ab40e98526 0x2f4437a80e90516 0x2b04167856f156e)) (q (w 0x135456882b504ea 0x85c033820d1592 0x16442c9838b00ba 0x12ec40482c507ee) (w 0x1212074c5bd1016 0x2a0c2c8818709ba 0x15bc37588bb058a 0x3c43f0899b0146))) (q (q (w 0x71a078c605013e 0xb1412e87b1016a 0x202c078827504f6 0x3a44028605013e) (w 0x28044cb409f8b7a 0x14140ef822c81d3 0x22b41228a8705a2 0x1a4a078c6f50bb2)) (q (w 0x9fc3ab80f1060e 0x97c2e182b904ea 0x29cc129825504c2 0x1cf43b880a307ae) (w 0x137c30981870f36 0x1bd42ec86f113b2 0x221c1e640f1862a 0x22a210bc56d0dd6)))) (q (q (q (w 0x205c3d8818d05a6 0x131c28289fd03ba 0x1dc410c8b170df6 0x137c40584270f36) (w 0x86618a88051012 0x862116c3b5046d 0x219c00086250ce2 0xc5439e877101d2)) (q (w 0x294c09e40e98792 0xd4419a81a90832 0x131c3e187ff09fa 0x5c40c4883110a2) (w 0xccc11680e902de 0x2d44078821714e6 0x1ba445d86bb1086 0x15b430986eb0de2))) (q (q (w 0x2b0440287e109be 0x16f4405880909e2 0x265a074c09f0fa6 0xf1453940f184a6) (w 0x5be40580e90fee 0x95432485fb11b9 0xc541ed80f102de 0x1bcc44988871382)) (q (w 0x15b41e286eb0dd2 0x3a43fb873d0ee2 0x27e405809f0fa6 0xc044578777009d) (w 0x262c42880890a96 0x1ffc1a186fb0922 0x137c3cd873d0ee2 0x210c4ec88051012)))))))) (q (q (q (q (q (q (w 0x6a655c8b0882df 0x287419687530631 0x6a43f689a506ea 0x23ec4e0816f091a) (w 0x1ba4379863f0d76 0x15b411686eb0de2 0x1f8440588090fee 0x242c5a88311100a)) (q (w 0x202c04f87e1012a 0x46204fc0e90b7a 0x11b2074c161017e 0x28c47a416f876a) (w 0xc12d826104ea 0x1db439c88188353 0x74e0e98224842f 0x66c24a839b0655))) (q (q (w 0x22ac5d5419b944e 0x86613082b90ade 0x8962b7887113f5 0x2eaa10cc2790431) (w 0xa0412d42378572 0x17640728775046e 0x15b437986f5116a 0x864051807d00fe)) (q (w 0x10143cb40e584f2 0x137c2a6421981ca 0xc1e0408083046f 0x1fc36985d312a1) (w 0x8643ba80a300fa 0x150c028830680fb 0x184020805f0bca 0x8660218063008a)))) (q (q (q (w 0x86610c83670f25 0x3943cb847700fa 0x194c4ec821880fb 0x98413a82b91756) (w 0x3943cb807d04be 0x9dc3ba407d88ee 0x8da10cc27513be 0x1b4c010879300a2)) (q (w 0x20404189fb0c66 0x184020805f0bca 0x8640218063008a 0x86623b807d030e) (w 0x8de2b683c51239 0x1f40c382790449 0xfaa03ec2190f2e 0x1b7451e42198636))) (q (q (w 0x1b4c4cf88d90332 0x141c51786cf1102 0x1f43b780210f26 0x10c0318041008a) (w 0x1caa020c05f00c2 0x1e4c51786d91382 0x16d404a40438042 0x1e6c021802100a2)) (q (w 0xaa451a40458082 0x129402d884b09b6 0x11436484dd0b22 0x10c27e805117e6) (w 0x1e4c040807f0106 0x1e6c2da801d0042 0x3943cb40418082 0x9e44fd81870082))))) (q (q (q (q (w 0x106a021c0410f2e 0x1043cb88950de2 0x231c39540418086 0x11645f80e28087) (w 0x12b43cd85b512a9 0x1043bc80430f2e 0x20c4eb859c80bf 0x8c3be82d500fe)) (q (w 0x17e02f80430f2e 0x1fc05d8bf10f35 0x17c01080410ef2 0x10602187970046) (w 0x10e3f980210fe9 0x43a02fc075055d 0xb9415881f108fa 0x2444117889080c3))) (q (q (w 0xf2c30e4063894e 0x15ac09680758eba 0x25bc3b8407d891a 0x18741e5875d003a) (w 0xbc24a88430e0a 0x12c43b4407f8062 0x1f603e876d00fe 0x1fe016803107f9)) (q (w 0x1a6c08089270e91 0x3d403e807f11fa 0xc40e6407d891a 0x1f4040c76d005e) (w 0x231424b407580ea 0x225a03ec02f0062 0x11f42ce82cf01a2 0x1c1403a875908fe)))) (q (q (q (w 0x1d9424a87711086 0xbc018807d0a1e 0x1db2018c5b50ee2 0xc4040407d8ada) (w 0xb40b280448063 0x2ea41c440458056 0x1d446487588107 0x1d82018c0810062)) (q (w 0x1d8400a8031080a 0x14a03ac0210062 0xb743a681590046 0xb420282830e92) (w 0xc43b084ab0056 0x1fc3ac402d8c16 0xb601688fb00ea 0x27f41fd407580fa))) (q (q (w 0xc43b086e911f6 0x11203ac0750eaa 0x1d403ec74904f6 0x1d2203ac02d0eda) (w 0x23ec03f4045808a 0x3343ac856d0dd2 0x1db403e802d0eda 0xc43b088d1005a)) (q (w 0x6fc0c381d88063 0xac2b786f1112a 0x1d4016876d005e 0x1db4018874d04f2) (w 0x1d3413c8045005a 0xae016876d0062 0x9aa016c4170b05 0x932017c26f0522)))))) (q (q (q (q (q (w 0x95a018c5610422 0x10449440458056 0x1f602085c480eb 0x173203fc0410bcd) (w 0x10403240818082 0x1042e740658056 0xac2f740bb8056 0x1042f940e38082)) (q (w 0x10440b40e58056 0xac41741018056 0x56601585c6825b 0x17220dfc02b0b85) (w 0xac00041cd8056 0x7c601585ca8003 0x27da108c02b0e19 0x219a112c0410056))) (q (q (w 0x10446f422f8056 0x104015864684af 0x10401587628523 0xac020891485bb) (w 0x1040158a64860f 0xd0e015878a8633 0xd9e01580410e45 0xdd6020802b1375)) (q (w 0x1b2a15fc041057d 0x29e21dac02b0082 0x1cda1fdc02b0082 0x5721fec02b0082) (w 0xac324415d8056 0xac0208086882f 0x7ee01581fa810f 0x46220cc0410d89)))) (q (q (q (w 0x1040d641198082 0x8d60158234835b 0x106e015804114c1 0xaea17fc04105fd) (w 0x10415642bb8056 0x136020804c855b 0x125e020802b0965 0x13e0158041009d)) (q (w 0x127e01580410951 0x1296015804109b1 0x4a601580410251 0xae0158041050d) (w 0x3a2143c0410885 0x10410b40e98082 0x85e07180748083 0x392096c12d00e9))) (q (q (w 0x42403a444382b2 0x1882084c16302be 0x66448944a98a16 0x200a256c26f04da) (w 0x21bc3ff407180e2 0x14403844b39016 0x123c1cb86f880e3 0x1c0c380899f0d76)) (q (w 0xfca26ac5070b32 0x57c04343f3883e 0xbec0ff82be89b3 0x23e173808e83ff) (w 0x40217dc16d00d9 0xc7c50244e18c86 0xfb2278c44f09ee 0x7cc46a450180da))))) (q (q (q (q (w 0x64458541f385c2 0x142622f89b68a07 0xeba270c4e106b5 0x143604785a70b52) (w 0xe06036838113a9 0x392287c0d11599 0x77424b45118cca 0x285c0b0451b83be)) (q (w 0x18bc0d045239426 0xb3412e41a181ca 0x1cc0e541398272 0x61c37e41cb80ee) (w 0x2a4060825f0232 0x218c18a80a3014a 0x24844a189f30e2e 0x206c30787290786))) (q (q (w 0x1f8a08cc99f11fa 0x10c14681190d4a 0x258c0e941198ad6 0x464381877f0b6a) (w 0x4663f78023000a 0xdc12fc5b500a5 0x8c1468119006f 0x4645f487a68233)) (q (w 0x46406287d68233 0x8c459a89628233 0x8c08c87b9000a 0x1e9c0e9856b0086) (w 0x2fd42564525880a 0x8401182830936 0x1fbc2b580430a0e 0x14a63f181d30a4a)))) (q (q (w 0x220400a8a210fdd 0x1ee416a8ae10c9a 0x15ac02187a70232 0x70401180050042) (w 0x14a629481d30046 0x25dc2a784e90469 0x1c1438489d90bb2 0x1fbc28384210b3e)) (q (w 0x1ee412587290a4a 0x74c11880050232 0x9dc14e87a68463 0x8c211ac1190f72) (w 0x14a43eb82350046 0x21c56b0086 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def yy_delta1 : List (Nat × Nat) := [(0,0x1990210088024004),(1,1671357),(2,16711630906),(3,0x6b026c130097),(4,13825851550),(5,17181802669),(6,0x33a0bc05d81fc0b6052),(7,0xda051827813809b),(8,0xda061827813809b),(10,0xf9078039c1ae098),(11,0xdd06a82ec14a095),(12,0x8c0260070005),(13,0x1f00ea07301fc0f006f),(14,2089179),(16,2040049),(17,2039995),(18,16712024283),(19,0x7c83c0132070),(20,0x2a80da06b03500b4014),(21,0x2b813808402e011006402e004),(22,0x8003e41ae0b8),(23,0xd605c0298146098),(24,0x8003c41dc0ec06802fc1580a8),(25,0x738308132097),(26,0xff077839c1ae09f),(27,0xf907382e81700a9),(28,0x37017809e04e8268130094),(29,17716936713),(31,11275534473),(32,0x7c01e009c042017008803c012),(33,0x7f03e41b405a),(34,0x8403a0198088024004),(38,0xb805900e206e016809c038004),(39,0x2b414502d813008403101600ac044004),(40,0x7c83c01d406f),(41,0x1fc0f907382e81700a9),(42,0x7382e0150094),(46,13691617436),(47,0x5e02ec15409f),(48,0xff07582f017609f),(49,0x2000ff078839c1a00af),(50,0xca813805c01e),(51,0x76837415a094),(52,0x1e00ea06d01e40b4024),(53,0xbf01fc0ce02f),(54,0x6a8308144095),(55,0x7f02d815c08c03e),(56,0xf007501fc0f006f),(58,0x18402600b0038004),(60,0x19d03f815c0a404f),(61,0x15602b814803e019),(62,0x18902600b0038004),(63,0x18c02600b0038004),(64,0x19102600b0038004),(65,0x10007f83c41be0d7),(66,0x1f00f007503581a8044),(67,0x1c409c04c0188078038004),(68,0x17003881b80d602d),(69,0x15602b814807e01f),(70,13020446739),(71,17114448063),(74,17181794517),(77,0xfe078839c15207e),(78,0x610288136095),(79,0x7f03e01e007e),(80,0xc2051026812c094),(85,0x11400e006002a012),(86,0x610288132095),(87,0x1f20e90738350150098),(88,25636626479),(89,0x1fe0f0075039813e09b),(93,0xcc813805c01e),(97,0x11600f006002e012),(98,16711852201),(99,0x77837c1ac09e),(100,0xd70610288132097),(101,0xf107783701aa0bc),(103,14429790361),(104,0x6b8308144097),(106,0xd60518278130097),(108,0x2c015602d815c032015),(109,0x7c83c4170099),(112,15906177189),(113,0xc2813805c01e),(114,0xc6013805c01e),(115,58829577011277),(116,0x1660b001c40ce057027013008402c00f006402e004),(117,0x1da0d506602f01760b8),(118,0x1a105c01540a4044),(119,0xe606b82e0150099),(120,0xce8148076023),(122,0x7c83981b60d4),(123,0xff074039c17e0a9),(124,0x758354184095),(125,0x1cc0a00330150050018),(128,0xc4013805c01e),(132,0x16809802c010806c024004),(133,0x7603541760a9),(135,0xc205d828813e09b),(136,0x2f20e8044016c0ae055),(137,0x14001d80bc052019),(138,0xdb06102ec14409b),(139,0x156033815c0aa04f),(140,0x7c836815205a),(142,0xda066028c13809b),(143,0xda05d028c13c09b),(146,0x14001c00c003a01b),(147,0x55028005702a80f807001d),(148,0x2c006d02700b8058004),(150,0x13008402c0110070024004),(154,12752117929),(156,14832566429),(157,14832402589),(158,0x7383781ae096),(159,0x6d03581a8053),(160,0xff06e835019809c),(162,0xd404e026012c08402c0110070024004),(165,0xdc06c035419a094),(166,0x7f02d815c07c016),(172,0x18d0210088024004),(174,0x160038013809802e0160070032004),(176,23622557721),(179,16107839691),(180,0x15a035816c0a4043),(181,10805805208),(183,23623245903),(192,0x1700a9050026412c015),(194,14429962393),(198,0x12401600a004a022),(203,94569275629730),(205,0x59828c06702b0108052023),(207,0x166038819c05e023),(208,0x9c02e014009c04401e),(209,0x7103580ec05e029),(212,0xcc05201e40aa044),(214,0x9c02e00f006002e012),(217,0xe605702a014e0a2),(219,0xdc06a83101840a2),(220,28253716516),(222,188421),(223,0x1890210088024004),(224,0xfe07c835c174099),(225,0x5981f00f007503980f0026),(227,0x10006d035017809c),(228,0x14003680f807002d),(229,14967029935),(230,0x1910210088024004),(231,0x28007903600f807002d),(232,17181909205),(233,17047691390),(234,0xbf01fc0e206b),(236,14295531673),(241,0x12a01d00b0056027),(243,0x1d80eb06502fc1740af),(244,0xbc05d82b414609a),(246,0x1fe0ce05e02ec14609e),(247,0x7582ec15e09a),(248,0x1950210088024004),(249,0x1fe0d605e02ec14c098),(250,0x6f835819c097),(251,15839494348),(253,0x1a403f81c40dc06702b8154038004),(254,0x14602b013808e045),(255,0x14002600f807a03a01c0080038004),(256,0x14003680e005a020),(259,0x1a903580ec05a029),(261,0xea06f82ec14409f),(263,11879686292),(264,0x1c40a202e0160078038004),(267,0x13809802e0160078038004),(268,0x6e03601aa0c3),(269,0x7f03881b00d6030),(271,0x7302e0150096),(272,0x1a903881b00ce02f),(274,0x15402a813805c02c00f0070028004),(276,0xb3019c08c02f),(278,66528037658703),(279,0x18502a814c044004),(283,66526561083412),(285,0x7f038819c0b6055),(286,0x7f83a01ce0a9),(291,0x7f035819c0a4032),(294,97318457409704),(295,0xb003e41e0070),(296,12617851044),(299,0x33815c08e02e0110078024004),(303,0x2020f907382e81700a9),(305,0xcc05d82b4134094),(318,0x3a81ac0a803f81c40ac03e),(323,0x161033816c0ae03b0148088032004),(324,0x16103881b00a0029),(328,0x5900d804c02100a4038012),(331,0x2500a703880e0052008),(334,16711852185),(338,0x1d00d806a0318150098),(341,0x15402a814803a019),(342,0x18902600f4076004),(343,0x6702f01760aa),(345,16712032409),(347,0x1d40be05d82b814409a),(349,0xe205101f80f4076004),(351,0x9803d01d00b0038004),(353,13691756731),(355,0x19d03f815c0aa04f),(356,0xf90738358146098),(365,0x32807e01f80e805c01e),(366,0x1660b204a00ce04e026010807002900f0070024004),(374,15503892629),(377,0xfe071035815c0aa016),(381,0x6a830812a023),(383,0x18403881b4038004),(386,0xcc05e02e015209c),(387,0x980420148094038012),(389,0x5e02b4146094),(393,0xb00358130056),(396,0xce81fc0ce05702300a4032004),(398,0xdc06c035419a0c3),(400,0x17e07803a81cc07f),(402,0x7c83ac1cc0d7),(405,0x14602b013808e042),(406,0x146033013808e042),(409,0x6b03500fc053),(411,0x7f02b815408c03e),(413,0x7902b815408c038),(414,0x2ac0e606b01980aa016),(415,0x7f03880ec052019),(416,0x7802600e0021),(417,0x18d02d814c044004),(418,0x1a80b80540288130097),(419,47834460635204),(421,0x6d0270136097),(433,0xb003a813006a),(435,0xce81b80d806b02d8148076004),(437,16711999701),(440,0x7883bc1ce09e),(441,0xb505280dc06b02d013808402a),(442,0x7f03c819c0b6055),(443,13221437476),(444,0x7682a014a0a2),(448,0xf907303581aa0a8051026012e095),(449,0xe606d03500cc053),(451,0xfe06b033815c0aa032),(452,0x7f837c1ae0ae),(462,8523481147),(463,0x1e00e806c0330188088),(467,0x2d406c035819c0b604f),(470,12617719956),(473,23622967373),(474,0xce81fc0e006a033016c0a401e),(476,0x150038014409c04c),(480,0x78034419c0cc),(486,0xaa0154066014),(487,0x1e00e806a032c18c088),(494,0x7f037016c0ae016),(505,0xdc06a8310132094),(507,0x8003c01d409d),(509,0x18503f81bc0d601e),(510,0x2d813008403b0160088036004),(511,0xff07383781760af),(513,50033483522068),(514,16711999641),(518,0xde06b833c132096),(521,0xf906f035c1aa0c6),(523,0x67430a05502100ec044004),(524,0x1c00da06a02600b0038004),(525,0x15408a02c0110070024004),(529,0xf1077039c18c0a9),(538,0x7f83ac1ac0af),(540,0x75837017809c),(543,0xad055829406a02d815c09c04c),(545,0x13808402e0110078024004),(546,0x5e02500f206c),(548,0x6602a414a09c),(555,0x23606a0288130096042),(557,12751986841),(558,0x1600aa01540a404d),(560,14295728281),(561,0x7f037c1b40d6),(562,0x6940fe071033816c0aa045),(563,16712032424),(565,0x7883bc1d609e),(581,23891640325),(585,94569275646117),(587,0x35816c09602e0160078038004),(588,25636626463),(589,0x17e078039817407f),(590,15503384725),(591,0x18803881bc0ce01e),(592,12617752729),(594,0xc285f80fe06b),(596,0x17003881b00ce02f),(598,0xb804b01fc0dc067),(601,0x3f81f00e603f01b8070026),(603,0xad05280d405b0290138098042),(610,0xbf816c0a401a),(613,0x8003fc1d60d7),(614,0x1f207f03881ac0ce017),(615,69826572509222),(616,14430003353),(617,0x7f02b814803e019),(618,0xfe07103601ac0ce04f),(619,0x7f83bc1d609e),(620,0x1c409c04c0188084038004),(624,0x1a809c04c025810805c01e),(629,0x7383541700a8),(631,23622975519),(632,0x78835419a0ca),(640,0xdc06c03541840a2),(641,11342733460),(644,0x7f835c1aa0cf),(646,0x2020ff068032818c0bf),(647,0x1cc0d706102e01500a2),(648,0xa3813805c01e),(652,0x16603f819c0ae04f),(653,0x35816c09603b0158078038004),(657,0x5b02900ec03a019),(671,0x6e033015a094),(685,8523309088),(689,0x4001e20ee074034015c0a8),(690,0x5e02ec15e09a),(692,28723265586),(701,0x7883b417a095),(710,0xf10768374170099),(719,0xbf01fc0dc03b),(735,11007107220),(736,12617883817),(745,3449113),(746,0xaa02540ae055),(748,3547457),(749,0x16603881ac0ce046),(750,0x1600a801c009c04c),(753,16711647396),(756,0x34803c0100074034014),(758,0x33a03e010007c034016),(763,0x18d01d00cc044012),(764,0x6f035c1aa096),(766,0x7503381960c5),(768,3350805),(772,3350807),(775,3449189),(776,1677910021),(777,8121057316),(778,17114800360),(779,3219739),(783,28253503538),(784,0x17003881b80d802f),(785,3514715),(787,0x18901600a004a022),(794,0x188038014409c04c),(797,3383643),(798,3416379),(799,3416411),(800,27985068082),(801,3219787),(802,15839494331),(805,25300672537),(811,0x1fc0d606701f00f0070020),(814,3318085),(816,3187015),(818,3252551),(820,3187019),(826,0x7502600d4021),(830,17181671611),(831,12617973797),(835,0x6702fc14e09e),(850,0x7c835c1700a9),(852,0xfe06f82fc1740ae),(853,0x2c015602b814809e020),(854,0xeb04f826812c094),(855,2924865),(856,14832804012),(859,0x7383781ae0d5),(860,3383659),(861,3416427),(863,3137899),(864,0x7582b01500a5),(874,0xb201b005a029),(875,0x14001e00c0052019),(879,0x7f037019c08c03e),(880,0x5c02a0144094),(881,0x61028812e095),(883,66526158405709),(887,12617973923),(892,0x2d407103601ac0ce04a),(901,0x5c01e00a804c01b00a0018),(903,27985281092),(905,0xab016c0ae016),(906,0x17903881ac0ce026),(907,0xaa01540a404d),(909,27918327867),(911,0xb201ac05a029),(915,17181909145),(919,0x8003e41ce0d5),(928,0x1e00e606a01fc0de054),(929,11073953900),(933,0x17003881b80a0029),(935,0x14003880f0052019),(941,0x1c40dc06c01e00e0060020),(943,0xfe06b033815c0aa016),(955,0xb201b004e023),(957,0xd405c029c146098),(959,17181909161),(963,0x6a82f0148099),(964,0xb003e0130078),(968,11476992165),(972,0x1cc0d405c02a0148098),(974,14429765785),(1033,0xb3031c0ce026),(1034,0x7902b8154070032),(1037,3449173),(1040,15906726044),(1041,14765695129),(1042,3137657),(1043,0x75037c1960c5),(1046,0x7803b41d409d),(1048,0x16603881ac0ce026),(1051,0xd081540a4014),(1053,66527701794872),(1054,0x1dc0de068033c194047),(1057,3481959),(1058,3088741),(1060,0x7f83c41bc0cf),(1064,0x16a03881b80d602a),(1068,3383655),(1069,16711467158),(1071,0x6b835418c096),(1072,0xaa016c0aa005),(1073,0x156033815c0a404f),(1074,0x156033816c0ae04f),(1077,0x73835c1aa096),(1079,0x79037019c070026),(1082,66525017341988),(1083,8120631301),(1087,66527836299334),(1088,3383679),(1089,69827109462123),(1091,3416405),(1092,2924885),(1093,11342758038),(1094,69827109437496),(1096,0x10007f83c41ce0be),(1097,66526158405700),(1098,3481897),(1099,16711663766),(1101,0x2000f1076037c19e0b0),(1102,12752216218),(1104,27717001278),(1108,0x7903880f8052019),(1110,3449209),(1111,0xa20150096045),(1114,3514649),(1116,16175177884),(1117,3416421),(1120,0xbf01fc0a204f),(1121,17181909208),(1127,23690469486),(1128,15503532182),(1130,0x7f82f017609a),(1132,0x16603f81c40ce026),(1133,0x16603f81c40ce046),(1137,2916357),(1138,0x5c02a4146096),(1141,69826572542020),(1142,0xbf01fc0ce04f),(1145,16712007896),(1148,3088416),(1149,3383639),(1150,3449175),(1152,0xaa03580aa005),(1153,0xad016c0ae01a),(1155,8523817022),(1156,0x8003ac17809c),(1158,0x73835c132096),(1167,3137561),(1168,0xaa015c0aa044),(1169,0x1e20ec07402c00de051),(1171,2883609),(1173,0x11801c006402c014),(1175,0xb201c40d6044),(1176,0x14001c00b404a020),(1179,8120508441),(1183,12349374525),(1184,66524614721561),(1185,0xaa015c0aa014),(1187,0x15405e02e00aa033),(1191,0xb201ac0aa04d),(1195,0x7f83c41d80bc),(1197,0x6e0354128045),(1198,0x14001f00f0070019),(1199,0x28007f01e00ec070019),(1201,25636626491),(1202,0xb3029c0ce046),(1203,8120631328),(1204,0x5d0270136097),(1205,991257),(1208,0xe80680310110047),(1209,66527701696548),(1211,0x17003881b80d8029),(1212,0xbf01fc0d6067),(1214,0xff075839c1bc0be),(1215,0x7902b8154070016),(1217,0x7902b815408c016),(1218,0x7502b81560a5),(1219,2793497),(1220,50033617739798),(1221,0xb801c40dc04d),(1222,0x7f037014807c032),(1224,0x740340186088),(1225,17181909224),(1226,0xbe05e02ec14e0a3),(1227,27716632626),(1229,0x7902a8148070014),(1231,3449191),(1233,0xea06a01c40da054),(1234,0xab016c0ae046),(1237,0xed07502b81560a2),(1238,0x7c03c01cc0d00630310150098),(1240,8523817070),(1243,0x6f035c1aa0cf),(1246,0xff073837817c0af),(1247,0xfe07103701b0076029),(1248,3514721),(1249,69827109412967),(1251,0xbc01e407e021),(1253,3088409),(1254,23622975513),(1255,8523817019),(1256,0xff06f835c15c0a7),(1257,0x6e033815c0a4046),(1258,0xd60618278130097),(1260,3481969),(1264,0x7f038819c0a4032),(1265,3023169),(1266,0x7f83c41ce0de),(1267,0x1e20e80668318188088),(1268,17181794524),(1270,0x7f035819c0a0020),(1271,2883613),(1272,0x34a0f806b01e00aa032),(1273,0xab015c0aa016),(1274,0xbf05800fe04f),(1276,0x5c01e00e605401b80d6066),(1278,15503909017),(1279,0x17e075039817407f),(1283,0x7f033815c0a404f),(1285,0xab015c036013),(1289,0x15a02d814807601d),(1290,0x7f02600fc021),(1291,2892123),(1293,0xab015c0aa046),(1294,0xab015c08a043),(1297,0x6e035c1aa0cd),(1299,0x166037019c052023),(1300,14899929241),(1304,22884794418),(1305,0xad016c0aa01a),(1306,0x3b81d80eb06502fc1740ac),(1308,0xff073835c19e0be),(1310,16711663782),(1312,0x5c01e00ea07302a00dc066),(1313,0x7f82f01760aa),(1315,0x2ac0ea06b03500d4016),(1316,0x1da0ea05e02ec14409a),(1317,0xe806c0310110047),(1318,0xd001b80ce026),(1323,0xa003c01d40a804c01a8078038),(1326,14966595740),(1327,0x5d0278136095),(1329,0x1fc0ea07303500de054),(1331,0x7f839c1ae0af),(1333,2883615),(1337,8120844338),(1339,0x5f82b40bc05d81fc0b6052),(1341,0x7901e00ec07001f),(1342,0xf007503980fe06f),(1345,12550701204),(1347,0x14001e00e005e027),(1349,0x7f83b81bc0bb),(1353,0x7f83c41bc0be),(1354,12348547095),(1356,0x1e20ee07603a00a2031),(1357,0x17e03f81ac0ce03e),(1359,0x7f835c14c09f),(1360,17181286548),(1370,0xda06a8278136095),(1373,0x8003c41b80bb),(1374,0xf107703ac1940aa),(1378,16711622793),(1381,0xd40618270130095),(1382,0xe605c02a0144096),(1384,12752216234),(1385,0x73035819c0c7),(1390,17181843676),(1391,0x5e02e01520a3),(1392,0x14003880f8052019),(1393,0xea06b01c40da056),(1395,69826169856038),(1399,0xea04c01e40d4039),(1401,0x7902d8154070014),(1402,0x7382e0152096),(1403,0x3b81d80eb06502e815c0ac),(1404,0xf106e02ec170099),(1410,15503704233),(1412,0x7f02600fc079),(1413,11342741652),(1414,15503909015),(1416,0x73835c17c0af),(1420,17114734805),(1423,0x28007903880f8078029),(1426,17181843629),(1427,0x166035819c05e026),(1433,0x1fc0f007503980e0026),(1436,0xbc03e01cc066),(1437,0x7f033c17e0ba),(1438,0xd606a02e80a603a),(1441,0x5c02a014a094),(1444,0x1b103880f8052019),(1445,0xea05d01fc0d403f),(1446,0x6702fc1760a3),(1450,0x5e02a4132094),(1458,0x6f82e8136095),(1461,0x6782e8136095),(1463,0xeb06c035c18c0c2),(1465,14295802045),(1469,0x2280550298070030015),(1474,0x2fc0f007503980fe03e),(1475,0xd40518270130095),(1476,0x610288132097),(1479,92369178271801),(1480,0xf007683a81960ac),(1481,0x19802a013008a042),(1483,0x16603f819c05e029),(1484,0x184038014409c04c),(1486,23622967367),(1489,0x7502600f206a),(1492,0x8003fc1e20af),(1495,0xf007783a81cc09f),(1504,1417385),(1505,0x1e00e606b01bc0d6056),(1506,0x1e009803c81c007c03c),(1509,0x16b03881b80d8030),(1512,0x6a026c130095),(1513,0x7c83ac1cc0a8),(1517,0x1d40e605e82e813c09b),(1518,21542985790),(1520,0x17003881b80d6029),(1522,0xd2815c0aa014),(1524,16711491737),(1526,0x18400e006002a012),(1531,0xff07c82f815e0a7)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready1 : fits4 (runProg 6 (evenMask 217) (yy_bank0,get4 yy_bank0 0) yy_prog1).1 yy_delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank1 : Store4 := carry4 6 yy_s2102980 yy_delta1
set_option maxRecDepth 65536 in
private def yy_prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4bc00780110159 0x1e4415a805f17a2 0x264a118c25d04b6 0x8d625880430b72) (w 0x742210c11908cd 0x1e9a0e8c0430b6a 0x71c15c86d70e4e 0x1b6c1fb85d903a2)) (q (w 0x1fc402884df0a96 0x1fcc2da824b0842 0x4643dc8043046a 0x10c2b687f48087) (w 0x149c03185628233 0x13c4574063894e 0x1be4261898b0a96 0x2e24137404f89fe))) (q (q (w 0x7a20e8c285038f 0x1ac422382c3023a 0x3c4143411d889e 0x6ca0f4c46f0d2e) (w 0x7d4136417b82f6 0xa160718b98846b 0xfec03a42879182 0x1086565848087ef)) (q (w 0x149624c80b10201 0x206c1ed81230859 0x14a6380863f0e06 0x4b2295c47700a1) (w 0x94c1ab835303ba 0x1ae44cb84c10986 0xa1e143847083bb 0x11c60488123020d)))) (q (q (q (w 0x103a022c3fd0089 0x23c19cc339161a 0xd601a80088a5f 0x16ca298c5370a72) (w 0xe22297c5310a5e 0x25c450d453194ce 0x14f623683130762 0x14942168617020d)) (q (w 0x151e440863b00f2 0x11ec23c80ad00a9 0x10ac19384e080ab 0xc645cb851900f6) (w 0x1ee42c88fb0c76 0xd6c18cc1590cd9 0x73e0e481ce89c3 0x1f5228cc3530855))) (q (q (w 0xea40474549830a 0x279429388910846 0x108e30b84708753 0xe9426d82a90b21) (w 0x2429684ed1092 0x2122154c2e505c6 0xb9604782e39136 0x13e37c8357009d)) (q (w 0x68624a82290341 0x776320825503b9 0x1fba032c06505b5 0x23a16dc7ff003a) (w 0xc224aca931092 0xa042c6855d096a 0x2c9456e896b0f4e 0x125404785ab0742))))) (q (q (q (q (w 0xc602187f50b6e 0x116c1d0c96b0f4d 0x16bc06380430fea 0x2ea424a83890062) (w 0xc7428040318b6e 0xc76268813e818f 0x1346021856f0fe9 0xa0444e8bd11505)) (q (w 0x86610c85008a9b 0x3ac0c384f300d1 0x10c3fa827f04a2 0x5244f940eb858a) (w 0x1bc44ec8be08a03 0x53c13682750aea 0x6ac0d787b9056e 0xb844be87f109fa))) (q (q (w 0x14dc00485270fe6 0x10c3fa8a8b07fe 0x53c16288d4835f 0x14dc00481af04e6) (w 0x53e1ff82e11516 0x1d2c45482bb0e9d 0x2c1422d87b90f4e 0x14dc29c808f0012)) (q (w 0x10c3fa872909fa 0x1bd42ec86f113b2 0x9440c38068835f 0x2b8417b87b90572) (w 0x10c3fa854302ca 0xa04019826e856f 0x16cc16782b70f4e 0x1f2437a85d9035e)))) (q (q (q (w 0x134423c8477029e 0x11e423d81d08067 0x9ec3dc81d18f4e 0x10c3fa803304f2) (w 0xcc4f287f28067 0x61c49f8b1e8067 0x16cc0dd82cf04ca 0x1bd40d788950bb2)) (q (w 0x1fcc12584d10de2 0x1f2402187f513ca 0x6ac3dc8199029e 0x6ac3dc82790066) (w 0xce02187f50066 0x53e02182790fe9 0x1ee40d5827b03a1 0x53e02187f5029e))) (q (q (w 0x6ea0d7c479038d 0x2c7c12582b90cfe 0x6bc0cc81ab0f72 0x176415b87a70502) (w 0x134437886f5112a 0xc423b87f308f6 0x10c3fa814f059e 0x25fc27587d68063)) (q (w 0x14c43f1826d017a 0x10c3fa814f0066 0x2242019c1ab0062 0x23e426841ab8b6e) (w 0xa043d38165029e 0xa041d040338066 0xc402187f504d6 0x114408e40318066)))))) (q (q (q (q (q (w 0x476288832c8067 0x14842db82a90b5d 0x6ee18c8358829f 0x28c05b892b0f4d) (w 0x3ae075810a838f 0x2a0c55a80610165 0x290c46a80eb0f22 0x1860188b19058a)) (q (w 0x22a43a782bb08e9 0xa045a140b382ca 0x2cc3d381d9016e 0x10c3fa87290f72) (w 0x121c358895a81d7 0x76405b8187032a 0xc4423e81b683a3 0x65424380690d62))) (q (q (w 0x10c3fa818702fe 0x71c54a82f680d3 0x1a412d8b0b0572 0x9fc0e887a702ca) (w 0x176403087c901d6 0x1bd445d88b51382 0x1fcc2b786eb0de6 0x10c3fa87f71632)) (q (w 0x744422811880c3 0x9e413d87b90f4e 0x18602187f500c2 0x20410182050911) (w 0xf841e480ab0bfe 0x1a644388bb07b2 0x1fd4101820512e5 0x66c3f740eb8086)))) (q (q (q (w 0x3245aa890d0f72 0x8bc0b6831d015a 0x1ca41ed89430052 0x1bc442186eb110e) (w 0x1f5c02187f50ae2 0x66e07884168193 0x1d433280c907ae 0xc5407582bf00fe)) (q (w 0xae406b872900d2 0x1fd42b886e90dd6 0x1a603087d70086 0x32637989c113dd) (w 0x22ec0d48187090d 0x10c3fa85710dd6 0x1a41b783170fae 0x10c3fa85710192))) (q (q (w 0x105a034c0610fae 0xc7441b40c9862a 0x28c2b680ad0dd6 0x1ee41288b550322) (w 0x1f5c15c806904f2 0x1a602187f500c2 0x32607680f10191 0x2744075c813081d)) (q (w 0x1e740668199034e 0x27bc05541a9827e 0xb143e480c90bf6 0xf6c32089470126) (w 0x1ee401887ef0352 0x1fdc394827504f2 0x210c375888701ae 0x1bcc4e086e90de2))))) (q (q (q (q (w 0x10c3fa87d70ada 0x140417b40d780c2 0x88c43741b782be 0x49c03a80e3150e) (w 0x27ca0e3c2f50392 0x71c167826d017a 0x1c5c3948863036e 0xc43f780430fea)) (q (w 0x58c1118216838f 0xbd40e4838f02be 0xb3c047886f05ee 0x1f8c3ce81850332) (w 0xc414087ef038e 0x10c3fa87170e52 0x74620d8892838f 0x221c03481c70fed))) (q (q (w 0x176437488fb0dd6 0x1fd43eb856d0dea 0x71e06b80610086 0x612101c2cf0309) (w 0x42415187c905c2 0x1ca410182f70392 0x4fc1e485670c7a 0x1bd42ec80d7038e)) (q (w 0x10c3fa856d0dd6 0x1fdc03087d700d2 0x1fcc001895680d3 0x1a426e836f09ce) (w 0x6a407740698fee 0x1bac40a86410fc6 0x1fd42b686f11086 0xa0403087d70086)))) (q (q (q (w 0xf343fb80310fde 0x61c2df80a3110e 0x1a42b686eb0c26 0x10c3fa80610fae) (w 0xa606780288063 0x28c01882790f72 0x221c30981870b7e 0x1fd4034856d0dd6)) (q (w 0x9b2018c0610086 0xb8425088d50696 0xc41d040618502 0x1032018c0430fea) (w 0x61404780cd08be 0x1ba4440896280d3 0xc250830481af 0xc406b811881df))) (q (q (w 0x1bac44380288063 0x97423080a30232 0xa0401887c9058a 0xb1423082308053) (w 0xa414080310f92 0x1fd413d89668053 0xa43d381650086 0xc603e86348053)) (q (w 0x10e137877b1599 0x130206bc5050c41 0xecc27183530a3e 0x1bac35d86c700fe) (w 0x10c203fc6f31382 0xa6c12a815906ae 0xaf403f8343132e 0x1ba40b2811305ee))))))) (q (q (q (q (q (q (w 0x1bd42ec86eb0c7e 0x4b203fc6f1040e 0x10c4084c35706a6 0x1bac31f82bd0536) (w 0x44e12a86f1040e 0x1f4208cc1d31015 0xc441c6412d800a 0x57c16c82f68353)) (q (w 0x2484188853c838f 0x1c1c40d88fd1382 0x74a101c5990e06 0x23b429242058476) (w 0x8c619e87d8845f 0x1a5c440852b0b31 0x80c189423b8042 0x270438983128407))) (q (q (w 0x996381870711fa 0x1c1426789d91481 0x74c02883211666 0x2fdc0bd426b8042) (w 0xae451e81190bc6 0x2b8436b82cf05aa 0x92c01180050ad6 0xa0c2da802c8547)) (q (w 0x1b841c08acc805b 0x8ec29582028553 0x80e255802107ea 0x15ac10186150231) (w 0x1602101c4ab080a 0x2b1401f823b84be 0x12ac20280230406 0x14c19f87b48407)))) (q (q (q (w 0xa0c4c985b503a6 0x1425582030f46 0x14e1b584050046 0x28c255823b0dc1) (w 0xb2434d881b1286 0x14c3ee824f0506 0xdac20280210046 0xa3401b405387ea)) (q (w 0x14ac2cf40378046 0x1e94570864d1102 0x8c00282d5080a 0xdc3db80210fd2) (w 0x2bc4c9405380a6 0x130c28d84c0815f 0x16d401b80ae8407 0x10142b580530232))) (q (q (w 0x14c08c85b50e5e 0x101400a40378ad6 0x136200ac0370042 0x314233403782c6) (w 0x2be00a832480a7 0xf6c3ec84cf0fb9 0xbac0a886ad0146 0x222c44b8199034e)) (q (w 0x1c0c40d8265017a 0x1dfc2da81d30936 0x84057813f17a6 0x14c07a80290566) (w 0x1f72029c023002a 0x74c53183dd099a 0x1f6c2da87d50042 0x54062877f0d4a))))) (q (q (q (q (w 0xa8a057c28300a6 0x137c4bb813f93c6 0x1ed401080510fba 0x14c00a87db0f46) (w 0x104c06a82a8834f 0x28f459d815508d2 0x123c0cc832310b6 0x126c381899f0922)) (q (w 0x109c00a802303a6 0x16d402980510506 0x107446188f30962 0x92057c0af034e) (w 0x814127402580a6 0x74c24d87071382 0x54011877f0b6a 0x110a06ac0210052))) (q (q (w 0x10ac0818303072e 0x183c31f88e31466 0x1c0c38082550dbe 0x74c10e849b131a) (w 0xb3c0aa802d05d6 0x5b43bd8a3d005e 0xa0c06a8043068a 0xf541e2802100a2)) (q (w 0x140128029015e 0x9600a80530046 0x1443fd813f13f1 0x1eec02987f90042) (w 0x137c1b3402d802a 0x8434b80510ff6 0x3d41c18029124e 0x8c002802d018a)))) (q (q (q (w 0x943fc87a90e5a 0xa2010c01500a6 0x26fc0e94025803a 0x144d187b50b6a) (w 0x14c02880270046 0x160108be90e4e 0x2f416789f304f9 0x1c0c42d8a3d11fa)) (q (w 0x70413583210332 0x8c00285b503a6 0x2fa43938053004e 0x8414e8021002a) (w 0x16010828f01b6 0x14ba00ac3fd085d 0x1404f40218a62 0x60c5a682728047))) (q (q (w 0x43c23485f8804f 0x9e01380a1022a 0xb616081e50569 0x984184817f01a1) (w 0x3fc084404387de 0x1ce43e88803020a 0xd4c0224051800a 0x238c5d1809906ae)) (q (w 0x10b445d80510c82 0x74014863f0856 0xf6c054841a808b 0x2ec366405387b2) (w 0x16bc1be8a34813f 0x2c942c889e90006 0x13b42db814f0a42 0x31620883ec815f)))))) (q (q (q (q (q (w 0x181a06ac0050f11 0x30c19380db839a 0x15a4311842c81eb 0x1c4c1e580971416) (w 0x126405880e28213 0x4fe00284b8821f 0x1eba0a7c0050ff9 0x143ef4155800a)) (q (w 0x69e00287ea82ff 0x200a0e0c005100d 0x1421241d3800a 0x81600285bc83cb) (w 0x1f0211dc0050e71 0x1459c424f800a 0x216002808484bf 0x26b2132c00513e1))) (q (q (w 0x140e1426b800a 0x10600280408387 0x6a13ec0050965 0x3441394005800a) (w 0x11cc54c82fc8037 0x2142141c16504f6 0x53c0e989790d7e 0xa2146ca7d0382)) (q (w 0x21dc11d428f8876 0xa8e57781d2853b 0x3da154c44f1445 0x12bc11e40f7895e) (w 0x3be14080ee847b 0x106a131c05b04c5 0x1844015401f803e 0xace1e285188057)))) (q (q (q (w 0xb8a00ec01d00c1 0xf1429440618b6e 0x11e023804c856f 0xa2026c50703f5) (w 0xd7401441fb86c2 0xb2622a80288583 0xa2171c3650051 0x112c01442eb88b2)) (q (w 0xc161af802885fb 0xa2184c4470051 0x10dc014410d821a 0xc862268028863b) (w 0xa208ac1150051 0x11040144325887a 0xcf621384628053 0xda208dc4270235))) (q (q (w 0x109c1b6433f884e 0x4621380108687 0x3a08fc427023d 0x109c229400f884e) (w 0xd2e2138468868b 0x14fa1acc5b70751 0xa8c52b435d80b6 0x11e024804686bf)) (q (w 0x1263ce82390309 0x8e637581dd0dd1 0x12521b0ca87164d 0x2ea041c5b70106) (w 0x198c33381bf033e 0xbfc110419f8656 0x199c33080a70176 0xc54535832b033e))))) (q (q (q (q (w 0x1bc44218af31126 0x29e2b786f31382 0x10c205dc2430359 0x18fc2b384c70542) (w 0x282c216419f8d76 0xcb433386090186 0xd2110c3930796 0x14c451c85b3137a)) (q (w 0x2e2457a8054806b 0x15623d84790502 0x1f72121c7130f49 0x3643d642a19346) (w 0x57c110432b8fd2 0x2694237846d143a 0xcac57180d90e26 0xf6c05186e10502))) (q (q (w 0x1bac31f8887010a 0x1bcc4e086e911f6 0xccc01282a10ada 0x2c14246847b0b2e) (w 0xc2042c1ab006a 0x5940b084730d56 0x1eb41e584e509c6 0x58600c88010fd2)) (q (w 0x1bcc4e084df06c5 0x22d44e081610aea 0x15d437486f311f6 0x9402a84eb04ea) (w 0x21401a8b050356 0x137c0e0403588ee 0x6ac01a808583a6 0x2c126403588ee)))) (q (q (q (w 0x2e1ac85b700c2 0x137404782e7010a 0x23c298833882c3 0xa0414b81ae8657) (w 0x9e445487ab0076 0x177c468847b0f7a 0x284c389807d017a 0x1ba431f889511f6)) (q (w 0x15b41e586eb0de2 0x9427484e715c6 0x1cc40b0832b059e 0x11dc26f82e10f9a) (w 0x2ec17a403b806a 0x176403f8a7b0e26 0x954129811311f6 0x29cc13c86e90dea))) (q (q (w 0xf2c07b87bf0ada 0x200439a87e90f9e 0x2c0b0832b0076 0x23c17382e1071e) (w 0x942cb8035059e 0x2e23b848d09ba 0x11f40688331081d 0xe242d9808f08fe)) (q (w 0x9fc23f81b2806b 0x169c54f80d304da 0xd6265803509ae 0x137c3d588a90f79) (w 0x65c0b6801e8077 0x48402b813b0126 0x7dc0a088931336 0x29cc2ec83bb0392)))))))) (q (q (q (q (q (q (q (w 0xf3c1e286f5075e 0x26dc19882a10ada 0x9409f803f171e 0x23c167808509ba) (w 0x162c4a340578b66 0x19d426f834080fb 0x9ec26f87ac80ff 0x1ac421040bb8546)) (q (w 0x97409c8191032a 0x44e13f859504a2 0xc3418783bb075d 0x140a09dc3890902) (w 0x16cc047813b170e 0xc16689b70712 0x137401a80570226 0x15e1c485b3011e))) (q (q (w 0x23c02b80cd0819 0x103a02bc3890b66 0x21fa09dc3ab019a 0xf1426f87f9014e) (w 0x2bcc0548030814f 0x20043d684e308ea 0x1fc05d8201014e 0x22ec4e085d911c6)) (q (w 0x15b437586f30dea 0x4ec4db82a1010a 0x15c27e853b071e 0xe241fa8025006a) (w 0x28202bc0830016 0xdf408d859504b2 0x2b4426d833f00b2 0x34428782730466)))) (q (q (q (w 0x9429a847f08fa 0xb9c09a807300ee 0x270403f846e80ef 0x2145c785750de6) (w 0x1dc17381350092 0x29400f40a789ba 0x20c0538056826b 0x25ac04240578016)) (q (w 0x3c400a40a78f5a 0xb8424887cf097a 0x2f4137826d0332 0x23ec4d28713064e) (w 0x1ba4140863f1086 0x15b405386eb0de2 0x1fec1e584e309ca 0x9440087350fd2))) (q (q (w 0x29e04280570016 0x3c450981450029 0x1fe43e68097064e 0x137c27484e70c82) (w 0x2694389863f0796 0x23c170838f11f6 0x1c4c05e81bd04da 0x9437586e911f6)) (q (w 0x214140856d0277 0x21405d85748283 0x1aac19380e88177 0x1fc3fc87ab0292) (w 0x137c27484e70076 0x9fc38989a50032 0x23ec45a89c104ea 0x1ba4379813b1086))))) (q (q (q (q (w 0xf2c0a080bb0de2 0x9404280a715c6 0x5ea01dc00b00ae 0x16fc13780f3038a) (w 0x250c1fc80a3017a 0x1bac374888711f6 0x94c1fe407f8502 0x29e31f86411466)) (q (w 0x2ee1938315068d 0x3a631f8169014d 0x97a079c8650061 0x11b44f780f30016) (w 0x3a434286990dd6 0x16440bf82c5025a 0x137c11d84dd1632 0xf2c2db84e509c6))) (q (q (w 0x94c02840f3804a 0x3cc0e94051825a 0x20c0d340f3810a 0x85a079c08501e6) (w 0x12f4217810301fe 0x5209dc5150a2e 0x132421581e107a2 0x159c21482a6802b)) (q (w 0x10b4028898c8283 0x4ee31f813a80a3 0x4ec35d863f0029 0x8ec0e984e309ca) (w 0x14200ac0f30232 0x4ec00a84bf0282 0x138c11d863d0c7e 0xb5414981d309ca)))) (q (q (q (w 0x46438d80f30232 0x2704094401581e6 0x46411d859d0e0e 0x144167889c80a3) (w 0x5409684e501fa 0x3cc08c85170a2a 0x1a64094405183a6 0x145411d842f0c7e)) (q (w 0x14425e81190a2e 0x14607981d309ca 0x139411d88cf0251 0x4a6079811903a6) (w 0x4ee0b1815f042d 0xad2094c0510251 0x75c0d382a90586 0x10bc26483cb01fa))) (q (q (w 0x1c0431f86bb0856 0x4b40e983550b32 0x5407981190252 0x1182094c05102fe) (w 0x249c0aa8141858a 0x1c1c4e0812d02fe 0x4a408c82d70b42 0x56079801500a2)) (q (w 0x7da028c3090c89 0x9d44af412986f6 0x234402a84eb02aa 0xb542ce87090bb2) (w 0xa40988969025a 0x165415c83f10252 0xc92098c1190612 0x52641385fd16d6)))))) (q (q (q (q (q (w 0x5861478b650051 0x9b2098c2ed0261 0x297c4b4815104b2 0x12d42af4137826e) (w 0x9dc12083b1049e 0x5944af82f913da 0x72c2a0841f02aa 0x53c54d87090bb2)) (q (w 0x54608c82d503a6 0x5544af82750959 0xe940a884150802 0x5241f58137064a) (w 0x176400282b902c2 0x74c0a78a9b0e12 0x4de08c812d05aa 0xa3c014815317b5))) (q (q (w 0x4c409b83f10252 0x54184859500a2 0x5fc079808509ba 0x1460a9811a802b) (w 0x4f2042c9f3034d 0x46e23d847901a2 0x1c1c4e0805501a9 0x212094c11912c6)) (q (w 0x12b4042c0bd019a 0x53c06a81190502 0x23f44e08119000a 0x142cf87030e0e) (w 0x4a609481318232 0x6c413486a90279 0xbac1648008826f 0x3cc09480148293)))) (q (q (q (w 0x12740a4813c8253 0x17408a8263005a 0x11ec19082fd08f2 0x4b426e802d8c8a) (w 0xfdc2cc413d8252 0x1a6c381849913de 0x4f40d383c30c3e 0x46427284e30476)) (q (w 0x4f600a81d301e6 0x24408381470b45 0x1c0c2158a33097a 0x186c1e2861f0d22) (w 0x1a4451981230102 0x138c11d83db0c3e 0x28c41e2811909ca 0x74c079813d078a))) (q (q (w 0x91a040c129002a 0x91c0a74107878a 0x3cc040811903a6 0x13741628112827b) (w 0x33c0408129025a 0x5409e83c3034e 0x13241cb837282a3 0x56431c866d03c6)) (q (w 0x93c5138491091e 0x1c044cf86bb02a2 0x139411d8a9b0e06 0x2040a78005020e) (w 0x74c07981190252 0x5409e83c70792 0x1e442a68798820f 0x6141628ad10226))))) (q (q (q (q (w 0xf0c0d38107059e 0xf5426e8081027a 0x206094812d002a 0x974130827f0f21) (w 0xb14568889d17a2 0xb3c1ea812d020f 0x27400882fc8227 0x26140be80ef00e6)) (q (w 0x4cc12d825d0f22 0xb141408ad1113a 0x4b416781130c8a 0x1cc4c2805e813b) (w 0x1ce450867880bf 0x2612089c2c5128e 0x46209ec2b50aca 0x54040809d0226))) (q (q (w 0x4a409684dd01e6 0x54617e805c8227 0x3e099800f0326 0x1c0c15f812b17c9) (w 0x103c54d8657034e 0x45423c830d029e 0x5941338345063a 0x65c0aa810700b6)) (q (w 0x4cc007827f0502 0x46411d805f027a 0x4b416283d503a6 0x1cc1ed400f84ea) (w 0x44c0078a830146 0x159c09681190c8a 0x540948081013a 0x74c27184e501e6)))) (q (q (q (w 0x13142cc400f89ba 0x1e408740158ace 0xc840a8405f9102 0x1e64c383d880e7) (w 0x11ba040c387034d 0xa204ec42b142e 0x52414740f3821a 0x44e27e8af6821f)) (q (w 0x602094c1fb051d 0xf2c4f983db017a 0x1664491846c8257 0x11f423f81148267) (w 0x4f656f806c822b 0x5462b3829f0859 0xd3c02b83111075 0xc377803f04ea))) (q (q (w 0xaa428483c1016e 0x1024203832f0dc6 0x1adc2db813f0822 0x1b5c14a812c82d3) (w 0x21440aa81ed15c2 0x176405b800301a6 0x92c36886db0d76 0x53c12784ff12ee)) (q (w 0x5a40e081d3001e 0x16dc35b82a90a12 0x1024203832f0dc6 0xc12840d38822) (w 0xcbc37180d3031e 0xaa42088409080e 0x234421c800481a7 0x1c0978791002e))))))) (q (q (q (q (q (q (w 0xac4568825d04b6 0xb5409682c50282 0xfd41ee814d059e 0x4be45c8204800f) (w 0x5062c985950172 0xfc2017c1a5005d 0x69a0b4c25d16e6 0x9441181551312)) (q (w 0x1741548bc10d62 0x2f0435881690172 0x584102867c82f7 0x1b4003830509e2) (w 0x17415481a7005e 0x1ac441181690172 0x9d40bd81191782 0xc358814a800f))) (q (q (w 0x2dc230841f042a 0x9dc0aa814b83b2 0x23a003c007049e 0xec44f681190776) (w 0x11f418781d3071a 0x9b413781a500da 0x2f4468814f01ba 0x2f043588275000e)) (q (w 0x3760aa8277049e 0x148c35986bb0405 0x69c06083cb0386 0x8ec13781990552) (w 0x70427f8155017a 0x5840bec1d3029e 0x13742bd837f1042 0x2f44688bc10d62)))) (q (q (q (w 0x55413b824f000e 0xb14096805904ea 0xf9c47280c68303 0x2f413a818101ba) (w 0x93c5e086b1000e 0x164a063c15504ee 0xc3428640dd840a 0xe1406e859304da)) (q (w 0x60602c837f1172 0x2f4063813d0b2a 0x93c5e086b1000e 0x5a413a815504ee) (w 0x9dc1278bc10d62 0x972003c27502aa 0x1c001805d0172 0x55413b824f1782))) (q (q (w 0x2e3a003c14b04ea 0x96c05c805d032a 0x9d4001846104ba 0xc7c1f940c7800e) (w 0x64613c87c2831f 0x1e943d882d50299 0x1ec20a6c27b0f42 0xc920cac27b120e)) (q (w 0x5340b082c103ea 0x9b402c80bd12d2 0x113c0b48195059e 0x9d4003814b018e) (w 0x4be0978592829b 0x113c02c82c50216 0x1c0a58b8f018e 0x42c154814c8217))))) (q (q (q (q (w 0xaa4063410b818e 0x2ebc0ab85b2829b 0x15b20abc26d13aa 0x9ec3d680fb0e2a) (w 0xba44ea826f0332 0x1b423e82a302ae 0x5340b4802f05da 0x5ac0da810b1632)) (q (w 0x164227814b171e 0xf5413a8007018e 0xbe1768042800f 0x21aa021c31f07e1) (w 0x982017c411005e 0x1ba063c47d01f2 0xb3c1a1833d107a 0xabc15a8ad1021a))) (q (q (w 0x4b455d80cb0ab2 0x4c06281a70ab6 0x97413f81970f22 0x22e427b80b904c2) (w 0x5540b2859509f2 0x257a009cb190232 0xb1409682d517ba 0x2c6408c80130572)) (q (w 0x167a009c155000e 0x1c44af864d1102 0xe22037c12d0572 0x34c0c185a5047e) (w 0xfb410c820d0426 0x142420884fb011e 0x8cc4d540c58552 0x7cc52182e1132a)))) (q (q (q (w 0x13ec05e81808197 0x2f0412e817b027a 0x4c06e859504fe 0xd7402184fa81a7) (w 0xa2423940438b2a 0x1d3c103865281f7 0x42e16982bb0422 0x81c06f80c10421)) (q (w 0x2b8432886530ba6 0x10c05180fb0216 0x148c069824f0346 0x69c1e580cb025a) (w 0x942c98595018a 0x74c11d800701ba 0x7040aa8165001e 0x5f40bd40438026))) (q (q (w 0x4b4007827f047a 0x1bc08c80250006 0x5540098043058a 0x3042f640d3800e) (w 0x42c10382110206 0x1d3c07d86530c9a 0x148c069824f0346 0x4640d380250796)) (q (w 0xc096806f0552 0x70402182b9058a 0x1c0aa81650026 0x208c00781d30476) (w 0x53c48f89788027 0x2c64017811903a6 0x1ac4165846102aa 0x2c408e402f8026)))))) (q (q (q (q (q (w 0x23f444089a512f2 0x1a6c34b835706aa 0xf2c269846f013a 0x2c6408c802f034e) (w 0x5540b281d30612 0x4c35882cb08c2 0x74c10d8118805f 0x7042e0824f0496)) (q (w 0x4c35882cb005e 0xc2c2404043801e 0x4fc1cf899107d2 0x104428480210782) (w 0x1be23085c1007e 0x2b840a38125092d 0x27642ec842d01ae 0x1a6434e86a30c7e))) (q (q (w 0x69c1e5846f013a 0x704125804300de 0x93c0aa8165005e 0x7e416585c108c2) (w 0x4c18486b1089e 0x8ec00381d3001e 0x28402884088027 0x2dbc0688331004e)) (q (w 0x9e208847d01f2 0x4244b1804b0a8d 0x1a5c47e888100f6 0xf2c269846f0d36) (w 0x93c0a78027034e 0x1ac422885c108ee 0x13b42ca847f0612 0x12ec11d8119040a)))) (q (q (q (w 0x5540b28013012a 0x9fc360402f88c2 0x13d405c826104ba 0xd2021c5950872) (w 0xf2c0f4403580ee 0x290c0968035034e 0x31c1278791029e 0x1ac42c385c108ee)) (q (w 0x59401780250086 0x55400980950476 0x11dc01a402f88c2 0x14605b818e8097) (w 0x1be23e80f907e1 0xbc001858b063e 0x1f3a009c013012a 0x16744b18b4b03aa))) (q (q (w 0x99c00882b0805f 0xc34203840b0416 0xcc00b806d04b6 0x461f284510612) (w 0x191200bc03b0889 0xbb409f4033825e 0xf2c53b4077873e 0x1ec449b87c280f7)) (q (w 0x270403d83128173 0x1ba4379863f1102 0x1c2ba807b8dd6 0xc2435885c10172) (w 0x2692069c0130282 0x27fc18984a71496 0x1bcc44088fb1382 0x2e406985710dd2))))) (q (q (q (q (w 0xf942e0803f00ee 0xc24358844f07d2 0x34e00980070282 0x220400889ff1611) (w 0x504176856f0dd2 0x46003801301a6 0x98412e827f01c1 0x4ca069c0110b2a)) (q (w 0x1ba437988811382 0x81403d89ff094e 0x15c437488811542 0x1704033820f0172) (w 0xc240088013000e 0xd2a03dc0d30d62 0x1024050833102a6 0x9840c980d110be))) (q (q (w 0x1ec20883ef0636 0x4406983090d62 0xfbc18888748023 0x2dc20f8787030e) (w 0x4600980070022 0xc340ab83850a19 0x2f0409e84fb1722 0xbb42c98b1904fe)) (q (w 0x2734385407b8b2a 0x28601f89910762 0x27643dd804f0f7d 0x941e58044809f) (w 0x1fa45e18976808b 0x941ea804f008a 0x122c4ec86bb0c7e 0x1f32022c8bb0906)))) (q (q (q (w 0x1eac40087bd0166 0x28417d8044809f 0x1bcc4e086eb03f2 0x15d437889d9027e) (w 0x1edc0c580448143 0xc8c03689a502da 0x13ec1c283491322 0x23ec012804f0142)) (q (w 0x176437989c10dd2 0x4fc01f848b0dea 0x120c18886130de2 0x1c2ba86eb1176) (w 0x4406582ed1632 0x165403d84dd0026 0x164c2ca80c50022 0x1da022c0111632))) (q (q (w 0x13e58c85c1007e 0x10ac1e983d103e1 0x634314865d115e 0x13a03bc4850906) (w 0x1ac422783e907ca 0x4c00b8011008a 0xfba008c0111632 0x107c3c3818706ee)) (q (w 0x460098011016e 0x82406340178086 0x10ac27e835109b6 0xc4c05c83cb0b32) (w 0x11fc2288309004e 0x1bac31f80950b0e 0x1bcc4e086e91102 0x4435885c10ade))))))))) (q (q (q (q (q (q (q (q (w 0x9e0038013002e 0x136a021c96b0f59 0xf040b380458a66 0x2b4c1d18044809f) (w 0x9ac1f1834c808b 0x31c104804f008a 0x9c58c804b027e 0x161c2e08477007e)) (q (w 0x25400b86b1089e 0x4ea008c4610022 0x9241228675045a 0x176400c82f505ee) (w 0x5e37986f5116a 0x4043e38643087d 0x9e16c82d705aa 0xfe3d089630f61))) (q (q (w 0x1bd444085d912ba 0x26943e340458dd2 0x166416a80270736 0xbdc4ff8a14804f) (w 0x1ba437a88810bb2 0x9c412b89648097 0x59406f80bd017e 0x1fb416d82d114f6)) (q (w 0x644ff87b10fa6 0x210c44088b5059e 0x1bc437486f30096 0x1b40b6847b0ae2) (w 0x9640b081fb060a 0x4c00383f10146 0xc7c22782c50572 0x6600880030552)))) (q (q (q (w 0x13f425384f70505 0x12e2cc89ff005e 0x265c1a8829f0865 0x1fb401183cb09e2) (w 0x2204154804b0fa6 0x1aac14284728097 0xb4453d83cb02ca 0x8143e987ed0a86)) (q (w 0x12c25d8095004e 0x23ec4e085d9007e 0x1bd4022863f1102 0x15c437586e90de6) (w 0xb1415c8013000e 0x4400182a906de 0x1bc00b40198032 0x2f1418f836f000e))) (q (q (w 0xc22780191632 0x5e00980110572 0x9e00389670025 0x13fc4d28a1d0441) (w 0x152c49787a50486 0xd0433a81650aa2 0xec013814305e2 0x18fc45d8017004a)) (q (w 0x23ec37889d90dd6 0x6458c85750dd2 0xc7c0378013000e 0xaa40088003089e) (w 0x113c02880110006 0xa2003c0110006 0x9f2008c1fb022a 0xedc09d4013844e))))) (q (q (q (q (w 0x5e237846d02de 0x18a00cc4a90055 0x6ac07b808f077a 0x2e1c5e88a48804f) (w 0xfe0c281068057 0x1c5a022c09f0a39 0xbfc2a5404b878a 0x146071804f810e)) (q (w 0x18e00382cf007d 0x4a036c3970855 0x4e04580650456 0x1c3ed88830fb9) (w 0xb1401940658046 0x139402f80748067 0x1be162859080bf 0x11ec01584790159))) (q (q (w 0xcc1c5805d00ce 0x1bc003882d058a 0xbc011402b840a 0x1fea015c02b104a) (w 0x1ba4440880112f2 0x1fe44f7804c805f 0x22b403281d50fce 0x1bcc4e086e91102)) (q (w 0xbc37588bb11c6 0x2e12019c0230056 0xcc374888100c6 0x1f32019c0230056) (w 0x167c017803303aa 0x2204011802b14fa 0x74a015c56d0dd2 0xac0e0802303aa)))) (q (q (q (w 0x190404b801e805f 0x69c1e182f313de 0x27bc00f403382fe 0x5c423c847b011a) (w 0x5fc24184850112 0x27644e086bb0986 0x1c0438287070c1e 0x1c0e0802f0e06)) (q (w 0xac0e98071001e 0x2704019401f8046 0x1c0438381750492 0x2b9c146821b11d6) (w 0x53c00781c112f2 0x18c096403383a6 0x7f43138662809b 0x130c5f0808902e2))) (q (q (w 0x276424184850bb6 0x1c14307899f0d76 0xfd401787030e02 0x1c0e084d50066) (w 0x53c0118071001e 0x7e01581d3003e 0xc484402b88ee 0xbe4f4832105fa)) (q (w 0x8dc51984230a49 0x18fc017849912c6 0x27044fa856d0dd6 0x15b437486f31102) (w 0xcc3a089b08067 0x7c1028023000e 0x11dc0a740338056 0xcc01181c10a0e)))))) (q (q (q (q (q (w 0xbf40944065803e 0x7c102802e80cf 0x48c181814480df 0x262c023817700da) (w 0x236446d83df0856 0x267c232863f13b2 0x5404c860f1036 0x278438187010e0a)) (q (w 0x8c03783c50b32 0x70411d801f0976 0x53c032800702fe 0x1ca00fc0330056) (w 0x2922011cadd164a 0xb416288b9021a 0x154083402b88f6 0x3aa019c2cf005b))) (q (q (w 0x11e3ce80cd0332 0x258c2ce80330f89 0x15b400386e91102 0x6b40b2828680cb) (w 0x190438b806d812e 0x17c36a807480df 0x1ecc3e38b3d0e2e 0xfec4808b05005a)) (q (w 0x16742cc8499059e 0x22044b188bb000e 0x1bcc4e089ef0dd2 0x11202fc6eb110e) (w 0x16640588499058e 0x150c02f87e71102 0x17e374848d003e 0x1c608d8b110291)))) (q (q (q (w 0x220402f859d059e 0x17e2b680650dd2 0x1963ed89c30fb1 0x1f9411883c300dd) (w 0x126405888fb110e 0x22042cc851512f2 0x1bac2ce82cf007e 0x1bcc4e086e91102)) (q (w 0x12640368640807f 0x1be15f81b680db 0xf0c08b871700d9 0x1bac44387e7148e) (w 0x1ac37989c111f6 0x1944ff803f0ff2 0x17c003801f0a86 0x167201fc6e91102))) (q (q (w 0x220402f89ff00c6 0xfe2b6803f0dd2 0x1c3ec802d0f89 0x25e44b1859d059e) (w 0x177202fc6e91102 0xacc031c6f31382 0x129428a867300be 0x1bac31f801f0a86)) (q (w 0x17e37488810b32 0x1f6c1e283750769 0x7c2a1800700be 0x1ba4440803f0932) (w 0x11c4519403f8ada 0x19da02fc63f07b6 0xd541dc80ab0c02 0x1ae236809300cb))))) (q (q (q (q (w 0x1b60b281ff1281 0x1ce145807d15f1 0xb4167812700d9 0x176437588870526) (w 0x1543d8402d8dea 0x221c38b873d005a 0x38a016c7e10dd6 0x49c15f807506c2)) (q (w 0x221c39e8013039e 0x1ba447d86f11086 0x1ffc4a786f50bb2 0xdca009c6eb1176) (w 0x5640ef85130cda 0x14a036c32704ae 0x8a40d081ad0e3e 0x954129806d1306))) (q (q (w 0x210c35d88871176 0x45c37586410de2 0x1ec2029c6e911f6 0x4c0c8827b00e6) (w 0x1bac443801f0046 0x1ba447d87ff022e 0x4e3e980070fc2 0x22ec27289310909)) (q (w 0x1b637a85d90dd6 0x96c05a82fd0891 0xb141458b5515f2 0x1f0c38f81d080e7) (w 0xb43e982530136 0x1fb4320897f012e 0x27044f7873d0666 0x22ec3f088050de6)))) (q (q (q (w 0x27f43d8402d8dd6 0x1c01f802d1396 0x304009402d803e 0x1c7c03782dc8027) (w 0x4c3d880730f86 0x225439e801f0526 0x1bd42ec86f11086 0x253c37989c113de)) (q (w 0x23ec08b86eb1176 0xc9c4bf80970dd2 0x1ffc00387e10676 0x57c03681d08027) (w 0x4c3e9805301e2 0x1fb4320897f012e 0x27bc374873d0666 0x1f843ff86f31382))) (q (q (w 0x522009c6eb000e 0x11e02380538092 0x1bc442189cb0f62 0x201401687ff0026) (w 0xf44f34013807e 0x286c1888323096a 0x11c19987ed01da 0x1ec404d80ef0ffe)) (q (w 0x7c13a819104f6 0x210c37580070fc2 0xb637488fb0de2 0x11b2009c03f0026) (w 0x27bc493842b00ca 0xf6c04983c50a86 0x4c1e2804b0c82 0x1bcc443863f1382))))))) (q (q (q (q (q (q (w 0x1f84402801f0dd6 0x4e2b68007007e 0x258c2ce80330259 0x1540f282a48067) (w 0x2f419188d1094e 0x1c0c47e89f31436 0x1c0bf801f0066 0x130a01fc1a70232)) (q (w 0x81c14c815d0a2a 0x222c13a824f12be 0x554068821d04de 0x27f423c8149026e) (w 0x1c5c4f7811b00e2 0x187c35d89c10bb2 0x1c1c384812d1036 0x11ec38187010e0a))) (q (q (w 0x8ec2a180330056 0x74c01f811902fe 0x4c00f8007001e 0x129c19a84a28057) (w 0xb24175868706e2 0x69c00f811b00e2 0x1c0bf802b0786 0x5e40dd402b8026)) (q (w 0x286c26184c1064e 0x206c47e86bb0e2e 0x281c04b87030e02 0x69c040875f12f2) (w 0x1342cd403f8476 0x4d2026c1190b3e 0xf641ed805d03f2 0xaba032c32105fa)))) (q (q (q (w 0x4c4096406d858a 0x19414782c900da 0x5e40eb881b0556 0xd44381861f0986) (w 0x13438086bb0982 0x140bf814f007e 0x74c003800f0056 0x43a032c0130232)) (q (w 0x554140804900fa 0x1aec260835100ca 0x1c0c380881b0c3e 0x1401f8023009a) (w 0x3c0e9802b029e 0x4c08c817f003e 0x270406a4023800e 0x159c040804d0e0e))) (q (q (w 0x140a7817f0046 0x4640e980070056 0x524514403f8026 0x159c040803f0092) (w 0x53c08c802302fe 0x4c00381d30056 0x10ac493806a8047 0x18fc4e0871707b6)) (q (w 0x1c1c15b881b0c3e 0x150c01987030e02 0x5fc1e28119003e 0x76c020402b800e) (w 0x11b418a803102f2 0xf641d384c314d6 0x206c35d89c10e2e 0x1c0438382b70132))))) (q (q (q (q (w 0x25e412380150e06 0x74c11d814f000a 0x3c2a1802b078a 0x8c08c81d3003e) (w 0x16009800702fe 0x4e1e2888700bd 0x1a6437589c708dd 0x8bc24c86170026)) (q (w 0xaf417b40138b3a 0xc84079401582c6 0x7ac004805d05c6 0xb0c15882b505be) (w 0xbf4008402383de 0x7da008c1150046 0xae276802380ce 0x192c5bd403185fa))) (q (q (w 0xa7411280750dce 0x17ec2b886eb110e 0xbf402e81f901c6 0x8cc00d40338642) (w 0x2bdc55e847f0396 0x7dc011805b03f6 0x223427e847d0066 0x8e00884ed11da)) (q (w 0x27044f78b9d0065 0x72a01fc56d0de6 0x11f457b847f0036 0x6e0fb81fb00b6) (w 0xb5c16789ef0045 0x2704374888105b2 0x11dc3e5856d0de6 0x6a2011c2d50022)))) (q (q (q (w 0x2cf40768041877e 0x3bc02382fd03f6 0x9e413d87b30f42 0x1bc4421802304ea) (w 0x11dc3e5856d0dd6 0x4416a87c509da 0x7c0028007120e 0x106402084828047)) (q (w 0x150c0fb836f03f6 0x10639e84ed0976 0x11c12e85d50fd9 0x162c49387b10502) (w 0x1f4c00a81cf0082 0x221c45d87ff0022 0x270437888430dd6 0x15b437a85d90de6))) (q (q (w 0x15b200ac02f0fc2 0x2af2016c023005a 0x4400d8af70466 0x13b40fb81fb00b6) (w 0x11ac0a980288037 0x7dc01581fb0036 0xe54247401b89da 0x6c01f803308da)) (q (w 0xb3c16982d113de 0x11dc3ff802d002a 0x210c00f80110fa6 0x15b437989c10de2) (w 0x8c00387e1000a 0x214140821e802b 0x249c02e81550b82 0x13b400181f70642)))))) (q (q (q (q (q (w 0x1c0c47e800702fe 0xb542ce87071382 0x1423b8011025a 0xe00a8119003e) (w 0x3d200dc0db0185 0xcdc1fc825504a6 0x8ec0d382650786 0x1c0c47e814f02fe)) (q (w 0xc402980238b3a 0xae44af81c702aa 0x176400182fd0b2a 0x13b4003859d0e12) (w 0x464008812d05aa 0x5400f800508ee 0x11cc0b280228057 0x433b83b909de))) (q (q (w 0x281c12a8253064e 0x69c13283c3066e 0x1c0c0a7817f0476 0xb542ce87071382) (w 0x25a40f3826c8047 0x8c03380290292 0x1641b782fd03f6 0x11dc01582750006)) (q (w 0x4642768543000e 0x7c0028011025a 0x258c0094003802a 0x15243d14011876a) (w 0x227407e896b1206 0x16744b182cf0f8a 0x1ba444086eb0c7e 0x541e28010802b)))) (q (q (q (w 0x15c437488810932 0x1425d8543000e 0x15b2008c003003e 0xe6404e4015802a) (w 0x166400982ef008a 0xf1424c859d0162 0xc0422b84708027 0x10ac5198a6b08da)) (q (w 0x270422e83db07b2 0x1c04383881b0c7e 0x273c1e280130e06 0x7c2a18007002a) (w 0x4400180050976 0xa0413f80b88023 0x2bcc05182c504ba 0x1c00880030fc2))) (q (q (w 0xd6c04883188027 0x10ac519846d0722 0xc5400987d301e2 0x1cf400284bb0e2e) (w 0x270431f86e915e6 0x1bac44383d90de6 0x443f083c50ae2 0x1fb2009c003000e)) (q (w 0xf425a80cf0222 0x64413d87b10ada 0x1c00887e10026 0x552008c003003e) (w 0xf6c49380a3075a 0xb1400686790d2e 0x440bf83c50232 0x19c2006c003000e))))) (q (q (q (q (w 0xe441ad80ab0c02 0x10ac49383150122 0xf6c1ec87171466 0xadc40d863f1382) (w 0xe7438187010e0e 0x12ec006812d12c6 0x5fc1e28119000a 0xe00180070022)) (q (w 0x1606b8a6b01c9 0x41a006c2ab0269 0x1c16282e1003a 0x45c940118006) (w 0x9540cf835306ae 0x1c840128a7301e2 0x1bac45d892f0dd2 0x1ddc03b40018ada))) (q (q (w 0x13fc4bb88310112 0x419980210fb2 0x22ec31f89d91086 0x1f142b686eb0de2) (w 0x165c39087db0fba 0x17da000c03b004a 0x8dc00281730126 0x163e78485045a)) (q (w 0x77c261850500c5 0x66c0df86730202 0x29ac0cf835706aa 0xec00280f104aa) (w 0x276435d88bb0dd2 0x12c37989c10de2 0x1bac320888710c2 0x42b68025078a)))) (q (q (q (w 0x98415c835e800b 0x28c3a185bf1616 0x1bd42ec8005046e 0xec01280010ada) (w 0x29ac1ab801a8003 0x270421582550e26 0x18fc32088fb01e2 0x25ac37586e90de6)) (q (w 0x1f6c3e287d50ada 0x20c19980250e42 0x1600380030b2e 0x15b409c8a5d00fd) (w 0x9c3d080138502 0x12545d487c712d6 0x20c19985b715ba 0x5600380030b2e))) (q (q (w 0x88c055827b05e9 0x139411c81010bfe 0xa6c1aa81bf039a 0x3a418a81230206) (w 0x10b4215815104aa 0x12c43083d907b6 0x18fc32080f10bb2 0x1bac37486f5110e)) (q (w 0xccc01280150ada 0xc00385970106 0x1c0018001000a 0x9c00940158022) (w 0x543f3896b0f56 0x20c19984951752 0x16dc56e80050b2e 0x4400380030002)))))))) (q (q (q (q (w 0xedc18184e08003 0x240c236842b020a 0xccc3ea80f1134a 0x160b788fb0e42) (w 0x2084250896b0f45 0x132c23b80350b12 0x1bcc31f89c1000a 0x1f142b686eb0dd2)) (q (w 0x942cb80070fba 0xc00080af0976 0x56c03f40058022 0x27043f4804308de) (w 0x36411040138de6 0x1f944d2871308da 0x56c03f87a0802b 0x23ec3e3846f01b2))) (q (q (w 0xf6c37989c10dd2 0x6e1e286eb110e 0x6fc24f89ef009d 0x5420b864104aa) (w 0x12c47d863f14d6 0xf6418a83db10c2 0xf14078816f110e 0x10d423b80130036)) (q (w 0x1ba437889d90022 0x15b437586f31382 0x941e28001015e 0xe2009c0050006) (w 0x124c1bc8a9f023e 0x97413084a104fe 0x16242c384f51042 0x4c2658477006a)))) (q (q (q (w 0x1bac44383db0146 0x9400283c50ada 0x600880030002 0x184172845b0011) (w 0xf6c4448484800b 0x1a6a004c0a3030e 0x249c05283070372 0xc541e284030a46)) (q (w 0x552009c3c500f2 0xf14073801300aa 0x93c005802502fe 0x1c23b81d3047a) (w 0x4008812d0006 0x27bc06b80508017 0xca434b86cf14d6 0x13fc07389d306ce))) (q (q (w 0x941e2823b0382 0x8d200ac1d3001e 0xefc2ae852d011e 0x2b7409c83451172) (w 0x1c2db8495096a 0x6e13f8003004a 0x1c4c08b84e90031 0x23f405389d901e2)) (w 0x1a6c34c869d0d2e 0xf1403c8927062e 0x198176 0x0))))))
set_option maxRecDepth 65536 in
private def yy_delta2 : List (Nat × Nat) := [(0,121),(1,254),(2,0x4001fe0f107602c015c099),(3,213),(4,0xa504a81b00aa052),(5,231),(6,0xaa01540a40450160088032015),(7,15704457325),(8,187),(9,0x1b00b605502600ec052019),(10,0x7f83c01d4078033815c0aa03b),(11,0x16003880b8058004),(12,0x38819c0b605702a80ec032004),(13,16174989481),(16,17114652887),(18,2089050),(26,0xff07603ac1cc0d7),(27,0xe204e02600c4042004),(43,17114521709),(52,17114521753),(65,17114734807),(67,0x1c409c04c0188078038004),(83,0x1a102d81540a404c02100ec058004),(87,17114734827),(93,56630687998019),(100,0xd0867430a0b802a8148076004),(115,58829577011277),(119,13691592857),(132,0xab016c0ae013),(137,0x3b01d60ca05d02b815806f),(149,0x1560aa02e01520a004c816c0ae055),(150,12483231802),(167,15436021862),(170,10201530392),(183,23623245903),(191,14228062292),(211,14362280022),(224,16107110512),(233,15704457322),(238,0x34219d03701b00d605b02900ec038004),(257,0x16a03701b00d605b01d8078038004),(264,0x1c40a202e0160078038004),(285,983045),(294,97318457409704),(295,11275272232),(296,12617851044),(328,0x5900d804c02100a4038012),(341,0x15402a814803a019),(342,0x18902600f4076004),(349,0xe205101f80f4076004),(383,0x18403881b4038004),(538,0x7f83ac1ac0af),(591,0x18803881bc0ce01e),(592,12617752729),(603,0xad05280d405b0290138098042),(613,0x8003fc1d60d7),(710,0xf10768374170099),(756,0x34803c0100074034014),(775,3449189),(799,3416411),(801,3219787),(820,3187019),(855,2924865),(874,0xb201b005a029),(903,27985281092),(935,0x14003880f0052019),(941,0x1c40dc06c01e00e0060020),(1037,3449173),(1040,15906726044),(1150,3449175),(1211,0x17003881b80d8029),(1271,2883613),(1289,0x15a02d814807601d),(1318,0xd001b80ce026),(1333,2883615),(1390,17181843676),(1426,17181843629),(1444,0x1b103880f8052019),(1492,0x8003fc1e20af),(1509,0x16b03881b80d8030),(1526,0x18400e006002a012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready2 : fits4 (runProg 6 (evenMask 217) (yy_bank1,get4 yy_bank1 0) yy_prog2).1 yy_delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def yy_bank2 : Store4 := carry4 6 yy_s2102980 yy_delta2
set_option maxRecDepth 65536 in
private def yy_prog3 : Prog := (q (q (q (q (q (w 0x7640d88fd0255 0x10ac2a583510225 0xdc00e86910da6 0x8ec237816f02b6) (w 0x94003817f078a 0x284c5f6401f8006 0x18fc06483db0212 0x1a6434b881b11fa)) (q (w 0x12da011c3c50d36 0xbfc00e86690d22 0x11bc0b7801f02b6 0xdbc279802313de) (w 0x640aa80ef00b6 0x70400a84bb086a 0xf1411d827f0036 0x53c05d8011025a))) (q (q (w 0x69c00180250016 0x6e000800702fe 0x554140858d0009 0x4c56e8b25049a) (w 0x5407385b71752 0x5fc1e2800f03a6 0xc0d38025000e 0x6c1278011025a)) (q (w 0x16000800b029e 0x25dc1ad8643093d 0x3e34886d30856 0x183c47e81090521) (w 0x674526400f801e 0x13a42a28017014e 0x27bc0b783b7001e 0xa040118a6b08da)))) (q (q (q (w 0x2bc0e0801902aa 0x6c12780050976 0x4b4005814f0176 0x69c1e2823b0022) (w 0x94003800102fe 0x2412840058006 0x2f2a004c27f04ba 0x17a2005c203010e)) (q (w 0x3fc15580a91036 0x5bc005400f878a 0x77434b400b94d6 0x2e1e2800b0d32) (w 0xaf4007806902a9 0x13fc073800b02c6 0xf140e0823b03a6 0x1d3a005c025029e))) (q (q (w 0x84415686d50d5e 0x3e1db850b093e 0x1d6c36d82bb1691 0x29ac23a800f12ee) (w 0x3e13b824b02ca 0x12141ed81890019 0x183c40d870f0daa 0x93c007869b0d32)) (q (w 0x484250800902aa 0x132c01a88210b12 0x7040a7812d0016 0x20c01080570022) (w 0x40bf83c50476 0x140018025000e 0x0 0x0))))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem yy_ready3 : (runProg 6 (evenMask 217) (yy_bank2,get4 yy_bank2 0) yy_prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  intro h27 h32 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h91 h100 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  let occ := fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else n-129=(z 0).2.val ∨ n-129=(z 51).2.val
  by_cases h126 : occ 126
  · have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
    have u62 := (R u126 Z3158 126)
    have good : Claims4 f yy_s2102980 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4158,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1073 6),Z2203,Z3420⟩,⟨(R u7 (R u6 Z318 6) 7),(R u91 (R u90 Z1404 90) 91),(R (R u113 Z2537 113) u114 114),Z3713⟩,⟨Z593,(R u1 Z1647 1),Z2808,Z3882⟩,⟨(R u65 Z830 65),(R u70 Z1944 70),(R (R Z3100 u122 122) u123 123),Z3993⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1116 7),Z2265,Z3460⟩,⟨(R (R Z417 u89 89) u105 105),Z1445,Z2639,Z3763⟩,⟨Z633,(R Z1744 u114 114),Z2834,Z3917⟩,⟨(R Z919 u27 27),(R u71 Z1993 71),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4018⟩⟩,⟨⟨(R u6 Z255 6),Z1163,(R (R Z2327 u105 105) u125 125),Z3559⟩,⟨Z481,(R u90 Z1512 90),(R (R Z2721 u49 49) u61 61),Z3808⟩,⟨(R u7 Z691 7),(R u100 Z1834 100),Z2858,Z3939⟩,⟨(R Z976 u52 52),(R Z2061 u112 112),Z3318,Z4045⟩⟩,⟨⟨(R u7 Z286 7),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2427,Z3642⟩,⟨(R Z551 u44 44),(R u91 Z1573 91),Z2757,Z3837⟩,⟨(R u48 Z752 48),Z1886,Z2909,Z3967⟩,⟨Z1022,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3353,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4164,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),(R (R Z2219 u105 105) u123 123),Z3430⟩,⟨(R u71 (R u70 Z344 70) 71),(R u91 Z1411 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3721⟩,⟨(R Z602 u5 5),(R u113 (R u65 Z1676 65) 113),Z2812,Z3886⟩,⟨(R u50 Z849 50),(R u70 Z1950 70),(R u126 Z3199 126),Z3998⟩⟩,⟨⟨Z88,(R u7 Z1129 7),Z2294,Z3495⟩,⟨Z434,Z1456,Z2680,Z3778⟩,⟨(R u6 Z647 6),Z1763,Z2838,Z3921⟩,⟨Z931,(R u71 Z2002 71),Z3247,Z4026⟩⟩,⟨⟨(R u6 Z261 6),(R u32 Z1178 32),Z2362,Z3611⟩,⟨Z504,(R u126 Z1517 126),(R (R Z2726 u49 49) u61 61),Z3823⟩,⟨(R u7 Z703 7),(R u100 Z1848 100),(R (R Z2880 u52 52) u64 64),Z3943⟩,⟨Z986,(R u57 Z2074 57),Z3323,Z4081⟩⟩,⟨⟨(R u71 Z302 71),(R u91 Z1365 91),(R Z2432 u112 112),Z3661⟩,⟨Z556,(R u91 Z1579 91),(R u50 Z2766 50),Z3858⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1900 u69 69),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3971⟩,⟨Z1035,Z2161,Z3376,Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u70 Z1097 70),(R u100 Z2251 100),Z3436⟩,⟨(R u1 Z373 1),Z1421,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3737⟩,⟨Z619,Z1693,Z2818,Z3901⟩,⟨(R u90 Z873 90),(R u7 Z1962 7),(R u126 (R (R Z3206 u122 122) u125 125) 126),Z4006⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1146 71),(R (R Z2301 u46 46) u61 61),Z3509⟩,⟨(R u90 Z453 90),(R (R Z1477 u89 89) u125 125),(R u100 Z2690 100),Z3784⟩,⟨(R u70 Z667 70),(R u100 Z1777 100),Z2843,Z3929⟩,⟨(R u91 Z942 91),Z2011,(R (R Z3260 u123 123) u125 125),Z4031⟩⟩,⟨⟨(R u70 Z271 70),(R Z1215 u96 96),(R u126 Z2374 126),Z3616⟩,⟨(R u91 Z516 91),(R u32 Z1536 32),(R u113 Z2733 113),Z3827⟩,⟨(R u71 Z726 71),Z1852,(R (R Z2885 u52 52) u64 64),Z3951⟩,⟨Z1001,(R u57 Z2081 57),Z3331,Z4087⟩⟩,⟨⟨(R u71 Z310 71),(R (R u91 Z1373 91) u123 123),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3670⟩,⟨Z569,(R u32 Z1595 32),Z2783,Z3862⟩,⟨(R u1 Z798 1),(R u6 Z1912 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3977⟩,⟨Z1048,(R (R Z2168 u105 105) u122 122),Z3384,Z4135⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1103 70),(R u100 Z2258 100),Z3445⟩,⟨(R u1 Z385 1),Z1433,(R u113 Z2623 113),Z3759⟩,⟨(R Z628 u69 69),(R Z1715 u36 36),Z2823,Z3905⟩,⟨Z898,(R u7 Z1974 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4010⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),Z2317,Z3521⟩,⟨(R u90 Z466 90),Z1481,(R Z2695 u114 114),Z3801⟩,⟨(R u70 Z677 70),Z1789,Z2850,Z3933⟩,⟨Z963,(R Z2034 u36 36),Z3295,Z4039⟩⟩,⟨⟨(R u70 Z278 70),(R u90 Z1307 90),Z2421,Z3620⟩,⟨Z528,(R u32 Z1544 32),(R u113 Z2745 113),Z3831⟩,⟨(R u71 Z732 71),(R Z1874 u5 5),Z2899,Z3959⟩,⟨Z1006,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3339,Z4117⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1393 32),(R u121 (R u113 Z2528 113) 121),Z3707⟩,⟨Z578,(R (R u32 Z1611 32) u64 64),(R u126 Z2794 126),Z3868⟩,⟨(R u1 Z809 1),(R u70 Z1935 70),Z3096,Z3981⟩,⟨Z1057,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3390,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4159,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1074 6),Z2205,Z3422⟩,⟨(R u7 (R u6 Z319 6) 7),(R u91 (R u90 Z1405 90) 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3716⟩,⟨Z596,(R u1 Z1653 1),Z2809,Z3883⟩,⟨(R u113 (R u65 Z834 65) 113),(R u70 Z1946 70),(R (R Z3101 u122 122) u123 123),Z3994⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1120 7),(R u100 Z2269 100),Z3467⟩,⟨Z421,(R Z1451 u61 61),(R Z2645 u123 123),Z3764⟩,⟨(R u6 Z638 6),Z1746,Z2835,Z3918⟩,⟨(R Z924 u27 27),(R u71 Z1997 71),(R (R (R Z3237 u47 47) u59 59) u61 61),Z4021⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1168 32),(R (R Z2328 u105 105) u125 125),Z3591⟩,⟨(R Z495 u27 27),(R u90 Z1513 90),(R (R Z2722 u49 49) u61 61),Z3816⟩,⟨(R u7 Z694 7),(R u100 Z1839 100),Z2859,Z3940⟩,⟨(R Z977 u52 52),(R u57 Z2067 57),Z3319,Z4047⟩⟩,⟨⟨(R u7 Z287 7),(R (R u90 Z1321 90) u122 122),(R Z2429 u112 112),Z3644⟩,⟨(R Z552 u44 44),Z1575,(R u50 Z2759 50),Z3839⟩,⟨(R u48 (R u32 Z755 32) 48),Z1889,Z2910,Z3968⟩,⟨(R Z1025 u5 5),Z2154,Z3372,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4166,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),(R (R Z2220 u105 105) u123 123),Z3432⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1415 90),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3722⟩,⟨Z613,(R u65 Z1679 65),Z2813,Z3896⟩,⟨(R u50 Z858 50),(R u70 Z1951 70),(R u126 Z3200 126),Z4003⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1130 7),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3496⟩,⟨(R Z442 u26 26),Z1457,(R u100 Z2681 100),Z3780⟩,⟨(R u6 Z650 6),(R Z1768 u36 36),Z2839,Z3922⟩,⟨(R u91 Z933 91),(R u71 Z2003 71),Z3257,Z4027⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1181 32),(R u126 Z2363 126),Z3613⟩,⟨(R u91 Z506 91),(R u126 (R u90 Z1525 90) 126),(R u113 Z2727 113),Z3824⟩,⟨(R Z709 u47 47),(R u100 Z1849 100),(R (R Z2881 u52 52) u64 64),Z3944⟩,⟨Z998,(R u57 Z2076 57),Z3325,Z4084⟩⟩,⟨⟨(R u71 Z303 71),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2433 u112 112),Z3663⟩,⟨Z557,(R Z1584 u96 96),(R Z2777 u62 62),Z3859⟩,⟨(R (R Z791 u96 96) u112 112),(R Z1901 u69 69),Z3052,Z3972⟩,⟨Z1039,(R (R Z2164 u105 105) u122 122),Z3378,Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u70 Z1099 70),Z2252,Z3437⟩,⟨(R u1 Z376 1),Z1428,(R (R Z2617 u49 49) u52 52),Z3739⟩,⟨Z622,Z1698,Z2819,Z3902⟩,⟨(R u90 Z876 90),(R u7 Z1965 7),(R u126 (R (R Z3207 u122 122) u125 125) 126),Z4007⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1148 71),(R (R Z2302 u47 47) u61 61),Z3510⟩,⟨(R u90 Z457 90),(R Z1478 u125 125),Z2691,Z3786⟩,⟨(R u70 Z668 70),(R u100 Z1778 100),Z2846,Z3930⟩,⟨Z947,(R u48 Z2013 48),(R (R Z3263 u123 123) u125 125),Z4034⟩⟩,⟨⟨(R u70 Z272 70),(R u57 Z1234 57),(R Z2377 u112 112),Z3617⟩,⟨(R u91 Z519 91),(R u32 Z1537 32),Z2736,Z3828⟩,⟨(R u71 Z727 71),Z1860,Z2887,Z3952⟩,⟨Z1002,(R u57 Z2083 57),Z3333,Z4089⟩⟩,⟨⟨(R u71 Z311 71),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3689⟩,⟨Z574,(R u32 Z1608 32),(R u126 Z2787 126),Z3863⟩,⟨(R u1 Z800 1),(R u6 Z1915 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3978⟩,⟨(R Z1051 u69 69),(R Z2169 u122 122),Z3385,Z4136⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1105,Z2259,Z3446⟩,⟨(R u65 Z396 65),Z1434,(R u113 Z2624 113),Z3760⟩,⟨(R Z630 u69 69),(R u100 Z1721 100),Z2824,Z3906⟩,⟨Z902,(R u7 Z1977 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4013⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1155 71),(R (R Z2323 u105 105) u125 125),Z3531⟩,⟨Z469,(R u32 Z1483 32),Z2700,Z3803⟩,⟨(R u70 Z679 70),Z1798,Z2855,Z3934⟩,⟨(R Z973 u52 52),(R u100 Z2038 100),(R u126 Z3301 126),Z4042⟩⟩,⟨⟨(R u70 Z279 70),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2422,Z3632⟩,⟨Z532,(R Z1560 u27 27),(R Z2750 u125 125),Z3832⟩,⟨Z739,(R Z1875 u5 5),Z2902,Z3960⟩,⟨Z1008,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3341,Z4118⟩⟩,⟨⟨Z315,(R u32 Z1394 32),(R u121 (R u113 Z2529 113) 121),Z3708⟩,⟨Z579,(R (R u32 Z1612 32) u64 64),(R Z2802 u114 114),Z3875⟩,⟨(R u65 Z821 65),(R u70 Z1938 70),Z3097,Z3982⟩,⟨(R u6 Z1060 6),(R (R Z2194 u44 44) u59 59),Z3412,Z4154⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4161,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1077 6),Z2214,Z3424⟩,⟨(R u71 (R u70 Z342 70) 71),(R u91 Z1409 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3718⟩,⟨Z599,(R u65 Z1670 65),Z2810,Z3884⟩,⟨(R u113 (R u65 Z837 65) 113),(R u70 Z1947 70),(R (R Z3102 u122 122) u123 123),Z3995⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1122 7),(R Z2272 u112 112),Z3488⟩,⟨Z425,(R Z1452 u61 61),Z2678,Z3775⟩,⟨(R u6 Z641 6),Z1758,Z2836,Z3919⟩,⟨(R u91 Z926 91),(R u71 Z1999 71),Z3245,Z4022⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1172 32),Z2360,Z3602⟩,⟨(R Z500 u27 27),(R u126 (R u90 Z1514 90) 126),(R Z2724 u61 61),Z3817⟩,⟨(R u7 Z697 7),(R u100 Z1846 100),Z2862,Z3941⟩,⟨Z980,(R u57 Z2070 57),Z3320,Z4079⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u91 Z1353 91),(R Z2430 u112 112),Z3645⟩,⟨(R Z553 u44 44),Z1576,(R u50 Z2760 50),Z3840⟩,⟨(R u48 (R u32 Z758 32) 48),Z1892,Z2911,Z3969⟩,⟨Z1032,Z2156,Z3373,Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u70 Z1093 70),(R Z2221 u123 123),Z3433⟩,⟨Z368,(R u90 Z1416 90),Z2594,Z3733⟩,⟨Z616,(R u113 (R u65 Z1682 65) 113),Z2814,Z3897⟩,⟨(R Z866 u26 26),Z1952,(R u126 Z3204 126),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1132,(R (R (R Z2299 u46 46) u47 47) u61 61),Z3500⟩,⟨(R u90 Z450 90),Z1462,Z2682,Z3782⟩,⟨(R Z656 u46 46),(R Z1769 u36 36),Z2840,Z3927⟩,⟨(R u91 Z935 91),(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125),Z4028⟩⟩,⟨⟨(R u6 Z263 6),(R Z1210 u96 96),(R u126 Z2365 126),Z3614⟩,⟨(R u91 Z510 91),(R u126 (R u90 Z1526 90) 126),Z2729,Z3825⟩,⟨(R u71 Z721 71),(R u100 Z1850 100),(R Z2883 u64 64),Z3945⟩,⟨Z999,(R u57 Z2078 57),Z3327,Z4085⟩⟩,⟨⟨(R u71 Z308 71),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3665⟩,⟨Z561,(R u32 Z1590 32),(R u126 Z2781 126),Z3860⟩,⟨Z792,(R Z1903 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3973⟩,⟨Z1041,(R (R Z2166 u105 105) u122 122),Z3380,Z4131⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u70 Z1100 70),Z2253,Z3441⟩,⟨(R u1 Z379 1),Z1430,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3756⟩,⟨Z625,(R u50 Z1701 50),Z2820,Z3903⟩,⟨(R u90 Z882 90),(R u7 Z1968 7),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4008⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1150 71),Z2304,Z3512⟩,⟨(R u90 Z459 90),(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3787⟩,⟨(R u70 Z670 70),(R u100 Z1780 100),Z2847,Z3931⟩,⟨Z951,(R u48 Z2019 48),(R u126 Z3291 126),Z4037⟩⟩,⟨⟨(R u70 Z273 70),(R u57 Z1235 57),Z2419,Z3618⟩,⟨Z522,(R u32 Z1538 32),(R u113 Z2738 113),Z3829⟩,⟨(R u71 Z729 71),Z1866,Z2890,Z3957⟩,⟨Z1003,Z2117,Z3335,Z4113⟩⟩,⟨⟨(R u71 Z312 71),Z1375,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3690⟩,⟨Z575,(R (R u32 Z1609 32) u64 64),(R u126 Z2788 126),Z3864⟩,⟨(R u1 Z804 1),(R u6 Z1918 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3979⟩,⟨(R Z1053 u69 69),Z2170,Z3386,Z4137⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1110,(R u100 Z2263 100),Z3454⟩,⟨(R u65 Z399 65),Z1439,(R u113 Z2632 113),Z3761⟩,⟨(R Z631 u69 69),Z1724,Z2829,Z3911⟩,⟨Z905,(R u71 Z1988 71),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1156 71),(R (R Z2325 u105 105) u125 125),Z3539⟩,⟨Z474,(R u32 Z1484 32),Z2703,Z3805⟩,⟨Z682,(R u100 Z1828 100),Z2856,Z3937⟩,⟨(R Z974 u52 52),(R u100 Z2043 100),(R (R Z3315 u96 96) u112 112),Z4043⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2424,Z3639⟩,⟨Z533,(R u91 Z1571 91),Z2753,Z3833⟩,⟨(R u48 Z746 48),Z1880,Z2906,Z3961⟩,⟨Z1013,(R (R Z2141 u44 44) u58 58),Z3351,Z4119⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1395,(R u121 (R u113 Z2531 113) 121),Z3710⟩,⟨Z580,(R (R u32 Z1613 32) u64 64),Z2806,Z3880⟩,⟨(R u65 Z824 65),(R u70 Z1940 70),Z3098,Z3987⟩,⟨(R u6 Z1069 6),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3413,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4162,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1079,(R (R Z2217 u105 105) u123 123),Z3427⟩,⟨(R u71 (R u70 Z343 70) 71),(R u91 Z1410 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3719⟩,⟨(R Z601 u5 5),(R u65 Z1673 65),Z2811,Z3885⟩,⟨Z845,(R u70 Z1949 70),(R u126 Z3198 126),Z3996⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1127 7),Z2276,Z3489⟩,⟨Z428,(R Z1454 u61 61),(R u100 Z2679 100),Z3776⟩,⟨(R u6 Z644 6),Z1760,Z2837,Z3920⟩,⟨(R u91 Z929 91),(R u71 Z2000 71),Z3246,Z4023⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1174 32),(R u126 Z2361 126),Z3610⟩,⟨(R u91 Z503 91),(R u126 Z1516 126),(R (R Z2725 u49 49) u61 61),Z3821⟩,⟨(R u7 Z700 7),(R u100 Z1847 100),Z2869,Z3942⟩,⟨Z981,(R u57 Z2072 57),Z3321,Z4080⟩⟩,⟨⟨(R u71 Z301 71),(R u91 Z1354 91),(R Z2431 u112 112),Z3651⟩,⟨Z555,(R u91 Z1578 91),(R u50 Z2765 50),Z3854⟩,⟨(R (R Z789 u96 96) u112 112),Z1895,(R u57 Z2928 57),Z3970⟩,⟨Z1034,Z2158,Z3375,Z4127⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u70 Z1095 70),(R (R Z2222 u105 105) u123 123),Z3434⟩,⟨(R u1 Z370 1),(R u90 Z1417 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3735⟩,⟨Z618,(R u113 (R u65 Z1685 65) 113),Z2817,Z3900⟩,⟨Z872,Z1958,(R u126 (R (R Z3205 u122 122) u125 125) 126),Z4005⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3501⟩,⟨Z451,(R (R Z1476 u89 89) u125 125),(R u100 Z2683 100),Z3783⟩,⟨(R u70 Z664 70),(R u100 Z1774 100),Z2841,Z3928⟩,⟨(R u91 Z939 91),Z2005,(R (R Z3259 u123 123) u125 125),Z4029⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1213 u96 96),(R u126 Z2372 126),Z3615⟩,⟨(R u91 Z512 91),Z1534,(R u113 Z2732 113),Z3826⟩,⟨(R u71 Z723 71),(R u100 Z1851 100),(R (R Z2884 u52 52) u64 64),Z3946⟩,⟨Z1000,(R u57 Z2080 57),Z3328,Z4086⟩⟩,⟨⟨(R u71 Z309 71),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3666⟩,⟨Z567,(R u32 Z1593 32),Z2782,Z3861⟩,⟨(R u1 Z795 1),Z1905,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3974⟩,⟨Z1045,(R (R Z2167 u105 105) u122 122),Z3382,Z4134⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1102 70),(R u100 Z2257 100),Z3443⟩,⟨(R u1 Z382 1),Z1431,(R (R Z2620 u49 49) u59 59),Z3758⟩,⟨(R Z627 u69 69),(R u50 Z1710 50),Z2821,Z3904⟩,⟨(R Z894 u114 114),(R u7 Z1971 7),Z3211,Z4009⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),Z2306,Z3517⟩,⟨(R u90 Z463 90),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3789⟩,⟨(R u70 Z676 70),Z1786,Z2849,Z3932⟩,⟨Z952,(R u48 Z2025 48),(R u126 Z3292 126),Z4038⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z1237 u26 26) u27 27),Z2420,Z3619⟩,⟨Z527,(R u32 Z1543 32),(R u113 Z2739 113),Z3830⟩,⟨(R u71 Z730 71),Z1869,Z2896,Z3958⟩,⟨Z1004,Z2126,Z3337,Z4114⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1392 32),(R u121 (R u113 Z2525 113) 121),Z3696⟩,⟨Z577,(R (R u32 Z1610 32) u64 64),(R u126 Z2793 126),Z3866⟩,⟨(R u1 Z806 1),(R u6 Z1921 6),Z3095,Z3980⟩,⟨(R Z1055 u69 69),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3388,Z4139⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1113 7),(R u100 Z2264 100),Z3456⟩,⟨(R u65 Z405 65),Z1440,(R u113 Z2636 113),Z3762⟩,⟨(R Z632 u69 69),(R u100 Z1730 100),Z2831,Z3912⟩,⟨Z911,(R u71 Z1991 71),(R (R (R Z3235 u47 47) u61 61) u64 64),Z4015⟩⟩,⟨⟨Z188,Z1158,(R Z2326 u125 125),Z3557⟩,⟨Z478,(R (R Z1506 u26 26) u62 62),Z2710,Z3806⟩,⟨Z686,(R u100 Z1833 100),Z2857,Z3938⟩,⟨(R Z975 u52 52),(R u100 Z2049 100),Z3317,Z4044⟩⟩,⟨⟨(R u7 Z285 7),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2425,Z3641⟩,⟨(R Z550 u44 44),(R u91 Z1572 91),(R u50 Z2754 50),Z3835⟩,⟨(R u48 (R u32 Z749 32) 48),Z1883,Z2908,Z3962⟩,⟨Z1019,(R (R Z2142 u46 46) u58 58),Z3352,Z4120⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 (R u90 Z1403 90) 91),(R u121 (R u113 Z2532 113) 121),Z3712⟩,⟨Z590,(R u1 Z1644 1),Z2807,Z3881⟩,⟨(R u113 (R u65 Z828 65) 113),(R u70 Z1941 70),(R (R Z3099 u122 122) u123 123),Z3988⟩,⟨(R u6 Z1071 6),Z2201,Z3417,Z4157⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f yy_bank0 := spliceBase (depth:=6) (n:=217) (p:=yy_prog0) (a:=yy_delta0) baseGood baseGood yy_ready0
    have checked1 : Good4 f yy_bank1 := spliceBase (depth:=6) (n:=217) (p:=yy_prog1) (a:=yy_delta1) baseGood checked0 yy_ready1
    have checked2 : Good4 f yy_bank2 := spliceBase (depth:=6) (n:=217) (p:=yy_prog2) (a:=yy_delta2) baseGood checked1 yy_ready2
    exact refute (finish_target 6 217 checked2 yy_prog3 yy_ready3)
  · have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
    have good : Claims4 f s2475635 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4130 u126 126),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1053 u69 69),Z2154,Z3382⟩,⟨(R u7 (R u6 Z318 6) 7),(R u91 Z1356 91),(R (R u48 (R (R (R Z2456 u44 44) u46 46) u47 47) 48) u64 64),Z3716⟩,⟨Z590,(R u32 Z1590 32),(R u50 Z2771 50),Z3882⟩,⟨(R u1 Z806 1),Z1881,Z2909,Z3981⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4162,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),Z2205,Z3441⟩,⟨(R u65 Z405 65),(R u91 Z1410 91),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3764⟩,⟨(R Z630 u69 69),(R u65 Z1679 65),Z2814,Z3917⟩,⟨Z898,(R u70 Z1938 70),(R (R Z3101 u122 122) u123 123),Z4010⟩⟩,⟨⟨(R u100 Z187 100),(R u71 Z1148 71),(R u100 Z2269 100),Z3589⟩,⟨Z478,Z1468,Z2682,Z3823⟩,⟨(R u70 Z677 70),(R u100 Z1773 100),Z2840,Z3937⟩,⟨Z962,(R u71 Z1988 71),Z3247,Z4034⟩⟩,⟨⟨(R u7 Z287 7),Z1202,Z2360,Z3645⟩,⟨Z528,Z1534,(R u113 Z2739 113),Z3860⟩,⟨(R u71 Z729 71),(R u100 Z1837 100),(R (R Z2880 u52 52) u64 64),Z3961⟩,⟨Z1002,(R u100 Z2043 100),Z3327,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4136,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u6 Z1069 6),(R (R Z2166 u105 105) u122 122),Z3388⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3722⟩,⟨(R Z602 u5 5),(R u32 Z1608 32),(R (R Z2800 u114 114) u126 126),Z3886⟩,⟨(R u113 (R u65 Z828 65) 113),Z1892,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3993⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4166,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1103 70),(R (R Z2220 u105 105) u123 123),Z3496⟩,⟨Z428,(R u90 Z1417 90),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3780⟩,⟨(R u6 Z641 6),Z1698,Z2819,Z3921⟩,⟨(R Z919 u27 27),(R u70 Z1946 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4014⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1155 71),(R (R (R Z2299 u46 46) u47 47) u61 61),Z3613⟩,⟨Z501,(R (R Z1479 u89 89) u125 125),(R u100 Z2692 100),Z3827⟩,⟨(R u7 Z688 7),(R u100 Z1780 100),Z2847,Z3941⟩,⟨(R Z976 u52 52),(R u71 Z1997 71),(R (R Z3260 u123 123) u125 125),Z4042⟩⟩,⟨⟨(R u71 Z302 71),(R u57 Z1234 57),(R (R Z2379 u112 112) u126 126),Z3665⟩,⟨(R Z551 u44 44),(R u32 Z1543 32),(R u50 Z2754 50),Z3864⟩,⟨(R u32 Z742 32),(R u100 Z1847 100),(R (R Z2885 u52 52) u64 64),Z3969⟩,⟨Z1019,(R u57 Z2070 57),Z3335,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4154,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1076 6),Z2170,Z3417⟩,⟨(R u1 Z373 1),(R u32 Z1392 32),(R u121 (R u113 Z2531 113) 121),Z3739⟩,⟨Z613,(R (R u32 Z1612 32) u64 64),Z2806,Z3901⟩,⟨Z845,Z1905,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3998⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1116 7),Z2252,Z3512⟩,⟨(R u90 Z453 90),Z1434,(R u113 Z2632 113),Z3787⟩,⟨(R Z656 u46 46),(R u100 Z1721 100),Z2830,Z3929⟩,⟨(R u91 Z933 91),Z1952,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4022⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1168 32),Z2306,Z3618⟩,⟨Z507,(R u32 Z1484 32),Z2703,Z3832⟩,⟨(R u7 Z700 7),(R u100 Z1826 100),Z2854,Z3945⟩,⟨Z988,(R u71 Z2003 71),(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z4046 u126 126)⟩⟩,⟨⟨(R u71 Z310 71),(R u90 Z1312 90),Z2421,Z3690⟩,⟨Z561,(R u91 Z1572 91),(R u50 Z2760 50),Z3874⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1851 100),Z2896,Z3973⟩,⟨Z1032,(R u57 Z2078 57),Z3352,Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1089 70),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3432⟩,⟨(R u1 Z383 1),(R u91 (R u90 Z1403 90) 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3760⟩,⟨Z622,(R u1 Z1653 1),Z2810,Z3905⟩,⟨(R u90 Z873 90),(R u6 Z1918 6),Z3097,Z4006⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1130 7),Z2259,Z3540⟩,⟨(R u90 Z463 90),(R Z1452 u61 61),(R Z2645 u123 123),Z3805⟩,⟨(R u70 Z670 70),Z1760,Z2836,Z3933⟩,⟨Z947,(R u7 Z1968 7),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64),Z4028⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1181 32),(R (R Z2325 u105 105) u125 125),Z3635⟩,⟨(R u91 Z516 91),(R Z1506 u26 26),(R (R Z2726 u49 49) u61 61),Z3840⟩,⟨(R u71 Z721 71),(R u100 Z1832 100),Z2858,Z3957⟩,⟨Z995,(R u48 Z2019 48),Z3319,Z4081⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u90 (R Z1320 u89 89) 90) u122 122),Z2427,Z3708⟩,⟨Z577,(R u91 Z1578 91),(R u50 Z2765 50),Z3878⟩,⟨Z792,Z1869,Z2902,Z3977⟩,⟨Z1041,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3375,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4131,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1057,Z2156,Z3384⟩,⟨(R u7 (R u6 Z319 6) 7),(R u91 Z1365 91),(R (R u48 (R (R (R Z2458 u44 44) u46 46) u47 47) 48) u64 64),Z3718⟩,⟨Z596,(R u32 Z1593 32),Z2777,Z3883⟩,⟨(R u1 Z809 1),Z1883,Z2910,Z3982⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4163 u126 126),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1099 70),Z2214,Z3446⟩,⟨(R (R Z417 u89 89) u105 105),(R u91 Z1411 91),Z2594,Z3775⟩,⟨Z633,(R u113 (R u65 Z1682 65) 113),Z2815,Z3918⟩,⟨Z902,(R u70 Z1940 70),(R (R Z3102 u122 122) u123 123),(R Z4011 u126 126)⟩⟩,⟨⟨Z188,(R u71 Z1150 71),(R Z2272 u112 112),Z3591⟩,⟨Z481,(R (R Z1476 u89 89) u125 125),(R u100 Z2683 100),Z3824⟩,⟨(R u70 Z679 70),(R u100 Z1774 100),Z2841,Z3938⟩,⟨Z963,(R u71 Z1991 71),Z3257,Z4037⟩⟩,⟨⟨(R u7 Z296 7),(R Z1210 u96 96),Z2362,Z3651⟩,⟨Z530,(R u32 Z1536 32),(R u113 Z2745 113),Z3861⟩,⟨(R u71 Z730 71),(R u100 Z1839 100),(R (R Z2881 u52 52) u64 64),Z3962⟩,⟨Z1003,(R u100 Z2049 100),Z3328,(R Z4088 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4137,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u6 Z1071 6),(R (R Z2167 u105 105) u122 122),Z3390⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R u91 Z1373 91) u123 123),(R u121 (R u113 Z2525 113) 121),Z3733⟩,⟨Z607,(R (R u32 Z1609 32) u64 64),(R (R Z2801 u114 114) u126 126),Z3896⟩,⟨(R u65 Z830 65),Z1895,Z3052,Z3994⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4167 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1105,(R Z2221 u123 123),Z3500⟩,⟨Z434,Z1421,(R (R Z2620 u49 49) u59 59),Z3783⟩,⟨(R u6 Z644 6),(R u50 Z1701 50),Z2823,Z3922⟩,⟨(R u91 Z926 91),(R u70 Z1949 70),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4015⟩⟩,⟨⟨(R u6 Z263 6),(R u71 Z1156 71),(R (R (R Z2300 u46 46) u47 47) u61 61),Z3615⟩,⟨(R u91 Z503 91),(R (R Z1480 u89 89) u125 125),(R u100 Z2693 100),Z3828⟩,⟨(R u7 Z691 7),Z1783,Z2849,Z3942⟩,⟨(R Z977 u52 52),(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125),Z4043⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1235 57),(R (R Z2381 u112 112) u126 126),Z3668⟩,⟨(R Z552 u44 44),(R u32 Z1544 32),Z2755,Z3866⟩,⟨(R u48 Z746 48),(R u100 Z1848 100),Z2887,Z3970⟩,⟨Z1022,(R u57 Z2072 57),Z3337,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4155,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1077 6),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3425⟩,⟨(R u1 Z376 1),(R u32 Z1393 32),(R u121 (R u113 Z2532 113) 121),Z3756⟩,⟨Z616,(R (R u32 Z1613 32) u64 64),Z2807,Z3902⟩,⟨(R u50 Z849 50),(R u6 Z1909 6),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4003⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1120 7),Z2253,Z3519⟩,⟨Z454,Z1439,(R u113 Z2633 113),Z3789⟩,⟨(R u70 Z664 70),(R u100 Z1730 100),Z2833,Z3930⟩,⟨(R u91 Z935 91),Z1958,Z3211,Z4023⟩⟩,⟨⟨(R u70 Z273 70),(R u32 Z1172 32),Z2311,Z3619⟩,⟨(R u91 Z510 91),(R u32 Z1485 32),(R (R Z2721 u49 49) u61 61),Z3833⟩,⟨(R u7 Z703 7),(R u100 Z1827 100),Z2855,Z3946⟩,⟨Z989,(R u71 Z2004 71),(R (R (R Z3316 u96 96) u112 112) u126 126),Z4047⟩⟩,⟨⟨(R u71 Z311 71),(R (R u90 (R Z1317 u89 89) 90) u122 122),Z2422,Z3692⟩,⟨Z574,(R u91 Z1573 91),Z2761,Z3875⟩,⟨(R u48 (R u32 Z758 32) 48),Z1852,Z2897,Z3974⟩,⟨Z1034,(R u57 Z2080 57),Z3353,(R Z4121 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4159,Z35,Z35⟩,(R u70 Z1091 70),(R (R Z2196 u47 47) u59 59),Z3433⟩,⟨(R u1 Z385 1),(R u91 (R u90 Z1404 90) 91),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3761⟩,⟨Z625,(R u65 Z1670 65),Z2811,Z3906⟩,⟨(R u90 Z876 90),(R u6 Z1921 6),Z3098,Z4007⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1132,(R u100 Z2263 100),Z3550⟩,⟨(R u90 Z466 90),(R Z1453 u61 61),Z2678,Z3806⟩,⟨(R u70 Z673 70),Z1763,Z2837,Z3934⟩,⟨Z951,(R u7 Z1971 7),(R (R (R Z3236 u47 47) u59 59) u64 64),Z4029⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1186,(R Z2326 u125 125),Z3641⟩,⟨(R u91 Z519 91),(R u90 Z1512 90),(R u113 Z2732 113),Z3854⟩,⟨(R u71 Z723 71),(R u100 Z1833 100),Z2859,Z3958⟩,⟨Z998,(R u48 Z2025 48),Z3320,Z4084⟩⟩,⟨⟨Z315,(R (R u90 Z1321 90) u122 122),(R Z2430 u112 112),Z3710⟩,⟨Z578,(R u91 Z1579 91),(R u50 Z2766 50),Z3879⟩,⟨(R u1 Z795 1),(R Z1874 u5 5),Z2903,Z3978⟩,⟨Z1045,(R (R Z2141 u44 44) u58 58),Z3376,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4134,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1060 6),Z2161,Z3385⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R (R u48 (R (R Z2459 u46 46) u47 47) 48) u64 64),Z3719⟩,⟨Z599,(R u32 Z1599 32),Z2782,Z3884⟩,⟨(R u65 Z821 65),Z1886,Z2911,Z3987⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4164,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1100 70),(R (R Z2217 u105 105) u123 123),Z3454⟩,⟨Z421,(R u90 Z1415 90),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3776⟩,⟨(R u6 Z635 6),(R u113 (R u65 Z1685 65) 113),Z2817,Z3919⟩,⟨Z905,(R u70 Z1941 70),(R Z3103 u123 123),(R Z4012 u126 126)⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1152 71),Z2276,Z3602⟩,⟨(R Z495 u27 27),(R (R Z1477 u89 89) u125 125),(R u100 Z2690 100),Z3825⟩,⟨Z682,(R u100 Z1777 100),Z2843,Z3939⟩,⟨(R Z973 u52 52),(R u71 Z1993 71),(R (R Z3258 u123 123) u125 125),Z4038⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z1213 u96 96),(R (R Z2376 u112 112) u126 126),Z3661⟩,⟨Z548,(R u32 Z1537 32),(R Z2750 u125 125),Z3862⟩,⟨(R u71 Z732 71),(R u100 Z1841 100),(R Z2883 u64 64),Z3967⟩,⟨Z1004,(R Z2061 u112 112),Z3331,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4138 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u6 Z1073 6),(R (R Z2168 u105 105) u122 122),Z3412⟩,⟨Z368,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u121 (R u113 Z2528 113) 121),Z3735⟩,⟨Z610,(R (R u32 Z1610 32) u64 64),(R (R Z2804 u114 114) u126 126),Z3897⟩,⟨(R u113 (R u65 Z834 65) 113),(R Z1900 u69 69),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3996⟩⟩,⟨⟨Z88,Z1110,(R (R Z2222 u105 105) u123 123),Z3509⟩,⟨(R Z442 u26 26),Z1428,(R u113 Z2623 113),Z3784⟩,⟨(R u6 Z647 6),(R u50 Z1710 50),Z2824,Z3927⟩,⟨(R u91 Z929 91),(R u70 Z1950 70),(R (R (R Z3182 u46 46) u61 61) u64 64),Z4018⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1158,(R (R Z2301 u46 46) u61 61),Z3616⟩,⟨Z504,Z1481,(R Z2695 u114 114),Z3829⟩,⟨(R u7 Z694 7),Z1789,Z2850,Z3943⟩,⟨Z978,(R u71 Z2000 71),Z3295,Z4044⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1237 u26 26) u27 27),Z2419,Z3670⟩,⟨(R Z553 u44 44),(R Z1560 u27 27),(R u50 Z2758 50),Z3868⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1849 100),Z2890,Z3971⟩,⟨(R Z1025 u5 5),(R u57 Z2074 57),Z3339,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4156 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1079,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3427⟩,⟨(R u1 Z379 1),(R u32 Z1394 32),(R (R u113 Z2537 113) u114 114),Z3758⟩,⟨Z618,(R u1 Z1644 1),Z2808,Z3903⟩,⟨(R u50 Z858 50),(R u6 Z1912 6),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4004⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u7 Z1127 7),(R u100 Z2257 100),Z3521⟩,⟨(R u90 Z457 90),(R Z1450 u61 61),(R u113 Z2636 113),Z3801⟩,⟨(R u70 Z667 70),(R Z1744 u114 114),Z2834,Z3931⟩,⟨(R u91 Z939 91),(R u7 Z1962 7),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64),Z4026⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1174 32),Z2317,Z3632⟩,⟨(R u91 Z512 91),(R u32 Z1496 32),(R (R Z2722 u49 49) u61 61),Z3835⟩,⟨(R u71 Z717 71),(R u100 Z1828 100),Z2856,Z3951⟩,⟨Z992,Z2005,Z3317,Z4079⟩⟩,⟨⟨(R u71 Z312 71),(R (R u90 (R Z1318 u89 89) 90) u122 122),Z2424,Z3696⟩,⟨Z575,Z1575,Z2762,Z3876⟩,⟨(R (R Z789 u96 96) u112 112),Z1860,Z2899,(R Z3975 u126 126)⟩,⟨Z1035,Z2117,Z3372,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4160 u126 126),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1093 70),Z2201,Z3434⟩,⟨(R u65 Z396 65),(R u91 (R u90 Z1405 90) 91),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3762⟩,⟨(R Z627 u69 69),(R u65 Z1673 65),Z2812,Z3911⟩,⟨(R u90 Z882 90),(R u6 Z1924 6),(R (R Z3099 u122 122) u123 123),Z4008⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1139 71),(R u100 Z2264 100),Z3557⟩,⟨Z469,Z1456,(R u100 Z2679 100),Z3817⟩,⟨(R u70 Z674 70),(R Z1768 u36 36),Z2838,(R Z3935 u126 126)⟩,⟨Z952,(R u7 Z1974 7),Z3245,(R Z4030 u126 126)⟩⟩,⟨⟨(R u7 Z285 7),Z1193,(R (R Z2327 u105 105) u125 125),Z3642⟩,⟨Z522,(R u90 Z1513 90),(R u113 Z2733 113),Z3858⟩,⟨(R u71 Z726 71),(R u100 Z1835 100),Z2862,Z3959⟩,⟨Z999,(R Z2034 u36 36),Z3321,Z4085⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u91 Z1353 91),(R Z2432 u112 112),Z3712⟩,⟨Z579,(R Z1584 u96 96),Z2768,Z3880⟩,⟨(R u1 Z798 1),(R Z1875 u5 5),Z2906,Z3979⟩,⟨Z1048,(R (R Z2142 u46 46) u58 58),Z3378,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4135,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1063 6),(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R u91 (R Z1371 u89 89) 91) u123 123),(R (R u48 (R (R Z2460 u44 44) u47 47) 48) u64 64),Z3721⟩,⟨(R Z601 u5 5),(R u32 Z1601 32),Z2783,Z3885⟩,⟨(R u65 Z824 65),Z1889,(R u57 Z2928 57),Z3988⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4165 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1102 70),(R (R Z2219 u105 105) u123 123),Z3495⟩,⟨Z425,(R u90 Z1416 90),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3778⟩,⟨(R u6 Z638 6),Z1693,Z2818,Z3920⟩,⟨Z911,(R u70 Z1944 70),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4013⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1153 71),(R (R (R Z2297 u46 46) u47 47) u61 61),Z3610⟩,⟨(R Z500 u27 27),(R Z1478 u125 125),Z2691,Z3826⟩,⟨Z686,(R u100 Z1778 100),Z2846,Z3940⟩,⟨(R Z975 u52 52),(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z301 71),(R Z1214 u96 96),(R (R Z2378 u112 112) u126 126),Z3663⟩,⟨(R Z550 u44 44),(R u32 Z1538 32),Z2753,Z3863⟩,⟨Z739,(R u100 Z1846 100),(R (R Z2884 u52 52) u64 64),Z3968⟩,⟨Z1013,(R u57 Z2067 57),Z3333,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4153,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1074 6),(R Z2169 u122 122),Z3415⟩,⟨(R u1 Z370 1),Z1375,(R u121 (R u113 Z2529 113) 121),Z3737⟩,⟨Z612,(R (R u32 Z1611 32) u64 64),(R (R Z2805 u114 114) u126 126),Z3900⟩,⟨(R u113 (R u65 Z837 65) 113),(R Z1901 u69 69),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3997⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1113 7),(R u100 Z2251 100),Z3510⟩,⟨(R u90 Z450 90),Z1433,(R u113 Z2624 113),Z3786⟩,⟨(R u6 Z650 6),(R Z1715 u36 36),Z2829,Z3928⟩,⟨Z931,(R u70 Z1951 70),(R (R (R Z3183 u46 46) u58 58) u61 61),Z4021⟩⟩,⟨⟨(R u70 Z271 70),Z1163,Z2304,Z3617⟩,⟨(R u91 Z506 91),(R u32 Z1483 32),Z2700,Z3830⟩,⟨(R u7 Z697 7),Z1798,Z2853,Z3944⟩,⟨Z986,(R u71 Z2002 71),(R (R (R Z3313 u96 96) u112 112) u126 126),Z4045⟩⟩,⟨⟨(R u71 Z309 71),(R u90 Z1307 90),Z2420,Z3689⟩,⟨Z557,(R u91 Z1571 91),(R u50 Z2759 50),Z3873⟩,⟨(R u48 Z752 48),(R u100 Z1850 100),Z2893,Z3972⟩,⟨Z1031,(R u57 Z2076 57),Z3341,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4157,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1086 70),(R (R Z2194 u44 44) u59 59),Z3430⟩,⟨(R u1 Z382 1),Z1395,(R u50 Z2560 50),Z3759⟩,⟨Z619,(R u1 Z1647 1),Z2809,Z3904⟩,⟨(R Z866 u26 26),(R u6 Z1915 6),Z3096,Z4005⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1129 7),(R u100 Z2258 100),Z3531⟩,⟨(R u90 Z459 90),(R Z1451 u61 61),Z2639,Z3803⟩,⟨(R u70 Z668 70),Z1746,Z2835,Z3932⟩,⟨(R u91 Z942 91),(R u7 Z1965 7),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4027⟩⟩,⟨⟨(R u70 Z278 70),(R u32 Z1178 32),(R (R Z2323 u105 105) u125 125),Z3633⟩,⟨Z513,(R u32 Z1497 32),(R Z2724 u61 61),Z3837⟩,⟨(R u71 Z720 71),(R u100 Z1830 100),Z2857,Z3952⟩,⟨Z994,Z2011,Z3318,Z4080⟩⟩,⟨⟨(R u71 Z313 71),(R (R u90 (R Z1319 u89 89) 90) u122 122),Z2425,Z3707⟩,⟨Z576,Z1576,(R u50 Z2764 50),Z3877⟩,⟨(R (R Z790 u96 96) u112 112),Z1866,Z2900,(R Z3976 u126 126)⟩,⟨Z1039,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3373,Z4123⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4161,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1095 70),Z2203,Z3437⟩,⟨(R u65 Z399 65),(R u91 Z1409 91),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3763⟩,⟨(R Z628 u69 69),(R u113 (R u65 Z1676 65) 113),Z2813,Z3912⟩,⟨(R Z894 u114 114),(R u70 Z1935 70),(R (R Z3100 u122 122) u123 123),Z4009⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1144 71),Z2265,Z3559⟩,⟨Z474,Z1457,(R u100 Z2681 100),Z3818⟩,⟨(R u70 Z676 70),(R Z1769 u36 36),Z2839,(R Z3936 u126 126)⟩,⟨Z953,(R u7 Z1977 7),Z3246,Z4031⟩⟩,⟨⟨(R u7 Z286 7),Z1196,(R (R Z2328 u105 105) u125 125),Z3644⟩,⟨Z527,(R (R Z1531 u96 96) u126 126),(R u113 Z2738 113),Z3859⟩,⟨(R u71 Z727 71),(R u100 Z1836 100),Z2869,Z3960⟩,⟨Z1001,(R u100 Z2038 100),Z3323,Z4086⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u91 Z1354 91),(R Z2433 u112 112),Z3713⟩,⟨Z580,(R u32 Z1588 32),(R u50 Z2770 50),Z3881⟩,⟨(R u1 Z800 1),Z1880,Z2908,Z3980⟩,⟨(R Z1051 u69 69),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3380,Z4129⟩⟩⟩⟩⟩
    have baseGood := init4 good
    have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
    have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
    exact refute (finish_target 6 217 checked1 prog2 ready2)
