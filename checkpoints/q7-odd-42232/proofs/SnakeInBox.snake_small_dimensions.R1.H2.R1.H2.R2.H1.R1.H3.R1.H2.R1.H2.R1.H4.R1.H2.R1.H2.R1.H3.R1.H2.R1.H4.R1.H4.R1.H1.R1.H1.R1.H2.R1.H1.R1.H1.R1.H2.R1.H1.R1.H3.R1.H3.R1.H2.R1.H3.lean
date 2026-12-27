import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2471972 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119860995244116) (lf 155653) (lf 155653)) (lf 10994520702001000833058) (lf 981902380739608722) (lf 3522857)) (node (lf 1433735) (lf 12685090981) (lf 876643) (lf 3359067)) (node (lf 18143619768341) (lf 105015844192414) (lf 139104396091597) (lf 10200743941)) (node (lf 855771900802187414) (lf 8560226109437932765320) (lf 3162371) (lf 14362484822))) (node (node (node (lf 873787397950718084) (lf 138553095848026) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 6241869899) (lf 3522871)) (node (lf 3422724115) (lf 104465954168998) (lf 127558852591782) (lf 3539301)) (node (lf 828750302635262088) (lf 1613893) (lf 7584194641) (lf 15435874309)) (node (lf 11208532131) (lf 1053955576194228418) (lf 3178765) (lf 109961363914776))) (node (node (lf 1237127) (lf 15906349229) (lf 12839352759550854397980) (lf 3424579)) (node (lf 10182981046450943836164) (lf 1531963) (lf 1117020816129196200) (lf 3441009)) (node (lf 2214830107) (lf 954875284611965060) (lf 3080313) (lf 12214919222)) (node (lf 56628003282983) (lf 14027432133) (lf 3162391) (lf 128654135607336))) (node (node (lf 630829) (lf 3288703017) (lf 139103053717709) (lf 3391821)) (node (lf 84022336846697872777953286) (lf 68723570860077) (lf 7315742765) (lf 3187075)) (node (lf 14832378013) (lf 127008023109831) (lf 208915598639164) (lf 16107233392)) (node (lf 1384489) (lf 132505178595529) (lf 3211553) (lf 117660227125306)))) (node (node (node (node (lf 548883) (lf 136353669906516) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 186923151433748) (lf 3309867)) (node (lf 1695919) (lf 12617973908) (lf 7315677253) (lf 3277149)) (node (lf 1261025489527685140) (lf 21475328048) (lf 1080994218401956012) (lf 12214255621)) (node (lf 10625473221738958618640) (lf 1663051) (lf 3227907) (lf 15436226662))) (node (node (node (lf 303109) (lf 138553901154406) (lf 303109) (lf 303109)) (lf 4094009381) (lf 14832853147) (lf 3522875)) (node (lf 10109040946669330530323) (lf 104465886920854) (lf 132506789404873) (lf 3457383)) (node (lf 50031738724379) (lf 5704818755) (lf 141303419347177) (lf 16107044869)) (node (lf 1351717) (lf 7315497035) (lf 3293453) (lf 126454038577176))) (node (node (lf 79791760533807327459983364) (lf 401455) (lf 14832853205) (lf 3211591)) (node (lf 10537345173) (lf 1414163272302936090) (lf 13355929156955920744490) (lf 3391859)) (node (lf 4093911069) (lf 56630687899719) (lf 3080313) (lf 13422878792)) (node (lf 88859811084653856798556166) (lf 15906480325) (lf 3408153) (lf 102266795671606))) (node (node (lf 1679505) (lf 91882494582086001678942224) (lf 6107619359) (lf 3342673)) (node (lf 100615582834835) (lf 11658900734477227884572) (lf 7584194637) (lf 3416479)) (node (lf 8117414157133615939732) (lf 1646665) (lf 141304224522429) (lf 16912539772)) (node (lf 10920688686960707141640) (lf 16174948557) (lf 3195173) (lf 131953878499386)))) (node (node (node (node (lf 1335429) (lf 128657222615126) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 14295802005) (lf 3162419)) (node (lf 401425) (lf 1499191) (lf 195720318304292) (lf 3318163)) (node (lf 88520954929301) (lf 175925887369248) (lf 7584178223) (lf 13422362629)) (node (lf 10805813401) (lf 1486246157188948034) (lf 3416479) (lf 16107315312))) (node (node (node (lf 1351813) (lf 136355548954736) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 1810525) (lf 3375425)) (node (lf 1237139) (lf 101717107875993) (lf 128108608430249) (lf 3178861)) (node (lf 10404369013426501156891) (lf 5704884293) (lf 1153054011597586640) (lf 16912449541)) (node (lf 11342749859) (lf 6241755205) (lf 3244303) (lf 138548666662936))) (node (node (lf 7379382255801213173892) (lf 11879702699) (lf 139103053766869) (lf 3408201)) (node (lf 7822122132367603810436) (lf 104466222637226) (lf 129758144315562) (lf 3252619)) (node (lf 6241624093) (lf 12027736550504384708614) (lf 140754200363192) (lf 14362402902)) (node (lf 127004935774371) (lf 13893198023) (lf 3522841) (lf 119858981978166))) (node (node (lf 918828892453732484) (lf 797232803100295312) (lf 17248788641) (lf 3473749)) (node (lf 118209782161559) (lf 139100906021037) (lf 8389501005) (lf 3539325)) (node (lf 2080595991) (lf 1477224663142154248) (lf 1153060608667254972) (lf 12214255633)) (node (lf 1333091880732491784) (lf 1794261) (lf 3211559) (lf 117661166649416)))) (node (node (node (node (lf 1597575) (lf 126458467762266) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 188022327394326) (lf 3408183)) (node (lf 1450129) (lf 1396146124410372118) (lf 1892455) (lf 3391845)) (node (lf 720660063086346376) (lf 13624713411) (lf 876591) (lf 14362001413)) (node (lf 2885984291) (lf 129207314784459) (lf 3547567) (lf 16912621692))) (node (node (lf 188423) (lf 12685025453) (lf 68725718605901) (lf 3506497)) (node (lf 46730922074131) (lf 16711622825) (lf 136904835670185) (lf 3285391)) (node (lf 120409073868947) (lf 117111747322053) (lf 1153054011328954544) (lf 10201653272)) (node (lf 1368103) (lf 14027432139) (lf 3490067) (lf 116559507521576))) (node (node (lf 630801) (lf 12819226791) (lf 16980353237) (lf 3539273)) (node (lf 30238650343447) (lf 1548349) (lf 7584194667) (lf 3449251)) (node (lf 12684861595) (lf 127007486189767) (lf 2072701) (lf 15436144742)) (node (lf 127005875298467) (lf 1513254010118275088) (lf 3277083) (lf 136351656640566))) (node (node (lf 385055) (lf 3691405331) (lf 17181671584) (lf 3424599)) (node (lf 7895918115861830975622) (lf 1135011022429847708) (lf 132507057873101) (lf 1089543)) (node (lf 10805829783) (lf 128106595147913) (lf 17249050873) (lf 13422960712)) (node (lf 8560118005452542083208) (lf 1761475) (lf 3408169) (lf 131954818023496))))) (node (node (node (node (node (lf 286725) (lf 126458065109076) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 1744981) (lf 3162411)) (node (lf 1695879) (lf 12685090965) (lf 811075) (lf 3391835)) (node (lf 18143619768329) (lf 105015844126878) (lf 139104396091565) (lf 10201636888)) (node (lf 1318945) (lf 1044945627757707400) (lf 3187075) (lf 14630469649))) (node (node (node (lf 1089541) (lf 128658296356966) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 6241869851) (lf 3359035)) (node (lf 1812127763) (lf 104465954168982) (lf 127558852591782) (lf 3359079)) (node (lf 1269787) (lf 46734143692867) (lf 7584194609) (lf 15436128358)) (node (lf 11476967587) (lf 1679437) (lf 3195149) (lf 116558433779736))) (node (node (lf 1368199) (lf 8707709976289488486564) (lf 12839492372788973043740) (lf 3457347)) (node (lf 10268876947) (lf 32439015923739) (lf 1117024664621220008) (lf 3457393)) (node (lf 4093878299) (lf 1630279) (lf 3080313) (lf 12482723847)) (node (lf 56628540153895) (lf 14832771277) (lf 3211543) (lf 131952670539816))) (node (node (lf 9887797121271134814212) (lf 62125695672361) (lf 139103053717661) (lf 3457357)) (node (lf 84023517438318590189256710) (lf 68723570860061) (lf 68726792478797) (lf 3219847)) (node (lf 12684861589) (lf 7896134315035445444742) (lf 1711436585126035516) (lf 16643981319)) (node (lf 26940786663461) (lf 16174948559) (lf 3277089) (lf 119859250413626)))) (node (node (node (node (lf 548899) (lf 138552693194836) (lf 548899) (lf 548899)) (lf 129205167038635) (lf 186922681532436) (lf 3178801)) (node (lf 927837191354318982) (lf 12349374612) (lf 6644342821) (lf 3342685)) (node (lf 1261021641035644936) (lf 21475328032) (lf 1135037413930401964) (lf 12214902838)) (node (lf 88521357631641) (lf 1486237360156401730) (lf 3252619) (lf 15704342545))) (node (node (node (lf 565253) (lf 131957099724906) (lf 565253) (lf 565253)) (lf 7315234853) (lf 121510733373595) (lf 3195197)) (node (lf 10134659219) (lf 12416639145) (lf 132506789404841) (lf 3506535)) (node (lf 50031738707987) (lf 46734412161093) (lf 132507057856721) (lf 16107217008)) (node (lf 2751766563) (lf 5436448837) (lf 3326221) (lf 128653061865496))) (node (node (lf 79791760605864921497911300) (lf 3154468903) (lf 14832853197) (lf 3227975)) (node (lf 117108525703317) (lf 1414162721943142426) (lf 130307900137643) (lf 3424627)) (node (lf 6241394717) (lf 56630687883331) (lf 3080313) (lf 14227767303)) (node (lf 88859811120685952352403462) (lf 15906611405) (lf 3424537) (lf 109963377180726))) (node (node (lf 1417373) (lf 132503030849709) (lf 745503) (lf 3375445)) (node (lf 118207768879251) (lf 12685107373) (lf 7584194605) (lf 3441021)) (node (lf 1302559) (lf 44535120437257) (lf 140754468831452) (lf 10200743953)) (node (lf 1333091880732508196) (lf 16174948553) (lf 3227941) (lf 136351925076026)))) (node (node (node (node (lf 1597573) (lf 131955757547606) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 120960574849172) (lf 3277107)) (node (lf 663569) (lf 30239992635415) (lf 195719646969892) (lf 3342687)) (node (lf 101715094462613) (lf 5033730115) (lf 925799) (lf 13422862408)) (node (lf 725166411895472272) (lf 120410416455883) (lf 3449251) (lf 16643981329))) (node (node (node (lf 1613957) (lf 138554572243056) (lf 1613957) (lf 1613957)) (lf 12684992683) (lf 51133398294605) (lf 3408193)) (node (lf 1269907) (lf 136901614297257) (lf 136905372803273) (lf 3195245)) (node (lf 120409073885339) (lf 97926090784102505085681668) (lf 1153054011597586608) (lf 16912523388)) (node (lf 11611185315) (lf 7315497029) (lf 3260687) (lf 100066832859176))) (node (node (lf 7379454313395251101828) (lf 12819243183) (lf 139103053766861) (lf 3424585)) (node (lf 1237015) (lf 104466222637210) (lf 129758144315562) (lf 3375481)) (node (lf 85837127663781805736280084) (lf 118210990497987) (lf 17181909176) (lf 14630469639)) (node (lf 100617059377319) (lf 114363102478534) (lf 3162395) (lf 126456051843126))) (node (node (lf 253969) (lf 1080961229026328720) (lf 17248690337) (lf 3490133)) (node (lf 118209782145171) (lf 139100906021021) (lf 8389500973) (lf 3383707)) (node (lf 253979) (lf 1477224663142137864) (lf 139104060407996) (lf 12215001142)) (node (lf 128105521160359) (lf 1745091) (lf 3227943) (lf 119860189937736)))) (node (node (node (node (lf 1335443) (lf 128657491050586) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 14430036119) (lf 3424567)) (node (lf 1712273) (lf 170427993604118) (lf 1612345298024710182) (lf 3424613)) (node (lf 828750302635278484) (lf 1614019) (lf 843823) (lf 14362386518)) (node (lf 3422855203) (lf 129207314800843) (lf 3383707) (lf 92369177608216))) (node (node (lf 319495) (lf 15906250925) (lf 68725718605853) (lf 3522881)) (node (lf 46731190509587) (lf 16711622809) (lf 1117024664621465800) (lf 3309935)) (node (lf 837756402579759250) (lf 918844288368394372) (lf 811059) (lf 11274616839)) (node (lf 30239321546787) (lf 13758980293) (lf 3178773) (lf 117659019165736))) (node (node (lf 237573) (lf 1450033) (lf 14832803997) (lf 3162443)) (node (lf 47832447000599) (lf 4094124077) (lf 68727060930667) (lf 3473785)) (node (lf 14832345243) (lf 127008023060679) (lf 68726792364093) (lf 15704342535)) (node (lf 127005875364007) (lf 1513271052884082704) (lf 3490077) (lf 138550679928886))) (node (node (lf 1215997190170869766) (lf 3959840803) (lf 140752254009504) (lf 3473751)) (node (lf 7896026202252887867526) (lf 105015911309487) (lf 132507057873069) (lf 139269)) (node (lf 12819112095) (lf 128107132035269) (lf 17249050865) (lf 14227767313)) (node (lf 8560118009301034123400) (lf 1761427) (lf 3424553) (lf 136352864600136))))) (node (node (node (node (node (lf 548869) (lf 128657088397396) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 51132995510293) (lf 3195179)) (node (lf 1433759) (lf 12684927125) (lf 811043) (lf 3178845)) (node (lf 18143619751945) (lf 105015575691422) (lf 1135039063399416012) (lf 11274616837)) (node (lf 2214846489) (lf 1044949476249747592) (lf 3195139) (lf 14630920282))) (node (node (node (lf 73733) (lf 131956831289446) (lf 73733) (lf 73733)) (lf 4094042157) (lf 1558296054712582170) (lf 3391803)) (node (lf 3422740499) (lf 101167352037526) (lf 15503769766) (lf 3408231)) (node (lf 32437539397651) (lf 4899512387) (lf 7583965233) (lf 15704342533)) (node (lf 11476983971) (lf 5436448843) (lf 3244301) (lf 117657945423896))) (node (node (lf 1630343) (lf 1433647) (lf 12839492372788972978204) (lf 3195205)) (node (lf 10537312403) (lf 1414163272303001642) (lf 1925227) (lf 3482023)) (node (lf 6241361947) (lf 47833655337027) (lf 3080313) (lf 12483354682)) (node (lf 56628540137507) (lf 15906513101) (lf 3227927) (lf 136350717116456))) (node (node (lf 1286289) (lf 7583703085) (lf 9298154428528259072156) (lf 3178833)) (node (lf 84023517546408279781031942) (lf 8389107757) (lf 68726792478765) (lf 3375485)) (node (lf 14832345237) (lf 8486430125394151096454) (lf 141304224653533) (lf 16644104312)) (node (lf 26940786663433) (lf 14027432137) (lf 3326241) (lf 126456320278586)))) (node (node (node (node (lf 9518817198302440767492) (lf 119861129461846) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 1531274456545656852) (lf 3211569)) (node (lf 139273) (lf 12617810068) (lf 7315431461) (lf 3162463)) (node (lf 1261025489527685128) (lf 175925887369248) (lf 1135039063399170220) (lf 12482723845)) (node (lf 10805829789) (lf 1486246156249423938) (lf 3260675) (lf 15704662122))) (node (node (node (lf 1122437) (lf 136355146301546) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 14698504347) (lf 3277117)) (node (lf 10403094675) (lf 12416639129) (lf 136904835915977) (lf 3539303)) (node (lf 10404224882845128286226) (lf 5167980613) (lf 141303419347153) (lf 16643981317)) (node (lf 3020234789) (lf 6241787981) (lf 3162383) (lf 131951596797976))) (node (node (lf 110512261243017) (lf 385067) (lf 16980353243) (lf 3342663)) (node (lf 14295441557) (lf 105016045559963) (lf 15839617226) (lf 3473779)) (node (lf 4093878293) (lf 12027664485213765386246) (lf 141303956185273) (lf 14228185172)) (node (lf 96218610196643) (lf 8707854109071898132676) (lf 3473689) (lf 116560447045686))) (node (node (lf 1679517) (lf 132503030849705) (lf 712735) (lf 3391829)) (node (lf 100615985504407) (lf 12685107357) (lf 68727060930637) (lf 3473789)) (node (lf 2214846491) (lf 1477224663142154308) (lf 140754468831420) (lf 10201735192)) (node (lf 1333088032240467976) (lf 8855378520966094717072) (lf 3309861) (lf 138550948364346)))) (node (node (node (node (lf 1204359) (lf 136353804124246) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 1761367) (lf 3309875)) (node (lf 1187977) (lf 170427993702438) (lf 1603340847549022244) (lf 3514795)) (node (lf 101715631349897) (lf 11880144576919061954627) (lf 925743) (lf 14227767301)) (node (lf 1335331) (lf 129206509478091) (lf 3482023) (lf 16644186232))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 15906218155) (lf 68725718605909) (lf 3440961)) (node (lf 1220629) (lf 136901614297241) (lf 136905372803241) (lf 3309933)) (node (lf 102815008776339) (lf 112713432342723) (lf 1085497268139327664) (lf 1105937)) (node (lf 11611218085) (lf 7315628109) (lf 3293455) (lf 102265856147496))) (node (node (lf 237585) (lf 11745452199) (lf 139103053766813) (lf 3457353)) (node (lf 30238247673875) (lf 103366643761306) (lf 15772237994) (lf 3408249)) (node (lf 10805813403) (lf 127007083520195) (lf 16712007864) (lf 14630838362)) (node (lf 127005875314855) (lf 1712209) (lf 3195163) (lf 128655075131446))) (node (node (lf 385041) (lf 3959873587) (lf 17181671632) (lf 3539285)) (node (lf 118209782210711) (lf 16980091053) (lf 110016824881924623630434348) (lf 57349)) (node (lf 253975) (lf 128107132035271) (lf 1153060608667254972) (lf 12482723857)) (node (lf 101716705222793) (lf 1745043) (lf 3309863) (lf 126457259802696)))) (node (node (node (node (lf 1597587) (lf 131956025983066) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 14430027926) (lf 3473719)) (node (lf 1543675923) (lf 1396146124410372118) (lf 15571148998) (lf 3457381)) (node (lf 828746454143238280) (lf 13624729795) (lf 1648379043383132206) (lf 14630469637)) (node (lf 2886000675) (lf 129207314768067) (lf 3211529) (lf 100065759117336))) (node (node (lf 581639) (lf 12684992677) (lf 68725718556749) (lf 3547567)) (node (lf 46731190542357) (lf 136901614182553) (lf 1117024664621465768) (lf 3342703)) (node (lf 981871590655615122) (lf 954873085387358340) (lf 24831082546) (lf 11275395112)) (node (lf 56627600613411) (lf 14832738507) (lf 3227925) (lf 119858042454056))) (node (node (lf 368645) (lf 3288719401) (lf 16980353229) (lf 3195211)) (node (lf 47832446984211) (lf 4094124061) (lf 8389501035) (lf 3506553)) (node (lf 10805813397) (lf 127007486173379) (lf 208915598770268) (lf 15704580202)) (node (lf 6715398561535624495238) (lf 14027448525) (lf 3522845) (lf 109963645616186))) (node (node (lf 1695889) (lf 3959840787) (lf 17181573280) (lf 3490135)) (node (lf 7896026205551422750854) (lf 105015911309471) (lf 139104127639757) (lf 1089553)) (node (lf 12819095707) (lf 1044949476249747652) (lf 17249018097) (lf 14228267092)) (node (lf 8560118009301034107016) (lf 1794243) (lf 3457321) (lf 138551887888456))))) (node (node (node (node (node (lf 286739) (lf 131955623329876) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 186923151433796) (lf 3260715)) (node (lf 1695903) (lf 12617973924) (lf 7181492323) (lf 3195229)) (node (lf 10330320810210796666888) (lf 4094042145) (lf 1135039063399415980) (lf 11275378728)) (node (lf 2214830105) (lf 1044949476249731208) (lf 3219847) (lf 15435874321))) (node (node (node (lf 172037) (lf 136354877866086) (lf 172037) (lf 172037)) (lf 7315267629) (lf 14832853195) (lf 3440955)) (node (lf 3422773267) (lf 855785096552431766) (lf 136905372803303) (lf 3424615)) (node (lf 50029725442067) (lf 5167947843) (lf 1657386792527724592) (lf 15704563818)) (node (lf 93469629776035) (lf 5167996997) (lf 3260685) (lf 119856968712216))) (node (node (lf 40134926082057) (lf 3288719399) (lf 12839492372788570325020) (lf 3162439)) (node (lf 14295408787) (lf 1414163272303001626) (lf 7181459499) (lf 3359091)) (node (lf 2214830101) (lf 56629748359235) (lf 3080313) (lf 13422362631)) (node (lf 88858040197222780681601030) (lf 14832738501) (lf 3277079) (lf 138549740404776))) (node (node (lf 1417361) (lf 7583703081) (lf 745559) (lf 3211601)) (node (lf 87421443301523) (lf 8389107741) (lf 8389533805) (lf 3391869)) (node (lf 14832607389) (lf 8486466157489704943750) (lf 141304224653501) (lf 16912449543)) (node (lf 26940786647049) (lf 132505178579145) (lf 3178789) (lf 128655343566906)))) (node (node (node (node (lf 1204357) (lf 126458199326806) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 14832803989) (lf 3309873)) (node (lf 270353) (lf 103366442385556) (lf 195720318304324) (lf 3244383)) (node (lf 1261025489527668744) (lf 21475229728) (lf 925803) (lf 12483338298)) (node (lf 10805829785) (lf 1486246157188956235) (lf 3350935) (lf 16107044881))) (node (node (node (lf 1220741) (lf 138554169589866) (lf 1220741) (lf 1220741)) (lf 11879686315) (lf 120960977551514) (lf 3350935)) (node (lf 1220755) (lf 16711622839) (lf 136904835915945) (lf 3391851)) (node (lf 10404368998033204142098) (lf 5704851525) (lf 141303419314385) (lf 16644087928)) (node (lf 10773096719422698307588) (lf 7315529805) (lf 3211535) (lf 136349643374616))) (node (node (lf 6198790635083801870468) (lf 385063) (lf 14832853149) (lf 3375433)) (node (lf 14295474325) (lf 105015911211163) (lf 15839617194) (lf 3506547)) (node (lf 6241361941) (lf 12027736542807803314182) (lf 17181909224) (lf 14362001415)) (node (lf 100616656707747) (lf 14027448519) (lf 3490073) (lf 117659958689846))) (node (node (lf 1679533) (lf 132503030833321) (lf 192420575363102) (lf 3424597)) (node (lf 118208171548823) (lf 16980091067) (lf 68727060930605) (lf 3506557)) (node (lf 270367) (lf 1477220814650114056) (lf 140754468700348) (lf 11274616849)) (node (lf 1333091880732508168) (lf 1761493) (lf 3162407) (lf 116561655005256)))) (node (node (node (node (lf 1335431) (lf 138552827412566) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 5839052823) (lf 3359031)) (node (lf 1319057) (lf 170427993702422) (lf 195720318058532) (lf 3375461)) (node (lf 6789122479188201341064) (lf 13356277955) (lf 876647) (lf 14228168788)) (node (lf 2617548835) (lf 129206375243971) (lf 3514795) (lf 16912449553))) (node (node (lf 73735) (lf 11879686309) (lf 51133398294557) (lf 3473729)) (node (lf 15944596496403) (lf 12416524441) (lf 132506789159081) (lf 3342701)) (node (lf 120409073901723) (lf 117111478853827) (lf 1153054011597390000) (lf 1187975)) (node (lf 774711505958748292) (lf 100344827939109294114947140) (lf 3326223) (lf 109962437656616))) (node (node (lf 368657) (lf 12819226795) (lf 14832804045) (lf 3490121)) (node (lf 47830433718291) (lf 104466155389082) (lf 1941613) (lf 3424633)) (node (lf 10537361557) (lf 118211393167559) (lf 140754200363192) (lf 15435874311)) (node (lf 127005338427555) (lf 62127843418185) (lf 3244315) (lf 131953610063926))) (node (node (lf 385031) (lf 3691405347) (lf 14765654176) (lf 3359063)) (node (lf 6715326495144419672198) (lf 16980091037) (lf 139104396091627) (lf 1105925)) (node (lf 10805829787) (lf 114912455614601) (lf 141304224751857) (lf 13422362641)) (node (lf 6789194545579406164104) (lf 1794263) (lf 3375401) (lf 128656283091016)))) (node (node (node (node (lf 1597603) (lf 136354072559706) (lf 1597603) (lf 1597603)) (lf 4094009387) (lf 1794139) (lf 3506487)) (node (lf 1812111379) (lf 105015642742935) (lf 15571148966) (lf 3506533)) (node (lf 828750302635278472) (lf 1663171) (lf 1974385) (lf 14630821978)) (node (lf 3422871587) (lf 981897982156300482) (lf 3227913) (lf 102264782405656))) (node (node (lf 1122439) (lf 15906218149) (lf 68725718556701) (lf 3391811)) (node (lf 10182728842672787832836) (lf 1116994424628641944) (lf 1080992019110232232) (lf 3375473)) (node (lf 1286173) (lf 954875284410613892) (lf 2039929) (lf 12214255623)) (node (lf 30239724216359) (lf 15906480331) (lf 3277077) (lf 126455112319016))) (node (node (lf 630813) (lf 7583703087) (lf 16980353181) (lf 3342667)) (node (lf 47832447049751) (lf 8389107771) (lf 7315742797) (lf 3539321)) (node (lf 12684894365) (lf 127008023044291) (lf 208915598770236) (lf 16107044871)) (node (lf 8486285992611741450374) (lf 14027448521) (lf 3178785) (lf 116560715481146))) (node (node (lf 1302663) (lf 11289668611578869858322) (lf 843875) (lf 3539287)) (node (lf 1253401) (lf 105015844192430) (lf 139104127639725) (lf 1187973)) (node (lf 12819095703) (lf 936859236700815496) (lf 141304157634800) (lf 14362001425)) (node (lf 1400875) (lf 1794195) (lf 3506473) (lf 117661971955796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8241bc1d10941 0x133241cc3f907f6 0x1bcc369483b8632 0x20f629e85430d8e) (w 0x157441fc5930dd5 0x210e2d7807a9083 0x1ec2c286e30b5d 0x13f40384845801a)) (q (w 0x1b4c2a0484789fe 0x185a425c59b1093 0xa54369884d8de6 0x1b842d0484f8a8e) (w 0x214600680630b02 0x32429c39d09a5 0x161c2d145818b02 0x215e2d7885580c6))) (q (q (w 0x6242d186e30bc1 0x9640d345a380c6 0x9041df807090b3 0x211a42dc4cf09aa) (w 0x166c335485d85e6 0x1644336840890bf 0x218e2c2800c90c3 0xa5a432c1c30529)) (q (w 0x165434e486781b6 0x1aa2435c48f10d3 0x21b630e86a98d8a 0x21be34c86e90da9) (w 0x1c2438c3bf0ad5 0x1352439c3bf046a 0x120c00648758426 0x21c243bc5870b0a)))) (q (q (q (w 0x11fc2484871877a 0x21ee197849290f3 0x181a43ec6f30d45 0x4b410085d90d72) (w 0x17402d80030002 0xd6c25684a08c0f 0x22062be854e90ff 0x99c3948883894e)) (q (w 0x221e15782a4910b 0x221c444c54b0e59 0x210a446c6d31117 0x1c82447c5d50b0e) (w 0x102c38a4885910a 0x22462c8866d07de 0x22562a588938daa 0x70c38c88850e5a))) (q (q (w 0x225e015802701b6 0x1ea44cc8870e59 0x22762c5889b8b62 0x22742f945c58b8a) (w 0x1bec00186f50396 0x121c29e489d8496 0x16bc2c386050406 0x22342cd86c700f6)) (q (w 0x1bd444b8709113a 0x34c02e86fb0006 0x92c30382c30372 0x21fc444400382e2) (w 0xb0e368864a80bb 0xdbc03d83510b62 0x1b6c32b805d0e22 0x17f42ff85950b2e))))) (q (q (q (q (w 0x9400286f503e2 0x1c8437d802b0052 0x6e406d86078e32 0x165436d888a9113) (w 0xa401281f10bfa 0x34c44487091117 0xc0b8824b0372 0x1c24069888a8497)) (q (w 0x6e4001824b0386 0x9c449805c8007 0x1b6c2a5405d8056 0x195a444c5950497) (w 0x1b741b786578b2e 0x162c325854b06a2 0x1437a807b0b62 0x1c4437d802b004a))) (q (q (w 0x70c390871900ba 0x160b881b9037e 0x1cb202ec6990925 0x6fc3038005110a) (w 0x160dc81710386 0x124a2c5c6570bfd 0xa418382c50a76 0x164431186990056)) (q (w 0x152c36986d50b36 0x181e44485fc8b63 0x942d8864b83e2 0x175409688990052) (w 0x1c2407285c30b0e 0x16c00086f5000a 0xc0dc817101a6 0xe00185b0800b)))) (q (q (q (w 0x91c001888f0259 0x16c37d80010dea 0xa4012864b02e2 0x16c62cd86228007) (w 0x36c38480031131 0xe0dc80d3000a 0x1b6a002c6d10be5 0x124a2e1c6550d8a)) (q (w 0x164434c85f388fe 0xac01485470daa 0x1b5c36c86c08c47 0x221643785468c97) (w 0xac01488898926 0xac01388949117 0xae42aa488d8e32 0x224e374866c911f))) (q (q (w 0x1b1433848958ca2 0x226620588978d3a 0x22762cd86c70a79 0xac01484930d2e) (w 0x1762c8805c913f 0x227a2cbc5970ce5 0x223c257872108fe 0x1c14149888d0e5a)) (q (w 0xaac15242938006 0x34c14987090ce7 0xa4e00187050372 0x164444fc6d50a89) (w 0x1ea451c66d1143 0x222a452c5af0a36 0x6e4339488b8a76 0xa4c06d87090e0a)))))) (q (q (q (q (q (w 0x185a001c0d30006 0x222c42742939096 0x213e30381ec9097 0x222e3828029004a) (w 0x222c453c1d50ce5 0x212c38486230e42 0x1ca2311c00301a6 0x223c25a884b8a26)) (q (w 0x22a6257888e9117 0x7b2445c88b0e42 0x9430b859b0bee 0x1742fc46178052) (w 0xac014802503da 0x1c1430b82950a76 0x15f4425405d9116 0xac013840a8c2f))) (q (q (w 0xabc30b85529097 0x221c0ec88389117 0x222c39086f70046 0xc069805d0e12) (w 0x17638c86230e5a 0x1b54445c6e90dcd 0x22b62a585611157 0x1582457c5950bf9)) (q (w 0xabc15148b185be 0x22d615785529167 0x148c2af48b78af2 0x164c31986eb0612) (w 0x22e6336866f0b22 0x185e0ea86170e41 0x17f418485950c6d 0x185c38281ed04ce)))) (q (q (q (w 0x15f43948029004a 0x16bc28a807a8c6f 0xb7c09685d50b0e 0x437a88870c6e) (w 0x15f4394805b0df6 0x1cb445b8731116a 0xc0b880d30c46 0xe02e80db0e12)) (q (w 0x16bc02ec6e30ba9 0x1722311c07b025e 0x9c012810f1122 0x223a31bc0030056) (w 0x1b6431a48918972 0x1b842e948bb8dae 0x164e2c986d68ba7 0x153a36bc35b0839))) (q (q (w 0x144c39048bd8966 0x153c25984ad0e52 0x18de31b8718917f 0x1b742e7c6950b9d) (w 0x230e2a2810f1183 0x1a62462c50300e1 0x129c2a748c78dd2 0x232e12c808a9193)) (q (w 0x230e01380251185 0x17e2466c35b0939 0x92431148cf918e 0x1bec00086f508ce) (w 0x75424f462380b6 0x1ca438284a711a3 0x146c28a81e90e42 0x161c2d7807b049e))))) (q (q (q (q (w 0x188c233812f0baa 0xa401280010dea 0x16542fe805b0df6 0x94013810f0b9a) (w 0x16e27384968003 0x19ba0f4c47f0935 0x5c400045af907e 0x18dc06d87090006)) (q (w 0x173628088c48003 0x175601580290be5 0xc00088c30e59 0xe44c887a8003) (w 0x18022fdc6d90bf5 0x1a8c0f445fd8b32 0x1c62300c8490b36 0xabc2aa462387de))) (q (q (w 0x1a8e1c484248c6f 0x20e438e8875086a 0x143c386872507ee 0x1bdc01188b905be) (w 0x212c335859b0d02 0x15e42be87310e52 0x1c6400086230e2a 0x166e273855c8003)) (q (w 0xdbc311c3430839 0x9433685910ca2 0x22fc388884b0056 0x1c6400083ef0e2a) (w 0x1754390400181a6 0x164434c805a8deb 0x185c38281ed0bf2 0xa401288870372)))) (q (q (q (w 0x1ca42bc87310056 0x1c2202dc7090afa 0x36c069805b116a 0x163c2db40018002) (w 0x163e349805b80f6 0x1c522dbc6e10d19 0x223439646179096 0xfc438e468d8002)) (q (w 0x19b4425871508ce 0x1a342a286d50b22 0x157a000c0010e5a 0x1a6616f868d89ce) (w 0xf32315c6e30c55 0x129c37a43dd87ba 0x20e643e86968df7 0x1552446c26703e1))) (q (q (w 0xaec2a948b98576 0x19de3798676917f 0xc2233cc6d90cf1 0x1a7424948c384ce) (w 0x127a2cac6710b2a 0x924187469d8372 0x234e26e8724918b 0x129246ac1d90549)) (q (w 0xd5c20e48d78372 0x1956362865491b3 0x212a46dc8a30815 0x73c15248dd9146) (w 0x7360e681f891bf 0x127246ec8dd0e29 0x11c08748e186b2 0x23961e3833e91c7))))))) (q (q (q (q (q (q (w 0x127a438c871073d 0xfbc23248e783ae 0x7540fd48e987ee 0xc641dd833e91d7) (w 0x196e370865a91db 0x14742da86910d75 0x225c20346bb80f6 0x23c6197848f11df)) (q (w 0x1574450c8a10dcd 0x23d6420869a91e7 0x13742ae48f7891e 0x16062c1858091f3) (w 0x8022c1c899091d 0x221424748fb849a 0x23fe197848e91fb 0x13222d0c5a100c5))) (q (q (w 0x36c20c490191f6 0x24161a184189207 0x88e11482230611 0x218a42bc85700f5) (w 0x16122c3c5870652 0x136424745858dc6 0x13742af48638902 0x137c198848e920f)) (q (w 0x70c24d49098902 0x15d62bd85749217 0xdba486c57b0ad5 0x123a487c325068a) (w 0x244e26f8911865a 0xa1a48ac1e30611 0x20fc34d4917855e 0x102c42f86c6907f)))) (q (q (q (w 0x166431d46c78a7a 0x23fc19788988b33 0x217e44284908c77 0x128244cc44d0add) (w 0x76425244a183b2 0x246e15c85509233 0x4ea48ec88510f5 0xcbc203491f87fe)) (q (w 0x248e45184089243 0x7ba492c6770da5 0x13343c6492784ce 0x1b6435349298a1e) (w 0x186e36c861a8d4f 0x24ae1ad84ad0709 0x16462c8866d1241 0x166a336c0cd057d))) (q (q (w 0x334090459b9142 0x24b625a854e9143 0x15722b1c4e70ac5 0x164436a492f89b6) (w 0x7c20045918a82 0x228c20344018036 0x1b0e36286c29147 0x1e02498c1d1093d)) (q (w 0x24ce3c283ef08ce 0x26c04c84d70a69 0x24de354867a926b 0x1a4494831f073d) (w 0x15ec2b2879100fa 0x1a4499846508fa 0x19604d809700ca 0xcbc1b64465889a))))) (q (q (q (q (w 0x188631e86208acb 0xa6a494c2d91159 0xfdc03242938526 0x1b6432947818f02) (w 0x24ce133830e8ca7 0x1a6a2e5c6d90b95 0x143c3c849398db2 0x11243be493b8f1a)) (q (w 0x153c2be893a927b 0x123c197893c9277 0x157437586d90d36 0x12043cc80650862) (w 0x23c43be469b89b2 0x120426c869b08a2 0x129c25687910ef2 0x194218878d1276))) (q (q (w 0x2106420866e8d37 0x24f6197893b880e 0x1e6427384490efa 0x12b43c8877908ca) (w 0x24fe0328431094e 0x1334286857d0a71 0x250624e8363073a 0x24f2337c6d90cdd)) (q (w 0xda44a0493d89ce 0x19c39b807d00d2 0x24fc20a809b0132 0x1e0434d8065089a) (w 0xe1c1aa833e80cf 0x11240338779070a 0x26c04a86ff00d2 0x1e42033c93f00ca)))) (q (q (q (w 0x19c3c4857d0a26 0x19e04d809708fa 0x1242034c2670a4d 0x1654203469b89d6) (w 0x16cc35c85c68b2b 0x24d2070c07b01c2 0x157427387910952 0xcbc37487790dce)) (q (w 0x1df42a088a30daa 0x1e5403284310892 0x1e24232879900ce 0x1cde18c83a08dff) (w 0x16b23c4c86b0d99 0x233c0f645ad8dc2 0x11fc240882283db 0x10bc18f83a08f23))) (q (q (w 0x1e263c4853c8743 0xcbc2ca486b865e 0x232e02188ca8b2b 0x14f244ac89506dd) (w 0x9d414a46c98d92 0x23c623f88f0919f 0x34249ac2df0fcd 0x24fe145828702c6)) (q (w 0x250622e845f00e1 0x250e231846100e1 0xbfe180808505fd 0xc06036806b0a11) (w 0xb1a284c1d90551 0x754150494584ea 0x125c2418332928f 0x1b8432343338922)))))) (q (q (q (q (q (w 0x141403785068c8f 0xb440ac885a8a0b 0x139c403450785ae 0x252e10982d09293) (w 0x253637486e70abd 0x20124a7c1a505a1 0x1b8c322495189b2 0x16162c2800c8c8b)) (q (w 0x254e29983c50a71 0x1b9e37486e70d19 0x1a442d449558daa 0x93c14a45a980c6) (w 0x256611a821692af 0x1c22d6c5ad00f5 0x1b524adc4f909f6 0x1ba4357495d929a))) (q (q (w 0x257e23388008d5f 0x15124b0c04d0241 0xd6c1be495d92ba 0x2596026838492c7) (w 0x12924b3c39b0999 0x6bc248496986c2 0x128a4b5c53b04ee 0x241614d81b9120a)) (q (w 0x1cda476c03311d9 0xc40db47378776 0xd060198340836f 0xcfa19dc0330675) (w 0x10c0ef433f8066 0x9ce04c827283bf 0x77207ec04101f9 0x10407d41dd8086)))) (q (q (q (w 0x3e602080f881f7 0x14207bc04101ed 0xfc0274051807e 0x64e04b8192809f) (w 0x34204cc09904e1 0x26c1f640d1805e 0x14e01f805284e3 0xd9219ec0330679)) (q (w 0x1141b14365808a 0xd9e022836686c7 0x2fa1f6c03311c9 0x9402540bf804e) (w 0xf6e04983da8097 0xf62024c0250091 0xf41a743d98126 0xd4601e8350869f))) (q (q (w 0x72a1a6c03d0699 0xec0e341cb8076 0x72601d81c8838f 0x6ba072c03901c9) (w 0x9c06041af8052 0x62604781888183 0x38a134c09104d1 0x162400640e38072)) (q (w 0x362c6800c8b13 0x18a2c6c5a700c5 0x16ac03145a58b4a 0x169e2d9807a80c7) (w 0x2a203dc5b500f5 0x176c0a940a98b72 0x54e2ee81528b57 0x9fa2d9c61504fd))))) (q (q (q (q (w 0x184c13f45b58c22 0x16e6320831484ff 0xc522edc63f0629 0x19841db43158c86) (w 0xede33183b68bbb 0x14f2308c6cd0a79 0x1b3c29e46138d96 0xc5636283148a7b)) (q (w 0x19f21dbc6c5076d 0x1a5405446158d2a 0x16ae34a85aa8153 0x18a22e8c63d0ba1) (w 0x18f40a946298c7a 0x18f6379868082a7 0x1a0a312c6e90c49 0x1ba42ed463f8dd2))) (q (q (w 0x177637485dc8bb7 0x16e2320c6e90d91 0x1b6430945b98db2 0x170637085c08c27) (w 0x180a2f7c6e10bdd 0x1b842da46038dc2 0x17a637185e88b6b 0x1972302c6e30c09)) (q (w 0x1b8c34346438dc6 0x198637186b28cbb 0x16f22cfc6d10b3d 0x1b442f545bd8da2) (w 0x162636885888bd7 0x1632006c6b90019 0x1ae42d3458d8d72 0x1ee348807a8b4f)))) (q (q (q (w 0x18a2f2c62f0bc9 0x10401040638c5e 0x20e04180208083 0x82317c6f70041) (w 0xfc0104035806a 0x10e0218020807f 0x82022c0450041 0x204010407f80fe)) (q (w 0x198e39a80208103 0x8233ec7550041 0x1cf401046818e8a 0x1a1e3ac80208d07) (w 0x82348c7390041 0x1d7401046958e92 0x1ae63b280208d67 0x82362c7690041))) (q (q (w 0x1d3401046c98e82 0x1b363a880208d97 0x22a010c7610041 0x5c0454015802a) (w 0x6600c808a802f 0x122025c0370095 0x2340254049806e 0x12604680488097)) (q (w 0x13a028c02d00a1 0xb4029404f805a 0x22e011862e80a7 0xfa01ac6f90069) (w 0x1bf4331403f805a 0x198e38f867c8c5f 0x1a0a33ec70f0d01 0x1c8c34346818e0e)))))))) (q (q (q (q (q (q (q (w 0x1a1e38186908d07 0x1aca348c7130d29 0x1cbc35c46958e4e 0x1ae639986c48d67) (w 0x1b2a362c70b0d91 0x1c6c36646c98e2e 0x8639580208d97 0x1352366c1ad10f1)) (q (w 0x1552367c4cd046a 0x8f40db46d1895a 0x31c36cc28b0512 0x1334367850c8dc3) (w 0x11402184a48dc7 0x1b8600d86e08dd3 0x1bce3d380db0fa1 0xa2a029c09500a5))) (q (q (w 0x20aa37bc031005e 0x123a38fc4e709ba 0x137424747278902 0x12a424e47338f22) (w 0x1ce64ad84cc8e6b 0x1cf6109895b099d 0x7c23a0c1d70949 0x13743ea4745808e)) (q (w 0x1d3610985068e93 0x200a3a8c2df0611 0xcc4203475588fe 0x1d760dc81ee8eb3) (w 0x198a3b0c329069d 0x1e1400c8015002e 0x1da615a85528ecb 0x72a3c2c4ad0a9d)))) (q (q (q (w 0x23960f881ef032e 0x21124b6c0f10545 0x215a4b7c1c1037a 0x1ada4b8c7870eae) (w 0x1d6235bc4f500c6 0x211c2b649738866 0x25de023837292eb 0x10a4bcc04703dd)) (q (w 0x1e6a4bdc019002a 0x824267497d81b6 0x2606197849692ff 0xa5c4ab85c501c5) (w 0x92412781ea8b8b 0x2616240882c9307 0x261e046809103e1 0x25ea4c4c32f0815))) (q (q (w 0x8524c5c1d906c2 0x28c0724215834a 0x21de242887681cb 0xdba466c4a91199) (w 0x2f4087498d865e 0x131e2638202931f 0x9c01280010215 0x264628b88268003)) (q (w 0x1aca4c9c83f0abd 0x5c3404995802e 0x11042c68688932f 0x5c4051812e9333) (w 0x267628988069337 0x13cc2af499f9006 0x9f409749a185c2 0xa5a097c2c50592))))) (q (q (q (q (w 0x13cc36649a384ea 0x266e4cd8944934b 0xb842af82210589 0x269e0ff84ce8443) (w 0x12924d4c6250c65 0x169c2f149ab83b6 0x26be023836e935b 0xb2a4d8c6030405)) (q (w 0xc8c1a849b3813e 0x26d6023897706e2 0x18624dbc6770c9d 0x26b40c449b99116) (w 0x26ee04e80e2935b 0xcca4dec59f0b49 0xcce3228855035a 0xc6618c83bb0675))) (q (q (w 0x7ba1ddc1c3119d 0x157a322c249049e 0xb8617089bf89de 0x19a24e0c2e30ac1) (w 0x27161ec89c380c6 0x1062243c4870c81 0x22724e3c03d0072 0xcac1b649c98902)) (q (w 0x273619788629397 0xd8a4e7c0b50815 0x11ba4e8c31d07a2 0x11c4c6458f8b1e) (w 0x15e422c847893a7 0x275e2cb853c93ab 0x149a314c6290de1 0x24c04889d989ce)))) (q (q (q (w 0x1bac337898893b7 0x66410e820293bb 0x11642248820843b 0x27862bd856e93bf) (w 0x24c04683730eed 0xbc019841293c7 0x5c00c804093cb 0x27a61a2841893cf)) (q (w 0x27ae2d485ed035d 0x27524f6c2af0541 0xf1423a49d582be 0x9044ea807113df) (w 0x275622c856b0ade 0xb9c17283ad1389 0xc424e2c55f0aba 0x199a4f8c2e7030e))) (q (q (w 0x2562199c3d90666 0x256616982d504ae 0xb5a4f9c17708ed 0x18624fac2d30466) (w 0x24e424749f78c82 0xc5c1b349f98dd6 0x27f61f5838493f7 0x1c24ffc9f7052d)) (q (w 0x2112500c2f505ee 0x26dc1b8434b8696 0x26de1a480471206 0xa6a501c4b3070d) (w 0xd24481867f0c42 0x126a33fc1c301b6 0x142a49bc419126e 0xa22502c06d00d6)))))) (q (q (q (q (q (w 0x282615d8a07819a 0x2142505c89d0dc9 0xd8a506c3310652 0x144c3414a0f895a) (w 0x14f430a89029423 0x28560c184769427 0x285e241848510a1 0x7aa508ca110041)) (q (w 0xaf42a94a1984ce 0x120c24285809437 0x1d443738632943b 0x14da373c2df04ce) (w 0xdcc26b825b07aa 0x22bc32a848f03de 0x233c30c861d118e 0x18e23a8c47f0386))) (q (q (w 0x150435946398cae 0x19042448406943f 0x2886445855d1126 0x157a511c211099d) (w 0x5342044a2585be 0x51c2044a2782a2 0x28a6513830b0296 0x28ae1d583ad080d)) (q (w 0x28b618781490611 0xe2a517c2d912b9 0x10f42ae4a318626 0x18b62c6862c9467) (w 0x106251ac3eb070d 0xa5a51bc545124a 0x27c0964a3981b2 0x28f61d8855c9477)))) (q (q (q (w 0x129251fc175052d 0x1be42c74a4183ba 0xca42c44a438dfa 0x291e2578554948b) (w 0xc2a524c17901f9 0x722525c5451176 0x9542674a4d800a 0x2946526889a949f)) (q (w 0x99c39188830e55 0xb6434083090386 0xc4145828d0572 0xbc0098011001e) (w 0x10d42044a538e16 0x29541fb866294ab 0x3c00980110d96 0x198c21182c694af))) (q (q (w 0xbbc38783f70812 0xfbc38b8a570d72 0x40444986250d96 0x152c34386d501b6) (w 0xb6418581830232 0x440078031051a 0x34c017802d0026 0x1cba52bc70b052e)) (q (w 0x1c2c14a8a5714a6 0xcbc211840694af 0x19bc177870f058e 0xb6431986250c6a) (w 0x29660178031051a 0x1ae452dc4350ac1 0x1c5c1fb866314b2 0x1b2c43f83ef0e26))))) (q (q (q (q (w 0x1a1c0e180db0e46 0xae415d82d90d02 0x3c018828b051a 0xa5c01780130022) (w 0x222c38582950372 0x164c50f8a570c66 0x440078a570c6a 0x12cc34847238026)) (q (w 0xfbc38d83490a9e 0x3c00888c90d06 0xed4203487f8026 0x210c42a8331091e) (w 0x287e37e86f90046 0x126c50f887f0d91 0x15f4464868308fe 0x6140c3872b14a6))) (q (q (w 0xc2412e826704c2 0xb6434086870616 0xa2c14682b90576 0x18d436f85430e5e) (w 0x188446388930d52 0x1c8c30c861d0c36 0x4c008800f0062 0xca42034723805e)) (q (w 0x21fe16c828c8e57 0xa3250fc0db0535 0xbc0188a5785de 0x5bc113885694b3) (w 0x157c18583090492 0x1b5436f888b0b32 0x1bf437c80230a86 0x279438b843d087e)))) (q (q (q (w 0x19f452c86b90862 0x4c385872304ea 0x1b2a52ec00f0022 0xfac38989b707ee) (w 0x1a1c385847507aa 0x1a0c009800f0022 0xaec2be88c90d02 0x198c52e872f0572)) (q (w 0x10c44f28717086a 0x9d433e8a590d72 0x3c00880130e46 0xa3416c828b0e16) (w 0x1c4a4dbc02f0062 0x16141f5849b068e 0x294c421847d0d06 0x5bc0c1857d1192))) (q (q (w 0xc2c184872f0492 0x1a9c2c985990a86 0x26dc2b086eb0de2 0x14ec37e86f90046) (w 0x296435c827704f2 0x4c39182750cfa 0xb64385800f0022 0x1a9e0178031051a)) (q (w 0x1cbc13382b90e0d 0x164c2cc85430612 0x8434686eb0de2 0xa2c14682d90d4e) (w 0x296435c802f0062 0x1c2c39182750cfa 0x1a3600780110026 0x19e630d86791209))))))) (q (q (q (q (q (q (w 0x10c41ea818308f5 0x173c2038977021a 0x187430f88930caa 0x214230fc0470c32) (w 0xc443f43238646 0xf6c1b946a7805e 0x1c2e13c86408e0f 0x18ca123c2470611)) (q (w 0xc242af87139116 0x1cbe12c81de8e47 0x198a139c25304e5 0xd1c1b7487f88ce) (w 0x24161a186009193 0x124a4dbc25b0611 0x14d24f2c3250906 0x293c0ef4a5384b6))) (q (q (w 0x29762898020949f 0x215252fc3ef0d91 0x123c2ae82e70762 0x1bf4011895d0d9a) (w 0x1b5444588c708fe 0x10ec2b04a618a82 0x13c42d08a6385ce 0x210c2d68a6109e6)) (q (w 0x1b54445846b0a36 0x296435986b90a82 0x44011800f055e 0x1a3437e86f90026) (w 0x4433186810dee 0x54a52cc00f0026 0x10dc0948187017a 0x227413e85890b4a)))) (q (q (q (w 0x1be401183310652 0x1a1c23f8a5f0dfa 0x150436f86d3055a 0x1bdc34682af0d66) (w 0x4a60098011001e 0x1b3424781ab0d4e 0x150436a88c710f2 0x4400782af0d66)) (q (w 0x11fc37b868d0026 0x4a6094870e82a7 0x4a4359827b1079 0x4c008800f055e) (w 0x1c3c23f86f70d1a 0x232602388c88253 0x12f248ac9150c01 0x297e1bf838307d6))) (q (q (w 0x232434889150686 0x2e41da85a10b02 0x1c5c20588a3017a 0x16642f981ab07de) (w 0x1b7c46388930caa 0x1a1c2a086d50db6 0x8c15782ad0d66 0x1bf437c8033005a)) (q (w 0x54c24c86f70d1a 0x198c52c81290e1e 0x4c008800f0d02 0x1b7c2cc83088253) (w 0x4a435982270a82 0x54c37b868d055e 0x1a043318a590e1e 0x1a9c0098011001e))))) (q (q (q (q (w 0x146c0c28a428253 0x1b7c2cc86a70616 0xab435986870a82 0x4400786f7055e) (w 0x107c34684150026 0xd244e941298252 0xcc0168a5e82a7 0x9840d681ea805b)) (q (w 0x1bdc156868c8067 0x1c5e52586b28e1f 0xb640098011001e 0x24560178031051a) (w 0x78c42a83270be5 0x210c4b7830904c2 0x180420c81c101ae 0x231c37e86f90046))) (q (q (w 0x19dc36f85990daa 0x4a438d85410da6 0x4c008800f0d02 0xd2401686908383) (w 0x6140c381c10686 0xc414682d9122a 0x4a438d8499005e 0x4c008800f0d66)) (q (w 0x44007870f0d0e 0x1bdc34682af0026 0xb637b868d0556 0x2342017c5790a9d) (w 0x1a9c18440318956 0x1acc2a586df0b32 0xaac3408261055e 0x44007868d0dee)))) (q (q (q (w 0xb942af41298026 0x1c6a193c4f30383 0x1c3e1f783f110fe 0x199c38dc3db12ed) (w 0x3c157871690ff 0x1a3435380130022 0x1c3c36447178dee 0x24240098011001e)) (q (w 0x210c35e851d10aa 0xc24124805b04ce 0xb437e86f90046 0x1b7c2cc86d5118e) (w 0x1acc15586810a96 0x4c008800f055e 0x61c0c286a70252 0x3e37b868d0e2e))) (q (q (w 0x1c0a008c1b90065 0x1a3437b800f055a 0xacc25a8556801f 0x8e07a82a28027) (w 0x6b4016c1ab10a1 0x7ac11388548253 0xb2340c96f1086 0xe02016c8790d9a)) (q (w 0x1a02346c3eb0952 0x1a06094802d1306 0xa2414682b9036d 0x144c37486828d4f) (w 0x3c27b80210def 0x56e0ad813c8df3 0x243237bc00f0ded 0x221443146fd88b2)))))) (q (q (q (q (q (w 0x1c3e007885c8e07 0x216a38bc00f108d 0x3c0384847801e 0x216e007887280e3) (w 0x24fa2e6c00f0b99 0x3c4ad485d801e 0x141e007850690e7 0x250a442c00f1281)) (q (w 0x3c3744915801e 0x11600780448dd3 0x20a021c00f0085 0x3c0204083801e) (w 0x1fe007807e8083 0x20239cc00f0e71 0x3c3a64081801e 0x1cf6007873c8e9b))) (q (q (w 0x262a49fc00f12f5 0x3c4ea4941801e 0x256e00789749287 0x28024b7c00f13cd) (w 0x99442b400f801e 0xa2c057885c92eb 0x203c1dd87e092f7 0x70c06d87a89317)) (q (w 0x274e4c58295052e 0xa84152817f01f1 0x6400a868693ab 0x4f2343c76d002e) (w 0xa523b6c0c7019e 0xa424b48d791ae 0x92442149e78056 0x643624a0182de)))) (q (q (q (w 0x1b163b98017002a 0x11d23b9c4f11221 0xbdc2b74a4387d6 0xbcc2e64a4b8e2e) (w 0x15b252cc56f0ad6 0x117c44285cd05e2 0x55409e4a5f94b2 0xf2c0b3807094c3)) (q (w 0xae415d804e94cb 0x13b417185a094cf 0x141a534c55d0ac2 0x1c2283c23f10b2) (w 0xbb403848598482 0x29b61438a6b85d6 0xa2c143816310b1 0x29be10984d290b3))) (q (q (w 0x9d418489a90589 0x29c600e80d09353 0x29ce152872f0545 0x11da53ac2df0f91) (w 0x119604d809708ca 0x29de1b3831d0999 0x29e61c289fb070d 0x25e04d809708ed)) (q (w 0xcbc3bc8a7706fd 0x1df43c684070642 0x157422484d709ba 0x25403e843100ca) (w 0x224c24c84150136 0x1e6404b86d51116 0x25a032c54108ca 0x9fa032c0650dfe))))) (q (q (q (q (w 0x1864433407d801a 0x1c4c18540958c82 0x9fe21a855c8137 0x15721bfc4e711ed) (w 0x137424844658872 0x1c4e09c82d48dff 0xc223bcc4f71219 0x135c291857305b2)) (q (w 0x1e3611383088efb 0x1e6614580ab10b9 0x6ba47bc4d910bd 0xb94184490d890a) (w 0xfec068828c94ef 0x29f621a840694f7 0x22323c0c781012d 0x19c04b488d808e))) (q (q (w 0x196032878080cf 0x25e17284ef12b9 0x25d23c0c16f0311 0xb944df425f84be) (w 0x26fe0c4830e92eb 0xad42aa4a7f8bc6 0x19c03287949503 0x10f4195840680cb)) (q (w 0x1e562cc831080cf 0x1582462c1891189 0x2152541c2e7087e 0xc2a542c43b0872) (w 0x13dc2b54a878296 0x2a2e18e83649513 0x6da546c4eb0b41 0x6a41434a8f8342)))) (q (q (q (w 0x1204483849105b2 0x8941344a9189ba 0x2a5619888a29527 0x27ee50189fb0709) (w 0x2a5e20983f30675 0x1b5423f88c7091d 0x23de24088f69533 0x65e24281970921)) (q (w 0x101a54dc1cf0541 0x3341464a9d9126 0xa6606e8298953f 0xba2550c213099d) (w 0xbbc2b9462d8c5a 0x2a960d181b69547 0x7ae114822503d5 0x89606682b70515))) (q (q (w 0x29ca553c2df1185 0x2aa642e87990036 0x2aae07882ad0549 0x24fa2e8c5d10ce9) (w 0x194465493f802e 0x6400b86e89197 0x2384556c065002a 0x5400c868291c3)) (q (w 0x2a2a557c065002e 0x95410a4a8b87a2 0x3960b880e4842b 0xd2a0b8c72112e1) (w 0xa4094434b807a 0xcce04983328253 0x25c6032815700e1 0x29ea399c4c50e65))))))))) (q (q (q (q (q (q (q (q (w 0x9d446b4a7b87de 0x24fe032893e91af 0x2ac626b84cd0e3d 0xe0c1c283c1067d) (w 0x6400a86b89567 0xa8255ac065002e 0xcbc1bf4ab783a6 0x2aee23f848e9573)) (q (w 0x25be032801512dd 0x157255ec4e70fd1 0x283c24f4abf9416 0xb264d382c8941f) (w 0x2252560c1d103f1 0x29c0964895808e 0x2b0e1178098814f 0x1fa562c27108e9))) (q (q (w 0x9d414e40e781ce 0x161e13e8586853b 0x27ec03281f5009d 0x135c1ea853083eb) (w 0x10940b98a3a93f7 0x91c0ce89b09477 0xed40a284db0b42 0xb8446782c7058a)) (q (w 0xb7c13a88b1144a 0x213436a86251116 0x51636f85990da6 0x16b42f5896b12ad) (w 0xdb20cec5a10b4a 0xc22123c3d7065a 0xb5226dc2e504ca 0x11ac22049b18266)))) (q (q (q (w 0x163442a86891086 0x12443b981510452 0x241c26e88f90a32 0x5740c944418902) (w 0x2b2623f88fe958f 0x14b623c852d08ed 0xe7a565c4af093d 0x15aa566c3d1063a)) (q (w 0x1c2525c0651496 0x115e032845708b6 0x265a0f6c1ed0be5 0x133a22dc0650032) (w 0x29422f9c0650e2e 0x145413a88cf147e 0x59c17c49978a26 0x29aa567c23d14a3))) (q (q (w 0x15f445e4a6b80ca 0x5160a2854295a3 0x11e423e83c304e1 0x19400c89948787) (w 0x15b411f828c932b 0x1bfa569c065001e 0x57c50346ff8902 0x2b5e233882095ab)) (q (w 0x2b6625483590945 0xb54168817d02b5 0x1c3e032870e82b7 0x211a38bc0650e2d) (w 0x194038484780ca 0x146032805080e3 0x216a027c065009d 0x1942e6485b80ca))))) (q (q (q (q (w 0x21ce03288728b9b 0x2452442c0651109 0x19400c491580ca 0x5603280148033) (w 0x1ce200bc065002d 0x1943a6473980ca 0x1cf6032873c8e9b 0x250a4a0c0651281)) (q (w 0x1944ad494380ca 0x3e032800e92b7 0x297a52cc06514b1 0x1945364a5f80ca) (w 0x2166032885894db 0x2992533c06514cd 0x1942834a6580ca 0x9dc0dd829480cb))) (q (q (w 0x141e116878c8377 0x205c3c6c57b14bd 0x1c64201844094bf 0x12a43f8877f0e9e) (w 0x203c2878813093e 0x69410988110a2e 0xfbc1fa83f30d96 0x231c287881314be)) (q (w 0x20442a186d51116 0xfd41f986cb0426 0x19b4146444187de 0xc84209466d850e) (w 0x204426b84ce94bf 0x133a56dc9070abe 0x87c2d04add8a5a 0x10e421085ad0992)))) (q (q (q (w 0x120426e88f90a32 0x4fc2358add1022 0xb440be813d14c2 0x2b6c16c815b05aa) (w 0x1c641fa878d102e 0x1abc445877f0e9e 0x203422085430daa 0xc12210c3ef07e2)) (q (w 0x2b34252874103b2 0x144c408880f10ea 0x5f409e806d0a1e 0xfcc36582d505a2) (w 0xfbc40983f107ea 0x9041df850c94c3 0x2b6e43a84cf0e1e 0x204c530850f1022))) (q (q (w 0xfcc36584410842 0x1c2210c3ef07ea 0x11e2179c2f305e2 0x3c4f044418a5e) (w 0x1bf428085cd08c6 0x149c1d584968a5f 0x16b43be82db0b42 0x166428a8309145a)) (q (w 0x1b7c23588c70d86 0x99c2a186d50db6 0x20343bf874f0e32 0x204c21087e107e2) (w 0x6cc48a81a90a5e 0xfcc36581b10f76 0x15ca2e6c3ef07ea 0x33c4ea87170506)))))) (q (q (q (q (q (w 0xa0e1f783f5019a 0xaac18482670f75 0xa0c146828b05b2 0xfd41f986cb03b2) (w 0x3540c4428387de 0x99c43b830f145a 0x9d44cb82970c82 0x203c2ef82830f9e)) (q (w 0x16b442184591022 0x1454235850f0a26 0x1b4c36f884d0b32 0x1d3c38c85430daa) (w 0xfcc36581950efe 0x204c1f8880d07ea 0x10843f085cd0a5e 0x83c00b428387de))) (q (q (w 0x14be29d82c4841f 0x16b44218a8514d1 0x1b5444582e108d6 0x215450045cd8a2a) (w 0xc2421c843b0a0e 0xb7c4588a250616 0x1dfc3a787190dfb 0x10843f083f1101a)) (q (w 0x222c1f78283102e 0x150436f85990daa 0x15ac280800e8507 0x6c414344218ade) (w 0x265e26c88108a03 0x204c4f0c513101d 0x15ac230800e94c3 0xaac42c44618ada)))) (q (q (q (w 0xace1598554950b 0x2b761fe83ff0d05 0x2b7e26a86cf0429 0xa92570c4350849) (w 0x3241444ae383aa 0x272e51589ca95cb 0x14d2573c5190b59 0x22ac4584ae984da)) (q (w 0x127c0ed88e09157 0x213e023884e95d7 0x11c2a588c10215 0x2bb603581b69183) (w 0x11da577c85d01a2 0x1b40af816704e2 0x13c1c24af185f2 0x5400b86ca95e7))) (q (q (w 0x61442b4af58032 0x2be6155894695ef 0x263a57dc39d0999 0x9840f8498f830e) (w 0x94c29b4afd8446 0x2c061af84a495ff 0xd8417d82fd1559 0x18a631482c69607)) (q (w 0x11f2582c1b5051d 0x6c45604b0787d6 0xbd4281856c9583 0xdb432b853c8a07) (w 0x10d440c4b098692 0x29ac4d84b0b9052 0x133c27c88731363 0x1c41cc8738961b))))) (q (q (q (q (w 0x2c3e1e584cc8e73 0x2c46099816305a9 0x11d2589c3ad1331 0xadc0684b1586f6) (w 0x11d258bc287051a 0x143c4114b198afe 0x2c7628b882a9637 0x20b2280c2b90a01)) (q (w 0xab456349919322 0x1fa2563c287051a 0x2241814b1f8a26 0x5f42174b21810e) (w 0x2c9612b84ce9647 0x2c7258dcb1b1049 0x2c6e58d8b1d8a26 0x2c9e41785171051))) (q (q (w 0x1c7c41784d91065 0x83610681a69653 0x2cae036806f05f1 0xd061bd83c10681) (w 0x157a1bdc5131061 0xffc04143c18e3e 0x540104b2d87fa 0x29062578a40965f)) (q (w 0xdba598c2b70511 0x438046398c72 0x1f3c4c587ba8003 0xdee1bd88268e03) (w 0x134a4c5c3ff00fd 0xa32599c42f059e 0x228c41a4b3594d6 0x101c4044b379016)))) (q (q (q (w 0x21a42cb86db0a82 0x12943c84b398d3e 0x2cf6156828a9677 0x2cfe3f080db0f3d) (w 0xaac1454b41852e 0x5940b3828c9687 0x2d16227807082cf 0x20c25a3c20b099d)) (q (w 0x2ce4451882d10c6 0x201c43188049693 0x90a431cb391692 0xcfa59cc25704a6) (w 0x24d21e3c3c70892 0x4725a4c56111f2 0x1b8609086e11492 0x4ee21789f30275))) (q (q (w 0xcfc1a088ed00da 0xd061f883ff07da 0x1f5a4f9c20f099d 0x5c52e4a498a26) (w 0x1b6252ec015155e 0x1d043744b4b857e 0x9d43204b4d955a 0x2d4613a87d8969f)) (q (w 0x2d4e46d814f1145 0x11ea5aac2ab050d 0xa3223dc42f02ee 0x170c4bb4b57816a) (w 0x24fc4b782a68b87 0x2d660a58310854f 0x15025adc0ed12dd 0xd9420e48ab9156))))))) (q (q (q (q (q (q (w 0xa1c15d80d096bb 0x2d861ff8b5f851a 0x1c9a5b1c1db0541 0x144c4194b659272) (w 0x5a5b4c82916cf 0x4dc217420d841a 0x200c28b880496d7 0x203c28b881096db)) (q (w 0x2dc628d885696df 0x1e2c41184f308da 0xa4399848f138e 0x2d4c4638677164e) (w 0x150436a86d31112 0x1e444c88b6d16de 0xcfc1d184cd07ee 0xc841a088ed1546))) (q (q (w 0x12a42bf8b14867f 0xcf419f83411546 0x2c560d48496867f 0xf025b9c1a50949) (w 0x29bc58d4b759116 0x12cc25683ff1422 0xd04476833d067e 0xaac153433f87da)) (q (w 0xcfe1f8833e854f 0x20ca1a0c21305ad 0x12b419e43ed8a1e 0x2de610381a696ef) (w 0x8345bdc1d7002d 0x2dfe09b82d696fb 0x2e062b083b50abd 0x20ba220c44108ed)))) (q (q (q (w 0xff419f4b838902 0x1fd41dd87ca867f 0x1f325c2c7dd0f6e 0x2d7a5c3c7b90386) (w 0x10a44fa4b8994d6 0x2e3645188029717 0x2d125b2cb650dd5 0x544ca4b458896)) (q (w 0x2e465a28478971f 0x2e4e17e82fb002d 0x2e5621784cb05a9 0xf6a5cbc18710ad) (w 0x2e661b783710756 0x293a5cdc16f0219 0x5d45cd4a4f834a 0x189c4d382c49737))) (q (q (w 0x16c3348b98973b 0x2e7626b8b9c9733 0xa3a527ca4f099d 0x3a40204b9f8192) (w 0x10fc21e85a081d3 0xe8604383a09743 0x64a5d1cb4508e9 0x2a425d2c17702aa)) (q (w 0x802548c8c71116 0x28c4264851905be 0x16a403186090cbe 0x8a40d583b102a2) (w 0x1bfc39988f9120e 0x1e1c463888b0d5e 0x1082399c4dd0e42 0x20a447cc44d0af6))))) (q (q (q (q (w 0x107c2a086d50e66 0x1cce28b87bf0f22 0xa6c20b81750b1d 0x123a5d3c1c30936) (w 0x126a5d4c33109e2 0x2eae00581bd069a 0x11b45d6c3f71021 0x1e2c54188551086)) (q (w 0x269444587250eb6 0x231c4028ba90a36 0x10fc5138560975f 0x11b442188551763) (w 0x1f041f88bae9767 0x2ebe2a086d5105e 0x2eba366c5070d99 0x1ccc411879111f2))) (q (q (w 0x2a961188aa48e67 0xf3253bc26114ed 0x11343bc4baf8732 0x2ed65d9858e8ef3) (w 0x2ede01e803b0935 0x231c2788a3d1575 0x2a1c2b04a3d9116 0x166436a888b05ce)) (q (w 0x210c42a8bb98dbe 0x2edc1fb87ff08da 0x11fc3bd86db0d52 0x146c46389a50baa) (w 0xf325ddc6d5147a 0x2ef627c83990896 0x78c248855b0811 0x284004834d0936)))) (q (q (q (w 0x19245d586410b6a 0xc2c42a85a105be 0x224c1b48a83061e 0x269423f85d51116) (w 0x82c03845b5918e 0x107c5d385b49757 0x1b7c2cc86d3109a 0x11fc36d86a9176e)) (q (w 0x2ecc5da816f0daa 0x17544458893083e 0x231c4d2847f176e 0x28f436d86a90a36) (w 0x23c18745b58daa 0x16d45dd4ba78122 0x2ed61da848e8b6b 0x2cde4058331166e))) (q (q (w 0x166436a88c70d99 0x28a442b46cd8dbe 0x202c40b8b3708da 0x166444986cd07ee) (w 0x1b5446385d50dbe 0x11fc36d86a9176e 0x16645d385b50a36 0x16d62a084c10dbe)) (q (w 0x9a4366c16f061d 0x21543078843166f 0x222c54183270b52 0x1b7c2cc86d5147a) (w 0x147c5ddc5430a36 0x1ee43b7873b0e0a 0x2e322dac5b50f8e 0x1c164018331087a)))))) (q (q (q (q (q (w 0x40c46d8761146d 0x93c0f78761820a 0x192412e830f0312 0x1c1442a8bb30bc2) (w 0x1d5c3c3880f08da 0x1b6c45788930e42 0x200c54186df0b32 0xfdc36a888b064e)) (q (w 0xcfc5de470586d2 0x1c142a04b8d89f2 0x13042da87bf1052 0x2eaa2dac7330ef2) (w 0x29ac16982d10266 0x1cce21f89c08e0b 0x116a3bcc00f0ae5 0xf9c5c6445b802a))) (q (q (w 0x270602481f087cf 0x29ba2dac3f10b69 0x1c4c16a86b30856 0x10ae5a2820b10a6) (w 0x288c16a81371329 0x2ccc359839b0426 0x1c1421583ff07fa 0xca42dc442b94d6)) (q (w 0x9ec1c785850696 0x210c44e864304fa 0x2ea41fb881508da 0x1bac372851b1272) (w 0x1d8c396841f0ac2 0xb7c262847f0f26 0x20fc19345b98fd6 0xfdc40a483f934a)))) (q (q (q (w 0x1d8c28d884308da 0x214e21e88550f26 0x1cb421585b9087e 0x20d4404883f0f26) (w 0xbec5c743e787ce 0xf9c3e2442b85fa 0xfc42da88270982 0x130605e810887cf)) (q (w 0x23e42da83e71321 0x2e440af8b9487cf 0x13ec4398133168a 0x16d44c883e70a52) (w 0x20fc42985b8932b 0x20d440487930e5a 0x21cc09f87c507e2 0x16d44ca83e7104e))) (q (q (w 0xf9e47c85b51322 0x9bc10581b50485 0xfa45de424385d6 0x16e64d880708b6b) (w 0x214e2dc839909a5 0x202a4cac39914dd 0x26c641487fd1592 0x2b263fe85911015)) (q (w 0xd4317808b1775 0x25fc0f086830d92 0xf9c1fe851f07fe 0xffc4bf86b89667) (w 0x2cce1f88b3307fa 0x222455d822b1765 0xcbc23f8a3d0a36 0x1a44317808b0d96))))) (q (q (q (q (w 0x231c3648683006a 0x1a0e36a888b1126 0x259c4f9818d0881 0x12dc1fb8683031b) (w 0xff419f85b500e2 0x2ccc1f383ff168a 0x4fc35b44418a82 0x16d45648071076a)) (q (w 0x1e5c39884c50a3e 0x20a423f891d0456 0x231c4d8880b0ffa 0xfc422085410daa) (w 0x2ccc19f83e7096e 0x14ac2948ba28883 0x1106220852989f6 0x23fc1158bb31759))) (q (q (w 0x208c3fb851b123a 0x224c3c5875b0e4a 0x1b544638ba91116 0x23fc28b87f48d07) (w 0x1b54463868309ba 0x12dc2a08b2716da 0xfc4220879107ce 0x6341ff86b287cf)) (q (w 0x90a0c6c5b500e2 0x25fc359424389f6 0x11061f383fd07fe 0x2bec19f8b450319) (w 0x264429483e70882 0xd241b8418d87ce 0xf9e049808d0efe 0x110604780910621)))) (q (q (q (w 0x3420c6c8f90319 0x247c21745298036 0x1a0e12b82d28b6b 0x2d5a359c5131025) (w 0x2d142048a6b036a 0xa32365c4310896 0x6c41098b171622 0x2c6c1ff83fd1422)) (q (w 0x29ac1f28b189113 0x224c4ce86cb1112 0x12f425d85410daa 0xa22365c18d06f6) (w 0x1aca444c15d02be 0x1fa44d08bb307ee 0x144c51e851b0f1e 0x1aa42ea8bb716ce))) (q (q (w 0x1b6c46388931116 0x26742a0847f0daa 0x1756365818d06f6 0x222c19385151765) (w 0x150440786d51126 0x200c39087570f0e 0x200c2cd843d07ee 0xdec2ea88251052)) (q (w 0x69a2eac3f1031a 0x1a2c22246b38426 0xf945d7468b80c6 0x1134525800f0ace) (w 0x3240c889608d97 0x1b2c2b948f9856e 0xcfe2268717067e 0x1be421784cb034d)))))))) (q (q (q (q (q (q (q (w 0xa340f980c502ae 0x1b43bc82f7050e 0x21e456e40c587fa 0x135c06281a90362) (w 0x113419f806d0ef2 0x17542a086d5118e 0x2c6c0c684bd0976 0x3160c6837b031a)) (q (w 0x217a0c6c7170ae5 0xbcc2b641f388fe 0x82c389433f88a6 0x1154387856e88a7) (w 0x22c43f044558e2e 0x12f6426829a8977 0x1e1c265c3e70eed 0xb1426b89a68bab))) (q (q (w 0xb7c4458625144a 0x1be61dd87d88d97 0x1f7c5c388cf0f99 0xeec436890a90f3) (w 0x209a48fc34910db 0xf2c2da46f98df2 0x2af42ae45b580da 0x259e1cc8b0e92c3)) (q (w 0x2af24bfcb4f0fad 0x269e2ae856105be 0x26c60bd817f023d 0x27ce423823305f1) (w 0x2ed2564c39b0dc5 0x219c3d54add8762 0xeec3e14afb9022 0x2892587c8250fae)))) (q (q (q (w 0x18a613a82df0c52 0x109e21389670dc5 0x1fbc3e6891f0f71 0x1f1c48f87da92cf) (w 0x1fda48fc7ed0ffa 0x11c3a84b118a2e 0x242c3b888568ea3 0x1dfc42b4b17976e)) (q (w 0x2edc28d8b170692 0x6840214b1788fe 0x2d40d480028087 0xe1978289050e) (w 0x1e7258cc32f0ea1 0x11b458b4b3390da 0x166441f87731452 0x1c24463889310fa))) (q (q (w 0x1d44328864f0cb2 0xd2423f8b3302a6 0x9d45094153865e 0x22fc0a987b30f36) (w 0x11fc2be834912ce 0x21ec541812882a7 0x13c4463888b0e16 0xeec3c483470c32)) (q (w 0x1f3c197827510da 0x1eec3bf874f0ffe 0x18620a9c47f02a6 0x54c5c287cb169e) (w 0x12cc1fb88b508fe 0x54e06284b50afa 0x4743a8c893139d 0x1e7c06986a50576))))) (q (q (q (q (w 0xd2419789370936 0x1f7c3ee81c30cfe 0x54c3e487e10f6a 0x15f425a8053116a) (w 0x31423f84b307ee 0x33415d86e082a7 0x54e1f881528dc3 0xfdc40b88b5123d)) (q (w 0x11fc25984b50afa 0x274a0a9c153018a 0x203c3d480db0c3e 0x2e7230fc7e504ea) (w 0x187a436c7890c26 0xfdc45a87d3117e 0xcbc25a87bf0afa 0x54c25987f51006))) (q (q (w 0xa2a0a9c3f1018a 0x247e0d4861f816a 0x1f5c4bf86190775 0x2c9418149378f86) (w 0x293c44389ed02fe 0x184c2c3848e92cf 0x11b437588431272 0x1e3c4038a250a36)) (q (w 0x11fc40987290ebe 0x259c26b85130b0f 0xffc1fe8a11032a 0x24de289893692cf) (w 0x54c58f847f12ce 0x8cc5784967818a 0x135c59584cf1592 0xb7c436827b0b0e)))) (q (q (q (w 0x201c3fc832f0006 0x259c15c84b908fe 0x144c0a98b1f018a 0x8cc0a98b1c8467) (w 0x8cc0a98b668467 0x8dc11c828c8467 0x8ce1fb82328b0f 0x8ca436c017165d)) (q (w 0xf2c286423387e2 0x201c19787f892cf 0xf5450a497f891e 0x1664034830d139f) (w 0x1bb437884270d86 0x1efc16f8267144a 0x54c41284e70fca 0x136a509c2331052))) (q (q (w 0x11b437881710b32 0x289421f843d0a2a 0x284c25c87f5127a 0x31427383f7101e) (w 0x20a440187e5104a 0x54c58d81530466 0x11ec2da415387e2 0x15ac00783bf078a)) (q (w 0x8ce2bc844d1132 0x101a0a9c153018a 0x16d6197847b93ae 0x16d24ebc65506e5) (w 0xaf42aa45b588fe 0x2b40ab80d0857b 0x2c244fd848e81a3 0x11fc3088869065e)))))) (q (q (q (q (q (w 0x2754021885c93f7 0x25242ec3ff07fa 0x27dc1dd49d584ea 0x54c2a743bb84ea) (w 0x7d429c4a138afa 0x11d40b08193010e 0x7d62be83eb08fa 0x280c1c28317078d)) (q (w 0xfac5838475022a 0x223c49b43c78afa 0x18dc23f8a1302a6 0x9d4433488f82a6) (w 0x1f4c157885c926f 0x157c375861b126e 0x203c3d484e705be 0x280e509888f104a))) (q (q (w 0x166455382bd0f7d 0x20942738a250de2 0x284c0a98a03111e 0x15461578550911f) (w 0x284c4478b1f0fc9 0xf1c0fa488f87ee 0x1f6a0fac57d0aae 0x1ff44fd82750aa2)) (q (w 0x205c414857d03ea 0x202c3f6815316d2 0x54c01783f7111e 0xf1e1208a6483eb) (w 0x25021d3c3a71461 0x84c032455183b6 0x155e0378ad280cb 0x2972447c21315b5)))) (q (q (q (w 0x279c4b549418032 0x27ee0488a0092d7 0x271209dcb6b0275 0x279c19949c58126) (w 0xb64f3802c8667 0x10820cec9e70339 0x10862bd8503110a 0x250a281c3f710b9)) (q (w 0xb84534485d8af2 0x25961f589649287 0x123a500c18f08f1 0x5c3484a038efa) (w 0x14c2348c0150032 0x16ec05f4a1387d6 0x175c16d899a8b77 0x121450e85890b42))) (q (q (w 0xe74109807e8baf 0x28c625985549337 0x15aa25cc4b90579 0x844586433f867e) (w 0x201c2878804949f 0x299613c858894bb 0x101c13c82771489 0xcfa522c66f0c26)) (q (w 0x3c446f445588aa 0xbec17e894091bf 0x29a617d8ab69283 0x22ce44388cb1165) (w 0x1fd255bcb0f0fd1 0x1a0c16a4ad39622 0x9b40e981fa8d07 0x1d6c3c5885683a7))))) (q (q (q (q (w 0x1ac286426d8e4a 0x27bc1794adb80da 0x15e42268899067e 0x11dc1dc83a0867f) (w 0xffc1a0807e9133 0x1f4a4f7c3fd026e 0x223c16a4a499492 0x2c8c4c5899b15e3)) (q (w 0x109c1fe813707fe 0x2daa213c33f13de 0x2c6a44cc1371132 0x5bc1854427884e) (w 0x140c25f8a809317 0x28444f682af039e 0xe6c26a49ef87fe 0x284410989ef1282))) (q (q (w 0x27be58d83fd07fe 0x1354447842d0d05 0x2844109874d060a 0x27bc58d83fd07fe) (w 0x144c3d64427884e 0x15e422a488f8f52 0x286c25f854e88ab 0x109e21381f493df)) (q (w 0x109c50dc57d1259 0x8bc11c82d09503 0x2204213422f8132 0xe844cd84ce8473) (w 0xe8609b83ff16d6 0x2daa583c17b08f9 0x14dc1768b4510b6 0x8bc16989f505ae)))) (q (q (q (w 0x216e2be8b07026e 0x2d144fac23f1711 0x11d429b844b089e 0x216c18283ff045e) (w 0x2a945b0422f8afa 0x4dc1d082d5089e 0x145c34a43a194d6 0x6400b8aaf0e0a)) (q (w 0x14ac1d08305002a 0x8e411783e907c6 0x109c2be8a81116a 0x14dc1e382d0845f) (w 0x11d45a2820504d6 0x2a945af42058afa 0xb4c16881330272 0x29ac1f482048473))) (q (q (w 0x1ac4fa42058472 0x14cc53585b90e26 0xefc217426b92a6 0xb3653582cd078e) (w 0x1c4c5af823f1745 0x2bfc5028257059a 0x2a042be8205149e 0xe86213878d045e)) (q (w 0x212c2ea806710ad 0x2dbc2368a83138e 0x19dc2cb86570dda 0x21ec34b869f10d2) (w 0x2c9c3c88ad316da 0x16e410c8b390352 0xe841f4852b14d6 0x94c12b826b149e))))))) (q (q (q (q (q (q (w 0x8bc122878d040a 0x7d4213857d1502 0x8be0bd8898840b 0x11da135c8910409) (w 0x1e6414581118222 0xbac22583e5151e 0xa84151823914d6 0x221a1d0c205055e)) (q (w 0xa240d084290222 0x84c166828705aa 0xe6c2818b2d099a 0x143c4174111855e) (w 0x2c6a281c833084f 0xe844a083df0222 0x2842088c26b040a 0x2c6c1ff83fd0e9a))) (q (q (w 0xffc4cd8b6a84d7 0x2d1c4298305168a 0x95c26a43a1964a 0x112c1cc8b6b060a) (w 0x1ac22989f48b73 0xe842dc8a6b0a1a 0x4441358b1b08aa 0xfdc0fa820515a2)) (q (w 0x7d61e8849c8223 0x12945a681a516fd 0x9ae4c087f6840b 0x1ba21d0c8cb093d) (w 0xb52229c3fd07fe 0xf4448c4455840e 0x17561cd88748b73 0x29aa229c4530221)))) (q (q (q (w 0x4dc16a82cd132a 0x114c3a682130742 0x4dc57842cd8222 0xd8c5a684530426) (w 0x7c16684ad07ee 0xb3608884530036 0xe863fc850f0fed 0x2974135c6ff04d5)) (q (w 0xe1a374c6eb1272 0xf945be813b0e6e 0xbb41408a670896 0xd8c2aa801b14d6) (w 0x114c00f82cd093a 0x127a09dc11107ee 0x69424f42818342 0xa045be813705aa))) (q (q (w 0x4ee22981110276 0x6a428186e90abd 0x12b419f82cd1652 0xa0616c81110276) (w 0x814535844b045d 0xb3400d828116fa 0x44409d84ad06c6 0x8161fb8453003e)) (q (w 0xb52117c1a10949 0x8bc5be813716e6 0x4ec2568363040a 0xfdc229801f0222) (w 0x82c27d84ce8277 0x444441813a840b 0x8be2ea8b2c8277 0x13a140cb2d0275))))) (q (q (q (q (w 0x15545598477022a 0x29aa08ac35907be 0x141408a833d07ba 0xc1416b894f0852) (w 0x7d40e881d9034a 0x224043833f093e 0x7c088813b045e 0x7645bc41158502)) (q (w 0x2e2c16a8305047a 0x7d65a28429040e 0x25c2166c39307b9 0x10bc14382890366) (w 0x8e418285b9055e 0x14140fa82cd14d6 0xcfc08a84af16ee 0x4ec1178089010e))) (q (q (w 0x456140801f0222 0x14e4298823b1745 0x454253857d07c6 0x127a08ac1110276) (w 0x239c00b413b84aa 0x8be15d86d083eb 0xaca11ccaef0db1 0x24f43fb423b895e)) (q (w 0x253430c42818a1e 0x137441a42b385be 0x230c3db42cd905a 0xcfe54c8540867b) (w 0x7f21eec55b0611 0xa8a0fec26f036a 0x6a459a4429855a 0x13ee0268a7888a7)))) (q (q (q (w 0x133a282c1cf0551 0x23fc3fc425184a2 0x17561a184a28a73 0x1f7a374c4811079) (w 0xe40704713944a 0x19ce339845a81c3 0xc2239bc2db10a9 0x2e9c12f885505b6)) (q (w 0x216e19787fa90a7 0x295a44cc32f11b5 0x236c4a0c1a9016a 0x1fe4240832f123a) (w 0x254e111885e929b 0xf401c8a370e9d 0xe420c874e932b 0x3b4214499b807a))) (q (q (w 0x85e11882168853 0xa5a118c0b51661 0x27d62d2858901ba 0x250a508c1a503b9) (w 0x1062170c2e11742 0xc741b149438c2a 0x59e0b38b5e863b 0x1b5248dc4af1235)) (q (w 0xa52527c54316ea 0x26b41874a818d3a 0x1a2547c267037e 0x13b451949c5938a) (w 0x5400b86949467 0xf5403446958032 0x5b40a089ac9533 0x25bc49f867282db)))))) (q (q (q (q (q (w 0x21b600c886c8ce7 0x290a577c85b1011 0x8fc0384a438af6 0x2bc61448a6d019e) (w 0x15ac57fc45d001d 0x482583c5790ada 0x2b5606782bb15aa 0x2146050814d10a1)) (q (w 0x2c260d881cf03f1 0x2aca020c04101fa 0x73400b804106ae 0x2e5a020c01f0362) (w 0x736184830b04ba 0x26041abc91f0815 0x2c3619788c71126 0x1182587c3390825))) (q (q (w 0xbc44424461878e 0x14a178c56d0ad6 0x10c143437986f2 0x13fc442456b87f2) (w 0x13a45464b118ade 0x2c5e15c8552951b 0x3b40c580c9022d 0x62e19787fc822f)) (q (w 0x203258eca550816 0x137440d4b238de6 0x2cfc14d4b259042 0x1d243ed4b2d919e) (w 0x29d653a87da8e93 0x8e2597c0a30b89 0x25ba055c6d90156 0xb7439b423995b2)))) (q (q (q (w 0xb5c176813c8e6f 0xb5e0d28305129e 0x2404f838d15c1 0x2fc0508a208013) (w 0x5341d9858d0b7e 0x296c2ae8407045a 0x27aa4a7c88b1126 0xa5c13b829b037e)) (q (w 0x11f40b0819295b3 0x1040224b3388ea 0x13415b80ef01d6 0xd6c18d8ab28083) (w 0x2ace3c6867c81d7 0x17ce035820b0be5 0x27f2438c8710999 0x11645444b398966))) (q (q (w 0x2ce659c86909513 0x2d164b7893f110d 0x2a0c23583470d01 0x21a445786eb1216) (w 0x19c4337827910fa 0x101c2da84f10cd6 0x22c01a843511e2 0x6400b80150c5e)) (q (w 0x2aca340c47f065e 0x5c00a85b504ea 0xeec33e4ab38032 0x15dc559843114b2) (w 0x12d422d86810d72 0x2abc23f8b450d8a 0x220425381110eca 0x5c00c80150d92))))) (q (q (q (q (w 0x15de2be88be896b 0x116c33f8883155d 0x2bd42bb86871436 0x2d1436284b507de) (w 0x54022803f1672 0x8225ac0170032 0x6425a86818dee 0x2aba25ac017002a)) (q (w 0x1c3c58846878a26 0x12d42a08b8e8d73 0xfac25b83848def 0x24fc25584a28e1f) (w 0x5c00c8015008a 0x14cc16c89b68947 0x15ec22680c50ae2 0x145c34a84f710e2))) (q (q (w 0x166425a84a3155e 0x15ec00c86f70dbe 0x24fc252868689ef 0x6427b8021008a) (w 0x2aba010c017002a 0x143c28b886d0946 0x25bc20e8af489ef 0x5c00c8015008a)) (q (w 0x9dc1a584188ae3 0x213443380db04f2 0x1b439c46878cee 0x15c423386630e0a) (w 0x5427b86950486 0x5b2121c019002e 0xc2c163858f0d0e 0x9d416f86fd147e)))) (q (q (q (w 0xa9c36282430cfa 0x54317808b006a 0x18944458019002e 0x1b7c2cc884d0daa) (w 0x2abc28d86f70da6 0x860108ab50946 0x78401086730609 0x5c00c80150d02)) (q (w 0x90e35c82f08043 0xa9e022896f0839 0xa9a178c0471731 0xa9e00c8015002e) (w 0x6242d08261061d 0x1b544498a291396 0x1b7c2cc86db0caa 0xfc436444a38a96))) (q (q (w 0x195404582f10946 0x119c33185ad0db6 0x2bd423685a70bc6 0xd43178513054e) (w 0x146c00c8017002a 0x2e3c010845b0a96 0xfac53c4021896a 0x21b401f80210d22)) (q (w 0x2bd42338663018a 0x5c00c8513054e 0x8624c84b5002a 0x841a489fd0d21) (w 0x2bd42338663018a 0xfc289886d054e 0x5c25a8499008a 0x2aba00ac019002a)))))))))) (q (q (q (q (w 0x215200ac015155a 0x138c2ae40179466 0xc141694019887a 0x1a9a010c13d0d06) (w 0x1c40b381650346 0xf2c0ad8235122a 0xd6177856d0ade 0xfe03581650d4d)) (q (w 0x1c44ac80ad0aad 0xf2c00d803f12b6 0xfe177856d0ade 0xfc01a84510229) (w 0xd62bc82ef0ade 0x1e8201fc50f1021 0x2241824045865e 0x15bc22f895a80d7))) (q (q (w 0x161409582c68117 0x1061a98040815b 0x11da0adc0c905f1 0x1343874165831e) (w 0x8d6156896c82cf 0xa9e3f082750f9d 0x1574228c3ad00d1 0x1af42788a3d0a3a)) (q (w 0x222c421805b10aa 0x128e1ac873488b7 0x12d627c83e90a61 0x23ca27bc2b3119d) (w 0xee42664531886a 0x15b656b88168aaf 0x15c636a888b0aba 0x20604180810029)))) (q (w 0x19dc23386f30831 0x1fe03f80808107 0x20640d88f71039 0x1fa20cc50f1061) (w 0x12721fec3ff07fa 0x1ffc3bf159a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18791727109),(1,846777891592773705),(2,3252519),(4,7018530801072249300242270936801299),(6,14794586003383372529668),(7,16980213949),(8,162738928459817),(9,1153058409979240617),(10,13825851550),(11,7971927846448064575568172619530244),(12,1711436585058869325),(16,65893393987042201293783186),(17,968378385838825631),(22,59152836567704570843141095777907113990),(23,16980582632),(24,132506654793897),(25,162730741145638),(26,16980582587),(31,128657222672470),(32,574469165813545554062035067031),(33,106663836426386),(34,900803494062628888),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(45,1841997538375368710),(46,3219739),(49,15089778950057228369924),(50,8744815139666842198179),(51,1531292598487588937),(52,1657386792527724585),(53,113812272758942),(56,13691617436),(61,1823983139865886726),(62,163425616602532670644250787844),(63,13020446866),(64,8855491117548277809188),(65,15237992489668615790662),(69,140754468823228),(74,441400595929514009),(75,68727597834285),(76,97318457409704),(77,25568968736),(83,10404224894390134603803),(84,15827531609519291531283),(85,7822248241954135670935),(86,65304694194874575520750521399432495108),(95,1243008891927830546),(96,1243039678521843730),(98,136355080093915),(104,116558635663509),(112,16322195800373459641581584),(113,10256777031044749778962),(114,1252047979033092119),(115,873787398823288983),(116,873798943896707223),(117,70126220901801027553501320),(123,819742003801809042),(124,963857191877664914),(125,963870386017198226),(126,963870386419851410),(136,136904634491092),(138,136903896236219),(139,6789226065278635548808),(148,188186834760201105790816354310),(151,777511577262185825677240156188),(157,127558852403371),(162,37783396483962196598063108),(169,128108541468858),(173,9298010295745312399509),(178,120960239001753),(179,1085478024403820697),(182,1697249088413999693830),(184,69516998105931077694767132),(196,1297054836638056472),(197,1135017065582338117),(198,1139539913106489500),(201,88521290514584),(203,195720317820963),(206,484613600270941458166625760434628843405318),(215,1315075283132653602),(219,94569275629730),(221,170427993628707),(224,208915598770221),(227,10846928735012546469922),(228,10847144907794660253730),(229,10847144912193109418018),(230,53170661443092616854134032089101680644),(233,72846340749794557503545480),(238,819750800968704162),(239,1035923583082487970),(244,196819494158374),(245,1333099027826548774),(246,3800335546501367627784),(249,66527702081572),(250,1044962120968724638),(254,8892375579808234807432),(258,132506923262125),(262,7600900822769125843102),(263,1058459173606678686),(266,102266125508775),(267,1053937981793280162),(270,1342130966160039973),(272,14020939695025690132525),(273,21475205157),(274,117109331099801),(279,136904701452441),(280,103365435662357),(281,139104932815034),(282,118210252169369),(284,72846303932862655343345815),(285,136904701305001),(289,140754468823227),(291,1477242805352472646),(293,3473529),(296,129758144110767),(303,279797420276984662688115245060),(308,11216124826914795126824),(309,107603031922717144818294820),(310,70726071499498296545886236),(312,1080978823360118984),(313,131954214576300),(319,1711436585126027349),(320,8633977015148605046869),(321,14295179350),(329,66524144779286),(332,11437373169107428753427),(334,1396148323769171990),(339,963872587053187123),(345,170982447611963),(350,136904768299161),(353,3252551),(356,11585618256998301130778),(358,1135043461243666541),(363,539798381125891344755535888530),(368,960756323050513455011801989124),(376,54500619637817563410937466569820864518),(377,139101912670395),(383,12819316918),(384,131957302050973),(394,15680173856103229587523),(396,13624737989),(398,963883583579685063),(401,115708633899865784369771796588578694283268),(403,25502392365),(409,881445952067738188455189225500),(413,112163609419970),(414,11806817019466147758140),(415,66527702081604),(416,1058450378587398298),(421,2089303612203088261587729672962052),(422,1468220762355195970),(423,1468229558448218178),(424,1468229559387742274),(427,1531325034080534565),(433,963883583378350274),(434,1035941177416278210),(435,1035945575865442498),(444,128106460676233),(445,136355549855864),(447,563012082405703748),(464,131957100445768),(467,181425458995269),(475,128452353245149422426865732),(477,463924641648795689),(480,1711499815500619836),(481,1153053459828244640),(483,15906611389),(492,184723389907016),(493,184725470322764),(494,1441220607550922800),(499,1477298332434505745),(502,138554572243051),(510,1794210),(511,1067480670539563211),(512,119861130461347),(524,136355548954731),(528,2072817),(531,138554169589873),(532,104465886863513),(533,9150512907099087233144),(544,21475328017),(552,13577312604387992510505),(553,112162736603173),(554,846779545894019226),(555,14832804012),(557,4650206290309080029889496249495130301203005444),(560,1153060607660564669),(562,1711436585126027341),(573,441403346721996850),(579,229255355883570),(592,1044962120432017571),(593,132506654990537),(602,1153054011530477773),(604,136902687924377),(605,14020489368602487259222),(606,227052842434582),(608,10330559504839807803414),(611,10994705349585723023394),(613,1477298338944311313),(621,175930249977901),(635,563009331009085478),(637,574473699359187614264108327065),(640,136901815509155),(641,138554573144188),(642,855784545857069206),(643,21475729453),(644,1040435979809480854),(660,954852741670437013),(662,132507057750176),(663,1414184712846925866),(664,563016481123295317),(668,107603253283638882507440213),(670,28723396658),(680,8523364145387386757278),(683,129758144372941),(689,1711436585461579836),(690,1477227412391010374),(693,968377286327066770),(694,138553096585340),(696,13909980058544228892764),(698,1139543212715376828),(699,16712081561),(704,14351864145614343290884),(705,486442641530585108),(706,14499438098204019703812),(707,11879686292),(708,14647012050793696116740),(709,2695465),(710,14794631044877875544068),(711,3320801268126453989382),(712,66526628192329),(713,3449209),(714,441403346722037796),(715,3514709),(716,3547457),(717,68727597834332),(719,3252489),(720,14315015698961427202052),(721,188180185373013794954013704196),(722,14610163604140780027908),(723,1805968741356404742),(724,14942204997467551956996),(725,129660688624812113319378964),(726,1751925545827958790),(727,3121493),(728,3383611),(729,14905230450025941975058),(730,463921344858890290),(731,3187039),(732,1040445327000658083),(733,1747412050193326098),(734,3252501),(736,3186967),(737,13909205359683929710617),(738,6287759919443349746060636824141830),(741,3449113),(742,933444572722413705096765423620),(743,3514649),(744,2793753),(745,3186971),(746,127558852329543),(747,28683073642020578131875751797128059012075118182404),(749,15385025950923876761667),(750,126034501605920164077453380),(754,3350817),(756,3219749),(757,3252517),(759,3186983),(761,139103993028781),(765,3449129),(766,3547433),(768,66527366266918),(769,3186987),(770,3219755),(771,2433145),(776,28454961202),(777,28253634610),(778,3514711),(779,22818750469),(781,3449143),(783,12349374485),(784,3547447),(785,14429634631),(786,3416379),(788,563009331009085466),(789,3219773),(790,307032101584110996091390001156),(795,16712007863),(796,1445695617258520584),(797,486442641530626068),(798,3383643),(799,3416411),(800,27985199154),(801,3219787),(802,162730875363336),(803,3187015),(805,3088753),(809,3449161),(810,3481929),(811,3514697),(813,3187019),(814,3219805),(816,3219821),(822,9150544430646875717796),(823,3449173),(827,3383639),(828,15533203472176424345622),(831,3800421132487614603289),(833,103366643802266),(837,307037240588836579333829165060),(838,8892371085556134215816),(844,208915598811195),(845,1603343596327903268),(846,15571148839),(849,1558357077675171866),(852,3481959),(855,3416427),(857,1058448727910678691),(859,2515296122368746694291070814126084),(861,33853834118345696089341958),(865,3481969),(867,441399497290301460),(869,1878130245618851890),(870,21475229727),(871,15772237997),(872,136904701452472),(875,127008023060630),(876,101166345371796),(880,75263528436841001277137032),(881,1135039063264952522),(883,68727060521001),(884,8121049138),(889,8043600154838470156311),(890,23892639749),(892,93700901641122298884218921),(893,1603418372716699653),(895,195721459228708),(896,93700237486280254487330902),(897,66528037658692),(899,101561870416186148748034056),(901,229254751510547),(905,14020480361403232649300),(907,139104127639708),(909,831994842449396930543895257113),(911,131957099831405),(913,68726724984880),(915,195720318378052),(917,186923151433795),(919,1035932928931324066),(921,1711436583582261277),(922,132506654941382),(923,14499483149046451929092),(926,1085496715363246236),(928,127006881996963),(930,10920801280799883427865),(932,1135035761172521014),(934,129205368479907),(936,229258174308420),(938,126458065084500),(940,186923151433805),(942,1333157302144147464),(944,6612365143110770136720751884181513),(948,140754199961753),(950,981901827359596693),(953,1603350193397932105),(956,139104060408012),(958,1441290983744348269),(960,158331889221656),(962,140754200355017),(964,59380205125682),(966,16980517051),(968,15705358435),(970,238048294338592),(972,954864287079399575),(1051,1044962120431902883),(1052,2941285),(1053,129758144274627),(1054,8120975410),(1055,68726389317673),(1056,187475122028636),(1057,1765436344710070278),(1058,163421989087109479419942584324),(1059,129205301231772),(1060,3375225),(1061,22817710085),(1062,3383607),(1063,4464440851153048338457),(1064,12629004750034642023317240070635831300),(1065,7971779290015207694928555800576004),(1066,14499483139698522718212),(1067,188180790241751971889674240004),(1068,130305819607204),(1069,1117002666804420677),(1070,16980582613),(1071,66527702040612),(1072,229254349103124),(1073,9150666053127594803268),(1074,1396172513025081385),(1075,1396163716932059161),(1076,3481957),(1077,486442641530626098),(1079,3088741),(1081,132507057873052),(1082,129206173786275),(1083,1769969080590188548),(1084,93699573277390611413786708),(1085,1603335349118509092),(1086,3383655),(1087,970644126849359521332597170201),(1089,16712081639),(1090,16980353196),(1091,136901479940246),(1092,12349350045),(1093,3416445),(1094,10920981438528873594905),(1095,131956831617048),(1096,16711753897),(1097,3416405),(1098,12581008259530182959129),(1099,2924885),(1100,66526158331924),(1101,1783450743219552262),(1102,27716763698),(1103,3407993),(1104,959367886438342792),(1105,66526628192324),(1106,1765467680791461894),(1107,127005875314838),(1108,16711999657),(1109,68727597662267),(1110,68727597662268),(1111,3481897),(1112,208915598639163),(1113,1121509569195131030),(1114,17181909175),(1115,16980582583),(1116,16712007833),(1117,3088705),(1118,140754200436937),(1119,17181909145),(1120,4464440851152175808532),(1121,175929444237353),(1122,11807213269707332485144),(1123,3416421),(1124,99135717566478937183559705),(1125,113262516822174),(1126,132506655056073),(1127,170428262178854),(1128,127558852468905),(1129,128651249950725),(1130,1040432681274597526),(1131,1396242891365900343),(1132,118211393167510),(1133,66526158290964),(1134,14228070405),(1135,7932928714643200041113),(1136,1044962120633270430),(1137,10330505466592283009044),(1138,732949363068065809792615391240),(1139,127558852403363),(1140,1135028616562311324),(1141,70126220762173494508462216),(1142,14228742341),(1143,196269000269892),(1144,486445390779555913),(1145,68727597793372),(1146,196271215050844),(1148,110512261275801),(1149,1342104577746755618),(1150,66527702040644),(1151,1603340847549161545),(1152,7342970121430263954332955709898786),(1153,1540278906014588953),(1154,109409527980070),(1155,208915598762044),(1156,195720251088973),(1157,13208332681418425950249),(1158,1315105519970877477),(1159,1477228511432826888),(1160,1603340847549096009),(1161,1603340297793282121),(1163,136901815623844),(1164,127006882062499),(1165,140754200354985),(1166,544989436686442532),(1167,12348334101),(1168,186923151433801),(1169,66526628192276),(1170,3088727),(1171,1333127614860410888),(1172,103912238424156),(1173,9187518998432739565704),(1174,140754200436905),(1175,1711436585461702748),(1176,127558852354211),(1177,175929444081696),(1178,1053944575775555645),(1179,1396163717200535577),(1180,3449189),(1181,563009333223923780),(1182,563012082002993225),(1184,139100770574357),(1185,235851083202582),(1186,1414163272303042586),(1187,1040435979876753577),(1188,1080980467190964308),(1189,1058450378654703779),(1190,626470202807119165991548706901),(1191,8458074317541219453231778599403524),(1192,1053958868621434964),(1193,1441218408460599341),(1194,207266331369532),(1195,170427993702447),(1196,8744810636617775857818),(1197,1153060608599883932),(1198,68727597793340),(1199,119860995219540),(1200,14020606462192798892090),(1201,8560329699926614810820),(1202,8892375589155761365145),(1203,1135039063399309484),(1204,127008023109798),(1205,107605171330660042675683368),(1206,968378385838825625),(1208,112161730027669),(1209,186923084324941),(1210,208915598811181),(1211,12101424440460393652249),(1212,10920801280799883444249),(1213,116560581918872),(1214,6198790603742216781847),(1215,107603253337730456816025698),(1216,1603340846676647972),(1217,162730875363364),(1218,136355146301539),(1219,162730472669201),(1220,186922681573396),(1221,21475328031),(1222,1477227411921223688),(1223,1261054626854281224),(1224,136355147202680),(1225,196271215050812),(1226,14362288135),(1227,1053959968133062742),(1228,230284051237417362433687814148),(1229,22952984583),(1230,131955623256148),(1231,131956832108628),(1232,208915598368813),(1233,170428262178838),(1234,1603350193733214249),(1235,1711499812279394396),(1236,270248416926629930),(1237,127006882062511),(1238,13903864545800483934175238),(1239,12101392913613734617113),(1240,860288694569083016),(1241,11584821018158222712851),(1242,6653437517734143589997608339578905),(1244,3121463),(1245,10256777031044749778965),(1246,9777116656828877504516),(1247,11807213270257088299032),(1248,89470250856639041773010968),(1249,12433447803443052937220),(1250,940945655644488539371148222468),(1251,22951944199),(1252,27716837426),(1254,1603343596932210761),(1255,14764613665),(1256,117661368910023),(1257,767592345487607828259956736041),(1258,441400596197990425),(1259,1914073826997075976),(1260,1657393389933035568),(1261,202318529044497),(1262,209462669942804),(1263,121510330073178),(1264,126458199416918),(1265,180333329285137),(1266,195717969240100),(1267,23891640325),(1268,1540278906216013846),(1269,188180185631299740482142339076),(1270,136901949841574),(1271,9445854494003337691289),(1272,1441220603456757785),(1273,1135036311398727836),(1274,3456733936664939808702380907061659251607912452),(1275,20871659570),(1276,209464213651524),(1277,215507567648774),(1279,53879761158166),(1280,140752253608089),(1281,107606205001440830249779268),(1282,138554371817629),(1283,117110606332057),(1284,136903493386393),(1285,25569280050),(1286,1724175665335251888982071854546948),(1287,75264155630656303249506470),(1288,819750801170038951),(1289,1153054011597586633),(1290,14765654049),(1291,245135098992517561557031370756),(1292,1333127614860410916),(1293,16712081577),(1294,1751954682080706564),(1295,1396163716931960857),(1296,1878069770264944690),(1297,129758144192687),(1298,208915598770235),(1299,186922681475101),(1300,186938452254749),(1301,186922681638989),(1302,21475229725),(1303,103912238424172),(1304,136905372541112),(1305,1711436585461522509),(1306,1085495067035598984),(1307,66526292525078),(1308,1396146124410314777),(1309,856739739850376759401481732117),(1310,229256563843149),(1311,170427993702431),(1312,75264229494189392565485730),(1313,139104395952329),(1314,1042465502581863159756377604100),(1315,136904701313193),(1316,131956831862838),(1317,140754468823260),(1318,14647174186978827886626),(1319,1080992561818968124),(1320,1135028614817333420),(1321,1085497268139327537),(1322,1531292598890307604),(1323,139100771614868),(1325,1711436583985127484),(1326,131957100544084),(1327,120960574455877),(1328,131956832125014),(1329,208915598630941),(1330,119988322814695694584037380),(1331,16711622793),(1332,842274297670394025),(1333,13691756731),(1334,112162736898212),(1335,1062978718233223331),(1336,954870333856481429),(1337,8486331036854419472534),(1338,1135009372893061174),(1339,175930249420841),(1341,968377284984799384),(1342,1531292598890307652),(1343,14758836437238692413464),(1344,1396243443336273970),(1345,208915598581789),(1346,1067465274155147428),(1347,175928102060061),(1348,1153060609002922197),(1349,126457461932231),(1350,14315182367881767813124),(1351,53171411879867644804934229771493179398),(1352,229260523446379),(1353,11216124833512066236456),(1354,66526628192333),(1355,990909029701714068),(1356,1657439569421631529),(1357,855785096552456355),(1358,229254349103172),(1359,117110606168217),(1360,129758144192675),(1361,139104060407995),(1362,11476992165),(1363,1441220607819079721),(1364,69521056876091378421235864),(1365,118209782268057),(1368,131954952347757),(1371,93700606493219322716291184),(1372,4612194979067525242953),(1373,195720318345284),(1374,1080966173539803194),(1375,563009333626634290),(1376,8560329682881567023240),(1377,97318457401512),(1378,9445813950609964499144),(1379,846777346266767518),(1380,9298240006267497734348),(1381,136904701190310),(1382,119860459299015),(1383,1135028614817333413),(1384,16712081609),(1385,128658297126984),(1386,1121513415740956808),(1388,51509126435982978425227172775960117252),(1389,138554573168797),(1390,195719647174733),(1391,129206173778087),(1392,12765709898993914953754),(1393,1040432681274646678),(1394,103366442328217),(1395,1751959080932605958),(1396,8892393620597372215465),(1397,1044962120633344158),(1398,92370051023005),(1399,1117009269243183173),(1400,8744716069821761413304),(1401,8560226109437932535960),(1403,1541577033660542834189602104852484),(1404,127006345191593),(1405,93700385060214147364872242),(1406,1441314611499704328),(1407,16980353213),(1408,127008023011494),(1409,8523364145387923792055),(1410,846777896626626708),(1411,16980582636),(1412,8560118013149324796040),(1413,9298194960917522522197),(1414,1878102206931705929),(1415,990909029768831124),(1417,230284051237439880431824666628),(1418,195724143591492),(1419,17181909161),(1420,5192893576766739312187441661943833),(1421,16108044518),(1422,12544920987185862844436),(1423,131953878425658),(1424,13893099706),(1425,8043744286523381202967),(1426,1135035763588440154),(1427,138554170458236),(1428,138554573144173),(1429,138552223965370),(1430,11437945198284961669158),(1431,51509329260079921119742250961256710150),(1432,103365435662484),(1433,140751448293528),(1434,112162736734356),(1435,96725281693995599369928735),(1437,128656149364835),(1438,100616321048724),(1439,7896044216645155479575),(1440,93699647064350406195208242),(1441,100616656683156),(1443,129758144192685),(1444,1711496513744511068),(1445,9150404808061968646292),(1448,1116992771199557683),(1449,66526158290973),(1450,103366375317668),(1452,1441203012076175389),(1453,927842140230459543),(1454,8486470661089399423126),(1457,1040435979876753583),(1458,209464213725252),(1459,138554572243047),(1460,138554573111420),(1462,128658297225300),(1463,128658297241686),(1464,255038619306809616453037244420),(1469,1040444774828761246),(1470,8523323606392395554974),(1472,208915598516284),(1473,138554169589859),(1474,93700237423229859704143944),(1481,927846539149631651),(1485,153933708468232),(1487,846777896022548633),(1490,10805797016),(1491,2621457),(1492,1603350193397997645),(1494,128657558159446),(1496,1711554783766814749),(1499,196819494387719),(1500,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471972,get4 s2471972 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471972 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdf2317c50f0f55 0xb5219bc355066e 0x2e4191437d8426 0x29542038067017a) (w 0x9fc2d78a548647 0x1b640d982f88b5f 0x210a17ccb3d0512 0x14541638173015a)) (q (w 0xb440be8304815b 0x144c3fa466385aa 0x144c41446738ff2 0x22a33eca470af2) (w 0x1fa340ca4b15fe 0x342343c3fb07f2 0x84c343469187de 0xb5234ac2af0cc6))) (q (q (w 0xa1c1448aa50d22 0xefc1cf46918d2a 0xfdc1dfc4cf09aa 0x224108869587f2) (w 0x27dc46746918d22 0x21c03546a784ea 0x1ae6233881280d7 0x1bac26d8a83002d)) (q (w 0x12140e440178c6a 0x5e415446c588fe 0x27406046c982f6 0x4a060c10d021e) (w 0x250c29e40138afa 0xaf625782bc8a7b 0xa2237bc2bb15c9 0x2c1a37ec0c9055a)))) (q (q (q (w 0x1c16525808b078e 0x15d2387c2b7173d 0x143c3e0457588b2 0x1143d147398f86) (w 0x1d9626e87c0808b 0xf0c03681611589 0x203c233881882c3 0x1f4458c881890db)) (q (w 0x1ef43d387e31002 0xc7426a48718fe6 0x1a5212bc2571356 0x64a107c687041e) (w 0x17220b0c3c302c2 0x64e4c7843710c2 0x5860b0817b0785 0x1a521e1c57d097d))) (q (q (w 0x14544d645c980d6 0x16641878a2d08d6 0x6e446748618de2 0xfc408a82329103) (w 0x1eb44ea87d68467 0x22fa47bc7e91026 0x22a408849158af2 0x250e11d8110927f)) (q (w 0x1a1a4b7c993092d 0x1a1a4c9c35b0942 0x235615a80f111aa 0x2ca44198b6504fd) (w 0x207410785791056 0x63c1f7880707ee 0x154c08f841d06c2 0x201c19782bd00a6))))) (q (q (q (q (w 0x26ae36887f907de 0x1f5c16b86a70fd1 0x211c41584810372 0x6942b5828b02c6) (w 0x106c25287410342 0xfec46a89ab01de 0x1a9e15d868707ee 0xbe407e801b0db1)) (q (w 0x47408a8191031e 0x10d405a881d0242 0x201c19784070816 0x15e441987f90d4e) (w 0xaec5238053117e 0x2ac44b740fd845e 0x104c16c83210632 0x2cf42388a090352))) (q (q (w 0x3f406686e11142 0x15e4523883300a6 0x22fc353822f0576 0x486233881c81fb) (w 0xbe6353881307e2 0x178412e81890619 0x11b42d088550b5a 0x1fa44d382df087a)) (q (w 0x16643c7875f0e52 0x1bac1938a830cea 0x45409044718cde 0x201c45487c308e2) (w 0x3fc2bc883305f2 0x3f445f86a71026 0x15bc231895a81fb 0x118e48a883285f3)))) (q (q (q (w 0x18d4163816d0615 0x186430d851b0c4a 0x1d7c3eb8ab704ea 0x11c63f488250f1e) (w 0x22cc20e83791361 0x11c407882a311b2 0xb7c07e80ff1172 0x1ae423187e90576)) (q (w 0x11c61f8811086f3 0xde607e8379103a 0x8d453988d91725 0x48215ac2b501e2) (w 0xde415a881308e2 0x291444d412181fa 0x10d42b0846b0dd6 0x840428662856b))) (q (q (w 0xa1c37b80c3154a 0x267415a82d90512 0x20742338a6107de 0x11fc28d82bb08e2) (w 0xde43c7875f0e52 0x118c07e88250fae 0x1ae2010c4b90242 0x4861f8881d07de)) (q (w 0x204a15ac0cd1679 0xfbc370437987de 0x1354415446380a6 0x1a1c54581a50a2e) (w 0x204c0788aab083a 0x484088881d08ce 0x12e607e88250042 0x2cac42c84cf1635)))))) (q (q (q (q (q (w 0x10c0d282d70ad6 0xfec34383f90222 0x12fa021c089010e 0xa1a0d2c1a70362) (w 0x68c109828b02b6 0xaec02181a50412 0x3bc10740438d0e 0xfe40218365083a)) (q (w 0x2c6c23388130087 0x484088881d0972 0x48645c80fd0042 0x15e407e802113dd) (w 0x1ae440e40218242 0x56e58588028243 0x6961fa83f300fd 0x472058c0b101f5))) (q (q (w 0x1eb207dc0b501a6 0x5541be41a78042 0x119c40b415582be 0x10cc19588a282bf) (w 0x1f1c44687fc8413 0x6c07c42d79066 0x3de00d80f681f3 0x4f200dc01b0279)) (q (w 0x2bc03f401d803a 0x2ce059807e815f 0x1fa09cc13900fd 0x3cc03f40c38186) (w 0x4d609a807e81e7 0x290a03fc0c700fd 0x9c42840c788b2 0x64e05e8192827b)))) (q (q (q (w 0x692195c0390bad 0x253c52a436583b2 0x11b442b43f59126 0x28f45b843fb8a2a) (w 0x16822b5ca870973 0x15be541801915ce 0x10f445183b30ab9 0x175e2a286d51116)) (q (w 0x10fc33ac0bd1245 0x3be07786d68d4f 0x101c1978ad10fb9 0x1f7c21a86eb0cde) (w 0xe0c1f780ea8dc3 0x224402784ad06b6 0x1f7c55e827e81d7 0x13ac0d689808707))) (q (q (w 0x1bde12485ac89d7 0x22923a0cadd1529 0xc9c278885508d6 0x10d4370855d1506) (w 0x1d0c58f84210fda 0x1f8c3ef870d0eea 0x1fb2370c7e50222 0x15f445a4851916e)) (q (w 0x22de1f786e0914b 0x253e23383f10fc5 0x1b8637088b70fc2 0xbe617c84611495) (w 0x118620585d10215 0x4a22e8c0d70172 0x2234487897707ae 0x22de02388af0caa))))) (q (q (q (q (w 0x10cc3f682330fc5 0x27a4094495b887a 0x25de3f087750e86 0x231c2758a170925) (w 0x19ec4bb888d0bf2 0x1d0c230814f116e 0x220c3f4870d0eea 0x22fc3cf80470ba2)) (q (w 0x256c3f0832f0dc2 0x1b643a885f888c3 0x221c0dc81d903de 0x34c06d87c9055e) (w 0x22fc3cf804708c2 0x1fa43da82670fc2 0x118619786e11106 0x19ee376832707f5))) (q (q (w 0x19ec43484eb07f5 0x15e43f6843f087a 0x1c343ba874308c2 0x1f8437088830fd2) (w 0x5c42143fb8f6a 0x22a41fd87dc88c3 0xfdc3f143fb8dc2 0x1f9a33dc7ed086a)) (q (w 0x1fa42bc8a4b0a1e 0x10c433d86e11106 0x19e400b43fb87f6 0x1d0c23685151086) (w 0x1f24370870d0eea 0xfdc3f08b3f0cf7 0x1fb43e484350fc6 0x12b4117802f0c6e)))) (q (q (q (w 0x1b8444187e907f6 0xfec4a787de87f7 0xfec3ef83ef0fc2 0x1d460bf80f887f7) (w 0xd94446c2a1110e 0x22de15783ef034a 0xa2c2b481b314a1 0x103e0d2840f0512)) (q (w 0x22322b4c8b70dc1 0x104a446c2af03b2 0x15a43b480cd081e 0x15e4595440f855e) (w 0x14c11e8ad500e2 0xaf43b482b51412 0x22322b4c2af0da2 0x8f445481b707de))) (q (q (w 0x15a4157828b0512 0x103e20784110dc2 0xc3c51683d715ed 0x1b0c2cc8afd00d2) (w 0x1bac37686f10bf6 0x1fb455e89610a2a 0x1ed42bc8267008e 0x1dd43a188a90aa6)) (q (w 0x1fa43cf83fb0e1a 0x1b8436887dd1106 0x1da60c2830e8ad3 0xdfc495853b1681) (w 0x1b841eb83ab0fba 0x249a1d5c3d507f6 0x21540238843037e 0x1da453b83ab0666))))))) (q (q (q (q (q (q (w 0x1b0c2cc806913e2 0x1bc449c85fb0c36 0x2af44d386eb0dda 0xfec38687750e86) (w 0x99c3cf87c90806 0x103c3f687b50fd2 0x220c2b482b914ce 0x118a0dfc85d0dc2)) (q (w 0x103c0df82bd045e 0x220c37041bf8dc2 0x1fb433d87e88757 0x2cfc14883ab005e) (w 0x6fc3ef88b90fc2 0x3ac49e87dc881f 0x6fc3ef83fb0dc2 0x1fb420783ab0fd2))) (q (q (w 0x24f2017c8b9005e 0x1f7c25687dd07f6 0x1fa4370802f037e 0xfec203440f8756) (w 0xb6418486350cde 0x103c3f685790116 0x1f74197850f0fce 0x99c0df87df095a)) (q (w 0x12bc3da83ab0fd2 0x1a02017c6e1005e 0x1bac4b087ed0af2 0xeac1fd84070cde) (w 0x1f7419784810fce 0x18da207c1bf0fbe 0x1b842078463895a 0x2142207c02f0f92)))) (q (q (q (w 0x1f2420783fb06fe 0x6fc3ef832f005e 0x118c3ee83ab0fd2 0xbe370802f0f92) (w 0x2a220dfc4350b35 0x15ac36a43ab8af6 0x206a1fdc6df0b32 0x1eaa207c80504fe)) (q (w 0x13743fb446389ba 0x15ae26e88048ad3 0x208a2bdc4dd1021 0x1374279878b0972) (w 0x1374279826c8cf7 0x1b8641b86868d03 0xd8407a81f501e5 0x10d41fa435f86be))) (q (q (w 0x1d0e26e882287eb 0x264a3bac4350b21 0x214638f88378952 0x28da45bc7350e3d) (w 0x220c166492b81a6 0x1c7c45b83431256 0x22de428857b0ab2 0xc24080855b1245)) (q (w 0x1b7c2cc8a37061e 0x112423b41018a96 0x119c1878b250306 0x1b7c2cc81010ad6) (w 0xb3429a825b0a96 0x156425484d71106 0x118c1a188510af6 0x4062b4871f07d6))))) (q (q (q (q (w 0x232c0c780c30235 0x22dc15182a503b2 0x4062b48101055a 0x15ec23383fd1649) (w 0x1c7c25484a110a2 0x4062b481010ab2 0x40438f83550e69 0x1c7c2b484a30ad2)) (q (w 0x1126441871e8203 0x1a1a14fc29f0949 0x262c34047359232 0x16645a4855b076a) (w 0x1b5436f8bb91116 0x129c16648518a86 0x214638f855910a2 0x9140ed82fb093e))) (q (q (w 0x22de0ec868683b7 0xf745a4492b893e 0x1b5436f888b0b32 0x1d94428854304ba) (w 0x24ac25384ab059a 0x15640ed801505fa 0x76e39a83610e3e 0x76c07a85090d0d)) (q (w 0x2e6c0a3868087bb 0x173c1b8810d075e 0x230436d86dd0caa 0xb343b280470a86) (w 0x3c425384ab08c6 0xaa412280d306be 0x15641ee8551002a 0xd841a181010e3e)))) (q (q (q (w 0x1c7a0edc1db0e6a 0x10ec34042a98062 0xfc42b5435f876a 0xd7c59286811506) (w 0x1b544458559076a 0x22b21afc54308da 0x13c41af868105ce 0x11c2d1435f88da)) (q (w 0x93c28c81ef0e4a 0x9741878bb914ee 0x1664236835f00ea 0x150c36d86df115e) (w 0xaa43b28449059a 0x15ec2ac810109e2 0xfdc592410183b6 0x1a04236846b0af6))) (q (q (w 0xdca0edc55909e2 0x1b5c21285690626 0x40c06d857b08de 0x4b4069855b0312) (w 0xa6c184830f0b02 0x92413a827904ee 0x1e403b8957049e 0x1954426859903b6)) (q (w 0x1b6c36986df0c7e 0x4043a485490daa 0x16842db85d30ab2 0x215433383db0bc2) (w 0x13c438f851f11a6 0x1b7c2cc850680ef 0x1a0203bc54900ee 0x13c403b807300ea)))))) (q (q (q (q (q (w 0x1dc5dc854880ef 0x1dc22482cc80ef 0x4063a180778ab2 0x4045db88d30cf5) (w 0x1c7a096c0770f22 0x1dc23841db914a 0x15642338b250553 0xf6e2bb871e86bf)) (q (w 0x19c42c086551191 0x1684203827704f2 0xcbc2da875b0f16 0x10d40c984dd09e6) (w 0x2c9446984f10ad6 0x76c3a481010552 0x118c3b280470ab2 0x26c2b041db87b6))) (q (q (w 0x76a04dc2e7030e 0x286c1af857b07de 0xab450341db8e3e 0x61c0a788e28553) (w 0xb9c1fd856086bf 0x2edc23684f30972 0x222c32a86a907ce 0x15ec2a086d50db6)) (q (w 0xb34080879111a6 0xf6e03b855903b6 0x163a1eec24f0935 0x15417385610876) (w 0xf6c20a84f10d02 0x1aa45db86d51116 0x146c03b87910db6 0x156c20341018202)))) (q (q (q (w 0x15ac185832f07b7 0x5bc2358b2507e2 0x1b7c44985990202 0x76c16685410daa) (w 0x3a408e41018ab2 0x25941c383170186 0x76e0268b0907d6 0x15ac21d83f11649)) (q (w 0x222c1738a830ac2 0xf9e2ac85410daa 0x4b40b78a53061d 0x1aa436a84d707ce) (w 0x150436f85990db6 0x4042b4871f07d6 0x11ac531812c87cf 0x1aa41f380c5164a))) (q (q (w 0x150436a86db1116 0x31629f80770ab2 0x284a096c43b1159 0xb3425984d70afa) (w 0x15a438f8559018a 0x2e450e41018202 0x24e4337848f0816 0x101c44b872687cf)) (q (w 0xc8a1fdc32f09ba 0x10d44584323886a 0x2bc5768a708893 0x200a057c6d912f6) (w 0x1eaa224c8190892 0x60c23e44638cfe 0x251451f8b2e88e3 0x1e5c3ed82751346))))) (q (q (q (q (w 0x222c31286990ece 0xc2431a86330c36 0x47c0c7820e8967 0x268c0dc80d312d2) (w 0x26b2107c275052a 0x18d4187851502de 0x1e5c281820f0c36 0xb7c53a82dd0ece)) (q (w 0x12ce07f84150966 0x1bac30d820f0e71 0x99c3e387b30d32 0xbc2bc80210966) (w 0x12bc02988d5095e 0x83e45c88bf0576 0x56e289815b1571 0x2b2259c8df0d0d))) (q (q (w 0x121424186e50b62 0x1c843c388190892 0xb7c0ad85130eae 0x44401086730cfa) (w 0x12cc5248275133e 0x15e415d88b9097e 0x2b6017820f117e 0x2c6a0adc43506fd)) (q (w 0x12fc25988b90086 0x22e445f85790576 0x84c2e4874c8087 0x99c430420f8d0e) (w 0x1f0440d878b0eb6 0x4542ae850f041e 0x83c40d444989ce 0x45422484350a1e)))) (q (q (q (w 0x11241078a5c8893 0x12bc056802101fe 0x112602188d51172 0x140a259c8d5041d) (w 0x2b402184b30892 0x10e1f788bf0af2 0x24f2056ca6b0d21 0x4540174449886a)) (q (w 0x14943ae84a48967 0x4ec56185348a7f 0x15461f881148277 0x16b22b4c4b111a1) (w 0x12c4475456b88d6 0x168e19787268af7 0x2c6a121c5790485 0xfbc40845c9895a))) (q (q (w 0x1fdc197880508ce 0xe3409384248cf7 0x16c421865f10ee 0x1c943ad846b04da) (w 0x9b233ec4830f16 0x19f421d867f88d6 0x19ec2478497035a 0x1b0c31e806907ae)) (q (w 0x1bac37686e51272 0x204233dc82b0fee 0x10e41f7826d08da 0x1574193840f0876) (w 0x1f0440d85150cf6 0x103e594882b105e 0x2c6c2e484af0a1e 0x10e42b585a08cf7)))))))) (q (q (q (q (q (q (q (w 0x1d7c2ae83270876 0x16aa33ec78f0e52 0x10ec0c38127016e 0x226c2d0858905ce) (w 0x15ac0d581ad064a 0x1bfc393877308d6 0x19f437586ef1272 0x1fe43e1881d0a32)) (q (w 0x1d7c394878f034e 0x103c2408b290cf6 0xfb458d85c9095e 0x2c6c25785c9081e) (w 0xb8423685ac816f 0xf9c27585a0824f 0x10fc09386eb1272 0x2eb4197893d087a))) (q (q (w 0x1f043c587250eb6 0x49e08a802f0fee 0x25bc23681ad04d9 0xa0421e843f126a) (w 0x49c3d580431022 0xfc452e8115065e 0x20bc3fb87c10a2a 0x2ca42e484af1056)) (q (w 0x4f2093cb1b016e 0x19c487855f1342 0x9ec2cb86570dda 0x1c9c3c4869f10d2) (w 0x120452e832f0b06 0xfc4287878f0ebe 0x11c05b83ed1652 0x1fe458d84af0f86)))) (q (q (q (w 0x49c28781a70b92 0x4f42a887e8827b 0x4f6093850f016e 0x143c09e83f71025) (w 0x245405bc0b7024e 0x1c1c21b89c2824f 0x194427084df08f6 0x19044358047065e)) (q (w 0x69c40e87c30ff2 0x143c24087290f1e 0x12b425780b70466 0x14fa09eca5d1636) (w 0x19441b9836f0686 0x11c197882b0bf2 0x12b43fb81270f56 0xa0658d84af0f82))) (q (q (w 0x101c05e84330b49 0x120c24280b90b12 0x224c32084eb0816 0x1eac1978281118e) (w 0x1e2c40d87c10fee 0x4f4415875b0e4a 0x12bc05b8233024e 0x4f652e8b1b095a)) (q (w 0x194c586852106e5 0x99c18486350c66 0x1f54157800305b2 0x11c01a802f04ea) (w 0x1f04415853b016e 0x12b43fb832f095e 0xd5c24942819636 0xca1abc8c71126))))) (q (q (q (q (w 0x19a403185ef0396 0x17e432887070cca 0x3c1d1819306ae 0x1f5c02382af0006) (w 0x1e3c0d3881d0f86 0x8cc28785190e52 0xe8419784af0932 0x9d429d8b1b095a)) (q (w 0x2dc01a802f04f6 0x1eaa001ca5d027a 0x4f409380030502 0x143c40d400394ba) (w 0x2042093c81d006b 0x217405b413d88ce 0x15e42a780038006 0x10e42a8881a816f))) (q (q (w 0x27c43b4826d126a 0x24d2119c4db0612 0x10e42af881b0aa2 0x19fc4cc428189da) (w 0xf021f3c78b0e4a 0x25d41f3440f85ce 0x18cc4458281081e 0xae43e082670466)) (q (w 0x18bc05b882f0a2a 0xc28785550806 0xa6c081830e8467 0x17ec30d8599124e) (w 0x157437582818de2 0x20bc24f81b91652 0x1f54119862f016e 0xae43e08267055e)))) (q (q (q (w 0xc58d850f0aaa 0x5c3b488428467 0x20421f3c2670c6a 0xc8c23387f701d6) (w 0x136c0178115024e 0x186c0dd866f154e 0x18bc1198a5d07ce 0x1c943c580b7105e)) (q (w 0x143c3ea85150eb6 0x268c259440f9636 0x36623580d91036 0x28cc06c897504d9) (w 0x103c319888b1506 0x14543ea83e70c36 0x20bc3c587250eb6 0x18bc1198a5d016e))) (q (q (w 0x36600186370a1e 0x2c6c06c88a90f81 0xc45c40d98a1e 0x119c09340d981b2) (w 0x3641bc83f10467 0xde6001863684db 0x195c1b783430939 0x1f0c023848f0d3e)) (q (w 0x12042ac8b290006 0xe8419781a71056 0x3640108b1b01d6 0x2c6c454826d14ba) (w 0x120401088f68007 0x454119440f9056 0xc409826d081e 0x20ca001c0d906f2)))))) (q (q (q (q (q (w 0x2de06c8003016e 0x127424f836116f5 0x162c49340d98d0e 0x9b644681a48467) (w 0x1fc440b893d0ffd 0xbf417d801486f3 0x96424f42fb85a2 0x211a249c2d10cc6)) (q (w 0x211c1be44b385da 0x6a29fc1a50426 0x2234057417d82fa 0x4ec26740af855e) (w 0x15464af87fe8277 0x204a2c1c9330f75 0x162e3d687d7126e 0xdfc206809f10ed))) (q (q (w 0x139c585855c813f 0x144c43645978a26 0xe9404f8ae08b57 0x210c33283d90662) (w 0x18f403485150b5a 0x1bb4372866f0d86 0x11ac27385970dd6 0x206439087870eae)) (q (w 0x2da42898b0b0f7e 0x27e4cf811106d2 0xe9627888f51751 0x146c2d6809b0b41) (w 0x11fc2358435074a 0x20744198825107e 0x1ca43c787c3034e 0x267c088809f0ebe)))) (q (q (q (w 0x1c743c18460813f 0x1d4c3e88b230cf2 0xf9a0d3c46d08ce 0x139c133827f0502) (w 0x1eec3d2880d0f9e 0x69c38c877f0e9e 0x15b42a8849f0372 0x8bc07584ad0c6e)) (q (w 0x6020d3c515013e 0x23b4216838708e6 0x2c40eb8adf11c2 0x69c08a83fd05fe) (w 0x18dc3c280b7093e 0x8bc075804f095a 0x1b2c30c40b1813e 0xbc207858b04ea))) (q (q (w 0x48609087d7022a 0x18dc07580b11066 0x27e04f84ad045e 0x2c60a4814d021d) (w 0x3ae5b18b5b0545 0x17642c483131475 0x22720a4c58d0b4a 0x149a0a6c48504f6)) (q (w 0x28da0c0c5410c96 0x4a432380d7069e 0x69e11489eb0b42 0x520ebc405092d) (w 0x1cbc4b6422f9446 0x1cb442242819556 0x170c2a542a38ec6 0xb9c27885a885ff))))) (q (q (q (q (w 0x16a21f3c5610aba 0xf9e1f3843b0872 0x6f60de834d03d1 0x1ddc25481810f1d) (w 0x103e04880931312 0x1dec207848d0815 0x173c087876b019a 0x151c36a86dd1126)) (q (w 0x2d44c3808d011e 0x150c45d8440881f 0x103c14682d90883 0x1b6c45789870352) (w 0x1e5432c440f8a86 0xdc41a184a488c3 0xdc63bb808d0126 0x12b4048808f08c2))) (q (q (w 0x15e4045446185b2 0x1b044ed87970117 0x129c3c783710ca6 0x103c3c98461095a) (w 0xbe62bc82f886e3 0x1dec17c89d90f2d 0x195c36089e3065e 0x6e40f785ff0bf6)) (q (w 0x244046809306e2 0x12b43bb84a70f1e 0x7ba049c40f0f26 0x23431a85fb0d3a) (w 0x24e5d380930122 0x2572087c10f0ed5 0x16645d342f98202 0x2da1b8c5410dbe)))) (q (q (q (w 0xdc43c9840f9106 0x2aac26540938126 0x2d4083876b1462 0xabc443828b01a6) (w 0x6a40dc81c30ee2 0x234047898703de 0x16404981710122 0x1cc03a805700aa)) (q (w 0x18d432985fb0b96 0x70c3b84107974e 0x24c289817088c3 0x1d402b805500b2) (w 0x41e083878f00e6 0x43a239c5130f1d 0xa3414380b5055a 0x110436e82d90b9e))) (q (q (w 0x1e4c046808f0a86 0x23e4c381a9020e 0x41e08386070f25 0x41c0f7808f08c1) (w 0x24c0b88091011a 0x1d402b805500b2 0x6c40d2408d80e6 0xf2c29b408f844a)) (q (w 0x1e640d886868123 0x41e0678b348127 0x1e4c04688a90edd 0x154c3c9410f86e2) (w 0x15f423941ef86e2 0x15402c810f02e2 0x1e4c039807500ae 0x1dbc15c81ef06e2))))))) (q (q (q (q (q (q (w 0x1561b88793011a 0x154012803710ad 0x944de804a80af 0x10f43ac405980aa) (w 0x2b2418e86e280e7 0x2b343714075893a 0x43e210881c811b 0x21404382fb0cc5)) (q (w 0x2c8412b830282e3 0x89613b8a6483df 0x95e2a38925138d 0x1d8c01d803d0c01) (w 0x211c10989f28573 0x15f4289875e863b 0xac446f43718572 0xec01c829a8797))) (q (q (w 0x22d439f44418c42 0x2edc35683710882 0x17da15cc47f0572 0x18dc39f8927097a) (w 0xdc601d80370072 0x110615c88a90ead 0x1d2c197823306dd 0xdc425683ef0e8e)) (q (w 0x15f43af84410e76 0x1d5c01d8037007a 0x1d5c48d82338572 0x220c3af43718572) (w 0x19642fe89270883 0xfbc3a5832f06de 0x1e143a383710e76 0xec01b803d0466)))) (q (q (q (w 0x271a119c2b90eae 0xcbc1b7864f0cee 0x1d3c3a58037007a 0x11043ab436f8466) (w 0x249c39d43718572 0x1d5c01d80371152 0x1d4a1b8c3710572 0x8cc3a7846707e2)) (q (w 0x17dc1b8423386de 0x18dc14d873e86df 0x1d1c256803b0072 0x213415c87570466) (w 0xd6c370403986de 0xf44c642338962 0x26343a3436f806e 0xf4493875f119a))) (q (q (w 0x195415c87570e96 0xdc01d86db115e 0x265401c87630a86 0x1d1a01bc0390ec6) (w 0x19dc4cd836f0466 0x151436d86d30caa 0x1d5c3a580370e76 0xfbc01c87630572)) (q (w 0xe412b8762806f 0x28fa01bc0370e9e 0x248c4054039854e 0xb2c10f84c68077) (w 0x28c3048641128a 0x255c51f85c500f6 0xdc31282751346 0x2d443f5403d80aa))))) (q (q (q (q (w 0xa943a882a08147 0x1de03b88f2843f 0x216203ec03700f9 0x1542d04257847e) (w 0xae602a8854854f 0x18a1b7c0550b49 0x1542d4406380aa 0x110602a858c86e3)) (q (w 0x1ee01b805500f5 0x118601b80550b4d 0x16e01b805500b5 0x11ce02a80370b59) (w 0x12f601b80551135 0x131e01b80551085 0x1622265c0370b01 0xdc2c24581806e))) (q (q (w 0x3601b800c8b0b 0x162601b80550b89 0x21da2c6c0551331 0x1541a54597806e) (w 0x15401b802c8697 0xdc02a8128805b 0x168601b89fa8253 0x6722d2c0550c59)) (q (w 0x17320cec055006e 0x5122d3c055006e 0x154573414580aa 0xdc50e45a9806e) (w 0x15401b86ba8b5b 0x15401b858e8b87 0x171602a868a8b1f 0x97e01b805504bd)))) (q (q (q (w 0x1ada2e4c0371489 0x15419545cb80aa 0x38602a80e08657 0x2a3a170c05505c1) (w 0x214a2e6c055006e 0x1544fa45ef806e 0x1544f545f7806e 0xdc02a816c8bfb)) (q (w 0xdc02a82f082db 0xdc02a81cc85e3 0xdc02a8a0c839b 0x180602a8ad88bff) (w 0xc8e01b80550645 0x116e01b805508b5 0x2a3200bc055002d 0x15439b460780aa))) (q (q (w 0xdc02a856e8c43 0x15401b84b88adf 0x15401b86f68973 0xdc02a856a8c5b) (w 0xfd602a83f48ad7 0x522317c0551625 0x69a0a4c03700aa 0xa8a0d3c03700aa)) (q (w 0x1541f342a380aa 0xde01b822480ab 0x298423385ab1039 0x240c23387a6844b) (w 0xd2448586ab0c2a 0x11cc15343e788fe 0x17f230ac43d0b57 0xcbc43d848f0456)))))) (q (q (q (q (q (w 0x192e2c084bc8c8f 0x19461938a83054d 0x138e27284e3054d 0x20b2272c0a31139) (w 0x4042ae44198832 0x19660a8858c8caf 0x2dc20c46778762 0x19ee0b6830a8833)) (q (w 0x127a33ec9310349 0x1a060d2867f83b2 0x2c12345c5ef098d 0x6c45a1469f856e) (w 0x1ab616f89a88d57 0x1ec235bc2130349 0x18b415342d785ae 0x63c07381188d77))) (q (q (w 0x12f400281c68233 0x1b0605c8128838f 0x163a370c5131031 0x22a440c46e38a2a) (w 0x2c5c2be881d0a26 0x43c12180348ddf 0x145c2078818806b 0x74061440f9036)) (q (w 0x5c406881570036 0xa241438aa505aa 0x1fcc4ee855e803b 0x15f440e809f09ce) (w 0x200441086ef117e 0xd405a828512f6 0x55e377801d05b2 0x55c36c8213108d)))) (q (q (q (w 0x1bbc207801d05da 0xb540b8876c82af 0x55c35b84b30512 0x2240b04157881e) (w 0x198c168854d095a 0x207437086b70926 0x55c20782bb055e 0x20641f387f282c3)) (q (w 0x1bbc3de888315a2 0x12ca142c80d0fa2 0xfbc14281610d6e 0x55c15782bb081e) (w 0x139c133872282c3 0x26410884d087cf 0xfa423a8091077a 0xf9c40e857d10e6))) (q (q (w 0xb6417582ed14d6 0x103c01a88210f7a 0x185449e40918dde 0x1fcc17282e70a2a) (w 0x207404f846d07ce 0x244348880d050a 0xaec15781611002 0x1bbc3de871d02ae)) (q (w 0xd620780351042 0x1ef445283e71039 0x2da048c8210dde 0x55e21085790e0a) (w 0xeea048c2d90122 0x2074441881908fe 0xbc16c882107ce 0x1ef404887d1006a))))) (q (q (q (q (w 0x2082048c1570dde 0x143c40d808b0dce 0xd401786ef0f7a 0x22d4438408b8122) (w 0x1bbc56880350806 0x2074441857d117e 0xfbc14240358116 0x22fc01a8801114a)) (q (w 0xd6045881d0afa 0x207a045c26d097d 0x76a048c0350a82 0xebc4da4161896e) (w 0x10f4466855d0fe6 0x29dc18780630312 0x146c2f282c31032 0x163c349868f04ba))) (q (q (w 0x1954406871d08de 0x2a0c36f85990db6 0x207c2a286d51116 0x175c40f41db806a) (w 0x43405f4285806a 0xa5c0f282791246 0x173c369884d0536 0x1b7c2cc830f0dba)) (q (w 0x233440c410d8a8a 0x213c3f9834d0936 0x2fc005819f0336 0x207c29d80a10b66) (w 0x248c510880d006a 0x151436d86a90daa 0x19241b88035103e 0x1c7422085bf0572)))) (q (q (q (w 0xa1422085bf021a 0x5d40b7830b05be 0x1c7436a888b1506 0x151436f859914ee) (w 0x72086c035103e 0x79c0eb41e5855a 0x7943d38b9b0212 0x231c20181e10fa2)) (q (w 0x5d42ad86dd0b9e 0xb7c3f182d9061e 0x11b4086816f0616 0x151436f85990daa) (w 0x217a0ebc035103e 0xa5c0f181e58a76 0x156c0ba81d70536 0x5bc086830f0616))) (q (q (w 0x1664369884d08da 0xd440f85450dbe 0x7ea0ebc1db021b 0xe120edc1f9046e) (w 0x183a0f1c35907c2 0x21bc24b41e786e2 0x7ee0d481f98a86 0x3a615880e90549)) (q (w 0x2b7a11bcacd0999 0x1e4455f43858732 0x6860d081de8777 0x102a0efc2551421) (w 0x1ac1df4255912a 0xfc41f7856c80d7 0xf640318668877b 0xf8623085e2877f))))))))) (q (q (q (q (q (q (q (q (w 0x1b1a207c5a9054d 0xef4405882908fe 0x14542cb84c68927 0x275423685d1095b) (w 0x4541fb802f102e 0x20cc405818b0e62 0x11c3ed83bd1106 0x12fe3d887fd0f8e)) (q (w 0x165c1a880b904a9 0x181c161886b0906 0x11ac2638473097a 0x64c13a84670a2a) (w 0xbb418e4255808e 0x1fb40af86910d0e 0x1f1c25f803504aa 0x220c45488330a06))) (q (q (w 0x202c0c587310932 0x1f6c3d887fd077a 0x21940e2864682bf 0x18642198697052a) (w 0x19042da889d017a 0x20a423f87310926 0x62c3fe8111006a 0x2da20e2c3bd1016)) (q (w 0x12fe3e384939436 0x21f448544d182be 0xd1e46483470c9e 0x23c433883af13ad) (w 0x64c0948433080e 0x11c0e181ed068e 0xd40e2827909a2 0x57c414811108fe)))) (q (q (q (w 0x202c0c587fd0f62 0x15520afc7db077a 0x78415d88bf0786 0x15b20e2c4bf02be) (w 0x71444181ed8086 0x268a1a3c41f02be 0x19bc30d840b01f6 0xebe1f0818881f7)) (q (w 0xf0e1878a2d08da 0x99c28a80fb0c6a 0x202c0c583f7102e 0xaec0f0805301fe) (w 0x45401788831066 0x1f6c1a38821077a 0x1f1a07dc1c502be 0x57c0e280fb057a))) (q (q (w 0xa844d881ee81f7 0x45428183fd03b2 0xabc1de81111106 0xff20afc05301f6) (w 0x44407d815f111a 0xef449f83f7077a 0x22d42be82d682bf 0xd5c2fc8aa90352)) (q (w 0x3ec157818b08fe 0x124c1de880b1052 0x14a4343856c838b 0xabc48b828b02c6) (w 0x58e07d83bd02be 0x121430380b90995 0xd5c4c089e50816 0x64c2fc88c71126))))) (q (q (q (q (w 0x11c0b181a905ae 0x220c11d88330f8e 0x62c39882af038a 0x1ec40af803501f6) (w 0x3ee3fe83bd1016 0x3ea0b1c1cf0d65 0x57c07d81ed0aee 0xca4241848e81f7)) (q (w 0x4d609a82d282bf 0x3ec04f889101f5 0x2b4407d41c5877a 0x7160ab80fb838a) (w 0x25aa0f6c25f0611 0x172425e428b84ca 0xb5e15d801c857b 0xdf20bec17d05a9))) (q (q (w 0xe3451d434781a2 0xac013840c86af 0x2fc00685be877b 0x2244568809e801b) (w 0xf862ac8403013f 0x5c28a846b098d 0x3b408f44938cde 0x2b0c29b44bf831e)) (q (w 0xfec41144cb899e 0xfee0808ad311e2 0x2f43db802d0fe9 0xca4198832f0172) (w 0x24e43378407008a 0x100c13f85af0dd6 0x944299402d886a 0xf841fd802d09ae)))) (q (q (q (w 0x10d42be88bf125a 0x100c4418111006a 0x1f2c13b85fe84a3 0x13cc05c80bd0c26) (w 0x101c0228489065e 0x24e433786fb0812 0xd421a83e10806 0x134623387f0808b)) (q (w 0xdcc541846b00ad 0xcbc20386710caa 0x296c11684f109a2 0x10d445f80450dd6) (w 0x15f42018111006a 0x2cca022c88307c2 0x24b4016804507aa 0x4441228085006a))) (q (q (w 0x15f445f84031106 0x3e4055405787c2 0x94402b82af1166 0x15f445f892d0806) (w 0x2d7202bc0850112 0x214044801f01ee 0xf8402b88b50d0e 0x15e441857d117e)) (q (w 0x5e4044c3f916b9 0x2ae599808708fa 0xfec01684d70995 0x10d445f892d07c2) (w 0x15f42018111006a 0x21b207cc0571106 0xf8401680450a36 0xd42be88bf125a)))))) (q (q (q (q (q (w 0xb644184030222 0xb6434882df005d 0x24b43758a5b0cae 0xd421a857d117e) (w 0x11644184030222 0x1a4453a847f0b91 0x24b42ac8a5b05b2 0xd421a857d117e)) (q (w 0x5e644184030222 0xc8c30982750f39 0x2e140a684f308fe 0x44401a83e1005e) (w 0x94630d866f0806 0x147412886e502f1 0x147c25e805b0d7a 0x15f445f892d1106))) (q (q (w 0x5e608084c5008a 0x92412686ad0fa5 0xbc44181790a36 0x22fc4968101015a) (w 0x8dc20e41798afa 0x8de13a829701a6 0x1f4c0a689a50645 0xeea128c79d0f66)) (q (w 0x2e141288275046e 0x22fc49683e1005e 0x186c337852b086a 0x1bec0bc827f0dca) (w 0xf5401680451272 0xf8c00a816b0a9e 0x22d407c83e900ae 0x220c08880350afa)))) (q (q (q (w 0x23fc56942378806 0x5e411b80ad0f22 0xb402289390df6 0xfa41f1801502d6) (w 0x153c45a80f907aa 0x15f44968883117e 0x482016c05707c2 0x11601684030042)) (q (w 0x12bc565838500e9 0x1e6c43387ba80af 0x18643198aa700ae 0xb41f085590d96) (w 0xbc13a8111008a 0x7b202bc403022a 0x1bc421f843d0b32 0x29d434c893d08da))) (q (q (w 0x15c38487cb0f9e 0xbc1f080450ab2 0xb40018403022a 0x10d4233837880af) (w 0x15642018057006a 0xd202bc04507c2 0x27414b407588ce 0x12f42c0840d013b)) (q (w 0x121424184930c36 0x1bac28a846b0a76 0x139c197827f06fe 0x1d43e787f10e32) (w 0x1d61f08035086a 0x260207cc6e70f75 0xcf42f3821b035e 0x11cc1628aa7061a))))) (q (q (q (q (w 0x24e42d8814d0b32 0x1bc4236851502da 0x1a6431486eb0dca 0x486273827505be) (w 0x25bc23681ad0b55 0x3e41f0812082db 0x4862018115005e 0x145421f843d02d9)) (q (w 0x1ecc273832f127a 0x48438487cb14ea 0x454523802f01f2 0x3fc15d80750222) (w 0x1564201804500ae 0x7644f6404587c2 0xa02bc1ef07fa 0x12fc0574075805a))) (q (q (w 0x15e02982af00ae 0x100c088804500ea 0xd408a894307c2 0x1d6022840308ce) (w 0x4544a180570005 0xb41f084030222 0x247c2064003808a 0x1bac49c866f1302)) (q (w 0xcbc01a827f086a 0x204c3f8800309ce 0xf8402282af00ea 0x14043434003805a) (w 0x195c4d382d90d22 0xb4001804314b6 0x19ca022c43507c2 0x10d449040579242)))) (q (q (q (w 0x199c26d82b880eb 0x27c453e833107b2 0x1edc273826700d2 0xef403a87a10ff2) (w 0xb421a80571152 0x19bc361859907c2 0x11437586ed0de2 0xf8401680030086)) (q (w 0xb41fb8034805b 0x88c0f940038006 0x18b4184402d8a0e 0x224c23684070ab6) (w 0x151c36f85990daa 0x9d451c858e808b 0x1f443d387e3126e 0x11cc17282a680af))) (q (q (w 0x25e203ac5210abe 0x99c0c48075049e 0x1b6c45786d51116 0x7c2057c16f0a86) (w 0x1142012c0250052 0xb9c5ac412189da 0x199c05783d882db 0x156c15c80690bc2)) (q (w 0x5b418484db061e 0x22bc2cc80250242 0x99c36d86df0d86 0x70c14940258a86) (w 0x18b42f089be815f 0x1664090c2a70572 0x10f415c416d8dbe 0xae20bcc71d1002))))))) (q (q (q (q (q (q (w 0x5e421c84350e2a 0x7b600181c482f3 0x1f3c23383f10069 0x71400187cd07de) (w 0x7a41ee81c6846f 0x175c2d5425188fe 0x102c5a980be8527 0xc8e06f8296861b)) (q (w 0xcf621f8a270ac5 0x6742f6896b0645 0x222c0e0419d86e2 0xd440f85410daa) (w 0x145423684728383 0x1c740e08373854e 0x222c449833d00e6 0x139c40685410daa))) (q (q (w 0x17f20e0c035103e 0x101c5a98485004a 0x157c19788ff0452 0x222c449871d00ce) (w 0x139c01a881f118e 0x122c01b889c804b 0x12341ed433d8652 0x207c246895c86f3)) (q (w 0x1c741538045006a 0xd440f895d0456 0x17f41bc81d7008b 0x20742a286d51126) (w 0x1c741158035103e 0x17fc56e86588457 0x66c13c859b091e 0x8a4273871d0a76)))) (q (q (q (w 0x207c2a186d5118e 0x65c0e4437f806a 0x13240cc82008393 0xa9c301865b074e) (w 0x1c9c24085110762 0x806273892f0dfe 0xe160cb82770529 0x28fc22d8a4d0979)) (q (w 0xdfc24843bb852a 0x14541c283bb0a76 0x255417382e50402 0x231c38e814509ce) (w 0x1b0c36a86af1116 0x1524369884d0db6 0x144c0a2c035103e 0xd4125881e8403))) (q (q (w 0x9446389808497 0xb82012c6d509ce 0x1502170c51508e6 0x6c43de4025804a) (w 0xeee27882b886ff 0x6ac1bc815f034d 0xd440f871d008a 0xd2428d82f0808b)) (q (w 0x69e1e2855682bf 0x207c38e8a830525 0x175404142f1806a 0x23c591829b0372) (w 0x203404886d3109a 0x2a62041c7d107de 0x60c2b9847709ae 0x1164461830f05b2))))) (q (q (q (q (w 0x1b7c361859904ce 0x31c40e85430db6 0x19b21bcc035103e 0x196416c83b1162a) (w 0x231c40085710abe 0x1c7436a888b064e 0xd440f88210a86 0x6240818600877b)) (q (w 0x178c4c18645061e 0x14d422085c304b6 0xef426b84f109ba 0x166423683271772) (w 0xfac44588af109a 0x1b5436d86d30dbe 0x20841008543103a 0x1c7404187bd06f2))) (q (q (w 0x20041f7880d0932 0x20e01a881f0fa2 0x1ef40a283791041 0x20c25484b1103a) (w 0x20e40084990fa2 0x2714364837f0419 0x1a640ec83df0fc6 0x222c0d2847908ea)) (q (w 0x166c36186d50862 0x15fc273824b0a86 0x20741b4871d1042 0x11da081c035103e) (w 0x60c252814586ea 0x16641b2849f061e 0x1ef42a182670dbe 0x207408184590ad2)))) (q (q (q (w 0x20c4008035103e 0x241c33b87268207 0x1c7440d80c50cae 0x20a062c035103e) (w 0x40c40084a90d02 0x222c19380c48107 0x207c2a186d5118e 0x55439e40c5806a)) (q (w 0x60c18582df0fc6 0x20841f581a508ee 0x8143f14103818e 0x40c21884571162) (w 0x222c2cc85171036 0x208404886d50dbe 0x2064289881d018e 0x1f8a041c8010106))) (q (q (w 0x31e01a881f1156 0x40e01a88ad103d 0x31c0aac2050189 0x222c5c0858c841b) (w 0x150c125c6d51772 0x86401a881f0e3a 0x5543f1420d841a 0x8820aac20d05be)) (q (w 0x1b54125888b0c4a 0x31c13a82df0a86 0xd440f871d0fc6 0x1664283855e818f) (w 0x1b5436f824b1116 0x40e38e8103041b 0x1c40678b150519 0x156c32c83a30762)))))) (q (q (q (q (q (w 0xb9416c88010e3a 0xe5c41d83cc8443 0x1c439e83e900fe 0x255a125c457019e) (w 0x11b44f28473006e 0xfbc146880d0352 0x13c4153836f0496 0x135c17282d9018a)) (q (w 0x1c7408182210aba 0x2ee446386d3109a 0x31c04886d51116 0x20c3f9881d02aa) (w 0x108441040919002 0x24640e8091018f 0x32e03680cb152d 0x1e9c0d481e510cd))) (q (q (w 0x213404180cb14ae 0x277c036877909ae 0xd440f85430da6 0x200406783ef101a) (w 0x32e04882011042 0x190412384830655 0x9d44d1841701ba 0xfbc40680cb0fc6)) (q (w 0x1fcc400871d027e 0x195436a86250106 0x150c369884d0db6 0x32e01a881f0122) (w 0x9d451f814104bd 0xe8c1858309128a 0x2a8c3bc82d90fc6 0x206c0658717031a)))) (q (q (q (w 0x189442685990a1e 0x1b4c36f882113be 0x2442a182010daa 0xd440f88010e3a) (w 0x23c02988a08123 0x60c0c387a7055a 0x200404182dd0616 0x244a065c0910fa2)) (q (w 0x9842e182b90902 0x1b54463826702be 0x33e2a186db0caa 0x110c1db83450721) (w 0x1a642928523048e 0x18419682690e06 0x1b6c32a86d51116 0x12420a0c2490a86))) (q (q (w 0x88c283821b0a5e 0x6240678141054e 0x190c32e85df0c16 0x168412484730b1e) (w 0x231c185830902de 0x1b7c2cc86d50c4a 0xeac40e40cf8a86 0x11cc2d485151036)) (q (w 0x11b41f7880c8283 0x135c393881a82ab 0x24320afc5750756 0xf5c247849700d2) (w 0xcb40af881d0c0e 0x5540a085e7054e 0xb6416f82db1042 0x1b0c2cc80cb019e))))) (q (q (q (q (w 0x1b5436d86df118e 0x207c400871d0a86 0x32e04187f3006a 0x2bc40d484fd0101) (w 0xd440f82ab16aa 0x13f4083408185de 0x1d1409381a9031a 0x22bc04087bd04ce)) (q (w 0x150c15486db0f4e 0xd440f82ef1546 0x2443e880830fe6 0x20843c6881d13be) (w 0x20606587e31002 0x150a067c20d0ac1 0xd440f80810206 0x41e2dc84d48207))) (q (q (w 0x84c08182d905f6 0x2443e88801034a 0x32c3f18081018a 0x9a402380c0818b) (w 0x183c154830f0f4e 0xdbc1b8816f0b7a 0x200438e82e70972 0x1b7c2cc86dd0b9e)) (q (w 0x1b5451e888b064e 0xd440f85430a36 0x1f4438e80cf0a26 0x150c36a888b0122) (w 0xd440f80830fe6 0x33a041c0811032 0x222c38e808305b2 0xd440f85430daa)))) (q (q (q (w 0x1682040c0c50102 0xc242b0850702f2 0x2cda041c30b0abe 0x16dc306846f00f2) (w 0x75c14282a70572 0x2a0c04182e50e3a 0x1b5444586df0b32 0x204201881d0a8a)) (q (w 0x287a048c035103e 0x175c178816d049e 0x20c172809108da 0x222c201871d1506) (w 0x1664369884d0daa 0x207c04085450dbe 0x20e40e80c7006a 0x2062048c10f1041))) (q (q (w 0x1a1c20e81d9120a 0x207c55580f10372 0x31601a80830fa2 0x11cc0eb80591735) (w 0xda419386510a36 0x2a0c36e85cf0e3a 0x20742a286d51116 0x1e9c0488081050a)) (q (w 0xd440f880d018a 0x8ac0ca868680b3 0x1643f9891d11fe 0x222c54188c708fe) (w 0xd440f85450daa 0x20340488081050a 0xc40d587bc80b3 0x231c48e88ff0456)))))))) (q (q (q (q (q (w 0x151436a888b1506 0x1fcc0488081050a 0x203402c8819106e 0x207c04187d1103a) (w 0x21fc3de40c7806a 0x236c05c80310b2e 0x20dc3f9832f018e 0x3143d380591032)) (q (w 0x195438e880d050a 0x24404085450db6 0x207c40e80830fa2 0x1140b64059806a) (w 0x43419382f11306 0x22bc463871d0932 0x1cc4458a830db6 0x151436a889300b2))) (q (q (w 0x1ef4048881d0102 0x12e2022c035103e 0x25e402240c588da 0x18b40b680310f7a) (w 0x3141788819049e 0x1cc193865108da 0x222c4578a8300b2 0x151436a86db1126)) (q (w 0x1f4440f80810e3a 0x207404880350106 0x16604081c1008b 0x102417a80b50d3d) (w 0x1a2a041c431110a 0x2a8c3f1851508da 0x28a402c88210e3a 0x1b7c2cc86d51126)))) (q (q (q (w 0x20440680450a82 0x1f8a048c035103e 0x2cd43e886f31346 0x213404181b516aa) (w 0x221417a845d0da6 0x102405a80591042 0x224c040880d0862 0x4a40f840838daa)) (q (w 0xc3c3c080b9020a 0x178404187bd04ce 0x102410c83290572 0x24421888851146) (w 0x164410871d1452 0x1b6c45786d51126 0x1142a086df0b32 0x20e01a881f0102))) (q (q (w 0x190425e827d0b01 0x88c34d4091829a 0x1e9c433819d0a76 0x78415582b70fa2) (w 0x1b4c42688c70e3a 0x166436a88931452 0x150404184d70dbe 0x207c040880d008a)) (q (w 0x88c1df40c7806a 0x2a2065c49111fe 0x62405c80d70262 0x178c2c085ef0153) (w 0x118425e84c70bb2 0x1214241851508da 0x1a418780cb0a76 0x231c36e871d04ce))))) (q (q (q (q (w 0x224c51486db0d86 0x135c36f85990daa 0x203402285410106 0x32e01a881f0102) (w 0x16042f780a9061d 0x131c12f85d90bc6 0x14542368461097a 0x1c7429d84850906)) (q (w 0x1b544498a290dba 0x1142a086df0b32 0xd440f8081101a 0x171430f84088153) (w 0x2a424881a90446 0x28a406587bd018e 0x224c46380590e3a 0x150436f85990daa))) (q (q (w 0x135c01a881f0102 0x1bcc14b40838106 0x6345aa870f0fa2 0x1ef440d853b0352) (w 0x1a4484848f092e 0xeb446386c3109a 0x1b5436d86d30862 0x13a419885411146)) (q (w 0x207c040880d008a 0x20c1d1800f006a 0x15a007c0591042 0x14543878a8514ae) (w 0x26044c481a9016a 0x135c38b84fd0ace 0x206c369884d1126 0x150436a88c7139a)))) (q (q (q (w 0x2040228035103e 0x1b8c0b982c880af 0x2a8c2b987e305b2 0x3c20a8a4b00ae) (w 0x231c4e6881b0c4a 0xd440f85410daa 0x228a02bc081008a 0x1fcc19780570862)) (q (w 0x207c040800f0466 0x940404057806a 0x20840228035103e 0x3c11987f300ae) (w 0x20642898044804b 0x1b343714025804a 0x99c007841500af 0x1142a186df0b32))) (q (q (w 0x943de8035103e 0x84c4b482fa801f 0xc32012c68703b2 0xd61b785ff0b7a) (w 0x1622022c48b11b5 0xf613a803d000e 0x17415c821b025d 0xa6a02cc5a1060e)) (q (w 0x170423989bb049e 0x20e050809c8103 0x1a1c2848b031231 0xbc3f5409d81e2) (w 0x31e0be82d08153 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18791727109),(1,16711131221),(2,3252519),(4,7018530801072249300242270936801299),(6,19948530528352378747502596),(7,1785946),(8,162738928459817),(9,136905372393641),(10,13825851550),(11,15497035005296640696324),(12,1711436585058869325),(13,981874339568910491),(14,8043735282625010925736),(16,136905305038960),(17,968378385838825631),(18,8671010164367529828535),(22,175929981460525),(23,16711630906),(24,132506654793897),(25,162730741145638),(26,56494644202893744343087038635035475972),(27,1787965339641208836),(28,93699647064366900748673055),(29,9298113844448458407956),(30,126041954063492798623236120),(31,128657222672470),(32,574469165813545554062035067031),(33,1121528263040630937),(34,544989986441961492),(36,145140366901257),(37,145140367032329),(39,11275534473),(40,13423018121),(41,13423149193),(42,14943574136288721600516),(43,1441214009206030384),(44,6368899467725463390742096489185284),(45,27447902238),(46,3219739),(49,1842014031989407748),(50,8744815139666842198179),(51,1531292598487588937),(52,1657386792527724585),(53,8670951606027703206058),(56,13691617436),(57,186925366026317),(58,7707625168552599225120757863645188),(59,1053969314787303516),(61,27179466782),(62,19949416089176351397003268),(63,117111008805013),(64,117579473326188193699266581),(65,170427993464851),(68,1035946125621264534),(69,5050914272955948076487198339563672),(70,9298240006267430600903),(71,14295572633),(72,1032566817970741468189316857860),(73,7933054815982522138775),(74,441400595929514009),(75,68727597834285),(76,97318457409704),(77,68725650989081),(78,1040449723973427353),(79,138555176943817),(81,1116994974384062515),(83,10404224894390134603803),(84,12483231802),(85,9445768911865045909656),(86,75264303209111392236142744),(87,544992183451983894),(88,1261041432714747912),(89,13020446875),(91,16712073450),(95,1243008891927830546),(96,84634990354072692666343432),(97,106663500783765),(98,126035128844762112179011588),(99,8043627195683057197212),(104,116558635663509),(108,127558852731038),(112,1992455542037775835154),(113,10256777031044749778962),(114,1252047979033092119),(115,873787398823288983),(116,7158160952250988773529),(117,8523323608043005337753),(119,1040449724912754841),(121,968380584794800279),(123,819744752983539863),(124,7895963137012147077179),(125,16913473660),(126,1121528264113987696),(128,15704498285),(131,8671010159969147633827),(136,136904634491092),(138,136903896236219),(139,6789226065278635548808),(140,7158066371160383324296),(144,96716869672444415986302980),(148,2804202359321729925138),(150,563016479982190621),(154,7158192487895150117023),(156,986394983572717723),(157,72846488553457669969150120),(158,128657222615131),(162,1049459672946892960),(164,3858154158378334794876785833490233060478828548),(166,27716444195),(169,128108541468858),(171,2072825),(173,4612194979067458134084),(176,8892235968220457410713),(177,8670811988390464225443),(178,120960239001753),(179,1085478024403820697),(184,103366643761311),(192,544997684567212080),(196,1297054836638056472),(197,1135017065582338117),(198,1139539913106489500),(201,409874297281257480),(203,195720317820963),(208,1035923583082487973),(210,1745058),(211,15772295373),(215,1315075283132653602),(219,94569275629730),(221,170427993628707),(222,886463599383047497444481114147),(223,563016481458839637),(226,2039932),(227,1992455547536340697118),(228,107605245117662175701565479),(229,10847144912193109418018),(230,792304596947023523660511256580),(233,72846340749794557503545480),(237,8560118007651766681736),(238,819750800968704162),(239,100067035119783),(241,8892375605649040023688),(243,1373639670742876164),(244,196819494158374),(245,1333099027826548774),(246,2039893),(247,581901641826318762526434058398),(249,66527702081572),(250,1044962120968724638),(252,66527701794852),(253,90717830348868),(254,8892375579808234807432),(258,132506923262125),(260,544985588395778121),(263,129207046201526),(266,102266125508775),(267,1053937981793280162),(270,1342130966160039973),(271,7896035226495579611288),(273,21475205157),(274,131956832157910),(279,1062978718501658782),(280,103365435662357),(281,127008023060649),(282,118210252169369),(283,16711598134),(284,72846303932862655343345815),(285,136904701305001),(289,139104932946107),(291,1477242805352472646),(296,108202661200070158718353438),(298,153824579351120188967210600228734797815812),(299,130305819607213),(303,4169306461170087198724),(308,11216124826914795126824),(309,107603031922717144818294820),(310,9187518997883319148696),(312,1080978823360118984),(313,131954214576300),(319,1711436585126027349),(320,69521167556555820678529177),(321,14295179350),(325,881501563725473203316037394472),(329,309521582963542093562068041732),(332,11437373169107428753427),(334,1396148323769171990),(335,1040440378393026711),(337,74957828331947565580009490),(339,1747438439814627332),(340,117110606323865),(345,170982447611963),(346,117110270623897),(348,1769956437951479812),(350,1042375135155454495650383904772),(353,3252551),(358,1135043461243666541),(363,75263676006293291136254105),(368,114852565058361690081705988),(377,139101912670395),(380,128651250049084),(381,927844889882189994),(383,4464472393944639283225),(384,131957302050973),(394,15680173856103229587523),(396,13624737989),(398,1135036311398539420),(401,1396163716932059167),(403,25502392365),(409,881445952067738188455189225500),(411,8560329698827103183043),(413,112163609419970),(414,124836237972848892841336836),(415,66527702081604),(416,1058450378587398298),(419,71032214168626262086713493),(421,255041944849009797557095907332),(422,1468220762355195970),(423,1468229558448218178),(424,1468229559387742274),(427,471005632193306940539818799765952858914837),(431,10330595556177620475929),(433,963883583378350274),(435,1035945575865442498),(439,1783467236833591300),(440,1823999633479925764),(441,4169356015610334773252),(445,136355549855864),(446,1058449279075770522),(449,114856808255410536155144250),(450,1603451898894409763),(464,131957100445768),(466,563003835665784909),(467,181425458995269),(471,207183726814396440),(477,14499703851815465615364),(480,1711499815500619836),(481,1441199712735969304),(483,15906611389),(485,968374536541331609),(492,184723389907016),(494,1612345298024710191),(499,68727060529193),(502,138554572243051),(506,15385147557460670873604),(510,1794210),(511,1067480670539563211),(512,119861130461347),(519,3947945529536793509892),(524,16108044408),(528,2072817),(531,138554169589873),(532,104465886863513),(533,9150512907099087233144),(544,1805985234970443780),(548,563012081935884361),(553,112162736603173),(554,846779545894019226),(555,14832804012),(560,26911031326),(561,579401881477876986783128281129),(562,1711436585126027341),(568,17181573153),(569,26105724958),(573,441403346721996850),(579,229255355883570),(592,1044962120432017571),(593,132506654990537),(598,508961185731854340),(601,129205301371050),(602,1153054011530477773),(604,126035128844738471739490308),(605,14020489368602487259222),(606,26575487006),(607,828762947421675656),(608,10330559504839807803414),(611,26307051550),(625,14315236411082597957636),(626,15238127599858473697378),(629,13134590733973237112873),(635,563009331009085478),(637,574473699359187614264108327065),(642,855784545857069206),(643,21475729453),(660,954852741670437013),(662,132507057750176),(664,563016481123295317),(668,107603253283638882507440213),(670,441400596936146966),(671,1058463022971060378),(680,119861130461268),(690,1477227412391010374),(692,127007083389097),(693,26106093614),(695,114852565031340091310850052),(699,16712081561),(701,69822882502625414641688712),(704,1787965338231652356),(705,11806880069860931059744),(706,1769950939722170372),(707,11879686292),(708,93694924107839908392140818),(709,93700606421159527641382971),(710,28110846098317549125206020),(711,49483794989086),(712,66526628192329),(713,3449209),(714,441403346722037796),(715,216060678782980),(716,3547457),(717,68727597834332),(719,3252489),(720,26307076129),(721,1603340848153141321),(722,37479504587904174327562244),(723,13909408043658937589764),(724,26106224670),(725,2804112288977980194820),(726,213861655527428),(728,3383611),(730,463921344858890290),(732,1040445327000658083),(733,1747412050193326098),(734,3252501),(737,504461439227248670),(738,37480131907816965250711556),(740,127254089670637592743698436),(741,307042983687591149205452980228),(742,792315779326374006344888057880),(743,3514649),(744,3210116312178861694984),(745,3186971),(747,68727597604941),(749,15385025950923876761667),(750,126034501605920164077453380),(756,3219749),(757,3252517),(759,973117589113184533072333471748),(761,139103993028781),(763,51509349594487843047117902443731714052),(765,3449129),(766,22971214066320769101824004),(767,25692219515670119061798916),(769,3186987),(770,3219755),(771,1747458785141817348),(776,28454961202),(777,28253634610),(779,22818750469),(781,3449143),(784,1769956439092584452),(785,14429634631),(786,3416379),(788,563009331009085466),(789,3219773),(791,28110846098320297904275460),(795,16712007863),(796,1445695617258520584),(797,486442641530626068),(798,3383643),(799,3416411),(800,27985199154),(801,3219787),(802,162730875363336),(803,7220780480840172506153940813053956),(805,2435177402006230941700),(809,3449161),(810,3481929),(811,208922913775708),(812,28110846098317550266187780),(813,3187019),(814,3219805),(816,3219821),(817,846779546498089130),(823,3449173),(826,544986138151198745),(828,15533203472176424345622),(829,1441184869194620952),(830,127558852714665),(831,127558852468899),(832,127558852714679),(833,103366643802266),(835,1761442),(838,8892371085556134215816),(840,75264303209102596143120536),(842,129207046357162),(844,208915598811195),(846,15571148839),(847,846771849044107412),(849,1558357077675171866),(851,563016479579283481),(852,3481959),(853,100616656674964),(855,3416427),(857,1058448727910678691),(860,131955757547611),(861,2804125799776862306308),(864,210472778704242210344397905941),(865,3481969),(866,1324112719359836199),(868,100616455331999),(870,21475229727),(871,15772237997),(872,136904701452472),(875,127008023060630),(876,101166345371796),(883,68727060521001),(884,8121049138),(890,23892639749),(892,93700901641122298884218921),(894,103366375219353),(896,93700237486280254487330902),(901,229254751510547),(905,14020480361403232649300),(907,139104127639708),(909,831994842449396930543895257113),(915,195720318378052),(917,186923151433795),(921,1711436583582261277),(922,127008023036087),(926,1085496715363246236),(928,1603347994374742093),(930,10920801280799883427865),(934,129205368479907),(938,126458065084500),(944,6612365143110770136720751884181513),(953,1603350193397932105),(954,563016479982395465),(956,139104060408012),(958,1441290983744348269),(964,59380205125682),(968,15705358435),(1051,1085494518219350199),(1052,2941285),(1054,8120975410),(1055,68726389317673),(1056,187475122028636),(1059,129205301231772),(1060,3375225),(1061,22817710085),(1062,3383607),(1069,1117002666804420677),(1071,66527702040612),(1073,9150666053127594803268),(1075,1396163716932059161),(1076,3481957),(1078,126458468679782),(1081,132507057873052),(1082,129206173786275),(1084,93699573277390611413786708),(1085,1603335349118509092),(1087,970644126849359521332597170201),(1088,170435509968951),(1089,16712081639),(1090,16980353196),(1092,12349350045),(1093,3416445),(1095,131956831617048),(1097,3416405),(1100,66526158331924),(1102,27716763698),(1103,3407993),(1105,66526628192324),(1106,16712081591),(1107,127005875314838),(1108,16711999657),(1109,68727597662267),(1110,68727597662268),(1111,3481897),(1112,208915598639163),(1115,127008022913191),(1118,140754200436937),(1119,17181909145),(1121,175929444237353),(1122,11807213269707332485144),(1123,3416421),(1125,113262516822174),(1126,132506655056073),(1127,170428262178854),(1128,127558852468905),(1131,1396242891365900343),(1132,118211393167510),(1133,66526158290964),(1134,14228070405),(1138,732949363068065809792615391240),(1139,127558852403363),(1140,1135028616562311324),(1142,14228742341),(1143,196269000269892),(1144,486445390779555913),(1145,68727597793372),(1148,110512261275801),(1149,1342104577746755618),(1150,66527702040644),(1151,1603340847549161545),(1152,7342970121430263954332955709898786),(1156,195720251088973),(1158,1315105519970877477),(1160,1603340847549096009),(1164,127006882062499),(1166,544989436686442532),(1169,66526628192276),(1172,103912238424156),(1176,127558852354211),(1178,1053944575775555645),(1179,1396163717200535577),(1180,3449189),(1181,563009333223923780),(1184,139100770574357),(1186,1414163272303042586),(1187,1040435979876753577),(1188,1080980467190964308),(1189,1058450378654703779),(1190,626470202807119165991548706901),(1192,1053958868621434964),(1193,1441218408460599341),(1195,170427993702447),(1196,8744810636617775857818),(1198,68727597793340),(1201,8560329699926614810820),(1203,1135039063399309484),(1204,127008023109798),(1205,107605171330660042675683368),(1206,968378385838825625),(1207,563009331613106212),(1208,112161730027669),(1209,186923084324941),(1212,10920801280799883444249),(1213,116560581918872),(1214,6198790603742216781847),(1215,107603253337730456816025698),(1216,1603340846676647972),(1217,162730875363364),(1218,136355146301539),(1220,186922681573396),(1221,21475328031),(1223,1261054626854281224),(1224,136355147202680),(1227,1053959968133062742),(1230,131955623256148),(1231,131956832108628),(1232,208915598368813),(1233,170428262178838),(1235,1711499812279394396),(1236,270248416926629930),(1239,12101392913613734617113),(1240,860288694569083016),(1241,11584821018158222712851),(1244,3121463),(1248,89470250856639041773010968),(1250,940945655644488539371148222468),(1252,27716837426),(1255,14764613665),(1256,117661368910023),(1257,767592345487607828259956736041),(1258,441400596197990425),(1264,126458199416918),(1266,195717969240100),(1267,23891640325),(1276,209464213651524),(1279,53879761158166),(1280,140752253608089),(1281,107606205001440830249779268),(1282,138554371817629),(1285,25569280050),(1287,75264155630656303249506470),(1290,14765654049),(1292,1333127614860410916),(1293,16712081577),(1296,1878069770264944690),(1297,129758144192687),(1298,208915598770235),(1299,186922681475101),(1300,186938452254749),(1301,186922681638989),(1302,21475229725),(1303,103912238424172),(1306,1085495067035598984),(1307,66526292525078),(1309,856739739850376759401481732117),(1310,229256563843149),(1311,170427993702431),(1312,75264229494189392565485730),(1316,131956831862838),(1318,14647174186978827886626),(1319,1080992561818968124),(1322,1531292598890307604),(1323,139100771614868),(1325,1711436583985127484),(1326,131957100544084),(1327,120960574455877),(1328,131956832125014),(1332,842274297670394025),(1333,13691756731),(1334,112162736898212),(1335,1062978718233223331),(1338,1135009372893061174),(1339,175930249420841),(1341,968377284984799384),(1343,14758836437238692413464),(1344,1396243443336273970),(1345,208915598581789),(1347,175928102060061),(1352,229260523446379),(1353,11216124833512066236456),(1357,855785096552456355),(1358,229254349103172),(1359,117110606168217),(1360,129758144192675),(1361,139104060407995),(1362,11476992165),(1365,118209782268057),(1368,131954952347757),(1373,195720318345284),(1374,1080966173539803194),(1376,8560329682881567023240),(1379,846777346266767518),(1382,119860459299015),(1383,1135028614817333413),(1384,16712081609),(1385,128658297126984),(1389,138554573168797),(1390,195719647174733),(1391,129206173778087),(1393,1040432681274646678),(1396,8892393620597372215465),(1397,1044962120633344158),(1399,1117009269243183173),(1400,8744716069821761413304),(1401,8560226109437932535960),(1404,127006345191593),(1405,93700385060214147364872242),(1408,127008023011494),(1415,990909029768831124),(1421,16108044518),(1422,12544920987185862844436),(1424,13893099706),(1427,138554170458236),(1428,138554573144173),(1429,138552223965370),(1430,11437945198284961669158),(1432,103365435662484),(1433,140751448293528),(1437,128656149364835),(1438,100616321048724),(1443,129758144192685),(1444,1711496513744511068),(1445,9150404808061968646292),(1449,66526158290973),(1450,103366375317668),(1459,138554572243047),(1460,138554573111420),(1462,128658297225300),(1463,128658297241686),(1470,8523323606392395554974),(1473,138554169589859),(1481,927846539149631651),(1490,10805797016),(1496,1711554783766814749),(1500,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471972 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec001823b133d 0x1002009c1570026 0xc2a840cb822a 0x22940018a5c819f) (w 0x12ca06bc15701f6 0xabc012897b154a 0x35c04f80430026 0x22944cf8157114a)) (q (w 0x33c0ab80fb0006 0x4e0ab80fb022a 0x115c52f40cf87de 0xb6417581a912de) (w 0x9b415482b5019a 0x33c43684e70026 0x6c40b140d78a26 0x33c452822481f7))) (q (q (w 0x220c07e826c8207 0x4c06780d70206 0x35e5358af0819f 0x4c1f880cf0389) (w 0xdf4176853e8027 0xf1c26740cf834a 0x4c03540fd8426 0x33c16783f107e6)) (q (w 0xf141dc8a6e80d7 0x5dc07e847714d6 0xfc44a581590036 0x1ae03581a50682) (w 0x165a067ca410939 0x283c1b340fd81ba 0x45416b86908207 0xffc26a410580d6)))) (q (q (q (w 0x1352086c2111446 0x2aa087c1df159a 0x119c3ff80ad07d2 0x26742be8ad1117e) (w 0x1ac08a800f0932 0x127a055c1c50006 0x129c25a849d021e 0xc7c05940ad8afa)) (q (w 0x1ac08a82d5018e 0x133c26a8adb108e 0x2ac40180ad0486 0xc0358013022a) (w 0x1a1c08140b3838a 0x11d2063c395072e 0x69c06384cd12ce 0x8440ef80cf011a))) (q (q (w 0x90c05982130416 0xc0558803015a 0x4c0358115038a 0x4340ee849e811b) (w 0x74082854d0196 0x201c04683e705b2 0x1ee40558803015a 0xc03581150026)) (q (w 0x236454801d838a 0x234055ca1b133d 0x714001806b003a 0x220c035c0b7003b) (w 0x2b64e7830e811b 0x2db2055c1ed0155 0x23400e81c50006 0xdba05bc3ef0167))))) (q (q (q (q (w 0xfc400740c7806e 0x203c067c4670197 0x118a081c0b7011a 0x2dbc28b87c1117e) (w 0x15f450d8ad115a6 0x23400e8013046e 0x2cc0358103016e 0x760d182168027)) (q (w 0x1e6c49b89b90d31 0x7141f780f907ce 0xabc11b82bb005e 0x52c02c406b8026) (w 0xc2c2368467076a 0x18d451289a70612 0x186430d888b0c4a 0xb7c39488130b16))) (q (q (w 0x166009802f038a 0x23615782bb07de 0x71404682df00d5 0x892035c013005e) (w 0x1b442aa815307de 0x18da035c01300d6 0xfbc01080590116 0xf9c3dd402180d6)) (q (w 0xb7c1f8800f08ce 0xfbc009802f038a 0x119c00740218042 0x22a41f78a6080b3) (w 0x1c02010c021019e 0x9d44e989a312fa 0x1ae009802f046e 0x1e943b982df0399)))) (q (q (q (w 0x11fc3dd87190fe2 0x21b4233846b1342 0x222c31a8153001e 0x1ac30c861b118e) (w 0x22f445282bb07de 0x15f450d854f0aa6 0xbc0e280211106 0xf9c40340218026)) (q (w 0x1ffc088805880d7 0x16601081c50006 0xb7c02c888300d5 0x843dc8013005e) (w 0x10a02cc1c50006 0x11ac0e640438aee 0x186c27b863509e2 0x3c43c81c3107e))) (q (q (w 0x22940888803046e 0xbc16f87151106 0x27c02187a30026 0xc3dc80590ab2) (w 0xb7c0358021038a 0xc3dc8013005e 0x2aa001c021038a 0xe01080031152)) (q (w 0x28b4187846b075d 0x9d44ff40138c6a 0x102405e85fe8043 0xf941c0402f880e) (w 0x16625b84fa8087 0x1ae24184850bed 0x22e2128173014d 0x23601588a30e29)))))) (q (q (q (q (q (w 0x209a04fc0030985 0xc3d740a78006 0x2ce00188088157 0x1fea05bc0031029) (w 0xc41a40bd8006 0x40e001883081f3 0x20b2082c0030fb1 0xc396410d8006)) (q (w 0x44600187c4821f 0xafa08ac0030afd 0xc1bd41278006 0x4c60018862825f) (w 0x10aa0a0c0030df1 0xc166414b8006 0x556001885a82a7 0x26120abc00315dd))) (q (q (w 0xc15141598006 0x28e00180a282bf 0x13920b1c0031695 0xc4c8416d8006) (w 0x5de1e586868007 0x15ec0ed8273128d 0x74c11c417983aa 0x5f62588ae302f2)) (q (w 0x5e20cec42f001d 0x5f20bcc04d0962 0x13425f81d5009a 0x68e46e810e82fb) (w 0x3e20d3c4a903c5 0x150c05b41b58a82 0x71601485fc8383 0xa020b0c2ad02c1)))) (q (q (q (w 0x23408741d3855a 0xee01d80f8811b 0x5220dec00b0379 0x14ec0354027804e) (w 0x5261fb800e80d7 0x3a0ebc3fd001d 0xe7400741db8732 0x78e1c9800e83bb)) (q (w 0x3a0f2c39b001d 0x113400741ed8896 0x836227800e8403 0x3a10bc42d001d) (w 0x4cc0074137826e 0x3e09c800e8267 0x6a09cc41f073d 0xab408b401b883e))) (q (q (w 0x71c00380e0822f 0x11da003c49b07ba 0x8d2070c191041a 0x28aa0e3caab04b2) (w 0x8662a086d51126 0x296a10dc4a9093d 0x14ec16542219416 0x8ae4a88806844b)) (q (w 0x8de08684d90205 0x5c211cc8b71555 0x72042c085003a 0x34400ec2d50d06) (w 0x2a8a11dc289050e 0x83403842438402 0x10840a9424b83da 0x24c40eb4153846e))))) (q (q (q (q (w 0x9660f284cc846f 0x75a12dc3c504e1 0x57a130c13306fa 0x71206fc0df01ba) (w 0x123c24b84850452 0x13340ed807084db 0x9ce28a84c684e3 0x1a1a140ca6f03ad)) (q (w 0x77426642859542 0xa8c39e800e8547 0x76c26942af8266 0xafe1c584c88577) (w 0xb2621a88411639 0x1cf443a806d0271 0x23bc2d1401f803e 0x43405e80b302ae))) (q (q (w 0x23c405e406d82a6 0x61c12f42cd8166 0x5fc1298302859f 0x73c54d82a503ee) (w 0x23c0e7821e83ef 0x7da0e7c3ef034a 0x33c05b41f78362 0x6c409340cf87de)) (q (w 0x2da10fc28d0512 0x334587425388ce 0x2044287881285a3 0xa0a16bc46705ab) (w 0xb6e065828388ce 0x5c400d40cf819e 0x6920b8c20708aa 0x6141674207843e)))) (q (q (q (w 0xb3e23387a4843f 0x87e184821f0615 0xb7635c846713c1 0x24420bcc2b102f1) (w 0x274443a42b189d2 0xbc63c8883c85d7 0x34629480d112b1 0xb4c5c985b90339)) (q (w 0x201c4a6882a85a7 0x5c2186c50f019e 0x5c62b9888508be 0x295c26b81a91301) (w 0x226421880b51546 0x150436a88c70b22 0x33c18688050fee 0x2d4c2e2430d8832))) (q (q (w 0x1ca408182d70262 0x2d4c1534131900e 0x146409881490ad6 0x231c4bf890909c2) (w 0x150419784810daa 0x40c39487f9100e 0xc7e28780cf0ab2 0x15ca195c4370ce9)) (q (w 0x26cc2cb43458402 0x23fc10e83658a76 0x11cc30386091302 0x2d4c46d807b098e) (w 0x876197851508da 0x3541b3c5971079 0x9d451f803d098e 0x43439287d51346))))))) (q (q (q (q (q (q (w 0x8245a985ee81ab 0xde628a858f098e 0x159447f83431675 0x5bc18785250a46) (w 0x43439281d506f2 0x1b341bc437b865e 0xdec3e0837984ce 0x1c94197821d01aa)) (q (w 0x195436a8625118e 0x1b7c2cc884d0db6 0x4342a086d30a2a 0xdee310821e81ab) (w 0x1f9c40280d51635 0xc3418f87f71056 0x2b7432340d5819e 0x170a186c53b04ee))) (q (q (w 0xc8e191831f92ae 0x14e456e82230b95 0xdfe3fc8729123a 0xdfc29d847f0645) (w 0x231c4098a291146 0x1b4c42686d51126 0xcbc2a286df0b32 0x163a1c0c7f9100e)) (q (w 0x2aec01684f50412 0x231c03d85c30d6a 0x151436f85990daa 0xdfc2c8438b865e) (w 0x9244ab8a2d0a76 0x11ac0a443938ff2 0xe4c1ccc38b072b 0x1b5446384c50ab2)))) (q (q (q (w 0x1b7c2cc86d3109a 0xe0420a87f90a8a 0x1f5c40384c50ab2 0x21d40eb4381819e) (w 0xe6e48c81d68727 0x11fc412839313a2 0x1ae451488a306fe 0x1fe419784c50ab2)) (q (w 0xbf41098134873b 0x25a4580801505f6 0x1eb44bc87c303aa 0x2094184809d05b2) (w 0x91428d8249049e 0x1b7c2cc86db115e 0xe7420a83950716 0x224c46384c50ab2))) (q (q (w 0x1fe436f85990daa 0x3541c088070a82 0x5a40c64135819e 0xb2c0c182d90246) (w 0x924126830f0612 0x2d429d847f0b86 0x11b444c820106fe 0x204c35c8a291146)) (q (w 0x231c19784c50ab2 0x166436a86251126 0x1fe440385410dbe 0x108c112837e8247) (w 0x93451681490b22 0x1fe426285590492 0x231c09184150732 0x1b7c2cc86d50c4a))))) (q (q (q (q (w 0x1fa43fc88070a82 0x33c06a84c5026a 0x98403841238ab2 0x17cc1c981db05e6) (w 0x190406e84ac826b 0x1f7c13a89a308da 0x1c543ff8467026a 0x78404f4225909a)) (q (w 0xa543208a810d8a 0xdc1928a02848b 0x1412287150a76 0x17cc1ca8885097a) (w 0x200c46387ef0a2a 0x91c1bd42618a26 0x28fc1a18273007a 0x9843ef827511ae))) (q (q (w 0x21342cc8225082a 0x1b6c36986df0caa 0x1fbc38a85490daa 0x1de201ec5131006) (w 0xb1a112c06f09fe 0x49631085ef024a 0x13a419684430bb9 0xe44092805f07ae)) (q (w 0x189429d84830b2e 0x9c202fc65d0c86 0xac42f741258e2e 0x49409f88c700be) (w 0x1f7c2368273044a 0x16642338201026a 0x1ffc2a086d50dbe 0x1fbc38a84c50ab2)))) (q (q (q (w 0x181c4a982b880bf 0x4fc38b8aa2844b 0x89638a82b1044a 0x394136836b0215) (w 0x28ec21280330a4e 0x111c30382b904be 0x1092019c65d00ba 0xe3401981510286)) (q (w 0x72c1a88247043e 0x166411284850906 0x1b0c45786550b9e 0x1b7436f88c70c7e) (w 0x1e8c2a086d50db6 0x171c00282c3013a 0x118425e84730c86 0x13142ac839504e6))) (q (q (w 0x10543f787150a2a 0x4d42f988850582 0xce28988030f9a 0x87c3dc81770f45) (w 0x17638a86211186 0xcb4241835106d9 0xb0c02e83d70562 0x14542898273097a)) (q (w 0xcc3ef8395082a 0x1b7c46386550b32 0x17c2a086d50db6 0xce3f7803d0f9a) (w 0x181c041859711fd 0xf60d18a291132 0x181c18484eb04d9 0x8245a9825f0572)))))) (q (q (q (q (q (w 0xcbc23987190b1e 0x26041d1845280bb 0x22643038445016a 0x68c51488a308ce) (w 0x1974239855900ba 0x119c09a405f865e 0x9cc02f87f101cb 0x1b5444988c70a2a)) (q (w 0x17e2a086df0b32 0x17c085c46b0269 0xf410e87c880bf 0xf6239805d0346) (w 0x20f451485cd0d89 0x1f2c13a8937119e 0x1401e87dd0fe2 0x231c28a8273097a))) (q (q (w 0x213436a86251126 0x150436f85990da6 0xe62368038807b 0x50e01c846d0f9d) (w 0x33c262805f007a 0xf62a086d3109a 0x39402ec05d0fe1 0x1b7c2cc86d5118e)) (q (w 0x1a40d7405f8a82 0x121411183d7044b 0x164447f8981088a 0x1b6c36186d5118e) (w 0x19742f486df0b32 0x236c1b2848e848f 0x17bc03083310406 0x181c12387dd029a)))) (q (q (q (w 0x231c0d184671452 0x1b4c36a86251126 0x11cc2a086df0b32 0x1b54463805d0c0a) (w 0x1762a086df0b32 0x2be4453817f03dd 0x9cc02f805c82ff 0x33c28a84c50ab2)) (q (w 0x17e04f867e80bb 0x203c0f78af903ae 0x5ac235810b08da 0xcc01e851300ba) (w 0xf606a8123019e 0xae430382231301 0x163c425820916a6 0x1b5444988c7065e))) (q (q (w 0x1762a186df0b32 0x14ec01b83291405 0x1f2c2f98885048a 0x166402e87110fea) (w 0x1b4c36f88c7109a 0x105428985430daa 0x12f4002847304e6 0x9d4122410b8a2a)) (q (w 0x1f743fa87cb109a 0x150c02e86d50da6 0x11cc289810b082a 0x145425e800504e6) (w 0xf6412f85268217 0x19d2123c6070407 0x25cc10f824702a2 0x166409a809d0f42))))) (q (q (q (q (w 0x1c443fa88930d86 0x17436a86db0dbe 0x19a423984150a86 0x51c491409d80b6) (w 0x18842f7830b086e 0x166436a889312e6 0x163c0a3c5430dbe 0x17438887dd04bf)) (q (w 0x42c04e8473082a 0xe5428a82730a26 0x3540678033007a 0xbbc01240338246) (w 0xf5c1da8526807b 0x17a4236827280bb 0xa7204ec1e1035e 0x12f406f80050d8a))) (q (q (w 0x2a4426846d0a2a 0x272085c483090a 0x1a5c31889810446 0x4143c484850216) (w 0x75a04ec1e10146 0x27604e8b550362 0x2a74361805d0889 0x9cc30c861d0cba)) (q (w 0x120c06f846d1346 0x28c0828789090a 0x2a4088851504ce 0x48e33f81d680bb) (w 0x4fc04e809f00ba 0x15641a2818d09ae 0x2cc0aa80b701ca 0x80406780bd0206)))) (q (q (q (w 0xbdc17a812480bb 0x119c01980d500ba 0x29a02ec033016e 0x40c02e809d8a26) (w 0xf4107405d8066 0x63628a8012807b 0x83e06a803d00b9 0xa3412d815d08ed)) (q (w 0x1a1c0e881b112d2 0x186c440849e82bb 0x99c28a82550026 0x4140ae809f0222) (w 0x55408180bd021e 0x17a12ac0a90932 0xbdc12a868702ba 0x2cc27f8717110a))) (q (q (w 0x52410780cf0066 0x1a8a02fc0d500ba 0x11ac0af86cf0256 0x1214241863d0a2a) (w 0x2214203847b0cd6 0x1494184412b8862 0xd0c329863306da 0xb1425286270c4a)) (q (w 0xbd426781ff042a 0x28c095857305b2 0x52405480cf0166 0x117c0d98a7a8257) (w 0x5763438573110a 0x11c1a186390611 0x27c08884a104ce 0xb6417b85290d56)))))))) (q (q (q (q (q (q (q (w 0x76455580ab02ba 0x35402f812b0d0e 0x2cc0aa8103017a 0x83c02e8033019e) (w 0x2a8c5a3888480bb 0xcc02e812e80bf 0x1de40ed84cc8067 0x88c0d7405d8402)) (q (w 0x179c2c28329092a 0x166428c85a9098e 0x9e436a86df118e 0x151441e846d04ee) (w 0x78425888d10fae 0x33c40384810e52 0x2424514840e81ab 0x6b446388930b32))) (q (q (w 0x217c36a86df08da 0x120406a87c30a82 0x1ca441588071026 0xcd402140d5819e) (w 0x8fc061897106aa 0x1341438ac1003a 0x10e25882b71662 0x6c416a846703ad)) (q (w 0x33c02180d114ae 0x91a021c30105de 0x28ac239812b8cca 0x1f0423680690a2a) (w 0x1b0c2cc850f1452 0x1b5436d86df1126 0xfc0d1854314ba 0x99c0568068807f)))) (q (q (q (w 0x354021803e815b 0x135c0198369019e 0xb5c121403f8832 0x171201fcb1b007e) (w 0x265c409404388ce 0x90c0b8868681ab 0x12c40db415585de 0xf240a489630036)) (q (w 0x8fc042807107ca 0x55418082ef003a 0x23645be86868037 0xa1c068811301de) (w 0x554180801b14ae 0xfc0678b1b05de 0x1464325401b8066 0x231c247801d8652))) (q (q (w 0x1b54236827b04fa 0x1fa42408541107a 0x1ca441588071026 0x7e201fc01b019e) (w 0x1841988a2b044a 0x131c2f48a290bde 0x5342cc846d0a2a 0x1b4c36f88930d86)) (q (w 0x1f9c2a086d50db6 0x143c39288051022 0xfe00d80cf007e 0x4c2042c3290c95) (w 0x11b413d827d003a 0x12043f48729107a 0x20ac27084df1056 0x33c115801b0ab2))))) (q (q (q (q (w 0x181a00ec03f01aa 0x145423684731452 0x1b5436f88930b32 0x33c11581a30a82) (w 0x106401f801d01aa 0x1a413281ae803b 0x843eb403f8302 0x1b5c34380d31232)) (q (w 0x120458d835b0fd2 0x235c3ea40219056 0x2c6c1ad86871232 0x1f9c2a086d3109a) (w 0x7420c80210a1e 0x4d200dc0330036 0x1ffa00ec01b0d72 0x4d4067802188ce))) (q (q (w 0x250420640d18036 0x4ac198843303f2 0x231c44986c313ce 0x3562a186d50db6) (w 0x4fc28a846b08e6 0xda402f84d70e2e 0x34400d81350066 0x39405b401d803a)) (q (w 0xe3a00ec01b003a 0x51424f405f8752 0xc3c48c81d90306 0x166446787d703ae) (w 0x1b7c124824f109a 0x1fa42a085c30da6 0x8042368499098a 0x268c07e864081a3)))) (q (q (q (w 0x1ee2072c84d04ea 0x3943e68569015a 0x1b7c36185990efa 0x150c36a86db0da6) (w 0x33c3ef82010346 0xfa056c46d04e6 0x8640fc848f090a 0x1df401fc2030662)) (q (w 0x17a406781a31452 0x1454239866504e6 0x1b0c36a8893118e 0x150436f85990db6) (w 0x11b4100803306d2 0xcc00d80d1015a 0x4940378778815b 0x181c01f406f8e2e))) (q (q (w 0x2b201fc4730cca 0x15a42c140ad88ce 0x9ca068c14302de 0x166406880e584be) (w 0x150c36986df109a 0x1ffc3f085150e32 0xcc06780ad1026 0x17c19f40ad803a)) (q (w 0xd2c2c283290bb6 0x131c320864304fa 0x20940a6851b08fe 0x28a401f405f8fd2) (w 0x1b0c36a8893118e 0x150436f85990db6 0x17c13985e90a2a 0x13141b4846d08ce)))))) (q (q (q (q (q (w 0x150436a86d30346 0x2b453080cf133e 0x17e00e801b0066 0x414051810b1139) (w 0x123c4868496815b 0x181c2f780610662 0x19ac31885e91452 0x2a408780ad0d2e)) (q (w 0x34624180de815b 0x21340a6889d052e 0x3f608280a30152 0x1afc0958a2b00d1) (w 0x4fc26b80fd0cd6 0xda4056806f00ba 0x33c059810f0066 0x11cc233820104e6))) (q (q (w 0x176081851508da 0x6a431a85fb1431 0x60c3648ac7061e 0x72c24f837508ee) (w 0xbdc0ca891903b2 0x444037826703ae 0x40c01982910ad2 0x174100801b014e)) (q (w 0x1423385130036 0x40c28a846d097a 0xa5c24280d080bb 0x186c05181050c26) (w 0x2dc00e805c80df 0x28b4174401d80be 0x18ac30782690612 0x146c01684c700f6)))) (q (q (q (w 0xb040f08233104a 0x1762a186df0b32 0x17e00e803d0035 0x70c069862303d1) (w 0x2a4c18540ad815e 0x1743e140d1861e 0xe5402f8825015a 0x15642a186db0d52)) (q (w 0x1763eb8033003a 0x1ca43a0802d0571 0x166436a88c7100e 0x2b623f85430dbe) (w 0x5dc02587ad131e 0x1b742e7880703c2 0x160207ec59f0a86 0x10dc19489230176))) (q (q (w 0x1f0c0de80ad16a6 0x524394841501fa 0x150c36d86a9100e 0x146c26384bd0586) (w 0x1741ca805f104a 0x33c00e803306d2 0x1a1c48c87d680bb 0x13d2056c35b11ae)) (q (w 0x2aec28380bb92e6 0x190413e85850652 0x163c2638661029a 0x231c40387290ab2) (w 0x1b7c2cc86d51126 0x11fc2a186d30a36 0x21340568825072a 0x105426285430da6))))) (q (q (q (q (w 0x7402e87e9019e 0x1cd202ec0330036 0x8c43d440ad86b6 0xfc21b898f1246) (w 0x1b6c36186d5118e 0x17a42a186dd0b9e 0x167c0f0804b098e 0x144c28a846b097a)) (q (w 0x28b430380d4807f 0xbbc01f87bf04ce 0x11ac23986df0b32 0x1b5446386f50a2a) (w 0x33c4cf85130a86 0xcc02e836900be 0x51a01fc01d0292 0x9cc3e687c90e12))) (q (q (w 0x5240dc846b0536 0xd6c36b84a501a6 0x17e0a382728097 0x1f4c13a8a3f01c9) (w 0x12c3f286f5133e 0x213436a88c7082a 0x144c2a186d30a2a 0x524235805e8097)) (q (w 0x2b43f286f5133e 0x150c36a88c70a26 0x33c02e804b019e 0xfe01f8033003a) (w 0x29a025c35b0949 0x6c00e8513007a 0x3da01ec03f0206 0x1a1c34a80ff010e)))) (q (q (q (w 0x99c30d841d0026 0x77c08888cf0292 0x145402582330372 0xd6c05481050206) (w 0x7400d803d013a 0x6e01f81030066 0x27201ec3470511 0xcc00e801b015a)) (q (w 0x6e210803f0206 0xc7a00ec4811009 0x1c6a019c84d08d6 0x89c153403f865e) (w 0xca41848b530e4e 0x131c13e85810c42 0x14642d4883d097a 0x166436a88c70902))) (q (q (w 0x151c369814d0dbe 0x1b54449897300bb 0x27a02fc54708d6 0x12c24f841b114e) (w 0x27634381d91232 0x27e27082230921 0x120427081ad0921 0x3562d2830a81a7)) (q (w 0x2472072c72b006d 0x7ca07bc1bd0356 0x38a07ec1c50b96 0x49c11d40e38b8e) (w 0x9cc06e83668217 0x213451f89a30b1e 0x3762a286d30a2a 0x2932089c597091d))))))) (q (q (q (q (q (q (w 0x1f72092c4bd032e 0x2aaa098c7df11fe 0x1e2209ac1c70342 0x27942c0414382ae) (w 0xc9c2b7414586de 0x12a406c414788da 0xfd436a40d981de 0x48e254812281df)) (q (w 0x96415183630735 0x576236829282ab 0xaba077c0ef0a81 0x3ba099c13310e6) (w 0xe92046c435011a 0x41c5c94171887a 0x41e0eb894b0426 0x124456e82290b19))) (q (q (w 0x12a409d418182a2 0x7fc17d413b87d6 0x7c41b583328307 0x8a413184970a4e) (w 0x22bc36186d5118e 0x15aa0cac5430db6 0x10e40ca82a70a2a 0x1b54445855f02a2)) (q (w 0x6562cd84e70a86 0x65e193862f00d1 0xc7a0d0c46b0b55 0x5440cb41ad947e) (w 0x1b1414a41978abe 0x14ec51f84bd000a 0x2134273822910be 0x6842a186d30a2a)))) (q (q (q (w 0x157c0a885150872 0x139c2a186d51116 0x12a451a41b38b36 0x1cc420785ca837b) (w 0x16a20e1c01b08d6 0x77426a41cb88d6 0x7a612c822e83bb 0x7c6276843911e5)) (q (w 0xc520f9c01b084d 0x119c32f8585071e 0x11b41a5805b098e 0xb9c09641f984fa) (w 0x80e2b582a70403 0x2684107c46b0971 0xb8c09642199116 0x4b62a186d50432))) (q (q (w 0x13cc2af82290921 0xb9c54388ac8433 0x79c06842238972 0x1664111816f1772) (w 0x231c44582190dbe 0x146c36a8a3d08fe 0x13cc1dd41e78a86 0x89e00d87ec844b)) (q (w 0x1432115c01b0f8d 0x6c285422f8036 0x8ee00d88168463 0x20a2121c01b0ff9) (w 0x6c41942478036 0x96600d880a84ab 0x3e212dc01b0f61 0x6c3ed40f98036))))) (q (q (q (q (w 0x98600d882e84bf 0x1cc208ac01b0229 0x6c47442698036 0xa6e00d8a0484e3) (w 0x2ca2157c01b1655 0x6c59342b18036 0x6d600d81b4858f 0x2e0a16ac01b16cd)) (q (w 0x6c53a42d78036 0x62e00d818a85c7 0x2da2174c01b1639 0x6c1f642ef8036) (w 0xbd600d8ace85e7 0xc7201dc01b0075 0x6c16442f78036 0x14540e482948037))) (q (q (w 0x541ae84a48593 0x138c23282a685f7 0x1661f580588603 0x7d625181f503ad) (w 0x21e04380f50111 0x3d417e85050d0d 0xd6c1198af28113 0xbf401140f587d6)) (q (w 0xc2e233823a8047 0x16aa105c20b0495 0xec417f424b83e2 0xbfe27683d711e6) (w 0x98c2af82290e89 0xbfc1b9426389de 0x2c41af856085ff 0x222c131804705fe)))) (q (q (q (w 0x173c36d88af0daa 0x572058c54b0dba 0xbfe54182638a2a 0x52218ec1e507a5) (w 0x86437a8a3d0406 0x146c36a88c71116 0xc2218fc47f0a86 0x16644d0898b0d76)) (q (w 0x1b7c5dc843d1116 0xb7c2a188ab0daa 0x1c843f28803064b 0x2ea18fc3ef063e) (w 0x141c0a4856b0d62 0x166436a889304b2 0x145c289851b0dbe 0x24205dc2470a86))) (q (q (w 0x2aec194814908d6 0x1b4c463851b0176 0x89c13485430daa 0x91c23f83ef04b2) (w 0x2140fc4091863e 0x11b43a0851b0a2e 0x2160a6847f04fa 0x1bd451e82030195)) (q (w 0x1b54463888b0432 0x2ee2a1847f0a36 0x7e616f898b0b1d 0x7e42368bb90971) (w 0x2a0c0ae412d825a 0x2ec09687e10fbe 0x166437a82190a36 0x1b5436f88c71116)))))) (q (q (q (q (q (w 0x2ee048847f0a86 0x289423384f10b19 0x1b545dc888b1342 0x4b62a188ab064a) (w 0x2ec39087e5101e 0x21441e40bb8122 0x231c18580cb04b2 0x150c36a86db0da6)) (q (w 0x91c113823b08fe 0x21604880bb04d2 0x24638485a70fad 0x232a05dc0c30239) (w 0x168c3ee41f991b2 0x2a443f3431f8fbe 0xcce07787a2865b 0xcd639480ef100d))) (q (q (w 0x104c157831b0675 0x1a0218dc0cd0552 0x75410d433b8952 0xcfe21a80208437) (w 0x15741a2c4d70275 0x86c41b8123067e 0x51c3f043478676 0x185c4458a250fbe)) (q (w 0x51e2a286d51126 0xd46080895d126a 0x1b544458837068e 0xcee042833b0a8a) (w 0x521a3c4a90cf9 0xd1c042435d95d2 0x128c09c8ade86bf 0x12a419b84f9093e)))) (q (q (q (w 0x4e6065813b07d6 0x161c04c88e70349 0x12a429a80cd0952 0x28bc103409987d6) (w 0x26402781bd0822 0xcec1af81390202 0xb440384099810a 0x90454f420788ae)) (q (w 0x8c211fc207047e 0x49c0de833904ae 0x26414d823f009e 0xcec042835f0272) (w 0x133c10a849e8133 0x12ea09cc53504de 0x4e20dec467067e 0x8561f580850952))) (q (q (w 0xd541ae80c30231 0x1340b38ac1034e 0x4661f584a9056e 0x51e04c8149028d) (w 0x2d240a384350e25 0x257436a89351116 0x85408081478a8a 0xe42e142158132)) (q (w 0xb8c4268b2d049e 0x23e42a2895d0da6 0x126426288cd10e6 0x135c19d851f010a) (w 0xf241184039842a 0xadc02681fd070e 0xe40a3423187d6 0xe604c821509ae))))) (q (q (q (q (w 0xd420a3c33f11e5 0xe409d809901b2 0x28941964215810a 0x151436a888b0202) (w 0xcec09d8215024e 0x21ca01cc0850072 0x135c0a380e181c2 0x21401c80d906a2)) (q (w 0x2cb204cc3eb0132 0xb8c25488cd0d3a 0x1b4c426833b12ba 0x135c04280990a8a) (w 0x169c40340398072 0x75c0d8897a8133 0xe0c46b8090828f 0x213436a888b010a))) (q (q (w 0x2643ef40918da6 0x85627386b88133 0x127c252837508e9 0x10c40d281d9022a) (w 0x150c36a888b134e 0x204a11fc0850072 0x139c096c039025a 0x151436a88930c2e)) (q (w 0xe40a4823f157a 0xe409687e88483 0x1f8404b8262825b 0x157c0a88a250fbe) (w 0x150c36a888b11e6 0x1b5446389e7025a 0x52412080978a86 0x2b419f4241847e)))) (q (q (q (w 0x150c36a888b134e 0x90411f8039010a 0x5240488542847f 0x21411f803906b6) (w 0xb6c04b803985b6 0x244273812c8123 0x150c36a88930c2e 0x6b201cc2db0072)) (q (w 0x77c252409184ea 0x4b62558236812f 0xe40aa41ad810a 0x274404b80850292) (w 0x6b401c84cd099e 0x1e7a04bc149010a 0x26244c084830d82 0x4c43da86fd00ce))) (q (q (w 0x4fc16f87dd0fbe 0x2a9426a413185b2 0x3240b4828d042e 0x14b20b4c20d0322) (w 0x4c40b481271112 0x21cc2af820d05b2 0x222c065809709ae 0x150c36a88c71126)) (q (w 0x37204bc039035a 0xcbc13640dd84ea 0x139c19288068263 0x224c30b888b144a) (w 0xbfa0b4c5430daa 0x1fa43ef87e1064e 0x524065861702d2 0x150c36a888b1126))))))))) (q (q (q (q (q (q (q (q (w 0x2443e74097812e 0x1c340d987c882d3 0x169c2338718835b 0x6520d6c543035a) (w 0x139c4f341df8e1a 0x85e19381cc841b 0x8de3ee87750fbd 0x156c18482490b85)) (q (w 0x21424c88b108d6 0x1b7c2cc851f098a 0x222c1f78237144a 0x25c01c85430daa) (w 0x119c0b487e0846f 0x5a60428499109a 0x131404280311092 0x119c3f0423f8a3e))) (q (q (w 0x1eec16f82168483 0xc6c167800108ce 0x5a423584310872 0x147c26282411156) (w 0x173c36a888b0da6 0x150c36f85990dba 0xe404b8237047e 0x1b5444581bc82d3)) (q (w 0x25c11b81690a8a 0x26638a809882d3 0x1ae40f0817f0359 0x269c21a809907de) (w 0x150c36a888b012e 0x6b604281690072 0x169c0d681df0f69 0xfbc46386b9041a)))) (q (q (q (w 0x222c4d384350132 0x5a404b85430daa 0x24d42408180812f 0x231c44589e70abe) (w 0x4042a188f30daa 0xc0204cc403012e 0x157c49a81cb05ca 0x10ec463888b13ce)) (q (w 0x4042a188f30daa 0xc7a04cc099012e 0x222c2af893505be 0x26444f8101118e) (w 0x4c201cc0970072 0x40452e83a100ce 0x266235824a812f 0x172098c88b0e65))) (q (q (w 0x17613082d70e82 0x97c13a89c90121 0x1514369884d0246 0x147c11380850932) (w 0x36407a41698072 0x12a40b484670476 0xc2a07ac039010a 0x5a601c80cb07de)) (q (w 0xb6412d82ad051d 0x191418481a9008e 0x170c115825d1306 0x21424c84c502fe) (w 0xe411d846d0486 0x11b444c80b500ba 0x147c13481490476 0x1b6c45786d5118e))))) (q (q (q (q (w 0x9642a186df0b32 0x89c07a824302d2 0x1ba4048405d8072 0x126402e825f04ea) (w 0x150c369884d0a3e 0x1760428039044e 0x7ac29d81c311fd 0xc418482cb0456)) (q (w 0x97c1278249049a 0x2d4c04885c30846 0x824235805f0b22 0x5a412c818b00ba) (w 0x1894457884d0b32 0x1b6c36986df118e 0x3d412185430daa 0x89c13480850932))) (q (q (w 0x2a7202ec51f0072 0x181c1988069075a 0x5bc26384730c42 0x99c461830f145a) (w 0x15a411580cb04b2 0x1b6c3618269010a 0x89c28a86df0b32 0x17412a85430daa)) (q (w 0x37412f405f8072 0x954113826900be 0xc2a02fc03900ba 0x17c01c8085015a) (w 0x6e4025823a8123 0x24412f88cf08ce 0x150c369884d00be 0x12e01c8227010a)))) (q (q (q (w 0x2c0402881f701e5 0xaac0ea88a702ee 0x1441bc822a80a3 0x9640c5821d0476) (w 0x9a40f984c50196 0x1b5431288c7044e 0x90c2a186df0b32 0xe402e82550096)) (q (w 0x274185405f810a 0xe402e808500be 0x1ec2fa824480bf 0x17c12f8275147e) (w 0x1b54369884d0a2a 0x12c11380850a86 0xe601c805d04aa 0x1e412789790311))) (q (q (w 0x17604988d88097 0x17e37a87550301 0x1a03cc08d0041 0x9c423b40078d52) (w 0x324157808706ee 0xc0c0bd89b1083a 0x8d40788b3d050e 0x11da042c135038e)) (q (w 0x1c418d819107d6 0xad4157823d05ea 0x2b7c15040878552 0x46a046cb2103ca) (w 0x8c2048c0c301ce 0x12ac47c811910e6 0x27649886868127 0x2b60f681e30339)))))) (q (q (q (q (q (w 0x326451802b01dd 0x1ee206ec20d0e51 0x3be38a80e7832a 0xdf453584f90575) (w 0x75a079c1330426 0x66c24340f581f6 0x23fc0e287f70fea 0x17c0b8885f0432)) (q (w 0x195c0a888c70f22 0x25742a086d51116 0x58407a80310202 0x46601c808f03c2) (w 0x52409980ad00b1 0x7f447c80710126 0x16625b82b7009a 0xfac1c3832111f9))) (q (q (w 0x24c3c884b7009a 0x16601c80590202 0x602056c0f303ad 0x20f2099c9e7003a) (w 0x11411487cb018e 0x9ac1978329080a 0x10f44ae815104da 0x279c32b8133008b)) (q (w 0x150436a88c71116 0x40404781e112ba 0x46402c8039015a 0x24c28b824680b3) (w 0x16445a98042818f 0x123c27081490476 0x150436a88c71212 0xb5c06382430316)))) (q (q (q (w 0x23c056825904c2 0x16601c805904d2 0x11ac08cc3270445 0x166437a83f51006) (w 0x1b5436f88c71116 0x1ffa0b4c0ff0a82 0x12ac0478467013a 0x27421a80c8813b)) (q (w 0x16404780ff02d2 0x29bc02080ba813b 0x98418588ed0792 0x7f41c38071062e) (w 0xfac47c8167018e 0x16415b804d096e 0x1c601c808f013a 0x162205dc1770615))) (q (q (w 0x97c2338083061a 0x231c426846b0176 0x236c2a086d50da6 0x90c0c5859116a6) (w 0x9a4047825900e2 0x3fc0f08059013a 0x1c617e842880b3 0xe14480409d95d6)) (q (w 0xdc432f8609074e 0x1c9c56e821900c6 0x54401c82c113ce 0x272063c4810aba) (w 0xb9c25c409d8952 0xb6407982f882d3 0xe415682a90db2 0x4ec08040f3819a))))) (q (q (q (q (w 0x5ee479816f89ae 0x11b451b84b9069d 0xb0c03e80a516de 0xbc4194836f0336) (w 0xb0442f848f0432 0x231c37a888b0072 0x4043c885410daa 0x25740a88133087a)) (q (w 0xa4401c80ad0202 0x1f62a086d5118e 0x1f40cac0ad0cad 0x150436a888b0072) (w 0xda40a4809d00fb 0x1f520cec0390196 0xdbc19e87d30a2e 0x217c2478219087e))) (q (q (w 0x4043c88b6d15ba 0x1b4c4458039015a 0x151436a88c70dea 0x1b544458039032a) (w 0x11b42b741ad8a8a 0x6f63ea87cf0373 0x31c3e086450a39 0x167c35e8049037a)) (q (w 0x3fc193836f00c6 0x404099843d109a 0x2b4080895d02a2 0x222c463851f0072) (w 0x1b4c36d88af0d5e 0x224c30b81ad0932 0x195a0e1c5450daa 0x3640e1855d068a)))) (q (q (q (w 0x222c0658369035a 0x1640ce85450daa 0x8f41768206833b 0x80a0e3c2b50552) (w 0x1ee4401883f0a36 0x77e21a84390e2a 0x25b4078802303f1 0x1e20f1c2ad1556)) (q (w 0xa0c0ce407981fe 0x170c024864483d7 0x89425c859d0f7e 0x8b407f846b05ce) (w 0x40437a84c5115a 0x1b6c47988c7115e 0x7b62a181df0daa 0x7b406c833f02f5))) (q (q (w 0x6740f583690a3e 0x23fc02f417b80b2 0x2b408087910abe 0x1b5444588c70072) (w 0x65401c405f8a82 0x6762a086d51116 0x17e0ce805f00f9 0x26243f881b90fed)) (q (w 0x6a4114828f016a 0x157c09982d904d6 0xe40ce80ad0202 0x224c30b888b118e) (w 0x3cc03ec5410daa 0xab402c817b0292 0x134c080896e81e7 0x104c19083190792))))))) (q (q (q (q (q (q (w 0x8f416c8a6b08ae 0xad415481a9154a 0x820cec039019a 0x67421a81df0472) (w 0x4d449482868353 0x1e60ce82ad00f2 0xb6403b80250041 0x6a403c80c9115a)) (q (w 0x3cc0ce80ff0072 0x2622012c17b00b2 0x5240e181bd0106 0x9ac19381ab006a) (w 0x213444980ff008a 0x10f40a889e70da6 0x404445855f0266 0x1b544638039015a))) (q (q (w 0x222c01c81950a86 0x48203bc5430daa 0x10e438a832708d6 0x1e607f84350876) (w 0x200c079c46b02d1 0xa1406487fe8243 0x23cc32b84d708ce 0x3fc01c807700f2)) (q (w 0x1b7c2cc86d51116 0x1640bd80250a86 0x3c4185402585b6 0xb1a03bc2ad023a) (w 0x119c03cc039015a 0xe404e81e30476 0x24240698042813b 0x9a401c80ad04c2)))) (q (q (q (w 0x20c194800c8087 0x28a4021803b080e 0x3fc03c80d90476 0x1b5444988c704d2) (w 0x6ec12c86df0b32 0x1b4c426809d04be 0x38a006c22b0a86 0x11fc05784610e16)) (q (w 0x119c06c82470a36 0x97c006846b0616 0x150c36a80ff013a 0x9416d80590456) (w 0x16445a98042801b 0x96401dc1490476 0xba405a80768087 0x964121818b0086))) (q (q (w 0x1b54463803a8087 0x964121822b0a86 0x20c04085ba8077 0x11ac174846716a6) (w 0x62c021825f0076 0xb6c12c800d00a6 0x1b4c4638893109a 0x9411585430daa)) (q (w 0x30a006c0ff00b2 0x7a4158402594de 0x2ac400d403b89ae 0x10741b083d1133e) (w 0x14c465811d016a 0x2aac4b680f10046 0xe4156817703c6 0x6e0a483ef001a))))) (q (q (q (q (w 0x3407f84e70669 0x1f32021c3ef0292 0x10d438a80598366 0x3419a81e10036) (w 0x23cc07f814907de 0x3bc403401b8086 0x10c00d88f3086a 0x6e00683ef0292)) (q (w 0x10e41284f30971 0x10c27785150525 0x1b544458a8308da 0x29844cf81a30a82) (w 0x1de00d800d0196 0x1dc006801b05b9 0xe40e3819c80ef 0x3407f833480f3))) (q (q (w 0xb9417380c48103 0x204c2a0895d0daa 0x6c0068729104a 0xb94149408380ee) (w 0x224c513846d0a2a 0x2764ae85410daa 0x66c0e240af80ee 0x6c0578a60818b)) (q (w 0x20c4cf81a3001a 0xb640fd8a9e8107 0x1b54190888b0abe 0x23cc21885430826) (w 0x1de0668077015f 0x1de03b800d0105 0x25a041c5131005 0x222c2ae815101ea)))) (q (q (q (w 0x1b544ae88c71126 0x2be417e85410076 0x784065800d02fa 0x25e03b8039056e) (w 0xa4c2f085991189 0x2ee427982250dbe 0x252407f87290a82 0x3401d816b0196)) (q (w 0xda064c4e70072 0x15bc19180378652 0x222c426836f04da 0x1b5436982e5118e) (w 0x11b45dc85d712ba 0x1ca43eb88130a82 0x126400d800d100e 0x25c03b81e10196))) (q (q (w 0x6bc24b40d98192 0x196413983b10bd2 0xe142af832708da 0x1b4c463888b109a) (w 0x1f342a488f30daa 0x32c00d87150ffe 0x364064809703c2 0xdbc01b82c881c7)) (q (w 0x157c19385f104da 0x231c445884d002e 0x1b543698593087a 0x1f3c2a488f31772) (w 0x1dc24c801b0e32 0xde0d1809c802f 0x32406c80e3002e 0x5e04b81e10196)))))) (q (q (q (q (q (w 0x1104236825d14fd 0x10fc172859902ba 0x23cc2eb895d0dbe 0x1f0c39488130a82) (w 0x6c00680ff100e 0x65a03bc0170196 0x1b5436d888b0d86 0x1c543dc854311e6)) (q (w 0x25e03b80170196 0x1a428a86cd00e9 0x10fc44586c30b32 0x1b5436d86df087a) (w 0x7043dd859b04ce 0x32c01b801b0e32 0xde04b8077002e 0xe4038800d0076))) (q (q (w 0x1ac385803480eb 0x175c2838a830376 0x1f0c3eb881300ee 0x213444580ff100e) (w 0x185c36f85990da6 0x1d42a186d51126 0x6c065800d002e 0x5c2738036802f)) (q (w 0xd60478078802f 0x5c00d800d0d71 0x6fc3ff403789ce 0x5c01a80810036) (w 0x1ffa01ac01708ce 0xdc00b801b0a62 0xdc06680ae8037 0x16b4362829880d7)))) (q (q (q (w 0x231c4b5883d12ae 0x157c17286d3109a 0x1d62a486d51116 0x99c18784690311) (w 0x1b7c2cc80ff00ea 0xdbc00285eb054e 0x157c17284410bc6 0x7c42a486d51116)) (q (w 0x23cc21d81a30102 0x6c29880350f9a 0x5e00b803700d6 0xbb404782f70db1) (w 0xe415680cd0552 0x62c0bc82ee8037 0x1454239860716a6 0x9a40a4823b08da))) (q (q (w 0xac400d825904aa 0x270201ac017001a 0x181c5a9832f091a 0x11b425e84730b3e) (w 0x22bc28a81490476 0x8ac2a182670db6 0x95413480ff006a 0x34158801b04b2)) (q (w 0x5c05d401b802e 0x11cc5168606806b 0x1b7c2cc851508d6 0xd4115854304ce) (w 0x5c12a82690036 0x34177401b801a 0xbec0744035802e 0xd40ea807114d2))))) (q (q (q (q (w 0xd6156803901f6 0x16444c4814f0889 0xb5451588e50092 0xd4115826700d2) (w 0x11842cf80050d12 0x7cc28a846d097a 0x1b6c44986c3115e 0x32c12c81b50daa)) (q (w 0x95407f81490476 0x5c00d8291001a 0x144c45b82468037 0x5c00682551556) (w 0x6e00b801b0616 0xd626b8aa103ad 0x62414a828b061d 0x142f18a290392))) (q (q (w 0x12f423082590bd6 0x52411d846d011e 0x14540f98513006a 0x97c12a80ff0072) (w 0x213436a8893118e 0x150c36f85990da6 0x78400680170036 0x14542918012806b)) (q (w 0x5c006825501fe 0xde01a85430b26 0x17d4119896b0489 0x1ec12382650bda) (w 0x11ac28a85130026 0x164c12f825501fe 0x1b4c42686d5118e 0x784006801b0a86)))) (q (q (q (w 0xc2c01a8017006e 0x15a009c017006a 0x99c07f8415031a 0x6e00b800d04aa) (w 0x6c11d85150785 0x1664009822b04ce 0x3fc2a186df0b26 0x3600b800d04aa)) (q (w 0x79a009c0ad0071 0x78400988250e52 0x119c40740178202 0x1bd41f781e70037) (w 0x7842a186d5118e 0x79a00bc4e7002e 0x1b54463801b0dea 0x78428f80130a86))) (q (q (w 0xaac0e7403587de 0xdc03a8a48806f 0xdbc15385eb000a 0x1bd4065843905ca) (w 0x25740a886d5118e 0xd453088f30a86 0x161f7801703c2 0xd60e2819b1139)) (q (w 0x2b7401bc2190922 0x231c445855f02a2 0x150c47986d50da6 0x5c0f080050f22) (w 0x10ec21c8036800b 0xde1c6808a802f 0xa22024c1e71005 0x295452d80b505b2)))))))) (q (q (q (q (q (w 0x224c44586f50092 0xaac2a086d5118e 0x4c28f800503c2 0xd3424d87d280af) (w 0xca40cf82c304ee 0xdbc2c88a210912 0x2a0c05c83b3005e 0x8b41fa8a55080e)) (q (w 0x12421a8a5b0aba 0x224c44586a90dea 0x150c36a86db118e 0x78428f801300ae) (w 0xd5a017c415000a 0x9c32f85d90016 0xb941d980630882 0x157420386a70172))) (q (q (w 0x52421a8a5514b6 0x224c445863f0dea 0x267c2a186d5118e 0xe4160802f111e) (w 0xbe2628005001a 0x288432f85d9006d 0x9c03184410016 0x101c2ae80b90766)) (q (w 0x296c1998a8305ca 0xe4160843514aa 0x1bd431f888b1126 0x342a086d5118e) (w 0xe428f8049015a 0x231c37a84c503c2 0x2e00285410daa 0x10a013c0f50071)))) (q (q (q (w 0x8b4236815d0a2a 0x231c37a855d115a 0x1b5444588931762 0x10a01bc99f0a82) (w 0x223c2ad846d043e 0x25ac14b4043801a 0x2574172836f0bd6 0x9c52480db0086)) (q (w 0x2ec401b8435087a 0x2c4478a61133e 0x222c42685990dea 0x1b4c36f88c71126) (w 0x3401785410daa 0x20f2005c00503c2 0x1cc10c885f018a 0x1bd42af804902a2))) (q (q (w 0x1b5446388931116 0x140f0854311e6 0x9e00587910202 0xb94369843d0069) (w 0x293c479885f05ce 0x9c28f80830a86 0x78400581010f22 0xc4c1c64005800a)) (q (w 0x110432f85d91476 0x29542ae83b300c6 0xac449888b0c7e 0x228c36a82e705ca) (w 0xe41608541115a 0x5c32b400b886a 0xc9c10140178202 0x1bd444584390a36))))) (q (q (q (q (w 0x150c00d86d5118e 0x3ca013c3ef0196 0x9c47988ad045a 0x6c36a88c70dea) (w 0x6e1f780cb0a86 0x482013c4f901ad 0x23cc456822d0016 0x231c37a814903be)) (q (w 0x131400285430daa 0x2c010402b8036 0x131400d802b0026 0x1b5444581188037) (w 0x231c37a86df0b32 0x29842a0846d0daa 0x2712015c01b0292 0x20943df84e70162))) (q (q (w 0x222c36d86c30056 0x150436a88c70dea 0x524006888f14c2 0xb72002c01b000a) (w 0xae002801b07de 0x14015800b133d 0x602002c4c50036 0x257436a88c70dea)) (q (w 0x404201854711e6 0x6b200dc0050f22 0x6e0a4801b00be 0xa9c10781cb1045) (w 0x10e421d82e50052 0x23cc4ae885f0daa 0x143c881010a8e 0x160028b1b0036)))) (q (q (w 0x51200dc00b1291 0x9dc13c8773035e 0x2ee401985ed0a76 0x1f3c3f8832700aa) (w 0x173c1a384670002 0x1b4c36e88c71116 0x78401885430daa 0x131428f8499001a)) (w 0xa6065800507de 0x7e0d281a7003d 0xfbc0d282eb1231 0x57))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18791727109),(1,15705358456),(2,15436062841),(3,8620279126821318086459317257699351),(4,7018530801072249300242270936801299),(5,563016480989077589),(6,1253497),(7,873801142919979098),(8,162738928459817),(9,132506922721370),(10,13825851550),(11,1022653333537723188358333292584),(12,1711436585058869325),(13,72543371159381484522782811),(14,128657088340052),(15,596758131850810791253303689307),(16,117661971996756),(17,968376736571383967),(18,71335294236811554704269461),(19,8892398125846602670264),(20,8892389106549766725753),(21,8671010163268823507127),(22,175929981460525),(24,132506654793897),(25,124825723423320614929621042),(28,1523833),(29,1080966725510209626),(30,71032214168626263496089752),(31,831994842449437464590144577561),(32,574469165813545554062035067031),(34,484600974471225649449158302011756843958276),(37,732947548609398209425843691548),(39,11275534473),(40,8523364145937344028841),(41,13423149193),(44,4300321483931850492276671284314116),(45,27447902238),(46,64987585156129207124041880),(50,8744815139666842198179),(51,1531292598487588937),(52,1657386792527724585),(54,1053958874459996252),(55,15532996279657745276974),(57,186925366026317),(62,596751784289222983504007995482),(63,117111008805013),(66,69521167565563570695766169),(67,1085484620668395673),(68,968376736504160415),(69,856739739850376759401481920540),(70,8670902062033285865562),(71,14295572633),(72,7158165452001922769049),(73,1085494517279563929),(74,441400595929514009),(76,309521583996762424773485756420),(77,68725650989081),(79,1603457396385792045),(81,102266796179507),(83,15436021862),(84,12483231802),(85,10201530392),(86,132506923262042),(89,14228062292),(91,14362280022),(94,13422755912),(95,1243008891927830546),(96,84634990354072692666343432),(97,106663500783765),(99,517289352507941111415326368732013371301943),(101,1744986),(103,213),(104,11807285363036572155936),(105,195720250761257),(106,792319104647217761613498253316),(110,195729176895493),(111,36270984619175515766669335),(112,8892398125846266847322),(114,119998431797099966738358276),(115,524937356153656067093380628484),(117,8523323608043005337753),(123,7261909811586718593734115078774819),(124,1015928),(125,1058448729051570339),(126,168800160838114074760371021824595750780932),(128,15704498285),(129,16107110512),(130,12214796342),(131,8671010149524055711834),(133,70729982713722606068236440),(134,15704457322),(135,983045),(136,11275272232),(137,14500744182781242916868),(138,2105584),(139,824246153520554120),(145,1085494517279678554),(146,107598382901814371255902238),(147,101717040758936),(148,2804202359321729925138),(149,960752695830166113020264284164),(150,132506654679130),(151,16108011640),(152,1878069769794969629),(153,881484037953544138680833835069),(154,8486470648442867982489),(155,102815008776282),(156,596758434229925232387277930665),(157,8892393622248183373992),(158,128657222615131),(160,11438017253677828890665),(161,7822320273156270211122),(162,7220726007850485732320755165839364),(163,954864287414943834),(164,1761370),(165,927846539149631608),(166,27716444195),(169,15704457325),(170,71335294367426939886952538),(171,116561655300165),(172,15704457315),(173,4612194979067458134084),(174,309521583037504711342824849412),(175,4427515840556748226578),(176,1085478023397187737),(177,819747502031044756),(178,120960239001753),(179,1085478024403820697),(182,1860088912900194402),(183,8892371085554120368237),(184,68726054101069),(187,118209782292633),(191,71032915262001801730646185),(193,927844889882189867),(197,109959484973125),(201,409874297281257480),(208,3357649720278539010052),(215,1315075283132653602),(219,94569275629730),(222,7707895070010266846290785692123140),(226,2804103279580172009500),(229,26106224731),(230,792304596947023523660511256580),(233,8486470648442867957913),(235,1327194),(237,129206375243866),(238,129205703884890),(241,968384433354104985),(242,129206509461594),(247,581901641826318762526434058398),(250,8892375605648637018202),(256,68727597654045),(258,132506923262125),(261,1058467421017694298),(266,1080981566702592091),(269,1085494517279678633),(272,4612127421224354021426),(274,1769983380348436484),(277,11275305000),(279,131957301805228),(281,127008023060649),(284,127008022913177),(285,14362312790),(289,13422788680),(291,15436054630),(296,108202661200070158718353438),(297,14362280027),(298,16107143280),(300,14228095060),(301,10201563160),(303,12214829110),(304,15704490090),(308,1015813),(309,107603031922717144818294820),(319,1711436585126027349),(320,1062978718233223258),(334,1396148323769171990),(335,1040440378393026711),(337,129758144258138),(339,1747438439814627332),(345,170982447611963),(348,1769956437951479812),(350,1042375135155454495650383904772),(351,7343049349592778218679346555011114),(358,7822320273156270252124),(361,571994796006742537069367869530),(363,15704490083),(365,1745017),(368,114852565058361690081705988),(372,1531333830576349204),(375,16108011644),(377,16107143275),(379,129205301174428),(390,7220768101439668890828003988439044),(394,15680173856103229587523),(398,1058460275534512218),(403,25502392365),(405,544985588395384857),(409,64078676812790233945014276),(416,1058450378587398298),(421,255041944849009797557095907332),(439,1783467236833591300),(446,1058449279075770522),(457,129206173786202),(467,181425458995269),(480,1711499815500619836),(499,68727060529193),(524,16108044408),(544,1805985234970443780),(548,563012081935884361),(568,17181573153),(569,26105724958),(606,26575487006),(608,10330559504839807803414),(611,26307051550),(670,441400596936146966),(692,127007083389097),(693,26106093614),(704,1787965338231652356),(711,49483794989086),(712,66526628192329),(714,441403346722037796),(716,3547457),(720,26307076129),(721,1603340848153141321),(724,26106224670),(726,213861655527428),(728,3383611),(730,463921344858890290),(733,1747412050193326098),(734,3252501),(737,504461439227248670),(740,127254089670637592743698436),(743,3514649),(744,3210116312178861694984),(745,3186971),(756,3219749),(757,3252517),(769,3186987),(771,1747458785141817348),(776,28454961202),(777,28253634610),(781,3449143),(786,3416379),(788,563009331009085466),(797,486442641530626068),(798,3383643),(801,3219787),(802,162730875363336),(803,7220780480840172506153940813053956),(810,3481929),(811,208922913775708),(813,3187019),(817,846779546498089130),(823,3449173),(828,15533203472176424345622),(829,1441184869194620952),(831,127558852468899),(833,103366643802266),(835,1761442),(838,8892371085556134215816),(844,208915598811195),(847,846771849044107412),(852,3481959),(855,3416427),(857,1058448727910678691),(860,131955757547611),(865,3481969),(883,68727060521001),(909,831994842449396930543895257113),(915,195720318378052),(917,186923151433795),(930,10920801280799883427865),(934,129205368479907),(944,6612365143110770136720751884181513),(953,1603350193397932105),(964,59380205125682),(1051,1085494518219350199),(1052,2941285),(1054,8120975410),(1055,68726389317673),(1059,129205301231772),(1062,3383607),(1075,1396163716932059161),(1076,3481957),(1081,132507057873052),(1085,1603335349118509092),(1087,970644126849359521332597170201),(1093,3416445),(1097,3416405),(1107,127005875314838),(1111,3481897),(1112,208915598639163),(1123,3416421),(1126,132506655056073),(1142,14228742341),(1145,68727597793372),(1148,110512261275801),(1149,1342104577746755618),(1156,195720251088973),(1179,1396163717200535577),(1180,3449189),(1181,563009333223923780),(1186,1414163272303042586),(1195,170427993702447),(1198,68727597793340),(1205,107605171330660042675683368),(1207,563009331613106212),(1209,186923084324941),(1213,116560581918872),(1216,1603340846676647972),(1236,270248416926629930),(1239,12101392913613734617113),(1258,441400596197990425),(1267,23891640325),(1276,209464213651524),(1280,140752253608089),(1290,14765654049),(1297,129758144192687),(1298,208915598770235),(1299,186922681475101),(1300,186938452254749),(1301,186922681638989),(1325,1711436583985127484),(1326,131957100544084),(1332,842274297670394025),(1333,13691756731),(1334,112162736898212),(1339,175930249420841),(1345,208915598581789),(1360,129758144192675),(1362,11476992165),(1373,195720318345284),(1376,8560329682881567023240),(1397,1044962120633344158),(1404,127006345191593),(1405,93700385060214147364872242),(1433,140751448293528),(1449,66526158290973),(1490,10805797016),(1500,25301065757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471972 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x6dc03f839714d9 0xe42668aa102c6 0x49c013800d024e 0xa4027801f0056) (w 0x14102800d0196 0x7140a2401f8072 0x9dc13c87ef0ee6 0x2ee401988cd0a76)) (q (w 0x2c3e68021064e 0x78401880010026 0x231c262851f0932 0x173c36986d51116) (w 0x1400f85410dba 0x16843a24021801a 0x16f438d80c1091a 0x11c112836f0cce))) (q (q (w 0x12c2e1402789e2 0x17842de80c1060e 0x157c21c82b906de 0x11c10080270aba) (w 0x11ac3ff88cd0fde 0xccc3dc8467064e 0x8400080130016 0x222c45786550b9e)) (q (w 0x150436a86db0dba 0x126400684c5003e 0x4f2000c51f000a 0xfbc17282a70396) (w 0x157c0a880cb0872 0x1b54463888b13ce 0x4080854311e6 0x31c4b58afa8027)))) (q (q (q (w 0x213435781bd001a 0xb941b785eb0da6 0x54446389e7087a 0x150436a888b0cae) (w 0x86c00fc10112ba 0x231c0f081330292 0x222c32b810112ba 0x1400985410daa)) (q (w 0xaac03e40218002 0x4cc0108149008a 0x195c46389e703c2 0x25742a086d51116) (w 0x8600081010026 0x1eac3e0803f0fed 0x13240cc88fa804f 0xb0413580270902))) (q (q (w 0x1912014c00d0072 0x57412e830f0ec2 0x343d587c11022 0xafc1ac81828057) (w 0xc8419481bd0d1a 0xac2408727018e 0xe442682d90932 0xae4324800d009e)) (q (w 0x257417282a70cb6 0x22bc357800506d2 0x1b7c2cc86d30db6 0x10f40a888c713ce) (w 0x150436a888b0cae 0x4cc010810112ba 0x231c445865712ba 0x40400985410daa))))) (q (q (q (q (w 0x1c9a015c1490002 0x340138029074e 0x199c301865b0056 0x10f417282b9054e) (w 0x1abc28f80210266 0x231c4f386db0caa 0x1b54445865702a2 0x404009895d0a82)) (q (w 0x72c15340218002 0x10e421a82e5100a 0x279c32b81510042 0x257436a88c71116) (w 0x408080130a82 0x262009c2150003 0x1ae4010c2e50a2a 0x222c21d80dd0abe))) (q (q (w 0x150c36a88f3118e 0x32c1f780010026 0x9e5d284788027 0x8c00a8361053d) (w 0xaac4538af914d2 0x201a011c0050072 0x13140a4800b00b2 0x150436a88c701ba)) (q (w 0x8c0f080010026 0x52421a8a5c8047 0x222c00080230cae 0x8e00985410daa) (w 0x5425283cf1665 0xaac57c82fd14d2 0xa60ea8039001a 0x75c0d881d10d65)))) (q (q (q (w 0xbe01c80050057 0x1ae44ae82010041 0x374262802f0036 0x150436a8023118e) (w 0x4ca00dc0010026 0x4040f088c7003e 0x195c01181150052 0x222c000801b0782)) (q (w 0x1400985410daa 0x5c21a801c803f 0x78400d8657003e 0x1b5444588c70da6) (w 0x75a00bc0130a82 0xec09b82fd0682 0xb64083401b8072 0xe4002801b12ba))) (q (q (w 0x76c535837c8037 0x4dc26b828103ae 0x7600080390076 0x257416c803d03ad) (w 0xe400d8127003a 0x5c00680130002 0x7607388068037 0x374262801b0016)) (q (w 0x4c2a086d5118e 0xb4a005c0170002 0x3408a81d7004e 0xe408580390862) (w 0x41e082d9002e 0x1b54445800b0cae 0x3400280130a82 0x1421a801c800b)))))) (q (q (q (q (q (w 0x37400b800b0cae 0x150436a88c71116 0x44a000c0010026 0xba45a980b90c0e) (w 0x224c46382690316 0x3412d85410daa 0x1600082db04b2 0x2e01c80fb0d0d)) (q (w 0x394016843701f9 0x1664134825f04ee 0x1b5444989730dbe 0x13140f0800b0a8e) (w 0x2e01c80ad0a3e 0x42421883eb1429 0x284052840905d2 0xb427a8aba8027))) (q (q (w 0x3dc00985810652 0x119c11d800b0456 0x12f441e86b10c9a 0x11fc28d856b00b6) (w 0x1b6c35488c704d2 0x1b7c2cc86dd0b9e 0x25cc235851f098a 0x1b544498039015a)) (q (w 0x964006825b0a8e 0x255a005c00105b6 0xc42e1825f061a 0x1b54463826903c2) (w 0x90c2c8846b109a 0x8ec466818b16a6 0x151c369851f08ce 0x2b40058247098a)))) (q (q (q (w 0x416d82590072 0x129400882b88027 0x26bc38d83430cce 0x62c5a980130456) (w 0x91c11d88cd0486 0x2b44b9800b08ce 0x224c13480390a3e 0x1b6c32a88af0daa)) (q (w 0x964006825b0a8e 0xe2005c00105b6 0x289c18840118056 0x16440954013830e) (w 0x181c0348a2b088a 0x11b423986850026 0x8ac13381490476 0x166444982690022))) (q (q (w 0xbbc12a85150dbe 0x1b5436d86c30016 0x96c16d82590a8e 0x4aa008c001001a) (w 0x131c00283690656 0x44235897308e6 0x9a400582550a2a 0x1b6c36186d51126)) (q (w 0x964006825b0a8e 0x352002c00105b6 0x9a40c281750982 0xa9c0c380d08017) (w 0x27c00584730c16 0x9a401c82c103c2 0x1b7c2cc86dd0b9e 0x1b54463890905ae))))) (q (q (q (q (w 0x151c00282610a32 0xb6c12c800d04b6 0x52411d400b8002 0x36000846b08da) (w 0x166436a88931451 0xb6c12c85470dbe 0x16a413040118002 0x360068001000a)) (q (w 0x34c0068011054d 0x9a428f800b0456 0x231c00282611212 0xb6c12c85470daa) (w 0x1413082f30002 0x17400a40018002 0x2e23685a8800b 0x43a006c00101f1))) (q (q (w 0x16d405e40118002 0xb32009c0010166 0x400140158002 0x6e1f78252802f) (w 0x5dc05182210291 0x2a416f80a708fe 0x400680cf0166 0x191c41c8250803b)) (q (w 0x14f200fc01108fe 0x1e23f8611000e 0x94400f81310d49 0x5c4236800704f6) (w 0xa440b080bd0692 0x3407f81e108fe 0x93426340078002 0x289454182c5044a)))) (q (q (q (w 0x184c372846d0c4e 0x2dc00380a302da 0xb7c053847f003a 0x4406780b30152) (w 0x57a003c001001a 0x146c235866f0e56 0x296c13e827b0dd6 0xb7c23f8221086a)) (q (w 0x3400080b30152 0x741558146803b 0x405380cf000e 0x33c00e8148803f) (w 0x2da00ec001014e 0x7c082801d13aa 0x29c23f80070156 0x212003c0010152))) (q (q (w 0x19ec4a2401d855a 0x186430d86250c6a 0x146c16f81050282 0x3400080a70222) (w 0xae423684c6803f 0x2dc28d883f087e 0x44053847f02e2 0xc52010c001001a)) (q (w 0xd2c0af838f0652 0x184c0a6865f04fa 0x1bac37686e500b6 0x131401088b108da) (w 0x5c428d80a9002e 0x405b80a708fe 0x119c00bc00d0022 0x7405b80870166))))))) (q (q (q (q (q (q (w 0x44405480ff003e 0x289200ec001000e 0x73200fc00d13f2 0x296c378846b0b32) (w 0xfbc05981710292 0x20fc05482df08fe 0x2ac05380070222 0x40068011003a)) (q (w 0x5c06580b2803b 0x400e80070222 0x400e80b708ce 0x23b4012811c800f) (w 0xe1c020835310e6 0x12dc0b3804d11f2 0x5e15b808f07d6 0x24e413b81af10f5))) (q (q (w 0x2a0c17386eb0442 0x4400684f3044a 0x744fc827e803b 0x146c25e84c70bd6) (w 0x2cc23f80bd02ae 0x43200ec001001a 0x7400b80218a2e 0x5dc082814908d6)) (q (w 0x1c05381e1011e 0xbdc01040178002 0x14c08f82870322 0xab407881d3026a) (w 0x7600080a703c6 0x2a0c010c5c90dd5 0x11ac25e84c70572 0x4421a847f02e2)))) (q (q (q (w 0x52400e8105001a 0x20fc28d83ef0166 0x1c05380170222 0x71200bc001001a) (w 0x19bc0cd86eb1506 0x101c2ca84f309e2 0x2f40ab80150026 0x34059843508fe)) (q (w 0x29a400240138002 0x32002c2ab0112 0x8413f40158136 0x5425e84c7044a) (w 0x146c0068011086a 0x4c002810508d6 0x784055847f0166 0x1c05383ef0002))) (q (q (w 0x160008149002e 0x146c41f80150341 0x3423f843502e2 0x4441f780b30022) (w 0x5c0558149000a 0xa002c001014e 0xe0008007015a 0x4421e843f0571)) (q (w 0x119c0014007801a 0xe0008005016e 0x19c38d40058062 0x16b444986550cca) (w 0x24dc04a86190c3a 0x174428f80a90146 0x33c0598105008e 0x4e0008011001a))))) (q (q (q (q (w 0x63c04883550939 0x12a4156867f15d6 0x38409d40158006 0x5e001809307d6) (w 0x29dc28c8007098d 0x2dc350859908da 0xaf2003c001001a 0x195c375851908da)) (q (w 0x440ac810d0166 0x7d200ec001001a 0x5c00e843102ca 0x12a41f58015020a) (w 0x33c0a480b70006 0xa8c06140158002 0x46c152887303b2 0x7bc076818f022e))) (q (q (w 0x2b4046805301d6 0x5e00182ad0062 0x1bb42df83270881 0x10fc43480a1017e) (w 0x168c3c481710c76 0x4340a9815900da 0x2f40ab80ff002e 0x52406780b3002a)) (q (w 0x5e000800d0022 0xa9a010c12d0005 0x16ea011c0110016 0x184c20582790016) (w 0x8c19386eb0cde 0x56400e843d087e 0x3408280b3021a 0x1bc31340238002)))) (q (q (q (w 0x4144d482c504ba 0x405482df0146 0x9342e14025801a 0x133c26b862902e6) (w 0x2a4088802503fe 0x8c26280ad0042 0x540ab8017020a 0x147c07f8149016e)) (q (w 0x3406780030932 0x55400140158002 0x19bc0338128802f 0x25bc09f86eb0906) (w 0x135c4398a25003e 0xb7c02385d1002e 0x48c05480bd02ae 0x33c00180b3015a))) (q (q (w 0x5240028111016e 0x400680150156 0x2a0c00c82a6802f 0x660068011064e) (w 0x28a40398a77054d 0x1bac378866f0b32 0x5c08685a90032 0x2cc23680050222)) (q (w 0x440678149016e 0x4e2002c001001a 0x135c0a9816f015a 0x341f580030952) (w 0xacc49b40178002 0x2c00c401f801a 0x6600080b30017 0x408286790dd5)))))) (q (q (q (q (q (w 0x2b4086800b0047 0x12a400b801f0152 0x36c06780030166 0x540558005020a) (w 0x2e0008149016e 0x2b401080130221 0x4e00080bd016e 0xc25580230031)) (q (w 0x1c2d14017819e 0x54c00e80170222 0x2f40ab8013021a 0x1408280db0016) (w 0x540558149016e 0x1600080cf0166 0x21fa003c157080d 0x64c33882250caa))) (q (q (w 0x147c0558047080e 0x13c40598005086a 0x40068011019e 0x2c11c82528017) (w 0x4440b780bd02ae 0x33c00280030062 0xa005c00d0002 0x41294013906e)) (q (w 0x24ea009c0050026 0x4c0ab80b3086a 0x406780050016 0x22c4ab400b801a) (w 0xa9c2e984cd0712 0x1bac4588a830b86 0x19ac337884d0c7a 0x23340ab846b080e)))) (q (q (q (w 0x54c26e84f309e2 0x10d424c851f09ae 0x41406780b3000a 0x400880030016) (w 0x19bc003400b801a 0x2c2ae86eb119a 0x2cc00284350006 0x94c0068001019e)) (q (w 0x40a001c001000a 0x56a002c0030002 0x3400280b302ae 0x409740078002) (w 0x4e24c800b8006 0x5600284e70019 0x44375846d05c1 0x8ba00bc005001a))) (q (q (w 0x2b040ed80c30d3e 0x13540ee8847099e 0x7fc02682b711f2 0x16c443382c50156) (w 0xb7c37586e50c36 0x12c405480a30d32 0x15a40a480b7020a 0x34000800b0006)) (q (w 0x66005802b000a 0x2c00c805102fd 0xa742368124803b 0x121449c861b01be) (w 0x7840a180170906 0x4c28a80b3002a 0x163a009c0050002 0x1454009862902e6))))) (q (q (q (q (w 0x7408280a30196 0x3400c80150152 0x2c01580050002 0x5e000801b0027) (w 0x4c2338233016d 0x2200cc0010016 0x190c08981af00c2 0x131c20684850bd2)) (q (w 0x2f40ab8981000e 0x18f428a846b0032 0x1bac37289390cde 0x5c059843504fe) (w 0x540f084c50026 0x40028011001a 0x1c3738110800f 0x1400680010152))) (q (q (w 0x463a681d68013 0x52c1ac83df0639 0xc12005c0010016 0x4e00181151402) (w 0x3c0ed8065045d 0x84434181dd09aa 0x4a007c0031446 0x4e00586630416)) (q (w 0x4c552812712f5 0xf9c16c800f0cc6 0x44406580110016 0x140068009000e) (w 0x400d800b8002 0xf54238830e8027 0x166408a826700d2 0x9fc37686f10d86)))) (q (q (w 0x44400580130166 0x400684e7000e 0xe4a005c003000a 0x84c0eb401383ca) (w 0xf9c16c800f0cc6 0x44400880130296 0x140068009000e 0x112405940078002)) (q (w 0x400d80068013 0x2c05e80070012 0x1064000800d000a 0x30002) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h31 h32 h44 h48 h50 h52 h58 h59 h61 h63 h64 h90 h105 h108 h112 h114 h122 h123 h125 h191
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u127 := (R u63 Z3211 63)
  have u55 := (R (R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u47 := (R (R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64) u191 191)
  have u5 := Z3893
  have u69 := Z3894
  have u39 := (R u55 (R u47 (R u7 Z1978 7) 47) 55)
  have u111 := (R u47 Z2382 47)
  have u119 := (R u55 Z2806 55)
  have good : Claims4 f s2471972 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4114,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1025 u5 5),(R u105 Z2112 105),Z3515⟩,⟨(R u71 Z309 71),(R u90 Z1306 90),(R u57 (R u50 Z2493 50) 57),Z3733⟩,⟨Z528,(R (R Z1583 u96 96) u127 127),Z2793,Z3903⟩,⟨(R Z735 u111 111),Z1848,Z3317,Z3996⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4138,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u47 Z2278 47),Z3579⟩,⟨(R u1 Z376 1),(R (R Z1370 u89 89) u123 123),(R (R Z2644 u113 113) u123 123),Z3783⟩,⟨(R Z579 u108 108),Z1693,(R u55 Z2862 55),Z3927⟩,⟨(R u65 Z821 65),(R Z1901 u69 69),Z3372,Z4020⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1103 70),(R Z2351 u48 48),Z3625⟩,⟨(R Z446 u26 26),Z1428,(R Z2697 u114 114),Z3828⟩,⟨(R u6 Z635 6),(R Z1745 u114 114),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3950⟩,⟨Z905,(R u70 Z1944 70),Z3422,Z4043⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1174 32),Z2372,Z3672⟩,⟨Z495,Z1490,(R u50 Z2760 50),Z3866⟩,⟨(R u70 Z674 70),Z1789,(R (R (R Z3181 u58 58) u61 61) u64 64),Z3972⟩,⟨Z951,Z2043,Z3470,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4120,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3524⟩,⟨(R u71 Z313 71),(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u50 Z2547 50),Z3746⟩,⟨(R (R Z550 u28 28) u44 44),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),(R Z2802 u114 114),Z3909⟩,⟨(R Z761 u48 48),Z1852,Z3321,Z4004⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4156,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),(R u105 Z2309 105),Z3596⟩,⟨(R Z391 u41 41),(R (R Z1374 u89 89) u123 123),Z2679,Z3789⟩,⟨Z590,(R u50 Z1701 50),Z2896,Z3931⟩,⟨Z845,(R u6 Z1915 6),Z3378,Z4026⟩⟩,⟨⟨Z163,(R u55 (R u7 Z1120 7) 55),(R u112 Z2356 112),Z3644⟩,⟨(R u90 Z459 90),(R (R Z1452 u31 31) u61 61),(R Z2725 u61 61),Z3835⟩,⟨(R u6 Z647 6),Z1754,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3956⟩,⟨Z921,(R u70 Z1950 70),Z3433,Z4063⟩⟩,⟨⟨(R u70 Z273 70),Z1186,(R u47 Z2395 47),Z3696⟩,⟨Z503,(R Z1506 u26 26),(R u50 Z2765 50),Z3875⟩,⟨Z682,Z1799,Z3200,Z3976⟩,⟨(R Z972 u28 28),(R u112 Z2051 112),Z3489,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4127,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R u105 Z2152 105),Z3553⟩,⟨(R u7 (R u6 Z318 6) 7),Z1322,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3756⟩,⟨Z554,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u55 Z2810 55),Z3915⟩,⟨(R u112 Z778 112),(R (R Z1878 u5 5) u39 39),Z3331,Z4008⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4162,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),Z2329,Z3614⟩,⟨(R u105 (R u65 Z409 65) 105),Z1409,Z2683,Z3810⟩,⟨(R Z604 u5 5),(R u50 Z1710 50),(R Z2906 u119 119),Z3935⟩,⟨(R u90 Z873 90),(R u6 Z1923 6),Z3385,Z4030⟩⟩,⟨⟨Z189,(R u71 Z1139 71),Z2361,Z3653⟩,⟨Z469,(R (R Z1476 u89 89) u125 125),(R (R Z2750 u119 119) u125 125),Z3854⟩,⟨(R u6 Z653 6),(R Z1772 u39 39),(R (R Z3100 u122 122) u123 123),Z3960⟩,⟨Z928,(R u71 Z1997 71),Z3439,Z4068⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1210 u96 96),(R u112 Z2477 112),Z3712⟩,⟨Z510,Z1516,(R u50 Z2770 50),Z3879⟩,⟨(R u7 Z697 7),(R (R Z1824 u44 44) u52 52),(R Z3208 u125 125),Z3985⟩,⟨(R (R Z977 u28 28) u52 52),(R u121 (R u105 Z2096 105) 121),Z3500,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4134,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3574⟩,⟨(R u71 (R u70 Z344 70) 71),(R (R Z1346 u28 28) u59 59),Z2594,Z3776⟩,⟨(R Z575 u108 108),(R u65 Z1673 65),(R u63 (R u55 Z2821 55) 63),Z3919⟩,⟨(R u1 Z798 1),Z1886,Z3339,Z4012⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1097 70),Z2337,Z3618⟩,⟨Z425,(R u90 Z1416 90),Z2693,Z3823⟩,⟨Z625,Z1730,(R Z2910 u119 119),Z3944⟩,⟨Z898,(R u70 Z1935 70),Z3408,Z4037⟩⟩,⟨⟨(R u6 Z257 6),(R u71 Z1153 71),(R u112 Z2367 112),Z3660⟩,⟨Z480,Z1481,(R u50 Z2754 50),Z3861⟩,⟨(R u70 Z667 70),Z1778,Z3158,Z3968⟩,⟨Z939,(R (R Z2033 u39 39) u48 48),Z3446,Z4074⟩⟩,⟨⟨(R u7 Z295 7),(R u57 Z1232 57),(R u112 (R (R Z2484 u108 108) u111 111) 112),Z3719⟩,⟨Z522,(R Z1531 u96 96),Z2782,Z3897⟩,⟨(R u71 Z717 71),Z1835,(R u112 Z3302 112),Z3992⟩,⟨Z1001,(R u121 (R u105 Z2104 105) 121),Z3509,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4117,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1027 u5 5),Z2117,Z3517⟩,⟨(R u71 Z310 71),(R u90 Z1307 90),(R u57 (R u50 Z2496 50) 57),Z3735⟩,⟨Z532,(R (R Z1584 u96 96) u127 127),Z2794,Z3904⟩,⟨Z739,(R Z1849 u108 108),Z3318,Z3997⟩⟩,⟨⟨⟨Z35,Z4153,Z35,Z35⟩,(R u6 Z1069 6),(R u47 Z2280 47),Z3589⟩,⟨(R u1 Z379 1),(R (R Z1371 u89 89) u123 123),(R (R Z2645 u119 119) u123 123),Z3784⟩,⟨Z580,Z1695,(R u55 Z2863 55),Z3928⟩,⟨(R u65 Z824 65),Z1905,Z3373,Z4021⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1105,(R Z2352 u48 48),Z3627⟩,⟨(R u90 Z450 90),Z1445,(R Z2699 u114 114),Z3829⟩,⟨(R u6 Z641 6),Z1746,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3951⟩,⟨Z907,(R u70 Z1946 70),Z3424,Z4044⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1176,Z2374,Z3675⟩,⟨Z496,Z1491,Z2761,Z3868⟩,⟨(R u70 Z676 70),Z1794,(R (R Z3184 u58 58) u64 64),Z3973⟩,⟨Z952,(R u112 Z2045 112),Z3472,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4121,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1039,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3545⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u50 Z2551 50),Z3749⟩,⟨(R (R Z551 u28 28) u44 44),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),(R Z2804 u114 114),Z3910⟩,⟨Z766,(R (R Z1874 u5 5) u39 39),Z3322,Z4005⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4158,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),Z2311,Z3599⟩,⟨(R u65 Z396 65),(R u90 Z1403 90),Z2680,Z3791⟩,⟨Z599,Z1704,Z2897,Z3932⟩,⟨(R u50 Z849 50),(R u6 Z1918 6),Z3380,Z4027⟩⟩,⟨⟨Z164,(R u7 Z1122 7),(R u112 Z2357 112),Z3645⟩,⟨Z460,(R (R Z1454 u31 31) u61 61),Z2736,Z3837⟩,⟨(R u6 Z648 6),Z1760,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3957⟩,⟨Z924,(R u70 Z1951 70),Z3434,Z4065⟩⟩,⟨⟨(R u70 Z277 70),Z1193,(R u63 (R u47 Z2398 47) 63),Z3707⟩,⟨Z504,(R u90 Z1512 90),(R u50 Z2766 50),Z3876⟩,⟨Z686,Z1812,(R (R Z3205 u122 122) u125 125),Z3979⟩,⟨(R (R Z973 u28 28) u52 52),(R u112 Z2054 112),Z3491,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4128,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R (R Z2169 u108 108) u122 122),Z3559⟩,⟨(R u7 (R u6 Z319 6) 7),Z1336,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3757⟩,⟨Z556,(R u1 Z1647 1),(R u63 (R u55 Z2811 55) 63),Z3916⟩,⟨(R Z786 u96 96),Z1880,Z3333,Z4009⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4163,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1091 70),Z2334,Z3615⟩,⟨(R u105 (R u65 Z412 65) 105),Z1410,Z2690,Z3811⟩,⟨Z616,Z1715,(R Z2907 u119 119),Z3936⟩,⟨(R u90 Z876 90),(R u6 Z1924 6),Z3386,Z4033⟩⟩,⟨⟨Z190,(R u71 Z1144 71),Z2363,Z3654⟩,⟨Z474,(R (R Z1477 u89 89) u125 125),(R (R Z2751 u113 113) u125 125),Z3858⟩,⟨Z656,Z1774,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3961⟩,⟨Z929,(R (R Z2005 u111 111) u119 119),Z3441,Z4071⟩⟩,⟨⟨(R u7 Z285 7),(R Z1213 u96 96),(R u112 Z2481 112),Z3713⟩,⟨Z516,Z1517,(R u50 Z2771 50),Z3881⟩,⟨(R u47 (R u7 Z701 7) 47),(R (R Z1825 u44 44) u52 52),(R (R Z3209 u122 122) u125 125),Z3986⟩,⟨Z986,(R u121 (R u105 Z2098 105) 121),Z3501,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4135,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),(R u105 Z2211 105),Z3575⟩,⟨(R u71 (R u70 Z345 70) 71),(R (R (R Z1347 u28 28) u31 31) u59 59),(R (R Z2618 u52 52) u59 59),Z3778⟩,⟨(R Z576 u108 108),(R u105 (R u65 Z1675 65) 105),(R u63 (R u55 Z2824 55) 63),Z3920⟩,⟨(R u1 Z800 1),Z1892,Z3341,Z4015⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1099 70),Z2339,Z3619⟩,⟨Z428,(R u90 Z1417 90),(R Z2694 u114 114),Z3824⟩,⟨(R Z627 u69 69),(R Z1742 u114 114),(R u57 Z2927 57),Z3945⟩,⟨Z900,(R u70 Z1938 70),Z3412,Z4038⟩⟩,⟨⟨(R u6 Z258 6),Z1163,(R u112 Z2368 112),Z3661⟩,⟨Z484,(R u32 Z1483 32),Z2755,Z3862⟩,⟨(R u70 Z668 70),Z1780,Z3178,Z3969⟩,⟨Z942,(R (R Z2035 u39 39) u48 48),Z3456,Z4075⟩⟩,⟨⟨(R (R u7 (R Z298 u5 5) 7) u39 39),(R u57 Z1234 57),(R u112 (R Z2485 u111 111) 112),Z3721⟩,⟨Z524,Z1571,Z2783,Z3899⟩,⟨(R u71 Z720 71),Z1837,(R u112 Z3304 112),Z3993⟩,⟨Z1002,(R u121 (R u105 Z2106 105) 121),Z3510,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4118,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1032,Z2135,Z3519⟩,⟨(R u71 Z311 71),(R u90 Z1312 90),(R u57 (R u50 Z2497 50) 57),Z3742⟩,⟨Z538,(R (R Z1585 u96 96) u127 127),(R Z2800 u114 114),Z3905⟩,⟨(R u32 Z745 32),(R Z1850 u108 108),Z3319,Z3998⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4154,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R (R Z2301 u41 41) u61 61),Z3591⟩,⟨(R u1 Z382 1),(R (R Z1372 u89 89) u123 123),(R (R (R Z2646 u113 113) u119 119) u123 123),Z3786⟩,⟨Z586,(R u50 Z1696 50),(R u55 Z2869 55),Z3929⟩,⟨(R u65 Z830 65),(R u6 Z1909 6),Z3375,Z4022⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1110,(R Z2353 u48 48),Z3633⟩,⟨(R u90 Z453 90),(R (R Z1450 u31 31) u61 61),Z2700,Z3830⟩,⟨(R u6 Z642 6),Z1748,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3952⟩,⟨Z913,(R u70 Z1947 70),Z3425,Z4045⟩⟩,⟨⟨(R u70 Z271 70),(R u32 Z1178 32),Z2380,Z3689⟩,⟨Z500,(R u32 Z1496 32),Z2762,Z3873⟩,⟨(R u70 Z677 70),Z1795,Z3198,Z3974⟩,⟨Z957,(R u112 Z2048 112),Z3475,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4123,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,(R (R Z2142 u41 41) u58 58),Z3546⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u50 Z2560 50),Z3750⟩,⟨(R (R Z552 u28 28) u44 44),(R (R u32 (R Z1611 u31 31) 32) u64 64),(R Z2805 u114 114),Z3911⟩,⟨(R u112 Z769 112),(R (R Z1875 u5 5) u39 39),Z3323,Z4006⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4159,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),(R u105 Z2320 105),Z3602⟩,⟨(R u65 Z399 65),(R u90 Z1404 90),Z2681,Z3792⟩,⟨(R Z601 u5 5),(R u50 Z1705 50),Z2899,Z3933⟩,⟨(R u50 Z858 50),(R u6 Z1920 6),Z3382,Z4028⟩⟩,⟨⟨Z187,(R u55 (R u7 Z1126 7) 55),(R u112 Z2358 112),Z3651⟩,⟨(R u90 Z463 90),Z1457,(R (R (R Z2747 u113 113) u119 119) u125 125),Z3839⟩,⟨(R u6 Z650 6),(R Z1768 u39 39),Z3096,Z3958⟩,⟨Z925,Z1952,Z3436,Z4066⟩⟩,⟨⟨(R u70 Z278 70),Z1196,(R u63 (R u47 Z2401 47) 63),Z3708⟩,⟨Z506,(R u90 Z1513 90),Z2767,Z3877⟩,⟨(R u7 Z688 7),(R (R Z1820 u44 44) u52 52),(R (R Z3206 u122 122) u125 125),Z3980⟩,⟨(R (R Z975 u28 28) u52 52),Z2060,Z3495,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4129,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),Z2170,Z3560⟩,⟨(R u71 (R u70 Z342 70) 71),(R (R (R Z1344 u28 28) u31 31) u59 59),(R (R u50 Z2566 50) u58 58),Z3763⟩,⟨Z570,(R Z1661 u41 41),(R u63 (R u55 Z2815 55) 63),Z3917⟩,⟨Z792,Z1881,Z3335,Z4010⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R u70 Z1093 70),Z2335,Z3616⟩,⟨Z421,Z1411,Z2691,Z3816⟩,⟨Z618,Z1720,(R Z2908 u119 119),Z3941⟩,⟨(R u90 Z882 90),(R u6 Z1925 6),Z3388,Z4034⟩⟩,⟨⟨(R u6 Z255 6),(R u71 Z1148 71),Z2365,Z3656⟩,⟨Z477,(R (R Z1479 u89 89) u125 125),(R (R (R Z2752 u113 113) u119 119) u125 125),Z3859⟩,⟨(R u70 Z661 70),Z1775,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3962⟩,⟨Z933,Z2011,Z3443,Z4072⟩⟩,⟨⟨(R u7 Z286 7),(R u57 Z1229 57),(R u112 (R (R Z2482 u108 108) u111 111) 112),Z3715⟩,⟨Z519,(R u90 Z1525 90),Z2777,Z3895⟩,⟨(R u47 (R u7 Z704 7) 47),Z1831,(R Z3210 u122 122),Z3987⟩,⟨Z994,(R u121 (R u105 Z2100 105) 121),Z3505,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4136,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3577⟩,⟨(R u1 Z370 1),(R (R Z1348 u31 31) u59 59),(R (R (R Z2641 u113 113) u119 119) u123 123),Z3780⟩,⟨(R Z577 u108 108),(R u65 Z1679 65),(R u55 (R Z2829 u39 39) 55),Z3921⟩,⟨(R u1 Z804 1),Z1895,Z3352,Z4017⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1100 70),Z2346,Z3620⟩,⟨Z434,Z1421,(R Z2695 u114 114),Z3825⟩,⟨(R Z628 u69 69),(R Z1743 u114 114),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z3946⟩,⟨Z902,(R u70 Z1940 70),Z3415,Z4039⟩⟩,⟨⟨(R u6 Z259 6),(R u32 Z1168 32),(R u112 Z2369 112),Z3663⟩,⟨Z490,(R u32 Z1484 32),(R u50 Z2758 50),Z3863⟩,⟨(R u70 Z670 70),Z1784,(R (R (R Z3179 u58 58) u61 61) u64 64),Z3970⟩,⟨Z945,(R u112 Z2039 112),Z3458,Z4078⟩⟩,⟨⟨(R u71 Z303 71),(R u57 Z1235 57),(R u112 (R (R Z2486 u108 108) u111 111) 112),Z3722⟩,⟨Z526,Z1572,Z2787,Z3901⟩,⟨(R u71 Z726 71),(R Z1846 u108 108),(R u112 Z3307 112),Z3994⟩,⟨Z1003,(R u121 (R u105 Z2107 105) 121),Z3512,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3522⟩,⟨(R u71 Z312 71),(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u57 Z2499 57),Z3743⟩,⟨(R Z548 u28 28),(R u32 Z1601 32),(R Z2801 u114 114),Z3906⟩,⟨(R u32 Z751 32),(R Z1851 u108 108),Z3320,Z4003⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4155,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),(R u105 Z2307 105),Z3593⟩,⟨(R u1 Z385 1),(R Z1373 u123 123),Z2678,Z3787⟩,⟨Z587,(R u50 Z1699 50),(R (R Z2885 u52 52) u64 64),Z3930⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1912 6),Z3376,Z4023⟩⟩,⟨⟨Z161,(R u7 Z1116 7),(R Z2355 u48 48),Z3642⟩,⟨(R u90 Z457 90),(R (R Z1451 u31 31) u61 61),(R u55 Z2713 55),Z3833⟩,⟨(R u6 Z644 6),Z1749,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3955⟩,⟨Z919,(R u70 Z1949 70),Z3427,Z4046⟩⟩,⟨⟨(R u70 Z272 70),(R u32 Z1181 32),(R u63 (R u47 Z2394 47) 63),Z3690⟩,⟨Z501,(R u32 Z1497 32),(R u50 Z2764 50),Z3874⟩,⟨(R u70 Z679 70),Z1798,Z3199,Z3975⟩,⟨Z963,Z2049,Z3488,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4126,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,(R u105 Z2150 105),Z3550⟩,⟨(R u7 (R u6 Z317 6) 7),(R (R u90 Z1321 90) u122 122),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3753⟩,⟨(R (R Z553 u28 28) u44 44),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),(R u63 (R u55 Z2808 55) 63),Z3912⟩,⟨(R u112 Z772 112),(R (R Z1876 u5 5) u39 39),Z3328,Z4007⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4160,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1086 70),(R (R Z2326 u111 111) u125 125),Z3613⟩,⟨(R u105 (R u65 Z403 65) 105),(R u90 Z1405 90),Z2682,Z3803⟩,⟨(R Z602 u5 5),(R u50 Z1707 50),Z2902,Z3934⟩,⟨(R Z866 u26 26),(R u6 Z1921 6),Z3384,Z4029⟩⟩,⟨⟨Z188,(R u55 (R u7 Z1129 7) 55),(R u112 Z2359 112),Z3652⟩,⟨(R u90 Z466 90),Z1468,(R (R (R Z2748 u113 113) u119 119) u125 125),Z3840⟩,⟨(R u6 Z651 6),(R Z1769 u39 39),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3959⟩,⟨Z926,(R u71 Z1991 71),Z3437,Z4067⟩⟩,⟨⟨(R u70 Z279 70),Z1202,(R (R u47 (R Z2404 u39 39) 47) u48 48),Z3710⟩,⟨Z507,(R u90 Z1514 90),Z2768,Z3878⟩,⟨(R u47 (R u7 Z695 7) 47),(R (R Z1823 u44 44) u52 52),(R (R Z3207 u122 122) u125 125),Z3981⟩,⟨(R (R Z976 u28 28) u52 52),(R u121 (R u105 Z2093 105) 121),Z3498,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4130,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R u47 Z2188 47),Z3572⟩,⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z1345 u28 28) u31 31) u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3775⟩,⟨Z574,(R u65 Z1670 65),(R u63 (R u55 Z2817 55) 63),Z3918⟩,⟨(R u1 Z795 1),Z1884,Z3337,Z4011⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1095 70),Z2336,Z3617⟩,⟨Z422,(R u90 Z1415 90),Z2692,Z3817⟩,⟨Z622,Z1721,(R Z2909 u119 119),Z3942⟩,⟨(R Z894 u114 114),Z1926,Z3390,Z4036⟩⟩,⟨⟨(R u6 Z256 6),(R u71 Z1150 71),(R u112 Z2366 112),Z3658⟩,⟨Z478,(R (R Z1480 u89 89) u125 125),Z2753,Z3860⟩,⟨(R u70 Z664 70),Z1777,(R (R Z3103 u108 108) u123 123),Z3967⟩,⟨Z937,Z2023,Z3445,Z4073⟩⟩,⟨⟨(R u7 Z293 7),(R u57 Z1231 57),(R u112 (R (R Z2483 u108 108) u111 111) 112),Z3716⟩,⟨Z521,(R u90 Z1526 90),Z2781,Z3896⟩,⟨(R u71 Z714 71),Z1832,Z3301,Z3991⟩,⟨Z998,(R u121 (R u105 Z2102 105) 121),Z3508,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4137,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1065 6),Z2276,Z3578⟩,⟨(R u1 Z373 1),Z1365,(R (R (R Z2642 u113 113) u119 119) u123 123),Z3782⟩,⟨(R Z578 u108 108),(R u105 (R u65 Z1684 65) 105),Z2859,Z3922⟩,⟨(R u1 Z806 1),(R Z1900 u69 69),Z3353,Z4018⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1102 70),Z2348,Z3623⟩,⟨(R Z442 u26 26),(R Z1426 u96 96),(R Z2696 u114 114),Z3826⟩,⟨Z633,(R Z1744 u114 114),Z3052,Z3949⟩,⟨Z903,(R u70 Z1941 70),Z3417,Z4042⟩⟩,⟨⟨(R u6 Z262 6),(R u32 Z1172 32),(R u112 Z2371 112),Z3670⟩,⟨Z493,(R u32 Z1485 32),(R u50 Z2759 50),Z3864⟩,⟨(R u70 Z673 70),Z1786,(R (R (R Z3180 u58 58) u61 61) u64 64),Z3971⟩,⟨Z947,(R u112 Z2042 112),Z3469,Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R Z1237 u26 26),(R u57 (R u50 Z2490 50) 57),Z3724⟩,⟨Z527,(R (R Z1582 u96 96) u127 127),Z2788,Z3902⟩,⟨(R u71 Z729 71),(R Z1847 u108 108),(R (R Z3312 u96 96) u127 127),Z3995⟩,⟨Z1004,(R u121 (R u105 Z2109 105) 121),Z3514,Z4113⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
