import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s2227489 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 129204227498147) (lf 14027448523) (lf 1153058409375531192)) (node (lf 1450129) (lf 837769598262853778) (lf 136903762043093) (lf 3293515)) (node (lf 6789122479188201341064) (lf 69823216705583) (lf 811075) (lf 15704580202)) (node (lf 2617548835) (lf 127008023044291) (lf 7315742765) (lf 139650191573046))) (node (node (lf 1122437) (lf 12684992683) (lf 7583965261) (lf 3187075)) (node (lf 1220629) (lf 101717107957911) (lf 50033282596890) (lf 1187973)) (node (lf 120409073885339) (lf 507936) (lf 7248314404) (lf 14227767313)) (node (lf 2751766563) (lf 119310502125705) (lf 16175161551) (lf 16644636744))) (node (node (lf 110512261243017) (lf 11879702695) (lf 102157552558725185994768402) (lf 3260687)) (node (lf 47832446984211) (lf 1531963) (lf 6376087631) (lf 15435874309)) (node (lf 14832378013) (lf 46734143692867) (lf 136905372803303) (lf 92369177608216)) (node (lf 56628540203047) (lf 12175256455500821782594) (lf 1080992568866095278) (lf 128657491050586))) (node (node (lf 1302673) (lf 1080961229026328720) (lf 52232641470535) (lf 3162411)) (node (lf 7896026205551489900678) (lf 846779546229620890) (lf 140202699579599) (lf 11275395112)) (node (lf 12819095707) (lf 954875284611965060) (lf 59380809351210) (lf 117659019165736)) (node (lf 22542538801160) (lf 14027432139) (lf 16174948529) (lf 22542538801160)))) (node (node (node (lf 1204359) (lf 129205167055019) (lf 13893198023) (lf 8523595838)) (node (lf 1812111379) (lf 3355738132) (lf 136903762043033) (lf 3260753)) (node (lf 7969822190145161576584) (lf 105015911309471) (lf 15772475619) (lf 2031751)) (node (lf 2886000675) (lf 8486466157489772093574) (lf 7584194605) (lf 119859250413626))) (node (node (lf 1105927) (lf 12684992677) (lf 132505178579145) (lf 3260675)) (node (lf 1946361877) (lf 855785096552530070) (lf 122610245001371) (lf 12214255621)) (node (lf 120409073868947) (lf 5033730115) (lf 6913015846) (lf 14630469649)) (node (lf 335909) (lf 128106595131529) (lf 16175128751) (lf 126458065109076))) (node (node (lf 9887797121271134814212) (lf 1433771) (lf 5704925204) (lf 3195157)) (node (lf 100615582834835) (lf 105016045559987) (lf 8523604055) (lf 16107044869)) (node (lf 8117414157133615939732) (lf 46734412161093) (lf 136904835915945) (lf 116558433779736)) (node (lf 100617059377319) (lf 129206375243971) (lf 1974385) (lf 128658296356966))) (node (node (lf 1433735) (lf 483379) (lf 51682885648406) (lf 3309867)) (node (lf 18143619768329) (lf 12684984476) (lf 1144036915530088606) (lf 12483354682)) (node (lf 14966841503) (lf 56630687899719) (lf 15906726059) (lf 131952670539816)) (node (lf 6789194545579406164104) (lf 14027432133) (lf 679987) (lf 6789194545579406164104)))) (node (node (node (lf 1597587) (lf 1053944579064422562) (lf 1695943) (lf 17249067199)) (node (lf 5570256915) (lf 279253416822489110) (lf 136903761928345) (lf 3252619)) (node (lf 50031738724379) (lf 140200551833775) (lf 15772442787) (lf 10201735192)) (node (lf 15235063971) (lf 44535120437257) (lf 132507057873101) (lf 16644522042))) (node (node (lf 581639) (lf 1433647) (lf 6107603027) (lf 3178761)) (node (lf 117108257235091) (lf 101717107875993) (lf 120960977551514) (lf 13422362629)) (node (lf 1946378261) (lf 13356277955) (lf 15638257891) (lf 15704342545)) (node (lf 94569074278532) (lf 8560262138234951729288) (lf 15772475599) (lf 139652204838996))) (node (node (lf 1286277) (lf 1450033) (lf 121510599237829) (lf 3277079)) (node (lf 118209782161559) (lf 103916399583387) (lf 69825364451415) (lf 17046683653)) (node (lf 4228128799) (lf 97926090784102505085681668) (lf 132506789159081) (lf 128653061865496)) (node (lf 127005875298467) (lf 129207314800843) (lf 62129655382064) (lf 131957099724906))) (node (node (lf 1695919) (lf 3691405347) (lf 119311441649815) (lf 3309887)) (node (lf 17593863929864) (lf 4228341791) (lf 770128) (lf 14228185172)) (node (lf 270367) (lf 98531217785703672605851654) (lf 129207851638955) (lf 109963377180726)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 141303956185305) (lf 8560118009301034107016)))) (node (node (node (lf 73733) (lf 3288703013) (lf 5436465225) (lf 141304358969585)) (node (lf 10403111059) (lf 34088551759894) (lf 52232909905947) (lf 1089543)) (node (lf 10404368998033204142098) (lf 1144019321196298398) (lf 7248560196) (lf 12482723857)) (node (lf 12013887651) (lf 114912455614661) (lf 130307833036972) (lf 119860189937736))) (node (node (lf 1630343) (lf 3154468903) (lf 5839151171) (lf 3326221)) (node (lf 954848892909928580) (lf 101717040758936) (lf 121510666272924) (lf 14362001413)) (node (lf 10537361557) (lf 15235342531) (lf 15638257831) (lf 2031633)) (node (lf 56628003282983) (lf 50033081294923) (lf 17114652879) (lf 131955757547606))) (node (node (lf 1679517) (lf 91882494582086001678942224) (lf 120960776315028) (lf 3277083)) (node (lf 118209782210711) (lf 102816351084699) (lf 140202699612375) (lf 1187975)) (node (lf 10805829783) (lf 7822338331541218279556) (lf 1080992019110232232) (lf 100066832859176)) (node (lf 8486322024707295297670) (lf 1679437) (lf 17248952553) (lf 139654083887216))) (node (node (lf 401425) (lf 12282388643) (lf 118761685827734) (lf 3342663)) (node (lf 101715094462601) (lf 8523341879) (lf 655392) (lf 14630838362)) (node (lf 88521290514576) (lf 127007486189767) (lf 7584194667) (lf 126456051843126)) (node (lf 58827831861283) (lf 6376005711) (lf 140754200363224) (lf 58827831861283))))) (node (node (node (node (lf 1204357) (lf 129205167038635) (lf 14027448519) (lf 2089087)) (node (lf 1712273) (lf 3422855189) (lf 119311441764505) (lf 3342667)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 811043) (lf 16107044871)) (node (lf 2885984291) (lf 127008023109831) (lf 7315742797) (lf 109963645616186))) (node (node (lf 1220741) (lf 11879686309) (lf 7583965257) (lf 3195139)) (node (lf 1677893651) (lf 105015777091735) (lf 122610379350219) (lf 10201636888)) (node (lf 102815008776339) (lf 393248) (lf 1892455) (lf 14228267092)) (node (lf 303139) (lf 128106595147913) (lf 16175161519) (lf 139651399532616))) (node (node (lf 6198790635083801870468) (lf 1450159) (lf 1744981) (lf 3293455)) (node (lf 47832447049751) (lf 34088820293674) (lf 8523604059) (lf 15436128358)) (node (lf 12684861589) (lf 4899512387) (lf 132506789404873) (lf 100065759117336)) (node (lf 88858040197222780681601030) (lf 12175328513094859710530) (lf 1144046262452601006) (lf 131956025983066))) (node (node (lf 1433745) (lf 1080961229026295952) (lf 52232641470487) (lf 3195179)) (node (lf 7896026205551422750854) (lf 855786745484361882) (lf 140202699579551) (lf 12214255623)) (node (lf 14966579355) (lf 1630279) (lf 486447590205374506) (lf 119858042454056)) (node (lf 26391030841352) (lf 13758980293) (lf 9445818463007429755056) (lf 26391030841352)))) (node (node (node (lf 1335431) (lf 129205167022243) (lf 14966972619) (lf 8523595838)) (node (lf 3422724115) (lf 3355738132) (lf 136903762026697) (lf 3342675)) (node (lf 7969822190145161560200) (lf 140200551866551) (lf 15504007363) (lf 17046683655)) (node (lf 6644097059) (lf 8486466157489704943750) (lf 7584194605) (lf 126456320278586))) (node (node (lf 73735) (lf 15906218149) (lf 941365585509941392) (lf 3293443)) (node (lf 5704458261) (lf 828762948696850582) (lf 122060556427466) (lf 12214902838)) (node (lf 837756402579759250) (lf 5570601027) (lf 56631426072614) (lf 14630920282)) (node (lf 368677) (lf 8560262142083443769540) (lf 17114734799) (lf 128657088397396))) (node (node (lf 1286289) (lf 12819226791) (lf 46734747664404) (lf 3227925)) (node (lf 118207768879251) (lf 105016045559963) (lf 6376054815) (lf 16107217008)) (node (lf 1302559) (lf 5167980613) (lf 128108608430249) (lf 117657945423896)) (node (lf 127005875314855) (lf 129207314784459) (lf 7584186448) (lf 131956831289446))) (node (node (lf 1695879) (lf 417827) (lf 47834259308566) (lf 3178801)) (node (lf 17593863946260) (lf 1564735) (lf 1144036915530023070) (lf 13422362631)) (node (lf 8191210140627843104918) (lf 56630687883331) (lf 15772442827) (lf 16644374568)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 6577340466) (lf 8560081976655523119240)))) (node (node (node (lf 1597603) (lf 1417261) (lf 1827023) (lf 141304358756543)) (node (lf 10134659219) (lf 34088551858214) (lf 977398781112287384) (lf 3187075)) (node (lf 50031738740763) (lf 140200551833759) (lf 1053968771877191842) (lf 11275477032)) (node (lf 11476983971) (lf 43985364631620) (lf 132507057873069) (lf 139650460008506))) (node (node (lf 1122439) (lf 3288719403) (lf 5704933443) (lf 3211529)) (node (lf 117108525670547) (lf 136901614297257) (lf 122060489179290) (lf 13422862408)) (node (lf 2214830101) (lf 13624713411) (lf 128108608643271) (lf 15704662122)) (node (lf 94569275629700) (lf 8560262142083443769480) (lf 15772475567) (lf 119861129461846))) (node (node (lf 1417349) (lf 7583703087) (lf 121510599237781) (lf 3162395)) (node (lf 100615985488019) (lf 105015911276715) (lf 69825364451359) (lf 17046741118)) (node (lf 2080595991) (lf 117111478853827) (lf 136904835670185) (lf 131951596797976)) (node (lf 127005875364007) (lf 129207314768067) (lf 16175177961) (lf 16644915306))) (node (node (lf 927837191354318982) (lf 3691405331) (lf 122609976533143) (lf 3350935)) (node (lf 84122774184073) (lf 8523341883) (lf 770080) (lf 14362001415)) (node (lf 2214830105) (lf 118210990497987) (lf 1062978719843958954) (lf 116560447045686)) (node (lf 1400875) (lf 8707854109071898132676) (lf 141303956185273) (lf 1400875)))) (node (node (node (lf 172037) (lf 7315267629) (lf 62127843434569) (lf 17249059056)) (node (lf 12013723795) (lf 279253416822489110) (lf 52232909840411) (lf 1106053)) (node (lf 102815008792731) (lf 1144019321196232862) (lf 7248560164) (lf 12483436602)) (node (lf 15235113123) (lf 128106595147973) (lf 131957301805228) (lf 126457259802696))) (node (node (lf 1122313) (lf 4228243499) (lf 5839151123) (lf 3162383)) (node (lf 954848893111279748) (lf 136351858475176) (lf 121510263619740) (lf 14362386518)) (node (lf 12684861595) (lf 15235375299) (lf 15504007335) (lf 2031761)) (node (lf 56628540153895) (lf 58829979623499) (lf 17114652847) (lf 16644751446))) (node (node (lf 1679533) (lf 97318524526761) (lf 118761551593620) (lf 3211559)) (node (lf 6715326495144419672198) (lf 855787295844221098) (lf 122610245099679) (lf 10200743943)) (node (lf 12819112095) (lf 918844288368394372) (lf 1117020816129196200) (lf 102265856147496)) (node (lf 1384489) (lf 5167996997) (lf 16175145137) (lf 17047683198))) (node (node (lf 663569) (lf 12282388627) (lf 999917878962077846) (lf 3162443)) (node (lf 119307280507017) (lf 8523341871) (lf 1859683) (lf 15435874311)) (node (lf 88521290481808) (lf 127008023060679) (lf 62129722712109) (lf 128655075131446)) (node (lf 10994520702001000833058) (lf 5302214727) (lf 140754200363192) (lf 10994520702001000833058))))) (node (node (node (node (lf 1335429) (lf 102816082649251) (lf 14966989007) (lf 1040478)) (node (lf 1204243) (lf 409636) (lf 136903762043081) (lf 3178833)) (node (lf 7969822190145161576596) (lf 96114251522628260181950494) (lf 7181492323) (lf 16107233392)) (node (lf 3422855203) (lf 7896134315035445444742) (lf 925805) (lf 116560715481146))) (node (node (lf 1351813) (lf 12685025453) (lf 101553901283135817486237712) (lf 3219847)) (node (lf 46731190509587) (lf 105015642841239) (lf 122610379350171) (lf 11274616837)) (node (lf 120407194820755) (lf 1597507) (lf 56631493189671) (lf 14362001425)) (node (lf 3020234789) (lf 128107668906181) (lf 17114734823) (lf 117661971955796))) (node (node (lf 7379382255801213173892) (lf 11745452199) (lf 46734814781461) (lf 3326223)) (node (lf 84022336846697872777953286) (lf 34088820293658) (lf 6376087583) (lf 15704342533)) (node (lf 14832345237) (lf 5167947843) (lf 132506789404841) (lf 102264782405656)) (node (lf 100616656707747) (lf 120410416455883) (lf 1144046262184165550) (lf 16644784218))) (node (node (lf 1695889) (lf 1466419) (lf 47834326425623) (lf 3244331)) (node (lf 1253401) (lf 12685099180) (lf 1144036915530088654) (lf 12214919222)) (node (lf 12819095703) (lf 47833655337027) (lf 15906726115) (lf 126455112319016)) (node (lf 101716168335497) (lf 14832738507) (lf 811091) (lf 101716168335497)))) (node (node (node (lf 1597575) (lf 837765199746654370) (lf 1695947) (lf 8523595838)) (node (lf 5570207763) (lf 294932) (lf 119311307448473) (lf 3318163)) (node (lf 1269787) (lf 140200551866543) (lf 15504007331) (lf 17046757502)) (node (lf 11476967587) (lf 1646665) (lf 893005) (lf 128655343566906))) (node (node (lf 188423) (lf 15906349229) (lf 1080978823360118928) (lf 3326211)) (node (lf 5704491029) (lf 855785096552431766) (lf 122060556427418) (lf 12482723845)) (node (lf 981871590655615122) (lf 5033746499) (lf 56631426072614) (lf 15435874321)) (node (lf 95119098552483) (lf 7969930299079227113608) (lf 17114734767) (lf 131955623329876))) (node (node (lf 1417361) (lf 1433767) (lf 46734747664404) (lf 3277077)) (node (lf 100615985504407) (lf 103916399648939) (lf 8523604047) (lf 2031621)) (node (lf 2214846491) (lf 5704851525) (lf 136905372803273) (lf 119856968712216)) (node (lf 100617059360931) (lf 120410416439491) (lf 7584186416) (lf 16644882534))) (node (node (lf 1433759) (lf 417811) (lf 51682885550102) (lf 3211569)) (node (lf 13745371906056) (lf 4228341815) (lf 1144036915261587614) (lf 13422878792)) (node (lf 1318945) (lf 56630687948871) (lf 15772442795) (lf 139649252048936)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 1859763) (lf 8560118005452542083208)))) (node (node (node (lf 873787397950718084) (lf 3288703019) (lf 1712209) (lf 17114587327)) (node (lf 10403094675) (lf 34088551858198) (lf 1794139) (lf 3219847)) (node (lf 50031738707987) (lf 860289795624386718) (lf 7315677253) (lf 12214255633)) (node (lf 12013854883) (lf 40136872591368) (lf 131957302051020) (lf 116561655005256))) (node (node (lf 1237127) (lf 3288719399) (lf 5704933395) (lf 3178765)) (node (lf 117108525703317) (lf 136901614297241) (lf 121510733455565) (lf 14227767301)) (node (lf 17594132414484) (lf 15235326147) (lf 128108608643239) (lf 16107044881)) (node (lf 1368103) (lf 8560262142083443753096) (lf 17114685647) (lf 126458199326806))) (node (node (lf 1679493) (lf 7583703085) (lf 121510330671253) (lf 3195163)) (node (lf 118208171532435) (lf 105015911276699) (lf 69825364418639) (lf 1187847)) (node (lf 6375858207) (lf 117111747289283) (lf 1117024664621465800) (lf 16644243480)) (node (lf 6715398561535624495238) (lf 981897982156300482) (lf 17248952557) (lf 139653681234026))) (node (node (lf 139273) (lf 3959840787) (lf 122060287959238) (lf 3178821)) (node (lf 101715094462613) (lf 4228309039) (lf 6308888608) (lf 14362402902)) (node (lf 270365) (lf 127007083520195) (lf 1941613) (lf 117659958689846)) (node (lf 58827831877675) (lf 5436465227) (lf 141303956054201) (lf 58827831877675)))) (node (node (node (lf 303109) (lf 11879686315) (lf 7583965263) (lf 17249009904)) (node (lf 12013756563) (lf 105015777091763) (lf 51683154083914) (lf 1187845)) (node (lf 120407194837147) (lf 1144019320927797406) (lf 6577225764) (lf 13422362641)) (node (lf 8338730055520019054755) (lf 110514274869385) (lf 16175161575) (lf 128656283091016))) (node (node (lf 40134926082057) (lf 4228243495) (lf 6107586627) (lf 3211535)) (node (lf 1237015) (lf 136351858475160) (lf 1826911) (lf 14630469637)) (node (lf 14832345243) (lf 1017924579749298371) (lf 15503777959) (lf 17046683665)) (node (lf 56628003266595) (lf 58829979639883) (lf 1144046262452797646) (lf 139652339056726))) (node (node (lf 918828892453732484) (lf 132503030849705) (lf 120960574849172) (lf 3227943)) (node (lf 7895918115861830975622) (lf 855787295844221082) (lf 140202699612367) (lf 10201653272)) (node (lf 14966595743) (lf 954873085387358340) (lf 1925227) (lf 109962437656616)) (node (lf 26940786663461) (lf 5436448837) (lf 17248952529) (lf 26940786663461))) (node (node (lf 1187977) (lf 12550824099) (lf 122060220711062) (lf 3195211)) (node (lf 119309428007063) (lf 8523341855) (lf 843875) (lf 15436144742)) (node (lf 88521156264080) (lf 118211393151171) (lf 893035) (lf 131953610063926)) (node (lf 10994736874783114616866) (lf 6375989323) (lf 140754200232120) (lf 10994736874783114616866))))) (node (node (node (node (lf 1597573) (lf 129204361715875) (lf 1712335) (lf 1040446)) (node (lf 1543675923) (lf 409620) (lf 119311441666201) (lf 3211601)) (node (lf 7969822186296669536392) (lf 105015911309487) (lf 6913024067) (lf 2031623)) (node (lf 6644080675) (lf 8486430125394151096454) (lf 7584194637) (lf 117660227125306))) (node (node (lf 1613957) (lf 15906250925) (lf 132505178595529) (lf 3227907)) (node (lf 5704425491) (lf 855785096552530086) (lf 121510733373595) (lf 11275378728)) (node (lf 120409073901723) (lf 4765294659) (lf 6913015878) (lf 14362484822)) (node (lf 3020234789) (lf 119310502109321) (lf 16175128783) (lf 119860995244116))) (node (node (lf 7379454313395251101828) (lf 12819226795) (lf 5704925252) (lf 3178773)) (node (lf 84023517438318590189256710) (lf 32438948806682) (lf 6376054863) (lf 15704563818)) (node (lf 14832607389) (lf 5704818755) (lf 136904835915977) (lf 109961363914776)) (node (lf 127004935774371) (lf 120410282221763) (lf 1144042963649282222) (lf 139652607492186))) (node (node (lf 1302663) (lf 450611) (lf 51682885648454) (lf 3260715)) (node (lf 18143619768341) (lf 12685099164) (lf 1004422578034032798) (lf 12482723847)) (node (lf 14966579351) (lf 47834058006599) (lf 15906726091) (lf 128654135607336)) (node (lf 101716705222821) (lf 15906480331) (lf 811059) (lf 101716705222821)))) (node (node (node (lf 1335443) (lf 1053937981860438178) (lf 14966972615) (lf 17249067231)) (node (lf 1812127763) (lf 1499191) (lf 136903762026649) (lf 3285391)) (node (lf 32437673631771) (lf 140200551866527) (lf 15772442819) (lf 10200743953)) (node (lf 12013838499) (lf 44535120453701) (lf 892973) (lf 131953878499386))) (node (node (lf 319495) (lf 8707709976289488486564) (lf 5839167571) (lf 3350935)) (node (lf 83418980732527781374738436) (lf 855784546461073558) (lf 999920078253801626) (lf 12483338298)) (node (lf 1286173) (lf 6644392003) (lf 6912786470) (lf 15436226662)) (node (lf 92370051022980) (lf 8560226109437932765320) (lf 17114685671) (lf 16644735060))) (node (node (lf 1679505) (lf 1564847) (lf 5704810516) (lf 3211543)) (node (lf 118208171548823) (lf 103916399648923) (lf 8523603999) (lf 2031749)) (node (lf 2214846487) (lf 5704884293) (lf 136905372803241) (lf 126454038577176)) (node (lf 127005338427555) (lf 129206509461699) (lf 7583957040) (lf 139653412798566))) (node (node (lf 1695903) (lf 3959873587) (lf 122610110881943) (lf 3244337)) (node (lf 17593863946248) (lf 4228341807) (lf 6376005665) (lf 14227767303)) (node (lf 2214846489) (lf 98530627489893313900199942) (lf 15772246187) (lf 102266795671606)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 1851570) (lf 8560118009301034123400)))) (node (node (node (lf 1089541) (lf 3020251173) (lf 5436465229) (lf 140754602934462)) (node (lf 12013707411) (lf 30239925518358) (lf 52232909905995) (lf 1105925)) (node (lf 10404224882845128286226) (lf 1144019321196298414) (lf 7315431461) (lf 12215001142)) (node (lf 15235080355) (lf 43985364631560) (lf 131957302050988) (lf 117661166649416))) (node (node (lf 1368199) (lf 4228259887) (lf 6107619411) (lf 3195149)) (node (lf 702645114753925252) (lf 136901614182553) (lf 121510733455517) (lf 14228168788)) (node (lf 10805813403) (lf 13624729795) (lf 15638257863) (lf 16107315312)) (node (lf 56627600613411) (lf 1663051) (lf 17114685615) (lf 128657222615126))) (node (node (lf 1417373) (lf 7583703081) (lf 120960776315076) (lf 3244315)) (node (lf 118209782145171) (lf 105015911211163) (lf 122610245099727) (lf 1105937)) (node (lf 10805829787) (lf 117111747322053) (lf 1117024664621465768) (lf 139648178307096)) (node (lf 8486285992611741450374) (lf 1053955576194228418) (lf 16175177905) (lf 16644964464))) (node (node (lf 270353) (lf 12550856883) (lf 122060287959190) (lf 3342661)) (node (lf 119307280507029) (lf 4228309023) (lf 6308888608) (lf 14630469639)) (node (lf 270361) (lf 118211393167559) (lf 7584194667) (lf 119858981978166)) (node (lf 58827831894059) (lf 5436465223) (lf 136904835801273) (lf 58827831894059)))) (node (node (node (lf 565253) (lf 11611234469) (lf 5436448841) (lf 3162371)) (node (lf 801725406134829203) (lf 101717107957927) (lf 51683154083866) (lf 1089553)) (node (lf 102814874558611) (lf 507952) (lf 59380205125668) (lf 13422960712)) (node (lf 1351717) (lf 128107668906183) (lf 17114734827) (lf 131954818023496))) (node (node (lf 79791760605864921497911300) (lf 11879702699) (lf 6107586579) (lf 3244303)) (node (lf 47832447000599) (lf 136351858360472) (lf 6376087639) (lf 14630821978)) (node (lf 10805813397) (lf 1613893) (lf 1044962122311188646) (lf 17046839422)) (node (lf 56628540137507) (lf 58829979607107) (lf 1144046262452797614) (lf 126458467762266))) (node (node (lf 9961593105864873607174) (lf 132503030833321) (lf 1761367) (lf 3309863)) (node (lf 7896026202252887867526) (lf 855787295844155546) (lf 140202699612319) (lf 11274616839)) (node (lf 10671579287) (lf 954875284410613892) (lf 59380809351242) (lf 116559507521576)) (node (lf 26391030841380) (lf 486432745389113412) (lf 17248952497) (lf 26391030841380))) (node (node (lf 1319057) (lf 12550824083) (lf 119311441764553) (lf 3244363)) (node (lf 101715094446217) (lf 69823216705591) (lf 876643) (lf 15704342535)) (node (lf 1335331) (lf 127007486173379) (lf 7315742797) (lf 16644489270)) (node (lf 102815948431523) (lf 6375989319) (lf 136904768684216) (lf 102815948431523))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11e23eec1cb0a7d 0x71c29f47df81a2 0x1f8e31e805e8fc3 0x17c31186950c79) (w 0x6fc0e087e58002 0x1fa61e6833c8fcf 0x181a3f5c37b08e9 0x17b43ee47ed85fe)) (q (w 0x1fbe26e84aa8fbb 0x1fc631d86930d09 0x12430f86930c69 0x2b43fac0010fe7) (w 0x143c28880148fef 0x143c1e985728ff3 0x187e30f80008ff7 0x1ff602486250c6d))) (q (q (w 0x9fc00a463d8c7a 0x6ac3f947ff84fa 0x188c00047f38002 0x200e28485ee9003) (w 0x12b2402c0bf0529 0x51c16e48078252 0x202e05082889013 0x203606180c10fcd)) (q (w 0x52407c2cf0959 0x93c03948118a1a 0x13fc2be855e9027 0x71c2a4853e902b) (w 0x20662bb8560902f 0x1044039481b89fe 0x1044409481d8b76 0x19ec34986749027)))) (q (q (q (w 0x207e11981fa8cf7 0x2410c48108ed 0x208e31286230a02 0x15ca412c4310bd5) (w 0x51c25c83e507e2 0x20a627e851a904f 0xa22415c34d0a39 0x9a4142482d84ce)) (q (w 0x19643478666905f 0x20c621886b48ccf 0xdec419c47f08f1 0x7400d8288906b) (w 0x1976348865c906f 0x20e613d82790029 0x11f241dc4fd0a39 0xd8c23c483d89b2))) (q (q (w 0x210626d847c907f 0x1822421c4bd08ed 0x12042fe48458986 0x212624085fe908f) (w 0x212e26b83d10965 0x6c225c42f0895 0x1614414484d803e 0x195634a8654909f)) (q (w 0xbe4428c2670525 0x7400d828c90a7 0x194e349865290ab 0x149a42bc54d0bf1) (w 0x15042fc485986c6 0x2176125807290b7 0xb7242fc4c90c11 0x14a2430c2770616))))) (q (q (q (q (w 0x13f4296486389fa 0x219e27e852690cb 0x20ea434c27705b9 0xb8a435c01f003a) (w 0xcc41c3486d8252 0x21c643586c090df 0x1912439c42309ed 0x113a317c05f0c5e)) (q (w 0x1812322c01f0036 0xda4293487587f2 0x186a43cc50510ef 0x1504438487b8a9e) (w 0x21fe17c860890fb 0x21fa438c54710e1 0x12242ff48818992 0x221617c86069107))) (q (q (w 0x11e2443c1c50555 0x125c2f548898906 0x12043d844978abe 0x16642f1488b8f7a) (w 0x1666026804f0106 0xd62446c3ed06bd 0x72c0f7435987da 0xb9c02b82e4911f)) (q (w 0xccc1f1835e85cb 0x22461a6851885cf 0x119a449c0ab050d 0x188430f489586d2) (w 0x1886255872a8c3f 0x10bc44bc0ab0891 0x226e448871e9133 0x188625e84c30c41)))) (q (q (q (w 0x3aa31ac6350091 0x3ba44ec0ab02ee 0x5dc190489f82ee 0x112e055844a9143) (w 0xa52451c0a9050d 0xbdc06188a584ce 0x229e21185ca8187 0x11aa454c2190645)) (q (w 0x99c14b48ab817e 0x18f631e805e915b 0x189631283471001 0x188a400c1770645) (w 0x432d88af8d2a 0x13fc2bb85189163 0x1c7c1a687229167 0x1c4a45ac4850902))) (q (q (w 0xd3c28c48b78352 0x1fd22bfc4ff0afe 0x14b245cc433086a 0xcfc22e48bb8376) (w 0x22fe1768294917b 0x10e430f48c1817e 0x23161a585189187 0x14b20eec1dd063d)) (q (w 0x108c2e848c786d2 0x1524294872e9193 0x1f40f481f1036a 0x209439548cb8102) (w 0x1204391861709b2 0xbac17c87270e7e 0x99c14b8293017e 0x7ac38b8711036a)))))) (q (q (q (q (q (w 0x6a438982b3056e 0x67c27f808100fa 0x1cec39985f70bea 0x233446588b6919b) (w 0x1ccc27f819f0e76 0x232e2648604916f 0x2282466c5130bdd 0xbcc42248cf85e6)) (q (w 0x234e1eb84b291a3 0x12aa46ac57d0e65 0x13fc28d48d787ae 0x150443b872e91b3) (w 0x1ccc27f80810b32 0x13fc45b851a91b7 0x10bc22448dd8e66 0x2386264873e91bf))) (q (q (w 0xaaa46ac8d511b9 0x15f428d48dd8566 0x1f4159888e91c7 0x6442f748e58102) (w 0x23a625f84f091cf 0x10bc22348eb8846 0x153446d871e91db 0x23be1a6844691b7)) (q (w 0x11a2478c2570b99 0x5dc27948f3817e 0x78e12b81e291eb 0x204241dc1a91075) (w 0x204636c86a10a16 0x1a841c5835f075d 0x1f403286d9009e 0x10bc44a48f78106)))) (q (q (q (w 0x3c008851291f3 0x23f613385ea91f7 0x6fe27e81bf0a51 0x23fe027804b0975) (w 0xa12480c0d10211 0x108c27849038352 0x241e0dd8528920b 0x2ac144490989fa)) (q (w 0x243624285fe9217 0xdec2a384850765 0x1462487c08300fa 0x21a438b49118aea) (w 0x6a428e48698e36 0x24562b682e29227 0x17ba48bc1a91051 0xcfc22d491991f6))) (q (q (w 0x222606888889237 0x12c02784d90971 0x246e050891a923b 0x20fa48fc2670509) (w 0x1414293483f817a 0x248e15a81089243 0x249603f807d01a2 0xb72493c61b0bf1)) (q (w 0x1c6c13b84eb094a 0xba430482eb05e6 0x194030804d0096 0x24a648e873f097a) (w 0x1cfa495c8f50e21 0x12f4496c71710fe 0x1c4a48ec929123a 0x24c06d49299206))))) (q (q (q (q (w 0x24be03086d901ea 0x13b2498c4fd1175 0x24ce48e806500c2 0x166249ac59f0e65) (w 0x123c49545998102 0x167c46d492b8bf2 0x23fc25e873b1256 0x236e499891d0e4e)) (q (w 0x24cc46d86190e75 0x13c02584b891b7 0x24de1b488669257 0x15242a9872f0e3e) (w 0x11b2494c2671252 0xecc0818363017a 0x28438f87110916 0x13cc143842302ee))) (q (q (w 0x1f4133892909e2 0x1c9c25e808300fe 0x1cec46d8737123a 0x284143491d91fe) (w 0x122c15a810b1253 0x108c0bb871f0e22 0x1fc03e84f109e6 0x236c39b84bd04d2)) (q (w 0x247438b873b11fe 0x218425284b891b7 0x12c17488db0e36 0x1c5c499804f009a) (w 0x1fe42e048db923a 0x18c36c86a11022 0x161428c491d80ca 0x13402582e89267)))) (q (q (q (w 0x1fec16c84b29273 0x24742f7493b87a6 0x15dc28d491d8252 0x17bc49d87fe927b) (w 0x1b64350856d0ad2 0x1ffc2cd893a927f 0x134350893f05b6 0x24fe46d86d9009e)) (q (w 0x116c4a0c33f0a31 0x28427f88b71287 0x17bc1328287050a 0xb724a2c7330af2) (w 0x24fc4a285ed123a 0x186439b84b90976 0x13c02589390e76 0x24e61d6871e923b))) (q (q (w 0x24fe008812911a5 0x185a4a2c6111239 0x12fc47a491d923a 0x25260bb84f8928f) (w 0x18fc02f494b8846 0xa5440682928c7f 0x253e1798606929b 0x21a24a8c36308cd)) (q (w 0x21a617582f905e6 0x254e2be859d0e65 0x95c38882b70e25 0x2556190831f02ee) (w 0x154c4abc9170e25 0x256e14085ee92b3 0xecc1da83530715 0x20c03e86d900ca))))))) (q (q (q (q (q (q (w 0x108c1a6839292bb 0x25861a6844e92bf 0x13f44b1c5851121 0x1a8436c883892cb) (w 0x259e04e812a9073 0x24724b4c0610096 0x15c4171491d91b6 0x25b62c285ca92d7)) (q (w 0x25be008809911a5 0x20ea4b8c47f0fd5 0x25ce22d883b867e 0x1a8415980b70e26) (w 0x234a4bac72f0096 0x17fa4bbc7f90672 0xd6c408839b12ea 0x116c19888390bde))) (q (q (w 0x11d449280d7016e 0x13c25d84811042 0x1cec46d804b0d42 0x15c425949258e4e) (w 0x25d615c85fe8ae3 0x6c40ec839b03d6 0x17bc4b7850906b6 0x11dc008800f08ea)) (q (w 0x13c06d809308b6 0x13435086d900ca 0x20403e806300c2 0x25dc2f7496f88ee) (w 0x25144ac85f892ef 0x1ccc2be85c70e76 0xce4095872f070e 0x17bc4bb88110ff2)))) (q (q (q (w 0x194027896f0196 0x18402586a10db2 0x11dc47f847500c6 0x1cec49288db0e4e) (w 0xbe445247f99256 0xb5448e873f12b3 0x1b643ff83370966 0x11dc05e84750d42)) (q (w 0x24ac38b88db0e4e 0x247617688a48fff 0x2f43fc87ff0e36 0x1c5c39388db08ee) (w 0x120425d47f9924a 0x1cec393804b009e 0x6a441647f98ff2 0x20b6465873e8fff))) (q (q (w 0x1c44492c2571001 0x1c5c47282b50e26 0x251438d895505da 0x1cdc3fc85ff105a) (w 0x9dc2f748e591aa 0x239430c882c928b 0x20b646a87f90bf2 0x13fc472c1a90a35)) (q (w 0x1c4c39b89558aee 0x1ccc41685490a82 0x25be453871e905b 0x166a4bbc5af1059) (w 0x12cc4b4893b0b3a 0x24ee026804f07a6 0x25dc39f84c91259 0x236c2f7893b1072))))) (q (q (q (q (w 0x20b4284892b0ff2 0x20e613b82ae905b 0xe5c23580e909f1 0xda4211848f0e22) (w 0x23fc245871f0ff2 0x149a074c82d0e5e 0x1c7c1b480e90bca 0x1fe4416872f0916)) (q (w 0x13f449940e991fe 0x24e2495c33f11b7 0x20c03e836306d2 0x20b4433872e925b) (w 0x24e44a0892c9273 0x1cbc07484fd0b0a 0x1742074c7f9105a 0x6d429645d184ae))) (q (q (w 0x24e62a6895c925b 0x24e449dc8770e3d 0x1fe422f872f09fa 0x3a439b88ff105a) (w 0x24e626488f4905b 0x1c4446a859f0e7e 0x23fc3fc882d091e 0x237a074c0e90e6e)) (q (w 0xc2c15747f981ce 0x19043478650905b 0xa12320c05f018a 0x12400081a504d6) (w 0x188e34a86370c46 0x117231bc0e90e75 0x1e62328c023004e 0xf5a47fc7c50916)))) (q (q (q (w 0x1a4c31d49418666 0x13f427f87c88c77 0x44009895a92bb 0x25de384807292d3) (w 0x25e618984e30c2d 0x1dba4bdc48108b1 0x215a4bec26904ce 0x10c4477497f890a)) (q (w 0x8c013845a9303 0x217601b885c9307 0x22424c2c38f09e1 0x15e42e5498789fa) (w 0x17e24c5c4231313 0x5a418d498d8c32 0x5e40ae8476931f 0xe8c23c4991827e))) (q (q (w 0x3444c881091327 0x9241074991856a 0xc640368316932b 0x5940b48820862f) (w 0x265e0e882ae8633 0x165a4ccc1cb054d 0x1e9a2cac59500b6 0xf3c19e4597886e)) (q (w 0x266e2c285cc879f 0x267612881b503d1 0x11e24cfc5790f55 0x82c16d49a186e6) (w 0x10943f8805e9347 0x269612282e28fe3 0x269e02084910211 0x26a60ca819305b5)))))) (q (q (q (q (q (w 0x2e20c6c18d0361 0x18024d5c0950272 0xb6a4d6c5530922 0x22bc00049af8412) (w 0x99c05f8296915f 0x26ce21b84669363 0x17a4dac41509ed 0x164c02e463b8c76)) (q (w 0x58c16e45918b22 0x26e6020810a936f 0x15ca203c4070bc5 0x16c17449bb87a2) (w 0x26fe0a384bb137b 0x9824e0c2771331 0x9c17349c3843a 0x25061f1894085cf))) (q (q (w 0x6ba4d5c0231355 0x940d841af804a 0xd8601383608363 0xd7a1adc02706b5) (w 0xdc0eb435f804e 0x76601b81d883af 0x6ca0bcc07f02f1 0x20413041b3804a)) (q (w 0x2ee01180ba84c3 0x752071c03501c5 0xd406f41d5806e 0x38601a80e081bf) (w 0x36a06ec03501b9 0xe440940db806a 0x85610a881e9027 0x5f2022c0330089)))) (q (q (q (w 0xcc021417d80fe 0x5ee03f817a8087 0x2e2131c08104c5 0x8c05b40b98046) (w 0x10b6041842c816f 0x11a215c0830855 0x9c1ae40478066 0xe1e01c838686bb)) (q (w 0xe121c4c0390711 0xe41c543858072 0x207e013888c8717 0x21ba013c02706b1) (w 0x2044e143598072 0x63610f818c90df 0x109200cc019007d 0x143440b403f80f6))) (q (q (w 0xd4600f8350884b 0xdba1b8c03106e1 0xbc0e1436f8062 0x31601680c48387) (w 0x962057c01b015d 0xb4063425980f2 0x205e01c881c818f 0x265a40ec2b7134d)) (q (w 0xadc4d6488d84f2 0x27604e8918932f 0x20323f3c02f0fcd 0x189c000480d805a) (w 0x18a631480008c4f 0x2315c62b0001 0x18e402440018c5a 0x17e321805e8093))))) (q (q (q (q (w 0x1982220c68b0881 0x1a54324462d8d26 0x190e34a86628c73 0x192a324c6950cf9) (w 0x1a44313464b8d22 0x198634786888c4f 0x1a02314c68f0c51 0x1a3431546638d1a)) (q (w 0x17e346805e8c57 0x122000c6730001 0xd400a40498ce6 0x1ae0358014806b) (w 0x52339c6970029 0xcc00a40298052 0xde01b80148067 0x5201cc0390029))) (q (q (w 0x1a400a406780ce 0x19f636b801480d3 0x52340c6d90029 0x1ba400a46898df2) (w 0x1a3637080148d17 0x52347c6fd0029 0x1bb400a46918dba 0x1a5638080148d27)) (q (w 0x5234bc70d0029 0x1b9400a46d78e12 0x1b7637880148db3 0x52370c6f50029) (w 0x2403940158e0a 0x2e00580728013 0x1ca006c00d00e5 0xac00c40738d36)))) (q (q (q (w 0x84022401980ea 0x10e0108042808b 0x21ba023c021008d 0x940c64075847e) (w 0x8fe00b8672831b 0xca014c6990051 0x1a7c33e40338042 0x19f635086808ce7)) (q (w 0x1a22039c6a100e5 0x1abc34546818d7e 0x1a2e353868c8d13 0x1a42346c6c30d1d) (w 0x1acc349468f8d46 0x1a4e36386948d23 0x1b5a34ac6d30d2d 0x1aac36c46978d9e))) (q (q (w 0x1a8635b86dc8d37 0x5235fc6bb0dc1 0x69c41440158d96 0xbb40dd8292834f) (w 0xf4c19e46c784de 0x1b66176831e8daf 0x17fa36ec2691205 0x1b9624586e18a8e)) (q (w 0xa5a374c35b08ad 0x164095446588ca 0x1bc606b82a88ddb 0x1bd622d814508ad) (w 0x1be628785110029 0xeb2023c07d008d 0x59c06e46fd86ae 0x1c1628785ee8e03)))))))) (q (q (q (q (q (q (q (w 0x1c26035806709d9 0x1396274806f09c9 0x1714274c06d09d9 0xbfc304470d8826) (w 0x16142be87d090df 0x269e27f85189233 0x21fc3b749ad8d26 0x27162be85189387)) (q (w 0x269c3ea49c792ba 0x272e0b1812a9393 0x27244e6c57d0fa9 0x273e17986089393) (w 0x141429449c39386 0x274e207838a93a3 0x27563a985d10e81 0x1d1a4ebc17709e9))) (q (q (w 0x11e24ecc7531316 0x6724edc039006a 0x1dea4eec249049a 0x2fc23649df8afa) (w 0x278e17682c493c3 0x107431e49e58f1a 0xce423c49e78842 0x103c1d949e993b6)) (q (w 0x138c0064405880a 0xcc423c49eb89c2 0x9bc14949ed88b6 0x1ef425f87c693df) (w 0x130c26487b293e3 0x12fc3d249f193e2 0x13f43da49f38f4e 0x27de27e87a893eb)))) (q (q (q (w 0x19e24fcc34f088d 0xfec1b8c3710002 0x29c1b849fb8062 0xc422388df069a) (w 0xdc6281850109fa 0x27f627e850313f5 0x1a024ffc2b50bf5 0x1cac00680090016)) (q (w 0x1e2c2d7878c8e57 0x13da500c4fd09fe 0x17e2501c07b00ee 0x281e2458a058a8e) (w 0x1fd2504c2ed0f01 0xad42fe4a0b822a 0x17ea507c48f141b 0x18a43264a118a82))) (q (q (w 0x17b4154464d815e 0xc0c180863c9427 0x285e12b88c8942b 0xa5250cc4110709) (w 0x192c32b42ff85fe 0xc7a325c119015e 0x108c3ce465784ae 0x44c3f24a1b8fa2)) (q (w 0xa1250ec43f087a 0x3441544a1f834a 0x104c0b384ea9443 0x13c2511c971106a) (w 0x6dc3f24a25882a 0x34423b41b78372 0x227a514c483144f 0x12042fc489f807a))))) (q (q (q (q (w 0x28b621f86269457 0x28be25e80bd1041 0x187a518c9050eb9 0x1472519c433086a) (w 0x250251ac5e5088a 0x6a42904a378816 0x161c21085ca9473 0x3400480369477)) (q (w 0x28fe0568286947b 0x17aa520c17509e5 0x5c41904a43885e 0x291e2178468948b) (w 0x13d2524c4850769 0x13fc3db4a4b8842 0x46433381fc949b 0x199e2428a048233))) (q (q (w 0x1f4a527c87509e1 0xdec23c4a5189fe 0x9ec34a4a53890e 0x12245064a5584f2) (w 0x296621787bc94af 0xa5430480bd1085 0x10cc21a88ae9087 0x291a52ec89714b7)) (q (w 0x140c4114a5f8992 0xe561a683949047 0x1812527c4cd149d 0x151c30044d589aa) (w 0x29c2244a618922 0x12245134a63886a 0x299e36e876c94cb 0x29a621d808f08d1)))) (q (q (q (w 0x41a535c1a10fe9 0x29943d24a6d81a2 0x1d2a537c7730e92 0x1eea538c481091e) (w 0x29ce25e84c91452 0x11a253ac41909ed 0x1d5253bc0870876 0x1a5a539c77f14e6)) (q (w 0x2c3454a798016 0x55426387e294f7 0x299e4a78a6694fb 0x69a17fc26f05fd) (w 0xc043f14a7f8b1e 0x1dc27c43018606 0x9a4451430380f6 0x2a0e09c845c9503))) (q (q (w 0x2a1609c8095016d 0x782543c1cd054d 0x58c25841e18352 0x2a2e54284b09513) (w 0x17ba546c111093d 0x2a4613c8a8f8a22 0x12aa549c27b0bdd 0xe6c1ad4a899512)) (q (w 0x13f42f54a958662 0x13ec4a8853e952f 0x12143f549518bd6 0x34424489228fd7) (w 0x1b8624886e09247 0x119a069c0d30551 0x4fc0bc4a99885e 0x279e03d89e69537)))))) (q (q (q (q (q (w 0x1d7254ec43908cd 0x67c4054a9f8846 0x2a8627e87ce9017 0x2ba551c2ef0c79) (w 0x2a1422e4aa582ee 0xd6a554c4ad154f 0x27ba555c33307c6 0x1fe45234aad8376)) (q (w 0x2a1e13c8a868ff3 0x119a557c5410bfd 0xda4558c5270bca 0xc4016846a9567) (w 0x2ade1a688b2956b 0x1e603d80790b9d 0x1ee0c1821703f9 0x115a2e7c093016d))) (q (q (w 0x103c1ac4ab9867e 0xd255ec4791577 0x1fd255fc00b001a 0x14742c6858f0686) (w 0x28c2f3826b0a36 0x2b0614682850152 0x2b0e051826d050d 0x2b160e582b303d9)) (q (w 0xd9621c836508d5 0x2b1e14a823d052d 0x2b26285850d0d25 0x218a565c15f01b5) (w 0xe3c28c4acd847a 0xe3e27e85850b96 0xffc19384c906dd 0x1e431786790a32)))) (q (q (q (w 0x2b340aa84fd0b0a 0xffc1c780310c0e 0xdbe27e85270c0a 0x17aa1c7c1a30fe5) (w 0xd4233cc50304d6 0xc2c16d47f387b6 0x2b462f38284959f 0x2ae428c4ad38a36)) (q (w 0x2b560d48ad29573 0x62611c818903f5 0x8e616e822105c5 0x278256bc0bf0ead) (w 0xcc41c54ad9898e 0x2b7609084b095b7 0x1f9256fc431112d 0x23623f2c36b06da))) (q (q (w 0x5740bc48d98356 0x2b8e240898295c3 0x12b2572c40b0961 0x2b9e0bc815715c2) (w 0x52574c42f11e5 0x16bc3494aeb8b0a 0x1b4c27e84ff0d86 0x10bc13288810bd6)) (q (w 0x1aec35586510d6e 0x2bb60018005000e 0x2b41a783470fe9 0x2bc6481868a95df) (w 0x1c00280030a9e 0x2bc615b8af095e7 0x124457ac5530bfd 0x1b741a686a70d22))))) (q (q (q (q (w 0x111c44b86a3056a 0x1400180070d6e 0x10bc57682770d5e 0x194635d86510d6e) (w 0xf5c03981610965 0x167c30b85ad0b56 0x1a3a353c00700aa 0xc002848f11ea)) (q (w 0x15425d8983000e 0x1a9a576c65100a2 0x252c00a46a78c32 0x132436986a715ef) (w 0x1acc3478aed097a 0x12ec4c1848b091e 0x1402a80030972 0x194435d8051000e))) (q (q (w 0x41c0ac817880ab 0x95c36c46518216 0x2bb613282868d4f 0x1a8c2448af10bfd) (w 0x140018aed0156 0x2b8c35b8265000e 0x845364af180aa 0x2ac4b04a6d8046)) (q (w 0x1adc4b2868c95f3 0xc00a805515c6 0x1a2a57dc007000a 0x161457d85491472) (w 0x140018af3002a 0xd345788265000e 0x15602a8ae30d6e 0x245a579cad50d15)))) (q (q (q (w 0x2bf600a8afb8b0a 0x153457fc68b0d1a 0x15434885530a8e 0x1c002800315e2) (w 0x2bc615b85fc80ab 0x6a41444b018912 0x1404281861e9607 0x41c0678178960b)) (q (w 0x14401180210216 0x8c0108650960f 0x58c16f4b0980a2 0x15434b4b0b82d2) (w 0x15600380050006 0x1732586c2f90525 0x5d41904b0f84a6 0x2c4e24384769623))) (q (q (w 0x4ce190813311bd 0xf02522c2f11489 0x6ec4d84b158652 0x2c0e0558b029363) (w 0x278258bc54f0571 0x22bc53e87e306ce 0xa1414b83650302 0x1a7c34c80171586)) (q (w 0x1aec35980bf04ce 0xbd44c18ae30916 0x1a8435588a105ee 0x1c00280031126) (w 0xc34b86ab04ce 0x23ca1b3c007000a 0xba416e4b19897e 0x2c761a386269637))))))) (q (q (q (q (q (q (w 0x1a2258fc5490bfd 0xa540b282ed05ba 0xc05e80e302be 0x99c02a8007000a) (w 0x83a590c6ab08be 0x2c8e12480730b6a 0x40a592c2ed0641 0x6945354b2782da)) (q (w 0x82418682e29653 0x2cb6127831c9657 0xbb43448b2305b5 0x1c002800305d6) (w 0x2c8e355805500a6 0x99c14281dd0521 0x1400182b70d16 0xd9c35186ab000e))) (q (q (w 0x2c1c08180bd0d2e 0x8400380050006 0xa461b386a30046 0xa44583c4890d2d) (w 0x1400182e91646 0xd9c3518053000e 0x40a148c05102f2 0x1400180bd160e)) (q (w 0x1a8c0118021000e 0xffc2934b2386ce 0x2cc610482e2965f 0x1440bc8b231149) (w 0x1aac14886d305f2 0x14457084768523 0x33c01080230206 0xa4614883670d46)))) (q (q (q (w 0xa42591c59f0c39 0x1c0028003160e 0x1fd2148c3670d46 0xb0c1a48341042e) (w 0x4cc476882f0316 0x1a7c34c80170bd6 0x27bc14a80c1085e 0x1acc35582ed04ce)) (q (w 0xa4435d86cf0922 0x2c92060c3670d46 0x30445280bd164e 0xd9c35180230042) (w 0x1a82060c6ab05da 0x1c00280c11306 0x123c34b41338006 0xc06086a10266))) (q (q (w 0xd9c3518007000a 0x185c2d2861c8183 0x62e0ab8b1a8267 0x14c02882e91641) (w 0x1c0028696960f 0x56c0c54b1b8006 0x154029805102f2 0xa4458386ba80a7)) (q (w 0xa4613389028317 0x62c08082b70d16 0x1a8c35580230042 0x1a2458d805306ce) (w 0xc00380050182 0x306218844880a7 0x1b2c25e86190c2d 0x62e30c885a8203))))) (q (q (q (q (w 0xa9c15780d1057d 0xaba1b3c05300aa 0x6d415746ab83ae 0x2c8612681d6960f) (w 0x185a125c24b03ad 0x104c2554b278bb2 0x2b162a48ac49667 0x960298021004a)) (q (w 0x29b6029848914d9 0x8c010848f0ca1 0x12fc234402180a2 0x13443044023886e) (w 0xbac2118100966b 0x5dc45084f309f2 0x1a3c4c1848b0d66 0xc0028b1b0042))) (q (q (w 0x24e43694101800e 0x8435d868f0202 0x140018b1b15c6 0x17a444b4021800e) (w 0x24e634781019126 0x228259bc547075d 0x2f40754b3985d6 0x2ac0bb8b390552)) (q (w 0x14c01086b700aa 0x2ce61a688ec81d7 0x2c2424886bb0d66 0x1adc07586a314da) (w 0x9457940218042 0xc0108696804b 0x1a3a010c007000a 0xc05e80d1113a)))) (q (q (q (w 0x3ae0298007000a 0x1ca351c1b503d9 0x1ce0298309060e 0x29b61a185010a39) (w 0xaba579c36f0029 0x3643554b0981b2 0x14c02a800500da 0x26964d281d69677)) (q (w 0x148c02a800506ce 0x1adc055828c86cf 0xd9c15a8ae30d1e 0x1a2c01080530352) (w 0x4b400380050006 0xc02885231676 0xc2c42286d280a3 0x1a04029805105d6))) (q (q (w 0x1460018007000a 0x1441b3c6dd0d5d 0x1c00280030d16 0xc1b3868a80a3) (w 0x14a21b3c007000a 0x2b8c35b80eb160e 0x14c27e8055057e 0x11f4243838681d7)) (q (w 0x14c00380d1144e 0x1a06291802101d6 0x75c15780d101d5 0x8402a868100e2) (w 0x15602980050a46 0x154151885908f9 0x15602984fd0042 0x14c07582b50d2d)))))) (q (q (q (q (q (w 0x1c00280030042 0x14402a84d700e6 0x5c560405186ce 0xad4347869f0d32) (w 0xc00280530042 0x6a424586b3000e 0x1a2c3508b1b1306 0x226400380050006)) (q (w 0x14c01082b50d1e 0x1aec0038003000a 0x14001869700a2 0xe1c23e4017800e) (w 0x15626d847680a3 0xda421b84bf08cd 0x5c159869680e7 0x14c00380050006))) (q (q (w 0x167434940178042 0xc2c2857d0d96 0x1b3a010c007000a 0x1c0028003004a) (w 0xe00b86c30042 0xa22002c15f01b9 0x1a22003c1a304d6 0x99c134869b105a)) (q (w 0xc01b803504ca 0x860dc8528802f 0x1f8c0ef821b0ff9 0x69c5354025836e) (w 0xffc23440539052 0x8401240eb88d6 0x8627e8b2900a6 0x961a78347071d)))) (q (q (q (w 0x17aa029c4c909e1 0x12044ed41a78a0a 0x123408141df8006 0x117424680b68437) (w 0xfbc1ad428988ae 0x11ae0a180b686cf 0x1a060a3813d05bd 0x3c452e86330031)) (q (w 0x1e0558177000e 0x172078c6d50d3a 0xc2c8405d8006 0x18ce00189e88b23) (w 0x276a01cc0030071 0xc01b46998006 0x1ae001806a806f 0x19a01ac0030069))) (q (q (w 0xc38440678006 0x1a600180688d3b 0x2afa34fc0031479 0xc9c54e40038006) (w 0x1ace12a863c8d5f 0x1f40f585f703d1 0xe9401346b78102 0x1ed45568786804f)) (q (w 0x185c38082ae8d77 0x1b2e1338a968d87 0x2c00680090d1d 0x2b9425646cf8e22) (w 0x7c00e85208da7 0x24006869a803f 0x2312290c7170016 0x2b4428e46d58b1a))))) (q (q (q (q (w 0x211621e8a2c8e13 0x23161f8814700b9 0x1a6a4c1c48108ad 0x15ca4edc27d04fe) (w 0x92c15449e98416 0x17a4232424b8556 0x28b62bb855e88cb 0x153c51ec2b30bf5)) (q (w 0xecc56d83b494bb 0x42404980e294d7 0x26c2f74a9d8216 0xd9e19a8366955b) (w 0x23962c284fb11c9 0x115c55fc33506b5 0x1c4413388930e46 0xacc15b85530e2e))) (q (q (w 0x3a402788e50e26 0x24d2472c5fd0bf2 0x13ec44889358afa 0x1c7c55f84570e46) (w 0x13c47287370a9a 0x244a472c5f901d2 0x2afc22b8723069a 0x153c2a687130e3e)) (q (w 0x17e407484fb009e 0x1cbc502896e9227 0x244c39b858506de 0x12c2472c8e50e7e) (w 0x26433e49138252 0x1cac1eb84ad0a22 0x11dc26186210672 0x12f4264872708ea)))) (q (q (q (w 0x18c0308065009e 0x2b4619a835e92df 0x154c29989570e5d 0x20c03e83b5075a) (w 0x1614027844315a2 0x1c7c27d889092af 0x18124abc58512ae 0x1cdc30c873f12de)) (q (w 0x255e47280e912ae 0xba40bb88690641 0x12c04a80b10e22 0x14442e34869809a) (w 0x18c03288690cfa 0x239430c873f08b2 0x255c3918457066a 0x21a440845c781d2))) (q (q (w 0x255c39184590b8e 0x239430c873f01d2 0xcfc27d89328b8f 0x1c8c22b85c70e6e) (w 0x1c4a2e3c0e912ae 0x122c47b855315f6 0x1ada33ec72f0b8e 0x161448b8713125a)) (q (w 0x6c433e871f06d2 0x13ec02685110a1e 0x19f6393872f0b8e 0x204639988b71279) (w 0x21a62fa85f103e1 0x120438f89650e45 0x142433e872f090a 0x19f62e384fb1022))))))))) (q (q (q (q (q (q (q (q (w 0x204647b8339075d 0x142439988b711c5 0x224245bc5c709f6 0x13ec39988e58afa) (w 0x1cfc31088f491ef 0x1cdc074859f0ad6 0x122438888f70cfa 0x238423346218b8e)) (q (w 0x235421783690b3e 0x1cdc2e386210e4e 0x188645b872f0cfa 0x1c7c242854d1021) (w 0x13c3918ad10c42 0x1cdc2e3808300fa 0x1c9a310c8b70cfa 0x1884240848b1276))) (q (q (w 0x171c27d88b70e5e 0x188609482e08b8f 0xe2a2e3c5c70e75 0x264256467d8672) (w 0x22de19c83869023 0xc8a470c00f0171 0xf4c25548f784ae 0xfe61fc85ca925b)) (q (w 0x162e2c582550b99 0x17fa359c2530d65 0x24c05c493b856a 0x1f4025810b0212) (w 0xd24223407f80fe 0x24f613382868693 0x17ba4abc5c71289 0x1c9c4bd80b7012e)))) (q (q (q (w 0x99c15b8711100a 0x12c24585530bfe 0x3a438b82f90b8e 0x15240ec81e8812f) (w 0x11e449785ff0362 0x25ec1ad80130662 0x13402789830902 0x3a4040807d00c6)) (q (w 0x1344408726809b 0x1c5a026c717012e 0x3c204bc7271102 0x204406d40f183b6) (w 0xd341c9836308fa 0x3a403080f10846 0x12f4261872b01ca 0x18c030806510fe))) (q (q (w 0x25c02687230e2e 0xadc244807e80c3 0x13404b80610e22 0x1862418476809b) (w 0x1c42026c04d0e75 0x7bc0cf82b71216 0x99c42881b503d6 0x7ba032c08100fa)) (q (w 0x20140da8711056e 0x20403e826710a2 0x7ac405897a812f 0x25c0da87230e4e) (w 0x1f4133885100ca 0xe1a032c0e90102 0x130c43f4097866e 0x153c17c806481e3))))) (q (q (q (q (w 0x1c5c02687370e76 0x19616c85ee809b 0x1c5c02682910e25 0x16144a98736809b) (w 0x1364ab804c8727 0x1c6a38bc1b30339 0x13630382f3009a 0x133c38dc2fd0c11)) (q (w 0x20462668a749017 0x2aba485c4c91531 0x2264391492f891e 0x255e0bb887292a7) (w 0x1ba24b7c011016d 0x99c40246e98022 0x2b36566860694eb 0x70a571c8b30e65))) (q (q (w 0x60428d48b19162 0x169439f41818a06 0x235422b4ae5809a 0x108c1c985ca91ab) (w 0x1cda1c9cae50e6e 0xed419f85a515c6 0x151c245808300fa 0x13439f83930e3e)) (q (w 0x1cec026873f0b5e 0x1cec487872712a6 0x17ba1c9c3930e3e 0x18c0ec890f832a) (w 0x2da031c3930b8e 0xd3439184590dd2 0x7ac35b85530e3e 0x20403e804b009e)))) (q (q (q (w 0x13e15980628097 0x22d438f88c70e4d 0x13c2fd85fd0aa6 0x245c389804b036a) (w 0x213c0cf80e501d2 0x1cbc27e85850a32 0x21a2025c73b0726 0xed2027c08100fa)) (q (w 0x1c8c448871f0aa6 0x6a4389804f08ae 0x1f4025861d01d2 0x213c0cf85c90106) (w 0x13f42c28519067e 0x1662025c3930e5e 0x13e026873f0b3e 0x24d4027854d1135))) (q (q (w 0x13439f873b0c32 0x1cdc1c9872f09fa 0x2352027c7230096 0x1cbc27e8519067e) (w 0x1ccc2be804f0726 0x8dc12c404f8c6e 0x13a031c3210646 0x1cfc02587370b3e)) (q (w 0xdb456c404b809a 0x161449a8736809f 0xa9a026c04d0e7e 0x2ce438f407d838a) (w 0x122424887230e4e 0x1cec0258711091e 0x20e56a87128103 0x12c388807f056e)))))) (q (q (q (q (q (w 0x1fe39d8081009a 0x2ae21c9c2671251 0x17fc2a4872f09fa 0x3a40258711056e) (w 0x1cec03f8081009a 0x23ca025c04d0106 0xe143f0404d88ca 0x20600780b680ff)) (q (w 0x20e13b830b054d 0x2172074c00b0d3d 0x26400244658096 0x16664778770800b) (w 0x2c004800d0d19 0x100c1da45c78096 0x142456444038762 0x1a7e04c8aca8c6f))) (q (q (w 0x2b3a04bc409012d 0xca43f946b784ee 0x1c4628889e88dd3 0x27ea389c32f13f9) (w 0x13fc516432d865a 0x1c8e13488928e3f 0x299a0dbc02f036d 0xc43f247278c06)) (q (w 0x7600e80248e5f 0x962de80710b7d 0x16f6025813900b9 0x23622dfc27b0de1) (w 0x15744e345818b02 0xdc621783708de3 0x3a2399cad50ec9 0x224c3a540e98096)))) (q (q (q (w 0x1cee06c84768e6f 0x1d8239fc24d01d1 0x1d023f0c7b915f6 0x59440947e59126) (w 0xecc1f4835e8fe7 0x1cbc233485d8762 0x224612785c090d3 0xacc171819303ad)) (q (w 0x22d60a182e89137 0x5ec09f8041020d 0x724153417b82f2 0x23560678476918f) (w 0x12ac09e83ed0975 0x10b246cc2e70966 0x12ea200c40107c2 0x12cc255813d07d6))) (q (q (w 0x68c3fb49358802 0x261c3cf49538866 0x1ea446d87ac938f 0x27ee080874e93d3) (w 0x1ea24fec4fd0a31 0x240014a2d93f6 0xbb44504ac98096 0x12c3f986169597)) (q (w 0x2b6604c812a959f 0x12ea571c5850f1d 0x4f40954ae580ae 0xc52583c4b30956) (w 0x6a43ad4b1b82ca 0x1d6c57d878a9677 0xf941eb4b3d8f1e 0x2d0613785ea967f))))) (q (q (q (q (w 0x29454684ef0269 0x22bc10a83c1022a 0x1f8c321864914b6 0x85c20e823313ce) (w 0x172c2e683470306 0x13fc499857f0a36 0x29640d88150afa 0x13ca10bc485012d)) (q (w 0x2234033457f8ff2 0x17944774b43824a 0x26e25a2c34d1266 0x59404f49b9856e) (w 0x2d2606a8066968f 0x2d2e31a8b0f0c75 0x8ba5a6c37708e9 0x57c56c4b4f833e))) (q (q (w 0x2d4600880dc95b3 0x193a5a9c0d7055d 0x3434446398c72 0x2d56025800b0012) (w 0x8362b982490419 0x7525abc4b50961 0x7562f6853f049a 0x36a4dbc169136d)) (q (w 0x4f456c4b598126 0x12cc41e84ab16b7 0x1fcc29f4b5d881a 0x29ea3f9c04b0556) (w 0x36a53dc04b001a 0x2d7e23a847d090e 0xebc1d584910085 0x1f625b0c04b0a8e)))) (q (q (q (w 0xfc422e4b6385f2 0x1cfc1574b6587de 0x2da62be898696cf 0x12c26e84df12ed) (w 0x12c0068a7892ef 0x2dae1588a2094f3 0x238a5b6c2290361 0x120c22d48e389fe)) (q (w 0x12dc25a805c96df 0xac44804b718096 0x176025805c9203 0x112409c04b1025) (w 0x12c02140458096 0x205e02588168087 0x26422c8c04b0b21 0x12c4f549918096))) (q (q (w 0x36025800c93d7 0x2a004c04b0011 0x12c001400b8096 0x12e02588c48007) (w 0x23162d085a30011 0x15825b9c1ff05b5 0xc725bac4ff0afa 0xeec31e4b7783a2)) (q (w 0x81e103800a8777 0x263250cca190a7d 0x17fa5bcc48b0a9a 0x2dee2a9848b0566) (w 0x10a5bec48108e9 0x25325bfc2b50566 0x172283c5eb0a0e 0x12b425581210796))))))) (q (q (q (q (q (q (w 0x50c1f7805c929b 0xaaa5c0c97b1306 0x16ac5644b838396 0x63c0f54b858b5a) (w 0x16ec5644b87832a 0xc441534b898b72 0x142c01a4b8b83a6 0x88c1304b8d8a1a)) (q (w 0xa5c7c1ef03da 0x185a001c5ad0b56 0x18c400c4b918c3a 0x2400586be8033) (w 0xf4c1064631801a 0x36429e847c9727 0x16a45644b9589c6 0x35c23e4b978b4e))) (q (q (w 0x2e6e127800a9733 0x1a525cec41302d2 0x93c5cfc009001a 0x14fa5d0c1690826) (w 0x2e745d04ba38e7e 0x2c261898b08973b 0xe25d0c0d91711 0x3341564ba58702)) (q (w 0x1f725d4c313174f 0x115a5d5c54b06ea 0xab207bc45d01ee 0x2ebe4f58bad8392) (w 0x2ec60688a290562 0x2ece22d86f5016d 0x2ed618883130019 0x19a5a6c47f1699)))) (q (q (q (w 0x74c5a94bb784f2 0x83a5dcc27b0012 0x9dc17189b70442 0x32415f422182c6) (w 0x1434285869a857f 0x282e0888a0a9777 0x17aa182c6710609 0x10c43d9427584ea)) (q (w 0x2b22338c8ed088e 0x12c25dec5a10b46 0x111a5dfc6d31282 0x20ac531844f12a6) (w 0x2e7e0058b9e92a7 0x2f060b2815f05c5 0xb825e1c00914f1 0x1f5a5e2c1210286))) (q (q (w 0x29d43dd4bc79336 0x40c5e4c77f0eaa 0x137420684aa9797 0x1df44c5877a979b) (w 0xb9c2554bcf8ee2 0x2f4e30489c897a3 0x2f4a5eac50d0bdd 0x1c4425584bd05d6)) (q (w 0x2f665e6833f17af 0x2f1a5edc4c90f75 0x155c0d6822f04a2 0x48402e827d17aa) (w 0xb5c1658bd9078a 0x23b43d84bc78da6 0x9f42f74bd98f7a 0x1f2c1b4879e97bb))))) (q (q (q (q (w 0x1c4131822e97bf 0x1f6426487b897c3 0x1db457d87ce97c7 0x2f9e26487b497cb) (w 0x2f8c5f28be986de 0x154c4738be097d7 0x12ac1e2835b00ba 0xb2c09082d70026)) (q (w 0x239e13e8bc70da6 0x1f443dc8bdf1241 0x18144e44bc78f96 0x12f4205871117c3) (w 0x239e5e6833f11ce 0x2cca5e6c6f10fa5 0x2a745424bed85ce 0xc2c0bc84590576))) (q (q (w 0xe941d4855108ea 0x1fbc1e2840906b6 0x484037801309ba 0x181c3ed4bef8da6) (w 0x2fbc5f9c2eb17e3 0x18225f6c8e717da 0x1f6c25e8bef85d6 0x1bc40d4876697eb)) (q (w 0x2f5a5fbc95d0a3a 0x15341ad83e30fde 0x239c009833f17da 0xc6c26e84ae91cf) (w 0xd7c17380590256 0x1c40378013001e 0xe6c23a4bd791ce 0x10bc3dc4bed874a)))) (q (q (q (w 0x22843a94bf98f5a 0x2ff6450874e97f7 0x41c084813f0171 0x2ffe32b87648173) (w 0xb12600c01306b5 0xe9422c4c0384d2 0x4ac09c8c01180b 0x137425586d3078a)) (q (w 0x2f5c473806f001e 0x3006533879097af 0x1e3a603c1390255 0x299c3c9878b06de) (w 0x1bc038831a9813 0x2a473c8e717ae 0x12ba5ebc3130622 0x266a257c16902c2))) (q (q (w 0x1db43ec8c0b84ae 0xc34187800a981b 0x3046102819c981f 0x17f2609cc0506b5) (w 0x5842564c158c36 0x26c43dc4c1782d2 0x1f2c3b4877d0ea6 0x239c60b8b9a9363)) (q (w 0x2e6e13e8bd491cf 0x1db43e789cd122d 0x306e19f8bd29833 0x307e25e8c1d85d6) (w 0xe6e1cd833106b9 0x261a610c36f0fad 0x1ec43d187cf139a 0x309648c85189847)))))) (q (q (q (q (q (w 0x17ba613c95d067e 0x2546034c29866a 0x1e8c55b87d8980f 0x1e12615c7b10faa) (w 0x1bb41af4c2d94ce 0x1fbc258800d0012 0xb9c257831b05ce 0x22943bf46ed849e)) (q (w 0x30a66148068985f 0x239c258812905aa 0x2742618c6ed05ce 0x15f44d64c338376) (w 0x3400489ad8d26 0xb9c257833f0fde 0x30d616a85ee895f 0x306a61bc0090029))) (q (q (w 0x12bc5e88c1b897a 0x12be61888e705d6 0x8ba5e8c6990d39 0xb941174c31835e) (w 0xf8c1998c129873 0x2efc0b08c070956 0x2b543ad44af895e 0x24644ae85189827)) (q (w 0x12be30a84ae9877 0x12aa61ec3310709 0xc6c60d80711282 0x12be2578c1705d6) (w 0x35c61fc37d0071 0x3400486989883 0x1aa622c4d71887 0x307a623c9410666)))) (q (q (q (w 0x13fc4e24c1f8616 0x1fbc00689ac938b 0x30a418e49ad861a 0x305c19f8c1f135a) (w 0x4a462384ab05aa 0x12be25788e7177e 0x1e1a473c0710629 0x1aec3b049ad8e4e)) (q (w 0x310423a46bb8eea 0x122434f4c1f88ee 0x1f62614c47d08ea 0x31063ea87a31316) (w 0x3126004840b1225 0x312e4038c470955 0x30863ed8c210f99 0x12b45558c071809))) (q (q (w 0x1bb460b86150956 0x1bb61278c170636 0x1712602c0090d2d 0x17ba626c54d0a8e) (w 0xb542558c4f8ad6 0x12be25786ed095a 0x1a2a376cbe50fb1 0x18542574be595f6)) (q (w 0xbac3068b9c98a3 0x12be62884af097a 0x2e7609e81610255 0x314e0088c518966) (w 0x256a62ac2e7103e 0x4c00884dd176a 0x11e415285ee98af 0xc5c0b4807109da))))) (q (q (q (q (w 0x12cc62b81690636 0xd8400883a5173a 0xb9c1cd881f15a2 0x1f5a152c4af07da) (w 0x9ec34b4b9d9266 0x12ca62bc5ef04f2 0x316603781611282 0x250462dc00918a1)) (q (w 0x23ec6284c5d98b2 0xc5462b85b9081a 0x9e413d806a98bf 0x66c0c88c3898c3) (w 0x98c63085ef0a26 0x15342a98547062a 0xd6c1278c5d18be 0x31642578b7107da))) (q (q (w 0xccc62842a5854a 0xa9625782a50022 0xa9261cc1030571 0x2b6425942a58c2a) (w 0x314c1ad4c5188f6 0x316418d4c539556 0xc6a62ec24f054a 0xa9460e4c5f849e)) (q (w 0x3142152cc5d097a 0xd8455584b708a2 0xe9423a4c1d87da 0x12bc1f68a95183a) (w 0xd7c419835a983b 0x135c127800d1592 0xfb454a8c1d02d2 0xfb46294c1d895e)))) (q (q (q (w 0x314e2cf82a498a3 0x315c2da856b18b5 0x5262bc3110626 0x242e38c5b91b6) (w 0x151c2da8bd718bb 0x315e189831118ae 0xc5458d815b1795 0x30e25e5c2eb049e)) (q (w 0xc5458d85fd02b6 0x2f2c2a9824f0c22 0x307419f8c5318ae 0xd4c22a83a9074a) (w 0x12bc1528c5118aa 0x19c13d809e9637 0x317c548816502c2 0x14444dd4317862e))) (q (q (w 0xc5a4ddc2010016 0x315422a83531636 0xa9615284af18a2 0xc6a18bc4130019) (w 0xa9412781690c2a 0x6760ce8068854b 0x5a426b824f0019 0x2f2e53387929637)) (q (w 0x9a60ec8cb0f0d 0x104c2e2402788a2 0xb4c164822e9873 0x1dec2bc877c8593) (w 0x31460b28ac885a7 0x11d2629c81f095d 0x42c5e44c5589b2 0x17ba5e4c5510576)))))))) (q (q (q (q (q (q (q (w 0xb2618682630592 0x301262bc95d1739 0x315c4dd8c058b6a 0x2f241648c618a96) (w 0xc3c185830d05d6 0x318e29885568593 0xbac1648bc918c2 0xc2c62a830f061a)) (q (w 0x318c5ee81ae8593 0x6b46028c5698c3 0xb245e48c610a96 0x2a541ad83a918aa) (w 0x9c1f682eb067e 0xc2c1868b7108aa 0xa9425b830f02f2 0x3152164c4af18a6))) (q (q (w 0x2c62243a99026 0x301613e81ae9793 0x2932164c2c917e5 0x1f6c5e98b9d0992) (w 0x2f4e0b48c58949b 0xd6a5f9c4d71591 0x24cc3ec4c538aa2 0xc3c2d5800c98af)) (q (w 0xb245fa8c59861a 0x15ca630c8d9054a 0x30d42594c638406 0xa941758c591836) (w 0x318c16483350666 0xa942578c6116e2 0x306e16483350666 0x2fd418684dd0019)))) (q (q (q (w 0x1f4c27f8b9c97eb 0x2f4c5fa88d8973b 0x325fac2a50592 0x11d261ac30d0b72) (w 0x5a418b4b1b9636 0x15cc12782d70966 0x293218bc3350666 0xd4c2aa8c351636)) (q (w 0xcfc60d8bf508a2 0x2f4c19884af05d6 0xb2615282c9062e 0x30ea2aac54d06b5) (w 0x155419f835b0a8e 0x293625783ed0592 0x11e258dc2d50965 0x31725f9cb7d17e6))) (q (q (w 0xc3418785b51376 0x26ec30386ec9377 0xd6c5b885530a8e 0xa94175833f06be) (w 0x12bc1f682c90aaa 0x104c58d42c9949a 0xccc127800d0bde 0xb2418b8bd3066a)) (q (w 0xcfc5e642a5854a 0x4aa18bc5a50593 0xbcc3c644af8012 0x1e441798bf09377) (w 0xd6c1f684aa949b 0x29343ed4b1b9556 0x1daa18bc317149b 0x269a5fac7910dba))))) (q (q (q (q (w 0xaba60dc77b13be 0x58c6034c3583a6 0x31760d4875898b3 0x31863db89bb10bd) (w 0x2c9a632c59f062d 0x31642584c67854a 0x144401a4c598956 0x31a623c85ef01ae)) (q (w 0xd2635cc651801 0xafe15782a7057e 0x12c454488c51395 0x154402c83e31636) (w 0xc5e18b8c6b18a6 0x231628882010ae5 0xc5c1f68c531801 0x24c34c431798ca))) (q (q (w 0xbe43b74c6588f2 0xc5c19f8b9c98d7 0x31be206894098db 0x31c63d6836f0f51) (w 0x832639c36f0ef9 0x16c2b98a89040e 0x16c440f835f05ce 0x16bc60042078a12)) (q (w 0xb9e63683170aae 0x1642d98163095d 0x2aac1ad8b1b16ae 0x81e2a585b1040e) (w 0x300618b82a51721 0x19a5dbc27b176d 0x1b42e24c75824a 0x81c6008c2098ef)))) (q (q (q (w 0x300618b8c6d05ce 0x31b463cc5b712ed 0x2bcc5cf4c019802 0x315a579c5c70016) (w 0x245794aa19542 0x1e2c437877895e7 0x81c6008c2098af 0x81e636831705ce)) (q (w 0xd2173c2490ae5 0xbb43b943178126 0x1e9444a87949803 0x22543bc4c6d8f52) (w 0xbb435d4c7b8ee2 0x1f8a35dc7870eea 0x8ec0fe46238c46 0x1d920fec2c7058a))) (q (q (w 0x24943af4c7d91ee 0x23cc3a74c7f8e92 0xaf40f44c818f6a 0x6742e242bd808a) (w 0xf44599419d8e7e 0x30764a78c1c9667 0x1f6a52cca590f61 0xbcc3c54c8397b6)) (q (w 0x28265048792990b 0x1e3a643c0990069 0x103c1c34c898e4e 0x3a456482ac9917) (w 0x323e1798782991b 0xe1a648c0cd1591 0x259a649cc550822 0x1e1a4b3c4b11512)))))) (q (q (q (q (q (w 0x325e3c28c9591da 0x1ee264ccafb0ebd 0x27a447687b511b6 0xe6c1d2854d18aa) (w 0xe6e103833f06ba 0x1e2c3c388790f19 0x16b425743a58f06 0x1645ab84df09ba)) (q (w 0x15342aa8b271556 0x326e36e876893d3 0x1b743b248db91b6 0xcfc59e88db193b) (w 0xa941cd855313d2 0x16dc04e48db840e 0x137c26e89cb095e 0xd6c58d805916ae))) (q (q (w 0xe6e1cd88db1556 0xfb44b385310bdd 0x151c555835b00b2 0x301a1cdc2070736) (w 0x31645df894100de 0x1df432b875891b7 0x154c2a38c0892cf 0xe6c103835d0a9a)) (q (w 0x27a657d876c86bb 0x302264fc1d3054d 0x328610385530736 0x1a4035806715e5) (w 0x316662c845895e7 0x3164240870d0955 0x2f1c5f48be09947 0xfb46514bc79392)))) (q (q (q (w 0xe6c6508aab06b6 0x13a25f4c20706ba 0x168404e44e980e2 0x12c454489cb09da) (w 0xfb462c84810956 0x15342aa8aab00b2 0x81c1ae839b17d2 0x1d6c5718ad486bb)) (q (w 0x15042a48a671397 0x81e1cd820706ba 0x2a1aec2e70b89 0xbe43bf4be99822) (w 0x1d7c48487729823 0x7345f44ca18f52 0x82c1714ca38016 0x329e0bb874e994b))) (q (q (w 0x170a5b1cb630ef9 0x1a4a654c06900d6 0x32ae00a868b12aa 0x32b63be89550eb1) (w 0x1a4a657c27d1951 0x2a459c0151166 0x9f42868be9039e 0x22ce19f88b2839f)) (q (w 0x81c5df81291736 0x244c5cd869697d3 0x81c5f485431556 0x32c613f85ee97d3) (w 0x2fa410385090d2e 0x32d648986969967 0x82c005812705c5 0x16c42d98cb304fa))))) (q (q (q (q (w 0x2fa610382a517d2 0x172659c2f90ef5 0x12ac25683e30242 0xb265f482c8996f) (w 0x1a5c28889dd0015 0x2776403880f0452 0xb6c60285db045d 0x2fa4152855713ba)) (q (w 0x12b409384ab07a2 0xb24103894d0406 0x49c2db8a788aaf 0x6742888af28bb7) (w 0x201c40782290bb6 0x1a5a0cec203024e 0x314c0ce82db04fa 0xf8c1e882030aae))) (q (q (w 0x201c25584ad129a 0xb245f48207054a 0x4a45958c48833b 0x32922abc4df04fe) (w 0xb442b945db84fa 0x9fc34b42d18962 0x9fc03485c493bb 0x12a44ee82dc9657)) (q (w 0x67410382a5196a 0x268e13e89a297d3 0xb2410382a517d2 0x27742b782e297d3) (w 0x25aa602c2d10952 0x32d44b5c5ed0952 0x12a42ed4c05980a 0x6746028c498e22)))) (q (q (q (w 0x2fa415282070592 0x150441d868c833b 0x2aac489854f0d16 0xb260ce82070a9a) (w 0x20ee15282071346 0xb742a3827f15e5 0x15ca5f4c4a91556 0x2bcc284806580ca)) (q (w 0x6745f489130962 0x20ec15282071346 0x2aac2a98be497d3 0x301616c857297cb) (w 0x1942f6856d05b5 0x1a3400a8be50962 0x6745f485af0aae 0x20ec15282071346))) (q (q (w 0x20ee6268aaa8adb 0x1a3c22c88930d41 0x17c42f98a9d016e 0x11f441d861715ce) (w 0x80c16d826504ee 0xcc03580390242 0x253401a806900ce 0x15b440384ab095a)) (q (w 0x67410382a51346 0x151c59585ee8adb 0x674205896b1556 0x20ee15282071892) (w 0x244c168850915e5 0xa941038c491076 0x155c62d868c85a3 0x15b419f82d10b5e))))))) (q (q (q (q (q (q (w 0xa941038c490592 0x12ac4078c4e8593 0xb26103856d0592 0x1a2c4a289090d35) (w 0x153c48985130d1a 0x66c2f742d18a82 0xb4413e82db0aaf 0x244c459456d946e)) (q (w 0x104c005469b946e 0x1a6c13e82db040a 0x81651b8a890ada 0x312c65b827d16e5) (w 0x67410382a5040a 0xb4434d42058592 0xcfc5f042d1946e 0x309a2b6c2c9097a))) (q (q (w 0x15b426e800b0b5a 0x2a240ce82d117aa 0xb2451b84b1059e 0x30ea168c207040a) (w 0x203c1f18bd50aaa 0x81416884ab1896 0x674103833f0592 0x2ccc173800c833b)) (q (w 0x27143e942059512 0xccc19a8205067e 0x2da43e642c9833a 0x1f4a168c7d30f42) (w 0x90411743e3934e 0x1eac44e87508adb 0x203e0d4875e8d37 0x273a41dc5451799)))) (q (q (q (w 0x2fda459c79117b6 0x324e2c5410a9e 0x2b9e26e8a378b5a 0xb24102833f1389) (w 0x27160ce8333066a 0x28de26e84df146d 0x28e64d38a390ecd 0x2f6e19f8b739232)) (q (w 0xcfc5ed85491875 0x271419a82050592 0x170a0cec19d0666 0x12045f942c98826) (w 0x26b25edc4db138b 0x324d6cbcb1196 0x2f425f2c4d709b6 0xb8a5f4c06912ee))) (q (q (w 0x2fa20ffc27d03fe 0x2dc40ff823904fe 0xfb41af84a5004e 0x9e0ce82a5040e) (w 0x12f45f4c6050fb5 0xb9c209800d09be 0x9c0ce84a3066a 0x31362be8ad4804f)) (q (w 0xcfc41d87d30ed6 0x9c19f8b9d004e 0x15b6122856c804f 0x137c41dc5bb0019) (w 0x329c2794c5389ba 0x1e6c363877098b7 0x26b2652c7830eba 0x153c2aa87fb0406))))) (q (q (q (q (w 0xfb42a6836116e2 0xcfc5fb819d004e 0x329e013854f0a82 0x136c5f982e717ed) (w 0xd842288a37194e 0x15042aa8a95157e 0xfb419f854d0a9e 0x1556013819d0946)) (q (w 0x7fc11c827f0d39 0x67425282a5040e 0x1c362aa870c8d3b 0x1f643d189570ead) (w 0x59c0ae8103183a 0x1fec209820309da 0x11542288555097a 0x9c3868549008e))) (q (q (w 0x6745b8869d06a6 0xb2627485550592 0xb241b085471871 0x9c0ce83ed09d2) (w 0x318c61342c98aaa 0x30ea34ec2390bda 0x1a741cd800d0b6e 0xa9425284a3067e)) (q (w 0x6745b884df09ba 0x2dca34ec5550592 0xcfc34e85490b5e 0x1a7616480270aaa) (w 0x151c00682e71875 0x1a74568836106be 0x67425183ed067e 0x137c26e80270aaa)))) (q (q (q (w 0x24143cb42c98592 0x25543d5435f8f72 0x1b743c7469d8ebe 0xb9c5f0470d8ed2) (w 0xcfc54a8abf17b6 0x136425184bd07da 0x28de0ce80270592 0x8e40ff827f17a1)) (q (w 0x2dc451b8353040e 0x67425282a508a2 0xd8251bc2c909b2 0x2f6e51b819d07da) (w 0x2b445f0c35d1875 0x135c51b8bdb0a8e 0xcfc2aa82c909b2 0x9c0ce84a307da))) (q (q (w 0xb262a38360804f 0x129c0ff89dd0471 0x311a1b0cb710ae6 0x12cc0ff823904fe) (w 0x27766418be88aab 0x28de01c803508f5 0xfb44ee8a9508e9 0x27760ce8451004e)) (q (w 0xf440ff8b2b0471 0x2bca568cc63094e 0x17b428882390252 0x319a568cb7115a2) (w 0x27745c889dd004e 0x26b24eec027054a 0x153c55f8b7118c6 0x6741f68a9516fa)))))) (q (q (q (q (q (w 0x27742a68aab004e 0x27742a7833f17ee 0x2b4410187fa9657 0x2fac3024ad196e2) (w 0x2b445e389c90aa6 0x2df459582a5067e 0x9c0ce83ed152a 0x1bc5f049c993ba)) (q (w 0xccc19a84b30256 0xcfc4e482070022 0x9c0ce8b2b096e 0x12cc0328c3a9393) (w 0x2b4619f8aab157e 0x7fc11c827f15fd 0x171c57d86f883ff 0x16dc2da806514f6))) (q (q (w 0x129c5fb81270252 0x2b441a9855303fe 0xa945938b71067e 0x9c0ce83ed1392) (w 0xb1c3c541ff93ba 0x87c0f481b510c6 0x1fec02281f3043a 0x1b40ab85c1020a)) (q (w 0x2b64095826500de 0x12cc2f78559021a 0x44199833506a6 0x2c9c2f981ff0736) (w 0x2dc44ee89c90c2e 0xa9422884b708aa 0x1e720ffc027033a 0x8764e8852f06d2)))) (q (q (q (w 0x1dd210fc4230f29 0x1d843da87b71866 0x14be1798a088737 0x23622b6c56d03ad) (w 0x7fe0ff86f9804e 0x1dfa1b0c20306c1 0x2afc4a287bb1102 0x114423a85430fb6)) (q (w 0x7fc0ce83ed152a 0x2e724e4c6f9004e 0x143434b49dd98c6 0x4a44e489dd066a) (w 0x6745b8833f0966 0x272637c81ff004e 0x8e42aa85ed06c1 0x2dc44e48333094e))) (q (q (w 0x67401382a50df2 0x210445987da86c3 0x4f456c80110256 0xfb454a83330966) (w 0x9c0ce8361040e 0x3409384b2840f 0x185c593861c86c3 0x81e1528027040e)) (q (w 0x150419f806516e5 0x2aac01384b30a92 0x6741f68547157e 0x26b2032c1ff040e) (w 0x19454a8b7d0a92 0x6741f682c9004e 0x2792253c1ff040e 0xab46128c1b09fe))))) (q (q (q (q (w 0x16bc30b85f30a72 0x9940328ad9094e 0xcfc25985ef021a 0x2afc5558541054a) (w 0x151c01382c9096e 0x6741f681ff040e 0x1f3449087d2804f 0x67611482e880cb)) (q (w 0x2b92103c6270cc9 0xf3400642a580b6 0x129e1e6806a8593 0x1422aac23916e1) (w 0x11f2028c00d1592 0x93c4d746f9812e 0x26b613b89da9167 0x12ea144cb710511))) (q (q (w 0x12cc5b8814707ca 0x4a4403823905ba 0x27261b9833c935f 0xf4c19e841106b9) (w 0x188613f862086bb 0x276e18483070015 0x277616a83cd0965 0x244a253c4a70fdd)) (q (w 0x2dc425649e587ae 0x2b9660887da95a3 0xb0a180c6490601 0x2dc45534aff84d2) (w 0xe7c23b4b2b95a2 0x4220439f88fa 0x32606480348883 0x22fc0a9808f0fcd)))) (q (q (q (w 0x172a5b9c26f1806 0x1f2a50dc7d11436 0xe25cec79b114e 0x2c525e3c0d706e6) (w 0x163428c4bdb87fa 0x24440ff4be1869e 0xbc29641ff867e 0x6e443149118062)) (q (w 0x1b5e28786d68373 0x29ea5f4c3f70a4d 0xf4c4e44a7b8012 0x2dc44a649c98a1e) (w 0xfc0b884f4929b 0x247c3bf4beb8fc6 0x9b4056862297e7 0x17ac14681b9068e))) (q (q (w 0x6e60d484fd0e12 0x1b340dc8a350519 0x6e60d487390e0e 0x6e2311c27f135d) (w 0x1dac5f084cd099e 0x1fda0dcc7af09fa 0x17ac146834704da 0x2f8427e87090cf2)) (q (w 0x1c1c36687bb085e 0x1fde3d784fd0e72 0x1a5c15f81291349 0x27244a2851117de) (w 0x2fcc3c882770fee 0x1f342ad86dd14fe 0x2215fc76b0352 0x212c17184db0412)))))))))) (q (q (q (q (q (w 0x1fde094827f135e 0x9c3e681b9057d 0xe7c06c8bbc8373 0x26962d18bc2857f) (w 0xafe15f84db09ae 0xc2418385a11785 0x49c11c8ad0946b 0x28d42d085a31786)) (q (w 0x31243554a3584ee 0x1684276816902ce 0x9dc15f8a3509d2 0x6e436e8bf30f22) (w 0x6e62ad876b0352 0x15f415fc9170f99 0x6e42adc76b0fa6 0x1a1e3438bea8373))) (q (q (w 0x6e42ba82bf0ed5 0x16842d183608373 0x2d1c00442bf87a6 0x8ba355c27f135e) (w 0x2e4a0d6c1ad0402 0x1a5a100c0130a1e 0x26be1018621035a 0x113c22380ad1171)) (q (w 0x261c2c789529173 0xd3427e8b4797c2 0x1ce438386cd1727 0x6e42a887a10f9a) (w 0x28545f84beb8f5e 0x6d403082bc942b 0x2f423188510f76 0x99c5728c2f0bd6)))) (q (q (q (w 0xafc4d7877f0452 0x25342c9825f146a 0x29ca030c4bd0aa2 0x1b3450a87ed1146) (w 0x84c13487390e0e 0x15443d086d5099a 0x1e443e684fd0372 0x17408e89a48453)) (q (w 0x2b4425583cb07a2 0x2fac030822916e2 0x1f3427e84bd0372 0x19a40c48b7480c3) (w 0xffc11e815500be 0xb0403289d10c0e 0x16043e687390e0e 0xc041e041898fa6))) (q (q (w 0x1942af860707fe 0x1e445e6834b0686 0x1843e9857d0312 0x1ce43e687a109fa) (w 0x6e42a884950e0e 0x1960e480e880c3 0x2782030c0610c09 0x9e403e418986d2)) (q (w 0x6e6264879680fb 0x32c2114cc8f0c0d 0x10bc3b9423d91f6 0xafe5df845c857b) (w 0xb72180c2690bd5 0x1843ed43c1848e 0x28cc13a861e80c3 0xdbc3dc42758c6a))))) (q (q (q (w 0x26961b787ac87ff 0xeb2030c0611841 0x22143b749af885a 0x123422b4a15929e) (w 0x28d6520801c9467 0x1162539ca85177d 0x29cc22b4beb950a 0x7428c4a7388b2)) (q (w 0x725f8c4fd1052 0x8d42e64bf3814e 0x32c01a423590c6 0x4a42b886209823) (w 0x143c1e982048ae3 0x2ce059845c840b 0x584259839f0df1 0x14460dc4d902ca))) (q (w 0x13642d58b270b5a 0x12bc00688d2984b 0x4c19d895a91a7 0x10bc1804c278022) (w 0x30ce3ca8797185f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(1,1148550406735061138),(2,117658147291287),(3,3136270773695704776708),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1148524568480202803),(12,213310087954441),(14,25692219484141622464217094),(15,884741),(16,140209296686012100231980354602061877264388),(17,6107619350),(18,139654084772070),(19,129758010237125),(20,106663500726279),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(31,12396716465226540220488),(33,11275534473),(34,13423018121),(35,13423149193),(36,15089778950057228369924),(37,130306960498860),(38,3468379738061331021849),(39,463918595677020185),(40,69521425950597087592038558),(41,8523538512),(42,986407080079646870),(46,13691617436),(47,14942214005766452543494),(48,1144050660432199899),(49,1369155862324903968),(50,927842139895029918),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,56630956449865),(58,16107577515),(60,925713),(61,1342130966160039973),(62,855785096552456355),(63,4706091024657542326584349174341795),(64,89620667891861),(65,1148520721666203814),(75,126457461932231),(78,128658296758419),(82,34156102390167510104195076),(87,10182981046451145187346),(89,990909029164490899),(91,85772108734610),(92,65289816507423682427240584),(93,116558702772373),(96,6107602964),(97,5838921759),(98,10256632915856673923090),(99,10256777031044749778962),(100,873798943896707223),(105,7010591510958326407315),(109,819742003801809042),(110,963857191877664914),(111,963870386017198226),(112,963870386419859607),(113,963870386419851410),(116,113261375971486),(117,47834259382294),(120,8523571255),(123,990909029164458135),(128,696345),(140,17614096474918247351157474233877225490),(153,1148554259925287102),(188,10805821596),(189,65289410679062857648423062),(190,10805805208),(192,7248076835),(196,3800452665382795665433),(197,1148554810352263384),(198,1400997),(206,12684927132),(211,58830784970802),(214,71335294173751263377039523),(215,11275640994),(216,11544076450),(217,11544101029),(219,2089281327771039405301756061679620),(220,963880279943667784),(223,6912663587),(225,10846928735012546469922),(231,8523323606392395554974),(234,70126220825223339737153698),(235,1035923583082487970),(236,1035927981531652258),(238,34087612244005),(239,9187446939738250166418),(240,2751774728),(241,62125158744072),(254,90068884536773368699174938),(255,1049465171712974946),(256,8707921669112951423148),(258,1062978719441445059),(259,11031450212346624000004),(262,71335294344902343740719266),(266,1342104578082299938),(267,9187514495933093601479),(269,64382716206256697879199880),(270,1053952270880399398),(271,954873079749312593),(272,579423343010606505986220114079),(276,109963646066760),(282,62129655570479),(284,855786745484386458),(286,128658297020563),(287,106663500726277),(293,69520023853916902279889046),(300,11216124826914795126824),(304,131953275027628),(305,131953275027624),(314,133404812422089648204784377411594734321668),(324,66196547842207636369146002),(328,450601),(338,14832795821),(350,954863182399823926),(351,8634067138824910356628),(356,986399931912011934),(360,1117021365885010005),(361,1080992565644075062),(370,1548474),(371,1062978719843958959),(383,69822948237334),(384,6577340475),(385,17),(386,122106156644342787438133278),(395,106663500767381),(396,1121514519010992287),(406,30830375736082308503060484),(420,46734747738185),(424,11953868503918762827842),(428,1035941177416278213),(429,112163609419970),(430,5152326321881675633144492010799299),(431,1080981571735634006),(432,67103463590368790980288686),(434,47833655304214),(435,130307363242181),(439,8523751527),(440,3652847186496551706628),(450,963883583378350274),(451,1035941177416278210),(452,1035945575865450695),(453,1035945575865442498),(455,188186834612586615306801168388),(457,1220663),(458,46734143701000),(461,8634112172070324731990),(463,1049460773398061206),(466,8634112172071532838970),(468,9408825884671951233182),(477,145655974592827369775372087065332959723524),(480,6936818042713390014618),(487,8670987641972017627331),(497,136355146203204),(508,62129655504975),(511,1080981566836760662),(512,16107839691),(513,8560262141533687939208),(514,8560293671679284551816),(515,9445818463007429746864),(530,1121523314097201315),(533,114912791199944),(534,131955422773452),(544,1825629815405912092242252031639556),(549,47834460618777),(562,113262516822174),(565,103914050592914),(587,3984978658963837640754),(595,9408830389920308936850),(599,7600896323567142273179),(618,8523538511),(626,139652943790294),(628,139652943757487),(643,17115575218412052342892240272688726020),(656,927841590474686518),(663,1144016572147818555),(682,66801232166983733471494298),(683,11946778787),(685,136355147202728),(694,584377218714082317750443999394),(696,71032767724088454567911571),(703,51682885672985),(704,876589),(709,925741),(712,132507057873052),(714,16108069098),(715,981901272838471763),(716,900819986737152054),(734,112161730027669),(735,968378385838825619),(739,1035941175671111782),(743,85772108750997),(744,62129655382057),(749,1058450378587398298),(783,14351864145614343290884),(784,986391685037899923),(785,999919526551707795),(786,118780098034396914232901636),(787,14647012050793696116740),(788,14794586003383372529668),(789,14942159955973048942596),(790,3186987),(791,15089787958356128956422),(792,963883581633183830),(793,8375794705192021311634),(794,14315015698961427202052),(795,127008827916394),(796,2285845),(797,14351918195407746891782),(798,1582216129875072045039775274549252),(799,14610172612439680614406),(800,1582161660512826952449269436645382),(801,3219755),(802,696325),(804,3219787),(805,222854595620511116751668420626),(806,1703885825068828578298268649308164),(808,7969822187946138304648),(809,3186971),(810,3219739),(811,7583809577),(814,3252519),(816,3285329),(817,3318091),(819,1153058409308414153),(824,119861129420868),(825,106663500726289),(828,671779),(829,2711877),(830,1035952723227951303),(832,995399983804268701),(835,7950981891612889526701341389488134),(836,873800593164091450),(837,873790697559441448),(838,1035934577795940454),(839,873787398353469464),(840,900826588974825544),(841,1053948976305422442),(842,1144020968852832382),(843,136352462291090),(844,972895730032459922),(845,1053958871238656022),(846,1053958872312455252),(847,100065961246871),(848,954869784503271508),(849,8560118005452407636007),(851,62126366842921),(853,549711573732233570169027461267),(855,51682885541955),(857,2292105426830165765949484571869188),(859,1148521271623344298),(861,8486466146493447602262),(863,963876983758012502),(865,5192928272639405108857964843958418),(867,56628808704041),(869,6912884791),(871,927837191354384408),(873,120960977592474),(874,6577299529),(875,1058466322244468931),(876,3959873584),(878,483369),(880,1121523314298650777),(882,1121523315104096440),(884,1459212463790161989),(886,1144046262183854206),(888,15435915332),(890,118761551593629),(892,8486502191234794717334),(894,65289853509026811628535944),(896,1004420374849577106),(898,15772180658),(900,557092),(902,131953878958192),(904,1062978718233223331),(905,3652793136153727483908),(907,68310876623829394643009699),(909,8523595807),(911,7584178250),(913,5704736793),(915,11275329595),(917,981897980142665818),(919,2089303612203088261587729672962052),(921,126455112368230),(923,963853888913055794),(925,999917878961954975),(927,13825794206),(1006,8560329690579088072873),(1007,972895730301067417),(1008,1080981569588224086),(1009,14462598659850004201478),(1010,756688305986617384),(1011,2089281327771555914135819929124868),(1012,8338914723447854104771),(1013,1121523315708190921),(1014,8523309111),(1015,1148538865957069002),(1016,2271830445472209030955562512285702),(1017,574474002033287802400930152614),(1018,1541626551262151142884897198227460),(1019,8670956121172135600275),(1020,423386199433158681),(1021,1062978719374139562),(1022,14499483139698522718212),(1023,3691323412),(1024,393241),(1025,15772475570),(1026,391847256133091353),(1027,999920078253678739),(1028,8154316667325106069658),(1029,1040415),(1030,2089303614319446410256819423412228),(1031,116559507521573),(1032,69824290562080),(1033,13356228766),(1034,876618),(1035,140203236319390),(1036,62129588420650),(1037,7584178218),(1038,9187383865151929393302),(1039,121510263562434),(1040,1121518367436087446),(1041,1769969080590188548),(1042,53882177364018),(1043,8670987649669941141674),(1044,7248601124),(1045,53881774612516),(1046,9408681751339450286230),(1047,483364),(1048,116554340130821),(1049,968391031363518614),(1050,1040449725718405270),(1051,409605),(1052,855786745819873430),(1053,1148544912398508190),(1054,1148538315932745878),(1055,118761684787223),(1056,986406529182982294),(1057,7969961783585560518706),(1058,14647124667723489001476),(1059,1153058408234655928),(1060,1121523864994226360),(1061,1058466323385409690),(1062,5839167493),(1063,7584145444),(1064,4161200166),(1065,8523276326),(1066,5),(1067,1153058409979510985),(1068,13355507810),(1069,1153058409979633880),(1070,70125667485961969869537416),(1071,8523538494),(1072,1148521271623344282),(1073,843814),(1074,6912786470),(1075,843846),(1076,17115717207659886632868228335751266308),(1077,843781),(1078,8080529691030267969683),(1079,69825297080375),(1080,136904835670021),(1081,62128715800608),(1082,8523489359),(1083,56631426211913),(1084,58830785011785),(1085,1157564758922961065),(1086,136905372803077),(1087,8523595831),(1088,8523538487),(1089,1121523864993988761),(1090,1040439),(1091,6789226075724801400982),(1092,968391031162069145),(1093,9372067505057135509588),(1094,1040435979809480854),(1095,70126220762173494508462216),(1096,1080992568866095295),(1097,5704663065),(1098,463922444504809545),(1099,5704925209),(1100,5839167513),(1101,41376886793488085464959554867162308762),(1102,5704458262),(1103,40134926082070),(1104,507929),(1105,3355680793),(1106,4161200150),(1107,7584186441),(1108,3020202016),(1109,391858252256043033),(1110,3691298838),(1111,14499438098204019703812),(1112,1338772745269375909803418336673796),(1113,1058449279075893423),(1114,12684984469),(1115,1035952722691031239),(1116,210472778778042695788045320196),(1117,463924642386993193),(1118,120960574455877),(1119,32439284416534),(1120,391845606865649689),(1121,117571246064808974679588868),(1122,1062978718233108643),(1123,7010591510958326538409),(1124,62129655324720),(1125,1040471),(1126,1053968769662468258),(1127,8523309081),(1128,8523571259),(1129,4746633558828223189341617905713308),(1130,999917878961758361),(1131,70730351792736862132076738),(1132,122060489261253),(1133,8634067138823836876949),(1134,9187302805307043135638),(1135,5839167508),(1136,116559172567189),(1137,876580),(1138,58830449451081),(1139,932350138709885086),(1140,6107619408),(1141,62128514588745),(1142,5839167556),(1143,5704925257),(1144,7584186409),(1145,423386199232012313),(1146,770073),(1147,7583637536),(1148,463922444504834121),(1149,128658297348243),(1150,6577340471),(1151,981904030073307208),(1152,65289927183393321821347976),(1153,409641),(1154,7584071753),(1155,56631425949737),(1156,6912663593),(1157,69824827531334),(1158,1121523864994128056),(1159,15167971491),(1160,6913015815),(1161,990912328102273171),(1162,8670992136225057816730),(1163,7248601129),(1164,16108044397),(1165,118761550553109),(1166,3959873558),(1167,450596),(1168,7181492294),(1169,9187446923243293974664),(1170,7583637529),(1171,1144051210657792216),(1172,1220658),(1173,13221372007),(1174,1058467972988494019),(1175,9187564043225441697945),(1176,56629546901545),(1177,7584104516),(1178,1080985971058180305),(1179,6912925769),(1180,873787398353469525),(1181,1121523865061089433),(1182,450580),(1183,70730351788226115544768659),(1184,128656686538949),(1185,972894627433381986),(1186,15168135351),(1187,6107619353),(1188,655385),(1189,7583899673),(1190,8670969634171584471212),(1191,1040443),(1192,70126220681059766974955570),(1193,1987886613936826319775244381896708),(1194,7584178217),(1195,62128715800601),(1196,8523276310),(1197,1017915782582255762),(1198,15705358435),(1199,62128111820870),(1200,5704851476),(1201,62128984334409),(1202,62129319878729),(1203,1080963977401843766),(1204,124257901691062),(1205,71032767728592055201939643),(1206,925776),(1207,107212853936277),(1208,1040453574143418569),(1209,972894627433340969),(1210,9187523502580377649304),(1211,1148554259388391598),(1212,1153061706769293471),(1213,1121517267924459668),(1214,12483739699),(1215,1153058409979502793),(1216,6107603017),(1217,1121517267924459716),(1218,51681946034245),(1219,59380540809289),(1220,7584178256),(1221,7584178249),(1222,1148554810352271576),(1223,1144036913717919918),(1224,616564567463073753324802220181),(1225,8597155634079153176713),(1226,128654404575394),(1227,1153058407294771353),(1228,8523251547150365376681),(1229,925744),(1230,6789163017631221293095),(1231,1053958868621434964),(1232,972895730502492310),(1233,1058450378654703779),(1234,1080980467325132884),(1235,7248633924),(1236,855787295844130979),(1237,14228349077),(1238,106665178718262),(1239,594276508452219125133540360328),(1240,72544035643022043967062128),(1241,51683154124870),(1242,14026522656),(1243,1004406083547447455),(1244,75263602169766953224446100),(1245,1053944575909773375),(1246,13758865564),(1247,14832795837),(1248,8523251548799699968169),(1249,102266796236894),(1250,75263712913305982071062686),(1251,8855337936885958631509),(1252,8670956121172873871555),(1253,131953878958138),(1254,139653681234029),(1255,8523595835),(1256,7181492262),(1257,1035950524204638402),(1258,8855193843688115142680),(1259,6308888601),(1260,1080973871933120536),(1261,927846539149631651),(1262,67103463594868542048526515),(1263,128655075156022),(1264,423386198426705945),(1265,32439284416538),(1266,579422437386238531228627591315),(1267,279798931323641768027426439172),(1268,1144006672785481831),(1269,1148540514955976878),(1270,7969961830873486770324),(1271,34088820334630),(1272,139652608213087),(1273,981902380738797652),(1274,126458199302230),(1275,126458065084500),(1276,5704925261),(1277,126454038577237),(1278,7248601156),(1279,1153058409375260825),(1280,140200215601210),(1281,770065),(1282,1153058409308422345),(1283,1153058409308397769),(1284,1144016572148334655),(1285,15121510078609214046209153087049875460),(1286,1153058408301519001),(1287,1153058408100192409),(1288,1153058409979633848),(1289,1022421581367271574),(1290,12483739775),(1291,62129655324713),(1292,70126220951341722899071142),(1293,1080992566852026474),(1294,15121652085187000624538223610226065412),(1295,3355811881),(1296,7932955736791659724953),(1297,9371986440819572383945),(1298,1712222),(1299,999917878961954969),(1300,999917329071923353),(1301,1153058409375523029),(1302,126458065518694),(1303,1121514519010205719),(1304,900812292034904104),(1305,990909029500354713),(1306,28412893018205032691138566),(1307,8191327264457073377426),(1308,128654135623748),(1309,925773),(1310,1153058409375260841),(1311,5704663069),(1312,770077),(1313,53881908928562),(1314,483359),(1315,51682885672982),(1316,75264192528649149941842056),(1317,62128715833376),(1318,17047683258),(1319,1040463),(1320,16644915299),(1321,1040449724912705686),(1322,1144020970262388862),(1323,1153058408234410137),(1324,1144031967324389459),(1325,14499523693536048365572),(1326,1153058409979240617),(1327,69824827531286),(1328,9445854489053589078169),(1329,696339),(1330,1121518367435841689),(1331,17047027771),(1332,51682885197843),(1333,574473699433001613256558190728),(1334,4899495972),(1335,75263823580189798806503448),(1336,1121515618521759768),(1337,8634067138825112166552),(1338,47832917008409),(1339,51682885148691),(1340,1117005968963780754),(1341,927837192025522216),(1342,118478235595455469220659206),(1343,6912581673),(1344,3959660569),(1345,990909029164490907),(1346,10403119253),(1347,855785096552505507),(1348,120960977551519),(1349,990912328101986453),(1350,423388398255300637),(1351,15772041379),(1352,15772082339),(1353,15168102547),(1354,128106796474565),(1355,6912884786),(1356,51682885673030),(1357,10805821589),(1358,534854781291855223646099546248),(1359,900812292034797608),(1360,1144046262183510084),(1361,12961514578031085517010171115945902084),(1362,10182981049200192692242),(1363,990909029164474520),(1364,8191345281055881461912),(1365,13624737989),(1366,15167840403),(1367,1121528813870317752),(1368,56631157776454),(1369,56631157776457),(1370,5839142919),(1371,62129588314185),(1372,990910679572381794),(1373,1035950523265114309),(1374,69521462848593782441025686),(1375,124808261599429),(1376,2693386778093149011972),(1377,204819),(1378,9187518980837935972488),(1379,30239925592086),(1380,113261375897751),(1381,3959873561),(1382,8523669551),(1383,1153061707239186583),(1384,999919528095088794),(1385,884772),(1386,884777),(1387,9371630605862884007959),(1388,102265051635863),(1389,1035945575865442501),(1390,990912328102273181),(1391,6107602969),(1392,14966595740),(1393,131953878474810),(1394,139654621216831),(1395,9408924967712312549534),(1396,423386199433338905),(1397,1080970574069645421),(1398,1466388),(1399,1724175665335251857456874462953476),(1400,1153058408301404313),(1401,9372026979811878781074),(1402,1121515067961442473),(1403,8855310942778534993945),(1404,5704851481),(1405,7584145449),(1406,8855310942778535239721),(1407,4161232938),(1408,1153058408234295449),(1409,46732599959577),(1410,1751954682080706564),(1411,8191340768108593004690),(1412,9408807852129016660127),(1413,1004406083547381919),(1414,69822679760934),(1415,7584186415),(1416,507933),(1417,999917328266371222),(1418,12175256455500821782597),(1419,9187564044323074261144),(1420,409875400349900825),(1421,999919527222878402),(1422,119989023854011543407607812),(1423,1121523315305283753),(1424,126455112851618),(1425,141304358961387),(1426,3959873568),(1427,1148550411768807614),(1428,1541626550355567458638367574507524),(1429,8191340774156578160792),(1430,139650796011678),(1431,56631426277455),(1432,8670825501388973662362),(1433,129207382008015),(1434,69825095983166),(1435,75264155603631956639121544),(1436,5839167561),(1437,102265856147493),(1438,1080990366889738298),(1439,1053963822665654466),(1440,53881573171255),(1441,571994493996662073095202496662),(1442,7583998025),(1443,255045269911644187731890847748),(1444,968380583385489559),(1445,18777536133840748427712663737679790084),(1446,999917329072120009),(1447,8707709976289488486437),(1448,963877533245440151),(1449,7932955736241568268435),(1450,927843789497942074),(1451,986405430141468826),(1452,819742003801809045),(1453,121508518387863),(1454,77077212341207866715717818),(1455,67103315993896003271114898),(1456,75264155603631956639121576),(1457,1144046258962169919),(1458,130306423758996),(1459,7600914342914796273814),(1460,58830784995401),(1461,7932955736241568293017),(1462,12684927138),(1463,968391031027605652),(1464,121510733455532),(1465,2089281327771814258638589714890756),(1466,876586),(1467,76775312801574203954585758),(1468,1148554810352115913),(1469,1121513418693992617),(1470,1121518367436087494),(1471,136901614297225),(1472,75264377018611734270156972),(1473,8523224525002509721750),(1474,140203907072151),(1475,8560095491302897246344),(1476,140203235983511),(1477,9408879910273146044591),(1478,127008827957394),(1479,72544109294885952004866184),(1480,1148554260529266878),(1481,3800412125285742329860),(1482,9408879927315576184991),(1483,132506654589079),(1484,999917328065290387),(1485,15503679651),(1486,1080990367828770918),(1487,1144027566728003710),(1488,1148544913002389655),(1489,8560329705973794521246),(1490,1040449724778561682),(1491,7010591510957521100953),(1492,9408668240539762811033),(1493,8523301092793580413097),(1494,7010591510958125162646),(1495,5172566635175655127969315505381526),(1496,631414407657539508310186991769),(1497,972894630654967954),(1498,1148531167764930743),(1499,106664910282911),(1500,69823399110542519071654035),(1501,1040456320707346486),(1502,132506923024535),(1503,1053963273782206618),(1504,842270998262964375),(1505,136353267695774),(1506,8080516175283046555797),(1507,7933005284633897877655),(1508,67405695090315592111341726),(1509,139650460352638),(1510,136355147202628),(1511,1080992566852632630),(1512,9371950410921632088210),(1513,1053962722549948575),(1514,15503605923),(1515,1148531167496429731),(1516,1144031967324389444),(1517,12175278980096028401733),(1518,15168135331),(1519,8855473093253559672903),(1520,6577365069),(1521,1144046261109653599),(1522,1004423127856865454),(1523,1035945570563047519),(1524,56631426162767),(1525,990910679572766872),(1526,1049460773398061253),(1527,12818833502),(1528,32644797541695534582071302),(1529,25692219484141622665543686),(1530,16644522152),(1531,128658296864836),(1532,1080981572541087827),(1533,131951596798014),(1534,126454038577214),(1535,1035920280856084542),(1536,954863182198333499),(1537,4161232922),(1538,71335294344902343807885467),(1539,102265185853589),(1540,1144046262184001704),(1541,925737),(1542,139654084231294),(1543,1148531167496462499),(1544,968380583385440407),(1545,102265856557114),(1546,1144051210657661112),(1547,120960977461407),(1548,1144042963648970878),(1549,77077618219119283786997919),(1550,14362820735),(1551,8191327264457945964706),(1552,139654621692134),(1553,9371999958215322828926),(1554,77077913380541309604520136),(1555,111613517971638),(1556,9187478466035421986971),(1557,9372026982012110307454),(1558,1144030866068275284),(1559,53881908928571),(1560,71333560125763489681965218),(1561,7896161336626430672955),(1562,8523251546600273993878),(1563,72543150109230114912059504),(1564,1144046262184304814),(1566,963883583378350277),(1567,968387732694122642),(1568,1144046262452551806),(1569,7969961827023786885278),(1570,67405695090315589963759774),(1571,1053953926456688786),(1572,71335294331400890976002211),(1573,70730351792736861527957666),(1574,876585),(1575,15772246194),(1576,113262516879511),(1577,1148544913539555523),(1578,1148538315999994054),(1579,8486340043501166444638),(1580,8117553799512148492474),(1581,126454038577246),(1582,100066832859173),(1583,139650796044446),(1584,1053959973032157290),(1585,8707921672961711890605),(1586,7969961822627082551445),(1588,71032361864182091096711346),(1589,837769594772381754),(1590,69521130789177803707940946),(1591,15705137349),(1592,1080990368634232916),(1593,1080963974650716214),(1594,986394981894971547),(1595,1144046262184165535),(1596,1148554260193730779),(1597,69520614145177476433330230),(1598,1035920280856084512),(1599,954855490180751444),(1600,69521130518907949995933751),(1601,139654621479007),(1602,1035930177400258623),(1603,106663500800151),(1604,1080966176425631856),(1605,1035950523265114306),(1606,7600914343464887763102),(1607,900822188578897983),(1608,927842140230459543),(1609,77077507489113596361244866),(1610,963872580543479866),(1611,963886880972636218),(1612,954855487563423828),(1613,131952670539835),(1614,126455112319035),(1615,8523251547150365376687),(1616,1035944474742947924),(1617,559611164336608577823624683678),(1618,8486403096098664415304),(1620,9372026982010902036626),(1621,8855491104357292982418),(1622,1080963977402212406),(1623,76775645036633311162032274),(1624,15168135315),(1625,1053942376886517823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227489,get4 s2227489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16ac59385ad18a1 0x1b743af4c3b873e 0x1556252855498a3 0x309626c8c3b1849) (w 0x2d9a61dc30b164d 0x2d9e13b830b170a 0x2e16030859f0fa5 0x1eec2a888790f41)) (q (w 0x319e2d58bc28aa3 0x1daa653c3130622 0x329c3bf86c70aa2 0x16b44bb45518f22) (w 0x30942a88b27194f 0x15463e68061170a 0xb0c098818304e9 0x163c2f48433058a))) (q (q (w 0x20ac4c38447089e 0x9d627e8be1069a 0x10ce21d84cb0fcd 0x1544186830f18cd) (w 0x329c0308b2700c2 0x584603444f80c2 0x12ca2a8c4ad08ba 0x4dc2574b2787ca)) (q (w 0x16b4646413782ae 0xc3c3118066970b 0x240058aea97c3 0x56c0b2810895d7) (w 0x204c5ae8ac8980f 0x185c1278c1b073e 0x329e282855e98cf 0x2d725c8c3131721)))) (q (q (q (w 0x231463a4b5d8822 0x1b42e048c58966 0xbb42904c7580de 0x1dcc44b8742996b) (w 0x8cc0a68118996f 0x2b2208cc31f0642 0x22408c423381aa 0xf3409584b28233)) (q (w 0x239a1e6c06f0022 0x22743a948e780de 0x5dc3a8489d8f5a 0x1edc40287509973) (w 0x1df436387689977 0x32fe20683d6997b 0x14143af8c2f0ec1 0x1d6a660c7650ece))) (q (q (w 0x266a661c78f11e2 0x290c3dd4cc584a6 0xcac0488206998f 0xb0c2f5818300f6) (w 0x1dfc13782ed058a 0x278a03dc7070d9a 0x9b4162420784de 0x18bc00082f1021e)) (q (w 0xfd458a86830092 0x172c65383dd0652 0x2064662825503f2 0x1c1c366899b179a) (w 0x15dc3e684fd0e72 0x2b45f9410f8fa6 0x1ea161c44903f3 0x331442785191722))))) (q (q (q (q (w 0x113c3c887d70b0a 0x2f0c2ae87cd09fa 0x43c03085b70b6a 0x125422787d70f22) (w 0x12ac5ad84b280f7 0xbc65ae8890821f 0x18be3d488e50f35 0x3292178c2f10c2d)) (q (w 0x18bc3e4468390ee 0x2574341462f92ba 0x278e1cd862f11cb 0x19cc11f82750d41) (w 0x2d5400486910052 0xc4c5eb8bb50b8e 0x30942a7854d13c6 0x16b430b82eb0b56))) (q (q (w 0x1f22014c07b0c32 0x23941cd423f902a 0x58425983b7047e 0x12d425b88d30626) (w 0x174c01380290aa2 0x185c61285ab0b5a 0x1ec2a7854d0c32 0x8fe04b810e8053)) (q (w 0x4406d455188ea 0x1e144a787b08ce7 0x278e26488f891cb 0x9d25adc34d0de1) (w 0x2d6c3c687311376 0x257443e89110452 0xa42a68c2311ca 0xd344d3422980f6)))) (q (q (q (w 0x1534114862e9377 0x299c3c6422980f6 0x18be5be83631242 0x18125adc8770f0d) (w 0x253c5ad4b918372 0x8a44ae862f1722 0x1ec2a6854f0052 0x208411f8b7c8453)) (q (w 0x153c1148bca847f 0x1e2a014c02900f6 0x153c0148229993a 0x154423b402980f6) (w 0x2cec56087448aa3 0x1ab438c86e70f06 0x15342a8848914ce 0x1ec014859f0a9e))) (q (q (w 0x1e144f187828c5f 0x6e44e749e38f0e 0x18bc53389e296b7 0xa42cf854f0a9a) (w 0x13244e7462f80f6 0xda42648ab09723 0x153453387870f06 0x1534317823f0a9e)) (q (w 0x2f2c014807b0b3e 0xa403d859f0a9e 0x18be5f389ce8053 0xa403d854f0451) (w 0x1e7c5f188f88053 0x180c1ff89a506de 0x67c01d899c97cf 0x213c1cb88651192)))))) (q (q (q (q (q (w 0x1e54211858506d2 0x2ce43cf43978f5a 0x1e5c4b287a4933b 0xd3464b4bf38f72) (w 0x32963c28c978f06 0xdbc3d889650f45 0x1ec41a687a29993 0xdbc4e389a49997)) (q (w 0x93c02849c79882 0x185c1788c1b0b6a 0x30da60dc5510be2 0x17c41784c378016) (w 0x26ba620c07b0aa2 0x22424d7c03900d6 0xe22473c61711ce 0x234a666c6d7079a))) (q (q (w 0x333e033806b00d2 0x30221cdc6830735 0x2ce43de46838052 0x2f9e5f387b10f46) (w 0x2bca668c3f10b35 0x1712669c27904f6 0x15cc20681e90486 0x33560cc818f032a)) (q (w 0x2bcc106809b0df1 0x334410085ef19aa 0x26e2a88489008a 0x43c23e8411116d) (w 0x2f4664889c8403 0x26c100809708fa 0x2f9c2a885f70912 0x1ec2a98029054a)))) (q (q (q (w 0x8060378c768137 0x271a106c09b0d05 0x154c604489d9232 0xa403d889d138f) (w 0x32243ec420d841a 0x31dc1b789e898ef 0x11f45cc803493d3 0x12ac2f780970a22)) (q (w 0x334c5f38b99925a 0x24b403d85530052 0x12ac04b8c2898ef 0x1ec5f38c89895a) (w 0x83463b4be78052 0x1ec3418553113a 0x26c5f3420d8052 0x1a0c2a98029113a))) (q (q (w 0x30ca04dc20d00f6 0x1e0a106c4fd12ca 0x26742c2820d130e 0xacc1cbcbf3072e) (w 0x32643d646838ab2 0x1f8427e8c2e913b 0x16146098be78aa6 0x1a0c2a9889d0e1a)) (q (w 0x16d418980508d07 0x15442f886170b6e 0x2a1a620c07b1882 0x2b2451b85f30622) (w 0x11d41bb8373159e 0xe7c24280d701b2 0x1a0c620c07b1882 0x1a0e04d807b0052))))) (q (q (q (q (w 0x1ee44cec99d0f59 0xd0c1a5838e98ef 0x2b4c14380890262 0x1dcc3ca82070a32) (w 0x25f435a87210dde 0x329427e820d0b0a 0x836341802918ee 0x16145f389170ebd)) (q (w 0x1ec2a98b3d0e1a 0x1ea106c029041a 0x22fc3ac438f9836 0x2cf43868585122e) (w 0xe7c45fc0bd12fa 0x1a0c106838f0aa6 0x26e014807b0136 0xa43cf89370f71))) (q (q (w 0x196c0e18528841b 0x17ac21c843b115e 0x213c48882690346 0x13f40ed8235003e) (w 0x24dc3c1439f8b0a 0x1a0e147839f0cb7 0x156434188a70f2d 0x1a0e10685850052)) (q (w 0x1dc41b682ed16e5 0x24dc293852900f2 0x13f42f5801f0872 0x116a03cc97d0b0a) (w 0x1e432d49299252 0x11060d1844080f3 0x213c28c832b0122 0x1bcc3ba85eb040e)))) (q (q (q (w 0x25f403c87870d72 0x125427e85850d06 0x1e6106809b0886 0x13c2106c4630a0d) (w 0xd4429683dd08c2 0x432f86770386 0x17ac21c843b0c56 0x244413489170346)) (q (w 0x8d4438884f0a32 0x154c1c684430fc2 0x1ec147858509fa 0x154c38685851826) (w 0x1ec014809b00f2 0x25f40ff89288003 0x26c24584fd0002 0x8fc000c07b00f2))) (q (q (w 0xa44e3807b0136 0x2fb4494407980f6 0x1e4620838f12fa 0x1ec04d80010902) (w 0x2ce43d440018052 0x154c453879a80f3 0x1f2c3c58585193a 0x603d80010052)) (q (w 0xa63d18a5911dd 0x1d1a03dca670f15 0x1d5a04dcc8f1142 0x1ea1c7c76d1606) (w 0x299c3ad876f1212 0x118e06b824a88c3 0x141e0088cbf0965 0x25543db462b813a))))))) (q (q (q (q (q (q (w 0x25543c6465b8ec2 0x32f43e5465f8eb6 0x22843a546838f1e 0x278e4f18792938f) (w 0x2c0e3d88b910f49 0x1e0452c84fd1681 0x1e4c440876e96e7 0x1e2c31787ce97cf)) (q (w 0x2f9e5f387868c5f 0x1ae439286f304e9 0x2d6c1a68447085e 0x273c26489c684eb) (w 0x22643a24b5b85e6 0x1ec4467874897db 0x310645087569837 0xa458182f304e9))) (q (q (w 0x10bc39b42759606 0x1c3c5c947378bd6 0x191444986db0e8e 0x1d12387cc1b04d2) (w 0x1c3c3c28b938202 0x2c0e58187848e1f 0x1e1461682b71835 0x1e0450488a49837)) (q (w 0x31de53382b3129e 0x323e4be8b3b0509 0x4043a28a65056e 0x1d5a60dcc1b18ee) (w 0x124413a4c779126 0x1cda13ac49113c6 0x1c8c3ab49e384d2 0x2c0c27e89e29933)))) (q (q (q (w 0x2fb65f68786994b 0x9d65818275194a 0x299a652c0010bfd 0x270a652cca5056e) (w 0x1e1c3c984c91276 0x329613a8001194a 0x2d6e5f38b5b16e5 0x17fc1598a6717d9)) (q (w 0x2c0c0008ca516b6 0x232c3c9427584ea 0x12143874b5b8f0e 0x306a387c2750912) (w 0x1c3c2ff8477017a 0xa2a13ac2750002 0x9a42f5851f088a 0x1c3e15b85fe8517))) (q (q (w 0x1ec4fd8b738912 0x9d4000862f0f52 0x9d61348a9680f7 0x17fa317cc770f61) (w 0x12242a88be78922 0x224c3a94bed8002 0x20543d54c1b92fa 0x10bc40a87b6994b)) (q (w 0x12ca65ec5eb194a 0x329460183b7021a 0xedc2594ca58f0a 0x25f418a8cbd02c2) (w 0xc4c08086ce997b 0xbac6528cbd056a 0x59437c84b2994b 0x1be6242805102c2))))) (q (q (q (q (w 0x17ec2cf895d1949 0x16b4000898d0df2 0x1ec30c86170b56 0x2fcc5f3873680f7) (w 0x13da652c5eb085e 0x22bc52289e714fa 0x2a040bb81ab0346 0x213c21c843b1142)) (q (w 0xe5c5f385eb0e92 0x227427e8269198a 0x1c8437787a50f5a 0x112221cc7850d6a) (w 0x9a43c7884f0506 0x421c8ca50bd2 0x1e6a21cc4fd00f6 0x224c03c874f17ce))) (q (q (w 0x1e2c3d487b504d2 0x110221cc0010872 0x213c28c84418656 0x2fb43a485eb1586) (w 0x1eb42c284fd04d2 0x12543c286b50dde 0x29f621c845f00f6 0x4043a989650e8d)) (q (w 0x15442448a7d12cb 0x10e4000807b121a 0x1ea4391874e94fb 0x29f45f6c78b17cf) (w 0x10e448685510912 0x22843a444398002 0xadc53ecc01121b 0x32963c2889d0566)))) (q (q (q (w 0x4044f1c9e30e89 0x290c3f04cbd89fa 0x32f415b82b512fa 0x1d9265ecca509fa) (w 0x1e2c5f686dd056e 0xa1c2228932997f 0x25f427e8c1b0bd6 0x259424283b516fe)) (q (w 0xadc45f8476888b 0x10e465f8a650912 0x111465248bf80f6 0x24d445f8cbf197a) (w 0x32fc0008cbd11b2 0x1a8a03dc07b0872 0x10e65608865033e 0x11161b184150755))) (q (q (w 0x1ec2351c26f1181 0xbb43a148bf934a 0x29640d387d4934b 0x131c10641a7983a) (w 0x83613484f1114a 0x26e260dc2b70c01 0x13242bf49b98922 0x230e21d88c28aff)) (q (w 0x2e4a60ecc990f25 0x1ec264ccc1d129e 0xa544b34c1d983a 0x16ac2d686f892cf) (w 0x253c3c246f98c2e 0x10aa64ccc1d1932 0x2fea203c5e3080e 0x2f1c23a442b85e6)))))) (q (q (q (q (q (w 0x1dca2f1c48508ee 0x2f1e3d287490d46 0x11f25fdcc810ef1 0x1e6a10bc477042e) (w 0x32063e587c91316 0x331a215c42b0f1d 0x1ebc13487cd09fa 0x329603d879100f6)) (q (w 0x182a65fc31311a5 0x6f4294460b85f6 0x331e0b884f2837b 0x21a60b884ef10d1) (w 0x1f40e28311171d 0x1f8c0de861e99a7 0x12a0dec7fd0c6a 0xf6c58a404b845a))) (q (q (w 0x2f6e1ed8bda962b 0x2e02297c2c10a5d 0x9a41634b81845a 0x33561348286858f) (w 0x328a0eac01303a9 0x115446d4ca384f2 0x2bae0068aea91b7 0x118a110c06d0441)) (q (w 0xcc4d7446384f6 0x23163fd88c4935f 0x1aaa4c8c4911321 0x1dc43446ab8252) (w 0x21a600f8b4a80ef 0x2e025a5c27b16a5 0x5a41104b538096 0x2e0626d8c448443)))) (q (q (q (w 0x118a622c27f195d 0x6ac4144463801e 0x2b42244caf8b12 0x22841758b8499af) (w 0x2e165e387490566 0x2e144cb89371865 0x18643d286dd1982 0x33044cb8796970b)) (q (w 0x15f439b86dd130e 0x17ac5c2842f0f6e 0x137426f861904d2 0x69e2cf8269034e) (w 0x1cde25e89cf0f61 0x1cdc61789cf0f79 0x2d520d3c4bd034e 0x2d6c26e84df0b5a))) (q (q (w 0x279c27b41a7834e 0x1d240bb8a81148a 0x2b4c0d586ef0d6a 0x17ba5c2c585198a) (w 0x12f45c24bc784f2 0xe5c3078996970b 0x1eb45c28cbd113a 0x28d428c4397834e)) (q (w 0x1c9437985850516 0xc045fc842f086a 0x69c25e83970517 0xe5c1458736872f) (w 0x2fc2145c1a7097a 0x1c643738ae314c6 0x69c14587851482 0x12444c641a7897a))))) (q (q (q (q (w 0x69c652428b8a9a 0xe5e2a98a3c834f 0x247c14381a30c99 0x193600586a0886b) (w 0x24006800b0d21 0x1dc4363875c8e6f 0x24006864c913b 0x1ea4617878a8c9b)) (q (w 0x1b3a0d3c1a70f6a 0xfdc1b84a359126 0x1b042f284f108ce 0x13f43da87a9097a) (w 0x306a0d3cca5034e 0x30bc3c843f78a9e 0x29060d387af0f76 0x29025c2c2b11759))) (q (q (w 0x69e0d387cd09fa 0x762520cacb0e95 0x9060f881ed0482 0x3431880171485) (w 0xc3c4ae80090c9a 0x16b430b859f181e 0x22043d84bad8c32 0x19a60dc7a50ee6)) (q (w 0x83a617c3d30416 0x1aac61783d70026 0xa9425d82e1028a 0x12b425983e5137e) (w 0x1a1a617c06d024e 0x213455a8a030c4a 0x132421789f911da 0x1a1e47e87808c4b)))) (q (q (q (w 0xa2c39b4a0394b2 0x18c400b88f9146a 0x242e3864d0016 0x2eb425e84df15ce) (w 0x28d60d385ad0b56 0x2b9e248854d0bfd 0x1e043d18bad856a 0x404133834d0eae)) (q (w 0x1ec452c85eb17b2 0x1e92619c7cf09fa 0x329651a8c331196 0x182c278807709e5) (w 0x10bc33c864514c6 0xbec31240778992 0x23b4531885f069a 0x10bc2e4867909aa))) (q (q (w 0x13566528a351866 0x2b9c3cb834d168d 0x1d2c4428775056a 0x1bcc3da84fd0202) (w 0x329426a86b90e4a 0xaba26aca351866 0x182e13b82a91136 0x26dc11c88b5013d)) (q (w 0xbac42f462584fe 0x10ec39785268e4b 0x149e13380c30bd6 0x247a397c2a519a1) (w 0x226e3be873503f2 0x26de2c2830317e1 0x1f6455082c3109d 0x1ec4385873d14b2)))))))) (q (q (q (q (q (q (q (w 0x1dc1ff42c38f9e 0x1e6c4cb873280ef 0x22642c280790e9e 0x31c403b87b50f96) (w 0x14a203bc61b0586 0xacc03cc083036a 0x1d7c0d185270ee6 0x1ad46628ad5109e)) (q (w 0x161427e87a50e42 0xb0e0d387a90f5a 0x3ac3b484cb0041 0x17fc05e8553148e) (w 0x124413b830b0552 0x1d4c44d879f056a 0x335c5318347069a 0x23b408089f90892))) (q (q (w 0x8639a87030d92 0x82075c3d306c1 0x26da010c7b917f2 0x10bc66b8a63156a) (w 0x22662a9870e8997 0x1d843a5889b8922 0x245c08084cb17e6 0x3ac5f044cb8b0a)) (q (w 0x824dbc06d09be 0x154c39940218996 0x12443bc82b50bfe 0xd340fc879b123e) (w 0x161447689fb11be 0x1bec39687b50f96 0x135416181a70042 0x49c2ed89b68043)))) (q (q (q (w 0x1da265c30f0587 0x2a4a010c4d50042 0x9dc46e407791f6 0x1cb6187861689ab) (w 0x16ac36788dd89be 0x237e3a985ad0c32 0x83a4fcc277054d 0x26b441649fb8472)) (q (w 0x3a40068ac90a42 0x16d416185c6905b 0x30e446c4a358b6e 0xd761e9835d05ce) (w 0xb0a45fc8bf0f51 0x2a862db800b181e 0x1f255ac5a10011 0x9c458e4b478616))) (q (q (w 0x9c62f5844704e6 0x18642d588dd0c61 0x48425d4b1d8b5a 0x11e25f8c4ab0966) (w 0x3444a284d7116e 0x254a5f9c48914ca 0xd3445385870b12 0xd401b82aa8b0f)) (q (w 0x254e23282aa8b13 0x4a406b83091096 0x1c1428885890b7e 0x30ce13b89450566) (w 0x121461cc5530bf1 0x135c4ed824a98e3 0x299406882b51442 0xc1c5c04ca584ee))))) (q (q (q (q (w 0x2e062448a651442 0x11d2443c0d1110d 0x25c2e2824f1892 0x822e2c71107a2) (w 0x2b22388c61b1602 0x11d423c84db049e 0x1fdc094884b070e 0x8b41744b0195e6)) (q (w 0x9943028c769893 0x8241278c4905b6 0x12c425e8be50242 0xf4c1ae872f125a) (w 0x33066588af2997b 0x330266cc24303dd 0x1c4465eccbd17ba 0x25943e747118042))) (q (q (w 0x2bc423a84bd0c0a 0x32244df857092cb 0x2f1405d4cc18042 0x11bc004809f0412) (w 0x25942448cc109b6 0x2bcc094884b116e 0x17b428785111866 0x1c4630d80210e22)) (q (w 0x30bc4df88b31591 0x4a44258477100e 0x136c12780089167 0x1fdc094884b1166) (w 0x8463887109097 0x12f430247118c36 0x1cbc49686ed1167 0x32221aec71106ba)))) (q (q (q (w 0x12aa4b2c6ed1166 0x6ca5e2c475012e 0x135c26d8ca30456 0x17143978965178a) (w 0x1c44010835d1602 0x25965ee8af28b8b 0x842e284891979 0x212e13f884a8b8b)) (q (w 0x1214425835d12c9 0x201a1aec0210b8a 0x1bb44598571137e 0xd74287851115e6) (w 0x12ca1aec8bf0e22 0x11dc19b85c58d3e 0x50c05d46ed88ea 0x35c183809f05ba))) (q (q (w 0x3b205dc129194a 0x32b43bd40ed8156 0x212e4aa87648e23 0xc1c46349658f96) (w 0x136c5e448c784ee 0x255c3a84af389ae 0x2172580c7d10f3a 0xaba5e2c3b1066a)) (q (w 0x1d9a319c633032e 0x1eb25e4c7c9122e 0x25943e4469d8d3a 0x714035496590ce) (w 0x11c445b833909aa 0x3a426a4471890a 0x328e26b84db08de 0x31da012c35d0049)))))) (q (q (q (q (q (w 0x2cfc256435d84ce 0x31de34f8b3f8966 0x2e12656c20f05bd 0x30725c2c0d1049e) (w 0x12f45798b850c0a 0x2e16010802500f6 0x11bc0328c5f0559 0x135c1598b8500cb)) (q (w 0x84012807b09b6 0x1e0c4ab874488df 0x317e2158a67170b 0x1e4c3d88269071d) (w 0xad4441438f98be 0x842378559071e 0xe3e012807b097a 0x2e3a62fc2b315e9))) (q (q (w 0x118c05c4cbd81d2 0x118e06882b50173 0x34415a88831326 0xe8c3004993890a) (w 0x34415a846308f2 0x27a45f64cc1890a 0x186c237838f1982 0x161a1c7c0250042)) (q (w 0x1b9c38c878309fa 0x1e3a237c9cf0d5a 0x11be62b846f139e 0x11be23789cf0f09) (w 0x1f622c3ca091881 0xe3c23787cf1992 0x11be012807b097a 0xa524f4c55316e5)))) (q (q (q (w 0x18142c34bed85f2 0x12f4010846f13d2 0x11be1c7802500f6 0x11bc1c7802508c1) (w 0xec41f4842c804b 0x99c449438f8766 0x11dc04b85c487d3 0xddc63b446188ea)) (q (w 0x11be23a84770dda 0xacc13b88871701 0x1d1c5b487508b0f 0x1bac3588006910f) (w 0x27a45b4869a93d3 0xe44378469b910e 0x1e540bb84f901de 0x2f434d87ab0e92))) (q (q (w 0x11c42c381db08fa 0xacc2ff8c3311f6 0x844a280250a9e 0xacc4638ca28723) (w 0xacc2ff839108e3 0x28b401080250a9e 0x2bca1c8c0210b0e 0x11c615988c708e2)) (q (w 0xc242328129187d 0x85c15481c50966 0xacc13b84d508fa 0x22143a1421788e2) (w 0x9f454744658202 0x153c5b9846488e3 0x22143b944658042 0xbe4421446588ca))))) (q (q (q (q (w 0x119401244d584ce 0x30a425943918722 0xd761ae878088cb 0x308c0108b731866) (w 0x942a783910f62 0x2ad412386208723 0x1bb451b80d50fee 0x28dc40389bf08ee)) (q (w 0x4043a140d58dda 0x1a6406d89a0848f 0x1a6e5f787f68b0f 0x35425e84db0b0e) (w 0x12145b98c3308e2 0x84012854f0722 0x317c459846e81ab 0x153c1c8848516e6))) (q (q (w 0x35606a8021004a 0x12145b98c5f06b9 0xe4406a87b10a9e 0x2ef206ac0250042) (w 0x842448477019e 0xd340d4870886bb 0x21fc1c8c7710eb2 0x268606584788ddb)) (q (w 0x12f4376887f0ee5 0x8406a8ca506ba 0x15c449c435d804a 0x25142388b99137e) (w 0x15c601082770e0a 0x9dc36780bb0d1d 0x15c408084db09ae 0x8413b870508e2)))) (q (q (q (w 0x1e544078ac08ae3 0x1ad439086ef0e92 0x1f922b8c5710d1f 0x15c412382671206) (w 0x91e06a835d0d1e 0x329424484d50721 0x329465080d50042 0x1d3a1aec0d50042)) (q (w 0x3543478101110e 0x1e02123c35d048e 0x4043ab435d8522 0x1ec43b6835d194a) (w 0x91e06a8021048e 0xe4619d833908c9 0x178c5e880bb15e5 0x8424284710e0a))) (q (q (w 0xf8452440bb84ee 0x11cc25588d907ae 0x66c16d8633137e 0xddc1b9803913b6) (w 0x2dfc05d8bc5047a 0x17fc06a8277128a 0x91c24280250a9a 0x272460840bb8042)) (q (w 0x2f921f0c8d908ee 0x1ffc3c045718b46 0x27c050869b0eda 0x1a6413f81290196) (w 0x11c41f084bd0ae2 0x17fc05d80d50572 0x91c24280250a9a 0xf0417043e18042))))))) (q (q (q (q (q (q (w 0x10a41eb8bf085c3 0x3e41bb83731492 0x17fc46c847708ea 0x306445984850a9a) (w 0x17fc06a82b907c2 0x9401084850a9a 0x118a05dc0bb048e 0x840238c990912)) (q (w 0x1942ff40d58176 0x136c26b854f0566 0x30b45338b9280cb 0x9403280d51326) (w 0x19601080bb00f6 0x2dca06ac9c31839 0x270c5e542478a9e 0x9403280d5048e))) (q (q (w 0x8405d807b097a 0x19618d8c8c804b 0x34415a89531441 0x3562428af48177) (w 0xd601c803508f9 0x1b1437f87310c79 0x7c40cf88288783 0x307c15285f104c2)) (q (w 0x2b2448c8c81094e 0x30cc03e88c701b2 0x188c30b82b3042e 0x1ec5f980450616) (w 0x85e010802509b2 0x31521f0c06f185d 0x1cfc45b80830bea 0x118e26c830b0c2e)))) (q (q (q (w 0x2f2435b81f316e9 0x103448c84ab137e 0x85c1f084630b6a 0x136403d8277128a) (w 0x31d210bc021004a 0x118e037830f0586 0x12ec1f2885908c9 0x25741248c810d02)) (q (w 0x3224028830d0b6e 0x136403d8463042e 0x20f2232c021004a 0x2292253c0db0822) (w 0xdf4649457185d6 0x1224253463398aa 0x85c11e84630c66 0x136403d84650b6a))) (q (q (w 0x17e210bc021004a 0x85c30c8c250df2 0x85e010802509b2 0x20c02185f31491) (w 0x119624280bb18be 0x129e2ff80f90769 0xe8c2f989ab0215 0x5e423280db094e)) (q (w 0x9f417188d90242 0x188c39f8249006a 0x24d42318ac9061a 0xddc1b98acf0c32) (w 0x85c2428c5508ee 0x8401284d900f6 0x1b403780ea8043 0x188c2ed8066804b))))) (q (q (q (q (w 0x1ed203dc025024e 0xaf43ba40eb87fe 0x85e2ac85f88217 0xb6c0f581210339) (w 0x1c4124873f05c6 0x8ac0d8412180da 0x8ae2be8cb2833b 0xaf6157800505c5)) (q (w 0xfca1ffc27f10d9 0x14142b043f3878e 0x129e20483aa88cb 0x52319c2b3118d) (w 0x340048a7b1816 0xc3c1868c0f0c7b 0x1a6e48b8a7a8d1f 0x1b161c280370a7d))) (q (q (w 0x1b12376c4110a7d 0xe162a48385084a 0x1a42362c8a70ee1 0x142c31b80151316) (w 0xacc4e046f98a1a 0xcc20083ae8dff 0x201c2558c4b0072 0xe42008b608e43)) (q (w 0x201c2558c4b0df2 0x84284850d0a16 0x1cdc59c86308803 0x2a398c5b30c9a) (w 0x31142f747e58b66 0x14fc12685c28fff 0x9341ba87fe849b 0x8403d8730901f)))) (q (q (q (w 0x6e45a28c1a9053 0x30ac4a2860517c6 0xe45d141b99052 0x1ec2d9800d0016) (w 0x151c40788298c46 0x2cda0dcc0210372 0x236449a80390066 0x203e285850d0df2)) (q (w 0x6e601086230372 0x1ffc16488d90679 0x842d8807100de 0xe46228bd48fff) (w 0x16c431187ff06fe 0x1aa3ffc1b90042 0x1ffc285850d0c46 0x30a20dcc0210372))) (q (q (w 0x17bc4a2827d174a 0x142c28680348fff 0x201c25687ff10db 0x3400580348fff) (w 0x188c03d85b3110f 0x12ec4ca86809167 0x32a45d2833d07ca 0x22cc463cbdd054a)) (q (w 0x188c43688d90ffe 0x231a459c0210372 0x236443688b30b62 0x840dc87ff0c46) (w 0x1be42a487208373 0x142c28685090802 0x82200c8070042 0xdfc3f446f9901e)))))) (q (q (q (q (q (w 0x49c4df82de86ff 0x14fc2d4873f041e 0x1fa615280210a82 0x49c5d183370071) (w 0x14fa3ffc4ab095a 0xd82407c0370072 0x1ffc3f483370b52 0x842a08829101e)) (q (w 0x5f40b547e98c46 0x51c256482981be 0x49c11c82dd05d2 0x1fa413e85a90016) (w 0x232c35f47e98042 0x22ce285850d0d2a 0x22cc3f4c5a70fd1 0x231e0dc86230042))) (q (q (w 0x188c463886d0fd1 0x170a0dcc0210372 0xb8435547e9849e 0x12ec407814504fe) (w 0x12cc4df83e507a6 0x2e8a463c021095a 0x49c46349539026 0x12cc19b8c44918f)) (q (w 0x231c126812707c2 0xf860dc802112a6 0x19c01ac0350e61 0x12ec12781450d56) (w 0x12cc25683e507a6 0x1aae01085470372 0xd4496872f0ff5 0x1aac093812905ae)))) (q (q (q (w 0xd601085470372 0xf8401a87e90371 0xf866178952806b 0x6e401a827d0042) (w 0x8461787e48d57 0x235a398c03504fa 0x73c0d9805b054a 0x9f40098021185e)) (q (w 0x1aac2a480350e62 0x2c9c49f40358042 0x1be420081290367 0xd601080350a12) (w 0x32c42f789dd00d5 0x1c5a0e7c1b9006a 0x12ac25982a505ae 0x1034376854904fa))) (q (q (w 0x6e4010831d03a2 0x73c01a807100de 0x83c0a38620839f 0x100615281d18976) (w 0x4a440384b307ca 0x1434284862180d6 0xd403881cf0a16 0x231c4a940358042)) (q (w 0x842a085a10042 0x1f5427f8a02839f 0xcdc42086070d57 0x30bc259827f00ce) (w 0xc2409381cf05d6 0x842a0895302ca 0xd42d380350372 0x1644de41cf8042))))) (q (q (q (q (w 0x1c5e4df84ac8df3 0x9f4010854107c1 0xf860e781b9006a 0xf840378b770dd9) (w 0x15040dc81cf0b52 0x201a01ac021006a 0x22ca0d9c1290366 0xf140e841b990da)) (q (w 0x6cc25982a500e2 0x14240dc8129100e 0xd601080350a1a 0x6e657588f10029) (w 0x73e28f82830bd5 0x1d5a0e8c65b0f71 0x1ef4141c78114ea 0x1cc6209803487c3))) (q (q (w 0xb8a3f2c6051855 0x181435547e993f6 0x22ce39885c28d57 0x9244a983ff1749) (w 0x934459806d09d2 0x93639880350042 0x1b5c19f860517b1 0x1892274c4db097a)) (q (w 0xd7a312c16702d2 0x13a41b183751532 0x8426d84bd1836 0x2a244df82dd04ee) (w 0x5a4312880f07a6 0x9340108035024e 0x254c3fb8ba486bf 0x9341af84ed1746)))) (q (q (q (w 0x93639880350042 0xd7e2768ba51745 0x151c01a84bd0fc9 0x1b5a274c24d0042) (w 0x2a2439780270a6e 0x49c312806707a6 0x152427485b30c7a 0x843988035049a)) (q (w 0x119a126c0211736 0xd7a274c7b917f2 0xd7e2a084130022 0x203c004824907fd) (w 0x1504209895306be 0x88425e86aa86bf 0xd4126835f09b6 0x84126859d0042))) (q (q (w 0x18145ba87d48443 0x5a417185db03e6 0x9f42d4800b024e 0x8412684130442) (w 0x1fa2110c035097a 0x936036806704fe 0x1a5218ec31d0fd1 0x14342858bbb10fe)) (q (w 0x17fc07c804286bf 0xdec2428bc508f2 0x1be44df89e481f3 0xc7403882e10a6f) (w 0xd425e835f0252 0x1424286850b0bda 0x13b21afc0210442 0x24e435046258826))))))))) (q (q (q (q (q (q (q (q (w 0x2ee231ec50d0a16 0x2ec31e8009060e 0x17b401a862509ae 0x2ee1af80210442) (w 0x2ec09381690499 0x884285850d0a12 0x20ea01ac021006a 0x10b205dc80f0b72)) (q (w 0x207c1d7822187d6 0x1ac4c586910e42 0x18dc00a80390066 0x8405d850b0a12) (w 0x16e401a435f806a 0xd7e1af800b0042 0x12cc1e883c50801 0x3c09488070012))) (q (q (w 0xf1601080350b76 0x8403588d906fd 0x16bc4c5869287d7 0xfac0068737002a) (w 0xf1401080350b76 0x1a4459c86be87d7 0xfac285886d0d42 0x2e6c0108547078a)) (q (w 0x842dd83c506be 0x12445e2435f806a 0x203c01c80330d9e 0x34416864d15d2) (w 0x12f401085bb0c62 0xd41af84dd09b2 0x203c4c58636878b 0x16ec0068737002a)))) (q (q (q (w 0xd7c1e284dd0042 0x16ec00543c5806a 0xb842db853687d7 0x4413f81290012) (w 0x841f583c50803 0xf1601a835f09ba 0x542d78ab70d25 0x16ec006864d0e6e)) (q (w 0x841e2854709ba 0xfac200803506be 0xd4010835f09ba 0xf162dd882c86bf) (w 0xd401085a506bd 0x1c5c1528cac86bf 0xc3c26f806d095a 0x1c5c16e43eb824e))) (q (q (w 0x49c2d783eb04fa 0xd41af84df061e 0x4f41e6435f8042 0x2c1a1e6c4b30956) (w 0x197c3c7440187a6 0xacc3f989988a6f 0xda445d46258396 0x245c4aa87c88c7b)) (q (w 0x1d7443c87608d23 0x1a443b286958ece 0x9a348c9b11232 0x122c2ac46ab8b2a) (w 0x1c8615c85fd0bf6 0x229465d80e713b1 0x2f3c592893d05da 0x122c61c40e7874a))))) (q (q (q (q (w 0x99439080e7074b 0xffc47d85ef1526 0x115a1ffc61709b2 0xe3c01383ad0442) (w 0x10c2ca86910916 0x25f407342218cfa 0x9c22e40e789b2 0x90c127812108d6)) (q (w 0x114073855505b6 0x13642f686c30442 0x9241ff85950c2e 0xe94036824f0e7e) (w 0x13642f686c30442 0x1cfc12483ff0c2e 0x147a090c06d049e 0x2dc252845d067e))) (q (q (w 0x6c45b6805705be 0x257402281eb033e 0x2db416f40b79232 0xcf42fb84a903d2) (w 0x165405b80271766 0x1a44073827d00d2 0x1142f7861709b2 0x28445e8bf6816f)) (q (w 0x6bc1178cd516e2 0xb9415985370b2a 0x2dc13b8bc7055a 0x185c26c87010712) (w 0x1cfc121824907fe 0x4842f7806d049e 0x16540138bb2816f 0xffc05b848b0bf2)))) (q (q (q (w 0x116a05bc249049e 0x10b2073c5f90d56 0x9c14483ad00b6 0x48633e85950ab2) (w 0x2bc40908aed0bdd 0x17f407f80a10bf2 0x123c07380b50162 0x93c30b84d9016e)) (q (w 0x3fe1b38026816f 0x4864ae839b0451 0x2cfa05bc5ad016d 0x18540b084b3184e) (w 0x23045aa41e9862a 0x137c36786310a42 0x2dc4be81e90c2e 0x185c25e846c8443))) (q (q (w 0xda400b829505d6 0x240058737017e 0x2c7446f85c7001a 0x2dc11088dd105a) (w 0x1b3a110cb790b92 0xa2617583131142 0xd9e39b8ab30c61 0x185c25e84df0b8e)) (q (w 0x2de405b82210512 0xa266128a2a8443 0x2bc45078b790241 0x4861448221091e) (w 0x29ec349857d122d 0x8f42e3800d0016 0x123c578812111ba 0x170405b82890442)))))) (q (q (q (q (q (w 0x300c29b40b7816e 0x239c00085fb0566 0x12cc086861705d6 0x2dc26e85ab081a) (w 0x8bc0c881ae8243 0x2d3a110c59504c6 0x2f3c18f891f04a2 0x39e54280e70916)) (q (w 0x39c144c48f15e1 0xb5c2ca85ef0442 0x48418582d50596 0x103425584b316e2) (w 0x13742d5861705d6 0x1e0a05bc0b700e2 0x1e1c3b7875b0c7a 0x4862cf80b681cf))) (q (q (w 0x29ec5aa86c70a41 0x16d426f85b70b8e 0x319c2a842218c2e 0xb2e51584d90902) (w 0xb5615c85590bf5 0x85e16a848f042d 0x192a16ac48f0571 0x259c098808902a6)) (q (w 0xae40728c0319aa 0x85c24585fd167a 0x25f4221849505d6 0x54e05b82210242) (w 0x54c09085b50d1d 0x3457e4217816e 0x16d451a800914f6 0x23742db8471042e)))) (q (q (q (w 0x54e09080b702a6 0x13745aa86dd14f5 0x313c58342178626 0x16d42fd8009053a) (w 0x16dc18982170002 0x3400581b8842f 0x16d426f800914f6 0x16dc09082170c2e)) (q (w 0x20b20dcc0b702a6 0x16dc0dc88dd0b6a 0x54e05b8153051e 0x1b3a0dcc97d050d) (w 0x16dc5aa85211596 0xa2405b84dd09be 0x25f4142421782a6 0x8bc14ec19f0443))) (q (q (w 0x15bc172831f04a2 0x5842598ad10ace 0x185c17585b7062a 0x1cda10bc0b7042e) (w 0x171c36786310312 0x12f426c84dd105a 0x14453a86be85af 0x20b400486cf001a)) (q (w 0xe9417582d70b6a 0x16dc46e81530512 0xd9a028c0b708e2 0x16d451a84bd09b2) (w 0x23742db80510c2e 0x1460a983a5016e 0x2d54005839f0029 0x171c004800d0c62))))) (q (q (q (q (w 0x17ec00084dd09be 0x85c14785b70566 0x4840a980510596 0x1a9c3bc4051816e) (w 0x1e3a05bc7650f16 0x4863a9877d1596 0x54e0dc80a11285 0x17444ea86a30eb1)) (q (w 0x39c44e84230d76 0x48405b84fd0b0a 0x39e2c28120816f 0x1d3c0a9c4fd02a5) (w 0x278210bc48b11ea 0x21e43bd404d809a 0xb5e1c9845a8597 0xa1c10381310869))) (q (q (w 0xd9e058845a862b 0xe6e3bc8afb0eb1 0x17ac18a832b0a31 0x1b7c1038967011e) (w 0x1b1c27e85850d4a 0x2cf41cd82ed17fe 0x142047c97d0d06 0x20143a243158c1e)) (q (w 0x7aa195c7870ede 0x8d4293429d853a 0x32f439f8cd88737 0x12cc04e8b0687ff) (w 0xffc235c5b5081a 0x90c00643ff8002 0x67c22d81eb1636 0x1140dc82210142)))) (q (q (q (w 0xffc2fa846b0e7e 0x186418a80450002 0xa04382446b80a2 0x243a140c0110026) (w 0x17d45c78241032e 0x20bc050819f08b6 0x1e0a254c97d050e 0x2c6c254851f914e)) (q (w 0x11ac0368c750502 0xc5400080e7016e 0x14430c8121008a 0x2b445b88bea816f) (w 0x1b6c277820c88d7 0xc845fe87430e96 0x6e400d83031142 0xcae4be832a841b))) (q (q (w 0x836195820d042d 0x18ac5838c6f1765 0x85e235805b18ea 0x1de2195ccb516a9) (w 0x1e2a0a9c2ed02a6 0xeac19f815313fa 0xa042da838b085a 0x11ac02d820d042e)) (q (w 0x405b848b01ce 0x2de0288619062a 0x39e3a98acb0ef9 0x300c0ba81830231) (w 0x54a08cc32115fe 0x39e07381190b0a 0x39c3c58ae313f9 0x884050845b067e))))))) (q (q (q (q (q (q (w 0x84c2ae84810372 0x8fc34f846f15a2 0x125405b84811042 0x2de18a80510c32) (w 0x18640728443011d 0x123c2ff82b700a2 0x23e05b83150002 0x1d6205bc4fd0c79)) (q (w 0x161445340e79816 0x54e57d875d0233 0x60e51a80bf0ae1 0x8363b882cb0ee9) (w 0x18d410bc1a31185 0xd2c0548ad30bd6 0x1f442c086f1050e 0x1b243a987b90f3e))) (q (q (w 0xa064ae87350e06 0xbdc054841d0d65 0xa1c51d899b0b96 0x1d1c3cb80bf052a) (w 0x229c35886eb0e3a 0x834133828104ce 0xb2e02886191232 0x1e6a18ac42309f1)) (q (w 0x12a63a787cb1296 0xb2e02886190596 0xb0c004800d0029 0x99c14a82eb0b6a) (w 0x1d4c3be87b9017e 0x26dc41644ef8b6e 0x1d0c4a587708a4f 0x252c49b874a8a6f)))) (q (q (q (w 0x16d416187368ae3 0x2fc133829505d6 0x14dc2b887470f2e 0x60c3bc42c38b6e) (w 0x13bc161874f0f6a 0x14430c82cb08e2 0x246c1434183811e 0xb2e13386f10587)) (q (w 0x1d9a277c77d0fa2 0x1f8448b875d10f2 0x9c49445379232 0x123c29b82b70bfe) (w 0x83610682670b2a 0x8343e482cb0ef1 0x1bc4db420d891e 0x4fc0a084588597))) (q (q (w 0x34019453782f2 0x2a742da85718012 0x24c43b4862b856e 0x1f2c3be87b917be) (w 0xb2c29b85b70c32 0x144247808f08e2 0x54c60587648c7b 0x60c30c820d0c7a)) (q (w 0xb2c29b862b00a2 0x123c10685b708e2 0x23c02886190306 0x2ecc19f89fc82a7) (w 0x230c00c41839232 0x5fc14381cf01de 0x1a340bb80bf04ce 0x1bec3a787b50ef2))))) (q (q (q (q (w 0xae40ed81830d82 0xcfc1a980270bfe 0x2574245838d1766 0x6611e85951232) (w 0x27f40c1c2670585 0x22643998711039f 0x6624589190032 0xe41c785530d35)) (q (w 0x24575800d0ae2 0x11c416585b50b8e 0x14430c80190b6e 0x660a9848b011e) (w 0x2c6a0a9c7e71159 0x24f4362420d8662 0xb2e48c84ef0587 0x13be2db85b51591))) (q (q (w 0x8345b780a10595 0x1df2165cb7d0902 0xb2c230462b927a 0x186423184ef0902) (w 0x6426c882100a2 0x22644b242cb811e 0xd8c27782cb08de 0x12044108b7d08c6)) (q (w 0x14430c801909b2 0x137c0064019811e 0x262c3b3408f89ba 0xb2e56a87690eba) (w 0x9ec38044ef9232 0x32340e482ad054e 0x18f626e84df0c26 0xa063c782690501)))) (q (q (q (w 0x12dc04e8c750255 0x14430c84ab0966 0x1e7465c8314813b 0xedc2548281194e) (w 0xacc31e8919013a 0x14400c861909de 0x31d406e82a8813b 0x2741858277047a)) (q (w 0x186400c84ef0566 0x17b419e409d80a2 0x72403482a7047b 0x128c1c48c8d00fa) (w 0x72626e84df0c26 0x8743dc898b0f2d 0x20c0da8a1b173a 0x116c05881c90002))) (q (q (w 0x17fc2ac802708ae 0x165404e848f056a 0x14430c80191232 0x11c42da8526813b) (w 0x20e4c28f0b6e 0x123c15a85ff0c1e 0x87602880190392 0xa062ac863d0001)) (q (w 0x12a618983111979 0xffc5db80d300cd 0x15c66685b50952 0xa040228cd31656) (w 0x14430c81c9043a 0x114449640d38032 0x17fc06983ff9636 0x640e4821d0502)))))) (q (q (q (q (q (w 0x1a22069c0510c32 0x43a254c68b0dba 0x9ec549824b0ad6 0x2cac02b8ccd0952) (w 0x17fc54883ff01a6 0x2740e4821d0502 0x183c02886190032 0x15ac25940d380a2)) (q (w 0x116c5d98a851526 0x15d44fe42818032 0x327416381f3118a 0x99408682851676) (w 0x4438284b30802 0xa0419f8b1b1556 0x17d410e81c908d6 0x72602880190566))) (q (q (w 0x7220f9ccd51825 0x27402880d30c1e 0x20c0cb8b20813b 0x1552069c001128a) (w 0x245c45841c984ee 0xd8c21d852d0302 0x994488833d0bd6 0x1f8419282a70bda)) (q (w 0x327403488710ada 0xa3c05881af05ca 0x8c45b8845b12ba 0x9c22b8cc3150e) (w 0x122c2ff8b7b0b2a 0x122c5d941af9232 0x1de00c8077013a 0x128c64681c9035e)))) (q (q (q (w 0x34c26e84df0c26 0x122c2ff802708ae 0x165400c809d16f6 0xaba0d7c0510c32) (w 0x65c15e421d800a 0x251413b85130336 0x257449942a78616 0xcfc1a982a70e1a)) (q (w 0x18640d782b500ee 0x6404e8b7b00a2 0x17fc30780d280ef 0x6404e8b7b0916) (w 0x444e940d380a2 0x122c5d982810762 0x17cc15a809d00ee 0x640698b7f00a2))) (q (q (w 0x16d456d838e835f 0x34c2f98b7f035e 0x186404e848b00ee 0x324a03bc01900a2) (w 0x6411f89450672 0x1dc26c8b7d0902 0x2ecc19f8a38813b 0x178c5bd8a911232)) (q (w 0x120441080d7013a 0x6403b84d914ca 0x251200cc0510c32 0x2840f980190a62) (w 0x24642ca802708b6 0x123c5578b1f0bfe 0x143f440518032 0x9dc28682a91716))))) (q (q (q (q (w 0xaaa03bc30b128a 0x9ec54980930a6a 0x642ff845b1766 0xc4c00484a8813b) (w 0x16e430b8bb517ae 0x34e00c85490be2 0x2a7a0d7c1cb171d 0x8fe50d85cb12aa)) (q (w 0x2f52108c2111861 0x844595428184f2 0x16540d7826305ca 0x16ec06985fb0c32) (w 0x52069c0190502 0x1cdc00482a792ae 0x15042dd808f0d9e 0xaf626f84dd097a))) (q (q (w 0xaf4163c60f0bf5 0x114140809d01a6 0x1de00c805100ee 0x2abc04ec6ab0bfd) (w 0x2e8c3098a1281a7 0x1415e8c3d0bf6 0x2efc2558a890fde 0x1dc55580d308a2)) (q (w 0x14600c80510502 0x115c5d985550c45 0x16e446e83c480ef 0xc2c13b80770bea) (w 0x1de15a828f0032 0x137c00483111869 0x9ec049850709ba 0x116c5d984b5150a)))) (q (q (q (w 0x32fa069c01908ae 0x2cac30b805b00ae 0xaf600c85bb0b72 0x1b3c39b85a5054d) (w 0x12f426f808f0012 0x17d42dc85bb057a 0x64140807701a6 0x1a44164077856a)) (q (w 0x12d426e84df1226 0x25142858abf1636 0x2aac00c8281051e 0xa7c2f9853e81a7) (w 0xf345da85ef0c2e 0x2aac1068b1b0a16 0xa7e629835a841b 0x2d5c15ec5bb095d))) (q (q (w 0x137426f829f00b2 0x1dc55580d3041a 0x642d780510032 0x28411f862a80a3) (w 0x2abc58f845b1232 0x1de0288019091e 0x144315893d01cd 0x2abc58f845b0142)) (q (w 0x49c41440d38032 0x2ec14fc30f041b 0x27a05dc0370a16 0x2f84070880708a6) (w 0xec6008827f0252 0x142c2dc84b70ffd 0x71c1d880370176 0x15242fd8619171e)))))))) (q (q (q (q (q (q (w 0x5201bc0190b76 0x3453d869312aa 0x237430b8c0f0366 0x2ee00c85bb0b72) (w 0x834006823f0029 0x184448c85bb0b72 0x2cac05d83b100ae 0xdc00c8b9b00a2)) (q (w 0x14403b804501a6 0xb1a01bc0190b4a 0x9fc5d940bb8a92 0x1cda069c6130aaa) (w 0x12f404786cf054e 0x28c2106c4df09ba 0x23d43a942a792aa 0x2ec25e8b01054e))) (q (q (w 0x169403b80370032 0x1a9c3c140378032 0x28c412b88c90ee2 0x284212bc9190242) (w 0x246411f42a78c32 0x172c4788a9e858f 0xf3640a8a1a878b 0x1dc43a38acb0f05)) (q (w 0x24641ffc121114e 0xa9c02880770877 0x83201bc0370032 0x2aac22889130b76) (w 0x2e6c62580191736 0xa9c04e8451091e 0x2e1203bc0370032 0x12f409080e7040e)))) (q (q (q (w 0x1dc25582a70176 0x123c2288bbf021a 0xa9c0288aab013a 0x1fa201bc0370032) (w 0x2e8c2f68555154e 0x17dc2dd8615102e 0x137400c8b9b091e 0x34c2fc407789be)) (q (w 0x115c00c82b90a92 0x2c46298caa813b 0x1dc22d809d056e 0x645cd803700a2) (w 0x1cdc57b86ce80ef 0x16e446e81b3001a 0x2e6c01b848f0bea 0x18aa04ec0190b76))) (q (q (w 0x28448c80510586 0x169403b809d08b6 0x123c21d40778032 0x17e204ec07700a2) (w 0x95c2a480bb8c1e 0x1dc0288019097a 0x4459f40d3813a 0x34c2dc8bb3150a)) (q (w 0x34e04e845b0032 0x28406982b703e5 0xdc04e845b1232 0x1de00c85a500ee) (w 0x1cdc48c88a70029 0x2e8c2dd85a50a16 0x16e446e8913187a 0xdc2fa85f708a2))))) (q (q (q (q (w 0x645cd80771556 0x16540138ba2806f 0x2ea04ec4b5157e 0x34e03b86ab006e) (w 0x16ec58d85b906c1 0x1dc555801901a6 0xde00c80370316 0x2afc5df80590579)) (q (w 0x137c61e8ba3013a 0x1aac01b801909ba 0x142c4ad409d80ee 0x27458d80110026) (w 0xdc03b80510032 0x6201bc0190b4a 0x16bc01b40518b5e 0x6cc34c40378032))) (q (q (w 0xe0c2408b9b00a2 0x6426c8b7d0702 0x2cfc02c8ad880ef 0x16bc04ec10f07ae) (w 0x2df41c1838100ee 0x6401b84d91042 0x122c2a380ba806f 0xeaa03bc019006e)) (q (w 0x12d44d7842d06ea 0xe41c740bb88ae 0x2ee05d83530066 0x14403b85b90366) (w 0x642a38b791736 0x6e2028c0370916 0x28421683b516fe 0x122c22b845b096a)))) (q (q (q (w 0x5dc4d2874481a7 0x40c128831f0646 0x14fc172839d045e 0xa040c7819502ae) (w 0x2c1c2868bd50332 0x2744a085950176 0x11645b88353167e 0x151c37280d311b6)) (q (w 0x16ec00440bb8916 0xd4c59f80bb024a 0x2de402886e501a6 0x1dc01b80190a8e) (w 0x642d780190b72 0xde2be87d28033 0x16ec30e88dd1785 0x229c3eb40518b72))) (q (q (w 0x1de00c89190f42 0x2ee285837f0019 0x19a03bc5a500ed 0x19a069c50b0a1a) (w 0x1da03fc0d300fe 0x49459f40778b5e 0x1e8455987cc81cf 0x12f403b80190f76)) (q (w 0x2c34b410389b2 0x16ac093882c8317 0xa3c13b82390b5a 0x11f424185c4831f) (w 0x224440983a9081a 0x187423186170616 0xc2c0c741958032 0x66630e82f0831f)))))) (q (q (q (q (q (w 0x1eec3e689370f41 0x11f20dcc01900ee 0x201c04b81270006 0x7ce03b84ab095a) (w 0x17ac378808d0881 0x1b34133893d050a 0x1dfc3e685050e0e 0x6540f98b71031e)) (q (w 0x1f4c0818443092a 0x6e422f801900ee 0x57c04c8002832b 0x12ac256809708fa) (w 0x107c551400380ee 0x13e44508a450832 0x1b3413482870152 0x5dc3c887390e0e))) (q (q (w 0x1d540018b710426 0x6542a881990906 0x643d0810300ee 0x6d443240038372) (w 0x132c5e14077855e 0x4643eb40978b6a 0xc2cf80190f42 0x2661ee84f08007)) (q (w 0x40e27f82170601 0x656374867b1629 0x279a0ccc39d03d5 0x65440a416f82de) (w 0x172c20e84ff1266 0x12543e987d70aee 0xc1c680190886 0x123400783b0832b)))) (q (q (q (w 0x26ba0dcc00308fe 0x28cc55441f3801a 0xf1c033812a841b 0xcdc59f412b80b2) (w 0x1a8c3aa42178812 0x8be3c8877f0f76 0x95e0ca801918f1 0x95c106c20d0005)) (q (w 0x100423b838a854f 0xeac1da80b101e6 0x4001848d08b6 0xaf62db819481e7) (w 0x16d455084cb03e5 0x2fd20f9c1950006 0x42168a6b0082 0x1bc1e88b068587))) (q (q (w 0xb0c46a80f285e3 0x12340f982f1085a 0x16bc25a80030032 0x95c15382bd032a) (w 0x65415e809681e7 0x219c3e641f38032 0x13f42c2839a854f 0x1f5c3e687bb0efe)) (q (w 0x5fc54886cd0e72 0xa9c1b186d700ce 0x642d782bd1786 0xc23f81f305e2) (w 0x65412b80f31766 0x7ce246836681e7 0xdac1b680bf02a5 0x1f343dd87550efe))))) (q (q (q (w 0x15ac54986cd0e72 0x240a581250966 0xaf404285b5054e 0x16bc00180f303e6) (w 0x21600c819504ae 0x2d3423f823308ed 0xaf400180f3010a 0x27f43e6408584ae)) (q (w 0x54e2d7819481e7 0xcfc3eb858501e5 0x21600c808502a6 0x29aa079c8010e89) (w 0x16b404241538082 0x7ce00c8977032b 0xc440e68279055d 0x8ce2a1844e839b))) (q (q (w 0x1dfa106c1f30419 0x11fc2374257927a 0x109c25342bd8006 0x15c421486fc8587) (w 0xb0c00583d70072 0x12b440381270592 0x38c08242c98956 0x95c5a682bb0142)) (q (w 0x29e421383b50082 0x63c25b848d02f2 0x65424682c916e2 0x21400180190466) (w 0xe383e6 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1049465171914481850),(1,140202431127752),(2,117658147291287),(3,3136270773695704776708),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,1148524568480202803),(12,140204444442837),(14,25692219484141622464217094),(15,884741),(16,136904634491092),(17,6107619350),(18,8670969634170376511647),(19,129758010237125),(20,9371909876326364856405),(25,106663500726409),(26,1144051209248342203),(27,16644915309),(28,109414427410578),(31,12396716465226540220488),(33,11275534473),(34,13423018121),(35,13423149193),(36,15089778950057228369924),(37,15906611389),(38,423386197419933721),(39,463918595677020185),(40,9408956502256358482107),(41,8523538512),(42,986407080079646870),(46,13691617436),(47,14942214005766452543494),(48,1144050660432199899),(49,1369155862324903968),(50,76774390441858018972123294),(51,106663500832914),(52,106664373272722),(53,113812473921682),(57,56630956449865),(58,16107577515),(59,7010587004608040460358),(60,9408681751889541128290),(61,8670969634170040967327),(62,855785096552456355),(63,4706091021030469692810384320487570),(64,89620667891861),(65,1148520721666203814),(66,140203840463061),(71,1148540515224412334),(75,9408956499506773844142),(76,6308864069),(77,900822190257070152),(78,70730351788226114873671831),(82,34156102390167510104195076),(87,10182981046451145187346),(89,990909029164490899),(91,463918595274367017),(92,38219686411669016857175189368389943432),(93,8523382158137434161310),(96,6107602964),(97,5838921759),(98,10256632915856673923090),(99,10256777031044749778962),(100,873798943896707223),(105,127008828022930),(106,1121514518205628585),(109,819742003801809042),(110,963857191877664914),(111,963870386017198226),(112,963870386419859607),(113,5172593871066109335759891358490770),(115,70730351788226114873450643),(116,113261375971486),(117,1080990368768450646),(118,46730922082312),(120,8523571255),(121,102264782405680),(123,990909029164458135),(124,616564265785075222772851482792),(127,1049463522445557957),(128,696345),(129,117571983952600066741551108),(133,963886880704323638),(135,999919527357005975),(140,925769),(144,1080966177365360752),(149,66196252703304158041825426),(153,1148554259925287102),(155,927843789497966747),(169,4706088545755149215797724698714265),(183,2292112845403273377191477546893316),(188,10805821596),(189,65289410679062857648423062),(190,10805805208),(192,7248076835),(193,118761550553143),(196,3800452665382795665433),(197,9150512908747482054802),(198,1400997),(199,9408924965511141712045),(202,140202431127727),(204,574464934093543529900582158500),(206,15906152610),(211,1035948325181489338),(214,71335294173751263377039523),(215,594281345077744705445953872008),(216,11544076450),(217,8634076146023695605907),(219,2089281327771039405301756061679620),(220,631416523499183854632211759251),(222,1148621781373674685120958898268555015952056324),(223,6912663587),(225,10846928735012546469922),(228,67405768890801585246396599),(230,1148518522038804630),(231,972894624748986423),(232,1080992567792042070),(234,70126220825230486764150952),(235,1035923583082487970),(236,1035927981531652258),(238,34087612244005),(239,9187446939738250166418),(240,2751774728),(241,62125158744072),(244,631420150276593146829139787950),(249,140202699612373),(252,3136257261247286870022),(254,90068884536773368699174938),(255,1049465171712974946),(256,139654084739231),(258,1062978719441445059),(259,3959873562),(262,1148538865957118148),(264,4787228079226556281432398798061730),(266,1342104578082299938),(267,8634076146023494377626),(269,64382716206256697879199880),(270,64684541936387269961408664),(271,954873079749312593),(272,12483739684),(276,126456320819302),(277,1053942376886542399),(279,1117010367815794840),(281,1117025214377189577),(282,62129655570479),(284,855786745484386458),(286,909835989534924979),(287,8855491107655827464300),(288,574473698252265855907775398024),(291,1121528812796190873),(293,69520023853916902279889046),(294,70729318639943150436868250),(300,11216124826914795126824),(304,131953275027628),(305,131953275027624),(312,119989503541441444655972356),(314,6912884795),(320,15503646883),(321,9371765728147973791806),(324,1153058408100077721),(325,1148554810352017561),(328,450601),(334,70124560546195812633591944),(335,42373645602858625757890935524083040402),(338,14832795821),(339,16644882502),(350,631420150387332171262504386712),(351,8634067138824910356628),(353,72846340893922941598245060),(355,1080992566852518001),(357,1080992566852517996),(360,1117021365885010005),(361,1080992565644075062),(362,9187455946936901091496),(363,118761551593527),(368,846779546229661850),(370,1548474),(371,1062978719843958959),(383,69822948237334),(384,6577340475),(385,17),(386,122106156644342787438133278),(394,7583899680),(395,106663500767381),(396,1121514519010992287),(398,5152311451789907329214400867582106),(405,7600896327966262542399),(406,30830375736082308503060484),(420,46734747738185),(424,11953868503918762827842),(428,1035941177416278213),(429,112163609419970),(430,139650191573033),(431,136903896236219),(434,47833655304214),(439,8523751527),(440,3652847186496551706628),(450,5050891987919620723791452446204050),(451,1035941177416278210),(452,1035945575865450695),(455,72544109439018734414512264),(456,75264008092739658491388086),(457,1220663),(458,46734143701000),(459,1153058407294886057),(463,6235508460302409097270),(466,1153058408100339881),(477,145655974592827369775372087065332959723524),(480,579387977797812130688010534940),(482,109962437992556),(486,1080992566852026442),(487,8670987641972017627331),(496,9371909859830469214270),(497,136355146203204),(500,5704704025),(501,77077655063063985135042719),(505,71334740911058234872725699),(507,9445854494552153727129),(508,62129655504975),(511,8855337977572855316588),(513,8560262141533687939208),(514,8560293671679284551816),(515,77380144848956864285180080),(530,1121523314097201315),(533,1080966175351890032),(537,17115737490069793696729305591088021508),(538,1703885831416500806030362813710340),(540,315812612174597920999439743318107105574916),(546,8560262138234816569415),(549,47834460618777),(560,569519521534910338388012220568),(562,59380809392170),(567,579423041849193380587272323224),(568,15772115107),(587,3984978658963837640754),(599,7600896323567142273179),(618,118761685246007),(626,139652943790294),(628,8855401042256591568966),(655,900822187639668794),(656,927841590474686518),(663,139650191056955),(667,118761551306910),(682,67405768890801585246396594),(683,11946778787),(685,136355147202728),(703,69824827531289),(704,876589),(707,534855084150499426909029597330),(708,7158165463548002844818),(709,925741),(712,132507057873052),(714,16108069098),(715,981901272838471763),(716,900819986737152054),(734,112161730027669),(735,968378385838825619),(739,1035941175671111782),(743,85772108750997),(744,62129655382057),(749,1058450378587398298),(753,9187478466035623321762),(773,616563659809352239834249511062),(783,14351864145614343290884),(784,4746633558828444563785700221501602),(786,75264192600716638376313001),(787,14647012050793696116740),(788,14794586003383372529668),(789,131953610063892),(790,3186987),(791,1144030863786229810),(792,963883581633183830),(793,1121499123834806441),(794,14315015698961427202052),(795,127008827916394),(796,2285845),(797,14351918195407746891782),(799,14610172612439680614406),(800,1582161660512826952449269436645382),(801,3219755),(802,696325),(804,3219787),(806,954876382378442836),(808,7969822187946138304648),(809,3186971),(810,3219739),(811,7583809577),(813,1053959971824083030),(814,3252519),(815,1053944578661294138),(816,3285329),(817,3318091),(819,1153058409308414153),(824,119861129420868),(825,878301993499820183),(828,671779),(829,2711877),(832,995399983804268701),(835,1144014369366753362),(836,873800593164091450),(837,873790697559441448),(841,1053948976305422442),(842,8634040106778765353000),(846,1080992567657824340),(847,100065961246871),(848,954869784503271508),(851,62126366842921),(853,1080992569067528389),(855,51682885541955),(857,2292105426830165765949484571869188),(859,1148521271623344298),(861,8486466146493447602262),(866,900819988616413238),(867,56628808704041),(869,6912884791),(871,927837191354384408),(873,120960977592474),(874,6577299529),(876,3959873584),(878,483369),(880,1121523314298650777),(884,1459212463790161989),(886,1044962122311262374),(888,15435915332),(890,118761551593629),(892,1679549),(895,9187518984687434784937),(898,15772180658),(900,557092),(902,131953878958192),(903,1121523865060974745),(905,3652793136153727483908),(907,999919528028119194),(909,8523595807),(911,7584178250),(913,5704736793),(914,12818833495),(915,11275329595),(917,981897980142665818),(918,1153061707239088287),(923,927851486079336520),(925,999917878961954975),(1006,8560329690579088072873),(1007,972895730301067417),(1009,14462598659850004201478),(1011,2089281327771555914135819929124868),(1012,70729171052474814881349786),(1013,1121523315708190921),(1014,8523309111),(1016,2271830445472209030955562512285702),(1018,1541626551262151142884897198227460),(1020,423386199433158681),(1021,1062978719374139562),(1022,14499483139698522718212),(1024,393241),(1025,15772475570),(1027,999920078253678739),(1028,8154316667325106069658),(1029,1040415),(1030,2089303614319446410256819423412228),(1032,69824290562080),(1033,13356228766),(1034,876618),(1036,62129588420650),(1037,7584178218),(1038,9187383865151929393302),(1040,1121518367436087446),(1041,1769969080590188548),(1042,53882177364018),(1043,8670987649669941141674),(1045,53881774612516),(1046,9408767321931125080118),(1047,483364),(1048,116554340130821),(1049,968391031363518614),(1050,1040449725718405270),(1051,409605),(1052,855786745819873430),(1054,1148538315932745878),(1055,118761684787223),(1056,986406529182982294),(1057,7969961783585560518706),(1058,14647124667723489001476),(1059,1153058408234655928),(1060,1121523864994226360),(1061,1035920280856125542),(1062,5839167493),(1063,7584145444),(1064,4161200166),(1065,8523276326),(1066,5),(1067,1153058409979510985),(1068,13355507810),(1069,1153058409979633880),(1070,70125667485961969869537416),(1071,8523538494),(1072,1148521271623344282),(1073,843814),(1075,843846),(1076,2292179703837981985804768522665990),(1077,843781),(1079,69825297080375),(1081,62128715800608),(1082,8523489359),(1083,56631426211913),(1084,58830785011785),(1085,1157564758922961065),(1086,136905372803077),(1087,8523595831),(1088,8523538487),(1089,1121523864993988761),(1090,1040439),(1091,8191322755908301471890),(1092,968391031162069145),(1093,9372067505057135509588),(1094,1040435979809480854),(1095,70126220762173494508462216),(1097,5704663065),(1098,463922444504809545),(1099,5704925209),(1100,1121515067961319577),(1101,136902687924377),(1103,40134926082070),(1104,507929),(1105,3355680793),(1106,4161200150),(1107,7584186441),(1108,3020202016),(1109,391858252256043033),(1110,3691298838),(1111,14499438098204019703812),(1114,12684984469),(1115,1035952722691031239),(1116,210472778778042695788045320196),(1117,463924642386993193),(1119,1144046262184214612),(1124,62129655324720),(1125,1040471),(1126,1053968769662468258),(1127,8523309081),(1128,8523571259),(1129,4746633558828223189341617905713308),(1132,122060489261253),(1133,8634062631925674623125),(1136,116559172567189),(1137,876580),(1138,139652205330516),(1140,6107619408),(1141,62128514588745),(1142,5839167556),(1143,5704925257),(1144,7584186409),(1145,423386199232012313),(1146,770073),(1147,7583637536),(1148,463922444504834121),(1150,6577340471),(1151,981904030073307208),(1152,65289927183393321821347976),(1153,409641),(1154,7584071753),(1155,56631425949737),(1156,6912663593),(1157,69824827531334),(1158,116558433779774),(1160,6913015815),(1162,8670992136225057816730),(1163,7248601129),(1164,16108044397),(1166,3959873558),(1167,450596),(1168,7181492294),(1169,9187446923243293974664),(1170,7583637529),(1171,1144051210657792216),(1173,13221372007),(1174,1058467972988494019),(1175,9187564043225441697945),(1177,7584104516),(1178,1080985971058180305),(1179,6912925769),(1181,1121523865061089433),(1182,450580),(1184,128656686538949),(1186,15168135351),(1187,6107619353),(1188,655385),(1189,7583899673),(1190,8670969634171584471212),(1191,1040443),(1192,70126220681059766974955570),(1194,7584178217),(1196,8523276310),(1198,15705358435),(1199,62128111820870),(1200,5704851476),(1201,62128984334409),(1204,124257901691062),(1205,71032767728592055201939643),(1206,925776),(1207,107212853936277),(1208,1040453574143418569),(1209,972894627433340969),(1210,9187523502580377649304),(1211,1148554259388391598),(1212,1153061706769293471),(1213,1121517267924459668),(1214,12483739699),(1215,1153058409979502793),(1216,6107603017),(1217,1121517267924459716),(1218,51681946034245),(1219,59380540809289),(1220,7584178256),(1221,7584178249),(1222,1148554810352271576),(1223,1144036913717919918),(1224,75264229422133447861936277),(1226,128654404575394),(1227,1153058407294771353),(1228,8523251547150365376681),(1230,1080980472224153687),(1231,1053958868621434964),(1232,972895730300821651),(1233,1058450378654703779),(1235,7248633924),(1236,855787295844130979),(1238,106665178718262),(1240,72544035643022043967062128),(1241,51683154124870),(1242,14026522656),(1244,9187383865151929393300),(1245,59380809244745),(1249,102266796236894),(1250,75263712913305982071062686),(1251,117657945423934),(1253,131953878958138),(1254,139653681234029),(1255,8523595835),(1256,7181492262),(1259,6308888601),(1261,927846539149631651),(1263,128655075156022),(1265,7896044216647840079896),(1267,279798931323641768027426439172),(1269,1148540514955976878),(1270,7969961830873486770324),(1271,34088820334630),(1272,139652608213087),(1273,981902380738797652),(1274,126458199302230),(1275,126458065084500),(1276,855786745887121574),(1278,7248601156),(1279,1153058409375260825),(1280,140200215601210),(1282,1153058409308422345),(1283,1153058409308397769),(1284,1144016572148334655),(1285,15121510078609214046209153087049875460),(1286,1153058408301519001),(1287,1153058408100192409),(1290,12483739775),(1291,62129655324713),(1292,70126220951341722899071142),(1293,1080992566852026474),(1294,15121652085187000624538223610226065412),(1295,3355811881),(1296,7932955736791659724953),(1297,9371986440819572383945),(1298,1712222),(1299,999917878961954969),(1300,999917329071923353),(1301,1153058409375523029),(1303,1121514519010205719),(1309,925773),(1310,1153058409375260841),(1311,5704663069),(1312,963853888912842807),(1313,53881908928562),(1314,483359),(1315,51682885672982),(1317,62128715833376),(1318,17047683258),(1319,1040463),(1320,16644915299),(1321,1040449724912705686),(1322,1144020970262388862),(1323,1153058408234410137),(1324,1144031967324389459),(1325,14499523693536048365572),(1326,1153058409979240617),(1327,69824827531286),(1328,9445854489053589078169),(1329,696339),(1330,1121518367435841689),(1331,17047027771),(1332,51682885197843),(1333,574473699433001613256558190728),(1334,4899495972),(1335,75263823580189798806503448),(1336,1121515618521759768),(1337,8634067138825112166552),(1338,47832917008409),(1339,51682885148691),(1340,1117005968963780754),(1341,927837192025522216),(1342,954863186761908283),(1343,6912581673),(1344,3959660569),(1345,990909029164490907),(1346,10403119253),(1348,120960977551519),(1349,990912328101986453),(1350,423388398255300637),(1352,15772082339),(1354,128106796474565),(1355,6912884786),(1356,51682885673030),(1357,10805821589),(1362,10182981049200192692242),(1364,8191345281055881461912),(1365,13624737989),(1366,15167840403),(1367,1121528813870317752),(1368,56631157776454),(1372,990910679572381794),(1373,1035950523265114309),(1374,69521462848593782441025686),(1375,124808261599429),(1376,2693386778093149011972),(1377,204819),(1378,9187518980837935972488),(1379,30239925592086),(1380,113261375897751),(1381,3959873561),(1382,8523669551),(1385,884772),(1386,884777),(1387,9371630605862884007959),(1390,990912328102273181),(1391,6107602969),(1392,14966595740),(1393,131953878474810),(1394,139654621216831),(1395,1121528811856789657),(1397,1080977171944816749),(1399,1724175665335251857456874462953476),(1400,1153058408301404313),(1402,1121515067961442473),(1404,5704851481),(1409,1144031967324880980),(1410,1751954682080706564),(1411,8191340768108593004690),(1412,9408807852129016660127),(1413,1004406083547381919),(1414,69822679760934),(1415,7584186415),(1416,507933),(1417,999917328266371222),(1418,1486237360290619461),(1419,9187564044323074261144),(1420,409875400349900825),(1423,1121523315305283753),(1424,126455112851618),(1425,141304358961387),(1426,3959873568),(1428,1541626550355567458638367574507524),(1430,139650796011678),(1431,56631426277455),(1432,8670825501388973662362),(1433,129207382008015),(1434,69825095983166),(1436,5839167561),(1439,8634076146023695663258),(1440,53881573171255),(1441,571994493996662073095202496662),(1442,7583998025),(1443,9408681751889541669027),(1444,968380583385489559),(1445,968378385771577491),(1446,999917329072120009),(1448,963877533245440151),(1449,1121526613773295805),(1451,986405430141468826),(1452,819742003801809045),(1453,139652339548218),(1454,9408839397120100917434),(1455,67103315993896003271114898),(1456,75264155603631956639121576),(1457,1144046258962169919),(1458,130306423758996),(1459,9408924958364316131486),(1460,58830784995401),(1461,7932955736241568293017),(1464,121510733455532),(1465,1121523864993865881),(1466,876586),(1468,1148554810352115913),(1469,1121513418693992617),(1470,1121518367436087494),(1471,136901614297225),(1473,8523224525002509721750),(1475,8560095491302897246344),(1476,140203235983511),(1478,127008827957394),(1479,72544109294885952004866184),(1480,8523538491),(1482,9408879927315576184991),(1483,132506654589079),(1485,15503679651),(1487,1144027566728003710),(1488,1148544913002389655),(1489,8560329705973794521246),(1490,1040449724778561682),(1491,7010591510957521100953),(1492,9408668240539762811033),(1493,8523301092793580413097),(1494,1121528811856781465),(1495,5172566635175655127969315505381526),(1496,631414407657539508310186991769),(1497,972894630654967954),(1499,106664910282911),(1503,1053963273782206618),(1504,842270998262964375),(1505,136353267695774),(1509,139650460352638),(1510,136355147202628),(1513,1053962722549948575),(1514,15503605923),(1517,1486240109874995269),(1521,1144046261109653599),(1523,1035944472729141307),(1524,56631426162767),(1526,69822679760918),(1527,12818833502),(1533,69521130654043427144712274),(1534,126454038577214),(1536,954863182198333499),(1537,4161232922),(1538,71335294344902343807885467),(1539,7969853728537095381128),(1540,1144046262184001704),(1541,925737),(1542,139654084231294),(1546,1144051210657661112),(1547,120960977461407),(1550,1144030866068144254),(1552,139654621692134),(1563,8855365003568129228912),(1565,9408924973210071949495),(1566,963883583378350277),(1569,7969961827023786885278),(1571,1053953926456688786),(1572,15906349212),(1574,876585),(1575,15772246194),(1576,116559507521595),(1580,8117553799512148492474),(1581,126454038577246),(1582,100066832859173),(1583,1121515067961434281),(1584,1053959973032157290),(1585,8707921672961711890605),(1586,7969961822627082551445),(1588,71032361864182091096711346),(1589,837769594772381754),(1590,69521130789177803707940946),(1591,15705137349),(1592,1153058408234557609),(1593,1080963974650716214),(1594,131957100691615),(1597,69520614145177476433330230),(1598,1035920280856084512),(1599,954855490180751444),(1600,1080992568866046054),(1601,139654621479007),(1602,1035930177400258623),(1603,106663500800151),(1605,1035950523265114306),(1607,102266796572730),(1608,927842140230459543),(1610,963872580543479866),(1611,7896161336632336359482),(1613,131952670539835),(1615,8523251547150365376687),(1619,59380809392202),(1623,7584145453),(1625,1053942376886517823),(1627,954863186761891894),(1634,925743),(1635,770079),(1637,1144030867007455301),(1639,4746633558828149357329325988479122),(1640,131957301944492),(1642,483348),(1643,5704925213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6cc09482c30965 0x85c2ee83aa820b 0x49c18784b30c2e 0x8cc246810501c6) (w 0x7cc00c8003010a 0x95e10786b681c7 0x41215dc3790ab5 0x41604280030372)) (q (w 0x4142d5829f14f1 0x12dc5b8818f057a 0x21411980e3041a 0x6540f980190006) (w 0x41610b84b281c7 0x7a430b418f82c2 0x156c02083b50bba 0x21411985a50b56))) (q (q (w 0x38c0ca81f30032 0xaea0dcc003091a 0x109c1da83ab0082 0x17740a9855a842f) (w 0x234c18986170b4a 0x8cc0dc8a29042e 0x6540f98019010a 0x83425a84b701c6)) (q (w 0x8ba0a9c003091a 0x6e600c81f3057a 0x20bc03181030cd5 0x1e443dd875502ee) (w 0x76c36687070fa6 0x11fc39d41038ab6 0x16942d588d30206 0x172400180190372)))) (q (q (q (w 0x38c0ca81f3010a 0x2dc410984b5096e 0x234a071c153041a 0x49c0c5410381ce) (w 0x16b42d584b30366 0x7cc042801918de 0x54e00180e306a6 0xaba0c5c0410435)) (q (w 0x62c0dc8bb7038a 0x156c0818bd3199e 0x43c09b84b7095e 0x16b42d584ab0966) (w 0x54c46d85a518de 0xd4c0f980850032 0x167c00180e306ae 0x87c3d64003810a))) (q (q (w 0x1e7c4c284e88033 0x38e27f8300810b 0x6d440688390efd 0x1b3452389d1017a) (w 0x119c1b5836d0e72 0x12f426c87bb085e 0xc343e680030f5e 0x13642dd87d3034e)) (q (w 0x16ec01041038006 0x40e0018103026f 0x1d820a9c6dd0eb1 0xd341f1418b8dba) (w 0x1e120cac7a1006e 0x16dc08141b994fa 0x7ce62887848207 0xeba106c02d0c81))))) (q (q (q (q (w 0x40c4bb4217944a 0xcfc2a382168437 0x8459c84470e6e 0xcc21780390436) (w 0x23c31880090016 0x137426f81030c9a 0x23e00184bd09b2 0x2d7a081c4ff1681)) (q (w 0x257c3c1421786e6 0x4410b421b8f0a 0x185c2d6861c842f 0x1df210fc08f049e) (w 0x4dc10f422f840e 0xb4c36241378006 0x8ce0fd8562843f 0x195a14fc4c71531))) (q (q (w 0x15ec2e642bb85de 0xdb414f42bd84aa 0x49c18782dc853f 0x142161c1270e2e) (w 0x38c3c840518b4a 0x1ebc3e9842f00a2 0x2052028c0030f76 0x9c4476867f162a)) (q (w 0x141421787070d9a 0x1f3414f84950fa6 0xc02887af0f76 0x16ac1618bc281c7) (w 0xc2c13b86170c3a 0x1440d380e30efe 0x14609b808f0006 0xc2c2da807b1059)))) (q (q (q (w 0x4dc04b40e3851e 0x2c8c30b427180a2 0x9c42d781a68587 0x2cfa028c00300a2) (w 0x221c09383eb0026 0x4dc04780030366 0x2444341a780a2 0x1dec38f877c8367)) (q (w 0x1e3c4c5878284e3 0x2d2c5d242c98f1a 0x2e845ca883d111a 0x584082883c85a7) (w 0x6cc099816182ca 0x4ce0478051026e 0x1dca0d9c0cf1625 0xc31042f1914a))) (q (q (w 0x18721b0c137011e 0x49c59f43678b56 0xe0c1c08bc306d7 0xdb41bb82d086db) (w 0x3c5af819485a3 0x1bc46c80bb06c2 0xc3d781a705a2 0x2ee047813700a2)) (q (w 0x85c5af800f06c1 0x2ec3e689870f42 0xdc0d3806f05a2 0x1ebc0288137011e) (w 0x25e09b80970006 0x4dc04b80e3034d 0xc2c30b8367011e 0x1fc204bc08f012e)))))) (q (q (q (q (q (w 0x17427c83d907ea 0x1d54152811d02ee 0xedc0d984ab0966 0x2dd440a87a103ee) (w 0x1c1c028808f16d2 0x25c3c8814b0e72 0x17042e480030f5e 0x4dc5e181330f9a)) (q (w 0x1440478b5d0fa6 0x2ee2d78097812e 0x2ee05d8363054d 0x2ec41e81650585) (w 0x25c09b85b51786 0x7a2028c051011e 0x4ac1eb4097826e 0x98c10840bb8012))) (q (q (w 0x2cfc05d8b0681c7 0x3400580bb8012 0x8409b808f0b72 0x4ce028800306be) (w 0xffa0cac9190799 0x12cc08781570212 0x17cc0238195076e 0xd7c01085490be2)) (q (w 0x14430c89190266 0x172a087c003011e 0x87a0abc7ad0032 0x1df20d3c22f040e) (w 0x2f414d41b38d8a 0x14fc0a081b502d6 0xcec13782ed0976 0x12cc2568b3f078e)))) (q (q (q (w 0x325c0d3810d020a 0x84047810f02ae 0x1844099806f06be 0x14430c89190366) (w 0x8fc386410f8006 0x4140af82ad0566 0x2464010808f0a7a 0x144099800306be)) (q (w 0x15243ee86248283 0xcf4095805d01c6 0x223406982e500ce 0x16540af8125023a) (w 0x12cc1db819481a7 0x8409b814101a6 0x2364028813306be 0x18640878003011e))) (q (q (w 0x290a069c61100a2 0x1d42071c7871402 0x38c1388acb102a 0x12442f781b904ca) (w 0x142c19e83ab076e 0x43e2a3861906ea 0x38c103810b196d 0x81c0a940e38372)) (q (w 0x38c44d870d0cbe 0x4940338bd504ca 0x840878b3f021a 0x34c099806f06be) (w 0x23c001893511b2 0x2d82071c0510c32 0x43e5db8bab06ea 0xdd4285862516c1))))) (q (q (q (q (w 0x2d0c59f412b8a8e 0x1bc087812b013a 0x23c46c893501c6 0x4cc001835f0042) (w 0x184406980510c32 0x1bc1898096813b 0x4cc047809d0c2e 0x25e001805106be)) (q (w 0x17c429f81b50535 0xe4441e8475017a 0x9bc0868b3f020a 0xd7c16481a705da) (w 0x6cc0b0861700de 0x25c2d289190fd6 0x144010808f0266 0x25c0b082d30006))) (q (q (w 0x144010808f0266 0xc01085af0006 0x2c349400380a2 0x185a028c00d0012) (w 0x10542e8408f8616 0x2760068c36812f 0xa52069c2730c3d 0x2c62071c151029e)) (q (w 0x774586410f886e 0x23ca095c2f9050a 0x18ba099c45f13e2 0xacc3c082b704ce) (w 0x4dc58f8020826f 0x54621887c68283 0x1eca075c0eb0f79 0x11240a9c431085e)))) (q (q (q (w 0x186001806082af 0x586273800309d9 0x65628485490c49 0x11a0d3c5490bf5) (w 0x184c5d741b38746 0x123c56b888a8373 0x226c3ab41dd8886 0x8462f2844683d3)) (q (w 0x1ec41c68ccb1056 0x122457c8756842f 0x296421887c70282 0x6a43b684470f62) (w 0xe3466587b1042e 0xd743b642178fb6 0x8be15b82b5043f 0x1db411fc54f0bfd))) (q (q (w 0x99c11782850352 0x322c23c422f8fb6 0x2ecc04980111042 0xd645be409388b6) (w 0x2082131c06f02ce 0x1dba138c481157a 0x2fb4139c743119e 0x98c5ac429b92fa)) (q (w 0xa9e49e8780854b 0xbec33588110c75 0x5dc450806305fa 0x6ac37187710e86) (w 0xc0c143828d04ce 0xa9c30d85c903b6 0x11d2164ca2b0142 0xcc44f680db02ce))))))) (q (q (q (q (q (q (w 0x116c1f6835b0022 0xb2624082c908b2 0xa6a168c4c30eed 0x270c25e8821017a) (w 0x8e445a82dc8537 0xbf666a878285a7 0xcf63c3890b0f09 0x165a1acc8f50e95)) (q (w 0xbe43bb435d82a6 0xd9e2be87c086c3 0xdb6504852f18d5 0x54e1ae81530f49) (w 0xd7617582db06d9 0xde652c800302a5 0x4ca1bfc4d11531 0x12e2099c7c7086e))) (q (q (w 0xc3bb438380ae 0xe2e26484bf0f02 0xe4639480030e79 0x2e5a1cdc3bd0abd) (w 0x1e9a1d4ca53019e 0x2b7c3cc43af968a 0x110c3a3809b006a 0x59c5d1409b8f46)) (q (w 0x123c44c43b188e6 0xf1e25e887e876f 0xf3622d83ed12f5 0x2bc41e8c87b0bfd) (w 0xf442fe43d7856e 0x162413b806487a3 0x196006800b0012 0x1a8431884bf11f1)))) (q (q (q (w 0x171c5078a570e6e 0x169430c828b0e56 0x2415a80650006 0x1a82145c00d0016) (w 0x3400580090202 0xaba145c28b0d9e 0x1c9c34489ad0e4a 0x2e7c03282b3051e)) (q (w 0x77c3188ac901d2 0x24005800d0516 0x141421b85ea80cb 0x5c028872b0b8e) (w 0x1942cf80030b4a 0x3414581df0c62 0x217200bc0090016 0x26043504065890a))) (q (q (w 0x3a6006800b0012 0xcac05d84bd0c19 0x8401a8b9f0b3a 0x2c00680170006) (w 0x2ec074872a8177 0x5c45d85208177 0x2ec0ef863106d2 0x171c004800b001a)) (q (w 0x22ac36740e98b4a 0x13f4074868b0512 0x10dc00b86190a42 0x2ec0ef863106d2) (w 0x171c004800b001a 0x3a6001872b0b4a 0x2e7c00b88810a41 0x2ec0ef863101d2))))) (q (q (q (q (w 0x2ee004800b001a 0x192074c0bf14bd 0x3400480390066 0x2ec39b854d0016) (w 0x1cdc2a6885c80cb 0x2401c80330176 0x1caa145c00b001a 0x3a45cf80031632)) (q (w 0x10bc14584910d9e 0x2405d87370d42 0x1484318800b001a 0x22045cf40e9802e) (w 0x148431880e916f2 0x5e05d8737002e 0x2400b81df00c9 0x310a00bc00d0016))) (q (q (w 0x252436740658016 0x121439b84230912 0x240068017002a 0x142032c0650016) (w 0x5c00a85af12aa 0x146006800b0012 0x2e7c03288cb0c61 0x18da028c0510177)) (q (w 0x14434583851312 0x54211838d00ca 0x2c004800d002e 0x14449b85c680a3) (w 0x1a82028c0650c62 0x124424586cf112e 0x1cac21b80510e6e 0x2c00480650c62)))) (q (q (q (w 0x19605d8003001a 0x24cc19f80970759 0x154c5758a7b09fa 0xe40198065071e) (w 0x240068017002a 0x5602887370016 0x171c2a38065071d 0xcc0288737002a)) (q (w 0x2c00680090072 0x2e5e18009802e 0x14a2006c17300c5 0x562f3826d036e) (w 0x115c22c83ef0b79 0xce1a68746802f 0x2a01cc3ef08ad 0xacc3bd40518626))) (q (q (w 0x138400540658ece 0x5740bd409789c6 0x10451380d11202 0xc4c2dc800a8177) (w 0x51c25c40e98622 0x5ee0088bb282e7 0x6de3c3826f0ee9 0x12ac5448b3302c1)) (q (w 0x251c3a941df9556 0x1d82145c7c30f72 0x2a189c74b124a 0x12c2195c5a90b4e) (w 0x1a4005411d823a 0x170a033c06700d6 0x6427840698dda 0xe162098ba280d7)))))) (q (q (q (q (q (w 0xeb623c83b108e9 0xdd41d8c3530755 0x54c0ab8c6c87b3 0x24b4403806682af) (w 0x16ec271800a87bb 0x2a1f1c5b90c2e 0xf8c1f5c30f061a 0x26043cf43e38b72)) (q (w 0xffe1d787c287df 0x10063cf836f0f35 0x2cc2204c7dd1705 0xfb422d4419860e) (w 0x10a630683e0883f 0x1141d083a70479 0x1ff21d0c2b703d6 0x172a1a2c8af068a))) (q (q (w 0x186c2fd43a797d2 0x10ee2a5842d8566 0x5660ad8159055d 0x56e2d085a30015) (w 0x17fc2fe854d0c35 0x113e47587c68883 0x114e44782510645 0x1f3c21cc3690871)) (q (w 0x17fc445817708a6 0x2dec15987a3008a 0x110c39e870b0da2 0x2862229c54f01ca) (w 0x2e9a231c0130a1a 0x123c10b446b8562 0x17fc2ef888f008a 0xdd43d18a5d0566)))) (q (q (q (w 0x15140e5850b0a7e 0x5945cb43758fb6 0x1f6a0b2c9991706 0xdd452a81650566) (w 0xa0c15b892e86eb 0xa0e22f83790a5e 0x58213fc27f00cd 0x25e4005447f8826)) (q (w 0x13c2241c5b50b6e 0x1d220b7c4f302de 0x15f43b340338066 0x17c2698bda891b) (w 0xff40fd86690cc6 0x2e2406782b88947 0x183c2ff847b1742 0x199c2a3837b0c36))) (q (q (w 0x15243ee447b890a 0x1fac20983ac894f 0xeb6242854706f6 0x8a64be8a970451) (w 0x1d820a8c1510f61 0x1b2c3c544a9922e 0x27e04f8066895f 0x12be3c38437095d)) (q (w 0x12ee3de84370f8d 0x1d6a263c4c30f4d 0xef41dd44cb94ce 0x1e1456f87448777) (w 0x161a268c789077b 0xacc23a847902ce 0x4406a848506e6 0x26c3ca44d98026))))) (q (q (q (q (w 0x16d42db800a8137 0x111c055803289bb 0x2c5c2fe40338892 0x195c3a044df8bf2) (w 0x1d5a273c8a109c7 0x99c09544ed912e 0x13be187800a8257 0x2aa2283c2b7034d)) (q (w 0x12ae25e84ab1556 0x14863d188790f9d 0x149e285850d00cd 0x1f62297c2b3163d) (w 0x1fb43c3442b8856 0x14c630284c90eea 0x1e4c1bc81030f01 0x39a081c5310faa))) (q (q (w 0x136c073c01100de 0x199c453809a8a63 0xc01a861b0856 0x1e1a04dc9190042) (w 0xd34055844b19aa 0x1d1217ec0ab05fa 0x239417e8757129e 0xbf604d8003006a)) (q (w 0x26c17e843b0205 0x26e0108003006a 0xbf600180351839 0x2c0a215c9e30e91) (w 0x318427f842b0202 0x10ae17e8003006a 0x2b1444782230361 0x35414080450447)))) (q (q (q (w 0x9ca06ac5490566 0x25f40da8c1d0526 0x8421580d506da 0xa72139c003006a) (w 0x8421580d50a92 0x1141398003006a 0x9cc128831e84e7 0x8421580d506da)) (q (w 0xcaa139c003006a 0x10ac13987eb09b6 0x69a04dc09b0042 0x8400182738c36) (w 0x63a14ec09b056e 0x3342358409131e 0xadc2a480030396 0x12240678054831f))) (q (q (w 0xcac0c7810300ab 0xc01a829d0b52 0x1fa01ac09b0042 0x1bc073852712d2) (w 0x26e15b8b1e80ff 0x30f40bd4103891e 0x1e4c14187bc82f7 0x1fa44be89c30bd6)) (q (w 0x49407384bd02d2 0x17e458f861b0566 0x17b427d80030a92 0xb22092c5270a1a) (w 0xacc08185490006 0x14c4092418f963e 0x10a2092c5270016 0x2e6c126428386da)))))))) (q (q (q (q (q (q (q (w 0x12f40b481630506 0xf6419582b30206 0xc58f861b0bba 0xa0e2a480350bf2) (w 0x19c5d9839d170d 0x14fc14185ef01ce 0xeb42ef832b0206 0xc30d85dd07b2)) (q (w 0xa0e2a480350bf2 0xa0c0f2853d0765 0xc58f861b0bba 0x1fa0f2c5490bf2) (w 0x311c5d9407f824e 0x71c03f80e70966 0x1ef4026878080ff 0x1fc25e86050eae))) (q (q (w 0x2862026c003036a 0x63c026853f02f6 0x186c2d3832b03ca 0x2c7c15981030006) (w 0x13601a85490bf2 0x186c2d485a70249 0x152400185f9009a 0x1fe1c58774809b)) (q (w 0xc42981dd1159 0x118c12f81b081cf 0x23d2092c1ef03da 0x63e3a1817b80fe) (w 0x6d40e5848101ce 0x39e02680350206 0x71e2a482b30445 0x15240d381250c35)))) (q (q (q (w 0xd7430383e0824b 0x96c11280690bda 0x982034c0750006 0x32ca034c0690486) (w 0x1f5203ac60711c6 0x67c001807511c6 0x1a6022806903d6 0x6740d8805b080d)) (q (w 0xd541f9407583ce 0x181a0eeca190bc2 0xc0ee85ed06ba 0x2a145ab41dd8df2) (w 0x2dc40ee83e716ca 0x77602281eb04be 0x2ce2938abf0165 0x14fc19583371511))) (q (q (w 0x77402e80b31432 0x1140f5825f16e2 0x974231825f041e 0x2ce034804503d6) (w 0x94405988010ead 0x17d4034807503d6 0x39c23181c7024a 0x11424085490006)) (q (w 0xd4081804d0916 0x1a624083d0809b 0x1d625e836316f9 0x1f52059c61b1455) (w 0x3ac073c8cb0a42 0x122c2fc41258006 0xd4059861b024a 0x2482092c04d0006))))) (q (q (q (q (w 0x229c3e5860500ea 0x1d648c84011436 0x1f640eec8a70f45 0x39c075807503cb) (w 0x4942a980031232 0x1eda03ac04d006a 0x39e3e4879d10ee 0x49624082470125)) (q (w 0x11020f3c48f0e1d 0xd5c2de41ed8916 0x2dc422b8459177e 0x88e03a855883df) (w 0x854262843f1519 0x18b431d861f0092 0x2882024c6750cee 0x2b7c3d642258616))) (q (q (w 0x90e248848b0ea6 0x13f40d188450bd5 0x86412c87cb0cde 0xc8c14285af05ea) (w 0x1df40bb82670642 0x76c15b82b30ea6 0xc3e187030d92 0x1e7c12185530bfe)) (q (w 0x2bd210cc0030f86 0xc3e1879f0486 0x68c10a85628487 0xeec335862d160a) (w 0x22a417b82f504b2 0x2a405183210646 0x18ac0bb8acb123e 0xadc15987530efa)))) (q (q (q (w 0x1f0c10c87d10486 0x1c0c36481db0006 0x22043dc42158e6a 0x16cc00542198fb2) (w 0x8402a80750b62 0x2e94239888c8487 0x289c0b4881284b7 0x96a12ec4890fbe)) (q (w 0x289c3ef825d0b7e 0x1da212dc2b50912 0x14cc4d0425d9206 0x32c5c642838a4e) (w 0xa7652983ad0197 0x1df412ec26704b9 0xd765b9825b06af 0x1da42f782651205))) (q (q (w 0x12241ae85490506 0x85428a85ea8507 0x40c3d6898111da 0x1ee421b86dd0ed2) (w 0x1f0c3c782690506 0x3345c442158006 0x33613b830b0552 0xcfc042881d16c1)) (q (w 0xd8c0b6841511da 0x13a427984f1017a 0x1ee425f87ad0046 0x972042c2830f86) (w 0x216042877d0206 0x85404282b50199 0x1df410c80858006 0x29844ce40cd8506)))))) (q (q (q (q (q (w 0x1ee406682b5141e 0x21430d40cd8506 0x2d40bc4085819a 0xaa40848107180e) (w 0x3340d98882819b 0x34415a82770fbe 0x4c419487f482f3 0x1ee210ac49f093a)) (q (w 0x130c25f87d9044a 0x29fc146858d042a 0x9ac1368ad50e12 0x1c0c36482850bd2) (w 0x8660d482770e6a 0x1f0c00181ed0041 0x1da404287cb0432 0xa3210cc2b50e1a))) (q (q (w 0x8641ab422595de 0x123c2ff42199136 0x2424578876884bb 0x123c04287cb0c36) (w 0x16d42db809c8507 0x344067877d0506 0x276042821904e2 0x13842ac8bb1070d)) (q (w 0x1f7c2ff861b0c26 0x1df415a8a0f144e 0x27422d80a1127a 0x2762478219010a) (w 0x1f2a141c0d104e1 0xa0c3dc879f126e 0x1f0a141c0850432 0x2143e5800300e6)))) (q (q (q (w 0x283a1abc2190f3e 0xd5e1ab835d8c36 0x6e457080471245 0x1bd4207838706ba) (w 0x1ee40688a270fbe 0x123c10c808506ae 0xa0e1418a0f056a 0xc3e143578c56)) (q (w 0x116c050835686bb 0x1cc3dc4357891e 0x2d425b84588717 0x1f4404e838a873b) (w 0x1e7c04287cb0de2 0x2761ab833f0432 0x18040dd82b70ed1 0xc5b1861b10a2))) (q (q (w 0x2143e5809d0f86 0xa0e24782830efa 0x1f0c14184fd03fd 0x2143e58357013a) (w 0xad402380b8813b 0x8641f740b981a2 0x27401087c30f5a 0x65c125409d810a)) (q (w 0x2f8a0ffc5ed0556 0x86622f84bf06ba 0xe3a13ec27d04fd 0x2fc3a3427f8b62) (w 0x2fec63d8469112a 0xaae55680de8507 0xd5e04b872d0011 0x1dda1aec9eb08e9))))) (q (q (q (q (w 0x2743a9438b923e 0xf9e04e828a87b3 0x3721f7c4e30ea5 0x3c06d40dd801e) (w 0x3e007812c81b7 0x4b206fc01101bd 0x9ec03340118022 0x25604a8066825b)) (q (w 0x19a094c12900cd 0x35c03340b18162 0x48e091806681af 0x4b2033c11f00cd) (w 0x4b65d5811f84f2 0x93213cc2770831 0xc0a0424d8246 0x9ee282839a8283))) (q (q (w 0x4ca030c22300c1 0x47c63441339102 0xe6e27e83a68447 0xdc2141c45f0505) (w 0x96c05c4371909a 0x85600d82148173 0xc5a0dec9110379 0xd1218bc50b0a1a)) (q (w 0x208c28d85190346 0xac424380ba874f 0xbee17d86068177 0x1e4c3c3861912fd) (w 0x19621f9c4c3097e 0x45c1fa803f0cc2 0x2240988cc709e2 0x1e0c1f9849f093a)))) (q (q (q (w 0x304223834d069e 0xfce3c284310b92 0x1e1c3c986191455 0x5dc27984bf0986) (w 0x26043c281030e8a 0x1321fac7910a92 0xfd43c444018b3a 0xfd63c187910802)) (q (w 0x1e0c1fa88a70f1d 0x2b8c28f878e880f 0xe6c1d387e28813 0x1dbc4be82f71146) (w 0x13444508ac316f6 0x1ab438c86e70e8a 0x1d6c204889b195e 0x1e3c5718c0b198a))) (q (q (w 0x123c1e844098f16 0x106615b80030042 0x26043c144298812 0x1e2415b8ae70857) (w 0x1e1220cc4290832 0x10a42a7841904ba 0xfcc2044419856e 0x2df21f9c0210f12)) (q (w 0x13f430284bd10b2 0x10a61f9878b0f26 0xf4214dc2470535 0x10a45ad443b8566) (w 0x10a400184088853 0x208405e80ee8813 0x112e25e84f28883 0xf403987870882))))))) (q (q (q (q (q (q (w 0x1d6c3c5874502ee 0x272c1f98b790f06 0xf621480030f12 0xf450782910edd) (w 0x10a41f989cb0c32 0x28ac257403d8eb6 0x1dbc20486190a9e 0x10a4001878907e6)) (q (w 0x186452e4409807a 0x10644a587448883 0x2dec3c184410f1e 0xfcc214803d0812) (w 0xfce06b8270807b 0x65205cc4890171 0x122c4934195825a 0x123c4b744098a8e))) (q (q (w 0x10a622e84570833 0x118e01e8103191d 0x272a234cc0b0eb5 0x40c23182b5125e) (w 0x31343c64463807a 0xf4605878f0b3a 0x11ce261860488d7 0x2b8a235c46b0eb5)) (q (w 0x25c21fac40707ea 0x279c3c389d7097a 0x2de43c4878f021e 0xbdc45181ab0006) (w 0x1dbc4be822106da 0x228411b83f516f6 0xf435686e701e6 0x3ce23584630e8a)))) (q (q (q (w 0x88607981010f09 0x2ce43c243f58e8a 0xfd4244878701e6 0x12441fa44638f06) (w 0x24ec3b743f588c6 0x118e1fa803d0a82 0xfd4148809b0eb5 0xf4110874508c6)) (q (w 0xf414e84068137 0xa143ad81f9192a 0x1b9c5718c0b127a 0x1e3c07987850e32) (w 0x1e12110c2670136 0x8843a280f307d2 0x3cc47787848443 0xdec021827e853b))) (q (q (w 0x9fe2a3825b090a 0x10545b083630679 0x1e1c108833f00a6 0x76c14e878304fe) (w 0x8843b784ff0f1a 0x1e142f2803d0136 0xd8c10d405381e6 0x15243128195094e)) (q (w 0x3cc01e80530eb6 0x8843b7809b0f1e 0x14e27f878d09f6 0x26c3c7819508d1) (w 0xf427f878d0ede 0xc3c4842b0442 0x3cc3c280530f26 0x3cc4b1878480a7))))) (q (q (q (q (w 0x1e0c029809b0f1e 0x65630d8a0480a7 0xef4108c2b50dc1 0xf4110876f00a6) (w 0x15fc3c3421b81e6 0x1d143c28195090a 0x8843b780530422 0x1e4c079809b007a)) (q (w 0x86c3c4403d8006 0x134c38d403d807a 0x26e597860480a7 0x2a92079c3ed06b5) (w 0x57c008408d811a 0x57c0074195990e 0x15f43a8415f832a 0x86e2be879c832b))) (q (q (w 0x1eda110c57d0f55 0x163c1e0427f8afa 0xe0408f429d8afa 0x33c0658384867b) (w 0xf2065c47908ea 0x1864533438194ce 0xf061238918877b 0x17fc4e682b30535)) (q (w 0x1c8c1108481131a 0x153c16083c1032a 0x16944ae43c19232 0xd9c48c84370bd6) (w 0x9a41e0827f0006 0x2e441e0827e87d3 0x1f221e0c3e9139a 0x1b7424643e98afa)))) (q (q (q (w 0x135c00543c18782 0x13244e643f589b6 0x169446589cc880f 0x1204110442b9232) (w 0xabc29e84790202 0xf0401e82770612 0x9fc06c825b032a 0xdc48c832b0856)) (q (w 0x273411586068857 0x10ae21589190b4a 0x186420343e987d2 0x17a444a44079232) (w 0x15f40734463850a 0x117c1c6842b12ba 0x153c12382c881cf 0x22ec41f82988593))) (q (q (w 0x12044ae848d0376 0x39c13f842b0042 0x273411589df07d2 0xe3448c82c90006) (w 0x8400180e704fe 0x66c16d42998856 0xcd455f80d70df2 0xa8c533803d128a)) (q (w 0x9c4001843b0542 0x12042ba80270bfe 0xe3414c842b0042 0x24a150c0e704fe) (w 0xf21f4c481056a 0x1204533809302f2 0xa642158919024a 0x10ac00180210542)))))) (q (q (q (q (q (w 0x496073827f071a 0x6540498adf0441 0x39c13f838d0856 0x2a6a14cc12506ce) (w 0x11c084810702ba 0x91c51382b501a2 0x9fc1c689190532 0x2b7c0ca410981ce)) (q (w 0x9fc24084890442 0xa66092836701ce 0x130c4e68c3b1319 0xf0401e84f3097a) (w 0x4941b3891902ee 0x1f7a150c1950532 0x4241508a271576 0x9fc1c6842b0532))) (q (q (w 0x91c246410981ce 0x257448c851d0352 0xa6621580e704fe 0x277c14c8517123d) (w 0x16ac1ab42998212 0x210a150c6190b5a 0x17aa115c9df0456 0x277c133842b12ba)) (q (w 0x8ac30c89cc86af 0x10c4110848109be 0x277c14c826706ae 0x9fc09283670212) (w 0x2afa073c91901ce 0x39c01b410987da 0x4961b983b081cf 0x110c0108adf06cd)))) (q (q (q (w 0x215a115c0370856 0x2464073821b0916 0x10445354299806e 0x394021842b0766) (w 0x277c5bd854d0916 0x2de44e6827f1102 0x39c10d822b0442 0x101c4da80371232)) (q (w 0x88414c817704fe 0x116a14cc0370456 0xd9c1cc8105150a 0x275c25e84c316fa) (w 0x2de44e6848b01ca 0xdc48c80e70436 0x105411582210532 0x12f4245846e86af))) (q (q (w 0xa6427984c306ce 0x2de44e680e502ee 0x39c10d822b0442 0x4d21b9c0371232) (w 0x2cfc14e810d0152 0xdcc06c800b0462 0x13344108b4d06ce 0x13cc25e84cf0986)) (q (w 0x5dc14c8357024a 0x8845bc848b139a 0xdc2a6858d0456 0x436073821b1232) (w 0x24642a6893b13bd 0x654073821b0922 0x10c447e8037021a 0x2574110802106ce))))) (q (q (q (q (w 0x1232092c42b006e 0x39c10d8291076e 0xdc092810d032a 0x4945d689de824b) (w 0x86c01b810d032a 0x1d72073c91901ce 0x5e434a410d95aa 0x123c56a87650996)) (q (w 0x2b9c30c854f01ce 0xad4507892f0bfe 0x2b543ac4125891e 0x21dc3ba8247026b) (w 0x13fc073892f0ef2 0x65609287710ef6 0x65410dc2b70269 0x2b9a0cac12501ce))) (q (q (w 0x39c09281950436 0x2abc240818e832b 0x11421c418f832a 0x120424587750ee2) (w 0x153c0c787790bfe 0x1aa438a80e7026a 0x4d60ca87430dc6 0xe9c1948a810465)) (q (w 0x19b411b862d0c3e 0x228403183230cd6 0x2b4c28c8ac30346 0x63e27f81770b02) (w 0x1dec2e480e703b6 0x1d0c37186a90e2a 0x13bc30b421b832a 0x86c15c42218b56)))) (q (q (q (w 0x251209ac195026a 0x1c8c3a3421b8a12 0x1c8c3a0422b8f2a 0x15f425442338ebe) (w 0x116a11bc7b50f6e 0x91e5ac867306b6 0xa664b7808118c9 0xa763e18adf07b1)) (q (w 0xf0a1abca8505a5 0x305c4b543738cf6 0x9e425886d30016 0x251454883dd0252) (w 0xec614887788733 0xe6613b87050731 0x1f0c3dc810f0ef9 0x23d41ec43b387b2))) (q (q (w 0x25ec084845a876f 0x9f42f741098902 0x101e4f884f68783 0x1d32215c2b504b9) (w 0x23bc3d244399296 0x23d43a144698f2e 0xacc096899888d7 0x25543ec40e981d2)) (q (w 0x2b7c0f4412d8faa 0x1db43d880750f8e 0x12ec2f541e9825a 0x1e0403a826709fe) (w 0x154c0f480b316f6 0x7943ea812d0eda 0x4b63ea87d90af2 0xb6c18483070015))))))))) (q (q (q (q (q (q (q (q (w 0x15cc20683d483cb 0xf56058845883d3 0x91a237ca950125 0x12045be847902ce) (w 0x123643987d8848f 0x303210bc2170f45 0x25141c0422f845e 0x10ac2ac812d0a12)) (q (w 0x3242888944894f 0x2f2c13b8705019a 0x11c24784a7024a 0x8ba023c217056a) (w 0x11c3c08217091e 0x1b443858ac0808f 0x11c3ab87a30e7a 0x1c22023c76d0352))) (q (q (w 0x163c136826b044a 0x3360d48ad5050a 0x1ec439e86d10e16 0xc2400542258eda) (w 0x2a1421382d304f2 0x8be13b845b076a 0x6a4117833f0e11 0x8be2a6842b0916)) (q (w 0x2f2a13cc9cd15a9 0x10ac0218279045e 0x894606854d043e 0x2a62021c0470eda) (w 0x23b419f84f1088a 0x1f8a10fc491008f 0x45450588230772 0x14440f442258a02)))) (q (q (q (w 0x2c422d41e98026 0x327c64882a8845f 0x4741e9809e84f3 0x36a08ec1470286) (w 0x36e4b8883502ce 0xb4e20e84c109e1 0x10a1dac1290471 0x7721dcc003085a)) (q (w 0xee40eec5850aa6 0xee600187d90086 0x8421584530ead 0x10c1dc854f06ea) (w 0x67c48f43758006 0x153c12e804503e2 0x976001804304be 0x1c2c3ea89cd031d))) (q (q (w 0x9f41da418f8da2 0x164c23882030ff6 0x22943c982eb031e 0xadc3ab8acb017e) (w 0x76c24a839104ba 0x1ef45b885c90f02 0xc1ba80430592 0x10c245823e831f)) (q (w 0x25bc22d423f8006 0xec077425d86a6 0x4a40c8819703d6 0xbac13e85ef0472) (w 0x2fc56583e10f26 0x97c2a7878108be 0xadc12e875702ee 0x10c1ba8b71047e))))) (q (q (q (q (w 0x12dc0c7848b0006 0x8e434f88208077 0xc82077cb710aaa 0x64613e80ef05d6) (w 0x1ef40c8836d0641 0x1d5c0bb825d0076 0x63c245823f056e 0xc25b83750086)) (q (w 0x124424480288077 0xec3d8814105fa 0xa201dc0030086 0xec3d882430922) (w 0xbf400180430282 0x281c18a87a28053 0x1f64014861b02ee 0x63e00187570076))) (q (q (w 0x107421082f710d1 0x24f427c88a50152 0x1614109870b017e 0x11bc123419182ee) (w 0x222c3de80b318e2 0x1e04021861b0322 0x6463ec87570886 0x6420f5c48b15e9)) (q (w 0xdd424a8391031e 0xec0148b71096a 0x73c3e7418f8006 0x16140c7848f0206) (w 0x1e0401d87d90052 0xa6001804306ea 0x7f201dc0030ded 0x13c219418f8cca)))) (q (q (q (w 0x22b445583650312 0x222c3d18369017e 0x1b4439e84430916 0x13e3e787570f02) (w 0x1214248837909d9 0x1f1a0c8c7b1042e 0x5dc24641cf80e6 0x1f3c0e780290956)) (q (w 0x110c445848b0f46 0x123c3ab804f08a6 0x10a027c0430322 0x2a2a0e7c04f04e6) (w 0x1e4c22e83c107a6 0x101c0148acb03be 0x14240e782b30f02 0x10c3ec812d0846))) (q (q (w 0x13c24587a30902 0x644247875702ee 0x1e042008132825b 0x1d5c027812d08a6) (w 0x644221848f1116 0x284153404f8086 0xa41cc804f08b2 0x17412f81ac825b)) (q (w 0xe7405882e50b22 0x114c59287808323 0x6443ab81770086 0x1e4c62c83cb07a6) (w 0x13c0148459025a 0x114c153412d8086 0xf5c0c8c0430eae 0x6b6021804f0142)))))) (q (q (q (q (q (w 0x73e021804f07ad 0x68c58288450d0d 0x22a412c866b0cde 0xbd413382850646) (w 0x28c22983210f02 0x73c3ab819102ee 0x1b44385812d0f8e 0x28e02185c903b6)) (q (w 0x1ff420b858307bd 0xcfc335866d0c76 0x22a422d82590776 0x2a417a82f70646) (w 0x6b40c88321050a 0x1b44385873d0f8e 0x28c3ea85c903b6 0x1e04133804f02ee))) (q (q (w 0x4b6021875708a6 0x28c096802914e5 0x10c02783d7009e 0x5440e784ec8147) (w 0x10c05187b10282 0x154c10b40a3809e 0x4dc2ff412d8086 0x4b6096804f0086)) (q (w 0x2ca09bc9f1008d 0x1f64021812d03ba 0xa455c41418146 0x1f3c27e812d009e) (w 0x54605187d90b0a 0x2dec33a80d30f01 0x1e8c19486e9030a 0x213c24e85eb1266)))) (q (q (q (w 0x1f1c25d844f13e2 0x10c368870b02a2 0x5043de812d0886 0x28c3ec87cf09fa) (w 0x34c2a4892681a7 0x10e021804f0146 0x28a4491815d0a6d 0x119c234404f891e)) (q (w 0x19242be83c28147 0x6e41c340d38652 0x13f4488412d881e 0xbc01581e28283) (w 0x2d245c4861a82a3 0x32c23c842509b2 0x152408c86eb06f6 0x1bec2e481510dbe))) (q (q (w 0xac0f041518282 0x25643714185805e 0x1c2c0c286df0a5e 0xb40a887030c32) (w 0x1bba0a8c1410df6 0x120424486db0202 0x22b4371415182a2 0x1bec017802d04b6)) (q (w 0x3b437741858282 0xac01685491456 0x1b6c0a086fb02a2 0x78c38140ed830a) (w 0xbc015848110b6 0x1b7c0a086fb02a2 0xe54377402f81da 0x54433386eb005e))))) (q (q (q (q (w 0x50437d802b0062 0x132401d870a8057 0xb4018846d0046 0x32a015c02b0de6) (w 0xb62a5837b090e 0x11e2015c02b0e0d 0x14345a4402f82be 0xec43b240318a16)) (q (w 0x1d7409587708077 0x1d8409587748197 0x1f9a095c8cb01db 0xc0c31a41418606) (w 0x61618187fc82a3 0x17e015830300bd 0x646181802b0c75 0x6b601583030c7d))) (q (q (w 0x6e601583030fc5 0x189a0e7c02b0c3d 0xc0c50e41dd8056 0xac45741df8056) (w 0x78e015862883c3 0x296a0fec02b13cd 0xc0c56042178056 0xc0c00e423f8056)) (q (w 0xac422401d8056 0xc0c01580a48487 0xc0c01588b8814b 0xc0c01581f884bf) (w 0xac18186b283f3 0x1e015800684e7 0x10d20dec3030379 0xc0c10642a78056)))) (q (q (q (w 0x561818014841b 0xb96181802b1651 0xd120b7c02b02dd 0x128a17ec3030056) (w 0x85218ac02b0606 0xe9a10ac02b0606 0xeea1a2c3030056 0x1221b2c3030056)) (q (w 0x332024c02b0606 0x892066c3030056 0x1d72015c02b0606 0x2fc14b81890376) (w 0x2dc3a040bf84ce 0x54205bc0bf0e8e 0x73c0a840bf8322 0x6ee0f186588313))) (q (q (w 0xc3e241e3865e 0x8963dd8c83097e 0x17214bc1290961 0x8e41e585db023a) (w 0x317208ec12705ba 0x155c12642dd84ce 0xdac0b4812705c6 0x2a22181c27d00de)) (q (w 0x5a40b38555023a 0x1fa08ec30304fa 0x313c2594169927a 0x49c08e827d0606) (w 0x3f407a845a823b 0x894572860881fb 0x1fa2181c0030fb6 0x1b418182770612))))))) (q (q (q (q (q (q (w 0x4e08e8013024e 0x80c631822d1615 0xf4c2878a8916e2 0x2292012c11d004a) (w 0x210405e877f15ca 0x41419d89450006 0x1b400983f50966 0x4e012811d024e)) (q (w 0x4161fa810516f9 0x123c07e83d10255 0x10a06fc04301be 0x4ae00180fd8c0a) (w 0x5a622d80a102d2 0x5ac181c2eb0c0d 0x37c0b4848f02fa 0x12dc4a0833b128a))) (q (q (w 0x47403784ad0966 0x4c08280030086 0x960368127004a 0x4c01284bd0255) (w 0x960b882728027 0x1de2028c31100a1 0x1be3a787bf021e 0xf417988cf07dd)) (q (w 0x2c127861681bf 0x2dec022411d82c2 0x8643dc4161838e 0xc2c10e886082d3) (w 0x71e02d838282fb 0xc6a10cc4e11699 0x98c13842018402 0x47c06b824a843b)))) (q (q (q (w 0x8042da80508497 0x21bc51782fe8403 0x98e1528270849f 0xa963b88acb0e8d) (w 0x44c0fb81f506c9 0x19740e141118222 0x8f413e4113835a 0x16dc10086168387)) (q (w 0x182a0fac08f0b3e 0x2d9c0b381f782c6 0x59e18584130b5a 0x80601e85ad0441) (w 0x1e62110c443075d 0x4043a682211136 0xbfe26a87768443 0x2b9a09bc1370f65))) (q (q (w 0x1f0c080874d056e 0x68c12f43118442 0x163c2c6834d1056 0x13f41888799130e) (w 0x96c17f425f8d7a 0x1d341a686710912 0x10c12f87bf0202 0xbfe11087c30c32)) (q (w 0x1e64248802d026d 0x186412f87bf05fe 0x1d3411087c30a9e 0x23b43d941378202) (w 0x110c1ff83f70912 0x4dc4cb8799069a 0x12e209bc1010e9a 0x88624089830dea))))) (q (q (q (q (w 0x6e212fc1190f85 0x2a417e82f70736 0x1ddc49e8ac31142 0x23fc44c8b7b0e9a) (w 0x8d40d1825f0f32 0x1af4657884f13fa 0x1f0c2c281370f4e 0x275c1fe805e8153)) (q (w 0x7ec45181fd0cd2 0x99c56582f70346 0xe2c27f8819102a 0x9545bd87c10eee) (w 0xc8c3cc85af04a6 0x5dc4a5861b1142 0x40c3a687c30d7a 0x4dc3d380a90f7e))) (q (q (w 0x7f64f884f28153 0x22841b082b31092 0x10c0f3874d02ee 0x1e9c054854f0c32) (w 0x112c10040a9826e 0x1ecc09981771596 0x153c52e8a2b0eee 0x1e9c05482890e9a)) (q (w 0xa2421c4133826e 0xe943cc81330f86 0x2a609b87a70152 0x25ea099c28102c1) (w 0x33209bc98304c6 0x58605487630d7a 0x1d8a100cc0b0f85 0x118a12fc0a91816)))) (q (q (q (w 0xfcc04942638992 0x98c3d9848102f2 0x86c4a287bf0a22 0x2a43b181a90f32) (w 0x7da0bcc2770e0a 0x35c275806d0612 0x88c54883770bc6 0x122c13b87050b3a)) (q (w 0xad43a6817703fa 0x5843d3817903da 0x5e612f80430f86 0x2a43b182910eed) (w 0x7f61b38ad483ef 0x2a43b181f702f2 0x7f42cf80a90702 0x1d8c10080a90ec6))) (q (q (w 0x12437440a98152 0x329c2328a3b0b9a 0xdec26d83848093 0xdf41e7417992e2) (w 0x7f6211879a83ef 0x472100c01302b5 0x86e30b830f0b56 0x154c111cc0b0ec1)) (q (w 0xa0608c879684bf 0x2a425f816904be 0x167c11b425f8006 0x12fc12f85410a9e) (w 0x2b5211bc0030152 0x843b0820104fe 0x12f42a0854f0002 0x8dc02184c913e2)))))) (q (q (q (q (q (w 0x132403a865a84bf 0x9fe4f881690086 0x1524284894501d9 0x10c264827f01d6) (w 0x1d8450b879684ff 0x9fc00085490a8e 0x10c26489f1097a 0x97c0b4858502d2)) (q (w 0xc0544001846e 0x8de26484bf0086 0x1eda12fc58502d1 0xe943cb427f846e) (w 0x29445387610f4a 0x8dc26286b911e2 0x16d413f80a902d2 0x27c430b830f023a))) (q (q (w 0x23dc3b040a5897a 0x5dc442807f0566 0x17ec5f1823714e2 0xc021835f0bf2) (w 0x29612f8001014a 0x6dc6018499152d 0x185c0fa80a905d6 0x29401e84bd0006)) (q (w 0x3ac13f82370f6a 0x141c3b0411d846e 0x10c4678c0b0e96 0x5a4052803d0006) (w 0x27c20dbc11d046e 0x9fc08e81b70b5e 0x81c24d855e823b 0xf20dbc07f09fe)))) (q (q (q (w 0x7d602180a5129e 0x1ed217ec2370ec1 0x302c1f342ff846e 0x6da188c1f50006) (w 0x2a4052803d04be 0x28f408e81f50006 0x296000831105fa 0x4762d580510c2d)) (q (w 0x17ec15b8237138d 0x47403f800105da 0x625e80a513e2 0x27c4000821b0079) (w 0x1fa000c0a5097a 0x29452e81b7910a 0x600080030086 0xbf20fac0e715a9))) (q (q (w 0x10a000c001189a 0x413f859f129e 0x8041af421b814a 0x167c4f8821b007a) (w 0x6052800104fe 0x29600181b70085 0xbf20dbc3030551 0x103459f41f583ea)) (q (w 0x4c0028b510966 0x8040fa421b86be 0x4001861b06be 0x7d415981b683eb) (w 0x9dc2ec842b0436 0x12f41af8201014a 0xc02180010c36 0x6de3038042814b))))) (q (q (q (q (w 0x29401e82f30006 0xab2052c0030086 0x6bc02280fb0c22 0x16ec0e5852f01d2) (w 0x3ee2a486190566 0x62605380ad0311 0x125a0d7c2730645 0x9fc05280a909fe)) (q (w 0x18641f3857904ce 0x3ec03f85af04fe 0x3ee00080a513e2 0xc9c0f0826d0bd5) (w 0xbfc089852c83eb 0x6e412181f511fa 0xfe40d184c5035a 0x33144fe884f10d6))) (q (q (w 0x186427e83e70b0a 0x294054800113e2 0x3ee07d82ff03b6 0x6e20fac13b02bd) (w 0x302c0b442018c86 0x3ec17e80010c32 0x2082052c0a513e2 0x16d404b800b019e)) (q (w 0x16c1f28cd105ce 0x5a600182211306 0x5a60b4821d09b9 0x42428785110161) (w 0x87404940b182d2 0x24642da85b70016 0x183c5be41698902 0xaf4024421b86f6)))) (q (q (q (w 0x8d419381bf0736 0x87627e89210a32 0x186a110c089093d 0xacc01a81a70b3a) (w 0x186c33340358042 0x9ce06080a884bf 0x42c65b821f0ee9 0x110c2a980a510de)) (q (w 0x270c021410b8086 0x13428483ac843f 0x87c26181610042 0x10c221803d0216) (w 0x87e23980a88217 0x110c085827f86be 0x19e4196410b8086 0x215424e80c1014e))) (q (q (w 0x10bc1af80a906fe 0x110c05280ed1386 0x148c085838d0086 0xab407c83ac855b) (w 0x3e62a3810b0886 0x17ac13380cd0eb1 0x1aa2066c4fd0862 0xec066801b127a)) (q (w 0x3e422180210152 0x3c43b840cd8216 0x285207cc0431302 0x3e40b0844306be) (w 0x1dc2066c043019a 0x4c408b40f99302 0xd4533410b8112 0x334221835f007a)))))))) (q (q (q (q (q (q (w 0x35201ac043043e 0x85422340cd84b6 0x29c0d281a10692 0x30414287410e8e) (w 0x23a06ac431112e 0x35208bc61902ce 0x335c17240d584d2 0xd241a0882f14c6)) (q (w 0x8ac2188645088e 0x11e20b0c4430466 0x226c4c881070366 0xad4441848901a2) (w 0x1f7c0968a26820f 0x110c52b81070172 0xd424480d1056a 0xce22180328173))) (q (q (w 0xc0548431090a 0xca083c0b9006a 0x2e400180a90862 0x302c3a04033806a) (w 0xc14e810102cf 0xcc62f81a1806a 0xf2019c1070172 0x263408b854d02c2)) (q (w 0x2e408380330882 0xce01a80030152 0x2634506854d01a9 0x29400180a90882) (w 0xcc01a8619007a 0x68205cc035022e 0x6f206ac2b50566 0x27d43da814d195e)))) (q (q (q (w 0x127c16980990652 0x298c66b8023093a 0x10c42798645088e 0x1c4a083c2a9017a) (w 0x27d454c884d14d2 0xc2c06a810682c3 0xc042f5803d04ca 0x12741f3890502c2)) (q (w 0x29421880b9093e 0xd400180a90066 0xc4c080a88173 0x241404e40d5806a) (w 0xf2083c0350c32 0x10c404e811704ea 0x1e6c01a80030152 0x69605c849101aa))) (q (q (w 0x83432780d30469 0x12741ed814f018a 0x111c523829f14ee 0x110c0d284f302ae) (w 0xd400180a90862 0x1e6c07280a5051e 0x2e424880d50f2e 0x15340d040c58066)) (q (w 0x2e424983970bf6 0x2e601980c50886 0x45c01e827517cd 0xc05484310342) (w 0xacc01a80c50886 0x331410640b98172 0x2240a687f9148e 0x13cc1ac83b705a6))))) (q (q (q (q (w 0x2e430c8449093e 0x10c401980a5018a 0xa3c01a80030152 0xd8c0748b608067) (w 0xcfc3fc8a990e8e 0xc0548431088e 0x13cc01a80330846 0x2941ac84f1082a)) (q (w 0x2e42d283b68173 0x2e60528033006a 0x2e54584833d08f9 0x16e42dd8ba10016) (w 0xd401980b9018b 0x3562dd809681a7 0xcc01a80b901a6 0x34e07383c48173))) (q (q (w 0x127450f82bb06c9 0x1ac43ae879d02ea 0xf40e5810709e6 0x52c5d482110c2e) (w 0x9e4005826504ee 0x16bc2dc809d00a2 0x2a421885bb0b4a 0x29415a80350006)) (q (w 0x39601980b904b6 0x11fc4ff85391751 0x39412d82b50c1e 0xce01a80330172) (w 0xf1205cc54901a5 0x110c05140e58b0a 0x290c1fd83708147 0x11a42cc8267093a)))) (q (q (q (w 0x29422184310146 0xc05480d316e6 0xd42d780350066 0x28c2d780b88147) (w 0x169404e40a3806a 0x196a051c0350146 0x263404e85af008e 0xd405185470922)) (q (w 0x14f41c74047814a 0x1042dd85b9171e 0x12444c68047056e 0x11e01a80a30a8e) (w 0x2634023802d08f5 0xd405185470922 0x11e3078474805b 0x28e333848506f6))) (q (q (w 0x111c65b81f9123d 0xc05484310892 0xd401684430066 0x1dd44fa88fc805b) (w 0x1a14329810a8173 0xfec0b0803f0602 0x127c47489850132 0x13cc0b888ed093a)) (q (w 0x2a421882731366 0xb405280350006 0xc05484310172 0xfe019802d006a) (w 0x26654c8a630e25 0xc04085826b0375 0x1abc04c814f0bd6 0x127424f890509e6)))))) (q (q (q (q (q (w 0x11244768a630046 0xfc05c84310c8a 0xc0548431014a 0xfe0168033006a) (w 0xd400188250151 0x2e62cf895c8133 0x2e404c82a112f9 0xfc0168033006a)) (q (w 0x213c16e85ea8173 0x225c3a940d389fa 0x2a421880d3013a 0x34e01980350006) (w 0x10c42f5826701f1 0x31c56340e989fa 0x193c26084c50372 0x904470865081f3))) (q (q (w 0x7415b8041025e 0x213c499819f196e 0x264133826d0efa 0x34c0748553090a) (w 0x2e4218844309fa 0x2a4019802d007e 0x292a00ec0350006 0xd140c4816d01f2)) (q (w 0x140c28081ab1372 0x28405680a70e9e 0x2643cd82850eca 0x1614605893d1126) (w 0x1b043e58267168a 0x117c05c801d0ef2 0x2a4019802d007e 0x1d0200ec0350006)))) (q (q (q (w 0x59c1ec402d9596 0xd604382948067 0x73c335800d02a1 0x1b541a181ab0346) (w 0x245c27e8519047e 0x14c00a400d9586 0x13f453682850136 0x135443e87590352)) (q (w 0x1be40f440158196 0x202201fc20b1346 0x1061f684b9027a 0xd5c22c845b01de) (w 0x14c18c815a80a7 0x154c2fc861b0876 0x4d2029c4d904fa 0x10c14d805309aa))) (q (q (w 0x154c2fc861b0876 0x21e43f846a80a7 0x10ec0218053014a 0x266263887e80a7) (w 0x10a04dc0210ee6 0xcc40794087810e 0x29423a8093026e 0x26c0298087097a)) (q (w 0x14e021801d0876 0xd5c22c804108b5 0x26e0ca80208083 0xa240ca82910ec9) (w 0x25a05cc01d0f52 0x743d440978b6e 0x70417a82928197 0x3a6418824281a7))))) (q (q (q (w 0x3be3b180030ed9 0x2844b988030075 0x1df41328195051a 0x1d640d48c0b050a) (w 0x743b9848b1132 0x3ce605877c8077 0x3e600e877316f2 0x329c13d83bf0091)) (q (w 0x44c1b1852a8093 0x105420e814b0756 0x16dc2da85cb0016 0x6ac0d180490ef6) (w 0xcfc07c87590aa6 0x8d442784fd13fa 0x122c1c686a90ef2 0x1dcc5bc877d0b0a))) (q (q (w 0x41e0018777003a 0x281c10d807f09e5 0x5dc00e8773020e 0x4643b841078e86) (w 0x4662a781e68227 0x82410183f51299 0x1dd402a815a825f 0x4d42ce877904c6)) (q (w 0x1dc408c87590352 0x1dcc247898d0f02 0x8541464055803a 0x17a4135826d0e12) (w 0x1543bb82d1050a 0x6a4569858f0b1a 0x26343c081190eb2 0x15600e8773091e))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140754200215647),(1,2089179),(2,117658147291287),(3,382845553429651460),(4,136903023509662),(5,13825851550),(6,4132557117900443557892),(7,981874339568910491),(8,981891931754954907),(9,120410818961567),(10,338961285172964022935145150911499698233435),(11,8744747601617900372123),(12,1080980472223924305),(14,2039893),(15,884741),(16,136904634491092),(17,6107619350),(18,34155032438489284805361668),(19,129758010237125),(20,136904030511230),(21,16451042332821105475138180444626051076),(22,756688304241827880),(23,8043753311867665350811),(24,1040456322922045591),(25,1121528259886120984),(26,279253416822349843),(27,16644915309),(28,1067474072463122637),(29,1121506820348911670),(30,16711630906),(31,8707921668562860073123),(32,65894427121808319333154968),(33,17047691390),(34,13423018121),(35,1157565306464035014),(36,1260139123480003810055887431170166471581253636),(37,15906611389),(38,1121524965579645097),(39,9187446939737511895176),(40,140201558532279),(41,9372067512210001567896),(42,75264524646599271057137718),(46,13691617436),(47,222656339492894),(48,8855491125801930940616),(49,1369155862324903968),(50,9187532492732100952104),(51,873801142919995547),(52,9372067503963463155881),(53,1080980472224006228),(55,8486484158690920022103),(57,56630956449865),(58,1121528264315855017),(59,7010587004608040460358),(60,9408681751889541128290),(61,8670969634170040967327),(62,855785096552456355),(63,117659958763574),(64,89620667891861),(65,1148520721666203814),(66,1121528264113987696),(67,1144051206764822622),(70,10182981076688318988309),(71,1153061707239088311),(73,616563660768709048951132160152),(74,106663500800149),(75,140203504951511),(76,981901275522826295),(77,75264524655622965469323318),(78,136905305038960),(79,7158138430403755819156),(81,1148554809681043657),(82,16711860319),(84,16711893082),(87,10182981046451145187346),(88,5172631015614960260021968904454297),(89,9372067517708633825493),(91,60452489771343999662743607),(92,77380440019381143030931558),(93,968384433085554841),(95,23576857594774246886965252),(96,6107602964),(97,5838921759),(98,1148544913472413879),(99,10256777031044749778962),(100,873798943896707223),(101,136904634433638),(102,1121523315238166697),(105,56628540227631),(106,140203236516055),(107,968380584794800279),(109,69823399142073763710132376),(110,963859941059395735),(111,9187559514883782541439),(112,963870386419859607),(113,30239925477407),(114,13423149169),(115,1917037),(116,1788045606406217762),(117,1144046262184230998),(118,963870387090743382),(119,92367433187368),(120,8523571255),(121,131953609588777),(123,990909029164458135),(124,9408960984412219424809),(125,136903560339551),(126,17047691358),(127,1049463522445557957),(128,696345),(129,1121523315103834265),(130,75264266333643692385353882),(131,9408960984412220227638),(132,9187500984034565619860),(133,1270046982769172501),(134,109962437951560),(135,50033617985561),(136,32342123319915156093493252),(137,109963377516598),(139,9408961006405674295479),(140,1121528812661973145),(142,1153061708514443447),(143,13020618931),(144,1080966177365360752),(145,873801142920011931),(146,9187564044874709131417),(148,986394983572717723),(149,16711901278),(150,349852647002596779718345780633672122441878),(151,8670956121173679104171),(153,9187518997331549954200),(154,9187564044874709123126),(155,616563660916283001540808458392),(160,255039224581488759049782706180),(169,119861130461267),(172,824256599485063327),(173,16175161502),(175,119857237680279),(178,8892371076209278599337),(180,5172631015614775725026137013944429),(183,34155622599188905575260164),(185,121510666272957),(188,70126220951344472684929225),(189,117659958427673),(190,631414104503711368321770504344),(192,7248076835),(193,118761550553143),(194,1769956437951479812),(197,117659019165755),(198,1400997),(199,119687567117331783479476250),(200,213860246470686),(202,9187564044874708885558),(204,574464934093543529900582158500),(206,15906152610),(211,1153058409308160169),(214,217708537167902),(215,34155032438479938755198980),(216,11544076450),(219,17047691326),(220,215509513912350),(223,6912663587),(225,909835989534859443),(227,14832844973),(228,67405768890801585246396599),(230,1148518522038804630),(231,1751936541212688388),(232,1080992567792042070),(234,70126220825230486764150952),(235,1035923583082487970),(236,1035927981531652258),(238,1787965338231652356),(239,225330175238654026754770034692),(240,1769950939722170372),(241,10441303043316683784196),(242,7600905337914900496554),(245,1121513418694000809),(246,1144051208845598904),(247,8634062633576015929516),(249,116560716169300),(250,119859452272791),(251,8670987646370668118211),(252,46733874995221),(254,1035937873042128977),(255,8486524692189158899862),(256,164382223220766),(258,1062978719441445059),(259,3959873562),(264,1121523314298642585),(267,1769961388371099652),(268,1148536116775346377),(269,77682892871240831584608457),(270,2292179712603690513889682608545796),(272,423388398254989331),(273,117659019386966),(274,16644751455),(276,1035930181091786834),(279,7969952814328316182681),(282,62129655570479),(283,16710885463),(284,855786745484386458),(286,909835989534924979),(289,1787979085415464964),(291,616559127186155482906608713880),(293,69521167601592367714730146),(294,8633950029289935356063),(295,9187446939733753028663),(299,631420149132809441467375648930),(300,11216124826914795126824),(301,1121523315238166681),(302,7969952817077162311832),(303,9372067517708566716617),(304,131953275027628),(305,572013783363952676),(312,75264118741675603815604374),(317,486447590541058127),(318,13020651699),(319,136903426269311),(320,117661166870614),(321,69520614145209362740338770),(324,1153058408100077721),(325,1080983771698888816),(331,8117553791814291906722),(332,7969961822624532332693),(333,616566985277810478990073602175),(336,1148554810352132283),(338,900819991233364027),(339,207993875905334571048628273156),(341,1017931175744962711),(351,8634067138824910356628),(353,1148554260193722558),(355,1080992566852518001),(356,628948804481543224874180722857),(357,1080992566852517996),(360,981884782848499766),(361,7584047183),(362,9187455946936901091496),(363,118761551593527),(368,846779546229661850),(371,1062978719843958959),(376,954863182198325270),(381,1040431),(382,1121513966234492968),(383,1121522765414580319),(385,1564799),(386,122106156644342787438133278),(393,963862689435492438),(394,2576101250941131395784070798860322),(395,127008827957397),(398,5152311451789907329214400867582106),(405,16175128734),(418,14499627254886598590468),(424,11953868503918762827842),(427,855786745484214421),(428,117657945489494),(429,112163609419970),(430,9408812373322172489902),(431,136903896236219),(439,8523751527),(441,11990861072357764194370),(448,139654688358568),(452,1035945575865450695),(457,1220663),(460,1058466873409495223),(461,62129655570511),(462,986407079945412761),(463,6235508460302409097270),(464,338959789466915542880078902795948510199972),(468,1085494518219350169),(470,1121523315976626377),(473,9187559532479055839344),(478,1157562009606488123),(480,15168192699),(483,14966317111),(486,9187451444438664585364),(488,1144051209046786217),(490,8117540287062723543193),(492,136905304703000),(494,8670969634721742938274),(497,1153061707843297467),(499,1121528263242072176),(500,616563660731806546457364209847),(501,140201558532283),(507,9445854494552153727129),(508,62129655504975),(513,8560262141533687939208),(514,8560293671679284551816),(516,9372067517708566700233),(524,9187455946937571967125),(527,995414279200546964),(532,9187469457736521506972),(533,1121523864859762841),(560,569519521534910338388012220568),(562,59380809392170),(565,100065759445046),(568,15772115107),(569,1040475),(575,14967029918),(577,1153061708111732919),(611,981901275522916436),(613,139650460352552),(618,118761685246007),(620,9187446933141247565976),(622,17114685598),(623,9445854494552153833624),(626,139652943790294),(627,92369178206270),(682,67405768890801585246396594),(683,11946778787),(704,876589),(709,925741),(712,132507057873052),(743,85772108750997),(749,1058450378587398298),(773,616563659809352239834249511062),(793,1121499123834806441),(796,2285845),(801,3219755),(810,3219739),(811,7583809577),(832,995399983804268701),(846,1080992567657824340),(851,62126366842921),(853,1080992569067528389),(859,1148521271623344298),(861,8486466146493447602262),(867,56628808704041),(873,120960977592474),(876,3959873584),(878,483369),(884,1459212463790161989),(888,15435915332),(890,118761551593629),(892,1679549),(895,9187518984687434784937),(898,15772180658),(902,131953878958192),(1007,972895730301067417),(1012,70729171052474814881349786),(1021,1062978719374139562),(1025,15772475570),(1029,1040415),(1034,876618),(1037,7584178218),(1040,1121518367436087446),(1042,53882177364018),(1043,8670987649669941141674),(1047,483364),(1049,968391031363518614),(1050,1040449725718405270),(1051,409605),(1057,7969961783585560518706),(1059,1153058408234655928),(1060,1121523864994226360),(1061,1035920280856125542),(1063,7584145444),(1064,4161200166),(1066,5),(1071,8523538494),(1072,1148521271623344282),(1073,843814),(1075,843846),(1077,843781),(1082,8523489359),(1087,8523595831),(1088,8523538487),(1090,1040439),(1092,968391031162069145),(1100,1121515067961319577),(1101,136902687924377),(1103,40134926082070),(1104,507929),(1107,7584186441),(1115,1035952722691031239),(1119,1144046262184214612),(1124,62129655324720),(1125,1040471),(1126,1053968769662468258),(1127,8523309081),(1128,8523571259),(1144,7584186409),(1145,423386199232012313),(1146,770073),(1150,6577340471),(1154,7584071753),(1155,56631425949737),(1158,116558433779774),(1162,8670992136225057816730),(1163,7248601129),(1164,16108044397),(1166,3959873558),(1173,13221372007),(1177,7584104516),(1179,6912925769),(1182,450580),(1189,7583899673),(1190,8670969634171584471212),(1191,1040443),(1192,70126220681059766974955570),(1198,15705358435),(1200,5704851476),(1206,925776),(1207,107212853936277),(1210,9187523502580377649304),(1213,1121517267924459668),(1214,12483739699),(1217,1121517267924459716),(1219,59380540809289),(1221,7584178249),(1222,1148554810352271576),(1226,128654404575394),(1231,1053958868621434964),(1233,1058450378654703779),(1235,7248633924),(1236,855787295844130979),(1240,72544035643022043967062128),(1241,51683154124870),(1245,59380809244745),(1250,75263712913305982071062686),(1255,8523595835),(1259,6308888601),(1261,927846539149631651),(1263,128655075156022),(1271,34088820334630),(1272,139652608213087),(1273,981902380738797652),(1275,126458065084500),(1276,855786745887121574),(1278,7248601156),(1283,1153058409308397769),(1287,1153058408100192409),(1297,9371986440819572383945),(1299,999917878961954969),(1301,1153058409375523029),(1311,5704663069),(1312,963853888912842807),(1314,483359),(1318,17047683258),(1319,1040463),(1320,16644915299),(1326,1153058409979240617),(1330,1121518367435841689),(1331,17047027771),(1335,75263823580189798806503448),(1338,47832917008409),(1342,954863186761908283),(1345,990909029164490907),(1346,10403119253),(1350,423388398255300637),(1352,15772082339),(1355,6912884786),(1368,56631157776454),(1375,124808261599429),(1381,3959873561),(1382,8523669551),(1385,884772),(1386,884777),(1390,990912328102273181),(1394,139654621216831),(1415,7584186415),(1416,507933),(1424,126455112851618),(1430,139650796011678),(1434,69825095983166),(1443,9408681751889541669027),(1446,999917329072120009),(1448,963877533245440151),(1449,1121526613773295805),(1461,7932955736241568293017),(1464,121510733455532),(1466,876586),(1468,1148554810352115913),(1469,1121513418693992617),(1470,1121518367436087494),(1471,136901614297225),(1480,8523538491),(1485,15503679651),(1504,842270998262964375),(1510,136355147202628),(1527,12818833502),(1534,126454038577214),(1536,954863182198333499),(1537,4161232922),(1538,71335294344902343807885467),(1540,1144046262184001704),(1541,925737),(1546,1144051210657661112),(1552,139654621692134),(1572,15906349212),(1574,876585),(1576,116559507521595),(1581,126454038577246),(1583,1121515067961434281),(1585,8707921672961711890605),(1590,69521130789177803707940946),(1593,1080963974650716214),(1594,131957100691615),(1598,1035920280856084512),(1599,954855490180751444),(1600,1080992568866046054),(1602,1035930177400258623),(1603,106663500800151),(1613,131952670539835),(1615,8523251547150365376687),(1619,59380809392202),(1634,925743)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2227489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x26343c082d10c09 0x3cc00e8773091e 0x1520a6c2b70eb2 0x534001861b0076) (w 0x1dca01dc48f0bf2 0x302c0424055803a 0xa243ac85f90a82 0x8ba042c055091e)) (q (w 0x2a4013812f0ff6 0x1dd401e8471002a 0x180c00ac26314ce 0x15640ca81a90ef2) (w 0x2b542ba8085071a 0x123c2fc82890eb2 0xda44d9402780aa 0x9c2cf8780825f))) (q (q (w 0x17e41448559032a 0x2141c68055091e 0x1dc42a680f2804f 0xa242fc8759004e) (w 0x17fa013c055091e 0xee02a848f0076 0x1e043bc80150ee1 0x1df430c85410a9a)) (q (w 0x2b54605857513be 0x9c02a848f0352 0x1df200ac7590076 0x153c0f580858226) (w 0xec2f98055002a 0x153c0424015804e 0x5423540278aa6 0x5408380528077)))) (q (q (q (w 0x26344a5877c81e7 0x1dc400a8743004e 0xec052848101e6 0x294240805300aa) (w 0x9e02a80150076 0x1d0c354838d000d 0x1e3b981db002a 0x2ac00389610ee1)) (q (w 0x15242e480b30ee6 0x180c00a8743004e 0x9c2ce8134800f 0x1c3be801d0ee6) (w 0x28c2d28084800f 0x5ec01380070f02 0xea003c0150e86 0x1dcc15c884900fe))) (q (q (w 0x1c00a8541003a 0x44c0838408804f 0x743b9877d002a 0x8dc5584027804e) (w 0x54043403b86d2 0x12f423082d080ff 0xec3ba848100fe 0x1de43018015071a)) (q (w 0x25d201dc055004e 0xec3b8848b0a9a 0x1de46398007002a 0x137a01dc055004e) (w 0x3e4089877d0c32 0x1e040038759002a 0x1cc3b840078076 0x1c240848b0eea))))) (q (q (q (q (w 0xec3c080030eee 0x1e013877900aa 0x17c18240158efe 0x1b4c104800a804f) (w 0x81413e812905c6 0x7d416d403b8026 0x17e0fa82e280ab 0x172a03fc27703ca)) (q (w 0x4ec00740858836 0x2a605487c4810f 0x1f6a01ac08b0069 0xf43c8408b8086) (w 0x1bfc03c87a88157 0x1ea427e82b30616 0x1e600e830b0dfe 0x1e430d81a7117d))) (q (q (w 0x181203cc01d0566 0xd7c08b8043098e 0x1e40b2801d00f2 0x1d2203cc2b304ee) (w 0x169408b40f39296 0x1e4605875e81f3 0x1e600e80f90f5a 0x1e603c827f0085)) (q (w 0x10c083c4730151 0x45e05286048227 0x10a011c02306b1 0x11c406b4135822e) (w 0x4ca0a6c2770e0a 0x123c1ea41338206 0x64c02f89a8829f 0x31d44bd80dc80bf)))) (q (q (q (w 0x17c04182b506ae 0x3e4185807904ee 0x31d4007405f8226 0x7344d4860b0276) (w 0x9dc5cd805f055e 0x17e08980f90616 0xcd4047824d08fd 0x1044bd845d0bea)) (q (w 0xc2c15482b506ae 0x44c03c82770bde 0xb8c11c89948107 0x1419a80f6811f) (w 0x260a047c08f190e 0x20c04780d7066a 0x1e413b805f0bde 0x5f202fc1130616))) (q (q (w 0x16dc55f81d70df2 0x1044bd845d0916 0x17bc0a7880306ae 0x9dc02f87050616) (w 0xfa041c0790226 0x268c2ed813b1892 0x44c185805f0106 0x14441058826807f)) (q (w 0x51c174405f9346 0x31d409e800e8107 0x17c5cd808310c2 0x44c07c830b038e) (w 0x200c107400f807e 0x57c157824503ae 0x9dc35b8861027a 0x44c0e380830616)))))) (q (q (q (q (q (w 0x8a007c00f007e 0x1c140a680c9014a 0xacc15480bd168e 0x44c1858277001e) (w 0x4ec12b40238152 0x1fa40af803f80ae 0x18cc5a382a90046 0x44c185800f0566)) (q (w 0x26c002400f84ee 0x4a419c8075138a 0x1bfc03e82a90fd2 0x1e42f78013051e) (w 0x18cc159800f04ee 0x3c00180430606 0x29430480428047 0x18202fc00f0006))) (q (q (w 0x144c5a8842b024a 0x17c17589f9032e 0x1e42f7801303fe 0x17e011800f04ee) (w 0x2fbc13b8c9f0fd1 0x17c286850b0252 0x9dc2f780030086 0x72202fc00f014a)) (q (w 0x4c4e28b7d060e 0x202030c079001e 0x22dc207824b14ca 0x1bd403083390a66) (w 0x212407f898308b6 0x1e42f7805f0902 0x7b40118277001e 0x17e00780790006)))) (q (q (q (w 0x27c36984550805 0x8e418382a30012 0x4c28981290a8e 0x9745bf82770bde) (w 0x122c00781ef00ae 0x18602f82b500f2 0x11dc03ec0a50c11 0xbac4ed82a3080a)) (q (w 0x122c0308b7f0086 0x3c001805f00f2 0x158443387c88107 0x13340dc864303f6) (w 0x241188605099e 0x1423a8b4d06c6 0xb041718555055e 0x84c27d80430026))) (q (q (w 0x65c5cd817f01ce 0x9dc2f784590336 0x7bc02b80610102 0x17c03c82b50916) (w 0x1aaa047c00f0006 0x116c04780830a9a 0x17c15a80610102 0x3c24581ef00ae)) (q (w 0x41403e406180f2 0x1f2040c0030086 0xc1c0408a850212 0x17bc001804305d6) (w 0x18415a827700f2 0x2c8203ec05f001e 0xabc0cb81290a16 0xd5c0848023000a))))) (q (q (q (q (w 0x18402f82b500fa 0x3c13b80790bde 0x8e45b882be800b 0xad403e8357000a) (w 0x3c03c827700be 0x4a41818238800b 0x1c141cc8a9116e2 0x3c0018043000a)) (q (w 0x2cb2002c27700f2 0x12041e6400f89ba 0x123c20f814e8047 0x6da02fc02301c2) (w 0xbac002800f061e 0x1861c98006801f 0x26187830d0011 0x1e60218b3501d5))) (q (q (w 0x1f6382809505c5 0x206382812905c5 0x1b4c14b82d90e09 0x25345b8800b0816) (w 0x20e10482030026 0x1a047c4370505 0x18204dc00510fe 0x13940b54061800a)) (q (w 0x32643f8042813f 0x2de11180b700dd 0x5a01cc3f10071 0x305200bc0570d02) (w 0x11e423a80f5012e 0x115c4bd8331150a 0x12940e340d78902 0xb5c240833108ea)))) (q (q (q (w 0x5c02e859101ae 0x15a45a983c105be 0x1400385650072 0xba00bc481001e) (w 0x9f463187fb066e 0x80c16d82df0bda 0xb3c04084b8805f 0xbc101805b08e2)) (q (w 0xbe0078481002e 0x8e413e87fb0971 0x5c101805b005e 0xccc631402f801e) (w 0x1f401cc5ed04fa 0x80c017845712f6 0x5c2388481001e 0x143c1e48c04805f))) (q (q (w 0x3f202dc0950e0a 0x33c41084bd012e 0x7dc173896f0016 0x8c28783550792) (w 0x1f600b802f00ba 0x20613e89150781 0x174011805b00fa 0x5c238800f005e)) (q (w 0x33c20984ea805f 0x11e423a839d06ba 0xccc198824705ce 0x1bd402c850f06a6) (w 0x19c04040598902 0x11c400b802f00b2 0x7f200bc00f000a 0xf9c4b6858513fa))))))) (q (q (q (q (q (q (w 0x29407e85af0b3e 0x1bd4017c33f06a6 0x143c2b98083002e 0x166238800f0102) (w 0x16e02189f10c09 0x143c23885730106 0x19e00b800f0102 0x17d42f881f1016d)) (q (w 0x57430b828b04c2 0x8f40c684510292 0x167c2da8389014a 0x11403385af09ba) (w 0xb3402c848b091e 0x1c2b982e70106 0x143c2388017000a 0x15c00780810e0a))) (q (q (w 0x15bc340845c80b3 0x3c04080590666 0x2c2d7809e80b3 0x1bd4208848b0712) (w 0x20438280170386 0x8242b7802f001e 0x4fc16f803b0556 0x1640a18145016a)) (q (w 0x143c2388017000a 0x1fea017c00f0102 0x16bc09a403b8106 0xf240e184110712) (w 0x5c38284510972 0x17202cc48b0076 0x117201cc3550072 0x18401c845b00b2)))) (q (q (q (w 0x2043828471005e 0x50c20c402f801e 0xb5201cc45d08ae 0x11640ec85fb0742) (w 0x168c2ea85d70ba6 0x166c0d881430b3a 0x12c01c835500ba 0x15a42b382df045a)) (q (w 0x140408705005e 0x16a017c471001e 0x5c56e811b09ba 0x1d9201cc567005e) (w 0x88c478810d126e 0x17c40f881d51362 0x3f2022c0450bea 0x12e00881630c2e))) (q (q (w 0x12c009847f07b9 0x1424780a5008a 0xbc2388017001e 0x18422c40458e0a) (w 0x164402e8227008a 0xd4c198819d0072 0xe62ba847106aa 0x117422b81390831)) (q (w 0xa201cc02f0072 0x5c05284b90c0a 0xb6401c868107e2 0xa6007802f0e0a) (w 0x11c401d84b90851 0xa42b983330792 0xbc38282d90a1e 0xe43408a828073))))) (q (q (q (q (w 0xb6401485730666 0xbc00787050a1e 0x10c17c8078801f 0x14284815b000e) (w 0x4a409184dd0152 0x3c01783c1002e 0x264021400f88e2 0x5e1af8005000e)) (q (w 0x42a014c01d001e 0x127c24e808903c6 0xa142f580c3030e 0x2943d28267127a) (w 0x1400382c102a6 0x3c35a835f0152 0xbdc190402f803a 0x18e4063403981c6))) (q (q (w 0x2c4401a88a1015e 0xb4c0c8403585e2 0x504294403b8c8e 0x127c20e85e5087a) (w 0x1160ba813109ea 0x6ba01dc03b015d 0x275c0bb8421083a 0x88201dc0450076)) (q (w 0x2a5a01dc03b087e 0x772022c267087e 0x17ac2508187065e 0x12c0df80e88097) (w 0x6e432a810b008a 0xe401d84c1035a 0xa142d787a901a6 0x1c1608267127a)))) (q (q (q (w 0x1ad41af80a9000a 0xa401782a10f5a 0x1d22007c00f003a 0x1e9405288f31136) (w 0x23c43af80a302a6 0x1eb42bc88a70f2a 0x1400380170b4a 0x7400787ab06be)) (q (w 0x17ac27f8750802f 0xd64014c437021e 0x1c05282670152 0x5c081800f000a) (w 0x91a017c00f009a 0x8c22d835b0662 0x86c1c9803b8902 0x28ac0818005000e))) (q (q (w 0x11600b8549005e 0x28ac00282c90c35 0xb82025c0170a92 0x17c18e897b02e6) (w 0xc40268317190e 0x36c41a84d90bda 0xbc022804b075a 0x5c081800f000a)) (q (w 0xc62398042805f 0xc41f1821b0595 0xc600b800f005e 0x3c12f802f0595) (w 0xc601880a90006 0x17ac27f88f10ecd 0xf9c0e8843704ce 0x3c0178005000e)))))) (q (q (q (q (q (w 0x29409580a90062 0x3c402140318062 0x1c247898d008b 0xc42a08017000a) (w 0x99c01480ec8097 0x1400382b91092 0x15040178017001e 0x12c01885a50086)) (q (w 0x2a4009832a8053 0x39c00b80310052 0x13540034013801e 0x5e00280430902) (w 0x1eb400c899f0b95 0xa840224019801e 0x872014c005000e 0x1eb44cf8019071a))) (q (q (w 0x2a400280070052 0x3c3d586b506be 0x6600e80130f52 0xd4c004827d0081) (w 0x6424082191136 0xa2419880468013 0x116c004803b06b6 0x5c14380a10046)) (q (w 0x1400382670902 0x2600780750032 0x2408c82a100a5 0x2600c84810026) (w 0x3c004801d0d39 0x1c0c185188013 0x240738481000a 0x26007801312ba)))) (q (q (q (w 0xa840218885000d 0xd62004c009000a 0x5e00486190002 0xc30c80b900dd) (w 0x4c3da800f000a 0x1c17f80c90012 0x660098009000a 0x4c00482ff0c09)) (q (w 0x4c0078c808053 0x122c44c806e805f 0x4c00487b5000a 0xbc014808b0006) (w 0x643e5884b0032 0x66009800f0f92 0x229c1b7821d01dd 0x1c47887670d4a))) (q (q (w 0x64221800f000a 0xa448387688053 0x644ae8005000e 0x3c48c8013001e) (w 0xbe00789188053 0xc600480050765 0x23f2020c20103f5 0x25740028007086e)) (q (w 0xa403a80a90026 0x162c0244045801e 0x218c49982350302 0x110c009895d114e) (w 0x1d4018802f0152 0x3c3db80190052 0xa600480450d72 0x1c017c8810085))))) (q (q (q (q (w 0x1cc0544031800a 0x6401880458006 0x39c5bc810c8033 0x1c00c802f001e) (w 0x26a00cc029000a 0x23a017c009014a 0x22c00180a916f2 0x2940098005005e)) (q (w 0xa400c81190012 0x1c00b80c88033 0xa408c80a5000a 0x1d8200bc0190012) (w 0x39c00c801715aa 0x1a00bc009001e 0xd7c0a9800511fa 0x5c009895d0012))) (q (q (w 0x1b1c01e4005801e 0x262c3dc4009800a 0x464520400f8f6e 0xf43cb8761001e) (w 0xa9a007c009000a 0x17ac0ba83430122 0x2b2c19086f1040e 0x1d9c352875d05da)) (q (w 0x110c4c6895d0a9e 0x1204002803d04de 0x229c56583d88027 0x4c48c8005007a) (w 0x119408882c4802f 0x1e7c2bc82ed194e 0x4c00b879d0d62 0xc054826f001e)))) (q (q (q (w 0x260048005007a 0x4dc01d84550125 0x3e240859f0162 0x2400782810f71) (w 0x26004859f051e 0x132c03286190905 0x1401e86f10dba 0x4e1f4833f051e)) (q (w 0x2430c800f0171 0x1c15c824f0116 0x1401e845f0026 0x3c1de8846801f) (w 0xf46288005007a 0x1e7a007c01d000a 0x3943b483d9113e 0x24c13880bd001e))) (q (q (w 0x23d43a340138902 0x2a425f812f097e 0x427940178006 0xc4c3dc40198c32) (w 0x5c3a581770032 0x5c17f8c5a802f 0x18640008466802f 0x600180a9086e)) (q (w 0xf200cc0050701 0xa600e800514fa 0xf409086a70059 0x92016c007000a) (w 0x294279402582ea 0xbe00e874902ee 0x2a2018cacb0e9d 0xfdc628403b8006)))))))) (q (q (q (q (q (q (q (w 0x186400e8005007a 0x54c4f98c6c808f 0x7402384890922 0x12f408e40478042) (w 0x5dc014861909e6 0x234404580470e92 0x84002803d0152 0x283c00b4029803a)) (q (w 0x8a421b86ba808f 0x26342a7800f008e 0x18640148b79000a 0x2007c0030152) (w 0xa94018800906d2 0x123c00b8a5d000e 0x2de430c800f0902 0x60148005007a))) (q (q (w 0x1204029400f8032 0x10c0078119022e 0x45a000c0290002 0x4cc02180050536) (w 0x122426a400f8002 0x217c25e80fb14de 0xbcc48688cf139e 0x74002803d001e)) (q (w 0x1401e8a670086 0xf9a000c0010b4a 0x16bc0008003058e 0x6ac177816e801f) (w 0xa14019883709ce 0x14000803d04d2 0x2941118437151a 0x2a4007821107ce)))) (q (q (q (w 0x4002803d0006 0x62c01e400f8032 0x1b7401e4017800a 0x2a5c3b24029800a) (w 0xc0548029086e 0x1401e826901fa 0x3e00b8237001e 0x5e17f89050f35)) (q (w 0x4cc00b40298206 0x43e5800f16f6 0x13d200bc00f0266 0x2141a58423004a) (w 0x161449987971192 0x29427e839f10d6 0x2dec1478005007a 0x22a012c00f002e))) (q (q (w 0x1e7c3dc8b91008a 0x4002803d004a 0x3e00b800f16f6 0x1aa00bc211005e) (w 0x1e9411b80170002 0x17aa00bc00f003a 0x54c134801d13ee 0xf400780170042)) (q (w 0x140f9400f800a 0x3c3ca848518be 0x4072879e802f 0x13c1d18888804b) (w 0x1da017c00f0856 0xa642e7811f06c6 0xcfc37a845b04ba 0xbc38684fd1266))))) (q (q (q (q (w 0x3024012821900a2 0x14000800f0902 0x1240c740258a46 0x6ac1cd824303be) (w 0x16142f589330346 0x9a427e8cc5109e 0x1e7c35880030152 0x941598b7b07a2)) (q (w 0x1401e80170902 0x1eb200bc00f0002 0x4072809d0026 0x5c1c68523001e) (w 0x8446880a88027 0x1401e804300d2 0x4c159800f0a46 0x289c09685fc804b))) (q (q (w 0xacc06884890fbe 0x4c01280f30063 0x3c2918017071a 0x40b488a68067) (w 0x116007838d0062 0x4c00b85230066 0x5a40064033804a 0xcc1ec86c90f5a)) (q (w 0xe3400980250062 0x3c0008523002e 0x1eb40998c9a801b 0x4002803d0f96) (w 0x96c06f4013801a 0x3c00080050266 0x1a42ac40178086 0x2ff421582b5005e)))) (q (q (q (w 0x140218017190a 0x5e006800f0002 0x10ac01780310ab1 0x1e6a012c00f0002) (w 0x5dc63e8b7b008a 0x4c00680250e9e 0x3540624025802e 0x5e0078017004a)) (q (w 0x1ea412d80cd18fd 0x3c0068013002e 0x84083400d803a 0xf1c23a400f8086) (w 0x1c021848506f6 0x2ca007c00f001a 0x299c00780010aa6 0x20ca007c005007a))) (q (q (w 0x2f4128845b0332 0x247436c80a1036a 0xa1c0cf82ed10a2 0x25f4003803d105e) (w 0x142a98485001a 0xa1c01c80348027 0x1c00e80131802 0xf422f800d12fa)) (q (w 0x195c3af4013800a 0xbb4000801d0f5a 0x340038005007a 0x86c50340178026) (w 0x1d94495845a8043 0xa1c04e86570142 0x12144be8001005a 0x84002803d05da)))))) (q (q (q (q (q (w 0x34003800f002e 0xc94153400f8026 0x116c601835b022a 0x24f400d80a10046) (w 0x2c4404580030152 0x3c4be88431142 0xf417684810886 0x3e0068007000a)) (q (w 0x300449e8a450069 0x34003845f003a 0x3e002803d001e 0x81c24e85030055) (w 0x95412984370bd6 0xc7c3b082fd0d4a 0x2a44be8a450d4e 0xc1d9800705da))) (q (q (w 0x3c002803d001a 0x45a009c0190002 0x15244a84017801e 0x10dc11b801312fa) (w 0x5c04580030152 0x1c17689ef036a 0x66002803d001a 0xa200dc23708cd)) (q (w 0x17ac29280cb03d6 0x4c4be82b70036 0x10dc000800f0766 0x5c04580030152) (w 0x3400382ed13de 0x600c8005007a 0x640008a970e9d 0xbb44be8a75086e)))) (q (q (q (w 0x5c04580030152 0x340038005007a 0x3452080068003 0x40078005007a) (w 0x7ac00487b4800b 0xadc00e87a50206 0x5c0458001000a 0x4c007800d000e)) (q (w 0xb6c04382e28003 0x15c0af40059782 0x75a003c7e9041e 0xabc2f781970a76) (w 0x9a004c2770616 0x5dc190823b04f6 0xdc3e6875516ea 0xc05486030fa6))) (q (q (w 0x16ac005814b0002 0xabc0e582c1051e 0x9dc18582a90562 0x233401f80108017) (w 0x7143f4800b18ea 0xc15780090396 0x152004c30b04ee 0x2f32003c7e9000e)) (q (w 0x155c002400b8002 0xc2c0048003000e 0x92403f400584ee 0x1400180710616) (w 0x233409d8010800f 0x9140e982db05c6 0x1b400382af039a 0xc2c13b8003000a))))) (q (q (q (q (w 0x10dc112849c800b 0x400180a90f76 0x1e00087cc8007 0x262cf86050115) (w 0x56c526830300f5 0x2425e84c30152 0x26000859f0116 0x1eba006c0010ea9)) (q (w 0x43dd400f8002 0x4e00087a08023 0x1f4a00bc0010fad 0x43b540198002) (w 0x760008c208037 0xb0a010c00115c9 0x452840238002 0x60008224804b))) (q (q (w 0x288a013c4b30151 0x7c1a2402982f2 0xae1e580a8803f 0x2a2016c3d30151) (w 0x49c054402f89b6 0xce25b80a88063 0x2a201ac4b50151 0x12c40544037895a)) (q (w 0x5d40b880be8073 0x1400a403d8642 0x102002c2670156 0x13140dc40158476) (w 0x5600a881a807f 0xe4020c03102b5 0x5d4046402b8056 0xfe40aa80148073)))) (q (q (q (w 0x181a00ac6050c0e 0x26ec00940438042 0x133401e40458752 0xfe260803e807b) (w 0xa62a585090051 0x12023c42306a1 0x4302400584d2 0x114025c08b0093)) (q (w 0x34004801901ce 0x42022c00f0202 0x10c009801b0176 0x1c4c389171196) (w 0x24073808b008a 0x460078101001a 0x4401d80051049 0x260078009004a))) (q (q (w 0x460dc887512d9 0x1132022c1ab15a5 0x61400f834f014e 0x9b41a381e0803f) (w 0x7c0568a3f089a 0x202c008401f842e 0x68c0d5801f05f6 0x1614007885515a6)) (q (w 0x460458009002e 0x7e01280050bd5 0x4401d84310b5e 0x3040074011801e) (w 0x24cc42781f90076 0x5c007800709fa 0x260048011003a 0xbc184815902d5))))))) (q (q (q (q (w 0xcac13b803101b2 0xd4015400f8396 0xae4a780aa8023 0x8e41758acd0079) (w 0xcc016805d04fa 0x440208037004e 0x163430284bd0986 0x4604588550b1e)) (q (w 0x84006827716d5 0x18c18f817705d6 0x2b340c8866b04b2 0x2b54569801b0356) (w 0x22c527880b0022 0xc54302400d8b92 0x20545ba81a3159a 0x640058ad30b02))) (q (q (w 0xac160800d01ce 0x2e0458009000e 0x1814261800f0085 0x16740738ad50036) (w 0x2c045894f0156 0x229c009400b8096 0x253c00a80190052 0x68c0228c0b0036)) (q (w 0x124045858515a6 0x74004808b002e 0xe4031400b8016 0x73c3378647050e) (w 0x146c62681a30486 0x172442a8443008a 0x17ac21e843f0032 0xec2cf80e7000a)))) (q (q (q (w 0x2c004859f004a 0x90c0ef818e801b 0x8a007c2690bd6 0x462da83eb012e) (w 0xf6c19483730dd1 0x440008003120a 0x27f41cd800f0156 0x161442a84fd198a)) (q (w 0x1a000c55d0076 0x600b80010b5e 0xe427a8421008d 0x7843238675007e) (w 0xa1c21f843d039e 0x1400f89a7161e 0x2b4c0d180010032 0x21540048443008a))) (w 0xec00680170b0a 0x16 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h28 h32 h44 h46 h48 h50 h52 h58 h59 h61 h62 h64 h90 h105 h114 h119 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u30 := (R u62 (R u32 (R u26 Z1494 26) 32) 62)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u190 := (R (R u62 (R (R (R (R Z3181 u30 30) u46 46) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2227489 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1037,(R u71 Z1988 71),(R Z3103 u123 123)⟩,⟨(R u71 (R u70 Z344 70) 71),(R Z1263 u90 90),Z2252,Z3668⟩,⟨Z574,Z1549,(R u57 (R u50 Z2496 50) 57),Z3970⟩,⟨(R u1 Z795 1),Z1786,(R u50 Z2760 50),Z4076⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u70 Z1091 70),(R u48 Z2025 48),Z3318⟩,⟨Z421,Z1351,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3902⟩,⟨Z616,(R (R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3993⟩,⟨(R u26 Z847 26),Z1834,(R u119 Z2835 119),(R Z4110 u60 60)⟩⟩,⟨⟨Z187,(R u71 Z1142 71),Z2086,Z3386⟩,⟨Z490,Z1428,(R u48 Z2384 48),Z3927⟩,⟨(R u70 Z674 70),Z1695,Z2678,Z4015⟩,⟨Z916,(R Z1874 u5 5),(R u119 Z2855 119),Z4135⟩⟩,⟨⟨(R u71 Z301 71),(R Z1213 u96 96),Z2181,Z3517⟩,⟨Z525,(R Z1479 u125 125),Z2425,Z3946⟩,⟨(R u71 Z726 71),(R Z1745 u114 114),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4038⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u70 Z1935 70),(R u119 Z2895 119),(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1045,(R u71 Z1997 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z373 1),(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),Z2259,Z3692⟩,⟨Z578,Z1572,(R u121 Z2525 121),(R Z3974 u60 60)⟩,⟨(R u1 Z804 1),Z1797,(R u50 Z2766 50),Z4081⟩⟩,⟨⟨Z88,(R u70 Z1100 70),Z2049,Z3323⟩,⟨(R u26 Z433 26),(R Z1371 u123 123),Z2317,Z3909⟩,⟨Z625,(R u1 Z1647 1),(R (R (R (R Z2616 u52 52) u55 55) u59 59) u179 179),Z3997⟩,⟨(R u50 (R u26 Z860 26) 50),Z1841,(R u119 Z2839 119),Z4117⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u119 (R u71 Z1152 71) 119),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3413⟩,⟨Z503,Z1455,(R u48 Z2388 48),Z3931⟩,⟨Z682,Z1704,Z2682,Z4021⟩,⟨Z929,Z1884,Z2859,Z4153⟩⟩,⟨⟨(R u71 Z309 71),(R u57 (R u26 Z1223 26) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3524⟩,⟨Z532,(R (R (R Z1533 u90 90) u96 96) u126 126),(R Z2431 u112 112),Z3952⟩,⟨(R u71 Z732 71),Z1754,(R u119 Z2730 119),Z4044⟩,⟨Z998,(R u70 Z1944 70),(R u57 Z2928 57),Z998⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1056 u69 69),(R u119 (R u71 Z2003 71) 119),(R u119 Z3246 119)⟩,⟨(R u1 Z386 1),(R (R Z1343 u28 28) u155 155),Z2269,Z3854⟩,⟨Z590,Z1578,(R u121 Z2532 121),Z3980⟩,⟨(R u65 Z828 65),Z1812,Z2782,(R Z4087 u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1110,(R u57 Z2070 57),Z3351⟩,⟨Z451,Z1409,(R (R Z2327 u105 105) u125 125),Z3915⟩,⟨(R u6 Z638 6),(R u65 Z1670 65),(R u119 Z2621 119),Z4005⟩,⟨(R (R Z896 u90 90) u114 114),Z1849,(R u119 Z2844 119),Z4122⟩⟩,⟨⟨(R u70 Z274 70),Z1163,Z2154,Z3427⟩,⟨Z510,Z1462,Z2394,Z3937⟩,⟨(R u7 Z694 7),Z1715,Z2692,Z4027⟩,⟨Z939,Z1892,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4158⟩⟩,⟨⟨(R u71 Z313 71),(R u57 Z1231 57),Z2205,Z3611⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u32 Z1537 32),(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3958⟩,⟨(R u48 (R u32 Z749 32) 48),Z1769,Z2745,Z4065⟩,⟨Z1003,(R u70 Z1951 70),Z3095,Z1003⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1069 6),(R u48 Z2016 48),Z3295⟩,⟨(R u65 Z405 65),(R (R (R Z1347 u28 28) u59 59) u155 155),Z2289,Z3897⟩,⟨(R Z602 u5 5),(R Z1583 u96 96),(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3987⟩,⟨(R u65 Z835 65),Z1826,(R (R Z2804 u114 114) u126 126),Z4104⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1122 7),(R u57 Z2078 57),Z3380⟩,⟨(R Z472 u90 90),(R (R Z1422 u90 90) u96 96),(R (R Z2379 u112 112) u126 126),Z3919⟩,⟨(R u70 Z664 70),(R u65 Z1682 65),(R u119 Z2627 119),(R Z4009 u60 60)⟩,⟨Z905,Z1854,(R u119 Z2849 119),Z4128⟩⟩,⟨⟨(R u70 Z278 70),Z1186,(R (R Z2166 u105 105) u122 122),Z3446⟩,⟨Z519,Z1471,Z2420,Z3942⟩,⟨(R u71 Z717 71),Z1741,(R Z2696 u114 114),Z4033⟩,⟨Z950,Z1905,(R u119 Z2890 119),Z4164⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z1257 121),(R (R Z2220 u105 105) u123 123),Z3651⟩,⟨Z561,(R u32 Z1541 32),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3962⟩,⟨(R (R Z789 u96 96) u112 112),Z1778,(R u62 Z2755 62),Z4071⟩,⟨Z1022,(R u7 Z1967 7),(R (R Z3099 u122 122) u123 123),Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1039,(R u71 Z1991 71),Z3211⟩,⟨(R u71 (R u70 Z345 70) 71),(R u26 Z1277 26),Z2253,Z3670⟩,⟨Z575,Z1550,(R u57 (R u50 Z2497 50) 57),Z3971⟩,⟨(R u1 Z798 1),Z1789,(R u62 Z2761 62),Z4078⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u70 Z1095 70),(R u48 Z2028 48),Z3319⟩,⟨(R u26 Z424 26),Z1354,Z2304,Z3904⟩,⟨Z618,(R (R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64) u160 160),Z2594,Z3994⟩,⟨(R u50 (R u26 Z854 26) 50),Z1835,(R u119 Z2836 119),Z4112⟩⟩,⟨⟨Z188,(R u119 (R u71 Z1146 71) 119),Z2117,Z3388⟩,⟨Z493,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u48 Z2385 48),Z3928⟩,⟨(R u70 Z676 70),(R u50 Z1696 50),Z2679,Z4017⟩,⟨Z919,(R Z1875 u5 5),(R u119 Z2856 119),Z4136⟩⟩,⟨⟨(R u71 Z302 71),(R Z1214 u96 96),Z2183,Z3519⟩,⟨Z526,(R Z1480 u125 125),Z2427,Z3949⟩,⟨(R u71 Z727 71),Z1746,(R (R Z2725 u61 61) u181 181),Z4039⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u70 Z1938 70),Z2911,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1048,(R u71 Z1999 71),(R (R (R (R Z3236 u55 55) u59 59) u64 64) u191 191)⟩,⟨(R u1 Z376 1),(R (R (R (R u26 Z1294 26) u30 30) u58 58) u154 154),Z2263,Z3706⟩,⟨Z579,Z1573,(R u121 Z2528 121),Z3977⟩,⟨(R u1 Z808 1),Z1798,(R u62 Z2768 62),Z4084⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u70 Z1102 70),(R Z2059 u112 112),Z3325⟩,⟨(R u26 Z437 26),(R Z1372 u123 123),(R (R Z2323 u105 105) u125 125),Z3910⟩,⟨(R Z627 u69 69),(R u1 Z1649 1),(R (R (R Z2617 u52 52) u55 55) u179 179),Z3998⟩,⟨(R u50 (R u26 Z863 26) 50),Z1846,(R u119 Z2840 119),Z4118⟩⟩,⟨⟨(R u70 Z271 70),(R u71 Z1153 71),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3415⟩,⟨Z504,Z1457,(R u48 Z2389 48),Z3932⟩,⟨Z686,(R u50 Z1705 50),Z2683,Z4022⟩,⟨Z933,Z1886,(R (R (R (R Z2880 u52 52) u55 55) u64 64) u184 184),Z4154⟩⟩,⟨⟨(R u71 Z310 71),(R u57 (R u26 Z1225 26) 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3545⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z1534,(R Z2432 u112 112),Z3955⟩,⟨Z735,Z1760,(R u119 Z2738 119),(R Z4045 u60 60)⟩,⟨Z1000,(R u70 Z1946 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1057,(R u119 (R u71 Z2004 71) 119),Z3247⟩,⟨(R u65 Z396 65),(R (R (R Z1344 u28 28) u59 59) u155 155),(R Z2271 u112 112),Z3866⟩,⟨Z596,Z1579,(R Z2537 u114 114),Z3982⟩,⟨(R u65 Z830 65),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2783,Z4089⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1113 7),(R u57 Z2072 57),Z3352⟩,⟨Z454,Z1410,(R (R Z2328 u105 105) u125 125),Z3916⟩,⟨(R u6 Z644 6),(R u65 Z1673 65),Z2623,Z4006⟩,⟨(R (R Z897 u90 90) u114 114),Z1850,(R u119 Z2845 119),Z4123⟩⟩,⟨⟨(R u70 Z275 70),(R u32 Z1172 32),Z2156,Z3441⟩,⟨Z512,Z1465,Z2398,Z3938⟩,⟨(R u7 Z697 7),Z1721,Z2693,Z4028⟩,⟨Z942,Z1895,(R u119 Z2886 119),(R Z4159 u60 60)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u57 Z1232 57),Z2214,Z3613⟩,⟨Z555,(R u32 Z1538 32),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3959⟩,⟨(R u32 Z751 32),Z1774,(R Z2751 u125 125),Z4066⟩,⟨Z1004,Z1952,Z3096,Z1004⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1073 6),Z2017,(R (R (R Z3314 u96 96) u112 112) u126 126)⟩,⟨(R u65 Z408 65),(R (R Z1348 u59 59) u155 155),Z2291,Z3898⟩,⟨Z609,(R Z1584 u96 96),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3988⟩,⟨(R u65 Z837 65),Z1828,(R (R Z2805 u114 114) u126 126),Z4107⟩⟩,⟨⟨Z141,(R u7 Z1124 7),(R u57 Z2080 57),Z3382⟩,⟨(R Z473 u90 90),(R (R Z1423 u90 90) u96 96),(R (R Z2381 u112 112) u126 126),Z3920⟩,⟨(R u70 Z667 70),(R u65 Z1685 65),(R u119 Z2633 119),(R Z4010 u60 60)⟩,⟨Z907,Z1860,(R u119 Z2850 119),(R Z4129 u60 60)⟩⟩,⟨⟨(R u70 Z279 70),Z1190,(R (R Z2167 u105 105) u122 122),Z3500⟩,⟨Z521,(R Z1476 u125 125),Z2421,Z3943⟩,⟨(R u71 Z720 71),(R Z1742 u114 114),(R Z2697 u114 114),Z4034⟩,⟨Z951,(R u6 Z1912 6),(R u119 Z2892 119),(R Z4166 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z1258 121),(R Z2221 u123 123),Z3661⟩,⟨Z562,(R u32 Z1543 32),Z2488,Z3967⟩,⟨(R (R Z790 u96 96) u112 112),Z1780,Z2757,Z4072⟩,⟨(R Z1025 u5 5),(R u7 Z1971 7),(R (R Z3100 u122 122) u123 123),(R Z1025 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1041,(R u71 Z1993 71),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨Z368,(R (R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58) u154 154),Z2257,Z3689⟩,⟨Z576,Z1560,(R u57 Z2499 57),Z3972⟩,⟨(R u1 Z800 1),Z1794,(R u62 (R u50 Z2764 50) 62),Z4079⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u70 Z1097 70),Z2034,Z3320⟩,⟨Z428,Z1360,Z2306,Z3905⟩,⟨Z619,Z1640,Z2610,Z3995⟩,⟨(R u26 Z856 26),Z1839,(R u119 Z2837 119),Z4113⟩⟩,⟨⟨Z189,(R u71 Z1148 71),Z2126,Z3390⟩,⟨Z495,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u48 Z2386 48),Z3929⟩,⟨(R u70 Z677 70),(R u50 Z1699 50),Z2680,Z4018⟩,⟨Z926,Z1880,(R u119 Z2857 119),(R Z4137 u60 60)⟩⟩,⟨⟨(R u71 Z303 71),Z1216,Z2185,Z3521⟩,⟨Z527,(R (R (R Z1529 u90 90) u96 96) u126 126),(R Z2429 u112 112),Z3950⟩,⟨(R u71 Z729 71),Z1748,(R u119 Z2727 119),Z4042⟩,⟨Z985,(R u70 Z1940 70),(R u57 Z2926 57),Z985⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1051 u69 69),(R u119 (R u71 Z2000 71) 119),(R (R (R (R Z3237 u55 55) u59 59) u61 61) u191 191)⟩,⟨(R u1 Z377 1),(R (R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58) u154 154),Z2264,Z3756⟩,⟨Z580,Z1575,(R u121 Z2529 121),Z3978⟩,⟨(R u65 Z824 65),Z1799,(R u62 (R u50 Z2770 50) 62),Z4085⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u70 Z1103 70),(R Z2061 u112 112),Z3327⟩,⟨(R u26 Z440 26),(R Z1373 u123 123),(R (R Z2325 u105 105) u125 125),Z3911⟩,⟨(R Z628 u69 69),(R u1 Z1653 1),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4003⟩,⟨Z872,Z1847,(R u119 Z2841 119),Z4119⟩⟩,⟨⟨(R u70 Z272 70),(R u119 (R u71 Z1155 71) 119),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3417⟩,⟨Z506,Z1459,(R u48 Z2390 48),(R Z3933 u60 60)⟩,⟨(R u7 Z688 7),(R u50 Z1707 50),Z2690,Z4023⟩,⟨Z935,Z1889,(R (R (R (R Z2881 u52 52) u55 55) u64 64) u184 184),(R Z4155 u60 60)⟩⟩,⟨⟨(R u71 Z311 71),(R u57 (R u26 Z1226 26) 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3546⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),(R u32 Z1535 32),(R Z2433 u112 112),Z3956⟩,⟨Z739,Z1763,(R u119 Z2739 119),Z4047⟩,⟨Z1001,(R u70 Z1949 70),(R u121 Z2943 121),Z1001⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u6 Z1060 6),Z2011,(R u119 Z3257 119)⟩,⟨(R u65 Z399 65),(R (R (R Z1345 u28 28) u59 59) u155 155),Z2276,Z3868⟩,⟨Z599,(R Z1581 u96 96),(R u50 Z2547 50),Z3985⟩,⟨(R u65 Z832 65),(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R Z2800 u114 114) u126 126),Z4102⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1116 7),(R u57 Z2074 57),Z3372⟩,⟨Z460,Z1411,Z2360,Z3917⟩,⟨(R (R (R Z656 u30 30) u46 46) u142 142),(R u65 Z1676 65),Z2624,Z4007⟩,⟨Z898,Z1851,(R u119 Z2846 119),Z4126⟩⟩,⟨⟨(R u70 Z276 70),(R u32 Z1178 32),Z2161,Z3443⟩,⟨Z513,Z1466,Z2399,Z3940⟩,⟨(R u7 Z706 7),Z1724,(R Z2694 u114 114),(R Z4029 u60 60)⟩,⟨Z945,(R Z1900 u69 69),(R u119 Z2887 119),Z4161⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z1235 57),(R (R Z2217 u105 105) u123 123),Z3632⟩,⟨Z556,(R u32 Z1539 32),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3960⟩,⟨(R u48 (R u32 Z755 32) 48),Z1775,Z2753,Z4067⟩,⟨Z1013,(R u7 Z1962 7),Z3097,Z1013⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u70 Z1086 70),(R u48 Z2019 48),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩,⟨(R u65 Z411 65),Z1349,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3900⟩,⟨Z610,(R Z1585 u96 96),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3991⟩,⟨Z840,Z1829,(R u119 Z2833 119),Z4108⟩⟩,⟨⟨Z161,(R u7 Z1127 7),(R u57 Z2081 57),Z3384⟩,⟨Z474,(R (R Z1424 u90 90) u96 96),Z2382,Z3921⟩,⟨(R u70 Z668 70),(R Z1687 u105 105),(R u119 Z2639 119),Z4013⟩,⟨Z911,Z1866,(R u119 Z2853 119),Z4131⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1196,(R (R Z2168 u105 105) u122 122),Z3501⟩,⟨Z522,(R Z1477 u125 125),Z2422,Z3944⟩,⟨(R u71 Z721 71),(R Z1743 u114 114),Z2700,Z4036⟩,⟨Z952,(R u6 Z1918 6),(R u119 Z2893 119),Z952⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z1260 121),(R (R Z2222 u105 105) u123 123),Z3663⟩,⟨Z563,(R u32 Z1544 32),(R u57 (R u50 Z2490 50) 57),Z3968⟩,⟨(R (R Z791 u96 96) u112 112),Z1783,(R u62 (R u50 Z2758 50) 62),Z4073⟩,⟨(R Z1027 u5 5),(R u7 Z1973 7),(R (R Z3101 u122 122) u123 123),(R Z1027 u5 5)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1043,(R u119 (R u71 Z1994 71) 119),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z370 1),(R (R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58) u154 154),Z2258,Z3690⟩,⟨Z577,Z1571,(R u57 Z2502 57),(R Z3973 u60 60)⟩,⟨(R u1 Z802 1),Z1795,(R u50 Z2765 50),Z4080⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u70 Z1099 70),Z2043,Z3321⟩,⟨(R u26 Z431 26),(R Z1370 u123 123),Z2311,Z3906⟩,⟨Z622,(R u1 Z1644 1),(R (R (R (R Z2615 u52 52) u55 55) u59 59) u179 179),Z3996⟩,⟨(R u50 Z858 50),Z1840,(R u119 Z2838 119),Z4114⟩⟩,⟨⟨Z190,(R u71 Z1150 71),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3412⟩,⟨Z496,(R (R (R Z1453 u30 30) u61 61) u157 157),(R u48 Z2387 48),Z3930⟩,⟨(R u70 Z679 70),(R u50 Z1701 50),Z2681,Z4020⟩,⟨Z928,Z1883,(R u119 Z2858 119),Z4139⟩⟩,⟨⟨(R u71 Z308 71),(R u57 (R u26 Z1220 26) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3522⟩,⟨Z528,(R (R (R Z1530 u90 90) u96 96) u126 126),(R Z2430 u112 112),Z3951⟩,⟨(R u71 Z730 71),Z1751,(R u119 Z2729 119),Z4043⟩,⟨Z988,(R u70 Z1941 70),(R u57 Z2927 57),Z988⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1053 u69 69),(R u71 Z2002 71),(R u119 Z3245 119)⟩,⟨(R u1 Z379 1),Z1322,Z2265,Z3823⟩,⟨Z583,Z1576,(R u121 Z2531 121),Z3979⟩,⟨(R u65 Z826 65),Z1800,(R u62 (R u50 Z2771 50) 62),Z4086⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1105,(R u57 Z2067 57),Z3328⟩,⟨Z443,(R Z1374 u123 123),(R Z2326 u125 125),Z3912⟩,⟨Z633,(R u1 Z1659 1),(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),Z4004⟩,⟨(R (R Z895 u90 90) u114 114),Z1848,(R u119 Z2843 119),(R Z4120 u60 60)⟩⟩,⟨⟨(R u70 Z273 70),(R u119 (R u71 Z1156 71) 119),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3424⟩,⟨Z507,Z1460,(R u48 Z2392 48),(R Z3934 u60 60)⟩,⟨(R u7 Z691 7),(R u50 Z1710 50),Z2691,Z4026⟩,⟨Z937,Z1890,(R (R (R (R Z2884 u52 52) u55 55) u64 64) u184 184),Z4157⟩⟩,⟨⟨(R u71 Z312 71),(R u57 Z1229 57),Z2203,Z3547⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u32 Z1536 32),(R u48 Z2444 48),Z3957⟩,⟨(R u48 Z746 48),Z1768,(R u119 Z2742 119),Z4063⟩,⟨Z1002,(R u70 Z1950 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z1002⟩⟩⟩,⟨⟨⟨Z35,(R u6 Z1063 6),(R u48 Z2013 48),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z402 65),(R (R (R Z1346 u28 28) u59 59) u155 155),Z2287,Z3896⟩,⟨(R Z601 u5 5),(R Z1582 u96 96),(R u50 Z2560 50),Z3986⟩,⟨(R u65 Z834 65),(R (R (R Z1824 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u126 126),Z4103⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1118 7),(R u57 Z2076 57),Z3373⟩,⟨(R Z468 u90 90),Z1421,Z2362,Z3918⟩,⟨(R u70 Z661 70),(R u65 Z1679 65),(R u119 Z2626 119),Z4008⟩,⟨Z902,Z1852,(R u119 Z2847 119),Z4127⟩⟩,⟨⟨(R u70 Z277 70),(R u32 Z1181 32),(R (R Z2164 u105 105) u122 122),Z3445⟩,⟨Z516,Z1468,Z2419,Z3941⟩,⟨(R u71 Z714 71),Z1730,(R Z2695 u114 114),Z4031⟩,⟨Z947,(R Z1901 u69 69),(R u119 Z2889 119),(R Z4162 u60 60)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z1255 121),(R (R Z2219 u105 105) u123 123),Z3641⟩,⟨Z557,(R u32 Z1540 32),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3961⟩,⟨(R u48 (R u32 Z758 32) 48),Z1777,(R u50 Z2754 50),Z4068⟩,⟨Z1019,(R u7 Z1965 7),Z3098,Z1019⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u70 Z1089 70),(R u48 Z2022 48),Z3317⟩,⟨(R Z417 u105 105),Z1350,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3901⟩,⟨Z612,(R (R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64) u160 160),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3992⟩,⟨Z845,Z1833,(R u119 Z2834 119),Z4109⟩⟩,⟨⟨Z164,(R u71 Z1139 71),(R u57 Z2083 57),Z3385⟩,⟨Z484,(R (R Z1427 u90 90) u96 96),(R u48 Z2383 48),Z3922⟩,⟨(R u70 Z670 70),Z1693,(R Z2644 u123 123),Z4014⟩,⟨Z913,Z1869,(R u119 Z2854 119),Z4134⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1202,Z2170,Z3505⟩,⟨Z524,(R Z1478 u125 125),Z2424,Z3945⟩,⟨(R u71 Z723 71),(R Z1744 u114 114),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4037⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R (R Z1926 u46 46) u166 166),(R u119 Z2894 119),(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z1261 121),Z2251,Z3665⟩,⟨Z567,Z1547,(R u57 (R u50 Z2493 50) 57),Z3969⟩,⟨Z792,Z1784,(R u50 Z2759 50),(R Z4074 u60 60)⟩,⟨Z1035,(R u7 Z1976 7),(R (R Z3102 u122 122) u123 123),Z1035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
