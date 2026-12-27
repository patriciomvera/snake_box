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
private def s2227489 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644186232) (lf 155655) (lf 155655)) (lf 58827831861283) (lf 14027432133) (lf 3449251)) (node (node (lf 401425) (lf 136353804124246) (lf 401425) (lf 401425)) (lf 797232803100295312) (lf 1117012018962432152) (lf 3506487)) (node (lf 119309428007061) (lf 855787295844155546) (lf 132506789404841) (lf 3539303)) (node (lf 11476983971) (lf 47833655337027) (lf 62129856946225) (lf 1785861))) (node (node (node (lf 565253) (lf 102265856147496) (lf 565253) (lf 565253)) (lf 1417261) (lf 13893198023) (lf 3244303)) (node (node (lf 12013707411) (lf 139654620758136) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 140202699612375) (lf 3359043)) (node (lf 120409073901723) (lf 69823216705591) (lf 61030076801067) (lf 3391859)) (node (lf 94569074278532) (lf 7896134315035445444742) (lf 811091) (lf 10201653272))) (node (node (node (lf 79790579942186610048679940) (lf 128655075131446) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906349229) (lf 118761551593620) (lf 3522841)) (node (lf 47830433718291) (lf 101717107957911) (lf 811075) (lf 3440975)) (node (lf 4228112411) (lf 1144019321196232862) (lf 7315742765) (lf 3416479)) (node (lf 127004935774371) (lf 119311039013063) (lf 136904835801273) (lf 15436144742))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 11745452199) (lf 122060287959190) (lf 3244331)) (node (lf 118209782210711) (lf 136351858475176) (lf 1892455) (lf 3440993)) (node (lf 2214846489) (lf 15235326147) (lf 69826572574823) (lf 1089553)) (node (lf 1333091880732508168) (lf 181424653688898) (lf 140754602934462) (lf 12483436602)))) (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129204361732267) (lf 1695823) (lf 3383707)) (node (node (lf 1450129) (lf 16107913328) (lf 1450129) (lf 1450129)) (lf 450611) (lf 122060489179290) (lf 3440955)) (node (lf 7969822186296669536392) (lf 12685099164) (lf 136905372803273) (lf 3162479)) (node (lf 15235113123) (lf 56630687899719) (lf 13577312605488510795824) (lf 15704342533))) (node (node (node (lf 1613957) (lf 14631108648) (lf 1613957) (lf 1613957)) (lf 3288703013) (lf 5436465225) (lf 3178773)) (node (lf 801725406134829203) (lf 20669939732) (lf 140202699579599) (lf 3342661)) (node (lf 10805813403) (lf 69823216672799) (lf 130307900334283) (lf 3252619)) (node (lf 56627600613411) (lf 1646665) (lf 1859763) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 109963645616186) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 3288719399) (lf 118761551593620) (lf 3277083)) (node (lf 47832446984211) (lf 105015642841239) (lf 15504007363) (lf 3227987)) (node (lf 6375858207) (lf 21475344416) (lf 7584194605) (lf 3539325)) (node (lf 100617059360931) (lf 119311039013061) (lf 136904768684216) (lf 16107233392))) (node (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 119311441764553) (lf 3211569)) (node (lf 7896026205551422750854) (lf 1414164371814629418) (lf 1612345298024710182) (lf 3539297)) (node (lf 88521290481808) (lf 1017924579749298371) (lf 69826572574767) (lf 11274616837)) (node (lf 128104984289447) (lf 120410282221763) (lf 17249059056) (lf 1736849)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 6375989323) (lf 3178765)) (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 3959873587) (lf 6376054863) (lf 3350935)) (node (lf 155033153003538) (lf 4228341807) (lf 1117024664621465800) (lf 3375473)) (node (lf 2751766563) (lf 118210990497987) (lf 141303419347121) (lf 16643981317))) (node (node (node (lf 319495) (lf 136350717116456) (lf 319495) (lf 319495)) (lf 11611234469) (lf 132505178595529) (lf 3162391)) (node (lf 117108257235091) (lf 34638307680279) (lf 1144036915261587614) (lf 3424585)) (node (lf 12684861589) (lf 140200551866551) (lf 129758144315562) (lf 3449251)) (node (lf 56628003266595) (lf 12101424440460528091144) (lf 3080313) (lf 13422878792))) (node (node (node (lf 1417361) (lf 126456320278586) (lf 1417361) (lf 1417361)) (lf 4228243499) (lf 1540282755446358086) (lf 3375401)) (node (lf 84023517546408279781031942) (lf 828762948696850582) (lf 1053968771877191842) (lf 3408215)) (node (lf 10671579287) (lf 1597507) (lf 131957302051020) (lf 3441023)) (node (lf 6715398561535624495238) (lf 128106595131529) (lf 69826438225983) (lf 17046757502))) (node (node (node (lf 1695879) (lf 15705210986) (lf 1695879) (lf 1695879)) (lf 62125695672361) (lf 119311441666201) (lf 3424565)) (node (lf 10330320810210796666888) (lf 103916399648939) (lf 127008828350631) (lf 3457381)) (node (lf 2886000675) (lf 117111478853827) (lf 69826438324303) (lf 12482723845)) (node (lf 6789194545579406164104) (lf 129206509461699) (lf 3187075) (lf 1786001)))) (node (node (node (node (lf 1089541) (lf 131951596797976) (lf 1089541) (lf 1089541)) (lf 837765199746654370) (lf 100949364644900102929465414) (lf 3293453)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 8523603999) (lf 3473729)) (node (lf 120407060603027) (lf 4228309023) (lf 1117024664621220008) (lf 3482023)) (node (lf 335909) (lf 127008023060679) (lf 1153054011597586608) (lf 1187847))) (node (node (node (lf 1368199) (lf 14228570166) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 5839151171) (lf 3375385)) (node (lf 954848892909928580) (lf 1396149973036711958) (lf 193520355377184) (lf 3162443)) (node (lf 2214846487) (lf 140200551833759) (lf 7584194667) (lf 3187075)) (node (lf 88859811084653856798556166) (lf 114912455614661) (lf 3080313) (lf 14362402902))) (node (node (node (lf 1679533) (lf 139650460008506) (lf 1679533) (lf 1679533)) (lf 7449600047) (lf 122610110881991) (lf 3506473)) (node (lf 100615985504407) (lf 136901614297257) (lf 195720318304292) (lf 3539287)) (node (lf 14966579351) (lf 6644342851) (lf 62129856929895) (lf 57349)) (node (lf 26940786663461) (lf 8560262138234951729288) (lf 1720444884026638398) (lf 11275477032))) (node (node (node (lf 927837191354318982) (lf 14631485526) (lf 927837191354318982) (lf 927837191354318982)) (lf 97318524526761) (lf 136903762026649) (lf 3359031)) (node (lf 1261025489527668744) (lf 105015911211163) (lf 127558852591782) (lf 3408231)) (node (lf 11208532131) (lf 954873085387358340) (lf 110621361578709332567834670) (lf 1736709)) (node (lf 8560118009301034123400) (lf 1053955576194228418) (lf 3260675) (lf 15704662122))))) (node (node (node (node (node (lf 548871) (lf 17046683665) (lf 548871) (lf 548871)) (lf 10994520702001000833058) (lf 15906513101) (lf 3482023)) (node (node (lf 663569) (lf 139652339056726) (lf 663569) (lf 663569)) (lf 1080961229026328720) (lf 122610245001371) (lf 3522871)) (node (lf 6789122479188201341064) (lf 846779546229620890) (lf 136904835915977) (lf 3359083)) (node (lf 12013854883) (lf 56629748359235) (lf 62129856716849) (lf 1785989))) (node (node (node (lf 1122437) (lf 109962437656616) (lf 1122437) (lf 1122437)) (lf 3288703019) (lf 14966972619) (lf 3260687)) (node (lf 10403111059) (lf 837769598262853778) (lf 122610245099679) (lf 3490115)) (node (lf 120409073868947) (lf 69823216705583) (lf 13355938164705535475786) (lf 3424627)) (node (lf 94569275629700) (lf 8486430125394151096454) (lf 811059) (lf 11274616839))) (node (node (node (lf 79791760605864921497911300) (lf 131953610063926) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8707709976289488486564) (lf 14497259668) (lf 3162395)) (node (lf 30238650343447) (lf 105015777091751) (lf 811043) (lf 3178833)) (node (lf 6375596059) (lf 1144019320927797406) (lf 7315742765) (lf 3441021)) (node (lf 100617059377319) (lf 114912455614601) (lf 140754200363224) (lf 15704342535))) (node (node (node (lf 647199) (lf 128656283091016) (lf 647199) (lf 647199)) (lf 12819226795) (lf 118761685827734) (lf 3260715)) (node (lf 6715326495144419672198) (lf 136351858475160) (lf 61029808136231) (lf 3473761)) (node (lf 270367) (lf 13624729795) (lf 62129856897103) (lf 1187973)) (node (lf 1333091880732491784) (lf 181426532761675) (lf 17114579134) (lf 13422362641)))) (node (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (lf 102815948431523) (lf 5436465223) (lf 3178761)) (node (node (lf 1712273) (lf 16644784248) (lf 1712273) (lf 1712273)) (lf 483379) (lf 14698496154) (lf 3522875)) (node (lf 7969822190145161576584) (lf 12684984476) (lf 136905372803241) (lf 3211631)) (node (lf 8338730055520019054755) (lf 56630687883331) (lf 1657386792661942320) (lf 15704563818))) (node (node (node (lf 1105927) (lf 126455112319016) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 7583965263) (lf 3195157)) (node (lf 1220629) (lf 169328146415636) (lf 140202699579551) (lf 3211591)) (node (lf 10537361557) (lf 96114251522628260181950494) (lf 129207851638955) (lf 3375481)) (node (lf 30239724216359) (lf 40136939708425) (lf 1851570) (lf 12482723847))) (node (node (node (lf 7379454313395251101828) (lf 14228602938) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4228259887) (lf 1761367) (lf 3424547)) (node (lf 47832447049751) (lf 105015642742935) (lf 15504007331) (lf 3277139)) (node (lf 10805829783) (lf 175926021586976) (lf 892973) (lf 3359103)) (node (lf 127005338427555) (lf 128107132035269) (lf 1153058409375531192) (lf 16643981319))) (node (node (node (lf 1695889) (lf 14363033686) (lf 1695889) (lf 1695889)) (lf 3288719401) (lf 136903762043093) (lf 3309873)) (node (lf 1253401) (lf 1414164371814629402) (lf 128108608643271) (lf 3375461)) (node (lf 1335331) (lf 1613893) (lf 69826438324327) (lf 11275378728)) (node (lf 101716168335497) (lf 129206375243971) (lf 141304291852528) (lf 14362001425)))) (node (node (node (node (lf 1597587) (lf 14630977560) (lf 1597587) (lf 1597587)) (lf 129204361715875) (lf 6375989319) (lf 3195149)) (node (node (lf 3422724115) (lf 136354877866086) (lf 3422724115) (lf 3422724115)) (lf 3691405347) (lf 8523604055) (lf 3375425)) (node (lf 102815008792731) (lf 4228341791) (lf 1117024664621465768) (lf 3408241)) (node (lf 303139) (lf 127007083520195) (lf 141303419314385) (lf 16644087928))) (node (node (node (lf 581639) (lf 139649252048936) (lf 581639) (lf 581639)) (lf 12684992683) (lf 132505178579145) (lf 3211543)) (node (lf 117108525670547) (lf 34638307581975) (lf 778321) (lf 3457353)) (node (lf 846764701413228692) (lf 140200551866543) (lf 1062978719843958954) (lf 3473785)) (node (lf 56628540137507) (lf 1477220814650114056) (lf 3080313) (lf 1736711))) (node (node (node (lf 1679505) (lf 128655343566906) (lf 1679505) (lf 1679505)) (lf 7449468971) (lf 1540282755446358038) (lf 3408169)) (node (lf 87421443301523) (lf 855785096552431766) (lf 7315677221) (lf 3424599)) (node (lf 12819095707) (lf 4765294659) (lf 131957302050988) (lf 3473791)) (node (lf 8486285992611741450374) (lf 128107668971721) (lf 210015244632158) (lf 10200743953))) (node (node (node (lf 1433759) (lf 16107864176) (lf 1433759) (lf 1433759)) (lf 7583703085) (lf 136903762043033) (lf 3473717)) (node (lf 1261025489527685140) (lf 103916399648923) (lf 127558852821190) (lf 3506533)) (node (lf 3422871587) (lf 117111747289283) (lf 69826438324271) (lf 12483338298)) (node (lf 8560118009301034123428) (lf 129207314800843) (lf 3195139) (lf 15435874321)))) (node (node (node (node (lf 73733) (lf 136349643374616) (lf 73733) (lf 73733)) (lf 1053937981860438178) (lf 14027448523) (lf 3326221)) (node (node (lf 5570256915) (lf 139653681234026) (lf 5570256915) (lf 5570256915)) (lf 12282388643) (lf 69825364418639) (lf 3506497)) (node (lf 120409073885339) (lf 8523341879) (lf 1925227) (lf 3506545)) (node (lf 368677) (lf 127007486173379) (lf 1085497268139327664) (lf 1105937))) (node (node (node (lf 1630343) (lf 117659958689846) (lf 1630343) (lf 1630343)) (lf 15906250925) (lf 5839151123) (lf 3408153)) (node (lf 954848893111279748) (lf 1396146124410372118) (lf 1859683) (lf 3195211)) (node (lf 4228128799) (lf 860289795624386718) (lf 7584194667) (lf 3219847)) (node (lf 88859811120685952419553286) (lf 119310502125765) (lf 141303956185305) (lf 1785863))) (node (node (node (lf 918828892453732484) (lf 14228717640) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879702699) (lf 122610110881943) (lf 3522857)) (node (lf 118209782161559) (lf 136901614297241) (lf 195719646969892) (lf 3318163)) (node (lf 14966841503) (lf 97322144410151951708749891) (lf 69826572574827) (lf 1105925)) (node (lf 10920688686960707141640) (lf 8560262142083443769480) (lf 141304358756543) (lf 12214255633))) (node (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 136903761928345) (lf 3408183)) (node (lf 101715094462613) (lf 102816351084699) (lf 127008761233574) (lf 3424615)) (node (lf 11476967587) (lf 954875284410613892) (lf 110620845065368920025317422) (lf 1736837)) (node (lf 8560118009301034107016) (lf 14027432139) (lf 3326211) (lf 16107044881))))) (node (node (node (node (node (lf 286739) (lf 17046839422) (lf 286739) (lf 286739)) (lf 10994736874783114616866) (lf 15906480325) (lf 3514795)) (node (node (lf 1187977) (lf 15436824678) (lf 1187977) (lf 1187977)) (lf 1080961229026295952) (lf 14899962058) (lf 3359035)) (node (lf 7969714099905612644488) (lf 855786745484361882) (lf 136904835915945) (lf 3391851)) (node (lf 15235080355) (lf 47834058006599) (lf 1657386792662171728) (lf 15435874309))) (node (node (node (lf 1220741) (lf 14228455464) (lf 1220741) (lf 1220741)) (lf 3020251173) (lf 14966972615) (lf 3293455)) (node (lf 12013723795) (lf 3422855189) (lf 140202699612367) (lf 3178821)) (node (lf 837756402579759250) (lf 69823216705567) (lf 13355938164705535475754) (lf 3473779)) (node (lf 1368103) (lf 8486466157489772093574) (lf 679987) (lf 11275395112))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 1433647) (lf 118761551593620) (lf 3195163)) (node (lf 47830836387863) (lf 105015777091735) (lf 7181492323) (lf 3211601)) (node (lf 4228112407) (lf 4228259873) (lf 925805) (lf 3473789)) (node (lf 127005338443943) (lf 128107668906183) (lf 140754200363192) (lf 15704580202))) (node (node (node (lf 9961593105864873607174) (lf 131954818023496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226791) (lf 999917878962077846) (lf 3309867)) (node (lf 7895918115861830975622) (lf 136351858360472) (lf 1612349146651181126) (lf 3490145)) (node (lf 270361) (lf 15235342531) (lf 62129856897071) (lf 10200743941)) (node (lf 128104447402149) (lf 120410416455883) (lf 141304358969585) (lf 13422960712)))) (node (node (node (node (lf 1335431) (lf 109961363914776) (lf 1335431) (lf 1335431)) (lf 129204227498147) (lf 6376005711) (lf 3211529)) (node (node (lf 1204243) (lf 17047437438) (lf 1204243) (lf 1204243)) (lf 417827) (lf 122060489179290) (lf 3244351)) (node (lf 7969822190145161560200) (lf 1564735) (lf 132506789159081) (lf 3285391)) (node (lf 1351717) (lf 56630687948871) (lf 1657386792527724592) (lf 16107044869))) (node (node (node (lf 73735) (lf 128654135607336) (lf 73735) (lf 73735)) (lf 7315234853) (lf 7583965257) (lf 3227925)) (node (lf 1677893651) (lf 20669825044) (lf 1004422578034032798) (lf 3375433)) (node (lf 12684861595) (lf 105015911309487) (lf 129758144512202) (lf 3408249)) (node (lf 56628003282983) (lf 44535120437257) (lf 2039929) (lf 12483354682))) (node (node (node (lf 147337511043076) (lf 117660227125306) (lf 147337511043076) (lf 147337511043076)) (lf 7449485359) (lf 52232641470487) (lf 3211559)) (node (lf 84022336846697872777953286) (lf 855785096552530086) (lf 15772442819) (lf 3342675)) (node (lf 12819112095) (lf 175926021586976) (lf 132507057873101) (lf 3383707)) (node (lf 127005875298467) (lf 114912455598217) (lf 3113068) (lf 16644104312))) (node (node (node (lf 1302663) (lf 1786068) (lf 1302663) (lf 1302663)) (lf 7583703087) (lf 119311441764505) (lf 3375413)) (node (lf 18143619768341) (lf 1414162721943142426) (lf 128108608643239) (lf 3391845)) (node (lf 2617548835) (lf 4899512387) (lf 61030076833871) (lf 12214255621)) (node (lf 128105521160359) (lf 129207314784459) (lf 17249009904) (lf 14362484822)))) (node (node (node (node (lf 1597603) (lf 126454038577176) (lf 1597603) (lf 1597603)) (lf 129205167055019) (lf 7449731143) (lf 3244301)) (node (node (lf 5570207763) (lf 139653412798566) (lf 5570207763) (lf 5570207763)) (lf 3691405331) (lf 6376054815) (lf 3408193)) (node (lf 120407194837147) (lf 8523341883) (lf 1080992019110232232) (lf 3441009)) (node (lf 3020234789) (lf 118211393167559) (lf 141303419314353) (lf 17046683653))) (node (node (node (lf 1122439) (lf 102266795671606) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 941365585509941392) (lf 3227927)) (node (lf 117108525703317) (lf 11437260579116744491030) (lf 778273) (lf 3490121)) (node (lf 1302559) (lf 140200551866527) (lf 129207784521898) (lf 3506553)) (node (lf 56628540203047) (lf 1477224663142154248) (lf 3080313) (lf 1736839))) (node (node (node (lf 1417373) (lf 131953878499386) (lf 1417373) (lf 1417373)) (lf 4228243495) (lf 1540278906820018198) (lf 3424553)) (node (lf 100615582834835) (lf 855784546461073558) (lf 7315431461) (lf 3473751)) (node (lf 14966579355) (lf 5033730115) (lf 130307833036972) (lf 3506559)) (node (lf 8486322024707295297670) (lf 7969930299079227113608) (lf 210015244632126) (lf 10201735192))) (node (node (node (lf 1695903) (lf 16644735096) (lf 1695903) (lf 1695903)) (lf 7583703081) (lf 136903762026697) (lf 3506485)) (node (lf 1261021641035644936) (lf 103916399583387) (lf 127558852821158) (lf 3539301)) (node (lf 6644129827) (lf 117111747322053) (lf 69826438291535) (lf 13422362629)) (node (lf 8560081976655523119240) (lf 129207314768067) (lf 3219847) (lf 15436226662)))) (node (node (node (node (lf 172037) (lf 139648178307096) (lf 172037) (lf 172037)) (lf 1053944578930204834) (lf 14027448519) (lf 3162383)) (node (node (lf 10134659219) (lf 136355548954736) (lf 10134659219) (lf 10134659219)) (lf 12282388627) (lf 69825364418591) (lf 3522881)) (node (lf 102815008776339) (lf 8523341871) (lf 59930565173291) (lf 3539313)) (node (lf 95119098552483) (lf 127008023044291) (lf 1153054011597390000) (lf 1187975))) (node (node (node (lf 1122313) (lf 14631223350) (lf 1122313) (lf 1122313)) (lf 12684992677) (lf 1522263958621798418) (lf 3424537)) (node (lf 1237015) (lf 1396149973036613654) (lf 843875) (lf 3293515)) (node (lf 6375612447) (lf 1144019321196298414) (lf 62129722712109) (lf 3375485)) (node (lf 96218610196643) (lf 128106595147973) (lf 141303956185273) (lf 1785991))) (node (node (node (lf 385031) (lf 117661166649416) (lf 385031) (lf 385031)) (lf 11879702695) (lf 122609976533143) (lf 3162411)) (node (lf 100615985488019) (lf 136901614182553) (lf 1603340847549022244) (lf 3375457)) (node (lf 8191210140627843104918) (lf 13356277955) (lf 62129856929871) (lf 1089543)) (node (lf 1333091880732508196) (lf 8560262142083443753096) (lf 17181958366) (lf 12215001142))) (node (node (node (lf 139273) (lf 128657222615126) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 1117012018962530504) (lf 3424567)) (node (lf 119307280507029) (lf 855787295844221098) (lf 136905372803303) (lf 3457383)) (node (lf 12013838499) (lf 954875284611965060) (lf 110621361578709332567638062) (lf 14362001413)) (node (lf 1400875) (lf 13758980293) (lf 3350935) (lf 16107315312))))) (node (node (node (node (node (lf 548899) (lf 92369177608216) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 1062963875027697860) (lf 3547567)) (node (node (lf 1319057) (lf 15705260138) (lf 1319057) (lf 1319057)) (lf 1466419) (lf 14899962010) (lf 3391803)) (node (lf 7969822190145161576596) (lf 12685099180) (lf 128108608430249) (lf 3457387)) (node (lf 12013887651) (lf 56630151028807) (lf 1657386792662171696) (lf 15436128358))) (node (node (node (lf 1351813) (lf 117659019165736) (lf 1351813) (lf 1351813)) (lf 7315234859) (lf 1712209) (lf 3326223)) (node (lf 12013756563) (lf 20669939748) (lf 140202699612319) (lf 3227973)) (node (lf 981871590655615122) (lf 69823216672815) (lf 13355929156955920744490) (lf 3506547)) (node (lf 30239321546787) (lf 8486466157489704943750) (lf 203416228479026) (lf 12214255623))) (node (node (node (lf 6198790635083801870468) (lf 139650191573046) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719403) (lf 14295793812) (lf 3244315)) (node (lf 47832447000599) (lf 101717107859607) (lf 15772475619) (lf 3342673)) (node (lf 6375596055) (lf 21475344432) (lf 7584194605) (lf 3506557)) (node (lf 127005875314855) (lf 128106595147913) (lf 140754200232120) (lf 16107044871))) (node (node (node (lf 1302673) (lf 136352864600136) (lf 1302673) (lf 1302673)) (lf 855780697969082534) (lf 122060220711062) (lf 3178801)) (node (lf 7896026205551489900678) (lf 1531963) (lf 1612349146651181094) (lf 3514795)) (node (lf 88521290514576) (lf 15235375299) (lf 69826572574799) (lf 10201636888)) (node (lf 101716705222823) (lf 129206509478091) (lf 17249059064) (lf 1736721)))) (node (node (node (node (lf 1597575) (lf 14228324376) (lf 1597575) (lf 1597575)) (lf 129205167038635) (lf 7449747535) (lf 3227913)) (node (node (lf 1543675923) (lf 128658296356966) (lf 1543675923) (lf 1543675923)) (lf 417811) (lf 1826911) (lf 3277119)) (node (lf 1269787) (lf 4228341815) (lf 136904835670185) (lf 3309935)) (node (lf 2751766563) (lf 98531217785703672605851654) (lf 141303419347177) (lf 16107217008))) (node (node (node (lf 188423) (lf 131952670539816) (lf 188423) (lf 188423)) (lf 11879686315) (lf 12396716465226540187664) (lf 3277077)) (node (lf 1243006692703223812) (lf 1499191) (lf 1144036915530023070) (lf 3408201)) (node (lf 10805813397) (lf 105015911309471) (lf 129758144512170) (lf 3424633)) (node (lf 56628540153895) (lf 1477224663142154308) (lf 3080313) (lf 13422362631))) (node (node (node (lf 1286289) (lf 14631256122) (lf 1286289) (lf 1286289)) (lf 3154468903) (lf 47834326425623) (lf 3227943)) (node (lf 84023517438318590189256710) (lf 855785096552530070) (lf 15772442787) (lf 3359063)) (node (lf 14966595743) (lf 21475229728) (lf 132507057873069) (lf 3408255)) (node (lf 127005875364007) (lf 128107668906181) (lf 2089087) (lf 17046683655))) (node (node (node (lf 1433735) (lf 15436775526) (lf 1433735) (lf 1433735)) (lf 3288703017) (lf 136903762043081) (lf 3391797)) (node (lf 18143619768329) (lf 105016045559963) (lf 128108608413863) (lf 3424613)) (node (lf 2885984291) (lf 1459205866317692932) (lf 61030076833839) (lf 12214902838)) (node (lf 101716705222821) (lf 120410416439491) (lf 3162371) (lf 1785873)))) (node (node (node (node (lf 873787397950718084) (lf 128653061865496) (lf 873787397950718084) (lf 873787397950718084)) (lf 129205167022243) (lf 7449862223) (lf 3260685)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 8523604047) (lf 3440961)) (node (lf 102814874558611) (lf 4228309039) (lf 1117020816129196200) (lf 3457393)) (node (lf 3020234789) (lf 127007486189767) (lf 1153054011597586640) (lf 17046741118))) (node (node (node (lf 1237127) (lf 109963377180726) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 1080978823360118928) (lf 3277079)) (node (lf 702645114753925252) (lf 1396149973036711974) (lf 663585) (lf 3539273)) (node (lf 2214846491) (lf 140200551833775) (lf 1941613) (lf 3539321)) (node (lf 88858040197222780681601030) (lf 1477224663142137864) (lf 3080313) (lf 14362001415))) (node (node (node (lf 1679517) (lf 136351925076026) (lf 1679517) (lf 1679517)) (lf 7449468967) (lf 1540282755446259734) (lf 3457321)) (node (lf 118207768879251) (lf 101717107875993) (lf 195720318304324) (lf 3490135)) (node (lf 12819095703) (lf 5570601027) (lf 131957301805228) (lf 3539327)) (node (lf 1384489) (lf 8560226109437932765320) (lf 210015244501054) (lf 11274616849))) (node (node (node (lf 1695919) (lf 17047388286) (lf 1695919) (lf 1695919)) (lf 91882494582086001678942224) (lf 119311307448473) (lf 3522869)) (node (lf 1261025489527685128) (lf 105015911276699) (lf 1044962122311188646) (lf 3359079)) (node (lf 87650737709102135901454371) (lf 918844288368394372) (lf 69826438291503) (lf 13422862408)) (node (lf 8560118005452542083208) (lf 981897982156300482) (lf 3227907) (lf 15704342545)))) (node (node (node (node (lf 303109) (lf 100066832859176) (lf 303109) (lf 303109)) (lf 1053944579064422562) (lf 14966989007) (lf 3211535)) (node (node (lf 10403094675) (lf 139654083887216) (lf 10403094675) (lf 10403094675)) (lf 12550824099) (lf 122610245099727) (lf 3547567)) (node (lf 120407194820755) (lf 8523341855) (lf 59930564976683) (lf 3359091)) (node (lf 92370051022980) (lf 127008023109831) (lf 1153054011328954544) (lf 10200743943))) (node (node (node (lf 40134926082057) (lf 126456051843126) (lf 40134926082057) (lf 40134926082057)) (lf 15906218149) (lf 14497259716) (lf 3490073)) (node (lf 30238247673875) (lf 105015777091763) (lf 876643) (lf 3342667)) (node (lf 2080595991) (lf 1144019321196298398) (lf 893035) (lf 3391869)) (node (lf 100616656707747) (lf 110514274869385) (lf 141303956054201) (lf 15435874311))) (node (node (node (lf 647175) (lf 14631370824) (lf 647175) (lf 647175)) (lf 12819243183) (lf 122060287959238) (lf 3195179)) (node (lf 118209782145171) (lf 101717040758936) (lf 195720318058532) (lf 3408225)) (node (lf 1318945) (lf 13624713411) (lf 62129856929839) (lf 1187845)) (node (lf 1333088032240467976) (lf 1663051) (lf 17181958334) (lf 12482723857))) (node (node (node (lf 270353) (lf 131955757547606) (lf 270353) (lf 270353)) (lf 132503030833321) (lf 977398781112287384) (lf 3473719)) (node (lf 119307280490633) (lf 855787295844221082) (lf 132506789404873) (lf 3506535)) (node (lf 15235063971) (lf 1630279) (lf 1974385) (lf 14362386518)) (node (lf 58827831894059) (lf 15906480331) (lf 3416479) (lf 16643981329))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a451c1c709ed 0xd7c29648a581b6 0x1d3439548a786c2 0x22a62d385b10e3e) (w 0x192455c6010e85 0x1cec30f48ad8c3e 0x22be00480650be6 0xda2458c1b3036a)) (q (w 0xe6422f48b387de 0x22de2a285cc916b 0x228a45cc3210ba9 0x129424248a38b52) (w 0x139245ec3f31177 0x1cac2d748bf8dee 0x230e36786091183 0x1cac462c74d0cf1))) (q (q (w 0x23262da82b7118f 0x1342f787390c21 0xfd429948cb8012 0x17bc00448cd899a) (w 0x233e2ac84e68bdf 0x134468c5f50c25 0x16a46ac61f11a7 0x14bc29a824107fe)) (q (w 0x22fe30488be91af 0xaa246cc4c70b55 0xada46dc5ff0cde 0x31c15c48dd835e) (w 0x238630186f091bf 0xaaa471c123090d 0x12ac2f148e58156 0x1c6437e48e7866a)))) (q (q (q (w 0x22c2475c67f11d3 0x1cb2476c0cb0192 0x23c637688ef8e82 0x122a479c2f3090d) (w 0x132c00b48f587fe 0x23e62f285dc91ef 0x1c0e39e874d0e05 0x12fc29f85cd0a46)) (q (w 0x12fc29f852291f7 0x12fc29c852491fb 0x240610b853491ff 0xaa41a480ed0571) (w 0x180433686930cfa 0xa243a587510c12 0x241623584609207 0x17d42f984c10011))) (q (q (w 0x241e25e84d88beb 0x19b4484c74d0ded 0xa240d782ab09d2 0x243614582a69217) (w 0x1924331c70d0cc5 0xe642378462921f 0x23be477866e9223 0x11a423149138b6a)) (q (w 0x245e3988750922b 0xe34228841709c9 0x246e39985b89233 0x136a35ac6050d69) (w 0xe6448a491d8dda 0x7c00e82aa923f 0x1e2491c28b1243 0x1d7c3ad832f065a))))) (q (q (q (q (w 0x1a163048684924b 0x1ca4327492785d2 0xa7414d80168c9f 0x24ae25e84da9253) (w 0x24b639685ff0dda 0xe1c272492f8b6a 0x24ce47885b49263 0x1cac49ac74d0e95)) (q (w 0x24e62dc85d5126f 0x136c49dc8e10ce5 0x24fe1bf8462927b 0xaaa48ec5ff1239) (w 0x16d439687410cde 0x250e49b85b29283 0x17fc4a2c72d0b65 0x19de3038676928f))) (q (q (w 0x2526304874b0ba9 0x11824a5c913054d 0x1284243494d891e 0x2546462866c929f) (w 0x7414482ab056e 0x19440ef4953803e 0x171a4aac6790c12 0x11ac2e4495788d6)) (q (w 0x256e3a0873e92b3 0x77c3b4495d8e5a 0x25861f9848c92bf 0x180c32b4963893e) (w 0x259614c82ce8caf 0x259e304874b0bad 0x174a4b4c5670ba5 0x175a4b5c451082a)))) (q (q (q (w 0x19b24b6c5b3126e 0x1514483496f92ce 0x9d427e878c92e3 0x6c0d781e30f0a) (w 0x1cec3224973803e 0x194088861f0c8b 0x25de14482b692eb 0x7415649798636)) (q (w 0x17fc337897b803e 0x105c2ea497d8c76 0x25f407c497f8bae 0x5944bec01d0036) (w 0x180439785b09303 0x1da24c2c6971307 0x261e3c2850f035e 0x262639787310d2d))) (q (q (w 0x1cba321c7390c85 0x24444c3472f8c02 0x19e43a686929223 0x262e28485c2930f) (w 0x18fa48bc9170ba9 0x1d04376498d8dce 0x263e4a185d28ddb 0x16ca4c8c7410cdd)) (q (w 0x181631f86050e6a 0x7c00d850f12bd 0x257e20785d28c7f 0x1a524c9c4970972) (w 0x13f42e149959322 0x26661328078932f 0x1b724cdc9910c75 0xe64279499d926a)))))) (q (q (q (q (q (w 0x26863768652933f 0xbfa4d1c4930bad 0x13d24d2c2990662 0x158427349a7838e) (w 0x12f427449a9897a 0x26b625e84e49357 0xa6417f49af8ac2 0x26ce45586709363)) (q (w 0x26d6010801f1255 0x136a4dbc4970bb1 0x17543a586090dd6 0x26ee49a86ea9373) (w 0x174a32ac7310ca9 0x181c32d49bd8aea 0x182437b89aa8cb7 0x48c18248c19182))) (q (q (w 0x26864d089b4937f 0x12e24e0c16501f1 0xd741d149c3891e 0x271e25b83b6938b) (w 0x14ba4e4c9b50f09 0x69416949cb8b52 0x10b425c49cd861a 0xd342c184b8939f)) (q (w 0x17f431349d18bb2 0x10344af45fd80ca 0x7414489408c4f 0xe242724941803e) (w 0x1a3a4e9c4c512bf 0x17a2347c6230e1a 0x26843c249d58a16 0x275e27e89c89343)))) (q (q (q (w 0x18fe28189a10c7d 0x77a4d0c9090dd5 0x1d34367497392e6 0x1b4e39886d28d9f) (w 0x1e024ecc31b0bad 0x123c4ec87950942 0x19b4304874b08c2 0xb6c3b682890556)) (q (w 0x11cc05e801f003a 0xab24edc9810eca 0x17a44eb89dd9276 0xb3a4ebc01f003a) (w 0x248c1438771124a 0x249600f801d0556 0x180c14386730555 0x26d43b686f105a2))) (q (q (w 0x18fc3c281a51222 0x180e00f801d0a06 0xaac49282890ed9 0xecc35785ff0cde) (w 0xdfc21286030eea 0x6c48284630b92 0x1de4010801f003a 0x2f43be847313b6)) (q (w 0x180e3c889810eca 0xd1a31fc49313b1 0x1e3413a81db0566 0x76e00f801b0bca) (w 0x6bc25d84f50f09 0x11344a985a7034a 0x76c3ca89d90636 0x1c7c3a586530d2a))))) (q (q (q (q (w 0x19b433786090bfe 0x1db43b482890556 0x7416d82dd0b7a 0x76e4c08765003e) (w 0xace3008743116d 0x1794156878d0ce2 0x172400f801d13ae 0x11e43bc41db83b6)) (q (w 0x26043b281db0de3 0x25ca0edc7910c06 0x170a301c01f0036 0x17fc32986030de2) (w 0x1da414482ab0cde 0x7416d82dd0eda 0x1bc42e34603803e 0x76c4c087650c06))) (q (q (w 0x268427441db8f22 0x1bc623985c88c07 0x13ca3a5c9350e79 0xc6c2ea4911898e) (w 0x254e126834c924b 0x268a4b9c53f0f11 0x19bc15649d78642 0x16cc396866f8bfe)) (q (w 0x276e0ed801f003a 0x13d2359c7190d65 0xe5c27949df89fe 0x11841e0846693c3) (w 0x220c235887693c7 0x279e01f80f893cb 0x13ca4f4c39d09e5 0x72c27a49eb873e)))) (q (q (q (w 0x27be0e381f893db 0xc1e1848055060d 0xc261af83fd06f5 0x136235cc7390d71) (w 0x251c39f49f19276 0x27d61c4845093e7 0x17322f7c5f10bdd 0x1cb42f8c5ff0e7e)) (q (w 0x135a4fcc5b513ef 0x184402649fb9266 0x27f628384f28c23 0x119a4ffc16501ed) (w 0x5941a44a01817a 0x28160b284b89407 0x1cfc503c53f0b99 0xa2415c473f8ff2))) (q (q (w 0x282e18c80cb1413 0x10b42c288bf0e21 0x31c15d48bf8712 0x283e114834e941b) (w 0x144508c5550b35 0x284e045808900a6 0x115250ac0c708a9 0xa2415d4a1786fe)) (q (w 0x286e11483469433 0x178a46ac8d500c9 0x5941a749c39386 0x287e39d85f2943b) (w 0xb52510c0090c9a 0x14e426b4a23861a 0x245c33e4a25897e 0x11ac3f44a27856e))))))) (q (q (q (q (q (q (w 0x19e43a686389453 0x28ae0cc87d88cf3 0x111a516c1af09d1 0xc3c15c4a2f86d6) (w 0x10e42f74a31818e 0xdb41c083b29467 0x7660ec8346946b 0x13a251bc56b09cd)) (q (w 0x251c39f4a398712 0x21416c81fa928f 0x10b42c64a3b8112 0x28fe2168584947b) (w 0x1fd2455c8ab0ddd 0x142c28287fd119e 0x2140f881fb034a 0xa4415c4a418112))) (q (q (w 0x31c51487ec9487 0x1f540d282890576 0xb6416e81f50fba 0x22404281990fb2) (w 0x281a522c5c1031a 0x19ec5224a479156 0x251c400873f0bfe 0x29145208a2a948b)) (q (w 0x17fc37c89471002 0x1fe425f818d0e7e 0x1cfe24985d28bff 0x15ac27249478ab6) (w 0x181e303869c9483 0x136234ec7570692 0xc545014a459266 0x292e29f87f89493)))) (q (q (q (w 0x1362526c3f90909 0x5944e74a4f897e 0x294e0e684f694a3 0x12e252ac1cd09f5) (w 0x291c26c4a5782c2 0x292c3fc84bf0bfe 0x296616c82d09497 0x175a52dc48f0bb9)) (q (w 0x14fc26c4a5d861a 0x29862ad85d294bf 0x22404282d913dd 0x29964a882b894c7) (w 0x161a533c17f0b55 0xacc3774a6984ea 0x29ae1b383f68567 0x1caa536c0c708a5))) (q (q (w 0x6641554a6f8d9e 0x29ce13a81e094e3 0xab253ac1991255 0x132447b4a778332) (w 0xf5a47bc79d0ec6 0x14c3b183a706f6 0x22c042806b0f3a 0x29ee0d787d894f3)) (q (w 0x29f636887410e41 0x29fe008801309a1 0x1826304871f0b4d 0x1c7e36b86e70d01) (w 0x1bea540c4c70a59 0x2a163a88a838e62 0x1d4433ec7310cf9 0x2a260d784e6950f))))) (q (q (q (q (w 0x174a545c53709ad 0x180637d86010ea2 0x1672546c5610ba5 0x13f42cf4a8f9516) (w 0x1f844d887dc9523 0x2a4e0cc84da9363 0x16aa54ac199120d 0xdac2224a9794fe)) (q (w 0x28ae2868a2a9533 0xa9a54dc0ab1531 0x2f449f4a9d8512 0x24062678900927f) (w 0xa9a54fc5050fb1 0xb6c0854aa18332 0x2a8e043808501b6 0x1b7a552c5e90b85))) (q (q (w 0x15844c74aa792b6 0x2aae2f3859c9553 0x1c42556c5450ff9 0x19dc1534aaf8e9a) (w 0x2740714ab18e92 0x2ace033879d01f6 0x12c255ac4bd1459 0x1b7255bc06b00ce)) (q (w 0x2f422b4ab98d9e 0x2ac1544abb86fe 0x2afe2a284d6957b 0xfd446682fb0919) (w 0x149638185249583 0x135a381c53909b1 0x1f92561c44506d6 0x1b9c3724ac587aa)))) (q (q (q (w 0x2b1e2b5898e8dcb 0x1bf638c86fd09c9 0xada310c62100c9 0x293a564c2b911da) (w 0xe244d64acb8a72 0x2b3618a85d4935b 0x2b3e1c4842d075d 0x1c5a53dca7b09cd)) (q (w 0xc544d847178e32 0x1ff24d8c30d0636 0x70427a4ad18ac2 0x22429b859a95a7) (w 0x142c53d4ad58116 0x2b5e15185aa94f7 0xe9a49bc9370ba5 0x1ac1ed83dd06e2))) (q (q (w 0x2b6604580850f3a 0x24a256dc8e90da9 0x492494c7630f3a 0x19c0278add814e) (w 0x2b8618d87dc95bf 0x1612571c52b0609 0x1a7c3414ae58a8a 0x22d623488b48d07)) (q (w 0x1722358c7310d61 0x6644854ae785be 0x1bf637e875295d3 0x1bba31ec7310c79) (w 0x9d450e4aeb8e62 0x2bbe14c85aa95db 0x1cc41b586ef09ad 0x2bc625e8abe8ddf)))))) (q (q (q (q (q (w 0x2141bf83891589 0x9d42c64ac58116 0x2bd62848ad895e7 0x178a57bc33105a9) (w 0x1c3431b4af9861a 0x188e03280cd0c46 0x240ca828d054d 0x1cec30985f3009a)) (q (w 0x18de39c87088be7 0x111a384c5ed0bb9 0x114257dc0250052 0x135a53ec5a714fa) (w 0x217a4d0c4e51342 0xfe257ec88b08ea 0x24ec1534aff86be 0x187639c861c9603))) (q (q (w 0x2c0e25e84bf111d 0x1e2582c15708cd 0x2c0454a4b078f9a 0x12ac2f04b018332) (w 0xa245804b098672 0x2c3623584429617 0x2c3e14582891069 0x167a4cdc99b0551)) (q (w 0xccc2ef4b1184fa 0x266601c89989627 0xada390c7210b4d 0x2c5e1488b15861e) (w 0x161258cc4030869 0x2c6e21685590a76 0xd0258ec5e50b85 0x10742cd4b1f82b6)))) (q (q (q (w 0x245c37d4b218742 0x245e2658a528df7 0xe242d78a6f08ad 0xcfc039833c94a7) (w 0x55c0ad8904867b 0x29be0e682d4867f 0x2c8e148832105d5 0xdba592c1c70599)) (q (w 0x2c9e26c84df0982 0x2ca6032861d0ccd 0x15462a880590aa5 0xc1417e812d11ad) (w 0x154e4ad8712825b 0x2cae2c388d78b9a 0x1bda596c4bd09cd 0x2abe2c286f7955e))) (q (q (w 0x7c2595c5451655 0x178a597c269034a 0xe442314b318942 0x2cd610b82fc9667) (w 0x173259bc56b0ba5 0x60417e4b398e96 0x5ec0d04b3b8306 0x27c09580b882f7)) (q (w 0x143c23d85ca967b 0x2d062d28a6c967f 0x2d0e1258249056d 0x1854353c7290d4d) (w 0xbf25a2c04d06de 0x234433449cb9396 0x287c00448d1809a 0x1a3e3478064943f))))) (q (q (q (q (w 0x115a5a3c8d70b09 0xa2406382bb0e3e 0x2d2e29d85cc9693 0x186602686db0c31) (w 0xca45a6c4990bad 0x96412b82b6969f 0x2d4e11a821a96a3 0x16a30ec61d00c9)) (q (w 0xbfa5aac54d0a9e 0x150c0264b5782aa 0x187c39d86130b9a 0x1c12309c57100ca) (w 0x1cc4338461f8e82 0x1c1638c87068ce3 0x2a02383c99d0971 0xfcc242471987e6))) (q (q (w 0x2d6e02c830a96b3 0xa0a5aec2991649 0x285c27c4b5f845e 0xaf415c81a50b4a) (w 0xc260148308942f 0x2cf257fc3fd15fd 0x9c0cf4b3d804a 0x68601381a0833f)) (q (w 0xdda1bec02906f9 0xa41bd43778052 0x74e01c81d286f7 0x59a0eac03903a9) (w 0x9c0d14167810e 0xa0e04482828347 0x3a205dc0250175 0xe40e840e9806e)))) (q (q (q (w 0x39e01b80e683a3 0x38a072c03701c9 0xd402440e3806e 0x11e01a80468093) (w 0xa120b4c08702d1 0x22414042858112 0x2e601280b88503 0x10da012c025016d)) (q (w 0x22c21a40b78116 0x12e01a804a886b 0xe8a014c02906f1 0xec1d243798076) (w 0xe8601d83a08747 0x298a1d2c03b074d 0xec4e243a78a0a 0x27162398aa2886f))) (q (q (w 0x2d7a531c08b1631 0x8c40bd4aa38112 0x10e00d804282f7 0x102118c083085d) (w 0x841b740418036 0xe3e019838e86df 0x6da0ddc0310375 0xc40dc41b78062)) (q (w 0x33601780cc8373 0x2ba068c02f01a1 0x20413b40af803a 0x33e01780ce84ef) (w 0x29ba217c4cb13d9 0xb7459f4a6f8536 0x2cfe2ac89d29633 0x2a5a57ac47515e9)))))))) (q (q (q (q (q (q (q (w 0xec5904a97814e 0x22c601888b09643 0x2682476c02f11d9 0x17dc00449a1897a) (w 0x17e62fc80088bef 0x132004c5fb0011 0x185402645fb8c2e 0x13630d804c8c2b)) (q (w 0x5da032c62500c9 0x1a841ad41778c96 0xd6e351835a8c2f 0x10f220cc6c10831) (w 0x1b3421e461b8d92 0x10f6365843c8c4b 0x169a325c7250b4d 0x1c9c2d346a18e46))) (q (q (w 0x1a8e37386d68b4f 0x19021adc6e706b5 0x1a7c34546418d3e 0x185e3a686168d17) (w 0x1c82343c7410d0d 0x1cc40bb469f8e82 0x1a8639886a082ef 0x1972318c7390c61)) (q (w 0x1cec315465d8e72 0x197e39d865e8c57 0x183a35dc73b0d75 0x1ca4316460f8e52) (w 0x18d639486348c5b 0x186a2fbc7290bed 0x1c342fc461b8e52 0x17ee38685fa8bf3)))) (q (q (q (w 0x19235ec6db0d79 0x1a4400440658db6 0x136348804c8013 0x5a01bc037002d) (w 0x1d6c00b407180e2 0xae01580168d23 0x5a01ac035002d 0xec00b40398072)) (q (w 0x1b603680168077 0x5a037c06f002d 0x1e7400b46c18f36 0x1b2e3de80168d93) (w 0x5a366c7ad002d 0x1f0400b46d78f4a 0x1b9e3d080168db7 0x5a386c7b1002d))) (q (q (w 0x1f4400b47218f8a 0x1c963e680168e47 0x5a393c7a9002d 0x1ee400b47298f6a) (w 0x5e3e480168e63 0x1e2005c00b00f1 0x3c03c400d801a 0x10e0168042801f)) (q (w 0x10a020c02d0081 0x1f4020404380fa 0x12601180488083 0x12a023c023008d) (w 0x96c551404b8046 0x9e013817a80f3 0xaa00cc0190d21 0x8c01a402b8eba))))) (q (q (q (q (w 0xd63b086c08047 0x1b2a0bdc7630d91 0x1dcc36646918f06 0x1b263b586d68d83) (w 0x1b9a365c7870db5 0x1ddc38646cd8ece 0x1b6e3c587208daf 0x1c92373c7970e45)) (q (w 0x1dbc393470d8f26 0x1c8e3bd87288e43 0x5a392c77f0e61 0x13244f440178f1e) (w 0x1ca60cb89068e4f 0xadc398c987068d 0x1ce6148830f035e 0x8d629682350a69))) (q (q (w 0xd1a39dc3f506d1 0xa2c5504741861e 0x1d6e28185c88e9b 0xddc21f475d88ea) (w 0x1d8e1fa83ed0ec3 0x1d9e29682350aad 0x13a43b5c44f0575 0x1dbe25e81af0d3e)) (q (w 0x1dce01d803909f5 0x17323bbc0570249 0x15143a6877f9366 0x13ec1e285188f07) (w 0xdcc3b3478789ea 0x8bc297478b86be 0x1e4e06f82ce8f1f 0x1e6e26684cf002d)))) (q (q (q (w 0x1e7640980c71079 0x13ca025c0850095 0x56407447a18992 0x1ea60ac80e48f4b) (w 0x14b23d6c4cd0b55 0x1b425847b18b1e 0x1cc25847b580e2 0x225455a88468f73)) (q (w 0xfc1da47bd9066 0xc842eb47c1885a 0x151429f88968f8b 0x1f3625f84d68f93) (w 0x276441a47d18db6 0x2a8e503889a93d3 0x2c0c55ac53f09ad 0x2d863e6889a96bf))) (q (q (w 0x148a5b1c1550249 0x14fc44d4b658ab2 0x175a5b0cb6116cf 0x27a64f48b69862a) (w 0xe9251bc4c5146d 0x2bcc4034b6b884a 0x5640734b6d9032 0xec01b846281cf)) (q (w 0x2dc627f84f296df 0x2dce29a82350431 0x14b25bac0770846 0x2d542974b7796aa) (w 0x72c27d4b79842e 0x1ac03384ae96f7 0x2dfe29f884096fb 0x281a5c0c0c708ad)))))) (q (q (q (q (q (w 0x1b6c5c1c5b712ba 0x166a5c3c70d170b 0xbaa1e4c3c9079e 0x23525c4c853061e) (w 0x85c0964b8b8856 0x2dbc1b28462825b 0x12a4255800e971b 0x2e461048530971f)) (q (w 0x21e25c9c291056d 0x1d325cac88d0926 0x2e5e18a896f92de 0x1d3a5ccc4bd10dd) (w 0x18825cdc7c50d3e 0x16c44454b9d8c6a 0x2e86145869e973f 0x1a4239cc2750e71))) (q (q (w 0x1fc4007800b001a 0x20c03f84b88d23 0x2e8e28185c28fe3 0xc3c4234ba588ea) (w 0x2ea621683b4974f 0x171a5d5c62d0c29 0x2ebe23c8bad85b6 0x18ba5d8c4fd0b89)) (q (w 0x1d322fcc0af0bf2 0x16a416749139226 0xc9419188d49767 0x2ede19082b8976b) (w 0x444057862d0c8d 0xd2404881371773 0x2eee15482eb1406 0x1d5a5dec275068d)))) (q (q (q (w 0x268c5018bbf8c0e 0x225c21688629783 0x2f160ca82a69787 0x22ba5e3c0db059d) (w 0x11825e4c1ad0352 0x2f362368bcb81b6 0x264426d8a9b0555 0xfc4ff4bcf8dda)) (q (w 0x2f4e0cc8bce97a3 0x2f563f987bf11a9 0x16125ebc46b0b85 0x3425ecc42d0ab6) (w 0x24125edc6210c6a 0x1d325eec48f017a 0x24ec1554bdf8ce2 0x2f8e4a8874c97c3))) (q (q (w 0x2bfa5e2c28b1789 0x2445dc4be58846 0x25d6129897497cf 0x19c414583151775) (w 0x181c3a786870ea2 0x66426f4bbb8eae 0x2fae39686ed17d3 0xeda5f6c57711a9)) (q (w 0x197c4564bef807e 0x2fce048811097e3 0x2fd6007800b0071 0x14ba5fbc1630691) (w 0xaa25fcc4cf041a 0x11bc1ee4bfb932a 0x2ffe23d8ba297fb 0x243e088890f0409))))) (q (q (q (q (w 0x1fb2600c46f1745 0x300e3ee87d5138a 0xae45a88b9d019d 0x301612988d4973b) (w 0x301e126825703b9 0xbac604c10f090d 0x1f404081e29817 0x303e2ad8898981b)) (q (w 0x30460e6839f17e9 0x11c6238839908c5 0x734233849f17e9 0x2f44a64c139822) (w 0x19ec3a782b90bae 0x30560c08218929b 0x2a324f3c9c713cd 0x130c2fa4a8d8926))) (q (q (w 0x305e27f899e8beb 0x1d0a60cc37f075d 0x126c4b54c1b97be 0x30762398bca92d7) (w 0x2f1411389270cd9 0x307e2a58610924f 0x94c1748bdf0d11 0x2f7c3a84c218516)) (q (w 0x24432481109847 0xa2c5e282a90bf6 0x10ec04b8452984b 0x30a60c788ca984f) (w 0x1ffa615c90d178a 0x30744354c2d9226 0x13d2617c839101e 0x14741024c318b52)))) (q (q (q (w 0x11ac23c88108a3b 0x124c5e688809867 0x10a425c4c35891e 0x30e62b58892986f) (w 0x114a61dc005015d 0x173261ec08f0876 0x2f344134c3f9156 0x332620c48f0926)) (q (w 0x310e22b84510132 0xbac2eb84991849 0x1cac4c88687126a 0x21d2622c28b0e5a) (w 0x2eec2eb4c479226 0xabc617848f1893 0x2eae5d580ae9897 0xbaa493c28b124d))) (q (q (w 0x1d3c3388687184a 0x22b461085d50ea2 0xa2c2e6892711a6 0x25d2610c4970932) (w 0xbac17485d5015a 0x19c434289350552 0xa2c61087430e7a 0x312c626c4970932)) (q (w 0x1de461189a30bae 0x2532611c7b30fce 0x21ac4ad880f08e6 0xa2c2498c21189a) (w 0x312e3d987e70ef2 0xae4175813f1849 0x1d3c338867d0d0e 0xa2c62585d70ea2))))))) (q (q (q (q (q (q (w 0x308c41c87e70ef2 0x1f2a623cc471847 0x31166228c210b66 0x25f43be8bcd0ec9) (w 0x124c25a8c451897 0xfc1184c4f891e 0x25ba628c4b901ee 0x3da4b7cc2d189e)) (q (w 0xc626807f00fa 0x81429086a10c36 0x18d433180af01a2 0x44432386490c5a) (w 0x63c04882530932 0xba44d185d50bae 0x24345e282a905d6 0x19c434289351242))) (q (q (w 0x25bc3a1873d0c7a 0x1db24b7c28b055e 0x311662287911282 0x2bc102853b18a1) (w 0x184031813f026e 0x3094362862d0cca 0x18640c78091189f 0xbac17488d30c2a)) (q (w 0x1b94490890d0552 0x1d5431e86710d0e 0x31142eb87510e9e 0xa2c2e68927185a) (w 0x31342d987fe985b 0x1484350861b0006 0x18b433180af040a 0x126408886470c92)))) (q (q (q (w 0x175c0c7809104a6 0xbac17489a30baa 0x24844868bc50552 0x19c43978685126a) (w 0x25bc61687430e7a 0x18f434440038516 0x4443cf82eb01ee 0xb43db8649179a)) (q (w 0x30842fd8001005e 0x123c2e689270516 0x148625a84930932 0x2ac05e899b01ed) (w 0x2f3458689050fa6 0x312c290807d0fd6 0x12d4249848f0516 0x186e34382ea8a43))) (q (q (w 0x192415c81110cf6 0x17ec000802f0f4e 0x1734493828b1842 0x29943b640018932) (w 0x236a323c1db1242 0x11ac586894d0156 0x191c00087db0fd6 0x16b414584930a42)) (q (w 0x185430c8c4e8003 0x63c04887f111a6 0x243415482eb05d2 0x19c434386e51242) (w 0x1d443a787550c7a 0x173449380010bae 0xc60d80018516 0x30d440d4003988e))))) (q (q (q (q (w 0x343864521908a 0x17541168c048c8f 0x1a1c49a890d05d2 0xa2c396872b1322) (w 0x19cc35983ae8cc7 0xdfc1de82a91046 0x10fc22f80ab06d6 0x20c42358b0d17ae)) (q (w 0x173425986630b66 0x1e8c3b487d70516 0x209c24b8499091e 0x2444ba46638926) (w 0xaa417582e90baa 0x1cf43388685126a 0x126424b86630e86 0x198e3d187d70516))) (q (q (w 0x44450380610409 0x18642fd86650c92 0xba4112816f0122 0x1a1c48682a905d6) (w 0x1d443a7867112b6 0x1f5c14586630bae 0x3436446638ed2 0x249e23c85c691b7)) (q (w 0xc5400186631049 0x147c1ad85a68007 0x147e12882050a3a 0x11422d3c1411849) (w 0x1ac436983b10966 0x147c2d382ed0d12 0xfc61584390702 0xdac40e8869015a)))) (q (q (q (w 0x111c441847908ea 0x2ac3328b0d0886 0x2f14154818f0c32 0x1f3c3ca828b121a) (w 0x29d444a43b19006 0x147e21f836b1746 0x2e9a2d3c429075d 0x279a331c479175a)) (q (w 0x2ac1b58869007e 0x147e221843f0a3e 0x25be0a484911159 0x25d60a2813b01ed) (w 0x266e21483850769 0x92c0f049e7915a 0xfc4ba89e704aa 0x147c4f2847510d2))) (q (q (w 0x1e544698663103a 0x152c43b88030f9e 0x238432b86b3131a 0x17341d886730cea) (w 0x21dc41989131142 0xec600188331836 0x198e09f80970221 0x3dc07a816117e5)) (q (w 0x147c23a8869007e 0xae44238baf103a 0x89c2fd86490cc6 0x1d2417582e90b9a) (w 0x1acc4628685131a 0x19b433a867711c2 0x244c450874d0ce6 0x200c3ca828b0762)))))) (q (q (q (q (q (w 0xe00188771066 0x10d207ac74b0bad 0x6bc46443b187f6 0x23262a585cc8a3f) (w 0x2eda4f3c0b30265 0x152c3944a658522 0xc9419188ac8e53 0x173411382e88647)) (q (w 0x29c60558a70844f 0x1b825d1c1fd0a5d 0x63c1554bad8c7a 0x2ede3498348831f) (w 0x1eba5e2c37f0769 0x2ea6019802d1752 0x925f9c6870d29 0xb32602c12b013e))) (q (q (w 0x6640ef4c1b8392 0x309601680311843 0x122a616c1cf09f5 0x30142454c3582aa) (w 0x311e0aa80a8988b 0x16aa625c03f0765 0x313e14d8c4d899e 0x2922628c32111bd)) (q (w 0x31563ab8c538c0e 0x16aa62bc65d0409 0x18b40574c59853a 0xe2f3800298b7) (w 0x121a61acc350909 0x317e5868c5d980a 0x2da630cb630915 0x58446a4c63883a)))) (q (q (q (w 0x2f7c34b8a4882c3 0x1d6e23d875a97bf 0x115c36a86b31751 0x307e60f85cc9753) (w 0x25325c5c0831715 0x10e42284c6592b6 0x312618a8c4898cf 0x15d41c386fd1379)) (q (w 0x31a63038a028dfb 0x31b60008c6b8e92 0x1a141548be705d5 0x43a1873d0ce2) (w 0x312424c831518da 0xaa2000c0030516 0xc5461149b39366 0x208a000c0030002))) (q (q (w 0x3ac62f4be7885a 0x231425a8bb69847 0x201c620881f0572 0x209c48280bd1846) (w 0x2eec2eb89a3091e 0xc14583151052 0x600088250002 0x1472001c6710551)) (q (w 0x634472417582ea 0x239625e88948a3b 0x10fa067c08f019d 0x2ac2234bb788d2) (w 0x308e1c08c669777 0xeba620c60f0c29 0x5d41764c6d8712 0xdac079866309b6))))) (q (q (q (q (w 0x152c221843f0156 0x30dc434417590ee 0x5d44f284750922 0x280c1888313115a) (w 0x152c46987cf02ca 0x5d643b87951006 0x229c29781870ee5 0x24ac44a84c70b56)) (q (w 0x110c21f80b106d6 0x1e5e43b879708f2 0x19743cb81751039 0x2a8c60f85370c86) (w 0x1b943a486950b9a 0x26444708685131a 0x19cc33686750cee 0x1e5414581990e9a))) (q (q (w 0x20cc48988a11006 0x301422341758002 0xdda3cbc4870cef 0x31be1af8c1f87fa) (w 0xd32638c1af1725 0x15242e64c7382ca 0x31de138858c98eb 0x58621681610971)) (q (w 0x172260dc29b1835 0x16842284c7989fa 0x31f61c48c7b89ca 0x303263fc55b0ba9) (w 0x23843254c0d8332 0x32064dd8a608c97 0x15844474c83944a 0x2b2a642c5d314c2)))) (q (q (q (w 0x1b4c63e4acb8332 0x17d43044c879506 0x322e5758aca9913 0x198a345c68b0e91) (w 0x252439e46638c86 0x5bc11282049293 0x16cc47782a8844b 0x1f41db87e291df)) (q (w 0xdac21f4c8d8106 0x118c2128436991f 0x324e21c8a1e9923 0x3256006800f006d) (w 0x233a5b9c5a916e5 0x1141ec48cf898a 0x32661b688ca992f 0xa3426c84db0a96))) (q (q (w 0xab415380ad0b46 0xaa264dc67115d6 0x7da64ec0ad051e 0x115264fc1c705b2) (w 0x1b6a650c4390702 0x38a651c4c90996 0x1d142e64ca582a2 0x32a661f84d6994f)) (q (w 0x161259cc5451671 0x2ce42e985450966 0x2ce62a288d70ac2 0x32ae261828d0d3d) (w 0xa9a325c64b09ad 0x19c426c8cad8b46 0x1bb43894caf95d6 0x135c659ca691963))))))))) (q (q (q (q (q (q (q (q (w 0xea65ac4bf0ab6 0x32de2d580a1053e 0x12ec65ccc8f09ad 0x32f60cc8cae9977) (w 0x93e12781710405 0x32fe17f82330609 0x2e02660c0c71039 0x2bac26b4cc38922)) (q (w 0xd741d24cc58e86 0x33260558442998f 0x22ba665c11b0915 0xaf2666c38b071a) (w 0x1a0c0f080f7068a 0x1b5436c86570c82 0x31c1c4803f142a 0x2b6c2744345835e))) (q (q (w 0x1552667c4550dab 0x293a668c05700aa 0x53c0b34a4f8336 0x334e211848a829f) (w 0x172266ac545002d 0x2bec3bd4cd78a1e 0x13a40628bc88ef7 0x336628183a095f7)) (q (w 0xf7266dc1990d91 0xd1a631c3d918c6 0x66413a8caf0d2e 0x337e13a874099bb) (w 0xaa2670c7430b99 0x1514580477f8efe 0x339616e85c699c7 0xc02673c9850691)))) (q (q (q (w 0x2912674c15b02aa 0xc6c15b4ceb8332 0x33be10a852e99db 0x2d461938b510ba9) (w 0x33c62b384970ba5 0x2d324dbc567136d 0xc4c5fb4325864a 0xc3424785e2969b)) (q (w 0x33ce23680e297ef 0xaea67ac4a70909 0x33de2da872b118a 0xf8267cc6830575) (w 0x51c2eb4cfb86aa 0x187267ec3290572 0x74427d4cff8ae2 0x340e2488c369a03))) (q (q (w 0xd22682c5050b91 0xe142284d07861e 0x6546144d098936 0xa9c0ec82b6832b) (w 0x1d5c338867d0c0e 0x76618d82890ea2 0x30a610a83330609 0x1392685c2150a69)) (q (w 0x31040204d0d8826 0x343e10a83049883 0xa9a688c1c509f1 0x5b41534a1b9436) (w 0x9d4216858a9a27 0x345e2f289969a2b 0x285a68cc30d0bbd 0x8c250bc67d0da6))))) (q (q (q (q (w 0x9241a34d1b8712 0x5ce0b98d129a3b 0xb52689c2551a39 0x10e44574d1d83a6) (w 0x34861868a029a3f 0x1734691c95b0d29 0x349e13281d29a4b 0xa0a694c3310bc5)) (q (w 0x4f42eb4d2b84be 0x12942f14d2d8276 0x327e2828c9e9a5f 0x2352698c3f30a59) (w 0x58c46a4d33863e 0x34de0d281f69a6b 0x136a69cc269068d 0x175269dc36d0982))) (q (q (w 0x2ce400b4d3d8ad6 0x350624d89bc9a7f 0x7726a1c28b1601 0xcaa0cbc26f032e) (w 0xa3c5d5426f8d1e 0xb52347c2ad054e 0x119a5d5c1a5017a 0x14044d34d4586f2)) (q (w 0x35260a880e49a8f 0x33ba6a5c5370b99 0x14fc6754d4d898e 0x3ca6a8c4bf1a9f) (w 0xa341554d53818e 0x2bdc3604d558326 0xa1c144828b0e42 0x355e3bd8039006e)))) (q (q (q (w 0x35662b087730d95 0x356e13a8c730d99 0x252a6aec4c709f5 0x1dec6ac494b8512) (w 0x357e2358b6e9ab3 0x357a6b0c3fd07ed 0x11dc0824d5f8ef6 0x111c23b80249ac7)) (q (w 0x24cc5124d65887e 0x359e2028376944b 0x16a6b4c1310049 0x1dec5aa405b8ef6) (w 0x2e363bd8b8c96ab 0xea3b9c77b0ee5 0x1dec5b7403b8ef6 0xe63bd803896df))) (q (q (w 0xda038c77b00e1 0x1dec03640378ef6 0x2dde3bd8b7680db 0x1ba3dac77b0f69) (w 0x1dec096406f8ef6 0x2de63bd8b78825b 0x2fd2609c77b1825 0x1dec6084bf58ef6)) (q (w 0x32de3bd8cb69823 0x19da3bdc77b1929 0x319a33bc48701d6 0x35542f74c6786a6) (w 0x123c633836f0d4a 0x26443cc875f0cee 0xea439586cf0e5a 0x112c2d680eb0902)))))) (q (q (q (q (q (w 0x263405580f30182 0x111c0b285b30e6a 0x1ac348836b087e 0x235233bc06900ce) (w 0x17040f84c9584e6 0x22404281f51ad7 0x21ec638884c9adb 0x3c00586cc98e3)) (q (w 0x121a366c7d5001a 0x134c6564cd399a6 0xe4c0e6803a9adf 0x137a6b8c4f509e6) (w 0x22b2010c021003e 0x17544bf8d2d049a 0x12d625a8ce6849b 0x34005800f0e41))) (q (q (w 0x71427a4d738fba 0x136a6bbc5011aeb 0x35e65758671195a 0x1e8406b84cb0071) (w 0xe6448f8c1709f2 0x35f6235843e9af7 0x128c6bfc11f090d 0x24243678c7a9b03)) (q (w 0x10e421d8afa98f7 0x114422b85750b42 0x2bee48486cf18f6 0x1c826c1c3330bc5) (w 0x14ca6c2c29f0542 0x349c1674d87842e 0x181c1a34d2785a2 0x307e4538c1e9b13)))) (q (q (q (w 0x17123b5c5a50ed5 0x36362858d8b85b2 0x27c60cc89f10e99 0x1f944d4850d0ff9) (w 0x2304399838911d2 0xd8c29649a98b62 0xf721b2c3a506ca 0xaaa1d2c3db198e)) (q (w 0x1a426c7c4db0b46 0x1a4033806b18ba 0x12c43f4844301d6 0x173c225806700d6) (w 0x17dc0a2862098bb 0x10e412b85751346 0x115c2748c7b0876 0x1e6403d875f08a2))) (q (q (w 0x17aa6c8c6cf126a 0xe243f28ad90a1a 0x64c0cc87d91b22 0x12f427085cf0896) (w 0x17ae25e8c8f09b6 0x15841b58a8f0ff9 0x22422b898f158a 0x1cb437684bd0116)) (q (w 0x2a3e2d7872b0d9e 0xb5c4d488ed0fb9 0x2b6426d81990fb2 0xe3456287e506d6) (w 0x35546c8838b0712 0x2ac54780bd0216 0x1f543f485eb0886 0x1ec3af85ad18ba))))) (q (q (q (q (w 0x12f42708087010a 0x1cb44c886ed0896 0x16bc395873311d2 0x35c457045eb8926) (w 0x21408280b111ee 0x159c45649a9810e 0x6442cd8a1f0ffa 0x1f6426b84db0a6e)) (q (w 0x1f7449482d5038e 0x5144d487d51702 0x174c2eb830d04b2 0x168421d8439017a) (w 0x24d4367845108ae 0x16cc396872b0dda 0xdfc1ae836b06f6 0x1d7c02983db07ba))) (q (q (w 0x22c044808500f6 0x17ac24987f50f32 0x22b42fa8a929353 0x1ec3af85690ace) (w 0x1f641b585d30f32 0x2a3e27f87fd0a0e 0xe4c4948a5d05a9 0x2a3c1ea4a5d89de)) (q (w 0x31406087dd14ba 0x124c0458085018e 0x363a060c0bd0fea 0xf541b58a8f8332) (w 0x141c3ec808b14ba 0x21404381050156 0x2a3e0558a8e94bb 0x159c4568d55143d)))) (q (q (q (w 0x2a3c63385d30ad2 0x29743ee80cb0192 0x3043ea81050156 0x21c042807b0ebe) (w 0x141c3ec84930f32 0x2f43fa84ff0ffa 0x24d439689910dda 0x26a42d7872b0d9e)) (q (w 0x64450f40c18bd6 0xe3c1b586ab09b6 0x10ec21c856707aa 0x114c49b837f0b42) (w 0x1bb436780c108ae 0x1f643fe872d0e56 0x26a428384ff0b5e 0x2143af83a90926))) (q (q (w 0x17ac3fa87990116 0x10fc1b58a928183 0x6462d7872d0dda 0xdac1bb8a8b114d) (w 0x1ff42ad87f9087e 0x1fa40c887d90a02 0x1bb436784530b42 0x16bc49b872d0e56)) (q (w 0x17ac3fa80530926 0x6443ec438f8182 0x6943b587dd038e 0x16bc39588c509f2) (w 0x114c22b85a106fe 0x17ac3fa84931186 0x2740744191871e 0x1fa21c7c10d0216))))))) (q (q (q (q (q (q (w 0x2adc24241918322 0x13cc1d083630d22 0x112c034806700d6 0x3042f587f50b9e) (w 0x230e21f87e88d57 0x1aac49bc4c906ee 0x3042f587f500a6 0x1fd402989368d57)) (q (w 0x322249bc0c10bd6 0x1e643af80c90562 0x23c14782aa8563 0x32ac3ec85f70332) (w 0xac43ee84fb038e 0x22b4310837f0702 0x1ec3af8d0908a2 0x9640a289910f32))) (q (q (w 0x64436785d70ba6 0x30439689370fca 0x16bc39589350926 0x1102158c5eb0fea) (w 0xdac6aa83818156 0x22b450f819309b6 0x24de3cc807b0ebe 0x14042208a710fb1)) (q (w 0x159c1d787fd06d6 0x5144c88937081e 0x1fa42eb85d304b2 0x1bb43f287330d66) (w 0x24d424980c10e5a 0x1fd435585af0e56 0x10ec2d285a10bd6 0x644158844f0872)))) (q (q (q (w 0x64649a89688183 0xe3a0c7c28d031d 0xac6043808500ce 0x1b42227c3611acd) (w 0x30fc26c45eb8dda 0x1aae2a284bb0332 0x10fc49bc36106ed 0x1f6428789698fd2)) (q (w 0x1aae2e180530d56 0x22c04485370b39 0x1ff428489689353 0x1aae2e180530d56) (w 0x122a4b4c6fb14f5 0xd841bd4a5d8246 0x26c4691834894e3 0x1f5418581650b9a))) (q (q (w 0x144027809f0162 0x5ec2678a109363 0x2240288ad51362 0x179440284430116) (w 0xd841bb85090d56 0x1aae02987e9087e 0x26c62a282b309ad 0x1aac3fe836b0976)) (q (w 0x2ea355c7e9087e 0x1f62508c47b08ea 0xed40d2803f1ada 0x1f541c4842d09d2) (w 0x1fa423584790fda 0x1fd40d08a110fca 0x13c52584c7099e 0x242435584bb00a2))))) (q (q (q (q (w 0x284637986b50dd6 0x29ee23a8937088d 0x1aac0298a110fd2 0x1f642a28a949423) (w 0x1aac23a8a790a1e 0x124c3004a798fea 0x66c0c98c98951f 0x15144b884d7156f)) (q (w 0x5ec0468a790fca 0x1ec3af84cf099a 0x1fd450884bb0f32 0x1fe42ff870294f3) (w 0x16fc2dd81fa8e07 0x131c5148a78958b 0x1aac25d8a110e06 0x133c266817a8e07))) (q (q (w 0x131c27e8a129423 0x166a509c7030ffa 0x1a4253cc08b0112 0x5ec04f85290916) (w 0x29ec52584cf099a 0x19c3f480530d56 0x1f72570c06b00d2 0x1f6469381991216)) (q (w 0x2b8453c85c10a16 0x133c266817b013a 0x1f940558a4b0712 0x11ac23a8a7b0fda) (w 0x1ff450987f50fd2 0x16a425d80530e06 0x15144fd46ab8d56 0x1aac400836b0976)))) (q (q (q (w 0x1cb43768a928e07 0x14343ec890b8b5e 0xddc38187fd14f2 0x1aac40084bb00a6) (w 0x24da381c36106d6 0x2edc3f449fb80a6 0x1aa4464804c9427 0xea403d875f06de)) (q (w 0x1b3c26b8a7b98ce 0x1cb439586ed12b6 0x123c25d85450b5e 0x1aac4008a130fda) (w 0x1aac4c188009427 0x1ac250869095c3 0x1fe262ec06900ce 0x23dc3fa8b1b1422))) (q (q (w 0x11f424084470162 0x1aac3f28ae10e2a 0x11f64618a1318ba 0x1bb40cc86771255) (w 0x11dc3ea85af0e5a 0x31743f687e9087e 0x13fc28687f50fb2 0x29e435588010fca)) (q (w 0x11f6381847d0ffa 0x1fd44fa85a50551 0xea424080b111ee 0x1b3c39689910156) (w 0x20043f685af0e56 0x1fa421f84470d56 0x11f4381848f18ba 0x111c058848088fb)))))) (q (q (q (q (q (w 0x317447bc43f0e07 0x133c26687e902f6 0x1440298555126e 0x155635583a908fa) (w 0x135c62e8a7b0fd9 0x1cac376895b0d9e 0x123c25d85af0e5a 0x1f9435588010a6e)) (q (w 0x166a23ec47d0aaa 0x122c48a8529077a 0x10fc221809f013a 0x22c0448b7d0fd2) (w 0x1aac40080c10fda 0x1ff426684cf02f6 0x1fd423e88051672 0x23c465d4555898e))) (q (q (w 0x1aac49988009423 0x284c65d87e89427 0x15562aa87f90a7e 0x15562aa89fb1185) (w 0x1cb44ad8d4b1555 0x1fd459c85af0ffa 0x11f4402808b0112 0x291223ec6ab1002)) (q (w 0x17fe3fc85ff0a7e 0x12ec2aa847d098e 0x17fa23ec6ab1002 0x155635588010976) (w 0x14dc2a2859b0ff9 0xdac49b84d7079e 0x12ec045808900a6 0x20042d7872d0dda)))) (q (q (q (w 0x121c34845ff8d56 0x5ec23e8447013e 0x155426785ff099a 0x1fa4035806900ce) (w 0x155422187e88aab 0x11845158ad88bff 0x131c267817b013a 0x151429f87fd0ff2)) (q (w 0x17fc25d84db09ae 0x11f449b836106d6 0x14c2aa87e9087e 0x11f635588011266) (w 0x136a2aac1230605 0xb3a2ffc5af11e2 0xd1a0f6c2d503da 0x14e452246ab8456))) (q (q (w 0xc7418f8cfe93f7 0x284e2eb85d30c22 0x237a515c3f50909 0x105c2c24a798636) (w 0xa7c0bd440d881a 0x175253dc0a715be 0x25aa56fc31d0aee 0x27e24b5c6cf126a)) (q (w 0x32f43a14ae18a92 0x2a42644c5cd16fb 0x2592548c08b0112 0x9b464a49658662) (w 0x32560ec89d8991f 0x32662eb814508a5 0x13ec27981c70a31 0x342623e85aa9957))))) (q (q (q (q (w 0x22da6aac2890551 0x11f45774d7192b6 0x364e46882769b23 0x124c46f871f1701) (w 0x365605085aa8e3f 0x1c7c3f68b0d004a 0xa241bf82dd0faa 0x11d428783db0b92)) (q (w 0x11f40458085009e 0x7c238fc7dd0636 0x17240d0850503aa 0x541ae84631566) (w 0x35f42358b0d06ee 0x214034805100a6 0x1b7425c4ab38112 0xc6c0b289671b2f))) (q (q (w 0xb7415849678926 0x1fb44b387d508f2 0x1c7c3f2842d1566 0x2742158c7e90fba) (w 0x1c7e18d849902c6 0x15843fa8507133d 0x1045e2496788fa 0x1874247860b08be)) (q (w 0x1f945a789d9085a 0x18fc3f6846d12ce 0x75c3cc807b0ad2 0x259e3ea831b136e) (w 0x17524e8c46d08c1 0x1acc18d87e912ce 0x16c439589350e66 0x24943ee49679002)))) (q (q (q (w 0x17d40b68a44924b 0xae467680bf0372 0x24942b085810512 0x9b431088ad0c9e) (w 0x259c0b2871f069a 0x23143728607136e 0x1cac39a8737126a 0x1d7c15888010b62)) (q (w 0x1f7418d879900f6 0xb740fc42b183ae 0x25dc46f81a50faa 0x160604480850512) (w 0x1fb40fa851d1619 0x25dc2c081a50fd2 0x19c404480850512 0x179c2cf451d8cfa))) (q (q (w 0xde22c0c08b0112 0x12d44ec471f86c6 0x16c439589350636 0x33824b3c7dd124b) (w 0x166c29b831b0a3a 0x1ff44b388010a16 0x1f7404580890562 0x147617d85aa8563)) (q (w 0xa244b3cab10b99 0x1f6429b89b78332 0x1f725e2c7dd0562 0x26de15887d9136e) (w 0x25a627e89690fe9 0x17dc3ea80c30c41 0xa5405e83830216 0x33b415e84e90526)))))))) (q (q (q (q (q (q (q (w 0x1ec3af867d1506 0xc6c3cc8087010a 0x121438f845e852b 0x276434887ed091e) (w 0x15dc14a87510c7e 0x12f40d789690aea 0x16f428487f50fca 0x16742f385bb09fa)) (q (w 0x26dc2a287fd0b36 0x1a4033806b178a 0xc6c2e7808b0112 0xa563ee82b10fb2) (w 0x139a158ca7b0b55 0xc6c25e81af0df6 0x25a62a386108df7 0x26de14c81750fc1))) (q (q (w 0x15143fe84fd15a9 0x256c2d888010b9a 0x17543a8874f0e5e 0x364452487e0978b) (w 0x300c2ea87570c0e 0x200414a82af0896 0x2a4c3ec4c039272 0x2b641ea850f06d6)) (q (w 0x22c04287e908ea 0xdfc3f287f5097a 0x1b4c5418c7d09ca 0x124c2ec875115d6) (w 0x24e44008c030fda 0xf565e287f5097a 0xc543f08d910529 0x1fa21eac3d51273)))) (q (q (q (w 0x13c14e8025161a 0x26dc68449c5938a 0x173c2c085011527 0xdfc6554ad9852a) (w 0x58c31086351886 0x10b424084b901d6 0x11f43cc807b0752 0x2f163fe844b055e)) (q (w 0x3043ea84770fd1 0x160c1a74c038fca 0x2f1460181650972 0x2b643fe85670ad2) (w 0x1cac36784930182 0x1cdc30387350dca 0x200414a83d50b5e 0x2b6623487e88b07))) (q (q (w 0x10b425c85d10691 0x2f6a2e8c16507aa 0x175a5e2c79900f6 0x30da5edc499063e) (w 0xc744a94c03892e 0x23c5ed8c03178a 0x1f6401f80f901ee 0x17443fe85810a02)) (q (w 0x24d415785cf02ca 0x1cd4372898d0e56 0xf542d787370c0e 0x1fb456c87e5052a) (w 0x1fa22e8c8010b06 0x17443ea895388da 0x1f522e8c5830fda 0x175c2478bcb1406))))) (q (q (q (q (w 0x181c39589351272 0x174414a85af0e6e 0x160e2c187ed1002 0x2ac16b8a770fb1) (w 0x21c04281050216 0x254c2d7872d1322 0x1746400829501b6 0x187249cc22b069d)) (q (w 0x14dc555495397b6 0x1ff42e7808b0112 0x160c3fa83d50ac2 0x1d7c4a9861095b3) (w 0x15dc2ba879900f6 0x283c395893507aa 0x1cb43768ad9120e 0x181c2e887d502ca))) (q (q (w 0x160c3fa85af0e6e 0x65c3ec45d19002 0x138c1c487e50a1a 0x187431a86111886) (w 0x1d7c0b281630c42 0x310a0cbc79900f6 0x17f431a86c71a36 0x138e3cc807b0c42)) (q (w 0x138c2fec31f1345 0x1b3c0cb84b9126a 0x160439986570e56 0x15dc2b087fd0b9e) (w 0xa5415783d50aea 0x1fd42d787350dca 0x1fb424988010b06 0x17f430e44e38ba2)))) (q (q (q (w 0x12041d482310d86 0x65c25c84e301d6 0x17443f684930182 0xa54157879900f6) (w 0x1ff42c085770aea 0x195c2e783d50ac2 0x1cac36789350e66 0x1fd42d787350dca)) (q (w 0x2b42060c8010b06 0x1b420cbc7f515ea 0x1f6422b81990cde 0x142c05580bd0712) (w 0x1724086810b0fca 0x21c042847915ea 0x1ff43f484e10896 0xb6c24983d50ac2))) (q (q (w 0x31e2043c2950182 0xe9c54944e388f2 0x30404387f50b03 0x65a043c5cf052a) (w 0xa542e787e90b02 0x65e22580c107aa 0x78c5f784d51479 0x1b8c32a86b10e2e)) (q (w 0x9d421684b90dc2 0xb3a2c0c03f02ca 0x39421f83410b7e 0xe841ae801315de) (w 0x1ac27e859f09e6 0x22c044806900ce 0x2ac517458388fa 0x1ab407c83b30ba3)))))) (q (q (q (q (q (w 0x1fd41c48afb0c72 0xfc2c087fd0b06 0x1ec3af87d9136e 0x112c14a85cf0f32) (w 0x21c3ea81650926 0x21e06081970fca 0x14dc0d2860309b1 0x28ec2cd81f9031a)) (q (w 0x12f41c487fd0a16 0xe9c16c87f50ac2 0xa540458089010a 0x65c3f280c107aa) (w 0x65c04387e8832f 0x1fb44e28d08810f 0x21e0608295010e 0x1d82060c0130049))) (q (q (w 0xa2446f41978026 0xf564aa82ba852b 0x1cb425e86ed09ad 0x175412a8b2c8b07) (w 0x247c3f646038aee 0x27ea337c0bd018e 0x2e043f646c3897e 0x13ec247837f0732)) (q (w 0x16e439586cf0bc6 0x1d8623e8087100a 0x20044a9c50309e9 0x1d8623e876112ab) (w 0x1d824a9c47d12a5 0x1d860d282b9061a 0xdfc1cc84550fd9 0x16e439586cf09f6)))) (q (q (q (w 0x1d842d289531002 0x13ea3b0c47d034a 0x69406387ed0732 0x16cc4aa495388fa) (w 0x254c3b086830e6e 0x16aa3b0c47d034a 0x254e23e83931252 0x254e4a9847d09f5)) (q (w 0x1d860d287610fba 0xeb430a819b09b5 0xeb603d875f0972 0xcac4868a0f11a5) (w 0x17d434683ad0292 0x9540dd864d0c9e 0x3cc07b80ad1406 0x181c69082d5017a))) (q (q (w 0x1bb44c8898d0dca 0x16e439687350e6e 0x1e6403d875f02ca 0x1f9415781a509c2) (w 0x6da0ddc0870ec2 0x5cc689832b9442 0x1cdc4c88607193a 0x24a41a885b30e5a)) (q (w 0xabc3cc875f0376 0xa643a687e08377 0x17d61868348875b 0x3dc05e83ad05aa) (w 0x1cdc4c8898d0c0e 0x5942dc872d0e6a 0x1f940dd803f034a 0x151457941bb8ec2))))) (q (q (q (q (w 0x10b41da86b10e2a 0x13d41bf84fd0ffa 0xfc0d2847d09f6 0x6ec40083a70fb2) (w 0x20020ddc7610fca 0xed42d9803f153e 0xdfc27a86b10e5e 0x10b40d2847d09f6)) (q (w 0x178a1d6c7610fca 0x59425c848f0bea 0xeb43708697100a 0x1d843f287fd085a) (w 0x5b426c43ad810e 0x2fc45745f58986 0x1e6403d875f0186 0xecc214836d13fe))) (q (q (w 0x1cd4359898d076a 0x6ac01f85b50e66 0x13f43ec8801034e 0x13d41bf83ad0a02) (w 0x1f940d2847d09f6 0x2fe0dd87dd0ec2 0x3082061c5e51521 0x2fc2da87330cae)) (q (w 0x20140618801007e 0x2b542e641ab810e 0x256c0d587d90a02 0x30c40085b90e5a) (w 0x12e20d5c087100a 0x1cd437281bb94b6 0x20142f681650b72 0x1ff42d6842d010e)))) (q (q (q (w 0x1a6450e43ad8356 0xfc13a81e10cae 0xfdc091894e83c3 0x70460a83a102f6) (w 0x14b427a84f306c6 0x14403580530a5e 0x10fa0bdc47d00d2 0x1ac1d0835d1496)) (q (w 0x5ec3f48ab309e6 0x1f6428283a70aae 0x1ff41d6880103c2 0x14402983a90356) (w 0x2fc043880508fa 0x1d0c33e82ba82f7 0xac424541ab8512 0x19c0358aff0d22))) (q (q (w 0xf741b8847d00d2 0x140c23a808b010a 0x110a0f0c17b0fca 0x14bc27a8c15196e) (w 0xf6c1b8855703c2 0x140c061847507ba 0x214034805100a6 0x21c402847d0116)) (q (w 0x33da061c17b0fca 0xa1c49487dd0cde 0x5ec3f280bf11b2 0x111a0f0c0c31002) (w 0x7840098371004a 0x5ec3f280eb009e 0x23143378a1883c3 0x2fc3ee85b90e56))))))) (q (q (q (q (q (q (w 0x30c400817b0fca 0x14dc27f859a817f 0x22456584d90ffa 0x24cc0cc84bf0116) (w 0x2fc4a981c70fb2 0x30c40081e10ff2 0x22e3f4817b0fca 0x75405fc1830b55)) (q (w 0x30e045847d00d2 0x1fa422181970049 0x14c0fa8d6d0a1e 0x14e0448085009e) (w 0x232a061c2d90185 0x1ec3af817b993a 0x1be44c881978f32 0x1fb41b6838909d2))) (q (q (w 0x171c2878a290fca 0x14c0d280c30b8a 0x2a540cd81930fb2 0x135c4b8818d01d6) (w 0x22c3fa84bd0a8a 0x201421681ba80a7 0x16bc39a86e5010e 0x2edc33b87ec8187)) (q (w 0x30c3f2836b0fd2 0x12f42a284d702ca 0x22c3fa80531002 0x2240428ac480a7) (w 0x17b40cc87d91186 0x25c40c6857f00a6 0x12f42a284d706d6 0x9da029c08b0fea)))) (q (q (q (w 0xd3c469824b0cd2 0x92c13b40858692 0x1a42044c349069e 0x30e034806700d6) (w 0x20046118af50fc9 0x123c36987ed1306 0xd4453d848718ba 0x22434b8671032e)) (q (w 0x64c06188d30cd2 0x1d7c2d581990336 0x1fa40b2847d00f6 0x201404580530ffa) (w 0xe3466140c3810e 0x6ee4d484d8832f 0x178c348848305fd 0xa9c69087e1050e))) (q (q (w 0x13c035830b121a 0x14b4034806700a2 0x14fc4c886070ff2 0x291439687370a6e) (w 0x6ec2f288010b5e 0x11f402987fd0186 0x1fd425e8087100a 0x22dc3fe404f8116)) (q (w 0x16bc40080518bca 0x1d143998087100a 0x2c2a029c04f11c2 0x26a43fe40678a8a) (w 0x30fc02740698a8a 0x290a027c05300d2 0x6fc1664053861e 0x200403489f880d7))))) (q (q (q (q (w 0x30e4fc88008117 0x85c29741bb95aa 0x78631780ae837f 0x13c03d875f0d1d) (w 0x16e439689910a96 0x1044e342b19002 0x234c335860d0112 0x13c03d875f0c32)) (q (w 0x181c39986b30a96 0x1f9426a85b90e6e 0xac40cc87d90a1a 0x1ff40dd80c31002) (w 0x30e23b844280f7 0x22c03d857f0bd9 0x2fa449d890c80f7 0x1794556408b8332))) (q (q (w 0x1a403d8087100a 0x6ee1868cdc80d3 0x13c3ea84790fd1 0x2ac3bf42b180f6) (w 0xe9e221828906a3 0xac43f48baf0fba 0x1a403d804f0faa 0x11f665e87d8875b)) (q (w 0x21c40280510759 0x12f465c405180f6 0xb742e485050fea 0xac4034804f0faa) (w 0x1d0c575807b0fd2 0x1443a1847d00a2 0x33e4380404f80d2 0x1a63b58a6c80a3)))) (q (q (q (w 0x26f203dc18303a1 0x440124087892e 0xa6419882cc8563 0x11f61908b92875b) (w 0x2662337c00d17e9 0x2c40544677809e 0x20c40e388928d1b 0x3c00687728d1f)) (q (w 0x35223afc04f0016 0x27843af47618146 0x2c00786ca8ed7 0x328a3ccc04f001a) (w 0x28c65247d5898e 0x1c7e210871e8fb3 0xdba3eec2611829 0x133c6c3435586aa))) (q (q (w 0x1f962658b7a8fc3 0x2f523f4c4c51481 0xd843c547ed8f0a 0x1fd60188bc88f17) (w 0x3332000c5cf0001 0x7c0ca47f98066 0x13c095805a8ffb 0x1e4e14e87929003)) (q (w 0x2d7a2a0c541149d 0x14e465a48058a36 0xe401b82d4915f 0x2e3c006800b1ae6) (w 0x19ba461c04f0956 0x338c413466f809e 0x10041bd492990fe 0x17724a7c3d907b6)))))) (q (q (q (q (q (w 0xcdc2ef49538952 0xc140c081d292ab 0x4c4185499985b2 0x26de0e182cc9353) (w 0x2da4e2c3090909 0xbf24e3c41b07f6 0x12f426b49e18422 0x13c005877a93f7)) (q (w 0x28a61878a029443 0x2152517c0a30249 0x6644104a3b8a8a 0x214403388349483) (w 0x1fa2521c8551042 0xfd41d04a458712 0x293e25f8ab49497 0x2da252dc56b0df5))) (q (q (w 0x26823a5c5cd0e96 0x29ee1c48a6d8ad6 0xa0247ec3df11f9 0x106c1d84a91845e) (w 0x344c0b88c569527 0x2e4c174853b0c22 0x256c14885cd18ea 0x1cac462872d0d0e)) (q (w 0xd1a54fc7370c0e 0xe5422f4aad84e6 0x28be0a88a2e9567 0xb5255ac01301c9) (w 0x141427a4ac581be 0x541f8821a95a3 0x10841b183f687e3 0x16a40ac8c4687ef)))) (q (q (q (w 0x2cfc56d845695ab 0x1d4c5464ad98712 0x98c10c4a8d91d2 0x14c42ef8adb899e) (w 0x2b2257ac04f16ee 0x2b6c2984b5f861e 0x3c3604adb8a5a 0x2dee027800d0016)) (q (w 0x2cb25c7c31b0bb1 0xed25dbc5d9150a 0x2d5a5e2c3870852 0x2740714b5782b6) (w 0x13c00788da9793 0x132426586c891b7 0x2fd66928a4897ab 0x227a54fca9f0b61))) (q (q (w 0x10142234c158636 0x12942538b06986f 0x3c3234b07809e 0xb5c5e34647809e) (w 0x315e11e81a0988f 0x13e252fc4bf14bd 0x2c007800d0076 0x13e262ec04f0cde)) (q (w 0x329627f8ca3872e 0x16a655c19b054d 0x13c024405b809e 0x11e02780468093) (w 0x3a5aac04f16a9 0x13c005400f809e 0x36027800c8017 0x4b25bbc04f16ed))))) (q (q (q (q (w 0x13c5bc412d809e 0x304e0278c1296f3 0x1dea608c04f1821 0x2c4061404f809e) (w 0x133426786c88ef7 0x82c17e4cb58a5a 0x2c8e3438b22996f 0x69e14981a719d9)) (q (w 0x12fc503853f0a49 0xb5416b87a88527 0x333619883ad0bc6 0x32671c1cd0685) (w 0xc3c54f4cf78426 0x31ce13a8c72953f 0x18062b58601146d 0x28f267cc3370bc5))) (q (q (w 0x142458e48d791ae 0xb642e44d0988ea 0x352628784751a37 0x11a6b6c46b08bd) (w 0x9326c3c2db05b2 0xd242e6822b11a6 0x1a5c3a18751068e 0x46c1f6805a8457)) (q (w 0x16a126c487090a 0x2c346be8131080a 0x16542c782429b23 0xa142a882429b33) (w 0x16c09383f31b32 0xb42093c07700ea 0x15cc67f4d9b838e 0x60c0be81f499ff)))) (q (q (q (w 0x367e13e859a9b3b 0x36860e783370599 0x13e220ec41d0741 0x132401b4da38a0e) (w 0x281c4314da58996 0x7dc11b82829b4f 0x182c0214da983f2 0x1d7c27584668087)) (q (w 0x3439244eb98ba 0xea6d5c00f0016 0x36b61ce839f0016 0xa026d7c3f50a59) (w 0x8ee2cf85970476 0x1b9a6d8c0df08cd 0x16726d9c00b001e 0xe7427d4db584be))) (q (q (w 0x36e626584fa9b6f 0x2b146d28db7006d 0xe7401d4db785aa 0x36606c82d29b77) (w 0x228a6dec5071945 0x10fa451c5070726 0x3a07ec44701fa 0x17ba6dfc3370672)) (q (w 0x70c16a4dc18326 0x59445b80889b87 0x2ace2348ab29b8b 0x1734345c68b05d5) (w 0x2c0e78ac49b8f 0x11743f24ac5853a 0x36de0e782d51b6e 0x16a414d8dbb09f5)))))))))) (q (q (q (q (w 0x12a456281cf1b6e 0x8cc10d4db78956 0x55414c830516ae 0x2b2c29c8cb28467) (w 0x3726254866e9967 0x35ea6e5c0d70151 0x12ac6e44d7b89fe 0x368e1cc8da29b93)) (q (w 0x22da620c1651881 0x48424349f393e6 0x111c05588ee9b9b 0x334c57f848a9b9f) (w 0x1b4433d80689ba3 0x36ce0068db280d3 0x374e0a880a301d1 0x375602d83ed16ed))) (q (q (w 0x15842ad87d50d95 0x15645954d599ab2 0x375e4498899113a 0x211440d82951101) (w 0x376633d872d0b5e 0x37642f8c7c90be1 0x12942ee4ddb820a 0x147a6efc5ed1bbb)) (q (w 0x2c6c41f4de18512 0x378e41b88431082 0x24dc2ee850f024d 0x12142d583e502fe) (w 0x334c17c82ef0236 0x12946ef829f0022 0x21c46418872824f 0x12fc2ff417f90ee)))) (q (q (w 0x379644b889d1bbf 0x1f84242848f02fd 0x379e3e484de82ff 0x49c1b5830902fd) (w 0x226463f88a082ff 0x238449a87330b5e 0x37946f38de98dd6 0x132c0e0818b031a)) (w 0x6f2c5110a32 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11275329595),(1,28253241364),(4,15089733908562725355524),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,1080970574069645424),(12,106663500726277),(16,23891640325),(17,106663500726409),(18,85772108734610),(19,1400997),(20,116561655931074),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,213310087954441),(35,11275534473),(36,13423018121),(37,13423149193),(38,224853080801284),(39,927837191354376338),(40,1616822506151526422),(41,170428262178838),(45,13691617436),(50,14942214005766452543494),(51,62129319632937),(52,125731753619659495500464153),(53,7010591510958326489251),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,16107577515),(61,819753550150434983),(66,96718197838023220900528132),(67,210015244574799),(68,11807285363036437938208),(69,59378191786025),(87,151734215417874),(91,131955422773452),(92,116558702747794),(93,116558702772373),(95,15167971491),(96,107212853936277),(97,117111478493332),(102,10256632915856673923090),(103,10256777031044749778965),(104,10256777044239291965458),(108,7010591510957521100953),(113,819742003801809042),(114,963857191877664914),(115,1004420376862851223),(116,963870386419851410),(122,209465488687166),(126,117111142949015),(147,5172608730578042539448372448157859),(150,8670987632625430446243),(167,14966595740),(176,479136349876861461947115259306474276438020),(179,10805821596),(180,10805821592),(185,20669849635),(186,17047027771),(187,127243058301481241373081635),(189,762591013099284505337983451140),(191,39881627099160192799297213100451127459),(199,169327542427668),(200,1860056472676450383),(202,19948788823298508457033732),(203,12618036865013010325529),(207,11275640994),(208,11544076450),(209,11544101029),(211,1396185707164540963),(213,209460656390166),(219,10846928735012546469922),(220,10847144907794660253730),(221,105010944639017),(223,1062978719843836067),(232,819750800968704162),(233,1035923583082487970),(234,1035927981531652258),(236,210564999995433),(237,8053252101),(240,219903936339986),(246,8597038522895112151190),(274,1342130966160039973),(275,14020939660391073857581),(277,15495837013154633662468),(280,1513271052884099144),(281,579423343010606505986220114079),(282,129207784521901),(285,9445818460806795608232),(294,1058467972921122988),(295,1342104577746755623),(311,2555776747748960717202868393869318),(315,11216124826914795126824),(320,97318457409704),(321,131953275027628),(322,131953275027624),(329,7382851626),(330,1396163717401862169),(344,89620667891861),(345,2924657),(387,1548474),(388,14228742341),(401,118479416146543790858043398),(402,210015244214303),(405,1338772745269375909803418336673796),(414,139650796044470),(415,1121514519010992287),(418,31133049957880832020783129),(424,10000105522),(426,178125917454405),(429,129660910084843282132140099),(434,8707921675161540608199),(439,178125716103234),(443,112163609419970),(444,1035941177416278210),(445,116561924366530),(446,116561924391109),(448,118761551593493),(455,534854781291855223646099546248),(464,963883583378350274),(465,1035945575865450695),(466,574473699433001613256558190728),(467,118761550872631),(470,1148520721666203814),(472,114912791191752),(484,8892393612350565425328),(490,16624574878776999966588936),(504,7637866384454172639403),(507,119860459299015),(518,1657386792527847503),(524,126941269766614630185648198),(526,963885232645791938),(535,127558852403363),(538,114912791199944),(539,1035941177416278213),(542,1801487135518769170),(551,130307363242181),(568,1040449724912705686),(574,1396185707433091110),(602,8120950846),(625,9187564043225441697945),(629,69823657405500743140753558),(654,124257364697243),(655,4464575970687882510377),(656,74961259701105538850275352),(658,14056914439506498437162),(672,23891632173),(680,16108069098),(681,3121521),(682,8080520683831013228691),(704,508958439838654489),(705,207265190436932),(723,1477224113386340420),(744,14294753301),(757,2924887),(759,14351864145614343290884),(760,27986362602),(761,973113960601574097728225460228),(762,195720317820963),(763,14647012050793696116740),(764,19948530510336330769154052),(765,220455034290180),(766,210015244443679),(767,66527030706212),(768,572015983461122086),(769,1720571878760570927),(770,2302073),(771,3547457),(772,227055728476210),(775,3252489),(776,213308208709636),(777,7707630119709252552409589915631620),(778,217706255220740),(779,124825206806384765433315395),(780,222654057545732),(781,1878035133433790490),(782,14351918195407746891782),(783,3416427),(784,14610172612439680614406),(785,1582161660512826952449269436645382),(786,1837515932537733138),(787,210015244394575),(789,3219733),(790,3252501),(792,3186967),(794,3252503),(795,3187055),(798,3449113),(799,210015244443703),(800,3547417),(801,3186971),(802,3219739),(803,9150512897751291936888),(805,486442641329258546),(807,3252519),(810,3449129),(811,3481897),(813,3547433),(814,3186987),(815,3219755),(817,26105569303),(823,113261375971486),(824,3449141),(827,113262516822174),(828,2547993),(830,3449143),(833,3547447),(834,3383611),(835,3416379),(837,1715905546848452634),(838,7859114700806605160595),(839,9150409311109021220904),(840,119860593279134),(846,25703202848),(847,229254751731762),(848,231453774987314),(849,3514711),(851,3252549),(853,175929175818285),(856,3449161),(857,3481929),(858,3514697),(860,3187019),(861,3219787),(862,3318091),(864,873800593164091450),(865,66528037658660),(868,873790697559441448),(869,1035934577795940454),(870,927837191354384408),(871,3383639),(873,3449175),(874,1544791303614152742),(875,900826588974825544),(877,1053948976305422442),(882,3514721),(883,1144020968852832382),(886,3416421),(887,231460418977890),(888,1121523864993988761),(891,3023207),(893,572017632728244265),(894,4685936919366223913033),(897,74961407666922430446207123),(898,3481963),(899,210562785607712),(900,140204377506014),(902,1116999371088609400),(907,3481969),(908,1062978720179642575),(911,126457461932231),(912,873798394140835894),(913,116561252991122),(914,963876983758012502),(915,127558852731075),(916,195719982325801),(919,3449209),(920,20871364656),(924,508963386701570089),(925,8670987648569087393987),(927,210015244632151),(928,175925820317744),(933,69826236891195),(934,20670013481),(941,1121523314298650777),(942,1121523315104096440),(943,1040455772562374814),(944,117658147291287),(945,8670956121723435049160),(947,1080993118353457354),(949,8560329705973458780318),(951,1032550203062307902870994173993),(953,1040455771756970130),(955,923340188796805266),(957,117111478493331),(959,7248166932),(961,7583785001),(963,74962256293718162717081766),(965,1080993117480984771),(967,1062978719843754157),(969,968378385838825619),(971,999919528095285400),(972,1035941175671111782),(973,1080993118420090992),(974,981884784526155799),(976,127558852591811),(978,1004420376862843026),(980,1004420374849577106),(982,15772180658),(984,9482711950605160300746),(986,9371950409822120460434),(988,1144036915261587631),(990,108208232837426736717086790),(992,12101573059248231096345),(994,1720444882952609847),(996,16108044397),(998,195720318378052),(1000,107603031895715890569510980),(1002,127008827916394),(1004,100065961246871),(1006,102266125508775),(1008,1062978718233223331),(1010,127006881996963),(1012,1612358492768493638),(1014,8485961683952426385438),(1016,23623090193),(1018,2089281327771039405301756061679620),(1020,2089303612203088261587729672962052),(1022,2435154885656556208134),(1024,112161730027669),(1026,195728505659460),(1105,8523301092793580413097),(1106,972895730301067417),(1107,129758144274627),(1108,66527030820914),(1109,3121509),(1110,14462598659850004201478),(1111,572019282264227881),(1112,2089281327771555914135819929124868),(1113,8338914723447854104771),(1114,1040453574143418569),(1115,3113073),(1116,1720444884026351671),(1117,140202431078602),(1118,140203504918735),(1119,34156213174254881469030473),(1120,66527366266918),(1121,631416825583015253458940182582),(1122,3383607),(1123,3088695),(1124,3113005),(1125,19948899490252151832231940),(1126,1062978719374139562),(1127,1612350796187099174),(1128,167678476156932),(1129,216056987779076),(1130,23575750781114927538028548),(1131,62129655324720),(1132,15772475570),(1133,7600842277073078861864),(1134,11437445230550093021225),(1135,11437373172956055093273),(1136,3481957),(1137,122060489056403),(1138,139653412798563),(1139,140202162479263),(1140,3481959),(1141,2941239),(1142,2089303614319446410256819423412228),(1143,8120582164),(1144,3088741),(1145,999919526484598963),(1146,130306826412186),(1147,9150548947991606624403),(1148,140204444623070),(1149,7382851658),(1150,199025228628075),(1151,1630365194897940522),(1152,129206173786275),(1153,210560637919257),(1154,1121518367436087446),(1155,195720318345252),(1156,3383655),(1157,66527030706217),(1158,20670013476),(1159,262457192598933338478252089362),(1160,129208187412678),(1161,8120655913),(1162,968391031363518614),(1163,1044962120432017571),(1164,108211478892380371997573199),(1165,3473529),(1166,229254751617060),(1167,1040449725718405270),(1168,20669939717),(1169,20670013445),(1170,8523817015),(1171,1153058408100200601),(1172,8855401018066731712562),(1173,195719982514212),(1174,207264854605860),(1175,66527366250532),(1176,13208364209366475857993),(1177,2924665),(1178,3383679),(1179,124808261599429),(1180,175929175679008),(1181,2924853),(1182,169881123717156),(1183,118761684787223),(1184,8120623109),(1185,3137657),(1186,3407993),(1187,1720444884228071511),(1188,209465488818238),(1189,8120623140),(1190,125736255201705019729961010),(1191,70125667485961969869537416),(1192,2548021),(1193,140754602877135),(1194,140754602614959),(1195,1153058408234655928),(1196,1121523864994226360),(1197,3416445),(1198,3121529),(1199,13208364209366475923529),(1200,1058467972921286810),(1201,1058466323385409690),(1202,1148520721666203798),(1203,7248166948),(1204,1747458785141719044),(1205,1860056470931521615),(1206,69827109306430),(1207,118478235595455469220659206),(1208,195720653889572),(1209,15704367109),(1210,1261042532360593416),(1211,170428463505446),(1212,170432825581606),(1213,2523141),(1214,2147688453),(1215,210015244378174),(1216,204805),(1217,3448953),(1218,2629753),(1219,2629943),(1220,3088705),(1221,1153058409979510985),(1222,3514649),(1223,69827109437534),(1224,3416373),(1225,1720568580225490976),(1226,2629941),(1227,1153058409979633880),(1228,41376886793488085464959554867162308762),(1229,1477228511835529224),(1230,3137889),(1231,1044962122311327945),(1232,495455339551440964),(1233,210015244443710),(1234,1148521271623344282),(1235,1044962122311065769),(1236,12684984469),(1237,196819494158374),(1238,1612349146651091017),(1239,1612358493171146822),(1240,7584104516),(1241,25568886804),(1242,23891599365),(1243,7010591510958326538409),(1244,4685968444561870536740),(1245,3137893),(1246,1720444883556876367),(1247,8080529691030267969683),(1248,153933305774088),(1249,1585407269318295584),(1250,122060489261253),(1251,16107839691),(1252,23892639749),(1253,8707921653169563066538),(1254,828762946816958503),(1255,1585329197550215200),(1256,999917329071677590),(1257,13208364211565834723401),(1258,1157564758922961065),(1259,1720444882482847799),(1260,210015244501047),(1261,188421),(1262,23958159380),(1263,1085494518957547686),(1264,7010609527555859275939),(1265,999917328803635350),(1266,1144051209113419862),(1267,7859159740101682217107),(1268,1720477324451766366),(1269,1044962122311327951),(1270,1044962122311000227),(1271,70126220762173494508462216),(1272,59380205051945),(1273,991345),(1274,12618036868861838114889),(1275,3088492),(1276,991340),(1277,195720318345284),(1278,1040455772227027113),(1279,153933305790472),(1280,122060220710935),(1281,21475344409),(1282,193520355377177),(1283,3113067),(1284,170428463505430),(1285,170430141227039),(1286,11437373169107428753433),(1287,175924880646176),(1288,1697981868585689196),(1289,945824577356829888828374302724),(1290,12617964804669589348377),(1291,127248002844069268709367830),(1292,170427993604118),(1293,1441321209710395437),(1294,21475229721),(1295,14499438098204019703812),(1296,113261375897751),(1297,824256599484973119),(1298,66528037658692),(1299,4685968424769788723238),(1300,175925820317721),(1301,129207516225731),(1302,13208332681418425950249),(1303,102265051635863),(1304,11437373171306787651609),(1305,117571246064808974679588868),(1306,1477228511432826888),(1307,1612358492768493606),(1308,13208332681419566948390),(1309,131953878474810),(1310,1657386792527667248),(1311,1657386792662171721),(1312,102265856147493),(1313,8855473085561676562490),(1314,13208440772759500021833),(1315,2924651),(1316,175930383753241),(1317,71032472540147332377280711),(1318,8634076146023695745218),(1319,23891632196),(1320,1585329197550215193),(1321,4464575988282216226838),(1322,1040455772025577635),(1323,1585318751249883161),(1324,9187302805307043135638),(1325,572015983460802601),(1326,120410080764051),(1327,23891632164),(1328,1720444884228071518),(1329,130306155331784),(1330,1396185707433091094),(1331,11946729635),(1332,1657386792662171689),(1333,1022436976006627531),(1334,4685959442312766996548),(1335,1040435979809480854),(1336,124808798503109),(1337,1333127614860410888),(1338,195719982514217),(1339,20669866004),(1340,11437553330685045260313),(1341,38387379751426188376612932),(1342,3615985224646304251954),(1343,128658297348243),(1344,129758144553162),(1345,3449191),(1346,3137895),(1347,3137847),(1348,13208364209366475661353),(1349,195728975347780),(1350,1616862092798517335),(1351,197370860912727),(1352,97318457401512),(1353,14027415752),(1354,195720318345257),(1355,128658296758419),(1356,118761551200325),(1357,118761550553109),(1358,20669980708),(1359,4464621005034888495108),(1360,20669939753),(1361,208924256845950),(1362,1144051210657792216),(1363,3121505),(1364,572023680713678942),(1365,9372063014659030646960),(1366,175929444253741),(1367,1616854396015837264),(1368,25568886820),(1369,999917329072120009),(1370,963877533245440151),(1371,22065442025292237247660036),(1372,2892119),(1373,1540340484101881943),(1374,20670750770),(1375,195720653848644),(1376,71335294326897291684176051),(1377,13135054675108634132578),(1378,69823399110542519071654035),(1379,572023680311025758),(1380,421967250557172199599835663569578553819140),(1381,195720653922345),(1382,210015244632123),(1383,12101573075742046625860),(1384,1121523315976249510),(1385,1044962122310951075),(1386,1022439721631121555),(1387,1017915782582255762),(1388,34156102471267492534231062),(1389,8707921659766834151596),(1390,837767947586076827),(1391,210015244574767),(1392,8121098285),(1393,71032767638504118662086810),(1394,202317723713616),(1395,9187523502580377649304),(1396,3800470670434248237076),(1397,3449189),(1398,175929444081689),(1399,15168135351),(1400,195720653889604),(1401,1657386792527724585),(1402,5192928280801351725911869157114012),(1403,9408681751339450286230),(1404,17114579007),(1405,562167573737144375381204210022444532023300),(1406,981904030073552968),(1407,128656686538949),(1408,59380540522537),(1409,15705358435),(1410,999917328065355935),(1411,9408956492909703970936),(1412,1153061706769293471),(1413,59380540563497),(1414,136903627808916),(1415,12483739699),(1416,9445818460806795616425),(1417,140754602647727),(1418,1396148323769270310),(1419,170428262178854),(1420,1153058407294771353),(1421,1657386792460804169),(1422,1148554810352271576),(1423,1144036913717919918),(1424,596758434119163686108693807280),(1425,1878070867561734170),(1426,8523251547150365376681),(1427,13135541006138928824324),(1428,11252865191024542220294),(1429,7584202800),(1430,196819964190758),(1431,6789163017631221293095),(1432,140202431144126),(1433,972895730502492310),(1434,8670825501939333480611),(1435,1720444883825385566),(1436,8523751527),(1437,855787295844130979),(1438,14228349077),(1439,13208377722364716834889),(1440,12617996332614753345561),(1441,1396146124410462255),(1442,2656641931275300634628),(1443,62129789829200),(1444,3468379737511575207961),(1445,25502294123),(1446,21475319839),(1447,210015244181535),(1448,14094708658021262049327),(1449,1067481766225600674),(1450,132507057873052),(1451,1004406083547447455),(1452,129207516225743),(1453,13758865564),(1454,8523251548799699968169),(1455,421967250557172199599724983105136296509444),(1456,1603421121025130564),(1457,1004404981955256466),(1458,109411956125732189210689610),(1459,139653681234029),(1460,210015244501051),(1461,1035950524204638402),(1462,111230030598389572188110872),(1463,972895730032459922),(1464,1085494518957547718),(1465,8670879544034813395106),(1466,8670987650768714547362),(1467,1085496717980811420),(1468,8892389113697800577180),(1469,927843789497942074),(1470,25569361961),(1471,128655075156022),(1472,12617996332615760011289),(1473,991339),(1474,1053948976305422457),(1475,1117021363468779666),(1476,94909310753702694783172634),(1477,34155142983842989260980228),(1478,8375794705192021311634),(1479,1720444884026638391),(1480,1062978718233125037),(1481,1396149973305188390),(1482,139652608213087),(1483,69825297080361),(1484,15436775523),(1485,38387010757986372278476850),(1486,3456766605433942619773933980811573315894378502),(1487,25234964698),(1488,229254751731771),(1489,129758144512043),(1490,1153058409308397769),(1491,1144014369366466619),(1492,60450460368278315520409607),(1493,855784546460033047),(1494,2892057),(1495,1153058408100192409),(1496,1153058409979633848),(1497,1022421581367271574),(1498,314460346356524564949032288260),(1499,4685968447312394436646),(1500,135122833838874642),(1501,14295793685),(1502,175929444253737),(1503,3137857),(1504,69824827342873),(1505,1080992566852010065),(1506,1477237307928551432),(1507,7932955736791659724953),(1508,819742003801809045),(1509,999917878961954969),(1510,999917329071923353),(1511,15385557452097843511332),(1512,1261048030589820950),(1513,15385557452097843511337),(1514,1040456319767822376),(1515,1153058409375523029),(1516,13577375657532561645641),(1517,25636626463),(1518,1121514519010205719),(1519,69822948122649),(1520,196266181296148),(1521,20871340073),(1522,128657827389637),(1523,900812292034797608),(1524,195720318058537),(1525,207265190150185),(1526,2576140873485201243589405810147332),(1527,12101424440460393652249),(1528,11031504262140027600902),(1529,2629947),(1530,69826236604441),(1531,17113538623),(1532,129758144077987),(1533,21542354964),(1534,75264192528649149941842056),(1535,1153058409308299417),(1536,1153058409308414153),(1537,1585336893124976672),(1538,10403119253),(1539,1333126515751460900),(1540,14899961883),(1541,11585555197807559139378),(1542,19864559633),(1543,9150638972699784650863),(1544,69823399079013472785457310),(1545,571994494771393794046346641558),(1546,1144046254264148023),(1547,1085494518957662409),(1548,1477290084553793604),(1549,855785096552505507),(1550,1121518367435841689),(1551,1062978718300438725),(1552,162730472685576),(1553,1540282755446284355),(1554,19864559623),(1555,1540282755445907475),(1556,9408897926320587399322),(1557,762591013652718348898370895876),(1558,1040455772025577647),(1559,9187478464378637303832),(1560,127558852436134),(1561,1121515618521759768),(1562,14698496159),(1563,130306423758996),(1564,9150620958301275152491),(1565,151734953639957),(1566,1540282755445858323),(1567,2924652),(1568,1623493640614551035908),(1569,846835010684043062270151082008),(1570,120410080477333),(1571,7932955736241568293017),(1572,8523595835),(1573,12101392913613734617113),(1574,15772041379),(1575,15772082339),(1576,93696436884974090131488793),(1577,238052790722585),(1578,210565000028185),(1579,12684927138),(1580,15168102547),(1581,218254668898322),(1582,1044962120968814750),(1583,9187478468235586347160),(1584,8228234256256012091538),(1585,72544109439017634902868104),(1586,115158154280077014451281970),(1587,1540282755446251587),(1588,29058646041),(1589,25568985113),(1590,12101528030949210136644),(1591,13624737989),(1592,767592345487607791976542822441),(1593,1441214007326613529),(1594,25502294061),(1595,13577312604387119833129),(1596,1121528813870317752),(1597,15237506057474258165830),(1598,108211478923908318638039113),(1599,1720444884228071486),(1600,1607854893543809118),(1601,572019282264440900),(1602,14094366441079263076446),(1603,15532653962653610991689),(1604,884777),(1605,231454781825065),(1606,180333329285137),(1607,34155032316881648364863492),(1608,69521462848593782441025686),(1609,118780171884423603854295044),(1610,69825297047593),(1611,70125667436420724566597785),(1612,115465033918152339079446559),(1613,127242135901217813786836996),(1614,20669734931),(1615,9187518980837935972488),(1616,1540278906216013846),(1617,1044962121036144806),(1618,1085494517682479270),(1619,3473516),(1620,7248560196),(1621,20669939757),(1622,20670341156),(1623,28253716516),(1624,3023205),(1625,62129789820969),(1626,8707921659765290319912),(1627,7010609527555859259555),(1628,1603400228894769250),(1629,1603406276410908780),(1630,28253716521),(1631,855786745484386458),(1632,9371630605862884007959),(1633,12617964803020321906713),(1634,209464213651524),(1635,1035945575865442501),(1636,14497259541),(1637,120410080764061),(1638,631414104466799863026458869906),(1639,31133455808773400576704534),(1640,15906717853),(1641,14698537114),(1642,1080970574069645421),(1643,1121515067961442473),(1644,75264229494198190269325506),(1645,873790697559441445),(1646,62129655234601),(1647,1441214007125401641),(1648,3440748),(1649,76775312801574203954585758),(1650,1153058408301404313),(1651,8120680480),(1652,1004406083547381919),(1653,66527702040617),(1654,1396185707164614694),(1655,1062978719843836079),(1656,210015244656719),(1657,65592158773412114627485842),(1658,140202431037599),(1659,1058459173606678686),(1660,140202632208559),(1661,181424653688901),(1662,14094708658021262049311),(1663,117572721930475793989894150),(1664,69823804902878945012416674),(1665,1585314902892421152),(1666,1121523315305283753),(1667,175925820317728),(1668,1148554810352115913),(1669,1058470170803527855),(1670,13208364209366475989071),(1671,8670825501388973662362),(1672,1044962120431952041),(1673,21475221543),(1674,1657386792661884969),(1675,1148554810352263384),(1676,17181958207),(1677,1121523865061089449),(1678,569509848800016688719550759062),(1679,14457038087290613236432695419927052292),(1680,21476401177),(1681,3121473),(1682,2629740),(1683,69520023853916902279889046),(1684,140202632241335),(1685,131954214576300),(1686,210015244001311),(1687,140202431078590),(1688,1062978719844098255),(1689,314460346356466018153876471812),(1690,23575750781116576805470212),(1691,8560118005452407636007),(1692,21476286526),(1693,195717969240100),(1694,1720444883825385534),(1695,8855310942778535436391),(1696,1720444883556819023),(1697,59380540596265),(1698,69521425950597087592202390),(1699,1085494518957400233),(1700,1121513418693992617),(1701,3113197),(1702,1062978720179380399),(1703,66527634931753),(1704,8121049129),(1705,10330568524683647590420),(1706,20669980692),(1707,1148524568480202803),(1708,7158066364011812626543),(1709,792340264022324392747600429097),(1710,129208120033446),(1711,9187446939738250166418),(1712,981897982089142466),(1713,64382716206256697879199880),(1714,959377234703122578),(1715,130305551278274),(1716,103914050592914),(1717,616564567499791583493427069064),(1718,1121518367436087494),(1719,20670423139),(1720,3416177),(1721,927841590474686518),(1722,1044962122311000233),(1723,1085494518957334697),(1724,28253388836),(1725,8892371093253722284185),(1726,136903627808964),(1727,122060488827027),(1728,120410952949907),(1729,140202632241327),(1730,873801144262352950),(1731,136901614297225),(1732,29058646064),(1733,1153058409375260841),(1734,1153058409979240617),(1735,1603450796698271764),(1736,9187546020030839234732),(1737,33851730937318615227170820),(1738,15167824019),(1739,226505704210464),(1740,77682376290325531360313508),(1741,8523224525002509721750),(1742,8560095491302897246344),(1743,8892393620597372215465),(1744,9408879910273146044591),(1745,1040449724912836774),(1746,127008827957394),(1747,208922914390088),(1748,72544109294885952004866184),(1749,963883581633183830),(1750,8523364145386782736542),(1751,1062978719844098243),(1752,999917328065290387),(1753,1144027566728003710),(1754,9445818463005819003055),(1755,77077544400615590856155311),(1756,127006881923235),(1757,1040449724778561682),(1758,1040445326866325670),(1759,1148531167764930743),(1760,14351864147263610732548),(1761,7010587004609718722710),(1762,14020966815028738326553),(1763,486422848576307226),(1764,1148540514955804839),(1765,7932901677101443350675),(1766,122060489056415),(1767,117111142686770),(1768,128657558904986),(1769,117659959255191),(1770,8892389113699948134556),(1771,9150666053128802992176),(1772,15348808079693894058046),(1773,337599989572063205267563573150440506851390),(1774,140754602909903),(1775,66527634685988),(1776,544992183921860649),(1777,111230030895670034722897974),(1778,345768095727900542512943570801374639194174),(1780,13172119319289118203966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227489,get4 s2227489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x175c6f3c9bb09ad 0x227c44b84bf1bd7 0x37be26585aa9bdb 0x1c5c2d78c0f0b0d) (w 0x175c3a887530e5e 0x90c1348de916c2 0x6346f484de981f 0x1f24247830d181e)) (q (w 0xc3424787c91bda 0x12146f2837500b6 0xa7c186836b0fc2 0xbbc08d82f9024e) (w 0x2202607c17f19a6 0x1f245084de58926 0x7a46eb818b0b5e 0x144c0ce824304d2))) (q (q (w 0xf3c1f9829f1bde 0xf941bb811b00b6 0xbe41778c0f002a 0x21da0f4c17f19a6) (w 0xa7c2d54a11990a 0x22441c48864981f 0x1dc14282429baf 0x227c249887e9bd3)) (q (w 0x37c6249887a9bdb 0x299c6f44df39672 0xddc02d850f14cf 0xbe400a848507ca) (w 0x7a466982ef0236 0x375c5364de9853e 0x227c448889710fe 0x32c458d4a6d8f92)))) (q (q (q (w 0x21a444d889516c2 0x37d46f38c849beb 0x321658187c914da 0x16a300c1af0c01) (w 0x3214287837514ce 0x123c24f84230fc2 0xbe4093836b1bd2 0x37bc66982ef0236)) (q (w 0x49e14f81e902fe 0x22844198b6719d5 0x7a61408aaa82ff 0x1cbc2d788051131) (w 0x1dc0f44a6795d6 0xa42868485094a 0xc241bd80590802 0xa2555c015024e))) (q (q (w 0x49c00a8aab0a12 0xb841c78c049557 0x24746ec4ceb8886 0xcc40b38cea923b) (w 0xf3c1e8850d08be 0x22ec1f2842106ee 0x46c03a8015094a 0x30e444c4ceb99a6)) (q (w 0x2c0c4dc85ff1873 0x16bc4788b609373 0x20126f3c8a11bb3 0x22644498d3d1376) (w 0x1fdc3e1822a9bd3 0x1bb44dc801f100a 0x37a42d9872d0e5e 0x13fc1b5830d1bce))))) (q (q (q (q (w 0x12141f283f306ee 0x49c5558ceb002a 0x16bc52788989373 0x1cbc1b587e11bef) (w 0xc342eb875115d6 0x49c6758de7091e 0x26e421187e106d6 0x17ac22b49b99556)) (q (w 0x220c44a838916c2 0x66441645eb90d2 0x2c0c555c4db100a 0x1d446fccaeb19d7) (w 0x2f42f58dfb8bae 0xa042ce85bd05a2 0x1dc03a830d0686 0x61427e850b0a12))) (q (q (w 0x123c3f0829f181e 0x100445d8485093e 0x14241bb805907fa 0x49c00a836b1372) (w 0xd042528488824f 0xdec1848057024a 0x1dc03a80150022 0xef422f45eb824e)) (q (w 0x131443749b9879e 0x280c40a4dfd90e2 0x42c09780b89bff 0x2ef441540b98212) (w 0x2fe05f84fa9c03 0x22a701c01506ed 0x225c42a882f0a7e 0x381e14582ea9c0b)))) (q (q (q (w 0x135a704c6ed19d5 0x38363768e0b8f92 0x380c707c3cf0885 0x334c1f281250256) (w 0x1d400884a5090a 0x17fa2f5c5eb024e 0x28e44344e03831a 0x215a51cc883112a)) (q (w 0x4ac0924e1182ea 0x385659c88549c27 0x5d470bc85910a2 0x1d403b83409c33) (w 0x32093c1270bd6 0x122a2f5c339066e 0x122270dc011024a 0x386c244c15b02a6))) (q (q (w 0x38762d888a09c37 0x238449a87330bae 0x37a44504e1f8dd6 0xc2402b8e1a9bd3) (w 0x14ba70dc01506f6 0x15846f84e2184c6 0x388e2eb85d51bda 0x6bc3758909119d)) (q (w 0x226c44f884716c2 0x2282712c833112a 0x2262713c89b1bbe 0x16bc44e8831115e) (w 0x389c2eb87510e5e 0x132c283818b031a 0x123c14f84ff0a06 0x25b46ec48af8422)))))) (q (q (q (q (q (w 0x1f846eccde9091e 0x56c0068333061a 0x1d445758e0a9c4f 0x2c0c7128e0b8bae) (w 0x143c284848f1c4b 0xccc19688af1c4e 0x12140ad800d0cee 0xdac18480290fc2)) (q (w 0x386c0938015061a 0xccc19a800c915f 0x389e108818a9c37 0x15c714ce0f06ed) (w 0x37440928e131c57 0x1cc45780150022 0x38b62678e20915f 0x54c24348af915e))) (q (q (w 0xe82718c15b1c5f 0x31c56c4e3388b2 0x38c4457800c9c6b 0xa7c6f748af824e) (w 0x376271cc8af1c6f 0xccc1868e3906d6 0x2bfc2428e31001a 0x2c2a6ecc8af024e)) (q (w 0x211c419889516ce 0x2d826fdcdfb1c73 0x37ac159c89f0566 0x37ec2858deb8f92) (w 0xdac6ec8def1606 0x123c14f832d061a 0x341998aff090a 0x38b445781271c62)))) (q (q (q (w 0x49e0938e31001a 0x22be1de835d0051 0xdf26ecc4010b39 0x1dda6fdc3cb0802) (w 0x38b6014837d0026 0x173271dcb391139 0x382c43b4e3d8f92 0x176c2f34e0b9606)) (q (w 0x97c6fd859d0a12 0x376a6fdc0731c5a 0x1bc02b809f02ce 0x22bc27d84c914e2) (w 0x1cc71683d1079e 0x383439643d19ba6 0x2c0c43a8ddb8b5e 0x32a21e8c36b07a2))) (q (q (w 0x3836581836b0f92 0xcdc25083d10a06 0x1cc7168265061a 0x38fe1b085aa87a3) (w 0x118c05182c9006e 0xf3c184848b115e 0x37ae25d8dea9c83 0x38b42428e410961)) (q (w 0x1dc19e83090916 0x122c24283d100e6 0x27c70943d18612 0x140c2878e249c27) (w 0x12146fd83d09c4b 0xf4618481270916 0x1cbc6fdc5af10e9 0x123c6f385d70ea2))))) (q (q (q (q (w 0x39060ba884a9c5b 0x3c005877706f5 0xc2445d87778916 0xf4418484890682) (w 0x1d443978df687a3 0x37de70f8b610bae 0x1cbc2d88a091089 0x38fc0374e1f8cfa)) (q (w 0x122c09182f71c87 0x39161e88309024e 0x236c3cc81af119d 0x1424281850f002e) (w 0x242439985af0c8e 0x14fc3e886eb11c2 0x3c00580290db6 0xdac19888bb1ae6))) (q (q (w 0x2012723c3090912 0x38b424248f191e2 0x391c184830d06d6 0x122c17b85aa9c5b) (w 0xc24284802906c2 0x49c1e88e451c5a 0x140c2688aee9c93 0x38b414c8e3f0052)) (q (w 0xdac71280289c7f 0x14146804e25891e 0x38941b08e0b1a03 0x39244e2848f1c7e) (w 0xc341b58e471c5a 0x39141e888af024e 0x22be5b787b487a3 0x90a705c19f0485)))) (q (q (q (w 0x1654286819f060e 0xff41af8e289c4b 0x37440a98e13090a 0x100421a4e2987a2) (w 0x289442a4e2d8796 0x371a71fc85310ae 0x2c3c71f8e458f92 0x208271fc10f06d6)) (q (w 0x2c3c3e48e4519ba 0x38fc54b85051c0a 0x3816087836b00de 0x135c47087451c79) (w 0x2b5a71fc7c91606 0x1674702801306c2 0x2b5e186825f066e 0x3c0058e2b0249))) (q (q (w 0x12942ed8e2d15ae 0x37440a98e131c52 0x179a56bc3d1024e 0x3816716859d0b76) (w 0x214c42b8d511041 0x28c0724d5182ea 0x38ae1ae83a09c53 0x1212722c7c913f1)) (q (w 0x2da2723c07715fe 0x384c6e84e4998aa 0x12c42ce85e7161a 0x391c12f80771c5a) (w 0xf447188ad70682 0x374470984429c97 0x11646f584fa9c9b 0x37ae247836b1c9a))))))) (q (q (q (q (q (q (w 0xdc448a80df00dd 0xb642e34e4d877a 0x3934288851508d6 0x1dc2f484b11bd6) (w 0x39361de8e2a9bd7 0x9947238e4b1bd5 0x49c1868341067a 0x2b5e56b83d11c62)) (q (w 0x127c007800b16dd 0x224c29f8a7a9bd7 0x29ee44c88671102 0x391e44c8b4b1139) (w 0x1c26facdf5113d 0x37da725caff06be 0x393e247830d06d6 0x16ac1b08d5f0f69))) (q (q (w 0x32a2727c3311c9e 0x1b6c728c4bf0a7e 0x394e19988bb001e 0x39562f3859d0a21) (w 0x393c7298e430685 0x121417b8e3106d6 0x49c6e881231c96 0xcea1e8c3d115ae)) (q (w 0x248c3b84ad780ee 0x26064c087649247 0x2cc183824300b5 0x393e70388569c87) (w 0x31c641d8c71104d 0x394e44d8b4b113d 0x2274145853b1b8d 0x394a72bc8571132)))) (q (q (q (w 0x1cac4ad89350bae 0x11cc3ec4e538e5a 0x371a72cc46708be 0x2d2c4394e5b8516) (w 0x108c52e4e5d90e2 0x392c2424e5f8016 0x25b43864e4b91c6 0x2b6a730c6e7091e)) (q (w 0xc243bb4b919722 0x2b6e02c8ada8eef 0x1ddc2428b7514e2 0x122618484891722) (w 0x6340cf850f1239 0x98c18683371c86 0x224a48ec77b04be 0x12c2538c8a11c76))) (q (q (w 0x2742438915123a 0xf3c1de84431c26 0x307c25d83ed00de 0x1dc7108b91114e) (w 0xf442448e3106d6 0x384c7074489824e 0x2476242848718de 0x2b6e60f8adb06ed)) (q (w 0x151400b850d19b5 0x16bc39686ed09ae 0x2dd6007800b0bfe 0x143c00b87830d91) (w 0x2b6c5ba870d0a12 0x1e6425e8b7b06d6 0x2c33b803b1aba 0x38c424488bd001e))))) (q (q (q (q (w 0x191a56dc12707a2 0x2b6c1a04c1f92da 0x2a244c4891c62 0x2c7304adb96b2) (w 0x383e453806e99b7 0x38ee29882f90915 0x390e24483d10612 0x15140c68d99002d)) (q (w 0x356a65dccbb09b6 0x1e6c3648167071e 0x1c3447c850f0b7a 0x238430387330b6e) (w 0x16ac2ee8cbb0dea 0xcc46ae8799097a 0xe4011830d06d6 0xbdc126820f00aa))) (q (q (w 0xec01b83cf08ca 0x1c4718848705de 0x12244718a2b00de 0x191a37ac12707a2) (w 0x2ce400b850916ea 0x14bc25d84c70f32 0x83c63786f50dce 0x934242806f00e2)) (q (w 0x49c1b58a2b11c6 0x390c718848907a2 0x2f2448a84b08deb 0xf3c1de877b0886) (w 0xcb47078e3b18de 0xf4409380770666 0x1bd47218e310912 0x32ee03386c8922b)))) (q (q (q (w 0x1c34284850f002e 0x35743cc84bd16ea 0x38ec726867718de 0x12842528d73114e) (w 0xf44093836b0662 0x122437a89151cbe 0x31bc71d48a79c62 0x1c42478c1e96eb)) (q (w 0x2ce43cc4c1f8dce 0x307c2848503002e 0x2dd41b880710dce 0x397c1e88127061a) (w 0x38c424486f5122a 0x2012093c8a71c86 0xf4629f8ca711c2 0x13ec58144899132))) (q (q (w 0x24cc3e646f58976 0x2c36d88a78a7e 0x2456583800f001a 0x2a25bac0a900d9) (w 0x55c0a9806d053a 0x356e52085fe983f 0x383e42680c71015 0x2162721c5531635)) (q (w 0x261c6394e6182ea 0x210429d884298e7 0x399617c848c9cc7 0x1cb2733c4a108bd) (w 0x37aa704c5af1c12 0x133c5ba4deb801a 0xa7c0cf4b758b52 0x20b46f088409cd3)))))) (q (q (q (q (q (w 0xa7c5b74e6b911e 0xdda736c5ab0542 0x2afc44f4e6f8a1a 0xccc252800e957f) (w 0x98c12f82429ce3 0x39d628483769ce7 0x39de448856b112d 0x39dc2b0855b111d)) (q (w 0x377e0cc8dde8ac3 0x87413384ed0b55 0x49456e80110016 0x122c2ca84a7094a) (w 0x177c2f1805700b2 0x39de27f8c6f06ee 0x213442883891181 0x210273cc8571092))) (q (q (w 0x1d0c5878a071712 0x70c533ca670d12 0x87473dc27d04ce 0x43c09280110016) (w 0x16424588bb19ea 0x31bc1bb851700ae 0x33d60938e7706d6 0x33aa73ec3d110e1)) (q (w 0x246c44c4a47948e 0x246e6758a4711c2 0x33d42868a4786d6 0x1b6a675c1271cee) (w 0x1d457f4cf59bbe 0x4926efc485123a 0x129c48a4e778016 0x13fc73e4e7f894a)))) (q (q (q (w 0x21141908de89cfb 0xc544294e8190ae 0x215c18a8de89d07 0x3a1663784849bd3) (w 0x3542743cddf1389 0x14fc4f84e898a1a 0x215c44c8831097e 0x21045bf87cc9d17)) (q (w 0xc8452788529d1b 0x35045da4a4f9d1a 0x1f0c429887d111e 0x135c00f822d100a) (w 0x24d464685d70bfe 0x1ccc39586ed0d66 0x29ec58185af0e5a 0x24d452785d69d1f))) (q (q (w 0x16bc396872b0dda 0x20147414e819d02 0x1cac37689350bae 0x37a66f485af0e5a) (w 0x127c73b8dc31d01 0x29c6a885011d1e 0x122c5b18a2f02aa 0x31bc1bb8de700ae)) (q (w 0x49c744848f06d6 0xb52675ce8719d6 0x13e005804f0cde 0x293a6a8c1cf05a9) (w 0x16c43968a4f8dda 0x26ec3e64e819bee 0x2264422853f0f8a 0x13b416a49bb90ae))))) (q (q (q (q (w 0x2a5c5b14e878b56 0x5547094e898916 0x3a4619088389d1f 0xb3401b81c91441) (w 0x3a0c4d14e93859e 0x31bc3d84e9590fa 0x3a5e27f84c70bbe 0x308c74cc1b31195)) (q (w 0x20d44288e791956 0x1dc43d58849109a 0x323458782ed161e 0x264434386b30d9e) (w 0x16bc39687330e56 0x1ac42d38ac89cf3 0x29f434484390cfa 0x22041c4830f05da))) (q (q (w 0x215c43388451126 0x39e43c887cb0ffe 0x28bc04682d5161e 0x7f43ee810f16c6) (w 0x123c25084bb0b52 0x14c4245805700b2 0x31bc1bb8e850a5a 0x49c6758e9706d6)) (q (w 0x2cc1728e928b4f 0x15c1bd8443016a 0x98451782d49593 0xc243bb85310916) (w 0x122c2958e248eef 0xdd4221805b1c26 0x133c56487771c4b 0xf3c28688bd0b56)))) (q (q (q (w 0x178c25385df0b4e 0x1c323bbc12719d6 0xa7436486c11226 0x169c28687770536) (w 0x1c84187851e8eef 0x1b2c36486c10e1a 0x110c0598b0f0a3f 0x356a564c05706f6)) (q (w 0x1cb43438b0f05da 0x7f408788750b66 0xdac18485310916 0x12ec2678ac91c4a) (w 0x3a5c3bb83cf0b56 0x129c2ef85a70a1a 0x2b260938ceb0bc6 0x61c22180a10a3d))) (q (q (w 0xa1c3d8852f0612 0x3a5c2ef8ac90b52 0x1ddc286812719d6 0x1b228fc5a7079e) (w 0x200404f85a797f2 0x191a3bbc487123a 0x2c46d8b7b1226 0x31bc54085169593)) (q (w 0x1214747848a9ab7 0x37c26780369c4b 0x214273cc4630b56 0x5d442b8a41125e) (w 0x33ac6ad84ff06d6 0x169c02d492f8a3e 0x7a2749c115023e 0x121c0ac80a90b4e)))))))) (q (q (q (q (q (q (q (w 0x30d41f680731d26 0x1dc13e8e048b4f 0x4429882190886 0x3a142458e2516c6) (w 0x15c02c83fd0052 0x33ac4978e6f0a1a 0x33dc297451f8a3e 0x2745b7492f899e)) (q (w 0xc6c41a4ceb88c6 0x3a5e2f685de9c0b 0x374422184a71c25 0x49c74b4e9b9bbe) (w 0x3a044dd4e9d8a3e 0x28bc56e8e871bce 0x12142458c35091e 0xdac1bd830900ae))) (q (q (w 0x3a3c2214e818a26 0x3a04747cddf1ba2 0x49c28c83cf1d3a 0x2ce44374e818a3e) (w 0x3a242424e9f90e6 0xa418480570a0e 0x293c729430986f6 0xdee4dd85af0e5a)) (q (w 0x379a4ddcb391085 0x28bc56e8e8706f6 0xf3c1bb851100ae 0x3744747848f02aa) (w 0x3a5c1b583091bbe 0xc2628f81271d02 0x1cb437687cd10e1 0x1f241b588750b5e)))) (q (q (q (w 0x293e0e284fa86f7 0xb3416a82d71c51 0x137a027c04f0386 0x38445208a3b1266) (w 0x9843af44df82ea 0x1c642538d5d0a5e 0x137c6efc5e3098e 0xdac28c8513077a)) (q (w 0x137e184851f024e 0x131c708cc6f0a59 0x22dc4484e298a0e 0x3a06104852e9ca7) (w 0x358a3bbc7770885 0xf3c3bb4d6382ce 0x38a428889c506ea 0x1dde28f830909be))) (q (q (w 0x1e640068af1002d 0x3a1e5fc806e95e3 0x24ce499800b15e1 0x86629880770431) (w 0x1e640068d3f1b65 0x23964728abe95e3 0x173255fc00b15e1 0x24d44728b691476)) (q (w 0x1cb439586ed12b6 0x3a74538848f0b5e 0xdac26f8e290eee 0xda184c3090a3e) (w 0x147e26784df813a 0x1dde3af87e50ee5 0x2112472c30f1071 0x20c4449889d0e72))))) (q (q (q (q (w 0x31b441f4af190ae 0xc3c6384c6d906e 0x28b2638c84d1076 0xb840814d3f8712) (w 0x20ec2168c6c9c53 0x9441024c6d906e 0x2092744c2ed05d6 0x7c2576c80f15da)) (q (w 0x22c274ec04905c6 0xe0e04783870706 0x2bfa750c1410221 0x3a8e243848b094a) (w 0x3a965bd8b691b65 0x2282753c4931099 0xc544284de59bca 0x2e9e5d388589d53))) (q (q (w 0xda755c6b50e35 0x442a4ead8146 0x3ac62b58ea89d5f 0x3ace3378a2105a5) (w 0x3a0e2eb8eb11d05 0x174c438856b10dd 0x37ec3958eb1926a 0x3ad60d78b169bf7)) (q (w 0x3ade2458c3515b9 0x12f40cc893d0e99 0x3ae62a28d42927b 0x21bc4398ebb904a) (w 0xa4284850f1096 0x38d44294ebd8612 0x2154426880b106a 0x177a71ac84910a2)))) (q (q (q (w 0x12f44d84ebf8bca 0x26c449e882e9363 0x22443c1882a9d83 0x27744b84ec19d82) (w 0x3b04520885110aa 0x3afc1b584430156 0x20aa4eec50f079e 0x277475e4ec18e9a)) (q (w 0x177a4eec309024e 0x3b0e71284430b76 0x15140454ec598de 0x3af44ee8ec48117) (w 0xa24eec1270612 0x27742818c6f1d86 0x384a4eec309024e 0x38946e88aff00ea))) (q (q (w 0x210c5de881e9d7b 0x3b0e3a889e8977b 0x142428785031c31 0xa64ee83090052) (w 0x216444f808b1065 0x3b160e782cc8117 0xc2428789dd1c31 0x1c40368abe9d8f)) (q (w 0x38942214ec980de 0x4410c8a969d97 0x122c61a8b630962 0x46765846b090a) (w 0x37d45368df31909 0x15c02c80108433 0x3b1c63783770023 0x29b6184802913ba)))))) (q (q (q (q (q (w 0x423dcc0770f71 0x29b42848e7518de 0x46184802913ba 0x49c1678a2f0915) (w 0x29b663780571d6e 0x28ec41a831b19b9 0x22c0ba8eaf1042 0x3b2c2e0836b14da)) (q (w 0x13f42828c6f06ee 0xc2401480110a06 0x389c006401193ba 0x22e18d88448053) (w 0x20944388a5b1071 0x180c46a430990de 0x1c4036893293bb 0x21d252dc70d00de))) (q (q (w 0xa0c0f84a6d8bfe 0x321610b8304952f 0x20fa6f9cb4b1121 0x30544214df58636) (w 0x16bc2a28bea9c4f 0x2fae38680170d92 0xdac5818ddb0911 0x5c51286da9d6f)) (q (w 0x7941334a258e1a 0x1c3467a86c883cb 0x14ec2928b4a99eb 0x3b1e14f87728a4b) (w 0x5c36d8c830dcd 0xa40e5800c9907 0x1dda766c29f0996 0x12947268a250996)))) (q (q (q (w 0x28961b585e30942 0xdac725848f1905 0x393621284fa9907 0x48c5128e371905) (w 0x440938dd10242 0x320e1b58cf4944b 0x20b442081991295 0x10ec6494cf59132)) (q (w 0x12fc3258c93915a 0xa2419483270a7e 0x1f2c3ff8881108a 0x320a193c8a70f22) (w 0x14046378a5d1c6e 0xca60088a2509fe 0x36cc6b98c9511b5 0xe82325c48f1cbe))) (q (q (w 0x49c6ef83bd1662 0x238c5f54a258e32 0x1b9c6ac898e97d7 0x16aa641c70d002e) (w 0x123c6418ddf8542 0x44263836b17d6 0x38425f5c329144a 0xca42638beb0a0e)) (q (w 0x13fc2808d5a97d7 0x356e09083049907 0x2fac14f8217001a 0xca438c8d4d1906) (w 0x2102194c011024e 0x46c02d47198636 0x2fae242848707fa 0x320e2478dfb10ed))))) (q (q (q (q (w 0x2974037836b1cfd 0x37ee0088e4b17ca 0x1b6c6fd8ac70dcd 0x2f9452e870d0d96) (w 0xca40088e4b091e 0x37ee1948eb6958f 0x33d2708c1270bc5 0x9ec13381c907a2)) (q (w 0x39fc10882fd0616 0x3a8c08d829f06d6 0x2b1c19481271c22 0x99a708cdfb0022) (w 0x3410881bd04fa 0x38442868c6f1176 0x49c75181211bf6 0x174a708cac70022))) (q (q (w 0x15ac47d4eb78ac2 0x5fc70488991126 0x3a14242850d07be 0xca47088b0306d6) (w 0xca4523417f9bf6 0x3b3e1e8889a948f 0x27d430880990bdd 0x21f44318a531846)) (q (w 0x152c3e1888f0f12 0x1b3c2e68c8d0a7e 0x1ccc395895b0d66 0x46c1854c8d8e5a) (w 0x5fc5f2848b1da3 0x291c73780590022 0x32342d74ed39bf6 0x3424f8de714f6)))) (q (q (q (w 0x143476982fd0422 0x5ac093836b148e 0xca47088ac7053e 0x2f9461a848f1bf6) (w 0x20b20bfc01102fe 0x99a523c82b0ad6 0xc7c3f64a7b837a 0x16cc0cc892c958f)) (q (w 0x24b638686cb0d92 0x23cc49684cf0259 0x49c1b589cb11c6 0x44126820f0652) (w 0x24cc3234c8d82fe 0x3b22499c1211b06 0x238c499852f099e 0xfcc6468e6f041e))) (q (q (w 0x1214243824d07fa 0x5fc194801106d6 0x48c6148e5e9267 0x2a2646c4a70542) (w 0xa7c6424dfb82b2 0x122c17a8532990b 0xbc6178852e9c23 0x1b2c00b8aa90dcd)) (q (w 0x37ec72f4aa98e1a 0x85402d81311552 0x123c1788305041e 0x2aa67088483190a) (w 0x120c17f82a11259 0x24b26fdc36b0a5a 0x49c6fd4ed3991a 0xca4499817f0022))))))) (q (q (q (q (q (q (w 0x32d4485870c9bf7 0xbf417f852b0246 0xdac6fd84bb0b52 0x242e0bf8011024e) (w 0x23b259ac29f1669 0x308c46083af0852 0x12846d5838914a6 0xb5439089d90dce)) (q (w 0x24d43678dd50b52 0x16c4399872b0d66 0x1bc36586d700e2 0xe401b8019006a) (w 0xff452e8c350e1a 0x39bc286805700b2 0x49c1b58b351216 0x123c0bf83290022))) (q (q (w 0x169c72f490b9266 0x85402d8131125a 0x120c1788305041e 0x38441fe8ed31c22) (w 0x120c57145a786d6 0x252c390492d8b52 0xdc36482d50332 0x24b452e870d0072)) (q (w 0x32122d3c5a70b52 0x169a571c7e10906 0x2b8c19485170796 0x49c008817f1266) (w 0xbd429843cb9216 0x39bc1fe85a78916 0x440bf890b0796 0xbfc1508a5a8797)))) (q (q (q (w 0x24cc571836b0906 0xca41e581270022 0x297452d490b82fe 0x2b8c1b5890b196b) (w 0x49c008817f1266 0x296a485c3290796 0xff45718aa9191a 0x32d252dc36b1c22)) (q (w 0xf2c4858a5b125a 0x49c1b5893315c6 0x5fe0bf83290022 0x37542d482d50c95) (w 0x39d402c8057024e 0xdc01c8e85186a 0x2974285807100de 0x5fc008850918de))) (q (q (w 0x4459a817f1d7e 0xa847644329824e 0x120c63782ff0a06 0x147628e85328797) (w 0x29742458ec9098e 0x4459a817f0796 0x36121e5c329024e 0xbfc4d2850f1976)) (q (w 0x1b22299c48318de 0x177c03385bd152e 0xb54013820f0e42 0x122c28e85a905fa) (w 0xdc03780230a66 0x323436580170072 0x2cd40bf83cb144a 0xca619481270022))))) (q (q (q (q (w 0xca4126820f1395 0x169a194c011024e 0x5fc008850918de 0xbc42d543cb8652) (w 0xbc60938011125a 0x384428ec4c71d91 0x4457182f114ba 0x26c400b42f1824e)) (q (w 0xbc45128c8d0d96 0x2b8c1e5832906d6 0x14ba178c1270022 0x24bc1fe8e750a3a) (w 0x48417a85e307e6 0xbc44718485090e 0x5fc00881270652 0x2bbc300872085e3))) (q (q (w 0x1b6c37386cb0d92 0x13f42858a5d09a2 0xca60c485aa85eb 0x123c17a829f05fa) (w 0x1c4c5ec43cb97ca 0x1f4428186ed0dae 0x5c373853b1d92 0x2f9452e836b0db6)) (q (w 0x1bac49a8a108a3b 0x143c1ba88731556 0x127c27d82191606 0x62402d800d084a) (w 0x2cec17e820b0422 0xdac1e5851d053e 0x122c08d8c35091e 0x30fc3e8420b97ca)))) (q (q (q (w 0x86675f80170a76 0x278400643cb8db6 0x82c25283cb053e 0xdac5f28a5d186a) (w 0x2fac14f8cb68417 0x44093820b1c96 0x1472105c2f102fe 0x8645f2848f05ea)) (q (w 0x2f9452e836b0db6 0x46c5ad8e748433 0x5fc1058be50916 0x1d3a17ac2f10022) (w 0x15842e983cb8be2 0x123c1b582f51d9e 0xbcc09382191bde 0x82c1788be50916))) (q (q (w 0x2c4a17ac01102fe 0x34706851d8bca 0x8646f782f5094a 0xbcc61a817f024e) (w 0x82c1788be50916 0x39d471f42198022 0x392c47983fd1bde 0xbc41058219090a)) (q (w 0x460bf801106d6 0x5fe1038dd900b5 0x1672105c9d91081 0x9fc02d4219883e) (w 0xbc6641821906e6 0x3c716827d0b39 0x14b408d851705e2 0xd7c2458c3506c2)))))) (q (q (q (q (q (w 0x143448d42f18022 0xd84296836b05e2 0x3932178c01106be 0x8bc17e829900f6) (w 0x90a17ac00f0432 0xd8417a827b02fe 0x3c0e88e4c82ff 0x97427d42f5802a)) (q (w 0x2bbc17a83fd8b3a 0xd740bf805b0802 0x5fe00a819f06c2 0xc9c25f819314d9) (w 0x16c1b98aef19ea 0x8646f382391bee 0xd841b58409093e 0x38b42ce42f5891e))) (q (q (w 0x5fc17a805b0472 0xd842968501024e 0xd7c61a848b0236 0x5fc5ad82f10022) (w 0x122c61a811b024e 0xbc4280801106be 0x3c140821882ff 0x81c0f2824285e3)) (q (w 0xbd60e18266840f 0xc9e2bd86370c21 0x389a0bfc5e702fd 0x14ce2eb820b14c2) (w 0x226444e8c810f99 0x17c673482fc8b4f 0x2bbc29989430b4d 0xdac0bf87c90566)))) (q (q (q (w 0xd7c1b0852d091e 0xbcc2d5417f8022 0x16c13c820705e7 0xd841b883730a2e) (w 0x16bc4788870840f 0x81e1b5820710ea 0x16c17985f11b31 0x122c08d836106e6)) (q (w 0xbce28085df06be 0xbcc43a88a710e1 0xdac10384fb04c2 0x1294007835d024e) (w 0xd84296817f186a 0x441af848b0236 0xbce5278518840f 0x81c1bd83710a22))) (q (q (w 0xd740bf84a5001e 0xd7c1b0852d186a 0x14e42d3417f8022 0x2092103c899113a) (w 0x98427d437b8332 0x169e74185d28a23 0x123c1b58de91d9d 0x1dc71683fc8be3)) (q (w 0x17c428085e705e2 0x4c5b1805506ba 0x30d41b0852d0916 0xbc6008817f06be) (w 0x1f2415989f9040d 0x14b4178836b091e 0x81e008835f06c2 0x3a344fc853f1711))))) (q (q (q (q (w 0x1bb434385ab050e 0xace1b585af0e5a 0x73c1598e511131 0x43c1b5851709f6) (w 0xacc2808e7a8567 0x39f2159c10f06d6 0x49c1b582b306e2 0x2d8c02a821d06ba)) (q (w 0x14b40bf80130916 0x30d4007801506c2 0x81c252801106be 0x5fe09382071d2e) (w 0x214a103c2e5059d 0x5fc24242b38a7e 0x82a0bfc01106be 0x82a172c5d30ad6))) (q (q (w 0x123c6fc875107a2 0x3a178c4fd0a16 0x38e21fec4a50a3a 0x13f4285836b05e2) (w 0x2bbc61a83fd0a5a 0x441af836102fe 0xff602b8c6085e3 0x1d442d3437d86fa)) (q (w 0x3a3a2f8cecf1bf2 0xd7c1b0852d05e2 0x177c2f846018022 0x123c1b586010b76) (w 0x14b417884fd0a16 0x441af817f06c2 0x1424009837d024e 0x441af82f102fe)))) (q (q (q (w 0x1f345f4882c824f 0x1f243a882f195d6 0x1734178874286fb 0x38fa178c36b0f92) (w 0x5fc1b582f10a0a 0xd7c09383610a5a 0x128c00741278022 0x49c242417f893e)) (q (w 0x281a008c01106be 0x21c2093c53f16fa 0x1192178c8251966 0x20e2232c03b006e) (w 0x216a2f8c825035e 0x12c7144601885a 0x1f3618a8ba68c97 0x1f464498a751061))) (q (q (w 0x229e00781210919 0x1fa644987e91131 0x1b2c3868de10d91 0x1e2411548f18e42) (w 0x1fb2479c7f70f86 0xfbc007490b92d6 0x24ce1f780709237 0x35124f0c5770c39)) (q (w 0x119a508c00f1442 0xa646c24a258e3e 0x29b6005864694b7 0x121408d83e900b5) (w 0xe441b44a75890e 0x15561508554952f 0xc1413381210019 0xcb40064aa9853e))))))))) (q (q (q (q (q (q (q (q (w 0xfbc2464b3b865e 0x378446d43ef85ee 0x191e6b987990c8e 0x191a499c9331175) (w 0x191e1868333066a 0x29725b1ce5f11c5 0x2c3234b8987f2 0x191e19a83310666)) (q (w 0x393a045c08b1141 0x1aec1914bd9821e 0x4f609e80f68647 0x4f235dc28b05d1) (w 0xf14230413d828e 0x24312414788ce 0xf1606a80368013 0x189644b8bc30b09))) (q (q (w 0x2fa6428856b10a5 0x2fae06f83910075 0x23f630f88fd0909 0x297a630c95b140d) (w 0x15d45f64c818332 0x1aa6354836e97db 0x174c641cc610e9d 0x10462088cfa996b)) (q (w 0x2a2e1b58a8b0021 0x13a265bc3ed080d 0x2cb265dc0330062 0x235267dc1ad0aee) (w 0x26d46a2c4970932 0x23a467d84bd1976 0x1cb437687290e66 0x11926ecc7e71b0b)))) (q (q (q (w 0xe541c880df125e 0x1cea6f0c45f08c2 0x37642d7473b899a 0x9540ee4dd9904a) (w 0x77660385d50496 0x175a603cdd910dd 0x1fc446489bd1a66 0x26d465d8cfb1bb3)) (q (w 0x256c47489350dca 0x1ccc39587350dda 0x301c6f3c5b10e5a 0x101a603c825097a) (w 0x13926f4c3ed0866 0x2c46d440b8816 0x301e603886e9bef 0x1ccc32b8c0d1b09))) (q (q (w 0x180c6a24d858b5e 0x23a449a8df99192 0x1cb4399872b12b6 0x1e8c3b485af1bf7) (w 0x101a6c2cd850fae 0x15341f6843306ea 0x8ac18e8d44880f 0x1cbc3c287bf0fe6)) (q (w 0x16bc396895b1192 0x12f46f344339b0a 0x361646488d48a9b 0x38364ad8de7863e) (w 0x1cbc2ba85770456 0x1f5c2d9898f0e5a 0x15362a687690f46 0x2eec1564e118866))))) (q (q (q (q (w 0x6642d8872d1322 0x301c0088e111056 0x1534644882a980f 0x10ce2198c070a6e) (w 0x153626683f5152d 0x1ca4455c8ab1191 0x1f84091870c952f 0x22b41188a56980f)) (q (w 0x15d41c684e494af 0x234c3638a569c23 0x19c411546c7809a 0x21140458a9d14af) (w 0x38a63ff87cb0f22 0x4b2716c43310e9 0x2a096c4cf053e 0x258c18284a3042a))) (q (q (w 0x38fe09182a111c6 0x37860a380e11bc1 0x123c6f284691c52 0xcb449685309ca3) (w 0x127c536821519de 0x37862348de10946 0x29b41f98e650a61 0x36ba72fc32f065a)) (q (w 0x4b43868daf899a 0x397e72f88e31ccb 0x864298822f03d1 0x7a62f383f30862) (w 0x56c0ac8ae31a39 0x397c3dc81e90962 0x38a442b82991bc2 0x6647168e51172e)))) (q (q (q (w 0x7a628b84331062 0x8664498c3f1529 0x2b8e41888990a7e 0x224c44c856b1969) (w 0x10cc0f48ae2972f 0x14dc10c883083d3 0x39520f4c43303d2 0x33bc4534219886a)) (q (w 0x10ce26683f51a62 0x352a3f0c3ed0fc1 0x16bc3968ae392b6 0x13341fa8234987f) (w 0x6741068242996b 0x12141f98218841b 0x7a413f80590a1a 0x27744284219891e))) (q (q (w 0x34763b887ab0fbe 0x2dde26683f516ed 0x37862678d31125d 0x1ecc3f387791bf5) (w 0x111a714c5af10de 0x121c24283ed1002 0x864008848f1c52 0x1c41fc4219987e)) (q (w 0x1e246fc888e9c53 0x256c63087f70f86 0x24d439988e90e5a 0x86610c85af0e56) (w 0x1c32603cc070919 0x37e61078555041a 0x2ed430889e10ba9 0x25324f0c4970932)))))) (q (q (q (q (q (w 0x86443a4e2d8512 0x6944e88e9c9ca3 0x2f422689771102 0x8ac70f867d0d42) (w 0x211411e82890116 0x9fc72f84331bf2 0x123c286824d0a9e 0x11363ff87cb0f22)) (q (w 0x2784087861b0e9d 0x1e442478487176a 0x215c14587ff0f96 0x2c46e5461b892e) (w 0x224c110861a93a3 0xc3429b8dc68c37 0x9f41098a7b1bc2 0x45408c8a6d0e1a))) (q (q (w 0x43c1f683f300b6 0x186c2438a2b090a 0x394422688570516 0x224c25e848f03d2) (w 0x93c14942138432 0x11364558540849f 0x5240328665049d 0x28dc2ea841304aa)) (q (w 0x318437c874f0fd2 0x15ac3ff87cb05ce 0x19644c844d1126 0x1754209832307c1) (w 0x1c1449a87e90a46 0x1d0c3a2873d1506 0x215c24485cd06da 0x226429f856b00ca)))) (q (q (q (w 0x224c43384bd0426 0x143410c87cb0ffe 0x23245da406583d2 0x180c65d8dd88427) (w 0x23a449a86e5136a 0x1cac39a86ed12b6 0x12f42d7872d0e66 0x23245da85d68433)) (q (w 0x1cb4395895b126a 0x19410c886e849f 0x9560e1866e8433 0x2d5210cc21910e9) (w 0xc8e0088c6f1996 0xed21f0c3891701 0x20c03e87eb0712 0x32ec4de8de680fb))) (q (q (w 0x1bb412c84bd136a 0x175c2e9895b0fe2 0x5fe685817e8827 0x1b2c26683f51456) (w 0xc340968e3f0826 0x371462145238bae 0x18c45638669082a 0x1844157831f11a6)) (q (w 0x1e1443d8df51192 0x181c3f885230826 0x256c47486cf0dca 0x1ccc39587350e6e) (w 0x175c12c85af0e5a 0x1940f481d70ba6 0xfd46658b768827 0x63433b80288a47))))) (q (q (q (q (w 0x14dc12689070946 0x2de429783f300aa 0x133c10b8901053e 0x104e4a184128053) (w 0x93c464831f1a39 0x12f44da8cbb137a 0x256c37685d71d52 0x1fc439988e90e5a)) (q (w 0x1942d787350dca 0x332a127c9430826 0x39943868b5507ea 0x120421f4413825a) (w 0xc8c0ac868d0a83 0x238c71f87b916c6 0xc3420981230542 0x1940f4850d0bae))) (q (q (w 0x395210cc24f0432 0xfb421a827d1a96 0x360452e896319b6 0xa4386812311c6) (w 0x1d4457585230a1a 0x8643a7895b1126 0xa618681e9049e 0x93c0148e3f0825)) (q (w 0x2d8c3dc88e28053 0x18740b581350e1a 0x232430a86110bee 0x27d461185770876) (w 0x148c014888118fa 0x1d3c3698a8312b6 0x1f2c3c882190ea2 0x224c25e86fd0ffe)))) (q (q (q (w 0x7a4286886700ca 0x256c1094029849e 0x1ae14d806a8427 0x10f403080070409) (w 0x1aec350809b0222 0x1994324828b1c0e 0x84c46486190bf6 0x1d443a7895b0d0e)) (q (w 0x1e4428d844b16d2 0x12f437e87ff0f96 0x143443380651126 0x93c014885703d2) (w 0x22b409f8e06800f 0x115c464857711a6 0x256c343821318fa 0x1d443a786d31506))) (q (q (w 0x1c440838916d2 0x12f437e802910ae 0x1f2c3ff889310ce 0x7a4286824f0f22) (w 0x3834396400780ca 0x1fdc3e187890b5e 0x175c4de856b0aee 0x284a014c9430ba6)) (q (w 0x1cac4ad89351192 0x1e1444785af0e5a 0x19401487f30f7e 0x1940038b97000e) (w 0x1fc040834e800f 0x19653f8dde8053 0x18220f4cdd1088d 0x98c17f42138516))))))) (q (q (q (q (q (q (w 0x136c49d8a9c8433 0xc8e12d859c849f 0x10f600389831141 0x46c291cb551bc1) (w 0xa7c59a830302a6 0x238c51586e7042e 0x10f43a18aa28c13 0x18260038609000e)) (q (w 0x186e17683130221 0x1414b816f05d2 0x371461d8e888fd3 0x19a4489828b11de) (w 0x1854469865d0c5a 0x152c243810f0c22 0x182442c85cd140e 0x1c45087951006))) (q (q (w 0x10f43a186970d12 0x19766e68de08c13 0x153c21988e30dce 0xc1c503889b049a) (w 0x1c21e87430c12 0x8c4207840a8c13 0x59425c88d30d8a 0x6641c082ac8463)) (q (w 0x21dc118881d08ee 0x26444748a8b0e52 0x1b8439687330dda 0x200c2bf843d0b62) (w 0x225425e88a10f2a 0x1c4198609091e 0x14c2118c5170752 0x352c1c0c59d0762)))) (q (q (q (w 0x128c6d9827d042a 0x102e503889b093e 0x308c0b9843b1195 0x102c4418a3913ea) (w 0x1f3c3ca88031192 0x1ccc474899112b6 0x12f42f3872b0d9e 0x22842d7872d112a)) (q (w 0x123c118850d10d2 0x2ba205c0070c12 0x371434f88ef012a 0x234c31686690516) (w 0x21642e6854b0c2a 0x75c3ca88030816 0x1cb439b860712b6 0x225425e88a10b5e))) (q (q (w 0x1aea003c0070462 0x89404a8e891d42 0xa2c48682a90326 0x8c659c887e812b) (w 0x34ca205cb3910e5 0x8ac4de88c90c06 0x37ec4ad88e9126a 0x1cb4399872b0e5e)) (q (w 0x1fec3c687c70b62 0x15a46a2443d9672 0x1c5c46484b30b0a 0x1514396873312b6) (w 0x1e143df87f30b5e 0x175c2b48ac68c13 0x24d446485d319e2 0x16bc396872b12b6))))) (q (q (q (q (w 0x29c421e88910c12 0x27e4538443d800e 0x10f4003889f0a8a 0x48c15089d0800f) (w 0x8d611a824c887b 0x10fa304c3f500dd 0x48c03846c588ee 0x22ae6028dd08dcf)) (q (w 0x10fa49dcc050885 0x111a4c1c4431156 0x9242c349d19c4a 0x23a438b8565165a) (w 0x161e05a80c28493 0xda509c3ed15e9 0x2c3914a3781ae 0x386c596c00f15eb))) (q (q (w 0x164c2ef4b77866a 0x16c1f68cb71c76 0x129c7174b978022 0x284e509805a976b) (w 0x17aa61dc4a10bb9 0x2bd2621c5df1bba 0xcd42ee8ddd1ce2 0x332e529886e98fb)) (q (w 0x23c266dc92d0bc5 0xccc19883350016 0x14c41f98cdb061a 0x2fe410788cd0a5e) (w 0x38bc56d48f1800e 0x33c651585e30e46 0x33c425284a71591 0x2fe40cf8d990412)))) (q (q (q (w 0x342e00388f1060e 0x177c2538e731659 0xc1c6858ddd0bba 0x1c4788bf9033e) (w 0x178c4b08646965b 0x191c2ef4961800e 0x378419a8c849a17 0x14bc2d483049a3b)) (q (w 0x2a866ab8aa09b03 0x360410a800f11b6 0x323425384a50bb6 0x342c0038d1d12c2) (w 0x2e5c08d8961094a 0x1cb44c88b2d000e 0x1dbc41249618b66 0x1dbe42588391d82))) (q (q (w 0x173434f854b0129 0x212c343899112b6 0x191432f8a1f052e 0x10542be838b0e16) (w 0x3b0465d84e709d2 0x99c25d81a51096 0x23a44c8851b0a5e 0x21ac3bc82450e66)) (q (w 0x1dba04ac5b30e5a 0x14ac2d58287053a 0x176c005886b012a 0x122c24384a70942) (w 0x173c0468119117a 0x1ccc474872d1322 0x2562d9872b118a 0xce458782e91095)))))) (q (q (q (q (q (w 0x14bc2f181fd061a 0x1c8c6f084cf094e 0x1a1c2bf8595012a 0x446f4805b1b5e) (w 0x25842d9872d165a 0x2e4a04ac0070a2e 0x212c41c8ec10be2 0x3784391800b066e)) (q (w 0x17742ef84a7061a 0x231400380951bba 0x26444b08daf0e56 0x2bd204ac5b30e5a) (w 0xfcc66d8333066a 0x83c466852f0a62 0x2d8c391429797f2 0xcd42ed8de10866))) (q (q (w 0x3c391452b8666 0x12942538c8d0be3 0x46c6c082150bc6 0xa5c295812d172e) (w 0xcd46f08c7c852f 0x1c14b85df0666 0x634486884a852f 0x121c08c805b0486)) (q (w 0xc1c678872304c6 0x32dc2d7872d1322 0x165451585930022 0x14ae00385db052e) (w 0x37540998b0f1579 0x2fe4749814d0672 0x28ac2958de1099e 0x164c00885db196e)))) (q (q (q (w 0x1cb44c88297060e 0x1842295c0070b5e 0x17342a5890d1b82 0x36bc391808d1096) (w 0x308c665802f13b6 0x12843f88de110d6 0x14ac2f1848f094e 0x264436786e510b6)) (q (w 0x1cb4395873512b6 0x25428680070b5e 0x15c509452b852e 0x16741c084350412) (w 0x36bc391800b04fa 0x177425284a71bc2 0x14ac14b80950a1a 0x1645094095800e))) (q (q (w 0x2a84364429780ae 0x32346d784a71bc2 0x23c4396824d1322 0x364a295c0070b66) (w 0x257c4bb834704ae 0xd447488c50c0e 0x1cac39b89410dae 0x28446d5800b0e66)) (q (w 0xcd42d78d730f32 0x12ec1f9830d0662 0x83c29785310bc6 0x360c219822117f2) (w 0x232a3b7c57f049a 0x13a421d82a702da 0x355c46484bd1846 0x64392838913ea))))) (q (q (q (q (w 0x36bc36b86cb0056 0x1b3c37287f1191a 0x1cd44ad899111d2 0x16bc39687330e56) (w 0x123c25384a11bc2 0x14ac0eb850d0ede 0x384c223476f800e 0x121c4a0ce9311e3)) (q (w 0x101c3b780111456 0x8246cc4961812a 0x4cc23b81689423 0x2a8608c80b30882) (w 0x101c0378a1100b6 0x67c6d78ac9165b 0x258425284a71bc2 0xc1c04a80110a1a))) (q (q (w 0x25024b0c0070ede 0x25065158487196e 0x1dbc2c980950022 0x64c21d85ee972f) (w 0x27d4464861117f3 0x644868c7d9846 0x1e646d586d70056 0x792665c00b16f6)) (q (w 0x7962ca8a110412 0x16c508c0b3088d 0x332c0f2c06f03ca 0x1b943f88daf196e) (w 0x1cd44ad89910d9e 0x37842d7872d0e56 0x129425384a10bb6 0x258428b8b97091e)))) (q (q (q (w 0x1c2c9876f060e 0x17743b7c0950022 0x1fc46654961800e 0x256c4c886cf0dca) (w 0x1cb4395873504fa 0x145c21a85af0b3a 0xc1c73985de972f 0x332c5508a129997)) (q (w 0x67c1838daf00de 0x2e5c2868ac91bc2 0x123c14b8c3b0022 0x36bc2538de1094a) (w 0x1c04a876f12c2 0x64c61e88ca812b 0xa9c4778cab1846 0x1cac6ab89910d9e))) (q (q (w 0xac00c87250e5a 0x37842d786d7006a 0x177424784a7191a 0x254295850d1b5e) (w 0x256003876f1876 0x2c5bd891311b5 0x25661f8094852f 0x14ae199812d00dd)) (q (w 0x178a392c1471449 0x121c2238e1302a6 0x236e29f88708edf 0x256c3b789138b9a) (w 0x4404a85af0e5a 0x354a4b0c0070b1e 0x205c4208a1382ca 0x18446118bf8944b)))))))) (q (q (q (q (q (q (w 0x214c43e89f5121a 0x152c44787c30f12 0x1b943f88da70a7e 0x1cd44fb89910d9e) (w 0x2a862d7872d0e56 0x2432564cc6110a5 0x2aac56485cd09aa 0x16cc39689910dda)) (q (w 0x2a865818aa10a1a 0x2584250848f012a 0x16bc396895b000e 0x1214637876e92c3) (w 0x1dbc1e78e9a9593 0x2e5e00380951592 0x16bc396895b1541 0x1c4b08c3b012a))) (q (q (w 0x324a4b0cb97091e 0xa2c5a6869f02e6 0x256c4894aa19322 0x2fe62d7872d172f) (w 0x21f24b0c09512c2 0x34a46794a25944a 0x2f12392c72508be 0x95c044857d1882)) (q (w 0x234c27486370cd2 0x21f44d683890c22 0x1acc47486071192 0x1cb4399873712b6) (w 0x1fdc3c488630b5e 0x2c0c2bf85cf111e 0x1c945c1851703ae 0x121c24281210e3e)))) (q (q (q (w 0x1c4b088e3012a 0x33d22bec09517f2 0x143469486379706 0x1c04a89610afa) (w 0x333400983f88e4b 0xc2c130848b00ae 0x32fc17f83051442 0x13e14c804f03da)) (q (w 0x27d4274843b1d31 0x21f41c488c91846 0x1f0c3c488631082 0x1cb44ad8b03111e) (w 0x1cac367873311d2 0x7b639a86e50fe2 0x7b25e2c8b109d1 0x1c28b804f1706))) (q (q (w 0x1ca46338b44809f 0x1e24416887d1556 0x1bb4581888f0fee 0xea42868aab9706) (w 0x1cb439586cf009e 0x123c4b080950b5e 0x176c25084a7094a 0x177a027c0070e4a)) (q (w 0x2e0c2d781ed0662 0x258404a857d091e 0x7b6003804f1876 0xea4392848f1555) (w 0x16cc396872b0d9e 0x13c0f6850d1876 0x17c2027c095000e 0x1f43f14095801a))))) (q (q (q (q (w 0xc1c0f2407d8fe6 0x164c2c78011196e 0x7b63a6883083cb 0x163c00885931281) (w 0x7922bec04f1132 0x2cb20f2c58f1b5e 0x44183819f1b5e 0x145c2c784a71bc2)) (q (w 0x176c5838de103ca 0x22642c7857d094e 0x10fa0f2c007009e 0x14dc6da838107a6) (w 0x1bb44ad8a8b0b9a 0x97c2528893097a 0x13c0038b0704c6 0x241c114861087a7))) (q (q (w 0x6cc47085ef0e82 0x14dc4d5843b194e 0xe041c489f51846 0x3ad4418850d10ce) (w 0x19ec34a86d10df2 0x97c131884507a6 0x1ffc3e58791066e 0x123c61d88811126)) (q (w 0x13c0038b07094a 0xba429b8ba28453 0xf4e4ad86870b9a 0x7942ee82290bbd) (w 0x13c42b80071132 0xc345ec848683cb 0x1a1400385db0453 0x7940278a070e7a)))) (q (q (q (w 0xcae476832a8a2f 0x115c2b6843b0bea 0x274c1b689f51356 0x75c28688670712) (w 0x22043ff87cb0f22 0x2c1c12281ed0afb 0x145c59885e3091e 0xf4429f8893000e)) (q (w 0x2bac54186d30ce2 0x13c42b8a070e86 0x377453641ed83ca 0x15f228bc339066e) (w 0x20c40ff8229091e 0x21141488eb505d2 0x14fc42b830d0a2e 0x2a0c369867d15d6))) (q (q (w 0x1a140f68c3b0bbe 0xf4450387430e7a 0x13c449800703ca 0x22c20f2c04f10ea) (w 0x2c020f6c43b092a 0x10cc60341ff8522 0x2c04418422987e6 0xf9402d8d99033a)) (q (w 0x24cc08d82ef05f2 0x14fc4718487090a 0x29b42c782291132 0x224c1448333066a) (w 0x13c0f28d29108a 0xfcc11a4229800e 0x29b41148ddc846b 0x1c0f28333066a)))))) (q (q (q (q (q (w 0x8a600385e3009e 0x2c1c1998c8d0825 0x33bc66d85308827 0x2c4a219c2150666) (w 0x20c2219c4330b1e 0x1b4c5418cbd0afa 0x1734244874315d6 0x123c44c853f1126)) (q (w 0x2c1c21982450942 0x13c00381e50452 0x7964788486809f 0x121c22381531c25) (w 0x10ce471806c8453 0x145e75a88eb1459 0x13c2f6457d8712 0x17c648e81e48b27))) (q (q (w 0x1c96005800d19a9 0x23ae005800d0e45 0x42a478c7250b99 0x2d7a48ec14d02ae) (w 0x38bc2f849418522 0x36fc19c88ea8be3 0x164c2ee800691d7 0x25861f987668b27)) (q (w 0x243a4e9c4c516c9 0xd1c1a48247026e 0x91e4868b7a826f 0x202a487c07515ad) (w 0x2aae41a884d1426 0x205a56bc165102d 0xfe246fc87d11be 0x3ad44174b2d80ae)))) (q (q (q (w 0x15945954b459086 0xc3c3454b5f84da 0x2114345c2910b9a 0x2e8e484869296cb) (w 0x20925ecc8ed1355 0x15f642d88390afa 0x21da57acdbf15e9 0x21a2603c8710ad6)) (q (w 0x21f2630c8630ad6 0x1212649c8830ad6 0x32de22f8cab8e3e 0x35f2665ce911095) (w 0x2a3c4af4ccd86d6 0x35b266ac84d151f 0x326c3a14cab9956 0x23e42858e4099b7))) (q (q (w 0x2a145164cef8b26 0x5e60bc8038950b 0xaf25e7cbcf0df1 0x124c7244a87950e) (w 0x20d454289e899e3 0x33ce008843e950b 0x342e23c8baf0b1e 0x326c115831f17d9)) (q (w 0x2a145208d0b1016 0x33541c48493152e 0x213441087ab1092 0x12f40ba87710fbe) (w 0x33bc655850b0a12 0x39842c988f90a12 0x2a162c988f90a16 0x21447548a571d81))))) (w 0x142c3f987bf0f0a 0x164c47c8593112a 0xa57950a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11275329595),(1,28253241364),(3,1144050660432199899),(4,25994967578487031353884676),(5,113261375897747),(6,113261375938718),(7,113262785314974),(8,129758010237125),(11,1080970574069645424),(12,106663500726277),(16,23891640325),(17,106663500726409),(18,85772108734610),(19,1400997),(20,2621457),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,106663836401810),(29,109414427410578),(32,145138219417609),(33,213310087954441),(35,11275534473),(36,13423018121),(37,13423149193),(38,224853080801284),(39,1117025214377279707),(40,1616822506151526422),(41,170428262178838),(45,13691617436),(50,128658297020563),(51,62129319632937),(52,125731753619659495500464153),(53,855785096552456355),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,16107577515),(61,819753550150434983),(62,1477307135977652241),(66,96718197838023220900528132),(67,210015244574799),(68,11807285363036437938208),(69,1144050657008746559),(74,954876382378442898),(87,151734215417874),(91,131955422773452),(92,65289816507423682427240584),(93,116558702772373),(95,127008761233571),(96,107212853936277),(97,117111478493332),(102,10256632915856673923090),(103,10256777031044749778965),(104,10256777044239291965458),(108,7010591510957521100953),(113,819742003801809042),(114,963857191877664914),(115,1004420376862851223),(116,963870386419851410),(122,209465488687166),(126,117111142949015),(147,876585),(150,129205368479907),(155,792313663964457610773939838994),(158,1261060124546637832),(163,1049460773398061206),(167,14966595740),(176,479136349876861461947115259306474276438020),(179,10805821596),(180,10805821592),(185,20669849635),(186,17047027771),(187,127243058301481241373081635),(188,106663836426386),(189,762591013099284505337983451140),(191,581900131001171219154871017659),(199,169327542427668),(200,1860056472676450383),(202,19948788823298508457033732),(203,12618036865013010325529),(207,11275640994),(208,11544076450),(209,11544101029),(211,1396185707164540963),(213,209460656390166),(219,10846928735012546469922),(220,10847144907794660253730),(221,105010944639017),(223,1062978719843836067),(232,819750800968704162),(233,1035923583082487970),(234,1035927981531652258),(236,210564999995433),(237,8053252101),(238,14094645607625941917732),(240,219903936339986),(242,8191340774156578275486),(244,1053962723623387284),(246,17115737490069793696729305591088021508),(255,486445388564717609),(259,74960411403111618080604310),(261,14094366414690983952478),(262,71335294173751263377039523),(265,227055728476219),(268,6936818042713390014618),(274,1342130966160039973),(275,14020939660391073857581),(276,8191340774156578316474),(277,15495837013154633662468),(280,1080981566836760662),(281,579423343010606505986220114079),(282,8670987650219764211899),(285,9445818460806795608232),(291,11364122193194581737508),(292,1914091971288031279),(294,1058467972921122988),(295,53880633614372),(298,927842139895029918),(311,2555776747748960717202868393869318),(315,11216124826914795126824),(320,97318457409704),(321,131953275027628),(322,131953275027624),(329,7382851626),(330,1396163717401862169),(331,7600896323567813378169),(344,89620667891861),(345,128655343591482),(370,14094366414690983927902),(376,1053958872312455278),(377,614090803631948688221258956975),(378,7010587003510207103145),(387,1548474),(388,8634112170970813104255),(401,9445818463005818871979),(402,210015244214303),(403,2271904730338006148787892283113476),(404,11946778787),(405,9409386978912889161430792830281159425619870662660),(414,139650796044470),(415,1121514519010992287),(418,31133049957880832020783129),(424,10000105522),(426,178125917454405),(429,129660910084843282132140099),(434,8707921675161540608199),(439,178125716103234),(443,112163609419970),(444,1035941177416278210),(445,14228455461),(446,1725010614383083588),(448,633898146602668144122588954794),(449,17115291237435968183102322621240442884),(455,534854781291855223646099546248),(464,963883583378350274),(465,1035945575865450695),(466,574473699433001613256558190728),(467,118761550872631),(470,1148520721666203814),(472,114912791191752),(482,873798943896707223),(484,8892393612350565425328),(485,25704661226),(488,15435915332),(489,15385643027635173285938),(490,16624574878776999966588936),(496,103366958029716177233043481),(503,67103463594868542048526515),(504,7637866384454172639403),(507,119860459299015),(510,8228234257906353520786),(515,8892389109851255054537),(517,131955623452775),(518,1657386792527847503),(520,181425794539589),(521,631424382328749159258065952888),(524,126941269766614630185648198),(526,963885232645791938),(535,127558852403363),(537,8191340763710613635231),(538,114912791199944),(539,1035941177416278213),(542,8080642295315207233683),(550,876589),(551,130307363242181),(562,8191327264457073377426),(568,1040449724912705686),(574,1396185707433091110),(580,1117021365884354628),(602,8120950846),(623,106663500767381),(625,9187564043225441697945),(629,69823657405500743140753558),(648,1040455772025512107),(651,3800470670434516787241),(654,1148554810351902895),(655,1058470720022175893),(656,74961259701105538850275352),(657,8892389109847899226268),(658,508967238213845034),(661,9408897930169482076306),(665,115461787800179096280883294),(672,9150548947991606624408),(678,8670956121172873871555),(680,16108069098),(681,3121521),(682,986391685037899923),(688,1080992568865448047),(702,524947029663353472215065223227),(704,508958439838654489),(705,207265190436932),(707,117111478526105),(713,1117020816129376475),(723,14094366441083222614110),(744,14294753301),(757,1148531167496429731),(759,14351864145614343290884),(760,8597182657876746297530),(761,973113960601574097728225460228),(762,195720317820963),(763,14647012050793696116740),(764,19948530510336330769154052),(765,220455034290180),(766,210015244443679),(767,66527030706212),(768,116561655242833),(769,1720571878760570927),(770,2302073),(771,3547457),(772,8670956114574058995858),(775,3252489),(776,213308208709636),(777,7707630119709252552409589915631620),(778,217706255220740),(779,124825206806384765433315395),(780,222654057545732),(781,94911081087165177874694162),(782,14351918195407746891782),(783,3416427),(784,14610172612439680614406),(785,1582161660512826952449269436645382),(786,111230030895653536008077418),(787,210015244394575),(789,3219733),(790,3252501),(792,3186967),(794,3252503),(795,1117021362663522425),(798,3449113),(799,210015244443703),(800,3547417),(801,3186971),(802,3219739),(803,77078171621434346637320360),(805,614078712491900883347575062676),(807,3252519),(810,3449129),(811,3481897),(813,3547433),(814,8707921670763829485731),(815,3219755),(817,26105569303),(823,113261375971486),(824,3449141),(827,113262516822174),(828,2547993),(830,3449143),(833,3547447),(834,3383611),(835,3416379),(837,59377587773466),(838,7859114700806605160595),(839,9150409311109021220904),(840,119860593279134),(846,25703202848),(847,229254751731762),(848,231453774987314),(849,3514711),(851,3252549),(852,224305204469826),(853,175929175818285),(856,3449161),(857,3481929),(858,3514697),(860,3187019),(861,172627486793770),(862,3318091),(864,873800593164091450),(865,66528037658660),(866,117111478845593),(867,479136183723361988530399691426934447718404),(868,873790697559441448),(869,1035934577795940454),(870,927837191354384408),(871,3383639),(873,3449175),(874,1544791303614152742),(875,900826588974825544),(877,1053948976305422442),(882,3514721),(883,8080606256072827879579),(886,3416421),(887,231460418977890),(888,1121523864993988761),(890,128656149364835),(891,3023207),(893,572017632728244265),(894,4685936919366223913033),(897,74961407666922430446207123),(898,3481963),(899,210562785607712),(900,140204377506014),(902,1116999371088609400),(907,3481969),(908,1053942376886517823),(911,126457461932231),(912,873798394140835894),(913,116561252991122),(914,8855365003568129228909),(915,127558852731075),(916,195719982325801),(919,3449209),(920,20871364656),(924,508963386701570089),(925,1058466322244468931),(927,210015244632151),(928,175925820317744),(933,69826236891195),(934,20670013481),(941,1121523314298650777),(942,1121523315104096440),(943,1040455772562374814),(944,117658147291287),(945,8670956121723435049160),(947,1080993118353457354),(949,8560329705973458780318),(951,9408839397119966609594),(953,1040455771756970130),(955,69823804938916539466498194),(957,117111478493331),(959,7248166932),(961,7583785001),(963,74962256293718162717081766),(965,1080993117480984771),(967,1062978719843754157),(969,968378385838825619),(971,999919528095285400),(972,1035941175671111782),(973,1080993118420090992),(974,981884784526155799),(976,127558852591811),(978,1004420376862843026),(980,1004420374849577106),(982,15772180658),(984,9482711950605160300746),(986,9371950409822120460434),(988,139652943757487),(990,108208232837426736717086790),(992,12101573059248231096345),(994,1720444882952609847),(996,16108044397),(998,1144016572147818555),(1000,13135198799643901100100),(1002,127008827916394),(1004,100065961246871),(1006,102266125508775),(1008,8707921669113622519971),(1010,127006881996963),(1012,1414285318093578275),(1014,8485961683952426385438),(1016,23623090193),(1018,2089281327771039405301756061679620),(1020,2089303612203088261587729672962052),(1022,2435154885656556208134),(1024,112161730027669),(1026,195728505659460),(1105,8523301092793580413097),(1106,972895730301067417),(1107,67103463590368790980288686),(1108,66527030820914),(1109,1053962722549629077),(1110,14462598659850004201478),(1111,9371950410921632088210),(1112,2089281327771555914135819929124868),(1113,8338914723447854104771),(1114,1040453574143418569),(1115,3113073),(1116,1720444884026351671),(1117,140202431078602),(1118,140203504918735),(1119,34156213174254881469030473),(1120,66527366266918),(1121,631416825583015253458940182582),(1122,3383607),(1123,3088695),(1124,3113005),(1125,19948899490252151832231940),(1126,1062978719374139562),(1127,1612350796187099174),(1128,167678476156932),(1129,216056987779076),(1130,23575750781114927538028548),(1131,62129655324720),(1132,15772475570),(1133,15705210989),(1134,11437445230550093021225),(1135,767593554413274295213503209522),(1136,3481957),(1137,122060489056403),(1138,116560446873659),(1139,140202162479263),(1140,3481959),(1141,9408794353975390822574),(1142,2089303614319446410256819423412228),(1143,8120582164),(1144,14020606473192546353310),(1145,1891640494879752254),(1146,130306826412186),(1147,9150548947991606624403),(1148,140204444623070),(1149,7382851658),(1150,1878123105101922411),(1151,1630365194897940522),(1152,129206173786275),(1153,210560637919257),(1154,1121518367436087446),(1155,195720318345252),(1156,3383655),(1157,8377204657113369460430432069058590),(1158,20670013476),(1159,113812272791734),(1160,129208187412678),(1161,25503285460),(1162,5172628537921050188437159993917508),(1163,1044962120432017571),(1164,108211478892380371997573199),(1165,986399931912011934),(1166,7969853728537095381128),(1167,1040449725718405270),(1168,20669939717),(1169,20671053829),(1170,8523817015),(1171,1153058408100200601),(1172,8855401018066731712562),(1173,195719982514212),(1174,71032767728592055201939643),(1175,1062978718501462174),(1176,13208364209366475857993),(1177,1148538315395580050),(1178,3383679),(1179,124808261599429),(1180,175929175679008),(1181,118761551257752),(1182,56629412716585),(1183,118761684787223),(1184,51509674140279809521450803599419424772),(1185,3137657),(1186,3407993),(1187,1720444884228071511),(1188,209465488818238),(1189,8120623140),(1190,125736255201705019729961010),(1191,70125667485961969869537416),(1192,2548021),(1193,140754602877135),(1194,140754602614959),(1195,1153058408234655928),(1196,1121523864994226360),(1197,3416445),(1198,3121529),(1199,13208364209366475923529),(1200,8855495625552529318092),(1201,1058466323385409690),(1202,1148520721666203798),(1203,7248166948),(1204,1747458785141719044),(1205,1860056470931521615),(1206,69827109306430),(1207,118478235595455469220659206),(1208,195720653889572),(1209,15704367109),(1210,1261042532360593416),(1211,170428463505446),(1212,170432825581606),(1213,2523141),(1214,2147688453),(1215,210015244378174),(1216,1245189),(1217,1053962723825197208),(1218,2629753),(1219,2629943),(1220,3088705),(1221,1153058409979510985),(1222,3514649),(1223,69827109437534),(1224,3416373),(1225,1720568580225490976),(1226,2629941),(1227,1153058409979633880),(1228,41376886793488085464959554867162308762),(1229,1477228511835529224),(1230,3137889),(1231,1044962122311327945),(1232,495455339551440964),(1233,210015244443710),(1234,1148521271623344282),(1235,1044962122311065769),(1236,12684984469),(1237,196819494158374),(1238,1612349146651091017),(1239,1612358493171146822),(1240,7584145476),(1241,25568886804),(1242,23891599365),(1243,7010591510958326538409),(1244,1049460773398061253),(1245,1080963974650716214),(1246,1720444883556876367),(1247,8080529691030267969683),(1248,153933305774088),(1249,1585407269318295584),(1250,122060489261253),(1251,16107839691),(1252,23892639749),(1253,8707921653169563066538),(1254,828762946816958503),(1255,1585329197550215200),(1256,986405429940093114),(1257,13355951675504417628234),(1258,1157564758922961065),(1259,1720444882482847799),(1260,210015244501047),(1261,188421),(1262,63477898215835742925400477146015645700),(1263,1085494518957547686),(1264,7748194936498261590724948776763396),(1265,999917328803635350),(1266,1144051209113419862),(1267,7859159740101682217107),(1268,1720477324451766366),(1269,1044962122311327951),(1270,1044962122311000227),(1271,70126220762173494508462216),(1272,59380205051945),(1273,991345),(1274,12618036868861838114889),(1275,3088492),(1276,991340),(1277,195720318345284),(1278,1040455772227027113),(1279,153933305790472),(1280,122060220710935),(1281,21475344409),(1282,193520355377177),(1283,3113067),(1284,170428463505430),(1285,170430141227039),(1286,11437373169107428753433),(1287,175924880646176),(1288,117111142981779),(1289,1261055728110739476),(1290,12617964804669589348377),(1291,127248002844069268709367830),(1292,170427993604118),(1293,1441321209710395437),(1294,21475229721),(1295,14499438098204019703812),(1296,113261375897751),(1297,824256599484973119),(1298,84633441413120924316418068),(1299,4685968424769788723238),(1300,175925820317721),(1301,129207516225731),(1302,13208332681418425950249),(1303,102265051635863),(1304,11437373171306787651609),(1305,117571246064808974679588868),(1306,1477228511432826888),(1307,968380583385440407),(1308,886441843404343959966637113382),(1309,131953878474810),(1310,1657386792527667248),(1311,1657386792662171721),(1312,102265856147493),(1313,8855473085561676562490),(1314,13208440772759500021833),(1315,8634112146777865838632),(1316,175930383753241),(1317,71032472540147332377280711),(1318,8634076146023695745218),(1319,1040455772025512105),(1320,1585329197550215193),(1321,4464575988282216226838),(1322,1040455772025577635),(1323,8892380108699918360762),(1324,9187302805307043135638),(1325,106665178718262),(1326,120410080764051),(1327,23891632164),(1328,1720444884228071518),(1329,130306155331784),(1330,1396185707433091094),(1331,74962034928263685992906778),(1332,1657386792662171689),(1333,1022436976006627531),(1334,1117005968963780728),(1335,1040435979809480854),(1336,1144050660901961848),(1337,1333127614860410888),(1338,999919526887252140),(1339,20669866004),(1340,11437553330685045260313),(1341,7010555477762724143267),(1342,3615985224646304251954),(1343,128658297348243),(1344,129758144553162),(1345,3449191),(1347,1724912745834659862),(1348,13208364209366475661353),(1349,1603409575146987618),(1350,1616862092798517335),(1351,4685968447312663076937),(1352,97318457401512),(1353,14027415752),(1354,195720318345257),(1355,6912581673),(1356,118761551200325),(1357,118761550553109),(1358,20669980708),(1359,4464621005034888495108),(1360,567644159131848319992754760666254707572740),(1361,208924256845950),(1362,1144051210657792216),(1363,3121505),(1364,542280003897311731716694786211),(1365,84632703417257186367586324),(1366,175929444253741),(1367,1616854396015837264),(1368,25568886820),(1369,999917329072120009),(1370,963877533245440151),(1371,22065442025292237247660036),(1372,2892119),(1373,1540340484101881943),(1374,20670750770),(1375,76775645018625510192038046),(1376,71335294326897291684176051),(1377,13135054675108634132578),(1378,69823399110542519071654035),(1379,69517920560245946945224748),(1380,9408839397119966642362),(1381,195720653922345),(1382,210015244632123),(1383,12101573075742046625860),(1384,1121523315976249510),(1385,1044962122310951075),(1386,1022439721631121555),(1387,128653061865505),(1388,34156102471267492534231062),(1389,8670969634168966987923),(1390,837767947586076827),(1391,210015244574767),(1392,8121098285),(1393,3416301),(1394,202317723713616),(1395,9187523502580377649304),(1396,3800470670434248237076),(1397,3449189),(1398,1441268440266637425),(1399,15168135351),(1400,74962256289192570508345464),(1401,1657386792527724585),(1402,631413500704902362058968023198),(1403,9408681751339450286230),(1404,17114579007),(1405,562167573737144375381204210022444532023300),(1406,981904030073552968),(1407,128656686538949),(1408,59380540522537),(1409,15705358435),(1410,999917328065355935),(1411,9408956492909703970936),(1412,1153061706769293471),(1413,59380540563497),(1414,136903627808916),(1415,12483739699),(1416,9445818460806795616425),(1417,140754602647727),(1418,1396148323769270310),(1419,170428262178854),(1420,1153058407294771353),(1421,1657386792460804169),(1422,1148554810352271576),(1423,1144036913717919918),(1424,596758434119163686108693807280),(1425,1878070867561734170),(1426,8523251547150365376681),(1427,13135541006138928824324),(1428,11252865191024542220294),(1429,7584202800),(1430,1053955576127045789),(1431,6789163017631221293095),(1432,140202431144126),(1433,972895730502492310),(1434,1058450378654703779),(1435,1720444883825385566),(1436,8523751527),(1437,927846539149631651),(1438,14228349077),(1439,13208377722364716834889),(1440,12617996332614753345561),(1441,1396146124410462255),(1442,93700606277036640299704379),(1443,62129789829200),(1444,3468379737511575207961),(1445,25502294123),(1446,21475319839),(1447,210015244181535),(1448,14094708658021262049327),(1449,1067481766225600674),(1450,132507057873052),(1451,1004406083547447455),(1452,129207516225743),(1453,13758865564),(1454,8523251548799699968169),(1455,7584145455),(1456,1603421121025130564),(1457,986391134409572499),(1458,9150404781670064939034),(1459,139653681234029),(1460,210015244501051),(1461,1035950524204638402),(1462,111230030598389572188110872),(1463,972895730032459922),(1464,1085494518957547718),(1465,8670879544034813395106),(1466,71032767597954677370699924),(1467,9408794353975390855342),(1468,8892389113697800577180),(1469,927843789497942074),(1470,25569361961),(1471,128655075156022),(1472,12617996332615760011289),(1473,991339),(1474,1053948976305422457),(1475,1117021363468779666),(1476,70730241049213777948926099),(1477,34155142983842989260980228),(1478,8375794705192021311634),(1479,1720444884026638391),(1480,8707921659766834151599),(1481,1396149973305188390),(1482,139652608213087),(1483,27986313428),(1484,15436775523),(1485,38387010757986372278476850),(1486,3456766605433942619773933980811573315894378502),(1487,25234964698),(1488,229254751731771),(1489,2941249),(1490,1153058409308397769),(1491,1144016572148334655),(1492,60450460368278315520409607),(1493,855784546460033047),(1494,2892057),(1495,1153058408100192409),(1496,1153058409979633848),(1497,1022421581367271574),(1498,140202430947487),(1499,4685968447312394436646),(1500,135122833838874642),(1501,14295793685),(1502,11806997171151514878006),(1503,3137857),(1504,69824827342873),(1505,1080992566852010065),(1506,487301465229098891434045356416121683705860),(1507,7932955736791659724953),(1508,819742003801809045),(1509,999917878961954969),(1510,999917329071923353),(1511,13245735139547535523876),(1512,1261048030589820950),(1513,15385557452097843511337),(1514,1040456319767822376),(1515,1153058409375523029),(1516,59485042114989304906479123748639342596),(1517,25636626463),(1518,1121514519010205719),(1519,69822948122649),(1520,196266181296148),(1521,20871340073),(1522,128657827389637),(1523,900812292034797608),(1524,8634112156673470488634),(1525,7933005284633897877655),(1527,12101424440460393652249),(1528,11031504262140027600902),(1529,2629947),(1530,69826236604441),(1531,17113538623),(1532,15705211001),(1533,21542354964),(1534,75264192528649149941842056),(1535,1153058409308299417),(1536,1153058409308414153),(1537,1585336893124976672),(1538,10403119253),(1539,1144042962440544359),(1540,14899961883),(1541,11585555197807559139378),(1542,19864559633),(1543,15168135331),(1544,69823399079013472785457310),(1545,571994494771393794046346641558),(1546,1144046254264148023),(1547,1085494518957662409),(1548,1477290084553793604),(1549,855785096552505507),(1550,1121518367435841689),(1551,7158196988744320671892),(1552,162730472685576),(1553,1540282755446284355),(1554,19864559623),(1555,1540282755445907475),(1556,9408897926320587399322),(1557,762591013652718348898370895876),(1558,1040455772025577647),(1559,9187478464378637303832),(1560,127558852436134),(1561,1121515618521759768),(1562,14698496159),(1563,130306423758996),(1564,9150639029325103300719),(1565,140754602909911),(1566,1540282755445858323),(1567,1941625),(1568,1623493640614551035908),(1569,1153061707037728931),(1570,120410080477333),(1571,7932955736241568293017),(1572,8523595835),(1573,12101392913613734617113),(1574,15772041379),(1575,15772082339),(1576,93696436884974090131488793),(1577,238052790722585),(1578,210565000028185),(1579,12684927138),(1580,15168102547),(1581,218254668898322),(1582,1044962120968814750),(1583,9187478468235586347160),(1584,9371999941715869622344),(1585,72544109439017634902868104),(1586,115158154280077014451281970),(1587,1540282755446251587),(1588,29058646041),(1589,25568985113),(1590,812158186901944585047675273270),(1591,13624737989),(1592,93700237486280254487330902),(1593,1400681610680279065),(1594,25502294061),(1595,13577312604387119833129),(1596,1121528813870317752),(1597,15237506057474258165830),(1598,63145266638912013893827357678380302340),(1599,1720444884228071486),(1600,23891632169),(1601,3137643),(1602,1058450378587398298),(1603,15532653962653610991689),(1604,884777),(1605,231454781825065),(1606,9408897946114548261011),(1607,34155032316881648364863492),(1608,69521462848593782441025686),(1609,9371999949412451016790),(1610,69825297047593),(1611,70125667436420724566597785),(1612,115465033918152339079446559),(1613,127242135901217813786836996),(1614,20669734931),(1615,9187518980837935972488),(1616,1540278906216013846),(1617,1044962121036144806),(1618,1085494517682479270),(1619,3473516),(1620,7248560196),(1621,75264118773204100748845256),(1622,20670341156),(1623,28253716516),(1624,3023205),(1625,62129789820969),(1626,129207314702509),(1627,8486502193434690511048),(1628,1603400228894769250),(1629,196819494387719),(1630,28253716521),(1631,855786745484386458),(1632,9371630605862884007959),(1633,12617964803020321906713),(1634,209464213651524),(1635,1035945575865442501),(1636,14497259541),(1637,954865387798782015),(1638,136903627808837),(1639,31133455808773400576704534),(1640,15906717853),(1641,14698537114),(1643,1121515067961442473),(1644,75264229494198190269325506),(1645,115152877705071522039775236),(1646,62129655234601),(1647,1441214007125401641),(1648,3440748),(1649,76775312801574203954585758),(1650,1153058408301404313),(1651,8120680480),(1652,1004406083547381919),(1653,7969961822627082551445),(1654,1396185707164614694),(1656,69824827318297),(1657,1062977619862683861),(1658,1117021362663522410),(1659,1058459173606678686),(1660,140202632208559),(1661,1612358492499599401),(1662,14094708658021262049311),(1663,117572721930475793989894150),(1664,616564568016525613482655465634),(1665,1585314902892421152),(1666,1121523315305283753),(1667,175925820317728),(1668,1148554810352115913),(1670,13208364209366475989071),(1671,8670825501388973662362),(1672,1044962120431952041),(1673,21475221543),(1674,1657386792661884969),(1675,1148554810352263384),(1676,17181958207),(1677,1121523865061089449),(1679,14457038087290613236432695419927052292),(1680,21476401177),(1681,3121473),(1682,2629740),(1683,69520023853916902279889046),(1684,140202632241335),(1685,131954214576300),(1686,210015244001311),(1687,140202431078590),(1688,1062978719844098255),(1689,314460346356466018153876471812),(1690,23575750781116576805470212),(1691,8560118005452407636007),(1692,21476286526),(1693,195717969240100),(1694,1720444883825385534),(1695,108202661326189092441350185),(1696,1720444883556819023),(1697,59380540596265),(1698,38386899861328254300372996),(1699,1085494518957400233),(1700,1121513418693992617),(1701,3113197),(1702,1062978720179380399),(1703,66527634931753),(1704,8523251546600273993878),(1705,10330568524683647590420),(1706,20669980692),(1707,1148524568480202803),(1708,7158066364011812626543),(1709,8080529691030267969695),(1710,129208120033446),(1711,9187446939738250166418),(1712,981897982089142466),(1713,527423211087881405179851079816),(1714,959377234703122578),(1715,130305551278274),(1716,103914050592914),(1717,616564567499791583493427069064),(1718,1121518367436087494),(1719,20670423139),(1720,3416177),(1721,927841590474686518),(1722,1044962122311000233),(1723,1085494518957334697),(1724,28253388836),(1725,8892371093253722284185),(1726,136903627808964),(1727,122060488827027),(1729,140202632241327),(1730,114850830762647346894389252),(1731,136901614297225),(1732,29058646064),(1733,1153058409375260841),(1734,1153058409979240617),(1735,1603450796698271764),(1736,9187546020030839234732),(1738,15167824019),(1739,226505704210464),(1740,77682376290325531360313508),(1741,8523224525002509721750),(1742,8560095491302897246344),(1743,8892393620597372215465),(1744,9408879910273146044591),(1745,1040449724912836774),(1746,127008827957394),(1748,72544109294885952004866184),(1749,963883581633183830),(1750,8523364145386782736542),(1751,129758144454851),(1752,999917328065290387),(1753,1144027566728003710),(1755,77077544400615590856155311),(1756,127006881923235),(1757,1040449724778561682),(1758,1040445326866325670),(1759,1148531167764930743),(1761,7010587004609718722710),(1762,14020966815028738326553),(1763,486422848576307226),(1764,1148540514955804839),(1766,122060489056415),(1767,117111142686770),(1768,128657558904986),(1769,117659959255191),(1771,8855473093253559672903),(1773,1080992561550344260),(1774,140754602909903),(1775,15168135315),(1776,1062978719373877406),(1777,111230030895670034722897974),(1778,1144050659156230239),(1781,67405695090315592111341726),(1782,1144046261109653599),(1783,15503605923),(1784,1035945570563047519),(1785,1711499815232036966),(1786,1035927978377003071),(1787,927837192025522216),(1790,128658297225315),(1791,1441278334797135934),(1792,11806952127454969118782),(1793,90717830266948),(1794,837769594772381754),(1795,172627486793754),(1796,1053968767917170756),(1797,71333560125763489681965218),(1799,7896044216645155479575),(1800,13208440770560141221967),(1801,102265185853589),(1802,1080966173673971770),(1803,1144046262184001594),(1804,1144046262184001704),(1805,1148531167496462499),(1806,206725233705086),(1808,1062978719843868847),(1809,115461787800176899405111358),(1810,120410080755861),(1811,1144046258962169919),(1812,8633995072433504403602),(1813,963883583378350277),(1814,15348663965051882291255),(1815,122060489089183),(1816,14698406047),(1817,8228225251256720482498),(1818,39881586526911833660153123659926192186),(1819,15503679651),(1820,9371999958213309300862),(1822,25503334634),(1823,8670956121172135600275),(1824,139652205330600),(1825,1715933587616620617),(1826,16108044409),(1827,1711504213950677112),(1829,8634076146023091626146),(1830,1040455773703495846),(1831,11585672273259821252634),(1833,208923317289062),(1835,74962256307206964856209434),(1836,9187478466035421986971),(1837,59377789132826),(1838,208923317321940),(1840,139650460352638),(1841,1080992565644075062),(1843,1148538315999994054),(1845,70730646769477212393259070),(1846,1017932277471527099),(1848,77077249234685017944711326),(1849,8707723493685574607012),(1851,7600896323567142273179),(1852,71032361864182091096711346),(1855,77078171639458092874580036),(1856,1062978719843737773),(1858,122060489162949),(1859,8707921655367713792146),(1860,777516413555755586005349187610),(1861,1117021362931957880),(1862,1603410122418716726),(1863,70730757616601235317104826),(1865,71335294313378246397517979),(1866,14094366432287129591914),(1867,140204377505982),(1871,131956832108671),(1873,1148546562538381466),(1874,115461787647030320134602846),(1875,963872583362273338),(1876,1035930177400258623),(1877,3023177),(1878,106663500800151),(1879,1080966176425631856),(1880,15238064573654959644766),(1881,7600914343464887763102),(1883,14094393464882962882654),(1884,62129319665705),(1885,954855487563423803),(1886,1053962722549907605),(1887,140204444623038),(1888,1387235140342431803),(1889,1891614110291845214),(1890,8523251547150365376687),(1891,8523413682234777297042),(1893,986407079945781434),(1894,8523323606392395554974),(1896,986392234793730203)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28f40c6803d165d 0x1c5c4b883b51356 0x1d1457586b11506 0x15141c485cd0e86) (w 0x2a16439885b085a 0x2a22597ce1510b1 0x21da37bca690dee 0x16ec2ee440b8816)) (q (w 0x226a544c593196e 0x145a5f6c5610ab2 0x20bc6eb8843098a 0x145e42a887f112e) (w 0x386266ac26503a9 0x3abc44f4cef8a1e 0x102e52b840a9a17 0x121c242871f1cb1))) (q (q (w 0x2a16542886a9a3b 0x212a6c0c51505b2 0x143c6c9c8731d76 0x306a6c0cd811b4f) (w 0x288423285bd066e 0x117c1ca83910bba 0x51c23780df01c2 0x295c6c085931512)) (q (w 0x2ada0a3c40b0b26 0x32a4657877f0122 0x216c45b868b0e86 0x1de43f387b31072) (w 0x212c25e8545161e 0x102e0a38a5710e6 0x212c41281ff1071 0x143c439854503ff)))) (q (q (q (w 0x51c52b840b0b26 0x1d5c6298818828f 0xc542f48e23175e 0x327468f440b913e) (w 0x181c6818b4d0326 0x326c33886a10dca 0x1d241458b5f02ca 0x21a440e87430e8e)) (q (w 0x1e543e788031106 0x102c2a28b390b9a 0x2cbc25e85e9175e 0x102e2c9814714ae) (w 0x121c3a7810f1645 0x227c4218ded0f8a 0x22c424a8456956f 0x10e421d856311da))) (q (q (w 0x2a0c350895f1472 0x17341c487430da6 0x200c4418869108e 0x2adc2a28b390f2a) (w 0x295c5978b0f097a 0x2a344d7440b8816 0x11e460249af8712 0x28e6243843f088e)) (q (w 0x1f8c31083130d75 0x233c1c48415040a 0x19340db84e909ce 0x10ec2fb8a1f0cc2) (w 0x64c0cd86a10872 0x844b88cbb0516 0x2bac54182490d0a 0x17343a187450e7a))))) (q (q (q (q (w 0x6de2a284bd03ae 0x22102c5f10bc5 0x81420540098326 0x14dc6794249828e) (w 0x102e42a882f1a86 0x1d0c5758a8b087d 0x151425e84750b9a 0x11d4287840b0b26)) (q (w 0x164c52b81470492 0x102e1a884448493 0x164c0a38cab0491 0x10562c98a5719de) (w 0x105454489b9087d 0x164c0a3824908d6 0x92675583b4828f 0x21ba20ac73112ed))) (q (q (w 0x37c45b445f1828e 0x143c39e89351956 0x164c2a280010b9a 0x22542f8889110a2) (w 0x17c20a3ca57028e 0x21f20a3c147040a 0x2d12102c8271966 0x20bc42a889117c6)) (q (w 0x38044ca8ec08b27 0x21ac25e857c8be3 0x33c4407457d9096 0x198643b864d90d6) (w 0x11cc467c2dd0b91 0x1d3c4f08b689373 0xbac6e386870a96 0xa2c18a8487021e)))) (q (q (q (w 0x212c3bc87e70f66 0x8aa4f0c86f10ee 0x1a8411540038006 0x2a2623d85c894af) (w 0x2a2e0a38473196e 0x12e24f0c8f913c1 0x287c5a68b8b12de 0x280c0b2819b0326)) (q (w 0x203c4b884390876 0x2bac35086e50c0e 0x1d0c3a387491512 0x22dc1458b5f150a) (w 0x21ac4398d93097a 0x212c3bc87e70f66 0x2a3624a88ac9513 0x21bc4f081471511))) (q (q (w 0x135c1ab80089513 0x19c43508c9d12e2 0x2a2c3a1880f15d6 0x151425e88b70516) (w 0x212c3bc87b310e6 0x21bc544844b13c2 0x2394634880e8013 0x22dc16c82dd0e92)) (q (w 0x2a2642588731b26 0x264f0800910de 0x27863a486071451 0x2a2e43987831049) (w 0x326c4d5818d1a6d 0xa445184ab79506 0x280c591c9871463 0x23944358839101e)))))) (q (q (q (q (q (w 0x2d161878808965f 0x1c8a5f1c90f0bc5 0x84c39e4c1b853a 0x268a629cdfd1cba) (w 0x172a5dfca49177e 0x10ec51945cb85ba 0x21c47218e5c9467 0xae45de4c6990e6)) (q (w 0x1d0c3a4867d0c0e 0x9d420a4bbd8b9a 0x190c0884415835e 0x280c4c3829499df) (w 0x20e4435880f1a3f 0x11845f5845e9a6f 0x29244064beb88de 0x36d60488e889b03))) (q (q (w 0x64c5198629015d 0x16cc3968991121a 0x12441f14dc18876 0xd6e351835b08a2) (w 0x6c62b281b109cd 0x339a248c00910e9 0x17ba189c31302c6 0x234c30888ad0362)) (q (w 0x139e1af8d608363 0x38ca1f8c07707e1 0xb9c3e64ce7884a 0x2de62678b788f9b) (w 0x2952608c1cf1821 0x9046c84a558996 0x36460ad8e709ac3 0x238a176c28b05d9)))) (q (q (q (w 0x13845f64c8d991a 0x304e0e78c1297db 0x12126e3c28b0efd 0x3c3924dcb8942) (w 0x230e25488c28e4b 0x13aa119c0730465 0x132c05f44eb9442 0x310600d8c40817f)) (q (w 0x3b1a55fc00f157d 0x126c0c84dd58b52 0x2c9e0108b268323 0x10fa299c5cf0a65) (w 0x1fc43634dd99d1e 0x2a860188aa08d8f 0x2dd25f6c57f17d9 0x56c1194b75899a))) (q (q (w 0x36de19b8db68467 0x3752620c07f1881 0x173c7114dd58542 0x358e0228d629bcf) (w 0x241a309c5730c25 0x29f22a3c5470336 0x2bd2483c4390716 0x7fa57ac9551886)) (q (w 0x167c29b8a631632 0x14242be41ff8b32 0xcec12f81ff0a16 0x17942ef8af5165e) (w 0x12c20ffc4a5094e 0x190c2118111026a 0x89c08786110916 0x256c343843b1c0e))))) (q (q (q (q (w 0xc543a8874f0d42 0x1f9c435877916d2 0x15f6145848f10ee 0x12e20ffc84b03fe) (w 0x203c0b28b4d1716 0x135a57ac7b30ef2 0x80451986a506aa 0x2bac38289d30a4a)) (q (w 0x1d0c3a2853b0ab2 0x314c72e8c6910e2 0x1ecc3bc886b10e6 0x181c0cd8af48403) (w 0x1d1c3a48caf0dca 0x22dc2a28b5f0e86 0x12e455385cc86ab 0xd5624783548a4b))) (q (q (w 0xf741b28403016d 0x11ec022836b07b2 0x15145428ca91b4e 0xd964398a891b26) (w 0xa8e00980150545 0x21cc100836506a9 0x212c2be84a503fe 0x80611c859c83ff)) (q (w 0x362a0ffc1ff0921 0x64c2fc43558a1e 0x1b321b2ca9d0552 0x3436b440392aa) (w 0x208a248c00b001e 0x2522bec8370e72 0x7fc43740958016 0x167c531859883ff)))) (q (q (q (w 0x7fe5cc81fe8bf3 0x21d2531c50b0b95 0xcdc75f41ff83fe 0x2a265148810950b) (w 0xb4c166829d01c9 0x176c759847b0386 0x143c1aa82d90b92 0x28c433c8d5281cb)) (q (w 0x9740ea435582ca 0x2e6a0eac1fb03ee 0x2ddc2f046798522 0x1b2553c5e50a3a) (w 0x1d3a57ac3f5042e 0xf7c47d48fd91fa 0x2cbe43884850ad6 0x301c4388c830e7d))) (q (q (w 0x3d607a85cc9733 0x377455384a70129 0x16b40ff851d0bca 0x11ec28485c8954f) (w 0x1c8a603c2db1737 0x238c51585370cba 0x124c41c831b01ea 0x4b4391465d90d6)) (q (w 0x314e4d1830d11c6 0x378410b832f1ab5 0x173429b88e30e46 0x1eb4629874f12b6) (w 0x21bc5cc865d0532 0x21dc2d681ff10d6 0xc6c52b465d954e 0x19c41b24a578512))))))) (q (q (q (q (q (q (w 0x1d4421c843b18a7 0x18fc18d8a571206 0x1f9c3bc88390512 0xb640e94a578f66) (w 0x295c14c82cf05aa 0x21bc25e8b99190a 0xb520e9c87710d6 0x266614c82cf1332)) (q (w 0x2d5c65f89a90151 0x56c0e94b578542 0x1ee4258815502b2 0x16b40ff8aa70cba) (w 0x1eb452e807083a7 0x295c1f982991202 0x7fc43784bd1732 0x2a9c43b81d30b5a))) (q (q (w 0x158c31041d390d6 0x10ec3fc85f709ca 0xa2450586a10872 0x21da32eca830cfa) (w 0x129c0724a579d3e 0xe2442d8d291a5e 0xb641d681a51356 0x64c32e88390662)) (q (w 0x2a0c65e8971104a 0x22dc5af874315d6 0x21ac3d987e70ef2 0x2dda4b8c545097a) (w 0xfd429a4aa78666 0x85429584cd16bf 0x21bc4b888728a57 0x229a4b8c5ad03fe)))) (q (q (q (w 0x143c46748a787ea 0x10ca23dc47b16ef 0x10ce03984a7114e 0x10ca4b8c1d312e1) (w 0x30a25ccc121190a 0x14ae29582a10246 0x295a614c3351731 0x31620e9c1d312e2)) (q (w 0x2abc59f497194fe 0x296259fc559085a 0x30343eb4a598532 0x31a60b184b8981b) (w 0x1a6438b84b30b11 0xcd42f044b3869e 0x1b34641c4a70b13 0x206428e85e51bba))) (q (q (w 0xe2c1ac84e49953 0x1f061c487c086b3 0xb322c5cc8f0b15 0x10b42c54d8b8532) (w 0xc5c136834c8b17 0xd3665f821a84db 0x28846b98a5b15ed 0x1e6257bc66f001e)) (q (w 0x364e2958d2f1732 0x14ac6978b991b55 0x23d647a85569b4f 0x14ac0068e1b1731) (w 0x17662b085d89bd3 0x36aa6fccd4513b1 0x14742f28ddd1906 0x37f62498eb69bf7))))) (q (q (q (q (w 0x380601b803905a1 0x258c706c67705a1 0x1e4c09180df065e 0xb643d684cf1c02) (w 0x170a4b1c29915de 0x2cec6934e158a1e 0x36c16d8bc7093e 0x23d270fc299183a)) (q (w 0x9041854e238482 0x38ce11f81a28483 0x11841b187d90919 0x4c405d4e3b88be) (w 0x37c19680a905fe 0x2cda05dc1231c3e 0x207a4cec4b9133a 0x32ce42088431966))) (q (q (w 0x26de14c832d136d 0x37ae24f84a31bd5 0x218c40b85811059 0xd844a74e43912e) (w 0x61416a494f87b2 0xbc44394b8d971a 0x116c3378a5885e3 0x12e2724c49f0946)) (q (w 0x121a5e1cad71786 0x2d7c0374e518fb2 0xa6c14e834104c6 0x95416882d30b52) (w 0x1604405425588b6 0x335a22dc8491042 0x19bc6d44b5f85b2 0x212468a88209cab)))) (q (q (q (w 0x397e501880e9cbb 0xc6c15c4ccb9996 0x1d5c3038cca9ccb 0xf6420080b69997) (w 0x394423040b787b6 0x39be481880e9cd3 0x2cbe0e98963165d 0x2cbc16c89b71c91)) (q (w 0x295c28582d90b92 0x752597c86f03a6 0xa7c62641d58342 0x15dc0cd8df8989b) (w 0x39bc11585d51936 0x203c41c885b0636 0x26e43bc87e70f66 0x295c437850b03a6))) (q (q (w 0x1192597c877165e 0x38ee71d8e4991c6 0x2cce5b780e31665 0xc342eb8e6f1071) (w 0x123c2518b331c7e 0x26e44b18c4d1c76 0x295c2858b2f08de 0xc6c737496383a6)) (q (w 0x123c437883905ca 0x11bc4dc8b5f1cd2 0x74c52b850b165e 0x74a172c87712c6) (w 0x325441c49639a3a 0x387c4b1848f104a 0x8aa4b1c1d305ca 0x1c8c64d8e3f061a)))))) (q (q (q (q (q (w 0x1ecc407885b06f6 0xa643d687790fce 0x8aa597c1d3189a 0x216c1bd831b1936) (w 0x1f9c3d9880f1072 0xb944b18b2f0ef2 0x244c0cc8cda965f 0x216c3d987e70ef2)) (q (w 0x2cbc172880f104a 0x37aa4b1c87712c6 0x1eb45f588af0176 0xa640e9846f189a) (w 0xfe41fd8bfc8177 0x2e3422e8485138a 0xe541c8803b1676 0x361c05d894f00ca))) (q (q (w 0x1724172829915de 0x258c2378a570a12 0x153451b40bb83a6 0x5fa2a6c9c508c2) (w 0x20920bfc4cd07ea 0xc3441c85d703b2 0x2ba442348af9c7e 0x2ac45788951066)) (q (w 0x118c05484bb06fe 0xa8409180d70b56 0x1534247817f16de 0x2ec17282df189a) (w 0x11bc52b85090b92 0xc0a0bfc1d312c6 0xc2471c42198432 0x2ee05d82e502fe)))) (q (q (q (w 0xb520bfceb10e79 0x9542e442e58b52 0x128c24f850b05b2 0x95405d8e4084ab) (w 0x74c05d800914ae 0x244c0bf887684ab 0x2ec004848f04aa 0x21dc66589e882ff)) (q (w 0xc2628589b884ab 0x208441a81d913d1 0x9541848e6102ea 0x242478a5702fe) (w 0x7e205dc1d30176 0x3aca0bfc27d0386 0x38345e342558682 0x335a2a6c0db05b6))) (q (q (w 0xdc23348af88de 0x1fdc46a494f8076 0x224b1c7890f86 0x74c05d84a11a52) (w 0x74c05d84a11a3a 0x28841998b30946f 0x399c230839511ce 0x12840048a3708de)) (q (w 0x229a004c1d30176 0x1b205dc07300ea 0x2ec09088e3190a 0x211c4dd883e8177) (w 0x28de696834883a7 0xb3a118c23110f5 0xa6416c8a590cee 0x2ba628a85c294af))))) (q (q (q (q (w 0x682597c36b09b9 0x8e417e4b3b847e 0x1c625c6c281045e 0x1d841824bc78a7e) (w 0xa844df4bfd85aa 0x32566f9888e937f 0x8642aa829f00dd 0xc1411c8ed09997)) (q (w 0x2aa614f8aa905fa 0x295a4dbc2d9136d 0x31844304a579442 0x26de4db8a5698c3) (w 0x1e646fb8415002d 0x386c57b800f0016 0x105619a8333061a 0x5c25e85450ded))) (q (q (w 0x3c00587991bee 0xcd41998e1b15ee 0x295e5808df68def 0x1c8a66dc42109e5) (w 0x37ce2658d1d8992 0xf5a5aec2d916b9 0x392c01d8023138e 0x21da706c8e3090a)) (q (w 0xbc443888730ab6 0x6046ad8c5c85e3 0x21c20e5c4f50396 0x238c6f94d5b8ab6) (w 0x1dda71cc0091c3f 0x4b401d4e3b8742 0x2405d8a2b0eee 0x37542d54e4191c6)))) (q (q (q (w 0x13da737c0091ccf 0x3c1788505038a 0x2473784870242 0xd8c24242f19c82) (w 0xbc617883a11c83 0x140c27983931ccd 0x238c6f9800905e2 0xa2451342f18012)) (q (w 0x246c2424a278636 0x399c737c07700ea 0x1c2733c2f10012 0x39c626484cb11c6) (w 0xbc600482f11cce 0x2bbc14f8dbb1cb1 0x132c4a74e598b56 0x238c2438e590992))) (q (q (w 0x3c006894e9cb3 0x2472c82f09ccf 0x22ce1cd88b285e3 0x121427983630075) (w 0xe401d84f69cb3 0x2427e8e5889ef 0x37340064e5991c6 0x2427e8e59085e)) (q (w 0xe6c60780709cb3 0x13f46f98e5909e6 0xbc617888e30012 0x13d2607c26509f5) (w 0x39d66e68e598cee 0x38ea73dc2f10012 0x4840918a2b129e 0x38ee0048503090e)))))))) (q (q (q (q (q (q (q (w 0x1d7c3b98e7314e9 0x121c090812305de 0x15441788505033e 0x29d60048e7b1c76) (w 0x347668e331a99 0x141453a80091b9a 0x2932719c0091cf6 0x373476681a300b2)) (q (w 0x29d471980150012 0x38e40048e7b0a0a 0x16ac1f780708347 0xfbe17881a31bbe) (w 0x121453ac42114a9 0x1d417880090686 0x39c41f781a300ee 0x39d20d1c0090346))) (q (q (w 0x68c178800909fa 0x12341cd86e687df 0x13f41f78cdb09e6 0x2d6a6efc0090346) (w 0x338c27a4b5b80ae 0x377c21783ef00ea 0x240d184fd05e2 0x1d9a0d1c0091c3e)) (q (w 0x14ba178c77307ea 0x1a821f7c20f0a9e 0x137657584dd054a 0x20723b3cd5b10e5) (w 0x338e4418847052a 0x14142d58aef00f5 0x1dc726842509e6 0x13d26adc1a30012)))) (q (q (q (w 0x14cc43b4ddf84c2 0x13d2299c73d126a 0xd8c61a4e1f84ba 0xd361a683049c67) (w 0x4840ad8e331baa 0x246ad81a30ebe 0x39644df8dba9bab 0x375403987b91bbe)) (q (w 0x356c0d1800909e6 0x5640ad8b569bab 0x38e61fa8c3496af 0x68c0908b5709ee) (w 0x36ea71dcdd50012 0x12c42798e591c7e 0x68c0048dd51c76 0x36ec2794dd59ab6))) (q (q (w 0x14cc2e64e3b8962 0x14ce2998e3c9c7f 0x120c1fa8e231995 0x388e6a682150a6a) (w 0x120c18282991c7d 0x303c4df806f06d2 0x240d1848f0a22 0x11641ce8e6c981f)) (q (w 0x68c258875f181e 0x14ca607c0091ab6 0x15440088c0f0466 0x37540d1848f0f92) (w 0x2d5c71c806c8a67 0x14cc711875f0242 0x38dc0048d5b0346 0x109427945338012))))) (q (q (q (q (w 0x303c0098e3a981f 0x377c4df4d5b89fa 0x39646ad84f70016 0x13ca6adc4fd181e) (w 0x38cc004853309fa 0x356c0908b5709ee 0x2429984fd0346 0x356e5cb874e96af)) (q (w 0x10bc006815b0395 0x13f46078b57053e 0x14ce0d180090a66 0xd32217c42f0019) (w 0x2d5e039806d0542 0x2822607c3430699 0x2e226eac7510cfa 0x377e10c8b8996b6))) (q (q (w 0x37cc0918c0f00ee 0x131c26584c90b52 0x13e2711c0090a66 0x2d8c3da4e33839e) (w 0xcb456247b58f72 0x1ed424f8df30016 0x14cc26584c90346 0x2d5a3dace230012)) (q (w 0x131c3da812102b6 0x68c29984c90996 0xe6c27941a38012 0x14cc72c85e28a67) (w 0x68c0048d1d09ee 0x11fe23f8ae689ef 0x46c59e81670209 0x14ce2df8102820b)))) (q (q (q (w 0x2403889c51165 0x238c0d18d83012a 0x1ed600488e31a3a 0x1e82562c0091c6e) (w 0x34760378b638726 0x2b142528009012a 0x53c2994df38346 0x11fc08d8b3d020a)) (q (w 0x13d40e2804b0916 0x1e842ef84c906c6 0x2404a833300de 0x12846f980e9094a) (w 0x72a082c1a3158a 0x72e265829f1c36 0x86423fc52b1711 0x4c15081230016))) (q (q (w 0x240e581050a67 0x4160d18ac5094a 0x209442d8581101d 0x16ec2de80b910e6) (w 0x123c04a83330bbe 0x140c282804b094a 0x12840748009020a 0x1f9205cc1a3158a)) (q (w 0x3a600a800d0742 0x2b1425285330171 0x132427a40b98346 0x129457b806f039e) (w 0xabc0d1800909ee 0x16f42ef41058172 0x129457b8da109ef 0xabc00481050f6a)))))) (q (q (q (q (q (w 0x68c05c83310532 0xeb427b84f4820b 0xeb619884cb039a 0xbfc252847f15ed) (w 0x414009812311c6 0xabc14c8331075a 0x2e60d180090172 0x179428e8ddd18b9)) (q (w 0x68c00480b909fa 0x48425384868173 0x13e205cc1a30172 0xeb601d81058072) (w 0x13ca23fc36309e5 0x13f462e44f78742 0x31c0288a2c8a67 0x257a028c389035e))) (q (q (w 0x154400847b5955e 0x145e28b88908fcb 0x3852557cea3088d 0x2ac5574ac588ea) (w 0x378c3458dc7021e 0x38d42e687450e2e 0x2cf63e4848f0942 0x33ca5c4cd690601)) (q (w 0x1f942224da18aa2 0x143c16f4de38b86 0x2cf423a85c30b8e 0x10fa59ec3370666) (w 0x11e46f18df39d7a 0x17742ef8333167a 0x378e2278010967b 0x2cb270acec110a1)))) (q (q (q (w 0x111c712802506ce 0x38921b3cde314fe 0x4421a844707f6 0x20fa53fc5f90b3a) (w 0x205443d885106aa 0x2abc0508024965b 0x16ac53f8cd115ba 0x97c2fc807306ce)) (q (w 0x2cf46848b131d7e 0xd9c23c8dd886cf 0x2c4c75f825f0bf2 0xcea1b3cb3d1a12) (w 0x29fe47c85df094e 0x29fa557c9871405 0x16941a24add86ce 0x261c1a4434580a2))) (q (q (w 0x340c45849878572 0x29f4369843b0dc2 0x123c22b8b49120e 0x261c18683190bc2) (w 0x5941c484c51aae 0x31c36d8019006a 0x3c005800d0922 0x2bdc6fd8ca90f32)) (q (w 0x15fc1b38add1906 0x10e461545e19a12 0xa2c33886a1193a 0xd450184c50d2e) (w 0x37dc36d80190056 0x2c3668dab16f6 0xce46df85eb0f32 0x2bda483c5df061a))))) (q (q (q (q (w 0xabc6c689071906 0x2c722f0c3670bc2 0x30ec2f084791bb2 0x1b6c29f8b00920f) (w 0x3c0068df71aae 0x241c64180650f32 0x30ec2f0847919ca 0x349450145e186ce)) (q (w 0xcec5d7853b0d9a 0x143c37b4907861a 0x2b6436b84750b86 0x5c2ac86cd018e) (w 0x1e64007800b001a 0x339420a46d795ee 0x5c48386d708f2 0x2c0068dab0db6))) (q (q (w 0x30ec24784a7001e 0xd9c2f085dd0bbe 0x178623c8ce486cf 0x14d21b3cddd06cd) (w 0x201a36bcc6f089e 0x1d0c6358aeb152a 0x21241a2880a8def 0xd1642688351042)) (q (w 0x11e459686f70b99 0x1b5c21f84470156 0x98c12f83810a6e 0xc3461d8ddd14fe) (w 0xe061b38d090bbe 0xd40cc8c9b0d2d 0x37dc50180190056 0x36fc20184910016)))) (q (q (q (w 0xe0419b8baf1886 0x23e42538d091bba 0x26aa1c0c5df061a 0x6bc4bb867f11d2) (w 0x12443cc8df70712 0xe0428e8dfb15ee 0x129c61d8d091bba 0xe062ef830d11f2)) (q (w 0x5940638d57130d 0x3c005800d1ae6 0x11e413e86cd1b56 0x142c6c68b1d0bf2) (w 0x177c253830d0702 0x37746848c3b11f2 0x31bc36b85308703 0xb7c28a85c48807))) (q (q (w 0x19fc23c8ae88cff 0x24409f8bb88cff 0x151472d8dc7177a 0x290c2c982df01d6) (w 0xc3433f84750b8e 0x4fe2ef8381161e 0xe042ee84a50829 0x19c00b4415827e)) (q (w 0x2bdc0058df7001e 0x313420a8d2f1b26 0xd9c09f8c830a56 0x1e0c00b413f8702) (w 0x2c6fb800f0bd6 0x177419c84a516f6 0x4fc1c085df12aa 0xcc46978af6882b))))))) (q (q (q (q (q (q (w 0xabc4aa84151906 0x35ac21f413f827e 0x16ac36b8d9d02fa 0x26ca0bec4cf125e) (w 0x1b5c21f4415961e 0x173233fc7630a62 0x1bde22380ab082a 0x8fc02c88cd06ee)) (q (w 0xd9c2e081f50342 0x1362483c049027e 0x12ec22380ab17c2 0x68411f8e810022) (w 0x241c2e281f1031a 0x124587813f06ce 0x210c1aa887e83e3 0x2a405585451032))) (q (q (w 0x14c42d4806f0906 0x14dc51d8e21119a 0x5f41c0867f03e2 0x19dc131825f0092) (w 0x30ec073813f121e 0x2b141b384a70676 0x177c09f85e1027e 0x7c633882a682fb)) (q (w 0x177233fcb0f1561 0x2ae425c417d82fa 0x5941c4842d1702 0x36ac2488017120f) (w 0x2bdc3cc800b0d9a 0x123c25084a51b22 0x178456283810bba 0x31342958c83027e)))) (q (q (q (w 0x5a1b3c5df06ce 0x36ac5bd800d036e 0x129c3cc800b001e 0xb642e28147094a) (w 0x30ec0be82af12aa 0xe0409f8ac506ce 0x5f64f085cc827f 0x214441f8b2319bd)) (q (w 0x6de40a882b10f6 0x21541b3cb231451 0xe0640c884310fe 0x105457580ab1585) (w 0x207a4d9c5cd0e86 0x31c45798b6d1462 0x15f433e8717085a 0xd142e687430e8a))) (q (q (w 0xe040db84bd0a8a 0x20dc2168524836f 0x202a1a2c17d02ca 0x214441a8849120e) (w 0x64c32e4525909a 0x1d0c12284bd195e 0x1f4c3b2879f0d9a 0x173440a88091022)) (q (w 0xe021a2c525068a 0x2bac65c45258a8a 0x12f42e687430afb 0x26ca0bec17d107e) (w 0x11d40be8815097a 0x1b4c0348b8082fb 0x232a034c74312b6 0x283c0c984d718ce))))) (q (q (q (q (w 0x2bac3698607015a 0x1d0c3a484150cfe 0x202c0b284bd116e 0x1eac3ef884d10a2) (w 0x14941a2817d0ee2 0x128424785e50702 0x5f609f84a7094a 0x210c7318b3f1081)) (q (w 0x19763b18eca868b 0x20fc41b883b068a 0x37642e4476388f2 0x145e23c851705ba) (w 0x2bc02986630c51 0x1dfc3a180910cfa 0x3ac3e485cd0d16 0x2cfc42446298522))) (q (q (w 0x18a4426885110a6 0x145e3b185170f92 0x18a62e68c530e85 0x145c331c4790cb9) (w 0x20fc75c881e8a2f 0x18a41ab84d68ec7 0x1d0c04b8aeb0d42 0x1da43d1868b177a)) (q (w 0x1ce425e8545116e 0x290c3b1830f0be2 0x2ddc04bcb0f0b26 0x5f423c80eb0a2e) (w 0x5f609f85e50942 0x6341abc67f0b99 0xcec33b825f03ea 0x14940a38e2f121e)))) (q (q (q (w 0x1240be81b70bc6 0x121a0dbc13f0bca 0x5f40db84751276 0x6dc2358e68836f) (w 0x3ac04b41b782fa 0x172416e813f0bca 0x6dc0be814708f2 0x20ac5be8c94812f)) (q (w 0x32f438a8af282fb 0x20dc40f842d0a8a 0xa241868986836f 0x145e6c98165018e) (w 0xd1641b83451075 0x14965e18ab91701 0x18442c9c1931465 0x1d0c65786a10be3))) (q (q (w 0x21fc44b844d140e 0x2c0c3fd87c70f1a 0x14945fb89868c53 0xa241c48b3f018e) (w 0x15645a3452582ca 0x205c292887c8e73 0x323a292c42d0e72 0x2cac5a383190856)) (q (w 0x5940638559130e 0x1f8c406885d10c6 0xa2429287750f5e 0x1f241a282890c52) (w 0x323a215c13f0bca 0x340c25c8a3d092a 0x149621686df0e26 0x594292895b1929)))))) (q (q (q (q (q (w 0x2054448887b10c2 0x10ac3c287bf0fe6 0x10ae09f85e50f92 0x2e64005800f002d) (w 0xa244c3830d1a5e 0x210c43f8165018e 0x2bda39cc52b1032 0x14ac45e87638866)) (q (w 0x22b42a388d28ecb 0x1ed429285630dda 0x3c25e802b006a 0xc6445e8c8d1732) (w 0x25f44c3830d062e 0x594216852b0512 0x36aa3dac545018e 0x1ed46d38335117a))) (q (q (w 0x10cc36647b58a56 0x1d9429587b5117a 0x34bc5cc84908f6b 0x31c1448987061a) (w 0x1ed4406885d02ca 0x20fa3b2c52b0eca 0x1d9440a887b0a2e 0x17942158c4d0e72)) (q (w 0x1dfa215c097027e 0xa241e885179536 0x1d9642188970e73 0x2c044118b3f1059) (w 0x102a3dac7c91252 0x1ed416e85c90022 0xa242a887c908f2 0x11e43e48765068a)))) (q (q (q (w 0x223c39c883e868b 0xd1623c87c9068a 0xa245168199179d 0x1d4219440b897a) (w 0x59c09784428867 0x2c0078022825f 0x1234091879a8e73 0x1ce425283f3046a)) (q (w 0x102c41782dd071e 0x2244421887f1bae 0x10cc097852b0bca 0x4fc23c8097189a) (w 0x102c45e8df68ecb 0x2c04411440b8712 0x179449485450816 0xa2462684330a56))) (q (q (w 0x20ac2a281ba8817 0x11e40db840b1b26 0x10ac2f283450eca 0x1b9a0ddc13f012e) (w 0xfcc11a848d099a 0xe3c39c8235894a 0x10cc09781bb05ba 0x11e41a2852b189a)) (q (w 0x25c09f85e50856 0x10e466188b08377 0x1b4c26e87f91432 0xc643a180ad0cfa) (w 0x261c2e6877f062e 0x594063828902d6 0x2064421887f002e 0x2c0c44887fb0f1a))))) (q (q (q (q (w 0x102e1e88840868b 0x27ec47087451695 0x2b5c6648d528857 0x2634215881710fa) (w 0xd1420589fb0de6 0xd163e4843f06d6 0x137407b8a330085 0x1d0c0b5877f0c7a)) (q (w 0x1b2c0b280c70512 0x205443d883f192a 0x75c1a287850f7e 0xdc400885c905be) (w 0x11d41d4843f06d6 0x1942a887c91606 0x32cc2ac88408087 0x2c2c41740659086))) (q (q (w 0x10ac1448516868b 0x102c033882c8817 0x2ddc0be8065068a 0x10e23a87c90086) (w 0xec05b850f14ad 0x1c9400787390512 0x8d457b87990016 0x10c2958c4d0866)) (q (w 0x11d404b813f0bca 0x22c450c40438376 0x31c65080c71986 0x19e519861080cb) (w 0x14ac62682351441 0x10c2508caa82fb 0xbf45ad8a4c8377 0x11941998211053e)))) (q (q (q (w 0x2acc1c8843d1442 0x239c0be81bb1cd2 0x128423589051ada 0x3a021c0970086) (w 0x20b204bc4a5094e 0x20bc411882b1636 0x1d0c3a28cbd0e2e 0x1ea20bec7c90b9a)) (q (w 0x70c16982cd053a 0x129425385db1d66 0x215414586288377 0x218c56b85248387) (w 0x1e243e187f710fa 0x1c144ad81c313a6 0x14920e1c5cd0e8a 0x21ec430881502ca))) (q (q (w 0x1e143df87f31122 0x256c24283df0386 0xb640dd87c90b9a 0x4fc02185e502fa) (w 0x5f416c81bb1a52 0x5f609f85e50086 0xb6c0e1ccf30b91 0x10c2a8817d08f2)) (q (w 0x1d8a0bec13f0bca 0xcc42958c4d1a5e 0x10c33182d3855e 0x102e7428797068b) (w 0x5c36487830d81 0x10ce74287968857 0x111a205c40b02f9 0x10ac14e8d27013a))))))))) (q (q (q (q (q (q (q (q (w 0xa74693443d8e76 0x1e2c245842b0ec2 0x6ec1d1843d18de 0xb4c2f2840b094a) (w 0xd140218c4f027e 0x16fc32e41bb82fa 0x5f409f82d30376 0x34a40a3417d8086)) (q (w 0xd1623a843e8377 0x11d40e1440b82fa 0x4fc2f2855102fa 0x6240c28bfc8387) (w 0xcc4577829909a2 0x10f675e84428857 0xb6c20583710856 0x10c0be84750386))) (q (q (w 0x31642948eca8387 0x10fc1b8801100de 0x129425385db1d66 0xb4c23a85c90376) (w 0x10c0be81c3189e 0x331c05b41bb827e 0x16f46c3840b117a 0x5f423a81c30376)) (q (w 0x4fe021813f0bca 0x4fc2508c1d18bd 0x29d471440438086 0x36842e4413f9236) (w 0x5f6021847918f2 0x12120ddc1c71b51 0x87c705413f827e 0x87e14d8dee8387)))) (q (q (q (w 0x2c169c581002d 0x25c3668df70922 0x141427e85bb12aa 0x102e25384a5091e) (w 0x3acc0e78c311d89 0x129c20585c50bb6 0x87c21f8797094a 0x1722215c04302fa)) (q (w 0x137663c84658fca 0x171427985db1765 0x22ec3b0840b1c56 0x31bc26e8dd1090a) (w 0x10c0be821f0856 0x102e19b8d5082fb 0x37dc248853305a5 0x129c04b800b0d9a))) (q (q (w 0x37744aa8797091e 0x10c10f843f0b7e 0x2bda215c2d905b6 0x12942538a5d00de) (w 0xabc57784c91d0a 0x13766378043043e 0xddc49b8c2d012d 0x39dc2df89548a2f)) (q (w 0x145c02b848b1d96 0x3a1425284a71c56 0x10c2158c6f09ba 0x1e2c4e8417d82fa) (w 0x1dcc1fa8b73150a 0x131c46c8c5915de 0x5f6021821f02fa 0x339a215c479087d))))) (q (q (q (q (w 0x2b4426ec4f90992 0x17142f28e55038a 0x124228bc5051a0a 0x25c3668df705a6) (w 0xb4e25384a5091e 0x132423f8c45088d 0xccc2ef806f0b76 0x14a60218e3705a6)) (q (w 0xccc0598cbf0615 0x48c00580a90432 0x129c25285290542 0x129c28b817d01ce) (w 0x10fc0218049094a 0x14ca073c42b1472 0x129425380e70a3a 0x2d2a073c0431472))) (q (q (w 0x2ac1c08e43082a 0x39c247817d088e 0x12425284a70a2e 0x2ec220ac0430856) (w 0x13241d0442b8bca 0x16145348be68a53 0x1054073876e8c53 0x178a073c0430856)) (q (w 0x16ec3d044159c5e 0xb4c199806f0bbe 0x10c71b8c6f14ba 0x392c45d85171c56) (w 0x30d423c80491c6e 0x31bc021842b08ca 0x1a2c22d42d381ce 0x123c3e48381036e)))) (q (q (q (w 0x129421580490a2e 0x30d408782d3090a 0x31bc23284791ba2 0x39c021842b02fa) (w 0x6de5898c5c81cf 0x129402185bf0b82 0xb4e073843f094e 0x10fc07385bf0bb9)) (q (w 0x320c0db42d385a6 0x99426e8e58836f 0x17742ef84a70676 0x16fc2e0845b9bba) (w 0xb4c073817d0086 0x116c58e42d3887e 0x6da232c5e509fa 0x39c2df85c11bba))) (q (q (w 0x132408241b78086 0x12947158a5d09e6 0x1f940218e3718de 0x345c1698e8505a6) (w 0x116a082c043036e 0x5f40218ecb0b7e 0xb4c3f2810518de 0x10c082846501ce)) (q (w 0x129427b40e782fa 0x1dcc04b88a6820b 0x313429582a1046a 0x10c0dbc8d9098e) (w 0x3894050860885a7 0x129c074875f088e 0x10c46c84c7094a 0x340222dc0e705a6)))))) (q (q (q (q (q (w 0x357427980bf04ca 0x178c5f18a2b0742 0x1b5c29740bf898e 0x116c3af8e2b0a22) (w 0xb4c05f84a5094e 0x10c0be80e7098e 0x11ac71b8e48817f 0x10c2508d6d073a)) (q (w 0x121c02b8a2e81cf 0x4320bec48507f2 0x16f429b804b06a2 0x24bc09780e315a2) (w 0xcfc16486771cb2 0x178c14380a51abe 0x39c0be84c711b2 0x35b41cf839d0bba))) (q (q (w 0x2fc250846b120a 0x374421f40a58086 0x129c62e8d1d0246 0x29423a8503094a) (w 0x2fe16980431c6e 0xdc4011803b016d 0x383205bc8e3087e 0x2fc05b83970f42)) (q (w 0x140c6848e3705a6 0x2de05284750086 0x2dc23a843d0689 0x28422140b7814a) (w 0x13d41c981830072 0x2dc26388d909e6 0x29423a80430a06 0x10e29f88988073)))) (q (q (q (w 0x16ac143877f11de 0x1204058806f0992 0x296223843f0156 0x129425381cb18ba) (w 0xe438440b78072 0x336c2658932817f 0x317424288e301c7 0x2dc6c185e3066a)) (q (w 0x29740378e7e816f 0x72c71584f30992 0xdac01c84a517ca 0x2de05b8e85016e) (w 0xe4073c3331d2d 0x2d0c2ae8d34825f 0x161425c8d570336 0x1c5c46286e50b1a))) (q (q (w 0x16bc399872b0e6a 0xac21686c30a72 0x5c36d80350032 0x25c57b800b0922) (w 0x3a4247812f160e 0x1c2401c84a7094a 0x373c021412f8072 0x111c14380ab0efe)) (q (w 0x163c00884c90b56 0x2dc01c8d910bbe 0x2d6c1fc417d825e 0xa840918dde8397) (w 0x1bd46a742c980de 0x2c3378df70db6 0x5f41d082c9160e 0x2dc09785010072))))) (q (q (q (q (w 0x5f625384a501d2 0x36e402d81791b31 0x1d7c3b9842107ca 0x49c5ea41799236) (w 0xbbc17c81790faa 0x121424388e30236 0x22cc00741798a02 0xcd40bc42c98992)) (q (w 0x5f46c185e30bba 0x1d7a05bc0b7025e 0x2da097c4a5094e 0xd8c4e840b7836e) (w 0x154452780110742 0x2dc01c84a50a32 0x3764381806e82f3 0xe40bc84c91bc6))) (q (q (w 0x129425380e9016e 0x14e40558dc682f3 0x1b6c0978de3088e 0x2dec04b800b002e) (w 0x129c07480b702f2 0x396474b4179894a 0x5e401c84a7094a 0x13e433b8e9682fb)) (q (w 0x129c0be84c90742 0x5e60bc8039094a 0x13d40bec52909f1 0x15410e41b7838a) (w 0x13bc2458267024a 0x208210ec01306c6 0x281c67a42d39912 0x16542ed821d185a)))) (q (q (q (w 0x13242808039094e 0x1204094864a843b 0x38942458441024a 0x1e9413284fb06c6) (w 0x2dc10e89550bbe 0x140425284a701d2 0x1cb44ad84c90026 0x87601c81790b5e)) (q (w 0x446e88cd10249 0xbbc10e8e8a85df 0x140425380b70026 0x376210ec03902f2) (w 0x1bc01c80b70e06 0x129425380e9043a 0xd146b38010868b 0xa5c583421d843a))) (q (q (w 0x129c05b8039043a 0x8760bc8501094a 0xb8424081290205 0x73c22081251ba6) (w 0x13d4712848b06ba 0x4c264847f0f42 0x10042cd41038096 0x97405283771ace)) (q (w 0x2dc08183a109f2 0x317401c81b701d2 0x5e425384a5043a 0x4a65038852814b) (w 0x5e626484cb00d9 0x29605280b71591 0x87619d8be3036d 0x71c62e842109f1))))))) (q (q (q (q (q (q (w 0x8762f1821d066e 0xbc212ec2f309e5 0xe8400983f507fa 0x4bc05b803904ba) (w 0x129c07480a5098e 0x98c2ef40e9894a 0x97626385350f62 0x9842ef858f0a5d)) (q (w 0xfd41d08d5d0cee 0x41212ec4c704ba 0x3a46bb825d0206 0xe425284a7025e) (w 0x2de05284c7016e 0xe846ae8e2f0ced 0x2dc2f18a2b117a 0x11b43cb40a5814a))) (q (q (w 0x31bc0f2815108c2 0x2942508485090e 0x117c2368e50816f 0x239c275839f08ce) (w 0x2942508d831a52 0x36c409f40a5816e 0x128403b839f17c6 0x227459f8892816f)) (q (w 0x27e443388811132 0xe405284a10f92 0x40e1458dce81d3 0x4163c287f3153d) (w 0x341088e1b05f9 0x34fc416413f853e 0x281c447887d10c6 0x2d6c09f81d502a3)))) (q (q (q (w 0x1cb44ad8b0300b2 0x7562d9873311d2 0x9fc0fd823f0b35 0x256c5818151047f) (w 0x16cc39988e90e5a 0x75402d81d5086a 0x544503884082a3 0x25942d9872d12b6)) (q (w 0x3f405a810101fe 0x1294223843f0902 0x3a4052804f094e 0x1b6a07ec4a10072) (w 0xdcc5ad813f100a 0x281c447415186d6 0x9ec2cd853713f6 0x10d402d8377012e))) (q (q (w 0x1cb4376895b02a2 0x13c25384a50b66 0xdac07480a50072 0x2f946e88a5d0236) (w 0x10ec19540e981fa 0x115c274856d02da 0x32f463d8a5f13ea 0xdb457586d31506)) (q (w 0x173424487430e7a 0x13143ff87cb0f22 0x224c02183891132 0x914440886701fb) (w 0xe4074815194da 0x1294250848f014a 0xa2c47740e9894e 0x29f20eacb8310a6))))) (q (q (q (q (w 0x214c1c48dc10516 0x223c3e1887d10c6 0x110424080eb1706 0x2c0c0ea801d0156) (w 0x2a8420783ae84bb 0x23043598c7b0c0e 0x1cb4399872b0e6e 0x218c42985af0712)) (q (w 0x2e0c44787f710fa 0x75658181d5003a 0x75214bc5830b5d 0x2e120eac25d06d6) (w 0x25c005825d801a 0x123c05281d5048a 0xe425084a7094a 0x29401c815101d2))) (q (q (w 0x129c25284a1091e 0x7920a8c0bf01d3 0x1dc57f80731b06 0x178a0eac0e9090a) (w 0x345c342f181d2 0x256c5038e6a85e7 0x7d2195c5b30e5a 0x16ac602818501fe)) (q (w 0x9fc0ce8447087e 0xf94499805b0656 0xbc418682f705e6 0x238c052804f1a52) (w 0x121c090891b0236 0x544074848503aa 0x3a42428c6f0072 0x54658782a881ff)))) (q (q (q (w 0x3fc074822905e1 0x3fe074848518de 0x15bc1018a0b17e1 0x5ac4af8527108a) (w 0x19f454187051a52 0x1d0c3a284091266 0x360c2e68a6d089a 0x238c1ef81210086)) (q (w 0x1f2c0748485090e 0x224c26288670ffe 0xe405288811132 0x3f20b5c2e701fe) (w 0x113418888d312de 0x1f2c3c880431cb6 0x121c08788990ffe 0x294440886701d2))) (q (q (w 0xe407f816b10ae 0x119c69487d881fb 0x121c65b871f08da 0x3f407480a5090a) (w 0x393c5f98a0282d7 0x43c598830d033b 0x32dc236881b090e 0x3a40b58039014a)) (q (w 0x6c2074c0fd01fe 0x31b442140fd95c2 0x16842078bc481ff 0xebc63d80990196) (w 0xe245298c2313ea 0x1b3c39988e90d66 0x23ba0b5c5af0e56 0xc3c1d789770706)))))) (q (q (q (q (q (w 0x2134029842d169a 0x248407f816b10fe 0x23143968991161e 0x1f439b86070e56) (w 0x14e2d787330d66 0x12e42d0816301f9 0x1b942288c230ac6 0x23c47486cf18f6)) (q (w 0x10b4399872b0e6a 0x294c2d98d5711de 0x6401580170712 0x12443cc8dab006a) (w 0x14ac6f480970016 0x129c25284a1091e 0x4144aa883e81fb 0x3fe44888510f32))) (q (q (w 0x16c29b8e8711e1 0x111c05880b513ee 0x1cb44ad83a30e76 0x3f44e883ed0b5e) (w 0x29425084a5094e 0x255441b410581d2 0x1f8c4248491153e 0x15020b5c77510ca)) (q (w 0x41601c84a1020a 0x14c4aa809711e1 0x1cb44ad848f06d6 0x3f407f816b0b5e) (w 0x3a425284a70bda 0x41401c84a1014a 0x13a4476862280a7 0x168421d813902ca)))) (q (q (q (w 0x308c22b85630972 0x1b3c63d86e313ea 0xe2435686b31212 0x348c55640fd885a) (w 0x31c020410598ea 0x234c620860d130e 0xc3c3ff8791020a 0x2bc40eb88450522)) (q (w 0x3f41da85ed12aa 0x14ac1c4842d10ae 0x224c440889d048a 0x1f2c3ff8867160e) (w 0x123c07480530f22 0x14e01c84a1014a 0x13a4116816d00cd 0xa9c4fa85a113f2))) (q (q (w 0x1cac4c888e90d9e 0xe242d9872d0e66 0x355c01a80190056 0x2c24887991b56) (w 0x2142082c52b1bd2 0x23dc037416b8206 0x640158c7c82db 0x5b40058dab048e)) (q (w 0x1cec4fb85371bc2 0x1cb44c8895b0746 0x1acc03e872b0d9e 0x5ae0b585af0e66) (w 0x14dc0b6cde102d9 0x16bc0b5849113ee 0x1cec08283a30e76 0x12841d184a7091e))))) (q (q (q (q (w 0x3a425280a50072 0x14ac04b810482d7 0x129c25284a1091e 0x75661f8dae820b) (w 0x184432187e90bdd 0x2434611808d045a 0x264434386cf00de 0x14dc396872b1bc2)) (q (w 0x21443cc89f90b66 0x1efc3f9886110f6 0x9a41a742298f0a 0x91e213859b096e) (w 0x1ccc3598389075e 0x14dc2d787370c0e 0x10a41c383ae85e3 0x8b45a688d3115a))) (q (q (w 0x1df43db884d121a 0x26444fb824505e2 0x1f439b86070e5a 0xbc62d787330d66) (w 0x1924112811105d9 0x30f430c85fb0cca 0x1b3c48682a9045a 0x27dc18989910d0e)) (q (w 0x16cc145872d0e56 0x1dd43f1885d1092 0xbb628d824505e2 0x8b425b8c2b0109) (w 0x181c48683af1846 0x1cdc4c886b30d9e 0x23c39687330e56 0x16cc14589f911de)))) (q (q (q (w 0x64015838914a6 0x12440068dab006a 0x8a41768b7b0016 0x129c247810503aa) (w 0xe4027857f0942 0x3a42528053014a 0x20fa082c16b06d6 0x17c20b5c8510d16)) (q (w 0x329c47084d90336 0x12f453e816d0a6e 0x1ffc3e587910e76 0xa2c43388810712) (w 0x329c47089fa82db 0x1f42114c53703ab 0x1acc1d784271b3e 0x10046cf42ed91c2))) (q (q (w 0x1bb41b583770fa2 0x1a6412383af0d5e 0x13c1148daf05da 0x5b41b5889310ce) (w 0x22041c488570746 0x129c247889310ce 0x41458384130942 0x3a42528053014a)) (q (w 0x14dc29840538072 0x2fe02980be820b 0x1a7a0b6c72513f1 0x240411a42299466) (w 0x191c2f1423587e6 0x153c21a859b04fe 0x14c126823500b2 0x29401c804f01d2)))))))) (q (q (q (q (q (q (w 0x14c74281e4814b 0x38ba052c0bf014a 0x3a4a052c0a500a6 0x121c1f6811516aa) (w 0x178a05fca2b090a 0x7ca029c053014a 0x11dc22040a58a0e 0x132c03740e98162)) (q (w 0xdd46b241f38992 0x11c1eb424780ae 0x2c0c6ed42ed8a26 0xbce1c9836885e3) (w 0x3474188c4cb09e9 0x2daa189c507038a 0x164c109432b86c6 0x7cc4f64213897e))) (q (q (w 0x11dc6028b8883e7 0x2c1a1a2c43f088e 0x39e722803901ce 0x211404e833705a9) (w 0xdfc2d48b81088e 0x3a427c84f51036 0x14c1898507038a 0x12844408b07091e)) (q (w 0x84c35243518072 0x13642ac835906de 0x1f2c3c8889307a2 0x227429c84bf1102) (w 0x2a0c565883106a2 0x1d0c39e8aeb0da6 0xea407388571c8e 0x226444e84a100a6)))) (q (q (q (w 0xf42073c0391c8a 0x16c09f823d1d9a 0x129452e811b0e1a 0xc3474b4213894e) (w 0x3744109810f1cae 0x14c1b8837517ca 0x391444c80e706d6 0xd5442240e78072)) (q (w 0x8f64df83448427 0x1e5a1a2c10310a5 0x1b409243518d8a 0xd42092c05707d2) (w 0x376a1acc05301ce 0x441b584f30976 0xd6457f84210aa2 0xdac17880e7090a))) (q (q (w 0x331472340e786b2 0x226444e84bf0a72 0xe41ac836b01ce 0x26340818aaa81cf) (w 0x206a178c5af0e6a 0x215c422888106aa 0x5b21acc2f106ab 0x14ac58380e70a56)) (q (w 0x129c25280e70072 0xc4c0c1878686d3 0x389405083f500de 0xe421f844711b2) (w 0xc4e07384c700a6 0xdce02a88f5125d 0x131c09783690625 0xdcc037431381ce))))) (q (q (q (q (w 0x11dc2238c051aca 0xcdc6e14373887e 0x215c2a28dc68707 0x2741c182f1113a) (w 0x129417683730142 0x10fc23b8039094e 0x271c1fa80ab00a6 0xda42238e250656)) (q (w 0xbb607384a10626 0x40e583810316f5 0x129c252803905da 0x17b44aa42ed86d2) (w 0x12940b68b0685e3 0xd44029416d894e 0x2a176c2ed0627 0x7ca11ac2351852))) (q (q (w 0x1ddc0978773077a 0x4be25384a5098e 0x1cb44ad82971ca5 0x754449432b8b5e) (w 0x24bc29b832b03ab 0x129c252816d00de 0xdac0298371025e 0x5b601c80e705da)) (q (w 0x205441f8a3110a1 0x1bb446289fb10f6 0xcae2d7872d0e56 0x5b601c816d0e11) (w 0x7521a8c2e303ed 0x13ca0eac89d0a8a 0x5b21b4c3bb079e 0x110a1b9c0530ef6)))) (q (q (q (w 0x131c46c80a106d2 0x1514195436980a6 0xdcc1b481d50702 0x2c29580390942) (w 0x39c252816d094e 0xe417882ed06d6 0x12940b684a70016 0x149a073c0390e12)) (q (w 0x187c4c68a250a7e 0x5b62d8872d0e6a 0x1bd40b680430efd 0x269414381fd04c2) (w 0xe41998219047a 0x2ac029843f08ee 0x5b624583df088e 0xd120eac27d05e9))) (q (q (w 0x10c6e3423d9706 0xd8c0b6823d10ae 0x35a4095848b07f2 0x91c22384770156) (w 0x14c01c843f1aca 0x782095c4a50942 0x81a0b6c5fb0d8e 0xb8408341e18706)) (q (w 0x25c12e41079ac6 0x129401c812b160e 0xf341c7412b894e 0x7240de859b05c2) (w 0x53c554801104f6 0x46c10882410616 0x128401c8333027e 0x11dc07384a7094a)))))) (q (q (q (w 0x2f9423b8ecb00a6 0x3744029837100de 0x1a4503413f8256 0x226444088451036) (w 0x6940e481bd0c6e 0x123c19982111552 0x53e01c84a1094a 0xcdc0e4829b05a9)) (q (w 0x53c17781f314ce 0x129c250813f0f52 0xdc4037836b0072 0x4ac6e8810f00a6) (w 0xe4095836b122a 0x2892095c4a7094a 0x1cd44ad898d140e 0x4fe1aa85b10e5a))) (q (q (w 0xa8419981cb05fd 0x53e009812314ba 0x28409f840b12e1 0x2c22380ab013a) (w 0x4ac07484a5094e 0x28601c84a100a6 0x282074c33703c1 0x4ac253800b029e)) (w 0xa1894a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11275329595),(1,38385682394220593839915012),(3,1144050660432199899),(4,136904634491092),(5,113261375897747),(6,113261375938718),(7,113262785314974),(8,129758010237125),(11,1080970574069645424),(12,106663500726277),(16,23891640325),(17,106663500726409),(18,85772108734610),(19,1400997),(20,2621457),(21,106663500726279),(26,106663500726289),(27,106663500767378),(28,140204444442837),(29,109414427410578),(32,145138219417609),(33,136355146301549),(35,11275534473),(36,13423018121),(37,13423149193),(38,224853080801284),(39,1117025214377279707),(40,255045269985431156882185461785),(41,140202431127752),(45,13691617436),(50,3813849396199293717024015934885230509880901636),(51,26297198934311496711192580),(52,14056842370364098265113),(53,855785096552456355),(54,106663500832914),(55,106664373272722),(56,113812473921682),(60,16107577515),(61,819753550150434983),(62,1477307135977652241),(66,96718197838023220900528132),(67,210015244574799),(68,11807285363036437938208),(69,1144050657008746559),(74,116562058395806),(75,1148540515224412334),(80,9408893442514921103556),(82,69822882502621565881204900),(87,151734215417874),(91,5172593874693108241112054520823966),(92,136903896236219),(93,8670969634170040967327),(95,1085496717712515231),(96,107212853936277),(97,117111478493332),(102,10256632915856673923090),(103,10256777031044749778965),(104,10256777044239291965458),(108,7010591510957521100953),(113,77077581330134735458492562),(114,5172631010476250655314609458978974),(115,140203840463061),(116,77078171409749769914089622),(122,69826236891198),(126,54666793493983938971538508696350932996),(127,5192928280498898779466140182585446),(129,42374172955413353132218317205209989278),(130,129206173646957),(131,337596001462108100969862998757943412965524),(146,66196252703304158041825426),(147,876585),(148,208922914275386),(149,9408893442514921103506),(150,129205368479907),(151,5172596350573334403836293500387474),(155,792313663964457610773939838994),(158,1261060124546637832),(163,1049465171914481850),(167,77077655063060686600265875),(168,169337274417172),(176,479136349876861461947115259306474276438020),(179,10805821596),(180,10805821592),(181,8486340043499891376154),(182,3925083617061781410041034272151433697382416388),(185,20669849635),(186,17047027771),(187,127243058301481241373081635),(188,127008828022930),(189,762591013099284505337983451140),(190,70126220955845322929143974),(191,72846340749794557503545480),(199,169327542427668),(200,1860056472676393039),(202,19948788823298508457033732),(203,12618036865013010325529),(206,9150422796065487142937),(207,11275640994),(208,11544076450),(209,1144051209248342203),(211,1396185707164540963),(213,209460656390166),(216,3991987215282628121530923771456239238123667460),(219,70126220897294129323958441),(220,10847144907794660253730),(221,594281345077744705445953872008),(223,1062978719843836067),(225,4787228079226556281432398798061730),(232,819750800968704162),(233,1144046262183968822),(234,8892186428074263658665),(236,210564999995433),(237,8053252101),(238,14094645607625941917732),(242,8191340774156578275486),(244,1053962723623387284),(246,17115737490069793696729305591088021508),(248,28253241380),(255,8486488679886760657016),(256,9445818463005818986669),(258,8634040089182888378454),(261,14094366414690983952478),(262,71335294173751263377039523),(265,74960115971429627108466708),(268,846779546229661850),(270,42373848456667642065302308967016636574),(271,15503646883),(274,1342130966160039973),(275,14020939660391073857581),(276,1032559564415918351057835573252),(277,15495837013154633662468),(280,1080990368768450646),(281,8634080632029593223327),(282,9408897943913377415315),(285,9445818460806795608232),(287,72846340857881498182033544),(288,15906349212),(292,1661872247864344584),(294,1058467972921122988),(295,53880633614372),(298,76774390441858018972123294),(310,1441214006856900640),(311,2555776747748960717202868393869318),(315,11216124826914795126824),(320,97318457409704),(321,131953275027628),(322,131953275027624),(329,7382851626),(330,1396163717401862169),(331,66527702081604),(337,107214867447987),(344,89620667891861),(345,128655343591482),(356,8523382158137434161310),(361,102265856557114),(370,1022421581300023446),(377,8523413686633763471555),(387,1548474),(388,1121528812796190873),(392,127558852329635),(393,1148539965468745924),(401,9445818463005818871979),(402,210015244214303),(403,2271904730338006148787892283113476),(404,11946778787),(414,139650796044470),(415,1121514519010992287),(422,70729171052474814881349786),(424,614088383898462307279873179784),(427,102266796081188),(428,614082944876093782204842442772),(429,8701970792432645136339176681668675),(434,762591013505184932004009918468),(435,47832715681817),(439,178125716103234),(443,112163609419970),(444,1035941177416278210),(445,14228455461),(446,1725010614383083588),(464,963883583378350274),(466,574473699433001613256558190728),(467,118761550872631),(470,1044962120163410066),(472,114912791191752),(482,873798943896707223),(484,8892393612350565425328),(485,25704661226),(489,15385643027635173285938),(490,16624574878776999966588936),(496,103366958029716177233043481),(503,1085496717980688557),(504,932356736383549611),(507,119860459299015),(513,129206039650474),(515,8892389109851255054537),(518,1657386792527847503),(520,181425794539589),(521,631424382328749159258065952888),(522,140202632503455),(524,126941269766614630185648198),(526,963885232645791938),(533,1148554810352263352),(535,1044962120968724638),(537,999919528095318168),(539,1035941177416278213),(550,876589),(551,130307363242181),(568,1040449724912705686),(573,136902687924377),(574,1396185707433091110),(575,1044962122311229635),(580,1117021365884354628),(584,927851486079336520),(601,4169459615997373055008),(602,8120950846),(623,106663500767381),(625,9187564043225441697945),(627,119860593516741),(629,8523395679382414934174),(654,1148554810351902895),(655,1058470720022175893),(656,74961259701105538850275352),(657,8892389109847899226268),(658,8437762202212180584148362973986820),(661,1148547112294113455),(665,9187564043224971853982),(675,195720653889581),(678,75263565298804501731590297),(680,16108069098),(681,3121521),(682,986391685037899923),(688,1080992568865448047),(702,1896134204673851490),(704,508958439838654489),(707,117111478526105),(708,1153061707239088287),(709,7464206541841031272211783216054276),(723,14094366441083222614110),(741,9445854489604351402137),(744,14294753301),(748,115461271264321231934701630),(752,1153058408100077721),(757,1148531167496429731),(759,14351864145614343290884),(761,973113960601574097728225460228),(762,195720317820963),(763,14647012050793696116740),(764,9445818460806661603504),(765,220455034290180),(766,210015244443679),(767,66527030706212),(768,116561655242833),(769,1720571878760570927),(770,2302073),(771,3547457),(775,3252489),(776,213308208709636),(777,940872817347320859417028640772),(778,217706255220740),(779,124825206806384765433315395),(780,222654057545732),(781,94911081087165177874694162),(782,14351918195407746891782),(784,14610172612439680614406),(786,111230030895653536008077418),(787,210015244394575),(788,13577704450542265024620),(789,3219733),(790,3252501),(792,3186967),(794,3252503),(798,3449113),(799,210015244443703),(800,3547417),(802,3219739),(803,77078171621434346637320360),(806,963886878691418171),(807,3252519),(810,3449129),(811,3481897),(813,3547433),(815,3219755),(816,1144031967324602427),(823,113261375971486),(824,3449141),(827,113262516822174),(828,4685914399168258334775),(830,3449143),(831,209469448831012),(833,3547447),(834,3383611),(835,3416379),(837,59377587773466),(838,7859114700806605160595),(839,9150409311109021220904),(840,119860593279134),(846,25703202848),(847,229254751731762),(848,231453774987314),(849,3514711),(851,3252549),(852,224305204469826),(853,175929175818285),(856,3449161),(857,3481929),(858,3514697),(860,3187019),(861,172627486793770),(862,3318091),(864,873800593164091450),(866,117111478845593),(868,873790697559441448),(870,927837191354384408),(871,3383639),(873,3449175),(874,1544791303614152742),(882,3514721),(886,3416421),(887,231460418977890),(888,1121523864993988761),(891,959374485253177452),(893,572017632728244265),(894,4685936919366223913033),(898,3481963),(899,210562785607712),(900,140204377506014),(902,1116999371088609400),(907,3481969),(908,1053942376886517823),(912,873798394140835894),(913,116561252991122),(915,127558852731075),(916,195719982325801),(919,3449209),(920,20871364656),(924,927837191622869129),(925,1058466322244468931),(927,210015244632151),(928,175925820317744),(933,69826236891195),(934,20670013481),(941,1121523314298650777),(942,1121523315104096440),(943,1040455772562374814),(944,117658147291287),(947,1080992567657488495),(949,8560329705973458780318),(957,117111478493331),(959,7248166932),(961,7583785001),(965,1080993117480984771),(967,1062978719843754157),(969,968378385838825619),(971,999919528095285400),(972,1035941175671111782),(974,981884784526155799),(976,127558852591811),(982,15772180658),(988,139652943757487),(990,108208232837426736717086790),(992,99136086636478845958823961),(994,1720444882952609847),(996,16108044397),(998,139650191056955),(1006,102266125508775),(1008,8707921669113622519971),(1010,1080992569067528389),(1014,8485961683952426385438),(1016,23623090193),(1018,2089281327771039405301756061679620),(1020,2089303612203088261587729672962052),(1022,2435154885656556208134),(1024,112161730027669),(1026,195728505659460),(1105,8523301092793580413097),(1106,972895730301067417),(1108,66527030820914),(1109,1053962722549629077),(1110,14462598659850004201478),(1111,1121514518205628585),(1114,1040453574143418569),(1115,3113073),(1116,1720444884026351671),(1117,140202431078602),(1118,140203504918735),(1119,34156213174254881469030473),(1120,66527366266918),(1121,77077249216667869783638070),(1122,3383607),(1123,3088695),(1124,3113005),(1126,1062978719374139562),(1127,1121523865060974745),(1128,167678476156932),(1129,216056987779076),(1130,23575750781114927538028548),(1131,62129655324720),(1132,15772475570),(1133,15705210989),(1134,11437445230550093021225),(1135,767593554413274295213503209522),(1137,122060489056403),(1138,116560446873659),(1139,140202162479263),(1140,3481959),(1141,9408794353975390822574),(1143,8120582164),(1145,1891640494879752254),(1148,140204444623070),(1149,7382851658),(1150,1725000717771325547),(1151,1630365194897940522),(1153,210560637919257),(1154,1121518367436087446),(1157,8377204657113369460430432069058590),(1158,20670013476),(1159,113812272791734),(1160,129208187412678),(1161,25503285460),(1163,1044962120432017571),(1164,108211478892380371997573199),(1166,7969853728537095381128),(1167,1040449725718405270),(1168,20669939717),(1169,20671053829),(1170,8523817015),(1171,1153058408100200601),(1173,195719982514212),(1174,71032767728592055201939643),(1176,13208364209366475857993),(1178,3383679),(1179,124808261599429),(1180,175929175679008),(1182,56629412716585),(1183,118761684787223),(1184,51509674140279809521450803599419424772),(1185,3137657),(1186,3407993),(1187,1720444884228071511),(1188,209465488818238),(1189,8120623140),(1190,125736255201705019729961010),(1191,999917327796682898),(1192,2548021),(1193,140754602877135),(1194,140754602614959),(1195,1153058408234655928),(1196,1121523864994226360),(1197,3416445),(1198,3121529),(1200,8855495625552529318092),(1201,8633553650940612280350),(1203,7248166948),(1204,1747458785141719044),(1205,1860056470931521615),(1206,69827109306430),(1207,118478235595455469220659206),(1209,15704367109),(1210,1261042532360593416),(1211,170428463505446),(1212,170432825581606),(1213,2523141),(1215,210015244378174),(1216,1245189),(1217,1053962723825197208),(1218,2629753),(1219,279253416822439958),(1220,3088705),(1221,1153058409979510985),(1222,3514649),(1223,69827109437534),(1224,3416373),(1225,1720568580225490976),(1226,2629941),(1227,1153058409979633880),(1228,616563659809352239834249511062),(1229,1477228511835529224),(1230,4685954936513512472608),(1231,1044962122311327945),(1232,495455339551440964),(1233,210015244443710),(1235,1044962122311065769),(1236,12684984469),(1237,196819494158374),(1238,1612349146651091017),(1239,572019281995948105),(1240,7584145476),(1242,23891599365),(1243,9187406393047214530718),(1244,1121523864993865881),(1245,1080963974650716214),(1246,1720444883556876367),(1248,153933305774088),(1249,1585407269318295584),(1250,122060489261253),(1252,23892639749),(1253,8707921653169563066538),(1254,828762946816958503),(1255,1585329197550215200),(1256,986405429940093114),(1258,1157564758922961065),(1259,1720444882482847799),(1260,210015244501047),(1261,188421),(1262,63477898215835742925400477146015645700),(1263,1085494518957547686),(1265,999917328803635350),(1266,1144051209113419862),(1267,7859159740101682217107),(1268,1720477324451766366),(1269,1044962122311327951),(1271,70126220762173494508462216),(1272,59380205051945),(1273,991345),(1274,12618036868861838114889),(1275,3088492),(1276,991340),(1277,195720318345284),(1278,1040455772227027113),(1279,153933305790472),(1280,122060220710935),(1281,21475344409),(1282,193520355377177),(1283,3113067),(1284,170428463505430),(1286,11437373169107428753433),(1287,175924880646176),(1288,117111142981779),(1289,1261055728110739476),(1290,12617964804669589348377),(1291,127248002844069268709367830),(1292,170427993604118),(1293,1441321209710395437),(1294,21475229721),(1295,14499438098204019703812),(1296,113261375897751),(1297,824256599484973119),(1298,84633441413120924316418068),(1299,69826370789414),(1300,175925820317721),(1301,129207516225731),(1302,13208332681418425950249),(1303,102265051635863),(1305,14351958748145626693636),(1306,1477228511432826888),(1307,1720550988039307295),(1310,1657386792527667248),(1311,1657386792662171721),(1312,102265856147493),(1314,13208440772759500021833),(1315,8634112146777865838632),(1316,175930383753241),(1317,71032472540147332377280711),(1320,1585329197550215193),(1321,4464575988282216226838),(1322,127006882062499),(1324,9187320822454331687062),(1325,106665178718262),(1326,120410080764051),(1328,1720444884228071518),(1329,9445854494552153727129),(1330,1396185707433091094),(1333,1022436976006627531),(1334,1117005968963780728),(1335,1040435979809480854),(1336,1144050660901961848),(1337,1333127614860410888),(1338,1040445327000658083),(1339,20669866004),(1340,11437553330685045260313),(1341,7010555477762724143267),(1344,129758144553162),(1345,3449191),(1347,1724912745834659862),(1348,11806880061063025877047),(1349,131955623788603),(1350,118478235595463715557867526),(1351,4685968447312663076937),(1352,97318457401512),(1353,14027415752),(1355,6912581673),(1356,118761551200325),(1357,118761550553109),(1358,20669980708),(1361,208924256845950),(1362,1144051210657792216),(1363,1148534467038011579),(1367,20871364633),(1369,999917329072120009),(1370,963877533245440151),(1371,4694622676902870769214268136135798204114452484),(1373,1540340484101881943),(1374,20670750770),(1375,9372026979812684185758),(1376,71335294326897291684176051),(1378,1153058408100339881),(1379,69517920560245946945224748),(1381,195720653922345),(1382,210015244632123),(1383,12101573075742046625860),(1384,1121523315976249510),(1385,1044962122310951075),(1386,1022439721631121555),(1389,8670969634168966987923),(1391,210015244574767),(1393,3416301),(1394,202317723713616),(1395,9187523502580377649304),(1397,3449189),(1398,1441268440266637425),(1399,15168135351),(1401,1657386792527724585),(1402,71032472490597288967921810),(1403,9408767321931125080118),(1404,17114579007),(1405,562167573737144375381204210022444532023300),(1406,981904030073552968),(1407,128656686538949),(1409,15705358435),(1410,999917328065355935),(1411,9408956492909703970936),(1412,1153061706769293471),(1414,136903627808916),(1415,12483739699),(1416,9445818460806795616425),(1417,140754602647727),(1418,1396148323769270310),(1419,170428262178854),(1420,1153058407294771353),(1422,1148554810352271576),(1423,1144036913717919918),(1424,596758434119163686108693807280),(1426,8523251547150365376681),(1427,1603459595475943460),(1428,11252865191024542220294),(1431,1603389776487792676),(1432,140202431144126),(1433,534855084150499426909029597330),(1434,1058450378654703779),(1435,1720444883825385566),(1436,8523751527),(1437,15906152610),(1439,4169450608248899690569),(1440,12617996332614753345561),(1442,819738699293483032),(1444,3468379737511575207961),(1445,25502294123),(1446,21475319839),(1447,210015244181535),(1448,14094708658021262049327),(1449,1067481766225600674),(1450,132507057873052),(1451,70729318639943150436868250),(1452,129207516225743),(1453,1679549),(1454,9187518984687434784937),(1455,1121515067961434281),(1456,1603421121025130564),(1457,127558852616387),(1458,9150404781670064939034),(1459,139653681234029),(1460,210015244501051),(1463,972895730032459922),(1464,1085494518957547718),(1466,8670992119180412764308),(1467,1121515067961319577),(1468,1085496715363246236),(1469,927843789497942074),(1471,128655075156022),(1472,12617996332615760011289),(1477,34155142983842989260980228),(1478,7010605019008362463400),(1479,1720444884026638391),(1480,8707921659766834151599),(1481,1396149973305188390),(1482,139652608213087),(1483,27986313428),(1485,1121528811856789657),(1486,3456766605433942619773933980811573315894378502),(1487,25234964698),(1488,229254751731771),(1489,2941249),(1490,1153058409308397769),(1491,1144016572148334655),(1492,60450460368278315520409607),(1493,855784546460033047),(1494,2892057),(1495,1153058408100192409),(1496,1153058409979633848),(1497,1022421581367271574),(1498,140202430947487),(1499,4685968447312394436646),(1501,14295793685),(1503,572004985593094169),(1504,69824827342873),(1507,1053942376886542399),(1508,819742003801809045),(1509,999917878961954969),(1510,999917329071923353),(1512,1261048030589820950),(1513,15385557452097843511337),(1515,1153058409375523029),(1516,59485042114989304906479123748639342596),(1517,25636626463),(1518,1121514519010205719),(1519,69822948122649),(1522,128657827389637),(1524,8634112156673470488634),(1525,9187478466035623321762),(1526,1144042955796766823),(1527,12101424440460393652249),(1530,69826236604441),(1531,17113538623),(1532,15705211001),(1533,21542354964),(1535,1153058409308299417),(1536,1153058409308414153),(1537,1585336893124976672),(1538,10403119253),(1539,1121528811856781465),(1540,14899961883),(1541,11585555197807559139378),(1542,19865600017),(1543,5152311451789907329214400867582106),(1544,8523364145387386757278),(1545,69823546725023656029962390),(1546,1144046254264148023),(1547,1085494518957662409),(1548,1477290084553793604),(1549,954869785912828066),(1551,7158196988744320671892),(1552,162730472685576),(1553,1540282755446284355),(1554,19864559623),(1555,1540282755445907475),(1558,1040455772025577647),(1559,9187478464378637303832),(1560,127558852436134),(1561,1121515618521759768),(1562,14698496159),(1563,130306423758996),(1564,9150639029325103300719),(1566,1540282755445858323),(1567,1941625),(1570,120410080477333),(1571,7932955736241568293017),(1572,8523595835),(1573,12101392913613734617113),(1574,15772115107),(1575,15772082339),(1576,93696436884974090131488793),(1578,210565000028185),(1579,12684927138),(1580,15168102547),(1581,218254668898322),(1582,1044962120968814750),(1583,9187478468235586347160),(1584,9371999958214516793416),(1585,72544109439017634902868104),(1586,115158154280077014451281970),(1587,1540282755446251587),(1588,193520355377183),(1591,13624737989),(1593,1400681610680279065),(1595,13577312604387119833129),(1597,15237506057474258165830),(1599,1720444884228071486),(1600,23891632169),(1602,1058450378587398298),(1603,15532653962653610991689),(1604,884777),(1605,231454781825065),(1607,34155032316881648364863492),(1608,69521462848593782441025686),(1609,9371999949412451016790),(1611,70125667436420724566597785),(1612,115465033918152339079446559),(1613,127242135901217813786836996),(1614,20669734931),(1615,9187518980837935972488),(1616,1540278906216013846),(1617,1044962121036144806),(1618,1085494517682479270),(1622,20670341156),(1623,28253716516),(1624,3023205),(1626,129207314702509),(1629,196819494387719),(1631,855786745484386458),(1632,9371630605862884007959),(1636,14497259541),(1637,66195846807381092649484442),(1638,136903627808837),(1639,31133455808773400576704534),(1640,15906717853),(1641,14698537114),(1642,1035932929870848162),(1643,1121515067961442473),(1644,75264229494198190269325506),(1645,1044962122311262411),(1646,62129655234601),(1648,3440748),(1649,93701122929993591508942910),(1650,1153058408301404313),(1652,1004406083547381919),(1653,7969961822627082551445),(1654,1396185707164614694),(1655,213857025089554),(1656,69824827318297),(1659,1058459173606678686),(1660,140202632208559),(1661,1612358492499599401),(1662,14094708658021262049311),(1663,117572721930475793989894150),(1665,1585314902892421152),(1666,1121523315305283753),(1667,175925820317728),(1668,1148554810352115913),(1669,1144046259231064176),(1670,13208364209366475989071),(1671,8670825501388973662362),(1672,1044962120431952041),(1673,21475221543),(1674,1657386792661884969),(1676,17181958207),(1677,1121523865061089449),(1679,47832917008409),(1680,21476401177),(1683,69520023853916902279889046),(1684,140202632241335),(1685,131954214576300),(1686,210015244001311),(1687,140202431078590),(1688,1062978719844098255),(1689,314460346356466018153876471812),(1691,963886880704888894),(1692,21476286526),(1693,195717969240100),(1694,1720444883825385534),(1696,1720444883556819023),(1697,59380540596265),(1698,38386899861328254300372996),(1699,1085494518957400233),(1700,1121513418693992617),(1701,3113197),(1702,1062978720179380399),(1706,20669980692),(1707,1148524568480202803),(1708,7158066364011812626543),(1709,25704612052),(1710,129208120033446),(1711,9187446939738250166418),(1712,1121526613773295805),(1715,130305551278274),(1718,1121518367436087494),(1719,20670423139),(1720,3416177),(1721,927841590474686518),(1722,1044962122311000233),(1724,28253388836),(1725,8892371093253722284185),(1726,136903627808964),(1727,122060488827027),(1728,11806817010670994260027),(1730,114850830762647346894389252),(1731,136901614297225),(1732,29058646064),(1733,855786745887121574),(1734,1153058409979240617),(1735,1603450796698271764),(1738,15167824019),(1739,226505704210464),(1741,8523224525002509721750),(1745,1040449724912836774),(1746,127008827957394),(1749,963883581633183830),(1750,8523364145386782736542),(1751,129758144454851),(1753,1144027566728003710),(1754,6369414459848749760555820544860179),(1755,9408879931715770310831),(1757,1040449724778561682),(1758,1040445326866325670),(1762,14020966815028738326553),(1763,7248240660),(1764,1148540514955804839),(1765,140202431144138),(1766,122060489056415),(1768,128657558904986),(1769,117659959255191),(1770,210560637919254),(1776,1062978719373877406),(1777,1049463522445557957),(1778,1144050659156230239),(1779,14094393462682865885246),(1780,9408897943914652590243),(1781,1004423127924138158),(1782,1144046261109653599),(1783,15503605923),(1784,1035945570563047519),(1785,8634062633576015806613),(1786,1035927978377003071),(1787,927837192025522216),(1788,945824575438152332380467150852),(1790,14094393464882962882647),(1791,1441278334797135934),(1792,7158165463548002844818),(1793,90717830266948),(1794,837769594772381754),(1795,172627486793754),(1796,1053968767917170756),(1799,7896044216645155479575),(1800,13208440770560141221967),(1801,102265185853589),(1802,1387235141550932070),(1803,1144046262184001594),(1804,1144046262184001704),(1806,206725233705086),(1807,1044962122311016623),(1808,1062978719843868847),(1810,120410080755861),(1811,1144046258962169919),(1813,963883583378350277),(1814,15348663965051882291255),(1815,122060489089183),(1816,14698406047),(1817,1044962120432017583),(1819,15503679651),(1820,129207314702495),(1824,122060489154755),(1825,72544183153916541204775006),(1829,8634076146023091626146),(1836,8560329705973794463902),(1837,59377789132826),(1838,111228554939937265145462842),(1839,175936088768574),(1840,139650460352638),(1842,1396185707164614678),(1843,8191322755908301471890),(1846,1017932277471527099),(1847,122060489220291),(1852,71032361864182091096711346),(1856,1062978719843737773),(1858,122060489162949),(1860,777516413555755586005349187610),(1862,1603410122418716726),(1866,14094366432287129591914),(1874,115461787647030320134602846),(1875,963872583362273338),(1876,1035930177400258623),(1878,106663500800151),(1886,1053962722549907605),(1887,140204444623038),(1889,1891614110291845214),(1890,8523251547150365376687),(1893,986407079945781434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2227489 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a44fc8b6510ad 0x1dec76583c90a6e 0x43c0a7803917ca 0x16c13d80a3014e) (w 0x2841ba8dd10232 0x129c095800b00a6 0x20c2050c0e7094a 0x4ae42b88931a86)) (q (w 0x13fc027413f93f2 0x53e0508312809f 0x41a0e4c477192d 0x206a083c16708ee) (w 0x71c651419d833a 0x2114144877e8397 0x2ac0228e090086 0x11623b810707b6))) (q (q (w 0x17fc51282a511bd 0x23144c68e8d100a 0x1cb439587350dda 0x21120f0cb030b62) (w 0x784440881b1a3e 0x374c02285e3061a 0x48408d84311566 0x238c57f842101c6)) (q (w 0x39c0278485090e 0x14c0a7836b0072 0x30a022c0a11a52 0x14c0a780451d7a) (w 0x14dc69c83c88187 0x1cdc4ad86070b9a 0x67422185b30e5a 0x43c06185e3061a)))) (q (q (q (w 0x14c01c80a1090e 0x53c0228ebd01ce 0x1b9450286cc808b 0xf6439a842708ee) (w 0x1ce401d85b307ae 0x14ac6f48235012e 0x39c02780450826 0x1294247803900a6)) (q (w 0x2844037403b894e 0x9ec6f08daf00b6 0x1b1402940978b22 0x1bc62783588143) (w 0x2ac71280b307ea 0xec2508039088e 0x279a061c0450142 0x352c29640e38232))) (q (q (w 0x54405581330906 0x16bc396895b1322 0x2ac1ac4133860e 0x67c22381d5029f) (w 0x16c6f082090486 0x25c05080c316aa 0x14c02284070072 0xec18384a70942)) (q (w 0x129408185db01ce 0x25e01d8039094e 0x2844aa814f088d 0x25c01d84a10072) (w 0xe425384a50206 0xe2c1ad403b8076 0x184435c85ef1466 0x1b3c2a58c3d0326))))) (q (q (q (q (w 0x1cd414b88ef1296 0x16dc25e8d570e56 0x1e6400c802b006a 0x8d457b8c5d1b56) (w 0x146c209852b1bd2 0xe4073804f008a 0x129c25284a1091e 0x14c01d837106d6)) (q (w 0x161c0b480e2812f 0x9ec6f0805b00de 0x1ba050c4070b22 0x30e3bd85870a46) (w 0x3a0412184bb1c05 0x101c5aa805b0412 0xec04b830706d6 0x40e02980e7008a))) (q (q (w 0x1bc2678c4f0265 0xc1c050810301c6 0xdc40618169012e 0x14c07380450076) (w 0x3a41094103894e 0x110c2d480ab013a 0x37841e48e8100de 0x206c2038b5500b6)) (q (w 0x39c1b880c30072 0x14dc09540e980a6 0x4bc6f08cf714f6 0x220407480e30e1a) (w 0x30c0b4810310ae 0x128402280390142 0xec1b884a7094a 0x39c04b830700a6)))) (q (q (q (w 0x9ec2cc40a18bb6 0x7e2074cb5500b6 0x2c4413e81bd079a 0x1bc6f08537027e) (w 0x5a417180e3025e 0xc1c01d8371094e 0x2840748955012e 0x14c2038039009e)) (q (w 0x3a42c380e7008a 0x13c02284070142 0x25e07380530072 0x152c0c980670d3d) (w 0x12f414b85ff0e5a 0x6401580350b66 0x346d587991aae 0x13c5838c5d0016))) (q (q (w 0x39c25384a50942 0xec1b8836b0072 0xf2200cc09700a6 0xae5aa805b04f6) (w 0x14ac039801903c9 0x131c72c4035808a 0xee03980770bc6 0x378429b89fb02d5)) (q (w 0x1cb408c86ed00de 0x101c22185b10056 0xdac0398e13021e 0x33e4027803b0a56) (w 0x6424380451456 0x14c01a803901ce 0xc3c061819c8057 0x14c01c8857108a)))))) (q (q (q (q (q (w 0x39c67c852b00e6 0x121c08780451456 0x191a015c02b0032 0x46c08385e306a2) (w 0x13c62e84871a52 0x634011866f00a6 0x264415480ab054e 0x355c51085b30e5a)) (q (w 0x29b456d8a2b001a 0xac00c80e7017e 0x8e02288bd0072 0x8c5bd8af91c0d) (w 0x43c2d9872d0d0e 0x2fc01c8a6d090e 0x22f4015801901ce 0x34c3464019808a))) (q (q (w 0xae4fc88748047 0x21ca01ac0190f92 0x141c68840398c02 0x13e00c8874808b) (w 0x27c44128505036d 0x11ec41240538752 0x19e4728cdd1a6e 0x216c03380e51515)) (q (w 0x212c25f853900a6 0x129c25284a110e2 0x6401a80b90012 0x14e6588a3c806b) (w 0xd600c803510e5 0x64033cbf910e9 0x17e41e0859e812f 0x99412f899709f2)))) (q (q (q (w 0x2475f85e509fa 0x129400c8035012e 0x20e44728b92806b 0x131c6ae8c2d034a) (w 0x388429b802a8143 0x131c00c85ed0bbe 0x277c1d0402b806a 0x14bc0508daf04c2)) (q (w 0x27e43958537118a 0x128400c884b0b66 0xd4263852b094a 0xae00c802b10ea) (w 0x11442b184391281 0x32406587f918f6 0x1b3c5c982b90366 0xa442dc872b118a))) (q (q (w 0x1f9c3bc883911ca 0x2eac27440a18f66 0x28442540c388ae 0x255407f886b10e6) (w 0x4da050c2450bda 0xbac5c98171184e 0x1b3c303822705d2 0x1cdc4ad8687118a)) (q (w 0x16dc148872d0e56 0x21ac425883911ca 0x30a071c51b01a7 0x37842d08daf1836) (w 0x23a4367853708a2 0x16bc399872b13ee 0x21ac19b84a7091e 0x30e00c80350942))))) (q (q (q (q (w 0x23bc486822d02d9 0x3784391808d0516 0x1b942e685371b5e 0xe341c4895b1322) (w 0x16bc061872d0e6a 0x1ecc435886f1096 0x91425387790fce 0x14ac0ff80e30afe)) (q (w 0x6424784a1006a 0x7fc25284a70142 0x128401a852b0056 0x292a015c019091e) (w 0x39646ae85350a06 0x1294250826504c6 0x6400484c7094e 0x131c2828d748143))) (q (q (w 0x3961e986948187 0x14ac073ca8b1095 0x2406180a11d7e 0x25401a802b0032) (w 0xae00c84a5094e 0xd62648e4109f5 0xccc050c02b0bc5 0x3fe015870881d3)) (q (w 0x244c47284b501c5 0x16bc396895b19f2 0x3a422580191096 0x38e00c88750056) (w 0x2fe2081ca2b00dd 0x163c71041078032 0x121a095c4c70076 0x40c1d889e30146)))) (q (q (q (w 0x14dc6f08b910b36 0x97c03980770b9a 0x2cc42ee812b028e 0x41c07f80e310d6) (w 0x256c01580e90032 0x28e02785af0e5a 0x121c0878e5b1095 0x2e447c87c9061a)) (q (w 0x64051802b0bc6 0xec66c8d5c81c7 0x99401a807701c6 0x6405180090bc6) (w 0x15451740358056 0xffc2ab8461090e 0xec71085350b76 0x177401a80e3098e))) (q (q (w 0x2e42f1826311f2 0xac00c80a30012 0xee0e38dbc806b 0xce401d821d1175) (w 0x6404a403b8bc6 0x25c05d80351a5e 0x6455340a38056 0x28e04b88bd0146)) (q (w 0x178c26383390ebd 0x38e0c081d08177 0x163c1d0852f1aba 0x3a626384ff0a02) (w 0x34c42588e50969 0x6405180970a36 0x6447585e281a7 0x2d64015803501a6))))))) (q (q (q (q (q (q (w 0x2c52069c0970056 0x3a433d84f5034a 0x211414885ed07a6 0x131c42b80350176) (w 0x178c515830d0bba 0xac00c80d303fe 0x25c5ac80970146 0x2c73340978056)) (q (w 0x28c7178b308147 0x25e0158097006a 0x372a051c4210909 0x2de03a80b707ca) (w 0xac04b8b59020d 0x4941fc404f809e 0xa140e140978016 0x24282803a81a7))) (q (q (w 0x34a01dc0190172 0x46402d803b060e 0x121404b807107ca 0x154400c80b9090e) (w 0xec53a85ea8077 0xac4e282c9090a 0x28419d85e50012 0x6402780b9006a)) (q (w 0x25e01585dc8077 0x25c01d80b709d5 0x2e400480350056 0x105201dc019009e) (w 0xe8201dc03b0056 0x2d6405d409786c6 0x2845da833a8143 0xac004803b0bc6)))) (q (q (q (w 0x6402780b9006a 0x153c3c785988033 0x4ec09c82b88057 0xee0c18c30806b) (w 0x29e4027c67d0455 0x2abc40e40a18636 0x8c444140b799c6 0x1e00c80068177)) (q (w 0x34e25680190961 0x1a2c42640e982b2 0x14142e240ff9076 0x41e1e3804a8207) (w 0x46623c8cc113c9 0x4960cc8545195d 0x20cc42381991539 0x4ae33882dd05b6))) (q (q (w 0x20cc097c50b0b91 0x19c409582a70332 0x4ae3978e1d0512 0x1d40ac84371ad9) (w 0x11ac64889048267 0x389c5048842826f 0x202452488348273 0x4fe5878e650277)) (q (w 0x2f220a7cbfb1a0d 0x2f7473241338266 0x24d434b867d13d2 0x19c40a841698d26) (w 0x211a0b5c9e90ea2 0x2ac5fd416d9aaa 0x59460188d482e3 0x2024464831f063a))))) (q (q (q (q (w 0x1e9c3b687db106e 0x256c0b882890bae 0x1b9434989350d2a 0x1a5c338816d0d36) (w 0x2eb407941718156 0x18c430e80d11806 0x22418f831d0cce 0x20dc40481651406)) (q (w 0xa24147819b0f4e 0x112c01482a9055a 0x5b42f4857f03ae 0x3465eb80ab02e2) (w 0x1f6c40488d11b89 0x75c46489d90eda 0xc5c2148d8481e7 0x59450184b90632))) (q (q (w 0x200c434881d108e 0x5c407987950f9e 0x19d4372866d126a 0x34606886710e86) (w 0x941ae805706ed 0x35b4482809d087e 0x110c23580d1091e 0x33240b5402588d6)) (q (w 0x25440a8405788d6 0x5a441e409d827e 0x2c3462f80ab013a 0x15c2478905017a) (w 0xc6c6ea4057961e 0x26a417f409d93b2 0xa240a740d1997e 0x4fe18d883c81e7)))) (q (q (q (w 0x221a0a7c79d10f1 0x383c15e41518a7e 0x1f34702416b9726 0x1dc11d4171974e) (w 0x21b20c0c3a1083a 0x67643b81838032 0x29e20cfc35d09e5 0x13240cf41b39682)) (q (w 0x21f429f80fe836f 0x19f436981b281ff 0x124c0d9c63f0ea2 0x24441fb852c837b) (w 0x74600c81508387 0x32bc67041d596ce 0x79600c883c83c3 0x7fe24981f3908e))) (q (q (w 0x81e3f780191005 0x2ac60f84cb0315 0x63417482a903fa 0x2644186890d0516) (w 0x62e16182bf0d0e 0x2dda104c53d18ed 0x123c04e421188f2 0xfc610409d817a)) (q (w 0x8764ea85c88427 0x171a118c2dd19ca 0x253c6d5421d843a 0xc6c1448002846b) (w 0x380414c8254847b 0x90e007800d0016 0x90c123c0190d21 0x1a744d1425585b6)))))) (q (q (q (q (q (w 0x1b0452d82d5061a 0x90c16c82af0002 0x36ac510866f1b66 0x3400780951abe) (w 0x95436681650016 0x13f44884243848e 0x35cc0ec8df684ab 0x9761238db30486)) (q (w 0x18fc12e850b119d 0x2c23c8b6f1b56 0x90c6b9800f001a 0x9761238db3012a) (w 0x35ca050c2890141 0x91c6d98243037a 0x357c6d5825d0d9a 0x2c006800f012a))) (q (q (w 0x110c055823c812b 0x2c6af87228487 0x345212ec00d001e 0x25400b87530e2e) (w 0x174c006800b001e 0x2c04a80171ab2 0x36ac249800d001e 0x98e1238db304ba)) (q (w 0x98c36485050759 0x98e006800b001e 0x1e6412389af1b65 0x3c04a801704c6) (w 0x9746d5800d0016 0x25604a8abe802f 0x124404a85030759 0x2c006800f002e)))) (q (q (q (w 0x16bc5364017848e 0x124c11a4095802e 0x288c3904235891e 0x3a944ec85d714b6) (w 0x340058a210cde 0x1cac49a85cf001e 0x3c006800b046a 0x91c6d9400b812a)) (q (w 0x1dc1a1400b8016 0x3e48785de801b 0xa9a04ac74d1051 0xce4005423586f6) (w 0x20b416c8840848f 0x98e282800084bb 0x9662e982590bad 0xbc0188a190f4d))) (q (q (w 0x12ac254800a84cb 0xce40e5800a850b 0x31bc62241cb866e 0x34c42028960852f) (w 0x31bc2428c3501a6 0xe64022800a854b 0x13d215fc4a90956 0xe5c5b842c3898e)) (q (w 0x71c28082c285c3 0xbae01381f485c7 0x122a0e1c4c70385 0xfec2964115822a) (w 0xbbe186834685db 0x14bc1508af50385 0x139a0e1c4c70a5a 0x11dc011844915ea))))) (q (q (q (q (w 0xd3c0b2881d10ee 0xbbc0e182ff0262 0x44c2db87370c0e 0x14b420d8a930016) (w 0x9a42cb84c70a5e 0x9fc02d88a104fa 0x8e28085e70b32 0x5c414880e50e81)) (q (w 0x8a072c84710b2 0x166413480e505da 0xb8c28084c70b2e 0x27dc70e40238bce) (w 0x2a011c0230a6e 0x1b6036807100de 0x2c12037c55b1139 0x13ec33b807182b6))) (q (q (w 0x156c40b40e59b76 0x238c03641c3903a 0x1b2178ca2b05db 0x54c1a140b38166) (w 0x343a17ac30305fa 0x1e7422a430b865a 0x2c4c0ad800a8627 0x1182195c5dd0bbe)) (q (w 0x1d4006433b8b7e 0x5340a582d4801b 0x171c28485e88297 0x884042414d8b92) (w 0x280c186806b0342 0x75c0c68c9b0d2e 0x2e8c4d5406b82ca 0x9a40d28389069e)))) (q (q (q (w 0x327c0fd81f7112a 0x200c3e7879500d6 0x21a42bf816505b2 0xb642e489e51a92) (w 0x3ac6a480490a16 0x36616b80d880d7 0x2941e18b3b0b35 0x3294005827d02fe)) (q (w 0x2960e3850109f2 0x12411f81a103ed 0x37c06a80a5083a 0x13d46d284cb09f2) (w 0x14045928d9b02ae 0x56400540a5838e 0xa8403640d5884a 0x332c10c818703f7))) (q (q (w 0x88628289b8830f 0x2a119c23301a5 0x8fe4a989551612 0x20b2150c30f0e61) (w 0x1af420843438a7e 0x4ea1a2c2030cca 0x37401b416b82d6 0x37606988f8806f)) (q (w 0x1b20bccad502f1 0x291441340a98152 0x213a1a8c82d1046 0x3143fa4355862a) (w 0xe2436a89f486b3 0xd8e0ba882086b7 0x117c23181591665 0x22bc237839105b2)))))))) (q (q (q (q (q (q (q (w 0x1d0a009c0150026 0x2b2a092c8b7024a 0x14e13a853900a6 0x10ca1b4c2dd0205) (w 0x2cfc44a4373891e 0x132c036437b90d2 0xb6468243818992 0xe1e00c88768707)) (q (w 0x640d186611095 0x27bc11b81a0871b 0x87c024838f993e 0xe8e28282d9115e) (w 0x19f430382b70275 0x21dc48987430e92 0xe8c0b88b0f034a 0x640d18009071a))) (q (q (w 0x63433f89128277 0xe341d1850503ea 0x4ec00c81a30012 0x36243a442b78092) (w 0x5c415b82691226 0x68c004838d0746 0xe3409d8da30032 0x17a4081413b8012)) (q (w 0x36458f8e2e856f 0x3fa06cc019038e 0x5c45cb874f1346 0x356c4f440ff90ee) (w 0x88460480fe871b 0x640d180090276 0x123c1c6887681ff 0x3fe00c81a301fe)))) (q (q (q (w 0x13e426482210741 0x141403b81c515a2 0xd042d48b24871b 0xe3407f80d9134e) (w 0x2428280190346 0xb743ad813b05ba 0x341206cc0090276 0x10fa07fc47905ba)) (q (w 0x2c1cd8b211ace 0x1d4715843e8277 0x13d427981e70276 0x5e41a68df28277) (w 0x16a408f8d7f02b6 0x3b2a08fc3810996 0xe0421f8c6f14ba 0x341400c85e90276))) (q (q (w 0x4ee06c85050b86 0x3fc28280190049 0x2b420d1cd0505b2 0x4ec03b81c502fa) (w 0x4ee28280d90346 0x10fc13383bf05d5 0x1ee413e88e3067a 0x368c56883810bd2)) (q (w 0xb6400c81c5008a 0x36428285c31a0a 0x47c00541a38276 0xf6c21885e8823f) (w 0x7ae1cb84f903d6 0x99e0368d950889 0x19f4303816b19c5 0x17340b887430e92))))) (q (q (q (q (w 0x33441208b530aaa 0x99c1dc859b0a6e 0x1b400c85c30bd2 0x6940e081e70726) (w 0x47c4cf84f509e6 0x6409d81a303d6 0xb6428285c301fe 0x211a08fc0d91a0a)) (q (w 0x174c40e888300d2 0x20ea034c73d126a 0x4640d5413b83fe 0x5ae00c8a271546) (w 0x2dfc09d80690b99 0x1a600c846b02d6 0x7dc188827f0341 0xa340bb416b83f2))) (q (q (w 0x18442fb819b0446 0x308c1a78cff0c42 0x1b4c303831f193a 0x1d0c3a480f50ce2) (w 0x15cc2b881650b9a 0x20dc41d813b097e 0x1e9c3ed88411012 0x5de4238b7f0eda)) (q (w 0xa2450c8ced0231 0xc6c29f88f28233 0x19f44ad8aa30b9a 0x5dc00c81190cf6) (w 0x64235847500d2 0x36407f81a5038e 0xb641c74069823e 0x5ac2f441198a0a)))) (q (q (q (w 0x1bda081c5050206 0x13d42d4893705ea 0x6402c82790472 0x387a03cc0790f92) (w 0x1e4141807702fa 0x1ee449b879680f3 0xbd41ab416b8032 0x16427a85a902d6)) (q (w 0x6340138c570342 0x1243e4807903ea 0x1662013c0190622 0x165a03cc1ef1676) (w 0x13d426484f9083a 0xffc6228c3682d7 0x24dc508416b82d6 0x5ac02d84f50702))) (q (q (w 0x9c02481f504fe 0x40c2df802700f2 0x6403483110232 0x11d4024846b0a0a) (w 0x9e06c80ff023e 0x2f5a034c46b0439 0xdec44f40798bd2 0xf2c6fe41039136)) (q (w 0x2ec081c7c90206 0x11d42e1411f8032 0x36403c85e9023e 0x2ea08fc0270032) (w 0x4400c81031afa 0x3642a8811f0a1e 0x2a3c43e411f804e 0x27320b5c88f10c6)))))) (q (q (q (q (q (w 0x268c05e884104ba 0x24d422b8b8109d2 0x1d0c39e86d31506 0x34cc4d141778926) (w 0x1e243fb87c302fb 0x115c0628962831b 0x23240c687510da6 0xe2424981d702ee)) (q (w 0x63623c88ce82ef 0x15d42bb8177102e 0x142c58180d90ad6 0x640138c61023e) (w 0x113456380f482ef 0x124c29f85730ae2 0x38b20d0c0270ad6 0x173441f8df512b6))) (q (q (w 0x21ec23585c905b2 0x47c28580d90342 0x686013853f0ad6 0x21f2097c12f023d) (w 0x8f40de80ab161a 0x1fdc3c4825d102e 0x9da0d1c56b0f86 0xd3c0cd83191652)) (q (w 0xa2430389671406 0x15bc2b6874902ca 0x2d9c551881d108e 0x68c103889b0f9e) (w 0x2fb409782dd05b2 0x64270800903ae 0xc6464e8064825f 0x2dc338867d0da6)))) (q (q (q (w 0x2a8c0358743108e 0x20743ca82070712 0x324c630817708f2 0x64097847508d6) (w 0x1962708009023e 0x2002097c4750299 0x10fc2218dd106ea 0x68e08f8514829b)) (q (w 0x227c6f681b310fd 0x36ec22e8a6e8357 0xa6c14e80e48367 0xe7c5e5815b0a9a) (w 0x6ca072c473114a 0x16a42a641b38f26 0xe7c0d9815b01ca 0xb6c2398bcb114a))) (q (q (w 0x6640f8822a81cb 0x1e3416e882f0367 0xa2444f87fb0f8e 0x36920f5c843182a) (w 0x140c238899f01ae 0x7be00c888881af 0x21ca0f8cc81105d 0x7ae0f781eb124e)) (q (w 0x7ae0f58baf10e5 0x7ae0f581ef0bd1 0x42448e80b502cd 0x1bc2084c2cf0216) (w 0xa644528109020e 0x6ca083c0db05b6 0x13c4bb41678512 0x6ce0d78c20809f))))) (q (q (q (q (w 0x7de14484bd17a5 0x7e63c58d670a59 0x7fe008878b1acd 0x17220fccc6f03f1) (w 0x36c09b422388f2 0x99e2f48bae8483 0x349a13cc0b50885 0xa0e2d482d1030a)) (q (w 0x7ea167c1ef1bd9 0x17a45ff41fb853e 0x3164627806c853f 0xa142c4801685d7) (w 0xc460f5881885eb 0x1b2046c08d00d9 0x27c036429d853a 0x29e053806c813f))) (q (q (w 0x1b2091c12300d9 0x37c03640b18162 0x47608e806c81bf 0xa72036c11700d9) (w 0xa6e45181178536 0x7ea14ec2990615 0x4745ab430b9582 0xd061488c50867b)) (q (w 0x2232003c1a3000d 0x45c73c41a3837a 0xdd6144898686af 0x6c20b4c2af02d1) (w 0x2f3442641b19976 0x264a1bdc48f0926 0xc742ea438182ca 0x14fc169438d8ad2)))) (q (q (q (w 0x213a169c4c710a6 0x1cbc2d98857004e 0x14fc16985cd0e86 0x8721c7c4c710a6) (w 0xb7400c800908f2 0xec6004884e875b 0x2cc2cd827b00b5 0x14246be8b0d0772)) (q (w 0xde464484070a6e 0x37c482849f1bd6 0x20842358e1706ae 0x3b2a13dc3b1189e) (w 0xec4235827b07ea 0x117c2478b3684f7 0x2684375893506fe 0x14fc6be836b09ae))) (q (q (w 0x12f413d885317d2 0xec4235885110b2 0x9ec2858d1a84f7 0x9ee1d8846b1c2e) (w 0xde642c83ad00ad 0x1d4c15e8bdd13d1 0xeb638088e90d06 0x2f41dcca8713d1)) (q (w 0xdfc6b68463091e 0x11ac0b883ad1356 0x20d41bc8821035e 0xec442c885104f6) (w 0x21640b883b884f7 0xde64288835035e 0x87202bc30900ad 0xee641083ad85b2))))))) (q (q (q (q (q (q (w 0x235213dc27b109d 0x1d446a085fd04b2 0x2a6c15643bb8926 0x29041dd86711af2) (w 0x75c3b887df0f56 0x216413d884d152e 0xee61dc88510762 0x1d0c464875102f9)) (q (w 0x142c16c8ab682fb 0x26406287f51042 0x114422b8c231356 0x15dc0be86d31506) (w 0x124c1c48a8f0dfa 0x11d440588490092 0x1f7c3d583b908f2 0x21641d884bd0ee2))) (q (q (w 0x9ec4268e1710a2 0x26ac04c83588773 0x1b4c541845108ae 0x124c1dc8ec286b3) (w 0xef642c827b109a 0x2a0c22b8c2317b1 0xe2437e83bd0da6 0x214425e87710fbe)) (q (w 0x216424983b9106a 0x202a1dfc27b109a 0x20d44268211037a 0x3243fc89aa8783) (w 0x33ec1bc81a70196 0x1dc43ef867d1506 0x6bc42688590926 0x20841de8851106a)))) (q (q (q (w 0xec41df88490782 0x3261dc827b10b2 0x1bb44c8872902f5 0x213a065c6ed1a76) (w 0x326064817b8032 0xd2449c831d11a9 0x37c09b41a78b9a 0x15a430e896884f7)) (q (w 0x10b4647858b0b1a 0xec624c8c6886f3 0x21340b281911b2d 0x141407f80791016) (w 0x10b42e7857f0192 0x64442643b9892e 0x24d45c7883501ca 0x39742c087111016))) (q (q (w 0x159c24b83a90192 0xd1a0c8c3b91042 0x115a1dcc5cf02e2 0x2f40f18d8f0756) (w 0x4340858a410156 0xdec42684b902be 0x12c1dc82db01ca 0x32407f84791042)) (q (w 0x3062085c3a91096 0x21346be8d6d06d6 0x59425c848f0926 0xec4647810b1016) (w 0x1ac436986e50c0e 0x1c7457586550ce2 0x1f7c3d587150e36 0x212c0c8842d0ee2))))) (q (q (q (q (w 0x9d43038a1c8217 0x1ba41d88378821b 0x1f7c3d58821021a 0x214a086c42d0ee2) (w 0x24d40dd89470186 0x12e441a86dd05b2 0x1e44268493037a 0x1240b2810d0a0a)) (q (w 0x173c2bf80c91016 0x212c0c8842d0752 0x99c1dc410d8216 0x9d42e786e90c0e) (w 0x212c08680ff1042 0xde2086c57f0192 0xec43b887df0f56 0x10b40c8810b021a))) (q (q (w 0x11d4552410b9096 0x42c424810d8a06 0x173c2bf884b0192 0x2742085c17b10b2) (w 0x11e4060415f833e 0x57a0bdc447087e 0x13f42d5811708fe 0x2bac597843e82bf)) (q (w 0x57c1c780c88323 0x42c42a80c9109e 0x28440540c99096 0x1dc43ef87ab08f2) (w 0x42e426883510b2 0x1dc43ef87ab0485 0x213c00c88591096 0x42a0afc0c9106a)))) (q (q (q (w 0x64064815f08d6 0xbaa064c84b109e 0xb6c3ad410b898e 0x67e18d822a82bf) (w 0x34320ddc5751261 0x165a121c9bd0aea 0x205a133c4ff0862 0x14fc43142eb8a7e)) (q (w 0xe3e29f887c86f7 0x258a1dcc49d1931 0xc9a1dec53f0a96 0x294c29f854b0f12) (w 0x1f242bf83bd028a 0x24d42e982590bae 0x332193c5b30e56 0x18d407784d5153a))) (q (q (w 0x152c30a899b075e 0xe143c4843b08ae 0x189c2b8896b1326 0x1acc4c8832700c6) (w 0x24d42e986cf0e66 0x1cd437287f10e56 0x18e24985b30e5a 0xe7c070842f01bd)) (q (w 0x1c9c06f40ef873a 0xebe0ba80c8864f 0xefe00c80b901b2 0xf061c7836716fd) (w 0x3c27c81790ced 0x4040c088f90bbe 0x2ec44cb8bff02ea 0xbac26482e709fa)))))) (q (q (q (q (q (w 0x17940ba400f8782 0x112c157800f0203 0xce420f8532801f 0x255447c85df0b2e) (w 0x2dfc0ba84fd0bca 0x169a007c537001e 0xb6411182eb18aa 0x9c3e4850b05ce)) (q (w 0xd920bcc8db02a2 0xa5429f87c30f12 0x10e43a886710cfa 0xc8433c87c50876) (w 0x9c581817916fe 0x5e6145849302a2 0x6062358d1b00ad 0x5e41c7815101b2))) (q (q (w 0xb9c28581d116ce 0x14fc44741798f92 0x5e400c8174852b 0x127c005417982a2) (w 0xf0c2cd43398946 0x2c12f817f008a 0x13fc5928d9b02ae 0x1160e38ca50536)) (q (w 0x368c2f380d319f1 0x13fc005827d0b32 0x11416c81c7194a 0x256c0c5812882af) (w 0x16e416a872d065e 0x351c26584c9006e 0xb64021829b038e 0x14dc3e48157008a)))) (q (q (q (w 0xc9c48f88da806f 0x1f2427f8399122e 0x55e2498b66808b 0x121a0bfc48702a1) (w 0x54471b81230466 0x62e02281790192 0x1ff402686a90bfd 0x2642d084390a96)) (q (w 0x115c22887f1005e 0x54400c8b670926 0x1cd436786e51302 0x62c02185b90e56) (w 0x1141c780370686 0x63a0c5c37f06f6 0x18cc3158a1f015e 0x276c0a280cd0872))) (q (q (w 0x115c228802f0132 0x645b384931346 0x264449a86cf02a2 0x10c2d9872d0e56) (w 0xd0c0af80eb055e 0x62c022838f006e 0x13e2022c37b06fe 0x9ac1de40998cee)) (q (w 0xc5424d80cd868e 0x1cac49a812916d2 0x1cb44ad87370c0e 0x63e197833c8317) (w 0x8ce3e484ff122e 0x214a193c1790191 0x1cb44c8853f0e9a 0x10c01b83430b66))))) (q (q (q (q (w 0x2a119c233064e 0x13fc02282331c66 0x13fc5b187c906f6 0x236a022c37b0f92) (w 0x57c02383db08ea 0x10c41cb803709fe 0xde3e4804506f6 0x8ce0ea85cf0bcd)) (q (w 0x8bc181812302a1 0x8ca117c2810472 0xdec0228267006e 0xb5201bc7c90a6e) (w 0x5fa022c1c705de 0x13e421280451d5a 0x132426585a9038e 0xd0c117818a808b))) (q (q (w 0x16a426584c9008a 0x1cdc303826900ee 0x8ba022c0430b66 0x7341cd818b022e) (w 0x351c27a84f30686 0x1cac49a85fd008a 0x1f2403b8b670b66 0x11ac46d40458086)) (q (w 0x73c1728c2c8317 0x36c5e882ea839b 0xce40a8422f817a 0x26341178467039a) (w 0xdc1a185b10e6a 0x14040e384f8839b 0x7363e481cd0467 0x118c5c685bf0b31)))) (q (q (q (w 0x37c5d982d3039e 0x13cc27c8179022e 0x73402184fd0e4e 0x1f241198a550a6e) (w 0xb2c26484fa839b 0x54211cca5501be 0x8e403884fb1826 0x62c2f342cb839a)) (q (w 0x19dc6e4841f0b2e 0x119c03881cf09da 0x1f240e6823908c6 0x2d9a0c5c2cb0a6e) (w 0x123c00584a90bae 0x2d9c5b482d285cb 0x24d41728337065a 0x13f402185b10e56))) (q (q (w 0x123c165818b09f2 0xc34038823908ce 0x1c63e48233039a 0x123c4b683270085) (w 0xcdc5b3832d061a 0x25fc51b83bc8317 0x1cac39b89350c0e 0x13f402141cd8b62)) (q (w 0x179a0e6c7c9039a 0x3bc2cc82d10676 0x97c5b3818b039a 0x14dc12281cf066e) (w 0xc341ce81170f92 0x56c0bf418b80e2 0xe7c0c5800b02a6 0x181c066415380e2))))))))) (q (q (q (q (q (q (q (q (w 0x24d44bf81350e6e 0x71c1a185b10e56 0x45c0a980e105aa 0x3360218071073a) (w 0x5e60bc8aef0191 0x38416a84f1019a 0x1c41ce811702a6 0x175c09e83bc819b)) (q (w 0x1cd449a898d12fe 0xd0c01f85b10e56 0x13f428082eb0086 0xb5412280ef01b6) (w 0x1f240668c110016 0xe7408b839f006e 0xef2066c15300e2 0x26341da89750c4e))) (q (q (w 0x1cac39a86b3126a 0xd0c01f85b10e66 0x13f428082eb0086 0xb5412280ef01b6) (w 0xdc3e48c110016 0xe7408b839f06fe 0x3be066815300e2 0x256c18a833d0251)) (q (w 0x5e402185b10e5a 0xb542788a6f019a 0x45c0a980ef01c2 0x230a066c071073a) (w 0x2d9c2f182af1b6e 0xe7408b8153019a 0xb64052407180e2 0x132459083a1008a)))) (q (q (q (w 0x14046a382330b52 0xdc1d487c90a6e 0x1160e88071071e 0x5442468e370245) (w 0x109421081750192 0x29602281d10736 0x3240a8812319a5 0x295427987a1001e)) (q (w 0x114038838f014a 0x2a052c7c909fa 0x3c0e780c9031e 0xe8452a84f309f2) (w 0x1324577400f89fa 0x1c41c78045001e 0x2943e480370752 0x3e02281d1075e))) (q (q (w 0x10a022c4250145 0x2d9c01b800f00c6 0x3e038838f03a2 0x25fc2eb84990779) (w 0x16cc39588c516a2 0x2dfc15982910642 0x18fc0ea4037801e 0x18e2db872b126a)) (q (w 0x27640a8848f1b99 0x1cac49a88e716ce 0x2dfc031838f0b6e 0xdc0ea4063801e) (w 0xde2db872b126a 0x2c15e839f1401 0x123c1de824504ae 0x27642ea897f071e))))) (q (q (q (q (w 0x2d9c5e3863f169e 0x231401b806303a2 0x2dfc2db872b126a 0x107c1954037801e) (w 0xc9c031c5e50bba 0x13f429b85e50b2e 0x1c63e480370086 0x9c051c2df1761)) (q (w 0x10c00787c902a2 0x11e44cb40a5806e 0x1c9c71b82ec819b 0x175c1c78151091e) (w 0x5d40ec80c90c7e 0x2dfc27e80ff0686 0x1c45b3800f178e 0xdc02188db0f92))) (q (q (w 0x172401382de81df 0xbac0de838f08d6 0x2d9c0078b7f01de 0x10c27e88db00e2) (w 0x3e0a887c9006e 0xdc40e44037852a 0x6641ea40718722 0x10ec0ca82a681df)) (q (w 0x25cc1ad8c230b4a 0x1bfc35186f91322 0x1c0432d8c25181a 0xdc1c48b0309d2) (w 0x55a08bc00f0686 0x84a094c7c90bca 0x2c0c27487010cb6 0x3c1a180370712)))) (q (q (q (w 0xbac5d788da827b 0x45e08b8129027a 0x1b4c15385a513e9 0x1bf40be813d8ce2) (w 0x2ebc2f2812916ce 0x14fc0cc87f711b6 0x3c58189730f92 0xdc08b81ad0062)) (q (w 0xeec5b341538686 0x9a4213859d0bca 0x194c35781e3076a 0x6643fb8c9b0196) (w 0x1f2429b853f0a96 0xfc01b838912e6 0xc40d4815305d6 0x32e01b8343022e))) (q (q (w 0x2d9c0b5817702a1 0x3c581853f03a2 0x32c01b844b0752 0x6431f8b668197) (w 0xd0c03289ac822f 0x45c3a88a83145a 0xe240658b7f02a2 0x19601b800f1606)) (q (w 0x9628583090049 0x6bc516893f0579 0x242358b030686 0xdc032838f001e) (w 0x2f1c5bf8a830cfa 0x1f24012801916ce 0x64032838f0752 0x22065c00f0012)))))) (q (q (q (q (q (w 0x1941c7800f1afa 0x45c1178136822f 0x641d483ad0686 0xe3c007800908d6) (w 0x1d44065863d00ca 0x2d6c0c482fc822f 0x2bbc1b0893701be 0xb0416281750192)) (q (w 0x172409b8019075a 0x2423585370022 0x1aac6fc4153801e 0x1a5c3e187f70aee) (w 0x2f1c0658d3d0baa 0xea44b9815316fe 0x645b38037022e 0xe3c6be8065071e))) (q (q (w 0x196007800900ca 0x179428e895305e9 0x19603281508197 0x45e274825709c9) (w 0x1ccc47481bb0779 0x24d456f800f1606 0xdc0e88b670e56 0x16bc395893517b6)) (q (w 0x7445b380650086 0x21c5ed83bc80cb 0x16bc395893515be 0x262a0a9c1d5006e) (w 0x1f24032837b08ea 0x5420abc1530086 0x3c1ed83a5008a 0x142423a80eb008e)))) (q (q (q (w 0xe3c0de8b7f1a92 0xdec46d8d0916ce 0x54c02187c900ca 0x90c2fe81a682d7) (w 0x2a0c4ad89350c0e 0x1b8436f86dd0dd2 0x267425c87c30fee 0xe3c094816b084e)) (q (w 0xdc0078b0312e6 0x1941bd8d0916ce 0x1f2446d815702ca 0x542094c1530086) (w 0x10c5868d7d1156 0x236c075812902a6 0x59c10883428253 0x1941bd89730636))) (q (q (w 0xbac29f87f70f86 0x236c0e88b670252 0x2dfa0abc1530086 0x4a41758157180e) (w 0x1941bd81530086 0x322441140658f92 0x20cc08383508253 0x11e4644882b06c6)) (q (w 0x1942e687431506 0x17245cd85e50a16 0x11e416d8baf09c6 0x54e644881e820f) (w 0x41c23c806514c6 0x20ec184815282af 0x1794423856b151e 0x194271883f02ae))))) (q (q (q (q (w 0x41c41b8841097e 0x5ae16e815282af 0x55e083806502ae 0x41c0ab816b1735) (w 0x9c41e415780ca 0x1d0a0b5c06502a6 0x1241c485cd156e 0x11ac23a883b106e)) (q (w 0x142c0b5883f0b92 0x1db43ed806502a6 0x54e0ab88090f4e 0x17343a486070109) (w 0x75c042c165089a 0x1f6c420857f00ca 0x5ae0ab88090eda 0x5de3768ccd09ad))) (q (q (w 0x55c0a9816b05bd 0x5ae2638aee82a7 0x3220bcc505134d 0x4c4180417f8002) (w 0x62e2638e6c8313 0xa2418d8c650b99 0x6a60928832831f 0x1d3a0d6c125103d)) (q (w 0x6a444f41bb82ee 0x726092882c8353 0x7360ba80b90191 0x74605780051b69) (w 0x3b443f81691a0d 0x19f442181390682 0x8ac00182d910e6 0xc4444f83150002)))) (q (q (q (w 0xa2c3fd878d0f8e 0x292076c1ef0192 0x69c043889111b2 0x1e343e385e902ca) (w 0xa642e6889f0ff6 0x5a660280d0814b 0x8ac18f80a51c4d 0x7ac34b87430ea2)) (q (w 0xc443fd878d0f8e 0x2a052c019113e 0x344197832d19a6 0x2dd457f41a7980a) (w 0x2c3422380e901a6 0x2e42438cd30916 0x37bc627810283ab 0x11d41b088430246))) (q (q (w 0x110c223887f0356 0x2e400c8311161a 0x40e0f58c050b52 0x2ac0d3823d1085) (w 0x7ac2d4810303aa 0x227c3fd878d0f8e 0x2f744ec41038032 0x4e471381ab1206)) (q (w 0xc440818aef1086 0x19f405c8019113e 0x73443640a5814a 0xa8c01d80a68207) (w 0x30c2d58339090e 0x2e40048505098e 0x364436403b90da 0x21b400483a30076))))))) (q (q (q (q (q (q (w 0xce405f800a8077 0x141426380c313d6 0xec08140a7804e 0x24b201dc46b08e6) (w 0x122c669800b1c62 0x313c1788123053a 0x37d40b340bf95de 0x1efc3f98785107e)) (q (w 0xa643d680be81b3 0x234c5468160817f 0x1bb437287130412 0x1f3c640842d0de6) (w 0x47c41988030f2a 0x227c44d855f0aba 0x220c23c881d0032 0x15440088d7d087e))) (q (q (w 0x2fb444a850310d2 0x21dc4468019113e 0x225400c88848207 0x4e628185610ab2) (w 0x58644d8019110d 0x4e628185610272 0x143c41787c91911 0x1f2404241398272)) (q (w 0xc4444b87fb0f1a 0x2140eb8514810b 0x156444340858272 0x21400381a7910a) (w 0x2fb444a40858272 0x20a402981288357 0x141409c88890253 0x73644380850f92)))) (q (q (q (w 0x10fc24984791c85 0x444388d7d10fa 0x21428281390aa2 0x2160e680191136) (w 0x643e48ded0e95 0x2142ad844b039a 0x4e405288548273 0x4e6042855b039a)) (q (w 0x15440088d7d10e5 0x156c09c887f039a 0x73400c8103010a 0x21f40de825c810b) (w 0x75c3b38bd70b8a 0x173c2f4855b010a 0x28f2081c55b0392 0x70a09cc2710a92))) (q (q (w 0x722081c5cf0206 0x156c081876701fe 0x3b42e241038ac2 0x21444485e9014a) (w 0x227a052c1030b9e 0x39b2076c0a503de 0x2d2c44341038e4e 0x72609280ec8387)) (q (w 0x2940d58019034d 0x2940b041a781da 0x69c06b812882c3 0x3b429d801905ba) (w 0xb7405281a902c2 0x17a45eb887681af 0xad20b0c085014a 0x2d1414882750542))))) (q (q (q (q (w 0xad20d5c809100e 0x20f4187829118e6 0x137c0e081ab1052 0x3b405e82c7161a) (w 0x13d40d2801901ae 0x2143938e6d0192 0x6ae2358161034e 0xa1460881c505bd)) (q (w 0x13d40d589050956 0x58406b81a709e6 0x1f246e340d7810a 0x24142ed80d10192) (w 0x2c34055809f09be 0x2f5c06b85a90996 0x5840d380850e4e 0x35e0b0801910da))) (q (q (w 0x35c4ac818302c1 0x7ec2d540d7810a 0x220c506884682c3 0xb3411b8d2a8357) (w 0x71c16c89ef0b52 0x22320e2cc9f02f2 0x75605281cd823e 0x75441980531135)) (q (w 0x14e07680a510d2 0x2fba0eac2db0445 0x263435a80f90ba2 0x3e601f8165085a) (w 0x3e438d87c915e5 0x4a20ecc0ed085a 0x640ec882d0a72 0x69c0ea8049038a)))) (q (q (q (w 0x6440980ed010a 0x217c042805303aa 0x14a094c0530032 0x204a094c1290306) (w 0x70a0e2cafd14a2 0x3fc4148af30aa6 0x221c29d885f085a 0x1b9418689c283b3)) (q (w 0x2d2c3a18747142e 0x764409814f02ca 0x21e442f8887085a 0x64052819d107a) (w 0x69c06b80530252 0x20a2029c08501da 0x2940e488330032 0xb6414d8b2481af))) (q (q (w 0x14ec1d341298396 0x64436888708ea 0x4a441e805301da 0x14c0d380850032) (w 0x2e9443b408581ae 0x69c05280850bd2 0x90421f405380a6 0x2a8c6458742810b)) (q (w 0x20ca06bc89b113e 0x2d2a06bc0d7039a 0x6aa076c31b1292 0x333c36c85a30d06) (w 0x31c1c481af142a 0x142094c883108e 0x220c09485a10b4a 0x2c42214051908e)))))) (q (q (q (q (q (w 0x6cc1d587bc8253 0x7dc12786530df2 0x1adc32089c0833b 0x2c341b580ab0766) (w 0xdfc434881d1afa 0x20cc40e8869007e 0x5645e48b0c834f 0x11ac0d38d6d08c6)) (q (w 0x72e4e7889e8393 0x31bc5b080bf1d95 0x1bb44468d7d06d6 0x118c05e89ff0c76) (w 0xfc23581c9034e 0x21dc4198869103a 0x3ee07d8136834f 0x22540cc84bd0339))) (q (q (w 0x20cc423847310d2 0x226a0cec1a710ee 0x1d0c3938a070316 0x11cc0d4812b09fa) (w 0x39840ce81a7108e 0x62c07280848317 0x2160d3847310ee 0x35c2638aef075d)) (q (w 0x2bba0c5c1d50a2a 0x1eb408483c5099e 0x62c0838e610532 0x21dc16d804b08f2) (w 0x2c43f083768097 0x22346d78443087e 0x281c44d85cd0a6e 0x6a4730812b0e86)))) (q (q (q (w 0x12c423887708f2 0x314063826e8097 0x17da084c9ff1406 0x130c30a82ab015a) (w 0x34ec26c81390b46 0x664379871b0cea 0x1cec0b040ad8a8a 0x22541b5837f098e)) (q (w 0x1ad43e083b7076a 0x1e0c44680c9015a 0x1e543e7889f085a 0x2252056c03f1006) (w 0x4ae1bf838904aa 0x23140d582991cc1 0xa1c0d281df0ca2 0x131c27e85ab0586))) (q (q (w 0x2074434803f010a 0x4e641981990096 0x225402880bf1cc1 0x21444180ad0272) (w 0x21a4419804b103a 0x2fc4464051911a 0x5d408440ad9cc2 0x340c1a48a1d0496)) (q (w 0x1d2431e86e50c0e 0x5942e687430e8e 0x20cc01f88030f9e 0x214441805100ca) (w 0x12e025881d10d2 0xe4c26381611cc1 0x14602585031222 0x2a8c25f81910e85))))) (q (q (q (q (w 0x11d4028889b16ce 0x21dc419804b0332 0xf41bf83d880a3 0x195c47481b30f7a) (w 0x2a74127867306d6 0x12f44198199108e 0xcbc0054085912a 0x301421880d1053a)) (q (w 0x42614c844507ba 0x2140568b671911 0x21dc23a81a90a12 0x12e025883300a2) (w 0x2a2028c0b10889 0x216098811507ea 0x2b645089f3113d 0x4567258be50915))) (q (q (w 0x1d82098c1230605 0x304222413985ae 0x11d466b418b86e2 0x67620180508323) (w 0xd3a0d3c0190f75 0x6a6040807f130a 0x2af458689a30fd5 0xc541a58693126a)) (q (w 0x20403f89910516 0x81c3f381a90ffe 0x1f1c114887e8103 0x24340b784d30a8a) (w 0x7430880ab161a 0x2044c886bb0552 0x1a1c18a828b044e 0x21ca0d5c95b0b9a)))) (q (q (q (w 0x6ae4ad81ab116e 0x8a20d9c4c70a5d 0x35bc132861102de 0x2044c88921121a) (w 0x173435d828b044e 0x19f44ad8687062a 0x23520e4cb690ea2 0x26d43dd8813018a)) (q (w 0x12f408b84570dfa 0x35246ff8d810712 0x2a0c30381c903aa 0x2da43a887570da6) (w 0x2043768b9510f2 0x1940d982270b9e 0x1a1c18a86bb03fa 0xa2c4ad85cd0a6e))) (q (q (w 0x602062c1ab0a16 0xb9c06281818a16 0x264404a40c58356 0x2af42214095818a) (w 0x184404d8cee818b 0x4d425e89b50d3e 0x31423c80d31bfe 0x6045b487570c0e)) (q (w 0x2044c886ed05ce 0x7f40d581b3044e 0x43c66985370d76 0xa2c605848f1c0e) (w 0x256c2e68065012a 0xb9c1b183150d0e 0x2564c8874d0b9e 0x254087c00910d9)))))))) (q (q (q (q (q (w 0x1aec0fe80650366 0x256c2e683150a6e 0xd9c42340958d0e 0x20744f2804b00d6) (w 0x22dc44f413588f2 0x31404a895b026a 0xe1c00c89910516 0x6064368135812a)) (q (w 0x6ae09a80951119 0x100c2118d7d01b9 0x56c35d81fd0a62 0x342447c85df061a) (w 0x151444440dd8bca 0x1a1c0c0853701ba 0x256c2e68065026a 0x26246e241358356))) (q (q (w 0x18b415481d10b62 0x186430a86690cca 0x1d344648a0711a6 0x256c145888b0f02) (w 0x4d404086871322 0x89435d41818032 0x7264c8890c8357 0x44403081410355)) (q (w 0xa2c5038e890136 0x19942fd86490d0e 0x8b4040801f0c32 0x1860e4895b0b9a) (w 0x72434386bb02de 0x140b7861a8137 0x192434f809b00c2 0x173411685fb09a6)))) (q (q (q (w 0x204343895b0516 0x7b2002c1c9003e 0x285465083e1032e 0x31c46286cf1432) (w 0xc6446a401f8712 0x283c68180b7062e 0x1e543e7880302ca 0x19b454e8847103a)) (q (w 0x21a400f86dd0d26 0x200c235847513ca 0x225440e88470f2a 0x158c5a681b080c3) (w 0x181c2a38c9d1846 0x19c43698a83190e 0x72c37086e915d6 0x227c0b287951006))) (q (q (w 0x2fc42c8373097a 0x11d44348895111a 0x18403580d713ca 0x12c43b8479103a) (w 0x18415b804a80c3 0x5841fa8c448103 0xd9c1528859088e 0x20416c8847111a)) (q (w 0x11ac02580d7098e 0x2074030847513ca 0x2d22040c87708f2 0xb0c095848f034a) (w 0x21640138e3705e2 0x1ac42383670346 0x21a403085050102 0x11e423a89e5103a))))) (q (q (q (q (w 0x24b2030c04b10ee 0x26440b086951a42 0xbc4245816d07ea 0x3ac0558c4d180a) (w 0x20605f80610886 0x12c04082311039 0x9fc106408180c2 0x2c41838b5500b6)) (q (w 0x3cc423409b84f2 0x20740b2804b00d6 0x3b2c1f683f50136 0x110c055808110b2) (w 0x1ae446804b00c2 0x18403589831119 0x21dc02580610462 0x22340ff843e80d7))) (q (q (w 0x18402580790a1e 0x20643b806b01ae 0x2ac4418a131039 0x352442380610886) (w 0x2c6204dc04b10ee 0x2b3c434809b0bd2 0x135c379898d0d6a 0x184025843f06d6)) (q (w 0x12f4040888310ee 0x1ac44f8545112a 0x2042828aa48103 0x12e025806100d6) (w 0xa02030c4c7182d 0x14bc2cc802b04b6 0x124c01d87ea80d7 0x27e2040c8030fe2)))) (q (q (q (w 0x2e43f7409b80ca 0x1a5c32a8c0c816f 0x3da06bc1d70052 0x124c10340f38c0a) (w 0x50600289448257 0x4e6166813905a9 0x268a036c06d00b5 0x1fc041812b0e0e)) (q (w 0x1ffc23587e68107 0x3143f3416d8352 0xa2401486970ce2 0x1ffc0b683830fb6) (w 0x31606b87d70352 0x1f4c3ef80ff016d 0xdd434a80c7012a 0x1f5c03f831b0692))) (w 0x1fac0d487ff01ae 0x3fc207018a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,11275329595),(1,38385682394220593839915012),(2,3416123),(3,8855491125801930940616),(4,136904634491092),(5,13825851550),(6,139651869827254),(7,15705366637),(8,129758010237125),(9,9187446933141247565976),(11,136903023509662),(12,2089179),(15,1022569605499641445604432936964),(16,23891640325),(17,76775940216086230847529086),(18,628948804481543224874180722857),(19,1121524965579645097),(20,2621457),(21,9445818462457674088621),(26,1396146124410331167),(27,15704367206),(28,131955624050769),(29,139654688612567),(32,145138219417609),(33,136355146301549),(34,14698537159),(35,11275534473),(36,13423018121),(37,17047691390),(38,224853080801284),(39,38385682416748487581417476),(40,7969952814328316182681),(41,136905305702511),(43,616566985277810478990073602175),(45,13691617436),(48,1085496718316462281),(49,1148554810352083131),(50,1917037),(51,16644915412),(52,9372067503963463155881),(53,77380144848958515431882920),(54,7527145383217088184475),(55,9150665994297548857451),(56,70125630596977421876273305),(60,9372067517708633825493),(61,819753550150434983),(62,1477307135977652241),(63,15502598161),(64,1585406723523026961),(65,69824827342865),(66,4766908531723662293540040319647894),(67,210015244574799),(68,11807285363036437938208),(69,1144050657008746559),(70,13020446739),(74,229264885538875),(75,963883583579685063),(76,8560329694978141315230),(77,1917049),(78,122605680975927),(79,106663500800149),(80,38386604753945026233417732),(81,77380440019379490542387352),(82,1121528264315101295),(83,9187564043225844605097),(84,7158138430403755819156),(86,139654621692030),(87,151734215417874),(88,959373384130699413),(89,959373384130732181),(92,136903896236219),(93,1144046262184230998),(95,129207314636983),(96,107212853936277),(97,1121525515335098537),(98,15503908881),(100,16711630906),(101,1148554810352132283),(102,9445854494553160720537),(103,10256777031044749778965),(104,855786745484230805),(105,122609909481630),(106,122608902586519),(107,335889),(108,1035927978377003049),(110,777503422879783291222234931259),(111,968380584794800279),(113,819750801170038951),(114,1121523315238166681),(115,131955623936168),(116,122609909481623),(118,572019282465873975),(119,2029367050631957889032),(121,544953148775776264),(122,69826236891198),(124,15828265744090731454489),(125,5050889508714959228579277362634901),(126,54666793493983938971538508696350932996),(127,1121523315103834265),(128,1157562009606488123),(129,8560329705974465749179),(130,129206173646957),(131,9187564044874709131417),(132,328071252490214743209334861936117387821192),(133,129208120000695),(134,9372067517708566700233),(135,16711991508),(138,8634062623128910315674),(139,1612345298024710191),(140,9187518980837935956104),(142,873801142920011931),(143,1121528264315855017),(145,986394983572717723),(146,925737),(147,876585),(148,972894630520832153),(149,6376054801),(150,129205368479907),(151,1144051208845598904),(152,66195846807381092850811042),(153,41376886855392946000521438505370574997),(154,27986436155),(155,75264118741675603815604374),(156,64684541936387270162825371),(157,117659958763574),(158,15532622432507947196452),(159,119858982281279),(160,991291),(163,1049465171914481850),(165,824256599485063327),(166,8634062633576015929516),(167,981902378725998615),(168,15705260141),(169,9187564044874709123126),(171,9187564044874708885558),(175,1121523314298642585),(176,15168192699),(179,38385682416750136848859140),(180,855786745484214421),(181,129208119943351),(184,139650460467263),(185,20669849635),(186,17047027771),(187,15385706071992776360034),(188,1121523315976364201),(189,1121513418358546588),(190,1039908019604576970277799378948),(191,136901681283199),(192,27986485307),(193,2089172),(195,8080547705979137286298),(196,7010605014608973611157),(197,7969952817077162311832),(198,1121523864859648153),(199,972895725535723575),(200,1121513418694000809),(202,19948788823298508457033732),(203,12618036865013010325529),(206,581897108317601721167803334809),(207,15495837009306342965252),(208,75264266333618397846036587),(209,1144034157958455321),(211,2088967),(212,991249),(214,100066833342518),(217,129758144553130),(219,127558852583619),(220,10847144907794660253730),(221,14131327474980526850146),(222,69824827285529),(223,1062978719843836067),(225,208922914537585),(226,871575682120922989100517957726),(233,1144046262183968822),(234,1121523864859762841),(237,8053252101),(238,14094645607625941917732),(240,884772),(242,17114251318),(244,1053962723623387284),(245,136905305038960),(247,17114726512),(248,1603413420014436459),(249,12214845494),(252,8855495625552126607557),(253,13020651699),(256,9445818463005818986669),(258,8634040089182888378454),(259,1032209),(261,14094366414690983952478),(268,846779546229661850),(270,1144051209046786217),(271,15503646883),(272,1121523315238051993),(273,1121523864859771033),(277,15495837013154633662468),(281,1085494517078352041),(282,169339019132978),(285,9445818460806795608232),(286,4685720703697921556484),(287,140754602877111),(289,14094924830806597451855),(291,1148531167496429742),(292,1661872247864344584),(294,1058467972921122988),(300,210015244501039),(305,1121524415823077435),(306,20805238791),(307,9445818463007362638025),(310,1441214006856900640),(315,11216124826914795126824),(317,5050889508714959228579277966860450),(320,97318457409704),(321,8486524692189158899862),(322,140202699579566),(329,7382851626),(331,986398282778607765),(334,1058448729051619482),(335,9372067517708566601881),(344,89620667891861),(351,9408879931715770458281),(353,129208187412646),(356,8523382158137434161310),(359,131955757547615),(368,1085494518957596873),(369,1085496718316200105),(374,999919526820143266),(376,1058467972921122978),(377,8523413686633763471555),(389,8707921670763829485747),(392,136905304703000),(393,103371201177205632706166854),(401,9445818463005818871979),(402,210015244214303),(404,11946778787),(405,140754602803387),(412,122610245099694),(414,8633950029289935356063),(415,1121514519010992287),(418,235231277369251942769885536290),(422,70729171052474814881349786),(426,119859250716735),(427,8670942610373790417079),(428,573052621612068031150915475365578162700292),(433,139650460352552),(434,762591013505184932004009918468),(436,1153058409308037273),(439,178125716103234),(442,34088551710742),(443,112163609419970),(444,7464241205068825627570452272562180),(446,1725010614383083588),(448,1720568580225490969),(449,1121523315305275561),(454,210015244656687),(455,128657222639702),(465,9187518998431061581976),(470,1144051209046778025),(471,139654688358568),(472,193522569969695),(476,14094852773211485650975),(477,1039908020194913311933639737348),(479,136904902926548),(503,1085496717980688557),(504,932356736383549611),(507,119860459299015),(513,129206039650474),(515,8892389109851255054537),(518,1657386792527847503),(524,126941269766614630185648198),(533,1148554810352263352),(550,876589),(551,130307363242181),(573,136902687924377),(574,1396185707433091110),(580,1117021365884354628),(601,4169459615997373055008),(602,8120950846),(654,1148554810351902895),(655,1058470720022175893),(656,74961259701105538850275352),(658,8437762202212180584148362973986820),(675,195720653889581),(702,1896134204673851490),(741,9445854489604351402137),(748,115461271264321231934701630),(752,1153058408100077721),(759,14351864145614343290884),(761,973113960601574097728225460228),(762,195720317820963),(763,14647012050793696116740),(764,9445818460806661603504),(765,220455034290180),(767,66527030706212),(769,1720571878760570927),(771,3547457),(775,3252489),(776,213308208709636),(777,940872817347320859417028640772),(778,217706255220740),(779,124825206806384765433315395),(780,222654057545732),(782,14351918195407746891782),(784,14610172612439680614406),(786,111230030895653536008077418),(788,13577704450542265024620),(790,3252501),(794,3252503),(798,3449113),(802,3219739),(806,963886878691418171),(807,3252519),(811,3481897),(813,3547433),(815,3219755),(824,3449141),(830,3449143),(833,3547447),(834,3383611),(835,3416379),(839,9150409311109021220904),(840,119860593279134),(848,231453774987314),(849,3514711),(851,3252549),(856,3449161),(871,3383639),(873,3449175),(882,3514721),(886,3416421),(887,231460418977890),(893,572017632728244265),(894,4685936919366223913033),(898,3481963),(907,3481969),(908,1053942376886517823),(915,127558852731075),(916,195719982325801),(919,3449209),(927,210015244632151),(934,20670013481),(941,1121523314298650777),(942,1121523315104096440),(944,117658147291287),(949,8560329705973458780318),(959,7248166932),(965,1080993117480984771),(971,999919528095285400),(974,981884784526155799),(982,15772180658),(988,139652943757487),(994,1720444882952609847),(1006,102266125508775),(1010,1080992569067528389),(1014,8485961683952426385438),(1016,23623090193),(1108,66527030820914),(1110,14462598659850004201478),(1114,1040453574143418569),(1115,3113073),(1116,1720444884026351671),(1119,34156213174254881469030473),(1120,66527366266918),(1122,3383607),(1123,3088695),(1124,3113005),(1126,1062978719374139562),(1129,216056987779076),(1130,23575750781114927538028548),(1131,62129655324720),(1132,15772475570),(1134,11437445230550093021225),(1140,3481959),(1148,140204444623070),(1149,7382851658),(1150,1725000717771325547),(1151,1630365194897940522),(1153,210560637919257),(1157,8377204657113369460430432069058590),(1158,20670013476),(1160,129208187412678),(1163,1044962120432017571),(1164,108211478892380371997573199),(1169,20671053829),(1170,8523817015),(1173,195719982514212),(1178,3383679),(1179,124808261599429),(1182,56629412716585),(1185,3137657),(1190,125736255201705019729961010),(1193,140754602877135),(1195,1153058408234655928),(1196,1121523864994226360),(1197,3416445),(1198,3121529),(1203,7248166948),(1207,118478235595455469220659206),(1212,170432825581606),(1213,2523141),(1215,210015244378174),(1223,69827109437534),(1224,3416373),(1226,2629941),(1227,1153058409979633880),(1228,616563659809352239834249511062),(1229,1477228511835529224),(1231,1044962122311327945),(1233,210015244443710),(1236,12684984469),(1237,196819494158374),(1239,572019281995948105),(1240,7584145476),(1243,9187406393047214530718),(1245,1080963974650716214),(1246,1720444883556876367),(1252,23892639749),(1253,8707921653169563066538),(1259,1720444882482847799),(1260,210015244501047),(1262,63477898215835742925400477146015645700),(1268,1720477324451766366),(1273,991345),(1274,12618036868861838114889),(1276,991340),(1278,1040455772227027113),(1279,153933305790472),(1281,21475344409),(1283,3113067),(1284,170428463505430),(1293,1441321209710395437),(1294,21475229721),(1300,175925820317721),(1305,14351958748145626693636),(1306,1477228511432826888),(1310,1657386792527667248),(1311,1657386792662171721),(1315,8634112146777865838632),(1316,175930383753241),(1324,9187320822454331687062),(1328,1720444884228071518),(1330,1396185707433091094),(1333,1022436976006627531),(1336,1144050660901961848),(1337,1333127614860410888),(1339,20669866004),(1344,129758144553162),(1345,3449191),(1348,11806880061063025877047),(1351,4685968447312663076937),(1352,97318457401512),(1353,14027415752),(1355,6912581673),(1356,118761551200325),(1358,20669980708),(1361,208924256845950),(1370,963877533245440151),(1373,1540340484101881943),(1378,1153058408100339881),(1382,210015244632123),(1385,1044962122310951075),(1393,3416301),(1394,202317723713616),(1395,9187523502580377649304),(1397,3449189),(1398,1441268440266637425),(1399,15168135351),(1401,1657386792527724585),(1404,17114579007),(1405,562167573737144375381204210022444532023300),(1406,981904030073552968),(1407,128656686538949),(1409,15705358435),(1414,136903627808916),(1415,12483739699),(1417,140754602647727),(1419,170428262178854),(1422,1148554810352271576),(1427,1603459595475943460),(1434,1058450378654703779),(1435,1720444883825385566),(1436,8523751527),(1444,3468379737511575207961),(1446,21475319839),(1450,132507057873052),(1453,1679549),(1454,9187518984687434784937),(1455,1121515067961434281),(1460,210015244501051),(1464,1085494518957547718),(1468,1085496715363246236),(1471,128655075156022),(1477,34155142983842989260980228),(1482,139652608213087),(1486,3456766605433942619773933980811573315894378502),(1487,25234964698),(1488,229254751731771),(1492,60450460368278315520409607),(1499,4685968447312394436646),(1501,14295793685),(1503,572004985593094169),(1504,69824827342873),(1512,1261048030589820950),(1515,1153058409375523029),(1517,25636626463),(1518,1121514519010205719),(1519,69822948122649),(1525,9187478466035623321762),(1530,69826236604441),(1531,17113538623),(1536,1153058409308414153),(1537,1585336893124976672),(1538,10403119253),(1543,5152311451789907329214400867582106),(1552,162730472685576),(1553,1540282755446284355),(1554,19864559623),(1559,9187478464378637303832),(1561,1121515618521759768),(1562,14698496159),(1564,9150639029325103300719),(1566,1540282755445858323),(1567,1941625),(1571,7932955736241568293017),(1572,8523595835),(1573,12101392913613734617113),(1574,15772115107),(1575,15772082339),(1578,210565000028185),(1579,12684927138),(1581,218254668898322),(1585,72544109439017634902868104),(1587,1540282755446251587),(1599,1720444884228071486),(1602,1058450378587398298),(1604,884777),(1607,34155032316881648364863492),(1613,127242135901217813786836996),(1614,20669734931),(1622,20670341156),(1623,28253716516),(1626,129207314702509),(1631,855786745484386458),(1636,14497259541),(1641,14698537114),(1642,1035932929870848162),(1643,1121515067961442473),(1645,1044962122311262411),(1646,62129655234601),(1652,1004406083547381919),(1653,7969961822627082551445),(1654,1396185707164614694),(1656,69824827318297),(1662,14094708658021262049311),(1665,1585314902892421152),(1669,1144046259231064176),(1672,1044962120431952041),(1673,21475221543),(1676,17181958207),(1684,140202632241335),(1686,210015244001311),(1693,195717969240100),(1694,1720444883825385534),(1698,38386899861328254300372996),(1699,1085494518957400233),(1700,1121513418693992617),(1702,1062978720179380399),(1706,20669980692),(1712,1121526613773295805),(1719,20670423139),(1720,3416177),(1724,28253388836),(1725,8892371093253722284185),(1726,136903627808964),(1731,136901614297225),(1733,855786745887121574),(1734,1153058409979240617),(1741,8523224525002509721750),(1750,8523364145386782736542),(1751,129758144454851),(1755,9408879931715770310831),(1762,14020966815028738326553),(1766,122060489056415),(1776,1062978719373877406),(1777,1049463522445557957),(1778,1144050659156230239),(1779,14094393462682865885246),(1782,1144046261109653599),(1784,1035945570563047519),(1786,1035927978377003071),(1795,172627486793754),(1800,13208440770560141221967),(1802,1387235141550932070),(1804,1144046262184001704),(1819,15503679651),(1820,129207314702495),(1839,175936088768574),(1847,122060489220291),(1858,122060489162949),(1866,14094366432287129591914),(1875,963872583362273338),(1876,1035930177400258623),(1878,106663500800151),(1887,140204444623038),(1890,8523251547150365376687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2227489 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc3404a8b5d0fbd 0x173c04080830dbe 0xe0c06287eb040e 0x35c3eb807f0fb6) (w 0x81a03fc1a90ffe 0x1f9c235821d0b9e 0x6a43ff80d70fae 0x2ac58687e68103)) (q (w 0xa434b86710552 0x20416c87db0512 0x35c3eb81a90ffe 0xa44ca8d548103) (w 0xeb43ed40299992 0x1fbc00c84790052 0x6a43ff80d70fae 0xa400487ee8053))) (q (q (w 0x6a43ff807f0fa6 0x1f6c6a4807c8053 0x1fc437086b1037a 0x1fac06b87d70256) (w 0x2410380290102 0x6a43ff807f0fde 0x6c01688d48053 0xcfc436401b8052)) (q (w 0x641428dad0bc6 0x204a03ec4c709e6 0x2fdc1ba407f8032 0x53c41e81651692) (w 0x70403e801910f2 0xdfc27a81a50186 0x1414263817909e6 0x3fc0c1407d80fe)))) (q (q (q (w 0x4ec2e9407d80fa 0xfac02d407f9172 0x85c107811d0226 0x1f3c24984568103) (w 0x1a8c041c7bb0032 0xbc01989ab0dfe 0xcc46040b78062 0x26aa062c7cb0062)) (q (w 0xeb43d340c79506 0x30844bc803b0f46 0x26ac380865b0d06 0x1edc018802d0066) (w 0x3140d387cf016e 0xbc0b280f28077 0x69c2f440b7805a 0x40c06440c58afe))) (q (q (w 0x194c01b8095098e 0xc40168c211912 0x1f3c01d87bf09fa 0x29c3d140378bca) (w 0x3143e387bb006e 0x1eca01bc03b0f7e 0x172a01bc03708d6 0x3bc3d140958a0a)) (q (w 0x11cc3d38289012a 0xc4016802f01ca 0x25601d87bf006e 0xdc2828bd70f65) (w 0x1962053c03b0f7e 0x265c3e38a7301f2 0x1ebc018802d08d6 0xec3df80371802))))) (q (q (q (q (w 0x2543cf80a70f46 0x69c3e740378f66 0x1c2c503857a812b 0x1d4439f88c911a6) (w 0x115c36886d312b6 0xbc3ac80330926 0x1edc01d805f00ba 0x17604a8029006e)) (q (w 0xbc01984931751 0x69c3e7805d0752 0x1e7a02ec0370f6e 0xb401781d513fe) (w 0x1efc02e87af0a06 0xb63d986390076 0xce01780330105 0xa2415d86810d46))) (q (q (w 0xc4017802d0f4e 0x1eda016c0370f6e 0xb436780370066 0x16d44638264805b) (w 0x1ccc32b8c24805f 0xc601687cb0b62 0xca01bc0b70f3d 0x1edc2d7872b0d9e)) (q (w 0xdc01687cb01b6 0x1f2a019c02d0f96 0x1eaa01bc02d016e 0xb5c6cd8299000a) (w 0x16c439680370f3e 0x1f2c01d87bf0066 0xc43d14033805a 0xb43e5802f0066)))) (q (q (q (w 0xbe06c882a805b 0xc6014802d0c25 0x234a019c0290c21 0xa430a40378052) (w 0x136014804c8077 0x17ea02ec0290c31 0xb430e405f8052 0xa431040838052)) (q (w 0xa44564095805a 0xb42f740a7805a 0x31601685f6816f 0x35e016802912dd) (w 0x36e01680291739 0x326a077c02d1715 0x2bea079c02d0052 0x17ca081c029005a))) (q (q (w 0x8aa089c029005a 0x3512095c029005a 0x323a0b6c029005a 0xd920b7c02d0052) (w 0xb45194179805a 0xa40168524834f 0xb401480fc8353 0xa401680a081fb)) (q (w 0xb401480028143 0xb4014823c8007 0xa401681948357 0xb4014804e832b) (w 0xa40168166809f 0xa401683ba82cf 0xa401689dc8363 0xa4016817c8383)))))) (q (q (q (q (q (w 0x726014835882fb 0x72e016802906f1 0xb60168029033d 0xca00fc029003d) (w 0x2dc01940298106 0x22144fa885e833f 0x379400c888a839b 0x766091848a83a3)) (q (w 0x86c22389a919d1 0x16a0efc01500e6 0x32fc1f68c85010a 0x2262042c12105fe) (w 0xca419e406f80de 0x37340ad8121060a 0x21461a41e383f6 0x78c0fd815b02b2))) (q (q (w 0x3d2042c121090e 0x22840e880430116 0x56600c806513f2 0x56414c832f0699) (w 0x21400a812100e6 0x78e71c808482b3 0x1cc0ac8339090d 0x3020acc1e30242)) (q (w 0x2bfc22381df00aa 0x30d40f1808500ea 0x1d66e6815908f2 0x48403a8115087d) (w 0x1d60f18085002a 0x452037c05300dd 0xcdc12340858246 0x56626482f2822b)))) (q (q (q (w 0x12608c8d490091 0x1dc2d5807b09e9 0x77e67484ae80f7 0x33b41868ebf0095) (w 0x4da0f1c1af11ba 0x5544cc41338266 0x340c08980a682ab 0x3274611825917b6)) (q (w 0x19c436989350dca 0x5943a1873d0e8e 0x7b60de883c8227 0x16b442f8afd19ad) (w 0x1d0c0e1888883ef 0x12c33885e500fa 0xe0c41e81ab1aaa 0x6ac41e41ff8f02))) (q (q (w 0x22242f2804b075a 0x2ac0ff88851362 0x11ac6be8b0d06d6 0x31c0be41ff8f02) (w 0x362c1c486fd034a 0xc3418e835503ee 0x28441e8bc105b2 0x1e042f2804b172a)) (q (w 0x2860ff8879097a 0x26bc42f8d4903d9 0x3dc0cb801a818f 0x2bac31e86d30a8e) (w 0x3bc2b18ae4832f 0x1c541a7827302de 0xc5c18c81970d2e 0x1e0441e814f06ea))))) (q (q (q (q (w 0x3be0b2887901d6 0xb640fb8d710351 0x22242a2816501de 0x7fc43c87810142) (w 0x12610f80488143 0x64c35081a70065 0x259c25f87430336 0x1f4443800f0386)) (q (w 0xa243c081bd0096 0x7fc43c8889107a 0x3ac05088850092 0x3c2f281a2801f) (w 0x2844428049107a 0x3e07581ff10f2 0x1f66be81331619 0x6f40258d1906e9))) (q (q (w 0x20f443c814f02ca 0x3ac282804917ae 0x6c07b40a1801e 0xc5c18c88c91a06) (w 0xdd439e86dd0c72 0x21e40a78165003e 0x3ac3c0850b17ae 0x20f40078ac510be)) (q (w 0x6a077c0a1110a 0x9b407b801b892a 0x18e42a38d030972 0x7c37586dd0d26) (w 0x20f407587810f3a 0x1f443c8165085a 0x221407580ef1112 0x3c562885f0142)))) (q (q (q (w 0x45c00d81c4803f 0x2a0c3728547076a 0x1a5c34d8aeb0d62 0xc3408a84091406) (w 0x10b425e80eb0b5a 0x31c02585df0712 0x255c2e3888910f2 0x217c00f82d91b1a)) (q (w 0x284442800f158a 0x12f42be86e0801f 0x183c04a401b8a8a 0x3f41da81630082) (w 0x7e21683890972 0x4dc0fc878b0a3d 0x922050cd7d161a 0x5bc3058a3d0082))) (q (q (w 0xe2400f84950106 0x158c00d80a110f2 0x75c3c080530aca 0x3fc442847b08f2) (w 0x151416e81f7085a 0x204c0c6850b1112 0x1bbc6be401b801e 0x22fc51f88790e2a)) (q (w 0xb740fb85450036 0x222407f8885097a 0x3c409818d0a16 0x87c08c400f90da) (w 0x7e09288888037 0x10600781251051 0x31e249813d0361 0x21e4235827b087d))))))) (q (q (q (q (q (q (w 0x2bbc44284cf018e 0x217c644854b02d6 0x3c41481990f02 0x552075c2990f5a) (w 0x37c2578073065e 0xd5c627839517d6 0x11d414c87ad00c2 0x2a5c6bc81b080e7)) (q (w 0x236444240ef8332 0xdac039887901de 0x142416d8d870212 0xa640758475025e) (w 0x21b400788290f02 0x106020804b1112 0x1e0441e813f02cd 0x3222039c00f1052))) (q (q (w 0x1cc02080eb82a2 0xebc025800f1052 0x151466e4041801e 0x14dc34280dc80e7) (w 0x1d34644866d10da 0x221446281e281bb 0xa2454e84fd0cda 0xcc420f883d0476)) (q (w 0x3740648b130656 0x1042f288f90bbe 0x3ac00788290332 0x20a400f800f1052) (w 0x7e5cf800f801e 0x32b40558a9909b5 0x2a4c10040dd855a 0x32d418585310262)))) (q (q (q (w 0x934626854f041e 0x3be00c800e81d7 0x209c075838f1911 0x13f4284850b028e) (w 0x12c2498b95091e 0x47c10240f781de 0xb3c0258493014a 0x313417840a5972a)) (q (w 0x2e5424780a501fb 0x217413a88d6814b 0x51c2828503104e 0x124c5ca848f014a) (w 0xb3c2a282cf0096 0x12a052c0ef01ee 0xb3a07bc49301de 0x3dc43e41098a8a))) (q (q (w 0x3b62ad80ec822b 0xb6441382750965 0x30cc0b280ed0276 0x17146f6855b01ee) (w 0x6402580b90b86 0x3f408a40ed801e 0x294247800f01da 0x3bc05d40ed8212)) (q (w 0xda441340bb81ee 0xc545fa80731022 0x32408480190096 0x2ec07b82cf01da) (w 0x1cc2ee8b9480e7 0x3dc4134073891e 0x3dc48188108177 0x1752076c13b0636))))) (q (q (q (q (w 0xc6c076c0ed0342 0x2e42f08d8d0276 0x6402580730a36 0x178407640ef801e) (w 0x3bc06483150a36 0xefc00780190096 0x1cc6c6800f0a36 0x3be0328c8881db)) (q (w 0x3b607681270175 0x11f40d98ae30cf5 0xb0c01581a50fba 0x33a015c2e7098e) (w 0x6ac31a80f71452 0x25fc0ed81b5012a 0x37c45328b1719fa 0xac33d86950e9e))) (q (q (w 0x16b409d8291026a 0x23e40258315014a 0x1cc24780ed022a 0x23e46c681748057) (w 0xae039802b091e 0x2e42e1847501d5 0x23e45ca802b0192 0x29403980ed022a)) (q (w 0x123c07e402b891e 0x15ac47e8d3c80e7 0xc6c0398115091e 0x29600c804b0276) (w 0x1940b3801d0efd 0x12c05d82890636 0x4ec0528df1004e 0x7600c804b00e6)))) (q (q (q (w 0x29640c28e6f0245 0x6344db84870ec2 0x2bbc03a848f0a16 0x3bc05d40a58172) (w 0x17a4039801d014a 0x1e5a00ec02b0032 0x3524742850b031a 0xac00c85e9091e)) (q (w 0x24171802680e7 0x6401585e900e6 0x12c00e817e80e7 0x1ce03980a58032) (w 0x4d434a80f71511 0x740648009031a 0x29428580730276 0x2601580190bd2))) (q (q (w 0x69416181a10229 0x19ec3a7897900fe 0x2942858009026a 0x7406480730276) (w 0xac00c85e90096 0x197c0534009801e 0xae0508052803b 0x254c25584590131)) (q (w 0x13f44cb8ebf11f2 0x98407140738bca 0x266488805280ff 0x2860888645014d) (w 0xa12052c0e50745 0x151431440bb9b6e 0xe6415f845e81c7 0xc6c4a640eb88de)))))) (q (q (q (q (q (w 0x2a442ce40ed8512 0x23c15c40fd8a5e 0x25e66d80968213 0x6aa027c31b009d) (w 0x1d3c4f441159992 0xb9c0ba8135075a 0x5a422141178096 0x77c75684608233)) (q (w 0x1112093c1310432 0x166c1e183cd19d6 0x143c62b8d6103ea 0x2c13e8215024e) (w 0x46466a800d067e 0x170c2f483ad189a 0x4e00981fb0a1e 0x4c032818f02a5))) (q (q (w 0x17a41d6804b00ae 0x20ea08cc50f0b86 0x19c46aa88091782 0x5a418685d70ea2) (w 0x10fc055837103f6 0x2408b80c90886 0x45e1d6804b0232 0x110c21f82970081)) (q (w 0x43c08b8041821e 0x16c65a80b0822f 0x2d45aa84071bc2 0x2fc07740b180ea) (w 0x225406c81d71c2a 0x44205ac00f0032 0x3aa40468e07169a 0x2fc627864910a2)))) (q (q (q (w 0x14dc032805f1b5e 0x1a543a185cd1192 0x19b44c886710d0a 0x6444a80d9016a) (w 0x35a046c785001e 0x280c50e845104d6 0xd4c430846910f6 0x18b406280af06da)) (q (w 0xdc01d886f0892 0xa3c26d80ab06d6 0x32b415685a5051a 0x6643c2854b054e) (w 0x1b3c39689910dda 0x16c439b86070e56 0x23444940b59912 0x23c62d408d816a))) (q (q (w 0x286c5048a030076 0x1cdc303872b118a 0xa2439689910552 0xc6401a8348811f) (w 0x1cdc303872b118a 0x2d60928842806b 0x35e41c80ff0359 0x10b407c871b15e5)) (q (w 0x20ec4ad81a881b3 0x207c28280790b9a 0x35c404816501b2 0x20e43b6800f0032) (w 0x35e41b85450afe 0x15fc06b81e503a5 0x366285818c81af 0x3be161807f0365))))) (q (q (q (q (w 0x85410783390499 0x3e4466819c81f3 0x5d441d80c9189a 0x1db4077883f018e) (w 0x7842a5853702a6 0x20dc06c881f0332 0x20e423c8b1d108e 0x441a40ef907a)) (q (w 0x55c07780b1108e 0x110c2f4801905ba 0x20f423c85c30032 0x13f409281ea8163) (w 0x11e42f0881f0b86 0x233402840ef9072 0x3134007801101f2 0x31c0ba883b0192))) (q (q (w 0x20fc3b685cf0023 0xea428a81570332 0x32242a5853701de 0x11e42e185e1103e) (w 0x2d2063c1f31072 0x207c06388370a12 0x20e423c85e10b86 0x11e405885c8816b)) (q (w 0x4441b40b19072 0x13f42848847107e 0x152c5bf88430bca 0x66464481250a6e) (w 0x2d441c84790eda 0x210a008c81f0162 0x142c0c880c781ae 0x2c42de88390022)))) (q (q (q (w 0x79408b4011816a 0x20e423580110163 0xdc0cd80f2816b 0x12f437e80a702fa) (w 0x1db45e0831f063a 0x6442380111012 0x4ec0078837107e 0x2c205ac0b51076)) (q (w 0x20e400880b508ea 0x15fc03c88388163 0x2d62e780b10a0a 0x2c4012806102a5) (w 0x173c05a88431072 0x3ac03980c6804b 0x960588025108e 0x211c41a8171177d))) (q (q (w 0x5841ae82c880e7 0x141406184c71222 0x640398075004e 0x9441d8839001e) (w 0x9600888090162 0x17342158113108d 0x44404876d05be 0x25c0828025103e)) (q (w 0x1d7409d883b106e 0x244403f82df12b2 0x20e40a984c70586 0x1ce012801109fa) (w 0x210c06b81e50219 0x3c2039c0731072 0x20c69681451776 0xdac3a880331346)))))))) (q (q (q (q (q (q (q (w 0x1ca451a8c4b0392 0x15dc37586390d5a 0x3dc54781030dfa 0xfe01f84bd0712) (w 0x1cc41c846b0081 0xea401f883b0022 0x207c00888090eda 0x1cc41f85cf004a)) (q (w 0x1424573403f9072 0x4401f883708ea 0x1cc41f89bb004a 0x185a008c1f31072) (w 0x23a448c838b07c6 0x9639586cf0e66 0xdac42f84690891 0x2e5201fc4db1a76))) (q (q (w 0x21e4228848f1a52 0x2dc26d803f06a6 0xa24146883d0066 0xab415380ab0b4a) (w 0x21b44648781195a 0x34a4486884e807f 0xc4c633848f172a 0x1cb439589910d9e)) (q (w 0x21e421c84770b6a 0x217c26084db06a6 0x106007888b1a76 0x1ce2d981810e59) (w 0x16c442780050e59 0x222a03fc00f1116 0x282055c00f0282 0x381c12981430122)))) (q (q (q (w 0x19c434382a905d2 0x24614586970d2a 0x702050c5f50371 0x1b2058c4bd0486) (w 0x20400583e707e2 0x7a036c215041e 0x34a403f408192ba 0x3c039888a816b)) (q (w 0x29dc61e803e80e7 0xb540e388290332 0x1cb44c8895b0dda 0xa642d9872b0d9e) (w 0x222c039884f0662 0x123c05d8879001e 0xb8c414403f816a 0xa9c0ca85ed02a2))) (q (q (w 0x10ec21c85df0b9a 0xfc05e84530b4a 0x1cb44c8895b0f02 0xcc42d9872b0d9e) (w 0x3c4458073109e 0x2d424780bb10f2 0x1fc2678160807f 0xe7c27c4015802a)) (q (w 0x47410a869080e7 0x2cd40fd82ff05fa 0x24d401885d280ff 0xc6396872b12b6) (w 0xc60188497014d 0x102040c081140d 0x24ac06e836f08d2 0x312020c85f0332))))) (q (q (q (q (w 0x9445480b5851e 0x1c40944025834e 0x64c26a802510f2 0x1434409847701ba) (w 0x12f402088291b8a 0x181c4c886ed002a 0x27cc44485cd0e6e 0x19ac01d86a70066)) (q (w 0x232402686bf00ba 0x7c396895b0f02 0x222c436888710be 0x2d6c03f4015801e) (w 0x13cc19a839307ee 0xb845408d4d0ed6 0x5444284c709fe 0x173429b89f31112))) (q (q (w 0x217c00f872d12b6 0x3c44580ab109e 0x15e420c4015910e 0x10a443c857f070a) (w 0x1c3c24782850bda 0xdc2f185df014e 0x8b4186831700ba 0xa2454e808f006a)) (q (w 0x2a046a6883d07be 0x22343c08885007e 0x1cbc44380ab109e 0x16cc39689910a6e) (w 0x67a012c00f1116 0x13a41538173045a 0xe242d085a50876 0xa1443c81cd1846)))) (q (q (q (w 0x13841d48781091e 0x20f457c808e806b 0x2ac42787811a52 0xfe007888b0b66) (w 0x14c42978b5b14d5 0x1dc10a83331396 0x2ac427803f006a 0x26444fc8537110e)) (q (w 0x1b3c39988e90e5a 0x222c00a85b30e56 0x544fc8025001e 0x3c445888d0102) (w 0x250c25a8b68802b 0x24c0844025862a 0xfe26781be806b 0xdc5ed831d0061))) (q (q (w 0x1cbc2a189350256 0xc62d989f90e56 0x3f42cc84ff1525 0x35341f7852d0502) (w 0x2214020c4c705c6 0x5b4041898f0aea 0x2f6c18e85370066 0x24d409585cd1192)) (q (w 0x1cb4395872f12b6 0x1e04492883d003e 0x213c00a85cf0bce 0x221c4f988890156) (w 0x3e007888b0102 0x215a00ac04b1141 0xd840bd401f8192 0xc7c1a4404d8b56)))))) (q (q (q (q (q (w 0x2e4436405d82c6 0x12607f804880e3 0x1a03fc4790251 0x334a040c50b0a0a) (w 0x13409140938ec2 0x614669811b0157 0x75404985ab14b2 0x256414c8075136e)) (q (w 0x352416c800f0102 0x3d4025408180e2 0x3c00c800900ca 0x75408380068127) (w 0x362c0c284d1156a 0x1d41418093061a 0x3c14c80710b56 0x3b141a640078102))) (q (q (w 0x334c00b40938532 0x48c0498017865a 0x1d400384cb0992 0x3c14c80710b56) (w 0x25646f18d7c800f 0x3c03885ab000e 0x1c400c812f0532 0x5c65f4007801e)) (q (w 0x62c14c80750246 0x11d4007814d00aa 0x5e00382db00e2 0x15400b82b10885) (w 0x1c416d8475029a 0x176200bc00f000e 0x245c200859706fa 0x48c1b58377089e)))) (q (q (q (w 0x111c02285bf0b82 0x2c340048443009a 0x2c669811b180a 0x12c03a830d065a) (w 0xa6403885ab0032 0x3c00b82db0102 0x6140554017800e 0x2c3408d876105aa)) (q (w 0x1c16d801702d2 0x3c14c80710b56 0xb6c00b816903d2 0x3c0388299000e) (w 0x4ba003c00f017e 0x1f4235801305be 0x1d400c800701a6 0xfd40b0807f098e))) (q (q (w 0x1c00684870916 0x360078c4d0032 0x110c22384750805 0xbdc3d6809f0027) (w 0x3600682f9189a 0x11e40608c050311 0x7ec29a835f087e 0x5e009800d0b52)) (q (w 0x5c3d6809f0609 0x4e006812d0026 0x334c0ec82fb0f59 0x1d4126800b0846) (w 0x2a200bc215041e 0x5c007404581a2 0x36006812d0026 0x3a009c019001d))))) (q (q (q (q (w 0x3403840178246 0x10940f384f8801b 0x18c11d842b0b3e 0x23e42f2851d0656) (w 0x9c007404d89fa 0x7c43124027801a 0x1f946be40638c52 0x3403885e917ae)) (q (w 0x18a03fc00f0032 0x1d443a98aeb0e2e 0x34029804b0ba6 0x4c013807f0012) (w 0x318c0c5808480c7 0x38dc02c8055008e 0x3c00c814d053e 0x3403184750a06))) (q (q (w 0x28a023c02700e2 0x48c6074055819a 0x1dc03d85a90992 0x1ee46bd893680b3) (w 0x121c02885ab16b6 0x2c0fd8123030e 0x13f40268e3700b2 0x1542df8075001a)) (q (w 0x1c01382df00e2 0x1440db843e80a3 0x11c02a84fd0b7e 0x1460038071004e) (w 0x34c11181b70f2d 0x38dc02c805112b2 0x1d4006802709fa 0x1c023804d001e)))) (q (q (q (w 0x256406982ed00e2 0x1d471b805900a2 0x9c038800d001e 0x1c023804d09fa) (w 0x3a013c00d00ca 0x45a023c00d023e 0x9c02380d90196 0x1752023c07108d6)) (q (w 0x12c5818df50376 0x19401380070196 0x13603f8071001a 0x4437d87690229) (w 0x1c065804b008e 0x13403f807108d6 0xaf45ee820a809b 0x1c640bb867b0e9e))) (q (q (w 0x2c0c008856b035e 0x291c0388065000e 0x32c0258027009a 0xbc023800d00fe) (w 0x32c0258027000e 0x3d2013c04700fe 0x74101402f8636 0x1c0178010803b)) (q (w 0x9c004800d00ca 0x360098014800f 0x1f2003c5ad000e 0x11ac2218d7d01f6) (w 0xd8c2f2823e804f 0xbe00380c9127a 0x20ac40a8bd110c1 0xdac09b80bd005e))))))) (q (q (q (q (q (q (w 0x1431d82db1afa 0x9e01380070192 0x324013810112ad 0x125c37e4027800e) (w 0x9e013810e805f 0x4d4389802b01c5 0x60c00380c9004e 0x2f44002863a8057)) (q (w 0x324417831110ca 0x2f4013802b000e 0x9e235843f026e 0x2762023c007075d) (w 0x4c023404d98aa 0x1c62480c8808f 0xeb423580518012 0x11ac08b40558096))) (q (q (w 0x12c02380d900a2 0x14202cc10f0026 0x124025800700ae 0x11cc076405180b2) (w 0x268c2478009185e 0x1d3c72f8a4916d2 0x14400283150d2a 0x5d402580070192)) (q (w 0x14600980070192 0x1560098055008d 0x12a02bc6710469 0x57c00780190c9a) (w 0x6602a80070192 0xec401e899b0395 0x1ac438b86e50036 0x2da43a887530eaa)))) (q (q (q (w 0x1c064804b0002 0x1de402888730072 0x21ac07b801910b6 0x154087801300aa) (w 0x14400380e68003 0x442d846f16be 0x1440098e188033 0x87200dc4e1000e)) (q (w 0x11ac00d82d90026 0x21ca00cc0010032 0x4028802b004e 0x5d400c83a909c2) (w 0x43a00cc0070192 0xb6400084e100d2 0x7ba00cc0130032 0x2f7c025401b80a2))) (q (q (w 0x21cc024882f0036 0x1c06488910622 0x1a5a00dc01900a2 0x3940528aed00ae) (w 0x6c02a886f0516 0x400380c90032 0x118c04e845e8003 0x44025846f0732)) (q (w 0x1e200cc10f0002 0x5d400c80510a1e 0x6600980070192 0x16b4002894d0019) (w 0x324187846b161e 0x6e0008011000e 0x24456640278306 0x13448186e51806))))) (q (q (q (q (w 0x397c407869b02ca 0x12c0b8822110b6 0x4400c801b004e 0x11c00380c90002) (w 0x43a00cc01b10de 0x6600d801909c2 0x5e421c84c11741 0x25ec67889d70e9e)) (q (w 0x19f458782a9006a 0x1c0648671061e 0x18ca00dc0010022 0x181c5a680cf006e) (w 0x25ec3e287571206 0x24340cd830f0552 0x19f40648a650ce2 0x40088007161e))) (q (q (w 0x2600c80090036 0x131c3ad80970a69 0x98c029809905ba 0x268c56681fd1022) (w 0x1d441748a491bce 0x14400486890d2e 0xc3c0238019161e 0x400880070192)) (q (w 0x2b4000c5ad001a 0x14bc036852c800f 0x3600084888013 0x465ed82590105) (w 0x206a00cc0011125 0x443a401b8002 0xae0008880804f 0x179a01cc00110cd)))) (q (q (q (w 0x444e403d8002 0x1260008844808f 0x1e42025c0011131 0x4418404d8002) (w 0x14e000852080a3 0x29c202ac0010d1d 0x404540578002 0x10e000804280b3)) (q (w 0x8a031c00100cd 0x40e840238002 0x60008c3880cf 0x73c26480df05a9) (w 0x3a034c5a90996 0x4c011406d890a 0x8601080368047 0x3a038c3ed001d))) (q (q (w 0x127c007407587ea 0x1e61f9800e80ef 0x3a03dc4a3001d 0x46c007407d8242) (w 0x206243800e80ff 0x22007c48b001d 0x71c0394009807e 0x58c01440738a02)) (q (w 0x2166aa80488053 0x1de03d80770015 0x25fc2b980290691 0x72045c04d0baa) (w 0x1e4296401d84a2 0xfbc038805a8123 0x131c048405b8a5a 0x2462658ad280e3)))))) (q (q (q (q (q (w 0x24e03a84cd0a59 0x1fc0498b79002d 0x1b603c806c802f 0x2ba049c37102b1) (w 0x7447f4097806a 0x24e03a8092803b 0x2d204cc27d0bf1 0x52400e409d851a)) (q (w 0x298463f855b081a 0x27e28080fc803b 0x28e0fd839313f9 0x29628384c7133d) (w 0x1b4040807d0015 0x42a055c07700db 0x2b62638b710726 0x5e03f8b55002d))) (q (q (w 0x5b405389bd10dd 0x4ac41c831d015a 0x232401b802d17b6 0x4c4ad893510ee) (w 0x18c396872b0e5e 0x21ba03fc7790b66 0xc74053802f02d6 0x2f6c0958d6f1072)) (q (w 0x21dc01b85cd005a 0x1cbc3bc80630026 0x232439589351322 0x1cb4002884b12b6) (w 0x9c03f885b0b5e 0xb44f98872805b 0xbe0cd8cae805b 0x14b2013c02d004d)))) (q (q (q (w 0xcf46d6402d9526 0xe64688807680c7 0x3f203fc501116a 0x1ac27f8a930646) (w 0x194263852f0a5a 0xf44fc806b8a6e 0x5b4633887e815b 0xec05585ff013a)) (q (w 0x353465682a703ba 0x264432b89350d9e 0x1cac29b80650a96 0x664644872d0e66) (w 0x1e34685882f0b62 0xf403540ad815a 0xcbc0a5815c815f 0xa6403e80e100f6))) (q (q (w 0x27a41718e9480f7 0xc64918ea70062 0x20405980e90151 0x99c02d8009007e) (w 0x30fc004c093098e 0xc404d84c70146 0x1cac4c88005126a 0xc603f85b30e5a)) (q (w 0x1ec03980990015 0x165a01fc501038e 0x131c61f802d805a 0x140401e80310136) (w 0x1b2018c0ad004e 0x353416a80ab01d2 0xc340e3829900e2 0x2154421853700ca))))) (q (q (q (q (w 0x9449289f90256 0xc43c685b10e5e 0x2bc5934031815a 0x256c464803b0d4e) (w 0x6642d8872d0dda 0xc43ca889f1066 0x16c011809a80b7 0x16e018889f0752)) (q (w 0x34ec01d809d054d 0x23243ca88330332 0xec0118aa28077 0x1cb4376895b1322) (w 0x227c02d88690b5e 0x8e00989f30062 0x1b3c49a83b91215 0x69c0c982a68063))) (q (q (w 0x26444ad88c90066 0xc42d285b30e5a 0x256c49a88c904b2 0x21ec2d9872d0e56) (w 0x4aa018c7851be2 0x23a439780b1063e 0x232439589350e66 0xee2d8872d12b6)) (q (w 0x211c182830d011d 0x1442c829d042a 0x3214022405b8e5a 0x1dc00580e902b6) (w 0x1d403c81fb00b6 0x216400b800f0102 0x272401d80051546 0x16c439686ed12b6)))) (q (q (q (w 0xe0440a400b8046 0xc7414c8c470fda 0x20fc4648bdb061a 0x1b94095882b10a2) (w 0x94492895b126a 0x1cac39a872f011a 0xc43c285b10e5a 0x2e011800b112a)) (q (w 0x2f6c4ad88c90381 0x23a400384bd0486 0x272439589350e66 0x2c2d8872d0dda) (w 0x27cc44840078046 0x4c011800b000e 0x2e2a58036800f 0x1d0c0cd8aeb0041))) (q (q (w 0x13400585cd03c2 0x90c3018325014e 0x7c00286f90e9e 0x232401b400b897a) (w 0x21c0088032801f 0x5c04040218a96 0x540268021091e 0x6c14c8c468047)) (q (w 0xd1c0b2830d00b2 0x20c33382770112 0x66c54186070c06 0x78402887430e92) (w 0x2f6c0118c890b9a 0x6e2bf8015010e 0x1640428a03012d 0x2ac00b829d0092))))))))) (q (q (q (q (q (w 0x181c464805f0c5e 0x1d5c338867d12b6 0x13400d87510e9e 0x180c1a28b36802f) (w 0x1cf40c98a83126a 0x113447d82930e86 0x400685cd03c2 0xb9c00b80430096)) (q (w 0x1c00a80190016 0x14c01a80da8003 0x1a5420b8a030006 0x2b3418a8b690cf6) (w 0x2f6c026828b000a 0xb4549809e8007 0x2e2638d4d0a5a 0xb0c02481a5009d))) (q (q (w 0x3224028850105c6 0x134030800b0a6e 0x1c9c0348062801b 0xc346a382330122) (w 0x14044ec85d70092 0xfc02c808a802f 0x181c00b848f116a 0x173422680510e92)) (q (w 0x34021804b1912 0x540138003003e 0x1c01e80010896 0x7c006804a802f) (w 0x364ad8005140e 0x4006874f002d 0x601e8007002a 0x9dc3038029069d)))) (q (q (q (w 0x78433387490336 0x840088c890b9a 0x362bf808704b2 0xc742bb8d13176d) (w 0x3844007805d014e 0x1d5c541895b0c0e 0x12f400687510e9e 0x14dc0208042801b)) (q (w 0xb543698aba801f 0x14402a87430466 0xa640078c890b9a 0x2da41868059003e) (w 0x19c01e80151346 0x22007c0190056 0x131c005806b0146 0x173400f804b0a6e))) (q (q (w 0x1d3c4ad8005140e 0xac0068019001e 0x134013800100ce 0x601e8007002a) (w 0x284027816b0091 0x28fc2b380950c9e 0x7402580a50072 0x1342258003003e)) (q (w 0x2bac09280511672 0x1743a287050e2e 0x24d41c687490c0e 0x22dc3a1802f0e7a) (w 0x542a281e10326 0xa7406a806c8007 0x131c09c84fb05aa 0xc3403780550532))))) (q (w 0x175c2e98049003e 0xc03389d916d2 0x24d409280511672 0x5402388b70e7a) (w 0x1c0008057004e 0x26 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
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
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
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
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2341 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2227489 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1022,(R u70 Z1944 70),Z3333⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4129,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1210 u96 96),(R Z2274 u112 112),Z3578⟩,⟨Z569,(R Z1478 u125 125),Z2680,Z3792⟩,⟨(R u65 Z830 65),Z1748,Z2863,(R Z3921 u45 45)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4034,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1057,(R u71 Z1997 71),Z3385⟩,⟨⟨(R u65 Z402 65),Z4166,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1261 121),Z2420,Z3621⟩,⟨Z622,Z1547,Z2713,Z3835⟩,⟨(R (R Z896 u90 90) u114 114),Z1794,(R u57 Z2926 57),Z3944⟩⟩,⟨⟨⟨Z162,Z4072,Z162,Z162⟩,(R u70 Z1103 70),(R (R Z2165 u105 105) u110 110),Z3439⟩,⟨Z478,Z1351,(R u57 (R u50 Z2496 50) 57),Z3683⟩,⟨(R u7 Z700 7),(R Z1584 u96 96),(R u50 Z2760 50),Z3875⟩,⟨Z928,Z1830,Z3098,Z3968⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4107,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1148 71),(R (R Z2219 u105 105) u123 123),Z3521⟩,⟨Z519,(R (R Z1423 u90 90) u96 96),Z2594,Z3760⟩,⟨(R u48 Z746 48),(R u65 Z1676 65),Z2811,Z3901⟩,⟨(R (R Z976 u28 28) u52 52),(R (R (R Z1874 u5 5) u38 38) u45 45),(R (R Z3260 u123 123) u125 125),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4017,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1034,Z1958,Z3341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4136 u45 45),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 (R u26 Z1220 26) 57),(R (R Z2326 u110 110) u125 125),Z3593⟩,⟨Z577,(R (R (R Z1530 u90 90) u96 96) u126 126),Z2690,Z3818⟩,⟨(R u65 Z837 65),Z1754,(R Z2883 u64 64),Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4039 u45 45),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1069 6),(R u48 Z2016 48),Z3412⟩,⟨(R Z417 u105 105),(R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58),Z2425,Z3641⟩,⟨(R u70 Z661 70),Z1553,Z2732,Z3854⟩,⟨Z902,Z1799,(R u121 Z2943 121),Z3950⟩⟩,⟨⟨⟨Z189,Z4078,Z189,Z189⟩,(R u7 Z1116 7),(R (R Z2169 u110 110) u122 122),Z3446⟩,⟨Z490,Z1360,(R u121 Z2528 121),Z3701⟩,⟨(R u7 Z706 7),(R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64),(R u62 Z2768 62),Z3879⟩,⟨Z935,Z1836,(R (R Z3102 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4112,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,Z2251,Z3546⟩,⟨Z526,(R (R Z1450 u30 30) u61 61),(R (R Z2618 u52 52) u59 59),Z3764⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1687 u105 105),Z2815,Z3905⟩,⟨Z984,Z1883,(R (R (R Z3314 u96 96) u112 112) u126 126),(R Z3994 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4022,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1041,(R u7 Z1973 7),Z3372⟩,⟨⟨(R u1 Z373 1),Z4154,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1229 57),(R u48 Z2387 48),Z3613⟩,⟨(R (R (R Z602 u5 5) u14 14) u45 45),(R u32 Z1536 32),(R Z2694 u114 114),Z3826⟩,⟨(R u50 Z849 50),Z1774,Z2900,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4045,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),Z2043,Z3422⟩,⟨Z451,Z1334,(R Z2433 u112 112),Z3654⟩,⟨(R u70 Z676 70),Z1573,(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z911,(R Z1821 u44 44),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3956⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4084,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1124 7),(R (R Z2191 u44 44) u59 59),Z3508⟩,⟨Z500,(R Z1372 u123 123),(R Z2537 u114 114),Z3718⟩,⟨(R u71 Z723 71),Z1640,(R (R Z2800 u114 114) u126 126),Z3883⟩,⟨Z945,Z1841,Z3231,Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z4118 u42 42),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1176,Z2258,Z3566⟩,⟨(R Z549 u44 44),Z1459,Z2636,Z3780⟩,⟨(R u1 Z804 1),Z1721,Z2820,Z3911⟩,⟨Z998,Z1890,Z3318,(R Z3998 u45 45)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4028,Z35,Z35⟩,(R Z1051 u69 69),Z1979,Z3378⟩,⟨⟨(R u1 Z383 1),Z4159,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1255 121),(R u48 Z2392 48),Z3617⟩,⟨Z613,(R u32 Z1540 32),(R Z2699 u114 114),Z3830⟩,⟨(R u50 (R u26 Z860 26) 50),Z1780,(R Z2907 u119 119),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4066 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u57 Z2078 57),Z3432⟩,⟨(R Z472 u90 90),(R (R Z1345 u28 28) u59 59),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3661⟩,⟨(R u7 Z691 7),Z1579,(R u50 Z2754 50),Z3866⟩,⟨Z921,Z1826,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3960⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4089,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1130 7),Z2201,Z3514⟩,⟨Z506,Z1410,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3724⟩,⟨(R u71 Z730 71),(R u1 Z1650 1),Z2807,Z3895⟩,⟨Z952,Z1849,(R (R Z3236 u59 59) u64 64),Z3982⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4123 u45 45),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1190,Z2265,Z3572⟩,⟨(R (R Z553 u28 28) u44 44),Z1468,(R (R Z2645 u119 119) u123 123),Z3786⟩,⟨(R u65 Z821 65),(R Z1743 u114 114),Z2828,(R Z3917 u42 42)⟩,⟨Z1002,(R Z1901 u69 69),Z3323,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4013,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1025 u5 5),(R u70 Z1947 70),Z3335⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4131,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1213 u96 96),Z2317,Z3579⟩,⟨Z574,(R Z1479 u125 125),Z2681,Z3801⟩,⟨(R u65 Z832 65),Z1749,Z2869,(R Z3922 u45 45)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4036,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1060 6),(R u71 Z1999 71),Z3386⟩,⟨(R u65 Z405 65),(R Z1263 u90 90),Z2421,Z3629⟩,⟨Z625,Z1549,(R Z2721 u61 61),Z3837⟩,⟨(R (R Z897 u90 90) u114 114),Z1795,(R u57 Z2927 57),Z3945⟩⟩,⟨⟨⟨Z164,Z4073,Z164,Z164⟩,Z1105,(R (R (R Z2166 u105 105) u110 110) u122 122),Z3441⟩,⟨Z480,Z1353,(R u57 (R u50 Z2497 50) 57),Z3689⟩,⟨(R u7 Z701 7),(R Z1585 u96 96),(R u62 Z2762 62),Z3876⟩,⟨Z929,Z1832,(R (R Z3099 u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4108,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1150 71),(R (R Z2220 u105 105) u123 123),Z3522⟩,⟨Z521,(R (R Z1424 u90 90) u96 96),Z2613,Z3761⟩,⟨(R u48 (R u32 Z749 32) 48),(R u65 Z1679 65),Z2812,Z3902⟩,⟨(R (R Z977 u28 28) u52 52),(R (R (R Z1876 u5 5) u38 38) u45 45),(R (R (R Z3263 u119 119) u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4018,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1035,(R u7 Z1965 7),Z3351⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4137 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u57 (R u26 Z1223 26) 57),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3596⟩,⟨Z578,(R (R (R Z1533 u90 90) u96 96) u126 126),Z2691,Z3820⟩,⟨Z840,Z1760,(R (R Z2884 u52 52) u64 64),Z3930⟩⟩,⟨⟨⟨Z88,Z4042,Z88,Z88⟩,(R u6 Z1073 6),(R u48 Z2019 48),Z3413⟩,⟨Z421,(R (R (R u26 Z1293 26) u28 28) u58 58),Z2427,Z3644⟩,⟨(R u70 Z664 70),Z1560,Z2745,Z3858⟩,⟨Z903,Z1803,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3951⟩⟩,⟨⟨⟨Z190,(R Z4079 u42 42),Z190,Z190⟩,(R u7 Z1118 7),Z2170,Z3481⟩,⟨Z493,Z1365,(R u121 Z2529 121),Z3703⟩,⟨(R u71 Z717 71),(R (R u32 (R Z1611 u30 30) 32) u64 64),(R u62 (R u50 Z2771 50) 62),Z3880⟩,⟨Z937,Z1837,(R Z3103 u123 123),Z3973⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4113 u42 42),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1168 32),Z2252,Z3550⟩,⟨Z527,(R (R Z1451 u30 30) u61 61),Z2623,Z3775⟩,⟨Z792,Z1693,Z2817,Z3906⟩,⟨Z985,Z1884,(R (R Z3315 u96 96) u112 112),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4023 u45 45),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1043,(R u7 Z1976 7),Z3373⟩,⟨⟨(R u1 Z376 1),Z4155,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1231 57),(R u48 Z2388 48),Z3614⟩,⟨Z609,(R u32 Z1537 32),(R Z2695 u114 114),Z3827⟩,⟨(R u50 (R u26 Z854 26) 50),Z1775,Z2902,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4047,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),Z2049,Z3424⟩,⟨Z454,Z1339,(R u48 (R u46 Z2437 46) 48),Z3656⟩,⟨(R Z682 u110 110),Z1575,(R Z2751 u125 125),Z3862⟩,⟨Z913,(R (R Z1823 u44 44) u52 52),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3957 u42 42)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4085,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1126 7),(R (R Z2193 u44 44) u59 59),Z3509⟩,⟨Z501,(R Z1373 u123 123),(R u50 Z2548 50),Z3719⟩,⟨(R u71 Z726 71),(R u1 Z1644 1),(R (R Z2801 u114 114) u126 126),Z3884⟩,⟨Z947,Z1842,(R (R (R Z3232 u59 59) u61 61) u64 64),Z3979⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4119 u42 42),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1178 32),Z2259,Z3568⟩,⟨(R (R Z550 u28 28) u44 44),Z1460,(R (R Z2641 u119 119) u123 123),Z3782⟩,⟨(R u1 Z806 1),Z1724,Z2821,Z3912⟩,⟨Z999,Z1892,Z3319,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4029,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1053 u69 69),(R u71 Z1988 71),Z3380⟩,⟨⟨(R u1 Z386 1),Z4161,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1257 121),Z2399,Z3618⟩,⟨Z616,(R u32 Z1541 32),Z2700,Z3831⟩,⟨(R u50 (R u26 Z863 26) 50),Z1784,(R Z2908 u119 119),Z3941⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4067,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1099 70),(R u57 Z2080 57),Z3433⟩,⟨(R Z473 u90 90),(R (R Z1346 u28 28) u59 59),Z2488,Z3663⟩,⟨(R u7 Z694 7),(R Z1581 u96 96),(R u62 Z2755 62),Z3868⟩,⟨Z923,Z1827,Z3095,(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4102 u42 42),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1139 71),Z2203,Z3515⟩,⟨Z510,Z1411,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3756⟩,⟨(R u71 Z732 71),Z1661,Z2808,Z3896⟩,⟨(R Z972 u28 28),Z1850,Z3247,Z3985⟩⟩,⟨⟨⟨Z315,Z4126,Z315,Z315⟩,Z1193,Z2269,Z3574⟩,⟨Z556,Z1471,(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨(R u65 Z824 65),(R Z1744 u114 114),Z2829,(R Z3918 u42 42)⟩,⟨Z1003,(R u70 Z1935 70),Z3327,Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4014,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1027 u5 5),(R u70 Z1950 70),Z3337⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4134 u45 45),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1214 u96 96),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3589⟩,⟨Z575,(R Z1480 u125 125),Z2682,Z3803⟩,⟨(R u65 Z834 65),Z1751,(R (R Z2880 u52 52) u64 64),Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4037 u42 42),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1063 6),(R u71 Z2002 71),Z3388⟩,⟨(R u65 Z408 65),(R u26 Z1277 26),Z2422,Z3632⟩,⟨(R Z627 u69 69),Z1550,(R Z2722 u61 61),Z3839⟩,⟨Z898,Z1797,(R u57 Z2928 57),Z3946⟩⟩,⟨⟨⟨Z187,Z4074,Z187,Z187⟩,Z1110,(R (R Z2167 u105 105) u122 122),Z3443⟩,⟨Z481,Z1354,(R u57 Z2499 57),Z3690⟩,⟨(R u7 Z703 7),(R u32 Z1595 32),(R u62 (R u50 Z2764 50) 62),Z3877⟩,⟨Z931,Z1833,(R (R Z3100 u122 122) u123 123),Z3970⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4109,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1153 71),(R Z2221 u123 123),Z3524⟩,⟨Z522,(R (R Z1427 u90 90) u96 96),(R (R Z2615 u52 52) u59 59),Z3762⟩,⟨(R u48 (R u32 Z758 32) 48),(R u65 Z1682 65),Z2813,Z3903⟩,⟨Z981,Z1880,Z3295,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4020,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1037,(R u7 Z1967 7),Z3352⟩,⟨⟨Z368,(R Z4139 u45 45),Z368,Z368⟩,(R u57 (R u26 Z1225 26) 57),(R (R Z2328 u105 105) u125 125),Z3609⟩,⟨Z579,Z1534,Z2692,Z3823⟩,⟨Z845,Z1763,(R (R Z2885 u52 52) u64 64),Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4043,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1076 6),(R u48 Z2028 48),Z3415⟩,⟨(R u26 Z424 26),(R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58),(R Z2430 u112 112),Z3652⟩,⟨(R u70 Z667 70),Z1571,(R (R Z2747 u119 119) u125 125),Z3859⟩,⟨Z905,Z1812,Z3052,Z3952⟩⟩,⟨⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),Z4080,(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38)⟩,(R u7 Z1120 7),Z2183,Z3500⟩,⟨Z495,(R Z1370 u123 123),(R u121 Z2531 121),Z3706⟩,⟨(R u71 Z720 71),(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2782,Z3881⟩,⟨Z939,Z1838,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z3974⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R Z4114 u42 42) u45 45),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1172 32),Z2253,Z3563⟩,⟨Z528,(R (R Z1453 u30 30) u61 61),Z2624,Z3776⟩,⟨(R u1 Z795 1),(R u50 Z1696 50),Z2818,Z3909⟩,⟨Z986,Z1886,(R (R (R Z3316 u96 96) u112 112) u126 126),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4026,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1045,(R u7 Z1977 7),Z3375⟩,⟨⟨(R u1 Z377 1),Z4157,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1232 57),(R u48 Z2389 48),Z3615⟩,⟨Z610,(R u32 Z1538 32),(R Z2696 u114 114),Z3828⟩,⟨(R u26 Z856 26),Z1777,Z2903,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R Z2059 u112 112),Z3425⟩,⟨Z460,(R Z1343 u28 28),(R u48 (R u46 Z2439 46) 48),Z3658⟩,⟨Z686,Z1576,(R (R Z2752 u119 119) u125 125),Z3863⟩,⟨Z916,(R (R Z1824 u44 44) u52 52),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3958 u42 42)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4086,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1127 7),(R (R Z2194 u44 44) u59 59),Z3510⟩,⟨Z503,(R Z1374 u123 123),(R u50 Z2560 50),Z3721⟩,⟨(R u71 Z727 71),(R u1 Z1647 1),(R (R Z2804 u114 114) u126 126),Z3885⟩,⟨Z950,Z1847,(R (R (R Z3233 u59 59) u61 61) u64 64),Z3980⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z4120 u42 42),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1181 32),Z2263,Z3569⟩,⟨(R (R Z551 u28 28) u44 44),Z1462,(R (R Z2642 u119 119) u123 123),Z3783⟩,⟨(R u1 Z811 1),Z1730,Z2823,Z3915⟩,⟨Z1000,Z1895,Z3320,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4031,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1055 u69 69),(R u71 Z1991 71),Z3382⟩,⟨⟨(R u65 Z396 65),Z4162,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1258 121),Z2401,Z3619⟩,⟨Z618,(R u32 Z1543 32),Z2707,Z3832⟩,⟨Z872,Z1786,(R Z2909 u119 119),Z3942⟩⟩,⟨⟨⟨Z141,(R Z4068 u45 45),Z141,Z141⟩,(R u70 Z1100 70),(R (R Z2086 u42 42) u45 45),Z3434⟩,⟨Z474,(R (R Z1347 u28 28) u59 59),(R u57 (R u50 Z2490 50) 57),Z3668⟩,⟨(R u7 Z695 7),(R Z1582 u96 96),Z2757,Z3873⟩,⟨Z925,Z1828,Z3096,(R Z3962 u45 45)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4103,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u71 Z1142 71),Z2214,Z3517⟩,⟨Z512,Z1421,(R (R u50 Z2566 50) u58 58),Z3758⟩,⟨Z735,(R u65 Z1670 65),Z2809,Z3897⟩,⟨(R (R Z973 u28 28) u52 52),Z1851,(R (R (R Z3258 u119 119) u123 123) u125 125),Z3986⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4127,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,(R Z2270 u112 112),Z3575⟩,⟨Z557,(R Z1476 u125 125),Z2678,Z3789⟩,⟨(R u65 Z826 65),(R Z1745 u114 114),Z2830,Z3919⟩,⟨Z1004,(R u70 Z1938 70),Z3328,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4015,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R Z1952 u110 110),Z3339⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4135 u45 45),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1216,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3591⟩,⟨Z576,(R (R (R Z1529 u90 90) u96 96) u126 126),Z2683,Z3806⟩,⟨(R u65 Z835 65),Z1752,(R (R Z2881 u52 52) u64 64),Z3928⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4038,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1067 6),Z2011,Z3390⟩,⟨(R u65 Z411 65),(R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58),Z2424,Z3635⟩,⟨(R Z628 u69 69),Z1552,(R Z2725 u61 61),Z3840⟩,⟨Z900,Z1798,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3949⟩⟩,⟨⟨⟨Z188,Z4076,Z188,Z188⟩,(R u7 Z1113 7),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3445⟩,⟨Z484,Z1356,(R u121 Z2525 121),Z3696⟩,⟨(R u7 Z704 7),(R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64),(R u50 Z2766 50),Z3878⟩,⟨Z933,Z1835,(R (R Z3101 u122 122) u123 123),Z3971⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4110,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1158 u119 119),(R (R Z2222 u105 105) u123 123),Z3545⟩,⟨Z525,Z1428,(R (R Z2616 u52 52) u59 59),Z3763⟩,⟨(R (R Z789 u96 96) u112 112),(R u65 Z1685 65),Z2814,Z3904⟩,⟨Z982,Z1881,(R (R (R Z3313 u96 96) u112 112) u126 126),(R Z3993 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4021 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1039,(R u7 Z1968 7),Z3353⟩,⟨⟨(R u1 Z370 1),Z4153,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 (R u26 Z1226 26) 57),Z2382,Z3610⟩,⟨Z580,(R u32 Z1535 32),Z2693,Z3824⟩,⟨(R u26 Z847 26),Z1769,Z2896,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),(R Z2034 u38 38),Z3417⟩,⟨(R (R Z443 u14 14) u42 42),Z1322,(R Z2432 u112 112),Z3653⟩,⟨(R u70 Z670 70),Z1572,(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z907,(R (R Z1820 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3955⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4081 u45 45),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1122 7),Z2185,Z3501⟩,⟨Z496,(R Z1371 u123 123),(R u121 Z2532 121),Z3716⟩,⟨(R u71 Z721 71),(R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64),Z2783,Z3882⟩,⟨Z942,Z1839,Z3211,Z3977⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z4117 u42 42),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1174 32),Z2257,Z3564⟩,⟨Z532,Z1457,Z2630,Z3778⟩,⟨(R u1 Z798 1),(R (R Z1715 u38 38) u42 42),Z2819,Z3910⟩,⟨Z988,Z1889,Z3317,(R Z3997 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4027,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1048,(R u7 Z1978 7),Z3376⟩,⟨⟨(R u1 Z379 1),Z4158,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1234 57),(R u48 Z2390 48),Z3616⟩,⟨Z612,(R u32 Z1539 32),(R Z2697 u114 114),Z3829⟩,⟨(R u50 Z858 50),Z1778,(R Z2906 u119 119),Z3938⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4065,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R Z2061 u112 112),Z3427⟩,⟨(R Z468 u90 90),(R (R Z1344 u28 28) u59 59),(R u48 (R u46 Z2450 46) 48),Z3660⟩,⟨(R u7 Z688 7),Z1578,Z2753,Z3864⟩,⟨Z919,(R (R Z1825 u44 44) u52 52),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4087,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1129 7),(R (R Z2195 u44 44) u59 59),Z3512⟩,⟨Z504,Z1409,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3722⟩,⟨(R u71 Z729 71),(R u1 Z1649 1),(R (R Z2805 u114 114) u126 126),Z3886⟩,⟨Z951,Z1848,(R (R (R Z3234 u59 59) u61 61) u64 64),Z3981⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4122 u42 42),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1186,Z2264,Z3570⟩,⟨(R (R Z552 u28 28) u44 44),Z1466,(R Z2644 u123 123),Z3784⟩,⟨Z814,(R Z1742 u114 114),Z2824,Z3916⟩,⟨Z1001,(R Z1900 u69 69),Z3321,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4033,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1056 u69 69),(R u71 Z1993 71),Z3384⟩,⟨⟨(R u65 Z399 65),Z4164,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1260 121),Z2419,Z3620⟩,⟨Z619,(R u32 Z1544 32),Z2710,Z3833⟩,⟨(R (R Z895 u90 90) u114 114),Z1789,(R Z2910 u119 119),Z3943⟩⟩,⟨⟨⟨Z161,Z4071,Z161,Z161⟩,(R u70 Z1102 70),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3437⟩,⟨Z477,Z1349,(R u57 (R u50 Z2493 50) 57),Z3670⟩,⟨(R u7 Z697 7),(R Z1583 u96 96),(R u62 (R u50 Z2758 50) 62),Z3874⟩,⟨Z926,Z1829,Z3097,Z3967⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z4104 u45 45),(R u7 Z294 7),(R u7 Z294 7)⟩,(R u71 Z1144 71),(R (R Z2217 u105 105) u123 123),Z3519⟩,⟨Z516,(R (R Z1422 u90 90) u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3759⟩,⟨Z739,(R u65 Z1673 65),Z2810,Z3900⟩,⟨(R (R Z975 u28 28) u52 52),Z1852,(R (R (R Z3259 u119 119) u123 123) u125 125),Z3987⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4128,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1202,(R Z2271 u112 112),Z3577⟩,⟨Z568,(R Z1477 u125 125),Z2679,Z3791⟩,⟨(R u65 Z828 65),Z1746,Z2859,Z3920⟩,⟨Z1019,(R u70 Z1941 70),Z3331,Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
