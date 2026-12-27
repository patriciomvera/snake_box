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
private def s2227489 : Store4 := (node (node (node (node (node (lf 286739) (lf 1450033) (lf 193520355377184) (lf 3424615)) (node (lf 1712273) (lf 855787295844155546) (lf 925805) (lf 1785989)) (node (lf 10537361557) (lf 118210990497987) (lf 2089087) (lf 17046683665)) (node (lf 100617059360931) (lf 7583965263) (lf 3178801) (lf 15436824678))) (node (node (lf 1220741) (lf 417811) (lf 195720318304324) (lf 3391859)) (node (lf 1243006692703223812) (lf 69823216705591) (lf 17114734799) (lf 11274616839)) (node (lf 14966579355) (lf 12101424440460528091144) (lf 3187075) (lf 14228455464)) (node (lf 101716705222821) (lf 1540282755446358086) (lf 3440955) (lf 101716705222821))) (node (node (lf 6198790635083801870468) (lf 34638307581975) (lf 132506789404841) (lf 3416479)) (node (lf 118207768879251) (lf 21475344416) (lf 202317723467824) (lf 15704342535)) (node (lf 11476967587) (lf 8560262142083443753096) (lf 3260685) (lf 136351656640566)) (node (lf 1053937981860438178) (lf 136903762026697) (lf 3424585) (lf 1053937981860438178))) (node (node (lf 1695889) (lf 136901614182553) (lf 1630362445917470794) (lf 1187973)) (node (lf 101715094462613) (lf 1613893) (lf 3080313) (lf 13422362641)) (node (lf 92370051022980) (lf 15906480325) (lf 3522841) (lf 131954818023496)) (node (lf 1433647) (lf 8523604047) (lf 3539287) (lf 1433647)))) (node (node (node (lf 1335431) (lf 7583703081) (lf 811075) (lf 3359083)) (node (lf 3422724115) (lf 12685099164) (lf 132507057873101) (lf 15704563818)) (node (lf 2214846491) (lf 118211393151171) (lf 210015244501054) (lf 102264782405656)) (node (lf 6715398561535624495238) (lf 941365585509941392) (lf 3424565) (lf 17047437438))) (node (node (lf 73735) (lf 12550856883) (lf 195720318058532) (lf 3252619)) (node (lf 702645114753925252) (lf 105015911309487) (lf 15772475567) (lf 12482723847)) (node (lf 8191210140627843104918) (lf 128106595147973) (lf 3260675) (lf 128654135607336)) (node (lf 8560118009301034123400) (lf 122610110881943) (lf 3350935) (lf 8560118009301034123400))) (node (node (lf 1286289) (lf 1396149973036613654) (lf 136905372803273) (lf 3539325)) (node (lf 118209782145171) (lf 1597507) (lf 16175145137) (lf 16643981319)) (node (lf 12013854883) (lf 120410282221763) (lf 3211535) (lf 117660227125306)) (node (lf 7315234859) (lf 1117012018962530504) (lf 3195211) (lf 7315234859))) (node (node (lf 1433759) (lf 1531963) (lf 15906726059) (lf 11275378728)) (node (lf 7969822190145161576584) (lf 117111747289283) (lf 3080313) (lf 14362001425)) (node (lf 30239321546787) (lf 6375989323) (lf 3211559) (lf 1786068)) (node (lf 3154468903) (lf 140202699612375) (lf 3440993) (lf 3154468903)))) (node (node (node (lf 1597603) (lf 132503030833321) (lf 15772475619) (lf 3375473)) (node (lf 10134659219) (lf 4228341807) (lf 130307833036972) (lf 16644087928)) (node (lf 4228112407) (lf 7896134315035445444742) (lf 141304358756543) (lf 14630977560)) (node (lf 26940786663461) (lf 1522263958621798418) (lf 3359031) (lf 139653412798566))) (node (node (lf 1122439) (lf 12550824083) (lf 1612345298024710182) (lf 3449251)) (node (lf 47830433718291) (lf 140200551866527) (lf 17114652847) (lf 1736711)) (node (lf 270361) (lf 128107668906181) (lf 3482023) (lf 102266795671606)) (node (lf 10994520702001000833058) (lf 118761685827734) (lf 3473729) (lf 10994520702001000833058))) (node (node (lf 1679517) (lf 855785096552530086) (lf 1117024664621465800) (lf 3441023)) (node (lf 7896026205551489900678) (lf 6644342851) (lf 9445818463007429755056) (lf 10200743953)) (node (lf 1351717) (lf 129206509461699) (lf 3227925) (lf 131953878499386)) (node (lf 11611234469) (lf 14899962010) (lf 3211601) (lf 11611234469))) (node (node (lf 1187857) (lf 105016045559963) (lf 15772246187) (lf 12483338298)) (node (lf 120407194837147) (lf 954875284410613892) (lf 141303956054201) (lf 15435874321)) (node (lf 56628540203047) (lf 13893198023) (lf 3424553) (lf 16644735096)) (node (lf 11879702695) (lf 140202699579599) (lf 3539297) (lf 11879702695)))) (node (node (node (lf 172037) (lf 1466419) (lf 15772442787) (lf 3482023)) (node (lf 12013756563) (lf 4228309023) (lf 16175161519) (lf 1105937)) (node (lf 12819112095) (lf 1646665) (lf 17249059064) (lf 139648178307096)) (node (lf 1333091880732508168) (lf 118761551593620) (lf 3506487) (lf 136355548954736))) (node (node (lf 1122313) (lf 20669939732) (lf 15503777959) (lf 3187075)) (node (lf 47832447049751) (lf 1144019321196232862) (lf 1144042963649282222) (lf 1785863)) (node (lf 2885984291) (lf 7969930299079227113608) (lf 3178761) (lf 14631223350)) (node (lf 129205167038635) (lf 136903762043093) (lf 3490115) (lf 129205167038635))) (node (node (lf 647199) (lf 855784546461073558) (lf 1117024664621220008) (lf 1105925)) (node (lf 1261025489527685140) (lf 15235326147) (lf 203416228479026) (lf 12214255633)) (node (lf 3020234789) (lf 14027432139) (lf 3375385) (lf 117661166649416)) (node (lf 12684992677) (lf 1826911) (lf 3408215) (lf 12684992677))) (node (node (lf 663569) (lf 105015911211163) (lf 7584194667) (lf 1736837)) (node (lf 120407194820755) (lf 56630151028807) (lf 140754200232120) (lf 16107044881)) (node (lf 127004935774371) (lf 1695943) (lf 3162411) (lf 128657222615126)) (node (lf 1433771) (lf 1144036915261587614) (lf 3457381) (lf 1433771))))) (node (node (node (node (lf 548899) (lf 7583703087) (lf 1859683) (lf 3457383)) (node (lf 1204243) (lf 846779546229620890) (lf 7584194605) (lf 15435874309)) (node (lf 10805813397) (lf 127007083520195) (lf 25636626526) (lf 17046839422)) (node (lf 127005338427555) (lf 7583965257) (lf 3211569) (lf 15705260138))) (node (node (lf 1351813) (lf 3959873587) (lf 195720318304292) (lf 3424627)) (node (lf 117108257235091) (lf 69823216705583) (lf 17114734767) (lf 11275395112)) (node (lf 12819095703) (lf 1477220814650114056) (lf 3195139) (lf 117659019165736)) (node (lf 6789194545579406164104) (lf 1540282755446358038) (lf 3522875) (lf 6789194545579406164104))) (node (node (lf 7379382255801213173892) (lf 1396149973036711974) (lf 136904835915977) (lf 3441021)) (node (lf 100615985504407) (lf 175926021586976) (lf 1657386792527724592) (lf 15704580202)) (node (lf 12013838499) (lf 1663051) (lf 3293453) (lf 139650191573046)) (node (lf 1053944579064422562) (lf 119311307448473) (lf 3457353) (lf 1053944579064422562))) (node (node (lf 1302663) (lf 101717040758936) (lf 1630362445917470762) (lf 10200743941)) (node (lf 101715094462601) (lf 4899512387) (lf 3080313) (lf 13422960712)) (node (lf 94569074278532) (lf 1062963875027697860) (lf 3162395) (lf 136352864600136)) (node (lf 3288719403) (lf 8523603999) (lf 3318163) (lf 3288719403)))) (node (node (node (lf 1597575) (lf 91882494582086001678942224) (lf 811043) (lf 3391851)) (node (lf 1812127763) (lf 12684984476) (lf 132507057873069) (lf 16107044869)) (node (lf 4228128799) (lf 127007486173379) (lf 210015244501054) (lf 109961363914776)) (node (lf 8486285992611741450374) (lf 1080978823360118928) (lf 3473717) (lf 128658296356966))) (node (node (lf 188423) (lf 12282388643) (lf 1892455) (lf 3375481)) (node (lf 954848892909928580) (lf 105015911309471) (lf 17114685647) (lf 12483354682)) (node (lf 1318945) (lf 110514274869385) (lf 3326211) (lf 131952670539816)) (node (lf 8560118009301034107016) (lf 122609976533143) (lf 3375425) (lf 8560118009301034107016))) (node (node (lf 1417361) (lf 105015777091763) (lf 136905372803241) (lf 3359103)) (node (lf 118209782210711) (lf 4765294659) (lf 17248952529) (lf 16644104312)) (node (lf 15235080355) (lf 129206375243971) (lf 3260687) (lf 14631256122)) (node (lf 3288703013) (lf 1117012018962432152) (lf 3244363) (lf 3288703013))) (node (node (lf 1695903) (lf 1414164371814629418) (lf 130307900334283) (lf 12214255621)) (node (lf 7969822190145161560200) (lf 117111747322053) (lf 3080313) (lf 14362484822)) (node (lf 56628003282983) (lf 6375989319) (lf 3227943) (lf 15436775526)) (node (lf 4228243499) (lf 122610245099679) (lf 3473761) (lf 4228243499)))) (node (node (node (lf 873787397950718084) (lf 797232803100295312) (lf 15504007363) (lf 3408241)) (node (lf 10403094675) (lf 4228341791) (lf 16175161575) (lf 17046683653)) (node (lf 6375858207) (lf 8486430125394151096454) (lf 17114587327) (lf 126454038577176)) (node (lf 10920688686960707141640) (lf 14497259716) (lf 3408183) (lf 131957099724906))) (node (node (lf 1237127) (lf 837769598262853778) (lf 196819494158374) (lf 3473785)) (node (lf 47830836387863) (lf 140200551833775) (lf 1080992568866095278) (lf 1736839)) (node (lf 88521290514576) (lf 119310502109321) (lf 3514795) (lf 109963377180726)) (node (lf 10994736874783114616866) (lf 999917878962077846) (lf 3506497) (lf 10994736874783114616866))) (node (node (lf 1679533) (lf 855785096552530070) (lf 1117024664621465768) (lf 3473791)) (node (lf 7896026205551422750854) (lf 97322144410151951708749891) (lf 811091) (lf 10201735192)) (node (lf 2751766563) (lf 129207314800843) (lf 3277077) (lf 136351925076026)) (node (lf 12684992683) (lf 122060489179290) (lf 3277139) (lf 12684992683))) (node (node (lf 139273) (lf 103916399648923) (lf 129207851638955) (lf 13422362629)) (node (lf 102814874558611) (lf 1630279) (lf 136904835801273) (lf 15436226662)) (node (lf 88858040197222780681601030) (lf 14966972619) (lf 3457321) (lf 17047388286)) (node (lf 12819243183) (lf 140202699579551) (lf 3375461) (lf 12819243183)))) (node (node (node (lf 303109) (lf 450611) (lf 1053968771877191842) (lf 3506545)) (node (lf 801725406134829203) (lf 8523341879) (lf 17114734823) (lf 1187975)) (node (lf 14966595743) (lf 40136939708425) (lf 17249059056) (lf 100066832859176)) (node (lf 1333091880732491784) (lf 14295793812) (lf 3522871) (lf 139654083887216))) (node (node (lf 40134926082057) (lf 169328146415636) (lf 1044962122311188646) (lf 3219847)) (node (lf 84023517438318590189256710) (lf 1144019320927797406) (lf 1974385) (lf 1785991)) (node (lf 2886000675) (lf 8560226109437932765320) (lf 3178765) (lf 126456051843126)) (node (lf 102816082649251) (lf 119311441764505) (lf 3178821) (lf 102816082649251))) (node (node (lf 9961593105864873607174) (lf 101717107875993) (lf 1925227) (lf 1089543)) (node (lf 1261021641035644936) (lf 13624729795) (lf 1859763) (lf 12215001142)) (node (lf 335909) (lf 13758980293) (lf 3408153) (lf 14631370824)) (node (lf 15906218149) (lf 6376054863) (lf 3424599) (lf 15906218149))) (node (node (lf 1187977) (lf 102816351084699) (lf 7584194667) (lf 14362001413)) (node (lf 120409073901723) (lf 56630687899719) (lf 136904768684216) (lf 16107315312)) (node (lf 100617059377319) (lf 1827023) (lf 3244331) (lf 131955757547606)) (node (lf 12819226791) (lf 778321) (lf 3506533) (lf 12819226791))))) (node (node (node (node (lf 9518817198302440767492) (lf 62125695672361) (lf 843875) (lf 3506535)) (node (lf 1543675923) (lf 855786745484361882) (lf 7584194605) (lf 15436128358)) (node (lf 12684861589) (lf 118211393167559) (lf 25636626494) (lf 92369177608216)) (node (lf 127005875298467) (lf 12396716465226540187664) (lf 3375413) (lf 16107913328))) (node (node (lf 1613957) (lf 3691405347) (lf 195719646969892) (lf 3473779)) (node (lf 117108525670547) (lf 69823216705567) (lf 17114685671) (lf 12214255623)) (node (lf 14966579351) (lf 1477224663142154248) (lf 3219847) (lf 14631108648)) (node (lf 8560081976655523119240) (lf 1540278906820018198) (lf 3244351) (lf 8560081976655523119240))) (node (node (lf 7379454313395251101828) (lf 1396149973036711958) (lf 136904835915945) (lf 3473789)) (node (lf 118208171548823) (lf 175926021586976) (lf 16175177961) (lf 16107044871)) (node (lf 15235063971) (lf 181424653688898) (lf 3326221) (lf 109963645616186)) (node (lf 1417261) (lf 136903762026649) (lf 3490121) (lf 1417261))) (node (node (lf 1433735) (lf 136351858475176) (lf 13355929156955920744490) (lf 10201636888)) (node (lf 119309428007061) (lf 1459205866317692932) (lf 3080313) (lf 1736721)) (node (lf 94569275629700) (lf 5436465227) (lf 3244315) (lf 139651399532616)) (node (lf 3288719399) (lf 69825364418639) (lf 3375457) (lf 3288719399)))) (node (node (node (lf 1335443) (lf 97318524526761) (lf 7181492323) (lf 3457387)) (node (lf 5570224147) (lf 1564735) (lf 131957302051020) (lf 16107217008)) (node (lf 2080595991) (lf 127008023044291) (lf 17249067231) (lf 14228324376)) (node (lf 8486322024707295297670) (lf 5839151171) (lf 3506485) (lf 131956831289446))) (node (node (lf 319495) (lf 12282388627) (lf 196819494387782) (lf 3408249)) (node (lf 954848893111279748) (lf 140200551866551) (lf 17114685615) (lf 13422362631)) (node (lf 2214846489) (lf 128107668906183) (lf 3416479) (lf 136350717116456)) (node (lf 1400875) (lf 122060287959238) (lf 3408193) (lf 1400875))) (node (node (lf 1679505) (lf 101717107957911) (lf 132506789159081) (lf 3383707)) (node (lf 6715326495144419672198) (lf 5033730115) (lf 17248952497) (lf 17046683655)) (node (lf 15235113123) (lf 129207314784459) (lf 3293455) (lf 126456320278586)) (node (lf 7315234853) (lf 122610245001371) (lf 3293515) (lf 7315234853))) (node (node (lf 1695919) (lf 1414164371814629402) (lf 15772442827) (lf 12214902838)) (node (lf 1269787) (lf 918844288368394372) (lf 141303956185305) (lf 1785873)) (node (lf 56628540153895) (lf 14027448523) (lf 3375401) (lf 15705210986)) (node (lf 4228243495) (lf 140202699612367) (lf 3490145) (lf 4228243495)))) (node (node (node (lf 1089541) (lf 1080961229026328720) (lf 15504007331) (lf 3441009)) (node (lf 12013707411) (lf 8523341883) (lf 17114734827) (lf 17046741118)) (node (lf 10805829787) (lf 8486466157489772093574) (lf 140754602934462) (lf 128653061865496)) (node (lf 1333091880732508196) (lf 118761551593620) (lf 3424567) (lf 136355146301546))) (node (node (lf 1368199) (lf 3422855189) (lf 15638257891) (lf 3506553)) (node (lf 47832447000599) (lf 140200551833759) (lf 1144046262452601006) (lf 14362001415)) (node (lf 1335331) (lf 128106595131529) (lf 3547567) (lf 14228570166)) (node (lf 102815948431523) (lf 122060220711062) (lf 3522881) (lf 102815948431523))) (node (node (lf 918828892453732484) (lf 828762948696850582) (lf 1080992019110232232) (lf 3506559)) (node (lf 1253401) (lf 13356277955) (lf 811059) (lf 11274616849)) (node (lf 303139) (lf 129207314768067) (lf 3162391) (lf 139650460008506)) (node (lf 11879686309) (lf 14698496154) (lf 3342675) (lf 11879686309))) (node (node (lf 270353) (lf 103916399583387) (lf 1062978719843958954) (lf 13422862408)) (node (lf 120409073885339) (lf 47833655337027) (lf 140754200363224) (lf 15704342545)) (node (lf 88859811120685952419553286) (lf 1695947) (lf 3506473) (lf 14631485526)) (node (lf 1450159) (lf 1004422578034032798) (lf 3391845) (lf 1450159)))) (node (node (node (lf 565253) (lf 483379) (lf 7315677221) (lf 3539313)) (node (lf 1220629) (lf 8523341871) (lf 16175128783) (lf 10200743943)) (node (lf 10671579287) (lf 44535120437257) (lf 17249009904) (lf 102265856147496)) (node (lf 128104984289447) (lf 1761367) (lf 3359035) (lf 139654620758136))) (node (node (lf 79791760605864921497911300) (lf 20669825044) (lf 136905372803303) (lf 3375485)) (node (lf 84023517546408279781031942) (lf 4228259873) (lf 202317723697232) (lf 15435874311)) (node (lf 3422871587) (lf 8560262138234951729288) (lf 3195149) (lf 128655075131446)) (node (lf 129205167055019) (lf 136903762043081) (lf 3227973) (lf 129205167055019))) (node (node (lf 1302673) (lf 136901614297257) (lf 59930565173291) (lf 1187845)) (node (lf 1261025489527685128) (lf 15235342531) (lf 1851570) (lf 12482723857)) (node (lf 368677) (lf 15906480331) (lf 3424537) (lf 126457259802696)) (node (lf 15906349229) (lf 8523604055) (lf 3473751) (lf 15906349229))) (node (node (lf 1319057) (lf 855787295844221098) (lf 893035) (lf 14362386518)) (node (lf 120409073868947) (lf 56630687883331) (lf 1153058409375531192) (lf 16643981329)) (node (lf 127005338443943) (lf 1712209) (lf 3260715) (lf 136353804124246)) (node (lf 1433767) (lf 778273) (lf 3359079) (lf 1433767))))) (node (node (node (node (lf 1204359) (lf 7583703085) (lf 876643) (lf 3539303)) (node (lf 1812111379) (lf 12685099180) (lf 892973) (lf 15704342533)) (node (lf 1302559) (lf 127008023060679) (lf 210015244501054) (lf 100065759117336)) (node (lf 127005875364007) (lf 132505178595529) (lf 3391797) (lf 16644784248))) (node (node (lf 1105927) (lf 3959840803) (lf 1603340847549022244) (lf 3506547)) (node (lf 117108525703317) (lf 96114251522628260181950494) (lf 15772475599) (lf 12214919222)) (node (lf 14966841503) (lf 1477224663142137864) (lf 3227907) (lf 126455112319016)) (node (lf 8560118005452542083208) (lf 1540282755446259734) (lf 3277119) (lf 8560118005452542083208))) (node (node (lf 147337511043076) (lf 1396146124410372118) (lf 128108608430249) (lf 3506557)) (node (lf 118209782161559) (lf 21475229728) (lf 17248952553) (lf 16107233392)) (node (lf 11476983971) (lf 120410416455883) (lf 3162383) (lf 14228602938)) (node (lf 3020251173) (lf 136903761928345) (lf 3539273) (lf 3020251173))) (node (node (lf 1695879) (lf 136351858475160) (lf 15906726115) (lf 11274616837)) (node (lf 7969822186296669536392) (lf 117111478853827) (lf 3080313) (lf 1736849)) (node (lf 1368103) (lf 5436465223) (lf 3277083) (lf 14363033686)) (node (lf 4228259887) (lf 122610245099727) (lf 3408225) (lf 4228259887)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 6913024067) (lf 3285391)) (node (lf 5570256915) (lf 4228341815) (lf 131957302050988) (lf 16643981317)) (node (lf 4228112411) (lf 127008023109831) (lf 17249067199) (lf 117657945423896)) (node (lf 1384489) (lf 5839151123) (lf 3522869) (lf 136354877866086))) (node (node (lf 581639) (lf 12550824099) (lf 196819494387750) (lf 3424633)) (node (lf 1237015) (lf 140200551866543) (lf 17114652879) (lf 13422878792)) (node (lf 270367) (lf 128106595147913) (lf 3449251) (lf 139649252048936)) (node (lf 58827831861283) (lf 122060287959190) (lf 3440961) (lf 58827831861283))) (node (node (lf 1417373) (lf 105015777091735) (lf 136904835670185) (lf 3408255)) (node (lf 7895918115861830975622) (lf 5570601027) (lf 16174948529) (lf 17046757502)) (node (lf 8338730055520019054755) (lf 120410416439491) (lf 3178773) (lf 128655343566906)) (node (lf 11879686315) (lf 14899962058) (lf 3342667) (lf 11879686315))) (node (node (lf 927837191354318982) (lf 1414162721943142426) (lf 15772442795) (lf 12482723845)) (node (lf 155033153003538) (lf 954873085387358340) (lf 141303956185273) (lf 1786001)) (node (lf 56628540137507) (lf 1712335) (lf 3408169) (lf 16107864176)) (node (lf 11879702699) (lf 140202699612319) (lf 3514795) (lf 11879702699)))) (node (node (node (lf 73733) (lf 1080961229026295952) (lf 15772442819) (lf 3457393)) (node (lf 10403111059) (lf 4228309039) (lf 16175161551) (lf 1187847)) (node (lf 10805829783) (lf 8486466157489704943750) (lf 141304358969585) (lf 131951596797976)) (node (lf 1333088032240467976) (lf 14497259668) (lf 3473719) (lf 139653681234026))) (node (node (lf 1630343) (lf 20669939748) (lf 128108608643239) (lf 3539321)) (node (lf 47832446984211) (lf 860289795624386718) (lf 1144046262184165550) (lf 14362402902)) (node (lf 2617548835) (lf 8560262142083443769540) (lf 3383707) (lf 117659958689846)) (node (lf 129204227498147) (lf 119311441764553) (lf 3547567) (lf 129204227498147))) (node (node (lf 385055) (lf 855785096552431766) (lf 1117020816129196200) (lf 3539327)) (node (lf 18143619768341) (lf 13624713411) (lf 679987) (lf 11275477032)) (node (lf 3020234789) (lf 1053955576194228418) (lf 3211543) (lf 14228717640)) (node (lf 12685025453) (lf 122060489179290) (lf 3359063) (lf 12685025453))) (node (node (lf 401425) (lf 105015911276699) (lf 1941613) (lf 1736709)) (node (lf 102815008776339) (lf 47834058006599) (lf 140754200363192) (lf 15704662122)) (node (lf 100616656707747) (lf 14966972615) (lf 3522857) (lf 126458199326806)) (node (lf 12819226795) (lf 1144036915530023070) (lf 3424613) (lf 12819226795)))) (node (node (node (lf 1122437) (lf 417827) (lf 7315431461) (lf 3359091)) (node (lf 1677893651) (lf 8523341855) (lf 16175128751) (lf 10201653272)) (node (lf 12819095707) (lf 1477224663142154308) (lf 3162371) (lf 109962437656616)) (node (lf 101716168335497) (lf 47834326425623) (lf 3391803) (lf 101716168335497))) (node (node (lf 110512261243017) (lf 1499191) (lf 132506789404873) (lf 3391869)) (node (lf 100615582834835) (lf 21475344432) (lf 202317723697200) (lf 15436144742)) (node (lf 6644129827) (lf 8560262142083443769480) (lf 3244301) (lf 131953610063926)) (node (lf 129205167022243) (lf 136903762043033) (lf 3342661) (lf 129205167022243))) (node (node (lf 1433745) (lf 136901614297241) (lf 59930564976683) (lf 1089553)) (node (lf 1261025489527668744) (lf 1017924579749298371) (lf 2039929) (lf 12483436602)) (node (lf 95119098552483) (lf 14027432133) (lf 3490073) (lf 128656283091016)) (node (lf 8707709976289488486564) (lf 6376054815) (lf 3490135) (lf 8707709976289488486564))) (node (node (lf 1450129) (lf 855787295844221082) (lf 7315742765) (lf 1785861)) (node (lf 837756402579759250) (lf 56630687948871) (lf 3113068) (lf 16644186232)) (node (lf 127005875314855) (lf 5436465225) (lf 3309867) (lf 139652339056726)) (node (lf 1564847) (lf 663585) (lf 3408231) (lf 1564847))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xec23cfc17f0875 0x5e421d47a1818e 0x1e9629786428f47 0x15223d3c54900b5) (w 0x1402d85230c76 0x5be0b781710f53 0xeb20b8c34f05bd 0x120427f47ab860e)) (q (w 0x1ebe15085048f5b 0xf3a3cfc4db0f3d 0x1ece1a987b187da 0x13823dac5fd0859) (w 0x1ee629b87b78c56 0x18ac3ddc64d0b21 0x1efe27382430f7b 0x11c28f86390a75))) (q (q (w 0xd5423a47c1800a 0x147c00247c3882e 0x14f6292853c8a3f 0x15262a487c5808e) (w 0x8e23dac5370f69 0x9123e3c52d0b0e 0x14c42fc47c9816a 0x1f2e07e83d08bf3)) (q (w 0x180a3e6c09d0475 0x165e2cb87cf8c32 0x1f4605c80b702dd 0x17d43e9c6410c59) (w 0x1f5e13983d08fab 0x1ba3ecc4150025 0x193430447db83fe 0x11843eec63d0c13)))) (q (q (q (w 0x1f7e203847d09fe 0x1f86203847d08c1 0x1f8e258837900dd 0x9123edc3790fb5) (w 0x165411c82c101ae 0x14dc29785850b56 0x35e10d864b0ca2 0x123f2c3b9075d)) (q (w 0x149629285230812 0x17f23f3c4050845 0x10c42c287e98c9a 0x1fae10d816d0476) (w 0x15f23f6c21d046d 0x161a2bec5670c1e 0x1fbe27387d38fa6 0x19423f8c3b70761))) (q (q (w 0x18cc27547f38c62 0x171629985c48feb 0x8ea183c3070fe1 0x16723f8c01b0032) (w 0x1fde135859d8a6e 0x4a2b5c6290ad5 0x10923fcc22d0456 0x14b42fa87fb880a)) (q (w 0x1ffe27387fd8c5a 0xed2400c2f90859 0x18c430a480387d2 0x1f5427348058c5e) (w 0x10b43f4862a900f 0x202e326864a9013 0x203e282880d8c56 0x17e42c5481189d6))))) (q (q (q (q (w 0xec240ac4251027 0x161c11d481785e6 0x2066273862d0c82 0x139240dc80d09c9) (w 0x163a40ec52d0c5a 0x192c282458f8a6a 0x1fbc11b481f8a6e 0x208e1f583b49043)) (q (w 0x1612412c3d9075d 0x15b40cb48278f76 0x13e22b6c5910a6e 0xee427d48298772) (w 0x20b6320863e9057 0xd4c1eb482f8c5a 0x14c42b9483187ce 0x14dc32585068a63))) (q (q (w 0x139440685068ae7 0x20ce2b98584901b 0x1a2a41ac4810fcd 0x66c3418209087a) (w 0x20de00d801702da 0xa6c41cc21b0485 0x6c00c823c9077 0x156c2968587107b)) (q (w 0x20fe00c801701be 0x18bc27148418262 0x21162d788438a5e 0x18ba2b1c6390ac5) (w 0x19342d5462f8a5e 0x112427a48478b22 0x1fce3f985049093 0x17d2425c5ef0abd)))) (q (q (q (w 0x206c28145f58c82 0x213e3208586909b 0x157c299863509c9 0x157e1f085028a67) (w 0x13d2428c84f0b59 0x7ec0374853887a 0x215e427855a90ab 0x141a42cc80b0bc9)) (q (w 0xab413f485b87ba 0x1014217485d8452 0x2186202843090bf 0x9fa431c4050859) (w 0x1e942c448658452 0x7400d87fa90cf 0x21ae40585f290d3 0x15da2b8c6310ae1))) (q (q (w 0x17f443045778a6a 0xa123dbc7b70a6e 0x4c406f486d81fa 0x21c616a831290df) (w 0x1a0a1ffc3ff064d 0xe0c200487390d2 0x6410d881890eb 0xbec21648198036)) (q (w 0x169a43cc40d10ef 0x146a2a5c54b0c1e 0x10f443945a78896 0x21f63f485f290f7) (w 0x175a41bc837032d 0x18c42ed45d78c9a 0x21fe14d85068bb7 0x21ec440c8130479)))))) (q (q (q (q (q (w 0x21ee00d80190a36 0xafa441c3dd10fd 0x1a2c10481930482 0x64e00d80170a2e) (w 0x1a4c442c29b0a09 0x192c2b785ad0326 0x16142c385370a5a 0x19ac333821b0476)) (q (w 0x6c00c825f04c2 0x1eb20c9c8410cc6 0x1624325c52f0c86 0x21ec28b823d0d16) (w 0x64c27d801b0032 0x21ee1e286768327 0x1a3c42086630326 0x6c00b88368327))) (q (q (w 0x20dc43d84f4906f 0x8ec2c3852d0ade 0x98433586670436 0x161e00d801904be) (w 0x198c2c3887b09f1 0x64e34781931082 0x18f22c3c3bf09f5 0xa8442d48379016)) (q (w 0x170e30c85c29083 0x196425884af00dd 0xee43b9487b8cba 0xec06f48878efe) (w 0x10ec24f81889113 0x6a20c4c011061a 0x13c143488b82fe 0xd6c17842878512)))) (q (q (q (w 0x204c211428985ae 0x223e40e863e911b 0x147a448c2fb0741 0x18fc27f451f8a42) (w 0x224e31685218a5a 0xf3c377489589ce 0x22664038420912f 0x11a44bc3d9112d)) (q (w 0x59c217453b8a76 0x37244ec1a51137 0x4c4160489f8262 0x10bc3dc85fc9143) (w 0x228e23e84fe8f73 0x91231fc6f70c7e 0xa6405c88a58436 0x12f43da8610914f))) (q (q (w 0x91a3dac2fb0706 0x72c16348a9816a 0x22b605a83a49157 0xafa457c21b048d) (w 0x152402d41cb8396 0x22c609882c68a93 0x15a4291c63b0a45 0xa3412c48b3800a)) (q (w 0x101c23c8420916b 0x90c3f98594916f 0x22ee1dc86e69173 0x16462c8864d0ab1) (w 0x10c245ec15b0dad 0xb841cd48bf82da 0x230e14782449183 0xe3428f48c5816a))))) (q (q (q (q (w 0x6460c882be918f 0x18fa464c2fb0861 0xe0c261481d903a 0x23361c184bc9197) (w 0x1bca3d2c7a50bed 0x6ac0b38445085e 0x233e03f807b0346 0x1baa468c2230489)) (q (w 0x86c12380b51176 0x69436d86d302ce 0x56c36b825d04c2 0x13cc0a8807f00f6) (w 0x23563d288a291a7 0x18fc296859311a5 0x22f2469c81d0dfe 0x207437f88d3119e))) (q (q (w 0x54431f852d0bfe 0x140a296c6f7080e 0x14d42da463f87ba 0x16d632b82c10a6b) (w 0x2282467c8070845 0x11f437b48d3852a 0x23661ab83ce91af 0x108a46dc4070845)) (q (w 0x1bdc203852d11aa 0x97412a48d791ae 0x1ec12e888a91bb 0x209c12248df80fe) (w 0x5160a284dc91c3 0x17da471c209097d 0x2d41d1464b8c96 0x239e2eb862a91cb)))) (q (q (q (w 0x1fea474c2090331 0x104c3ec48eb82b6 0xcea3ecc69b0cc2 0x134330831705e2) (w 0x20403d80610d36 0x1764320862091db 0x34007841a91df 0x14dc30f84d891e3)) (q (w 0x177c2f785988a6f 0x187e31886008b33 0x18c42ca48f38ca2 0x10ba47ac6510b2b) (w 0x11dc21048f782da 0x23ee328850291f3 0x1b6a297c6010a5e 0x1092432c6df10ca))) (q (q (w 0x11bc14248fd82b6 0x24060ad87e691ff 0xe62481c8f109b9 0x113445e490585c2) (w 0x241604e8904917b 0x8da483c2f30859 0x2bc40b49098436 0x242e0ad8236902f)) (q (w 0x1ec063825f01d1 0x146c27a490d80fa 0x244641685e6921f 0x8da326c64d0c21) (w 0x332489c6490b1e 0x17434d80e10122 0x245e20288be922b 0x179248cc4950ded))))))) (q (q (q (q (q (q (w 0x27411c491b8bae 0x247e2408420923b 0x108a490c7dd08c5 0xb84210492388f2) (w 0x17bc2f649258732 0x1864301842c8bdb 0x249e1d085dd0c07 0x90a404c80909c1)) (q (w 0x10ca494c2450fa2 0x11e446d42418482 0x24ae17d88628867 0xc7a496c2950a09) (w 0x185a497c2fb0706 0xa5443246178c32 0x1bda432c28d0536 0x1372498c47d0926))) (q (q (w 0xb9c18b42338466 0x1a6c030833f0682 0x1772499c08100f6 0x1a6c3fc49358f9e) (w 0x26407f47f98cc2 0x24e602e8049126f 0x12f2239c4730509 0x16dc2cd493b8902)) (q (w 0x170631885c08b37 0x1faa49ec26309f5 0x180c32947eb82b6 0x1576318855c8c07) (w 0x22c249fc6310bed 0x8a426e49418412 0xb842fb84209287 0x101448f45f78c62)))) (q (q (q (w 0x130e10484c2928b 0x9624a3c4491265 0x941cd4949855a 0x23bc1d0494b8042) (w 0x21f421048ef89b2 0xf043ad487d885a 0xb5c1ab494d8f0e 0x25464098236929f)) (q (w 0x1e2a2a3c6390a8d 0x8ca4a9c405080e 0x1ba119c00f0022 0x254448049558d96) (w 0xfcc28a495782b6 0x86c4ab4959856a 0x25761dc839692b7 0x257e10e821b0e61))) (q (q (w 0x145242bc8570471 0xd442a4961856a 0x188631084d890ab 0x258e111828f0485) (w 0x25961c1847b0979 0xae24b3c51709e9 0x1fcc3004969824e 0x138447383a68fe7)) (q (w 0x49c3f248e785f6 0x61412c496b8246 0x18c4300842e830b 0x25b60bf82508c03) (w 0x12362468053091d 0x123e27f882d0c25 0x134c1d2496f897e 0xd461a882de92e3))))) (q (q (q (q (w 0x17f625e864d0bf9 0x10b2326c48112dd 0x59c0d1497192e2 0xc041d849738402) (w 0x25de0df827c92eb 0x13fa4bcc3dd1099 0x5040b1497b906e 0x24c08080aa8283)) (q (w 0x113c1e384fc8157 0x25fe26b88e492fb 0xb9429f86290b79 0x14f42c145bd808e) (w 0x148c002453d808e 0x152e2a5805a8a47 0xe9a4c0c48f0979 0x86c05a82470b32))) (q (q (w 0x261623d84fe9307 0x150e02385e30a85 0x25c24c3c3e30a0d 0x151c02d497185f6) (w 0x122424580548a8f 0x122e090827e8913 0x1622305c6410c15 0x186430645898c62)) (q (w 0x186642c84008c1b 0xf3a1b7c36f09a1 0x14c145498986a6 0x2636114896c9317) (w 0xa220e7c1cf0429 0xd6c4a74289804a 0x2ae01080aa929f 0x58a0b0c02302c1)))) (q (q (q (w 0x9417641638046 0xbc601282f085db 0x6320c5c0350315 0x1f4099418d806a) (w 0x59601181648267 0x2b210ac07f0429 0xcc06940ad8042 0x34601980d081a7)) (q (w 0x332067c033019d 0xdc3ed40cd8066 0x10e01880428fb7 0x85a020c0310081) (w 0x1fc109421780fe 0x8601080a88427 0xe22054c0810715 0xc402243898102))) (q (q (w 0x9601282ee808b 0xc52177c0370625 0xdc1884313806e 0xc5601b83168623) (w 0x21c218bc44511bd 0xefc486438b806e 0x73e03f81ce90e3 0xf20a0c1d10281)) (q (w 0x1e41c2403d802e 0xb9600e82e483a3 0x5ca0bac02d02e9 0xac05e4173805a) (w 0x28600c80a0817b 0x2ea105c0770415 0xdc3f140bb8056 0x6161158184870b)))))) (q (q (q (q (q (w 0x251a3f1c26112f9 0x26448148df8782 0x5be016816e9207 0x6223e8c02b0fa1) (w 0x101443e41898016 0x149e293800490fb 0x12294c5290009 0x150402340058a56)) (q (w 0x14fe29f80468a57 0x16a023c545008d 0x16e4169405b8a9a 0x15062ea839085a7) (w 0x13621c8c5d30721 0x188c26c45458c4a 0x136631384d88a9b 0xb4a2dcc5ef0bbd))) (q (q (w 0x16dc2b042d38bde 0x168e2db85a28ac3 0x18822cfc6410b3d 0x18c42a645b78c82) (w 0x155631c85548a9b 0x17222bcc6390af1 0x18a42a845c98c76 0x149e31485268aa3)) (q (w 0x14aa294c60f0a51 0x178c2e6452b8c1e 0x16e2f1805a8b9b 0x11a002c5a90009) (w 0xcc00940478b52 0x19e03380128067 0x4a2d4c6590025 0xc40094027804e)))) (q (q (q (w 0xd601a80128063 0x4a01bc0370025 0x194009406380c6 0x174e34c801280cb) (w 0x4a2eac69b0025 0x1aac00945df8d76 0x17be35180128bc7 0x4a307c6bf0025)) (q (w 0x1abc00946218d3e 0x189636180128c47 0x4a313c6cf0025 0x1a9c00946298d96) (w 0x18e635980128c63 0x4a31dc6b70025 0x1c03740138d8e 0x26004806e800f))) (q (q (w 0xf2005c00b00dd 0x10a01ec0730052 0x7c0204043803e 0x11600f80448083) (w 0x502037c1ef039d 0x542d440238046 0x9e32d8026802b 0x174a00fc01f0061)) (q (w 0x19842ea40318cbe 0x73e34085de8283 0x17ba0f7c6710bc5 0x1a1430745a98cd2) (w 0x175633286208ba7 0x18922efc6750c45 0x1a5431345e38d12 0x183e34886288bdf))))) (q (q (q (q (w 0x18e2310c66d0c61 0x19f431d46238cf2 0x4e34680128c4b 0x1f9a0c4c4130311) (w 0x211c15f415982b2 0xa3c0b682430c4f 0xd5416f46298446 0x18e614782be8c63)) (q (w 0x13ea31dc21d1215 0xbb41c946418886 0x196e1aa834d0cb3 0x3fa1cfc39f048d) (w 0x219c27f465f80a2 0x1996240863b0cc3 0x1ce2334c0c904a5 0x112336c711016a))) (q (q (w 0x494067404580f6 0x19d620b84dc8ce3 0x19f6033806307f1 0x12dc340c06907f1) (w 0x245c3a1468586f6 0xc92344c72f0f22 0x141a346c3830076 0x11f43c946918542)) (q (w 0x101c21046958902 0x1cc234dc5e30d33 0x228c3cb469f90fe 0x1a9e23e84208d47) (w 0x1a643cb46ab92a6 0x1ace09080fe8d5f 0x1abc35bc47d0f2d 0x1aee14a85068d5f)))) (q (q (q (w 0x1034217469f8d3e 0x1c5c26187048d7f 0x34609280d08d87 0x1b1e01b80330761) (w 0x1b2e0fc81fd029d 0xe9a367c47d0e79 0x20bc451490b816a 0x178c48bc4e9121b)) (q (w 0x25f61c08548928f 0x263e36382dd0761 0x1dd24c8c2230485 0x18ea4c9c78907ba) (w 0x265614a88339066 0x1daa2e5c5270b95 0x16dc3274997880a 0x138c3c349998d22))) (q (q (w 0x267610e85b69337 0x73a314c2090c51 0x1bbc00580070012 0x1e403a8400839f) (w 0x267e22184f48ddf 0x13e24d0c28f0e85 0x26961e289a384be 0x154a4d3c43d09ed)) (q (w 0x18ea294c0a10a52 0x136c12947ef8fde 0xa9415185489353 0x26b61bc83109357) (w 0x15924d7c2a10489 0x159607780a10aa2 0x228416080870212 0xafa4d8c23904da)))))))) (q (q (q (q (q (q (q (w 0x14d432b49b38412 0x1d7a4dac85b1142 0x8da4dbc7930706 0x31c129415782ae) (w 0x26ee06383ae9373 0x241411d43bb8776 0x26f62fa884f084a 0x26f24dfc03b113d)) (q (w 0x1af42a449c182b6 0xee427a49c38de2 0xf6405787e4938b 0x27262c4863a938f) (w 0x55a4e5c8270c75 0xdcc4a74157843a 0x273e0438564939b 0x162410e82951361))) (q (q (w 0x14d4327859f0ca2 0x56c21449b18cae 0x274e31685f513a3 0x3ba4eac03b064d) (w 0x1c01a49d7810e 0x4bc16049d98016 0x2776428823893b7 0x6ca4efc3bd0681)) (q (w 0x267a2bec0ef0afa 0x21c437549e1877a 0xf42438c6db0da6 0x66a4f1c26d01da) (w 0x20924f2c07300ee 0x193c1228507015e 0xffc44448258b26 0x1496205852487ff)))) (q (q (q (w 0x190a444c2f3063d 0xf9428149e79392 0x27a61df89ba87cb 0x55c0e487f70b09) (w 0x27ae243853a8fef 0x3ba4f6c9c90ca1 0x8e429580870ace 0xe8a4f7c21d02ae)) (q (w 0x1f021d1c38f0116 0x27c63f6815702a6 0x1d9a4f9c7ef0df9 0x27d639a870d13d2) (w 0x100222ec45d0365 0x405049f786fe 0x27ee3d284fe93f3 0xf641ee83bb0e45))) (q (q (w 0x27fe4d8850693fb 0x9b23fbc21d0fed 0x193c2c4859f13de 0xf8c10e85050ca2) (w 0x207e40f863c9403 0x19dc4f68a010a0d 0xeec33149ed8dca 0x280441fc83f0cf6)) (q (w 0x280e1ec83dd07fa 0x100406e803b03a1 0x27cc5018832940b 0x1a3c40c866a9067) (w 0x11ec5024a039402 0x43408480a10366 0x15442bf805700b2 0x21c02cc9ef0ba2))))) (q (q (q (q (w 0x1f1429f854302a6 0x1fb411c826d04d6 0x16242cf85ed0fe2 0x194432786550aba) (w 0x1fdc4f98a030a0e 0x20cc40f821d09fe 0x2bc42b80dc903f 0x25743f286d1013a)) (q (w 0x280403986e90776 0xf741ec821d107e 0x167c136483387fa 0x1fc4470866a907f) (w 0x2743e341938326 0x1ba41dc895d104a 0x20cc0c98a010db2 0x64e26f821d07ba))) (q (q (w 0x1f1429f854300b1 0x9ac0a980870dde 0x1fc43f6823904da 0x15742c4859f0bda) (w 0x141c328864f0caa 0x87427f87f70326 0x27b440f89e700b3 0x1f1e004860e8327)) (q (w 0x1c7c2c585c3063d 0xb8417983290472 0x27141c983ad013a 0x139439683b912ba) (w 0xf6410e83fb101e 0x6ca18fc3dd0e46 0x159c07788a300ae 0x21c2a1852b0afe)))) (q (q (q (w 0x9b413581c70272 0x20b42cf87ed0472 0x141c328864f0b12 0x199c36a821d063e) (w 0x1fde00485a8863f 0x1c82407c3c509f1 0x64e14a8193063e 0x117422f82d309b1)) (q (w 0x27ba169c1eb0366 0xfec1d0431f821e 0x16842e085db0642 0xbd4169831f04de) (w 0x27c01d89f1071a 0xf0417087190eca 0xe5c1cd877f078a 0x150c04e857f12ba))) (q (q (w 0x1fb40ab823902a6 0x1c043668693043a 0x267c475879082a7 0x26820abc39305c2) (w 0xffa169c3c51346 0x27417087650076 0x55e1cb839302ae 0xc7e08983db0f4d)) (q (w 0x42e088810b01b9 0x4461bf82f70649 0x79c0cc42f78f4e 0xec08582f703da) (w 0x55c44383c10eca 0x1a4c3e282d30e32 0x121c3b987010d9a 0x17e429885c31096)))))) (q (q (q (q (q (w 0x13fc0a9858b0b1a 0x1dcc39787ef0f3a 0x42e0c9872f13ce 0x54e086808b01dd) (w 0x37406d812d13ad 0x55c1e087650076 0x9143a189a50e32 0x724295856702a6)) (q (w 0x1924136826b09fe 0x170c3dd859d1096 0x16142c6858f0bf2 0x1fbc3ce863b0b16) (w 0x1c04349821d0216 0x42e0c987730e5e 0x1efa096c8370a0d 0x121c27f415782da))) (q (q (w 0xb4e11189ae8327 0x1e9a0acc48702b1 0x9aa151c2a50546 0x17a20e4c4ff0392) (w 0x16ac16042f78aba 0x40404980208643 0x6060c0825087ff 0xb40cbc15b032d)) (q (w 0x4841ea445f8052 0x1efe1ff83d489b3 0x137240fc1210135 0x20de11588338832) (w 0x215e32b853511a5 0x1372470c5790365 0x154405048eb845a 0x42e28c810a933f)))) (q (q (q (w 0xf4226cc4d9079d 0x1eaa28cc95d07fe 0x16bc46947ab877a 0xf1c32049a39392) (w 0x26be4f584fe8c83 0x20924bec07912f9 0xe341d049c9905a 0x279e14a89fe93af)) (q (w 0xbe617c86030a05 0x1924301c5351141 0x273c13649eb80b2 0x18f42c4859d0472) (w 0xa544f580590c86 0x42c10e89e707c6 0x219e433823880b3 0x16602c829513d9))) (q (q (w 0x14624e7c3830e3d 0xff419049eb81aa 0x27f438d82450f76 0x1f9405789eb0e0a) (w 0x141c42d83d90e46 0x87414a87251362 0x16439080590216 0x42e2c4823880b3)) (q (w 0x1f3209fc13f08b9 0x10143c8432182a2 0x2ee04280ba88bb 0xe6a3e6c3b70725) (w 0xbd44eb49b1813a 0x109409f826e93d7 0x27417080d902a6 0x1dcc24383970726))))) (q (q (q (q (w 0xf6c4fb8764827f 0x1e9c09f88870782 0x4c445082910526 0x1c0424387c50d9a) (w 0x1e4209fc7730d26 0xe4c17087fb0926 0x1c624f6c773078a 0x158c2bc89ed027e)) (q (w 0x16b427f86a3135e 0x167442585ed0c92 0x16342c7884f0bf2 0x18ec3cd858b0b0a) (w 0x1a4c10e866502b6 0x1cbc3f7879d0e02 0xffc1cd413f80b2 0xbb24d7c3d10b1f))) (q (q (w 0x26424f6c2d706b6 0x121427f49ef82da 0x606115818093e7 0x13ea4fec9f30a75) (w 0x134c1d049ff887a 0x280617d83a1885a 0x13024f2c15b13c9 0x1512501c07900ee)) (q (w 0x21ac28145458bf2 0x10ca503c8b7140b 0x176c500443382b6 0x24fc2194a098c3e) (w 0x168e2d186489417 0x6ca0a9c56302a5 0x8e20e3c139038e 0x1b823e9c4e50fa6)))) (q (q (q (w 0x283603c8073064e 0xe2a507c2e10725 0xca508c3b106ee 0x1f02509c0090016) (w 0x10942438a1585c6 0x27c26a821f0846 0x162449f823d046e 0x27c1108238942f)) (q (w 0x5fc12e81a69433 0xe3417a83a49437 0x9140f6824685eb 0x104c20a85e2943b) (w 0x288608e80cc943f 0x1082511c64509fd 0x12044bd4a2593f6 0xfee1fd84bc944f))) (q (q (w 0x123c51385030902 0x1514210448f8902 0x289e26a82368a8b 0x28a649f85890846) (w 0x238c515c5f50c25 0x283e5078420945b 0x56c5144a2f8806 0x7a409d81b09463)) (q (w 0x12f440284e283d3 0x9fc0e98284900b 0x28d605a87189467 0xc5251bc3db1215) (w 0x2741cb4a3985aa 0xbf417f87a89477 0x37415e82488f53 0x14c42b0859b0332))))))) (q (q (q (q (q (q (w 0xec45685dd0bc2 0xaf60b680b505f6 0xe961d289350861 0x4ca2eec15d11b5) (w 0xdcc1ea411b8236 0x45408d83d091b7 0x120400941158266 0x28f622784fa8237)) (q (w 0xafa33cc94b0cf1 0x56c1048a290b5e 0x18e610486389297 0x8e251fc64309fd) (w 0x12044ab46618cc2 0x290e13084f89483 0xa02522c8450581 0x233a523c1270242))) (q (q (w 0xa6c1214a4982b6 0xa9615289869497 0xf3a4c3c29313b5 0x166c12349db87de) (w 0xb361668344949b 0x293e0b682fb1305 0x13ea528c3db13ed 0xa3c1604a53888a)) (q (w 0x8dc0c8824294ab 0x195c2c485950a6a 0x64614d821b0ca2 0x295e0de82af0509) (w 0x10b252cc1ff0575 0x6f41424a5b86d6 0x297e24a851c94bb 0x298628a849b0a39)))) (q (q (q (w 0x8da0e5c1cb046d 0xe0c2604137826e 0x145c4294a638412 0x299e0f282be94cb) (w 0x299a09bc13d026d 0x62c12c413d83da 0x29a614688a094cf 0x25ba535c82d0b59)) (q (w 0x7f40c5496f8412 0x7ee0fd818a94db 0xf3a263c4c70a29 0x111450d4a6f86f6) (w 0x29c614f85489437 0x1092539c167034d 0x4a53ac2e30812 0x8744ab4a77891e))) (q (q (w 0x152e2a582a694f3 0xfac53dc2ef0769 0x29fe08e80ce94fb 0x2922540c47709fd) (w 0x362524c40708fa 0x87c11d4a83816a 0x25240f74a8582aa 0x86410d821d0c42)) (q (w 0x2a1e33c80350066 0x1b1a410c21b1041 0x22da544c6790772 0xd8417648b7900e) (w 0x2a3608280209517 0x122202ac67900a9 0x19e44c744898cf2 0xde33c8036931f))))) (q (q (q (q (w 0xd2363c6790d8d 0x19e403340358cf2 0xce33c803280cf 0x19f2031c67900c5) (w 0x19e4032467d8cf2 0x276633c89d880cb 0x163a33cc6791425 0x275a509c3d101aa)) (q (w 0x2a1428f42cb8596 0xf6416582e50b76 0x213c34b865d1426 0xc6431585d70c5a) (w 0xe7426f80d50796 0x212c04e80d90162 0xe6c09884e50c6a 0x1840e782e10726))) (q (q (w 0x1522058c05f00ba 0x13cc0d149d7840e 0x284e03f807b034a 0x27be3bb89ef0e91) (w 0x2a1628a867104b1 0x2400580070ba9 0x236c1e845d58da6 0x2a3e20e8a2691b7)) (q (w 0x7600e801b0851 0x18821fec3fd1489 0x1b6c00480070016 0x16245138424948b) (w 0xee41c94a91927e 0x2a5607c83d09527 0xe863f485d70741 0x2a5e11782310c41)))) (q (q (q (w 0x94a54cc1bf08e9 0xafa0fdc25503f6 0x135c1cf4a9b8a6a 0x2a7623c8460873f) (w 0x2a7e225825d09ed 0x22360ad888d0c75 0x138c31987cf10bd 0xcfc51c83409543)) (q (w 0x109426a823a9547 0x2a9e1e781ce954b 0x18fa554c80b0a05 0x2440694aab9016) (w 0x1b9a069c0eb01d2 0x2741ca4aad8726 0x1ec02e80d2872b 0x11ec37b407d80fa))) (q (q (w 0x2a2a557c4a5097e 0x27ec2114a8b85b2 0x2ac6240840302b6 0xe4c559c2d905d9) (w 0x1b5c2278ab58dce 0x2ac627a804d1562 0x2ad248cc47d1231 0x13455886fb0892)) (q (w 0x3f41ea4ab189ea 0xf541fb83ae956b 0x10640a080930122 0x18423e86f708da) (w 0x29ac1604ab780ba 0xa2c09884ff10ca 0x12404980a30da6 0x106425c48658096)))))) (q (q (q (q (q (w 0x237c55b88650282 0x1c0c1cb805f00c2 0xb641768ab10a2e 0x12e602686e70726) (w 0x12e43ec893110c9 0x145c38186e7072e 0x192c21044b99562 0xb8420188658902)) (q (w 0x1b9c1c984b90df6 0xf1c1e080ac8973 0xec50986d69563 0xe0c218832502ce) (w 0xf1437586d305f6 0x2ac437186e70772 0x104420c86f302c6 0x100c025804911ae))) (q (q (w 0x17142f987e90972 0x2acc1cd4ab18bf6 0x13455886e70782 0x12044804ab18972) (w 0xf04476844f0dae 0x14ba476c6f30972 0x55450a4ab787ba 0x20d42108a1582ba)) (q (w 0x20c47686e30902 0x197420c84170282 0x2ac4201869700e2 0x14b449140838de6) (w 0x13b40d548ed8dee 0x22ec041492389e2 0x100c55888ed0822 0x105c0a040838972)))) (q (q (q (w 0x225c2814ab18832 0x1c0c21185f31016 0x14b424d835708fa 0x13420884130dee) (w 0x1bec25c840300c2 0x2adc38148978106 0x235c17d8495085a 0xee41e086eb0dc6)) (q (w 0x1bec44b86f30dce 0x20e25c84030106 0x20403f850d09a1 0x100c24088988973) (w 0x225e04186ff05c2 0x138431685f511f9 0x1bec25c844d0dae 0x100c02682ed112e))) (q (q (w 0xb6417080830dfe 0x235e3e686e6912f 0xb942df8193008d 0xb2c18c80710cba) (w 0x20b42eb84210b7f 0x1384316862b0bea 0x1bac1ec84030902 0x235e04186ff11ae)) (q (w 0x2ae604188430dfd 0x17403083e9039d 0x2ac437b4abb80be 0xf2c1cd80a312ca) (w 0x1b8c55c86150792 0x2ab446b8abb0106 0x56c05887fa8793 0x1b4c270862d0bea))))) (q (q (q (q (w 0x1bac37383930786 0x113437986d71576 0x20c37f86e3087e 0x225c1e486fb0972) (w 0x224426b82388793 0xf2c05187d90de6 0x18b4427809d0632 0x1bac270862b0bae)) (q (w 0xe4c1cd80830dfe 0x225c1ec8abb0dce 0x28c1e543c98792 0x50455d83930736) (w 0x2acc20c84170dce 0xf24025804d0922 0x1baa1e5c0830632 0x175c2108abb0b7e))) (q (q (w 0x18b431585f5105a 0x11dc1ec840309c2 0xf2c37180830dfe 0x1f5451743c98792) (w 0x1c0c1ec884c8797 0xf2604186ff0792 0x1bdc296847d119d 0x124604186ff0806)) (q (w 0xcc40ad889d0dad 0x1341708ab3084a 0x17d4201807f00f6 0x138431987cf0c5a) (w 0x1bfc24884110de6 0xf440e744b98106 0x5041e4839b0126 0x10640b184b9082e)))) (q (q (q (w 0x17c02e804b0922 0x1b9a248c6e700c2 0x24ca25cc491072e 0x50404883af117a) (w 0x1bec37b84110832 0x1094210848108fa 0xb6417084b90806 0x1b9c1c983c91566)) (q (w 0x1bfc403804d0922 0x1f5421240838106 0xb7418a43c989c2 0xb7616e82ee862b) (w 0xf3a248c479119d 0xa6c3e444b986aa 0x24e411781408b7f 0xa7428241418132))) (q (q (w 0x225e40583e48fb3 0x13fc44eca310c85 0x121410384be917b 0x235e10189d6919f) (w 0x8e249cc19110fd 0x20b43d649d78436 0x2ac60418942945f 0xf743e485991215)) (q (w 0x8404a84dc8b33 0x1b4c2cc86eb12ba 0x13ec10d82f304c2 0x1241e0844f067e) (w 0xa6c041808100f6 0x6340d145998db6 0x245427d8163088a 0xbb400882d50762))))))))) (q (q (q (q (q (q (q (q (w 0x13454983b912ba 0x1fc03d805f0096 0x2ae62f28400922b 0xf7414d81310ae6) (w 0xf14130807c8ae7 0x245437585730da6 0x1b6c2cc86e30706 0x202c442407d8dce)) (q (w 0x1bfc2b9c4e30c56 0x2af644286da8b33 0x1f636d807d0b31 0x59c36982610351) (w 0x1ec10d88390f92 0xc844ae459980fe 0x59c37386eb034a 0x1ec10d88390b32))) (q (q (w 0x19442ca858900fe 0x1bec22586db0536 0x1b6c14d850500fa 0x1bfc40d8abc80fb) (w 0xb6c177407d80fa 0x12c0b181a48643 0x1372025c07f00f6 0x5b4300459984f6)) (q (w 0x14143798651080a 0x244c27f46018926 0x1b6c0ad821b157b 0x1bda55fc07d0dae) (w 0x120423e86fb0c02 0x1f436b829b157e 0x50426e407d8db6 0x5b43f9842e8c03)))) (q (q (q (w 0x1bea3f9c29b080a 0x13fc498c4811262 0x2afe282864f105a 0x14d455888d30dbd) (w 0xe7443885050cae 0x204437f807d047e 0xb8447e86d690e3 0xf044998339089e)) (q (w 0x1014040807b0dce 0x10b417986e30de6 0x24fc2ed861f1402 0x1bac1ee85090ca2) (w 0x101440886ff10e2 0x1f219ccabf0de6 0xce414a86df1562 0xf8c14f850680fb))) (q (q (w 0x21c61f089f68673 0x232a47ec3c513fd 0x185c0cd89d5083e 0x17a42f585710b82) (w 0x4c410483830802 0x27446045eb8076 0x27de00780209267 0x1f2232cc00f0cb1)) (q (w 0x15b41234ab18436 0x14140f6885e8adb 0x2d418386ea957f 0x101c2484307815e) (w 0x124425286f68923 0x1f4381849b0df6 0x12941ab8aa68923 0x13d41a0850d05ce))))) (q (q (q (q (w 0x124437f83c10886 0x17c02e8061009a 0x1f4381808100f6 0x10845158aae8923) (w 0x1bdc1048481080e 0x69417084a50dae 0x1ec1e084430682 0x126c37d808100fe)) (q (w 0x2072553c07d0e06 0x2a9c37f881d894a 0x1f4381849102a2 0x1852248c1670dce) (w 0x1bdc23c84bf1416 0xc5c36b8209094a 0x1f4381849b0df6 0x1f440e8702954f))) (q (q (w 0x109240ecaa70dfe 0x100418e853f02ba 0x1f1218ec0710cba 0x44c15387ed1156) (w 0x15ac29285a5063a 0x22840f681750ad2 0x2bc06c80dd013e 0x17b429a8a6904b2)) (q (w 0x18dc2fa884f1096 0x4c4275862d0c6a 0x10ac34b80710cba 0x1244371823f02ce) (w 0x22cc0b9417580fa 0x14d450c8137027a 0x13943168637109e 0x19740ba87f90592)))) (q (q (q (w 0x1b7a0bac23f0d2e 0xb02153c2290c76 0x2bc1538259051a 0x213c425853501ba) (w 0x13ac31686350c6e 0x5d401d81670262 0xe5a0bac4910dc6 0x66c373809d0a5a)) (q (w 0x18542ae857101be 0x1bec1c182090982 0x4c401d849b094a 0x5d437f83170dae) (w 0x1244371807d0e06 0x2d44d880da82eb 0xb8437f8a930dd6 0x18bc4ea84e50dce))) (q (q (w 0xec1c1855d0b82 0x12c008831081b7 0x1bfc22289150876 0x36c27286d70dce) (w 0x11e425e86150c5e 0x129437d86f70706 0x59c04180610936 0x5d436d84910dc6)) (q (w 0x1c0a025c07d0e06 0x12f206dc07d0936 0x120440241758c2e 0x36c37d82a78706) (w 0x14c42d888b0863b 0x66601d82090332 0x15744768a3b01b1 0x2d425e8615127e)))))) (q (q (q (q (q (w 0x101c37389150dd6 0x1b6c49884a50dee 0x4c40cc86d7062e 0x1bec1c1831d0dfe) (w 0x1f4381831901b6 0x165412340db8096 0xf520ccc21b0c86 0x1844a781cf0c02)) (q (w 0xb9c041805f00ba 0xf04040807b0682 0x129406d86e30886 0xe6a040c07d0e06) (w 0xc1c45742478042 0x1b6c275862b0f76 0x1bfc06d86e30096 0x12e373881d0102))) (q (q (w 0x634040c14909b9 0x36e025808300be 0x1b9c1cb86590041 0x1340d28a13089e) (w 0x12603f807b0092 0x1f02026c25d01b5 0x1a5c038865d1432 0x10c42ff884f01b7)) (q (w 0x1b8c37582e305f6 0x13dc27c844f1176 0x1b5c0248167009a 0x354480815d02aa) (w 0x1204210883502a2 0x12602586f3080a 0x1b9c3e680b10dd5 0x108415386e305c2)))) (q (q (q (w 0x12437f84050902 0x248a024c04b0de6 0x1b5c556807f00f6 0x12ec024851d02b6) (w 0x1084170883502a2 0x12c37984050902 0x79c2c1820a8093 0x13616082c70f8a)) (q (w 0xb0416381e70415 0x17403081ce80f7 0x237c371405d80be 0x1bac42186ff13d6) (w 0xf4455d83d90bb6 0x162406d82c90282 0x1f142c1807b0b5e 0x56c0ae815500ba))) (q (q (w 0x20c038865d09ba 0x12437d86e70262 0x17603e87030096 0x151c02fc2ff146d) (w 0x1c0c48c842280c3 0x12437d805d00fa 0x12602586f3080a 0x12e28b87ad0df5)) (q (w 0x1bea02ec48112b5 0x1f438184811232 0x1c44fd804880e3 0x1fe14788d08093) (w 0x2252041c17704a1 0xe5a058c6ff00e2 0x204c3f640db8786 0x252a0a0c15b13a2))))) (q (q (q (q (w 0xf143734177851a 0x82e05880490da6 0x86c153c09d0cc1 0x1b9c4d286db072e) (w 0x2c402486d30416 0x28c436b42c980e2 0x1c0c02582c8860f 0x283a025c0b100fa)) (q (w 0x13ec22286f3080a 0x1c402486d304c2 0x24fc05886e70416 0x190c183804b0c86) (w 0x181a024c0710096 0xe7c472404b949a 0x1f618887a280e3 0x942058c00d0041))) (q (q (w 0x2762105c229055a 0x12442a42c98012 0xc5e04b8a7e860f 0x24003800b0ba5) (w 0x104450f431d8092 0x124604b8a20873f 0x2a62190c3710641 0x103421644eb8832)) (q (w 0x14b62038a9c8a4b 0x1622b5c6831385 0xbc3d440598a02 0x12408080548b4b) (w 0x180611686688b63 0x1aaa23fc47f0bb9 0x12543bd45dd88b6 0x196623e84810ef2)))) (q (q (q (w 0x7f4164c0490591 0x1dec52087228cbb 0x1a5e09187da8cd3 0xcf419f835f05e1) (w 0x1b4e0ff84b28d57 0x97414281470315 0x1b5e082828a828f 0xeba36dc17b04a1)) (q (w 0xa241e746df818a 0xdb41ac80a88dc7 0x6ec13e436d879e 0x1bae20284208dcf) (w 0x1bce02480070cf1 0x145237bc28f1141 0x3fa37dc0490d2e 0x12043a846ff812e))) (q (q (w 0x1e8e31d871a8e07 0x1cc23d4c15b0e39 0x1d4438e874d00ba 0x1a9e20386a68f9b) (w 0x1f823fcc2fb10f9 0x25ec496481d8686 0x3e40c2806290ab 0x4f409d88e09167)) (q (w 0x2644135847b0a76 0x20b411184ff13e6 0x18ac3dd862d0b3e 0x172a45dc6370a6a) (w 0xc141d641af835e 0x1bfe08e86fe8b97 0x962468c00f019d 0x49440f48df8192))))))) (q (q (q (q (q (q (w 0x24d41d3481f89b6 0x7ba470c2fb10f2 0x12400480070016 0x1424479885e91cb) (w 0x122e093848a91db 0xf3a479c0910199 0x1a5c21d491586ea 0x1fda34bc04904aa)) (q (w 0x1023fbc0490016 0x110c19d8337078e 0x22ec271433b8092 0x246614d879a9177) (w 0x2552491c3610735 0x24c602483ed07de 0x1f1e024800b0f8d 0x15249ac1d902c5))) (q (q (w 0x1243ed40558092 0x10e02480428fb7 0xe12020c0490081 0x12424443858092) (w 0x2e024800a8913 0x22003c049000d 0x12433c40098092 0x125c24c80068093)) (q (w 0x6d60da827c8cf3 0x5a611281691495 0x101c451847d1241 0x248614788ba844b) (w 0x1afa4aac9ad0875 0x11244b3452f8a5e 0x97427d49ad8782 0x270e22783c11363)))) (q (q (q (w 0x1024ecc3b90759 0x14124f9c25f04ba 0xd3402a4a138ca2 0x287e1e883cf01ea) (w 0x2a4c082836100a9 0x5fc12a4a2192ba 0x5240a181a49483 0x12bc25886f28287)) (q (w 0x292e451875e8293 0x6a40d381d50429 0x128c2508048949b 0x29fe28e85148093) (w 0x189201ec5390079 0x14e600580070012 0xfcc06584390769 0x2a760ff80089533))) (q (q (w 0x17ba553c37b024e 0x7fc556c0070016 0x10ea557c12706f6 0x2a9c5574abb8cba) (w 0x5260658148954f 0x95a557c30d006d 0x2b0615a80c38186 0x2b0e22383030f3d)) (q (w 0x2b1615982b50015 0x1ea563c17b04b1 0x172a564c1310f5a 0x8ac03145cb876e) (w 0x168e2d1826c9597 0x61c46f4acd89fe 0x702567c22d000e 0x8a4142848b03a6))))) (q (q (q (q (w 0x11e451641d38242 0x30404d4a2d8866 0x223e44787ac95a3 0x1bca569c0fb07a1) (w 0xf5256ac4970932 0x1c256bc8db129e 0x2ab2038c5d90b26 0x19343cc45938012)) (q (w 0x148634a85208bb3 0x55a556c3ed1229 0x259439e41578436 0x1dba56cc7330e7e) (w 0x2b6e3b9876d140e 0x2b6a56ec4070791 0x2b6e27583cf07b2 0x2b6a56fc6950851))) (q (q (w 0x2b6e55682e10512 0x18cc27085050f39 0x2b862f985f91016 0x5e40a7815115be) (w 0x2b7e2288459082a 0x141c571c86b0841 0x2b963cd8793080e 0x12fa573c41509b9)) (q (w 0x1abc28386530c2e 0x2ba60ef820115c2 0x2ba40a88ae10851 0x2b9434a83d9051a) (w 0x15414683d90d2a 0x13ac1e78adf05d6 0x2ab4117828d05c2 0x236c13880f504f2)))) (q (q (q (w 0xf743be4adf95b6 0x138434a83ca95c3 0x8040ce85d9029e 0x2b9c229815f03be) (w 0x1541988353045e 0x441a382ed01ea 0x236c13c827115be 0xbec3b0419d95b6)) (q (w 0x85c0ef43cb8f1a 0x113c0a2c14500da 0xf3c1a382ed00aa 0x9c407a82790022) (w 0x1766117819d11b6 0x1e343bd83cb10f9 0x28ac4b24adf8d2a 0x2b963b287970d5e))) (q (q (w 0x2b7c5728ae30a05 0x14ba56fc9530d2a 0x51402a452f82da 0x13ac56f844f05d6) (w 0x17641ec83e706e6 0x3d413c8aad05c2 0x2b6c57388db04e2 0x29ba0a2c22f033a)) (q (w 0x34c1ff419d8512 0xab4099839704ca 0xcc419a844d075a 0x1ec41a3837105da) (w 0x3d4035801107da 0x1f54357426591b6 0x177219ac79d09c2 0x17663ca850510d6)))))) (q (q (q (q (q (w 0xb8414683351022 0xd1c1a982ed087e 0x6741328011079e 0x1a9c3ca47d5828a) (w 0xb84275881189c2 0x141c328893f0c5e 0x99419a83d9051a 0xdcc27582e1028a)) (q (w 0x1ca20cec19d0faa 0x99621285dd02b6 0x2b6e49f87d592a6 0x1124176835b14dd) (w 0x5160a28011033a 0x3fc15c83ed07a5 0x34178828900a2 0x514036806b0022))) (q (q (w 0xcc419483ac833b 0x2b7e45087128653 0xbb2571c9b30e4d 0x8741364ae58022) (w 0x2bae2fa87d495d3 0x17d4576c6950841 0x2bc6198839695df 0xd1c07f810115ca)) (q (w 0x341f683cf11b6 0x360ce814500d6 0x1dfc3c888c90ec9 0xd1e09f8752833b) (w 0x1d42080c10101fd 0x4fc464c755091e 0x1ac03682b895cb 0x22006c145001a)))) (q (q (q (w 0xf4a0a2c2b50566 0x1e721e9c127023e 0x18cc2838af389c6 0x2bd62f985f91016) (w 0x1afa2ecc5d90f39 0x1abc0b685f30fd2 0x1cbc3c887970e86 0x194449f8aec95ef)) (q (w 0x2bb64a98af70a0e 0x2bde15782b10011 0xbb257cc1bb029d 0x146c27c4afb95e2) (w 0x2bfe08f83d095fb 0x2d44704b01824e 0x1c5c527877a91c3 0x1e3439587610e7e))) (q (q (w 0x345808a9c949f 0x2a761178ae6801b 0x1cbc3c886b712b5 0x192c3574b038e86) (w 0x123c3cc464b8f36 0x2c1e34a84fe960b 0x2bbe2708aef0c59 0x254c17086951449)) (q (w 0x2c2e16c84dc9613 0x2bb2080c0930201 0x1dc2576c443089e 0x141c328862f09c2) (w 0x1d1a586c3d9066a 0x197c1784b0f827e 0x1ec41ea800b000e 0xa241e982b90512))))) (q (q (q (q (w 0x18bc408465f83fe 0x2bd435785070ca2 0x2bd658580649023 0x341ea80fd04ee) (w 0x1afa588c65f0512 0x113c3fb831d02da 0x18cc27087c70886 0x1a6c2f985f90fd2)) (q (w 0x1c01285e308fa 0xab43d88a450016 0x2c4e14483d305c2 0xa341708b0d079d) (w 0x1372586cb130512 0x9416c83d504ee 0x2c4458682890892 0x250a58ac00d0cbe))) (q (q (w 0x2c2c01284430836 0x92585cb0d0452 0x2bb61ec82e115da 0x2bb458bc37b0015) (w 0x2c3458a86e31616 0xf4c006828d1626 0x2bb6588865f0512 0x77a585c6c70cf9)) (q (w 0xb5c57d4b0d82c2 0x47c08083cf06b6 0x2c1a57dcaed15ae 0x254c21085f90c8a) (w 0x144c57d4b078d2a 0x1d4c524871c95f7 0xc42524c13f0e9e 0x1a5444a4b1185aa)))) (q (q (q (w 0x215e42b86ba9627 0x2c0458ac1ff0571 0x1c3634afb95f6 0x1fe258cc3e70016) (w 0x1df43c787f988fa 0x1e6258dc7950ec6 0x19a58ec795130a 0x204258fc94f05ae)) (q (w 0x2c861ec828d05c2 0x137416c8a890cf9 0x2892590c2ad1642 0x2c2f1840708fa) (w 0xaea591c2af0f62 0xb845908b2315ea 0x2c7c1e782771602 0x2bec0068ad701fa))) (q (q (w 0x27bc3914aed95da 0x26143cd49ef8e6e 0x20b440585070f2e 0x124257ac62d0c56) (w 0x2bee1da83ad077e 0x2ad2590c21d1599 0xf3a591c00706e6 0x17ba592c7cb163e)) (q (w 0x183a593c60f101a 0x2ca62f783d9101a 0x2bc2582cb050f39 0xf3c1e889ed0202) (w 0x197c580851315e3 0x203640687c68cbf 0x7fc580865f0571 0x2ca60038b288cbf)))))))) (q (q (q (q (q (q (q (w 0x2cae2248443096d 0xf640128067164e 0x7fc289837b0016 0xa241e98ab5079e) (w 0xf4e32f800d051a 0xf3c236c46d09b9 0x197c1e88277164f 0x1742d4427795da)) (q (w 0x2cbe2898276965b 0x187c43b8a890a71 0x104418e850b0ca2 0x11d42ef8b290806) (w 0xdec55382790016 0xf6414689ed07aa 0x203213ccb011646 0x142e2f7806707b2))) (q (q (w 0x17bc285844914ed 0x34146827905ce 0x9dc0ff8b2315da 0x2cbc1e98b010cbe) (w 0x288c2fc85dc801b 0x9e63ca827788fa 0x178c23e88070d31 0x24c40058009000e)) (q (w 0x142e0a7806487a7 0x1d2232fc13f0ea9 0x11ec39f480d8c7e 0x48c3794aa78e7a) (w 0x2ca61f483ac95db 0x2bae2708aeb0c59 0x2c62597c7db1651 0x8bc0b04b198012)))) (q (q (q (w 0x8c411786c69663 0x11341764b3389ba 0x247e48f879a966b 0x2a59bc1b908e9) (w 0x77a59cc2af07da 0xbb20f9c1f703e6 0x56c56e4b3b8892 0x2cf6251800695bb)) (q (w 0x1ec44ed8b3f81fe 0x27b4176805107aa 0x235646a87d493b7 0x23542fc87f50f29) (w 0x11343fac2e10faa 0x178a46ac49b13b6 0x1ac4a749db95ba 0x3fa56ec3cf15e2))) (q (q (w 0xfbc1e94b41800e 0xa842ec43d387da 0xf3a2ecc7530e82 0x2b743714b4393da) (w 0x2d1e2268a48968b 0x1a62446c47d1119 0x1d3a5a4c73d0d9e 0x1a9e5a482a10d4e)) (q (w 0x1d3c3bc83e51355 0x6c0e685dd0d82 0x283428383c90842 0x18ac2fa85c31016) (w 0x254c270862d0c66 0x1a9c28343e59636 0x18b431585f51016 0x2d0456385d909c2))))) (q (q (q (q (w 0x292422083e507ce 0x1acc37f81210132 0xbb419a805107aa 0x2d1c1ec82e113da) (w 0xf965a288d5001a 0x18b42ecc5f50d4d 0x1a622eec81109c6 0x1d0423e869110d6)) (q (w 0x962353c7530f2a 0x1aca21bc4dd086e 0x402408c3d51206 0xa8439a486b8242) (w 0x292624a83e491ab 0xf52563c49308ad 0xca5a2c3cf10d6 0xec426e80c90832))) (q (q (w 0x1ea43ff874c968f 0x10fc170813f0ea6 0x1ffe52483e5158e 0xf5426c86790d65) (w 0x1134028835b1686 0xf961f287ff166a 0xf4a33cc29b0e61 0xb8414483cf0962)) (q (w 0xfbc08047ff88a6 0x292656e8ad7072e 0xf9422c83310ffe 0xcd42ee86a68fff) (w 0xf6437f8937086e 0x1441e783d509b2 0x114c17082f10512 0xdd61ba894e8bbb)))) (q (q (q (w 0x2b7456b886b072d 0xcc43ff85dd10d7 0x11661f2800d08b2 0x111c4a988990ee1) (w 0x177634a82e1004a 0xf4c3ffc4b108a1 0xb8456e8a490662 0x123c3b745dd8bba)) (q (w 0x111c40883ce9133 0xbc4012828900a2 0x18b42ec8af48513 0x1cfa178c6a709c2) (w 0xbc419a45d9891e 0x14437f8937086e 0x48419882ed08a2 0x2b7456b886b07b2))) (q (q (w 0x11642ee82e10512 0x1db2144c3e5001a 0x138431685f50d32 0xbc634a82e10ee2) (w 0x10a221bc375079d 0xd1c3d48703100e 0xb8422984a5027e 0x2d021a3c28907ca)) (q (w 0xf5402884a90242 0x129c4f682ed1686 0x3453f4429888e 0x1eb43c6445187ca) (w 0x17761168aca88b3 0x2bc4353c069096d 0x114437183cf06a6 0xf9414483470852)))))) (q (q (q (q (q (w 0x244a2801288a3 0x201e4038007063a 0x12ac1f784ad1262 0xa241a3842905c2) (w 0x164a408c45107ca 0x247a4a2c00914ee 0x1c4a2445d88ba 0x1aec38184fe923f)) (q (w 0x17d4416880b08ba 0xf64270862d0c56 0x10a42288811160a 0xa241f282e1068e) (w 0xd1e0fc84748513 0x27ba1f2c28f0e69 0x10a63a48737051e 0x6ca228c0f100a9))) (q (q (w 0x7ae137826d03d6 0x117638689410e41 0xf441ea83ed129d 0x197428584b69023) (w 0x239435d85928a17 0x25161a98a6e9283 0x1e72406c92d1019 0xa543a649ef95c2)) (q (w 0x26864d0875494df 0x95a53bc0590ea1 0x1c52565c2c90de6 0x258a56ec74f11a6) (w 0x136449b496382da 0x205431d493787aa 0x29e240ac40502b6 0x2bd63908ae18902)))) (q (q (q (w 0x113c3a3876b0ede 0x2d2614480250892 0x1c2439888e10e9d 0x12b400448e18e92) (w 0x1d14470874c9697 0xfbc1f68b3e91c3 0x131c4f6805107aa 0x219259fc4491676)) (q (w 0x20543954865880a 0x19943934b4d90ca 0x20d25a6cb4d0f1a 0x1ea43a687511102) (w 0xb841cb809d169a 0x22062278331167e 0x2d2259fc63b0e4d 0x2206144800d1102))) (q (q (w 0x1acc5a084ad1205 0x1441ea83ef07da 0x2d264f682ed1686 0x2d220a0c4810281) (w 0x10d426e48819102 0x27b41768051126e 0x10d614488810886 0x2b5c4a7806b0201)) (q (w 0x26cc38d4881968a 0x194434f49b38e7e 0x2d362278ae49693 0x10d414480250892) (w 0x1e6c0a0872e804b 0x61c12841418eaa 0x113c21a8ae4830f 0x18c48f4ae58512))))) (q (q (q (q (w 0xe5a5a7c06500ce 0x1a141e74b51968a 0x2b944f68b510772 0x1a161448025086a) (w 0x240a340c06d0d01 0x136435983f9092e 0x2d441dc83cf07aa 0x112459d89ed00a2)) (q (w 0xa2401284350d0a 0x94c37f83d48d0b 0x27b40288937001a 0x1cc414d894a8d67) (w 0x4fc53b871d0e06 0x13cc17086b30282 0x11144f682ed16a2 0x943428443087a))) (q (q (w 0x22012c4350512 0xa6c3a0414195f2 0x1c843f987348513 0x2afc2a444358ed6) (w 0x19c03188068d0b 0x17ba359c60f00ca 0x6fc1424703909a 0x240e4c2878c8fe7)) (q (w 0x12d24a5c29b0e75 0x274a572c06500ce 0x4c2d484e10902 0x2bbc13c49d38c1e) (w 0x178a577c2e112a6 0x22de3078013116e 0x276e30789db0b51 0x17ba57cc22f15c9)))) (q (q (q (w 0x281e00985e3140e 0x10540a081830011 0x12c40044141845e 0x10dc1f688b70307) (w 0xf6450348b785c2 0x22dc54e82e1164a 0x9456b80fb01fa 0x2a7417089da916f)) (q (w 0x10fc22089ed156a 0x274a45bc025116e 0x1c0c30749d38f96 0x281e11884dc93b7) (w 0xb844e983d913b6 0x22dc25280250822 0x2ad41ec89da93a7 0x274c22389ed1686))) (q (q (w 0x111e45b84a5004a 0x10fe21f8441158d 0x6fc00480fb0509 0x12a421f8447045e) (w 0x9400688b7094e 0x110614d873c887f 0xf441ad80f500a9 0xb841e94447879e)) (q (w 0x2c944e68ab500ca 0x2ad43078703004a 0x9459283d9139a 0x1c0e21f8aee87a7) (w 0xd0c57587df0f29 0xb845a183cf089a 0x1fd245bc703087e 0x9dc3cb47f5887e))))))) (q (q (q (q (q (q (w 0x14ec046851e93a7 0x1d7c47389eb1122 0x1b043c586870ef2 0x13fc506847d090e) (w 0x18ac41685c30bae 0xa2a046c62d0c66 0x22dc4e683d501ea 0x1fd459a8053004a)) (q (w 0x23427048e78e06 0x6ec00483e71636 0x1fd422688e704fa 0x8bc09a800d05c2) (w 0xf64381843f07a6 0x9445b89cd09b2 0x13940ad87fc811b 0xf4e30785d30b52))) (q (q (w 0xf4c20c86cb0011 0x1b2e3e587d703b2 0x9f459884c903bd 0x3417084530d96) (w 0x3ec1e78353087e 0x9450f81b907a2 0x201c3e34453811a 0x1b2e07d84c9895a)) (q (w 0x1b2c2858419169d 0x3ec3e587d703b2 0x194403450b8372 0x142c13e822f0c1e) (w 0x3ec0dc8453166a 0xf4450f835b06a6 0x3417087cb079e 0x114e046843f004a)))) (q (q (q (w 0x8c407e8a571645 0x49404d450b87de 0x1c0e11787f28d97 0x9d61ea827508e9) (w 0x276a3f9c23113b5 0x19425b47f5956a 0x1b2c59144b78462 0x6f402a810513b6)) (q (w 0xf6425b82850372 0x9d41e68703128a 0x9fc11883d28d97 0xf6417087f5079a) (w 0xf4e28583d28feb 0x9400682e10fea 0x1fd621f8453011a 0x164a3fec22f12ed))) (q (q (w 0x202c403c4950a06 0x19403384e30c56 0xd6c55a84d90c1e 0x1ff43fa88b7966a) (w 0xf640468025001a 0x11c414247f588a6 0x9d41e683d90fe6 0x11ca1e9c2e107a6)) (q (w 0x1882238c4db079a 0x16a412c815b1042 0x2ad430780350066 0xf4e1e984db08e2) (w 0x11ce27583cd0e05 0x114c239843f07a5 0x1fd40068025011a 0x114c23983d9116e))))) (q (q (q (q (w 0xf4e0068025011a 0xf3413f82310d65 0x94229847305c2 0x23421f83d3001a) (w 0x1fd655a86b28fe7 0x114c23982e10fe6 0xf4c0068025011a 0x142c35947f3887e)) (q (w 0x9d41ad84730d96 0x11c43fa427585c2 0x11cc1e987f304ea 0x9400682e108a6) (w 0x201a046c08d087e 0x1945a183d909b2 0x1fec2f9880b00ce 0x10f42e982e102b6))) (q (q (w 0x27b455a844b0b52 0x9d604680250892 0xf4e00680250ffa 0xf3413f8231169d) (w 0x114e2cc8474887f 0x10fc2cccab5169d 0xf4c00680250ffa 0x113c5968a96887f)) (q (w 0xf344f6827f10ba 0x9ee13d84748d67 0x114c26d846f04f9 0x174c00986b307aa) (w 0x23421f84a50a16 0xf4c00680250ffa 0x10fe59589ec87a7 0x34c01083970c45)))) (q (q (q (w 0x145408a84ed09de 0x9f411483b5087e 0x19c01b80f50372 0xcc0328063003e) (w 0x1f2c1e783d1143e 0x9400687fd07a6 0x12dc26e4115811a 0xdcc23889ed0886)) (q (w 0x340128473011a 0x3401284730b32 0x174c432801287a7 0xb841e984a50a16) (w 0x34012847304ea 0xf3c3eb846c84eb 0x456012811504ea 0x16a44a1852f0c41))) (q (q (w 0x106c2f185ef0ba6 0x9d621e844b156a 0x9f41e9c14d09b9 0x27341ec8275045e) (w 0x114e30988cc887f 0x22236c9cd0b31 0x8bc13e81bb06f6 0x273426c843f08da)) (q (w 0x177c3fc85d2887f 0x1a6a237c449087a 0x11bc009847b13f6 0x11d62f1846f8c4a) (w 0x11d411786e70011 0x136421f83ed07d2 0x10fe17089cd156a 0x2c94223822f0369)))))) (q (q (q (q (q (w 0x234012800d087e 0x9d4236400d822a 0x11ba0dac9cd07b2 0xb842f181b507d2) (w 0x2cea0dac9cd156a 0x27341ea80f51316 0x454012808d001a 0x10fe290864e84eb)) (q (w 0xb8413a89d30a06 0x9cc0da8ae707b2 0x3408a89cd07aa 0x2c2213ac025011a) (w 0x9d41f680090946 0x136404681b515ce 0x4544e683d504e6 0x2c1a0dac025001a))) (q (q (w 0x1f5c1ad8ae71676 0x340da83cf164a 0x23401282e1022a 0x25141a3800a801b) (w 0x213413c402589b2 0x941ec82e1066a 0x23600682d705b2 0xb5c26c849f162d)) (q (w 0x1a62046c08d001a 0x140c40d8795140a 0xb8404686950c96 0xb5c16c802507b2) (w 0x128c005408d801a 0x23426c83ed022b 0x1ffa0dac00d05ae 0x2c0da82f105ce)))) (q (q (q (w 0x9426c808d07da 0x23600682d705b2 0xf3a0dac15b0e41 0x23600682d7011a) (w 0x9ce4e98adb11f5 0x4561f683ef0229 0x112c1ec82e104e6 0x23416c8025087a)) (q (w 0x1ca2139c00d05ae 0x9d649f869913a2 0x190a178c6950ca2 0xb8434a84ff04ea) (w 0x9d42228b0684eb 0xb64012808d05c2 0x23600682d704e6 0x9ce1f383eb0015))) (q (q (w 0x3416b808d079d 0x11f444e88a2801b 0x1c84516876c811b 0xdc01983b284eb) (w 0xd6e1c18756866b 0xf5a1d9c2951341 0x1e52223c00b01f6 0xa2a236c78f0a4a)) (q (w 0x149c2bd446f83b2 0xd3e1a7800a88eb 0x11ee00586f314f5 0x2a5a25bc3210769) (w 0x1c3e3450b8452 0x3d41a480548a43 0xb7a292c3d1079e 0xaa4004452f8602))))) (q (q (q (q (w 0x55c3fb457b8556 0xac4522831d0f8e 0x1f2a0abc28d055e 0xd5c55a45999646) (w 0xabc00381568b53 0x1e720abc2b1055a 0x172415142898512 0x172610e826a8547)) (q (w 0x90617d824112e1 0xcb61da832d075d 0x10b2002c0050a81 0x2fc019440f881e) (w 0x434045816e817f 0x15061118ae91186 0x192e3c989b70979 0x1a660648301006d))) (q (q (w 0x1a6e305881d079d 0x193c359c82d1145 0xb32373c5030d97 0x23e4006436986d2) (w 0xb421847c785c2 0x5ac42f4431805e 0xf841f1854882d7 0x101421888690faf)) (q (w 0x56431987cf02d6 0x18c23f9c62d0bea 0x7b40ca4631882e 0x10b20cac50503ce) (w 0x1c3fb436786ce 0x14c44f287f28feb 0x1f5a3f9c4e10c66 0x202c3fbc193157e)))) (q (q (q (w 0x18cc315882d0f9e 0x199c27087f98c5a 0x1fce3f986d50d42 0x1bc4509829d0fad) (w 0x64c31786830d7a 0x1fcc270862d105a 0x1fee0c985488fe7 0x14ba3f9c7f31099)) (q (w 0x64a297c41706aa 0xbfc21647a58f4a 0x201e2c48a128fff 0x20763a082891212) (w 0xa141f581bd000d 0x3f411887cb1062 0xcb40658ad49043 0xf644f7881d10bb))) (q (q (w 0x230e24c8520916f 0x217642e83eb07ce 0x125c24c8ad30a41 0x4942398a6691cf) (w 0x1a0424b83f9024e 0x1d4c114885d11ce 0x56c45b8995103a 0x11ce22b87f30e5a)) (q (w 0x20763c789fb1201 0x2176396879508fa 0x217245bc6e70f29 0x1cb2239c7f308e6) (w 0x1fcc2398477103a 0x1fce24c800888e7 0x8bc0a781671541 0x111a0a7c41902be)))))))))) (q (q (q (q (w 0x20761aa84970932 0x18ac3e7880b0d09 0xf841f184e10c66 0x1f2c01380150062) (w 0xf6450f81c5103a 0xf6450f81b9029e 0x3ec1a987f2829f 0x1f2c1e883cf0ba6)) (q (w 0xf6440e8473029e 0x13ae1a684ea829f 0x1384316882d1501 0x57c0db81de90bb) (w 0x18c07f83d0836f 0x202c496874683bf 0x23e60a784e10c56 0x13c0ef8287036d))) (q (q (w 0xe6a0efc4b90422 0x11cc1e881df0126 0xf640a788f9001a 0xd5448382de829f) (w 0x125c3f941df882e 0x1b9433b87f88fe7 0x23e6270876b0d62 0xf3c1a685b10735)) (q (w 0x341ec88f907a2 0x1e2a0a7c85d029e 0x1bd436086870fee 0x1f3c316882d0d66) (w 0x1384315880b0c66 0x26ac282414f829e 0xf6447347f787c2 0x3b441f864e90bb)))) (q (w 0xf641e889ab0fee 0x87437e86c90d1e 0x2b4241fc3e10ea6 0x71441f48e78146) (w 0x15407888c2907f 0xf441e7834d06a6 0x53c1ec885d107e 0x7a60f48224907f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25994967578487031353884676),(3,113261375897747),(4,113261375938718),(5,113262785314974),(6,129758010237125),(9,1080970574069645424),(10,106663500726277),(14,23891640325),(15,106663500726409),(16,85772108734610),(17,1400997),(18,8707921672962852864195),(19,106663500726279),(24,106663500726289),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,213310087954441),(32,11275534473),(33,13423018121),(34,13423149193),(35,224853080801284),(36,1148550406735061138),(37,1616822506151526422),(38,96718197838023220900528132),(42,13691617436),(44,11275329595),(45,14942214005766452543494),(46,62129319632937),(47,12618036865013010325529),(48,64640648134167927449946593265103011846),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,16107577515),(56,125731753619659495500464153),(61,11807285363036437938208),(62,4706091024657542326584349174341795),(63,170428262178838),(64,15167971491),(65,7010591510958326489251),(70,876585),(80,151734215417874),(84,131955422773452),(85,14228349077),(86,116558702772373),(88,89620667891861),(93,10256777031044749778965),(94,10256777044239291965458),(95,873798943896707223),(97,7010591510957521100953),(102,819742003801809042),(103,963857191877664914),(104,1004420376862851223),(105,534854781291855223646099546248),(107,210560637919257),(109,117111478493332),(128,102265185853589),(133,28253241364),(136,1477228511835529224),(138,1148550411097694403),(141,1080970574069645421),(150,209465488687166),(153,10805821596),(155,20669849635),(158,21475221543),(159,17047027771),(160,8523323606392395554974),(161,8560095491302897246344),(162,1148531167496429731),(163,41376886793488085464959554867162308762),(164,1148544913002389655),(167,5152346130433387686767027561635935),(169,26105569303),(171,77078171621434346637320360),(172,195719982325801),(176,11275640994),(177,11544076450),(178,11544101029),(180,1396185707164540963),(181,196819493969961),(183,2089281327771555914135819929124868),(184,8338914723447854104771),(185,10846928735012546469922),(186,233653805088848),(187,105010944639017),(192,855785096552505507),(193,1148544912398246046),(194,1040435979809480854),(195,8523251547150365376687),(196,72846340961481333518287016),(197,1035923583082487970),(198,1035927981531652258),(200,210564999995433),(201,3113005),(202,14094645607625941917732),(203,162730472685576),(204,209460656390166),(206,886441843404343959966637113382),(215,819548647207832387062027304964),(218,14228455461),(219,71335294173751263377039523),(227,1342130966160039973),(228,14020939660391073857581),(229,1441321209710395437),(231,119860593279134),(232,1513271052884099144),(233,579423343010606505986220114079),(239,108207531811620038246195298),(244,1342131516721168423),(245,777516413555755586005349187610),(247,873800593164091450),(249,8707723493685574607012),(253,69520023853916902279889046),(261,1148520721666203814),(265,97318457409704),(266,131953275027628),(267,131953275027624),(274,876586),(281,124257901691062),(288,108211478892374323743940663),(291,959374483239665810),(306,13135135749249117732932),(313,1004423127856865454),(314,128657088905329),(315,15435915332),(316,1117021365884354628),(317,71335294344902343807885467),(323,1548474),(324,1144050657008746559),(337,100043297397420695943774214),(338,210015244214303),(339,10000105522),(350,31133049957880832020783129),(356,113261375971486),(357,1540282755446251587),(358,181424653688901),(361,1396185707433091094),(366,1035952722691031239),(370,178125716103234),(374,112163609419970),(375,1035941177416278210),(376,1725010614383083588),(378,1540278906216013846),(379,2892057),(380,4685936919366223913033),(387,113262516822174),(392,963883583378350274),(393,1035945575865450695),(394,1035952723227951303),(395,117658147291287),(398,1035941175671111782),(399,118478235595455469220659206),(400,126457461932231),(404,1049460773398061253),(406,1049460773398061206),(410,8191327264457073377426),(412,25636626463),(413,75264155603631956639121576),(419,1062978719843958959),(423,986399931912011934),(424,8670987641972017627331),(429,116561655242833),(435,1612345298024800335),(436,181425794539589),(438,131956295295185),(439,9445818463007429746864),(442,15705137349),(450,140203236319390),(452,114912791199944),(453,1035941177416278213),(456,1801487135518769170),(458,118761551593493),(463,127008827916394),(464,1860043277261791302),(465,1540282755445907475),(466,31133455808773400576704534),(473,1144016572147818555),(477,999917329071923353),(484,66527030706212),(485,8855473093253559672903),(489,11946778787),(498,116560446873659),(509,202317723697247),(510,8120950846),(511,10403119253),(519,196819494158403),(532,93700237486280254487330902),(536,196819494387719),(537,195720653922345),(538,1035944474742947967),(539,128657760411845),(543,25704661226),(544,1053942376886517823),(547,67103463590368790980288686),(552,986400480124199067),(553,228706002763849),(556,208923317289062),(558,1441268440266637425),(559,19864559623),(566,13208985778141923311686),(567,12684927132),(568,71032767728592055201939643),(569,628948502250169395357303505023),(570,11031450212346624000004),(573,69521425950597087592038558),(575,23891632173),(580,132507057873052),(581,1004406083547447455),(582,16108069098),(583,1040497),(584,100065961246871),(603,8486502191234794717334),(604,129207516225731),(609,1657386792527724585),(611,1148550411768807614),(612,42374172997508150798389002473212887108),(620,14698496159),(629,8707921669113622519971),(645,106665178718262),(652,9187478468235586347160),(655,14351864145614343290884),(656,1117005968963780728),(657,14499438098204019703812),(658,999919526887252140),(659,14647012050793696116740),(660,19948530510336330769154052),(661,220455034290180),(662,199019188805706),(663,8670956121172873871555),(664,3481897),(665,2302073),(666,3547457),(667,227055728476210),(668,963883581633183830),(669,213308208709636),(670,167678476156932),(671,217706255220740),(672,427446162526816703371887788096476451831812),(673,222654057545732),(674,486442641329258546),(675,14351918195407746891782),(676,23575750781114927538028548),(677,2555776747748960717202868393869318),(678,231453774987314),(680,3252501),(682,3186967),(686,3449113),(687,25636626511),(688,3547417),(689,3186971),(690,135122833838874642),(693,8485961683952426385438),(694,16624574878776999966588936),(696,3449129),(697,8523817015),(699,3547433),(700,3186987),(701,927846539149631651),(702,262457192598933338478252089362),(707,1121523864993988761),(708,3449141),(711,117111142965400),(712,2547993),(713,1144027566728003710),(714,3449143),(715,2941239),(716,986391134409572499),(717,3547447),(718,3383611),(719,3416379),(721,1715905546848452634),(722,2089303612203088261587729672962052),(723,1157564758922961065),(724,70730241049213777948926099),(728,112161730027669),(730,25703202848),(731,229254751731762),(732,3514711),(734,2656641931275300634628),(735,11437553330685045260313),(736,3449161),(737,3481929),(738,3514697),(740,172627486793770),(741,999917329072120009),(742,3318091),(745,1035934577795940454),(746,927837191354384408),(747,3383639),(748,131953610186806),(749,3449175),(750,106664910282911),(751,900826588974825544),(753,1053948976305422442),(757,508958439838654489),(758,3514721),(759,1144020968852832382),(762,3416421),(763,231460418977890),(764,3481957),(766,197369921372240),(768,968378385838825619),(769,29058646041),(772,3383659),(773,3416427),(774,3481963),(775,1116999371088609400),(779,3481969),(780,210562785607712),(783,3449191),(784,873798394140835894),(785,116561252991122),(786,963876983758012502),(787,20871364656),(788,508963386701570089),(791,3449209),(792,1058466322244468931),(796,1441214007125401641),(797,20670013481),(799,25636626519),(800,1121523314298650777),(805,13577884630817082015850),(806,925744),(812,140202094731350),(813,8670956121723435049160),(814,13825794206),(815,139650460352638),(816,7248166932),(818,7583785001),(820,8855401018066731712562),(822,981884784526155799),(824,1004420374849577106),(826,15772180658),(828,837769594772381754),(830,9371950409822120460434),(832,139652943757487),(834,63477898215835742925400477146015645700),(836,108208232837426736717086790),(838,12101573059248231096345),(840,1720444882952609847),(842,16108044397),(843,574474002033287802400930152614),(844,7933005284633897877655),(845,229263074353259),(847,1720477324451766366),(849,208924256845950),(851,1144046262184165535),(853,70125667485961969869537416),(855,1603421121025130564),(857,3416171),(859,139653681234029),(861,210015244501051),(863,196819762864166),(865,111230030598389572188110872),(867,972895730032459922),(869,3137643),(871,128655075156022),(873,1080992568866095295),(875,12684984469),(877,7010591510958326538409),(879,999917878961758361),(881,122060489261253),(883,8523702366),(885,195720318345284),(887,23623090193),(889,113261375897751),(891,175925820317721),(893,1153061707239186583),(895,102265051635863),(897,1058450378587398298),(975,8560329690579088072873),(976,972895730301067417),(977,1387208752063012918),(978,2924589),(979,14462598659850004201478),(980,102265856147493),(981,1121523315708190921),(982,3113073),(983,210015244214327),(984,140202431078602),(985,140203504918735),(986,4169450606049540890697),(987,66527366266918),(988,66527366496294),(989,3383607),(990,3088695),(991,120410080477333),(992,19948899490252151832231940),(993,1062978719374139562),(994,216056987779076),(995,1603409575146987618),(996,11437373172956055093273),(997,122060489056403),(998,8855473085561676562490),(999,3481959),(1000,2089303614319446410256819423412228),(1001,8120582164),(1002,1603410125640761412),(1003,38386899861328254300372996),(1004,25636626479),(1005,13356228766),(1006,3121515),(1007,876618),(1008,24294285386),(1009,1153058407294771353),(1010,1121518367436087446),(1011,195720318345252),(1012,3383655),(1013,3800470670434248237076),(1014,20670013476),(1015,8120655913),(1016,20669939717),(1017,132506923065502),(1018,927837192025522216),(1019,945824576913950405072387096580),(1020,113945944435596511437438980),(1021,114850830762647346894389252),(1022,1058450378654703779),(1023,1612345298024849487),(1024,1612345298024783945),(1025,1148538315932745878),(1026,66528037666896),(1027,20737679422),(1028,66527366496326),(1029,3383679),(1030,210021083725951),(1031,1153058408100200601),(1032,1148546562538381466),(1033,2924853),(1034,56629412716585),(1035,118761684787223),(1036,8120623109),(1037,3137657),(1038,8892389111500925067451),(1039,1022439721631121555),(1040,8670956121172135600275),(1041,986406529182982294),(1042,125736255201705019729961010),(1043,2548021),(1044,1153058408234655928),(1045,1121523864994226360),(1046,3416445),(1047,3121529),(1048,1058466323385409690),(1049,15772041379),(1050,195720653889572),(1051,15772082339),(1052,170428463505446),(1053,170432825581606),(1054,2523141),(1055,5152346130433461487260174769971295),(1056,1720444882482847799),(1057,3448953),(1058,2629753),(1059,2629943),(1060,1153058409979510985),(1061,3514649),(1062,8523817054),(1063,3416373),(1064,2629941),(1065,1153058409979633880),(1066,8523710523),(1067,69825297080345),(1068,3137889),(1069,210015244443710),(1071,24025817126),(1072,196819494158374),(1073,24025817158),(1074,7584145476),(1075,25568886804),(1076,23891599365),(1077,70730757616601235317104826),(1078,8080529691030267969683),(1079,153933305774088),(1080,1585336893124976672),(1081,23892639749),(1082,1585329197550215200),(1083,1612345298024849481),(1084,1612347497383649353),(1085,140203235983365),(1086,59380540686404),(1087,210015244501047),(1088,1053962722549907605),(1089,210015244443703),(1090,25636626487),(1091,1144051209113419862),(1092,1477290084553793604),(1093,70126220762173494508462216),(1094,58830449238057),(1095,991345),(1096,12618036868861838114889),(1097,3088492),(1098,991340),(1099,227057674674255),(1100,16107864191),(1101,196823789396066),(1102,25569361961),(1103,153933305790472),(1104,21475344409),(1105,3113067),(1106,170428463505430),(1107,170430141227039),(1108,11437373169107428753433),(1109,175924880646176),(1110,12617964804669589348377),(1111,170427993604118),(1112,21475229721),(1113,571994493996662073095202496662),(1114,824256599484973119),(1115,1117021358972141662),(1116,571991241227911206),(1117,36574175286758807074635780),(1118,884777),(1119,13208332681418425950249),(1120,14295400517),(1122,11437373171306787651609),(1123,117571246064808974679588868),(1124,139654084378682),(1125,1657386792527667248),(1126,202317723697225),(1127,24696987693),(1128,963877533245440151),(1129,175930383753241),(1130,954863185084014651),(1131,34155032316881648364863492),(1132,8634076146023695745218),(1133,14698537114),(1134,9187302805307043135638),(1135,7932955736241568268435),(1136,4746653364357473038911851515854906),(1137,202317723697193),(1138,927843789497942074),(1139,7933059316282608001171),(1140,1333127614860410888),(1141,15168102547),(1142,572013783833624614),(1143,3615985224646304251954),(1144,128658297348243),(1145,819742003801809045),(1146,3137847),(1147,1612345298024587305),(1149,28186763358),(1150,9187564043225441697945),(1151,8670992136225057816730),(1152,195720318345257),(1153,1711499815232036966),(1154,118761550553109),(1156,20669980708),(1157,12617996332615760011289),(1158,3088491),(1159,1144051210657792216),(1160,3121505),(1161,25568886820),(1162,14899962063),(1163,991339),(1164,1144046254264148023),(1165,2892119),(1166,20670750770),(1167,9372026966617739346078),(1168,4464621005034888495108),(1169,130306423758996),(1170,13135054675108634132578),(1171,3800470683630535589958),(1172,421967250557172199599835663569578553819140),(1173,196819494297673),(1174,25636626491),(1175,12101573075742046625860),(1176,9408956492909703970936),(1177,14294753301),(1178,12684927138),(1179,986399381552259228),(1180,69825297047593),(1181,24696987728),(1182,9187523502580377649304),(1183,3449189),(1184,115461787647030320134602846),(1185,15168135351),(1186,15772377295),(1187,1053948976305422457),(1188,9408681751339450286230),(1189,1035927978377003071),(1190,981904030073552968),(1191,128656686538949),(1192,23958274084),(1193,15705358435),(1194,70126220951341722899071142),(1195,59380540522537),(1196,1153061706769293471),(1197,59380540563497),(1198,136903627808916),(1199,12483739699),(1200,1153061707239055519),(1201,1396172513293557801),(1202,202317723689033),(1203,1148554810352271576),(1204,1144036913717919918),(1205,1121514519010992287),(1206,8523251547150365376681),(1207,7584186409),(1209,6789163017631221293095),(1210,972895730502492310),(1212,8523817047),(1213,3137644),(1214,34155142983842989260980228),(1215,12617996332614753345561),(1216,7584186448),(1217,3468379737511575207961),(1218,25502294123),(1219,21475319839),(1220,129207516225743),(1221,13758865564),(1222,8523251548799699968169),(1223,8375794705192021311634),(1224,1396149973305188390),(1225,139652608213087),(1227,15436775523),(1228,38387010757986372278476850),(1229,25234964698),(1230,229254751731771),(1231,218254668898322),(1232,1144016572148334655),(1233,69822948122649),(1234,1153058408100192409),(1235,1153058409979633848),(1236,1022421581367271574),(1237,314460346356524564949032288260),(1238,1148554810352115913),(1239,999919528095285400),(1240,1121523865061089449),(1241,11806997171151514878006),(1242,69824827342873),(1244,7932955736791659724953),(1245,999917878961954969),(1246,15385557452097843511332),(1247,1261048030589820950),(1248,15385557452097843511337),(1249,1121513418693992617),(1250,1153058409375523029),(1251,1121514519010205719),(1252,115158154280077014451281970),(1253,20871340073),(1254,128657827389637),(1255,900812292034797608),(1258,12101424440460393652249),(1259,20669980692),(1260,1121518367436087494),(1262,21542354964),(1263,75264192528649149941842056),(1264,1153058409308414153),(1265,11585555197807559139378),(1266,19864559633),(1267,8523595835),(1268,1121518367435841689),(1269,1540282755446284355),(1270,13624737989),(1271,1144050659156230239),(1272,762591013652718348898370895876),(1273,136901614297225),(1274,9187478464378637303832),(1275,107212853936277),(1276,151734953639957),(1278,1747605570212462596),(1279,1121528813870317752),(1280,13209409044479757443145),(1281,24696987665),(1283,15168135315),(1284,1896072074280755273),(1285,231454781825065),(1287,1603400228894769250),(1288,69521462848593782441025686),(1289,28186763326),(1290,22065442025292237247660036),(1291,127242135901217813786836996),(1292,20669734931),(1293,9187518980837935972488),(1294,1396146124410445846),(1295,1058467972921122988),(1296,9187546020030839234732),(1297,3473516),(1298,7248560196),(1299,20670341156),(1300,28253716516),(1301,3023205),(1302,7584178217),(1303,3416177),(1304,28253716521),(1305,855786745484386458),(1306,9371630605862884007959),(1307,12617964803020321906713),(1308,1035945575865442501),(1309,14497259541),(1310,1121515067961442473),(1311,3440748),(1312,8523224525002509721750),(1313,1153058408301404313),(1314,927841590474686518),(1315,1004406083547381919),(1316,631420150793160541433870459066),(1317,208922914390088),(1318,72544109294885952004866184),(1319,4868347821979383043433439932842078),(1320,1585314902892421152),(1321,1121523315305283753),(1322,175925820317728),(1324,139650796011678),(1325,1612345298024915023),(1326,8670825501388973662362),(1327,141304358961387),(1328,1148554259925287102),(1329,202317723410473),(1330,1148554810352263384),(1332,21476401177),(1333,3121473),(1334,126455112851618),(1335,1035930177400258623),(1336,314460346356466018153876471812),(1337,8560118005452407636007),(1338,195717969240100),(1339,1080966176425631856),(1340,59380540596265),(1342,569518614692926630583441023126),(1343,1148554260529266878),(1345,10330568524683647590420),(1346,5192928272639405108857964843958418),(1347,1148524568480202803),(1348,9187446939738250166418),(1349,130307363242181),(1350,103914050592914),(1351,20670423139),(1352,28253388836),(1353,136903627808964),(1354,122060488827027),(1356,9408879927315576184991),(1357,29058646064),(1358,15503679651),(1359,1153058409979240617),(1361,574473699433001613256558190728),(1362,1603450796698271764),(1363,1080992565644075062),(1364,27717001310),(1365,27717001303),(1366,17114554575),(1367,1040449724778561682),(1368,1396163717401862169),(1369,124808261599429),(1370,120410080764051),(1371,24093122647),(1372,226505704210464),(1373,8560329705973794521246),(1374,7248166948),(1375,1720571878760570927),(1376,9408668240539762811033),(1377,8523301092793580413097),(1378,1148531167764930743),(1380,14020966815028738326553),(1381,7600914343464887763102),(1382,486422848576307226),(1383,69823399110542519071654035),(1385,122060489056415),(1387,128657558904986),(1388,13577884630817082622006),(1390,11806970151751700701290),(1391,1441278334797135934),(1392,62129319665705),(1393,11806952127454969118782),(1394,9372026982010902036626),(1395,15503605923),(1396,172627486793754),(1398,113262516879511),(1400,70428120333326306072019102),(1401,206725233705086),(1402,954855487563423803),(1403,1148531167496462499),(1404,76775645036633311162032274),(1405,9187478466035421986971),(1406,1144051210657661112),(1407,122060489089183),(1408,14698406047),(1409,9371999958213309300862),(1410,139654621692024),(1413,9371950410921632088210),(1414,71333560125763489681965218),(1415,139652205330600),(1416,963883583378350277),(1417,16108044409),(1418,139650796044446),(1420,67405695090315592111341726),(1422,1711504213950677112),(1423,1053953926456688786),(1424,59377789132826),(1425,8228234248008869593235),(1426,8634076146023091626146),(1427,129207516225714),(1428,1148538315999994054),(1431,9408825884671951233182),(1433,1017932277471527099),(1435,8707921672961711890605),(1436,77077249234685017944711326),(1438,1148550409956343955),(1439,1387235140342431803),(1440,7600896323567142273179),(1441,122060489162949),(1442,120410080755861),(1443,71032361864182091096711346),(1444,1891614110291845214),(1445,1148547111421501598),(1446,9372067517708700819642),(1448,986407079945781434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2227489,get4 s2227489 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2227489 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7a23d2c7a508fd 0x7b4089805b0afe 0x11b435f850506d6 0x9a435985ff0c9e) (w 0x1e943c786fd0d92 0xa8c1a2405b8f2a 0x11b4230850506d6 0x18f430f860d1016)) (q (w 0x13fc17186430c8a 0x11f402d875304f2 0x1d8c202883f0f2a 0x53c36486fd0f1e) (w 0x26aa02dc473089a 0x16c42641138326 0x7a60bd82c8829f 0xc920f6c2fb1215))) (q (q (w 0x1e403986e905f6 0xa8e02d850280e7 0xb8e38180fb0fe5 0x1264290812715a5) (w 0x183a1b5c14f092e 0x77c1b5882105c6 0x194430f893f0f8e 0x53c3c784050546)) (q (w 0x77c500877c83bf 0xa8c32885db0c3e 0x11343b1805b0f1e 0x44a0efc14f08e6) (w 0x8ac0414113905a 0x15c00181b28107 0x153404780ef0722 0x159c10e8ae90b92)))) (q (q (q (w 0x64c2a1852b0afe 0x193c416859f0226 0x116c1ce86bb0ca2 0xbe437e86c90d1e) (w 0x1d8c02d878f080a 0x77c3a98473089a 0x28243284003829e 0x1d4c001877d0d76)) (q (w 0x53c3c7876303be 0xe02d8473089a 0x22da089c6e70ebd 0xe02d8003029e) (w 0xb1a02dc3dd0eb1 0x281a0a7c07500ee 0x2b5c1cd41b391e2 0xa8e10e853683bf))) (q (q (w 0x24220fbc1f704fd 0x1e72171c4251026 0x1fca1b5c0031086 0x8bc3fe8283023e) (w 0x1f2c25c85ef037e 0xdac32186a2837f 0x6fe00181bf0006 0x9be137829301dd)) (q (w 0x4113813904d6 0x2b244fc81ea844f 0x160c3f7821d0fa6 0x14fc3e285790aa2) (w 0x121c1e880ed0a76 0x6fc3aa84ff1146 0xc3ce86930e02 0xdac32185af0b42))))) (q (q (q (q (w 0xa4e56987f2837f 0x1e5c40e87cb0bde 0x190c0df82871146 0x7420dfc00306d6) (w 0x10043e285d106ce 0xe5411e41d18262 0x74438c83c302b6 0x1f3c3e381590ee6)) (q (w 0x18b431985f5109e 0x12ec1b584e30bd2 0x10143ce86930e02 0x1cbc0df83d90f22) (w 0x74622b83190006 0xf9c1f584990b25 0x1f021b3c8a30f2e 0x22444f58137071e))) (q (q (w 0x64c1b3877f033a 0x20b436686930e02 0x175c31987cf109e 0x18b43c884050c56) (w 0x11343b2879d09c2 0xc0df83d903a2 0x4de247877a8007 0x138c31587f91551)) (q (w 0x123c37c868b0d8a 0x18cc30b83fa833b 0x1e3442684e10902 0x6760018b05033a) (w 0x1e6c24088951609 0xe0ce8003037f 0x67607e823111cd 0x74649688850e61)))) (q (q (q (w 0x2b5a1b3c3c30725 0xffc1cb436b87fe 0xe5c1b583928723 0xfee5a2839a872b) (w 0x185c42f81e5097d 0x30401941e58f9e 0x2c0038622884b 0x2bfa22bc2b115ee)) (q (w 0x2c311446d87de 0x105c1aa802488e7 0x123e080839a804b 0x12fe0aa838f0a3d) (w 0xa28fc0a50735 0xcb425b4537892a 0x40408f84c6896f 0x1db22a8c3d10736))) (q (q (w 0x168627f858388fa 0x12fa2e8c1311505 0x22443f6853b13d6 0x1b04343874f0ef2) (w 0x292c23e84870f16 0x213c2eb85ed0dde 0x18b431586351126 0x1acc3a744bf89c2)) (q (w 0x13fc20f87ec8bdf 0x213c2fa82650bde 0x12fc22684e50c5a 0x12dc1eb441f92a6) (w 0x12de1f48123023e 0x12dc59783b708f5 0xfa425084c70946 0xf3c4f68550897f)))))) (q (q (q (q (q (w 0x15441988a488bdf 0xcc600185370bde 0x1384316882d083d 0xf6400184bf0a6e) (w 0x20b42d043318662 0x1546270862d083f 0x11ea198c5370662 0x128426384a3096e)) (q (w 0x24ac2ef45ef87d2 0x24003800b0a72 0x2bb231ac4a3063a 0xcb425084c70946) (w 0x56416585bc8d67 0x1a1c394877904ca 0x17d44a9878b0dea 0x24ac3bc4159922e))) (q (q (w 0x18cc3e7878b0ebe 0x138429b890d09c2 0x16f600184bf04cb 0x55e2508157098d) (w 0x16f422680030662 0x1afc1ec81588d7f 0x18b431585d70632 0x16f422684bf09ca)) (q (w 0x17ba0acc5370006 0x99425fc3e90d66 0x55c00142658006 0x55e1988265089a) (w 0x2c8c132c00908e5 0x55c1f783ed0946 0x55e001833102b2 0x1ce37880730dc1)))) (q (q (q (w 0x55c00184950f29 0x113443c876282b3 0x128429043318efa 0x11ce15a82b3089b) (w 0x1d044b183310e59 0x187c2ca875308e6 0x11ce25189308663 0x190c25f8331098e)) (q (w 0x1e3c00181591146 0xf7c0b7415982ae 0x88c4ab4331871e 0xabc158844c8a6f) (w 0x131c0ab800302b2 0x55c00184730006 0x56624783d082af 0xf441cd811f0201))) (q (q (w 0x11362518aca8203 0x22fa239c7cb00c5 0xbec247c9630b2e 0x16f60ab851c898f) (w 0x46a2f7caf102b1 0x188a08dc0070012 0x13fa359c0070012 0x48c07446bf8236)) (q (w 0x245437946e78232 0x1fbe0ff84b7065a 0x16f428a8aff0bdd 0xad435945ef8006) (w 0x1b9445d46b3958a 0x21a43b787470e6a 0x1acc316876b0bea 0x1384316841f0956))))) (q (q (q (q (w 0x145414681ff0bde 0x16f62de81570006 0x11822f7c7ef0a29 0xad453f4461881a) (w 0x1ac03484b28fdf 0x78c084857c8fe7 0x1452084c2bf0582 0x4c438a41e38da6)) (q (w 0x1cfc4b1872a8afb 0x1ff6101864c8ff3 0x71c167808f08e9 0x9b4135854d0272) (w 0x1a3c3a08223051e 0xa3c2d144758d92 0x173a2d1c22309fe 0x11841b282cd008e))) (q (q (w 0x81c30b860d097a 0x13fc326864504f2 0x11e43c786fd0d1e 0x1fbc23a40478f2a) (w 0x24fc2ce88350842 0x13fc321863d0ffa 0x55c3a987990902 0x148422d878f080a)) (q (w 0x16f400184ad0956 0xd963f485aa859b 0x55c3cc82cd008d 0x245436940478b7a) (w 0xb363e8886082af 0x1c820abc1570a29 0x1d1c3ab8735098e 0x1acc3b3876b12a6)))) (q (q (q (w 0x128425f844b0892 0x11c28b84a30a2a 0x131e3ee84fe88eb 0x11d22dec7df0f15) (w 0x1454262800d0202 0xf3a23ac0470a2e 0x173e1d684c58642 0x332369c8d50e8d)) (q (w 0x11f442a47d1801e 0x11d43a3876d0ee6 0x21f41708a928fbb 0x4fc3a747e988fa) (w 0x276417987e90fdf 0x204e55b88768fd3 0x16c089481d8e92 0x11f442a881c80b7))) (q (q (w 0x1f744a987e900b6 0x11c224844b08ea 0x11c22584750fde 0x44e26289d880b7) (w 0x11c225805b0cbd 0x22343c5405b88ea 0x254c02d874d0e4e 0x190a02dc0470896)) (q (w 0x112c5874475942e 0x1316023805b092a 0x9223eec9bd0bfd 0xf7442b47e991ea) (w 0x20fe00683928fdf 0x101409f881d0e89 0x1314089844b0892 0x16c02384950892))))))) (q (q (q (q (q (q (w 0x11c24a844b0cbe 0x201c59f44c580b6 0x1e44225874d14de 0x131402d8495008e) (w 0x54401c897280b7 0x20d419288611196 0x24fc2e0861f0c2e 0xbec27f86430c8a)) (q (w 0x1dbc3ab83830902 0x201e44c8772898b 0x12dc25581ff08f5 0x173c276851502ae) (w 0x173c2768156896f 0x1034247481d808e 0x1e4c39583cb0e7e 0x1a9a247c7510ef6))) (q (q (w 0x29dc3cd46a780d6 0x217602d88069087 0xf441e7832115f5 0x1316262876690ef) (w 0x1d1a442c45504ba 0x113c446c76f15ea 0xad423d4885910a 0x13b428a84ad0956)) (q (w 0x13b6023881d0b9e 0xcd427782b30301 0xc1418086fb0de6 0xef406480cb075a) (w 0x221402384ed065a 0x60642e804700b6 0x28a433080871429 0x1eb42d18643144a)))) (q (q (q (w 0x1b9435887350eae 0x1014240895f0cee 0x60402d876f0e8e 0x1c8429b87348567) (w 0x113c3b784810e8e 0x60402d82b3008e 0xace25b80468303 0xcb617d8ab710c5)) (q (w 0xe4c1cd83c507fd 0x17d43e384b787a2 0x11c0c0892b0bfe 0x13b602d84050ec2) (w 0x14de55885971255 0x13b602d84ed0ef5 0x148c2b48173085d 0x5542a6838d071e))) (q (q (w 0x7441a8431043a 0x191449f861f03ca 0x10140c784ff0c86 0x17f449541738902) (w 0x10c63a281e58706 0x15a611f848102e6 0x13fc1c181750c89 0x11542b4875902eb)) (q (w 0x15a6276848100b6 0x1ccc17f828f0a81 0x24ac216842f1406 0x185c2ce801d071a) (w 0x24fc2ca861f0a9a 0x13fc32186450c7a 0x10c44af8481080a 0x554002442f8902))))) (q (q (q (q (w 0x1084167808f000b 0x24fc2a685a3106a 0x1ad439b84ff0c86 0x257c21787490cf6) (w 0x13b420284810ad2 0x29e423b883e885f 0xe4a276c7510e56 0x13fc321893f0f8e)) (q (w 0x11c24084050782 0x10bc1e0844f09da 0x10be023805b0302 0x10ba153c2a70731) (w 0x2d3402381810226 0xe4a276c04700b6 0xee427682b30652 0x16c0238181085e))) (q (q (w 0xace31388388303 0x2cfc22788cd0eb9 0x190c32285890c2e 0x1e343a6848109fe) (w 0x11e023818100b6 0x16e38e8a2d0e9d 0x1d443c689cb0ff1 0x214459f41818e56)) (q (w 0x1fbc386432995c6 0x13b63b9842f8ece 0xefc2a0c26109f5 0x193c2cf89e28ad3) (w 0x193c3fb86ba8b2f 0x9b4566859f090e 0x87414a83d101da 0x1d1c33b86e50d62)))) (q (q (q (w 0x42c50946278ee6 0x1fde2a68a128cf7 0x173c3fcc3c709f5 0x1db240ec047077e) (w 0x3b41eb48398fc2 0x1d1c41c8ae90686 0x18f42ce86450c1a 0x145424a85a1051a)) (q (w 0x10022cec6270a2e 0x148c4c3897d063e 0x2284098815d02aa 0x1c3441a838d071e) (w 0x24fc2a685ed0a6a 0x190c32386490ff2 0x1eb410e87fd098a 0x1d9c3b7888d080a))) (q (q (w 0x1d1c33b86e50d62 0x148e3b5859d008e 0x20d421082cf0009 0x24fc2c4854d1432) (w 0x87440e86430e1a 0x1dbc24084050f5a 0x16743a386770d62 0x163b58523073a)) (q (w 0x19241f286030e19 0x22343d6825d04c2 0x1dac291c7470ede 0x1bda002c59d000a) (w 0x1c822cec6490a6a 0x29ca301c76f0cca 0x187c50b886102a2 0x1fe611188c48c4f)))))) (q (q (q (q (q (w 0x1c34450881d908e 0x20e61f287670e6a 0x18f4405880d0ee5 0x13f613084fc90bb) (w 0x200a442c38f118d 0x9144d9489385de 0x190c32485950a6a 0x824159489989fe)) (q (w 0x158c07742b382da 0x13441b78388916f 0xebc34c83ac86df 0x1fe439a4389877a) (w 0x1c2a34cc7670e1a 0x143b848bb91a6 0xece13483b29187 0x2ce20eec1dd1441))) (q (q (w 0x87433048c5824e 0x46e005811a918f 0x247a0e9c06903a5 0x21ac1c948d58016) (w 0x237e11688de90d7 0x2be20e9c12703a5 0x5743f348e78462 0xa3422644838906)) (q (w 0x1a64386825d1142 0x1f8c4958756889b 0x1d9c31d8721089a 0x165430f85350a2e) (w 0x168432186490b12 0xe3417e88ee889b 0xfb41f7844c8d33 0x113442e85a0889b)))) (q (q (q (w 0x41c1fc444d892a 0xf542b1837301de 0x2ba40e480ed0a76 0x1534416859f071e) (w 0x1aec14a86510c9e 0x1dcc37287670cee 0x11341b9c21d07b2 0x25f4200444d8e8e)) (q (w 0x19dc3868131130e 0x17b429a815d0d62 0x190c32386491452 0x1f9e3d684810ffa) (w 0x2176200891109fd 0x1f8a3f3c3d90fcd 0x148c44684c50a1a 0xdcc226876f0fce))) (q (q (w 0x14a21b9c8c30e8e 0x1136484823902aa 0x1c00580090bbd 0x1ccc314871e898b) (w 0x99600382648a47 0xdce4cb83730ed5 0x1dc2294c44b09f9 0x128c472437386e6)) (q (w 0x2a0a2efc3ed07de 0x164609887f90b22 0x6ac0d381f10319 0x7c61118998831b) (w 0x145c25184570a29 0x223634d864e8fcf 0x1db41e783430fbd 0x1db4365863e9187))))) (q (q (q (q (w 0x4b609684fe8d97 0x12843f383ef04c9 0x1db626f83730946 0x1f9e1e3844909f5) (w 0xa4c31148f584be 0x1d9c36587cb0972 0x1db43b984df06e6 0x86c14d87f68527)) (q (w 0x23e62c4844c8fef 0x35c328838d071e 0x86c441829b0fee 0x1fde35886770e6a) (w 0x94c12c825d0315 0x1b2c38187f70452 0x1dcc3b3876b080a 0x94c0a382588317))) (q (q (w 0x1b5c04d41478452 0x122e118848b1466 0x48409281270315 0x1db4149868107f2) (w 0x1b2a0c5c4df06e6 0x1db43b9818b092e 0x1694216418b8ece 0x86c453854d071e)) (q (w 0x82a149c61f0b2a 0xa4c39a825d1136 0x28c441a872102aa 0x1ff4321893f0c3e) (w 0x1d9c37286770f5a 0x115a365c481080a 0x1b2c3b74457855e 0x1b2e26f83730ed6)))) (q (q (q (w 0x1502223c355088d 0xf1e1e3876d889e 0x1a41f7844708e5 0x1b2e0c586ca88e7) (w 0x1fde07d870308e5 0x1b2c40347fd8562 0x17f443c418b8316 0x8a446e45fd8706)) (q (w 0x20d64f286d48d97 0x145244dc12f0801 0x241e1f788dd8562 0x128c28b84a10baa) (w 0xb44216490d8e2e 0xbec34642d185fa 0xbf617e840e885b 0x942207c8d70981))) (q (q (w 0xe0c20744c18452 0xa5c10182c4881f 0xb1651981c08407 0x1bcc522850b1291) (w 0xc72346c2c90016 0x244625684ab0fee 0x12b425587f70a71 0x2457b87f6922f)) (q (w 0x241c29c491f895a 0x252625185170942 0x258e019803504a9 0x20c44b8c30704a9) (w 0x180407e80c90556 0x97433a841912c6 0x13d2418c2291286 0x15ec0fd4973889e)))))))) (q (q (q (q (q (q (q (w 0x31c12f89b907ce 0x6a24bbc22913d2 0x414056499583ea 0x324154809b04fe) (w 0x140a056c0fd12ee 0x1c6a42cc40110b2 0x265e39e873f145a 0x1b6e11482a90db5)) (q (w 0x26661f383eb1631 0x1d7c38a85eb0e51 0xb6435549ab8f26 0x52c12c46ab867a) (w 0x9d43b7498f931e 0xea416486ca84eb 0xf424d9c3e707d6 0x2c5412b44918922))) (q (q (w 0x1c220f4c3a903d2 0xea63a2871d0bd6 0x29324dbc25d1479 0x298c38e49bd8592) (w 0x228438649cb8e8a 0x912369c6d313a3 0x14d436949d38536 0xd7c05446d38cae)) (q (w 0xeba054c33f067a 0x35c38644918922 0x62c41888c293b7 0x97436d89b29063) (w 0x112c12e84fb1062 0x20ca418c18b100e 0x276c2824833845e 0x62c2b487350536)))) (q (q (q (w 0x1dcc41888070896 0x230e3e583349063 0x25d636380cd12e9 0x1cd24d9c8770315) (w 0x26cc1ec87211272 0x24e60c5883112ee 0x285c410828d1425 0x1c343ab81b50c46)) (q (w 0x19d433b86e50d62 0x25de0c588330452 0x6d414d8a171425 0x1ac438687350eae) (w 0x24e44bb86770dca 0x56c23a49779062 0x1ac437286770b42 0x20c438687210eae))) (q (q (w 0x11d63b9893912ee 0x84e26881f50425 0xe2458580ad1331 0x62c1de88330cea) (w 0xd644ef40ad8452 0xeac1e786e306ae 0xc0401b857b131e 0x2b435581b3060a)) (q (w 0x20c4114894313e6 0xef4403844909f6 0x1092056c18b08ea 0xd6637183af0a5e) (w 0x1c82139c49904e5 0xa3439a85070322 0x1fac3a144259042 0x27421287910e5e))))) (q (q (q (q (w 0xec404d840305e6 0x8c407e80c109ba 0xd641ec82730d8e 0x2b441882631066) (w 0xef4403844909f6 0xa0a060c18b08ea 0x10d458141f783ee 0x2b605688310182)) (q (w 0x13ea060caa90c79 0xf9c225825d03d2 0x2b458741e987d6 0x2b4002880703d2) (w 0x3043b941e98316 0x1dcc369869e8183 0xd66225856884e7 0x1c7439881910d3d))) (q (q (w 0x9cc1ac865f027e 0x141ec880703d2 0x2b2a056c18b015a 0x25c44dc41e98572) (w 0x28f2139c0c704be 0xcc1da42b9877a 0x1bd42a44033806e 0x2ca2201c6870d82)) (q (w 0x197416e820b09e2 0x24541f482ad0a2a 0xfa4002894315a6 0x1fca16ec18b015a) (w 0x109603582b10fee 0x2b41f482dd10ed 0x13bc4ef42dd8316 0x9cc4db820b0082)))) (q (q (q (w 0x38c1a04273877a 0x2ac07540e389f6 0x334071832f09de 0x1b8c07a813304e6) (w 0x7e4019822f050a 0x1bcc15787cb0cba 0x1bec28b836d084a 0x2ca41d783050602)) (q (w 0xfa400282dd077a 0x111a002c18b015a 0x18a055c06900d6 0x2ac07d87cb0e06) (w 0x2b62ec87428157 0x974365830704a5 0x115427a40cd8452 0x62e170842681c7))) (q (q (w 0x9f40d280f508dd 0x1b40fc865d050a 0x76c0b1427380d2 0xb7623e844083b7) (w 0xc1e12c83170509 0x1e2a1d7c23110d9 0xd241b144359206 0x1106206846286c7)) (q (w 0x332223c25d0db5 0x4a066c4470de6 0x1c18e87f50566 0xa3457b868d0016) (w 0x4a159c2b1055e 0x255c3fa444780ba 0xde61bc843a88c7 0x1054237c4130c45)))))) (q (q (q (q (q (w 0x134612e898c88eb 0x14297c7cb08e9 0x188e25482648af7 0x188a355c4a90011) (w 0x1372369c0050156 0x5f421d46db91ce 0x3ec0058275088a 0x1b4c00286db07a2)) (q (w 0xc4416d83ce82fb 0x7f425a417d82fa 0xc0c36d41fd8876 0x1b4c0be844303fa) (w 0x143e58475000a 0xa6c10d88b882fb 0x1ac1a783ce8da7 0x129c36d86fb80da))) (q (q (w 0x19a36dc17d000a 0x1b6c20984150f96 0x2bea0bec00502fa 0x13744a1822f155e) (w 0x104c20a80328db7 0x1b6e3e583d10db6 0x1c8600580090065 0x5f600286db02f9)) (q (w 0xda0b8c30b02e1 0xf4407d8abb05b6 0xdc21d430b879e 0x10f41854035806a) (w 0x22185c7cb000a 0x14185849f15a6 0x1f2c0028475093a 0x1f6c55d417d82fa)))) (q (q (q (w 0x1436dcad30617 0x3ec31147eb82fa 0x1492311c00507a2 0x9c425a8ae503e6) (w 0x11140b083d101fa 0x1fac311848d02fa 0x2b4c3554161800a 0x23620f9c161000a)) (q (w 0x2b4c0a0816500a6 0x5840f98011000a 0x15ec00287eb088a 0x10f436d4161922a) (w 0x12740b0817d000a 0x262a0b0c00502c2 0x14bc0b0416580a2 0x25bc0094161800a))) (q (q (w 0x8d42a6417d8236 0x1c620f9c93f084e 0x8d63bf87431562 0x1362138c37b02c1) (w 0xb14142452585b6 0x14be13884b4858b 0x7e418583af155d 0x7f429780690d02)) (q (w 0x7f61388161000a 0x122e09281270915 0xd4297c35509b1 0x140b080fb0916) (w 0x2084557457b83fa 0x15ec1fc8abb0616 0x9c40b0800503fa 0xfe45578aba83fb))))) (q (q (q (q (w 0x30606084fe8af7 0x302311c17d0fe9 0x30634a816107b2 0x188e003800b0c45) (w 0x3ec245852f00c5 0x111406084a90c46 0x14138816103fa 0x15ea060c005153a)) (q (w 0x7f621e837b001e 0xd400381f9075d 0x10f41bd830b03fa 0x165441d873483fb) (w 0x59c3b985030ca2 0x74c21e83d90876 0x140b080c103fa 0x3ec24580350a4a))) (q (q (w 0x30421e816103fa 0x140608493000a 0x7f620f864e83a7 0x8943cb42718a06) (w 0xa1438181ad04e2 0x127c00480fb024e 0x3041bd81d3045e 0x3060b083d9000a)) (q (w 0x1a403182310589 0x9c615d82c483a7 0x1b40fb81650b51 0x136c23a80fd04e2) (w 0x30420884150826 0x166433e4271800a 0xaa4567430b8d02 0xc2c1f38475000e)))) (q (q (q (w 0x30420a841302c2 0x74a138c271000a 0x104413880fb024e 0x5840608413082a) (w 0x12c400540c1800a 0x5c201ac035095e 0x99400280670dc6 0x1f2c00280c10962)) (q (w 0x2a7400287cb08de 0x12c41324161800a 0x3040b083ed000a 0x3ec1f783d082c3) (w 0x1d420b0c0c102c2 0x1a5c4b6405b80b6 0x22fa0b8c17f04ba 0xbec0b680b50096))) (q (q (w 0x10cc51584bc8097 0x2402138c78b0706 0xc2e47b85ff0bea 0x2b62138c2710eb9) (w 0x9c418589011456 0x1c7c2fe872284e3 0x1a5413887270e52 0x32138ca4f12a6)) (q (w 0x17d4229430b891a 0x10ce247878c883f 0x25ca229c8110735 0x264229446f8782) (w 0x25647884dd012a 0x2a204cc3d904e1 0x123404c83c1107e 0x114a138c3150082))))))) (q (q (q (q (q (q (w 0x168c46380ed013a 0x13fc322861715b2 0x1a541ec83e911c2 0x2a34006839a862b) (w 0x9f40fa81ff04e6 0x2a141388043062a 0x123428a83e909b6 0x7fc32e81f9012a)) (q (w 0x2a14138846f00d2 0x25428a83e909b6 0x9c603481ff0cba 0x109a139ca8d0501) (w 0x841cd82e112a2 0x6940a88163009e 0x109e34a89530086 0xf340d189350501))) (q (q (w 0x341c982df09e6 0x8bc032848d084e 0x14541f48099062a 0x26602184dd0432) (w 0x24fc04e88c10fa9 0x1a5427f8643118e 0x8a412b825d00b6 0xfa433883130132)) (q (w 0x7d40fc80950a2a 0x137403481ff0cba 0x123441f405b84e2 0xf0404cc4f5012b) (w 0xf1404c405b80b6 0x22041c9405b80b6 0x68e545800c8133 0xada02dc4a300b5)))) (q (q (q (w 0x211c45041ff88da 0x239414787c90433 0xfbc2ea8539148a 0x16c4af81ff0a2a) (w 0x12c26b82bc84e3 0x91442382c0857b 0x17a4528816e8627 0x1a6447785db071e)) (q (w 0x14541ec83a71306 0x2a1c189828d0532 0xc409882fb081a 0x131405a85e3002a) (w 0xc7400580070012 0x241c3468949121a 0x26b425d805b04e2 0xc561c689f084e3))) (q (q (w 0x8742c4854d1432 0xc4450840d0b5e 0x1fd42f18015004e 0x1c2ea853911ca) (w 0xad45628145063a 0xe3c18a43cd851a 0x10341d089270b0a 0x54013803105f6)) (q (w 0x131429c87f50bc6 0x177c18e80070012 0x145408a83d907de 0x241c3464015879a) (w 0x9c411f8a9f002a 0x271200ac9ad00b6 0x21ac4b34115897e 0x9c608a8015078a))))) (q (q (q (q (w 0x2a1c2f1847d12ad 0xc7400580090fea 0x290c13889070366 0x16c08a8015078a) (w 0x290a00ac05b0966 0x2ab400a405b878a 0x1d1415e8708802b 0x4563a487310e3a)) (q (w 0x4a138c4950029 0x2c4728a450c52 0x12b418e80070fea 0xaf628a84ab07de) (w 0xfa41dc85ef0b9d 0x115427b4315938a 0xf1407143cd84c6 0xf1413140e3879a))) (q (q (w 0x15921e6c4f509ee 0x231c44c8087021a 0x98c06a84811642 0xf0427c87cd0302) (w 0x9c44af828d01c6 0xfb45a582bc81c7 0xf3402383ef01c6 0xaca071c271002a)) (q (w 0x5407182710956 0x1fd40058446821b 0x12ac488868d000e 0x241c2568833021a) (w 0x38e138801501c6 0x2c0a286650025 0xfb447280070fea 0x92c593410d856a)))) (q (q (q (w 0x12b4086804709ee 0x2c004817c821b 0x12ac1f780070fea 0x12b4138810d0a2a) (w 0x1a32086c01501c6 0x12b408689070956 0x38e00a80e3047e 0x13fc086c95f10cd)) (q (w 0x16ba0a2c39b013a 0x14e426286f71412 0x2394522831d0baa 0xf641f683ef095a) (w 0x38c02d846f002a 0x162411b417d862a 0xace4af89128497 0x14542568aff056d))) (q (q (w 0x10020bec01502fa 0xbec1c1890b1236 0x131400982b78262 0xc7400385d50a72) (w 0xfa41f688c50d1a 0x14dc31242bd87b2 0x1754262800b08f6 0x12ac346831d000e)) (q (w 0x11bc138828d057a 0x12b448380e300b6 0x100215ec0151066 0x4c1c18a090bd2) (w 0x131400581310a72 0xf641f480070baa 0xaf428a84ab1222 0x5448384ad1066)))))) (q (q (q (q (q (w 0x38c02d846f04e2 0x240b98012857b 0x1c005853911ca 0x11c1f683ef063a) (w 0x8fc256825d09ee 0x38c15e831502fa 0x13fa00ac01504e2 0x207431c40e38b3a)) (q (w 0x1c9c3bb874d0e76 0x207437b41738e26 0x1cfc3bd875102fb 0x27449242718e2e) (w 0x13fc321810d127e 0x1b0c3fc871a857b 0x185c1c184290986 0x190c32285230b2a))) (q (q (w 0x1014240811509fe 0x217208ac27102e6 0x38c09887330706 0x1d1415b870882e7) (w 0xade3a4874d0e62 0x101451481550525 0x198c2ea864303c2 0x1c4c383870f0da2)) (q (w 0x5ce15b817309fe 0x283a0f0c48104e1 0x101427f8643127e 0xaf2071c0e30e76) (w 0xf040718713080a 0x176c038890a81c7 0x1f02038c643105a 0x22ac0aa84210596)))) (q (q (q (w 0x24fc2ed8535013e 0x190c324810d0566 0x1c2409884050f5a 0x1aa436e87490e9a) (w 0x7840b980e30cde 0xfa41ec851704e2 0x38e00a83ef07da 0x1cfc55385fd0e79)) (q (w 0xa4e32d8b5082e7 0x1cec399873702e6 0x21ac27d42b7878a 0xaf61e2843304c2) (w 0x28403f81530a9d 0x198432180870b2a 0x35434a84ff0b46 0x17f43a2407f8446))) (q (q (w 0x1fc3a4874d0e9e 0x1fe15b82bd0d2a 0x21e27f88f90c85 0x1fc0a9c3c50525) (w 0x1cec570871a80ff 0x21c16784208527 0x190c045893f0a9a 0x199c35085a31132)) (q (w 0x18a420284810f5a 0x1f34149828f0652 0x1db4043c95f0302 0x38c1e280d500fe) (w 0x1fe00a851707d2 0x2652045c2b309fd 0x11c48a89bd0cba 0x2745a1839881c7))))) (q (q (q (q (w 0x38c27884ff021a 0x5428b807f0086 0x6340a5808081c7 0x5441cc84f1149a) (w 0x162433087ed013a 0x2064af84ff0c86 0x2043a484310e99 0x45407180691686)) (q (w 0x10c03f804703c2 0x20600a851704e2 0x2041e0839107a1 0xee4248408180fe) (w 0x21a040c07f0102 0x98400a851701aa 0x1fc02383c509f6 0x227421a407f8102))) (q (q (w 0x185426140818e4e 0x1c6c1c184811462 0xa3418940878e66 0x244409880b50436) (w 0x1ccc0b9873681c7 0x5ce0aa8884822b 0x190c514854d0a76 0x1dec3c987a51146)) (q (w 0x254c37c86c50d16 0xa641c088d68303 0x2d4189864d1302 0x1b8438587590262) (w 0x86c0ba86730d5a 0x1a5408a821b0302 0x235a0c6c0150a2e 0x294420088cb07be)))) (q (q (q (w 0x7861c185e70c26 0x4c40f0882d0869 0x1c4c3c687770eba 0x63434186bd0de2) (w 0x63600a85170d2a 0x1fdc003800b0025 0x86c189828d0956 0x1cfc3bd8131016a)) (q (w 0x1a32149c4ad0e2e 0x12b415bc7b308e6 0x79624081e4857b 0x245c15887b30a71) (w 0x13120f2c4ad03ca 0xc4c14684ab0fee 0x1d6409880b50436 0x12b415e81e50e16))) (q (q (w 0x1ddc071873a83cb 0x20cc14981e50e26 0x1fc00a8517031a 0x636482866081c7) (w 0x1e4c0f2c21b04ee 0x17f439442938e7e 0x1a5433489570e3e 0x13ec00682a68563)) (q (w 0x1a541e282b104c2 0xa4c08a821b091a 0x1cea08ac3c50d2a 0x1a5408a878b03ca) (w 0x56c3ee4115878a 0x796202821b117e 0xe5a149c06b08e5 0x7a081c1330206))))))))) (q (q (q (q (q (q (q (q (w 0x12ac153c0070016 0x1cac069c26101a6 0x1cfc3bd83cb03ca 0x40c25685170f1a) (w 0xf1403f88330526 0x1ecc3fa42b1802a 0x1c7a0f2c2fb03ca 0x19a424081e512ae)) (q (w 0x20cc14984ad0a2e 0x12040bb41e58436 0x21c0f289110e4e 0x145c08a82b1078a) (w 0x34c00a807f01c6 0x12b441982930206 0x145c07183c5022a 0x5ba069c07f002a))) (q (q (w 0x1694457838d146e 0x27c2ca85db03e6 0x198414b82990c86 0x86c09a831309fe) (w 0x1dec0098131016a 0x1be434587170e7e 0x1cf2071c9530f1a 0x19144c2410384ee)) (q (w 0x2a0a08ac6eb0bf2 0x1c543bc857d1476 0x1bac2fd884b022a 0xe4c17080e30206) (w 0x221401e40e38d2a 0x19842ae81f301ba 0x2d410d8643026a 0x1cec21a85d30262)))) (q (q (q (w 0x1a0c35e87130eee 0x13ec131818f01c6 0xe4c17082e7001a 0x1a544a983c10632) (w 0x1caa01ec1b3091a 0x86c0c640e392b6 0x1743944103822a 0x2044cb80e30206)) (q (w 0xf0434a803d0eda 0x2a42278462807b 0x2c153821b006e 0x1a3418e80070236) (w 0x12b441982930956 0x1fc00a8517007a 0x1bca01ec0d30782 0x44a02ec4ad0956))) (q (q (w 0x2362040c03d07d2 0x6ec117827d02ca 0x6743798335055e 0x20424885cb0602) (w 0x1f944ec842500ba 0x145c01e83e90772 0x2a01ec07f002a 0x1ca202ec3ed07de)) (q (w 0x185c395871f12ca 0x13fc32186451462 0x8b4338407f8d2a 0x2b2c0bd825704a2) (w 0x2061f683ef0a22 0x34e3a8821d0301 0x1de43af857d03c1 0x118434386c10dea))))) (q (q (q (q (w 0x1914306882d01a6 0x4c40f040d389fe 0x1e343bb875d0e26 0x34c34186bd0de2) (w 0x13fc41683cf0686 0x1fc12e80810d2a 0x20600a803d0a2e 0x6cc3f980cf04a5)) (q (w 0x97404082ad0452 0x5428b803d00fe 0x20626d82de80ff 0x97c067c83f09f5) (w 0xf4246807f078a 0xada03fc0150a2e 0x34e11f84ad1066 0x2d0c4d7803d02a6))) (q (q (w 0x40e5a189ae81c7 0x5428680e300fd 0x82c0a58a6c80ff 0xe4a071c0471286) (w 0x45603f81138782 0x123403f83c1019d 0xc1a067c0150a2e 0x8a420d814d0296)) (q (w 0xe5a09ac2ad1286 0xb9c09a81539102 0xf04067825f022a 0x2d42067c03d00fe) (w 0x3403288eb08d6 0x1444565839305ce 0x13ec07183ed07de 0x33c41b80d30782)))) (q (q (q (w 0x5401e807f1386 0x38e51c80a881a7 0x13bc4f981150f66 0x1fc1e080cf01a6) (w 0x5601e80150a2e 0x541f489e90a31 0x25427d4015807a 0xf600a83c513fe)) (q (w 0x2b9a03fc1c31619 0x17ac00940958456 0x1fd42628007019f 0x10f4258805d0baa) (w 0xfbc1f683d9088a 0x45628684f681a7 0xf404a89af01a6 0xc2c27d4135802a))) (q (q (w 0x2aec28889a882df 0xc5c0698b1109ee 0x2b5c1e784d90f62 0xf404a813513da) (w 0x126c067403d802a 0x1c2ea87f5098a 0x26bc1ec83ef00ba 0x5404a84af0962)) (q (w 0x1a32069c25d04be 0xfb41f78ab500ca 0x8fc4a184131686 0x4d64f68015012a) (w 0x5de17684b100b9 0xf540bdc4b11681 0xfb41f7817700a2 0x34c4f681351686)))))) (q (q (q (q (q (w 0x54252803d002a 0x34e1e28392807b 0x131208ac4450229 0x1742ea87f5019e) (w 0x12c41f783ed07b2 0x4d600a8a9d019f 0xabc0528a330515 0x3f4003809b03ee)) (q (w 0xfbc1f681350462 0x5408a803d01a2 0x5424d80d3096e 0x26ac0868984814b) (w 0xf41cd809d04e2 0x34c08a80a507b2 0x145c4d340d1802a 0x12f447189ce821b))) (q (q (w 0x5de3f0864a826b 0x1c520c0c4c70a59 0x1cf43bc874f0b22 0xd0c34a82710302) (w 0xf41cd83cf013a 0x43406880d3014a 0x2ad406740a5802a 0x45400a8a9d13da)) (q (w 0x5bc1e28a9d164a 0x33e0528015021a 0x9c404385a30751 0x43408a83d90d2a) (w 0x2b5c07680cf079e 0xf44f6816f078a 0x21e0528015021a 0x2aec26d858f0589)))) (q (q (q (w 0x13cc2588513070a 0xfb400a8a9d078a 0x296043839307de 0x9c098869b03c1) (w 0x21ec1cf80130062 0x14e426285d50d2a 0x241c3e580350016 0xf1427884f3095e)) (q (w 0x542588a9d010e 0x5424d80a50726 0x17542c888e48063 0x145201aca450a72) (w 0x27401a83ef0202 0x13c425784b10736 0x21c01e8015078a 0x4a018c3930062))) (q (q (w 0x104c262869502ea 0x2c4455d84b10936 0x13cc2578907156a 0xc44f6808709e2) (w 0x13d201ac015153a 0xc2c01a803d8a1a 0x29940188b430062 0x5ea01ac015006a)) (q (w 0x2aec5598ad700a2 0x541f683ef1622 0x2d0c018830b006a 0x129400a849b0062) (w 0x2a744614031802a 0xfa44ec830d0772 0x14437f4035802a 0x21e1e7835707a2))))) (q (q (q (q (w 0xc3c1868035094a 0xc41f487e513b2 0x2b5c1c94031802a 0xf04221803c806b) (w 0x2a201ec0150062 0xe4c173801f006e 0x2a7401e84af0f96 0xf0400a8443135a)) (q (w 0x54c089401f8062 0x1294018801f0782 0x11f43ca4015802a 0xe0c23c8804803f) (w 0x1c26280130bc6 0x60c258893100ba 0x4e00a83ef07da 0xc639686650ea5))) (q (q (w 0x4a01bc8bd0e39 0x185c0bb40138936 0xf631686330c16 0x13843b181750f31) (w 0x18a01ec695007a 0x18a052c413082a 0xf203ec0a500fa 0x4c1e783430936)) (q (w 0x1e3a009c4a5002a 0x1df43ca87990bfa 0xfa434a88950ec6 0x2482054c0150026) (w 0x9f2067c6830de2 0x8bc00481bb15ee 0x18cc3e7863481a3 0x4c1f783ed09ca)))) (q (q (q (w 0x18f2054c3e90152 0x7c17d84ff0742 0x1df43b180d38f1e 0xf6400980150152) (w 0x244a340a987d2 0x5428e81e28203 0x128c03680a90026 0xf3c1a1803c8227)) (q (w 0x178a01ec0a9002a 0x18d400485ff0d36 0xd3c3e580130942 0xf3c08983d101f6) (w 0x8e2089c03d0152 0x1ee42de411592be 0x54e4a98ac102ce 0x54c0b7c95f0fa5))) (q (q (w 0xe4c04e83ff01ca 0xd0c1e881590736 0x4c08980a9079e 0x39605483cf13da) (w 0xed404b811d0091 0xc8401e80e50093 0x2a400983cf07a2 0x25e28e8156807b)) (q (w 0xa443e2831f01a5 0x1a3c00f8b210f4a 0x3b43ca86fd0d92 0x1df43b180a907a2) (w 0xf408987530026 0xc84024403d802a 0x25c00983cf07a2 0xf400a80a90026))))))) (q (q (q (q (q (q (w 0x12b402e86be807b 0xfbc270862d105a 0x24c2024c03d07da 0x5401e8049095a) (w 0x288c2fc86ea8093 0xf424a8048812f 0x2a6256803c8093 0x4c25587fd0639)) (q (w 0xf6c49440d3807a 0x206450082fd0482 0x1eec2eb80730a72 0x18cc31585c30f9e) (w 0x9c44984c509c2 0x2c3468007150e 0x12ac48f87fd0de6 0xf4054801301a6))) (q (q (w 0x1d34067873a804f 0x33e18e89610f1a 0x12ac069c11b1129 0x1962072c0a9007a) (w 0x18b441684ff1256 0x33c27086330f9e 0x9c28e803d0956 0x5400980490152)) (q (w 0x89c07681ea8153 0x8742b1857907a2 0x1d144fe88cf0fda 0x1cc05486730ec2) (w 0x213c2cf86170b86 0x13843168633105a 0x124013803d08b6 0x48c53e40278026)))) (q (q (q (w 0x39401385150972 0x4c00a851d0956 0xf2013c049007a 0x22142db40a98f66) (w 0xbbc08e8802819f 0x182072c4b907a2 0x9a030c0b5143a 0x1482013c03d092a)) (q (w 0x54013803d095a 0x12043da40a98152 0xf4072877d0227 0x1ac3b187990092) (w 0x9c3c784050152 0xf424a8013002a 0x101c0b982a28027 0xf0c1ff8272804f))) (q (q (w 0x228a01ec3930736 0xd0c232860d0c8a 0x101c1d78ab5035a 0x1240fc803c8093) (w 0x11e44988013055e 0x5458987950f32 0xb9401385ba807b 0x1e3c13b842305a2)) (q (w 0x101c3be86c90d1e 0x187c258879908f2 0x2c74321863d127e 0x4c18c803d0ea6) (w 0x2c4c3ca893107d2 0x50413b4027802a 0x183c02a80d103b2 0xfbc1f68ab501ea))))) (q (q (q (q (w 0x2c4c2588930807b 0x6bc1a24049802a 0xbfc30484610882 0x21f42f9838f071a) (w 0x1243c784210a8a 0x2b5c01e8753043a 0xfa43be86c90d1e 0x1e543cc8479080e)) (q (w 0xb9c17080151626 0x9c4e6801305d6 0xf61b389ae804f 0x1441a4806301fd) (w 0x4c013803c8093 0x9e01383cf06ea 0x24c401384ad01a5 0xfb40138015095a))) (q (q (w 0x12b401340a987de 0x18603089fc81a3 0x2a401ec03d0025 0x1f3c431845881a7) (w 0x13843168633105a 0xc6018879881cb 0x9a04bc0970f1d 0x132401340ff894a)) (q (w 0x34c07f82e705c2 0x36a08dc0150026 0xfc018816f013a 0xc602383c301c6) (w 0x69a01fc45107a1 0x1caa06dc15f04ce 0x1c8c36a870500c2 0x1f343d187f102da)))) (q (q (q (w 0xe5a030c02d12be 0x59c03080db0666 0x1eec2eb845910be 0x18ac416884f0f9e) (w 0x41c270862d0c66 0x11e175803f008e 0x1863cc8481012d 0x541e186df0061)) (q (w 0x20dc3fe80a901fe 0x34c173811b00c6 0x392018c0270026 0x11c1db83ad05e6) (w 0x13c03080310042 0x1ff40318837007e 0xb9c17080270236 0x34c05480ff05d6))) (q (q (w 0x2a44c480150026 0x2a540034013804e 0x2a401380130956 0x9e251801381a2) (w 0x9c498805d0201 0x2cf41f783ed002a 0x5600983ed07de 0x5421b4027807a)) (q (w 0x4e0098495004e 0x4c34a88950ee1 0x9e1ad876e802b 0x12018c0130ee1) (w 0x5600980150962 0xf600985510ee1 0x5201fc8390e8d 0x42200ac4ad0946)))))) (q (q (q (q (q (w 0x9b44c8813b0746 0x175c29a81c904d6 0x18dc416859f0f76 0x13a4111862d0c56) (w 0x1d9c3a3873507ca 0x1763018746808f 0xfb41f7801504c9 0x4c2a840618026)) (q (w 0x12ac0098264812f 0x18401e80ab002a 0x2a400984568153 0xff2054c03d0f66) (w 0x116c023874707ca 0x11e00980a9007a 0x1acc055ca5f0a29 0x5401e80470026))) (q (q (w 0xf4030898900c2 0x11c2528372808f 0xf601e80a90026 0x2aba023c0070e41) (w 0x2a64401818511be 0x2bfc53040a98292 0x18401e8015008e 0x1dac4a9880881a3)) (q (w 0x34600980d105e6 0x344411811d07a1 0xf40308015008e 0x34457f80aa81a3) (w 0xf40308015008e 0x11e1b883ce807b 0x18401e8989012d 0x540ff40318062)))) (q (q (q (w 0x542578264807b 0x25e0188013000a 0x1cd203fc21700fd 0xf4407686950b46) (w 0x58403080ab8e8e 0x34601885170026 0x1fc222879f02e1 0x18c16f804900aa)) (q (w 0x3c40c280a5050e 0x126246811d01f2 0x136402482db0621 0x18437180d107a2) (w 0x4c0b08005002a 0xc428b809700d6 0xc0c19d40158a1e 0xcea024c5dd1586))) (q (q (w 0x110c181841302e2 0x21c45983d080ff 0x126035804900fe 0x12401f83c704e9) (w 0x1403086e306da 0x145c04b801302c2 0x5628780150062 0x5428a82b50079)) (q (w 0xc40b0809700c2 0x58405540158026 0xc400280610936 0x5457f80a90026) (w 0xc40028061012e 0xc400284a50026 0x86438c40138026 0x4dc3bf4015846a))))) (q (q (q (q (w 0xe00980028063 0xf61fa801307f1 0x111427b403f824a 0x18619780448093) (w 0x1fe1e28a35110d 0x21e0ad84811451 0x1cbc3a1815b1211 0x25e2c4826104be)) (q (w 0x56c397844b09f5 0x86c2c48097046e 0x276204bc62f15e6 0x2a603581250716) (w 0x2ae1dc8a110fc9 0x34638388d30e61 0x2952069c95f13a6 0x2a447940db93ba))) (q (q (w 0x1a7c4e389d28153 0x16ac40585af0b2a 0x19442c4811481c7 0x275c3a140e58d3e) (w 0x40604e89dc81ff 0xa7409888710a91 0x1ccc3838193053e 0x141c352866b0db2)) (q (w 0x16b441681010436 0x16cc2f685ab1016 0x2742d7858901fe 0x21c417b80d88203) (w 0x16042aa8547017a 0x228403d829f053a 0x1a9439987070262 0x8f410d822102ba)))) (q (q (q (w 0x63c1ce814f0472 0x40407f851b0976 0x2b2203dc9c5013a 0x19ac36c87070a7a) (w 0x2f60c7819310fe 0xa6414b837f0ff5 0x1d0c09888a10802 0x1b3438087650e32)) (q (w 0x202c08080bd0d26 0x190c2c685ed0b0a 0xbb203dc07b0b12 0xe4c01082d500a2) (w 0xf644ec87e50122 0xee41cb83b900f6 0xee451d80e48043 0x34c413811480f7))) (q (q (w 0x24407187388123 0x2bc4ae8519013a 0x257c03d83d90fca 0x28cc36b827e80f7) (w 0x2f610d80da8123 0x1dd2069c29b0e71 0x11f43c140d98cda 0x26841d9867881b7)) (q (w 0x396146827d01c7 0x16fa080c0130ed1 0x19442ca85db12fe 0x2b72084c3dd1106) (w 0x195c30585350fc2 0x36a08ac80d0c9e 0x47635b811b8026 0x1ce2091ca29147d)))))))) (q (q (q (q (q (q (w 0x4ee3a181378026 0x4c380414187ba 0xf143b641498dda 0x55e2d384fa82a7) (w 0x13e20acc2611486 0xcc29c415782ae 0xa6c10d867a8067 0x258c11481e882bf)) (q (w 0x5be0058009000e 0x5bc0b8c013039d 0x16d442d417384be 0x7bc2858259051a) (w 0x5bc12e823f00b2 0x14e437982c90b26 0x2400582651512 0x5cc2ea8131000e))) (q (q (w 0x6443fa416f82e2 0x5c42c9816f148a 0x5cc225854082e7 0xf1436385391106) (w 0x29140058009000e 0x5c42c9826502de 0x5bc0848a4482e7 0x5cc2ea81710b26)) (q (w 0x2c1328a890a72 0x57a0b7c0070012 0x23520b9c397013a 0x14820b7c17102de) (w 0xca0bac16f09c2 0x1882019c3d907ba 0x21fc283850b116a 0x1c37982c91282)))) (q (q (q (w 0x202c280800b0012 0x2400380330c56 0x164a003c1750016 0x16c2003c00702e2) (w 0x261c9839706c2 0x1c92005c06d0575 0x6d411b40338c76 0x1ca412e873c80db)) (q (w 0xb445786a482e3 0xfc400341758056 0x27b43df417787e6 0x13644a2803c82f7) (w 0x1a0c0c9ed079e 0xf520c1c49f093a 0x19400340f181e2 0x12d2031c06300ce))) (q (q (w 0xdec55d406586f2 0xc0c173833680cf 0x12e43e58062831b 0x9f408f82ba833b) (w 0xaa452e41ad8506 0x6ce4bd8504835f 0x962005c06b0015 0x1a08bc119022e)) (q (w 0x146a08cc4970932 0x6d627d84f90892 0x20c0b181c50099 0x285c2d788a1051a) (w 0x20e098818f02a2 0xbec163836510c1 0x69c3c8820102ce 0x1a4c0418a1b0356))))) (q (q (q (q (w 0x4c412e87010d9a 0x221c4e187650976 0x20e225825d09f6 0x20a0d5ca6b058d) (w 0x20e06a89c30086 0x6ee008841512a9 0x18a061c25b0185 0x11142b441c38462)) (q (w 0x73e1bd803c838b 0x12ac2568959000d 0x78e23e872883b3 0x6c42bf85cd06d1) (w 0x29640f80a48363 0x1c8a04dc09b00c5 0x796394871f10f2 0x1c720f4c2950e95))) (q (q (w 0x4944ba41ef827e 0xc0412e83ad0762 0x4400782b9077a 0x12ac256800683e7) (w 0x1eb4043864283ef 0x40e1ec8102810f 0x7e63b285fd0f21 0x7fe209841500c5)) (q (w 0x1d1a105c25d14a5 0x4c060877310aa 0x4c3b942178d2a 0x30427687468433) (w 0x7540b142278026 0x10c0eaca1b1116 0x111412e82b9012a 0x14d412180d08463)))) (q (q (q (w 0x168432186490b2a 0x38c4af81670ee6 0x30400282270462 0xacc2d040d18026) (w 0x8c422281a502a2 0x4c0608005044e 0x1922068c04301a2 0x34410085a11536)) (q (w 0x14113823101c6 0x60a068c0130182 0x89c06887ab07d6 0x122068c217000a) (w 0x1400982178a36 0x2bfa113c0d104c2 0x4c0bf80c312d2 0x1dcc0fe81d08187))) (q (q (w 0x89c24f81830186 0x34400280130182 0x7fc119807c8183 0x294a03ec06b152a) (w 0xe4a061c3c504c2 0xb1404c40d19622 0x3e454a8127014a 0x2660ff841509b6)) (q (w 0x30c22280130041 0x1a052ca5304ba 0x48401a40998132 0x4c28d8183006b) (w 0x3e622280c109ea 0x18c1c9832b0285 0x10ec07c84dd152a 0x132c0c684cd0306)))))) (q (q (q (q (q (w 0x30427a80130a36 0x10e419f40f9888a 0x146c26580f9033e 0x111427a801314a6) (w 0x1f607d807c81f3 0x2a541eb8b1f0725 0x1d0a03ec17900fa 0x140c38c877f00e2)) (q (w 0x1f2038c63d1016 0x34421d4035806a 0x60c07c80a5006a 0x974009851b093a) (w 0x30422284f514a6 0x127c24e8098806b 0x4c27a80350a36 0x1cda01ac0c1088a))) (q (q (w 0x1fc0cc407d8282 0x1fe00986d30d46 0x1b3c03e807109fd 0x1c600983b900fe) (w 0x69c0dd821102c5 0x5fc038407f8352 0xd406080c302ce 0x111412e81d480e3)) (q (w 0x12403f851a8133 0x6b40a24049888a 0x75c03284db1566 0x1a540098053041a) (w 0x7d410a406580de 0x2acc4d7406580ca 0x91a037c0130d02 0x255421d800f05aa)))) (q (q (q (w 0x1bc0d6808a801f 0x14c027800f09b6 0x544011893502c6 0x10c34a8065034a) (w 0xdba007c0130376 0x6840ed816300a6 0x133c17483628047 0x3940d9406592aa)) (q (w 0x594009806509b6 0xd743df892280df 0x1be02181a500de 0x1fe0ff8ab30a3d) (w 0x255421d85250305 0x1bc03fc05500fe 0x1be02181a50422 0x1942045c4d90305))) (q (q (w 0xf6404e869f0216 0x22c4f689af0736 0x19426d81ad12be 0x1bc23b807f02ca) (w 0x6ec10881c10026 0x3c02181a5041e 0x1a8c09881aa80cb 0x69410080650e32)) (q (w 0x124278800f0046 0x4c03881bb0132 0xf0402183b9088a 0x3e06080c3006a) (w 0x2712011c3b902ad 0x7e43cd40358a36 0x10fc31f40498f2e 0xc4024c6950092))))) (q (q (q (w 0xf0427a40658026 0x30401a851b00ca 0xc2032c00f0026 0x3400980491526) (w 0x3042468065089e 0x204c3bc4049801e 0x216a032c78b0ebe 0xf142a0406f94e2)) (q (w 0x1fe1e081b480e3 0xe5c56b82eb0b61 0x12422a408b8726 0x2abc1d58184814b) (w 0x26ec09387da81a3 0x342072c3bf0f42 0x26ec3d080e50c02 0x284a068c25f077e))) (q (w 0x1cac072c15b0496 0x246410d879b04c2 0x4c3c240f98e7e 0x3e4407876e8217) (w 0x26943b740f98216 0x42c28d40f981f2 0xf981f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136355080093915),(2,136904634491092),(3,13825851550),(4,1067471873238204571),(5,139651869827254),(6,129758010237125),(7,1121524965579645097),(9,2089179),(10,9371909859830469214270),(14,23891640325),(15,136355146301549),(16,5152348603592719004036372838555800),(17,9372067503963463155881),(18,129758144454851),(19,131955624050769),(24,139654084608086),(25,169339421786171),(26,9372067517708633825493),(27,102265856557114),(30,122609909481630),(31,122609909481623),(32,11275534473),(33,13423018121),(34,13423149193),(35,122060489220295),(36,1121528264315855017),(37,255045269985431156882185461785),(38,96718197838023220900528132),(42,13691617436),(44,11275329595),(45,1153058408100077721),(46,131955623936168),(47,12618036865013010325529),(48,128106460676233),(49,13020446866),(50,70730646913609993057812578),(51,8560329705974935371934),(54,169339019132978),(55,7748194931661931064421130797367300),(56,1121523864859648153),(57,1477307135977652241),(61,75263565330331348659011711),(62,117659958763574),(63,1144051208845598904),(64,909835989534924979),(65,628948804481534201180170731545),(67,925737),(69,8634062633576015929516),(70,876585),(72,855786745484230805),(74,15503646883),(75,127248814545915432810823735),(76,9187518980837935956104),(77,7158138430403755819156),(80,151734215417874),(82,75264487762136468056400072),(84,41376886855392946000521438505370574997),(85,75264118741675603815604374),(86,139654084345910),(88,89620667891861),(93,10256777031044749778965),(94,32439284269076),(95,873798943896707223),(96,1121524964774281385),(97,1121523315103834265),(102,9187406393047214530718),(103,1032559564415918351057835573252),(104,1121523315238166681),(105,119858982281279),(107,210560637919257),(108,981902378725998615),(109,15705260141),(113,139650460467263),(114,69823149522985),(120,120410080534685),(124,136905305038960),(127,1387248335421685780),(128,2089172),(129,986405429805514847),(132,69824827285529),(133,17114726512),(134,1148554810352263352),(136,1477228511835529224),(137,508963389319077961),(138,8634040099081110413386),(139,824256599485063327),(140,16175161502),(141,17114677357),(142,15704506477),(145,884772),(150,69826236891198),(153,10805821596),(154,1657434625310335084),(155,17114251318),(157,12214845494),(158,21475221543),(159,17047027771),(163,616563659809352239834249511062),(164,1032209),(167,2621457),(169,1121513418693877913),(171,1144051209046786217),(172,1144051209046663321),(175,8523276308),(176,136903896236219),(178,1679549),(180,1396185707164540963),(181,196819493969961),(183,136903023509662),(184,9187532492732100952104),(185,118761551028279),(186,20805238791),(187,140202699579566),(189,986398282778607765),(190,47832715681817),(192,1058466323318243525),(193,16175128734),(195,8523251547150365376687),(196,72846340961481333518287016),(197,1603389776487792676),(200,210564999995433),(201,3113005),(202,14094645607625941917732),(203,162730472685576),(206,1058467972921122978),(209,1049463522445557957),(215,8670811988391068295322),(216,235231277369251942769885536290),(217,8523710526),(219,71335294173751263377039523),(223,139654621692030),(225,106665178718370),(226,1121523315238051993),(227,1342130966160039973),(228,14020939660391073857581),(229,1441321209710395437),(231,14967029918),(233,70729318639943150436868250),(236,1153061708111732919),(238,1121526613773295805),(239,1053962723623387284),(240,8437762202212180584148362973986820),(241,128654135631912),(242,108207494895616089901555752),(244,119859250716735),(245,777516413555755586005349187610),(246,103366958029716177233043481),(247,139650460352552),(248,4685914399168258334775),(249,9187446933141247565976),(251,17114685598),(253,69520023853916902279889046),(257,1441214006856900640),(261,1121523315305275561),(265,77380144848956864553386152),(267,9372067517708566462633),(268,14698578046),(274,876586),(280,9187518998431061581976),(311,94911081087165177874694162),(315,15435915332),(316,1117021365884354628),(317,71335294344902343807885467),(323,1548474),(324,1144050657008746559),(338,210015244214303),(354,70729171052474814881349786),(357,1540282755446251587),(358,59485042114989304906479123748639342596),(361,1396185707433091094),(366,1053942376886542399),(369,53880633614372),(374,112163609419970),(376,1725010614383083588),(378,1540278906216013846),(380,4685936919366223913033),(389,1080992569067528389),(393,279253416822439958),(395,117658147291287),(406,69825901289545),(408,17115737490069793696729305591088021508),(412,25636626463),(419,1062978719843958959),(424,8670987641972017627331),(428,1121528812796190873),(437,1053962722549629077),(452,9187478466035623321762),(458,1053962723825197208),(466,31133455808773400576704534),(477,999917329071923353),(484,66527030706212),(489,11946778787),(509,986405429940093114),(510,8120950846),(511,10403119253),(513,8633553650940612280350),(519,911158023946464850365177184260),(527,196270409744457),(534,99136086636478845958823961),(535,963886878691418171),(550,762591013505184932004009918468),(558,1441268440266637425),(559,19864559623),(567,1153058408100339881),(568,71032767728592055201939643),(575,23891632173),(577,195720653889581),(580,132507057873052),(604,129207516225731),(608,855786745887121574),(616,9187518984687434784937),(620,14698496159),(629,8707921669113622519971),(638,9445854489604351402137),(659,14647012050793696116740),(660,9445854494552153727129),(661,220455034290180),(663,129207314702495),(664,3481897),(665,2302073),(666,3547457),(669,213308208709636),(671,217706255220740),(673,222654057545732),(676,23575750781114927538028548),(677,2555776747748960717202868393869318),(678,231453774987314),(686,3449113),(687,25636626511),(688,3547417),(693,8485961683952426385438),(694,16624574878776999966588936),(696,3449129),(697,8523817015),(699,3547433),(705,15705210989),(707,1121523864993988761),(708,3449141),(714,3449143),(715,14131205879979477262386),(717,3547447),(719,3416379),(722,2089303612203088261587729672962052),(731,229254751731762),(732,3514711),(736,3449161),(738,3514697),(740,172627486793770),(744,1261055728110739476),(747,3383639),(748,131953610186806),(749,3449175),(757,508958439838654489),(758,3514721),(762,3416421),(763,231460418977890),(779,3481969),(780,210562785607712),(783,3449191),(787,4694622676902870769214268136135798204114452484),(791,3449209),(792,1058466322244468931),(797,20670013481),(799,25636626519),(800,1121523314298650777),(815,139650460352638),(818,7583785001),(822,981884784526155799),(826,15772180658),(834,63477898215835742925400477146015645700),(836,108208232837426736717086790),(840,1720444882952609847),(842,16108044397),(847,1720477324451766366),(849,208924256845950),(851,139654084739231),(855,1603421121025130564),(859,139653681234029),(861,210015244501051),(869,9187320822454331687062),(871,128655075156022),(875,12684984469),(883,7969853728537095381128),(887,23623090193),(893,122060489220291),(897,1058450378587398298),(976,972895730301067417),(978,876589),(979,14462598659850004201478),(980,102265856147493),(982,3113073),(983,210015244214327),(986,4169450606049540890697),(987,66527366266918),(989,3383607),(990,3088695),(991,120410080477333),(993,1062978719374139562),(994,216056987779076),(995,1603409575146987618),(999,3481959),(1000,878301993499820183),(1003,38386899861328254300372996),(1004,25636626479),(1007,876618),(1009,1153058407294771353),(1010,1121518367436087446),(1011,1121528811856789657),(1012,1724912745834659862),(1014,20670013476),(1015,69824827318297),(1016,20669939717),(1023,1612345298024849487),(1024,1612345298024783945),(1029,3383679),(1030,210021083725951),(1033,572013784102264905),(1034,56629412716585),(1035,118761684787223),(1037,3137657),(1041,986406529182982294),(1042,125736255201705019729961010),(1044,1153058408234655928),(1045,1121523864994226360),(1046,3416445),(1047,3121529),(1049,15772115107),(1050,19865600017),(1051,15772082339),(1053,170432825581606),(1054,2523141),(1056,1720444882482847799),(1057,1144046259231064176),(1058,2629753),(1060,1153058409979510985),(1061,3514649),(1062,8523817054),(1063,3416373),(1064,2629941),(1065,1153058409979633880),(1067,69825297080345),(1068,69825297252384),(1069,210015244443710),(1072,196819494158374),(1073,24025817158),(1074,7584145476),(1076,23891599365),(1079,153933305774088),(1081,23892639749),(1082,1585329197550215200),(1086,59380540686404),(1087,210015244501047),(1088,1053962722549907605),(1090,14351958748145626693636),(1091,1144051209113419862),(1092,1477290084553793604),(1094,210571376681067),(1095,991345),(1096,12618036868861838114889),(1098,991340),(1099,227057674674255),(1101,193520355377183),(1103,153933305790472),(1104,21475344409),(1105,3113067),(1106,170428463505430),(1107,170430141227039),(1108,11437373169107428753433),(1109,175924880646176),(1110,12617964804669589348377),(1111,170427993604118),(1112,21475229721),(1114,824256599484973119),(1115,213857025089554),(1117,11806817010670994260027),(1118,884777),(1119,13208332681418425950249),(1124,139654084378682),(1125,1657386792527667248),(1126,202317723697225),(1128,963877533245440151),(1129,175930383753241),(1131,34155032316881648364863492),(1133,14698537114),(1134,1153061707239088287),(1140,1333127614860410888),(1141,15168102547),(1142,572013783833624614),(1145,819742003801809045),(1146,1121528811856781465),(1149,28186763358),(1150,9187564043225441697945),(1151,8670992136225057816730),(1154,118761550553109),(1156,20669980708),(1159,1144051210657792216),(1166,20670750770),(1173,196819494297673),(1174,25636626491),(1175,12101573075742046625860),(1177,14294753301),(1179,986399381552259228),(1181,24696987728),(1182,9187523502580377649304),(1183,3449189),(1185,15168135351),(1189,1035927978377003071),(1190,981904030073552968),(1191,128656686538949),(1193,15705358435),(1198,136903627808916),(1199,12483739699),(1205,1121514519010992287),(1212,8523817047),(1214,34155142983842989260980228),(1218,25502294123),(1219,21475319839),(1225,139652608213087),(1229,25234964698),(1230,229254751731771),(1231,218254668898322),(1233,69822948122649),(1234,1153058408100192409),(1238,1148554810352115913),(1239,999919528095285400),(1240,1121523865061089449),(1242,69824827342873),(1243,1121515067961434281),(1247,1261048030589820950),(1248,15385557452097843511337),(1249,1121513418693992617),(1250,1153058409375523029),(1251,1121514519010205719),(1252,115158154280077014451281970),(1253,13577704460441560686650),(1254,128657827389637),(1256,175936088768574),(1258,12101424440460393652249),(1259,20669980692),(1260,1121518367436087494),(1264,1153058409308414153),(1265,11585555197807559139378),(1267,8523595835),(1269,1540282755446284355),(1270,13624737989),(1271,1144050659156230239),(1273,136901614297225),(1274,9187478464378637303832),(1275,107212853936277),(1284,1896072074280755273),(1285,231454781825065),(1289,28186763326),(1291,127242135901217813786836996),(1294,1396146124410445846),(1295,1058467972921122988),(1299,20670341156),(1303,3416177),(1305,855786745484386458),(1309,14497259541),(1310,1121515067961442473),(1312,8523224525002509721750),(1315,1004406083547381919),(1320,1585314902892421152),(1324,139650796011678),(1325,1612345298024915023),(1332,21476401177),(1338,195717969240100),(1349,130307363242181),(1351,20670423139),(1352,28253388836),(1353,136903627808964),(1358,15503679651),(1359,1153058409979240617),(1361,574473699433001613256558190728),(1362,1603450796698271764),(1365,27717001303),(1368,1396163717401862169),(1369,124808261599429),(1372,226505704210464),(1374,7248166948),(1375,1720571878760570927),(1385,122060489056415),(1391,1441278334797135934),(1396,172627486793754),(1406,1144051210657661112),(1408,14698406047),(1410,139654621692024),(1426,8634076146023091626146),(1433,1017932277471527099),(1435,8707921672961711890605),(1441,122060489162949),(1443,71032361864182091096711346),(1444,1891614110291845214),(1448,986407079945781434)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2227489 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39c37380a70265 0x161a073c25301d2 0x8a43d080e700c2 0x392030c0c704be) (w 0x5b40cb40e58436 0x86c20289c08267 0x50e1e284fa8283 0x26920a2c0c70155)) (q (w 0x29c1cb41518a36 0x9540a581fa82c7 0x8bc0e1417989b6 0x23ac41b8062830b) (w 0x5dc46e816e831b 0x67e07c87168333 0x18a0d0c22d00c5 0x3f403140938126))) (q (q (w 0x28e051806281fb 0x18a064c0c900c5 0x3cc03140f781ee 0x3ce11581a080c7) (w 0x74a0d0c229035d 0x29400140f781ee 0x29608487888007 0xc4a0d2c0f3168d)) (q (w 0xeec3a441a78436 0xda0d4c3d907ba 0xde208874f08fa 0x13943a9800f0e95) (w 0xdc27f86430c5e 0xde208874f08fa 0x4c00283c502ad 0x143a541ab84c2)))) (q (q (q (w 0x1f941f58118835b 0x6b441b88c90192 0x6bc1aa8b50835f 0x140a0d7c1ad0772) (w 0x202c17983ad07b2 0xb84210887d0be6 0x6bc3a7847d1526 0xee43a68755080a)) (q (w 0x6ac03d41af835a 0x271c34f41ab8eaa 0x1f3c2cd86530492 0x1fa434f41b58c0e) (w 0xec41ec80af0377 0x6d443082f313b2 0x1c740b683b901c6 0x1d340d787310356))) (q (q (w 0x6ea0d5c1ad0eaa 0x1cc40b6875501c6 0xd6403d41af8e9a 0x6d612e815680f7) (w 0x6ac3a541bb8e3a 0x70e1ee88fa8357 0x162454889050479 0x1d240c787a90386)) (q (w 0x6ec0d687550356 0x64c328806e8377 0x204c3a2406f8c86 0x6b420281bb0782) (w 0x6ac3a4874d0eaa 0x1d241ee8b490377 0xb320e8c7550356 0x176c30f83a713d6))))) (q (q (q (q (w 0x1b7417d82f903a2 0x1cc43a684050cde 0x1d243aa83dd0376 0x42438441d38356) (w 0x1cc43a4815303ab 0x2dc2d2886083af 0x5ac0d781690172 0x19bc36e85950c3e)) (q (w 0x5b43a4875507ba 0x1c740e8874d0e62 0x6b40e9874503ae 0x2de0dd81ab0eaa) (w 0x2dc05cc0130e95 0x5a606480aa816f 0x2ae20b5c3e31135 0x1c243a48131112e))) (q (q (w 0x2dc22280c3006a 0xf841c185010976 0x34444b87488357 0x1c24405887f0e62) (w 0x2dc4e585eb0c22 0x6ac38e83e10632 0x140407182be8357 0x2a9418d83a6835b)) (q (w 0x1ea404e80af0336 0x100409580eb01d2 0x97c06881a90e92 0xf1438e8045035a) (w 0xc643a380b70186 0x2764170888881d3 0xf641ee87491526 0x3a438481310802)))) (q (q (q (w 0x17b429a816b11ae 0x15c42c485c10bb6 0x185430d861d127e 0xe0c33786dd0d52) (w 0x22c2074c7470356 0x103a075c2090a6a 0x1c7407585f102d6 0xe0c33786dd0d52)) (q (w 0x100455585e481d7 0x111401a874907ba 0x2dc384813101d6 0x6ac1c185010976) (w 0x6b2075c0e90e8e 0x14042f8853502a2 0x3ac061871d0412 0x3ae25d80b70e8e))) (q (q (w 0x19bc36e86a9081d 0x6ac07480eb02d6 0x243a074c7470706 0x3a43a284430782) (w 0x140425d8747016e 0xdec26c803c81d3 0x3ae0c684b906aa 0x2e605c80e90ea9)) (q (w 0xfec1e782d500cd 0xf144fb406789b2 0xb5c074c39b0726 0x29c08a412b926e) (w 0x19c1a182d70736 0x137407580f30256 0x62c1c94067887a 0xdc05b40a7927e)))))) (q (q (q (q (q (w 0x1d2c009875500ce 0x1d1c05c8751016e 0x2a4c2498880806f 0x2dc3a3803712ba) (w 0xde05c87510e96 0x1cc43aa83c503a9 0x5cc3a340678e92 0x1cc43a580130eaa)) (q (w 0xee403340b7806e 0x1d2c0098037016e 0x97c32040378e8e 0x2de52d850280cf) (w 0x1d7a05cc47d0e29 0x11f43bc40eb88fa 0x11f42438402822b 0x54609f80368257))) (q (q (w 0x62e00981610182 0x2e20c6c517027d 0x112c12e814310ae 0x11320cdc5830d2a) (w 0x2ac423e86c10d0e 0xe3432885890b2a 0xa840f88691071e 0x3c4a9819b0d9e)) (q (w 0x66e10e83dd01b6 0x6a61dc89b100f5 0x66c08a80db0182 0x9a4225811b0d6e) (w 0x11f43c540c18d2a 0x304009813e8337 0xf9c00340c181b6 0xf7435b41ab87d6)))) (q (q (q (w 0x1adc4bc801e835b 0xb120d7c6950936 0xaac06d80fb153a 0x60c06080370452) (w 0x1a540d780c1893e 0x3060608694835f 0x10e428280f31169 0x18ac411880b061a)) (q (w 0x45406584e501b6 0x126c35b8183035e 0x306060801f0d2a 0x2bc06389bf0171) (w 0x11e1bb804681e7 0x1adc0d7c2dd0a09 0x18ac405811b0377 0x6ea0e8c0c109d2))) (q (q (w 0x6ee06086950936 0x1adc06081910d9d 0x3c0f186950936 0x6ec0e8801f01b6) (w 0x15b20c8c19b0183 0x145c0d6419b82b6 0x135c44841ad8d2a 0x6ee2c485db046e)) (q (w 0x11f408d80650d6d 0xe7418c80c112a6 0x112c1ac802080cb 0x22fc40b82488043) (w 0xee44a981e302da 0x19408a80c1000a 0x1b3c30f85950322 0x8400986b705ba))))) (q (q (q (q (w 0x19408a83190d2a 0x8606080050026 0x4540608a930009 0x3cc05541d180ca) (w 0xc640da81e303a2 0x30400283b90026 0x842ae8065022a 0x53413e40218ca2)) (q (w 0xb6455980c902ca 0x93c09f80371286 0x2ac00981b5049a 0xee423b800d09f6) (w 0xc640d780c1000a 0x45400986b70042 0x19408a8a9300ca 0x662010c0c1000a))) (q (q (w 0x19628b84a30942 0x4aa010c02101b5 0x254c31987cf1002 0x18ac40587d90182) (w 0xce40c8811b0d6e 0x7c270862b1016 0x8608d86b70042 0x1f642af83390255)) (q (w 0x474270862b1016 0x3ac1e0884881e7 0x3cc00f86950042 0x2a8c02380da823b) (w 0x35402080c1067e 0x1b3c4e184490782 0x26b435b81150212 0x1a5401080eb0b06)))) (q (q (q (w 0x2162020c0f3003e 0x4540d6804106fa 0x8407589ad0d6e 0x1a542c1811d0262) (w 0x36a020c0f3003e 0x7c4ae8a9306d6 0x160c06a804101e6 0x3940a981e28083)) (q (w 0x2e401080eb0536 0x160c08d86b70082 0x1b3a023c0f3003e 0x10405c804711ea) (w 0x8407580f3003e 0x1840f240218d2a 0xf1445e872703de 0x8427f86430c3e))) (q (q (w 0x13ec3f385170896 0xf1412f89a511fa 0x11e45e871a8083 0x1041e280210a52) (w 0x1cdc1ac804680c3 0x18428b87431026 0x101c01088fd0e76 0x18602087330e7a)) (q (w 0x18405cc261008d 0x1f9a030c0410042 0x8402080610172 0x11c007873880c3) (w 0x189c32140b98042 0x1ccc02182fb09fe 0x13ec1dc83c10e6e 0x11c22580b90e76))))))) (q (q (q (q (q (q (w 0x1a9433586d90042 0x132023c0610e0e 0x1e9427f86490a6a 0x12ec010818f0262) (w 0x1c1c33586d90e7a 0x184023826300c2 0x1362088942808f 0x2cca05cc059006d)) (q (w 0x272427f40eb8822 0x1cba079c21b0536 0xbb41cc4115810e 0x1e6a08dc8f30fa2) (w 0x58401b4115822a 0xffc048411d827e 0x47608e87688257 0x1cd415084810365))) (q (q (w 0x1dbc3b48161006e 0x1da43b980050462 0x3e249800e829b 0x4743b48005029a) (w 0x11c208ec3b9077e 0xf5446d80071602 0x20dc0ce80fd0342 0x252c072414d9286)) (q (w 0x19d40a641538e76 0x1214465414d8452 0x26143c14165840a 0x6b60c284dc8333) (w 0x6be3bf88a90e85 0x50a024c0490f11 0x24cc4ea414384be 0xe0c42585c501be)))) (q (q (q (w 0xe4a06fc03b0262 0x282c3214145828a 0x6ce3cb879b0d46 0x1260d980490e5d) (w 0x178426a859b035d 0xbec0b688ad074a 0x5b63bf8743016a 0x5b426984d70095)) (q (w 0xe5a025c7430efe 0xc6c344416d8146 0xb8c2b785ff0266 0x49408d41418282) (w 0x46e1dc89d90762 0xc8c2e3856110dd 0x2a4c4ae82e1013a 0xec17987650e32))) (q (q (w 0x6be39787190eca 0xec409288f312b9 0x6ce1dc81af13b2 0x2d420e8c8750f35) (w 0xb844f686af029a 0x156c2fa87891526 0x6bc1d880af113e 0x1c6401d83b90366)) (q (w 0x6be3b9872f0eca 0x5020d9c0e10155 0x1d943c8815b080a 0x1dcc3978743077e) (w 0x3ac3cb4141835e 0x10f432181891146 0x1d0c1df8115012e 0x3ae32f8141035e))))) (q (q (q (q (w 0x1dcc07580d10289 0x542075c1af077e 0x115402484111286 0x10644a141418286) (w 0x8a433a80e7017e 0xf140a080410cbe 0x1163b9825f008a 0xe4c05184eb05d9)) (q (w 0x11dc3c48025072e 0x190c451879709fe 0xf1408a865f012e 0x9602287430ee6) (w 0x228405980b50a95 0x27c2934045913e 0x1354205853f0476 0x163453a842302ca))) (q (q (w 0x12040ad85fb0c36 0x104431881ac812f 0xc943c882e105e6 0x25c2e2842d064e) (w 0xe0c3328789006e 0x1c0434986cd0f36 0x53432f40978076 0x25c24987910096)) (q (w 0x9438c80eb0efe 0x12e3c487650e5e 0x25e32f814d0f11 0x22c40f3813f0089) (w 0x17b429a8a510582 0x190c32386490aba 0x1c04366813109fe 0x12c010872f0076)))) (q (q (q (w 0x1c643b280eb0efe 0x124c08a4025804a 0x101c05386428077 0xec3cb86b70d46) (w 0x1cbc012815b0782 0xbcc19e403b8ee6 0x1f3c09986890072 0xb8c2c582e10a62)) (q (w 0x1cbc0ad87431212 0x1a022c791080a 0xe1c04881a10556 0x8a41cc834107fe) (w 0x25c35b88bc8097 0xf0408a8449008a 0x94397803b0ee6 0xee0518398804b))) (q (q (w 0x41407883550135 0x2c944e683d4808b 0xb9c4fb8398812f 0x29e00986b8813f) (w 0x1dc03a8845058d 0x257442d86e88167 0xb0c2d5880b123a 0x1d4427821d052a)) (q (w 0x1b9405986fd00ee 0x33c3bd40778292 0x4e420e84810d8a 0x14ec04e895d0fda) (w 0x213c2e482390032 0xa5410e81c900ee 0x6641684ff0b3e 0x20b400c87ad0edd)))))) (q (q (q (q (q (w 0x14ec09c80ce8033 0x1fc43f68a8f02ea 0x8740e48077109e 0x167c14a84ff0b92) (w 0x1aec3288595105a 0x2b7c49588ba817f 0x14d405f81431386 0x1aec32886570c3e)) (q (w 0x124c28089930eea 0x20b427f82950042 0x6a205fc0190896 0x9a405f80cf8896) (w 0x213c01940bf8032 0x24741cb4033817e 0x14ec04788b6817f 0x41c20288690b6e))) (q (q (w 0x2fc1e2803d15be 0x33c35d86570a6a 0x1dc42785f504d2 0x236c00c84930392) (w 0x278c1ec8ae901da 0x13fc0108033043a 0x7bc14a859f105a 0x213c31d850104d2)) (q (w 0x33e00287688067 0x6401084930066 0x1d0a00cc82d09fe 0x221c012808302fa) (w 0x1e6a019c3c50e32 0x6441680330f5a 0x4c427821d017e 0x1e22019c0190432)))) (q (q (q (w 0x1e12073c0330032 0x8401984950902 0xce073882d09fe 0x1fb2073c1c70b91) (w 0x43c07340eb909e 0x7ac04780ef00ae 0x159c2cf821d1146 0x6c2a1857f0a56)) (q (w 0x20b427f81cd00ee 0x172409c805781d6 0x9ba047c0eb0b3e 0x23c02b80010272) (w 0x14ac20e85670b6e 0x20b410e84ff039a 0x3ac00d80770b3e 0x7b402f83308003))) (q (q (w 0x175c45788ad05ea 0x6e17d80b50f76 0x5414b82990a91 0x1c0409888ab14a2) (w 0x1d0c38c86930d9a 0x17942d585851212 0xf0444387650036 0x1d0c34987010772)) (q (w 0x17a200ac7910e32 0x40c09881d11412 0xf043b287910f12 0x1c6400a8083110e) (w 0x560128773078a 0x15e00a82170049 0xe6c0d683550f7d 0x1e240be81810eaa))))) (q (q (q (q (w 0x104402b825d0e86 0x221c1dc80250092 0xf1438c80150782 0x3c05240498ee6) (w 0x5402480830e86 0x1dcc1e288870e32 0x29a42384015804a 0xd5442781ad0b5a)) (q (w 0xffc0ce83d501fe 0xe5c06a809d1066 0x1c62024c14d002a 0x54012804902b2) (w 0x15410881b68093 0x58c05182870912 0x20c05e874280af 0x15c38c8131004a))) (q (q (w 0x1d545a8834d06aa 0x541cb809d0092 0x1e22024c789004a 0x56400a8049072a) (w 0x1263b98025002a 0x1e241c9841f0f8d 0x113c3b28481080a 0x1e6c00a8025006a)) (q (w 0xd63c887730092 0x2743bf85d10e31 0x270c3a18015072e 0x1f8a02bc0250ee6) (w 0x24bc3b280570a36 0x10842fd884b0b8a 0x54012839305c2 0x101401a877f0ee6)))) (q (q (q (w 0x1243cd84810f22 0xd4222890e806b 0x5601280150092 0x1bbc1ee811d0dd1) (w 0x58437640258e02 0x16bc2b88834806b 0x372024c18f029e 0xf740a440578a66)) (q (w 0x1dc30c885a80ef 0x1b9203cc07500f2 0x20e05986fd0772 0x16bc2c480bf0dc9) (w 0x82c36c821b029e 0x1b5405986fd0106 0x30c01a40838092 0x2d400c86d10dba))) (q (q (w 0xa6c16081a70b5a 0x1bf402486d500ea 0x52404186e90166 0x6426886dc806b) (w 0x9403c85e7051a 0x20c37481490a02 0x1b5401a86d90416 0x6605986fd0092)) (q (w 0xee40ab85010291 0x1bf402486d50dca 0x257437240258166 0x16bc2c48239013a) (w 0x97436c821b029e 0x1b5405986fd004a 0x21444eb40258092 0x1b6201aca3b029e)))))))) (q (q (q (q (q (q (q (w 0x4c1e28035036a 0x1bf402486d50dda 0x1437640358166 0x1bf400c86d1006a) (w 0x270c03940358166 0x17a42e081090db2 0x12436a80770dde 0x52401a80250dd2)) (q (w 0x1bf400c86ed000a 0xa42a440198166 0x140a00bc019002e 0xe9a012c7af00fa) (w 0x1ae400986cd07ba 0x218430285b9006b 0x126016802b005e 0x1b24016802f0f6d))) (q (q (w 0x1d630f886080e7 0x47435081b50d49 0x15dc2cd81971076 0xa401788610c0e) (w 0x1b3402486b5005a 0x15a024c073014e 0x15e014802b0262 0x1ce25d80a70a35)) (q (w 0x1af445e84930321 0x3c35040778092 0x1cc36286b900ee 0x13f2039c0490d7a) (w 0x66c3504077888a 0xefc352821b00ee 0xb4014802b01a2 0x1de02486bd00e6)))) (q (q (q (w 0x1cc22289c50d61 0x15d203cc0490d7a 0x214c36288e901be 0x1ab401680290772) (w 0x12435e807313c2 0x1dc34e80790d42 0x29c36640298d62 0xe9c2ed81c2805b)) (q (w 0x1ad4015802f07ba 0xd2014c02d0052 0x5d2015c02b005e 0x117a016c4e70f7a) (w 0x1b2427186330a62 0x15c34e402f8052 0x18ac2eb802a806b 0x1b2406386b509c2))) (q (q (w 0xa436480350052 0xa402b86c88057 0x8a400086a8806b 0xd434e825b1482) (w 0x1af401584e30c5a 0xae01486c90092 0xb4015802f0d41 0x1c9a014c0290d92)) (q (w 0x6429d402b82a6 0xbe00c87c4805b 0x14aa01ac0190a7d 0x643d340498032) (w 0xa429340578052 0x1de014897c80e7 0x1e60148019142d 0x20e00c80290fad))))) (q (q (q (q (w 0x2212047c0290899 0xa40f040a38052 0xa434240a78032 0xa403740b38032) (w 0x64207406f8032 0x6400d40298052 0x27bc00987868033 0xe6c36b8a468037)) (q (w 0x2d600880690382 0xd34381804500a9 0x11607d827f1466 0x3ec14283d301ed) (w 0x2f60c28ad3024e 0x49c092804509b1 0x3ec1e880bd030a 0x7c144812c808b))) (q (q (w 0x8444a879d0036 0xaac16240bd8026 0x3ec03480bd0452 0x11205ec0450022) (w 0x6ac1e840bf8a5e 0x2fc07d8069017a 0x2d402789f6817b 0x114035894f0736)) (q (w 0x2f41e284d9017e 0x25c1c9406b95a6 0x11400880fb00d6 0x270c0214011817e) (w 0x2a405540438132 0x1ae0408184808b 0x28f2040c121028d 0x25e26f875b129a)))) (q (q (q (w 0x129432181990f09 0x275c00a85890a2e 0x2a6105873902be 0x540da815f0e71) (w 0x1e0443287850a2e 0x2574170809d0152 0x1ba054c3b91526 0xbec17c816700ea)) (q (w 0xa740f480970982 0x1ce44da825d051a 0x145c00a89930212 0x2a43ba84050cfe) (w 0x37402f801680eb 0x24fc2ae85db0906 0x81c03b893a80bf 0x17c2d78615058e))) (q (q (w 0x3640d382970532 0x1dd406a867f0e72 0x28bc053405f8262 0x4c402f825d012e) (w 0x19fc03a87850902 0x10a02fc0a90eea 0x28c0164043812a 0x190c0ae81550a9a)) (q (w 0x3040cc8abd080e 0x42400a84a50f06 0x1e1439c821b0cfe 0x1e0402180a90eea) (w 0x292016c0d500be 0x10c39c802d0a2e 0x2a43ba805f0f02 0x1144ae402d81aa)))))) (q (q (q (q (q (w 0x294400b40459526 0x11fc06e88a7143a 0x24fc2ae85950bda 0x11e446686150c36) (w 0x1e0c10d81310f0a 0x42400a84a50936 0x271439c877501b2 0x1d6c06a84450086)) (q (w 0x37202fc02d08de 0xa640c98a51002e 0x18f42f28559052e 0x3640988019034e) (w 0x19fc22589c50eea 0xb4237875b01aa 0x1d602f87810e72 0x80c06e83df002d))) (q (q (w 0x15642418a510802 0x642f985e50b56 0x1ce406a867f0cda 0x1143ba81310706) (w 0x1e0406a80750f0a 0xb4237875b00be 0x1e140898774802f 0x5c12e8a9f1052)) (q (w 0x1014016846f0eb6 0x2a4a00bc05f0f02 0x23343ba86150bee 0x98404b84810f6a) (w 0x1e140618781080a 0x5c38880710896 0x25404c40178ed2 0xb604387848033)))) (q (q (q (w 0x17e00b80870e49 0x1d61ee81bb0385 0x1dd41dc81690725 0x250c3c0841900ea) (w 0x1c940ad875b009a 0x1361148675002e 0xfdc03482ab0101 0x20dc18283890192)) (q (w 0x8a433a8493034a 0x2a440e140698782 0xb84034877502b6 0x112412f89f30096) (w 0x1c9402683c100fe 0x543c28769002e 0x34c072404b80be 0x13600b87250e72))) (q (q (w 0x12c02fc0db1179 0x5400b8725009a 0x1254025c01702a2 0xb400b872500be) (w 0x266c00bc0170e4a 0x1361848350805b 0x5a02fc0110231 0x20cc0ce40698026)) (q (w 0xf74034801480ef 0xc204ac7790103 0x1c8a018c08100d2 0x35c38740698102) (w 0x141403e829b0102 0x2a7c03e829b012f 0x54018816100b6 0x25a04cc0170026))))) (q (q (q (q (w 0x26401b829500b6 0x62c00b8013002a 0xc454f801708b6 0x26601088bc812f) (w 0x23604b808d00d1 0x25e24a8a9f027d 0x1f411185971019 0x541348295012e)) (q (w 0xc41ec84951326 0x58204bc08d012a 0x264c04b803700be 0xc40468095092a) (w 0x1de1ec80768063 0x2541ec888d0a09 0x5403e829b00ee 0x1bec07e408d8026))) (q (q (w 0xf4418b86cb0296 0xf642258071019a 0x2560b089430022 0x23404a809900d1) (w 0xc4009851b00ee 0x112c03889ae80d3 0x146c1ec89c31686 0x1203bc0310026)) (q (w 0xc428d8077001e 0x1a405c40058026 0x160028013002a 0x14019864f0049) (w 0x4c00a8069006e 0x3441184005802e 0xc62408134804b 0x1a610d829b1049)))) (q (q (q (w 0x1a7a03bc0850489 0x4fc01981b50c9e 0xe5a046c01504d2 0x25ac08c40958256) (w 0x113c27a851b012a 0x11a04ac1f3030a 0x1ec04a802101e6 0x13d428d81b5002a)) (q (w 0x26d439b4047889e 0x19442c489d70e0e 0x614095828d0a0e 0xe5c1c9809d05ce) (w 0x11c002808d006e 0x12a023c1b5002a 0x33c1cb839302f6 0x11e06780470097))) (q (q (w 0x267a046c4ad02ed 0x22944508035010a 0x14d431587bb0396 0x18b442782390c6e) (w 0x21c39f40858436 0x26609b80ac812f 0x112c038409d8976 0x6e40d58a1e80e3)) (q (w 0x16439840a3837a 0x984030805f0e86 0x13d4009851b0026 0x3e202fc739078a) (w 0x1c6c27a843d010e 0x29639a83c500b6 0x3405187c30075 0x1cdc01b8833002e))))))) (q (q (q (q (q (q (w 0x1404006c075027e 0x1154030815b0e76 0x22f423b80a50632 0xf1427a805b0e36) (w 0x25a01dc13b0e6a 0x1c6c01d87330892 0x1cd41e2805b09ea 0xf1402f84fa8077)) (q (w 0x34399405b8e6a 0x10f422487430e76 0x11dc367873f0a2e 0xf140ad88bd010e) (w 0x1c6c02d803b0e6a 0x342258098801b 0x4dc023400d80b6 0x1cd41dc800d0077))) (q (q (w 0xbc0ae807880b7 0x101417c805700de 0x19ac4da829f053a 0x4c3a1800d0e0e) (w 0x1f400b87330e76 0xea02dc05b0e6e 0x1cd4006805b0782 0x1cfc00780168077)) (q (w 0x262007c03b013a 0x98c086403b8306 0x1ce202dc00f001a 0x16c09f80370022) (w 0xec007873f0e6a 0xee4025403b813a 0x1cdc006803b0e6a 0x1cec2808319065a)))) (q (q (q (w 0x112449e403b8076 0x3401d87330782 0x4ec39a85d9001e 0x101405b80b2801b) (w 0xee417802c801f 0x12e1bd86a707ed 0x1ca01dc03b1145 0x12543c2405b8442)) (q (w 0x1e0c00b8787111e 0x1aea01dc7890076 0x17e14a881b07fa 0x2132030c08900ed) (w 0x284c0c9829d0106 0xb4316862f105a 0x5c3c3803b0cfe 0xb600a879c802f))) (q (q (w 0x3a201dc0370ea5 0xb02037c4dd05b2 0x1da2039c12f053e 0x30c021407582c2) (w 0x1de1e2816c8087 0x1e622584450005 0x3f203ec31711b5 0x236c07a808780de)) (q (w 0x1f426e86cb0296 0x8a400880cd0286 0x97400b80791056 0x5203cc0751386) (w 0x4c0028021025a 0x104001407d802e 0x52c20d88d10286 0x5e403e828d0982))))) (q (q (q (q (w 0x8a403a84dd0022 0xb12001c079002e 0x5ba020c229030e 0x10403ec2a911b6) (w 0xc20a841301fa 0x8a403a84dd0022 0x68c5494003802e 0x1d426e80031056)) (q (w 0x4c03f8229002e 0x28ca001c01700ea 0x8a400880fd00fa 0x5c045804f013e) (w 0xc12f80750782 0x10405883968083 0x97c1e0808b009e 0x10600b800300ea))) (q (q (w 0xd7c10982f10a11 0xb841768a8b00a6 0x1bc1cd84f109e6 0xffc4ae8005072e) (w 0xaa400388db01ea 0x4c00a8011051a 0x1e4114807509ba 0xc00b804104be)) (q (w 0x9640a580868083 0x4ac4ae80f5062e 0x1374001825f0082 0x77c00b822900ea) (w 0xc12f80410256 0x53400b80750452 0x98c03f4003802e 0xf402283b9012a)))) (q (q (q (w 0x104400880130006 0xf541aa81ad00ee 0x4c001800b07a2 0x7dc52c400b9066) (w 0x2e0058016807b 0x2c001811f0079 0x19d404982848017 0x106048809a807b)) (q (w 0x2bf2004c04f0011 0xec41d680e1011a 0xe4c4ae82d507fe 0xa0400484890772) (w 0x119c23481dd035a 0x2cda004c3b90016 0xf426d818505ae 0x2c0dc839312ba))) (q (q (w 0xf600488330772 0x19d420b834b04f5 0x218c015404f8126 0x140c1ac86510c3e) (w 0xf6404680150096 0xc3400380c50fca 0xd1c1ea89f705e6 0xba41a5806b009a)) (q (w 0x13c0018675082e 0x2401e805512ba 0x23fc0d6402b9066 0x13c015804b830a) (w 0x2c01e805512ba 0x46a004c0091066 0x14417382d502c6 0x12a015c3b90726)))))) (q (q (q (q (q (w 0x20cc004802b00c6 0x5a004c00b0006 0x73c0ce400b8026 0x20cc00480170022) (w 0xc2c549400980ea 0x2403a851b138a 0x32008c0170026 0xc032801502e6)) (q (w 0x4600880750772 0xc006829b0259 0x4400280090042 0x26005802c8007) (w 0x112001c4df0006 0xee41cb8a930366 0x5c428b81d88023 0xdc13b881503de))) (q (q (w 0x1d72015c23f0006 0xac3938713137e 0x2a4c17080ab015e 0xdc000855b04be) (w 0x20a2008c0110006 0xc01b8011031a 0x184c0184011819e 0xae00180370066)) (q (w 0x1d844df80010ab5 0xc01b872b033e 0x2ac05780110056 0x542008c3b90726) (w 0xda018c00b0006 0xce002800313ce 0xf600a81b50772 0x1c401983b9008d)))) (q (q (q (w 0x33c00580150062 0xc03d8032808b 0xce0228043002a 0x144fa83bf00d1) (w 0x234c35d885b07b2 0xa542d6864f13a2 0xc01b80330002 0xc01b813f002a)) (q (w 0xf401840338016 0x1624036403d8016 0x4c2178014808b 0xc01b8067002e) (w 0x4440144013807a 0x17b400c816b0072 0x194c32a85c10c2e 0x5402c86bb0ca2))) (q (q (w 0x1dbc0138003006e 0x4c3ab86770066 0x2c01e87670102 0x172009c03d019e) (w 0xef44db80330006 0x55a00cc0130eae 0xee4018825d0016 0x1dba00cc0130032)) (q (w 0x4c019802b0022 0x4600c83190856 0x4c2158023019d 0x46005801104ba) (w 0x5200cc0330215 0x10c39580191346 0xdc3c6819f0ede 0x6600880330006))))) (q (q (q (q (w 0x9422e80450b5d 0xf43b5821d01a2 0xc01b80110032 0x209400440118026) (w 0xee44af84df0002 0x340018037051e 0x6608080138022 0x71438680d71259)) (q (w 0x4c00c801501c6 0xc01b8011001a 0x56009876b0062 0x4c00a842b019d) (w 0xe34204899c8027 0x1fbc420864f011e 0x257c11c8061107a 0xdc2c4828f0b2a))) (q (q (w 0x56008800d0006 0x261c05d802f0aad 0x1a4432b80d70a6a 0x5741478239107a) (w 0xdc16985890fda 0x34001895f0b2a 0x4c00280150022 0xc01b828f1426)) (q (w 0x137c0048011001a 0x9e2002c1bf0007 0xc3c740098006 0x46001877c801b) (w 0x1e52009c0030e81 0xc34740158006 0x8e001872c8033 0xa22012c0031609)))) (q (q (q (w 0xc00f40278006 0xe001801a803f 0xba00dc3cf002d 0xd5400b401d803a) (w 0xae1f380168053 0x5a018c353002d 0x3ec00b403387d6 0xe61e88016806f)) (q (w 0x4a00bc3d5002d 0xac003403d93ae 0xc400d402b8066 0x10e03080a08037) (w 0x16a022c0370231 0xdc0034047843e 0xac00dc01b0072 0x225424980208097))) (q (q (w 0x20c165877a809b 0xd402583c9008e 0x12a45138237032a 0x213c298880b0bae) (w 0x18cc3158021090e 0x138c0ad88bd0c5a 0x13434588430e56 0xaac08b8128806b)) (q (w 0x8a401b80cb0066 0x6a019c17f0306 0x12a412c804b007e 0xa340bf8229094e) (w 0x284c3a8873f0042 0x18bc02f8573112a 0x6e01a804d09c6 0x223c00d804d0f35))))))))) (q (q (q (q (w 0xa7c509401b8016 0x18cc3e7862f001e 0x20b40c9862b1016 0x212007c4e30c5a) (w 0x6f43a18285051a 0x18b400087550342 0x49c38180408043 0x840158007007e)) (q (w 0xe40148031030a 0x1a8c3aa8045002e 0x20b4439800f0002 0x6c271862d0bea) (w 0xa742af856a800f 0x202c50981930672 0x18b4315862f105a 0x6c003879109c6))) (q (q (w 0x20b40c980b2800f 0x1420280b70672 0x18ac40586330f9e 0x138c31685f510e6) (w 0x1e32002c01b000e 0x6c0038005111e 0x121c01740058016 0x57449f801c800f)) (q (w 0x1c27f81230c86 0x2afc15280570032 0x42ff864f016e 0xba000c4050076) (w 0x11401c40078326 0x3e016850307b2 0x9c01e88a10085 0x12c02281a10026)))) (q (q (q (w 0x14d40c980490aa6 0x195c2c48595105a 0x6400786510c9e 0x2afc0d88502801f) (w 0x18f40aa861f1016 0x1e943ef82250c86 0x5400484ff0246 0x4134800f003e)) (q (w 0x6002802d001a 0x8c01980270a09 0xec249801f117a 0x14000802d125a) (w 0x228c24980148013 0x193c004400f905a 0x60028001001e 0x15c14e813d11d9))) (q (q (w 0x14d43ff800700e6 0x193c32b861f105a 0x1e20285030ca2 0x26008863f0059) (w 0x34004800f0c9d 0x40018011000e 0x94002802d0032 0xb000a)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2341 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2227489 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z1163,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3787⟩,⟨(R u71 (R u70 Z345 70) 71),(R Z1478 u125 125),(R u62 (R u50 Z2764 50) 62),(R Z3922 u45 45)⟩,⟨(R u70 Z664 70),Z1774,Z3211,Z4013⟩,⟨Z935,(R u48 Z2019 48),Z3545,(R Z4134 u45 45)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 (R u26 Z1226 26) 57),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3835⟩,⟨(R (R Z443 u14 14) u42 42),Z1547,(R u119 Z2840 119),Z3945⟩,⟨(R u71 Z727 71),(R Z1821 u44 44),Z3318,(R Z4037 u42 42)⟩,⟨Z988,(R (R Z2191 u44 44) u59 59),Z3593,Z988⟩⟩,⟨⟨Z188,Z1339,Z2680,Z3875⟩,⟨Z504,(R (R u32 (R (R Z1610 u28 28) u30 30) 32) u64 64),(R (R (R Z2884 u52 52) u55 55) u64 64),Z3969⟩,⟨(R u65 Z824 65),Z1851,Z3376,Z4074⟩,⟨(R Z1053 u69 69),Z2263,Z3654,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z303 71),Z1421,(R (R Z2721 u55 55) u61 61),Z3902⟩,⟨Z556,Z1693,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3991⟩,⟨(R (R Z895 u90 90) u114 114),(R u70 Z1950 70),Z3439,Z4109⟩,⟨Z1110,(R u48 Z2390 48),Z3724,Z1110⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1181 32),(R u57 (R u50 Z2496 50) 57),Z3801⟩,⟨(R u1 Z376 1),(R (R (R Z1530 u90 90) u96 96) u126 126),Z2782,Z3930⟩,⟨(R u7 Z688 7),Z1783,(R (R (R Z3236 u55 55) u59 59) u64 64),Z4018⟩,⟨Z945,(R Z2059 u112 112),Z3566,(R Z4139 u45 45)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z1255 121),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3854⟩,⟨(R Z468 u90 90),Z1571,(R u119 Z2845 119),Z3951⟩,⟨Z735,Z1828,Z3323,Z4043⟩,⟨Z1002,Z2203,Z3613,Z1002⟩⟩,⟨⟨(R u70 Z271 70),(R (R Z1347 u28 28) u59 59),Z2690,Z3879⟩,⟨Z516,Z1640,(R u119 Z2892 119),Z3973⟩,⟨(R u65 Z832 65),Z1883,Z3384,Z4080⟩,⟨(R u6 Z1067 6),(R Z2270 u112 112),Z3663,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 Z311 71),Z1428,(R u119 Z2730 119),Z3906⟩,⟨Z578,Z1724,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z3995⟩,⟨Z900,(R u7 Z1973 7),Z3500,(R (R Z4114 u42 42) u45 45)⟩,⟨(R u7 Z1122 7),Z2420,Z3760,(R u7 Z1122 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1202,(R u121 Z2525 121),Z3826⟩,⟨(R u65 Z396 65),(R u32 Z1536 32),(R (R Z2804 u114 114) u126 126),Z3934⟩,⟨(R u7 Z703 7),Z1794,Z3247,(R Z4023 u45 45)⟩,⟨Z952,(R (R Z2086 u42 42) u45 45),Z3572,Z4157⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1261 121),(R (R Z2618 u52 52) u59 59),Z3861⟩,⟨Z478,Z1576,(R u119 Z2850 119),(R Z3957 u42 42)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1839,Z3335,Z4063⟩,⟨(R Z1025 u5 5),(R (R Z2220 u105 105) u123 123),Z3617,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1370 u123 123),(R Z2694 u114 114),Z3883⟩,⟨Z525,(R u1 Z1650 1),Z2911,Z3979⟩,⟨Z845,Z1890,Z3415,Z4086⟩,⟨(R u70 Z1089 70),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3690,(R u70 Z1089 70)⟩⟩,⟨⟨Z315,Z1457,(R u119 Z2742 119),Z3912⟩,⟨Z610,(R Z1744 u114 114),Z3097,Z4003⟩,⟨Z916,(R u71 Z1997 71),Z3510,(R Z4120 u42 42)⟩,⟨(R u71 Z1142 71),Z2425,Z3764,(R u71 Z1142 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1216,(R u121 Z2532 121),Z3830⟩,⟨(R u65 Z411 65),(R u32 Z1540 32),(R u119 Z2836 119),Z3941⟩,⟨(R u71 Z720 71),Z1799,(R (R (R Z3313 u96 96) u112 112) u126 126),Z4031⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z2167 u105 105) u122 122),Z3578,Z4162⟩⟩,⟨⟨Z141,(R (R (R (R u26 Z1292 26) u28 28) u30 30) u58 58),(R u119 Z2639 119),Z3866⟩,⟨Z493,(R Z1584 u96 96),(R u119 Z2858 119),(R Z3961 u45 45)⟩,⟨(R u1 Z798 1),Z1847,Z3351,(R Z4068 u45 45)⟩,⟨Z1039,Z2252,Z3629,Z1039⟩⟩,⟨⟨(R u7 Z296 7),(R Z1374 u123 123),(R Z2699 u114 114),Z3896⟩,⟨(R (R Z550 u28 28) u44 44),(R u65 Z1676 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3985⟩,⟨(R u50 Z858 50),(R u70 Z1935 70),Z3432,Z4103⟩,⟨(R u70 Z1100 70),Z2382,Z3718,(R u70 Z1100 70)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1468,(R u50 Z2754 50),(R Z3918 u42 42)⟩,⟨Z619,Z1752,(R (R Z3101 u122 122) u123 123),Z4007⟩,⟨Z928,(R u119 (R u71 Z2003 71) 119),Z3517,Z4127⟩,⟨(R u119 (R u71 Z1152 71) 119),(R Z2433 u112 112),Z3780,(R u119 (R u71 Z1152 71) 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u32 Z1172 32),Z2488,Z3789⟩,⟨Z368,(R Z1479 u125 125),(R u50 Z2766 50),Z3927⟩,⟨(R u70 Z670 70),Z1775,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64),Z4014⟩,⟨Z937,(R u48 Z2028 48),Z3546,(R Z4135 u45 45)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1229 57),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3837⟩,⟨Z451,Z1549,(R u119 Z2841 119),Z3946⟩,⟨(R u71 Z729 71),(R (R Z1823 u44 44) u52 52),Z3319,Z4038⟩,⟨Z998,(R (R Z2193 u44 44) u59 59),Z3596,Z998⟩⟩,⟨⟨Z189,(R (R Z1344 u28 28) u59 59),Z2681,Z3876⟩,⟨Z506,(R (R u32 (R Z1611 u30 30) 32) u64 64),(R (R Z2885 u52 52) u64 64),Z3970⟩,⟨(R u65 Z826 65),Z1852,Z3378,Z4076⟩,⟨(R Z1056 u69 69),Z2264,Z3656,(R Z1056 u69 69)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1422 u90 90) u96 96),(R (R Z2722 u55 55) u61 61),Z3903⟩,⟨Z561,(R u50 Z1696 50),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3992⟩,⟨(R (R Z896 u90 90) u114 114),(R Z1952 u110 110),Z3441,Z4110⟩,⟨(R u7 Z1113 7),(R u48 Z2392 48),Z3756,(R u7 Z1113 7)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1186,(R u57 (R u50 Z2497 50) 57),Z3803⟩,⟨(R u1 Z379 1),(R (R (R Z1533 u90 90) u96 96) u126 126),Z2783,Z3931⟩,⟨(R u7 Z694 7),Z1784,(R (R (R Z3237 u55 55) u59 59) u61 61),Z4020⟩,⟨Z947,(R Z2061 u112 112),Z3568,Z4153⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1257 121),Z2594,Z3858⟩,⟨(R Z472 u90 90),Z1572,(R u119 Z2846 119),Z3952⟩,⟨Z739,Z1829,Z3327,Z4044⟩,⟨Z1003,Z2214,Z3614,Z1003⟩⟩,⟨⟨(R u70 Z272 70),Z1349,Z2691,Z3880⟩,⟨Z519,(R u1 Z1644 1),(R u119 Z2893 119),Z3974⟩,⟨(R u65 Z834 65),Z1884,Z3386,(R Z4081 u45 45)⟩,⟨(R u6 Z1069 6),(R Z2274 u112 112),Z3665,(R u6 Z1069 6)⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1450 u30 30) u61 61),Z2732,Z3909⟩,⟨Z579,Z1730,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3996⟩,⟨Z905,(R u7 Z1976 7),Z3501,(R Z4117 u42 42)⟩,⟨(R u7 Z1124 7),Z2421,Z3761,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1210 u96 96),(R u121 Z2528 121),Z3827⟩,⟨(R u65 Z399 65),(R u32 Z1537 32),(R u119 Z2833 119),Z3937⟩,⟨(R u7 Z706 7),Z1795,(R u119 Z3257 119),Z4026⟩,⟨(R Z972 u28 28),(R (R (R Z2164 u105 105) u110 110) u122 122),Z3574,Z4158⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1263 u90 90),(R (R (R Z2619 u52 52) u55 55) u59 59),Z3862⟩,⟨Z481,Z1578,(R u119 Z2855 119),(R Z3958 u42 42)⟩,⟨(R (R Z789 u96 96) u112 112),Z1840,Z3337,Z4065⟩,⟨(R Z1027 u5 5),(R Z2221 u123 123),Z3618,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1371 u123 123),(R Z2695 u114 114),Z3884⟩,⟨Z526,Z1661,(R u57 Z2926 57),Z3980⟩,⟨(R u26 Z847 26),Z1892,Z3417,Z4087⟩,⟨(R u70 Z1091 70),(R (R Z2326 u110 110) u125 125),Z3703,(R u70 Z1091 70)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1460,Z2745,Z3915⟩,⟨Z612,Z1746,Z3098,Z4004⟩,⟨Z919,(R u71 Z1999 71),Z3512,(R Z4122 u42 42)⟩,⟨(R u71 Z1144 71),Z2427,Z3775,(R u71 Z1144 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 (R u26 Z1220 26) 57),(R Z2537 u114 114),Z3831⟩,⟨(R Z417 u105 105),(R u32 Z1541 32),(R u119 Z2837 119),Z3942⟩,⟨(R u71 Z721 71),Z1803,(R (R (R Z3314 u96 96) u112 112) u126 126),Z4033⟩,⟨(R (R Z977 u28 28) u52 52),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3579,Z4164⟩⟩,⟨⟨Z161,(R (R (R u26 Z1293 26) u28 28) u58 58),(R Z2644 u123 123),Z3868⟩,⟨Z496,(R Z1585 u96 96),Z2859,(R Z3962 u45 45)⟩,⟨(R u1 Z804 1),Z1848,Z3372,Z4071⟩,⟨Z1041,Z2253,Z3632,Z1041⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1409,Z2700,Z3897⟩,⟨(R (R Z551 u28 28) u44 44),(R u65 Z1679 65),(R u121 Z2943 121),Z3986⟩,⟨(R u50 (R u26 Z860 26) 50),(R u70 Z1938 70),Z3433,(R Z4104 u45 45)⟩,⟨(R u70 Z1102 70),(R u48 Z2387 48),Z3719,(R u70 Z1102 70)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1471,(R u62 Z2755 62),Z3919⟩,⟨Z622,Z1754,(R (R Z3102 u122 122) u123 123),Z4008⟩,⟨Z929,(R u119 (R u71 Z2004 71) 119),Z3521,Z4128⟩,⟨(R u71 Z1153 71),(R u48 (R u46 Z2437 46) 48),Z3782,(R u71 Z1153 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1176,(R u57 (R u50 Z2490 50) 57),Z3791⟩,⟨(R u1 Z370 1),(R Z1480 u125 125),(R u62 Z2768 62),Z3928⟩,⟨(R u70 Z676 70),Z1777,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64),Z4015⟩,⟨Z939,(R Z2034 u38 38),Z3563,(R Z4136 u45 45)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1231 57),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3839⟩,⟨Z454,Z1550,(R u119 Z2843 119),Z3949⟩,⟨(R u71 Z730 71),(R (R Z1824 u44 44) u52 52),Z3320,(R Z4039 u45 45)⟩,⟨Z1000,(R (R Z2194 u44 44) u59 59),Z3609,Z1000⟩⟩,⟨⟨Z190,(R (R Z1345 u28 28) u59 59),Z2682,Z3877⟩,⟨Z507,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u119 Z2886 119),Z3971⟩,⟨(R u65 Z828 65),(R (R (R Z1874 u5 5) u38 38) u45 45),Z3380,Z4078⟩,⟨Z1057,Z2265,Z3658,Z1057⟩⟩,⟨⟨(R u71 Z309 71),(R (R Z1423 u90 90) u96 96),(R Z2725 u61 61),Z3904⟩,⟨Z569,(R (R Z1715 u38 38) u42 42),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z3993 u42 42)⟩,⟨(R (R Z897 u90 90) u114 114),(R u7 Z1962 7),Z3445,Z4112⟩,⟨(R u7 Z1116 7),Z2399,Z3758,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1190,(R u57 Z2499 57),Z3806⟩,⟨(R u1 Z383 1),Z1534,(R (R Z2800 u114 114) u126 126),Z3932⟩,⟨(R u7 Z697 7),Z1786,(R u119 Z3245 119),(R Z4021 u42 42)⟩,⟨Z950,(R u57 Z2078 57),Z3569,Z4154⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1258 121),(R (R (R Z2615 u52 52) u55 55) u59 59),Z3859⟩,⟨(R Z473 u90 90),Z1573,(R u119 Z2847 119),Z3955⟩,⟨(R u48 Z746 48),Z1833,Z3331,Z4045⟩,⟨Z1004,(R (R Z2217 u105 105) u123 123),Z3615,Z1004⟩⟩,⟨⟨(R u70 Z273 70),Z1351,Z2692,Z3881⟩,⟨Z521,(R u1 Z1647 1),(R u119 Z2894 119),Z3977⟩,⟨(R u65 Z837 65),Z1886,Z3388,Z4084⟩,⟨(R u6 Z1076 6),Z2317,Z3668,(R u6 Z1076 6)⟩⟩,⟨⟨(R u71 Z313 71),(R (R Z1451 u30 30) u61 61),(R u119 Z2738 119),Z3910⟩,⟨Z580,(R Z1742 u114 114),Z3095,(R Z3997 u45 45)⟩,⟨Z907,(R u71 Z1988 71),Z3508,(R Z4118 u42 42)⟩,⟨(R u7 Z1127 7),Z2422,Z3762,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨Z35,(R Z1213 u96 96),(R u121 Z2529 121),Z3828⟩,⟨(R u65 Z402 65),(R u32 Z1538 32),(R u119 Z2834 119),Z3938⟩,⟨(R u71 Z714 71),Z1797,(R (R Z3260 u123 123) u125 125),Z4027⟩,⟨(R (R Z973 u28 28) u52 52),(R (R Z2165 u105 105) u110 110),Z3575,Z4159⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u26 Z1277 26),(R u119 Z2621 119),Z3863⟩,⟨Z484,Z1579,(R u119 Z2856 119),Z3959⟩,⟨Z792,Z1841,Z3339,(R Z4066 u42 42)⟩,⟨Z1035,(R (R Z2222 u105 105) u123 123),Z3619,Z1035⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1372 u123 123),(R Z2696 u114 114),Z3885⟩,⟨Z527,(R u65 Z1670 65),(R u57 Z2927 57),Z3981⟩,⟨(R u50 (R u26 Z854 26) 50),Z1895,Z3422,Z4089⟩,⟨(R u70 Z1095 70),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3706,(R u70 Z1095 70)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1462,(R Z2751 u125 125),Z3916⟩,⟨Z616,Z1748,(R (R Z3099 u122 122) u123 123),Z4005⟩,⟨Z923,(R u119 (R u71 Z2000 71) 119),Z3514,(R Z4123 u45 45)⟩,⟨(R u119 (R u71 Z1146 71) 119),(R Z2430 u112 112),Z3776,(R u119 (R u71 Z1146 71) 119)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 (R u26 Z1223 26) 57),(R u50 Z2548 50),Z3832⟩,⟨Z421,(R u32 Z1543 32),(R u119 Z2838 119),Z3943⟩,⟨(R u71 Z723 71),Z1812,(R (R (R Z3316 u96 96) u112 112) u126 126),Z4034⟩,⟨Z984,Z2170,Z3589,Z4166⟩⟩,⟨⟨Z164,(R (R (R (R u26 Z1295 26) u28 28) u30 30) u58 58),Z2678,Z3873⟩,⟨Z500,(R u32 Z1595 32),(R (R (R Z2880 u52 52) u55 55) u64 64),Z3967⟩,⟨(R u1 Z806 1),Z1849,Z3373,Z4072⟩,⟨Z1045,Z2257,Z3635,Z1045⟩⟩,⟨⟨(R u71 Z301 71),Z1410,Z2707,Z3900⟩,⟨(R (R Z552 u28 28) u44 44),(R u65 Z1682 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z3987⟩,⟨(R u50 (R u26 Z863 26) 50),(R u70 Z1941 70),Z3434,Z4107⟩,⟨(R u70 Z1103 70),(R u48 Z2388 48),Z3721,(R u70 Z1103 70)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1476 u125 125),(R u62 (R u50 Z2758 50) 62),Z3920⟩,⟨Z625,Z1760,(R Z3103 u123 123),Z4009⟩,⟨Z931,Z2011,Z3522,Z4129⟩,⟨(R u119 (R u71 Z1155 71) 119),(R u48 (R u46 Z2439 46) 48),Z3784,(R u119 (R u71 Z1155 71) 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1178 32),(R u57 (R u50 Z2493 50) 57),Z3792⟩,⟨(R u1 Z373 1),(R (R (R Z1529 u90 90) u96 96) u126 126),(R u62 (R u50 Z2771 50) 62),Z3929⟩,⟨Z686,Z1780,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4017⟩,⟨Z942,Z2043,Z3564,(R Z4137 u45 45)⟩⟩,⟨⟨Z88,(R u57 Z1234 57),(R (R u50 Z2566 50) u58 58),Z3840⟩,⟨Z460,Z1560,(R u119 Z2844 119),Z3950⟩,⟨(R u71 Z732 71),(R (R Z1825 u44 44) u52 52),Z3321,Z4042⟩,⟨Z1001,(R (R Z2195 u44 44) u59 59),Z3610,Z1001⟩⟩,⟨⟨(R (R (R u6 (R Z264 u5 5) 6) u14 14) u38 38),(R (R Z1346 u28 28) u59 59),Z2683,Z3878⟩,⟨Z510,(R (R u32 (R (R Z1613 u28 28) u30 30) 32) u64 64),(R u119 Z2890 119),Z3972⟩,⟨(R u65 Z830 65),Z1880,Z3382,(R Z4079 u42 42)⟩,⟨(R u6 Z1063 6),Z2269,Z3660,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z310 71),(R (R Z1424 u90 90) u96 96),(R u119 Z2727 119),Z3905⟩,⟨Z577,Z1721,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z3994 u42 42)⟩,⟨Z898,(R u7 Z1965 7),Z3446,(R Z4113 u42 42)⟩,⟨(R u7 Z1118 7),Z2419,Z3759,(R u7 Z1118 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1196,(R u57 Z2502 57),Z3823⟩,⟨(R u1 Z386 1),(R u32 Z1535 32),(R (R Z2801 u114 114) u126 126),Z3933⟩,⟨(R u7 Z700 7),Z1789,(R u119 Z3246 119),Z4022⟩,⟨Z951,(R u57 Z2080 57),Z3570,Z4155⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1260 121),(R (R (R Z2616 u52 52) u55 55) u59 59),Z3860⟩,⟨Z474,Z1575,(R u119 Z2849 119),Z3956⟩,⟨(R u48 (R u32 Z749 32) 48),Z1835,Z3333,Z4047⟩,⟨Z1022,(R (R Z2219 u105 105) u123 123),Z3616,Z1022⟩⟩,⟨⟨(R u70 Z277 70),Z1354,Z2693,Z3882⟩,⟨Z522,(R u1 Z1649 1),(R u119 Z2895 119),Z3978⟩,⟨Z840,Z1889,Z3412,Z4085⟩,⟨(R u70 Z1086 70),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3670,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1453 u30 30) u61 61),(R u119 Z2739 119),Z3911⟩,⟨(R (R (R Z602 u5 5) u14 14) u45 45),(R Z1743 u114 114),Z3096,(R Z3998 u45 45)⟩,⟨Z913,(R u119 (R u71 Z1994 71) 119),Z3509,(R Z4119 u42 42)⟩,⟨(R u71 Z1139 71),Z2424,Z3763,(R u71 Z1139 71)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z1214 u96 96),(R u121 Z2531 121),Z3829⟩,⟨(R u65 Z405 65),(R u32 Z1539 32),(R u119 Z2835 119),Z3940⟩,⟨(R u71 Z717 71),Z1798,Z3295,Z4028⟩,⟨(R (R Z975 u28 28) u52 52),(R (R (R Z2166 u105 105) u110 110) u122 122),Z3577,Z4161⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u26 Z1291 26) u28 28) u30 30) u58 58),Z2624,Z3864⟩,⟨Z490,(R Z1581 u96 96),(R u119 Z2857 119),Z3960⟩,⟨(R u1 Z795 1),Z1846,Z3341,Z4067⟩,⟨Z1037,Z2251,Z3620,Z1037⟩⟩,⟨⟨(R u7 Z295 7),(R Z1373 u123 123),(R Z2697 u114 114),Z3886⟩,⟨Z528,(R u65 Z1673 65),(R u57 Z2928 57),Z3982⟩,⟨(R u26 Z856 26),(R Z1901 u69 69),Z3424,(R Z4102 u42 42)⟩,⟨(R u70 Z1097 70),(R (R Z2328 u105 105) u125 125),Z3716,(R u70 Z1097 70)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1466,Z2753,(R Z3917 u42 42)⟩,⟨Z618,Z1751,(R (R Z3100 u122 122) u123 123),Z4006⟩,⟨Z926,(R u71 Z2002 71),Z3515,Z4126⟩,⟨(R u71 Z1150 71),(R Z2432 u112 112),Z3778,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 (R u26 Z1225 26) 57),(R u50 Z2560 50),Z3833⟩,⟨(R u26 Z424 26),(R u32 Z1544 32),(R u119 Z2839 119),Z3944⟩,⟨(R u71 Z726 71),(R (R Z1820 u44 44) u52 52),Z3317,Z4036⟩,⟨Z985,Z2185,Z3591,Z985⟩⟩,⟨⟨Z187,Z1322,Z2679,Z3874⟩,⟨Z503,(R (R u32 (R (R Z1609 u28 28) u30 30) 32) u64 64),(R (R (R Z2881 u52 52) u55 55) u64 64),Z3968⟩,⟨(R u1 Z811 1),Z1850,Z3375,Z4073⟩,⟨Z1048,Z2259,Z3641,Z1048⟩⟩,⟨⟨(R u71 Z302 71),Z1411,Z2710,Z3901⟩,⟨(R (R Z553 u28 28) u44 44),(R Z1687 u105 105),Z3052,Z3988⟩,⟨Z872,(R u70 Z1944 70),Z3437,Z4108⟩,⟨Z1105,(R u48 Z2389 48),Z3722,Z1105⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1477 u125 125),(R u50 Z2760 50),(R Z3921 u45 45)⟩,⟨(R Z627 u69 69),Z1763,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z4010⟩,⟨Z933,(R u48 Z2016 48),Z3524,Z4131⟩,⟨(R u119 (R u71 Z1156 71) 119),(R u48 (R u46 Z2450 46) 48),Z3786,(R u119 (R u71 Z1156 71) 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
