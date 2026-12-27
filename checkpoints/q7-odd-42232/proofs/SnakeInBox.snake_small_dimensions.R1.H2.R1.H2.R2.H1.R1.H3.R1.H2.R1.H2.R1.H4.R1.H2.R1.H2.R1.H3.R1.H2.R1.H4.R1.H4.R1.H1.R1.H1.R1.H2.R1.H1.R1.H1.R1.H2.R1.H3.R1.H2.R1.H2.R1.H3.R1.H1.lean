import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2108816 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473751) (lf 286725) (lf 286725)) (lf 127005875314855) (lf 118211393167559) (lf 131407546245291)) (node (node (lf 1695879) (lf 3408255) (lf 1695879) (lf 1695879)) (lf 3288719399) (lf 100344827939109294114947140) (lf 140203773452495)) (node (node (lf 1253401) (lf 12215001142) (lf 1253401) (lf 1253401)) (lf 101717107957927) (lf 136903762043093) (lf 140754603065534)) (node (node (lf 4228112411) (lf 119860189937736) (lf 4228112411) (lf 4228112411)) (lf 69823216705583) (lf 6913024035) (lf 3309863))) (node (node (node (lf 172037) (lf 3391845) (lf 172037) (lf 172037)) (lf 101716705222821) (lf 1477220814650114056) (lf 62129722712109)) (node (node (lf 1812111379) (lf 1736837) (lf 1812111379) (lf 1812111379)) (lf 16040452267) (lf 7449731147) (lf 132507192107241)) (node (node (lf 7969714099905612644488) (lf 16643981329) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717040758936) (lf 6241869899) (lf 3293443)) (node (node (lf 270365) (lf 131955757547606) (lf 270365) (lf 270365)) (lf 4228358193) (lf 195720318058532) (lf 3375413))) (node (node (node (lf 40134926082057) (lf 3195245) (lf 40134926082057) (lf 40134926082057)) (lf 10994736881380318609451) (lf 128107668971721) (lf 69826572574827)) (node (node (lf 1946361877) (lf 1187975) (lf 1946361877) (lf 1946361877)) (lf 1080961229026328720) (lf 62127843418185) (lf 203416228479026)) (node (node (lf 102815008776339) (lf 100066832859176) (lf 102815008776339) (lf 102815008776339)) (lf 105015911276715) (lf 1567303803656044572) (lf 3260685)) (node (node (lf 15235080355) (lf 139654083887216) (lf 15235080355) (lf 15235080355)) (lf 97322144410151951708749891) (lf 127008828350631) (lf 3309887))) (node (node (node (lf 1679505) (lf 3473779) (lf 1679505) (lf 1679505)) (lf 7315267629) (lf 120410416439491) (lf 110621361578709332299202606)) (node (node (lf 47832447049751) (lf 14630838362) (lf 47832447049751) (lf 47832447049751)) (lf 837769598262853778) (lf 121510330671253) (lf 140754200232120)) (node (node (lf 85837127663781805736280084) (lf 126456051843126) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 499741) (lf 1040463) (lf 3375385)) (node (lf 56627600613411) (lf 918844288368394372) (lf 136904835670185) (lf 3375433)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 127007486173379) (lf 131407411962059)) (node (node (lf 927837191354318982) (lf 1187845) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228243499) (lf 15906480331) (lf 8855513644349823500462)) (node (node (lf 1261021641035644936) (lf 1736721) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107859607) (lf 136903762043033) (lf 17249067257)) (node (node (lf 516127) (lf 136352864600136) (lf 516127) (lf 516127)) (lf 105015911309487) (lf 15504007363) (lf 3457321))) (node (node (node (lf 1220741) (lf 3539301) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 128106595147973) (lf 7584194605)) (node (node (lf 5570224147) (lf 14630821978) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715651750) (lf 14027448523) (lf 141303419347153)) (node (node (lf 7969822190145161560200) (lf 92369177608216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1531963) (lf 6107586587) (lf 3449251)) (node (node (lf 1335331) (lf 128657491050586) (lf 1335331) (lf 1335331)) (lf 175926021685296) (lf 61029808136231) (lf 3506485))) (node (node (node (lf 110512261243017) (lf 3285391) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 8560262138234951729288) (lf 62129856897103)) (node (node (lf 117108525703317) (lf 11275395112) (lf 117108525703317) (lf 117108525703317)) (lf 450611) (lf 1080978823360118928) (lf 3080313)) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 14832853197) (lf 3211535)) (node (lf 1351717) (lf 13624729795) (lf 1044962122311188646) (lf 3440961))) (node (node (node (lf 1679533) (lf 3375481) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 981897982156300482) (lf 132507192090831)) (node (node (lf 118207768879251) (lf 15704580202) (lf 118207768879251) (lf 118207768879251)) (lf 169328817618964) (lf 120960574849172) (lf 17248919741)) (node (node (lf 14832345243) (lf 139650191573046) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 8523538463) (lf 3522841)) (node (lf 30239724199971) (lf 1630279) (lf 1117020816129196200) (lf 3490121)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (lf 26940786663461) (lf 8486430125394151096454) (lf 1071986469458690250)) (node (node (lf 401425) (lf 11274616837) (lf 401425) (lf 401425)) (lf 7449600047) (lf 14832738501) (lf 1974385)) (node (node (lf 101715094462613) (lf 14630469649) (lf 101715094462613) (lf 101715094462613)) (lf 855785096552530070) (lf 136903761928345) (lf 141304291852528)) (node (node (lf 10671579287) (lf 15436775526) (lf 10671579287) (lf 10671579287)) (lf 140200551866527) (lf 1053968771877191842) (lf 3244331))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (lf 8560118009301034123400) (lf 128107668906183) (lf 132507057873069)) (node (node (lf 12013707411) (lf 15704563818) (lf 12013707411) (lf 12013707411)) (lf 3288703017) (lf 16040714443) (lf 9445818464107210014896)) (node (node (lf 50031738707987) (lf 14228324376) (lf 50031738707987) (lf 50031738707987)) (lf 11584825526706189451290) (lf 14765744330) (lf 3383707)) (node (node (lf 2886000675) (lf 128658296356966) (lf 2886000675) (lf 2886000675)) (lf 175925887369248) (lf 1612345298024710182) (lf 3424567))) (node (node (node (lf 237585) (lf 3408241) (lf 237585) (lf 237585)) (lf 837765199746654370) (lf 58829979623499) (lf 69826438324327)) (node (node (lf 954848893111279748) (lf 12483354682) (lf 954848893111279748) (lf 954848893111279748)) (lf 3959873587) (lf 5839151171) (lf 3080313)) (node (node (lf 2214830107) (lf 131952670539816) (lf 2214830107) (lf 2214830107)) (lf 855786745484361882) (lf 995415378645057692) (lf 3326223)) (node (lf 3020234789) (lf 1613893) (lf 132506789404873) (lf 3547567))) (node (node (node (lf 647185) (lf 3473785) (lf 647185) (lf 647185)) (lf 11879686309) (lf 5167996997) (lf 132507192058031)) (node (node (lf 100615985488019) (lf 16644104312) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 5839151127) (lf 17181802684)) (node (node (lf 14832345237) (lf 119859250413626) (lf 14832345237) (lf 14832345237)) (lf 8523341883) (lf 193520221159456) (lf 3277083)) (node (lf 88858040197222780681601030) (lf 56630151028807) (lf 61030076801067) (lf 3244363)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 1333091880732508168) (lf 44535120453701) (lf 1071985919098699946)) (node (node (lf 1450129) (lf 12482723845) (lf 1450129) (lf 1450129)) (lf 12819243183) (lf 1695823) (lf 1657386792662171696)) (node (node (lf 119309428007063) (lf 15704342545) (lf 119309428007063) (lf 119309428007063)) (lf 101717107875993) (lf 1117012018962432152) (lf 3219847)) (node (node (lf 1318945) (lf 17047388286) (lf 1318945) (lf 1318945)) (lf 1144019321196298414) (lf 195720318304324) (lf 3178801))) (node (node (node (lf 1237127) (lf 3391851) (lf 1237127) (lf 1237127)) (lf 58827831894059) (lf 128107132035269) (lf 16175177901)) (node (node (lf 801725406134829203) (lf 16644087928) (lf 801725406134829203) (lf 801725406134829203)) (lf 97318524526761) (lf 62127843434573) (lf 9445818463007429755056)) (node (node (lf 102815008792731) (lf 128653061865496) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559963) (lf 14698496154) (lf 3326217)) (node (node (lf 12013838499) (lf 131957099724906) (lf 12013838499) (lf 12013838499)) (lf 5570601027) (lf 128108608643239) (lf 3391803))) (node (node (node (lf 630813) (lf 3506545) (lf 630813) (lf 630813)) (lf 3020251173) (lf 120410416455883) (lf 69826438291535)) (node (node (lf 47830836387863) (lf 1736839) (lf 47830836387863) (lf 47830836387863)) (lf 12282388643) (lf 12470404365078690807826) (lf 141303956054201)) (node (node (lf 6241394717) (lf 109963377180726) (lf 6241394717) (lf 6241394717)) (lf 4094124061) (lf 745503) (lf 3277077)) (node (lf 92370051022980) (lf 11953832472922519257092) (lf 128108608430249) (lf 3342661))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 7315529805) (lf 131407411994831)) (node (node (lf 6715326495144419672198) (lf 10201735192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1396149973036711958) (lf 14497276054) (lf 8523735103)) (node (node (lf 2214846491) (lf 136351925076026) (lf 2214846491) (lf 2214846491)) (lf 8523341871) (lf 811075) (lf 3162407)) (node (lf 100616656707747) (lf 56630687948871) (lf 13355938164705535279146) (lf 3342675))))) (node (node (node (node (node (lf 286739) (lf 3490135) (lf 286739) (lf 286739)) (lf 127005338427555) (lf 127007486189767) (lf 130307900334283)) (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 14027432139) (lf 140203773452463)) (node (node (lf 18143619768341) (lf 12482723857) (lf 18143619768341) (lf 18143619768341)) (lf 101717107957911) (lf 119311441764505) (lf 17181958334)) (node (node (lf 253979) (lf 126457259802696) (lf 253979) (lf 253979)) (lf 69823216672815) (lf 7181459523) (lf 3375401))) (node (node (node (lf 303109) (lf 3424613) (lf 303109) (lf 303109)) (lf 101716168319113) (lf 1477224663142154248) (lf 7315742797)) (node (node (lf 3422724115) (lf 14362001413) (lf 3422724115) (lf 3422724115)) (lf 12819226791) (lf 647239) (lf 132507192107185)) (node (node (lf 7969822190145161576596) (lf 16644186232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136351858475176) (lf 6241869851) (lf 3326211)) (node (node (lf 270361) (lf 136353804124246) (lf 270361) (lf 270361)) (lf 4228358177) (lf 1892455) (lf 3391797))) (node (node (node (lf 79790579942186610048679940) (lf 3342701) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 102816082665643) (lf 8560262142083443769540) (lf 62129856929871)) (node (node (lf 10182728842672787832836) (lf 10200743943) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1080961229026295952) (lf 7583965261) (lf 1859763)) (node (node (lf 120407194820755) (lf 102265856147496) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276699) (lf 121510733455565) (lf 3293453)) (node (node (lf 12013887651) (lf 139654620758136) (lf 12013887651) (lf 12013887651)) (lf 13356277955) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 1286277) (lf 3506547) (lf 1286277) (lf 1286277)) (lf 4094009381) (lf 129206509461699) (lf 110621361574202983892762670)) (node (node (lf 84023517438318590189256710) (lf 15435874311) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4094058533) (lf 120960776315076) (lf 136904768684216)) (node (node (lf 10805813403) (lf 128655075131446) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 1040415) (lf 3408153)) (node (lf 30239724216359) (lf 954873085387358340) (lf 1117024664621465800) (lf 3408201)))) (node (node (node (node (lf 1204357) (lf 3342685) (lf 1204357) (lf 1204357)) (lf 8486285992611741450374) (lf 127008023044291) (lf 131407411962027)) (node (node (lf 1187857) (lf 1187973) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 14027432133) (lf 9372026984762365821102)) (node (node (lf 1261025489527685128) (lf 1736849) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 105015642841239) (lf 136903762026697) (lf 17249067249)) (node (node (lf 10805829787) (lf 139651399532616) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 15504007331) (lf 3506473))) (node (node (node (lf 1351813) (lf 3359079) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 110514274869385) (lf 13429734148749316948012)) (node (node (lf 5570256915) (lf 15435874309) (lf 5570256915) (lf 5570256915)) (lf 1450033) (lf 14027448519) (lf 141303419347121)) (node (node (lf 1269787) (lf 100065759117336) (lf 1269787) (lf 1269787)) (lf 94902964506261946789871642) (lf 6107521051) (lf 3482023)) (node (node (lf 2617548835) (lf 131956025983066) (lf 2617548835) (lf 2617548835)) (lf 175926021685280) (lf 1612349146651181126) (lf 3522869))) (node (node (node (lf 6198790635083801870468) (lf 3309935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129205167038635) (lf 8560262142083443769480) (lf 62129856897071)) (node (node (lf 702645114753925252) (lf 12214255623) (lf 702645114753925252) (lf 702645114753925252)) (lf 483379) (lf 1080978823360086160) (lf 3080313)) (node (node (lf 981871590655615122) (lf 119858042454056) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 14832853149) (lf 3244303)) (node (lf 2751766563) (lf 15235342531) (lf 1071984270166769830) (lf 3473729))) (node (node (node (lf 918828892453732484) (lf 3408249) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 1053955576194228418) (lf 132507192090799)) (node (node (lf 100615985504407) (lf 16107044871) (lf 100615985504407) (lf 100615985504407)) (lf 169328146415636) (lf 990910679573102740) (lf 17248788669)) (node (node (lf 10805813397) (lf 109963645616186) (lf 10805813397) (lf 10805813397)) (lf 4228341815) (lf 12913288354633530064926) (lf 3162395)) (node (lf 56628003266595) (lf 47833655337027) (lf 1117024664621220008) (lf 3539273)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 8486466154191170060422) (lf 1071986469458690218)) (node (node (lf 663569) (lf 11275378728) (lf 663569) (lf 663569)) (lf 91277957943850287122169894) (lf 15906480325) (lf 62129856946257)) (node (node (lf 119307280507029) (lf 14630920282) (lf 119307280507029) (lf 119307280507029)) (lf 828762948696850582) (lf 1117012018962530504) (lf 3162371)) (node (node (lf 12819095707) (lf 15705210986) (lf 12819095707) (lf 12819095707)) (lf 140200551833775) (lf 7315677221) (lf 3260715))) (node (node (node (lf 319495) (lf 3506535) (lf 319495) (lf 319495)) (lf 8560118009301034107016) (lf 119310502125705) (lf 15906726093)) (node (node (lf 10403111059) (lf 16107044869) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 16040714439) (lf 8892402629997261095088)) (node (node (lf 10404224882845128286226) (lf 117657945423896) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834533905444192282) (lf 14765744282) (lf 3178761)) (node (node (lf 3422871587) (lf 131956831289446) (lf 3422871587) (lf 3422871587)) (lf 1597507) (lf 1612349146650951718) (lf 3473719))) (node (node (node (lf 368657) (lf 3441009) (lf 368657) (lf 368657)) (lf 1053937981860438178) (lf 58829979639883) (lf 61030076833871)) (node (node (lf 1237015) (lf 13422362631) (lf 1237015) (lf 1237015)) (lf 3691405347) (lf 5839151123) (lf 3080313)) (node (node (lf 1946378261) (lf 136350717116456) (lf 1946378261) (lf 1946378261)) (lf 1548349) (lf 745559) (lf 3178773)) (node (lf 335909) (lf 4899512387) (lf 132506789404841) (lf 3391811))) (node (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (lf 12685025453) (lf 7315497035) (lf 140203907735759)) (node (node (lf 118208171532435) (lf 17046683655) (lf 118208171532435) (lf 118208171532435)) (lf 30239992635415) (lf 1540278906820018198) (lf 17181671612)) (node (node (lf 14832607389) (lf 126456320278586) (lf 14832607389) (lf 14832607389)) (lf 4228309039) (lf 1859683) (lf 3490077)) (node (lf 88859811084653856798556166) (lf 56630687899719) (lf 13355938164705535475786) (lf 3391821)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 1333091880732491784) (lf 40136939708425) (lf 1941613)) (node (node (lf 1712273) (lf 12483338298) (lf 1712273) (lf 1712273)) (lf 16040468655) (lf 5436465223) (lf 13577312605488510795824)) (node (node (lf 119307280490633) (lf 15704662122) (lf 119307280490633) (lf 119307280490633)) (lf 136901614297257) (lf 1117012018828214424) (lf 3227907)) (node (node (lf 2214846489) (lf 119861129461846) (lf 2214846489) (lf 2214846489)) (lf 1144019321196298398) (lf 195720318304292) (lf 3244337))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (lf 58827831861283) (lf 128107668906181) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 17046683653) (lf 1220629) (lf 1220629)) (lf 132503030849705) (lf 5436465225) (lf 811091)) (node (node (lf 120407194837147) (lf 131951596797976) (lf 120407194837147) (lf 120407194837147)) (lf 103916399648939) (lf 1810525) (lf 3178765)) (node (node (lf 15235063971) (lf 136355146301546) (lf 15235063971) (lf 15235063971)) (lf 6644342851) (lf 131407277777095) (lf 3440955))) (node (node (node (lf 9887797121271134814212) (lf 3359091) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094009387) (lf 120410282221763) (lf 69826438291503)) (node (node (lf 47832447000599) (lf 14362001415) (lf 47832447000599) (lf 47832447000599)) (lf 12282388627) (lf 121510599237829) (lf 136904835801273)) (node (node (lf 4093878293) (lf 14228570166) (lf 4093878293) (lf 4093878293)) (lf 4094124077) (lf 712783) (lf 3211543)) (node (lf 94569074278532) (lf 117111478853827) (lf 136905372803273) (lf 3211591))) (node (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 6241755205) (lf 131407411994799)) (node (node (lf 7895918115861830975622) (lf 11274616849) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1396146124410372118) (lf 118761685827734) (lf 210015244632126)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 34638576148527) (lf 811043) (lf 3211559)) (node (lf 127004935774371) (lf 98530627489893313900199942) (lf 13355929156955920744490) (lf 3359063))))) (node (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (lf 127005875298467) (lf 127008023060679) (lf 130307900334251)) (node (node (lf 1695903) (lf 3473791) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 13758980293) (lf 9372026984762366017742)) (node (node (lf 13745439023113) (lf 12483436602) (lf 13745439023113) (lf 13745439023113)) (lf 105015777091751) (lf 136903762043081) (lf 140754603065534)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 7181459491) (lf 3408169))) (node (node (node (lf 565253) (lf 3457381) (lf 565253) (lf 565253)) (lf 128105521160357) (lf 1477224663142137864) (lf 7315742765)) (node (node (lf 5570207763) (lf 14362386518) (lf 5570207763) (lf 5570207763)) (lf 16040452263) (lf 7449731143) (lf 141303419363561)) (node (node (lf 7969822186296669536392) (lf 17046683665) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136351858475160) (lf 51133398278171) (lf 3350935)) (node (node (lf 88521290514576) (lf 139652339056726) (lf 88521290514576) (lf 88521290514576)) (lf 4228259873) (lf 61029808365607) (lf 3424565))) (node (node (node (lf 79791760533807327459983364) (lf 3211631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 129204361732267) (lf 7969930299079227113608) (lf 62129856929839)) (node (node (lf 117108257235091) (lf 10201653272) (lf 117108257235091) (lf 117108257235091)) (lf 1080961228892078224) (lf 7583965257) (lf 1851570)) (node (node (lf 120409073901723) (lf 109962437656616) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 14832853205) (lf 3326221)) (node (lf 15235113123) (lf 13624713411) (lf 1071984270166999238) (lf 3375425))) (node (node (node (lf 1417373) (lf 3539315) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 129207314800843) (lf 132507192090855)) (node (node (lf 84023517546408279781031942) (lf 15436144742) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3422855189) (lf 120960776315028) (lf 1153058409375531192)) (node (node (lf 10537361557) (lf 131953610063926) (lf 10537361557) (lf 10537361557)) (lf 12685107357) (lf 6107619407) (lf 3424537)) (node (lf 56628003282983) (lf 954875284410613892) (lf 1117024664621465768) (lf 3424585)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 127008023109831) (lf 131407411765419)) (node (node (lf 139273) (lf 10200743941) (lf 139273) (lf 139273)) (lf 4228243495) (lf 14832771277) (lf 9372026984762097385646)) (node (node (lf 1261025489527668744) (lf 14362001425) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015642742935) (lf 119311307448473) (lf 141304358969585)) (node (node (lf 10805829783) (lf 14363033686) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 15772442819) (lf 3522857))) (node (node (node (lf 1613957) (lf 3408231) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 119311039013063) (lf 16175177963)) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (lf 3288719401) (lf 16040730831) (lf 141303419314353)) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (lf 11584834534455804051498) (lf 12765561280206010400794) (lf 3514795)) (node (node (lf 2885984291) (lf 136354072559706) (lf 2885984291) (lf 2885984291)) (lf 1441185969645944864) (lf 1612349146651181094) (lf 3359031))) (node (node (node (lf 7379382255801213173892) (lf 3342703) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129205167055019) (lf 8560262142083443753096) (lf 69826572574799)) (node (node (lf 7822122132367603810436) (lf 12214919222) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 417827) (lf 1080978823225868432) (lf 3080313)) (node (node (lf 981886983818403986) (lf 126455112319016) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 14832804045) (lf 3260687)) (node (lf 303139) (lf 15235375299) (lf 1071983720075411622) (lf 3506497))) (node (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (lf 12684992683) (lf 1053962173398221003) (lf 140203907735783)) (node (node (lf 118208171548823) (lf 16107233392) (lf 118208171548823) (lf 118208171548823)) (lf 1387141673934684180) (lf 1761367) (lf 15906611389)) (node (node (lf 14832378013) (lf 14228602938) (lf 14832378013) (lf 14832378013)) (lf 4228341807) (lf 761889) (lf 3195163)) (node (lf 56628540137507) (lf 56629748359235) (lf 1925227) (lf 3162443)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (lf 1333091880732508196) (lf 8486466157489704943750) (lf 1071986469458493610)) (node (node (lf 1187977) (lf 12214255621) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 15906611405) (lf 62129856946225)) (node (node (lf 101715094462601) (lf 15435874321) (lf 101715094462601) (lf 101715094462601)) (lf 855785096552431766) (lf 977398781112287384) (lf 3187075)) (node (node (lf 12819095703) (lf 16107864176) (lf 12819095703) (lf 12819095703)) (lf 140200551833759) (lf 6644342821) (lf 3309867))) (node (node (node (lf 581639) (lf 3539303) (lf 581639) (lf 581639)) (lf 1400875) (lf 128106595147913) (lf 15906726061)) (node (node (lf 12013723795) (lf 16107217008) (lf 12013723795) (lf 12013723795)) (lf 7583703081) (lf 1071971074416656582) (lf 9445818464107209818288)) (node (node (lf 10404368998033204142098) (lf 119856968712216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105016045559987) (lf 120960977551514) (lf 3211529)) (node (node (lf 87650737709102135901454371) (lf 136354877866086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4765294659) (lf 131407277777123) (lf 3522871))) (node (node (node (lf 630801) (lf 3457393) (lf 630801) (lf 630801)) (lf 1053944579064430763) (lf 58829979607107) (lf 61030076833839)) (node (node (lf 30238247673875) (lf 13422878792) (lf 30238247673875) (lf 30238247673875)) (lf 3691405331) (lf 6107586627) (lf 141303956185305)) (node (node (lf 2214830101) (lf 139649252048936) (lf 2214830101) (lf 2214830101)) (lf 499771) (lf 745551) (lf 3195157)) (node (lf 368677) (lf 5167947843) (lf 136904835915977) (lf 3178821))) (node (node (node (lf 9961593105864873607174) (lf 3539321) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 5436448837) (lf 140203907735727)) (node (node (lf 118209782145171) (lf 17046757502) (lf 118209782145171) (lf 118209782145171)) (lf 34638307581975) (lf 119311441649815) (lf 15839494332)) (node (node (lf 8117414157133615939732) (lf 128655343566906) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228309023) (lf 843875) (lf 3359011)) (node (lf 88859811120685952419553286) (lf 56630151012419) (lf 13355938164705535475754) (lf 3195219)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104447402149) (lf 44535120453641) (lf 7584194667)) (node (node (lf 1204243) (lf 13422862408) (lf 1204243) (lf 1204243)) (lf 11745452199) (lf 663631) (lf 1657386792661942320)) (node (node (lf 119309428007061) (lf 16107044881) (lf 119309428007061) (lf 119309428007061)) (lf 136901614297241) (lf 1794139) (lf 3252619)) (node (node (lf 270367) (lf 126458199326806) (lf 270367) (lf 270367)) (lf 1144019321196232862) (lf 195719646969892) (lf 3260721))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (lf 10994520702001000833058) (lf 119310502109321) (lf 1957999)) (node (node (lf 1677893651) (lf 17046741118) (lf 1677893651) (lf 1677893651)) (lf 132503030833321) (lf 7583965263) (lf 811059)) (node (node (lf 102814874558611) (lf 136349643374616) (lf 102814874558611) (lf 102814874558611)) (lf 103916399648923) (lf 6241869901) (lf 3195149)) (node (node (lf 11476983971) (lf 139653681234026) (lf 11476983971) (lf 11476983971)) (lf 5033746499) (lf 131407277777063) (lf 3522875))) (node (node (node (lf 1286289) (lf 3391859) (lf 1286289) (lf 1286289)) (lf 3288703013) (lf 129206375243971) (lf 110620845065368920025317422)) (node (node (lf 30238650327059) (lf 14362402902) (lf 30238650327059) (lf 30238650327059)) (lf 12550824099) (lf 121510599237781) (lf 140754200363224)) (node (node (lf 6241361941) (lf 117659958689846) (lf 6241361941) (lf 6241361941)) (lf 4094124061) (lf 1040471) (lf 3227927)) (node (lf 1368103) (lf 117111747289283) (lf 136905372803241) (lf 3227975))) (node (node (node (lf 1302663) (lf 3359103) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 7315497029) (lf 140203773485263)) (node (node (lf 7896026202252887867526) (lf 11275477032) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1396149973036613654) (lf 14430027926) (lf 141304358887615)) (node (node (lf 4228128799) (lf 14228717640) (lf 4228128799) (lf 4228128799)) (lf 34638576148511) (lf 7181492323) (lf 3227943)) (node (lf 100617059377319) (lf 118210990497987) (lf 13355938164155175485482) (lf 3408215))))) (node (node (node (node (node (lf 548899) (lf 3195229) (lf 548899) (lf 548899)) (lf 127005875364007) (lf 118211393151171) (lf 130307900137643)) (node (node (lf 1695919) (lf 3539327) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 14832738507) (lf 9372026984762366017710)) (node (node (lf 1261025489527685140) (lf 13422960712) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 105015777091735) (lf 119311441666201) (lf 17114710206)) (node (node (lf 253975) (lf 131954818023496) (lf 253975) (lf 253975)) (lf 96114251522628260181950494) (lf 15772475619) (lf 3424553))) (node (node (node (lf 1122437) (lf 3506533) (lf 1122437) (lf 1122437)) (lf 101716705222793) (lf 119310502125765) (lf 7584194637)) (node (node (lf 1812127763) (lf 14630469637) (lf 1812127763) (lf 1812127763)) (lf 16040583343) (lf 909391) (lf 141303419347177)) (node (node (lf 7969822190145161576584) (lf 17046839422) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136351858360472) (lf 6107586635) (lf 3416479)) (node (node (lf 88521156264080) (lf 126458467762266) (lf 88521156264080) (lf 88521156264080)) (lf 4094042145) (lf 56631493189671) (lf 3473717))) (node (node (node (lf 79791760605864921497911300) (lf 3244399) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102815948431523) (lf 8560226109437932765320) (lf 69826572574823)) (node (node (lf 117108525670547) (lf 11274616839) (lf 117108525670547) (lf 117108525670547)) (lf 1466419) (lf 941365585509941392) (lf 2039929)) (node (node (lf 120409073868947) (lf 14228455464) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 121510733455517) (lf 3162383)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 1071984270166999206) (lf 3408193))) (node (node (node (lf 1679517) (lf 3252619) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 129207314768067) (lf 140203907735787)) (node (node (lf 100615582834835) (lf 15704342535) (lf 100615582834835) (lf 100615582834835)) (lf 169328817618980) (lf 118761551593620) (lf 17248919773)) (node (node (lf 12684861595) (lf 136351656640566) (lf 12684861595) (lf 12684861595)) (lf 103916332482716) (lf 8523571287) (lf 3490073)) (node (lf 56628540153895) (lf 954875284611965060) (lf 1080992019110232232) (lf 3457353)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 7896134315035445444742) (lf 129207851638955)) (node (node (lf 270353) (lf 10201636888) (lf 270353) (lf 270353)) (lf 7449468967) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 84122774184073) (lf 14362484822) (lf 84122774184073) (lf 84122774184073)) (lf 855785096552530086) (lf 136903762026649) (lf 17249018097)) (node (node (lf 12819112095) (lf 14631469146) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 15772442787) (lf 3195179))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (lf 8560118005452542083208) (lf 114912455614601) (lf 132507057873101)) (node (node (lf 10403094675) (lf 15704342533) (lf 10403094675) (lf 10403094675)) (lf 7583703087) (lf 13893198023) (lf 9445818464107210014928)) (node (node (lf 50031738740763) (lf 109961363914776) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051482) (lf 121510733373595) (lf 3547567)) (node (node (lf 3422855203) (lf 139652607492186) (lf 3422855203) (lf 3422855203)) (lf 175926021586976) (lf 13208364209366475784230) (lf 3408183))) (node (node (node (lf 7379454313395251101828) (lf 3375473) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129205167022243) (lf 1663051) (lf 69826572574767)) (node (node (lf 954848892909928580) (lf 12482723847) (lf 954848892909928580) (lf 954848892909928580)) (lf 417811) (lf 6107619411) (lf 3080313)) (node (node (lf 1286173) (lf 128654135607336) (lf 1286173) (lf 1286173)) (lf 846779546229620890) (lf 14832803997) (lf 3293455)) (node (lf 3020234789) (lf 1017924579749298371) (lf 136905372803303) (lf 3522881))) (node (node (node (lf 385041) (lf 3449251) (lf 385041) (lf 385041)) (lf 15906218155) (lf 1679437) (lf 132507192058063)) (node (node (lf 118209782161559) (lf 16643981319) (lf 118209782161559) (lf 118209782161559)) (lf 169328817504276) (lf 5839151175) (lf 17181802716)) (node (node (lf 12684861589) (lf 117660227125306) (lf 12684861589) (lf 12684861589)) (lf 4228341791) (lf 663585) (lf 3244315)) (node (lf 56628540203047) (lf 47834058006599) (lf 61030211084363) (lf 3195211)))) (node (node (node (node (lf 1335443) (lf 3473761) (lf 1335443) (lf 1335443)) (lf 1333088032240467976) (lf 1646665) (lf 1062978719843958954)) (node (node (lf 1319057) (lf 12214902838) (lf 1319057) (lf 1319057)) (lf 11879702695) (lf 8707854109071898132676) (lf 1657386792662171728)) (node (node (lf 119307280507017) (lf 15436226662) (lf 119307280507017) (lf 119307280507017)) (lf 855784546461073558) (lf 1117012018962530456) (lf 3195139)) (node (node (lf 855771900802187414) (lf 16644735096) (lf 855771900802187414) (lf 855771900802187414)) (lf 860289795624386718) (lf 7315431461) (lf 3440943))) (node (node (node (lf 1122439) (lf 3359083) (lf 1122439) (lf 1122439)) (lf 58827831877675) (lf 119311039013061) (lf 16175177933)) (node (node (lf 12013756563) (lf 16643981317) (lf 12013756563) (lf 12013756563)) (lf 91882494582086001678942224) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (lf 105016045559979) (lf 120960977551514) (lf 3227913)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 128108608643271) (lf 3359035))) (node (node (node (lf 368669) (lf 3482023) (lf 368669) (lf 368669)) (lf 1417261) (lf 12175256455500821782594) (lf 69826438324271)) (node (node (lf 30238650343447) (lf 1736711) (lf 30238650343447) (lf 30238650343447)) (lf 12550856883) (lf 6107586579) (lf 141303956185273)) (node (node (lf 4093911069) (lf 102266795671606) (lf 4093911069) (lf 4093911069)) (lf 4094124077) (lf 1040475) (lf 3227925)) (node (lf 95119098552483) (lf 5167980613) (lf 136904835915945) (lf 3195205))) (node (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 6241787981) (lf 140203773485287)) (node (node (lf 118209782210711) (lf 10200743953) (lf 118209782210711) (lf 118209782210711)) (lf 1396149973036711974) (lf 14497276102) (lf 2089087)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 8523341879) (lf 876643) (lf 3522851)) (node (lf 96218610196643) (lf 56630687883331) (lf 109411845445267746617638954) (lf 3277139)))) (node (node (node (node (lf 73733) (lf 3375461) (lf 73733) (lf 73733)) (lf 128105521160359) (lf 1477224663142154308) (lf 62129722712141)) (node (node (lf 1543675923) (lf 1736709) (lf 1543675923) (lf 1543675923)) (lf 12819226795) (lf 5302214727) (lf 1657386792527724592)) (node (node (lf 6789122479188201341064) (lf 16107315312) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 6241869907) (lf 3260675)) (node (node (lf 2214830105) (lf 128657222615126) (lf 2214830105) (lf 2214830105)) (lf 1144019320927797406) (lf 1603340847549022244) (lf 3309873))) (node (node (node (lf 1122313) (lf 3178861) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 128106595131529) (lf 62129856929895)) (node (node (lf 1946329107) (lf 1187847) (lf 1946329107) (lf 1946329107)) (lf 797232803100295312) (lf 5436448841) (lf 679987)) (node (node (lf 120409073885339) (lf 139648178307096) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 6241869853) (lf 3244301)) (node (node (lf 12013854883) (lf 136355548954736) (lf 12013854883) (lf 12013854883)) (lf 5570617411) (lf 128108608413863) (lf 3244351))) (node (node (node (lf 1417361) (lf 3424627) (lf 1417361) (lf 1417361)) (lf 4094042157) (lf 129207314784459) (lf 110621361578709332567638062)) (node (node (lf 47832446984211) (lf 14630469639) (lf 47832446984211) (lf 47832446984211)) (lf 12550824083) (lf 119311307415701) (lf 140754200363192)) (node (node (lf 6241624093) (lf 119858981978166) (lf 6241624093) (lf 6241624093)) (lf 499757) (lf 712735) (lf 3277079)) (node (lf 30239321546787) (lf 117111747322053) (lf 132506789159081) (lf 3342663))) (node (node (node (lf 1433735) (lf 3383707) (lf 1433735) (lf 1433735)) (lf 3288719403) (lf 7315628109) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 12214255633) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105015777091763) (lf 119311441764553) (lf 17181958382)) (node (node (lf 270367) (lf 117661166649416) (lf 270367) (lf 270367)) (lf 69823216705591) (lf 6913024067) (lf 3260711)) (node (lf 127005338443943) (lf 127007083520195) (lf 131407546245323) (lf 3424599))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5940a4807700d5 0x17224e2c029015e 0x3bc27d49c78402 0xf1c1e286109393) (w 0x216c43f88689397 0x1d24e6c6c10d96 0x21e43a449cf8e92 0x274600480750e2e)) (q (w 0xf3a4e9c1ed03de 0x101427b49d588c2 0x27661bf86fa93af 0x14c24e3c6c3138d) (w 0x18cc03549db88ca 0x20ac2d549dd8c6a 0x278643486c893bf 0x21fc3d649e38e62))) (q (q (w 0xbdc4f3c86913cb 0x21dc39d49e98d9e 0x2402d871313d7 0x16342c7801c93db) (w 0x1634233861693df 0x27ce389800893e3 0x1cf24fac63f0b59 0x1d2439ec05b0e32)) (q (w 0x27e6384870293ef 0x186413c848900d5 0xb7c00e49fb8c26 0xd944ee49fd85ba) (w 0x28062a4806a93ff 0x1b124efc73113bd 0x79c17b4a038b0e 0x281e06d82f8940b)))) (q (q (q (w 0x1664504c72b1049 0x28360a385329417 0x1c1a507c0bb05d5 0x215c4184a118722) (w 0x274a50ac7b31427 0x21aa50bc0e101be 0x286e4108a1990f6 0x19cc50ec70b0dfd)) (q (w 0x17de30e85f6943f 0x28861c8838f0111 0x14ca511c2430699 0x1224377433d867a) (w 0x289e43f8782944b 0x28a6244826f00d5 0x72515c5770bf9 0x1c3437f4a2d8b16))) (q (q (w 0x28c61538088945f 0x17d241bc87f106d 0x1862519c5770c3a 0x12cc0444a35849e) (w 0x12cc5184a378d06 0xeac08182f89463 0x1e843e287b105d2 0x21f444187310e52)) (q (w 0x140427c4a398592 0x1c5c2bc80089477 0x121c5124a3d8e32 0x28fe2ba859a944b) (w 0x1e84520c87f1055 0xb240f382eb0b62 0x1dc442487929487 0x286650c87a28f27))))) (q (q (q (q (w 0x19b435b4a458d9e 0x292627f84fa948f 0x17223eec8670fb9 0x21bc4414a4b880a) (w 0xfe425385aa949b 0x1fa639687e8949f 0xbaa528c4051491 0xb2c529c0230042)) (q (w 0x1ede39887b694ab 0x7252bc8670ef9 0x167252cc2db05b2 0xfc42d54a5b8aea) (w 0x21b4437885294bb 0x298650d86ce94bf 0x298e2d58a4110d1 0x21a4532c87f10f9))) (q (q (w 0x29a636986fb14cf 0xbaa535ca090f4d 0x21ac536c87b0f46 0x299c3664a6f8d9e) (w 0x1c9c43586cc94cf 0x1eae39787aa94e3 0x1eb2539ca4505cd 0x1c9c4164a7593c6)) (q (w 0x29e64f287a094ef 0x85a53dc50109f5 0x29f63d687310f06 0x14e253fc5010dc1) (w 0x1cac3c44a8188ca 0xad42e788b28f13 0x7c0f3821b1156 0x21e43b64a838046)))) (q (q (q (w 0x2a1616482f68edb 0x129c37d4a8786ee 0x1ca443686ca9513 0x21dc3b54a8b8f92) (w 0x2a36394886c8ed7 0x2a3e3d6887f0f89 0x1b72548c3df09c5 0x29044084a938bb6)) (q (w 0x293652686fa9023 0x21cc54ac81b0ecd 0x1e0a54bc6cd021a 0x18e4035478393ca) (w 0x2a6e43d88209533 0x1b3254ec87b0f45 0x2a7e3b3872d10e6 0x16aa550ca9d0f8d))) (q (q (w 0x173c36e4aa387d2 0x15c43948814954b 0x2aa61518088954f 0x4341778a9d0ec5) (w 0x1d8e0118021003e 0x2a5e010801f152d 0x2a5a555c4050b89 0x1a0437f4a978346)) (q (w 0x2abe25986b6955b 0x16b2558c2010b8d 0x16c2559c5750c8e 0x15d42d54ab58aea) (w 0x2a6255cc647156f 0x8c52d4a998c6e 0xa8c1ce4abb804a 0x2afe532881e957b)))))) (q (q (q (q (q (w 0x1e323c3c86f0f0d 0x20ac55a478d8e5e 0x28ea4f0c9e10e62 0x227c4518ac181a6) (w 0x2b1616482ea9587 0x10422e0c5c10d89 0x2aec4554ac78786 0x1c242ae88ba9593)) (q (w 0x2b3636186129597 0x227c2a28553114d 0x68c3b183530de6 0x1f823b1cac31596) (w 0x1d423f0c82b10fe 0xeba392c0750e4a 0x2a5c45b475185ea 0xb2453747638ec6))) (q (q (w 0x16aa537c0230042 0x2b3e2be8a9787e6 0x209437d872b1109 0x2b4e520881e95a3) (w 0x85a56ac2b50435 0x21fc3fd4a839506 0x1ffe43787fe8ff7 0x22da56bc87f103d)) (q (w 0x2b0e45b8acb1586 0x2a0e011801f1505 0x227a565c667145d 0x2a0c36e8ad98a1e) (w 0xbac3d187270f0a 0xc7c44a88910592 0x2a0e0118021063a 0x22345418ad90dc1)))) (q (q (q (w 0x2a0e45b8ac30ec6 0x1bea561c5090dc5 0xa141d74ad986ee 0x17062e084fc95b7) (w 0x1f9a56ec50309f1 0x17442e347e790ae 0x2b8628184fa95bf 0x2802571c4030b89)) (q (w 0x14044cc4a018a96 0x13f446e4ae5934a 0xf92573c039007a 0x28942344ae98922) (w 0x2bb6100823095d7 0x2a62577c0b501f1 0x2bc637986f10a9e 0x2bce1e2848507c9))) (q (q (w 0x166a3f6c8770fd9 0x20344254af594d6 0x197603a865d0e9e 0x27ca425c6b9123d) (w 0x14c448949f38e2a 0x2be6530859895ef 0x23f257dc6c91245 0x155c57b4afd845a)) (q (w 0x2bfe2d5891695ef 0x1712580c73b00b5 0x1c2c5234b038bb2 0x247a523c09b0132) (w 0x18f431f87010e16 0xb2c1aa82e6960b 0x83400d8414960f 0x248c18d85051613))))) (q (q (q (q (w 0x20ac39888690d9e 0x18f40ee83e90b5e 0x1adc11684470466 0x1ec03c88c10bbe) (w 0x168c04d8099012a 0x1cac3d982fa9617 0x240441882c901b6 0x18f40ee831b0b5e)) (q (w 0x1adc116823307e6 0x143c2ee890f11f2 0x26c04c80950a02 0x2c3605e89d28b5f) (w 0x13f2587c1a30215 0x2c4e0858b1181a6 0x243c28188f90346 0x16ac1f483f30836))) (q (q (w 0x2405082e8962b 0x1c5c1658355065e 0xda41c68719120a 0xbc40f887010ef6) (w 0x1ee43d188bf1112 0x285c4874b17841e 0xb2419282f90a06 0x240445f88890116)) (q (w 0x2c144934b1986d2 0x6ac58b8b190ca2 0x249c32986550c7a 0x35c4e84b058ca2) (w 0xbdc17e81af05aa 0x6be45f88890116 0x68c58bc3550755 0x2c6e1c689051633)))) (q (q (q (w 0x1c041b481af1202 0xfcc487850311f2 0x194c4938b050b62 0x2c5431e86510caa) (w 0x1cc441587ad07a6 0x21b439487c910d2 0x1b3c439872d0ece 0x241c48585af1246)) (q (w 0x15dc0e483d11616 0x1bfc4934b059236 0x7742d6863d0ca2 0x1cc44158b050452) (w 0x26404a86cf10d2 0x241c48585af1246 0x15dc0e483d11616 0x278c41545af9236))) (q (q (w 0x1662582c5ad13c7 0x208448d85770b5e 0x2c2e06082e88b5f 0x1c4c38a873b00b6) (w 0x22c35f84d70012 0x1c0a58ac8bf1112 0x24044828b1d871a 0x2c5436082c90596)) (q (w 0x1514281891311f2 0xfcc1f6890f1216 0x20ac2d685ab0356 0x15dc36788690e62) (w 0x248c483885d0f46 0x177c37886ef06a6 0x1ae431e868f0bba 0x186c31286230d6a))))))) (q (q (q (q (q (q (w 0x26403d80790b5e 0x16be2d1891b0136 0x16b4328870b124d 0x1b2443487311056) (w 0x8cc0ee86d51246 0x15dc04c80950452 0x6741ba83ae8d1f 0x2c7e3288ad8962b)) (q (w 0x17f42fa847308ad 0x1b0411e84d708e7 0x240f882cf06fe 0x1c5c3c787ef0efa) (w 0x1d243a587190e3a 0x1bec146818900ea 0x177c48383ed07e2 0x16b42d581dd045a))) (q (q (w 0x222404c80950116 0x83c42e8839117e 0x75438589270ca2 0x1cc4415887d039a) (w 0x1b6449186c910d2 0x246c2bb85af0d1e 0xb2417c45af8392 0x2c861ba80e10d1f)) (q (w 0x1f6c03a81f107f6 0x22fc04587490ef6 0x1f5c1ec47498502 0x106424d87490e32) (w 0x1a5c34c83b508ea 0x20ac42985ad0b56 0x21b439887290f5a 0x83c44486c910d2)))) (q (q (q (w 0x111c18d8b088833 0x14142f0822d0466 0x25403d80791182 0x213a38cc09b0132) (w 0xfcc262869713be 0x242c280890f0e93 0xf442d18719120e 0x16b40d584188e33)) (q (w 0x1b2443487311056 0x7242cc87191246 0x247c30e863f1042 0x106648d85770b5e) (w 0x16be131825d0761 0x243c16380d30b81 0xddc2ae82f705fa 0x1706523892703ba))) (q (q (w 0x170238cc0db09e5 0x1b4c43487310f5a 0x174c11682011202 0x106448b8099012a) (w 0x27ac3bc45c18392 0xb2417d49df80b6 0x2c2612e83a893d7 0x18f4383426384c6)) (q (w 0x27de4fb80749647 0x241c592c50d1215 0x249c5918697098a 0xb2417b836906ee) (w 0x23e4436872910a6 0x1cc43d689eb01b6 0x243c2cb86c910d2 0x1d2c2af8074964f))))) (q (q (q (q (w 0x190c0f9877d0e3a 0x131434f8697050a 0x6ac11685d9120e 0x22c4878b2703ba) (w 0x72445f8099012a 0x214c2cb8917041e 0x1c76364886d0e52 0x1df6060819f020d)) (q (w 0x1de438a873b00b6 0x97414288f903e6 0x242c34f86970a06 0x176448383d7098a) (w 0x22c0ee81ab045a 0x22fc4448099012a 0x165c48b820f0392 0x2c9e0d183b08e77))) (q (q (w 0x1cc43d6873b13d5 0x21b4394885310d2 0x1b24439872d0ece 0x2ca61b48b228e77) (w 0x191447c8927035e 0x1a5c28186430c82 0x165c1e984c51216 0x214c43487310f5a)) (q (w 0x6be364886d0e52 0x2542ec8405088d 0x21e438b4b2b8136 0x2cb6004877b0e2f) (w 0x23e40d581f301aa 0x1a5c28181af0c8a 0x241c1e984c51216 0x214c38e873b1656)))) (q (q (q (w 0x2224364886d0e52 0xf4448b820f117e 0x61c4e841af8b2e 0x2ec0658107013a) (w 0xabc321853b09d2 0x68c34f86970ae2 0x22c02e888b098a 0x1d9c47c88bf1112)) (q (w 0x1ca4396881510a6 0x21b443981cd1216 0xc6448386d307a6 0x80411682290bb2) (w 0x170448f81af1202 0x26404a83d10b2e 0x106448b81c91236 0x166430e891e835f))) (q (q (w 0x16622e0c5770ba6 0xd2238ec5770c3a 0x241435986b70dd2 0x1bec16382d10c7a) (w 0x21f41cf837705ee 0x1b3443487310f5a 0x26c04c807900ee 0x247c52389271202)) (q (w 0x246c41085c10e3a 0x7740fd820104a6 0x17c0d785c1045a 0x246c04c809500f2) (w 0x106448b88210392 0x170652687b0835f 0x18f41bb872d85ee 0x26452386b7124e)))))) (q (q (q (q (q (w 0x20842cc473b8136 0x2cbe280890a9657 0x1c543be83d71601 0x142c3898761120e) (w 0x1eb448580090e62 0x1b0417d83b909a6 0x2cac597890f01b6 0xb2439d891f0c3a)) (q (w 0x240447c81cd03aa 0x77410086d9063e 0x248c2eb822d0466 0x22c20c8917035e) (w 0x22fc4448099012a 0x21740e4891b0aee 0x106616886c0835f 0x212a389c70f0ddd))) (q (q (w 0x26c04c861b0c3a 0x1eb443f87608e2b 0x212e0e988fc8e77 0x84c08641af835e) (w 0x1b3c4f382f88427 0x2cc60f385b09657 0x2cce29d83d109d1 0x2cd630d853b0de9)) (q (w 0x36c59bc36b05f1 0x2cee26889f29673 0x2cf61e983eb0841 0x13a259fc3d70b31) (w 0x19442d64b418a76 0x29c653881ae9687 0x26404a831b0465 0x2d1e262869e968b)))) (q (q (q (w 0x245a5a4c4c50d2d 0x17742eb891f13ea 0x254114823303ba 0x84434c4b4b8132) (w 0x2d3e16882f8969b 0xda41bb8703124d 0x24040ee82c905ee 0x74c47e831b045a)) (q (w 0x1b640e48099012a 0x2d1c4834b518db6 0x1c9c3d78b5096a7 0x2d465388923035e) (w 0x248c5a88b4b1095 0x6bc393882d14e2 0x6be48d85770392 0x1ca639488230b35))) (q (q (w 0x1c245a5c55d124d 0xd4c05d82ee96a3 0x2d5e32885aa96ab 0x209439587a716a9) (w 0x6bc48d85770b36 0x2d6640f859a8e57 0x342397c72f0f9d 0x247c38987cf89ba)) (q (w 0x222c395861b0c3a 0x1c4e080891b00ba 0xbba395ca610b35 0x2ec0d78b5b948a) (w 0x1c4e389892306a6 0xeaa5aec70b0ddd 0x1c2c3784b5f8346 0x2d8e235853896c3))))) (q (q (q (q (w 0x3360668019015e 0x186c37a84dd0aa2 0x1ec030805d1116 0x166a5b2c7130202) (w 0x6bc48d8b678aee 0x1bd25b2ca6116ca 0x248c387863b0f9e 0x17c02e888b16ca)) (q (w 0x1f3e389810100c2 0x166a5b2c4dd0aa1 0x13740664ad195a2 0x18402e888b0de6) (w 0x40438987cf00f6 0x18402e8b64819b 0x1f3c38980cd0de6 0x1c4e2bb872a819b))) (q (q (w 0xd4c37a47cf9236 0x166c30d82ef16cb 0x21ac39387a31042 0x143c26e89230d92) (w 0x1e8226ec0bb0aee 0x1374485472790fe 0x6bc48d80cd11f2 0x137618d8312819b)) (q (w 0x13a2410c63d0dfd 0x15142984b698a8a 0x2db638786b696d7 0x26404a831b15d9) (w 0x2dc631e85aa96df 0x1ad25b9c2b50d31 0x26c04c86670c5a 0x2dde1aa890496eb)))) (q (q (q (w 0xbaa5bcc7fb10d1 0xad410c4b7b83a6 0x2dfe0e982ee96fb 0x230444585891459) (w 0x10541f28446945b 0x1ec46080611116 0x16425c0c09b012a 0x1b025c1c0170032)) (q (w 0x2e25c2c73110b6 0xcba5c3c11d0232 0x7b42d64b8986aa 0x161c3084b8b8aea) (w 0x2e3e437882e971b 0x21bc3d84b919106 0x29de53b885c8f63 0x2e4e0f386c10b5a))) (q (q (w 0x15d45cac1e70b59 0x1b8a5cbc5e111fa 0x14142254b998a0a 0x26c04a84050baa) (w 0x2e7630d85989737 0x1c3c5cfc5cf0d6d 0x16725d0c09b0132 0x182c1a84ba383a6)) (q (w 0x2e9e1e88444974b 0x28fa56bcad70f59 0x2e0c3624ba983a6 0x2eb61e884e69757) (w 0x2b823e7c1af0f9d 0x18f43804baf81de 0x16b45d9c3691763 0x2ed63d6882b05ee)))))))) (q (q (q (q (q (q (q (w 0x2dc25d6c0bb1759 0xb241734b7187d2 0x2ee61f084e6976f 0x16aa51ac58f1469) (w 0x23f25ddc63f0afa 0x74c1734bbd8bae 0x2f0618e8126977f 0x2f0e04b809501de)) (q (w 0x213a5e2c68d0c21 0x21f643e8bc790fe 0x2b407c4bc98d2e 0x2f2e03b88c10222) (w 0x1b0410b8a2710b5 0x245c2be891a944f 0xba25e6c66d0cce 0x182c1294bcf8176))) (q (q (w 0x28b44f786888c17 0x1ec03c88c11116 0x27c41a3853897a3 0x34c17c4bd388ce) (w 0x2f5e2a2890a97ab 0xf3c11683db0bc5 0x16ac0f383e911fa 0x222c0ed85750b5a)) (q (w 0x245c04c809500be 0x1b2c43487311056 0x94c3068677041a 0x2f5c2a8814b069a) (w 0x1dc030805f00ba 0x1c1c31e86eb00f2 0x230444589fd0d86 0xb5c48082df05ba)))) (q (q (q (w 0x2f4436249fd9246 0x182c3624bd1828e 0xd2c5e8814b002e 0x17438389fd0692) (w 0x1bac03c807700be 0x27f630e859a8c17 0x182e384870b0c15 0x2f4600c814716c5)) (q (w 0x1a3a5ecc553121d 0x154c48784f901a6 0x1b2c43487310f5a 0x2062398c90106d2) (w 0x20662b887ad9036 0x140449182c91655 0xe34480836901a6 0x182c3814b2b97b2))) (q (q (w 0x1074085460b9656 0x20543b385ab0ae2 0x215c437881b1062 0x1b4c438886d10e6) (w 0x34c37f863d0346 0x68c553476791f2 0x1b4c48f886d098a 0xc2c5774aa78e16)) (q (w 0xbe2595c0771182 0x24042cd82d115ae 0x246c07a871514e2 0x245c2da8677145a) (w 0x2cac36285730ece 0x2a9c38186ff06d2 0x140448388f91246 0x24145ec84ff0a06))))) (q (q (q (q (w 0x182e069853b0c16 0x182c38ac557124d 0x19b45e68afe8c17 0x13f437f83e90c7a) (w 0x215c4188553121e 0x249c38586c910e2 0x68c2b847678aae 0x241c57fc4c5154f)) (q (w 0x21bc487881509fe 0x247c365886d0aa6 0x1d9e47c853b0ece 0x21b642b8831156d) (w 0x1d9c491850117b1 0x140c5ec460b8c16 0x17403085510c16 0x298c364460b9226))) (q (q (w 0x1d2e3a580748ecf 0x298e17c8a1705ed 0x2d9a595c2f50b65 0x29c648d861d14e2) (w 0x2ada5edc61d16cd 0xdc437d4bdd87e6 0xd9c19a86c497bf 0x17438486f10e06)) (q (w 0x215c42a4be180be 0x2f9620584f697c7 0x2f9e48987090e29 0xad447c831f11f9) (w 0x2fa61d583a90346 0x1f2a5f5c5571225 0x2fa434b8bed97c6 0x131430e86f106a6)))) (q (q (q (w 0x19dc483891b0c76 0xda402f80610baa 0x15c25f7c91f0c7a 0x21540d18857102e) (w 0x131418f869711f2 0x2fc648f89070bce 0x178447e88231751 0x21bc4298b7297e7)) (q (w 0x2fc42f088fd17e6 0x245c48f86dd0dc2 0x2e5c05d8bb897e3 0xb243d2882f05d2) (w 0xe343e4890110de 0xd4c2c6836717d2 0x2fc430d86f117c2 0x17c02e888b00c2))) (q (q (w 0x245c48f863d06d2 0x1b8436e8bef0d12 0x1e403d86ff0e06 0xb9c3938bb4972f) (w 0x74c48082c903ce 0x1bc41a98367071a 0x1774350891711fa 0x1bfc5cb866d179a)) (q (w 0x2fac49387030dba 0x17c02e853b17ce 0x2f5427c47278c16 0x1ad4316891a972f) (w 0x26c04c863d0ca2 0xfa427b8bd8976b 0x21c442b88310b56 0x15d430589130d92)))))) (q (q (q (q (q (w 0x1b125dcc7271246 0x6c1e58bcd85c2 0x2ee25eac4110032 0x155c49386ff0c7a) (w 0x1c525dcc9171226 0x2ee65dc89130e16 0x1bfa5f0ca131001 0x1c545f3c70b0cda)) (q (w 0x1b1238ac9131772 0x1cc418580f513de 0x18f431f87071236 0x21c442b88310b56) (w 0x222c46085750d96 0x249c27b83e909f2 0x248c38a891f0aae 0xc2e30589130e4e))) (q (q (w 0x2f2c114884b05d5 0xb1c0df82d90372 0x7443d86c50f46 0x2ec056886b145a) (w 0x102c1f084e70da6 0x13e4185891713ae 0x222c460806109ee 0x1c9c4918099012a)) (q (w 0x15444898bd90c16 0xc2e5eb805d00c2 0x21c2305c0b30695 0x19dc37f471590da) (w 0x102c07c84fc8e4f 0xb6c0a447318032 0x1e8e03b805d05ae 0x212e44588c114b1)))) (q (q (q (w 0x522436c3250461 0x1dc02e89ef816e 0x640598b62945b 0x1c5638a86c894b3) (w 0x2ada3dac7d10f69 0x13fc4eb4bb98c7a 0x1f9643787e497af 0x1d925f4c60f0a71)) (q (w 0x21bc411476590de 0x2fae15a8b269047 0x1c9a5f7c2d70d89 0xad434f4bf18e12) (w 0x1bfa5fac61b17e7 0xe3418b4bf78e12 0x2fee16582e697f3 0xeba5fec3690e0d))) (q (q (w 0xb42744bff851a 0x5bc54c4c018052 0x2b4c2cc4c038052 0x142c4c04ad38b56) (w 0xf142354c05935a 0x30261f98ad2980f 0x59c29b8c05134e 0xb454c8c0709ca)) (q (w 0x186c26784e907a2 0xb9a605cc030c6e 0x74c2cc8c0d94d6 0x1b14170831b129a) (w 0xf8400c801b078e 0x1b7436f850b0596 0xb41e889b512e6 0x304616586c0981f))))) (q (q (q (q (w 0x30444bc4c1392d6 0x2182608cc130a16 0x282e1e88c111416 0x27da3a3c8770e8d) (w 0x114c2288c118472 0x167c2f985f503aa 0x218442b8825107a 0x22416581770d82)) (q (w 0x22dc4dd89ad12f2 0x1b74478892111de 0xd946078c091416 0xf440168a99029e) (w 0x186c1a9870b0cea 0x2d7460586370d42 0x18f433686670ce6 0x114411b8c108b3f))) (q (q (w 0x20f42f985f50aca 0x282e360886110ae 0xfcc3608a770b55 0x25c460282cb14ef) (w 0x301654c83650aa6 0x301660285531151 0x13ac6028553134d 0x2d746058c030b3e)) (q (w 0x18f433686670ce6 0x2a640b385368b3f 0x18dc274802d180e 0x15dc4d84c059806) (w 0x30145ae4c098aea 0x199c60486730b3e 0x133c505459f8cda 0x25b41658533131e)))) (q (q (q (w 0x2a640a7836502ce 0x2245ae81770c36 0x228448488d7113e 0x18f42cf899311b2) (w 0x199c60486750ce6 0xfc4586459f8cda 0x16ac2d682e907a6 0x209441887a10b32)) (q (w 0x218442d885710fe 0x216e00d8bcc9063 0x2f5427e4a0b8032 0xe540ca8505161b) (w 0x2a6438186dd06ca 0x22840448b5d0d42 0x19cc4c6899711b2 0x13f25eac66d0cea))) (q (q (w 0x13fc5638703032a 0x1e9c5df4c0580fa 0x209418d88571292 0xf1c362859905c2) (w 0x142c1f080190036 0xb41e889a30dbe 0x30144788088904b 0x2a641b288250a02)) (q (w 0x1afc27284e9005a 0x30241a986750ce6 0x1a8430d866d0cce 0x2f545ae8c030c6e) (w 0x13a2412c59f0e16 0x268c04484e5180a 0x30345d44c0591e2 0x20c420c4c0b83a6))))))) (q (q (q (q (q (q (w 0x302c4a4831b12ba 0x30241a9863d104a 0x236c48686df0c36 0x143c49986671146) (w 0x2240bb850b12fe 0xd944b782cb11ba 0x1b7428088a51532 0x2d746018c050d42)) (q (w 0x19d4385859f17aa 0x14044ce866d0ce6 0x1a846018c050dba 0x19b42cf8bd516ba) (w 0x106638586750ce6 0x2242cfc3950e05 0x1c0a412c8d112ae 0x2fe446648319442))) (q (q (w 0x209441880390076 0x23f41648c0a904b 0xe3448b85dd1202 0x1c343808ba10d6e) (w 0x1b72510c09b0132 0x186c51086a1165e 0xc2c379835316ba 0xc2c37983670e1a)) (q (w 0x2886386805d00be 0x26425eac50109c9 0x255a602c9471816 0x2362606c2cb0592) (w 0x9cc1b34a7b94f6 0x10663638418981f 0xb1c16582c91049 0x288420c8a2e904b)))) (q (q (q (w 0x10640b983668833 0xe401e8a7a9823 0x65451d855094f7 0x1a453d80890e06) (w 0x28bc33986751822 0x10640b9870d1442 0x13f41e4846a9823 0x2240c981950a72)) (q (w 0x30442a4870315ce 0x288438684ed0832 0x28bc33a86730cce 0x2a4e2828a928833) (w 0x3014573c35512d9 0xa401684e6980b 0xe4c6068c049823 0x1a8635086fe9827))) (q (q (w 0x1c3420c8b610dba 0x19d46098700982b 0x287c4128c049827 0x186c5108be71826) (w 0x1404386841916c2 0x19d435b4825982a 0x6545864c058576 0x301446c80890e06)) (q (w 0x125436f84c70636 0x20943798b610bba 0x1c345498a210832 0x23644184419943e) (w 0x19d41c78700904b 0x28844128418961b 0x20c220cca1f0e1a 0x10642808c1514f6))))) (q (q (q (q (w 0x106650f870d1442 0x1062412c03b1551 0x2174360441997ce 0x21761b582f69063) (w 0x123c2634a2185a2 0x2aa638686dc94f7 0x2d86033806906cd 0x88e11282230899)) (q (w 0x8962a7854d00d5 0x1aca602c38b1461 0x304e20784ab0966 0x2762526ca4d105d) (w 0x20c1cc4bc99792 0x65451d43998736 0x59c512806a8737 0x3056299853104f2))) (q (q (w 0x18ea60bc5450de6 0xc5a60cc06700ca 0xdfc1974c1b840a 0x20bc2d64c1d85a2) (w 0x804187482f90de 0x308630d869e983f 0x308e03a87470e65 0xd441a4816713f5)) (q (w 0x309e2ba85ac984b 0x263a614c6bb09e5 0x118c1e74c2b899e 0x20ae5e3882a985b) (w 0x30a42d54bc78d2e 0x182e16f860a9853 0xd32617c24f0691 0x19dc3834c318496)))) (q (q (q (w 0x12428881269867 0x6fc0de8348986b 0x30e60db81da986f 0x30ee2f085110dc9) (w 0x1f5a61ec61d1325 0xd4c5e747d790f2 0x31061a98348987f 0xd22621c24d0691)) (q (w 0x1c5c0044acd959a 0x15d42fa89928e2f 0x215442b8816988b 0x311e155823290ab) (w 0x1d0e02d880d0e85 0xbda624c5870b99 0x30a2148c291051e 0x1d1c03a4c2987e6))) (q (q (w 0x312e12583488e8f 0x18be317863100d5 0x1e9241cc87b1071 0x215c41e47a590de) (w 0x161c33c8610907b 0x12b435c485788ca 0x21f437d4c4d8d62 0x313e232861690fb)) (q (w 0x2bca628c2690581 0x12146034af3805a 0x76601581d8980f 0xf9a0edc02b03b5) (w 0xb41f043e7805a 0xf9601683e487c3 0x832105c03b0415 0x25c0d2420d8076)))))) (q (q (q (q (q (w 0xb0604c82c0834b 0x3fa068c02901a1 0xec10440ff8072 0x3f601c80fc8413) (w 0x3e207dc03901f5 0xf451840f98072 0x13601b804c9463 0x12a0d3c097034d)) (q (w 0x264162404b806e 0xb0e04c82c2858b 0x33a15fc099057d 0xa406540cf8052) (w 0x132604d84c88197 0x1332263c09b098d 0xdc02744cd8136 0xf8e01683e2809f))) (q (q (w 0x104a208c03d0821 0xf42074413807a 0x105601e8414881f 0x2bba265c09b0995) (w 0xb45744aef8072 0x2dbe2eb8b6e95d3 0x2b1a5bac70b16e9 0x14245e14ac7807a)) (q (w 0x29ee04d8a7a9787 0x30e2628c09918a1 0x7c0234c3984d6 0x10e00f8042808f) (w 0xf62022c01f0089 0xd41fd43d9804a 0x7d601981f487f7 0x7ca0f8c03303e1)))) (q (q (q (w 0xc407241f38066 0x30e01080c281cb 0x38a15bc091056d 0xf451b40e38062) (w 0x30d618f8c34946f 0x301260dc2d91835 0xc7c61d4c05807a 0x2b3e31f8ace9877)) (q (w 0x2eaa398c0150e61 0xf46094bab816e 0x274e01989d29827 0x2b4a50bc031142d) (w 0x1c6c0044ad38aea 0x1c7e38f80088e37 0x22390c7210011 0x1d0402d40098e46))) (q (q (w 0x1cfe39f805a8e47 0x1d202dc74500b5 0x1d3c03a47418e9a 0x5863b9816080eb) (w 0x6d23a2c7750369 0x1e5c14941b58eee 0xf063e983c08527 0x1362240c7f30901)) (q (w 0x1fd426c474d8ff2 0x13663fb84d88e9f 0x1b023b9c8610d81 0x218c360477590be) (w 0x1b0643286c08eef 0x5823cbc81b1005 0x1f443b441619036 0x1ef63e887bc8ed3))))) (q (q (q (q (w 0x1d120dac7d10369 0x21ec3dc474590fe 0x1f4643d88048f73 0x12021e0c87b0781) (w 0x21ec418448190f6 0x1dd643787748fa7 0x1d523bcc8770ef1 0x21e43c7475590f2)) (q (w 0x1fbe43c87ee8f1f 0x21023f9c879100d 0x21e43a747f590f2 0x1cde43387368e9f) (w 0x1d723abc8670ead 0x219c38d475d90ce 0x1dfe424877e8e37 0x1c7a3cec8490f39))) (q (q (w 0x2124391471f9092 0x1d0642487408e47 0x1d2390c80d0e41 0x1f0c39c4075901a) (w 0x263e180088e73 0x7202dc7c300b5 0x20400e40398072 0xde01b801c8103)) (q (w 0x7201dc03b0039 0x1f400e403d807a 0x1fe03f801c80fb 0x723e1c8c10039) (w 0x234400e47f791c2 0x200e464801c8ff3 0x72402c8e50039 0x235400e4807918a)))) (q (q (q (w 0x206e474801c901b 0x72418c8f50039 0x233400e484191e2 0x217e46c801c9093) (w 0x72430c8dd0039 0x44044401d91da 0x4e00980888023 0x11a00ac0150111)) (q (w 0xbc0214047805e 0x11601780448087 0x10a023c08d008d 0x2340224043811a) (w 0x136013804c808b 0x13a025c0270095 0xa54628404f804e 0xa560158c388113))) (q (q (w 0x1f0a01bc027006d 0x22a43fb47c39116 0x1fe644d87f88fef 0x2012401c8931005) (w 0x223c4034805915a 0x203644e880c900f 0x20c240dc8b11035 0x22e44204831917a)) (q (w 0x212644b88489083 0x218242fc8a110bd 0x22d400e4861914a 0x7460e88a3e803b) (w 0xbdc431ca8f0751 0x2196168836b03ce 0x219e308826f0c31 0x2efa437c36b0751))))))))) (q (q (q (q (q (q (q (q (w 0x175437148778596 0x138a43dc50b10f3 0xec2e6487f87c2 0x3d4188488b807a) (w 0x139c0b884e29127 0x16342c7801c9137 0x24d406d895e9153 0x13e04a804e9163)) (q (w 0x1b12460c5890b89 0x15dc2cc48c58b1a 0x233631f85f29193 0x13ea468c57d1685) (w 0x94246ac03d0072 0x184246cc61910ce 0x18bc30948dd8c5e 0x80c2e6462f849e))) (q (q (w 0x10dc21d86b291c3 0x130c25e89f6886f 0x23a61278c2491cb 0xbda122c2450c29) (w 0x154c4d748ed85a2 0x266a47ac9a511e3 0x23d45a1c5570aba 0x21de1aa887691eb)) (q (w 0x263c612c5531319 0x31462ba899c9873 0x21da629c5751321 0x315616586c10f56) (w 0x1d2a62bc61b0ddd 0xc7436f4c598eba 0x317638d876e98b7 0x26a262fc6cb1359)))) (q (q (q (w 0x15d42bb89a70cee 0x264433b899298c3 0x2192631c5750aee 0x4c3fb4865856a) (w 0x244e48980150022 0x319618e85110dc1 0x25c4633c55312dd 0x31ae2ea86dc98d3)) (q (w 0xdac4b44c6d8a16 0x31c6262842298df 0x27b2639c7570e7d 0xc7437049ed8262) (w 0x1d6263bc50f18eb 0x1f4a63cc0c30e3e 0x291443b4c7b8aee 0x31fe4e1895518fb))) (q (q (w 0x103a640c4ab098d 0x1d4c0614c838966 0x321e1bf82f8990b 0x4d406187570edd) (w 0xeac0a880a102f2 0x1dbe174832f16be 0x1542644c2b50751 0x13144c24c8b82e6)) (q (w 0xad434e4c8d9372 0x135409789d0991f 0x73c1734c9189ae 0x3bc18841cf86b6) (w 0x324e28184e286b7 0x274264ac7470fa9 0x1f4a64bc1e503c2 0x326e2c18c9989aa))))) (q (q (q (q (w 0x140c64ec0ef09f1 0x16745d682ea993f 0x25a25d6ca9b153a 0x2c9c437893f063a) (w 0x24fc0208b0e9943 0x2cdc4b44ca3863a 0x1b844aa898b1946 0x328c2ed89c09947)) (q (w 0x1b840698ca1056a 0x270c2808a3b0dba 0x2a5443a87c70d96 0x1ea43d58a9d13ca) (w 0xb2c43b83550f42 0x2eb2651c8f512aa 0x238c4fb4ca583a6 0x140436e4915922a))) (q (q (w 0x328c2ab894a994f 0x257c18e89349953 0x27943e382f916be 0x21dc1aa87a1153a) (w 0x1b8451d80d306e2 0xb2c2ab89ad0a02 0x18ac02d88429957 0x1d2c3ae80e4995b)) (q (w 0x273c23e873c995f 0x31f46554cb18b3a 0x328e65188f51952 0x21da654c4d70e35) (w 0x32ce4418cab8f4a 0x263a53cca7910ed 0xb2c0e74cb58aae 0x32de6518cb4839f)))) (q (q (q (w 0x266265cc4750ae1 0x221a651cca3196e 0x19942e24cb78f7a 0x1bbc6008c169977) (w 0x1741b34cbd8a8a 0x1bcc37782790652 0x1bc265fccbd0a8a 0x2d9c4c94cc193ba)) (q (w 0x1bcc30d854b13ba 0x1e945fd83530de2 0x74c450890b1046 0x1bcc60a86ee9987) (w 0x1ad464084f6982b 0x18f44ca85091526 0x2d7c37d82b51262 0xd4c13983710752))) (q (q (w 0x19045b94c818de2 0x277454c8993132a 0x214c4418c810c36 0x152c2a48cc30f92) (w 0x15744c68c151402 0x1d2a640c90b1142 0x54415680c30eae 0xea45af83ab0142)) (q (w 0x251a0a8c2e9065e 0x26623abccbf1902 0x1d5e3ab8927197a 0xb2c1b883550edd) (w 0x22043dc88830f4a 0x328a3b7c8870e5e 0x23f460a47578eae 0x1682640c5451802)))))) (q (q (q (q (q (w 0x29145fd4cbf83a6 0x305c4918cc383a6 0x1bcc37783531802 0x30a60bcc810a8a) (w 0xd540a84c818eaa 0x1ee439782cb06e2 0x5464358875153a 0x24242b185610d96)) (q (w 0x32c2662c94711ae 0x74c2ba8ba90cb6 0x331e31185f49963 0x332631384c30d2d) (w 0x305c662ccc5132d 0x1bcc1a98cc2982f 0x25544cc89c30a8a 0x1042124c17982e))) (q (q (w 0xcc405081349997 0x33363b6878f047e 0x333e00a80110075 0x1d5e6518757182d) (w 0x305e1aa819d0755 0x328e2c782490c25 0x2a841744cd193ba 0x3356282844c99a7)) (q (w 0x267a66bc51118d5 0x1e4c11f4cd98aee 0x14146354793826a 0x23e45e1890e98d7) (w 0x31640714cdb9202 0x1f4a62cc2f90522 0xa3c10a43bb8776 0x15dc4dd4cdd850a)))) (q (q (q (w 0x234048821a99bf 0x8142068cce99c3 0xb6416d8830840b 0x31d62848c7499c7) (w 0x8525accb8516b1 0x1ebc5cb4ce58f0a 0x339e0de8250972f 0x107a51ec57b1479)) (q (w 0x142464e4ce987d2 0x17c62f8823e99d7 0x33b63d48a950211 0x256c4988ceb1319) (w 0x7c3b1810899df 0x143c49947638042 0x327c4d14cf18a02 0x31cc0614cf38aba))) (q (q (w 0x29be537889498e7 0x33ce4b38cf31279 0x30a67ac0131081 0x4c4014cf78142) (w 0x33ee3b6813499f3 0x33f60c4855b139d 0x265267fc2830431 0x27a2680c9910c8e)) (q (w 0xb4464349e983ce 0x340e05d8b7a990f 0x1b344358a9d16f5 0xb2c1ae8b0a96f7) (w 0x34161f484229617 0xd4c23589dd0de9 0x1214174808500ee 0x5940578149078a))))) (q (q (q (q (w 0x139429985310176 0x341e2a28c0109c6 0xd40178c7111a5 0x14cc0958b8898e3) (w 0x34263dc82cb0a8a 0x342446f891102a1 0x158c2ab8cc506e2 0x546366886b0ac2)) (q (w 0x14cc09583711711 0xb2c0a8894b0a8a 0x21ac3dc8557198a 0x2a745cb41518d9a) (w 0x33cc49e85031a0e 0x155c4d6855d1346 0x341e3dc87c699e7 0xb2c1aa8b5f065e))) (q (q (w 0x4ac1b88cf31a13 0x5444d685450a66 0x331416583290aae 0x3316252841e82a3) (w 0x33ce0b280af0195 0xcc10bc1d3042d 0x33cc29b4d0b805e 0x343e2c786c49a1b)) (q (w 0x187c34b4d1185b2 0xdc458c461f8982 0x3456443872f1a27 0x14ca68bc2db0d89) (w 0x346e5ea8d1999e6 0x34761e1842907c1 0x1514684812b0a65 0x1f46688c069a3f)))) (q (q (q (w 0x27140a4805f010a 0xf1467980c9018a 0x14cc27284e3090a 0x30042ae8cf10a62) (w 0xca431e8d1f0a8a 0x1dbc37d49c582a2 0x1dbe1b8851d138a 0x2c2c17480bd0269)) (q (w 0x1f243a087a50ee2 0xd546898d090c9e 0x158c46f89111356 0xb2c37d8a890aae) (w 0x54468a870f06e2 0x155c4d549c58eae 0x34c17c895e99a3 0x24d451d87b1193e))) (q (q (w 0xea42ab88f50f92 0x33441b88355056a 0x1d5c0a8870f0596 0xd5464449c5938a) (w 0x271268fc3711a13 0x14144eb476f8ede 0x32ac3e48d12938b 0x54c0e5879293af)) (q (w 0x2fec197832d0142 0x1e943dc81cf05d2 0x193c32087c90f8e 0xd5415a86fb0752) (w 0xb2c4ca856306e2 0x14245e04cab8a3a 0xd4c1974bc181de 0x21e628888789a43))))))) (q (q (q (q (q (q (w 0x348e0778509024d 0x2652692c7db07f5 0x32ac443872f1a3e 0x244466689ce9957) (w 0x155c327864111be 0x2a240a981cb0306 0x2fec0e7832f0df6 0x1e943dc8a6505d2)) (q (w 0xea43e487c70f8a 0x33441b88355056a 0x1dbc165870f1956 0x5220e5c1510eae) (w 0x6440598cf30192 0x140451d853309ca 0x15744a589490a8a 0x5440e583290aae))) (q (q (w 0x23920a8c1cb128e 0x13144a241cb8126 0x1dbe2a284e4839f 0x283a655c50309c9) (w 0x13fc2714ccd8392 0x31fe0a88c7e9a3f 0xcc22c1c5830e35 0x1a5a693c2350256)) (q (w 0x15c2694c4c308fa 0x1cbc40e4d2b82fe 0x34be0d180c29a5b 0x33f2698c7370e7d) (w 0x269431386290e7a 0x6842b78d230d3e 0xa344b4893f0332 0xec465083a9007e)))) (q (q (q (w 0x86c10a886f164e 0x2a745f187890f8e 0xad40e988770f4e 0x31fc38789c106aa) (w 0x249447988bb0eae 0x13a23abc15112aa 0x12141f04c7f99e6 0x7842d64ca1878a)) (q (w 0x79c4764d238b02 0x34d60d183ae9a67 0x11269bc57d0fa5 0x190437d40458e66) (w 0x33860e98ce09a73 0x1a7269dc64f0df5 0x1dca69ec0930122 0x74c5ed4d3f9412))) (q (q (w 0x2f6a6a0c82317b7 0xd9a6a1c7a71412 0xabc1d44d4584f2 0x4c409680c29a8f) (w 0x294c676888c9a93 0x86010801f1506 0x2a0e0d68259047d 0x1b3450cca1905d1)) (q (w 0x352e541832c99db 0x138a6a6c0ad0195 0x134438b4d4f87a2 0x354e33285c69aa3) (w 0x355600980150071 0x23626abc3df1a3d 0x15f44fa48d98d86 0x2f416782e893eb))))) (q (q (q (q (w 0x80418d822e9ab3 0x13441f584f29ab7 0xbe414682fa87d7 0x357e0c489ce9abb) (w 0x162c40d4d618946 0x64407c4d638b12 0x359e34087069acb 0x35a60af825f0e79)) (q (w 0x35ae01a873d1ac1 0x35b62bd82cd0fa5 0x166265dc5871975 0x11c41ec4d3f9a7e) (w 0x35c61c683489adf 0x166c6b9c6bd05cd 0x35de41187a51aeb 0xbe46ae83750e8d))) (q (q (w 0x35ee54d88509af3 0x19042cc8d7d96e6 0xb7401e4d7f8aee 0x16626c0c6c50162) (w 0x8f26c1c5731a9e 0x1b2a6c2c2870362 0x362634b8d8794be 0x362e1a5826d06a1)) (q (w 0x10526c6c7d30f5d 0x4fc29b4d8f8786 0xdac6c682f89b23 0xfdc1fc89d09b27) (w 0x1f863f084229b2b 0x2f862798be10b61 0xeaa5b3c1d516cd 0x64c1cb4d979a5a)))) (q (q (q (w 0x366e2f086e29b33 0x6926cec6770e01 0x6360948125031a 0xad46bb87c90751) (w 0x1e5c38c4d7783a6 0x21ba6cfc3f30eee 0x79c10a486f856a 0x368e15a82149b43)) (q (w 0x14246d2c31f0dc1 0x15e42bd89f29b4f 0x36ae54583aa9b53 0x155c3fb4dad8346) (w 0xa4013818c9b5f 0xda4381406380c6 0x1c0a6d9c3ab1b63 0x74c3954db58722))) (q (q (w 0x1c4e0e987129b6f 0x15c2339c6730dfd 0x13f44304db9833e 0x36f61bb82f69b77) (w 0x1bea6dfc24d0c25 0x1fe21c1c3830522 0x3706424837105ae 0x370e0ea835f05cd)) (q (w 0x3716379835305d1 0x1a626e3c4c50ae1 0x9426e4c2af0522 0xe942b84dcb8676) (w 0x1eb44388be30d3a 0x186c5b24dcd90e6 0x6841b083aa9b9f 0x374e28384f89ba3)))))) (q (q (q (q (q (w 0x375615782910d39 0x55e1d781570751 0x2c1260bc36f182d 0x15cc3624b0583ce) (w 0x13f427f84109baf 0x21a44f282fa9bb3 0x15dc4e64ddb8d9e 0x377e3da82fa9bbb)) (q (w 0x2da26f0c3b708ad 0x13ca6f1c02d0052 0x107a5bcc6cd16f2 0xbe223bc3d708ee) (w 0xbe26f2c38501ae 0x17321c2c385030e 0x154c3fb4de78412 0x217c6f5cde31bd3))) (q (q (w 0x3c006800b1bdb 0x37c62808c109bdf 0x37bc4308df39142 0x37be007800d0016) (w 0x37d629d8c011141 0x1c2c44e84c50039 0x2184608870309fe 0x217c6f187f70aa6)) (q (w 0xddc45e8df50ae2 0x21cc3d681a306d2 0x37bc42088970d9a 0x37d6005800d001e) (w 0x1fdc2ab8be71179 0x22d4456885f1bc6 0x8a440182b503ce 0xbdc1d781dd0556)))) (q (q (q (w 0x21d44f2872f1bea 0xac0d186cd10d2 0x40419282c9004e 0x2c6f78841112e) (w 0x1b8a013c00f001a 0x15d4402402b8bae 0x22b61b58b16912f 0xd4258bc253069d)) (q (w 0xe7a6f7c24d071e 0x140c6084df5854e 0x34c669880429bef 0x364a6fcc24d06a1) (w 0x37dc42f4d938592 0x223c007800d0016 0x2b744504027804e 0x340058dea911f))) (q (q (w 0x6846d54df7801e 0x37ac4524dfb86c2 0x5746e382b69bd7 0x15c1b082e90762) (w 0xd7c58482e680af 0x9c6f688a49613 0x9e005800f001a 0xad4452c4c50d39)) (q (w 0x37b63878aa49b8f 0x7c26fec2810751 0x6ac17349df93be 0xa346fe4dff8366) (w 0x38063bd81f09bfb 0x2d7a701c0ef064d 0xa8c1054e0586d2 0x381e1c687068417))))) (q (q (q (q (w 0x382638386a50e05 0x1c1a705c2990581 0x175c6ad4e0d8cfa 0x119433486109ab7) (w 0x18c2818dea9c1f 0x18e006800b001e 0x22d4708c70b0e05 0x15c42ab84c5117a)) (q (w 0x13fc29d889d116b 0x378c6088c010fee 0x68c36988730f5a 0x18c6fb8861100e) (w 0x3006005800f001a 0x22f458c838d0ff1 0x1b4c43a85570e5e 0x340058de30fee))) (q (q (w 0x22f61b48027001e 0x3403188071802 0x34420800f0016 0x37aa031c00f0016) (w 0x2c00680631be2 0xd4c5af4063801e 0x18e03188a09803 0x1bea6f8c3e913c1)) (q (w 0x13fc6084e138ca2 0x385607b83169823 0x302a45ccdf31171 0x223a6f9c3550596) (w 0x9c363832701de 0x217c6f588b900c6 0x223e005800f001a 0x218245cc41109f9)))) (q (q (q (w 0x340058df71822 0x22f44034c11801e 0x223c18d88410632 0x34005802700c6) (w 0xa45a048bd801e 0x1eb445e88b5005a 0xc6c42086c910e6 0x223c18c88070346)) (q (w 0x378c3fb8063004e 0x2274005800f001a 0x754177400b9822 0x2c450400d86be) (w 0x3e38587008017 0x9e2c3867b1b7d 0xbaa014c0db020d 0x13a2016c1cd059a))) (q (q (w 0x18e2a286f5187e 0x18f4323888b1009 0x161c33b85cc911f 0x228624e8d5e913b) (w 0x223a45ac2c914e5 0x9ac128488f8016 0x22f62ab883084d7 0x13f43fb855310c1)) (q (w 0x2c2a28039007a 0x2d061bb8dc094e7 0x522608cdaf1061 0x14cc19e8c3f82ce) (w 0x1bd45ae8c11067b 0x3046005807d14e6 0x2f3a6afc50111a9 0x1bd26d7c353058e)))))))) (q (q (q (q (q (q (q (w 0xcf6005807d067a 0x13946d7ca451b5d 0x378e13982c09b83 0x11a26e5c26d1b95) (w 0x1c7440d4deb890a 0x21ac54d8deb0c2e 0x36bc27483d10d92 0x7436180811082)) (q (w 0x1bd46e5833d1822 0x22f2608c00b00fe 0xcf43fb8c110e12 0x15146f4433d8dde) (w 0x2c6af433d867a 0x30462868120917b 0xe401e833d1b75 0x1434065433d8016))) (q (q (w 0xf7c6afc4e309d2 0x9e431d8c191b5f 0x10ec11688029b77 0x1fe46e084e91986) (w 0x27fc0ed8de302de 0xd4c13c8dbb13ba 0x1fc01b87c30de6 0x1a44539833d0076)) (q (w 0x172444b4cc38016 0xf41e8843b0b32 0x225e00586c30076 0x13a40b285331bd1) (w 0x1b244358a9b112e 0x13f44308a730c36 0xcf44ee8039007a 0x17226e0c00b0f86)))) (q (q (q (w 0x15d440188050bb2 0x21ac54d8599197e 0x370427183d10d9a 0xcf430d86c30076) (w 0x3706005803d14e6 0xb1c6e08ddd1035 0xb1c63d881a9b83 0x1b1c064851898f7)) (q (w 0x2c01c803d09fa 0x18cc1f084e909c6 0x1b244358c7b13ba 0x29cc19e87c31b82) (w 0x298444b46338016 0x59427484e507c2 0x14c4244846b13ba 0x18cc26787f70a66))) (q (q (w 0xcf430d80810f86 0xf427e886114e6 0x1322319c00b0072 0x2c19e80810d52) (w 0x200c2ec88048fef 0x31ee2cc8cbf0aea 0x200c15a8b411a69 0x210438485e11062)) (q (w 0x282439788710d92 0x1a9c00e8c7b1052 0x201c37987f70896 0xf401b80c902de) (w 0xf841e884e50c36 0xcf453984e30926 0x49c0654b418016 0xe401b86d7034a))))) (q (q (q (q (w 0x1c7263dc00b00fa 0x31ec4208dc194c2 0x206c37987f70896 0x2a644ee801d1b76) (w 0xf4424983e11682 0xdc3e184e509c6 0x2c539833d007a 0x18ce31988409683)) (q (w 0x18dc60183e109d1 0x36ee24983e098f7 0x13a46e5c16f0195 0x143c36a8dbb0de6) (w 0x29cc19e86330a16 0x278c56746339682 0x143c43088411bd3 0x2774065881b15c2))) (q (q (w 0x1f0c63d816f003a 0x17244028b410072 0xec01e86c30c66 0xcf46dd84e9101a) (w 0x2d2263dc00b14e6 0x277400e881b0c7e 0xcf430d87c31532 0x1b244388be3101a)) (q (w 0x1b0c31985c9100a 0x37ae005803b007a 0x200c11686ab0581 0x7246f580651752) (w 0x1b244358a9b147e 0x201430d807f006e 0xf436186330b92 0x31ec379833d0076)))) (q (q (q (w 0x20c2355c00b14e6 0x22f438488610aba 0x31ec37986ab1082 0x123c3fb46ab94e6) (w 0x21ac54d8897088e 0x186c01b8cc30d92 0x1aac2858841067a 0x2c01e86331682)) (q (w 0x300c35486f2891f 0x2a6c44b84e9088e 0x123c00e86c910d6 0x18cc355850b1082) (w 0xcf430d8a731682 0x2c01e80370f86 0x5cc0b4834c867b 0x18ce00589fe891f))) (q (q (w 0x27ea354c00b13b9 0x2c03546ab8016 0x1fde0058a2880d7 0x2a6244bc00b1401) (w 0x2c57849dd8016 0x896005822493f7 0xf2445c00b1115 0x2c46a403d8016)) (q (w 0xee005803a91ab 0xe2040c00b0101 0x2c03e40398016 0x237600588dc80fb) (w 0x23a203fc00b00fd 0x2c31748e98016 0x27fe0058cce8c5f 0x3052102c00b0409)))))) (q (q (q (q (q (w 0x2c6c04a018016 0x29ce0058cc09453 0xec2005c00b1aa9 0x186c34a86f506a6) (w 0x2bc62a989129533 0xeaa5a0c2b313ed 0x21d43978c1596ca 0x31ee18581a30da6)) (q (w 0x330611686db0451 0x2d22661c099012a 0x18f42d68b8f10a6 0x247c5fb861b0aea) (w 0x245c2f089070bba 0x25ba667c1dd0bae 0x35ca699c99d1a66 0x8c2d045938b26))) (q (q (w 0xa144e745a1804a 0x355637d8a8902fe 0x4c00880151091 0xffc2e44d739202) (w 0x37ae0ff85c69b03 0xd944ee4df78ba6 0x32a270bc6f30dde 0x5cc0354ca989aa)) (q (w 0x14042714e19892a 0x1b2c52f86989c37 0xa0c69d4e1d856a 0xb7416f88489a77) (w 0x387e392884c9093 0x82e189820b0621 0x1b7a710c61d0be5 0x38962ee8e238636)))) (q (q (q (w 0x389e0e98af510ed 0x38a62ce86bd05d5 0x4a409380ad01fd 0x38b605a86c49c57) (w 0x281a61bcc370411 0x36ea717c7d30f5e 0xf1c1f04e31878e 0x1a8635086ee9c67)) (q (w 0x176c71984e31215 0x38d636e830b00c2 0x17843d58b7f11f9 0x360c1f080bb1052) (w 0x163448584e309ca 0x1bbc1a9861b0c76 0x17c0308e350de6 0x14da6c1c6dd0616))) (q (q (w 0x2cc3e14e35828e 0x244c23585330b1e 0x13e42ab8af70796 0x1842ae890f09ee) (w 0x38de03c807700f6 0x249a71cc3c707c9 0xc2c71b8e3b8e12 0x142c0684d839b06)) (q (w 0x330c47e40d18a22 0x16c421181dd0082 0x243c47c83f3098a 0x241c48585010a1e) (w 0x163c48b81db01a2 0x17c02e80cd0b0e 0x207c5208d830ae6 0x13a2068c8270fd2))))) (q (q (q (q (w 0x242c71bc50b1c66 0x360c185806101a2 0x23f462b8ba881a3 0x142c5c085e10daa) (w 0x2e0648b8d830616 0x333c4898567124d 0x8346798b450a6e 0x242c661850f09d2)) (q (w 0x186c3018ba911fa 0xc2c03c807700f6 0x163c02f81db1b06 0x2d443774b45922e) (w 0x2e047198b450616 0x243c06880610b1a 0x246c0d789fc968b 0x161c5978b4493fb))) (q (q (w 0x360c2b980d113fa 0x11ac57b892681a3 0x161c2c485cf148e 0x247c185807b00c2) (w 0x18b43594a4781a2 0x2d2a57bc09b0132 0x26c04c86b30cce 0x180c29b8af0965f)) (q (w 0x1f0c0578501121e 0x38dc066858f0b1a 0x242c030830b1b06 0x2d1603d807900ee) (w 0x82c0e98a431201 0x2cbc36d85dd11fa 0x16343e180ad168a 0x2ec06683f30b1e)))) (q (q (q (w 0x142c71b890f120e 0x291c48b890b0a02 0x15cc03080d1123e 0x3466c1830b0d86) (w 0x82e2c685871bb1 0xd42521c147069d 0xb2c1a989051c0a 0x180c30780630dea)) (q (w 0x2a7405786c30a6e 0x1b2443a872f10d6 0x31447c80d11246 0x3342c7858d0f86) (w 0x18e18584e909c6 0x1f0c056820b17b1 0x138c066858f0b1a 0x18c489830b09d2))) (q (q (w 0x18e03b807900f6 0x16b415a81dd15f9 0x247c0d18a990762 0x10ec04c809516ea) (w 0x184719850d11f2 0x21d439788711426 0x1bd41a9859d0392 0x21ac54d85990c36)) (q (w 0x18c1e885730d92 0x3444918587122e 0x13fc4878b4b0616 0x82e03080631c66) (w 0x180e3648a1b0b39 0x248c2b9820b035e 0x82e03183d101a2 0x3444918dc1123d))))))) (q (q (q (q (q (q (w 0x291e30d8af89437 0x15744938a1b16ba 0x344491830b0ae6 0x2be648d806307a2) (w 0x18c1e885731745 0x286c2ef88fd14c2 0x38cc1e880d11246 0x286e48d806100c6)) (q (w 0x249c31e870b0d6d 0x26c04c8b570b56 0x245c1f489e30ae6 0x26c04a844b080a) (w 0x1840318e330416 0x2b4a57ec0d11246 0x2bf448f863f0c3a 0x112c1f48405122e))) (q (q (w 0x25457c890f1436 0x18c71983d10136 0x286e48d820b00c2 0x10a44f081dd0459) (w 0x38cc04c809507d2 0x23f402f81db00c2 0x21ac54d859d03a6 0x161c48b83d10d96)) (q (w 0x163c2b980d11246 0xc4257cc0631436 0xe3410fc317043e 0x2924487855d124e) (w 0x24144808af90896 0xd4c17482cb0592 0x186c0e986f511fa 0x2a6c54e85990b3a)))) (q (q (q (w 0x1f0c05686cb10d6 0x139405d8a1b0b1e 0xf441e38e330416 0x26c04a806100c6) (w 0x248c18586c30ae6 0x9841d4406381a2 0x18e031890a81a3 0x1caa105c3cb0821)) (q (w 0xad41d84a1b8c3a 0x2bf6233853095f3 0x2cbe24e84a70d2d 0x2dc51682dd0f85) (w 0x2b560208ad4945b 0x2d161bc865b0df5 0x26c04c866d173d 0x2d460ee8a849697))) (q (q (w 0x2df25a0c2af1681 0x80447e8b818082 0xb241744b9f83ba 0x2f660318bee9747) (w 0x360e06580b10d89 0xc7c2ae890f17aa 0x17428585e10dc6 0x8a26ecc30b00c6)) (q (w 0x76c71bc5d7041a 0xf0c27d8bcb0dc6 0x14045ea83e10036 0x1e402f80611c36) (w 0x2f2e1858099012a 0x2f2c71ec55d121d 0x2aaa6ecc90b1bb2 0x18f432389170bb2))))) (q (q (q (q (w 0x10c6824e3f80c6 0x13143a3873309ee 0x140c71f89070ac6 0x22c327855d121e) (w 0x23e42b0820f117e 0x1f9c1bb890b0df6 0x1b2c4348a6510e2 0x2b6448047339246)) (q (w 0x28f40d5872a9a0b 0xbe46de80d503e6 0x341432386950592 0xabc3a589cf14ae) (w 0x1ccc0d18563075e 0x29944f2872f0ac2 0x248c365886910ea 0x22fc04588891bb2))) (q (q (w 0x1cce107890106ee 0x77447c831f0461 0x2541648a85140e 0x33345ea4dd98132) (w 0x774485890f045a 0x2541648a851bb2 0x1ec43d2830b0132 0x177448083771106)) (q (w 0x1bba666c733123e 0x333437d4dd98c5a 0x3412666c90106ee 0x3334682c92314ce) (w 0x36f416386c4999b 0x18c2e985c703ba 0x39061e484109c7f 0x17c3e1814704a1)))) (q (q (q (w 0x93c0a447c380f2 0x1dc02e87c3002e 0x184c23387c38a66 0x244c031862d0c22) (w 0x1dc03c807b0aae 0x38fc48b86511236 0x1b2c43489e50616 0x1ccc48f8ccd0c7a)) (q (w 0x76c1164e3f9202 0x390e04c809500be 0x38fc49185dd16d9 0x1ccc48f8ccd0c7a) (w 0x2dca399c09b0132 0x2db6320887d90fa 0x1b2c43489e51509 0x247c5da870f1246))) (q (q (w 0x23f41bb864703ce 0x22d25dac9010e66 0xc2c0e98db71b9e 0x248c480873311fa) (w 0x186c1a98d76999b 0x2d4a6e7c6ef0de6 0x2a6c2e388510baa 0x186c374859b186e)) (q (w 0x247c15a806300f2 0x1b125a9c8fd1742 0x2d4c30986f50676 0x1d5c0e989051b9e) (w 0x1bdc03b839f00c6 0x1ccc47e837700f2 0x2e8448f830b1202 0x2e8448f86411236)))))) (q (q (q (q (w 0x2ed448b863d199a 0x119c51686c496a7 0x15dc48d85310a66 0x1ec2ab891316a6) (w 0xc2c03c807700c6 0x1bd430d887c945b 0x24041bb83a906a6 0x23f415a8a2d0616)) (q (w 0x2e6c487487d8e66 0x1a74262855d120e 0xad443e87cb17c6 0x21f6516873311fa) (w 0x246c30d857715a1 0x37b433286b9035e 0x2645d085cf0e1e 0x21f448f4ad18136))) (q (q (w 0x28b4480837715a2 0x79c52685ac90fb 0x2c02526c3770aea 0x21f46824ad18c52) (w 0x23f45168a4d122e 0x1d5a399c9010e66 0x241243ec6f7041e 0x221c3978bd91a26)) (q (w 0xbc42768cdb0df6 0x38f453489230e66 0x2d4e03186c4945b 0xdc44828bd90e65) (w 0x1f3a516ca2d1743 0x2643598af70c36 0x242a3e7c9230136 0x57c39e4bb589fe)))) (q (q (q (w 0xeac23b8d68986f 0x1be41f489cf075e 0x2e7c2b885cd0ac6 0x2224326864f098a) (w 0x18f403188bf0116 0x2e7e0d18733145a 0x32be45f808b195d 0x1584657837915b5)) (q (w 0x434085809f0ac6 0x1f3c2e988fd0082 0xbc40d18b9f123e 0x2a5443887e70f12) (w 0x21d439788730f5a 0x1ccc516863d0d92 0x15744878bb5120e 0x74c66e47cf9246))) (q (q (w 0x242a56dc5d311fa 0x1f3c47c8bb58a06 0x33123e7c55d121e 0x97c15b4caf8976) (w 0xeac0208b9f04bf 0x68c0858907075e 0x13dc47c80d3080a 0x1d43cf8c9d09f2)) (q (w 0x22c5d08a890ac6 0x21c43f38789117e 0x1eb454a886914ca 0x1b2443a872f10e6) (w 0x243c49187cf0e66 0x7cf8aba 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,15089733908562725355524),(5,7600842271575050961040),(6,20669898772),(7,140203907727550),(8,927837191354343568),(9,927837191689978000),(10,927848737300267152),(14,1080970574069645424),(16,83570937184261),(19,1062978720179380399),(20,10330568524683647590420),(21,1121523315305283753),(22,20669816852),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,213310087823369),(35,145140367032329),(37,92369178460297),(38,109961364504713),(39,13423149193),(43,58492522948272412197837974962299994141),(45,15089778950057228369924),(49,1859729),(53,112161730035856),(58,14942214005766452543494),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,16107577515),(97,1243008891927830546),(101,85772108734610),(102,128657424294033),(103,116558702747794),(104,1441211808303513645),(113,10256777031044749778962),(114,10256777044239291965458),(124,819742003801809042),(125,963857191877664914),(126,963870386017198226),(127,963870386419851410),(168,139649252057147),(171,175926021586973),(176,129660688624812113319378964),(198,7969822187946138304648),(210,10805821596),(211,10805805208),(215,128657424261157),(218,130869835760325128897200163),(229,279798931323641768027426439172),(231,900812292034797608),(232,1603340847884378153),(236,11275640994),(237,11544076450),(248,10846928735012546469922),(249,10847144907794660253730),(250,10847144912193109426215),(258,571993285255278369058466283664),(260,819750800968704162),(261,1035952722691031239),(262,1035927981531652258),(265,84626615338611193600483348),(267,162730472685576),(271,8597038522895112151190),(273,65289669010055928265121957),(274,121510330466448),(290,8781713157803979694253),(303,11216124833512066236456),(305,175926021562405),(309,837765199679496354),(328,1396176911071592495),(329,126941269622481847776002086),(330,1400997),(347,11216124826914795126824),(351,97318457409704),(352,131953275027628),(353,131953275027624),(354,131953275011240),(389,1810577),(414,959373385271623826),(429,7932955736791659724953),(449,14094708658021262049327),(450,1396185707164614687),(460,139650796044470),(461,1121514519010992287),(477,1878046129221296178),(480,126034132625999394608021571),(492,1459208065542299714),(496,112163609419970),(497,116561655931074),(498,116561924366530),(499,116561924391109),(501,1540278906216013846),(509,12027664488512367419458),(519,963883583378350274),(520,1035941177416278210),(521,1035945575462789314),(522,1035945575865442498),(524,140204444623063),(539,72846562344929316084162736),(569,7343049350197241128486661276581930),(571,1477231810236194886),(576,126034501605920164077453380),(583,995399983804268701),(611,114912791199944),(612,131955422773452),(613,131955422773448),(614,131955422757064),(620,14757800630218675208210),(622,9187302805307043135638),(705,119989835645858775448993796),(713,169332106354748),(719,140754602614943),(720,23891640325),(727,175924880646176),(736,170982581846078),(760,90069069184355891866329122),(763,109411956134739388129689642),(769,66527030706212),(773,855787295843999891),(783,13577312605488443662409),(791,596759038692807993911825105040),(793,1067482316988178576),(814,2271904730338006148787891343589382),(825,140754603090127),(839,170428463505430),(848,1153061708514533596),(852,130307899752592),(853,71939757254702510428618896),(864,237501088940082),(905,66527702114345),(906,66527836299334),(907,14499438098204019703812),(908,12617964804669589348377),(909,14647012050793696116740),(910,195720653922372),(911,14794586003383372529668),(912,14942159955973048942596),(913,14794631044877875544068),(914,15089787958356128956422),(915,140754603040999),(916,231454446207012),(917,66527702040612),(918,4685968424769788723238),(919,3547457),(920,8523364143188296319128),(921,12215001215),(923,3252489),(924,3350793),(925,2547993),(926,14499483139698522718212),(927,14610163604140780027908),(928,14794640053176776130566),(929,14942204997467551956996),(930,124825206662251983023669283),(931,14351918195407746891782),(932,34156213174254881469030473),(933,14610172612439680614406),(934,15052948535398028034066),(935,14499546213186741485586),(936,11806163931544514986007),(938,3219733),(939,17047027771),(942,3252503),(945,18790686725),(946,3449113),(947,544996034964373574),(948,3547417),(949,3186971),(950,3219739),(951,120411020501140),(953,233103042428978),(954,231453774987314),(955,235302065684530),(956,3186983),(958,153933574250518),(959,3285287),(961,2548009),(963,3449129),(964,3481897),(966,3547433),(967,3219755),(969,17614096474918247351157474233877225490),(971,3514711),(974,3285297),(977,100617327698065),(978,3449141),(981,3547445),(982,3514721),(984,3449143),(986,3547447),(987,3383611),(988,3416379),(990,3547451),(993,8670960626971054530705),(999,1117019710912716846),(1000,3416411),(1001,229254751731762),(1003,3219781),(1006,3252551),(1008,1616836251590639624),(1010,3449161),(1011,3481929),(1012,3514697),(1014,3187019),(1015,3219787),(1017,3219805),(1018,3219821),(1019,1067464723593920656),(1020,873800593164091450),(1021,3383639),(1023,3449175),(1025,873790697559441448),(1026,1035934577795940454),(1027,873787398353469464),(1030,900826588974825544),(1032,2941281),(1036,235851418828832),(1037,1053948976305422442),(1040,17181958255),(1041,3449189),(1042,927846537807249552),(1045,3023207),(1047,1896075923175522342),(1048,1144020968852832382),(1051,3383659),(1052,3416427),(1054,3481963),(1056,1116999371088609400),(1060,873801144262352950),(1061,106664910282897),(1066,3023201),(1067,1062978720179642575),(1069,1017920730653180050),(1070,1396148323769270310),(1071,116561252991122),(1072,963876983758012502),(1073,170978219360304),(1074,4169428064409286533161),(1075,1071985919098699949),(1078,614088383898493834126666432648),(1079,11806425146921314607145),(1083,20670013481),(1084,1121523314298650777),(1085,1121523315104096440),(1086,8523309097),(1087,8117540287063394943170),(1093,8781690634857503539346),(1095,68311466874590560183525487),(1097,7932955736791659724947),(1099,121510733119632),(1101,118761551593629),(1102,1148547113099509926),(1104,14462612179995808890886),(1106,1657386792661884976),(1108,1080993118420090992),(1110,175925820317728),(1112,8043600154838470156311),(1114,66524480462884),(1116,8486470661089399423126),(1118,9187446939738250166418),(1120,1071984270166769859),(1122,15772180658),(1124,195720318378052),(1126,109411956125732189210689610),(1128,1612358492768493606),(1130,972895730032459922),(1132,71939757146614470708412578),(1134,72846562340430664325890192),(1136,8781690634857772081315),(1138,2292112845403273363680678060802052),(1140,589330491430527478378198753424),(1142,1396149973305188390),(1144,139652607492183),(1146,17047437526),(1161,981897980142665818),(1162,4665206772184756009858194104090628),(1250,136904701567177),(1251,8560329690579088072873),(1252,972895730301067417),(1253,1071986469458452675),(1254,66527030820914),(1255,14462598659850004201478),(1256,1582191371073917402547305542893572),(1257,2089281327771555914135819929124868),(1258,8338914723447854104771),(1259,69822948122649),(1260,1720444884026351671),(1261,129207382008015),(1262,132507057225872),(1263,12628761323979081256974991411682344964),(1264,66527366266918),(1265,2941049),(1266,3383607),(1267,3088695),(1268,4464575970687882510377),(1269,170427993604118),(1270,123875410563966681466545386598760192196612),(1271,837767947586076827),(1272,1062978719374139562),(1273,14351864145614343290884),(1274,1612350796187099174),(1275,1582216129875072045039775274549252),(1276,17114800318),(1277,1153054010053722256),(1278,13135135742100748771426),(1279,7600842276523591581840),(1280,140752254099600),(1281,15772475570),(1282,11437445230550093021225),(1283,11437373172956055093273),(1284,3481957),(1285,124257901691062),(1286,120960977428627),(1287,169334790307876),(1288,140203705983135),(1289,3481959),(1290,2941239),(1291,2089303614319446410256819423412228),(1292,207261968777236),(1293,544997684500250660),(1294,17114734830),(1295,17114734799),(1296,170428262178854),(1297,7010609527555657932954),(1298,17181548747),(1299,29621708071789027054092296),(1300,1017922930213347477),(1301,1630363545428901930),(1302,9731825774),(1303,140204444623086),(1304,1076469725167599760),(1305,1630365194897940522),(1306,1071985917487964323),(1307,9408915964909761839248),(1308,1724912746170343449),(1309,136903627808918),(1310,1769969080590188548),(1311,195720318345252),(1312,3383655),(1313,8080520683831013228691),(1314,2531449),(1315,130300248866884),(1316,968391031363518614),(1317,8560329705974398525606),(1318,572017632728244265),(1319,1612345298024849487),(1320,1040449725718405270),(1321,20669939717),(1322,20670013445),(1323,3252519),(1324,8634062628077853401235),(1325,195719982514212),(1326,13208364209366475857993),(1327,3088753),(1328,2924665),(1329,421967250557172199599835663569578553819140),(1330,3383679),(1331,3137657),(1332,69827109437502),(1333,2924853),(1334,229251530129428),(1335,12214804485),(1336,13135135742100748836977),(1337,1153050709840855184),(1338,2547833),(1339,33249260510082084213694514),(1340,20871340073),(1341,130306155331784),(1342,1400642026651025416),(1343,1153058408234655928),(1344,129207314800794),(1345,1342130966160039973),(1346,170428463505446),(1347,170432825581606),(1348,210015244378174),(1349,2629753),(1350,3449209),(1351,2629943),(1352,990910679573176521),(1353,1153058409979502793),(1354,3514649),(1355,13208364209366475923529),(1356,11806907061221991489568),(1357,3416421),(1358,3416373),(1359,2302073),(1360,2629941),(1361,1612398075388420194),(1362,1153058409979633880),(1363,193520221159449),(1364,1148554810352271576),(1365,8781695141208057897161),(1366,140754603008207),(1367,77380144830929271837483184),(1368,8781695141208057634985),(1369,1612358493171146790),(1370,196819494158374),(1371,196819964190790),(1372,1612358493171146822),(1373,23891599365),(1374,1144019321196175518),(1375,3137893),(1376,136903627808791),(1377,1121523864993988761),(1378,169328481959956),(1379,1035941177416278213),(1380,23892639749),(1381,140204444623083),(1382,71939794188723605458084010),(1383,13208377722364716834889),(1384,117269973957713831009583108),(1385,495455339551440964),(1386,10920981438528873594905),(1387,2924855),(1388,210015244632119),(1389,89469403031591803434164271),(1390,118211795427478),(1391,8892402627248079315110),(1392,968391031161823382),(1393,8781695141208057831625),(1394,1144051209113419862),(1395,14228602941),(1396,121510263562434),(1397,1153041365200363714),(1398,70126220762173494508462216),(1399,819753549076562071),(1400,981897980142665815),(1401,14228742341),(1402,169881795051556),(1403,1085498367852478609),(1404,1441214007192395808),(1405,25234964625),(1406,129207382008003),(1407,1585329197415997465),(1408,14315015698961427202052),(1409,8781690634857973596329),(1410,4464607518428148195369),(1411,20670013476),(1412,1441321209710395437),(1413,169328750338073),(1414,1153061708514156719),(1415,153933305790472),(1416,14430027799),(1417,10331145064051032399880),(1418,175925551824927),(1419,579412764798963876194101248154),(1420,175926021677081),(1421,96723474268936069720817689),(1422,140754602647735),(1423,1720444883825385527),(1424,170430141227039),(1425,17114316911),(1426,119310501748881),(1427,175925887369241),(1428,17113669695),(1429,108202919603114775992000535),(1430,10883876259756947587076),(1431,202317723697231),(1432,13208332681418425950249),(1433,117107921231941),(1434,12617359453),(1435,1396148323769270294),(1436,11437373171306787651609),(1437,117571246064808974679588868),(1438,1477228511432826888),(1439,1603340847549096009),(1440,2292105426830165765949484571869188),(1441,14631485567),(1442,210015244574767),(1443,1657386792527667248),(1444,1657386792662171721),(1445,9445881520549642690705),(1446,111225344864161877822070821),(1447,1396149973305188374),(1448,170435509993527),(1449,1458321),(1450,169337475473444),(1451,13208440772759500111942),(1452,486442641329111076),(1453,66524480307220),(1454,140203907711196),(1455,175926021685273),(1456,13758865594),(1457,8634062628077853753498),(1458,15839494205),(1459,195720318378029),(1460,120410819035284),(1461,14698586314),(1462,4685981960860928032809),(1463,1121523313090568337),(1464,1612420071593664610),(1465,1657386792662171689),(1466,140203907702929),(1467,12483436605),(1468,544983389171138582),(1469,66523809259540),(1470,1333127614860410888),(1471,169328817545236),(1472,10920981438528873611289),(1473,128658297348243),(1474,227055728476210),(1475,8006720191787879833747),(1476,1414164371814629402),(1477,1612349146650828835),(1478,1071986469458731210),(1479,3449191),(1480,3137895),(1481,33249260510079333622497321),(1482,13208364209366475661353),(1483,15348663965047520157746),(1484,1121523864994128056),(1485,1121523315238314129),(1486,195728975347780),(1489,169328817659924),(1490,72241988714110318246510746),(1491,7969930299079226622021),(1492,195720318345257),(1493,128658296758419),(1494,15385557452097843511332),(1495,968391031162069145),(1496,140754602672239),(1497,140754602025023),(1498,119311441272977),(1499,169328817659940),(1500,196828621234246),(1501,1612350796187099206),(1502,1121524415823224872),(1503,169328817618985),(1504,9187446923243293974664),(1505,1121514516997415057),(1506,5152326321881675633144491138433198),(1507,1616854396015837264),(1508,38387564232380472663433271),(1509,75263565330339045240545425),(1510,1017915782582255762),(1511,169334790389810),(1512,8634062628077853696147),(1513,8707921669112951431347),(1514,1121517267924459668),(1515,127008023158985),(1516,12550856849),(1517,195720653922345),(1518,1612349146651091017),(1519,210015244632123),(1520,31133455808773400576704534),(1521,3481969),(1522,127008090284227),(1523,17114734823),(1524,1058470721700061338),(1525,1441214007192395801),(1526,3023169),(1527,15168135351),(1528,140204444573927),(1529,1657386792527724585),(1530,1657454962584191017),(1531,17114800366),(1532,9408681751339450286230),(1533,169328817692708),(1534,17114710079),(1535,1441178272192061472),(1536,175934544527385),(1537,1085497815008977040),(1538,8818439988574923710608),(1539,128656686538949),(1540,15705358435),(1541,486445388631785513),(1542,12483739699),(1543,103916332523676),(1544,64382716206256697879199880),(1545,596758434119163686108693807280),(1546,1441281637895094304),(1547,21475319839),(1548,131957302050973),(1549,1040435979809480854),(1550,11585127268431583174682),(1551,8523251547150365376681),(1552,1657454962584191024),(1553,9777125665127778091014),(1554,14363033691),(1555,196819964190758),(1556,108211478923908318168162326),(1557,119860995219539),(1558,8670987641972017627331),(1559,8670825501939333480611),(1560,8670825501939333439642),(1561,140203505017022),(1562,9187383865151929393302),(1563,118780393213842136129208324),(1564,14631485652),(1565,1153058407294771353),(1566,128657088454765),(1567,851282594758877330),(1568,855786745484361789),(1569,8670825501939333480623),(1570,109416420706174037771739178),(1571,8560118005452407636017),(1572,1071985919434211494),(1573,8670825501939333480621),(1574,9445818463007429746864),(1575,8707921672962852905130),(1576,126458199302230),(1577,15436775523),(1578,53881573171241),(1579,17181671533),(1580,3456766605433942619773933980811573315894378502),(1581,1153058409375260825),(1582,10441154401987918348292),(1583,206724830806106),(1584,1148549311249539162),(1585,140203773296739),(1586,1153058407294886041),(1587,117660227166266),(1588,119861130248250),(1589,1153058409308414153),(1590,1153058409308397769),(1591,1144014369366466619),(1592,180333329653767),(1593,188180185188519328770460614660),(1594,1153058408234410137),(1595,1153058408100192409),(1596,163418362088262686699541282820),(1597,1062929234773131289),(1598,8120655913),(1599,990909029164474520),(1600,1769930048330178578),(1601,1076477972109123778),(1602,1747412050193326098),(1603,1396185707433091094),(1604,1441214007326769193),(1605,995415378645057725),(1606,1080992566852010065),(1607,1657386792661942313),(1608,15121652085187000624538223610226065412),(1609,990910129817288857),(1610,11990734953972924284934),(1611,17115392637100354808231985657279463428),(1612,1878054926790713394),(1613,1878059874593038386),(1614,118761685704857),(1615,118211795673241),(1616,13624737989),(1617,1071986469458256035),(1618,15385557452097843511337),(1619,1153058409375523029),(1620,14647124667723489001476),(1621,990910129816936596),(1622,277331515939561721611654660100),(1623,1477241705975062596),(1624,3969705527225974478769626930729194447014248452),(1625,25703178281),(1626,14631469183),(1627,3137851),(1628,1585317651537240096),(1629,1085496718383702214),(1630,140752186941584),(1631,195720318058537),(1632,75263638950665110362030216),(1633,9187455922746370064529),(1635,13355938164155175510058),(1636,202317723713613),(1637,12101424440460393652249),(1639,77078208546462533378433169),(1640,131956026105968),(1641,176475643199508),(1642,75264192528649149941842056),(1643,1153058409308299417),(1644,128657222557782),(1647,136355146301539),(1648,19864559633),(1649,1144020970262388862),(1650,1873523836016967716),(1651,837765199746654375),(1652,1477290084553793604),(1653,136903627563161),(1654,66524480421908),(1655,1121512861219602456),(1656,1121515618521759768),(1657,10403119253),(1658,614080526323379183558149144696),(1659,1243008892129181717),(1660,510089935508051612032952303656),(1661,14499546182396724600850),(1662,14462639201593573113862),(1663,10920756244253853925384),(1664,1080990368634232943),(1665,169334790307881),(1667,2629947),(1668,1441214007326761001),(1669,19864559623),(1670,990912328101986453),(1671,15772041379),(1672,15772082339),(1673,175930383753241),(1674,210565000028185),(1675,15168102547),(1676,120960977141909),(1677,9187469461036331606168),(1678,128106796474565),(1679,990910129817329860),(1680,11585406492707991732250),(1681,1612349146650714147),(1682,14462634706242028232770),(1683,11585325479042056937522),(1684,1657386792661917765),(1685,193520221159455),(1686,2892097),(1687,1243011640975335442),(1688,188180185631259202587132502020),(1689,767592345487607791976542822441),(1690,175926021586969),(1691,1878059875398467634),(1692,1720444884228071486),(1693,1720444884227596335),(1694,202317723713553),(1695,486442641329258546),(1696,231454781825065),(1697,169882130669609),(1698,130304812990620),(1699,1441214007326769199),(1700,10183012588691168362517),(1701,6369414459848860486064506487029797),(1702,85772108750997),(1703,120960776314949),(1704,118780171884423603854295044),(1705,8892389116999288766630),(1706,970660447901263577446470516742),(1707,990910129817362633),(1708,169328817414163),(1709,9187518980837935972488),(1710,1396146124410445846),(1711,8117526769666905833618),(1712,14462567143999535185926),(1713,1053969321632612458),(1714,819740354534367378),(1715,140203236384958),(1717,188188346729172904513915453444),(1718,27985068067),(1719,1459207515786485826),(1720,9408686257138436554922),(1721,927841590474686518),(1722,1603450799382822948),(1723,508966135682007081),(1724,963211045192985788600021024774),(1725,3023205),(1726,1607847196761096233),(1727,4685981960860928081961),(1728,8560329705973458952358),(1729,124255284166805),(1730,1342104577746755623),(1731,3022969),(1732,544997684701659216),(1733,855786745484386458),(1734,170980635459634),(1735,1035945575865442501),(1736,990912328102273181),(1737,441397847418920982),(1738,17115575191167699038926681480905146372),(1739,194067963543584),(1740,860289795624386715),(1741,1121515067961442473),(1742,1153061708111863998),(1743,255045269985471699174772064281),(1744,10920936392637465042980),(1745,1333127614860410916),(1746,1153058408301404313),(1747,1153058408234295449),(1748,1751954682080706564),(1749,66524614721568),(1750,66524614721561),(1751,8117526771866264633490),(1752,17181958207),(1753,1441292635360165920),(1754,140754602647711),(1755,66527702040617),(1756,1585317651738239001),(1757,130305551278274),(1758,1396185707164614694),(1759,8781713157805590405295),(1760,66528037658692),(1761,20669939757),(1762,1387249437482827796),(1763,1657386792661884969),(1764,111232612894837719207133231),(1765,103914050592914),(1766,13909353998814208983103),(1768,21475344413),(1769,118210990121110),(1770,111232612894822326044344367),(1771,1458275),(1772,140753663516892),(1773,544965794837348374),(1774,66527634800690),(1775,1950088878576943126),(1776,12175256455500821782597),(1777,131954080358574),(1778,11437553313092523515929),(1779,589329282504743889796995547298),(1780,4464621031426389368905),(1781,8781695141208057569449),(1783,9408897926320587399322),(1784,109409527980070),(1785,59380540596265),(1786,1144045709810909342),(1787,8892402627248079102121),(1788,8670825501388973662362),(1789,8120680477),(1790,175925887361063),(1791,169328817528867),(1792,14462490573459618586658),(1793,9150553436196930125975),(1794,175934678728729),(1795,140203705983159),(1796,140203907686590),(1797,131954214576300),(1798,140203504820414),(1799,8892393622247847977167),(1800,17114734782),(1801,1720444883825385534),(1802,7932955736241568268447),(1803,1153054010523476112),(1804,1067474620406661264),(1805,1121517267924459716),(1806,544997684701659177),(1807,13540261456164526620678),(1808,13355951676603929215050),(1809,1153058409375260841),(1810,1153058409979240617),(1811,59380205051945),(1812,1603450796698271764),(1813,534854781291855223646099546248),(1814,15167840403),(1815,29621892683356498238521369),(1816,130307363242181),(1817,124808261599429),(1818,990912328102273171),(1819,41376947625860104459189814451766575240),(1820,124808798503109),(1821,141303955464318),(1822,14362484863),(1824,1035941177617612999),(1825,1044928033423900817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108816,get4 s2108816 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108816 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x247c48d8adb15ed 0x1e243e7864f0cae 0x28b431e86c910e2 0xd8465647cf9246) (w 0x36dc52d82ef08fa 0xc6400688fd03a6 0x222409081270176 0x15d404b80950116)) (q (w 0x1b244358a9d1536 0x248c39980ef176a 0x1f3c48b86510c8e 0x11e42b84adb945a) (w 0x99c1d8447988fe 0x158c3a34af784c2 0x11e457b862b107e 0x196432888bf0116))) (q (q (w 0x1cbc51686470cb6 0x2b6c47c81a310ea 0x245c36488730f5a 0x84a41fc9230f9e) (w 0x1e7c58082b702b6 0x1d43a383af0756 0x22c44485630df2 0x196c32c8647117e)) (q (w 0x16bc4398a95145a 0x21ac54d883f147e 0x1cbc56d88f90346 0x1f3c48b86c910ea) (w 0x11ec65c42139246 0x68c41f85990426 0x2a6c2ba8adb11f2 0x1b2443987ad10d6)))) (q (q (q (w 0x38f449187cf122e 0x32c0318d168427 0xc2c02e890b17aa 0x1ccc2ae890f1786) (w 0x6406542138426 0x1f3e00c887e8e67 0xbea41fc2c9140d 0x2a6c2cc487f94fa)) (q (w 0x29f64358a2d8aea 0x243a066c0cd09d1 0x2b6e06980db14a2 0x286a56fc66d15bd) (w 0x1c2436e4a1b8aee 0x249c28585d515ef 0x353c6e04b9f8426 0x2a6c185891b14e2))) (q (q (w 0x248c61986d310d6 0x247c17c8369173e 0x18c109892715be 0x11325d0c1dd1216) (w 0x2a6c4fe859907a2 0x246c279861d0ffa 0x171c2e4867707d2 0x2545cd85d5121e)) (q (w 0x249c56f891f0136 0x243a226c0630426 0x1ff61f4840509e6 0x246c5388ba71b81) (w 0x1ff44fec5cd0cee 0x21ac4348a9b0ff6 0x1afc22689230da6 0x26c04a8ba10d7a))))) (q (q (q (q (w 0x18c0ee8adf123e 0x2d32226c213124e 0x21c430e8a1b17c6 0x19dc36988fd1236) (w 0x173449185d90c7a 0x243c2028b9b0b92 0x77456f891f01b6 0x1ff6109892700c6)) (q (w 0xffc489846b0a61 0x171c2e485530cee 0x248c5cd85d5121e 0x11343da88750d9a) (w 0x1dc03d80610ffa 0x249c0ee830b00f2 0x214a226c0630426 0x187434c87fd9a82))) (q (q (w 0xad431e86771236 0x2dbc2ea88fd0b8e 0x84c4938adf123e 0x212c3624b4d80c6) (w 0x27f25cdc06307fe 0x2b7c48f809b012a 0x27f60318213124e 0x27f256fc3691635)) (q (w 0x1b344358a9b1736 0x24044fecb4d1246 0x2412226c1dd089a 0x1cf258dcb1917b2) (w 0x16bc20f82b71a52 0x129c251849d0762 0xe1c03a8355160e 0x295c3cc87bf0312)))) (q (q (q (w 0x7d43bd87810ef2 0x34c3be8b1b051a 0x2a543978adf062e 0x21d454e8be30fce) (w 0x1b4c435887110e6 0x22fc04588890346 0x241c17881dd0b46 0x7d61098927089a)) (q (w 0x37fc6fe8b2d03e1 0x21d454e872f1ab2 0x24141aa86cd10d6 0x7d442582d70766) (w 0x7d617888bf1112 0x1efe16b88771209 0xad448f870b0de5 0xda41d583af06a6))) (q (q (w 0x42c06987bf062e 0x21d454e8a950e5e 0x68c369886b10e6 0x84c49381dd0616) (w 0x113448381f50082 0x84c5fb892683eb 0x2b7e0fa89230f7f 0x242c05d81af09c9)) (q (w 0x1d943c3810d0436 0x131415a869d10a6 0x18f43368677123e 0x23f40d1804115be) (w 0x249c0fa892316de 0x1134483830b0426 0x42405d84e8835f 0x248c70d890f01b6)))))) (q (q (q (q (q (w 0x332c366890b07a2 0x13143b287e5151a 0x6c20741098082 0x175c5e585c91c86) (w 0x1b3447e890b1246 0x1a5c4298a8d0212 0x247c48d84c50c3a 0x1ec31e866d0cee)) (q (w 0x241c0ee830b00c6 0x249c0d78901089a 0x2ef449141098426 0x2a3421186cd0082) (w 0x17341f485c70fca 0x13140ee80630212 0x1efa0fac44d120e 0x30dc1d547bf8212))) (q (q (w 0x1c1c3318369108a 0x68c1598571165e 0x17b42d1808b1112 0x198a422c69f124e) (w 0xf5c42246639c3e 0x362414787c9083e 0xfa436688710fce 0x77403181090b9a)) (q (w 0x205442987bf1246 0x241c48f84c503ea 0x198a56fc213089a 0x166a58dc8bf0116) (w 0x11a2596c57b0356 0x184430983c90f86 0x1ec0308adf0c36 0x18c08485cd0616)))) (q (q (q (w 0x67c02b47c383ba 0x1de439e87990592 0x97414781f30ef6 0x286c6c4869f165a) (w 0xf5c3e1891b0c3a 0x2a6c54e87e7083e 0x1b34107886b10e2 0x214c3df89230bd6)) (q (w 0x13140fa87c9102a 0x168c0458889123e 0x6bc480844d120e 0x4242e683e90b8e) (w 0x27420fac1dd00c6 0x22c44480d701aa 0x12ec1e98b0f117e 0x1f9c54a84230842))) (q (q (w 0x104367887110e6 0x23f449181df03c6 0xfa40fa85d30b9e 0x18c08485cd0b8e) (w 0x2404226890703ba 0x1c345a54109835e 0x21c43c48216835f 0x23f402081090d9e)) (q (w 0x26c04c86b70ba6 0x249c0d789230cda 0x84c493870b0426 0x11dc422863a83eb) (w 0x8042e683e918f6 0x1f9c031805f00c2 0x23f42b888750e5e 0xda434f82af17e6))))) (q (q (q (q (w 0x2f8c34b863d0e0e 0x1eb4109892710e2 0x13140d186d310e6 0x2402226c1f5123e) (w 0x1c1c1b4844d150a 0x249c08486970c7a 0x27944388be30426 0x247c26286d310d2)) (q (w 0xda460a444d83ea 0x187448d86770e0e 0x21d4397844d0c36 0x247c18581a30da6) (w 0x1136109892703ea 0x1c2437787270c75 0x84c493805f00c2 0x113449181f50616))) (q (q (w 0x33606684e283eb 0x11360fa8b9f120d 0x212c4808adb1bb5 0x241c0848a03058e) (w 0x11de226892303ea 0x641ed80cb09d1 0xc2c080805d08ee 0x27aa23bc1f5120e)) (q (w 0x1b4c43489e515b6 0x7d448381091202 0x1aca084c44d1246 0x247c30d866d0ba2) (w 0x26c04c8bdb0b36 0x74c2bb8213124e 0x27f410088fd14c2 0x248c23b891b0212)))) (q (q (q (w 0x242c0fa8907089a 0x1d7417a80e48137 0x35ac3a58d950efa 0x37f45af84a30312) (w 0x1bd41a98d591bfe 0x22c444861b0c52 0x21ac54e830b117e 0x21d43978873152a)) (q (w 0x284c2ba85ab184e 0x1b244388be31992 0x1df2084c09b122e 0x1d1c02d81f101ba) (w 0x1f543ec877913e6 0x131425e828107b2 0x1a6459681d5076a 0x2ea451f85990d2e))) (q (q (w 0x309c2d58cc90212 0x15d445f808b1112 0x2a544388a1317c6 0x26c48b86c910e6) (w 0x1746c184e88213 0xf44185810100c6 0x26c48b85750b32 0x68c54c41f59216)) (q (w 0x1cbc185810903ea 0x8a2084c6c910ea 0x26404a86df199e 0xbd60df86c483eb) (w 0x26c0318079041a 0x13943e780ca889b 0x8b466185e11216 0x26404a805d00c2))))))) (q (q (q (q (q (q (w 0x11dc18d844c88ef 0x28fc47e81c903ea 0x40410989271752 0x1bbc30d809b122e) (w 0xc2c08489230e12 0x332084c213124e 0x1bbc30d859907a2 0x249c1858b750e16)) (q (w 0x26c48b85750426 0x26e4858109123e 0xeac1d88283056d 0x249c3848afa8213) (w 0x26c50488710426 0x1bcc1a98db283eb 0x20a439781a30616 0x7d410989270136))) (q (q (w 0xf44066890a8137 0xc2c377861b0b32 0x21ac54d891b0aee 0x84c4938b750d92) (w 0xd9c19a8a02819b 0x1bcc02f805d1b3a 0x7d610989270616 0x24041648bcf09d1)) (q (w 0x7241e882330632 0x178c2ba8a3f0b32 0x2a6c54e81f5122e 0x25448586d310d6) (w 0x105c04d88f90132 0x184377863b0c36 0x1bcc1a9805f019a 0x35d20fac30b1246)))) (q (q (q (w 0x1b4c4358a9b153a 0x361c5f9444d83a6 0x1bbc30d81f511fa 0x33448f830b098a) (w 0xdac5a740cd9246 0x254592812883eb 0x11de04d88f9012e 0x1b2c4358a9d1b89)) (q (w 0x17ae05d89010592 0xd9a3aec1f9061d 0x17c02e86f317de 0x11dc2f5830b00c6) (w 0x2ec6e244778616 0x143427245eb8616 0x2a742f5890b0f7f 0x240416486cb10d6))) (q (q (w 0x26c47c84770632 0xd4c22644778616 0xc2c37786f30c36 0x334483847711fa) (w 0x93c30940cd9246 0x15d46198916889b 0xc2c27183d10b32 0x1c2c030863b0c36)) (q (w 0x17c0668213124e 0x186223bc30b0dea 0xb741a0833d078a 0x138c27286c5018a) (w 0x23e403184770dfa 0xc2c37a863b0136 0x84c493870b00c2 0x2c6a23bc05f019a))))) (q (q (q (q (w 0xf442cc8caf0aea 0x2c84262869709d2 0x143408e890f120e 0xc2c04d88f90a06) (w 0x249c066870b123e 0x2f8c4358a9b0426 0x21a44f288710fce 0x372423b85eb8bda)) (q (w 0x18437a861b0c76 0x1c2c48f830b00be 0x21c45f1886b1536 0x248c364886913ca) (w 0x84c49380cd0592 0x1f0e611804288ef 0x165c20f842507de 0x2c842628dd50bd6))) (q (q (w 0x140c286890f120e 0x22d45e784e514e2 0x22fc045847706a6 0x247c185809b11f2) (w 0x21ac54e8a9b0e16 0x279443887e717c6 0xb2449186c910d2 0x3341788323041e)) (q (w 0x1112191c213124e 0xc8c48543ef9546 0x244c3b7890a8647 0x3bc08c890f0aa6) (w 0x8540ee83170222 0xe3447e81d3056a 0xc8c480831905ae 0x23e403c807700f6)))) (q (q (q (w 0x1e24385891f0136 0x249c06686c910e2 0x23f208cc9230426 0x26c47c831910ee) (w 0x1bd44728bf48647 0xd4c1ab8359162a 0x222443782b503c6 0x21c45f188bf0116)) (q (w 0x78e48088750e5e 0x178c3bc85a303e5 0x242c061850d0ea6 0x249c385809b11f2) (w 0x27c09080cd0426 0x37f40d0822d0176 0x22b40e481cd05d2 0x78c47e8b0706aa))) (q (q (w 0xbdc17c81dd01a6 0xc8c48082d106d6 0x25c04a8119120a 0xc2c04d88f90132) (w 0x21ac54e870b123e 0x21d4397886913ca 0x84c49380cd0d92 0x72458341199246)) (q (w 0xb4417b81dd0452 0x2a7404c809506d6 0x1b2443489e510d6 0x47a0f1c9230232) (w 0xc8e17c80d3141e 0x2a7404d88f9012e 0x1b2443489e510d6 0x46411481c91246)))))) (q (q (q (q (q (w 0x31021acc0950132 0x76c14a88b505ba 0x724164835906d2 0x26404a805f0452) (w 0x78c48281191246 0x239461086f483c7 0xba41a983610742 0x34c08f80bb001a)) (q (w 0x22c44482c905f6 0x23e445f8097012a 0x1c2c48f830b0136 0x21c45f1886b153a) (w 0x464364886913ca 0xdcc0f181dd1246 0x84c49380cd06ea 0x27940f181dd150a))) (q (q (w 0x3649186c910d2 0x25416481d30645 0x2a7404d88f9012e 0x1b2443489e510d6) (w 0x3447e89230232 0x182c27a80fe8117 0x47c09486770b9a 0x79c1a980bb122e)) (q (w 0x22d4175891b03ba 0xb240e98bdb042a 0x18c04b809500ee 0x2a7454d809b11f2) (w 0x1b24438878910d6 0xad449182f10232 0x1c2c48f800d11fa 0x22c1b5890506d2)))) (q (q (q (w 0x361098927019a 0xb1c16b8b7705d1 0x2a7403180bb0d8a 0x3448086c910d6) (w 0x119c29c408b9246 0x244c362884b0f46 0x3bc538890f0aa6 0x1ec045811f0252)) (q (w 0x25c04a807900ee 0x247c04d88f900c6 0x1b244358a9b0e16 0x240408c8923019a) (w 0x361098927001a 0x1bcc00682131c75 0x17c02e82d706ce 0x38dc11940638616))) (q (q (w 0x26404a8079063e 0x1de006809b11f2 0x245c0d78d9d0c75 0x76c03b88fd1816) (w 0x1841b382dd066a 0x18c163805f00ba 0x1bcc1a986ef0c36 0xc2c10989270e12)) (q (w 0xf2446c400d801a 0x360068b5280bb 0x82202fcddf1069 0x2b451d4061837e) (w 0x32a03bcbd500c7 0x5c06540798a06 0xb5c1c6830e80f7 0x256020821a8117))))) (q (q (q (q (w 0x2c9a04bca9d17f5 0x26615a8a9d0f8e 0x209204dc01313fd 0x4c44540cd801a) (w 0x3fe0068011002a 0x54402411995c6 0x6be00680130022 0x35920f1c5871ac5)) (q (w 0x6dc13542138166 0x9ae2578e40836f 0x35c214ec29d19cd 0xedc6b7430b85ae) (w 0xcd62c588e08647 0x22821acc0351ac1 0x19c46fb44458126 0x17ae2be8b5688ef))) (q (q (w 0x24523d1c5771c41 0xcc64b47cf9156 0x54637b8150904b 0x1a1a422c0351b29) (w 0x1aa342c685010e 0x224a343c00d02ca 0x18945b3484b85b6 0x224e30e8d7e9113)) (q (w 0x13e204dc00d0135 0xa9404d48a181ee 0x22fe0ca8a309157 0x1124225848b07c9) (w 0x2386153868891b3 0x1bfa472c67f0e01 0xe4c47248f98cfa 0x21dc5508d0891cb)))) (q (q (q (w 0x24060fe830e91fb 0x120e25484830991 0x2a482c5750b31 0x1bfa005c00d0022) (w 0x241e0068703117e 0x522485c0b30291 0x243e29c853102d2 0x250a48ac195072d)) (q (w 0x121c235491783a6 0x247e3288a4c9237 0x89e00682270095 0x9ea491c0f300f9) (w 0x12428b4927846a 0x13041eb841e93fb 0x27fe0c985328983 0x34d2507c40109ed))) (q (q (w 0x6444854a718556 0x2a6634187069217 0x21c207801901f5 0x3d418b4aa38106) (w 0x292e2ec8a4a95b7 0x2b7e25783c908d1 0x9462c7829f04a1 0x1852571c36b14c5)) (q (w 0x1fe2128c61104a2 0x340098011002a 0x2c3e152820895f7 0x2c6e36185c91182) (w 0xbdc10a83a105cd 0x20a44f2878d0f56 0x15d40e9859d103e 0x12ec21143a183ce)))))))) (q (q (q (q (q (q (q (w 0x2b407c44bb87e2 0x2c9e0b4890a964b 0x2d2e29c84fd0a62 0x22fc2e34b4d8962) (w 0x22fe00683130b92 0x2d3e006801519f1 0x1ac44b845b0a61 0x141c07c4b53801a)) (q (w 0x184a5abc4f709fa 0x27025b3c00d0d52 0x5467a4b6f86ee 0xc641ad4b75801a) (w 0x2e6e13a81da96ef 0x139a5cfc2cb1399 0x150c0354ba18a06 0x18522a1c00d0a8e))) (q (q (w 0xf42e54ba78c5a 0x26c00880150026 0x100c2e54bb5801a 0x2ef62e8866f0807) (w 0x75451f826705cd 0x18ce00686329787 0x1aaa354c00d0d51 0x3403546ab801a)) (q (w 0x28c60068a3080d7 0x12a026c00d0099 0x343fb404b801a 0x28de0068a368fef) (w 0x277244bc00d112d 0x344fd49dd801a 0x2f2e0068c0293f7 0x8925e7c00d1809)))) (q (q (q (w 0x3400a4225801a 0x460068010802b 0x2372009c00d0025 0x3447448dd801a) (w 0x18be006862e91d3 0x32f2102c00d0409 0x345004bd9801a 0x29ce0068a729403)) (q (w 0x38625fac00d1c2d 0x3143df400d801a 0xd8c12383489807 0x30160a5806b0326) (w 0x1972068c26701a1 0x2fd2133c6fb1512 0xd8c112465d8e16 0x1c2c32e89fb1817))) (q (q (w 0x30861bb895c982b 0x1aa611c45113ed 0x31061b28c3786c6 0x2c1a63dc57d1399) (w 0x320c2e44a45948a 0xad469a4c838b8e 0x32b630e899e992f 0x2aa2657c3931531)) (q (w 0x1b8a65cc50b0bb6 0x32f62f0850b0636 0x13da625c3631895 0xc6c0254cc38a02) (w 0x2a841734cc5863a 0x117c0354ccd8752 0x333e2998531027e 0x386c0b7849300d5))))) (q (q (q (q (w 0x1a9c13d4cdb97aa 0x8041894cdd8d5a 0x6fc0dc822c99cf 0x1a04341800a99eb) (w 0x12ae255840e99f3 0x34162c585890071 0x8c411782710581 0x81c10284fc9a6b)) (q (w 0x3fc2db84fc9a83 0x4c4304d4f976a 0xf2430c0150022 0x3586205840d0022) (w 0x170e07b85c309f9 0x358e33786710015 0x20c26b2c0f509f9 0x1ad26b4c011002a))) (q (q (w 0x3d468246b58532 0x35c620585cc9adf 0x21aa6bfc7dd0e7d 0xe2c6a74d83975a) (w 0x36562068bcf0712 0x36ce18c804f0241 0x33e26e2c3951c29 0x102c01e4cf981ee)) (q (w 0xe5407583149b9f 0x176434084029bab 0x17641ff89c68807 0x13a408984e29bb7) (w 0x139c44d80ca8227 0xe4c1ca80149bbf 0x37de27f8a0e9bdb 0x1f270ac675001d)))) (q (q (q (w 0x18746be4e1785b2 0xb6419e4e1997b6 0x1ba40ba4e1f85b6 0x341427e41758192) (w 0x2bcc2234e218b9a 0x4b609689ec9c6f 0xe1a4f6cd87168d 0x68c6984d878f82)) (q (w 0x3b40054d318342 0x38ee27b84f9081a 0x33b271ec2b513d9 0x35a271fc4e90176) (w 0xdf44e74d698026 0x278c613437b86f6 0x278e4e982f686fb 0x191c32081e31009))) (q (q (w 0x20fc4d141e3911e 0x21ac3648967127a 0xb244f4488f8f5e 0x390e19c86f49c83) (w 0x39164d0871d133d 0x1bba723c5770c05 0x162c3624e498e22 0x393672185329c97)) (q (w 0x26e44a88713137d 0x393e2ae89a28e27 0x261a449c8931361 0x2672728c9b307e6) (w 0x39564db8e538aba 0x395e4e0855d1341 0x13da1d0c2c90741 0x2642214c43b0852)))))) (q (q (q (q (q (w 0x24da72cc9930afa 0x16b272dc9731632 0x5ac0674e5d8afa 0x173272fc125024e) (w 0x10ec27242f585ea 0x398e0b281489cc3 0x39961ca83930025 0x399e153829f0c25)) (q (w 0x1bec72b86471ca5 0x251c3208a4c9cd3 0x264c4ad89951322 0x253444989b29cd7) (w 0xe3c1c880129127 0x39be16e8e4a9cdb 0x10e621c848b07cd 0x2cc07d8e630251))) (q (q (w 0x39c61e386c48253 0x14c2731c0af1cc5 0x1d5c4b64e7395e6 0x39de1a186c49ceb) (w 0x25da6f3c5d71bcd 0x39e64ba89791b82 0x10ec00c8b6107c1 0x398c0b3876f0292)) (q (w 0x39cc4ff86f50a66 0x301c1e280809cf7 0x39367268e7a9cfb 0x226273dc087072d) (w 0xb2c5c44a5594aa 0x1d8e3b1888c9713 0x384c1f98b910bd5 0x26ec4c489a3136a)))) (q (q (q (w 0xb2c197488d9386 0x34cc4a44e7f92f2 0x1a2c07f4d3392ba 0x13dc28482129d03) (w 0x39f42984e8389fa 0x2e447094e85941a 0xa9c12282509723 0x1b2c1658a189d0f)) (q (w 0x398c7304a1992f6 0x398629885331942 0x522744c9db0021 0x265a745c1690326) (w 0x3a3650488710d92 0x64745ce8b0a71 0x3a3e7268af315d2 0x3a4616c82db0101))) (q (q (w 0xc82530ca611191 0x15147474e938242 0x242c29c4e8f9c9a 0x3a5e10085cc9d2b) (w 0x1f235ac2a70d69 0xd546d64e998172 0x1f416d80b89d37 0x313a74ec1950326)) (q (w 0x313e12480130b1e 0x3a7e4b780db1259 0x3a2a750c75712f5 0x8a2751c01908ce) (w 0x6540054ea5806e 0x15145748e4c9d4f 0x163c74c4e4d9c9a 0xb740ec4e998d86))))) (q (q (q (q (w 0xb7c16e88d49d53 0x15744cf4eab8d8a 0x3abe2ef83e09d5b 0x185a758c4b50029) (w 0x39dc29c4eb38496 0x265438e89929cef 0xb5c58b4eb59d1a 0x15141f24b178712)) (q (w 0xf1473b4eb78922 0x39367478e4d078e 0x39de4d986511371 0x39dc32386411361) (w 0x39840428c069cef 0x440a44e8f8a62 0xf8424885309d73 0x13c43e94ebb9942))) (q (q (w 0x14c47478af29d7b 0x3b065b086f49d7f 0x1f2761ceb71d7d 0x1a1c0578ec59946) (w 0x2e32763c5331cc2 0x2e3665085e90cca 0x1b1407a858f0071 0x29346b94ec989f6)) (q (w 0x50c762806a9d97 0x92430b4ec58276 0x199c0074ecd8b1e 0x39ce75b8e72801f) (w 0x1dba767c37712ad 0x1a9473983df1d8e 0x2e3421d8eb71bb2 0x3b047574b8d9d86)))) (q (q (q (w 0x301a5c6ceb7171a 0x1c1c2988eaf8962 0x385e16d8e169d87 0x1a32768c14300f9) (w 0x39847638ed38106 0x3b56298846509ca 0x71a76bc1a51821 0x19fc1224ed983ae)) (q (w 0x184415086169db7 0x3adc7308e729dbb 0x3b7e05680389ce7 0x2cdc0f780df1089) (w 0x284c4f285ad0b56 0x15d417487a70f42 0x25e44da89a312ce 0xb1c67688b71242))) (q (q (w 0x49c36281a90632 0x33cc31e860900fa 0x17940c581910286 0x30cc27b85331d8e) (w 0x34740bb8b8d1c9a 0x117c37a8353087e 0x1dbc05d8085180e 0x14c45798ca10876)) (q (w 0x1bbc3888eb71ce6 0x222a59bceb7171a 0x259a19ac0ff066a 0xdac4ad4b8d85a2) (w 0x3b1e1b589649ce7 0x25bc4ae836b1a65 0x3b861f98b309a67 0x25844b18de912b9))))))) (q (q (q (q (q (q (w 0x8fa771c95912ca 0x8fe198832f0512 0x251a57ccaf91299 0x1a5a772c93117d6) (w 0x259a130c69d04c2 0x254c4da8ee790ca 0x13419282289dd3 0x26d477389be9dd7)) (q (w 0x25ba773c97912a6 0x3242724eed8aba 0x58e0b189ee9ddf 0x270a4f7c19109f9) (w 0xdc44464ef19c9e 0x31bc4bd4ef392f2 0x3bd6059803898df 0x25da77bc15112e9))) (q (q (w 0x242c2994ef982a2 0x3bf61b8896a9df7 0x288270fce1f0d89 0x191c5ef4eff83ce) (w 0x3c0e1b589609e03 0x1bba782c8771299 0x2cdc3848bd915d2 0x3b744ed8bc49e0f)) (q (w 0x3c260428e62978b 0x3c2e2988533180e 0x3c364b28d091281 0x3be44a186411c31) (w 0x255a77bc7571dee 0x3c3e4a189730742 0xf8474785d51da9 0x1b543878b6107ca)))) (q (q (q (w 0x3c1c75b86ef0dea 0x3b8c4b34b37966e 0x184476e868c9d1f 0x259c1bb888c9d6f) (w 0x3b563208964911b 0xd42771c37712cd 0xddc4b0424f849e 0x3c465b789649e0f)) (q (w 0x3a022c1c5830e95 0x3a0603f808100fa 0x200c40d863d1c31 0x37044d84f13803a) (w 0x87610e82a89e2b 0x3c5e4aa83a112d1 0x354278cc2dd1d01 0x1b126a8c9cf09a6))) (q (q (w 0xd8c37a4f1b85be 0x3c7e0a283509e3b 0x1aa790c37712c5 0x14c42998485027e) (w 0x3c960fb82a89e47 0x185a127c2dd049d 0x30ba793c537067e 0xd1c30b4c2f85ba)) (q (w 0x1bd41b18f229e53 0x87413d4b37966e 0x3aa41a4421d8486 0xf7461b4cdd99ba) (w 0x74c4a34c378dea 0x232465f894e9d53 0x2cdc1e28530997f 0xb741238350966f))))) (q (q (q (q (w 0x3cae2a28b369e47 0x3a82511c3631445 0x38644c94ef79dee 0x9b430b4f2d928e) (w 0x3cc62ed83e69e5f 0x39f2799c5d507cd 0x14e47918d8b05be 0x3ac61218eb09cfb)) (q (w 0x256a79ac57d0b61 0x217a79bc94703ce 0x13144be4f398026 0x3cf61b88c6e9e77) (w 0x1bc43528eb119b9 0x10e468e8e4d0bbe 0x51444b836307ce 0x2cdc24883e50a72))) (q (q (w 0x87266ecf2b15e6 0x1a1425a80150572 0x3acc0a28cdd0bca 0x38e468e8e4d06c6) (w 0xf9429c88970872 0x3cac5798b370922 0xf9c2ef8e748873 0x3cac59b84910872)) (q (w 0x337475b8eb499bb 0xf4421c8149010a 0x14e42a580191c72 0x2bcc59b849107ca) (w 0x382475a44399e56 0x37f46b54cdd9d66 0x24c41aa8b5f1616 0x15d455d85ab184e)))) (q (q (q (w 0x1cbc69e8cc91322 0x21d454e8be31426 0x25b4364886b10e2 0x3a340678121132e) (w 0x3ad44e5863d132a 0x242c0a4818b1c12 0x39341e8843919ba 0xf9c21f843b1c72)) (q (w 0x225c12b854b0032 0x2cdc24883e50a72 0x3c5a21ccf2b15e6 0x3acc5f78e551cd6) (w 0x2bcc44b8e3907a2 0x10e42148f310bc2 0x3cac59b849107ce 0x21475b8ef699bb))) (q (q (w 0x6471c8cdd0292 0x3cc457985390a96 0x12441f383e50bc2 0x27e421c8f2b166e) (w 0x3ad21f2ce4d0872 0x38e41f38eb30ba2 0xf9424883d115e6 0x39d459b8545112e)) (q (w 0x151424883e70bb2 0x14e221cc3e5166e 0x3ad266ec015028a 0x10e46198e090a8a) (w 0xf9459b8e4d07a2 0x10e42a28f328873 0x10e659b849107ca 0x20259bc4610029)))))) (q (q (q (q (q (w 0x2c45c4e3988c2 0x9ac27e48b9802a 0x310e7338c429c9b 0x21226dfc66b1b7d) (w 0x445ba484985ae 0x399e2a18d5e9cab 0x14c409f845b00d5 0xa94346445b8a66)) (q (w 0x290e16f8a429d1b 0xd4415481450025 0x384c75642a985ba 0x4a758ca651ca6) (w 0x14e275bc38b0712 0x2d3a795c34308c2 0x35cc0d78b751c82 0x38e671c853096eb))) (q (q (w 0x270a720c5430a65 0x39dc37d4ee39dc6 0x33fe0f28cfe9e63 0x3cce720854318fd) (w 0x2cae1f98b2b1851 0x10c627e843109f1 0x221279fc57f0b55 0x323434b4f41907a)) (q (w 0x2f7c4b64f439372 0x3d41fe803c9e8b 0x361422b8a2a9e8f 0x188c3c787ef076a) (w 0x32c27a4c3590b3a 0x74c7a446598cb2 0x128c67083711b6e 0x14744a38889051a)))) (q (q (q (w 0x21ac41c8a9b1812 0x384c32885eb0f12 0x284c468886914ca 0x33ca658c6cd10e2) (w 0x3d2627184e90a1a 0x280429986a70872 0x32c62f48cb10a8a 0x15142748b550de9)) (q (w 0x21ac54e899116ab 0x74c30d86cb0872 0x3024658894d1b6e 0x2a745aa89929963) (w 0x186c365843910d6 0x32c44a78db703a6 0xefc1fd4b559812 0x1f4a658c4a309de))) (q (q (w 0x1f740f88cb10366 0x62403a874b0f02 0x384c58f84a306f2 0x21a45098a650bd6) (w 0x1b2c1be886b10e2 0x6842b847dd8ca2 0x74606881d0963f 0xf961e88b9d07c9)) (q (w 0x333a24bc45f092d 0xcc2d84b9d912e 0x11fc2cc4cb1806a 0x21ac54d81d09e97) (w 0x309a0e8c8750e5e 0x41a0f2c1e50cb6 0x8441d74f4d81a6 0xed42d585b10df2))))) (q (q (q (q (w 0x241451f81a107b2 0x21d4397862b0e7a 0x1f5c4358a9b1576 0x32c42b089cf0fea) (w 0x21c450981e50aea 0x11d448241e58ac6 0x2a6c0d184790ae2 0x3d3e43987ad10d6)) (q (w 0x21a453286590df5 0x32c44358a9b1576 0x24242ba88711426 0x2e727a8c0590ac6) (w 0x25b44ad82d71896 0x3d4e1b4837106ee 0x3d4c0e88f5103c9 0x24242f684170d22))) (q (q (w 0x5145a741d18d96 0xb747078c43069e 0x27c452188030b1e 0x18b45ce824b06c6) (w 0x7940a8894283cb 0x2d542f4899103a2 0x74624d85aa82a3 0xeba0f2c011169d)) (q (w 0x346224dc08f0122 0x2d3e27184e90a1a 0x5442a2862d0872 0x333a0a8c5e916aa) (w 0xb744744b558a86 0x362c72048e98b1e 0x5444cb4c43828a 0x151468f8e4e999f)))) (q (q (q (w 0x54421c85e9199e 0x19446598bde999f 0x25e44a989b51376 0x18b4353815117ea) (w 0x5466678639112e 0x3372659cf070df5 0x16342338e0f1b7e 0x36fe07484f8999f)) (q (w 0x10c2124e0f91aa 0x75c124827a9ea3 0xf3c5b888dc9eab 0x11aa46ec58d08ce) (w 0x9642cd4b718102 0x7c41bf8d850c4a 0x1fbc52b84730362 0xfb40c4874b0f1e))) (q (q (w 0x384c14684a306b2 0x284c53288d10bd6 0x21c44348a9b1072 0xfcc211425990d6) (w 0x3d5e049808d121a 0x217a3aec2d90eb9 0xaf41258f551486 0x18b46678b9d06c6)) (q (w 0x14cc0958b88999f 0x107c25f862a9eb3 0x13641e983ed0b32 0x217c04e82cb170a) (w 0x1d04392884312da 0x1f9c43486910a3a 0x284c658886b1536 0x95c2ba86c910e2))))))))) (q (q (q (q (q (q (q (q (w 0x23c2b844d9912e 0x158c26c88438126 0x18f4253865b1946 0x21cc3d6862d0bda) (w 0x136644b853b0d92 0x1364651cf530df5 0x21a4532854b11ba 0x15d466788711426)) (q (w 0x25b226cc6c912fa 0x1be4299812b1712 0x1b24667886b0f72 0x13b426c88dd9946) (w 0x2644364886914ca 0x333e2818cf29947 0x151429984e309d2 0x157426c4ca39946))) (q (q (w 0x136631684390bbe 0x1b244348a6511b9 0x3d4e2ae897e91bb 0x23727adc2cb12dd) (w 0x10e46518e5309b2 0x398a26cc5df0c5a 0x1a943438ec506c6 0x2bf437784e908be)) (q (w 0x151429985310dea 0x136446ec62d0872 0x328e1aa83a889b3 0x265a26cc4d902a1) (w 0xd3a26cc4d911ba 0xd8c1258eb30d86 0x4ac1b88b8891bb 0x242432882589ebb)))) (q (q (q (w 0x32c44be8f5f9326 0x30244c888711426 0x83c28e85450d92 0x284c6588f5e9ec3) (w 0x14744be86c910e2 0x267a7afc5df041e 0x3d5c6588bdd04b2 0x3ac43f38a130df2)) (q (w 0x140c43888691ea6 0x138c27480cb0d92 0x14cc298813f1942 0x3024107851d1ebe) (w 0x177c26c8f61141a 0x1e42744f5382a2 0x4fc6508e5309c6 0x28344c885330a62))) (q (q (w 0x177c26c8f611ea6 0x3bf4709407982a2 0x1e4364886914ca 0x5442ef84d9130a) (w 0x242c27e8eac9dfb 0x14c4274826b02ca 0x3d844c985331d7e 0x136403c81510bbe)) (q (w 0x23c04883b09ea7 0xd4c65882591eaf 0x21d437a8a130e5e 0x280436486a710e2) (w 0x147477e8f530ca2 0x177c7b08c09041e 0x394a12cc4d902a2 0x9ac0b2890b09fa))))) (q (q (q (q (w 0x14cc75f853109d2 0x3d8403c82591322 0x1e60a885df09b2 0x7dc18a4259932e) (w 0x4744208e55111a 0x116c22c85030226 0xd8c620833919e6 0x1bd42718531028a)) (q (w 0x151429984e9015e 0x3bcc48584fc83ef 0x1a9c274816503ee 0x14c45008ca104d6) (w 0x1e40a885df0a66 0x1e612c854509b2 0x14ca0a8cb831e35 0x27ec37789dd02ce))) (q (q (w 0x90c1a441f78a8a 0x9661658b848487 0x2eda22dc29f0695 0x4d226cc59d14d6) (w 0xcc6196833106de 0x1e4446c5451331 0x27ec35386f494d7 0x1a9e03c8a6b1332)) (q (w 0x1a943568f251ad1 0xce40a285e908b2 0x399c2988a01067e 0x310431b84390a66) (w 0x1e444b8a0d1062 0x1a9c1b2836316a6 0x2662356c0791332 0x2a6c1f28a6b89d2)))) (q (q (q (w 0x1b2c676886b0176 0x25ec1a989c30596 0x15d435386ad111a 0xf6203cc079136e) (w 0x3c0449d46a7992a 0x219c5aa46ad925a 0x26cc3ee89b890cf 0x1bca446c91d11d6)) (q (w 0x20e43d14b538e22 0x185c258868c992b 0x18d404482b916ce 0x1c442a58a728d1b) (w 0x34047a24ef380f2 0xd8c365886914ca 0x1e42a288971de6 0x2f7c56c89569de7))) (q (q (w 0x191c1f283ee9dfb 0x1a5c25b83ef8aea 0x2a6c5f18a131e03 0x3c96323886b10e2) (w 0x2d4a7a9c5750e55 0x26527afcef300f2 0x1bbc354816f09d2 0x21ac54d83e50e22)) (q (w 0x1e44d985750d96 0x3bb27b0cf5f1de6 0x29941f78bdf0a0e 0x21c44348a9b1426) (w 0x191c02486cb10d6 0x9d4139822887df 0x1c4477986ee9ec7 0x11041f74f6580f2)))))) (q (q (q (q (q (w 0x179436480491e4a 0x1efc4c880790bc6 0x186c354863302de 0x3bcc7af8f611eca) (w 0x3c021f7c0790bc6 0x22144118b8f17c6 0x152c3794ef39106 0x1e438886f10d52)) (q (w 0x31042a486ee9e03 0x7c45418bb69ebf 0xa1c39087810f2a 0x39fc19680ab0362) (w 0x1ee45598ab9077e 0x22043d28b8f0eea 0xdc41658bdf1106 0x15d447788b712f2))) (q (q (w 0x18cc7af40ab8c8e 0x3c041a987110156 0x17b41f789b5137e 0x2ae03c85e5041e) (w 0xcc04987dd1d59 0x3c941be8d890a0e 0x1241f7c4170d9a 0x1c44378861b1cee)) (q (w 0x105c0558c09111a 0x1e42f2820f0bc6 0x141c64e8cb29507 0x1b2c4348e5314ca) (w 0x2ac73b85e31506 0x18744ba4a8380f2 0x1bbc2a483ef1882 0x1b344348a6517be)))) (q (q (q (w 0x12473b8417111a 0x178c0558c09041e 0x1e43888a830bca 0x1f763ee899287df) (w 0xdf46c480330126 0x124c71a8e67082e 0x30641b3806b144a 0xfbc30d86ed04f2)) (q (w 0x2ac604888d1cee 0x179410785e3082e 0xfbe03c87111506 0x141c64e8f070755) (w 0x21d4729856f0e5e 0x26c430e86cb1b12 0x2234541835307de 0x178c20b85e5041e))) (q (q (w 0x1e40558e771812 0x3bc464e8ee287df 0x17940248ef31c26 0x18744da8e770bc6) (w 0xfbc4df80ab1376 0x141c72740ab80f2 0x1e42f183ef0156 0xfbe0a380808157)) (q (w 0x14c2376c55d1319 0x21ac41c87a3089e 0x152462086f09507 0x1ab4689896c9c27) (w 0x29942a287111c26 0x1b2443a872f10d2 0x30fa356c0ab00f2 0x399e29984310166))))) (q (q (q (q (w 0x1ab603c86ad1c91 0x3924771c5451321 0x1f72356c0790d5a 0x2f8c5098d3d1962) (w 0x39dc44686c910e2 0x223620b888c8fbb 0x1f72779cd1909d1 0x18d46048ee3041e)) (q (w 0x395a3eec545112e 0x2a6c1f289951a3e 0x105c3ee86cd10d6 0x178c2f286ad0aea) (w 0x158c0e54ee380f2 0x32c455981d50502 0x2aec51f86990d2e 0x21c454d8be31426))) (q (q (w 0x2aee323857510d6 0x1aa40a78ee30d92 0x2232771c6ad0c36 0x33cc272488d8aea) (w 0x11c39c87d89e03 0x3041da810d07b2 0x24e44828ab9033e 0x2a6c5098a9500b2)) (q (w 0x21c44398abb1506 0x3464272405990d6 0x223402c86c8833f 0x186c1078ee31cee) (w 0x105c05586ad0fba 0x16603c85e50bc6 0x13fc272816f16a5 0x2644354855d133a)))) (q (q (q (w 0x17942f184170fba 0x1f7602c80790d5a 0x223629984ff1e01 0x34ec6f087ef0889) (w 0x1e8c37d8475093a 0x26c42cc8d890d32 0x29943ee8c091cee 0x21a454d883917c6)) (q (w 0x26cc365886b10e2 0x1ab430d805911c6 0x1bca02cc0790a3a 0x1aa42a584458c66) (w 0x12762a2899688eb 0x12744cb888d1c9d 0x1e42f180590156 0x26642a286ee80b3))) (q (q (w 0x286405d8a6a8157 0x11d42a5897b06aa 0x2a6c1f280ab0d52 0x26dc2ba86cd10d6) (w 0x1d1c59081f08157 0x1f544d286ad8ef2 0x26641ec85451a3e 0x1a645dd82af076a)) (q (w 0x12f45f18a1313ca 0x21a41e881cd0986 0x1cac1be8d8910e2 0x187431f86cd1b82) (w 0x83c38880ab137a 0x24942f184170bca 0x1e44e089c311e6 0x16602c89b70aea))))))) (q (q (q (q (q (q (w 0x192c3498d2b139d 0x309c140869880f3 0x2ae5098be30c96 0xe23bcc0c90f7d) (w 0x4442f47dd81d2 0xe447368015111b 0x29ae3338a1c9433 0x2fa45214a8380b2)) (q (w 0x1c2c02c4abb828e 0x2fa673184e896a7 0x34ee1c788e900fd 0xa26f0c4311c99) (w 0x378429c4e4f8346 0x35426f0c1950326 0xd5460b87d31bfe 0x1c026a8ca9d0596))) (q (q (w 0x22e2771c6750726 0x19cc70486751bc2 0x545b14f258dfe 0xf345e64eb99d72) (w 0x3d8600c8f5f8036 0x64c1ca853908d6 0x19d42a585491d72 0x1a8433986ff1c12)) (q (w 0x26345ee897c9ecb 0x2a0c7b24f679322 0x2032541c05916a6 0x4400a886117ba) (w 0x18f433a81af0026 0x382433a8ea69ecb 0x3a9e37f84310ce6 0xbce2d882f31709)))) (q (q (q (w 0x3c927b4c2c91c7d 0x3d9437f4ea79d4e 0x284c70483910ce6 0x3a9c54186c910e2) (w 0x2dd2792c05916a6 0xe341c886730022 0x1647048369071e 0x2a0c5a98f250bbe)) (q (w 0x2d4e1b487049507 0x2dd6269855f13a5 0x16438581f7132d 0x11944334a839506) (w 0x2fa65f4853290cf 0x14cc27481931cc5 0x3cdc476895a9e4b 0x121c29c4f6592da))) (q (q (w 0x3bfc50a8b309ed7 0x39845f44f6d87e6 0x3dbe0c987069cc3 0x13dc48583fd16c5) (w 0x1a243834b638862 0x63c0ca81269ee3 0x2b8e1688ae29ee7 0x10c45188b4d0015)) (q (w 0x33b27bac2a71bc2 0x3dd43814f7786aa 0x23362be88cc9eeb 0x36864a18da112ad) (w 0x25d25a6c4b31699 0x25dc4b5896f1bd2 0x20c3444f7992e6 0xf3c0404f7b810a))))) (q (q (q (q (w 0x3b127bec4b30962 0x14c409d845f0d52 0x15142998e6115fa 0xcb415589269d8b) (w 0x2c1c1aa8ca30392 0x3dfe4b689278596 0x2a7444b86e70dd6 0x2bea7c0c3690f72)) (q (w 0x14cc4ed812b1712 0xda41c983951f02 0x1ee476286ff0e0e 0x1b2443a872f10d6) (w 0xda44934afb80b2 0x3e0637f87070dd6 0x3e027c1ce7312d9 0x3e0c7ac88970c6a))) (q (q (w 0x2a747628afb12da 0x21d4397886b0f72 0x3d2a57dc0590d92 0x3a5410f4f4b88f6) (w 0x3ce210fc6c30c12 0x349c29c4e95802a 0x3a5470b846713e2 0x1ee416d82c706aa)) (q (w 0x1b144b686c910d6 0x151433f867d043e 0x1bf444b86350a96 0x3e0c493421f80b2) (w 0x2a743dc872f12da 0x1bf6365886b10ea 0x151457d86eb043e 0x3ce210fc8970c6a)))) (q (q (q (w 0x249e38183950022 0xeac13f81790f25 0x2840a987938752 0xcb41738ced035a) (w 0x30344b68f83065e 0x2a743dc872f124e 0x9b4435887513e2 0x87c53986c906a6)) (q (w 0x19fc33e85ed0a3a 0x152c2a2805915f6 0x87e44b863504ae 0x25b4493cf83065d) (w 0x1b2c43587b91e92 0x2dc1a98c3f1c2e 0x1b1421c86f5058e 0x14c409586090bfe))) (q (q (w 0x178c10f853315fa 0x368210fcafb1506 0x25cc4bb8943056a 0x2bee0b3806a8c13) (w 0x87e541821f0bc9 0x328a2f2c63f0f45 0xaac36488750e5e 0x16440e281bb04f6)) (q (w 0x1bac44b8e910d8a 0x16438383690dfe 0x349e10f854512da 0x6423081490a71) (w 0xe5c3834461810a 0x2142308d271b43 0x1c1a693c54b00b2 0x37843834e91872a)))))) (q (q (q (q (q (w 0x4d446b8c5c9e73 0xcb419780a50476 0x33b40aa899304b2 0x294c3dc88691812) (w 0xeac606886b153a 0x1b2c43a872f06d2 0x64c29c846b0766 0x1bf41a986eb0e0a)) (q (w 0x3ae40bb88970a3a 0x15144b685490a96 0x1646938eb91d22 0x1c162a58549043e) (w 0x3e262ec3930e0d 0x10c45b1850714b2 0x26344228bba94b3 0x29411d81791322))) (q (q (w 0x9644ca832d065e 0x21a46048ced1326 0x21c4509886b0f72 0x21d439783ab0936) (w 0xd543758b530d96 0x2a744b68a530dfa 0x296460686cb10d6 0x21c041827d18ba)) (q (w 0x87c2f180590e0a 0x152444b85451506 0x21473d46fd8a96 0x1bf437386fe8e0b) (w 0x306437a46fd80b2 0x2eac61f814914b3 0x399c52c4b539d22 0x14cc2188f391216)))) (q (q (q (w 0x1ee460689268863 0x2b9c4b686cb10d6 0x14cc0958f4916a6 0x178c02c86fd1d7e) (w 0x264237eca83043e 0x18fc4d0490b8bca 0x26843d18927933a 0x264c485899495cf)) (q (w 0x2d8e364886b1072 0x7244c98a1b1329 0x1a24150829b04f6 0x3dd45a686e70dd6) (w 0x354261fc8970a8a 0x2eec24f8d279bfa 0x235c4c6890b184e 0x9460483551322))) (q (q (w 0x1cbc509886b1072 0x21c45f18d3d10ea 0x25b44c989950d92 0x1642a28c3f1d6a) (w 0x18f454185e3043e 0x39845b140258dfa 0x3dec0128531089e 0x96541821f0dfa)) (q (w 0x2fa210fc25912d9 0x68c49c449f8a8a 0x267c50389388dfb 0x259477f895096c7) (w 0x3546258846a987f 0x399e0128ec5132d 0x213a73dc7bb065d 0x9424e484f906e))))) (q (q (q (q (w 0xb441fb8a629d23 0x2d4c4d189671776 0x214434b84bd0862 0x20ec41c87b1171e) (w 0x14cc298844f119a 0x248447788b71d22 0x18744da863f0bc6 0x26fc7338bfd1376)) (q (w 0x164541802512f2 0x20ee7a489968863 0x298e57e8ed10a65 0x14c42ff84391075) (w 0x2a0c2f1849d0a66 0x265a24ec0250862 0x10c47bd8e911cc2 0x960128a83093a))) (q (q (w 0x10c62988b270a71 0x1bfc3818b4d11c1 0x256c7b68946893b 0x19444cc483b92fa) (w 0x9ac2184a839326 0x20b2593c4f909ee 0x17743ab4b53975a 0x2dcc4158b949ccf)) (q (w 0x23e415388b89057 0x1c0c24e86ff1bc2 0x16aa6f0cb270daa 0x18fc4de47e18fc2) (w 0x1c144704e919cee 0x3b4a75ac7030dfe 0xa8c1064ebf810a 0x13f46b280389d8b)))) (q (q (q (w 0x14c41358e829da3 0x37840124ed38a66 0x218e4318a849bc3 0x2db279cc55d12d1) (w 0x18745b94b6d8c3a 0x19c2a48efa9eb3 0x15d462a4efb88d6 0x39d42ee899498ab)) (q (w 0x1bb44cc4f6d804a 0x33bc68a8bde9eeb 0x34563238cef92da 0x13b47bdc9991322) (w 0x947b682f11eea 0x2f7c1aa8a389edb 0x3e064b68e731262 0x26447bd89990c8e))) (q (q (w 0x17745938509132a 0x3dd42768e750bc2 0x22327b6cf6d004a 0xe54446cded1cca) (w 0x646a885389bdb 0x1b8408f85149ccb 0x47c36d8e92823f 0x63c0c98e65019e)) (q (w 0x152c6f68397122a 0x287c02786a10a92 0xa9c2ed841914d6 0x3db45fb87090e06) (w 0x118457440cf804a 0xa9c33e888c823f 0x39920c7c703072a 0x38644cf44619756)))))))) (q (q (q (q (q (q (q (w 0x3cb44ca46a19292 0x1c24067818f0db7 0x947b68bf70c7a 0x250c70c8974911b) (w 0x26cc53c8c3e95d3 0x333253cc95112ee 0x251c61fc2b503a6 0x3a4e5508f049ccb)) (q (w 0xd4c53c8c0d1cc9 0x3ad41b4854b14e6 0x1c24067888d0e06 0x14d2732c0251eda) (w 0x1c245fb86ef0bfe 0xe5c0c98e651ef7 0x3ad43818bf7054e 0x3db40678709111a))) (q (q (w 0x9d475240cf804a 0x313c04d80111bc6 0x19f475186a914e6 0x223644b854b054e) (w 0x238423084b11d15 0x17745fb8549111a 0xc6c3848703072a 0x943848a01004a)) (q (w 0x1ed45a88f62911b 0xfcc3f08835007e 0x263479d895b1ece 0x2c625a8c57512fa) (w 0x3d9c49888350e5e 0x26545a8831f12da 0x152c44b8a731322 0x3ad41cb81931ef6)))) (q (q (q (w 0x17842ee8de1111a 0xa9c1b4863d019e 0x3db45fb87090e06 0x1aa478540cf804a) (w 0x14cc27181650872 0x2f642a286d509ca 0x20ea012c025019e 0x33e4b6898d0aea)) (q (w 0x142441dc31f0dc5 0x6547268538911b 0x22e628288b90326 0x2d461688d8d1dfd) (w 0x2ce2176c59705d9 0x1c14383459785a2 0x63e0c786fe9673 0x34c2627c31f0dbd))) (q (q (w 0x1b926f0cbf30566 0x134c59d46e5863e 0x19cc33a88b89677 0x22e26f1c6ff0e06) (w 0x127438188f90cfe 0x3d7c235449d8dfe 0x280429c854908c2 0x2642230c67314d6)) (q (w 0x33e18f8511019e 0xa9c1cb819308c1 0x37b43848bf70e06 0x1c2438182a70ce6) (w 0x2a3c41f446197ee 0x263449888b99632 0xda4067896d12b6 0x118424e86df0e06))))) (q (q (q (q (w 0x33e01287090dba 0x12c4298854b023d 0x1454256844717ee 0x1b74230849d11c2) (w 0x9436f8cc518b6 0x2fdc06783951462 0x33c0c787090e06 0x15744bd40cf8e12)) (q (w 0x3dd20c7c96f023f 0x31342634461819e 0xaf44ee849d8d72 0xc842a4854b112e) (w 0x118454986df1402 0x1d5a256c70f004a 0x9cc24e4e4d9876 0x152c44b89dd0de2))) (q (q (w 0x1c3c5004e658a92 0x2a4c726818e9d17 0x942568e8b1cca 0x39d20c7c70f019e) (w 0x33c387818f1c4a 0x113c3d18992831f 0x2ae41f48e830a72 0x2e3c41c872f1cb6)) (q (w 0x2f7c4418881110e 0x39dc06789951e7a 0x12b64cc896d031e 0x3dd2549ce6b1331) (w 0x3dd2256c0cf095a 0x12b477b831f1586 0x12b60c780cf004a 0x13b44cc8e7719dd)))) (q (q (q (w 0x12b4178818f1eea 0x3d1c27b44ad819e 0x18ea726c50509f2 0x59c1b34e658912) (w 0x256a732ce650dea 0x39ae4c689310b2e 0xdc45ef8cb71711 0x33e0678998996f)) (q (w 0x9ec46a860f1c59 0x225c37586e71eaa 0x84c11382230a66 0x335466281150642) (w 0x10c41fe848315e6 0x13e427b86e30dba 0x3e0467742238a0a 0x265427689910c8e))) (q (q (w 0x88c5938509019e 0x63c256802508c2 0x26542768d148447 0xbc40c78461019e) (w 0x3842067c9910446 0x7bc72e418f86d2 0x19244e742238caa 0x192c6fe85ac844f)) (q (w 0x192c0f585ac88c3 0x12b6067899683d7 0x2eec4fa83f91a4d 0x227c4c889931cb2) (w 0x21ac1aa88d71212 0x21d439788711426 0x6746d54b278d9a 0x15bc34f4cc586de)))))) (q (q (q (q (q (w 0x97612e82650b5e 0x2c044e781eb13e5 0x9e40064cd58e7a 0x58e0c58162801b) (w 0x3cf20c5c54509c5 0x163c3174cef8652 0x81610382048c5f 0x2bf266dc27919b5)) (q (w 0x168c7484d159d46 0x34ee33f8d3a9a4f 0x2c6a3bcc5470ef1 0x36cc0914b1b8036) (w 0x13862708f0a8247 0x353a0f5c58103d5 0x162c17a4d4f8016 0x34c600f8d3085eb))) (q (q (w 0x3c62094c1910251 0x15147a44dab8d86 0x536602814c9b67 0x2f32602c0911aa9) (w 0x7c6f04bcd9882 0x15e0d080569aab 0xbe407080df13c5 0x2b6e16d8ada93c7)) (q (w 0x349a66dc00d19b5 0x163474c4d278d22 0x237631a88dc9bc3 0x36aa698c08f1a61) (w 0x5c0a64dab85be 0x39a637b8e68829b 0x30fa745c0491dad 0x75451f4c3f86aa)))) (q (q (q (w 0x6c1704e918c52 0x14445544e998032 0x17746274aa98bb6 0x17847114c4f8e1e) (w 0xba40e68c789c47 0x4c4064c79976e 0x3a52406c011002a 0x29ec3584e958022)) (q (w 0xa5c10646b78d6e 0x1bc214bc233045e 0x15242a58c4113ba 0x12b453dc70f17ea) (w 0xfdc1ec4ea38d8e 0x15d454b85ab1992 0x28661c78a18952f 0x2a5c1fc86ad0fa9))) (q (q (w 0x1ab62ba85ab0b5a 0x186254bc3450c29 0x93469d858d08ce 0x119c66e4d3b8cfe) (w 0x20ee2f0883a9d4b 0x51c6f74eb58a22 0xa269dcd3b05be 0x2c844e981a3017a)) (q (w 0x388c61d895b1262 0x25f479683f907ee 0x2b3c31f8bbb13ea 0x2634484889f1326) (w 0xa65c787b10eca 0x1c0a6f7ce130ddd 0x157c0e583611c0a 0xabc79d8c3b1262))))) (q (q (q (q (w 0x214c34c86970566 0x18fc0148f2d0f92 0x227c46b89951326 0xa6384898d1322) (w 0x2f82702c63d17ed 0x2f8601a80310066 0x253a709c2af0d31 0x388e5f986970c7e)) (q (w 0xa25c1cb831a2d 0x37bc23a861b1d46 0xa636384ad0e12 0x18fc2628bc7159d) (w 0x68c01f810a895b 0x35f66be8ba89d47 0x1372014c0291ee9 0x2c7c39e4ed785ae))) (q (q (w 0x3c2e67088fa963f 0xec278cc379075d 0x2a1a79ec69917da 0x3cfa7a3c95b1e6e) (w 0x2d0434e4f3f87ee 0xabc1d74f49898a 0x362c1294f5586e6 0x35cc4248bf89ebf)) (q (w 0x212604d80150016 0x251a5fcc52f0699 0x26544cc899316da 0xb5616a871a9ae7) (w 0x36425fccbf91d65 0x119c5e986a90dce 0x3d8e16e82df11aa 0x3db601c803b0625)))) (q (q (q (w 0xe2c54080cd0625 0x3db4425814701ea 0x2fbc18d88c50b1e 0x3a34118484b85ae) (w 0x3acc3468b6708ca 0xa540ed80650c6a 0x1b64282804d052e 0x1b1416e8f630daa)) (q (w 0x1b5469a468d9096 0x212e46a803b00fe 0x1bac62086e9092d 0x51c54084cb1576) (w 0x125e2c7858d1096 0x51c540820b09ed 0xf8c24b86d911aa 0x1a342c7858d009a))) (q (q (w 0x117c71a43e38052 0x2aec24bc6eb1882 0xf8c28288d50997 0xa4346858d0b1e) (w 0x11d623a8dee87c7 0x178436e43e387c6 0x383a425c5050d1b 0x3d8c36288c50b1e)) (q (w 0x3b2a6f7c4750a12 0x1f40f186d90626 0x2014040803900fe 0x235401d88031062) (w 0x163c2c686c31152 0x8c20f1c4750996 0x9ac29844cb8536 0x2fbc4ad46d989ee))))))) (w 0xf8c4a381e3149a 0x26544cc86471bde 0xf1c0291322 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,15089733908562725355524),(5,113261375897751),(6,15906611389),(7,140203907702974),(8,113261375897747),(9,113261375938718),(10,113262785314974),(14,1080970574069645424),(16,83570937184261),(18,128108541468858),(19,1062978720179380399),(20,1121522765751042260),(21,1121523315305283753),(22,20669816852),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,213310087823369),(35,145140367032329),(37,11275534473),(38,13423018121),(39,13423149193),(43,7140200555209034692118893428015133),(44,1144050660432199899),(45,15089778950057228369924),(46,589330490434425815846331203746),(47,1616822506151526422),(48,819753550150434983),(49,1121514519010648211),(53,13691617436),(58,14942214005766452543494),(59,1121517267924459667),(60,65139311481449363752120152886060646406),(61,89620667891861),(62,106663500832914),(63,106664373272722),(64,113812473921682),(68,16107577515),(69,1148520721666203814),(74,10920801280799883427865),(75,229252201406500),(76,1391674411291320345),(77,113261375971486),(85,1914091971288031279),(97,1243008891927830546),(101,85772108734610),(102,113262516822174),(103,1121522765751025850),(104,175929175818285),(113,10256777031044749778962),(114,10256777044239291965458),(124,819742003801809042),(125,963857191877664914),(126,963870386017198226),(127,8781690634858308944030),(132,96725281694003295951323168),(137,990909029164458135),(140,71939646596776409353797790),(143,139650459689018),(145,65289373781066162262687892),(148,534854781365651207139991150728),(150,15121510078609214046209153087049875460),(166,8043699248328822980763),(168,128658297020563),(171,175926021586973),(176,129660688624812113319378964),(177,102266595188891),(186,636372817165024375201051394201),(197,120411020501188),(198,7969822187946138304648),(199,17114734655),(207,990912329042010264),(210,10805821596),(211,10805805208),(215,1035941175671111782),(218,130869835760325128897200163),(219,102266259726501),(229,279798931323641768027426439172),(231,900812292034797608),(232,13208364209366475874383),(236,11275640994),(237,11544076450),(241,628948804444739818066433179835),(242,927837192025522216),(245,1612350795918204963),(248,10846928735012546469922),(249,10847144907794660253730),(250,170428262178838),(251,140753663385813),(258,8523364145387386757278),(260,819750800968704162),(261,1035952722691031239),(262,1035927981531652258),(265,100065961246871),(267,162730472685576),(270,39549320100205198233345256197312585897),(271,1860103206819610706),(273,1612347497383387183),(274,14832804012),(275,970579147049783329211019296774),(287,6369414459848786694579663816376346),(289,7010609527555859275949),(290,8781713157803979694253),(295,1058450378587398298),(296,71939794188730202729169068),(300,227055728476219),(302,1657500592316456997),(303,11216124833512066236456),(304,1657386792661942317),(305,175926021562405),(307,63473212942080005790860637184259653638),(309,126457461932231),(328,1396176911071592495),(329,126941269622481847776002086),(330,1400997),(331,574473698252265855907775398024),(334,102266125508775),(340,4827755765672994872631162500858019),(347,11216124826914795126824),(351,97318457409704),(352,131953275027628),(353,131953275027624),(354,131953275011240),(362,119988322814695694584037380),(374,11363685279701645279252),(377,1022646675111050293410137563159),(378,130857387475107),(389,1148521271623344298),(401,178125917454405),(408,6369374840931826283952350211309586),(410,589329282504779927391449628818),(414,959373385271623826),(428,1765450090820255760),(429,7932955736791659724953),(445,118477608298068373619736582),(446,66527836299302),(449,14094708658021262049327),(450,1396185707164614687),(460,139650796044470),(461,1121514519010992287),(464,56629412683817),(477,1878046129221296178),(480,126034132625999394608021571),(492,1459208065542299714),(496,112163609419970),(498,13135131245652913725538),(499,116561924391109),(501,1540278906216013846),(503,8080606256072827879579),(509,12027664488512367419458),(513,9408879922918737649830),(519,963883583378350274),(520,1035941177416278210),(521,1035945575462789314),(522,1035945575865442498),(524,140204444623063),(532,128107534688453),(536,120410080755863),(539,72846562344929316084162736),(540,129758010237125),(546,1153051812507123899),(550,8781713157805590405283),(557,6936818042713390014618),(560,108210667280679874568093743),(569,7343049350197241128486661276581930),(570,140753260732603),(571,1085494518957334697),(572,193521361985568),(576,126034501605920164077453380),(577,16107839691),(583,995399983804268701),(587,9482684920208349946003),(589,21475344401),(590,77380144848956864285180080),(591,986405429537357982),(597,963885232645791938),(598,4169450608248899690569),(605,1477237307928551432),(608,1477242805352472646),(611,114912791199944),(612,131955422773452),(613,72241877839982844467003528),(614,131955422757064),(620,441390150904635428),(622,9187302805307043135638),(624,8634062631925674623125),(673,121510733455532),(705,17780432595306561345418996226648489988),(713,169332106354748),(715,1396163717200535577),(719,140754602614943),(720,23891640325),(727,175924880646176),(736,170982581846078),(737,8818584116956870533279),(754,1630365194696581194),(757,1612358492768493638),(760,90069069184355891866329122),(763,109411956134739388129689642),(769,66527030706212),(772,732933047292462043994681458724),(773,855787295843999891),(783,13577312605488443662409),(791,8892402629444485013660),(793,130307900022971),(812,484583194241451952464452778213042158616580),(814,140203907580091),(817,2555858464789129534723152861593606),(825,140754603090127),(834,1144046262788374758),(835,112161730027669),(838,1153058408301666473),(839,170428463505430),(848,8634040089182888378454),(851,1582216137734012371878033517314054),(852,15906726044),(853,8781708649255677542556),(854,33618529913970216658951341023793562457673763520518),(858,9445818463005819003055),(859,77380144857964063674138800),(864,237501088940082),(876,8486493186235435770056),(877,1080992567657824366),(882,9445854489604351402137),(886,14363033727),(894,128653061865505),(898,113812272791734),(905,9150666053124642177132),(906,66527836299334),(907,14499438098204019703812),(908,12617964804669589348377),(909,14647012050793696116740),(910,195720653922372),(911,14794586003383372529668),(912,14942159955973048942596),(913,14794631044877875544068),(914,15089787958356128956422),(915,140754603040999),(916,231454446207012),(917,66527702040612),(918,4685968424769788723238),(919,3547457),(920,8523364143188296319128),(921,107212853936277),(923,3252489),(924,3350793),(925,2547993),(926,14499483139698522718212),(927,14610163604140780027908),(928,14794640053176776130566),(929,14942204997467551956996),(930,124825206662251983023669283),(931,14351918195407746891782),(932,34156213174254881469030473),(933,14610172612439680614406),(934,15052948535398028034066),(935,14499546213186741485586),(936,11806163931544514986007),(938,3219733),(939,17047027771),(942,855785096552456355),(945,18791727109),(946,3449113),(947,544996034964373574),(948,3547417),(949,3186971),(950,3219739),(951,120411020501140),(953,233103042428978),(954,231453774987314),(955,235302065684530),(956,986405429872664729),(958,153933574250518),(959,3285287),(961,2548009),(963,3449129),(964,3481897),(966,3547433),(967,3219755),(969,435579043755315770397467999636953747382290),(971,3514711),(974,3285297),(977,1630365194897940554),(978,3449141),(981,3547445),(982,3514721),(984,3449143),(986,3547447),(987,3383611),(988,3416379),(990,3547451),(991,990909029500002452),(993,193132550251319538200571092998),(999,569483248557709473859642834972),(1000,3416411),(1001,229254751731762),(1003,3219781),(1006,968380583385440407),(1008,33249260510078235318992904),(1010,3449161),(1011,3481929),(1012,3514697),(1014,3187019),(1015,3219787),(1017,3219805),(1018,3219821),(1019,130305752391836),(1020,873800593164091450),(1021,3383639),(1022,202867479502889),(1023,3449175),(1027,873787398353469464),(1030,927851486079336520),(1032,2941281),(1036,235851418828832),(1037,1053948976305422442),(1040,17181958255),(1041,3449189),(1042,2089281327771039405301756061679620),(1045,34156213174254881468768297),(1047,1896075923175522342),(1051,3383659),(1052,3416427),(1053,1121515067961319577),(1054,3481963),(1055,1396163717401862169),(1056,1116999371088609400),(1057,23623073809),(1058,2089303612203088261587729672962052),(1060,9408767321931125080118),(1061,1153058408234557609),(1063,3023211),(1066,3023201),(1067,1062978720179642575),(1069,1017920730653180050),(1070,1396148323769270310),(1071,116561252991122),(1072,963883581633183830),(1073,279256165937184806),(1074,4169428064409286533161),(1075,71939757254719005989134523),(1078,614088383898493834126666432648),(1079,11806425146921314607145),(1083,20670013481),(1084,1121523314298650777),(1085,1121523315104096440),(1086,8523309097),(1087,16624574878776999966588936),(1092,23891632173),(1093,8781690634857503539346),(1094,1121523864993865881),(1095,15348808079693894058046),(1097,72544183289024528348135492),(1099,14832853164),(1101,118761551593629),(1102,1148547113099509926),(1104,118761685704863),(1106,1657386792661884976),(1108,1080993118420090992),(1109,131405465313438),(1110,175925820317728),(1112,8043600154838470156311),(1114,66524480462884),(1116,391847256401567769),(1118,9187446939738250166418),(1119,574474002033287802400930152614),(1120,1071984270166769859),(1122,15772180658),(1124,195720318378052),(1126,13355951675504417628234),(1128,1612358492768493606),(1130,972895730032459922),(1132,70125667485961969869537416),(1134,1058456975657246874),(1136,8855513644349823500479),(1138,1153061708111470767),(1140,1071985916682657955),(1142,1396149973305188390),(1144,139652607492183),(1146,17047437526),(1148,140754603040975),(1150,62126568202281),(1152,7010591510958326538409),(1154,195720318345284),(1155,140754602746007),(1157,13356478653835827306570),(1159,986399381552087186),(1161,981897980142665818),(1162,860289795624386711),(1163,102265856147493),(1165,1053963822665654466),(1167,572015983460802601),(1169,968380583385489559),(1171,8855473100950074122326),(1250,136904701567177),(1251,8560329690579088072873),(1252,972895730301067417),(1253,1071986469458452675),(1254,66527030820914),(1255,14462598659850004201478),(1256,1582191371073917402547305542893572),(1257,2089281327771555914135819929124868),(1258,8338914723447854104771),(1259,69822948122649),(1260,1720444884026351671),(1261,129207382008015),(1262,16175177884),(1263,12628761323979081256974991411682344964),(1264,66527366266918),(1265,51509674140279809521464314400583319556),(1266,3383607),(1267,3088695),(1268,4464575970687882510377),(1269,170427993604118),(1270,544997684567154736),(1271,118210788843675),(1272,1062978719374139562),(1273,14351864145614343290884),(1274,1612350796187099174),(1275,1582216129875072045039775274549252),(1276,17114800318),(1277,140753663336636),(1278,74961407666921880757280905),(1279,120960977461407),(1280,17181671643),(1281,15772475570),(1282,11437445230550093021225),(1283,11437373172956055093273),(1284,3481957),(1285,124257901691062),(1286,120960977428627),(1287,118761685901513),(1288,140203705983135),(1289,3481959),(1290,2941239),(1291,2089303614319446410256819423412228),(1292,1148534467038011579),(1293,66528037658660),(1294,17114734830),(1295,17114734799),(1296,170428262178854),(1297,855786745283059866),(1298,17181548747),(1299,29621708071789027054092296),(1300,1017922930213347477),(1301,1630363545428901930),(1302,229255422992452),(1303,140204444623086),(1304,131404995747998),(1305,1630365194897940522),(1306,1071985917487964323),(1307,1148549312122773662),(1308,1724912746170343449),(1309,136903627808918),(1310,1769969080590188548),(1311,195720318345252),(1312,3383655),(1313,986391685037899923),(1314,8120655908),(1315,130300248866884),(1316,968391031363518614),(1317,8523413693780588830886),(1318,572017632728244265),(1319,1612345298024849487),(1320,1040449725718405270),(1321,20669939717),(1322,20671053829),(1323,3252519),(1324,1080992568194859165),(1325,195719982514212),(1326,13208364209366475857993),(1327,3088753),(1328,66527702114372),(1329,1058466873409290399),(1330,3383679),(1331,3137657),(1332,69827109437502),(1333,17114734827),(1334,229251530129428),(1335,12214804485),(1336,175933739221017),(1337,140753260478620),(1338,2547833),(1339,33249260510082084213694514),(1340,8855473085561676562544),(1341,136905372688571),(1342,207265190436932),(1343,1153058408234655928),(1344,129207314800794),(1345,1144042962440544359),(1346,170428463505446),(1347,170432825581606),(1348,210015244378174),(1349,2629753),(1350,3449209),(1351,2629943),(1352,990910679573176521),(1353,76775645036653104049078440),(1354,3514649),(1355,71939794188730202729177243),(1356,140203236245679),(1357,3416421),(1358,3416373),(1359,2302073),(1360,2629941),(1361,7896107292886314451095),(1362,1153058409979633880),(1363,193520221159449),(1364,1148554810352017561),(1365,8781695141208057897161),(1366,140754603008207),(1367,77380144830929271837483184),(1368,8781695141208057634985),(1369,1612358493171146790),(1370,196819494158374),(1371,196819964190790),(1372,1612358493171146822),(1373,8670992152168043602067),(1374,1144019321196175518),(1375,3137893),(1376,136903627808791),(1377,1121523864993988761),(1378,169328481959956),(1379,1035941177416278213),(1380,23892639749),(1381,140204444623083),(1382,71939794188723605458084010),(1383,13208377722364716834889),(1384,117269973957713831009583108),(1385,495455339551440964),(1386,10920981438528873594905),(1387,2924855),(1388,210015244632119),(1389,968378385771577491),(1390,118211795427478),(1391,119860459299015),(1392,968391031161823382),(1393,51509674140279809521450803599419424772),(1394,1144051209113419862),(1395,109416642148224890116423754),(1396,8633913988393322004538),(1397,1153041365200363714),(1398,70126220762173494508462216),(1399,819753549076562071),(1400,981897980142665815),(1401,14228742341),(1402,169881795051556),(1403,140204444549336),(1404,96722551828111107021045792),(1405,112162871017627),(1406,129207382008003),(1407,1585329197415997465),(1408,14315015698961427202052),(1409,8781690634857973596329),(1410,4464607518428148195369),(1411,20670013476),(1412,1441321209710395437),(1413,169328750338073),(1414,1153061708514156719),(1415,1076460377775333538),(1416,14430027799),(1417,10331145064051032399880),(1418,175925551824927),(1419,579413671530262612657850040474),(1420,175926021677081),(1421,70126220825230486764150952),(1422,140754602647735),(1423,973127259744996222755227697156),(1424,170430141227039),(1425,17114316911),(1426,819742003801809045),(1427,70730646904559362154094651),(1428,17113669695),(1429,886468435344656942433586110519),(1430,195720317820963),(1431,202317723697231),(1432,13208332681418425950249),(1433,117107921231941),(1434,12617359453),(1435,986399931912011934),(1436,1148548760756240566),(1437,14351958748145626693636),(1438,1477228511432826888),(1439,1603340847549096009),(1440,2292105426830165765949484571869188),(1441,14631485567),(1442,210015244574767),(1443,1657386792527667248),(1444,1657386792662171721),(1445,986406529451737274),(1446,1076480721894891706),(1447,990912328840585412),(1448,3800470677031586553897),(1449,13245735139547535523876),(1450,1058466323251028140),(1451,7933005284084074922130),(1452,486442641329111076),(1453,66524480307220),(1454,140203907711196),(1455,175926021685273),(1456,13758865594),(1457,767593554413274295213503209522),(1458,15839494205),(1459,1071985919098437788),(1460,120410819035284),(1461,14698586314),(1462,572019282264178729),(1463,1144046254264148023),(1464,8633995072433504403602),(1465,1657386792662171689),(1466,2089303615831046456181267988873220),(1467,7932955736241568293017),(1468,544983389171138582),(1469,66523809259540),(1470,1333127614860410888),(1471,169328817545236),(1472,10920981438528873611289),(1473,128658296987795),(1474,227055728476210),(1475,8006720191787879833747),(1476,172627486793754),(1477,1612349146650828835),(1478,1116992771199557683),(1479,3449191),(1480,1616862092395864126),(1481,33249260510079333622497321),(1482,13208364209366475661353),(1483,15348663965047520157746),(1484,1121523864994128056),(1485,12684927138),(1486,129207314636972),(1487,66527030820923),(1488,968391031027605652),(1489,169328817659924),(1490,72241988714110318246510746),(1491,1085498367852232874),(1492,195720318345257),(1493,128658296758419),(1494,15385557452097843511332),(1495,968391031162069145),(1496,140754602672239),(1497,140754602025023),(1498,8781695141206715383966),(1499,169328817659940),(1500,196828621234246),(1501,1612350796187099206),(1502,1085494517682479270),(1503,169328817618985),(1504,9187446923243293974664),(1505,1603450799047196717),(1506,5152326321881675633144492078096586),(1507,1616854396015837264),(1508,38387564232380472663433271),(1509,132507057496213),(1510,8338847159556764876946),(1511,1076469725167837367),(1512,8634062628077853696147),(1513,8707921669112951431347),(1514,1121517267924459668),(1515,127008023158985),(1516,17181663445),(1517,195720653922345),(1518,1612349146651091017),(1519,210015244632123),(1520,463924643528065031),(1521,3481969),(1522,127008090284227),(1523,17114734823),(1524,8117553797861740069022),(1525,1441214007192395801),(1526,3023169),(1527,15168135351),(1528,140204444573927),(1529,1657386792527724585),(1530,140753663393979),(1531,17114800366),(1532,39216992801527575382267219979256832170),(1533,169328817692708),(1534,17114710079),(1535,1441178272192061472),(1536,175934544527385),(1537,990909029500002451),(1538,118488824206697214043758598),(1539,128656686538949),(1540,15705358435),(1541,121510330605755),(1542,12483739699),(1543,103916332523676),(1544,64382716206256697879199880),(1545,596758434119163686108693807280),(1546,140203907522747),(1547,21475319839),(1548,131957302050973),(1549,1040435979809480854),(1550,11585127268431583174682),(1551,8523251547150365376681),(1552,963870384338944063),(1553,145655974592827369775372087065332959723524),(1554,14363033691),(1555,196819964190758),(1556,108211478923908318168162326),(1557,119860995219539),(1558,8670987641972017627331),(1559,1058450378654703779),(1560,8670825501939333439642),(1561,140203505017022),(1562,9187383865151929393302),(1563,71334740884030589123387548),(1564,14631485652),(1565,1153058407294771353),(1566,128657088454765),(1567,508940846713159721),(1568,13691756731),(1569,8080633275471568978079),(1570,109416420706174037771739178),(1571,8560118005452407636017),(1572,1071985919434211494),(1573,1058450378587521197),(1574,9445818463007429746864),(1575,136905372278937),(1576,126458199302230),(1577,15436775523),(1578,56630352240681),(1579,17181671533),(1580,3456766605433942619773933980811573315894378502),(1581,1153058409375260825),(1582,140203705950383),(1583,206724830806106),(1584,1148549311249539162),(1585,140203773296739),(1586,1153058407294886041),(1587,117660227166266),(1588,119861130248250),(1589,1153058409308414153),(1590,1153058409308397769),(1591,1144016572148334655),(1592,180333329653767),(1593,188180185188519328770460614660),(1594,1153058408234410137),(1595,1153058408100192409),(1596,51176616625322531406110407834294337540),(1597,544994385696800818),(1598,8120655913),(1599,990909029164474520),(1600,1769930048330178578),(1601,70126220951341722899071142),(1602,1747412050193326098),(1603,1396185707433091094),(1604,1441214007326769193),(1605,995415378645057725),(1606,1080992566852010065),(1607,1657386792661942313),(1608,15121652085187000624538223610226065412),(1609,990910129817288857),(1610,1878063174403317834),(1611,1441214007326613529),(1612,1878054926790713394),(1613,1878059874593038386),(1614,118761685704857),(1615,118211795673241),(1616,13624737989),(1617,175926021677104),(1618,15385557452097843511337),(1619,1153058409375523029),(1620,14647124667723489001476),(1621,990910129816936596),(1622,1053959968133062742),(1623,140203236188335),(1624,196819494387719),(1625,14094348400292474503270),(1626,14631469183),(1627,69826370822170),(1628,1148554810352115913),(1629,1085496718383702214),(1630,1121513418693992617),(1631,1603410121479520324),(1632,75263638950665110362030216),(1633,136903627808966),(1634,66524480495647),(1635,13355938164155175510058),(1636,202317723713613),(1637,12101424440460393652249),(1638,279256165601640484),(1639,977399330934841493),(1640,131956026105968),(1641,176475643199508),(1642,267897727120140612170597113742653769388235147372969988),(1643,1153058409308299417),(1644,128657222557782),(1645,1121526613773295805),(1646,8080601756871784095918),(1647,136355146301539),(1648,19864559633),(1649,1144020970262388862),(1650,1873523836016967716),(1651,8523224525002509721750),(1652,1477290084553793604),(1653,136903627563161),(1654,66524480421908),(1655,139650191056955),(1656,1121515618521759768),(1657,10403119253),(1658,8560095491302897246344),(1659,1243008892129181717),(1660,9408915964910835785879),(1661,14499546182396724600850),(1662,14462639201593573113862),(1663,10920936397035444445192),(1664,1080990368634232943),(1665,169334790307881),(1666,127008827957394),(1667,2629947),(1668,1441214007326761001),(1669,19864559623),(1670,990912328101986453),(1671,15772041379),(1672,15772082339),(1673,175930383753241),(1674,1058466322043101370),(1675,15168102547),(1676,120960977141909),(1677,9187469461036331606168),(1678,128106796474565),(1679,990910129817329860),(1680,11585406492707991732250),(1681,1612349146650714147),(1682,14462634706242028232770),(1683,1144042955796766823),(1684,1657386792661917765),(1685,193520221159455),(1686,2892097),(1687,1243011640975335442),(1688,342297763620593673),(1689,93700237486280254487330902),(1690,72544109294885952004866184),(1691,1878059875398467634),(1692,1720444884228071486),(1693,1148547112294113455),(1694,202317723713553),(1695,486442641329258546),(1696,8523364136590219919510),(1697,169882130669609),(1698,130304812990620),(1699,1441214007326769199),(1700,10183012588691168362517),(1701,6369414459848860486064506487029797),(1702,85772108750997),(1703,8781690628810994991262),(1704,1076488967493869762),(1705,8892389116999288766630),(1706,7464206541236642162902008850415625),(1707,990910129817362633),(1708,169328817414163),(1709,9187518980837935972488),(1710,1396146124410445846),(1711,8117526769666905833618),(1712,8523364145386782736542),(1713,1085498917339250839),(1714,118210789040275),(1715,140203236384958),(1716,1144027566728003710),(1717,188188346729172904513915453444),(1718,27985068067),(1719,1040456322922242199),(1720,8781690634858913095846),(1721,9372026982012110045246),(1722,1603450799382822948),(1723,508966135682007081),(1724,963211045192985788600021024774),(1725,3023205),(1726,508967238280994857),(1727,12064512921968861904900),(1728,8560329705973458952358),(1729,13909817926201079382052),(1730,1342104577746755623),(1731,122106156644342787438133278),(1732,544997684701659216),(1733,855786745484386458),(1734,170980635459634),(1735,1035945575865442501),(1736,990912328102273181),(1737,441397847418920982),(1738,69823399079017871704514710),(1739,194067963543584),(1740,860289795624386715),(1741,1121515067961442473),(1742,1153061708111863998),(1743,255045269985471699174772064281),(1744,9408911436569982124190),(1745,1333127614860410916),(1746,1153058408301404313),(1747,1153058408234295449),(1748,1751954682080706564),(1749,76775645036653652596973747),(1750,66524614721561),(1751,8117526771866264633490),(1752,17181958207),(1753,986405429872984219),(1754,140754602647711),(1755,66527702040617),(1756,1585317651738239001),(1757,130305551278274),(1758,1396185707164614694),(1759,118761685459091),(1760,66528037658692),(1761,20669939757),(1762,9408807852129016660127),(1763,1657386792661884969),(1764,111232612894837719207133231),(1765,103914050592914),(1766,13909353998814208983103),(1767,1040449724778561682),(1768,21475344413),(1769,118210990121110),(1770,9408668240539762811033),(1771,1458275),(1772,140753663516892),(1773,8523301092793580413097),(1774,66527634800690),(1775,972894630654967954),(1776,8670992119180412764308),(1777,633902378322679176034327929047),(1778,11437553313092523515929),(1779,5050909321196418182810300444950690),(1780,4464621031426389368905),(1781,8781695141208057569449),(1782,9408794353975390822574),(1784,109409527980070),(1785,59380540596265),(1786,1144045709810909342),(1787,118211795869897),(1788,8670825501388973662362),(1789,8120680477),(1790,175925887361063),(1791,169328817528867),(1792,14462490573459618586658),(1793,9150553436196930125975),(1794,17114800239),(1795,140203705983159),(1796,140203907686590),(1797,131954214576300),(1798,140203504820414),(1799,972895730032459929),(1800,17114734782),(1801,1657386792662171695),(1802,140203907334319),(1803,106664910282911),(1804,62129789820969),(1805,1121517267924459716),(1806,544997684701659177),(1807,124259109716151),(1808,8781690628810458054802),(1809,111229809237439247196938320),(1810,1153058409979240617),(1811,59380205051945),(1812,1603450796698271764),(1813,534854781291855223646099546248),(1814,15167840403),(1815,29621892683356498238521369),(1816,130307363242181),(1817,124808261599429),(1819,70125519893996081396629640),(1820,990912328437612690),(1821,1040450275608215705),(1822,544997684567154729),(1823,8117526766913092812850),(1824,120410818838682),(1825,1062970471157817499),(1826,13135162773048992120900),(1827,66527634685988),(1828,1144050660902011100),(1829,15503605923),(1830,1121514518205620386),(1831,1261055728110739476),(1832,8855473093253559672903),(1833,126458199531622),(1834,1117005968963780728),(1835,139654084608112),(1836,128658297225315),(1837,11806952137353191014462),(1838,1612349146919657510),(1839,65289816507423682427240584),(1840,8597173650677491515550),(1841,102265185853589),(1842,72544183244007777487913115),(1843,1144051210724909115),(1844,14094393462682865885246),(1845,11437945212580626890811),(1846,1148531167496462499),(1847,15503679651),(1848,13222043826),(1849,116560446873659),(1850,139652205330600),(1851,1080992568865448047),(1852,9150666053125849776186),(1853,15495544278082228994074),(1854,70730241008673684251320474),(1855,94909827262544455701856282),(1856,628946084140266739667064602770),(1857,1121514518004285595),(1858,8634067138823836885154),(1859,8707921659766834151599),(1860,8670960626969712246931),(1861,527423211493718783650184741012),(1863,614090803668837666171980791862),(1864,195720653889581),(1865,1445781935498248251),(1866,116562058395806),(1867,8781690634857772146857),(1868,107214867447987),(1869,66524614713369),(1870,7158196988744320671892),(1871,7896044216645155479575),(1872,139650460352638),(1873,153940822007830),(1874,8670956116224668819630),(1875,77380661380309477790277847),(1876,14228455461),(1877,1017932277471527099),(1878,128657222787178),(1879,131407344656581),(1880,15238064573655093862462),(1881,8707921672961711890605),(1882,136902687924377),(1883,927846539149631651),(1884,579422134675159264558683766940),(1885,120409946628290),(1886,1878054926522138647),(1887,1144046262788341919),(1888,129757137707194),(1889,9408893440865653530814),(1890,1035932929870848162),(1891,1080963973643755579),(1892,71032361864182091096711346),(1894,1062978718233108643),(1895,837769594772381754),(1896,968382784556425378),(1897,75264118764196901493997750),(1898,8855256880339204530230),(1899,9187320822454331687062),(1900,68310876628332994337489059),(1901,9408902456310104449197),(1902,1062978719843958959),(1903,106663500767381),(1904,108202661326189092441350185),(1905,1153061708514123951),(1906,11806871062664293785660),(1907,614090803521065537604366041148),(1908,614087779435547971073467711547),(1909,614078712491936917093268881560),(1910,117660227461178),(1911,990910679572783257),(1912,139654621479032),(1913,990912328840544408),(1914,106663500800151),(1915,1144046262452437160),(1916,1080966176425631856),(1917,70730241049213228193104023),(1918,1720477324451766382),(1919,1396172513293557801),(1920,990910679572766872),(1921,1035927976698961979),(1922,1387235140342431803),(1923,1035927978377003071),(1924,113811936993429),(1925,19865600017),(1926,96722920826073209880666166),(1927,8486340043503917629498),(1928,1144046258962169919),(1929,72544367774493960356249746),(1930,8634112120938402988100),(1931,9371765736944066945092),(1932,1441221702968533024),(1933,15168135315),(1934,129757137559725),(1935,8080529691030267969695),(1936,1053942376886517823),(1937,855786745148760218),(1938,8117553797861740110010),(1939,584378731273521082861220241595),(1940,71335294344902343807885467),(1941,8080606256622852333747),(1942,1053958872312455278),(1943,8707921672961711906989),(1944,14094393464882962882622),(1945,986405429537243288),(1946,1612347497383510054),(1947,954863187835805735),(1948,139650191253558),(1949,116561655242833),(1950,4169459615995024244768),(1951,1612349146651091011),(1952,3137899),(1953,111230030895653536008077418),(1954,1720491618371362926),(1955,11437936188887758004327),(1956,500914421684320078174888386807470143619076),(1957,195719647174733),(1958,1261090910939324436),(1959,1697913690542153753),(1960,99141657449598617896943640),(1961,66527702081572),(1962,1441214006856900640),(1963,21475328017),(1964,1657386792662163497),(1965,117660227125299),(1966,172633728475195),(1967,579413369261873683508621492378),(1968,111613517971638),(1970,93699573277390611413786686),(1971,13208904702352307060846),(1972,8117526766913092812855),(1973,121510733389978),(1975,140203705753755),(1976,77077876491556760940167342),(1977,7969853728537095381128),(1978,17047404756),(1979,66524413313044),(1980,594281949503896141948596985914),(1982,8818561594561559543954),(1983,6491148592609201682871482001498174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2108816 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf241f1c2130a71 0x872401c4f709f2 0x1b9c29c82b90686 0x2c2a48897179a) (w 0x1b641e4840701da 0xb7446a84f709f2 0x17846758da50d8a 0x876014831f1586)) (q (w 0x1bac043839f0691 0x13e436c841101da 0x18744b242b989ee 0x71415c480592c6) (w 0x1a3a15cc6c30b22 0xf2c27b483186ee 0x3694342821d0572 0xc7c56185e119d6))) (q (q (w 0x170210ec1e30052 0x13e4069868f1cee 0x38644a042b986ee 0xae42e0c96312ca) (w 0x349c70c42b99cee 0x26dc4e08955137a 0xa410e8ceb0572 0x2e442f5421d83c6)) (q (w 0xb5c1c489008573 0x266415c89929203 0x23543ae83691322 0xc6c27b83e90796) (w 0x1d760148bef03c6 0x1b8c37583070691 0xb5c2f386d90dba 0x9cc1624b9189f2)))) (q (q (q (w 0x100475b82a90692 0x23540e081c51722 0x2fbc16b84f70796 0xb1670c894c8553) (w 0xf1e22483c711b1 0x1a14014875d0551 0x21448d42a983c6 0x84c07c85390a66)) (q (w 0x87415484f91006 0x133210ec1e30052 0xaa629884b50a92 0xd3c36a852f1401) (w 0x2040fc81c51a6a 0xaa422c83cd1882 0x13427e80f70016 0x2fbc16b85090a0a))) (q (q (w 0x202266c31b1202 0x82c1e58ed703f2 0x2fbc266850509ea 0x2241068cc083f3) (w 0x6541a68f23052a 0x3a0c27e80f90106 0xa562848505009a 0x133637e8c8d0ae1)) (q (w 0x204426683770571 0x302473b89910b56 0xfa414a42b992b6 0x152444b82b91882) (w 0x14240a88ed30a76 0x1b6a14ac0290a0a 0x266473b868503f2 0x78c0148151043a))))) (q (q (q (q (w 0x7e414a8a9283f3 0x78c0a8821d1332 0x14e448d853283c7 0x78e0f180ce83f3) (w 0x34d210ec31b1b35 0x1784446409b8136 0x250c5268956852b 0x112424584c88573)) (q (w 0x9ac1f144498896 0x38921f1c4f709f2 0xb74687444b8e1e 0x133674185388993) (w 0x78a074c0e909f5 0xa6c15f41e394f6 0xd3a14dc6b90d5e 0x78c06742bf88b6))) (q (q (w 0xaec0fe823083c7 0x116e2828d9a83fb 0xe601e803909f9 0x22bc473891913ed) (w 0x1a16541899089eb 0x238451884b10999 0x11d43818db5071a 0x78c067870917ee)) (q (w 0x378c36e40cf8052 0x78c067870d1d4e 0x1c2448340298052 0x20c0428ea4819f) (w 0x1abe3d08bb6899b 0x3694386c5e70db9 0x200e13b81da8ebb 0x1cb60f386470e59)))) (q (q (q (w 0x1722137c26f1485 0x1712408c5c70966 0x3a12457c4b1095e 0x1712473c01b15fa) (w 0x2f4a480c5c91156 0x15744de49078d52 0x162442f4919933e 0x3ce44ae485f8b16)) (q (w 0x1aa41258bf89237 0x152462088970a96 0x29362ae86a09403 0x80c0de8f1f1769) (w 0x19044c941bd8b8e 0x2a0e3458de68407 0x28041e7852f1446 0x283442f452f912e))) (q (q (w 0x2f4442f4a238052 0x217e2c38a230a92 0x17242e282a50d15 0x2a4e70c89549447) (w 0x3df42048b370551 0x1b1416e82df1b56 0x21c042854907ce 0x3a0a154c0291402)) (q (w 0x1b145f782dd1b9e 0x16242c5803887cf 0x283429983e71723 0x39f42978a22979b) (w 0xb746d583e71b9e 0x28045f786c517a2 0x2e421f3c8970a92 0x15241f3858717a2)))))) (q (q (q (q (q (w 0x182c5c882a887cf 0x103427b84fd0a0a 0x2f342a48c4107ce 0xe2154c0291eea) (w 0x27521f3c0150026 0xf2401e452f8812 0x14c429981451202 0xec01e85c88c17)) (q (w 0xaa653d82a893ab 0x14e448383c91445 0x1b1430583430a96 0x1f46fa49d593aa) (w 0x241e1a0890716ce 0x2a0c15382a30b99 0x152c4838e810792 0x2fbc1a185330a72))) (q (q (w 0x241e78d89d50d8a 0x27562f98f410df5 0x1a2a541ced50b81 0x175c6b942a7854e) (w 0xa47378906979b 0x217e014885f0552 0x24040668a310b8d 0x241e6448954819b)) (q (w 0x202518cf6b17a1 0x217c78d86c51e56 0x91c1a74bd18552 0x2f4416e86c497a7) (w 0x15dc32089d497a3 0x2fe630e895093ab 0xda42e582011ae5 0xaa41b4839f179a)))) (q (q (q (w 0x12c42c38087010a 0x2040a38539095e 0x2f44014858b0b12 0x28c450642a990be) (w 0x29ec154485f828e 0x92c31886128553 0x80e10189948c63 0x24fa350c6a11341)) (q (w 0x28c64d28969107e 0xb7c53dcf5f06a1 0x12a5e6c08300fa 0xf1c27d86e3022a) (w 0x1712025c4050a0a 0x2fda08ac6810812 0xf1e01482a90d02 0x3a525e8c38f1531))) (q (q (w 0xa41548bd1078e 0x1fc1ff88c0878f 0x1a0c0de4c898d06 0x162c16e80131cda) (w 0xf1c3848db4837b 0xf2448043c78552 0x22fc60f4901915e 0x37aa646c2010636)) (q (w 0x17c598467b8cf6 0x17e1f981e701b6 0x1a32660cd7b0d2d 0x38c421c468d8a16) (w 0x35ce78289729a1f 0x64c29c8f6103f1 0x143c6d24d9b872e 0x328471886189b57))))) (q (q (q (q (w 0x378e65086151b6b 0x132a6f3c0c509cd 0x2312265c09b1156 0x37ae00c801b05c2) (w 0x37be72085431e01 0x2d4a71ac1cd1675 0x15d41648b3103a6 0x5ac0b684e496a7)) (q (w 0x5401b416b834a 0x16341f740378022 0x19f423288670a72 0x170431f896287df) (w 0x2fcc4a645c192ca 0x363c2244e419366 0x363e3848bd88893 0x1a042de8dd51d71))) (q (q (w 0x15dc7134caf995e 0x1a5c5ed81ce9bab 0xb647254e7d9e86 0x3a0638487009c97) (w 0x73a59cc6811671 0x1e8a741c69716e6 0xf24460484f909e 0x64c0fc85391183)) (q (w 0x39bc7424e8d8e0e 0x162408a8cdc9d4f 0xfbc752888a99bb 0x161c2648d3b05be) (w 0x10c2445ca030cee 0x33c6614ea59df6 0x350c43b40cf9476 0x2ed404d8f129a87)))) (q (q (q (w 0x162c71c409b837a 0x2cdc04d8e39915e 0x14640a2811d0236 0x14cc5b48531141a) (w 0x2f446c785450316 0x1a0462188488137 0xbc4703838d05ae 0x162408a4c4397a2)) (q (w 0x1acc13c826e822b 0x12bc2e58209057a 0x2040a385390952 0x9be5da85431cde) (w 0x12a62988a0d1c71 0xe445da811504de 0x310c04d866d0e0e 0x328466e409b97a2))) (q (q (w 0x26e04d8bd11d76 0x540a285450a65 0x9be5e885890a5e 0x390a297c2dd0679) (w 0x16d45b887070912 0x2dc629786c50b16 0x26c2988533141a 0x2daa04dc26f0a8a)) (q (w 0x26e04d826f9942 0x26a621c3531c7d 0x18746c4409b9116 0x7da66ec63d1117) (w 0x216c2354e398e16 0x1c1c03485b5195e 0x4740b28e65010a 0x39847928519015e))))))) (q (q (q (q (q (q (w 0x14cc04d818b16d2 0x16d66c785311942 0x16d242dcf250e0d 0x2fa22dace390a8a) (w 0x14c40438083180e 0x2a6c5f18e7c995f 0x254a721c86b10e2 0x390c36689bb1c32)) (q (w 0x18744df4e438e26 0x1bd41a98ced1376 0xb844e38e430c36 0x16241e486c5058e) (w 0x1a4235863d0036 0x2ec05780851d1a 0x2f9c5b4849f1cca 0x14c465085331b1e))) (q (q (w 0x16242c5807c9cfb 0x16d404d8e7c9d6f 0x39f60428e8c8b6b 0x3c922dac5450b69) (w 0x345475d8c330a8a 0x16d404d8c331d1b 0x51459b8b708137 0x14cc2988bd1141a)) (q (w 0x16ec4f78e608b6b 0x14cc65085b510b6 0x16d62a2809b0a62 0x28445da85450951) (w 0x5140de44a997a2 0x2e442a285330c16 0x16d4254868110be 0x151465741bd8136)))) (q (q (q (w 0x127a254ce7d1a9e 0x39f425481151d76 0x4560de809b0b6a 0x140c6a880691e65) (w 0x64427e84f90816 0x14c42998ca117d2 0x151408a81bd0136 0x50e0a181f8822b)) (q (w 0x2f444338a111a9d 0x30cc74686770b0e 0x26d204dc1150136 0x268c4dd89bf095a) (w 0x37a400e41159312 0x187408a41bd9036 0x38fa08ac9bb137e 0x4547bc82cb06aa))) (q (q (w 0x1bcc60c8d44822b 0x3b844a744a98dde 0x16d64d8899f130a 0xaf411982770d65) (w 0x16ee53e86c884ef 0x27b472081c9188d 0x26cc30e8a1b098a 0x3942305c9831362)) (q (w 0x390c35085b50c3a 0x132c2d5808b0b82 0x182c383863d1156 0x1b244388be31426) (w 0x20c0438c090bc6 0x140c08e811b071e 0x2fa40b280af0196 0x26c6c78b690316))))) (q (q (q (q (w 0x14c460380830a66 0xe3c3834165810e 0x301c0418be90cea 0x5960b28531010e) (w 0x132e19f87f70de9 0x218440680130379 0xd246208459035e 0x18fc30541af966e)) (q (w 0x284c72187130b6a 0x46c4388d3517c6 0x1b2474781c1023a 0x62c2f1859119e6) (w 0x15cc718861b16d2 0xce41c686c50dea 0x2cdc29784cb035e 0x26c506813f028a))) (q (q (w 0x363c0b285330a62 0x6bc6508114835f 0x4566c785310136 0x381c0d7cca1093d) (w 0x64400582130962 0x45436c84fd0a06 0x26c298826b0a66 0x107a08ace3902ca)) (q (w 0x151408a41658b52 0xfa420e8b12822b 0x157c08087c2837b 0xabc5b4855b19e6) (w 0x107c4528dc707a2 0x20cc5c787e910a6 0x268c1f98acf0fc2 0x13142be892111de)))) (q (q (q (w 0x26d44df89bb0c7e 0x33cc5b441c19312 0x14c42998e071d5e 0x84c0c881af0a8a) (w 0x70436c84fd0a06 0x1c2c299853104d6 0x26c6c7854517b2 0x341c5af4115822a)) (q (w 0xdd44e941af9cfe 0x134c32485b1140e 0xfac61486bb0d7e 0x7061f980db0e32) (w 0x151424f8afd1d75 0x116623d841e8673 0x11ee2a286351e39 0x16d608a849f96aa))) (q (q (w 0x328436282c71c7d 0x1aa42c786f506a6 0x14c419c813b14c6 0x16d408a85450a66) (w 0x182e5ee896e8b83 0xa0458083f10e8d 0x15d41be8cc90b56 0x1b662628261114a)) (q (w 0x2bf4299841113dd 0x119451a83ee8e27 0x182c4b543ef8cfa 0x16d419c81148c17) (w 0x1f0e7b785328673 0x107c05d835305d9 0x2a743f48b690dea 0x1d245ee882d1066)))))) (q (q (q (q (q (w 0xb2c3e1863d0bfe 0x1c4c75d89a307e6 0x25e408a8afd0a62 0x26244df84c50b6a) (w 0x26d42ba8339010a 0x151404d8d8f0b82 0x8aa04dc11514d6 0x162c03f41158bb2)) (q (w 0x19c6d742ed8b12 0x16d62448ec08673 0x171a2e0c3ff079d 0x17640ff8c890b16) (w 0x15dc71a82588e27 0x310452386f48f87 0xb746eb83d10672 0x14cc09f8d5f1d0a))) (q (q (w 0x1f862a2809b141a 0x1fde1c881451b15 0x2b4c4f283f713c5 0xb242cc863f103e) (w 0xbd44b38369136a 0x12bc70383491346 0x310429784991bee 0x3a146038eaf0996)) (q (w 0xce409f83d107b6 0x14cc6d98531141a 0x248445b809b0a8a 0x26ec4df861d0aee) (w 0x90a19cc7e11b1e 0x2d3c04d4243871e 0x12bc1e481f887ef 0xfde2a283f68997)))) (q (q (q (w 0x186c37a82cb1a41 0x21ac54d87b9197e 0xda410086cd1cf2 0x363c2e58ec31672) (w 0x109c299812b07a2 0xce4270876f0876 0x14c46038eaf0136 0x5245d583f70a8a)) (q (w 0x301c732808500ca 0xce42a285330a62 0x2ff40d7443b87ee 0x4ac757893d06aa) (w 0x151429985310f7e 0x25e41fb84e10136 0x6be6c783390876 0x243a19cc3250455))) (q (q (w 0x373221dc08508ca 0x28b444747e18c7a 0xd541b48dac901b 0x2104403833d062e) (w 0xee68887f90076 0x27fc0668d1d0669 0x30cc2c3867713b6 0xf7c1ed81af0a8a)) (q (w 0x11ec0a443358136 0x165c4b9414980d6 0x24144ce893712c2 0x21ac4348a9b13ca) (w 0x2ff4406433d8d92 0x3ec01d833d136a 0x1bd430d85ff09fe 0x4fc3bc81671bde))))) (q (q (q (q (w 0x6bc6c7814900ca 0x26c1ef83db07a2 0x14c429983f7066a 0x124773403b8a8a) (w 0x13e405d844919da 0x942a2850d0f7e 0x25042cb892881f7 0x27945fd8d3303a6)) (q (w 0x1b244358869153a 0x29e47878ee90293 0xc94272822b09fe 0x1b140df80fb19e6) (w 0x30341a9827304ea 0x1aa42c78d110dea 0x1f40c8802500d6 0x14cc01d81450276))) (q (q (w 0xf6c1e881af0a8a 0x26c1fb833507be 0xfbc21d403b9b1e 0x3c3a01dc1af0076) (w 0xd4c5cd82970292 0x3ee19e861b0dea 0x24f44b3836b1171 0xc9407d89791346)) (q (w 0x19fc27f843d18ba 0x2bc7448a030ede 0x28346018e61016e 0x363c2a2853314c6) (w 0x26c1fb83d1035e 0xee71c803b002e 0x14e204dc0490459 0x50c75c40b78996)))) (q (q (q (w 0x161c06640fb8032 0x50e04180871866 0x2eda0a4cf3b1329 0x73435641af86a6) (w 0x2ea450d8dc10c7e 0x235c4c689910c3a 0xcf60e48296866b 0xfbe4c68b2712d9)) (q (w 0x25021fbc2b313bd 0x35ec5a3443b9a86 0x25b463e8946887b 0x8ec1984449932e) (w 0x1dac35f84d31676 0x103c2ec84488663 0x2c541ab81ca88f7 0x111e2ec844686af))) (q (q (w 0xf2420787130891 0x20c043803b121e 0xa8c17685cd17a2 0x1c4e27686831532) (w 0x273c17c8a3d1d79 0x21a42af855b13ca 0x1c4c04e86cd10d6 0x235c4b6895b05a2)) (q (w 0x9f44cb889f1212 0xe4c1b48bd10076 0xf2448747139532 0x1de600c85890b9a) (w 0x2f8c50989e50d59 0x21a470c81cd0b76 0x1b2450d861d10e2 0x18fc4cb88d71212)))))))) (q (q (q (q (q (q (q (w 0x1ab64c88993132a 0x1c4c69d838f1c2a 0x38da3fcc27d0076 0x6ec0ed48078906) (w 0x3a1c11686190c6a 0x201c3838299053e 0x77420a897d0092 0x3d9402183b3167a)) (q (w 0x165c57182d110ba 0x256c7358e731dfe 0x19fc3f389e518ba 0x1b24356887110d2) (w 0x264444f84ed010e 0x235c2af874b0e6e 0x942ad890904fa 0x265c38987f912da))) (q (q (w 0x3cfc57141bb8076 0x21c44348a1313ca 0x19d450e47138da6 0x3d220ddc1bb0ff3) (w 0x1e6402b461f8c3e 0xdd41f887470c3e 0xb2458282f912fa 0x9f4041895b16ae)) (q (w 0x2a7446b8909113e 0x21a44f28be310d6 0x21d439788730f5a 0x21c450985ab07d2) (w 0xec2406c63f0d9a 0x83c6ff846f07ee 0xd4c62081a30efa 0x22c1858931064e)))) (q (q (q (w 0x34c40682f101de 0x16ac72e83e909fa 0x2a745098a950e5e 0x21ac438887310ea) (w 0x18fc42f88ab0542 0x39644ca87070d9a 0x24244c689911326 0x9f40418087113e)) (q (w 0x1fe41c78d3b0376 0x2632150c03b17a2 0x20360dd83f78076 0x1b4c43587b91711) (w 0x1de40fc812b12da 0x2a6434183690546 0xa8404180870076 0xbe41f48b108ef3))) (q (q (w 0x21a450989e51776 0x256c16886d310e2 0xec4c8896d1ce6 0x264c150880d0ef2) (w 0x1de601d89950076 0x113c31e8c9510d5 0x31744558adb121e 0xa8440687790726)) (q (w 0x264a3bcc0870106 0x1b243bc88338076 0x1de401d89948ef3 0xad41ab8bf28ef3) (w 0x25245f1872f10de 0x1b242ec887110ea 0x26844b7895d081e 0x9f404388a311b6))))) (q (q (q (q (w 0x108c6aa88ac86af 0x25f479d8b470982 0x2f8c4b6890912b6 0x21d439788710fce) (w 0x2e244bb48418d92 0x4ac43587b91082 0xd5c20285330d92 0xfa40a7854b0c36)) (q (w 0x34542e68b670c26 0x50c1b482a3053e 0x6ec01d8a990b0e 0x1de433f8c5d0542) (w 0x27f422141438ff2 0x6ee5798483100e 0x1044283843310d9 0xbe406984fd09f2))) (q (q (w 0x27a4434894713ca 0x25b44ad82d10da2 0x345401d80251322 0x1c1c1b482a30532) (w 0x19fc62e8143101a 0xa8404387f90ef2 0xa6601d89968287 0x1a0c5fb41438286)) (q (w 0x50e01d81430052 0x265c4c98f3b1115 0x2f9c01d89950543 0x111a151c7070c7a) (w 0x36241e881e5096e 0x7430e8dc11c3a 0x5400980371036 0x1a0431e8e55146e)))) (q (q (q (w 0xde2ec86da803b 0x1b1401b81bb1635 0x3adc29c81f90996 0xec0a1801d028a) (w 0x1a0442f863d17ce 0x17da00ec2a30e0e 0x2c845a040378aee 0x21a44f683d713ca)) (q (w 0x126430e8dc11bf6 0x26544ad897d0d92 0x235c4c68e951326 0x50c4cb889f1212) (w 0xec00e839106d2 0x77420141e597ce 0x21a44f28ea9150a 0x26544ad8a1b0d96))) (q (q (w 0x7944cb8e951326 0x2f9c00e83690722 0x14ca00ec03b0286 0x21240a287f7112e) (w 0xbc470382d70d02 0x33b200ec143003a 0xd543e180df190a 0x165c6fd82f91436)) (q (w 0x25b44c98e7312b6 0x21a44f288d7131a 0x1b344358a9d14a6 0x190c44541e5981a) (w 0x25d41b589628547 0x7401d81e486af 0xec4ca803b132e 0x1d4c67b41e597ce)))))) (q (q (q (q (q (w 0x2c643e18b8919da 0x286c1658dfb06aa 0x227c46b898d1326 0x1cbc43587b910d2) (w 0x25b4201c6cd10ea 0x74340870706d2 0x131435344438076 0x222c66483b7097a)) (q (w 0x100c6e0836d0f46 0x20e448488d71326 0x1b344388be310d6 0xe54383863d12da) (w 0x50c2218e9502ee 0xa6401d81e5003a 0x765f3803b132a 0x18fc0f2c1ef184d))) (q (q (w 0x1a444c8895b0d5a 0x1b344388a13003a 0x188434c44038076 0x100c1fb44438566) (w 0x287c50c44039066 0x1e62223c03b1c22 0x328c0f782b70662 0x9641aa8dfb1612)) (q (w 0x25b41b588ed1dfe 0x1ee44f2872f088e 0x21ac4348875153a 0x26544ad86cd0592) (w 0x227c46b89911cb2 0x74201803b0a3a 0xa64419803b131a 0x100e01d89908663)))) (q (q (q (w 0x2f8c19a861d0155 0x21c44358a9b1426 0xec364886913ca 0x1b244388be31a7a) (w 0xcc470384030c7a 0xcd601d8993003a 0xfba201cded0e0d 0x7601d801d066a)) (q (w 0x26547088a1f1bd9 0x74198803b0286 0x1b9c54b401d8532 0x3a5423285310a72) (w 0xec50887070dfe 0x2aec50043318286 0x11d403e8a0d092e 0x3a542668145049e))) (q (q (w 0xec198867d1432 0x92c30a424f8286 0x11942988b9d0dce 0x93e127801c8663) (w 0xcc633e83310dfd 0xf040dd83d312f9 0xcd648b86088377 0x7742e6847b0b8d)) (q (w 0x1b3443489e510ba 0xec4ad896d05a2 0x16940dd43ef8b0e 0x156c2788713142e) (w 0x7bc0f680df108a 0x279442e82f91eca 0x2644369886b10d2 0xb441f78025082a))))) (q (q (q (q (w 0x242446b896d12b6 0xda4535803b113e 0x14e422781771a2a 0x50c12783971b32) (w 0x1c4a0ddc01d0e0e 0x264463185ab07f2 0x242446b896d12b6 0x284c33b863d113e)) (q (w 0x93c01d86c910e2 0x3fa0ddc01d0376 0x30cc33b8587072a 0x50c01d840281ff) (w 0x11845858d6a872f 0x26c1aa89310656 0x6dc04482c70892 0xc5c12b812b046a))) (q (q (w 0x225c37385390c2e 0x2bf4233858d0862 0x26544b68909113e 0x226381803b14d6) (w 0x145c4988ea311b1 0x385c18b80d301d6 0x7742d583e90112 0x309c6318cc91ece)) (q (w 0x265474a8991072a 0x93c1cb863d004a 0x2f8c43587b9153a 0x21cc54a88711426) (w 0x3fc36488750e5e 0x7453581430376 0x29144b640898076 0x22604483f681d7)))) (q (q (q (w 0xcca07fcb191261 0x21ac3dc896d0596 0x14d409581b78d92 0x215c30c86e7046a) (w 0x1c1c37f83690b0e 0x22433e824f08ca 0x48a0ddc03b003a 0x66418680490a26)) (q (w 0xaac11582330176 0x72418c82e90756 0x3fc16583551946 0x2a741b4844901d6) (w 0x1b2443a872f10d6 0xec0dd802512da 0x22433e87070e0a 0x79200ec01d049e))) (q (q (w 0x7414c40258c96 0x2c51b84fc803b 0x264c01b89948017 0x18f4365886b1072) (w 0xd3411a844f0076 0x1c0c29985390dd6 0x3844344800b028a 0x2e0a1801d0e0e)) (q (w 0xe4473680150071 0x50c42f800b006f 0x30bc01c400b803a 0xd8c52189f1006e) (w 0xde5ce86350496 0x1eba044c01107cd 0x113c06982f9192a 0x18f42058b4b09fa))))))) (q (q (q (q (q (q (w 0xec4b682d11326 0x13f420282a081d7 0x39cc4ca80eb1d4a 0x2c01d896d12b6) (w 0x1c1c70886890c7a 0x373a005c143003a 0x170c27e8c1b15b6 0x3844344800b19f2)) (q (w 0x50c00e80890e0e 0x64c05b84fc8017 0x50c044800b032a 0x1cbc7bf400b803a) (w 0x21ac43a8a9d0f72 0x225c37586e70d9a 0x30cc393836913fe 0x2c01b80890076))) (q (q (w 0x2642075c143003a 0x282c2084123956e 0x740a180370416 0x25ca0ddc0eb0016) (w 0x3c0c72d41e58e2a 0x7960f28715049f 0x792195c0ed1ba5 0xcac36588750e5e)) (q (w 0xdc04483e90376 0x74383863d0286 0x3fa0ddc0eb0016 0x1cbc4b683979ce6) (w 0x13f407686cb10ea 0x50c01b80890376 0x3b6005803b003a 0x1b244388a130245)))) (q (q (q (w 0x3b407b84fd07d2 0x3ac0a180890076 0x3b600e87070c7a 0x32c4392880f0ad5) (w 0x192432588430aea 0x284c4ca8e5b03ca 0x21d439787ad10e2 0x1bdc28e86cb10e6)) (q (w 0x14ec1b4817709da 0xec53589ff07d2 0x13f4208832b072a 0x2c01b8d1501d6) (w 0x50c04480ed032a 0x1a3c4ad400b803a 0x1b2c43489e5006f 0x34c6b383690076))) (q (q (w 0x74005840d09fa 0x35941868e208113 0x1a0427e808901d7 0x2c00e8d67081a) (w 0x265431f82a08113 0x253a076c9931322 0xec07641bb97f2 0x3b60058a1f0112)) (q (w 0x740768507141d 0x146c1f140ed8016 0x5445ab41e58076 0x7407681e50802) (w 0x3b6044800b010a 0x50c0768b4d1b41 0x3b6005801d010a 0x3d3c1fd877d1afd))))) (q (q (q (q (w 0x227c4c889310246 0x21cc54a88711426 0x2f8c1d989951a7a 0x105c12388710b22) (w 0x95c1858bef0d92 0x1bac06980ef0a36 0x13f427b853b112e 0x18f425884b30a62)) (q (w 0x13b41c68e070e06 0x7450f803b0932 0x48e07680890016 0x396a0a8cb83121d) (w 0x20e439789930bca 0x1b244358875132a 0x113c25784fd01de 0x2d34383836902a2))) (q (q (w 0x21404480ed0246 0xec005801d143e 0x185411a81b6803b 0xcc409586e706d2) (w 0x23e454089db1c1a 0xec00e867d08ca 0x3712005c2990016 0x1e5c279401d8b86)) (q (w 0x2ab40a18e948113 0xec00580290e12 0xf1c0a18d9a81db 0xa45fb8677155a) (w 0x1c0c07683950076 0x258a005c00b0e12 0x8ec196403b8876 0x48e3ca823c81db)))) (q (q (q (w 0xbe20a1c67f18b9 0x1e8a0a8c17d02f6 0x155c4b8417b8c82 0x10420f2c545036f) (w 0x25c211dc67d0cee 0x1b0c74b42478016 0x1ec43e48b5e84af 0x1d214cca31127e)) (q (w 0xa860f987810ab6 0x13b41aa836b0531 0x14c2185c96912f6 0x2c02c430d9942) (w 0xcc624a855080b3 0x11aa1e7c6c3079d 0x175c64643e3915e 0x175c36f43e78b0e))) (q (q (w 0x20fc39d8e4e87df 0xfe62c287d287ef 0x2742200c435009d 0x14ba1f6c3ed07e2) (w 0x3ad449f440385be 0x10561aa8b19120e 0x702218c2011495 0x7065c787ff0f62)) (q (w 0x379a21ac62715a1 0x18c6ef443b8a1e 0x1c3c653406389ce 0x15341f044478bba) (w 0x3e427280190893 0x2b1c66140f9964a 0x140407c8475810a 0x11ee0318a3b01f3)))))) (q (q (q (q (q (w 0x1b846d585d70636 0x120e280868d194e 0x125e3b785451a19 0x19c2a680cb17a9) (w 0x3e407a8cc31a3a 0x18c2f085d71476 0x192462c40f98a02 0x16ac0fa80a9182e)) (q (w 0x284c4f28b850f8e 0xba43d387a1153a 0x31bc4b4857506aa 0x24944e089b712f6) (w 0x235225bcc0d11e6 0x792265cdeb1d9a 0x1a3c4b041e597be 0x1ec45c785ab1e0e))) (q (q (w 0x30240f2c1e51106 0x132c73b8a3b01a6 0xfa438484ed096e 0x386c373850104d6) (w 0x2f4a25bc0691a3a 0x155c4af44cb85ba 0x1a5a278c377099b 0x260c4d884c50c3a)) (q (w 0x2e3c5f185ab1366 0x1bea289c883110a 0x302473b851309e2 0x3acc1e588d489e3) (w 0x18745e343cb9d9a 0x26f42628d270b56 0x13c44e0898b136e 0x1b9c25b83cb1812)))) (q (q (q (w 0x2e8470d818b0176 0xfa41358d1d0876 0x1a438481010a02 0xf2e21c818a84d7) (w 0x18744028f210d1d 0x13c64188958896f 0x259225bc4b71691 0x13da289cf110d1e)) (q (w 0x330a135c50104d6 0x131442987e519d2 0x12de73b84f1096e 0x330c1f485ab1965) (w 0x1ecc3d88a131106 0x12dc28944f19cee 0x3b0225bcc0909e2 0x330448244f18992))) (q (q (w 0x26f42628d270c3a 0x12dc4e0898b136e 0x124c1ee88d509e2 0x32406280d300d6) (w 0x386c5ea83d11476 0x1c24280826b044a 0x175c07c8c9f04d7 0x3e624184470bc2)) (q (w 0x105223dc50108f5 0x25ec63781f5151e 0x255a20ac9c112d2 0x79225bc92b1a26) (w 0x15cc2c882450c7a 0x1b9c6c586c5082a 0x1dc07980b50022 0x37dc0698709002e))))) (q (q (q (q (w 0x792122ccc307d2 0x132c60484151cee 0x139437586e71d9a 0x1c2428088d50196) (w 0x79610980d308f6 0x91437582bf0731 0x1dc07980b50022 0xf6c384806b03ca)) (q (w 0x2b7c1f48df70426 0x3ce23d83df1986 0x1bd4362858f1831 0x20c1608cf50a9e) (w 0x1dc6e58edf164a 0x3cc032854f17aa 0x120c2238cc30856 0x1b8c18d847b07b6))) (q (q (w 0x3ce07c888d0a02 0x223407985451a35 0x2ae44b940f381f2 0x100c1a541e592ee) (w 0x3cc51d42139882 0xd5466988ac81e7 0x22340798062848b 0x2c92079c50101f2)) (q (w 0x1dc06542c188ea 0x13dc1e183e100ce 0x3cc5eb8e1b17aa 0x1de07c888d0a02) (w 0x102c05a83e11bbd 0x1b142808cc31476 0x139c76f8a3a8733 0xe642c4858b1c66)))) (q (q (q (w 0x3cc5eb80770a9a 0x1de28080f9111a 0x23b2079c2c90489 0xddc4af40f999de) (w 0xe66458899a848b 0x100e6378cef1d9d 0x37d2223cc2b1319 0x11d61a783490326)) (q (w 0x120e4cc800b088d 0x42a278ccb51331 0x2045da45138ed2 0x145e2c58eb705da) (w 0x329a297c2390659 0x155c4b445398bce 0x25a4005895e8aa3 0x24922c2c55d0aa6))) (q (q (w 0x1aa2cbc9110016 0x163424883c51e5e 0x17ca2e6c00d02e6 0x71a2f2c4530ca6) (w 0x8d405d8e9d0b16 0xb2c0e4832d05d2 0x2a741b48b0706aa 0xbfe18282ff0f72)) (q (w 0xcc22fbcb0f0b91 0x12445ea43319832 0xe4430460989ce 0x4c008855d0073) (w 0x92c5b34621802a 0x15746b4468980ca 0x5474a88bd10c2 0x2bc2353c0110026))))))))) (q (q (q (q (q (q (q (q (w 0x22f443086a70016 0x4400980151d2a 0x8560e982148d4f 0x8b2356c6a90de9) (w 0x4401c426984d2 0x244c2a98013002a 0x463108d690016 0x21144f9804519fd)) (q (w 0x1e2459580db01be 0x15fc2d98d230ff6 0x1af417d82f7030a 0x79c4388a130b5a) (w 0x2612009c86913ca 0x187425640158c3a 0x139424986868073 0x21c1cf404589c6))) (q (q (w 0x12b624984e2830b 0xb9a2d9c8771295 0x42310c3551d52 0x1a541d846db872a) (w 0x1c562678a768e27 0x1e3c38b8131047d 0xcc4f588ca8e77 0x56c63947698062)) (q (w 0x734001802d05ce 0x2f546508d0c8ef3 0x26c19c47979c36 0xce62c38d528137) (w 0x19be338866f0021 0x1f0e10085d30671 0x4dc56f854b0a65 0x4de1e4803d00ce)))) (q (q (q (w 0x25ec1688a7510b9 0x25a44e1806b0d12 0x4409b81dd0f86 0x17140fd8477115e) (w 0x161c33286110672 0xa7209bc5d30c5a 0xf409b80691e36 0xce42e281fb0792)) (q (w 0x161c31686130c22 0x4201ec5d30cca 0x1f603e808100fe 0x13f427c84050a35) (w 0x17147be8a2280ff 0x4de2ab898a8103 0x75e0eb82691db1 0x1bea0fdc57f1931))) (q (q (w 0x1f2134c65b0702 0x273a14ecafd141a 0x31c03e43818e76 0x146e57f89c0818f) (w 0x1cbc30f836116bd 0x2bfc40b881d17c6 0x25f449889951326 0x106447c863d06d2)) (q (w 0x1c0c50c884b1b4e 0x154c4cc898d0dfe 0x263c2aa85570ab2 0x14ec46b8909113e) (w 0xe3c008465b878e 0x2ab4381873b8722 0x1fe62438ade8fef 0xd3c1a48193073d))))) (q (q (q (q (w 0x1ffe38488f4873f 0xf1c32d870909e1 0x201e4e38ce68cb7 0x33cc1fb83690425) (w 0x1dbc1ef83db0176 0x36c20a88f50316 0x1dc4d2831f127e 0x178428586dd0e1e)) (q (w 0x1b8c4cc8cbd12d2 0x84e2f089990a16 0x2f121fbc18b11e9 0xf9447844159942) (w 0xf4420f87e31536 0xfdc4db857507e6 0x131418f850f0dc6 0x2694109898b1382))) (q (q (w 0xf9401488f487cb 0x1c3c2a68bf487cb 0xe246fc43f79882 0xb446c688ec901b) (w 0x2ea456b8a049037 0x177c04d48318592 0x1c5c1ea873c8137 0x61604281849067)) (q (w 0x74632481d10d2d 0x19a6334866b0021 0x2f3c18b819114f5 0x2ec5b4466b85ae) (w 0x120c26782e9135e 0x25ec165825906aa 0x21ac4348a9d0cd6 0x26944de85770d9e)))) (q (q (q (w 0x6c3e1844b1386 0x171c33783c308ee 0x8042c485c90816 0x200c359444b8ba6) (w 0xaec0fe8115085e 0x174c2e58bbd0022 0x76c11741fd8402 0x7f4255804d04ee)) (q (w 0x162c2e580f501ce 0x65445f8d631a0a 0x8042e98c1f19ce 0x1acc20684c683fb) (w 0x200c11080691826 0x8b2110c5d303b6 0x19bc2e5822114e2 0x162c1b482010ba6))) (q (q (w 0x1b3c43a872f009a 0xc6449f831b1386 0x8862258ce303fa 0x8841c582ff12f5) (w 0xc6c4e186cf10d6 0x8862258ce303fa 0x133c4d28bd71331 0x26bc17487a104b2)) (q (w 0x25ec0fc82cb06aa 0x3a741c581930176 0xe2474d897a83f3 0x8845de81f90022) (w 0x26f42bb82010b16 0x270c18c893f0f86 0x112c67181fd0636 0x71c74e41f986d2)))))) (q (q (q (q (q (w 0xba411a81c90176 0x1eec3d0832d160e 0xb2c1b48775170a 0x2dc4d7422186aa) (w 0x1edc1978529016f 0x10ac6ef42598f42 0x9540eb804d0866 0x266474e80b9038e)) (q (w 0x2c1c17481c90176 0xb2c1aa822104b2 0x3345e7819312f6 0x17242e3881108ee) (w 0x174c1b4830703f2 0x1f0c4de85770402 0x112c67181fd0632 0x2260448776819b))) (q (q (w 0x2de405bc4cf016d 0x19bc07b8191134a 0x270c2e485c707d2 0x71e671831701a6) (w 0x10ac273848316f1 0x2a8c0ed822d0866 0x34c53d8d8b0576 0x269405980ad0b16)) (q (w 0x172c1f489c301ea 0x71c68280f11ac6 0x1f0c0fe831b0632 0x112c67180cd062e) (w 0x222056c2010ba6 0x2b44bd82cb016e 0x26946b185cb07d2 0x341407a80f10166)))) (q (q (q (w 0x33418b80d3038e 0x112c67181fd0636 0x1f0c10089bd0aee 0x13b414c40898ba6) (w 0x103c2558aae815b 0x33616f807c816f 0x2232078cd9715fd 0x148457f41c78bae)) (q (w 0x7e62918afe83af 0x7f634881491b11 0x8863778c8b0de1 0x23e4472859f0021) (w 0x3c60d180f0845b 0x16c212ac5f70b89 0x6ce2c087d30366 0x271a12cc72910a5))) (q (q (w 0x196c1b342778bae 0x1a42a6848d0536 0x3ada034c70f02e6 0x32ec337867101f6) (w 0x10b4110800b03c6 0x1ac4626849d0a16 0x1ac62082730d72 0x1bc40b986dd00d2)) (q (w 0xb8214cc70f0dde 0x3ec3628301037e 0x78c65d86710b92 0x142c21682210016) (w 0x1ae43588c4d093a 0x1a40358c4104e6 0x1bc40b986df0dba 0x1a614c870f0dde))))) (q (q (q (q (w 0x269a07dcbbf1281 0x1820b9c99d0ace 0x2dc64185c5054a 0x1f2030c6c31d32) (w 0x2de362858b170e 0x2de05b85890d89 0x102435b866d11e9 0x39bc16f825500fa)) (q (w 0x335c05b86c300c2 0xc8436e86df0a12 0x27740b48639112e 0x18638786df00d2) (w 0x20a43d5862112d9 0x264a05bc1d30b36 0x2de4a380b70aee 0xc1433781c50b8d))) (q (q (w 0xd2c1c5834f162e 0x186c05b41bf85ae 0x6fc31c82250c5a 0x5a438786df00c2) (w 0x18b431c800d13ba 0xb2c4bd40b780d2 0x2dc165896c83c7 0x18b40068061037e)) (q (w 0x27740b48639044a 0x18638786df00d2 0x18e4112889709e1 0x70c12940b780d2) (w 0x25b40b4848f0696 0x8941b48e1506d6 0x2644418894682d3 0xc744ad822502d2)))) (q (q (q (w 0x344ee861b0a2a 0x1a431c82250c5a 0x106403086dd0dbe 0x3842006c70f016e) (w 0x28ba030c321072a 0x2aa403080110cea 0x1b7c05b8a1f001a 0x14ac5c4400d8e1e)) (q (w 0x2d8c1cc8e9f0be6 0x256c381836905f2 0x1dcc3d787bd107a 0x19b460487d30d82) (w 0x106424186ff0c7a 0x3034627861b0dee 0x196c38786df0636 0x18e444b8225001a))) (q (q (w 0x225c27880690c5a 0x360348639044a 0x3435186ff016d 0x25b2006c0690e1e) (w 0x302436087b51cd6 0x1c3c60686ff0cda 0x18637b84190906 0x36ec05bce331415)) (q (w 0x16144ae416989d2 0x18465c8168837f 0x1bcc5e586370c5a 0x345fa8e2500d2) (w 0x25a2030c70f189e 0xa42784253896e 0xa6e28e84f08533 0x13c205cc0b900f9))))))) (q (q (q (q (q (q (w 0x1bcc03081670a66 0x1a44ee870f001a 0x184346816880c3 0x1bcc5e58bf50c6e) (w 0x1c3c7128069001a 0x15dc5f389bc80c3 0x2bd45fd41699812 0xd4c5fa81d318d2)) (q (w 0x252215dc1f70de6 0x5a415d894b0aa6 0x1404316861b03ee 0x1c3c00680690dba) (w 0xdc44b8416980c2 0x14045a181688577 0x5a638786dd03ee 0x251c4c98dd512d9))) (q (q (w 0x345fa862d0c36 0x5a4387806100d2 0x186654873e801b 0x1a638783f713f5) (w 0x173c38781f70051 0x31544c84169801a 0x260a0fbc96d128e 0xb7e4b5894518aa)) (q (w 0x25bc4a48c551339 0x255462a89b685c3 0x16cc4b842ff92f6 0x85c20d8a5a860b) (w 0x15d40f38b3103a6 0x284c3c487af1536 0x17c4d343078f66 0x26044a5893512be)))) (q (q (q (w 0x17e35f86bb099e 0x26744b783071dfd 0xe564bf895d1292 0x1a40b4805f08f6) (w 0x342ed85cf0bba 0x139c2a68d1c80bf 0x28ec27b811109ca 0x143c006870f0dc2)) (q (w 0x269c2778b5287ef 0xe54267894b12be 0x173c02f850f07ee 0x5a400685db0bba) (w 0x364412405f80d2 0x2a5408582170976 0x1e9c3d487890fce 0x269c43b80410346))) (q (q (w 0x229c49a891112e2 0x134426989811296 0x30403040d9899e 0x4341eb81e10562) (w 0x2a542ce8217012a 0x1e9c3d48a090f12 0x1040e988770346 0x25244ce896f1266)) (q (w 0x266c48688db12fe 0x173c2ee80d91146 0x1aec0b4800d0bb6 0x1c3c02f8c7700d2) (w 0x1b145b08e3280c3 0x25651d830313f6 0x31dc03180690dc2 0x1404387800d0bb6))))) (q (q (q (q (w 0x13c202fc05f00c2 0x5a402f84470832 0x79c1838dbc80bf 0x257c4d389af0592) (w 0x155c4aa40619296 0x786266896881b3 0x35ca158c557136d 0x2e1417087a114ee)) (q (w 0x28bc565863d1812 0x342e785dd181a 0x882170c41900be 0x1b6a181c6f116c2) (w 0x1c3c7718e09143e 0x104513441b801a 0x24b2216c1e70857 0x17c0e9842d18aa))) (q (q (w 0xbea216c575181a 0x25fc49780db1b1a 0x303402f81e7085a 0x173c2ed847b0aea) (w 0x367c494442d801a 0x177421689451292 0x11ec2ba8c0d00be 0x10b600685cf0bb6)) (q (w 0x10b44a08c5512ad 0x10b602f800d0bba 0x24c47548f370855 0x15d4216897d128e) (w 0x17c00685db0bba 0xb844db442b981a 0x264423d817305c3 0x176c2e7842b1306)))) (q (q (q (w 0x289a215c169001a 0x3cdc2ba80410592 0x26444ad89311d52 0x10ac034897d128e) (w 0x342ed85cf0bba 0x5a40b9442b80be 0x10aa0b9c00d0b9e 0x5cc17043f787ee)) (q (w 0x1a42ed898307ee 0x5ce00685cf1322 0x10644cc83071e8d 0x251c4ad8553131a) (w 0x176c2ee897d131e 0xb860b98169001a 0x20b454e85530609 0x342ee806902d2))) (q (q (w 0x159c030430585c2 0x2f7431e8bf705fe 0x17c0b48395060a 0xfdc2e7806902e6) (w 0xb8400685dd0bb6 0x173c170806905be 0x17c00685db0bba 0x106c733800c80c3)) (q (w 0x5ce0b48c6900c2 0x5a40b980691871 0x5a403484f082e7 0x18a034c1730832) (w 0x7dc28086e1012a 0x342ed85cf0bba 0x1840b98c7500be 0x308a006c0690e1e)))))) (q (q (q (q (q (w 0x2a845fd405f88a6 0x1864b68355072e 0x2642034c7090fed 0x1c241094095988a) (w 0xcc418141699096 0x19fc00841738952 0xcc425441f78cfa 0x2c64684892885bf)) (q (w 0x2dcc0e78e2285c3 0xb241bb8ccc839f 0x16b43848bb285ff 0x1ebc41689c1140a) (w 0x34dc0f3891f0afa 0x344a889b90592 0x187421e8bda860b 0xe440084307856a))) (q (q (w 0xe5618f83ee8663 0x34321cbcbd9078d 0x2c5b480810792 0x1f4473807d0b12) (w 0x32847794081941a 0x39bc04043ef8a62 0x2b944c58039136e 0x3428786d50a16)) (q (w 0xe600583970a8a 0x1dc18f802b07c9 0x39bc03e4081801a 0x262c69383db136e) (w 0x2044aa83071c32 0x1dbc299814719e6 0x1514005803909c6 0x151475384e28073)))) (q (q (q (w 0x2b0c214826a8103 0x2932135c00d1c56 0x2fbc3718d0f0bc2 0x204320826b1782) (w 0xe40a2813f034a 0x33cc0878111072e 0x1dbc2a284e30a66 0x49c21f8d0e821f)) (q (w 0x9ae18e8bef0dc6 0xddc4828abf1e61 0xe5e30e8a831126 0x9ac1cb8c350619) (w 0x33cc0d28081021e 0xf44299813f028a 0x151400684e30ede 0x142c13740398072))) (q (q (w 0x2962087c0390103 0x2832065c0cb1b96 0x43c5b480cb0a8a 0x151400680390a1e) (w 0x32e2a2819e8073 0xe4006800b1cad 0x26cc1d08964821f 0x138c1e88e6f193e)) (q (w 0x1dc4a88e850a1e 0x151428784e3021e 0x395a087c039001a 0xe408780cb0a02) (w 0x3ab201cc00d0016 0x2c4de80cb0a02 0x2c48c40cb8072 0x3bc135410f8072))))) (q (q (q (q (w 0xb245368b96833f 0x74c0cf89631e42 0x6940878077129e 0x14cc05d80c9028a) (w 0x32c28784e30ede 0x15140058039137a 0x1384040876e8073 0x9d41b340398072)) (q (w 0x151468c408182de 0xe40c5850f16d2 0x20c17689008073 0x32e258868b1aa2) (w 0x32c460851707c5 0x2c1548ef68197 0x32c2eb800d0072 0xe4014800b0912))) (q (q (w 0x175c77b410f801a 0x3401c80290552 0x2d84065419f8016 0xaa408786f5033e) (w 0x3401c80290016 0x16242c5807c821f 0x43e0878530833f 0x5244ad82031791)) (q (w 0x2b2135c9951332 0xaa4201898d0aba 0x264a056c0390016 0x1bd430d830b13aa) (w 0x2b44ca898d06a6 0x175c2e582010806 0x14cc05984fd1dee 0x16d46a8846b095e)))) (q (q (q (w 0x640068029089e 0x2c01c82a9021e 0x2ce18d802a815b 0x2af2056c0ad0a61) (w 0x3ad477b410f93fe 0x3401c800b0552 0x25b461e826a84df 0xe400582a9132a)) (q (w 0x2b4135c26f001a 0x397c2db8d1685db 0x3bc4e48ac3009e 0xc740148509038e) (w 0x14cc0b181288617 0x1b5425441299cbe 0xc7400582a90252 0x1b14056826f0616))) (q (q (w 0xbb400680391a2e 0x342da80ca8253 0xaa468b81290a62 0xbb401c80290016) (w 0xc4408783128197 0x2c361819f01ce 0xaa406580e7863a 0x2b401c80290016)) (q (w 0xf2429840cb85da 0x345c362807d04ee 0x392c06580e7009e 0x2c154826f05da) (w 0x2b605680390052 0x2c135830b1ee9 0xa2065c26f0072 0x34b455340e7938a)))))))) (q (q (q (q (q (q (w 0x39c0a4893101fe 0xe429d83711eea 0x2b4065800b001a 0x2c01c82a912da) (w 0x32e0058998815b 0x24ea01cc039015a 0x9c40ed40ad8346 0x134073cd5b15da)) (q (w 0x175c18d845b1c96 0x143c18f802a821f 0x175c18d80e68057 0x1f542ac874681cf) (w 0x3be45f28eaa8253 0x58e18f85091382 0x14240b18dbf033d 0x67c2db80e882c7))) (q (q (w 0x3c6c6e784f681d3 0x1b8c77c8e6f01d2 0x58c28489c1038e 0x67e2848af682c7) (w 0x6a4096426b82c6 0x1edc21d88bd1712 0xf5c1e989950c4a 0x136471387a107a2)) (q (w 0xd540e9857710ee 0x25dc4dc8e9906d2 0x1a439386c50e06 0x247447588b30e12) (w 0x26ac4c38ceb12ca 0x3a44e281630016 0x9ac2eb89510a12 0xb240e98b5881d3)))) (q (q (q (w 0x259439389b90aee 0x268400589ab099e 0x3a4384839512a2 0x58c63b899482c7) (w 0x16f438041638e12 0x8845b0808b071a 0x2c18e8c7718b6 0x1aba110c7090de2)) (q (w 0x15dc16481d3170a 0x8844b287271372 0x58c30d86f106a6 0x268400589ab099e) (w 0x3a4384839512a2 0x1dbc06486ac82c7 0x88628780390a8a 0x4947b980c90349))) (q (q (w 0x395a092c311024e 0x395a074c0e902c6 0x58e27681278e12 0x696379854f14e5) (w 0xd8c31982250ddd 0x133c182826b834a 0x30ec5ec8a791356 0x3a44d9896502c6)) (q (w 0x49e0938c7682c7 0x58e4ca84ed02c6 0x44455a83e915c1 0x26545d68ba1105a) (w 0x15d40e983a107a2 0x1b844b282c903ce 0x144407489b318ca 0x58c4d0829512a2))))) (q (q (q (q (w 0x8841ef8c408223 0x9be28880290316 0x272409284011585 0x496077831d05ae) (w 0x2704074826f19a1 0x270477c81110e12 0x268414a81110e12 0x15d4652411182c6)) (q (w 0x143c37141638592 0x49c0778a3a84df 0x1c242b389c0824f 0xa5600589aa84ef) (w 0x62c4d082771355 0x143c6d2850f00ee 0x143c68184e684ef 0x259413b89510592))) (q (q (w 0x1c2438642a9824e 0x79c5428b6f05db 0xc164b289511366 0xc143d78a9d0551) (w 0x49c287811101d2 0x155c4e0412784ee 0x151c27242778e12 0x3a42f342a98192)) (q (w 0x1c246d243058222 0x143c2ab89c1060a 0x268413b8ca6860b 0x105213bc3050aa6) (w 0x151435480c51152 0x444074876f0072 0x26ac154800b024e 0x1d72093c50f04ee)))) (q (q (q (w 0x44607481110e12 0x3a4093802919a1 0x2682088c1111382 0x44428482778aa6) (w 0x3a409380291356 0x154c14a8e5681d3 0x19e408c411189da 0xb7406641198022)) (q (w 0x46633d8118819b 0x49e68b8d1100f9 0x3f214ac5671841 0x1cb44d340fd9c5a) (w 0x3a449d42dd9296 0x24a4684892c860b 0x5c0a5430b9276 0x6600c814a802f))) (q (q (w 0x1f204ec09d00f9 0x2bc03e414b85b6 0x2d605a807c815f 0x1f2058c0b100f9) (w 0x31403e4147828e 0x3d607a807c818b 0x1f20a0c14100f9 0xb640a5407d827a)) (q (w 0x52e0058c60827b 0x203216ccddb0279 0x5045e642db85ae 0xc4e2be85e48623) (w 0x3b2207cc2f101f1 0x15d44154397827a 0x7462ba81d08743 0x3352127c24f12e5)))))) (q (q (q (q (w 0xdec29743e39962 0xb4438d87170e96 0x1914321858286f7 0x20ca1f2c5f90bf6) (w 0x28f42cd8599039a 0x10563c081f287ef 0x327220cc00d12ed 0x7546ba441b8a0e)) (q (w 0x1d1a214c62906be 0x25ea215c4a7050a 0x15147244247848e 0x10be2ab897a885b) (w 0x10ce35e85a705f5 0x9cc11980491941 0x1aa404083670872 0x15140c5876f0a62))) (q (q (w 0xaa418f80390442 0x10ee01480818a1e 0x319a21ec97b036e 0x25c421e87091b4e) (w 0x18fc574443b8876 0x1dc776443d92ea 0x25b44b982b9087f 0xfa452081e48573)) (q (w 0x119c2ce8397103e 0x386c29883d1122e 0x15744b780770a02 0x25c401c85450572) (w 0x15d44bb8647085e 0x344bd896d12e6 0x1b84080832083cb 0x79421e822d0a16)))) (w 0x1c244b6897712e6 0x2b983ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,15089733908562725355524),(5,2089179),(6,2040049),(7,140203907702974),(8,13825851550),(9,7646740798518372369754638820360196),(10,1053952271551668296),(11,981874339568910491),(12,981891931754954907),(14,77077839584549566758142111),(16,83570937184261),(18,1612350795918270511),(19,1062978720179380399),(20,136904634491092),(21,1121523315103834265),(22,20669816852),(27,1396232444931719190),(28,16712024283),(29,8633895973994812104758),(30,76775940216086230847529086),(33,145138219417609),(34,8744747601617900372123),(35,145140367032329),(37,616564265785075222772851482792),(38,13423018121),(39,13423149193),(43,7140200555209034692118893428015133),(44,136355080093915),(45,15089778950057228369924),(46,589330490434425815846331203746),(47,17780270328602092265278209970992627716),(48,954865387798986788),(49,9187451444438664511640),(52,140204444541115),(53,13691617436),(58,14942214005766452543494),(59,136903627808937),(60,65139311481449363752120152886060646406),(61,89620667891861),(62,873801142919995547),(63,9150625510285588496534),(64,9187464954136222834841),(68,9372031483960523825278),(69,1148520721666203814),(74,109416420787294906291683370),(75,229252201406500),(76,1391674411291320345),(77,614091104682591267289528844452),(78,13020446739),(85,1914091971288031279),(86,131951596797985),(87,106663500800149),(88,106664641708181),(89,1121523315305275561),(90,106664641708183),(91,7527172410313954246838),(92,7158138430403755819156),(97,1243008891927830546),(98,959373384130699413),(99,959373384130732181),(101,14698578046),(102,13020651699),(103,140204444410069),(104,175929175818285),(108,139649251762216),(113,10256777031044749778962),(114,10256777044239291965458),(115,9187518980837935956104),(116,136905305038960),(117,71939609631215274062962839),(118,94904624722236330264117283),(120,4169378531960412405785),(121,32439284269076),(122,968380584794800279),(124,1396255526421454886),(125,11364014096900268933170),(126,1017931175744962711),(127,1441268439192158267),(132,96725281694003295951323168),(135,9187518998431061581976),(136,16107044951),(137,990909029164458135),(138,69822882502621565881204900),(140,71032952232065437472727198),(143,139650459689018),(145,14905230445627425775650),(146,616559429491437888107554603161),(147,129207784456375),(148,11990793518361339887622),(150,15121510078609214046209153087049875460),(155,139651399245896),(158,13020618931),(160,873801142920011931),(161,140203504623791),(163,986394983572717723),(164,131955624050769),(165,140203772371034),(166,8043699248328822980763),(168,1396146124410331167),(171,175926021586973),(176,129660688624812113319378964),(177,15385557452098179096617),(178,99136012849498702830141479),(180,1121514518205505662),(181,118761551306910),(185,9445813958307351265466),(186,636372817165024375201051394201),(189,1630372891680661578),(194,139651869827254),(197,120411020501188),(198,7969822187946138304648),(199,17114734655),(207,1148554809748152473),(210,140753260683452),(211,10805805208),(215,169337474703396),(217,15386196902770717016099),(218,130869835760325128897200163),(219,119859250716730),(221,1080992564704550952),(222,84632739837807444093042713),(223,14362787894),(224,8539174248719281661762457749815300),(227,1121523315238051993),(229,279798931323641768027426439172),(231,911194598453941634483484459111),(232,13578415989046484197455),(235,12987016784682230030361),(236,11275640994),(237,11544076450),(240,139652607950902),(241,139650460008499),(242,1144051209986326586),(245,1612350795918204963),(248,10846928735012546469922),(249,10847144907794660253730),(250,170428262178838),(251,140203773485214),(252,12987016784682095435801),(253,1878057675569782834),(254,7822320273706361667692),(257,1080992567657488495),(258,8523364145387386757278),(260,819750800968704162),(261,1035952722691031239),(262,1035927981531652258),(265,1144051208040030334),(266,162730942472230),(267,162730472685576),(270,1121515067961434281),(271,1860103206819610706),(272,1121516718034223257),(273,1612347497383387183),(274,14832804012),(275,970579147049783329211019296774),(278,140754603040951),(285,9408915967108852539586),(287,6369414459848786694579663816376346),(289,9408686257138100986029),(290,981884782848458815),(291,102263037837370),(295,11806952137355204690022),(296,71939794188730202729169068),(297,11807060223746261581878),(298,70126220951332925597876386),(299,8781690619463602692265),(300,202867143884836),(302,1657500592316456997),(303,11216124833512066236456),(304,1657386792661942317),(305,175926021562405),(307,63473212942080005790860637184259653638),(308,1720444883556589615),(309,140753260683451),(311,1121523864859771033),(315,131955757547611),(328,1396176911071592495),(329,126941269622481847776002086),(330,963870384338985023),(331,574473698252265855907775398024),(332,139654688719060),(333,17047388251),(334,1058466873409495202),(336,2069021195043428880163663530557446),(337,544997684500103247),(339,9372026984762365821119),(340,986407079945412761),(344,139653412601947),(347,11216124826914795126824),(348,616566683599703854347597594649),(349,981886981871714367),(351,846779546229661850),(352,41376886855392946000521438505370574997),(353,131953275027624),(354,8486258940773581807718),(362,119988322814695694584037380),(364,1040442027123564713),(365,1058448729051619482),(366,4665494001476583029073111455031346),(367,77380107959973416944697530),(368,11806672895481978798139),(374,77078208559971686147489960),(377,1022646675111050293410137563159),(378,130857387475107),(383,571990141716267044),(385,1153051261610393786),(386,136905304703000),(387,62129588215849),(389,96722920844087614429970456),(390,120960977535173),(392,8633950029289935356063),(393,13355929156956256428111),(401,178125917454405),(405,118210990170265),(408,1148531167496462510),(410,89469366124568120604819514),(412,1085496718383702182),(414,574473698252265855907640967205),(427,1053944579600760895),(428,1765450090820255760),(429,7932955736791659724953),(445,28683162828666156985474082927229408600369316020228),(446,66527836299302),(448,1924893726257578010088028931952122638848832205545103474692),(449,14094708658021262049327),(450,1396185707164614687),(458,1153058409308037273),(460,8043744286523381202967),(461,1121514519010992287),(463,76773726363573865208463530),(464,4169459615997909983273),(477,1878046129221296178),(480,126034132625999394608021571),(483,136903896236219),(485,1062977619862683861),(487,909835989534924979),(492,1459208065542299714),(496,112163609419970),(497,32702359267595289571606092986163790208524798263300),(498,4036588706510639396955226255464619450640154628),(499,9187537021625664159913),(501,1540278906216013846),(502,17115291237433247915540746219387142148),(503,990912328840577176),(507,7971868420185698236551158334275588),(508,1878059873988919331),(509,12027664488512367419458),(512,128106460676233),(513,139650460467263),(519,963883583378350274),(520,1035941177416278210),(521,1035945575462789314),(522,14905428604010761609250),(524,136901680824378),(525,118210990366873),(532,195733740199981),(533,14352066815844717559814),(534,9372063014109274923221),(536,8523413693780588945577),(537,11437445250892131917846),(538,14315182367881767813124),(539,72846562344929316084162736),(540,129758010237125),(541,9187514478887575953466),(542,8633913988393321947194),(543,9187437917693910442042),(545,1657386792662163501),(546,1153051812507123899),(548,995412629060624578),(550,8781713157805590405283),(556,12101482991104444407878),(560,108210667280679874568093743),(569,7343049350197241128486661276581930),(570,76775607935975732257636522),(572,193521361985568),(576,126034501605920164077453380),(577,117661972283475),(583,995399983804268701),(587,986407079945781400),(589,21475344401),(590,77380144848956864285180080),(591,129207314849979),(596,1153053461707456698),(598,1067474072463122637),(605,1477237307928551432),(608,1477242805352472646),(611,114912791199944),(612,15772115107),(613,846779545894019226),(622,9187302805307043135638),(634,579387977797812130688010534940),(649,1950076232515371016),(653,106394844153009997802446873),(668,633900564601858812921152864424),(673,121510733455532),(680,139650191286326),(713,169332106354748),(715,8456454161),(720,23891640325),(727,175924880646176),(729,1387228543272566843),(733,66527702081604),(736,8523413686633763471555),(737,8818584116956870533279),(742,1058467421688979645),(757,1612358492768493638),(760,90069069184355891866329122),(769,66527030706212),(772,9187451444438664585364),(773,108206756962795046262595642),(783,500914421684391879301629848670728880177156),(784,1387225244737429554),(791,8892402629444485013660),(792,8892402629447102455981),(793,130307900022971),(812,484583194241451952464452778213042158616580),(814,140203907580091),(817,2555858464789129534723152861593606),(820,132507192090782),(825,140754603090127),(834,1144042963649331311),(835,112161730027669),(836,1071985919098577069),(838,1153058408100339881),(839,170428463505430),(848,8855491115352408834134),(851,136903023509662),(852,15906726044),(853,8781708649255677542556),(854,129207381754012),(858,9445818463005819003055),(876,4103824420985931062832258107031623959022977028),(877,1148531167496429742),(882,9445854489604351402137),(886,14363033727),(894,128653061865505),(898,113812272791734),(905,11806425174962216599584),(906,33249260510084283572494386),(907,14499438098204019703812),(908,12617964804669589348377),(909,14647012050793696116740),(910,195720653922372),(911,14794586003383372529668),(912,14942159955973048942596),(913,14794631044877875544068),(914,15089787958356128956422),(915,140754603040999),(917,66527702040612),(919,3547457),(920,8523364143188296319128),(921,107212853936277),(923,3252489),(924,3350793),(925,140201558532283),(926,14499483139698522718212),(927,14610163604140780027908),(928,14794640053176776130566),(929,14942204997467551956996),(930,124825206662251983023669283),(931,14351918195407746891782),(932,34156213174254881469030473),(933,14610172612439680614406),(934,15052948535398028034066),(935,14499546213186741485586),(936,11806163931544514986007),(938,3219733),(939,17047027771),(945,18791727109),(946,3449113),(947,544996034964373574),(948,20805238791),(949,3186971),(950,3219739),(953,233103042428978),(954,231453774987314),(956,762594035635239512289803632644),(958,153933574250518),(959,3285287),(961,2548009),(963,3449129),(964,3481897),(966,3547433),(967,3219755),(969,435579043755315770397467999636953747382290),(971,75263749824809628518121624),(974,3285297),(977,1630365194897940554),(978,3449141),(981,3547445),(982,3514721),(984,3449143),(986,3547447),(987,3383611),(988,3416379),(991,990909029500002452),(993,1085496718316200105),(999,569483248557709473859642834972),(1000,3416411),(1001,229254751731762),(1003,3219781),(1006,968380583385440407),(1008,13909921454016525107263),(1010,3449161),(1011,3481929),(1012,3514697),(1014,3187019),(1015,3219787),(1017,3219805),(1018,3219821),(1020,121510666264775),(1021,3383639),(1022,202867479502889),(1023,141303956062422),(1026,1080992565644075062),(1027,70126220825224439517225110),(1036,235851418828832),(1037,3615931167705336832038),(1040,17181958255),(1041,3449189),(1047,1896075923175522342),(1051,3383659),(1052,3416427),(1053,1121515067961319577),(1054,3481963),(1055,1396163717401862169),(1057,23623073809),(1058,2089303612203088261587729672962052),(1063,1661890392289534026),(1066,3023201),(1073,279256165937184806),(1074,4169428064409286533161),(1079,11806425146921314607145),(1083,20670013481),(1084,1121523314298650777),(1085,1121523315104096440),(1086,8523309097),(1087,16624574878776999966588936),(1092,23891632173),(1099,14832853164),(1101,118761551593629),(1102,1148547113099509926),(1104,118761685704863),(1106,1657386792661884976),(1110,175925820317728),(1111,1044962122311262411),(1112,8043600154838470156311),(1114,66524480462884),(1122,15772180658),(1124,195720318378052),(1126,13355951675504417628234),(1128,1612358492768493606),(1134,1058456975657246874),(1136,8855513644349823500479),(1138,1153061708111470767),(1140,1071985916682657955),(1144,139652607492183),(1146,17047437526),(1150,62126568202281),(1154,195720318345284),(1157,13356478653835827306570),(1161,981897980142665818),(1162,860289795624386711),(1163,102265856147493),(1165,139652339515446),(1169,968380583385489559),(1171,8855473100950074122326),(1250,136904701567177),(1253,1071986469458452675),(1254,66527030820914),(1255,14462598659850004201478),(1256,1582191371073917402547305542893572),(1257,2089281327771555914135819929124868),(1259,69822948122649),(1260,1720444884026351671),(1262,16175177884),(1264,66527366266918),(1265,51509674140279809521464314400583319556),(1266,3383607),(1267,3088695),(1268,4464575970687882510377),(1269,170427993604118),(1270,544997684567154736),(1272,1062978719374139562),(1273,14351864145614343290884),(1274,1612350796187099174),(1275,1582216129875072045039775274549252),(1276,17114800318),(1277,140753663336636),(1281,15772475570),(1282,11437445230550093021225),(1284,3481957),(1288,140203705983135),(1289,3481959),(1290,2941239),(1293,66528037658660),(1295,17114734799),(1296,170428262178854),(1298,17181548747),(1300,1017922930213347477),(1301,1630363545428901930),(1305,1630365194897940522),(1308,1724912746170343449),(1309,136903627808918),(1311,195720318345252),(1312,3383655),(1316,968391031363518614),(1319,1612345298024849487),(1320,1040449725718405270),(1321,20669939717),(1322,20671053829),(1323,3252519),(1325,195719982514212),(1326,13208364209366475857993),(1327,3088753),(1328,66527702114372),(1330,3383679),(1331,3137657),(1332,69827109437502),(1333,17114734827),(1335,12214804485),(1340,8855473085561676562544),(1341,70729171052474814881349786),(1343,1153058408234655928),(1346,170428463505446),(1347,170432825581606),(1348,210015244378174),(1349,2629753),(1350,3449209),(1351,2629943),(1352,990910679573176521),(1353,9371702663458667217003),(1354,3514649),(1356,140203236245679),(1357,3416421),(1358,3416373),(1359,2302073),(1360,2629941),(1362,1153058409979633880),(1363,193520221159449),(1365,8781695141208057897161),(1368,8781695141208057634985),(1369,1612358493171146790),(1370,196819494158374),(1371,196819964190790),(1372,1612358493171146822),(1376,136903627808791),(1378,169328481959956),(1380,23892639749),(1381,140204444623083),(1382,71939794188723605458084010),(1386,10920981438528873594905),(1388,210015244632119),(1390,118211795427478),(1392,968391031161823382),(1395,109416642148224890116423754),(1397,1153041365200363714),(1398,70126220762173494508462216),(1399,819753549076562071),(1403,140204444549336),(1404,96722551828111107021045792),(1405,112162871017627),(1406,129207382008003),(1407,1585329197415997465),(1408,14315015698961427202052),(1409,8781690634857973596329),(1411,20670013476),(1412,1441321209710395437),(1413,169328750338073),(1414,1153061708514156719),(1416,14430027799),(1418,175925551824927),(1420,175926021677081),(1422,140754602647735),(1423,973127259744996222755227697156),(1424,170430141227039),(1425,17114316911),(1428,17113669695),(1430,195720317820963),(1431,202317723697231),(1433,117107921231941),(1434,12617359453),(1439,1603340847549096009),(1440,2292105426830165765949484571869188),(1441,14631485567),(1442,210015244574767),(1443,1657386792527667248),(1444,1657386792662171721),(1447,990912328840585412),(1448,3800470677031586553897),(1450,1058466323251028140),(1453,66524480307220),(1454,140203907711196),(1455,175926021685273),(1456,13758865594),(1458,15839494205),(1459,1071985919098437788),(1460,120410819035284),(1461,14698586314),(1462,572019282264178729),(1465,1657386792662171689),(1466,2089303615831046456181267988873220),(1467,7932955736241568293017),(1469,66523809259540),(1470,1333127614860410888),(1471,169328817545236),(1472,10920981438528873611289),(1474,227055728476210),(1476,172627486793754),(1477,1612349146650828835),(1478,1116992771199557683),(1479,3449191),(1481,33249260510079333622497321),(1482,13208364209366475661353),(1484,1121523864994128056),(1485,12684927138),(1487,66527030820923),(1488,968391031027605652),(1489,169328817659924),(1490,72241988714110318246510746),(1491,1085498367852232874),(1492,195720318345257),(1494,15385557452097843511332),(1495,968391031162069145),(1496,140754602672239),(1499,169328817659940),(1500,196828621234246),(1501,1612350796187099206),(1504,9187446923243293974664),(1505,1603450799047196717),(1509,132507057496213),(1512,140203236221103),(1514,1121517267924459668),(1515,127008023158985),(1516,17181663445),(1518,1612349146651091017),(1519,210015244632123),(1520,463924643528065031),(1521,3481969),(1523,17114734823),(1525,1441214007192395801),(1526,3023169),(1527,15168135351),(1528,140204444573927),(1529,1657386792527724585),(1531,17114800366),(1535,1441178272192061472),(1536,175934544527385),(1538,118488824206697214043758598),(1539,128656686538949),(1540,15705358435),(1541,121510330605755),(1542,12483739699),(1543,103916332523676),(1544,64382716206256697879199880),(1546,140203907522747),(1547,21475319839),(1548,131957302050973),(1549,1040435979809480854),(1550,11585127268431583174682),(1554,14363033691),(1555,196819964190758),(1558,8670987641972017627331),(1559,1058450378654703779),(1560,8670825501939333439642),(1561,140203505017022),(1563,71334740884030589123387548),(1564,14631485652),(1566,128657088454765),(1567,508940846713159721),(1568,13691756731),(1569,8117526766917656715314),(1572,1071985919434211494),(1573,1058450378587521197),(1576,126458199302230),(1577,15436775523),(1579,17181671533),(1580,3456766605433942619773933980811573315894378502),(1583,206724830806106),(1587,117660227166266),(1589,1153058409308414153),(1590,1153058409308397769),(1592,180333329653767),(1595,1153058408100192409),(1596,51176616625322531406110407834294337540),(1597,544994385696800818),(1599,990909029164474520),(1600,1769930048330178578),(1602,1747412050193326098),(1603,1396185707433091094),(1607,1657386792661942313),(1608,15121652085187000624538223610226065412),(1609,990910129817288857),(1611,1441214007326613529),(1613,1878059874593038386),(1614,118761685704857),(1615,118211795673241),(1616,13624737989),(1617,175926021677104),(1619,1153058409375523029),(1620,14647124667723489001476),(1621,990910129816936596),(1622,1053959968133062742),(1624,196819494387719),(1627,69826370822170),(1630,1121513418693992617),(1633,136903627808966),(1634,66524480495647),(1635,13355938164155175510058),(1636,202317723713613),(1637,12101424440460393652249),(1638,279256165601640484),(1639,977399330934841493),(1641,176475643199508),(1643,1153058409308299417),(1644,128657222557782),(1645,1121526613773295805),(1646,1076426838979207248),(1647,136355146301539),(1648,19864559633),(1650,1873523836016967716),(1651,8523224525002509721750),(1652,1477290084553793604),(1653,136903627563161),(1654,66524480421908),(1655,139650191056955),(1656,1121515618521759768),(1657,10403119253),(1659,1243008892129181717),(1660,9408915964910835785879),(1661,14499546182396724600850),(1662,14462639201593573113862),(1664,1080990368634232943),(1667,2629947),(1668,1441214007326761001),(1669,19864559623),(1672,15772082339),(1674,1058466322043101370),(1678,128106796474565),(1679,990910129817329860),(1682,14462634706242028232770),(1683,1144042955796766823),(1684,1657386792661917765),(1685,193520221159455),(1687,1243011640975335442),(1688,342297763620593673),(1689,93700237486280254487330902),(1691,1878059875398467634),(1692,1720444884228071486),(1694,202317723713553),(1695,486442641329258546),(1696,8523364136590219919510),(1699,1441214007326769199),(1700,10183012588691168362517),(1701,6369414459848860486064506487029797),(1702,85772108750997),(1707,990910129817362633),(1708,169328817414163),(1709,9187518980837935972488),(1710,1396146124410445846),(1712,8523364145386782736542),(1715,140203236384958),(1717,188188346729172904513915453444),(1718,27985068067),(1719,1040456322922242199),(1720,8781690634858913095846),(1721,1387235141550932070),(1723,508966135682007081),(1724,963211045192985788600021024774),(1726,508967238280994857),(1728,8560329705973458952358),(1729,13909817926201079382052),(1730,1342104577746755623),(1731,122106156644342787438133278),(1732,544997684701659216),(1736,990912328102273181),(1737,441397847418920982),(1738,69823399079017871704514710),(1742,1153061708111863998),(1745,1333127614860410916),(1747,1153058408234295449),(1748,1751954682080706564),(1749,1153058408100077721),(1750,66524614721561),(1752,17181958207),(1754,8781717661403473027242),(1755,66527702040617),(1756,1585317651738239001),(1757,130305551278274),(1758,1396185707164614694),(1760,66528037658692),(1761,20669939757),(1762,9408807852129016660127),(1764,111232612894837719207133231),(1766,13909353998814208983103),(1768,21475344413),(1772,140753663516892),(1774,66527634800690),(1776,8670992119180412764308),(1777,1071985917353828522),(1778,11437553313092523515929),(1781,129205704016054),(1784,109409527980070),(1785,59380540596265),(1786,1144045709810909342),(1787,118211795869897),(1790,175925887361063),(1792,14462490573459618586658),(1793,9150553436196930125975),(1794,17114800239),(1795,140203705983159),(1797,131954214576300),(1799,972895730032459929),(1800,17114734782),(1801,1657386792662171695),(1804,62129789820969),(1805,1121517267924459716),(1807,124259109716151),(1810,1153058409979240617),(1812,1603450796698271764),(1815,29621892683356498238521369),(1816,130307363242181),(1817,124808261599429),(1821,1040450275608215705),(1822,544997684567154729),(1823,8117526766913092812850),(1826,13135162773048992120900),(1827,66527634685988),(1829,15503646883),(1830,1121514518205620386),(1833,126458199531622),(1837,11806952137353191014462),(1838,1612349146919657510),(1841,102265185853589),(1844,14094393462682865885246),(1848,13222043826),(1849,116560446873659),(1850,139652205330600),(1852,9150666053125849776186),(1853,15495544278082228994074),(1855,94909827262544455701856282),(1856,140204444598462),(1857,13577704450542265024620),(1861,527423211493718783650184741012),(1864,195720653889581),(1865,1445781935498248251),(1871,7896044216645155479575),(1872,139650460352638),(1876,14228455461),(1877,1017932277471527099),(1879,131407344656581),(1880,15238064573655093862462),(1881,8707921672961711890605),(1887,1144046262788341919),(1890,1035932929870848162),(1891,1080963973643755579),(1896,968382784556425378),(1901,9408902456310104449197),(1902,1062978719843958959),(1903,106663500767381),(1906,11806871062664293785660),(1909,614078712491936917093268881560),(1910,117660227461178),(1911,990910679572783257),(1912,139654621479032),(1914,106663500800151),(1918,1720477324451766382),(1919,1396172513293557801),(1921,1035927976698961979),(1924,113811936993429),(1925,19865600017),(1926,96722920826073209880666166),(1930,8634112120938402988100),(1931,9371765736944066945092),(1932,1441221702968533024),(1939,584378731273521082861220241595),(1940,71335294344902343807885467),(1942,1053958872312455278),(1946,1612347497383510054),(1950,4169459615995024244768),(1951,1612349146651091011),(1954,1720491618371362926),(1956,500914421684320078174888386807470143619076),(1957,195719647174733),(1958,1261090910939324436),(1959,1697913690542153753),(1960,99141657449598617896943640),(1961,66527702081572),(1962,1441214006856900640),(1963,21475328017),(1964,1657386792662163497),(1965,117660227125299),(1966,172633728475195),(1972,8117526766913092812855),(1976,77077876491556760940167342),(1979,66524413313044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2108816 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6ba1cbc70903c9 0xcd43c281a5153a 0x31dc21e8957122e 0x25b415c892d072e) (w 0x319a0d7c97712e6 0x6bc2f38709194e 0x794005897112da 0x208430541af801a)) (q (w 0xfcc27988011426 0x25c44b78e9f099e 0x255c21d89730016 0x7940d7868d12d6) (w 0x6bc4b6807712da 0xcd657f896a8573 0xae60f287090571 0xe5e1b48c010349))) (q (q (w 0x25c4370850118cd 0xae4384831b0016 0x6be4b681e5035e 0xf9a0f2c1991781) (w 0x1d1c21a42b985b2 0x2d047a4869f0c9e 0xf4467442d9898a 0x15744b78e1b1986)) (q (w 0x131429d88530fca 0x158c16c43e792da 0x158444c8903119e 0x2f5c77643e787ce) (w 0xf9c4b5842f835e 0x1c9c25443e792da 0x6bc384853b0d22 0x100c66983aa8877)))) (q (q (q (w 0x1b1457e82c7027a 0x5744b880390b0e 0x6bc29f815902be 0x10fc4bd41598a76) (w 0x10f46bb8942887b 0x1bd409e83530806 0x1b1423f853b15fa 0x14f44b880390b0e)) (q (w 0x10ec4bd815907ce 0x1e5a21ec96d035e 0x14ec2ae896f085e 0x2f6421e86e90442) (w 0xf9c29e897112da 0x106421d897b02b2 0x15742a9824682b3 0x42c3a88b7c848f))) (q (q (w 0x20743b287870e5e 0x25ac0208aff102a 0xad4123896f17ae 0x68c4a18159035e) (w 0x8840db43e7925a 0xad448b82ff06a6 0xac4a1800d12ee 0x25d20dbc957035e)) (q (w 0x25ec38483070e4e 0x250c0068977036e 0xbfe4b581af0056 0x31b438481b712f5) (w 0x47a0dbc1af05fe 0x31dc675896f0e12 0x10bc4bd411f836e 0x2b544b58c6d0e12))))) (q (q (q (q (w 0x24b40d7800d12ee 0xcd20dbc78d023e 0x47c49681590a16 0x25bc2b3897a85ff) (w 0x25ac6368bd70e12 0x24b40ac81af15fe 0x20740068977023e 0x56648b8943036e)) (q (w 0x250a093c587024d 0x125a0dbc917036e 0x25dc09382ff08ce 0x6dc40e800d0072) (w 0x47c0d7815912e2 0x341f3897682b3 0x47e08f815912ae 0x47c03b824712dd))) (q (q (w 0x294697411f92da 0x1a4c58f807882b3 0x64400c40798c92 0x64400b40199dea) (w 0x102c09e40178032 0x6be16983f88033 0x2c420dbc757023d 0x58c3d74247881a)) (q (w 0xcd60e9887e85ff 0xa3e2d8828f0b55 0xf9e6fb832b0021 0x2ac2198c3310e05) (w 0x192c11343f98bae 0x10660b7834c844f 0x176472d81fb18f1 0x24d4185822b1dd6)))) (q (q (q (w 0x55408181dd0556 0x22b45108ca3013e 0x1b1c192836b03ea 0xba452988750e5e) (w 0x1da41948c0d06aa 0x2c1c0e4886913ca 0x2d02185c86b153a 0x72c2b885550a7a)) (q (w 0x68c1b683b10b5e 0x25940608b5f182e 0x3d5c185895f1256 0x294c58382e90ed2) (w 0x2a744f287ad0e5e 0x21ac434887310ea 0xc2e1aa8329181a 0x3bac08a80590455))) (q (q (w 0x72465181dd0556 0x100c129875701f2 0x2794397800b160e 0x21a443a830b153a) (w 0xc9419486cb10d6 0x146c4c540598d8e 0x456688829c81f3 0x26da115c50100c5)) (q (w 0xc1c4aa429d9a4e 0xa742ea898b0bae 0x5ca185c9bd1382 0x3332217c7090072) (w 0x2fdc185443b86aa 0x314090430b8c7a 0x26aa090c50f02d6 0x19044d4427784ee)))))) (q (q (q (q (q (w 0x10f601c85571356 0x38144e0430b8616 0x381414e443f887a 0x26f214ec43d087e) (w 0x2662223c43d1c0a 0x262c183895500ee 0x2aac5eb804a8897 0x112c21f404b82d2)) (q (w 0x10f414e804b088e 0x10ba025c63d0616 0x12c57b80690a02 0x24e2025c30b053a) (w 0x23c214ec98515fe 0x10f402589a50072 0xc3c1388e0a8097 0x80418d8aed0d86))) (q (q (w 0x9ba185cd5b07f2 0x2ec599426f863a 0x1eb40868ccb15fe 0x68c2628a950fd2) (w 0x45c26e442f8082 0x80418585150d86 0x12a185c0b307f2 0xc8443d404b9c0a)) (q (w 0x10f654989c087f3 0x12c21e807711e9 0x10f64cc8039137a 0x4221fc1631059) (w 0x111e1a4838b0712 0x184c30b84b108d1 0x114e13686148897 0x38a222dc0c509c9)))) (q (q (q (w 0x2f5454d8a9d0176 0x74c21084910fc6 0x262c49f804107c2 0xf0c1e883e912aa) (w 0x1064cc8cc30456 0x330a115c3c71d41 0x161c2848eab0816 0x47c201843a8843)) (q (w 0x25a416481d30842 0x344e082b5087a 0x58c672446b92aa 0x26dc23bc1e703a6) (w 0x270415a846b08f7 0x26642848955001a 0x266464f89690082 0x2fbc0db40418082))) (q (q (w 0x9bc2f3843d0b0e 0x26ba137c999001a 0x1044d285530456 0x3c9c1e280cc8457) (w 0x884362818b0d52 0x161c28785450552 0x3243548c368553 0x23c2235c4e509c6)) (q (w 0x26943ab811f0552 0x11ec21e822b0082 0x255428789c1056a 0x3413789690456) (w 0x8ae217878a8083 0x344e0826f95aa 0x10449f898b03a6 0x21da020c99912aa))))) (q (q (q (q (w 0x360223dc3550132 0x952180ce1f0602 0x47c26480cd07fe 0x21ec36283010eae) (w 0x175421e85871332 0x33436242558082 0x95600682548603 0x1ab468880c709c9)) (q (w 0x13aa1ffc2d7118a 0x310417783df0176 0xbbe28583ff06a6 0x3bd464b8121127d) (w 0xd3c1b4838b0b1e 0x1bac1258c4b17de 0xb5c46282ef044a 0xfc08f896904d6))) (q (q (w 0x368c10d887703ce 0x74c3c687ab0e5e 0x10421e89c1056a 0x255412a89b71332) (w 0x163c05784e6807f 0x92c4628bef069e 0x138c112836305ae 0x86c23b89688437)) (q (w 0x296c1e88757023e 0x10f415a803f1052 0x26dc4aa81d31382 0x1044cc850b04aa) (w 0xa54122403f801a 0x151437a40418df6 0x6c2c7844a8437 0xa5606284e684ab)))) (q (q (q (w 0xbbe4a5887d12e1 0x8f21ffc4450ddd 0x1e8c21ec5fb0c8a 0x1cfc3ca871b076e) (w 0x26ba1dbc5770e86 0xb3c1db853f17b2 0x21ac41c89991c7e 0x1b2c6e081d5039a)) (q (w 0x15dc23784930e56 0x26f430d83531882 0x14ec1ff86ef0de6 0x270449288bb11e6) (w 0x1d21ffc3291386 0x1f041f285f50942 0x6041a88387046a 0x5841b482af0256))) (q (q (w 0xca40d083ab0762 0x17ea0c0c5770c3a 0x11c432287210246 0x6041db8d2907aa) (w 0xb2416782e505c6 0x15dc30e8329058e 0x10f2091c1cd03aa 0x15a0c0cd2908e2)) (q (w 0x6841ec83b1055e 0x1f640c083b706c2 0x1c8400487950f3e 0x1cac0e681d51b6e) (w 0x21ac41c8a9d0c3a 0x21cc3d6887117c6 0x2e141dc88750e5e 0x37042bb86cb10d2))))))) (q (q (q (q (q (q (w 0xd4c2a286f280af 0x135c17489af1332 0x23cc5c28057014a 0x15dc19489251176) (w 0x1b2c4358a9d10d2 0x20e45f1872f0246 0x21ac438887310ea 0x23cc3658dc10e56)) (q (w 0x15dc30e89251176 0x1c441ff89c31382 0x26f4135899880af 0xa4a02bc71100ae) (w 0x37f41b686450472 0x21d43978a8d055e 0x1c5c59789ce8247 0x1cbc05283b9182e))) (q (q (w 0x21d409187d317c6 0x15dc676886b10e2 0x1b2c0e68dc10c3a 0x270449288bb11e6) (w 0x270c0f1897b06aa 0xf820c0c9bd00ae 0xa4e27284e70b9a 0x2d2415784a50cc5)) (q (w 0x1bbc30d890513da 0x13141e884db083e 0x24fc28188f485cb 0x13a45b4853b01f2) (w 0x2494479829305ca 0x21c43f38be31536 0x1cbc60b88730f5a 0xd5417480bb10ea)))) (q (q (q (w 0x6040d28b610bda 0x1b2c4358a9d160e 0x78c4cc897b1382 0x262c38880571386) (w 0x7ec230838081f3 0x15545eb89b70aea 0x22ec47989af11ea 0x21c450987b9124a)) (q (w 0x17b443a872f182e 0x2c1c1aa81cd03aa 0x270c365886b153a 0x241409389b68527) (w 0xf441ed861b00b2 0x15145b4842d0f7e 0x60405d80f90526 0x2a6c54e8b0705d2))) (q (q (w 0xd544cc86cb10d6 0x25ec4e189c103c6 0x12f4151405780ae 0x3e61ef8e3e80b3) (w 0x32a093c35d047d 0x1ccc27340cb8a8a 0xee41dd418187b6 0x23bc45b89d08527)) (q (w 0xd762bc87d285cb 0x2dd21c0c3ed1569 0x27ac38c83eb0ab6 0xfcc06d89e50ff6) (w 0x23d406583ee81b7 0x266428785010a16 0x266403b803e870f 0x32c186818a8773))))) (q (q (q (q (w 0xe1c01f821311ea 0x3c2a01fc3b91332 0x83c36588710f12 0x34f437c803e8197) (w 0x240c1358709075e 0x1f2c429890910ee 0x1e143c48787153a 0x83c048808f1e16)) (q (w 0x32c49085cf123a 0x32e06589208427 0x1e2410c81dd0671 0x24404686cb10e2) (w 0x86600689210426 0x171430888970ff1 0x186c31e86890dea 0x1a7c69e890306a6))) (q (q (w 0x1f2c42988771eae 0x1e143c48787153a 0x83c04880931e16 0x84c10c891d0b0e) (w 0x24c30e869a8427 0x13d4348804b0122 0x154037805100da 0x13d43fe805300e2)) (q (w 0x154037805100da 0x2474109805300e2 0x138a109c0cb001a 0x6e40ec421987b6) (w 0x214c3c38ce08373 0x247432381d99a7a 0x15410987cf001a 0x1bc029807100a2)))) (q (q (q (w 0x76448e405180da 0x1444928e05001a 0x17409e40518196 0x15654f810a80a7) (w 0x1762a9855d0b2d 0x1b1427e84271c61 0x242427484e50dea 0x33cc47b810b01a6)) (q (w 0x240c16b834b16ee 0x14ec1a9835506d2 0x24344218f57075e 0x17454a87ad0e5e) (w 0x23c366887310ea 0x14447d8091011a 0x1be545849a80db 0x24945f18b230d39))) (q (q (w 0x1b2c1b4837710e2 0x23fc048809300de 0x1ba038c91d00da 0x1b603688ff06ee) (w 0x21d4397818f075d 0x24940388091011e 0x3622036c6cd00da 0x174486406f8c7e)) (q (w 0x23ec03b890880bb 0x174036892100a2 0x7c01789f680a3 0xda4619401f80a2) (w 0x26ac00689ac80bb 0x214223839e80db 0x23140a040718106 0x2361c8834b185e)))))) (q (q (q (q (q (w 0x231a047c2d305a9 0x15744794091842e 0x32e46f800b0127 0x63e2ba8be1099e) (w 0x2782065c5530195 0xd64778033006a 0x231c0ecc07711ad 0x2acc41a878d042e)) (q (w 0x1c24479800d11d6 0x63c46d8033005e 0x68c02a4213806a 0x235a02ac02f0062) (w 0x236c01a821314fe 0xc6c3b4418f831e 0x20d43da8035031e 0x20d43c680911962))) (q (q (w 0x15d4019802f1962 0x1c242ab88f2806b 0x31c428987ea8123 0xbc01888c30346) (w 0x23ac01a88e3138a 0x1e0c17d418f801a 0x71c46588c716fa 0x1b14163818f19d6)) (q (w 0x24446f80390b0e 0xbc018800d11d6 0x24601a88e30066 0x231a0c7c5d70dc9) (w 0x232c164818f066a 0xbc0188ceb0a12 0xd447180910066 0x23ac1158b7c8063)))) (q (q (q (w 0xcc0178501154a 0x238c0488c6b11a6 0x230c0ec88c7006a 0x237a017c8d70062) (w 0x236c018c00b0aa6 0xbc46d8093005e 0xce06588da805f 0x246202850709ed)) (q (w 0x24e36789e70ed1 0x1b2c43887891a15 0x230a0c7c02f11de 0x3bc01941d980aa) (w 0xce01788ef03b2 0x156017805511dd 0x38fc2b3854511bd 0x102c1e1835511b6))) (q (q (w 0xb1c16b813d119e 0x154461831919ce 0x235c01a88e30066 0x230a019c02f11de) (w 0x32c46d8baf00aa 0x231a019c8d70066 0x235a019c033031e 0xbc47781d9193e)) (q (w 0xcc01888f2806b 0x23bc049803511b6 0x96c2f8402f805e 0x1e543e98c1d0666) (w 0x316403a80a9014e 0x321c1c18385094e 0x1ee416889d906fe 0x13ea018c051005e))))) (q (q (q (q (w 0x161c08c4017802e 0x2bbc36240338bb2 0x1b8428285e6806b 0x2e344bc40558dbe) (w 0x254c5a889668127 0x3c32053c9b512f2 0x33bc00682530102 0x1444e940cb823e)) (q (w 0x63e0288b008233 0x1cfa0ecc0510e79 0x14402d421380a2 0x85e028874280b7) (w 0x1d2115c0510e45 0x1d0203ac02f00a2 0x1c92129c02f00a2 0x1d1a12dc02f00a2))) (q (q (w 0x1d2a16ac051005e 0x273a17dc02f00a2 0x27ca186c02f00a2 0xbc38d4333805e) (w 0xbc0288c90866b 0xdfe01787168673 0x221c2c02f0e3d 0xbc3904009805e)) (q (w 0xbc0288cfc870f 0xbc0288c58873f 0x72e01781ca8773 0xeee028802f0cb1) (w 0x21121eac0511ad5 0x1441ac43e580a2 0x1440178d7886b3 0xffe0178c0487d7)))) (q (q (q (w 0x36a2213c02f1951 0x144096442d805e 0xbc133412d805e 0x1445a0426780a2) (w 0x1441f1443d805e 0x11160178c7887c7 0x111e01780511e91 0x187a225c05113c5)) (q (w 0x1b62238c02f00a2 0x70223bc051005e 0x14415041c180a2 0xbc33142a1805e) (w 0x144009448980a2 0x1441f64013805e 0x1443bc43ed805e 0x10d60288434891b))) (q (q (w 0x10ae028802f0855 0xfde028802f07ed 0xb66017805105b1 0x17e028802f00bd) (w 0xdee017805106f5 0x4a601780510251 0x89e0178051044d 0x1e6028802f00f1)) (q (w 0xede028802f076d 0xe02172c05105c9 0x36a1c0c02f00a2 0xbc047405180a2) (w 0x220c35e882e805f 0x36e16a818e811f 0x1bd2249c333031d 0xcd417d4497844a)))))))) (q (q (q (q (q (q (q (w 0x154c00589ac8937 0x2e12250c9a31de2 0x192c70940938126 0x270c1be89b6894b) (w 0x12ae05480e28953 0x1b6a258c19d0879 0xc2405c43938726 0x1e7c15b4309827a)) (q (w 0x2dac4d644b780ea 0x16242e044cd8aae 0x39c65e804c89a3 0x44608889a089b3) (w 0x137637a827b0449 0x13863738eef0d51 0x1bfa275c4ff09ed 0x27e4384800d11c2))) (q (q (w 0x2d2442a81d689df 0x142c4cd8cf112fe 0xe7675f839c89e3 0x63a128c45304a1) (w 0x3d3451d44538fda 0x330a27dcbd50176 0xe4a248c4911a3a 0x8321cec39d0cfa)) (q (w 0x21404184110036 0x2165608c868037 0x23d2160c2c11475 0x8dc02f44118a6a) (w 0x295c0f842378472 0xf3c066423985f6 0x1bfc1ce8702879f 0x2642d9439d91ca)))) (q (q (q (w 0xe7204cc3551296 0x1bea1cecb1d1596 0x9140f382dd011e 0x269c323894b12be) (w 0xb766e881ca811f 0x141e4c780770ffd 0xa844d4861d1659 0x27ac4d383691b3a)) (q (w 0x70441f8b211aba 0xfc40a88230f62 0xe642ae8aff0592 0x1b7c4cd831b12be) (w 0x24d410788a7194e 0x260400689ab1b56 0x7064c785070d1a 0x18f402583971d01))) (q (q (w 0x1cbc40a8b8f17ba 0xe5e4d58aff103a 0x1404031849109f5 0xe5c01f40639b56) (w 0x1d94031899b0aba 0x26ac57f81a3102a 0x7042eb89a7001a 0x36ac49a868d1302)) (q (w 0xfa031c98f0a0e 0x1dc4cd855d0e12 0xe5e72584d88383 0xb0670d82c117a9) (w 0x2c846ae855b003d 0x22247a5877d0216 0x214c41187650f62 0x26ac025861d1692))))) (q (q (q (q (w 0x26a42bb82c90346 0x157401f8bf1001a 0x329c4af899b0732 0x40403185d7072e) (w 0xe660e0868d1302 0x42c248c55f003d 0x3d2c2ad8f550efa 0x207c3e287611d22)) (q (w 0x40445388b100a2 0x266c0d1895f0aea 0x14ec00689ab0582 0xe644d3810100c6) (w 0x1460e0868d1302 0x2c2c211828f0921 0x1f945c78e911e96 0x2c643e488230f4a))) (q (q (w 0xe4c1c68499023e 0xfcc262857506d2 0x2ec462b87488923 0x266c2ae803f0922) (w 0xc6c7128a7f1356 0x2604031853b00a2 0x269c2ba81c10d1a 0x1c246d540518732)) (q (w 0x146028893500c7 0xfc2ae80771335 0x39a028c98f00a2 0x3bbc35640e79c96) (w 0xea449a83530a1e 0x26a415a898f192e 0x1444a5803f16da 0xf0c514811e8383)))) (q (q (q (w 0x386c5ea80851986 0x1f243d8855d1336 0x26a42c3898f0382 0x252c047837716da) (w 0x706028803f05e2 0x18f40428689023d 0x29942ae86fb1336 0xddc3e487c50f62)) (q (w 0xb0c0dc84dc8733 0x1a24125802708ea 0xe641d4835305de 0x263c0e082250c6a) (w 0x26a42c382b50d22 0x252c047837716da 0x23e028803f05e2 0x47c02888fd1295))) (q (q (w 0x23d20dcc03f0576 0x263c028850f024a 0x12c30e8d7c824b 0x2f5c2c789a71352) (w 0x252c47a8bef1c9a 0x706348898f00a2 0x26a4161c04b1c31 0x9bc0e0898085df)) (q (w 0x6e40e98125126a 0x263c4a5808f12be 0x1934186408f80a2 0x1b1c047806c824b) (w 0xdac63b895e80db 0x2641658ccd126a 0x69408f835303a6 0x1b4384898f04d6)))))) (q (q (q (q (q (w 0x26ac028894b056a 0x344d582ef001a 0x317c028c0511296 0x8bc138823080db) (w 0x23340948322811f 0x4a600487d88133 0x1b2a0dcc1cd0646 0x85c3cf41c19b06)) (q (w 0x15141248254845f 0xa52118c54d044a 0x132a12ac59d07a2 0x8942a28c41029a) (w 0x153c4ee414d8a9a 0x9c62a68e3284df 0x25c2177c4071859 0x63a1ccc9351616))) (q (q (w 0x2c028440787ae 0x11d62ae8553007e 0x252220ac3870829 0x11d44ce449188ea) (w 0x13663c7830c8997 0x1376041839114f5 0x1e8a27dcd711d55 0x216441c87ad03ae)) (q (w 0x1014661450790a2 0x2ac0e880988a13 0x34fc4168851107a 0x14462ba87d30ee6) (w 0x2e2c0e8837f1a49 0x7464168851156e 0xc34069877d03b1 0x22b454781f48a27)))) (q (q (q (w 0x146e23486148a2f 0xbfe16482ff1409 0x10fe2ba843f1729 0xf8a290c1410695) (w 0x1f945c781fb0976 0x14f405e810501ae 0x3cc28b87c90f8e 0x7545af80f10aea)) (q (w 0x2654739895b0346 0xca4606806112fa 0x39cc29f80f080c3 0xd54030897d132a) (w 0xca460689310042 0x4d43b6830c8043 0x2f6675810e80c3 0x3ae20680eb09f9))) (q (q (w 0x371400cc01909f9 0x1a0c67c80110b86 0x68421e41058d02 0x2c343398330821f) (w 0xc340718d5c8663 0xf8e3ad85550ab2 0x1fc217cc09f05f1 0x98c7a9440d866a)) (q (w 0x1d43cf426381a2 0x130c29e8aa68977 0x14ae1648ddc8a47 0x5f61d4817d0761) (w 0xeaa297c695044e 0x21a44f2837502a2 0xbda0a8c8750e5e 0x109a29ac1ef06e6))))) (q (q (q (q (w 0x287c0084547913e 0x19722c0c391071e 0xbfc4da45839816 0x177c2e8844112a6) (w 0x19d435a86b1098e 0x17a217fc96706d2 0x1274026801b0452 0x13e428184ff064a)) (q (w 0x26b426789a309fa 0x2b74250401b8016 0x29c0ee809b1dd6 0x15f44b389791036) (w 0x24545f3801b136a 0x9bc38282ff0022 0xe4a00dc9bb06d2 0xf34575409b943e))) (q (q (w 0x6c333825116ce 0x2d84005809b0e0a 0x9cc137854f0b06 0x1c0c112827504da) (w 0x29e18980988037 0x1314217885917e5 0x32c55080fa84a3 0x2bf406284c9181a)) (q (w 0xc7c01c822106a6 0x32e28784e50016 0x3ee2878af703c1 0x32e07d85450195) (w 0x255c2018c0d0875 0x5861b0816081f7 0x88600684170bcd 0x258c135872701f5)))) (q (q (q (w 0xad411081d3060e 0x250436e800d12ca 0x8864ad850f1b56 0x1bbc504823104a9) (w 0x21dc6f5861b0f4e 0x25944ab803b1be6 0x25040e986dd0bb6 0x335c4b085751b56)) (q (w 0x256c287822112b2 0x259416189628077 0x8c4135803a8463 0x250411089590bb6) (w 0x256c2878dab0dba 0x15441e580508077 0x25843238d7d0c36 0x25a44ad850f10f2))) (q (q (w 0x250400689650e12 0x2572110c03b0dae 0xaa4210895f0ace 0x25a44ad82210bce) (w 0xad438481d301f6 0xec006823112ca 0x32c37140fb9282 0x32e07d895b0a1e)) (q (w 0x32c38480771235 0x6fa01dc03b12b6 0x1662065c95b00ee 0x2bbc50140fb87a6) (w 0x140412884f9100a 0xec4958959037e 0x344b280cb1282 0xec4ad83f912b6))))))) (q (q (q (q (q (q (w 0xc845cc42218196 0x6fc065803b0baa 0x102c75584028463 0x13dc64b85871866) (w 0x10bc12887cd100a 0xec49585010736 0x344b281bf0442 0x8c44ac80cb1282)) (q (w 0xb040df422192b6 0x8c64ad82210076 0x35f4371861b0871 0x8c4285818b0642) (w 0x32c4a0803b0a8a 0x344b2864712b6 0x1bdc0f0822112c2 0x154c653895c8317))) (q (q (w 0x256c11080cb0bce 0x25a4384800b12be 0xc820f0c00d0316 0x142c37080cb0076) (w 0x25a4384895b03c2 0x13fc0df403b8316 0x2ad414782388197 0x2ca41d7418b8aea)) (q (w 0x156421e844703c3 0x2bfc291853f0aaa 0x225453589650346 0x21c45f1800b12be) (w 0x21d439788730f5a 0x256401d89670d92 0x6fa110c92b0196 0x88611082318a06)))) (q (q (q (w 0x21d43978db11631 0x1c2c19889570d9a 0x8c4495803b12ce 0x11c421e81e084a3) (w 0x14fc29e85550ab2 0x2f8c3d6872f154e 0x1b4c438887310ea 0x9444b284c50346)) (q (w 0x259c44a82311256 0x258c005895f0076 0x361a0f0c9590442 0x32c0f0422180ea) (w 0xf7c063806a8197 0x2d3a0f0c4e309ca 0x11b2118c8f50a86 0x2e12128c5c1115e))) (q (q (w 0x26c708402f805e 0xadc3ce875e8137 0x28467d40e381c6 0xeac5c4815507fe) (w 0x26bc15d85690752 0x1cbc4348a650f72 0x21ac54e82e910ea 0x9564b882cb06aa)) (q (w 0x156c58484b70751 0xdac0a8853513d2 0x26c5f3895f134e 0x26b4165869104aa) (w 0x279454e835500a2 0x21ac43a872f10d2 0xb54642425592e2 0x9bc0508b8884df))))) (q (q (q (q (w 0x37441d48b19055e 0x9be165835505d2 0x7642b8847f1b11 0x1444d688a70396) (w 0x14340c642739356 0xc6426289810092 0x5741cc898f0ae2 0xe944a58273029e)) (q (w 0x1eb466282b50566 0x2ec12a89ab10e6 0x1b344358a9d05d2 0x1444d682cb06aa) (w 0x25c41b5895f06da 0x15b42b78dcc8093 0x1c1c31e80490762 0x9bc1b4836d073e))) (q (q (w 0x2a743dc872f1356 0x156c435887504aa 0x26b447a86cd198a 0x13b44b8835500a2) (w 0x22b404d895e8093 0x26b436588750e5e 0x40c071414f80a2 0xea46fe8211013e)) (q (w 0xba451081f51612 0x2a744f2872f160e 0x21a443a825502a2 0x257c1b5806d10d6) (w 0xb2c194814f0136 0x182071c9ab06aa 0xa2c0c180a102a6 0x1ee4174832d1712)))) (q (q (q (w 0xb2c3e487c70f4a 0x68c67b406186aa 0x1ee41748b890342 0x1d4c036886b153a) (w 0xeac1d4817f0856 0x299c5ef8a8900c2 0x26b407189af0576 0xd54165832900a2)) (q (w 0x94c25c82a281c7 0x1e4c09a87710456 0x6b40bc80a104fe 0x1ee4453832d1712) (w 0x38c1d48b09160e 0x21ac54e82e902aa 0x21d439783ab0596 0xd5402889ad00da))) (q (q (w 0x14461985e28143 0x1f8438341038d22 0x1cbc1d8856d0ade 0x26bc1b4806d10ea) (w 0x38c19480a10576 0x20242a0413586aa 0x15c423c815d0456 0x1444d68d89114e)) (q (w 0x260420d8398829f 0x18f40a784c50396 0xacc02487071336 0x1eb44538135074a) (w 0x21ac54e82e910e6 0xdb41b7836900da 0xaec4d7836b12be 0xd5407183290142)))))) (q (q (q (q (q (w 0x2c8470040498596 0x16ac0d583e506fe 0x28679f85750b5a 0x72c00f8f4b0ae1) (w 0x2cb416982f681c7 0x53e1ba830c826b 0xf920a9c1cd0e55 0x114c22b415581be)) (q (w 0x5fe164838282f3 0x25c20c1c4d30fa5 0x11ac062418d8092 0x6b610c81e08357) (w 0x66e0cd80d7020d 0x3d620f0c3ed0b55 0x252c369887117c6 0x30cc4d4863d0402))) (q (q (w 0x381c33689ab071a 0x2fba10cc051135a 0xc5c0c884dd0b16 0x30cc34080110432) (w 0x2f4416b838d1c0e 0x153c0a6418d831a 0x21cc1d38818829b 0x64626286c913da)) (q (w 0xef422b87ef06b1 0x17f42f58e5d051a 0x26a432886fb198e 0x26a42be89af0ac2) (w 0x50412689128433 0x30bc066834b0692 0x150469584768457 0x16c0ec880b0a5e)))) (q (q (q (w 0x1eb44388a1317c6 0x1b3443a872f10e6 0x1924110405b898a 0x9840be8bb70c96) (w 0x16c06882b304ca 0x9ac38589ab098a 0x25c44d788a7131e 0x21ac54e89a90092)) (q (w 0x21d4397887117c6 0x16e02889ad0d9a 0x199c38585810e01 0x7820bec9ab01a3) (w 0x33b435e82cd059e 0x1c4c2b8818902ba 0xa0c00789ab098a 0x37440d083690762))) (q (q (w 0x1eb44388a13114e 0x1b3443a872f10e6 0x852007c051135a 0x96c0218dfd055a) (w 0x128c2b5880f0e72 0x109420f819d07e6 0x12fc23e8479154e 0x26bc007805b08fe)) (q (w 0x21c43f387891352 0x21d439788730f5a 0x3e02889ad0d9a 0x15c41d38b231149) (w 0x59202dc9ab098a 0x257c03c8a8508fa 0xe8c1d3838d114a 0x131459a857100b6))))) (q (q (q (q (w 0xd4c1af80d11356 0x1f9c4f287ad001e 0x21c4434887317c6 0x25c44d788a70d9a) (w 0x26a402889ad0092 0x7640c3830c801f 0x244c24c88a70c4e 0x1a3c29a838f0722)) (q (w 0xda41c6895f0592 0x21a44f2804912e2 0xd7c02889ad0d96 0xe9c2b8405b86c2) (w 0x257c29a81cb0d3a 0x5dc04682c705ae 0x14ec383863d03ee 0xd7c1b0805b0dea))) (q (q (w 0x1244b888a706a6 0x21c45f1861b1352 0x21cc3d6886913ca 0x16e02889ad0d96) (w 0x1e61fe84eb131d 0x27c4e6843309e5 0x266c00980a109a6 0xb9c4af853500f2)) (q (w 0x23416382d719da 0x18f433e81f70456 0x284c4358a9d114e 0x21a43fd89e510e2) (w 0x1444d6804912e2 0x1444d686cb0e0e 0x263c11280f88027 0x1244b88c4106c6)))) (q (q (q (w 0x266a03cc051135a 0x257c0ee83e51b8a 0xb2423085ad0b56 0xb1c35e82cd059e) (w 0x18f40fb817700f2 0x26a445380130e0e 0x21d439788711426 0x16c02889ad0d96)) (q (w 0x33b404f8c808027 0x1264164868f061a 0x244c4af82af033a 0x2d7c6e883a90756) (w 0xda41c78391071a 0x2794397805b0026 0x25c4365886910ea 0x5f402889ad0092))) (q (q (w 0x25c44d7800f1302 0x26ba007c9a90092 0xa4c1ec40138e0e 0x88416485750b32) (w 0x10f41868dd10fae 0x1a5c34c8177097a 0x4c31e81f71692 0x2a6c4538c4108de)) (q (w 0x129443a872f10d6 0x3c365887117c6 0x25c44d480d11356 0x26bc02889ad0092) (w 0x2fc5c5837e8027 0xb5c1b08ced12be 0x10f41d9830d058e 0x5dc04684c3097a))))))))) (q (q (q (q (q (q (q (q (w 0x7dc34b86990456 0x284c453863d0cfa 0x1b2c4388be3094a 0x1244b880d11356) (w 0x89202dc051135a 0x23656680798496 0x1b9c04640a18dea 0x157c3a6408d84d6)) (q (w 0x7341fb8009061a 0x1c1a05fc5750b36 0x26a4007801300b6 0x16946c44013935e) (w 0x2a406e8b850396 0x63a02dc6cb10d2 0x169419986970986 0xa4c05f40dd8afe))) (q (q (w 0x3743e98a9b0b32 0x2a1458481ed00b6 0x257c24c82c90d1e 0xe441c68dd11226) (w 0x12940098369071e 0x2a745f189e50e5e 0x21ac438886910ea 0x3c06889ab0d96)) (q (w 0x25c44d788a71352 0x3e02889ad0092 0xef422b81b10819 0x23342fa8bbb13ea) (w 0x130c25e88391426 0x18fc037886b10e2 0xcc2009c57d0d96 0xd840bc405b8e16)))) (q (q (q (w 0x2f8c67688cd0886 0x12f400280a51072 0x4c43588710986 0x1b2c63d863f00de) (w 0x25c4453805b1356 0x1602889ad0092 0x26ac037c38d1c21 0xb3c164801312be)) (q (w 0x1244b888a7000a 0x25c2002c051135a 0x26aa009c04900b6 0x3c00280130c3a) (w 0x310c37a4005935e 0x184c19d8496801f 0x161c33b8a030d12 0x4e30d861d1352))) (q (q (w 0x4340cd8b2f01c5 0x1ab406489350346 0x38fc05d835306c2 0x19dc344822509d2) (w 0x1244b888a70b0e 0x10a443987ad152a 0x21a44f28dc9153a 0x2f8c0c6895f0592)) (q (w 0x2a6c2cc83d110e2 0x1444d686cb10d6 0x134c1eb83b6814b 0x140c286899b1302) (w 0xd8437a8c190e66 0x13a42718e3f06a6 0x10a441c88a7131e 0x1aec2cc83d1153a))))) (q (q (q (q (w 0x26ac365886b1536 0x1244b880cd1352 0x94205fc051135a 0x54408740d18bb2) (w 0xf5c0c880590ae2 0x3444c089ed098a 0x33405f853b0a9a 0x263c02489710d8a)) (q (w 0x21cc3d688a70592 0x16641e88db71296 0x1b2c4358a9b0d76 0x26a402889ad1356) (w 0x2c8402c82fa817f 0x27400483350e9a 0x26a405f858b0b12 0x37242cc8293014a))) (q (q (w 0x229c4c786bb0026 0x21c45f1886b1536 0x26ac365886913ca 0x6344af82c900b6) (w 0x1444d6804912e2 0x36242538488814b 0x32449a819b0396 0x2ec1a983610d5a)) (q (w 0x26b445384e91c7e 0x6344af82c900a2 0x2fe4d489af134e 0x36d42e283410205) (w 0x2fc4e583db0786 0x89400986c51b92 0x52c4d486890602 0x1244b885730aee)))) (q (q (q (w 0x269c0c6895f0592 0x27944388be3135e 0x10a44398a9510d2 0x1b2c4358a9d1536) (w 0x54a05fc051135a 0x2fc5c280a50026 0x26ac365898f10d2 0x6344af82c900b6)) (q (w 0x1244b88005134e 0x164d78051135a 0x4e0d181bd0ae1 0xb4401880030771) (w 0x28c17c40319512 0x15cc28184fa8147 0xee405487d3131e 0x158c02489710202))) (q (q (w 0x266c37d863d1512 0xb243478a650aba 0x279454381dd10d6 0x296002806d10d2) (w 0xfa425f84590ae1 0x2fe5eb84fd1302 0x29449a81a3131e 0x2c2416a80d3031e)) (q (w 0x229c164817f0d1e 0x21c43f3886b153a 0x158c43987ad13ca 0x2a2443a872f1ba2) (w 0x21a4532855d1336 0x812052c00500da 0x306c08e83090282 0x102c6ca835b062e)))))) (q (q (q (q (q (w 0x3bc16b8c9d09fa 0x2fc6b78bee81a3 0xd7c215818f131e 0x24d40d18b5f075e) (w 0x266c052895f01a2 0x229c6e8855d0df6 0x21c43f3804912e2 0x21d439788730f5a)) (q (w 0x1b44348a650ac6 0x350418b40a5800a 0x162c2c4831101ea 0x2fe16b8bef1406) (w 0xd843be8d5901c9 0x12405f897081bb 0x14052824506d2 0x29600286f711ea))) (q (q (w 0x22244688d850431 0x2a6c02486f71352 0x21c4509886b1072 0x2d142b0830d0f1e) (w 0x1b44348a650ac6 0x38e05289a7000a 0x180c1bf83b5156d 0x98c0ea82cf0df2)) (q (w 0x380a072c5751786 0x8e418b830f041e 0xda4122837705ae 0x15842b1804912e2) (w 0x1405289a7168a 0x1b44348a6500a2 0x2a41dc40f983ba 0x3d3c164868f05e6)))) (q (q (q (w 0x16a41dd8f4b03e2 0x3e46e886fb031e 0x2a7454d88a701ca 0x27944388a1310d6) (w 0xc3416a88750e5e 0x2d142b082fb14ae 0x1b44348a650ac6 0x26b405289a70aea)) (q (w 0x157437b88f500a2 0x1d3c6b640e5800a 0x15740728003000e 0x2d142b0830d10d6) (w 0x1b44348a650ac6 0xe05289a7000a 0x1e1f282cf0305 0xefc1bf88c50139))) (q (q (w 0x29244c740e5914e 0xe041d9898101ea 0x3945c282cf06fe 0x158418688711426) (w 0x25c416b83e901c6 0x2784003899b0092 0x2944d38b450aea 0x229c4358a650ac6)) (q (w 0x27940018a8712be 0x1444d6806d10d2 0x163c2264007800a 0x1d145e1824081cb) (w 0x39400382cd039a 0x2acc31e89ab0c5a 0x38c2f6800306fa 0x2d14186878f0aea))))) (q (q (q (q (w 0x158c05289a70ac2 0x2a6c54e8a1314ca 0x1b4435887110d2 0x26b40248971000a) (w 0x56c21a400380a2 0x74c6db8b7b05ce 0x1e3228e12800b 0x1392024c2bd04f5)) (q (w 0x8940d640518356 0xd8c125804880db 0x38e2ab8088814b 0xba40d181a10185) (w 0x155c4bd83550212 0x135c3cd83850eb2 0x21ac54e842709aa 0xac207cc8750e5e))) (q (q (w 0x21a407c8b850aea 0x326c2aa837a81f3 0x2e244de8c170262 0x25ec01e896906aa) (w 0x3e407184030aae 0x7540e681d301b2 0x21ac3dc80230d22 0x8e36688750e5e)) (q (w 0x188c22886610be5 0x20e442382130aaa 0x14b206cc57710d6 0x114424940e38ada) (w 0xfc4e140f988aa 0x22b46838b888207 0x47c4bc410f86d6 0x3d541af80da8297)))) (q (q (q (w 0x23d20a9c43d0762 0x1c2458e415b8a3a 0x4bc3ba8e7a82bb 0x155c001412f8596) (w 0x5de2ab803e82cb 0x5f61e381798006 0x5740bc417f82ba 0x5961e3816482bb)) (q (w 0x280a0bcc70902f9 0x132407a417d85ae 0xe5a0c1c2d7118a 0x143c22d402b8056) (w 0x63601c815c830f 0x5740c685450229 0x7dc6fa411582fe 0x5fe280860882bb))) (q (q (w 0x5741c8800d1d7d 0x6361808587022a 0xa7c15f86330c29 0x1ab419b86148337) (w 0x6546f080c70d52 0x2374112819b0022 0xc040668115030a 0x1c24135418d831a)) (q (w 0x386a0c6c18d032b 0x9ac62086eb090a 0xc040c6860f069e 0x1e945d1419b819a) (w 0x39a427488830176 0x3104375803f090a 0xec006826b032a 0xd4c1808587022a))))))) (q (q (q (q (q (q (w 0x634307834f0336 0x6361b480cd0602 0x66e1c8838f0d4d 0x127c0d5c19511e9) (w 0x18641e48cc28363 0xd040d8839b02ba 0x4540c688c50b1a 0x142c6f1418d8992)) (q (w 0x146a0d8c4e509d2 0x654354854d030a 0x2bc03e815d0362 0x64c46284c9028e) (w 0x4540c68343068a 0x1ac3618c4a82bb 0x6c42478b6702ba 0x121c30a418582ba))) (q (q (w 0x6c40c2818d892a 0x1aa46208acc830b 0x6360ae848f031a 0x143c3998cf30831) (w 0x33430c83c509c6 0x6340c2815d0d86 0x23140578350831b 0x5744748185031a)) (q (w 0x6361258b54830b 0x61419f86050de9 0x61412582250d8a 0x1e603c81848327) (w 0x183c2808e810821 0x1e40c981850d8a 0x65c353419582ba 0x183c12681a7096a)))) (q (q (q (w 0x138c719848b0326 0x104c2728edf018e 0x92c0ca81ad0582 0x1e44628187030a) (w 0x23a43628587022a 0x234208407982ba 0xd1c19d815d1d02 0x2840c2860700f2)) (q (w 0x61403c833b02ba 0x117444d806a811b 0x12b20c3c6111396 0xf0c6614193892a) (w 0x1ac0d3c89b032b 0x23428081870326 0x92c03c86c3019a 0x123c0224079830a))) (q (q (w 0x336c1a686a900ca 0x140403c815d0c02 0x27c41e48016808b 0xd3436180cd1d66) (w 0xd8c00bc24b0692 0x2360ae8501008a 0x1b0c06683c51d65 0x163422e8f28830b)) (q (w 0x386a0c3c0af118a 0x23403583dd044a 0x3345d283008327 0x5fc0c38193035b) (w 0x1e40ae808d00d6 0x69a022c0450992 0x1f40d6408d8a02 0x5742648045011a))))) (q (q (q (q (w 0x894272404580f2 0x12cc353407d80ca 0x136c0b683cf032e 0x231419d8edd0dea) (w 0x1f428780fd0c2e 0x57403c81ad0b1a 0x13a203ec045022a 0x1f41e2860d091e)) (q (w 0x1f60ae8079035a 0x1f40b781710de9 0x1bac618822480fb 0x3f6135846b011b) (w 0x3f20b6c18d13e1 0x6b403e87330a1e 0x1aa07ec15d00f2 0x9aa0b8c3dd030a))) (q (q (w 0x3f40b884e9011a 0x1e40d688c500fa 0x18cc1a6407d82ba 0x1e40ae807d0c02) (w 0x2360fb88f480fb 0x1f40228d910272 0x3f635480790bfe 0xd1c07e848f0d51)) (q (w 0x3f60ae807d118a 0x3f40b680450355 0x1e40a0808c81fb 0x3f403e8045028e) (w 0x19f40cd40458992 0x1e65fb87090e06 0x40a022c04502c9 0x116363804500f2)))) (q (q (q (w 0x1e618082091ae1 0x17a03ec3c71871 0x2c246e88de5050e 0x24cc519817b06ee) (w 0xb24529899f1342 0x20e43d280030aa6 0x36f4443872f1102 0x10444187b10592)) (q (w 0x114006804b0072 0x45401d8709007e 0x139c0ca83e08083 0x236280805f82fe) (w 0xa034c06902ed 0x1a602280690072 0x361207ec2c90889 0x2541c381398f2a))) (q (q (w 0x3a446138b8b09ae 0x2e3c3ba88391936 0x1a5c42988511046 0x12c4ca8149187a) (w 0xf1c0018c090652 0x26440228993113e 0x45401d82c900d2 0x28fc0dc890a812b)) (q (w 0x74454d8839120a 0xb2428884d509ae 0x265461e8095082e 0x45401d800d0096) (w 0x227c1e3800309da 0x1a44c880451326 0x12c796809580ee 0x1520aec0e9008a)))))) (q (q (q (q (q (w 0x4540ae832102f2 0x1e8a0aec09500d2 0x20e45d685990372 0x135426b81d11536) (w 0x253c30e82c90a22 0x26c20b2c43f1122 0x105c0748165058a 0x2bdc53f85e70642)) (q (w 0x13b408a803b0e12 0x1a40ae85011812 0x12c04a80390006 0xe40018177008a) (w 0x2d0c04ac00d008a 0x132a0aec0450072 0x1a320b2c069012a 0x14420b6c1030e12))) (q (q (w 0xe400184cf0592 0xe844a48749129e 0x59404a81150076 0x44402280691812) (w 0x5c6022804b012a 0x133c1648b930375 0x5c401c80030d42 0x302408a80950076)) (q (w 0x114025816500d2 0x5740b6898482e3 0x1b1c30e899f0e2a 0x5940348c09012a) (w 0x5c401c80030096 0x11408a803b0592 0x9da0aec0950222 0x154c0014165812a)))) (q (q (q (w 0x8f20b6c0450072 0x20ec020417989b2 0x10604a850b0d1a 0x1dd441c852715cd) (w 0x25fc5a4885310a2 0x5b44cf82c90082 0x45404a803b02ca 0xc02580691812)) (q (w 0x57402281710072 0x25403e4041801a 0x1c2429c40418082 0x1c142774045801a) (w 0xbc4034c04113f2 0x140456582ec80fb 0xd4c38481a4812b 0x2b2c04a89a110ca))) (q (q (w 0x83c020811f00fa 0x25603b8094822b 0x43c3e485250ee9 0x6941a980f10756) (w 0xb4449981a30e12 0xdac4bf800b0006 0x18c4d08041023e 0x25408a894918a2)) (q (w 0x18e03e8acb00fa 0x3a4c0208d09023d 0x2534020811f1e06 0x35ca03ec00d1366) (w 0x25602087c90f4a 0x2fac57c81e5126d 0x2534020811f06aa 0x13c4d9807d012a))))) (q (q (q (q (w 0x36c4170404f801a 0x33ac3848041023e 0x256020830280fb 0x186c0e78bed00f9) (w 0x1c24116804b012a 0x114005804f001a 0x3c602081b680fb 0x4562fa82370be5)) (q (w 0xa0aec1a10961 0x213c5a441658016 0x25fc4cf89a109e2 0x1dc14c416d8096) (w 0x5600a898682e3 0x25244cf83071341 0x11ec4d0417b92fe 0x10408f89331292))) (q (q (w 0x3c20bfc475001a 0x5fe0bf8c770e12 0x5dc001854507dd 0x5b20bbc17f197a) (w 0x3423a839d195a 0x1b84005802b197a 0x5b6384817f0636 0x2045a1417782ee)) (q (w 0x5fc0bb816d007e 0x5b600681110082 0x5de18d85d7100d 0x30920bfc7a50c41) (w 0xae4078418582da 0x614001800b0072 0x1c9c2a9817a8073 0x3c400580030e12)))) (q (q (q (w 0x5b428a80b3001a 0x11d40bd41858072 0x343848727072a 0xa9c68a88f482f7) (w 0x5dc18a84b3081e 0x2cc18580e7022e 0x5ec07885d70402 0x340208185063a)) (q (w 0x30e201cc16d0072 0xe60b680390052 0x1c24116804b1e59 0x25f4282821d1cea) (w 0xe40068041132a 0x3c406780388167 0x2cc067c03900ee 0x1f402289948167))) (q (q (w 0x105c2d18039001a 0x10408f87570166 0xe42d18170808b 0x8b416f407d808a) (w 0x2c0068041012a 0x1f603e870900fa 0x11403e80770071 0xe40828bf6808b)) (q (w 0x1f44eb803e80fb 0xc144ca802b12a2 0x34020811f1366 0x5fc3e4402b808a) (w 0xd5467580bd1dca 0xac06789910596 0xe4020811f008a 0x1dc4e282988057)))))))) (q (q (q (q (q (w 0xe6020811f0eae 0x11601c86f702d1 0x26441aa8865128d 0x10408f800d14f2) (w 0x31ac03ec02b0076 0x2ce02280390e12 0x111205ec7090071 0x2a743e981fb09ae)) (q (w 0x1a3c28b87af0342 0x33e2ba835506d6 0x2adc19786490671 0x1e8450987b7170a) (w 0x2ec0d482e90f4e 0x10041fe8c110242 0x33c0698ae107d2 0xd5443288910aea))) (q (q (w 0xdac0058003181a 0x4046538041023e 0x5ac13e800d01d2 0x29fc19083e70106) (w 0x141401c8045017a 0xe6015803b0166 0x3a401c8c3f1299 0xdac05e8a7f0642)) (q (w 0x47c02280b30a12 0xac606803b001a 0xdac47e40398082 0xac01d8041023e) (w 0x68c05d80f2808b 0x114041c305011a 0xec0068041023e 0x47a022c0390056)))) (q (q (q (w 0xec00680410106 0x17a041c0390056 0x3a0a02fc5010072 0x1c9c025894f0c3a) (w 0x279404281030e12 0x1b1c3d387a117c6 0xec0068041023e 0x17a042c0390056)) (q (w 0x13c04282e90176 0xd54022808300ee 0x1040158c0d023e 0x18c3ab40458072) (w 0x11401c84ed0b46 0x10408f802b0076 0x1c240b9404580ee 0x2c022800d0082))) (q (q (w 0x1845ef404f97e2 0x155c51c856100bf 0x71c07f893106aa 0x114027803f0806) (w 0x10408f802b0076 0xfc02780f0807f 0xa6201fc0451322 0x13e022803f0b46)) (q (w 0x82030c7091b4d 0xc01c800d0d8e 0x11401f85a30052 0x184020802b023e) (w 0x67c1904021809e 0x1c2401080550bce 0xe4015800d009e 0xb7a010c03f0b46))))) (q (q (q (q (w 0x10438480950e4e 0x1f4078800b001a 0xd4c43284908053 0xa43848069034a) (w 0x2c006802104ee 0xec2d18041023e 0x3a4c68440298056 0x2c13b8f03129a)) (q (w 0x84020811f0056 0x1a82014c029001a 0x1c24393804b08ea 0x3c4014800d0042) (w 0x104040898c8053 0xa437b88f508ea 0x28e402f40398042 0x158401c893316be))) (q (q (w 0xdac01084750aae 0xec020811f06aa 0x36ac4c640398056 0xfe01080290e12) (w 0x1c2434681f912fd 0x68c3e6810f0f5a 0xa4499898d16be 0xc1aa803b06d6)) (q (w 0xe4081800b04ee 0x10408f802b0d8e 0xfc23a800d0042 0x1b1c01c810308ea) (w 0x3612c8b488017 0x86005869100ad 0x3c5a014c00b00ad 0x29440a089b71d16)))) (q (q (q (w 0xbc43ee83e10172 0x2e841e8854f0a9a 0x39c449f8cab029a 0x13da015c93f1742) (w 0x140c01580cd0786 0x40a015c93f1742 0x188c2fd40398d96 0x135c21380f90426)) (q (w 0x26f411a85770fa6 0xc11280a50092 0xd4c1b0821b0dea 0xba44ee89550392) (w 0x3245bd82eb005a 0x20e46e1802b0176 0xb2401c886b153a 0x270449f81031176))) (w 0x218042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1785946),(2,960734562238186446243202670596),(3,1657386792527945775),(4,1842008533760098308),(5,249),(6,4169459615997574586404),(7,8707854111820072558642),(8,13825851550),(9,106395803271093147042111513),(10,1080992566852034632),(11,4787230563570185563709720277393564),(12,1040449723704959126),(13,633902378285785682938703618168),(14,77077839584549566758142111),(15,23576857594774246886965257),(16,76774722604850181124317208),(17,628948502249957666242842476581),(18,1612350795918270511),(19,1062978720179380399),(20,17047617662),(22,20669816852),(23,124836238031402835561078788),(24,567654464948785534242700933539043861577752),(25,1058472919515340958),(26,1017913581948305559),(27,1396232444931719190),(28,25235013758),(30,76775940216086230847529086),(33,145138219417609),(35,145140367032329),(38,13423018121),(40,71032509442646526267768985),(41,589330490434385281800417427618),(44,66528037658703),(45,17114734779),(46,140203505016895),(53,13691617436),(54,972894630990676130),(55,140203907309751),(56,9371792768990681841823),(58,222656339492894),(60,4827785482279489157037890234286242),(61,89620667891861),(63,9150625510285588496534),(68,9372031483960523825278),(69,1148520721666203814),(71,8560118007651766681736),(72,127008023060633),(73,124830741298040616528920658),(75,229252201406500),(76,60149858988980046939411155861759369262),(77,17114734775),(78,13020446739),(80,71939794188736249976029371),(81,1396149973036474387),(83,7342512083615728386158587959353390),(85,1914091971288031279),(86,131951596797985),(87,106663500800149),(88,106664641708181),(90,106664641708183),(91,7527172410313954246838),(95,1040449724174786743),(97,1243008891927830546),(98,959373384130699413),(99,959373384130732181),(101,1148537216286769206),(102,13020651699),(104,1040449723973427353),(108,539069911627928831257935589013792607141892),(109,23576857594774246886965252),(110,762655699263944317619381968921),(113,12765556771658043498522),(114,1071986469458370723),(117,8781690628811062239415),(118,94904624722236330264117283),(122,968380584794800279),(124,264946674236677399775751061508),(125,1603340847549063235),(126,762591013689674892938668294148),(127,1441268439192158267),(129,17046683768),(132,96725281694003295951323168),(136,16107880560),(137,990909029164458135),(138,60149798141751235799932432834730622980),(140,255039224581488759049782706180),(145,13909353997162793885743),(146,14462819373070820950046),(147,6369414459848749760555820544925722),(148,1463706165060976644),(150,225328059175747842285173432324),(151,29622040257309088250552351),(154,13135477955743474704419),(155,139651399245896),(156,1819486138248028199),(158,13020618931),(160,873801142920011931),(161,140203504623791),(163,986394983572717723),(164,131955624050769),(165,12483231802),(167,1765453939111026734),(168,1697890048558907423),(169,6490650871194270666905294077132804),(170,2089303612203420357026451801956356),(171,175926021586973),(172,1243039129101631509),(173,17047404635),(174,4169315483214024024068),(176,15827720764002645786644),(177,15385557452098179096617),(178,2089050),(186,636372817165024375201051394201),(188,23576193511987594215571486),(190,129208119943351),(192,7969952817077162311832),(193,1058464122482909335),(197,886396200846194710691126198302),(199,1747438439814627332),(200,4464621031975406870589),(214,8818602119810977849498),(215,1878059873988960291),(217,15386196902770717016099),(218,130869835760325128897200163),(223,14362787894),(224,7969952773090186772516),(235,12987016784682230030361),(236,1769956437951479812),(237,11544076450),(241,139650460008499),(245,1612350795918204963),(248,10846928735012546469922),(249,10847144907794660253730),(250,170428262178838),(251,140203773485214),(253,1878057675569782834),(254,7822320273706361667692),(257,1080992567657488495),(261,1035952722691031239),(262,1035927981531652258),(265,1783467236833591300),(267,1823999633479925764),(271,1860103206819610706),(272,38084041293694983679098910),(273,1612347497383387183),(274,14832804012),(275,1765473183786131486),(279,1373639670742876164),(280,9371909876876188352684),(285,9408915967108852539586),(287,6369414459848786694579663816376346),(289,9408686257138100986029),(291,127008023109655),(295,11806952137355204690022),(297,220457316237342),(299,8781690619463602692265),(301,224855362748446),(302,1657500592316456997),(303,11216124833512066236456),(304,1657386792661942317),(305,1441218408124760109),(307,945824577541351404649922805790),(308,1720444883556589615),(309,140753260683451),(312,1022438625743798469),(327,1612345298024710191),(328,1396176911071592495),(330,7969952814328316182681),(331,574473698252265855907775398024),(333,17047388251),(334,106394106103117359386280028),(336,30830818340829445126111262),(347,11216124826914795126824),(351,846779546229661850),(362,213860246470686),(364,7464241205068825641104891594375172),(365,1058448729051619482),(366,792315780285699277619189760004),(370,614054530138126393590352691218),(375,8670987646370668118211),(378,130857387475107),(381,217708537167902),(384,15168192699),(387,62129588215849),(390,215509513912350),(393,13355929156956256428111),(401,178125917454405),(405,118210990170265),(409,1751936541212688388),(414,574473698252265855907640967205),(427,1053944579600760895),(430,229253677867058),(445,427412432859333708665878816354712972050436),(446,66527836299302),(447,1769950939722170372),(450,1805979736741134340),(451,1823994135250616324),(457,140201558532279),(475,4036588706510639401915147547395314026906009604),(476,51509836397080758508651464891606171666),(480,126034132625999394608021571),(487,909835989534859443),(490,22972210294088489320546308),(492,1459208065542299714),(497,970638685908453030504970780690),(501,14352963048115160891414),(507,118790096345330748506652676),(509,12027664488512367419458),(513,139650460467263),(515,14315002201907514277892),(522,252559716987521837669936152580),(531,1787979085415464964),(532,195733740199981),(533,213862461087774),(534,213861655527428),(535,15828265744090731454489),(536,8523413693780588945577),(538,1747458785141817348),(539,72846562344929316084162736),(542,34155032438489284604035076),(546,6247145584145816822034961893834756),(548,995412629060624578),(549,6287802019077125185725624316477444),(560,108210667280679874568093743),(569,7343049350197241128486661276581930),(572,193521361985568),(576,126034501605920164077453380),(577,117661972283475),(580,38085258972482823352860702),(582,93090092240629823277563908),(589,23576488659887275137712132),(592,16644751480),(594,1657386792527913007),(596,9372063008604333916198),(597,10256777060182210576407),(605,167680758104094),(608,1477242805352472646),(612,15772115107),(614,1117009819133272184),(616,1040442578087477443),(624,9482693936205509861529),(634,579387977797812130688010534940),(643,111527576319064988715655193),(649,5679448570491189498322496782540804),(656,58639912860837070832418975),(657,1585329197348921369),(661,66527634800695),(666,1396172513025081391),(675,1788045606406217762),(713,169332106354748),(720,23891640325),(733,66527702081604),(757,1612358492768493638),(769,66527030706212),(791,8892402629444485013660),(792,8892402629447102455981),(820,132507192090782),(834,1144042963649331311),(835,112161730027669),(836,1071985919098577069),(839,170428463505430),(853,8781708649255677542556),(886,14363033727),(894,128653061865505),(910,195720653922372),(915,140754603040999),(917,66527702040612),(919,3547457),(920,8523364143188296319128),(923,3252489),(925,140201558532283),(930,124825206662251983023669283),(938,3219733),(939,17047027771),(945,18791727109),(947,544996034964373574),(949,3186971),(953,233103042428978),(958,153933574250518),(959,3285287),(963,3449129),(964,3481897),(967,3219755),(981,3547445),(982,3514721),(984,3449143),(987,3383611),(988,3416379),(993,1085496718316200105),(999,569483248557709473859642834972),(1000,3416411),(1001,229254751731762),(1006,968380583385440407),(1011,3481929),(1015,3219787),(1017,3219805),(1018,3219821),(1026,1080992565644075062),(1037,3615931167705336832038),(1051,3383659),(1052,3416427),(1054,3481963),(1073,279256165937184806),(1079,11806425146921314607145),(1083,20670013481),(1092,23891632173),(1101,118761551593629),(1102,1148547113099509926),(1104,118761685704863),(1110,175925820317728),(1114,66524480462884),(1122,15772180658),(1124,195720318378052),(1126,13355951675504417628234),(1140,1071985916682657955),(1154,195720318345284),(1163,102265856147493),(1169,968380583385489559),(1171,8855473100950074122326),(1254,66527030820914),(1262,16175177884),(1264,66527366266918),(1266,3383607),(1269,170427993604118),(1270,544997684567154736),(1277,140753663336636),(1281,15772475570),(1284,3481957),(1288,140203705983135),(1289,3481959),(1290,2941239),(1293,66528037658660),(1296,170428262178854),(1298,17181548747),(1301,1630363545428901930),(1305,1630365194897940522),(1312,3383655),(1319,1612345298024849487),(1320,1040449725718405270),(1322,20671053829),(1326,13208364209366475857993),(1327,3088753),(1328,66527702114372),(1330,3383679),(1331,3137657),(1332,69827109437502),(1333,17114734827),(1335,12214804485),(1341,70729171052474814881349786),(1346,170428463505446),(1348,210015244378174),(1352,990910679573176521),(1354,3514649),(1356,140203236245679),(1357,3416421),(1358,3416373),(1363,193520221159449),(1371,196819964190790),(1372,1612358493171146822),(1378,169328481959956),(1380,23892639749),(1388,210015244632119),(1390,118211795427478),(1405,112162871017627),(1407,1585329197415997465),(1409,8781690634857973596329),(1411,20670013476),(1413,169328750338073),(1418,175925551824927),(1420,175926021677081),(1431,202317723697231),(1439,1603340847549096009),(1442,210015244574767),(1443,1657386792527667248),(1444,1657386792662171721),(1453,66524480307220),(1454,140203907711196),(1455,175926021685273),(1456,13758865594),(1458,15839494205),(1459,1071985919098437788),(1465,1657386792662171689),(1469,66523809259540),(1471,169328817545236),(1472,10920981438528873611289),(1474,227055728476210),(1476,172627486793754),(1479,3449191),(1485,12684927138),(1487,66527030820923),(1488,968391031027605652),(1491,1085498367852232874),(1492,195720318345257),(1494,15385557452097843511332),(1499,169328817659940),(1500,196828621234246),(1505,1603450799047196717),(1509,132507057496213),(1515,127008023158985),(1521,3481969),(1523,17114734823),(1527,15168135351),(1535,1441178272192061472),(1539,128656686538949),(1540,15705358435),(1542,12483739699),(1543,103916332523676),(1546,140203907522747),(1547,21475319839),(1555,196819964190758),(1561,140203505017022),(1566,128657088454765),(1568,13691756731),(1572,1071985919434211494),(1576,126458199302230),(1577,15436775523),(1587,117660227166266),(1599,990909029164474520),(1607,1657386792661942313),(1609,990910129817288857),(1613,1878059874593038386),(1615,118211795673241),(1616,13624737989),(1617,175926021677104),(1621,990910129816936596),(1622,1053959968133062742),(1627,69826370822170),(1635,13355938164155175510058),(1636,202317723713613),(1639,977399330934841493),(1644,128657222557782),(1646,1076426838979207248),(1647,136355146301539),(1651,8523224525002509721750),(1657,10403119253),(1660,9408915964910835785879),(1664,1080990368634232943),(1672,15772082339),(1679,990910129817329860),(1684,1657386792661917765),(1688,342297763620593673),(1689,93700237486280254487330902),(1691,1878059875398467634),(1692,1720444884228071486),(1699,1441214007326769199),(1700,10183012588691168362517),(1701,6369414459848860486064506487029797),(1702,85772108750997),(1707,990910129817362633),(1708,169328817414163),(1712,8523364145386782736542),(1715,140203236384958),(1718,27985068067),(1720,8781690634858913095846),(1737,441397847418920982),(1745,1333127614860410916),(1750,66524614721561),(1756,1585317651738239001),(1757,130305551278274),(1758,1396185707164614694),(1760,66528037658692),(1761,20669939757),(1764,111232612894837719207133231),(1768,21475344413),(1772,140753663516892),(1774,66527634800690),(1781,129205704016054),(1784,109409527980070),(1787,118211795869897),(1790,175925887361063),(1795,140203705983159),(1799,972895730032459929),(1815,29621892683356498238521369),(1817,124808261599429),(1821,1040450275608215705),(1822,544997684567154729),(1823,8117526766913092812850),(1826,13135162773048992120900),(1827,66527634685988),(1833,126458199531622),(1841,102265185853589),(1850,139652205330600),(1852,9150666053125849776186),(1855,94909827262544455701856282),(1864,195720653889581),(1872,139650460352638),(1876,14228455461),(1877,1017932277471527099),(1879,131407344656581),(1880,15238064573655093862462),(1890,1035932929870848162),(1891,1080963973643755579),(1896,968382784556425378),(1901,9408902456310104449197),(1910,117660227461178),(1918,1720477324451766382),(1919,1396172513293557801),(1921,1035927976698961979),(1924,113811936993429),(1930,8634112120938402988100),(1932,1441221702968533024),(1946,1612347497383510054),(1950,4169459615995024244768),(1954,1720491618371362926),(1959,1697913690542153753),(1960,99141657449598617896943640),(1962,1441214006856900640),(1965,117660227125299),(1966,172633728475195),(1972,8117526766913092812855),(1976,77077876491556760940167342),(1979,66524413313044)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2108816 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc0108c9f12d1 0x197c12d884c8043 0xee06685208057 0x163c2c681410359) (w 0x14f47a783e2807f 0x135c213837f0426 0x7340ea87d303f6 0x166c43489e50592)) (q (w 0x1b2c4358a9b0aea 0x13a427f8dba8083 0x68c222404589ca 0x109c3cd81090342) (w 0x135c16488b5039a 0x12e4f089728093 0x26d2027c00b0bc5 0x2c49e40558016))) (q (q (w 0x17e005899680af 0x1462030c00b1345 0x2c4c440638016 0x1de00589be80d3) (w 0xc9203ec00b12cd 0x2c4dd40818016 0x21600587108107 0x254a046c00b116d)) (q (w 0x2c19340958016 0x2ce0058e78814b 0xf205cc00b1cfd 0x2c66f403d8016) (w 0x33e00582e4817b 0x24a03fc00b00fd 0x2c26640938016 0x3a600584a081cf)))) (q (q (q (w 0x6a078c00b0951 0x2c011401b8016 0x162407a83168017 0x8e361858b040e) (w 0xa00cc01919cd 0x3bc00c40f38a62 0xf6535803c8033 0x232082c54d1aad)) (q (w 0xc6400c410f94de 0x45e2c48d708033 0x17a08fc58d05dd 0x3840aa41218da2) (w 0x12e025814a81c3 0xfda0a0c1fd00bd 0x4246414d8b42 0x55622f80028003))) (q (q (w 0xa0b4c4670005 0x1524001416b88ca 0x5c62a2800282db 0xa0a2c1450005) (w 0x4ec001413f827e 0x5ce2a580028277 0xa0a3c1470005 0x14dc00141778a66)) (q (w 0x5ee28e84688007 0x20bfc51d08d9 0x133c40d4001859a 0x18403e814b017a) (w 0x61e0ae8570830b 0x15642aa853f003d 0x107c6948d310ae2 0xabc1308c8f0846))))) (q (q (q (q (w 0x10f20c6c4c50d3a 0x15c423c81938a7e 0x68c6948f50832b 0xbec39b819502ba) (w 0xabc0c683f10ab2 0x131464786970d3a 0x15f43298a5c82bb 0x131428f8570831b)) (q (w 0x37dc1c98706832f 0x67e21a8b468337 0x310403686350141 0x41427f84c90e76) (w 0x7ac12d41a59bee 0xfec3ed87df06fe 0x55e0ab819e834f 0x61e262818713d9))) (q (q (w 0x27b45a482af0911 0x67e369887117c6 0x420c9c53d0325 0x359c3838a99003a) (w 0x20c30e8076803b 0xe4c34080ea8357 0x1bf430e80ac81d7 0x27ec00d8b5c835b)) (q (w 0x6ac30d870b00be 0x6840ce80da8363 0x6c42ab810281b7 0x5dc2428c7e836f) (w 0x4040b8810301ce 0x6ee0a381768373 0x3aaa0dec55d00c1 0x328407941c78b16)))) (q (q (q (w 0x4140e7c4e30397 0x2a420e8c1710a06 0x162406241e18a1a 0x74407441e58b16) (w 0x1bd462081b900ae 0x59c60741b982e2 0x32847578177086e 0x1bd427484e501ce)) (q (w 0x5da073c10302e2 0x6f20e8cc071e12 0x7442718177199e 0x40c0b880e701e6) (w 0x6ac30d81b70372 0x1fa073c05f0362 0xef42f540f781ee 0x1fbc2bb8a2b08e6))) (q (q (w 0x2a2418641ab861a 0x31041a441b18ac6 0x6de2378cc7046a 0x720bcc28902f1) (w 0x4fc001401d81d6 0x20e405580a68373 0x1b242dd886b10e2 0x6f631e8b668157)) (q (w 0x18420fcc13f02ed 0x297c5a441fd82d6 0x55403542058d92 0x7f2103c6110c62) (w 0x4920fec5870cf2 0x163430841258c9e 0x18bc0a3420982d2 0x2bea0a3c13f0412)))))) (q (q (q (q (q (w 0x9e40798177144a 0x134210ac6ef0de6 0x5bc37a421987b6 0x18ec035822509ca) (w 0x1eb40eb88cc8437 0x2d2442888591072 0x15402b80690c7e 0x75e03b808301ce)) (q (w 0x11e429f825d003d 0xa7430189050ab2 0xfc431f864b0dfa 0x1eb45f18c0902ba) (w 0x2a543b188750e5e 0x131420f842510e6 0x3c5436988710fce 0x260c00a8904843b))) (q (q (w 0x2e1417181088457 0x84c10b84270f3e 0x8de2ac818a845b 0x734116853f0026) (w 0x1eb454a88b303a6 0x188c43a872f10e6 0x68c4388a13031a 0x154c4d089b90c4a)) (q (w 0x8b60b286d310d2 0x17bc21383c1005d 0x16c43b382fb03da 0x21ac29f80130ab2) (w 0x21cc3d68a9510d2 0x21c45098223031a 0x84415b402f8da6 0xdd458a80d705fa)))) (q (q (q (w 0x63c10b82d50f3e 0x26841168223005e 0x188c0c685530c4a 0x26cc49d8a611c8e) (w 0x8ac3b1821d1372 0x284c4f28a950e5e 0x21a443988751536 0x594369886b10e2)) (q (w 0xdcc0a7402f9812 0x8462ac830c829f 0x297210bc0a30185 0x1bca10ec5750c92) (w 0x141c5a44223810a 0x1cec5eb8f708457 0x26da116cdf70486 0x8bc15b42398b76))) (q (q (w 0x109c09a81df0c46 0x27944358a9b01b2 0x278206cc28110d2 0x35420e81df8232) (w 0x68c5538107021a 0x4dc49f8969136e 0x1eb42ab85590aaa 0x1b344398a950ec6)) (q (w 0x3cc0e884e281ab 0x88c4ee86f4820f 0x41e08384e4821b 0x59209bcec712ed) (w 0x5e451941d18aa6 0x88e679817682f3 0x8be6508e330c2d 0x59c2748ca10005))))) (q (q (q (q (w 0x7945f7416782de 0x155c042821482df 0x155c0b840858052 0x6fa042c029010a) (w 0x1be461341e59ed2 0xda418a81dd1ca6 0x4740f2816f1d62 0x284c43484e30226)) (q (w 0x72c11186cd10e2 0x44e0fc810d06a6 0x44c0b7c1cb09d1 0x157c0c541138aae) (w 0x2244db83f3149e 0x2dfc164895512d2 0x5ba044c02d05d2 0x4341a980890176))) (q (q (w 0x284c54e808503f2 0x262c2bb89a510e2 0x44c4de86cd10d6 0x19a2044c0e902b6) (w 0xc089c147028a 0x31040ad800382aa 0x214044862d0dea 0x2240ad81708113)) (q (w 0x3bb4165800e8113 0x137c06489dd02e2 0x2140b78171020e 0x2240b8810700c6) (w 0x2d6c0a5400f81d2 0x1a941198757122e 0x474062858f0d56 0x3cc03181690236)))) (q (q (q (w 0x8bc27484e30176 0xd9c607826d04ea 0x1bd41a98b6102ce 0x2240428dd90c5a) (w 0x72c71f406382e2 0x40c0f1897b06aa 0x2240b88063001e 0x25a031c557001f)) (q (w 0x1b341aa886b0016 0x18c08181e312f6 0x3e0428089001e 0x140c6798ca109d1) (w 0x5c40e7817701e6 0x13f2042c00f00c7 0x8c10583651a9a 0x33cc0438389057e))) (q (q (w 0x358427e402385ae 0x16241c4838b01ea 0x212043cbef017e 0x71453d40898aae) (w 0xb5c679802306a2 0x102c0e387dc8047 0x109a04bc4f709f2 0x3cd205fc2fb039a)) (q (w 0x4640608a8507aa 0x22ec4db80d50a6a 0x27944388a130202 0x2a6c444855510d2) (w 0x15644b482c910d6 0x21cc3d68aa7097e 0x3ce4c581030d9a 0xebc6e880d91509))))))) (q (q (q (q (q (q (w 0x222443a872f13ca 0xb245c2886b1536 0x58206cc57710d2 0x3640a781d90182) (w 0x2a9c25f80f30b46 0x1a4445d85290a3e 0x21cc3d685550052 0x2a6c4c588890346)) (q (w 0x2e1426b886b1936 0x1b3443489690592 0x21a079c1030aee 0x3c2043cbef0b16) (w 0x3d621582d50502 0x63a08dc53d1e9d 0x22ec1d78dd101ea 0x195414680f081eb))) (q (q (w 0x26dc08d80f50442 0x68c1948559010e 0x40c36688750e5e 0x222407980f185e2) (w 0x1b342aa886b1536 0x40c0078021010a 0x39403c40f38112 0x19942c3803d004e)) (q (w 0x14fc07d80d4807b 0x1fd40ec862b0182 0x2a6c0808559061a 0x14d408d86cd10d6) (w 0x370c01e89b70aea 0x1a4445d89690592 0x27944358a9d0052 0x262c366855510d2)))) (q (q (q (w 0xaa01ec9bd0206 0x13f41f485ab051e 0x15cc4db802b8ab2 0xf45f7817d0306) (w 0x155407989bd0c5a 0x1b3434888711426 0x22408180210052 0x1b1201ec00f010a)) (q (w 0x18a029cd1100a6 0x21ac54e8b070016 0x78c4bd80290072 0x3c01e80890206) (w 0x31041ef8230801f 0x5dc09f810d06c6 0x324086403d82e2 0x14340f084e51882))) (q (q (w 0x1e601e800e80c7 0x13fc042c22309c9 0x3c0b8806300f2 0x16346fb817a80f3) (w 0x92c0828689174e 0x1e62ab80788113 0x13fc0b880630109 0x26942a9803c80c7)) (q (w 0x76201ec079001e 0x326c69b804906c2 0x25a41648163029e 0x46c44480f501e2) (w 0x15642aa8bd7136e 0x2a7454d81031176 0x13fc43a872f10d6 0x71c11c40858346))))) (q (q (q (q (w 0xf441ed861b018e 0x347c37a84e5021a 0x3c0828c4109fe 0x31e03c8103007a) (w 0x92c04480710cd1 0x60404280cd137a 0x18c06382250a9e 0x13fc0108c410202)) (q (w 0xe4348803d020a 0x8600780790052 0x5c47768f5d02ed 0x1b3443580210f72) (w 0xcac679403d8aae 0x139401081771cc6 0x3c01e817109fe 0x18e074803d8aae))) (q (q (w 0x32dc2c782490379 0x398c05786870276 0x41c08281770256 0x347c1ed84ff09ca) (w 0xf4010814b02e2 0xf62ab800f00c6 0x4241b6855b0975 0x143449f81a31632)) (q (w 0x305c1aa817109ca 0x3a8410789a50016 0x21d439780290d22 0x2ec0818dc3160e) (w 0xe44358a9d05d2 0x18e0f1897b06aa 0x13fc272800b02e1 0x40c583802900c6)))) (q (q (q (w 0x21ac54e82e90176 0x78c4bd83550072 0x2e0078021007a 0xc0444e84090e75) (w 0x4d426b83b6801f 0x39146568ddd07ae 0x21ac41c8a9b133e 0x228c365886913ca)) (q (w 0x30cc2c3800e8043 0xb2454281dd0042 0x21a44f2832902ca 0x21ac54e8a9b0852) (w 0x33744cf400f8d96 0xe60be8e070043 0x21d43978dd1001d 0x84383400f8d96))) (q (q (w 0x6fc00783691866 0x154c4bf84c50072 0x6d2007c11102ca 0x135c2138119039a) (w 0x90416481fb0fa6 0x381c3c782fb037e 0x18f411389270c96 0x3c628899d02ba)) (q (w 0x1554451897f0852 0x59408885530ab2 0x2a7454d88750652 0x21c43f38be310d6) (w 0x305436588730f5a 0x189c59f400f8016 0x3e00780e88043 0xf610c84630e75)))))) (q (q (q (q (q (w 0x372426b81cd0935 0x32b44e68a1b1936 0x2f8c4358cd9133e 0x1b3443489e510e2) (w 0x332031c2c91146 0xf65018c33007a 0x257411082dd0071 0x267c6568063000e)) (q (w 0xca40b286f7007a 0x21d4397887117c6 0x2a7454d84291146 0x77a01cc6cd10d6) (w 0x7ec4e684d7034e 0x21c4509886b0592 0x32b4055403d8d9a 0xfc0fb4071933e))) (q (q (w 0xe3470386c500e2 0x314401e895d05ae 0x105c0b28039133a 0x154c2ac85551146) (w 0x2c60a81650222 0x734094400f801e 0x3c074403989ae 0x2bfc29f83b6801f)) (q (w 0x24ac01084291b82 0x25644b28963100a 0x1af416482cd059e 0x21ac41c8a9d1536) (w 0xfe36588730f5a 0xb472380c1080d 0x135c16a837f039a 0x1f4c1b98375029e)))) (q (q (q (w 0x15dc64d855501b2 0x25944dc80ad1276 0x21ac54e8dc3021e 0x91c347402d8d96) (w 0x652038c3690e76 0x18f4102869d035a 0x1554038870700f3 0x1c626281650ab2)) (q (w 0x2166ee81a3032d 0x2f8c03889631256 0x1eb443489e510e2 0xfc01686cb10e6) (w 0x5942d18329021e 0xe41ec40718dee 0x286c6ee8c9b0a46 0x261c4c2892f1b82))) (q (q (w 0xca40b2803f00e2 0x1b2c43987ad10d6 0x140c04b4039821e 0x2c60a800f0072) (w 0x13dc28187308073 0x19dc0668a110816 0x2c01c80719406 0xb5c00e4039801e)) (q (w 0x2c00780390113 0x25e29f81528073 0x147c08c801313c1 0x63469b84d70ab2) (w 0x25944dc893b005a 0x2a544388a1310d6 0xb636588730f5a 0x2164d88085126d))))) (q (q (q (q (w 0xda46e8864b09e9 0x57431e863f0e0e 0xb42ac8555010a 0x3c37b83d707a6) (w 0x1eb443887e717c6 0xbc43a872f10e6 0xe4564803f1b86 0x2a740b283291536)) (q (w 0x2c60a86cb10d6 0x540558982805b 0xfe4c38015930a 0x305401c8165005a) (w 0x144c015402d8016 0x46c2ba8bc30ab2 0x26cc16485350aaa 0x2a7454d89651276))) (q (q (w 0x27944388a1310d6 0x1b2c4398a9510d2 0x148c29f87ce8057 0x15540d18aff1eaa) (w 0x21cc3d689370ab2 0x21636588750e5e 0x8406d81971399 0x2142ba821d004a)) (q (w 0x1eb44388a130592 0x2a7454d842910e6 0x8da042c6cb10d6 0x10bc1f481970366) (w 0x24ac27b821d0346 0xac04280cb12c2 0x21c450981650dee 0x2a6c56488730f5a)))) (q (q (q (w 0xf2015c6cb10d6 0x15d401ec5590aaa 0xac4c389591306 0x13b40b2802d0bda) (w 0x2a6c01c8ac9001e 0x2c60a86cb10d6 0x2adc29d80128057 0x381c011863d09d2)) (q (w 0xbc1e8838d17de 0x2a544388a13001e 0xac36588730f5a 0x2c60a89b31276) (w 0x37c476840138072 0x60c462831703ba 0x30544d980130992 0xe3400782d70072))) (q (q (w 0x381a009c00b0056 0x13142ac855500f2 0x1eb44388be302ca 0x21ac54d8ac910e6) (w 0x8ec70340238d96 0xb5c26488c51da2 0xb40118012805b 0x2c60a800f0056)) (q (w 0xac016803f0072 0x305401c800f02ca 0x188c0c740138016 0x7341b083330082) (w 0x34dc5d684d70092 0xb240b188891936 0x2a6c4b289b31372 0x21d4397886b153a)))))))) (q (q (q (q (q (q (q (w 0x147c3e940238d96 0x187402c82c9030e 0x15c2015c9b112c2 0x36c4b18559012e) (w 0x57410e864b0c7e 0x10a401084c50056 0x2f8c54e8c090046 0x1eb44388a130fce)) (q (w 0x2b2443a872f10e6 0xae365886b1536 0x8bc39d811f0529 0x1534375824b002e) (w 0x138402882250a9e 0xbe281826b0992 0x2b2401580150045 0x1b2c604886b1536))) (q (q (w 0x4c281802f193e 0x13b40058c1502ca 0x36e2009c039001e 0xff41e740158a7e) (w 0x5fc11680cd07b6 0x13fc60a81650436 0x8e0828c411bee 0x7dc27b83fd0075)) (q (w 0x1cec01181a50992 0x41427f8df71882 0x2c00780130047 0xae0ec82108027) (w 0xd427e402f802a 0x8a411985bf0b72 0x205c5f18b470556 0x166c44481c9005e)))) (q (q (q (w 0x190c32284c50042 0x64a01ac1650456 0x214457f8b470ab2 0xd44138a9b0f5a) (w 0x8ac31e86431422 0x59402680570102 0x1a41838095011a 0x9c427240358112)) (q (w 0x71c75580c5052a 0x38ec34181ff022e 0x39c00780350a06 0x20c1838095017a) (w 0x2c60a807700d2 0x1e4411e40358026 0x20e421385350bea 0x73416487730f62))) (q (q (w 0x214c4288be303aa 0x327c5a4800d00fa 0xd402a81d70c7e 0x5940738083017a) (w 0x1dc046800f0652 0x4c034800b182a 0xd60448070801b 0x2ea42cd833d0129)) (q (w 0x218a01cc0550aea 0x2d940a781ef055e 0x155429d81d9005e 0x13140468aff002a) (w 0x3b1415280a08077 0x2e6c0ed808f041a 0x79c5c0403f852e 0x20543c3803f012a))))) (q (q (q (q (w 0x3a4401c861b0076 0x1f402a85750042 0x14f42ac81528073 0x1cbc10e8aff002a) (w 0x209c4148a410f5a 0x68c03e8039103e 0x13402b802d0102 0x1a4262808d02ca)) (q (w 0x4c02a84c900ee 0x3c0068035009e 0x5a009c00b182a 0x894375811f0e76) (w 0x132464982951136 0x56281826b09c2 0x5e0128a150a69 0x36c2b8853f0055))) (q (q (w 0xae28184f6804b 0x5401583c31c1d 0x3426480130a06 0x3c011800b001e) (w 0x744005400d8016 0x16460b8062801f 0x25bc4d0899f12ba 0x154c36688750e5e)) (q (w 0x340b28be70027 0x16405f40158016 0x305c1aa87d30246 0x268466c899f160e) (w 0x21d4397896f1eb6 0x1b344358a9d14aa 0x340058165001e 0x3e00a800b0136)))) (q (q (q (w 0x565c4813101f9 0xd5c1aa8dd116be 0x37742bc897512c6 0x21d439787b90fa6) (w 0x1b344358a9d14aa 0x37445af80fc8047 0x259409b802b86aa 0x295443a872f12ee)) (q (w 0xbea016c86b153a 0x73400384270ab2 0xd650d80590c3a 0x25d44b183570055) (w 0x21c45f1802d006a 0x2a7452a88750e5e 0x8c26a84d710d6 0x13f2011c6cd181a))) (q (q (w 0x4f4383840b19f2 0x8f2015c01d01d6 0x139c2fd80bb1eee 0x18741e88323000e) (w 0x7040e681d51b82 0x21c45f1886b1072 0x8c0b240078d96 0xe65f3800a8047)) (q (w 0xba4347809f06f5 0x6bc64d89e50aaa 0x21a40a88a9d0f72 0xee1aa86cd10d6) (w 0x3c01580390045 0x1052007c00d0016 0x7444b740239bfa 0x4b42918d488073)))))) (q (q (q (q (q (w 0xd5411f82e9007f 0x1d4c3ca80390083 0x17b40b2842d070e 0x21cc3d687b9021e) (w 0x15e46b68a9d1b86 0x136366886b0fa6 0x186403384af02f5 0x5940e182f516ce)) (q (w 0x13e50185870cee 0x444027809d0099 0x2c6f58c0d14d6 0xb2026c00f001a) (w 0x1464358c0d06ba 0x63c21a853d0321 0x15540cf405986c2 0x1640a8859300c7))) (q (q (w 0x370c52a895712d6 0x1e54020886b153a 0x15e421683870ea6 0x1eb43dc8d6d0fa6) (w 0x2a746e18a5510e6 0xba020c6cb10d6 0x13140d18f550aaa 0x2e842248caa80cf)) (q (w 0x24b4010806680e3 0x14203cc95712d6 0x29443658c0d0082 0x1b14027809d016a) (w 0x168c0b286f7009a 0x37ac2c38a6b0bda 0x106007800d0016 0x8a026c02d0d95)))) (q (q (q (w 0x2c1c43b8a21039a 0x29544b7895d06aa 0x1e44294823e8047 0xd5458381cd084e) (w 0x2944038807900a3 0x1cbc52a8dc30046 0x2a743dc89e50f5a 0x21a443988751536)) (q (w 0x168c02686cb10d6 0x1aec6068a6b0bda 0x59426a84cf09ae 0x280c02780b50162) (w 0x340058deb0082 0xfc11f4023801e 0x10b41c387530f2a 0x14c12b403f8af2))) (q (q (w 0x21dc2a989491406 0x1b344358a9d0072 0x161c33b81650286 0x3c00680230056) (w 0x83c024400f8016 0x27ec699895d06a6 0x1a4438584cf09aa 0x59460480130fa6)) (q (w 0x21a44f2810f001e 0x2a746e188750e5e 0x3460686cd10d6 0x7ec22540138016) (w 0x26cc4b281370aca 0x154c62840239342 0x1b3443581650fa6 0x5c1b58d4a8083))))) (q (q (q (q (w 0x109c4ce895d0f22 0x2c1c02081cd099e 0x29ac011803906aa 0x1ee44f280130bda) (w 0x43c4358869153a 0x3c00581650d9a 0x2732009c00d181a 0x74c02440239812)) (q (w 0x1c2c4fd8353116a 0xe60b284d512ee 0x18fc18982050131 0x14d401c871d0c3a) (w 0x5944ba895712e6 0x2a746e188391536 0x21d4397886913ca 0x1060d081588073))) (q (q (w 0x32c4b18197000d 0x1d6402088ad0212 0xe143c8879b0fb2 0xba40e684270012) (w 0xe41aa8b0710ee 0x21cc43a87ad0e5e 0x370c0b284d509ae 0x21ac54e8a55153a)) (q (w 0x2c60480230d96 0x1e0068c0d001e 0x1314010821d0049 0x18641f48bb88047) (w 0x163c36281c309ee 0x594082817b09fe 0x248c00840259bee 0x1b431a8edb09f2)))) (q (q (q (w 0x13fc6fb802502f6 0x25aa012c165020a 0x14d401280398046 0x4046e880148093) (w 0x25841278f0306aa 0x562ba857912e6 0x5944ab804912e5 0x135c26a802d00a2)) (q (w 0x2b246e180150fa6 0x284c4f287ad0e5e 0x21d454d8a9d0f72 0x21ac438886910e6) (w 0x17b45358deb0d96 0x2c0b28013000e 0x1e0068c0d001e 0x18fc2528b49014d))) (q (q (w 0x25d44bb80b30c3a 0x21c441c8be30136 0x5944b986cb10d6 0x562aa82fa8027) (w 0x1cbc60b83ab06da 0x104365835510ea 0x73421383850eb2 0x2c1c17484d709aa)) (q (w 0xb2c0b28a9d0fa6 0x2954009802d86aa 0x3024365886b153a 0x57432580228027) (w 0x319c012896b0047 0x25dc0b282c7118a 0x65a020c57514d6 0x192411383fb033a))))))) (q (q (q (q (q (q (w 0x133c4b9804b06fa 0x118402c83fa8093 0x1240f88073051e 0xccc3ef877b000a) (w 0x21c4509800906fe 0x21d439788730f5a 0x2a6c54e84291592 0x1f4c26784d703f6)) (q (w 0x25cc2ba86cb10d6 0x70427f8038800b 0x25bc00281cd03d6 0x21c450987d3099e) (w 0x15d456488730f5a 0x2a6c54e842912e6 0x8a002c6cb10d6 0xff427b40098aea))) (q (q (w 0x12011c4ff004a 0x25cc4bb84290082 0x284c3f38be3153a 0x2b2443987ad10e2) (w 0x29ac365886b1536 0x3c00382f10026 0x160058165001a 0x24dc2a98c9f18a1)) (q (w 0x15d44d9803f1ab2 0xb46e182e90af6 0x2b2400282cb06aa 0x2a6c54e87b90f5a) (w 0x29ac365886b10e6 0x2c0b280130bda 0x16003800f001a 0x4b43c881270425)))) (q (q (q (w 0x2e22003c2cb084e 0xb2c3dc87d30a52 0x2e429487d2801f 0xb2c03e836b0027) (w 0x340a5835502ca 0x963dc800b000a 0x14f4261844f0901 0x165433b812d0c32)) (q (w 0x15cc05e85790b26 0x8d45f38077004a 0x1f41b580b9065a 0x7543dc8165011a) (w 0xd5454e82e7039a 0x14006814b0596 0xac07440258016 0x2c0028025005b))) (q (q (w 0x1841508184804b 0xe60a5807d06d6 0x2e84038854d016d 0x73401c80911956) (w 0xb2c17482e70176 0xe62d1814b06aa 0x4c401fc14d0619 0x1edc08a80b90c86)) (q (w 0x1e9c3d08a09107a 0x23407380830072 0x52c03e836b06aa 0x1d6201cc2af0566) (w 0x206c10b81f30efe 0x10603e8061099e 0x734020809100e1 0xb2c17482e70176))))) (q (q (q (q (w 0x5d2020c0570b46 0x8d43098b670dce 0x1edc05c832d0256 0x161c6f580410f42) (w 0xabc01c87270cee 0xea46e8819900ae 0xdac43788ad16be 0xd54165816500fa)) (q (w 0x943e38c170f5e 0x14005800d0296 0x1061b68d468073 0x2c03b802d0071) (w 0xe60058be7000a 0x288420a804f0139 0x23403e8deb10de 0x29ac03b80410b46))) (q (q (w 0x15e4016814b06aa 0x1f1c01c80bd0af6 0x3400280250f5e 0x13fc05b40258016) (w 0x3a402284e509d2 0x6c5b08b5d1796 0x89a00dc70b13f6 0xba455b80c30eaa)) (q (w 0x20b407080df1ba2 0x4bc3e287a103da 0x24c40d87d31b26 0xd5404684cf1c5e) (w 0xb2c00b836b0aea 0x5e02a807d0296 0xd5416587b90025 0x4e0a5836b0aea)))) (q (q (q (w 0x2d7c0698add00ad 0x4c3d787c703ea 0x6c03b801700c2 0xd540b2807d06d6) (w 0x154005800d0296 0x3e2009c005004a 0x1eac4668b0b1ab2 0x232440f8829106e)) (q (w 0x6a403d84e707a2 0x60409e86c50b22 0x3cf410d82b300ca 0x75c0d1810509fe) (w 0x18fc0748c9f00ae 0x59404680e70106 0x2c006814b06aa 0x1dc012801300aa))) (q (q (w 0x15540674017800a 0x305c02082cb03f6 0xb2c17381cd00ee 0x2a7402b83551ab2) (w 0x1c01080688037 0x2340fd87d30046 0x17b42ba82cb02ca 0x2e3c54d8e910f72)) (q (w 0x73464f801b0f92 0xd541658a9d05ce 0x9403b80e900aa 0x594002800d0296) (w 0x1e009800b002e 0x68c57f81930761 0x15c04680690aaa 0x66c45081f68037)))))) (q (q (q (q (q (w 0x327c00d402189fe 0x1f1c4098c170042 0x59400b80e9000e 0x2c006814b06aa) (w 0x26c00280770026 0xdea002c00b0026 0x13543dc855501da 0xec435815109ae)) (q (w 0x1e1b583550d9a 0x1904597818902f1 0x20e45f18a651a72 0x21c443481d5039a) (w 0x15dc365872b10d6 0x299c7a2400b987a 0x2e0058992801b 0x4e4a38ea91b45))) (q (q (w 0x5e1d7825f0755 0x63a00dc4051891 0x1a1400640219112 0xd546a58b068047) (w 0x1437640258596 0x140058994805b 0x32005c3290052 0x1400580290406)) (q (w 0x36002805e8017 0x144ca400b8016 0xb240f98dbc8073 0x38f42b180750f02) (w 0x4a01dc64f0c9a 0x6c581801383ba 0x2c2c38005080a 0x1a5409a803a808b)))) (q (q (q (w 0x25f42b182d502ae 0x1e244f2872f008a 0x21a443a8a9b17c6 0xddc368886b10e2) (w 0x193431e889f0b46 0x1401486ed0c9e 0x1be40af8dac8077 0x2bfc260802f0a82)) (q (w 0x1fcc624893107d2 0xacc09282010032 0x38f45a38563128e 0x193431e889f098a) (w 0x21c43f38be30c9e 0x6a017c8730f5a 0x161c21880138026 0x1be40af83ac8037))) (q (q (w 0x1a5416c80db0ae2 0xbc2b186290c4e 0x1cbc00d897d0292 0x21d45f187890f5a) (w 0x18f444f887110e6 0x251a00dc64f0c9a 0x6c364402f8862 0xa4376803b12b6)) (q (w 0x6e00280390016 0xbe5b9802f0281 0x7f400880d101ed 0x2f8c017861b004e) (w 0x1bb4365855710e2 0x6c7a28ad912b6 0x2c2c38029000a 0x3404005ca670072))))) (q (q (q (q (w 0x7a00dc0050052 0x1df4085843d1e32 0x34c07789310346 0xfa42b0856309fa) (w 0x33242148ab912b6 0x2a744c886ed15b2 0x29944388a1317c6 0x1cbc4398a9510d2)) (q (w 0x21ac54d8ac910ea 0x2c00d89950d96 0x2e00680050052 0x1fc3e981010955) (w 0xdc4ad80d30592 0x6e43489e510d6 0x6407f401f810e 0x7c397896d1cea))) (q (q (w 0x1d7c36588750036 0x264c2bb865704a6 0x15842ae80050df2 0x8200cc02d0ac6) (w 0xb5c49881b701ba 0xb544ad875f01a2 0xda41bc837704a6 0x299454a86fb1e8a)) (q (w 0x21cc54d8a9d1072 0x1b2c2bb886b10d2 0x64002889f1326 0xb42b185610aba) (w 0x1d409c81aa8033 0x20e450983791112 0x21ac4388a691536 0x8c1be83290d96)))) (q (q (q (w 0x158c4c989910d0a 0x155c00280190ac2 0x6400289988033 0x1e6400b4019801a) (w 0x129c01882d50346 0x3bfc2ae82690ac6 0x2794397896d1e8a 0x21ac434887514ca)) (q (w 0x256c4c8812106ee 0x81c0b981ba802f 0x19942c3820901ca 0x6e00c800b0c5a) (w 0xa441428ca312ad 0x303477e856304ce 0x1a442d1801b0806 0x299400580190bda))) (q (q (w 0x21d4397886913ca 0x14ec7a7401b8d9a 0x2a40bb81d90772 0x37444e686fb0362) (w 0x98c2b082c90d1e 0x314c1bb855d168a 0x2794087895b1322 0x29942b188750e5e)) (q (w 0x6c00286cd10d2 0x64005862d0226 0x1a44002801b002e 0x5e00289990016) (w 0x1ac0b581730371 0xd3c1c5824b0022 0xb6c16b8c410696 0x440b680028023))))))))) (q (q (q (q (q (w 0x1d5a001c62d0226 0x1e5401240118f86 0x15842b18b4500ea 0x21a454e87b914ca) (w 0x26442f686c910d6 0xc002896d0022 0x460058019002e 0x14008837112d9)) (q (w 0x2c00c80170006 0xe00680051332 0xe00180050535 0x21bc19781310829) (w 0x842005c2d10082 0x2c51040118aaa 0x2eda005c35506d6 0x256a00bc1d506be))) (q (q (w 0x265200cc9930a56 0x25b45f1805b006a 0xb24366800710e2 0x227c4c9895b0032) (w 0x1e0018165000a 0x2b1402185950849 0x27200cc2c916f6 0x27ac47481dd022e)) (q (w 0x64051809f06d2 0x84c033842d0e6e 0x661648dc3031e 0x25f400c862700c5) (w 0x21c43f385ed0292 0x26342d188750e5e 0x26544358a9d0aa6 0x21a44f288730f5a)))) (q (q (q (w 0xcc00940198d9a 0x662ac80188027 0x640d0853f0ae1 0x1bdc50880130292) (w 0x263433b88710f12 0x1eb453589950aa6 0x4e0b286cd10e6 0x15e4009800b12d9)) (q (w 0x1ee40b287d31ada 0x1cbc43489e510d6 0x26542d186cd10ea 0x43c4ad82c914d6) (w 0x4e14884888017 0x8d416a81e90e89 0x4d430d86130aaa 0x53c00081cd01ae))) (q (q (w 0x63c0ec833307d6 0x4a000c01713ca 0x15540008cc90ab2 0x1afc35d89e50bda) (w 0x3742000c4d509ae 0x256c4ca800100ba 0x168c33b85870016 0x21a408781650dee)) (q (w 0x2f8c4358a9d1536 0x1b3443a872f10e2 0x133c01e400194d6 0xb2400b80090fa6) (w 0x256c6298991132a 0x2f8c4358a9d1536 0x1eb44388a130fce 0x43c00086cd10e6))))) (q (q (q (q (w 0x140038a6b02ca 0x7444c640018006 0x264c6ee82c7003a 0x26340758c32800f) (w 0xc0b280070aa6 0xac2414007800a 0xc00080070dee 0x38c5ff4007800a)) (q (w 0xfd41de843d05aa 0x89c0998c27156e 0x63c0ec876b0666 0x21c4509886b0fa2) (w 0xfa005c8750e5e 0x2c3138555094a 0x35b44388be31536 0x2e7c167855910d6))) (q (q (w 0x2a742148c530fa6 0x59454d889f1322 0x11a005c86b132a 0x2940d1810b041e) (w 0xc5c06980ef1262 0x89c61381dd0116 0x4e1c682d70e6a 0x5e664863d1c0d)) (q (w 0xc003800b0d99 0x2e7c110400b800a 0xd842aa84610ab2 0x1bdc4ca800b1ba2) (w 0x4178800302ca 0x21d439788711426 0x1c4c88c530d9a 0x1bc10f400b800a)))) (q (q (q (w 0x21a400080030016 0x1c0028c530d9a 0x5c0ec80128017 0xc04d8995113e) (w 0x151c00a4013800a 0x2c1c007836d039a 0x1afc6e1801312da 0x59437b8483153a)) (q (w 0x592007c0050006 0x1e3c11f40138ab2 0x14a40088221039a 0xd842aa846105ce) (w 0x24009800f1ba2 0x370c04d8995006a 0x314c4c8800b0d7e 0xc0b286f7113e))) (q (w 0x2a7454d800105e2 0x1f9c5f1886b0f72 0x1eb454a88711426 0x1b3443a872f10e6) (w 0x68005000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  intro h26 h28 h32 h42 h44 h47 h48 h50 h52 h58 h59 h61 h64 h90 h105 h114 h122 h123 h125 h126
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3721,(R u1 Z6 1),(R u1 Z6 1)⟩,Z933,Z1777,Z2730⟩,⟨⟨(R u71 Z310 71),Z3882,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1116 7),Z1926,Z2849⟩,⟨⟨Z527,Z3986,Z527,Z527⟩,Z1350,Z2252,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 Z700 7),Z4104,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1549,(R u57 Z2503 57),Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3776,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z988,(R (R Z1823 u44 44) u52 52),Z2757⟩,⟨⟨(R u1 Z373 1),(R Z3918 u42 42),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1152 71),(R u7 Z1974 7),Z2886⟩,⟨⟨Z575,Z4009,Z575,Z575⟩,(R (R Z1422 u90 90) u96 96),(R u47 Z2278 47),Z3325⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4128,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1589 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3563⟩⟩,⟨⟨⟨Z161,Z3811,Z161,Z161⟩,(R Z1028 u5 5),Z1842,Z2808⟩,⟨⟨(R u26 Z433 26),Z3942,(R u26 Z433 26),(R u26 Z433 26)⟩,(R Z1213 u96 96),Z2023,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z618,Z4033,Z618,Z618⟩,Z1465,(R (R Z2354 u42 42) u62 62),Z3376⟩,⟨⟨(R u65 Z834 65),Z4164,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1661,Z2636,Z3611⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3839,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1073 6),Z1889,Z2831⟩,⟨⟨Z493,Z3962,Z493,Z493⟩,(R Z1263 u90 90),Z2161,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z656,Z4071,Z656,Z656⟩,(R u32 (R u26 Z1493 26) 32),(R u48 (R u47 Z2390 47) 48),Z3432⟩,⟨Z902,(R Z1742 u114 114),Z2693,Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,Z1784,Z2738⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3900,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),Z2855⟩,⟨⟨(R (R Z551 u28 28) u44 44),(R Z3993 u42 42),(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1356,Z2259,(R u126 Z3291 126)⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z4110,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,Z1571,(R u121 Z2528 121),Z3512⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3783,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1828,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z383 1),Z3922,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1158,(R u71 Z1988 71),Z2899⟩,⟨⟨Z579,Z4015,Z579,Z579⟩,Z1428,(R u47 Z2289 47),Z3333⟩,⟨⟨Z792,Z4135,Z792,Z792⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2613,Z3569⟩⟩,⟨⟨⟨Z187,Z3823,Z187,Z187⟩,Z1037,Z1849,Z2812⟩,⟨⟨Z460,Z3946,Z460,Z460⟩,(R u57 (R u26 Z1220 26) 57),(R Z2061 u112 112),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z627 u69 69),Z4038,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),(R u126 Z2363 126),Z3384⟩,⟨Z845,(R u65 Z1679 65),(R Z2644 u123 123),Z3616⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3858,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),(R Z1900 u69 69),Z2835⟩,⟨⟨Z504,Z3970,Z504,Z504⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R (R Z2168 u105 105) u122 122),(R u126 Z3199 126)⟩,⟨⟨(R u70 Z668 70),Z4076,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,(R u47 Z2401 47),Z3439⟩,⟨Z909,Z1746,(R Z2697 u114 114),Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1795,(R Z2747 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3905,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2859⟩,⟨⟨Z556,Z3997,Z556,Z556⟩,(R Z1371 u123 123),Z2269,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u71 Z723 71),(R Z4117 u42 42),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1576,(R Z2537 u114 114),Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,Z1833,Z2783⟩,⟨⟨(R u65 Z402 65),Z3930,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1174 32),(R u71 Z2000 71),Z2907⟩,⟨⟨Z599,(R Z4021 u42 42),Z599,Z599⟩,(R Z1453 u61 61),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3341⟩,⟨⟨(R u1 Z804 1),Z4153,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2618 u52 52) u59 59),Z3575⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3827,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1051 u69 69),Z1860,Z2817⟩,⟨⟨(R Z473 u90 90),Z3952,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u57 Z1229 57),(R u57 Z2078 57),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4044,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1480 u125 125),(R Z2377 u112 112),Z3390⟩,⟨(R u50 Z858 50),Z1693,Z2679,Z3620⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3862,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),(R u6 Z1912 6),Z2839⟩,⟨⟨Z512,Z3974,Z512,Z512⟩,Z1322,(R u47 Z2183 47),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z677 70),Z4081,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1538 32),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3446⟩,⟨Z919,Z1752,Z2713,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z976 u28 28) u52 52),Z1800,(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3911,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1144 71),Z1958,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z563,Z4005,Z563,Z563⟩,Z1409,(R Z2274 u112 112),Z3320⟩,⟨⟨Z739,(R Z4122 u42 42),Z739,Z739⟩,(R Z1582 u96 96),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1019,Z1837,(R u126 Z2794 126)⟩,⟨⟨(R Z417 u105 105),Z3934,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1190,Z2014,Z2911⟩,⟨⟨Z609,Z4027,Z609,Z609⟩,Z1457,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3359⟩,⟨⟨(R u65 Z826 65),Z4158,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u1 Z1649 1),Z2624,Z3591⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3831,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1063 6),Z1880,Z2823⟩,⟨⟨Z481,(R Z3958 u42 42),Z481,Z481⟩,(R u121 Z1257 121),(R Z2086 u42 42),Z3097⟩,⟨⟨(R u6 Z648 6),Z4065,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1484 32),(R u48 (R u47 Z2386 47) 48),Z3417⟩,⟨(R (R Z895 u90 90) u114 114),(R Z1715 u42 42),Z2683,Z3641⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3868,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u6 Z1921 6),Z2844⟩,⟨⟨Z521,Z3980,Z521,Z521⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2219 u105 105) u111 111) u123 123),(R u47 Z3231 47)⟩,⟨⟨(R u7 Z688 7),Z4087,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1543 32),(R u57 (R u50 Z2496 50) 57),Z3498⟩,⟨Z926,Z1763,(R Z2724 u61 61),Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3722,(R u1 Z15 1),(R u1 Z15 1)⟩,Z937,Z1778,Z2732⟩,⟨⟨(R u71 Z311 71),Z3883,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u70 Z1935 70),Z2850⟩,⟨⟨Z528,Z3987,Z528,Z528⟩,Z1351,Z2253,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z4107,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1552,(R u57 Z2505 57),Z3508⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3778,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z991,(R (R Z1824 u44 44) u52 52),(R u50 Z2759 50)⟩,⟨⟨(R u1 Z376 1),Z3919,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1153 71),(R u47 (R u7 Z1976 7) 47),Z2889⟩,⟨⟨Z576,Z4010,Z576,Z576⟩,(R (R Z1423 u90 90) u96 96),(R u47 Z2280 47),Z3327⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4129,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1590 32),Z2594,Z3564⟩⟩,⟨⟨⟨Z162,Z3817,Z162,Z162⟩,Z1032,Z1846,Z2809⟩,⟨⟨(R Z443 u42 42),Z3943,(R Z443 u42 42),(R Z443 u42 42)⟩,(R Z1214 u96 96),(R u48 Z2025 48),(R u121 Z2943 121)⟩,⟨⟨Z619,Z4034,Z619,Z619⟩,Z1466,Z2360,Z3378⟩,⟨⟨(R u65 Z835 65),Z4166,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1670 65),Z2639,Z3613⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3840,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1074 6),Z1890,Z2832⟩,⟨⟨Z496,Z3967,Z496,Z496⟩,(R u26 Z1274 26),(R (R Z2164 u105 105) u122 122),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z661 70),Z4072,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1516 126),(R u48 (R u47 Z2392 47) 48),Z3433⟩,⟨Z903,(R Z1743 u114 114),(R Z2694 u114 114),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3749,(R u65 Z21 65),(R u65 Z21 65)⟩,Z947,Z1786,Z2739⟩,⟨⟨Z315,Z3902,Z315,Z315⟩,(R u7 Z1126 7),(R u70 Z1944 70),Z2856⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3994 u42 42),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1360,Z2263,(R u126 Z3292 126)⟩,⟨⟨(R u71 Z714 71),Z4112,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,(R u121 Z2529 121),Z3514⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3784,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,Z1829,(R Z2777 u62 62)⟩,⟨⟨(R u1 Z386 1),Z3927,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1163,(R u71 Z1991 71),Z2900⟩,⟨⟨Z580,Z4017,Z580,Z580⟩,Z1449,(R u47 Z2291 47),Z3335⟩,⟨⟨(R u1 Z795 1),Z4136,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2615 u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨Z188,Z3824,Z188,Z188⟩,Z1039,Z1850,Z2813⟩,⟨⟨(R Z468 u90 90),Z3949,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2062 u112 112),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4039,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),(R u126 Z2365 126),Z3385⟩,⟨(R u26 Z847 26),(R u65 Z1682 65),(R Z2645 u123 123),Z3617⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3859,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),(R Z1901 u69 69),Z2836⟩,⟨⟨Z506,Z3971,Z506,Z506⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R Z2169 u122 122),(R u126 Z3200 126)⟩,⟨⟨(R u70 Z670 70),Z4078,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1535 32),(R u47 Z2408 47),Z3441⟩,⟨Z911,Z1748,(R Z2699 u114 114),Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,Z963,Z1796,(R Z2748 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3906,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1132,(R u70 Z1950 70),Z2862⟩,⟨⟨Z557,Z3998,Z557,Z557⟩,(R Z1372 u123 123),(R Z2270 u112 112),Z3317⟩,⟨⟨(R u71 Z726 71),(R Z4118 u42 42),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1578,(R u50 Z2548 50),Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3791,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1003,Z1834,(R u126 Z2787 126)⟩,⟨⟨(R u65 Z405 65),Z3931,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1178 32),(R u71 Z2003 71),Z2908⟩,⟨⟨(R Z601 u5 5),Z4022,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1454 u61 61),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3351⟩,⟨⟨(R u1 Z806 1),Z4154,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1640,(R (R Z2619 u52 52) u59 59),Z3577⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3828,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z1053 u69 69),Z1866,Z2818⟩,⟨⟨Z474,Z3955,Z474,Z474⟩,(R u57 Z1231 57),(R u57 Z2080 57),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4045,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1481,(R u48 (R u47 Z2383 47) 48),Z3412⟩,⟨(R u50 (R u26 Z860 26) 50),(R u50 Z1696 50),Z2680,Z3623⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3863,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1097 70),(R u6 Z1915 6),Z2840⟩,⟨⟨Z513,Z3977,Z513,Z513⟩,Z1336,(R (R Z2194 u44 44) u59 59),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z679 70),Z4084,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1539 32),Z2488,Z3456⟩,⟨Z921,Z1754,(R Z2721 u61 61),Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z977 u28 28) u52 52),Z1803,Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3912,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1965 7),(R Z2883 u64 64)⟩,⟨⟨Z568,Z4006,Z568,Z568⟩,Z1410,(R Z2275 u112 112),Z3321⟩,⟨⟨(R u32 Z745 32),Z4123,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1583 u96 96),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1022,Z1839,(R Z2802 u114 114)⟩,⟨⟨Z421,Z3937,Z421,Z421⟩,Z1196,(R u48 Z2016 48),(R u57 Z2926 57)⟩,⟨⟨Z610,Z4028,Z610,Z610⟩,Z1459,Z2329,Z3372⟩,⟨⟨(R u65 Z828 65),Z4159,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1650 1),Z2626,Z3593⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3833,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1065 6),Z1883,Z2824⟩,⟨⟨Z484,Z3959,Z484,Z484⟩,(R u121 Z1258 121),Z2154,Z3098⟩,⟨⟨(R u6 Z650 6),(R Z4066 u42 42),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u26 Z1486 26),(R u48 (R u47 Z2387 47) 48),Z3424⟩,⟨(R (R Z896 u90 90) u114 114),Z1721,Z2690,Z3644⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3875,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R u6 Z1923 6),Z2845⟩,⟨⟨Z522,Z3981,Z522,Z522⟩,(R (R Z1346 u28 28) u59 59),(R (R Z2220 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1545,(R u57 (R u50 Z2497 50) 57),Z3500⟩,⟨Z928,Z1768,(R Z2725 u61 61),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,Z939,Z1780,Z2733⟩,⟨⟨(R u71 Z312 71),Z3884,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u70 Z1938 70),Z2853⟩,⟨⟨Z529,Z3988,Z529,Z529⟩,Z1353,Z2257,(R (R Z3261 u111 111) u125 125)⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,(R u57 Z2506 57),Z3509⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3780,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z992,(R (R Z1825 u44 44) u52 52),(R u50 Z2760 50)⟩,⟨⟨(R u1 Z377 1),Z3920,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2890⟩,⟨⟨Z577,Z4013,Z577,Z577⟩,(R (R Z1424 u90 90) u96 96),Z2283,Z3328⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4131,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1595 32),Z2607,Z3566⟩⟩,⟨⟨⟨Z163,Z3820,Z163,Z163⟩,Z1034,Z1847,Z2810⟩,⟨⟨Z451,Z3944,Z451,Z451⟩,(R Z1215 u96 96),(R u48 Z2028 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z622,Z4036,Z622,Z622⟩,Z1468,(R u126 Z2361 126),Z3380⟩,⟨(R u65 Z837 65),(R u65 Z1673 65),(R Z2641 u123 123),Z3614⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3841,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1892,Z2833⟩,⟨⟨Z500,Z3968,Z500,Z500⟩,(R u26 Z1277 26),(R (R Z2166 u105 105) u122 122),(R Z3103 u123 123)⟩,⟨⟨(R u70 Z664 70),Z4073,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1517 126),(R u47 Z2393 47),Z3434⟩,⟨Z905,(R Z1744 u114 114),(R Z2695 u114 114),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,Z950,Z1789,Z2742⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3903,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2857⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3995,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1365,Z2264,Z3295⟩,⟨⟨(R u71 Z717 71),(R Z4113 u42 42),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,(R u121 Z2531 121),Z3515⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3786,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,Z1830,(R u126 Z2781 126)⟩,⟨⟨(R u65 Z396 65),Z3928,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u32 Z1168 32),(R u71 Z1994 71),Z2903⟩,⟨⟨Z590,Z4018,Z590,Z590⟩,(R Z1450 u61 61),(R Z2301 u61 61),Z3337⟩,⟨⟨(R u1 Z798 1),Z4137,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2616 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨Z189,Z3825,Z189,Z189⟩,Z1045,Z1851,Z2814⟩,⟨⟨Z469,Z3950,Z469,Z469⟩,(R u57 (R u26 Z1225 26) 57),(R Z2063 u112 112),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z631 u69 69),Z4042,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),(R u126 Z2372 126),Z3386⟩,⟨(R u50 (R u26 Z854 26) 50),(R u65 Z1685 65),(R Z2646 u123 123),Z3618⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3860,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),(R Z1902 u69 69),Z2837⟩,⟨⟨Z507,Z3972,Z507,Z507⟩,(R (R u26 Z1294 26) u58 58),Z2170,(R u126 Z3204 126)⟩,⟨⟨(R u70 Z674 70),(R Z4079 u42 42),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1536 32),(R u48 (R u47 Z2439 47) 48),Z3443⟩,⟨Z913,Z1749,Z2700,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z973 u28 28) u52 52),Z1798,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3909,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1139 71),(R u70 Z1951 70),Z2863⟩,⟨⟨Z561,Z4003,Z561,Z561⟩,(R Z1373 u123 123),(R Z2271 u112 112),Z3318⟩,⟨⟨(R u71 Z729 71),(R Z4119 u42 42),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1579,(R u50 Z2551 50),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3792,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1004,Z1835,(R u126 Z2788 126)⟩,⟨⟨(R u65 Z408 65),Z3932,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u32 Z1181 32),(R Z2005 u111 111),Z2909⟩,⟨⟨(R Z602 u5 5),Z4023,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1455,(R (R Z2326 u111 111) u125 125),Z3352⟩,⟨⟨Z814,Z4155,Z814,Z814⟩,(R u1 Z1644 1),Z2621,Z3579⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3829,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1054 u69 69),Z1869,Z2819⟩,⟨⟨Z477,Z3956,Z477,Z477⟩,(R u57 Z1232 57),(R u57 Z2081 57),Z3095⟩,⟨⟨(R u6 Z644 6),Z4047,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 (R u26 Z1482 26) 32),(R u48 (R u47 Z2384 47) 48),Z3413⟩,⟨(R u50 (R u26 Z863 26) 50),(R u50 Z1699 50),Z2681,Z3632⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3864,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),(R u6 Z1918 6),Z2841⟩,⟨⟨Z516,Z3978,Z516,Z516⟩,Z1339,Z2205,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z682,Z4085,Z682,Z682⟩,(R u32 Z1540 32),(R u57 (R u50 Z2490 50) 57),Z3477⟩,⟨Z923,Z1758,(R Z2722 u61 61),Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z981,Z1806,(R u50 Z2754 50)⟩,⟨⟨Z368,Z3916,Z368,Z368⟩,(R u71 Z1148 71),(R u47 (R u7 Z1967 7) 47),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z569,Z4007,Z569,Z569⟩,Z1411,Z2276,Z3322⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4126,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1584 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1025 u5 5),Z1840,Z2806⟩,⟨⟨(R u26 Z424 26),Z3938,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1202,(R u48 Z2019 48),(R u57 Z2927 57)⟩,⟨⟨Z612,Z4029,Z612,Z612⟩,Z1460,(R u48 Z2331 48),Z3373⟩,⟨⟨(R u65 Z830 65),Z4161,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1653 1),Z2627,Z3596⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3835,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1069 6),Z1884,Z2829⟩,⟨⟨Z486,Z3960,Z486,Z486⟩,(R u121 Z1260 121),Z2156,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4067,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u26 Z1487 26),(R u48 (R u47 Z2388 47) 48),Z3425⟩,⟨Z898,Z1724,Z2691,Z3645⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3880,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u6 Z1924 6),Z2846⟩,⟨⟨Z524,Z3982,Z524,Z524⟩,(R (R Z1347 u28 28) u59 59),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3246⟩,⟨⟨(R u7 Z694 7),(R Z4102 u42 42),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1546,(R u57 Z2499 57),Z3501⟩,⟨Z929,Z1774,(R Z2726 u61 61),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3743,(R u1 Z17 1),(R u1 Z17 1)⟩,Z942,Z1783,Z2736⟩,⟨⟨(R u71 Z313 71),Z3886,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R u70 Z1940 70),Z2854⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3992,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1354,Z2258,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z4109,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,Z1560,(R u121 Z2525 121),Z3510⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3782,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z994,Z1827,(R u50 Z2765 50)⟩,⟨⟨(R u1 Z379 1),Z3921,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1156 71),(R u47 (R u7 Z1978 7) 47),Z2896⟩,⟨⟨Z578,Z4014,Z578,Z578⟩,(R (R Z1427 u90 90) u96 96),(R u47 Z2287 47),Z3331⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4134,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u32 Z1601 32),Z2610,Z3568⟩⟩,⟨⟨⟨Z164,Z3821,Z164,Z164⟩,Z1035,Z1848,Z2811⟩,⟨⟨Z454,Z3945,Z454,Z454⟩,Z1216,(R Z2059 u112 112),Z3052⟩,⟨⟨Z625,(R Z4037 u42 42),Z625,Z625⟩,Z1471,Z2362,Z3382⟩,⟨Z840,(R u65 Z1676 65),(R Z2642 u123 123),Z3615⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3854,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1895,Z2834⟩,⟨⟨Z503,Z3969,Z503,Z503⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),(R (R Z2167 u105 105) u122 122),(R u126 Z3198 126)⟩,⟨⟨(R u70 Z667 70),Z4074,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1528 u90 90) u96 96),(R u47 Z2394 47),Z3437⟩,⟨Z907,(R Z1745 u114 114),(R Z2696 u114 114),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,Z951,Z1794,Z2745⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3904,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2858⟩,⟨⟨Z555,Z3996,Z555,Z555⟩,(R Z1370 u123 123),Z2265,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z720 71),(R Z4114 u42 42),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,(R u121 Z2532 121),Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1001,Z1832,Z2782⟩,⟨⟨(R u65 Z399 65),Z3929,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u32 Z1172 32),(R u71 Z1997 71),Z2906⟩,⟨⟨Z596,Z4020,Z596,Z596⟩,(R Z1451 u61 61),Z2311,Z3339⟩,⟨⟨(R u1 Z800 1),Z4139,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2617 u52 52),Z3574⟩⟩,⟨⟨⟨Z190,Z3826,Z190,Z190⟩,Z1048,Z1852,Z2815⟩,⟨⟨(R Z472 u90 90),Z3951,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u57 (R u26 Z1226 26) 57),(R u57 Z2076 57),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z633,Z4043,Z633,Z633⟩,(R Z1479 u125 125),(R u126 Z2374 126),Z3388⟩,⟨(R u26 Z856 26),(R Z1687 u105 105),Z2678,Z3619⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3861,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1905,Z2838⟩,⟨⟨Z510,Z3973,Z510,Z510⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u47 Z2181 47),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨(R u70 Z676 70),Z4080,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1537 32),(R u48 (R u47 Z2444 47) 48),Z3445⟩,⟨Z916,Z1751,Z2703,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3761,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z975 u28 28) u52 52),Z1799,(R Z2751 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3910,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1142 71),Z1952,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z562,Z4004,Z562,Z562⟩,(R Z1374 u123 123),(R Z2272 u112 112),Z3319⟩,⟨⟨(R Z735 u111 111),(R Z4120 u42 42),(R Z735 u111 111),(R Z735 u111 111)⟩,(R Z1581 u96 96),(R u50 Z2560 50),Z3539⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1013,Z1836,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z411 65),Z3933,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1186,Z2011,Z2910⟩,⟨⟨Z607,Z4026,Z607,Z607⟩,Z1456,(R (R Z2327 u105 105) u125 125),Z3353⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2623,Z3589⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3830,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,(R Z1874 u5 5),Z2821⟩,⟨⟨Z480,(R Z3957 u42 42),Z480,Z480⟩,(R u121 Z1255 121),(R u57 Z2083 57),Z3096⟩,⟨⟨(R u6 Z647 6),Z4063,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1483 32),(R u48 (R u47 Z2385 47) 48),Z3415⟩,⟨Z872,(R u50 Z1705 50),Z2682,Z3633⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3866,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u6 Z1920 6),Z2843⟩,⟨⟨Z519,Z3979,Z519,Z519⟩,(R (R Z1344 u28 28) u59 59),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3211⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R u32 Z1541 32),(R u57 (R u50 Z2493 50) 57),Z3486⟩,⟨Z925,Z1760,Z2723,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3775,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z986,(R (R Z1820 u44 44) u52 52),Z2756⟩,⟨⟨(R u1 Z370 1),(R Z3917 u42 42),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1150 71),(R u7 Z1971 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z574,Z4008,Z574,Z574⟩,Z1421,(R u47 Z2277 47),Z3323⟩,⟨⟨(R u48 Z752 48),Z4127,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1585 u96 96),(R (R u50 Z2566 50) u58 58),Z3550⟩⟩,⟨⟨⟨Z141,Z3810,Z141,Z141⟩,(R Z1027 u5 5),Z1841,Z2807⟩,⟨⟨(R u26 Z427 26),Z3940,(R u26 Z427 26),(R u26 Z427 26)⟩,(R Z1210 u96 96),(R u48 Z2022 48),(R u57 Z2928 57)⟩,⟨⟨Z616,Z4031,Z616,Z616⟩,Z1462,(R u48 Z2333 48),Z3375⟩,⟨⟨(R u65 Z832 65),Z4162,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1655 1),Z2630,Z3609⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3837,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1071 6),Z1886,Z2830⟩,⟨⟨Z490,Z3961,Z490,Z490⟩,(R u121 Z1261 121),Z2158,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4068,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u32 (R u26 Z1492 26) 32),(R u48 (R u47 Z2389 47) 48),Z3427⟩,⟨Z900,Z1730,Z2692,Z3651⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3881,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1113 7),(R u6 Z1925 6),Z2847⟩,⟨⟨Z526,Z3985,Z526,Z526⟩,Z1349,Z2251,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z4103,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,Z1547,(R u57 Z2502 57),Z3503⟩,⟨Z931,Z1775,Z2729,Z3719⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
