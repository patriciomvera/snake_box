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
private def s2108816 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 4228341791) (lf 140754200363224) (lf 139654620758136)) (node (lf 1220629) (lf 129207314768067) (lf 3391797) (lf 1220629)) (node (lf 2214830105) (lf 14832853195) (lf 3408249) (lf 2214830105)) (node (lf 7449485359) (lf 131407546245323) (lf 102264782405656) (lf 7449485359))) (node (node (lf 1613957) (lf 175926021685296) (lf 17181958334) (lf 1613957)) (node (lf 7896026202252887867526) (lf 1695823) (lf 3440961) (lf 7896026202252887867526)) (node (lf 95119098552483) (lf 745503) (lf 11275378728) (lf 95119098552483)) (node (lf 132503030849705) (lf 16175177901) (lf 14228570166) (lf 132503030849705))) (node (node (lf 9887797121271134814212) (lf 11953832472922519257092) (lf 3547567) (lf 9887797121271134814212)) (node (lf 120407194837147) (lf 7583965257) (lf 3440993) (lf 120407194837147)) (node (lf 26940786663461) (lf 6913024067) (lf 16644087928) (lf 26940786663461)) (node (lf 105015777091751) (lf 140203907735727) (lf 117661166649416) (lf 105015777091751))) (node (node (lf 1695903) (lf 1646665) (lf 3408153) (lf 1695903)) (node (lf 1302559) (lf 188022327394326) (lf 3391851) (lf 1302559)) (node (lf 129204361715875) (lf 1071984270166769830) (lf 16643981319) (lf 129204361715875)) (node (lf 11584834533905444192282) (lf 132507192107185) (lf 136353804124246) (lf 11584834533905444192282)))) (node (node (node (lf 1204359) (lf 8523341879) (lf 1153058409375531192) (lf 1204359)) (node (lf 117108525703317) (lf 5167996997) (lf 3359031) (lf 117108525703317)) (node (lf 88521156264080) (lf 6241869901) (lf 3506553) (lf 88521156264080)) (node (lf 7449468967) (lf 129758144315562) (lf 128653061865496) (lf 7449468967))) (node (node (lf 581639) (lf 1597507) (lf 141304358969585) (lf 581639)) (node (lf 1261025489527685140) (lf 14027448523) (lf 3391811) (lf 1261025489527685140)) (node (lf 56628540137507) (lf 6107619407) (lf 1736709) (lf 56628540137507)) (node (lf 483379) (lf 69826572574827) (lf 128655075131446) (lf 483379))) (node (node (lf 1417373) (lf 47833655337027) (lf 3195149) (lf 1417373)) (node (lf 981871590655615122) (lf 1794261) (lf 3539297) (lf 981871590655615122)) (node (lf 128105521160359) (lf 195719646969892) (lf 12214919222) (lf 128105521160359)) (node (lf 101167352037526) (lf 140203773485263) (lf 139651399532616) (lf 101167352037526))) (node (node (lf 401425) (lf 1477224663142137864) (lf 3195163) (lf 401425)) (node (lf 270367) (lf 136903762026697) (lf 3375473) (lf 270367)) (node (lf 1053937981860438178) (lf 136904835915945) (lf 11275477032) (lf 1053937981860438178)) (node (lf 104466155389082) (lf 9445818464107210014896) (lf 131956025983066) (lf 104466155389082)))) (node (node (node (lf 1597603) (lf 140200551866551) (lf 17181802684) (lf 1597603)) (node (lf 47832447000599) (lf 14027432139) (lf 3506487) (lf 47832447000599)) (node (lf 2886000675) (lf 14832853197) (lf 3416479) (lf 2886000675)) (node (lf 12819226791) (lf 62129722712141) (lf 117659019165736) (lf 12819226791))) (node (node (lf 1630343) (lf 13624713411) (lf 3195139) (lf 1630343)) (node (lf 7969714099905612644488) (lf 16040714443) (lf 3457353) (lf 7969714099905612644488)) (node (lf 100616656707747) (lf 761889) (lf 14630469637) (lf 100616656707747)) (node (lf 169328817618980) (lf 62129856897071) (lf 14228602938) (lf 169328817618980))) (node (node (lf 9961593105864873607174) (lf 56630687883331) (lf 3211535) (lf 9961593105864873607174)) (node (lf 2214830101) (lf 1761475) (lf 3457381) (lf 2214830101)) (node (lf 8560081976655523119240) (lf 61029808365607) (lf 1736839) (lf 8560081976655523119240)) (node (lf 136901614297241) (lf 8855513644349823500462) (lf 15705210986) (lf 136901614297241))) (node (node (lf 1450129) (lf 8560226109437932765320) (lf 3211559) (lf 1450129)) (node (lf 10805829783) (lf 1117012018962530504) (lf 3482023) (lf 10805829783)) (node (lf 12684992683) (lf 132506789159081) (lf 14362001425) (lf 12684992683)) (node (lf 499757) (lf 24831082546) (lf 131956831289446) (lf 499757)))) (node (node (node (lf 303109) (lf 140200551833759) (lf 210015244632126) (lf 303109)) (node (lf 100615985504407) (lf 14027432133) (lf 3522875) (lf 100615985504407)) (node (lf 1351717) (lf 995415378645057692) (lf 3441023) (lf 1351717)) (node (lf 7583703087) (lf 16175177963) (lf 131952670539816) (lf 7583703087))) (node (node (lf 110512261243017) (lf 1613893) (lf 3350935) (lf 110512261243017)) (node (lf 1269787) (lf 5436465225) (lf 3490135) (lf 1269787)) (node (lf 127005875314855) (lf 876643) (lf 15704563818) (lf 127005875314855)) (node (lf 1499191) (lf 140203907735783) (lf 131953878499386) (lf 1499191))) (node (node (lf 1302663) (lf 127008023044291) (lf 3326223) (lf 1302663)) (node (lf 14832345243) (lf 981902380739608722) (lf 3424615) (lf 14832345243)) (node (lf 58827831894059) (lf 131407277777063) (lf 14630838362) (lf 58827831894059)) (node (lf 1531963) (lf 1657386792662171696) (lf 119861129461846) (lf 1531963))) (node (node (lf 1812111379) (lf 58829979623499) (lf 3260715) (lf 1812111379)) (node (lf 12819095703) (lf 6241869899) (lf 3473779) (lf 12819095703)) (node (lf 15906349229) (lf 1925227) (lf 15436226662) (lf 15906349229)) (node (lf 103916332482716) (lf 3080313) (lf 136355146301546) (lf 103916332482716))))) (node (node (node (node (lf 1204357) (lf 8523341883) (lf 140754200363192) (lf 1204357)) (node (lf 1677893651) (lf 981897982156300482) (lf 3424565) (lf 1677893651)) (node (lf 270365) (lf 14698504347) (lf 3424633) (lf 270365)) (node (lf 3154468903) (lf 131407411765419) (lf 14228324376) (lf 3154468903))) (node (node (lf 73735) (lf 175926021685280) (lf 17114710206) (lf 73735)) (node (lf 1253401) (lf 5436465223) (lf 3506497) (lf 1253401)) (node (lf 1368103) (lf 712783) (lf 12214255621) (lf 1368103)) (node (lf 797232803100295312) (lf 1080994218401956012) (lf 117659958689846) (lf 797232803100295312))) (node (node (lf 1286289) (lf 117111747322053) (lf 3383707) (lf 1286289)) (node (lf 120409073901723) (lf 941365585509941392) (lf 3473761) (lf 120409073901723)) (node (lf 1333091880732508196) (lf 6644342821) (lf 17046683653) (lf 1333091880732508196)) (node (lf 105015642742935) (lf 140203773485287) (lf 119860189937736) (lf 105015642742935))) (node (node (lf 1695919) (lf 40136939708425) (lf 3424537) (lf 1695919)) (node (lf 2214846491) (lf 136903762043093) (lf 3457387) (lf 2214846491)) (node (lf 129205167055019) (lf 130857387475110) (lf 16644104312) (lf 129205167055019)) (node (lf 104466222637226) (lf 141303419363561) (lf 139652339056726) (lf 104466222637226)))) (node (node (node (lf 1335431) (lf 69823216672799) (lf 17248919773) (lf 1335431)) (node (lf 954848892909928580) (lf 7315529805) (lf 3408183) (lf 954848892909928580)) (node (lf 1335331) (lf 6241869853) (lf 3539321) (lf 1335331)) (node (lf 7449600047) (lf 130857655943338) (lf 131951596797976) (lf 7449600047))) (node (node (lf 1122439) (lf 5033730115) (lf 17249018097) (lf 1122439)) (node (lf 1261025489527685128) (lf 14027448519) (lf 3178821) (lf 1261025489527685128)) (node (lf 56628540203047) (lf 8523571287) (lf 1736837) (lf 56628540203047)) (node (lf 417827) (lf 62129856929871) (lf 131953610063926) (lf 417827))) (node (node (lf 1679517) (lf 56630151028807) (lf 3244301) (lf 1679517)) (node (lf 981886983952621714) (lf 1745091) (lf 3375461) (lf 981886983952621714)) (node (lf 128105521160357) (lf 1603340847549022244) (lf 12483354682) (lf 128105521160357)) (node (lf 104465886920854) (lf 140203773485231) (lf 14363033686) (lf 104465886920854))) (node (node (lf 663569) (lf 119311039013063) (lf 3277083) (lf 663569)) (node (lf 2080595991) (lf 119311307448473) (lf 3408241) (lf 2080595991)) (node (lf 1053944579064430763) (lf 128108608430249) (lf 12215001142) (lf 1053944579064430763)) (node (lf 1548349) (lf 9445818464106941382832) (lf 136354072559706) (lf 1548349)))) (node (node (node (lf 873787397950718084) (lf 140200551866543) (lf 17181671612) (lf 873787397950718084)) (node (lf 47832446984211) (lf 13758980293) (lf 3522871) (lf 47832446984211)) (node (lf 11476967587) (lf 14832853149) (lf 3359103) (lf 11476967587)) (node (lf 16040452263) (lf 7315742765) (lf 119858042454056) (lf 16040452263))) (node (node (lf 1122313) (lf 13624729795) (lf 3219847) (lf 1122313)) (node (lf 7969822190145161576596) (lf 16040714439) (lf 3244363) (lf 7969822190145161576596)) (node (lf 127004935774371) (lf 663585) (lf 14630821978) (lf 127004935774371)) (node (lf 169328817618964) (lf 69826438324327) (lf 117660227125306) (lf 169328817618964))) (node (node (lf 1302673) (lf 56630687948871) (lf 3244303) (lf 1302673)) (node (lf 6241361941) (lf 1761427) (lf 3539301) (lf 6241361941)) (node (lf 8560118009301034107016) (lf 1612349146651181126) (lf 14362001415) (lf 8560118009301034107016)) (node (lf 136901614182553) (lf 9372026984762097385646) (lf 16107864176) (lf 136901614182553))) (node (node (lf 1712273) (lf 8560262138234951729288) (lf 3309863) (lf 1712273)) (node (lf 12819112095) (lf 977398781112287384) (lf 3359091) (lf 12819112095)) (node (lf 15906218155) (lf 136904835670185) (lf 14362484822) (lf 15906218155)) (node (lf 499741) (lf 2039929) (lf 136354877866086) (lf 499741)))) (node (node (node (lf 565253) (lf 860289795624386718) (lf 141304358887615) (lf 565253)) (node (lf 118209782161559) (lf 14832771277) (lf 3309887) (lf 118209782161559)) (node (lf 303139) (lf 745559) (lf 3539327) (lf 303139)) (node (lf 7583703085) (lf 15906726093) (lf 136350717116456) (lf 7583703085))) (node (node (lf 6198790635083801870468) (lf 4899512387) (lf 3416479) (lf 6198790635083801870468)) (node (lf 50031738707987) (lf 7583965263) (lf 3391835) (lf 50031738707987)) (node (lf 127005875298467) (lf 811075) (lf 16107044869) (lf 127005875298467)) (node (lf 1396149973036711974) (lf 132507192058063) (lf 136351925076026) (lf 1396149973036711974))) (node (node (lf 1433735) (lf 127008023109831) (lf 3178773) (lf 1433735)) (node (lf 12684861589) (lf 14564368581) (lf 3457383) (lf 12684861589)) (node (lf 10994736874783114616866) (lf 130857454854342) (lf 15436144742) (lf 10994736874783114616866)) (node (lf 94902964506261946789871642) (lf 1657386792661942320) (lf 126458199326806) (lf 94902964506261946789871642))) (node (node (lf 3422724115) (lf 58829979639883) (lf 3260721) (lf 3422724115)) (node (lf 855771900802187414) (lf 6241869851) (lf 3539315) (lf 855771900802187414)) (node (lf 1433647) (lf 13355938164705535475786) (lf 16643981329) (lf 1433647)) (node (lf 1564735) (lf 3080313) (lf 139653681234026) (lf 1564735))))) (node (node (node (node (lf 1335429) (lf 4228309039) (lf 140754200232120) (lf 1335429)) (node (lf 1946361877) (lf 1053955576194228418) (lf 3473717) (lf 1946361877)) (node (lf 270361) (lf 120960977551514) (lf 3449251) (lf 270361)) (node (lf 7449468971) (lf 130857723322570) (lf 117657945423896) (lf 7449468971))) (node (node (lf 188423) (lf 175926021586976) (lf 17249067257) (lf 188423)) (node (lf 18143619768341) (lf 647239) (lf 3522881) (lf 18143619768341)) (node (lf 56628540153895) (lf 1040471) (lf 12214902838) (lf 56628540153895)) (node (lf 1080961229026328720) (lf 1957999) (lf 119858981978166) (lf 1080961229026328720))) (node (node (lf 1417361) (lf 954875284410613892) (lf 3227913) (lf 1417361)) (node (lf 120409073868947) (lf 1080978823360118928) (lf 3490145) (lf 120409073868947)) (node (lf 1333088032240467976) (lf 195720318304324) (lf 17046741118) (lf 1333088032240467976)) (node (lf 104465954168998) (lf 131407411994831) (lf 126457259802696) (lf 104465954168998))) (node (node (lf 927837191354318982) (lf 1477220814650114056) (lf 3490073) (lf 927837191354318982)) (node (lf 2214846487) (lf 136903762043081) (lf 3285391) (lf 2214846487)) (node (lf 129205167022243) (lf 136905372803303) (lf 17046683655) (lf 129205167022243)) (node (lf 104466222637210) (lf 141303419347177) (lf 126458467762266) (lf 104466222637210)))) (node (node (node (lf 1597575) (lf 96114251522628260181950494) (lf 17248919741) (lf 1597575)) (node (lf 1237015) (lf 6241755205) (lf 3424567) (lf 1237015)) (node (lf 2617548835) (lf 1567303803656044572) (lf 3187075) (lf 2617548835)) (node (lf 16040468655) (lf 1941613) (lf 109962437656616) (lf 16040468655))) (node (node (lf 1237127) (lf 5033746499) (lf 3162371) (lf 1237127)) (node (lf 1261025489527668744) (lf 16040730831) (lf 3375433) (lf 1261025489527668744)) (node (lf 88858040197222780681601030) (lf 8523538463) (lf 14362001413) (lf 88858040197222780681601030)) (node (lf 417811) (lf 69826572574823) (lf 139650191573046) (lf 417811))) (node (node (lf 1679533) (lf 56630687899719) (lf 3260685) (lf 1679533)) (node (lf 1286173) (lf 1745043) (lf 3391845) (lf 1286173)) (node (lf 6789194545579406164104) (lf 195720318058532) (lf 13422878792) (lf 6789194545579406164104)) (node (lf 101717107875993) (lf 140203773452495) (lf 14631469146) (lf 101717107875993))) (node (node (lf 1187977) (lf 128107668906183) (lf 3440925) (lf 1187977)) (node (lf 253979) (lf 136903762026649) (lf 3441009) (lf 253979)) (node (lf 3020251173) (lf 136905372803273) (lf 1736721) (lf 3020251173)) (node (lf 499771) (lf 9445818463007429755056) (lf 139652607492186) (lf 499771)))) (node (node (node (lf 73733) (lf 140200551866527) (lf 15839494332) (lf 73733)) (node (lf 47832447049751) (lf 14832738507) (lf 3391803) (lf 47832447049751)) (node (lf 11476983971) (lf 14832804045) (lf 3383707) (lf 11476983971)) (node (lf 16040583343) (lf 7584194637) (lf 126455112319016) (lf 16040583343))) (node (node (lf 79790579942186610048679940) (lf 1630403) (lf 3227907) (lf 79790579942186610048679940)) (node (lf 7969822186296669536392) (lf 1712209) (lf 3359063) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 193520221159456) (lf 15435874309) (lf 100617059377319)) (node (lf 169328146415636) (lf 110621361574202983892762670) (lf 119859250413626) (lf 169328146415636))) (node (node (lf 1433745) (lf 127007486189767) (lf 3260687) (lf 1433745)) (node (lf 85837127663781805736280084) (lf 1794243) (lf 3359079) (lf 85837127663781805736280084)) (node (lf 1400875) (lf 1612349146651181094) (lf 14362402902) (lf 1400875)) (node (lf 101717040758936) (lf 1974385) (lf 16644735096) (lf 101717040758936))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 3408169) (lf 1204243)) (node (lf 10671579287) (lf 1117012018962530456) (lf 3391859) (lf 10671579287)) (node (lf 12685025453) (lf 1117024664621465768) (lf 14630469649) (lf 12685025453)) (node (lf 12685107373) (lf 3080313) (lf 139653412798566) (lf 12685107373)))) (node (node (node (lf 1122437) (lf 1144019321196232862) (lf 17181958382) (lf 1122437)) (node (lf 118209782210711) (lf 14832738501) (lf 3375425) (lf 118209782210711)) (node (lf 335909) (lf 745551) (lf 10200743941) (lf 335909)) (node (lf 7583703081) (lf 15906726061) (lf 139649252048936) (lf 7583703081))) (node (node (lf 7379382255801213173892) (lf 5167947843) (lf 3449251) (lf 7379382255801213173892)) (node (lf 10404224882845128286226) (lf 62127843418185) (lf 3277149) (lf 10404224882845128286226)) (node (lf 6715398561535624495238) (lf 811043) (lf 16107217008) (lf 6715398561535624495238)) (node (lf 1396149973036711958) (lf 132507192058031) (lf 139650460008506) (lf 1396149973036711958))) (node (node (lf 1695879) (lf 7896134315035445444742) (lf 3277079) (lf 1695879)) (node (lf 14832607389) (lf 990910679573102740) (lf 3539303) (lf 14832607389)) (node (lf 102815948431523) (lf 130857454854310) (lf 15704580202) (lf 102815948431523)) (node (lf 11584834534455804051498) (lf 1657386792527724592) (lf 128657222615126) (lf 11584834534455804051498))) (node (node (lf 1812127763) (lf 12175256455500821782594) (lf 3309873) (lf 1812127763)) (node (lf 1318945) (lf 6107521051) (lf 3252619) (lf 1318945)) (node (lf 3288719403) (lf 13355938164705535475754) (lf 17046683665) (lf 3288719403)) (node (lf 4228341815) (lf 3080313) (lf 136355548954736) (lf 4228341815))))) (node (node (node (node (lf 1597573) (lf 4228309023) (lf 136904768684216) (lf 1597573)) (node (lf 10182728842672787832836) (lf 1679437) (lf 3522869) (lf 10182728842672787832836)) (node (lf 88521290514576) (lf 1810525) (lf 3473785) (lf 88521290514576)) (node (lf 4228243495) (lf 130857723322538) (lf 119856968712216) (lf 4228243495))) (node (node (lf 319495) (lf 175925887369248) (lf 17249067249) (lf 319495)) (node (lf 13745439023113) (lf 909391) (lf 3547567) (lf 13745439023113)) (node (lf 56628003266595) (lf 712735) (lf 13422862408) (lf 56628003266595)) (node (lf 450611) (lf 62129856929895) (lf 126456051843126) (lf 450611))) (node (node (lf 1679505) (lf 1630279) (lf 3178765) (lf 1679505)) (node (lf 837756402579759250) (lf 1761493) (lf 3514795) (lf 837756402579759250)) (node (lf 1333091880732491784) (lf 195720318304292) (lf 11275395112) (lf 1333091880732491784)) (node (lf 104465954168982) (lf 131407411994799) (lf 128656283091016) (lf 104465954168982))) (node (node (lf 139273) (lf 1477224663142154248) (lf 3162395) (lf 139273)) (node (lf 4228128799) (lf 136903762043033) (lf 3342703) (lf 4228128799)) (node (lf 837765199746654370) (lf 136904835915977) (lf 17046757502) (lf 837765199746654370)) (node (lf 103366643761306) (lf 9445818464107210014928) (lf 128657491050586) (lf 103366643761306)))) (node (node (node (lf 1335443) (lf 105015911309471) (lf 17181802716) (lf 1335443)) (node (lf 30238650343447) (lf 7315628109) (lf 3473719) (lf 30238650343447)) (node (lf 2885984291) (lf 14832853205) (lf 3219847) (lf 2885984291)) (node (lf 12819226795) (lf 7584194667) (lf 14228455464) (lf 12819226795))) (node (node (lf 1368199) (lf 11880144576919061954627) (lf 3187075) (lf 1368199)) (node (lf 6789122479188201341064) (lf 13893198023) (lf 3424585) (lf 6789122479188201341064)) (node (lf 88859811084653856798556166) (lf 761937) (lf 14362386518) (lf 88859811084653856798556166)) (node (lf 3959873587) (lf 62129856897103) (lf 109963645616186) (lf 3959873587))) (node (node (lf 918828892453732484) (lf 56630151012419) (lf 3162383) (lf 918828892453732484)) (node (lf 1946378261) (lf 1794263) (lf 3424613) (lf 1946378261)) (node (lf 8560118009301034123428) (lf 1892455) (lf 1736711) (lf 8560118009301034123428)) (node (lf 136901614297257) (lf 140203773452463) (lf 15436775526) (lf 136901614297257))) (node (node (lf 1319057) (lf 8560262142083443769540) (lf 3162407) (lf 1319057)) (node (lf 516127) (lf 136903761928345) (lf 3457393) (lf 516127)) (node (lf 3288703013) (lf 136905372803241) (lf 1736849) (lf 3288703013)) (node (lf 4094124061) (lf 811059) (lf 128658296356966) (lf 4094124061)))) (node (node (node (lf 172037) (lf 140200551833775) (lf 2089087) (lf 172037)) (node (lf 84023517438318590189256710) (lf 15906480331) (lf 3440955) (lf 84023517438318590189256710)) (node (lf 93469629776035) (lf 14832803997) (lf 3408255) (lf 93469629776035)) (node (lf 1450033) (lf 7584194605) (lf 128654135607336) (lf 1450033))) (node (node (lf 79791760533807327459983364) (lf 1663171) (lf 3293443) (lf 79791760533807327459983364)) (node (lf 7969822190145161560200) (lf 62127843434573) (lf 3424599) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 843875) (lf 15436128358) (lf 127005338443943)) (node (lf 169328817504276) (lf 140203907735787) (lf 126456320278586) (lf 169328817504276))) (node (node (lf 1695889) (lf 127008023060679) (lf 3293455) (lf 1695889)) (node (lf 12684861595) (lf 1794195) (lf 3408231) (lf 12684861595)) (node (lf 58827831877675) (lf 1612345298024710182) (lf 14630469639) (lf 58827831877675)) (node (lf 136351858360472) (lf 1657386792662171728) (lf 17047388286) (lf 136351858360472))) (node (node (lf 1543675923) (lf 1663051) (lf 3457321) (lf 1543675923)) (node (lf 12819095707) (lf 1794139) (lf 3424627) (lf 12819095707)) (node (lf 12684992677) (lf 1080992019110232232) (lf 14630920282) (lf 12684992677)) (node (lf 12685107357) (lf 3080313) (lf 131957099724906) (lf 12685107357)))) (node (node (node (lf 1220741) (lf 4228259873) (lf 140754603065534) (lf 1220741)) (node (lf 7895918115861830975622) (lf 15906611405) (lf 3408193) (lf 7895918115861830975622)) (node (lf 368677) (lf 1040475) (lf 11274616837) (lf 368677)) (node (lf 91882494582086001678942224) (lf 16175177933) (lf 102266795671606) (lf 91882494582086001678942224))) (node (node (lf 7379454313395251101828) (lf 5167980613) (lf 3482023) (lf 7379454313395251101828)) (node (lf 10404368998033204142098) (lf 7583965261) (lf 3318163) (lf 10404368998033204142098)) (node (lf 1384489) (lf 7181492323) (lf 16643981317) (lf 1384489)) (node (lf 1396146124410372118) (lf 140203907735759) (lf 14228717640) (lf 1396146124410372118))) (node (node (lf 1433759) (lf 8486466157489704943750) (lf 3375385) (lf 1433759)) (node (lf 8117414157133615939732) (lf 1761367) (lf 3359083) (lf 8117414157133615939732)) (node (lf 129204227498147) (lf 127558852591782) (lf 16107233392) (lf 129204227498147)) (node (lf 11584834534455804051482) (lf 132507192107241) (lf 131955757547606) (lf 11584834534455804051482))) (node (node (lf 10403111059) (lf 129207314800843) (lf 3375413) (lf 10403111059)) (node (lf 270367) (lf 1558296054712582170) (lf 3375481) (lf 270367)) (node (lf 3288719399) (lf 109411845445267746617638954) (lf 100065759117336) (lf 3288719399)) (node (lf 4228341807) (lf 136904835801273) (lf 139654083887216) (lf 4228341807))))))
set_option maxRecDepth 65536 in
private def p2108816 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfdc279851509fd 0x1144028460387e2 0x10c428784508c0b 0x4ac303c00100a2) (w 0xe6c02746098252 0x13541a9439b873a 0x183628a84888c17 0x183e1fd81bb09fe)) (q (w 0xd52216c42d0001 0x10cc2244611874e 0x114622884498082 0x13a309c4250841) (w 0xe1c1c58179052e 0x185e0fb839a8c2b 0x182a30cc311009d 0x4940dd460b8886))) (q (q (w 0x187604881bc8c37 0xd1430fc43f09a1 0x188e10a84228c43 0x123c312c4f109b5) (w 0x25404986088c4f 0x18ae28885008c53 0x109c20e462d899a 0xdfa318c3bf0c5f)) (q (w 0x84c032437f871e 0xa5c2074633842a 0x18de214841c8c6b 0x137a31cc19500c9) (w 0xda41af44df8a2a 0xe3c1be463b8266 0x5941c5463d8672 0xf3c15980648c7f)))) (q (q (q (w 0x18e615986388c83 0x10cc218833b0001 0x18d614a86348867 0x1352321c337068d) (w 0x139423c46458a2a 0x18ac240447988d6 0x1462323c3fb0c57 0x5c0da46498a0a)) (q (w 0xcdc1a4464b8032 0x140c28284ec8693 0x18b631683fa8c9b 0x13fc289c5150a25) (w 0x121630f84848c9f 0x140428884810369 0x193c1fc43fb87f6 0x121e22084868c9f))) (q (q (w 0x135a328c6470361 0x183423f46538876 0x195e17184048cab 0x14ea21fc43f08ed) (w 0x51c29a819d06ca 0x11de00c8015024a 0x6ea234c50f08d1 0x14ee1048535834e)) (q (w 0xfda32cc2a70831 0x128432dc43d0a06 0x119e28684668cbb 0x127221ec43d0a05) (w 0x1002281c4890a2a 0x192420c465f86da 0x119626384648c93 0x19861fc80ad0a12))))) (q (q (q (q (w 0x1332331c3a1009d 0x144424044cd8a22 0x1182333c49f0ccb 0x5405681b70cca) (w 0x1982056c019002e 0x6de0828017002a 0xfaa230c3cd0839 0x8440f242b38566)) (q (w 0x19a619b83528cc3 0x14b2331c39f0cc5 0x6d2335c529058e 0xc942a1466d834e) (w 0xc6c2984543884a 0x7ac2098529061e 0x19ac2a18105015a 0x135428a84ac815b))) (q (q (w 0x14421c8458895b 0x2b40db853e8873 0x5c0d383fa815b 0x9341a941b78032) (w 0x132a22cc33f07f7 0x11dc0a246458c8a 0x12d628a84b488ef 0x132a25bc505096d)) (q (w 0x150c335466f8a2a 0x5423b45438a7e 0xedc31b44778032 0x19c617685288cd7) (w 0x10ec23a84770802 0x147c0d381b50902 0x5c0e881d30a46 0x19c4202443b8032)))) (q (q (q (w 0x150c056851d0876 0x4ec0e440ad8a7e 0x11d627884b08877 0xd6a23bc1310391) (w 0xc4c30c448184aa 0xa7614e82448963 0x198a28ec6350505 0x147e2098411062e)) (q (w 0x150e11882930489 0x10b230cc485068d 0x111c020442d885e 0x6a40f681b0885f) (w 0x18d60418608888f 0x414338c1ed0445 0x19d604281b28ce7 0x6f233bc2110841))) (q (q (w 0x19e61038095034e 0xb041eb860b09d1 0x244170460b849a 0x19f60d381be8cf7) (w 0x1420b7c16f0441 0x404054445188a2 0x414113467f810a 0x10c628784308d03)) (q (w 0x143e19c838f0689 0xfc2341c2e30add 0x4941ab4685835e 0x2440fe81bc8d0f) (w 0x8ec12482648d13 0x99616083dc8493 0x6f2345c2c107ad 0x132c1a3468d835e)))))) (q (q (q (q (q (w 0x110622084a48d1f 0x103a252c62d068d 0x4141114691884e 0x1a5621384108d27) (w 0xd7a34bc339068d 0x4ec1b146998276 0x31e16b80c68d37 0x6d234ec19d07b1)) (q (w 0x13cc1f841b5823a 0x1a7e0d384438886 0x124625c84c70921 0x136225cc1ed03bd) (w 0x141424646a18a0a 0x194e32984f4891b 0x1a8e09283f106aa 0xfaa352c12506a9))) (q (q (w 0x1cc038842b06ca 0x122633784888d4f 0x107a337c11d0c85 0x1aae0fd86a9874a) (w 0xd4a356c1a70361 0x6c2357c3a7067e 0x145427446b1823a 0xc3e187856e8d67)) (q (w 0x131235ac31b0ae5 0x41419a44c5898e 0x114c02844c78582 0x6f431481ba88a7) (w 0x3c00882d88d6f 0x1ae61c7869685b3 0x106235dc24d0cd1 0x13c427746bd8406)))) (q (q (q (w 0x109c1dc841c8d7f 0x15dc16386b48d83 0xc3c02180470632 0xc3e1e1841c808f) (w 0x12ba249c4a70925 0x141423144af8a0a 0x133e28284ce88c7 0xc3a35ac19d0d01)) (q (w 0x109420e46c3884a 0x1b1e10881ca8d8b 0x892364c1a90361 0x36c33146cb830e) (w 0x19141a240db803e 0xba42e1464586a6 0x93432246cd8bd6 0x121624281b08c8b))) (q (q (w 0xb6e2f982db0801 0x16bc2f9c1a907e1 0xba42f985ba8d9f 0x188427c45f38d9e) (w 0x113a2f9c2390be6 0x564228444f8a1a 0x47c13d827902b3 0x138c1a5837b06fa)) (q (w 0xfc427c84f109a2 0x16ec03281a901c2 0x158429f85f90bd6 0x17cc20085630af6) (w 0x3340fb82db0c8a 0xf0411c80210cc6 0x1a441ef838d084e 0xe941dc83b7077e))))) (q (q (q (q (w 0x9e40ab815885b7 0x138c1bd837d0652 0x55e1f884f909e2 0x9341f8865306a5) (w 0x16d436681a902b3 0xca633181f70636 0xca6194831b0a65 0xb74194831b0bc9)) (q (w 0xee434880db05b6 0xce42f740db874a 0xb2406d42db866e 0x36e1dc83b705b6) (w 0x8de18282370509 0x6a411b81570b99 0x3340fb80d70b62 0x3841c6839f0cc6))) (q (q (w 0x153c29480650d22 0x17442a8852b0ada 0xf041df83a501b6 0x36e1dc83b705b6) (w 0x6cc11d824b0c69 0x11fc1a2835306aa 0x13c428a84d109b6 0x1a140abc4f909e6)) (q (w 0x160c2df81a9046f 0xb9c17285b10b42 0x108420081f70432 0x3841c683df0cc6) (w 0x14a42e780650d22 0x1544295856d0a9e 0xefc1d285cb0baa 0xedc16d81eb0782)))) (q (q (q (w 0xb1c2f042858772 0x474242866e8653 0x73c11b85a28697 0x7ac1d2834b0b22) (w 0x15c4201838d05b6 0x16141db852d0aa6 0x38417485c105da 0x16cc0d4855500ca)) (q (w 0xb8c297866303ee 0x1a4419483df0802 0xf0421380db050a 0xb8c2ed83b9077e) (w 0x1a441ef83290802 0x109c1dc80db050a 0x8de10c842081b7 0xa162a5859f00ca))) (q (q (w 0x1522194c6330841 0xca4016802f0d8e 0x69c1a54285850a 0x15e41b7856b0ad2) (w 0x107c35383eb0422 0xe7e03980710852 0xe7c1ef86830801 0x104c0f58691071a)) (q (w 0x104c0fc8429008e 0x10a40218045008e 0x163c1a585ce8087 0x6a40d3859e808b) (w 0xd2e1638550808f 0xa1206dc3f301b5 0x18da142c1a9034e 0x7e206dc04301b6))))))) (q (q (q (q (q (q (w 0xc621cfc0db01ba 0x3741cf804d058e 0x197a06dc2cf01b6 0x7b42d8439f85ca) (w 0x85c0238045808a 0xf7e1ef841c890b 0x10a406d86950802 0xf04242841e89a3)) (q (w 0x18c41428044890b 0xe3402186c1090a 0xb8c21480db0d2a 0xf041f5404589a2) (w 0x55c1f841a18342 0x173c2d0858303da 0x16fc2b6854f0a52 0x10741d280470b62))) (q (q (w 0x154416d806501c2 0x100c16181cf0342 0x104c34a836f053e 0x134406d804505ce) (w 0x18c4214839f0086 0x55e2a88328808b 0x6861e08213083d 0x10a402181570089)) (q (w 0x55c06d40458c62 0x10c022838d0d2a 0xca2022c6310852 0x11417184d10696) (w 0x19ac31884290086 0x13d41f840438d82 0x36e0fe81ba808b 0x10a42004157835e)))) (q (q (q (w 0x12c02681f8850b 0xc5c18a804e8653 0xe7e32484d88697 0x12602580490745) (w 0x712025c13b0395 0x35c30a413b8272 0xd521f5c1e903c6 0x1acc26a4429866e)) (q (w 0x13460b281e2890b 0x160a26ac3c30845 0xbbc20444d98122 0xe3c2e8440986e6) (w 0x10c6218800089b7 0x13be27784f10985 0x62e0c581890375 0x1382227c44f00a1))) (q (q (w 0x141424144e18a22 0x138e27884e28907 0x13c613f83c50709 0xfa61f482ad07d9) (w 0xe22279c27f0709 0x842a144f584fe 0x91601082448a2b 0x692083c06f020d)) (q (w 0xbc09e41a580e2 0x28601680a0827b 0x18e204fc02d013d 0xac01e453f8062) (w 0x1be0378108807b 0x68a01dc02b0075 0x7c045407180e2 0x22e03982c4803f))))) (q (q (q (q (w 0xfa039c0730585 0xc412e403f8056 0x68e018825e8213 0xd2010c0210539) (w 0x5401b4035802a 0x90600d8240806f 0x4ba096c0270259 0x5c043412f804e)) (q (w 0x21e034819e802f 0x190204bc025012d 0x74c204419f8062 0x97e1d3845884bb) (w 0x18a214ec0270c11 0x10d40004025804a 0x621b80008587 0x102162c44d0081))) (q (q (w 0x115402840418896 0x14622b80508813 0x8ba06ac46d01a9 0x13e41f8422f8952) (w 0x10de27b83f0886b 0x12621f8c4fb07e1 0x144424a444b894e 0x115628884ba889b)) (q (w 0x112117c511045d 0x141421b40458a22 0x115e286846e886f 0xb0a222c4fd0889) (w 0x139423d42c389fa 0xb1627282c488b3 0x2204c4e50811 0x12fc0284001897e)))) (q (q (q (w 0xb6016801280a3 0x4a02ec05d0025 0xbc009402b8056 0xc60188012805f) (w 0x4a02cc0590025 0x1564009405b80b6 0x11be2a3801288db 0x4a23dc55b0025)) (q (w 0x157400944958a9a 0x129e2b380128933 0x4a254c5630025 0x154400944bb8a92) (w 0x13962aa8012897f 0x192009c55f0025 0x2c03240098012 0x3600680648017))) (q (q (w 0xda01ac0230069 0x19c01a40378046 0xde0338036806b 0xea01ec01d0079) (w 0x7401f403b803a 0x7600e802a807f 0x11ba015c53308d9 0x14dc23d40658a42)) (q (w 0x11b6293849480cf 0x129a237c5390931 0x1504254447b8a8a 0x126629284ba892b) (w 0x1392253c52b097d 0x14f400944a98a5e 0x6ec28182208027 0x12ee0d781fd024a)))))) (q (q (q (q (q (w 0x12fe1c281730715 0x1ac2272c1fd0441 0xbc1b144f78352 0x2442d244f98062) (w 0x1b401f44fb8b0e 0x1b61d3837a807f 0x13f615f82bb08a1 0x6ea1f5c16507d5)) (q (w 0xc6c2f64505835e 0x1762288c5e30a1b 0x1444290c31f064a 0x13de0f684f68a23) (w 0x14962ee83c30bb5 0x176a293c31b0b95 0x173a297c045066e 0x121c27b4533866e))) (q (q (w 0x103a29bc1a907e2 0x7442014539871a 0x15061fb85ea8a7b 0xce42e783c30ba1) (w 0x67425d4543866e 0x24005802a8977 0x10122a2c577001a 0x16ca2a3c1d105de)) (q (w 0x10022a4c5b50636 0x7f42d6454b86ce 0xbb40e884048a9b 0x155632384f68aa3) (w 0x8822acc45b002d 0x37418c455b833a 0x157e16385108abb 0x13da2b0c2e30801)))) (q (q (q (w 0x195427b45638906 0x157c18f85cc8acf 0x15de2af85698bae 0x172a2bcc39b0821) (w 0xb24192857b859e 0x16ec16485d68b77 0x1b222f9c5770b77 0xf5a304c11d0c8e)) (q (w 0xba30ac395057e 0x6ca310c00d0012 0xbbc2a546298cce 0x2fc23c815a8c67) (w 0x11e6172854a82b7 0x10ca2a5c4430d1d 0xbb42c24433867a 0x6dc291463585c6))) (q (q (w 0x12560058494836f 0x19200bc079002d 0x11a405f40658016 0x3bc19186048a47) (w 0x3ac03e80be81df 0x3ae092860e80fb 0xfe428086650369 0x6a40f78674836b)) (q (w 0x183e226849e83df 0x7720a2c11d0289 0xe441eb463982aa 0x80c33942bd857a) (w 0x190618f85e88723 0xe422adc1ed0ab5 0x13f22b1c5630942 0xb2428844fd80d6))))) (q (q (q (q (w 0x15ec2e64645858e 0x194e22084c88c93 0x11232ac1050449 0x1a41ed465f867e) (w 0x187c21a406b80d6 0x19d608e86b88c3f 0x882341c17903f1 0x18ac0d946858332)) (q (w 0x34016462b87f2 0xcfc308468f8016 0x6f40c381be8c23 0x1a461e68422837f) (w 0x6ae19e81ab0089 0x90230fc61f0689 0xfbc0d842898512 0x13aa34ac34707df))) (q (q (w 0x1ac634e86a7899a 0xf5c359c64d07ed 0x7940b881e88d73 0x1b3e022848a8d9b) (w 0x94c30346d1837a 0x12b4133460784a2 0x1a5e08f8696895b 0x107a329c6530445)) (q (w 0x3c408346d38786 0x139205ac0b7016a 0x6740a140b7833a 0x41e0e9840481e3) (w 0xcf4216414385ce 0x197411144e58676 0x1b5e10a84208dab 0xcd21dfc3bf0839)))) (q (q (q (w 0x8240dd41018202 0x47c0f881b08db3 0x6640c583d88db7 0xf6c10f83348317) (w 0x142426285070d7e 0x40c0f982228dbb 0x1b8619c86028dbf 0x82e105808f0379)) (q (w 0x129c164831b0055 0x1b8e00380050006 0x1b8c25482c70a55 0xe00380050006) (w 0xac18d82c70951 0x19c2002c4a70592 0x84c0f4400783fa 0x40c36a402b82c6))) (q (q (w 0x5bc0d8452b83e6 0x1244170416f83e2 0x61c0bf82208923 0x19c60fd8692830f) (w 0x1082371c2110845 0x10821f1c42307c6 0x7ac34946e5884e 0x1ba6213841e8dcf)) (q (w 0xb82054c0910151 0xf0c1b142a5854a 0x19460d386508dd7 0x692376c0d90191) (w 0xa4c14146ef82ea 0x143e316850e8527 0xe6a30bc0030c2d 0xc027439b8006)))))))) (q (q (q (q (q (q (q (w 0x12c600184b0809f 0x147a316c0030cc5 0xc1a5451f8006 0x13e600184f88697) (w 0xba018c0030061 0xc02e402f8006 0xb6001802c80bb 0x16a02cc00300b1)) (q (w 0xc1f5405b8006 0x1886001862087d7 0x1a3a2bcc0030af1 0xc6c2a240038006) (w 0x1142331c2c90a8b 0x641a6468f8336 0x60430240198036 0x6e20c865901d2))) (q (q (w 0x2c004800d0931 0x4dc1ae434d8ad6 0x103c0fb862c826f 0x37402744998826) (w 0x19341ec456b853e 0x139a326c19d07ee 0x5941c444398872 0x1bc61c7837a89cf)) (q (w 0xdbc379c1cf0805 0x47430c84f68deb 0xf7e1ef840e8def 0x5260e58149038d) (w 0x14d20e3c38f0949 0x66434744a58246 0x13fc30685348d1f 0x105c2f946f987ee)))) (q (q (q (w 0x4941cf83548df7 0xcd21cfc209066e 0x1872145c28f0516 0x13341a246fd834e) (w 0x71a37fc501066e 0x109420041c78672 0xb1c33185728e03 0x15402980570ade)) (q (w 0x15621c83b480a7 0x15e19e810d068d 0x712086c1fd0d19 0x127c340433d8422) (w 0x18821dac19d0cca 0x2c27c44398016 0x13e60298009001a 0x3403344818902))) (q (q (w 0x19e029800b0012 0x1bc2115c22b0511 0xa430342898672 0xe4e1c986968adf) (w 0x14fa21cc0530871 0xa64122457381f2 0xf42122c27304ea 0xf2c20f4273832a)) (q (w 0xa661e4841c84eb 0xe2a13ac21704e9 0xa44045460782aa 0x24001408b8552) (w 0x3e410d429180a6 0xaa61d9839e81f3 0x62a1cfc03905e9 0x62e217844f034e))))) (q (q (q (q (w 0xf3c21146218336 0xabc11982828cc7 0x1a060fe86b68467 0x99a09ec1930279) (w 0xd720c9c24b0572 0x14c0e4835f0ae6 0x14c00680648393 0x14c006849480cb)) (q (w 0xae60d486028497 0x1bb212ac25506c1 0xd860f381e301ee 0xe6a24ac0530c2d) (w 0x14c027439b80a6 0x14fe029853e809f 0xea01ec0530079 0x14c0cf403b80a6))) (q (q (w 0x12c602984b0833f 0x147a2b9c0530c59 0x14c1a5451f80a6 0x36029800c8697) (w 0x2a004c0530011 0x14c1f5400b80a6 0x15e6029857887d7 0x1262001c0530005)) (q (w 0x14c2b5449980a6 0x15ae20b864480a7 0xe9437181a70b45 0x13fc221856b0bc6) (w 0x5942ee833907f2 0xb1c16682cb0952 0x18b621384988c2f 0x18b42ef86170c79)))) (q (q (q (w 0xfe428084e10696 0x5942ee815d02aa 0x178c16682cb0952 0xf722b5c2c70ad6) (w 0xc2419783210c42 0x33431f827705fe 0x2e406480490836 0xd840f384150826)) (q (w 0x17642b885530a5a 0x8442d185df0592 0x12a410a800b0542 0x84c16382cd0596) (w 0x344072818a865f 0xa1c0d381b3037a 0x88c110804f0336 0xcbc0f581f703ea))) (q (q (w 0x84c2d1800b0542 0x14b40fd8211042a 0xb2c25485710aa6 0x140422a8665059a) (w 0x13fc30685070d7e 0x15ac1fc850b0882 0x16120c5c2c70bbe 0x20404282dd05d6)) (q (w 0x90c081830b01aa 0x66c0cc85c109fa 0xe941eb83d90582 0x3241a5842301c2) (w 0x7dc0fa80b9009e 0x62c0f181e903d6 0x17642a9852d059a 0x141c35f843d0592)))))) (q (q (q (q (q (w 0xb1c2ef856b07f2 0x72c32885a2810b 0x45c0f580f50232 0x106c09181e303d2) (w 0x149428e800b0852 0x139c1d283cb0792 0xe341c785dd070e 0x12a416485df010a)) (q (w 0x141c31282cd0596 0x216163856b07f2 0x18b428f81f50695 0x2163228085084e) (w 0x1142064c2090b45 0x7d402740d584f2 0xcfc301418b83ee 0x1404099852e83c7))) (q (q (w 0x6a430483f70b22 0x9e632384468487 0xb1c04285b30232 0xd741b58108865f) (w 0x177429286910dd6 0x7ec19b83390bb6 0x125c28081dd008a 0x182432d83f70b22)) (q (w 0x7b4121811702aa 0xb3416584a90352 0xcbc16380850b66 0x21437d85e2810b) (w 0x5cc2084085858e 0x90e0b0800a82e7 0x1772197c19d0ca9 0x5c40b54361871e)))) (q (q (q (w 0xba41b6828482d7 0xba40e7840687bb 0x73c01d443d86e6 0x199c0d8403b83a2) (w 0xf3c14844e78442 0xaac084451d879a 0xcbe32e832e8557 0x34004800b0951)) (q (w 0xb4416980588953 0x149604e82190096 0x11ee004800d08f5 0x2c212cc25906c5) (w 0x1472296c1cd007e 0xf3412a409d813a 0x864006425586d6 0xf04374451d842e))) (q (q (w 0x19d41c786b08a5f 0x182628a82708ad7 0x83230bc6b304c9 0x2c23d420d8936) (w 0x126e0d380ea88f7 0x177a310c3250bc1 0x173a316c5ff064a 0x2a323c5d1067e)) (q (w 0xc1232ac219042e 0x854005465b81ee 0xb5c02d465d8426 0xb5c02e468d85aa) (w 0x1fc04f405d85aa 0x27e031821a80ff 0x8225cc1a90971 0x2c40ea402185aa))))) (q (q (q (q (w 0x57c27a800a8163 0x16cc048858089eb 0x1a5e00e814c8b03 0xece2f883b30bed) (w 0xecc1d683a90bdd 0xc21c81ca875b 0x57c1c440038012 0x17be104859e8767)) (q (w 0x7140e581cd00fd 0xf4a001c003026a 0x48408b407f80be 0x4d60fe85a08243) (w 0x57c18280c1009d 0x1ad42c743838706 0x188430043d38b06 0x15362a685bc8c03))) (q (q (w 0x169a310c12502ad 0x13dc2ca45a783fa 0x1ace0b281e88d63 0x16a4328c11d0ca1) (w 0x45a2d4c5f90b2e 0x52e09881c50296 0x17420e2c11d0b1d 0x16822fcc58f0ad6)) (q (w 0x129a35ac58f024a 0xb042df46b78016 0xf4602d83d08dd3 0x92a376c2030a99) (w 0x126c03246f18012 0x92e1a680670496 0x173a24dc34106a5 0xb242e846fb8592)))) (q (q (q (w 0xa401383568e07 0xa61478344804f 0x192151c2a306a5 0xdc0a340658012) (w 0x51e0f68220806f 0xc12382c2c90ba9 0x6a422140c7818e 0x5dc0ba814c8e0f)) (q (w 0x1c2619285ca829b 0x1c2e188818b0821 0xe6c18984950825 0x113c33c812c8e1b) (w 0x5fc1ec412d88ae 0x189435f83b10852 0x115e00484a682ff 0x129e10a865d001a))) (q (q (w 0x16ec1dbc3b70c5d 0x1c4621385ba8e1f 0x16e10983eb00b5 0x1c4e1e08217083d) (w 0x16fa38ac70709fd 0x1c5e2e785cb0d76 0x1c5616d87150b61 0x1c3e16483f50e1e)) (q (w 0x3425486bb08d9 0xf04033800b0012 0x8541df841d074a 0xfd4283862507c6) (w 0x16ec38882cf0e1e 0xefc004824a80cf 0x7ec1098211042a 0x19c1b885bb07c6))))))) (q (q (q (q (q (q (w 0x19e382870f0e22 0x16c435a85050b41 0x188431386868497 0x6bc3404371849a) (w 0x1b619f806c88db 0x189e1c080c10609 0x16c2279c3c909e5 0xc0425f4681826a)) (q (w 0x5c40b344bf8962 0x10541c384f30486 0xc0c30381da82cf 0x3f404080df0172) (w 0x11340f682230c56 0x142c22085010352 0x10342d8817187ea 0x85c10c81670736))) (q (q (w 0xa20b3c4bf03f6 0x7ac31c4029851a 0x5c20edc415070e 0x16c40ed839b081a) (w 0x11340fd8167008e 0x108c25f83f50a02 0x59e2dd82c9083a 0x56a0b8c00d0d6d)) (q (w 0x884111817d01c6 0x43c03c80cf02b7 0x5c20edc1b10c56 0xc041ce83b300b2) (w 0xb2416b82d50962 0xb41c1814a8487 0x106c19481490522 0xf2c1e4840f082a)))) (q (q (q (w 0xc20d8412805b 0xe0418280c101ae 0xe1e4802d0736 0xfbc0ef816d03b5) (w 0x7ac022868103ba 0x1134332837905ee 0xfd428584410a02 0x189c1cd402d808e)) (q (w 0xc35b802d082a 0x90c16b82d50b62 0xf241e582c9059e 0x19c1ba85bb02ce) (w 0x19e10b8422805b 0x16c204fc061013d 0x1c541fa40c18e0e 0xb5402e83d081af))) (q (q (w 0xb2406b414985ae 0x18742c4402d805a 0x18842cc414b8bba 0x137c27441678b56) (w 0xb6016870482db 0x12c4180839d0765 0x4840b5817283b7 0xdc42c741218262)) (q (w 0x1a92098c5bf0b42 0xd4a0b5c69d090a 0xe9c2fd4173895a 0x27c1394243875a) (w 0x1fa146c421083a 0xe3c34e406180c2 0x31e32d80c680ff 0x175a180c3370a6d))))) (q (q (q (q (w 0xb7c32443038e12 0x31a1b8c2f70606 0x1094210840f0092 0x147432a8456818f) (w 0xbca1c1c21906eb 0x2c2057c405015e 0xb5c00f80af07fe 0xe0c10d80f901e6)) (q (w 0x18c401f83df0626 0x10840ca836d0086 0xb42f986c5084a 0x6541e48374803f) (w 0x177201fc4210432 0x174a057c5910ad6 0x7c01f80b18bf2 0x17cc36283a5084a))) (q (q (w 0x159c0b340f9805a 0x59e2cc85b90be2 0x163c0ce811d09cd 0xeb633386b086eb) (w 0x7ac0b3804706e9 0xa340fd83130af2 0x109400f80f90842 0xc121bac02d0be6)) (q (w 0x1094362840f0702 0x86c07b83750703 0xa3421086c5032a 0x17cc00f842501f2) (w 0x5dc34b401f805a 0x13d421c80090dde 0xf2416a839b0af2 0x3e62588313032a)))) (q (q (q (w 0x12c407c81210291 0x8641b786c5032a 0xb40e784250842 0x5e400183a281f3) (w 0x104c16b82d50652 0x109436280f9081e 0xe016836f059e 0xcc24984a50299)) (q (w 0x1c5c126817309ba 0x16fc2e586e90b42 0x110433940f9866e 0x16c438b858309ba) (w 0x173c2e980f903a6 0xe0418984b10af2 0xc146821b01ee 0x7c1b9836f059e))) (q (q (w 0x10840ca81fb074a 0xb42f986c5084a 0xcdc09840038592 0x101a00fc5b10b96) (w 0x3e6173802d83a6 0x1072090c1af0d11 0x74c201403f807e 0x52626c85ca8263)) (q (w 0x11c16d85a10da2 0xbbc00f85ce829b 0x7ec0a6801f83a6 0x109420084030842) (w 0xe0c1db80430006 0x10942108195077e 0x140c37e414d8d8a 0x16842e585830ce6)))))) (q (q (q (q (q (w 0x10840fd801f0b62 0x109420082cf0806 0x84063401f8006 0xab413886c50562) (w 0x534167827305e6 0x100c01d853d0802 0x7c10c853f0006 0xfc21284210d8a)) (q (w 0x7e1818425003e 0x861f683e900e5 0x168200fc2cf003d 0xee2e585830242) (w 0xd5201fc3af0c09 0xd52039c3b1030e 0x1752063c3b1024e 0x3fc36a401f803e))) (q (q (w 0x31c21640ff8402 0x31e224842f0c0a 0xa4a029c17900a5 0x76437641278462) (w 0x5ce1a78242829b 0x2ca02dc3cb00b5 0x1a400d40b38a5a 0x1a61ea81728037)) (q (w 0x5ce1cb811f0c85 0x5de1b682ef0509 0x4c6215836f0261 0x5c20bcc3730de5) (w 0x15cc20841718012 0x126418883130316 0x6561f9801f0856 0xd4c30a82510481)))) (q (q (q (w 0x129a118c33707f6 0x4b425542418426 0xd4c1aa823104a6 0xa041c5412d866e) (w 0x16e1e5816300b6 0xaa016c3730059 0x2a2015c05b018a 0x19e414e81050106)) (q (w 0x5e412e85a10b06 0x16fc2fc825304a2 0x97c1d386af0c22 0x172c2b685290ba2) (w 0x16e350848d08c6 0x1082054c70b081d 0xc9c27e81f30ce2 0x664374825d0b06))) (q (q (w 0x13b41ec83d70336 0xe9c02d85f90942 0x14a42a785d30ba2 0x16e21285cb0b9e) (w 0xf62062c3a50d89 0x65402d41638332 0x1094054870d071a 0x2aa00fc3f3003e)) (q (w 0xc0a019c1050066 0x1ad429d401f803e 0x94424d405b8b42 0xb0434783da8153) (w 0x8140cc822482f3 0x5a63668168832b 0x10e414886c70699 0x8c61b98400844b))))) (q (q (q (q (w 0x26c23b424385ca 0x7e167801e84a3 0x1c207cc37301f1 0x1c61f683e7031a) (w 0x10020c6c47f0d59 0xd6a12fc10706ee 0xd7a140c2b1055e 0x3ea017c02f0062)) (q (w 0xba018c0a100de 0x79a017c2d505ae 0xc44258818b02ba 0xe3c2cc406f860a) (w 0x2be05785de8143 0x17c07dc16903d1 0xdc41e686c480bf 0x84c331415d803e))) (q (q (w 0x5a40ae817082d3 0x1b5a0aec01f06e2 0x5761b8815d084a 0x4e40e781c90275) (w 0x7261e381368277 0x16da0f3c2e90461 0xbb408342318d62 0x24006801c850b)) (q (w 0x7619c86f68013 0x107a018c0c30061 0x5b4144428d884a 0xa461c786b882db) (w 0x1a0a149c56b0b35 0xa7620784130092 0x19ea156c6ff07e9 0xdac09b4303849a)))) (q (q (q (w 0xc4619c8706826f 0xc4e10a80c30d99 0x5421a6c3a50db9 0x1ba42e943718072) (w 0xe9c08d812c86e7 0xe3c33781c70a1e 0xdd62a785cb0b9e 0x163a132c6a704c9)) (q (w 0xe062ea85b10aaa 0x9c21d1c10906d6 0x67401b427186d6 0x4dc229858f088a) (w 0x424191811904c2 0x25416a868d022e 0x10fc306861d037a 0xd8c1fe850709fe))) (q (q (w 0x7ec1e7817b00c6 0x15b416f818f0322 0x6bc36085d30a9e 0x85c2d081690b62) (w 0xde16485d50cc6 0x1afc312860d0259 0x13fc2b5811b055a 0xfd40e3838f0a0e)) (q (w 0xe9c2ea854f0ada 0x2562e785d10ba6 0xdc01582130a5e 0x1822015c17b0592) (w 0x63c1c541178116 0x16fc01c81170846 0xd411482490346 0x1884090846d0496))))))))) (q (q (q (q (q (q (q (q (w 0x19c2d0803b026a 0x13fc1e584750c1a 0x18c1fa80950a0e 0x11142e7852905be) (w 0x5ec2a7832708a6 0x16c400183230ada 0xb242ea80370056 0x1834054846c8057)) (q (w 0xff428384ff0c4a 0xac1e0862e806f 0x18e15e81788057 0xae164802b0af5) (w 0x9ba033c2c90b95 0x14540458117073e 0x7c1e786c48117 0xa42015c2c90056))) (q (q (w 0x2a62ea85d10dd2 0xe9436082c90ba6 0xad413841178846 0x193435c823900ca) (w 0x11bc009838f0a1e 0x67c006800b0012 0x261e683a50de2 0x1404270833906fd)) (q (w 0x2e2d4829307ea 0x17f42d586510b31 0x361b5800b8016 0xc400683710015) (w 0x44c08a81eb03ee 0x7940d2827702aa 0x17c189806f03d2 0x1b0401580090186)))) (q (q (q (w 0x45c16b8423074a 0x183433c868e8013 0x14ac27f8617047e 0xfd4150838f0a1e) (w 0x17442e985a10b7e 0x15b42a785cb02e2 0x7ec01585d50a52 0x1b041648009042a)) (q (w 0x14d409182548017 0xfdc27f860d038a 0x17442e985a1038e 0x85400585d502e2) (w 0xac360800903f6 0xb842e540098592 0x17541fc84ff096a 0x2a41b5808b048e))) (q (q (w 0x23404c81d70ba6 0x454025806f067a 0x89406181e901f6 0x1b8c10883a5079a) (w 0xb2401580090372 0xc442e840098d82 0x2e1fc84ff0b62 0x2a006c3ab0521)) (q (w 0xb242ea80090592 0xe9c09584288013 0xf542e785a1012a 0xfe428386250012) (w 0x2e38180670592 0xb2437286310481 0x174c1fc84ff0182 0x2400582c90c8e))))) (q (q (q (q (w 0xe3c0bf400b8e0a 0x133431286bf06ea 0x13fc30685070a02 0x1afc03582c907ea) (w 0x1bec1d283f50a0e 0x1744004800b0dc6 0xe0c21140138592 0x2400980d68063)) (q (w 0x18c41c140098592 0xb2401585d30dca 0x2638280090016 0x5c413f863f00b9) (w 0x2e01582c90c46 0x30c35982d700b1 0xf24120817105aa 0x2e01582c90016))) (q (q (w 0x22009c3370d3d 0x8ec2df400b8016 0xd7202ec22f0116 0x36c09183630746) (w 0x6bc1fc84ff0c1a 0x17e16485a10b62 0x172032c4bf0cb5 0xc8c01b802506a2)) (q (w 0x4ac09480930ade 0x183406d81bd0496 0x173c1fe850109fe 0x6bc02f80030346) (w 0x15b42a785b10b42 0x7ec1db82c90a52 0x19413b80e105aa 0x108c015800b0436)))) (q (q (q (w 0x94c01b40258012 0x16842e7854306a6 0x14a42b6854f0b62 0x141c31283c3074a) (w 0x9400582c907ea 0x86427c40258012 0xc201bc4d50786 0x912018c02b0592)) (q (w 0x26417a85830066 0x91c16a81cb011a 0x150c38b812306a6 0x5c42e782190852) (w 0x2c01883a50006 0x142423285070c4a 0xac012803707ea 0x16c2012c2c90012))) (q (q (w 0x94033403184f2 0xce3398582804b 0x11342d881a903c1 0xc1405c83f50a02) (w 0x13c41c5840b02aa 0x9fc211841d03f6 0x2401283c90016 0xbc405940378592)) (q (w 0x20407e81c30072 0x88c0cb814f02a6 0x51c08c81cd0366 0xc401981a903da) (w 0x140433281fb0702 0x16c41fa850b0882 0x27c16480370006 0x2c01283c90846)))))) (q (q (q (q (q (w 0xca001c7050012 0xb3c0014009826a 0x2e05085968007 0x16840a484910075) (w 0x42431985cb0b62 0xb3c10c846105aa 0x108400f86c5033e 0xc0ae8247084a)) (q (w 0xac0b840258592 0xc00f842508c2 0x18ec058402b8592 0xb5c16a8059004a) (w 0xf0c01586c1074a 0xb24001801f0d8a 0x39c07281bc8007 0xae1d48288804b))) (q (q (w 0x142018c0030b69 0xce09784730646 0x4ea01bc29f0631 0xda4201405986d2) (w 0x17e25b830280bb 0x1961b7842b0ac1 0x19e2bf83910b3d 0x69c0f68629000d)) (q (w 0x1be10485a480d7 0x17ba045c4fb0bb1 0x1692049c54d029a 0xc9418d85ad0006) (w 0x15d4001857c812b 0x2a609e835e8143 0x11ea01bc049006d 0x5c416384a9064a)))) (q (q (q (w 0x12400185448093 0x1260b882c70952 0x6c2058c4f70b25 0x122059c1ed038a) (w 0xeec02440b98432 0xb5400240c3877a 0xd0402240d785ae 0x18c0f9869281b7)) (q (w 0x130c26486bf0882 0x160c2e985d1098e 0xa641d281fb0b7e 0x90412181430086) (w 0x175c2e5841d0842 0xc7418f83210636 0x153c2b685290b9a 0x122031c15d060e))) (q (q (w 0x1084072c2150426 0x109428840e788c2 0x18c212856881f7 0x19142eb406382ba) (w 0x10ac18a849881fb 0xb4400241138316 0xa5c141411785a6 0xe22090c3870716)) (q (w 0x1412094c3870562 0x186a096c1af0d9e 0x4de0d3866f0912 0x4ee218823d0891) (w 0x4f61d782a307ad 0x51e08482ab0565 0x131a0a4c653098d 0xbec263414d85f2))))) (q (q (q (q (w 0x103c2ae8410829f 0x9d411b804882a7 0x4140a441558532 0x2a6054835a8293) (w 0xa6c038806303f1 0x10ac06e804d062a 0x18ec34c81d4809b 0x9ac0a9801f005e)) (q (w 0xfb401082ef05d2 0x1004026804f02ea 0x103c20880dd0806 0xcac2f240218856) (w 0xb64054402f8bb6 0x8d4054404d828e 0xb9c319804d0022 0xd2c25881d50802))) (q (q (w 0x10ac20180210742 0x121c05985b0809b 0x13e08e834709a6 0x13c038c3390ba1) (w 0x30c1ae404f8b1e 0x2a60f2820f0382 0xd2c1cc838d009d 0x100c02680a90742)) (q (w 0x14c2b980d90856 0x6a42d8404f8042 0x14c02680a9009e 0x15cc06c83a10696) (w 0x13621584030042 0xe841a584b10ad1 0x3640f2404f8042 0xd2c0fd81fd0b62)))) (q (q (q (w 0x173c09b858e8153 0x7442d0834b0152 0x14c2b9838d05e6 0x100c01083a10696) (w 0x13c021804d0802 0x864372404d8856 0xf0431b405383aa 0x1340bb80530092)) (q (w 0x10ac201804f0c62 0xdec17e84b8809b 0x6f40a5808b0b02 0x138c2d0842103f6) (w 0xfc421a848b0896 0xe941dc82db008a 0x4c41c68043083a 0x10ac20181cf008e))) (q (q (w 0x12c41a5804d00c6 0x15a401083990742 0x841d0834b0962 0xf8420e804e809b) (w 0x136010842b009a 0xfc4249803b0b61 0x11c20e83b905b6 0x1b2201dc0430856)) (q (w 0x121c09181510232 0x13e02383f1025a 0x13a029c0950b45 0xb6c029854903fa) (w 0xf741f083b9007a 0xc021803b083a 0x8420981eb0732 0x4c402684990dea))))))) (q (q (q (q (q (q (w 0x194288403b8856 0x16b201ec03b0592 0x7c2b4404f80ce 0x1f417b856880c7) (w 0x60c097847108d2 0x6ec0ef81dd0222 0x124c02785b1037a 0x10dc1f884970942)) (q (w 0x18c1a78093008e 0x7ac066803d00e2 0xec1cc8131027e 0x13420984990dea) (w 0xee01085730856 0xb6c19c86c10bf5 0x152430c86c8807b 0x104c0f58499023a))) (q (q (w 0xc6c2c8404f8592 0xb2401e804f0b26 0x10041718399071a 0xec215804d0042) (w 0x13e10185b4807b 0xb2417185210079 0x16c201ec42b0802 0xe342c785d1003a)) (q (w 0x8402684990732 0x7601e842b0076 0x8621581130a3d 0xd9401dc2c9003d) (w 0xc042e2403d803a 0x176a026c5af0b1a 0x1962d985910602 0x16f42ce83010be9)))) (q (q (q (w 0x1c605885b480cf 0x4740a282630691 0x133419b81250d0e 0x123c312843f0916) (w 0x176c2d9862100fb 0x24e2e085a30b22 0x69c092807d0db1 0x164c2d285e50bda)) (q (w 0x11fc0ac8230812b 0xe9416d844300ca 0xdbc02386370cd6 0x196021801d06ca) (w 0x2a6208832902a5 0x1c4c1f186310171 0x17d2061c01d0856 0xf4017406580ca))) (q (q (w 0xb1c032801d06ca 0x173c010836d0b8a 0x16a017c01d06ca 0x172c02185d700fa) (w 0x17342c785a10636 0x741b6836f0b7e 0x1c2021c02f007a 0xf426b86650636)) (q (w 0x10c00e836f0042 0x19c195809480b7 0x16c35d83a50d8a 0x84017803d0126) (w 0xdbc1b682c706ca 0x840268043003a 0xdb41b783650086 0x30c2f9401d803a))))) (q (q (q (q (w 0x9ec06a401d803a 0x2433386c88043 0x39a004c5b103da 0x109407e402f884a) (w 0x2a2021c243007b 0x1a6a026c29d006e 0x12202dc65504b6 0xa72032c3c90796)) (q (w 0x10943554037806e 0x135c2ff861b06aa 0x494154833f0916 0x16642fb81a70cbe) (w 0x99433a4067803a 0x122038c19d071e 0x74c02e407d842a 0x24e00185f280bb))) (q (q (w 0x2562558321089d 0x74404d843b022d 0x30e16385d28137 0x152a06ac2e70e01) (w 0x17dc19c81a7023a 0x1742cc85ab061e 0x15442e940d9884a 0x107a06cc42501b2)) (q (w 0xca419e821106b2 0x7442a8853d02a6 0x37621284110006 0x69c08e84430319) (w 0x16ac18785f70672 0xe3420881eb01ba 0x109402e859901b2 0x18b202ec0c30c5a)))) (q (q (q (w 0x36616f80c3884a 0x37620983170af1 0x7d424a834b081d 0x59c03380e781ba) (w 0x17c42d580d904ba 0x30c2a840d980ba 0x30e2e982df01b2 0x59c03380e70ba5)) (q (w 0x1742f885470b56 0x19e06185df01f2 0x17fc02e803b0c81 0x19e03384250077) (w 0xa0a061c0030bd1 0xe741d9815f0252 0x36616583150696 0x3e6212831f0bfd))) (q (q (w 0x44e033805d06ed 0x17fc0898425020d 0x1582083c2ed063e 0x41c18d85df01f2) (w 0x3e416485e881f3 0x19c212825e81f3 0x177a01dc03b00ba 0xec17380678636)) (q (w 0x17407c801f0bd2 0xc6c061862c8077 0xf14240405d85be 0x322061c1c90092) (w 0xec2c540c98656 0x3e00780ca8077 0x1203ac0750009 0x35a002c2cb059a)))))) (q (q (q (q (q (w 0xf0c1c240cb83b6 0x32e06580d881af 0x4f206cc33702d5 0x9c06340f9866e) (w 0xd1408d813a804f 0x4ba063c433068e 0x47c34a410788e6 0x113a089c39703e2)) (q (w 0x16f208cc2a70302 0x1b9c06e40318062 0xb1c2d9411b83f6 0xc9418d8030824b) (w 0xd4a018c5b1024a 0x1082092c3570312 0xec401f407d80fa 0x1a603485f4807f))) (q (q (w 0x17241b480710b39 0x17ec2ff806906ce 0x1094049804c80e3 0xe9436280708253) (w 0x19e03385e880e3 0xc7c2f483a90bcd 0x1c6038812d8126 0x4be09680c50bfd)) (q (w 0x4b409780c500d1 0x4b416385d680d3 0xbc1718128825f 0x1c4034812f0e02) (w 0x178c049850c80d3 0x1a6062812d00d2 0x1c60f683b509ed 0x1be20c80c900dd)))) (q (q (q (w 0x31612684b50cf5 0x28618d83250141 0x2842b882c70ad9 0x3261d386b88143) (w 0x28400a802308a1 0xc1928564802b 0x153a011c31b0aae 0x7341284129858e)) (q (w 0x4a40118552825b 0x30e1b580c28047 0x100c20282e506ed 0x3e07b800e8253) (w 0x112207bc0a1085d 0x284020412f8142 0x4c605082c48083 0x14601180a100a1))) (q (q (w 0x4de01180a10811 0x4ee0508023089d 0x4f601180a10c09 0xb0a0a2c0230859) (w 0x8c00041478046 0x8c05080ee8003 0x52e01184fc81df 0x6a0a8c0a10add)) (q (w 0x8c272401b8046 0x8c050868e82a7 0x9e050802682bf 0xce01180a10065) (w 0x156050802300a9 0x46605080230231 0x31e0508023018d 0x8605080230041))))) (q (q (q (q (w 0x25601180a10129 0x8e01180a1007d 0x180418d80030bd5 0xec40b1403f8bc2) (w 0x37e04480de8143 0x21a05cc2170171 0x177a0b1c05108fa 0x9cc20e405d80ba)) (q (w 0x5ae3098425003a 0x170434584ef0299 0x53617485d90c6a 0x2e2030c0610439) (w 0x161a030c0610792 0x18421041718636 0x2c2030c275083a 0x2c60f68593076a))) (q (q (w 0x18633b866b00c1 0x3ee2e682c701f5 0xcc2f3838f00ad 0x19f42f281fb0da6) (w 0x17c37e8679037e 0x3f426084cf091a 0x22c19284c7034e 0x100c2ec81cf0b4a)) (q (w 0xa142c3813f0ac2 0x79c2e1801d0bd2 0xa32019c5cd01f6 0x1aec1d280690236) (w 0x132422084c10d42 0xc9407e85e9098e 0x179400e82c70bb2 0x79c2e1803306d2)))) (q (q (q (w 0x173407d82850b0e 0x1764192803c8067 0xc8c00a403d858e 0x19fc0558679037e) (w 0x118c24683930052 0xe3c34584ed099e 0x69c08285e900d2 0x1b0c00e85e70672)) (q (w 0x1764045832501fa 0xda402c85610b4a 0x79c2e180a30066 0xc9c00a4057807a) (w 0x65433f80ab002b 0x117c0b980290646 0x13ec06284cb093a 0x4142d283370146))) (q (q (w 0x742f482c70bb2 0x170c02b85e50066 0x5202fc03d03ce 0xa40f78267024a) (w 0x120c25786a102e6 0xc433984a1099e 0x7ec05c82110542 0x5612682c1066e)) (q (w 0x5435485390c15 0x17a42ec832501fa 0x17c0e786f50cae 0x79c2e18033060e) (w 0x15c2f28337007a 0x161c2128284802b 0xb1c2ec4015802a 0x54014c0fd064a)))))))) (q (q (q (q (q (q (q (w 0x157c2e640158b9a 0x179c034856a8067 0x7f42a885a4807b 0x2c40d484e70b0e) (w 0x37401881eb023a 0xcc21285cd01ce 0x17a400a8593033a 0x742f4803d003a)) (q (w 0x150400ac0150b26 0x1b404a822a8067 0x161c0f785b4807b 0x3f4001801480af) (w 0x41a02fc3250636 0x17c2c840018002 0x25602f85da8117 0x110a051c15f044d))) (q (q (w 0x3e401e40ab835a 0x135c27584e302fe 0xcdc02284350c3e 0x1c281810c807b) (w 0x36c0c980268163 0x29c04784af0d42 0x128424f83090106 0x52419b806b0162)) (q (w 0x1684082811f0d26 0x242df85d3026a 0x522004c1d9008e 0x16fc2e981350616) (w 0x160c05681ed0012 0x2fc234813c8013 0x11e02d8116804f 0x27405c804b022d)))) (q (q (q (w 0xefc03e404b879a 0x1dc0de405b8342 0x1f60a384b280d7 0x1b82041c12d022d) (w 0x94111408f834e 0x110427f860d040e 0x8140dd40258a16 0xb1c01f409d8256)) (q (w 0x2c631880b8814f 0x14e2d082c700a5 0x5c2028c0510419 0x13fc25a82e10122) (w 0x246164808507f2 0x1172058c0b10dc9 0x21e04b808708b2 0x34400d80790a45))) (q (q (w 0xcb411082230972 0x144c22685ed009e 0x6cc285844109fe 0x6a40f685010cca) (w 0x58c110401b8b6a 0x274075832302de 0x16942f281fd004a 0xf5400d80b10d82)) (q (w 0x7b400a85eb0352 0x110427f860d0cca 0x6e2da85010a16 0x12e204bc13b0ab1) (w 0x19cc0cc809700f2 0x7b40d986df0442 0xa3c35c40978352 0x14c40a5812f066a))))) (q (q (q (q (w 0x2762f480150bd6 0x170c01c82eb0169 0x173419a81cd0582 0x27406680d300ae) (w 0x6740cd821f0b26 0x17a428484c501fe 0x19940d980810036 0x6a40f683f90a02)) (q (w 0x16940ff80150bd6 0x1b7201cc5b503fa 0xe411383310666 0x7fc0778423074a) (w 0x11042f4809703f6 0x142c00d8665089a 0xfe407f83230a02 0x7b400a85eb0a22))) (q (q (w 0x169201cc2df0b6a 0x142c22080070162 0x20600a85eb07ee 0x50403b80a5010d) (w 0x4340b78221030e 0x110422381b302ae 0x6c01286650c1a 0xcc28084ff0a16)) (q (w 0x20405885a503fa 0x17a40f681a903b2 0x1e406780268037 0x77425c818501da) (w 0x127c241844d0366 0x960f681a90942 0x12e40818105002d 0x1404332844d0366)))) (q (q (q (w 0x3a408c845b0066 0x196401282230442 0x17b4027864f0d7a 0x76400a85eb0036) (w 0x3200bc1ed0352 0x11ac0988137056e 0x1e40be815b017e 0x77425c810f01c6)) (q (w 0x5bc223844d0a62 0x6cc06880170442 0x88c0d485010cca 0x17ac019850b0882) (w 0x108a006c1ed002a 0x89c1988333069a 0x7ec019850b0882 0x764006804f0bda))) (q (q (w 0xc3200dc1ed002e 0xa2c0698131097a 0x17ac35c8531066a 0x20c02b4025802a) (w 0x17641d280250296 0x66c2c980390846 0x14c400d821f033a 0x19940d98509098a)) (q (w 0x8040fd80330a02 0x17b40fe85a503fe 0x5c0ec800d009e 0x16d4006c1a903da) (w 0x141c35f807e802f 0xe9409c859307fa 0x17a410884d50bce 0x542f586e30772)))))) (q (q (q (q (q (w 0xa9433f80a28037 0x142c25a84650882 0xa1c1fc84ff0a12 0x161c0f581050316) (w 0x23407a80990cc2 0x14942ec801b0396 0xee402485e901c2 0x5a410886e3079a)) (q (w 0x5c00a85eb0a62 0xe6c04485868037 0x4cc2f48593065e 0x118414086eb07ca) (w 0x7ec32e82af070e 0x17ac1f5863f02ca 0x9600b83c3002a 0x17ac37581230df1))) (q (q (w 0xa400d85a5002a 0x9413682dc804f 0x49c14a811506ba 0xabc11981210212) (w 0x4601483c30022 0x86c04880f301bd 0x17ac065839b081a 0x91c00d85a5002a)) (q (w 0x58431f800f01ae 0xc3c01380110716 0xa41e182c703f6 0x5a007c02909aa) (w 0x2ac0a8401181ce 0x19a42ec80e100e6 0xb1c1d2806503d6 0xfac26886250882)))) (q (q (q (w 0x16d428384ff0a16 0x42c298800d07f2 0x17a419b80150bd6 0x3c2f28011084e) (w 0x4c2d240118c8a 0x179400685b50422 0x13fc3228011001e 0x1400a85eb07f2)) (q (w 0x3e2f385cd000b 0x8b413e811100f9 0x1b41be86af0c22 0xafc15d84e10c4a) (w 0xe9c06485010a0e 0x16a008c33f07ee 0x78c2f54013884e 0x8443724017802a))) (q (q (w 0x442d285e9004b 0x14c400b81ad034e 0x542f5800d0b6a 0x3400985b48023) (w 0x341c785e8801b 0x362f6800f0022 0x110c19c80050bcd 0x69c1fb85cd09fe)) (q (w 0x342f2801b0b4a 0x162f680150bd6 0x1732006c07b00d5 0x1419285d9058e) (w 0x3e19882fe800b 0x7f4003860f0971 0x462128676800f 0x3f2009c31f0009))))) (q (q (q (q (w 0x442bb4015863e 0x4e0ae80128023 0x39a008c0930021 0x39200bc645084a) (w 0x1b1421284210792 0x4e00b80128037 0x4e009801b01f9 0x1b7c10581830041)) (q (w 0x18f4015820902de 0x192c2ee85df0b0a 0x120c002831b034e 0x146c220851709c2) (w 0x146424681a70db2 0x74034809300de 0x14c21280fd0026 0xbc00a40178022))) (q (q (w 0x6e0498004802b 0x10dc2764015802a 0xdcc26d83d70043 0x4c16d80690ba6) (w 0x4402981a7002a 0xa60d3803c804f 0x174c26d802704c2 0x140088053003a)) (q (w 0x173c00985d102ba 0xae1638027802a 0x252017c0930a42 0x79a019c0150056) (w 0x1201cc0fd084a 0x182c2cb80930052 0x4402980d90b22 0x5416d80330056)))) (q (q (q (w 0x1a4015805d0026 0x1a8c00540298026 0x440298029034e 0x1a4019801505b6) (w 0xe42e3400b8026 0xe3c2ee8159005e 0xcc00a82db0056 0x14c0d3800b00d2)) (q (w 0xac02e80130022 0xbe01580668053 0xce049831b0009 0xba40f3802d002d) (w 0x8434540178056 0xcc0d380170b82 0x440158053005e 0x24c034801505b6))) (q (q (w 0x7401480130016 0x27c0b5400b804e 0x2a2008c00b0c26 0xc00240138016) (w 0x5340b6868a802b 0x1a42e085dd0bbe 0x861638062802f 0x16142c880710bbd)) (q (w 0x17c00e800b0062 0x154421285f2804f 0xd8400b4027804e 0x10f400e805f00c2) (w 0x73c202800300b2 0x5e3228425004e 0x172013c0930a41 0x2ca00bc01d002e))))))) (q (q (q (q (q (w 0x5c29340298906 0x6e16380178036 0x8600b834f0041 0x2c0098155006d) (w 0x10940108003003a 0x1b12010c01b0042 0x3f2015c0170096 0x1642cc802b0ac6)) (q (w 0x2c01885f10076 0x1282015c021003a 0x26c02c83d30052 0x6c2e781a903da) (w 0x2c01880210056 0x105c0214017802e 0x12ec2c7401b8be6 0x740b385cf03da))) (q (q (w 0x5c029800b0062 0x17cc21284790043 0x13200dc2c70036 0xb1c00e800b084a) (w 0x173c2f986c30006 0xd3c0314029858e 0x50a015c2c70052 0xfcc004402d884a)) (q (w 0x7c002801b003a 0xc41638029069e 0xac016800b002e 0xddc06a81d48013) (w 0xac21280090252 0xd3c00d8017003a 0xc3c01b40098052 0x7400584250026)))) (q (q (q (w 0x4e01085f30006 0x3740f584bb0115 0x19c00984250022 0xc4001801d0012) (w 0x5c029834f0016 0x16541d6855a8023 0x5c00180670b4e 0x74004800b0062)) (q (w 0x17c05740118022 0x24212830f00d2 0x462f98011003a 0x172a009c009004d) (w 0x240088425050a 0x79c0a785c08037 0x128c00384c5084a 0x16142e58693020a))) (q (q (w 0x7b402981fd0022 0x3f40018067000a 0x2c01880170026 0x6c02f801d0012) (w 0xe00980fd00be 0xc01f40058baa 0xe00180a6800f 0x31a004c1b70159)) (q (w 0x66402a400b8032 0x141c35f86170d16 0x1494024401187fa 0x11a009c6910cc6) (w 0x1200bc0b9079a 0x5c00940038006 0x4e190813c800b 0x40200bc31b0029))))) (q (q (q (q (w 0x4bc00940198616 0x5c04240138032 0x1e16380070c8a 0x4a008c31d0021) (w 0xb040828195063a 0x2e005813c8027 0x3c200cc1ff0d09 0xd8a00dc58f038a)) (q (w 0x48c00d401d84ae 0x69c301401b803a 0x200ec5a10a66 0x6405b81df0176) (w 0x7b40fe8157035e 0x174404785a08003 0xd0c1344019800e 0x69c0da866d006a))) (q (q (w 0x48c12c8074803f 0x1dc0fd867d07d6 0x54c222801f001a 0x1b6c07b80410026) (w 0xe54008400d834e 0xde41b985bf001a 0x142c220850708ea 0x199418d85cb069e)) (q (w 0x142426285d30a02 0x361fc84ff0c1a 0x32008c0c30035 0xc2c19a400d8642) (w 0x441b9800d0206 0x141c21f84170c46 0x174c18d85cb0786 0xfe428484c5076e)))) (q (q (q (w 0x42d8400d802a 0x1140d5833b001a 0x1834280844d002a 0xfe4285844109fe) (w 0x69c1db85d3069e 0x6400e80090b42 0x172a000c5f3000e 0x1c2f98005002e)) (q (w 0x3c36540058002 0x93c116815f0276 0x8c05e84290cd2 0x3dc0978467028a) (w 0x141c312850108aa 0x2a004c50b0882 0x241ca831d0142 0x6ac28386bf099a))) (q (q (w 0xae40d683210a02 0x19940898533008a 0x5426685290b9e 0x141fc85010ba6) (w 0x142004c0070be6 0xc7403983210572 0x174c00486df03e6 0x6e42f98015082e)) (q (w 0x110428386250002 0x173c29983f90a16 0x302004c007000a 0x42f98009004a) (w 0x1c29983f909fe 0x3000a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2108816 : (runProg 5 (evenMask 217) (s2108816,get4 s2108816 0) p2108816).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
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
  have u41 := (R u105 Z2064 105)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2108816 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u32 Z1537 32),(R (R Z3099 u122 122) u123 123),Z4166⟩,⟨Z421,Z1895,Z3564,Z421⟩,⟨(R u48 Z752 48),(R u105 Z2307 105),Z3859,(R u48 Z752 48)⟩,⟨(R u7 Z1120 7),Z2729,Z4018,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R (R Z3260 u111 111) u123 123) u125 125),(R u70 (R u65 Z68 65) 70)⟩,⟨Z524,Z1958,Z3616,Z524⟩,⟨Z872,(R u48 (R u47 Z2386 47) 48),Z3906,Z872⟩,⟨Z1196,(R u126 Z2794 126),(R Z4066 u42 42),Z1196⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1715 u42 42),Z3339,(R u6 (R Z264 u5 5) 6)⟩,⟨Z610,(R u48 Z2028 48),Z3760,Z610⟩,⟨Z952,(R u57 Z2502 57),Z3934,Z952⟩,⟨Z1353,Z2841,Z4103,Z1353⟩⟩,⟨⟨(R u71 Z312 71),Z1799,Z3433,(R u71 Z312 71)⟩,⟨Z686,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3803,Z686⟩,⟨Z1043,(R Z2645 u123 123),Z3973,Z1043⟩,⟨(R Z1454 u61 61),Z2889,Z4129,(R Z1454 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1541 32),(R Z3103 u123 123),(R u65 Z25 65)⟩,⟨Z460,(R u6 Z1912 6),Z3572,Z460⟩,⟨(R (R Z791 u96 96) u112 112),(R u48 Z2331 48),Z3863,(R (R Z791 u96 96) u112 112)⟩,⟨(R u7 Z1129 7),(R (R Z2751 u113 113) u125 125),Z4027,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1640,Z3295,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z550 u28 28) u44 44),(R u71 Z1988 71),Z3623,(R (R Z550 u28 28) u44 44)⟩,⟨Z913,(R u47 Z2393 47),(R Z3917 u42 42),Z913⟩,⟨(R u57 (R u26 Z1223 26) 57),Z2808,Z4072,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨(R u70 Z277 70),Z1748,Z3373,(R u70 Z277 70)⟩,⟨(R Z628 u69 69),(R u121 (R u105 Z2096 105) 121),Z3764,(R Z628 u69 69)⟩,⟨Z986,(R (R (R u50 Z2565 50) u52 52) u58 58),Z3950,Z986⟩,⟨(R (R Z1372 u89 89) u123 123),Z2846,Z4112,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z1825 u44 44) u52 52),Z3443,(R u7 (R u6 Z318 6) 7)⟩,⟨(R u47 (R u7 Z695 7) 47),Z2263,Z3826,(R u47 (R u7 Z695 7) 47)⟩,⟨(R Z1053 u69 69),Z2682,Z3982,(R Z1053 u69 69)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2907,Z4136,(R (R Z1480 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1573,(R u126 (R (R Z3206 u122 122) u125 125) 126),(R u65 Z33 65)⟩,⟨Z484,(R u70 Z1935 70),Z3578,Z484⟩,⟨(R u1 Z804 1),(R u126 Z2363 126),Z3875,(R u1 Z804 1)⟩,⟨(R u71 Z1153 71),Z2756,Z4038,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u65 Z1673 65),Z3319,(R u71 (R u65 Z127 65) 71)⟩,⟨Z575,(R u71 Z2000 71),Z3656,Z575⟩,⟨Z926,(R u48 (R u47 Z2439 47) 48),Z3921,Z926⟩,⟨(R (R (R u26 Z1291 26) u28 28) u58 58),Z2813,(R Z4079 u42 42),(R (R (R u26 Z1291 26) u28 28) u58 58)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1760,Z3384,(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z644 6),(R u121 (R u105 Z2104 105) 121),Z3780,(R u6 Z644 6)⟩,⟨Z1000,Z2607,(R Z3958 u42 42),Z1000⟩,⟨Z1411,Z2855,(R Z4118 u42 42),Z1411⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1848,Z3500,(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z717 71),(R Z2270 u112 112),Z3830,(R u71 Z717 71)⟩,⟨(R u70 Z1091 70),Z2692,Z3995,(R u70 Z1091 70)⟩,⟨(R u32 (R u26 Z1492 26) 32),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4154,(R u32 (R u26 Z1492 26) 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1579,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u6 (R u1 Z41 1) 6)⟩,⟨Z506,(R u70 Z1944 70),Z3596,Z506⟩,⟨Z845,(R Z2377 u112 112),Z3883,Z845⟩,⟨(R u32 Z1172 32),(R u126 Z2781 126),Z4044,(R u32 Z1172 32)⟩⟩,⟨⟨Z187,Z1693,Z3328,Z187⟩,⟨Z580,(R u48 Z2016 48),Z3722,Z580⟩,⟨Z933,(R u57 (R u50 Z2493 50) 57),Z3930,Z933⟩,⟨Z1322,Z2837,Z4086,Z1322⟩⟩,⟨⟨(R u71 Z308 71),Z1786,Z3390,(R u71 Z308 71)⟩,⟨(R u70 Z668 70),(R u105 Z2112 105),Z3787,(R u70 Z668 70)⟩,⟨Z1019,Z2627,Z3962,Z1019⟩,⟨Z1428,(R (R Z2881 u52 52) u64 64),Z4123,Z1428⟩⟩,⟨⟨(R u1 Z373 1),Z1860,Z3522,(R u1 Z373 1)⟩,⟨(R u71 Z729 71),(R u47 Z2278 47),Z3839,(R u71 Z729 71)⟩,⟨(R u70 Z1103 70),Z2700,Z4004,(R u70 Z1103 70)⟩,⟨(R (R Z1528 u90 90) u96 96),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4159,(R (R Z1528 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u32 Z1538 32),(R (R Z3100 u122 122) u123 123),(R u65 Z21 65)⟩,⟨(R u26 Z424 26),(R Z1900 u69 69),Z3566,(R u26 Z424 26)⟩,⟨(R u48 (R u32 Z755 32) 48),(R u105 Z2320 105),Z3860,(R u48 (R u32 Z755 32) 48)⟩,⟨(R u7 Z1122 7),Z2742,(R Z4021 u42 42),(R u7 Z1122 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R (R Z3263 u111 111) u123 123) u125 125),(R u7 (R u1 Z89 1) 7)⟩,⟨Z527,(R u7 Z1965 7),Z3618,Z527⟩,⟨Z898,(R u48 (R u47 Z2387 47) 48),Z3909,Z898⟩,⟨(R Z1210 u96 96),(R Z2802 u114 114),Z4067,(R Z1210 u96 96)⟩⟩,⟨⟨(R u70 Z271 70),Z1730,Z3341,(R u70 Z271 70)⟩,⟨Z622,(R Z2059 u112 112),Z3761,Z622⟩,⟨(R (R Z973 u28 28) u52 52),(R u50 Z2551 50),Z3937,(R (R Z973 u28 28) u52 52)⟩,⟨Z1365,Z2843,Z4104,Z1365⟩⟩,⟨⟨(R u71 Z313 71),Z1803,Z3434,(R u71 Z313 71)⟩,⟨(R u7 Z688 7),Z2252,Z3806,(R u7 Z688 7)⟩,⟨Z1045,(R (R Z2646 u113 113) u123 123),Z3974,Z1045⟩,⟨(R (R Z1476 u89 89) u125 125),Z2890,Z4131,(R (R Z1476 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1553,(R u126 Z3198 126),(R u65 Z26 65)⟩,⟨(R Z472 u90 90),(R u6 Z1921 6),Z3574,(R Z472 u90 90)⟩,⟨Z792,(R u48 Z2333 48),Z3864,Z792⟩,⟨(R u7 Z1130 7),(R (R Z2752 u113 113) u125 125),Z4028,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u1 Z1647 1),(R u126 Z3301 126),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z552 u28 28) u44 44),(R u71 Z1991 71),Z3632,(R (R Z552 u28 28) u44 44)⟩,⟨Z916,(R u47 Z2394 47),(R Z3918 u42 42),Z916⟩,⟨(R u57 (R u26 Z1225 26) 57),Z2809,Z4073,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨(R u70 Z278 70),Z1752,Z3375,(R u70 Z278 70)⟩,⟨(R Z632 u69 69),(R u121 (R u105 Z2098 105) 121),Z3775,(R Z632 u69 69)⟩,⟨Z992,(R (R u50 Z2566 50) u58 58),Z3952,Z992⟩,⟨(R (R Z1374 u89 89) u123 123),Z2847,(R Z4113 u42 42),(R (R Z1374 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1830,Z3446,(R u7 (R u6 Z319 6) 7)⟩,⟨(R u7 Z697 7),Z2264,Z3827,(R u7 Z697 7)⟩,⟨(R Z1054 u69 69),Z2683,Z3986,(R Z1054 u69 69)⟩,⟨Z1481,Z2910,Z4137,Z1481⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1575,(R u126 (R (R Z3207 u122 122) u125 125) 126),(R (R u65 Z34 65) u69 69)⟩,⟨Z490,(R u70 Z1938 70),Z3579,Z490⟩,⟨(R u65 Z824 65),(R u126 Z2365 126),Z3880,(R u65 Z824 65)⟩,⟨(R u71 Z1155 71),(R u50 Z2760 50),Z4039,(R u71 Z1155 71)⟩⟩,⟨⟨Z141,(R u65 Z1679 65),Z3320,Z141⟩,⟨Z576,(R u71 Z2003 71),Z3665,Z576⟩,⟨Z928,(R u48 (R u47 Z2444 47) 48),Z3922,Z928⟩,⟨(R (R (R u26 Z1292 26) u28 28) u58 58),Z2817,Z4080,(R (R (R u26 Z1292 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z301 71),Z1763,Z3385,(R u71 Z301 71)⟩,⟨(R u6 Z651 6),(R u121 (R u105 Z2106 105) 121),Z3783,(R u6 Z651 6)⟩,⟨Z1003,(R (R Z2615 u52 52) u59 59),Z3959,Z1003⟩,⟨Z1421,Z2857,(R Z4119 u42 42),Z1421⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1849,Z3505,(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z720 71),(R Z2271 u112 112),Z3833,(R u71 Z720 71)⟩,⟨(R u70 Z1093 70),Z2693,Z3996,(R u70 Z1093 70)⟩,⟨(R u32 (R u26 Z1493 26) 32),Z3052,Z4155,(R u32 (R u26 Z1493 26) 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1581 u96 96),Z3246,(R u6 (R u1 Z42 1) 6)⟩,⟨Z510,(R u70 Z1946 70),Z3611,Z510⟩,⟨(R u50 (R u26 Z854 26) 50),(R u48 (R u47 Z2383 47) 48),Z3886,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u32 Z1178 32),(R u126 Z2787 126),Z4045,(R u32 Z1178 32)⟩⟩,⟨⟨Z188,(R u50 Z1696 50),Z3331,Z188⟩,⟨Z599,(R u48 Z2019 48),Z3735,Z599⟩,⟨Z939,(R u57 (R u50 Z2496 50) 57),Z3931,Z939⟩,⟨(R (R Z1344 u28 28) u59 59),Z2838,Z4087,(R (R Z1344 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z309 71),Z1789,Z3412,(R u71 Z309 71)⟩,⟨(R u70 Z676 70),(R u105 Z2145 105),Z3789,(R u70 Z676 70)⟩,⟨(R Z1027 u5 5),(R (R Z2641 u113 113) u123 123),Z3968,(R Z1027 u5 5)⟩,⟨Z1449,(R (R Z2884 u52 52) u64 64),Z4126,Z1449⟩⟩,⟨⟨(R u1 Z376 1),Z1866,Z3548,(R u1 Z376 1)⟩,⟨(R Z735 u111 111),(R u47 Z2280 47),Z3841,(R Z735 u111 111)⟩,⟨Z1110,(R Z2721 u61 61),Z4009,Z1110⟩,⟨Z1534,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4161,Z1534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u32 Z1539 32),(R (R Z3101 u122 122) u123 123),(R u65 Z22 65)⟩,⟨(R u26 Z433 26),(R Z1901 u69 69),Z3568,(R u26 Z433 26)⟩,⟨(R u48 (R u32 Z758 32) 48),(R (R Z2326 u111 111) u125 125),Z3861,(R u48 (R u32 Z758 32) 48)⟩,⟨(R u7 Z1126 7),(R (R Z2747 u113 113) u125 125),Z4022,(R u7 Z1126 7)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u32 (R Z1612 u28 28) 32) u64 64),(R u126 Z3291 126),(R u7 (R u1 Z99 1) 7)⟩,⟨Z528,(R u47 (R u7 Z1976 7) 47),Z3619,Z528⟩,⟨Z907,(R u48 (R u47 Z2388 47) 48),Z3910,Z907⟩,⟨(R Z1213 u96 96),Z2806,Z4068,(R Z1213 u96 96)⟩⟩,⟨⟨(R u70 Z272 70),(R Z1744 u114 114),Z3353,(R u70 Z272 70)⟩,⟨Z625,(R Z2061 u112 112),Z3762,Z625⟩,⟨(R (R Z975 u28 28) u52 52),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3938,(R (R Z975 u28 28) u52 52)⟩,⟨(R (R Z1370 u89 89) u123 123),Z2844,Z4107,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z1823 u44 44) u52 52),Z3437,(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z691 7),Z2257,Z3823,(R u7 Z691 7)⟩,⟨Z1048,Z2678,Z3977,Z1048⟩,⟨(R (R Z1477 u89 89) u125 125),Z2896,Z4134,(R (R Z1477 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1560,(R u126 Z3199 126),(R u65 Z27 65)⟩,⟨Z474,(R u6 Z1923 6),Z3575,Z474⟩,⟨(R u1 Z795 1),(R (R Z2354 u42 42) u62 62),Z3866,(R u1 Z795 1)⟩,⟨(R u71 Z1146 71),Z2753,Z4036,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u1 Z1653 1),Z3317,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z553 u28 28) u44 44),(R u71 Z1994 71),Z3652,(R (R Z553 u28 28) u44 44)⟩,⟨Z919,(R u47 Z2401 47),Z3919,Z919⟩,⟨(R u57 (R u26 Z1226 26) 57),Z2811,Z4076,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨(R u70 Z279 70),Z1754,Z3376,(R u70 Z279 70)⟩,⟨Z633,(R u121 (R u105 Z2100 105) 121),Z3776,Z633⟩,⟨Z998,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3956,Z998⟩,⟨Z1409,Z2849,(R Z4114 u42 42),Z1409⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1833,Z3454,(R u71 (R u70 Z342 70) 71)⟩,⟨(R u47 (R u7 Z701 7) 47),Z2265,Z3828,(R u47 (R u7 Z701 7) 47)⟩,⟨(R u6 Z1063 6),Z2690,(R Z3993 u42 42),(R u6 Z1063 6)⟩,⟨(R u32 (R u26 Z1482 26) 32),Z2911,Z4139,(R u32 (R u26 Z1482 26) 32)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1576,(R u126 (R (R Z3209 u122 122) u125 125) 126),(R u6 (R u1 Z36 1) 6)⟩,⟨Z493,(R u70 Z1940 70),Z3591,Z493⟩,⟨(R u65 Z830 65),(R u126 Z2372 126),Z3881,(R u65 Z830 65)⟩,⟨(R u71 Z1156 71),(R u50 Z2765 50),Z4042,(R u71 Z1156 71)⟩⟩,⟨⟨Z162,(R u105 (R u65 Z1681 65) 105),Z3321,Z162⟩,⟨Z577,Z2011,Z3716,Z577⟩,⟨Z929,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3927,Z929⟩,⟨(R (R (R u26 Z1293 26) u28 28) u58 58),Z2832,Z4081,(R (R (R u26 Z1293 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z302 71),Z1778,Z3386,(R u71 Z302 71)⟩,⟨Z656,(R u121 (R u105 Z2107 105) 121),Z3784,Z656⟩,⟨Z1004,(R (R Z2616 u52 52) u59 59),Z3960,Z1004⟩,⟨(R (R Z1422 u90 90) u96 96),Z2859,(R Z4120 u42 42),(R (R Z1422 u90 90) u96 96)⟩⟩,⟨⟨Z368,Z1850,Z3509,Z368⟩,⟨(R u71 Z723 71),(R Z2272 u112 112),Z3835,(R u71 Z723 71)⟩,⟨(R u70 Z1097 70),(R Z2695 u114 114),Z3997,(R u70 Z1097 70)⟩,⟨(R u126 Z1516 126),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4157,(R u126 Z1516 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1584 u96 96),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u70 (R u65 Z62 65) 70)⟩,⟨Z519,(R u70 Z1949 70),Z3614,Z519⟩,⟨(R u50 (R u26 Z860 26) 50),(R u48 (R u47 Z2384 47) 48),Z3903,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u32 Z1181 32),(R u126 Z2788 126),Z4047,(R u32 Z1181 32)⟩⟩,⟨⟨Z189,(R u50 Z1699 50),Z3333,Z189⟩,⟨(R Z601 u5 5),Z2023,Z3746,(R Z601 u5 5)⟩,⟨Z945,(R u57 (R u50 Z2497 50) 57),Z3932,Z945⟩,⟨(R (R Z1345 u28 28) u59 59),Z2839,Z4089,(R (R Z1345 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z310 71),Z1794,Z3427,(R u71 Z310 71)⟩,⟨(R u70 Z679 70),(R Z2169 u122 122),Z3792,(R u70 Z679 70)⟩,⟨Z1035,(R (R Z2642 u113 113) u123 123),Z3970,Z1035⟩,⟨(R Z1450 u61 61),(R (R Z2885 u52 52) u64 64),Z4127,(R Z1450 u61 61)⟩⟩,⟨⟨(R u1 Z379 1),(R Z1874 u5 5),Z3550,(R u1 Z379 1)⟩,⟨Z739,(R u47 Z2291 47),Z3854,Z739⟩,⟨(R u7 Z1113 7),(R Z2722 u61 61),Z4013,(R u7 Z1113 7)⟩,⟨(R u32 Z1535 32),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4162,(R u32 Z1535 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u32 Z1540 32),(R (R Z3102 u122 122) u123 123),(R u65 Z23 65)⟩,⟨(R Z443 u42 42),Z1905,Z3570,(R Z443 u42 42)⟩,⟨(R (R Z789 u96 96) u112 112),Z2329,Z3862,(R (R Z789 u96 96) u112 112)⟩,⟨(R u7 Z1127 7),(R (R Z2748 u113 113) u125 125),Z4023,(R u7 Z1127 7)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u32 (R Z1613 u28 28) 32) u64 64),(R u126 Z3292 126),(R u7 (R u1 Z100 1) 7)⟩,⟨Z529,(R u47 (R u7 Z1978 7) 47),Z3620,Z529⟩,⟨Z911,(R u48 (R u47 Z2389 47) 48),Z3916,Z911⟩,⟨(R u57 (R u26 Z1220 26) 57),Z2807,Z4071,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R u70 Z273 70),Z1746,Z3372,(R u70 Z273 70)⟩,⟨(R Z627 u69 69),(R u121 (R u105 Z2093 105) 121),Z3763,(R Z627 u69 69)⟩,⟨(R (R Z977 u28 28) u52 52),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3946,(R (R Z977 u28 28) u52 52)⟩,⟨(R (R Z1371 u89 89) u123 123),Z2845,Z4108,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z1824 u44 44) u52 52),Z3441,(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z694 7),Z2259,Z3825,(R u7 Z694 7)⟩,⟨(R Z1051 u69 69),Z2681,Z3978,(R Z1051 u69 69)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2906,Z4135,(R (R Z1479 u89 89) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1572,(R u126 (R (R Z3205 u122 122) u125 125) 126),(R u65 Z31 65)⟩,⟨Z480,(R u6 Z1925 6),Z3577,Z480⟩,⟨(R u1 Z798 1),(R u126 Z2361 126),Z3868,(R u1 Z798 1)⟩,⟨(R u71 Z1150 71),(R u50 Z2754 50),(R Z4037 u42 42),(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1661 u41 41),Z3318,(R u71 (R u65 Z126 65) 71)⟩,⟨Z574,(R u71 Z1997 71),Z3654,Z574⟩,⟨Z921,(R u48 (R u47 Z2437 47) 48),Z3920,Z921⟩,⟨(R u57 Z1229 57),Z2812,Z4078,(R u57 Z1229 57)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1758,Z3382,(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z638 6),(R u121 (R u105 Z2102 105) 121),Z3778,(R u6 Z638 6)⟩,⟨Z999,Z2594,(R Z3957 u42 42),Z999⟩,⟨Z1410,Z2850,(R Z4117 u42 42),Z1410⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1846,Z3498,(R u71 (R u70 Z343 70) 71)⟩,⟨(R u47 (R u7 Z706 7) 47),Z2269,Z3829,(R u47 (R u7 Z706 7) 47)⟩,⟨(R u6 Z1069 6),Z2691,(R Z3994 u42 42),(R u6 Z1069 6)⟩,⟨(R u26 Z1487 26),(R u57 Z2927 57),Z4153,(R u26 Z1487 26)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1578,Z3211,(R u6 (R u1 Z40 1) 6)⟩,⟨Z496,(R u70 Z1941 70),Z3593,Z496⟩,⟨(R (R Z840 u89 89) u113 113),(R u126 Z2374 126),Z3882,(R (R Z840 u89 89) u113 113)⟩,⟨Z1163,(R u50 Z2766 50),Z4043,Z1163⟩⟩,⟨⟨Z163,(R u105 (R u65 Z1684 65) 105),Z3325,Z163⟩,⟨Z579,Z2014,Z3719,Z579⟩,⟨Z931,(R u57 (R u50 Z2490 50) 57),Z3928,Z931⟩,⟨(R (R (R u26 Z1295 26) u28 28) u58 58),Z2834,Z4084,(R (R (R u26 Z1295 26) u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z303 71),Z1780,Z3388,(R u71 Z303 71)⟩,⟨(R u70 Z667 70),(R u121 (R u105 Z2109 105) 121),Z3786,(R u70 Z667 70)⟩,⟨Z1013,(R (R Z2618 u52 52) u59 59),Z3961,Z1013⟩,⟨(R (R Z1427 u90 90) u96 96),(R (R Z2880 u52 52) u64 64),(R Z4122 u42 42),(R (R Z1427 u90 90) u96 96)⟩⟩,⟨⟨(R u1 Z370 1),Z1852,Z3512,(R u1 Z370 1)⟩,⟨(R u71 Z726 71),Z2276,Z3837,(R u71 Z726 71)⟩,⟨(R u70 Z1100 70),(R Z2696 u114 114),Z3998,(R u70 Z1100 70)⟩,⟨(R u126 Z1517 126),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4158,(R u126 Z1517 126)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1595 32),(R (R Z3259 u123 123) u125 125),(R u70 (R u65 Z66 65) 70)⟩,⟨Z522,(R u70 Z1951 70),Z3615,Z522⟩,⟨(R u50 (R u26 Z863 26) 50),(R u48 (R u47 Z2385 47) 48),Z3905,(R u50 (R u26 Z863 26) 50)⟩,⟨Z1186,(R u126 Z2793 126),Z4063,Z1186⟩⟩,⟨⟨Z190,(R u50 Z1705 50),Z3335,Z190⟩,⟨(R Z602 u5 5),(R u48 Z2025 48),Z3756,(R Z602 u5 5)⟩,⟨Z951,(R u57 Z2499 57),Z3933,Z951⟩,⟨(R (R Z1346 u28 28) u59 59),Z2840,(R Z4102 u42 42),(R (R Z1346 u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z311 71),Z1798,Z3432,(R u71 Z311 71)⟩,⟨Z682,Z2170,Z3801,Z682⟩,⟨Z1037,(R (R Z2644 u113 113) u123 123),Z3972,Z1037⟩,⟨(R Z1451 u61 61),Z2886,Z4128,(R Z1451 u61 61)⟩⟩,⟨⟨(R u65 Z405 65),Z1892,Z3563,(R u65 Z405 65)⟩,⟨(R u48 (R u32 Z749 32) 48),(R (R Z2301 u41 41) u61 61),Z3858,(R u48 (R u32 Z749 32) 48)⟩,⟨(R u7 Z1116 7),Z2723,Z4017,(R u7 Z1116 7)⟩,⟨(R u32 Z1536 32),Z3098,Z4164,(R u32 Z1536 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2108816 ok2108816)
