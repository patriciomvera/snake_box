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
private def s2475635 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15435874321) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 1071971074416656582) (lf 8523735103)) (node (node (lf 927837191354318982) (lf 131956831289446) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840787) (lf 139103053766813) (lf 3195173)) (node (lf 6789122479188201341064) (lf 16980091037) (lf 1630363545496281130) (lf 3440993)) (node (lf 3422871587) (lf 14564335815) (lf 140203773485287) (lf 1187973))) (node (node (node (lf 172037) (lf 119856968712216) (lf 172037) (lf 172037)) (lf 7315234853) (lf 46734814781461) (lf 3187075)) (node (lf 10403094675) (lf 12752044182) (lf 1040415) (lf 3309873)) (node (lf 120409073885339) (lf 17114325167) (lf 7315742797) (lf 3457387)) (node (lf 11611185315) (lf 58829979607107) (lf 1657386792662171696) (lf 15704563818))) (node (node (node (lf 9739988966106397196292) (lf 139649252048936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228259887) (lf 5839052823) (lf 3326217)) (node (lf 1237015) (lf 1531963) (lf 23891640388) (lf 3522881)) (node (lf 14832345243) (lf 5033746499) (lf 1135039063399416012) (lf 3359091)) (node (lf 8486285992611741450374) (lf 5436448843) (lf 9445818463007429755056) (lf 12482723847))) (node (node (node (lf 1679517) (lf 138552693194836) (lf 1679517) (lf 1679517)) (lf 16040583343) (lf 136903762026649) (lf 3277077)) (node (lf 1253401) (lf 103366643761306) (lf 15503777959) (lf 3178833)) (node (lf 12819095703) (lf 954875284410613892) (lf 61030076833839) (lf 3416479)) (node (lf 128105521160357) (lf 8707854109071898132676) (lf 136904768684216) (lf 16912449543)))) (node (node (node (node (lf 1204357) (lf 16107044881) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 12396716465226540220432) (lf 140754603065534)) (node (node (lf 401425) (lf 131957099724906) (lf 401425) (lf 401425)) (lf 12617973924) (lf 995415378645057692) (lf 3211559)) (node (lf 7969822190145161576584) (lf 4228341791) (lf 131407546245323) (lf 3391845)) (node (lf 11476967587) (lf 15638077637) (lf 140203773452463) (lf 11275378728))) (node (node (node (lf 1220741) (lf 136349643374616) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 186922681532436) (lf 3260675)) (node (lf 46730922074131) (lf 8120639513) (lf 8523538511) (lf 3359035)) (node (lf 120409073868947) (lf 4228358177) (lf 7584194605) (lf 3342701)) (node (lf 56627600613411) (lf 120410416455883) (lf 141303419363561) (lf 16644087928))) (node (node (node (lf 237585) (lf 126456320278586) (lf 237585) (lf 237585)) (lf 7449468971) (lf 14497276054) (lf 3260685)) (node (lf 10256777031044682629126) (lf 34638576115755) (lf 195720318058532) (lf 3195205)) (node (lf 14832607389) (lf 13624713411) (lf 1135039063399170220) (lf 3252619)) (node (lf 22542605918217) (lf 7315529805) (lf 3080313) (lf 14362001415))) (node (node (node (lf 385041) (lf 128657222615126) (lf 385041) (lf 385041)) (lf 7583703087) (lf 6107586635) (lf 3408153)) (node (lf 84626873552489231146975240) (lf 4094124061) (lf 16175145191) (lf 3391829)) (node (lf 2214830105) (lf 12027664488512300269574) (lf 69826438291503) (lf 3539325)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 25502392380) (lf 10200743953)))) (node (node (node (node (lf 1335431) (lf 16912449553) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 1080978823360118928) (lf 141304359002353)) (node (node (lf 1450129) (lf 136355548954736) (lf 1450129) (lf 1450129)) (lf 103366442385556) (lf 745559) (lf 3424553)) (node (lf 50031738707987) (lf 69823216705583) (lf 16040943787) (lf 3539301)) (node (lf 1400995) (lf 972891882010476680) (lf 9372026984762097385646) (lf 14228168788))) (node (node (node (lf 73735) (lf 116559507521576) (lf 73735) (lf 73735)) (lf 12685025453) (lf 120960776315076) (lf 3449251)) (node (lf 10268876947) (lf 2039993) (lf 23622975520) (lf 3309885)) (node (lf 981886983952621714) (lf 1441185969646010416) (lf 110016824881924623630434348) (lf 3342703)) (node (lf 10847144907794593103878) (lf 129207314784459) (lf 141303419347153) (lf 17046741118))) (node (node (node (lf 368669) (lf 138550948364346) (lf 368669) (lf 368669)) (lf 91277957943850287122169894) (lf 14564384981) (lf 3211535)) (node (lf 10671562903) (lf 11584834534455804051482) (lf 1612349146650951718) (lf 3211591)) (node (lf 270367) (lf 1663171) (lf 62129856929871) (lf 3449251)) (node (lf 10920724719606218145828) (lf 14832738507) (lf 25233924152) (lf 15435874311))) (node (node (node (lf 1433745) (lf 139652339056726) (lf 1433745) (lf 1433745)) (lf 91882494582086001678942224) (lf 14765744282) (lf 3162395)) (node (lf 10330428900450345598984) (lf 8389107741) (lf 16712081641) (lf 3359063)) (node (lf 88521290514576) (lf 15503843527) (lf 140203907735787) (lf 3441023)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 141304224653533) (lf 12482723857)))) (node (node (node (node (lf 1597603) (lf 92369177608216) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 5704933395) (lf 141304291885296)) (node (node (lf 1812111379) (lf 139654620758136) (lf 1812111379) (lf 1812111379)) (lf 12752191654) (lf 712783) (lf 3309867)) (node (lf 102815008792731) (lf 12819325087) (lf 7584194667) (lf 3457383)) (node (lf 3020234789) (lf 1044953874766004360) (lf 62129856946225) (lf 14630821978))) (node (node (node (lf 1122439) (lf 128654135607336) (lf 1122439) (lf 1122439)) (lf 8707709976289488486564) (lf 120960574849172) (lf 3383707)) (node (lf 10537345173) (lf 12416524441) (lf 1925315) (lf 3375425)) (node (lf 4093878293) (lf 1441184869865881632) (lf 139104127639757) (lf 3457393)) (node (lf 15503532199) (lf 129207314768067) (lf 9445818464107210014928) (lf 10200743943))) (node (node (node (lf 1286289) (lf 126458065109076) (lf 1286289) (lf 1286289)) (lf 12819226795) (lf 14564384921) (lf 3326223)) (node (lf 118208171532435) (lf 105015911211163) (lf 15638257831) (lf 3195211)) (node (lf 10805829783) (lf 5704884293) (lf 62129856897071) (lf 3187075)) (node (lf 128104447402149) (lf 15906513101) (lf 136904835801273) (lf 16107044871))) (node (node (node (lf 1695879) (lf 136354072559706) (lf 1695879) (lf 1695879)) (lf 797232803100295312) (lf 121510733455565) (lf 3490077)) (node (lf 119307280507029) (lf 16980091067) (lf 1117024664621465768) (lf 3277151)) (node (lf 2617548835) (lf 127008023109831) (lf 132507192058063) (lf 1089543)) (node (lf 58827831894059) (lf 16040730831) (lf 140754468831420) (lf 14362001425))))) (node (node (node (node (node (lf 548883) (lf 15436226662) (lf 548883) (lf 548883)) (lf 129204361732267) (lf 1712209) (lf 210015244632126)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 1378133375235407890) (lf 139103053717709) (lf 3227941)) (node (lf 7969714099905612644488) (lf 1135011022429847708) (lf 1630362445917274154) (lf 3490145)) (node (lf 3422904355) (lf 14027382921) (lf 140203773485263) (lf 10200743941))) (node (node (node (lf 303109) (lf 126454038577176) (lf 303109) (lf 303109)) (lf 7315365933) (lf 186922681647172) (lf 3195139)) (node (lf 10403111059) (lf 1515577) (lf 6107619407) (lf 3195187)) (node (lf 102815008776339) (lf 17114325151) (lf 7315742765) (lf 3178861)) (node (lf 11611218085) (lf 12175256455500821782594) (lf 13577312605488510795824) (lf 16107044869))) (node (node (node (lf 9740061023700435124228) (lf 116560715481146) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 1540278906820018198) (lf 3178765)) (node (lf 47830433718291) (lf 34638710399027) (lf 23891640356) (lf 3547567)) (node (lf 14832378013) (lf 5570617411) (lf 1135039063399415980) (lf 3391859)) (node (lf 1384489) (lf 5167996997) (lf 679987) (lf 12483354682))) (node (node (node (lf 1679533) (lf 139652204838996) (lf 1679533) (lf 1679533)) (lf 8781505959783715651750) (lf 16711884953) (lf 3162391)) (node (lf 18143619768341) (lf 104466155389082) (lf 131407143297191) (lf 3211601)) (node (lf 1318945) (lf 1630279) (lf 69826438324303) (lf 3441021)) (node (lf 101716705222793) (lf 1695823) (lf 2072701) (lf 16912539772)))) (node (node (node (node (lf 1335429) (lf 16107315312) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 14027448525) (lf 17181958334)) (node (node (lf 663569) (lf 136355146301546) (lf 663569) (lf 663569)) (lf 12617973908) (lf 1135028616763703452) (lf 3227943)) (node (lf 7969822190145161560200) (lf 8523341883) (lf 15906726091) (lf 3424613)) (node (lf 1351843) (lf 15638143173) (lf 9372026984762366017742) (lf 12482723845))) (node (node (node (lf 1351813) (lf 138548666662936) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 121510599237829) (lf 3326211)) (node (lf 46731190509587) (lf 66524279021593) (lf 8523538463) (lf 3391803)) (node (lf 837756402579759250) (lf 4094107681) (lf 68727060930605) (lf 3211631)) (node (lf 56628003282983) (lf 129206509478091) (lf 132507192074449) (lf 16912449541))) (node (node (node (lf 368657) (lf 128655343566906) (lf 368657) (lf 368657)) (lf 4228243495) (lf 118761685827734) (lf 3293453)) (node (lf 87421443301523) (lf 34638576050203) (lf 1892455) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1614019) (lf 1957999) (lf 3375481)) (node (lf 26940786663433) (lf 7315497029) (lf 25233924152) (lf 14362402902))) (node (node (node (lf 647185) (lf 131955757547606) (lf 647185) (lf 647185)) (lf 3288703017) (lf 1558295504352788506) (lf 3424537)) (node (lf 10330320810210796666888) (lf 8389107771) (lf 16712016103) (lf 3424597)) (node (lf 2214830105) (lf 13893165251) (lf 110620845065368920025317422) (lf 3359103)) (node (lf 8560081976655523119240) (lf 5302214727) (lf 208915598770236) (lf 10201735192)))) (node (node (node (node (lf 1597575) (lf 16912621692) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 5839167571) (lf 141304358969585)) (node (node (lf 1712273) (lf 138554572243056) (lf 1712273) (lf 1712273)) (lf 12819308711) (lf 745551) (lf 3457321)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 15772246187) (lf 3359079)) (node (lf 1351717) (lf 1044949476048404616) (lf 9372022478413690945710) (lf 14362001413))) (node (node (node (lf 188423) (lf 117659019165736) (lf 188423) (lf 188423)) (lf 12684992677) (lf 990910679573102740) (lf 3482023)) (node (lf 117108257235091) (lf 12416524441) (lf 1925351) (lf 3277119)) (node (lf 1286173) (lf 1441185969646010400) (lf 139104396091627) (lf 3375473)) (node (lf 11342766243) (lf 120410416439491) (lf 141303419347121) (lf 1187847))) (node (node (node (lf 630813) (lf 139650460008506) (lf 630813) (lf 630813)) (lf 12819243183) (lf 136903762043093) (lf 3244303)) (node (lf 118208171548823) (lf 11584834534455803985946) (lf 196819494158374) (lf 3227975)) (node (lf 253979) (lf 1613893) (lf 62129856929839) (lf 3473785)) (node (lf 10920724715757726105608) (lf 15906480331) (lf 141303956185305) (lf 15436144742))) (node (node (node (lf 1695889) (lf 126458467762266) (lf 1695889) (lf 1695889)) (lf 132503030849709) (lf 120960977551514) (lf 3195163)) (node (lf 10330428900450345582600) (lf 11658900734477227884572) (lf 136905372803241) (lf 3408215)) (node (lf 88521290481808) (lf 15503909063) (lf 132507192090831) (lf 3473791)) (node (lf 1400875) (lf 909391) (lf 141304224653501) (lf 12483436602)))) (node (node (node (node (lf 873787397950718084) (lf 102264782405656) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 6107619411) (lf 141304291852528)) (node (node (lf 3422724115) (lf 139654889193596) (lf 3422724115) (lf 3422724115)) (lf 12752191638) (lf 1040471) (lf 3457325)) (node (lf 120407194837147) (lf 17114325179) (lf 68727060930667) (lf 3359083)) (node (lf 10773096719422698307588) (lf 1663051) (lf 62129856716849) (lf 15435874309))) (node (node (node (lf 1237127) (lf 131952670539816) (lf 1237127) (lf 1237127)) (lf 1433647) (lf 990910679573102740) (lf 3178761)) (node (lf 14295441557) (lf 16711622825) (lf 1925283) (lf 3408193)) (node (lf 10478020867438799962132) (lf 1597507) (lf 139104127639725) (lf 3482023)) (node (lf 11745419427) (lf 981897982156300482) (lf 8892402629997261095088) (lf 10201653272))) (node (node (node (lf 1417361) (lf 128657088397396) (lf 1417361) (lf 1417361)) (lf 16040452267) (lf 136903762043033) (lf 3178773)) (node (lf 14429642899) (lf 104466222637226) (lf 131407277777095) (lf 3244363)) (node (lf 12819112095) (lf 11953868503918561476612) (lf 69826572574767) (lf 3219847)) (node (lf 128105521160359) (lf 14832738501) (lf 140754200363224) (lf 16107233392))) (node (node (node (lf 1433759) (lf 138553095848026) (lf 1433759) (lf 1433759)) (lf 1080961229026328720) (lf 139103053766869) (lf 3359011)) (node (lf 101715094462601) (lf 139100906021037) (lf 1925227) (lf 3318163)) (node (lf 2885984291) (lf 8486466157489704943750) (lf 132507192058031) (lf 1106053)) (node (lf 58827831861283) (lf 13893198023) (lf 140754468700348) (lf 14362484822))))) (node (node (node (node (node (lf 548899) (lf 15704342545) (lf 548899) (lf 548899)) (lf 102815948431523) (lf 7583965263) (lf 141304358887615)) (node (node (lf 139273) (lf 138553901154406) (lf 139273) (lf 139273)) (lf 12685090965) (lf 139103053717661) (lf 3309861)) (node (lf 7969822190145161576596) (lf 1564735) (lf 1630363545428901930) (lf 3514795)) (node (lf 10699336765825203077155) (lf 15638143175) (lf 140203773485231) (lf 10201636888))) (node (node (node (lf 565253) (lf 128653061865496) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 186922681647124) (lf 3219847)) (node (lf 84672462880915) (lf 3825541145) (lf 8523571287) (lf 3227955)) (node (lf 120407194820755) (lf 1144019321196232862) (lf 8389533805) (lf 3195245)) (node (lf 774711505958748292) (lf 12175328513094859710530) (lf 1657386792661942320) (lf 16107217008))) (node (node (node (lf 11342651529) (lf 117660227125306) (lf 11342651529) (lf 11342651529)) (lf 3154468903) (lf 119311441649815) (lf 3195149)) (node (lf 47830836387863) (lf 34638710399019) (lf 23891312676) (lf 3490115)) (node (lf 12684861589) (lf 11880072519325024026691) (lf 1080994218401956012) (lf 3424627)) (node (lf 26940786663461) (lf 7315497035) (lf 24830951474) (lf 14227767303))) (node (node (node (lf 918828892453732484) (lf 119861129461846) (lf 918828892453732484) (lf 918828892453732484)) (lf 1450033) (lf 1117012018962530456) (lf 3227927)) (node (lf 31337759301653) (lf 1548349) (lf 1071984270166769830) (lf 3342673)) (node (lf 2214846489) (lf 56630687883331) (lf 69826438324271) (lf 3473789)) (node (lf 128105521225897) (lf 5436465227) (lf 25502392428) (lf 17046683655)))) (node (node (node (node (lf 1597573) (lf 16643981329) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 16174948559) (lf 17114710206)) (node (node (lf 1187977) (lf 138554169589866) (lf 1187977) (lf 1187977)) (lf 12349374612) (lf 1135028616763637916) (lf 3309863)) (node (lf 1269787) (lf 8523341871) (lf 15906726059) (lf 3457381)) (node (lf 11476983971) (lf 15637979273) (lf 9372026984762366017710) (lf 12483338298))) (node (node (node (lf 1613957) (lf 139648178307096) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 121510599237781) (lf 3350935)) (node (lf 46731190542357) (lf 1515689) (lf 12913288354633530064926) (lf 3178813)) (node (lf 981871590655615122) (lf 4094042145) (lf 8389501005) (lf 3285391)) (node (lf 56628003266595) (lf 120410282221763) (lf 141303419363537) (lf 16912523388))) (node (node (node (lf 630801) (lf 131953878499386) (lf 630801) (lf 630801)) (lf 7449468967) (lf 118761685827734) (lf 3326221)) (node (lf 10268893331) (lf 32439015923739) (lf 196819964190790) (lf 3342661)) (node (lf 1302559) (lf 13624729795) (lf 62129856929895) (lf 3408249)) (node (lf 31339370061861) (lf 14027432139) (lf 25233924152) (lf 14630469639))) (node (node (node (lf 9961593105864873607174) (lf 136353804124246) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7583703085) (lf 121510733373595) (lf 3473689)) (node (lf 10330428900450345598996) (lf 68723570860061) (lf 136904835915945) (lf 3473749)) (node (lf 270365) (lf 14430036163) (lf 110621361578709332567638062) (lf 3383707)) (node (lf 8560118005452542083208) (lf 647243) (lf 208915598770236) (lf 11274616849)))) (node (node (node (node (lf 1335443) (lf 17046683665) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 6107603027) (lf 141304224751857)) (node (node (lf 1204243) (lf 139654083887216) (lf 1204243) (lf 1204243)) (lf 12819308695) (lf 1040475) (lf 3195179)) (node (lf 10404368998033204142098) (lf 11732696719070832476190) (lf 1071986469458493610) (lf 3408231)) (node (lf 2751766563) (lf 1044953874094915720) (lf 1974385) (lf 14362386518))) (node (node (node (lf 319495) (lf 119858042454056) (lf 319495) (lf 319495)) (lf 15906218149) (lf 120960776315028) (lf 3514795)) (node (lf 10537312403) (lf 16711622825) (lf 1892547) (lf 3309887)) (node (lf 2214830101) (lf 1441185969645944864) (lf 132507057873101) (lf 3408241)) (node (lf 11745435815) (lf 129206509461699) (lf 141303419314385) (lf 1105937))) (node (node (node (lf 630829) (lf 117661971955796) (lf 630829) (lf 630829)) (lf 16040468655) (lf 119311441764505) (lf 3260687)) (node (lf 14429659287) (lf 105016045559963) (lf 1612349146650951718) (lf 3342663)) (node (lf 253975) (lf 46734412128323) (lf 69826572574823) (lf 3506553)) (node (lf 10920724719606218145800) (lf 14027432133) (lf 141303956185273) (lf 15704342535))) (node (node (node (lf 1302663) (lf 128657491050586) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 120960977551514) (lf 3277083)) (node (lf 84122774184073) (lf 12685107373) (lf 16175145129) (lf 3473751)) (node (lf 88521156264080) (lf 118211393151171) (lf 132507192090799) (lf 3539327)) (node (lf 32438747504683) (lf 14027448523) (lf 141304224522429) (lf 14227767313)))) (node (node (node (node (lf 1089541) (lf 116558433779736) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 5839151123) (lf 141304157634800)) (node (lf 3422773267) (lf 12349390998) (lf 712735) (lf 3440943)) (node (lf 102814874558611) (lf 140200551866543) (lf 62129722712109) (lf 3391851)) (node (lf 95119098552483) (lf 58829979623499) (lf 62129722499121) (lf 15436128358))) (node (node (node (lf 1368199) (lf 136350717116456) (lf 1368199) (lf 1368199)) (lf 3288719403) (lf 1761367) (lf 3211529)) (node (lf 14295474325) (lf 16711622809) (lf 128658297077922) (lf 3440961)) (node (lf 10537361557) (lf 4765294659) (lf 139104396091597) (lf 3506545)) (node (lf 15503515811) (lf 1053955576194228418) (lf 9445818464107209818288) (lf 11274616839))) (node (node (node (lf 1679505) (lf 131955623329876) (lf 1679505) (lf 1679505)) (lf 12819226791) (lf 16711885013) (lf 3195157)) (node (lf 14429708439) (lf 104466222637210) (lf 16040911047) (lf 3293515)) (node (lf 10671579287) (lf 14295802051) (lf 69826438324327) (lf 3375485)) (node (lf 101716705222821) (lf 15906480325) (lf 140754200363192) (lf 16643981319))) (node (node (node (lf 1695903) (lf 139652607492186) (lf 1695903) (lf 1695903)) (lf 1080961229026295952) (lf 121510733455517) (lf 3522851)) (node (lf 101715094446217) (lf 139100906021021) (lf 61030211084363) (lf 3342687)) (node (lf 3422855203) (lf 14564253893) (lf 140203907735759) (lf 1187845)) (node (lf 10994520702001000833058) (lf 16040714443) (lf 139104060407996) (lf 14630469649))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15704662122) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 7583965261) (lf 17181958382)) (node (node (lf 270353) (lf 139653412798566) (lf 270353) (lf 270353)) (lf 12684927125) (lf 1135028616763703500) (lf 3326245)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 16040960235) (lf 3375461)) (node (lf 11208532131) (lf 14564253833) (lf 140203773452495) (lf 11274616837))) (node (node (node (lf 1122437) (lf 131951596797976) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 1531270608053633044) (lf 3227907)) (node (lf 1220629) (lf 8120639529) (lf 8523571231) (lf 3277107)) (node (lf 120409073901723) (lf 4228358193) (lf 7584194637) (lf 3309933)) (node (lf 1368103) (lf 12175328519692063703115) (lf 1657386792527724592) (lf 16643981317))) (node (node (node (lf 6198790635083801870468) (lf 119859250413626) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243499) (lf 14497276102) (lf 3244301)) (node (lf 10256524826167014998022) (lf 33539064487979) (lf 195720318058532) (lf 3178821)) (node (lf 14832345237) (lf 13356277955) (lf 1135037413930401964) (lf 3473779)) (node (lf 31338833174565) (lf 5436448837) (lf 2039929) (lf 14228185172))) (node (node (node (lf 253969) (lf 126458199326806) (lf 253969) (lf 253969)) (lf 3288719401) (lf 1794139) (lf 3277079)) (node (lf 18143619768329) (lf 4094124077) (lf 136905372803303) (lf 3375445)) (node (lf 270367) (lf 56630687948871) (lf 69826438291535) (lf 3506557)) (node (lf 6789194545579406164104) (lf 663631) (lf 208915598770236) (lf 17046757502)))) (node (node (node (node (lf 1204359) (lf 16644186232) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 16174948557) (lf 141304359002361)) (node (node (lf 1319057) (lf 139653681234026) (lf 1319057) (lf 1319057)) (lf 12617810068) (lf 1135028616360984732) (lf 3408169)) (node (lf 50031738724379) (lf 8523341855) (lf 16040943819) (lf 3506533)) (node (lf 1368227) (lf 1044953874766020804) (lf 8855513644349823500462) (lf 14227767301))) (node (node (node (lf 1105927) (lf 102265856147496) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 121510330671253) (lf 3416479)) (node (lf 10182728842672787832836) (lf 1515673) (lf 663585) (lf 3277117)) (node (lf 981886983952629915) (lf 11806195463340117327904) (lf 8389500973) (lf 3309935)) (node (lf 10846892702916925472774) (lf 129206375243971) (lf 141303419347177) (lf 17046683653))) (node (node (node (lf 368645) (lf 136351925076026) (lf 368645) (lf 368645)) (lf 7449600047) (lf 14430027926) (lf 3162383)) (node (lf 118207768879251) (lf 11584834534455804051498) (lf 196819964190758) (lf 3162439)) (node (lf 4228128799) (lf 1630403) (lf 69826572574827) (lf 3424633)) (node (lf 26940786647049) (lf 13758980293) (lf 25233924152) (lf 14630838362))) (node (node (node (lf 1302673) (lf 138552827412566) (lf 1302673) (lf 1302673)) (lf 7583703081) (lf 14765744330) (lf 3490073)) (node (lf 10330428896601853558792) (lf 8389107757) (lf 15638257833) (lf 3490133)) (node (lf 270361) (lf 14430101703) (lf 132507192090855) (lf 3408255)) (node (lf 8560118009301034123400) (lf 647239) (lf 208915598770236) (lf 11275477032)))) (node (node (node (node (lf 1597587) (lf 17046839422) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 5704933443) (lf 141304291885304)) (node (node (lf 1543675923) (lf 138555109113976) (lf 1543675923) (lf 1543675923)) (lf 12819161239) (lf 745503) (lf 3244331)) (node (lf 87421711769747) (lf 12819325103) (lf 1941613) (lf 3424615)) (node (lf 3020202019) (lf 1044953874766020744) (lf 62129856946257) (lf 14630469637))) (node (node (node (lf 581639) (lf 126455112319016) (lf 581639) (lf 581639)) (lf 15906349229) (lf 118761551593620) (lf 3547567)) (node (lf 14295408787) (lf 16711622809) (lf 1892515) (lf 3350935)) (node (lf 4093911069) (lf 1441185969377509408) (lf 132507057873069) (lf 3441009)) (node (lf 127005338443943) (lf 129207314800843) (lf 141303419314353) (lf 1187975))) (node (node (node (lf 9887797121271134814212) (lf 119860995244116) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 16711885015) (lf 3293455)) (node (lf 10671546515) (lf 103916399583387) (lf 15638257863) (lf 3162443)) (node (lf 516127) (lf 5704818755) (lf 62129856897103) (lf 3539321)) (node (lf 10920724719606218129416) (lf 14832771277) (lf 141303956054201) (lf 15704580202))) (node (node (node (lf 1433735) (lf 131956025983066) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 14698496154) (lf 3440925)) (node (lf 101715094462613) (lf 12685107357) (lf 16712016041) (lf 3391835)) (node (lf 1335331) (lf 127008023044291) (lf 140203907735783) (lf 1105925)) (node (lf 58827831877675) (lf 14027448519) (lf 140754468831452) (lf 14228267092)))) (node (node (node (node (lf 73733) (lf 117657945423896) (lf 73733) (lf 73733)) (lf 4094009381) (lf 1744981) (lf 3162371)) (node (lf 10134659219) (lf 104465954029718) (lf 1040463) (lf 3178801)) (node (lf 120407060603027) (lf 140200551866527) (lf 8389501035) (lf 3441003)) (node (lf 11342749859) (lf 58829979639883) (lf 1657386792662171728) (lf 15704342533))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 3288719399) (lf 5839151175) (lf 3227913)) (node (lf 7822122132367603810436) (lf 136901614182553) (lf 7315431461) (lf 3473729)) (node (lf 12684861595) (lf 5033730115) (lf 139104396091565) (lf 3539313)) (node (lf 15503581351) (lf 1679437) (lf 9445818464106941382832) (lf 11275395112))) (node (node (node (lf 1417373) (lf 136353669906516) (lf 1417373) (lf 1417373)) (lf 16040452263) (lf 14564368537) (lf 3227925)) (node (lf 7895918115861830975622) (lf 855787295844155546) (lf 16040911015) (lf 3342667)) (node (lf 12819095707) (lf 14295867589) (lf 61030076833871) (lf 3391869)) (node (lf 97318121808009) (lf 15906611405) (lf 140754200232120) (lf 16644104312))) (node (node (node (lf 1695919) (lf 128658296356966) (lf 1695919) (lf 1695919)) (lf 3959840803) (lf 139103053766861) (lf 3178789)) (node (lf 119309428007061) (lf 16980091053) (lf 1630363545496281162) (lf 3408225)) (node (lf 2886000675) (lf 15637995717) (lf 140203907735727) (lf 1089553)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 2089087) (lf 14630920282))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da44ec2a30511 0x354225489f8176 0x228e1b184d29143 0x172c3a0876d0e95) (w 0x18c43b148a58b8a 0x1b2454c5e5114f 0x1d6c32848ab8ca2 0x22b6003806d0c46)) (q (w 0x11ba457c373088d 0x14e403248b1876e 0x1d6437048b38a76 0x18e43a585c8916b) (w 0x22d645a864e916f 0x190a45cc1930985 0x1c02b861f0eb2 0x12e425d801a9177))) (q (q (w 0x187e30f8006917b 0x191245fc54d099d 0x1944312c0570c4a 0x230617e88b28ca3) (w 0x1092461c47f00c9 0x1c32462c62f0dd2 0x1d4c26088c78c66 0x232e09484709193)) (q (w 0x1092466c31f0c19 0x1cec38c48cf814e 0x1c243b0874c91a3 0x2356308860691a7) (w 0xf4c2fb48d78afa 0xf4c116806491b3 0x237625b801a91b7 0x20246fc6130c0d)))) (q (q (q (w 0x1db438d48e184c2 0x13fa471c75d0e37 0x146428048e58a3e 0x16241ff808091cf) (w 0x23861ff88e091d3 0x23ae36b87590d8d 0x1122476c23d03f9 0xf4446c48ef88a6)) (q (w 0x23c63b6871291b3 0x16fa479c2b10539 0x105421348f58aee 0x23e63a486d291ef) (w 0x133247dc7510ee1 0x139247ec36707e6 0x174247fc4e90aee 0x240e31c89018e96))) (q (q (w 0x1a2a354c6390d51 0x1cec3a9468b8e92 0x18bc38484c4920b 0x24262e789078e9a) (w 0x1cda485c0250046 0x1d2a486c74f0ea2 0x2446266890f91e2 0x1d2c489c76d0ed5)) (q (w 0x15542e88603122b 0x246615d85e0922f 0x1bb248dc7610dd1 0x1bba48ec70d0e76) (w 0xab414e491f8c6a 0x248e3a685cc9243 0x1a4a492c3b908ed 0x8447b4905920a))))) (q (q (q (q (w 0x1d7c2f448f7804a 0x1d843af49278c5e 0x17a4495c74d1253 0xddc227492d8ba2) (w 0x24c62bb8608925f 0x11da499c1d30f0d 0x18cc3494935876e 0x24e617585e8926f)) (q (w 0x109a49dc2b10535 0x24f601280210826 0x130a49fc2f905b9 0x1d6c33949418a4a) (w 0x250e1f986028ce7 0x172a4a2c4f71231 0x251e35e86310e9e 0x25263a787510d79))) (q (q (w 0x1d3a338c7590ce1 0x23ec301494b8c62 0x2536229894491f7 0x1d544a7c7050cdd) (w 0x1924a8c5cd01e6 0x1d8438449538a7e 0x18d43aa85cc92ab 0x13dc49949578cde)) (q (w 0x177a499c023003e 0xd8c26649598562 0x17a431a876692b7 0x18c438046ef8dde) (w 0x257e22b895892bb 0x24824b0c25d0101 0x7c4a849638372 0x22dc3b549518042)))) (q (q (q (w 0x25424b2c603116f 0x181a4a8c16f0552 0xc6c16e49678b0e 0x69c49985dc92d3) (w 0x133a499c8f30562 0x1554266496b8aaa 0x25be45386ea92db 0x1e3a377c6ef1279)) (q (w 0x1772377c6ef08ba 0xa943c3897189ee 0x14f44a949738546 0x9401184c492a7) (w 0x25de12e832492eb 0x1a424bcc9130e0d 0x1c4c26946918ea2 0x3ca4bdc9010c72))) (q (q (w 0xac42f0497d82de 0x26061b1844e92ff 0x260e31786e90851 0x11224c2c5250bc9) (w 0x261e3c980c108ae 0x1e2a4c4c12908ed 0x183c18d87ab05d6 0xc14199849b0f5e)) (q (w 0x19ac31886bd1276 0x5bc00f802101e6 0x18cc34989329317 0x8400f80f30cda) (w 0x261c060898b02de 0x251415287868cdb 0x24ce24d87ae8d27 0xbac377498b8636)))))) (q (q (q (q (q (w 0x24ca377c98b0f16 0x24ec37787ab0c1e 0x30433689730d26 0x18b432c466d930e) (w 0x25443d3462d80da 0x14942f346598cda 0x195439686b28cdb 0x1ace47887068d27)) (q (w 0x1bbe15e84630bc1 0x1bc2499c4630bbd 0x15c446f49518eda 0x261e489875c92e7) (w 0x24f43c9498b8bca 0x18cc38684c4931b 0x246c3a6498f8dda 0x17344c1874c9323))) (q (q (w 0x264e28f879e9307 0x17224cac1bd0539 0x1d342e449979296 0xa724cdc62f1333) (w 0x234c2e4499d8366 0x26861b9844a933f 0x113a461c4811185 0x4aa1c0c4490702)) (q (w 0x11bc22780a30902 0xf6c1b049a388ee 0x269e0dc81ee934b 0x17ec2fc848512a5) (w 0xd241e783609353 0x1b5e3ac86d69357 0x15ac32b86fb0e5d 0x266c3af49ad80da)))) (q (q (q (w 0x146c4d8c5e5135f 0x26d6454870a9367 0x247c21249b78982 0x202a4ddc7671373) (w 0x26e43aa49bd8b82 0x26fe28f85e49373 0x187a4e0c62f0ebe 0x11bc3ff461f8c42)) (q (w 0x27164cf84c09387 0x1fba454c8a90e9d 0x12544e149c783d6 0x272632180569387) (w 0x23d24e5c4150845 0x23d604980910c22 0x133a4e6c16f01d9 0x27462a589cf834e))) (q (q (w 0x1d2c2e782b5101d 0xa8c26887130c72 0x7c42a581a706c6 0x13d42df81eb0726) (w 0xd4c0498091011a 0x274e38481930982 0x274c28b84f50b81 0x204a4e9c0930122)) (q (w 0x205c30889d5937e 0x18e438984cf0aba 0x174c40785c90e96 0x2340f381f1034e) (w 0x201c156875f0122 0x14041e283a293af 0x275c4e949d98a0a 0xad40f849d38326))))) (q (q (q (q (w 0x275e048808d09ee 0x69c4edc2ad03cd 0x1d2c31c8713099e 0x2344eb880f0b92) (w 0x202c2a681930122 0xce24e9c80713a6 0x16ea4eec21f0432 0x16c2bb88f50a8e)) (q (w 0x277e049809100ba 0x278610f82190661 0xce2328c65100d9 0x1d6c31149e382de) (w 0x279618282a08c47 0x24404681b913b5 0x274e4e988030326 0x17da4edc5190981))) (q (q (w 0xb9414449e78c1e 0x27ae30a85f693d3 0x22ea4f6c3510779 0x1df404180a9015a) (w 0x104c21289ef8f66 0x1fdc3f5835906ae 0x115c3fd845d08c6 0x1fbc0ca81990dd2)) (q (w 0x147c2f349f193a6 0x145c28c89bc93e7 0x13044dec0930122 0x27d640385d70bb2) (w 0x109c4fbc0a70519 0x10b414649f98826 0x1464409880b13d6 0x201c26085170a3e)))) (q (q (q (w 0x139c30a85dc93d7 0x27e44f587f693f7 0x108c20b89ee93d7 0x1fdc26085210852) (w 0x1fec22d84530fd6 0x201c4f889f513d6 0x66438486e90326 0x27ae4e987ef032a)) (q (w 0x19bc19c81cf01e5 0x1d5431886350d7a 0xaac0b785d10e9e 0x14841ac84c093e3) (w 0x27c617289f093eb 0x64c14489f993ee 0x274c3f789eb101e 0x105c20c88ba93fb))) (q (q (w 0x27f422c87ea93ff 0x280615185d093fb 0x1fea501c3530871 0x198c0644a0588a2) (w 0xc240e7862101e2 0x15c19983390c86 0x2a405687f302de 0xa3c17289f105f2)) (q (w 0x18c431a86bd0cde 0x20c500874f0eaa 0x1fac15187b30efa 0x27f450287f713ea) (w 0x1fbc0c981990ff6 0x1c244f5880f13a6 0x11dc3ff4621900e 0x2841de8425082a))))))) (q (q (q (q (q (q (w 0x188405380bf002e 0x1cc02e80590f02 0x275450287f70dd2 0x1fec22c875f100e) (w 0x190e14085c48c43 0x29c331c2af0519 0x64c232842513e3 0x1ba43fb8413087a)) (q (w 0x190a4fec9eb0c42 0x2ec146441d883a 0x27ac4fc880e8c87 0x1fbc4fe86430fd6) (w 0x64c144819313a6 0x27e615189cc8c87 0x182c2fe86110a89 0x17402d849b102e))) (q (q (w 0x39c19b89d5060a 0x18c435e875f039e 0x29c4fc842d0e9e 0x173c3aa86350cde) (w 0x27ac40789fd0546 0x1fbc3218621100e 0x19bc053897d13a6 0xa8c2e787550c6a)) (q (w 0xa3c4f5880f0c86 0x117c3f540e78326 0x200a073c9fd01ce 0x18242a58577099e) (w 0x71440b880b0c22 0xce4182830b04de 0xbe43f9816f0666 0x18e438989f31026)))) (q (q (q (w 0x1d3c31886bd0e96 0x1fac17282a30b9e 0x203c32180e7055e 0x1d7c4e987ef13d6) (w 0xaac2e840e7900e 0x190e2ae84ce8c6b 0xa22337c99b01cd 0x229c385497d8562)) (q (w 0x202c45f8802914f 0x7c40d384f309da 0x266e048808d03ce 0x1fea4e9c8a713e5) (w 0xac440749d588ae 0x64c14649eb8cde 0x27f615280f293f3 0xa9407981cf065d))) (q (q (w 0xb9414d830502de 0xa944e680c10512 0x1fbc4fc80a70326 0xcbc23187ea865f) (w 0x17b2197c1931336 0x27ac19745ed92de 0x1aec38a866f101e 0x201c073862f0cd2)) (q (w 0x104c2f6842481cf 0x17b624d8816865f 0x1d8c318870b0985 0x204c28f89f312df) (w 0x17b24cdc0e7100e 0x157426649eb8c1e 0x281614285dc93f3 0x5404f81c10539))))) (q (q (q (q (w 0x117427b84eb017e 0x1c43db80590f02 0x3844f58a050bb2 0x1b024cdc2e51336) (w 0x1dd419986378c6e 0x5400b84bc8d83 0x266e4cd89d4940b 0x1d344eac2a90b9d)) (q (w 0x281e26187090c5e 0x28264cd880f01ce 0xcca505c6110bed 0x283e1858a0d82de) (w 0x113c3fd4a118552 0x27c266841306c6 0x1fdc05f8803084a 0x16f4216854b0aee))) (q (q (w 0x284440b86111416 0x18c438986e90d7a 0x1d343a786390c5e 0xbe43f989d50e96) (w 0x147c28c88131016 0x266c4078a090a2e 0x24402c878105ca 0x38405388070126)) (q (w 0x266e30885f88c63 0x284504c3bd08ed 0x1224508c0bf002e 0x147c40985fd085a) (w 0x17402c87810a2e 0x18c4070880700e6 0x285607384c29427 0x284250bc99f1426)))) (q (q (q (w 0x15142fe8a11885a 0x1e0450b880f0c2a 0x1cc02e805b00b2 0x130a50bc63101c2) (w 0x17343a6862f0e12 0x1854503880e9433 0x286e2168488940f 0x285c50385450bfa)) (q (w 0x39c02e805b00b2 0x17ea503ca130c62 0x17402c87811422 0x3843188a0700e6) (w 0x17402c8a1a9423 0x281c3188a110bf6 0x229620988a48c63 0x269a503c99f0985))) (q (q (w 0x2846048808d0546 0x204c50bc9b50985 0x104c2124a1b81ce 0x287e15d85dc943b) (w 0x18c650986311435 0x1d3431786e91439 0x2ec05387f70b92 0x284e40786310fd6)) (q (w 0x1fac50984590ff5 0x18c43f584630c62 0x26f430a88128c63 0xad44d34a138a3e) (w 0x1332510c091011a 0x1bb450e4a238a96 0x18ce261870d0c66 0x1fdc0738807137a)))))) (q (q (q (q (q (w 0x147c50d49bd88ba 0x17b44de860f1026 0x146431949bd900e 0x1fdc4de84f11016) (w 0x18ce073880708ba 0x13dc146818b0349 0x1764318805b0f02 0x286e2098422937b)) (q (w 0x202a512c26f0b41 0xd82509c5191426 0xd8c22e83930696 0x16fc401854b099a) (w 0x1743c0861313be 0x17b40498091011a 0x130c38386390e26 0x201c07389bd1426))) (q (q (w 0x15c429985bc944f 0xa2a514c0930122 0x25443a54a2b814e 0x28be3078958945b) (w 0x1d3a518c2e50bd1 0x12d446e495d92ba 0xe4a46ec7b70f02 0x1743c0837b06c2)) (q (w 0x24c04680730f6e 0xd3c1a583929467 0x28de1728a2a946b 0x171251cc2b10bb9) (w 0x123a3a0c6390e82 0x2fa51dc05d00b2 0x1643c080d501b6 0x28fe4dc85ce947b)))) (q (q (q (w 0x1c5a520c5330b25 0x115c2f04a438ea2 0x25764ae85c8948b 0x16ea523c5170981) (w 0x24c04885bf0be2 0x1fac05d810a9493 0x35422a81089497 0x23415182a90fd6)) (q (w 0x2dc1474109811e 0x293e1b18a22949b 0x2612528c54d0999 0x200a529c62f0ebe) (w 0x24ea52ac8070966 0x13c430c4a578182 0xac452cc5e10bbe 0x4242e54a5b88a6))) (q (q (w 0x297e45485ca94bb 0x2612530c6170b79 0x298e3b586390eba 0x1dac532c76d0e65) (w 0x23c6478875c8ed7 0x172c454c5251151 0x18bc3af85e494cf 0x201c2b885bc94d3)) (q (w 0x17402c848c94d7 0x29be288821094db 0x144445e80a305c5 0xac414c84df0b1e) (w 0x1edc3c086131276 0xa62538c07300e2 0x1d345008803139e 0x1d7c31c862f0e26))))) (q (q (q (q (w 0x18742bb85e90eba 0x18342a58a71101e 0x18be2fa881305ca 0x1e0446e88bd0b1d) (w 0x18e603980710f6e 0x17ba4e7c5250981 0x4a431c492b9256 0x4b400a8a6e8c73)) (q (w 0x183416d82dd0c72 0x1c4037805b00b2 0x238c28046398c5e 0x29be28c84c29403) (w 0x1c402d81910421 0x15c43064a7185b6 0x18bc31c8a7114e7 0x5c0948a088c5f))) (q (q (w 0x29c64df88068c73 0x1792317c31b0c5d 0x1c143814a758a36 0xaac50887ee8e07) (w 0x29de0b784b09423 0x114453cc4910ff5 0x29f638c84cc94f7 0x29ec2444a7f8e76)) (q (w 0x29ee3ff805900ba 0x1722540c9110b91 0x194c03648a99152 0x146433784c29507) (w 0xc2c301466f900e 0x17244c88422950b 0xa8c08587ea9323 0x1ce639d8738950f)))) (q (q (q (w 0x1782544c3050531 0x125440b4a8b89d6 0x29b43ff860f151b 0x2a4627585da951f) (w 0x9bc3f582bf0fdd 0xa8c199833102de 0x292452085c0857f 0x24c048807100e6)) (q (w 0x2a4e39c86be9483 0x2a3e53d8a8f12b1 0x15742de8533100d 0x2a5604980910a96) (w 0x13341b1844714f1 0x17243a9873b0e32 0x2a3c4078a7b0ffe 0x125440b86070a96))) (q (q (w 0x2a3254bc8030ffe 0x2a5c53687ff0c22 0x240e481871294db 0xe5c1cc835d06f5) (w 0x24c04687b700e6 0x1bd646886f4951b 0x2a5e30885770c0d 0x1fea54cc4910ffd)) (q (w 0x29ec5368a99115e 0x201c06d88bc94db 0x1cec38c84cd0a9a 0x1e043db85cb0ea6) (w 0x111c1b184490212 0x2a3c4078a6d1016 0x22bc4014a6d94f6 0x1ffc53c8a7b14da)))))))) (q (q (q (q (q (q (q (w 0x29b602c805d0912 0x22f4266854d100d 0x1edc06d83731006 0x6a53cc3630f02) (w 0x29ee147834f0316 0x1c642238a790891 0x29e62e487530e76 0x2372547c3050c05)) (q (w 0x2a661b9844f01b6 0x5bc258859b066d 0xa843f582a3060a 0x13340d38459053a) (w 0x200c1b1844509a6 0x36c45e866e888b 0x1e043db8445089e 0x1d3c3a886bd0e02))) (q (q (w 0x1c243a9873b0e32 0x2a642e4874d0ec2 0x288c303444594f2 0x842511c96d102e) (w 0x295253cc191117a 0x1fca52ac5550a9e 0x181c54cc9390c5e 0x17243a687610ebe)) (q (w 0x28c5044a9b9026 0x15c45384a9d802e 0x1d343b0875f1536 0x204c222880b0b92) (w 0xc6c4f689a294e3 0x1cec38c84cd06c6 0x200c2a585c90ea6 0x28a454b860b0c0e)))) (q (q (q (w 0x1cc02e8a710c22 0x11144058a6d00de 0x1e043db88bc93db 0xda254dc0db14e3) (w 0x13143a4833d0da6 0x92c03686210ca6 0x2a6c250849f0c06 0x1ecc04184cd099e)) (q (w 0x1d843848803088e 0x1d4c39d87190e9a 0x17243a787510ee2 0x18863fd89ed102e) (w 0x1edc2ae88bd100d 0x18844f688170f02 0x23743fd80db1006 0x173a310c7fb01b6))) (q (q (w 0x205c54a82a91222 0x17d453d46539006 0x18841b188dd0ca6 0x36c51e80d50fd6) (w 0x111440587810f6e 0x29b423d87fb13da 0x1cec2a58a7c8c43 0x27541c287531492)) (q (w 0x202c40183630fd6 0x2922329c459088a 0x112432984d709ba 0x11144058621089e) (w 0x171c30b44dd8ff6 0x15bc28f88068c43 0x24c04885170b7a 0x1fcc28882da8adf))))) (q (q (q (q (w 0x152c30183051272 0x15bc17285bd0b26 0x1dc42f285e90a2e 0x1d3c3b087510ebe) (w 0x1c403985cd0e9a 0x111440580930122 0x11164f688171026 0x16c3c087b714f1)) (q (w 0x1884222451180e2 0x424247444593da 0x426222805900ba 0x422222c451115d) (w 0x296a084c7fb09ba 0xd3c50444dd8bfe 0x18bc095856f917a 0x1edc039805d12b2))) (q (q (w 0x111c03780590f02 0x29b43fd8109101e 0x23bc06d84dd102e 0x16402e848f08a6) (w 0x13763fd8109101e 0x11da310c26f066d 0x29fc3b945138a26 0x15bc16d812a8ca7)) (q (w 0x1edc039805d0a22 0x144603780590f02 0xa2a2b7c7510cd5 0x17d428886d3852a) (w 0x1374223847b147a 0x1fec536844901b6 0x115c084880f12b2 0x4263fd8109101e)))) (q (q (q (w 0x285a26ec7510e15 0x204c4038a1301ce 0x175c5154511937a 0x14443198a390bea) (w 0x176a288c109137a 0x278a2ebc10913d6 0xadc3f787eb04de 0x1d7c3b086bb1442)) (q (w 0x18bc3f982eb0bd6 0x4242f082a30bda 0x175c409880b0a36 0x17b2319c8070a22) (w 0x4242ed86330c26 0x1cd2288c4eb0a22 0x24462cf863394d2 0x1442375c7510dd5))) (q (q (w 0x181c40b45118966 0x28ea4dec54b0aaa 0x261440949e388ba 0x284e1a989ce93db) (w 0x24c04683630721 0x1d843af89ec942f 0x144440184cd0e2a 0x285c1a989b693db)) (q (w 0x204c4f1852513da 0x155454c881693db 0x144440189ed137a 0x9bc2d34a219026) (w 0x28f60d384d29457 0x10dc04f829d142e 0x1aec15f8a13117a 0x1d443b0870b0e2e)))))) (q (q (q (q (q (w 0xbac51087630ebe 0x18bc30687f3060a 0x15544de8807102e 0x278c4f6854b0a9a) (w 0x144440187810f6e 0x2a32317ca3b1026 0x1444084843d09e2 0x1174317880b1476)) (q (w 0x13c42eb462f9476 0x13c452045d78c5e 0x1d7e31786150a22 0x1d7c5148a270bad) (w 0x175e31781090c2a 0x4223afc60f0c0d 0x13dc3f749e38bda 0xafc19985dd054a))) (q (q (w 0x183c51142bf82de 0x200c2eb880b0c5e 0x14a426149ed8a22 0x3c40d481c913de) (w 0xd6415289cd099e 0x11041c984f70fde 0x2344f6836306ca 0x5bc335870b0126)) (q (w 0x183c4de84630fd6 0x1fdc2eb880b13c6 0x424288880308f6 0x108c1a98a6d0c5e) (w 0x42423d87f70826 0xafa0e4ca6d0c5e 0xe4c3f585d9146e 0x10941b1835308c6)))) (q (q (q (w 0x23435e84cd0846 0x110630784130126 0x176615888b90511 0x1fdc22087510391) (w 0x200c4de810908f6 0x183c30583050a22 0x202c536862f13c6 0x275c3f741c98bae)) (q (w 0x130c2d0819304de 0xafc17285f90a2e 0x1c3415fc4630fd6 0x1d8439d86bb0e6a) (w 0x26f40e486e90dda 0x182c18285111006 0x202c31789e30c1e 0x1ae415f41c98bae))) (q (q (w 0x1d843b687090e66 0x26f40e487150e26 0x144440185d71016 0x278c307860b060a) (w 0x28bc2f641c98c5e 0x7260e481090c5e 0x4ac15fc31b0541 0x30400b834d08ee)) (q (w 0x134c221837b034e 0x285c38c86f10722 0x1d2c1a9873b0eda 0x1cc2e489910ea6) (w 0x23403780590f6e 0x132c209843d0126 0x1106060844280b3 0x1fdc24d8059102d))))) (q (q (q (q (w 0x14464c7842280b3 0x22f22ebc3050c19 0x1edc15c8101019a 0x29c047808d0f02) (w 0x132c40584f90cde 0x1d8437484250e12 0xd4c1c985c90e9a 0xd8c4c8808d0126)) (q (w 0x104c407805908ca 0x29b423d843d0fee 0x22b2317c1090392 0xccc3f9841d02ce) (w 0x6a430583050636 0x152c17284cf0356 0xa9c28b85bd1336 0x13d407387ef0986))) (q (q (w 0x205c31786111452 0x1d0c38c86bd0936 0x1cec3a883930e12 0x1d4c3a783530ec2) (w 0x1df42e489910e9a 0x24c048808d0106 0x1643fb84130f66 0x29b423d81c9101e)) (q (w 0x4241b2836706c6 0x19543968666883b 0x1274063c06d018e 0x134c221824d012e) (w 0x1bc421284cd11fa 0x1cec3b686e90e32 0x1d343a9874b0ec2 0x1194070841d0b92)))) (q (q (q (w 0x203c3d9808300b2 0x1fdc209843d0392 0x1660848a6d08f6 0x2a5c40584b30cdd) (w 0x110220ec1c9101e 0x10741c8810306c6 0x1094053849b102e 0x1db438486e90de2)) (q (w 0x1d343a583530ec2 0x23c04685c91322 0x104c0e4880f0126 0x424536847b0fee) (w 0x2a5c405441d9006 0xc143104441902e 0x39424d88170c1a 0x110c3f7880b01c6))) (q (q (w 0x136c27784e9084a 0x1ba435e86f106c6 0x1d443b683910732 0xd4c3f584650ec2) (w 0x10743a6874f0e96 0x24c04685c91322 0x11ec3fb8413087a 0x203c53688030212)) (q (w 0x181a02cc0590392 0xb421c40e38c3a 0x1acc26040e58052 0xd241de441d899a) (w 0x18863ac864e89b7 0x182a317c161089d 0xc74304464f8646 0xf44b0466b8afe))))))) (q (q (q (q (q (q (w 0x13ce2798a1e8d67 0x212a374c7430b89 0x51405f46f185d6 0x176a384c28d0512) (w 0x35422445db8c26 0x121424180648e17 0x1c6612d82108e1b 0x180a38bc8fb0e2d)) (q (w 0x236403246538ca6 0x11c42378237027e 0x1d3e23d85fb0e87 0x22f6030805f0a89) (w 0xa6247dc1bd0541 0x1d6436749618372 0x150403185428d9f 0x150e49487348a83))) (q (q (w 0x215a3acc5a10bce 0x2994389498f8836 0x26f629287588e27 0xb6a4ebc51b10b5) (w 0x22d403649e3841a 0x152c30648b58812 0x27be2c0860c93db 0xb6a509c22905b5)) (q (w 0x146442d4a21831a 0x1b263ad86c89447 0x1a365c7490d95 0x1a4c03646238c46) (w 0x289e28d85e68d27 0x192e02b86fb0c95 0x1914296852f00ad 0x8b410846458eb6)))) (q (q (q (w 0x1886310806c945f 0x19251bc20705b5 0x215251dc5350a6e 0x1d8438e4a418836) (w 0x2926022810a8e3b 0x1c82495c92b0b99 0xedc20047218e76 0x1dae3b5860294b7)) (q (w 0x29960cf81a30421 0x136a4d5c02d1355 0xac0d244db879e 0xd860168360834b) (w 0x5c20e0c03d0381 0x24413d4171811e 0x37e01d80de84f7 0x23b2470c03f11c1))) (q (q (w 0x23c0ba4215842a 0x11e01c804682eb 0x9f20b9c08f02e5 0x24413c427d8122) (w 0x2fe01480be84f3 0xdea208c0930821 0xb44d2437b807e 0x26963088a2891db)) (q (w 0x10a057c021015d 0x22c2044043803e 0x10600f80408813 0xda21adc02506b5) (w 0xd40d84369806e 0x6be01a81ae8363 0x66a064c0330191 0x224138419b8046))))) (q (q (q (q (w 0x23a601f88e884e3 0x1a313c627000d 0x18ac00346298c52 0x18ae3248056800f) (w 0x15a323c64700ad 0x195403640578c9a 0x1b632b806c8c93 0x4ea326c6770275)) (q (w 0x19ec0c2413b8cf2 0x61633e81848cab 0x942112c69b0449 0x1a9414142518d3a) (w 0x19de35182828caf 0xd12141c6a70505 0x1d1c2e243458d8a 0x17163a285c48cf3))) (q (q (w 0x4ea112c73b0449 0x1c141a2413b8e0a 0x6163618184868b 0x1aaa32ac76d0ca9) (w 0x1d8437b467b8ec2 0x1a6e3b086e88cfb 0x19722e2c7510b89 0x1d6c340465d8eb6)) (q (w 0x1a563ad86948d03 0x1c9234ec75b0db1 0x1d6c33b46a38eb6 0x18fe3a4863e8cef) (w 0x199232fc7490cbd 0x1d2434146658e92 0x189e3a486268d07 0x18a232bc7490cad)))) (q (q (q (w 0x1cb431546298e5a 0x192639686488c57 0x1b2352c6fb0db9 0x1adc320406d8df6) (w 0x1a1e35b86868c83 0x15a003c6b7000d 0xec00d40578d6e 0x1e603c801a8077)) (q (w 0x6a353c7770035 0xe400d402f805e 0xf601e801a8073 0x6a01fc03f0035) (w 0x1dc00d407580ea 0x1aae3da801a80ef 0x6a35bc7b70035 0x1f0c00d46c38f9e))) (q (q (w 0x1b663df801a8d8b 0x6a36ec7d30035 0x1f5c00d46e98f76 0x1bee3f3801a8def) (w 0x6a382c7df0035 0x1f1c00d47258fc6 0x1cee3e5801a8e5b 0x20200dc7db0035)) (q (w 0x44040400f801e 0x4e00980808023 0x10a040c77b0101 0xc402040438062) (w 0x10e04280428083 0x11a020c0850081 0x743534047804e 0xbe3bc802e8d4f)))))) (q (q (q (q (q (w 0x1aaa01cc0270071 0x1e0435b46ab8efe 0x2063c080808d6f 0x1b12361c7990d85) (w 0x1e2436c46c58f1a 0x1b763ce86dc8db3 0x1bda374c7850dd1 0x1ec437d46f78f42)) (q (w 0x1c163d487048df7 0x1cb2392c7ad0e49 0x1e5439d472d8f22 0x6e3d2801a8e77) (w 0xce23a2c1990985 0x2a2a3a3c16f054a 0x8cc0d2474988ba 0x10c23a8c28d0516))) (q (q (w 0x10c23adc437028e 0x11d23b0c75b091a 0x62c144476d8256 0xac014828c8eef) (w 0x149428f88888ef7 0x1e2628f84c08f03 0x221c3c8c54d09fd 0x223a3ccc88f112a)) (q (w 0x1eb626087a18a3e 0x1ed620384050ca1 0x21f2101c2030a29 0x21923dbc8710922) (w 0x1edc3ddc4950936 0x1f0e24888548f7f 0x124442247c790ae 0x1f3e31386da8f97)))) (q (q (q (w 0x1d123e9c3590845 0x148c11247d78a46 0x3c00886c2844b 0x24ca3edc7ff0026) (w 0x117454847df856e 0x1f9e13788948fc7 0xb9c13581f70449 0x139c2ee42258332)) (q (w 0xc4c188865084d7 0x22ac29086248627 0x99c32847ff8986 0x28a613785a49267) (w 0x6c2536c26f0e8d 0x6c60eb81d502f2 0xcc253cc0d50535 0x18843634a7b84de))) (q (q (w 0x6ac0d488ac94fb 0x2a5622a870a94ff 0x194254fc54d1449 0x1ca2550c8010fa2) (w 0x187a394c53100ae 0x180a551c4170832 0x117421a4aa58aca 0x3943a74aa788f6)) (q (w 0x17e2072c47b0bee 0x1d0c2fb474f9166 0x15943ff47438bf6 0x2aa629085008fff) (w 0x2aae29384070b3d 0x2ab6009800f0079 0xcca557c4130b89 0x105c2e24ab182ce))))) (q (q (q (q (w 0x105c1aa84229567 0x27241ac842886ab 0x9340e84ab58c42 0x2240eb4ab78486) (w 0xde45564ab9810a 0x11644d04abb837a 0x21c255ec0d51343 0x3042244abf8826)) (q (w 0x189c1aa89c89583 0x188a561c6211506 0x22aa562c4170832 0xd543114ac78d3a) (w 0xd5605680a91392 0x22ac1aa8ac5147d 0x188a1aac1990c42 0xd641ab89c90156))) (q (q (w 0x22ac5628a3f0846 0x2b40794ac98c42 0x116e22d870a9597 0x8400f865901dd) (w 0x19662ae888281df 0x1b62566c0110e09 0x50c0854acf8022 0x2b4e1758a0c95a3)) (q (w 0x2b4a56ac9291271 0x14bc3a24ad78616 0x2b6e1bb870495b3 0x11ba56ec3f70821) (w 0x118c5454adf8be2 0x1ed604587b49517 0x10c2570c4550869 0xc244564ae388a2)))) (q (q (q (w 0x6a42674ae5860e 0x1c2e22c870a95cf 0xa94574c16f066d 0x2bb617685e895d7) (w 0x73619981cd0669 0x2b5a577c1c70661 0x139c2f04af1854a 0x2bd602b86e495e7)) (q (w 0x110a57bc54f0c05 0x169257cc0370066 0x167a57dc08b0112 0xd4c2184afd8e72) (w 0x44009803a95ff 0x2c0e1af8ae29603 0xfbc582c1571155 0x12d425b86f6960f))) (q (q (w 0x2c2e2c3860c9613 0x9044b587130b41 0x1c4e2aa85250496 0x18ca586c625160d) (w 0x1a140cd4b0f8a4a 0x126c1b44b118c96 0x1b544db83ef067a 0x55c2928afb0c5a)) (q (w 0xfbc01b86030e26 0x2c32389c55514c6 0xac414c4b0d806e 0x149431987129627) (w 0x179c19385a08e27 0x1c5452189290e6e 0x298c3018713099a 0x2a22193c5250aaa))))))))) (q (q (q (q (q (q (q (q (w 0x37a389c603034e 0xf0c1ad4a638646 0x2c5618d82da9513 0x2c5e17881690671) (w 0x130258cc9550e69 0x9645174aff95fe 0x7f258dc2dd05c2 0xb8a122c24502fe)) (q (w 0xdea58ec2dd0456 0xc040324347868e 0xd9c4564b1f85fe 0xfdc1bd436786ca) (w 0x2c8e27883989643 0x1bd622186f509a5 0x151a592c2e5051d 0xa2a593c06100be))) (q (q (w 0x2cae15e8b298176 0x2cb629782ef0bdd 0x22ea597c7410eb9 0x1782598c35906ae) (w 0x2b741cc4b3389ee 0x5640b84add872a 0x66a083c10b020e 0x2020accaa30cfe)) (q (w 0x275259ac57f0afa 0x5bc19986bd1296 0x5ae0b584b0966f 0x179a59cc47b0871) (w 0x11642244b3b85d6 0x2cfe09c8a1c967b 0x2cfc19981351439 0xcdc09b83309683)))) (q (q (q (w 0x2d1615181e69687 0x17a25a3c7410e95 0x2d2e1728b49935e 0x17925a6c33f0745) (w 0x18ac3574b4f8a5a 0xb40148b388d5f 0x28b651684429673 0x18825a8c0990225)) (q (w 0x153c4734b538ac6 0x17344a4833296ab 0x2d6610882e096af 0x2d6e105831d05c5) (w 0xb8a5aec3ef0999 0x15c430e4b5f8416 0x6de0db84e496c3 0x10925b1c31d05b5))) (q (q (w 0x249c35d4b65882a 0x2d9e151877a924f 0xa3a5b4cb250bd1 0xa40158b6b85f2) (w 0x2dbe1728a0c96db 0x1022493c9270665 0x2c925b8c4b107ce 0xa625b9c0290056)) (q (w 0x8fc1984b75855a 0x7041504b778496 0xb941828a0c96f3 0x2df649486ba96f7) (w 0x18325bfc25d0381 0x16a43054b818636 0x94c13d4b838c1a 0x2e1e2c1860c970b))))) (q (q (q (q (w 0x182a5c4c4130885 0xc1414d4b8b8c22 0x2e3e18d8608971b 0x1ed25c6c0c11719) (w 0x13ac1c94b9184d2 0x2e562ae86029727 0x2de25cbc0dd0541 0x2de6005807b01ba)) (q (w 0x182a5ccc2f10bd1 0x2cd43064b9b860a 0x9bc18287a516f2 0x1b640b787470666) (w 0x132c006800b0012 0x1ba42e487570c6e 0x1dec1588705055e 0x2dcc006800b0012))) (q (q (w 0x2dcc5074b3596ce 0x2e7459a87b0973b 0x1ba42e487570c6e 0x1e3415882af0e0a) (w 0x2c004877b16ce 0x72c58b4b9d801a 0x14bc29680f10c4a 0x2c1c15089b10182)) (q (w 0x133c2668603034e 0x2344489894f0c6e 0x1d4c3a587550eae 0x2db438287250b92) (w 0x1c2c374816f0562 0x1de400e80810476 0x1b643bd8b670efe 0x2e74006800b0012)))) (q (q (q (w 0x132c5bc8b350f62 0x26c458b86448103 0x3c40d58b070396 0x18dc26784cd0c06) (w 0x1d5c4688913129e 0x17243a9874b0eaa 0xac45b687050e4a 0x30406a86e902de)) (q (w 0x20403f81c10542 0x2d9c3bf8779003a 0x2436c84cb0ef6 0x1ec45ce800d0016) (w 0xac43d44081966a 0x133446887530ba2 0x20414a844f06c6 0x1942040c77b16ce))) (q (q (w 0x17a425083c905e2 0x1c0c25885e5165a 0x5bc3a687551252 0x1c1437487250b92) (w 0x2415882af16da 0x1de4006800b003a 0x15a42b3877b0efe 0x2cd43d88b9d0102)) (q (w 0xf1427e83a68103 0xd5c1a2869d0982 0x30c0d58a7f1156 0x110c4bd84cd018a) (w 0x2d9c3bf8779003a 0x23f43a689550eaa 0x1d4c468874b12a2 0x2c00486d90b92)))))) (q (q (q (q (q (w 0x2043ca8413001a 0x316157877a803b 0x99c1a2c6930629 0x126c24e87470666) (w 0xa3c49c83e705ca 0xac374816f0962 0x2d9c3bf87790052 0x3400580090db2)) (q (w 0x1b0c59c8725055e 0x24a438186370922 0x17243a687550eae 0x2043ca877b0e0a) (w 0x24006800b0e5a 0x1dea1d3c77b0562 0x16ac30343c58562 0xe441ca84f90b6a))) (q (q (w 0x12443d8801d06c6 0x132c01680270936 0x314374841f08ca 0x1e541d383c50e0a) (w 0x34004800b0102 0x37a00ec77b055a 0x24b4382402782ba 0x2c004877b0562)) (q (w 0x243928b67001a 0xac592800d0016 0x1844304402d8052 0x743ce857716f6) (w 0x1c142e887570c6e 0x2c004877b0562 0xac1478b67001a 0x1ec43d2802d0052)))) (q (q (q (w 0xccc19c830b04de 0x1b642e887570c6e 0x241588705055a 0x2dcc5b3800d0016) (w 0x1dec0168b6d0f1a 0xabc3c2400982de 0xa6a004c77b0012 0x65445d400b81ba)) (q (w 0x133a00ec199001b 0x1892014c1ab156e 0x29fc45581d1043a 0x130c3a2800c8057) (w 0x34014802a801b 0x10441c84029803a 0xa3c15d81a48057 0xec479402d8516))) (q (q (w 0x1ba2040c009007a 0xa8c154828b0172 0xe9e57586e8818b 0x1b6418282af04de) (w 0xec49082a1053a 0x14cc00d8009007a 0x3142e887570c6e 0x1c1435b88b30602)) (q (w 0x2c12062c0090102 0x50409643c587ce 0x13f6114820e8887 0x2cda2d5c13f0255) (w 0x8c413d46458552 0x1b0e22f81028d27 0x10d23bccb470b91 0x2bf43a9477b817a))))) (q (q (q (q (w 0x5240a082de8eff 0x1e1600488c085bf 0x1923c6c0091165 0x2446d40658012) (w 0x1e7600488c28f2b 0x26a23d2c00912a5 0x2438447a98012 0x1ec60048a3a8e13)) (q (w 0xfa386c0090e19 0x2401e403f8012 0x1e60048078807b 0x1d201dc0090075) (w 0x2403b40758012 0x22ce0048aac80ef 0x1d0a460c0091575 0x243a747438012))) (q (q (w 0x230e0048b008e9f 0xce2004c009163d 0x145c2cc85fd05ca 0x254e136865091b7) (w 0x44009800f0dd1 0x2f409649a98fd6 0x234c4ed4a3b816e 0x1fa43254aad8b96)) (q (w 0x8c2644abb8f06 0xc042fd44c9804a 0xbf43d24afd8f1a 0x1a6a580c5fb0bee) (w 0x5240324b0584fe 0x114c2184b1f87be 0x172c48685a088a7 0x8dc032490d84de)))) (q (q (q (w 0xbd417b8064964b 0x2c9259bc289166b 0x2c961468289028a 0xa6a59cc017017d) (w 0x13fa5a3c29d16fe 0xbe416d4b678a32 0x2dce1a7837a96db 0x292a5bcc0bb0869)) (q (w 0x23c04682a31422 0xa0e31482829423 0x29aa525c5c30849 0x24c04885170a3e) (w 0x1cd44948a7494d7 0x2e76094847496f7 0x1fcc24a88cb0fb5 0x25b44688773150a))) (q (q (w 0x1adc1b08a55142e 0x12ec25c88171006 0x204c403860f0966 0x1cc02e85250a32) (w 0x25640e4807100de 0x28c35b4a17883e 0x1f6c1de84710976 0x112424a89c3069e)) (q (w 0x17424d87fb088e 0x2e7e038806f00e6 0x27a25d0c34b06c1 0x130c2f78ba38326) (w 0x1faa5d2c9551252 0x1d4417880b114da 0x1df42608357001a 0x2543f787b30106))))))) (q (q (q (q (q (q (w 0x1d944f485ee974f 0x1adc0d28ba7118e 0x153420388070976 0x1c5439a84cd1456) (w 0x183c4098ba50d76 0x1fbc4018b9f102e 0x13dc26b8363069e 0x16c1cc83910baa)) (q (w 0x25640e48093011a 0x285c02e841f1742 0x1aec591880a8d77 0x23402e841f1742) (w 0x164c2dd46bb8126 0x2dc35b84bb0a8e 0x244038805b00e6 0x184c30a84350126))) (q (q (w 0x10c41a584f112b2 0x1740e486bb0fee 0x237605b88dc8b27 0x1aec3fb84350b26) (w 0x7245cf45938392 0x28944a287ee942f 0x204c3c489550e6a 0x153450b88170c1e)) (q (w 0xd4c4ac88070a32 0x72435d87f70862 0x164e2c9880b1006 0x285e25d80b70d6d) (w 0x10c41a584350b26 0x23740e486bb0fee 0x72435d87f7086a 0x201c0738a6e8b27)))) (q (q (q (w 0x23764f388128d77 0x23724f3c4570b25 0x1aec463876513e6 0x18c401682e50bda) (w 0x12cc25b88070a8a 0x164c0e4805b00ba 0x1aee4f387fb0b2a 0x23764f389eb0ff5)) (q (w 0x1fbc27b82bb03dd 0x1ce44b58a25034e 0x2a143b887731486 0x200c048808d14aa) (w 0x1fcc2fb85170d76 0x72446e85fb05f2 0x27ac3af881693d7 0x23742fb85450a0e))) (q (q (w 0x16540e4805b00ba 0x2376287846e8a0f 0x124430387db0b1e 0x1c403780730ba6) (w 0xe4a4f5c5930392 0x27ac519ca33069e 0x23402e845d1742 0x27ae3fd85930126)) (q (w 0x10e431880b714e1 0xc9c4f588168c63 0x1aec40185071026 0x205a283c59513ce) (w 0x139c4ef83bd1386 0x1cc02e84b3096a 0x726283880b0392 0x2e8422b84f11465))))) (q (q (q (q (w 0x164c049808d00ba 0x11740e485071016 0x290c26641c98b26 0x147c50b88068a0f) (w 0x14944db45938982 0x26de05b84388d77 0x10224efc6e30811 0x18c421849e795ea)) (q (w 0x39c28f8a068c63 0x27ae0e4880f100e 0x11c43fb8b650fb5 0x1cc05380a1016e) (w 0x16ea519c07100de 0x145c27a8393149e 0x2344a08a071016 0x1d344aa80930122))) (q (q (w 0x203c2e4875311a2 0x64c5b44a4f8392 0x246c5198929149e 0x72440785c90e9a) (w 0x293c0d28b68949f 0x24a402d805d1742 0x17243a6891b1466 0x72440784b31006)) (q (w 0x16e25c84bb0d6e 0x202c2dd85710bd9 0x114428b85250ff6 0x10e41a984c10716) (w 0x24c0488a3300b6 0x255425c84bb0d6e 0x27ac2e4874d1236 0x201a4f5c1c9101e)))) (q (q (q (w 0x28ce2f2851f00b6 0x248c4f584351252 0x130a527c1c9101e 0x201c26e8a558a3e) (w 0x64c2f4805b0ec6 0xa8c145828d05ca 0x16e4f58435149e 0x107c4cb87631465)) (q (w 0x16a519c1c9101e 0x10c41a583530b26 0x267c4f58a330fee 0x29aa02dc1c9101e) (w 0x16c292880b1532 0x27ae09482e08b27 0x1d3449485930bc9 0x42424d85c9102e))) (q (q (w 0x16e0e4880f00b6 0x18c2084c1650665 0x59602d881300b2 0x133c13781a7138d) (w 0xaa40b788db0672 0x24404689a51016 0x234422f87eb0716 0x64c3ab86370ea6)) (q (w 0x145c2fe82e5098a 0x17243a689550982 0x12cc401816506a6 0x204c02c81c9101e) (w 0x11443fd85ed00b6 0x18c648385c88b27 0x724407859301ce 0x202a2c9c16506a6)))))) (q (q (q (q (q (w 0x2a3447a8a11155a 0x5941a9805b1026 0x164c24d8817087a 0x276a46dc1c9101e) (w 0x13a43a6880b12aa 0x203c0b283530b92 0x2ab247ac8db0392 0x23440584f9168a)) (q (w 0x241e0e4880f0122 0x241c50585171389 0x23d425e818b031e 0x16424d881711b6) (w 0x724407805b1026 0x201c0b2834b06a6 0x23d61bf844691b7 0x236c3fd859302ca))) (q (q (w 0x152c30885be920f 0x2444fc84cd102e 0x16fe02d88130126 0x16fc468875314b9) (w 0xe5c1b9880306c6 0x203c2c98093011a 0x146420e45bf8392 0x200c2df880b0a9a)) (q (w 0x241c1cb836306e6 0x24c04688db0ff6 0x201c2c9816506a6 0xd2c2c98435142e) (w 0x16c409805902ca 0x1fdc0538a1c82cb 0x7640ed828d02ca 0x132c038818f0382)))) (q (q (q (w 0x203c2e4874d1236 0xae423241d98392 0x2340f381650392 0x2d0400e41db8122) (w 0x1df418281db0fde 0xd643fd87b30106 0x64c0b287f706ae 0x12ec25c86b7012a)) (q (w 0x130426182a101ce 0x18dc3a6891b12aa 0x72440785c90eae 0x107610e833083b7) (w 0x189a080c0b10201 0x20c3be8647160a 0x17243a684130f66 0x1fcc0e4880f0ff6))) (q (q (w 0x16428b85fd05f2 0xd5c1ac805b1026 0x1a6a2c9c1650fee 0x2d0420985930502) (w 0xcc410e874d1236 0x18dc17c87f313ca 0x1fdc3fd85c90eae 0xb940e4880f02ca)) (q (w 0x204c02c85170bfa 0x76450d81db00b6 0x1fec2e4874d1236 0x72440781650fee) (w 0xaa408087ea83b3 0x202c33784b90d6e 0xa6c0c78b7f09ea 0x2340ec82a3053a))))) (q (q (q (q (w 0x1d344aa84cb011e 0x4060e4880f0b92 0x202c306896b102d 0x7042a584f5052e) (w 0x1c40d3818f099e 0x18442f641d98996 0x145c2998a1483b7 0x204c02c81db0bee)) (q (w 0x17243a6895500b6 0x11c20edc1c9101e 0x1adc3ed85938146 0x19bc25d84910972) (w 0xe4408081db1016 0x234038806f0726 0x16c40980590126 0x1d344aa805d1742))) (q (q (w 0x203c0b287fb0b92 0x1cc2658b730392 0x1fbc15583548203 0x1df40c9817903d6) (w 0x1ecc048808d0106 0x5943fb81c9101e 0x12ec35b41db834e 0x32440580950cde)) (q (w 0x76c50385170b76 0x9343f58a830cca 0x134c22c854b07e6 0xd8c1a78385099a) (w 0x3040aa8449089e 0x1ecc04980910106 0x246c4aa8101087a 0x17243a988d10e9a)))) (q (q (q (w 0x18920edc1c9101e 0x1df42cb852902d6 0xaa4506416b8106 0x202c50588170c02) (w 0x203c22c87eb02d6 0x145c2fe82e50392 0x7ae02d881300b2 0x5ac19880a7150d)) (q (w 0x202c18284250b32 0x12b4505860d082a 0x1be40f58b9f102e 0x23404188ab0c92) (w 0x5943fb87b3011e 0x145c2fe82e5087a 0x152c02d881300b2 0x166419a408f87e6))) (q (q (w 0x17f41728a0b1016 0x16c40980590a2e 0x5ac250881682d7 0x934047815702a2) (w 0x5441548332811f 0xb940e4880f02ae 0x16c40980590bfa 0x2a40b780ea82d7)) (q (w 0x6b40d580070086 0x19043f5816b1506 0x111c36a88f908b2 0x13341b183ef06d2) (w 0x1ecc041877d011e 0x1d3448d8101087a 0x1c0c4a7875311a2 0x17243ab86370eaa)))))))) (q (q (q (q (q (q (q (w 0x18c41ab835903b6 0x281c28b81650fee 0x1b42021c1c9101e 0xfbc1b4844703d6) (w 0x10c26984cf06c6 0x18c4503835906ae 0x1d4c4688101087a 0x1d5c31b87550e06)) (q (w 0x203c0b287f70b92 0xd0c21140438392 0x111c0f586d106d2 0x10f404784d306c6) (w 0x23443a6891b0202 0x18dc3aa87030ea6 0x5943fb85c90eae 0x10c25f81c9101e))) (q (q (w 0x654561408f87e6 0x205c3f784a10ad2 0x16ec50584f50832 0x14c293880b0846) (w 0x1df42a583f3011e 0x1ecc04980910106 0x1fdc2e4874d1236 0x12fc0e4880f02ca)) (q (w 0x16428b80430442 0x39a047c05b1026 0xd8c22784471536 0x2344080808f099a) (w 0x72440785c90ea6 0x25435b408f8086 0x39c31184bb0972 0xda40bc84470da2)))) (q (q (q (w 0x1334267836307de 0x40421e87b30efa 0x1f6c285846e81d7 0x934541849702d6) (w 0x189c368836909a6 0x12e435b80950c46 0x116407387eb0976 0x1c4037877d00e6)) (q (w 0x204c02c87b30106 0x18dc080843d00b6 0x234407583f30eae 0xa540f3406f8ea6) (w 0x181c306861109f2 0x2e7c224881703b2 0x24c048808d0732 0x2e8402d881300b2))) (q (q (w 0x4040e484cb00ba 0x113a038c54b02ca 0x134c1b1808381b6 0x12ec25c81790d6e) (w 0x3ac03880e700de 0x64c04784c106ae 0x1d344aa81010086 0x1fdc2e4875311a2)) (q (w 0x10e0e4880f02ca 0x1be146809f0e11 0x203c038c519140d 0x12cc07388070392) (w 0x270c22080431006 0xef402d881300b2 0x10c40184b3096a 0xe4202cc05d00e6))))) (q (q (q (q (w 0x24c046839909ae 0x200c02e81651742 0xce2021c0590086 0xee4237405984de) (w 0x1762a78a8480b7 0x1ce1f383f30b3d 0x23618685690c05 0x1682047c4131321)) (q (w 0x254a048c52b04da 0x11744a2409384d2 0x13dc22b891881cf 0x153c3b58a2481d7) (w 0x59629489c88203 0x6920b5c2a70b95 0x2e8c26141c9830e 0x2a0a0ecc51f13e6))) (q (q (w 0xa6a0edc6270942 0x86c13841eb855e 0xe461e484b086ab 0xf2610e82230671) (w 0x1302220c3591321 0x64c50344d792aa 0x180c12584ce8a57 0xc1458945978ad2)) (q (w 0x16fe0bc84c28b33 0x1c222f6c6810335 0x25c2320c015030e 0x13c42ed466f8576) (w 0xce412082708bb7 0x2ec52446818666 0xa6235bc2b908be 0x2ec14746f98366)))) (q (q (q (w 0x1df622f84348ed7 0x17f2357c6af05e5 0x6240d247b385f2 0x2ec15c828c8fb7) (w 0x1bc00a8b468fd7 0xabc14e47ef8e12 0xc6c14c47f381aa 0x1fee00888b28fef)) (q (w 0x9a359c0430d65 0x4c36e40278146 0x200e0218011001e 0xfde1ca83f70731) (w 0x13f2403c4b31611 0xcfc54444fd8312 0x203e01b8b069017 0x2a821e2c08b0789))) (q (q (w 0xd453f48138f36 0xd9e01b8366902f 0x122a00ec0230039 0x1632243c48700c2) (w 0x192245c58b00fe 0x1fea2c5c043027a 0x374224458d8086 0x22ce12f858c8ff7)) (q (w 0xd8246dc16111c1 0x23861ca839707aa 0x44009800f0e49 0x9842c749078086) (w 0x254e2c286089233 0x254a4b8c5830c0d 0x6340e049538642 0xa624d2c2b505c6)))))) (q (q (q (q (q (w 0xf6c24749c3836a 0x26ac23b846f0282 0xfd41e68410938f 0x5041eb848e941b) (w 0x2846506847708de 0x2856021800f1185 0x10c30588db0c0d 0x285e051812a91b7)) (q (w 0x123a519c5251099 0x5040954a4f80be 0x179252ec47708de 0x29c62098a6b965e) (w 0x4ea53fc3d10779 0x44405582ed095e 0x1a7431182150746 0x8f43da88ab0d2a))) (q (q (w 0xd5c0bd8217080a 0x27d4261859f0b42 0x13743b3851f0d76 0x239c47287390ec6) (w 0x4464df87650e42 0x85654289871675 0x44a10bc1670f69 0x78c023409d813a)) (q (w 0x58405241138086 0x8f606c807483c7 0x2d42543c57d0c0d 0x1d32544c46b02a6) (w 0x7ec3e74a8d95aa 0x2a660af84708f9f 0x194254dc36f088d 0x57450b4aa18942)))) (q (q (q (w 0x2b562c4860c942f 0xa8257ac01701bd 0xed41084b0581b6 0xd341dd43b58032) (w 0x51c1454b0787f6 0x10c57e85f69613 0x1204004874e95fb 0x83a591c04308fe)) (q (w 0x145425d820f84b2 0x3c00986c4965f 0x3125a2c0430022 0x2d46021800f0026) (w 0x23cc158809f0ea1 0x96c3064b69802a 0x285a5cfc31d05b6 0x113c2378ba38282))) (q (q (w 0x2e9e1fe8ba588ee 0x2b3e0218013159d 0x1943ce83ad08dd 0x118c0234ba98086) (w 0x10c2758393071e 0x8dc11a82909757 0x2ebe0a48302975b 0x10c59a4bb18466)) (q (w 0x2ece54685ca966b 0x2b3602180131599 0x17e45dac235051d 0x1c125dbc0430012) (w 0x10d25dcc4b7096a 0x10da0a1c0bb0286 0x11e40324bbb88aa 0x13925dec04308fa))))) (q (q (q (q (w 0x3c0098011007e 0x13925dfc0430b1a 0x13a42bc8bc186e2 0xb6c0af84429787) (w 0x10c3c2444385c2 0x1e36021878c8f0b 0x11a032c04300c9 0x10c3ca40478086)) (q (w 0x23a602188e88f2b 0x1e923cec0430f39 0x10c3d447a58086 0x1ec602187b08f53) (w 0x4a386c0430e19 0x10c00740138086 0x460218010801f 0x392460c0431181))) (q (q (w 0x10c3a140e58086 0x1d3e021874e8e87 0x22461c0431185 0x10c58040098086) (w 0x2cde0218b369603 0x2c7a592c0431649 0x2cc3be40438086 0x15cc2ba800e8167)) (q (w 0x83e16c820e8efb 0x107258fc9151509 0x1adc411441d8446 0x26b235bc859106e) (w 0x20ca4d6c6031286 0x147c5004bc5854e 0x16bc3d94bc793e6 0x26144354bc99602)))) (q (q (q (w 0x2f361ce86509797 0x2f3e17e82fb00c9 0x2f46170815f0259 0x17dc5e9c53d0011) (w 0x67c1444bd58bf6 0x2f661378aea97af 0x2b525edc51910d1 0x120c0044bdd8642)) (q (w 0x176a5efc5f90bee 0x2f4c5ef4be188ba 0xaa44124be38f52 0x28de17d8a3697cb) (w 0x11bc09083b100c9 0x105451f4be788e2 0x16dc2d7823897d3 0x9f42a0823897d7))) (q (q (w 0x19409683b717d6 0xa725f6c07f00fa 0x2e43d24bef8372 0x2fc617c87b30516) (w 0x28b62098a2d0b91 0x28525a9c56516a5 0xa625f9c5870b12 0x2fde0df8bf58642)) (q (w 0x6925fcc4ef09c9 0x1c245fdc0bf00be 0x12dc25a803a8e13 0x2ffe15689c297fb) (w 0x7bc0f6822f04f5 0xc84459860c84f7 0x251c5ec4c01942a 0x300e30e860a928f))))))) (q (q (q (q (q (q (w 0x322602c2e90f69 0x23042274097812e 0x4439d48c1837e 0xfa603c013001e) (w 0x30261bb8379001e 0x2582605c26f0eb1 0x138c2274c0d855a 0x5a456544e381ba)) (q (w 0x3c00986fa82d3 0x303e06d8bfc9597 0x2fca5cbc323172d 0xddc01f4bf381ba) (w 0x2f062c38bc086ef 0x304619180d70541 0x2f02609c191145d 0x3e42184c1589de))) (q (q (w 0xc8c0094c178872 0x114454d4c198642 0x30763088be29837 0xe4a60fcbfd089d) (w 0x4fc0974c219356 0x2fe61b98bf89847 0xcda612c2a714f5 0x2ec5dd4c27842e)) (q (w 0xc5635a83149777 0x1c3400481a30521 0x2eec05d843507b6 0x11545bc46b588aa) (w 0x30a6140874088ab 0x30ae17f853f0bf1 0x2b2a616c525140d 0x15842674acb8022)))) (q (q (q (w 0x133a618c1ab185f 0x57417149039206 0xbf40324c3382c2 0x1940f2823885fb) (w 0xd7c16c8121166e 0x30d60cf89c708e2 0x187423783fd0c0d 0x11cc16a85fc986f)) (q (w 0xea45e785fc9873 0x18dc3884c399872 0x11ba61dcbd90e23 0x13dc5f64c3d9356) (w 0xea41fe818b0c0e 0xb6416a812108de 0x30e461b801508e2 0x21ac4ed886897db))) (q (q (w 0x30e6038888c986f 0x13e261fc49b10d9 0xb542fe84b7186a 0x122c2004c3588e2) (w 0xf541bf84eb0976 0x2fb400c83611356 0x9f411c448b986a 0x126c4354bed80fe)) (q (w 0x219a621c8951883 0x126c4374c458936 0x62c5f64c479136 0x312615d828897db) (w 0x13dc1af8bed00c9 0x11c416a812105b2 0x2982245cc350916 0x18c444c4bed84f2))))) (q (q (q (q (w 0x196632c888a986b 0x226c2e488d30f59 0x2ba441247ad9132 0x312e5ca8c4495d3) (w 0x1d5c489863715d2 0x25e43c44ae98e96 0x222c4418897172a 0xa8c57485d092f3)) (q (w 0x1eb44bc80bb166e 0x185c2de8265045e 0x306c2fe8305086a 0xe2c274806506a6) (w 0xea41db83fd07ea 0xb5418d812108de 0x2ba62458c3d08e2 0x17244458789112d))) (q (q (w 0x122c2788ae8989b 0x26ac030876c8917 0x1f400c801506c2 0xe2c47a476d8916) (w 0x2114209884291eb 0x2174209886a95d3 0x31464ed888c989f 0x224a629c7810981)) (q (w 0x25546298c5198a2 0x31561c5843498a7 0x54238812b027a 0x1db4245807d18af) (w 0x1db609e812a8917 0xc9262cc3271099 0x4262dc07d00fe 0x2f6262ec3230642)))) (q (q (q (w 0x25e444c4c5f8c6e 0x153417589bc92f3 0x214c447889504de 0x3186420889b110e) (w 0x180c62185551889 0x31960b5884098c7 0x1e0444685191125 0xc7418f801098cf)) (q (w 0x1ec62b8c3c98d3 0x94c1308a6098af 0xa5430c85de94c3 0x2a6462b801098d7) (w 0xe2c5bc4c578916 0x31be2ea877698db 0xd7c03281a10471 0xb54090825304b2))) (q (q (w 0x30f454c801108e2 0xc0a245cc570916 0x318a62bc06100c6 0xc9c4484c71916e) (w 0x1724629874c98e7 0x31d63b28b3a98a7 0x225263bc0a10ed9 0x6a63cc88f13b6)) (q (w 0x31dc62a4c7b801e 0x30f4238815f18fb 0x320615c828a98ff 0x212c4278aad1099) (w 0x22342ae88849907 0x136c1a48078990b 0x11c4094846f190f 0x322e63f848b1913)))))) (q (q (q (q (w 0x40e08182950215 0x22fa077c0ef0f05 0x80c5974783921e 0x31cc441420384c2) (w 0x11c2639c899112e 0x2de41d34c7d98fa 0x16f427a82650db2 0x18dc26085250036)) (q (w 0x17243a6875712aa 0x3a1d3c013001e 0x13ac2c84c8d9162 0x2fac00d4c8f89e2) (w 0x2bfc26285250326 0x2fae18d8c7e95ff 0x152c64789651599 0x1bec03b8079060a))) (q (q (w 0x31b431a86e89923 0xe9c57f88c70ea6 0x13c427a8acd0db2 0x12cc40183270036) (w 0x241c5f586fb1922 0xb542fe838b0712 0x11c403b8079040e 0xd4c02d88cb17ce)) (q (w 0x31fc645848b060a 0xa3a1d3cc3d1532 0x57c095448b966a 0x5c31ac4770282) (w 0x21b2374c9ab11da 0x1d4c2e4885f1436 0x1c3e38788c7123e 0x2bfe1d383db1741)))) (q (q (q (w 0x2e8644b86bb1121 0x281427584e90c39 0x136c23b812b0c0e 0x11f403f807b04c2) (w 0x2fae1d38aff08f6 0x1f40af84db08ed 0x136c007863498db 0x19144154c7f98da)) (q (w 0x17243a689290bd2 0x31d446387889917 0x213c44588970a3e 0x16dc11c82e51916) (w 0x12f430381910316 0x18d22dbc4e90afa 0x38c2c383fd140a 0xc140b881030b6e))) (q (q (w 0x31d66298ba08b6f 0x28140c780df11e5 0x13ac0b88103097a 0x111c5f58c7f0b6e) (w 0x11f41a9838d06fe 0x2ef423d842b085e 0x40e57f8c6d074e 0x40c00b83490c69)) (q (w 0x16f463a4103874e 0x1bdc28f89c48693 0x16de0098011001e 0xd224e2c6bb0035) (w 0xd2612982610c2e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089733908562725355524),(4,16980213949),(5,118210252177567),(6,59152836500852785484785768382091804676),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,188186834760201105790816354310),(19,117658147291287),(20,2194800032385321308686015562851482927395126465505192361988),(21,72543519098171279722184840),(22,1121499672852316308),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(32,17716936713),(33,130306960498860),(35,11275534473),(43,15089778950057228369924),(44,11806425146921113165856),(45,129207382008003),(46,1720444884228071483),(50,13691617436),(54,14942214005766452543494),(55,954864287079399575),(56,66528037658660),(57,202317723697231),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,136902218104978),(65,14430027923),(70,210015244574767),(71,66526292648004),(72,1657393389933281325),(73,2292105426830165765949484571869188),(75,1252047977422446613),(78,10404224894390134603803),(87,1243008891927830546),(89,120960574496915),(95,954848893111279762),(98,9335119983614356635794),(99,193132549882357634578994298886),(100,1252047977422446610),(111,963857191877664914),(113,1148556460089540846),(114,140754468692181),(115,16711852201),(117,16711868585),(119,153941828894725),(128,4685981960860928032809),(129,631420755293026888938853753018),(131,7969822187946138304648),(132,11806195463340117188633),(136,2535581008154745324392071835992068),(137,101716705083529),(157,15827576648814569930772),(161,972894628306198681),(172,210474893512765293103008497668),(178,117269973957713831009583108),(180,10330559518033947336712),(181,25233924137),(184,10805821596),(185,10805821592),(186,10805805208),(194,15975105570906134839331),(205,1315075283132653602),(210,94569275629730),(215,1324083581899038754),(216,732949363068074816991870132232),(219,8781695141206178521257),(224,1035923583082487970),(228,94569275646117),(230,11806195463339110604832),(236,1711563583819587691),(237,2576059158258863940392631847141380),(241,860274950338150547),(245,12751937686),(257,8707921659766834151599),(263,860282098304696475),(266,572025879535648827),(267,279798931323641769676693880836),(274,1914088669464338473),(286,968380583385489559),(290,1342104577746755623),(296,126941269622481847776002086),(309,1153058409979633848),(312,11216124826914795126824),(316,97318457409704),(317,72544109294885952004866184),(318,131953275027624),(321,19949416075656205592215556),(351,140200283259030),(367,995399983804268701),(382,1139522868595876012),(393,21103076649220553042591711637287256068),(394,14905536699748875354142),(403,69827377897575),(407,4612172455021604470804),(418,311984466277949301900057903110),(419,1035945575865442501),(420,5152356036069432852607625558614084),(426,11216124833512066236456),(429,1459212463857246274),(432,116561924366530),(435,2089303612203088261587729672962052),(436,1468220762757849154),(443,1040449724778561682),(445,1035945575865442498),(448,14430118038),(456,193521361985568),(467,8707912662465063198911),(474,7637866384454172639403),(482,1765455588378394630),(484,1441211807900737568),(507,1044953874698895496),(516,1513271052884099148),(520,131955422773452),(526,1441211808303480877),(544,66526158405709),(545,8154442768665032343698),(546,15503909077),(553,1121517267924459716),(554,120960709206169),(557,16711868569),(579,138553297944788),(581,112162736734356),(612,23891640325),(619,27985281092),(621,128656686538949),(622,3449189),(625,1076487318964330655),(633,140754200436905),(638,102266259726501),(643,231454580465734),(648,46734747664420),(649,129207314505882),(661,11073953900),(672,138554573168874),(673,3121521),(695,3449113),(709,112161730027669),(710,113261375971486),(713,120960977133715),(715,1720571878760570927),(716,16711467071),(725,851282594758877330),(731,70729761289727380026236996),(735,195720317820963),(738,28253503538),(747,17114710079),(748,195729781391468),(749,140204444623064),(758,1769938845497073698),(783,14351864145614343290884),(784,14351918195407746891782),(785,14499438098204019703812),(786,14499483139698522718212),(787,14647012050793696116740),(788,14794586003383372529668),(789,14794631044877875544068),(790,15089787958356128956422),(791,118210789105823),(792,8120729636),(793,24764194924),(794,8154447279961509675154),(795,3547457),(796,8634062628077853696147),(799,3252489),(800,954864287280816280),(801,1612358492768493606),(802,66524614721561),(803,14610163604140780027908),(804,14794640053176776130566),(805,14942204997467551956996),(806,15495535255487798001684),(807,17181958303),(808,1582216129875072045039775274549252),(809,572017632728367166),(810,15237235807957752774691),(811,1787960941326123026),(812,9150639029325103300719),(814,3219733),(815,3252501),(817,11007107220),(818,3252503),(821,1153061708514156719),(822,208915598811196),(823,17181909161),(824,3186971),(825,3219739),(827,1769946542816641042),(828,28454830130),(829,3416379),(830,3416411),(832,792373507637275007030577659936),(833,3252517),(835,3350821),(837,3252519),(840,3449129),(841,131954080358574),(842,3219755),(845,27985068082),(846,3219787),(849,3219821),(850,3318091),(851,106663500726277),(852,3383611),(853,106663500726289),(855,307032101584110996091390001156),(857,113262516822174),(858,9335020892327255548057),(859,8486222905927503511576),(861,8389533764),(864,1724912746170351648),(865,7859033635463355334792),(866,873800593164091450),(868,3219781),(869,3252549),(871,3187015),(873,105015978156180),(875,3187019),(876,873790697559441448),(878,1035934577795940454),(884,8154447285459470508218),(885,3449173),(887,16712007833),(888,1053944575775555645),(890,3800421137436423536662),(891,1053948976305422442),(892,104465954054307),(893,1144020968852832382),(897,3514721),(898,1116999371088609400),(900,64079857598088279416283282),(901,1761433),(902,139103053717676),(903,1607921420776144964),(904,2924865),(905,1720476221249011751),(907,197370860912702),(908,1076488965346123938),(909,3383659),(910,3416427),(912,3481963),(914,1135013769598091388),(916,2515296122368746694291070814126084),(918,954869784503271508),(924,3481969),(925,963876983758012502),(928,27716632626),(929,140754468700379),(930,195720317870121),(931,1441184869328953369),(932,136904701550776),(935,1153060608599883932),(936,101166345371796),(940,4612194985665668546608),(941,118761551593629),(943,140204713124078),(944,9298140916629932441796),(949,117110606168217),(950,837756402512601234),(955,12617973923),(956,8120844338),(957,120960776315037),(958,1085498917607686291),(959,1697919189308506192),(960,131957099831405),(961,1697919189107138598),(962,1139541013624758459),(964,195721459228740),(966,139104127639708),(968,13355951675504417628234),(970,130305752391836),(972,896345364087651972125243048010),(974,139103053766828),(976,1144042956669296749),(978,139104396091548),(980,1153060609002741948),(982,9372081032905695936580),(984,132507057873052),(985,139104060407995),(986,279798931323641768027426439172),(987,139652608213118),(989,14631485567),(991,17047437526),(993,117661971996756),(995,119861130461268),(997,117660227166266),(999,819548647207832387062027304964),(1001,186922681647181),(1003,195720250761257),(1005,94569476980901),(1007,17181909145),(1009,140754200355029),(1011,1144046255203557417),(1013,117109331099801),(1015,8486457138193741676696),(1017,14429765785),(1019,140200283406502),(1021,14497276063),(1023,3969705527226055608408041352943449498923876356),(1025,1035941175671111782),(1027,15503343722),(1029,178126521458757),(1031,1765450090820255760),(1033,569483248557709473859642834972),(1035,2089281327771039405301756061679620),(1102,12617809977),(1103,118761551593625),(1104,118761685827737),(1105,196825936879654),(1106,544983389372350514),(1107,3121509),(1108,8389599345),(1109,14462598659850004201478),(1110,1582191371073917402547305542893572),(1111,15503917271),(1112,129207382008015),(1113,131405465313438),(1114,277323052425806752179342671878),(1115,3137657),(1116,23892107372),(1117,1541626551262151142884897198227460),(1118,131957302050973),(1119,1612350796187099174),(1120,1040449722631045270),(1121,927837191354376338),(1122,229253879316500),(1123,3481957),(1124,25300926532),(1125,120960977428627),(1126,140203705983135),(1127,186926976639058),(1128,3481959),(1129,3088741),(1130,140204713058542),(1131,140204713058511),(1132,140754468577483),(1133,140754602746007),(1134,131407411904731),(1135,140204444623086),(1136,8560262144282265665672),(1137,3121515),(1138,1630371791967707210),(1139,1630365194897940522),(1140,1148549312122773662),(1141,2711877),(1142,121510263562434),(1143,136903627808918),(1144,3121511),(1145,16711467158),(1146,15638126789),(1147,186923084324869),(1148,3252551),(1149,127006345027734),(1150,196819494297679),(1151,1148550411634393254),(1152,27649843256),(1153,544996034964029478),(1154,3088681),(1155,1135020367473262716),(1156,66525017341988),(1157,8120631301),(1158,4464621033075992100905),(1159,3088743),(1160,563012083211141200),(1161,3383679),(1162,3137913),(1163,4686017992406457630776),(1164,8855513644349823500479),(1165,3416405),(1166,2924885),(1167,3514709),(1168,11342758038),(1169,27918278712),(1170,129207314702490),(1171,562984042308763680),(1172,3416445),(1173,563016481123041336),(1174,68727597400120),(1175,127008023011478),(1176,1153061708514517182),(1177,12961514543364230834515504117107965956),(1178,129207314800794),(1179,3481897),(1180,25502392379),(1181,16711663766),(1182,186922815889413),(1183,139100973129882),(1184,195721459277860),(1185,210015244378174),(1186,16711876777),(1187,4464621006684223250457),(1188,3088705),(1189,3449209),(1190,136903627808937),(1191,3514649),(1192,3383639),(1193,140754603040943),(1194,3416421),(1195,18858582072),(1196,17181909208),(1197,196825936937063),(1198,2891897),(1199,17181909207),(1200,127006345199785),(1201,15503532182),(1202,69827109437502),(1203,140754603008207),(1204,140200350539930),(1205,1612358493171146790),(1206,1612358493171146822),(1207,25569361956),(1208,140754603040975),(1209,140204444623083),(1210,2916357),(1211,1144019321196175518),(1212,628949711434247930611394707518),(1213,544992184458739750),(1214,16711647396),(1215,16712007896),(1216,14429634631),(1217,544982288719872020),(1218,25502392433),(1219,3137917),(1220,120410080764051),(1221,25703719020),(1222,186931338715141),(1223,981901272838471763),(1224,66526158405700),(1225,128651249950725),(1226,127005942374550),(1227,3448953),(1228,3407993),(1229,1148557009375559868),(1230,101166412488854),(1231,2924665),(1232,127008022667414),(1233,76472638732914563931914398),(1234,616563659809352240933761245338),(1235,8560329682882036834440),(1236,927837191354384408),(1237,14228742341),(1238,63473212942080005790860637184259653638),(1239,3121273),(1240,8389599340),(1241,68727597834347),(1242,23958888556),(1243,120960574849171),(1244,207263646760980),(1245,209462670016532),(1246,563012083210747952),(1247,25502392427),(1248,27985420395),(1249,104465954103465),(1250,8855310942778535419972),(1251,138553163677893),(1252,14315015698961427202052),(1253,186923084324932),(1254,1261038683667218452),(1255,195721459277892),(1256,196828621758567),(1257,196271215042620),(1258,25233924121),(1259,8634031058344133632084),(1260,896368328881499156793367478314),(1261,195720653922372),(1262,1441182670104338464),(1263,1765472632016846924),(1264,1441185969377484837),(1265,1058450378654703779),(1266,11141300287),(1267,277323052425806751079696826372),(1268,12349374525),(1269,986391685037899923),(1270,17114316911),(1271,140203505017022),(1272,11007107093),(1273,208915598762044),(1274,195720251088973),(1275,12349374485),(1276,1612358492768493638),(1277,1139547611097522360),(1278,10330361346455935025160),(1279,1724210337328127398455371941068804),(1280,1715931938416320554),(1281,120960574455877),(1282,15705358483),(1283,8121057316),(1284,8634062628077853753498),(1285,1148557009375559900),(1286,16107839691),(1287,11806488197316097802265),(1288,1135039062191276241),(1289,855787295844180133),(1290,113261375897751),(1291,102265051635863),(1292,66527701696548),(1293,186922815889476),(1294,186922815889428),(1295,140754200363177),(1296,855787295844130979),(1297,1053958868621434964),(1298,1657386792662171689),(1299,1711436585461702716),(1300,1657386792661942313),(1301,1657386792527724585),(1302,544983389372465174),(1303,1067481766225600674),(1304,25502916733),(1305,1080966173539803194),(1306,127557309063304),(1307,1139539911093215405),(1308,17181909224),(1309,981901827359596693),(1310,196823789396038),(1311,544982289659396116),(1312,963886874597425235),(1313,3449191),(1314,136904768676024),(1315,23892697156),(1316,7969822195093433688212),(1317,186922681393172),(1318,117110606168211),(1319,1135028616360984749),(1320,1612350796187099206),(1321,27985420401),(1322,195721459228708),(1323,16711663639),(1324,1144052860529082552),(1325,8781708645408662216902),(1326,986399381552087186),(1327,68727597793336),(1328,628949711434279459113227772079),(1329,9408803352925690847378),(1330,1053937981793312933),(1331,68727597834296),(1332,27985420396),(1333,68726725165106),(1334,1441214007192395801),(1335,195720653922340),(1336,563009332888379442),(1337,140203907702974),(1338,208915598811243),(1339,23622975513),(1340,118210252177561),(1341,11806425148020893351977),(1342,11990734953972924284934),(1343,1053963822665654466),(1344,66527836299334),(1345,14610172612439680614406),(1346,210015244632123),(1347,140754603090127),(1348,856739739813442738857416294421),(1349,136904701313177),(1350,25301065787),(1351,210019539738734),(1352,140754200355032),(1353,3023169),(1354,14430150809),(1355,140204713058535),(1356,120960977461407),(1357,14497276111),(1358,8634062628077853401235),(1359,13577312604388932247593),(1360,2576059161281178534470698615750660),(1361,14351949740946371952644),(1362,1720444883825049647),(1363,1139547609620979860),(1364,1630363545428926506),(1365,202317723713613),(1366,544997684500004920),(1367,231453036814386),(1368,1441185969646010399),(1369,231452902449202),(1370,462798143642073377909074563627525817286660),(1371,10920972421984172711972),(1372,1333096278779002897),(1373,14942547288632491999256),(1374,15503909017),(1375,1144031961552691283),(1376,14497275927),(1377,3791242392715865111832347824879312316426928132),(1378,14499523693536048365572),(1379,12212095882857438904326),(1380,3791291394540425290104393029911012724640366596),(1381,1144027566728003710),(1382,9150512897751291936888),(1383,7600842277073078861864),(1384,66801121355896757796634760),(1385,11806479191216354689049),(1386,140203236245679),(1387,11806488233050225704985),(1388,195721458720809),(1389,74961924180252394809081976),(1390,8855482109255082344584),(1391,1157564208361726154),(1392,990910129816936596),(1393,120960709206212),(1394,1582191376212774491127563522457604),(1395,1612349146650714147),(1396,963886880972759098),(1397,1441185968840581145),(1398,208915598368797),(1399,96716353235677842633973797),(1400,11806488233050225582105),(1401,1121528813870317752),(1402,963877533245440151),(1403,1720444884228071486),(1404,188022327492615),(1405,202317723713553),(1406,140754468823260),(1407,8707912661914837622975),(1408,1153060609002799291),(1409,120960709206221),(1410,118210252030099),(1411,119860459299015),(1412,121508652843165),(1413,140203236384958),(1414,188188346729172904513915453444),(1415,24764194929),(1416,188180185631299740482142339076),(1417,16711663782),(1418,140200350539946),(1419,11806479187917081387033),(1420,3023205),(1421,8744810636617775857818),(1422,104466155413658),(1423,207266465562683),(1424,1035945576066769090),(1425,1153060608600154331),(1426,130305819607204),(1427,138554371817629),(1428,117110606332057),(1429,136903493386393),(1430,25502392365),(1431,71939794188730202729169068),(1432,1724175665335251888982071854546948),(1433,136903694680233),(1434,13691756731),(1435,112162736898212),(1436,954870333856481429),(1437,208915598770235),(1438,14429659286),(1439,1531271707766530077),(1440,102770500975310554949681181),(1441,1441185969377509405),(1442,927843789497942074),(1443,1035929080640585878),(1444,8389599292),(1445,12684599417),(1446,12175256455500821782597),(1447,25502392397),(1448,76473302905775407435628702),(1449,117572721930475793989894150),(1450,1630372891680661546),(1451,544969643799281696),(1452,70729097265496320885670042),(1453,1148547110146531482),(1454,196819964190799),(1455,1058450378587496602),(1456,9482775010346799063275),(1457,1148521271623278762),(1458,186923084324884),(1459,1630365194897940554),(1460,136900473307283),(1461,139100771614868),(1462,139100973129898),(1463,1441255788768591897),(1464,1585451794304696352),(1465,126458200178887),(1466,12752068774),(1467,1441184869865873447),(1468,120960776315033),(1469,202868284858475),(1470,3121473),(1471,1035932928931324066),(1472,17114710203),(1473,140203907686590),(1474,131954214576300),(1475,140203504820414),(1476,1540278907021344790),(1477,140204713058494),(1478,12348547095),(1479,140754603065531),(1480,279798931434322232469683748868),(1481,9187518994583777738888),(1482,1720444883825385534),(1483,140202162307231),(1484,25502392349),(1485,17181958207),(1486,990912328102273171),(1487,140200350539951),(1488,1135043461646319684),(1489,121508518387863),(1490,986406529451737274),(1491,8818530073762952954042),(1492,1139531115335614620),(1493,9187518994583777738920),(1494,130304477339796),(1495,1135028614817333420),(1496,1135028614817333413),(1497,68727597391928),(1498,130304745775252),(1499,1153060606519386260),(1500,136354945187960),(1501,118211795779737),(1502,121510733455532),(1503,8781695141206715383966),(1504,1148545463832141990),(1505,132506654990502),(1506,963862687354896441),(1507,563010433741979690),(1508,1139543212514050235),(1509,1711499814158442582),(1510,145655974592827369775372087065332959723524),(1511,139101912670395),(1512,65893504672012992762839186),(1513,139104396091581),(1514,140754468872412),(1515,103366442426531),(1516,1441214007326613529),(1517,1053959968133062742),(1518,17114652847),(1519,140754468831445),(1520,140204444623061),(1521,140754468872405),(1522,1053925883809447993),(1523,1058466873409495212),(1524,544985588395606036),(1526,42208100647482305233536249587660325032),(1527,127005942423702),(1528,9335137989766059327641),(1529,1148549312122904727),(1530,140200082006182),(1531,140203236196527),(1532,1071983719336976550),(1533,64079267288767121828520082),(1534,15503384722),(1535,12752117929),(1536,1148531165885612183),(1537,1148556460089540798),(1538,2292112849937298661624139822972932),(1539,963883581633183830),(1540,8523364145386782736542),(1541,4612194985665668546601),(1542,15503704233),(1543,15503909015),(1544,140198873915539),(1545,130307832791211),(1546,1148544912465404070),(1547,990909029164458135),(1548,140201558565055),(1549,14430150863),(1550,140204713058517),(1551,127008023036050),(1552,8560244127685068505224),(1553,981888635099136155),(1554,11806461204855593074729),(1555,435580206647270394557213524506863172894724),(1556,227054654545939),(1557,140754468872365),(1558,68727597834276),(1559,1612347497383321638),(1560,1612347497383321641),(1561,102815747006615),(1562,1144050653250224164),(1563,13135162773048992120900),(1564,9298212923640260730916),(1565,1607847193539321881),(1566,120960977633477),(1567,136353804181624),(1568,131955757670512),(1569,139654084608112),(1570,126458199531622),(1571,139654889914492),(1572,136901815509156),(1573,14094348417884660523070),(1574,13873554963452036726852),(1575,1080981572541087827),(1576,13135216819544397938756),(1577,1135039063197163588),(1578,1049459673752182932),(1579,138552223965370),(1580,8855274894738653503546),(1581,139651869827258),(1582,140201558532259),(1583,1950120765219479577),(1584,628949711139100025436471885950),(1585,115461787800176899405111358),(1586,1693493109143355513),(1587,138554573144173),(1588,1148531167496462499),(1589,76776087826070365315522711),(1590,1053962722549948575),(1591,1157562009069781155),(1592,76775645018629903741820990),(1593,9372081032906099441784),(1594,1135043461647253572),(1595,102265185853589),(1596,13135225826743652696132),(1597,72543150109230114912059504),(1598,70428046546350011233812638),(1600,103365435662484),(1601,74962256307206961366515768),(1602,9298212981914779746415),(1603,1053953926456688786),(1604,8634067138823836885154),(1605,1134990677101756476),(1606,8670960626969712246931),(1607,9372067517158945046702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2475635,get4 s2475635 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2475635 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c45f5c61912b1 0x40c23d83530692 0xe9c57f83890856 0x13744a58c4c8693) (w 0x2bfe2a586030ee2 0x8be1178231051d 0x16f657f82318b7a 0xd240818c6d0649)) (q (w 0xd2653083248207 0x298617582a71259 0x3c5a28acd159e 0x13d41918321120e) (w 0x11ec52d857111be 0xdfc2b8834b06c2 0xe9c081838907b6 0x241c00789c491bf))) (q (q (w 0x2bfe52d84bb138b 0x2bfc2c18c5d1389 0x1d24e2c3230642 0x12ec03a4aff814a) (w 0x31fe23680a4989b 0x6a4e2c47b1389 0x3c3828c919152 0x324e52d84bb120e)) (q (w 0xdfc1a988df1389 0x40c374835d0712 0x57c57f48df874e 0x325625d89c582c2) (w 0xd2623d84f10692 0x64c61a8c711741 0x13e4052829503ce 0x80c03b84b308da)))) (q (q (q (w 0x12ec64986b304a6 0xc925d0c30514b6 0x31fa5d0cba104c2 0xc94101807718d6) (w 0xd2464a8ba10976 0x10bc23d835d11be 0xe2c1c683890dd2 0x40c1d3837f06a6)) (q (w 0xaa44a3410391ea 0xd26156828c8407 0x1ba60a38149051d 0xa3c14482af017d) (w 0x5c1dc863491bf 0x251e24d88448c6b 0xe9a5d0c1611429 0x23242e54c3591da))) (q (q (w 0x296e2c18a5a9193 0xb8409486310e09 0x122c0c982290342 0x2bfa635cbbd166a) (w 0xd4c6354aff8976 0xf6c61a842f0206 0x126c4344c35874e 0x30d61a58c3498d7)) (q (w 0x2242638c1a30471 0x30dc047888b13b6 0x276c42d4c7f8e1e 0x1c3e3878c7f10ba) (w 0x12f25acc31716b1 0x2ef4275848b0342 0x30d40818361085e 0x26a263fc3a707b6))))) (q (q (q (q (w 0x1b0c29284c11876 0x28544838acf0036 0x296c0b884bb001e 0x5c6182831d063e) (w 0x984647898900f1 0x2cd417046c38a2a 0x5c425d86c308da 0xe341c484f7040e)) (q (w 0x11f4217847b177a 0x40c1a9837f06c2 0xe9c1ed8c3509e2 0x2222081c34b18fe) (w 0x21fa0b8c8810aba 0x5c60b885550a9e 0xdfe2f489bf0de1 0x136a1d3c1031705))) (q (q (w 0x1b0e2378c7d00fa 0x23b261ac00f0255 0xc2c4254c3b88f6 0x213c185897898ff) (w 0x324e1858850991f 0x16f43a6892906fe 0x1b0c2178bbd0b92 0x185c1a987ad191e)) (q (w 0x13a44e38389074e 0x11bc36189aa8b7b 0xa3a2dec5bd1876 0x315c23a81a518ee) (w 0x1eb61b089ab00c6 0x11c463e80a11899 0x8ae115828e991f 0x325606d84bb0075)))) (q (q (q (w 0x1eb2647cc8f0869 0x1eb62de8c7d0976 0x1ec1b0806317d9 0xe241c583a7191e) (w 0x16f446e87ad0b7a 0x1eb60928c4c86c3 0x1c121b0c4f506c1 0x1c9436c86c514c2)) (q (w 0x15d43be85730022 0x8c22b9c6170462 0x49423b42318c2e 0x143c25d80750aeb) (w 0xe242b982310c2f 0x23b42178bbd09ea 0x8c61d385bd06c2 0x221b0cc3b1879))) (q (q (w 0x17f41b0838986be 0x8c611883619876 0x31d21d3c3fd09b5 0xa3a2b9c23106a6) (w 0xa220f0c28b03c2 0xe9c23745bd8346 0x12cc27c477d8c1a 0x1d2118c5730462)) (q (w 0x1ec2c848dd824a 0x29860d183488b23 0xe2c647842f177a 0x8c62b98231138e) (w 0x241c00889cf0035 0x27c01d4573801e 0x8c61b08230939f 0x1921b0c0090bf9)))))) (q (q (q (q (q (w 0x1644354bed8236 0x29b44184c7d9066 0xab41444c8f903a 0x32661858946992f) (w 0x218a64dca85128d 0x30fc44c4abf957e 0x327e1858848993b 0xa7a650c0a30075)) (q (w 0x2092651c58d142a 0x212c446883915e2 0x2a3654685c8994b 0x2a12653c5551509) (w 0x2fa654c939130e 0x32ae1478289057a 0x30f2288c4130a21 0x273c49d4c3d91da))) (q (q (w 0xe2c36184350976 0x32b60c587508d87 0x10bc657c2b1051a 0x8c461e84f70d86) (w 0x1f463b42318206 0x1b0e237847109b6 0x20e2658c5970ca1 0x1e22659c88b02d6)) (q (w 0x3fc14449d393a6 0x1e42db40ff851e 0x80409387050e4a 0xb6c16e8205040e) (w 0xd4c1af8b3500ca 0x40c21a80bd016e 0xe2c11887b3187a 0x81410384bc8b6f)))) (q (q (q (w 0xd7c59a806505b6 0x10d41188103017a 0xe2c2db84eb187a 0x2cd4509848a8717) (w 0xf6c2178bbd0b6f 0x8c40818c3d0716 0x8c610682e28207 0x16644480591071)) (q (w 0xe2e449854f1135 0x280628d8a01144d 0x11c41e7812100c9 0x274c44b4a1388de) (w 0x157441c4a279116 0x184c3354c3d906e 0x32d60da82628cd7 0x40a65bca25107d))) (q (q (w 0xbac42941038696 0x64c2454cb98bd2 0xfc01d844c9977 0x6c4d986f6997b) (w 0x330659a8caa997f 0x215207fc00901fd 0x49c23b4cc38936 0x27e44454cc58026)) (q (w 0x24545ca4cc79106 0x2d665ac82dc922b 0x332623b83d1166a 0x293a665c6e911bd) (w 0xecc0094a4f80c6 0x333e1d98078999b 0x123a566c00f1599 0x2ef40a48cd187a2))))) (q (q (q (q (w 0x232c58e82dd08ee 0xeb40324cd38252 0x3356238846f0242 0x33260948cc91195) (w 0x180a66bcbbd0871 0x49c008498b9316 0x11ba66cc2e304c6 0x4a446f4ccf999e)) (q (w 0x336e02f8b1d05ea 0x180a66ecbbd08e1 0x2f466b4cdf82e2 0x113c1c2844899af) (w 0x1cdc52189f899c3 0xea671c07307de 0x117c44f4ce5819a 0x302e1758c0a99cf))) (q (q (w 0x2062674ca851085 0xfa675c2a70552 0x133a676c0db06da 0x114422347138e26) (w 0xfbc0ab8ac899df 0x246c2668ae70c06 0x244c3a988d10e9a 0x33ba678c5cb0e96)) (q (w 0x1c544fc8cf386c6 0x33ce67984cc99eb 0x91267bc6cd06b5 0xe8c27f85050a46) (w 0x1a7434a86770006 0xb0c4f98c928007 0xd0c1b442c38582 0x2aa21a1c3ef087e)))) (q (q (q (w 0x10fe001805503fa 0x23e41a1869b0586 0xd44078a830d2a 0x55c1f7871d1252) (w 0xb0c4e088108587 0x240c0d481ab08ce 0x23444fc874d0aba 0x1d2c4898b950ea6)) (q (w 0x10fc34d42c38b96 0x1a5447c8a850686 0xd42ae880f1506 0xfbc38e81a90356) (w 0x2aea21fcb9502ae 0x1ac405382af01e6 0xbcc3f88b6b0512 0xce4542819305ca))) (q (q (w 0x13404280891572 0x10fc0258049010e 0x18dc4fc82c30bc6 0x24dc4688913129e) (w 0x1d4c3a587550eae 0x119c2e589030e9a 0x24a40ec42c38aba 0xa9c161443f92aa)) (q (w 0xd0c0c0869a8587 0x2a0c34688f9035e 0xfbc186815700da 0x234448989f9172a) (w 0x240c3a687530e96 0x20ca1a1c55d0b96 0x69c3f986778936 0x17243a988d10c86))))))) (q (q (q (q (q (q (w 0x1ef41a182a91032 0x2d32161c2c30fda 0x8a4665434387da 0x1e943d9879d08f6) (w 0x2db449f81290242 0x1ac61828c9f05f2 0x148c554c4a11591 0x250c3cd87d11002)) (q (w 0x76a55dc6030aca 0x1f4440084c106ae 0x31120edc9430f36 0x2f8c2d7810315c6) (w 0x4842384cf988f6 0x212417c88df1996 0x64c20c869b0502 0x2aec50284c303b6))) (q (q (w 0x1594153891b12aa 0x244c35888590c06 0x76e2e4874d0e96 0x148c409816d0961) (w 0x65437084c30812 0x27d425081db16a6 0x250c2b28cf910b2 0x1c0c44286b10c06)) (q (w 0x1d544aa89c11226 0x16542e4874d0e96 0xb0c41b87d11002 0x20143008cf083b7) (w 0xb0e42d879f0faa 0x1e7c3ea88051541 0x1ac64a189291732 0x2a861ac852d0981)))) (q (q (q (w 0x140d4836909a5 0x2b6416186b09577 0x2a843a988d10b2e 0x17a2161c95510b6) (w 0x12ac4558625167e 0x133443483ef0d63 0x2014182860114f2 0x21a2678c79f0faa)) (q (w 0x33c44a186b10e16 0xb0c15182ab104a 0x1f54402885b1542 0x2b64494891b0f3e) (w 0x1d4c468859712aa 0x18046798c6a8587 0x81418b8cd88d63 0x230c0d38273194a))) (q (q (w 0x3744bd803b177a 0xd8c1b6843101b6 0x33bc47a8c1b0892 0x1d5c31b8451152a) (w 0x234435886030a96 0x9ce24d88690ea6 0x9cc1558a951049 0x20e4161849b10d2)) (q (w 0x1d343a58913111a 0x1d1c02042738b92 0x874111863f03ae 0x2aa454187450332) (w 0x127c300830d15ce 0x1d1210ec2a70942 0x2aec56482c3883a 0x180c2b48a8311f2))))) (q (q (q (q (w 0x128424f849b043a 0x16bc08146b1854e 0x230e23d8be315c6 0x21a446186b110b5) (w 0x231c48f86370936 0x24dc468891304e6 0x1d4c3a587550eae 0x1e7c3ea88050b92)) (q (w 0x76e0ed883910fe 0x22aa139c2290fb5 0x1f6e31286af1562 0x230e1a98a470205) (w 0xf8248fc8f91575 0x1e745f34a478762 0xdc01a84d297c7 0x32964948b4e97cf))) (q (q (w 0x33663a689291731 0x33c625d84b90e75 0xb0a67cc20700c9 0x1d5c31b874d12aa) (w 0x6ac2b484ce8587 0x22ac5cc862499f7 0x24a467ec49f0942 0x234467d8be712ea)) (q (w 0x255456c8ca50ea6 0x21c2584cff8e9a 0x1c0c67f8d018116 0x1ac44304cff8eaa) (w 0x24dc48d8cff1022 0x1d5c31b874b1226 0x2f9c3a6895512ea 0x2a0a358c75311a2)))) (q (q (q (w 0x127c2508aa9123e 0x25544ba891b0936 0x234467d8be70e9a 0x12ec65e491f8ea6) (w 0x11241b680db197b 0x10242584cff888e 0x4de37081371a07 0x207424d870b10a9)) (q (w 0x1ac635885c89a0b 0x17942cb852f19f9 0x24a465288d11226 0x17243a687530e96) (w 0x1ef43f6883f1a0f 0x1ac63588d098f0e 0x204a685caa10c49 0x1f444008621026e))) (q (q (w 0x264409c89fe826f 0x27fe0ca84bf0852 0x180c120824b03a1 0x1c2c4114d0d956e) (w 0x4dc4ff8d0d0556 0x12842f4852d0a5e 0x1c0c62285e5093e 0x246c49489371226)) (q (w 0x1d343a9874b0eaa 0x20dc42c88850b92 0x1ac440087d10f36 0x87420e41378b2a) (w 0x1d5c31b89371236 0x1d4c4688be712ea 0x247c3a689550e8a 0x8763aa87031a02)))))) (q (q (q (q (q (w 0x134c30081c5066d 0x5b41ad833d099a 0x14c431284c10986 0x25544ba87570c6e) (w 0x22ac35186c90e9a 0x234467d8be7093e 0x1302155c4a10ea6 0x5bc1c884b1078e)) (q (w 0x1d54381874d12aa 0x2f8a358cd050d47 0xc2c42186c9946e 0x1ac4155491f860a) (w 0x13ec2ca891f0586 0x172c10e87f50bc6 0x9c45a1421d854e 0x22ac31086250d3e))) (q (q (w 0x20ba138c6030ad2 0x1ac6182830b0d92 0x12e44f584bb0db1 0x247e5f1820705f6) (w 0x435180af1569 0x246c1388aa900a6 0x18dc3a589130e9a 0x127c455865d0eae)) (q (w 0x107426142718942 0x1d344aa827113c2 0x9c62e487570c6e 0x9c4154870b1031) (w 0x20bc3588a850ad2 0x20cc3a58913123e 0x1fb4418849b0b92 0x165410e87870f7a)))) (q (q (q (w 0x2a8c2208624843b 0x754020863b0c7a 0x9345a18aeb032a 0x26b43018267156e) (w 0x1b2464f42718942 0x12ec36e463b860a 0x81c17d84b913d6 0x66455b465d97c6)) (q (w 0x18ec5428271135a 0x1e6c3e8880109f6 0x18dc32e88490942 0x1d2c3ab89371226) (w 0x21642e482a70ea6 0x165409b821d106e 0x48467c413783b6 0x2cd410ec2dd05b6))) (q (q (w 0x18ee370840884e3 0x87610e8a3705f9 0xbf61d8840f07c1 0x2b3a236c46d05c1) (w 0xc14138465d801e 0x81c23685148d63 0x126c678446d977a 0x2cd423688cb15c6)) (q (w 0x76c09b86030a96 0x33bc623446d8206 0x1e1e6528cfc8d93 0x13341b186c915b2) (w 0x24a409b846d0c02 0x2f9c3a6895512ea 0x1b263a988d119f6 0x21c04486b1066d))))) (q (q (q (q (w 0x1d5c31b81db0d92 0x24a43c346c9854e 0x20ac35182aa8f0f 0x1d344aa89750f0e) (w 0x1d4c4688cfb17ce 0x1eb43b642ab854e 0x11c402d89b70872 0x21c04483368edb)) (q (w 0x13ec67382aa8f0f 0x18dc1618787083e 0x326a155c2a70eae 0x1b24155860119e6) (w 0x40c0ed81370b2a 0x22dc2e4875311a2 0x230c21c42ab9a12 0x2ef466e858b133e))) (q (q (w 0x76c09b82ab0a6e 0xd7c23c83e08557 0x1b2629a83b1081e 0x1d2c48986b108d9) (w 0x76c09b86c90b92 0x11b45d9884888db 0xaac4428837054e 0x11b60ed81370d92)) (q (w 0x33742c588f50865 0x11442368537177a 0x4dc36482ab188a 0x1040eb42ab83b6) (w 0x335c05e8c548867 0x14dc3d8846d977a 0x11ec29983608d63 0x76c09b86c90556)))) (q (q (q (w 0x2b644538b2c826f 0x14b44da8aa083b7 0x12ec46587048557 0x22ac3128133091e) (w 0x20343ee87a70ad2 0x24a467d8cfc914f 0x76c3b8876f1486 0x9c44538a8e9187)) (q (w 0x2bc43858828914f 0x213c49c87690c6e 0x12e415588c3114e 0x1e9c64e849f0942) (w 0x76c42f880d0fba 0x4a438248a7912e 0x7cc16948c38976 0x1d742a586a90a2a))) (q (q (w 0xc2c17589391952 0x11dc08688c3109e 0x225c45383b10972 0x7fc16948a7907a) (w 0x290c354810d1576 0x123c3b1875d08e2 0x18940998aed05da 0x2a0c47c869509f6)) (q (w 0x1c5c67d41ff9156 0x220a0ffc1ff0ad2 0x32f2176c137114e 0x114425c8437016e) (w 0x4dc08182ed193a 0x2b9c00188aa85db 0x171438e86431862 0xd643b8876f1486)))))))) (q (q (q (q (q (q (q (w 0x20343ee8979172a 0xe441888b0aba 0x1c7c17884dd1a15 0x229e28f8501178e) (w 0x2b9c0c1869b0e29 0x22ac34a88a703fa 0x12ac2098003061a 0x20343ee87a70952)) (q (w 0x222c2ae889703b6 0x2b407640039106 0x2c340b782a50953 0x331c6188b951052) (w 0x1dbc06080d50556 0x270467086690e2a 0x119c160800310da 0x225c0ed880d0f4e))) (q (q (w 0x85442788831116 0x222c28f88830aba 0xe42f883d112e 0x220c4e08cf5187d) (w 0x24a467a44ab9116 0x19a64458c9d137e 0xbb4255c4ab0005 0x113a176c137112e)) (q (w 0x1c1467f80db070a 0x4dc64e84b90976 0x2fc36985b6914f 0x12046708a0501aa) (w 0x1ecc64e847f0f3a 0x4dc45382ed05f2 0x1b4c23d87b28da7 0xba450746d385da)))) (q (q (q (w 0x22ac4148625054a 0x69c64e84a10fe6 0x331c3218c3107de 0x290c112863713ea) (w 0x1dc43b9877509ba 0x20343ee87a7150a 0x217c441888b0aba 0x32723bac84f107a)) (q (w 0x1b4c3ba847b15c6 0x4dc08182ed114e 0x290c67d88aa85db 0xaac0ed87630c4a) (w 0x217c24f84a10bca 0x20343ee87a719ba 0x225c09081330a2e 0x14dc3d88883107a))) (q (q (w 0x225c255813705da 0xc4c0ff44ab826e 0x127c25082ab03b6 0x1f743d3885f0936) (w 0x11b44278897101a 0x1ec429a8133107a 0x12ac17688830a6e 0x19a400141ff826e)) (q (w 0x4dc441889703fe 0x1e7400485fa8007 0x16bc001853f0a7a 0x81c638400385da) (w 0x3a09bc2f504ee 0xa3a0f1ccd303c6 0x51c03241ff8326 0x24e436242ab8762))))) (q (q (q (q (w 0xc4e49c884885db 0x16f2236c0790779 0x14dc09b44ab85ea 0x14d610382e0826f) (w 0xec41f085b50bed 0x14fe299810306c2 0x1722334c3571321 0x13d400146d3922a)) (q (w 0x1dd600a80be8007 0x17dc3d2813f08e1 0xb6a3d4c47b0f52 0x96416e48a78402) (w 0x12ec4f586fa84b3 0x27aa461c2070972 0x12ec56586fb0416 0x11dc0a38cd091eb))) (q (q (w 0x58410686fb014a 0x245609382dd05c2 0x49c48a853519b9 0x24561db89888a6b) (w 0x14d425d88f50df6 0x7fc50345358972 0x22643d089b083ff 0x265c44c48f59136)) (q (w 0x14d4429491f8006 0x14d644d88f51272 0x232c02d84bb0df5 0x25e400188f492f3) (w 0xc48f87630a6a 0x247c3b18cb88a6b 0x14d629a80031136 0x240a47aca311135)))) (q (q (q (w 0x23d429a4989834e 0x14d6001891f0ec6 0x230e4bc88c30f39 0x1b3c5518abb1081) (w 0xf9c20486e109ea 0x4e40b684250962 0x20542ca86af167e 0x2d7247ac7e50f5e)) (q (w 0x55c310491f8abe 0x16da3edc9c90fb6 0x4ec19980a7060a 0x30c448f87db02da) (w 0x205427a8841054e 0x84c16087e50f5e 0x18dc3aa875311a2 0x23d408685c90eae))) (q (q (w 0x1d54381895513ea 0x1d3448d875311a2 0x218c10988990b92 0x1f6e00188870582) (w 0xccc0b782af1059 0xc141148b370546 0x23d43ed82dd05c2 0x84c16085e3110e)) (q (w 0x1c0c3a988d11236 0x27d43ab86370eaa 0x22642e4874d12aa 0x11fc3ce800310c6) (w 0x1f6e001888f08f6 0x2f2247ac5af0bf9 0x14d400188c30fb6 0x7404a8cca8fb7)))))) (q (q (q (q (q (w 0x135c26183570326 0x255432587270a62 0x230e18488b48e4f 0x12c419983e7060e) (w 0x1c9e393816d05d2 0x10a4416819313e1 0x1c9c1ac86a30c62 0x165427a8841054e)) (q (w 0x246c3f287af102a 0x18dc3aa87030e9a 0x178c43185c90eae 0x1c9e44c821310a6) (w 0x188437181671a05 0xcca4bcc9c90c4a 0x5b417484b11186 0xa9c618891f12f2))) (q (q (w 0x20542ca84f51082 0x1d4c46887e50f5e 0x1d5c31b87550e06 0x1c9c4fa88c38b92) (w 0x84c2e4874d12aa 0x226423d879d10c6 0x1c9e0018853110e 0x1c9c47ac8f50bf5)) (q (w 0xbe4393c5350fb6 0x11fc00447db8a6a 0x26b618488aa932f 0x13d442082251185) (w 0x214c44c85c90ea6 0x265c1df853f111e 0x2400188870fb6 0x692001c7270a6a)))) (q (q (q (w 0x30a430f45358316 0x1c9e4e4853f9546 0x2de23edcbad0205 0x106405748c388be) (w 0x26d653e835a932f 0x27c6435832710dd 0x27fe42e832710c1 0x20243d187d91a0d)) (q (w 0xc145ba4a7d864e 0x69c44985550c06 0x1d2c468891312d6 0x29f444985c90ea6) (w 0x2204454888494fb 0xc27c8c7314fa 0x2aa62558bbc94fb 0x2ec67387db1779))) (q (q (w 0x2eb45de47db9186 0x22544548c72956f 0x29f653e889b0006 0x325a55dcb2315f9) (w 0x1e740048acf8346 0x13e43a18aed88fe 0xe53e80030c36 0x2d9a3a1c61b0bf5)) (q (w 0x1a943424a7d8e3a 0x1e2342c19b169a 0x2f3c2fc4af18252 0x81c4f54b2388fe) (w 0x12043c285fa96eb 0x1b045ca4bc98f1a 0x133c11f85a08d83 0x8fe46887390ab2))))) (q (q (q (q (w 0x14545c1820f08ed 0x1ba424784bb0762 0x293c29a80030ae2 0x33c01d420f89ea) (w 0x4c007872c819f 0x2aea5f3c31f18d2 0xc1078c298c22 0x81c17a8b14841f)) (q (w 0x40c17e80650006 0x4844b442fd841e 0xbde00182fd05ee 0x1c9217eca8d0d89) (w 0xec423746c585da 0x30fe5c180028e4b 0x24a43628321001d 0x12e44588c3f1532))) (q (q (w 0x17243a682f7041e 0x83e00184bb1852 0xbde43789391089 0x15c410785af0c0d) (w 0xc6c138420f8006 0xe1452d800e987f 0x2dc21b8c110642 0xc5bf86350d8a)) (q (w 0x12ec0818c291706 0x1db430385b50006 0x24a43648571187e 0x83c08185c90e9a) (w 0x17c66b46c98006 0x1ac427a86c89853 0x144c4f5420f841e 0x15c430345138252)))) (q (q (q (w 0x11dc05084368d63 0x40c52d83b7070a 0x296e63b84388d93 0x1b1600780130d89) (w 0x2e0a61fc4bb00ed 0x11c421c8c7702be 0xba41f389e698ab 0x1a8c15483330962)) (q (w 0x1c0c5dd882b02de 0x1eac3ab86370eaa 0x27c06f4c719022 0xba435189789937) (w 0x20ac6458c310932 0x165427a8ce7107e 0x1d54381875311a2 0x214440887e10f56))) (q (q (w 0x24a41bf886f111a 0x2e0c1828c710e9a 0x84c2d781030b2a 0xdfc4288885177a) (w 0x18442e4874d1252 0x25e2638c20f0006 0x20ac48f816f0952 0x35415382c31862)) (q (w 0x13d4670883f0182 0x23442ca8b83060a 0x1d54381894f0ea6 0x221440887e10f56) (w 0x22344aa886113ea 0x17243a6892906fe 0x83c001861118e2 0x89424e8ac88587))))))) (q (q (q (q (q (q (w 0x13d441f82a71862 0x104c3a088fd04fe 0x2184161886f0953 0x20444428851111a) (w 0x23441bf87ab0fc2 0x1d4c3a5891b1252 0x184463885c90e9a 0x3152161c20f0006)) (q (w 0xb0c00185af0206 0x241c1f18978923f 0x20fc1908c31044a 0x57c50b813309ea) (w 0x16542388b8319c2 0x1c0c3a988d10586 0x20443f087ab0eaa 0x21844fa8851110a))) (q (q (w 0x24a41bf888d12aa 0x184448f85c90e9a 0xbda161c20f0006 0x223443082c30952) (w 0x1f84408888510a2 0x24a4468837f0f56 0x1d343a9874b1236 0xc308891f0b92)) (q (w 0x24a41bf42c3841e 0x12a62e482f78e9a 0xc8c483420f841e 0x181c5c1857f123f) (w 0xb0c001820f150e 0x30d40098a08841f 0x2b26615879c9413 0x2b245058bd311e9)))) (q (q (q (w 0x83e00182c3041e 0x1d4414681a11779 0x293c66442c38872 0x152c5c048f59196) (w 0x315618d8b829593 0x21ba107c003041e 0x9fc3934c71937e 0xc8c1908acc9917)) (q (w 0x18d425d87050d92 0xc08185b50eda 0x29cc107888b0b5e 0x1ac4001820f1116) (w 0x16d610780031116 0x339c41482a515a5 0xd4c18284f5107a 0x27cc3b4863713a6))) (q (q (w 0x83c44b884f05d6 0x16d60018b830b6a 0xc8c1908a871599 0x2cbc527846e8d93) (w 0x5b40e6476d876e 0x32cc6188a5512f2 0xc8456683e30eda 0x13d441e8ad90646)) (q (w 0x1f743d38595060a 0x1c0c4a58a43101a 0x2a843b486370ece 0xbac2f4876309ba) (w 0x16bc44b885f109e 0x2e0a0e6cb830b52 0xc2da81cd0d92 0x1ac20e6c20f1106))))) (q (q (q (q (w 0x184436445a98c22 0x2e0c1078003039a 0xea423741cd8006 0xc62a81cc841f) (w 0x141e2838762839b 0x31da2daca5b08e1 0x1ac6238843902be 0xc0a3b6c3d108ed)) (q (w 0x334c03a4979827e 0xf7c23749d3863e 0x29ce61c889294b7 0x1832550c1cd0c39) (w 0x163c3064ad982be 0x30e64c288809707 0x17942f482eb1465 0x327e3a6892918ab))) (q (q (w 0x32f60e68cb38b92 0x331e55086070005 0x2aac5a6833f0f9d 0x1c7439c84ff0a02) (w 0x25463a874d0ea6 0x11bc0a0812b0b92 0xff4633888d08ee 0x119c03e83e30b06)) (q (w 0x21443f087ab1126 0x98448f47cf8a96 0x331c3e7891f8c16 0x32f40e68aa10006) (w 0x2a861918c028f9f 0x2a7423b83d108e1 0xffc5d340a38146 0x1f403d858e953b)))) (q (q (q (w 0x31d662b83bc974f 0x20e265ec2af01bd 0x2b3a664c8891452 0x322a665c79d0bea) (w 0x28544904c8b86ae 0x22c419083230d66 0x334655d8ccb0c1a 0x2aea66bc0030f9e)) (q (w 0xd82677c7cf1996 0x33bc23783b10a12 0x192284ccd70f9e 0x33be1198cd7827e) (w 0x14260e6850909f1 0x11da678c54d16cd 0x1f400b83b30256 0x33d6191860c99e7))) (q (q (w 0x17f267cc3210c19 0x28142d5812b117a 0x33c442c4cff99ea 0x340e17f8ace99e3) (w 0x73427c8aed0f9d 0x219c2a6886a9a0b 0x342632288269a0f 0x341467fccff08e1)) (q (w 0x73428487cf0006 0x342e038884c8f9f 0xff448c8bff0b1d 0x1f3c27c8d0508de) (w 0x16d2284c1cd0a12 0x5bc41247cf88f6 0x34361fe83bc9a0b 0x2134687ca25105d)))))) (q (q (q (q (q (w 0x9a42ac89bc9a23 0x2abe557886c9a27 0xc0e68cd109f1 0x1a1c0cd4cc7998e) (w 0x1a12668c6df0d0f 0x167c3c883c707ca 0x1ce439081fb1282 0x289c500826d09ba)) (q (w 0xbac4de87630eca 0x220c2a688971676 0x1cca342c88b0a32 0x28062d089bd8e36) (w 0x331c513caed0d09 0x224442784f90386 0x33fc2338509039a 0x13e40e18cc70d0a))) (q (q (w 0x142442784671122 0x2a82342c003039a 0x16142c18acd039a 0x2a8628486850006) (w 0x237602d88dd08e1 0x13e455d84bb1996 0x16142c18acd039a 0x2a8428486850006)) (q (w 0x13e40e18a268007 0x119c2848891109e 0xd22513c1cd0006 0x1c7c26e84c30326) (w 0x11bc63b839b0f22 0x2e9c4418a2708e2 0x13e444585190d0a 0x14240e680031122)))) (q (q (q (w 0x11bc5d184768007 0x182c54e89188a13 0x157443446858c0e 0x116c3f74a2790e2) (w 0x1662576c1931543 0x1dbc3218b95034e 0x2e8e4e085998e2a 0x331e5a384b9139d)) (q (w 0x33fe15884bb195e 0x222268ac4f10005 0x27da5d1c3271746 0x250450e89f78326) (w 0x31543b184dd0dd6 0x346667f80029a2f 0x217268dc00309ee 0x302a68ec86b065e))) (q (q (w 0x347e42d88310a9a 0x20cc4348d071815 0xb9468e8d1f1a2e 0xac41468289014e) (w 0x1d8c26e84c30326 0xc68d8c6706fe 0x345e00184f71a2a 0x1f042a6849d0221)) (q (w 0x213442588451086 0x346c68b878b0fe2 0xb245a141119a2a 0x14041ab81c7001a) (w 0x27d426184cf0502 0x171438e863718a2 0x1cd439f84dd1486 0x1eac1378a250e6e))))) (q (q (q (q (w 0x153463388110fc2 0x20fc68c8893111a 0x2184437841309ee 0x3454001811110a2) (w 0x71e62c88528223 0x318262ccc0b1061 0x34640018d151746 0x31862ae82149747)) (q (w 0x2e8e00184f71745 0x31ba68bc9cf0ea1 0x175468b84bb18ea 0x14241b7836d11b6) (w 0xc22b8ce1088e 0x2e8c46dc00309ee 0xac45504ba38222 0x255426181931543))) (q (q (w 0x111c1b184cd0e2a 0xc68c845718ce 0x44446d889b0aaa 0x13dc5d18d151126) (w 0x4463d41118006 0x2fae22e8bea9747 0x24ea637c4f719fd 0x33cc1a88c190a12)) (q (w 0xc8c05d80de98eb 0x62c4798b13051a 0x30a463a84bd031e 0x31bc2a08a050206) (w 0x44468a8beb11b6 0x223a088c0030562 0xaa68ec1710a9a 0x2822015c03f00f2)))) (q (q (q (w 0x347e03a807900ee 0x1642690c3df0a91 0x155444d459180fa 0x20c01d4d239126) (w 0x275c62c4d25889e 0x146c605883693af 0x221468d887f02e2 0x212468a8881110e)) (q (w 0x316600184f70222 0x346e15886630fdd 0x33fc43f8a550326 0x13743758425014e) (w 0x149400185e50ec6 0x104c4428d151102 0x216462c88db10ce 0x236e00184f70222))) (q (q (w 0xc145ec87db1045 0x181c30686370baa 0x302c59d854b0ed2 0x13dc4408525106e) (w 0xc46d8c591092 0x44608888851a2a 0x2f523edcbd30bf5 0x236e30a8c2b0f3a)) (q (w 0xd8c6208457088d 0x2a143b88a4313f2 0x213444a888902e2 0xc0888d1911b6) (w 0x289458c84c297a7 0x40258cc88f0a32 0x126c42941018a32 0x14645124c41908a))))))))) (q (q (q (q (q (q (q (q (w 0x1ce4635867718b3 0x287268aca850ee6 0x1cdc0538d278dd6 0x14640c98a251a36) (w 0x2104431888f1632 0x34746208d1510e2 0xd4468b4b1991b6 0x2a8467085090316)) (q (w 0x2f4a550c0030562 0xc0888aa11632 0x291c1b04b199a32 0x1c963928008948f) (w 0x2c6600184f71631 0x2c644438aa11889 0x2d1a550c00309ee 0x8d42fc4b1981b6))) (q (q (w 0x2f4e23f879d0012 0x2f4c3ef82b10fdd 0x182c48c83fd08de 0x183c46d8abb0ebe) (w 0x325c08880031542 0x11bc23f8bd30012 0x236c55d891907fa 0xc307860b0ebe)) (q (w 0x1b0a48ccaa10222 0x10c409e81030f1a 0x11ec2e9843508e2 0xc088891901ca) (w 0xa2a088ca390007 0x2912467c5c3119e 0x4f405f4aa18562 0x68c4bc4c418142)))) (q (q (q (w 0x3104146828b195e 0x315c677497988e2 0x33be620828b051a 0x11c268ac323180d) (w 0x123a68cc233175e 0x293c1e88baf1612 0x118c4bc8cef08ee 0x25e615880030bc2)) (q (w 0x5ca4ffc9ff10c5 0x2b5a0adc14b02b6 0x45256bc93916fa 0x236c4bc46718ce2) (w 0x346e3078a389613 0x115c2248ced088d 0xa2c50280be99db 0x34a62fa84810562))) (q (q (w 0x25e2695c1a303d9 0xc37781111a52 0x34a61e985448223 0xd4425e818b0519) (w 0xac4238846f1882 0x44600186ef0222 0x28344d5850b148d 0x2c2467f8ccb08de)) (q (w 0x4464bc81111576 0x1b2630886c91715 0x133a4bcc5571155 0x9ea523c559035a) (w 0x2c2637c81b30642 0x34b604380890671 0x2d5e184816716ad 0x2d32021c2370085))))) (q (q (q (q (w 0x1fc1da4b4d8786 0xd0e1e18342876b 0x16a1e1c47b0861 0x132c68e46358c6a) (w 0x2d460088b509a3b 0x16da361c42f0d85 0x18c5db45b780c6 0x5660118158976f)) (q (w 0x78a015c0390055 0x4c2b941e38252 0x36264800c8ae7 0x34722b1c5630ffd) (w 0xae435a47ff8b2a 0x2bfe25c8afe8d6b 0x243258cc0151631 0x374600490d854e))) (q (q (w 0x318e2ff8c629803 0x1cb268ec54d10b5 0x1cb600780130022 0x2252697c1c710a1) (w 0x47c0a54d318a4a 0x2d9c4fa83a29a67 0x34de23189449a6b 0x23ca69ccbff19fd)) (q (w 0x233a69dca150b1a 0x246c494869b1462 0x34f6307866e9463 0x12c40b7816d015d) (w 0x22ac3308d130812 0xd5c31186290dc6 0x1f4c50e828104fe 0x1bac55787031436)))) (q (q (q (w 0x126424e87630ece 0x12c2314c2eb1272 0x11c0b783990806 0xabc156882908ca) (w 0x20343d38628955f 0x21b420988830fba 0x18a6088885f109e 0x30ac3ce87db1415)) (q (w 0x1c9414547db8c22 0x237419186f88e4b 0x344e63b84709417 0x2372392c7251416) (w 0x12ec0d24a0b8976 0x12e45b988e09a7f 0x8fc5638d349a83 0x14642a688c70e42))) (q (q (w 0x2ea40cf84bc9a87 0x29c18082ff051a 0x1bb433c8a1d119e 0x119c38783571a86) (w 0x104c44187dd101a 0x222c448886d10be 0x290c40b88be9753 0x289433c87370502)) (q (w 0x2ea41ab883d1a86 0x222c2a685190e1e 0x1f7440687a708ce 0x224442f84131106) (w 0x19e6436849d0932 0x1c9655d8ccb0e49 0x331a40bc4bb0ea1 0x1e742fa82890342)))))) (q (q (q (q (q (w 0x282c6894ba99576 0x19e439288171752 0x19e608887db109e 0x1cf41a98703155d) (w 0x153428c8a250e1e 0x20f444888831116 0x2c841cc470f855a 0x144425c835311c2)) (q (w 0xedc6a045118326 0x14441478c4108ee 0x144655d80470bea 0x23841bd83fb08dd) (w 0x21b442f851100b6 0x11c08884651232 0x19e415782ad0e1e 0x18a444b87db1232))) (q (q (w 0x4460888c9d0222 0x27ca288c49b180d 0x13c42f04629930e 0x2694150467988c6) (w 0x12ec03c470f8536 0x1e942fc47258972 0x2c0423f8481179e 0xd941ad48178c2a)) (q (w 0x2f9a48cc4cd1556 0xb6428a4987863a 0x11bc23b8a4f1a42 0xb665c383b70b06) (w 0x33124d2c4b9187d 0x1ec4e98aaf8772 0x2c8609382311603 0x26964d2812916b5)))) (q (q (q (w 0x17da5adc31f1641 0xd437a4b239646 0x168237ac0370066 0x261c3054ba984d2) (w 0xce24c3c613150e 0x182a5f3c5a11526 0xd942664cc5863e 0x344e58e8210998f)) (q (w 0xafe2c68a15057d 0x2024ffc9ff10b1 0x20617c8be316ea 0x20430c866f19fd) (w 0x171c08884b90976 0x2dd63078aba8103 0x26940088c691641 0x2c8458082be9643))) (q (q (w 0x2044d28b7505b2 0x20b2040c5c70222 0x32c0524d2182de 0x1d428840cb8162) (w 0x144639286fb00ee 0x35e18c80d71275 0x35e06b8915001d 0x144406b83171a71)) (q (w 0x35e25c85c70222 0x20604084bb12e6 0x18c02f82731981 0x3352288cb5905c2) (w 0xbe462481a30f3a 0x20425e85c70222 0x24564898cde8e4b 0x231c48a8a6f111d))))) (q (q (q (q (w 0x310c50e86e70dda 0x216c08088308ddb 0x1bb2080c85d10c6 0x4040c98caf014e) (w 0x32ac1398b6d060a 0x281417c85110242 0x20439285c70222 0x144630c866e8203)) (q (w 0x9c139828705c1 0x2d1c3a887df00de 0x40430c85110562 0x1dda080c5c70222) (w 0x171c08882f90562 0x32dc44941018202 0x26fc2a18a24850f 0x226c44788410ffe))) (q (q (w 0x144424d8887112a 0x406040810118ce 0x2f4c11689eb1955 0x17e42fd88bd0f3a) (w 0x9a288c2f90c1e 0xc6c49d82e31a6e 0x336a2a1c5c70222 0x2ffc2a182110452)) (q (w 0x150e2e381110636 0x1bb64658cd50ded 0x150e04085430201 0x150c392c31b0df1) (w 0x4042e381110576 0x70412f8b808a87 0x40415887f70a86 0x1fdc0c785c70222)))) (q (q (q (w 0x171c08881010562 0x150e68280588203 0x1e82463cb7d0e8d 0xa32537cc470936) (w 0x1bac50e80a71172 0x311c2f2876309ba 0xaec279861314de 0x22e6040810111b6)) (q (w 0x218a5bec61309e5 0x2df445c8cb78936 0x5dc14148b98202 0xd5c053809b0ea2) (w 0x2be449e8a1b143a 0x28c43b186f30dd6 0x29bc6238a710bca 0x44416082b10826))) (q (q (w 0x236c04088b90b8e 0x331415f40818202 0xa0e3358613150e 0x4042e381110102) (w 0x2044c38cb68103 0x2062e381110202 0x2db206bc4bb01ad 0x2454473830503e6)) (q (w 0x64c26187070e36 0x146417c82b10512 0x171c08888db10d6 0x35c4348a2710e2) (w 0x37a080c08110ce 0x49c158893b0cf2 0x7cc1828cd305c6 0x1c8448985010c06))))))) (q (q (q (q (q (q (w 0x26fc28f87650eba 0x289c080886f13e2 0x44443880d710d2 0x35e04088670b8e) (w 0x184c5438cc5180d 0x2c0460341018cd6 0x26945ba82d91642 0x5ec66842d98202)) (q (w 0x2443c888e70746 0x1c841ab8941144a 0x101c20284dd0e72 0x24443b187650d76) (w 0x319c683886f18e2 0x21ac16c88690a22 0x215443380d70202 0x171c08884670102))) (q (q (w 0x35e53282728103 0x40601d803d0539 0x17d45e783b11739 0xe8e5e48b2285b3) (w 0x270a288c0d51339 0xd2c47046f3862e 0x63c1504707872a 0x11dc53f84708e37)) (q (w 0x3ae07580809173 0x2c64657818b17f5 0x3ac22d82b10fde 0x18644af40818102) (w 0x236e61c888481d7 0xe5c1ca83d50821 0x16e412a827887ab 0x13c44bf42558b82)))) (q (q (q (w 0x96612c82e08b73 0x7ba2e0c3131109 0x2cca0dac275036a 0xec22748e188ae) (w 0x2014328403b807e 0x2aba488c79f0faa 0x1d248ac07b00fa 0x24540938cd30462)) (q (w 0x208c1938826930f 0x270e4f88866933b 0x1da4f8cd2f1091 0x232c104820119aa) (w 0x26764ce882a8403 0x1bca513c3fb071d 0x25bc2f74a65856a 0xc7415f45ef98ce))) (q (q (w 0xad44b0496f863e 0x17841c381ee94df 0xe4506839283df 0x232c2378c89007e) (w 0xfc01c8392870f 0x11fc61d84110c72 0x12d425b84b3070e 0x216a538c08109da)) (q (w 0x28345d54a7f8a9e 0x232c2378c89007e 0x20425984b7096a 0x18e401f8baa955f) (w 0x2abc23f8c3b0822 0x29c425a84b70966 0xe45c94a718102 0x12dc4e38a11007e))))) (q (q (q (q (w 0x29c46698b01896a 0x33342374b198102 0x1e72591c07f00fa 0x4a466988cb163a) (w 0x2c6425a84b700f2 0x12dc01d4b198102 0x4401d4b33896a 0x13b41c34b758026)) (q (w 0x12d425b84b3155e 0x2c040404aaf8102 0x2e4e1b88baa9603 0x12dc37d849b0e75) (w 0x334c04086fb896a 0x334c5998b19102e 0x1cee0408b19102e 0x18e253dca7b1081))) (q (q (w 0x2abc09486398eda 0x20453884b31602 0x139414982888edb 0x136626c8b6894e3) (w 0x27ac1148a7109da 0xf4439d879d179e 0x11dc1fd83fd1196 0x12dc25a80790252)) (q (w 0x27aa39dc76d0102 0x293c24782110292 0x11dc1e8873b14e3 0x12cc03c81291196) (w 0x1db403f84b5096e 0x18e4465473b8102 0x2ccc37d46398252 0x205c25b84b311ea)))) (q (q (q (w 0x210237dc0810e76 0x217239dc895144a 0x344c171476d94fe 0x20247ac07b102f) (w 0x3ec0234a7f89d6 0x115c383844b0bc2 0xf5c20840fb86e6 0xe1c47683930897)) (q (w 0x12cc01f803900f2 0x21721c3c081096a 0x12dc0404707991e 0x2b521c3c38711db) (w 0x1d7c5384aaf863a 0x11dc2c383b70752 0x5409488cb001e 0x29c604086fb155e))) (q (q (w 0xe1e5388a7f070d 0x2a2a0f7c2bb03dd 0xac45fb4a71857a 0x2a1c2bb8bbe94ff) (w 0xe1c27386130cd6 0x23d21c3c6fb0102 0x12dc335c127063e 0x1bec1c3831f13de)) (q (w 0x50467943878102 0x2972543c47708de 0x1c243a84b018772 0x227c08185e08e13) (w 0xaf455b8461057a 0x227e2308b790176 0xe600780130071 0xedc23b84b915e1)))))) (q (q (q (q (q (w 0x2bc626e8940956f 0xac44798a630531 0x97c5bf860c94c7 0x2aa42374b198382) (w 0x2c641a58c2918ea 0x298c0c7803d06a2 0xf644f82b1140a 0xf5244fc0270541)) (q (w 0x33fc01e4347868e 0x3004589403d81ce 0x23bc60d8ced18ba 0x12dc236403d807a) (w 0x9aa477ca5d199a 0x8a4170426b8c26 0x285a531c48b05ea 0x14241de88b900c2))) (q (q (w 0x1174275897e9553 0x225a01ec03d1633 0x241a599c88b0a3e 0x11ec30e4b79997e) (w 0x2f2605b8a62973b 0x1dfe28c877f0b91 0x18323d4c6110f51 0x16240714bf78d62)) (q (w 0x12d425b807497f7 0x182c2bb861c9803 0x181c01e8b9c9873 0x20c4774b9d8b02) (w 0x2932477c07f06f2 0xb6a526c235046e 0x826008820918d2 0xb5e16b87950bf9)))) (q (q (q (w 0x15f43cac127057d 0x30ee5c08b1d0afe 0x7c613b81a303e1 0x2db213bc31b1875) (w 0x11c409082d70636 0x2b6216bc47b08de 0x89c2dd4ad9974e 0x12ec55b4c3b8a2a)) (q (w 0x2dc27e822a98e3 0xedc54380790a2a 0xe4a115c4bb00fe 0x2ed2543c4f9008e) (w 0x314a63ac3610012 0x23ac5a64c5386a6 0x1aec44b48eb9016 0xd8463a85449913))) (q (q (w 0xc7c0938b1c991f 0x29d447188e4996f 0x2b3409384770736 0x2abc071854b0b0e) (w 0x238e01e88971122 0x1d9439088eb11c9 0xaa475ca750d76 0xf4c236402b8026)) (q (w 0x11ec3d9846f136e 0x201c4d9801a87a7 0x274c2c38639120e 0x12dc25a83d301c6) (w 0x6a1e9c03d155e 0x335437686dd0f22 0x11b46348c0288db 0x319c01e858b0752))))) (q (q (q (q (w 0x11bc1cd8439136e 0x8045b1446d88e2 0x1b7668680e28403 0x18c17a8201199a) (w 0x17243a6871d08da 0xf4c2378471024e 0x229a100c2d7007a 0x4c5bc446d863a)) (q (w 0xfe45678a868ddb 0x1bb403c834f01c6 0xf416b83d319ce 0x2ef417a846d196e) (w 0x7941fb43d38402 0x122c13e8113085a 0x6840088239166e 0x44e17a846d040a))) (q (q (w 0x44c1e981291791 0x8045de8479196e 0x44e67382d70a82 0x145c11a889d1191) (w 0xd4c23d87b31426 0x796089835f166a 0xd7401e86dd08dd 0x14ac245420186be)) (q (w 0x7946338201085e 0x23aa089c11306be 0x270439a859f080a 0x225c47188830a9a) (w 0x146420f846705ae 0xf4089888b1122 0xeb403a812a8227 0xd3445c41e580c2)))) (q (q (q (w 0x30043e7420187f6 0x1f3c56c847b136e 0x816089847b08e2 0x44c2388ad90b69) (w 0xa840af8c348473 0x12d426f88b91552 0xf40718bfb0b0e 0x29741a88d0c84fb)) (q (w 0x8e45028ba708f2 0x30a410280e304fa 0x323a102c113007a 0x300211cc6c308f6) (w 0x8e4629427d824a 0xb5e102811306be 0xd4c1af82391911 0x44c16b8891040a))) (q (q (w 0x8162598113807a 0x8e603d89a50255 0x8e43ca8c4d0b69 0x16c2388c29136e) (w 0x38a11cc1131162 0xaa16bc03d0b0a 0x44c6388b2116b6 0x1f41db8a5c8057)) (q (w 0x241c0098c9087a7 0x3a1fbcacd0022 0x134a1fccc7116b6 0x32ec616446d91e2) (w 0x2b34483842d0036 0x2c845ad802b0026 0x44c01e89a518e2 0x30fa015c47b08f2)))))))) (q (q (q (q (q (q (w 0x31322a0c07b1602 0x1334442459f8972 0x149428385e48b6b 0x167c1fb45079106) (w 0xf401583d30a82 0xae089823908f6 0x78e4d28c7103c5 0x29821fbc0431769)) (q (w 0xdec5434541816e 0x160c115459f8822 0x78c1fb85410b3e 0x5c05b843708a2) (w 0x11ec5ce8ce70056 0xf411c8bbd08f2 0x2fb466e402b8226 0x8e663883d283c7))) (q (q (w 0x3121fcc9a507f1 0x31623d83610976 0x1e322cfc35d187d 0x2405981731a66) (w 0x2ce05b847b06c2 0x15ca2cfc59f0225 0xf46268acd133e 0xd7c062823906a6)) (q (w 0xac2cf811306ba 0x11ec46e80b2818b 0x29342a440b3802a 0x44c05982d68473) (w 0xb5e015835f018a 0x32342c1822b1779 0x1504023422b801e 0x29421580d9068e)))) (q (q (q (w 0x4940f184710196 0x8e416b822b00fa 0x2dc05983f90006 0xac1af8205018a) (w 0x9d465a402b8226 0xacc02281b48167 0xc840dd82a0818b 0x36627481cc8197)) (q (w 0x2c52089c40d144d 0x80423b41258422 0x7360dc8bc08377 0x2fda0f1c4510ff5) (w 0x63c25e42059702 0x1e5435882a106a2 0x8142bb857f0afa 0x11bc0158ae3004e))) (q (q (w 0x2e02102c8c308e2 0x8ae2378205074e 0x2f043be82930ea1 0x306c01384b712c6) (w 0x11c4461846f09b6 0x62c14742398d86 0x8e45028c870b56 0x136c03e822b0d86)) (q (w 0x3642378471040a 0xaa102c03d0056 0x8e65de822b84ee 0xd240234275840a) (w 0x44c0d08393085a 0x29740958d1f0402 0x10346738479177a 0xb0a089c47d19e6))))) (q (q (q (q (w 0x2dc5e081cd0526 0xc8c5048113140a 0x11f40158cf90c1a 0x2984023411388f2) (w 0x8061c78393085a 0x16b410081e316e5 0x15f450483230c16 0x36408985770afe)) (q (w 0x2ef423e803d0056 0x9d4673820508f2 0x31b42068a088227 0xac67c860d0b76) (w 0x142462e871a8403 0x15dc1d3857d097a 0x8ac1fb822f0402 0x11e4089835d085e))) (q (q (w 0x364102847d177a 0x33e2089c03d0056 0x80601581130ae2 0x804458879508e1) (w 0x1d3449486c50226 0x2b343d482a90b9a 0x230c4d48011007a 0xac50582011162)) (q (w 0xedc61d42058226 0x8e4102422b881a 0xa9c0f8865c8473 0x1d8c4a585cd0546) (w 0x241c01c8b451272 0x12ec10087a9159a 0x2ef423e87b10456 0x15c401e80d9040a)))) (q (q (q (w 0xf611c802b0226 0x2dc05281610c19 0x12e401e80750f5a 0xac08985710976) (w 0xf627781b68057 0x16fc366826d0d0d 0x22fc48c8a250b42 0x146403889db0a9a)) (q (w 0x255442d885d10b2 0x1d4c46887390e9a 0x29fc04040d98b92 0x31e01980c68227) (w 0x18920dbc9210cb9 0xb9c19841f185ce 0x8063c380930c4a 0x64c21942059682))) (q (q (w 0x8e65068c208457 0x235213ac58519f1 0xc7430642778afe 0xb0c12d8b6c8587) (w 0x32f415042c3863a 0x22cc19082d78532 0x1ec03f8cf9140a 0x22aa1a3cbdd087a)) (q (w 0xd1a102c93d040a 0x28c150434784ea 0xc7460140a385ae 0xfe62bf860c874f) (w 0xe9a219c57f19f1 0xe9e18e83f90586 0x22fc0d383210145 0x219c2e4875311a2)))))) (q (q (q (q (q (w 0x1fc434886b17ba 0x113a051c34700f6 0x12d455483f986e6 0x150605183a700fe) (w 0xe6c2a58a7d0e99 0x33e44598b0514ba 0x1ec1d380a30642 0x2ffc543454980fe)) (q (w 0x13341b1844f01aa 0x15ce67c854b0642 0x1d4c2a488d110fe 0x136c50685410b92) (w 0x33e44598b0514ba 0x1ec1d380a30642 0x15cc440454980fe 0x15242e4875311a2))) (q (q (w 0x2c1452e8a0d09b6 0x150467c83211166 0xe9c03d807f0146 0xe9e2858ade8147) (w 0x1fc55480cb00ed 0x9d421980a28a83 0xe4c5ff80468147 0x136c1a6844f01aa)) (q (w 0x2c1452e8541141a 0x16142c488b30006 0x1ec03f8cf90642 0xb0c13b834710da) (w 0x15fc30e40a38146 0x28c190860b0c1a 0x24fa051c02b0226 0x161c15f4113824e)))) (q (q (q (w 0x278450341138226 0x2e0418d811284eb 0x15443bf41138146 0xcc51687c884ef) (w 0x2e442d042c3806e 0x22aa1a3c5190efe 0xd1c312855307e6 0x1d4c39c891b1682)) (q (w 0x146426489f50f0e 0x1c44f0874d12aa 0xd1e2e687570c6e 0xc141a6cb430e4d) (w 0x9bc112819506ae 0x1c455682d70fa6 0x248435586f70db2 0x2d14209893d15f2))) (q (q (w 0x3c50a80130022 0x1d4c3968c070b1a 0x1d2c4a8874d1236 0x136e2e687570c6e) (w 0x2114425849d068d 0x79a1a3c8430f82 0xab403780f50d26 0x258c0dc8349192e)) (q (w 0x2d0c2a9821681eb 0x9bc4868a2b066e 0x64c4f080f51062 0x1f1442d851900e2) (w 0x18dc3a987390f1e 0x30520f3c5cd0eae 0x164c03c42178372 0x332c07a8b23033e))))) (q (q (q (q (w 0x259c54b802b12c6 0x22944f08c8a81eb 0x1d2c0388aad13ea 0x2d0449e878712aa) (w 0x1d3448d87570c6e 0x6541a645418b9a 0x27d41ab826f044a 0x1e4c61b883300e2)) (q (w 0x25543a587530a82 0x1d5c31b87870e9a 0xa221a6c2c30b9a 0x191c157863f0456) (w 0x1f4c17282e7104a 0x309410184131682 0x20e43cf886904de 0xd1c0f380f5069a))) (q (q (w 0x161c30683050f0e 0x246c0898a970146 0x18dc3a989370e9a 0x8ae01585cd0eae) (w 0x212c28c8c0d1a21 0xcfc20289b4868f 0xc1c5b3877f1556 0x1f1442d81e7155a)) (q (w 0x1ce43a6871d0fea 0x22920f3c5cd0ea6 0x1d3438e88e70592 0x2e243e4434d8b9a) (w 0x20ca2a0c0370066 0x1ce4606834d18b2 0x1734306854b0ea6 0x5b459f8058869b)))) (q (q (q (w 0x332448685290f6a 0x1e7c4348c0d1072 0x1d3448d8307069a 0x1d5c31b87530e72) (w 0xc8c306854b029a 0x17343a589510a82 0x2d340fc8ac680b3 0x1dfc5b388e7080a)) (q (w 0x5343a6871d155a 0x1e1c3a589510a82 0xd362e687570c6e 0x20940f5c0d103d5) (w 0xd3460688390406 0x152c1a381e700b2 0x136c0a683230c1a 0x17343a987390456))) (w 0x44c54b80a308ce 0x598056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,128108541468858),(3,15089733908562725355524),(4,16980213949),(5,118210252177567),(6,7220805236920506040623262741954566),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,1080970574069645424),(14,188186834760201105790816354310),(19,117658147291287),(20,2194800032385321308686015562851482927395126465505192361988),(21,17114554581),(22,1121499672852316308),(23,106663500726279),(28,927837191622869129),(29,118210520432786),(30,1071983718196175017),(31,109414427410578),(32,17716936713),(33,15906611389),(35,11275534473),(43,15089778950057228369924),(44,5172640917321738190149482827358264),(45,129207382008003),(46,1720444884228071483),(50,13691617436),(54,14942214005766452543494),(55,954864287079399575),(56,66528037658660),(57,202317723697231),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,136904634491092),(65,14430027923),(70,210015244574767),(71,66526292648004),(72,1657393389933281325),(73,2292105426830165765949484571869188),(75,1252047977422446613),(78,10404224894390134603803),(81,17114554543),(87,1243008891927830546),(89,8892402604704668139689),(95,954848893111279762),(98,1085495065290547353),(99,23575750718061234689818640),(100,1252047977422446610),(101,140199477928086),(103,968380583385440407),(107,128654538793125),(108,72544183289048717201170516),(111,963857191877664914),(113,1148556460089540846),(114,140754468692181),(115,16711852201),(117,1144052860529279191),(119,153941828894725),(122,77078356093385831259422889),(125,9187523510828929810600),(127,1139530016427901081),(128,106664977252498),(129,129758010237125),(131,7969822187946138304648),(132,11806195463340117188633),(136,8486488679886760657016),(137,1148557008704331963),(146,77077654923438651918876834),(155,1085496715363328169),(157,15827576648814569930772),(161,972894628306198681),(172,25692736024507482068238342),(173,66497967581803813602001044),(178,117269973957713831009583108),(180,10330559518033947336712),(181,25233924137),(184,1080992568865448047),(185,10805821592),(186,10805805208),(194,15975105570906134839331),(205,1315075283132653602),(210,94569275629730),(215,1324083581899038754),(216,732949363068074816991870132232),(218,8892375579808369025160),(219,7600842275973567266856),(221,128657558921370),(224,1035923583082487970),(227,9372026955617991974970),(228,94569275646117),(230,1148545463832141993),(236,1711563583819587691),(237,8388976681),(240,128105722486932),(241,14430150815),(242,66196252703304158041825426),(245,12751986841),(247,9187523493234126168230),(248,118779765956988535008526340),(255,103364026114156),(256,4382532011717853905141649793682105619584172036),(257,544997681479884825),(258,254447436319420734164559894807400688935990541752074246),(260,9408767322481753350302),(263,120960977592525),(266,572025879535648827),(267,140203236384937),(270,9335110967619680190651),(274,1914088669464338473),(279,11879686292),(280,1058450378587398298),(284,8855482107055991996552),(286,968380583385489559),(287,1914091971288031279),(290,1342104577746755623),(296,126941269622481847776002086),(298,77380144848956864553386152),(300,103366643802266),(309,1148554810352263352),(312,1058466322647072955),(313,11476992165),(314,11806461202106813972525),(315,544997684500103247),(316,97318457409704),(317,72544109294885952004866184),(318,127008291152027),(321,140204444623035),(323,111230473644515311555035244),(341,8670965130571285889173),(351,1148531167227920542),(353,117655865040903),(363,963874785003290770),(364,77682819021207543148404883),(367,995399983804268701),(374,14020399296612423319677),(379,207273646833789),(382,7158174459200237707385),(393,1711494314721255526),(394,14905536699748875354142),(403,69827377897575),(407,4612172455021604470804),(417,181425458995269),(418,311984466277949301900057903110),(420,11342741652),(426,11216124833512066236456),(429,1459212463857246274),(432,139104060408012),(435,2089303612203088261587729672962052),(436,1468220762757849154),(443,1040449724778561682),(445,1035945575865442498),(447,208922914275453),(448,14430118038),(451,136903896236219),(452,139102516715709),(453,9372081028500267327595),(456,193521361985568),(465,1153060608600137915),(467,1157564208361857243),(474,932356736383549611),(481,1139531116745236676),(482,1765455588378394630),(484,1441211807900737568),(489,1058466322848366738),(490,8855482109255216578696),(507,130306960367764),(508,15503909014),(516,1513271052884099148),(520,131955422773452),(526,1441211808303480877),(537,17114734767),(543,229260523446379),(544,66526158405709),(545,8154442768665032343698),(546,15503909077),(549,131956228104398),(553,1121517267924459716),(554,120960709206169),(557,16711868569),(566,209463877877798),(579,138553297944788),(581,112162736734356),(596,128655343722617),(597,102816686645417),(612,23891640325),(619,27985281092),(620,1121524415823413395),(622,3449189),(625,1076487318964330655),(633,140754200436905),(638,102266259726501),(643,74961886881396846928707654),(644,120410080755863),(648,968375086297145497),(649,1058466321573306515),(661,11073953900),(666,11544101029),(671,1022656043621925392297821782020),(672,188030850342919),(673,792354169325653168489388015672),(689,484583194241461855984582593814504256094212),(695,3449113),(698,120410080534675),(709,112161730027669),(710,113261375971486),(712,1144046262788341919),(713,120960977133715),(715,1720571878760570927),(716,1873634342707486823),(724,140204713058539),(725,851282594758877330),(730,13209003790334295916614),(731,104466155413652),(732,16712081624),(734,103366442459305),(735,195720317820963),(736,1711506412302450790),(738,28253503538),(747,17114710079),(748,195729781391468),(749,140204444623064),(758,1769938845497073698),(759,9298240005711432482852),(779,1076489518256242847),(783,14351864145614343290884),(784,14351918195407746891782),(785,14499438098204019703812),(786,14499483139698522718212),(787,14647012050793696116740),(788,210564866203708),(789,14794631044877875544068),(790,15089787958356128956422),(791,118210789105823),(792,8120729636),(793,24764194924),(794,1058466322043101370),(795,3547457),(796,1053962723153895571),(797,1747458233507364940),(799,3252489),(800,954864287280816280),(801,1612358492768493606),(802,66524614721561),(803,14610163604140780027908),(804,14794640053176776130566),(805,14942204997467551956996),(806,15495535255487798001684),(807,17181958303),(808,1582216129875072045039775274549252),(809,572017632728367166),(810,15237235807957752774691),(811,1787960941326123026),(812,9150639029325103300719),(814,927837192025522216),(815,3252501),(817,11007107220),(818,3252503),(820,66526158405699),(821,9408893440313749946527),(822,208915598811196),(823,17181909161),(824,14351972229807048187922),(825,3219739),(827,117659019501608),(828,136905372401817),(829,3416379),(830,3416411),(832,792373507637275007030577659936),(833,3252517),(834,633902377990606257510164390074),(837,3252519),(840,3449129),(841,131954080358574),(842,3219755),(845,27985068082),(846,3219787),(849,25300672537),(850,3318091),(851,106663500726277),(852,3383611),(855,307032101584110996091390001156),(857,113262516822174),(858,1139528917520294041),(859,8486222905927503511576),(861,8389533764),(864,38387342839901100647579680),(865,8634062631925674623125),(868,1148557009845362808),(869,3252549),(871,3187015),(873,572023680311025726),(875,3187019),(884,14832402589),(885,3449173),(887,16712007833),(888,1053944575775555645),(889,102816686661801),(890,56630687973383),(891,1053948976305422442),(892,104465954054307),(893,1144051209248342203),(897,3514721),(898,1116999371088609400),(899,96722920961181204741783612),(900,7822248241954135670930),(901,1761433),(902,139103053717676),(903,75264118629071317734998166),(904,2924865),(905,14094924862144289554535),(907,197370860912702),(908,1076488965346123938),(910,3416427),(912,3481963),(914,1148520721666089123),(916,2515296122368746694291070814126084),(918,954876382378442836),(924,3481969),(925,111230547431491606527459436),(928,27716632626),(929,9372085536505726730428),(930,195720317870121),(931,1441184869328953369),(932,136904701550776),(935,1153060608599883932),(936,101166345371796),(940,4612194985665668546608),(941,118761551593629),(943,140204713124078),(944,9298140916629932441796),(949,117110606168217),(950,8855491114250145751124),(954,954852741670437013),(955,12617973923),(956,8120844338),(957,120960776315037),(959,544997684701651024),(960,131957099831405),(961,1697919189107138598),(962,1139541013624758459),(963,175926021652497),(964,195721459228740),(966,139104127639708),(968,13355951675504417628234),(972,896345364087651972125243048010),(974,139103053766828),(976,1144042956669296749),(978,139104396091548),(984,132507057873052),(985,139104060407995),(986,279798931323641768027426439172),(987,139652608213118),(989,14631485567),(991,17047437526),(993,117661971996756),(995,119861130461268),(997,117660227166266),(1001,186922681647181),(1003,195720250761257),(1005,140204713058523),(1007,17181909145),(1009,140754200355029),(1011,1144046255203557417),(1013,117109331099801),(1015,8486457138193741676696),(1017,14429765785),(1019,140200283406502),(1023,1144042955796766823),(1025,1035941175671111782),(1029,178126521458757),(1031,1765450090820255760),(1033,569483248557709473859642834972),(1035,8633932013241286017178),(1103,963874785003266200),(1104,118761685827737),(1105,196825936879654),(1106,544983389372350514),(1108,8389599345),(1109,14462598659850004201478),(1110,1582191371073917402547305542893572),(1111,15503917271),(1112,129207382008015),(1114,277323052425806752179342671878),(1115,3137657),(1116,1053962723153952922),(1117,1541626551262151142884897198227460),(1118,131957302050973),(1119,1612350796187099174),(1120,1040449722631045270),(1121,14765695129),(1122,229253879316500),(1123,1715904446598553625),(1124,66527701794872),(1125,120960977428627),(1126,140203705983135),(1127,1531327239747706931),(1128,3481959),(1129,3088741),(1131,140204713058511),(1132,140754468577483),(1133,1711506412973899878),(1135,954866486102687890),(1136,136903627571369),(1138,1630371791967707210),(1139,1630365194897940522),(1140,1148549312122773662),(1142,136903896236195),(1143,579425761932283005505442889886),(1145,16711467158),(1146,8633932013240480686234),(1147,186923084324869),(1148,3252551),(1149,127006345027734),(1150,196819494297679),(1151,1148550411634393254),(1152,27649843256),(1153,544996034964029478),(1154,3088681),(1155,1135020367473262716),(1156,66525017341988),(1157,8120631301),(1159,3088743),(1160,579387977797812130688010534940),(1161,3383679),(1162,1058466322043068575),(1163,4686017992406457630776),(1165,3416405),(1166,2924885),(1167,9445881522198775709820),(1168,11342758038),(1169,27918278712),(1170,129207314702490),(1171,562984042308763680),(1172,3416445),(1173,563016481123041336),(1174,68727597400120),(1175,127008023011478),(1176,1153061708514517182),(1177,12961514543364230834515504117107965956),(1178,129207314800794),(1179,3481897),(1180,25502392379),(1181,16711663766),(1182,186922815889413),(1183,139100973129882),(1184,195721459277860),(1185,210015244378174),(1186,16711876777),(1187,117660227461178),(1188,3088705),(1189,3449209),(1190,136903627808937),(1191,3514649),(1192,3383639),(1193,140754603040943),(1194,3416421),(1195,18858582072),(1196,17181909208),(1197,196825936937063),(1198,2891897),(1199,17181909207),(1200,127006345199785),(1201,15503532182),(1202,69827109437502),(1203,140754603008207),(1204,140200350539930),(1205,1612358493171146790),(1206,1612358493171146822),(1207,140201558532283),(1208,140754603040975),(1209,140204444623083),(1210,2916357),(1211,1144019321196175518),(1212,970579147049783329211019296774),(1213,544992184458739750),(1214,16711647396),(1215,16712007896),(1216,14429634631),(1217,544982288719872020),(1218,25502392433),(1219,9298217479471321538719),(1220,752167665607172152),(1221,572025879535648830),(1222,186931338715141),(1223,981901272838471763),(1224,66526158405700),(1225,128651249950725),(1226,127005942374550),(1227,10182985580287610781717),(1228,3407993),(1229,1148557009375559868),(1230,9298240003514221715480),(1231,2924665),(1232,127008022667414),(1233,76472638732914563931914398),(1235,8560329682882036834440),(1236,927837191354384408),(1237,14228742341),(1238,118477608298068373015756806),(1239,3121273),(1240,8389599340),(1244,207263646760980),(1245,209462670016532),(1246,3023211),(1247,25502392427),(1248,27985420395),(1249,9298240003518382465110),(1250,873803341943267476),(1251,138553163677893),(1252,14315015698961427202052),(1253,186923084324932),(1254,1261038683667218452),(1255,106663500767381),(1256,196828621758567),(1258,25233924121),(1259,579420017652666564848669851707),(1260,896368328881499156793367478314),(1261,195720653922372),(1262,1441182670104338464),(1263,1765472632016846924),(1264,1441185969377484837),(1265,1058450378654703779),(1266,11141300287),(1267,277323052425806751079696826372),(1268,12349374525),(1269,986391685037899923),(1270,17114316911),(1271,140203505017022),(1272,9372081028507381481530),(1273,208915598762044),(1274,195720251088973),(1275,12348334101),(1276,1612358492768493638),(1277,1139547611097522360),(1278,10330361346455935025160),(1279,9372081028507381694548),(1280,1634868794525319216),(1281,120960574455877),(1282,15705358483),(1283,8121057316),(1286,16107839691),(1287,11806488197316097802265),(1288,1135039062191276241),(1290,113261375897751),(1291,102265051635863),(1292,66527701696548),(1293,186922815889476),(1294,186922815889428),(1295,140754200363177),(1296,855787295844130979),(1297,1053958868621434964),(1298,1657386792662171689),(1300,1657386792661942313),(1301,1657386792527724585),(1302,544983389372465174),(1303,1067481766225600674),(1304,1878102208072556626),(1305,1080966173539803194),(1306,127557309063304),(1307,1139539911093215405),(1308,17181909224),(1309,981901827359596693),(1310,196823789396038),(1311,544982289659396116),(1312,963886874597425235),(1313,3449191),(1314,136904768676024),(1315,1612350795918204963),(1316,7969822195093433688212),(1317,186922681393172),(1319,138553297895597),(1320,1612350796187099206),(1321,27985420401),(1322,195721459228708),(1323,16711663639),(1324,1144052860529082552),(1325,130306826412234),(1326,986399381552087186),(1327,68727597793336),(1329,918837139931873428),(1330,136901748449449),(1331,68727597834296),(1332,27985420396),(1333,68726725165106),(1334,1441214007192395801),(1335,136904701362345),(1336,16711999641),(1337,9298240005711365873700),(1338,208915598811243),(1339,23622975513),(1340,118210252177561),(1341,792358398130862429334059581496),(1344,66527836299334),(1345,14610172612439680614406),(1346,210015244632123),(1347,614090803521164625594140655768),(1348,856739739813442738857416294421),(1349,136904701313177),(1350,8389599291),(1351,210019539738734),(1352,140754200355032),(1353,3023169),(1354,14430150809),(1355,140204713058535),(1356,120960977461407),(1357,14497276111),(1358,1076480721894891706),(1359,13577312604388932247593),(1360,16712007895),(1361,14351949740946371952644),(1362,1720444883825049647),(1363,1139547609620979860),(1364,8634062628077182599319),(1365,202317723713613),(1366,544997684500004920),(1367,140203236221103),(1368,1441185969646010399),(1369,231452902449202),(1370,462798143642073377909074563627525817286660),(1371,1058466322848374946),(1372,1333096278779002897),(1373,140754468823259),(1374,15503909017),(1375,1144031967324389459),(1376,14497275927),(1377,3791242392715865111832347824879312316426928132),(1378,14499523693536048365572),(1380,17114292335),(1381,1144027566728003710),(1382,1117005968963780728),(1383,12617883817),(1384,66801121355896757796634760),(1385,11806479191216354689049),(1386,140203236245679),(1387,572025876112670745),(1388,9408920470160737034395),(1389,74961924180252394809081976),(1390,8855482109255082344584),(1392,990910129816936596),(1393,120960709206212),(1394,1582191376212774491127563522457604),(1395,1612349146650714147),(1396,963886880972759098),(1397,1441185968840581145),(1398,75264118741675052985810981),(1399,96716353235677842633973797),(1400,231455587180580),(1401,1121528813870317752),(1402,963877533245440151),(1403,1720444884228071486),(1405,202317723713553),(1406,140754468823260),(1407,1058433333942468756),(1409,120960709206221),(1410,118210252030099),(1411,119860459299015),(1412,77077876482524270434738312),(1413,140203236384958),(1414,188188346729172904513915453444),(1415,24764194929),(1416,188180185631299740482142339076),(1417,16711663782),(1418,140200350539946),(1419,11806479187917081387033),(1420,16711999701),(1421,8744810636617775857818),(1422,104466155413658),(1423,207266465562683),(1426,130305819607204),(1427,138554371817629),(1428,117110606332057),(1429,136903493386393),(1430,25502392365),(1431,71939794188730202729169068),(1432,1724175665335251888982071854546948),(1433,1135043461243666541),(1434,13691756731),(1435,112162736898212),(1436,954870333856481429),(1437,208915598770235),(1438,14429659286),(1440,102770500975310554949681181),(1441,1441185969377509405),(1443,1035929080640585878),(1444,8389599292),(1445,12684599417),(1446,1486237360290619461),(1447,25502392397),(1448,9335119983615162040478),(1449,117572721930475793989894150),(1450,1630372891680661546),(1451,544968544220545055),(1452,8633923006041897058458),(1454,196819964190799),(1455,1058450378587496602),(1456,9482775010346799063275),(1458,186923084324884),(1459,1630365194897940554),(1460,136900473307283),(1461,139100771614868),(1462,139100973129898),(1463,1441255788768591897),(1464,1585451794304696352),(1465,126458200178887),(1466,968387181260554386),(1467,1441184869865873447),(1469,202868284858475),(1470,140204444623017),(1471,1035932928931324066),(1472,17114710203),(1473,77077876491556760940167342),(1474,131954214576300),(1475,140203504820414),(1477,140204713058494),(1478,12348547095),(1479,140754603065531),(1481,9187518994584381718696),(1482,1720444883825385534),(1483,140202162307231),(1484,25502392349),(1485,17181958207),(1487,140200350539951),(1488,113262516879511),(1489,8855365003568129228912),(1490,986406529451737274),(1491,1080995317913796767),(1492,1657386792662171695),(1493,9187518994583777738920),(1494,130304477339796),(1495,1135028614817333420),(1496,1135028614817333413),(1497,68727597391928),(1499,140754468315284),(1500,136354945187960),(1501,118211795779737),(1502,121510733455532),(1503,8781695141206715383966),(1504,1148545463832141990),(1505,132506654990502),(1506,963862687354896441),(1507,563010433741979690),(1509,1711499814158442582),(1510,145655974592827369775372087065332959723524),(1511,139101912670395),(1512,65893504672012992762839186),(1513,1153060607660613797),(1514,140754468872412),(1515,103366442426531),(1516,1441214007326613529),(1517,1053959968133062742),(1519,140754468831445),(1520,140204444623061),(1521,1139539913039372460),(1522,1053925883809447993),(1523,34156213174231239150141472),(1524,544985588395606036),(1525,1144052860529279189),(1527,127005942423702),(1528,9335137989766059327641),(1529,1148549312122904727),(1530,140200082006182),(1532,1071983719336976550),(1534,15503384722),(1535,12752117929),(1538,2292112849937298661624139822972932),(1539,963883581633183830),(1540,8523364145386782736542),(1541,4612194985665668538409),(1542,15503704233),(1543,15503909015),(1544,140198873915539),(1545,130307832791211),(1547,990909029164458135),(1548,140201558565055),(1549,14430150863),(1550,140204713058517),(1551,127008023036050),(1553,981888635099136155),(1554,11806461204855593074729),(1555,435580206647270394557213524506863172894724),(1557,140754468872365),(1559,1612347497383321638),(1560,1612347497383321641),(1561,102815747006615),(1563,13135162773048992120900),(1564,9408974521053451444414),(1566,8634112146777865838632),(1568,116558635663509),(1569,139654084608112),(1570,126458199531622),(1571,139654889914492),(1572,136901815509156),(1573,14094348417884660523070),(1574,129205636685970),(1575,1080981572541087827),(1576,13135216819544397938756),(1578,208923316928637),(1579,138552223965370),(1580,1657386792662163497),(1581,139651869827258),(1582,140201558532259),(1583,1950120765219479577),(1584,4686036004056456814651),(1585,14094393462682865885246),(1586,1693493109143355513),(1587,138554573144173),(1588,1148531167496462499),(1589,128657222787178),(1590,1053962722549948575),(1591,136904970150118),(1593,9372081032906099441784),(1594,1139531665695416468),(1595,102265185853589),(1596,13135225826743652696132),(1597,72543150109230114912059504),(1598,792354168587783369254035193888),(1599,1053944575909773375),(1600,103365435662484),(1601,74962256307206961366515768),(1602,9298212981914779746415),(1609,1135009369202589759),(1610,129207046258839),(1611,12617851044),(1612,117660227461183),(1613,963857191877664917),(1614,139654621479032),(1615,207274049486973),(1616,106663500800151),(1617,927845989192417438),(1618,27985420365),(1619,1720444884228038715),(1620,69827377872955),(1621,9187433415193459392658),(1622,101166345396372),(1623,16711483540),(1624,4259929638372363518329334689455885696635027460),(1625,131953878605945),(1628,1711507508860797053),(1633,117661972291668),(1635,1612349146651091011),(1637,1157564207287984297),(1639,990912328437612690),(1643,112162871017627),(1644,25301065757),(1646,120410818838682),(1647,14094393464882962882622),(1648,15638126742),(1649,4685981960860928368719),(1650,106663500783767),(1652,14094267337698205089876),(1653,92369178271801),(1655,9298113878537547243672),(1656,109416273132223097295503434),(1658,17114710175),(1659,1837514832556367938),(1660,17114710191),(1661,1612358492499599401),(1662,7707630123939349222935918616297476),(1663,136904970125480),(1664,2883601),(1665,16979959977),(1666,128653061865505),(1667,8855473100950074122326),(1668,8855121769051915272252),(1669,8855274891438910292004),(1671,111228038350008171214241850),(1672,111230030679463161708249146),(1674,9408803361174645489750),(1675,873799494055248023),(1676,9298145405384340578458),(1677,140204713124072),(1678,8634031051746929598548),(1680,139648178307105),(1681,9372081028500267327591),(1682,118210789130402),(1683,231453036814356),(1684,1080994218401947820),(1685,8560118007651766681736),(1686,175925887434769),(1688,1144046255204180077),(1690,60154788164160925385088920266708992066),(1691,16711491737),(1693,136903023509662),(1694,140204713124009),(1695,129204160364709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2475635 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x303414d80d11031 0xa8c30685871946 0x258c07a8a1481a3 0xea420583e081eb) (w 0x242fa85f306a6 0x64c4aa828913b6 0x17244b380710e9a 0x79e15180f50cba)) (q (w 0xc8c0f380f51071 0x16415482a701a2 0xc8c07a40598146 0x24744fa40d1981a) (w 0xb143a340f58fa6 0x239c0f5882917b2 0x1cd439f871d0c6e 0xc8c306854b144a))) (q (q (w 0x8020f3c26f0a32 0x2b450e422b9686 0x8940d886250082 0x1af435f86eb0d22) (w 0x2a0c31f868b0456 0x127420980f51156 0x26f447341b184de 0x14642a981f9144a)) (q (w 0xa2c0588bb88457 0x242fa820e868f 0xa8c1528829068e 0x259c2eb822b0362) (w 0x79c56683e30b0e 0x132c05180d1107a 0x213c40687dd0f4e 0x21b4445802b10be)))) (q (q (q (w 0x31ea02cc11300b2 0x6c61918c5d1832 0x79e007858d05ad 0x141434e8b4d1321) (w 0x83e18382c91156 0x83c5a0893315d5 0x5340f588270932 0x6c4306854b03ce)) (q (w 0x22943d187d91012 0x246c07a886b054e 0x1d4c112874d0e3a 0x79e0b587570c6e) (w 0x187a107c2e50c89 0xc145a089c90cd2 0x18dc0f385870c1a 0xa0413f891b044a))) (q (q (w 0x1d343a9875701ea 0x20ec153816b114a 0x21344448c4f01a2 0x1f643d1886b1122) (w 0x44c02c885d1012 0x2a5c01580a308ce 0x9b428e85a080b3 0x44e3ed888081a3)) (q (w 0x237c0c682290421 0x24fc090812905ae 0x2e9c0f3c2f916da 0xac5c0822b8636) (w 0xb262ca80590146 0xd1e2c78cf51005 0x34d42a9849d1505 0xd5c00386270dbe))))) (q (q (q (q (w 0x1a6c4ed828104fe 0x104c3e888010f36 0xd3638e895510fe 0x1d3448d849d0409) (w 0x1d3226dc7570c6e 0x212423385c9069a 0xd1c1f1802b10b2 0x11921a3c5950146)) (q (w 0xfc1ea8101055e 0x317460c800f0072 0x16542c7860d0646 0xb1c61281ae869b) (w 0x1a2436f89d903f2 0xa0413f8623000e 0x1642ca80d887ab 0x2b941ea40d98056))) (q (q (w 0xf563a0828104fe 0xe3c18080f9017d 0x100c64b83491242 0x1dfc0c98d1106a6) (w 0x342c502851913b6 0x69c1ea85950056 0x22fc57d8cc706c6 0x104c001854d14a2)) (q (w 0x1c744aa874b0586 0x18dc3a988d10e72 0x1d3448d893d0eae 0x3e623383e30b92) (w 0xb5e30689d105ad 0x1146658b09199d 0xa8c1538be51072 0x152c2ac860709b6)))) (q (q (q (w 0x20142e483e30b2a 0x20e40538c8089b7 0x6ac6828a1d05ca 0x24c10283370662) (w 0x1d5c31b8b41093a 0x246c3e98805127a 0x8162e484130e9a 0x2f9441c804504f5)) (q (w 0x69c10282a3054e 0xb5c18284db099e 0x1f42ca8a050fa6 0x1d3448d82c30826) (w 0x212c2e4875311a2 0xd341f180d901f2 0xb2400183470146 0x301a06cc02b00b2))) (q (q (w 0xf5207cc58f19ea 0xd5c51285bf02b2 0x165461b851900e2 0x3443e487f90f26) (w 0x2d0c613420590d2 0x3e41f1820484f7 0x1ce44688637117e 0x1d2c3ab89550e3a)) (q (w 0x21142e4874d0ea6 0x21544348d0710ce 0x119c2ca82c901b2 0x36602c802b0146) (w 0x2e2c46b83230e59 0x2e2c2c740f990ba 0x2e0a102cb810636 0x6c605187db0362)))))) (q (q (q (q (q (w 0xac051831b03cd 0x36402c81b100fa 0x234450282d683cf 0x1f402c85c90ea6) (w 0x325c34981e88587 0x332c667819f0366 0x30c456142c9855a 0xa9c1128b41093a)) (q (w 0x18dc3a988d11236 0x1a6c13f82810eae 0xb5e2e4874d0826 0xb2430383fd14b9) (w 0x1f450282d71076 0x1e8c3ec880907c6 0x3e446b884d0006 0x79c16183050056))) (q (q (w 0x36408980a30362 0x3c37b40f980b2 0x235c1918c5d1832 0x3452089c8891716) (w 0x3e44358b8b11ae 0x36605180d90226 0x4445c086c90455 0x36401580a300b2)) (q (w 0x49c18f82dc80b3 0x49c00c88b881b3 0x15f415f80198cd6 0x2e0418d860b0c3a) (w 0x218207cc0590146 0x16407c802b0952 0x38c4b3891e8227 0x89441f41b18c3a)))) (q (q (q (w 0xd5c29f82171392 0x18dc3e98a1b1682 0x1d2c3ab827f1236 0x1734452874d0ea6) (w 0x1f843d588110826 0x12dc67241e790a2 0x20ac41f89630457 0x2232161c2a9054e)) (q (w 0x12d4161830503ce 0x15dc3068323120e 0x16407c81b10146 0x12dc3a841b18226) (w 0x3e425481b083cf 0x6c4254886e8363 0xf520d8c0f900b2 0x234431b84cf198e))) (q (q (w 0x1d4c3a587570e3a 0x17242a683e30e9a 0x204444980e30b1e 0x221420987e10f56) (w 0x256c1c742c3911a 0xd4c50d42d7910a 0x23440f5846505ae 0xc3a687531236)) (q (w 0x182c30685ad0a96 0x214416189070646 0x44c0d8886f01f2 0x119c05180590056) (w 0x27540f5882a8587 0x28c48383230586 0x158428242c380b2 0x1b7c4558b4d03f2))))) (q (q (q (q (w 0x12741ab80070c46 0x1f843d588111436 0x1c7434d828104fe 0x2214209874d1236) (w 0x214416183e3111a 0x44c0d8886f01f2 0x44e2e4846700b2 0x3e608980f905ed)) (q (w 0xc8c60c800f0201 0x3e607c85c88203 0xc6c089cc390c19 0x85c0f341b180b2) (w 0x85c1498bc2842f 0xc8c566858701c6 0x1d8c3758a1d014e 0x44c0d8884f1272))) (q (q (w 0x3e4436889710be 0x6c6051802b00b2 0x1c842a58b330a01 0x7cc4f987650c1a) (w 0xc7c06c82e305ca 0x222c0518acd024e 0x182c30e857d112e 0x6c40888b810636)) (q (w 0x16602c802b01f2 0xe8c03a82d90a25 0x145206cc1270462 0x11bc5f185f1040e) (w 0x49c23940f9876e 0x87415f879d0762 0x6c618d8b87146e 0x3e62c180f90c0d)))) (q (q (q (w 0x6c602c80a30361 0xc6c5c38987057d 0x16405181b103e7 0x245418f80d88363) (w 0x8e206cc0f9159a 0x3c10bca5d0072 0x18d462e832306f6 0xc2d4802b0c1a)) (q (w 0x185a10ec0a30966 0x28c25988030972 0xb0e11c8a5c8463 0xac0078011042d) (w 0x304462642178146 0x85c2a584cf034e 0xc11884b906f6 0x1d4c46881b1043a))) (q (q (w 0x1642d484b30b92 0x31dc27e828e842f 0x22c423b85150bea 0xedc303807d074e) (w 0x6c410b821d8b06 0x182a10bc0a300b2 0xbf2118c60d16c2 0x31741918907001e)) (q (w 0x85c0d882310c6a 0x2cba16bc0a300b2 0x11dc527811f0f62 0x160c01583d31162) (w 0x181c30e82d9876e 0x85c16b8583170e 0x44210bc1b100b2 0x1640d882170966))))))) (q (q (q (q (q (q (w 0x4c01d40598056 0x2dd2088c31f18d2 0x16405186390032 0x4444f1803a8033) (w 0x81c17d89eb0972 0x3c5ba411197c6 0x23ec58283768363 0x163c5f984e3089e)) (q (w 0x1640d8860d1716 0x6ec22742178146 0x44a16bc16102be 0x28c0d882d7042e) (w 0x24a42e0411380b2 0xa8c2e6874d1502 0x85c2a580190536 0xd8c16b860d0226))) (q (q (w 0x28c0d880dd089e 0x34c59e421780b2 0x143c2ba803a81a7 0xbf61b682f78976) (w 0x16430680a30362 0xee417b4347842e 0x4440d88347174a 0x85c02c860d0146)) (q (w 0x37417e844e8223 0x6c4191811085ef 0x2bfa088c0590146 0x123c0a3815f02c2) (w 0x57c23884770762 0x85c08882310056 0x44602c80a30362 0x6c61bc8083183d)))) (q (q (q (w 0x16da10bc11100b2 0x1e7424080d5017e 0xffc237844f0106 0xc6c5c082fd87fa) (w 0xd1e08880590056 0x2a1a1a6ca0514b9 0x113c04180d50592 0xd341fd83f51356)) (q (w 0xd1c00186850593 0x235c03e80a3042e 0x85e015811100b2 0x28c10b80f90439) (w 0xea44d140f98222 0x85e03e837911de 0x182c1a3c57d0c39 0x3e4088831b1702))) (q (q (w 0xdee454885c86ef 0xde447783a91749 0xfec1a6437980fa 0x38c16c837900fa) (w 0xa421a6ca9d0c1a 0x2c9c0efc5bb03be 0x11c63b85ab0256 0x151c0a381de8257)) (q (w 0x11c45278baf091e 0xfd41c980470256 0x20c06a82950752 0x271c1a6844f174a) (w 0xde4001802b00fa 0x183407c80e305b2 0xddc02c8111153a 0x44609388b881f3))))) (q (q (q (q (w 0x814095c4e3172d 0x36417e8b81159a 0x36618d8b810056 0x3e406c81f30031) (w 0x3641a380a300b2 0x28c18d8b810c16 0x2b6a00cc0f900b2 0x138c22788fb1822)) (q (w 0x18345c5858f01ba 0x1640518acd05ae 0xc16440d981f2 0x235c54e8607042e) (w 0x16405180d900fa 0x183206cc0190056 0x28c566832305ee 0x87406c80f900b2))) (q (q (w 0x36600c80a301b2 0x12c41df83e51169 0x293c08d816f00ca 0x34c23784771052) (w 0x2f1c47281f90736 0x53440687dd00b2 0x1c0c3b2872105d6 0x6442789390ece)) (q (w 0xac06c80f9112e 0x152c089858f0b2a 0x28c56682d70c1a 0x44e07c888b00b2) (w 0x23ba08dc05906de 0x46c5d283a900fa 0x53602c81130032 0x99441e819f03d1)))) (q (q (q (w 0x5bc5698335054a 0x1da438288290c6e 0x20c06a8295052e 0x534001893905d6) (w 0x46c2278ba50766 0x44c54e860d060a 0x225c00c884f00b2 0x162001c0f901b2)) (q (w 0x141c448408386e6 0x36444b80e30a96 0x15c4041836301f2 0x2b3400183230c1a) (w 0x2cba041c0f90146 0x47c527848f14b6 0xedc49a88b107a6 0x38e0158b870b06))) (q (q (w 0x20c22781610461 0x3e400c80e3159a 0x16406c80030146 0x23a40af81ba8007) (w 0x182c040875f0b02 0x6601580030c1e 0x4401c84eb0585 0xe1c0518039801e)) (q (w 0x2043078967152e 0x16600c802b0006 0x11dc506866f1755 0x1d7c2c08a9718da) (w 0x57c00c802b0102 0xc307860b00b2 0x161c47480388033 0x28c305860d0c26)))))) (q (q (q (q (q (w 0xc01583870102 0x3c0f283bc8073 0x16600788b914ba 0x2e4a041c1470059) (w 0x2efc0e689c71422 0x28c309860509d6 0x64001802b0102 0x4402c40198072)) (q (w 0x20405189670026 0x64001802b070e 0xe63748caa8033 0x22e202cc9d710c1) (w 0x1f404084b504fa 0x66001802b0032 0x287a051c1bd1625 0x12cc00c40d989da))) (q (q (w 0xe01580030102 0x4c00780110ded 0xae18d860a8033 0x38e39c84031455) (w 0x3e650a858d036d 0x2172089c0131745 0x153c5b3405980b2 0x2f411a80648237)) (q (w 0x3b20a6c28b166e 0x6de05386bd0ade 0x42a0ddc41510f9 0x2f415e84610286) (w 0x26c09c88ba8217 0x99c1838aea8287 0x67c0d981ec83bf 0x7a64e1887083cb)))) (q (q (q (w 0x7b620a841310c9 0xf7c24441f3884a 0x172448784d2840b 0x21bc248887a842f) (w 0x99e4fb8426843b 0x2413ec35f0875 0xa4659580bb0bea 0xa5e69b8a7119fd)) (q (w 0x2f7a161c4ed0bb9 0x71458842c98086 0x130c2d085bf0432 0x86619e8368838b) (w 0x1920b2c52702c9 0x7b44c742d78b7a 0x21ec28f887485b3 0xbf63d0889a85ef))) (q (q (w 0x7b616c81ed10a9 0x1c2216ccabf0006 0x21ea19ec751013e 0x1efa1a3c89b092a) (w 0x2bcc1c3834d88ae 0xa2a1bbc74904d6 0x29c1468cef1a32 0x27ec3a48377143a)) (q (w 0x12d45e18aa886f3 0x20cc0dc8bef0966 0x211440f8ad7054a 0x9ac623837710e2) (w 0x1bac1bc438f93f6 0x126c42989390ec6 0x9ac6238377071e 0x218a1bbca7113f6))))) (q (q (q (q (w 0x1d241bb83799986 0xba40f8437784d6 0x2bcc22b837683e3 0x9ae579826b069a) (w 0x9aa1bbc05f0919 0xfb41d2438f8562 0x2bc04d869a8727 0x4e41e5862b0cc2)) (q (w 0x17a42f284230446 0xe9e494891b082a 0xea63fe80031029 0xece1cf855f09fd) (w 0xb8412c850d1825 0xee659a848b0b16 0x10921decc0f12c5 0x234445143d3815a))) (q (q (w 0xf9615d826a87ab 0x3c24d803b180d 0x17f201dc0130022 0x70c07c43f58f1a) (w 0x4400782ec81f3 0x17243a689290026 0x26a2176cd3b159a 0x2d1c18282af0406)) (q (w 0x2854008858d0542 0x3e432e8d3b159a 0x44c5b7899a87fb 0x2b3432e82a707fa) (w 0x163415083051a76 0x28545a382af1352 0x18dc265801101f2 0x34ec566816b0eae)))) (q (q (q (w 0x1e921fec0f90cba 0x44c3088bd50dd2 0x130c00c8193153e 0x1ce41fe851716a2) (w 0x3e432e816b0ea6 0x44e4aa8d3b159a 0x44c48382bf05d9 0x34ec1538acc8227)) (q (w 0x1d3215fc0f90cba 0x2b3415f85cf0226 0xec56541139a76 0x163447f41138226) (w 0x3c01f81131006 0xec56580110026 0x163450a89e48077 0x2894515855304f6))) (q (q (w 0x1ce4353802f04de 0x6643ab86370ea6 0x173c3a689550986 0x146469d8acd057e) (w 0x12cc00c803b0036 0x4c00781131006 0x3e07c865d0022 0x2db2008c2ff0bf1)) (q (w 0x2874432401397a2 0xbe4009401990ae 0x4c69b82728027 0x2e459483870512) (w 0xbe415e828b0162 0x51c0c4802c8037 0x8b438680650072 0x17e42fd83df0886)))))))) (q (q (q (q (q (q (q (w 0x17c041402f85f2 0x2c6c0508bb68077 0x5401d874f00ca 0xbe42fc85fb07be) (w 0x20e23d86fa807f 0x17ec01f802f0006 0x2fc016402f85f2 0xe40c482290076)) (q (w 0x1c34114897c8073 0xbe404184430072 0xe6017860f0036 0xbe403182b10299) (w 0xf0a01fc0390f66 0x1dec3c640f988ba 0x15141ee84308227 0xbc3d986150226))) (q (q (w 0xfe01f803908ba 0xee2089c2350a69 0x44c655806100be 0xe43d982f90576) (w 0x14341704199807e 0xa2c05f8c41117a 0xe43d9803f0332 0xbc30a801b05f2)) (q (w 0x9bc15281d08073 0x2fe158828a807f 0x20c4654199816e 0x20e01c802f0c1e) (w 0xafe017860f0f7e 0x32ba176c60f0f7d 0xee601c80b7129a 0x18c02f848918e9)))) (q (q (q (w 0xe400a82f9005a 0x12243d9402d8106 0x21ca1e1c063045a 0x2d642598887092a) (w 0x310405a82e10786 0x6c17c83b9005a 0x20c00a802f0c1e 0xf0a15fc2bf0072)) (q (w 0xbe41708b5900be 0xac44708cfe8773 0xee426587bf0787 0xafc01680151882) (w 0xbc30780390106 0xbe401c81990036 0xb60b9814a8037 0x3a017cd1d10b9))) (q (q (w 0x182444c40398646 0x5ce15a88388297 0xc8419181cd001d 0x12ac38687b28333) (w 0x105453541cd855a 0xee61578a78857f 0xf7627c844b0731 0xff62bd8579001d)) (q (w 0x3a221c5e51135 0x1d603a807900ee 0x1c643a807110ed 0x69203bc54f1121) (w 0x32a44274079846a 0x180a225c8971132 0xb82188c5690622 0x232c03a4465841a))))) (q (q (q (q (w 0x25bc305405b80b6 0x22f42fc447392ce 0x71629481c4891f 0x2e1413081ef09c9) (w 0x1bc0b081a3064a 0x13dc4b18c0d0372 0x204037c26b14e2 0x238400d841f0f7e)) (q (w 0x39c43141ef8576 0x13ac07d41ef83de 0x24ea255c41f03de 0xcf462088b918b6) (w 0x12dc65784b50966 0x107c25582b10f7e 0xc5c5af44ab8036 0x138e2598cfe89b7))) (q (q (w 0x1cec42083e91455 0x18642ee43e98b2a 0x20b4107828a89cb 0x22645fe80cd013e) (w 0x258c606826b060a 0x2d403a409f855a 0x3360018488816b 0x83e05c82af0515)) (q (w 0x2b4213cc2790b75 0x193c00744fd8172 0x123a283c97112a6 0x8142fc448f8602) (w 0xb9c60242058bf6 0x20e2287c3070612 0x144e41d882f00ba 0x60634d818109a5)))) (q (q (q (w 0xdb428ec4591141 0x152628f88388a6b 0x1a9403684a70685 0xd0e1f681fd0d32) (w 0xb84050813d0025 0x952009c2f916d6 0x185403183d709e6 0x18542fb85f90012)) (q (w 0x1ba40c5803a84ab 0x6ee0dd88628077 0x954021803b0f49 0x10e05280748077) (w 0xee30a803b17a9 0xea052c49510ad 0x3174080403b89e2 0x9561cf8bcc8203))) (q (q (w 0xf5e2c18585001d 0x2a9a1f6c99d1059 0x20e07c80830d86 0x23b207cc4b700e9) (w 0x12d403a44f38106 0x13ce041808109e6 0x25da07cc4b501f1 0xc49d88f31532)) (q (w 0x13cc00186fb0b26 0x29c404044f38106 0x5bc413455f8106 0x138411c84768ae7) (w 0x3e46578b691882 0x11c041803b0102 0x136438440f98abe 0x3e226cc2b1096e)))))) (q (q (q (q (q (w 0x20e041808109d6 0xbfc04181a31891 0x287a041c4f30f3a 0xf9427680f98c32) (w 0x1386041800307cb 0xaec041800309c9 0x117452c44e589ee 0x157e05d810689e7)) (q (w 0x15d636384970c41 0x12162fd84850e9d 0xbec3c2870d0bed 0x124443b42fb890a) (w 0x29c43ef82910102 0x21aa2bcc89308c6 0x15e62bc857b88b6 0x17fc2f1846314b1))) (q (q (w 0x15ea231c579057a 0x225400188770922 0x11842f0446388c6 0x15ee05d86628af3) (w 0x2d1a2bec00310ed 0x310a2bfc29d031e 0x15f621e84910afa 0x259208fc11f00e9)) (q (w 0x17922c0c89b1a46 0x162e43788551376 0x209a2c6c16f1055 0xf1c4c8446388c6) (w 0x116422643c7882a 0xbc02c444d86de 0x37a017c8591086 0x540984059802a)))) (q (q (q (w 0x5600a812c81bf 0x1d200bc0170259 0x28403a4095812a 0x4a609480748143) (w 0x1d2058c0b100e9 0x48c03a40db81b6 0x45e08b80748247 0x1d208ec11d00e9)) (q (w 0x48c47a4075816e 0x4b60108142816f 0x162a037c0e700dd 0x178c2f7413183da) (w 0x15602a81c48287 0x10e20e2c60f0c11 0x12dc4e7458b80ea 0xe9c5b24593896a))) (q (q (w 0xc3430143a79236 0x3294658455b8ab6 0x16ae67f80828b3f 0x33fa2d6c457115d) (w 0x153442581c30996 0xce40a783448b6f 0x53e153826f184a 0xabc40d85d70405)) (q (w 0x53c17281930512 0x17fc0b587570c6e 0x2d0a1a2c7c10fe2 0x149c29486af0bae) (w 0x1e2c4c283451432 0x24a4153854b04de 0x1d5c31b814f0e9a 0x21342ff884f02d6))))) (q (q (q (q (w 0x15642db87c10fe2 0x206a1a2c84d0aae 0x4e415780c101da 0xca435782990542) (w 0x101413d814f060a 0x34442d28aab0a52 0x6ac39c894f0c6e 0x1d4c3aa8757034e)) (q (w 0x213c0b582a71206 0x1fc43e085e30c1e 0x9bc0e185ff0f16 0x25f4427414f909a) (w 0x252c4a0816b0326 0x1d6439b82e509ba 0x53c4288a331a1e 0x21340e1826f068a))) (q (q (w 0xfcc1218620829f 0x1af45cd833684f7 0x14a40d48b308653 0xd5c00e800d007e) (w 0x109421180ad0152 0x137437586910fa6 0x5bc152826f0652 0x19bc3ef882f1036)) (q (w 0x183c3c587f10f82 0x212420a803b109a 0x364218081108e 0x177c00ec4570f95) (w 0x20bc2db8d10807f 0x1d9439c801d128a 0x184c4268a3318aa 0x214442482b1007e)))) (q (q (q (w 0x360408847001a 0x3401fc49510a5 0x16aa006c081108e 0xfc423800d01ce) (w 0xfe42481c710a2 0xec0e3c2b109e5 0x2bf201fc03f001a 0x2562164c4850592)) (q (w 0x53c006832988ba 0x53e424882f007e 0xfc0a78be10019 0xfc073800c807f) (w 0xfe25d8074801b 0x1d202cc16100b1 0x320a7c4b7096a 0x18645484345871e))) (q (q (w 0xac400e85e0890b 0x14a600684eb003b 0x211c2d5c4b30105 0x251a294c00d0a52) (w 0xd14006848508ae 0xd1600188530a52 0x13ac1a2801d108d 0x159c5ae400d801a)) (q (w 0xd160d0828e803b 0x1216650815d002d 0x1216242815d0029 0x252c2e6849510f1) (w 0x147c41245298ec6 0x20fc152882a8acf 0x152415285668b6f 0x42c08345b78b6e))))))) (q (q (q (q (q (q (w 0x2cca083c0bb08c2 0x319c085c2a70cf2 0x15262a485b70546 0x319c2a4810b107d) (w 0x216a085c5b70546 0x147c43445498a3e 0x16f61a986308b6f 0x170628f852f1221)) (q (w 0x2022e7c4b501b5 0x42c49645d7871e 0x147c43f45dd8bc6 0xf41c185ba8bdf) (w 0x3c1fe8253036a 0x13a44b08bef02c2 0xfe201ec1b91786 0xbf20dac4b70b9e))) (q (q (w 0x124417b80030936 0x94e0da85b70bc6 0x17ba085c10b0b95 0x1054518438384a6) (w 0x13a61578b2887fb 0x936269824d0999 0x24b22e7cb990b81 0x12842e745ef85e2)) (q (w 0x1d34494852d093e 0x17243a58913011a 0xbc45a443838706 0x157e15c855e8b9f) (w 0x1a425883c913cd 0x1d5c2e087030c6e 0x5bc2e684930eaa 0x14b43c085950552)))) (q (q (q (w 0xc17b85cf1326 0x125c2f1838305fa 0xe0c17e800305ee 0x12442db46098bc6) (w 0x18242b384590c2b 0xe0c17e800305ee 0xdac1cb46178bc6 0x3c14d840d19ca)) (q (w 0x13d406281e503d6 0x159c3c082b9008a 0x18520f2c6170c12 0x404206839706de) (w 0x1143c084f5018a 0xbdc30485670572 0x178c1c182fd0006 0x3a080c1e50c2e))) (q (q (w 0x12320f2cc1b01a6 0x2eec12c83db0282 0x16dc17281e508aa 0xbdc24885dd06fe) (w 0x24a41c182fd0006 0x178c080810b0e9a 0x1a403585c083cb 0x15221b5c52d00ce)) (q (w 0x264c2b383a703ca 0xe0c17e800305ee 0x4042f1810b0e9a 0x40630485cf06d6) (w 0x1e0430984f11471 0x42e2f181011666 0x20417b84a50b6d 0x4045998253083e))))) (q (q (q (q (w 0x42e2f1810b05fa 0x42c22b85b90f01 0x42e2f181011666 0x42c2a4845d0b71) (w 0x178c0808b330f02 0x42e15b86788203 0x2e820f2c43f0b31 0x15644bc425384c2)) (q (w 0xbf609e848484c3 0x22321b5c4b90161 0x4a21c1c89316aa 0x11e423a843f8972) (w 0x152613884bb0762 0x1d0a2b3c4ef134d 0xc2ca85c705ca 0x268422683dc8b33))) (q (q (w 0x3fc15c80fd01ee 0x246c50e8c4110e2 0x8b43a680a705c2 0x17245db8bd3164a) (w 0x1e7423f861b0022 0x171c17288530b32 0xc20f83530b2a 0x3de05a80428023)) (q (w 0x1bfa07ec6191471 0x12ec02d40ff94a6 0xf76691888480b7 0x4a410382f505c1) (w 0x13ac4434599977a 0x22322dbc8950ffe 0x170644288930a9a 0x173e001849110e5)))) (q (q (q (w 0x9bc3a3845b1045 0x25f417285cf10ce 0x1da431b84f7106e 0x29540c984eb130a) (w 0x221c4c2876309ba 0x13ac2e081710a9a 0xcbc22d88688b9f 0x1d1c412857b10b6)) (q (w 0xb9427b883904de 0xac414680a712fa 0x137431b84c30326 0x173c4c287630ed2) (w 0xcbe63384eb0b82 0x73c1828a5701d1 0x29c17287470666 0x29540c9828d0512))) (q (q (w 0x13742b786370562 0x5bc15287630ed2 0x22242318c670bca 0x13ac2e084f71076) (w 0x1ffc443432f865e 0x41e15e810688c7 0xcbc2e7c54b0ebd 0x13ac0b8432f8b6e)) (q (w 0x99c26245b7865e 0x21d2133c9551236 0x20c24a88770a9e 0x17fc2db80fc8bbb) (w 0x16dc55045dd8bba 0x1856248886a8c13 0x225400188770c12 0x124443346178bba)))))) (q (q (q (q (q (w 0xc43986090c6b 0x18e630b85dd08c6 0x20e207fc0ff0c2d 0x1d1c434817311c2) (w 0x12c431b859b0922 0x21d437885e90ed2 0x118c00180ff1a0a 0x185c2a688250bba)) (q (w 0x185c564846281ff 0x1bbc07f41738bba 0x3fe31c81730b6e 0x3fc2db8d1b0b81) (w 0x3fe2ee861708c6 0x226a0b9c2b70af1 0x3fa231c0030106 0x12ac43146399632))) (q (q (w 0x226c0f78a710c72 0x303231cc5dd01fe 0x1d7c10e464f8332 0x17742a584630c72) (w 0x38c20046398c12 0x1d241bf82390eca 0xdc45e08c670526 0xc6c1908323001e)) (q (w 0x152c538804713da 0x185c2f180ff0b6e 0x178c2db80fd0c72 0x124441a40e38c72) (w 0x177407188410006 0x6660cc8a6e81c7 0x3e42db80ff01c6 0x16dc31c85e301c6)))) (q (q (q (w 0x2fc1728a6c81c7 0x4c43b480a70c6e 0x20cc15887490bca 0x146c5388199103e) (w 0x3fc30b85b70bc6 0x1774438800310d2 0x21ba07cc0e30c12 0x38c43880f90ebe)) (q (w 0x38e30485dd0a96 0x13742618aed0f7d 0x225428c8a250e6e 0x118a07cc2b11082) (w 0x3fe447889514ea 0x4c644a8a751135 0xdc60f78a710955 0x7bc44780e301f1))) (q (q (w 0x3fc098841f06e2 0x13742ec40f9911e 0x16845f3873705ca 0x38c152816f0a32) (w 0x1f9c44a8841111e 0x3fe41681ef1082 0x4c6230829112b1 0x226a07fc86301fe)) (q (w 0x3e444780ff137e 0x3fe248887081f3 0xaec47084e50f6d 0x146451288948523) (w 0x225407182911082 0x3e43b28739111e 0xc6418b800e81f3 0xa94078429185b6))))) (q (q (q (q (w 0x2bc43b1437182de 0xec67f80f886ff 0xac422b8a5908c7 0x139604087be8957) (w 0xac4255846309e6 0xe3c25980f888c7 0xdfc4c240f988c6 0x15a4186871686ff)) (q (w 0x13ac07e446399f6 0x18644af87bf0102 0x189c19f8a8881fb 0x12ae31586470cea) (w 0x44431847b0bf5 0x29ea008c2c105ca 0x1d5c00882b90c6e 0xc142e58aad1882))) (q (q (w 0x2db417082a301ca 0xfdc1168b370026 0x17ec1ef8065046a 0x225417c848f0bf2) (w 0x4630d889909f6 0x17e40c985170985 0x1d344aa82f916d6 0x218c51f80a70b96)) (q (w 0x4e1d182fb0376 0xa2c41680b90409 0x4c15182a905f2 0x223c1d182fb1132) (w 0x1d02008c61b0022 0x7e41284013958a 0x9a45bb83070aa6 0x2e63ab86371296)))) (q (q (q (w 0x29ec05c83e91359 0x188c17282a3055a 0x9fc140828f051a 0x1f9405384210ef2) (w 0x281c0c988150f5e 0x18dc3a987390a32 0x292a05cc3570eae 0x6ee2e4874d1236)) (q (w 0x20b40cd83090405 0x154c55e81f71156 0x2d3469a87990a06 0x226423388150fca) (w 0xd5c44788950a32 0x8d62028276845b 0x1c33f86df0459 0x1ebc3f280131546))) (q (q (w 0xfe2009c41906ae 0x140c443839b0a12 0x4c0bc817b117e 0x6ec3bc82d9046a) (w 0x1c744688c790172 0x1d343a9874b12aa 0x218c28c85c9140e 0x225455d80e5111e)) (q (w 0x44429861b1132 0x39613f87408027 0x4c43e84150ef1 0xfbc1b441799132) (w 0x12cc12688868377 0x124424981bb1156 0x1c31186d5092e 0x223c07281790502))))))))) (q (q (q (q (q (q (q (q (w 0x23441ab84250172 0x1d4c3a589911236 0x1f942e484150e9a 0x4c43e88150f5e) (w 0x226444a801110a6 0x8fc2ba880a8023 0x20543f288870f32 0x2e644788950a32)) (q (w 0x1c7405c84450f7d 0x172411a874d0ea6 0x218c44c889510fa 0xb244cf8c79111e) (w 0x186c44c801110c6 0x22a444d40118026 0x4644c8011112a 0xa3c15180a71305))) (q (q (w 0x1d2009c0090512 0x68c14680b98972 0x1fcc5bf8a7882f3 0x1f743d388ac845b) (w 0x7bc1f284e484a3 0x7be22e80f908ae 0x3e60f7894501f1 0x1794178852d0c95)) (q (w 0xfc41b441ef8bd2 0x6a657381a909a6 0x9de44d8c850b69 0xb942e589491a59) (w 0x241455c42fb851e 0x40452f43a38b96 0xbee15382fa87cb 0xa221f4c2e51a59)))) (q (q (q (w 0x3cc3f483e9055e 0x1d543ab894f0c6e 0x29c04280870b92 0x203217dc2a705f6) (w 0x168a1f4c2fb14e2 0x22404583f18a32 0x1cdc2b789fc880b 0x1fa40538085010e)) (q (w 0x38c20243e987d2 0x12403389110b2a 0x12c035804d00d2 0x10141c78808880b) (w 0x203425983e9080b 0x1ce420243e985f6 0xa8c1728d2d0d7e 0x20341f4828d051e))) (q (q (w 0x1fa21f4c4b305f6 0x10161518a8b054a 0xec40480e307e1 0x255439b8a551022) (w 0x22c55c868f0d22 0x12403389110112 0x12c035804d00d2 0x12cc1f48193080a)) (q (w 0x172420a89b887e3 0x64c15383a2880b 0xe8e1f8880d07d2 0x1fa21f4c35d0861) (w 0x29c07483f18cf2 0xac4479828d0182 0x2ae40ea8193034e 0x15bc0448085010e))))) (q (q (q (q (w 0xa42042c6bd0d22 0x61c0e0807f04ae 0xc143f8897d1626 0x34b43c382e505d6) (w 0x2161d181c3010a 0x21415182a507e1 0x149458785a6810b 0x21440480890116)) (q (w 0x69c5478b12810b 0x244c39b8a4312d6 0x20242aa8afb0e66 0x204c04288110076) (w 0x1ac024804d0746 0x12603380690096 0x2bec39e87031a01 0x214408803b1012))) (q (q (w 0x204402488150b9e 0xbec4064049810a 0xa9c55c81930092 0x5aa025c049101a) (w 0x12440689370ea6 0x257468040498096 0x1364ab80f08097 0x19e248849b0751)) (q (w 0x1fb2034c11d00c9 0x12c40680490576 0x19c47087f880d7 0x1fb4025880d00d6) (w 0xc432840498092 0x21e200fc049003e 0xa42025c8770076 0xebc032406780fa)))) (q (q (q (w 0x83410381230232 0x278c25c812280d7 0xa2a042c31f05ba 0x21e15689630b26) (w 0x2d1a044c11f0085 0x126c3f2408b867a 0x106c074c7cd0006 0xdc10b41198dea)) (q (w 0x261208ec7dd006a 0x184c3f087d908da 0x47e01a80370c1e 0x6c3b98a850f81) (w 0x15544b587e111a2 0x47c3f28035064e 0x27042a487d48247 0xc1424a87cd0102))) (q (q (w 0x1dcc5428603001a 0xdc26a871511a2 0xec3f084cb006a 0x11e45318bbc83ab) (w 0x20402d812900ea 0x83424a87cc841b 0x83626584bb0972 0x24a410689390f81)) (q (w 0xec3f087e50e2a 0x7542ae87d509a6 0xd401b81230fb2 0x1f7201bc11f0fca) (w 0xdc08e411f8b92 0x48e1598510806f 0xc4019816f0099 0x4644af87c88067)))))) (q (q (q (q (q (w 0x1f4201bc11d006e 0x3a2026c0370b5a 0x134074c7c90922 0x150208cc11f009b) (w 0x1f443a58951157a 0x46608c87c5006e 0x4763dc82a90065 0x46602687dd0232)) (q (w 0x3a2019c0330f71 0x1343ee811d01aa 0xde01b87d112c6 0x24dc0e981930af5) (w 0xd401885cb0ea6 0xa9c08c804d0fba 0x1343ee80370f7a 0xdc3de82a70066))) (q (q (w 0x2daa018c04d0fba 0x33c082403384e6 0x115c2ef40358162 0xa7402c8298806f) (w 0x16602489c8809b 0x191a074c0490c49 0x12402b41058092 0x466024864a80af)) (q (w 0x1b208ec0490c55 0x1922036c0310092 0x18b208fc0310092 0x18820e9c0310092) (w 0x2a0a0eac0490062 0x22aa106c0310092 0x187a10bc0310092 0xc431342fb8062)))) (q (q (q (w 0xe8e0188622863f 0x1ed2003c031000d 0xc455a43a98062 0xc42b143af8092) (w 0xc455143f18092 0x11b60188ac48863 0xd9a26ac0491619 0x12440743678092)) (q (w 0xf1601883c489cb 0xa602480310051 0x2d4a284c0490d5d 0x33f2288c0310092) (w 0x5622a0c0490062 0xc429f41598062 0xc402480928a7f 0x152602487288127))) (q (q (w 0x2b0a063c049018d 0x8022aac0310092 0x12458842018062 0xc40248b308ac7) (w 0xc4024812c8b47 0x5960248164825b 0x7c2287c0310a1d 0x12402a41f18092)) (q (w 0xc4024834280ab 0xe9e02483a68687 0x167e02480310b3d 0x9ee024803104f5) (w 0x956024803104a9 0x15d601880490ae9 0x986018804904c1 0xc601880490955))))) (q (q (q (q (w 0x7ba128c04904a1 0x75402c40498092 0x59c338805883df 0xc43c44ab82da) (w 0x169e4368c9d0922 0x68c1578ce5168d 0x15645d445b58342 0x1de03b888a8b6f)) (q (w 0x19a03ec07d0221 0x337403e820705ea 0x240c443407d824e 0x4042f241119132) (w 0x1f41a8847685eb 0x15743cf407d824e 0x1da2e7c7af0f36 0x2db4423407781c6))) (q (q (w 0x177622f843a8bb3 0x24c19b850f0671 0xcdc10d85088bbf 0xe619080388c13) (w 0x10d22bec57d10d5 0x227c4b4461780ea 0x67c1a4461f8636 0xdde03183768c43)) (q (w 0x1622c8c5910649 0x181420046238dae 0x36c5a346258072 0x16442c180388c4f) (w 0x7e40fb82548b23 0xdc404b80f28c57 0x6ba04bc16f054a 0xa2a1b8c20d0d16)))) (q (q (q (w 0x182a0a3c1470602 0x25cc4a986070b22 0xd344a245918056 0x181e27b864f069b) (w 0x28740c980a70691 0x149426e86eb0986 0x2cb417883a88c17 0x1d8c25885b70cda)) (q (w 0x127430587010e6e 0x21cc292816f0f2e 0xd345be88770c0e 0xd364a2845710ca) (w 0x1efa303c8e110c9 0x21ec21e860b9a7a 0xd3615d8607069a 0x1be06c860f00dd))) (q (q (w 0x3661a68d371041 0x36606c80e710ad 0x21ca1a6c38f0c31 0x1ae448985ad194e) (w 0x36441a830b17b2 0x342e3804b1042 0x1efc07c845b0036 0x79427188748097)) (q (w 0x79615880d910e6 0xac40f2826b01d5 0x1efc025887b01f2 0x5400b80b08097) (w 0xb840338c41027a 0x3ae145828904e6 0x13c402586131471 0x38c3198a24827b))))))) (q (q (q (q (q (q (w 0x21dc29280d9106a 0x231c2f341e5827a 0xa3425d836a84d7 0xaf44a0819303ca) (w 0x14942f2876309ba 0xf120f2c13d10ee 0x2bac17780e9049e 0x9ae152826b162e)) (q (w 0x101c13581e51041 0x1ce431b8a251456 0x1e5c2f287650ed2 0x36441a826f0a4a) (w 0x138a0f2c13d10ee 0x183c194426b81b2 0xca60f2887b0096 0xb943a387df1041))) (q (q (w 0x123c31b8329040a 0x38c28c85a10e7e 0x183c137826b10ea 0x4f443b81e510f6) (w 0x12e06c88350096 0x36602585c910f1 0x4f617783c91255 0x1eec42b8a951041)) (q (w 0x15d440541e5892a 0x2f2c437426b8f22 0xdae08c86a08653 0x11415c84fd0abd) (w 0xacc672829c891f 0x16441978c0a89fb 0x13ac27b88330a4a 0x12442be800d0bfe)))) (q (q (q (w 0x13c401580030096 0x178c27581e8865f 0xcbc27880f90936 0x3e4001804a865f) (w 0x21a42afc49b0922 0x16462af88328aeb 0x28e22d0c55f10cd 0x39c1c3432f865e)) (q (w 0x4a425a8b468c0f 0x10b4531462d804e 0x11c423b8cdd07a2 0x63c026462d8c5a) (w 0x5cc30385e10c5a 0x326a0b9c2b1070e 0x139c21b857f0216 0x174c2ea85af0206))) (q (q (w 0x186403e860702e6 0xe1c19785e30006 0x31143148b9480fb 0x20425984e08207) (w 0x178c1a6410b81ce 0xbac0818003065e 0x3e403e800d0616 0xe3c67f407d8006)) (q (w 0x1864085807d0aea 0x1f6001832f0bc6 0x1f43df84ed0331 0x24456483028207) (w 0xb3a048c5e30426 0x2e04306800d060a 0x152c0dd84d08217 0x5f42df817b0216))))) (q (q (q (q (w 0x514048819b000a 0x23e44be834905ca 0x1aa42db820d0d06 0x1d7426e8a430e72) (w 0x14941bf87630eca 0x21ac24b84930652 0xcbc3df86130bc6 0x16840e1807d0096)) (q (w 0x1f402584910206 0x25a417e893a8123 0xbac05f800d0636 0xdfc43540bf85ca) (w 0x184c04881930922 0x1f4025832f0f7e 0x40e09f84848123 0xcd2085c695042d))) (q (q (w 0x183418284af017e 0x18dc5128a2b0a96 0x17943b287690e72 0x184c2be826f0a4a) (w 0x1efc0488591065e 0xf44246407d80fa 0xc7410582df0a2a 0xc10e40918006)) (q (w 0x31ba0ccc95f02e7 0x116c415419b89d6 0x64c4be82e514da 0x1cfc26e86370986) (w 0x22346338a9f0e6e 0x221444984f7107e 0x6ee0cd84f109d6 0x2bba0c3c1870381)))) (q (q (q (w 0x130c182800d058e 0x69c58987f70e82 0x1c7431b88bf0a02 0x1ccc39f84dd1486) (w 0x319c54f87370e6a 0x106c0cd888d01c6 0x6642ea81bb10de 0x20fc001804b04de)) (q (w 0x2214278889309ee 0x8720ccc97f09d6 0x666001819908ae 0x75431d419b97d6) (w 0x16e40cd41bb87ce 0x2ce425e419b88ba 0x66c0cc80fc858f 0x664040834685bf))) (q (q (w 0x66616f838f0336 0x3f62f1841f01f9 0x3f607e841f0bad 0x3e407e84950095) (w 0x2fc67f814281fb 0x251415887ef0326 0x115c22d8003083e 0x3f422b85db01fa)) (q (w 0x2fe00180be8287 0xe20a1c14300f9 0x4ac007419b8362 0xb7e2c385890257) (w 0xb7e16f819b0c19 0x3f607e814300fa 0x12dc25a80b103cd 0x79e20e82748287)))))) (q (q (q (q (q (w 0x9aa13ac06d0d41 0x9341b8426b8766 0x26bc17a42fd89a6 0xc560368314863b) (w 0xcbe443800310e5 0x1d3448d84310845 0x12c43c84bf0b9a 0xd1e3cb822100b2)) (q (w 0xd365c588d70071 0x230a1b8c10305b5 0x167a1bfc45f091e 0x1b945b8438f803a) (w 0xbc4195845780ae 0x26c4292852d0bd2 0x1d544948703165a 0x21e43cb85c90e9a))) (q (q (w 0x14d40f6432b8096 0x12c2e5887888b7 0x12be1b78400891f 0x123a268c52d01d1) (w 0xed403444e18656 0x81c035800f0756 0x40c17140698416 0x2daa081c29100d7)) (q (w 0xa46157893f1882 0x21a1dac3e90c2d 0x14e403843e985f2 0xab464b814d0326) (w 0x53617c804b10f2 0x17443a9873918b1 0x205c0ae829b0546 0x152c0dc81bd106a)))) (q (q (q (w 0x21dc18d89ef10ea 0x2abc2c3800f0aee 0x139e02588791702 0x5744b482f90c39) (w 0x15dc00784e70542 0xc6c0158b810b0e 0x29b2273c04b155e 0x208451482030a1e)) (q (w 0x3c60681eb106a 0x152c2c385890072 0x1ce402588790f2e 0x7ae3ab86370ea6) (w 0xb9464b819300e1 0x5bc5ec8333106a 0x13b602588790b2a 0x2084157822b0539))) (q (q (w 0x7ac306830509da 0x139c42387570c6e 0x8ae24784b50966 0x208425a84b709f9) (w 0x8ac15382a9106a 0x21d2115c04b10f2 0x1d3449489f30966 0x21ec19582eb091e)) (q (w 0x211c1158877152e 0x12cc17b422b89ce 0x211c494887b1676 0x12c43c892309ce) (w 0x64c4f48c2489db 0x18340e883050526 0x1d5c0f589370c6e 0x21dc137848f0ea6))))) (q (q (q (q (w 0x12c43c84ed152e 0x20d40d384e7108e 0x20d4153822b0372 0x12c43c822b0372) (w 0x7ae308893083a3 0x752115c13f0029 0x2734410429382ae 0x732247c0a70176)) (q (w 0x21456c414d829a 0x5341398b6b1476 0x307417c8b1512d2 0x143c258414d83a2) (w 0x7360b7820314da 0x15ec05d82af1959 0x1e5c41a81cd1042 0x280a273c04b10f2))) (q (q (w 0x64c0d184c50e1a 0x162a276c57b0176 0x1c438683530972 0x64c0c581a3098a) (w 0xcca038c04b10f2 0xd24172848f171a 0x20840b780710512 0x211c27382ad09da)) (q (w 0x253c3818637029a 0x1d343aa875712aa 0x21f460e88770b96 0x362038c04b10f2) (w 0x20d441084ed11a6 0x21e403882a70552 0x297c43c40718096 0xbdc43d832b0096)))) (q (q (q (w 0x32020a6c0710976 0x5bc5b8418b8176 0x1b940c5882105ef 0x14b417282f100ae) (w 0x299c2f285e9165a 0x1d343aa89290e06 0x12c43c879709c2 0x123e038887b0656)) (q (w 0x1c0c53386a308ad 0x18dc0b7813d0eaa 0x1e5c17885cb0eae 0x21ec02588790656) (w 0x21ec4108b4900e2 0x1386025887900e2 0x1c443d832b1259 0x280a273c04b10f2))) (q (q (w 0x64c0d284c506ee 0x2ec27382e5051e 0x172c3a6895509c2 0x21ec195814d091e) (w 0x1c6025887900e2 0x2dc4020832d03ad 0x1040ca83468083 0x1d543818753126e)) (q (w 0x12c43c832b0b9a 0x15c37281050c7e 0xbbc3cb82f10a5a 0x1a6c0968a3e829b) (w 0x24a42f2852d0862 0xd41b68394825b 0x405781f308b2 0x13d40b1812d02ee)))))))) (q (q (q (q (q (q (w 0xd4c1ab8b71008a 0x1d54381891b10ee 0x1b94082865f00b2 0x1e5c178852d00ae) (w 0x53441a82b905de 0x17343a689290bca 0xcac025887914ce 0x265c214400181c2)) (q (w 0x41432f80010846 0x246c49485e50a5a 0x173417782f10e9a 0x21e442b87970656) (w 0x131a000c0e10096 0x198408e821f0446 0x108c2148419015e 0x286201ac91b12aa))) (q (q (w 0x12c43c821f0446 0x20d40d48872825b 0x2c40678c811342 0x64218817708b6) (w 0x246c3cb8425143a 0x17343a988d10e9a 0x33e42b804b10f2 0x10840a6c0e50a7d)) (q (w 0x41402c88f9019e 0xd41ab812d0a12 0x417280e10f2e 0x21e42e6874b0e9a) (w 0xd603888570096 0x34c223836f001d 0x211c00c8b9f08b2 0x246c17282e90272)))) (q (q (q (w 0x64c26240cf8e9a 0x17343a689550026 0xd6442b804b10f2 0x21f40678035077e) (w 0x21e42e6800110f6 0x4e03888570096 0x231201ac3570a7d 0x1724058874d08b6)) (q (w 0x325c640819f014e 0xb9400982a7106a 0x12c43c807110ae 0x99c07280348027) (w 0x69c451844e806b 0x7b4067c7f301aa 0xcd42ce8b7081a7 0x2bc183816d0962))) (q (q (w 0xe8c32d86e1042e 0x39401a849d11fa 0xbe4385884710ca 0x1a6c1ab88cf0136) (w 0x34c3e98423084a 0xcac43d81d110e6 0x38443e87970546 0x23443a6891b0026)) (q (w 0x1d54381874b0ea6 0x215c2e487570c6e 0xd6038804b10f2 0x4b60b381570665) (w 0x7545bb82431205 0xcc420e8b4100b2 0x69c4f6890283af 0x4b40eb83050532))))) (q (q (q (q (w 0x21e43e9879711fa 0x4b60e888730096 0x59c0b6824303dd 0xccc198841d07c6) (w 0x69c18280391206 0x4b443287f30772 0x1e5c0e882af10e6 0x21f402588790fa6)) (q (w 0x23443a6891b0026 0x17243ab86370ea6 0x1c4025887910ae 0xc141dc412d806a) (w 0x211c18d83b883af 0xccc20e84ab05a2 0x170c33d879703ae 0xd409681ed0832))) (q (q (w 0x17243a687570c6e 0x215c009804b10f2 0x266a009c87d00e2 0x149c43d88770012) (w 0xd628b83bf0a5a 0x1a6a009c87d0026 0x1d4c468874d01a6 0x1c402588790b92)) (q (w 0x292c43e81d110e6 0x64c33180a71236 0x4c2e4874d140e 0x12c43c807110ae) (w 0x34e38580188027 0x83c4b484850535 0x1ba2096c2af0636 0x18445ea82050a56)))) (q (q (q (w 0x21e20ebc04b10f2 0x74a0f9c04b140e 0x12b443986fd0b6e 0x104c039815507f2) (w 0x3b40608a3f03da 0x7cc0c9828f014e 0xaa443e81d710ee 0x253c3a9873902de)) (q (w 0x4c41089d50eaa 0x1c442b804b10f2 0x1a4257801882ab 0x278c09c83d7001e) (w 0x176416e80850416 0x143c18288470a12 0x100c2ce8339066e 0x21dc28c84b110ea))) (q (q (w 0x145c01a83c91336 0xaa443e879702aa 0x1c0c3a6891b02de 0x27543ab86370eaa) (w 0x12c43c80131042 0x135200cc5e300e2 0x69c07684d3015a 0xab414d82990182)) (q (w 0x21dc536826d106a 0xc140e888731716 0xce419983bf0482 0x1e5c00c82e50012) (w 0x23440b782a910fa 0x18dc3aa894f0ea6 0x4c41089d50eae 0x1c442b804b10f2)))))) (q (q (q (q (w 0x179401a84568033 0x21ec5cc813d14ce 0x5bc154887d0f2e 0x1d54381874d1252) (w 0x20844ea87570c6e 0x6402588790026 0x6606a844c8027 0x16201ac3b90072)) (q (w 0xb9c174827b0d46 0x1e5c0b78a0f066e 0x2a143ab86370616 0x12840f2874b1226) (w 0x21e4009841f0b9a 0x26044bd40698096 0x12c43c896310e6 0x1c63f981a701aa))) (q (q (w 0x1efc06a84cb0afd 0x2c2042c2af0bfe 0x21cc0de8751125e 0x1fcc03882af010a) (w 0x17fc3df882101aa 0xe4426b40718026 0xba413d805906b2 0x5bc507833705ce)) (q (w 0x215c185879700e2 0x1d5438184a10e9a 0x244c54287570c6e 0x4c03485cd0e96) (w 0xb5a034c04b10f2 0x21ca038c009041e 0x258c0d3836309a6 0x1efc06a87f3089e)))) (q (q (q (w 0x3642ff875311a2 0xa9c15488351042 0x4c025887900d2 0x600085e880d3) (w 0x3643a6891b01a5 0xbe414584e9014e 0x2161578069108e 0xdfc000c00110f5)) (q (w 0xcac2e6874d1252 0x12c43c808510f6 0x1d4425d8874810b 0x21ec00080bb03b2) (w 0x1d344948955055e 0x20d4025887902d6 0x13a40754001810a 0x1a4423800105f2))) (q (w 0x1022000c085055e 0xbcc02984b10b36 0x9ec10d86ad0dc2 0x1c0c31b83370666) (w 0x178c2e687550eae 0x5bc02588790552 0x10b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14630985818),(1,2089179),(3,1842008533760098308),(4,16980213949),(5,118210252177567),(6,16711630906),(7,13825851550),(8,139654621692030),(9,14630764634),(10,981874339568910491),(11,981891931754954907),(12,14430101657),(13,16980582587),(14,196821105041487),(15,23576857594774246886965257),(19,117658147291287),(20,32705069070835729072779648942522450199650622390276),(21,17181958331),(22,66497856766231382523576468),(23,623994323983120707270722519124),(24,3858152795753485615864901622975020390590595076),(25,1139513521538924692),(26,17114521753),(27,140754200223928),(28,17114448063),(29,16980582641),(30,1085497268072022185),(31,129206912041109),(32,479173406204751231897457662493181625008152),(33,873787398487720084),(35,11275534473),(36,1824166764683296772),(37,16711893082),(38,963871486468448408),(42,911231467481445165681302798340),(43,1842014031989407748),(44,1747438439814627332),(45,129207382007995),(46,1720444884228071483),(50,13691617436),(51,103366643761311),(52,14630469691),(53,8043636203982964474007),(54,222656339492894),(55,9335174024610325135529),(56,1139522868260184217),(57,202317723697231),(58,117111008805013),(59,1080992561953177711),(60,130303403532450),(62,16711860349),(64,136904634491092),(65,139104932937947),(66,5131989405132013302612597598830617),(67,15503687849),(68,8080547691683472654484),(69,8486457138193741660312),(70,210015244574767),(71,66526292648004),(72,631425591143892819641814704303),(73,34155032438489284604035076),(74,13020446739),(75,84635064150061134695833608),(78,10404224894390134603803),(79,1144046812006785150),(80,106663500800149),(81,136904701362339),(82,119860995547220),(87,1243008891927830546),(88,106663500783765),(89,8892402604704668139689),(90,106663500816533),(91,8633950029289935356063),(92,129206911778965),(95,140204443672637),(98,1085495065290547353),(99,2877899257575834312722),(100,1252047977422446610),(101,140199477928086),(102,1148539415243096220),(103,196827011031143),(104,1657386792662163501),(107,128654538793125),(109,118210520432791),(111,981886984288190619),(113,136905305702511),(114,227054654545955),(115,16711852201),(116,1769956437951479812),(119,153941828894725),(122,58829577011277),(123,873787398689079446),(124,17047691390),(125,9187523510828929810600),(126,16711131221),(127,139652339056731),(128,15704498285),(129,8043708262126758215831),(130,1783467236833591300),(131,136903493099656),(132,11806195463340117188633),(133,164382223220766),(136,76775940166486703441641510),(137,15906177189),(139,873787398823321755),(140,1823999633479925764),(141,1630372891680661578),(142,1805985234970443780),(143,220457316237342),(145,118208842719385),(146,77077654923438651918876834),(148,986394983572717723),(149,9408915964910835974318),(150,1148537764364902553),(152,139104932765849),(155,1085496715363328169),(157,15827576648814569930772),(158,11806479223651746291744),(161,127005942415513),(163,139103053480093),(165,9445849989301513732216),(166,124835942824950861052469252),(167,15503892629),(172,3136320315491635994658),(173,66497967581803813602001044),(178,1747458785141817348),(180,10330559518033947336712),(184,1080992568865448047),(185,140204645728380),(186,10805805208),(188,8670929082530800148642),(192,15386196902770717016099),(194,15975105570906134839331),(195,1035923583082487973),(197,117110606209177),(204,16913473660),(205,140203236450495),(210,94569275629730),(212,108210888596563414812532771),(215,1324083581899038754),(216,15503909071),(218,1892567),(219,11843480762454483607574),(221,504447693587071006),(224,1035923583082487970),(226,1148557009912447166),(227,139654890201301),(228,94569275646117),(230,871606506187097888896908992516),(233,224855362748446),(234,213860246470686),(237,8388976681),(239,1441184319506030617),(240,128105722486932),(241,14430150815),(243,1441218405373247533),(244,9372081028507381710934),(245,1148557009375518910),(247,23576857594774246886965252),(248,1769956439092584452),(255,103364026114156),(256,534977052211652088029986547080335158640644),(257,544997681479884825),(260,9408767322481753350302),(262,217708537167902),(263,12617752729),(266,572025879535648827),(267,215509513912350),(268,1468220762757849157),(270,138553096585340),(274,1914088669464338473),(277,981888633555632283),(278,8486470648992623771801),(279,11879686292),(280,1148556460089499838),(282,66528037658703),(284,8855482107055991996552),(286,968380583385489559),(287,1914091971288031279),(290,1342104577746755623),(294,196819494158383),(296,614054530138126393590352691218),(297,131405465510039),(298,264946674236686412472698241028),(300,103366643802266),(304,1765473183786131486),(307,1878102205388177476),(309,7342512083615728386158588764659758),(312,1058466322647072955),(313,11476992165),(314,167680758104094),(315,108208232936534519982293062),(316,596759038729728515202618851496),(318,990910679573176468),(321,140204444623035),(323,111230473644515311555035244),(328,9335007368884191174820),(329,213860246609966),(331,16712032409),(341,8670965130571285889173),(351,563009333156814898),(353,1153058409308160169),(355,70730646904581905028677781),(356,140754468823253),(364,117661972283475),(367,17114652887),(374,1157564209167024342),(378,25503285373),(379,1585451794304696345),(381,1751936541212688388),(382,108202661236107751830339614),(392,1720444883556589615),(393,1711494314721255526),(394,4648930821984250871838),(398,15704498297),(399,1787965338231652356),(403,69827377897575),(404,1711506412973768790),(407,126452293746778),(414,7822248241954135670935),(417,314459439883516280363429486626),(418,103365704179860),(420,11342741652),(422,17114833137),(426,11216124833512066236456),(429,1459212463857246274),(432,139104060408012),(435,255041944849009797557095907332),(436,1468220762757849154),(437,1373639670742876164),(440,8043636202882311872663),(443,138553297944749),(444,139652339761236),(445,1080980467191062612),(447,14295572633),(448,14430118038),(449,109417084915129651878133802),(451,136903896236219),(452,139102516715709),(453,9372081028500267327595),(455,69293758047160790948467845551450456068),(456,193521361985568),(457,1486246156249423938),(465,1769950939722170372),(467,15385147557460670873604),(468,34155142983842989261160452),(471,6896229738623997239903726631813124),(473,13355929156956256428111),(474,120960776315042),(476,14429962393),(478,15503909033),(481,136904970125527),(482,215509715378222),(483,544985588395810893),(484,1441211807900737568),(489,1531270608053313561),(490,233659576410150),(491,140203773485214),(494,9372081028507380973679),(498,128651250049080),(500,139103724593321),(502,9372081028507381202968),(504,7220852289221612453230956104613892),(506,1139539913106489500),(507,130306960367764),(508,15503909014),(510,1878102208072605781),(514,66526561083412),(516,1513271052884099148),(520,131955422773452),(526,1441211808303480877),(536,1751946989861617668),(537,17114734767),(543,1058466321505992859),(544,66526158405709),(545,1711507513289982060),(546,15503909077),(549,9372081032902474661998),(553,1121517267924459716),(554,120960709206169),(561,69825900961833),(562,1058449279075770522),(566,1769961388371099652),(569,140754603008187),(578,119857237680279),(579,138553297944788),(581,112162736734356),(596,128655343722617),(599,1071974922774503626),(612,23891640325),(616,14499703851815465615364),(619,27985281092),(620,9187528014428355494040),(621,129205167055002),(622,3449189),(625,16712032424),(626,215509044289582),(628,14295728281),(633,1144052860529057976),(643,17181958379),(644,37479504587904174327562244),(647,4169328986866886074372),(648,1751970081485447198),(649,115461271264297045430624296),(654,14430027929),(660,1716007812100775992),(661,11073953900),(672,114852638899376231773732868),(673,792354169325653168489388015672),(676,307042983687591149205452980228),(682,56493914018807785389309344066371207172),(685,210015244656687),(687,2039895),(689,22971214066320769101824004),(691,1040432680804884616),(695,3449113),(697,131951596797985),(700,1121523864859771033),(701,14295531673),(702,16107880560),(704,76776087785474190618714174),(710,138548666662945),(713,15503384725),(715,1720571878760570927),(716,71032546349645473038950562),(721,25692219515670119061798916),(723,16644751480),(724,140204713058539),(725,139104932913371),(726,16711999703),(730,1035934578534293657),(731,1657386792527913007),(734,13221437476),(735,195720317820963),(736,9298240005718479437935),(738,28253503538),(743,1144042963648503813),(748,9335034390480813768762),(750,990909029164458132),(751,435580206647310014683505628147826766872580),(758,1769938845497073698),(759,68727597367325),(772,53171635038373114295630696966674153476),(773,1139547609553879209),(778,131955757547611),(783,9408803351278772338840),(784,11342733460),(785,1490733261054509060),(786,9482774986154455908543),(787,8486470654491255701666),(789,264946674236744958718098243588),(791,118210789105823),(792,8120729636),(794,126458199326811),(795,3547457),(800,954864287280816280),(801,1612358492768493606),(802,66524614721561),(806,15495535255487798001684),(807,140203303690409),(809,572017632728367166),(810,15237235807957752774691),(811,1787960941326123026),(812,9150639029325103300719),(817,11007107220),(818,3252503),(823,17181909161),(825,3219739),(827,117659019501608),(828,136905372401817),(829,3416379),(830,3416411),(832,792373507637275007030577659936),(837,3252519),(842,3219755),(845,27985068082),(846,3219787),(849,25300672537),(852,3383611),(857,113262516822174),(858,1139528917520294041),(859,8486222905927503511576),(861,8389533764),(864,38387342839901100647579680),(869,3252549),(871,3187015),(873,572023680311025726),(884,14832402589),(885,3449173),(889,102816686661801),(892,104465954054307),(897,3514721),(899,96722920961181204741783612),(901,1761433),(902,139103053717676),(903,75264118629071317734998166),(904,2924865),(905,14094924862144289554535),(908,1076488965346123938),(910,3416427),(912,3481963),(914,1148520721666089123),(924,3481969),(928,27716632626),(930,195720317870121),(931,1441184869328953369),(935,1153060608599883932),(941,118761551593629),(944,9298140916629932441796),(949,117110606168217),(950,8855491114250145751124),(954,954852741670437013),(955,12617973923),(956,8120844338),(961,1697919189107138598),(964,195721459228740),(966,139104127639708),(978,139104396091548),(984,132507057873052),(985,139104060407995),(991,17047437526),(993,117661971996756),(995,119861130461268),(997,117660227166266),(1001,186922681647181),(1003,195720250761257),(1007,17181909145),(1009,140754200355029),(1013,117109331099801),(1015,8486457138193741676696),(1017,14429765785),(1019,140200283406502),(1035,8633932013241286017178),(1115,3137657),(1118,131957302050973),(1120,1040449722631045270),(1121,14765695129),(1124,66527701794872),(1126,140203705983135),(1127,1531327239747706931),(1128,3481959),(1131,140204713058511),(1132,140754468577483),(1133,1711506412973899878),(1136,136903627571369),(1139,1630365194897940522),(1147,186923084324869),(1152,27649843256),(1153,544996034964029478),(1156,66525017341988),(1157,8120631301),(1161,3383679),(1162,1058466322043068575),(1163,4686017992406457630776),(1165,3416405),(1166,2924885),(1170,129207314702490),(1171,562984042308763680),(1172,3416445),(1174,68727597400120),(1175,127008023011478),(1178,129207314800794),(1179,3481897),(1180,25502392379),(1181,16711663766),(1183,139100973129882),(1185,210015244378174),(1187,117660227461178),(1189,3449209),(1191,3514649),(1194,3416421),(1196,17181909208),(1200,127006345199785),(1201,15503532182),(1202,69827109437502),(1204,140200350539930),(1205,1612358493171146790),(1206,1612358493171146822),(1207,140201558532283),(1208,140754603040975),(1210,2916357),(1214,16711647396),(1215,16712007896),(1218,25502392433),(1219,9298217479471321538719),(1220,752167665607172152),(1221,572025879535648830),(1222,186931338715141),(1224,66526158405700),(1226,127005942374550),(1227,10182985580287610781717),(1228,3407993),(1240,8389599340),(1250,873803341943267476),(1253,186923084324932),(1254,1261038683667218452),(1255,106663500767381),(1258,25233924121),(1260,896368328881499156793367478314),(1261,195720653922372),(1262,1441182670104338464),(1263,1765472632016846924),(1264,1441185969377484837),(1272,9372081028507381481530),(1274,195720251088973),(1276,1612358492768493638),(1279,9372081028507381694548),(1280,1634868794525319216),(1283,8121057316),(1286,16107839691),(1287,11806488197316097802265),(1291,102265051635863),(1296,855787295844130979),(1297,1053958868621434964),(1298,1657386792662171689),(1301,1657386792527724585),(1302,544983389372465174),(1303,1067481766225600674),(1306,127557309063304),(1308,17181909224),(1309,981901827359596693),(1310,196823789396038),(1311,544982289659396116),(1312,963886874597425235),(1313,3449191),(1314,136904768676024),(1315,1612350795918204963),(1316,7969822195093433688212),(1319,138553297895597),(1320,1612350796187099206),(1322,195721459228708),(1327,68727597793336),(1329,918837139931873428),(1330,136901748449449),(1332,27985420396),(1334,1441214007192395801),(1335,136904701362345),(1336,16711999641),(1337,9298240005711365873700),(1338,208915598811243),(1339,23622975513),(1340,118210252177561),(1344,66527836299334),(1346,210015244632123),(1347,614090803521164625594140655768),(1348,856739739813442738857416294421),(1350,8389599291),(1353,3023169),(1357,14497276111),(1359,13577312604388932247593),(1362,1720444883825049647),(1368,1441185969646010399),(1369,231452902449202),(1371,1058466322848374946),(1374,15503909017),(1376,14497275927),(1380,17114292335),(1383,12617883817),(1386,140203236245679),(1388,9408920470160737034395),(1390,8855482109255082344584),(1392,990910129816936596),(1393,120960709206212),(1395,1612349146650714147),(1396,963886880972759098),(1402,963877533245440151),(1403,1720444884228071486),(1406,140754468823260),(1409,120960709206221),(1411,119860459299015),(1413,140203236384958),(1417,16711663782),(1418,140200350539946),(1420,16711999701),(1421,8744810636617775857818),(1422,104466155413658),(1423,207266465562683),(1428,117110606332057),(1430,25502392365),(1431,71939794188730202729169068),(1433,1135043461243666541),(1434,13691756731),(1436,954870333856481429),(1440,102770500975310554949681181),(1443,1035929080640585878),(1444,8389599292),(1445,12684599417),(1446,1486237360290619461),(1447,25502392397),(1451,544968544220545055),(1458,186923084324884),(1461,139100771614868),(1462,139100973129898),(1464,1585451794304696352),(1465,126458200178887),(1467,1441184869865873447),(1469,202868284858475),(1472,17114710203),(1474,131954214576300),(1479,140754603065531),(1482,1720444883825385534),(1483,140202162307231),(1484,25502392349),(1491,1080995317913796767),(1492,1657386792662171695),(1494,130304477339796),(1495,1135028614817333420),(1496,1135028614817333413),(1497,68727597391928),(1501,118211795779737),(1505,132506654990502),(1506,963862687354896441),(1511,139101912670395),(1514,140754468872412),(1515,103366442426531),(1516,1441214007326613529),(1517,1053959968133062742),(1522,1053925883809447993),(1523,34156213174231239150141472),(1524,544985588395606036),(1527,127005942423702),(1528,9335137989766059327641),(1530,140200082006182),(1532,1071983719336976550),(1535,12752117929),(1540,8523364145386782736542),(1541,4612194985665668538409),(1542,15503704233),(1547,990909029164458135),(1549,14430150863),(1550,140204713058517),(1553,981888635099136155),(1557,140754468872365),(1559,1612347497383321638),(1560,1612347497383321641),(1561,102815747006615),(1566,8634112146777865838632),(1568,116558635663509),(1570,126458199531622),(1571,139654889914492),(1573,14094348417884660523070),(1576,13135216819544397938756),(1578,208923316928637),(1579,138552223965370),(1580,1657386792662163497),(1581,139651869827258),(1583,1950120765219479577),(1584,4686036004056456814651),(1585,14094393462682865885246),(1586,1693493109143355513),(1587,138554573144173),(1589,128657222787178),(1593,9372081032906099441784),(1595,102265185853589),(1598,792354168587783369254035193888),(1599,1053944575909773375),(1601,74962256307206961366515768),(1602,9298212981914779746415),(1609,1135009369202589759),(1610,129207046258839),(1611,12617851044),(1612,117660227461183),(1615,207274049486973),(1616,106663500800151),(1618,27985420365),(1625,131953878605945),(1628,1711507508860797053),(1635,1612349146651091011),(1643,112162871017627),(1644,25301065757),(1647,14094393464882962882622),(1648,15638126742),(1649,4685981960860928368719),(1650,106663500783767),(1652,14094267337698205089876),(1653,92369178271801),(1656,109416273132223097295503434),(1659,1837514832556367938),(1660,17114710191),(1661,1612358492499599401),(1663,136904970125480),(1665,16979959977),(1666,128653061865505),(1667,8855473100950074122326),(1668,8855121769051915272252),(1675,873799494055248023),(1680,139648178307105),(1682,118210789130402),(1683,231453036814356),(1684,1080994218401947820),(1685,8560118007651766681736),(1688,1144046255204180077),(1691,16711491737),(1695,129204160364709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2475635 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34e2a083910bc9 0x1c0c31b83370486 0x14a43aa875705de 0x4c3cb85cd125a) (w 0x5bc02588790552 0x364042887a81b3 0x208403486031286 0x21600984a10002)) (q (w 0xa6c620815d1475 0x78c51d40d98516 0x36415680331882 0x24fc2ec82f90002) (w 0x2141828069108e 0xcc0a78c4081d7 0xab451082570382 0xbe400080d90542))) (q (q (w 0x1a4423893f0bb2 0x24fc0758027060a 0xc140008069108e 0x34a019c913010a) (w 0x24a43818637027a 0x17343a687550eae 0x214186803310f6 0xaa400987971226)) (q (w 0x20840b7804b10f2 0x208415489010002 0x602588790002 0x2dc06d88c10541) (w 0x4e25984b7096a 0x6bc0bf800513b1 0x12e07489de8067 0x1a614e8641168d)))) (q (q (q (w 0x2ea2042c2731629 0x3e444c40b78aa6 0x366006884e81a7 0xaa075c35307c1) (w 0x6c0cc402b8c1e 0x13ac1de80fa827b 0x69c56484ce81f7 0xc6c53788590fee)) (q (w 0x5560cc80fd056a 0x55430c82c313fd 0xad42f287631486 0x66407e885d0a4a) (w 0xa0c05280f882ab 0x66407e8155070e 0x12e431341558036 0x66407e80a482bb))) (q (q (w 0x29600d838701f2 0x1ce454f80fb10b1 0x217428d8a750eca 0x216c0aa88310506) (w 0x664052807d01fa 0x12e467240a58036 0x29425d8155168e 0x3ee05284b3056e)) (q (w 0x22a0b5c4b30149 0x29425d81550562 0x10a045c16b01f6 0x71c04540a585aa) (w 0x12e464a40fb8bc6 0x3ee07d813c82ab 0x28e07d831b0145 0x1ae0c6806b1441))))) (q (q (q (q (w 0x4f607d831b1626 0x1c3c09f8ad90029 0x4f415080cb1442 0x3ec141831b0146) (w 0x3ec18d893a8147 0x2c7438c860c827b 0xd2c60b416b85c6 0x9e0b58ca1004e)) (q (w 0x9c06d834b08a5 0xc6c04580a3027a 0x24ea013c4e301f6 0x3ec18d8b1300d6) (w 0x704259821080d7 0x50424282a104ae 0x28e18d8b1512d2 0x95c0e084b3102d))) (q (q (w 0x2c4c49d848505c6 0xc6c1bb80a30292 0xac035802701f6 0x55403e402781f6) (w 0xc6c01382b50536 0x6e00d819901f6 0x121402f813f0249 0x1c9414d801b102e)) (q (w 0xc6c01382b514ca 0xc279401b81f6 0xac400d80830116 0x16c25d8598804f) (w 0x22c00d80270972 0x9e08581fc8037 0x6640c3825f0389 0xbac58980d312fa)))) (q (q (q (w 0x1d1c182830b05ca 0x6c00685c717b2 0x183c01b402b84de 0x2c6442a40378562) (w 0x16b40cc80fd0abe 0x6c15d806e80d7 0x16ac3df406f80d6 0x28e2045c06b0bfe)) (q (w 0x18ac27f40a389b2 0x1bc05140fb8a02 0x22c069806b0c1e 0x183c3f18a710b8e) (w 0x1ac2e3808b01a6 0x2ec421d406b8b5a 0x6c1c68b29051a 0x118415e8579020e))) (q (q (w 0x39c271406f8176 0x291427887068117 0x1da431b807d11c2 0x66407e82eb1272) (w 0xf0a006c01b001a 0x182c67f407d80d6 0x20414b800d00fa 0x1f6158806b0116)) (q (w 0x183c42a84a501f1 0x39c33788e1001a 0x2a4c015408b8562 0x38c42e8519144a) (w 0x2074418800d0076 0xac403e806b10b6 0xae24a80f8801b 0xd4c4be8c570ec1)))))) (q (q (q (q (q (w 0x137426184c10326 0x319c05f85eb0ec6 0x13c4015860f0332 0x3422e895912fe) (w 0x1f400d84670116 0x20404181c6801b 0xee03e806b0006 0x66433788e105d9)) (q (w 0xaa041c2b101fa 0xcf4320804d006e 0x664158808300d2 0x4006841f01fa) (w 0x2006c06b0076 0x183c01540378006 0x1f400d802f0057 0x40068d370fbe))) (q (q (w 0x66200dc06b0102 0x400d80fd0056 0x3403587df0102 0x6c098806e8037) (w 0x3415e8679001a 0x2ec2008c011001b 0x62c3f586b5166a 0x168a00dcbbb07b6)) (q (w 0xae2118425015a 0x58423b82ab0085 0xee0e98730805f 0xa8c4c440698ada) (w 0x152c44b829b0542 0x8ac171406b801a 0x1212037cc3305b6 0x1f640b821100be)))) (q (q (q (w 0x63c0e084df1701 0x2212040c31b0542 0xab414d406b80d6 0xdc2040c0810636) (w 0x1ba03ec81700fa 0x204001807d0322 0x96c5c0406f8636 0x1fc18d80030206)) (q (w 0x4fc00b407d80de 0x6fc16d82e3097a 0x1f415080cb04ae 0xc6c001806f00f6) (w 0x1f6006861c80df 0x15b2040c9390f95 0x6c22a4083849a 0xa3c09f80428037))) (q (q (w 0x2cc13181c9016a 0x1ec42b8832101b6 0x143425c84bb0a6e 0x3da045c00f0b66) (w 0x22a051c23d022e 0x28c28585b1095e 0x15c43d884bb0972 0x28e22884348117)) (q (w 0x872045c08b0a0d 0x145c04585a71362 0x22e00680030b52 0x12c2059c00d0b4d) (w 0x12ec0ae40bf8096 0x1834259844f052a 0xe042dd40cb8ae2 0x22c28a8b2f044e))))) (q (q (q (q (w 0x38e2b8860d12de 0x2c1c03183cd04f1 0x584045800301c6 0x1834065836f001e) (w 0x3c0b08ce10ae2 0x15c430680cb06de 0x32e2b8860d0642 0x1952071c5711701)) (q (w 0x7d413f8197035a 0x1b8402581d505f6 0x2a45b884b10926 0x2d940b78357015a) (w 0x20a424b87d30846 0x1e9c42f84150e16 0x1d8c375875d1106 0x213c49c87670e06))) (q (q (w 0x2e414540e7801a 0xddc5d782ad0173 0x39c22884bb076a 0x308a073c00d112e) (w 0x10c14d828b02be 0xab425c80db007e 0x39a07bc4bb0006 0x12cc000859501c6)) (q (w 0x38e00185a90196 0x1634073c6e116e1 0x9fc385870305f6 0xd5c1ac87550502) (w 0x10544c885c90ef2 0x3e63d5885110c2 0x24a449c83fd1085 0x3dc07c82ad1332)))) (q (q (q (w 0x38c2ca80030002 0x3a071c5a90196 0x114460d83b50122 0x22c2d488cd0976) (w 0x1002048c0e30ae2 0x3de1d583e106fa 0xa2c0f081dd0b75 0x19405a8b350916)) (q (w 0x15c404584bb01ee 0x121c06580e3026e 0x103454d80030b52 0x32e4b7860c8117) (w 0x38c06584b90115 0x202045c0910ae2 0x2062e4874d1252 0x12ec03a8085051d))) (q (q (w 0x45a482e50102 0x206001821d0006 0x20e1b28083198d 0x20600680810b4d) (w 0xbc41778703017d 0x2d243aa86a30926 0x1e4c40f85c902de 0x1654059821d0922)) (q (w 0xc00085a90116 0x16a4045808106fe 0x54c04e40818972 0x12c53b408588d6) (w 0xbbc1ac83a70e06 0x26443a6875505e2 0x1f1c24985c91692 0x1e3c04787928123))))))) (q (q (q (q (q (q (w 0x2440b9408f804a 0xc0008595011e 0x2042d385ff05b2 0x20600685a90116) (w 0x261c0938915005d 0x150411d8ab7001e 0x16c25d8a4f169e 0x24e42f480d905de)) (q (w 0x125400088970f4e 0x22e006808101a6 0x964492802f001d 0xec41388b35126a) (w 0x12ec527843f08ee 0x36c044402f80b6 0xec45278065016a 0x16e23b892508e2))) (q (q (w 0x924211835704a1 0xb4c2e1828104fe 0x226006884f05a2 0x11b408a80990849) (w 0x3744ca40918ce6 0x3c44183310546 0x85c11d85690486 0x5dc03281330122)) (q (w 0x11c402d83b1149e 0x224086893508ee 0x213c225830b05d6 0x1bac3548637005e) (w 0x22c3b1875d0ed2 0x4250849f0f4e 0x217c05980d3092a 0xbe0068081112e)))) (q (q (q (w 0x220a02dc00d09f1 0x344144089801a 0x246006885e8117 0x225a04cc00d10d9) (w 0x34448409d801a 0x2fe006888a816b 0x1e9a065c00d0c35 0x3441e40e3801a)) (q (w 0x3f60068c8281ef 0x2cca081c00d18e5 0x345434107801a 0x43600682308217) (w 0x94208ac00d0295 0x340884117801a 0x3600686588223 0x159c6958b8512c1))) (q (q (w 0x11dc00041258372 0x4f623780008263 0x11602284ef0249 0x38a092c0d517dd) (w 0x2f9405f41499216 0x54e2418b028297 0x312092c2b30249 0x13bc32740c589ea)) (q (w 0x1c6157807082bb 0x2720b5cc6501a5 0x18c531418b8b92 0x8e0118562831b) (w 0x8b20c7c0250b45 0xc0964191855e 0x23e04780e28007 0x272096ca730139))))) (q (q (q (q (w 0x140d441978b02 0x13e02780548333 0x2010c0210061 0xedc00040318762) (w 0x6a623f800080ab 0x20d7c3ad0001 0x49c00041bf88f6 0x4860908000824f)) (q (w 0x20e2c4810001 0x11e400041c788fa 0x4a6094800083a3 0x20ebc4710001) (w 0x119c097400188ea 0x76623383ba825f 0x37a00bc467002d 0x119c00a40df88ce))) (q (q (w 0x7762338488802b 0x2120f0c4670919 0x52c2a140858b86 0x5e6156817883c7) (w 0xee2027c051009d 0xbd2028c7f304ba 0xc0404341e58102 0xf45d680650a8e)) (q (w 0x315a043c2ad0966 0xc5c01e80870a7a 0x164c0078d170516 0xa645e18161096a) (w 0x3a01ec4b7053a 0x37406d844706ea 0x5865bb8c2e810f 0x7920f6c3091561)))) (q (q (q (w 0x7962e5874d1252 0x1b541d18a4703a5 0x8fa0f9c3690da2 0x1b3c05581d302ca) (w 0x125c1b481f30daa 0x23445f4899106ae 0x11aa055c5cb0ea6 0x19f42e18503059a)) (q (w 0x2b5409541658e3a 0x1832095cb0b0c1a 0x7d62598c670aee 0xabc6728bef0285) (w 0x5ca0a1c4b7096a 0x7d401c81b10202 0x124440f41b18966 0x816511885c83eb))) (q (q (w 0x1854105c49117b5 0x7ac0958211806e 0x2d2095c1b10966 0xda0f5c0bf0a32) (w 0x4ac259819b0416 0xe446b819b0c2a 0x4ae01b81b10256 0x113a00fc497003d)) (q (w 0x374035419b86de 0x1ae01c800f0c1a 0x204037859501f1 0x1aa07cc037069a) (w 0x41c07c84331836 0x4ac040834d0202 0x12e406d819a80d7 0x3e630680390976)))))) (q (q (q (q (q (w 0xa6c15684bb0381 0xf5c3028b9701ba 0x20e207cc50701f2 0x6c628c88250406) (w 0x26c0d28177031d 0x28fc099805f0dd2 0x10741b080cd1322 0x10043bc86370816)) (q (w 0x172411c84150eae 0x33ac60d836f040a 0x145c01b805b008e 0x183401c830503d6) (w 0x7062fa88ce819b 0x80e68285190ae5 0x52c1548519104d 0x68c38682c68417))) (q (q (w 0x325c1458147033e 0x10020a3c2ad0bfa 0x12f41a783510816 0x67c3ba8620833f) (w 0xc0460d860d0072 0x3e406681470012 0x6430680390a2e 0x147200cc60d0072)) (q (w 0x2ac54040cd87fe 0x2ae20a851910fe 0x12c45f480ad0095 0x2ac44488270a42) (w 0x25d4101820b0792 0x1d5c4aa87030c6e 0x7ac2e4874d0eaa 0xf8c0668c1b040a)))) (q (q (q (w 0x3e400c854b0b1e 0x141a00cc43d006e 0x64055cc6700fa 0x10a00cc06b0256) (w 0xf4409785fd050a 0x2db428a81d900c2 0x36c31382a104ae 0xdc2c284bb0972)) (q (w 0xc845ff807b00fe 0xce428785a480ff 0x1d5c13787390c6e 0x1e7c41c884b0ea6) (w 0x80c28c81b10b96 0x2a40c740cd83d6 0xba412a8504825f 0xcdc19c8309058a))) (q (q (w 0x253c31b80f10396 0x1d343aa87570e3a 0x5bc2e889030a46 0x209c440884d1076) (w 0x30406688890f46 0x2fd41508b6d0546 0x33e42a5825f04b6 0x2ffc055807f03d6)) (q (w 0x6411d832100a2 0x4ac0358517006e 0xda035c2110033 0xd3443740ab8922) (w 0x7aa066c1010156 0x34a095c107069a 0x6c6095819f892a 0x59e0b6816703dd))))) (q (q (q (q (w 0x6fc3d941d98666 0x7be1e7836083d7 0x285c0af82850535 0x5160eb814518ee) (w 0x51421c81ef0279 0x6c40df85fd03d6 0x51608380910a2e 0x12f20afc1b50165)) (q (w 0xcec05380f70c42 0x155417d842719f6 0x2240718059031e 0x127c385808b07a6) (w 0x1bac52180b30942 0xa042e18a850ee2 0x57c069800d04fe 0x276417486228363))) (q (q (w 0x7ec08b41eb859e 0x1c7420c81eb03f2 0x1dbc2e28ab30cf6 0x2240068b950ee2) (w 0x2fc071830b02be 0x127c25084950362 0x4ac291852101a6 0x180a0d8c145017e)) (q (w 0xfe20f5c4a10a22 0x194094818d0b26 0x12dc0e281a9096a 0x6c406c85170f66) (w 0x4ac0cf80b3020e 0x27641a089f883df 0x7ee10b869d0a0a 0x7ec0fe817f0c85)))) (q (q (q (w 0x125418682170d2a 0x1a6c38a85c50e3e 0x224006849f0942 0x1dc45ca80d3017e) (w 0x6c405f85230b8a 0x4ac06981ef0112 0x145c17c814682ff 0x7bc08381b101b2)) (q (w 0x5fc20980990e16 0xfac4ec41fd828a 0x1a5c36d82450a0a 0x2b9c26784cd063e) (w 0x290c38e81fd01ee 0x38c5ca87710ede 0x22400684950a46 0x4ac06981b103de))) (q (q (w 0x5fc20b8419017e 0xa443f741fd828a 0xbe45b6814704e6 0x2640fe83050772) (w 0x145c0f7817f0826 0x6c406c8145083e 0xab4139417f820e 0x24fc620828b051e)) (q (w 0x3640f7c2f916da 0x6a20fec305083e 0x1c403d80a1002e 0xa2c13980d70312) (w 0x2db449f81410512 0x7f43d982f9055e 0x19a00bc0d9060a 0x222033c07b01ae)))))))) (q (q (q (q (q (q (q (w 0x1b9c4898b9502be 0x35a03dc2f9119e 0x34a050c2e104b2 0x5140bf801700f6) (w 0x41c28b80bf0256 0x19203dc1b101b2 0x540d080d78352 0x4e469340158282)) (q (w 0x1b0404c87710a12 0xd3c044844f172a 0xa540ee8129096a 0x22c0f7806302de) (w 0x5415682af034a 0x38c03380a10282 0xbe420f80bf01a6 0x26200ac2a301b2))) (q (q (w 0x2e5424d808907f2 0x10944e786e71226 0x29c1578b390eea 0x1ec00a8b6b0dd2) (w 0x364069851f0f66 0x5fc00b841f0b86 0x41c09581450362 0x145c05f85210a46)) (q (w 0x5e0e280d6802b 0x4f2013c247004d 0x4840004063882a 0x1ee11f826a80cf) (w 0x2922050c0310279 0x12ec09440d788b2 0x12ec05c41078972 0x4865eb80748173)))) (q (q (q (w 0x335a095c0550279 0x8dc09e81d711b2 0x45a0a2c5f70bf6 0xd4c464417f95ce) (w 0x11c15183990032 0x104405d80090eee 0xdb44e781531836 0x16c2288449088e)) (q (w 0x3620c4c4450c22 0x8245ec8747058a 0x2406e88e70116 0x1cfc38e86370176) (w 0x1534512826f0e6a 0x2fc00a808901ee 0x54c60d8189016a 0xdb44e78611088a))) (q (q (w 0x3762288449088e 0x3740ce8009192d 0x1124223836d139e 0x32a06ec15308a2) (w 0x17f405e81898f4a 0x6cc026419d8bf6 0xa2c1c48438809b 0x6ce0a980b28363)) (q (w 0x1c340d880bd00ca 0x9f20eec2a31a06 0x117c11980090e1a 0x7f62bd80bb09d2) (w 0x77407b82a50116 0x80e06585fa83bb 0x2f403281a319d5 0x24274828b0512))))) (q (q (q (q (w 0x1772102c1dd0546 0xa9c420420986be 0x84615386768417 0xaa4416849b103d) (w 0x8760ee81fd0437 0x8720c4c1890bf5 0x81210ec20502a6 0x2e9c306422782a6)) (q (w 0x1722115c29b15ea 0xaa441386b70f06 0xc8c57a829d034e 0x1d425c814b0456) (w 0x89c0d8804d029e 0x5d40e1821d183a 0x18424181fd19d6 0x107c15181dd040a))) (q (q (w 0x12e401f828e809b 0x2f405180b280c3 0x262051c5fd0f4a 0x28c00481530936) (w 0x10d204ccc1d01a6 0x54c228854501ba 0x288412b8a2e8147 0x37630f8b150636)) (q (w 0x17ec2fe80a30165 0x2204cc0990406 0x67a04cc0990366 0x5d604c81bf183a) (w 0x6c604c819f037d 0x28d421783450979 0xb7c208805b15ba 0x2b3c02384511836)))) (q (q (q (w 0x5d40d880b309d2 0x264386848305fe 0x5d606d84488133 0x6fa0d8c4510972) (w 0x32c29985fd092a 0x6ce04c82c901a6 0xa3c14582ad1a7d 0x17f41fa853b017a)) (q (w 0x1fe03f80f883bb 0x7742f884b30166 0x3e604c82c90366 0x8220d9c4b300fd) (w 0xfc21c41fd8176 0x17d41af82038972 0x26416480f90012 0x17602e88448133))) (q (q (w 0x3e6248849510e1 0x7fa102cac11399 0x6243d941ff80d6 0x2b740a7805a8313) (w 0x87607c81be8413 0x8144164227833a 0x6fc22880a7092a 0x6742e58755129e)) (q (w 0x6760268099044e 0xa3c14582ad0225 0x874089c19d0bfa 0xa3c0d08174837f) (w 0x6fc228843706ba 0x44e0ce81130e1a 0x64c21b83531211 0x44c05d845f0ed6)))))) (q (q (q (q (q (w 0x1892089c099009a 0x34a41a7822b07b2 0xab468181210a8a 0x17f40a785fb183a) (w 0x20dc03d883a8243 0x21ac6838a2480f7 0xdc20f807b0156 0x255426087390e3a)) (q (w 0x20e40e6884a80f7 0x1c0c03d88251112 0x13243ab86370eaa 0x17443a689550ea6) (w 0x3740a78c1d009a 0x48428b80990226 0x17f405181130bfa 0x1ee0898c1d0bf6))) (q (q (w 0x307456780470411 0x1c34241842f085a 0x2640ff811300f6 0x10da03dc113183a) (w 0x117c3b581930b7a 0x1ee04c807b0176 0x160c28a40a383ba 0x3762088a0d0157)) (q (w 0x2ae5b983fb0155 0x2ac085842b072d 0x16c030822901ba 0x11c0898c1d0366) (w 0x120c2f88acf0966 0x1ec16480a30e1a 0x8d40b3404789d2 0xccc13682691a0a)))) (q (q (q (w 0x253c31b80ef0662 0x213202dc7550eae 0x348203dc8950616 0x18dc1998d051896) (w 0x28e3a587571226 0x30c14f83671479 0x2d5c0b780ed0182 0x214c438832f060e)) (q (w 0xc140778c99105a 0x1d5405188d1129e 0x5dc25b85cd0ea6 0x4f401881af00ea) (w 0x13421c80a7050a 0x120c17c82e50132 0x11c004815306be 0x240a980f880eb))) (q (q (w 0x8a03ac075008e 0x80c02d40a382fa 0x34241af83bf009a 0x242418075183a) (w 0x16e04c804705ca 0x57437c822b0979 0xb942488c7d055a 0x16c18287570c6e)) (q (w 0x1d401b8c1d0ba2 0x1360268099008e 0xdc026816f03e9 0x120c1af820300ea) (w 0x240a980470012 0x2424181fd008e 0x9c4734047808e 0x1161598044804f))))) (q (q (q (q (w 0x601881070001 0xc6406d8c09089d 0x12dc00984b5062e 0x13612581108027) (w 0x2c6a02dc1670961 0x9a03ac7751882 0x2bdc2a7807302ae 0x1ce1dc81ee804f)) (q (w 0x15aa04cc8b719d1 0x10543e9403b8076 0xccc09a8a3e8157 0x246c05581f10402) (w 0x172c3ab86370e9a 0x2f6c43540c3882a 0x3be1a784bc81bb 0x11c085c30500e5))) (q (q (w 0x2a14022881a8227 0x4d658f85c88243 0x53e19b83550665 0x55c18a824f0099) (w 0x54e17c8188809b 0x2c20bac2f90bf1 0xfdc25b8075096a 0xbe40a983df00ca)) (q (w 0x32c0ba8047117a 0x15f424d805c80eb 0x17645b801118d6 0xfc204cc76d0131) (w 0x3c417482e7039e 0xaa45078337029e 0x116406088270ae6 0x18dc1b98447089e)))) (q (q (q (w 0x1d543ab8955129e 0x1a7c2b287a30e9a 0x244c250860303d6 0x1ec42685c90e96) (w 0x1ee008805d1112 0x125407e8b4d0235 0x85c34e854f150a 0x762078c4a10ab6)) (q (w 0x1941ac821303e2 0x30c0a283df09ae 0x3c43cf8c7f1096 0x156c10b88bd0a2e) (w 0x1d3438e849f0942 0x482061c7570c6e 0x4940a540fd8a9e 0xaa4153851301fa))) (q (q (w 0x17406585c90186 0x1d403d80110132 0x206a03ac8b7008e 0x2a1418282a90772) (w 0x127c2a78af701e2 0x17dc0d4800880f7 0x4406584950bf2 0x42c435407580ea)) (q (w 0x2a14426849b0c06 0x2660b8874b1226 0x37426785bf004d 0x2554068849b188a) (w 0x234439c874d0e3a 0x1d2c4898a850ea6 0x1d404c8c6b02e2 0x337a013c0470022))))))) (q (q (q (q (q (q (w 0x9c3a589130226 0x212a061c01100ea 0x26401380c300f6 0x1d40b88047150a) (w 0x244c3a6871d0022 0x57c013c5c90e96 0x1ee08980d880eb 0x2cc03b8cdf150a)) (q (w 0x266008802700ea 0x5ec10c85ed0da1 0x29442808c5901a2 0x1c7439c84c10986) (w 0x1dbc3b984dd1486 0x2cc21e80990ee2 0x1dc00a80b519c6 0x2fc03a80890022))) (q (q (w 0x243a74027804e 0x1d657e81c50352 0x9c0658011092a 0x2660d480a0804f) (w 0x5e5ea8c2b002d 0x28629189e10985 0x27d4050840900b5 0x255438186370dc2)) (q (w 0x17343a687550eae 0x9c061c5950143 0x126c3c9804710aa 0x12842b285110c02) (w 0xfa45e240cb893e 0x3c60a181ee81bb 0x1d2c4898603060a 0x126c06e85cd0196)))) (q (q (q (w 0x1e4c06140cb808e 0x127c2b2830b0936 0x207a061c4a10a22 0x126c06182a90286) (w 0x9c0658947026a 0x30e023849b10aa 0x1a3412287d70065 0x1b40fd86950d3a)) (q (w 0x23454280cb89ca 0x234448984cf172a 0x1d4c3a589550e3a 0x15742e48a810e9a) (w 0x126c43480c3188a 0x6d4061c4a1093e 0xc2c039884281bb 0x216c42c86d3060a))) (q (q (w 0x34143518b7081fb 0x1b943aa8703104a 0x3bc227410b83a6 0x208c61e80d50246) (w 0x144405082a9054e 0x1722050c55d0aca 0x1d4c46880cf0216 0x28443f85690b92)) (q (w 0x128424f85cf0c02 0x7ec3eb82448143 0x255438e88d10066 0xaa43a687531206) (w 0x1a3434c86df0b92 0x74c424884b1036 0xc3403983b900da 0x2844b283050616))))) (q (q (q (q (w 0x30c07e80270b2a 0x127c25080dd008e 0x1424199406d892a 0x182432240a183ce) (w 0x7045f840c382de 0x2d0406140dd8572 0x178c16080f1060a 0x1d5c31b874d1236)) (q (w 0x9fc112802a8187 0x1ebc06188530502 0x1d3448d875310c6 0x30c0a1882c8187) (w 0x218c04f89f51082 0x21c434d874d12aa 0x82c0da874d05b2 0x223c0138047013e))) (q (q (w 0x5840ea40c380da 0x79c5a0850900b2 0x234448d87af009a 0x27d43ab86370ea6) (w 0x1363a68955110e 0x7e42b086db13b1 0x3be1b28367063e 0x31c015c7d70055)) (q (w 0x3bc516824d05fa 0x246c4aa828104fe 0x1a6c3a988d10e3a 0x20b2063c4990e9a) (w 0x13410582a901ba 0x246c01385e3002e 0x11c43184990e9a 0x1a6c24e80c710a6)))) (q (q (q (w 0x221c3d782d910e2 0x1363a6804710c6 0x31e29189dd0985 0xb0403983050141) (w 0x7dc28140a18bc6 0x4f40c7839b0a46 0x1c7448d81c104ce 0x210206ec27f0502)) (q (w 0x9fc06e82ad0056 0xf4c05088530502 0x1a6c067882d02de 0x1d4c468891b0f5e) (w 0x221c4fa87570c6e 0x1d344aa8863111e 0x2554063402b802e 0x3763ab86370e9a))) (q (q (w 0x3c07680c10335 0x28418c8317015a 0x253c3d7816f00e6 0x27d43ab86370eaa) (w 0x1ce3a6895510c6 0x1cc060c0cf1059 0x221c3a988d1008e 0x51c2f8806280e7)) (q (w 0x1a0425e82e506a2 0x46421886a102ee 0x1a7a077c1c300b2 0x1a0419983e70526) (w 0x3bc17484b102c2 0x23443d785950386 0x18dc3aa87030ea6 0x255443189f50eae)))))) (q (q (q (q (q (w 0x1cc42980170e9a 0x38402680270056 0x30c443816f01ba 0x3be023806d111e) (w 0x16436781990861 0x11b2078c75311a2 0x73c1e282cb030a 0xce4199864d0396)) (q (w 0xba40b480ad0962 0x3bc4208c3101e2 0x252c3d7816f01ba 0x1c0c4a7875311a2) (w 0x27d43ab86370eaa 0x1d344aa8863110e 0x1cc42985c3087a 0x13402380270056))) (q (q (w 0x304036888f0186 0x134443875311a2 0xae036888f0186 0x234401582a90181) (w 0x30c02688870ea6 0x20b2015c06d111e 0x31c025404d957a 0x5bc02640738962)) (q (w 0x1363d7859500e6 0xccc370824103a9 0x5b409c8b710672 0x27c105804d0183) (w 0xae406b404d8b2a 0x21040b1816f105a 0x1ebc060802900e6 0x1c2c4164029814e)))) (q (q (q (w 0x13444380290552 0x26c2ca80f90926 0x108c2128357092e 0xac20a80ab0d36) (w 0x24dc46887030c6e 0x1d543ab89551236 0x223c013874d0ea6 0x1724023806d10c6)) (q (w 0x180a015c15f0053 0x1360698a8500f6 0x10940328213025d 0x4f40e281a90846) (w 0x14040c186eb07a6 0x13fc1cd87710b8a 0x2cc026876f0e3a 0x54015800d0122))) (q (q (w 0xa406980bf008e 0xabc0e0813c80db 0x13fc1cd806d0116 0x1dbc37585c50e3a) (w 0x2cc00b804d0ee2 0x5405f802b001a 0xa40698091004e 0x33ec0bf406d808e)) (q (w 0x17d42f8814701ee 0x22424f84a100c6 0x5c20c8417001a 0x13fc1cd87711486) (w 0x2cc026876f0e3a 0xac006809100da 0x2fc0138047002a 0x2cc385802901a6))))) (q (q (q (q (w 0x5e014819f0052 0x281c31883590a61 0xa621881590e46 0x8e0118549140d) (w 0xae0b682e90665 0x8e01487d30045 0x19402a81c500cd 0xb8418c8207001e)) (q (w 0xa626d8bcf05ba 0x41c01481a90001 0x283c35181f08053 0x33c40e82a9009b) (w 0x12840468855042e 0x244c31b849f0936 0x1d4c3a5875711a2 0x12cc42c878f0b92))) (q (q (w 0x5c01480471086 0x19e04c836080c7 0x5bc41180710321 0x90c0d484bb066e) (w 0x1284622803b00ce 0x244c31b8a851286 0x13ec2e6874b0eae 0x1b629980668077)) (q (w 0x208c039c0710352 0xec15382a9106e 0x14cc2ca84b31092 0xee01380170052) (w 0xccc076813900b1 0x2540b786a30192 0x33c33284bb1036 0x251c0ea820d0972)))) (q (q (q (w 0x250c250849b011a 0x1d2c489875311a2 0x79c3c58755129e 0x36a03dc7570c6e) (w 0x1a8c4cb408d8972 0x5241d780590882 0x196c2e6874d1236 0x194109809f83aa)) (q (w 0x19c055c1c50352 0x128401583111286 0x1d5c489863700f6 0xa429985cd0e96) (w 0x68c2da8cea80f7 0x6a42fa80650512 0x14cc25c8067038a 0x5c03a84cb004e))) (q (q (w 0x9c00b807b0546 0xa8201dc03b00c6 0x69c031c4bb011a 0xc1430089471206) (w 0xc2c01484b31092 0x99c20780ea80f7 0x33c0d4803115d2 0xaa4417881b00e2)) (q (w 0x234403d82a3054e 0x21242e4874d0ea6 0xc2c42185330966 0x5c023803b0052) (w 0x1a8c4164031804e 0x1cac43880e9019e 0x1ebc04f856d093a 0xfcc2e4875311a2))))))))) (q (q (q (q (q (q (q (q (w 0xabc2da82888077 0x90c19b816f105a 0x6a42fa80650076 0x13ec25c8067038a) (w 0x17243ab8637110e 0x12ec692403b80ea 0x19e24e84b910e2 0x2ac0d581ad0045)) (q (w 0xd8c1f7806d00ce 0x178c01d8111099a 0x1ebc29984fb0b2a 0x1d4c468874d1236) (w 0x79c01488530056 0x17243ab8637110e 0x1cc416402390c6 0x9c00b820b0552))) (q (q (w 0xfcc034403b8062 0x14c0b68b7080cf 0xfbc0ea80ab0dc2 0x16540368067099a) (w 0x1d4c468888709f6 0xc242e487550e06 0x8c0148853060e 0x5c01384b30076)) (q (w 0x8e018804710c6 0x99411781b7066d 0x47c33380c90b76 0xe14329854b0ad2) (w 0x2b3c0c8808b02de 0x1124227838106c6 0x12e406d8065012a 0x241b084bb038a)))) (q (q (q (w 0x127c24d84a10132 0x36418585330166 0x34c25980890052 0xa60118027002e) (w 0x12e40328acf0c4d 0x241b084bb038a 0xa415180b30132 0x9c00b85330966)) (q (w 0x5e24a80098046 0x20b40b783d30141 0xbe414582af01f2 0x18dc5f480a70f5e) (w 0x1d3448d87d30eae 0x2443184150b9a 0x2ba011c047002e 0x26c32d86e105ee))) (q (q (w 0x124c0608779029a 0x1d2c5f487af0b2a 0x1c0c24b87570c6e 0x108c1ab87d30eaa) (w 0x10542e6874d1236 0x218c013802310a6 0x8e0048047002e 0xaa4416870b01fd)) (q (w 0x67c00480170046 0x125c10640098012 0xf4c0974017816e 0xc6c00181ee8047) (w 0xe004804705f2 0xe741d0800719ed 0x1de4072828102ca 0x276c3a5878f006e))))) (q (q (q (q (w 0x1e2e4874d12aa 0xb6416f846919e1 0x17243a6871d000e 0x17fc42d885d1086) (w 0x195a003c06b006e 0x101400b817d0136 0x5e42684c3046a 0x158444082df0af9)) (q (w 0x85c0fc85010aa6 0x5941d0839f0746 0x5c0728281092e 0x1c744aa874b00d6) (w 0x246c47b87530e72 0xdc20a874d0d36 0x78a00bc0070b92 0x198c1a4828f05ca))) (q (q (w 0x5c20280a70a56 0x1c2e487570c6e 0x22003c06b006e 0x11c0048007069a) (w 0x7c07940078006 0x29c0b786a305ce 0xa3c40e870719d6 0x64c099820f192e)) (q (w 0x281c2db85f30f1a 0x12cc00c807f10b2 0x18dc24987c30a0e 0x1d543ab8739129e) (w 0x217442185c90ea6 0x1c0408037008e 0x7ca00bc0030012 0xe8c10b824d0922)))) (q (q (q (w 0x125c31a869b0502 0x246c211835711ee 0x1f2c20a80e50926 0x234400184b30afa) (w 0x17243a6874b0ea6 0x2401b80070102 0x37c016401f802e 0xab40e48079172e)) (q (w 0x1e34145828f041e 0x1fc2f985f10a76 0x29c00f85070966 0x17243a6891b084a) (w 0x1c01b8017082a 0x130a003c0030012 0x29c0c98425123a 0x7e00380b2802f))) (q (q (w 0xab41458017192d 0x3ec0498a00802f 0x2b4375864c804f 0xa620a810f07a6) (w 0x9e24b8493004d 0xba401480350115 0x153407a802702da 0x105405a80e3017e)) (q (w 0x29b2013c0370112 0xea40f887450e22 0xa6203855904c2 0x2f9c39f850f18bd) (w 0x125c2588029144a 0xa6152826f02de 0x130c21281950045 0x137437584d70e8a)))))) (q (q (q (q (q (w 0x3dc01487010dfe 0x4cc10780170116 0x141c03f878d0be6 0x2d404480d9004e) (w 0xd3416f80190006 0x1c048841501c6 0x7c0048037008e 0x1e20a8a408007)) (q (w 0x4ac0eb8127001d 0x1440c387f28013 0x7e1d3874c802f 0x18c426082210145) (w 0x7e00f85c88047 0xc345524029811e 0x179c10f84c2805b 0x17bc1c740318a5e))) (q (q (w 0x33641b5814e8077 0x18dc01d8151061e 0x255449480310eae 0x23442cb874d194a) (w 0x172c3a589130ea6 0x190a01dc1c30063 0x223464284950066 0x83434581d30dbe)) (q (w 0xce0018885003a 0x2023c0550261 0x14b452f400183a2 0x15629784d080a7) (w 0x20fa033c00310a1 0xc18140698006 0x1b6001886e80d7 0x2212038c0031135)))) (q (q (q (w 0xc44940738006 0x1e6001886080eb 0x1f203dc0031055 0xc04e407d8006) (w 0x236001888c80ff 0x315a047c0030f55 0xc64940938006 0x2660018c66812b)) (q (w 0x40a04dc00318a1 0xc0c5409d8006 0x28e0018c848143 0x236a053c003188d) (w 0xc14340ab8006 0x2be001812c815b 0x7a2061c0030219 0xc22140c78006))) (q (q (w 0x35e001858c8193 0xfb206fc003032d 0xc2e040e58006 0x3ae00183dc81d3) (w 0xe0a076c0030715 0xc13b40ef8006 0x3ce001832881e3 0xba07ac00302e5)) (q (w 0xc4f8402f8006 0xe00181e081fb 0x30e4b8896f0185 0x2a07fc1c700c9) (w 0x1f4061400b8632 0x10c09f806a8187 0xfc05c80db02f2 0x10e15684b90976))))) (q (q (q (q (w 0x150200bc0170af5 0x214c2cb8ca5165a 0x25544ba89291092 0x23443a589131766) (w 0x1ae2e5874d0ea6 0x1c740e180430065 0x12843a988d10e9a 0x1ea019c0710b96)) (q (w 0x85c0198017009a 0x18dc00e85970942 0x1d2c3ab88d11226 0x19c03885cb0ea6) (w 0xce035808f00e6 0x1d4c46885970a81 0x14b4297874b1226 0xac0f3809e809b))) (q (q (w 0xc44250849f012a 0x1d2c3ab89130c6e 0x19c03880790b92 0xae019806b00e6) (w 0xae015806b014d 0x1c2019c98d0f1d 0xc24084406b892a 0x27e0f2802a812b)) (q (w 0x1b206dc01f1039 0xdc081c4910e16 0x27c085c02b0213 0x1d6c0498002821b) (w 0xab4228828915c6 0x58413a86808127 0x64c14482e5012a 0x6415684c30766)))) (q (q (q (w 0x255438e88d10c6e 0x1d343a9875701ba 0x165401b80f50b9a 0x204046806700e6) (w 0x35c03d81c30056 0x1b204ac09f021a 0x30409d40dd8922 0x12c24b810f05d2)) (q (w 0x1d5c31b87550e06 0x641d9805b0d46 0xdc07a87d70d46 0x1c744aa808f0b2a) (w 0x30c43aa87030e9a 0x204046875311a2 0x35c050806900e6 0x19c04a810d00f6))) (q (q (w 0x172a025c09f0056 0x42c02dc04b193e 0x64c04980ac812b 0x130426180e906a6) (w 0x1f401b80190a0e 0x1ce43a6895501ba 0x12c2e880370ea6 0x177a00cc05b0056)) (q (w 0xf4c24984b1078e 0x6403c8415092e 0x246c381863701ae 0x17443a687550eae) (w 0x23c033807500f6 0xac01b809500b6 0xab401e40198096 0x12cc00c402b8372))))))) (q (q (q (q (q (q (w 0x1acc05889c4807b 0x12e1dc87f3037a 0x29a01ec03d07c9 0x16e01e8019036a) (w 0x16c01b82df01b9 0x206a00cc03d0032 0xaa4411882d18c2 0x10c080801b0296)) (q (w 0xdfc10d401b8032 0x206a00dc0190036 0x6438582a9151a 0x246c019804c807b) (w 0x17243a689290bca 0x1d3449483131972 0x6e00d803d0b92 0x172431783d50ea5))) (q (q (w 0x1fcc1dc81a7064a 0xaa403d807300a2 0x6c053801b0032 0x643858cea8037) (w 0xcc10880188067 0x6400d80338416 0xf615380688037 0x12a026c2a71061)) (q (w 0x29e462d80d5125e 0x6415183bd19d6 0x126c105404b8036 0x6400d802b178a) (w 0x33c055401b8096 0x23444898c630036 0x1d343a9874b1252 0x3f400885c90616)))) (q (q (q (w 0xae00d80450036 0x172022c2a901c9 0x94c0dc84b317f2 0x114606896318b6) (w 0xcc00c802b0036 0x9400f401b8032 0x3344d8401f9322 0x40c00d80350102)) (q (w 0x422015c01b006e 0x17243a6892918aa 0xa6a015c01b0056 0xe437c8bff010e) (w 0x20425440339836 0xaa403d401b8036 0x32ca00cc02b0032 0x3a00cc0190036))) (q (q (w 0xb7418c801b808e 0xbd4015c019020e 0x17243a689291696 0x2d2c0154039818a) (w 0xae00c810709b6 0x1c2c0534047863a 0xde201cc0390097 0xdfc070870b0052)) (q (w 0x105400f40298072 0xe65a584e8803f 0x632014c0290095 0x19424581a10252) (w 0x10dc0e381d106ba 0x12e05d845f1186 0x118c0ed80530a81 0x24a4418804d10b2))))) (q (q (q (q (w 0x17243a6895512ea 0xe40a180e1003e 0x50423281a4803f 0x2cd4001848b00be) (w 0x2b845dd835f05ea 0xbc41c740038176 0xa400f80468073 0x6542188990803f)) (q (w 0x18f43718041097e 0x24b45cc805500b2 0x1ebc43180c9165a 0xc07c404180a6) (w 0x24dc38180410096 0x1d343a987551252 0x7c420816b0416 0xa42ca80e10032))) (q (q (w 0x216425380388007 0xe624d806c803f 0x50c03980cf014d 0xf42e5875311a2) (w 0x1ba001c0030052 0xe00c80030102 0xa6001849101e5 0x44385849b018d)) (q (w 0xa2008c0370006 0x1c2c2e4874d1252 0x262008c0110053 0x1d3449485e50966) (w 0x4600880030b92 0x29e4039830501bd 0x4400180190026 0x1c401c8037055e)))) (q (q (q (w 0xe0148011006e 0x56a008c07d08e5 0x19416e80bd038e 0x4dc0008107166a) (w 0xc2009c0190006 0x220469880450f46 0x4040e180030026 0xa6c01f80a48053)) (q (w 0x12ec0aa84b90172 0x40401cc019055a 0x8c365835a807b 0x1cbc0418cd9020a) (w 0x14b402484a30e82 0xec438841b0a5e 0x40427d841f0386 0x1d344aa89751252))) (q (q (w 0x1d4c468874b007a 0x221a011c0290b96 0x8c01dc867094a 0x7d2011c029007a) (w 0xc01180390552 0xc2011c0290202 0x20406140298552 0x8c01cc0190063)) (q (w 0x8e4d885250202 0xab400584db0035 0xf600c81070037 0x21201fc49510c5) (w 0x1a6c1ab8041874a 0x15c08e86df0cea 0x10544e58b990796 0x17945a48223007e)))))) (q (q (q (q (q (w 0x24a448d80190582 0xfe2e4874d0cfa 0xa6431802910b1 0x1d344aa8975007d) (w 0x1bcc00783e30b92 0x8c00c82ad0016 0x2072005c03d09f6 0x102007c0030052)) (q (w 0x1a6c36f867507de 0x15c08e80050302 0x179405483cb0042 0x36c5cc82ef0846) (w 0x1c5b285e90076 0x24a448d80190582 0x25d43a988d10cfa 0xc2e4874d12aa))) (q (q (w 0x70c2ca800f0056 0x1d344aa897509f6 0x16011800b0b92 0x24a42f2849b1a61) (w 0x1406385c90e9a 0xdea002c31d0016 0x1e01180050102 0x19d4544833f0725)) (q (w 0xf2c02b811d0dbe 0x24a433e8b650bca 0xbc417780251236 0x17245a489910e9a) (w 0x2e20a80190582 0x1401b84fb000e 0x81c07f4005863a 0x2cd412c82e10012)))) (q (q (q (w 0x6c2003c001020e 0x9cc03040098976 0x40838b3505c2 0x1400480f90003) (w 0x7c43140098032 0x297c49682230016 0x234448989750056 0x1d343a9874b12aa)) (q (w 0x140018ceb0b96 0x297a004c00909f6 0x404002800319d6 0x1bc01c80058012) (w 0x2002c0050032 0x12000c0190026 0x1d3449482f50966 0x20403540058b92))) (q (q (w 0x32a000c001000a 0x3c400e8b9502ae 0x1c7446889130b2e 0x1d343a9874b12aa) (w 0x28c15485cb1206 0x64160803700e2 0x4046800300f6 0x1aa004c00500e6)) (q (w 0x754073400b800a 0x24037800a801f 0x29a004c0010032 0x240028445006e) (w 0x2e1828c0c8013 0x1bc002806b0011 0x29a000c0190002 0x1a5412280ef00c6))))) (q (q (q (q (w 0xc1427281a7009e 0x156c48b896d12d6 0x64160807101d6 0x1ce43a6871d12aa) (w 0x1d2c489875311a2 0xc03d82a90b96 0x9aa004c07300ea 0x23404c809b016e)) (q (w 0x1d3438e8955083e 0xaa42e587530e72 0x1cc03a800300f6 0x140008009006e) (w 0x400480190062 0x4e2598009800a 0x3b457b800b0159 0x1c4009808d0132))) (q (q (w 0x1d2c48987530e72 0xc03d82a90b96 0x24002800100ea 0x4259806e8003) (w 0xd0a000c0190012 0xf243a2400982f6 0x11b41e987d300b2 0x1b5400d80690332)) (q (w 0x7540e98217087a 0x23c00c8597014e 0x1d3448d89550552 0x1d5c31b875311a2) (w 0x35c24f84a1092a 0x1ec4ea874b1226 0x1c400080790006 0x12cc039400b800a)))) (q (q (q (w 0x1c424a81070016 0x3a005c019000a 0x1c0c06b84a1093e 0x1d344aa89f50eaa) (w 0x244c005808d005a 0xc03d89d50e96 0x14038800100f2 0x34400440018b2a)) (q (w 0x3b404d80ef0236 0xb40008075015e 0x1ce4489800b011a 0x1d4c3a589550e3a) (w 0xb0403889d50e9a 0xc002807b0032 0x6403780390003 0xe03f80018002))) (q (q (w 0x2ca002c00101c5 0x852004c0010086 0xc0698015001a 0x5c059400b8002) (w 0xa94493400f8002 0x3dc007808b02de 0xc2c175802f0012 0xc06c800b01a6)) (q (w 0x1dbc38940098002 0x540068a690e2a 0x2404480d3000e 0x6ea005c0010006) (w 0x1c8425884ff0782 0x1d94250830d0dfe 0x3417a898b14d2 0x2c01780bf002a)))))))) (q (q (q (q (q (w 0x5bc0698595055a 0x4001870b0116 0x1e003802e8017 0x406984950015) (w 0x13fc34e8b4c8017 0x137439082170f12 0xbd43b18765093e 0x34c0068015017e)) (q (w 0x262a007c0010006 0x54006800f061e 0x1c000800301a6 0x34c04484630012) (w 0x67c000800b01ee 0x1e00080b30002 0xca004c0010165 0x1c005c2ad08a2))) (q (q (w 0x73c3328096801b 0x77c3a381ed041a 0x5c52a808b054a 0x137421e800d01ee) (w 0x1da431b87630ade 0x17943b287210766 0x5401b8089017e 0x20403780d905d6)) (q (w 0x2cc0008003000e 0x15840ea400d8002 0x125c5b880fb0dc2 0x22c0b783d30fa6) (w 0x1c0c3b186eb0b2a 0x1d9439083b30ece 0xdc20a80bf0bca 0x54044800d0122)))) (q (q (q (w 0xc00280070102 0xd4059400d8002 0x20403780d9001a 0x240da8001000e) (w 0x1c00080b4800f 0x1bc01380d8801b 0x27400585070122 0x1c000807d0a4a)) (q (w 0x40598003001a 0x36417583348017 0x4545c78167060a 0x28ac2a58557080e) (w 0x1ce431b8a250b6e 0x26140ed87650ed2 0x224193852500fa 0x4001826f013a))) (q (q (w 0x3dc003800d000a 0xa002c0010016 0x12005c00d0a4a 0x405f400f8966) (w 0x2dec62c4013801e 0x4c00080d300ee 0x1c007800d0006 0x3034182898a802b)) (q (w 0x34c03b801501ee 0x2c00280010006 0xdc00ac007001e 0x242228004802f) (w 0xa0424b81168013 0x44000801701b2 0x1aec1ab85530aa2 0x137452a82bf02fa))))) (q (w 0x2404882f50ec6 0x14000800b001a 0x4c0078007002a 0x3da003c0170006) (w 0x1c06c8c0b02ba 0xc0008015000a 0x3c037800b001a 0x2a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  intro h27 h32 h44 h46 h47 h48 h50 h52 h58 h59 h61 h64 h89 h90 h91 h100 h105 h114 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2475635 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4003,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R Z2005 u111 111),(R u47 Z3231 47)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z4154,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1235 57),Z2365,Z3489⟩,⟨Z574,(R u90 Z1526 90),(R (R Z2722 u49 49) u61 61),Z3760⟩,⟨(R u1 Z806 1),(R u100 Z1830 100),Z2843,Z3902⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4023,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),Z2126,Z3318⟩,⟨(R u65 Z399 65),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u48 (R u47 Z2392 47) 48),Z3550⟩,⟨Z616,(R u91 Z1578 91),(R u50 Z2759 50),Z3806⟩,⟨(R u90 Z876 90),Z1869,(R (R Z2881 u52 52) u64 64),Z3930⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4047,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u7 Z1118 7),(R u47 Z2188 47),Z3359⟩,⟨Z474,Z1428,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3619⟩,⟨(R u70 Z668 70),(R u1 Z1653 1),(R Z2800 u114 114),Z3833⟩,⟨Z947,(R u6 Z1909 6),Z2911,Z3951⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4121,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1156 71),Z2265,Z3417⟩,⟨Z527,(R (R Z1479 u89 89) u125 125),(R u113 Z2636 113),Z3689⟩,⟨(R u71 Z729 71),(R Z1744 u114 114),Z2819,Z3875⟩,⟨Z992,Z1952,(R (R Z3102 u122 122) u123 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4007,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R Z2034 u36 36),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4158,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2377 u112 112),Z3500⟩,⟨Z578,(R u32 Z1537 32),Z2729,Z3776⟩,⟨(R u65 Z824 65),(R u100 Z1837 100),Z2850,Z3906⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4029,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3323⟩,⟨Z425,(R u32 Z1394 32),(R u47 Z2399 47),Z3589⟩,⟨Z625,(R u32 Z1590 32),(R u50 Z2766 50),Z3817⟩,⟨Z902,Z1880,Z2890,Z3934⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4084,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1126 7),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3376⟩,⟨(R Z500 u27 27),Z1439,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3633⟩,⟨(R u70 Z679 70),(R u65 Z1673 65),(R Z2805 u114 114),Z3854⟩,⟨Z954,(R u6 Z1921 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3959⟩⟩,⟨⟨⟨(R u7 Z286 7),Z4127,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1172 32),(R u47 Z2287 47),Z3433⟩,⟨Z548,(R u32 Z1484 32),(R u100 Z2679 100),Z3708⟩,⟨(R u32 Z751 32),(R Z1768 u36 36),Z2824,Z3879⟩,⟨Z999,(R u7 Z1968 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4011,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R Z2061 u112 112),Z3292⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4162,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R (R u90 Z1321 90) u122 122),(R u48 (R u47 Z2383 47) 48),Z3510⟩,⟨Z599,Z1549,(R u113 Z2739 113),Z3783⟩,⟨(R u113 (R u65 Z837 65) 113),(R u100 Z1847 100),Z2857,Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4037,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R (R Z2164 u105 105) u122 122),Z3333⟩,⟨(R u90 Z450 90),(R u91 (R u90 Z1405 90) 91),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3603⟩,⟨(R Z632 u69 69),(R (R u32 Z1609 32) u64 64),Z2777,Z3825⟩,⟨(R Z924 u27 27),Z1886,Z2899,Z3938⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4088,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1132,(R u100 Z2251 100),Z3384⟩,⟨(R u91 Z506 91),(R Z1451 u61 61),(R (R Z2617 u49 49) u52 52),Z3644⟩,⟨(R u47 (R u7 Z695 7) 47),(R u113 (R u65 Z1685 65) 113),Z2809,Z3861⟩,⟨(R Z973 u52 52),(R u70 Z1940 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z3967⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4131,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1186,(R (R (R Z2325 u105 105) u111 111) u125 125),Z3441⟩,⟨(R Z552 u44 44),(R u32 Z1497 32),(R u100 Z2690 100),Z3716⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1778 100),Z2834,Z3883⟩,⟨Z1003,(R u7 Z1977 7),Z3198,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4015,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u57 Z2074 57),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R u1 Z373 1),Z4166,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u48 (R u47 Z2387 47) 48),Z3524⟩,⟨Z609,(R u91 Z1572 91),(R u50 Z2754 50),Z3789⟩,⟨(R u50 Z858 50),(R u100 Z1851 100),Z2863,Z3922⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4043,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1105,(R (R Z2168 u105 105) u122 122),Z3341⟩,⟨(R u90 Z459 90),(R u90 Z1415 90),(R u121 (R u113 Z2531 113) 121),Z3614⟩,⟨(R u6 Z650 6),(R (R u32 Z1613 32) u64 64),Z2787,Z3829⟩,⟨(R u91 Z933 91),Z1895,Z2906,Z3943⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4117,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1150 71),(R u100 Z2258 100),Z3390⟩,⟨Z513,Z1468,(R u113 Z2624 113),Z3663⟩,⟨(R u71 Z717 71),(R u50 Z1710 50),Z2813,Z3866⟩,⟨Z981,(R u70 Z1947 70),Z3098,Z3971⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4137,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1210 u96 96),Z2360,Z3456⟩,⟨Z557,(R u90 Z1514 90),(R Z2695 u114 114),Z3754⟩,⟨(R u1 Z795 1),Z1789,Z2838,Z3897⟩,⟨Z1019,(R u71 Z1994 71),(R (R Z3206 u122 122) u125 125),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4004,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1034,Z2011,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z315,Z4155,Z315,Z315⟩,(R (R Z1237 u26 26) u27 27),Z2372,Z3491⟩,⟨Z575,(R Z1531 u96 96),(R (R Z2725 u49 49) u61 61),Z3762⟩,⟨(R u1 Z809 1),(R u100 Z1832 100),Z2846,Z3903⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4026,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3319⟩,⟨(R u65 Z405 65),Z1375,(R u47 Z2393 47),Z3555⟩,⟨Z618,(R u91 Z1579 91),(R u50 Z2760 50),Z3810⟩,⟨(R u90 Z882 90),(R Z1874 u5 5),(R Z2883 u64 64),Z3931⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4079,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1120 7),(R (R Z2194 u44 44) u59 59),Z3372⟩,⟨Z478,Z1429,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3620⟩,⟨(R u70 Z674 70),(R u1 Z1655 1),(R Z2801 u114 114),Z3835⟩,⟨Z951,(R u6 Z1912 6),(R u57 Z2928 57),Z3952⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4122,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1158,(R u100 Z2269 100),Z3422⟩,⟨Z528,(R (R Z1480 u89 89) u125 125),Z2639,Z3690⟩,⟨Z739,Z1746,Z2820,Z3876⟩,⟨Z994,Z1958,Z3158,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4008,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R u100 Z2038 100),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4159,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R Z2378 u112 112),Z3501⟩,⟨Z579,(R u32 Z1538 32),(R u113 Z2732 113),Z3778⟩,⟨(R u113 (R u65 Z828 65) 113),(R u100 Z1839 100),Z2853,Z3911⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4030,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z2154,Z3327⟩,⟨Z428,Z1395,(R u47 Z2401 47),Z3591⟩,⟨(R Z627 u69 69),(R u32 Z1599 32),Z2768,Z3820⟩,⟨Z905,Z1881,Z2891,Z3935⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4085,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R (R Z2220 u105 105) u123 123),Z3378⟩,⟨Z501,Z1442,Z2594,Z3635⟩,⟨Z682,(R u113 (R u65 Z1676 65) 113),Z2806,Z3858⟩,⟨Z957,(R u6 Z1924 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4128,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1174 32),(R (R Z2301 u46 46) u61 61),Z3434⟩,⟨(R Z549 u44 44),(R u32 Z1485 32),(R u100 Z2681 100),Z3710⟩,⟨(R u48 Z752 48),(R u100 Z1773 100),Z2829,Z3880⟩,⟨Z1000,(R u7 Z1971 7),(R (R (R Z3182 u46 46) u61 61) u64 64),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4012,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,(R u57 Z2067 57),Z3295⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4163,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 Z1353 91),(R u48 (R u47 Z2384 47) 48),Z3512⟩,⟨(R Z601 u5 5),Z1550,(R u113 Z2745 113),Z3784⟩,⟨Z845,(R u100 Z1848 100),Z2858,Z3919⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1100 70),(R Z2165 u105 105),Z3335⟩,⟨Z451,(R u91 Z1409 91),(R u121 (R u113 Z2525 113) 121),Z3610⟩,⟨Z633,(R (R u32 Z1610 32) u64 64),Z2781,Z3826⟩,⟨(R u91 Z926 91),Z1889,Z2900,Z3940⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4089,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u71 Z1144 71),Z2252,Z3385⟩,⟨Z507,(R Z1452 u61 61),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3645⟩,⟨(R u47 (R u7 Z701 7) 47),Z1693,Z2810,Z3862⟩,⟨(R Z975 u52 52),(R u70 Z1941 70),Z3095,Z3968⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4134,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1193,(R (R Z2326 u111 111) u125 125),Z3443⟩,⟨(R Z553 u44 44),(R Z1506 u26 26),Z2691,Z3718⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1780 100),Z2835,Z3884⟩,⟨Z1004,(R u47 (R u7 Z1978 7) 47),Z3199,Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4018,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),(R u57 Z2076 57),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u1 Z376 1),Z4167,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u48 (R u47 Z2388 47) 48),Z3531⟩,⟨Z610,(R u91 Z1573 91),Z2755,Z3801⟩,⟨(R Z866 u26 26),Z1852,Z2869,Z3927⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4044,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1110,(R Z2169 u122 122),Z3351⟩,⟨(R u90 Z463 90),(R u90 Z1416 90),(R u121 (R u113 Z2532 113) 121),Z3615⟩,⟨(R Z656 u46 46),Z1640,Z2788,Z3830⟩,⟨(R u91 Z935 91),(R Z1900 u69 69),Z2908,Z3944⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4118,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1152 71),Z2259,Z3412⟩,⟨(R u91 Z516 91),(R (R Z1476 u89 89) u125 125),Z2626,Z3665⟩,⟨(R u71 Z720 71),(R Z1715 u36 36),Z2815,Z3868⟩,⟨Z986,(R u70 Z1949 70),(R (R Z3099 u122 122) u123 123),Z3972⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4138,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1213 u96 96),Z2361,Z3477⟩,⟨Z561,Z1516,Z2700,Z3756⟩,⟨(R u1 Z798 1),Z1798,Z2839,Z3898⟩,⟨Z1022,(R u71 Z1997 71),(R (R Z3207 u122 122) u125 125),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4005,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1035,(R u48 Z2019 48),Z3246⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4156,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u90 Z1307 90),Z2374,Z3495⟩,⟨Z576,Z1534,(R (R Z2726 u49 49) u61 61),Z3763⟩,⟨(R Z814 u49 49),(R u100 Z1833 100),Z2847,Z3904⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4027,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3320⟩,⟨(R (R Z417 u89 89) u105 105),(R u32 Z1392 32),(R u47 Z2394 47),Z3557⟩,⟨Z619,(R Z1584 u96 96),(R u50 Z2764 50),Z3811⟩,⟨(R Z894 u114 114),(R Z1875 u5 5),(R (R Z2884 u52 52) u64 64),Z3932⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4080,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u7 Z1122 7),Z2205,Z3373⟩,⟨Z481,Z1430,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3629⟩,⟨(R u70 Z676 70),(R Z1661 u49 49),(R Z2802 u114 114),Z3837⟩,⟨Z952,(R u6 Z1915 6),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z3957⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4123,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1163,(R Z2272 u112 112),Z3425⟩,⟨Z530,Z1481,(R Z2645 u123 123),Z3696⟩,⟨(R u32 Z745 32),Z1760,Z2821,Z3877⟩,⟨Z995,(R u7 Z1962 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4009,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R u100 Z2043 100),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4160,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R Z2379 u112 112),Z3505⟩,⟨Z580,(R u32 Z1543 32),(R u113 Z2733 113),Z3780⟩,⟨(R u65 Z830 65),(R u100 Z1841 100),Z2854,Z3912⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4031,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),Z2156,Z3328⟩,⟨Z434,(R u91 (R u90 Z1403 90) 91),(R u47 Z2408 47),Z3598⟩,⟨(R Z628 u69 69),(R u32 Z1601 32),(R u50 Z2770 50),Z3823⟩,⟨Z911,Z1883,Z2893,Z3936⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4086,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R (R Z2221 u111 111) u123 123),Z3380⟩,⟨(R u91 Z503 91),Z1445,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3641⟩,⟨Z686,(R u65 Z1679 65),Z2807,Z3859⟩,⟨Z962,(R u70 Z1935 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4129,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1178 32),Z2311,Z3436⟩,⟨(R Z550 u44 44),Z1491,Z2682,Z3712⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1774 100),Z2830,Z3881⟩,⟨Z1001,(R u47 (R u7 Z1973 7) 47),(R (R (R Z3183 u46 46) u58 58) u61 61),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),(R u57 Z2070 57),Z3301⟩,⟨⟨Z368,Z4164,Z368,Z368⟩,(R u91 Z1354 91),(R u48 (R u47 Z2385 47) 48),Z3519⟩,⟨(R Z602 u5 5),(R Z1560 u27 27),(R Z2750 u125 125),Z3786⟩,⟨(R u50 Z849 50),(R u100 Z1849 100),Z2859,Z3920⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4039,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1102 70),(R (R Z2166 u105 105) u122 122),Z3337⟩,⟨(R u90 Z453 90),(R u91 Z1410 91),(R u121 (R u113 Z2528 113) 121),Z3611⟩,⟨(R u6 Z644 6),(R (R u32 Z1611 32) u64 64),Z2782,Z3827⟩,⟨(R u91 Z929 91),Z1890,Z2902,Z3941⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4113,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1146 71),Z2253,Z3386⟩,⟨(R u91 Z510 91),Z1457,(R (R Z2620 u49 49) u59 59),Z3651⟩,⟨(R u47 (R u7 Z704 7) 47),Z1698,Z2811,Z3863⟩,⟨(R Z976 u52 52),(R u70 Z1944 70),Z3096,Z3969⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4135,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R (R Z2327 u105 105) u125 125),Z3446⟩,⟨Z555,(R u90 Z1512 90),(R u100 Z2692 100),Z3721⟩,⟨(R (R Z791 u96 96) u112 112),Z1783,Z2836,Z3886⟩,⟨Z1006,(R u71 Z1988 71),Z3200,Z3993⟩⟩⟩,⟨⟨⟨⟨Z35,Z4021,Z35,Z35⟩,(R u6 Z1073 6),(R u57 Z2080 57),(R (R Z3316 u96 96) u112 112)⟩,⟨(R u1 Z385 1),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u48 (R u47 Z2389 47) 48),Z3539⟩,⟨Z612,Z1575,Z2757,Z3803⟩,⟨Z872,Z1860,Z2875,Z3928⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4045,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1113 7),Z2170,Z3352⟩,⟨(R u90 Z466 90),(R u90 Z1417 90),(R (R u113 Z2537 113) u114 114),Z3616⟩,⟨(R u70 Z664 70),(R u1 Z1644 1),Z2793,Z3831⟩,⟨(R u91 Z939 91),(R Z1901 u69 69),Z2909,Z3945⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4119,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1153 71),(R u100 Z2263 100),Z3413⟩,⟨(R u91 Z519 91),(R (R Z1477 u89 89) u125 125),(R u113 Z2632 113),Z3668⟩,⟨(R u71 Z723 71),(R u100 Z1721 100),Z2817,Z3873⟩,⟨Z988,(R u70 Z1950 70),(R (R Z3100 u122 122) u123 123),Z3973⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4139,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1214 u96 96),Z2362,Z3486⟩,⟨Z567,Z1517,Z2703,Z3757⟩,⟨(R u1 Z800 1),(R u100 Z1827 100),Z2840,Z3900⟩,⟨(R Z1025 u5 5),(R u71 Z2000 71),(R (R Z3209 u122 122) u125 125),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4006,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u48 Z2025 48),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4157,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u90 Z1312 90),(R Z2376 u112 112),Z3496⟩,⟨Z577,(R u32 Z1536 32),(R u113 Z2727 113),Z3775⟩,⟨(R u65 Z821 65),(R u100 Z1834 100),Z2849,Z3905⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4028,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R (R Z2141 u44 44) u58 58),Z3321⟩,⟨Z421,(R u32 Z1393 32),(R u47 Z2398 47),Z3559⟩,⟨Z622,(R u32 Z1589 32),(R u50 Z2765 50),Z3816⟩,⟨Z898,(R Z1876 u5 5),(R (R Z2885 u52 52) u64 64),Z3933⟩⟩,⟨⟨⟨Z188,Z4081,Z188,Z188⟩,(R u7 Z1124 7),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3375⟩,⟨(R Z495 u27 27),Z1433,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3632⟩,⟨(R u70 Z677 70),(R u65 Z1670 65),(R Z2804 u114 114),Z3839⟩,⟨Z953,(R u6 Z1918 6),Z3052,Z3958⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4126,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1168 32),Z2276,Z3427⟩,⟨Z532,(R u32 Z1483 32),Z2678,Z3707⟩,⟨(R u48 (R u32 Z749 32) 48),Z1763,Z2823,Z3878⟩,⟨Z998,(R u47 (R u7 Z1967 7) 47),(R (R (R Z3180 u58 58) u61 61) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R u100 Z2049 100),Z3291⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4161,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2381 u112 112),Z3509⟩,⟨Z590,(R u32 Z1544 32),(R u113 Z2738 113),Z3782⟩,⟨(R u113 (R u65 Z834 65) 113),(R u100 Z1846 100),Z2855,Z3917⟩⟩,⟨⟨⟨Z88,Z4034,Z88,Z88⟩,(R u70 Z1095 70),Z2161,Z3331⟩,⟨(R Z442 u26 26),(R u91 (R u90 Z1404 90) 91),(R u48 (R u47 Z2444 47) 48),Z3602⟩,⟨(R Z630 u69 69),(R u32 Z1608 32),(R u50 Z2771 50),Z3824⟩,⟨(R Z919 u27 27),Z1884,Z2896,Z3937⟩⟩,⟨⟨⟨(R u6 Z259 6),Z4087,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1130 7),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3382⟩,⟨Z504,(R Z1450 u61 61),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3642⟩,⟨(R u7 Z694 7),(R u113 (R u65 Z1682 65) 113),Z2808,Z3860⟩,⟨Z963,(R u70 Z1938 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3962⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4130,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1181 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3437⟩,⟨(R Z551 u44 44),(R u32 Z1496 32),(R u100 Z2683 100),Z3713⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1777 100),Z2833,Z3882⟩,⟨Z1002,(R u47 (R u7 Z1976 7) 47),(R (R (R Z3184 u46 46) u58 58) u64 64),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),(R u57 Z2072 57),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u1 Z370 1),Z4165,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u91 Z1365 91),(R u48 (R u47 Z2386 47) 48),Z3521⟩,⟨Z607,(R u91 Z1571 91),Z2753,Z3787⟩,⟨(R u50 Z852 50),(R u100 Z1850 100),Z2862,Z3921⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1103 70),(R (R Z2167 u105 105) u122 122),Z3339⟩,⟨(R u90 Z457 90),(R u91 Z1411 91),(R u121 (R u113 Z2529 113) 121),Z3613⟩,⟨(R u6 Z647 6),(R (R u32 Z1612 32) u64 64),Z2783,Z3828⟩,⟨Z931,Z1892,Z2903,Z3942⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4114,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),(R u100 Z2257 100),Z3388⟩,⟨(R u91 Z512 91),Z1462,(R u113 Z2623 113),Z3661⟩,⟨(R u47 (R u7 Z706 7) 47),(R u50 Z1701 50),Z2812,Z3864⟩,⟨(R Z977 u52 52),(R u70 Z1946 70),Z3097,Z3970⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4136,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R (R (R Z2328 u105 105) u111 111) u125 125),Z3454⟩,⟨Z556,(R u90 Z1513 90),(R u100 Z2693 100),Z3735⟩,⟨Z792,Z1786,Z2837,Z3896⟩,⟨Z1013,(R u71 Z1991 71),(R (R Z3205 u122 122) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4022,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),Z2117,Z3317⟩,⟨(R u65 Z396 65),(R (R u91 Z1373 91) u123 123),(R u48 (R u47 Z2390 47) 48),Z3545⟩,⟨Z613,Z1576,(R u50 Z2758 50),Z3805⟩,⟨(R u90 Z873 90),Z1866,(R (R Z2880 u52 52) u64 64),Z3929⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4046,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1116 7),(R u47 Z2181 47),Z3353⟩,⟨Z469,Z1421,(R u50 Z2560 50),Z3617⟩,⟨(R u70 Z667 70),(R u1 Z1647 1),Z2794,Z3832⟩,⟨(R u91 Z942 91),Z1905,Z2910,Z3946⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4120,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1155 71),(R u100 Z2264 100),Z3415⟩,⟨Z522,(R Z1478 u125 125),(R u113 Z2633 113),Z3670⟩,⟨(R u71 Z726 71),(R u100 Z1730 100),Z2818,Z3874⟩,⟨Z989,(R u70 Z1951 70),(R (R Z3101 u122 122) u123 123),Z3974⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4153,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1234 57),Z2363,Z3488⟩,⟨Z569,(R u90 Z1525 90),(R (R Z2721 u49 49) u61 61),Z3759⟩,⟨(R u1 Z804 1),(R u100 Z1828 100),Z2841,Z3901⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z3211,Z3998⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
