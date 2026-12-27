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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 16108044400) (lf 141838207991812) (lf 141838207991812)) (lf 7449600047) (lf 186922681532436) (lf 3277089)) (node (lf 10403094675) (lf 136901614182553) (lf 121510733455565) (lf 3391845)) (node (lf 50031738724379) (lf 4228358193) (lf 139104127639725) (lf 16912523388)) (node (lf 3557138469) (lf 120410282221763) (lf 1153058409375531192) (lf 136350717116456))) (node (node (lf 73735) (lf 91882494582086001678942224) (lf 118761685926038) (lf 3391797)) (node (lf 83417800140907063963435012) (lf 105015911211163) (lf 14832836817) (lf 3424633)) (node (lf 1286173) (lf 1613893) (lf 132507192058031) (lf 14362402902)) (node (lf 1384489) (lf 13758980293) (lf 17114710206) (lf 119858981978166))) (node (node (lf 1286289) (lf 169328817643540) (lf 136903762026697) (lf 3375425)) (node (lf 47830836387863) (lf 4094074909) (lf 131407143297191) (lf 1089543)) (node (lf 12684861589) (lf 127007083520195) (lf 202317723713584) (lf 12482723857)) (node (lf 1400875) (lf 14027448523) (lf 3227907) (lf 17047175226))) (node (node (lf 1695919) (lf 101717107957927) (lf 990912328639266970) (lf 3391829)) (node (lf 18143619768341) (lf 1135011022027194524) (lf 136904835670185) (lf 13422362629)) (node (lf 12819112095) (lf 119311039013063) (lf 1728691) (lf 92369177608216)) (node (lf 15906218155) (lf 16174948553) (lf 3162383) (lf 15705227350)))) (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (lf 11745452199) (lf 990910679573217476) (lf 3309863)) (node (lf 12013723795) (lf 1116994424628641944) (lf 139103053766813) (lf 3539301)) (node (lf 10404368998033204142098) (lf 175926021685296) (lf 1135039063399415980) (lf 10201653272)) (node (lf 98967322140804) (lf 129206509461699) (lf 208915598639164) (lf 102266661453876))) (node (node (lf 1122439) (lf 797232803100295312) (lf 14564384981) (lf 3522869)) (node (lf 117108525670547) (lf 855787295844155546) (lf 17248788641) (lf 3539321)) (node (lf 4093911069) (lf 5704884293) (lf 131407411994831) (lf 1917063)) (node (lf 1333091880732508168) (lf 14832771277) (lf 141304358969585) (lf 136351656640566))) (node (node (lf 1679493) (lf 6936804533563976614036) (lf 16711884953) (lf 3547567)) (node (lf 47832447049751) (lf 68723570810925) (lf 127558852591782) (lf 1089553)) (node (lf 1302559) (lf 127008023044291) (lf 132507192107217) (lf 14362484822)) (node (lf 129205167038635) (lf 16040714443) (lf 3449251) (lf 136352864600136))) (node (node (lf 270353) (lf 828762948696850582) (lf 68725718605909) (lf 3539285)) (node (lf 1261025489527685128) (lf 4228341791) (lf 1117020816129196200) (lf 14362001413)) (node (lf 855771900802187414) (lf 128107668906181) (lf 3080313) (lf 15704719384)) (node (lf 12684992677) (lf 14295916739) (lf 3293455) (lf 17047404630)))) (node (node (node (node (lf 73733) (lf 17047683192) (lf 73733) (lf 73733)) (lf 16040452263) (lf 990909030104334484) (lf 3457321)) (node (lf 1220629) (lf 1414164371881812010) (lf 16980353229) (lf 3342703)) (node (lf 120409073885339) (lf 175925887369248) (lf 1957999) (lf 12214919222)) (node (lf 1324083581899038726) (lf 1053955576194228418) (lf 140754468831420) (lf 15436513332))) (node (node (lf 40134926082057) (lf 12148170899) (lf 14564384969) (lf 3473719)) (node (lf 117110136348821) (lf 4094124085) (lf 140752254075040) (lf 3391869)) (node (lf 6241624093) (lf 117111747322053) (lf 140203773452495) (lf 16912449543)) (node (lf 97318121824393) (lf 15906611405) (lf 17249050873) (lf 116560715481146))) (node (node (lf 918828892453732484) (lf 846776247694688404) (lf 51133398212635) (lf 3424585)) (node (lf 118209782161559) (lf 103916399665309) (lf 132506789404873) (lf 11274616837)) (node (lf 6375612447) (lf 1646665) (lf 132507057660081) (lf 16107044881)) (node (lf 1417261) (lf 62127843434569) (lf 3383707) (lf 119860995244116))) (node (node (lf 1319057) (lf 101717107974297) (lf 68725718556749) (lf 3359067)) (node (lf 88520954912905) (lf 105015911309471) (lf 130857723322538) (lf 1884165)) (node (lf 10625473221738958618640) (lf 8560226109437932765320) (lf 141303956185305) (lf 17046896664)) (node (lf 1433647) (lf 14430134419) (lf 3195157) (lf 136354072559706)))) (node (node (node (lf 1122437) (lf 7583703087) (lf 188022797295686) (lf 3309867)) (node (lf 29139004497941) (lf 105016045559963) (lf 9298154428528259072156) (lf 3482023)) (node (lf 120409073868947) (lf 13624729795) (lf 132507192090831) (lf 13422878792)) (node (lf 127005875314855) (lf 5436448837) (lf 17181958382) (lf 138550545711156))) (node (node (lf 6198790635083801870468) (lf 837769598330101906) (lf 136903762043033) (lf 3391803)) (node (lf 1237015) (lf 33539064504349) (lf 565285) (lf 3539325)) (node (lf 14832345243) (lf 954875284611965060) (lf 9372026984762097385646) (lf 10201735192)) (node (lf 8560081976655523119240) (lf 7449747535) (lf 3162371) (lf 15704997946))) (node (node (lf 1433735) (lf 170428463505446) (lf 1558297154224209946) (lf 3178833)) (node (lf 7895918115861830975622) (lf 139100905971885) (lf 128108608430249) (lf 12214255621)) (node (lf 6375596055) (lf 1477220814650114056) (lf 8892402629997261095088) (lf 16912449553)) (node (lf 4094009381) (lf 132505178595529) (lf 3195149) (lf 136353669906516))) (node (node (lf 1812111379) (lf 136901614297241) (lf 14832853205) (lf 3162463)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 139104396091627) (lf 16107217008)) (node (lf 725166411895472272) (lf 50033081294923) (lf 140754200363224) (lf 116559507521576)) (node (lf 7449485359) (lf 1744981) (lf 3244315) (lf 16108011632))))) (node (node (node (node (node (lf 1204357) (lf 16644915320) (lf 1204357) (lf 1204357)) (lf 11879702695) (lf 1531274456545656852) (lf 3227941)) (node (lf 12013707411) (lf 833265998702641304) (lf 139103053766869) (lf 3424613)) (node (lf 50031738740763) (lf 4228358177) (lf 139104396091597) (lf 2080773)) (node (lf 10773132750418941878276) (lf 129206375243971) (lf 2072701) (lf 138549740404776))) (node (node (lf 188423) (lf 132503030849709) (lf 972895731106496662) (lf 3424565)) (node (lf 86321931657363) (lf 102816351084699) (lf 17248788697) (lf 3449251)) (node (lf 2214830107) (lf 46734412161093) (lf 140203907735759) (lf 14630838362)) (node (lf 26940786663461) (lf 14832738507) (lf 141304359002361) (lf 15436529718))) (node (node (lf 1679505) (lf 169328347742228) (lf 136903762026649) (lf 3408193)) (node (lf 47832447000599) (lf 8389107765) (lf 130857454854342) (lf 1106053)) (node (lf 14832345237) (lf 127007486189767) (lf 1657386792661942320) (lf 12483436602)) (node (lf 163830319906859) (lf 14027448519) (lf 3293443) (lf 116561655005256))) (node (node (lf 927837191354318982) (lf 105015642742935) (lf 120410617757850) (lf 3424597)) (node (lf 18143619768329) (lf 1564735) (lf 1117024664621465800) (lf 13422862408)) (node (lf 10671579287) (lf 128107132035271) (lf 1720498) (lf 102264782405656)) (node (lf 11879686309) (lf 8855378520966094717072) (lf 3211535) (lf 131955757547606)))) (node (node (node (node (lf 1597587) (lf 138554572243056) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 8117540287063797563540) (lf 3326247)) (node (lf 12013756563) (lf 1116994424494424216) (lf 14832804045) (lf 3162479)) (node (lf 102815008792731) (lf 175926021685280) (lf 1080994218401956012) (lf 11275395112)) (node (lf 98967590576260) (lf 129207314800843) (lf 208915598639164) (lf 116560312827956))) (node (node (lf 1237127) (lf 1080961229026328720) (lf 119311441764553) (lf 3359031)) (node (lf 117110136283283) (lf 846779546229620890) (lf 17248755873) (lf 3187075)) (node (lf 6241394717) (lf 11953868503918762827780) (lf 131407411994799) (lf 16107233392)) (node (lf 1333091880732491784) (lf 15906513101) (lf 17249067257) (lf 138550679928886))) (node (node (lf 1417373) (lf 846777897163571364) (lf 136903761928345) (lf 3195205)) (node (lf 118207768879251) (lf 68723570810909) (lf 1071984270166769830) (lf 1187973)) (node (lf 2214846491) (lf 127008023109831) (lf 132507192074449) (lf 1884177)) (node (lf 129205167055019) (lf 16040714439) (lf 3482023) (lf 138551887888456))) (node (node (lf 401425) (lf 855785096552431766) (lf 51133398294557) (lf 3359063)) (node (lf 1261025489527668744) (lf 4228309039) (lf 1117024664621220008) (lf 14362386518)) (node (lf 1318945) (lf 128107668971721) (lf 3080313) (lf 131951596797976)) (node (lf 15906218149) (lf 14295916691) (lf 3326223) (lf 15436824666)))) (node (node (node (node (lf 172037) (lf 17047715964) (lf 172037) (lf 172037)) (lf 16040583343) (lf 990910679573102740) (lf 3506473)) (node (lf 29138736029715) (lf 1414164371881811994) (lf 16980353181) (lf 3408241)) (node (lf 102815008776339) (lf 13356277955) (lf 201218077605934) (lf 12482723847)) (node (lf 1324087980348203014) (lf 1053962173398221003) (lf 140754468700348) (lf 15704948788))) (node (node (lf 79790579942186610048679940) (lf 12550856883) (lf 16711885015) (lf 3506487)) (node (lf 6641530511650192507012) (lf 4094124077) (lf 140752254009504) (lf 3416479)) (node (lf 10805813403) (lf 918844288368394372) (lf 140203773452463) (lf 16912539772)) (node (lf 101716168335497) (lf 1695823) (lf 17249050865) (lf 117660227125306))) (node (node (lf 385055) (lf 846777897163456660) (lf 1558297154291458122) (lf 3457353)) (node (lf 118208171532435) (lf 139100906021045) (lf 132506789404841) (lf 11275378728)) (node (lf 2080595991) (lf 40136939708425) (lf 141303419117745) (lf 16107315312)) (node (lf 3288703019) (lf 62127843418185) (lf 3211529) (lf 15436775508))) (node (node (lf 1450129) (lf 136901614297269) (lf 68725718556701) (lf 3391835)) (node (lf 101715631349909) (lf 140200551866551) (lf 1071986469458493610) (lf 1884293)) (node (lf 10805829789) (lf 8560262138234951729288) (lf 141303956185273) (lf 100066832859176)) (node (lf 3288719403) (lf 14698569923) (lf 3473689) (lf 138553095848026)))) (node (node (node (lf 1220741) (lf 3288703017) (lf 188022797295638) (lf 3211569)) (node (lf 46731190542357) (lf 103916399648923) (lf 52232909938767) (lf 3252619)) (node (lf 837756402579759250) (lf 14161600707) (lf 132507192090799) (lf 14227767303)) (node (lf 127005875364007) (lf 6241787981) (lf 140754603065534) (lf 17047126068))) (node (node (lf 7379382255801213173892) (lf 1482805) (lf 14564368585) (lf 3522875)) (node (lf 30238247673875) (lf 68723570860085) (lf 23891312676) (lf 3383707)) (node (lf 10805813397) (lf 1630279) (lf 1974385) (lf 11275477032)) (node (lf 8560118005452542083208) (lf 6375989319) (lf 3187075) (lf 131953878499386))) (node (node (lf 1695879) (lf 170428463505430) (lf 120960977617098) (lf 3211601)) (node (lf 7896026202252887867526) (lf 139100905971869) (lf 136905372803273) (lf 12214902838)) (node (lf 6375858207) (lf 1477224663142154248) (lf 9445818464107209818288) (lf 16912621692)) (node (lf 11879686315) (lf 16174948559) (lf 3244301) (lf 138552693194836))) (node (node (lf 1812127763) (lf 101716973658265) (lf 14832853197) (lf 3318163)) (node (lf 7969822186296669536392) (lf 140200551833759) (lf 132507057873101) (lf 16643981317)) (node (lf 1351717) (lf 181424653697099) (lf 140754200363192) (lf 119858042454056)) (node (lf 3154468903) (lf 51132995510293) (lf 3277083) (lf 16644882552))))) (node (node (node (node (node (lf 1597573) (lf 16913350780) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 1531274456545656852) (lf 3211559)) (node (lf 14161191059) (lf 1116994424628740264) (lf 121510733455517) (lf 3457381)) (node (lf 50031738707987) (lf 4228259873) (lf 139104396091565) (lf 2080901)) (node (lf 99517413531813) (lf 129207314784459) (lf 25502392412) (lf 17047027752))) (node (node (lf 319495) (lf 132503030849705) (lf 118761685827734) (lf 3473717)) (node (lf 99516071190675) (lf 855787295844221098) (lf 14832836769) (lf 3473785)) (node (lf 1946378261) (lf 5167980613) (lf 140203907735727) (lf 1884167)) (node (lf 1333091880732508196) (lf 15906480331) (lf 141304359002353) (lf 15704965174))) (node (node (lf 1286277) (lf 1387141674136010772) (lf 16711885001) (lf 3440961)) (node (lf 30238650327059) (lf 8389107757) (lf 130857454854310) (lf 139269)) (node (lf 14832607389) (lf 127008023060679) (lf 202317723467824) (lf 13422960712)) (node (lf 102816082665643) (lf 16040730831) (lf 3350935) (lf 15436677192))) (node (node (lf 1187857) (lf 855785096552530086) (lf 1810525) (lf 3473749)) (node (lf 1261025489527685140) (lf 4228341815) (lf 1117024664621465768) (lf 14227767301)) (node (lf 12819095707) (lf 128107668906183) (lf 3080313) (lf 116558433779736)) (node (lf 12685025453) (lf 14430150867) (lf 3244303) (lf 136353804124246)))) (node (node (node (node (lf 106662426886276) (lf 17047617648) (lf 106662426886276) (lf 106662426886276)) (lf 16040452267) (lf 990910679573217428) (lf 3408169)) (node (lf 14161240211) (lf 1531963) (lf 16980353237) (lf 3211631)) (node (lf 120407194837147) (lf 1441185969645944864) (lf 1135037413930401964) (lf 12080701492)) (node (lf 1368103) (lf 129207314768067) (lf 141304224653501) (lf 117659824472116))) (node (node (lf 1368199) (lf 12282405043) (lf 136903762043093) (lf 3408183)) (node (lf 117108525703317) (lf 855786745484361882) (lf 140752254075088) (lf 3219847)) (node (lf 4093878293) (lf 117111478853827) (lf 140203773485263) (lf 16643981319)) (node (lf 97318121824421) (lf 14832738501) (lf 17249067249) (lf 17047142454))) (node (node (lf 1679517) (lf 846777897163571348) (lf 1794139) (lf 3227973)) (node (lf 100615985504407) (lf 95509714816837451367415836) (lf 130857387475110) (lf 10200743941)) (node (lf 2214846487) (lf 7896134315035445444742) (lf 132507057856721) (lf 1884305)) (node (lf 102266259734699) (lf 1071971074416656582) (lf 3514795) (lf 17047289928))) (node (node (lf 663569) (lf 855784546461073558) (lf 68725718605901) (lf 3424599)) (node (lf 101715631349911) (lf 4228309023) (lf 131407546245323) (lf 14630469637)) (node (lf 2214846489) (lf 128107132035209) (lf 3080313) (lf 136349643374616)) (node (lf 15906349229) (lf 14698602707) (lf 3358995) (lf 15705260122)))) (node (node (node (lf 303109) (lf 1450033) (lf 1761367) (lf 3162411)) (node (lf 46730922074131) (lf 1414163272302936090) (lf 139103053717709) (lf 3441009)) (node (lf 120407194820755) (lf 13624713411) (lf 132507192090855) (lf 12483354682)) (node (lf 100617059377319) (lf 1679437) (lf 1153060608667254972) (lf 131953475846196))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 14564384921) (lf 3522871)) (node (lf 7822122132367603810436) (lf 4094124061) (lf 140751985574048) (lf 3441021)) (node (lf 10537361557) (lf 954873085387358340) (lf 8855513644349823500462) (lf 2080775)) (node (lf 128105521160357) (lf 5436465223) (lf 17249018097) (lf 119859250413626))) (node (node (lf 9961593105864873607174) (lf 1499191) (lf 1558297154291458074) (lf 3490121)) (node (lf 118209782210711) (lf 139100906021037) (lf 136904835915977) (lf 12080021509)) (node (lf 6375596059) (lf 44535120437257) (lf 9445818464107210014928) (lf 16643981329)) (node (lf 3020251173) (lf 12396576851988690042896) (lf 3227913) (lf 15705210964))) (node (node (lf 1712273) (lf 101717107875993) (lf 12839352759550854397980) (lf 3277149)) (node (lf 119309428072601) (lf 140200551866543) (lf 129758144315562) (lf 1917061)) (node (lf 10805829785) (lf 8560262142083443769480) (lf 141303956054201) (lf 102265856147496)) (node (lf 3288719399) (lf 14698569875) (lf 3490073) (lf 17047437402)))) (node (node (node (lf 1351813) (lf 7583703085) (lf 188022327394326) (lf 3244337)) (node (lf 46732801155093) (lf 105015911276715) (lf 52232909938719) (lf 3375481)) (node (lf 981871590655615122) (lf 14161633475) (lf 140203907735783) (lf 14228185172)) (node (lf 819750800968704134) (lf 6241755205) (lf 17181958334) (lf 102266795671606))) (node (node (lf 7379454313395251101828) (lf 33538661720085) (lf 16711885013) (lf 3277117)) (node (lf 47830433718291) (lf 68723570860077) (lf 131407277777095) (lf 57349)) (node (lf 12684894365) (lf 47834058006599) (lf 62129856716849) (lf 12080783412)) (node (lf 8560118009301034123400) (lf 7449731143) (lf 3195139) (lf 136351925076026))) (node (node (lf 1433759) (lf 170427993604118) (lf 120960977617050) (lf 3342673)) (node (lf 7896026205551422750854) (lf 851282596235411612) (lf 136905372803241) (lf 12482723845)) (node (lf 10805829787) (lf 1477224663142137864) (lf 9445818464106941382832) (lf 2080785)) (node (lf 11611234469) (lf 14027432137) (lf 3260685) (lf 17047388244))) (node (node (lf 1234000593027235859) (lf 136901614280873) (lf 16980353243) (lf 3514795)) (node (lf 7969822190145161560200) (lf 860289795624386718) (lf 132507057873069) (lf 16644087928)) (node (lf 3020234789) (lf 120410416455883) (lf 140754200232120) (lf 15436415016)) (node (lf 4228243495) (lf 186923151433796) (lf 3178785) (lf 16913318012))))) (node (node (node (node (node (lf 1204359) (lf 2081002) (lf 1204359) (lf 1204359)) (lf 16040468655) (lf 121510330671253) (lf 3227943)) (node (lf 10403111059) (lf 1116994424628740248) (lf 139103053766861) (lf 3506533)) (node (lf 10404224882845128286226) (lf 1441185969645944864) (lf 1135039063399416012) (lf 1187847)) (node (lf 94569275629700) (lf 120410416439491) (lf 25502392380) (lf 100067638165556))) (node (node (lf 581639) (lf 132503030833321) (lf 118211594469526) (lf 3506485)) (node (lf 117108257235091) (lf 855787295844221082) (lf 17248788689) (lf 3506553)) (node (lf 2214830101) (lf 5704851525) (lf 140203773485287) (lf 1884295)) (node (lf 1333088032240467976) (lf 14027432133) (lf 17249067261) (lf 131953610063926))) (node (node (lf 1417349) (lf 103916265447603) (lf 14564270233) (lf 3522881)) (node (lf 47832446984211) (lf 8389107741) (lf 1071984270166769830) (lf 1187845)) (node (lf 8117414157133615939732) (lf 127007486173379) (lf 141303419363565) (lf 14228267092)) (node (lf 129204361732267) (lf 13893198023) (lf 3416479) (lf 15705112648))) (node (node (lf 139273) (lf 855785096552530070) (lf 51133398294605) (lf 3490133)) (node (lf 1261021641035644936) (lf 4228341807) (lf 1080992019110232232) (lf 14228168788)) (node (lf 12819095703) (lf 128107132035269) (lf 3080313) (lf 15436283928)) (node (lf 15906250925) (lf 14698586323) (lf 3260687) (lf 138552827412566)))) (node (node (node (node (lf 1089541) (lf 138555109113976) (lf 1089541) (lf 1089541)) (lf 12819226791) (lf 972894631594852500) (lf 3424553)) (node (lf 7748434236364146507923) (lf 11584834534455803985946) (lf 14832803997) (lf 3285391)) (node (lf 102814874558611) (lf 175926021586976) (lf 1135039063399170220) (lf 12214255623)) (node (lf 30239724216359) (lf 981897982156300482) (lf 140754468831452) (lf 119858847760436))) (node (node (lf 1630343) (lf 12550840499) (lf 119311441764505) (lf 3424567)) (node (lf 117110136316053) (lf 1548349) (lf 120960776274080) (lf 3375485)) (node (lf 6241361941) (lf 117111747289283) (lf 140203773485231) (lf 16644104312)) (node (lf 101716705222823) (lf 15906480325) (lf 141304224751857) (lf 109963645616186))) (node (node (lf 1679533) (lf 828761849185206420) (lf 52233044189211) (lf 3375433)) (node (lf 118208171548823) (lf 103916399665325) (lf 136905372803303) (lf 10201636888)) (node (lf 4228128799) (lf 8486430125394151096454) (lf 141303419347121) (lf 1917073)) (node (lf 128654538801323) (lf 1712209) (lf 3547567) (lf 117661971955796))) (node (node (lf 1187977) (lf 101717107974313) (lf 68725718605853) (lf 3490135)) (node (lf 119307817394327) (lf 105015911309487) (lf 130857723322570) (lf 14630821978)) (node (lf 2214830105) (lf 7969930299079227113608) (lf 3080313) (lf 138548666662936)) (node (lf 8707709976289488486564) (lf 14430134467) (lf 3178773) (lf 131956025983066)))) (node (node (node (lf 565253) (lf 3288719401) (lf 52232641372183) (lf 3260715)) (node (lf 46732801122323) (lf 1414164371814563866) (lf 139103053717661) (lf 3457393)) (node (lf 120409073901723) (lf 14161584323) (lf 140203907735787) (lf 13422362631)) (node (lf 127005338443943) (lf 5436448843) (lf 139104060407996) (lf 136351522422836))) (node (node (lf 110512261243017) (lf 12550824083) (lf 136903762043081) (lf 3359035)) (node (lf 7822230220957683957892) (lf 8389107771) (lf 1153042465383121056) (lf 3473789)) (node (lf 12684861595) (lf 954875284410613892) (lf 9372026984762365821102) (lf 2080903)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 1157564759124410608) (lf 15436562490))) (node (node (lf 1302663) (lf 1396149973036613654) (lf 1558296054712582170) (lf 3342667)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 136904835915945) (lf 12080685108)) (node (lf 4228112407) (lf 1477224663142154308) (lf 9445818464107210014896) (lf 16644186232)) (node (lf 3288703013) (lf 14027448521) (lf 3178765) (lf 131955623329876))) (node (node (lf 1543675923) (lf 136901614297257) (lf 12839492372788972978204) (lf 3342685)) (node (lf 7969714099905612644488) (lf 140200551866527) (lf 130857655943338) (lf 16107044869)) (node (lf 10805813401) (lf 8560262142083443753096) (lf 136904835801273) (lf 109962437656616)) (node (lf 4228259887) (lf 8043744303020015894674) (lf 3522841) (lf 1917158)))) (node (node (node (lf 1613957) (lf 7583703081) (lf 118761685926086) (lf 3375413)) (node (lf 46732801187861) (lf 105015911276699) (lf 1576312102422429726) (lf 3408249)) (node (lf 981886983952621714) (lf 945866985711370435) (lf 132507192058063) (lf 14362001415)) (node (lf 1035923583082487942) (lf 14027432139) (lf 140754603065534) (lf 116560447045686))) (node (node (lf 9887797121271134814212) (lf 169328817643556) (lf 14564368537) (lf 3350935)) (node (lf 30238650343447) (lf 4094074925) (lf 131407277777063) (lf 1105925)) (node (lf 14832378013) (lf 118210990497987) (lf 202317723713616) (lf 12215001142)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 3219847) (lf 138550948364346))) (node (node (lf 1695903) (lf 1396149973036613654) (lf 120960977551514) (lf 3375445)) (node (lf 1253401) (lf 1135011022429847708) (lf 132506789159081) (lf 12483338298)) (node (lf 10805829783) (lf 128106595147973) (lf 9445818463007429755056) (lf 2080913)) (node (lf 12684992683) (lf 16174948557) (lf 3326221) (lf 15436791894))) (node (node (lf 10134659219) (lf 136901614280857) (lf 14832853149) (lf 3375461)) (node (lf 1269787) (lf 1144019320927797406) (lf 139104127639757) (lf 16912449541)) (node (lf 3557105701) (lf 129206509478091) (lf 136904768684216) (lf 15704850472)) (node (lf 7449468967) (lf 186923151433748) (lf 3211553) (lf 2080998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ba40ac1990991 0x172435a4817862a 0x15240dc5851033 0x1ab42f1481d8bc6) (w 0x207e00080550b7a 0x107a410c387063d 0xb0c2c34823868a 0x209e1c5845a904b)) (q (w 0x13fe28084ff00a1 0x20a62e8869d0ac9 0x1aec315482b8cd6 0x15ac12c869d105b) (w 0x16e435585d6905f 0x27c418c001007e 0x16e40004833812e 0xfc2df85d88b73))) (q (q (w 0x1422f1c5e30bb3 0x13c427b81ed074a 0x20de16b84fe906b 0x90241cc48700a1) (w 0x96a41dc5c70c42 0x172c342483d8186 0x20fe08c845c8d0b 0xffa420c2f70b41)) (q (w 0x1acc34f48438122 0x1662423c681108b 0x1172424c5230b4a 0x163a425c5610536) (w 0x16a42cc484d874a 0xf2c1098062909f 0xf94216842090a3 0x16fc2de800090a7)))) (q (q (q (w 0x16fe1d1884c8b7b 0x16ac426c4490af9 0x215e15d823e90ab 0x17ee2fd868f0c2d) (w 0x185e1a284d50991 0x21661ac83b506b9 0x216e26785b50af1 0x2176116827304d1)) (q (w 0x216600b801110b1 0x15ac422c8450c41 0x172c352856e90bf 0x1842431c65310c3) (w 0x174431b486190c2 0x181e34d86068ba3 0x1af402a81930bca 0x1a8c34a41938d8a))) (q (q (w 0x1a1431246378d42 0x1b1613e857e8d7b 0x189a432c6b30cc1 0x21a633388678cfa) (w 0x15f2435c33b0845 0x1734333486d8b62 0x8b4137826890df 0x1acc310824290e3)) (q (w 0x21d62b5869f10e7 0x15a243bc2b10521 0x198443cc5c70d3e 0x18a62e7862890f7) (w 0x8fa43ec47908b9 0xf9c43e487f90be 0x220628884c490fb 0x69a414c8290c55))))) (q (q (q (q (w 0x1b4400a801110c2 0xf94214842090c3 0x5c00984009107 0x15e41b1834e910b) (w 0x108421283ef0786 0xd8e21985ab096a 0x1a7c443c6b30d61 0x222e28e859a9113)) (q (w 0x2182446c32f0811 0x172c308486184de 0x224615b8588911f 0x69c36881990de1) (w 0x100433085c70c1a 0x9cc2be843d0dca 0x54009801110ba 0x8bc1534893802e))) (q (q (w 0x225e27086c4912b 0x22662e486a10acd 0x1724350489b8c8a 0x18ac35d86408d43) (w 0x190626d85788c57 0x14244ec67d0be9 0x1acc340489f8a0a 0x228635986208d03)) (q (w 0x15e2451c2730af9 0x16ac38148a5899e 0x22a61078062914f 0x130a438c19910e1) (w 0x14c42cc48ab868a 0x15e426a86f0915b 0x21740c68892915f 0x8cc17982a69127)))) (q (q (q (w 0x22ce0cc84c49163 0x227a45ac8190c45 0x22d42c4489f8a06 0x183e351860e916f) (w 0xd8a45cc2730afd 0x166442884bd02c2 0x1afc21285790b3a 0x1ba405c87030d8e)) (q (w 0xd8e3748433114e 0x64a45dc3ed0841 0x21640d381ab042e 0x22bc13b86e10da2) (w 0x184436c80150afa 0x3ac2f985cb0ca6 0x1bc20c9c0110026 0x69e10f86f7099e))) (q (q (w 0x119424684050dc9 0xb0c1e786ff096e 0x198432a824506ba 0x184c2e385cd0c42) (w 0x1b440d381ab0c1a 0x15e445782770dc2 0x5400980110afa 0x5ac45186d5002e)) (q (w 0x90a0c9c6d90326 0x69e33385cd0c4e 0x1b9444986d5110a 0x64c00a8013087a) (w 0x1b6406080b9114e 0x1b920c9c3630186 0xd8e4418217910a 0x171602a85c50bd5)))))) (q (q (q (q (q (w 0x21822e5c6ab0cf1 0x17ae1368267031a 0x1a7c2e3866106c5 0x1bec37480b90ace) (w 0x4c43a43638326 0x8b42f545f3802a 0x184615b85868bd7 0x1bfa309c5a70dfe)) (q (w 0x12cc232848d1122 0x18c3098599078a 0xbec17982f90dba 0x1b52309c6c70d7e) (w 0x5ac30985eb0486 0x17d444280eb0dca 0x173431086610d62 0x15a434f86a70b8e))) (q (q (w 0x1c0c00a80130022 0x1b640c986fb0172 0x6aa0c9c3630186 0x9fc4264363843e) (w 0x17ae35d866a8b9b 0x20922fac6a30cd9 0x145c42746138d6a 0x195613f857a8c43)) (q (w 0x1312335c27f0af9 0xcec266466d831a 0x1afe43183588cf3 0x1002329c6990ca5) (w 0x21ec44246d190f6 0xd0c26146d98dca 0x1ba624488388dc3 0x1d43a484330969)))) (q (q (q (w 0x14842ae46f780e2 0x21361d683369073 0xec402884930a19 0x21660cc81bc8a1b) (w 0x227a044c08901ad 0x35e2c98591092e 0xcda430c3e708b9 0x1ac2431c3150742)) (q (w 0x21e62c2887590f2 0x1622449c09d0481 0x16ec2dc48a78586 0x171c35888248b73) (w 0x22be2b585bb8d3e 0x1d5a45ec09d07fd 0x175c01f48bf8aca 0x2306158823e8baf))) (q (q (w 0xc2a461c0b9084d 0x27420048c58562 0x232604c8240918f 0x96a465c2f30b39) (w 0x1072466c2ed0192 0x75c18448cf8186 0x178e2f1805491a3 0x2660b7809901c9)) (q (w 0xd4e20e835301cd 0x19404a809b1061 0x12ca469c7070d8e 0xabc2c348d588ca) (w 0xb9412d48d784a2 0x92a46dc0c311b3 0x1a0a46ec273045a 0x191a40cc5871032))))) (q (q (q (q (w 0xe4423145cf8b9e 0x237e23e85928c8f 0x46a470c27d0af5 0xc9c1fe48e387ea) (w 0x239e10f854091cb 0x106a415c82b0835 0x21ec1ff48e98186 0x23b62f5869c91d7)) (q (w 0x6a2477c3270e89 0x5fc1b148f1843e 0xac414948f38062 0x18be351862e91eb) (w 0x239247bc09d0485 0x166a330c5c70cc2 0x21aa472c2e30a22 0x5fc11f486b8172))) (q (q (w 0x171c358858491f3 0x23f621e857891f7 0x171e2e386b1114d 0x17262e4862311f1) (w 0x191a43ac875114d 0x208a323c00b0232 0x8b42b148ff87ca 0x23be22388ee9203)) (q (w 0x152481c8790eb5 0x149c3a745e58bca 0x1a7a483c74d120b 0x1662330c5650cc2) (w 0x128c483c75f120e 0x21ee43d83fc9213 0x199e33388670481 0x107a433c6610e89)))) (q (q (q (w 0x169c25a490b87ca 0x1a5e34c8696921b 0x1d6c34cc46510f1 0x24462d5875e921f) (w 0x12d448789138eae 0x243e03a890900e2 0x166248ac2390ac5 0x24662d289178a3a)) (q (w 0x1d7a48dc48d121d 0x242448d8499121a 0x1d403880410086 0xd5a021c47d0083) (w 0x10c4814499864e 0x149c2cc490388ca 0x2436045811a9213 0x96a31ac6490c69))) (q (q (w 0x23fa48dc6b50c5e 0x1a8c328442b8856 0x1d5c48886f68ca3 0x246c45346f79206) (w 0xc2c315825a91ff 0x1a0e35186829207 0x128c3af89050b31 0x247e1198562923b)) (q (w 0x247648e89110af1 0x206e1fe881b0cc5 0x11e43a38921864e 0x13543a280430eb6) (w 0x2422020c04108ca 0x1a8c33149238b56 0x1d34020891c8cc7 0x247610f85448083))))))) (q (q (q (q (q (q (w 0x9b22d1c5a30b31 0x1aac345492585e6 0x243e021890e8d17 0x249e00d801f0821) (w 0x24a600d8141113d 0x8fa495c3150721 0x1aac2f046bd8d7a 0x117c18e83908bc3)) (q (w 0x2c48a492d88ba 0x24be17d859c922b 0x1902498c4330af1 0x7c2074641886e) (w 0xbd42cd49338036 0xb445449358a4a 0x24de26e88e09153 0x1ee249cc2e504b1))) (q (q (w 0x50405a493b856e 0xb7249ec24f0496 0x106249fc04d009e 0x124c02843b5876a) (w 0x125402849418922 0x16fc0284943892e 0x218422d81ed026e 0x25161f384830b26)) (q (w 0x251e026804b0a15 0x12ea4a4c19904c9 0x13c284432b8656 0x221c34945078a0e) (w 0x252e2a085098b0e 0x107a4a6c4fb09dd 0x8bc152494f867e 0x254e28885a092a3)))) (q (q (q (w 0xa924aac5270b41 0x1ac42c3495783ba 0x1ab432546b18d66 0x25660e582a48c97) (w 0x7de0fb81f504b1 0x972326c69b0c99 0x142429f48c39186 0x256e157894a8a13)) (q (w 0x25762ab83ab0ab9 0x159c4afc6b10d3d 0x1a5644c869492c3 0x258e10081ff04b1) (w 0x13ba4b2c1e1039d 0x178402a437f86fe 0x13ec27e80508bc3 0x188e351862292cf))) (q (q (w 0x13ba351c38b0799 0x20ba4b4c38b0a52 0xd2c266482f831a 0x25b602782e092d7) (w 0x24aa431c01f10c5 0x740c4492b8742 0x61e00e81868313 0xce20c5c01d0315)) (q (w 0x7c1994339803e 0xcde00f83368667 0x8aa0cfc02d033d 0xac06e422b80e6) (w 0x676016819c81bb 0x36206dc02b01b5 0xbc42840d98056 0xee014803a90a3))))) (q (q (q (q (w 0x5e201cc0290071 0x1cc114417980e2 0x2de00d80b680e7 0x2ca05ac01b0169) (w 0x1d41f140b38036 0xf6014803c8453 0xd3a19ac01f0669 0xbc1a6434f805e)) (q (w 0x2260158088869b 0x2821f1c01f1099 0x4401a40a18026 0xce0088032806b) (w 0x6421eac06d07a9 0x540c14191804a 0x5c603481708307 0x191a110c06b0441))) (q (q (w 0x1704000464787ea 0x62e180008b83 0xfa2e1c5dd007d 0x177c01f45db8bb6) (w 0x17762f38054807f 0x1f202ac5e900a9 0x19f4337407d8bda 0x179e32485f68bbf)) (q (w 0x19c22f4c6490c75 0x1aec03e45ed8d76 0x17de359863880fb 0x185231cc6b30ce5) (w 0x1ab42f846158d56 0x175634d85d48be3 0x1702301c69b0c05 0x1a3c2e145c18d36)))) (q (q (q (w 0x177634785dc8b87 0x152000c67b0001 0x18fc30540558cf6 0xfe31f803e8c17) (w 0x32015c02b0019 0xa4006405b80b6 0xb6016800c8053 0x32017c02f0019)) (q (w 0x164006405780ae 0x18ee391800c80b3 0x3231fc7150019 0x1c9c00646498e16) (w 0x19c6384800c8cdf 0x32339c70d0019 0x1ca4006467b8e32 0x1a3e39b800c8cfb))) (q (q (w 0x3234dc72f0019 0x1c4400646ab8e66 0x1ace38e800c8d5b 0x3235dc7210019) (w 0x1c031400d8e56 0x260048062800f 0xd2031c6c300c5 0x8401940358042)) (q (w 0xd603380348067 0xea019c0670065 0x6401c403b8032 0xf600c803c8073) (w 0x18a014c0190051 0x1bbc31d40638d96 0x18ee36f863e80cf 0x19ba31fc6d30c91)))))) (q (q (q (q (q (w 0x1b3c33846498de6 0x19c636b86728cdf 0x19f2339c6e30cf5 0x1c14347467b8dea) (w 0x1a3e37e869a8cfb 0x1ab234dc7010d55 0x1b9c35946ab8db6 0x1ace37586ba8d5b)) (q (w 0xc22006c6f90019 0x78427b46bb8c56 0xb9418446c389de 0x1bbe26a857e8d97) (w 0x7a40c347018882 0x215a384c24f049a 0x1b0c287470b82fe 0xb4266450f89de))) (q (q (w 0x6c129470d805e 0x22d42c34711803a 0x1c2e15d870b0e2b 0x1c6618a832f0a1d) (w 0x1c7611883eb0ac5 0x158a01ec06f0079 0x6c127406f87d2 0xac2114721803a)) (q (w 0x13442614423805e 0x1c9e4b384ee8e47 0xc22394c9610d1d 0x13ca395c2e5056e) (w 0xac447c41c7838e 0x1cce19483fc8e5f 0x1fb239bc18d0351 0x1ee2426c7eb0a4e)))) (q (q (q (w 0x15e242bc7b70a4e 0xb943d648b589aa 0x25c6082883092df 0x110c4b9c2790af9) (w 0x25de397878492eb 0xc224bcc85f0e5d 0x87c2a1497b843e 0x346068842092fb)) (q (w 0x130a4bfc3e5085e 0x119c39949818a2a 0xf9c49389449307 0x1642493c4830b1e) (w 0x5fc25d494589fe 0x21fe0bf887e930b 0x6a24c3c03106b9 0x1c01649898062))) (q (q (w 0x27c120498b8012 0x70a4c7c2b9131b 0x164a084c1090bf6 0xc9c25d45fb85ba) (w 0x7e40ff81a49323 0x26561de84189327 0x39a068c43901a1 0x4600980110326)) (q (w 0x19d20c9c0770835 0x19c223ac4750b86 0x19d639e80070012 0x232239ec2bd0b0d) (w 0x20405948c98572 0x17743004997826a 0x26660c686788bbb 0x208a1bdc37b08b1))))) (q (q (q (q (w 0x112c377499b886e 0x267615d85868ddf 0x5c2327c5eb0c9d 0x10bc20645dd8bba) (w 0x17640be832a885f 0xe84199464b8c96 0x7fc0d4499f862a 0x10c441141f983f2)) (q (w 0x40423388309047 0x116622c8453020a 0x119e1ea803f0cb9 0x268601380230839) (w 0x268e03880750969 0x12344d2c3e50819 0x1b9c2468412934f 0x150a4d4c01b003e))) (q (q (w 0x10024d5c06d00d6 0xf1c1a6486990d2 0x11e420649ad8632 0xc4c19949af87ce) (w 0x26ce10c83089363 0x10722f4c5e90d71 0x7540e145f58bea 0x15a44228240936b)) (q (w 0x1fca4dbc09d108b 0x2ca4dcc48d08f2 0x7c20949bb80fe 0x145426249bd8036) (w 0x2706004802a937f 0x9024e1c623047d 0x9dc0dd49c58126 0x7f412e49c78332)))) (q (q (q (w 0x56c40e41fd84b6 0x14c42d049c98776 0x273621484089397 0xb242c349cf87ca) (w 0x274e17982a493a3 0x119a4eac3ab0959 0x161416382c50736 0x192c32d44678b0e)) (q (w 0xb0c2e4464b87aa 0xaac10589648cb7 0x5742574965912a 0x1a5634a853e93af) (w 0x276615381df0559 0xaaa41dc83b0c59 0x30c3b849db83c2 0x274333840093bb))) (q (q (w 0x96c18180e493bf 0x197c334882d0bce 0xb6416d80508607 0x278e057824c93c3) (w 0x10a44d249e584fe 0x5e40b0859c934b 0x1bcc29386f493cf 0x24ca2d1c5a30deb)) (q (w 0x18ea4f4c561085a 0xbf24f5c6d7045e 0xca441849ed82ca 0x9fc16f871093df) (w 0x27c60238045045e 0x1400184cf0c91 0x27d60bf863e93e7 0x1c122d1c5a30e09)))))))) (q (q (q (q (q (q (q (w 0x14379867b1246 0x2542de49f78006 0x23a446784011392 0x17ac437825b03fa) (w 0x3c33f8687105a 0x19fe06186c90d82 0xb8c4fcc59d0e09 0x30c416825b13f7)) (q (w 0x20c24fec22d0db6 0xff404d809508e2 0x19fc25d817d0802 0xc9c37984d70c7e) (w 0x1b04002800f0006 0x27f432f867f8d92 0x10f422286e70dc6 0x1b6c375857b0afa))) (q (q (w 0x142d1869b045a 0x14ac0ce49fd8006 0x1bcc33d84c30992 0x27fe00280030aee) (w 0x19cc500c4d50de5 0x15e400280030cfe 0x1a6c20e833b13fe 0x14001827d0b46)) (q (w 0x18cc2ef862d10ca 0x1b7c4fe82e504b6 0x8b436d80c3045e 0x10f449945df8dd6) (w 0x87c365467f8ac2 0x27f62d587048d97 0x177e33f86e70bbe 0x168c2ef89f10d9d)))) (q (q (q (w 0x27c642a87048bbf 0x87c18885c90c89 0x1a6c16182810c7e 0x142ef86710b46) (w 0x27e22e4c9f10006 0x5ac07b80dd02ce 0x15e44f9800d0b92 0x11244f8827913fa)) (q (w 0xc002801b0032 0x177c16186708b93 0xc00285a30d36 0x1c5638a824093e3) (w 0x2742d1869b13e2 0x19fc37385c90cde 0xc00285df0ce2 0x12cc2b884ae8b47))) (q (q (w 0x177e16189de8b93 0x23e233fc2c30481 0x15fc140863f0586 0x19fc04e86cf0872) (w 0x27a437380050006 0x261431f467f8b46 0x1b3c21c857f0502 0xc9c0028003013a)) (q (w 0x1a142d189e90dce 0x1a16371867f0c4a 0x1b8c4f8c3270801 0x168c4f489f98dce) (w 0x19fc313886f0d0a 0x1a161a286488cff 0xc33f843706e6 0x168c00f8019000a))))) (q (q (q (q (w 0x22402f834e8cff 0x1922044c421083e 0x26124ffc0050006 0x135c31f817f0d7a) (w 0x19fc002800313fe 0x168c4f486e7064e 0x196c31f46bd8586 0x19cc26a864893ff)) (q (w 0x14001867f0d7a 0x1af610f81a48cff 0xff2501c3271309 0x8fc157859308ca) (w 0x1a1c344886f0c52 0x1a6c31f817f1406 0xc9c00180050cfe 0x1b8c2d189e90dce))) (q (q (w 0xa042be46879402 0x1922500c43910df 0x143438a0589ae 0x21a412146878006) (w 0x24c2434c17f064e 0x8aa343c5a30d0e 0x740dd81bf0406 0x1a1a503c0470032)) (q (w 0x1433f869b0b62 0x27f42bc467f8006 0x1cac35886428d0f 0x222504c2b7043e) (w 0x15840028641099e 0x19fc36b822d0b46 0x96c43583588113 0x197c332882d0ca6)))) (q (q (q (w 0x1a6c2c9846507fa 0x1b8c01883271412 0x22400686f309aa 0x168c4f486e70ac2) (w 0x18fc13f866f048e 0xb94002800304fa 0x8b436d822f0dbe 0x1a1c2b9867f0dae)) (q (w 0x1324290819c8113 0x10cc04442478986 0x10cc43640898b46 0x168c023804505be) (w 0x1b5c0448711045e 0x147432440898cfe 0x168e00280030b32 0x3ec0b580b91205))) (q (q (w 0x168c382464181fa 0x6c00c86408b47 0x197e171859c8c83 0x1a3a33fc2f70b39) (w 0xc04486878aca 0xfec1214711800a 0x168e2d685a287f7 0x1c12435c1cb09e1)) (q (w 0xafc11f45a38b46 0x10d4210486d8302 0x27a635986cf1207 0x119424688790d35) (w 0x158400f801b0822 0x1400180890d1e 0x1ad435087109417 0x16ec3884a0d8c22)))))) (q (q (q (q (q (w 0x283431d822f0ce2 0x16ee00180050d36 0x283610c89630a81 0xc15982bf13d5) (w 0x169c2ce49eb800a 0x1c142dd82e3141f 0x8744f583089423 0x1aa42e785a3001a)) (q (w 0x284400280030e22 0x32405f89e893d7 0x2e42b080050006 0x240e2b0890293d3) (w 0x4b6098812d07fd 0xc2c095812707fd 0xe6c1fe412d825a 0xedc1da4a138732))) (q (q (w 0x4b450985d70bc2 0x219436486c1001e 0x1aa42e785eb0d3e 0x27a450586e713d6) (w 0x1a744168a1104b6 0xd542024a158e22 0x26c18580eb0262 0xf4440e85d902de)) (q (w 0x10c433786e307a6 0x285435984211206 0x158436486c1001e 0x1a7c43285a3001a) (w 0x1aa42e786a7113a 0x282c37389eb0172 0x20b4508825b13d2 0x1400187110d3a)))) (q (q (q (w 0x1a5c2d1800d141a 0x1c4434e882d0d4a 0x1662075c0050006 0x144438284058b4e) (w 0x1a3c07586950b76 0xc2d1800d0112 0x4a41844089800a 0x11941ff40eb861e)) (q (w 0x228425c88c08253 0x21941fe82330dbe 0x8b433887110d3e 0x1423280890d56) (w 0x168e50586e70006 0x16ec388c5a70e09 0x11c02285a30bf6 0x1aac2dd8233045a))) (q (q (w 0x22600180050112 0xe4201ac03501cd 0x126002804909da 0x26a22d1c4710b09) (w 0x1400186ad087a 0x17ee1f289328b77 0x14356843f1351 0x170c31e49038006)) (q (w 0x24ce1f384108c7b 0x641f0843106ed 0x23b420e49a9803e 0x1e408349e98ad2) (w 0x26141ce8584820f 0x27ae0ce84cc873b 0x15f42bc8a050505 0x281600280030b62))))) (q (q (q (q (w 0x282e21980df0476 0x274508c8b70481 0x14505869b0586 0x37c5024a0b8006) (w 0x2814412869a940b 0x1400186230d6a 0x164a502c4330476 0xabc161869b0b62)) (q (w 0x90250ac0050006 0x119404e8a15140a 0x10cc2fd86e71416 0x1c142d584b0940b) (w 0x189c44e80e502d6 0x104c373809d0482 0x1bac061801f0036 0x282e16186db140a))) (q (q (w 0x199e04e86671179 0x1c1445ec5ab0b39 0x119447f8a1785c6 0x281437580c31416) (w 0xc002869b0db6 0x17ac44e83529417 0x277c120861f0c4e 0x1b9c3718353813a)) (q (w 0xb0c505843d088a 0x30c00280030d36 0x282e36d8a050dd6 0x30c50a83030251) (w 0x282c2dd809d0db6 0x12c2094ca050dd6 0x227422280e502d6 0xd4c23286270ce6)))) (q (q (q (w 0x27409486670482 0x30c50585b10b76 0x140018a050dd6 0xf1403140e58db6) (w 0x167425982f505ee 0x164c2cc82dd13ce 0x11c022848d0b4e 0x4a443a869a8253)) (q (w 0x39434780df0476 0xc0e3828003000a 0x23aa1a9c2c3136d 0x1a3c18186e7013a) (w 0xc0e001800501ca 0x107447485bd1391 0x17ac4e2825b03fa 0x1a7c34e88a1105a))) (q (q (w 0x1bac2b480c30b77 0xc4db86ad134a 0x1b0400d8005001e 0x1c442c946278d92) (w 0xc0c2328627055e 0x1436d80e50d1e 0xf9420546278006 0x102e00f801b0852)) (q (w 0x1b0400785bb0ad1 0x1bac06182c30d92 0x1a6c1a986ad0816 0x14072868f0c4e) (w 0x1b6c18184650006 0xc0e26b857e81cb 0x3ec07e815f01b9 0x3ee00d80190006))))))) (q (q (q (q (q (q (w 0x22dc11f828113e9 0x1400188750dfa 0x3ec4de84650586 0x1a6c07286cf082a) (w 0xc1fc843f1206 0x57e07286cf000a 0x12a40e7882700c5 0x4742d0859d041a)) (q (w 0x18ec38282a7054a 0x5d418582e305ca 0x114002800302d6 0x1b3c36d8089008e) (w 0xa9c31d435381ca 0x58c12d816705ca 0x1400180b901ba 0x102e36d84150112))) (q (q (w 0xb0c205835301ed 0x14001869b05c2 0x11c022801b0032 0x20b407286cf0476) (w 0x15a435485cf0d3a 0x4742d388de86a7 0xc17182a70e0a 0x207a2ddc089008a)) (q (w 0xa9c17a80630766 0xc2d388df023a 0x1b243608045001e 0x3240fb87050112) (w 0x16ec12d830f018e 0x1b3c0ba816b0db6 0xf1402445bb81ca 0x163c22d84ad0b3e)))) (q (q (q (w 0x73a024c5a708fa 0x189e10680630a5a 0x12408e82ad0b3e 0xc2c17187050b4e) (w 0x11400185bb055e 0x5d40b58089008e 0x2312024c0e50d9e 0x12431d45bb85ca)) (q (w 0x14001816b0b76 0x181c0c840498db6 0x10740a483bb0bca 0x3740fe825d0836) (w 0xd4c02480f70172 0x1aa441685eb0b9e 0x6400185690d3a 0x1b3c36486c10036))) (q (q (w 0x68436d841501ca 0xa1400280030d1e 0x394367841501f6 0x237c34d40498476) (w 0x5ac18582af0586 0x173c12d80b901ee 0x15a434e86a9105a 0x6c00c80050006)) (q (w 0x3ee36d80e50d9e 0xc2c205816b01ed 0x1aa4161882d0b9e 0x15a434d82e10d3a) (w 0x1400180fb0b4e 0x11c022801b0032 0x3ee07286cf0476 0xa9c15281170c4d))))) (q (q (q (q (w 0x168431d85a705c2 0x3ec17182e50b3a 0x11c02280050006 0x1c1411d86db0112) (w 0x1a3c20a804907ee 0x1260af80050006 0x25c360800f0b79 0x15ac34f88a10482)) (q (w 0xa162d6859881f7 0xc8c200823d0975 0x3c07d82bf0bb2 0x1a7c43286810d92) (w 0xb044c640fb8ad6 0xb0407d86e28583 0x111c2b5869f1142 0x1a3c07286cf0092))) (q (q (w 0x57c37380050006 0x10641db849886a7 0x1b041a9881d067a 0x1a9432986e30d92) (w 0x111c2b5869d0bd6 0x1a3c07286cf0092 0x57c37380050006 0x5c407d85fe86a7)) (q (w 0xd4c17581f7061e 0x20b42e782c1119a 0x1a7c34e86a91142 0x12422386e30ad6) (w 0x1b3c00280030d1e 0x57c37386db01ca 0x72c17a82ac8093 0x57e37a859881f7)))) (q (q (q (w 0x57a024c9f70091 0x190a0afc7050b4e 0x19c18584690b8e 0x220c45d816b0dce) (w 0x64002800301ee 0x7de16184350036 0x1aa425885ab0d0d 0x96c47f863508ca)) (q (w 0x1c140fb80b901da 0x12435984350c82 0x1a6c16180e50d9e 0x1b6c001800502be) (w 0x5d406780f683ef 0xd4e21a801b0032 0x18ec15286270b41 0x1400182e305ca))) (q (q (w 0x7dc36d8089008e 0x1acc07286cf06a6 0x1c1400180050092 0x11411d815f05c2) (w 0x229c34d4049808e 0x57e0ea883081cb 0x7de15f88d1047d 0x87c379885b0df1)) (q (w 0x9f4157863f0612 0x7411fc24f04a2 0x22400d80050006 0xffa1a9c0490dae) (w 0x22ec03343f788d2 0xc00286b307ee 0x171e04485628817 0x113c22881d308b1)))))) (q (q (q (q (q (w 0xffc03382930522 0xb4c36f85c707da 0x17ec373840b0d36 0x21942fb86390d66) (w 0x19bc34f80c301c2 0xc240b580f70ade 0x7412882af0616 0x64002800f0006)) (q (w 0x22436486c10036 0x96c05c80490dae 0xd4c37e440b8db6 0x16bc45243538816) (w 0x113c22884588817 0xc9c0d581d507fa 0x3410f82930522 0x3c169840b0dbe))) (q (q (w 0x183c33186c90d82 0x190c31c85f70c8a 0x19bc0188251055e 0x93c13e863f04fe) (w 0x1b5c044801b003a 0x75600280030092 0x1a6c205c4690b11 0x1b9c45d806703aa)) (q (w 0x1acc30b85fb0dc6 0xabc33780c30de6 0x74127825104fe 0x22400d80050006) (w 0x96c05c80490dae 0x221c36d8259031a 0x1a8434383530c86 0x1400183530c8a)))) (q (q (q (w 0x159c11f86fc80cf 0x18bc31a86450d52 0x14001801d00ce 0x12436b80890036) (w 0x7562d5865e80cf 0x235a11fc9fb00cd 0x1b5c044801b003a 0x159c34f88870092)) (q (w 0x140018a170d1e 0xc044a9854086a7 0x1a6a227c70505c6 0x1411f85a706a6) (w 0x19e03387050006 0x94211fc2af04a1 0x6c00e835385a6 0x16a445244518112))) (q (q (w 0xf3c0b584b288b3 0xff44c380e908ca 0x18cc4328653113a 0x3a6018862d0c62) (w 0x93c0338575122d 0x1b5c044801b003a 0x1400186490092 0x16a621986b28aeb)) (q (w 0x96a2bac5750e09 0xabc36d80c30d76 0x87c13f866f04a2 0x9f431f8575001a) (w 0x22400d801d049e 0x1400180490dae 0x1400180670b52 0x258434d4575942e))))) (q (q (q (q (w 0x1b5c172863b08a2 0x15d434786db0092 0x197a2d4c0050006 0x322e3c7050b5a) (w 0x1a5c2d485c7089e 0x15d4347856d0d4a 0x27e2227c0050006 0x38435984290862)) (q (w 0x1b4c13d866f0186 0x96c184830b043e 0x1aa4432882d0b9e 0x15bc157869f0d3a) (w 0x6c00e824f04a2 0x19c02486d70112 0x15d4347844f0db6 0x8fa2d4c0050006))) (q (q (w 0x1b5c044801b003a 0x1a3a2fdc0490b8f 0x1400185750cc2 0x5bc21f86ce8c2f) (w 0x10fc144462780ce 0x19c0fa82210342 0x1b5c12785a90aea 0x22400d801d0092)) (q (w 0x3c31385d90c36 0x113c12c40498d92 0x1a3c2b4869d105a 0x1b6c00280030aea) (w 0x185c02486ac8513 0x1aa42e7830b0612 0x17ec144844f0ad2 0x1400185750d1e)))) (q (q (q (w 0x1b9c0d189908c2f 0x176430d80490442 0x1b2400786170256 0xc2c34f86810b52) (w 0x17ec184828903ea 0x1a3c2b486a90b9e 0x113c00280030aea 0x1bcc26981b88093)) (q (w 0x6400e821b0da6 0xc2410a85a90df2 0x113c2b486a90b9e 0x1a3c2fd8289031a) (w 0x6e600280030aea 0x64411086070c39 0x12419284bb0346 0x16a414481f50372))) (q (q (w 0x17ec184869f0d02 0x1a3c2b486a90b9e 0x113c00280030aea 0xd8427c85588093) (w 0x14544b084c70d36 0x63437984d10cf6 0x8542d486f90512 0x1aa42e785fb0612)) (q (w 0x15d434780670ad2 0xc0248673089e 0x11942c24049800a 0xb7c424806280cf) (w 0x11417982f905f6 0x190a0dcc049008e 0xb0c4a541f5910e 0xbec0314221843e))))))))) (q (q (q (q (q (q (q (q (w 0xbcc2d0428985f2 0x113e102822a86c3 0x1b5a263c52d0b41 0x113c0db4575849e) (w 0x1baa0dbc1991292 0x2e419d834b083a 0x1240448269099a 0x16a626b89c6889f)) (q (w 0x17ee0248019003a 0x39230bc0890e41 0x10fc4de84651206 0xfe42b2869f110e) (w 0xc00286170ce2 0x186e2d2859c81cb 0x394094c1290e09 0x14001868f0c2e))) (q (q (w 0x185c457867081cb 0x1a6c00280030d1e 0x396002800301ca 0x187621e85ab0af9) (w 0x3944fe843d0af9 0x189e465804881cb 0x18c636985fb0c91 0x16ac31386df0e16)) (q (w 0xc00286170ce2 0x17ee2fd89fe8c4f 0x18c2313c6270e09 0x223c4f9800d11e6) (w 0x27419384010cca 0x1124222866f0dc6 0x1a6c2d8857d0af6 0xc30b86710c4e)))) (q (q (q (w 0x189e07286e7000a 0x11c00c801d036d 0xc32480490112 0x113a0dbc53b000a) (w 0xbc417780630a52 0x19ec31d818d04ca 0x5fc10f872f034a 0x14ec0db863f09ca)) (q (w 0x1a7c45080490112 0x1a742f586a5111e 0xc313868f0ade 0x134432441b7800a) (w 0x140018a030ce6 0x1b4c2698648889f 0x1b9c0db86f9089e 0x15bc34f868101ca))) (q (q (w 0x1400186270d1e 0x113e0668062836f 0x6c00e81b70ae9 0x93c17041b78112) (w 0x6c00e8047008a 0xbcc30d40458112 0x11602480450e0a 0x7c00c83e106e1)) (q (w 0xd0c1788062808f 0x1bcc13382690336 0x11c19d841d0172 0x17ac0db80490112) (w 0x189c34785690d3a 0x1922023c0050006 0x280c36981bb0332 0x1a0402386e300c7))))) (q (q (q (q (w 0x12400c85690d3e 0x189c34780e50dce 0x6c1248671036e 0xc002801d0112) (w 0x1a040314047808a 0x6400e856f0d3e 0x1a3c07286e70092 0x6dc00280030c4e)) (q (w 0x18c4d4867280c7 0x92433880470d66 0x14001801d008a 0x1160db80890036) (w 0xf641b883430c91 0x14001801f0032 0xa240244047836e 0x6fc10a83088493))) (q (q (w 0x21fc35486d30b9e 0x6400e82e30ad2 0xac40db86270d1e 0xc00286170ce2) (w 0x113c36742898dbe 0x904369809d032a 0x99434f88a10e5e 0x11c144856f04ce)) (q (w 0x12404480630ce6 0x189c34780e50dce 0x1430b86710562 0x11602286df0006) (w 0x11e00280030d09 0x11c072c43106e5 0x1512023c01f0032 0x7c00c8371079e)))) (q (q (q (w 0x14001800d043e 0x99c1a18248832b 0xcec20e80b90de6 0x1c1402386eb032a) (w 0x1a742f580490112 0x18fc2b786a50d2e 0x1a3c0db8045140e 0x11600280030c4e)) (q (w 0x11437180630ae9 0x116044801b003a 0x171a023c0d504d9 0x1a5c47340638562) (w 0x6920cac5650d4a 0x1be20dbc21b02fa 0x196c35a421b87c2 0xa261a784268493))) (q (q (w 0x91615f81810489 0x16e42e980bd0069 0x1b0400785d70bb2 0x2194200400f8d92) (w 0x1acc1a280e4806b 0xc9c339800f09b2 0x228416080350652 0x7c00c80050006)) (q (w 0x1a1a007c6d3013a 0xc024804504ee 0x22740074035800a 0x1b4c01a869f0d4e) (w 0x11142bc400f8de6 0x19b215fc5b101cb 0x87c2a181a50a22 0x86c1ecc17f0de6)))))) (q (q (q (q (q (w 0x7c00c8377079e 0x135443986930c1a 0x1400183270ce6 0x8ec06f81a10516) (w 0x3c0bf86f3008a 0xc9c3398445013a 0x68414580050006 0x3c022823b01be)) (q (w 0x5fc0d3809d0802 0x32007c09d001e 0xddc1e783e107b2 0x21a4339844509aa) (w 0x1a7c01a863f0516 0x18944508697111e 0x14001800f048a 0x1bcc022801f0032))) (q (q (w 0x3e04e823b01be 0x1a842b785fb0df9 0x184c37980050006 0x7e2a484b28033) (w 0x4a201ac16301b1 0x37c00c869b0476 0xc002800f0d5a 0x661628586801f)) (q (w 0x3c36b82730e51 0xc34d80450092 0x6c00e823f000a 0x4a600786d70112) (w 0x14740dc85a50b35 0x6c00e82510de6 0x4a400786d70112 0x239c47283088037)))) (q (q (q (w 0x6c2d3800d043e 0x1aa42e786a50d2e 0x1a3c137863f0ade 0x18c002800304e6) (w 0x1b5c09484510dbe 0x1c140228049001e 0x6e4aa867a801f 0x230431d82f30de6)) (q (w 0x1a3c2b7869f1142 0x9d431f817f04f2 0x3c36782710ce2 0xc0028049008a) (w 0x14ac43540038e0a 0x3e04e8868800b 0x39200ec4451169 0x5f4418404589b6))) (q (q (w 0x10741dd841a8093 0x2262d3858e80c7 0x934128827d030d 0x4a62d3859281cb) (w 0x4720d3c5270999 0x4dc08d41b98272 0x8fe1d783328437 0x91603a80710965)) (q (w 0x13fa145c003106d 0xc41a43af8006 0x14600180508777 0x227a1ecc0030dd1) (w 0xc286444f8006 0x35e00180d688a3 0x259a272c0031279 0xc4a044ff8006))))) (q (q (q (q (w 0x150e00189428a1b 0xba2a4c0030e19 0xc211402f8006 0xb6001802c8847) (w 0xaa02dc00300b5 0xc02b402b8006 0x15d6001872680af 0x262a02cc00300b1)) (q (w 0xc4a245c78006 0x185e00189c08bf7 0x178a001c00313c1 0x21427245e3843a) (w 0x59c06c4627849e 0x3662b0826504d2 0x1ce400480070cdd 0x5c00a84ba8c63))) (q (q (w 0x1efc49c87aa8c67 0x1c00486aa8c6b 0x65c26246418e7e 0x242a32dc4d30c8b) (w 0x10ec256465f8852 0xb6c2c9466587c2 0xb5c227466f875e 0x1642339c5930b1e)) (q (w 0x124c286844f05aa 0x51402846858ce6 0x10b420446878762 0x135c362469387ca) (w 0x1aae11b86aa8d43 0x1422e2c5c50d21 0xb4402846bb83da 0x50435d42cf859e)))) (q (q (q (w 0x2d2168c24f0496 0xb4c4a846bb8016 0x137413b857a8d83 0x1b3e057840c8d93) (w 0x12ba369c22f0ac5 0x1b5e03a8071121e 0x118236dc5110a81 0x24444d146df8232)) (q (w 0x244412246e38866 0x10412246e78082 0x91608c82aa8083 0x1d7a374c16d0615) (w 0x1d403884b30b4e 0x73427b40438086 0x1bce1c6845a8dd7 0x1bd61db83bf0a7d))) (q (q (w 0x1614162847111a5 0x10c3ad89f10b0e 0x15bc34f8865110e 0x1c425784310e8a) (w 0x1ce437b874900ea 0x10c437187568863 0xc41b144318e92 0xbcc41e873e86c7)) (q (w 0x149c3a646e385c6 0x20b4371874f0b42 0x1ce4371c5690d3a 0xadc4b044318862) (w 0x1d6c21887430df3 0xfd441f44318086 0x10c6218875e8dfb 0x25821dfc3bf1329))))))) (q (q (q (q (q (q (w 0x9244124705858a 0x10c621889128493 0x1d403880670965 0x1d6c218869f110e) (w 0x10c402040678086 0x2352020c067117e 0x219a033c07500e2 0x268c2248757088e)) (q (w 0x12ba033c0670082 0x10c603a80710dee 0x19c2d5887b0ead 0x1d2421a84308def) (w 0x10447786f68e17 0x8742a046f78dae 0xd6c4be80328e1b 0x56420b849f07a2))) (q (q (w 0x178410c854086b7 0x133220bc70700ca 0x1cec0cc8711920a 0x32439f8541043e) (w 0x106419d833d082e 0x176c2e585d506b6 0x194363870d0bae 0x11a4238847301be)) (q (w 0x17ac35286530d2e 0x111c3a285650d3a 0x1bdc2328075095e 0x1d5c2d6875300e2) (w 0x1d6c020870b0b56 0x1c63a680670086 0x1cfc17986110e85 0x8642f140758192)))) (q (q (q (w 0x1c1c03286c706b7 0x5c4162830c882f 0x19436385fd0bae 0xc3a2eac0430eb6) (w 0x642e1860102e2 0x16841718075082e 0x1b1c0388511077e 0x11c423980df00ca)) (q (w 0x1a742f5869f110e 0x1bdc2b286a90b9e 0x16ac3ab85ad0ea6 0x10c3ad80410e16) (w 0xb8c2ea406580ce 0x127c36d85cb0b42 0x97c39f4071882e 0x1cec388818d0332))) (q (q (w 0x56c0a8830f043e 0x1074031833b00e2 0x173c3a680650836 0x1aa434b882d0bd6) (w 0x11c42b286a50d3a 0x1c2c37b847308d2 0x16b42d587530eae 0x37c021875b00ce)) (q (w 0x9e42bf40418082 0x106020875e80cb 0x19e238832307f9 0xb1c038c4730b11) (w 0x1d24214843080eb 0x1d5c37180410e8e 0x1ce4483875f0b56 0x1043a386d7087e))))) (q (q (q (q (w 0x546095830a8083 0xadc37389610ead 0x10c3ad80410e86 0x10e27c858e8083) (w 0x2ca13cc319069d 0x171428940b38016 0xd3e1f684268647 0x97220bc0af04a1)) (q (w 0x18f41664431818e 0x127e1698596859b 0x1716057827b049d 0x1c522e5c2b70d95) (w 0xbcc13245d58576 0xc741c745e38466 0x18f61f28562863b 0x22a22f3c5e70cd1))) (q (q (w 0x6643fd46698082 0x242a446c78f02 0xd236bc041000e 0x1b8436b4035810e) (w 0x1c00486488db7 0xf1c13c46e18082 0x1b8e10481cc84f3 0x269a373c23313a5)) (q (w 0x148432d46f78852 0x12600a80488cb7 0x171a325c06d0c95 0x35421045c78082) (w 0x1c2e10885c68e0f 0x2142386c5ab0b31 0xe9c19b471182ce 0x1a6a390c37306ea)))) (q (q (q (w 0x1a6e0208009000e 0x14d2393c83b1079 0x14bc2cd47298426 0x1cee29685988e73) (w 0x185a39cc2f90e71 0x166230bc041000e 0x1cfe020859d0e22 0x1dd23a1c0870235)) (q (w 0xe8c1c8474582fe 0x1d2644386108e8f 0x1ca3a6c433083d 0x8a425641db83b6) (w 0x114c0aa81068e9f 0x28342f0410788ae 0xc941ab41558bae 0x5442c5432587a6))) (q (q (w 0x173c34f8887058e 0x87418441518d52 0x4ec0bc4357858a 0x114e0b187428277) (w 0x13122c5c5330b41 0x43422e474389ae 0x1041c2805108fe 0xf1c18c838e8ea7)) (q (w 0x104337858e871f 0x122400185fa8eaf 0x7323adc041090e 0x20d6279875f8416) (w 0x10400380090c75 0x13bc10681cc8c77 0x123c028483789ea 0xcca41dc0410916)))))) (q (q (q (q (q (w 0x20fe20684110876 0x672433c4330841 0x21a626484c30422 0x116c229c13908a5) (w 0xf241f68463069e 0x132438884c4869f 0x18fa134c04104d2 0x7a31fc0410012)) (q (w 0xe1422f401f8a8e 0xb5414c805107b2 0x13c214cc04105ae 0x18422a3c041075e) (w 0x7ac129471183ea 0x104167486b83da 0x12d41d48228859f 0x2434743a98962))) (q (q (w 0x7ac12848738082 0x1040018591113f 0x22de2d6859c9153 0x4fc4f185610819) (w 0x14245fc0af027a 0x120602084850902 0x6e2242c3430995 0x6e615582a502ca)) (q (w 0xeba145c0410515 0x1041dd43af8082 0x14602080508777 0xea265c04110a1) (w 0x10401c403b8082 0xf6602083d88073 0x1142227c041089d 0x10406b44518082)))) (q (q (q (w 0x2146020892881af 0x143227fc04109fd 0x1042a1450d8082 0x2602080088a87) (w 0x15d2003c041000d 0x10449345758082 0x17ee02085fa918b 0x19ca001c0410005)) (q (w 0x10434246738082 0x19be020866e8d0b 0x1a1a168c04105a1 0xa843af40418082) (w 0x1a162d986848d0f 0xf941f583e90d65 0x234616a80508d67 0x123404448d385ae))) (q (q (w 0xdbe01c836e91af 0x164c2c785030005 0x163c24a80028a07 0xb406c48e58b22) (w 0x110413b857e81b3 0x123409448e989c2 0x10b6216890a8253 0x1954335844b09cd)) (q (w 0x13dc36186e28897 0x4441c280508cab 0xf9c43088ef88b6 0x23be477845c91e7) (w 0x109a47fc18704a5 0x14cc30b490387de 0xbe413249058a62 0x2224448419b8336))))) (q (q (q (q (w 0x10fc41d840c84cb 0x241e1e1834c9113 0x2d4487c04b030d 0x78c11544e589ca) (w 0x5e20ddc1bd0376 0x1c017422b827a 0x252a488c3490696 0x9bc4a44913843e)) (q (w 0xfc402b4917845a 0x3542608903084e 0x180e30185da9207 0x15742aa81e700e5) (w 0xfc41f7867c80e7 0x1c004867c924f 0x24f61d183929253 0x2412023c2fb008d))) (q (q (w 0xd24017494181aa 0x121629884849287 0x205626c83411029 0x251617c82fb0011) (w 0x13322f4c5e90525 0xbec2d0494b84c6 0x259e107819c92a3 0x185a4b8c10112e1)) (q (w 0x107c210834b019e 0x262e0c28252930f 0x206a4c6c2311285 0x244422499588d2) (w 0x8bc1a949a38822 0xb64282859086a7 0x1bce1f986f285b3 0x269e3fe84690fd5)))) (q (q (q (w 0x3760b1808701b9 0x15d602883850ae9 0x158a23ac39b08e9 0x16dc25649a987ce) (w 0x27061f3845a937b 0x46a4e3c3690819 0x59422f49c9826a 0x84c10584f093a7)) (q (w 0x27ce431845a93c3 0xcd24fac9c70665 0xb7a1afc35f0626 0xce24fbc04d009e) (w 0x1624fcc367074e 0x27224fdc3f307ea 0x27ec22d49c98102 0xfd402d49fb90c6))) (q (q (w 0x27fe22d89fd87e6 0x280e00480070cf5 0x281643189d313fe 0x19f2503c29f0ac5) (w 0xfd433e4a0b87e6 0x285e003800c942b 0x28124f5c4d713d5 0xc544fa49fb93f6)) (q (w 0x27241f3845b0742 0x27ec4fac86102ca 0x2866495845a940b 0x93a3a2c7450f11) (w 0xc5402d424f845a 0x46450dc45b1256 0x27ec1f38a0510c2 0x281603082fc93f7)))))))) (q (q (q (q (q (q (q (w 0x1b5a008c0110d99 0xfd436f46cd8a6e 0x286e37e8a1a8dbf 0x71e10981c71069) (w 0x2419b804f106d 0x274c0e389ff10c6 0x27244e341c790c6 0xf9c22d845d133e)) (q (w 0x27ec4fa81c6906b 0x15c1fa845c838f 0xa8427a483782ca 0x71c4fd886308be) (w 0x218414f89a8938f 0x9420e3c9c7038e 0x59408d429f859e 0xfcc23149c78272))) (q (q (w 0x203a4fac00b138e 0xf8a4fdc7db10f6 0x27d60e3886313ea 0x27d24e3c9c708c5) (w 0x93a4fac1c708f2 0x8843cb4a1d84e2 0x1ec250fc7811012 0x84c2cc4a2190f6)) (q (w 0x2896137824e9447 0x142513c2310845 0xe344e34a2988fe 0x185a4e3c3f30016) (w 0xf8c0e34a2b82ce 0xa7e117829e945b 0x28b2351c52d0d45 0x1dba0e3c1c708f2)))) (q (q (q (w 0x28b63f387ab107a 0x108e2b182370845 0x118a517c1c909e9 0x71c18a83f3140e) (w 0x21ec40141c793ea 0x8140f749f58faa 0x11e419b4a078416 0xeb422d4a31875a)) (q (w 0x46a519c99f0666 0x5fc3cc4a35800e 0x28e621488ba946f 0x275e22f89d70235) (w 0x13ba51dc2e50f55 0x13a64cf84e90a2a 0xa5208ac11500ad 0xf244954a3d8576))) (q (q (w 0x9340da8250947f 0x168451f845a836b 0x14cc0cb84cc9483 0xda41fa89d69487) (w 0xcd44fc8863009a 0x275e1f383e3066e 0x218c257815d1069 0x116c22e836906ce)) (q (w 0x13d2518ca311466 0x28c2522c4ef041a 0x1fc01549d793ae 0x1b44097887a9463) (w 0x60e3018182825f 0x282301c09d0da1 0x4dc48641938326 0x117c0ae84b2921b))))) (q (q (q (q (w 0x29264b787c0948f 0x1b3a525c0870055 0xb0c3c44a4d887e 0x9942b24a4f856e) (w 0x1df4397879084cb 0x13bc522853894a3 0x87c4ad82a48a73 0x18fc34d800d039e)) (q (w 0x16842c581170a22 0x1b7c4e5845f12aa 0x294e08b845e92b7 0x275c43186df0c91) (w 0x295e02b86e094ab 0x218c36f89550cf9 0x256a36fc9d7038e 0x1b7c4038337009e))) (q (q (w 0x127c0e38863045e 0x295426c84d113ae 0x286a36fc3e3066a 0xb3c02882a50392) (w 0x1034058822f0662 0x1b7c1f38a3307ce 0x28ca50dc1c713ae 0x1b7c1f38a1b06d2)) (q (w 0xb3c4ab829e9437 0x286c1d684070902 0x275c0e3822f0dbe 0x71c2b0895a880f) (w 0x1364268886313ae 0xf9c19b804f066a 0x16c02b86cc8dbf 0x1b7c4de495780b2)))) (q (q (q (w 0xcd4268836913f2 0x71c00d46df87ce 0xfd44ab401b87ea 0x1a3c43f867092b7) (w 0x256c4b480050c7e 0x165c157801b14a6 0x101c26884d90dbe 0x218c19a83f513ae)) (q (w 0x1a8c52b401b87ce 0x218c1fa87f7148a 0x27e41fa867d07ce 0x6e00d83e706be) (w 0x22f219aca370f05 0x6e50a801b038e 0x290433e435f93e6 0x71c1af88610232))) (q (q (w 0x25521afc01b13ae 0x8dc2b14407838e 0x275c00d867d0ce3 0x13a2203c35f080e) (w 0x1b82274c4d109a6 0x11741c5811700b2 0x6c4eb86fd08b6 0x133200dc35f080e)) (q (w 0xb3c152435f8406 0x165c19788d0880f 0x1a3e4c2877e865f 0x1e4a1afc20706bd) (w 0x1ad4341868f8d1e 0x1b7e47387828d47 0x6c1f9831508b5 0xce243fc4790037)))))) (q (q (q (q (q (w 0x77c27a48d1875a 0x136e26d8338937b 0x10924f9c4d50671 0x1efa015c02f0056) (w 0x77420344259476 0x28820eec29f045e 0xa7e4fd826584ca 0x11fc0288a2f100d)) (q (w 0x6c1d6887f10c6 0x28561618796880f 0x1444318a2f0fed 0x6c1d6887f08fe) (w 0x27ec13287fa9437 0x6c23283211436 0x14e4403426590fe 0x118c23f811b00be))) (q (q (w 0xcdc1f9800b10c6 0x6c1d6826509b6 0x99445e840710fe 0x99600d847d038e) (w 0x11fc0288a2f13e9 0xeb4232832110c6 0x27d2203c87f0036 0x136e23284790642)) (q (w 0xce41b485b70969 0x136c274847913f2 0x118c09c811b02ba 0x275c00583f3062a) (w 0x99400d83ad080e 0x118a1b4c01b08fa 0x101e1f98009022e 0xf9c23181171405)))) (q (q (q (w 0x200a1f1c40707c6 0xf8c23c8321053e 0x14c42c5801b08ca 0xda44aa85a1147e) (w 0x27d214fc1c704ca 0xda44aa829f0906 0x6c23281c70642 0x11e44f941c784ca)) (q (w 0x9940e3801b075a 0x71e1c380088037 0x1022132c38700b5 0x185c144429f88f2) (w 0x9e421342898012 0xf8e23d8a2886d3 0x1aaa26dc9e112b1 0x1c43944e98466))) (q (q (w 0x12cc1b584b08a73 0x1bf44ec83e28d57 0xe0402848738232 0xfcc22e845b0222) (w 0x91611b824490ff 0x1082132c26513fd 0x244a1b2c42706ca 0x17c4964913856e)) (q (w 0x199623c866492b3 0x275e0ae813302f1 0xa7e1f3843b053d 0x165a038c2cb00e1) (w 0x1c31f49e18006 0x1a4035830e8c7f 0x120624088f293e7 0x164a439c23710e5))))) (q (q (q (q (w 0x50c12948f38006 0x12ca129c051059e 0x32c21049f5827a 0xe34361402b8056) (w 0xce019835c8197 0xd761de83b90931 0xca1dec2b10611 0x238c22f40338ba6)) (q (w 0x82c15345d388b6 0x15344fa844e8417 0x226644c88108a9b 0x289a428c8510b1d) (w 0xfd406c48e3929e 0x19dc23b40d987e6 0x1b0c2404477807e 0x19de3ad87568903))) (q (q (w 0x16a3adc3af0b2d 0x234c2c8494f8232 0x7241224487890e 0x12241458592848b) (w 0x5340b84489875e 0x27ee28b828493eb 0x1a1c23149ff8ffe 0x2400386ac8d0f)) (q (w 0x286e28b85988d5b 0x24ca510c47d0085 0xd941b449339392 0x59e0b3816508c6) (w 0x166a1b4c2fb0d35 0x1fda292c52505f2 0x169450d459b93fe 0x12061c584808b4b)))) (q (q (q (w 0x118a430c93310c1 0x4cc51a43a38746 0x21cc02b493382ba 0x174a4ffc2f71393) (w 0x1eea513c04d0762 0x20d44304a298c22 0x28be0b285a0906b 0xeee1dd81df05bd)) (q (w 0x1ff451ac6f90f6d 0x28ee1c5850e946f 0xda251fc2b11089 0x1b0a1b4c59d0426) (w 0xf2c1a74a418716 0x29162ff8170869f 0x295602f805d0a69 0xc2c0f9814b0211))) (q (q (w 0x13b404441098612 0x14bc499845f0297 0x11f435584050a5a 0x166c3ff84e30b4e) (w 0x230431d41f3946e 0x46c23144e38cea 0x46e02f800b070e 0x28121c3c2f90b41)) (q (w 0x1ca42ce44ed80be 0x117a499c45b0792 0x169c4994a058792 0x1ca2499c40508fa) (w 0x237c2ce821b140a 0x101452a893307ea 0x1da2499c5a708fa 0x24ca502c7e1107a))))))) (q (q (q (q (q (q (w 0x166c3ff8a3703e6 0x184417285e883e7 0x7cc3fd459b856e 0x17a630a89b483e7) (w 0x1856379811508b9 0x114e22d845308c5 0x16642ce834f0e51 0x11ec1be85d2869f)) (q (w 0x114a1bec05f009a 0xfb445d841f04f2 0x174e224897284f3 0x24ce3fb86210ffd) (w 0xfd4505497383e6 0x1c2c30b885c9417 0x11141b74a3785f6 0x158a1b7c4e70896))) (q (q (w 0x2154276822d01b2 0x132c1e2836f04fa 0x16ac2cc8a550e52 0x1f3206cc1f3117a) (w 0x1c221b7c7dd064e 0xcfc39f85731462 0x10dc1b2841f11c6 0xfb40f9897309ce)) (q (w 0x1cec1098288867f 0x16741a7859902ce 0xcfc27082790ae2 0x59e1f681f312e6) (w 0x9e61e0839f0451 0xf9c23c843d0811 0x1ce42968a368513 0x1dc219fc59d0b32)))) (q (q (q (w 0x15f21a7c7dd0cce 0xd9622480f90952 0x20d2225c5ab0e7d 0xd9c2e4887d02ba) (w 0x244a0aec479053e 0x1df42d585990a22 0x1fe43ff81f30f6e 0x18421b3c7fd12e6)) (q (w 0xcfc3d180c31236 0x36219fc2e30fbe 0x1d9c19f85070036 0x9f445e85ab10aa) (w 0x1edc4b9816706ce 0x3660f987ff0ffa 0x1d9a05ac0830169 0x5841d4844913be))) (q (q (w 0x16ac2cc82130dc2 0xcfe29687f682cf 0x13843e2832702ce 0x22f42d5859906ce) (w 0x1ffc0f987d312e6 0x1ff406c87910576 0x267c4e040d98f6e 0x7cc23c828902ba)) (q (w 0xf6428140d981b2 0x92a0aec5af05b2 0x2d60f5886b016a 0xe941d58a47144d) (w 0x11f446f858f0006 0x3640f981678b62 0xe2c35582288577 0x4dc09e845f0966))))) (q (q (q (q (w 0x7b449f82dd0a16 0x11f446f858f0a9a 0x7cc06c82bb0b62 0x117c1e084b281b3) (w 0x7ce09b813d125a 0x10e415dc2810afd 0xe9606c857886cf 0x15e21ecc6210fed)) (q (w 0x9dc52844a98b56 0x1ffa2a6c5811146 0x1e8c2a685718b56 0x1ad4311862f11b6) (w 0x1f7c3b382b70b0e 0x1df22c0c44501b2 0x11143d185cb0576 0x19430886b90b9e))) (q (q (w 0x36422285810ff2 0x9cc2bd45819266 0xa4403c815e8c43 0x174415b82e50b36) (w 0x1d9a0afc6110d5e 0x18842248791118e 0x57c3d185710a9a 0x198c31189910802)) (q (w 0x11cc23886b50d06 0x1f1419389210c22 0x160437887250e96 0x57e3db87d301b2) (w 0x57c06c85711261 0x1084225874c82bf 0x1ff2225c3ed0866 0x13b42d0415f82be)))) (q (q (q (w 0x15c6140857a8a9b 0x1c9a032c44900c9 0xf6c4964581813a 0x113c09e81370966) (w 0x11f446f858f127e 0x28840af815d0b5e 0x1e6a0aec15f0b5e 0x7cc16e434f869e)) (q (w 0x237c2c781ed127e 0x57c0f9c47d02ce 0x10e621c857e8ccf 0x199e0af85b10ccd) (w 0x12cc222838b0451 0x4dc09e857908be 0x237c2c7893f075e 0x199c2d8847d02ce))) (q (q (w 0x57606c815f02ba 0x2432020c1ed0081 0x271c379415f8536 0x77602781dc82cf) (w 0x259214dc213146d 0x13c4544667845e 0xcae319832a8d57 0x192a233c06d08cd)) (q (w 0x18cc0aa464b8c66 0xb64286850282ab 0x8dc4ab42d98b66 0x1d2e17488f48e4f) (w 0x5d622381750961 0x16bc26ec4dd0ae1 0x18c439c87688ae3 0x20d644987708c63)))))) (q (q (q (q (q (w 0x72c02c838d09ed 0xe3420341cb8a5e 0xaee27082ba9153 0x238e02e88a913fd) (w 0x72c11b811901f5 0x72e243858e81f7 0x73a243c21f0f09 0x27f4343490d93b2)) (q (w 0x13a4492468789ee 0x171c00486170c82 0x185e47186e089d3 0x202a320c0fb098e) (w 0x81c0de46df8dbe 0x118c3a3845c837b 0x246e2e381ba8e8f 0xaaa21cc27f0871))) (q (q (w 0x11240bc420b8416 0x16fc25984ad14a6 0x72c16b88d30756 0x72e2d8847d11be) (w 0x249602e805f1151 0xb0c3cd49339392 0x25ce1f188ee92cb 0x112443784e70af1)) (q (w 0x271e1f1887e9383 0x275a4e4c4a10af1 0xb0c2c049d98892 0x1fa43d6879b0ee2) (w 0x58425a49ff8fba 0x13c23d88ee9443 0x13762da84dc91df 0x1b8242ac27f10a9)))) (q (q (q (w 0xcfc51bc2f705ea 0xcfe2d58599117a 0x13220aec7ff02ba 0x130a1e5c4c50796) (w 0x130a523c3c9078e 0x27aa528c4c90e16 0x84429b4a538a6e 0x1dc2108c4c90986)) (q (w 0x1f343cd8785001e 0xd1c410400f8fba 0x294418c802e8a6f 0x208622d845d022e) (w 0x295e016802f0991 0x294433484cb0989 0xfcc1fa8a5694b3 0x256e1f9895a94b7))) (q (q (w 0x191a52ec97b0f09 0x1344b643a38746 0x4641d186fc8c8f 0x249433880568747) (w 0x24960ae8a5b0ce3 0xe34004852b0a1d 0x249452c887314ae 0x72c0ae8a5b11de)) (q (w 0x15241c6850e90e7 0x18fc110800c924b 0x14ac33a869b0012 0x12006c9250a22) (w 0x1bf412280070082 0x25cc3698671001a 0x21cc26b81cb11de 0x1a3a006ca0b02ba))))) (q (q (q (q (w 0x57c2b1422186de 0x141c0c481ef02bf 0x1743698203032e 0x1740af4197838a) (w 0x80e140836482bf 0xd3c40982c30f25 0x8cc0c480dd0406 0x1b4c0af82a503de)) (q (w 0xf8c0e2846514b6 0x141c0ae84c5040e 0x17452c81970396 0xf8c2038463016e) (w 0xbc410831908fe 0x84436983a31286 0x340e5815d14b6 0x1ad4341822081bb))) (q (q (w 0x1194409858902bf 0x135c15785631096 0x574369800d09aa 0x281c15441978396) (w 0xc641f18a53038a 0x72c283846308ba 0x255c26b86d30312 0xc641af41c58746)) (q (w 0x7be43f845b03de 0x7bc232815f0b09 0x71408b82a30d9a 0x65c2b182331026) (w 0x1b4c0c4850709aa 0xe8c4ab80dd09ae 0x3760e5815d001a 0x3720afc9430e99)))) (q (q (q (w 0x36006815d12b6 0x3762bc84450699 0x6260e484fd09e1 0x25cc4e383ed01b9) (w 0x133c28a89810312 0xb8c4ff40dd8b6a 0x129440980db02d2 0x8cc0ce857909ba)) (q (w 0x132429081170ac6 0x1b4c2da84c314a2 0xe8c410815f0396 0x342678a5b01ba) (w 0x272441c40db82ba 0x57e2da84cf0446 0x57c203831901b5 0xe8c52b89c71042))) (w 0x3426780dd14b6 0xd82ba 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222652312633348),(1,139101912670389),(2,1062978720179380399),(3,113261375897747),(4,113262785314974),(6,9372067506162419482811),(7,9371900862528698515608),(8,18791727109),(12,25502392365),(13,129758010237125),(14,140754200355017),(15,1085498917742411936),(20,13020315785),(21,972895731106463897),(22,13020487826),(23,13356253330),(25,118486831746674119514849304),(26,117658147291287),(28,11275534473),(29,13423018121),(30,13423149193),(31,15089778950057228369924),(32,15906611389),(33,1153060609002922204),(34,140754200436937),(35,9408807852129016660127),(36,22971103372340579086237702),(40,13691617436),(42,14942214005766452543494),(43,13020422290),(44,13020553362),(45,13893124242),(49,188022327468054),(50,136904768413849),(51,1531292598487588937),(55,14295785650),(56,1711436583582212125),(57,77380144857964063808143528),(58,208915598581789),(62,1860000941231734803),(68,140204713017564),(76,1261037034668236822),(80,10182836931263069331474),(89,878300893853974677),(90,586847658626514359212085313688),(91,954862087519248530),(101,1071985918628880557),(104,1121514518809600153),(107,1153060609002741948),(108,128108541468858),(114,9187325324955051458708),(116,770076078824237159944005296150),(117,175926021586973),(125,1148547112294113455),(131,856739739850376759401481732117),(132,6490593921116169915610224591593490),(138,120409543663771),(141,8080619774019072639132),(148,140204712829116),(150,1531399800871174173),(151,66526158290973),(157,88521290481813),(165,9408979019705007964363),(168,207266330951709),(170,4103821730130007016506864469820734805083553798),(174,136904634491092),(179,1058466322043101370),(184,1297054836638056472),(186,1153042464376086681),(188,88521290514584),(193,188182603630526434778317717508),(195,11544101029),(196,1085498367852109997),(197,12081004709),(200,161631296618535),(201,846834406221133245058214199317),(202,66528037683241),(205,9408879910273146044591),(206,100067236446375),(207,126455515512999),(211,1148547113099509926),(218,8597029514596345782420),(219,162730741145638),(220,66801195160903945496641682),(221,72544109294885952004866184),(222,72241877839982844467003528),(227,986399931912011934),(229,139104932815035),(234,17114800191),(237,97318457401512),(238,855786745685713044),(249,9445872513349918089402),(250,3121473),(251,1441321209710420013),(252,1333126515751460872),(254,170427993677846),(261,846779546229661850),(267,22818750469),(269,851282594758877330),(276,1080978823360118984),(277,103914654646424),(287,130305551278274),(291,8892375605648435888296),(292,8389042217),(295,828762948898160788),(297,66800678647564632935727268),(306,120960977592466),(308,70126220793699242125705382),(316,131955422748872),(322,17114734830),(324,136903896244420),(325,1139541013624758459),(332,9335110967618807767227),(333,77078208555454890702725301),(335,120410819076292),(349,1121515067961319577),(351,139104932921545),(352,169330495365149),(358,2515206976177037316018260806860804),(359,112162871140533),(360,8744675526429528965284),(364,16980517045),(385,1121523315305283753),(398,981900731069595851),(401,4095528490425236193286),(402,1477242805352472646),(405,13135540992945058021412),(407,626468994619286449688080244892),(409,112163609419970),(410,1135006073419169829),(411,116561924366530),(412,116561924391109),(415,140204444532923),(422,963883583378350274),(425,1139513522209980564),(427,1441220607819104301),(429,2292105426830165765949484571869188),(430,1477241706377764937),(432,140203705983159),(433,10920981438528873594905),(435,1121523864993865881),(436,77380661429852370615328892),(439,139652205445189),(445,104584258671142469903155226),(446,120410416455866),(447,1071986469458534605),(451,140203705950383),(455,119860459299015),(462,14021128846211247677481),(466,9445854488505041486010),(468,9445813948410941210784),(471,139104127639708),(474,1540282755446349903),(477,9298230999066229555356),(478,1441185969578876976),(479,188023938146383),(485,127558852665510),(490,1513254010252525640),(492,140204444623078),(497,14832853164),(507,1531292598890307604),(509,11363613230904304377892),(514,17114833134),(515,8080601756871784095918),(517,1711436583985127484),(523,7859159751647963676825),(529,972895731106463931),(530,1135009372893577279),(533,127008023158985),(534,136903627808966),(535,8117535783464169840788),(536,1396163716931960851),(540,1121523864993964185),(549,140204444442839),(551,139104396091548),(552,130307833176236),(553,986403780672569495),(556,1148554810352263384),(563,14020088490508136546308),(570,230284051237439880431824666628),(571,307037240588836579333829165060),(576,8781708645408997761211),(578,9408884439712907468966),(579,139649251942449),(580,9445872506752915431611),(588,1477227412391010374),(591,1139540462862295221),(596,140204444549336),(611,140203504820414),(613,131404995747998),(621,8707921652069984256175),(622,136905372278937),(625,93094889006653313203290148),(626,524942193923226597284973289618),(628,9408767321931125080118),(630,113812272791734),(639,132507057873052),(641,1153060609002799285),(643,138554573168874),(644,563012083210911804),(646,16980353196),(647,9298240007917838893258),(658,1153061708514123951),(667,8523382165834821042371),(668,1117005968963780728),(673,139103053717676),(675,1139541563380416668),(676,130857387442322),(678,1148548760756240566),(696,1139547611097014425),(698,8892402629446632571036),(704,26297272802366881110859801),(709,140203236245679),(717,68723436609562),(721,208915598581837),(722,140204713058539),(724,9187518980837935972488),(732,213856219611140),(733,1441184320042999840),(734,216055242866692),(735,140754468577483),(736,218254266122244),(737,14794631044877875544068),(738,7859128224800700661913),(739,113261375971486),(740,1121524415085543584),(741,11806479219253901189161),(742,140754199945369),(743,3547457),(744,3383611),(745,140754199961753),(746,68723436593172),(747,14315015698961427202052),(748,14499483139698522718212),(749,14610163604140780027908),(750,193132549993065123368197554182),(751,562996687229329433),(752,14351918195407746891782),(753,1148520721666203814),(754,14610172612439680614406),(755,2793753),(756,213858098962469),(757,3383639),(758,3383643),(760,3219733),(761,8120606725),(762,231453036691478),(763,3416379),(765,1153060608599883932),(769,544982288719847449),(771,3252519),(773,3350823),(775,3449129),(776,25502392379),(777,28186746933),(778,1058466873409683615),(779,77077692006095578021191854),(781,140204713058494),(782,140204444393656),(784,1153058409375260853),(785,3449141),(787,64080853794336300875415704),(788,3547445),(789,2629943),(791,3449143),(792,77380661222655998209228824),(793,2916357),(794,11438116335072815579174),(795,3088753),(796,3416411),(797,927843789497942074),(798,14430150834),(799,927837192025522216),(800,9408897949962838982843),(802,1071984270166581417),(803,138552223965364),(804,15436628114),(805,881438698402126525439001567260),(806,3252549),(807,2810185),(808,3449161),(809,3481929),(810,1071985917487956135),(813,132506654728361),(815,14430150854),(816,66526628192329),(817,3449173),(818,1153054010456580297),(819,8744810636617776013466),(820,113262516822174),(821,1153058408301502617),(822,130857454854183),(823,9445872506752915439797),(825,1153060609002799291),(826,927840490963058740),(827,1153060608600137909),(828,130857387212871),(829,15705063570),(830,17047240850),(831,140754602647711),(832,3416421),(833,3449189),(834,16980517051),(835,71939757223187210789445804),(837,3187055),(841,1121517267924459716),(842,66528037683280),(843,3481969),(844,14832083065),(848,1121523315305259177),(849,1716000112969580612),(853,9445872475962764271764),(854,954876382378442836),(856,27985420348),(857,14295916630),(861,954870333856481429),(862,1333127614860410916),(863,544975691784421384),(864,1139515171880214698),(865,130857655943341),(866,1121523865061073065),(867,1116993324109987880),(868,1153058409979240617),(869,11806425146921314607145),(871,8117540287063797440665),(872,66526158290964),(873,14094393525),(875,1071983718733037726),(876,14228070405),(877,8781695141206379839646),(879,13577938677308997992558),(880,126457663045790),(881,102266125508775),(883,1148521271623344298),(884,1441185969645805593),(885,8781708636061336715436),(887,1121523314298650777),(889,129207382008003),(890,202317723590735),(891,139102651064468),(892,8389599291),(894,120960977428627),(896,1121523315104096440),(898,8389599277),(899,972895731106373791),(900,828761849185239188),(901,131405465313438),(902,17114800366),(904,21542969403),(906,68723503702036),(908,76171182144862936817508547),(910,14295670931),(912,70125667485961969869537416),(913,1085498367583789254),(915,76775645036653652596973747),(916,8855513644349823500479),(917,1441220604195168304),(919,169328750534697),(921,186923151433805),(923,1333157302144147464),(924,1153061708111470767),(925,140754603040975),(926,208915598368813),(927,140754602746007),(929,1121527164602491046),(930,837768498012176421),(931,8634062630277011226778),(932,27985420347),(933,1414162722144378906),(934,136903627784390),(935,77380107883402326869377224),(937,8670956118424228823199),(939,1153060608600146101),(941,1139539913106489500),(943,105015844110507),(1034,1040442027928903849),(1035,1071986469458452675),(1036,23958888508),(1037,68725651447876),(1038,14462598659850004201478),(1039,23575750718057935685074948),(1041,127008023134409),(1042,25502392373),(1043,1058466873409683663),(1044,2547833),(1045,66526762426390),(1046,3383607),(1047,91817341599799),(1048,22971214012267127004774404),(1049,210472778224640366429933191172),(1050,11364338347279024357429),(1051,990912327565435039),(1052,77380144830941916288123055),(1053,14832804012),(1054,1396163717401862169),(1055,8117526774615245340820),(1056,140203705983135),(1057,186926976696405),(1058,66524480446484),(1059,3088741),(1060,140204713058511),(1062,140203773345882),(1063,140204444623086),(1064,9445872508950931808405),(1065,136903627808918),(1066,140204444131481),(1067,140203773083706),(1068,70126220762173494508462216),(1069,136905372786904),(1070,1121496924677259414),(1071,2531449),(1072,8117553797861740069022),(1073,14228742341),(1074,3416405),(1075,136903627784342),(1076,1044962120432009384),(1077,1067454278904684692),(1078,20669964333),(1079,1153058408301404313),(1080,1040432131384615062),(1082,68727597662261),(1083,1414164371814653994),(1084,8389599324),(1085,66526628192324),(1086,14698586266),(1088,127558852329583),(1089,14430150806),(1090,22817710085),(1091,3416445),(1092,959382180894810260),(1093,1153061708514517182),(1094,8117540287063797637315),(1095,3481897),(1096,208915598639163),(1097,1387155418501259289),(1098,855787295844245658),(1099,1121515067961417897),(1100,28254912760),(1101,2629753),(1102,3514649),(1103,8744603467186022228116),(1104,3416373),(1105,1153058408301519029),(1106,1153058409979633880),(1107,208915598639157),(1108,8670956116224668819630),(1109,1071984270166909129),(1110,140754603008207),(1111,8389599285),(1112,1148521271623344282),(1113,1071984270166646953),(1114,1153058409308422345),(1115,17114734782),(1116,1121523865061089461),(1117,120411020517526),(1118,17114800318),(1119,65289853400927223747420313),(1120,169328750534692),(1121,11437949715081815580710),(1122,140754468692181),(1123,1531270607113986073),(1124,1387141124380139545),(1125,140754602647735),(1126,170430141227039),(1127,1540278906014588953),(1128,121510263587013),(1129,139101912670395),(1130,140751448309853),(1131,140204713017557),(1132,170428262178838),(1133,1396163717200535577),(1134,1121499673590669476),(1135,140754468692156),(1136,1153058409375244457),(1137,9408897943914652590239),(1138,1153060608667197621),(1139,202317723713577),(1140,1121513418693992617),(1141,66526628192276),(1142,3088727),(1144,1333127614860410888),(1145,1153060607593382069),(1146,1414164371814653978),(1147,1387155418031357977),(1148,169328817643561),(1149,27985420380),(1150,140754200363221),(1151,6936804533563573993620),(1152,14094360757),(1153,8818584116956870533279),(1154,1148549312122437783),(1155,963885232645791938),(1156,140754603040999),(1157,118761685950662),(1158,70729171052474814881423514),(1159,11275640989),(1160,1040449724778659998),(1161,563012083210739753),(1162,945863136615252148),(1163,1040435979809628329),(1164,140204713058535),(1165,594281344155407496812338331784),(1166,202317723467817),(1167,14094393527),(1168,68725651447881),(1169,140204444573927),(1171,17047412947),(1172,139651802579102),(1173,128656686538949),(1174,8634067138824441004186),(1175,140754602614943),(1176,140754200363223),(1177,1058466321707524255),(1178,1153061708514156719),(1179,1153058409979224233),(1180,170428262178854),(1181,128655343722557),(1182,1053963823470985419),(1183,112712626946228),(1184,9408915964910835785879),(1185,127008023044242),(1186,1148531167764930743),(1187,131957302050973),(1188,8523251547150365376681),(1189,8781690619464139595927),(1190,1085498367852257482),(1191,986402130868265115),(1192,140203705950367),(1193,17114316911),(1194,140203505017022),(1196,8634067138824306417818),(1198,9445818464106941358256),(1199,25301065788),(1200,8389599292),(1201,170431751839791),(1202,139650057347133),(1203,105015575642279),(1204,1062978720179642575),(1205,1071983719337287846),(1207,139650191056955),(1208,225328058917425861911772184580),(1209,1058466323049701548),(1210,1153058408100192409),(1211,1387248334481612853),(1212,66524413337641),(1213,1441214007326769193),(1214,1657386792661942313),(1215,118211795673241),(1216,1085496718383702214),(1217,186923084324941),(1218,195717633581097),(1219,8523368657784919146649),(1220,10920801280799883444249),(1221,6936804533563641110676),(1222,1040449724778717363),(1223,1387155418434150429),(1224,195718774595620),(1225,1333126515751460900),(1226,68725584339012),(1227,98966449619093),(1228,130857386434599),(1229,1121523315238387913),(1230,208915598368821),(1231,13624737989),(1232,22951944199),(1233,66498779337643686885818421),(1234,120960709206164),(1235,1135033564565053525),(1236,14698586290),(1237,202317723713553),(1238,117661368910023),(1239,120411020501140),(1240,112163609436357),(1241,1441214007326769199),(1242,163830319898661),(1243,544982288182976537),(1244,121510330073178),(1245,810733705035440277),(1246,1062978718233239725),(1247,1085496718383702182),(1248,9445854494003337691289),(1249,231451224612900),(1250,1387141674135920659),(1253,140203236384958),(1254,990910129817403588),(1255,120960709206212),(1256,208915598319661),(1257,990912328102305951),(1258,1153051811500458189),(1259,10805797016),(1260,136903761600667),(1261,8744603470484557111450),(1262,1143997874074738711),(1263,382843355748802585),(1264,1139540462862434485),(1265,7859159753297432559769),(1266,9187437918794227794073),(1267,1153061703145193624),(1268,66526292525078),(1269,75264413970655471931408558),(1270,860289795624386715),(1271,210470662272342588258800156676),(1272,186922681573396),(1273,21475344401),(1274,1297054836503805975),(1275,138552223965370),(1276,128107333427397),(1277,17114734827),(1278,14698569935),(1280,1153058408234295449),(1281,128656686301342),(1282,11438035285670671925303),(1284,563012079788154921),(1286,1657495094758400047),(1287,17114833086),(1288,563000534983155732),(1289,186922681638989),(1290,1116991672023973949),(1291,8855365003568129228912),(1292,8634067138824709456069),(1293,140754603090155),(1294,824258248618221716),(1295,74962256064002689709572206),(1296,1153040265822855327),(1297,140754602680495),(1298,824258248953856148),(1299,8744743091970220966046),(1300,1711499812279394416),(1301,113262516879511),(1302,93701049143017296670720062),(1303,140203705753755),(1304,13020356757),(1305,986403780538441922),(1306,126456320467065),(1307,1148544362642661563),(1308,120410953392278),(1309,76171182144862937220243660),(1310,11585118260682169860122),(1311,66524413337620),(1312,1071985918628978861),(1313,1148544911861473449),(1314,1765429197884588056),(1315,127558852665547),(1316,139650460467263),(1317,13020389527),(1318,990909030104211609),(1319,102266662002749),(1320,1044962120969011358),(1322,1080995317913796767),(1323,127558852558994),(1324,1044962120968954014),(1325,127558852763859),(1326,11807060213846025683004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471401 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29044fe83e308b5 0x15fa06dc38b0a52 0xce422283750366 0x2014351858481bb) (w 0x130c19083c501ba 0x46402d8347063e 0x116c231846508f6 0x1b4c06d83cb148e)) (q (w 0x72c0ae800d13fa 0x14dc393856281bb 0x72c06e85070036 0x57400689fd01b6) (w 0x1eb441e877081b7 0x276422f40dd8fd2 0x79c1f184b3095a 0xf6c523855d0aaa))) (q (q (w 0x36c26785b50a3e 0x1312006c15d001a 0xab206dc209041a 0xbd4501415f921a) (w 0x248c2d588bd115a 0x130a0b4c00d02ba 0x162a0cbc531068e 0x9fc37741b385ea)) (q (w 0x5a417b88bc838b 0x4e408d4169801a 0x1c2208dc46308b6 0x114c135413989ca) (w 0x296c26484cb0632 0x66413b874314ae 0xc6452841cb89ae 0x16c40f941e7948e)))) (q (q (q (w 0x7ce2d8857883df 0x66413b82691291 0x81e2948a3a8407 0xa22108c52b0c89) (w 0x8861f384791432 0xbf40b289150e8d 0xf2423c845a8447 0x8861f382210b32)) (q (w 0xe92122c99f09ed 0x14b451b4269887a 0x190411082690b32 0x18b2110c22104d2) (w 0x6f2134c2b70d62 0x254a0dec91b0e16 0x2401442a385c6 0x14b42404029800e))) (q (q (w 0xce61898a328553 0x9b2110c5ab0441 0xf9c48f4035806a 0x9842b984c8869f) (w 0x46c4a285630b3a 0xd3c4cf83391466 0x187411083e70512 0x98628e884e8237)) (q (w 0x141a1a7c5310a99 0xd7e2b9801b118a 0x6cc5198197080d 0x187411083e706be) (w 0x10f422c8289133e 0x9f411c41978442 0x28cc005856310d2 0x8841f3835f0672))))) (q (q (q (q (w 0x65c144861d0236 0x15220cbc22104c2 0x3ec11b82a91152 0x8e61f385630a4e) (w 0x83c4f542a98442 0x59c1a681a70986 0xaa42938955069e 0x112c110811b032e)) (q (w 0x88426a84a88237 0x19ea08dc11b0882 0x116c37e8117038e 0x6cc1f3847910fa) (w 0x71e37e8264832f 0x65a110c51d0509 0x169c46241978472 0x201449d85868473))) (q (q (w 0x15944014265910e 0x8e4132c2650d3e 0x69a08dc11b032e 0x25540b2834d0cd2) (w 0x11e443e88270de6 0x250a08dc3e70236 0x28e443e865f010e 0x96c3d540878236)) (q (w 0x65e04387f68237 0x2582154ca55145d 0x9c413343399276 0x1cf40fa8356869f) (w 0x1bcc519886083eb 0x209c07d86e086bf 0x21c0cb847907ce 0x21c1af8196810f)))) (q (q (q (w 0x21f408a83e708f2 0x21e0cb84790de6 0x227a08ac8e30a71 0x1d1a0cbc9e10006) (w 0x21a1afc3c70632 0x3c44d7429f853e 0x12bc1ba813302f2 0x6c02f83d7078e)) (q (w 0x116c283829f1256 0x11e421d887d0472 0x227a00dc08707ce 0x69c32440f18082) (w 0x15c02c85c7005e 0xf9c23c86f3104e 0x2044d7401b8036 0x21c43e843b0036))) (q (q (w 0x8e60e786e68037 0x121214fc35f08c5 0x29644aa435f8332 0x19921b2c05d00c2) (w 0x6e043801b0b5a 0x1762043c4d70421 0x74c14743a38566 0x1ec20e9c2b30612)) (q (w 0xc9c3e4428f8df2 0xf8e004867a874b 0x1c7a203c3270da1 0x1106013802313d2) (w 0x112e3dc82e50f49 0x17842dc80c700c5 0x8b4066834e80c7 0xbec4a28a16819b)))))) (q (q (q (q (q (w 0x14fc509835a869f 0x114e4d588850a82 0x116608b82f7054d 0x170403180c703f9) (w 0x1a1a031c5db0bae 0xbdc36b838b1482 0x13a20fec9550a4e 0x95417984c71266)) (q (w 0x149c17d86d684ab 0x240c023448192aa 0x129618c834c890b 0x1ad2263c6970dbd) (w 0x135c47044cb8bea 0x25a4513820689cb 0x255424082fb0716 0x13a637c879c840f))) (q (q (w 0x1fdc2d381b304c9 0x141e299859884cb 0x9961328a230b39 0x148620282130b39) (w 0xc3a295c66d04b1 0x14de10f818f0bba 0xf8a2a4c5a71009 0x11f4132867f0dfa)) (q (w 0x16fc4ac43e3915a 0x167423e816513a6 0x117c2df892c8a9b 0xf8c00388df0436) (w 0x153423e8265115a 0x86e2a488050fee 0x119422c856108b9 0x45c2c38585055e)))) (q (q (q (w 0x280c2b6869f110e 0x97a132c21b04ca 0x247212fc9e91332 0x71c13243e388ce) (w 0x1eca0e3c21b0d32 0x71c19c42658df2 0x185a0e3c8030436 0x25f20fec0fb03fa)) (q (w 0x1e0c29b83bf076e 0xcec1a6841909b2 0x63406481a7098a 0x236c31a88d9025a) (w 0x1a5c41685eb0b9e 0x1a9434e86a910ca 0x1cc43df85690d3e 0x1eac3f387db0eb2))) (q (q (w 0x14dc3ba421b8a4e 0xd3420c84d90dea 0x69c0a884c50676 0x6343a489a113e6) (w 0x97c12c883d0192 0x1a5c41685eb0b9e 0x1a7c352869d0d52 0x59c17185270ad2)) (q (w 0x59c10d826512aa 0x169c0fe895505c6 0x86c274801b038e 0x7f44aa816705c6) (w 0x86e0e385a70036 0xa4c15a83251061 0x1efc39886ff0eb2 0x2ec07f81d30676))))) (q (q (q (q (w 0x10d4251876f08ba 0x63405c81a71176 0x20b42e7863511b2 0x1a7435485f70ca6) (w 0x1f2c2b2869f0d4a 0xb8c2d387ab0f7e 0x74e1f6882312aa 0x1d405d80671061)) (q (w 0x2e445d84350ec6 0x20b42e7825b06ae 0x1a743548865110e 0x1d043d7856d0d3e) (w 0x255417186dd0e26 0xfb441181d3051e 0x7f40e986f90036 0x7f410d81d309d2))) (q (q (w 0x1be44054075838e 0x169c0fe80750f76 0x42203ac1c70b5a 0x544148829300f6) (w 0xadc17281f511b2 0x20b434f85f70f6e 0x159c35485cf0d3a 0x113403dc7fd09d2)) (q (w 0x1d43fc85a703fa 0x95203ac5ad038e 0xbe424040bb81f6 0x74e3db815192aa) (w 0x1be42d381510ff9 0x71c03a80bb03a6 0x2ee0048a1680eb 0x25cc23180cb129d)))) (q (q (q (w 0x32e1c5852d13fa 0x169c296837d1475 0x71c03a80cb0b5a 0x122414c859480eb) (w 0x10140a589d283eb 0x9d40df414b88fa 0xc240bd863f042a 0x173c31884e312f6)) (q (w 0x1a7c35489b71142 0xbf401485690562 0x52c31d86ad0cea 0x167417181f501b2) (w 0x11f433b85210a4e 0x52c05d801b080a 0xa62d285210b3a 0x74a05dc9090ff9))) (q (q (w 0x2424226807b0df2 0x1d401481fd0176 0x286c3fc4029838e 0x71c03a80291212) (w 0xa60e380750e76 0xa40e380fb0229 0x186403c800080eb 0x12ec14889b50806)) (q (w 0x1a0c33185d108ca 0x3fc35a86af08ba 0xd342cd858707da 0xd9452184d9074a) (w 0xadc3ec872d0df6 0x1e042d0816703e2 0x14bc3a486430b96 0x20240e3801b05ca))))))) (q (q (q (q (q (q (w 0x1d43de880f0b5a 0x1ea43fd80290b4e 0x119441b407b8052 0x1f6426c87c91242) (w 0x25540b3880f0036 0xa40e385a700ea 0x18b403d85390a56 0x1d2432185cb0f02)) (q (w 0x1ea40e382e50a4e 0x1ef440785ad1012 0x1d601485a700ea 0x1fea03dc1410775) (w 0x1fea03ac02900ea 0xa40e3807502a2 0x71c48487fa80eb 0x81a03ac02900ea))) (q (q (w 0x168402f82fd0b5a 0x14b420280610b32 0x1fec0e380750196 0x7bc40240298052) (w 0x6c0ae81691246 0x215c2cc40758052 0x6c01481690b56 0xfcc1fa80568177)) (q (w 0x366489877e8197 0x144403a80bb09ae 0x57449185ab0b32 0x984400801b0052) (w 0xa400d815d1246 0x674470822280eb 0x27b4456829f0992 0x1d445e85ab0a0e)))) (q (q (q (w 0xa40b4815d1246 0x141c17e80cb0036 0x6c0b485ab02ba 0x36203ac029117a) (w 0xd3c31d80070396 0x22f403a892f06d2 0x9840b4892303de 0x6c0ae88ad0a0e)) (q (w 0xa42d585990a22 0xa61d287d88037 0x1d60a7814d04b5 0x2ee433873f0e99) (w 0x20b446c80b91175 0x1f0415888930c3e 0x1eb43b887dd001a 0x11a450840cb8f36))) (q (q (w 0x1fd40f988130586 0x1f741408771013a 0x1fa207dc27d0f36 0x1f0415885810196) (w 0x1eb43ee82810ee2 0x34524827d0f36 0x572065c27701f6 0xa065c0cb0606)) (q (w 0x16442c780fb8922 0x22fc07e41158b62 0x3f6058827f0886 0x52e1f483eb0cf9) (w 0xe4a0a8c3c50969 0x27e418f839f0782 0x6fe20087dc82cf 0x23920e3c4d70405))))) (q (q (q (q (w 0xb5428641cb8082 0x1f720e9c5910b1e 0x20d20f7c6231126 0x8f44c841f58c46) (w 0x7f633186830802 0x81e2c985010a19 0x1f741a8836f03f9 0x21bc47c878483fb)) (q (w 0x7f40fa84490b62 0x10020fac7dd0c46 0x19c25d81811066 0x1cd438181f51026) (w 0x1f7433186830eba 0x19e44c835106de 0x9620fac5b51261 0x147c03941fd92de))) (q (q (w 0x88e19387ca8437 0x91a11ec3f70802 0x133c2da88e10c42 0x241c030821a84ab) (w 0x15e42228255069a 0x133c2da88e103ea 0x233c327835883eb 0x1f6c3f382230062)) (q (w 0x1f2c3b787830f56 0x674107859e8437 0x16d4267851d098a 0x16d431088e1100e) (w 0x36c27b420f899e 0x83c28a84c5033a 0x23840fa82470632 0x36e26785b50c42)))) (q (q (q (w 0x1fe384807f0271 0x13ba09cc2e31129 0x7d64c08515071e 0x142107c2b50745) (w 0x5141d68315137a 0x4fc0bc42478082 0x97e25684b504ab 0x208a130c7110e55)) (q (w 0x9961a28721062e 0x9fe02581c90a8d 0x222147c48d0819 0x7b6094848d03da) (w 0x81a14cc48d0085 0x69c50142078516 0x24003802f0b8e 0xf8426f8374800f))) (q (q (w 0x1e00386e08013 0x24a20e9c20703a5 0x3ec2c84007800e 0x392103c5a70112) (w 0x78402880e58286 0x164c1d8822f0372 0x3920a1c2d30b22 0x20435540e58096)) (q (w 0x3942fd80510cce 0x16442c983b1045e 0x120c00640e585a6 0x164c07281430036) (w 0x1672006c5b105a6 0x145c27840e589da 0x143427c859103be 0x124c2fd40438086)))))) (q (q (q (q (q (w 0xbec00341438b26 0xa7e21981f28373 0x1a18ac73b000d 0xc6617c82fb06be) (w 0x2bc1a7c43f051d 0x95612a84ac86bf 0x2622380370011 0x1edc3d188db0ecd)) (q (w 0x1da4491876686cb 0xdd61cd891c86d3 0xdf63ec84690fe1 0xe4e3ee84690fe9) (w 0x6641d1c4d3137d 0xeb63a9838e874b 0x4e21d8c38f14b6 0x161c12c879b055e))) (q (q (w 0x20b41d1818d104a 0x15b434f869d110e 0xe943d681cd0216 0x204c32d800709fa) (w 0x13fc2ae83db09f2 0x4e628a84d30aae 0x13dc1d1c3b11301 0x1c09c84fd0a2a)) (q (w 0x25742ae83db0cb6 0x134c28a88110aae 0x1cac31581fc8273 0x15541cf83a28763) (w 0x12ca1dbc51509de 0x229a129c17304a6 0x5cc129879b11aa 0xedc27d84ff0aa2)))) (q (q (q (w 0x1f042b6869f110e 0x1eb40c688130762 0x234a129c811042a 0x15542ca86e3073e) (w 0x13e428684f109de 0x14540d781ad04a6 0xe9409c822709a6 0x13ec1ef8554835b)) (q (w 0x134c0d684c4835f 0x1a6440941ad8a2a 0xc4444a896484a7 0x5ac0bb822b13ae) (w 0x15a435485cf0966 0x204c13087c104a6 0xbfc1ed855509f2 0x6bc02881ad000e))) (q (q (w 0x4e410a8227044a 0x1eb426985151022 0x134c0fa4139874a 0x8940038969009a) (w 0x94e23487dc835b 0x1340d683a309dd 0x6b611384d30a2a 0x27a2130c3f70fb9)) (q (w 0xd341bb844713ba 0x9821d1c33b0fd2 0x108404784290122 0x21941d1892701a6) (w 0xb402f85690d3e 0xb408982370986 0x13bc3e083a10706 0x134c0c681b10762))))) (q (q (q (q (w 0x8541d287ad1026 0x6b42ba87f500a2 0x134c26282270a2a 0xdfc003402d8a2a) (w 0x14540d68051005a 0x154c2a78225044e 0x1be43e0402d8b66 0x4f409982a701a7)) (q (w 0x2c43ee41139026 0xabc3cd8469028e 0x1fd44b088250b0a 0x15a434f88871026) (w 0x7d452d86148267 0x156425383db000e 0x43423041ad8a2a 0x7340858132821b))) (q (q (w 0x42e086817309ee 0x42a086c26903f9 0x44c099410b875a 0xd1c017810f046e) (w 0x42c00382ff104e 0x13f427f85150986 0x196c0d6810d0f82 0x134c4df818d005a)) (q (w 0xe943d685b31026 0x42e2348878805f 0x52c3fa810f8fba 0xba089c81314b6) (w 0x204c26981130d32 0xbe40881390b66 0xbc27d83df0ab1 0x14544088139005a)))) (q (q (q (w 0x1614409402d89a6 0x16c02c8006805f 0x2d4285405780ae 0xfcc02b4059928e) (w 0x14a4375405b87ea 0x158431340b580c2 0x4ce0f581868227 0x1d5c2c783ab0a15)) (q (w 0x107a09cc50d095a 0x1740de414b8692 0x2a402b41738376 0xbdc17a80068153) (w 0x6c6456859d035b 0xbfa0dec9470b21 0x59615582a502ca 0x1724020849100b1))) (q (q (w 0x14b41e2894713ce 0x1124202859d0536 0x3ec0a14059822a 0x138415f40fb8eae) (w 0xfc41f7805683d7 0x7f6117856303eb 0xaaa10ac52912d5 0x16c42e94225845e)) (q (w 0x146428d8006844f 0x16d41b1880c84c3 0x8de11b805684d3 0x452118c23100ad) (w 0x1063ab81430082 0x1d3a0dec2db0379 0x4fe1d4804d027e 0x1e0c14dc3271329)))))))) (q (q (q (q (q (q (q (w 0xa9e3bb87790ef6 0x1440f284a10abd 0x16440a285790922 0x11420a2c5af0b1e) (w 0x7960a2850509f2 0x164c09e801f109d 0x16bc0f28145089e 0x1da444987d4803f)) (q (w 0x20b450242ab8f26 0x10f4155861f0f4a 0x15c428182af0866 0x7c52484f90af2) (w 0x7942c986730d92 0x15a00fc1450b5e 0x16bc47e408f811e 0x186c29281b8828b))) (q (q (w 0x16bc141800f1092 0x7c0f285030892 0x5142d785790af6 0xa3a00fc5af008a) (w 0x35e06b848d10a2 0x51600f84cf0ffd 0x51400f84cf07b1 0x3be077826a803f)) (q (w 0x516296852f000d 0x4fe1d4813f02f1 0x4fc0bcc1610751 0x5441e28254827f) (w 0x956124881283cb 0x1e12033c0670c25 0x9ae3cd825584aa 0x62a15fc2f7000d)))) (q (q (q (w 0x9dc2d4885903c6 0x110c14083028317 0x62e26b818a83c7 0x34217fc8190975) (w 0x242440040d183ea 0xc0e40685ab101a 0xdfe2c984970bf5 0x41a181c3030ff1)) (q (w 0x8fc277410786f2 0x28721bcc99f0e32 0x14a436d4383815e 0x1752108c211000e) (w 0x1f743b8879b013a 0x269c3e943a38f82 0x9a613487708753 0xeb638e806f00ad))) (q (q (w 0x22f417b82f50629 0xbec18a43b18b56 0x32420d43158e72 0x79420243b7893a) (w 0xd8c3fc43bb8b4e 0xf163be87670f8a 0x47208fc00b023d 0x2c05b411d8016)) (q (w 0x2de11a80568017 0x15a040c08100ad 0x21402b423587d6 0x2360468056810b) (w 0x15a041c08300ad 0x46402b408b8116 0x29605280568233 0x15a053c0a700ad))))) (q (q (q (q (w 0x2ac02b40a38146 0x2ae1f4823480af 0x2da11ac01b1099 0xfbc0a543d9902a) (w 0x32e00d80ca8297 0xf0e11483c31215 0x16721edc6090321 0x23aa1f5c5a7062a)) (q (w 0x10b4132409b8136 0xe426a834506e6 0x12ca132c437112e 0xfbe1d5837393ce) (w 0x1d5a1f8c5ab1381 0x22f20e5c37f0396 0x248c3e04315862a 0x39a1f9c7b70f72))) (q (q (w 0x2f404a84010bce 0x6a44cc8358812b 0x39e1ec81c6817b 0x10220d4c3a70785) (w 0x2ac48041c78156 0x1442d889f686b3 0x279401e81e901fa 0x8b40f189750706)) (q (w 0x61a07ec2730e02 0x8b412681e90d42 0x216a0c3c273049e 0xec0c541e3887a) (w 0x80c0738065045a 0x16c400e40e789ae 0x62e25c83fa803b 0xe6c2de89850065)))) (q (q (q (w 0x80e2d982988067 0x93e2eb81810975 0xa66214834b083d 0x58e52581630239) (w 0x107a1d3c349016d 0x11a447d43c383ea 0xfd6234866087b3 0x278a1fbc94b084d)) (q (w 0x1cfc20f43fb84e2 0x1274060841a886f 0x110e15f859c8183 0x113e22284e10951) (w 0x158a228c5ab0361 0x11443fb4459811a 0x1d5c3c843b18762 0xff446384650752))) (q (q (w 0xea63e988650fee 0xc9c1d4862d06c9 0x6c3e287d30ece 0x10f422284490b56) (w 0x11a444843a98762 0x16ac18a87f687fb 0xea621987df0752 0x1e4c45082b10555)) (q (w 0x1e94171883d0c5a 0xda622483688557 0xda43f082ab07e5 0x22f4219843d0892) (w 0xaae1d883a91246 0xbe417d88ad000d 0xea445e85ab0556 0x67444080d88557)))))) (q (q (q (q (q (w 0xfcc19d821b1002 0x13b452c805d10d2 0x21448786ba81b3 0x44e2b187090226) (w 0x12cc468893d063d 0x44c2b0823102ce 0x1114224843d0036 0x16ac15584e51246)) (q (w 0x22f40b085770752 0xa9c321897a8227 0x86c15b88010e92 0x14cc266416787e6) (w 0x44c27682fd0cd2 0x59c19d84ed01b2 0x248c15580db09ca 0x22f417183b10752))) (q (q (w 0x10cc21e8449088a 0xfca06cc01b0b56 0x198c35a880507fa 0x18344784113847a) (w 0x1f5c3bc80310e92 0x44c3ed87c30eca 0x2440c687ed07e6 0x8b403f870910ba)) (q (w 0x112400d80d904e6 0x139449183b1087a 0xaac06d84450b56 0x3a441e407f8752) (w 0x30c3e3877f064e 0x11141b487e10f4a 0x248c15584e50faa 0x10f445e82e30752)))) (q (q (q (w 0x16206cc5ab0866 0x10f42d5862104e6 0x1fc1d482ab01b6 0x140429a405981b2) (w 0x166409f8139003a 0x39408a801f10aa 0x342d580591146 0x1dcc41e8760801b)) (q (w 0x173c3fc8309043e 0xadc35a86b90c5e 0xfcc0ea87df0c22 0x16ac0fa80ba803b) (w 0x97c076857c803f 0x16ac02f83d702a2 0x28aa03fc70d00b2 0x16ac03f859d0426))) (q (q (w 0x293c284407f8e1a 0x1ff400e85cd0606 0xbf40b084b5079e 0x7c28887f7062a) (w 0x11438688bd0426 0x16ac02c844f116a 0x1642d588b5067e 0x16ac45a833e803b)) (q (w 0x174c1dd401f80b2 0x16ac3948a5509da 0x2142b140bb80b2 0xdb407b800b0106) (w 0x5d425a8493091a 0xc5417e828302c2 0x74006801f0176 0x15f402288b5089e))))) (q (q (q (q (w 0x1fc02c85ab0952 0x2e38688bd0426 0x363d084690f3d 0xfc409f805f03c9) (w 0x16ac02c800b0e1a 0x152c5108006803b 0x1674109801d0a46 0x1c3402c85ab0952)) (q (w 0x1c02f8178803b 0x14742998531117a 0x1c3402c85ab003a 0x173c52e400b8016) (w 0x204c52786110d72 0x7618183f31492 0x1ffc00fc14b0845 0xa7c0328367003a))) (q (q (w 0x76005843303ea 0x1ffa02cc00b04d5 0x2c02c805f89ae 0x6a4349401d803a) (w 0x1bdc24680f3096e 0x1f0202cc5b10866 0x1a24314872f003e 0x1e140bf87dd1322)) (q (w 0x7d400587cd0f36 0x16421985b11402 0x742d8857d1382 0x28243c2401d8866) (w 0x34400fc8130f5a 0x10e4181800b09ae 0x10cc00e866b0b62 0x7f400587ff07e6)))) (q (q (q (w 0x7c406401d803a 0xccc02b840e80b3 0x10cc0a583e50916 0x19402b89a480cb) (w 0x2c3ff84330296 0xc4c518885280cb 0x1fe34989a5085a 0x10b44dd89b1081d)) (q (w 0x1fc245848f10a6 0xf9400e843300ca 0x1fe2d381b080cb 0x144429e87370999) (w 0x2164d481688107 0x179205dc4d91165 0x74a068c49b093a 0xc6448b40d98b62))) (q (q (w 0x1162da804481cb 0xa9417882ef000d 0x3b606c880681d3 0x111426a81f304a9) (w 0xbc19d84ca81e7 0x204c3ee846910d2 0x1fd43d687e90186 0xfcc1178085075a)) (q (w 0x99445c8771003e 0x13540f9879b038a 0x3cc022880d088a 0x15c128401f8ffe) (w 0x2ac369826a805f 0xa6c3fa40458b06 0x114042c7dd02d2 0x13ca022c01f0f9a))))))) (q (q (q (q (q (q (w 0xb44041838f03be 0xc441d848b0496 0x24743b881c702f6 0x183c34b80fd04d2) (w 0x1ad435b851109ce 0x22e4139822d1146 0x16430889130f36 0x1e142c1880704aa)) (q (w 0xfcc00f853b0f9a 0x20e144843d008a 0xb7c0ef82d109e5 0x61c12580b113ee) (w 0xbfc28884e702f6 0x1e6c45c8273045a 0x95402c82b71226 0x10f40418321133e))) (q (q (w 0x14ec3c28583100e 0x20e02283f3003e 0x139c30786510179 0x244c45c86b50a22) (w 0xc402c821f0c22 0x1f343c287710746 0xdbc1f985830a76 0x7c00e8433003e)) (q (w 0x1ec50e40bd8a76 0xbfc288817b11ba 0x16415b89130f36 0x201c1b783f304aa) (w 0x7c3c280450106 0xbfa02cc53b0b06 0x16e402485d7057a 0x1643b88031012a)))) (q (q (q (w 0x1fa4490847308e2 0x20c3ee836f017a 0x1c0c39a804507e6 0x7c3e687850eba) (w 0x48c0e18296808b 0x186416e89f503a2 0x16e400081410bfa 0x2e4063816b01ee)) (q (w 0x1fa446c818f060e 0x112400e87ad1492 0xd8c0d28771044e 0x223c41685d10c86) (w 0x1cbc312861f1142 0xabc3cd821f02fe 0x3640a1804107e6 0x1cd402288130b62))) (q (q (w 0x1f343c2803d0e06 0x7629d8807003e 0x7440680db001d 0x3e3ff801f0892) (w 0x16d400788a50ffd 0x1ffa007c01d101a 0x2034007801f83c6 0xebc197400f803a)) (q (w 0xfa42068409015a 0xf61f2899a803b 0x1dac3d388db0fc5 0x159431b85448083) (w 0x1260028006808b 0x1d7202cc06f00ad 0x207a03dc7550016 0x220a041c72d0df6))))) (q (q (q (q (w 0x267204ac429086e 0x135c06540bd910e 0x17c2bc40cb82ba 0x3a06cc43d001e) (w 0x64412e405f80be 0x1fa450686050186 0x1c0c39a80650b7a 0x18bc00f880d0342)) (q (w 0xb0c4e286b70d2e 0x9dc3d686b50c46 0xa043b886c50f36 0x3c21e805f0afe) (w 0x209406c85b11026 0x3c02f86c50f36 0x3642d88813087a 0x1a84033879a803f))) (q (q (w 0x1ffc00f87cd0892 0x4343e0405f801e 0x1f340dd818d010a 0x39c3d6808709ae) (w 0x3c3ff853b100e 0x204c00f805f0076 0x1962d8857a80bf 0x24dc3b885df0f35)) (q (w 0x17c40685b509ba 0xdbc3ee80651026 0x3c3ff84d7003e 0x204c07687c080bf) (w 0x1dc44ef82c30562 0x17c13e82810f36 0x7c3ee800f06de 0x111444b879a803f)))) (q (q (q (w 0x64202fc00f003e 0xbac12e85bd0c0a 0xf43f480dd0186 0x1ad4049862f0ffe) (w 0xaec3b888250e2a 0x1c0c39a88e90f5a 0x17c16184450342 0x3c00f81eb1026)) (q (w 0x7bc15d8770807b 0x32c3fa840b0d6a 0x204c02f82c30fba 0x111401e800f03d6) (w 0x1b0c05a400f803e 0x7d418d834d078e 0xcb4204401f8ac6 0x17140c28888807b))) (q (q (w 0x4a202fc0ab015e 0x1143a8406591a6 0x1d72033c06b00da 0x1a418782e3116e) (w 0x148c221406980d6 0x1ae2d68285126a 0x19e033889b00d1 0x1ea034c2e304b1)) (q (w 0x11c4399406780ce 0x20e4102888a80db 0x23b44d0407b89a2 0x2c39a40858ad6) (w 0x21c220872c810f 0x208a05ac4150127 0xc9c35f40cb83ea 0x8401380cb0e2e)))))) (q (q (q (q (q (w 0x1c6c043872d0e4a 0x1cb2010c0b50e3e 0x1a013c0871052 0xa644a080d5070e) (w 0x1cd439280211106 0x21435940938126 0x8404980870e5a 0x8c013825c8043)) (q (w 0x86010870f004a 0x842011c2d30251 0x19c2eb402589b2 0x21603385d8804f) (w 0xfa043c0670bb5 0x19c2e1403f80ce 0x8403380548127 0x19c01085e080ab))) (q (q (w 0x8403385e4816b 0x84033881c81ab 0x36e01085b881b3 0x2073c0210b81) (w 0x842de40018042 0x3ce03382cc81db 0x3de033802102a9 0x3f6010806712e1)) (q (w 0xd6a086c06708ed 0x114a089c02100ce 0x19c03141158042 0x19c0c140638042) (w 0x8403389ee8247 0x19c0108322827f 0x546033820e8287 0x11d20aac067049d)))) (q (q (q (w 0x84019415d80ce 0x8403380d08067 0x19e03380828043 0x1f7a041c0db004d) (w 0x39c06a40d186ca 0x14bc29682be81ab 0x82a0b0c405141e 0x131c3524167859e)) (q (w 0x5d617c81b882d3 0x10320bcc18d1271 0xd4458418380ae 0x9ec4c5403585e6) (w 0x61e11683fa830b 0x5ca0d2c3e5085d 0x2c007403b8076 0x5cc2b287f082e7))) (q (q (w 0x147403d80728363 0x211c25d407389a2 0x41ed407b8ace 0x6e60ba859c8003) (w 0x20e04b809f0105 0x19720ddc13702c5 0xfda0e2c3d5007e 0x5d40e3c34b03ea)) (q (w 0x11c1d3842683a3 0x2504003890303ea 0x1682023c5310a66 0x23da023c04703a2) (w 0x76c2ad41d182fe 0x1dc12d41d389e2 0x76e52384a483ab 0x161c05a82c5004d))))) (q (q (q (q (w 0x21452241e38772 0x78c0ff898883cb 0x1a7c443821f02e2 0x1d42b386a5111e) (w 0x7ae1f180850bfe 0x1a7c44384690dda 0x3ac1ab869d105a 0x24741dc839b061e)) (q (w 0x1aa42e7821f11ce 0x7be2b386a50d2e 0xee40f786e503d5 0xc3c473891d0736) (w 0x221c10f835701d6 0x20b435286970d3e 0x159c35485cf0d3a 0xb8c4a9839283d7))) (q (q (w 0x159c352869711ce 0x11a41b087b483df 0x7cc1b087b083e7 0x3447385110726) (w 0x7bc18481eb056e 0x1a9435486970b9e 0x1002006c567043e 0x53c188418b8316)) (q (w 0x1d4185414f8612 0x173c34e882d05da 0x25843f841eb8d52 0x11c404241ef82e6) (w 0x1dec00d878483e7 0x2e00587ac840b 0x82e2d3848d0cdd 0x2ac41286d30f0d)))) (q (q (q (w 0x1eac44386110f3a 0x15bc34f89090b4e 0x1e9400587a90f46 0x60e05581828017) (w 0x103419880a900a1 0x282054c0ab0812 0x20aa050c401025e 0x83e064825b02b6)) (q (w 0x8463ff801b0fd5 0x6c0b986f90fe1 0x9bc4a482108427 0x1a5210dc22f05e6) (w 0x1a5c1df86f5076a 0x89e34e85eb0d4a 0xb0c3c7821b0fe9 0x18443da877b03de))) (q (q (w 0x1fc42b2869f110e 0x3443c41ef82e6 0x5cc3f883f903de 0x186c4248174801b) (w 0x16cc02187ec83df 0x1e408440438fea 0x7dc2fb829111ea 0x1a7c4508241024e)) (q (w 0x6c435485cf0616 0x283c3fa40798562 0x2f43f9807905c6 0x232a03cc1b10d3e) (w 0x6ec15241098b4e 0x9641ba81908363 0x1a4417680850c16 0x283428981430d1a))))))))) (q (q (q (q (q (q (q (q (w 0x1a7441686a50d2e 0x15b44af82c5058e 0x5cc3f886ed10f2 0x239c48e83b903ef) (w 0x1fc42b686a50d2e 0x78c2a2421b82e6 0x96418082ed0a82 0x214302821b0322)) (q (w 0x1a5c34e882d141a 0xb1443c81310d4a 0x15b434f88870b0e 0x78e37681730fe2) (w 0x158c28783b30639 0x8d434a87ed03ee 0x8bc0f183950736 0x14ec41288790f1e))) (q (q (w 0x1a7c44387b50b06 0x1fc437c87f50ada 0xbb406c41e382e6 0x86e03587f483ef) (w 0x8f6055888d0305 0x8cc07481bb0559 0x2ac01e81828377 0x93e4a382dc8307)) (q (w 0x1ce1f085ad00e5 0x6e62d388ad0371 0xf6055803d0151 0x1dc0b880ed0bfd) (w 0xc2c12081eb01c2 0x1aa42e7869f1142 0x1de34e882d04b6 0x86c054c6110f69)))) (q (q (q (w 0x1fcc2b3869f110e 0x7ae16c81730fe2 0x78c3d0823506c1 0x1fbc3fa80230fe6) (w 0xdca011c7d103d6 0x4e41d5821b887e 0x169c105850b05b6 0x26e446b81ed0252)) (q (w 0x8c3da82130fe6 0x8e3e887f503d6 0xb5c1d5821b0959 0x169c03c87b500ca) (w 0x1fd424688d70252 0x196011878f0fa2 0x1e3c0b988af0fe1 0x8e03287f30046))) (q (q (w 0x1fba032c1e30f41 0x2a2021c7f30086 0x15a434f888700d6 0x5cc3f887ef0086) (w 0x284c02240438fea 0x55c0ad841a80f3 0x10c00680648153 0x24243f5400d8046)) (q (w 0x1fcc3fa85a70fda 0x263420f400d801a 0x10e0e4850c8047 0x21ec04b80330219) (w 0x21b419386030da2 0x194c34f88a10d02 0xb02019c5670d4a 0x1962b3869f1142))))) (q (q (q (q (w 0x85209cc1f5130d 0x49c1204157905e 0x72625c86d082b7 0x3a20f1c9930285) (w 0x13d427881650792 0x150c01e40e989b6 0x3e0078810807b 0x8e20b2c3f30f79)) (q (w 0x320f5c04b026e 0x12c0b1420b8036 0x287a0b1c15f039e 0x206c3ec421382e6) (w 0x84a10ac17306fa 0x772109c7d50216 0x77602582710d76 0x14740ee82131009))) (q (q (w 0x6c00683610a22 0x776179823304ce 0x852109c3dd06e1 0xa60b9880f0052) (w 0xa42b3896102d1 0xb8413880390426 0xd84288851d097e 0xa94157813700a2)) (q (w 0xc5c18d81dd039e 0x6c0af80ab011a 0x8cc179826704da 0x8cc179826d033e) (w 0x472014c2330ac6 0x1ac154845903d6 0x9b4014819902be 0xa617982330036)))) (q (q (q (w 0xa40af81630361 0xa6119801b05e6 0x6c0dd820d06c1 0xe6014806105e6) (w 0xab422c81370239 0xe41368209054a 0x8cc00d802900ba 0x76c261401b85e6)) (q (w 0x1efc4bc87828053 0x168201cc173101e 0x5cc275408d835a 0x58e0b987fa82bf) (w 0x1e5a0b4c1730ed9 0x5cc3ec419f82e6 0x6ee0b987e48363 0x203a0e7c1730f91))) (q (q (w 0x5cc40441db82e6 0x7ae0b987a883bb 0x200a104c173050d 0x5cc37d420d82e6) (w 0x8560b987808427 0x1b1a10dc1730b6d 0x5cc50a423582e6 0xb60b9802c8473)) (q (w 0x32033c17300cd 0x27ec016417388b6 0x95636c8212805b 0xa6212ec5f30425) (w 0x1364072425f87ca 0x9962b3800e81cb 0x4fa00ac0150245 0x4c0414017802e)))))) (q (q (q (q (q (w 0x35e2d980d68107 0x3b201ac2330069 0xf9c00641238c66 0x99e1f6800c827f) (w 0x3202dc05b0019 0xe340064269870a 0x9b61c5800c84d7 0x32139c4790019)) (q (w 0x11f4006427788f6 0x9f623f800c84f7 0x32140c3810019 0x45c00642838906) (w 0x446088800c822f 0x3208cc1190019 0x1184006428588ba 0x47e226811e801b))) (q (q (w 0x65a08ec44d0239 0x754073404f809e 0xa1e2d38908832f 0x14c07b83610f0d) (w 0x1a9434b869f0d02 0xdea144c69d105a 0x36424e841b02a6 0xfc04286570512)) (q (w 0x11b42378789044e 0x1e6443c87050c22 0x1e4436a8527050e 0x17ac34f8639110e) (w 0x82c0cf85650d3a 0x6cc00341538f26 0x1e32144c25f1082 0x1e243c5828902a6)))) (q (q (q (w 0x1e6443c861108d2 0x1e441058527050e 0x67c2b2869f110e 0x1be43cc41538f26) (w 0x1ac3c4819f1232 0x54e3c881530f2a 0x16842c58485000d 0x14c40e342999396)) (q (w 0x9040cf417582ea 0x90602d8172838f 0x20214cc1750531 0x9f40284081823a) (w 0x3d4077411d84ee 0x3be25984ad0456 0x90207ac1190509 0x10d40a5422b84f6))) (q (q (w 0x90613681728297 0x13ba13bc1110509 0x9ac006426d84da 0x4440a3805b0146) (w 0x32406380668147 0xa6e1a583c280cf 0x76625d81d90029 0x142047c0a7011d)) (q (w 0xa7e277818904d2 0xaa136c52904d9 0xae21a81f50296 0x4640a5c26b09dd) (w 0x4d44cf84108233 0x4d6141813f0eb6 0x150c20681410b2d 0x7da141c50b00a2))))) (q (q (q (q (w 0xe840b941f785d6 0xa12152c13f0822 0x4fc15282a7932e 0x5be0b781128553) (w 0xba155c0ab0ac5 0x10a411e402f80de 0x72c2d3800e80df 0xc5c11f42ad841a)) (q (w 0x8b402c86f68577 0x8fc189890a80b3 0x1eea11fc4090b2e 0xaec20940418082) (w 0xaee057843f06be 0x115a15ec129100d 0x68c00a83970736 0x14fc25d825903ae))) (q (q (w 0x91428887ad0a82 0x10408f805d039a 0x1a7c31c86811492 0x1a7441686a50d2e) (w 0x1b4c07f83210ade 0x12ac4cf814702e6 0x2ac2068411107e 0x48402682ad0476)) (q (w 0x1d6c05886f70096 0x165c0e584f90576 0x9bc0994041857a 0x8b41288133849a) (w 0x165c3ad80b10082 0x1062468129057a 0x1234058c43b0305 0xa0402b40418082)))) (q (q (q (w 0x1254152405782e6 0x8f202bc13f00ae 0x60e00184950876 0x1eb43e088db0fd1) (w 0x1a7441681a38ee2 0xab403781d78ade 0x104001849505a6 0x20b41728a0480df)) (q (w 0x2c214856f0d3a 0x72c1d587b9095a 0xb4c15685a7040e 0x1bc0208003092a) (w 0xc24a80568017 0xcf424d841880af 0x1a742f587cd0fd2 0x5b40b7406f8ade))) (q (q (w 0x1dc403783090616 0x173c0088057101a 0x15bc35386a9113a 0xc1ca82af055a) (w 0x164005416d8082 0x15e02b80408017 0x16618281430a81 0x44c0e181010529)) (q (w 0x186402c8311043a 0x1f0417482e700aa 0x1a5c34f85f700de 0x15bc35485cf0d4a) (w 0x1a9c44e8011101a 0x2c0b680570ade 0xe5416982af055a 0x60c16c80410006))))))) (q (q (q (q (q (q (w 0xfbc103400b8082 0xc24a82db0b4e 0x8f2005c0410016 0xc24a800b087e) (w 0xa9c37b40038082 0x234a005c13f091a 0x1060d1848d0552 0x1d6c0d1813f04ed)) (q (w 0x15a434e882d091a 0x10440380030016 0x2c2b4869d105a 0xabc422400b8006) (w 0x15651f87c08083 0x50c02bc3d30d29 0x30403782eb01ee 0x1eb43f480dd10da))) (q (q (w 0x1e6c3b887cd101a 0x1a5c34f88a10d02 0x1a742f5882d0d4a 0x12343ad81210ad2) (w 0x16600188070016 0x2d404c8395004d 0x1bc06182eb11a6 0x68c06e886d0182)) (q (w 0x1e6c3b887ad0fd2 0x1a7c450800b00b2 0x4434e85eb105a 0xc2b486a7113a) (w 0x461f2823e8017 0x2cc1998423127d 0x102400180110282 0x2c37b842907ca)))) (q (q (q (w 0x35a005c00f091a 0x3a008c3e50852 0x2c342801103ae 0x1d6c025803c8017) (w 0x4416a803c8023 0x1a7441681a30023 0x2c21d848d0ace 0x276c2cb403d900e)) (q (w 0x16646982370506 0x4402ac0550f35 0xf437b8091100e 0x2c21d8003091a) (w 0x267c27a400b801e 0xebc16e81df007b 0x1043ad40998eb6 0x12341a78091015a))) (q (q (w 0xc3cd88070156 0xfba005c00f0016 0x2240f6850b128e 0x10600585a7091a) (w 0x2240f689d50a15 0x10421f85a7091a 0x20b406840418016 0x159c258869d087e)) (q (w 0xa1c1d7828b027a 0x2242d381290082 0x58a020c48d0016 0x104061c20d050e) (w 0xf9404a40418016 0x80c48c87f6812b 0x2c2d380950082 0x106055891f0017))))) (q (q (q (q (w 0x12340b981350509 0x10444cf800c812b 0x1042068c141026e 0xebc0ef803d054e) (w 0xc04a80d105ba 0xac44d1403d891a 0x1234001879b0f82 0xc02a40958082)) (q (w 0x44a06bc04101a3 0x1bc34a854107a6 0x914288880d0f9a 0x47c02e8149039a) (w 0x103441f84ab028e 0x18cc06b80910822 0x1d6c02681210096 0x1a7c340848d06fe))) (q (q (w 0xf42b286a50d2e 0x25201ec8070082 0x24fc0a080b30666 0x12e0018041007a) (w 0x18402e822901dd 0x1b8c3af81cd0b1a 0x267c12288170d86 0x39c02b8086809b)) (q (w 0x1f0443689c51192 0x1c0c40687cd0ee2 0x20fc02685110f36 0xabc49f804b0822) (w 0x2284005848d007a 0x201c00185650d3e 0x864022403d8082 0x3b401380d907a6)))) (q (q (q (w 0x232415889c501b6 0x1f04436806f0182 0x1c0c40687cd0ee2 0xf409f86b30f36) (w 0x1a7445085eb0082 0xf600185650d3e 0xd3c403801d014d 0x76246803d087e)) (q (w 0x2b400e8099100d 0x1234001834f0812 0x3c055803d087e 0x444cb8058803b) (w 0x29c204832d0662 0x10ec204832d051e 0x24402a4011891a 0x74008843b051e))) (q (q (w 0x76055800f0006 0x102400881a9095d 0x46246842907ca 0x4404880d1001d) (w 0x10a41f287070276 0xc005801d0dee 0x46005801d12fe 0x460088203100d)) (q (w 0x7b404483eb049d 0x440f781290212 0xe001848d0016 0x2e08c811704c1) (w 0x16841a48941084d 0xf9414c8175016e 0x7617389b28023 0x56a01ec1030e95)))))) (q (q (q (q (q (w 0x16c07a40418572 0x9ec13381728097 0x156235809a809b 0x15e24e814d1055) (w 0xf440a8807501b1 0x25f4365818f061e 0x12a02cc939043e 0x9ec115804b84d6)) (q (w 0xf54089854480bb 0x158c135808a80c3 0x9ec133804d050a 0x9a4088805080eb) (w 0x1434133804d050a 0x1464b18142809b 0x17ac416805d076e 0x194c1ae869d0113))) (q (q (w 0x1f743f485650d4a 0x258c34585128117 0x260c0328155012b 0x9fc0fe804d0f36) (w 0x144400187dd0e06 0x1a043d6808b0f5a 0x1a74416869f10ca 0x1594352865306ba)) (q (w 0x64a026c0030fba 0x30424e85f102aa 0x144c0a1868d0d16 0x127c09983528117) (w 0xc3a04cc23305a6 0x1e6c43688c703ca 0x22c02982190132 0x1a04381805d1306)))) (q (q (q (w 0x173c34e85eb1142 0x1a94329835d0d52 0x24409787e9009a 0x1a7c432836f037e) (w 0x1f7433084650aca 0x36a026c7cd0006 0x26e3cd8155012e 0x101c09780a783fa)) (q (w 0x1a04381805d1306 0x1f742b2869f10ca 0xc1b7804d0006 0x2a40a1404d8f9a) (w 0x552056c2010fd2 0x1e6c345898300ca 0x1c0c0fe851300ba 0x80405680030fba))) (q (q (w 0x2194340835d009a 0x17ac35286530d3e 0x1f743e685650d3a 0x452026c00306de) (w 0x1a9434b806f076e 0x1a7c432869d0bd6 0x26404d40658aca 0x1744c180650f5a)) (q (w 0x1984097809108ca 0x1a0438187e9037e 0x1f342b2869f10ca 0x134001836f0fba) (w 0x1960378114809b 0x1a7c3408703014d 0x1f7409784070aca 0x13402e89830006))))) (q (q (q (q (w 0x159434f8865100e 0xdbc3ee880d0f9a 0x83c0a1404d8006 0x16c480409992c6) (w 0x1c0c2c180330f36 0x6d40af40a78f9a 0x7c27884c30b1a 0x1d5c116804f039a)) (q (w 0x7c410c83bd0f36 0x1eb405389830116 0x1c0c288835d0132 0x20b435286530d02) (w 0x1aa42e7869d0bd6 0x24409787e90f82 0x1a7c432836f037e 0x1984232880d0aca))) (q (q (w 0x17ba00fc7cd0fba 0x219401980a101b6 0x19409785650d3e 0x219446d81d5041e) (w 0x20b435286970d3e 0xce09785650d3a 0x15044c8821d0029 0x1a9434b8681032a)) (q (w 0x1a7c4328983025e 0x44a027c7dd0aca 0x13c1de803d00de 0xcc3d680a71306) (w 0x1fa40df812f003e 0x17dc43287030b06 0x159435485cf0d3e 0xdbc3ee880d0f9a)))) (q (q (q (w 0x3b200fc7c10006 0x144c0a1868d018a 0xce1ae88d912c6 0x44a032c1f51201) (w 0x1943cd83bd007a 0x1eb403a8983025e 0x2194381835d0066 0x1a94329869f0bee)) (q (w 0x1aa42e7869d105a 0x1f7440687cd0aca 0x7c3e0800306de 0x362019c807009a) (w 0x5440fd83d1017e 0xa5c24c83250ee2 0x3fc19d84350526 0x99c14284270842))) (q (q (w 0x1a7c2fb870304f6 0x2e449c86a50ca6 0x159434e882d11b2 0x75450680008117) (w 0x22c4c18059080e 0x1a7c43287031272 0x1a7441686a50d2e 0x1662b286a90b9e)) (q (w 0x55410c85e90521 0x1e6c1de82b11182 0x1d44c1812f00ca 0x7c01980590f5a) (w 0x21943408703100e 0x173c34f85f71142 0x20343e685650d52 0x1f04001836f0fba)))))))) (q (q (q (q (q (q (w 0x2b200fc7ff009a 0x17ac352865306ba 0xce3ee85650d3a 0x13c0aa806f0169) (w 0x4bc05389830066 0x1a7c43286810e06 0x1f7440687cd0aca 0xba4524800306de)) (q (w 0x26a019c7c105ce 0x260c203812f00ca 0x1c0c403803300ea 0x159434f88650d02) (w 0xc1b787dd0f9a 0x7e026801f1492 0x8a019c1790989 0x7c00740238ac2))) (q (q (w 0x127c02180e8803f 0x182021c22f05a6 0x15c187404d8cb2 0x5fc079404f8152) (w 0x264c096897b036e 0x13c0a1820103fe 0x2ec4c18785043e 0x3c381858300ba)) (q (w 0x1eb43ff8511051a 0x1a7c43283bf0112 0x1a742f586a5111e 0x1f742b286a90b9e) (w 0x1e6a02bc00f0fd2 0xebc1ff8043013e 0xc3ee812108d6 0x89c08a404380ba)))) (q (q (q (w 0x13c012848680b3 0x10c02c800f0292 0x1a7c432801f00ba 0x1a742f586a50d2e) (w 0x1f742b286a90b9e 0x1ffc0078003101a 0x1fa4403801f00ae 0x1eb2021c003101a)) (q (w 0x1f2027c00f0132 0xca400b810d01fa 0x1dc40df88eb01c6 0x92c12882710122) (w 0xc3c0db82af02f6 0x7e400e8993025a 0x1a7438182e703fe 0x173c352888f10ca))) (q (q (w 0x1e6c116821f0d52 0x159434f88a10e5e 0x54200bc00f0fba 0x144c0a7868d00f2) (w 0x1e1410f80170286 0x219438185830176 0x144435485cf0d3e 0x159434e85eb077e)) (q (w 0x5e00787e90fba 0xc44093812b11d5 0x5c3ff4057856a 0x20b400f83bf009e) (w 0x1fa42b2869d0bd6 0x1f040078003101a 0x4b41078114802f 0x13e0078a490f5a))))) (q (q (q (q (w 0x87c3c289170ffd 0x4b402b879b05c6 0x15e0078115131e 0x6543c280250ffd) (w 0x7c02780570292 0x1a5c34f88a110ca 0x173c34e882d0d4a 0x1fa43ee85650d52)) (q (w 0x1f040078003101a 0x89c4038043002e 0x3c40687e90aca 0x5e3ff801f0196) (w 0x71200fc3450999 0x45c14240439426 0x6bc26981d2809f 0x14342ca88d307be))) (q (q (w 0x13e42d980050312 0x25dc3cd40058a2a 0x1a7c450802d0f82 0x201c16c80050ace) (w 0x1600787ff002e 0x1b5200bc03103f1 0xc3ea403184ba 0x89417b808080af)) (q (w 0x14340f080f10d82 0x82c169822f0b26 0xc2a02cc2070b4e 0x15a435485cf0896) (w 0xeac15784b302d6 0x81c23288f30b26 0xb642d381bd00b2 0x56406a405d800a)))) (q (q (q (w 0x112c46c81d5141a 0x20b440086f50f4a 0x1a9434e80130d2e 0x1ee402e856911d6) (w 0xb642d381bd00b2 0x1502030c00500ae 0x87402680450772 0x41408180fd01b6)) (q (w 0x1a5c4c18455024a 0x4c43286391002 0x15a4475869f0d4a 0x1ee4030805d0cc2) (w 0xb642d381bd00b2 0x4e002820b00ae 0x1b2c14981050001 0x3943e34001803a))) (q (q (w 0x210a026c9910fee 0x5ec00a8a2508d6 0x239c10e877f009a 0x150410589830476) (w 0x1a0443286971002 0x1f542b2869f0d4a 0xc00984050a22 0x169c07d800505b2)) (q (w 0x14408a4003800a 0x1a7c43283b7044e 0x17ac41686a50d2e 0x169c07d40138d3a) (w 0xe0018005041a 0x56002828700ad 0x21143d2809f00ed 0x54c15885650062)))))) (q (q (q (q (q (w 0x1ee40018a0f05c6 0x1400a828700fe 0x24e2026c7f7002b 0x1edc15882e50002) (w 0x20b434f85f70f46 0x1fe435485cf0d3a 0x27ec0b0856b0de2 0x140a9820b009a)) (q (w 0x1fda001c0150006 0x1400183eb0372 0x90a001c0050186 0x21b4002c0830392) (w 0x1a7c45088651306 0x136445540158ad2 0xa1408b8006809b 0x1442a040578482))) (q (q (w 0x20b43528697044e 0x217c0e840518d3a 0x176001880480b3 0x2284432809d0315) (w 0x16143b485690d3e 0x1742b4869f110e 0x1e12030c79b0fba 0x1843b8802d00b2)) (q (w 0xb600787dd0f36 0xb2025c04b02e5 0x22bc3cd402d8442 0x16c2b1405980ba) (w 0x1c8c1a08061816e 0x52c03040658a2a 0x218c4a6833680c3 0xdc00483770682)))) (q (q (q (w 0xde00188128013 0x196032846910e9 0xe74037c8cd00c5 0x1c43f487ad040a) (w 0x221c41685eb13a2 0x42c34f869d0d02 0x2203ac0310ad2 0xb422384d10a2a)) (q (w 0x164032807507c2 0x2642004c0370f36 0xabc05187af0e8a 0x13fc4b0817704fa) (w 0x1a0428a83d900c2 0xb41d2856b0d3e 0x1642b5869f017a 0x263cd80370012))) (q (q (w 0x1fa43d6806d00dd 0x20b42f589d100e2 0x1a7c34e8865110e 0xdc3cd80310ad2) (w 0x1f74016802b0012 0xae00780098442 0xac016c9fb0419 0xae3ff80098012)) (q (w 0x2e08884ff0015 0xac4fd80090fed 0x11cc04f8a108013 0x1b4002402b8596) (w 0x2194450888713a2 0x1e6c01b85690d3e 0x54c00a820a800b 0x22bc3ed4005800a))))) (q (q (q (w 0x1600180050f16 0x5616481811385 0x48c19480970805 0xae01581f3010a) (w 0x73a018c005001d 0x11a405d80599242 0x18600181db0416 0x39c0fb85f9020d)) (q (w 0x36c49c8259004e 0x283404f80970322 0x85403081eb038e 0x83429382390492) (w 0x1a0c109802b0c0a 0x1a5c31786230cc6 0x5435785ed0d6e 0x82c23485850d6a))) (w 0x240ee81b10062 0xc00281db033e 0x2c00502c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53175488787814135769224090345955188740),(1,253),(2,1736884),(3,13825851550),(5,1085496715363180634),(6,990907380299677786),(7,2080888),(8,1148544913002635447),(9,933443363796594105865384419356),(10,231455586689069),(11,10920972431330021548057),(12,25502392365),(13,1148556459149582519),(14,1441214007192543279),(15,1071983719337238694),(16,1783477685348655150),(17,1040450275608273075),(18,1058472919515340958),(19,1747438439814627332),(20,8781695141207252492488),(22,17114734712),(23,959370086871089316),(25,11438053309970087632951),(26,77076917053675704140742808),(27,2080892),(28,1135009371954053173),(29,4868370110340477810546694444859544),(30,1414180314733256735),(31,1842014031989407748),(32,1387141124380172317),(33,841824919376449258098620858372),(34,66528037437488),(35,140203236450487),(36,8707921675710759395486),(37,1058466872805515354),(38,1071983719337238697),(39,990907379293085786),(40,113945723119699227767603230),(42,544985588395384857),(43,8670960622022782468186),(44,900788653004652629),(45,1728602),(46,1917052),(47,959366238378991769),(48,77077802691043826212995157),(49,6937351633570168950199956573224964),(51,4427610433742518468631),(52,170437120548902),(53,17114734779),(57,1148550411634417832),(61,8120729636),(66,1769956437951479812),(67,1783467236833591300),(70,140203706138811),(71,64383048400786156145549462),(73,1805985234970443780),(74,1752070686799151159),(82,106664775852181),(84,188022327336991),(85,1745107),(88,120960574890165),(93,1071983718397567145),(96,1540281106178498585),(102,855784546662342809),(105,139650460000377),(109,26105495556),(114,9408879919618994905257),(115,26642366468),(117,175926021586973),(121,307032101584111000490510352388),(123,61151709111482009537620313015889149980),(126,3357649727425364582404),(133,68727597654101),(135,1144030861974249563),(141,11438116332869899501590),(142,14832468058),(145,26376699922),(151,66526158290973),(156,1040450275608215705),(159,14295916634),(161,61028130209822),(162,140203773485214),(169,17114234932),(171,71032915266509245285646391),(174,28110846098320297904275460),(175,131957033337000),(177,1884280),(178,12483231802),(179,7527113854721564467354),(180,10201530392),(184,1297054836638056472),(185,120960373571674),(194,6936791018366443921556),(195,959370087005331609),(196,1085498367852109997),(200,161631296618535),(202,66528037683241),(203,14648110944498420457476),(205,9408879910273146044591),(206,100067236446375),(207,12080578612),(210,990910129816936596),(211,1148547113099509926),(214,140201558532283),(216,14228062292),(217,140203236221103),(221,14362280022),(236,107597202157079513656524828),(237,16912449656),(238,16107110512),(241,10920972434078397923358),(243,1044962120767660190),(245,12214796342),(250,1761491),(251,215509514051639),(258,11275026472),(260,101717040857240),(261,2089050),(262,1917048),(263,1396182410777255967),(264,1884250),(265,983045),(266,11275272232),(267,22818750469),(269,141304291885296),(273,1135017065582338117),(275,1697923587556171855),(280,13020602547),(282,100616522104872),(284,98964436090941),(291,1058467421688979645),(292,8389042217),(297,1144030861974020187),(298,1736709),(303,127008023158991),(306,3080446),(307,14430134362),(308,129206375243866),(310,1062978720179544154),(313,14832803930),(316,131955422748872),(318,14832345178),(322,120960373178458),(324,9408911461311208661179),(332,1148544913002389682),(333,127008090284239),(335,72846562344939210748952666),(337,17113669695),(341,1745074),(383,68724040630308),(402,1477242805352472646),(405,13135540992945058021412),(410,1135006073419169829),(412,128655343722617),(428,14295687349),(432,140203705983159),(444,76171182144862936817533125),(449,959367338091905177),(475,1540281106178695199),(479,188023938146383),(482,89469366124575816246558756),(485,127558852665510),(497,940945655644488522878473805828),(506,563016479982395465),(515,66526158331924),(523,7859159751647963676825),(530,1135009372893577279),(533,127008023158985),(536,1396163716931960851),(563,14020088490508136546308),(639,132507057873052),(647,9298240007917838893258),(661,11438053309970087657527),(717,68723436609562),(721,208915598581837),(733,1441184320042999840),(741,11806479219253901189161),(743,3547457),(744,3383611),(753,1148520721666203814),(757,3383639),(763,3416379),(771,3252519),(776,25502392379),(785,3449141),(791,3449143),(794,11438116335072815579174),(798,14430150834),(803,138552223965364),(805,881438698402126525439001567260),(806,3252549),(809,3481929),(810,1071985917487956135),(828,130857387212871),(832,3416421),(833,3449189),(843,3481969),(844,14832083065),(862,1333127614860410916),(871,8117540287063797440665),(879,13577938677308997992558),(884,1441185969645805593),(898,8389599277),(906,68723503702036),(1042,25502392373),(1046,3383607),(1053,14832804012),(1056,140203705983135),(1074,3416405),(1077,1067454278904684692),(1080,1040432131384615062),(1083,1414164371814653994),(1084,8389599324),(1089,14430150806),(1091,3416445),(1092,959382180894810260),(1095,3481897),(1111,8389599285),(1121,11437949715081815580710),(1132,170428262178838),(1133,1396163717200535577),(1139,202317723713577),(1151,6936804533563573993620),(1154,1148549312122437783),(1160,1040449724778659998),(1161,563012083210739753),(1163,1040435979809628329),(1166,202317723467817),(1192,140203705950367),(1194,140203505017022),(1200,8389599292),(1203,105015575642279),(1213,1441214007326769193),(1217,186923084324941),(1220,10920801280799883444249),(1238,117661368910023),(1254,990910129817403588),(1255,120960709206212),(1259,10805797016),(1272,186922681573396),(1277,17114734827),(1286,1657495094758400047),(1300,1711499812279394416),(1302,93701049143017296670720062),(1306,126456320467065),(1310,11585118260682169860122),(1318,990909030104211609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471401 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2472004c3550c95 0x161c098801902ba 0xae00180388033 0x21e2018c26d0091) (w 0x22bc409403988da 0x2012024c0030f36 0x202c032c00313f6 0x54a036c0030092)) (q (w 0x1b60368049115e 0x57c1a181ad12a9 0x1af40c681a7098a 0xcd440285270056) (w 0xc29d81530f06 0x255403487aa8057 0xc0d3818d0332 0x1eac171852a80d3))) (q (q (w 0x149c26c80bb12aa 0x2ac047406f8006 0xa741508a2d068e 0x21dc3df8361035a) (w 0x70405c895505c6 0x1f9c4d684f7083a 0x20b434f85f702a6 0xcec293869d0bd6)) (q (w 0x109408d40718006 0x220c14480110172 0x149c034806f00e2 0x124002802b00ba) (w 0x1a7441686a5111e 0x46001806d0ace 0xae0d3818d1185 0x9601282f712a9)))) (q (q (q (w 0x6642f182750069 0x54c4578010806b 0x22bc3fe40118092 0x5142d040698006) (w 0x124034815280db 0xc3df40118022 0x1a600187828093 0x1f2a037c0030fcd)) (q (w 0xc3fe40718006 0x1de001880a80eb 0x1dba03cc0030fb5 0xc0ed407d8006) (w 0x20600187aa80ff 0x1bfa041c0030435 0xc28740898006 0x23e00186348117))) (q (q (w 0x191a04bc0030dbd 0xc11140998006 0x27600183788137 0x109200dc0030035) (w 0x4400740038006 0x58a04fc011005a 0x16c02b40a18022 0x3c02380a08147)) (q (w 0x3f451e40a78022 0x2640e0803502ca 0x5404584f7072a 0x149c0d380bb135a) (w 0x82c10980a7041a 0x92411a8215001e 0x1abc2e886b50142 0x27c0cf807f104a))))) (q (q (q (q (w 0x38412b40158022 0x17fc30281710322 0x1a0c38a82490246 0x174401e82e50c5e) (w 0x10411c801d0d5e 0x188c35c85cf0b76 0x4140cf88250d6a 0x77400a81eb0b36)) (q (w 0x3c105807f013e 0x82401d403d8022 0x107c06784bd0982 0x10a412f8289120a) (w 0x2841f288830856 0x8540028015001e 0x67c04f807f0492 0x16008803d02ca))) (q (q (w 0x96c1d9821900cd 0x168417181ad0612 0x140dd820d0a4e 0x18bc2e7803d02ca) (w 0x8e441286b50d72 0x3c04f81dd00fe 0x67c00a81eb0142 0x4611d80058022)) (q (w 0x1200ac0d3006d 0xba4374403b8162 0x1064eb84b2807b 0x10fc05586990d9d) (w 0x42c3d84067800a 0x15ac34f88870c22 0x26651a80748117 0xea04fc10b0fad)))) (q (q (q (w 0x1a7c443858508ca 0x259c4aa403b8ace 0x149c023804d003e 0x1361ac8004803f) (w 0x34c105803b0115 0x22e10580d28077 0x2863d783f50f61 0x273a053c9fb01a5)) (q (w 0x1844050409d813a 0x1194045809d0143 0x159c34f88870b0a 0x26429380a70076) (w 0xedc07b409d81a6 0x1ecc38282270f3a 0x17ac41686a50d2e 0x1614236846f0d3a))) (q (q (w 0x221c514809d0116 0x29c2b3869f0d02 0x1a7c443804d0c22 0xa432a409d8ace) (w 0x221c04e80a08053 0xec04585670d3e 0x394039403b8672 0xb9c0a14073800a)) (q (w 0x2761dc82e90117 0xacc021804d00f1 0xee404e830901d6 0x1dc04b821f123a) (w 0x219434b85cf00e6 0x159c34f86a50d52 0x2241a880e500d2 0x22c04b4043800a)))))) (q (q (q (q (q (w 0x1a5c17180a9122e 0x89c34e85eb0d4a 0x11c037806500ee 0x1072039c0050ace) (w 0xbec05c89050cf2 0x140cc891710e2 0x7fc4c481708117 0x1804348851300a6)) (q (w 0xc3c1e98093007e 0x87c48e82b50566 0x22c034809712f6 0x19403b822700e6) (w 0x17ac2e7804700de 0x1a743548697111e 0x10c03885670d4a 0x19400a403f8112))) (q (q (w 0x7c02e40438076 0x7e01d8099002a 0x136429582e312a9 0x32402840538a4e) (w 0x14c03488d9043e 0x20400f806f00ba 0x12404c8015007e 0x1dc2b3869d105a)) (q (w 0x101a00fc03b0086 0xc9403c8087032e 0xad4159833b1106 0x22402e8001034e) (w 0x194c34f85f70416 0x63435485cf0d4a 0x1a7441688d90172 0xfc04080770ace)))) (q (q (q (w 0x12401f808f0006 0x7c038869d105a 0xec00a80430ace 0x8420c40018132) (w 0x69c073833b141a 0x23c46c818d018e 0x17ac000806f00ba 0x1a9434e8697105a)) (q (w 0x20402180770ace 0x1240448099007e 0x600a820b0076 0x3402b826902cd) (w 0x14117800b00b6 0x104c19082fe8007 0x5ec0f482af1076 0x2bc21f8383030e))) (q (q (w 0x4fc526400b800a 0xa7a006c00504e6 0x9f43ff84ff0a2a 0x1f74403810b0006) (w 0x5601b800100ce 0x2001c11d0005 0x5600a801f80d6 0x12010c2710009)) (q (w 0x8b4002403b845e 0x10e0578004807f 0x12024c01101e5 0x245c002405190d6) (w 0x15e526800480a7 0x12032c0cd0009 0x29400240718462 0x22e47f800480e7))))) (q (q (q (q (w 0x1202fc05f0009 0x105c002408f830a 0xbe01780048133 0x762002c0230009) (w 0xbc403240118022 0x10c34c81a48047 0x11940258806813b 0x21e410582670002)) (q (w 0x21e423487d28143 0x29e050809d014b 0x11a43ee81b30271 0x27405384350002) (w 0x27a04ec8790142 0x54406409f802a 0x29e05282108143 0x6c179806500d9))) (q (q (w 0x19603380a68037 0x161423280a3100d 0xbbc2b2869f110e 0x194000820b00a6) (w 0x1b610580a080a7 0x286006820b0fb9 0x1a5c416820f01ed 0x11cc38282270d02)) (q (w 0x1a7c352869d08e2 0x1eb43f4856510f2 0x82c04e806d0142 0x1a5c00c405380a6) (w 0x21e434f86a5110e 0x3437287790ace 0x22a00cc06d00a6 0x201c048803100a2)))) (q (q (q (w 0x221c23382af13e2 0x1144b0822710ca 0x1c0c132821f0d3e 0x1b400c82050fd2) (w 0x84029820b013a 0x8e00080650046 0x65401383bf0129 0x1eb43f48473058a)) (q (w 0x21e42c385a3040a 0x221c105806d0032 0x85c34e85eb105a 0x8c2b3869f10ca) (w 0x3604e800d00a6 0x43a00cc03b0555 0x34000801b0016 0x27408587ce8017))) (q (q (w 0x6442184023801a 0x1a9434b8a0d01b6 0xc62b6869d105a 0x5c40a6849d0835) (w 0x24741dc81f7061e 0x37c01888e7043e 0x1a742f586a50d2e 0x21401386a90b9e)) (q (w 0x24c30080870c0e 0x1a7c4438587058a 0x95404f80390ada 0x2c3cf887908de) (w 0x3403380230216 0x401d805e8017 0x6e00d8036801b 0x8e005820b006d))))))) (q (q (q (q (q (q (w 0x6e005801b0001 0x232022c00b006d 0x17429384350536 0x2c000804500ea) (w 0x26c0978012808b 0x3403c805d004a 0x1140378075006e 0x20403b80010046)) (q (w 0x54005801b0ace 0x25ec0758048801b 0x87c0448001051a 0x8e005801500ee) (w 0x168417a813900e9 0x2c0008037086a 0x6ac1cc8008808b 0xfe404c817b00f6))) (q (q (w 0xabc075888f0076 0xdc00082a312f6 0x24741dc821f0d02 0x1a7c3528697012e) (w 0x1a42b386a90b9e 0x540058077001a 0x8c0be81e28013 0x2403c8983076e)) (q (w 0x1bc01b820b0546 0x247428883b9008a 0x173c0068069012e 0x219434b888f0bd6) (w 0x1a7c352869d0d52 0x20400a80770ace 0x2732004c00b0036 0x2005c0110642)))) (q (q (q (w 0x2a006c4650096 0xf940d0800d08da 0x221c2c381310d02 0x21e423285670d3e) (w 0x1c14031400b8fee 0x1f7c3b387a30182 0x11b434e85eb105a 0x1bc4105887908de)) (q (w 0x2c02680090ace 0x1194025400b8ffe 0x21e4234800100b6 0x1fdc005800d8fba) (w 0x42c00587d28023 0x1ffa005c0110416 0xec0174011803e 0xcac1a883c4802b))) (q (q (w 0x2416280870c9a 0x11bc157801502f6 0x1bc443c858708da 0x1a943408887111e) (w 0x2c1fc85650d3e 0x4400087ff0416 0x2e3ff820b014a 0xa008c0190001)) (q (w 0x2c00085150312 0xe4038011021e 0x102006c0110019 0x79c1c840158106) (w 0x9e41cf83c106d6 0x20c0b980150962 0x24027828513ae 0xc02d800108ca))))) (q (q (q (q (w 0x1a7c443800d0b0a 0x1614129800b0aca 0x442b2869f110e 0xaa006c01f0007) (w 0x7d40d9879f1222 0x4293884106c2 0xd4018879e802b 0x40d080150f9e)) (q (w 0x2143028027055e 0x1b941058039058a 0xf8a00ac961058e 0x239c1dc8513002e) (w 0x1a3400a8779123a 0x1a5c447882d010a 0xb1c1628039110e 0x1a7c352869d12c2))) (q (q (w 0x159437287650fae 0x44001820b0216 0x2e00680090016 0x2c43c84690fa9) (w 0xe001820b0022 0x4035800b806e 0x560018074801b 0x255400382e302ad)) (q (w 0xa6442080810366 0x5e29380010076 0x4c04082f312a9 0x402a801700de) (w 0x1f42b2820b002a 0x2c00680770012 0x174001801100f2 0xe03f80018006)))) (q (q (q (w 0x1c42078247011d 0x17c21f80571112 0x3a004c0430156 0x4016800b8002) (w 0x3400081dc801b 0x460008162801f 0x6ec31e84290009 0x184435a862f11b6)) (q (w 0x1340f5800902d2 0x1600180010022 0x1840f584d90065 0x44000800b0a4e) (w 0x161435a862f00b2 0x59400281b108d2 0xc000800b0416 0x440058025000b))) (q (q (w 0x640d8846900b2 0x4005820b000a 0x1cc07c40058006 0xc340d3816b04c6) (w 0xb8c1a183cd0712 0x840cd8955000e 0x1410a821f088e 0x442938951007e)) (q (w 0x50a003c00f0002 0x1c0b4803d003a 0x172c1e783b903d6 0x1ae434b85cf123a) (w 0x184415b89130d6e 0x5940058005042a 0x1e0018001001e 0x172c0f580470051)))))) (q (q (w 0x131430886b90b9e 0x8540b2800702be 0x440058527000a 0x3400780030002) (w 0x444aa800a8007 0xbcc17a819c800f 0x2c00280070006 0xf2c1a1815e8013)) (w 0x1c0d68009034e 0x34002800b0006 0x410640038022 0x6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h44 h48 h49 h50 h52 h54 h58 h59 h61 h63 h64 h81 h111 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u49 := posOk (f:=f) (i:=49) ((cell (p:=z) (x:=48) (s:=0) (by decide) (by decide)).mpr h49)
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
  have u113 := (R u49 Z2488 49)
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u49 Z2926 49) 57)
  have u25 := (R u57 (R u49 Z2927 49) 57)
  have u5 := Z3893
  have u69 := Z3894
  have u51 := (R u57 (R u50 (R u49 Z2490 49) 50) 57)
  have u53 := (R u57 (R u50 (R u49 Z2493 49) 50) 57)
  have u33 := (R u57 (R u50 (R u49 Z2496 49) 50) 57)
  have u17 := (R u57 (R u50 (R u49 Z2497 49) 50) 57)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z4158 u53 53),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u7 Z1130 7),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3472⟩,⟨(R u65 Z399 65),Z1421,Z2360,Z3776⟩,⟨Z590,(R u32 Z1589 32),Z2788,Z3936⟩,⟨(R u50 Z863 50),Z1883,(R Z3103 u123 123),Z4045⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1186,(R (R Z2219 u111 111) u123 123),Z3564⟩,⟨Z442,Z1468,(R u112 Z2472 112),Z3860⟩,⟨Z633,Z1693,Z2839,Z3960⟩,⟨Z951,(R u70 Z1938 70),(R (R (R Z3263 u111 111) u123 123) u125 125),Z4068⟩⟩,⟨⟨(R u70 Z271 70),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2263,Z3614⟩,⟨Z481,(R u32 Z1493 32),Z2639,Z3897⟩,⟨(R u70 Z676 70),Z1775,(R (R (R Z2881 u52 52) u54 54) u64 64),Z3987⟩,⟨Z1004,(R u71 Z1988 71),Z3321,(R Z4089 u63 63)⟩⟩,⟨⟨(R u71 Z313 71),Z1350,(R Z2327 u125 125),Z3708⟩,⟨Z528,(R Z1533 u96 96),Z2693,Z3915⟩,⟨(R u71 Z720 71),Z1830,(R u121 Z2944 121),Z4015⟩,⟨(R u70 Z1093 70),(R u112 Z2054 112),Z3382,(R Z4127 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4162,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1148 71),(R Z2164 u122 122),Z3505⟩,⟨(R u65 Z408 65),(R Z1426 u96 96),Z2365,Z3783⟩,⟨(R Z602 u5 5),(R (R u32 (R Z1609 u28 28) 32) u64 64),(R Z2801 u114 114),Z3944⟩,⟨(R (R Z895 u81 81) u114 114),Z1890,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4049⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1210 u96 96),(R u112 Z2250 112),Z3570⟩,⟨Z454,(R Z1478 u125 125),(R u112 Z2477 112),Z3864⟩,⟨(R u6 Z647 6),(R u50 Z1710 50),Z2844,(R Z3970 u53 53)⟩,⟨(R (R Z976 u28 28) u52 52),(R u70 Z1946 70),Z3295,Z4074⟩⟩,⟨⟨(R u70 Z276 70),Z1316,(R u112 Z2268 112),Z3620⟩,⟨Z493,Z1499,(R (R Z2644 u113 113) u123 123),Z3901⟩,⟨Z686,Z1786,Z2888,Z3996⟩,⟨Z1039,(R u71 Z2000 71),Z3333,Z4110⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1372 u123 123),Z2335,Z3715⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1537 32),(R Z2697 u114 114),Z3919⟩,⟨(R Z735 u111 111),Z1839,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4027 u53 53)⟩,⟨(R u70 Z1100 70),(R u121 Z2098 121),Z3388,(R Z4131 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4166 u63 63),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1155 71),(R Z2168 u122 122),Z3512⟩,⟨Z421,(R (R Z1450 u25 25) u61 61),(R u112 Z2369 112),Z3825⟩,⟨Z616,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2806,Z3950⟩,⟨(R (R Z921 u17 17) u51 51),(R Z1901 u69 69),(R (R Z3206 u122 122) u125 125),(R Z4057 u51 51)⟩⟩,⟨⟨Z161,(R u121 Z1252 121),(R u112 Z2254 112),Z3577⟩,⟨Z466,(R u32 Z1482 32),(R u112 (R Z2484 u111 111) 112),Z3874⟩,⟨(R u6 Z653 6),Z1730,Z2849,Z3975⟩,⟨Z983,(R u70 Z1951 70),(R u112 Z3302 112),Z4079⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1320 u122 122),Z2285,Z3654⟩,⟨Z510,Z1513,Z2679,Z3905⟩,⟨(R u7 Z695 7),Z1799,Z2901,Z4007⟩,⟨Z1057,Z2017,Z3341,Z4114⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1404,Z2346,Z3733⟩,⟨Z564,Z1572,(R (R Z2748 u113 113) u125 125),(R Z3927 u51 51)⟩,⟨(R Z761 u48 48),Z1848,Z3095,(R Z4031 u63 63)⟩,⟨Z1110,(R u121 Z2106 121),Z3413,Z4137⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1172 32),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3524⟩,⟨Z433,Z1457,Z2380,Z3830⟩,⟨Z625,(R u65 Z1679 65),Z2835,Z3956⟩,⟨Z933,(R u6 Z1918 6),(R (R (R Z3258 u111 111) u123 123) u125 125),Z4061⟩⟩,⟨⟨Z188,(R Z1263 u81 81),Z2259,Z3591⟩,⟨Z474,Z1487,(R u50 (R u49 Z2551 49) 50),Z3879⟩,⟨(R u70 Z668 70),(R Z1745 u114 114),Z2857,Z3980⟩,⟨Z1000,(R u7 Z1968 7),Z3317,(R Z4085 u53 53)⟩⟩,⟨⟨(R u71 Z309 71),(R (R (R Z1344 u25 25) u28 28) u59 59),(R (R Z2302 u41 41) u61 61),Z3689⟩,⟨Z522,Z1525,Z2683,Z3909⟩,⟨(R u7 Z704 7),(R (R Z1823 u44 44) u52 52),Z2908,Z4011⟩,⟨(R u6 Z1074 6),Z2043,Z3373,Z4120⟩⟩,⟨⟨(R u1 Z373 1),Z1411,(R u112 Z2356 112),Z3750⟩,⟨Z576,Z1578,Z2781,Z3932⟩,⟨(R Z786 u96 96),Z1854,(R (R Z3099 u122 122) u123 123),Z4037⟩,⟨(R u7 Z1120 7),Z2117,Z3445,(R Z4154 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4159 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1142 71),(R (R Z2142 u41 41) u58 58),Z3491⟩,⟨(R u65 Z402 65),(R Z1422 u96 96),Z2361,Z3778⟩,⟨Z596,(R u32 Z1590 32),Z2793,(R Z3937 u63 63)⟩,⟨(R Z866 u17 17),Z1884,Z3158,Z4046⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1193,(R Z2220 u123 123),Z3566⟩,⟨Z448,Z1471,(R u112 Z2473 112),Z3861⟩,⟨(R u6 Z635 6),Z1704,Z2840,Z3962⟩,⟨Z952,(R u70 Z1940 70),Z3291,(R Z4071 u51 51)⟩⟩,⟨⟨(R u70 Z273 70),(R (R (R Z1293 u25 25) u28 28) u58 58),Z2265,Z3615⟩,⟨Z484,(R u32 Z1494 32),(R (R Z2641 u113 113) u123 123),Z3898⟩,⟨(R u70 Z677 70),Z1778,(R (R Z2884 u52 52) u64 64),Z3988⟩,⟨(R (R (R Z1027 u5 5) u17 17) u53 53),(R u71 Z1991 71),Z3325,Z4102⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1365,(R (R Z2328 u111 111) u125 125),Z3710⟩,⟨Z532,Z1534,(R Z2694 u114 114),Z3916⟩,⟨(R u71 Z723 71),Z1831,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z4018⟩,⟨(R u70 Z1095 70),Z2060,Z3384,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4163,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),Z2165,Z3506⟩,⟨(R u65 Z411 65),(R Z1427 u96 96),(R u112 Z2366 112),Z3818⟩,⟨Z609,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2802 u114 114),Z3946⟩,⟨(R (R Z896 u81 81) u114 114),Z1892,(R (R (R Z3184 u54 54) u58 58) u64 64),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1213 u96 96),Z2251,Z3572⟩,⟨Z457,(R Z1479 u125 125),(R u112 Z2480 112),Z3866⟩,⟨(R u6 Z648 6),(R Z1715 u33 33),Z2845,Z3972⟩,⟨(R (R Z977 u28 28) u52 52),(R u70 Z1947 70),(R u112 Z3296 112),Z4075⟩⟩,⟨⟨(R u70 Z277 70),(R Z1317 u122 122),Z2269,Z3633⟩,⟨Z504,Z1500,(R Z2645 u123 123),Z3902⟩,⟨(R u7 Z688 7),Z1789,Z2891,(R Z4003 u51 51)⟩,⟨Z1045,(R u71 Z2003 71),Z3335,Z4111⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1373 u123 123),Z2336,Z3716⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1539 32),(R Z2699 u114 114),Z3920⟩,⟨Z739,Z1842,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4028⟩,⟨(R u70 Z1102 70),(R u121 Z2100 121),Z3390,(R Z4134 u51 51)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4167 u63 63),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1156 71),(R Z2169 u122 122),Z3514⟩,⟨Z424,(R (R Z1451 u25 25) u61 61),(R u112 Z2371 112),Z3827⟩,⟨Z618,(R u65 Z1670 65),(R (R (R Z2832 u51 51) u53 53) u63 63),Z3951⟩,⟨(R (R Z924 u17 17) u51 51),(R Z1902 u69 69),(R (R Z3207 u122 122) u125 125),(R Z4058 u53 53)⟩⟩,⟨⟨Z162,(R u121 Z1255 121),(R u112 Z2255 112),Z3578⟩,⟨Z468,(R u32 Z1483 32),(R u112 (R Z2485 u111 111) 112),Z3875⟩,⟨(R u70 Z661 70),(R Z1742 u114 114),Z2850,Z3976⟩,⟨Z985,Z1958,(R u112 Z3304 112),Z4080⟩⟩,⟨⟨(R u7 Z295 7),(R Z1321 u122 122),(R (R Z2297 u41 41) u61 61),Z3656⟩,⟨Z513,Z1514,Z2680,Z3906⟩,⟨(R u7 Z697 7),Z1803,Z2905,Z4008⟩,⟨(R u6 Z1060 6),Z2023,Z3352,(R Z4117 u51 51)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1405,Z2348,Z3735⟩,⟨Z565,Z1573,(R Z2750 u125 125),(R Z3928 u51 51)⟩,⟨(R u112 Z769 112),Z1849,Z3096,Z4033⟩,⟨(R u7 Z1113 7),(R u121 Z2107 121),Z3436,Z4138⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u32 Z1174 32),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3546⟩,⟨Z434,Z1460,Z2393,Z3854⟩,⟨(R Z627 u69 69),(R u65 Z1681 65),Z2836,Z3957⟩,⟨Z942,(R u6 Z1920 6),(R (R Z3259 u123 123) u125 125),(R Z4062 u63 63)⟩⟩,⟨⟨Z189,Z1269,(R u112 Z2260 112),Z3596⟩,⟨Z477,Z1488,(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3881⟩,⟨(R u70 Z670 70),Z1746,Z2859,Z3982⟩,⟨Z1001,(R u7 Z1976 7),Z3318,Z4086⟩⟩,⟨⟨(R u71 Z310 71),(R (R (R Z1345 u25 25) u28 28) u59 59),(R (R Z2323 u111 111) u125 125),Z3690⟩,⟨Z524,Z1526,Z2690,Z3910⟩,⟨(R u7 Z706 7),(R (R Z1824 u44 44) u52 52),Z2909,Z4012⟩,⟨(R u70 Z1086 70),(R u112 Z2045 112),Z3375,Z4121⟩⟩,⟨⟨(R u1 Z379 1),Z1415,(R u112 Z2357 112),Z3756⟩,⟨Z577,Z1579,Z2782,Z3933⟩,⟨Z845,(R (R (R Z1875 u5 5) u33 33) u53 53),(R (R Z3100 u122 122) u123 123),Z4039⟩,⟨(R u7 Z1122 7),Z2135,Z3446,(R Z4155 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),(R Z4160 u53 53),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1144 71),(R (R Z2143 u44 44) u58 58),Z3500⟩,⟨(R u65 Z403 65),(R Z1423 u96 96),Z2362,Z3780⟩,⟨Z599,(R u32 Z1595 32),Z2794,(R Z3938 u63 63)⟩,⟨Z882,Z1886,(R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64),(R Z4047 u63 63)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,(R (R Z2221 u111 111) u123 123),Z3568⟩,⟨Z450,(R Z1476 u125 125),(R u112 Z2474 112),Z3862⟩,⟨(R u6 Z638 6),(R u50 Z1705 50),Z2841,(R Z3967 u51 51)⟩,⟨(R (R Z973 u28 28) u52 52),(R u70 Z1941 70),Z3292,(R Z4072 u53 53)⟩⟩,⟨⟨(R u70 Z274 70),(R (R Z1295 u28 28) u58 58),(R u112 Z2266 112),Z3616⟩,⟨Z486,(R u32 Z1496 32),(R (R Z2642 u113 113) u123 123),Z3899⟩,⟨(R u70 Z679 70),Z1780,(R (R (R Z2885 u52 52) u54 54) u64 64),Z3992⟩,⟨Z1032,(R u71 Z1994 71),Z3328,(R Z4107 u51 51)⟩⟩,⟨⟨Z315,(R Z1370 u123 123),Z2329,Z3712⟩,⟨(R (R Z550 u28 28) u44 44),(R u32 Z1535 32),(R Z2695 u114 114),Z3917⟩,⟨(R u71 Z726 71),Z1833,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4021⟩,⟨(R u70 Z1097 70),(R u121 Z2093 121),Z3385,Z4129⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4164 u63 63),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u71 Z1152 71),(R Z2166 u122 122),Z3509⟩,⟨(R u65 Z412 65),Z1428,(R u112 Z2367 112),Z3820⟩,⟨Z610,(R (R u32 Z1611 32) u64 64),(R Z2804 u114 114),Z3948⟩,⟨Z898,Z1895,Z3199,Z4053⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1246 121),Z2252,Z3574⟩,⟨Z460,(R Z1480 u125 125),(R u112 (R Z2482 u111 111) 112),Z3868⟩,⟨(R u6 Z650 6),Z1721,Z2846,Z3973⟩,⟨Z978,(R u70 Z1949 70),(R u112 Z3298 112),(R Z4076 u63 63)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1318 u122 122),Z2276,Z3635⟩,⟨Z506,Z1506,(R (R Z2646 u113 113) u123 123),Z3903⟩,⟨(R u7 Z691 7),Z1794,Z2897,(R Z4004 u51 51)⟩,⟨(R (R Z1051 u69 69) u81 81),(R Z2005 u111 111),Z3337,(R Z4112 u63 63)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1374 u123 123),Z2337,Z3719⟩,⟨Z559,(R u32 Z1540 32),Z2729,Z3921⟩,⟨(R u32 Z745 32),Z1844,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4029⟩,⟨(R u70 Z1103 70),(R u121 Z2102 121),Z3401,(R Z4135 u53 53)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1163,Z2170,Z3517⟩,⟨Z425,(R (R Z1453 u25 25) u61 61),Z2372,Z3828⟩,⟨Z619,(R u65 Z1673 65),Z2833,Z3952⟩,⟨Z929,Z1905,(R Z3208 u125 125),Z4059⟩⟩,⟨⟨Z164,(R u121 Z1258 121),(R u112 Z2256 112),Z3579⟩,⟨Z469,(R u32 Z1484 32),(R u112 (R Z2486 u111 111) 112),Z3876⟩,⟨(R u70 Z664 70),(R Z1743 u114 114),Z2855,(R Z3977 u63 63)⟩,⟨Z992,(R u7 Z1965 7),(R u112 Z3307 112),Z4081⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1322,(R (R Z2299 u41 41) u61 61),Z3658⟩,⟨Z519,Z1516,Z2681,Z3907⟩,⟨(R u7 Z701 7),Z1812,Z2906,Z4009⟩,⟨(R u6 Z1063 6),(R Z2033 u48 48),Z3353,(R Z4118 u53 53)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1409,(R Z2351 u48 48),Z3746⟩,⟨Z572,Z1575,(R (R Z2751 u113 113) u125 125),(R Z3930 u53 53)⟩,⟨(R u112 Z772 112),Z1850,Z3097,Z4034⟩,⟨(R u7 Z1116 7),(R u121 Z2109 121),Z3437,(R Z4139 u63 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u32 Z1178 32),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3547⟩,⟨Z437,Z1465,Z2395,Z3858⟩,⟨(R Z628 u69 69),(R u65 Z1684 65),Z2837,Z3958⟩,⟨(R Z945 u81 81),(R u6 Z1923 6),(R (R (R Z3260 u111 111) u123 123) u125 125),Z4063⟩⟩,⟨⟨Z190,Z1286,(R u112 Z2261 112),Z3602⟩,⟨Z478,Z1490,Z2626,Z3895⟩,⟨(R u70 Z673 70),Z1751,Z2869,Z3984⟩,⟨Z1002,(R u7 Z1977 7),Z3319,Z4087⟩⟩,⟨⟨(R u71 Z311 71),(R (R (R Z1346 u25 25) u28 28) u59 59),(R (R Z2325 u111 111) u125 125),Z3696⟩,⟨Z526,(R Z1528 u96 96),Z2691,Z3911⟩,⟨(R u71 Z714 71),(R (R Z1825 u44 44) u52 52),Z2910,(R Z4013 u63 63)⟩,⟨(R u70 Z1089 70),(R u112 Z2048 112),Z3376,(R Z4122 u63 63)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1416,(R u112 Z2358 112),Z3763⟩,⟨Z579,(R Z1581 u96 96),Z2783,Z3934⟩,⟨(R u50 Z858 50),Z1880,(R (R Z3101 u122 122) u123 123),(R Z4042 u51 51)⟩,⟨(R u7 Z1127 7),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3469,(R Z4156 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4161 u53 53) u63 63),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1146 71),Z2161,Z3501⟩,⟨(R u65 Z405 65),(R Z1424 u96 96),Z2363,Z3782⟩,⟨(R Z601 u5 5),(R u32 (R Z1608 u28 28) 32),(R Z2800 u114 114),Z3940⟩,⟨(R (R Z894 u81 81) u114 114),Z1889,(R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64),Z4048⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1202,(R (R Z2222 u111 111) u123 123),Z3569⟩,⟨Z451,(R Z1477 u125 125),(R u112 Z2475 112),Z3863⟩,⟨(R u6 Z644 6),(R u50 Z1707 50),Z2843,(R Z3968 u51 51)⟩,⟨(R (R Z975 u28 28) u52 52),(R u70 Z1944 70),(R u112 Z3293 112),Z4073⟩⟩,⟨⟨(R u70 Z275 70),Z1296,(R u112 Z2267 112),Z3619⟩,⟨Z490,(R u32 Z1497 32),(R Z2643 u113 113),Z3900⟩,⟨Z682,Z1784,Z2887,Z3994⟩,⟨Z1034,(R u71 Z1997 71),Z3331,(R Z4108 u53 53)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1371 u123 123),Z2334,Z3713⟩,⟨(R (R Z551 u28 28) u44 44),(R u32 Z1536 32),(R Z2696 u114 114),Z3918⟩,⟨(R u71 Z729 71),Z1837,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),(R Z4026 u51 51)⟩,⟨(R u70 Z1099 70),(R u121 Z2096 121),Z3386,Z4130⟩⟩⟩,⟨⟨⟨⟨Z35,Z4165,Z35,Z35⟩,(R u71 Z1153 71),(R Z2167 u122 122),Z3510⟩,⟨Z417,(R Z1449 u25 25),(R u112 Z2368 112),Z3823⟩,⟨Z612,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2805 u114 114),Z3949⟩,⟨Z903,(R Z1900 u69 69),(R (R Z3205 u122 122) u125 125),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1249 121),Z2253,Z3575⟩,⟨Z463,Z1481,(R u112 (R Z2483 u111 111) 112),Z3873⟩,⟨(R u6 Z651 6),Z1724,Z2847,Z3974⟩,⟨Z982,(R u70 Z1950 70),Z3301,Z4078⟩⟩,⟨⟨(R u70 Z279 70),(R Z1319 u122 122),Z2280,Z3652⟩,⟨Z507,Z1512,Z2678,Z3904⟩,⟨(R u7 Z694 7),Z1795,Z2900,(R Z4006 u53 53)⟩,⟨(R (R Z1053 u69 69) u81 81),Z2011,Z3339,Z4113⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1403,Z2339,Z3722⟩,⟨Z560,Z1571,(R (R Z2747 u113 113) u125 125),Z3922⟩,⟨(R u32 Z751 32),Z1847,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4030⟩,⟨Z1105,(R u121 Z2104 121),Z3412,Z4136⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1168 32),Z2188,Z3522⟩,⟨Z431,(R (R Z1454 u25 25) u61 61),Z2374,Z3829⟩,⟨Z622,(R u65 Z1675 65),Z2834,Z3955⟩,⟨Z931,(R u6 Z1909 6),(R (R Z3209 u122 122) u125 125),Z4060⟩⟩,⟨⟨Z187,(R u121 Z1261 121),Z2257,Z3589⟩,⟨Z472,(R u32 Z1485 32),(R u112 Z2487 112),Z3877⟩,⟨(R u70 Z667 70),(R Z1744 u114 114),Z2856,(R Z3978 u63 63)⟩,⟨Z998,(R u7 Z1967 7),(R Z3312 u96 96),(R Z4084 u51 51)⟩⟩,⟨⟨(R u71 Z308 71),(R (R Z1343 u25 25) u28 28),(R (R Z2301 u41 41) u61 61),Z3670⟩,⟨Z521,Z1517,Z2682,Z3908⟩,⟨(R u7 Z703 7),(R (R Z1820 u44 44) u52 52),Z2907,Z4010⟩,⟨(R u6 Z1069 6),(R u112 Z2042 112),Z3372,Z4119⟩⟩,⟨⟨(R u1 Z370 1),Z1410,(R Z2353 u48 48),Z3749⟩,⟨Z575,Z1576,(R (R Z2752 u113 113) u125 125),Z3931⟩,⟨(R u112 Z778 112),Z1851,Z3098,Z4036⟩,⟨(R u7 Z1118 7),Z2112,Z3439,(R (R Z4153 u51 51) u53 53)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u32 Z1181 32),(R (R Z2217 u111 111) u123 123),Z3563⟩,⟨Z440,Z1466,(R (R Z2406 u48 48) u63 63),Z3859⟩,⟨(R Z632 u69 69),(R Z1687 u113 113),Z2838,Z3959⟩,⟨(R Z947 u81 81),(R u70 Z1935 70),(R (R Z3261 u111 111) u125 125),Z4066⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z1291 u25 25) u28 28) u58 58),(R u112 Z2262 112),Z3613⟩,⟨Z480,(R u32 Z1492 32),Z2627,Z3896⟩,⟨(R u70 Z674 70),Z1774,(R (R (R Z2880 u52 52) u54 54) u64 64),Z3986⟩,⟨Z1003,(R u7 Z1978 7),Z3320,Z4088⟩⟩,⟨⟨(R u71 Z312 71),(R (R Z1347 u28 28) u59 59),(R (R Z2326 u111 111) u125 125),Z3707⟩,⟨Z527,(R Z1531 u96 96),Z2692,Z3912⟩,⟨(R u71 Z717 71),Z1828,Z2911,(R Z4014 u63 63)⟩,⟨(R u70 Z1091 70),(R u112 Z2051 112),Z3380,(R Z4126 u51 51)⟩⟩,⟨⟨(R u65 Z396 65),Z1417,(R u112 Z2359 112),Z3775⟩,⟨Z580,(R Z1585 u96 96),Z2787,Z3935⟩,⟨(R u50 Z860 50),Z1881,(R (R Z3102 u122 122) u123 123),(R Z4043 u53 53)⟩,⟨(R u7 Z1129 7),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3470,(R (R Z4157 u51 51) u63 63)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
