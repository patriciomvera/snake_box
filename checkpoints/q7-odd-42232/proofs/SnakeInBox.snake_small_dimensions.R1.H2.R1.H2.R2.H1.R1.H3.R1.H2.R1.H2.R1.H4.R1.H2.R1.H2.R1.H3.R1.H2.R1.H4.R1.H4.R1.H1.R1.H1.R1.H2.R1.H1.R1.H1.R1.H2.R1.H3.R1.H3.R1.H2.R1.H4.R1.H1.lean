import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s2457315 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 128657491050586) (lf 286739) (lf 286739)) (lf 3288703013) (lf 1744981) (lf 3162371)) (node (lf 927837191354318982) (lf 1396146674166186006) (lf 1135028616360984732) (lf 3440961)) (node (lf 50031738740763) (lf 139650796044446) (lf 1071983720075411622) (lf 3187075)) (node (lf 11476967587) (lf 12175256455500821782594) (lf 140203773485263) (lf 17046683655))) (node (node (lf 172037) (lf 8707709976289488486564) (lf 1540282755446358038) (lf 3195149)) (node (lf 10134659219) (lf 11584834534455804051498) (lf 69825364418639) (lf 3342673)) (node (lf 1946378261) (lf 13356277955) (lf 13355938164705535475754) (lf 1105925)) (node (lf 2751782947) (lf 7315497035) (lf 1153052362329948336) (lf 15704662122))) (node (node (lf 9739988966106397196292) (lf 16040583343) (lf 136903762043033) (lf 3408153)) (node (lf 10537345173) (lf 4094124077) (lf 193520355377184) (lf 3318163)) (node (lf 2214846487) (lf 1630279) (lf 7315742797) (lf 15435874309)) (node (lf 10920724719606218129416) (lf 5436465223) (lf 136904768684216) (lf 139648178307096))) (node (node (lf 918828892453732484) (lf 1466531) (lf 122060556427466) (lf 3178801)) (node (lf 963857191810515078) (lf 4228341807) (lf 6644342821) (lf 3539303)) (node (lf 14966841503) (lf 15638143175) (lf 69826438324303) (lf 11275395112)) (node (lf 10994736881380318609451) (lf 16040845519) (lf 210015244632158) (lf 138550948364346)))) (node (node (node (node (lf 1204357) (lf 128658296356966) (lf 1204357) (lf 1204357)) (lf 7315365933) (lf 1531270608053633044) (lf 3227907)) (node (lf 401425) (lf 466985) (lf 8523604059) (lf 3162439)) (node (lf 102815008792731) (lf 4094107681) (lf 16712016103) (lf 3416479)) (node (lf 15235080355) (lf 129206375243971) (lf 9372022478413690945710) (lf 11274616849))) (node (node (lf 1220741) (lf 7449468971) (lf 122610110881991) (lf 3162383)) (node (lf 12013723795) (lf 105016045559979) (lf 140202699612367) (lf 3473749)) (node (lf 4093878293) (lf 15235342531) (lf 130307900334251) (lf 1187973)) (node (lf 6912548903) (lf 14027432139) (lf 811059) (lf 16912621692))) (node (node (lf 368657) (lf 3288703017) (lf 16711884953) (lf 3195163)) (node (lf 1237015) (lf 8389107757) (lf 876643) (lf 3490145)) (node (lf 4228112411) (lf 12027736546106338197510) (lf 16980484331) (lf 2031621)) (node (lf 8560081976655523119240) (lf 6375989323) (lf 208915598770236) (lf 119858042454056))) (node (node (lf 385055) (lf 12685090995) (lf 122060489179290) (lf 3408183)) (node (lf 10330428896601853558792) (lf 1040447) (lf 195719646969892) (lf 3457387)) (node (lf 270367) (lf 15638143173) (lf 13503516619794991923246) (lf 14362001415)) (node (lf 129204227498147) (lf 14027448525) (lf 1720444884026638398) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 16644915306) (lf 1335431) (lf 1335431)) (lf 12684992683) (lf 121510330671253) (lf 3416479)) (node (lf 1450129) (lf 12416524441) (lf 6376054815) (lf 3162443)) (node (lf 120409073885339) (lf 1441185969646010400) (lf 16712016041) (lf 3539325)) (node (lf 2751766563) (lf 129207314800843) (lf 17248919785) (lf 14228267092))) (node (node (lf 188423) (lf 11879702695) (lf 118761685827734) (lf 3293455)) (node (lf 46730922074131) (lf 105015911211163) (lf 1144036915530088654) (lf 3424599)) (node (lf 14832345243) (lf 46734412128323) (lf 129207851638955) (lf 12482723845)) (node (lf 127005338443943) (lf 14027432133) (lf 1851570) (lf 102264782405656))) (node (node (lf 1417361) (lf 797232803100295312) (lf 1558297154224275530) (lf 3424547)) (node (lf 5838725143) (lf 16980091067) (lf 7181459523) (lf 3391845)) (node (lf 10805829783) (lf 15503909063) (lf 139104127639725) (lf 17046683653)) (node (lf 1400875) (lf 7449862223) (lf 141304224653501) (lf 138549740404776))) (node (node (lf 1433745) (lf 103366442500260) (lf 139103053766861) (lf 3522871)) (node (lf 7969714099905612644488) (lf 69823216705583) (lf 1612349146651181126) (lf 3359091)) (node (lf 88521290481808) (lf 1044949476048404616) (lf 16040943791) (lf 15435874311)) (node (lf 129205167055019) (lf 6107603027) (lf 140754603065534) (lf 139652204838996)))) (node (node (node (node (lf 1597603) (lf 17047683198) (lf 1597603) (lf 1597603)) (lf 15906250925) (lf 120960574849172) (lf 3547567)) (node (lf 1812111379) (lf 136351858360472) (lf 69825364451415) (lf 3178833)) (node (lf 120409073868947) (lf 1597507) (lf 61030211084363) (lf 3441023)) (node (lf 11611185315) (lf 1053962173398221003) (lf 17248690353) (lf 14630920282))) (node (node (lf 1237127) (lf 12819226795) (lf 136903762043093) (lf 3277077)) (node (lf 10268876947) (lf 855787295844155546) (lf 1144036915261587614) (lf 3359067)) (node (lf 14832345237) (lf 11953868503918561476612) (lf 1062978719843958954) (lf 14362001413)) (node (lf 1384489) (lf 15906611405) (lf 136904835801273) (lf 126454038577176))) (node (node (lf 1679493) (lf 417811) (lf 122610379350219) (lf 3162411)) (node (lf 118208171548823) (lf 16980091037) (lf 15772442819) (lf 3359079)) (node (lf 12819095707) (lf 14027382981) (lf 1957999) (lf 1187975)) (node (lf 58827831894059) (lf 14966972619) (lf 140754468831420) (lf 119859250413626))) (node (node (lf 1695879) (lf 103366442385556) (lf 1135028616763703500) (lf 3522875)) (node (lf 7969822190145161560200) (lf 140200551866543) (lf 1071984270166999238) (lf 3506547)) (node (lf 2886000675) (lf 1663051) (lf 17114718415) (lf 2031623)) (node (lf 1053944579064422562) (lf 5839151171) (lf 17249067261) (lf 16644751446))))) (node (node (node (node (node (lf 548883) (lf 16644784218) (lf 548883) (lf 548883)) (lf 4094042157) (lf 186922681647172) (lf 3187075)) (node (lf 1187857) (lf 1396149973103722518) (lf 1826911) (lf 3522881)) (node (lf 50031738707987) (lf 1144019321196232862) (lf 16712016103) (lf 3219847)) (node (lf 15235063971) (lf 12175328513094859710530) (lf 140203773485231) (lf 17046757502))) (node (node (lf 303109) (lf 1433647) (lf 1540278906820018198) (lf 3244301)) (node (lf 10403094675) (lf 11584834534455804051482) (lf 122610245099727) (lf 3375445)) (node (lf 4093878299) (lf 13624713411) (lf 13355929156955920744490) (lf 1106053)) (node (lf 56627600613411) (lf 5436448837) (lf 1153052362061512880) (lf 2031633))) (node (node (lf 11342651529) (lf 8781505959783715651750) (lf 16711885013) (lf 3424537)) (node (lf 14295441557) (lf 4094124061) (lf 23622975520) (lf 3375457)) (node (lf 4228128799) (lf 56630687883331) (lf 7315742765) (lf 15436128358)) (node (lf 97318121808009) (lf 6376005711) (lf 1153058409375531192) (lf 102265856147496))) (node (node (lf 253969) (lf 1466515) (lf 122060556427418) (lf 3211569)) (node (lf 1253401) (lf 8523341883) (lf 7315431461) (lf 3359083)) (node (lf 8191210140627843104918) (lf 14564335813) (lf 69826438324271) (lf 12482723847)) (node (lf 102816082665643) (lf 8781650092566125297862) (lf 210015244632126) (lf 139650460008506)))) (node (node (node (node (lf 1335429) (lf 16644882534) (lf 1335429) (lf 1335429)) (lf 90673421238059478307651620) (lf 186922681532436) (lf 3260675)) (node (lf 663569) (lf 466969) (lf 6376087583) (lf 3211591)) (node (lf 120407194837147) (lf 4094042145) (lf 136904835915945) (lf 3441021)) (node (lf 12013887651) (lf 129207314784459) (lf 16040960233) (lf 11275477032))) (node (node (lf 1351813) (lf 7449468967) (lf 122609976533143) (lf 3211535)) (node (lf 12013756563) (lf 105016045559963) (lf 140202699612319) (lf 3490133)) (node (lf 10805813403) (lf 15235375299) (lf 131407411962059) (lf 10200743941)) (node (lf 6912532515) (lf 13758980293) (lf 679987) (lf 17046683665))) (node (node (lf 630801) (lf 11215841098488869093392) (lf 1794139) (lf 3244315)) (node (lf 2080579607) (lf 8389107741) (lf 811075) (lf 3514795)) (node (lf 6375596055) (lf 14430036163) (lf 15906726093) (lf 2031749)) (node (lf 8560118005452542083208) (lf 7449731147) (lf 25502392380) (lf 126455112319016))) (node (node (lf 647199) (lf 12685090965) (lf 121510733455565) (lf 3424567)) (node (lf 119307280507017) (lf 8523341871) (lf 1603340847549022244) (lf 3285391)) (node (lf 270365) (lf 15637979273) (lf 16040943847) (lf 14362402902)) (node (lf 129205167038635) (lf 1712335) (lf 141304358756543) (lf 128657088397396)))) (node (node (node (node (lf 1597575) (lf 138554169589866) (lf 1597575) (lf 1597575)) (lf 15906218155) (lf 120960776315076) (lf 3449251)) (node (lf 1712273) (lf 16711622825) (lf 8523604047) (lf 3195211)) (node (lf 102815008776339) (lf 1441185969645944864) (lf 1908905) (lf 3359103)) (node (lf 3020234789) (lf 129207314768067) (lf 17248919761) (lf 14362001425))) (node (node (lf 319495) (lf 12819243183) (lf 999917878962077846) (lf 3326223)) (node (lf 46731190542357) (lf 102816351084699) (lf 1004422578034032798) (lf 3473751)) (node (lf 10805813397) (lf 5167947843) (lf 1071986469458690250) (lf 12483338298)) (node (lf 127005338427555) (lf 14832771277) (lf 141303956185305) (lf 116558433779736))) (node (node (lf 1679505) (lf 1466419) (lf 1558297154224275482) (lf 3457315)) (node (lf 84023517438318590189256710) (lf 139100906021037) (lf 15772475619) (lf 3424613)) (node (lf 12819112095) (lf 127007486173379) (lf 16980484301) (lf 17046741118)) (node (lf 32438747504683) (lf 14027448523) (lf 141304224522429) (lf 139649252048936))) (node (node (lf 1695889) (lf 103366442500244) (lf 139103053766813) (lf 3359035)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 1612349146651181094) (lf 3391859)) (node (lf 88521156264080) (lf 1044953874094915720) (lf 17114718439) (lf 15436144742)) (node (lf 129205167022243) (lf 5704933443) (lf 140754602934462) (lf 119861129461846)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 12684992677) (lf 990910679573102740) (lf 3383707)) (node (lf 3422724115) (lf 1531963) (lf 52232909938719) (lf 3211601)) (node (lf 837756402579759250) (lf 4765294659) (lf 61030211084331) (lf 3473791)) (node (lf 11611218085) (lf 1679437) (lf 1153052362330144976) (lf 15435874321))) (node (node (lf 1368199) (lf 16040452267) (lf 119311441764505) (lf 3326229)) (node (lf 117108257235091) (lf 846779546229620890) (lf 23623090256) (lf 3391835)) (node (lf 14832607389) (lf 14295802051) (lf 1071985919098699946) (lf 14362386518)) (node (lf 26940786663461) (lf 8707854109071898132676) (lf 140754200363224) (lf 128653061865496))) (node (node (lf 1417373) (lf 3959840803) (lf 122610379350171) (lf 3195179)) (node (lf 118208171532435) (lf 1135011022429847708) (lf 15772442787) (lf 3408231)) (node (lf 14966579355) (lf 15637995717) (lf 69826438324327) (lf 10200743943)) (node (lf 58827831861283) (lf 16040714443) (lf 140754468700348) (lf 126456320278586))) (node (node (lf 1433759) (lf 3825623063) (lf 995415378645057692) (lf 3350935)) (node (lf 1269787) (lf 140200551866527) (lf 1071984270166999206) (lf 3539315)) (node (lf 3422904355) (lf 58829979623499) (lf 17114718383) (lf 2031751)) (node (lf 1417261) (lf 5839151123) (lf 17249067257) (lf 138552827412566))))) (node (node (node (node (node (lf 548899) (lf 138553095848026) (lf 548899) (lf 548899)) (lf 7315267629) (lf 186922681647124) (lf 3195139)) (node (lf 139273) (lf 1396149972701069334) (lf 6376087639) (lf 3547567)) (node (lf 10404224882845128286226) (lf 139650795946142) (lf 1908967) (lf 3375485)) (node (lf 11476983971) (lf 120410416455883) (lf 140203773452495) (lf 10200743953))) (node (node (lf 565253) (lf 7449485359) (lf 1540282755446259734) (lf 3260685)) (node (lf 12013707411) (lf 11584834534455803985946) (lf 140202699612375) (lf 3391829)) (node (lf 2214830101) (lf 15235326147) (lf 13355938164155175485482) (lf 1187845)) (node (lf 3154452519) (lf 7315529805) (lf 1153051262549885104) (lf 2031761))) (node (node (lf 6198790635083801870468) (lf 1450033) (lf 14564368537) (lf 3522841)) (node (lf 14295474325) (lf 8389107771) (lf 1859683) (lf 3408225)) (node (lf 6375612447) (lf 56630687948871) (lf 8389501005) (lf 15704342533)) (node (lf 101716705222793) (lf 7449747535) (lf 2072701) (lf 116559507521576))) (node (node (lf 385041) (lf 12550824099) (lf 999920078253801626) (lf 3309873)) (node (lf 18143619768341) (lf 516143) (lf 195720318304324) (lf 3391851)) (node (lf 1318945) (lf 15638077637) (lf 69826438291535) (lf 12483354682)) (node (lf 129204361732267) (lf 1712209) (lf 210015244501054) (lf 117661971955796)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 11879686315) (lf 121510599237829) (lf 3326211)) (node (lf 1187977) (lf 3825541145) (lf 6376054863) (lf 3227975)) (node (lf 102814874558611) (lf 11806195463340117327904) (lf 15638257833) (lf 3473789)) (node (lf 15235113123) (lf 120410416439491) (lf 17248936169) (lf 12482723857))) (node (node (lf 1613957) (lf 7449600047) (lf 122060287959238) (lf 3244303)) (node (lf 801725406134829203) (lf 103916399583387) (lf 140202699579599) (lf 3359063)) (node (lf 10537361557) (lf 1017924579749298371) (lf 131407411962027) (lf 10201636888)) (node (lf 6912598055) (lf 14832738507) (lf 203416228479026) (lf 17046839422))) (node (node (lf 9887797121271134814212) (lf 11879702701) (lf 52232909905995) (lf 3277083)) (node (lf 5838675991) (lf 12685107373) (lf 811043) (lf 3539297)) (node (lf 86441664369572614550798358) (lf 15503777987) (lf 15906726061) (lf 16912449541)) (node (lf 8560118009301034123400) (lf 6375989319) (lf 208915598770236) (lf 128654135607336))) (node (node (lf 9961593105864873607174) (lf 12416491669) (lf 139103053766869) (lf 3473719)) (node (lf 119309428007063) (lf 8523341855) (lf 195720318058532) (lf 3309935)) (node (lf 270361) (lf 1044953874766020804) (lf 17114718443) (lf 14630469639)) (node (lf 102816082649251) (lf 1712333) (lf 140203773386943) (lf 16644735060)))) (node (node (node (node (lf 1335443) (lf 139653681234026) (lf 1335443) (lf 1335443)) (lf 11879686309) (lf 120960776315028) (lf 3482023)) (node (lf 1204243) (lf 16711622809) (lf 8523603999) (lf 3244363)) (node (lf 120407194820755) (lf 1441185969377509408) (lf 16712016041) (lf 3383707)) (node (lf 10773096719422698307588) (lf 981897982156300482) (lf 17248886993) (lf 14362484822))) (node (node (lf 581639) (lf 16040468655) (lf 122060220711062) (lf 3178773)) (node (lf 10182728842672787832836) (lf 855787295844221098) (lf 1144036915530088606) (lf 3490135)) (node (lf 14832378013) (lf 5704818755) (lf 1071986469458690218) (lf 14227767301)) (node (lf 783718705347707014) (lf 14832738501) (lf 141303956185273) (lf 117657945423896))) (node (node (lf 1286277) (lf 483379) (lf 1558297154224209946) (lf 3178789)) (node (lf 87421443301523) (lf 139100906021021) (lf 15504007363) (lf 3457381)) (node (lf 14966595743) (lf 127008023044291) (lf 16980484269) (lf 1187847)) (node (lf 58827026571307) (lf 14966989007) (lf 139104127525053) (lf 116560715481146))) (node (node (lf 1302663) (lf 101167016476820) (lf 139103053717709) (lf 3391803)) (node (lf 7969822186296669536392) (lf 8523341871) (lf 1612345298024710182) (lf 3424627)) (node (lf 1335331) (lf 1044953874766020744) (lf 16040911055) (lf 15704342535)) (node (lf 837765199746654370) (lf 5704933395) (lf 140203706269886) (lf 126458199326806)))) (node (node (node (lf 1089541) (lf 15906218149) (lf 1761367) (lf 3211529)) (node (lf 1812127763) (lf 33539064487963) (lf 69825364451407) (lf 3244369)) (node (lf 981871590655615122) (lf 5033730115) (lf 59930564976683) (lf 3506559)) (node (lf 774711505958748292) (lf 5436448843) (lf 1153052362330144944) (lf 15436226662))) (node (node (lf 1630343) (lf 12819226791) (lf 16711885015) (lf 3227927)) (node (lf 10537312403) (lf 855786745484361882) (lf 23623090208) (lf 3440987)) (node (lf 8117414157133615939732) (lf 14295867589) (lf 1941613) (lf 14630469637)) (node (lf 10920724719606218145828) (lf 1695823) (lf 140754200363192) (lf 16644243480))) (node (node (lf 1679517) (lf 3959840787) (lf 121510733373595) (lf 3244331)) (node (lf 711652314142883974) (lf 1564735) (lf 1053968771877191842) (lf 3424615)) (node (lf 12819095703) (lf 13356277897) (lf 61030076833871) (lf 10201653272)) (node (lf 10994520702001000833058) (lf 14966972615) (lf 139104060407996) (lf 128655343566906))) (node (node (lf 1695903) (lf 1396149973103820838) (lf 1135028616763703452) (lf 3375425)) (node (lf 32437673631771) (lf 105015844126878) (lf 1044962122311188646) (lf 3252619)) (node (lf 87650737709102135901454371) (lf 58829979639883) (lf 140203773485287) (lf 16912449543)) (node (lf 3288703019) (lf 6107586627) (lf 17249050873) (lf 139652339056726))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139652607492186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 4094009381) (lf 1531270608053633044) (lf 3219847)) (node (lf 270353) (lf 1515577) (lf 6376087631) (lf 3227973)) (node (lf 10404368998033204142098) (lf 4228358177) (lf 15638257833) (lf 3391869)) (node (lf 12013854883) (lf 129206509478091) (lf 140203773452463) (lf 10201735192))) (node (node (lf 1122437) (lf 3154468903) (lf 12617996332616565440534) (lf 3326221)) (node (lf 10403111059) (lf 11584834533905444192282) (lf 122610245099679) (lf 3424597)) (node (lf 4093911069) (lf 13624729795) (lf 131407546245323) (lf 1089553)) (node (lf 56628003282983) (lf 7315497029) (lf 811091) (lf 16912449553))) (node (node (lf 237585) (lf 3288719401) (lf 136903762026649) (lf 3162395)) (node (lf 7822122132367603810436) (lf 68723570860061) (lf 843875) (lf 3440993)) (node (lf 2080595991) (lf 12027664488512300269574) (lf 8389500973) (lf 15704563818)) (node (lf 8560118009301034123428) (lf 5302214727) (lf 25502392428) (lf 117659019165736))) (node (node (lf 647185) (lf 12550824083) (lf 120960977551514) (lf 3359031)) (node (lf 10330428900450345598996) (lf 516127) (lf 195720318304292) (lf 3441003)) (node (lf 2214846489) (lf 14027366537) (lf 69826438291503) (lf 14228185172)) (node (lf 102815948431523) (lf 1513254010252525584) (lf 1720444884026638398) (lf 119860995244116)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 11611234469) (lf 121510599237781) (lf 3350935)) (node (lf 1319057) (lf 3825541145) (lf 8523604055) (lf 3342663)) (node (lf 120407060603027) (lf 1441185969646010416) (lf 2040041) (lf 3506557)) (node (lf 1351717) (lf 129206509461699) (lf 17248936145) (lf 12483436602))) (node (node (lf 73735) (lf 11879702699) (lf 122060287959190) (lf 3260687)) (node (lf 1220629) (lf 105015911276699) (lf 140202699579551) (lf 3408215)) (node (lf 12684861595) (lf 1613893) (lf 131407411765419) (lf 11275378728)) (node (lf 127004935774371) (lf 15906480331) (lf 1859763) (lf 92369177608216))) (node (node (lf 1286289) (lf 11879686313) (lf 50033349713947) (lf 3359007)) (node (lf 5838659603) (lf 12685107357) (lf 7181492323) (lf 3375461)) (node (lf 10805829787) (lf 14430101703) (lf 139104127639757) (lf 16912523388)) (node (lf 8560118009301034107016) (lf 7449731143) (lf 141304224653533) (lf 16644374568))) (node (node (lf 1302673) (lf 12684927125) (lf 121510733455517) (lf 3506487)) (node (lf 6789122479188201341064) (lf 8523341883) (lf 1892455) (lf 3482023)) (node (lf 88521290514576) (lf 972891882010476680) (lf 16040943823) (lf 14630838362)) (node (lf 129204361715875) (lf 5839167571) (lf 140754603065566) (lf 138552693194836)))) (node (node (node (node (lf 1597587) (lf 16913465468) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 118761551593620) (lf 3514795)) (node (lf 1543675923) (lf 136901614182553) (lf 52232909938767) (lf 3342667)) (node (lf 120409073901723) (lf 1441184869865881632) (lf 1925227) (lf 3408255)) (node (lf 11342749859) (lf 1053955576194228418) (lf 17248886961) (lf 14630469649))) (node (node (lf 1122439) (lf 11745452199) (lf 14564384981) (lf 3227925)) (node (lf 10182981046450943836164) (lf 855787295844221082) (lf 1144036915530023070) (lf 3539287)) (node (lf 12684861589) (lf 5704884293) (lf 1071986469458493610) (lf 14228168788)) (node (lf 1035923583015338118) (lf 15906480325) (lf 141303956054201) (lf 119856968712216))) (node (node (lf 1417349) (lf 417827) (lf 1558295504352788506) (lf 3424553)) (node (lf 118207768879251) (lf 16980091053) (lf 15504007331) (lf 3506533)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 1135037413930401964) (lf 1105937)) (node (lf 58827831877675) (lf 13893198023) (lf 140754468831452) (lf 117660227125306))) (node (node (lf 1433735) (lf 103366039732372) (lf 139103053717661) (lf 3440955)) (node (lf 7969822190145161576584) (lf 8523341855) (lf 13208364209366475784230) (lf 3473779)) (node (lf 2885984291) (lf 1044953874766004360) (lf 16040911023) (lf 15704580202)) (node (lf 1053937981860438178) (lf 6107619411) (lf 141304359002361) (lf 128657222615126)))) (node (node (node (lf 73733) (lf 15906349229) (lf 1540282755446358086) (lf 3178765)) (node (lf 3422740499) (lf 94902964506261946789871642) (lf 69825364451359) (lf 3260753)) (node (lf 1286173) (lf 5033746499) (lf 13355938164705535475786) (lf 3539327)) (node (lf 1368103) (lf 5167996997) (lf 1071986469257216176) (lf 15704342545))) (node (node (lf 1122313) (lf 16040452263) (lf 14564384921) (lf 3375385)) (node (lf 14295408787) (lf 1548349) (lf 193520355377184) (lf 3490139)) (node (lf 1302559) (lf 954875284410613892) (lf 8389501035) (lf 14630821978)) (node (lf 10920724719606218145800) (lf 5436465227) (lf 140754200232120) (lf 138548666662936))) (node (node (lf 1679533) (lf 1532083) (lf 122610245001371) (lf 3457325)) (node (lf 963857191877664902) (lf 516155) (lf 7315677253) (lf 3457383)) (node (lf 14966579351) (lf 14564335815) (lf 61030076833839) (lf 11274616839)) (node (lf 10994736874783114616866) (lf 16040714439) (lf 2089087) (lf 16644522042))) (node (node (lf 1695919) (lf 1396149973103820822) (lf 1135028616763637916) (lf 3408193)) (node (lf 50031738724379) (lf 139650796044462) (lf 1071984270166769830) (lf 3449251)) (node (lf 11208532131) (lf 58829979607107) (lf 131407411994831) (lf 16912539772)) (node (lf 3020251173) (lf 6107586579) (lf 141304291885304) (lf 126458467762266))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d240ec0c3082d 0xc8c299481f8682 0x184c3854821864a 0x1b2412c5c71047) (w 0x1c0c31548278c56 0x20a6003806d0c0a 0x10b2415c1ab035a 0xbbc2f1482d86a2)) (q (w 0x20c62548460905f 0x153c03048338722 0x1c0434c454f8aa2 0x63c27345518c52) (w 0x20de38a8666906b 0x13430087010c3d 0xe4c29c4839800e 0x1804003483b89b2))) (q (q (w 0x13430386208c03 0x182315c62b0c43 0x14d429d821f075e 0x994133801a907b) (w 0x210616a854e907f 0x1a8a421c47100c1 0x134c2d848458c36 0x211642286ac908f)) (q (w 0x9fa424c1a904f9 0x185436a484b819a 0x213e08c8462909b 0x214617d84af0be9) (w 0x1b7a429c0af0809 0x33c41546df8dde 0x17e42f7485581a2 0x175a42cc57910af)))) (q (q (q (w 0x1324292485b875e 0x217e26b801a90bb 0x202430c5fb0bdd 0x1c5437148638482) (w 0x14fc28f46e38e0a 0x15ac29d48658992 0x21a60f9853a90cf 0x10ba431c3df10c5)) (q (w 0x132c003486b8872 0x216a265c6070c0a 0x2fc20a4607875a 0x21b626384e690b7) (w 0x1b62437c3b500c1 0x10f421848718e2a 0x15cc2d1487386a2 0x21de21b843090eb))) (q (q (w 0x107a43cc3f1080d 0x21ee1fb8497068a 0x1c62346c6fd0d19 0x21fe358887d8dfe) (w 0xd1420f83d109e1 0x220e1a888769103 0x2216282857309fd 0x19ca443c2530b59)) (q (w 0x131c27446738c36 0x222e25284349113 0x1702446c7150e25 0x1c24352488f8526) (w 0x1b5437786a89123 0x185e30b86aa8d53 0x10ba355c39308d1 0x12242f248938906))))) (q (q (q (q (w 0x225e24185e4912b 0x21e6012802110f1 0x226630887070b95 0x17c244dc7090e0d) (w 0xe44234489d8ae6 0xb142e5489f8946 0x841f784069143 0xb4415b48a3804a)) (q (w 0x186c38985e4914b 0x107c1e785e0914f 0x192638186489153 0x178a455c25f056d) (w 0x223a1e8c5e507a2 0x1c0432348ad8a2a 0x199c38a867c8c8f 0x22be28785ba8ccf))) (q (q (w 0x182458c87d0bc5 0x1c2436848b38aaa 0xf161e285e0916b 0x20245bc5030b75) (w 0x223436148b9847a 0x13e245ec5e11177 0x16142f748bf86a2 0x123c2f248c1895a)) (q (w 0x231626384f49187 0x22ca463c4c709e1 0x223436748b38aa6 0x195e37f86569193) (w 0xaf2465c5650bc1 0x16bc29a48cd8232 0x1b43078632919f 0x94010840a8c1f)))) (q (q (q (w 0xf161e183c48c67 0x1b542f186150e35 0x1b5622485be8c2b 0x107a468c7150d59) (w 0x1bfc3584845908a 0x234e43f841e8d63 0x123c46ac2e90bc9 0x23662b6886091af)) (q (w 0x1c1246dc4410b81 0x237e2e388dd911a 0x16fa470c2950b79 0x67c27d48e3852a) (w 0xba42f148e5898a 0x23a61a0850091cf 0x210a475c50509f5 0xd7c21a484388e6))) (q (q (w 0x155c2d248ed885e 0x23be02880530126 0xcfa478c5770b45 0x15dc0da48f3876a) (w 0x641aa84f909fa 0x15dc0d984fa91eb 0x2a605480dc8367 0x1c1430d8713105d)) (q (w 0x204247cc5cb11ef 0x131c264880b0ad6 0x176423b88b291f7 0xeac19f48fd8bb6) (w 0x1c0434848ff8646 0xdfc1bd88388d23 0x114c22880ff0206 0x1bb2480c1d703b6)))))) (q (q (q (q (q (w 0x1b42b486310d82 0x1bb641286d28ad3 0x1c1c412c53f0b8d 0x180c30049038c22) (w 0x122423087988c03 0x187c02646038906 0x2442fc88748c3f 0x5b407348758126)) (q (w 0x6dc00c8356920b 0x7241b887a5087a 0x1cc03887590a26 0x13bc0498091011a) (w 0x241e14981ce8393 0x722484c16d0981 0x1e8426484e5065e 0x16920e4c6d1031e))) (q (q (w 0x2440e4853d0a26 0x16cc3d241c98126 0x16ce048808d039e 0x16ce2d985b70f49) (w 0x149429083a10701 0x63c2d981c89217 0x16ce06682808393 0x8061038201062d)) (q (w 0x21d4486c5570b3d 0x24402980510ae6 0xd0421148758126 0x18ae315806c921f) (w 0x1c0c302491182d6 0x9f4458866a8c0b 0x1e9428589069227 0x24404681c90f3a)))) (q (q (q (w 0x9542d641c9831e 0x24562fe85d6920f 0x16c248bc50310e9 0x2cc41c49198656) (w 0x1d5439280830162 0x16e448783708107 0x1e441f78093011a 0x20c20247258886)) (q (w 0x1e1c19b833507de 0x1e5422184490f22 0x6440c986a5087a 0x17223aac1c90f16) (w 0x14f42d2490f8a7e 0x139448dc0930122 0x1e8426485b70b72 0x101c0578274923b))) (q (q (w 0x101e26483ef110e 0x1e6413a83f7110d 0x1ea448a846d081e 0x1324272853d0a7e) (w 0x17f42de49158f42 0x24543c8491f8a06 0x20a203c7a1080e 0x1504205840307e6)) (q (w 0x10e43c3879109ca 0x247420387950882 0x63c3d084c90eaa 0x64c37986d10d4a) (w 0x20e0e4878b0322 0x13242a0833709c9 0x101e131801a8393 0xb7c13f46a584c2))))) (q (q (q (q (w 0x1d5612986d1819a 0x1e9248ac5f90be5 0x156c27940838106 0x208e41186d2923b) (w 0x2440468511039d 0x248e12a827e9243 0x243a492c43d0f49 0x1ea427289279046)) (q (w 0x246c26482bf05a2 0xcbc39249298f42 0x241405782771252 0x97c4928795019a) (w 0xa1c3578641031e 0xa543c385b90b6e 0x16e63d280830c22 0x1e52392c5af04ed))) (q (q (w 0x95413f80cd087a 0x1e1c2dc878f05be 0x18443348287052a 0x1e1a2dcc7a50106) (w 0x6ec077830d02da 0xb7c13f827d0192 0x9e412982bf0512 0x63c047808d04ea)) (q (w 0x24160668904861b 0x10f43ca8929851e 0x1e2c3c7830d015e 0xc342248786861b) (w 0x1e1a186c18f1242 0x10f43ca84491252 0xc3412f8275015e 0x1e942dc89210f16)))) (q (q (q (w 0x184432086690cfe 0x1782041c18f0106 0x1b4c273430d891e 0x14fc487870b0c26) (w 0x20c3d084c90f52 0x184e2ad84f08b73 0x13ca490c26b0b79 0x143c49049298352)) (q (w 0x16e615f85b90bfa 0xc4430cc6190d05 0x5c26e85b08d07 0x17e42eb4921802a) (w 0x24b60b683109257 0x16e43d2492f85c6 0x24c62fc85d88b73 0x1e8429f85d90f51))) (q (q (w 0x2252499c5b90a7a 0xe5c234489585c6 0x24de2fe87a4926b 0x1e8429f87a91266) (w 0x24e6207847a9267 0x12e230ac61509cd 0x28c1cb8469124a 0x176c20780c7002e)) (q (w 0x1bc029804f0e52 0x38c2dc893700e6 0x14c0278938924b 0x24dc2dc89250bb6) (w 0x16c448b84dc924b 0x31c00a801704c6 0x1ca42fb85db081e 0x38c49287a5009e))))))) (q (q (q (q (q (q (w 0x1bb4273440f8b72 0x1e8426480830f52 0x245e1f784048b73 0x16f2492c48f0f59) (w 0x103c2dc49378526 0x11243d2440f9266 0x1ea2207c40f0f0e 0x16e629f891b0bfa)) (q (w 0x16c248dc46d08c1 0x121425d49338306 0x24ee1f784029273 0x17842ab85590b3d) (w 0x24402980510bfa 0x1564186493d8126 0x186c389893d0b46 0x123c2dc84e70d9e))) (q (q (w 0x20c26480930122 0x24fe3d687a10a1e 0xfbc19288870b61 0x110c1b88791067e) (w 0x1e742ac84f10682 0x1ca42fd88750b46 0x24c048808d00a6 0x186c37886d9127e)) (q (w 0x143c2dc84e70d9e 0x13c63d084c90106 0x2442b685490b41 0xb4417e46d98126) (w 0x16c2443c07100de 0x3342104941831a 0x25160b684bc9287 0x1b0c25e49478d8a)))) (q (q (q (w 0x5b421086ad0c36 0xa543c386ad819a 0x1e443ca83ef0906 0x211642289169293) (w 0x16fa4a5c2bf0b95 0x17dc24049499292 0x14c02789490972 0x25263d2807300de)) (q (w 0x1d6439484d510bd 0xd5c19f837090bf 0x1cc3ac80530e52 0xdc24a6c093011a) (w 0x2344a68329064a 0x1e2a4a7c50f0126 0x3b406f49518352 0x103c056850f0b7a))) (q (q (w 0x17dc4a7884710be 0x16c403787590f4a 0x1abc38486f2929f 0x5400b84dc92a7) (w 0x186c37885ac92ab 0x116c4a789488de3 0x253e03780730966 0x255e35a86cb0cdd)) (q (w 0x97c3c789430eaa 0x1e443ca83ef0f0e 0x101a3aac449050e 0x1ca41b08369065a) (w 0x17dc2de85af0eb2 0x13ca203c75504c2 0x1e924acc4c70356 0x2524241894f080e))))) (q (q (q (q (w 0x1bc03984b308b2 0x12e4029804f0902 0x1202203c07300de 0x23524a4c053009e) (w 0x14ca4a7c61b0e26 0x15242c4495b89a6 0x257e37f86dc92bb 0x1bfc33549618e32)) (q (w 0x1e1a4b1c7190cd7 0x10f42e04965928a 0x142421e837492cf 0x10f42dd496986a2) (w 0x1e942fe896b8a1e 0x17f428185a292db 0x167a4b7c0930122 0x24c04885a30b9e))) (q (q (w 0x238e22088e292e3 0x179a296c52d0579 0x25b4203497385d2 0x30c14c44079292) (w 0xc1e18384bc92db 0x9da4bac0c301f1 0x136c4344977817e 0x1bc23684b690d3)) (q (w 0x1b124bcc40700e6 0x25f62e5897b9136 0x143c2e0497f897a 0x260e2ff85a09303) (w 0x172a4c2c8dd0bc1 0x22ac3c7498791ba 0x1c142e582bf058a 0xc1446a87130c36)))) (q (q (q (w 0x186e3d6807100de 0x1bc25b845b0f52 0x25e64bc848300e6 0x184630887070b8d) (w 0x16ea383c8d10d85 0x24447749898886 0x1e94287898891df 0x17ec3d24407880e)) (q (w 0x101e4bc84071317 0x25e6029804f08fd 0x25d6221829512e9 0x23425e816d0f0e) (w 0x2344ba498d811e 0xacc2344975811e 0x14824c7c3931076 0x62c2d846e38dc6))) (q (q (w 0x264e12f82b49323 0x24d24cac25f0b61 0x1e924cbc0170232 0x1b2c364499990c2) (w 0x17ca4cdc4c30d93 0x22ec25e498b9316 0x11ec22187a4933b 0x1b24cfc04f00a6)) (q (w 0x215413e462d8c5a 0x255c13f485584fe 0x334145894305d2 0x268e13185b09343) (w 0x17024a8c95109e5 0x17f44bc49a58a12 0x178443e86f4934f 0x156c3d0487d8b5a)))))) (q (q (q (q (q (w 0x16844b785490f3a 0x26a604980910ab2 0x16924a8c51112a1 0x1c4039897112ba) (w 0x25444aec0930122 0x178438c86ff0dba 0x26a445b879d098e 0x12242ef89a7133e)) (q (w 0x17624a8c9790f32 0x16ec2f7858b110e 0x269c4a887ad0be6 0x221e4bc899f080e) (w 0x156c2d085490f41 0x254604980910ab2 0xd5a443c8870f49 0x1cc1ba83770676))) (q (q (w 0x25c6049808d0eb2 0x17ba359c6df0d65 0x267e2fc89798ae6 0x178a4d3c2610b61) (w 0x15f42f749a985ba 0x26b6055811a9357 0x262a4d7c06f009e 0x14c415e498b880e)) (q (w 0x5c05389349363 0x19c634286709367 0x20b24dac1270979 0x14c423449b7886e) (w 0x265c15e85b11373 0xc44333827e9377 0x1e3c1628255137b 0xc140b6828b1376)))) (q (q (q (w 0x1c4037807300a6 0x29c06487a90bbe 0x26ec3c749bf885e 0x14c4df82dd05de) (w 0x26ee21780a700e6 0x26cc234852b1331 0x29c4dd87ad0b62 0x25d43c380dd0152)) (q (w 0x1bc3ac807300a6 0x1e942038795085e 0x12024d9c8871292 0x1e5402780530872) (w 0x1e924d9c9b30f4a 0x1e944d985fd115e 0x190e37f86429367 0x1e543d2843d1365))) (q (q (w 0x143c43a893e9367 0x1bfc369493f9366 0x26ee2fe85ba8da7 0x17ec3d6848f1279) (w 0x1c54361898c927b 0x1eb4247893d0e26 0x26ec2dd85fb0902 0x24fc4d9804f00a6)) (q (w 0x1bfc35347138a12 0x101c2be89988d4f 0xacc433493d8e26 0x134c1c98469135e) (w 0x1eb4247861a927f 0x24fc41f89af127a 0x1ca43ac87a90b62 0x134c44389b3080e))))) (q (q (q (q (w 0x1d64352461b8e26 0x24943aa46a58e52 0x173c4c585bb0b7a 0x11a44d7898f055e) (w 0x101c2d886a50726 0x1c4c26989b3083a 0x221c30d846d0a12 0x107428789708c37)) (q (w 0x110c4a4861b1366 0x143c4dd47139292 0x143c4ae47558e26 0x186e38985fd0c36) (w 0x186c36c84f10ea9 0x186e38989b30bfa 0x245a389c5f70bdd 0xb420c40e581ca))) (q (q (w 0x254c20f47558052 0x4dc459483f8b5a 0x110c40148878052 0x24f61918396924b) (w 0x250a314c7010c51 0x2022483c90712a6 0x10d249fc4c70992 0x1dec040494982ba)) (q (w 0x257621c841492a7 0x25c6014802d082d 0x262e2bd82f90be1 0x24da45cc03b1171) (w 0x1bcc2d649378a22 0x95416f827c8de7 0x25aa4c7c289131b 0xb143ee49998bf6)))) (q (q (q (w 0x26ce2fd85ba8fbb 0x26ee23b847500c1 0x172a458c8b10db9 0x26d638586c7136a) (w 0xbfe180807b05fd 0x87c097860700c1 0x11b42ed846308c2 0x95417782a28603)) (q (w 0x1bfc36e84f2937f 0x1a2638086888dbb 0xaf415a812f1079 0x270626384f2907b) (w 0x17d24e1c3f70fcd 0xd2c21649c5894a 0x27260f982b4938f 0x15461f3855100d9))) (q (q (w 0x170a4e5c55b0bc1 0x17d24e6c515087a 0x83c15a49cf8afa 0x274e46e85c893a3) (w 0x1eca4eac87f1285 0x112407b49d7819a 0x11242e140f78086 0x16ac4a145c38a2a)) (q (w 0x276e0f882b493b3 0xad2343c6fd0d0d 0x181400348cf919e 0xbdc24a85e48c0b) (w 0x8b4115827c85ef 0x277e10981f693bb 0xad2314c62900d9 0x153403049e183d6)))))))) (q (q (q (q (q (q (q (w 0x56c15b49e38a96 0x1b9638486e493cb 0x3e24f3c4990fcd 0x1bbc37449e98086) (w 0x65c0cd81f68dd3 0x23fe01688fe93d7 0x67249ec3ab1279 0xb419f419d8056)) (q (w 0x6de01d81b6867f 0x3820b7c08f02dd 0xec0da40e18072 0x37e01c80de836b) (w 0x218a06ec03901b9 0x23c0b94863807a 0x11601b804482e7 0x9420b8c08f02e1))) (q (q (w 0xa406342518122 0xd5e01e8356818f 0x23ca054c0390151 0x17e436c402d805a) (w 0x2d601080b48db3 0x1021f3c08b07cd 0x9419c401f803e 0xce601a83488083)) (q (w 0x6521a3c035068d 0x8405b41958046 0x92e044824a816f 0x34a1a4c4d310cd) (w 0x135c0d940d38062 0x219e12f88a48367 0x170a07bc29701ed 0x2ac49045c3852e)))) (q (q (q (w 0x20ae019882a8157 0x1a452c01311e9 0x182c00346098c12 0x1e30680068c17) (w 0x132306c6250099 0x189c02646238c46 0x1896317806c809b 0x532036c63100d9)) (q (w 0x19440be414d8c9e 0x5f6329817c8c4f 0x16b2105c65f0415 0x1bd42d6462f8dee) (w 0x193e37c85ac8c63 0x5f22d6c6fb0b59 0x1bbc105417d8dde 0x194636586b48417))) (q (q (w 0x1912329c6cb0d7d 0x1a1433c46458d0a 0x19e638a86b88cbf 0x19d20a6c7150299) (w 0x1c2435d46758e12 0x1ad638486f28d0b 0x18c2313c6ff0c4d 0x1c0432c46318dfe)) (q (w 0x196e381865a8cb3 0x18da349c7030d25 0x1bf431e46378dfa 0x182637e86088c7b) (w 0x182a34fc6eb0d3d 0x1bac306460b8dd6 0x189637586248c1b 0x18ea036c6c100d9))))) (q (q (q (q (w 0x19ec003463b8cf6 0x13633d804c800f 0x6a01cc0390035 0x1c8400d407980f2) (w 0xde01b801a8cf7 0x6a01dc03b0035 0x1d400d403d807a 0x1de03b801a80eb)) (q (w 0x6a35cc7570035 0x1dbc00d46bb8eb2 0x1b063b2801a8d7f 0x6a365c7610035) (w 0x1d7400d46eb8ee6 0x1bce3bb801a8ddf 0x6a37ac7830035 0x1dfc00d46f78ef6))) (q (q (w 0x1bee3b3801a8df3 0x20200dc76b0035 0x44040400f801e 0x4e00980808023) (w 0x7a040c7230101 0x11200fc085005e 0x7433d402f804e 0xde0138036803b)) (q (w 0x1aea022c7270d71 0x1ca4040467b8e52 0x1ae639f86be8103 0x1b2a35dc7330d81) (w 0x1d0c37546bf8e5e 0x1b2e39686ee8d83 0x1bd2375c7470de5 0x1d2c37b46ef8ea6)))) (q (q (q (w 0x1bd63a786f88de7 0x6a37bc7370df5 0x1354452401b8e76 0x1bee0c9886c8df3) (w 0x6a413e8667061d 0x1bf612a82df0512 0x1bfe29982130a75 0x2692380c3930659)) (q (w 0x86c0ce47038886 0x2fc384c27504e6 0x11bc37f80608e2b 0xec280472188b2) (w 0xa413c4723807a 0x17408d47278056 0x5413187148e5f 0x3ce06180f28e2b))) (q (q (w 0x1c8239fc20d0a69 0x1eda203c40708d6 0x46c2334721819a 0xa2414587ae8e8f) (w 0xa040be866c8e9f 0x13240d0819103b6 0x135427c417d84aa 0x1d660af80e08eaf)) (q (w 0x14ca3aec4d90b61 0x12e23b0c58d0b22 0x12c23b2c07900ea 0x269a258c4b500fa) (w 0xa413a44b589b6 0x1ec25c47678056 0x1dbe17785e48ed7 0x13923b9c4c909c9)))))) (q (q (q (q (q (w 0x1dee49f87778a7e 0x46a3bfc7731029 0x14fc40a478382b6 0x24723bfc77f114b) (w 0xf741ab48f3899e 0x24760af80de91eb 0x248601e80390861 0x7d24d3c50509f1)) (q (w 0xf644f6c53b0dfe 0x278c29949ef80fe 0x7cc4f1853493e3 0x27d6066842493e7) (w 0xd8e1b183690b3d 0xc3a41ec1f31079 0xdd24fbc2df058a 0x14da4fcc3d507ba))) (q (q (w 0x95413e49fb83ca 0x1ff4242880693fb 0x122424787f293ff 0xfdc21049ff93fe) (w 0x280e19b84029403 0xf1c19c80070d1d 0x1ad438b4007806a 0x1a3e31e862c8673)) (q (w 0x1ae2105c5430415 0x1e64009800f0022 0x22c04384c08f33 0x281e0818838940b) (w 0xb0412481d70415 0x95419c420b8326 0x282e28185bc9413 0x18aa506c60b0c71)))) (q (q (q (w 0x21f2179c2f305e2 0x9fa43ec4cf0ab6 0x18dc3254a0f85de 0x954144827c9423) (w 0x285630c871e9427 0x19dc35e89010541 0xff408088289203 0x6a44794a1787fe)) (q (w 0x286e1f284ba9433 0x28760d381a31051 0x1e6e3cd87710c55 0x21aa50fc4390b75) (w 0x1802510c4830192 0x1c7a511c3f307ea 0x15ac27c4a258cbe 0x28a62218414944f))) (q (q (w 0x28c3c14a2b88da 0x4dc030860708ce 0x87c3aa83011456 0xc0623685db0bae) (w 0x1762303c3d91279 0xcbc2764a2b8a9e 0x4c007803a945b 0x28c60b584bc945f)) (q (w 0x1eba519c3ef0c61 0xfbc2104a35819a 0x136c0f48534946f 0xfcc26886309473) (w 0x28ee21e837689a3 0x22da51ec4c90fed 0x1a3c0694a3f887a 0xa8a347c27f13ba))))) (q (q (q (q (w 0x100a4eec68f013a 0x102a198c3f30662 0x2906314861f066e 0x8ae112822b0379) (w 0x1ff2521c4c91021 0x3244494a4587de 0x1c5c13f85e51127 0x6140fa4a478cd2)) (q (w 0x1824198861e9493 0x1812198c6290c5a 0x28da525c3f307ea 0x13342654a4d891e) (w 0x133628288be8997 0x22fe25088d31195 0x1082250c4a11151 0x202a1fdc3fb013a))) (q (q (w 0x4437948a98ab6 0x293e00886be91a7 0x2760a3809d020d 0x24b20a3c13501f1) (w 0x226c4504a51858a 0x29561718a5094a7 0x1bea507c255141d 0xde42994a578a8e)) (q (w 0x296e0ad846694b3 0x23a252ec15b0159 0x3fc22948e9833e 0x298626d85b094bf) (w 0x1b0a52dca5b08c1 0x10f44164a638cf2 0x299622489a4905b 0x107a533c3ef083d)))) (q (q (q (w 0x18645284a6987f2 0x226c3344a6b8e22 0x29be236841494db 0x209a538c4370825) (w 0x29ce3108169048e 0xc5253ac1a913f9 0x28da53bc28f02da 0x39635886a701ca)) (q (w 0x295253cc2c70b95 0x1343504a7b851e 0xd4018842294fb 0x2a061f787c494ff) (w 0x1c42541c6170c9d 0x19e42284a858cbe 0x191435b4a878e0a 0x5dc0ff81de8c8b))) (q (q (w 0x7fe1f8845282ef 0x232a35bc56b09f5 0x4c01c449d893a 0xcf45384a898022) (w 0x27b62d789ec9517 0x2a3626a84d70dd5 0x10b2547c15701b9 0x134c5134a918872)) (q (w 0xaec11c89de944f 0x5e40ee49df9156 0x84415e4227844e 0x4c415d4a93856e) (w 0x2a5e35a8668952b 0x9fa1abc32106ad 0x21ba54cc2df152e 0x17642eb82d705b2))))))) (q (q (q (q (q (q (w 0xb5c16c806090df 0xd0c1a288289537 0x2a7e2878376953b 0x1ace21186b309e9) (w 0x9ca550c2bf04ed 0xb242e64aa38186 0x186c42145cd8a8e 0x3ba552c7270bb6)) (q (w 0x90417e815d02a6 0x1b52389c7130be6 0x5540b746d5852a 0x11043ac80ef154f) (w 0xa401380090e26 0x26f2389c5f70b7e 0x26f60b6828b019a 0x244de843d0035))) (q (q (w 0x16fc129800d0016 0x1ccc16f82bf0bee 0xc0435c45bf8e4e 0x250c51b83f70dee) (w 0x33413f866f0ca2 0x1ca4006800b0012 0x1ca612f86ba8603 0x24338827f05be)) (q (w 0xa2c129800d0016 0x1c4c2df86ca937b 0x34005800904d2 0x176c12f826980aa) (w 0xf6423345bf8bee 0x3bc0b284bc8e27 0x1ac43648a370192 0xa5446a87190e3a)))) (q (q (q (w 0x26843968029004e 0x1cdc1f7848f04a6 0x16fc3a9873b0eaa 0x16fe3788704804f) (w 0x24394c8a10e51 0x1ca23aac00d0016 0x2406689bd0e22 0x20e2394c00d0016)) (q (w 0x1c9a4dec337066a 0x15412f829505b6 0x1cec394872d00ae 0x2c00680270dea) (w 0x14542e040278012 0x2040ac84688e53 0x17cc2bd8579072e 0x3402c886111b2))) (q (q (w 0x1c3c36489448103 0x2062fd80809553 0x1204555c44312e1 0x9c02a80590b8a) (w 0x1d4c04086b8955b 0x24241848f090a 0x11ea557c00d0016 0x1640408aab9556)) (q (w 0x1fc17e408180aa 0xc02559c1611563 0x1b5455286cb050e 0x58455984b304d2) (w 0x2abc129805705ba 0x2ab437a80810bee 0x9c004800b001a 0xb7c1804ab38e76))))) (q (q (q (q (w 0x1b5455286cb050e 0x34005800904d2 0x1ccc2fb825300ae 0x17c41f08aaf0966) (w 0x1bd404085f71566 0x240058027155a 0x2aaa134c73b001a 0x15402c82690956)) (q (w 0x17c202cc0270102 0x97c02c40818afa 0x9a612989a080b3 0x2c00486d50d96) (w 0x1cdc1f78aaf001a 0xfdc13443018bfa 0x25c422386b90d96 0x2abc013830108da))) (q (q (w 0x2c0068aad0dea 0x1cec02c87530012 0x1662a48532804f 0x3e407a815102dd) (w 0xc0614a872c84d3 0x1d4c523889b0ea9 0x94c2fe85fb0dea 0x340058009050e)) (q (w 0x16ec12f873305be 0x16d44b5472d804e 0x6d22dac0270e5a 0x1cb627c84fd0aee) (w 0x16d6013843d0b69 0x652399c0c910e5 0x9a0caca230caa 0x17f416d402792d6)))) (q (q (q (w 0x1c9c013805700aa 0xae2013c25f0b6a 0x100a02ac16102b6 0x15e44886b509be) (w 0x171a2dac56b0999 0x239a02bc89b00ae 0xba413e4655911a 0x1cde0f885348e4f)) (q (w 0x2c00680270de5 0xb142e440278012 0x1d560b484bc8e77 0x245a473c43f085d) (w 0x49448b49718252 0x24ea4b8c9710622 0x49c1874aa58746 0x12ac2f94127862a))) (q (q (w 0x2ab606884209557 0xe02557c94b056d 0x15142e3431d863a 0x2ad62b086289567) (w 0x182255bc4851285 0x5440704ab9866a 0x54624185ee81c3 0x2aee0f882f90579)) (q (w 0x13fa55ec2410609 0x1c6446b4abf8362 0x2b0e1f884049583 0xa5415f892d0d95) (w 0x24b63a5827504ee 0x22da44cc8990cfd 0x21cc00d4ac58bfa 0x1b2c0d480cd0e86)))))) (q (q (q (q (q (w 0x9d414982950d7e 0x3400580090056 0x9fc06480270052 0x2c00486f304fa) (w 0x1a0449646bf801a 0x2401586bf0cd6 0x9c014800d0016 0x9c14387668d7f)) (q (w 0x17ca35fc6bf0e87 0x12f43b3c4830bf6 0x1d2c14a86cb02da 0x1d4c16e870f0d92) (w 0xa4015827505d2 0x3400586bf004e 0xb4437a894b0012 0x1afc16f86bb04ee))) (q (q (w 0x3400580090056 0x172a35fc0270052 0x9c014802b1542 0x12f416e876690e7) (w 0xafc365816d0622 0x1d2c13a8277052a 0x1c3c38886c90c32 0x9c014802b10e6)) (q (w 0x24006800b0e86 0x21ce16882768ecf 0x24b601380290056 0x1aec49687670de9) (w 0x2c00686bf04aa 0x5b418047678012 0x1c4430c83110e96 0x9d413b82bf0b96)))) (q (q (q (w 0xac3b3875305d2 0x1bd43a180270052 0x1afc12a86bb125a 0x26004800b001a) (w 0x28da005c8990621 0xf0c1f3400d819a 0xfd435a40278986 0x226c33f402984b2)) (q (w 0x17d42c685f28057 0x50c0a285e48603 0x160425485f48287 0xf0e1f08532828b) (w 0x15bc29946bb88c2 0x121421046bf8722 0x12642f2474387ee 0x1d4e176862a8e97))) (q (q (w 0xdc23b3c4990841 0x156c2f1492d87ca 0x1d9e1fb87669543 0x172a563c89b155d) (w 0x64c0de4ac98596 0x121420f4acb8492 0x17e42f84acd87ee 0x2b4606680e6959f)) (q (w 0x64c41cc1911071 0x69c11584f295a7 0x6f410286208457 0x20e20deca1d104e) (w 0x6f237dc86d0df6 0x131c56986fb0456 0x8ae24784ba837b 0x9cc13b82930339))))) (q (q (q (q (w 0x134c2be85009073 0x2b56098811c943b 0x248256bc12f0235 0xeac1ca4ad98872) (w 0x2b660048ad895b7 0xae256ec44501e1 0x147a56fc13b0262 0x244204ae18ab2)) (q (w 0x153e004854e9083 0x210a030c00900c1 0x2445948438012 0x23f600488fc9167) (w 0x26ea4f1c00913c5 0x2439149bb8012 0xf6004803c8e47 0xea490c0091241))) (q (q (w 0x2403c403b8012 0xe6004803880f3 0x101a03ac00900e9 0x244f844078012) (w 0x1d96004876493e3 0x20f203bc00900ed 0x244f9483d8012 0x28be0048a2e93e7)) (q (w 0x2a22515c0091455 0x2454d4a898012 0x26004886e9537 0x1f5a437c31b14d1) (w 0x1ee2534c7f514ea 0x9f413f81a9019a 0x3c3654ae394d2 0x1b2e3c380110026)))) (q (q (q (w 0x1822389c71308c5 0x13b2572c02904ae 0x6d2012c0250046 0x13e428084ed8a0e) (w 0x1c8c12f89ed064e 0x27b613184d304c2 0x26dc441815f01b9 0x175c16a88b295cf)) (q (w 0x96c35a4ae98bb6 0x193430484cb020a 0x8b4312862d104e 0xf2c0a480990242) (w 0x1a1422881ff0bca 0xee409d80608997 0x7fc329871c8c4b 0xa4c14a802e95d7))) (q (q (w 0x142e285888e95db 0xb3e16682cf00c1 0x14e2577c25f04e2 0xb444c94af183e6) (w 0x2bd6193853295e7 0xd5e1ba835706ed 0x130257bc0c30829 0x2be6413814307ce)) (q (w 0xce61fb83390e95 0x1e523a5c8b50d5d 0x119a278c99909e2 0xc9419f4afb8232) (w 0x14c2008a9f15fb 0x167a57fc093011a 0x19ec26d85570b12 0x1c40288073017e))))))))) (q (q (q (q (q (q (q (q (w 0x17f420a80930122 0xc9428788af0bf6 0x186c57f87910826 0x2fc42f467b80a6) (w 0x2bfc3c884150cf6 0xca41b8467b8c36 0x25bc486485f929a 0x24c048805100a6)) (q (w 0x223430185e0915f 0x1eb42ac84e70d9e 0x21d445783970b72 0x135428187a10106) (w 0x1314039805309a6 0x217a2dcc67b0c36 0x14c57e843d0a1e 0x16e433d8093011a))) (q (q (w 0x10622dcc67b0886 0x1a6c1f34603817e 0x217e53e83e68cf7 0x14fc2734125824a) (w 0x16e62dc87a490eb 0x12f2457c1190575 0xe4c230416782ce 0x2536174884a921b)) (q (w 0xc3a352c6a50b61 0x97c4d74a7d8592 0x26be2dc84630b62 0x1286468888d0941) (w 0x14ca17ac2f50bc5 0x11442e383790a7a 0x2c0622188ac95ff 0x5b445386c30981)))) (q (q (q (w 0x2b02582c2e91607 0x10f44474b078d62 0x11044564b098a2a 0x223c22089649617) (w 0x103c07744418a22 0x3244478293144e 0x107c21087870682 0x23c04683ef1286)) (q (w 0x212a047c6b10a22 0x25d43c3828b13b2 0x1e6430d89ae81df 0x1bc03984830912) (w 0x23c3c8440f80e2 0x6dc220879501de 0xa4c0e781cd032e 0x19ac35886c9081e))) (q (q (w 0x23403887190e3a 0x23e28882e90122 0x178a077c5490bad 0x23e3d282e9011e) (w 0x732207c48911a9 0x24404681cf02fe 0x110646f840e8843 0x10840db89ed0b61)) (q (w 0x17f42ab8293039a 0x1e9428885a30b3e 0x144029808f0ab2 0x24c048808d00e2) (w 0x16e4352408d8b72 0x1e0c15985b0811f 0xe4c230853b08ce 0x186c2dc804f002e))))) (q (q (q (q (w 0x6a436e404f811e 0x178c3ce8719098e 0x1e62047c5590ad6 0x1c40398441009e) (w 0x14f4174808f00de 0x18a2027c08d0f16 0x13c3d24421848e 0x1ea402880530aae)) (q (w 0x14cc1c986a4809f 0x13c17485b9011e 0x11043cc808d0f16 0x1bc03880730f52) (w 0x1e7428185fe80a3 0x15642ad859f0b42 0x14e2ef80930122 0xb140e889930f1d))) (q (q (w 0x1b942e48521057e 0x14c2f187171136 0xc1402887a10992 0xba403885df00de) (w 0x17fa028c04f0f52 0x23c2cf85a10a1e 0x13c028853f0f42 0x177c04980910f52)) (q (w 0x13e046878b05d2 0x13c3d2855912dd 0x14e2fe895080a3 0x1e9402980510f39) (w 0x132430a4051809e 0x169404187a10a7a 0x140c2fe8ac50ad6 0xba4049809112de)))) (q (q (q (w 0x28da027c051009e 0x13ca029c7190d62 0xba426381a91162 0x1e7402787a480df) (w 0x2343c5805100de 0x14617685e4809f 0x130a038c2030495 0x82418b4073874a)) (q (w 0xbb44614083840a 0x23e4c385e2811b 0x211a101c57311d5 0xa4c4e6420584be) (w 0x168c2b688ee85db 0x13c3d680930122 0x1eb43d285fb0a1e 0x143c4d94091809e))) (q (q (w 0x1eb436c84f10127 0x13e04887a5009e 0xa4422280c313d1 0x13c616f89228123) (w 0x14d22dcc0c304ed 0x111420a45c983e6 0x186e16885dc8c2b 0x6d2352c1810339)) (q (w 0xa4413a46d9830e 0x224449d46dd8186 0x1e2e0b489108f0f 0x107a3c7c2ef13f9) (w 0x445174791891a 0x1e7602788b88f2b 0x3c00980110e45 0x4c3604723809e)))))) (q (q (q (q (q (w 0x1b060278011001e 0x2a3a3d0c4d31519 0x8dc52447a5814e 0x1eb626d8af08f53) (w 0x27ba309c4cf0c25 0xc7c003484787c2 0x1e6e3a0879a800f 0x2b4a447c0351539)) (q (w 0x16a457248b98046 0x11e402e847c8b53 0x13c096806088f3 0x1dee28b877a88fb) (w 0x1e52475c28b1299 0x23be11f8795809e 0x218a488c0430399 0x8cc0e6492382ba))) (q (q (w 0xdd41d8833e839b 0x3c37a494d86e6 0x254602780110026 0x25963e885c30f7d) (w 0x25be25685810bdd 0xd141a1867110a9 0x25d61f7883f0b5a 0x118409883b50901)) (q (w 0x2a224c9c8ff08d2 0x29424d7c04f001e 0x17ba4e6c28b05be 0x248e02785f31246) (w 0x12024f6c0a70235 0x4c408d49ef80b6 0xbf2517c46908c2 0x16fc2e34a4982ba)))) (q (q (q (w 0xe5a546c3ef1513 0x9545444a8f875a 0x1dde2648776953b 0x114411683cb0ad1) (w 0x223433c85e50bc2 0x15a62ad806e8797 0x1dba569c89b0e75 0x2bc639d8ae591ba)) (q (w 0x17a24c2c9851049 0x2612586c6b50e2e 0x6bc0e54b0f8ab2 0x20bc46e873a9623) (w 0x2c4e0e8852091bb 0x171c58ac94f0e09 0x2c6606a8074962f 0x4a41a2854710bd))) (q (q (w 0x171c2e5822b066e 0x1b2449d8917083e 0x1c7435386b11136 0x123c1f787190e2e) (w 0x2c760ae80ac9637 0x168206dc0db00e9 0x15e42f74b1f849a 0x2c8e02183709643)) (q (w 0x118a506ca0d0169 0xd3c2164b2582b2 0x2ca608882ba964f 0x27b2592c1611649) (w 0x161c2fa415782ae 0x641c781f693db 0xf5c19383949657 0x16bc0af8a5c965b))))) (q (q (q (q (w 0x11cc54d8a2a94bb 0x7d2597c04f08e2 0x14cc29b84db0472 0x179c4b089c09663) (w 0x2cd62d486229667 0x13f43ab823f0369 0x5844f2423f8b5e 0x2cde05080dc93cb)) (q (w 0x4c40ab4b39885e 0x11a444584611677 0x293a59fc3db167b 0x372527c04f0026) (w 0x3762168435087e 0x2d06027854f0a69 0x2d0e25d8a3110bd 0x86c5a2c13b05b5))) (q (q (w 0x2a8e5518275168f 0x2472167c04f059d 0xee420c4b498856 0x12ac4a94b4b876e) (w 0x234a4a9c04f0952 0x9da469c04f0026 0x2a6c2ec8b4d843a 0x132443a4b4f809e)) (q (w 0x188c07e862c90eb 0x2a8e0618aa281fb 0x105a09ac1350829 0x11ac0304b518876) (w 0x14da5a9c04f08de 0xf427f4b558a92 0x1e5400780130022 0xfd44154b57809e)))) (q (q (q (w 0x56456a4b5987e6 0x210256ac2bb056a 0x13c2a74841809e 0x18602780608a9f) (w 0xba431c04f10c5 0x13c421402f809e 0x22ce02788b29087 0x221a47ec04f11f9)) (q (w 0x13c4f14887809e 0x26ee02789ba93c7 0x3a009c04f0025 0x13c008400f809e) (w 0x27c602789f08023 0x27ca41ec04f1079 0x13c51549f3809e 0x2a6e0278a9a9457))) (q (q (w 0x2ba2004c04f0011 0x13c5774ae9809e 0x2bb60278aec95df 0x1852027c04f0c49) (w 0x15c400746158176 0x19d44df46258ade 0x1c9a5aec71716b7 0x2d7e14482570342)) (q (w 0x1324487853f0dc5 0x9c44b682768dc7 0x18ae1bd862a96c3 0xb5616a82d300c1) (w 0x2a6a0f7c1ef0021 0x176c2eb8b638aa6 0x175c23a8a9a96cb 0x110c0494b678bb2))))))) (q (q (q (q (q (q (w 0x23f45b18b668127 0x278616989e096d3 0x1184088838b00c1 0x16441104b6b88c6) (w 0xc1c4614b6d8b2e 0x9cc06088b296df 0x2dce168861b16e3 0x2ad22eac5d516e1)) (q (w 0x6340fa4ab58ac6 0xe20fac5370a66 0x29425b8c4d709aa 0x6a44cc2c51132) (w 0x2dd6009800f0022 0x168c2cd821904a1 0x3c00986ee8433 0x2de611985a096ef))) (q (q (w 0x2c9a5bdc3550a01 0x15ec5674b27886e 0x2a1654282a296fb 0x26ba5bfc5f916d1) (w 0x26dc44184af095a 0x2e0e11e81b49703 0x2d42503c0ff140d 0x66c13c4b518186)) (q (w 0xed44dd8a9b04f3 0x10ec5a880c3082a 0x2e1e21d8af6970b 0x2c425c4c5af04e9) (w 0xfc43f94b11832e 0x119a5c5c93b0806 0x21ca5c6c713127a 0x15542ec487384be)))) (q (q (q (w 0x445bb4b8f85ae 0x69c2af84f296ef 0x2e4e11e83049723 0x278c594c2cf1651) (w 0x2e5612f85350a96 0x16c25cbc3b90a65 0x23fc2304b9989ae 0x2e7624787f89737)) (q (w 0x1fea5cfc48f0fe9 0x9c25d0c81b091e 0x9444c14ba38526 0xf8403f861b1307) (w 0xec428988311736 0x6419f88ff00be 0x66457743b18a1e 0x144c030841512da))) (q (q (w 0x444418838506d2 0x22a4408496d8e26 0x2a84464877a9153 0x2064408880b102e) (w 0xcbc2ee82dd1193 0x25b423083910a0a 0x2e6e1d887130556 0x1eb44088777102d)) (q (w 0x1c6436985dd065e 0x206424182dd0bca 0xaac5cd83d912da 0xec628783b10e26) (w 0x46c18184a908c9 0x5419f88ff00ba 0xec403f807d0032 0x1f5c1f787d48eef))))) (q (q (q (q (w 0x13ce26784f292db 0x4b45cdc3690829 0x543898ba58236 0xec63bb83b100fa) (w 0x1d1a3bbc12d0235 0x5642324747802a 0x1743a3846582c2 0x1d1e00c833f11fe)) (q (w 0x2e9e12082390a69 0x23225d4c9611431 0x119a5d5c2dd0f5a 0x2eaa5d6c5dd0556) (w 0x58400882f90c36 0x23fc23085050a1e 0x1d1e3a383b1065e 0x2eae17c82fb0021))) (q (q (w 0x1d1c00a8ba51719 0x136c5d34ba580f6 0x29ea5d2cba5175f 0x2e940084bb1942a) (w 0x2e625d2c3b1164a 0x6641104bb384ca 0x8e419e8061176b 0x2e3415581110466)) (q (w 0xec43a38b250022 0x2c940088baf174a 0x17c16d43b18762 0x1dfc40d42db80ba) (w 0x1dfe21884b88e8f 0x168428785eb0bfd 0x2e96119824106ca 0x16c25d7c70d0e75)))) (q (q (q (w 0x28c3bb4bb7864a 0x23fc5d284608eef 0x2ee62f585d6974b 0x10c40ab812f0bb9) (w 0xda403f835b0972 0x119c5d284611772 0x17725d2c07b11fe 0x209440b4bb995ae)) (q (w 0x1c5c5ddc89b1022 0x2ef624188190bca 0x4c007872f067d 0x23fc418872f88ce) (w 0x2e9447f84650606 0x2e965db80768607 0xec42338119055e 0x234a5dbc30311fe))) (q (q (w 0x20c40078bbf8a1e 0x11825e0c8ff08ca 0x2f0447f82dd177a 0x1d925dbcbb70a1e) (w 0x2eb45db47659242 0x2e6a181c30311fe 0x2e340ac8bad8eee 0xa4413943038606)) (q (w 0x204c2ad880c976f 0x2ec65d8876e9783 0x2f0e49e832300f1 0x16c426e850312a5) (w 0x118417c88310026 0x2f145d28304978b 0x4645e182af164a 0xc0e18183b1171a)))))) (q (q (q (q (q (w 0x1f42534ca690f8d 0x2866409880d1432 0x10c24bbc26312ed 0x2e964ae84390142) (w 0x2f1600783d915f5 0x213c5e1cbc308c1 0x2f264b08aa0978f 0x2f2e12089fb1661)) (q (w 0x2cc2397c8ff0e5d 0x211c1f08afd00be 0x11945e5872f08c2 0xda442d472f91fe) (w 0x1cbc120882100ee 0x118a397c3b10606 0x1cbc17e4847975a 0x208403b472f964a))) (q (q (w 0xac4233485b8482 0x143c3794bad8a6e 0x216c5d683e10026 0x23fc2328afb08c2) (w 0x119639783030762 0x13a6274818f16d9 0x1dc5d6c079177d 0xc0c1d8890d109e)) (q (w 0x12e25dfcb250e5e 0x185420a8b3710ee 0xbe442d836906b6 0x1cbc18183b100fe) (w 0xc0e5df8465164a 0x2f141d8833b1759 0x2c943978bbf0606 0xb3c13b430388ca)))) (q (q (q (w 0x4c40ac811a8763 0x12a45bc801288cb 0x11a40b085eb0bda 0x11a230ac01708ca) (w 0xb400b872f88ca 0x2ef242dc30311fe 0xb7430a885b0a1e 0xc0c016836511fe)) (q (w 0x1fb449d87f88c2b 0x1b5e36b861710b7 0xbfc2f58a9b0bb1 0x5c232861508d2) (w 0xc0c1da88ff005a 0x185628280aa88cb 0x1ec49e84690236 0xc0c232846f00fe))) (q (q (w 0x56449e846888cb 0x119417e487780fa 0x2de44a9446590ee 0xd9428785ed0bd6) (w 0x55c234446588ca 0x119417f4b258866 0x2cde1208b7888cb 0x1f7c3e78a751015)) (q (w 0x22843ef4a758cd6 0xa1c53a870b102e 0x2e9c26d80770e2a 0x29d6289850505ba) (w 0x3c414c871500e9 0x29d417e8a4902a6 0x28e42b688610a26 0xcfc208846d16a6))))) (q (q (q (q (w 0xda41da856d1042 0x3c6181846506d6 0x54e4d184b500e9 0x3c417f436b8a56) (w 0x2f2c0b082fc81e3 0x119418180f108b2 0x119612085ee81e3 0x14ae3eb80cd0f61)) (q (w 0x292609c813b04ed 0x248613082631241 0x29d63f783ef0ff5 0x1cbe00b83930e5d) (w 0x26ba186c30d0fad 0xb41814b7982ba 0xec612f83b0975b 0x1bca5dfc4a50859))) (q (q (w 0x66415d8bcd8232 0x97c16783b1041e 0x2eb420880f116a6 0x21da5d6c303076a) (w 0x15e41f1487782c2 0xbe417d80130952 0x2ef616e8bbc979f 0x2e9c410856f0025)) (q (w 0x2f3c1928161177a 0x2eb4191832106ca 0x202a5dec99301e2 0x2f4640887cf0ad2) (w 0xc8c5e78bd39032 0x14141b28bad0642 0x14e25eac0f10a26 0x210c5ea8bd783d6)))) (q (q (q (w 0xc8c0788303177a 0x882078cbad064a 0xcec07843038336 0x2652078c50f175a) (w 0x20943ee4bad864a 0x2ebc3ef47dd8b96 0x213629f877b109a 0x15ec2f885970485)) (q (w 0x13740c680110312 0x211c03e893c8313 0x984379459788c2 0x12a40c485b11346) (w 0x211e28283010956 0x211a5d7c00f0235 0x11b4016484781e2 0x1f7c17788c8977b))) (q (q (w 0x2f5617187e09193 0xcbc28288c91031 0x156c4174847908e 0x23263f0880d1026) (w 0x206c3a388231049 0x38407a4747902a 0x260a070c0f90e2a 0x3d625c807f07c2)) (q (w 0x3e6230859711fd 0x29bc2cbc15b0eed 0x28544974715971a 0x17430a8782942b) (w 0x1c5419f88ff08ce 0x211c5de80f906d2 0x1ec2c4898281f3 0x1ddc13b461580fa)))))))) (q (q (q (q (q (q (q (w 0xb6c233819d0e2b 0x211e19f88ff00be 0x211c20a80bf0de5 0x144c1b485b109b6) (w 0x3c407c83010956 0x105405286f294df 0x1d8429a88ff0316 0x15b42f88a6f0b5e)) (q (w 0x2961b480f101f2 0xc020c5ca3900e9 0x84413b4a6f81e2 0x11642d78537041e) (w 0x2d4c2088a6f080e 0x3e4052856d005a 0x11842cb8466814b 0x18451c86f2880f))) (q (q (w 0x211a5ecc0c5017e 0x119c29989ad09b6 0x211e19f88ff00ba 0x2f6619e8bd90829) (w 0x211e07c8369108e 0x15c4312856f11a5 0x260a423c0f9108e 0x2f6403d833f00be)) (q (w 0x3e41b28369014a 0xdac52d4bd9908e 0x211e07c884717b2 0x42c08a818b00c1) (w 0x211e28988468317 0x85410b87250a69 0x1bca392c5a1041a 0x15c4312856f0022)))) (q (q (q (w 0x1c925ecc5ff0e4a 0x7a429c47258bfe 0x98c0564bdb89b6 0x1d408a846902be) (w 0x2f64392836b17b6 0xb42088b5306ca 0x29605280f9108e 0x45626d81ef0a69)) (q (w 0x1dfa0f7c56d159d 0x7d43c180a700fe 0x17c230846714b6 0x2ef419f88ff00ba) (w 0x7d419e8a9a83eb 0x7bc07785dd0b1a 0xda407880a5177a 0xa92052c0f906b6))) (q (q (w 0x3e6171876f144a 0x2e620f7c3db1279 0x7bc23041f584c2 0x6c4280436b8bea) (w 0x79429a47258b0e 0x8ec29c477f8b06 0xa64384423b8a66 0x28605080388f07)) (q (w 0x211e1f782551341 0x20fa4d0ca9b0bb9 0xb7c5344a2584aa 0x1dfc0304a698fae) (w 0x29be2558a6e8eff 0x2b3e3fa89430f71 0x1aea1e1c3910785 0x20bc18646bb8722))))) (q (q (q (q (w 0x291652287f0861b 0x1f6a5cecb9d1031 0xb7c3f14bbd85c6 0x29e053803897b3) (w 0x232650c89611191 0x22824b0c1a9131d 0x2b9445048f791ee 0x9c414a80c6931f)) (q (w 0x29b44504a1984ee 0x1dda5edc96115cb 0x2e3449e8bdd80fa 0x232440d4bdf880e) (w 0x29628780a49193 0x1daa5f0c4070829 0x15a43f5476b80fe 0x26525f1c7e90f8a))) (q (q (w 0x1eb44188a6f0312 0x29447f8afb0de6 0x3d4230418981e2 0x17c3d6861b0c2a) (w 0x3d657d833f0de6 0x205c30ac9270ef5 0x7b415a82bf1022 0x118452d84a30022)) (q (w 0x1bcc3d6818901ea 0x2bec12f832f0a26 0x186c1b280f111fe 0xb42878505014a) (w 0xad40f386f281eb 0x97c19e82cf00c2 0x3c420a80c5017e 0x6261b480a501ea)))) (q (q (q (w 0x16c40f381eb09b9 0xcf41678061056a 0x29407880c504be 0x62428480f5082a) (w 0x27441d8418986d2 0xed42088b53059e 0x3c412f80f50312 0x7cc15e40a5814a)) (q (w 0x62613385b081eb 0x118c1d5811100c1 0xfbc43e492788c2 0x1f2c2ad87cc93a3) (w 0x3d613280f494df 0x26c24e4c2651391 0x262a22fc5af08be 0x8ec00949b18bf6))) (q (q (w 0xad235dca5b0d76 0x2eb40524be5859e 0x21364268810975b 0x2eb41978505102e) (w 0x29419183250d76 0x16ce2d987b297cf 0x2f9c2338a5b1771 0x2941918017175a)) (q (w 0x1c5656b87149773 0x4a5dcc50f1771 0x2925f3c4a3094e 0x1a9c42d4be98676) (w 0x120c40c85e10e32 0x1d842ec485b8956 0x4c5f4885a97d7 0xf0c11d855917ce)))))) (q (q (q (q (q (w 0x2ee422c832f1042 0x2a4a11dc0a5064a 0xf0e22d8b5304be 0x141440b88ab1099) (w 0x8ec22d80f1065e 0xed45f484810276 0x15ec58f40f19772 0x12ac2fc83650026)) (q (w 0x3c442180a50952 0x15a43e740a59772 0x14142898bd281e3 0x296287823b014a) (w 0x8ee01e80390865 0x1f821b2c4cf09e9 0x83c5f2443385be 0x1f12410c3b104be))) (q (q (w 0xb8c5ec484d8352 0x2fa4052899290b7 0x2454d84e8963f 0xcbc49f81f90dae) (w 0x2faa004c33f0032 0x2bf4004883b0422 0xd6c1b48b251086 0x11cc5d6811b00f6)) (q (w 0x29458f8469002e 0x23fc5dc83b5067e 0x1414004c50f17d2 0x4c08b8468814b) (w 0xaec11c81f68237 0xeb416781f99156 0x17c4f7421188d2 0xd6e1c68078867f)))) (q (q (q (w 0x1cda1b4ca9316a5 0x3c469438d8ae2 0x4ec1d6848089d3 0x2a4c15b846916a6) (w 0x105a36bc119109e 0xd2c19647378142 0x464108884e91a7 0x2d4c20c421184be)) (q (w 0x237e46f85e293df 0x2c82457c267115d 0xd6c4184afd8952 0x2c7e5e2884e86b7) (w 0x2062592cb5308c5 0x3144f74bad85d2 0x10d41b0842e93df 0x2076222881c86c3))) (q (q (w 0x2ee619b854509c9 0x140d1834709e9 0x68e5648752800b 0x29f23a9c20f0d49) (w 0x210c5b542498492 0xd401984f494fb 0x28e441d801a978b 0x7ac0304bd383d6)) (q (w 0x69c2b389c097cb 0x209c5648620834f 0x130a4e0c493092a 0x1c025f3c08b010e) (w 0x4445f2470189b2 0x97c5f4c2b7056a 0x8bc29b4beb859e 0xf9a2d0c9830b42))))) (q (q (q (q (w 0x11c41dd49838d32 0x2fb62a4838b07da 0x4925f7c45d0575 0x101425e84bb03f6) (w 0x3c52741259086 0x7ac5f78536949f 0x123c5e94bef96a6 0x2fbc4278b6b14e2)) (q (w 0x2f4e24182cf04be 0x2fbe04380890629 0xfb419e846b0775 0x2e6a1ddc54b0716) (w 0x2e6e5a989ef018a 0x234e26c839311a5 0x2daa5dac1e91769 0x208c2e64bf196a6))) (q (q (w 0x1bb45dc482394ae 0x213c3794bf38a8a 0x47c03084811472 0x15642b388270c42) (w 0x2fd63d187790e92 0x257c44d81a71381 0x2fde41187190e2e 0x26a65f58bf51351)) (q (w 0x1f7a5fac66b12c1 0x2fcc5fb89a917b6 0x2e74249849511a6 0x131c3d187790e92) (w 0x205c41187ed014a 0x1eb45e649a98906 0x14dc0e882a4979b 0x23dc38285590ce6)))) (q (q (q (w 0x1f7c17182c51142 0x234c23480fb179a 0x120c4d4838b173a 0x1bca4d4c817014a) (w 0x5a425f4bf7915e 0x1ba25fc82707ce 0x188435084bf0aca 0x1b240d38ac9009a)) (q (w 0x1c5c38e895f1136 0x1d2416e85e50e32 0x16825fcc7a30ef2 0x45c56345a18bfe) (w 0x15c42f084e90e2e 0xfb42d085590ade 0x2fe45f5805f0716 0x208c263825f17e6))) (q (q (w 0x1f7a2d0c7cf102e 0x1f3c4d485a1131e 0xa922d0c7ed102e 0x19cc07d800503be) (w 0x1c2c382846312be 0x47c53c82c70902 0x1a3432d85170c42 0x69a163c8270c5a)) (q (w 0x131c16385671162 0x16862d0880a858f 0xeec5e9855900dd 0x29e64a287bc9353) (w 0x179438e86c9103a 0xeec5f582dd1352 0x2fc25a823a9353 0x2e7421b88d3082e))))))) (q (q (q (q (q (q (w 0x26a43ef8bb10906 0x1f3c2d0881d0f7a 0x8ee40b80a51016 0x1b5a0d1c2eb0345) (w 0x99441e45a184ce 0x8ec5e8483d89b6 0xaec08b8abc8477 0x1bcc4e482651472)) (q (w 0x29f416981eb115e 0x231434683469353 0x1ad436f862d07e6 0x954334866d0ace) (w 0x131c0d4896100de 0x1e8c3bc89a90fbe 0x1254249848f0f9e 0x120c5ce80a511a6))) (q (q (w 0x11b4538468d8fda 0x1a360528b9d0d1a 0x7ac51c883b17ed 0x26842ec88430b1a) (w 0x8ec0528bed1536 0x1dbc5fa87188b1b 0x1f3c2c687df1353 0x8ee405823b0d1a)) (q (w 0x202c11d80f11021 0x8ee34d84be81e3 0x18844af81a7104d 0x171c5f988230e16) (w 0x2c943f68493092a 0x1e8c3bc87490906 0x44408f853d098e 0x69c4658af88b1b)))) (q (q (q (w 0x257c44686c90d36 0x1c2c382870f0c42 0x1fb42e38bf31046 0x131c3d187790e92) (w 0x205c2c6811f0a7a 0x278c5cd880b0f9e 0x16365e880f10a9a 0x2fcc41182f3058d)) (q (w 0x1fb42478493092a 0x131c3d187790e92 0x2e6c24187df102e 0x152c578811f0f9e) (w 0x14f4405854d13c6 0x16343ef881701e2 0x2a6c2ed42c797a2 0xb1c2aa85531086))) (q (q (w 0xc0a078c0f10b22 0xb1e166824f03d6 0xbce12f8b2900c1 0x46a181c11108d1) (w 0x13641c986bf071a 0x1b5c58e800e8b1b 0x4e4030468d84ce 0x1eb2465c38b0daf)) (q (w 0x22843ed47ad8716 0x13641c986fe9393 0x442b881148dff 0x11a2563c4db0d7e) (w 0x15341634af1979a 0x2be614887bc858f 0x1ce039816d0169 0x62258ec2271215))))) (q (q (q (q (w 0x144c078418992aa 0x278c2b889fa81e3 0x4bc5c6841892ab 0x3bc2eb88b3110e) (w 0xad2097c46d11fa 0x19c4141488783c6 0x8e415b48fd8dc2 0x3c607888189653)) (q (w 0x2db25cdc38b059d 0x120f3c1e70332 0x180434d84bf0922 0x187c31081bd0d12) (w 0x16442ee4005898e 0x152c3d641bd8bb6 0x1a261a088c4897f 0x1efa3d6c44515ed))) (q (q (w 0x248257bc7b11142 0x66c0304921938e 0x2cbe59780ee938f 0x2db611b8185036d) (w 0x2f3623882d50bb1 0x153c23988410bb5 0x2f4e06b803897a3 0x2eac009800f0ded)) (q (w 0x17e45974bed85f6 0x2fd614c8272965f 0x1f5a5a1ca051685 0x17ba5fbc7fb1142) (w 0x16c4f74bf9894a 0x117e22f830093df 0x26e608c89b9115d 0x1aee26c83930d75)))) (q (q (q (w 0x1da5fdc7770831 0x1eea5fec2f9107a 0x162c4954bff920a 0x4c49a458b8bde) (w 0x2e3c4214935975e 0x2d8c0de458b8b16 0x15ec5bc41bd9256 0x2fe41b08afd0602)) (q (w 0x2ffe5ff87f696f3 0x3006427833f0421 0x26bc1a780dd002a 0x21444e2836105f2) (w 0xda622d83689807 0x1fea22dc4a516f1 0xd0c59a4b79904a 0x1f7c5298816966b))) (q (q (w 0x144c4b087ce980b 0x301433487df1016 0x301e57e84e8980b 0x1afa604c57b0be1) (w 0x17e42c546bf93c6 0x1164077458b81e2 0x6f2605c23916aa 0x1a8c1a281c9024a)) (q (w 0x1bc441f86c70d9e 0x17b460588110c62 0x9542c5848312a6 0x202c26387a30e92) (w 0x4bc3f683ef0fbe 0x30142fc845b0ff2 0x2df44a9412581e2 0x3c460281250602)))))) (q (q (q (q (q (w 0xe442c68af0824b 0xa1c0c78aee837b 0x1b4c335885510ea 0x2094544870b07f2) (w 0x1e8c3bc874908d6 0x1820e4c53f098e 0x444155838503ce 0x213c231846106b6)) (q (w 0x20441de82dd0392 0xbec2748591037a 0xca45e741c985f2 0xb340f343298656) (w 0x1841c2846083cf 0xca426e81e716a6 0x72412989ef0b62 0x202c0de8b270ff2))) (q (q (w 0xbe417d84e9102e 0x2940788595024a 0x25c43fc41c98b22 0x9f404f8c03000a) (w 0xa240d48b910506 0x1dec3e78193066a 0x18642898bb910ea 0x195c335895f0d92)) (q (w 0x1c3c38886d30d4e 0x6f440888250e16 0x1d242c881c90fda 0x202c26387a30ef2) (w 0x15e41de82dd102e 0x49417c82fb09d2 0x24143de400581e2 0x9c405780c3050e)))) (q (q (q (w 0x190c43a818f04ee 0x2094166870b0da6 0x2bf20c9c7f916a6 0xbe417d84e9000a) (w 0x2412002c0f1024a 0x144c3de874f015e 0x4940c9881d0832 0xc020c9c811102e)) (q (w 0x14da002c0f1000a 0x15ec17c838d08be 0x16444c541bd83e2 0x6443e741bd837a) (w 0x1b4c289888f10ea 0x2a24385809f0282 0x209451b841f097a 0x1e8c3a487ed07de))) (q (q (w 0x1abc29f87f9098e 0xb3c44341418d8a 0x64c00483b70aae 0x97c48186410282) (w 0x1fe424188171016 0x204417c8223094a 0x4940028953037a 0xbec603400581e2)) (q (w 0x262fc85f305f2 0x254c0a0c2f916f9 0x49400280098012 0x2fec231400581e2) (w 0x1fa442685b281e3 0x1f5442689fc824b 0x6f61d684688327 0x4ae0a7812b175d))))) (q (q (q (q (w 0x53e17d85a100e9 0x11820e4c9611015 0xe2c5cb41e78772 0xca61ef8b3e8603) (w 0x1eea195c07d1561 0x25843e6435b82da 0x28cc3fc43859012 0x1cec16f8a84871b)) (q (w 0x11a21fcc255058a 0x1fc222dc4611676 0x1fda22fc7eb0ab6 0x1f1a2abc7fd0ab6) (w 0x5fc01d458b9502 0x16364b1828282ff 0x30c14a844701c1 0x16ce2478bb081c3))) (q (q (w 0x29ec2f6c66712c1 0x2282367c7c70f6a 0x2e7c4c747cd8e16 0x21362878004907f) (w 0x176a42ac0fb16b5 0x210c5b2490596c6 0x100a4f7c5fd171e 0x16cc3d94a339506)) (q (w 0x1fbc3f887c50fca 0x1f16247898e8b67 0x9542df46cf8d9e 0x291445084c70b7f) (w 0x25d2367c6cf14f7 0x131c5ea82550512 0x206c3e887fb1742 0x1b3c3a6877d0f4e)))) (q (q (q (w 0x2c6c46b45b38b66 0x2a063f187e10d9f 0x1f6c406883f101d 0x1e3454087d6907f) (w 0x1f143f24a858e62 0x2bc63f787f11563 0x1ed430c828b14a1 0x263c450848f0e22)) (q (w 0x211c3df4b3b85c6 0x2cec3fd8ba1108f 0x29ee53d881a9677 0x29ec57885c31675) (w 0x2a043ea4b3f907e 0x2a06398878d0fae 0x20fc53d84491675 0xa542d94b5b95e2))) (q (q (w 0x20fc540883f167e 0x27222d9c5bd12d6 0x203c5de87b914d6 0x16ca535c7db101a) (w 0x2bc43ea45b3909a 0x2bc658d88d49503 0x2cfe5408b5b1509 0x2cfc14a884d0b81)) (q (w 0x2a0459d8a7a967f 0x2cfc542ca81150a 0x16ac42982729677 0x10f459d485384a6) (w 0x19ac43a8384967f 0x23243ee870b0da6 0x63c35281830a6a 0x120409c8a491072)))))))))) (q (q (q (q (q (w 0x2a7c2c9858f0766 0x2bb4490834b005a 0xcfc2d98b450526 0x213459f85c1085a) (w 0x23f446245b39676 0xa4c3e182e90352 0xd042d987e3050e 0x10bc21685c10192)) (q (w 0x16ce59d884d167e 0x1704143829514d5 0xa5c2e046a5887a 0x2134352883e9193) (w 0x4b406345b38b66 0x1a741f340c78146 0x17042248a848d4b 0x21344b348fd909a))) (q (q (w 0x1fd247ec8fd12cf 0x1c1444688c312ce 0x20344078bbd1392 0xa5454248fd91fa) (w 0x10ba4b3c8fd107e 0xa54231843d0f4a 0x16ce4b388fd0b66 0x1bc412a89290f85)) (q (w 0x257c534819307de 0x1f7438587050cd6 0xfbc54e4193927e 0x1fa440487f50a7e) (w 0x64e49f81930fb6 0x23f612a8a9712c1 0x156446c82930325 0x10f42de828705ba)))) (q (q (q (w 0x17cc430884d1366 0x25920c9c5b30bf6 0x16b4338884b12c2 0x1fbc3fd83ef04aa) (w 0x24fc0c987e1101a 0x16f414382dd11b2 0x17cc42689b3087a 0x27320c9c5b30bf6)) (q (w 0xdb22d9c7110c32 0x1b424b2c34107ca 0x1702368c2550516 0x199c3684967852a) (w 0xa2c3f287b314a2 0x17d24e4c2df0f66 0x1f143e04a858656 0x133c1c24b3b8f6a))) (q (q (w 0x294259fc66b0c62 0x1f045ec87d30bda 0x22840158a54968b 0x275e4eb87e48057) (w 0x64a52ac647020d 0x1a9c429419393de 0xa5446d4b5b8e32 0x92e125831291b7)) (q (w 0x13ca5b1c48f1395 0x179a279c55f035a 0x1d525cbc2eb0ace 0x22418b4baf8922) (w 0x87c0274317810e 0xc8e1918ada809f 0x2caa18ec39f0639 0xa6c42d439f80fe))))) (q (q (q (q (w 0x27ce26d89f290b7 0x2ff2397c72f1219 0x16c4aa4adb8b06 0x2cae2528b3c92ab) (w 0x2e4211fc019047d 0x10445ef4b3d899e 0x208602f88209723 0x2d3a4efc25f13bd)) (q (w 0x97c5b94b4f80be 0x7e612f81f896e7 0x22fa011c0230329 0x4643464195868a) (w 0x9601286fa8d1b 0x2cb2265c0210995 0x8e429d8ba7075e 0x12bc3ce85010e46))) (q (q (w 0x134c04088c10bde 0x115a11cc57d17f2 0xa445c2445787e2 0x860108b428df7) (w 0x1ff2265c3f10995 0x11244d94723931e 0x4437b48bf8a1e 0x57c0aa80f69183)) (q (w 0x10c28a89f90972 0x17ec60440f78892 0x3c00988c082ab 0x27e64a187c09183) (w 0x2df2055c0ab15ad 0xb7c4ba4b439816 0x2e1645f89c896fb 0x1fba5d8c4491159)))) (q (q (w 0x2a025c2cb8513de 0x2cfa540cb8513de 0x19ac53483ef04aa 0x2df259fc7dd0e16) (w 0x1d343d3877d04aa 0x29a259fcb3f0ff6 0x1c2c2df866b07de 0x9544ba45bf8e76)) (q (w 0x1fec3a687a70efa 0x8cc2ce853d0b7e 0x15b42f882dd05fa 0x143c2de8287167e) (w 0x12ac24189370bf6 0x16fe4f785fb0326 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,136355080093915),(3,3763473600043745951748),(4,1148557009845182651),(5,562984042308763680),(6,1540282755446382617),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,106663500726277),(15,17716936713),(16,12986931209142551281685),(17,25692736024507482068238342),(18,59152836567704570843141095777907113990),(19,1585451793163845664),(20,229254751756307),(21,572025876112670745),(22,121510263562434),(23,11275534473),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,1459212463857246274),(34,106663500726289),(38,15089778950057228369924),(39,15906611389),(40,210015244501023),(41,1724930340168572950),(42,1004406083547381919),(43,1878069769795158066),(44,1139541563380875466),(48,13691617436),(54,14942214005766452543494),(55,69826371182633),(56,1369127825113989160),(57,106395655219750747506909202),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,1153061708111863998),(65,1441211807900737568),(70,210015244443679),(71,572025879535271996),(72,117109331067033),(73,17114800341),(78,1270064574820999191),(80,106663500767381),(82,129758010237125),(83,106663500800151),(84,98416895131799),(85,8634112158326697738395),(90,1243008891927830546),(91,1243039678521843730),(99,116558635663509),(105,10256777031044749778962),(109,968380583385489559),(110,999917328065085586),(111,117658348617879),(112,9187442436136877891720),(114,15532581896262875619353),(119,140754468823260),(120,67103500542409780936261790),(121,7969952807728964640918),(122,1058450378587398298),(123,9372067508361576652953),(124,4685896366076507537434),(126,65798368007487139863547262943834980356),(138,8781713157804248031390),(141,67103463590368790980288686),(146,6288116493629356336529191918305330),(147,1441185969377509405),(149,927843789497966747),(151,140754468692181),(154,972894628306198676),(160,140204712616111),(161,210015244001311),(162,1148547112294277310),(163,66801121355896757796634760),(166,124825059142337090847719446),(167,631425590553520425547173478559),(168,140754603065439),(169,129207784456351),(170,140204444205231),(171,102265051635863),(179,193520354975769),(183,10805821596),(184,10805821592),(185,10805805208),(187,1342130966160039973),(190,3947868974940936232982),(191,106663836426386),(196,128658297020563),(197,589330793994154389098380648603),(201,9187514498682141180090),(202,572013783364026447),(206,94569275629730),(209,63140905975311754404091080828623306756),(211,1612358492499599401),(217,127558852403363),(218,95668787273890),(219,126455515504802),(222,999920628009640090),(228,1396252239362220073),(230,70124745022643199228035208),(243,1067475172176011466),(247,131407344656581),(250,1892515),(252,8633923006041897058458),(255,1558297154224300058),(256,1441182670104338464),(257,140203236540582),(258,15772475579),(261,1914088669464338473),(264,70730351788215668036616339),(268,9445804950007913496744),(275,1342104577746755623),(277,193522570027088),(284,1153061708111864023),(285,970651379740203431301147131910),(287,8560329690579893379240),(292,11806479191216153272361),(293,792373505792600594162064359456),(296,97318457409704),(308,7969822187946138304648),(316,846777896626626708),(355,129205167038633),(359,13691756731),(362,139101912670395),(365,138552223965370),(374,140754200223913),(377,986400481130938538),(378,210015244632111),(379,25636626463),(383,17047216314),(384,8781708649257825427661),(385,999919527357014173),(387,193520355237949),(390,1720492717882990702),(395,175925887434769),(398,1486237360290619461),(401,119860593516741),(404,77077839544019371282784442),(405,13893099706),(408,3791242392715865111832347824879312316426928132),(412,4685914397519326462002),(415,138553297895597),(419,1468220762757849154),(420,129208120066218),(427,70126184012817579743232136),(429,128653061865505),(432,128108004565142),(433,1071986468250493104),(434,1612347497383510054),(436,67405768890801585246396594),(437,77077655076579184211435710),(450,11438035294467839049787),(454,15533275520425351880754),(463,932356736383549611),(472,112162736734356),(477,129207314849997),(481,8228243272802927886523),(482,210015244394575),(485,68623971410890065106101430615932010502),(488,210015244378174),(499,184723389923404),(508,68726724976666),(509,1540282755445907475),(515,990912328102264981),(519,25636626523),(528,117570913870297109673148422),(537,138550948364351),(544,69827377856603),(555,1558295504554115098),(557,999919527357005975),(559,9371999948312939389012),(562,1153061707239121071),(572,138553297944788),(574,112161730027669),(590,1720444883556851791),(592,1860056470931521615),(600,139652943790294),(602,1925283),(607,1058466322714157219),(613,567654461237064957555437951453100645679110),(614,130857387704535),(616,1896074272699867186),(628,136353267695774),(630,1049465718448644258),(632,170428262187030),(633,196819762864175),(645,136904701575337),(661,963872585039691799),(662,72241988714110318246510746),(679,139104127639708),(680,24483625881570601938845702),(683,9371999949412451016790),(692,69826169856041),(709,963886879764799528),(710,1724912745901768726),(715,122608030015637),(720,9298158932676165722259),(724,126045163792461872479911940),(726,237501088940082),(729,209465354182681),(730,129208120262871),(732,959370086669648025),(735,347129391146222529501631031239504227377211),(737,140754199847065),(740,8781713157805590405283),(742,25502392365),(746,9335119975917104283801),(758,176478528954409),(768,14351864145614343290884),(769,120960574849171),(770,14499438098204019703812),(771,128657827389637),(772,14647012050793696116740),(773,14794586003383372529668),(774,14794631044877875544068),(775,15089787958356128956422),(776,27985420396),(777,1612358492768493638),(778,1035896640953155644),(779,3514709),(780,3547457),(781,139104060407995),(783,14315015698961427202052),(784,14499483139698522718212),(785,14610163604140780027908),(786,131407411396755),(787,127243058301481241373081635),(788,14351918195407746891782),(789,145655974592827369775372087065332959723524),(790,14610172612439680614406),(791,233103042428978),(792,231453774987314),(793,22817710085),(795,3252501),(797,3350805),(798,3252503),(801,3449113),(802,2810137),(803,3186971),(804,3219739),(807,235302065684530),(808,3514711),(809,3514715),(810,27717001326),(811,3449129),(812,3186987),(813,3219755),(815,3547451),(819,2629943),(821,3449143),(824,3547447),(825,3383611),(826,3416379),(828,3383643),(829,215509715501132),(833,1950092727538876448),(834,3416411),(835,3252549),(836,196825936879654),(838,623988883263422019092392083603),(839,3456766605433942619774236212266476973188055046),(840,3187019),(841,3219787),(847,3285329),(850,217708738756684),(851,3449173),(852,2924885),(853,1058467972921188506),(854,51682885648409),(856,3449175),(857,31133455808773400576704534),(858,229254751731762),(859,1058473471284887718),(860,981891382267494490),(861,1062978719441445059),(863,1058470171944542364),(864,1035941175671111782),(868,3514721),(869,927837191354384408),(871,38388006922701499764178948),(872,170430141259801),(873,3449189),(874,17181909145),(875,121509726486677),(876,98417969004711),(878,959364588507529369),(879,3481959),(881,563010433741979690),(882,3416427),(884,3481963),(885,1053948976305422442),(886,23958888556),(887,1144020968852832382),(888,227055728476210),(889,136352462291090),(890,1135013769598091388),(891,954869784503271508),(892,1044962121572966568),(893,1139528917520294041),(894,463903750927810601),(895,1071985918628880557),(896,1058466322244468931),(897,136904701550776),(899,2892119),(900,828760199246659732),(905,120960977592474),(906,6862990526324183097490),(912,981868287690989591),(913,9371909828490495180859),(914,9408879933363896836265),(915,1396185707231723558),(916,136903694680233),(918,8560329705973257404578),(919,8670969634170376544442),(921,136904701566999),(923,7969952814328316182679),(925,208915598770235),(927,8781713157805590323373),(929,188022595969046),(931,1144052859521712196),(933,2924887),(935,11275534393),(937,11476992165),(938,23623090207),(939,1071984270166769859),(940,122609909031058),(942,15772180658),(944,1157554312488698058),(946,9371950410921632088210),(947,1540300897656692758),(949,139652943757487),(951,210015244501051),(953,195720318378052),(955,102265185853589),(957,1603407919570575428),(959,77077728922105571733528732),(961,9150386793663459164308),(963,229254013558852),(965,193141617416390632146481496068),(967,1396185707433099302),(968,1540278906820091974),(970,113261375971486),(972,981897980142665818),(973,569483248557709473859642834972),(974,113262516822174),(976,127008827916394),(978,10403119255),(980,102266125508775),(982,14765695129),(994,69827377684539),(998,28186746939),(1006,208922914275453),(1038,14295793817),(1039,1612398074918617126),(1040,104466155413652),(1041,68726389317673),(1042,25502392427),(1043,14462598659850004201478),(1044,1582191371073917402547305542893572),(1045,255039224581416696507137130500),(1046,136904701624535),(1047,210015244632123),(1048,1148538865957069002),(1049,1148547112361484495),(1050,195724143591522),(1051,3383607),(1052,9187325323305381281940),(1053,1062978719374139562),(1054,1071985916682657955),(1055,9372081023008749600870),(1056,1139541013624758459),(1057,139103053766828),(1058,3468379745759724617748),(1059,623967723667008507216703168571),(1060,11437445230550160130089),(1061,11437373172956122202137),(1062,15638249691),(1063,999920078253678739),(1064,1148548761293119647),(1065,1531327239747706931),(1066,1878086265287966779),(1067,140204713033950),(1068,140204712902863),(1069,17046167611),(1070,1630363545428901930),(1071,24483625881569502293000196),(1072,140204444598494),(1073,131404995747998),(1074,1630371791967707210),(1075,139100973129882),(1076,1071985917487964323),(1077,1121518367436087446),(1078,195720318345252),(1079,1540282755446251587),(1080,3383655),(1081,139100771614868),(1082,195721459228708),(1083,1053962722549948575),(1084,186923084324869),(1085,1540287703517159503),(1086,4685954936513512489010),(1087,3137879),(1088,108211478892380371997573199),(1089,127008023158934),(1090,140203236311206),(1091,7010609527555859275949),(1092,195719982514212),(1093,1148538315932745878),(1094,3383679),(1095,2089303612203088261587729672962052),(1096,3416405),(1097,118761684983831),(1098,210015244476475),(1099,210021687222334),(1100,562984042241654809),(1101,3416445),(1102,140754603008190),(1103,1058466323385409690),(1104,25502392379),(1105,186922815889413),(1106,1144042956669296749),(1107,227057674731582),(1108,1117021365884412015),(1109,104466222637210),(1110,16711876777),(1111,986391685037899923),(1112,197370860912702),(1113,16980484252),(1114,3416421),(1115,140754200355032),(1116,188186834760201105790816354310),(1117,3137889),(1118,194072326029406),(1119,17114800281),(1120,954876382378442836),(1121,210015244443710),(1122,196819494158374),(1123,196819964190790),(1124,1121523865060974745),(1125,8670965130571285889173),(1126,8080529691030267969683),(1127,71939794188723605458084010),(1128,3383639),(1129,1058466323385319619),(1130,25636626526),(1131,25636626519),(1132,140204444573918),(1133,136904768675993),(1134,572025879535648827),(1135,572025879535648830),(1136,140754200363161),(1137,140754200223897),(1138,1071984270165958695),(1139,122060220342422),(1140,1071983720074371111),(1141,1396185709312098329),(1142,122060220801174),(1143,131405465313438),(1144,9445777927860393476271),(1145,1612358492768493606),(1146,1035950524204638402),(1147,69827377872955),(1148,572025879535255611),(1149,16644956259),(1150,463924643192332329),(1151,14228742341),(1152,4683302148164747874172463977097869418901323780),(1153,27985420395),(1154,140754468839644),(1155,3615985224646304161817),(1156,193520355377177),(1157,7343049350197241128486661276581930),(1158,1058467972988494019),(1159,208915598762044),(1160,8560118009301034123417),(1161,4685968424769855832102),(1162,140204712902846),(1163,186922815889428),(1164,13624697010),(1165,1139532766214004938),(1166,122609909039255),(1167,139104932913336),(1168,122060287959219),(1169,1153061707239186583),(1170,119861331796058),(1171,8191345281054807646380),(1172,1612349146651181097),(1173,140204713017564),(1174,1044943978355556433),(1175,11806488197316097802265),(1176,140204713017532),(1177,11946729635),(1178,4746633558828223189341617905713308),(1179,17181909161),(1180,193520154107984),(1181,186922815889476),(1182,128656686538949),(1183,15705358435),(1184,11946778787),(1185,1540282755446358041),(1186,23623090201),(1187,27918057497),(1188,999917328065355935),(1189,25502916733),(1190,8560262144282265665672),(1191,27717001310),(1192,1135020367473262716),(1193,1148554259388391598),(1194,129206173687981),(1195,2810167),(1196,196819964190755),(1197,1071986469458731210),(1198,1121517267924459668),(1199,3449191),(1200,170431215001641),(1201,3137847),(1202,1044953873959755847),(1203,136904768684185),(1204,1121523315238371464),(1205,17181909207),(1206,963886880972759098),(1207,1153061708111732943),(1208,102770500975310554949681181),(1209,210015244632158),(1210,140212620121136942168407401222328949981188),(1211,117110606168211),(1212,140754603008222),(1213,3121505),(1214,23690453052),(1215,68725785460768),(1216,16711876792),(1217,213310692245580),(1218,572025879535640670),(1219,25703718972),(1220,140754200363221),(1221,140754602647727),(1222,170428262187046),(1223,69827377741883),(1224,15168004259),(1225,1135029166586626245),(1226,1851579),(1227,70730351788226115544768659),(1228,17114800343),(1229,28790358048),(1230,25703464992),(1231,140204712976606),(1232,139104060408012),(1233,1851539),(1234,136904701575352),(1235,130857387704518),(1236,572013783833600041),(1237,1153061708111864030),(1238,837767947586076827),(1239,113261375897751),(1240,140204444180655),(1241,140204444549336),(1242,230905831211037),(1243,127008492937429),(1244,71032767724088454567911571),(1245,139103053717676),(1246,1724175665335251888982071854546948),(1247,1414200106009714714),(1248,63140905975316892338747881808950509572),(1249,981901272838471763),(1250,1148548761561784510),(1251,112161528783004),(1252,7896161310239963643963),(1253,1720444883825385566),(1254,175930249535513),(1255,1148547113099706558),(1256,38387342839918694645801010),(1257,210564866211900),(1258,1724930340168548377),(1259,963886878691065879),(1260,1540282755446104089),(1261,8670825501939333480623),(1262,1925046379007560214214338180181390395051019921549548453894),(1263,8744810636617775857818),(1264,9335110951675620638893),(1265,15906726044),(1266,1004406083547447455),(1267,8043735249083731468372),(1268,7969822195093433688212),(1269,1053937981793312933),(1270,1148544913472209071),(1271,16980582619),(1272,1071985919098699932),(1273,1071985916481134748),(1274,1540282755446259737),(1275,1441220604195176496),(1276,103372529207656657791410258),(1277,8781713157803979694253),(1278,1396149973305196582),(1279,139652608213087),(1280,1540282755714834454),(1281,186922681647181),(1282,23623090193),(1283,15121510078609214046209153087049875460),(1284,210563054059579),(1285,140754200355000),(1286,163418362088262686699541282820),(1287,1396185707433099286),(1288,2318613),(1289,1396149973305073702),(1290,14130777950603501305881),(1291,15121652085187000624538223610226065412),(1292,75263454537272516463001746),(1293,23624032350),(1294,1148547113099509926),(1295,1153058409375523029),(1296,1121514519010205719),(1297,14351949740946371952644),(1298,3615985224646304251963),(1299,129208187412678),(1300,136903963353236),(1301,1153060608599883932),(1302,195726291075108),(1303,8191340768108593004690),(1304,23623090205),(1305,441399498229973042),(1306,756688306120753175),(1307,1540282755446382614),(1308,1071986469458256035),(1309,9187523502032366895240),(1310,128657222557782),(1311,140754200355031),(1312,462798143642073377909074563627525817286660),(1313,16644915299),(1314,1144031967324389459),(1315,125736255201705019729969202),(1316,121507981590685),(1317,14499523693536048365572),(1318,1540300897388240918),(1319,927837192025522216),(1320,11806479191216354689049),(1321,27985420347),(1322,14351972229807048187922),(1323,1603350193733214249),(1324,1071986469458690123),(1325,120960977551519),(1326,1022439721631121555),(1327,12765570287405265018909),(1328,15772041379),(1329,2892123),(1330,136904701313177),(1331,1540282755446382662),(1332,93700237486280253547135032),(1333,76776087740472281285836856),(1334,3121463),(1335,8634112146777865838632),(1336,120960709206212),(1337,12961514543364230834529014915990077444),(1338,1135024768069632083),(1339,1441185968840581145),(1340,193530690732126),(1341,76776087668428979154247739),(1342,9335110969269954240684),(1343,188022327492615),(1344,75263712908801831881834555),(1345,187473309876274),(1346,1148548761763045562),(1347,1715923141182242890),(1348,563009333626552370),(1349,120960709206221),(1350,4612172461069052846130),(1351,1053963822665654466),(1352,1121518367436087494),(1353,855786745484386458),(1354,8154307660125851435165),(1355,170980635459634),(1356,3615931166055868022806),(1357,16980213949),(1358,563009333626552379),(1359,1121515068431302792),(1360,1720444883825385534),(1361,76170481055971205189091481),(1362,1531271707766693965),(1363,14966595740),(1364,25569247257),(1365,1153061707037786271),(1366,1540282755446358047),(1367,14020381282764743458941),(1368,7896161296496068296763),(1369,25502392397),(1370,117572721930475793989894150),(1371,1540281106178916377),(1372,119989023854011543407607812),(1373,9408897926320587399322),(1374,139654017310878),(1375,8781695141206178521257),(1376,28186763351),(1377,186923084324884),(1378,139104932913368),(1379,1062978719373877406),(1380,25502392349),(1381,1333096279047479334),(1382,188022595969094),(1383,103371644043178590817992786),(1384,10330568525233403404308),(1385,229256563884091),(1386,66801195160903945496641682),(1387,851282594758877330),(1388,9187446939738250166418),(1389,9408897930169482076306),(1390,7859033635463355334792),(1391,995399983804268701),(1392,13356519129057466269770),(1393,6288116494234483329109414275072041),(1394,20871880763),(1395,1040449725718003858),(1396,140754468700347),(1397,1724930340437008410),(1398,16711622793),(1399,112162736898212),(1400,314474552710802212369687773188),(1401,139100973129898),(1402,8781713157805590503619),(1403,1711506409349382168),(1404,136351858368536),(1405,990912328102273171),(1406,140754602909903),(1407,7708172375834577498917506638372946),(1408,16711852201),(1409,572008835091775513),(1410,69825297252377),(1411,23019380823),(1412,16711868585),(1413,136903627448473),(1414,38387453497865138430525490),(1415,1076430138319396958),(1416,8560329682881567023240),(1417,13356212885382383886434),(1418,25569517662),(1419,69827377856606),(1420,873787398823288983),(1421,948300458099523992072493334532),(1422,4036884103174352600383045021661798129329340455),(1423,8117553783566612283539),(1424,140754602934479),(1425,8560226107788530884761),(1426,999919528095088794),(1427,122060220833999),(1428,6936818042713390014618),(1429,9408825884121323061434),(1430,119860459299015),(1431,140204713009371),(1432,71939794188730202729169068),(1433,4685968447312394436646),(1434,4649845584685884998822760966442413308141158404),(1435,1153051260939133103),(1436,8191327264454657376405),(1437,9371909843335982309400),(1438,1612347497383321641),(1440,9335124487216131555484),(1441,633902378470239620574169751727),(1442,5152192603802631250679976780324920),(1443,1135028614817333413),(1444,122608902406295),(1445,130306423758996),(1446,1067456477726613652),(1447,1153060604774555796),(1448,118211795779737),(1449,121510733455532),(1450,1139541563380678826),(1451,8781695141206715383966),(1452,255041340828965965948392701956),(1453,1724982023724638259),(1454,1724948480298278938),(1455,170432825466915),(1456,9150544430646607282340),(1457,1720444883825385559),(1458,17181941980),(1459,140754468831445),(1460,17181941973),(1461,8670969634721742938284),(1462,15436439719),(1463,14094897809208229158973),(1464,127008827957394),(1465,1139531664554655897),(1466,963883581633183830),(1467,1144027566728003710),(1468,1711506411228061782),(1469,8781690634858913095846),(1471,17114833109),(1472,1148544913002635438),(1473,105014636109986),(1475,120960709206169),(1476,124806919127188),(1477,1531343734435389508),(1478,1053963273782206618),(1479,17181941933),(1480,8634062631925674623125),(1481,139650795888798),(1482,8781708649257690947754),(1483,1720444883556876335),(1484,15503605923),(1485,1058466322579955899),(1486,139654621479007),(1487,1035945570563047519),(1488,1144052858179518559),(1489,1121499673255026852),(1490,9187469458837174010003),(1491,1062978719843868847),(1492,1724948483452756009),(1493,1148531167496462499),(1494,17047683135),(1495,23623032863),(1496,16711491737),(1497,15503679651),(1498,8707921652069246017699),(1499,846774597823176852),(1501,229265087856874),(1503,1148538315999994054),(1504,9298212981914779746415),(1505,70730351792736861527752850),(1506,196819494387719),(1507,70730351792736861527957666),(1508,1616862092395864126),(1509,8707921659766834151599),(1510,9445872506202220093627),(1512,9445872506752915431611),(1513,968380583385440407),(1515,8707921672961711890605),(1516,139650460008511),(1517,68726389432361),(1518,113811936993429),(1520,8117553799512148492474),(1521,8634112170969873244244),(1522,1058458075168858268),(1523,2883601),(1524,71032472495102539003814066),(1525,1058466322647072955),(1526,77076843347766401886961748),(1527,175926021652497),(1528,8670969634171584471212),(1529,68726054101069),(1530,9150431835157693661332),(1531,1711506411228708950),(1535,84633441413104428554584084),(1536,623992510151619887962097205395)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457315,get4 s2457315 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457315 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cec39183ef120d 0x1fec423881a920f 0x28243b74847920e 0x1c8c1f78a7b120f) (w 0x206c4d487d08e47 0x120c42380f70e46 0x3de0c985bf13de 0x2d22dfcbaf111d)) (q (w 0x12f4300816d0c6a 0x21bc12e825b1462 0x228c49d891714fe 0x1a9c35886310d92) (w 0xfbc450870b0e1e 0x1ad44a588528e47 0x1b42423c8911136 0x2a02429c94312ae))) (q (q (w 0x2bc43f140f781ee 0x1f8435687b1117e 0x25b40c9848313de 0x1f5c3ea878d0e62) (w 0x17dc36a40f781ee 0x214c39187b9101a 0x64c24187f507de 0x203a36ac7e90fb6)) (q (w 0x1f6c1f786d5120e 0x120c07b87e90fea 0x1b5626380f78326 0x92455283c10041) (w 0x245c20f84bb0512 0x1b2430c87cb05be 0x1c4449b86a70d62 0x22842fd870b0e1e)))) (q (q (q (w 0x120c4f7880d107e 0x1fd43f487db0326 0x3de07b85a70daa 0x2d236ac6a70809) (w 0xf9c261816d02d6 0x1814305869b0c72 0x245c12e825b066a 0xe34364893b1406)) (q (w 0x1234385870f0d4e 0x1de43a487231142 0x1fb43ef87f907de 0x2414495438d81ee) (w 0x182e2fc8b8f1086 0x205a41fc3d708c1 0xe3607b838d0c16 0x73c0e58231036d))) (q (q (w 0x202c263838c836f 0x5a444741cb81ee 0xa940fe81d30626 0x187c32582c1013a) (w 0x97412d86010c12 0x1e8c3a48a030d6a 0x19d43f683ef0ef2 0x1864353844b0686)) (q (w 0x1c743648a310e3e 0x1c64358841f149a 0xfbc171876f0e2e 0x20645ce880b0fda) (w 0x202c0e584c70ff2 0x1b3a07bc0f70fbe 0x445ba801d008a 0x3c36088c10026))))) (q (q (q (q (w 0x240c38b41cb92a2 0xe4418186be839f 0xc0e224898083a7 0x178416e85591079) (w 0x21a403c438d8bca 0x1afe1c8856f0eba 0x11cc16a88b30bb1 0x21be2fe8ae908e2)) (q (w 0x14ea451c2f917d9 0x2b6c26c853b8726 0x46a482c58303e2 0x1454464411b8726) (w 0x12ac08d814e9193 0x53e08b80f500f6 0x241413381191575 0x53e17d814e920b))) (q (q (w 0x2302495cbcd0bad 0x17ec57e88a31556 0xbec2f948a39362 0x1b2c4a5c4ab1183) (w 0x255e4d885fb15fa 0x25ca4d4c6c90455 0x7da4b9c81b1742 0x117415c4a099526)) (q (w 0x29ee42387168573 0x24740fc826b0159 0x7e612f82110232 0x2b2540c3ef0d59) (w 0x9ca552c0b901d6 0x11a4154838b0dae 0x46412f8b6b0b42 0x2aae18080608daf)))) (q (q (q (w 0x22ba56dc99501ed 0x86e3a9819d0436 0x1bbc03b80750395 0x25ca0e5c75d0d7e) (w 0x7c45ca46bf8b96 0x35405649738ae2 0x247434640d58172 0x1b5a346c119015a)) (q (w 0x1a3413788af13ca 0x46412f807d01aa 0x223438586be84df 0x1afe48b86a30d4e) (w 0x1fc43f7898711ad 0x206c03787d08daf 0xfbc42248af901a 0x1a641f3822a908b))) (q (q (w 0x281456785670c52 0x224446886c513f2 0x245c01a83cf0d46 0x1a661f786bf108a) (w 0xa2c453863f01d1 0x1fc44eb87b305d2 0xe2c23484830d32 0x2bc15f803f0736)) (q (w 0x1a345d181b715de 0x1f409f80d504de 0x4641498511058e 0x3dc12f89ef0396) (w 0x3a60e18370807f 0x1a8c46880d1146d 0x2a9405789170d32 0x1b5c07481b71712)))))) (q (q (q (q (q (w 0x120c47a82bf0b3e 0xb4027839b07d2 0x2c7c5f585a1056e 0xfc3128305001e) (w 0xa4c28885c109b2 0x27bc56d81cb0232 0xbca01fc0f704be 0x1dac0f884690716)) (q (w 0xb1c0e58119007e 0xfe4f780f704be 0x4644dc8b9b08d1 0xe6c34c86d681d3) (w 0x297415f82cf015e 0x97c09f80d513ca 0x35607484830232 0x13c128850f0b3d))) (q (q (w 0x2c7c54982b707aa 0x3a408c8305001e 0xfc0e580d50c4a 0x3dc12f89ef15b6) (w 0x2b6c0e580e90ed6 0xfe4f780f704be 0x45c15d84bf059d 0x25cc5ca856f0022)) (q (w 0x35612f84db03e6 0x120c35688bf12ad 0xfc45188d907de 0x182201fc0f701aa) (w 0x16fc27a41b784b2 0x1b2412c8257167a 0x1c2c3878a8d12be 0x2cd20e1c8250352)))) (q (q (q (w 0x1ac4364841f1462 0x150438c87170e3a 0x204c46b887d0a86 0x206c5d087a70efa) (w 0x23520e5c3ef0e9a 0x72c452848f14f6 0x1a520e5c3ef127e 0x147c1a183810b52)) (q (w 0x1ac43728a03083e 0x21f438c87170d4e 0x204c46b8bc1032a 0x1d3440d8ba10efa) (w 0x20d413a426f87de 0x1b4c3538917015e 0x72c13785c70e16 0x97c22581cb927e))) (q (q (w 0x27bc01f829301ee 0x9d629f8b1684df 0x202440683d5973e 0x27bc01f826f101e) (w 0xfa62fd893684df 0x1fac3f7848f1309 0x9bc3f487f108be 0x9be4f7803f07d2)) (q (w 0x12fe40d8bc1115d 0x22943a2879f0d9d 0x2cc01245118a7e 0x235c3d587d30f82) (w 0x245c53f83350136 0x1ac4446893b1406 0x1c2c38286d30d4e 0xa542888a8d0b8e))))) (q (q (q (q (w 0x12fc1f7893f0396 0x203c1ea8808804b 0x97c22584bf004a 0x9bc4f7803f01ee) (w 0x7429f81c2804b 0x4c52786eb008a 0x3c00889510d82 0x26c42fd8afd1296)) (q (w 0xfc49f80f7004a 0x1fc200ec26f13de 0x9bc00e88a317c6 0x92a00ec0f7007e) (w 0x199430c816b0596 0x209c03687110c42 0xbdc46a85671382 0x9617485e307a2))) (q (q (w 0xa2c0f0806901a5 0x6ac14287270c4e 0xba42d583f30c12 0x16a201fc63d0cd6) (w 0xfc2048631066a 0x9c432c80af031e 0xafc311861f1072 0x226c01485cb1592)) (q (w 0x9438c87170d4e 0x9626385450a8e 0x100c12c82571571 0x34a01fc6a70c62) (w 0x2d6414287270516 0xfc17485ab07ea 0x178c2b3862d0c7a 0x1254249866b111a)))) (q (q (q (w 0x171c58b870b0e0a 0x6e414982c7004a 0x1e4c39c825f0536 0x131c3f285170ed2) (w 0x1a0a012c2e90fea 0x1884388816b0596 0xbdc46a88271382 0xfc311404585d2)) (q (w 0x226c3938ac90b56 0x11438c87170cd6 0x6a45f985650ace 0x1f1c411806f0512) (w 0x1fec26380d5004a 0x1e4c39c80f713de 0x1ff43fa87e50ed2 0x19543824025803a))) (q (q (w 0x155c4f787fb104a 0x1fd43fe80250fee 0x252c5ba4025803a 0x944d885fb15fa) (w 0x272a00ec0f7003a 0x27ac3a9402580a6 0x1a615c8bd680a7 0x174c16a838b15f5)) (q (w 0x34e5e8892a80db 0x11a20e1c98711a9 0x10b421783270f4a 0x130445d89ca8397) (w 0xdcc192894c83c3 0x11a454784628497 0x1eca142c7a504df 0xd3c14242b98516))))))) (q (q (q (q (q (q (w 0x72e216842f0396 0x72142c26514c1 0x8d412843259612 0x2f4a1eac5a50b36) (w 0x14464c9842f11a6 0x9ac2abcb290575 0x129c5a4800f015a 0xa1401e811901d2)) (q (w 0x155a074c25f0b62 0x16fe12f8a190222 0xcbc0e186151029 0xafc16783ed1476) (w 0x129c00881830b7e 0x62425f84dd0906 0xd3c1a580e90396 0x2bb414a85b10496))) (q (q (w 0xc9443785c104be 0x60e287801d087a 0x1f2c3dc828f14d5 0x1f844b087d08313) (w 0x16fe4a28af68497 0x1c7436487171136 0x189640d861591aa 0x1854313cb450fc5)) (q (w 0x10f42e082870c4a 0x62628788db0312 0x92c30ac96311a9 0xc940c446259036) (w 0x64c241801d13de 0x10f439441838306 0xf401c84348313 0xc9622f87e88327)))) (q (q (q (w 0x2efc21785fb1245 0x740c184a5087a 0x1ec03e811a803b 0x168407a80748237) (w 0xad20c1c11b022e 0x85e128820d042e 0x90a22fc9d30bc9 0x99c466424383a2)) (q (w 0x148626785208b43 0xa5e28a82971221 0x13f627e88ef09f1 0x11cc2a781eb00d1) (w 0x1a623882d51086 0x64a11fc34d047d 0x64a28ac4d509ae 0xf20c9c0130022))) (q (q (w 0x2c3c27f463d864e 0x6c01e86f5091e 0x135c3d086ef0076 0x218c27d403b89aa) (w 0x265a31fc4fd0f3a 0x6f608c884f037a 0x300401dc5150075 0x21bc4ca84d709a6)) (q (w 0x14d228ac01d0a06 0x13ea32ac1eb0a9a 0xaf211ac2350462 0xf8427c46599412) (w 0x1d4c15d466587ba 0x1d413386588d07 0x8dc2d0468d80f6 0x1afe18286588d33))))) (q (q (q (q (w 0x1b06056826b0b81 0x1e8437782750de9 0x1b0213ac4d709aa 0x1a62214c42b0852) (w 0x155c21484ff0f3a 0x1afc03f85770ed6 0x145424182750232 0x265426984d70b5e)) (q (w 0x9d6437801d0a06 0x9d408b81610d19 0x265426a84d709a6 0x13e213ac01d0a2a) (w 0x27b21a9c58506a6 0xd343ab442985f2 0x299228ac58700ee 0x15cc5ab4585852a))) (q (q (w 0x17ec4d88afd0d33 0x1afe13a801d0a06 0xbec03d825f0cb1 0x273c5d986c1822e) (w 0x9d435f84ab05f6 0x140c34c46bf803a 0x212c3338a508d33 0x1c0430180768ccf)) (q (w 0x1b5e53686d08d9f 0xcac17e879d0399 0x5bc0998134839b 0x1bae2b98860826b) (w 0xaea380c5fb1415 0x97c1d882cd041e 0x9bc02e81568e4f 0x1ec21cbc45b072e)))) (q (q (q (w 0x14fc40b472985be 0x13541a947399022 0x4be2fc812e86a7 0x1d3610e821f12ed) (w 0x440f68bab0569 0x2be43e741ed84ca 0x167a3b5c1c90da2 0x62a3cfc537041a)) (q (w 0x118c1c5810b13c6 0x13a23e5c90d08c2 0xd34196414f829e 0xe8e1d184ba8fd3) (w 0x7b2409c32711e9 0xa2c56841ed859e 0x45c549483582da 0xbe4443486385f6))) (q (q (w 0xf5c193826e90df 0x1f41c88a2e910f 0x229e0278b4c9147 0xa62457c4b500ed) (w 0x19020cbc273032e 0x1fe43de88351206 0x2bc320c811102e 0x1294049812f106b)) (q (w 0xf0a45dc419103a 0x1b5c3ee48cd85f2 0x1f7c40b87f90f7a 0x12ec4bd87dc8daf) (w 0x1b5a477c3e5102e 0x24c09788bb119a 0x254a45dc81d094a 0x1c5245dc8bb0126)))))) (q (q (q (q (q (w 0x2e343d68ad7032e 0x7b45c882610126 0x12ac19e833b00ee 0x2b7436b41978952) (w 0x167c553875906ce 0x2d4c12688a7014a 0x7b45c8819708de 0x24c2bd807704c2)) (q (w 0x12ac25484a5025e 0x254c45d833d0676 0x247405640a58126 0x7b62828004832f) (w 0x167a38ac2130b3d 0x233412688a711de 0x120c0f687ad16a6 0x12a4255800f0af6))) (q (q (w 0x2fc1318093025e 0x1d341b14759814a 0x2f840878061049a 0x1d3619e8b8d15f6) (w 0x129409787590dad 0x15ec303874d119a 0x12a4255800f1176 0x72a052c093014a)) (q (w 0x221c234474d886e 0x24c09786408eb3 0x10640578a710f5a 0x66441a82768c83) (w 0x97c5e38927059e 0x24f4593812f067a 0x1eb405284610c82 0xbf41b548bb8126)))) (q (q (q (w 0x24f403e807f1176 0xdae05284610c82 0xec445382150b3d 0x21bc27483eb106a) (w 0x13a42bc825f059e 0xb3c431886f0e9a 0x24c0f6812f04be 0xdac2358b53014a)) (q (w 0x1d3436b4215903a 0x85440e80a50c83 0x2b7210ac093025e 0x5bc14c80370072) (w 0x9cc0cd81990232 0xb3c1d8872710c6 0x167a01cc09304be 0x2b74453824d06ce))) (q (q (w 0x11bc0b789ad126a 0x9bc208846b16a6 0x17d20b7c33b072e 0x24c0f6816f10ee) (w 0x85419d84110072 0xdac2378b5308d6 0x104401c8a85014a 0x2d4c23582150676)) (q (w 0x5be052836b08de 0x19ac534876b0fbd 0x205c59587dd0e16 0x2b74048828706ba) (w 0x11a422d812b01e6 0x15cc0f7857b0af2 0x24c097840d02de 0x85419d84110072))))) (q (q (q (q (w 0xdac2378b5308d6 0x24c0978641014a 0x85419d84110072 0xdac2378b5308d6) (w 0x278c3bf4039814a 0x2d4c22c89548123 0x101c28a8812814b 0x129420c86030d9e)) (q (w 0xd8a079c4b5120a 0x4ae4f18061049a 0x1054095810f032d 0xcec03b8263017e) (w 0xeec2b684b501e6 0x24c252803903da 0x254c01c80a50f5a 0x134c31f40a58126))) (q (q (w 0x3ce03d807f139e 0x1054095810f115d 0x2434231877701e2 0x15b4482807b0776) (w 0x1cda078c0a50072 0x10dc216842f06b2 0x1fe4572876a8257 0x37c55188170fbe)) (q (w 0x1dc09580bf015a 0x2b1c2d7845d0b3e 0x24437f8955049a 0x3c42378b5313c6) (w 0x4bc03d890501e6 0x7b401c83bb0ada 0x13a2048c0a50126 0x1f2c04888330126)))) (q (q (q (w 0x3c601c80a50ada 0x4ae1f583910f3d 0x278c095809109d1 0x7b40788b5308de) (w 0x24601c856d0126 0x2fc056815d0be9 0x24403a818b04c6 0x28e437f80a50776)) (q (w 0xe42b6846f13c6 0x2afa01cc0f116a6 0x91412140918a1a 0x299c26288e8814b) (w 0x19ac358863104fa 0xebc57d40f187de 0xb3c1f6859f009e 0x4642d088ab045e))) (q (q (w 0x1c8a095c57b05f2 0x1fe440b87df0992 0x145409587ed1022 0x120c30581ed0366) (w 0x1fba095c039094a 0x1542097c7d51392 0x299c25d8baf068a 0x1a9c35886c91406)) (q (w 0xfbc412870b0e1e 0x1fe440587ed102e 0x5043bc87a31022 0x4ac01c82230906) (w 0xe409580f7094a 0xd7c478412b894a 0x8f411988b709fe 0x740aa85fb0a06)))))))) (q (q (q (q (q (q (q (w 0x4ae01c857b0256 0x50619a88b910e9 0x1c940cf8a130f9d 0x107c16f8341143a) (w 0x234441b87f909a6 0x160c2fc8b4282df 0x22840b787048317 0x1fb43ef881707de)) (q (w 0x2414241818b0ff2 0x3dc01c84a50256 0xe4252812b120a 0x12a4284863e82df) (w 0xe400e84d30956 0x4ae0b7812b02aa 0x1a6400e415592a6 0x12a4255812b02aa))) (q (q (w 0xc9c517412b8072 0x55600b84d50a02 0xa7a0b7c2c10c41 0x62e160830f03fa) (w 0x65e095857b10ad 0x8f40d9c4d30405 0x132454e41ef93da 0x204440b873907de)) (q (w 0x10a40f787ed0fbe 0x7be01c81970256 0x17d20fec4911559 0x223c3c842038af6) (w 0x1ac401f81fd0c5a 0x2a34385825904ae 0x1de43a48739104a 0x204426783ef0f46)))) (q (q (q (w 0x1fb448281fd902e 0x65c0f7880b01ee 0x7be1118039083a 0x9da10ac34b01b9) (w 0x16445d342438336 0x852079c4d301e6 0x7343e74215802e 0x21340e480eb01da)) (q (w 0x221c0aa888b085a 0x90403d807f04de 0x11a417c87df047a 0xddc2c98ac681d7) (w 0x1f3c21f80430a22 0x3cc016884d0392 0x1ef423180eb0e5e 0x95415189cd01f6))) (q (q (w 0x1fe42f782dd00f6 0x1c2c33582c50482 0x1c4430c87050ce6 0x80c17c87df1142) (w 0x65c40b812b03de 0x4ac43040eb8072 0xe4075801d0b0e 0xd142468a6681d7)) (q (w 0x212c06780b481db 0x188c31c85a904fe 0x280c2e683350c1a 0x25c444d889107de) (w 0x45c00c826e81e7 0x135c38441558d82 0x7362b985f4832f 0xc7431181d50a45))))) (q (q (q (q (w 0x18b449d89711406 0xfc35386e90d2a 0x2094264870b0e1a 0x1e8c3bc87490e72) (w 0x75640b881107de 0xcbc1a083eb1645 0x9ec283893b0846 0x1bc43de87cf0d4e)) (q (w 0xa2c144870b0e0a 0xef40ea88250992 0xfbc22582fb09d2 0x2ebc357867f1022) (w 0x205c0758bbb0d8a 0xb7401c87f90fda 0x756095860b039a 0x48404c81db1419))) (q (q (w 0x95415182a109a2 0x1fe43bc87490da2 0x1c143538673122e 0x1f7c16288a10e16) (w 0x1fb40e682dd03aa 0x2eec33488171022 0x4ac01c860b0ff2 0x1a5418e8864839b)) (q (w 0x1a9c01f86e91276 0x20942af870b0e1a 0xfbc3bc874903fa 0x112c40884cf102e) (w 0x2eec357880b01da 0x7343f6860b0ff2 0x26e403440ed8072 0x34c03a884f00da)))) (q (q (q (w 0x14da034c11701ea 0x20c453e85cf03d6 0x1b62c085ef0722 0x1a2069c4d90601) (w 0x1b4274811b05f6 0x18406986f280d3 0x11a419f81110232 0x16041c888691062)) (q (w 0x4ac01c8069029e 0x54a034c0ed01d6 0x6a40df406d8e5e 0x54e2c08a8481a7) (w 0x134c4e7806d09d1 0x4ac01c80f701d6 0x1a40a980ed00d2 0x64a034c12b01da))) (q (q (w 0x3ac09581bd02aa 0x1d64445406d80d2 0x239a076c15d02b2 0x10fc21640f781b2) (w 0xca419589c482a7 0xe4600807882ab 0x278c41d41938256 0x6fe08b826e837b)) (q (w 0x8540c9801501b9 0x4ac036807d069e 0x1bca036c00900d2 0x44408c82b1037a) (w 0xe4444f814510d2 0x3ac036814f0b02 0x2452004c00900d2 0x1a407584e901da)))))) (q (q (q (q (q (w 0x1a409581550256 0x2282036cb2f0012 0xefc2a840dd8b66 0x5b403084c30736) (w 0x11a43de833f0216 0x7641bc80f708c2 0x1a409586e310ca 0xb1409f87a30ef2)) (q (w 0x1c3c364870d0dd2 0x205c00487df1142 0x27142ac803900da 0x3ac09584e901da) (w 0x4ac0aa881100d2 0x2d2076c00900d2 0x27343de414f9422 0x1c4407b861902ab))) (q (q (w 0x1f7c034812b1142 0x13a403688170012 0x79c59840eb81d6 0x228c087833f0902) (w 0x16041c8889f1066 0x240758039028a 0x1a4095806d01da 0x1a609c88388013)) (q (w 0x22036ca491431 0x7409589790bf6 0x9f2004c0090072 0x2c7201cc6b511ca) (w 0x1672075c65d0d2a 0x1ef2076c54d0e7e 0x95c00340f78516 0x5161fb8ab68257)))) (q (q (q (w 0x26545d984d50ddd 0x64e4038275017e 0x64c07386450e85 0x27fc3564193815e) (w 0xfc440341bd883a 0x8bc11982b4839b 0xfbc3f941d584a2 0x7be20281e787e2)) (q (w 0x12e20fec3b908f5 0xcb2101c4b30012 0x7bc3f6423d8b5e 0x9be0af8202849b) (w 0x27f213dc04f16cd 0x25143da429f90b6 0xc060f389c28583 0xc76402853f1001))) (q (q (w 0xa0a193c8a51035 0x2f62194c9fd0a56 0x79c3f2434585d2 0xad41a241e78602) (w 0x56455e430185ba 0x243a1acc2bb056a 0x240f3435d94da 0x21fc533435f948a)) (q (w 0x1a3a1b1c48f1186 0x1c2c24984950cd6 0x2fdc47b898f0512 0xfbc1fa87930ed2) (w 0x29d44b6835f0b56 0x29d44b6835f1562 0xdae146802a86cf 0x25b44f78a7506ce))))) (q (q (q (q (w 0xd141af858b03ce 0x1f5c3a7802a86cf 0x230a1cbc7fb0ffa 0x19fa1ddc48f13aa) (w 0x1f8c4e6825500ae 0xd141cb83bb1036 0x1f143df412f825e 0x4bc3e087b10f6a)) (q (w 0x1eea097c3670b0a 0x1c6426480f10ad6 0x1edc12a88d70672 0x1f043d887b30f6a) (w 0xe2078c9ff068a 0x1c6438b856b0cd6 0x95448388d5147a 0xe64ff88530ffa))) (q (q (w 0xd1401c86ad0fad 0x247c14380f113fe 0xd9c2c2812f13de 0x4c434140398a06) (w 0x17644598a4901e3 0x97c2fe8ae905a2 0x1ab446a87fc825f 0x5b425e86c3111a)) (q (w 0xe435f81e713fe 0xe5e41287ea86cf 0x1d3c49d80f30809 0x1e1439587b30f7e) (w 0x19ac30c85850eb6 0x1c6438b871f0d4e 0x3ce0f388d705d2 0xd9c07985850f81)))) (q (q (q (w 0xe601c86bf025e 0xd9c01c85850f69 0x134c2b58a588073 0xac3ea40f388a2) (w 0x4be3d987f10572 0x263c0a583d113b9 0x1d6c3c2888d0ce6 0x23e43828255141e)) (q (w 0x1d3c16288a10056 0x52e335841d068a 0x52e0a580dd0f81 0x11419883f51405) (w 0xc4412482470596 0x186417b83d114ee 0x5b43828711111a 0x12d44d1803c848f))) (q (q (w 0xcc62818a2709a6 0x1ec43a78b5f048d 0x1f8c3b1878d0f86 0x4bc0a587dd0e62) (w 0x4be33586a7068a 0x1f841458733141d 0x19ac09787bf1036 0x2354241882c825f)) (q (w 0x1c2c38c87dd1036 0x1be435f8331025e 0x4be281803911b6 0x52e244899d081d) (w 0x206c402824782da 0x10843e443678f7e 0x124c24a861f0eda 0xc541d280830912))))))) (q (q (q (q (q (q (w 0x171c25e84c317ce 0x1b2430c86331592 0x1c7438f86a71136 0x25a2041c7190e2e) (w 0x89402243bb87ca 0x171c2e683150a8a 0x1b14366889b0c32 0x1cf43cb83bb0986)) (q (w 0x103c1e885e30eda 0x20e174816d0106 0xbc041814b0fcd 0x140c46d874f02da) (w 0x1a1407987ba8107 0x110438b853d0a7e 0x1edc244840f07e2 0x140c46d80830f66))) (q (q (w 0x1b241dd84c28107 0x81419340f38e1e 0x3cc45085c70fc6 0xd9c04187c102da) (w 0xe446d802f025e 0x10f456240838a06 0x1cb201cc0390106 0x276447540f38642)) (q (w 0x3ce26a80f2825f 0x89627c858f06e9 0x1c6433586b1025d 0xc86247812f91ae) (w 0xeee40d8ba1025d 0x1f043f1874f0ccd 0x101e1a2881b0ffa 0x6f640383f70379)))) (q (q (q (w 0x1efa206c7fd0f82 0x137c42343bb8776 0x1ecc38b893b07de 0x4bc58b88d70d4e) (w 0x2a043f8412f9582 0x10741dd812f0f82 0x4be380891f0e06 0x15ac4f9863d13e1)) (q (w 0x1e1c3574421944e 0x4be2c2812e88b7 0x2692240c43d0ff5 0x263c3eb448d887a) (w 0xafc4be82c08923 0x7bc05782730b0a 0x1234248825f0d7e 0x247c381812f0902))) (q (q (w 0xec21041ef934a 0x12c406080b90fee 0x224436282c116f2 0xd6a01dc6a70e16) (w 0xec46d8205104a 0xafc12f86bf04e6 0x1204353870b0b96 0x1c0448f8703025e)) (q (w 0x16fa01dc503134a 0x12f401d8bf711b6 0x224435386c50e16 0x140c48f812f03de) (w 0xec21e87fc8077 0xee4d28701025e 0x22841cb82050fa9 0x5b425e86c51136))))) (q (q (q (q (w 0x1fbc3f288db0f66 0x1c0c281812f0076 0x1224402403b923e 0x10f44ff412f9036) (w 0x1c0c38089a50d7e 0x1b443f141ef8076 0xec0f7848f0f82 0xa2c01544818e02)) (q (w 0x7bc3fe87d70f6a 0x247c380803b1742 0x226c33484808517 0xa2c24787e31142) (w 0x1c0401d8ba103de 0x5ba01dc585123e 0x10f401d416f8586 0x2bd4198403b934a))) (q (q (w 0x14f451384d30ad6 0x7be28185c70fba 0x12f2145c21b12ed 0x2c540f7433186b6) (w 0x2e943ce84b70786 0xfac2c784ff02be 0x26dc1a8888315ce 0x2bb414a850312d2)) (q (w 0x177c0418443116e 0x7be01d82930b8a 0x2bc062842117fd 0x8941a6817f04ee) (w 0x5fe12f87a109f6 0x20e41da805b08fd 0x2fc1458417082a 0x5fc112c25f002a)))) (q (q (q (w 0xa5414982870a06 0x110c45b803b15da 0x5fc1a2832882ff 0x134c2b584fb033e) (w 0x190c33586c90662 0xafc46a87190e3a 0x140c58a85cb104a 0x17140418295050e)) (q (w 0x177c01d81ef0526 0xa2c16681f882ff 0x2e6426984d50036 0xac3eb825f132a) (w 0x123c4db87f30f6a 0xa4c14384830912 0x177c041817f052a 0x6e2e2803b0526))) (q (q (w 0x5fe19380090639 0x5141a085c7144e 0x1b1c35885c513ea 0x5b425e86c51136) (w 0x1eea0f7c01b0a06 0x17144128af7040a 0x168a0fcc03b052a 0xf9427f82190462)) (q (w 0x1b2420f84bb0682 0x7e4385870f0d62 0x17ec2b987b707ee 0x140c0f787c10012) (w 0x6c01d82950526 0x1f044cc87b483df 0x7e600d803b052a 0x97c15d820d03a9)))))) (q (q (q (q (q (w 0xde407d895b0fba 0x172c15f845108a6 0x287c5bc87f683ab 0x2dd2118c5c5072e) (w 0x204332823502c2 0x8c446c84d30472 0x1b1434281d507e2 0x16742cd83e50976)) (q (w 0x17ec14985c70a7a 0x7bc0fc8aa90ae6 0x20020eac5030076 0x7543f98239104a) (w 0x7e400485fb1552 0x81440a41d583de 0x226c45088250fc6 0x7540b684bd0d8a))) (q (q (w 0x75600d81ef03f2 0xa4c04189b70ff9 0x120c00d85c50076 0x95420341ef83aa) (w 0x17c1d841f98fc6 0x1354377821b0422 0x64c4ca8b9909a6 0x10744ff81f904be)) (q (w 0x1f040f7816d019a 0xa1c0ea84830dd6 0x171401d82950526 0xf241c1401b8036) (w 0xc04c845703fe 0x2d404d80568007 0x4a41d3860d0c72 0x172c2e384030412)))) (q (q (q (w 0x15e44d889107e2 0x4a63cb80090f55 0x64e1be855d0a3d 0x75619a84cb0bc1) (w 0x13f20f7c0b30809 0x1fea102c42b02be 0x111c46442118776 0x120c1f28b048437)) (q (w 0xa4c01789b712d2 0x10e42e087bf1036 0x89437a42318422 0x89621c82cf050a) (w 0x19b454886df0d11 0x6a4312824b0906 0xed44ae42358fa2 0x1bd405f824b882e))) (q (q (w 0x97c142875d044a 0x203421c84bf046a 0x140c11842258422 0x72112c8ad044a) (w 0x142c11283670106 0x20e1128367003a 0x253201dc2930075 0x3843654225887a)) (q (w 0x86c58186ca81c3 0x2dd41f282e9091e 0x24c56c837516ee 0xf401b850f0886) (w 0x8c60088013001e 0x8d60668b071499 0x1bdc11a83e916ed 0x44009800f0462))))) (q (q (q (q (w 0xf401b82248517 0x143c0088013001e 0xa5c2cc8374844b 0xa2c36584490b86) (w 0x1e54118822516ea 0x4c007803d006e 0x2532118c50f0022 0x3c01e80370a1e)) (q (w 0x1ab2145c0110026 0x243cc8297890a 0x1124365823516ee 0x3c37b83ef0516) (w 0x8d65ba80110026 0x1c64358814501c1 0x2ddc5ba8231081e 0x3c11a80370126))) (q (q (w 0x1dda070c0130022 0x516231841517d6 0x104456e83210d95 0x440078037135e) (w 0x5145e142318026 0x38435c81350462 0xdcc5bb8305067a 0x80c11a84430126)) (q (w 0xf401b850f16ea 0xde0088013001e 0x3c01b8ad90449 0x13a4007c0130022) (w 0x4e40c088388023 0x84c4dd806100da 0x176c1dc825f15aa 0x1a2009c2d10bb2)))) (q (q (q (w 0x28c5a7403780b6 0xdc515806113be 0x176c1dc825f002a 0x9d201ec2d10bb2) (w 0xf4009800908da 0x4e2fe82d10bb6 0x1eec40083f70d59 0x16e21e842e807b)) (q (w 0x17ca034c07f0609 0x1b619585f107c2 0x3862f0822d0bc9 0x4d625784ad0021) (w 0x2a220a2c6790e09 0x224c507418187e2 0x8961bf84508427 0x12bc1a880910021))) (q (q (w 0x134c4f84091895a 0x1f6c36887b8845b 0x8d626986b68463 0x9d62bb85750021) (w 0x13e2085c10b08cd 0x1dc008428b8a4e 0x252203ac07500f2 0xd4421a407782c2)) (q (w 0xebc596828a80f3 0x199427e428b89a6 0x87610e819c8653 0x205c40c88f70fbd) (w 0xcc619d836c8657 0x178a1adca870b8d 0x1f8a178c56705e2 0xdb640787d312c2))))))))) (q (q (q (q (q (q (q (q (w 0x213c03a439791aa 0xbe400843a7921a 0x56418243af85f6 0x105a1ddc2bb056a) (w 0x9ac20a83c3876a 0x1214390426b859e 0x2ce21e4c41f0846 0x31c08e84390946)) (q (w 0x10ba203c0a3025a 0x1046256896f0b6e 0xeec0ac87a50022 0xc1220fc2b50576) (w 0x16a208c07d0822 0xadc208801102c2 0x136403a80a10146 0x1d4c0f982770b62))) (q (q (w 0x4202dc25f083e 0xad415d8159080e 0x16c13882730ea6 0xa143b2405b84be) (w 0x31c21c875d10d6 0xad43d282f90146 0x101e12f855703e2 0x3a402f839513f5)) (q (w 0x10c40ce821d09b2 0x1fc12f82850b62 0x27ec35f839481d3 0x87426c843900be) (w 0xa142d880e9033a 0x1e94203827704e6 0x7c42ab82b50482 0x16e02d825f00fe)))) (q (q (q (w 0x3a612a8a9713f9 0x188210ec25f0575 0x1a2120c6050666 0x15c4008406980fa) (w 0x99c03a43338ade 0xf861f0820284cf 0x1d205ec0bd00e9 0x167a203c26104c6)) (q (w 0x3040a3441184a2 0x61e0c38b98828f 0x7f62ed81fd0bb1 0x17c1d9893707a9) (w 0x175c2ec8a9b0bfa 0x24cc01b43b38bfa 0x19c41cb40379492 0x94c31885ad0e32))) (q (q (w 0xe5e4ff81e7006e 0xe5a0e6c1cd0fe1 0xe5e01c893f087a 0xf2419783410479) (w 0x194453481251716 0x16b432786710c2e 0x1fa2092c93f04a6 0x98c03a812501e6)) (q (w 0xdc1cc85af04c2 0x177c4cc806d06be 0x4c49b88e1072e 0x152402788b30aa6) (w 0xecc2aa89bb1086 0x17f42dd85bd050e 0x13e0b085f0806f 0x44101857b10c1))))) (q (q (q (q (w 0x17c40b085ee81e7 0x2b60568074824b 0xde2fe803716c9 0xda11ec4890fcd) (w 0xb7c07440378a1e 0x584036820284c3 0x18aa040c0811356 0x160c008426386fa)) (q (w 0x12b459043978b02 0x130438389428767 0x107e17d80108793 0x13fa210c3550ead) (w 0x10e4456442384ea 0x115e22189808857 0x11f2240c0c304d1 0x104c20a8b8d067a))) (q (q (w 0x35c5b8447d96a6 0x176c23b8a2a81af 0x21044dd85d6891b 0xeea169c48d05a6) (w 0x5ac539449180f6 0x2314188830f079e 0x257c30c8a571252 0x172c38587110da6)) (q (w 0xc3e26381a90512 0x99a1e7c4470b81 0x43c03a426584ca 0x268c3ae8074821f) (w 0x1f5444c87b284cf 0x230400744a58fde 0xba440d44a9826a 0xa5e1fb82968957)))) (q (q (q (w 0x47200ac0150239 0x25403a4017802e 0x28e0518074812b 0x1d208cc11900e9) (w 0x2ec03a40b98172 0x44e08980748177 0x1d2086c10d00e9 0x15f44ad4075817e)) (q (w 0xe601d8038817f 0x1a3208ec56b0459 0x133c0c9422d8226 0x6f619081bc8327) (w 0x12c626a84d70141 0x15e44880571585 0x1f5a0b3c49502cd 0x122424287e31332))) (q (q (w 0xf9c34f864c8967 0x1d5425d8105077e 0x114c22880990242 0x2b0c20183370966) (w 0x1c3c35386790d92 0x1f541f8870b0e0a 0x4140358382896f 0xfc422984510006)) (q (w 0x22fc24e87e28007 0x1b1438b85bf0042 0x191c34880030d0a 0x209456485cd0c3e) (w 0x1e345018335096e 0x100c56184010e62 0x8601b87e107e2 0xe841df820910bd)))))) (q (q (q (q (q (w 0x114425d85cb0b8e 0x19e4362870b136a 0x8435188910d4e 0x1cc43c6801b0fb6) (w 0x861f880370fc2 0x101456580b30c45 0x1a9c32b803f1406 0x12cc2df406b851e)) (q (w 0x6a403586c70e16 0x1e343b182950f62 0x1f0c1f884c70e62 0x1f643ea87db0526) (w 0x16f2059c037003a 0x2ce05985fb0a1e 0x821dfc50f11b5 0x1f6405987e30912))) (q (q (w 0x2352010c7d5003a 0x1c6c059c2831442 0x127637086df0ce2 0x120c064858d11a9) (w 0x23141a08a910862 0x17041438345093a 0x1f0c0d4850f0872 0x843f187db0856)) (q (w 0x2354144858c8857 0x1f6c0d487e3068a 0x10ac56087d6893b 0xc843d844b38fc6) (w 0x231210dc7d70436 0x2d7c06880cf111e 0x19ac4af81a7093a 0x1f8c24787310f1a)))) (q (q (q (w 0x12cc3ed81a90fae 0x1f8c010821b0f86 0x9ec07740d18856 0x24c010421b891a) (w 0x12d403a402181a2 0x1f8400d802081a3 0x8e40404021806e 0x8e61a08acc8103)) (q (w 0x1e2a028c49f00a1 0x9ee25d84bd074a 0x1faa215c53f0f75 0x14fc3fb448d8a7e) (w 0x36406b8328893b 0x4206bc431085a 0x20fa194c4a70946 0xa541e743dd87ba))) (q (q (w 0x171400d8738879f 0x123c242817e893f 0x26c41d984a882ff 0xd2c19844a98bf6) (w 0x120614884808663 0x25ac24e817f0d59 0x100400e831d07e2 0x171439c85fb093e)) (q (w 0x12f44a786c282ff 0x74123831c8967 0x5fc193849f0802 0x12720bfc5c50e72) (w 0x123404983270642 0x91e2e2873902fe 0x1ce404984b3064d 0x110c0e5449d8b8a))))) (q (q (q (q (w 0x1274244831d0906 0xc9c071816d048e 0x1ce40bf848d0126 0x143c4b3417f8b8a) (w 0x5fc21581cb8892 0x17ca0bfc5c50e72 0xc762bc8247883e 0x17bc2f882f90269)) (q (w 0x119c35d8118864f 0x3541c5854b08d6 0x126c316441f97d6 0x15ac29a442b892e) (w 0xb7444b83a6891b 0x1d224bc41f01aa 0x65a24dc4d509ae 0x16bc26b84d500ea))) (q (q (w 0x116e22d8a66832f 0x10a224ec0371035 0x10a603f807b0406 0x14d429c83db0729) (w 0x2ee05d841487b7 0x85c1dd871516a5 0x1a41ee83df059e 0xd5c1ba833d00fe)) (q (w 0x143c00e8443153e 0x78c08b8010842f 0x2fa415a82b708fa 0xa0c4cd866e856b) (w 0xfac16782b505ba 0x7e410b83e507da 0x103400e8443006e 0xbc3e0816d019a)))) (q (q (q (w 0x1f4c144880f0352 0x16a066c1cb0ffa 0x20942e58815057e 0x4c40d806b0e16) (w 0x740e682610042 0x1eac3a887810fe2 0xa2406683bf0f82 0x203c26387d30352)) (q (w 0x1b6c40f837280d7 0x1d1c2878611065e 0x206c21e84c702fe 0x85e135805a839b) (w 0x10f40098981039a 0x6a406683bf005e 0x1ae035880f0fa6 0xefc03586270939))) (q (q (w 0x203c3e98289019a 0x57c0e580a880d7 0xd0421e89210862 0x72c01b81f88153) (w 0x19b436f84f50152 0x1ac12f836d0352 0x1ae3e9880f098e 0x206a054c23f080d)) (q (w 0x1ae03580370036 0x299a066c2650b61 0x24ec19784bb12ca 0x7e64f387e4839b) (w 0x69c2b382eb1161 0x42c1c980ac834f 0x1142085c13b026e 0x8fe1a383c7079a))))))) (q (q (q (q (q (q (w 0x12135c48b0ea9 0x10fc1b7837706a2 0xad63ae8074800b 0x20a21abc4d30919) (w 0x10d21b6c7790e92 0x74206436f814e 0x110c21e84490072 0xdcc456806a86e7)) (q (w 0x9e01384bc80d7 0x105a1b9c4d30b69 0x8bc12843758676 0x8be29a859d01da) (w 0x94601b801b0f4d 0x1e9a1bbc0c90159 0x9443d143bf806e 0xc0e181878484a3))) (q (q (w 0x1e6c044808501a5 0x19c023804b04a2 0x195c03180650092 0x27941f040478d02) (w 0x12a42fd85f30be2 0x1e3412f82e90f56 0x2fbc15f82c505ba 0xc0a023c047062e)) (q (w 0xefc0238287051e 0x123c09440478f46 0x4340304049890a 0x11c0c487888097) (w 0x11c3c482930f46 0x2ec43c440638f46 0x11e3c287a3008e 0x22c1fb80490791)))) (q (q (q (w 0x11c0318793010e 0x18c19087928093 0x11e0248129008e 0x200a024c6970705) (w 0xe240304063806e 0x7cc0f581130212 0x19e08780ac80cb 0x1aca042c257036d)) (q (w 0xcc0188035098e 0x1092043c76d07ee 0x1e042478031006a 0x243c08b070012) (w 0x107c3ba4087810e 0x12243b6801d1206 0x178c2f0802105ba 0x1b6c36f871b105e))) (q (q (w 0x13bc019803509ee 0x22601b877d098e 0x1d4235872716a5 0x22e00e84970232) (w 0x1364045840f0ed9 0x97c27782850b62 0x22c45087628117 0x1b6c36f889b0e36)) (q (w 0x231401b877d0f02 0xd4044855b0eea 0x1de42fd87810066 0xba42548780806b) (w 0xa0414182550042 0x19c40198031051a 0x1da43bc88e30eb6 0x1b843af8035010e))))) (q (q (q (q (w 0x1de401a82ed178a 0xc626380870ed2 0x1df4018801b0ee1 0x10fc06b4031806e) (w 0xc43bc403386a2 0x111406183748063 0x48c04e4035880e 0x36a043c2a1054e)) (q (w 0x1f7a044c4d509ae 0x2a540fe408b84aa 0x23f43e740d385a2 0x56c1f040d78fbe) (w 0x202a084c5f1057a 0x35e40584c701ae 0x68a087c6d31111 0x11442a386530e1e))) (q (q (w 0xd0c5f9838306b6 0x11c01884c70932 0x116c0ea86ae8247 0x1a5c091884514ce) (w 0x272c07080510c1e 0xc40ca84990bca 0x11c4154051808e 0x4a6023861e8247)) (q (w 0x188a0d1c0470c41 0x11c02641b7808e 0x756023860c809b 0x7ce02380310c51) (w 0x94601880470c59 0xa060188047104d 0x1822146c0310c01 0x11c50b42ed8062)))) (q (q (q (w 0xc448043038062 0xc43024317808e 0x11c0188a4086eb 0xefe0188a228713) (w 0x22e21e4c0311495 0xf2a1e6c031008e 0x2d621e5c031008e 0x11c58d43dd808e)) (q (w 0x11c018897487bf 0x11c01880fc881b 0xc40238ab481fb 0xc40238a06883f) (w 0x11c01889c0884b 0xc4023823a8863 0x8e01880228477 0x11201fc031007d))) (q (q (w 0x502022c031008e 0x26f20a0c0470062 0x90222dc031008e 0x5ba120c0470062) (w 0x11c02b416f808e 0x11c018830e80af 0x11c0188262861f 0xc4023827a84c7)) (q (w 0xc4023842a84f7 0x11e023836c8857 0x4a2018c0310109 0xa34094408583e6) (w 0x8c611887f4851b 0x732024c04d0091 0x2954094404d8d92 0x200a0b4c16b02d2)))))) (q (q (q (q (q (w 0x1fe45ce84850012 0xdb604586f0839b 0xb3c0f581190439 0x464233447d81aa) (w 0x3d40858060891b 0x45c15b8a930716 0xaf44a0822c81eb 0x1f40df8161022e)) (q (w 0x3d452d410b84ca 0x9940b0815f06d2 0xb3424840f58216 0x24132810b03d6) (w 0x3d608b80f5164a 0x152085c17f0b8d 0x2d4c0f58bd7043e 0x46c1c984d914b6))) (q (q (w 0x2464234405581ea 0x15412f865902c2 0x1ec08b80f50032 0x1d042ad874480ab) (w 0x111420d40f58ea2 0x87e4d98082837f 0x120c244891b1005 0x4423285f2845b)) (q (w 0x5bc15143698406 0x105603a841482df 0x104213cc29104f1 0x2c9a232c07f0af2) (w 0x174c13c4497895a 0x98a24ec0c31376 0x1a44094426385c2 0x14142ba820485c3)))) (q (q (q (w 0x81626689b71106 0x4e609c82d904e5 0xb6603f807b0405 0x17ba24fc9250fcd) (w 0xc7601089b1063a 0xa4c2638847128d 0x10f44ff840103ce 0xec3ff443d915a)) (q (w 0x3221ec3e9087a 0x6243f9400d8d62 0x36149800d0313 0x24dc2fb876f00d5) (w 0x4c010800d0e32 0x24da006c43d100a 0x201420e89ff0bee 0xa4c0c4800d087a))) (q (q (w 0x62619087f2801b 0x360068bb10f6d 0x360068b010fcd 0x13635386b10099) (w 0x38c05a85ab0811 0x18dc4248b5f08b6 0x1a9c335802900b6 0x1c6438b8021036e)) (q (w 0x11415f82c50596 0x156c2b2830f1002 0x208c0d3806f17e6 0xa2401c87ff098e) (w 0x343e4873d05d2 0xa603588050802 0xe43ff83df11a9 0x100403588050e7a))))) (q (q (q (q (w 0x18c01487f313fe 0x342b487c88053 0x85c0c487b6808b 0x342218457052a) (w 0x6c3ff80451002 0xa43f38063100a 0xdac3e4402980d6 0x20140148021001a)) (q (w 0x1eda014c06b00c6 0x2e2014c0290396 0x31c0968015002e 0x9c43a9821d0922) (w 0x2012022c25f04e6 0x2732031c0370036 0x2a0424f40e38bda 0xc7425484830fe6))) (q (q (w 0x16ec3db80e30042 0x17ec00687c911c2 0x1ffc01b88050052 0x1202006c50f00c6) (w 0xa60218291028e 0xda2031c20f1375 0x17cc2f782fb0af2 0x1ac004800c81c7)) (q (w 0x1fdc096c48f090a 0x69e4c486be8313 0x1fd210bc12d0f8d 0x2ea4550412d825a) (w 0x1ac174801b173e 0xa4e49b82170012 0x1bac096835d12c1 0x841628937042e)))) (q (q (q (w 0x120c14989ff01c6 0xa4e29e8ad2825b 0x1ea43c783570cd2 0x134c11a80ed033e) (w 0xa4c2ce40ed8536 0x1bf44b082450cd2 0x143c14480ed173e 0x62446c82c500d6)) (q (w 0x85a076c483025a 0x1c5a076c0ed126e 0x3b42ac830d14a6 0x120c46c806b0536) (w 0x82076c12d0312 0x23644ff80ed034e 0x120c287812d0312 0x17c37f847c81db))) (q (q (w 0x1542418bf10666 0x6240e78aa0825b 0x1ac17486bf025a 0x6c5cf412d8012) (w 0x4b6004806b025a 0x85c00d8bdb173d 0x4b4010800900d6 0x4b4580801c825b)) (q (w 0x17ec4ff412d8036 0x17d2076c12d01da 0x13644ca412d85b2 0x2414b800c8313) (w 0xe5429b41a78ff6 0x25ac0d387be839f 0xd9a0d3c5fb117e 0x69c10f8439003a)))))))) (q (q (q (q (q (q (w 0x87e28783ce842f 0x260a03ac1f500e9 0x4a2149c3c503e6 0x69c108430d883e) (w 0x69c0414211843e 0x20e108821f0872 0x1a9c202812108a5 0x84638b86850e32)) (q (w 0x1c7210fc3371275 0x1efa026c719009a 0x13425e844901ca 0x1b2438c80830fde) (w 0x236c10b404d8e3a 0x12ac46140e58a1e 0x4bc07287fb009a 0x69c00e850f1036))) (q (q (w 0x69c04180390106 0x20e0998172809b 0x15a01cc4010071 0x1b2443c84bd02da) (w 0x1c6438b871d0d4e 0x7ac063883881cb 0x97c16e8301056e 0x122407285e5071a)) (q (w 0x1ac2e582bf0216 0x100401c801d001a 0x11614a8044825f 0x8458a81cb025d) (w 0x100400e800d0912 0x12244c7803900d6 0x100401c801d001a 0x484082401d80d6)))) (q (q (q (w 0x61c5c140398132 0x13ec36c85b0825f 0x17ec51f412d825a 0x4bc27d4133803a) (w 0x4b62be84d3025a 0xe8c01e81410f5d 0xb044a28a310132 0x1b24202840308a6)) (q (w 0x1c3c36986a70cf2 0x4b4085870b0e0a 0x74004800d07e2 0xec2c2813301da) (w 0x4d4123403b8a12 0x86201ec98b0766 0x143c07983e107d6 0x4b62fd898b01c6))) (q (q (w 0x8c453484cf0e45 0x1f343a7866b070a 0x1b402780f2825f 0x4bc46c856d0bf6) (w 0x22fc1f4803b0042 0x742fd896b01da 0x6447a8370809f 0xf542b681f7076e)) (q (w 0xb342f8810907da 0x4b44f28161059e 0x13c12f80e31316 0x22fc287896b005e) (w 0xec00e85fb07d2 0xee04b827e803b 0x1a52027c0310d39 0x5ac4bf406d85da))))) (q (q (q (q (w 0x38e1bd8450812f 0x9f2079c0d5074d 0x2212084c1ad05ca 0xa443a9412d86a2) (w 0x7f42ea80d31492 0x24168825f1262 0xaa42ec40d396ca 0x152442c83d90a6e)) (q (w 0xbec17c80110af2 0x297c1318450825f 0x193c3188653062e 0x50631883168267) (w 0x131444d868515fd 0x126c2d841738b4e 0x6bc2038266830f 0x143427c84fb069a))) (q (q (w 0x1bc20d3c57d09a6 0x6be19a84e10062 0x1eb20fbc2e70501 0x12a014c4450052) (w 0x1940088387073e 0xf6a025c1f103d6 0x67c052406597ca 0xb144c689f70542)) (q (w 0x17e444e40a584aa 0xf5c1b7821c83fb 0x136c26c853107b2 0x17e409785f0842f) (w 0x1b41c0412f8ada 0x8660618bb680db 0x9c00f830b0381 0x81c10484ea803f)))) (q (q (q (w 0xfd405a863903aa 0x22d4201840b0b4e 0x17e406941c19122 0xee04d803a81a7) (w 0x1722006c00d1005 0x68c33d420789b6 0x88612782208413 0x8c61bf837b0519)) (q (w 0x1f7a123c06b1031 0x4c02642638042 0x43415d427d803a 0xb0213fc4d90a52) (w 0x1c3c35886c90ece 0x1d0c160428d8e16 0x1c6438e86b10d92 0xbee01b804c8583))) (q (q (w 0x106205dc4470175 0x87416783ad0756 0xe5c55e43018a62 0x14dc5a582ce8617) (w 0xaa441c430f843a 0xc04185830f03d6 0x265406880ad02ba 0xaa612f875d050a)) (q (w 0x2ea125c4390495 0x92c06f84470786 0xb4e2fb82d28603 0xe5419183ad0831) (w 0x2d2c5a68060861f 0xc2c155830f0a6e 0x464051810d02b2 0xac4157875d050a)))))) (q (q (q (q (q (w 0x2d2c29b42ab8552 0x464155847f070e 0x5641858a29021a 0xa14157875d0146) (w 0x73a155c2a90562 0xb4c2a7847500d2 0x4341858a290556 0x1d7414281190146)) (q (w 0xaa415782b102b2 0x278423f8a28821b 0x195408680610b5e 0x4345148adf00c2) (w 0xee41d6853682b3 0xaf20acca2902b2 0x56412f875d0146 0xaf20acc10d107a))) (q (q (w 0x9920e7c75d0232 0x5640e785af0a76 0x1d720acc10d107a 0xf64389848d0566) (w 0x1545f88b530022 0x20e202ac1f103d6 0x1d740f580a3055a 0x28e0ac810d107a)) (q (w 0x1f406883010159 0xadc09d80610eba 0x20f40ac81eb0146 0x20f415a407d821a) (w 0xa342e541cf821a 0x9bc07685f500d6 0x2b412580c91632 0x13403e800f039e)))) (q (q (q (w 0x7ac09d89bb00c2 0x56402a800d03e2 0xadc15f883d0eba 0x2352007c10d0146) (w 0x57c2fa806b0582 0x3c05d80c901be 0x56402a800d0eba 0x134076810d107a)) (q (w 0x34405640558872 0x20f43ae80a300aa 0x3c20a8013021a 0x97c086883d0eba) (w 0x99429680cc801f 0x156007810d0312 0x1540c481130665 0x9fa007c00f050a))) (q (q (w 0x11402d40558b5e 0x1eca022c00f0d7e 0x1b240228b0b128a 0x226c2e582bf0e3a) (w 0x1ac11e88d50e2e 0x13400e800f0d7e 0xf1c21340458026 0x41418c80cf0706)) (q (w 0x1a44139813f0172 0x4a414a83050c8e 0xe843d982b70aae 0x114c22881bd01f6) (w 0x1140f384b50fca 0xafc16482cb04be 0x1ac444d86850b96 0x110446a87190e2e))))) (q (q (w 0x145c14d806b047a 0x3c39a86bf001a 0x116009804d003a 0x62405c8bb10e11) (w 0x1ecc12f84b5052a 0x79c07687e50d5a 0x4c026801d0d7e 0x904140400f801e)) (q (w 0x114254800e80b7 0x6e00d804c801f 0x2c245f140458026 0x7402284a900d6) (w 0x1f60078037009a 0x12a403582e911bd 0xdc026800f02fe 0x147)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,3858478138927570461853956096910640642932310037),(2,74961481458399575863926920),(3,3763473600043745951748),(4,2089179),(5,562984042308763680),(6,1785946),(7,16712032443),(8,13825851550),(9,16980582587),(10,981874339568910491),(11,981891931754954907),(13,16913473767),(14,16711131221),(15,58492847437103420534249494764778192920),(16,16711630906),(17,3136320315491635994658),(18,38387342839918694645800982),(19,193536595689504),(20,14295572633),(21,572025876112670745),(22,121510263562434),(23,11275534473),(24,218257487716356),(25,127558852731033),(26,14295654553),(27,2072825),(28,1270046982769172501),(29,1396149973103583251),(30,140754602877115),(31,15533946492997283233796),(32,1459212463857246274),(34,16711999675),(35,74956278805445373977673746),(36,262466865186226009010262474756),(37,8670884048183659610267),(38,16913473660),(39,185272138883076),(40,7748194943147648890649420797460484),(41,128654538793125),(42,71637525804301904147398813),(43,15385147557460670873604),(44,1139541563380875466),(45,1582198798714522067731425513324548),(48,13691617436),(49,1139532216055193765),(50,584378731273512067415091404956),(51,66195846762331351272308884),(52,17047347391),(53,17047691390),(54,222852783929093840212819329028),(55,69826371182633),(56,1369127825113989160),(57,106395655219750747506909202),(58,127007888785557),(59,118210789105823),(60,127008492937366),(62,136903627800763),(64,1153061708111863994),(65,10805772437),(66,23576857594774246886965252),(67,777511577262194832877031866391),(68,1040456322922045591),(69,16644522035),(70,210015244443679),(71,572025879535271996),(72,9408911461311745548457),(73,17114800341),(74,13020446739),(75,68725785460765),(78,1270064574820999191),(80,106663500767381),(81,136903627595886),(82,53175489275606943994419189389527048248),(83,106663500800151),(84,127558852436136),(85,8634112158326697738395),(86,7158138430403755819156),(89,7748648066682860368017192460419110),(90,1243008891927830546),(91,1243039678521843730),(92,106663500783765),(94,106663500816533),(95,1148547663124029642),(99,116558635663509),(104,129206912041109),(105,1148557007429001369),(106,129207314636963),(107,1117019163908702290),(109,968380583385489559),(110,8389091353),(112,210015244501039),(113,12765628835850292445261),(114,1724947383068614741),(116,3615931167705336840230),(117,539067419000905798761328439263165797466151),(118,136903559979103),(119,140754468823260),(120,66800088351750974822719645),(121,1058467972988494011),(122,1144042963648503813),(123,16644243513),(124,4685896366076507537434),(126,980472087971674499862600310788),(132,1396172513092190255),(133,25503285373),(135,231454110416932),(138,8781713157804248031390),(140,986394983572717723),(141,8670969634170376511647),(142,129208120066204),(145,31132717844411217835343876),(146,140754603065503),(147,1441185969377509405),(148,1747438439814627332),(149,3763473600044886802436),(150,140203236450470),(151,140204713009339),(153,145657137991881860197367539806970476478468),(154,140202699579566),(156,1139532214109094045),(160,17780412352524641137382975011207659524),(161,210015244001311),(162,3121499),(163,8154433759264740941960),(165,8523571232),(166,124825059142337090847719446),(167,1274534089319424018),(168,140754603065439),(169,122060220711065),(170,1441288230401974331),(171,102265051635863),(179,193522569568281),(180,27203635044604887640981508),(183,973115774359332999280623566852),(184,10805821592),(185,126039298403418815763038299),(187,1342130966160039973),(190,3947868974940936232982),(191,15704498285),(192,4612172461069321281586),(193,76170997605355808047456415),(195,127007888654485),(197,792376528107145132633334587418),(201,13355929156956256428111),(202,572013783364026447),(203,1040456322788032680),(206,94569275629730),(209,1769956437951479812),(211,140203505017001),(215,124836237972856040606441476),(217,140203505016998),(218,95668787273890),(219,1783467236833591300),(223,990909029164458132),(224,1032467685241885337651329040388),(225,69827377741884),(228,1396252239362220073),(229,2039961),(230,16644751455),(233,8670987650219764211899),(234,1805985234970443780),(240,4685954936513512472608),(246,16644907227),(247,1531270608053313561),(249,213860246470686),(250,1892515),(251,215509514051630),(252,8043744303014377939028),(254,140204712976574),(255,1558297154224300058),(256,1441182670104338464),(257,122609909481630),(258,127008761372885),(259,1071986469458370723),(260,2988723862496277135364),(261,1914088669464338473),(264,14130629348859973353501),(265,93699720981917348814872632),(266,122060220686494),(267,71032767692556661113192635),(268,959370086669688985),(269,140754468823253),(270,103366643761306),(271,186922815889485),(272,8707709974640019710116),(274,12765628835850292445251),(275,1342104577746755623),(277,193522570027088),(278,9335169511116166389855),(279,77380034168494073174573224),(280,264946674236677399775751061508),(282,129208187412646),(284,188029843759191),(285,14463832672539404501038),(287,104584111083676332833955906),(289,846774598091743380),(291,2080894),(292,11806479191216153272361),(294,12544902982691213443092),(296,217708537167902),(304,441397847418929190),(305,1523770),(306,13020651699),(307,129207784325282),(308,7969822187946138304648),(309,23623065631),(314,16040911006),(316,846771849044107412),(317,106389493939676685070073860),(318,16711639125),(320,215509513912350),(325,8744815164409612288203),(329,14093884474002095063070),(331,6107619353),(335,1396255526421463078),(348,116558433779769),(355,129205167038633),(359,13691756731),(362,139101912670395),(364,14967029935),(365,138552223965370),(368,1490733261054509060),(374,1787965338231652356),(376,1720444883556589615),(377,986400481130938538),(378,210015244632111),(379,25636626463),(381,2039932),(383,17047216314),(385,225330175238654026754770034692),(387,193520355237949),(390,314470321617926425320769159172),(400,8523538457),(402,9371999958215322099796),(403,1153061708313059515),(404,122610245099694),(405,1144052860461727854),(408,8560262145932539855043),(409,16040943774),(412,4685914397519326462002),(415,138553297895597),(418,17047175231),(419,1468220762757849154),(420,129208120066218),(425,1148545463832142019),(428,9372022453122037596330),(429,4612172458870298001482),(431,117661972283475),(432,128108004565142),(433,572004987136688190),(434,1612347497383510054),(438,1860122998028910674),(441,15772475607),(442,1769950939722170372),(443,7158138430403755802647),(452,6896229738623997239903726631813124),(465,193520355352645),(471,140201558532283),(472,112162736734356),(473,140754602877135),(477,9371792768990681874602),(479,1751946989861617668),(484,1769961388371099652),(485,1022576859755666034014544347166),(486,2804202359321729925138),(488,210015244378174),(494,31132976175410884515184644),(495,115759333264102049813536772),(499,184723389923404),(500,17114800297),(508,68726724976666),(509,1540282755445907475),(515,1589427),(518,2089330853836788865453115123843076),(519,25636626523),(520,71939794175222701240975528),(527,1751970081485447198),(528,1071984270166909123),(529,1044962120431878302),(530,225328059175747842285173432324),(532,1148544912935313583),(533,1783477685348655150),(536,940872817863775675576148656132),(537,138550948364351),(544,69827377856603),(559,4686036004055584063548),(562,77077728908584877448069288),(572,138553297944788),(584,9371792768990681841823),(587,140202162692303),(590,9482765986102764707993),(592,1860056470931521615),(594,76170148892961990068650040),(596,140204444410043),(600,127008827957397),(602,1925283),(616,1896074272699867186),(630,1049465718448644258),(632,170428262187030),(633,196819762864175),(656,13355938164705535516714),(679,139104127639708),(683,846779546229661850),(715,122608030015637),(726,237501088940082),(732,959370086669648025),(742,25502392365),(771,128657827389637),(776,27985420396),(777,1612358492768493638),(778,20871897182),(780,3547457),(781,139104060407995),(791,233103042428978),(792,231453774987314),(795,3252501),(797,3350805),(801,3449113),(803,3186971),(804,3219739),(807,235302065684530),(809,3514715),(810,1071985919098577069),(811,3449129),(813,3219755),(815,3547451),(821,3449143),(825,3383611),(826,3416379),(828,3383643),(834,3416411),(835,3252549),(840,3187019),(841,3219787),(850,217708738756684),(851,3449173),(852,2924885),(853,1058467972921188506),(854,51682885648409),(856,3449175),(858,229254751731762),(863,136903896236219),(868,3514721),(873,3449189),(874,231452902572052),(878,959364588507529369),(882,3416427),(884,3481963),(886,23958888556),(892,1044962121572966568),(893,1139528917520294041),(895,1071985918628880557),(913,4612127422873755885627),(915,918837139931873428),(916,102264782446616),(924,138555110015085),(925,208915598770235),(933,2924887),(935,11275534393),(939,1071984270166769859),(942,15772180658),(944,1157554312488698058),(951,210015244501051),(953,195720318378052),(957,1603407919570575428),(961,9150386793663459164308),(967,1396185707433099302),(974,113262516822174),(978,10403119255),(980,102266125508775),(982,14765695129),(1040,104466155413652),(1041,68726389317673),(1051,3383607),(1064,1148548761293119647),(1066,1878086265287966779),(1070,1630363545428901930),(1074,1630371791967707210),(1075,139100973129882),(1077,1121518367436087446),(1078,195720318345252),(1080,3383655),(1081,139100771614868),(1082,195721459228708),(1085,1540287703517159503),(1086,4685954936513512489010),(1088,108211478892380371997573199),(1089,127008023158934),(1092,195719982514212),(1094,3383679),(1096,3416405),(1098,210015244476475),(1100,562984042241654809),(1101,3416445),(1103,1058466323385409690),(1104,25502392379),(1108,1117021365884412015),(1113,16980484252),(1114,3416421),(1118,194072326029406),(1119,17114800281),(1121,210015244443710),(1123,196819964190790),(1125,8670965130571285889173),(1127,71939794188723605458084010),(1128,3383639),(1129,1058466323385319619),(1130,25636626526),(1131,25636626519),(1134,572025879535648827),(1135,572025879535648830),(1142,122060220801174),(1145,1612358492768493606),(1149,16644956259),(1151,14228742341),(1155,572011035054719035),(1156,193520355377177),(1157,7343049350197241128486661276581930),(1161,4685968424769855832102),(1162,140204712902846),(1174,1044943978355556433),(1175,11806488197316097802265),(1180,193520154107984),(1181,186922815889476),(1182,128656686538949),(1183,15705358435),(1186,23623090201),(1196,196819964190755),(1199,3449191),(1218,572025879535640670),(1223,69827377741883),(1224,15168004259),(1231,140204712976606),(1232,139104060408012),(1235,130857387704518),(1236,235853767696464),(1243,127008492937429),(1245,139103053717676),(1247,1414200106009714714),(1251,112161528783004),(1254,175930249535513),(1256,38387342839918694645801010),(1261,8670825501939333480623),(1263,8744810636617775857818),(1265,15906726044),(1268,7969822195093433688212),(1273,1071985916481134748),(1280,1540282755714834454),(1281,186922681647181),(1287,1396185707433099286),(1290,14130777950603501305881),(1293,23624032350),(1298,3615985224646304251963),(1299,129208187412678),(1301,1153060608599883932),(1302,195726291075108),(1304,23623090205),(1305,441399498229973042),(1306,756688306120753175),(1313,16644915299),(1315,125736255201705019729969202),(1318,1540300897388240918),(1321,27985420347),(1324,1071986469458690123),(1329,2892123),(1331,1540282755446382662),(1332,93700237486280253547135032),(1335,8634112146777865838632),(1340,193530690732126),(1345,187473309876274),(1348,563009333626552370),(1349,120960709206221),(1356,3615931166055868022806),(1357,16980213949),(1360,1720444883825385534),(1365,71939757254720105903128732),(1367,14020381282764743458941),(1369,25502392397),(1373,9408897926320587399322),(1382,188022595969094),(1392,13356519129057466269770),(1393,6288116494234483329109414275072041),(1394,20871880763),(1397,1724930340437008410),(1401,139100973129898),(1408,16711852201),(1412,16711868585),(1414,38387453497865138430525490),(1416,8560329682881567023240),(1417,13356212885382383886434),(1419,69827377856606),(1427,122060220833999),(1430,119860459299015),(1432,71939794188730202729169068),(1433,4685968447312394436646),(1435,1153051260939133103),(1438,1612347497383321641),(1440,9335124487216131555484),(1443,1135028614817333413),(1448,118211795779737),(1450,1139541563380678826),(1453,1724982023724638259),(1454,1724948480298278938),(1455,170432825466915),(1456,9150544430646607282340),(1457,1720444883825385559),(1458,17181941980),(1460,17181941973),(1462,15436439719),(1463,14094897809208229158973),(1465,1139531664554655897),(1469,8781690634858913095846),(1471,17114833109),(1472,1148544913002635438),(1475,120960709206169),(1477,1531343734435389508),(1479,17181941933),(1481,139650795888798),(1483,1720444883556876335),(1491,1062978719843868847),(1494,17047683135),(1495,23623032863),(1498,8707921652069246017699),(1499,846774597823176852),(1508,1616862092395864126),(1509,8707921659766834151599),(1513,968380583385440407),(1518,113811936993429),(1521,8634112170969873244244),(1522,1058458075168858268),(1525,1058466322647072955),(1530,9150431835157693661332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457315 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa2433487170165 0x5fc0d482e90c22 0x29bc03e8037009a 0x12a403580450146) (w 0x16a059cb09001e 0x6ec18a81270286 0xa0c37684e709ca 0x964241886b0192)) (q (w 0x291c5af824911aa 0x1844334867f0e2e 0x1f421c817f127e 0xba401b80f5009a) (w 0xa2440485610ac6 0x1140518a6f0166 0x2c2400784a900d6 0x24c58b806a80b7))) (q (q (w 0x134076800f02fe 0xbea03ec05b006e 0x1140358be3003a 0x1eca051c07d001e) (w 0x9f43f28297117e 0x1afc006805b0146 0x7e44c240a380fa 0x16c1f4806b064a)) (q (w 0x1143f580a30d7e 0x4c007804d00fa 0x28d4534400f84fa 0x8412a8ae3141e) (w 0xdc00d4013801e 0x8416f84a48037 0x116026801d001e 0xd143a786150025)))) (q (q (q (w 0x291a009c06b001e 0x134035834514a6 0x1d3c12a80370126 0x2c040e5800f0042) (w 0x3b4009400f8886 0x3c01b804d0126 0x3e00d81cb1602 0x134022801d0571)) (q (w 0x3e0e5800f006e 0x1152009c0090019 0x95454c401b884a 0x1bec1678b46803b) (w 0x2d441da82190dba 0xb340f1821c8043 0x40c07f8230806f 0x3c3a487df1022))) (q (q (w 0x74c26c8118808b 0x2b2026c329113e 0x5840ae84691196 0x136437f8aaa80b7) (w 0x14d4025853280d7 0x1f619d832c8097 0x1fe41fb81cd08a1 0x24e0078009001a)) (q (w 0x3da032c13d00c9 0xa7435a40a3801e 0x114c44d81730b96 0x82425d40ad8d0a) (w 0x860108b868167 0x2cc205dc37908a9 0x3bc54d85f1075a 0x4bc2b68b8f0bb2))))) (q (q (q (q (w 0x276a066c5490bf2 0x16c206fc1350bd6 0xb3c12f84b500aa 0x1ef202ac9e30a96) (w 0x3c40b87df1132 0x27343ef40ed8146 0x1ca421986110cfe 0x29e2076c00f01da)) (q (w 0x15407640f5801e 0x1fb2076c0cd0a7a 0xdb43e783f10052 0x1c2c382866b0392) (w 0x1f7c40585c7098e 0x2400680ed102e 0x3c02a853d019a 0x3de1fb8a8881db))) (q (q (w 0xa2c11a87a90691 0x15407680810b22 0x228202ac0090a9a 0x205c3ef8093028a) (w 0x13b45134081801e 0x8dc0c2805f165a 0x14d400481b30f52 0x15405f856d09a6)) (q (w 0xd341328266817f 0x15b410384d3134e 0x19205fc055017e 0x5b400582bf042e) (w 0xe3c1c388170f7a 0x28417e800f0e9e 0x11e41f1838f014e 0x10fc21b81710022)))) (q (q (q (w 0x241b0842d00ee 0x19609a85f505ba 0x14d203bc07705f9 0x165403284db1322) (w 0x4d42f78055019a 0xf4c23240658ada 0x4d403b85f481db 0x195407640778ada)) (q (w 0x3b602a856d0a66 0x13640508bd30f05 0xebc21a80ed0b5e 0x1540328077040e) (w 0x3c2b681350bea 0x834476859e80cb 0xebc02a85371662 0x104203bc56d0bea))) (q (q (w 0x1dc596805f0752 0x440ae80550012 0x4d42fa8065069e 0x3c06b40778ada) (w 0x5741b0807681af 0x17d4032834f0022 0x2fd2032c56d026a 0x17ac1b08bd30142)) (q (w 0xb6c1d48b370b3e 0x2f2c2d784d9072a 0x2417c8ba70466 0x15b403d8115019a) (w 0x3c032807f00aa 0x1f3c57281c880ef 0x3c40b800f0fbe 0x205a03fc0cd017e)))))) (q (q (q (q (q (w 0x1154329870f0b96 0x16bc1bc8abb01f6 0x233c29a8537057e 0x17d4241807f03e2) (w 0x24006806500ee 0x3c02a80cd0ada 0xde40a2845480cb 0xafc29b80fb0b96)) (q (w 0x4d406f81f11576 0x29e203bc009001a 0x54a03fc00f0432 0x25143de80df869e) (w 0x3b6007870f0d92 0x82425d803f0d8d 0xef426387ed07e2 0x40e0078749036e))) (q (q (w 0x190c158837701cd 0x1b1c29b80b702da 0x1fc10b80950f7a 0x99c3ae80d10432) (w 0x6dc31b81030802 0x173415f82cb0a8a 0x3407685cb0b8e 0xebc405874900ca)) (q (w 0x1dc05f82070bea 0x205c004803d04be 0x3c2b680cd00aa 0x1fc06f80a280ff) (w 0x205c03b85f5075e 0x15412f803d019a 0x4f203bc00f0ada 0x29c1c38061059e)))) (q (q (q (w 0x11e41f181710142 0xfac10a80df086a 0x17d41d7834f164e 0x214416380770906) (w 0x3342b68009040e 0xdb203bc06500aa 0x202c26387ed07e2 0x3c3ef88a10e0a)) (q (w 0x1fc014815480ff 0x1f7c45087110c32 0x3403b800f102e 0x240668065017e) (w 0x1de007880a80cb 0xfec327865308a5 0x1fe50083f7013e 0x12ec020810f0d8d))) (q (q (w 0xf340db82090d0e 0x1b141ce84ba816f 0x3462a2861106b6 0x21ea04bc2cb012d) (w 0x10405b88890e96 0x1060db8687079a 0x22842298baf0209 0x1ac444d86850d8e)) (q (w 0x1041a18acd0d5e 0x208c04b81290c8e 0x1f7a020c3f701a2 0x1fc10386af015a) (w 0x131c3a48041012a 0x7343e7800f07ee 0x1dc20088170ff2 0x1060078009001a))))) (q (q (q (q (w 0x1fe401482970f79 0x19405f8041001e 0x342b680cd00aa 0x94c55740418012) (w 0x12c1d786310e1e 0x131c1fb86bd0ca6 0x202c3fc80930102 0x64004800d102e)) (q (w 0x1364299838f06f2 0x15b40208019801e 0x2fc0328055019a 0x251453180028083) (w 0x9345c580b5066a 0xe00787ed039a 0x234436288810165 0xc351889110e2))) (q (q (w 0x18dc1318207012a 0x6dc39186470d22 0x131c04b88230252 0x643f687cf01a2) (w 0x205c40587f9039a 0x2400685170e92 0xe00785df06be 0x21ec25d85cd0411)) (q (w 0x1a9c46886c50e16 0xdc200cc6a31122 0x15c02186af0472 0x12ec4a283e50f7a) (w 0x24a025c00f0e92 0x1a1443d85cd0092 0x1b1c36286b11136 0x645c583350096)))) (q (q (q (w 0x1fb406880970a26 0x205c40587f9039a 0xd7c004800d0e92 0x24ea024c00f0bbe) (w 0x25c068832f0032 0x1fe40e687ed0092 0xc3a488171016 0x2fc032804106be)) (q (w 0x342b680cd00aa 0x3c28b85df0012 0xfbc3a480508007 0x3c001824701ca) (w 0x1b0c18385ca8013 0x179400483cb0e0a 0x91c28b80e505ee 0x822004c3ef0006))) (q (q (w 0x24ec1d184bb0782 0x1c6438e86a70d92 0x2fac16e85e506c6 0x6600787490592) (w 0x10617b80e103e5 0x474405819507be 0x1741cd838b0252 0x340e182c90032)) (q (w 0x25c4c782630012 0x1d243fc81cd07de 0x205c3f68003048e 0x7144f44009801e) (w 0x143e785a50172 0x7c0f688d3087e 0x187434d84e3065e 0xe9406a81a30382))))))) (q (q (q (q (q (q (w 0x1ef40b2830907ca 0x12f425d853d0592 0x342e385cb128a 0x39432b889b0d92) (w 0x1d2438c87170e3a 0x91c4c78263012e 0x235400787ed0006 0x16a002c003048e)) (q (w 0x440c181170236 0x2acc2188223009a 0x97c07980d5067e 0x22842e582630592) (w 0x120c00488170e92 0xc1238489001a 0x16c0084019801e 0x7e44f85570d56))) (q (q (w 0x126088806b0231 0xe2c5f582cf003d 0x35419f804908d2 0x29200fc25f01e6) (w 0x2f4c00880a305fe 0x18405e806701b6 0x118c1c58407067e 0x205c44f84690d56)) (q (w 0x3c12387df05c6 0x100c19a80468093 0x16ac12e825b0452 0x3c3ef82a3054a) (w 0x41c04c84048097 0xa82026c6490792 0x13414082290116 0xcfc0ba8061023e)))) (q (q (q (w 0x11a423180490716 0xb8c162804b01f6 0x186400f87df0656 0x1c44353866b0ce6) (w 0x1d2400c870b0e0a 0x3424a84930906 0x2400282470912 0xc2ff88170fda)) (q (w 0xcfc1794019801e 0x11a4231838b0a5e 0x1564199832b022e 0x120c244800d0032) (w 0xc12385ff000a 0x160078009102e 0x1fb2004c00f0f79 0x3c3fc4019801e))) (q (q (w 0x1260078816803f 0x2042025c00f0bfd 0x3c3a4404d801e 0x15600787ce80a3) (w 0x23ea02bc00f0531 0x3c5b0405b801e 0x1960078bac80bb 0x1ce2033c00f0391)) (q (w 0x3c521406b801e 0x11e00780468103 0x1e0a045c00f0115 0x3c1b64095801e) (w 0x2b6007822c814b 0x22a2059c00f0399 0xc2425e400f801e 0x2f6234800c816f))))) (q (q (q (q (w 0x2a2a05fc4610019 0x10dc19840cd88ea 0x36e26a8b7a81ab 0x38a06fc05f0e4d) (w 0xfc410840e187e2 0x3961c5800c81c7 0x32073c3930019 0xe4400640ed8946)) (q (w 0x40e253800c81e7 0x32086c4710019 0x45c006410f88da 0x446088800c8227) (w 0x3208ac45d0019 0x11bc006411788e6 0x476235800c8237 0x3208fc4590019))) (q (q (w 0x118c00641198232 0x36233800c824f 0x5a097c44b0731 0x112c00a40178896) (w 0x4d6225847a802b 0x108a09dc44b08fd 0x1414019413d8362 0x50e14480548067)) (q (w 0x1ad40ff825b0849 0x51634282250d0a 0x1b14135808b0265 0xafc1688263028a) (w 0x14f45bf85d90032 0x132420e80b300a2 0xfdc2fc85430a82 0x96c02241338026)))) (q (q (q (w 0x4cc035404584c6 0x1b1450d4153809a 0x98c17e8145166e 0x7c19385f1024a) (w 0x1324028853d0266 0xfc42fc85430a82 0x4962fc81510026 0x8fc212816f0d15)) (q (w 0x197c35e88c712b2 0x16b431886db066a 0x22c16e86b51466 0x12bc01e891504c6) (w 0x54c03b8011003e 0x15642bd85730af2 0x15042648051024a 0x13403585f90a86))) (q (q (w 0x62092c01307e2 0x1ac2fc812516d2 0x4ce38b8894824b 0x115408080ff0109) (w 0x2162b085630a32 0x11440ed83fd0035 0x113c153401b8a4a 0x11458641018b56)) (q (w 0x1224042404588a6 0x132400d40858d0a 0x150c04286e50d0a 0x1224028804d0a82) (w 0x11200dc125048e 0x21400d851d0202 0x132402886750d0a 0x122402685430a82)))))) (q (q (q (q (q (w 0x49412382e30536 0x6e09282470266 0x179438e86c904f5 0x116123848900a2) (w 0x3ec02282dd10cd 0x1ac00d82630a86 0x49412385630ac2 0x1b1413d4045809a)) (q (w 0x122402884550d0a 0x146412385630ac2 0x4940268543008a 0x14445e827a808b) (w 0x91c244804d0a86 0x1f2042c045024a 0xaec2d782650696 0x7c06682d5025e))) (q (q (w 0x14941fb80fb03a2 0x1a14372845108aa 0xef424485e10e2e 0x214131804d06fa) (w 0x494123804d0992 0x11403580190036 0x16e40318af280fb 0x1a430d82d104be)) (q (w 0x98c4a280090032 0xbac2f3871d0d92 0x1242031c2470912 0x97c2dc89bb041e) (w 0x98c004861b05a2 0x251411180110032 0x179c38e86c900c6 0x6c022807d05d6)))) (q (q (q (w 0x494123853d0912 0x43c30d401b80d6 0x3ec5ae85e4808b 0x18e087800d015a) (w 0x18a034c3ab1341 0x1064034826305c6 0x91c08785dd057e 0x24f45ee812680c7)) (q (w 0x165c006407d8c0e 0x28c4974085817e 0x30c15f80ad8012 0x7c461871f0c32) (w 0x98c1718103019b 0x28c50a4101848e 0x80c21d800911aa 0x91c24183d90202))) (q (q (w 0x1d2080c263057e 0x55c066843506aa 0x1f42098101024e 0x17740318137010a) (w 0x91c13182e3021e 0xafc07d89be80c7 0x144c2cf407584c6 0xa3c12283e500aa)) (q (w 0x5b4497831303c2 0xb642c484450012 0x1dc550871f0c32 0x120c12382e3009a) (w 0x33421d80ac819b 0x104c03a812707b2 0x19d415f808500fa 0x2a8438f86190e2e))))) (q (q (q (q (w 0x98c171804d00ee 0x56c0554075848e 0x106403480bf001a 0x1774022806300ea) (w 0x49429e801b021e 0x22a00dc06b0032 0x1b2451840458536 0x17a41df871d0252)) (q (w 0x3e2031c051161a 0xbb409480fd0586 0x1441fa83f3077e 0x15842b1851b120e) (w 0x12f2031c2ef00c6 0x19d436482a702d2 0xfc43b787170e3a 0x241c00082ef00a2))) (q (q (w 0x1504264806303b6 0x42000c2470a86 0x2031c10301da 0x134092801b008a) (w 0x2a6c12180608003 0x49c04a8117021a 0x7d45e980a70962 0x1e4034c5b109aa)) (q (w 0x5f41fa804680eb 0x1540a180e90446 0x36c283819f036a 0xd5418c84c90eae) (w 0x28c33584f080fb 0x9d42f180d90e32 0x10d4064807d0ab2 0x7d403a840706aa)))) (q (q (q (w 0x122424984950906 0x21612382e30166 0xa8448582c305c1 0x7640ed8046814f) (w 0x19d437283f5014e 0x1c6438b863109a2 0x21403b800f1542 0x134264805105c6)) (q (w 0x124c24a8489008a 0x150c2a08001048e 0x6c026812500d6 0x12c403180788003) (w 0x18408c80df006e 0x16c408b810d09aa 0xde30d825f03ea 0x1ac00082630a7a))) (q (q (w 0x28c418685e0808b 0x18c43638719011a 0x11400f80b307de 0x150c2a084c900a2) (w 0x6c0268125048e 0x4140a485e8808b 0x11440ff85190132 0xfc431886bd0e32)) (q (w 0x7fc09081d50c9a 0x14420286310d7a 0x12242a185410992 0x132454183f1048e) (w 0x134092804507e2 0x21f2022c0010036 0x184a046c48907e2 0x132442e890b063e)))))))) (q (q (q (q (q (q (q (w 0x23ca04cc2810d26 0x196c04c81dd02f2 0x1b9c04682eb0502 0x132435a86db0c62) (w 0x3c43e8493092a 0x2a84123804d00ee 0x150c26486310e32 0x1dc000801b009a)) (q (w 0x2660928247008a 0x1441ee8bc911e5 0x2ae24a8b32814f 0x2ac0d582ed01d5) (w 0x12542f487170dca 0x2342a18051014e 0x2361f983f50992 0x89c42e83c70c25))) (q (q (w 0x1440d582ed0cba 0xfd40078077009a 0x1b94599824707e6 0x17a438c871712be) (w 0x1342a1808d0926 0x11400780770002 0x6c04c8125048e 0x1242022c12500ca)) (q (w 0xa0203dc07b00a6 0x2d6c046c2f707a2 0x2e4111831906ea 0x14410781990776) (w 0x94c1398271048e 0x14a04cc25904ae 0x2e2053c21d0aae 0x1840868017002a)))) (q (q (q (w 0x1ec05380c70132 0x94c13882730272 0x6c02280650802 0x14f430d82d1024a) (w 0x5e000826300d6 0x5ac38e86c9004d 0xdd434e81b7011a 0x4d408c83190062)) (q (w 0x1004028819d00be 0x9e12c82570262 0x664018c10d00c1 0x9a00ac131002a) (w 0x20840cd83050446 0x2bac2074027848e 0x9c030810d0912 0x5409880fb048e))) (q (q (w 0x94c136807b014e 0x23200ac26305a2 0x7a013c5e30ac6 0x230c2078077006e) (w 0x16ac36a87191542 0x5443980af0a7a 0x98c123861b002e 0x6c000804500ca)) (q (w 0x15042a1806b024a 0x102000c53d009a 0x244a00ac88d0942 0x2cc4e840178286) (w 0x6a400b401b803e 0x5e02a85df00ca 0x14ca020c0e5017d 0x3dc00f404581e6))))) (q (q (q (q (w 0x1ae072806080bf 0x14ca03dc5330caa 0x15fc022406b80d6 0x2154006404589a6) (w 0x39c26c8532811b 0x2644f981188133 0x3cc05f40a78222 0x2e042c380908157)) (q (w 0xb940fb4091936e 0x3362458280815b 0x50a06cc2d704f1 0x6fa06dc0a30052) (w 0xcbc3b940e9867a 0x22cc062841901d7 0x5b418882bf0bba 0x40268b870012))) (q (q (w 0x1c7c30c87190da6 0xc843d68008818b 0x179406d80c5003e 0x220a076c2e90906) (w 0x2a8409380770f4a 0xba402680c5081e 0x31607680db170e 0x3a606180e91341)) (q (w 0x31400f83210012 0x106c0c78a2c81db 0x174401a84450b72 0x30c0008b6501da) (w 0x1c6436983210012 0xd6062801f11ae 0x1c74364848901e9 0x31601a810f081e)))) (q (q (q (w 0x13406280eb16a1 0x103c38c86d30002 0x37a062c035021e 0x114c04580c301f6) (w 0xc841fb83390012 0x1c5c34280c5003e 0x43c4dd840f0912 0xd61748081006a)) (q (w 0xd601a8b7f048d 0x103c07d80e50019 0x19f433a888d0546 0x98c15f892f0cfe) (w 0x186c4d085dd0116 0x3140a5810e818b 0x152406d800902da 0x2dfc0328247006a))) (q (q (w 0x3ec05d8b54818b 0x97c0f580df06b2 0x17428280a88177 0x134c2b58b41041e) (w 0x1a1405d826300ce 0x15438c87170cd6 0x174c24e840f0912 0x3a408789bb08ee)) (q (w 0x152412380c50186 0xd601a821b16fe 0x66413b819b0129 0x22cc30d40a984ee) (w 0x29c08983328177 0x36072800d014f 0x280a035c54f00d5 0x1c418840c587e2)))))) (q (q (q (q (q (w 0x10ac0ff4071862a 0x36e19a82ed084a 0x28aa074c0650bc5 0x3bc08b810d1536) (w 0x106086804081d7 0xb44459811113bd 0x7fa01bc1f5006e 0xe634284050072)) (q (w 0xf9c05a863b0d41 0x26e25d809b06fa 0x9c4060810d138d 0xb441488bb716e6) (w 0x80427340b584be 0x132426182090a86 0xdc04282628183 0x2cc02680350032))) (q (q (w 0x12445c984fe810b 0x147c0e8855915e6 0xb4400385050a46 0x13bc028808b04ae) (w 0x64526809f04a6 0x299c1a08247006a 0x1c5c35886310dca 0xd400c88d50e32)) (q (w 0x18c2003c01f048e 0x235401b87190116 0x2040428007048e 0x2b82003c001009a) (w 0x101c05e807d06f2 0x1e406480690f4a 0x641f7801f03ea 0x124c2418065006a)))) (q (q (q (w 0x1b940198247092a 0xd400c83ef003e 0x1084203807480d3 0xf245af80550a0e) (w 0x1c5c07480270ab2 0x14424180690cd2 0x641f7801f048e 0x3d2013c065006a)) (q (w 0x235438e86c90066 0x91c01b8263004e 0x7c040804d0002 0xd400c800707de) (w 0xd0c0bd806c800f 0x280c53385210a3e 0x1c5c35386b10dca 0x2d8c0ca809f0e32))) (q (q (w 0x7c059801b004a 0x2a4018401b80a2 0xaec08880c70176 0x148416880b503a2) (w 0x18c437282530116 0x1bc38c871700aa 0x3c123803501d2 0x134040800700ee)) (q (w 0x198a012c2470002 0x42403881ab0792 0x24051816d1226 0x21b2013c5ab00a2) (w 0x98c0eb81db0046 0x18642908027016a 0x1c7c369866b0dca 0x5c03787190e2e))))) (q (q (q (q (w 0x16ac123806501d2 0x3c01280350032 0x1340038077048e 0x251404d40078002) (w 0x1b24501840508a2 0x38c35386310d0a 0x235438c87170e3a 0x641f882470912)) (q (w 0x1c0268081006a 0x5e3308070800f 0x8e1f888910071 0x2e4050808302c5) (w 0x79417f82770022 0x1ac03d81e9041e 0x268408b811f022a 0x14d407284071536))) (q (q (w 0x134c02280590132 0x9600385490ad6 0x87408b810d17c9 0x152405382d10c36) (w 0x5ac1618310804f 0x18c41ee829e8063 0x1cc1c440378cd6 0x5dc45a889109d6)) (q (w 0x41c3c782a70cd2 0xcdc51983f507ba 0x18d4324865b0252 0xbc426381f30502) (w 0x1a0436387190062 0x1840fd80370cee 0x125402089a1022e 0x152428b84830926)))) (q (q (q (w 0x19401a801900a2 0x9403b84c70116 0x91c003802704c6 0x2740c581de8063) (w 0xbb4325865d010e 0x283c0848a310356 0x19d43648619053e 0x1c7c1f983f50cd6)) (q (w 0x241c38c87170e3a 0x14428b80310bca 0x22c03280350032 0x98c0128077098e) (w 0xc61238007004e 0x2db40738761038d 0x9c411080b90b5e 0x93c06c819b176a))) (q (q (w 0x2a6c4d0811700c2 0x10201bc0eb0a92 0x23438b40398906 0x177415f80390bca) (w 0x28c01b810d01ca 0x98c01882870286 0x1c2a48025004e 0x53a012c065048e)) (q (w 0x38c20280230076 0x19ac353871707e2 0xa1c13940238e32 0x4fc2028023015e) (w 0x3ec4338557060a 0x1a143648453128a 0x1c6438b871d0d4e 0xfc420782d104be))))))) (q (q (q (q (q (q (w 0x6403282630912 0x8e0128035048e 0x131402d8a5908a1 0xfc448387170d0a) (w 0x91c00c8489112a 0x1c2a480350046 0x6bc1284007804a 0x1c01a80d28047)) (q (w 0xd4c1d78af2804b 0x2edc13880b900a6 0xa44168825f0852 0xcbc4968938804f) (w 0x1ad451983410d8a 0x9c131808b144a 0xa442868b110102 0x2cc35680090086))) (q (q (w 0x4c01a801907e2 0x1c0d3801f000e 0x1014354886c804f 0x2edc13880af031e) (w 0x641f882d104be 0xa440038013006a 0x2dc206403180ee 0x29416f81410d86)) (q (w 0x13401882630116 0x1ab400480510002 0x4c01a801907e2 0xc03b84c7000e) (w 0x7c00380b3004e 0x1ab40128008804f 0xd400c83f10166 0x960038013003e)))) (q (q (q (w 0x194c105833701b5 0x28cc0d081a5019e 0x98400e864f0c5e 0x20401282630116) (w 0x7c1f88051009a 0x1c00980350032 0xc01380550286 0x121c066401d800e)) (q (w 0x5843ce812c804b 0x17e41d981fd133e 0xf2013c01d000e 0xc6003801d0bf2) (w 0x28c058812304c1 0x9a201bc0510012 0x10fc0218291028e 0x2bc2fc8b65006e))) (q (q (w 0xcd4202826b0326 0x28cc35186c30dd2 0x22c06b80a50c5e 0x4026803104c6) (w 0xd400c801d07e2 0x1dc26380070026 0x1e0038003004e 0x2ac09381130021)) (q (w 0x9422a401180c6 0xffc1ba83030462 0x278c053401d87fa 0x2cc0e140258222) (w 0x9e00382470092 0x220c044813d00c5 0x141c10289b706a2 0x15ac282822e8063))))) (q (q (q (q (w 0x14f40bf803589a6 0xbbc10985e4806f 0x219201cc837111a 0x152c006403b8ab2) (w 0x1c024400d823a 0x106003804a807b 0x4ea002c0070009 0xbd40f94007800e)) (q (w 0xdcc0004043883e 0x12608d8060808b 0xcc0188057032d 0x46406f4031840a) (w 0xcec03083b10332 0x1eb420b811b023a 0x122025c0c3088a 0x155c10e801103d6))) (q (q (w 0x97c0068025059e 0x1340078984801b 0xaa008c03d048e 0xf400482630146) (w 0x2372012c2470052 0xf41238001001e 0x15457280668057 0x140128263007a)) (q (w 0x2fa012c2630056 0x237a015c8ff005a 0x14016c001001e 0x97c12380650042) (w 0x1ba024c03d004a 0x1dc0068053801e 0x14029405780aa 0x1dc024805500ae)))) (q (q (q (w 0xec2024c025048e 0xed4167800701e2 0x30c5c38b510042 0x1242448011000a) (w 0x1e012825f048e 0x4601e802d048d 0x194008800d0009 0x5b4123814b004a)) (q (w 0x22003c0070012 0x1c00f804b0642 0x6a006c247004a 0x7c00c83ef098e) (w 0x140268001001e 0x1dc1238007001a 0x4a400a86c2801b 0xf4028854704f6))) (q (q (w 0x2ebc149822a801f 0x3c30886c50e2e 0xfdc0ca849901a2 0x8244d4400f807a) (w 0x2e5c047871d0592 0x25c00782eb0ace 0x12641fb80d1032a 0x91c01e8051003e)) (q (w 0x1e003800d00ee 0x75c0ed81d90039 0xb7c1fc82a101fe 0x98c04580a5058a) (w 0x1c1433c8673099e 0x171c38686e90326 0x3601e805100ee 0xdec1bf804f07cd)))))) (q (q (q (q (q (w 0x1c3c364835b1212 0x3e01e80510b8e 0x1e942ac8b130579 0x3c241842f0bea) (w 0x1ba421b8497075e 0x97c00985c70e1a 0x133c318803d0012 0x1c3437481930e16)) (q (w 0x4c00680770b8e 0x3ec0a6400f807a 0x11c15e80ad0196 0x13740ba818d06ea) (w 0x1c1448483e501aa 0x1ba40c9870f0d92 0x1dc02685c70e1a 0x97c2d880010026))) (q (q (w 0x14424b83af02da 0xec2fa4011807a 0xebc0088483089a 0x1c3437484970a26) (w 0x4241fe83ff0012 0x19ac03b800f0b56 0x8405185c70e16 0x134000800d04be)) (q (w 0xf400380130006 0x2c17380468023 0x24007816d07fe 0x17418d8b51057e) (w 0x63c0c88365065e 0x21d40d484f30ef6 0x1b4c00880550286 0x1ba40c9870b12be)))) (q (q (q (w 0x97c03b85c70e1a 0xc0268001001a 0x3601e80070026 0xa411d8b3d00a9) (w 0x95c12c800906ea 0x17c14b837b06fe 0x3400f80b30126 0x19e4385895f099e)) (q (w 0x64c38786c90e0a 0x1342e3870d0dd2 0xc000801300ee 0x3601e8051000e) (w 0xd1c2af81ad09ed 0xdfc1ba868b0476 0x1c2c4af835b01c2 0x1c3c36487050cf2))) (q (q (w 0x171c38686e90326 0x60412c825707e2 0x3e01e8051099e 0x21d427980230ef5) (w 0x1c1420e800f0916 0x64c385895f0da6 0x1342e3870d0dd2 0x3400c801307e2)) (q (w 0x1c001800100ee 0x1a92007c03d00a2 0x7c10f8939007e 0x3400c83f1001e) (w 0x1a9c37486c90326 0x171c385870d0e1e 0xc02684cf0002 0x144003801300ee))))) (q (q (q (q (w 0x10ec01c4007807a 0x1cec22f87050166 0xb140208007006e 0x50c123826305c6) (w 0x36025803d0052 0x2c5c29e80350001 0x1c020800d0912 0x3601e8029048e)) (q (w 0x2a007c033000d 0x92411882cb02d6 0xdf41bf8375015a 0x17c049825904ae) (w 0xa402a8143001e 0x1c1438886790c32 0x13400080810b8e 0xf400680130006))) (q (q (w 0x1104018400380a2 0x1c190801f008a 0xf412380030012 0x61c04880948017) (w 0xa5c131801f04be 0x1c009800901ba 0x7d401e80030016 0x2dbc0134003800e)) (q (w 0x2e123801f0166 0x28c0218563002d 0x91c0dc806501d2 0x1be40158370801b) (w 0x14141a8800d005e 0x59c3888619009a 0x91c4a284930906 0x240b684c307ca)))) (q (q (q (w 0x1c3c364800b001e 0x140858705111a 0xf400380030026 0x251424380c08017) (w 0x24051816d03de 0x1341f880070066 0x186438786c90da6 0x1c2c35380c50e22)) (q (w 0x6400280010b8e 0xf4028800b0006 0x1fc0958a668013 0x7c059805f0126) (w 0x91c35886790012 0x171c220870b0e0a 0x13bc00280010102 0xc00c800b000e))) (w 0x3d00a2 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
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
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h46 h48 h50 h52 h58 h59 h60 h61 h64 h90 h100 h105 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u91 := (R u27 Z1322 27)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457315 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4135,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1069 6),Z2117,Z3317⟩,⟨(R u71 (R Z314 u69 69) 71),(R (R u27 Z1346 27) u59 59),(R Z2381 u112 112),Z3616⟩,⟨Z596,(R (R Z1583 u91 91) u96 96),(R Z2646 u123 123),Z3866⟩,⟨(R u65 Z824 65),(R Z1874 u5 5),Z2846,Z3977⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),Z1105,(R (R Z2193 u44 44) u59 59),Z3373⟩,⟨(R u65 Z396 65),(R Z1450 u61 61),Z2399,Z3696⟩,⟨(R u6 Z638 6),(R u65 Z1670 65),(R Z2722 u61 61),Z3896⟩,⟨(R u27 Z900 27),(R u6 Z1915 6),(R u120 Z2909 120),Z4006⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1156 71),Z2259,Z3433⟩,⟨(R u90 Z459 90),(R u32 Z1483 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3756⟩,⟨(R u7 Z691 7),Z1746,(R u50 Z2759 50),Z3927⟩,⟨(R Z977 u52 52),(R u7 Z1965 7),(R (R Z3102 u122 122) u123 123),Z4031⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u121 (R u90 Z1251 90) 121),(R (R Z2323 u105 105) u125 125),Z3545⟩,⟨(R Z526 u91 91),(R u32 Z1536 32),(R u50 Z2551 50),Z3792⟩,⟨(R u71 Z732 71),(R u100 Z1833 100),Z2820,Z3946⟩,⟨(R Z1028 u5 5),(R u71 Z2004 71),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4153,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1077 6),(R (R Z2142 u46 46) u58 58),Z3321⟩,⟨(R u7 (R u6 Z318 6) 7),(R u32 (R u27 Z1380 27) 32),(R u48 Z2385 48),Z3642⟩,⟨Z609,(R u32 Z1599 32),(R u100 Z2681 100),Z3875⟩,⟨(R u65 Z834 65),Z1884,Z2858,Z3981⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u7 Z1126 7),Z2201,Z3382⟩,⟨(R u65 Z408 65),Z1456,Z2422,Z3712⟩,⟨(R u6 Z650 6),(R u65 Z1682 65),Z2733,Z3902⟩,⟨(R u27 Z907 27),(R u70 Z1935 70),(R u57 Z2927 57),Z4012⟩⟩,⟨⟨(R u6 Z256 6),(R u32 Z1174 32),(R u100 Z2269 100),Z3443⟩,⟨Z474,(R u32 Z1496 32),(R u57 (R u50 Z2493 50) 57),Z3762⟩,⟨(R u7 Z700 7),(R Z1769 u36 36),(R u120 Z2781 120),(R Z3933 u60 60)⟩,⟨Z1000,(R u7 Z1973 7),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4039⟩⟩,⟨⟨(R u7 Z295 7),(R u90 Z1296 90),(R (R Z2328 u105 105) u125 125),Z3574⟩,⟨(R Z551 u44 44),(R u32 (R u27 Z1541 27) 32),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3806⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1839 100),(R Z2829 u56 56),Z3959⟩,⟨Z1037,(R u120 Z2040 120),(R (R Z3237 u59 59) u61 61),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4159 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1091 70),Z2161,Z3331⟩,⟨(R u71 (R u70 Z344 70) 71),(R u90 Z1415 90),(R u48 Z2389 48),Z3661⟩,⟨Z616,(R (R u32 Z1610 32) u64 64),(R u120 Z2691 120),Z3879⟩,⟨(R u50 Z849 50),Z1892,(R u120 Z2896 120),Z3994⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1142 71),(R (R Z2220 u105 105) u123 123),Z3388⟩,⟨Z425,Z1468,(R Z2429 u112 112),Z3719⟩,⟨(R u70 Z668 70),Z1698,Z2745,Z3911⟩,⟨Z931,(R u70 Z1944 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4018⟩⟩,⟨⟨(R u70 Z272 70),(R Z1210 u96 96),(R (R Z2297 u46 46) u61 61),Z3481⟩,⟨(R u27 Z493 27),(R u90 Z1514 90),(R u57 Z2505 57),Z3776⟩,⟨(R u71 Z717 71),(R u100 Z1780 100),Z2788,Z3937⟩,⟨Z1004,(R u7 Z1978 7),Z3199,Z4046⟩⟩,⟨⟨(R u71 Z302 71),(R (R u90 Z1317 90) u122 122),Z2363,Z3579⟩,⟨Z575,Z1549,(R (R Z2615 u52 52) u59 59),Z3833⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1848 100),(R u120 Z2836 120),Z3967⟩,⟨Z1045,(R u57 Z2070 57),(R (R Z3259 u123 123) u125 125),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4166 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1099 70),(R (R Z2168 u105 105) u122 122),Z3339⟩,⟨(R u1 Z373 1),(R (R Z1426 u91 91) u96 96),Z2394,Z3689⟩,⟨Z625,Z1640,Z2703,Z3883⟩,⟨(R u90 Z876 90),(R Z1902 u69 69),(R u120 Z2905 120),Z3998⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1150 71),Z2252,Z3417⟩,⟨(R u90 Z450 90),(R Z1478 u125 125),(R Z2433 u112 112),Z3733⟩,⟨(R u70 Z677 70),(R Z1715 u36 36),(R Z2751 u125 125),Z3919⟩,⟨Z951,(R u70 Z1951 70),Z3098,Z4026⟩⟩,⟨⟨(R u70 Z276 70),(R u57 (R u27 Z1232 27) 57),Z2304,Z3517⟩,⟨Z507,(R u90 Z1526 90),(R u121 Z2531 121),Z3784⟩,⟨(R u71 Z726 71),(R u100 Z1826 100),Z2806,Z3942⟩,⟨Z1019,(R u71 Z1999 71),(R (R Z3206 u122 122) u125 125),Z4081⟩⟩,⟨⟨(R u71 Z310 71),(R (R u90 Z1321 90) u122 122),(R Z2376 u112 112),Z3596⟩,⟨Z579,Z1575,(R Z2641 u123 123),Z3840⟩,⟨(R u1 Z804 1),Z1852,(R u120 Z2840 120),(R Z3973 u60 60)⟩,⟨(R Z1056 u69 69),(R u57 Z2078 57),(R u120 Z3292 120),(R Z4129 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4137 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1071 6),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3318⟩,⟨Z315,(R (R u27 Z1347 27) u59 59),Z2382,Z3619⟩,⟨Z599,(R Z1584 u96 96),(R u120 Z2678 120),Z3868⟩,⟨(R u65 Z828 65),(R Z1875 u5 5),Z2847,Z3978⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),Z1110,(R (R Z2194 u44 44) u59 59),Z3375⟩,⟨(R u65 Z399 65),(R Z1451 u61 61),Z2419,Z3707⟩,⟨(R u6 Z641 6),(R u65 Z1673 65),(R Z2725 u61 61),Z3898⟩,⟨Z902,(R u6 Z1918 6),(R u120 Z2910 120),(R Z4009 u60 60)⟩⟩,⟨⟨(R u100 Z187 100),Z1158,(R u100 Z2263 100),Z3434⟩,⟨(R u90 Z463 90),(R u32 Z1484 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3758⟩,⟨(R u7 Z694 7),Z1760,(R u50 Z2760 50),Z3928⟩,⟨Z989,(R u7 Z1967 7),(R Z3103 u123 123),Z4034⟩⟩,⟨⟨(R u7 Z285 7),(R u121 (R u90 Z1252 90) 121),(R (R Z2325 u105 105) u125 125),Z3546⟩,⟨Z527,(R u32 Z1538 32),(R u50 Z2560 50),Z3801⟩,⟨Z735,(R u100 Z1836 100),Z2821,Z3951⟩,⟨Z1032,Z2005,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4155 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1079,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3323⟩,⟨(R u7 (R u6 Z319 6) 7),(R u32 (R u27 Z1381 27) 32),(R u48 Z2386 48),Z3644⟩,⟨Z610,(R u32 Z1601 32),Z2682,Z3876⟩,⟨(R u65 Z835 65),Z1886,(R u120 Z2886 120),Z3982⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u7 Z1129 7),Z2214,Z3384⟩,⟨(R u65 Z411 65),Z1457,Z2424,Z3713⟩,⟨(R u70 Z661 70),(R u65 Z1685 65),Z2738,Z3903⟩,⟨(R u27 Z913 27),(R u70 Z1938 70),(R u57 Z2928 57),Z4013⟩⟩,⟨⟨(R u6 Z257 6),(R Z1186 u56 56),Z2276,Z3445⟩,⟨(R u27 Z480 27),(R u32 Z1497 32),(R u57 (R u50 Z2496 50) 57),Z3763⟩,⟨(R u7 Z704 7),(R u100 Z1774 100),(R u120 Z2782 120),(R Z3934 u60 60)⟩,⟨Z1001,(R u7 Z1974 7),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),Z4042⟩⟩,⟨⟨(R u7 Z296 7),(R u90 Z1307 90),Z2360,Z3575⟩,⟨Z562,(R u32 Z1543 32),(R (R u50 Z2566 50) u58 58),Z3823⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1841 100),(R u120 Z2833 120),Z3960⟩,⟨Z1039,(R u120 (R u100 Z2043 100) 120),Z3247,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1093 70),(R (R Z2164 u105 105) u122 122),Z3333⟩,⟨(R u71 (R u70 Z345 70) 71),(R u90 Z1416 90),(R u48 Z2390 48),Z3663⟩,⟨Z618,(R (R u32 Z1611 32) u64 64),(R u120 (R u100 Z2692 100) 120),Z3880⟩,⟨(R u50 Z858 50),Z1895,(R u120 Z2899 120),Z3995⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1144 71),(R Z2221 u123 123),Z3390⟩,⟨Z434,Z1471,(R Z2430 u112 112),Z3721⟩,⟨(R u70 Z670 70),(R u50 Z1699 50),(R Z2747 u125 125),Z3912⟩,⟨Z937,(R u70 Z1946 70),Z3095,Z4021⟩⟩,⟨⟨(R u70 Z273 70),Z1216,(R (R Z2299 u46 46) u61 61),Z3483⟩,⟨Z496,Z1516,(R u121 Z2525 121),Z3778⟩,⟨(R u71 Z720 71),Z1784,(R u120 Z2793 120),Z3938⟩,⟨Z1006,(R u71 Z1988 71),Z3200,Z4047⟩⟩,⟨⟨(R u71 Z303 71),(R (R u90 Z1318 90) u122 122),Z2365,Z3589⟩,⟨Z576,Z1550,(R (R Z2616 u52 52) u59 59),Z3835⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1849 100),(R u120 Z2837 120),Z3968⟩,⟨Z1048,(R u57 Z2072 57),(R (R Z3260 u123 123) u125 125),Z4123⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u70 Z1100 70),(R Z2169 u122 122),Z3341⟩,⟨(R u1 Z376 1),Z1428,Z2395,Z3690⟩,⟨(R Z627 u69 69),(R u1 Z1644 1),Z2704,Z3884⟩,⟨(R u90 Z882 90),Z1905,(R u120 Z2906 120),Z4003⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1152 71),Z2253,Z3420⟩,⟨Z451,(R Z1479 u125 125),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3735⟩,⟨(R u70 Z679 70),(R u100 Z1721 100),(R Z2752 u125 125),Z3920⟩,⟨Z952,Z1952,(R (R Z3099 u122 122) u123 123),Z4027⟩⟩,⟨⟨(R u70 Z277 70),(R u57 Z1234 57),Z2306,Z3519⟩,⟨Z513,(R Z1531 u96 96),(R u121 Z2532 121),Z3786⟩,⟨(R u71 Z727 71),(R u100 Z1828 100),Z2817,Z3943⟩,⟨Z1022,(R u71 Z2000 71),(R (R Z3207 u122 122) u125 125),Z4084⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1325 27),(R Z2377 u112 112),Z3613⟩,⟨Z580,Z1576,(R Z2642 u123 123),Z3841⟩,⟨(R u1 Z809 1),Z1860,(R u120 Z2841 120),(R Z3974 u60 60)⟩,⟨Z1057,(R u57 Z2080 57),(R u120 Z3295 120),Z4130⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4138,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1073 6),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3319⟩,⟨(R u7 (R u6 Z316 6) 7),(R (R u27 Z1348 27) u59 59),(R u48 Z2383 48),Z3620⟩,⟨(R Z601 u5 5),(R (R Z1585 u91 91) u96 96),(R u120 (R u100 Z2679 100) 120),Z3873⟩,⟨(R u65 Z830 65),Z1880,Z2849,Z3979⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u7 Z1120 7),(R (R Z2195 u44 44) u59 59),Z3376⟩,⟨(R u65 Z402 65),(R Z1452 u61 61),Z2420,Z3708⟩,⟨(R u6 Z644 6),(R u65 Z1676 65),(R Z2726 u61 61),Z3900⟩,⟨(R u27 Z903 27),(R u6 Z1921 6),(R u120 Z2911 120),(R Z4010 u60 60)⟩⟩,⟨⟨Z188,Z1163,(R u100 Z2264 100),Z3439⟩,⟨(R u90 Z466 90),(R u32 Z1485 32),Z2488,Z3759⟩,⟨(R u7 Z695 7),Z1763,(R u50 Z2770 50),Z3929⟩,⟨Z994,(R u7 Z1968 7),Z3158,Z4037⟩⟩,⟨⟨(R u7 Z286 7),(R u121 Z1260 121),(R Z2326 u125 125),Z3550⟩,⟨Z528,(R u32 (R u27 Z1539 27) 32),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3803⟩,⟨Z739,(R u100 Z1837 100),Z2823,Z3952⟩,⟨Z1034,Z2011,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4156,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1086 70),Z2154,Z3327⟩,⟨(R u71 (R u70 Z342 70) 71),(R u27 Z1383 27),(R u48 Z2387 48),Z3645⟩,⟨Z612,(R u32 Z1608 32),(R u100 Z2683 100),Z3877⟩,⟨(R u65 Z837 65),Z1889,(R u120 Z2890 120),Z3987⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u7 Z1130 7),(R (R Z2217 u105 105) u123 123),Z3385⟩,⟨(R Z417 u105 105),Z1462,Z2425,Z3716⟩,⟨(R u70 Z664 70),(R Z1687 u105 105),Z2739,Z3904⟩,⟨(R u27 Z916 27),(R u70 Z1940 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4014⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z1193 120),Z2287,Z3446⟩,⟨(R u27 Z484 27),(R u90 Z1512 90),(R u57 (R u50 Z2497 50) 57),Z3764⟩,⟨Z709,(R u100 Z1775 100),(R u120 Z2783 120),Z3935⟩,⟨Z1002,(R u7 Z1976 7),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4043⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u90 Z1309 90),Z2361,Z3577⟩,⟨Z563,(R u32 Z1544 32),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3824⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1846 100),(R u120 Z2834 120),Z3961⟩,⟨Z1041,(R u120 (R u100 Z2049 100) 120),Z3257,(R Z4120 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4161,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1095 70),(R (R Z2166 u105 105) u122 122),Z3335⟩,⟨Z368,(R u90 Z1417 90),(R u48 Z2392 48),Z3665⟩,⟨Z619,(R (R u32 Z1612 32) u64 64),(R u100 Z2693 100),Z3881⟩,⟨(R Z866 u26 26),(R Z1900 u69 69),(R u120 Z2902 120),Z3996⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1146 71),(R (R Z2222 u105 105) u123 123),Z3412⟩,⟨(R Z442 u26 26),(R Z1476 u125 125),(R Z2431 u112 112),Z3722⟩,⟨(R u70 Z674 70),(R u50 Z1701 50),(R Z2748 u125 125),Z3917⟩,⟨(R Z945 u91 91),(R u70 Z1949 70),Z3096,Z4022⟩⟩,⟨⟨(R u70 Z274 70),(R u57 (R u27 Z1229 27) 57),(R (R Z2300 u46 46) u61 61),Z3488⟩,⟨Z501,Z1517,(R u121 Z2528 121),Z3780⟩,⟨(R u71 Z721 71),Z1786,(R u120 Z2794 120),Z3940⟩,⟨Z1008,(R u71 Z1993 71),Z3204,Z4079⟩⟩,⟨⟨(R u71 Z308 71),(R (R u90 Z1319 90) u122 122),Z2372,Z3591⟩,⟨Z577,(R u27 Z1552 27),(R (R Z2618 u52 52) u59 59),Z3837⟩,⟨Z792,(R u100 Z1850 100),(R u120 Z2838 120),Z3969⟩,⟨(R Z1051 u69 69),(R u57 Z2074 57),(R (R Z3263 u123 123) u125 125),Z4126⟩⟩⟩,⟨⟨⟨Z35,(R u70 Z1102 70),Z2170,Z3352⟩,⟨(R u1 Z379 1),Z1434,Z2396,Z3691⟩,⟨(R Z628 u69 69),(R u1 Z1647 1),Z2710,Z3885⟩,⟨(R Z894 u114 114),(R u6 Z1909 6),(R u120 Z2907 120),Z4004⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1153 71),(R u100 Z2257 100),Z3425⟩,⟨(R u90 Z453 90),(R Z1480 u125 125),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3737⟩,⟨Z682,(R u100 Z1730 100),Z2753,Z3921⟩,⟨(R Z973 u52 52),Z1958,(R (R Z3100 u122 122) u123 123),(R Z4029 u60 60)⟩⟩,⟨⟨(R u70 Z278 70),(R u57 Z1235 57),Z2311,Z3521⟩,⟨(R Z521 u91 91),Z1534,(R Z2537 u114 114),Z3787⟩,⟨(R u71 Z729 71),(R u100 Z1829 100),Z2818,Z3944⟩,⟨(R Z1025 u5 5),(R u71 Z2002 71),(R (R Z3209 u122 122) u125 125),Z4085⟩⟩,⟨⟨(R u71 Z312 71),(R (R u27 Z1344 27) u59 59),(R Z2378 u112 112),Z3614⟩,⟨Z583,(R (R Z1581 u91 91) u96 96),(R Z2644 u123 123),Z3854⟩,⟨Z814,Z1866,Z2843,Z3975⟩,⟨(R u6 Z1060 6),(R u57 Z2081 57),(R u120 Z3301 120),Z4131⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4139,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u6 Z1074 6),(R (R Z2141 u44 44) u58 58),Z3320⟩,⟨(R u7 (R u6 Z317 6) 7),Z1375,(R u48 Z2384 48),Z3635⟩,⟨(R Z602 u5 5),(R u32 Z1590 32),(R u120 Z2680 120),Z3874⟩,⟨(R u65 Z832 65),Z1881,Z2850,Z3980⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u7 Z1122 7),(R Z2196 u59 59),Z3380⟩,⟨(R u65 Z405 65),(R Z1454 u61 61),Z2421,Z3710⟩,⟨(R u6 Z647 6),(R u65 Z1679 65),Z2729,Z3901⟩,⟨Z905,(R u6 Z1924 6),(R u57 Z2926 57),Z4011⟩⟩,⟨⟨(R u6 Z255 6),(R u32 Z1168 32),Z2265,Z3441⟩,⟨Z469,Z1491,(R u57 (R u50 Z2490 50) 57),Z3760⟩,⟨(R u7 Z697 7),(R Z1768 u36 36),(R u50 Z2771 50),Z3930⟩,⟨Z999,(R u7 Z1971 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),Z4038⟩⟩,⟨⟨(R u7 Z287 7),(R u121 Z1261 121),(R (R Z2327 u105 105) u125 125),Z3572⟩,⟨(R Z550 u44 44),(R u32 (R u27 Z1540 27) 32),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3805⟩,⟨(R u48 Z746 48),(R u100 Z1838 100),Z2824,Z3958⟩,⟨Z1035,(R (R Z2034 u36 36) u56 56),(R (R Z3236 u59 59) u64 64),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4157,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1089 70),Z2156,Z3328⟩,⟨(R u71 (R u70 Z343 70) 71),(R u32 Z1392 32),(R u48 Z2388 48),Z3651⟩,⟨Z613,(R (R u32 Z1609 32) u64 64),(R u120 (R u100 Z2690 100) 120),Z3878⟩,⟨Z845,Z1890,(R u120 Z2893 120),Z3988⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1139 71),(R (R Z2219 u105 105) u123 123),Z3386⟩,⟨Z421,Z1466,Z2427,Z3718⟩,⟨(R u70 Z667 70),Z1693,Z2742,Z3906⟩,⟨Z928,(R u70 Z1941 70),(R u121 Z2943 121),Z4015⟩⟩,⟨⟨(R u70 Z271 70),(R u120 Z1202 120),Z2294,Z3460⟩,⟨(R u27 Z490 27),(R u90 Z1513 90),(R u57 Z2499 57),Z3775⟩,⟨(R u71 Z714 71),(R u100 Z1777 100),Z2787,Z3936⟩,⟨Z1003,(R u7 Z1977 7),Z3198,(R Z4045 u60 60)⟩⟩,⟨⟨(R u71 Z301 71),(R u90 Z1312 90),Z2362,Z3578⟩,⟨Z574,(R u27 Z1547 27),Z2594,Z3830⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1847 100),(R u120 Z2835 120),Z3962⟩,⟨Z1043,(R u57 Z2067 57),(R (R Z3258 u123 123) u125 125),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4165 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1097 70),(R (R Z2167 u105 105) u122 122),Z3337⟩,⟨(R u1 Z370 1),Z1421,Z2393,Z3670⟩,⟨Z622,(R (R u32 Z1613 32) u64 64),Z2700,Z3882⟩,⟨(R u90 Z873 90),(R Z1901 u69 69),(R u120 Z2903 120),Z3997⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1148 71),(R u100 Z2251 100),Z3415⟩,⟨(R Z446 u26 26),(R Z1477 u125 125),(R Z2432 u112 112),Z3724⟩,⟨(R u70 Z676 70),(R u50 Z1710 50),(R Z2750 u125 125),Z3918⟩,⟨(R Z950 u91 91),(R u70 Z1950 70),Z3097,Z4023⟩⟩,⟨⟨(R u70 Z275 70),(R u57 (R u27 Z1231 27) 57),(R (R Z2301 u46 46) u61 61),Z3510⟩,⟨Z504,(R u90 Z1525 90),(R u121 Z2529 121),Z3782⟩,⟨(R u71 Z723 71),Z1798,(R Z2804 u114 114),Z3941⟩,⟨Z1013,(R u71 Z1997 71),(R (R Z3205 u122 122) u125 125),Z4080⟩⟩,⟨⟨(R u71 Z309 71),(R (R u90 Z1320 90) u122 122),Z2374,Z3593⟩,⟨Z578,(R u27 Z1553 27),(R Z2620 u59 59),Z3839⟩,⟨(R u1 Z798 1),(R u100 Z1851 100),(R u120 Z2839 120),Z3970⟩,⟨(R Z1053 u69 69),(R u57 Z2076 57),Z3291,Z4127⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u70 Z1103 70),(R (R Z2191 u44 44) u59 59),Z3372⟩,⟨(R u1 Z382 1),Z1449,Z2398,Z3692⟩,⟨Z633,(R u1 Z1653 1),(R Z2721 u61 61),Z3886⟩,⟨Z898,(R u6 Z1912 6),(R u120 Z2908 120),Z4005⟩⟩,⟨⟨Z141,(R u71 Z1155 71),(R u100 Z2258 100),Z3432⟩,⟨(R u90 Z457 90),Z1481,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3739⟩,⟨Z686,(R Z1744 u114 114),(R u50 Z2758 50),Z3922⟩,⟨(R Z976 u52 52),(R u7 Z1962 7),(R (R Z3101 u122 122) u123 123),Z4030⟩⟩,⟨⟨(R u70 Z279 70),(R u121 (R u90 Z1249 90) 121),Z2317,Z3531⟩,⟨(R Z525 u91 91),(R u32 (R u27 Z1535 27) 32),(R u50 Z2547 50),Z3789⟩,⟨(R u71 Z730 71),(R u100 Z1830 100),Z2819,Z3945⟩,⟨(R Z1027 u5 5),(R u71 Z2003 71),Z3211,(R Z4087 u60 60)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u27 Z1345 27) u59 59),(R Z2379 u112 112),Z3615⟩,⟨Z590,(R (R Z1582 u91 91) u96 96),(R Z2645 u123 123),Z3861⟩,⟨(R u65 Z821 65),Z1869,Z2844,Z3976⟩,⟨(R u6 Z1063 6),(R u57 Z2083 57),(R (R Z3313 u96 96) u112 112),Z4134⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
