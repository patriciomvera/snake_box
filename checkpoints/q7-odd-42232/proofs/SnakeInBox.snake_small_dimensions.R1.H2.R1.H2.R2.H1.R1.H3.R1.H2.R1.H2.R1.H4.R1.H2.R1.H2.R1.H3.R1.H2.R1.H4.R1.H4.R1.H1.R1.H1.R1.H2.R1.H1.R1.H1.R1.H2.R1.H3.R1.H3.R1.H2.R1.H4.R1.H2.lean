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
private def s2422393 : Store4 := (node (node (node (node (node (lf 286739) (lf 10994520702001000833058) (lf 1712209) (lf 17249067261)) (node (lf 927837191354318982) (lf 483379) (lf 139103053766813) (lf 3277151)) (node (lf 119309428007061) (lf 516127) (lf 1892455) (lf 11274616849)) (node (lf 2214830105) (lf 15638143175) (lf 13503584176538449985582) (lf 2214830105))) (node (node (lf 172037) (lf 3020251173) (lf 5704925252) (lf 3244301)) (node (lf 5570224147) (lf 4228276247) (lf 8523604047) (lf 1106053)) (node (lf 120409073901723) (lf 1144019321196232862) (lf 1908967) (lf 17046839422)) (node (lf 12013854883) (lf 58829979607107) (lf 140203773452463) (lf 12013854883))) (node (node (lf 1122313) (lf 12684992677) (lf 51682885648454) (lf 3211543)) (node (lf 117108257235091) (lf 279255615845777434) (lf 1004422578034032798) (lf 15435874309)) (node (lf 14832345243) (lf 15235326147) (lf 129207851638955) (lf 116560715481146)) (node (lf 3154452519) (lf 5436448837) (lf 811059) (lf 3154452519))) (node (node (lf 1679533) (lf 11745452199) (lf 51683154083914) (lf 3178813)) (node (lf 118207768879251) (lf 8389107757) (lf 6913024035) (lf 12483354682)) (node (lf 6375858207) (lf 12027664488512300269574) (lf 15906726093) (lf 138552827412566)) (node (lf 26940786647049) (lf 5302214727) (lf 140754468831420) (lf 26940786647049)))) (node (node (node (lf 1204357) (lf 102815948431523) (lf 1712333) (lf 3195139)) (node (lf 401425) (lf 3959840787) (lf 995415378645057692) (lf 3195245)) (node (lf 7969822186296669536392) (lf 4228341807) (lf 495452590436827174) (lf 14227767313)) (node (lf 88521290481808) (lf 14027366537) (lf 16040943823) (lf 88521290481808))) (node (node (lf 1220741) (lf 4094042157) (lf 5704810516) (lf 3162383)) (node (lf 12013707411) (lf 3355754518) (lf 52232909938719) (lf 10200743941)) (node (lf 981886983818403986) (lf 4161241136) (lf 1925227) (lf 119856968712216)) (node (lf 1351717) (lf 129206509478091) (lf 17248936169) (lf 1351717))) (node (node (lf 6198790635083801870468) (lf 1433647) (lf 122609976533143) (lf 3244315)) (node (lf 14295441557) (lf 105015911211163) (lf 770128) (lf 16912449541)) (node (lf 14832345237) (lf 1017924579749298371) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 56628003266595) (lf 13758980293) (lf 1851570) (lf 56628003266595))) (node (node (lf 647185) (lf 16040452263) (lf 122610379350219) (lf 3195205)) (node (lf 963853893275631750) (lf 12685107357) (lf 15504007363) (lf 14362402902)) (node (lf 14966595743) (lf 14430101703) (lf 16980484301) (lf 138553095848026)) (node (lf 26391030824968) (lf 7449731143) (lf 69826438225983) (lf 26391030824968)))) (node (node (node (lf 1335431) (lf 129204361715875) (lf 5704933395) (lf 3326211)) (node (lf 1450129) (lf 12550824099) (lf 1826911) (lf 3285391)) (node (lf 10404224882845128286226) (lf 69823216705567) (lf 131407277777063) (lf 14630920282)) (node (lf 2885984291) (lf 972891882010476680) (lf 16040911023) (lf 2885984291))) (node (node (lf 73735) (lf 7315365933) (lf 990910679573102740) (lf 3293455)) (node (lf 801725406134829203) (lf 1531963) (lf 122610245099727) (lf 12482723845)) (node (lf 4093878299) (lf 1597507) (lf 495455339820105770) (lf 102265856147496)) (node (lf 10773096719422698307588) (lf 129207314800843) (lf 17248886993) (lf 10773096719422698307588))) (node (node (lf 1286289) (lf 7449485359) (lf 999917878962077846) (lf 3309861)) (node (lf 1677910035) (lf 846779546229620890) (lf 655392) (lf 1187847)) (node (lf 2214846491) (lf 5704884293) (lf 7315742797) (lf 119860995244116)) (node (lf 127005338443943) (lf 14832738501) (lf 1024060) (lf 127005338443943))) (node (node (lf 1433745) (lf 3288719401) (lf 122060556427418) (lf 3342663)) (node (lf 18143619768329) (lf 16980091053) (lf 1053968771877191842) (lf 15436144742)) (node (lf 12819095703) (lf 127007486173379) (lf 69826438324327) (lf 139653412798566)) (node (lf 101716705222821) (lf 14966989007) (lf 141304358887647) (lf 101716705222821)))) (node (node (node (lf 1597603) (lf 1053937981860438178) (lf 6107586627) (lf 3227913)) (node (lf 1812111379) (lf 103366442500244) (lf 6376087583) (lf 3187075)) (node (lf 120407060603027) (lf 140200551866527) (lf 8781695141208057757862) (lf 15704662122)) (node (lf 11208532131) (lf 1044953874766004360) (lf 131407411994831) (lf 11208532131))) (node (node (lf 1122439) (lf 12684992683) (lf 990910679573102740) (lf 3227925)) (node (lf 46731190542357) (lf 2287666513556575436826) (lf 140202699612319) (lf 14362001413)) (node (lf 270233571774644244) (lf 6644342851) (lf 130307900334283) (lf 126455112319016)) (node (lf 774711505958748292) (lf 1679437) (lf 1153052362329948336) (lf 774711505958748292))) (node (node (lf 1417349) (lf 7449600047) (lf 14564384921) (lf 3178801)) (node (lf 5838675991) (lf 4094124061) (lf 811075) (lf 10201653272)) (node (lf 2080595991) (lf 954875284410613892) (lf 8389501005) (lf 139652204838996)) (node (lf 1384489) (lf 5436465227) (lf 141304224653501) (lf 1384489))) (node (node (lf 1695879) (lf 11879702697) (lf 121510733455565) (lf 3178833)) (node (lf 17593863946248) (lf 516155) (lf 7248560164) (lf 16912539772)) (node (lf 1318945) (lf 14027382981) (lf 69826438324271) (lf 1318945)) (node (lf 8560118009301034107016) (lf 14966972615) (lf 140754603065534) (lf 8560118009301034107016))))) (node (node (node (node (lf 548883) (lf 10994736874783114616866) (lf 5436465229) (lf 17249059068)) (node (lf 1187857) (lf 417827) (lf 139103053717709) (lf 3318163)) (node (lf 6789122479188201341064) (lf 1040447) (lf 56631493189671) (lf 11275477032)) (node (lf 270365) (lf 14564253833) (lf 13503584176538181550126) (lf 270365))) (node (node (lf 303109) (lf 4094009387) (lf 5704925204) (lf 3260685)) (node (lf 3422773267) (lf 3422871575) (lf 8523603999) (lf 1187845)) (node (lf 120409073868947) (lf 139650795946142) (lf 15638257833) (lf 102264782405656)) (node (lf 15235080355) (lf 12175328513094859710530) (lf 9372022478413690945710) (lf 15235080355))) (node (node (lf 9739988966106397196292) (lf 15906218149) (lf 51682885648406) (lf 3227927)) (node (lf 10537312403) (lf 105016045559979) (lf 1144036915530088606) (lf 15436128358)) (node (lf 10805813397) (lf 13624729795) (lf 1071986469458690250) (lf 117660227125306)) (node (lf 56628003282983) (lf 7315529805) (lf 679987) (lf 56628003282983))) (node (node (lf 918828892453732484) (lf 12819226795) (lf 51683154083866) (lf 3244349)) (node (lf 118208171548823) (lf 8389107741) (lf 7181459523) (lf 14227767303)) (node (lf 10805829787) (lf 12027736546106338197510) (lf 15906726061) (lf 139652339056726)) (node (lf 26391030841380) (lf 6375989323) (lf 140754468700348) (lf 26391030841380)))) (node (node (node (lf 1335429) (lf 129204227498147) (lf 5839167571) (lf 3219847)) (node (lf 663569) (lf 1532083) (lf 1135028616763703452) (lf 3342701)) (node (lf 7969822190145161560200) (lf 4228341791) (lf 56631426072614) (lf 14228267092)) (node (lf 88521156264080) (lf 15638143173) (lf 16040943791) (lf 88521156264080))) (node (node (lf 1351813) (lf 7315267629) (lf 121510599237781) (lf 3211535)) (node (lf 10403111059) (lf 4161060886) (lf 69825364451407) (lf 10201636888)) (node (lf 1286173) (lf 4161241120) (lf 59930565173323) (lf 128653061865496)) (node (lf 2751766563) (lf 129207314784459) (lf 17248936145) (lf 2751766563))) (node (node (lf 630813) (lf 3288719403) (lf 122060287959238) (lf 3277083)) (node (lf 14295474325) (lf 855787295844221098) (lf 770080) (lf 16912523388)) (node (lf 14832607389) (lf 1613893) (lf 1071985919098699946) (lf 138550948364346)) (node (lf 6912532515) (lf 14832738507) (lf 2072701) (lf 6912532515))) (node (node (lf 647199) (lf 16040583343) (lf 122610379350171) (lf 3162439)) (node (lf 963857191877664902) (lf 16980091067) (lf 15504007331) (lf 14630469639)) (node (lf 10671579287) (lf 15503843527) (lf 16980484269) (lf 139652607492186)) (node (lf 101716168335525) (lf 7449862223) (lf 8523726942) (lf 101716168335525)))) (node (node (node (lf 1597575) (lf 129205167055019) (lf 6107619411) (lf 3350935)) (node (lf 1712273) (lf 12550824083) (lf 6376087639) (lf 3309935)) (node (lf 10404368998033204142098) (lf 8523341871) (lf 131407143526599) (lf 15435874321)) (node (lf 3422855203) (lf 1044949476048404616) (lf 17114718415) (lf 3422855203))) (node (node (lf 188423) (lf 3984766962290204688420) (lf 120960776315028) (lf 3326223)) (node (lf 1220629) (lf 33539064487963) (lf 140202699612375) (lf 12483338298)) (node (lf 2214830101) (lf 4765294659) (lf 486447590205374506) (lf 116559507521576)) (node (lf 11342749859) (lf 129207314768067) (lf 17248886961) (lf 11342749859))) (node (node (lf 1417361) (lf 7449468971) (lf 122060220711062) (lf 3162411)) (node (lf 47830433718291) (lf 855786745484361882) (lf 1859683) (lf 1105937)) (node (lf 2214846487) (lf 11953868503918561476612) (lf 7315742765) (lf 126458065109076)) (node (lf 127005338427555) (lf 15906611405) (lf 8389492796) (lf 127005338427555))) (node (node (lf 1695889) (lf 3288703017) (lf 999920078253801626) (lf 3162443)) (node (lf 144128933447761928) (lf 16980091037) (lf 7315677253) (lf 15704342535)) (node (lf 14966579351) (lf 127008023044291) (lf 61030076833871) (lf 138554169589866)) (node (lf 128105521160357) (lf 13893198023) (lf 141304358756543) (lf 128105521160357)))) (node (node (node (lf 873787397950718084) (lf 1053944579064422562) (lf 6107586579) (lf 3326217)) (node (lf 3422724115) (lf 101167016476820) (lf 6376054863) (lf 3219847)) (node (lf 120409073885339) (lf 105015844126878) (lf 1044962122311188646) (lf 16912449553)) (node (lf 11476967587) (lf 1663051) (lf 140203773485263) (lf 11476967587))) (node (node (lf 1237127) (lf 15906218155) (lf 1761367) (lf 3277077)) (node (lf 10182728842672787832836) (lf 279256166205636650) (lf 140202699579599) (lf 14362386518)) (node (lf 10805813403) (lf 3615931174303144902723) (lf 130307900334251) (lf 128654135607336)) (node (lf 1368103) (lf 5436448843) (lf 1153052362061512880) (lf 1368103))) (node (node (lf 1679493) (lf 11879702699) (lf 14564368537) (lf 3211569)) (node (lf 5838659603) (lf 8389107771) (lf 811043) (lf 11274616839)) (node (lf 6375596059) (lf 1630279) (lf 8389500973) (lf 119861129461846)) (node (lf 26940786663461) (lf 5436465223) (lf 141304224522429) (lf 26940786663461))) (node (node (lf 1433759) (lf 11879686313) (lf 139103053766869) (lf 3211601)) (node (lf 17593863929864) (lf 4228341791) (lf 6577225764) (lf 17046683655)) (node (lf 2214846489) (lf 14564253893) (lf 69826438291535) (lf 2214846489)) (node (lf 1400875) (lf 16040714439) (lf 140754602934462) (lf 1400875))))) (node (node (node (node (lf 548899) (lf 102816082665643) (lf 1513254010252525584) (lf 3162371)) (node (lf 139273) (lf 417811) (lf 139103053717661) (lf 3342687)) (node (lf 7969714099905612644488) (lf 8523341871) (lf 60480052543558) (lf 12482723857)) (node (lf 270361) (lf 14564335813) (lf 16040943847) (lf 270361))) (node (node (lf 565253) (lf 7315234859) (lf 46734747664404) (lf 3293453)) (node (lf 10134659219) (lf 4161159206) (lf 52232909938767) (lf 1089553)) (node (lf 837756402579759250) (lf 4228358177) (lf 15638257833) (lf 116558433779736)) (node (lf 12013887651) (lf 12175328519692063703115) (lf 16040960233) (lf 12013887651))) (node (node (lf 9740061023700435124228) (lf 15906349229) (lf 47834259308566) (lf 3162395)) (node (lf 14295408787) (lf 105016045559963) (lf 1144036915530023070) (lf 15704342533)) (node (lf 14832378013) (lf 15235342531) (lf 1071986469458690218) (lf 119859250413626)) (node (lf 6912548903) (lf 7315497029) (lf 6577340466) (lf 6912548903))) (node (node (lf 253969) (lf 16040452267) (lf 51683154018330) (lf 3277117)) (node (lf 118208171532435) (lf 11658900734477227884572) (lf 7181459491) (lf 14228185172)) (node (lf 10805829783) (lf 14430036163) (lf 139104127639757) (lf 126458467762266)) (node (lf 22542538801160) (lf 7449731147) (lf 139104060407996) (lf 22542538801160)))) (node (node (node (lf 1597573) (lf 129205167038635) (lf 6107603027) (lf 3227907)) (node (lf 1187977) (lf 1466531) (lf 1135028616763637916) (lf 3162479)) (node (lf 1269787) (lf 8523341883) (lf 60480052314150) (lf 14362001425)) (node (lf 1335331) (lf 15637979273) (lf 17114718439) (lf 1335331))) (node (node (lf 1613957) (lf 4094009381) (lf 121510330671253) (lf 3244303)) (node (lf 12013723795) (lf 12416524441) (lf 69825364451359) (lf 11274616837)) (node (lf 2214830107) (lf 4161142816) (lf 61030076801067) (lf 138548666662936)) (node (lf 3020202019) (lf 120410416439491) (lf 17248936113) (lf 3020202019))) (node (node (lf 630829) (lf 3288719399) (lf 122060287959190) (lf 3178789)) (node (lf 7822122132367603810436) (lf 855787295844221082) (lf 6308888608) (lf 17046683653)) (node (lf 8117414157133615939732) (lf 46734412128323) (lf 1941613) (lf 139650460008506)) (node (lf 6912598055) (lf 15906480331) (lf 1024108) (lf 6912598055))) (node (node (lf 9961593105864873607174) (lf 8781505959783715651750) (lf 121510733373595) (lf 3211591)) (node (lf 963857191810515078) (lf 139100906021037) (lf 15772442819) (lf 14630838362)) (node (lf 12819095707) (lf 15503909063) (lf 1135037413930401964) (lf 128658296356966)) (node (lf 128104447402149) (lf 14027448523) (lf 8523726910) (lf 128104447402149)))) (node (node (node (lf 1335443) (lf 129205167022243) (lf 5839151171) (lf 3178761)) (node (lf 1204243) (lf 12685090995) (lf 6376087631) (lf 3342703)) (node (lf 120407194837147) (lf 8523341855) (lf 1071984270166999238) (lf 15436226662)) (node (lf 2886000675) (lf 1044953874094915720) (lf 17114718383) (lf 2886000675))) (node (node (lf 319495) (lf 11879686315) (lf 118761551593620) (lf 3178773)) (node (lf 46730922074131) (lf 34638576050203) (lf 122610245099679) (lf 14227767301)) (node (lf 4093911069) (lf 5033730115) (lf 495454789460115498) (lf 117659019165736)) (node (lf 11611185315) (lf 981897982156300482) (lf 1153052362330144944) (lf 11611185315))) (node (node (lf 1679505) (lf 4228243495) (lf 14564384981) (lf 3260715)) (node (lf 2080579607) (lf 1548349) (lf 843875) (lf 1187975)) (node (lf 4228128799) (lf 14295802051) (lf 68726792478797) (lf 128657088397396)) (node (lf 783718705347707014) (lf 8707854109071898132676) (lf 8389492796) (lf 783718705347707014))) (node (node (lf 1302663) (lf 11215841098488869093392) (lf 120960977551514) (lf 3195211)) (node (lf 17593863946260) (lf 1135011022429847708) (lf 7315431461) (lf 15704580202)) (node (lf 14966841503) (lf 127008023109831) (lf 61030076833839) (lf 139653681234026)) (node (lf 6789194545579406164104) (lf 14966972619) (lf 140203773386943) (lf 6789194545579406164104)))) (node (node (node (lf 1089541) (lf 1417261) (lf 1744981) (lf 3178765)) (node (lf 1812127763) (lf 103366039732372) (lf 8523604055) (lf 1105925)) (node (lf 102815008776339) (lf 139650796044462) (lf 1071984270166769830) (lf 16912621692)) (node (lf 15235063971) (lf 58829979623499) (lf 140203773485231) (lf 15235063971))) (node (node (lf 1368199) (lf 11879686309) (lf 47834326425623) (lf 3326229)) (node (lf 10182981046450943836164) (lf 279256166205636634) (lf 140202699579551) (lf 14630469637)) (node (lf 10537361557) (lf 13356277955) (lf 130307900137643) (lf 138549740404776)) (node (lf 2751782947) (lf 5167996997) (lf 1153051262549885104) (lf 2751782947))) (node (node (lf 1417373) (lf 11879702695) (lf 119311374647448) (lf 3244337)) (node (lf 5838725143) (lf 68723570860077) (lf 7181492323) (lf 11275395112)) (node (lf 4228112407) (lf 56630687883331) (lf 13429788191944845393964) (lf 126458199326806)) (node (lf 22542605918217) (lf 6376005711) (lf 139104127525053) (lf 22542605918217))) (node (node (lf 1695903) (lf 797232803100295312) (lf 121510733455517) (lf 3244369)) (node (lf 101715094462601) (lf 8523341883) (lf 59380205125668) (lf 17046757502)) (node (lf 270367) (lf 15637995717) (lf 69826438291503) (lf 270367)) (node (lf 58827831877675) (lf 16040845519) (lf 1153061708313116862) (lf 58827831877675))))) (node (node (node (node (lf 9518817198302440767492) (lf 129204361732267) (lf 1712335) (lf 3187075)) (node (lf 270353) (lf 3959840803) (lf 1135028616763703500) (lf 3178861)) (node (lf 7969822190145161576596) (lf 8523341855) (lf 60480052543526) (lf 12483436602)) (node (lf 88521290514576) (lf 15638077637) (lf 17114718443) (lf 88521290514576))) (node (node (lf 1122437) (lf 3288703013) (lf 46734747664404) (lf 3326221)) (node (lf 10403094675) (lf 4161159190) (lf 69825364451415) (lf 1187973)) (node (lf 981871590655615122) (lf 4094042145) (lf 1908905) (lf 117657945423896)) (node (lf 15235113123) (lf 120410416455883) (lf 17248936173) (lf 15235113123))) (node (node (lf 11342651529) (lf 8707709976289488486564) (lf 122610110881943) (lf 3195163)) (node (lf 10537345173) (lf 105015911276699) (lf 1144036915261587614) (lf 15704563818)) (node (lf 12684861589) (lf 15235375299) (lf 1071986469458493610) (lf 126456320278586)) (node (lf 3154436131) (lf 14027432139) (lf 1859763) (lf 3154436131))) (node (node (lf 385041) (lf 12819226791) (lf 50033282596890) (lf 3350935)) (node (lf 711652314142883974) (lf 12685107373) (lf 15772475619) (lf 14362001415)) (node (lf 12819112095) (lf 15503777987) (lf 139104127639725) (lf 128657491050586)) (node (lf 26391030841352) (lf 6375989319) (lf 2089087) (lf 26391030841352)))) (node (node (node (lf 1204359) (lf 102816082649251) (lf 5704933443) (lf 3260675)) (node (lf 1319057) (lf 1466515) (lf 1135028616360984732) (lf 3244399)) (node (lf 50031738724379) (lf 69823216705583) (lf 128108608643271) (lf 14362484822)) (node (lf 2617548835) (lf 1044953874766020804) (lf 16040911055) (lf 2617548835))) (node (node (lf 1105927) (lf 7315234853) (lf 120960776315076) (lf 3260687)) (node (lf 12013756563) (lf 12416516248) (lf 105785658223678075989245982) (lf 11275378728)) (node (lf 1946378261) (lf 4026925088) (lf 495455339820105802) (lf 139648178307096)) (node (lf 3020234789) (lf 129206509461699) (lf 17248919785) (lf 3020234789))) (node (node (lf 9887797121271134814212) (lf 4228259887) (lf 118761685827734) (lf 3227941)) (node (lf 1237015) (lf 855787295844155546) (lf 6308888608) (lf 17046741118)) (node (lf 1302559) (lf 5704818755) (lf 8389501035) (lf 117661971955796)) (node (lf 127004935774371) (lf 14027432133) (lf 8389492796) (lf 127004935774371))) (node (node (lf 1302673) (lf 1450033) (lf 122060556427466) (lf 3227975)) (node (lf 1253401) (lf 139100906021021) (lf 15772442787) (lf 15435874311)) (node (lf 14966579355) (lf 118211393151171) (lf 1957999) (lf 138553901154406)) (node (lf 128105521160359) (lf 14027448519) (lf 8523595838) (lf 128105521160359)))) (node (node (node (lf 1597587) (lf 837765199746654370) (lf 5839151123) (lf 3211529)) (node (lf 1543675923) (lf 103366442500260) (lf 8523604059) (lf 3252619)) (node (lf 102814874558611) (lf 140200551866543) (lf 1071984270166999206) (lf 15704342545)) (node (lf 3615787041520735256611) (lf 1044953874766020744) (lf 140203773485287) (lf 3615787041520735256611))) (node (node (lf 581639) (lf 11611234469) (lf 120960574849172) (lf 3195157)) (node (lf 46731190509587) (lf 32439015923739) (lf 140202699612367) (lf 14228168788)) (node (lf 4093878293) (lf 5570601027) (lf 131407546245323) (lf 119858042454056)) (node (lf 11611218085) (lf 1053955576194228418) (lf 1071986469257216176) (lf 11611218085))) (node (node (lf 1286277) (lf 7449468967) (lf 119311441764505) (lf 3309867)) (node (lf 47830836387863) (lf 4094124077) (lf 876643) (lf 10200743943)) (node (lf 6375612447) (lf 14295867589) (lf 68726792478765) (lf 138552693194836)) (node (lf 8486285992611741450374) (lf 1695823) (lf 141304224653533) (lf 8486285992611741450374))) (node (node (lf 1433735) (lf 11879702701) (lf 122060489179290) (lf 3342667)) (node (lf 13745371906056) (lf 1564735) (lf 7248560196) (lf 16912449543)) (node (lf 8191210140627843104918) (lf 8486466157489704943750) (lf 69826438324303) (lf 139654889193596)) (node (lf 8560081976655523119240) (lf 16040714443) (lf 140754603065566) (lf 8560081976655523119240)))) (node (node (node (lf 73733) (lf 3288703019) (lf 46734814781461) (lf 3195149)) (node (lf 3422740499) (lf 103366442385556) (lf 6376054815) (lf 1089543)) (node (lf 120407194820755) (lf 139650796044446) (lf 1071983720075411622) (lf 17046683665)) (node (lf 11476983971) (lf 58829979639883) (lf 140203773452495) (lf 11476983971))) (node (node (lf 1630343) (lf 12685025453) (lf 52232641372183) (lf 3162391)) (node (lf 10268876947) (lf 270248416591036442) (lf 1144036915530088654) (lf 14630821978)) (node (lf 12684861595) (lf 13624713411) (lf 131407411962059) (lf 139649252048936)) (node (lf 56627600613411) (lf 7315497035) (lf 811091) (lf 56627600613411))) (node (node (lf 1679517) (lf 12819243183) (lf 1794139) (lf 3309873)) (node (lf 84023517438318590189256710) (lf 68723570860061) (lf 6913024067) (lf 12482723847)) (node (lf 6375596055) (lf 56630687948871) (lf 16980484331) (lf 128657222615126)) (node (lf 26940786663433) (lf 7449747535) (lf 140754468831452) (lf 26940786663433))) (node (node (lf 1695919) (lf 1466419) (lf 139103053766861) (lf 3342673)) (node (lf 119307817394325) (lf 516143) (lf 7248314404) (lf 10201735192)) (node (lf 2214830105) (lf 14564335815) (lf 13503516619794991923246) (lf 2214830105)) (node (lf 58827831861283) (lf 8781650092566125297862) (lf 140203706269886) (lf 58827831861283))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x150a3bcc0c90869 0x1b23bdc341067e 0x1a6c315477d8c56 0x1dfe003806d0c12) (w 0xd223c0c1cb039a 0xdb42254783875a 0x1e1e18685ec8f0b 0xec43c4c4b708dd)) (q (w 0x159c2b280628f17 0x18a434c86788acb 0x15340d484f88acf 0x181434c861c8f1b) (w 0x6a3c7c007009e 0x15223c8c4ed09de 0x1a3c9c4ed0766 0x182c30f47958c0a))) (q (q (w 0x187e315860b809e 0x152c12283cd00c5 0xa4c00d462b8a8a 0x11fc03147978522) (w 0x1e6e27385c88f33 0xa9a3cec1c50549 0x48c238479f81b2 0xc6425e85fe8f43)) (q (w 0x1e9605984228f47 0x1e9e06e80db0f01 0x164c3d4c6010bed 0xd6c1a583488f57) (w 0x81416747ad8842 0x14d626b85348f5f 0x2023d8c4eb0035 0x16142a547b384d6)))) (q (q (q (w 0x1ede10a854a8f6b 0x10ca3d9c3fb0f65 0x135427c47b9818a 0x1ef61e880628f77) (w 0x195632586910ca9 0x16ea3dfc40d0d69 0x115422747c18b1a 0x1f1620684248f87)) (q (w 0x104c252835f0881 0x19be34b866e894b 0xd7c22083eb0a09 0x1f261b687c28f8f) (w 0x1f2e290858d0a39 0x13ea3e6c27f0b89 0x9401187cf89aa 0x1f4e25984528fa3))) (q (q (w 0x7923eac4b508a5 0x17ba3ebc023003e 0x843e247d9892e 0x16342fc47c5804a) (w 0x12c41d884768fb7 0x1f7e16d85d08fbb 0x94010840b0849 0x1f8e17582cc8fc3)) (q (w 0x132a3f2c49d0bdd 0x1a6c32347e78922 0x1fa614582cc8c8f 0x1fae2f783eb0bd9) (w 0x19123f6c1750645 0x15ac03146458d32 0x1fc61ef85ea8fdf 0x2023f9c4a1099e))))) (q (q (q (q (w 0x7c07d47f584ce 0xdb428a47f78042 0x1fde0c287f68ff3 0x1fee25d859f0bed) (w 0x14123fec4d50a15 0x124c26547ff89aa 0x1fbe2b487ee9003 0xb4a401c57b0bd5)) (q (w 0x61407d48058246 0x20263e886c0900f 0x118a405c12308ed 0x18ca406c4130926) (w 0x1f5a309c06d0c26 0xf743f84633838a 0x203e18185ee8fe3 0x203c3664811893a))) (q (q (w 0x205627385149027 0x1f5c26981bb0a2d 0x1f5e012802309f6 0x1b3440bc3030bd9) (w 0x1b043eb856f0b1a 0xab43ebc6ad0c66 0x1f9a40cc7f70d52 0x324083844d02f2)) (q (w 0x1f9e3fb86a9019e 0x113425984911025 0x1f9c35a87c50d7a 0x1f5a3e2c0cf0d72) (w 0x1ad40648109008e 0x1aa406787c50fc2 0x10a23ebc8190fee 0xcb23f3c0250042)))) (q (q (q (w 0x1f9c35a481384a2 0x1fdc35486b908ae 0x20662a786c48fcf 0x1ad240dc30d0fc9) (w 0x1f9e3f387e108b6 0x1f5e3eb87f70d52 0x1ab431985210d81 0x18ce3fb86a9055a)) (q (w 0x18cc084838d0869 0x1fdc35480cf0192 0x18cc3e2481d8fae 0x207435a87e10fae) (w 0x18ce3fb86a90fce 0x113a3e2c5210a2d 0x115c22747d786da 0x1e6624087988fcf))) (q (q (w 0x2076226837f08a5 0x145a40fc3d106b1 0x39a0e9c59103a6 0x12143f740ad815a) (w 0xd62410c5e30bc2 0x19ca411c33f0792 0x1a0c34946738d32 0x2096036857f0c62)) (q (w 0x17b42f783eb0946 0x20a62a785cc904f 0x1c423cac6070f29 0x20ae248849708de) (w 0x1082416c61d009d 0x18043e0482f881a 0x3d23e0c0930122 0x149c1c94831830a)))))) (q (q (q (q (q (w 0x24c04684fb0696 0xd6c284483389ae 0x7dc1c9856f0376 0x24404685270b76) (w 0x3543c045098126 0x1b44351808301a2 0x20de0c280f8906b 0x142241cc0cf08a5)) (q (w 0x1c6426b84f70696 0x149c2de45098352 0x24c04885090a9a 0x20ee414871c8a13) (w 0xcb241ec7210c02 0x205a41fc17d0602 0x1c6441e88418ae2 0x11ec26045098a12))) (q (q (w 0x210e06c82a8907b 0x181c0bf86350179 0x89c19740bd81f2 0x15b42db4845845a) (w 0x154029858d0f82 0x1112423c0930122 0x173c38e484986b6 0x8b411383289097)) (q (w 0x187e30f806c909b 0x1a6c304484f8306 0x214618182aa8c13 0x16ec2b685d90595) (w 0xa042b787070b6e 0xc0c15285ed04fe 0x1bc02a80530646 0x1c84049809100e2)))) (q (q (q (w 0x73c10c8523108e 0x14c29181f70376 0x6a4048808d00e2 0xa5a284c5090e2a) (w 0xa042e2456d85aa 0x211e17587070bb3 0x20c05a80b90f1d 0x173a429c6d10d46)) (q (w 0x215e38e88558a9e 0xa5c14f828f0199 0x3ea42cc0510d4e 0x216e0c2832f03c2) (w 0x135c2a8835109ed 0xa34147801a90bb 0x2cc429829b0662 0x217442d86d50d4e))) (q (q (w 0x6a4385885905aa 0x216607781ab035e 0x145c39088410e29 0x17942d385af0c02) (w 0xa3421585e303aa 0x1b5414b829f0b8e 0xcaa42dc71900e2 0xbac383818505f2)) (q (w 0x216442d82d510bf 0x142438181a90e32 0x103c208878e90b3 0x216422c86fe90b7) (w 0x142a42cc7191076 0xd2c21b4861838a 0x1c3c157885890c7 0x216638784590a12))))) (q (q (q (q (w 0x40608088470539 0xa7408082d51095 0x108c27a80b30536 0x10ec0d4845d0842) (w 0x135c385840b0f9a 0x1c62423c8590e32 0xa3c076484b90ae 0x1b54064829b0206)) (q (w 0x2196047808d00de 0x219437f885f1095 0x6a442c843b108e 0xbe4153484b85aa) (w 0x77407b485f81b2 0x9fc05980d90552 0x1bfc4258297053e 0x142438181a910ca))) (q (q (w 0x3de42388590876 0x1c84425c6010bf5 0xbdc2658491093a 0x219e20a879490cb) (w 0x3c419688651075 0x1c64059883103c2 0x201c284870310b2 0x2f430240f18166)) (q (w 0xaa4003883103ba 0x1f3420a841701b2 0x1a8c078829d04fe 0x6a438c84d70da2) (w 0x1c0c423841d0356 0x1bfa05ec8590a12 0x2f642380bd08b6 0xbe415281db0651)))) (q (q (q (w 0x40417585c30e0e 0x215c14a82d50352 0x1c52078c2d509ae 0x17e42b7858d0a0e) (w 0xbf40ed87210c02 0x614195832f05ee 0x215438e82eb0e0e 0x3c437f82d509ae)) (q (w 0x142438180f7017a 0x15c428340bd8e32 0x3de14082a681e3 0x20c220ac5c70539) (w 0x12742f5450981b2 0x1412418c7210f9b 0x714283483b8ae2 0x215e27885c8908f))) (q (q (w 0x13e242cc015002e 0x2f438c886589ae 0x21ae30085de90d3 0xbf4436c1850655) (w 0x1c3c3e9871090df 0x1414205840d06b6 0x33438a8423014a 0x10ac2b7858d0e16)) (q (w 0x1c84300886b0b72 0x1c74175870710de 0xb54434854d0a9e 0x24c04880510d4e) (w 0x3bc059871909ae 0x21ce30085e090e3 0x29c43ac3b708ed 0x132c0668491002e))))))) (q (q (q (q (q (q (w 0x6142f2842b0912 0x1a9c2a6854f0e3a 0x1c64039805500a2 0x21c6434887101de) (w 0x108a43bc40b0b89 0x2cc38588798816 0x21c437f80c910f7 0x21f422c870e90fb)) (q (w 0xe4a438c8710dfe 0x15bc282487d86b6 0x2206205842090ff 0x2442c3855f0b71) (w 0xbac18d48838126 0x221e06c8442910b 0x1c3c444c40b0885 0x1c2c24880cf1117))) (q (q (w 0x223e0c284ca911b 0x21e2448c2d50ba1 0x223c37f81050166 0x2234248808f011a) (w 0x1ec2446c70b0e1e 0x1ec636a86a709d2 0x1eec30e8553009d 0x1c30280bd0c0e)) (q (w 0x1b443518083031a 0x6e408046058e32 0x1c5430280bd1066 0x40c3c887190f62) (w 0xccc1e081830162 0x33c04b835b0166 0x21e421084c90996 0x14c35384430882)))) (q (q (q (w 0x102c047808d0daa 0x1c2c387845d09a6 0x5c27841018b92 0x12440804605802a) (w 0x1cc260846b111a 0x72c283410180de 0x1eb4220460789aa 0xa34147801b0816)) (q (w 0x1b5435381010b8e 0x11a4385870f0922 0x123c03780730982 0x123a080c05500a2) (w 0x150a30ec05500a2 0x153427b47ad89ce 0x16ec2eb85b69067 0x1484446c0930122))) (q (q (w 0x17ac2b785710e2a 0x17aa449c7190e42 0x225e44688958ade 0xb3444cc2f70bdd) (w 0x150c0d385c7042e 0x14c2ed85a90a8e 0x225e44b855f00e2 0x24c2af88950b71)) (q (w 0x11ac44988970122 0x144390848908d2 0x187630e849100aa 0x40430e84b30911) (w 0xaba080c05500a2 0x32437f461d8192 0x13dc1a58435111e 0x135c08084910a9a))))) (q (q (q (q (w 0x123430088830e32 0x21a402880550966 0x123430088830a9a 0x21a602880550966) (w 0x224e0e285270e05 0x1c5438c84dd0a0e 0x16f42dc856f0b1a 0x244300888310d2)) (q (w 0x154259848d0126 0xabc14d486980a2 0x225e062829c912b 0x1eda43fc35b10fd) (w 0x32408247b789de 0x227644786fe9137 0x153444fc6030b71 0x22862f585cd0ade))) (q (q (w 0xb5416d87e90e0d 0x203c39048a38ba2 0x21a643488a58922 0x20f2430c4d510c1) (w 0x21a4080807300de 0x1c5426e87188203 0x16e241ec58d0b0e 0x1c62453c7190b0e)) (q (w 0x22ae2c388a99052 0x16e4456c54d0b99 0x1c7445580930122 0x228a455c101114a) (w 0x22ac2f984c108d6 0x2294434807300de 0x1232080c1010e3a 0x1722434c05500a2)))) (q (q (q (w 0xa2c16548a3834a 0x22ae2c385fe914b 0x21d2457c28b0b91 0xb42458c0170246) (w 0x48c23b85411122 0x40436a86a70f22 0x1c7445485c70e3a 0x154028848d115e)) (q (w 0x22ce249888e9153 0x1c3a45ac18509a1 0x116c37f84551166 0x1c4402880550912) (w 0x18b6316806c916f 0x22e615387a70549 0x85a45dc28f0b91 0x73c28b48bd8f2e))) (q (q (w 0x230624b880e917f 0x17dc2d288850bc1 0x1bc46087210bf6 0x21a4388810100e2) (w 0x16e42af87188b4b 0x24c048856f0ae2 0x18044608720910b 0x16962d288690e22)) (q (w 0x112c461c35b0a09 0x1c5426a88b70202 0x21a42d2888d0ade 0xe641aa837690d3) (w 0x23436a8073072e 0x22dc2d288690126 0x18042c685f68b4b 0x110c067889a90d3)))))) (q (q (q (q (q (w 0x104c249888f0dfe 0x1c4445b808f011a 0x226c3c2870e9137 0x169645b81010b4a) (w 0x122244dc28d0b91 0x169602880550b4a 0x39c05680ab0599 0x17da45bc06f0daa)) (q (w 0x2bc09248c58b2e 0x1460378051118f 0x1c1a464c3030e41 0x1c74454c7df1152) (w 0x5c05588749197 0x1b5422c80e6919b 0x112c22988cd00de 0x15bc41e850506b6))) (q (q (w 0x220c43485f70e2a 0x1cc02a88cb0c02 0x223241ec5a50202 0x85a289c50f0a26) (w 0x157c2c28545034a 0x1e5c0288477076e 0x1541b985130b92 0x14c35386d500e6)) (q (w 0x144e2d2810100e2 0x15141d981a51179 0x142a3cbc5c90a86 0x1e5c26988939126) (w 0x1a9c36a88410e32 0x1c541ad807100a6 0x175c44287fe917b 0xd6c2d2888d117a)))) (q (q (q (w 0x15bc40b47ff8e2a 0x144c39087ff111b 0x22142f64513907a 0x22da3ffc7150e42) (w 0x1e5c383879101c2 0xa9c38c856f0502 0x175c19188410bda 0x1b5438a87ff0bb6)) (q (w 0x1c403780530d4e 0x144c22980cf0606 0x20f439085a50202 0x14a445887b08f23) (w 0xa04413851f0e0e 0xa9c2b782570376 0x1cc02a85ed0556 0x1e4428086d10106))) (q (q (w 0x144c22980cf0606 0x1c3c41e87210202 0x20f430145138b4a 0x1e5e09a84ca8f23) (w 0x17342a6888d0b71 0x1c743c880930122 0x1e123c8c83d0e42 0x144c3c8478588aa)) (q (w 0xd6c1c845138e1e 0x11123c8c093011a 0x1e9e3e3850b0f4e 0x10841a5834f0f22) (w 0x102c36880830d46 0x2ea3c8c70b09aa 0x19ec3ffc69b0c6e 0x60c04186a3080a))))) (q (q (q (q (w 0x110c26484cb012e 0x209e1af80ef093a 0x15342dc856f108d 0x149c05e870309f2) (w 0x209c39086011106 0xd2c1a883930846 0x24c048808d0842 0x117426a870b0816)) (q (w 0x169423d843b0f22 0x1e9a3c8c51306b6 0x13543c88421069e 0x102c36880830d46) (w 0x144c2d2847b0e16 0x1e9e08088688f23 0x4cc1b187ff0cd9 0x1324265809707b6))) (q (q (w 0x1b4435184410886 0x1e9c390436381de 0xd3c2118363093a 0x11ec385840b0842) (w 0xd8e38a85130b4a 0xe623d3c8690e41 0xd8c1a5845d0a42 0x10ec049808d0842)) (q (w 0x144c23d870b0816 0xd8e3c885a50e2a 0x10da289c6990d19 0x1fba2d2c029005a) (w 0xeda346c029028e 0x1a643144791867e 0x135426b876c8c53 0x209e0b884528fff)))) (q (q (q (w 0x20f6014802d0869 0x22162ca83170bf1 0x17223fac03d0fe9 0xbe415248b784fe) (w 0x1d22465c281117b 0x51c06648cd85b6 0x18a467c29b052e 0x1742468c4850906)) (q (w 0x1ec18e48d38f2e 0xc3415e431d863e 0x1a64335431f8502 0x23562a685448cd7) (w 0xb4c165813f0c55 0x235e26a85068c57 0xd2246cc4130ea1 0x10041c848db875e))) (q (q (w 0x237e25985fe91bb 0xb2a470c3650895 0x125c2f548e3842a 0x10142b3806c91cb) (w 0x239e2cb85fe8acf 0xb2a474c2370595 0x11c08148eb8432 0x19a634d866891db)) (q (w 0x1142477c2130595 0x1a478c0cf06b6 0x16fc27b46098c12 0x13c341862491e7) (w 0x23d625185ee8c4b 0x95c15248f7862a 0x8ec10c48f984b2 0x18a6314806c91f7)))))))) (q (q (q (q (q (q (q (w 0x18a47ec20d0595 0xb3247fc5610ac6 0x11c085490182de 0x24161d8846e9207) (w 0x241e0d981b70431 0x6ec2e188490a39 0x212606c82ab054e 0x1e42411c02d1045)) (q (w 0xac0dc47918792 0xd6601683588373 0x61a0ebc03d03ad 0xec0764187811e) (w 0x75601e81d481db 0x3aa074c03b01d1 0xec07340eb8076 0x1ece01f87b281cf))) (q (q (w 0x1220c5c08f0315 0x23c0c440498072 0x626048827c811f 0xdda066c0290199) (w 0xec056427d807e 0xdde016881e815b 0x2ea40fc6011105 0x7c02240bb8042)) (q (w 0x10160458404808b 0xd4a00fc01f0085 0xdc1b04043804a 0x6c601181b086a7) (w 0x1ed213ac08904e9 0xcc06f436189ce 0x74e27581d281bf 0x21623dac28b0fc5)))) (q (q (q (w 0xd43c040af815e 0x183630680068f03 0x1a307c60f000d 0x188c02740078c22) (w 0x1886310804e8c23 0x1b2027c627009d 0x18c403646238c5e 0x189e34c863e80db)) (q (w 0x18da317c6990ca5 0x1a6c33a46318d36 0x18fe34d86888c6f 0x18e230cc6970c31) (w 0x1a5c32146398d2e 0x193e34b864e8c87 0x183a306c6970c19 0x1a44308460f8d22))) (q (q (w 0x188e34886228c23 0x18f2036c68300d9 0x199c30d463d8cce 0x1e33380068c37) (w 0x6a027c667009d 0x1e400d403b8076 0x194e34e801a80f3 0x6a017c02f0035)) (q (w 0xf400d40398072 0xfe01f801a807b 0x6a03ac0750035 0x1b4c00d407780ee) (w 0x19d636a801a8ccf 0x6a341c6ed0035 0x1b7400d46898dc2 0x1a5e378801a8d23))))) (q (q (q (q (w 0x6a34cc6d90035 0x1bf400d469b8dea 0x1b4e37c801a8d3b 0x6a36ac6e50035) (w 0x3c040401b8dd2 0x460088080801f 0x202009c0130101 0xc402240818d42)) (q (w 0x7e018801e808b 0x7a022c0850089 0x9c024401f810a 0x21600e86528093) (w 0xe2017c69f005d 0x1a943334039804e 0x199e35386748ca7 0x1a0a040c6a70101))) (q (q (w 0x1acc34446758d7e 0x1a2635786908d07 0x1a62348c6c30d2d 0x1b1c34d46978d56) (w 0x1a6e367869c8d33 0x1b5234ec6cb0da5 0x1aec00d46a18d6e 0x1a9e0d787ba8037)) (q (w 0x152a35fc185065d 0xd2211dc5430476 0x9040dc43498766 0x314120c29b0532) (w 0x11f411d80628d97 0x10f415446d388d2 0x13540e285c50a16 0xfc01e851e887b)))) (q (q (q (w 0xac014829e8dab 0x1b7602f81248db3 0x1b2e00a828f0d95 0x1b4a370c2350a89) (w 0x11d2080c10108f2 0x32c3c886d3824a 0x1452372c433085e 0x5cc07646e989d2)) (q (w 0x1bb627685c881db 0x1bc62d485af0a85 0x12fe261807d097d 0x1dc2261c4ef1135) (w 0x17ba37ac73f10c2 0x135c27b46f9861a 0x21523f1c6990dfb 0x153c27b485985b6))) (q (q (w 0x1dd2441c7ff10c3 0x5bc092489b8dfa 0x242e2a787749213 0x1374078489b9136) (w 0x24361fc827c81e3 0x113a487c17301d5 0x1692488c03f0076 0x169602d8057091a)) (q (w 0x85a489c5210a29 0x1fc1fa854b0476 0x245e47f8542922b 0x246610a88ff0a89) (w 0x16da48dc8550d31 0x18aa1c2c3850716 0xb6c194462b842a 0x247e1038546923b)))))) (q (q (q (q (q (w 0x1daa490c2810549 0x1d6a491c7630926 0x248e4918497093a 0x1712492c4930e85) (w 0x13543a9492789aa 0x24ae1a884209253 0x1a9a496c6430c59 0x154c119492f8aa6)) (q (w 0x27409681108467 0x4433a493182a6 0x1c463888013001e 0x24ce0458087099d) (w 0xb5c13981fd0465 0xc3c30f4233835e 0xc3415349358622 0x3c60e280f0926f))) (q (q (w 0x1dfa49cc4010991 0x171249dc1c3037e 0x138e271893d8832 0x24fe38986ef0c3d) (w 0x1a2e2ae804f0d15 0x1e524a0c41b0c19 0x13ea4a1c40f0822 0x145220fc5bf083e)) (q (w 0x15e42f649458b0a 0x25261fa8790928f 0xf24a5c5650bc1 0x132a4a6c013001e) (w 0x5f4195494f8306 0x13bc105854492a3 0x255626b875e92a7 0x195608986550405)))) (q (q (q (w 0x37a3f8c7f10991 0x24b615388f9125a 0xd36207834d0841 0x18a441683510851) (w 0x256619c85c492af 0x256e128825703c5 0x1d8a3ebc4590fad 0x67c10b495d8816)) (q (w 0x18341a6882c92bf 0x18224b0c6290c5a 0x18224b1c40f0822 0x2e405a882d069a) (w 0x25944b1842292cb 0x6bc4b2c6290efa 0x25a629087f892cf 0xd3c41680b70c11))) (q (q (w 0x258c211842106a2 0x3ea4b5c6290efa 0x12843f840fb8172 0x14b629682028fe3) (w 0x110a4b6c6451059 0x1a224b7c417013a 0x126c3be49718022 0x274089497382c2)) (q (w 0x514085497582b2 0x25e616d886c92ef 0x25ee16e855b0b9d 0x1a9a49bc281126d) (w 0x89415d497d8ab6 0x1512112c2dd0b9e 0x1e143b242dd83f6 0x26060e2892092ff))))) (q (q (q (q (w 0x118a4c1c16f08e9 0x260c2374985821e 0x261e20584409307 0x10ca4c4c4130b89) (w 0x115c219498b88f6 0x263e04b80de931b 0x141a4c8c455085d 0x108a270c4e1037e)) (q (w 0xa9c4968411012e 0x61419649938502 0xb7e16f85d0932b 0x17124cbc04f0cfd) (w 0xcc222499989ba 0x135c2e2499b806e 0x6441108202933b 0x80e20684628323))) (q (q (w 0x200a110c5850a2d 0x4c01d44ab8956 0xd5c4c8499f8022 0xa9c12a82a89343) (w 0x26960b0877c9347 0x5ac07349a787ce 0x34406a87809353 0x171415382a509be)) (q (w 0x26b630589a69357 0x194631286510361 0x25124d6c0371359 0x5fc197494589ce) (w 0x98c47d49af85c6 0xb4a47dc7e905a2 0xb424d8c2cd0472 0xbcc3de49b38282)))) (q (q (q (w 0x1ef62f085df05e2 0xbce17882f300c5 0x1dfe1ae835f0efd 0x17524dac2d50539) (w 0x61a4dbc55b05c2 0x26e6081816982d2 0x11d24ddc28b0d05 0x1f7c4dd49bd87ea)) (q (w 0xd441a7878e937f 0x270e03f831a9383 0x150a4e2c5970bf1 0x5940c349c78abe) (w 0x1e520b2c10b0212 0x61a4e4c4d909b6 0x9c085810901c6 0x6c2084c0570052))) (q (q (w 0x19364a1810b8c9a 0x1aec33a84130bb1 0x1b1c25e84b909ba 0x164c2c386910102) (w 0x17e42fd858d0b2a 0x2417b830d0d9e 0xa2c359800d0016 0x273613f879e9397)) (q (w 0x3b44e689b90d55 0x15c01480270012 0x1a5a4dcc6bb1396 0x59c0b881030f3e) (w 0x17dc2ca85930102 0x9c35d89b90bf6 0x2c004827f0052 0x114a4dcc9cb001a))))))) (q (q (q (q (q (q (w 0x1b1c0b884dd1186 0x164c2c386910102 0x17dc2b7858d0b2a 0x3400580090bf6) (w 0x111c08448c39372 0x5a443686ab0206 0xa401389b91186 0x272c36c82d500ae)) (q (w 0x11ec24b86748207 0x340058009086e 0x2582084c02d0052 0x65404e812d043e) (w 0xcac194815b04a6 0x17b43f58921054e 0x1a7c00e831f0576 0x1adc096c27f0d4a))) (q (q (w 0x1b3c17a880f0212 0x1acc16a89cb0206 0x16402b828b0db2 0x5d40b782ce80b3) (w 0x94e0aa861e8207 0x1714223c4f30841 0x1b662c2896889e7 0x19d2279c4f30b99)) (q (w 0x12f425c86bb1312 0x230e006800b0012 0xa9c35d80db0efd 0x5c42298607039a) (w 0xd6c46185fb05ee 0x13740a785070a0a 0x161c34880810d8e 0x742c685950b26)))) (q (q (q (w 0x2413f86a50d3e 0x1b1e2b7800d0016 0x1b1e363888d0d9d 0x6ec446c3030549) (w 0x61434b48c384fe 0x3400580091313 0x7dc137832d055a 0xc0c15281c50d5e)) (q (w 0x1a4413f80270056 0x171c02c88c30a2e 0x34004800b0d8e 0x72c4b189aa8d5f) (w 0x148c15686910d2e 0x34005801d0012 0x2672461c6a50d3e 0x7140de857f12c6))) (q (q (w 0x7400488c30d12 0xa9434f800d0016 0x1f7c34e48c391f2 0x1a5446186a10212) (w 0x57c47c877d0c26 0x1acc40787870fd6 0x1abc18182a70516 0x2413f86a50d3e)) (q (w 0x1abe02c800d0016 0x19d4350847b086d 0x2c00484130816 0xb60168029001a) (w 0x1a440e681cb0efd 0xb4220835b0a3e 0x7435d80db01ba 0x242e386a50d3e))))) (q (q (q (q (w 0x17dc248800d0016 0x9fc15281bb054e 0x1abc36785f905ee 0x115c355402d8d8e) (w 0x178c244888f107a 0x16c01684b3052a 0x1b3c2fb849100ae 0xb602c86c70d5e)) (q (w 0x2043ef88850d05 0x3400580090976 0x1b1c2fc85f702ea 0x104c27986b680af) (w 0x1a7413f86750b4a 0x166004800b001a 0xb6c2ea88d51235 0x20444282630d66))) (q (q (w 0x5d42e38059096e 0x1aec36385f90bee 0x34016869d00ae 0x1abc36780090016) (w 0x18044df869c805b 0xb4004800b001a 0x15e1098544805b 0x96446982530995)) (q (w 0x1a9434f801d0bd2 0x1663f885eb0bde 0xc4c02dc8f90bd9 0x24d402d877c8103) (w 0xa2c35982df0c16 0x15643f880590946 0x742e885cd0462 0x1b3c13f86a50d3e)))) (q (q (q (w 0x4244074059805a 0x16434e802d0d9e 0x166006800b0012 0x136c0c7841f0b89) (w 0xb5c16c896512ae 0x2484096899311f2 0x9fc352869f003a 0x128c3f280590d6e)) (q (w 0x1b3c3c382fd0bde 0xb436787f1005a 0x24005800d1376 0x16616d85ce805b) (w 0x113202dc17d0995 0x4dc43c410988b2 0xcac0998878825b 0xf044404253825a))) (q (q (w 0xcb409a8328852b 0xc4618888f48627 0x173220fc0dd0885 0x184433245a58ab2) (w 0x19d608682cc8ccb 0x1abe18a80d5054d 0x17ba359c0990221 0xc5618a82a702be)) (q (w 0xb4a363c5770c51 0xc8a367c213062e 0xf9c282483d84d6 0x235629185169187) (w 0xa9247ac1d10a39 0x103421141c18382 0x5e4082898891f3 0xac14e82d50656)))))) (q (q (q (q (q (w 0x9c006800b0012 0xa9c067802d0052 0xbac448869c9237 0x246c17c8683053a) (w 0x3400580090056 0x108248dc02d0052 0x26d42e84935869e 0xb4014802b1327)) (q (w 0x1a5c06c82aa933b 0x26e6175829c9357 0x26ee01680290056 0x1a0c4dd899d0d39) (w 0x3448d8281133b 0x222248dc0090016 0xbe44ce49bf81b2 0x2676004800d0016))) (q (q (w 0x272e26883dd0809 0x26d24e6c185111e 0x26d601680290056 0x1a0c2ea89bb0d39) (w 0x2c004899d1242 0x149c0fb49bb801a 0x22524e7c0270056 0xb4014802b08b6)) (q (w 0x157c2db40299236 0x175428c869d06fe 0x135c29086990b0a 0x71427c86c309a6) (w 0x6ec4e7868903b6 0x26d4194826f1376 0x24005899d1236 0x10442e2402d801a)))) (q (q (q (w 0x116400d4519850a 0xa9c06880db0d56 0x2c004891b050a 0x2622355c99d001a) (w 0x34005800908b2 0x6f44b046c39236 0x221c155844507ce 0x1a7c00e80d902f6)) (q (w 0x2256205899d0d4a 0xd3c0f281bd0c19 0x7c05d842509ea 0x1a7c00e86190c72) (w 0x1adc0c188950816 0x1aec34482710052 0xca411586ab0d86 0x26744da832b005a))) (q (q (w 0xa6006800b0012 0x188424d83c30991 0x60c0be80290c5a 0x1a7c00e868904e2) (w 0xca4016822b0d4a 0x26d419586c30d76 0x2674006800b0012 0x6ec15689aa803b)) (q (w 0x7429389cf03f2 0xcac13786c30d76 0x9c01589b50652 0x340058009133a) (w 0x17fc2d485fa8013 0x5540ab85ee8017 0x166c25b85fe801b 0x9e1fe8542803b))))) (q (q (q (q (w 0x102c222402988de 0xec42c485428057 0x104c2498442805b 0x1a7e25385ee83f3) (w 0xe4a253c4a70885 0x9bc2db46a58802 0x15c42f646ab8802 0x129e20984a68d6f)) (q (w 0x78a35dc2e30ba1 0x1a5a139c273035e 0x124c22046c3911e 0x18042fc48958826) (w 0x26260d5878e9237 0x256c283499d835e 0x8ac30549ab8386 0x24ee49d877d03c6))) (q (q (w 0x26263dd86a71311 0x26d622283e70885 0x26744c489ab1275 0x265434b493b89aa) (w 0x139c2cb851e9377 0x26961ee89a4939f 0x4124e8c13f0249 0x50416749d388b6)) (q (w 0x242b242cf8296 0x18e00480628acb 0x1fba3ccc0090f31 0x2441047ef8012) (w 0x233e00488ce9043 0x234247fc00911fd 0x2436a48d18012 0xfe004803e8dab)))) (q (q (q (w 0xf2488c0091221 0x2403c403d8012 0xee004803a80f3 0x40203ac00900e9) (w 0x2448b41018012 0x1de0048076922f 0x2462315c0090c55 0x244a649198012)) (q (w 0x252e004894a929b 0xbca4cfc009133d 0x243de42f38012 0x1d744c087428013) (w 0x4c00786968f7b 0x11c24eac6ff0022 0xa0c30649bd937a 0x148c0ea49d78a32))) (q (q (w 0x276e45e874a93b3 0x74629181d10a2d 0x178c2ef82ef0fdd 0x277e14385c493bb) (w 0x1ba407084eb0079 0xdb43e489690a3a 0x106620c894093c3 0x25061e9814b00c5)) (q (w 0x18a4f1c6130d29 0xba403149e5848a 0xa2c14b89e785ce 0xa5c0a389e493d3) (w 0x8542a441478536 0x1d34078874893cb 0x229617588a481e3 0x1dfa4f5c0c90865))))))))) (q (q (q (q (q (q (q (q (w 0x96406b80d30326 0x129c47285c50882 0x20c35184130d3e 0x1c62069c4d50da2) (w 0x153c45344a78b0e 0x1a7e04980910a9a 0x199a453c12308e9 0xedc23884ef0156)) (q (w 0x125c41583450e22 0x1274387844b089a 0x1bc03980550922 0xd041ac49ed80e2) (w 0x15b60d4856c93df 0x27c627780c50ccd 0x199a4f9c53f08dd 0x21c406284ef09da))) (q (q (w 0x17c42de49f5886e 0x16f604980910b6e 0x13dc2a789f10e31 0x16f41c584330be3) (w 0xd2c269805513de 0x31421b49f78682 0x27ee33d840493f3 0x11841e2860b07b2)) (q (w 0x10342e688d30842 0x27f626480830d46 0x4cc4cbc9970809 0x102c43c82950f8e) (w 0x27f438884b30e1e 0x1cc4be84c90996 0x20c038806f0d46 0x2272099c49109a6)))) (q (q (q (w 0x4cc385842f08b6 0x1c5429387030922 0x4ce4fb85bd0a42 0x4ca14ac9f5085d) (w 0x2444504133915a 0x1c8424885cb0126 0x153c27c41338266 0x134c38c80bd0b7b)) (q (w 0x1c2c47c87109143 0x2cc05380c508e2 0x4cc038806f00e6 0xe4c43f85b68267) (w 0x23427c854d0a4e 0x21fe26980930122 0x171c43f81a91325 0x6e44c9487f8266))) (q (q (w 0x14c02a89ef10fe 0x139c38a81330b8e 0x21fe27684ef0cce 0x16dc2b785871061) (w 0xe2c22a854d0e1e 0x21fc21b834b09ee 0x134c04980910266 0x228427684ef0cce)) (q (w 0x153c43f87188267 0x4cc21988318b9a 0x20c620e883090ff 0xd2c43f84d30be1) (w 0x20c4385842f0682 0x172c45441338266 0x48c16841338266 0x1c741b182948be3))))) (q (q (q (q (w 0x264413e42958266 0x4cc40f871c9063 0x1c444f985b690ff 0x1c84263849d01a6) (w 0x13dc27d854d10fe 0x1bc03984e70e2a 0x134c049809100e2 0xd2c099871d06c6)) (q (w 0x1c3c22d86ff0716 0x13ea069c29508aa 0xd2c26980d3017a 0x20cc43540d3852a) (w 0xd8c26988110e42 0xa541a581330e3a 0x131417586e490ff 0x13dc2a685e510d6))) (q (q (w 0xd8c269806f00e6 0xa541a581330e3a 0x1f0c22580a501a6 0x34c219829506fa) (w 0x1c3c099871d06c6 0x18042dd46e590fe 0x20ec28287210ade 0x1c7426980930122)) (q (w 0xdb438a835b0266 0x34c049808d072e 0x1c6443f870f0dca 0xd04069843313e2) (w 0x4cc38e8363052a 0x7bc14d887b01a7 0x1c40d181d703da 0x11720ebc5010b8e)))) (q (q (q (w 0x2340fa80d3055a 0x232412941ed8122 0x7b4381899d103e 0x1c7436880830d46) (w 0x34c385870f0266 0x13b433380950352 0xd441a780bd09de 0x1c2c26984f70f76)) (q (w 0x8ac19441ed81a6 0x18844ef860c83df 0x134c36880830d46 0xbac383870f0816) (w 0x1c741b1854d0bca 0x1c2c1a783510266 0xa242e241f581a6 0x94c269840b03ea))) (q (q (w 0x1c1c17c83290456 0x34c385870f05d6 0xd8c2a685e505aa 0x22040f681330e3a) (w 0x34c385870f03ae 0x7b61a2827c83af 0x2341c981d70721 0x34c02a89ef0126)) (q (w 0x75e039850103da 0x63c0fb89670e05 0x23404186a30352 0x34c38586d10122) (w 0xd3c41a41ed8376 0x95c37f81ed09f6 0x1414285845907d6 0x1134229835b0702)))))) (q (q (q (q (q (w 0x75c26980cf02be 0x7b6069870b0922 0x21ac39085e910d9 0x179416a84590dfe) (w 0x4cc38e83630a9a 0x27b4435872083eb 0x1c741b1854d03ea 0x1534435427d8266)) (q (w 0x5840ab832a852b 0x1c741b185e505aa 0x61407941578266 0x70c0038045016a) (w 0x1bfc0ab862d0392 0x19c433784590c36 0xd6c1f383530896 0x20c351827d0a0a))) (q (q (w 0x12440eb843b0da2 0x1c2c27d834f03da 0x134c27c854d01a6 0xd6c0fa844a800f) (w 0x13e4003850b0a0e 0x1e24881d709a6 0x2592079c27d03ad 0x116437f8157039a)) (q (w 0xd6c1f3818f0896 0x8bc07985050a0e 0x1b4404186a30a9a 0x1c2c24881d709a6) (w 0x199a079c00701a6 0x182427784ed012a 0x63c225866d017a 0x141c1ad83e706a6)))) (q (q (q (w 0x134c36886a30a0a 0x72624881d70876 0x55c388853908dd 0x142c12b862d0932) (w 0x1824306866d06a6 0x13bc2768667012a 0x1bc3518073017a 0x134c368808300e2)) (q (w 0x10ec099871d06c6 0x7241f5849103ae 0x27b43d4872082af 0x1244099871d06c6) (w 0x64c15441f58ade 0x7240fa8157031e 0x1c07984f7069e 0x7b4069870b09a6))) (q (q (w 0xe441ad8892800f 0x24c04680f38732 0x34c02a89ef09a6 0x75c22c889c82af) (w 0xe4a003c157000e 0x3bc22e836d0a42 0x34c4f78093011a 0x55e003871500aa)) (q (w 0x1c2c06780e11115 0x1c38a87b101a6 0x148443e84408327 0x24c046870f0816) (w 0x15406989ef0e16 0x64c3eb80070e2a 0x55c37f80070e2a 0x124441587a682af))))) (q (q (q (q (w 0x4cc38e836302ae 0x1c5427384e9076e 0x4ce02a8073000e 0x2341cc850f0721) (w 0x15406989ef0126 0x1e09980070e2a 0x11ba069c18d0ccd 0xa2c14e41338766)) (q (w 0x1724145805082af 0x34a028c00708e2 0x15f42f640d38766 0x157c2ef4193860a) (w 0x75e2b785ec8393 0x146407849100a1 0x227a0f6c8ad0e39 0x179c04980910ade))) (q (q (w 0x7b60f683030bda 0x1cc46080510e21 0x7b41b1806f00e2 0x7b626a884680a3) (w 0x13e20fac1990371 0x153c26b88550ada 0x14e618385ee84fb 0x15b630684a30c59)) (q (w 0x182a2ddc22904e9 0xf0c268461b85c2 0x8ac118832e8ccf 0x1b9647984208cdb) (w 0x10da3d3c4d509ed 0x1f2438747b190e2 0x1f12415c0cf01b2 0x111438747c58b1a)))) (q (q (q (w 0x1f1241ac35b06da 0x14439080070376 0x1443e287209077 0x63c27c4871800e) (w 0xa2c3cd418f89b6 0x1ec63d8842e90f7 0x1c41588b70551 0xd543d8482b9076)) (q (w 0x11741ac83988f63 0x15428a87f906ce 0x16340038093011a 0x20ac028872101de) (w 0x1446288887080ab 0x540d08199119d 0x147c03882af03aa 0x210c3874199800e))) (q (q (w 0x20d23fcc83b06da 0x1fe438785c301b2 0x1494288819906da 0x156077882b00aa) (w 0x182c0ccc67b1399 0x17342ad85590d76 0x144638e80830d46 0xa5602882950e41)) (q (w 0x6ac0ee8853100d 0xd6c381850b0d4e 0xd3c1cc83910a4e 0x1eec27b80bd0696) (w 0x2174049808d052a 0x1c5426a881f0e32 0x144390851100aa 0x77628883630e16))))))) (q (q (q (q (q (q (w 0x2f41a588310721 0x23403987bb09ee 0x153438a84d50126 0x207c3d886010bbe) (w 0x1541b180510e42 0x93c13a405583ba 0x1c1a0eec32b065e 0xa562e4828b00b2)) (q (w 0xa5202ac0550a21 0x1a7c3904295800e 0xa5638e829500a2 0x13e41a580bd01e5) (w 0x2342ef854d09ee 0x1c6426b83630126 0x2360288721103e 0x14439085210f81))) (q (q (w 0x240a046c08d0e2a 0x2f6156845b0192 0xa72079c2f901ed 0x23414a40f78192) (w 0x153c25385b6811b 0x1c8404980910a9a 0x1512048c5cd00a2 0x149c0484093842a)) (q (w 0x34c38842958e3a 0x108c47c882d1286 0x32405f870b0d76 0x1bc35180730166) (w 0x1bfc368808300e2 0x6e414e405580aa 0xb5438382150516 0x151402985d10fbe)))) (q (q (q (w 0x1bc402a85a90b5e 0x153c38c80070122 0x2342e6855b0ab2 0x14e22d8432800f) (w 0x1e38e8295000d 0x1a02ac66505c9 0x144390808d0c02 0x14617585e4800f)) (q (w 0x200a037c19b0371 0x5f442740718942 0x20e186892080e7 0x1fd2046c0111299) (w 0x4436a4091800e 0x34e003800f0026 0x4400780130d21 0x2ac4d44295800e))) (q (q (w 0x129e130895e86c7 0x269a288c4ef13c9 0x22c4d24665806e 0x7462c881d08d3f) (w 0x24fa351c3fd1229 0xdc3bf46d18d82 0x1bfe011899c8dab 0x122a381c5c113ad)) (q (w 0x18a243c48700be 0x220a245c007027a 0x1c04647078a52 0xd62134c269011b) (w 0xe5e1ca8397079e 0x44009800f0d39 0xf44247470b800e 0x208c23b846f0282))))) (q (q (q (q (w 0x1c007899e8e1f 0x1c6617c89788e2b 0x123a38ec0ab0249 0x504092472180ba) (w 0xc6a3bfc47708de 0xf2c1db47b182e2 0x1fd626b88608f83 0x118412c83e51049)) (q (w 0x1df21f2c5ef0bd6 0x28c088461b8c36 0x39607280748147 0x16e23fcc40b0bb1) (w 0x164c2fb481f84ee 0x11840ad86b29057 0x5b423846b388ce 0x20d61b4844a9063))) (q (q (w 0xb4241dc4a30c3d 0x5d441848438236 0x5ae0b5871c9063 0xed238ec5a10bfd) (w 0x252a427c3f30686 0x1c23f848105e6 0x2186131821690a7 0x151c2fc887189de)) (q (w 0x21f60038587122e 0x151a43fc2f91171 0x1a0a438c54310e2 0x1c008800f0026) (w 0x150c13282169107 0x5d4480488b8a92 0xb2c13285fe9127 0x294073489d862e)))) (q (q (q (w 0x22a60a0816a9143 0x22de23b87d308de 0x4c4b848c987ee 0x116407348f3800e) (w 0x1512480c44b08a6 0x265a48ac0070aca 0x279a49fc4c9129e 0x90c14e494d800e)) (q (w 0x16f626b85bc92bf 0x10d20a2c1450865 0x11e4031496588ae 0x151a4b3c00708fa) (w 0xdac04849718abe 0x25e62c687c50a2a 0x4c008803f0a39 0x264e003808d001e))) (q (q (w 0x14842c7836b0a39 0x103c2088780933b 0x15960038564933f 0x1eca031c00700c5) (w 0x1c02447b3800e 0x1e6600387988093 0x20823f7c0070fdd 0x1c3464821800e)) (q (w 0x23fe00388fe8d1b 0x4a468c00711a1 0x1c0074013800e 0x460038010801f) (w 0x18aa48bc007122d 0x1c48c462b800e 0x252e003894a9233 0x22179c00705e5)))))) (q (q (q (q (q (w 0x1c4ee4009800e 0x269e00389e8934b 0x25020a3c007028d 0x3040294007800e) (w 0x16242c5800e80a7 0x250616488608183 0x5b417682090595 0x22324d4c12700c6)) (q (w 0x7ba4ebc283037a 0x1fac41241ef8462 0x16bc02848258bda 0x187414e49dd934a) (w 0x18044d249e5852e 0xbbc1768062934b 0xb440b6812685df 0x846108801093cf))) (q (q (w 0x177c2b4c56905e5 0x120c17949e98bc6 0x15a44f6c5e10bbe 0xbb447e49f19042) (w 0x46c1d5806291fb 0x91a4f9c47108de 0x1fba4fac5b30b5e 0x1444fbc299018e)) (q (w 0x17744fb49fd85d6 0x1b1e2bc86c68bbb 0x151c2a181a7042d 0xa3c146869a93ef) (w 0x162c13c85b693ff 0x13ac274803a84f3 0x34c28784529403 0x4400d450f9326)))) (q (q (q (w 0xfa4c9c013001e 0x280e1b98375001e 0x3ea445c3b31115 0x4c34d40fb82fe) (w 0x97c2dc417f801e 0x281e1b9851e940b 0x2352504ca010076 0x197c0ee48d58b1a)) (q (w 0x20d622a883483bb 0x442505c5951235 0x48414a4a0d8c8a 0x284630089f0941f) (w 0x114a4f0c52113c1 0x3244b24a1381c2 0xbcc0db829e942b 0x32421983d111a2))) (q (q (w 0x27aa50bc457142a 0x171c14d4a1988ae 0x27fe4ff829c9437 0x28764de879108e9) (w 0x17824dcc28b1371 0x5fa50fc2f10ad6 0x15d4283417f8022 0xc2c3be4a218386)) (q (w 0x99c19143098612 0x210e4a688428617 0xa2c2a2856111fe 0x18c1d589169447) (w 0x289e1e98542944b 0x11ba514c4eb0b91 0xab40664a2b9046 0x1d72516c297053a))))) (q (q (q (q (w 0x12743b04a2f893a 0x62444f4a318eee 0xff403f8051113f 0xf3c29387891456) (w 0x641ac882300c2 0x28ae2108758879f 0x10cc30e81b5134d 0xe9c1c5852700c6)) (q (w 0xe9e4de811b0f12 0x1caa30ec89b0eed 0x28bc2f7489b932a 0x1874064889b0d6e) (w 0x10cc30185b904de 0xd2c41a85e505ee 0xfdc1f6838b0a42 0xb141d3846f0762))) (q (q (w 0x226244dc3cf137a 0xe9c44cc61d0922 0x226c1fa85110696 0xf3c4de82c50bca) (w 0xc8425b8472874f 0xd64411805f024a 0x1fc03e8019002a 0xdf422543cf874e)) (q (w 0x102c3a0489b8716 0x13743a949a78e86 0x13742834a338eaa 0x147c0d085c88a0f) (w 0x28d61c584328343 0x26f451bc125027a 0xf3c1d3807d002a 0x4f609e8124874f)))) (q (q (q (w 0x11ca1e7c0150da5 0xf3c239c17502da 0x1b4e3ff84fa879f 0xd64411805f079d) (w 0x1e743b843cf8032 0x98c2a249bd8e7e 0x17bc30e4a3984d6 0x144451ec4911477)) (q (w 0xb1423a4a3f85ee 0x14451f4a418bca 0x11bc0ba8011062e 0xf3c1d3834b1046) (w 0xc5c18c8010879f 0x5451b8a1c947f 0x28e251bc07b079e 0x4451b8a4389de))) (q (q (w 0x91a51bc3a71062 0x98c1ab8063036a 0x2874162811b04be 0xe9c1e788310022) (w 0x20c40088a43146e 0x18417a43a7874e 0x113c26343cf80be 0x16e42f98602946f)) (q (w 0x290e12f826b070e 0x4f2522c3410b91 0x290c2374a47814e 0x17cc2ef4a439046) (w 0x5ac09f85e49493 0x1fc1be84c7089e 0x290c2378a490716 0x290e03d882308ea)))))))) (q (q (q (q (q (q (q (w 0xd62524c9d10bc9 0x11d4009800f0dba 0xc8441187890dbb 0xc86521882308e6) (w 0xb1c521ca4500ed 0x208c1d384750246 0x153c3f14a458642 0x292e38587e38d32)) (q (w 0xd2c3c48013001e 0x11ba526c82308e6 0x208c17b834b147a 0x6242dc4a4d949a) (w 0xe9c5228a4c949f 0xc8619088231482 0x5b4520ca471469 0xa62190c321143a))) (q (q (w 0x15c43b74a45855a 0xcfc03c4a4d8ee6 0x4c5254a518f22 0xc8a525c3170f12) (w 0x20c41a58a4b1486 0x294416285e5058e 0xc841d38a1d0246 0x1d0c44387228643)) (q (w 0x1fdc3544887934e 0x1cd63de87348fef 0x3c63a380f10e61 0x229a3dec28f112d) (w 0x11ba44bc00f07ea 0x1a6a521c7a114a2 0x247c4384a4b8bde 0x208c36e4a5184d6)))) (q (q (q (w 0x27bc03088708dbb 0x1b7423786a307fa 0x1a8e411847314a2 0x1dec03b838b0f71) (w 0xe9c19086a304d6 0x1b7652084708d47 0x16e413789eb1375 0xc6a3dcc013001e)) (q (w 0x3a351c8310d46 0x1dec03b4905920a 0xb2423a49bb84d6 0x12445254a418a8e) (w 0x17d41fe80131497 0x229c23789bb1482 0xe9c17b882308e6 0x27d2239c6a30642))) (q (q (w 0x17dc4fac4fb0352 0xa5426a85c90a7e 0xf4237834b139e 0xfc16389f3041a) (w 0x1e44188471058a 0x1a8c3d0813300ee 0x75a01ec3a70642 0x1ee20ebc69b05ee)) (q (w 0x75c2a284d313ea 0xb141c58387007a 0x11c403b8079041a 0xd2c09987a113e6) (w 0x1a8c19083a705ee 0x131a01ec4731062 0x14c21988a10f86 0xc5c4dd838b06fa))))) (q (q (q (q (w 0x1a8c19083a700fe 0x14e01e84731062 0xe1c1c582f70f71 0xe9c2f985f5096e) (w 0x11cc418803d00a6 0xbdc1aa8a4a83af 0xf40298897074e 0x75c23988310d46)) (q (w 0x14e4a6829c807b 0x75e0a0816d0249 0x17d425b8a050025 0x75c23b81750be6) (w 0x22043b04321802e 0x75c23b43a78eae 0x208c1bb801708e7 0xd2c1908a3d007a))) (q (q (w 0xddc1c3882305ee 0xbcc2f04321807a 0xc8423b831d0be6 0x208c1bb801703ae) (w 0x2ba0ebc03d07a2 0x11dc09280af8a42 0x11f403f807b0f22 0x11da190c03d03ae)) (q (w 0x1a8e03e816d0f22 0xc8635183210635 0x4c008800f0fc5 0x28143f1c70b0f73) (w 0x12dc2fa85f302ea 0x11ec1a58321070e 0x75e18e803d03ae 0x13ea135c26b1409)))) (q (q (q (w 0x174416a829d0352 0x1dbc4c0873c8643 0x171c19088318e96 0x148417b8a3909a6) (w 0x1b2c03a43218a4e 0x1ec40b38105055e 0x254c29383210636 0xd64216847b12ce)) (q (w 0xf441a585870ef6 0xf40eb838d0716 0xc86058807483af 0xe3645d84c300e9) (w 0x75c18e453f8a7e 0x1d044d3842083af 0x5240a5829c8f63 0xa3414789109143))) (q (q (w 0x5c1d984729223 0x11a42fa854288e7 0x1f363e687428beb 0x1a824c0c1710e29) (w 0xddc01e49a79102 0x14e14580529377 0xb4409187cf0d21 0x14c0d48237036a)) (q (w 0x28164b3828b129a 0xc862e384ef0641 0x10b40eb834b1409 0xf41e885211376) (w 0x1a8e0ba86a29377 0xffa502c49d0ebd 0xc6400984b70b26 0x16240094a3d862e)))))) (q (q (q (q (q (w 0x5d444c8a390ef6 0xe1c51e83410696 0x75c4dd833f067a 0x6a436948998e1e) (w 0xc8c131825f048e 0xd2c35182ed147a 0xe1c4dd833d067e 0x75c01e87990a42)) (q (w 0x8342a446d39132 0x22643cc86d3147b 0xd0419f81d7007a 0x6dc123403d9376) (w 0x26ec1aa803c83af 0x98c12f8246807b 0x1b4e1a088ae848f 0x22662e888291199))) (q (q (w 0x16542fc85b304d9 0x13c40d380110346 0x1b7403e8790834f 0xbe4418426d88de) (w 0x16ce44c84f18e96 0x3c09249bb8a42 0x26ee29389ba9497 0x21ac529c47b06ed)) (q (w 0xbf43a449bb9376 0x295e17e874a94ab 0x3c417e87e50e69 0x1484293889b0c3a) (w 0x13ea078c9bb0696 0x1fd43a44a5989ae 0x1dcc2b887868feb 0x1fd252dc74b0ede)))) (q (q (q (w 0x1fd652d85ef061a 0x29542b887070edd 0x1fd430e4a5b8bd6 0x1fc1fe889e8feb) (w 0x296c51d4a5d898e 0xd2c24887f49477 0xd2c29087f494b7 0x3c607884911376)) (q (w 0x9b6237826d1045 0x262c0b7c16f148d 0xfa418447f5943a 0x235c15281ab0c12) (w 0x171427d840f0dea 0x1cfc3ac8281038a 0x1b3437d874d0ee2 0x2bc484498b8e3e))) (q (q (w 0xd64411847500be 0x294c136838b0fea 0x168c44f40af81e2 0x1e72078c07d00f6) (w 0x1a44344868305f2 0x168e523829c84db 0x1841e784750372 0x1a0a3fac3591046)) (q (w 0x27ac06286970e32 0x172427787f50866 0x149c290838b09e2 0xf4057800b0972) (w 0x10cc054826c9377 0x1bc42a28823034a 0x17e44dd85c704fe 0xf405785210b0e))))) (q (q (q (q (w 0x1d2054c38b0a4e 0x122c05381a592a6 0x2a4ddc4710dba 0x8e414e4a5f807a) (w 0x11a42e38547046e 0x259c2168a5f0202 0x2bc054858706ee 0x11bc0b784748153)) (q (w 0x1a6c37c868282df 0x32c062806312a6 0x26ee4dd8a618922 0x150c46384ef0fe9) (w 0xd64411805f08ea 0x10cc53086dc8feb 0x2a41c587f506ae 0x7b414a46dd815e))) (q (q (w 0x162c060858911e6 0x2bc29086dd0ade 0xd64030889e83db 0x26ec21946dd80f6) (w 0xe2c05486dd06ae 0x1b760f680af070e 0x7b436e853f1305 0x69403141ed815e)) (q (w 0x7b20d2c115023e 0x10542a241ed8a4e 0x16e411a823d047e 0x10563ef8682847f) (w 0x162400886dd8d3a 0x180c11f858b0182 0x8fe301823e8183 0x1fd6277820b0a91)))) (q (q (q (w 0x11dc0b9828f0161 0x14fc3fa8075023e 0x259c1c380c1047e 0x2bc0f68377085a) (w 0x8442a240a98152 0x161c48d40c189de 0x2ac03f8a3683db 0x11d44c189f71212)) (q (w 0x208c02f806108de 0xbca108ca5306b2 0x17942d4821106ae 0x2a452981ed0392) (w 0x2bc1be838b007a 0x2be1fb87908153 0xa720f6c28d1451 0x11ba0f9c29903e6))) (q (q (w 0x1d2108c5ff015e 0x81c2a2411f823e 0x167448f423f8b3a 0x14fe37c874686fb) (w 0x9962a182650a91 0xea3fac2af0481 0xbcc2f240a5814a 0x46403b8216913f)) (q (w 0x1084350491b80ba 0x1cd24fbc0111377 0x9b239ac74305f2 0x18a136c27f051a) (w 0x12e452f4a29847e 0x294e24e8742946f 0xa2013c3b1004d 0x1e1c3e640298762))))))) (q (q (q (q (q (q (w 0x25764ae87588f9b 0x28aa52fc2fd0e8d 0xbe43a64a2b92ba 0x2ae055803a94c3) (w 0x17bc52a857114bd 0x297e2e8877294ab 0x298e3af88810ea9 0x9b2532c15d0ef9)) (q (w 0x714465426d851e 0x291a534c73314cf 0x5bc50e879100fa 0x29b60b7843294d7) (w 0x187a512c5871449 0x4dc2e84a6f8326 0x103c20886ff0852 0x1d426a89f709f6))) (q (q (w 0xbc329869d00f2 0x1a84344869100ee 0x28dc0d388ae8dff 0x149c37f85110f12) (w 0x14445383590772 0xf405488230696 0x3c452e846e93ef 0x1bfc030851100a2)) (q (w 0xd2c45383590772 0x15c42f540f180a2 0x187452f87070ede 0x4410782cb05aa) (w 0x11bc4c184910962 0x1bfc28889f701e2 0x229c145834b0a4e 0x1441c3803d1046)))) (q (q (q (w 0x14841ac83b90152 0x1e43dc40f186ee 0x83410281210d3a 0x18c16587e90412) (w 0xa2c1a58357129a 0xf421980cb018a 0xe2c054805101e2 0x2534474805286ef)) (q (w 0xddc1e8842d12ce 0x2a401e828b01e2 0x3c610a82d28153 0x18a1bbc2930b91) (w 0x11bc23883c90236 0x3c614880f08717 0x4a1e4c29111c5 0xa64c1802904ca))) (q (q (w 0xfc61f883fd0b71 0x9762dc825d0a3d 0xfc6009818907e1 0xa2c288c94d0595) (w 0x1b4c05445b9840a 0x1bfe52a85ea8da7 0xfc42c8838704b9 0xcf452d85230c06)) (q (w 0x11d400b890900ba 0xcfc4c183410052 0x297a12ec0a90da6 0xe9c19ec707119a) (w 0x1b4c1a583550a42 0xcfc25983410052 0x2922014c25d0152 0x1b4c01484751306))))) (q (q (q (q (w 0xa6054833f002e 0x168a12ec54f0e91 0x135c3b943f193a2 0xcfc014846e8b47) (w 0x12d400940298152 0xd54054433f8962 0x12442f58a2a8e0f 0x1bc42f047b98972)) (q (w 0x4c38387b88de3 0x9c132856f067e 0xa4234834b0ef6 0x26c2013c0a90682) (w 0x99623589670516 0xd0644c888f0e59 0x14841d387e90679 0x9c235803d0696))) (q (q (w 0xf44383848f0296 0x1fa451d433d8052 0xcf4259861d0a42 0x11ac248803d0696) (w 0x1c1c247814b004e 0x1fa219ec02907a2 0x1bfc515461d85da 0x12441a585210c3a)) (q (w 0x4c2ca881e8c3b 0x12dc25c8601070e 0xa419e87990152 0x11ac01e861c870f) (w 0xcf43cc8707004e 0x1eba30ec3870052 0x10444c547af85da 0xd2c37f87590842)))) (q (q (q (w 0x148429387ff0922 0x187419f87af0e0e 0x11ac19e87990152 0x9c1c3803d0052) (w 0x174416d874c804f 0x2a60d48052807b 0xcf601f803b08a1 0x1d2a19fc5870ef5)) (q (w 0x8dc288438785f2 0x264a288c0530516 0x1ec230ec011134e 0x29823bdc3a70fbe) (w 0x20a43b647af85fa 0x1c1c013870e8f63 0x2417989f48f73 0x641a587ff0436))) (q (q (w 0x8e4378400986b2 0x1e644f780090f26 0x1204369812500f6 0x9c3dc8477002e) (w 0x208c01483d106b2 0x9e29080098e0e 0xa6009812108ed 0x1fa416882630431)) (q (w 0x11dc1e5894d024b 0xd6603087208437 0x259a1d6c3ad00f1 0x28e447746d39362) (w 0x15e2c580568de3 0x52c383c3cb091d 0x26c4166847712ce 0x10d2390c1230f42)))))) (q (q (q (q (q (w 0x86c3d047b9814a 0x10da10dc28b0246 0xa4c2f8481f92ce 0xb34235800a8be3) (w 0x233625b882a9047 0x1e821d6c3ad0f11 0x259c2384897912e 0x207e065881e91c7)) (q (w 0x1132474c14108ed 0x14121c0c4530702 0x116c3bc490989be 0x260e3c387408ef3) (w 0x25aa4c5c4550895 0x13842f683e702c2 0x262a4d3c5eb0a0a 0x17ac282835b0922))) (q (q (w 0x27d6251896a93df 0x1b0437787130aa6 0x27de2f685790fd6 0x1c4c37e834f0ad9) (w 0x27dc3f586c10dde 0x15b62f685790a32 0x16bc0138991145d 0x15b237ec47b13e2)) (q (w 0x1ffc181875313ae 0x203c414876f0dfa 0x269a2b6c8410e72 0x1b1437987170bd2) (w 0x1c5c41d46fd8eaa 0x1fac35d86c50de6 0xd442ac84f69077 0x6fc1a9850a9083)))) (q (q (q (w 0x1bf441d49a7800a 0x1d54420819312fa 0x17a44f78a048dfb 0x142c47882aa9077) (w 0x1cec22a88f1838a 0x124424e875f1076 0x1bf63b9873b0dfa 0x18640f486bf003d)) (q (w 0x1a9c0d7822b0462 0xc1427089f50c5a 0x8ae25184a10bd2 0x25ac35fc1ef0d4d) (w 0x15f4316866f134e 0x128424e822b0bda 0x16bc004483b8946 0x25ae23d89f11322))) (q (q (w 0x1d7c4b5883b0ea9 0x1c5c3ff86fd093a 0x1cec3b686c50de6 0x8dc037456d8ada) (w 0x1544a8877c8dfb 0x20cc00449518c16 0x15b440740098696 0x20ce33789a68adb)) (q (w 0x27ca4b5c3ab07a9 0xd428549f18f32 0x1e4c00d49f7806e 0x18a502c20d12a6) (w 0xd441d34a2b841a 0x15f446b43a78eae 0x1aec30541c38386 0x28de25084a30efa))))) (q (w 0x70c26a89f70fa2 0x134251dc97d0b4a 0x28ec045c08b010e 0x1c6c41d87569477) (w 0x13544fb87d11476 0x27d4419862c9077 0x1f4424e84a10946 0x20ce0e184d513ee)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,130306960498860),(4,1049465171712974946),(5,140203370725566),(6,8523096095),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,963876983758012502),(14,1148547112294277310),(15,17716936713),(19,129758010237125),(20,67103463590368790980288686),(21,47834460635158),(22,1062978719844098255),(23,106663500726279),(28,106663500726409),(29,106663500767378),(30,139650460008573),(31,109414427410578),(33,1459212463857246274),(34,17717067785),(36,11275534473),(39,15089778950057228369924),(40,139104060407995),(41,112162736734356),(42,307032101584110996091390001156),(43,1062978719843836079),(44,8389492795),(45,770079),(49,13691617436),(54,14942214005766452543494),(55,94569476980901),(56,8523669583),(57,193141617416390632146481496068),(58,106663500832914),(59,106664373272722),(60,113812473921682),(64,8523235375),(65,8523309094),(66,106663500726277),(69,17),(70,113261375971486),(71,10805821592),(72,113262516822174),(73,8781713157805590405283),(81,10404224894390134603803),(82,106663500767381),(84,112162736603173),(85,106663500800151),(86,98416895131799),(87,131407344656581),(93,1243008891927830546),(94,117109331067033),(96,8781713157804248031390),(102,954848893111279762),(105,8781690634858308944030),(111,10256777031044749778962),(114,968380583385489559),(115,86871620378770),(116,117657945956498),(117,117658348617879),(118,122609909031058),(120,1058450378587398298),(121,483350),(123,959370086669648025),(125,46731190542344),(128,71939757254721205549359317),(129,1004406083547381919),(132,122060220342422),(133,1747420847360221218),(143,986394981894971547),(146,70729097265498519908925594),(150,47834460561437),(153,1058467972988494019),(158,837756402512601234),(162,972894628306198676),(163,1067465274222330020),(171,103366643712148),(178,7969822187946138304648),(180,14966595740),(181,102265051635863),(183,990912328102264981),(191,1144027566728003710),(195,10805821596),(196,97318457409704),(197,10805805208),(199,7248076835),(200,1342130966160039973),(201,8523669551),(204,26307297305),(208,1071983720075411619),(210,589330793994154389098380648603),(211,5172593875297977033331635819888798),(216,1315075283132653602),(220,94569275629730),(224,34088216289321),(225,69825900961833),(228,140754468823260),(232,127008761045161),(233,127558852403363),(234,95668787273890),(235,8707709976289488486569),(238,1819487237759631392),(246,1892515),(247,7315374125),(249,1049442079217098900),(250,94569275646117),(252,6107619350),(257,51683154108442),(264,77077655076579184211435710),(269,70730351788215668036616339),(272,1058473471284887718),(274,562984042241605677),(277,2576121064026979378267221242462212),(281,58827831877673),(285,1071985919098699949),(287,9408902456311715061933),(288,828760199246659732),(291,8707723493685574607012),(297,47834460569629),(302,1053944575775580218),(306,8228243272802927886523),(308,131405465313438),(309,1153051260939133103),(310,1035934579406823592),(313,3020234790),(314,1369121227842879528),(316,8707921676260649328809),(318,101167016157291),(330,1035941175671111782),(359,995399983804268701),(366,1071986469458690091),(367,8389091357),(375,139101912670395),(377,16980213949),(388,14462598669197799194630),(389,139650795888798),(392,8523309087),(393,4161142813),(394,8523235359),(398,17047216314),(399,69823015378970),(400,71032767597954677370699924),(414,8191327264457073377426),(415,1148547663123751107),(416,1135035761441308766),(420,8670987648569087393987),(422,5704884291),(425,1468220762757849154),(428,138553297895597),(432,129208120066218),(433,10403119255),(443,15168135315),(446,9408902456310104449197),(448,128108004565142),(450,1071986468250493104),(451,138550948364351),(453,8191345281054807646380),(454,129207784456351),(459,8560262144282265665672),(467,1135024768069632077),(470,9408830389920308936850),(484,1058450378654703779),(487,138552223965370),(498,2576128493783167442391128959221766),(504,6862990526324183097490),(514,184723389923404),(522,873800593164091517),(524,14647124667723489001476),(527,51682885648415),(542,56630687711273),(547,59930028187730),(569,71032583252144118314819770),(579,138553297944788),(581,112161730027669),(594,56630956449871),(595,102266125508775),(597,69825901322319),(607,139652943790294),(609,1925283),(624,60480052076579),(625,58829979541554),(632,1135033562418184316),(633,68725181661234),(643,60480321019942),(644,5838675988),(647,589329282357246511595123884182),(648,918838790138994836),(649,3187055),(652,6577365011),(662,90069069184355891866329122),(666,60480320782378),(668,8523595807),(671,1035930177400258654),(690,139104127639708),(691,24483625881570601938845702),(692,16980484285),(694,8634125691667782893695),(721,138554169589859),(722,1024077),(729,1135035764394377384),(732,918838790139011245),(733,1369127825113989160),(734,8389484580),(748,6577340475),(750,9335119975917104283801),(760,986391685037899923),(762,631420755329888854089515360447),(770,128658297348243),(771,7382818851),(772,14499438098204019703812),(773,14499483139698522718212),(774,14647012050793696116740),(775,14794586003383372529668),(776,14794631044877875544068),(777,15089787958356128956422),(780,3252489),(781,20770769650273719131777556246398287876),(782,529902417483514685367245750340),(783,1582216129875072045039775274549252),(784,14610163604140780027908),(785,14794640053176776130566),(786,14942204997467551956996),(787,3186967),(788,14351918195407746891782),(789,71939757254703061325463715),(790,14610172612439680614406),(791,3186987),(792,3219733),(793,188421),(795,3219787),(796,3252501),(798,3350805),(799,3219821),(801,3252503),(802,3186971),(803,3219739),(806,210474893512765293103008497668),(807,3252517),(808,188180185631299740482142339076),(809,106663500726289),(810,17614096474918247351157474233877225490),(818,14462675234789779685392),(819,7315496992),(820,3219781),(821,3187015),(822,7315234848),(823,3252551),(825,3187019),(826,855787295844220955),(833,873800593164091450),(836,873790697559441448),(837,307042076882410848209233641476),(838,139104127262869),(840,1035934577795940454),(843,873787398353469464),(844,1053948976305422442),(845,1144020968852832382),(846,1135013769598091388),(847,14462675240287337824262),(848,954869784503271508),(849,1053962722549948575),(850,1044943978355556433),(851,59380540481577),(853,1071986469256175665),(855,69822344060953),(857,85232627959588627222331413),(859,69826169856062),(861,1024029),(863,56629009948713),(865,873787398353469534),(867,117572721930475793989894150),(869,117110337765523),(871,9408897926320587399322),(872,569483248557709473859642834972),(873,66801232166983733471494298),(874,2089303612203088261587729672962052),(876,129208120262871),(878,1135013771208835218),(880,8781713157805590323373),(882,7248453700),(884,1071984270166769859),(886,15772180658),(888,71335294344894647226482863),(890,1144040760464621638),(892,8523595835),(894,11476992165),(895,1053968769125179486),(897,14647097636781016793092),(899,1135028616360976540),(901,1135020367473262716),(903,1135029166586626245),(904,981897980142665818),(906,113261375897751),(908,8389091353),(910,1148544913472209071),(912,76170517976483149596999827),(922,1035945574523011158),(956,14295793817),(957,1135024768070139972),(958,14462598659850004201478),(959,8191340768108593004690),(960,255039224581416696507137130500),(961,8338914723447854104771),(962,127008492937429),(963,8523726907),(964,1148538865957069002),(965,1148547112361484495),(966,15906152546),(967,1541626551262151142884897198227460),(968,128656686538949),(969,1062978719374139562),(970,14351864145614343290884),(971,6308732957),(972,139103053766828),(973,15772475570),(974,56629009989673),(975,47832916967449),(976,999920078253678739),(977,1148548761293119647),(978,9999917138),(979,7248601156),(980,140204713033950),(981,140204712902863),(982,1071986469458731210),(983,139650459492411),(984,128658296512614),(985,131404995747998),(986,139100973129882),(987,1071985917487964323),(988,7969952814328316182679),(989,7248601124),(990,117110606168211),(991,116554340130821),(992,1053963822665654466),(993,118211795796118),(994,140203236540582),(995,463924643528065103),(996,127008023158934),(997,140203236311206),(998,117660227461230),(999,6912770084),(1000,843781),(1001,1148538315932745878),(1002,986406529182982294),(1003,127008022667414),(1004,8523571262),(1005,140754603008190),(1006,1058466323385409690),(1007,1024059),(1008,5839167493),(1009,9298212968723794608196),(1010,8523538494),(1011,968391031161823382),(1012,104466222637210),(1013,8523472958),(1014,139652943569070),(1015,16980484252),(1016,1040463),(1017,8523472928),(1018,801733103521562772),(1019,1245189),(1020,53881908928571),(1021,1153061707843297487),(1022,6912786470),(1023,15705358435),(1024,6107619360),(1025,69825901346895),(1026,8080529691030267969683),(1027,1677885448),(1028,1884165),(1029,999919527357014163),(1030,6107619354),(1031,1040478),(1032,1040471),(1033,61027056476192),(1034,1071985919501590726),(1035,1040494),(1036,128651249950725),(1037,8523538491),(1038,122060220801174),(1039,986405429537243293),(1040,140754468643004),(1041,631419848118983765712218579122),(1042,314468810276121417001933602822),(1043,999917328065355935),(1044,1024107),(1045,140754602934479),(1046,14315015698961427202052),(1047,6107603012),(1048,9298194943329765916734),(1049,38387195229932357262057488),(1050,122060220833999),(1051,1677901832),(1052,122060220710935),(1053,9298113846096517914665),(1054,139654017310878),(1055,393247),(1056,68726054101069),(1057,8080592741425051156637),(1058,3020202016),(1059,60480052543529),(1060,8781695141198728511513),(1061,140204712902846),(1062,4161118245),(1063,119860459299015),(1064,8523137046),(1065,1153060608600154331),(1066,8389484604),(1067,1053968769662468258),(1068,8389484603),(1069,1724210337328127398455371941068804),(1070,7181344845),(1071,47832715640857),(1072,860289794953273506),(1073,120960574455877),(1074,7248633892),(1075,117571246064808974679588868),(1076,140204712976606),(1077,140204713017564),(1078,4161241113),(1079,69823015378969),(1080,71939794188730202729169068),(1081,140204713017532),(1082,70730351788226115544826010),(1083,53881908928562),(1084,5839167508),(1085,15772475579),(1086,633902377843036793124737613980),(1087,2089303614319446428277264777003012),(1088,5839167556),(1089,927843789497942074),(1090,140754602647727),(1091,7896161328933473337402),(1092,51682885672982),(1093,584378731273516566066379456674),(1094,8523235366),(1095,770073),(1096,1548413),(1097,1004406083547447455),(1098,6107619398),(1099,8117553783566612283539),(1100,15704998013),(1101,128108004565189),(1102,9408839380075791401135),(1103,139104060408012),(1104,121507981590685),(1105,15168004259),(1106,139100973129898),(1107,990912328102273171),(1108,121508518387863),(1109,140203504943294),(1110,1941629),(1111,1851579),(1112,70730351788226115544768659),(1113,6107619353),(1114,655385),(1115,77077212341207866380173498),(1116,2089303614319446441788063659114500),(1117,1851539),(1118,3959832614),(1119,8781695141208057520291),(1120,1040475),(1121,495452590437032015),(1122,1153061708111864030),(1123,837767947586076827),(1124,631421661544606689548570247354),(1125,483366),(1126,140754602909903),(1127,7822248247451828027538),(1128,139103053717676),(1129,8389378077),(1130,1148544913740472486),(1131,7382818854),(1132,981901272838471763),(1133,8670987641972017627331),(1134,972886384317628497),(1135,1148548761561784510),(1136,122060287959235),(1137,999919528095088794),(1138,8523726939),(1139,1148547113099706558),(1140,999920628009615517),(1141,579413369298807706251911594146),(1142,6789163015433339715732),(1143,8670825501939333480623),(1144,67103352950382313033154601),(1145,7600842277073078861864),(1146,8781695141206178521257),(1147,1040415),(1148,6107602964),(1149,71637488735172820901052570),(1150,9335110951675620638893),(1151,15906726044),(1152,999917328065085586),(1153,7969822195093433688212),(1154,71032583247640517277892755),(1155,1053937981793312933),(1156,60480052314179),(1157,1144042956669296749),(1158,1035950524204638402),(1159,122609909039255),(1160,118761685794995),(1161,130857387704518),(1162,9335124487216131555484),(1163,1071985919098699932),(1164,8781708649255543267484),(1165,66195846798365096429199515),(1166,68723637968944),(1167,8781713157803979694253),(1168,4161232934),(1169,139652608213087),(1170,963872581214756922),(1171,6912884786),(1172,126458065084500),(1173,5704925261),(1174,18444782921879008103729660616595603462),(1175,58830784667689),(1176,1270046982970499095),(1177,770065),(1178,5704925251),(1179,8523309078),(1180,1712222),(1181,140209296686012100231980354602061877264388),(1182,53882177216562),(1183,3468339208412725379076),(1184,860282098304696475),(1185,14351949740946371952644),(1186,129208187412678),(1187,69826169520175),(1188,128657827389637),(1189,1153060608599883932),(1190,13691756731),(1191,770077),(1192,168793015507361032781114639819755508252676),(1193,1071986469458256035),(1194,128657222557782),(1195,14124629597067598885097520321049706500),(1196,45084607799346),(1197,61026049794084),(1198,1144031967324389459),(1199,1067456477726613652),(1200,115708965659177771275718529090860410257412),(1201,14499523693536048365572),(1202,968391031027605652),(1203,121510733455532),(1204,130857387704535),(1205,71335294317890093301997764),(1206,10441199443482421362692),(1207,51682885197843),(1208,1139541563380678826),(1209,118478235595455469220659206),(1210,1270064574820999191),(1211,66801121355896757796634760),(1212,9408884439714182455454),(1213,8389091373),(1214,68726389317673),(1215,8191336271657602695258),(1216,113262516879511),(1217,954865384107655252),(1218,423388398255300637),(1219,51682885673030),(1220,17946667219472375166415629777144692740),(1221,122060220833990),(1222,990910129816936596),(1223,10256777031044749778965),(1224,120960709206212),(1225,963883581633183830),(1226,4161142809),(1227,24483625881569502293000196),(1228,58830784970802),(1229,5839142919),(1230,15503843494),(1231,255041340828965965948392701956),(1232,120960709206221),(1233,3355828246),(1234,140204712886459),(1235,98531254769271509623316515),(1236,5131989433243117727418520215707794),(1237,463924640843374628),(1238,1927017100693637863179502787624964),(1239,68722698199065),(1240,855786745484386458),(1241,8154307660125851435165),(1242,47834259382294),(1243,1024045),(1244,139100771614868),(1245,7822293274650800177220),(1246,9371981909726180393010),(1247,51682885672985),(1248,1724175665335251888982071854546948),(1249,113812272791710),(1250,1153061708111863998),(1251,1139541563380875466),(1252,1751954682080706564),(1253,184724329431072),(1254,22549200921),(1255,1148547113099509926),(1256,851282594758877330),(1257,7859033635463355334792),(1258,927837191354384408),(1259,8523161635),(1260,1049465718448644258),(1261,1135009369000656934),(1262,139103859081403),(1263,53881573171235),(1264,1071983719337336985),(1265,13540261456164526620678),(1266,959370086669680804),(1267,539799590273130441112164728978),(1268,17181941980),(1269,120960776315033),(1270,140754468831445),(1271,7933059288242108293218),(1272,9335110969269954240684),(1273,8670969634721742938284),(1274,21103421472471268820333975930235043844),(1275,6913015815),(1276,120960574849171),(1277,215509715501132),(1278,9335043396031741313177),(1279,9371819791137262174334),(1280,127008827957394),(1281,8523364145386782736542),(1282,4827797864400112800526083195813974),(1283,8781690634858913095846),(1284,71939609631197679930499218),(1285,140204712640687),(1286,14351828114618972332050),(1287,69521315229589801582944358),(1288,17114833109),(1289,999917328065044627),(1290,118211795779737),(1291,9335020892327255548057),(1292,120960709206169),(1293,124806919127188),(1294,1053963273782206618),(1295,17181941933),(1296,481941791554527273),(1297,8781708649257690947754),(1298,9408897947763815579804),(1299,8781708649257825312970),(1300,77077728922105571733528732),(1301,1058458075168858268),(1302,64080005217080714462462098),(1303,1035945570563047519),(1304,1144052858179518559),(1305,1053968770869780564),(1306,1049459673752182932),(1307,2576175533388375817046445634142212),(1308,1062978719843868847),(1310,8707921672961711890605),(1311,1148531167496462499),(1312,589330793994158900944882360507),(1313,70730351792736861527957666),(1314,846774597823176852),(1315,102265185853589),(1317,7600896323567142273179),(1318,9298212981914779746415),(1319,77380034168479225874841768),(1320,8707921659766834151599),(1321,963872583362273338),(1323,1135009369202589759),(1324,7181205540),(1328,139650460008511),(1329,1053959974776815684),(1330,118477608298061224646672390),(1331,6912696361),(1332,954855486892179515),(1333,8634067138823836876949),(1334,8117553799512148492474),(1335,21103583714416332946942206356913963012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2422393,get4 s2422393 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2422393 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13421a4c4ed0691 0x19e409a8a3b880a 0x64c2ad8a36826b 0x1c0439e85a50b9a) (w 0x20ec524c6ad0db6 0x18a409a86d09077 0x216a09ac6ef0e26 0x13d42148421026e)) (q (w 0x9540f146d18356 0x78e4ad85ed049e 0x15642ad81350da2 0x173425084a30ba2) (w 0x1b0439c87530ede 0x4d641d87130dde 0x27dc3e8822b03dd 0x22c41986a709aa))) (q (q (w 0x17a40ed832c8457 0x10c19985050a16 0x182c3d387bb0306 0x18fc33487d10aba) (w 0x13544fb84a10efa 0x1e9a021c4a30386 0x61433384d10782 0x1c9422c88f083b7)) (q (w 0x1d3c26a849103b6 0xc0c35f8043093a 0x8ac38485cb0a52 0x196413a83128457) (w 0x15f43be86290c16 0x48447942558bda 0xa4401686f105a2 0x1e4c2f8868909de)))) (q (q (q (w 0x157c4f8820d05da 0x76c05d89568c7f 0x9544fa804b0002 0x128c250877d0c62) (w 0x21340f784f884ab 0x1e1c2be84d504aa 0x1ccc31f87310606 0x8ac35686db0e02)) (q (w 0x24ac305422b8922 0x7c30a86171286 0xc4c4ca81ab03ce 0x17b4138895b04ae) (w 0xb420f3c4a3104a 0xa4401686f1141e 0x1e4c2f8869109de 0x157c4f8820d05da))) (q (q (w 0x20940d7895a84ab 0x14a4181878703ce 0x128c36086ef0e26 0x1ce43a982550e8e) (w 0x15b424881350456 0x6be3c986a0826b 0xb34165811b1455 0x8ae4a6828b03cf)) (q (w 0xf5212ac5b10721 0xb42189c3ab0812 0xf6c282463188da 0x19a600788f28c7f) (w 0x151a09ac135101d 0x18c64b3820d0c62 0x27cc4c8849d1409 0x253414586310f42))))) (q (q (q (q (w 0x4d42f6856f0922 0x28c2356c0270ada 0x28da368c4911316 0x1b444be87018b4a) (w 0x1ab42f4850506b6 0x13544fb87d1026a 0xbdc0f346d18386 0x224196894d0516)) (q (w 0x1b462b686d1010e 0x1c0439681db0085 0x70c26a89f70fa2 0x10dc0d2813c8087) (w 0x4f6238813313f2 0x21e04380890659 0x107429487790085 0x1f32021c6bf010e))) (q (q (w 0x1b4402185e913de 0x9c26a856d026a 0x2421b40439492 0x259c471848b09aa) (w 0x4d424880430ac6 0x11e41ea40438ada 0x15841d5840906ae 0x22418186ac8113)) (q (w 0x1d1a0e1c56d026a 0x1dbc0e1841d8fbe 0x15b409a80890086 0x122c44d84308387) (w 0x70c2b1896711c6 0x12440218a2f08aa 0x10e2b681350112 0x8ac37c888f0e45)))) (q (q (q (w 0x9c3bc85ef05ee 0x15b409a80890086 0x207c0658a348087 0x158c47f81c392ce) (w 0x15b409a80430863 0x11ec2af889e8087 0x15b409a80890086 0x4d64b389f28087)) (q (w 0x1df4202817d0999 0x133620284c88917 0x18aa2b6c2930e41 0x122a315c4ef0522) (w 0x132430583db0cf6 0x75a356c94f07b7 0x75e173827b041a 0x1afe145884300c5))) (q (q (w 0x18c4a68149053d 0xb402b80288da3 0x152202bc4ed0766 0x55a380c6bf0756) (w 0x29c14e41578352 0xecc11d4713851e 0x162c060472189da 0x64276888a8e73)) (q (w 0xb439c80108f9b 0x158c0eb473989de 0x28f42e382d083af 0x177a176c2ed041a) (w 0x227c1d583d50b62 0xdda40fc55f004e 0x149c02143778c0a 0x23fc2c5891e8087)))))) (q (q (q (q (q (w 0x4fc50e84368c0b 0x7242ef87ef0d1a 0xb2a2efc47b1042 0x98c166468d840a) (w 0x254c2f8869a9067 0xb4241dc20d00ae 0x84c2f848438522 0x216e39c817f0d36)) (q (w 0x2c423b81490e0d 0xb440b882150d36 0x1c1e090828b0fd2 0x17c416882910d35) (w 0x48438388e3041a 0x1a6c1d8880a8e0f 0x15c383873910b6 0x5240ab84f880af))) (q (q (w 0x15e02b854d11fe 0x55e3bb890b0b99 0x55c3ef80570e99 0x23fc39c40578eee) (w 0xf24168816d0236 0x4cc34d82150522 0x10c0ab469b8f42 0x1dc426a80570d36)) (q (w 0xbec08940578086 0x1dda0abc2bb057e 0x15e02b8043007a 0x10c02b88910eed) (w 0x20ec2d485e080af 0xafe2af869b0f32 0x19ac4a189a70e7d 0xf7420286790a4e)))) (q (q (q (w 0x4dc0c1842309a2 0x1c7c02a894f025a 0x1a6e26a86fb0d9a 0x15cc28283e70d59) (w 0x19ec0b0848a8d5b 0x20b430589510c52 0x2cc17b85108917 0x122c0c181390656)) (q (w 0x149c39f8a210d5a 0xac437d86cd0e3e 0x1a6c26a810d043a 0xac43ac821d10ba) (w 0x26f2245c0430ee2 0x2cc21185c30a4e 0xb4417b823700a6 0x172c145848b0fd2))) (q (q (w 0x11fc3cc80430eb2 0x122e021877508f6 0x2772288c5af0bc9 0x15c02182bf0916) (w 0xbee17d8566857f 0x1dc42938a670e7d 0x5f451d45678e9a 0x20b430586290cf6)) (q (w 0x134417d832a8d37 0x1ab434d818305b2 0x1c7c293873f1442 0x159a17dc6fb0d9a) (w 0x14442f145678086 0xafe15f85668a23 0xbca356c05705d6 0x8cc17d470788fe))))) (q (q (q (q (w 0x1d3426a85270e7e 0x1c1c1dc881f0eea 0xbcc02187710d5a 0x1c0202bc2bf00ae) (w 0x66e0dc819d0336 0x18fa119c45b13d5 0x182c33d840507be 0x1d64420894f0992)) (q (w 0x124426a86cd0e3e 0x223c3bc872e857f 0x1354004897d057e 0x1ddc02b84910ee2) (w 0x2ea021c0430e7e 0x149c02142bf8822 0x122c2b582ec8087 0x27743cc846908d6))) (q (q (w 0x159c021805705d6 0x1c8c3ef872c8087 0xbb6470891080af 0xaa211dc23b0269) (w 0xbee222835d0f02 0x7221efc1b700c5 0x48c03c448b90a6 0x15ae10685f08acf)) (q (w 0x116419e80e10701 0x250423b433d8966 0x1f1c49f45f18be6 0x18fe49987d112fa) (w 0x12e416a85d10e15 0x17c400e800b1046 0x13bc1d585470426 0x161c4508a25091e)))) (q (q (q (w 0xd640cd828b0086 0x221452746ad8a4e 0xd642c3848f0812 0x1ab4380c28b1142) (w 0x10c29383590336 0x85c05f80768d5b 0xeac0dc8547053a 0x123c17a85c709de)) (q (w 0xd643e68587144a 0x13bc0dc88a08e0f 0x9b414e471f8b8e 0x52c38f854500de) (w 0x1f342c387070292 0x149c02186ad06b2 0xe4622e839084db 0x17c400588df121a))) (q (q (w 0x13bc27683ab0a8e 0x10c2c38a25091e 0x149c0248359004e 0xabc36845f18b62) (w 0x66c38085f100be 0x66e29383590086 0x123c2f883ab10f9 0xa7a2f8c3590086)) (q (w 0x1c7c2a2806f055e 0x66c2f881490296 0x10c2c3852704da 0x38401d414b86b2) (w 0x9b644789d48337 0x3c350429f8922 0x17c618c8a3f0026 0x52c245c6010915))))))) (q (q (q (q (q (q (w 0x127c49d414b8086 0x94c31f828507d6 0x1e74423834f0816 0xcf4420861d1326) (w 0x1dc34482f709a6 0xbc042865300ea 0x1e4c1d6869d0d22 0xb9c2b581e71446)) (q (w 0x161c0308953041a 0x10c245828b0296 0x254c106856b035e 0x161c1898063129a) (w 0x6be0a580270086 0x25ac52085b10bf1 0x9c2c380630756 0x1a26157829883cf))) (q (q (w 0xb9c2b581af019a 0x52c02181e703ae 0x1c0c45c40cd8516 0xd3c4db87c70c42) (w 0x6c30e840b06a2 0xec01f84d50fa6 0x1a4401780850ca6 0xec41d9869d0d42)) (q (w 0xc645208215112e 0x8ac35f86cf05ee 0x17c095805d0236 0x122c2c3828b019a) (w 0x1cc2066c14b0086 0x1f7c129869b1356 0x10743e38841010e 0x6be205899b0fc2)))) (q (q (q (w 0x1f7c12989890e61 0x21041a784f5010e 0x20c43bd841d035e 0x6be205899b0fc2) (w 0x21040f3c933127d 0x2c20e84910f8e 0x102c0d784f105ee 0x1b7404a87350fc2)) (q (w 0x122c26984ed067a 0x12e4238461d8086 0xecc36e8713001e 0x8fc11c82370d5b) (w 0x1b4601685450a86 0x874066848b0c3a 0x52c189806312a6 0xc4e0218587004e))) (q (q (w 0x18763a98a690e81 0x1b72189c0cd0626 0xab42768a1b017e 0x8fc11c86ac8e03) (w 0x1c0401685450a86 0x122c2c38953036e 0xeac0b78a448473 0x289403182f50b8e)) (q (w 0x10c24583130472 0xe4211cc0cd0296 0x17e446f890d0b62 0x1d4a11fc0430016) (w 0x221c39a81af14d2 0x29c23884910966 0x1b7404a82af0482 0x171c276823f05ee))))) (q (q (q (q (w 0x3340a5802709a6 0x161c4a9821d0916 0x1b4204ac0490086 0x29e2c389530916) (w 0x52c05385270129 0x2560218239019a 0xeac4b585b110f9 0x9c021809500c6)) (q (w 0x10f204ac0cd0296 0x110c3a987330b86 0x124406787351112 0x1b7409f84710162) (w 0x10c063833d053a 0x1fd2053c05d0372 0x149c05386dd0186 0x10c24585c709de))) (q (q (w 0x25402e87cd0296 0x1f7c3a140a7819a 0x4fc444861c827f 0x12cc05880cf09e2) (w 0x1dc238828f0922 0x31c02e82171236 0x12e40d28470835f 0x52c24581af0e72)) (q (w 0x151406687cd00be 0x1740218587014e 0x218411f414b812a 0x233a0d7c04900ba) (w 0x6bc00a828d055e 0x1f34013806f0296 0x1514066809500ba 0x2560218587014e)))) (q (q (q (w 0x252053c13f0ec1 0x31c15740958a4e 0x1afc0378147053a 0x158c47f828b05d2) (w 0x1734278406f8ac2 0x12cc2fb40cd8916 0x153403780cc827f 0x1be2938043012a)) (q (w 0x36404ac1c50555 0x2644348801b0d2e 0xc643c983ad11e6 0x15ac31882f7062e) (w 0xa2c115894d041a 0x1b2a066c9530ef2 0x17cc23986dd055e 0x1b720a3c7790086))) (q (q (w 0x11a4276837d001e 0x2c25c81010297 0x9c2458147003a 0x406021858712a6) (w 0x5bc24883b30d85 0x161c21b89f9027a 0x52a09ec7790112 0x17dc46685f50972)) (q (w 0x33409e81010bf2 0x9c044858712a6 0x336021848b00de 0x334080c1c300c5) (w 0x10c4293806f0112 0x161c2fb406f80de 0x4f65238436819b 0x51e00780130db9)))))) (q (q (q (q (q (w 0x52e18b862b00ed 0x22640d7c52709e1 0x70e03780430c02 0x1caa10bc5090e55) (w 0x1bc44c422b911e 0x4c43a41af835e 0x287c3cc42399496 0x21ac2b48510847f)) (q (w 0x2c2ca898085eb 0x2e09f8381119a 0x70c0d7823f05e9 0x85c3af41af8086) (w 0x1d84284872c8387 0xbd60e582a4842f 0xa8e28582a30b89 0xc4e3d180e70701))) (q (q (w 0x90414d81b512cd 0x9f410b429b886e 0xc4c14d80b30386 0x18043bc82af0d96) (w 0x149c2d485af004e 0xd6410d43138516 0x240400a821b8f42 0xe0418b871506d2)) (q (w 0x26b219ec7a311be 0x10fc15586bb05fe 0x25f40e2863f0a16 0x1cec3af88410816) (w 0x1dcc38b86c50eaa 0x253a1c8c7ff0eda 0x1c0c36a8621093e 0xd7443b85190506)))) (q (q (q (w 0x28840e2850b04e6 0x1d5c3b083a70e7a 0x1b2437b871b0ede 0x10c29386011052) (w 0x149c189833d0722 0x16a40d7806f0ffe 0x1b4a139c0430c02 0x16e4080431388d6)) (q (w 0xd1c009831307aa 0x9c2d885c9034e 0x17cc25c84b70b5e 0x18fa080c28b0086) (w 0x1cec3af88410816 0x1ffc3b687730eaa 0x182c5328950834f 0x222451087c7125e))) (q (q (w 0xe9c39e894f0816 0x1bdc3b787570ec2 0x149c0d388290d92 0x124425981011266) (w 0x1ffc021860104e6 0x4060d782b100de 0x26ba005c4b30015 0x19ec314860b04e2)) (q (w 0x76c26884050cf2 0x127c24d818512fa 0x1de439d822b0e56 0x1d7c3b980090a4e) (w 0x1db438b86f30d8a 0x177c005806f0ffe 0x85a0d3c0430202 0xabc14d827d0166))))) (q (q (q (q (w 0x1ffc29380090ef2 0x6bc145800b00de 0x69c02181010bbe 0x69e11f89a48013) (w 0x2c0d7806f0722 0x149c00480430202 0x8fe41487608457 0x17f417b825312a1)) (q (w 0x24bc42387c70ade 0x1cf41d3840b1442 0x1bdc38d876f0eae 0xac4414823f0d92) (w 0x1ffc0d380430016 0x10c08081af00de 0x69e11585270012 0x24bc3e380dd0c3d))) (q (q (w 0x102c444894f1442 0x1dbc3ab873d074e 0x24cc11f86c90dee 0x287c3cc89dc84e7) (w 0x1244414827284fb 0x1ffc293822b034e 0x9f4004800b00de 0x2602181af0202)) (q (w 0x16415d854d05b9 0x23fc016400b85b6 0x10e30080cc805b 0x98c4b884690391) (w 0x3361d8823a80df 0xec401688e90f15 0x40618b8a0a805b 0x11da09ec13d08e1)))) (q (q (q (w 0x4ec52541a78796 0x15b403a413b82c6 0x1fe43b041638632 0x289a0d7c74b0eae) (w 0xa0443f422b8756 0x9ce1fd88c88477 0xcac12581510ca9 0x25b44ba41518652)) (q (w 0x9f603e89c28497 0x11da14dc1850e55 0x1d6216ec46f1152 0x39a189c7550ae2) (w 0x294120433d802e 0xe462b485e2868f 0x9fc2e187a50531 0xeb6140885e874f))) (q (q (w 0x10c60a68167011d 0x219a21ec27d0bfd 0x19140894569882e 0x15ae1ad86a48227) (w 0x141e2ba81cd0a0d 0xcec220849b0749 0xe9624f805a8677 0x1eba003c245000d)) (q (w 0x13bc48c456d8562 0x11ce23981328aeb 0x18120a5c59d0295 0x14844bc45a980ba) (w 0x17d625988b68b73 0x29aa2fec4dd1441 0x12dc0164605885a 0x187614588fa805b)))))))) (q (q (q (q (q (q (q (w 0x143a315c28b13f9 0x13ac0d0450f8e2a 0x49614581248343 0x4a2318c0230c99) (w 0x21c4a8463f9352 0x28e41e6884e8c9b 0x147c06982630a96 0x1fec2fb84bd0122)) (q (w 0x165c09f84e7138a 0x4fe206846681a7 0xc82131c2ad142d 0x5431f432189da) (w 0x79e01081e68c7f 0x3c00980110d41 0x1be0378a0a8cab 0x1a460c281830175))) (q (q (w 0x287c3cc839110d5 0x1edc03c43918c02 0x1a5e1d885890dda 0x152a2f8c3170be1) (w 0x84c0a584ed0766 0xecc014414b8b3a 0xa603d84b902c6 0x1b3a078c12101e2)) (q (w 0x52e0a582930246 0x132a2a5c31901e1 0xd7448441818302 0x8664d882188d4b) (w 0x3c2356c9e30b01 0x3c60a58011147e 0x264a35fc2850c19 0x1bf2014c0f10052)))) (q (q (q (w 0xd8c23b40f1920e 0x1b0e225844d0686 0x1b2e23b87c108e1 0x1134361836906c6) (w 0x19fc20246c38896 0x1b4e41982d08da3 0x114a20ec41d0edd 0x187a36ec03f0076)) (q (w 0x187e36286f30e2e 0x2012189c3130ea5 0xfcc1c746f38526 0x146c13485148e03) (w 0x13a427586dc84d3 0x4c00886dc8a37 0xdc61b887828e0f 0x1c4e074818b02ed))) (q (q (w 0x9a404887b30a2d 0x69e0d388b08123 0x1e82104c20905a1 0x15120d3c123034e) (w 0xb4a38fc20d0ac6 0xff428a42198432 0xc5c38e43f987f2 0x1dc1b386e88e67)) (q (w 0xa2c10c45a18b42 0x1dee090831900f6 0x1da3c1c3b30efd 0x220a1a4c34913f2) (w 0x50c0a2479985f2 0x4c01c4145830e 0x13b42b347a5801e 0x166c1d880cd08ee))))) (q (q (q (q (w 0x12e400940cd896e 0x6143914567896e 0x1e8421580b08f5f 0xa4c091816301d6) (w 0x8dc1684163802e 0x1e86145805305ce 0x5aa3d9c1830655 0xb741db86cb00be)) (q (w 0x1c2c414869880bf 0xdc4009416b8026 0x18042ef42dd89d2 0xede1d6876086e3) (w 0x90e12182450f79 0x441078a3f0595 0x8d42db420f8522 0x170c15e42458a8e))) (q (q (w 0xec43db80cc8bbf 0x23fc0d240cd8b36 0x11bc23883ab022a 0x20a40e141158266) (w 0xf0426441c3842e 0x1f061a1890c8783 0x2752107c94d041d 0x26c2284c9930a12)) (q (w 0x58a3e6c3190242 0x58e22a845b002a 0x1b2a3e8c3170d19 0x7523fdc3f30686) (w 0x4842844805808e 0x1f41d8877e8a13 0x3342a5800e9017 0x207e003895e819b)))) (q (q (q (w 0x1da1dbc3b70e95 0x6cc15748238986 0x2cc0e148318532 0x1de425983711067) (w 0xc5c132483b886e 0xdc441d834104cb 0x1c2a41dc7790922 0x12dc25c83711052)) (q (w 0x20ec2b380110d32 0xfc241dc4b9096e 0x287411989d11062 0x1dc1078605051a) (w 0x12dc25c835706aa 0xe244e9834087e3 0x9c2db816901da 0x11f44b38277103e))) (q (q (w 0xa34107860507e2 0x12441b8859500ee 0xd5425c84b70966 0xd2c3f1883b06ae) (w 0x12e425b83711076 0x3b648780b0804f 0x27e4062877908d6 0x5a601384b3051e)) (q (w 0x7da1f8c5210011 0x24e42db446b808e 0x8cc4b38277103e 0x3c2ca849107e2) (w 0x31414784b70972 0x90c1c24605804e 0x29b408c806304ee 0x90e1ab8a1d114e)))))) (q (q (q (q (q (w 0x12441b886050681 0x16544a4824304ca 0x12dc25c800f02d2 0x22641db4027804e) (w 0x1154361416980ae 0x11dc20387008487 0xdc40b181a70246 0x9963fd847682c7)) (q (w 0x264411983710385 0xa720e1c4370166 0xe2c4a681b51066 0xdc41ab828b1486) (w 0x11bc0e18791106a 0x8421a0c233004e 0x1f403f83410636 0x9c23781c30f22))) (q (q (w 0x5ae107816a8387 0x16dc2a685cd042d 0x10ac1cc804904f6 0x8f42db40498166) (w 0x101c0248053103e 0xa2c4a687d102d6 0x58c121816b0b26 0xa2c4a687cd0fa2)) (q (w 0x259c01383f106e2 0x1263bc81c308f2 0x9c0b1c24302d1 0x1261b880490ef2) (w 0xabc01c803b13a5 0x6dc0da8123030e 0x14c3d087cd0532 0x16da01dc28b129a)))) (q (q (q (w 0x274c40f82770712 0x11f40c388c70472 0x1b2c216847912ce 0x17fa0b4c35500be) (w 0xec1f881690d46 0x11e40248355085a 0x9c0e1847d12ce 0xd54216803b087a)) (q (w 0x11f44b384790092 0x16ca0b4c0270386 0x164c23b813b017a 0x5a42c680af0b2a) (w 0xd54216803b06e2 0x11f44b384790092 0xdc40b180270386 0x1241aa842d0076))) (q (q (w 0x70c23e896708f2 0x23fc5144027804e 0x259c23485a88093 0x5bc2d087c08277) (w 0x12cc21b89f90692 0xe120b1c4c30296 0x5a647f806304ee 0x10cc0b4811901d9)) (q (w 0xd5403b828f018a 0x2242c384c302c6 0x8cc259802707e2 0x412076c0270276) (w 0x2754064845b028a 0x1c5400887a5111e 0x12e425b849101da 0x239c273809081db))))) (q (q (q (q (w 0x208a048c07b00fe 0x4f421981690232 0x2240998471148e 0x9c2c3814b00f6) (w 0xde43dc410581da 0x4ee22a844b089a 0x13ec0d488910f79 0x1de405e834b09e2)) (q (w 0x4ec06280b101d6 0x171c23685b700ee 0x16a413b873909a6 0x23fc0c380490e42) (w 0x244082847d12ce 0x161c1b8807b0296 0x3b41f880270112 0x1424059803a8093))) (q (q (w 0x11c404481350236 0x4cc38a803f0fa6 0x124482878b0022 0x9c0768587022a) (w 0x441b881470466 0x161c08a80490f16 0x91205ec02701da 0xe52075c4070762)) (q (w 0x1e9401f842d0856 0xdc42a580cd0076 0x254c39080490112 0x259c23e88ff01d6) (w 0x9c2c383f1017a 0x1c2c3ef88828077 0x23fc075804906e2 0xfc405e896708fa)))) (q (q (q (w 0xee01d80270b0e 0x31405881710bfd 0xec03a81a5051e 0x254c39080ed0112) (w 0x9c2c3847d11fe 0x23d2013c0bd12ce 0x135c2ec403b8a4a 0x2260d684f88093)) (q (w 0x2f63aa88550ead 0x16dc00383cd114d 0x1fa412d894d0812 0x165418b81230de6) (w 0x1d5c16d80bc819b 0x21643b040eb8e82 0x3b64c3875f0e86 0x244c2698899035d))) (q (q (w 0x29a076c0ed06b6 0x16540764105930e 0x74c2d080cd01d6 0x12cc248839107e2) (w 0x20a43ab40cd804e 0xd743ca40eb8eaa 0x182c2a9808881db 0x36c06e877d0daa)) (q (w 0x1dbc4a7885d06be 0x2263ff82490ee6 0x253c42089b707b5 0x22244cd89330112) (w 0x1ffc12487e1130e 0x33424880eb0816 0x1d7a044c0270202 0x12cc04480dd847e))))))) (q (q (q (q (q (q (w 0x7fc0ab40898202 0x19142e184170ad2 0xa2414380ec8203 0x20b408085c50882) (w 0x234c02c85570aaa 0x1d4c3a0875705b6 0x1c2437187551466 0xe9430d40ed8d6a)) (q (w 0x220442a83c1129e 0xdc12484dd035e 0x1dca080c35f0fc2 0x24cc08087490fbe) (w 0xe440768105083a 0x9c044849108be 0x29a066c0cd0966 0x12cc04480cd0722))) (q (q (w 0x1674300806e8113 0x151413087c480df 0x1d0416d85d50a9a 0x16740a580270eae) (w 0x244a066c06f09ce 0x332076c4e70b3a 0x52c2598491020a 0x224076835b00de)) (q (w 0x1be0378088819b 0x24840ca896f02a1 0x1aec11282bb057a 0x1d0416d82f90502) (w 0x1b42076c74f0eae 0xe9426486130782 0x1d1c082835f1102 0x8ea080c6df0e0a)))) (q (q (q (w 0xd7c1ae87e11266 0x40420e8105006e 0x14a407680a70492 0x406306868e81db) (w 0x334037845f01d9 0x124425980890296 0x2343e5406f804e 0x159c007803f0113)) (q (w 0x1bc25b84b90022 0xd2c49c8392819b 0xe4004840b0842 0x1954008800f007e) (w 0x264c24880cd004e 0x12dc03785670966 0xd0c3bf40398972 0x1be00b84e90a3e))) (q (q (w 0xae2066c2d70c15 0x41616b8329043e 0x1ea208ac6a50475 0xd3c19d41338b2a) (w 0x4ce01c8132826b 0x36c28581350f01 0x127c26a840b087e 0x2f4273800a826b)) (q (w 0x1d5c3a082db0502 0x22642d181ae8017 0x4ee27387c4817b 0x1ccc05e871d04ce) (w 0x9c099843b0072 0x51624f841e827b 0x13e20a3c7b10edd 0x20b4118814b845a))))) (q (q (q (q (w 0x17fa096c7e1025a 0x55e18b80390b2a 0x58e3ab87df0e81 0x5a60ab80270266) (w 0x126c24f86ad0229 0x1c6c36486f70e96 0x1c0c09a82fa822b 0x18b405b8677026b)) (q (w 0x26dc382869b0c26 0x127c24d87e10fbe 0xd4443c840b1336 0x4540b5c881069e) (w 0x2f429480ed083a 0x9242f3845f02d2 0x55c21d80270266 0x25d408240ed827a))) (q (q (w 0x17c1b687d2820b 0x1e0c03b405f80de 0x1ec02f406f80f6 0x165446f826700fe) (w 0x3b40ab8133014e 0x92c153405f8072 0x17542aa8557057a 0x1d5416d82810d76)) (q (w 0x1ad438487570e82 0x4f644c874a822b 0x1cb42b980d5133d 0x11341ad84590a0a) (w 0x276c15380cf0fa6 0x1b243b982810b8a 0x45420e88990e36 0xe409e87ff08be)))) (q (q (q (w 0x237c17b805f004e 0x55c07680a70b2a 0x16bc51c405f8266 0x1eba048c4e70122) (w 0x100440e84d101c2 0x1ec39c85b700de 0x243a588ad04be 0x167446f85f70122)) (q (w 0x1e3413c406f8072 0x11341c1837f03ee 0x135415380cf0fa6 0x99c17b84f10502) (w 0x17dc048800904be 0x1bc3ef859d11be 0x237c2fb8091083a 0x17c2ce80ed014e))) (q (q (w 0x17e01c81570266 0xdc019802b0dcd 0x1be24d89868057 0x18a43ca80db1369) (w 0x1be1af806e8123 0x1cb2075c02701d5 0x21242758393100a 0x16e44ce836b080e)) (q (w 0xbdc2c6834b07e2 0x20a420584210e16 0x16342ff831900be 0x2ea076c0eb0072) (w 0x1c0c153879f01b6 0xd3c30886210c76 0x456205892b136e 0x298c43c813384a6)))))) (q (q (q (q (q (w 0x1f8407687170ee6 0x16342ff82f70056 0x9c1c880eb0072 0xe4405e839101ba) (w 0x11ac39e40dd804e 0x17ec2b785ad108e 0x3c40cf87130bfe 0x5416682d305d2)) (q (w 0x1c2c3bd81210632 0xa2c3ff805f0072 0x89c2a984f881db 0xbdc12983290c9a) (w 0x4b407685930bfe 0x51442e85070c52 0xe438d877300de 0x51c3ff840b0562))) (q (q (w 0x4d2076c02b0fc2 0x187c3168637016e 0x108c0a282ff12e6 0x26dc205892b0e2e) (w 0x79c0998881069e 0x20a438b892b136e 0x102c3e388810846 0x117c01580ed0fc2)) (q (w 0x2407581470ffe 0xb3205bc0dd0722 0x1342075c1210632 0x3b60be883f0d56) (w 0x73444780df0555 0x3b431484af05fe 0x3ac4c983d70b26 0x13c41686430d0a)))) (q (q (q (w 0xb842a685550c42 0x1aec2e6828b05aa 0x1d7426e851910aa 0x1b9c3a787610ebe) (w 0x117c05b86b90e1a 0xe44004805f0bce 0xe4405e80dd004e 0x6436540b7804e)) (q (w 0x90205ec77b0242 0x16342ff40dd89d6 0x24406d89a281d7 0x246310882d0c1a) (w 0x2da076c48b016d 0x452096c0391156 0x4c329802f010a 0x102c211800f0022))) (q (q (w 0x17c444082f704a6 0x17c18c870b004e 0x1a5a08ac12d01da 0xb423b85c70246) (w 0x2dc01c81150762 0x6c276822a805b 0xd6408d812300c6 0xec43db878908ee)) (q (w 0x3b401680290b36 0x2dc02f8039004e 0xa6239838c8037 0x2202016c19f03a9) (w 0x1c143a584230266 0x45620586b10dbe 0x148428b81bb1242 0x139c17b800b014e))))) (q (q (q (q (w 0x2dc01c88e70b2e 0x2e01380ed0036 0x1df4305816b129d 0x26dc037811505fe) (w 0x220c0a7888106a2 0x1ac436f87050e96 0x191c0828960822b 0x7340e5877d01b6)) (q (w 0x22f40438253054e 0x1bc0a2828105f2 0x45420587e10056 0xa04493408782c6) (w 0x29c043841c81b7 0x14a402f845f0016 0x9c076801b016e 0x46447f88708017))) (q (q (w 0x202c3c5847706b2 0x741d8859b004e 0x2dc01c80ed0016 0x2f4383400b8036) (w 0x2c02f8039034e 0x21e00787068037 0x1f4a053c0391095 0x2de0b8816d04ca)) (q (w 0x2c02f808701d6 0x1ffc28240bd8072 0x6c2b7835b083a 0x2dc05388df017a) (w 0xe4005805f010e 0x10441b805681d7 0x2bc06780e30726 0x29c07585f50faa)))) (q (q (q (w 0x2f42d5801b0012 0x21c05b88df0bf6 0x6e005803900be 0x6a053c0e30211) (w 0x2352021c0390086 0xc8401440af839e 0x123c0a4816d02e2 0x5b423884770756)) (q (w 0x10c455854b004e 0xe402f80870036 0x1164225401b8016 0x10e1bb89008053) (w 0x2de139827d11bd 0xe4013821b00f1 0x167c16e81a1017b 0x6c03e805f06ea))) (q (q (w 0x2c1c880390e1e 0x67451640eb804e 0xf4c2db81890b92 0xb1c16280bd091e) (w 0x241ac811b0246 0xfbc46f846f08ee 0xe41fd83f306de 0xe4400d800b00be)) (q (w 0x10a004c0eb004e 0x24075801b00fa 0x1e4a004c00b0072 0x48c164807911fe) (w 0x1f7400e87b70236 0x2c004859b0762 0x2c00d80b70036 0x48436540098072))))))))) (q (q (q (q (q (q (q (q (w 0x6e0ff82ba8017 0x4c00780110d31 0x158c37085b4803b 0x5540a982a6804f) (w 0x20842d385e48073 0x17e0708a088087 0x2de04d81370f1d 0x2254264834b0ad5)) (q (w 0x1d6a05ec4931102 0x108c075c40d0816 0x41625d844a81db 0x131a084c3d30911) (w 0x27b208ac4c10012 0x13942e24007800e 0x4b614882088233 0x2362099c56d1241))) (q (q (w 0x153c3b3413581d6 0x242c3bb413d8ed2 0x5561818a60828f 0x3ae09a80eb0e9d) (w 0xb44165816d1079 0x257400480ea826b 0x33616c80cc82af 0xe8a0b1c05d0919)) (q (w 0x4fc101816987c6 0x13ca001c0030132 0x184431d80bb0136 0x10841188137078a) (w 0x5ae20685d10b9a 0x9a20b7c0b90845 0x146a0c3c44902e6 0x1d2a0cac5151426)))) (q (q (q (w 0x264a0d0c9db0502 0x83448a41a58dba 0x135c00e41a780ba 0x3c01f808d139e) (w 0x17920d6c0110026 0x12740d241af8aca 0x44007880f0922 0xefc2e641a58026)) (q (w 0x1fa4416810d08ce 0x174416a82e105c6 0x273c14a84a50c52 0x194c042802f011a) (w 0x44009800f007e 0x5fc00487110826 0xba447541c3834a 0xa2c10c812700ba))) (q (q (w 0x70c0e7c011001e 0x2417b82ff0602 0xa520e1c1a502fe 0x74e2e281ad09aa) (w 0x1420e1c1c30f31 0x1ed42af81270282 0x1e640e7c00f039e 0x4400781c30d3a)) (q (w 0x6940bf80090026 0x240e741c385ee 0x6940bf879905ee 0x1f9c14f8086839f) (w 0x4c007803f0e2a 0x21e0e189930022 0x18a410183e3027d 0x20b417f8301021a))))) (q (q (q (q (w 0xb5417083c50fd2 0x1aec20a85cd0842 0x21c350840d0ba2 0xbc17b81cf0e16) (w 0x440078653010a 0x5fc00487110026 0x14ac2e24087834a 0xcd41f187030746)) (q (w 0x188432286730d66 0x174411883c5105a 0x108435d87df0b9a 0x194c042802f11f2) (w 0x10340098011001e 0x6940bf80090e22 0x194c0428054827f 0xa920e1c423026e))) (q (q (w 0x18343be8703038e 0x2640ad86490c8e 0xd341de84670d66 0x27520e3c40d0842) (w 0xcb40e7ca45030a 0xb5404382290516 0x70c24a81c683cf 0x3c3298085005e)) (q (w 0x4fc04380130022 0x1c442068423026e 0x79c0d2817f0012 0x1c4420684230166) (w 0xac40d2817f0012 0xa2c17581ce8387 0x1a7404381c30656 0x44009800f027e)))) (q (q (q (w 0x1c4420684230166 0x4fe0d2817f0012 0xce414a84950f01 0x57c04b85c5035a) (w 0x1a0c07982811242 0x2142118421027e 0x1c4420680870ca6 0x3c0d2817f0012)) (q (w 0x13ca09fc0110026 0x291413641ad881a 0x2cc0d6869d05d6 0x1034008800f0846) (w 0x6940bf80090e22 0x6b6009828b027e 0x1140bd815901f1 0x18ec30a81110176))) (q (q (w 0x1c0c30787950c92 0x118c230812f066a 0xa1414184230842 0x21401782b1035a) (w 0x7640098011001e 0x5fc0048711081a 0x74a09fc13f034a 0x5fc0048711081a)) (q (w 0x4fc3418281034a 0x4fe009800f0022 0x1a840d28a1102fd 0x44009800f027e) (w 0x7341f58580827f 0xcd4285850508c2 0x171414287950666 0x193c0d8841909f6)))))) (q (q (q (q (q (w 0xbd20acc4d50a26 0x273c14a81590506 0x153c310882d003a 0xbc046855903de) (w 0x76401f8653010a 0x1aec00780110026 0x6940bf80090e22 0x1734043813f0e16)) (q (w 0x21ca043c13f0e16 0x4404381b905e2 0x2cc21186a0811b 0xbac14589b913ca) (w 0x4c0088a670d06 0x2340438669001e 0x27a445087ee811b 0x6a44cc827f0c02))) (q (q (w 0x15342af87bb003a 0x2dc2e9401d811a 0x2104210834f09ea 0x22444f2408d91f2) (w 0x6a40d5808d0d42 0x25f43298085005e 0x171413f80870cd2 0x24388801d0e16)) (q (w 0x4c008800f09aa 0xccc0808580811b 0xa0c4d587fd07d2 0x13540e28847050a) (w 0xbc04685bd0f9e 0x179c0438669010a 0x135400e870b0b8a 0x760098011001e)))) (q (q (q (w 0x1034350803f0f85 0x3c00e84131326 0x2438880130022 0x17a43ce401d8e2a) (w 0x2362e185bf108e 0x200c2bd83e70a19 0xccc22a89ba8203 0x264c3be84510c12)) (q (w 0x124421f815f0afa 0x203c08085ed0a16 0x22342e085c3050a 0x71418189d70556) (w 0x194c042802f0e2a 0x44009800f007e 0x21c334801d02fe 0xbe1e08420803b))) (q (q (w 0xa52042c5550b99 0x3c01f801d0112 0x6940bf80110026 0x464f388a4801f) (w 0x4e3a888790eb5 0x4614582eb0021 0x17ea00ec07f0645 0xfe13e85f907fa)) (q (w 0x21e2f582590bdd 0x18244b183330849 0x4062c689688113 0x12f41b6803b001d) (w 0x139c48b403b8976 0x5662738220827f 0x5fe2c8858f001d 0x14520d2c5cd0eed))))) (q (q (q (q (w 0x1dc00741ad8a6e 0x209a03ac07500f2 0xdb4229407782ea 0xf3442781ac80f3) (w 0xfe413441ad89ce 0x70e1aa838e8363 0x17b20e3c4df1279 0x210a0e7c57d061e)) (q (w 0x299c3a641d3842a 0x3a0f3c7710e7e 0xc5c00741f7897a 0x25b449841ff8632) (w 0xb2c0b683228413 0xa2c168416d85a2 0x7603e801c841f 0x8462c4858b001d))) (q (q (w 0x1d210bc29300e9 0xa3c03a40c38186 0x6242db4219851a 0x88606389768437) (w 0x4262f181090bc1 0x752112c54f0e75 0x68e28e85150346 0x452058c0b100e9)) (q (w 0x231401fc175007e 0x16740074175938a 0x12ec41541d58b36 0x8ae18c800e844f) (w 0x59211cc3730dd1 0x38450041658192 0x178c242894a81c3 0x8f603d816c8477)))) (q (q (q (w 0x11ec06282370021 0x85a008c14911a2 0x1bb403a41498522 0x61439642179176) (w 0x9061818776847f 0x90e3b484930ec1 0x3a200ac01501cd 0x5c09340e7802e)) (q (w 0x5e00b812881d3 0x1d2091c12300e9 0x47403a40bf817e 0x45e08b8074823b) (w 0x1eb203ac0c500e9 0x161409f40c58b2e 0x4a610c8346824f 0x29205bc021016d))) (q (q (w 0x23e209fc4e909d6 0x1694537416b82d6 0x44403583a2848b 0x103423184610006) (w 0xfac12886288007 0x170428182a880d7 0x8ec00381c88497 0x8ee2618074800f)) (q (w 0x14e2069c0d302e9 0x15ec4614175895a 0xf0c03942659006 0x1caa039c4c90996) (w 0x153c3aa42678a9e 0x9b62a7875e84d3 0x9ce2a7855b0c3d 0x112c07180e10361))))))) (q (q (q (q (q (q (w 0xa0c08c40e1889e 0x6c62a7876c8233 0x51a13bc08704e5 0x172c00784bb0bde) (w 0x23dc13b42798922 0x125c46987f10ab2 0xc6416a867484ef 0x22642e884630516)) (q (w 0x2409e84930826 0x9ee2e58811028e 0x9ca13ec58d0f45 0x1aec19685ed04a2) (w 0x9f40a383030fe6 0x156438c818504ba 0x172c13d826d029e 0x1f541b9800a829f))) (q (q (w 0x9dc407813d0922 0x38c03e827d028e 0x9ec136814f04ce 0xf64232400b8b96) (w 0x9243698273021a 0x170c0e0407d8ab2 0xe6c2918461044a 0xdd41ff8273032a)) (q (w 0x1f4007827907ae 0x10040be832504ce 0x156426484cb111e 0xb8c16a800b02fe) (w 0x2409e828b0ba2 0x65203ec8990b96 0x143c1ba82670a42 0xb541458491113a)))) (q (q (q (w 0x174444c800b02fe 0x148c11240e380fa 0x9bc13884010b6e 0x38c0c2832d09a2) (w 0x12642ff827305ee 0x153403e8491092a 0x2264005817f0ab2 0x2409e85d105c6)) (q (w 0x18cc104407d8b96 0x104c0fc84cb08c6 0xb8c03e826d0926 0x4f42e8808b0462) (w 0xac42e585590012 0xdd441c407d9132 0x92412b800f0556 0x1fac136849104e6))) (q (q (w 0x23dc40786bb0bda 0x1f40a383031022 0x172c2ac88990016 0x1f613a832c8017) (w 0x2832071c00b0361 0x54c04f882d0566 0x132c04585c508c6 0x53e20984430f2e)) (q (w 0x53a0a9c4bb03ed 0x53e24985d10462 0x70a0bfc6bb04e5 0x23dc0bf419586ca) (w 0x38c0c9855900e2 0x38e156816480e3 0x19c268866d132d 0x614447849504e6))))) (q (q (q (q (w 0x4f435d88190ab2 0x172c03881470012 0x2409e888f0932 0x5962e58071028e) (w 0x54c41a80a7001d 0xf440a0848c82ff 0x5fc50c8a150da6 0x226413682d50516)) (q (w 0x20642ac814f0ba2 0x51c004813d0ffe 0x2e2e5800b00e2 0x194033806904e5) (w 0x2c13440658ab2 0x4f440c826702d6 0x172c03881470012 0x110a005c6bb00ca))) (q (q (w 0x19620984a901ae 0x17ea005c1650015 0x100c26440678456 0x30c0584069892a) (w 0x35e2c2854480e3 0x51e27484eb00e9 0x1e120b2c10d0161 0x1d406e403b8076)) (q (w 0x3762e384eb09d2 0x1cca0d8c0750531 0x45603f807b022a 0x15142a483f70769) (w 0x6600c84ef0383 0x16a0e1c4db13bd 0x2cc214405b8932 0x211a0fbc2f3053a)))) (q (q (q (w 0xcdc4ac42098ae6 0x35e27380d6844b 0x1892115c0ab08a5 0x17442e682e30ab2) (w 0x99e4e584ca84bb 0xd4a134c4e70db1 0x13840df87fd07d2 0x9b61aa8434837f)) (q (w 0x16d4013825b0311 0x2c2e640278a8a 0x96e1aa842e8313 0x1da439688b30ec1) (w 0xf24376811c84e3 0x1afa08ec319059a 0x104c4cd42738506 0xd401b87fc84ef))) (q (q (w 0xc40198836806f 0x10ec01586e284f3 0xdb422c80e08057 0x1b5a13dc52501c3) (w 0xac373827b04f2 0x1bda015c0370dde 0xa0436f89b90b9a 0x108c15484f50166)) (q (w 0xcc0f281a90842 0x1bac20680350062 0x1b8c01586db0012 0x1bec01988508057) (w 0x2782015c0350056 0x1bbc13b86e70b1a 0x1bec00486eb006e 0x9e436b82ab0606)))))) (q (q (q (q (q (w 0xae01580350066 0x86422d80c904d9 0xb0409889748063 0x19ec13340338576) (w 0xb04111852c806b 0x27432b85c5063e 0xfac496806d0142 0xc3449b8081062a)) (q (w 0xac14087870df2 0x66c08340378116 0x149c1c740a1817e 0x4c629f8770820f) (w 0x79617589b30211 0x20b2111c08b0f01 0x22c305426d8116 0x9e6045862084ef))) (q (q (w 0x1892027c08b009d 0x22c308428d8116 0xac045806c851f 0xac045862280db) (w 0xac04586128527 0x22c0158628852b 0xac045862c853f 0xac045877c8567)) (q (w 0xb0601587948573 0x1822162c02b0c19 0xac30742c78056 0xac045892c8593) (w 0xb4e01589428597 0x1b5216ec02b12c5 0x22c33242f18116 0xbee015869e85eb)))) (q (q (q (w 0xc36045802b1275 0x152187c02b0831 0x22c1f240558116 0x22c4cf43158056) (w 0xac04586c6863f 0xc9601589c88643 0xc26045802b0611 0xcce045802b1049)) (q (w 0xcde045802b146d 0x1a2a19cc02b0c61 0x22c048433b8116 0x22c32840918056) (w 0xac04589c08683 0xac04580b68687 0x33604580cc816f 0x5aa044c02b0111))) (q (q (w 0xac122416b8116 0xac03542458116 0x22c039406b8116 0x22c12e40738056) (w 0xae01582728117 0x9b212ec29f04d9 0xa8c22242738582 0x5f4089826c868f)) (q (w 0x15c436241138306 0x1d121a4c6cd0d82 0x116c21c434d914a 0x2b60b980ac86a7) (w 0x1a320b9c6370571 0x1d42194247848e 0x58e030816286b3 0xd7e03f85930435))))) (q (q (q (q (w 0x13121b8c4bb1069 0x5cc1d141038206 0x14842c7818682e7 0x61e4b487850f92) (w 0x17521a3c5c3068d 0x197a1b9c2e10cda 0x8840714375851a 0x13fa071c047055a)) (q (w 0x82c00c42218352 0x6624188d108f6 0x11ec177863f0259 0x1fba096c48311a2) (w 0xdbc46d42ef890a 0xbc628382f086df 0xb3c2a383cb0919 0xb3e00483170426))) (q (q (w 0xb21bbc00904e1 0xd44440402d84c2 0xe740fe827286f3 0x14bc29882870742) (w 0x50c0c541fd8b8a 0x132c0c2816a8287 0x264097811086ff 0x89c0a980668133)) (q (w 0x842134067910a 0x25c1534021804a 0x7bc42687ba8223 0x20c0de8036825f) (w 0xa8c21f80de844f 0xacc2e082850c86 0x64c04a879d011a 0x23618187eb101e)))) (q (q (q (w 0xe618080390655 0x7360e682ff0549 0x1bf2151c7bf061d 0x17740f288a1055a) (w 0xbac14588730212 0x17820f2c9e90012 0x1eac1fa85470586 0xc5c00785930abe)) (q (w 0x86410b42c38632 0x171414481fc8633 0xe0e169842083fb 0x1af4117826d09ea) (w 0x63c14182a4845f 0xc0618082b8831f 0x38e22d80e30465 0x91626a82650489))) (q (q (w 0x996027867f04cd 0x88a1c2c55904ed 0x34649b86af01a2 0xd620e0ca2b0381) (w 0x584444425b84b6 0x35407a415d82ba 0x1f943ad40f582f6 0x4b6242812c82c3)) (q (w 0xfd41f9822b041d 0x5ee27784ed0a82 0x8ae25782930d01 0x161c30082c30bf1) (w 0x92e12584448587 0x1da21acca110ed5 0xd64261813d0b9a 0x2be27580ae827b)))))))) (q (q (q (q (q (q (w 0xd643b4887b0311 0xe2e0648a448713 0x19fc1c589cd0e51 0x156416a82e3009e) (w 0xa2c2e685d1136e 0x1da435e87df0e8a 0xf74368438d86b2 0x76c1c7c4d1009e)) (q (w 0x1d940c28373111e 0xb6c17187450712 0x17441ac87690d7a 0xe461ac87690e52) (w 0xe4e1ac85d10ed1 0x6e43e7816310c5 0xe2414e87650352 0xb5416d87450516))) (q (q (w 0xe341c880c90726 0x4f61ac8769027a 0x99c00f832703d1 0x7c0d5822e803f) (w 0x13c33f82790c32 0xb8435e82e30ab2 0x13cc05b842283d3 0x2de2e6855905a6)) (q (w 0x116405083650729 0x63400080bb01da 0x11c2938179016e 0x9b41a5834f04ce) (w 0x13c33f82790c72 0xb8435e82e30ab2 0x17340f48737055a 0xafc21440a181de)))) (q (q (q (w 0x9e431c80a10842 0xb8417185cd0ab2 0x28607787510d7a 0xa3c116823109f9) (w 0x16fc20880bb0c76 0x147a05bc4210852 0x28fc3b2859f06d6 0x6e41a686a7033a)) (q (w 0x291437e81f50e6e 0x1d14145821d1372 0x108c2df84f881db 0x8b411880ed0166) (w 0x1da416a876b05ae 0x3b609e87510142 0xd9422780cf01e5 0x6fc3b2419d88b2))) (q (q (w 0x66c52287d70e6e 0x6340ce8219017e 0x108c43c801305a6 0x3ca0f4c7510d7a) (w 0x19bc0f480bb012e 0x15413c826d0c72 0x1af405b834f01da 0x1d4405082d501de)) (q (w 0xda40074097827a 0x227422c80a70896 0x1d1400984910516 0xb5416c8137129e) (w 0x6a43e787648027 0x8640cd81f70fae 0xb943a880eb033a 0x18e41698663031a))))) (q (q (q (q (w 0x104421480bb0c6a 0x1341dc892b06a2 0x1dac35e8013012e 0x1d44050876901de) (w 0x5741954013827a 0xd0c210404d82fa 0xcac0f78183012f 0x1da41758872814f)) (q (w 0xbea05bc54d0ab6 0x1084268834f058e 0x2dc04b8183129e 0xa0c3a280a705fe) (w 0x1af42e282810a32 0x4f43a880130ed6 0x124417b884a814f 0x60c4a787690656))) (q (q (w 0x9ec39b40ed8d76 0xaa40e581bd0eca 0x9e432182c501be 0xe417c8745016e) (w 0xa9a05bc0ef0d7a 0x5f413c864301be 0x1af405b832b03de 0x102c20885c301de)) (q (w 0x29c07580ed081e 0x1dac09e87510026 0x1da41798872814f 0x2de2a683b90ab2) (w 0x1d4405385bf088d 0x29e3b580b7027a 0x87c0a8885d0225 0xaec0c78183013a)))) (q (q (q (w 0x3cc1958329057a 0x29c35e828105f2 0x3ae009813d0ea2 0x3ac3a2860103c9) (w 0x4c05385cf0ed2 0x2192009c13d0ed6 0x157c45087670352 0x180443989e90212)) (q (w 0x3ae17c8744814f 0x29e09e80a70ed5 0x1dac053854d10e5 0xbac075832a814f) (w 0x1ca40c280a705aa 0xf7411540a78026 0x35444784d101d7 0x3cc1d6832d049a))) (q (q (w 0xa2c3a282f91196 0x4c3948185014e 0x173405b8264814f 0x1af43b486bb06e6) (w 0x4c39481850ed6 0x2740894013814e 0xaf41958329043e 0xa0417c80f30576)) (q (w 0x9b40ed897e814f 0xcb416b82d900d6 0xbf435e818510de 0x1be449184910f0e) (w 0x89c39b40b78bce 0x248c05b872904c6 0x179c47b86f90fca 0x1f7c3b4801305fa)))))) (q (q (q (q (q (w 0xdc00082ca816f 0x23dc000c7eb0502 0x4c17e87e50f0e 0xd4433386e4806f) (w 0xb5c16c806b04da 0xdc0c2886f065a 0x23dc3a882fd0d7a 0x4c05b86f90f0e)) (q (w 0x1da405085d0806f 0x21443d87668143 0x2340f18765066e 0x17bc2e884a305c2) (w 0x14c1c581a90e6e 0x286450a83d1129a 0x1d1414586bd0192 0x1da40b080ef006e))) (q (q (w 0x21605080130606 0x2862e184110595 0xa7c4c782570555 0x26c08840b78c4e) (w 0x2ec09b87b281ab 0x108c05b863501aa 0x17b43f580a18142 0x1d4405bc8f71022)) (q (w 0x17c22640ed8026 0x248c3b2845703da 0x40c47b880f011a 0x4d411e801d0616) (w 0x279437e8737069a 0x21417580ed0716 0x4c2f380ef0606 0x17e01b87450516)))) (q (q (q (w 0x19e4172804b1475 0xcac03582290cc2 0x12e0c285cb065a 0x94419b86670b99) (w 0x1af42e882e1065a 0x1da2035c1850026 0x17b43f5806b0096 0x17c39480370bde)) (q (w 0x4a01bc01311ee 0x24a009c0370606 0x9dc4fd403789de 0xe742c1852e8097) (w 0x1a3c13c80690aa2 0xe74139405f89ae 0x45c16840698742 0x151a035c4ed0a76))) (q (q (w 0x1aa042c3d30796 0x2b43e1406b8b8e 0x23610c82ed06ca 0x83a049c0090025) (w 0xd0a056c2e7040a 0x3b621084230172 0x1d5a081c2950d29 0x42600480130406)) (q (w 0x702088c7df1249 0x136c0484113829a 0x36c3b7409189b2 0x17e41e5887081b7) (w 0x287c2f081c905e6 0x157c30082c30b0e 0x54c2f988ee822f 0x130c03585c8827b))))) (q (q (q (w 0x23fc2b0894d0516 0x106c160810a80d7 0x42e2e281c70f3a 0x13540e582810f76) (w 0x1d2c3b781a1025e 0xe1a0a6c5cd0fee 0x24009814d0b9a 0x45c2a6806b029b)) (q (w 0x1d5c20680da82a3 0xd2c50a415d8e96 0x17343b7815d0f4e 0x45c0a880090026) (w 0x36a0a8c06b0a9a 0x17343a587610826 0x45c2a6806b02a2 0xd820a8c0090026))) (q (q (w 0x16bc0d68159094e 0x158c035815101a6 0x27644a2406b8012 0x9840cf8061109e) (w 0x1514004813b094e 0x1ac062858709ce 0x34e05f88ec818b 0x244c1b38149042d)) (w 0x3142c3803709ce 0xc580d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,38387490337292496591372312),(1,449219581772658368276835742474102397698069),(3,140754468823253),(4,2089179),(5,15704498285),(6,8523096095),(7,13825851550),(8,9335047913925221064853),(9,1785946),(10,89620802109591),(11,981891933634003099),(12,9335115480016541622435),(13,3947882487940049682467),(14,17047347391),(15,101559509070806878855135256),(16,5704925189),(19,77380034168494073174573224),(20,122060220711065),(21,218257487716356),(22,11476992167),(23,51682751430733),(24,14295654553),(25,85232590976020240381853719),(26,26307297312),(27,1071986469458370723),(28,4026941471),(29,9408911461311208661161),(30,139650460008573),(31,9445881506254179262650),(33,1139542112129949884),(34,17717067785),(36,7181320251),(37,2988723862496277135364),(38,47834460553247),(39,1842014031989407748),(40,139104060407995),(41,112162736734356),(42,37479504587904174327562244),(43,138550948593688),(44,8389492795),(45,745503),(47,8032146196278490624047611071660036),(49,13691617436),(50,50033617788953),(51,140754602877115),(52,264946674236677399775751061508),(53,17114702059),(54,222656339492894),(55,56630687998031),(56,7158138430403957178518),(57,4021813589317695930372),(58,117111008805013),(59,118210789105823),(60,127008492937366),(62,11215899645284024909856),(64,8523235375),(65,8523309094),(66,1071985918763180202),(67,8523595823),(68,118780098043404113621958660),(69,222659493593092),(70,972895731307667608),(71,10805821592),(72,2008173977114134460541884896083972),(73,2089050),(74,56629009915926),(75,25692699131016035510140932),(76,1270046982769172501),(80,33550864717135491081945112),(81,10404224894390134603803),(82,106663500767381),(83,405365751932215300),(84,112162736603173),(85,106663500800151),(86,102816082665626),(87,140203236073635),(88,7158138430403755819156),(91,69824693125144),(93,1243008891927830546),(94,1044909886448263253),(95,106663500783765),(96,8781713157804248031390),(97,106663500816533),(98,17114685671),(102,1769956439092584452),(104,2576121058888343650620797123502084),(105,58639691414326048294379670),(106,4160921619),(107,129758144553130),(109,1135033558256730171),(110,1040456322788032680),(111,10256777031044749778962),(112,127558852731033),(113,14295572633),(114,968380583385489559),(115,117660831645847),(116,981891931754954907),(117,38084668604606074717585438),(118,25692699131016035308814340),(120,128654538793125),(121,483350),(122,2080579604),(123,959370086669648025),(125,46731190542344),(128,140203236540631),(129,201765618565150),(130,1148536666665377990),(131,972891882010476713),(132,9408974501254523502618),(133,2089330852929172005902573927415812),(136,963872583228055643),(137,2631807836406672763697066608738936456282849428),(138,1148544912935313583),(139,17114833131),(140,7181320227),(142,9408897926870947217567),(143,986394981894971547),(145,986394983572717723),(146,8633923006041897058458),(147,129208120066204),(148,873799494055248023),(150,9335047913925221171363),(151,6912720941),(152,1144040761672384606),(153,17046134822),(154,9372022453122037596330),(158,636378257884660029478548234418),(159,127008827957397),(161,10805772437),(162,5839142943),(163,127008828465301),(165,59380205068333),(166,9408974511154289377388),(167,37782953694568027492286468),(169,140202699579566),(170,17047175231),(171,117661972283475),(177,138553297944749),(178,7158138430403487367195),(180,12175328522440708546626),(181,562999986904825860),(182,9371792768990681874602),(183,46734747344921),(185,32039412254177979615526942),(186,8523571231),(189,71032767692556661113192635),(191,1148536116775075993),(192,6308470809),(195,127008761372885),(196,1917053),(197,10805805208),(199,7248265251),(200,1342130966160039973),(201,8523669551),(202,8560262145932539855043),(204,26307297305),(205,968380583385440407),(208,138550948364326),(209,8781695141206178513064),(210,139654889193580),(211,9335124487216131694765),(215,1139539913106489500),(216,7859186777094421364898),(220,94569275629730),(223,12027741054103676330019),(225,5503410211),(230,6912622639),(231,69825901060143),(232,127008761045161),(233,1058449279075770522),(234,140203773485214),(235,129205167038633),(237,6912843801),(238,1819487237759631392),(242,9445881522746719428761),(243,1144040761672925310),(246,1892515),(247,7315374125),(249,1049442079217098900),(252,6107619350),(254,2231332483792551035176003374907396),(255,140201558532283),(257,51683154108442),(260,481941791554789417),(263,103366643761306),(264,16040943774),(268,1589427),(269,71939794175222701240975528),(272,11073847364),(273,31132717844411217835343876),(274,4631060530),(281,14765695129),(284,1071984270166909123),(285,129206912041109),(286,9371792768990681841823),(287,138548666662945),(288,139654889177151),(289,1135026967227105375),(290,38388006922677856573292548),(291,71333560175305834697695396),(293,463925193283878934),(297,47834460569629),(298,9482675911360431816840),(301,120960776315042),(302,23576857594774246886965252),(307,22549200928),(308,15772475607),(309,1153051260939133103),(310,1747438439814627332),(312,1135026967227334780),(314,1369121227842879528),(315,1769956437951479812),(316,1783467236833591300),(317,127008022798489),(318,1148544913002422431),(326,1823999633479925764),(327,1805985234970443780),(329,220457316237342),(330,224855362748446),(333,128653061865505),(335,213860246470686),(337,1788045606406217762),(345,217708537167902),(348,215509513912350),(352,1751936541212688388),(354,1787965338231652356),(355,1769950939722170372),(356,1805979736741134340),(359,631425591143892819641814704303),(361,1751946989861617668),(366,1769961388371099652),(367,8389091357),(375,139104127525077),(376,264950301456979698622377639940),(377,16980213949),(378,1765463285496799278),(381,1765463286167887918),(384,215509514051630),(388,215509514051643),(390,2089281330794276300549214401871876),(391,1787979085415464964),(392,8523309087),(393,9371999958215322099796),(394,38387305941926947867738142),(396,129207784456354),(398,17047216314),(399,31132976175410884515184644),(400,1751970081485447198),(402,213861655527428),(409,4685950432361981526046),(412,3136320315491635994658),(413,37480722275684917994291204),(414,107212988154007),(415,1148547663123751107),(416,22971214066320769101824004),(417,25692219515670119061798916),(419,463924643527966771),(420,1144042963648503813),(425,990909029164458132),(431,77077728908584877448069288),(432,129208120066218),(433,10403119255),(439,8670987646370668118211),(440,140202162692303),(442,1373639670742876164),(443,1148556457807118460),(444,5839167565),(446,9408902456310104449197),(447,563001636575420420),(448,128108004565142),(449,1751946988854984708),(450,14499703851815465615364),(451,138550948364351),(453,959370086669688985),(455,3505223671767898488836),(459,8560262144282265665672),(466,712735),(467,103366441738291),(487,138552223965370),(495,112161528783004),(514,184723389923404),(526,138553901662310),(536,66497967581803813602001044),(579,138553297944788),(594,56630956449871),(597,69825901322319),(607,139652943790294),(609,1925283),(614,184724262338636),(625,58829979541554),(632,1135033562418184316),(643,7181492271),(648,139103859081404),(652,6577365011),(666,60480320782378),(690,139104127639708),(694,17046167611),(698,1071985916481134748),(721,138554169589859),(722,1024077),(733,1369127825113989160),(751,373832857959227418),(766,58830784684073),(771,7382818851),(782,8744810636617775857818),(789,1139531664554655897),(791,3186987),(798,3350805),(802,3186971),(821,3187015),(822,7315234848),(836,846774597756059796),(840,151734819397650),(851,59380540481577),(857,85232627959588627222331413),(859,69826169856062),(861,1024029),(871,9408897926320587399322),(873,846779546229661850),(884,1071984270166769859),(886,15772180658),(888,71335294344894647226482863),(890,1144040760464621638),(892,8523595835),(894,11476992165),(895,1053968769125179486),(911,1071985919098577069),(921,1148544913472184495),(922,1035945574523011158),(963,8523726907),(973,15772475570),(974,56629009989673),(976,918837139931873428),(977,1148548761293119647),(989,7248601124),(995,463924643528065103),(996,127008023158934),(999,6912770084),(1004,8523571262),(1005,140754603008190),(1007,1024059),(1010,8523538494),(1012,104466222637210),(1013,8523472958),(1014,139652943569070),(1015,16980484252),(1016,1040463),(1017,8523472928),(1018,801733103521562772),(1020,53881908928571),(1022,6912786470),(1023,15705358435),(1024,6107619360),(1027,1677885448),(1028,1884165),(1030,6107619354),(1031,1040478),(1032,1040471),(1033,61027056476192),(1034,1071985919501590726),(1035,1040494),(1037,8523538491),(1038,122060220801174),(1047,6107603012),(1056,68726054101069),(1058,3020202016),(1059,60480052543529),(1062,4161118245),(1063,119860459299015),(1067,1053968769662468258),(1070,7181344845),(1076,140204712976606),(1078,4161241113),(1080,71939794188730202729169068),(1085,15772475579),(1088,5839167556),(1092,51682885672982),(1094,8523235366),(1095,770073),(1096,1548413),(1097,1004406083547447455),(1098,6107619398),(1100,15704998013),(1103,139104060408012),(1104,121507981590685),(1105,15168004259),(1106,139100973129898),(1111,1851579),(1113,6107619353),(1114,655385),(1119,8781695141208057520291),(1120,1040475),(1125,483366),(1128,139103053717676),(1131,7382818854),(1134,972886384317628497),(1138,8523726939),(1147,1040415),(1148,6107602964),(1150,9335110951675620638893),(1151,15906726044),(1153,7969822195093433688212),(1162,9335124487216131555484),(1163,1071985919098699932),(1166,68723637968944),(1172,126458065084500),(1173,5704925261),(1175,58830784667689),(1178,5704925251),(1179,8523309078),(1187,69826169520175),(1190,13691756731),(1191,770077),(1194,128657222557782),(1202,968391031027605652),(1204,130857387704535),(1207,51682885197843),(1208,1139541563380678826),(1213,8389091373),(1214,68726389317673),(1217,954865384107655252),(1218,423388398255300637),(1219,51682885673030),(1222,990910129816936596),(1232,120960709206221),(1243,1024045),(1244,139100771614868),(1247,51682885672985),(1251,1139541563380875466),(1254,22549200921),(1264,1071983719337336985),(1266,959370086669680804),(1268,17181941980),(1279,9371819791137262174334),(1281,8523364145386782736542),(1283,8781690634858913095846),(1288,17114833109),(1290,118211795779737),(1295,17181941933),(1301,1058458075168858268),(1304,1144052858179518559),(1308,1062978719843868847),(1314,846774597823176852),(1318,9298212981914779746415),(1320,8707921659766834151599),(1321,963872583362273338),(1323,1135009369202589759),(1324,7181205540),(1331,6912696361)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2422393 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x90c09dc41308c1 0x5ec08941498ec2 0xebc1d485d105aa 0x1dbc04a873c8227) (w 0x2ac052831b0226 0x3c24383ff075e 0x33c22c8455011e 0x241c0844b00ee)) (q (w 0x23e0a985ff05ee 0x151203bc0770635 0x16c404784ef1146 0x17dc062806b022e) (w 0x1342047c58702a6 0xfb41af40958096 0x54c03b85fe8157 0x1c7c05540778b0e))) (q (q (w 0x2ae03585870a86 0x13b4052819b0fe9 0x7fc22980ab0b8e 0x1ac0478077006e) (w 0x1de2c381530bfe 0x21c411a881d0b6d 0x17fc0ff806b0a8e 0xf1c10d408f8b0e)) (q (w 0x24047884f00c2 0xda4007817100d6 0x161c0a985ff00ee 0xda400781710702) (w 0x161c0a985ff00ee 0x66c052868880ef 0x9ac2db85f30702 0x13b41da83cf078e)))) (q (q (q (w 0x28e412f8a510b8e 0x30408b8009062e 0x1fc035858700f6 0xfa4039407b80ee) (w 0x156c0e287fd11ae 0x173435887470e62 0x1ce12484f10fbe 0x1ca02bc88f00ad)) (q (w 0x31403b85ff0922 0x1ce03d8587022e 0xe6c367810d08c9 0x84c2a285470b8e) (w 0x1ec2ff849100e6 0x161c004801300ee 0x224409e407380d6 0xa61b4802880ef))) (q (q (w 0x1ca03dc67904cd 0x2734391407f81c6 0x9dc33d87df00fe 0x15642e882e30ab6) (w 0x23e06288090b9a 0x23c3a089cd02d5 0x1f7c17182770cf6 0x17342e8855b0ab2)) (q (w 0x31400480131012 0x8fc0f7807c811f 0x1d5c32e807f029a 0x7340e5840d061e) (w 0xe1c14082a50b8a 0x202426a81d90e96 0x1cc0048013083a 0x1f60478117018a))))) (q (q (q (q (w 0x181c3fe83e90b01 0x17140e6830f0396 0x96c167800e80ff 0x1e8c01b845506e2) (w 0x1f42c3806b022e 0xf541bd83fe811f 0x7c42db40ab8752 0xa2c029829903e6)) (q (w 0x2ac03180c3129a 0x75c2c3806b006e 0x45c243807300fa 0x412039c4bb0012) (w 0x1ce203807306d2 0x124408680770211 0x7fc00785ff0d9e 0xdba03bc28b0f46))) (q (q (w 0x1dc03984ed067e 0x1ac03e8067022e 0xc92039c08f0b0e 0x9b40a7846312de) (w 0x17442ad855905c6 0x1d7420984930b9a 0x8ca03bc6c10ede 0x151427781b902c6)) (q (w 0x1f610c80f70dfa 0x1fd202bc11100ad 0x1f402b803700ea 0x2400985d105aa) (w 0xeec18640378432 0x1184231835d013a 0x7e41d284c90306 0x135420988950f8e)))) (q (q (q (w 0x1d84121873d0996 0x240098077006e 0x53c2e640379012 0x1aa426a80578b4a) (w 0x25203ec493111e 0x76c24a82e305c2 0x1c9c0c2888f0ba2 0x1f6138807d0d72)) (q (w 0x45c03980c500ee 0xdc07180090026 0x314039806b0b0e 0xac03f4037822e) (w 0x22c2ac869304f2 0xb8c17088090b9a 0x179c29484d50ba2 0x4ea03bc0090026))) (q (q (w 0x4c03b875d0926 0x2400981490012 0xcc427685430736 0x1ac08b8587006e) (w 0x28a01bc0c500e6 0x1de230846702b6 0x1bf414e80bf00f9 0x150c2a384ef09da)) (q (w 0x191413f80770736 0x156426a826d0b8a 0x20243ef85cd02ae 0x174417082e305aa) (w 0x1d4c249837e80ef 0x1de40480770eba 0x253c4b7835d0619 0x16c44a84a506f2)))))) (q (q (q (q (q (w 0x1dbc3ab81090e7a 0x202403b87610486 0x1de00480130bce 0xd440b5804b1169) (w 0x174421082e305c2 0x15a03ec37f092a 0x15e03e874f1252 0x9435a88810d71)) (q (w 0x149c02380bc80ff 0x15c3b0875706ee 0x55c004801300fe 0x1cc01b80770bce) (w 0x161c08b806b018a 0xde23b80128013 0x4b2023c46f0025 0x120c4d040578522))) (q (q (w 0x1ce22a819480d7 0xa203bc4e9140d 0x1843d040298976 0x8e011834080c3) (w 0x23203fc0250685 0x140df408b8062 0x2362e08090800b 0x4a047c3ab0025)) (q (w 0x12c400940918766 0x2761d88012812b 0x4a051c4b50025 0x11ec00940ab88fe) (w 0x3060908012817b 0x4a061c11b0025 0x120400940c588da 0x44623e8012820b)))) (q (q (q (w 0x4a089c4790025 0x48c009411788d2 0x47e08f80128237 0x12fa009c4750025) (w 0x117c1da412188be 0x3a622f80e88247 0x122200bc45f002d 0x117c246412d88be)) (q (w 0x22e22a808a8277 0x23209ec5c1068d 0x240c4408d8b7e 0x38629080e08293) (w 0xa940e5884d0215 0x14cc15b84668217 0xe9a0a6c5c30b82 0x2d403f414f8bb6))) (q (q (w 0x261408785de816b 0x60c0be825c821f 0x28c04a800e82a3 0x2b409f8079012b) (w 0x13a4031811b00c2 0x7b42e481050156 0x3c2051c0510516 0x18a056c20f0da6)) (q (w 0xcc416040f18156 0x3c608280f0827f 0x150a023c08f008d 0x1164481409d813a) (w 0x566047806282a7 0x150a0adc5430e3e 0x166404e415982b2 0x13ac45f409d89ce))))) (q (q (q (q (w 0x244276854282bb 0x5842ba811a82c3 0x23c2a441638186 0x13bc27681b082f7) (w 0xbfc180418d8b8e 0x66e24c82b8832b 0x6762f280cb0fdd 0x25c20cfc35706a5)) (q (w 0x1f6439741ad8422 0x279400887f48363 0x176c468828b03ae 0x6f62af8019000e) (w 0x6fe376823b0539 0x1dd20cfc0c9033d 0x1bfa0e0c7d914b2 0x22cc3b141c7892e))) (q (q (w 0x6c60aa87d90362 0x72624984970ec5 0x14c0dbc1b70fe9 0x6dc14e41e38516) (w 0x234402b81e2836f 0x6d40db41e38906 0x81c00741b7853a 0x84448b8915075e)) (q (w 0x5c0bb41e989da 0x62c0de80e7063a 0x484468848503d2 0x48c0d64017817a) (w 0x18411e801d01d2 0x7614588fd041a 0x1004073c1c90991 0x27942e48345020e)))) (q (q (q (w 0xa2c02b801100ea 0x67405e842b085a 0x3a60ce80bd0362 0x101c00788930895) (w 0x1d4293836500e6 0x15c008824713ca 0x1ac03184550516 0x61a008c2ef0196)) (q (w 0x1ce0e38057828e 0x138c20d82230549 0xa0424c84950b8a 0x1cbc3a68771111e) (w 0x55403986cd0eea 0x2f402b87ff0022 0x215a008c0e9033a 0xabc0d981eb0a3a))) (q (q (w 0xdec10c829d0532 0x1444219843706aa 0x6c2021c0110086 0x10c00880bd03c6) (w 0xd5410c81b680af 0x234402b8455086a 0x8cc008c0110086 0xbdc45281548087)) (q (w 0x10d41a581c100af 0x1bf40d48043017a 0x116c018838b01ee 0x4650880110192) (w 0xd5410c82210539 0x17942a684370696 0x10e00881af0196 0x5543ec88070e5d))))))) (q (q (q (q (q (q (w 0x10412a839480e7 0x5c0de836500e6 0x10ac21680b3017a 0x1c2eb801900ea) (w 0x69a00cc0110086 0x1ce145811d03aa 0x5a00cca110031 0x6dc10c808b1422)) (q (w 0x4402188d10032 0x35c3ec81e6802f 0x121424185d7003a 0x15c02180bd11a2) (w 0x32414e86fd000e 0x5c018838b0022 0x1cc26984fa8033 0x2c4086880c803b))) (q (q (w 0x7439a81f9019e 0x48c1be401d8126 0xd5400e802902fe 0x6d421a879b0696) (w 0x10c46884830bae 0xe2c0d480190126 0x32422d8031053a 0x1e0088007002e)) (q (w 0x1c9a008c86d0e5d 0x1ac00887e510da 0xbac0aa82f305aa 0x232008ca11000e) (w 0x72408785c5043e 0xa0401c82bb0826 0xca4366874d0ec6 0x67c00840178fb2)))) (q (q (q (w 0x1e00382f30906 0x460b180c10421 0x2002009c08f0026 0x54426840198306) (w 0x1f6c01f8868803b 0x40c2bf40298c02 0xe62b281588063 0xcaa01fc40d1255)) (q (w 0x1d32021c32d0b76 0x204199406b8ff2 0x13dc095807e80e7 0x9b203ac54d0fde) (w 0xbac2f0408b85a6 0x11e0558046811b 0x2f64f48a1f01e1 0xbac3f780c30c39))) (q (q (w 0x13e2051c1ed0146 0x72060c553109a 0x19e442e80c1080a 0x1ae4003874f003b) (w 0x15e419085e9093a 0x255440b84a10946 0x1e206bc49d0ebe 0x3a649b8079819e)) (q (w 0x1ac400e40f18e82 0x1c07880e909ae 0x1d22078c5790642 0x17a405180f101d2) (w 0x35c25184a10922 0xc4c40b40d7902e 0x15e4190801c81d3 0x762f484a30942))))) (q (q (q (q (w 0x1cac14d81db04cd 0x128425182950cfe 0x3c407780a081e3 0x127400e876d0afa) (w 0xd242f484a30942 0x1c07488170ffe 0x76407849701ae 0x80a026c0550099)) (q (w 0x19fa04cc4230132 0xe7c20280bb0c7a 0x135c06080968143 0x53c31540bb84a6) (w 0x4fc30a40d7855a 0x104022835b072e 0x61406c80f9088a 0x76406b872f08ba))) (q (q (w 0x1d8c0ab87590d9a 0xcc405989fe8083 0x111416380890dfa 0x2ec150819500ae) (w 0xbac05e85210082 0x171408c849b00d6 0x146436681570ec6 0x743ac877509ae)) (q (w 0x1e40794041800e 0x10424880a30e9a 0x4641784041803a 0x1162e2813d0a32) (w 0x127c022406b89ae 0x135c36681570ec6 0x11600387590ee2 0x1e62a988450f75)))) (q (q (q (w 0x2372044c18501da 0x53c268834b01fa 0x1d40a880510842 0xd6c1f3892f08a2) (w 0x35c22c86f50e7e 0xa043a680890e5e 0x1b3428c81190a0e 0x17143b8885d0922)) (q (w 0x2f43ac877509ae 0x15414681dc80eb 0x134407a80ea8113 0x1bd2051c1850172) (w 0x9dc0ec879d05ea 0x1b3428380a30112 0x1dc40c2807910ba 0xac421d87590b96))) (q (q (w 0x31c05583de8147 0xab4522862b052e 0x65a05ec28b05d6 0x15c16e81fb0356) (w 0xf9c3ce81c5032a 0x1cbc05e86f50e7e 0x1c3ac86cd0146 0x28e2e1877109ae)) (q (w 0x29c02180cd0cb5 0x1d3436681550a0e 0x28c3ac885d03b2 0x1dc40c2804500ea) (w 0x1c00e87750082 0x19ac00282d2818f 0x65c16e40d784da 0x77c0f082fb056a)))))) (q (q (q (q (q (w 0x1344197832b0272 0x35c16c80fb0172 0x1e4063873f0bfa 0x217426b86cd030a) (w 0x170c21d87590ee2 0x1c03a80a30e9a 0x743ba8041008a 0x37c06686408173)) (q (w 0x2e407980a702be 0x1d420880a30e9a 0x1c3ac885d0d9a 0x1dd402080450876) (w 0xa8405d4041803a 0x27c3ac86cd0232 0x1d8c44484d70b8a 0x1163ac877502ae))) (q (q (w 0x223c03ac0e10e5d 0x104003801d008a 0x1c4df8758808b 0x24bc026830c8147) (w 0x28c39780bd0e7e 0x253c36685cb0562 0x222404f806f10ba 0x1c3ac898706ba)) (q (w 0x1e404b404d8ee2 0x1d3403581c302fa 0x1714444809f009a 0x135c36681570ec6) (w 0x1c3ac8771129e 0x224104804a809b 0x1b342e584cf00f2 0x1d6442e894f09ae)))) (q (q (q (w 0xf8429a406b8562 0x15cc00285050402 0x9b414f862f0cd6 0x2f439f892f0bfa) (w 0x1ac0be81850e5e 0x21744a784d70d9a 0x1ae158843b0eb2 0x4cc09781cb0115)) (q (w 0x1ac3a6804902aa 0x1143b8885d009a 0x1044a787750d9a 0x106003801d0eb2) (w 0x1162a9884509f1 0x12626b84d10096 0x1b34024818500e9 0x19e4127829e809b))) (q (q (w 0x4dc133832f0656 0x136026806b8306 0x61439782ad02a5 0xc34024873f02f2) (w 0x1dc405986cd00d6 0x26c0e48495009a 0x118405084c88093 0x1034024894f111e)) (q (w 0x108c1a7809b00b6 0x103401f85c50842 0x1d643ba84d70082 0x147200ec007003a) (w 0x10a020c52106da 0x262024c1850cb2 0x50c0bb404d881a 0xa7400780bf014a))))) (q (q (q (q (w 0x82c11b8207063a 0x45c062803902b6 0x864179889f020a 0x271c0b08545011e) (w 0x157c2c284e7013a 0x2ac515400f803a 0xbac028820f020a 0x12201cc55f0022)) (q (w 0xc441f58001053e 0x1be4533881b039e 0x1d4c18187411306 0x1be425180728093) (w 0xaa037c7470502 0x2232015c5c3126a 0xacc01585c5063e 0x64c2f784a10946))) (q (q (w 0x2039c6b109aa 0x1e7413a832d030a 0x64c14f8659093a 0x18c10e84a30942) (w 0xa04023889f020a 0x1cc40b855f0922 0x1240aa852900de 0x1c007801d0072)) (q (w 0xd442ae4047901e 0xce434387bb09f6 0x1eea024c4d505a6 0xcaa011c0230676) (w 0x8a037c18305b2 0x72c03780491256 0x1d34097813314ce 0x3c3b8803902aa)))) (q (q (q (w 0x172c02386cd0eb2 0x3e00e8529000e 0xab43974023892e 0x19b402b81850dfa) (w 0x6a43dd833b025e 0x1dc44dc829900d6 0x108c43d83510166 0x103424a84990842)) (q (w 0x172c01186cd0eb2 0xbac0078529000e 0x3a011c01d0516 0x21409640399182) (w 0x1bf416881350282 0x1cbc05989b9148a 0x1d64206888f0846 0x14414580230072))) (q (q (w 0x742af800705d6 0x1f643a64023801e 0x8e007802302aa 0x1fc13482d7002d) (w 0x135406a806f0ee2 0x10842e281c306a2 0x1d6420682810846 0x8c2b682b11182)) (q (w 0x3e007801d000e 0x21c255833502e5 0xc54017842108c2 0x5e24b840d11ee) (w 0xb24133863b0d21 0x1084015834f0cfa 0x46428c85c5007e 0x5bc05a401d91f2)))))))) (q (q (q (q (q (q (q (w 0x1c94459874e8047 0x180404981e500ce 0x17a017c007001e 0x42c151852f04ae) (w 0x30427c818f00d2 0xe626b85c50836 0x9e416a801b061d 0xe42a685510bc2)) (q (w 0xa0403785c50182 0xbc3a082f91196 0x18042f380070d6a 0x6e007809309ae) (w 0x1fbc45081410159 0x27a4175828b011a 0x135c358801c805f 0x15bc0fe401d881a))) (q (q (w 0x124413385f70306 0x5341cf803f099a 0xd3c14382c50cfa 0x135c2e282890842) (w 0xe6049840d0042 0x25c16381830069 0x841448553069e 0xe40e1803f0842)) (q (w 0x135c300801d0b8a 0x6c0078093081a 0x1ffc08080288037 0x103414085c509a6) (w 0x1c00d87550e92 0x3c300802f0126 0x492003c00f0012 0x3e1b180a500c2)))) (q (q (q (w 0x17aa00dc4950335 0x4200ec4a10aee 0x9a008c0c311fe 0x2c27385850a42) (w 0xc144a340218a9a 0x156c0a585ce804f 0xbe35d82448053 0x1aec01ac3750085)) (q (w 0xa4017800d060e 0x360c985a509aa 0x4e08985610025 0x1d2a014c55b0709) (w 0x1c39e4039800e 0x11e0038760807f 0x1dba024c0070eed 0x1c3ab4051800e))) (q (q (w 0x17e003872c80af 0x1dca033c0070c05 0x1c3644069800e 0x1ce00381a080d7) (w 0x13c203ac00714ad 0x1c526407f800e 0x21e0038a30810b 0x692045c0070b45)) (q (w 0x1c120408d800e 0x266003823e812f 0x36a04dc0070211 0x1c1c3409d800e) (w 0x1e003813a813f 0x912050c811008d 0xa051c2df0622 0x343a6400382d2))))) (q (q (q (q (w 0x2682052c7470d62 0x1f7c05240a78226 0x64427d40a583b2 0x195c32582250066) (w 0x1b4149800101a2 0x1adc1888083126e 0x64c3ec85ed0fd6 0x12403a84d50502)) (q (w 0x603580510072 0x1cc44be88f7005d 0xbe40487470e9a 0x972019c97b0145) (w 0xc4414080810942 0xcc09885a505be 0xc22019c80912f6 0x211c3ce827707d2))) (q (q (w 0xa042d282df12fa 0x1dc439f86f509aa 0x294404802f0066 0x621d8001005f) (w 0xe402480870df1 0x524000c001005e 0x15c206809c805f 0x401c809301c6)) (q (w 0x1bc01a4033805e 0xe4035809f0a0e 0x1a402881db00f2 0x17c0ec80010012) (w 0x601780330132 0x6000802f00fd 0x203a017c24b0b89 0x162019c74d14a6)))) (q (q (q (w 0xcc03380010042 0x16d4137891c8043 0x19c00088990b0a 0x17342a6803302aa) (w 0xd615780dc8067 0x244291802d06c1 0x130c18c80770472 0x50a016c58509ce)) (q (w 0x11340bb80b101fe 0x86404a80e5023e 0x8e40e8815d1406 0x148c2c284e7102a) (w 0x24c291831d0066 0xb401040338002 0x8601980010126 0x96447b87f10061))) (q (q (w 0x428087d911ca 0x2401e80210a52 0x6ec03940218312 0x1be42b780870082) (w 0x12401c80010f0e 0xd44b4402d8042 0x15c02389e10076 0x1634049840d0826)) (q (w 0xa04004808b0b8a 0x8401c8001005a 0x1084012816a8003 0x9ec408874e8043) (w 0x76435a800d0ea6 0x244069402d81c6 0xc8c0b3803702e2 0x224436987e90fda)))))) (q (q (q (q (q (w 0x400882ad0516 0x25342b0817a8063 0xce10a81d309de 0x62400080110062) (w 0x14f4038815a8063 0x5c42b785410122 0x1fb419185ed006e 0x83c36987e905ee)) (q (w 0x4008828b1122 0xce0088032806b 0x2da01bc001006a 0x38c02b8039812e) (w 0xc401dc04901de 0xb420680208063 0x5ac3ac402181de 0x3bc07180210d9a))) (q (q (w 0x182010c03b0062 0x18c02981b50236 0x10d4088811306aa 0xb6064845b0466) (w 0x6e2018c0370311 0x14c02e814103a6 0xd5c0c4894d000e 0x1e064898d142a)) (q (w 0xc201bc2e30489 0x6ac1c1403b9182 0x185c33d801f09ea 0x174435d802904da) (w 0x1b343ac808d136e 0xf64025401f8b4a 0x39c209801908c2 0x1c3b181c9136e)))) (q (q (q (w 0x1cfc2d2801f005a 0x3bc000803b0d9a 0x5d401b40078042 0x25c3ec40198ea6) (w 0xb4003801f8092 0x3bc01c40218002 0x1c01080570092 0x1f3a010c149000f)) (q (w 0x25941a583d10152 0xb600080c9131a 0xb1c324801b0099 0x46402d834f0056) (w 0x103428c84210b8a 0xac4283802d00ae 0x14200dc06b0002 0x1a4049801b01c2))) (q (q (w 0x8400380090116 0xb629081a28037 0x1ba404d80bf02c9 0xb4057852301c6) (w 0xbc4028858d022a 0x22540a280cf06b6 0x171408c828503f2 0x6c02384930826)) (q (w 0x8403580690116 0x1c00480930516 0x44421840078002 0x253403182cd0196) (w 0xa2c0eb80130022 0x2c00dc001000e 0xb8c01481988043 0x3439785590ba2))))) (q (q (q (q (w 0x1dc2014c1d9000e 0x202401080291182 0x2e2e6800b0012 0xb340e682f70085) (w 0xa3416a802b0cbe 0x1aec2e8818504f2 0x1cbc4db84d51082 0x202401a87590ee2)) (q (w 0x1c14580110066 0x86000800b03b2 0x363ac800d0ea5 0x2024006840d00f9) (w 0x62400581d90042 0xcd4001400b8012 0xa3c33b864b0d66 0x23e42e683c5009e))) (q (q (w 0x108417182e1004a 0x103400082b10ba2 0x2e00581888007 0x1bc40b686fd13c9) (w 0x17442a682d5031a 0xabc000828b0b9a 0x6fa006c00b000e 0x444a6820f0dfa)) (q (w 0xe3a009c28b0026 0x223c0c281db0d76 0x1cfc3b8872f12fa 0x2c00388090062) (w 0xc00c87588017 0x2c2e685d10462 0x62400685291012 0x6c00940038292)))) (q (q (q (w 0x21ec000400b8002 0x253400740038006 0x22bc3e480a709d2 0x36000800703da) (w 0x7a001c0030311 0x2e00580030012 0x24c0248085102d 0x2392009c0030016)) (q (w 0x660018049010a 0x125400dc29f00f5 0x1e404481810932 0x1ac158809903b6) (w 0x1c02f850703b2 0x2c009805100d2 0xbc2010c0030002 0xa0c09e828500ca))) (q (q (w 0x1ac20980d9005e 0x96001800700be 0x9dc02a819510d9 0x1ac00082b10302) (w 0x1c001805f03b6 0x5419e81288053 0x1e8c014849108a6 0x1ff42b7857306b6)) (q (w 0xfc15781c5108e 0x11c04c802100f2 0x1440098019004a 0x22c03480070002) (w 0x132a009c0030016 0x24c0038099010e 0x4c001800b001a 0x56001801f001b))))))) (q (q (q (w 0x114c19582d5001d 0x1ccc2ff8a0305ee 0x7b427484cb0922 0x22cc02385c904fa) (w 0x3400a858d0132 0x4145800b0026 0x2e001800700be 0x360ec80970085)) (q (w 0x24ac136866d0d4d 0xfc00282dd02de 0x10ec32c8671001a 0x28414f82950572) (w 0x1fcc47b806b0326 0x15c003805f0132 0x1600180490016 0x362f688130665))) (q (q (w 0x2534174808f024d 0x14400682f70fd2 0x5c47b8011000a 0x15c00380490132) (w 0x429480030016 0x23dc00e801a8003 0x1a4013885d0132 0x2c02b80070002)) (q (w 0x20ba000c0030092 0x26447c80450046 0x103403481190116 0x15c00080090126) (w 0x1c001805f0016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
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
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u28 := (R u60 (R u32 (R u27 Z1382 27) 32) 60)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2422393 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1025 u5 5),Z2011,(R u120 Z3292 120)⟩,⟨(R u71 (R Z314 u69 69) 71),(R u57 (R u27 Z1229 27) 57),Z2365,Z3754⟩,⟨Z569,(R u32 (R u27 Z1540 27) 32),Z2594,Z3981⟩,⟨(R u48 Z752 48),(R u100 Z1833 100),(R Z2830 u56 56),(R u48 Z752 48)⟩⟩,⟨⟨(R u6 (R u1 Z40 1) 6),(R u6 Z1063 6),(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3375⟩,⟨(R u1 Z383 1),(R u27 Z1334 27),(R u48 Z2390 48),Z3898⟩,⟨Z622,(R Z1584 u96 96),(R u120 (R u100 Z2679 100) 120),Z4014⟩,⟨(R u65 Z832 65),Z1869,Z2850,(R u65 Z832 65)⟩⟩,⟨⟨Z141,(R u70 Z1100 70),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3424⟩,⟨Z451,(R (R Z1454 u61 61) u157 157),(R Z2430 u112 112),Z3927⟩,⟨(R u70 Z668 70),(R u65 Z1676 65),Z2745,Z4079⟩,⟨(R u27 Z903 27),(R u6 Z1918 6),(R u57 Z2927 57),(R u27 Z903 27)⟩⟩,⟨⟨(R u70 Z279 70),(R u71 Z1148 71),(R (R (R Z2297 u46 46) u61 61) u173 173),Z3598⟩,⟨Z504,(R u32 Z1496 32),(R u57 Z2503 57),Z3952⟩,⟨(R u7 Z706 7),(R Z1768 u36 36),(R u120 Z2782 120),Z4130⟩,⟨Z963,(R u7 Z1971 7),(R (R Z3206 u122 122) u125 125),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1035,(R u120 (R u100 Z2049 100) 120),Z3319⟩,⟨(R u7 (R u6 Z318 6) 7),(R u57 Z1235 57),(R Z2377 u112 112),Z3811⟩,⟨Z577,(R u27 Z1545 27),(R (R Z2617 u52 52) u179 179),Z3993⟩,⟨(R (R Z790 u96 96) u112 112),(R u100 Z1838 100),(R u120 Z2835 120),(R (R Z790 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u6 Z1071 6),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3382⟩,⟨(R u65 Z402 65),(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),Z2395,Z3903⟩,⟨(R Z631 u69 69),(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),Z2700,Z4023⟩,⟨Z845,Z1881,(R u120 Z2890 120),Z845⟩⟩,⟨⟨Z188,Z1110,Z2214,Z3445⟩,⟨(R u90 Z463 90),Z1468,(R (R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64) u176 176),Z3935⟩,⟨(R u70 Z677 70),(R Z1687 u105 105),(R Z2751 u125 125),Z4085⟩,⟨Z911,(R u70 Z1938 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z911⟩⟩,⟨⟨(R u7 Z287 7),(R u71 Z1155 71),Z2304,Z3633⟩,⟨(R Z524 u91 91),(R u90 Z1513 90),(R u121 Z2528 121),Z3960⟩,⟨(R u71 Z721 71),(R u100 Z1777 100),(R u120 Z2793 120),Z4138⟩,⟨(R (R (R Z977 u28 28) u52 52) u148 148),(R u7 Z1977 7),Z3231,(R (R (R Z977 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1043,(R u57 Z2074 57),Z3327⟩,⟨(R u71 (R u70 Z344 70) 71),(R u121 Z1260 121),Z2382,Z3823⟩,⟨(R Z601 u5 5),Z1550,Z2627,Z3998⟩,⟨(R u1 Z798 1),(R u100 Z1847 100),(R u120 Z2839 120),(R u1 Z798 1)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u6 Z1077 6),(R Z2165 u105 105),Z3388⟩,⟨(R Z417 u105 105),Z1428,Z2419,Z3911⟩,⟨(R u6 Z641 6),Z1640,(R (R Z2722 u61 61) u181 181),Z4034⟩,⟨(R Z866 u26 26),Z1892,(R u120 Z2902 120),(R Z866 u26 26)⟩⟩,⟨⟨(R u70 Z271 70),(R u7 Z1120 7),(R Z2221 u123 123),Z3495⟩,⟨(R u27 Z477 27),(R Z1479 u125 125),(R (R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64) u176 176),Z3940⟩,⟨(R u7 Z688 7),(R u50 Z1710 50),(R u50 Z2759 50),Z4114⟩,⟨Z931,(R u70 Z1949 70),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190),Z931⟩⟩,⟨⟨(R u71 Z302 71),(R u32 Z1168 32),(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z532,(R u90 Z1525 90),(R Z2537 u114 114),Z3968⟩,⟨(R u71 Z729 71),Z1784,Z2817,Z4157⟩,⟨Z988,(R u71 Z1993 71),Z3245,Z988⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1053 u69 69),(R u57 Z2081 57),Z3353⟩,⟨(R u1 Z373 1),(R (R u90 Z1318 90) u122 122),(R u48 Z2386 48),Z3866⟩,⟨Z613,Z1576,Z2643,Z4006⟩,⟨(R u65 Z821 65),(R u100 Z1851 100),Z2844,(R u65 Z821 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u70 Z1091 70),(R Z2169 u122 122),Z3415⟩,⟨Z434,(R Z1449 u157 157),Z2424,Z3919⟩,⟨(R (R Z656 u46 46) u142 142),(R u1 Z1650 1),Z2732,Z4042⟩,⟨(R Z894 u114 114),Z1905,(R u120 Z2909 120),(R Z894 u114 114)⟩⟩,⟨⟨(R u70 Z275 70),(R u7 Z1130 7),(R u100 Z2258 100),Z3545⟩,⟨(R u27 Z484 27),(R u32 Z1484 32),(R u57 (R u50 Z2496 50) 57),Z3944⟩,⟨(R u7 Z697 7),(R Z1744 u114 114),(R u50 Z2770 50),Z4122⟩,⟨Z951,(R u7 Z1962 7),Z3199,Z951⟩⟩,⟨⟨(R u71 Z310 71),(R u120 Z1196 120),Z2360,Z3689⟩,⟨(R (R (R Z552 u28 28) u44 44) u140 140),(R u32 (R u27 Z1535 27) 32),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3976⟩,⟨Z739,(R u100 Z1826 100),Z2821,Z739⟩,⟨Z1003,(R u71 Z2002 71),(R (R Z3259 u123 123) u125 125),Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z1027 u5 5),(R u48 Z2013 48),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨Z315,(R u57 (R u27 Z1231 27) 57),Z2372,Z3756⟩,⟨Z574,(R u32 (R u27 Z1541 27) 32),Z2610,Z3982⟩,⟨(R u48 (R u32 Z755 32) 48),(R u100 Z1834 100),(R Z2831 u56 56),(R u48 (R u32 Z755 32) 48)⟩⟩,⟨⟨(R u6 (R u1 Z41 1) 6),(R u6 Z1065 6),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3376⟩,⟨(R u1 Z385 1),(R u27 Z1336 27),(R u48 Z2392 48),Z3900⟩,⟨Z625,(R (R Z1585 u91 91) u96 96),(R u120 Z2680 120),Z4018⟩,⟨(R u65 Z834 65),(R Z1875 u5 5),Z2858,(R u65 Z834 65)⟩⟩,⟨⟨(R Z163 u36 36),(R u70 Z1102 70),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425⟩,⟨(R u90 Z453 90),Z1456,(R Z2431 u112 112),Z3928⟩,⟨(R u70 Z670 70),(R u65 Z1679 65),(R Z2747 u125 125),Z4080⟩,⟨Z905,(R u6 Z1921 6),(R u57 Z2928 57),Z905⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u71 Z1150 71),(R (R (R Z2299 u46 46) u61 61) u173 173),Z3601⟩,⟨Z507,(R u32 Z1497 32),(R u57 Z2505 57),Z3957⟩,⟨(R u71 Z714 71),(R Z1769 u36 36),(R u120 Z2783 120),Z4131⟩,⟨(R (R (R Z973 u28 28) u52 52) u148 148),(R u7 Z1973 7),(R (R Z3207 u122 122) u125 125),(R (R (R Z973 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1037,(R u57 Z2067 57),Z3320⟩,⟨(R u7 (R u6 Z319 6) 7),(R u121 (R u90 Z1249 90) 121),(R Z2378 u112 112),Z3817⟩,⟨Z579,(R u27 Z1546 27),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3994⟩,⟨(R (R Z791 u96 96) u112 112),(R u100 Z1839 100),(R u120 Z2836 120),(R (R Z791 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u6 Z1073 6),Z2156,Z3384⟩,⟨(R u65 Z405 65),(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),Z2396,Z3904⟩,⟨Z633,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),Z2706,Z4027⟩,⟨(R u50 Z849 50),Z1886,(R u120 Z2893 120),(R u50 Z849 50)⟩⟩,⟨⟨(R u6 Z262 6),(R u7 Z1113 7),(R (R Z2217 u105 105) u123 123),Z3446⟩,⟨(R u90 Z466 90),(R Z1476 u125 125),(R (R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64) u176 176),Z3936⟩,⟨(R u70 Z679 70),Z1693,(R Z2752 u125 125),Z4088⟩,⟨(R u27 Z913 27),(R u70 Z1940 70),Z3158,(R u27 Z913 27)⟩⟩,⟨⟨(R u7 Z296 7),(R u71 Z1156 71),Z2306,Z3642⟩,⟨(R Z525 u91 91),(R u90 Z1514 90),(R u121 Z2529 121),Z3961⟩,⟨(R u71 Z723 71),(R u100 Z1778 100),(R u120 Z2794 120),Z4139⟩,⟨Z979,(R u7 Z1978 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1045,(R u57 Z2076 57),Z3328⟩,⟨(R u71 (R u70 Z345 70) 71),(R u121 Z1261 121),(R u48 Z2383 48),Z3824⟩,⟨(R Z602 u5 5),(R u27 Z1552 27),Z2632,Z4003⟩,⟨(R u1 Z800 1),(R u100 Z1848 100),(R u120 Z2840 120),(R u1 Z800 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1079 u150 150),(R (R Z2166 u105 105) u122 122),Z3390⟩,⟨Z421,Z1434,Z2420,Z3912⟩,⟨(R u6 Z644 6),(R u1 Z1644 1),(R (R Z2725 u61 61) u181 181),Z4037⟩,⟨(R u90 Z873 90),Z1895,(R u120 Z2903 120),(R u90 Z873 90)⟩⟩,⟨⟨(R u70 Z272 70),(R u7 Z1126 7),(R (R Z2222 u105 105) u123 123),Z3517⟩,⟨Z478,(R Z1480 u125 125),Z2488,Z3941⟩,⟨(R u7 Z691 7),(R Z1715 u36 36),(R u50 Z2760 50),Z4117⟩,⟨Z937,(R u70 Z1951 70),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190),Z937⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1174 32),(R Z2326 u125 125),Z3661⟩,⟨(R (R Z549 u44 44) u140 140),(R u90 Z1526 90),(R u50 Z2547 50),Z3969⟩,⟨(R u71 Z730 71),Z1786,Z2818,Z4160⟩,⟨Z992,(R u71 Z1997 71),Z3247,Z992⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1056 u69 69),(R u57 Z2083 57),Z3359⟩,⟨(R u1 Z376 1),(R (R u90 Z1319 90) u122 122),(R u48 Z2387 48),Z3868⟩,⟨Z616,(R (R Z1581 u91 91) u96 96),(R Z2644 u123 123),Z4011⟩,⟨(R u65 Z824 65),Z1852,Z2846,(R u65 Z824 65)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u70 Z1093 70),Z2170,Z3417⟩,⟨(R Z442 u26 26),(R (R Z1450 u61 61) u157 157),Z2425,Z3920⟩,⟨(R u70 Z661 70),(R Z1661 u161 161),Z2733,Z4043⟩,⟨Z898,(R u6 Z1909 6),(R u120 Z2910 120),Z898⟩⟩,⟨⟨(R u70 Z276 70),(R u71 Z1139 71),(R u100 Z2264 100),Z3546⟩,⟨(R u27 Z490 27),(R u32 Z1485 32),(R u57 (R u50 Z2497 50) 57),Z3945⟩,⟨(R u7 Z701 7),Z1746,(R u50 Z2771 50),Z4123⟩,⟨Z952,(R u7 Z1965 7),Z3200,Z952⟩⟩,⟨⟨(R u71 Z311 71),(R u120 Z1202 120),Z2361,Z3690⟩,⟨(R (R (R Z553 u28 28) u44 44) u140 140),(R u32 Z1537 32),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3977⟩,⟨(R u32 Z745 32),(R u100 Z1827 100),Z2823,(R u32 Z745 32)⟩,⟨Z1004,(R u71 Z2003 71),(R (R Z3260 u123 123) u125 125),Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1032,(R (R Z2034 u36 36) u56 56),Z3317⟩,⟨(R u7 (R u6 Z316 6) 7),(R u57 (R u27 Z1232 27) 57),Z2374,Z3757⟩,⟨Z575,(R u32 Z1543 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3987⟩,⟨(R u48 (R u32 Z758 32) 48),(R u100 Z1836 100),(R u120 Z2833 120),(R u48 (R u32 Z758 32) 48)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u6 Z1067 6),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3378⟩,⟨(R u65 Z396 65),(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z2393,Z3901⟩,⟨(R Z627 u69 69),(R u32 Z1590 32),(R u100 Z2683 100),Z4021⟩,⟨(R u65 Z835 65),(R Z1876 u5 5),(R u120 Z2886 120),(R u65 Z835 65)⟩⟩,⟨⟨(R Z164 u36 36),(R u70 Z1103 70),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3441⟩,⟨(R u90 Z457 90),Z1457,(R Z2432 u112 112),Z3929⟩,⟨(R u70 Z674 70),(R u65 Z1682 65),(R Z2748 u125 125),Z4081⟩,⟨(R u27 Z907 27),(R u6 Z1924 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u27 Z907 27)⟩⟩,⟨⟨(R u7 Z285 7),(R u71 Z1152 71),(R (R (R Z2300 u46 46) u61 61) u173 173),Z3602⟩,⟨Z513,(R Z1506 u26 26),(R u57 Z2506 57),Z3958⟩,⟨(R u71 Z717 71),(R u100 Z1774 100),Z2787,Z4134⟩,⟨(R (R (R Z975 u28 28) u52 52) u148 148),(R u7 Z1974 7),(R (R Z3209 u122 122) u125 125),(R (R (R Z975 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1039,(R u57 Z2070 57),Z3321⟩,⟨(R u71 (R u70 Z342 70) 71),(R u121 (R u90 Z1251 90) 121),(R Z2379 u112 112),Z3818⟩,⟨Z580,(R u27 Z1547 27),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3995⟩,⟨Z792,(R u100 Z1841 100),(R u120 Z2837 120),Z792⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u6 Z1074 6),Z2161,Z3385⟩,⟨(R u65 Z408 65),(R u90 Z1415 90),Z2398,Z3905⟩,⟨(R u6 Z635 6),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),Z2713,Z4030⟩,⟨(R u50 Z852 50),Z1889,(R u120 Z2894 120),(R u50 Z852 50)⟩⟩,⟨⟨(R u6 Z263 6),(R u7 Z1116 7),(R (R Z2219 u105 105) u123 123),Z3488⟩,⟨Z469,(R Z1477 u125 125),(R (R (R u48 (R Z2459 u46 46) 48) u64 64) u176 176),Z3937⟩,⟨Z682,Z1698,Z2753,Z4089⟩,⟨(R u27 Z916 27),(R u70 Z1941 70),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190),(R u27 Z916 27)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1158,Z2311,Z3644⟩,⟨(R Z526 u91 91),Z1516,(R u121 Z2531 121),Z3962⟩,⟨(R u71 Z726 71),(R u100 Z1780 100),(R Z2804 u114 114),Z4153⟩,⟨Z981,(R u71 Z1988 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z981⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1048,(R u57 Z2078 57),Z3351⟩,⟨Z368,(R u90 Z1296 90),(R u48 Z2384 48),Z3825⟩,⟨Z610,(R u27 Z1553 27),(R Z2641 u123 123),Z4004⟩,⟨(R u1 Z804 1),(R u100 Z1849 100),(R u120 Z2841 120),(R u1 Z804 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u70 Z1086 70),(R (R Z2167 u105 105) u122 122),Z3412⟩,⟨Z425,Z1442,Z2421,Z3917⟩,⟨(R u6 Z647 6),(R u1 Z1647 1),(R (R Z2726 u61 61) u181 181),Z4038⟩,⟨(R u90 Z876 90),(R Z1900 u69 69),(R u120 Z2907 120),(R u90 Z876 90)⟩⟩,⟨⟨(R u70 Z273 70),(R u7 Z1127 7),(R u100 Z2251 100),Z3522⟩,⟨(R u27 Z480 27),Z1481,(R u57 (R u50 Z2490 50) 57),Z3942⟩,⟨(R u7 Z694 7),(R u100 Z1721 100),Z2761,Z4118⟩,⟨(R Z945 u91 91),Z1952,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R Z945 u91 91)⟩⟩,⟨⟨(R u71 Z308 71),(R Z1186 u56 56),(R (R Z2327 u105 105) u125 125),Z3663⟩,⟨(R (R (R Z550 u28 28) u44 44) u140 140),(R Z1531 u96 96),(R u50 Z2560 50),Z3970⟩,⟨(R u71 Z732 71),Z1789,Z2819,Z4161⟩,⟨Z998,(R u71 Z1999 71),Z3257,Z998⟩⟩⟩,⟨⟨⟨Z35,Z1057,Z2117,Z3372⟩,⟨(R u1 Z379 1),(R (R u90 Z1320 90) u122 122),(R u48 Z2388 48),Z3896⟩,⟨Z618,(R (R Z1582 u91 91) u96 96),(R Z2645 u123 123),Z4012⟩,⟨(R u65 Z828 65),Z1860,Z2847,(R u65 Z828 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u70 Z1095 70),Z2185,Z3420⟩,⟨(R Z446 u26 26),(R (R Z1451 u61 61) u157 157),Z2427,Z3921⟩,⟨(R u70 Z664 70),(R u65 Z1670 65),Z2736,Z4046⟩,⟨(R u27 Z900 27),(R u6 Z1912 6),(R u120 Z2911 120),(R u27 Z900 27)⟩⟩,⟨⟨(R u70 Z277 70),(R u71 Z1142 71),(R (R Z2272 u112 112) u124 124),Z3547⟩,⟨(R u27 Z493 27),Z1490,(R u57 Z2499 57),Z3946⟩,⟨(R u7 Z703 7),Z1760,(R Z2777 u56 56),Z4126⟩,⟨Z954,(R u7 Z1967 7),Z3204,Z954⟩⟩,⟨⟨(R u71 Z312 71),(R Z1210 u96 96),Z2362,Z3691⟩,⟨Z561,(R u32 Z1538 32),(R (R (R u50 Z2566 50) u58 58) u178 178),Z3978⟩,⟨(R u48 (R u32 Z749 32) 48),(R u100 Z1828 100),Z2824,(R u48 (R u32 Z749 32) 48)⟩,⟨Z1013,(R u71 Z2004 71),(R Z3261 u125 125),Z1013⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1034,(R u120 (R u100 Z2043 100) 120),Z3318⟩,⟨(R u7 (R u6 Z317 6) 7),(R u57 Z1234 57),(R Z2376 u112 112),Z3810⟩,⟨Z576,(R u32 Z1544 32),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3988⟩,⟨(R (R Z789 u96 96) u112 112),(R u100 Z1837 100),(R u120 Z2834 120),(R (R Z789 u96 96) u112 112)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u6 Z1069 6),(R (R (R Z2142 u46 46) u58 58) u170 170),Z3380⟩,⟨(R u65 Z399 65),(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z2394,Z3902⟩,⟨(R Z628 u69 69),(R u32 Z1601 32),(R u120 (R u100 Z2692 100) 120),Z4022⟩,⟨(R u65 Z837 65),Z1880,(R u120 Z2887 120),(R u65 Z837 65)⟩⟩,⟨⟨(R u100 Z187 100),Z1105,Z2203,Z3443⟩,⟨(R u90 Z459 90),Z1466,(R Z2433 u112 112),Z3930⟩,⟨(R u70 Z676 70),(R u65 Z1685 65),(R Z2750 u125 125),Z4084⟩,⟨(R u27 Z909 27),(R u70 Z1935 70),(R u121 Z2943 121),(R u27 Z909 27)⟩⟩,⟨⟨(R u7 Z286 7),(R u71 Z1153 71),(R (R (R Z2301 u46 46) u61 61) u173 173),Z3613⟩,⟨(R Z521 u91 91),(R u90 Z1512 90),(R u121 Z2525 121),Z3959⟩,⟨(R u71 Z720 71),(R u100 Z1775 100),Z2788,Z4135⟩,⟨(R (R (R Z976 u28 28) u52 52) u148 148),(R u7 Z1976 7),Z3211,(R (R (R Z976 u28 28) u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1041,(R u57 Z2072 57),Z3323⟩,⟨(R u71 (R u70 Z343 70) 71),(R u121 (R u90 Z1252 90) 121),(R Z2381 u112 112),Z3821⟩,⟨Z590,Z1549,Z2623,Z3996⟩,⟨(R u1 Z795 1),(R u100 Z1846 100),(R u120 Z2838 120),(R u1 Z795 1)⟩⟩,⟨⟨Z88,(R u6 Z1076 6),(R (R Z2164 u105 105) u122 122),Z3386⟩,⟨(R u65 Z411 65),(R (R (R Z1426 u91 91) u96 96) u124 124),Z2408,Z3906⟩,⟨(R u6 Z638 6),(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R (R Z2721 u61 61) u181 181),Z4031⟩,⟨(R u50 Z858 50),Z1890,(R u120 Z2896 120),(R u50 Z858 50)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u7 Z1118 7),(R (R Z2220 u105 105) u123 123),Z3491⟩,⟨Z474,(R Z1478 u125 125),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3938⟩,⟨Z686,(R u50 Z1701 50),(R u50 Z2758 50),Z4113⟩,⟨Z928,(R u70 Z1944 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z928⟩⟩,⟨⟨(R u71 Z301 71),Z1163,(R (R Z2323 u105 105) u125 125),Z3645⟩,⟨Z527,Z1517,(R u121 Z2532 121),Z3967⟩,⟨(R u71 Z727 71),Z1783,Z2806,Z4156⟩,⟨Z986,(R u71 Z1991 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z986⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1051 u69 69),(R u57 Z2080 57),Z3352⟩,⟨(R u1 Z370 1),(R (R u90 Z1317 90) u122 122),(R u48 Z2385 48),Z3854⟩,⟨Z612,Z1575,(R Z2642 u123 123),Z4005⟩,⟨(R Z814 u145 145),(R u100 Z1850 100),Z2843,(R Z814 u145 145)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u70 Z1089 70),(R (R Z2168 u105 105) u122 122),Z3413⟩,⟨Z428,Z1445,Z2422,Z3918⟩,⟨(R u6 Z650 6),(R u1 Z1649 1),Z2729,Z4039⟩,⟨(R u90 Z882 90),(R Z1901 u69 69),(R u120 Z2908 120),(R u90 Z882 90)⟩⟩,⟨⟨(R u70 Z274 70),(R u7 Z1129 7),Z2253,Z3524⟩,⟨Z481,(R u32 Z1483 32),(R u57 (R u50 Z2493 50) 57),Z3943⟩,⟨(R u7 Z695 7),(R u100 Z1730 100),Z2762,Z4121⟩,⟨Z947,Z1958,Z3198,Z947⟩⟩,⟨⟨(R u71 Z309 71),(R u120 Z1193 120),(R (R Z2328 u105 105) u125 125),Z3670⟩,⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z1534,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3975⟩,⟨Z735,Z1798,Z2820,Z4167⟩,⟨Z1000,(R u71 Z2000 71),(R (R Z3258 u123 123) u125 125),Z1000⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u6 Z1060 6),Z2126,Z3373⟩,⟨(R u1 Z382 1),(R (R u90 Z1321 90) u122 122),(R u48 Z2389 48),Z3897⟩,⟨Z619,(R (R Z1583 u91 91) u96 96),(R Z2646 u123 123),Z4013⟩,⟨(R u65 Z830 65),Z1866,Z2849,(R u65 Z830 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u70 Z1097 70),Z2188,Z3422⟩,⟨(R u90 Z450 90),(R (R Z1453 u61 61) u157 157),(R Z2429 u112 112),Z3922⟩,⟨(R u70 Z667 70),(R u65 Z1673 65),Z2738,Z4047⟩,⟨Z902,(R u6 Z1915 6),(R u57 Z2926 57),Z902⟩⟩,⟨⟨(R u70 Z278 70),(R u71 Z1144 71),Z2276,Z3550⟩,⟨Z496,Z1491,(R u57 Z2502 57),Z3951⟩,⟨(R u7 Z704 7),Z1763,(R u120 Z2781 120),Z4127⟩,⟨Z957,(R u7 Z1968 7),(R (R Z3205 u122 122) u125 125),Z957⟩⟩,⟨⟨(R u71 Z313 71),Z1216,Z2363,Z3696⟩,⟨Z566,(R u32 (R u27 Z1539 27) 32),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3980⟩,⟨(R u32 Z751 32),(R u100 Z1830 100),(R Z2829 u56 56),(R u32 Z751 32)⟩,⟨Z1022,Z2005,(R (R Z3263 u123 123) u125 125),Z1022⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
