import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (lf 141839281733636) (lf 11879702695) (lf 122610245099679) (lf 3359083)) (node (lf 10134659219) (lf 136901614280873) (lf 68727060930637) (lf 16643981317)) (node (lf 6375596055) (lf 1017924579749298371) (lf 3080313) (lf 14362673192)) (node (lf 8486285992611741450374) (lf 6375989323) (lf 3309861) (lf 8486285992611741450374))) (node (node (lf 1122437) (lf 91882494582086001678942224) (lf 23891312676) (lf 3424633)) (node (lf 87421443301523) (lf 855787295844155546) (lf 1957999) (lf 13422878792)) (node (lf 2617548835) (lf 127008023109831) (lf 1153060608667254972) (lf 138550545711156)) (node (lf 128105521225897) (lf 12396576851988690042896) (lf 3522869) (lf 128105521225897))) (node (node (lf 110512261243017) (lf 33538661720085) (lf 136904835915945) (lf 3441023)) (node (lf 155033153011739) (lf 8389107741) (lf 131407411994831) (lf 12080021521)) (node (lf 3020234789) (lf 1663051) (lf 3252619) (lf 136351925076026)) (node (lf 129205167055019) (lf 16711868617) (lf 3211591) (lf 129205167055019))) (node (node (lf 1695889) (lf 101717107957927) (lf 130307900137643) (lf 12080685108)) (node (lf 2214830101) (lf 105015911309487) (lf 132507192074449) (lf 16644186232)) (node (lf 56628540153895) (lf 7315497029) (lf 3293453) (lf 15705260138)) (node (lf 12684992683) (lf 1567320846287601692) (lf 3277149) (lf 12684992683)))) (node (node (node (lf 1204359) (lf 12819226795) (lf 2105565) (lf 3244397)) (node (lf 801725406134829203) (lf 1116994424628641944) (lf 139104396091627) (lf 1187847)) (node (lf 12819095707) (lf 630853) (lf 17249018089) (lf 131952670539816)) (node (lf 26940786663461) (lf 14027448523) (lf 3522857) (lf 26940786663461))) (node (node (lf 1105927) (lf 797232803100295312) (lf 196819964190758) (lf 3539321)) (node (lf 118209782210711) (lf 4094124085) (lf 7584210991) (lf 15435874311)) (node (lf 11208532131) (lf 8486466157489772093574) (lf 3129438) (lf 14631223350)) (node (lf 8560118009301034123400) (lf 16174948557) (lf 3473719) (lf 8560118009301034123400))) (node (node (lf 630813) (lf 1387141674136010772) (lf 132506789159081) (lf 1105925)) (node (lf 120407060603027) (lf 103916399665325) (lf 1974385) (lf 12483436602)) (node (lf 95119098552483) (lf 129206375243971) (lf 3449251) (lf 126457259802696)) (node (lf 1417261) (lf 2039961) (lf 3490121) (lf 1417261))) (node (node (lf 1433759) (lf 855785096552530086) (lf 1062978719843958954) (lf 13422362629)) (node (lf 10805813403) (lf 105015844126878) (lf 132506789224625) (lf 98966247473176)) (node (lf 88859811084653856798556166) (lf 15906480331) (lf 3244303) (lf 128658296356966)) (node (lf 15906250925) (lf 139103053766861) (lf 3318163) (lf 15906250925)))) (node (node (node (lf 1597587) (lf 16040583343) (lf 15772475619) (lf 3342703)) (node (lf 3557007381) (lf 172627352576026) (lf 139104127639725) (lf 11274616839)) (node (lf 14966841503) (lf 56630151028807) (lf 68726792364093) (lf 102266661453876)) (node (lf 1333088032240467976) (lf 16040714443) (lf 3178801) (lf 1333088032240467976))) (node (node (lf 581639) (lf 12148170915) (lf 1071984270166999206) (lf 3391869)) (node (lf 1253401) (lf 33539064504349) (lf 7449927759) (lf 16107044871)) (node (lf 12013854883) (lf 12101424440460528091144) (lf 17249050865) (lf 136351656640566)) (node (lf 10994736874783114616866) (lf 761877) (lf 3522875) (lf 10994736874783114616866))) (node (node (lf 1417373) (lf 846777897163571348) (lf 1117024664621220008) (lf 1187845)) (node (lf 120409073901723) (lf 139100906021021) (lf 1657386792662171728) (lf 1753233)) (node (lf 774711505958748292) (lf 129207314800843) (lf 3383707) (lf 138551887888456)) (node (lf 3288703013) (lf 122060556427466) (lf 3342667) (lf 3288703013))) (node (node (lf 1187857) (lf 855784546461073558) (lf 62129722712109) (lf 1785861)) (node (lf 12684861589) (lf 175925887369248) (lf 9445818464107209818288) (lf 14630977560)) (node (lf 100617059377319) (lf 15906480325) (lf 3227927) (lf 131957099724906)) (node (lf 8707709976289488486564) (lf 1826911) (lf 3391845) (lf 8707709976289488486564)))) (node (node (node (lf 73733) (lf 7583703087) (lf 15772442787) (lf 3482023)) (node (lf 810733705035423876) (lf 103916399648923) (lf 1135039063399415980) (lf 12214919222)) (node (lf 2214830105) (lf 127007486189767) (lf 141304224653501) (lf 126455917625396)) (node (lf 101716705222823) (lf 8781650092566125297862) (lf 3391797) (lf 101716705222823))) (node (node (lf 1630343) (lf 12282388627) (lf 136905372803303) (lf 3539325)) (node (lf 1261025489527685128) (lf 4094074925) (lf 132507192090831) (lf 16912449543)) (node (lf 1351717) (lf 128107132035269) (lf 3187075) (lf 14631256122)) (node (lf 129204227498147) (lf 122060220711062) (lf 3440961) (lf 129204227498147))) (node (node (lf 385055) (lf 1499191) (lf 1630363545496281130) (lf 10201636888)) (node (lf 1286173) (lf 1135011022429913260) (lf 132507192107241) (lf 15704662122)) (node (lf 1368103) (lf 6241755211) (lf 3178765) (lf 16107880560)) (node (lf 7315234853) (lf 122060489179290) (lf 3391829) (lf 7315234853))) (node (node (lf 663569) (lf 101717107875993) (lf 68726792478797) (lf 15704342533)) (node (lf 2214846487) (lf 15235326147) (lf 1851570) (lf 138548666662936)) (node (lf 127005338427555) (lf 5436465223) (lf 3326241) (lf 138554572243056)) (node (lf 3154468903) (lf 14967070879) (lf 3539301) (lf 3154468903))))) (node (node (node (node (lf 1204357) (lf 12819243183) (lf 1827025) (lf 3391851)) (node (lf 10403094675) (lf 136901614280857) (lf 8389501005) (lf 16644087928)) (node (lf 10805829787) (lf 1613893) (lf 3080313) (lf 14631108648)) (node (lf 8486322021408760414342) (lf 6375989319) (lf 3211559) (lf 8486322021408760414342))) (node (node (lf 1220741) (lf 132503030849709) (lf 195720318058532) (lf 3449251)) (node (lf 118209782161559) (lf 846779546229620890) (lf 7584211051) (lf 1753095)) (node (lf 2885984291) (lf 7896134315035445444742) (lf 139104060407996) (lf 102266795671606)) (node (lf 6789194545579406164104) (lf 12396716465226540220432) (lf 3359031) (lf 6789194545579406164104))) (node (node (lf 7379382255801213173892) (lf 169328817643556) (lf 128108608430249) (lf 3473791)) (node (lf 102815008792731) (lf 68723570810925) (lf 131407411994799) (lf 12080783412)) (node (lf 3557105701) (lf 181424653697099) (lf 3293443) (lf 138550948364346)) (node (lf 129205167022243) (lf 14430052505) (lf 3227975) (lf 129205167022243))) (node (node (lf 1302663) (lf 105015777091751) (lf 129207851638955) (lf 12214902838)) (node (lf 4093911069) (lf 105015911309471) (lf 132507192074417) (lf 16912449553)) (node (lf 30239724199971) (lf 7315628109) (lf 3326221) (lf 16107913328)) (node (lf 15906218155) (lf 14832853197) (lf 3162463) (lf 15906218155)))) (node (node (node (lf 1335431) (lf 16040452267) (lf 1810593) (lf 3309933)) (node (lf 1220629) (lf 1116994424494424216) (lf 132507057873101) (lf 1105937)) (node (lf 14966579355) (lf 109964384813188) (lf 16712016057) (lf 136350717116456)) (node (lf 26940786663433) (lf 14027448519) (lf 3162411) (lf 26940786663433))) (node (node (lf 73735) (lf 1080961229026328720) (lf 196819494158374) (lf 3187075)) (node (lf 6715326495144419672198) (lf 4094124077) (lf 7449960551) (lf 15436144742)) (node (lf 11476967587) (lf 1646665) (lf 25636487262) (lf 126456051843126)) (node (lf 8560118009301034107016) (lf 16174948553) (lf 3359035) (lf 8560118009301034107016))) (node (node (lf 9887797121271134814212) (lf 1387141674136010772) (lf 1117024664621465800) (lf 1089543)) (node (lf 120409073885339) (lf 103916399665309) (lf 62129856946257) (lf 13422362641)) (node (lf 99517145063587) (lf 129207314784459) (lf 3482023) (lf 128656283091016)) (node (lf 3020251173) (lf 136353804779672) (lf 3162443) (lf 3020251173))) (node (node (lf 1695903) (lf 855785096552530070) (lf 1071985919098699946) (lf 13422862408)) (node (lf 10537361557) (lf 105015575691422) (lf 9445818464107210014928) (lf 100065759117336)) (node (lf 96218610196643) (lf 14027432133) (lf 3260687) (lf 131956831289446)) (node (lf 12684992677) (lf 139103053766813) (lf 3342687) (lf 12684992677)))) (node (node (node (lf 1597603) (lf 8781505959783715651750) (lf 15504007363) (lf 3375473)) (node (lf 99516071190675) (lf 1414163272302936090) (lf 139104396091597) (lf 11275395112)) (node (lf 8191210140627843104918) (lf 1468216364308684806) (lf 208915598770268) (lf 109963242962996)) (node (lf 1333091880732508168) (lf 14966972615) (lf 3211569) (lf 1333091880732508168))) (node (node (lf 1122439) (lf 12148170899) (lf 1044962122311188646) (lf 3416479)) (node (lf 18143619768329) (lf 68723570860085) (lf 7449927727) (lf 16107233392)) (node (lf 15235080355) (lf 1477220814650114056) (lf 17249018097) (lf 138550679928886)) (node (lf 10994736881380318609451) (lf 565269) (lf 3277117) (lf 10994736881380318609451))) (node (node (lf 1679517) (lf 828761849185206420) (lf 1925227) (lf 1089553)) (node (lf 120409073868947) (lf 139100905971885) (lf 1657386792662171696) (lf 1786001)) (node (lf 810740302977712260) (lf 129207314768067) (lf 3178761) (lf 1786070)) (node (lf 4094042157) (lf 122060556427418) (lf 3178833) (lf 4094042157))) (node (node (lf 139273) (lf 101717107974313) (lf 8389501035) (lf 1785989)) (node (lf 14832345237) (lf 21475229728) (lf 9445818464106941382832) (lf 128653061865496)) (node (lf 127005338443943) (lf 15906611405) (lf 3490073) (lf 136355146301546)) (node (lf 1433647) (lf 192420910841886) (lf 3424613) (lf 1433647)))) (node (node (node (lf 172037) (lf 3288703017) (lf 1053968771877191842) (lf 3252619)) (node (lf 1237015) (lf 102816351084699) (lf 1080994218401956012) (lf 12482723847)) (node (lf 10625473221738958618640) (lf 127008023060679) (lf 140754468831452) (lf 128654940913716)) (node (lf 128105521160359) (lf 1712209) (lf 3424565) (lf 128105521160359))) (node (node (lf 40134926082057) (lf 12550824099) (lf 132506789404873) (lf 3359103)) (node (lf 1261025489527668744) (lf 4094074909) (lf 132507192090799) (lf 16912539772)) (node (lf 2751766563) (lf 15638012101) (lf 3195139) (lf 126456320278586)) (node (lf 129205167038635) (lf 1761481) (lf 3522881) (lf 129205167038635))) (node (node (lf 9961593105864873607174) (lf 20804198438) (lf 1630362445917274154) (lf 11274616837)) (node (lf 2214830107) (lf 1135011022429913244) (lf 141303419363565) (lf 16107044881)) (node (lf 30239321546787) (lf 5436448837) (lf 3195149) (lf 16644751480)) (node (lf 7315365933) (lf 1810525) (lf 3424597) (lf 7315365933))) (node (node (lf 1319057) (lf 136901614297257) (lf 8389533805) (lf 15704563818)) (node (lf 6375612447) (lf 13624729795) (lf 2039929) (lf 98967321215016)) (node (lf 127005875298467) (lf 6376005711) (lf 3457315) (lf 138555109113976)) (node (lf 7449468971) (lf 14967038159) (lf 3359079) (lf 7449468971))))) (node (node (node (node (lf 1335429) (lf 16040468655) (lf 2105567) (lf 3457387)) (node (lf 10403111059) (lf 136901614182553) (lf 8389500973) (lf 16912449541)) (node (lf 12819112095) (lf 5167980613) (lf 3080313) (lf 126455112319016)) (node (lf 8486322024707295297670) (lf 7449731143) (lf 3309863) (lf 8486322024707295297670))) (node (node (lf 1351813) (lf 132503030849705) (lf 1892455) (lf 3473785)) (node (lf 118208171532435) (lf 855786745484361882) (lf 7584211047) (lf 1753223)) (node (lf 2886000675) (lf 8486430125394151096454) (lf 25636487262) (lf 109963377180726)) (node (lf 8560081976655523119240) (lf 16174948559) (lf 3408183) (lf 8560081976655523119240))) (node (node (lf 237573) (lf 169328817643540) (lf 136905372803273) (lf 3539327)) (node (lf 120407194837147) (lf 68723570810909) (lf 1080995317913600174) (lf 12215001142)) (node (lf 3557138469) (lf 129206509478091) (lf 3350935) (lf 14362935368)) (node (lf 837765199746654370) (lf 2040009) (lf 3342663) (lf 837765199746654370))) (node (node (lf 1433735) (lf 105015777091735) (lf 1071986469458690250) (lf 12482723845)) (node (lf 6241394717) (lf 105015844192430) (lf 141303419347177) (lf 16912621692)) (node (lf 56628540137507) (lf 14027432139) (lf 3162383) (lf 16644784248)) (node (lf 11879686309) (lf 16980353243) (lf 3244383) (lf 11879686309)))) (node (node (node (lf 1597575) (lf 12819226791) (lf 2105553) (lf 3285391)) (node (lf 1946361877) (lf 1531963) (lf 132507057873069) (lf 1187975)) (node (lf 12819095703) (lf 112163609419908) (lf 140754200363192) (lf 138549740404776)) (node (lf 26940786647049) (lf 16040730831) (lf 3195179) (lf 26940786647049))) (node (node (lf 188423) (lf 12282405043) (lf 128108608643239) (lf 3219847)) (node (lf 7895918115861830975622) (lf 4094124061) (lf 7449960527) (lf 15704342535)) (node (lf 15235063971) (lf 44535120453641) (lf 141304224751857) (lf 128655075131446)) (node (lf 1400875) (lf 8855378520966094717072) (lf 3391803) (lf 1400875))) (node (node (lf 1286277) (lf 6936804533563976614036) (lf 1117024664621465768) (lf 1106053)) (node (lf 102815008776339) (lf 139100906021045) (lf 62129856946225) (lf 13422960712)) (node (lf 99517413499043) (lf 120410416439491) (lf 3514795) (lf 131954818023496)) (node (lf 4094009387) (lf 121510733373595) (lf 3244363) (lf 4094009387))) (node (node (lf 1695919) (lf 828762948696850582) (lf 1941613) (lf 1753093)) (node (lf 12684861595) (lf 21475328048) (lf 9445818464107210014896) (lf 109961363914776)) (node (lf 100616656707747) (lf 15906513101) (lf 3293455) (lf 136354877866086)) (node (lf 15906218149) (lf 16980353229) (lf 3514795) (lf 15906218149)))) (node (node (node (lf 873787397950718084) (lf 1450033) (lf 15504007331) (lf 3408241)) (node (lf 99516339626131) (lf 1414163272302936090) (lf 139104396091565) (lf 12080021511)) (node (lf 1318945) (lf 1468229558850871302) (lf 208915598770236) (lf 14362771508)) (node (lf 1333091880732491784) (lf 16040714439) (lf 3309873) (lf 1333091880732491784))) (node (node (lf 1237127) (lf 12550856883) (lf 1071984270166769830) (lf 3441021)) (node (lf 1261025489527685140) (lf 68723570860077) (lf 110620845065368920025317422) (lf 16643981319)) (node (lf 15235113123) (lf 1477224663142154248) (lf 141304157634800) (lf 109963645616186)) (node (lf 102816082665643) (lf 6241689621) (lf 3350935) (lf 102816082665643))) (node (node (lf 1679533) (lf 846776247694688404) (lf 61030211084331) (lf 1187973)) (node (lf 837756402579759250) (lf 139100905971869) (lf 1657386792661942320) (lf 15435874321)) (node (lf 810742502000967812) (lf 1053955576194228418) (lf 3211529) (lf 15436791910)) (node (lf 7315267629) (lf 999920078253801626) (lf 3211601) (lf 7315267629))) (node (node (lf 270353) (lf 101717107974297) (lf 7315742797) (lf 15435874309)) (node (lf 14832607389) (lf 175925887369248) (lf 9445818463007429755056) (lf 131951596797976)) (node (lf 127005875314855) (lf 8707854109071898132676) (lf 3195163) (lf 138554169589866)) (node (lf 3288719399) (lf 14967070935) (lf 3457381) (lf 3288719399)))) (node (node (node (lf 303109) (lf 7583703085) (lf 23891640388) (lf 3375481)) (node (lf 30238650343447) (lf 855787295844221098) (lf 1135037413930401964) (lf 12483354682)) (node (lf 725166411895472272) (lf 127007486173379) (lf 140754468831420) (lf 131953475846196)) (node (lf 128104984289445) (lf 62127843434569) (lf 3473717) (lf 128104984289445))) (node (node (lf 79790579942186610048679940) (lf 12550824083) (lf 132506789404841) (lf 3383707)) (node (lf 6789122479188201341064) (lf 8389107765) (lf 132507192058063) (lf 10201735192)) (node (lf 3557072931) (lf 15638077641) (lf 3219847) (lf 128655343566906)) (node (lf 102816082649251) (lf 2040023) (lf 3547567) (lf 102816082649251))) (node (node (lf 1302673) (lf 20804198422) (lf 131407546245323) (lf 11275378728)) (node (lf 1946378261) (lf 1135011022429847708) (lf 132507192107217) (lf 16107315312)) (node (lf 56627600613411) (lf 7315529805) (lf 3244301) (lf 16913186940)) (node (lf 11879686315) (lf 8389369933) (lf 3473749) (lf 11879686315))) (node (node (lf 1450129) (lf 136901614297241) (lf 7584194637) (lf 16107044869)) (node (lf 2080595991) (lf 15235342531) (lf 3080313) (lf 102265856147496)) (node (lf 127005875364007) (lf 7449747535) (lf 3178789) (lf 127005875364007)) (node (lf 7449468967) (lf 14967038111) (lf 3424615) (lf 7449468967))))) (node (node (node (node (lf 1597573) (lf 11745452199) (lf 1810641) (lf 3178861)) (node (lf 12013756563) (lf 833265998702641304) (lf 110016824881924623630434348) (lf 16912523388)) (node (lf 10671579287) (lf 598085) (lf 3080313) (lf 128654135607336)) (node (lf 1384489) (lf 7449862223) (lf 3457321) (lf 1384489))) (node (node (lf 1613957) (lf 132503030833321) (lf 196819964190790) (lf 3506553)) (node (lf 118209782145171) (lf 1548349) (lf 7584211023) (lf 1785991)) (node (lf 1306066984232058915) (lf 8486466154191170060422) (lf 3129454) (lf 14362787894)) (node (lf 8560118005452542083208) (lf 14027432137) (lf 3424567) (lf 8560118005452542083208))) (node (node (lf 368669) (lf 169328347742228) (lf 136905372803241) (lf 57349)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 1076488969238724782) (lf 12482723857)) (node (lf 88253503491431971867082756) (lf 120410282221763) (lf 3416479) (lf 14631370824)) (node (lf 1053937981860438178) (lf 1646745) (lf 3457353) (lf 1053937981860438178))) (node (node (lf 1695879) (lf 105015642742935) (lf 1071986469458690218) (lf 12483338298)) (node (lf 6241624093) (lf 105015844192414) (lf 132507057856721) (lf 92369177608216)) (node (lf 56628540203047) (lf 14832738507) (lf 3211535) (lf 16913219708)) (node (lf 12685025453) (lf 14832853149) (lf 3277151) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 16040452263) (lf 1153043565163184288) (lf 3309935)) (node (lf 3556974613) (lf 172627352576042) (lf 139104127639757) (lf 10201653272)) (node (lf 14966579351) (lf 1630279) (lf 2072701) (lf 100067638165556)) (node (lf 1333091880732508196) (lf 13893198023) (lf 3309867) (lf 1333091880732508196))) (node (node (lf 319495) (lf 12550840499) (lf 1071984270166999238) (lf 3375485)) (node (lf 7896026202252887867526) (lf 8389107771) (lf 7449960495) (lf 15704580202)) (node (lf 11476983971) (lf 44535120437257) (lf 17249050873) (lf 131953610063926)) (node (lf 10994520702001000833058) (lf 761925) (lf 3440955) (lf 10994520702001000833058))) (node (node (lf 1417349) (lf 846777897163571364) (lf 1117020816129196200) (lf 139269)) (node (lf 120407194820755) (lf 139100906021037) (lf 62129722499121) (lf 1753105)) (node (lf 99517413531813) (lf 129206509461699) (lf 3547567) (lf 136352864600136)) (node (lf 7315234859) (lf 122610245001371) (lf 3293515) (lf 7315234859))) (node (node (lf 927837191354318982) (lf 855785096552431766) (lf 7584194667) (lf 1753221)) (node (lf 12684894365) (lf 21475328032) (lf 8892402629997261095088) (lf 14362542104)) (node (lf 127004935774371) (lf 14832738501) (lf 3326223) (lf 138553901154406)) (node (lf 15906349229) (lf 16980353181) (lf 3375461) (lf 15906349229)))) (node (node (node (lf 1089541) (lf 3288719401) (lf 15772442819) (lf 3457393)) (node (lf 702645114753925252) (lf 172627285327898) (lf 1135039063399416012) (lf 12080701492)) (node (lf 2214846489) (lf 127007083520195) (lf 208915598639164) (lf 14631206964)) (node (lf 128104447402149) (lf 16040845519) (lf 3375413) (lf 128104447402149))) (node (node (lf 1368199) (lf 12282388643) (lf 1071983720075411622) (lf 3473789)) (node (lf 1261021641035644936) (lf 68723570860061) (lf 132507192090855) (lf 16644104312)) (node (lf 8338730055520019054755) (lf 1477224663142137864) (lf 3162371) (lf 14362820666)) (node (lf 129204361732267) (lf 186923151294484) (lf 3408193) (lf 129204361732267))) (node (node (lf 918828892453732484) (lf 846777897163456660) (lf 1630363545496281162) (lf 10200743941)) (node (lf 981871590655615122) (lf 851282596235411612) (lf 1657386792527724592) (lf 15704342545)) (node (lf 810742502202318980) (lf 5167996997) (lf 3227913) (lf 15705227370)) (node (lf 4094009381) (lf 120960977551514) (lf 3342673) (lf 4094009381))) (node (node (lf 401425) (lf 136901614297269) (lf 7315742765) (lf 15436128358)) (node (lf 1302559) (lf 13624713411) (lf 1859763) (lf 136349643374616)) (node (lf 100617059360931) (lf 5436465227) (lf 3277083) (lf 136355548954736)) (node (lf 7449485359) (lf 14967070927) (lf 3506533) (lf 7449485359)))) (node (node (node (lf 565253) (lf 7583703081) (lf 23891640356) (lf 3408249)) (node (lf 1252030385236402182) (lf 855787295844221082) (lf 1135039063399170220) (lf 13422362631)) (node (lf 1335331) (lf 127008023044291) (lf 140754468700348) (lf 136351522422836)) (node (lf 128105521160357) (lf 62127843418185) (lf 3506485) (lf 128105521160357))) (node (node (lf 79791760533807327459983364) (lf 1482805) (lf 136904835915977) (lf 3408255)) (node (lf 1269787) (lf 8389107757) (lf 132507192058031) (lf 11274616849)) (node (lf 29140078370853) (lf 8560226109437932765320) (lf 3227907) (lf 131953878499386)) (node (lf 129204361715875) (lf 1761433) (lf 3162439) (lf 129204361715875))) (node (node (lf 1433745) (lf 170427993604118) (lf 130307900334283) (lf 12080021509)) (node (lf 4093878299) (lf 1135011022027194524) (lf 141303419363561) (lf 16643981329)) (node (lf 56628003282983) (lf 6241755205) (lf 3260685) (lf 15436824678)) (node (lf 11611234469) (lf 8389369885) (lf 3490133) (lf 11611234469))) (node (node (lf 1712273) (lf 101716973658265) (lf 7584194605) (lf 16107217008)) (node (lf 6375596059) (lf 15235375299) (lf 3080313) (lf 109962437656616)) (node (lf 6715398561535624495238) (lf 5302214727) (lf 3227941) (lf 6715398561535624495238)) (node (lf 11879702699) (lf 122610245099727) (lf 3457383) (lf 11879702699))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18d23bec1750865 0x1e06289877f8a92 0xc023c1c56700b5 0xaf428a4785869a) (w 0x1df23c4c47b0f0f 0x123c02b477d89ee 0x187427e448f8922 0x168a3c6c5510f17)) (q (w 0x96c30e878f8c7a 0x18ac2ac47918a06 0x43c9c04b0a6e 0x11a23cbc0910f2b) (w 0x23ccc41706a6 0x14f42ad45378a6e 0x156e2b3853d8096 0x15a3cdc20d026d))) (q (q (w 0x119c23581ef06d2 0x1e7e168848e8f3b 0x1e4a3d0c3e900ad 0x13e23c9c001028a) (w 0x152c2fa47a38822 0x1e9e06983d28f4b 0x187a2ffc6190bfd 0x1eae2f887a98c66)) (q (w 0xf4a3d6c1b50541 0xda428d47af8532 0x1ece1b483d68f63 0x1ed61b481e300ad) (w 0x18023dbc21100dd 0x1e1c22b862f0c7a 0x11cc22b460188e6 0x1eee25b846a8f73)))) (q (q (q (w 0x1eda22cc46f08b1 0xd9c3d847b7872a 0x1ef618384208f63 0x90a3dfc63d0bf5) (w 0x9dc13647c18566 0x1ea42cc47c3845a 0x149a3e2c5030f53 0x1f262a887c78c76)) (q (w 0x1f3628387cb8c3a 0x1f3e2a8863b0a51 0x170a3e8c5070c3a 0xc6c21945c38c36) (w 0x1f5631186408fa7 0x16aa2e4c54d0b91 0x186431245ab8aa2 0xc4421347d78b8e))) (q (q (w 0x1eae3d585028623 0x18f431d47d98842 0x1f323eec61d0fb7 0x1e942ce47df894a) (w 0x1f8e31985d88fc3 0x17723f2c5ed0b3d 0x177a2eec5f50c32 0x9cc13647e78a9a)) (q (w 0x166412347e9845a 0x140c30f87eb8c66 0x1fbe3ee85008fdb 0x151c3f8c61f0a01) (w 0x16862a785a08fe7 0x19a23fac4b300b5 0xe1c3fa47f78666 0x154431d85290a4e))))) (q (q (q (q (w 0x193c32385010c3a 0x1fe631986308feb 0x141c28b87fb8c3e 0x154431d85248ffb) (w 0x152c2c347ff8b2e 0x200615785168b0f 0x18ec2a8861309a5 0x15d631685749007)) (q (w 0x159e02d80c10ace 0x149a402c22f053d 0x16e2403c529070e 0x1882404c6210c46) (w 0x129429345498a92 0x1f563ea85269017 0x189c2f6c5ed0ae5 0x203e24a8056901b))) (q (q (w 0x16622f8c6330be1 0xdf429245998c66 0x204e106806e9023 0x10ba40ac1750fd1) (w 0x5d421848178636 0x206e25284289033 0x166a40ec4a5084d 0x124c407481f8efe)) (q (w 0x7c00e8420901f 0x15442f784209043 0x1f6c2f748238c76 0x209e2588524904b) (w 0x10aa2c4c54f0b11 0x20a63c585510bf6 0x144a415c0d30549 0xef4336482d88f6)))) (q (q (q (w 0x20c627b8466905f 0x151602d85450add 0xe1c1f981fd0bd6 0x191c293852904b6) (w 0xc6c3fb456f8c9e 0x193e00f8019061e 0x154431d85a30add 0xcc22b7c5010c3a)) (q (w 0xee4207830f0736 0x168e31585e28663 0x20bc340809d0add 0xdee1bd88108adf) (w 0x19d4202864f0771 0x15c42a085690fea 0x15cc05d80f9013e 0x189c2a5854d0b8e))) (q (q (w 0x6432385010c4a 0x15bc336809b0036 0xcc22a0c82f0d02 0xeec338866907ea) (w 0x2ec08a83b707b6 0x15342ec85c70ae6 0x189431385470a96 0x6c00c85010c3e)) (q (w 0x1a04336809b003e 0x1fb2198c541105e 0x14522a0c01d0036 0x15a6157854d88f6) (w 0x17d4293854b0c85 0x15be10f82ec8a97 0x144c2b9c7db0c5d 0x178e208842e8bb3)))))) (q (q (q (q (q (w 0x19e22fac2830a19 0x18642e3464788e6 0xc6618c842e8b8f 0x1b42327c3eb0f41) (w 0x12fc2794669877a 0xf141de87448f43 0x15c1f7849c8fdb 0x5e421847f586e6)) (q (w 0x5d40d44179897e 0xb6c02882d88fef 0xb6e31585ca85b3 0x12d42b685e90c1d) (w 0x1fcc31845cb80b6 0x17ca3f9c5130c1f 0xc1c20e87818f02 0x20be04782449023))) (q (q (w 0x144a419c2bd0a2d 0x14e429b483588e6 0x151c31887868a6f 0x151e0fd81ae8a73) (w 0x12a41bc3070839 0xaa412145598ab2 0x17ee3c685fa9073 0x18ec3c6c4ab0a4d)) (q (w 0x20f630e883b8aa2 0x151c22d483f89fa 0x75c0e882ec8a8f 0x156e2ad805a9083) (w 0xbba29dc62d0a75 0x11bc20e48438576 0x96c3ea85a6908b 0x21262398514908f)))) (q (q (q (w 0x11d4425c3090839 0x21360b0842a88eb 0x11b4427c5310a35 0x214e1f883d090a3) (w 0x17ca42ac3050839 0x624269477f8efe 0x21661de86e090af 0x1dfe20e877f1091)) (q (w 0x107a42dc4ab084d 0x154631d85510bde 0x107a2a7c54f0b75 0xd541ec45bb8f56) (w 0x217e1f2851e90bb 0x1432430c17b086d 0x1eac3de48638502 0x219e13d826c90cb))) (q (q (w 0x134a434c4a30a49 0xa9c28b486b843e 0x3c008841a90db 0x21c6154829090df) (w 0x1f42439c1650851 0x1f843de487587e2 0x17f243bc1430486 0x21ee32088798c46)) (q (w 0x91a2d3c6230b4d 0x11b420e487d811e 0x220643784f890ff 0x18ba441c1430485) (w 0x183c41648858f9e 0x221e2b98524905b 0x184a444c5730a2d 0x1344309c63b0c7a))))) (q (q (q (q (w 0x222e30788328c77 0x217600880d310b9 0x14a2446c4a109e1 0x11bc20f488f8c82) (w 0x177c3f282449123 0x185e30c86168bbf 0x10c23f2c4a10a4d 0xf94369489382de)) (q (w 0x225e18383b6912b 0xf6c44a882d0dc9 0x226e23d88369133 0x134244ec08701a9) (w 0xa9c3fe489f88f6 0x11b43f284f09143 0x188c31886410a26 0x1f430f86210c66))) (q (q (w 0xf6c20484ff00fe 0x225437288990dba 0x226610f82f28c43 0x1b82231c46307b1) (w 0x17ca310c6210cd2 0x128c3e345f38c46 0x8d427c463d8c7a 0x176e31185da8f8f)) (q (w 0x135a451c3db1001 0x18ac2b248a5843e 0x229e08683b88acb 0x218a409c0371025) (w 0xabc39e48a9888e 0x93c07880969157 0x15416b40f184a6 0xfbc02b48ad80a6)))) (q (q (q (w 0x1f542fe48af87da 0x18ee31d85268bfb 0xb96173806905c9 0x7bc07687b100ad) (w 0x14424d42e787a2 0x5ec13847d580a6 0x22ce0ba82689163 0x12622dfc62b0b7d)) (q (w 0x1e7224bc49700aa 0x1266152829d01da 0x134c28a87f90c29 0x18cc31885148f3b) (w 0x22de2b98514916b 0x22e6098812f0539 0x178a45dc1c10539 0x20c414e48bd8636))) (q (q (w 0x14ee29d80009063 0x22fe276836d09e5 0x153631986310a99 0x158602585e90ac1) (w 0x96a318c411086d 0x78c0e348c183fa 0x15962b2805a9187 0x2316245848d00ad)) (q (w 0x187a463c10b053d 0x18cc30148b5916a 0x166e311859a8c07 0x1812311c8b50a01) (w 0xe3427a46058c32 0x184c293438d89da 0x54e01281528c27 0x5520a8c02502a1))))))) (q (q (q (q (q (q (w 0x9c1864155804a 0x60601b8180861b 0x60a0c2c0370309 0x940ab4183806e) (w 0x8ae03e822a82af 0x5fa04cc0230131 0xd4057417f806e 0x2b601a80ac815f)) (q (w 0x1eda055c0350155 0xcc02147b78072 0x10e03d811c8067 0x25a03ec07d0451) (w 0x1fc1d640978046 0x8a6013830a823b 0xca2185c0390649 0xe419343258072))) (q (q (w 0xc8e01c8322864f 0xf2194c0790745 0x6401f403d8032 0xe8603c83a0807f) (w 0xc4a18ac0310629 0xbc0b443138062 0xb6016809e82d3 0x46a04fc01d028d)) (q (w 0x1dc110411b80ea 0x88620887ba828f 0x22c20bcc41502f1 0x21c44043a3846e) (w 0x14fe29f8000875b 0x12a000c5430001 0x157402545438abe 0x12e2b1804a8abb)))) (q (q (q (w 0x16a2afc56b00b5 0x15ec093405b8ada 0x16f42d841278c32 0x15ae31985ac8ac7) (w 0x16322b6c62b0b15 0x186c2ab457b8c5a 0x15c630d85708aaf 0x14fa2bfc61b0afd)) (q (w 0x18342a1453f8c36 0x157e306855e8a87 0x22c5c5e90b9d 0x17a402d40018bd2) (w 0x15e62da857880b7 0x52025c5b50095 0x19c00a4035806a 0x1636324801480cf))) (q (q (w 0x52014c0290029 0xe400a4037806e 0x18e03180148073 0x52032c0650029) (w 0x1a3400a45ad8d16 0x16d635380148b63 0x522dec69d0029 0x1aac00a45cf8d26)) (q (w 0x183634780148bd3 0x5230cc6970029 0x1abc00a461b8d42 0x18b635b80148c57) (w 0x52319c6bb0029 0x1a9400a46498d32 0x5635980148d17 0x1ba004c00900dd))))) (q (q (q (q (w 0x34037400b8016 0x1be326806e801b 0xfa01ec02b0079 0x1cc01e403f8056) (w 0xfe039803e807b 0x1632019c0210065 0x192c014458d802e 0x16b632985ac8053)) (q (w 0x1ba2d8c6550b61 0x19cc2da406f8caa 0x16f633385bc8b6b 0x17a22e7c65d0b9d) (w 0x196430645e98cee 0x186633086188c1b 0x18aa30dc66b0c35 0x1a0c316462b8cf6))) (q (q (w 0x18ce34386328c5b 0x1a2a324c6630c91 0x19fc00a464d8cde 0x19560a0841e802b) (w 0x19ce23281e308d5 0x542341c3530601 0x1a1e129825103d6 0x127a345c1430f81)) (q (w 0x10da346c4650ce6 0x95a347c039006e 0x352349c0250046 0x207c28a469780a6) (w 0x1a760ee84668d33 0x93a350c0a704d5 0x1a9611884f9025a 0x2b2353c413085d)))) (q (q (q (w 0x8c427c410f821e 0x8c12946ab8832 0x11cc3b846af804a 0x11cc20e46b388f6) (w 0x1aee21d842e8d6f 0x1eee0e188c508cd 0x12623e0c4730e59 0xabc176481f8386)) (q (w 0x220e15488829103 0x16d2458c63f0a51 0x1b4c00680090016 0x22d621c850c8da7) (w 0x135216dc2db0ab1 0x4fc12148c9843e 0x1c2c2b78776827f 0x1b9e04786e69197))) (q (q (w 0x1082466c7e1048d 0x158c32243b38766 0x23462518526919f 0x149a469c4b7085d) (w 0x123c28e48d5895e 0x146c17383d291af 0x7ec2b342e78a3e 0x236e0a1842291b3)) (q (w 0x1f160a187c50485 0xda46ec03b066d 0x91246fc00d0012 0xac615888e18122) (w 0x238e20c81b908cd 0xa42472c3070845 0x14841e982a7017e 0x14dc184855891cf)))))) (q (q (q (q (q (w 0x187c3f183b711d3 0x7f40c748eb8a02 0x2fc1e948ed83ee 0x5ec19088de91df) (w 0x57401f819082f7 0x15642ae85370aae 0x4bc0e2403f8122 0xe1c06d85668323)) (q (w 0x14a417780ff03f6 0x16dc148828f0a4e 0x165c2cc85ab0fb6 0x10ec40b40db8552) (w 0x159e18383328aaf 0x1c722cbc08d0175 0x1c6240bc71b0946 0x1e0a478c71d094a))) (q (q (w 0xcc405b48f38a76 0x1db200cc01b0032 0x2c316401b8956 0x23d600585ce8663) (w 0x186207ec0fd0181 0x1b0c004800d0016 0x23de0b087908d87 0xad447cc4850a29)) (q (w 0x1956242865491f7 0xa3a47ec0fd0521 0x73e15a8515039e 0x6c215ac1ad08cd) (w 0x14f22bdc7830af6 0x3fc46c48ff86c6 0x10da46cc291051e 0x42c1eb490182fa)))) (q (q (q (w 0x241620c84f89207 0x15ba481c90307a1 0xc5419a49078552 0x166c12249098076) (w 0x24360ae84289217 0x64a487c16104b5 0x107a488c1f703fa 0x215e40d847b10ae)) (q (w 0x16dc27f82a91195 0x220c2d085990c52 0x157c2f383f29197 0xc2423e88da8bcf) (w 0x244e02585d691b7 0xc1c42249158742 0x24662548526922f 0x246e03c807709a9))) (q (q (w 0x4f40a280ff0af5 0x15ac41c828f0522 0xaa427f861f0b32 0x246429388070946) (w 0x1c2c38487ef0a52 0x15ee46586bf0d22 0xc8a41cc1431121 0x159a448c2fb071e)) (q (w 0xef43ac48cb8076 0x16642db8906923b 0x241e2bd891d1106 0x15ec48383bd0e01) (w 0x158e2b186388af7 0x190414784550a4d 0x7ec3c149078b5e 0x1f24317491f81fe))))) (q (q (q (q (w 0x48c0e581b08f93 0x14043d482448397 0xcdc36547a9811e 0x10c2039c07900e6) (w 0x3401a4079896e 0x9ec0d346cb8016 0x1054315492182ea 0x41c05549238826)) (q (w 0x16043c3809e8157 0x4841af80e70ac2 0x144c28a891b03ae 0x1074410881b10ae) (w 0x21e43fc8617083e 0x190431f86430be6 0x129429384a508f6 0x23e616188f890af))) (q (q (w 0x1e4a469c41111a5 0x17cc20f4793827a 0x21ac2f88614924b 0x24a6251841d124f) (w 0x78614f81e10549 0x18d4495c5f30839 0xb4c16a8056925b 0x14c028849c925f)) (q (w 0x24ce0a2841e9263 0x24d6330822f0b79 0x145249bc47b0029 0x1a6412249398c6a) (w 0x1426284840e8d33 0xeda49dc3bd0cdd 0x50c3de45df8bbe 0x6ac100822a927b)))) (q (q (q (w 0x13c0108025034e 0x22042a685b6927f 0x22322a6c2af043e 0x10a423682150736) (w 0x17fc20e8193066e 0x16a42f885870b8e 0x64e0b0825b0b4a 0x10bc21984bf02fd)) (q (w 0x14dc2be809e8b53 0x24ec3e8862c8afb 0x223600380050006 0x3fc0fd812511e5) (w 0xa3c293880704b6 0x15ac3ed878f0522 0x5c280861f0c3a 0x24ec31686530c96))) (q (q (w 0x223400380050006 0x1a4c3338663054e 0x2f2349c22f045a 0xbbc04d80bd822a) (w 0x18a43c7854f04ba 0x8c01085010c3a 0x14001893b0c5a 0x201c46c4115800e)) (q (w 0x236615885270a52 0x18742cc856b0fb6 0x194c32585010c3e 0x14001893b0c5a) (w 0x8d433388f3800e 0x1ea432c81150c92 0x14001893b0c5a 0x1c3498619000e)))))))) (q (q (q (q (q (q (q (w 0x16ea08ac0050006 0x155c33b49418286 0x1e3430d864d0942 0x17c43ed88370a4e) (w 0xc27b861f0c3a 0x19da4a1c007000a 0x250c27f49458636 0x147423684890cf6)) (q (w 0x45415382bd0c66 0x24ec31686930c32 0x45600380050006 0x24ec33dc4fd0c59) (w 0x1a4e00380050006 0x1f2a2abc4b70aad 0x24ec31684ff0942 0x250e00380050006))) (q (q (w 0x564130825b0cc5 0x251e40385e684c3 0x194c32589498a52 0x85417980f91297) (w 0x5840b3865d034a 0x84012825d04b6 0x17a4314854f0fb6 0x18743c782610862)) (q (w 0x250c27b81150d26 0x9860038003000a 0x186433382a911b1 0x984324822d046a) (w 0x15ac2cc86530c96 0x1a4c30e87db0c3e 0x98600380050006 0x19743d482790cb1)))) (q (q (q (w 0x186433382a91106 0x24ec316822d046a 0x236600380050006 0x10f42f481650a75) (w 0x1c00280170006 0x56c29d41658c96 0x5c00181650b9e 0x96c3258007000a)) (q (w 0x40446087830f1e 0x9742948527100e 0x192c13088d90cc6 0x1f6c30f85990ca6) (w 0x454349861d0f1e 0x56e0e08466822b 0x247a0b2c8c10a4d 0xbbc07283dd0a7a))) (q (q (w 0x73c4038291051e 0x5c15785271002 0x156a130c6530c96 0x201c07c81fd03b2) (w 0xbbc07283dd0a4e 0x1e1c12e825b0486 0x186433182bd1066 0x9842de822f046a)) (q (w 0xc329864b002e 0x16643fc8007000a 0x1e3c3ed861f0ad6 0x1a4c314854f0c3a) (w 0xaa447940f9911a 0x3e4298863284c3 0x1c0028003022a 0x19341df865881f3))))) (q (q (q (q (w 0x22361df864c822b 0x134a46cc2af0a29 0x24d2479c2191182 0x1400182ab0572) (w 0x5410e82ed000e 0x1a4c314854f01f2 0x247e00380050006 0x24d615682bb1269)) (q (w 0x14001809d0229 0xcbc1db4943800e 0x23417780bb01ce 0xe743c1853d0232) (w 0xeec306866b073e 0x192c00b864d077e 0x1f8c07c80150ca6 0x153c31385ed0c3e))) (q (q (w 0x9744a1891f0c52 0xc349861d0f1e 0x1e5205dc007000a 0xbcc176835d01c6) (w 0x2ec10c88f302c6 0x54329864b002e 0x153c312861701f2 0x18743c7825b0c52)) (q (w 0x14001891f0d26 0x230426a40bb800e 0x129c00a41638432 0x1c002800301f2) (w 0x8643e586928433 0x192c00b85590aca 0x9744a1891f0ca6 0x18743c780bb02c6)))) (q (q (q (w 0x5434986250c2e 0x1c002800301f2 0x3e423e80148177 0x212c00380050006) (w 0x3e6349861f0be2 0x38e17980e305d9 0x1c00280031269 0xbbc08c811482c7)) (q (w 0x153c07c80bb02c6 0x1400186930c52 0xec33540bb800e 0x8b4130861881f3) (w 0x199c0028003000e 0x1405d8649046a 0x144a05dc003000e 0x150c2d9411587ba))) (q (q (w 0x86604e825c82c7 0x14a2130c35f0a25 0x10da197c25d0202 0x128c22c439d82fe) (w 0x166c31a8832873f 0xaf43d444d5848a 0x1a4e1dd861a8b67 0x187c3f1864d112e)) (q (w 0x24ec316808f0a06 0x1f2e0018005000e 0x1e3c47982191295 0x189430e86170fb6) (w 0x14c4236801509fe 0x1ea4153851f0a46 0x24ec31687cb07b6 0xc00380050cc6)))))) (q (q (q (q (q (w 0xc3c2b3866a8f97 0x212e1fa83b90776 0x18b43e585b30c65 0xc00380051276) (w 0x140440482ee8f97 0xaee15d88e09013 0x624470c2bd05d9 0x169c2a7824304b6)) (q (w 0xaf432086450b36 0x247e10882ea91e7 0xc00380051119 0x109a3e5c7cb0cb2) (w 0xae409f43838706 0x109e1538254827f 0x8c01282cd04a9 0x133c19b488d8176))) (q (q (w 0xeec3358307106e 0x9fc30680b30c9a 0xbb4177821f0cba 0x171c3c7854f04ba) (w 0x189430e86290be2 0x95428382a70c3e 0x2ec011802504a6 0x18b433187cb0cc2)) (q (w 0x1c00280031276 0x8c0128426899f 0x1f2c49ac6610176 0x96c090853e9287) (w 0xedc07083b30aba 0x194c3258017060e 0x1e3c30f87e30be2 0x153c4a182ef0c3a)))) (q (q (q (w 0x18b433185010c52 0x1c00280031276 0x253e3c7825a929b 0xc49d87910c59) (w 0x1e463318007000a 0x9fc30680b304b9 0xcdc0c5865d04a6 0x1e444a6830506ba)) (q (w 0x198405d8023004a 0x1e3c31285c70f96 0xbb40ea82ef0c3a 0x1404314854f1286) (w 0x14001893b0c5a 0xca2059c663000e 0xcdc182c33306f2 0x51c0c583070f97))) (q (q (w 0x18942e384cf03ea 0x39429e85d50b26 0x250c17681d505de 0x18b428086290a9e) (w 0x1c00280031276 0x194c0598363002e 0x140430e878f04b6 0xc49d862d0cc6)) (q (w 0x2392059c007000a 0x14f42c981470312 0x194c00b894d01ca 0xbbc30f85f1099e) (w 0xbb4059879103ea 0x1404314854f1286 0x14001893b0c5a 0x74420f4189800e))))) (q (q (q (q (w 0x153c176861f0be2 0x250c05985010c52 0x14001893b0c5a 0x21540c441f5800e) (w 0x187c2f880b303ea 0xc49d862d0a02 0x1932059c007000a 0xeec33741898776)) (q (w 0x1400180b30c36 0x1fe42db40b3800e 0x87c15e879c83eb 0x198e1068180899f) (w 0x14a2115c2030455 0xe5c232479181f6 0x94c330494387a2 0x22cc11581a2929b))) (q (q (w 0xc84337495182ea 0x2f41784953886e 0x2cc011802104ce 0xbc62208920817b) (w 0x1aba490c5330a19 0x12e423246af8176 0x28c337495586a2 0x255e05980bb04d6)) (q (w 0x13c010802512a1 0x206a4a8c0b30176 0x8ac0d1895982b2 0x17fc0278021004a) (w 0x13244a885e90c4a 0x256e0038003000a 0x17a44ad895904d1 0x17fc05980bb12a2)))) (q (q (q (w 0x24ec31685070c4a 0x132400380050006 0x1bc260895292a3 0x104413482e305c2) (w 0x63c31585bd02b2 0x50c10f88391106 0x13244a885cf089a 0x16642f880b30176)) (q (w 0x141c31285870c3e 0x14001893b0c5a 0x23c01f406f800e 0x192c00b8247027e) (w 0x108418481430ca6 0x24f430d843b0bd2 0x1c00280030286 0xd8c15d8558807f))) (q (q (w 0x192c00b83b70a6e 0x4fe2cc87e30ca6 0x194c32580170f29 0x14dc2a9803c831f) (w 0x2440c7835d066e 0x76409e813f011e 0x19ac183841d0f7a 0x19fc01f865d0892)) (q (w 0x17c4325801700de 0x171c2c3861f0b32 0x24ec31685070c4a 0x253400380050006) (w 0xfe05d8023004a 0xb7a037c37b0651 0x94027804d04a6 0x146a026c0bb0046))))))) (q (q (q (q (q (q (w 0x1400185b507ca 0x20a2027c531000e 0xcfc0ac85e9061e 0x19741d581a702ea) (w 0x11b441b89410c36 0x9c0108025009e 0x187c2f8803f0166 0x186449d862d0a02)) (q (w 0x140018007111a 0x6ac10a82ec809f 0x136027804c831f 0x90432c80bd12ad) (w 0x4f40a2813f011e 0x6ac10a88370f7a 0x153c49e865d034e 0x141c30f86290be2))) (q (q (w 0x18b40108025060e 0x1c00280031276 0x1934349804f807e 0x94026824d0c32) (w 0x8c00380050006 0x153c0c7404d8176 0x14043e286290cba 0x24ec3168021004a)) (q (w 0x1abc30c82a9007e 0x199c0028003000e 0x178c33b404d809a 0x11bc25084a50c56) (w 0xcfc1cd84d71192 0x8400380050006 0x1932010c21f004e 0x84187881d128a)))) (q (q (q (w 0x141c31286170bfe 0x13400a893f0b9e 0xc49d862d007e 0x2532010c007000a) (w 0x94010866b009e 0x13ba010c0bb0046 0x215c00a4027842a 0x1c00285b4807f)) (q (w 0xaa449a404d8006 0x194c32580da809f 0x252a05ec6671106 0x149c17784b3022e) (w 0x18a43ed854f009e 0x18b430684fd0c3a 0x2f4330827704ea 0xc2e780210cce))) (q (q (w 0x2f60598007000a 0x244a06dc3bd0515 0x2dc241806f011a 0xec41b88dd03b2) (w 0xeec33583070f7a 0x173c32980170136 0x223431988570c1a 0x171c30f85f1017a)) (q (w 0x17b430e87db0c4a 0x9dc31684fd0c4e 0x8405983bf01b6 0x2f600380050006) (w 0x2f442583bb01f1 0x18942e3860d0b9e 0x36c13b862d09fa 0x84059804d077e))))) (q (q (q (q (w 0x19bc00380050006 0x2f6404862c809b 0x36e15c81450495 0x3e62a185e107c1) (w 0x63e32980170612 0x63c09fc13f0839 0x192c00b813d11d6 0xaec2d985f10ca6)) (q (w 0x187c2cc808f01b6 0x18b413c860d09fa 0x134139861904f6 0x1c00280b30042) (w 0x166404782470006 0x183430c84fd0c3e 0x9ec13c82730c5a 0x1c0028003009a))) (q (q (w 0x4fa026c0210166 0x62430d413f8be2 0x91c09e813f060e 0x1c00280030b32) (w 0x9ec33d413f811e 0x1400180b30042 0x4fc30f4189800e 0x19aa09fc65d0312)) (q (w 0x16741e087a5127a 0x1400182470c9a 0x63e1458143000e 0x8411f80b1030e) (w 0x173a09fc08f027e 0x166430f8189031e 0x14001813f01b6 0x8fc0588021000e)))) (q (q (q (w 0x137420740b1811e 0x4fe08380ac81b7 0x2234333804f05d9 0x18b428386290a9e) (w 0x9cc2e7821b04ee 0x2cc01080b10cc2 0x62600380050006 0x63e24282bf0a29)) (q (w 0x187c3fc81890c66 0x198413b862d0a0e 0xc01080b30162 0x13e20c4c007000a) (w 0x212431584110176 0x18b4283861f0ff2 0x2cc058866104ee 0x1400186330042))) (q (q (w 0x92e0268677000e 0x93601d830511b9 0x8c01284270495 0x8e05886610176) (w 0x1400182770179 0x2234333804f000e 0x2cc05886610046 0x11d429e40258042)) (q (w 0x87c3c18611096a 0x149c17681f70a8a 0x194c3258017100e 0x1f6c30f85f1009a) (w 0x141c314854f0c3a 0x9dc31682730b9e 0x62400380050006 0x8c4468667009e)))))) (q (q (q (q (q (w 0x19840128119022e 0x5e01080b30162 0x8e20884c302b5 0x962f883b30fd5) (w 0x173c0a185070c3e 0x9d413c862d0c32 0x8400b865904fa 0x2cc00380050006)) (q (w 0x1609e82468007 0x1e0a0813b0f29 0x5e0af88ed0851 0x17a2010c3090f25) (w 0x147a026c4a50c62 0x123c16a852f115e 0x13e00184910b62 0x1284252868f0bd1))) (q (q (w 0xdc01c804c8163 0xc24480150942 0x136027862d0f9a 0x352027c0030161) (w 0xc3cf40b181da 0x2ee001848e8167 0x1ed202bc00300ad 0xc32740bd8006)) (q (w 0x626001880e8283 0x3c2123c0030fe9 0xc46240f18006 0xa2e00184988497) (w 0x1a3a15cc003115d 0xc01c43058006 0xde00180368073 0xd2033c00300cd)))) (q (q (q (w 0xc03140358006 0x196001806480c7 0x1eea194c003103d 0xc46f433f8006) (w 0x5ee001817a8737 0x235a173c00305cd 0xc36543b38006 0xe001892e8783)) (q (w 0xf8600f801d0845 0x201c3c881f70f05 0x3432444278a4e 0x123e362800b0012) (w 0x10c224cc48310a9 0x135e21e84b582e6 0x147a26ec5f30841 0x6222a1c0bb05aa))) (q (q (w 0x151628f851b05a2 0xae40c482cf0a39 0xe622dac54507de 0x15a2f0c4bd07f6) (w 0xa2a306c37301ea 0x106422e81ed0f36 0xb2416580568c23 0x18c6117824f0c33)) (q (w 0x9aa324c1c308d1 0x115a325c26d0cc6 0x9ec286464f88de 0xabc3914653888e) (w 0x197611784f88cb3 0xbba330c0d307ad 0x34c364466383ea 0x19ae40086c88ccf))))) (q (q (q (q (w 0x107a337c40509e1 0x34c151467788e6 0x19fe08b82ee8cf7 0xbb2347c489109d) (w 0x204078469383aa 0x11bc2dd46af84a6 0x1b2644a85228d8b 0x225420783f10f9d)) (q (w 0x1b843c5807f00f6 0xd4c1e8407b8cd2 0x19a6236883680ff 0x201c17780fb0bcd) (w 0x19a436482a71232 0xeec366868900e2 0x18743ed861f0be2 0x1b4428186290a9e))) (q (q (w 0x1b7429786e10fa2 0xbb203dc07b0a62 0xec433546c9857e 0x27c08f85b101a6) (w 0x175c2c0806f11ba 0x1944046804b0ac2 0x1fe403d86e500e2 0x16c414a866680df)) (q (w 0x157429f811f0246 0x1bc44b83df0a22 0xf4c1e880bf06a6 0x15ac34480710ca2) (w 0x121423986d908f6 0x1b3418387e30906 0x1b9436886210776 0x16cc43286d300f6)))) (q (q (q (w 0x17c42e387db106e 0x141c30f86250c3a 0x17403083bb0d9a 0x1b4403d86e500be) (w 0x1b4442c86bd10ea 0x17e259852680bb 0xb04030c3df0a2d 0x1741df86d080df)) (q (w 0x1c615e824480bb 0xc2a03dc0e505dd 0x184c435429585f6 0x17f4214430b8946) (w 0x93a2d9c1610b63 0x212420f82a70272 0x74c0a3461388e6 0x1886444852683a7))) (q (q (w 0x107a328c5f10839 0x5b413446678242 0x1a260e184668cd7 0x148a0b1c163058d) (w 0x4ac0a842c7859a 0x61609881848d7b 0x5fa34cc2bd0d31 0xabc2b741318262)) (q (w 0x1abc007864a8d97 0xe6a357c22d01e2 0x174409439b8016 0x3400583048d9b) (w 0x4fa368c05d0012 0xc64368413f810a 0x2400685e88633 0x248a369c05d0016))))))))) (q (q (q (q (q (q (q (q (w 0x21405546d98822 0xa561c782948157 0x19220c8c2070321 0x12fc26b46498832) (w 0x8600e802089af 0x1a82003c01d000d 0x11dc49946a18472 0x1b8623789288dbb)) (q (w 0xe6a372c1870af5 0x1c8e107839b80ba 0x18ca3c5c10d0f6d 0x174005800d0012) (w 0x1e6e09e87968f27 0xf0602e80090781 0x1e7e38e889b0e25 0x1cfa042c08501a9))) (q (q (w 0x50c37e47b588f6 0x1eee1b383548dfb 0x1f161a883530645 0x23623e7c4ab0b65) (w 0xad414947eb910a 0x1fd61a087b88527 0x69a404c8871069 0x15cc46c480f82de)) (q (w 0x77403e45738a4e 0x1c7240fc4ed1027 0x284031482990ae 0x212e08680888143) (w 0xbb2052c0a500c5 0x15a242ac2bf043a 0x12ac38d45698ff2 0x21d610184ee90b3)))) (q (q (q (w 0x1782443c0cb0545 0x2122f0c321074a 0x440564085820e 0x1f4e22187d2820f) (w 0xf4a444c4410861 0x15c1f380c5818a 0x71a446c05d0696 0x146a1a7c013069e)) (q (w 0x7122a1c05d0a86 0x71623484650416 0x1f0c13b80810d0d 0x5fa3e1c239001e) (w 0x13dc21986a7041e 0x10844a785ee912b 0x231a44dc1610286 0x1e2c21848af8222))) (q (q (w 0x1e2e02e826d0866 0x231602e800d11e9 0x119a06dc4db01b5 0x173a26dc05d0176) (w 0x23622e7c413082a 0x7b412b41f583ea 0x17430c48c783de 0x232623988108c33)) (q (w 0xcc602e800d0661 0x10d246bc1ed04a9 0x24006800b0072 0x2ca1cdc05d0736) (w 0x17405d40b380ba 0x15e02e80568177 0xca3dbc05d0f6d 0x17405e403380ba))))) (q (q (q (q (w 0x50602e8140817b 0x91a0c4c05d0311 0x174125424780ba 0xa2e02e828a8497) (w 0x3215cc05d0571 0x174004400d80ba 0x2e02e800a8013 0xcfa194c05d0651)) (q (w 0x1740bd433f80ba 0xb9e02e82e682f7 0xa1d9c05d0765 0x1742a2400380ba) (w 0x16d602e85b48a8b 0x1832318c05d0c61 0x174308460d80ba 0x12e425d800880bb))) (q (q (w 0x237e251854a8c23 0x172a349c1db0d25 0x16d22e5c527100e 0xb3c02b45b58a62) (w 0x6fc00548eb85a2 0x146c2498002837f 0x12943aa48ed8a3e 0x39447f48f58eb2)) (q (w 0x1e1c41981d5084e 0x18d432088e105de 0x15a072c2bd0b72 0xf4c1e880cb0696) (w 0x23fe0ba826c83ab 0x95a446c3f91119 0x1fec400491382a2 0xe2e1c583228ff7)))) (q (q (q (w 0xec283880d016d 0x25c0288150816f 0x5ec1dc40f181e2 0x2c326415182fa) (w 0xe2326c00d0012 0x203618f83210012 0x22ca3cec21f0f39 0x712491c22d04e6)) (q (w 0x7a403e41c586a6 0x165a494c4f309d6 0x86c0ca45978232 0x80c27841959082) (w 0x24d618f8436925f 0x1df249dc31f0071 0xa423bec443062e 0x11bc49345638ac6))) (q (q (w 0x13dc12948399072 0x203e0a5880e924f 0xb4e16984950a39 0x1e6e3de879b076d) (w 0x10a249fc23d0549 0x83417545fb8bf6 0x221e30c8886928b 0x8bc233848b0496)) (q (w 0x25361b984649297 0x129425186d90bd1 0x23ac291404f809e 0x1d644228756929f) (w 0x95413f809692a3 0xfdc1e8427f849e 0x1b16362877492a7 0x13e24abc33b0451)))))) (q (q (q (q (q (w 0x226c3904959882a 0x226e3b7870d0e66 0x1ada00dc01b0ee5 0x1db43bd878d104a) (w 0x50c38348258ee6 0x256e21086b70e36 0x223e447895d8be6 0x1072422c8450ee9)) (q (w 0x21143bc495f8d66 0x3524afc95f108b 0x215c39f496181d6 0x1ac03682e892c7) (w 0x844104846692cb 0x1dd441d876e92cf 0x1dd423787789077 0x17cc4af49698d66))) (q (q (w 0x257e1f885290c82 0x25624b5c1bd026d 0x223c44d496d8476 0x14c02a82dc911f) (w 0xce41b5830c85bb 0xc3400886968673 0x215c3bb436b8452 0x25be35985148d2f)) (q (w 0x1cdc4b8c63711b1 0x25824b9c41d0f4a 0x11041ce49618106 0x19be201866e873b) (w 0x1c4242cc8590e31 0x8b412946fd8dfa 0x6600c865692eb 0x1d0c38686e50e41)))) (q (q (q (w 0x25de26286d08dcb 0x1a5e3bd86970ed9 0x1c724bcc10907a5 0x11ec397870911e6) (w 0x1c2631f87f90a2a 0x1ada479c61904a9 0x25c623989710f4a 0x24ba3d5c7ab0839)) (q (w 0x9cc4ba492f8422 0x25f61f3805692f7 0x23ca1e0c10d0781 0x80c0f848f3845e) (w 0xfdc1cc497f8412 0x1dac25587708733 0x129425187689303 0x20d445549819302))) (q (q (w 0x2406a48ab8a2e 0x260e0a1872081ab 0xf441eb810b12c1 0x25862d9848e8217) (w 0x6fe20c81bf08cd 0x1cba4c2c23112b1 0x33c031498790ae 0x262e0b581369313)) (q (w 0x1e4c369800b007d 0x82c234403f8012 0x20401a498d88ca 0x263e3e8875a8103) (w 0x22724a9c35112a5 0x9cc127489d81da 0xd444a14991845a 0x1cfc2bd871c9287))))) (q (q (q (q (w 0x1f5e3eb88dc9327 0x1c4246ec3f507a1 0x1c424cac2af057a 0x265e28b82af1066) (w 0x20023fdc7fb09f9 0x221440049998f92 0x93c14180969337 0x4b4343428384aa)) (q (w 0x8b413b897509f2 0x1c144418718933b 0x19c031803e933f 0x25ac00549a180ca) (w 0x3441fc83d492d7 0x1d5c3e787269347 0x156a4d2c7550e02 0x70c15249a780be))) (q (q (w 0x26ae25187789353 0x194033806312ed 0x260e4c1870c935b 0x10da4d7c23b1359) (w 0x200a4d8c393072e 0x13e2401c8690946 0x260429249b3847a 0x26a611d89a8936b)) (q (w 0x32401c46f1005 0x250e4818943131a 0xa724dbc201086d 0xfd44c749b98c32) (w 0x255c17b83d107e2 0x1f1c117888e9377 0xfc417c830309f2 0xbe44c68439088e)))) (q (q (q (w 0xfdc00689bb05ee 0xf5a447c95707f2 0xbdc1fc844506d6 0x146c4ab89bb111e) (w 0x26da1b5c9bb0a66 0x24ac320488f840a 0xdac181895e9257 0x255c17b82f91286)) (q (w 0xfdc1fc800c8607 0x250e1cb84c486d7 0x1c324afc0970d0d 0xa64058498d90d6) (w 0x148c1eb890309f2 0x240c18183d09207 0x255c00882f705f2 0xbe63fc88aa85ef))) (q (q (w 0x26e2181c4450619 0x23ce479822f03be 0xa0a1ccc3a50731 0x10a2481c619045e) (w 0x1c043aa872702c2 0x255e15e871e82c3 0xbdc1b7833b0619 0x3406883d885ef)) (q (w 0x1db442d87728677 0x216e0f582de86df 0x1ab433c80e50ee9 0x3943b749b78dae) (w 0x1e3436a86a90cea 0x1f6c2938859136e 0x216627f861d0a92 0x25f24dbc34d0019))))))) (q (q (q (q (q (q (w 0x259c45d497d87c6 0x56e25d815a9177 0xcc24b3c4a111c5 0xcf420743318012) (w 0x1e9c0f0897c9373 0xd1c02b49bb81a6 0x26f61e983d10196 0x19ea2ecc5d90a4d)) (q (w 0xc04032467b847a 0x27064c08526937f 0x2e24e1c1190ab5 0xacc14749c581f6) (w 0x271608089c4938f 0x1e724e4c0c907a5 0xfe41e9479d855e 0x273604d80b89397))) (q (q (w 0x20d41ed87f507a1 0x10a3fac6030ff2 0x40e08189cf81d2 0x16644cf85b50e75) (w 0x216441f84ff0c3e 0x15843c88842933f 0x121c303860b0aca 0x1f6c3e684b10d26)) (q (w 0x5c314854f0c3a 0xd8431285ff0b0e 0x187c2f884211282 0x1c6c383814309fe) (w 0x1b5c35686790ed2 0x132442c850f133e 0x17c43fc8612802f 0xdfc16d834286c3)))) (q (q (q (w 0x1ee41af81d701ce 0x202433b86b71092 0x180c3fc86410be6 0xd0a16dc5250c7e) (w 0xabc0d7437f8702 0xdfc3dc845b095e 0x1584025858f0ba2 0x75c09d835f01ce)) (q (w 0x19dc35b88351092 0x1b542f887f90c06 0x23b209dc4730cea 0x1dbc1c0c3e50a62) (w 0x1f4427e861f0276 0x4ee00b883f0e0a 0x19e435686d70f29 0x107222dc7f900de))) (q (q (w 0x10aa305c3090906 0x116c309c15d0626 0x1bc02588070b8a 0x19543fc86790dae) (w 0x17c430586250bfe 0x1f6c3ba87070656 0xe0427e861f0c3a 0x4ec3b48017089e)) (q (w 0x4ee0ef86bc802f 0x1b22030c2c500c1 0xd2c1ba421b8436 0x116e1f2868e8703) (w 0x14da2e2c14103a9 0x14f42ac85c10c26 0x184e1dd87148b83 0xbe018802f0855))))) (q (q (q (q (w 0x17c424182610839 0x1ec28b42618ff2 0x153c30f87f90582 0xf8c1ba468f8c52) (w 0x17021bac48b0696 0x20843fc832b00de 0x17062f88655005e 0x170232ac1bb00ad)) (q (w 0x201c30f86250bfe 0x187c130861d0fb6 0x1dc03a82f28b83 0x1af61b1841c8d6f) (w 0x10a2364c3bb0eb9 0x1b220afc15f0966 0x18a42a786b70b82 0x1a0a2e0c4fd089e))) (q (q (w 0x3ec1794683882e 0x201c2ca8783028e 0x1bc0c785610a7a 0x153c30f82610ff2) (w 0x18743ed805f0c52 0x196c26486c989fe 0x170438686bf0d22 0x196e1dd87548b83)) (q (w 0x5c22d844f0b82 0xa740658654802f 0x170630c822f053e 0x148a00bc0170fa1) (w 0x2446246558006 0x1afe1dd875a8d23 0x1ee617182e10661 0x5e00b86bf089d)))) (q (q (q (w 0xca2227c23d1375 0x2d2194c4190476 0x21ec1b7408d811a 0x1b7c34082db0a4a) (w 0xb6e3b687730956 0x1d6a292c97d03a9 0x202629286bf87ea 0x210e0dd814f03e1)) (q (w 0xd401b87e905d5 0xa8c0e1820912f2 0x25f4065807f0f4e 0x170430c884300ae) (w 0x1b2431947e9845e 0x2166014858d0b5a 0x210e16482271085 0x1fa40ce81a10c61))) (q (q (w 0x6861d48374833b 0x186a0cec2f7033a 0x19ec09c814910ca 0x186e450837583e2) (w 0x18c601e835d066d 0xaec3d485530ab2 0x14dc2cc86510b8e 0x4f4153861f0c4a)) (q (w 0x2194183837509fa 0x1ae437187510e42 0x186c0e481870d0a 0xdd60dd879907b6) (w 0x4dc25081590bf5 0x10640a4823b11c6 0x1e641ba87a710b2 0x61c26481bb044e)))))) (q (q (q (q (q (w 0x11240ce852507e2 0x186a0cec3f1002e 0xdd60dd879907b6 0x17a42fdc7e511c5) (w 0x89c3cc83750f4e 0x18743ed876f0376 0x11240ce852509fa 0x15a0cec3f1002e)) (q (w 0xcea1bac22f110e 0x105c1a9895502b6 0x26ec425800882b7 0xd2c324461b847a) (w 0x1e66077840e8c93 0x7523f2c8370ea1 0x1f94236851307b6 0x13f430f85f10ff2))) (q (q (w 0x11240ce846d091a 0x16f20cec3f1002e 0x20c12a45bd9002 0x200439a47e98466) (w 0xc1c03989469097 0x18743ed805f0b8e 0x212c31285ff005e 0x2006400873a80e7)) (q (w 0x3dc400807309f9 0xf641a8800900e7 0x6e40db85bd0fd2 0x89c1f8886d03e2) (w 0x3fc2f345bd829e 0x10a41c384b3052e 0x4862be81210246 0x187c312856b0bfe)))) (q (q (q (w 0x1d443a1886509fa 0x1a1435c86e30ede 0x2554039800c8853 0x16f40f88417036e) (w 0x10a40a7822710da 0x11240ce81c9047e 0x1ce3078017030e 0x18c2214c3db132d)) (q (w 0x154c1db8487011e 0x1f8c32885c70c12 0x187c312853f0a6e 0xc1c43284fd027a) (w 0x1a1435c87510e42 0x16f430784288b7b 0x61c26483db00e6 0x67422980170892))) (q (q (w 0x163436440738392 0x61c2f480290b5a 0x66c17282128053 0x6dc233892712f6) (w 0x20c06780090c22 0x53c11383d312a6 0x10a42fd80288853 0x1f6c1f8807f0992)) (q (w 0x7c2014c4fd0c3a 0x17a20a4c1490372 0xb640a481b990b2 0x1fc11384c9030e) (w 0x9b4172458d87e2 0x7c40cb819f0426 0x35430881b705b2 0x254c04280cf010e))))) (q (q (q (q (w 0x1441f8858d07a6 0x67400b8029044e 0x259c319402980e6 0x21603f84290a4e) (w 0x4f424385370c0d 0x2142de872106c6 0x18742f887db0fca 0x1d4443284fd0c3e)) (q (w 0x61c26486850d72 0xa40e484530892 0x6741f8801700e6 0x1ce25d81be8053) (w 0x21600984170389 0x2554039c0730015 0x13240dc40878832 0x3160628086819f))) (q (q (w 0x15c4e483f1019e 0xbdc1f881a112fa 0xa400b8187010a 0x3a41e94029833a) (w 0xfc4067c97d081e 0x92c24684e709ca 0x1b243b440298052 0x20d436b86ad0cf2)) (q (w 0x1e9c13f40d58ff2 0x13f430f80d507b6 0x61c11782c9029e 0xeda074c05107e2) (w 0x1c6c3de83070482 0x1fe441a85170e96 0x1c6a0cbc5f10fc6 0x1f6c0cec7190f1a)))) (q (q (q (w 0xf43e5419f8c3a 0x1ea429e85550baa 0x19e43a5830707be 0x11cc24185110dae) (w 0x6e61d7841c836f 0x65c2e3819f036e 0x13f430f86250be2 0x3a60e4818701d2)) (q (w 0x67e3b7883f0ee9 0x72c14740e981d2 0x156402f87bd0ada 0x19e43b4874b0e7a) (w 0x15ac23985110dae 0x17c4305861d0fb6 0x1d2a0e2c3df0c3e 0x71441b8749107a))) (q (q (w 0xbe40e2c61f0be2 0x72427e82418c3e 0x3a626480e9033e 0x27c08f89bd0c55) (w 0x20dc0ec855d0afe 0x1b5c33c874b10ca 0x182c1f8897d0f4e 0x1d220cfc61f0be2)) (q (w 0x9fe2398837107a 0x17c406a83df033e 0x6da06ac23f0c3e 0x1d2c38d883711f2) (w 0x171c06a819704fe 0x187c31285f10ff2 0x132427e861d1076 0xa400b8449030e)))))))) (q (q (q (q (q (q (q (w 0x20dc0ec824081ab 0x187c2f8874b10ca 0x20d40eb81c4832f 0x17c40cb86771092) (w 0x187441d861f0ff2 0x112407480d509fa 0x1e52014c029002e 0x18b206ac061027a)) (q (w 0x68402b80c51392 0x19ec0a4862c818b 0x123442140e98376 0x5c1f885250293) (w 0x103c08281e0832f 0x21c26f84e101a2 0x1e9c3d7862d11c6 0xeda043c15b07b6))) (q (q (w 0x12643cd419f8f2e 0x20cc31a85f30bb6 0x72411380e9010e 0xc1c36f86b50d02) (w 0x1c7c00b84490e9e 0x92a043c52502b6 0x1394273848d019e 0xfc40cb8087019f)) (q (w 0x149a043c0290ef6 0x1604250809f1046 0x120c2b0811f11c6 0x10a446c806f0c5a) (w 0x1a040c388a300fe 0x11243a783070dbe 0x3a60e4823f0e82 0x21e42d581210f79)))) (q (q (q (w 0x3a431a862f0be6 0x1ad434083f1030e 0x11243a7876d0dbe 0x72411f8741002e) (w 0x47e01480870ef6 0x21417b897d0189 0x21c1f8811f010b 0x3161f880cf0052)) (q (w 0x156435a813d0a6d 0x33e36f80610d02 0x17e42d083b10491 0x145c1ee80cf0842) (w 0x33e3a082b3060e 0x15741ef8091112d 0x12643de813d0a7e 0x33c31a85f30bb6))) (q (q (w 0x24634086b50dbe 0x24447c84851259 0xc1c04380c50e3e 0x1dec00b84490e9e) (w 0xc1c41240878052 0x31631f85268123 0xa43a780870121 0x682014c0170892)) (q (w 0x1f42043c48b05ee 0x52440440918052 0xfd40748084819f 0x1fe420e846d0eb6) (w 0x11243a783070be2 0x2163bd80cf1162 0x1ef430588f901a9 0x1c7c45885f10ff2))))) (q (q (q (q (w 0x1b7c3a7877b010a 0x112404886810d6a 0x19aa042c029002e 0xb6c3bd40cf846e) (w 0xa601480850122 0xa2042c2a905d9 0x16d4014409188b6 0x24441f874a81ab)) (q (w 0x20da074c0170892 0x13f430f85f110a2 0x3a6074802907ca 0x1d603a807705e9) (w 0x14c429082a7120d 0x17c441b846d0e76 0x1d2427e861f0a92 0xf9406a80e90ed2))) (q (q (w 0x5c22480290122 0x107423688e681d3 0x190431f85f30ad6 0x1dcc3b685310f1a) (w 0x3543a0874f060e 0xa404880e907ca 0x3a435f80170892 0xa643789b2802f)) (q (w 0x622048c209053d 0xa8a06ac4e70f32 0x122c32440e98476 0x1d6442b875c823f) (w 0x65e40587788243 0x5c22583bb0241 0x6de00b844b0cb6 0x1dc20e2c1c3026d)))) (q (q (q (w 0x27020e4c76b107e 0x190c29342418fde 0x112a13fc64f0c0a 0xe0214fc0170776) (w 0xc28c82d9874e 0xbdc29183e50a86 0x4da16dc3e50176 0x1341ea841908c2)) (q (w 0x9540cd809501d6 0x14c32a82d5049e 0x8c4026409580fe 0xfc403f80950466) (w 0x2560298655131e 0x1fc1e980c90099 0x2540a5852907e2 0xf9416d80530caa))) (q (q (w 0x6dc27e861d0fb6 0xa7c00b844d0896 0x6da026c0170482 0x4e404a413787ca) (w 0x19042f9841f0776 0x14c32a846d0a4e 0x112c22683e505b6 0x5c3bb84a5036e)) (q (w 0xd0a029c04d0eda 0x14fc26883790b9a 0x11d41b7887308ae 0x17cc43c86030c2e) (w 0x1e34320863f0c86 0xc0a789910e62 0x1ad434083e90282 0x1dcc237876d094a)))))) (q (q (q (q (q (w 0x10141b483d0812b 0x147c226814f00ae 0x5c0db85230faa 0xd0c2c585808283) (w 0xd6c4208379013e 0xdbc439845709a2 0x185c2a7841d083e 0x19142f988790c06)) (q (w 0x1e34320863f0c86 0x11bc3b684a50e62 0x5044c8409f8ee6 0x25d20a0c017089a) (w 0x115c09c83410216 0x18fc2f98603083e 0x50416685270c82 0x1dcc237876d094a))) (q (q (w 0x27c13981b7012a 0x8fc026877700a6 0x13600b844d030e 0x23ba029c0bb0a45) (w 0x1cfc294829107e2 0x25615382d911d6 0x42c781cb0485 0x206c147812503f2)) (q (w 0x18fc2cd88790ad6 0x1a043a085270c82 0x6252871f0d6a 0x193c434834110a5) (w 0x187c30e86030fb6 0xfa4475851c813f 0x4e60dd867a8217 0x1f6c291880b0129)))) (q (q (q (w 0x13f430f861d0ad6 0x112c0db82f7026e 0xa7c3aa4095802e 0x27c27e4095812a) (w 0x270204fc71d0e36 0x25412041378fb6 0xde448a4095802e 0x207418481d10283)) (q (w 0x17fc20e84d309a2 0x187c31285f10c2e 0x1b0419584fd0b76 0x66e38e88f10cbe) (w 0x17c420f80210839 0x1ac40e5c4ff0c3e 0xd6c0a041d18db6 0x246c268881d028a))) (q (q (w 0x17fc410841f083a 0x187c31285f10c2e 0x74427e8141894a 0x2ec06c819b0656) (w 0x6dc026809508da 0x174a0cdc0170896 0x4f41bc83a10a6e 0x107c268802f103a)) (q (w 0x185c2ff80450092 0x187c31281410be2 0x27c23681c909fa 0x2541f2819b1302) (w 0x112c0db804d0656 0x11b40e54045802e 0x36438c86a90daa 0x11404a804d0176))))) (q (q (q (q (w 0x18743ed89c1036e 0x2022c01709fe 0x114c29182a711d6 0x13422582f705b2) (w 0x1143b680170eee 0x204ac1b707ca 0xfd42e287410552 0x12443ad84530e3e)) (q (w 0x1ddc02681b7012a 0x6022876d002e 0x2ec1f580b30a3d 0x23741a0827e809b) (w 0x1dcc3b684a50eb6 0xf9400b80010eee 0xa92000c045036e 0x19ea00bc46709ee))) (q (q (w 0x51a022c0d308c6 0xad204ac9c50076 0x15ac46c828f08da 0x1cc204fc2af0ff2) (w 0xd9c1ec40b3921e 0x2ce059876c8283 0x1de20cdc37307a1 0xd2c4a641b78d8a)) (q (w 0x2400589368393 0x145c15787b48397 0xd4434641d18a26 0x90e1a8867283f3) (w 0x9564be888d07a1 0xe541c8830100cd 0xad6154871c853f 0x15a166c35f0d79)))) (q (q (q (w 0x7ae0f582d581da 0x236216cc39106a9 0x1d2a16dc2af0ac6 0x12ac3ab42f58956) (w 0xcae183895a85f3 0x15ca1afc4730ae5 0x1d5c239873705f2 0xd9e00083bd0eba)) (q (w 0x1d243b7830712e1 0x11141b3873b0ed2 0xec0c943678002 0x192c20b80808327) (w 0x1aac116899d09f2 0xc1c0c9436f84ee 0x1ef403780068327 0x169424185f10ff2))) (q (q (w 0x1c9c183890f12e6 0x1d1438086cf0d46 0xd9c22283bd06de 0x1c521b3c001088e) (w 0xabc1c0c70110ee 0xe562228745088e 0x1bf418384dd01c9 0x1b1c34d87350e22)) (q (w 0x111c1b383950cca 0xd9e0008445077a 0x41cac3bd0eb9 0xef43aa436786ce) (w 0xd9e00083670743 0xd9c1d3c8570eb1 0xd9e00083bd0eba 0xebe1c483650239))))))) (q (q (q (q (q (q (w 0x1de21b9c373093d 0xc1c3a643e9894a 0xe8400043eb883a 0x1fd4062436786ce) (w 0xc2e237830a8743 0x66a210c21f1005 0x217c28d800306d2 0x40cdc52f07ca)) (q (w 0x26e408e442986ce 0x3bc1ea840f06a2 0x22b416b849b01da 0x217c28d80d503de) (w 0xd9c214852f07ca 0x3b41e940d58002 0x4416c83d881df 0x3ac04b411d875a))) (q (q (w 0xb740f540838106 0x7ae041825104a6 0x23c129c90b01c9 0x35606a892085bb) (w 0x1fb439381930e01 0xb7414087148327 0x1b3c35182af0326 0x14cc1e486ef0cda)) (q (w 0x64e39b875501aa 0xabc13d83810fd9 0x1cdc06a819304ee 0x143206ac3a7077a) (w 0x3543aa419384ee 0x3561de875d077a 0xf52142c2850a19 0xb5a1b3c40f139e)))) (q (q (q (w 0x217c28d81ef01de 0x354077c3e50336 0xb5e1b4849a8337 0x21c21c0c2ff0835) (w 0x66a1d3c527119e 0x183206ac0d50a5e 0xa6444e419b83de 0xd3e036834e8533)) (q (w 0xcfa1abc35706fd 0x5f40bd433f8832 0xdfe20a886082f7 0x25aa214c0131129) (w 0x4444bc44458476 0x112e02a88f28893 0x1720e5c00d0395 0x3401f405d8386))) (q (q (w 0x113627b89ae807f 0x149200ec01d0af9 0x1dc213445b80a2 0x109e069861a80ef) (w 0x14c416982b911d9 0x17611d805c8573 0xb72169c23d0899 0x3543ad42dd857a)) (q (w 0x118622384ec889b 0x2c2231c4470509 0x1d0a058c3d7075a 0x89423043ad92c6) (w 0x1574091853e88c3 0xec40e7828f0492 0x18fc2cd87f90ad6 0xf741ef85290c82))))) (q (q (q (q (w 0x1a8c3ae899b0552 0x11341f886cf0cda 0xc1c495852a839f 0x12241e2874505f2) (w 0x14bc1f2851b08da 0x12943ff882e8493 0x9241e487590dde 0x14bc1f2851f054e)) (q (w 0x1cdc22683f1039e 0x243c39341cf8eaa 0x12ec230836f0e02 0x190429987570b4e) (w 0x14a4090846d08e6 0xfc43ae864d0fd6 0x92606a83f707f2 0x150c06a83f90161))) (q (q (w 0xf9428f80030f62 0x1d5438a82490a5e 0x261c39940b18e6e 0x92620b84f881ab) (w 0x146a226c3530675 0x8d4433410b8216 0x12ae11a82688923 0x1eca268c1e1038d)) (q (w 0x18621b9c49f06e6 0x7044a544dd8696 0x13741ec44df8976 0x186226ec0d3008a) (w 0x2c06882a3023e 0x70c26f894b0972 0x1de208fc22f0832 0x4ec14e44e5931a)))) (q (q (q (w 0x136026810a8a33 0xdca290c3710619 0x7bc16f437383de 0xb84171803e85bf) (w 0x14ae4e683b8807f 0x1c843bc88390e19 0x1eec1e945558eea 0x8ec482456387b2)) (q (w 0x15fe11281a88afb 0x16063a883071135 0xbd437f85b30e49 0x24415142f58e92) (w 0x163627b82708123 0xd601c80350771 0x19e435686d70ab5 0x1c6441487208ab7))) (q (q (w 0x13e443780f08b43 0xf2402140f18d0e 0xdb43d8840f1346 0x217c08582d111d6) (w 0x272a085c52f07ca 0x8d417181e112fa 0x1ac226436d81a2 0x26a4031444d80d2)) (q (w 0x16ae22680d1089e 0x1e7a06ac0d50e55 0x145c31a85f309aa 0x16b606883d289ab) (w 0x19ec21386190131 0x25f42be81bb1342 0xf242d683e307ce 0x1ac034810b089a)))))) (q (q (q (q (q (w 0x4de09b862e8b5b 0x4dc28983db07a5 0x3443ae85ad0d66 0x1e4417745ad8216) (w 0x9f613e813e8b67 0x1d742dec7870e29 0x2604293863f0ff2 0xf641a8803e8b8b)) (q (w 0x15f44d080d3089e 0xfe08582350492 0x9ec13583c9027d 0x21ac09087048493) (w 0x144c31b86170492 0xf641e883db0eb2 0x9264c0896905fe 0xa94138827d0955))) (q (q (w 0x268409a813304d7 0x42c11a875d0492 0x4d63e3803f0052 0x1a941e889b70835) (w 0x25bc28982a707b6 0x149c13b863f0ff2 0x1f1c09a82e10b8a 0x26044b4875d0b5a)) (q (w 0xc9201fc03f0216 0xc343468683053e 0x105c1a9807f07c6 0x169c12e41359342) (w 0x22404d85170c6a 0x137415384d50116 0x1e9c27c83db008a 0x15f409a823d01a6)))) (q (q (q (w 0xe02022c0d50eba 0x32c14184f9025a 0x8bc3d383d307a2 0x144c15383db0b8a) (w 0x1144b4813712de 0xfe085875d007e 0x132022c1210ea9 0x356022804d8a5e)) (q (w 0x1d5c3ac89170e89 0x19044da41218be6 0xfc1f880d50242 0x3561d6873a807f) (w 0xfc058c1cf0161 0x26f4032403f89f6 0x4863d381bd036a 0x4d6207810307a5))) (q (q (w 0x272a09bc20309e5 0x2be05781130816 0x111c1428653089e 0xf4a0dec0d10a66) (w 0x34429984f5080e 0x73c1138254839f 0x9520e7c03f088e 0x73e01f81cf091a)) (q (w 0x25f2124c4071395 0x103c27584f303d2 0x4140e784c70492 0x14cc03580d1037a) (w 0xa720dec03f088e 0x7b416f81a5030a 0x25f4113838d03c6 0x19341d2813507ce))))) (q (q (w 0x194c2da81bd05d6 0x14cc22382850066 0xfc29988a9007e 0x694065885a830b) (w 0x82c39182a5053a 0xa820dec06900da 0x82c0de84070f5e 0x111c299846109ea)) (q (w 0x66c3d641cf844a 0x73e0e783d312fa 0x1d5c38a86010eb9 0x101c1e883410493) (w 0x118427a84a10976 0x9561128533088e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136355080093915),(1,139101912670389),(2,169328347734036),(3,2804089767131418329094),(4,113261375897747),(5,113261375938718),(6,113262785314974),(10,1080970574069645424),(11,71939794188723605390835866),(12,18791727109),(13,1117021365884354671),(14,1918659564042113531910),(16,2545889393295013052422),(17,1062978720179380399),(18,27984830500),(19,8892402629997261094961),(20,128658297020563),(22,152835740385303),(23,24025817095),(25,13423018121),(26,999917327796682898),(27,106663836401810),(28,109414427410578),(30,145138219417609),(31,9187559539076461412552),(33,88521290514584),(34,138554573111510),(37,15089778950057228369924),(38,1139547610694770875),(39,873787397950546031),(41,1139539913106489500),(43,13691617436),(45,14942214005766452543494),(46,71637525696214962529476771),(47,25636429871),(48,208915598319645),(49,106663500832914),(50,106664373272722),(51,113812473921682),(55,25502392349),(56,169333179719700),(57,8892393622246505341086),(58,21475328017),(59,1765621063938744326),(60,8892389116999288766630),(61,175928102060061),(62,97318457409704),(63,1058467972988494019),(64,106663500767381),(65,10403119253),(66,175925820301360),(67,1085496718450712781),(70,1261025489796145174),(72,846779546229661850),(74,50516343191843109119649738976372449305),(75,85772108734610),(76,98966516727957),(79,15385656543392864116795),(80,873787398823288983),(82,968380583385489559),(85,100065961246871),(86,963857191877664914),(87,4503237214432419762549919770149010),(88,9187514497032537981048),(89,11438098344863561875497),(91,4464440851152175808532),(93,139104127639708),(94,130305752391836),(98,3407982),(103,855785096552456355),(106,1135039062929260602),(109,8892407134145973289120),(113,21475229725),(114,15495828001007576596484),(116,846779545692692634),(119,9445872513349112783034),(120,579425458409402878355815284888),(124,37480131844748977207640068),(126,155033018785815),(129,10805797016),(131,963877533245440151),(133,1139547609822355643),(135,1004420374849577106),(138,208915598770253),(141,1297054836638056472),(142,72241951834150564043260051),(143,8892389109849510027427),(144,8191345281054136459435),(147,1914052933927075875),(152,819753550150434983),(154,9445732885817544278168),(155,77380144857964063808282799),(156,8670956106328527184019),(157,11476992165),(159,117658147291287),(160,999920628009640090),(163,11216124826914795126824),(164,8892389092256921264297),(168,69823657405488098287272086),(169,98967322140834),(170,98967590576290),(171,98967590600869),(173,72846488553452171605598395),(175,196819493969961),(176,13208904702350293532782),(177,2515206976177037316018260806860804),(178,210027525103663),(180,10847144907794660253730),(188,1085495069048692899),(189,8523364145387386757278),(191,819750800968704162),(192,1035923583082487970),(193,1035927981128999074),(194,5050889510830800836885807118008489),(196,139104396091548),(199,25502392365),(200,102266125508775),(201,1153058409375260853),(202,1441314611499704328),(203,1720513612227772519),(205,15906611389),(206,1720503715952492596),(207,56494055990729900217955102579258081284),(208,1085496717511073988),(219,9298240005711365873700),(220,23891640413),(222,2810219243509689128944070370652739929789243528),(223,8781713157804248031390),(226,71032730672951778725888163),(228,8781708649257825427661),(229,8855364992571938938989),(231,2810232856299808380770879448845282582147055752),(232,1711499812279394396),(233,11216124833512066236456),(234,8670969634721742938284),(240,855786745484386458),(245,76169189653278907144822936),(250,176480005750843),(252,623994324130717185557332091084),(268,170427993546777),(269,175930249420841),(272,1085496718316355754),(276,13423386818),(277,131954214576300),(288,131957100691577),(289,8781708649257691111597),(291,130307833176236),(292,9298212973122243379274),(293,132507057873052),(294,831994842449396930543895257113),(297,37781145710947783296466948),(298,41875732783974593012656815592346869929),(304,27985420365),(309,616558824106073781317819252902),(319,62129789821002),(321,75262569062031781012930706),(322,1153058409375146137),(325,71939757254703061325463722),(329,777498284465407556024726413338),(330,126457461932231),(332,103915862605979),(344,169328750534685),(346,1080962874132111419),(348,16980517045),(349,20669964317),(355,1139540462862295221),(358,23891517517),(361,8855491124700003131571),(362,112162871017627),(363,1080994218401947820),(364,1076488967493869762),(365,68726724976666),(366,4611924722952607678468),(367,1135037410910306460),(370,12819316918),(371,1153060607727730907),(376,9187518980837935972488),(378,8634112164373743337544),(379,129758010237125),(380,128657222656103),(385,1121528814004437189),(386,8781690634857503539346),(389,7584178217),(390,13691846853),(392,1612349146651025481),(393,179225630408775),(394,179227241070663),(396,71939646596776409353797790),(401,963883583378350274),(402,1035945575865450695),(403,1035945575462789314),(404,1071985916682657955),(405,13135135721761327259721),(407,210027525103647),(408,1117005968963780728),(412,15638077637),(413,67103463590368790980288686),(415,8892402629444485013660),(423,932356736383549611),(427,181425794539589),(431,68726859587643),(432,15385413319322950934635),(435,633892403614657107780911218840),(437,122610244935854),(438,120409074098335),(439,9187537021075908370600),(441,9298240007367009214618),(442,8080592741425252499626),(445,25636249679),(447,1071983718196240547),(449,1612349146651156559),(453,963885232645791938),(454,9445818463007429746864),(458,16913473660),(460,8892402620649734488262),(461,8781695141206715383966),(462,5050909321196418182810300444950690),(463,199019188805674),(464,999919522189000811),(465,1040435979809480854),(467,60477099384858),(471,131955422748872),(473,1153060608599883932),(480,113262516879511),(496,23891640325),(500,1135039055815106663),(501,1603413422161920108),(528,62129588387881),(531,67103463590360543233474707),(532,70126220825230486764150952),(546,68311909709049317496742046),(548,120960977461407),(549,855786745685713044),(550,8670969634170376511647),(551,999919526551707795),(556,1630365194897940522),(557,1058467972921122973),(560,77380440019383342457020585),(561,1153058409979125913),(570,23891632205),(583,927841590474686518),(584,9187320822454331687062),(587,138554573168874),(588,195721458982985),(602,8781695141208057569449),(615,4612194985665668489257),(616,579413369261873683508621492378),(619,1085494518957334697),(621,9335124487216131555484),(623,72846451619429976125120687),(626,111230473644515311555035244),(644,9187528009481090367648),(652,7010609527555859218597),(656,15906439365),(658,1058467972921122988),(661,84632998695775542953844744),(667,213857293352964),(668,229256563884085),(669,216056316608516),(670,14499483139698522718212),(671,218255339864068),(672,8120606725),(673,1153060608600146101),(674,1153060609002799291),(675,7342970122336995253064471656366114),(676,3449209),(677,2924654),(678,68727060521001),(679,3547457),(680,25703579684),(682,76171182126818298717765742),(683,8892389116449197318345),(684,14315015698961427202052),(685,579387977797812130688010534940),(686,14610163604140780027908),(687,14794640053176776130566),(688,14942204997467551956996),(689,8634076146023695663258),(690,14351918195407746891782),(691,180324806475784),(692,229256563925051),(693,3416379),(694,3186987),(695,175929444237353),(696,3252503),(697,68726859595835),(698,3219739),(700,3350817),(701,131952670105653),(702,15772115107),(703,72846340749790159054356616),(704,76170813038815537513431164),(707,3481897),(708,3547433),(709,3318091),(710,1022421581300023446),(715,153933574250504),(716,3416373),(717,3449141),(720,1135039062929211444),(721,3187039),(723,3449143),(724,596757225156504625426975752354),(725,8670969634170040967327),(728,7382818854),(729,210028196233247),(730,16980517051),(733,8121057316),(734,1711485518225580140),(735,3187015),(736,8670956115124821647541),(737,3252551),(739,3481929),(740,3514697),(741,945820043848148875719020249094),(743,1040456319767822376),(748,68726859595868),(750,2924885),(751,414368553140396052),(752,1085494518219399370),(753,1071985919501590726),(755,3505232680066530541574),(758,3514649),(760,3416421),(761,3449189),(762,1153058409375244441),(766,2941038),(767,3481959),(769,3416427),(773,23891779661),(777,13490356276),(779,3481969),(780,112162871140533),(784,68726859464764),(785,68727597793340),(789,1053948976305422442),(793,1135013769598091388),(797,62129789829200),(798,27716886635),(803,128651249950725),(805,69520023853916902279889046),(806,117661570023582),(807,1630365194897940554),(809,1153058409979240617),(810,1139540462862434485),(812,837769594638147638),(814,15168135349),(816,990912328102273171),(817,25568968736),(819,195720317820963),(820,23892697161),(823,1085498367919513776),(825,1071985919098699949),(827,195721459228708),(829,986391685037899923),(831,175925887229977),(833,1058466322244468931),(836,8781713157805590405283),(837,1387177408666705961),(838,76171182144862937689981130),(839,25301065757),(840,927837192025522216),(841,21475729453),(843,1135043461647220856),(844,68726724927508),(846,8781713157805590323373),(848,968378385838825619),(851,1071984270166769859),(855,69520023853918551547347096),(857,131957099831405),(859,2621457),(861,8892402627248079315142),(865,927840490963058740),(869,1441220607819079721),(870,113262516822174),(872,8781690634858308944030),(873,1035941175671111782),(876,127008827916394),(878,195720250826797),(880,62129588174889),(882,9298239979326845288572),(883,756688303839051797),(894,837768498012176421),(900,115763502485010223566135356),(913,131405465313438),(958,8523301092793580413097),(959,563009334230417468),(960,196271215050844),(961,14462598659850004201478),(962,8338914723447854104771),(963,208915598770229),(964,208915598811189),(965,574474002033287802400930152614),(966,25636462695),(967,3383607),(968,25635856415),(969,1135020367473262716),(970,22971214039294222327136260),(974,4612194985665668538409),(976,77380144830941916288123055),(977,15772475570),(978,3481957),(979,999920078253678739),(980,66524480446489),(981,8121057348),(983,8191345281054270775475),(984,140754468577483),(986,1080966173539803194),(987,131404995747998),(988,9150512907099087233144),(990,23891353636),(991,3383655),(992,1053942376752324662),(993,9187302806956243468435),(994,8670956120623252308167),(995,15168135351),(996,3121262),(997,101561870416186148748034056),(998,991342),(999,58830784749609),(1000,991326),(1001,8523413693780588830886),(1003,13909205359683929710617),(1004,8120729636),(1005,3383679),(1006,3137913),(1007,8121098343),(1008,2924853),(1009,3416405),(1010,1603420019231785068),(1011,3514709),(1013,68726725263419),(1014,2039880),(1015,3137657),(1016,3407993),(1017,68727597793372),(1018,15385584476995955048555),(1019,70126220762173494508462216),(1020,3416445),(1021,68727597662267),(1022,68727597662268),(1026,855787295844245658),(1027,3129423),(1030,8523364145386782736542),(1031,70126220762172394527023240),(1032,68726725247049),(1033,97318457401512),(1034,1040432131384615062),(1035,1080992565509873716),(1036,8781695141208057634985),(1039,633898146676459638308960821416),(1040,2916357),(1043,210013633888335),(1045,8080529691030267969683),(1046,68727597834332),(1047,169328817643545),(1048,71939794188723605458084010),(1051,23891640393),(1056,21475205157),(1058,13135216819544397938756),(1059,7382425638),(1060,208915598762044),(1062,1612345296145539113),(1063,139104396083420),(1066,175930249977901),(1070,70730351788226115544768659),(1071,140754468692156),(1073,1153058409375244457),(1074,8120770596),(1076,210014305083486),(1077,1657386792662171689),(1080,172627285418010),(1082,72846562344937562891083951),(1086,169328347742233),(1087,23892697156),(1088,175930249535536),(1089,169328750534697),(1090,3121246),(1092,9187550532427431878822),(1093,68727597662261),(1095,1040455772025528495),(1096,117661368910023),(1097,8781695141208057520291),(1099,186923151335444),(1100,175929444081696),(1103,1657393389933281360),(1106,1657386792527724585),(1107,999917328065355935),(1109,1711496513744511068),(1111,1004406083547447455),(1113,8523251547150365376681),(1114,1153058409979633848),(1115,210564866211900),(1116,855787295844130979),(1117,71335294344894647226482863),(1118,8781708652557031366857),(1119,9445818464106941358256),(1120,170431751839791),(1121,1067481766225600674),(1123,1067454278904684692),(1124,68726658138185),(1125,1477220814649892889),(1126,196266382622740),(1128,25636511851),(1129,1085496718383702214),(1130,25636462639),(1131,8744603467186022228116),(1132,208915598770235),(1133,1603343594918682665),(1134,120960977658058),(1135,23958790251),(1136,175930249486384),(1138,195720318099492),(1140,20855593854968621271400452),(1141,139101912670395),(1146,131956832125039),(1147,66527366144041),(1148,208915598319661),(1149,208915598368813),(1150,11585825326373825380375),(1151,8523224525002509721750),(1152,8781690634857772146863),(1153,75263159384865386750247058),(1155,1891571774060462139),(1156,812187196989004174504354979865),(1158,1612349146650714147),(1160,1333126515751460872),(1161,56826302738952798155849876),(1163,195720653922377),(1164,25636511791),(1166,16712073328),(1167,131404458803358),(1168,136905372795064),(1169,1040435979809628329),(1170,28253716516),(1172,77380144857964063808143528),(1174,25569361988),(1175,9445818463005819003055),(1176,138554371817629),(1177,195720317935661),(1178,8781690634858913095846),(1180,230905831325756),(1181,1040449724778561682),(1182,195717969125417),(1183,855786744947359891),(1185,1080995317913739438),(1186,105015575634078),(1188,1720400348436365318),(1191,1139540462862434491),(1192,1603413424444457028),(1195,1116991672023973949),(1196,15503605923),(1198,15533212451343568969796),(1199,455616644918155087181943865490),(1200,62266395108709436738035753),(1202,13893099706),(1204,138554573144173),(1206,15503679651),(1207,1711499815500619836),(1211,72544183293560019114901662),(1214,14832853164),(1215,8707723493685574607012),(1217,1135006073419169829),(1218,15503630499),(1220,986394981894971547),(1221,68310876637340193592213667),(1225,1080966177231274096),(1226,102266662002749),(1228,68726859464763),(1229,68725785722939),(1233,990912328102273183),(1234,1053968771004678312),(1235,63472726080060526395751056403349946372),(1237,1135039055815106667),(1238,72544183293560018309496978),(1240,1040455773703495846),(1241,15168135315),(1246,8191345281054673428652),(1247,68311762184652817134010514),(1249,12961514535936590303655315639092953092),(1250,1261060124546637832),(1251,1414199006430928938),(1253,120960977199258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd043aa82f90491 0x926279840707a2 0x36c0d281ed12f9 0x95412582490e46) (w 0x16d40e780cb0206 0x14cc22382850066 0x614112806900da 0x75424e40db807e)) (q (w 0x6940f681cf92fa 0x247c4a28461117e 0xcc32985b501b6 0x1a42998447050a) (w 0x36e01f8185044a 0x194124c97d1379 0x25140b5814f089e 0x36c14081a90356))) (q (q (w 0x194c0c28069044a 0x14cc22382850066 0x7b40aa40db807e 0x1c8c0de81a50476) (w 0x14cc20184f309ea 0xfe41fb84470b6a 0x100c279416b844a 0xcc0b5891f030b)) (q (w 0xfdc1fc864d044a 0x194c223828501b6 0x13ca0b5c03f0a66 0xa040d48403041e) (w 0xfe4326822502d6 0xa1401980db07ee 0x36e01f8533088e 0x131a0b5c7cf0c55)))) (q (q (q (w 0x1b4a0d5c06b0b56 0xa720dec69112c2 0x89603e81dd03ce 0xf6c31082bd0e29) (w 0x24a4250839106ce 0x14cc1b6864d074a 0x16d406d83c90eba 0xa1c2864255807e)) (q (w 0xfc29983c904aa 0x7b4141425581b6 0x18642e0849d1262 0x9f611788bf09da) (w 0x24c44be80970895 0xe941c684b9026a 0x89413e81ab0c9a 0x8bc06d85b5089e))) (q (q (w 0xfc29982550bea 0x207c0f181ce812f 0x24a41d486190546 0x186409c41cf845e) (w 0x112403181a112fa 0x131c226811f0452 0xbac03580d1039e 0x14cc12a8193012e)) (q (w 0x25e06d803f0b6a 0x6861fb83f90c99 0x13c40c0819b1171 0x2b41d28271026a) (w 0xf241b682250c9a 0x73e2278533046a 0x113c06883c9015d 0x36c01f81a1039e))))) (q (q (q (q (w 0x78e22d824a815f 0x4c00583270731 0x123a114c8c3017a 0x1a4400686d302d6) (w 0x95615e862082d7 0x1c04393884d0ea9 0xc3c19585ef0f7e 0x5ae1e6816b0732)) (q (w 0x5ac09ac3c90269 0xa74150823b02d7 0xbd449882df0452 0x113c29984f103c6) (w 0x193213ec5810342 0xbd213ec27d074a 0x8ec41882a102d6 0x13a40f3822503ba))) (q (q (w 0x2bc13e807d03d2 0x25c29981cf0b02 0x16d406d81a1089e 0x4cc0c040af807e) (w 0xf243e380ad04e2 0x1efc0b04133846a 0x12e417a832b0bde 0x6ac0998581037a)) (q (w 0x68422780af0942 0x2be01f85b501b6 0xe643e382fd064d 0x10c1518509079a) (w 0x24c411482df0087 0xdb41e4823503c6 0x10a099c3a50b6a 0x1f40f3805103ba)))) (q (q (q (w 0x19341d2813309e2 0x14cc11a83c906da 0x78c40882f48087 0x142427883db08da) (w 0x3444e541338a66 0x2bc175840702c3 0xfc0d080970086 0x23243ab416b81b6)) (q (w 0xa8c27b846705ea 0x25f40f481e703ba 0x5ac284813307b6 0x160417580d1020a) (w 0x36c0d080970086 0x10e057803f0b6a 0x4bc0f882a70c41 0x142c136864b0252))) (q (q (w 0xf8c4be811d015a 0xe4425c836707b6 0xf241b6875d0c9a 0x13842508533046a) (w 0x25c02184d909c6 0xfc2da80db0342 0x15f42138062823b 0x11341f383c90132)) (q (w 0x1ac08284c70a12 0x10c270811d05d6 0xfc0d08097015e 0x1f1c09680f08087) (w 0xf241b782770d5e 0x4e40314099845e 0x13c40ad82eb00fa 0x21c0f186190b82)))))) (q (q (q (q (q (w 0x2f44d1407d823e 0xa9427882cb12fa 0x8bc112880503c2 0x5344af40af81a2) (w 0xf24285885d1206 0x14241f183e712fa 0x14cc03580af020a 0x7b448140af845e)) (q (w 0xf8c1f3897d017b 0x113c112813509e2 0x14cc03e80af05d6 0x2174141407d845e) (w 0xf9c4be813b0376 0x8bc06881610546 0xea41d2864d0c32 0x2640d0809700fa))) (q (q (w 0x1f601f80db0086 0x1864031813912f9 0x47c04386830a12 0x6ac19284c7020a) (w 0x136417b84e100d6 0x186428c8902815f 0x113c09a83e307ce 0x1f427080af05d6)) (q (w 0x25c021822f0132 0x36c01f85330342 0x1f606582de8087 0x80414e82a509da) (w 0x113c0568271040e 0x14cc11a83c905c2 0x4d204bc0690b6a 0x14cc279822312fa)))) (q (q (q (w 0xca43418064815f 0xb7c45c818281e3 0x15c11184ed0426 0x101c09083d30196) (w 0xea404b85b50a66 0x106422240af815e 0x1a0c246806502ae 0x672082c06900da)) (q (w 0x257432086350f0e 0x78c17a811d860e 0x80c276812188da 0x14cc04b8581015e) (w 0x10c06d803f0b6a 0xa7411a8182812f 0x13c4109819b1172 0x4d44be81b50446))) (q (q (w 0x17cc19540af8a66 0x1d1428b86350253 0xa741e882a707b6 0x81c0bb841b05fe) (w 0x1d7405682710f8e 0x1a406d82350792 0xfc2da844f0086 0x2bc19c80f1134a)) (q (w 0xc9406d803f089e 0x2be04b804300da 0x4861708121125d 0x1a0c03284070f4d) (w 0x1b41928069037e 0x1ab4072871a825b 0x16e423986b70cf2 0x4b417a8129023a))))) (q (q (q (q (w 0x1604090833909ce 0x14cc04b80af05c2 0x10c06d803f0b6a 0x2be11a826a812f) (w 0xc34065893f01e1 0x26fa08ec48b0496 0xa7433d84f70476 0x127416f836906e2)) (q (w 0x7fc111811d1262 0x3c2090c4f309d6 0x474181801701a6 0x13c200bc1c1010e) (w 0x80414e82a500fa 0xa40878271040e 0x16d429982350792 0x14a409486408053))) (q (q (w 0x5c014858105ea 0xfc2da85330242 0x10c036832501b6 0x25c201809707e2) (w 0x1f645b85288053 0x412078c5330309 0xbd2082c087061a 0xa9c33d81050656)) (q (w 0x1b4192846d0a2a 0x18fc2f987f90cde 0x160407885290c82 0xb84101820d0412) (w 0x16d404b83f10052 0xa602180db007e 0xbd409486410a4d 0x84410780af0b02)))) (q (q (q (w 0xa425084bb0416 0x10c06d803f0b6a 0x7fc08e89a48053 0xc9429984f309d6) (w 0x4ec141409780da 0x201414e80cb01a6 0xea404b40af845e 0x269204bc0af0c32)) (q (w 0x1b41928097002e 0x19ec02880bc802f 0x22fc276861906ea 0x186433d8064812f) (w 0x137c08f8087082e 0x2be1e48102810f 0x82404b80871349 0x26402180170406))) (q (q (w 0xfc29980db0052 0x5c25d89a4802f 0x36c02180290132 0x5e27d80b1007e) (w 0x192014c23d1055 0xfe048867b0476 0x1de4386830b0ee9 0x247c09b82ea8087)) (q (w 0xef41e28016810f 0x1541f181d4802f 0x26629c863e812f 0x10ba058c53308c5) (w 0x10ba05ec391071e 0xe7206dc4330e46 0xc5c2144105898a 0x10bc10784c4821f))))))) (q (q (q (q (q (q (w 0x23943a5411d8866 0x48618e8784823f 0x34406d82fb0071 0x10ca094c3d107a6) (w 0x9fa096c0370072 0x84426241338946 0x1b343db8430826b 0x50442e413781b6)) (q (w 0x18a0a0c0d30f4e 0x1a320a6c44d1366 0x4b41a9800d0986 0x25c0a68137089e) (w 0x1a320abc10b002e 0x520adc30506a6 0x3434881cb099e 0x128426186c30f26))) (q (q (w 0x66c011415b82b6 0x56c3d381390012 0x25c292865d029a 0x5c0ab84410216) (w 0x8ec4ac8016812f 0x149a04bc0970273 0x128c3a5414d8e12 0x1074183874d02af)) (q (w 0x7c414c84f882b7 0x8040b9849702a6 0x5860da80690cba 0x1c4a0b5c6210eb9) (w 0xaf438e871b122e 0x1d7428986350be6 0x12841ed865d02d6 0x42c4b480170862)))) (q (q (q (w 0x25f419d83d902c2 0xe409482fb062e 0x5c08e81411276 0x53208ec0970216) (w 0x145c31a85f302b6 0x8d43d783db0086 0x10fc22082a709f2 0x5c32e809712d2)) (q (w 0x25fc150414d8216 0xbec4be8105036a 0x42c24b83d907a6 0x26b4220865d02a6) (w 0xbec44741058282 0x5864de83d103e2 0x134c20e830702ad 0x18dc30b86350be6))) (q (q (w 0x238438e41578a26 0x18e410a854f02ae 0xf6c4be851303e2 0x34414d897702c2) (w 0x13e411a8043020a 0x125c4b4843f029a 0x474220865d02a6 0x5c04b8141135a)) (q (w 0x19dc08f40978216 0x47631a85f3020b 0x119a04bc139012d 0x12dc29281bb091a) (w 0x954423870e823f 0x56427c82350eba 0x197421784330942 0x4a41ed83bd0216))))) (q (q (q (q (w 0x25c21c811f0282 0x101c3d0414d802e 0x54e29984390446 0x54c19d82fb0299) (w 0x50409682490252 0x5c04b8439023e 0x2c06885628253 0x47c094801302f2)) (q (w 0x25e00b80970872 0x1304121897d07a1 0xf14186411f86a2 0x34c033831d0602) (w 0x2f41e883d907c6 0x1bfa094c017012e 0x107408283070286 0x10c28986350be6))) (q (q (w 0xb4c27c410592d2 0x4a424b82f70242 0x5c04b811f0216 0x25a404c411f8272) (w 0x26433b871a8133 0x155429386410be6 0x25a408e87868133 0x2660218099102e)) (q (w 0x25f420780af07a9 0x2f427984eb03d2 0x10e429984bd074a 0x25e00b8097023e) (w 0x10d413184090a19 0x4160828816815f 0x4143e485131305 0x10fc21687c30132)))) (q (q (q (w 0xe441c780af0882 0x1e9c1ec82eb07b6 0x1b403380d3089e 0x25a420a841300d6) (w 0x42c00b80970822 0x185443586908133 0x13c1cd87f50882 0x18c00a8633098a)) (q (w 0x2640a086d900ca 0x42c4b484150826 0x13e00b80970822 0xbac13182650921) (w 0x12f41d2844f1252 0x10e4035806d00ce 0x12841d040998a66 0x1b6401b8633086a))) (q (q (w 0x104c04c81410646 0x14340858411082a 0x14cc21c83c5077a 0xde00b8097009e) (w 0x110427c87c70261 0x26c41c98397085e 0x13e01b801700da 0x14a431f87f90b79)) (q (w 0x25a432e83f10eba 0x10c204bc03707ea 0x10c204cc2070416 0x4b2057c2050402) (w 0x4161fc836b0012 0x11ac01483530071 0x41404b84c30382 0xdc1fc80db026e)))))) (q (q (q (q (q (w 0xa9201cc017009e 0x1f4021409789a2 0x22144b4878680fb 0xc2c37d40438086) (w 0xfc4021871d0e36 0x5c01c84410cba 0x72c2674043806e 0x1e4c34880150942)) (q (w 0xdac00486c30da2 0xdcc01f410587f2 0x70423583cf06a6 0x10c08280230986) (w 0x110432e804f006e 0x5c4b680170072 0xa641a383d68073 0x14bc1f2885f11d6))) (q (q (w 0x5c4d984f9135a 0xe401b83f9009a 0x10ba01cc01712da 0x3c201fc393072e) (w 0xfc00684bf015e 0x26401440438872 0x4dc021812d0012 0xdc1fc8439007e)) (q (w 0x2a021c0170072 0xfc021817907f2 0xdc00b80390872 0x10e0bc800a8073) (w 0x1a4031823d012d 0x82c0148064809b 0x81c014404f9286 0x13c1cd843500ca)))) (q (q (q (w 0x1b3409a8434809f 0xfdc1e28323009e 0x1054209803707ea 0x13e00b80390822) (w 0x1b642e784210029 0x198200ac4150826 0x14bc1f288eb0f62 0x25c4b4807c812f)) (q (w 0xe420883f1054e 0x240488037002e 0x13dc1f8801501a6 0x5c02784410072) (w 0x193200ac03707ee 0xfdc20a841300ca 0x5c01b803907ea 0xa40ff87a0809f))) (q (q (w 0xfdc043804f0012 0x5421c84030a66 0x10d2014c017006e 0x68419184bf02fa) (w 0xdc1fa83f7078a 0x5421c80390826 0x13200ac029002e 0x104400a80d10222)) (q (w 0xdc01c8413082a 0x130c2354015802e 0x2f417d80da8053 0xe629780ee806f) (w 0x5d413d878b1165 0x1f626184b4809f 0x1dea043c2fb0d4d 0x1cf204bc77308e6))))) (q (q (q (q (w 0x105403140ef9092 0x2ac1dc40f18826 0xc3c196852a820b 0x104c20a80648217) (w 0x195400188d6823b 0xe3c17d8562823f 0xaac29e412187b2 0x4b648b87348253)) (q (w 0x1cf2098c3070e9d 0x11c4269412d825a 0x77c0e34135843a 0x4be097817e826f) (w 0x45209cc2fb0645 0x1a7427641158902 0x17cc48b4141891a 0x1e7431a87070dfe))) (q (q (w 0x128c327414d91b2 0xe1f6800282a7 0x55e297851d0a36 0x5860a5816d034d) (w 0xbb417782171385 0x5de05e835482d7 0x5e62088441009d 0x1e820c0c2bd04a5)) (q (w 0x169c12d4183815e 0x67625e8928830b 0x1d820d5c3070ea1 0x1cca0dac76708e6) (w 0x3bc3a141bd8f82 0x3be3fc856b0522 0x1dfa0e3c25b0b4a 0x1c9439981bd060e)))) (q (q (q (w 0x3bc06241cb8e5a 0x71c0ac84350942 0xfe42b140ef8396 0x12f425f87530c9a) (w 0x100c2b18752838f 0x5fc03682010f42 0x3bc05f81c7086a 0x218c1e288d30326)) (q (w 0x3be21c83bd0a66 0x3bc39b82af0eb9 0x3be15c8985077a 0xef407780150ea5) (w 0xe2c036819c81df 0x42448f406d8646 0x3ba0cec2a3053a 0x218c1de83c500da))) (q (q (w 0x1cca036c4390a66 0xef43a940ef8cb2 0x13b42368514838f 0x1cdc0578635055e) (w 0x10c40ac817f030a 0x61607781ca815f 0x2bc250835f0ead 0x540c2875d0e6e)) (q (w 0x218c0c983bd038e 0x1b42098013078a 0x11aa057c4390a66 0x12dc218817f0132) (w 0x104c2d482fb015e 0x64c431806d0026 0x4e15c84390a66 0x3c408e80670735)))))))) (q (q (q (q (q (q (q (w 0xab4094406d882a 0x3c64928938815f 0x136a094c1f51101 0x1932028c0510376) (w 0x13f4198417f877a 0xd4326417f82fe 0xfc4005800d0012 0x5fc30e87db0a52)) (q (w 0x2e04e825e8013 0x144a006c1150a79 0x1d2a01ac3dd08f2 0x220c381409d88de) (w 0x147c1f783b2822b 0xf6c43f851a82ff 0x1fb42978307112e 0x1f9c2ce87a5011e))) (q (q (w 0x5fc153882f0b3e 0x11042bd41858a5e 0x104403c41938872 0x12fc25e800880f3) (w 0x21f43f0893c8397 0x10f403c41cf8286 0x19400441d582ea 0x1dda031c06300ce)) (q (w 0x44445340658946 0x1304261800880cf 0xfe01f80da83bb 0x36e3bd89990e81) (w 0xbaa074c1c301d1 0x77e151829d0212 0x320f0c22f0545 0x16e431a885500de)))) (q (q (q (w 0x12e425d8008801b 0x7a611e806283c7 0x7b6118823300c5 0x150c0bf819b02ad) (w 0x5fe239870682af 0x6bc2c7858b06ad 0x79c20384f48337 0x147407a83ed00ae)) (q (w 0x91a07ac52d0a36 0x79e07a84950912 0xda044c08900c5 0x104c1aa41f18826) (w 0x100c1fb818307ae 0x122401c80170342 0x147c07685450926 0xef407a818903ce))) (q (q (w 0xe61de87530a5a 0x71c01c8439002d 0x3b60b787d28073 0xda07ac1970edd) (w 0x131416c8069023a 0xc7c35340378722 0x21c0368176823b 0xa440964037806e)) (q (w 0x190431f85f30ad6 0xa9c46e87590a52 0xf5c05f82e707e2 0x146c28f81ef05ae) (w 0x14bc1e28039002a 0x7ac1e9403987ca 0xe411984050812 0x5c2208863002a))))) (q (q (q (q (w 0xd1c01b406d8502 0xcc407806307a2 0x4c20283c50812 0xa0400b844110c6) (w 0x23c34c403780da 0x10c40cc84f280db 0x1d5c4838736810f 0x23c41786990b36)) (q (w 0x1c543ae86ef057a 0x5560f28154825b 0xdc00a80390259 0xbc40aa87f6806f) (w 0xf241de8036825b 0x110413d812c806f 0x5560e58434825b 0xc620bbc1b90a25))) (q (q (w 0x7a20c1c0090982 0x32403141898476 0x1a8406780628193 0x60e03e8182832f) (w 0x1bd20ccc3e90f99 0x1de41e4871d05ba 0x68633e86b10db6 0x2b20dcc3c90de9)) (q (w 0x3c06b40ad801e 0x4600880d6801f 0x18a06bc23900c5 0x24c03140d381a6) (w 0x29e05380628127 0x18a066c0cd00c5 0x8dc06b4063818e 0x13206bc77d018f)))) (q (q (q (w 0x11fc499404d819a 0x7a613089a683cf 0x7ae1c381f70ac9 0x13e20fac13d0049) (w 0x35c0bc41ff83da 0x2b608680ac82f3 0x8dc11680330259 0x110402781790792)) (q (w 0x4b61de8736809f 0xf20bcc4b10621 0xd741db8337011e 0x14dc2a9855906c6) (w 0x20dc0a18145027a 0x9a2100c3070fb2 0x12c41c142058f16 0x11cc3794209904e))) (q (q (w 0x83e239874a8417 0x1da2109c4730ead 0x11cc24286d703d2 0x11cc242855a842b) (w 0x2a402180a6843b 0x1da2111c31f0642 0x1f3404b422588e6 0x72c43a80088453)) (q (w 0xbb410b821c8463 0x83c1dd82128467 0x8a625082288473 0x8a411dc3bd0425) (w 0x163448042298a1e 0x5d421a423d82fa 0xd340da4243887a 0x104c48080090bc2)))))) (q (q (q (q (q (w 0x143c1bf80a9014e 0x22123c6b30452 0x8f4124c3fb07fa 0x8f611482470772) (w 0xfec33782030011 0x10da033c0670772 0xdfc05382670826 0x1acc114823d00ce)) (q (w 0x1f4404b406788da 0x8c420684ec847b 0x16cc10e42318642 0x22ac403851106c6) (w 0x1a3c3fc87db0a9e 0x13fc30f861d0c52 0x91c21c8096848f 0x80c11886b30a1e))) (q (q (w 0x11b403481f305c2 0x8a603382290d66 0x42408881210369 0x143c19082290012) (w 0x17941f9410980ce 0x1f6c2b888070a52 0x140405b861d005a 0xefc1de820b012e)) (q (w 0x22c07b82590a1e 0xd8c119402d8112 0x1fe4455868f0a22 0x3dc314854f0c3e) (w 0x13fc30e87db100e 0x2a4138817502fe 0x19c18f80c70212 0xb2045c50f012e)))) (q (q (q (w 0xe8c11c808b019a 0x2a4138817502fe 0x19c18f80c70212 0x38410e402d877a) (w 0x14a405c835d138a 0x1f6c2f68335100e 0x189430e86270b8e 0x5fc01d84ff016e)) (q (w 0x10e421e820b012e 0x7cc04d82230146 0xb40bd800904e2 0xc3c11c86b30a1e) (w 0x19c18f80c70642 0x872016c2130212 0x1e3c4038483065e 0xb40de85050c3a))) (q (q (w 0x18743c781650a1e 0x143c01681bd0a0a 0x19e0a382f2805b 0x1412016c7ef0059) (w 0xb6016808b8d1e 0xb404dc23b012d 0x2de112802d8a1e 0x2dc01786470429)) (q (w 0x198c28b40e1805a 0x14a404a82f28213 0x7a402f8593022e 0x1acc26486d70a7a) (w 0x1f6c30f86470906 0x153c31385ed0c3a 0x17fc0bc802f0c52 0x8ec04b85070c4a))))) (q (q (q (q (w 0x8f204ac0b70a1e 0x179a090c50f0476 0x153c09080750b66 0x144402f802f0c52) (w 0x17fc0bc861d0fb6 0x25c05b84fd0c4a 0x82a017c50f0476 0xb043c68095077e)) (q (w 0x1fe4017851703b6 0x13f430e87db0c3e 0x143c11d80970426 0x1e44033402f816e) (w 0xbcc250802680cf 0x82407087910a4e 0x187c05b846d0116 0x18743ed86250bfe))) (q (q (w 0xeac27e86290a9e 0x9e017820f0d66 0x143c01380010369 0x143c04d84fb005a) (w 0x153c4ca856e8003 0x264c2bd86fb0c72 0x1b9423d88d9025a 0x1d32013c993025a)) (q (w 0x8441e0402d829a 0x1de41cf8774805f 0x22e1de871480eb 0x17b429489c50bcd) (w 0x141c30e86270fb6 0x12b41dd87130076 0x1b0434a871b095e 0x25638a871f0df6)))) (q (q (q (w 0x1c443c180af02d5 0xccc0c4837d06b6 0x10dc187831f066a 0x230410c819502b2) (w 0x171c3c7854f04b6 0x189430e86290b0e 0x197c34a803b0a0e 0x1c4a04dc4a10d82)) (q (w 0x13e404d80af8776 0x1f3437480950822 0x22c38f86fb0e1e 0x23dc38c40958e2a) (w 0x1bec045871f012a 0x204c27740958e1e 0x110c40c40998132 0x2de22187f68137))) (q (q (w 0x1d5a070c4b708cd 0x128c48e4121877a 0xb8400441218242 0x10c20a3c29d05c6) (w 0xa740ce81df041a 0x26604c8466829b 0x43e116810f03d9 0x182a0b5c8990e01)) (q (w 0x17f20bdc4830f02 0x18fa0afc15f0966 0x108a0bfc5270ad2 0x8c0044195876a) (w 0x6d61d88244833b 0x6e2027c411009d 0x16641598789105e 0x2c437841b98ff2))))))) (q (q (q (q (q (q (w 0x382058c599022a 0x20bc05880170822 0x6e400085990566 0x1e1c23689c7035a) (w 0x1b9a058c56b0ff2 0x38615982450d16 0xacc28b85990369 0xefc3ad41158ff2)) (q (w 0x6e63eb8506836b 0x155a0dec45f09f1 0xe1418941db8822 0x576486815d0856) (w 0x13f4314854f0d6d 0x18e03180568417 0x1b3c10583bd0dbd 0x7e409c868c8417))) (q (q (w 0x77a0fcc411085e 0x1a6034806b028e 0x334061834900ad 0x1a8a035c1c30376) (w 0x159c34f40c3877a 0x18942e380310776 0x30c35a84ff0056 0x37c07e402b8d46)) (q (w 0x60a018c28f052e 0x9a2061c4430822 0x1562056c26d015a 0x82c29e40cd8416) (w 0x3f6105855c81bf 0x1582025c20b0095 0x82c02d41838416 0x82c2af405b8056)))) (q (q (q (w 0xac2b241c38056 0x82c3c1420d8416 0xac29f420f8056 0x85601585368427) (w 0x8210cc02b0a75 0x1a010c02b0416 0x1da003c02b0416 0x82c0b140778056)) (q (w 0x82c01580e482c7 0x82c01585ca81cb 0x82c015819e843b 0x82c01585e6833f) (w 0x76015801c8447 0x60207cc20b01f1 0x23a20c0c02b0416 0x32112c02b0416))) (q (q (w 0xac0f4400d8416 0xac0f541e98416 0x82c4a441eb8416 0x82c10042298056) (w 0xac3ca42018056 0x1943b9402b8416 0x82e000851280cb 0x192118c6190121)) (q (w 0x8dc05640658242 0x7ae0f580cc815b 0xe2a180030765 0x83a119c9190451) (w 0x440494237894e 0x1a404180eb001e 0x944127813b03c2 0x1524072400f845e))))) (q (q (q (q (w 0x1d92034c5010023 0x2422075c1c70fa2 0xeec289874706ba 0xbcc025811b07ba) (w 0x17c2bc85c30436 0x88c2f585e5042e 0x1d4c33880eb07e6 0x18743ed86250b8e)) (q (w 0x1fe403786290a9e 0x71c3b285010c3e 0x1404130861e81d7 0x6ca08dc1c70eca) (w 0x6340c5812708aa 0x8541df86f1138a 0x189c2f686250a26 0x15b4179852700b2))) (q (q (w 0xbbc157811b019a 0x18743ed85290f22 0x187c3fc806f0ea6 0x18a42a7821b0ce2) (w 0x49e0e387650a02 0x652007c275001d 0x1bc44e280b5031a 0x17c40c38729001e)) (q (w 0x1c5c28886270bda 0x14a4080854901ca 0xabc39c82a705e6 0x1f6c093879105de) (w 0x153c338861f0c3a 0x71c3b285010c52 0x1f6c294810104ba 0x1d94280861d0f1e)))) (q (q (q (w 0x6a2007c0eb038e 0x165205ac1a703ca 0xd2c1e840eb8306 0x81c09741278392) (w 0x4ee02585d6825f 0x13e00b804f006d 0x6161e481850ddd 0x6120c5c017038d)) (q (w 0xe40e34185877a 0x6161ca81850073 0x22c29781570071 0x83a01cc395030a) (w 0x2482060c0c10aea 0x254143857b0326 0x5c00a8037025a 0x222204ac3c9038e))) (q (q (w 0x1b20abc4a102b2 0x15ea036c6eb08f6 0x1b412d852702ae 0x4b405885a50c7e) (w 0x71c00b80150822 0x2541e4850f0342 0x1fc1c5406d8116 0x504043897d0806)) (q (w 0x22d425b88d3050e 0x71c00b84110872 0x1b429983c9077a 0x882036c3c5012a) (w 0x234c0a081910f8a 0x1fe20884b700f2 0x13e036804f038d 0x13c0e38015004d)))))) (q (q (q (q (q (w 0x20dc38940278a1e 0x18d42f9859b01c2 0xef403f800111b2 0x5c00a8439025a) (w 0x14cc32983c9078a 0x9e0e3802700da 0x4e01380130315 0x49c0fc40278eb2)) (q (w 0x14a41f887010882 0x27c2db863f0d96 0xf14287817f0942 0x4b400b80270026) (w 0x4842b94017802a 0x5409680170002 0x5e1de81c70026 0xb2013c63511b1))) (q (q (w 0x9c2f9841d060e 0xdc00981210002 0x71c00a812d0822 0x4e1e280170316) (w 0x1eaa00ac0bd0271 0xafc0664017860e 0x132c1be8515041a 0x19c41ee80de804f)) (q (w 0xde208865c805b 0x13ba027c22d0f45 0xc6c1dc406d896e 0x17c43fc817680ff) (w 0x302045c47b010f 0x21c40fd80ff01ba 0x166c2b58245051e 0x25615485b90b6e)))) (q (q (q (w 0x1e4404fc1f70445 0x201c04a82ef05da 0x1d943f785270a52 0x5a204ac2a9038e) (w 0x199c12d40b18cce 0x30610481e8817b 0x37627e808b0c3d 0x18a070c001106d)) (q (w 0x1ac0048345069e 0x22031c1c10376 0x1ae1088111072e 0x25604a85b50e71) (w 0x1a2088c4110f8d 0x4860e387650ce2 0x49e0e387df0ec9 0x187c2cc83b100e1))) (q (q (w 0x1d9a038c5011116 0x2563b18121012a 0x145c349802d00ed 0xb6177851505da) (w 0x164c1f9805900cd 0x46c06680df0b46 0x201c2948671001e 0x153c037802d057e)) (q (w 0x1fe430e87db0c52 0x71c3b285010c3e 0x3c15c8766801f 0x3e3b180950e2e) (w 0x13f430f85f10cd1 0x1660e38765005b 0x8cc07f84a10525 0x1ce415385290a4e))))) (q (q (q (q (w 0x15ac02c82c70a46 0x245c3b0861d0fb6 0x1d9427e861f0be2 0xa02cc00f038e) (w 0x104402c83ef0812 0x187c2f889170ec2 0x1d4c1dd874709fa 0xe00781c70eca)) (q (w 0x3c0e380dd0ec9 0x3a001c0030ece 0xe001875f024e 0x802007c79105e5) (w 0x171c30f87e30be2 0x19c402cc4ff0c4a 0x1d943a380030e2e 0x166415d4067838e))) (q (q (w 0x19c03bc4ff0c3e 0xc38b81c70eca 0xc1dd87528007 0x19e19081548007) (w 0x134053815104e1 0x1f1c3d184150826 0x1064344404d846a 0x77c1c88146812b)) (q (w 0x37645d846908ce 0x4da08dc12d0e81 0x4c01c41218256 0xe604e874c8027) (w 0x18e233806308c9 0x262a00ac015085d 0x4c228409d8296 0x4ae009876c824f)))) (q (q (q (w 0x1c7a096c0130ded 0x4c1e541378026 0x506009875a8273 0x1dea0a8c0130e9d) (w 0x4c3bb41558026 0x5fe009873082af 0x1a020c2c0130ee5 0x4c385418b8026)) (q (w 0x64e0098534831b 0x1a5a0cac0130511 0x4c4ab41a18026 0x2ce00980b2834f) (w 0x25a0d4c0130f71 0x4c09840978026 0x36e00980da8263 0x6a0d9c0130369))) (q (q (w 0x8ac45940138026 0x5d406b80b7016a 0x2d61ec80028037 0xc7c49a806b0771) (w 0x23fc13784f7018e 0xf54001406b82ea 0x6d61e88002816f 0x6e02084430035)) (q (w 0x3b2020c0a300d5 0x15040c5406b882a 0x10613c80408147 0x1f2014c4110051) (w 0x9cc0b0407d8822 0x51e11a814681db 0x5020b0c4131269 0x7c11241c789fe))))))))) (q (q (q (q (q (q (q (q (w 0x6de0db8154803f 0xa0ccc19902a9 0xd4c00141c98696 0x7e61ff800283cb) (w 0xa0fdc3510005 0xf94001420787c6 0x86e1f38002842f 0xa110c3f50005)) (q (w 0xfe4001422587ee 0x8e620080028457 0xa068c0d10005 0xf3c00140cb8196) (w 0x8f61e680028477 0xa064c0c90005 0x262400140d381a6 0x91e1e98002848b))) (q (q (w 0x18a001c3d70005 0x15408f4063812a 0x10f40ba806680ab 0x614237815680cf) (w 0x10c0b080a6823f 0x5d44b280a9005e 0xbe4918815087a 0x23c15d80050055)) (q (w 0x78404881208087 0x94e1a081b48243 0x94412780830241 0x94605f8246849f) (w 0x91a12ac217058d 0x15a12cc0d10456 0xc02103c2070436 0x25a12fc413063e)))) (q (q (q (w 0x25c236884f042e 0x98e0698246812f 0x47a132c2170369 0x7240da4097812e) (w 0x7ec11281b4823f 0x19cc10381b484cf 0x32c1234015802a 0x7ec232426980ae)) (q (w 0x946128829084d7 0x1194137c1c900ad 0x1044260826a84eb 0x8de254823684d7) (w 0x13dc20b80d30545 0x9ee20a889284ef 0x59e25981670b61 0x9f60f2841708c9))) (q (q (w 0x32c13e833f01a5 0xa060fd81b484ff 0x6d412387b105a9 0x7be28d851f03de) (w 0x68c086820305d1 0x33e0b680cf04da 0x33a056c16d0159 0x632067c22d0296)) (q (w 0x23443ac416d8616 0x9e400d42038eae 0x9fc06881e28037 0x29c40683b883c7) (w 0x13420982e105c6 0x1363e384150f8e 0x2344116c8370e95 0xc1c4a8426d87d6))))) (q (q (q (q (w 0x187c2f8826d0072 0x50427e861d0fb6 0x1d3401682548073 0x67c15d80f8805b) (w 0xc1c36e81f508ea 0x1f8c2f887710cfa 0x1d34280861f0b32 0xb6287802d0e3a)) (q (w 0x126c02a83bf0105 0x9540da824706d2 0x8bc01c8221042e 0x13fc31e861c8073) (w 0x162016c02d00ab 0x19e401c871b00ee 0x1072016c02d0e96 0xe604b813111be))) (q (q (w 0xb6016818502ae 0xa5a03bc22104c9 0x1154257822901fe 0x15ac3ed83eb0a4e) (w 0x1f4430f861d0be2 0xb40ab873f09fa 0xb402a8038805b 0xbcc2668836805b)) (q (w 0x8cc02ac7910073 0x153c30f85f10a4e 0x13f430e87db0c52 0xb43a58771030a) (w 0x18743ed8228805b 0x23ac02942558a02 0x1dc12381c90196 0xb43ac8221042e)))) (q (q (q (w 0x2304080825480a7 0x1e3c3e8872f04ba 0x13f430e87db0a4e 0x214027871c84db) (w 0x149c02f81f70ed6 0x195406381bc810b 0xbbc0e481e5056a 0x95407d821700ee)) (q (w 0x153c3e88759010a 0x13f430e87db0c52 0xb4029873f04da 0x98c06580e880a7) (w 0x7240f288eb00ae 0x88402bc21704ca 0x704170828a810b 0x15c11582250012))) (q (q (w 0x9d20dec051046a 0x12a411441f78176 0x13f430e87db046b 0x7040f0871484ab) (w 0xb44065800900b2 0x15c0fb822501b2 0x19b43aa841100a2 0xcbc393405981ee)) (q (w 0x1e3c3ed825501b3 0x1d220fbc4fd0c3a 0x16602c81bd0822 0x3fc438804f0e29) (w 0x16439b87550a52 0x15ac25284a104aa 0x13f430e87db0c3e 0x166016805303ee)))))) (q (q (q (q (q (w 0x153c30f85f100a9 0x15630e87db0c52 0x153c30f85f10071 0x97439240398c52) (w 0x1e3c294810100aa 0x1d2202ac61d0fb6 0x15406380390f46 0x8d403b81e50f22)) (q (w 0x129427e861d0fb6 0xe6029802d00b2 0x2dc0e4845d129d 0x130c260800901a2) (w 0x14c028805680a7 0x1f32028c2170822 0x8ac00440398072 0x146110805080a7))) (q (q (w 0x85c03b81c90ca9 0x15e01c814080ab 0x2ea028c02d00a2 0x261412381e50192) (w 0x85c03b822100aa 0x4b202cc02d00ae 0x16bc2cd882f077e 0x88412380bf10e2)) (q (w 0x16409b82a9042e 0x15c01c80510236 0x1662a5841c80a3 0x15205dc4a508da) (w 0x19042f9841d08da 0x15c098802d0a4e 0x1440958157094a 0x8440df40558072)))) (q (q (q (w 0x240698189053a 0x79416781bb01a2 0x21411082470502 0x46c05d821700ee) (w 0x88412380bf074e 0x129402a8137042e 0x55c01680510256 0xb602b80390262)) (q (w 0x13fc30e87db0405 0xeec01640398282 0x11fc02140398072 0x26c0b5404388fa) (w 0x153c11480d90f22 0x13fc30e86290f1e 0x13fc3ee84a90942 0xe401684110eb2))) (q (q (w 0xe60a087cd11ea 0x110c0ba80d70409 0x74c17740518822 0xeec01c405585e6) (w 0x85c0f7402d805a 0xb429483f10a62 0xe6280861d0fb6 0x33202bc22103dd)) (q (w 0xac401540778dba 0x502015c4750dba 0x85c29880570072 0x17c441b402d805a) (w 0x15e051865e8073 0x21623b8841083d 0xbba03bc47500ed 0x1ef40ae409b82c6))))) (q (q (q (q (w 0x33400385bf042a 0x18942ff861f0be2 0x1dc0fa8214800f 0xc2424340778be2) (w 0x7430385bb0fb2 0x654127401d842a 0x39c07c40a3845e 0x1bec46587128177)) (q (w 0x20dc39a40bf8dd2 0x35e22188bc81a7 0xa0412380d10011 0x2940f280b481b3) (w 0x1ac03f80c30156 0x1fe1ed824680d7 0xfa061c24901b1 0x1ac221831b0472))) (q (q (w 0x7d4015403f8822 0x140c30f85f10b32 0x1ae03b822c8057 0x4203bc02d0eb9) (w 0x1dc31385ed0032 0x460a087150a02 0x166404780050429 0x1c8207cc5010c3e)) (q (w 0xc52070c02d01c2 0x9341bc85d30b7e 0x57637d80bf0372 0x171c24c80e103aa) (w 0x13f430f86250be2 0x1c843748713060e 0x441dd84250992 0x884026416b805a)))) (q (q (q (w 0x1a143ba802b0e86 0x3e4066402b805a 0x17b411680350032 0xb0c16285f10ff2) (w 0x1404311861f0c4e 0x5c37640198002 0xeec01580010032 0x1d4449e870c802f)) (q (w 0x92015c02d0033 0x17c401581150dfa 0x754281861f0222 0x440b583bb002e) (w 0x9607080ae802f 0xc1c374842502b9 0x56412d402b8e26 0x1264015843d00f2))) (q (q (w 0x1e3c01281db0e26 0x189430e85f10b8e 0x1c8438785010c3e 0xb400b80110992) (w 0x225c05d882e802f 0x1f8c2cc84750dba 0x1d44280861f0be2 0x1dd437c808f0776)) (q (w 0x1aa012c02d0d0a 0x187c16285f10776 0x402b85010c46 0x9600b8011004a) (w 0xedc406824500fd 0x1f8c469811d0492 0x187c21e807d04f6 0x23c0e785010e1a))))))) (q (q (q (q (q (q (w 0x12dc37c81ab0ea2 0xeda015c02d03b6 0x85401080cd07ba 0x23e4030800510fa) (w 0x187c3f187f90b32 0x1604780570a02 0x1a2010c1e504bd 0x5c01580050cae)) (q (w 0x98a002c011004a 0x602008c1b503ca 0x4dc0aa818b011e 0x160168005025a) (w 0xc5c00bc0c70f45 0x9625b84110d76 0x1c5200bc27d002d 0x1a2015c005077e))) (q (q (w 0xae03b802b00ae 0x6601685f10031 0x50400283bf0055 0xd646687bc8057) (w 0x1600283bf0055 0x88410687910215 0x2fc0dc824d0ba6 0x18942e383070df6)) (q (w 0x189c2f6861d0fb6 0xae374871309fa 0x7a42c9879100a9 0xac0c3806f01be) (w 0x120c0ec865f0992 0x187c3fc83070f56 0x1f6c02f86290a9e 0x1c8438984fd0c3a)))) (q (q (q (w 0x17fc0bc8865005a 0x1c6438984fd0c4a 0x1438a8613077e 0xeec0388076800b) (w 0x1ea401e402b800a 0x174c0cf87cb01ce 0x80410a80490aa6 0x5142f887e30b8e)) (q (w 0x187c3128143027a 0x1d440d584fd10ca 0x1c401684c90d0a 0x78a002c0050056) (w 0x502015c0cb0496 0xf740bd403d8776 0xedc2ee860a8093 0x7e10a801f019a))) (q (q (w 0x4b201ec0050079 0x177a026c08f0366 0x3f202bc2c507be 0x15c0a2801f07ba) (w 0x13401a813d0426 0x4c401681550316 0x1409b803d02a2 0xeec01c8712800b)) (q (w 0x11ec27f861f0e2a 0xb439080050e3a 0xeec0208018803f 0x1a1402186f900ee) (w 0x13fc30f87790b32 0x1f9200cc02d000a 0x17c400c80770776 0x6601684ff0c3e))))) (q (q (q (q (w 0x3342c288db02d1 0x201c15d820d00b6 0x64399825b065e 0x1f6c3c781e71232) (w 0x18742f8859903ea 0x1a143bc84ff0c3e 0xb400f8425000a 0x3d200cc01f00e2)) (q (w 0xb427f861d0fb6 0x15242f8882101ca 0xb42d084ff0c3e 0x55a00cc0050032) (w 0x640aa80050116 0xdec44f401f805a 0x24642d9820f046e 0x69c078813d0432))) (q (q (w 0x7c2db86150c7e 0x55c23d81370316 0xb400c8155000a 0xeac21d8098800b) (w 0x67200cc4b70822 0x23443ba401f84d6 0x75c20f4035805a 0x1ff201cc4850a2a)) (q (w 0xf606082c100f6 0x1e4434780eb00a9 0xe4314854f007a 0x187c13085f10ff2) (w 0x1f6c31285ff00be 0x1d0a01ec4ff0c3a 0xb43864043805a 0x15e016849e809b)))) (q (q (q (w 0x1dba030c02d0ea1 0xb43bc4069805a 0x1c601686f880d7 0x1cca03dc02d02a9) (w 0xb43ba407d805a 0x22e016819280ff 0x25a2047c02d0d09 0xb44224099805a)) (q (w 0x2ee01681a0815f 0x6da05fc02d09c9 0xb402240c1805a 0x31e01680ee808b) (w 0x36a065c02d0355 0xb40cc40db805a 0x38601689aa81bf 0x35203ac02d00e9))) (q (q (w 0x2c412d402d805a 0x1cc05340b18952 0xa540f283b90152 0x1ce1108267036a) (w 0x16cc11140d587b6 0x115c1ed825281cb 0x3ae3fc86030a26 0x22077c1730afd)) (q (w 0x81a004c25904ce 0x47c13440f18376 0x1207ac221040e 0x132401e40f9847e) (w 0xb6016873b0cca 0x1a01ec387013d 0x2084130802d00de 0x187c2f887f90072)))))) (q (q (q (q (q (w 0xabc072400789fe 0x17c10480070a52 0x18a42ff87db0a9e 0x1e27f86250c3a) (w 0x149c2d981eb05d9 0x1f6c2a788fb0a52 0x18a434783dd0ff2 0x13fc3fd861f0c3a)) (q (w 0x19d439d802d855e 0x48c14b4007800e 0x2e43de803b003a 0x45c07f810100c2) (w 0xefc11183bb00e2 0x187c2b585f1011e 0x153c34986270bda 0x17c07c84ff0c52))) (q (q (w 0x14a431285ff0412 0x18743ed878d0fbe 0x92a00ec06909fe 0xeec065405f8436) (w 0x187c2f8801d083a 0x76003804309fe 0x594403832f0445 0x1be3ed878f0a52)) (q (w 0x1e00e800700ed 0x1cf200ec103081d 0x2b204fc00506c2 0x1cda056c00504e6) (w 0x140430f87f911b2 0x94065c0010173 0x1e2012c0070776 0x12dc20884670322)))) (q (q (q (w 0x1c21d806d044e 0xeec05c406d8756 0x1b6036800100f3 0x96c0fe832f0439) (w 0x149c30e80c70f1e 0x114c3f785010c46 0x942648007084a 0x11b403c40c788da)) (q (w 0xf0c065406d80da 0x1e6003806d0032 0x1fe400088d9013d 0x654280861f013f) (w 0x43c012801900f2 0x14003843b00da 0x140430f809f018e 0x1b408783c7032a))) (q (q (w 0x14003843b004a 0x9602780048033 0x13e002827300a1 0x1ed4016c66d0059) (w 0xeec05c80190776 0xfe1e1803e8033 0x91a028c12f086d 0x29412281130816)) (q (w 0x135c13d880d0492 0x12dc20885e3023a 0xfc400a406d887a 0x140430e87db0a52) (w 0x75421e82e500da 0x1c25b84110032 0x104413e81fe802b 0x7fa03cc005000e))))) (q (q (q (q (w 0x104403c85210042 0x140038019096e 0x1c25b80168043 0x1194233889100a2) (w 0x5400c84b70822 0x34a00ac021000e 0x11b400bc515055e 0x187c2f887f9002a)) (q (w 0x40a00ac01909fe 0x6d41d7840f077e 0xf6c0458221048e 0x8401687368043) (w 0x13fc30f87f903a2 0x5a00ac0150032 0x1fc400085f10ff2 0x56a00ac0150032))) (q (q (w 0xeec03b40178002 0x24441144019802a 0x2032010c03b138a 0x205407780ed021a) (w 0x10f413982431246 0x1c40198021009a 0x142508061077e 0x17b4312858700ee)) (q (w 0x1f6c29485270c4e 0x5400c84ff0c3a 0x1bc03e402d800e 0x5427f861d005a) (w 0xcc06780a6805b 0x5d440a804102c2 0x8ca020c00504e6 0x13410f82f301f6)))) (q (q (q (w 0x14a425080770082 0x153c30e87db0a4e 0x1ac00c84ff0c52 0x1e0038015005a) (w 0x6c40e6804711f9 0x15dc2c78031024a 0xcbc40381c300b6 0x1f4468825b04ba)) (q (w 0x1f6c3c78919000e 0x13fc30f861d0ad6 0x54016806b0086 0x561128052800f) (w 0x19ca00cc02f0009 0x91a016c4c103f6 0x21c30f402f802a 0x6d2018c00109fa))) (q (q (w 0x72411840418442 0x81c001c0030012 0x1411781490056 0x11e1df80768087) (w 0x1f341ab80bd0a8d 0x60c2e8858f0a52 0x107416680390096 0x39c003828d07c2)) (q (w 0x3c40f040398a26 0x8bc015800280a3 0x40bb4003800a 0x1fe400383db0006) (w 0x14e280861f0be2 0xa9c01580510005 0x1c02987fd0416 0x14280861f0ff2)))))))) (q (q (q (q (q (q (w 0x12023c04700a3 0x52c002405384e6 0x1be0a7800480b7 0x1203cc2c90009) (w 0x95c002407d845e 0x27e07c8162810f 0x12052c8c70009 0x205400240a79246)) (q (w 0x2f60f080048173 0x12063c1ed0009 0x244c00240938126 0xde01b80048197) (w 0x1204ec09d0009 0x48400240cf819e 0x16051800481a7 0x9da04dc0f90135))) (q (q (w 0x7c04c40a38832 0x28c06e401f88da 0x26407a81bb00f2 0x11204cc07d08da) (w 0x1d62072c3bf008e 0x149a073c3bf008e 0x144c1ed8009002e 0x18742f887f90fb6)) (q (w 0xb8c27e801f0c3e 0x11c1e380a705c2 0x39a00bc0e5000e 0x160c05840ed88f6) (w 0x1f6c3c7800d0a4e 0x187c30e85490be2 0xefc33687270a0a 0x3b407380e5084a)))) (q (q (q (w 0x9a006c017030e 0x21ac4528919001e 0x1fe430b87db0a9e 0x187431483dd07be) (w 0x20b410f861f0c4a 0xefc33681c70e02 0x39c23d80e7001a 0x3e06f8068801b)) (q (w 0x18c05080930111 0x11b400f827d012a 0x18200bc41100fa 0x128400b80d7106e) (w 0xd43ef80690a4e 0x1ac30e87db0be2 0x11c00684ff0c3e 0x5e0068077000e))) (q (q (w 0xa342b780e3013d 0x1ac10f808f000e 0x11f423f800d008e 0x13fc314854f00d6) (w 0x3400b804d008e 0xbcc3c88222804f 0x1ac10f89190a52 0x22941be800d008e)) (q (w 0x5c0268027017e 0x18a430b87db0a9e 0x1ac27f86250c3a 0x1a006c00d008e) (w 0x26400340178086 0x28c04e8010804f 0xf6c06181c10442 0x9c3118513054e))))) (q (q (q (q (w 0x187c3fc800700fa 0x2f200bc01709fe 0xc10380790376 0x9e00380038056) (w 0x30c020805d0021 0x1fcc05183db01ba 0x88404c80790376 0x9c003807d01ea)) (q (w 0x902015c027008a 0x1d5a015c02b00a2 0x1f6c30187270072 0x1fe42f8861d0f1e) (w 0x431184fd0c3e 0x72c13d82628003 0x884020825903e2 0x5c0184035887a))) (q (q (w 0x340278138802f 0xa9c06980868063 0x41c040803112de 0x29c056813f05c6) (w 0x1c03e80530172 0x5bc0e24031801a 0xe6208807d00b6 0x42021c3db0011)) (q (w 0x77c45781bb040e 0x8c02187fd054e 0xc403e846d003e 0x13f430f87f9002e) (w 0x1c015803900a2 0x24411d846a808b 0x22bc0ee80090382 0x144c15383db0022)))) (q (q (q (w 0x1fe403e80450c46 0xe420884fd0c3e 0x2022c0070056 0x14402280170062) (w 0xac27e861f0ff2 0x1c088802a8003 0x2d4079826e802f 0x3a40dd80110196)) (q (w 0x1ff415381df115e 0x7c01180d10086 0xac003807d08da 0x340288017032a) (w 0x29402b401f8002 0x6d404180230392 0x1c006824701b2 0x24411d80288047))) (q (q (w 0x1f401180090382 0x144c15383db000e 0x5c0ca801f0c46 0x13f430f87f900a2) (w 0x26000800d0056 0x91c00bc08b0039 0xeec1108041075e 0xba00ec3db001a)) (q (w 0xd5200fc07d0122 0xd941c4833d03e2 0x5e0da8017075e 0x540be82e104e1) (w 0x96400f813f002e 0x1c1ed800d00fa 0x40038005003a 0x82c028896f054e)))))) (q (q (q (q (q (w 0x13f430f87f90012 0x66a000c00d0056 0x8f405e40058246 0x81c03c81bb0ce6) (w 0x14a425083f10022 0x104400380390a4e 0xb40a3814c8013 0x3d409380790376)) (q (w 0x46208807d0776 0x9c007800900ee 0x4281861d0fb6 0x23404d4009800e) (w 0x3e04781170202 0x1644066811900a9 0x14a4042800f041a 0x1c1468187100e))) (q (q (w 0x153c31385ed011e 0x187c2f884750c52 0x1f6c004807f11aa 0x3403885030c3a) (w 0xeec030400f8002 0x149c29480770042 0x18743ed86250b0e 0x1c428186270bda)) (q (w 0x4007804d001a 0x4d4002400d8992 0x2bc03a815310d2 0x3403580c101c2) (w 0x1f6c004807f11aa 0x18742f886030c2e 0xa34281861f0c4a 0x1ec000c001000e)))) (q (q (q (w 0x1e000818a800b 0x1404b80130ae5 0x15ac12840098002 0x14a44cd863f07b6) (w 0x4002811b055e 0x3e00081b2801b 0x1fac4cd846d01a9 0x1408d80090776)) (q (w 0x32412540158002 0x104039824703ca 0xba200bc3bb0442 0x88c0b8819701ee) (w 0x12c425981a304fa 0x123403782270942 0x5c1ed820701b6 0xeec01980cf002a))) (q (q (w 0x3c095811b0012 0x50200ac00100a6 0x41200ac0150002 0x8840208247052a) (w 0x12c408b8222802f 0xf6c06d801d8212 0x341dd8167002e 0x4ac09682af0442)) (q (w 0x3c00a817f0236 0x40a08001000a 0x1449688d8801b 0x36c00e899a802b) (w 0x54236807307b6 0x57c15783bb0262 0x340c6800f025a 0x14095811b0012))))) (q (q (q (w 0x19fc11440098002 0x2cc2d385b90c82 0x57c08d82af0012 0x634007812d0256) (w 0x5040008005001a 0x3ac31f40098002 0x61404b80130f1a 0x1409582210006)) (q (w 0x40a080090002 0x91c02f84668013 0xee421b80ab025e 0x2425b84110442) (w 0x4e0128008801b 0x6405480670351 0x400480b9014e 0x9340c7813a802b))) (q (q (w 0x17b42e486370b2e 0x20dc02485f70f4a 0x25c00a818d0076 0x3c09684c90026) (w 0x1c1dd813102a2 0x1b2009c001000a 0xe004800305ca 0x1fac2b980ff0079)) (w 0x5600282db0252 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121),(1,1085496717242450089),(2,124),(3,5),(4,1974502),(5,1396146123605008409),(6,72846451569878835016302744),(7,153),(8,8855495628301039788200),(9,16174997687),(10,884795),(13,8855477597407708258457),(16,945875660855358645649547796505),(25,13423018121),(26,8892371096002635456681),(27,15772475579),(31,8671010164368402202793),(37,1842014031989407748),(39,1058472919515455657),(44,7382859844),(50,131957099790447),(55,11611218085),(62,1532083),(75,15704457325),(83,127006345191593),(91,122060556288154),(92,127005875314838),(93,16108011640),(98,3407982),(99,1589427),(117,15385584425317901893739),(141,12483231802),(150,10201530392),(152,13422755909),(153,7584178250),(159,117658147291287),(160,1753208),(168,13422755912),(171,16107110512),(182,92367030722667),(191,12214796342),(193,1823999633479925764),(194,15704457322),(198,11275272232),(199,25502392365),(212,927846539149631608),(239,6936818044912614621354),(252,14967038159),(259,1810604),(261,208922913775708),(273,52232037187614),(274,1827023),(276,25635962910),(365,68726724976666),(556,1630365194897940522),(678,68727060521001),(680,25703579684),(697,68726859595835),(708,3547433),(723,3449143),(748,68726859595868),(758,3514649),(761,3449189),(769,3416427),(797,62129789829200),(880,62129588174889),(1005,3383679),(1013,68726725263419),(1020,3416445),(1051,23891640393),(1128,25636511851),(1149,208915598368813),(1163,195720653922377),(1207,1711499815500619836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (w 0x1f6c11481590015 0x18bc25781a50b4e 0x176403782270c6a 0xd41ed82070416) (w 0x61404b80150236 0xcc096843d0006 0x4c0bf80090776 0xe0008005001e)) (q (w 0x3418f80c709f1 0x14a2004c0090822 0x17b42c485270042 0x17bc2fb85f90fb6) (w 0x6340048097106e 0xeec0a880130006 0x504000800f025a 0x40ab40038002))) (q (q (w 0x405d40098006 0x11ec002400b8006 0xfc0a0400d8012 0x3e0058001009e) (w 0x88a009c00d00b1 0x129c3f582db01fe 0x46c09880130952 0x4002800f001a)) (q (w 0x3e00580370012 0x2c00081a9014d 0x3c2a6818c8027 0x2400280010236) (w 0x3c0088140802b 0xc0058001002a 0x3c0008184801f 0x46c03285728023)))) (q (q (q (w 0x140018001001e 0xeec0984015801a 0x2400880010dc2 0x7e407580c4802f) (w 0x19400b818d0026 0x440008005002a 0x5e001800f001a 0x4fc48b801b02a1)) (q (w 0x19041a080b70be6 0x1764468813307b6 0x19405c8013044a 0x2c0008015002e) (w 0x1400480110006 0x240b6800f001a 0x18ea005c0010022 0x12c2e8834306ee))) (q (q (w 0xd644b788fb056e 0x18fc2ec81330ff2 0x44001806511a2 0x1c00680090002) (w 0x1542009c00f000a 0x163c0f981af0246 0xb040d6818303be 0x63c4b78459054e)) (q (w 0x18fc1ac87f90c06 0x1f429385d90266 0x2c03280130236 0x1c008800d0012) (w 0x40078003000a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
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
  intro h28 h31 h32 h41 h42 h44 h48 h50 h52 h58 h59 h61 h63 h64 h108 h112 h114 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u41 := posOk (f:=f) (i:=41) ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mpr h41)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have u105 := (R u41 Z2064 41)
  have u106 := (R u42 Z2117 42)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u57 (R u41 Z2926 41) 57)
  have u25 := (R u57 (R u41 Z2928 41) 57)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u43 := (R u57 (R u42 (R u41 Z2067 41) 42) 57)
  have u45 := (R u57 (R u42 (R u41 Z2070 41) 42) 57)
  have u33 := (R u57 (R u42 (R u41 Z2072 41) 42) 57)
  have u9 := (R u57 (R u42 (R u41 Z2074 41) 42) 57)
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u9 9) u33 33),(R u71 Z1142 71),Z2421,Z3801⟩,⟨(R u65 Z396 65),Z1416,Z2767,Z3933⟩,⟨(R u7 Z704 7),(R Z1687 u105 105),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R Z4038 u43 43)⟩,⟨Z947,(R u7 Z1973 7),Z3495,Z947⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1186,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3860⟩,⟨Z501,(R Z1478 u125 125),Z2806,Z3956⟩,⟨(R u1 Z795 1),Z1789,(R Z3208 u125 125),Z4061⟩,⟨Z995,(R Z2033 u48 48),Z3570,Z995⟩⟩,⟨⟨Z187,Z1286,Z2682,Z3883⟩,⟨(R (R (R Z602 u5 5) u9 9) u45 45),(R u32 Z1497 32),Z2844,Z3983⟩,⟨(R u50 Z858 50),Z1852,Z3322,Z4087⟩,⟨Z1045,(R u108 Z2257 108),Z3644,Z1045⟩⟩,⟨⟨(R u71 Z303 71),Z1350,Z2736,Z3908⟩,⟨(R u6 Z644 6),Z1571,Z2891,Z4010⟩,⟨Z907,(R u6 Z1924 6),Z3378,(R Z4135 u45 45)⟩,⟨(R u70 Z1091 70),(R (R Z2353 u45 45) u48 48),Z3746,(R u70 Z1091 70)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1150 71),(R u112 (R u108 Z2473 108) 112),Z3813⟩,⟨(R Z417 u105 105),(R Z1426 u96 96),Z2781,Z3940⟩,⟨(R u71 Z726 71),(R u50 (R u42 Z1710 42) 50),(R u108 Z3095 108),Z4044⟩,⟨Z952,(R u71 Z1988 71),Z3515,Z952⟩⟩,⟨⟨Z88,(R Z1210 u96 96),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3864⟩,⟨Z519,(R u32 Z1482 32),(R u63 Z2815 63),Z3967⟩,⟨(R u65 Z821 65),Z1797,(R (R u63 (R (R (R Z3234 u31 31) u59 59) u61 61) 63) u64 64),(R Z4068 u45 45)⟩,⟨Z1002,(R u112 Z2051 112),Z3577,Z1002⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z1294 u25 25) u58 58),Z2692,Z3896⟩,⟨Z613,Z1512,Z2859,Z3988⟩,⟨Z872,Z1884,Z3333,Z4107⟩,⟨Z1057,(R u112 (R u108 Z2268 108) 112),Z3658,Z1057⟩⟩,⟨⟨(R u71 Z311 71),(R Z1370 u123 123),(R Z2751 u125 125),Z3915⟩,⟨(R u70 Z661 70),(R (R Z1584 u96 96) u127 127),Z2904,Z4016⟩,⟨Z921,(R u70 Z1941 70),Z3385,Z4153⟩,⟨(R u70 Z1099 70),Z2363,Z3756,(R u70 Z1099 70)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u71 Z1156 71),(R u121 Z2525 121),Z3825⟩,⟨(R u42 Z440 42),(R (R (R Z1451 u25 25) u31 31) u61 61),Z2788,Z3945⟩,⟨(R u71 Z732 71),Z1752,Z3178,Z4049⟩,⟨(R (R Z975 u28 28) u52 52),(R u71 Z2000 71),Z3545,(R (R Z975 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1251 121),(R Z2642 u123 123),Z3874⟩,⟨Z527,Z1487,(R u63 Z2823 63),Z3971⟩,⟨(R u65 Z832 65),(R Z1821 u44 44),(R u112 Z3304 112),Z4074⟩,⟨(R Z1027 u5 5),(R u42 (R u41 Z2124 41) 42),Z3596,(R Z1027 u5 5)⟩⟩,⟨⟨(R u70 Z277 70),(R Z1318 u122 122),(R Z2699 u114 114),Z3900⟩,⟨Z622,Z1517,(R (R Z2880 u52 52) u64 64),(R Z3996 u43 43)⟩,⟨(R Z894 u114 114),Z1892,Z3341,Z4111⟩,⟨(R u6 Z1069 6),(R (R Z2323 u105 105) u125 125),Z3670,(R u6 Z1069 6)⟩⟩,⟨⟨Z315,(R Z1374 u123 123),Z2757,(R Z3921 u45 45)⟩,⟨(R u70 Z676 70),(R (R u32 (R Z1611 u31 31) 32) u64 64),Z2909,(R Z4023 u45 45)⟩,⟨Z929,(R u70 Z1950 70),Z3425,Z4158⟩,⟨Z1105,Z2382,Z3776,Z1105⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u32 Z1172 32),(R u121 Z2532 121),Z3830⟩,⟨(R Z473 u106 106),Z1460,(R Z2801 u114 114),Z3950⟩,⟨(R u32 Z751 32),Z1778,Z3199,Z4057⟩,⟨Z982,Z2005,Z3564,Z982⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z1258 121),Z2678,Z3879⟩,⟨(R (R Z552 u28 28) u44 44),(R u32 Z1492 32),Z2835,Z3975⟩,⟨Z845,Z1837,Z3318,(R Z4081 u45 45)⟩,⟨Z1037,(R (R Z2222 u105 105) u123 123),Z3616,Z1037⟩⟩,⟨⟨(R u7 Z295 7),Z1322,(R (R Z2722 u49 49) u61 61),Z3904⟩,⟨Z633,(R Z1529 u96 96),Z2886,Z4006⟩,⟨Z898,(R u6 Z1914 6),Z3372,(R Z4128 u43 43)⟩,⟨(R u6 Z1076 6),(R (R Z2328 u105 105) u125 125),Z3708,(R u6 Z1076 6)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1409,Z2761,Z3929⟩,⟨(R u7 Z691 7),(R u65 Z1676 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),Z4030⟩,⟨Z937,(R u7 Z1965 7),Z3475,Z4163⟩,⟨(R u7 Z1122 7),(R u112 Z2412 112),Z3783,(R u7 Z1122 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1144 71),(R u112 (R u108 Z2466 108) 112),Z3803⟩,⟨(R u65 Z399 65),Z1417,(R u50 Z2770 50),Z3934⟩,⟨(R u71 Z714 71),Z1693,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),(R Z4039 u45 45)⟩,⟨Z948,(R u7 Z1976 7),Z3500,Z948⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1193,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3861⟩,⟨Z510,(R Z1479 u125 125),(R u63 Z2808 63),(R Z3959 u43 43)⟩,⟨(R u1 Z798 1),Z1794,(R (R Z3209 u122 122) u125 125),Z4063⟩,⟨Z998,(R Z2035 u48 48),Z3572,Z998⟩⟩,⟨⟨Z189,(R (R (R Z1291 u25 25) u28 28) u58 58),Z2683,Z3884⟩,⟨Z609,Z1499,Z2845,Z3984⟩,⟨(R u50 Z860 50),(R (R (R Z1874 u5 5) u33 33) u45 45),Z3325,Z4088⟩,⟨Z1048,(R u108 Z2258 108),Z3645,Z1048⟩⟩,⟨⟨(R u71 Z308 71),Z1353,Z2745,Z3910⟩,⟨(R u6 Z647 6),Z1572,Z2892,Z4011⟩,⟨Z909,(R u6 Z1925 6),Z3380,(R Z4136 u45 45)⟩,⟨(R u70 Z1093 70),(R u112 Z2357 112),Z3750,(R u70 Z1093 70)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u71 Z1152 71),(R u112 (R u108 Z2474 108) 112),Z3816⟩,⟨Z421,(R Z1427 u96 96),Z2782,Z3941⟩,⟨(R u71 Z727 71),(R (R Z1743 u106 106) u114 114),(R u108 Z3098 108),Z4045⟩,⟨Z957,(R u71 Z1991 71),Z3517,Z957⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1213 u96 96),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3866⟩,⟨Z521,(R u32 Z1483 32),(R u63 Z2817 63),Z3968⟩,⟨(R u65 Z824 65),Z1799,(R u63 (R (R (R Z3237 u31 31) u59 59) u61 61) 63),Z4071⟩,⟨Z1003,(R u112 Z2054 112),Z3589,Z1003⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1295 u28 28) u58 58),(R Z2694 u114 114),Z3897⟩,⟨Z616,Z1513,Z2862,Z3991⟩,⟨Z873,Z1886,Z3335,Z4108⟩,⟨(R u6 Z1063 6),(R u108 (R Z2273 u106 106) 108),Z3661,(R u6 Z1063 6)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1371 u123 123),(R Z2752 u125 125),Z3916⟩,⟨(R u70 Z664 70),(R (R Z1585 u96 96) u127 127),Z2906,Z4017⟩,⟨Z925,(R u70 Z1944 70),Z3386,Z4154⟩,⟨(R u70 Z1100 70),Z2365,Z3757,(R u70 Z1100 70)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1158,(R u121 Z2528 121),Z3826⟩,⟨Z450,(R (R Z1452 u31 31) u61 61),Z2793,Z3946⟩,⟨Z735,(R (R Z1768 u33 33) u43 43),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4051⟩,⟨(R (R Z976 u28 28) u52 52),(R u71 Z2002 71),Z3546,(R (R Z976 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z1252 121),(R Z2644 u123 123),Z3875⟩,⟨Z532,Z1488,(R u63 Z2824 63),Z3972⟩,⟨(R u65 Z834 65),(R (R Z1823 u44 44) u52 52),(R u112 Z3307 112),Z4075⟩,⟨(R Z1028 u5 5),(R u42 (R u41 Z2126 41) 42),Z3602,(R Z1028 u5 5)⟩⟩,⟨⟨(R u70 Z278 70),(R Z1319 u122 122),Z2700,Z3901⟩,⟨Z625,Z1525,(R (R Z2881 u52 52) u64 64),(R Z3998 u45 45)⟩,⟨(R Z895 u114 114),Z1895,Z3351,(R (R Z4123 u43 43) u45 45)⟩,⟨(R u6 Z1071 6),(R (R Z2325 u105 105) u125 125),Z3689,(R u6 Z1071 6)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1403,(R u50 Z2758 50),(R Z3922 u45 45)⟩,⟨(R u70 Z677 70),(R (R u32 (R (R Z1612 u28 28) u31 31) 32) u64 64),Z2910,Z4027⟩,⟨Z931,(R u70 Z1951 70),Z3437,Z4159⟩,⟨Z1110,(R (R (R Z2404 u43 43) u45 45) u48 48),Z3778,Z1110⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u32 Z1174 32),(R Z2537 u114 114),Z3854⟩,⟨Z474,Z1471,(R Z2802 u114 114),Z3951⟩,⟨(R Z761 u48 48),Z1780,(R (R Z3205 u122 122) u125 125),Z4058⟩,⟨Z986,Z2011,Z3566,Z986⟩⟩,⟨⟨Z161,(R u121 Z1260 121),Z2679,Z3880⟩,⟨(R (R Z553 u28 28) u44 44),(R u32 Z1493 32),Z2836,Z3976⟩,⟨(R u50 Z849 50),(R u108 Z1839 108),Z3319,Z4084⟩,⟨Z1039,(R u112 (R u108 Z2254 108) 112),Z3619,Z1039⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R (R Z1344 u25 25) u28 28) u31 31) u59 59),(R (R Z2725 u49 49) u61 61),Z3905⟩,⟨(R u6 Z635 6),(R Z1530 u96 96),Z2887,Z4007⟩,⟨Z900,(R u6 Z1918 6),Z3373,(R Z4129 u43 43)⟩,⟨(R u6 Z1077 6),Z2329,Z3710,(R u6 Z1077 6)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1410,(R u50 Z2764 50),Z3930⟩,⟨(R u7 Z695 7),(R u65 Z1679 65),Z3052,Z4032⟩,⟨Z939,(R u7 Z1967 7),Z3483,Z4165⟩,⟨(R u7 Z1126 7),(R u112 Z2413 112),Z3784,(R u7 Z1126 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1146 71),(R u112 (R u108 Z2467 108) 112),Z3806⟩,⟨(R u65 Z405 65),Z1421,(R u50 Z2771 50),Z3935⟩,⟨(R u71 Z720 71),(R u50 Z1705 50),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4042⟩,⟨Z950,(R u7 Z1977 7),Z3505,Z950⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1196,Z2594,Z3862⟩,⟨Z513,(R Z1480 u125 125),(R u63 Z2811 63),(R Z3960 u43 43)⟩,⟨(R u1 Z804 1),Z1795,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4065⟩,⟨Z1000,(R u112 Z2045 112),Z3574,Z1000⟩⟩,⟨⟨(R u6 Z258 6),(R (R (R Z1292 u25 25) u28 28) u58 58),Z2690,Z3886⟩,⟨Z610,Z1500,(R Z2856 u127 127),Z3986⟩,⟨(R u50 Z863 50),Z1881,Z3328,(R Z4103 u43 43)⟩,⟨(R Z1051 u69 69),(R u112 (R u108 Z2266 108) 112),Z3651,(R Z1051 u69 69)⟩⟩,⟨⟨(R u71 Z309 71),Z1354,(R Z2747 u125 125),Z3911⟩,⟨(R u6 Z648 6),(R (R Z1582 u96 96) u127 127),Z2896,Z4012⟩,⟨Z913,(R u70 Z1935 70),Z3382,(R Z4137 u45 45)⟩,⟨(R u70 Z1095 70),(R u112 Z2358 112),Z3753,(R u70 Z1095 70)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u71 Z1153 71),(R u112 (R u108 Z2478 108) 112),Z3823⟩,⟨(R u42 Z434 42),Z1428,Z2783,Z3942⟩,⟨(R u71 Z729 71),(R (R Z1745 u106 106) u114 114),(R (R Z3100 u122 122) u123 123),Z4046⟩,⟨Z963,(R u71 Z1994 71),Z3519,Z963⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z1246 121),Z2624,Z3868⟩,⟨Z522,(R u32 Z1484 32),(R u63 Z2820 63),Z3969⟩,⟨(R u65 Z828 65),Z1806,Z3301,Z4072⟩,⟨Z1004,Z2060,Z3591,Z1004⟩⟩,⟨⟨(R u70 Z274 70),Z1316,(R Z2695 u114 114),Z3898⟩,⟨Z618,Z1514,Z2863,Z3992⟩,⟨Z876,Z1889,Z3337,Z4109⟩,⟨(R u6 Z1065 6),Z2311,Z3665,(R u6 Z1065 6)⟩⟩,⟨⟨(R u71 Z313 71),(R Z1372 u123 123),Z2753,(R Z3919 u43 43)⟩,⟨(R u70 Z667 70),(R (R u32 (R (R Z1609 u28 28) u31 31) 32) u64 64),Z2907,Z4020⟩,⟨Z926,(R u70 Z1947 70),Z3388,Z4155⟩,⟨(R u70 Z1102 70),(R u112 Z2369 112),Z3763,(R u70 Z1102 70)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1163,(R u121 Z2529 121),Z3827⟩,⟨Z453,(R (R Z1453 u25 25) u61 61),Z2794,Z3947⟩,⟨Z739,(R (R Z1772 u33 33) u43 43),(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4053 u43 43)⟩,⟨(R (R Z977 u28 28) u52 52),(R u71 Z2003 71),Z3550,(R (R Z977 u28 28) u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1255 121),(R Z2645 u123 123),Z3876⟩,⟨(R (R Z550 u28 28) u44 44),Z1490,Z2829,Z3973⟩,⟨(R u65 Z837 65),(R (R Z1824 u44 44) u52 52),(R (R Z3312 u96 96) u127 127),Z4078⟩,⟨Z1032,(R u42 Z2135 42),Z3613,Z1032⟩⟩,⟨⟨(R u70 Z279 70),(R Z1320 u122 122),Z2704,Z3902⟩,⟨(R Z627 u69 69),Z1526,(R (R Z2884 u52 52) u64 64),Z4003⟩,⟨(R Z896 u114 114),(R Z1901 u69 69),Z3352,(R Z4126 u43 43)⟩,⟨(R u6 Z1073 6),(R Z2326 u125 125),Z3690,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1404,(R u50 Z2759 50),Z3927⟩,⟨(R u70 Z679 70),(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2911,Z4028⟩,⟨Z933,Z1952,Z3443,Z4160⟩,⟨(R u7 Z1116 7),(R u112 Z2409 112),Z3780,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1178 32),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3858⟩,⟨Z480,(R Z1476 u125 125),(R Z2804 u114 114),Z3952⟩,⟨(R Z786 u96 96),Z1784,(R (R Z3206 u122 122) u125 125),Z4059⟩,⟨Z990,Z2017,Z3568,Z990⟩⟩,⟨⟨Z162,(R u121 Z1261 121),Z2680,Z3881⟩,⟨Z574,(R u32 Z1494 32),Z2838,Z3980⟩,⟨(R u50 Z854 50),(R u108 Z1842 108),Z3320,Z4085⟩,⟨Z1041,(R u112 (R u108 Z2255 108) 112),Z3620,Z1041⟩⟩,⟨⟨(R u71 Z301 71),(R (R (R (R Z1345 u25 25) u28 28) u31 31) u59 59),Z2729,Z3906⟩,⟨(R u6 Z638 6),(R Z1531 u96 96),Z2888,Z4008⟩,⟨Z902,(R u6 Z1921 6),Z3375,(R Z4130 u43 43)⟩,⟨(R u70 Z1086 70),(R u42 Z2346 42),Z3712,(R u70 Z1086 70)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1411,(R u50 Z2765 50),Z3931⟩,⟨(R u7 Z697 7),(R u65 Z1682 65),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4034⟩,⟨Z942,(R u7 Z1968 7),Z3488,Z942⟩,⟨(R u7 Z1129 7),(R u112 Z2415 112),Z3787,(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u71 Z1148 71),(R u112 (R u108 Z2472 108) 112),Z3810⟩,⟨(R u65 Z411 65),(R Z1422 u96 96),Z2777,Z3936⟩,⟨(R u71 Z723 71),(R u50 (R u42 Z1707 42) 50),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4043⟩,⟨Z951,(R u7 Z1978 7),Z3512,Z951⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1202,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3863⟩,⟨Z516,Z1481,(R u63 Z2814 63),(R Z3962 u45 45)⟩,⟨(R (R Z814 u25 25) u49 49),Z1796,(R (R u63 (R (R (R Z3233 u31 31) u59 59) u61 61) 63) u64 64),(R Z4067 u43 43)⟩,⟨Z1001,(R u112 Z2048 112),Z3575,Z1001⟩⟩,⟨⟨(R u6 Z261 6),(R (R (R Z1293 u25 25) u28 28) u58 58),Z2691,Z3895⟩,⟨Z612,Z1506,(R Z2858 u127 127),Z3987⟩,⟨Z866,Z1883,Z3331,(R Z4104 u45 45)⟩,⟨(R Z1053 u69 69),(R u112 (R u108 Z2267 108) 112),Z3656,(R Z1053 u69 69)⟩⟩,⟨⟨(R u71 Z310 71),Z1365,(R Z2748 u125 125),Z3912⟩,⟨(R u6 Z653 6),(R (R Z1583 u96 96) u127 127),Z2897,Z4015⟩,⟨Z916,(R u70 Z1940 70),Z3384,(R Z4138 u45 45)⟩,⟨(R u70 Z1097 70),(R u112 Z2359 112),Z3754,(R u70 Z1097 70)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1155 71),(R u112 Z2485 112),Z3824⟩,⟨(R u42 Z437 42),(R (R (R Z1450 u25 25) u31 31) u61 61),Z2787,Z3944⟩,⟨(R u71 Z730 71),Z1746,Z3158,Z4048⟩,⟨(R (R Z973 u28 28) u52 52),(R u71 Z1997 71),Z3524,(R (R Z973 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z1249 121),(R Z2641 u123 123),Z3873⟩,⟨Z524,(R u32 Z1485 32),(R u63 Z2821 63),Z3970⟩,⟨(R u65 Z830 65),Z1812,(R u112 Z3302 112),Z4073⟩,⟨(R Z1025 u5 5),(R u42 (R u41 Z2122 41) 42),Z3593,(R Z1025 u5 5)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1317 u122 122),(R Z2697 u114 114),Z3899⟩,⟨Z619,Z1516,Z2875,(R Z3995 u43 43)⟩,⟨Z882,Z1890,Z3339,Z4110⟩,⟨(R u6 Z1067 6),Z2317,Z3668,(R u6 Z1067 6)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z1373 u123 123),(R u50 Z2754 50),(R Z3920 u43 43)⟩,⟨(R u70 Z673 70),(R (R u32 (R (R Z1610 u28 28) u31 31) 32) u64 64),Z2908,(R Z4022 u43 43)⟩,⟨Z928,(R u70 Z1949 70),Z3390,Z4156⟩,⟨(R u70 Z1103 70),(R u112 Z2371 112),Z3775,(R u70 Z1103 70)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1168 32),(R u121 Z2531 121),Z3829⟩,⟨(R Z469 u106 106),(R (R (R Z1454 u25 25) u31 31) u61 61),(R Z2800 u114 114),Z3948⟩,⟨(R u32 Z745 32),Z1775,(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4054 u45 45)⟩,⟨Z981,(R u71 Z2004 71),Z3563,Z981⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1257 121),(R Z2646 u123 123),Z3877⟩,⟨(R (R Z551 u28 28) u44 44),Z1491,Z2833,Z3974⟩,⟨Z840,(R (R Z1825 u44 44) u52 52),Z3317,(R Z4080 u43 43)⟩,⟨Z1034,(R (R (R u42 Z2143 42) u44 44) u58 58),Z3615,Z1034⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1321 u122 122),(R (R Z2721 u49 49) u61 61),Z3903⟩,⟨(R Z628 u69 69),(R Z1528 u96 96),(R (R Z2885 u52 52) u64 64),Z4005⟩,⟨(R Z897 u114 114),(R u6 Z1912 6),Z3353,(R Z4127 u43 43)⟩,⟨(R u6 Z1074 6),(R (R Z2327 u105 105) u125 125),Z3696,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1405,(R u50 Z2760 50),Z3928⟩,⟨Z686,(R u65 Z1673 65),(R u121 Z2943 121),Z4029⟩,⟨Z935,(R u7 Z1962 7),Z3446,Z4162⟩,⟨(R u7 Z1120 7),(R u112 Z2410 112),Z3782,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1181 32),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3859⟩,⟨(R (R Z500 u9 9) u43 43),(R Z1477 u125 125),(R Z2805 u114 114),Z3955⟩,⟨Z792,Z1786,(R (R Z3207 u122 122) u125 125),Z4060⟩,⟨Z992,Z2023,Z3569,Z992⟩⟩,⟨⟨Z163,Z1269,Z2681,Z3882⟩,⟨Z580,(R u32 Z1496 32),Z2839,Z3981⟩,⟨Z856,Z1848,Z3321,Z4086⟩,⟨Z1043,(R u112 (R u108 Z2256 108) 112),Z3642,Z1043⟩⟩,⟨⟨(R u71 Z302 71),(R (R (R Z1347 u28 28) u31 31) u59 59),Z2732,Z3907⟩,⟨(R u6 Z641 6),(R Z1533 u96 96),Z2890,Z4009⟩,⟨Z905,(R u6 Z1923 6),Z3376,(R Z4134 u45 45)⟩,⟨(R u70 Z1089 70),(R u42 Z2348 42),Z3713,(R u70 Z1089 70)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1415,(R u50 Z2766 50),Z3932⟩,⟨(R u7 Z701 7),(R u65 Z1685 65),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4036⟩,⟨Z945,(R u7 Z1971 7),Z3491,Z945⟩,⟨(R u71 Z1139 71),Z2419,Z3789,(R u71 Z1139 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
